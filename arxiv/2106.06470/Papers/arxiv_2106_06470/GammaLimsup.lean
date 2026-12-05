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

public import Papers.arxiv_2106_06470.GammaLimsupApprox

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General `BV` `Γ`-Limsup Bound and `SBV²` Density Relaxation (`arXiv:2106.06470v2`)

Sequential and `𝓝[>] 0` filter `Γ`-limsup bounds (`seqGammaLimsup_le_limitEnergy` and
`hasGammaLimsup_nhdsGT_approxEnergyProd`) for finite `L^∞` bound `K < ∞`, together with
boundary-value adjustment near `{a, b}` (`exists_sbv2_recovery_approx_boundary`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».seqGammaLimsup_le_limitEnergy`: sequential `Γ`-upper limit
  inequality `seqGammaLimsup a b c₀ K ε u γ ≤ limitEnergy a b c₀ K u γ` for `K < ∞`.
- `Papers.«arxiv-2106.06470».hasGammaLimsup_nhdsGT_approxEnergyProd`: continuous-parameter
  filter `Γ`-limsup bound `HasGammaLimsup (𝓝[>] 0) (approxEnergyProd ...) (limitEnergyProd ...)`.
- `Papers.«arxiv-2106.06470».exists_sbv2_recovery_approx_boundary`: `SBV²(a, b)` recovery
  approximation matching `approxRightLim u a` on `(a, a + δ_n)` and `approxLeftLim u b` on
  `(b - δ_n, b)`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, Theorem `thm:Gmma-limsup`
  (`main.tex:1395–1489`) and Remark `rmk:SBV-relax-bv` (`main.tex:1491–1511`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Sequential and continuous-parameter filter `Γ`-limsup bounds (`K < ∞`) -/

/-- Sequential `Γ`-limsup upper bound `seqGammaLimsup a b c₀ K ε u γ ≤ limitEnergy a b c₀ K u γ`
for all `(u, γ) ∈ L¹(a, b) × 𝓜(a, b)` along any positive sequence `ε_n → 0`. -/
theorem seqGammaLimsup_le_limitEnergy {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L1Ioo a b) (γ : SignedMeasure (Ioo a b)) :
    seqGammaLimsup a b c₀ K ε u γ ≤ limitEnergy a b c₀ K u γ := by
  by_cases hadm : IsLimitAdmissible a b K u γ
  · rcases (isLimitAdmissible_iff a b K u γ).mp hadm with ⟨hu, hK, g, hg, hγ, hl2⟩
    obtain ⟨uHat, γHat, gHat, hprops, hconv, hlimsup⟩ :=
      exists_sbv2_recovery_approx hab hc₀ hu hK hg hγ hl2
    rw [seqGammaLimsup_eq_gammaLimsup]
    let F_seq : ℕ → L1Ioo a b × FlatMeasureIoo a b → EReal :=
      fun n ↦ approxEnergyProd a b c₀ K (ε n)
    let pHat : ℕ → L1Ioo a b × FlatMeasureIoo a b :=
      fun n ↦ (uHat n, FlatMeasureIoo.ofSignedMeasure (γHat n))
    have hp_tend : Tendsto pHat atTop (𝓝 (u, FlatMeasureIoo.ofSignedMeasure γ)) :=
      hconv.1.prodMk_nhds hconv.2
    have hlsc : TauCeti.gammaLimsup F_seq (u, FlatMeasureIoo.ofSignedMeasure γ) ≤
        liminf (fun n ↦ TauCeti.gammaLimsup F_seq (pHat n)) atTop :=
      (TauCeti.lowerSemicontinuous_gammaLimsup F_seq).tendstoGamma_const.le_liminf hp_tend
    have hpt (n : ℕ) :
        TauCeti.gammaLimsup F_seq (pHat n) ≤ limitEnergy a b c₀ K (uHat n) (γHat n) := by
      rw [← seqGammaLimsup_eq_gammaLimsup]
      exact seqGammaLimsup_le_limitEnergy_of_memSBV2 hab hc₀ hε_pos hε_lim
        (hprops n).1 (hprops n).2.1 (hprops n).2.2.1 (hprops n).2.2.2.1 (hprops n).2.2.2.2
    exact hlsc.trans <| (Filter.liminf_le_limsup).trans <|
      (limsup_le_limsup (Filter.Eventually.of_forall hpt)).trans hlimsup
  · rw [limitEnergy_of_not_admissible hadm]; exact le_top

/-- Continuous-parameter filter `Γ`-limsup bound along `𝓝[>] (0 : ℝ)` on the product metric space
`L1Ioo a b × FlatMeasureIoo a b` for `K < ∞`. -/
theorem hasGammaLimsup_nhdsGT_approxEnergyProd {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀) :
    PaperLib.Analysis.CalculusOfVariations.HasGammaLimsup (𝓝[>] (0 : ℝ))
      (fun ε ↦ approxEnergyProd a b c₀ K ε) (limitEnergyProd a b c₀ K) := by
  classical
  rw [PaperLib.Analysis.CalculusOfVariations.hasGammaLimsup_iff]
  rintro ⟨u, μ⟩
  let γ : SignedMeasure (Ioo a b) := μ.toSignedMeasure
  by_cases hadm : IsLimitAdmissible a b K u γ
  · rcases (isLimitAdmissible_iff a b K u γ).mp hadm with ⟨hu, hK, g, hg, hγ, hl2⟩
    let E₀ : ℝ :=
      (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in Ioo a b, |g x|) +
        2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
        c₀ * (bvCantorPart a b u).radonNorm
    have hE₀ : limitEnergyProd a b c₀ K (u, μ) = (E₀ : EReal) := by
      rw [limitEnergyProd_apply]; change limitEnergy a b c₀ K u γ = _
      rw [hγ]; exact limitEnergy_eq_of_admissible hc₀ hu hK hg hl2
    obtain ⟨uHat, γHat, gHat, hprops, hconv, hlimsup⟩ :=
      exists_sbv2_recovery_approx hab hc₀ hu hK hg hγ hl2
    let p₀ : L1Ioo a b × FlatMeasureIoo a b := (u, μ)
    let pHat : ℕ → L1Ioo a b × FlatMeasureIoo a b :=
      fun n ↦ (uHat n, FlatMeasureIoo.ofSignedMeasure (γHat n))
    have hp_tend : Tendsto pHat atTop (𝓝 p₀) := hconv.1.prodMk_nhds hconv.2
    have hsub_ex (k : ℕ) : ∃ n : ℕ,
        dist (pHat n) p₀ < 1 / ((k : ℝ) + 1) ∧
          limitEnergy a b c₀ K (uHat n) (γHat n) < ((E₀ + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      have hev₁ : ∀ᶠ n in atTop, dist (pHat n) p₀ < 1 / ((k : ℝ) + 1) :=
        (Metric.tendsto_nhds.mp hp_tend) _ (by positivity)
      have hlt_top : limsup (fun n ↦ limitEnergy a b c₀ K (uHat n) (γHat n)) atTop <
          ((E₀ + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
        refine lt_of_le_of_lt ?_
          (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right E₀ (by positivity)))
        exact hlimsup.trans_eq (by rw [← hE₀, limitEnergyProd_apply])
      exact (hev₁.and (eventually_lt_of_limsup_lt hlt_top)).exists
    choose nk hnk_dist hnk_en using hsub_ex
    have hfam_ex (k : ℕ) : ∃ qk : ℝ → L1Ioo a b × FlatMeasureIoo a b,
        Tendsto qk (𝓝[>] 0) (𝓝 (pHat (nk k))) ∧
        limsup (fun ε ↦ approxEnergyProd a b c₀ K ε (qk ε)) (𝓝[>] 0) ≤
          limitEnergy a b c₀ K (uHat (nk k)) (γHat (nk k)) := by
      have hp := hprops (nk k)
      obtain ⟨uF, γF, huF, hγF, hsupF⟩ :=
        exists_nhdsGT_recovery_of_memSBV2 hab hc₀ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      exact ⟨fun ε ↦ (uF ε, FlatMeasureIoo.ofSignedMeasure (γF ε)), huF.prodMk_nhds hγF, hsupF⟩
    choose qFam hq_tend hq_sup using hfam_ex
    have hδ_ex (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
        dist (qFam k ε) (pHat (nk k)) < 1 / ((k : ℝ) + 1) ∧
          approxEnergyProd a b c₀ K ε (qFam k ε) <
            ((E₀ + 2 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      have hev₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (qFam k ε) (pHat (nk k)) < 1 / ((k : ℝ) + 1) :=
        (Metric.tendsto_nhds.mp (hq_tend k)) _ (by positivity)
      have h12 : (1 : ℝ) / ((k : ℝ) + 1) < 2 / ((k : ℝ) + 1) :=
        div_lt_div_of_pos_right one_lt_two (by positivity)
      have hlt₂ : limsup (fun ε ↦ approxEnergyProd a b c₀ K ε (qFam k ε)) (𝓝[>] 0) <
          ((E₀ + 2 / ((k : ℝ) + 1) : ℝ) : EReal) :=
        (hq_sup k).trans_lt <| (hnk_en k).trans <| EReal.coe_lt_coe_iff.mpr (by linarith)
      have hev := hev₁.and (eventually_lt_of_limsup_lt hlt₂)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun ε hε ↦ hball ?_ hε.1⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2
    choose δ_raw hδ_raw_pos hδ_raw_spec using hδ_ex
    let r : ℕ → ℝ := fun k ↦
      Nat.rec (min 1 (δ_raw 0 / 2)) (fun m prev ↦ min (prev / 2) (δ_raw (m + 1) / 2)) k
    have hr_pos : ∀ k, 0 < r k := fun k ↦ by
      induction k with
      | zero => dsimp [r]; positivity [hδ_raw_pos 0]
      | succ m ih => dsimp [r]; positivity [hδ_raw_pos (m + 1)]
    have hr_lt_raw : ∀ k, r k < δ_raw k := fun k ↦ by
      cases k with
      | zero => dsimp [r]; exact (min_le_right _ _).trans_lt (half_lt_self (hδ_raw_pos 0))
      | succ m => dsimp [r]; exact (min_le_right _ _).trans_lt (half_lt_self (hδ_raw_pos (m + 1)))
    have hr_half : ∀ k, r (k + 1) ≤ r k / 2 := fun k ↦ min_le_left _ _
    have hr_anti : Antitone r := antitone_nat_of_succ_le fun k ↦
      (hr_half k).trans (half_le_self (hr_pos k).le)
    have hr_pow : ∀ k, r k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => dsimp [r]; exact min_le_left _ _
      | succ m ih =>
        calc r (m + 1) ≤ r m / 2 := hr_half m
          _ ≤ (1 / 2 : ℝ) ^ m / 2 := by linarith
          _ = (1 / 2 : ℝ) ^ (m + 1) := by ring
    have hr_lim : Tendsto r atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hr_pos k).le) hr_pow
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hex_k {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, r (k + 1) < ε :=
      ((tendsto_order.mp (hr_lim.comp (tendsto_add_atTop_nat 1))).2 ε hε).exists
    let q : ℝ → L1Ioo a b × FlatMeasureIoo a b := fun ε ↦
      @dite _ (0 < ε ∧ ε ≤ r 0) (Classical.propDecidable _)
        (fun hε ↦ qFam (Nat.find (hex_k hε.1)) ε) (fun _ ↦ p₀)
    have hq_mem {K₀ : ℕ} {ε : ℝ} (hε : ε ∈ Ioo 0 (r K₀)) :
        let k := Nat.find (hex_k hε.1)
        0 < ε ∧ ε ≤ r 0 ∧ K₀ ≤ k ∧ ε ∈ Ioo 0 (δ_raw k) := by
      intro k
      have hle0 : ε ≤ r 0 := hε.2.le.trans (hr_anti (Nat.zero_le K₀))
      have hk_gt : r (k + 1) < ε := Nat.find_spec (hex_k hε.1)
      have hk_le : ε ≤ r k := by
        by_cases hk0 : Nat.find (hex_k hε.1) = 0
        · change ε ≤ r (Nat.find (hex_k hε.1))
          rw [hk0]; exact hle0
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          change ε ≤ r (Nat.find (hex_k hε.1))
          rw [hm]; exact not_lt.mp (Nat.find_min (hex_k hε.1) (hm ▸ Nat.lt_succ_self m))
      have hK_le : K₀ ≤ k := by
        by_contra hlt; push Not at hlt
        have hle_r : r K₀ ≤ r (k + 1) := hr_anti (Nat.succ_le_of_lt hlt)
        linarith [hε.2]
      exact ⟨hε.1, hle0, hK_le, hε.1, hk_le.trans_lt (hr_lt_raw k)⟩
    have hq_conv : Tendsto q (𝓝[>] 0) (𝓝 p₀) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / η)
      filter_upwards [Ioo_mem_nhdsGT (hr_pos K₀)] with ε hε
      obtain ⟨hε_pos, hε_le0, hK_le, hε_raw⟩ := hq_mem hε
      let k := Nat.find (hex_k hε_pos)
      have hq_eq : q ε = qFam k ε := by dsimp [q]; rw [dite_eq_left ⟨hε_pos, hε_le0⟩]
      rw [hq_eq]
      have htri : dist (qFam k ε) p₀ < 2 / ((k : ℝ) + 1) := by
        have h := dist_triangle (qFam k ε) (pHat (nk k)) p₀
        have h12 : 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) := by ring
        linarith [(hδ_raw_spec k ε hε_raw).1, hnk_dist k]
      have hk_ge : (K₀ : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hK_le 1
      have hle_k : 2 / ((k : ℝ) + 1) ≤ 2 / ((K₀ : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hk_ge
      have hlt_η : 2 / ((K₀ : ℝ) + 1) < η := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 < (K₀ : ℝ) * η := (div_lt_iff₀ hη).mp hK₀
        linarith
      exact htri.trans (hle_k.trans_lt hlt_η)
    have hq_limsup :
        limsup (fun ε ↦ approxEnergyProd a b c₀ K ε (q ε)) (𝓝[>] 0) ≤
          limitEnergyProd a b c₀ K p₀ := by
      rw [hE₀]
      have h_all (η : ℝ) (hη : 0 < η) :
          limsup (fun ε ↦ approxEnergyProd a b c₀ K ε (q ε)) (𝓝[>] 0) ≤
            ((E₀ + η : ℝ) : EReal) := by
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / η)
        have hlt_η : 2 / ((K₀ : ℝ) + 1) < η := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 2 < (K₀ : ℝ) * η := (div_lt_iff₀ hη).mp hK₀
          linarith
        have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            approxEnergyProd a b c₀ K ε (q ε) ≤ ((E₀ + η : ℝ) : EReal) := by
          filter_upwards [Ioo_mem_nhdsGT (hr_pos K₀)] with ε hε
          obtain ⟨hε_pos, hε_le0, hK_le, hε_raw⟩ := hq_mem hε
          let k := Nat.find (hex_k hε_pos)
          have hq_eq : q ε = qFam k ε := by dsimp [q]; rw [dite_eq_left ⟨hε_pos, hε_le0⟩]
          rw [hq_eq]
          have hen := (hδ_raw_spec k ε hε_raw).2
          have hk_ge : (K₀ : ℝ) + 1 ≤ (k : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right hK_le 1
          have hle_k : 2 / ((k : ℝ) + 1) ≤ 2 / ((K₀ : ℝ) + 1) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hk_ge
          exact hen.le.trans <| EReal.coe_le_coe_iff.mpr (by linarith)
        have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
        simpa [limsup_const] using limsup_le_limsup hev_le
      suffices h_gen : ∀ L : EReal,
          (∀ η : ℝ, 0 < η → L ≤ ((E₀ + η : ℝ) : EReal)) → L ≤ (E₀ : EReal) from
        h_gen _ h_all
      intro L hL
      induction L using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd (hL 1 zero_lt_one) (not_le.mpr (EReal.coe_lt_top _))
      | coe r =>
        by_contra hnot
        have hlt : E₀ < r := EReal.coe_lt_coe_iff.mp (not_le.mp hnot)
        have hle := EReal.coe_le_coe_iff.mp (hL ((r - E₀) / 2) (by linarith))
        linarith
    exact ⟨q, hq_conv, hq_limsup⟩
  · refine ⟨fun _ ↦ (u, μ), tendsto_const_nhds, ?_⟩
    rw [limitEnergyProd_apply]
    change _ ≤ limitEnergy a b c₀ K u γ
    rw [limitEnergy_of_not_admissible hadm]
    exact le_top

/-! ### 2. Boundary-value adjustment near `{a, b}` (`Remark rmk:SBV-relax-bv`) -/

private lemma bvACDeriv_ae_deriv_of_eq_add_stepSum {a b c₀ : ℝ} (hab : a < b) {u₀ : L1Ioo a b}
    {φ : ℝ → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) (hφ_l2 : MemLp (deriv φ) 2 (volume.restrict (Ioo a b)))
    {F : Finset ℝ} (hF : ∀ y ∈ F, y ∈ Ioo a b) (c : ℝ → ℝ)
    (hu₀_ae : (u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ φ x + stepSum F c x) :
    bvACDeriv a b u₀ =ᵐ[volume.restrict (Ioo a b)] deriv φ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_c1.continuous_deriv le_rfl).continuousOn
  let Mnn : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hlip : LipschitzOnWith Mnn φ (Icc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hφ_c1.differentiable one_ne_zero x)
      (fun x hx ↦ show ‖deriv φ x‖ ≤ (Mnn : ℝ) from (hM x hx).trans (le_max_left M 0))
      (convex_Icc a b)
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
    (by simpa [uIcc_of_le hab.le] using hlip :
      LipschitzOnWith Mnn φ (uIcc a b)).absolutelyContinuousOnInterval
  exact (bvACDeriv_congr_ae hu₀_ae) ▸
    (ac_add_stepSum_sbv2_props (c₀ := c₀) hab hφ_ac hφ_l2 F hF c).2.2.1

private lemma boundary_clamp_step_props {a b c₀ K aN bN uL uR_b : ℝ}
    (ha : a < aN) (habN : aN < bN) (hb : bN < b) (hc₀ : 0 ≤ c₀)
    (hbd_a : |uL| ≤ K) (hbd_b : |uR_b| ≤ K) {φ : ℝ → ℝ} (hφ_c1 : ContDiff ℝ 1 φ)
    (hφ_l2 : MemLp (deriv φ) 2 (volume.restrict (Ioo a b)))
    {F : Finset ℝ} (hF : ∀ y ∈ F, aN < y ∧ y < bN) {c g₀ : ℝ → ℝ}
    (hv₀_bd : ∀ x ∈ Ioo a b, |φ x + stepSum F c x| ≤ K)
    (hg₀_int : IntegrableOn g₀ (Ioo a b) volume)
    (hξ₀_l2 : MemLp (fun x ↦ deriv φ x - g₀ x) 2 (volume.restrict (Ioo a b))) :
    let gNew : ℝ → ℝ := (Ioo aN bN).indicator g₀
    ∃ (uNew : L1Ioo a b) (γNew : SignedMeasure (Ioo a b)),
      MemSBV2 a b uNew ∧ MemLinftyLe a b K uNew ∧
      IntegrableOn gNew (Ioo a b) volume ∧
      γNew = bvSingularPart a b uNew + lebesgueDensityMeasure a b gNew ∧
      MemLp (fun x ↦ bvACDeriv a b uNew x - gNew x) 2 (volume.restrict (Ioo a b)) ∧
      ((uNew : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a aN)] fun _ ↦ uL) ∧
      ((uNew : ℝ → ℝ) =ᵐ[volume.restrict (Ioo bN b)] fun _ ↦ uR_b) ∧
      (∫ x in Ioo a b, |(uNew : ℝ → ℝ) x - (φ x + stepSum F c x)|) ≤
        2 * K * ((aN - a) + (b - bN)) ∧
      (∫ x in Ioo a b, |(bvACDeriv a b uNew x - gNew x) - (deriv φ x - g₀ x)|) ≤
        ∫ x in Ioo a b, (Ioo a b \ Ioo aN bN).indicator
          (fun z ↦ |deriv φ z - g₀ z|) x ∧
      (∀ B err : ℝ,
        (∫ x in Ioo a b, (deriv φ x - g₀ x) ^ 2) + c₀ * (∫ x in Ioo a b, |g₀ x|) +
          2 * (∑ y ∈ F, cohesiveF c₀ (|c y| / 2)) ≤ B →
        |φ aN - uL| ≤ err →
        |uR_b - (φ bN + stepSum F c bN)| ≤ err →
        limitEnergy a b c₀ K uNew γNew ≤ ((B + 2 * c₀ * err : ℝ) : EReal)) := by
  classical
  intro gNew
  have hab : a < b := ha.trans (habN.trans hb)
  have haN_ioo : aN ∈ Ioo a b := ⟨ha, habN.trans hb⟩
  have hbN_ioo : bN ∈ Ioo a b := ⟨ha.trans habN, hb⟩
  have hF_ioo : ∀ y ∈ F, y ∈ Ioo a b := fun y hy ↦
    ⟨ha.trans (hF y hy).1, (hF y hy).2.trans hb⟩
  let φNew : ℝ → ℝ := fun x ↦ uL - φ aN + φ (projIcc aN bN habN.le x)
  let FNew : Finset ℝ := insert aN (insert bN F)
  let cL : ℝ := φ aN - uL
  let cR : ℝ := uR_b - (φ bN + stepSum F c bN)
  let cNew : ℝ → ℝ := fun y ↦ if y = aN then cL else if y = bN then cR else c y
  let vNew : ℝ → ℝ := fun x ↦ φNew x + stepSum FNew cNew x
  have hFNew_ioo : ∀ y ∈ FNew, y ∈ Ioo a b := fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy₁
    · exact haN_ioo
    · rcases Finset.mem_insert.mp hy₁ with rfl | hy₂
      · exact hbN_ioo
      · exact hF_ioo y hy₂
  have haN_not_mem : aN ∉ insert bN F := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact habN.ne h
    · exact (hF aN h).1.ne rfl
  have hbN_not_mem : bN ∉ F := fun h ↦ (hF bN h).2.ne rfl
  have hstepNew (x : ℝ) :
      stepSum FNew cNew x =
        (if aN ≤ x then cL else 0) + (if bN ≤ x then cR else 0) + stepSum F c x := by
    dsimp [FNew]
    rw [stepSum_apply, Finset.sum_insert haN_not_mem, Finset.sum_insert hbN_not_mem,
      stepSum_apply]
    have hc_a : cNew aN = cL := ite_eq_left rfl
    have hc_b : cNew bN = cR := by dsimp [cNew]; rw [ite_eq_right habN.ne', ite_eq_left rfl]
    have hsum_eq : (∑ y ∈ F, if y ≤ x then cNew y else 0) = ∑ y ∈ F, if y ≤ x then c y else 0 :=
      Finset.sum_congr rfl fun y hy ↦ by
        dsimp [cNew]; rw [ite_eq_right (hF y hy).1.ne', ite_eq_right (hF y hy).2.ne]
    rw [hc_a, hc_b, hsum_eq]; ring
  have hvNew_left {x : ℝ} (hx : x < aN) : vNew x = uL := by
    dsimp [vNew, φNew]
    rw [projIcc_of_le_left habN.le hx.le, hstepNew, ite_eq_right hx.not_ge,
      ite_eq_right (hx.trans habN).not_ge, stepSum_apply,
      Finset.sum_eq_zero fun y hy ↦ ite_eq_right (hx.trans (hF y hy).1).not_ge]
    ring
  have hvNew_mid {x : ℝ} (hx1 : aN ≤ x) (hx2 : x < bN) : vNew x = φ x + stepSum F c x := by
    dsimp [vNew, φNew]
    rw [projIcc_of_mem habN.le ⟨hx1, hx2.le⟩, hstepNew, ite_eq_left hx1, ite_eq_right hx2.not_ge]
    dsimp [cL]; ring
  have hvNew_right {x : ℝ} (hx : bN ≤ x) : vNew x = uR_b := by
    dsimp [vNew, φNew]
    rw [projIcc_of_right_le habN.le hx, hstepNew, ite_eq_left (habN.le.trans hx), ite_eq_left hx]
    have hsum_b : stepSum F c x = stepSum F c bN := by
      rw [stepSum_apply, stepSum_apply]
      exact Finset.sum_congr rfl fun y hy ↦ by
        rw [ite_eq_left ((hF y hy).2.le.trans hx), ite_eq_left (hF y hy).2.le]
    rw [hsum_b]; dsimp [cL, cR]; ring
  have hvNew_bd : ∀ x ∈ Ioo a b, |vNew x| ≤ K := fun x hx ↦ by
    rcases lt_or_ge x aN with hx1 | hx1
    · rw [hvNew_left hx1]; exact hbd_a
    · rcases lt_or_ge x bN with hx2 | hx2
      · rw [hvNew_mid hx1 hx2]; exact hv₀_bd x hx
      · rw [hvNew_right hx2]; exact hbd_b
  have hφNew_ac : AbsolutelyContinuousOnInterval φNew a b := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ_c1.continuous_deriv le_rfl).continuousOn
    let Mnn : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
    have hlip_icc : LipschitzOnWith Mnn φ (Icc aN bN) :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hφ_c1.differentiable one_ne_zero x)
        (fun x hx ↦ show ‖deriv φ x‖ ≤ (Mnn : ℝ) from (hM x hx).trans (le_max_left M 0))
        (convex_Icc aN bN)
    have hlip_all : LipschitzWith Mnn φNew := fun x y ↦ by
      dsimp [φNew]; rw [edist_add_left]
      have h1 := hlip_icc (Subtype.coe_prop (projIcc aN bN habN.le x))
        (Subtype.coe_prop (projIcc aN bN habN.le y))
      have h2 : edist (projIcc aN bN habN.le x : ℝ) (projIcc aN bN habN.le y : ℝ) ≤
          edist x y := by
        simpa [Subtype.edist_eq] using LipschitzWith.projIcc habN.le x y
      exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
    exact (hlip_all.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hφNew_deriv_ae :
      deriv φNew =ᵐ[volume.restrict (Ioo a b)] (Ioo aN bN).indicator (deriv φ) := by
    have hne_a : ∀ᵐ x ∂volume.restrict (Ioo a b), x ≠ aN := by
      rw [ae_iff]; exact measure_mono_null (fun x hx ↦ by simpa using hx) (measure_singleton _)
    have hne_b : ∀ᵐ x ∂volume.restrict (Ioo a b), x ≠ bN := by
      rw [ae_iff]; exact measure_mono_null (fun x hx ↦ by simpa using hx) (measure_singleton _)
    filter_upwards [hne_a, hne_b] with x hxa hxb
    rcases lt_or_gt_of_ne hxa with hx1 | hx1
    · have hev : φNew =ᶠ[𝓝 x] fun _ ↦ uL := by
        filter_upwards [Iio_mem_nhds hx1] with z (hz : z < aN)
        dsimp [φNew]; rw [projIcc_of_le_left habN.le hz.le]; ring
      rw [hev.deriv_eq, deriv_const, indicator_of_notMem (by rintro ⟨h1, _⟩; linarith)]
    · rcases lt_or_gt_of_ne hxb with hx2 | hx2
      · have hx_ioo : x ∈ Ioo aN bN := ⟨hx1, hx2⟩
        have hev : φNew =ᶠ[𝓝 x] fun z ↦ (uL - φ aN) + φ z := by
          filter_upwards [isOpen_Ioo.mem_nhds hx_ioo] with z hz
          dsimp [φNew]; rw [projIcc_of_mem habN.le (Ioo_subset_Icc_self hz)]
        rw [hev.deriv_eq, deriv_const_add, indicator_of_mem hx_ioo]
      · have hev : φNew =ᶠ[𝓝 x] fun _ ↦ uL - φ aN + φ bN := by
          filter_upwards [Ioi_mem_nhds hx2] with z (hz : bN < z)
          dsimp [φNew]; rw [projIcc_of_right_le habN.le hz.le]
        rw [hev.deriv_eq, deriv_const, indicator_of_notMem (by rintro ⟨_, h2⟩; linarith)]
  have hφNew_deriv_l2 : MemLp (deriv φNew) 2 (volume.restrict (Ioo a b)) :=
    (MemLp.indicator measurableSet_Ioo.nullMeasurableSet hφ_l2).ae_eq hφNew_deriv_ae.symm
  have hgNew_int : IntegrableOn gNew (Ioo a b) volume := hg₀_int.indicator measurableSet_Ioo
  have hφ_sub_gNew_ae :
      (fun x ↦ deriv φNew x - gNew x) =ᵐ[volume.restrict (Ioo a b)]
        (Ioo aN bN).indicator (fun x ↦ deriv φ x - g₀ x) := by
    filter_upwards [hφNew_deriv_ae] with x hx
    dsimp [gNew]; rw [hx]
    by_cases hxm : x ∈ Ioo aN bN <;> simp [hxm]
  have hφ_sub_gNew_l2 :
      MemLp (fun x ↦ deriv φNew x - gNew x) 2 (volume.restrict (Ioo a b)) :=
    (MemLp.indicator measurableSet_Ioo.nullMeasurableSet hξ₀_l2).ae_eq hφ_sub_gNew_ae.symm
  have hsbvNew := ac_add_stepSum_sbv2_props (c₀ := c₀) hab hφNew_ac hφNew_deriv_l2 FNew
    hFNew_ioo cNew
  let uNew : L1Ioo a b := (memLp_one_iff_integrable.mpr hsbvNew.2.1).toLp vNew
  let γNew : SignedMeasure (Ioo a b) :=
    bvSingularPart a b uNew + lebesgueDensityMeasure a b gNew
  have huNew_ae : (uNew : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] vNew :=
    (memLp_one_iff_integrable.mpr hsbvNew.2.1).coeFn_toLp
  have huNew_sbv2 : MemSBV2 a b uNew := hsbvNew.1.congr_ae huNew_ae.symm
  have huNew_K : MemLinftyLe a b K uNew :=
    MemLinftyLe.congr_ae huNew_ae.symm (ae_restrict_of_forall_mem measurableSet_Ioo hvNew_bd)
  have huNew_ac_ae : bvACDeriv a b uNew =ᵐ[volume.restrict (Ioo a b)] deriv φNew :=
    (bvACDeriv_congr_ae huNew_ae) ▸ hsbvNew.2.2.1
  have huNew_l2 : MemLp (fun x ↦ bvACDeriv a b uNew x - gNew x) 2 (volume.restrict (Ioo a b)) :=
    hφ_sub_gNew_l2.ae_eq (huNew_ac_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have huNew_trace_a : (uNew : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a aN)] fun _ ↦ uL := by
    have hsub : Ioo a aN ⊆ Ioo a b := Ioo_subset_Ioo_right (habN.trans hb).le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huNew_ae,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    exact hx.trans (hvNew_left hmem.2)
  have huNew_trace_b : (uNew : ℝ → ℝ) =ᵐ[volume.restrict (Ioo bN b)] fun _ ↦ uR_b := by
    have hsub : Ioo bN b ⊆ Ioo a b := Ioo_subset_Ioo_left (ha.trans habN).le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huNew_ae,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    exact hx.trans (hvNew_right hmem.1.le)
  have hK_nn : 0 ≤ K := (abs_nonneg uL).trans hbd_a
  have hdiff_u_l1 : (∫ x in Ioo a b, |(uNew : ℝ → ℝ) x - (φ x + stepSum F c x)|) ≤
      2 * K * ((aN - a) + (b - bN)) := by
    let f1 : ℝ → ℝ := (Ioo a aN).indicator (fun _ ↦ 2 * K)
    let f2 : ℝ → ℝ := (Ico bN b).indicator (fun _ ↦ 2 * K)
    have hf1_int : IntegrableOn f1 (Ioo a b) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).integrableOn
    have hf2_int : IntegrableOn f2 (Ioo a b) volume :=
      ((integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))).integrableOn
    have hv₀_int : IntegrableOn (fun x ↦ φ x + stepSum F c x) (Ioo a b) volume := by
      have hv₀_props := ac_add_stepSum_sbv2_props (c₀ := c₀) hab
        (by
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hφ_c1.continuous_deriv le_rfl).continuousOn
          let Mnn : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
          have hlip : LipschitzOnWith Mnn φ (Icc a b) :=
            Convex.lipschitzOnWith_of_nnNorm_deriv_le
              (fun x _ ↦ hφ_c1.differentiable one_ne_zero x)
              (fun x hx ↦ show ‖deriv φ x‖ ≤ (Mnn : ℝ) from (hM x hx).trans (le_max_left M 0))
              (convex_Icc a b)
          exact (by simpa [uIcc_of_le hab.le] using hlip :
            LipschitzOnWith Mnn φ (uIcc a b)).absolutelyContinuousOnInterval)
        hφ_l2 F hF_ioo c
      exact hv₀_props.2.1
    have hae_vNew : (fun x ↦ |(uNew : ℝ → ℝ) x - (φ x + stepSum F c x)|)
        =ᵐ[volume.restrict (Ioo a b)] fun x ↦ |vNew x - (φ x + stepSum F c x)| :=
      huNew_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hae_vNew]
    have hle_int := integral_mono_ae (hsbvNew.2.1.sub hv₀_int).abs (hf1_int.add hf2_int)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply]
        rcases lt_or_ge x aN with hx1 | hx1
        · have htri : |vNew x - (φ x + stepSum F c x)| ≤ 2 * K :=
            (abs_sub _ _).trans (by linarith [hvNew_bd x hx, hv₀_bd x hx])
          have hf1_eq : f1 x = 2 * K := indicator_of_mem (s := Ioo a aN) ⟨hx.1, hx1⟩ _
          have hf2_nn : 0 ≤ f2 x := indicator_nonneg (fun _ _ ↦ by positivity) _
          linarith
        · rcases lt_or_ge x bN with hx2 | hx2
          · change |vNew x - (φ x + stepSum F c x)| ≤ f1 x + f2 x
            rw [hvNew_mid hx1 hx2, sub_self, abs_zero]
            exact add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)
              (indicator_nonneg (fun _ _ ↦ by positivity) _)
          · have htri : |vNew x - (φ x + stepSum F c x)| ≤ 2 * K :=
              (abs_sub _ _).trans (by linarith [hvNew_bd x hx, hv₀_bd x hx])
            have hf2_eq : f2 x = 2 * K := indicator_of_mem (s := Ico bN b) ⟨hx2, hx.2⟩ _
            have hf1_nn : 0 ≤ f1 x := indicator_nonneg (fun _ _ ↦ by positivity) _
            linarith)
    have hint1 : ∫ x in Ioo a b, f1 x = 2 * K * (aN - a) := by
      dsimp [f1]
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right (habN.trans hb).le), setIntegral_const,
        smul_eq_mul, Real.volume_real_Ioo_of_le ha.le, mul_comm]
    have hint2 : ∫ x in Ioo a b, f2 x = 2 * K * (b - bN) := by
      have hsub_ico : Ico bN b ⊆ Ioo a b := fun x hx ↦ ⟨(ha.trans habN).trans_le hx.1, hx.2⟩
      dsimp [f2]
      rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub_ico,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ico,
        max_eq_left (sub_nonneg.mpr hb.le), mul_comm]
    change (∫ x in Ioo a b, |vNew x - (φ x + stepSum F c x)|) ≤ ∫ x in Ioo a b, f1 x + f2 x
      at hle_int
    rw [integral_add hf1_int hf2_int, hint1, hint2] at hle_int
    linarith
  have hdiff_xi_l1 :
      (∫ x in Ioo a b, |(bvACDeriv a b uNew x - gNew x) - (deriv φ x - g₀ x)|) ≤
        ∫ x in Ioo a b, (Ioo a b \ Ioo aN bN).indicator (fun z ↦ |deriv φ z - g₀ z|) x := by
    have hae_diff : (fun x ↦ |(bvACDeriv a b uNew x - gNew x) - (deriv φ x - g₀ x)|)
        =ᵐ[volume.restrict (Ioo a b)]
          (Ioo a b \ Ioo aN bN).indicator (fun z ↦ |deriv φ z - g₀ z|) := by
      filter_upwards [huNew_ac_ae, hφ_sub_gNew_ae, ae_restrict_mem measurableSet_Ioo] with
        x hx1 hx2 hx_ioo
      rw [hx1, hx2]
      by_cases hxm : x ∈ Ioo aN bN
      · rw [indicator_of_mem hxm, sub_self, abs_zero,
          indicator_of_notMem (s := Ioo a b \ Ioo aN bN) (fun hm ↦ hm.2 hxm)]
      · rw [indicator_of_notMem hxm, zero_sub, abs_neg,
          indicator_of_mem (s := Ioo a b \ Ioo aN bN) ⟨hx_ioo, hxm⟩]
    exact (integral_congr_ae hae_diff).le
  have hen_bound : ∀ B err : ℝ,
      (∫ x in Ioo a b, (deriv φ x - g₀ x) ^ 2) + c₀ * (∫ x in Ioo a b, |g₀ x|) +
        2 * (∑ y ∈ F, cohesiveF c₀ (|c y| / 2)) ≤ B →
      |φ aN - uL| ≤ err → |uR_b - (φ bN + stepSum F c bN)| ≤ err →
      limitEnergy a b c₀ K uNew γNew ≤ ((B + 2 * c₀ * err : ℝ) : EReal) := by
    intro B err hB hcL hcR
    dsimp only [γNew]
    rw [limitEnergy_eq_of_admissible hc₀ ((memSBV_iff _).mp huNew_sbv2.1).1 huNew_K
      hgNew_int huNew_l2]
    have hcantor0 : bvCantorPart a b uNew = 0 :=
      (bvCantorPart_congr_ae huNew_ae).trans hsbvNew.2.2.2.1
    have hsq_le : (∫ x in Ioo a b, (bvACDeriv a b uNew x - gNew x) ^ 2) ≤
        ∫ x in Ioo a b, (deriv φ x - g₀ x) ^ 2 := by
      have hsq_eq : (∫ x in Ioo a b, (bvACDeriv a b uNew x - gNew x) ^ 2) =
          ∫ x in Ioo a b, ((Ioo aN bN).indicator (fun z ↦ deriv φ z - g₀ z) x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [huNew_ac_ae, hφ_sub_gNew_ae] with x h1 h2
        rw [h1, h2]
      rw [hsq_eq]
      refine integral_mono_ae
        (MemLp.indicator measurableSet_Ioo.nullMeasurableSet hξ₀_l2).integrable_sq
        hξ₀_l2.integrable_sq (ae_of_all _ fun x ↦ ?_)
      dsimp only
      by_cases hxm : x ∈ Ioo aN bN
      · rw [indicator_of_mem hxm]
      · rw [indicator_of_notMem hxm, sq, zero_mul]; exact sq_nonneg _
    have hg_le : ∫ x in Ioo a b, |gNew x| ≤ ∫ x in Ioo a b, |g₀ x| := by
      refine integral_mono_ae hgNew_int.abs hg₀_int.abs (ae_of_all _ fun x ↦ ?_)
      dsimp [gNew]
      by_cases hxm : x ∈ Ioo aN bN
      · rw [indicator_of_mem hxm]
      · rw [indicator_of_notMem hxm, abs_zero]; exact abs_nonneg _
    have hjump_uNew :
        (∑' x : approxJumpSet a b uNew, cohesiveF c₀ (|approxJump uNew x.1| / 2)) =
          ∑ y ∈ FNew, cohesiveF c₀ (|cNew y| / 2) := by
      have hbv_u : MemBV volume (iooOpens a b) uNew := ((memSBV_iff _).mp huNew_sbv2.1).1
      rw [tsum_subtype (approxJumpSet a b uNew) (fun x ↦ cohesiveF c₀ (|approxJump uNew x| / 2)),
        ← hsbvNew.2.2.2.2.2.2,
        tsum_subtype (approxJumpSet a b vNew) (fun x ↦ cohesiveF c₀ (|approxJump vNew x| / 2))]
      refine tsum_congr fun x ↦ ?_
      have hset := approxJumpSet_congr_ae_of_memBV hbv_u huNew_ae
      by_cases hx : x ∈ approxJumpSet a b uNew
      · rw [indicator_of_mem hx, indicator_of_mem (hset ▸ hx),
          approxJump_congr_ae_of_memBV hbv_u huNew_ae hx.1]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun hm ↦ hx (hset.symm ▸ hm))]
    have hjump_split : (∑ y ∈ FNew, cohesiveF c₀ (|cNew y| / 2)) =
        cohesiveF c₀ (|cL| / 2) + cohesiveF c₀ (|cR| / 2) +
          ∑ y ∈ F, cohesiveF c₀ (|c y| / 2) := by
      dsimp [FNew]
      rw [Finset.sum_insert haN_not_mem, Finset.sum_insert hbN_not_mem]
      have hc_a : cNew aN = cL := ite_eq_left rfl
      have hc_b : cNew bN = cR := by dsimp [cNew]; rw [ite_eq_right habN.ne', ite_eq_left rfl]
      have hsum_eq : (∑ y ∈ F, cohesiveF c₀ (|cNew y| / 2)) = ∑ y ∈ F, cohesiveF c₀ (|c y| / 2) :=
        Finset.sum_congr rfl fun y hy ↦ by
          dsimp [cNew]; rw [ite_eq_right (hF y hy).1.ne', ite_eq_right (hF y hy).2.ne]
      rw [hc_a, hc_b, hsum_eq]; ring
    have hf_cL : 2 * cohesiveF c₀ (|cL| / 2) ≤ c₀ * err :=
      (mul_le_mul_of_nonneg_left (cohesiveF_le_mul hc₀ _) zero_le_two).trans <| by
        rw [show 2 * (c₀ * (|cL| / 2)) = c₀ * |cL| by ring]
        exact mul_le_mul_of_nonneg_left hcL hc₀
    have hf_cR : 2 * cohesiveF c₀ (|cR| / 2) ≤ c₀ * err :=
      (mul_le_mul_of_nonneg_left (cohesiveF_le_mul hc₀ _) zero_le_two).trans <| by
        rw [show 2 * (c₀ * (|cR| / 2)) = c₀ * |cR| by ring]
        exact mul_le_mul_of_nonneg_left hcR hc₀
    rw [hcantor0, SignedMeasure.radonNorm_zero, mul_zero, add_zero, hjump_uNew, hjump_split]
    exact EReal.coe_le_coe_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hg_le hc₀])
  exact ⟨uNew, γNew, huNew_sbv2, huNew_K, hgNew_int, rfl, huNew_l2, huNew_trace_a,
    huNew_trace_b, hdiff_u_l1, hdiff_xi_l1, hen_bound⟩

/-- `SBV²(a, b)` recovery approximation of an admissible pair `(u, γ) ∈ BV(a, b) × 𝓜(a, b)`
matching the approximate boundary traces `u(a+)` on `(a, a + δ_n)` and `u(b-)` on `(b - δ_n, b)`
(`Remark rmk:SBV-relax-bv`, `main.tex:1491–1511`). -/
theorem exists_sbv2_recovery_approx_boundary {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    ∃ (uHat : ℕ → L1Ioo a b) (γHat : ℕ → SignedMeasure (Ioo a b))
      (gHat : ℕ → ℝ → ℝ) (δ : ℕ → ℝ),
      (∀ n, 0 < δ n ∧ a + δ n < b - δ n) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ n, MemSBV2 a b (uHat n) ∧ MemLinftyLe a b K (uHat n) ∧
        IntegrableOn (gHat n) (Ioo a b) volume ∧
        γHat n = bvSingularPart a b (uHat n) + lebesgueDensityMeasure a b (gHat n) ∧
        MemLp (fun x ↦ bvACDeriv a b (uHat n) x - gHat n x) 2
          (volume.restrict (Ioo a b))) ∧
      (∀ n, (uHat n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a (a + δ n))]
        fun _ ↦ approxRightLim u a) ∧
      (∀ n, (uHat n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (b - δ n) b)]
        fun _ ↦ approxLeftLim u b) ∧
      TendstoL1Flat a b uHat γHat u γ ∧
      limsup (fun n ↦ limitEnergy a b c₀ K (uHat n) (γHat n)) atTop ≤
        limitEnergy a b c₀ K u γ := by
  classical
  obtain ⟨uR, huR_bv, -, -, huR_rlim, huR_rc, huR_ae, -, -⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab hu
  obtain ⟨-, huR_bd⟩ := nonneg_and_abs_le_of_memLinftyLe_rc hab hK huR_rc huR_ae
  have hlim_lr := hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hu huR_bv huR_ae
  have htrace_a : approxRightLim u a = uR.rightLim a := (hlim_lr.1 a ⟨le_rfl, hab⟩).2
  have htrace_b : approxLeftLim u b = uR.leftLim b := (hlim_lr.2.1 b ⟨hab, le_rfl⟩).2
  have hbd_a : |approxRightLim u a| ≤ K := by
    rw [htrace_a]
    have hne : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
    refine le_of_tendsto ((continuous_abs.tendsto _).comp (huR_bv.tendsto_rightLim a)) ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx using huR_bd x hx
  have hbd_b : |approxLeftLim u b| ≤ K := by
    rw [htrace_b]
    have hne : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
    refine le_of_tendsto ((continuous_abs.tendsto _).comp (huR_bv.tendsto_leftLim b)) ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx using huR_bd x hx
  let E_lim : ℝ :=
    (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in Ioo a b, |g x|) +
      2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
      c₀ * (bvCantorPart a b u).radonNorm
  have hE_lim_eq : limitEnergy a b c₀ K u γ = (E_lim : EReal) := by
    rw [hγ]; exact limitEnergy_eq_of_admissible hc₀ hu hK hg hl2
  obtain ⟨φSeq, FSeq, cSeq, gHat₀, err, B_en, hφSeq_c1, hφSeq_deriv_l2, hFSeq_ioo, hv₀_bd,
    hv₀_unif, herr_lim, hgHat₀_int, hφ_sub_gHat₀_l2, hxi₀_l1_lim, hBen_lim, hBen_bound,
    uHat₀, γHat₀, huHat₀_ae, hprops₀, hconv₀, -⟩ :=
    exists_sbv2_recovery_approx_uniform hab hc₀ hu hK hg hγ hl2 huR_bv huR_rlim huR_rc huR_ae
  have hδ_ex (n : ℕ) : ∃ d : ℝ,
      0 < d ∧ d < (b - a) / 4 ∧ d < 1 / ((n : ℝ) + 1) ∧
      (∀ y ∈ FSeq n, a + d < y ∧ y < b - d) ∧
      |uR (a + d) - approxRightLim u a| < 1 / ((n : ℝ) + 1) ∧
      |uR (b - d) - approxLeftLim u b| < 1 / ((n : ℝ) + 1) := by
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    have hev_box : ∀ᶠ d in 𝓝[>] (0 : ℝ),
        0 < d ∧ d < (b - a) / 4 ∧ d < 1 / ((n : ℝ) + 1) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : (0 : ℝ) < (b - a) / 4)
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))] with d hd
      exact ⟨hd.1, hd.2.trans_le (min_le_left _ _), hd.2.trans_le (min_le_right _ _)⟩
    have hev_F : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ y ∈ FSeq n, a + d < y ∧ y < b - d := by
      rw [Filter.eventually_all_finset]
      intro y hy
      have hy_ioo := hFSeq_ioo n y hy
      have hm_pos : 0 < min (y - a) (b - y) :=
        lt_min (sub_pos.mpr hy_ioo.1) (sub_pos.mpr hy_ioo.2)
      filter_upwards [Ioo_mem_nhdsGT hm_pos] with d hd
      exact ⟨by linarith [hd.2.trans_le (min_le_left _ _)],
        by linarith [hd.2.trans_le (min_le_right _ _)]⟩
    have ht_a : Tendsto (fun d : ℝ ↦ a + d) (𝓝[>] 0) (𝓝[>] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun d : ℝ ↦ a + d) := continuous_const.add continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
        change a < a + d; linarith
    have hev_ua : ∀ᶠ d in 𝓝[>] (0 : ℝ),
        |uR (a + d) - approxRightLim u a| < 1 / ((n : ℝ) + 1) := by
      rw [htrace_a]
      have ht := ((huR_bv.tendsto_rightLim a).comp ht_a).sub_const (uR.rightLim a)
      rw [sub_self] at ht
      have h0 : Tendsto (fun d : ℝ ↦ |uR (a + d) - uR.rightLim a|) (𝓝[>] 0) (𝓝 |(0 : ℝ)|) :=
        (continuous_abs.tendsto (0 : ℝ)).comp ht
      rw [abs_zero] at h0
      exact (tendsto_order.mp h0).2 _ (by positivity)
    have ht_b : Tendsto (fun d : ℝ ↦ b - d) (𝓝[>] 0) (𝓝[<] b) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun d : ℝ ↦ b - d) := continuous_const.sub continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
        change b - d < b; linarith
    have hev_ub : ∀ᶠ d in 𝓝[>] (0 : ℝ),
        |uR (b - d) - approxLeftLim u b| < 1 / ((n : ℝ) + 1) := by
      rw [htrace_b]
      have ht := ((huR_bv.tendsto_leftLim b).comp ht_b).sub_const (uR.leftLim b)
      rw [sub_self] at ht
      have h0 : Tendsto (fun d : ℝ ↦ |uR (b - d) - uR.leftLim b|) (𝓝[>] 0) (𝓝 |(0 : ℝ)|) :=
        (continuous_abs.tendsto (0 : ℝ)).comp ht
      rw [abs_zero] at h0
      exact (tendsto_order.mp h0).2 _ (by positivity)
    exact ((hev_box.and hev_F).and (hev_ua.and hev_ub)).exists.imp fun d hd ↦
      ⟨hd.1.1.1, hd.1.1.2.1, hd.1.1.2.2, hd.1.2, hd.2.1, hd.2.2⟩
  choose δ hδ_pos hδ_quarter hδ_inv hδ_F hδ_ua hδ_ub using hδ_ex
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hδ_pos n).le) (fun n ↦ (hδ_inv n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let aN : ℕ → ℝ := fun n ↦ a + δ n
  let bN : ℕ → ℝ := fun n ↦ b - δ n
  have habN (n : ℕ) : aN n < bN n := by dsimp [aN, bN]; linarith [hδ_quarter n]
  let gHat : ℕ → ℝ → ℝ := fun n ↦ (Ioo (aN n) (bN n)).indicator (gHat₀ n)
  have hstep (n : ℕ) := boundary_clamp_step_props
    (lt_add_of_pos_right a (hδ_pos n)) (habN n) (sub_lt_self b (hδ_pos n)) hc₀ hbd_a hbd_b
    (hφSeq_c1 n) (hφSeq_deriv_l2 n) (hδ_F n) (hv₀_bd n) (hgHat₀_int n) (hφ_sub_gHat₀_l2 n)
  choose uHat γHat h_sbv h_K hg_int h_γ h_l2 h_ta h_tb h_ul1 h_xil1 h_en using hstep
  have hu_sub_tend : Tendsto (fun n ↦ uHat n - uHat₀ n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd (n : ℕ) : ‖(uHat n - uHat₀ n) - 0‖ ≤ 4 * K * δ n := by
      rw [sub_zero, L1.norm_eq_integral_norm]
      have hae_norm : (fun x ↦ ‖((uHat n - uHat₀ n : L1Ioo a b) : ℝ → ℝ) x‖)
          =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ |(uHat n : ℝ → ℝ) x - (φSeq n x + stepSum (FSeq n) (cSeq n) x)| := by
        filter_upwards [Lp.coeFn_sub (uHat n) (uHat₀ n), huHat₀_ae n] with x h1 h2
        rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs]
      rw [integral_congr_ae hae_norm]
      exact (h_ul1 n).trans_eq (by dsimp [aN, bN]; ring)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa using hδ_lim.const_mul (4 * K))
  have huHat_tend : Tendsto uHat atTop (𝓝 u) := by
    have hadd := hu_sub_tend.add hconv₀.1
    rw [zero_add] at hadd
    exact hadd.congr fun n ↦ sub_add_cancel (uHat n) (uHat₀ n)
  let ξ₀ : ℝ → ℝ := fun x ↦ bvACDeriv a b u x - g x
  have hξ₀_int : IntegrableOn (fun x ↦ |ξ₀ x|) (Ioo a b) volume := (hl2.integrable one_le_two).abs
  have hdom_tail : Tendsto (fun n ↦
      ∫ x in Ioo a b, (Ioo a b \ Ioo (aN n) (bN n)).indicator (fun x ↦ |ξ₀ x|) x)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in Ioo a b, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |ξ₀ x|) ?_ ?_ hξ₀_int ?_
    · exact Eventually.of_forall fun n ↦
        hξ₀_int.aestronglyMeasurable.indicator (measurableSet_Ioo.diff measurableSet_Ioo)
    · exact Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)]
        by_cases hx : x ∈ Ioo a b \ Ioo (aN n) (bN n)
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]; exact abs_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine tendsto_const_nhds.congr' ?_
      have hm_pos : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      filter_upwards [(tendsto_order.mp hδ_lim).2 _ hm_pos] with n hn
      have hx_in : x ∈ Ioo (aN n) (bN n) :=
        ⟨by dsimp [aN]; linarith [hn.trans_le (min_le_left _ _)],
         by dsimp [bN]; linarith [hn.trans_le (min_le_right _ _)]⟩
      exact (indicator_of_notMem (s := Ioo a b \ Ioo (aN n) (bN n)) (fun hm ↦ hm.2 hx_in) _).symm
  have hγHat_tend : Tendsto (fun n ↦ FlatMeasureIoo.ofSignedMeasure (γHat n)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := by
    rw [tendsto_flatMeasureIoo_iff]
    have hflat_diff : Tendsto (fun n ↦ flatNormIoo a b (γHat n - γHat₀ n)) atTop (𝓝 0) := by
      let B_f : ℕ → ℝ := fun n ↦
        4 * K * δ n +
          ((∫ x in Ioo a b, |(deriv (φSeq n) x - gHat₀ n x) - ξ₀ x|) +
            ∫ x in Ioo a b, (Ioo a b \ Ioo (aN n) (bN n)).indicator (fun x ↦ |ξ₀ x|) x)
      have hbd (n : ℕ) : flatNormIoo a b (γHat n - γHat₀ n) ≤ B_f n := by
        have h1 := flatNormIoo_admissible_sub_le ((memSBV_iff _).mp (h_sbv n).1).1
          (hg_int n) (h_γ n) ((memSBV_iff _).mp (hprops₀ n).1.1).1 (hgHat₀_int n)
          (hprops₀ n).2.2.1
        have hl1_u : (∫ x in Ioo a b, |(uHat n : ℝ → ℝ) x - (uHat₀ n : ℝ → ℝ) x|) ≤
            4 * K * δ n := by
          have hae : (fun x ↦ |(uHat n : ℝ → ℝ) x - (uHat₀ n : ℝ → ℝ) x|)
              =ᵐ[volume.restrict (Ioo a b)]
                fun x ↦ |(uHat n : ℝ → ℝ) x - (φSeq n x + stepSum (FSeq n) (cSeq n) x)| := by
            filter_upwards [huHat₀_ae n] with x hx; rw [hx]
          rw [integral_congr_ae hae]
          exact (h_ul1 n).trans_eq (by dsimp [aN, bN]; ring)
        have huHat₀_ac : bvACDeriv a b (uHat₀ n) =ᵐ[volume.restrict (Ioo a b)] deriv (φSeq n) :=
          bvACDeriv_ae_deriv_of_eq_add_stepSum (c₀ := c₀) hab (hφSeq_c1 n) (hφSeq_deriv_l2 n)
            (hFSeq_ioo n) (cSeq n) (huHat₀_ae n)
        have hl1_xi : (∫ x in Ioo a b,
              |(bvACDeriv a b (uHat n) x - gHat n x) - (bvACDeriv a b (uHat₀ n) x - gHat₀ n x)|) ≤
            (∫ x in Ioo a b, |(deriv (φSeq n) x - gHat₀ n x) - ξ₀ x|) +
              ∫ x in Ioo a b, (Ioo a b \ Ioo (aN n) (bN n)).indicator (fun x ↦ |ξ₀ x|) x := by
          have hae1 : (fun x ↦
                |(bvACDeriv a b (uHat n) x - gHat n x) - (bvACDeriv a b (uHat₀ n) x - gHat₀ n x)|)
              =ᵐ[volume.restrict (Ioo a b)]
                fun x ↦
                  |(bvACDeriv a b (uHat n) x - gHat n x) - (deriv (φSeq n) x - gHat₀ n x)| :=
            huHat₀_ac.mono fun x hx ↦ by dsimp only; rw [hx]
          rw [integral_congr_ae hae1]
          have h_lhs_int : IntegrableOn (fun x ↦ (Ioo a b \ Ioo (aN n) (bN n)).indicator
              (fun z ↦ |deriv (φSeq n) z - gHat₀ n z|) x) (Ioo a b) volume :=
            ((hφ_sub_gHat₀_l2 n).integrable one_le_two).abs.indicator
              (measurableSet_Ioo.diff measurableSet_Ioo)
          have h_rhs1_int : IntegrableOn (fun x ↦ |(deriv (φSeq n) x - gHat₀ n x) - ξ₀ x|)
              (Ioo a b) volume :=
            (((hφ_sub_gHat₀_l2 n).integrable one_le_two).sub (hl2.integrable one_le_two)).abs
          have h_rhs2_int : IntegrableOn (fun x ↦
              (Ioo a b \ Ioo (aN n) (bN n)).indicator (fun x ↦ |ξ₀ x|) x) (Ioo a b) volume :=
            hξ₀_int.indicator (measurableSet_Ioo.diff measurableSet_Ioo)
          have hmono : (∫ x in Ioo a b, (Ioo a b \ Ioo (aN n) (bN n)).indicator
                (fun z ↦ |deriv (φSeq n) z - gHat₀ n z|) x) ≤
              (∫ x in Ioo a b, |(deriv (φSeq n) x - gHat₀ n x) - ξ₀ x|) +
                ∫ x in Ioo a b, (Ioo a b \ Ioo (aN n) (bN n)).indicator (fun x ↦ |ξ₀ x|) x := by
            rw [← integral_add h_rhs1_int h_rhs2_int]
            refine integral_mono_ae h_lhs_int (h_rhs1_int.add h_rhs2_int)
              (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ ?_)
            dsimp only
            by_cases hm : x ∈ Ioo a b \ Ioo (aN n) (bN n)
            · rw [indicator_of_mem hm, indicator_of_mem hm]
              have htri := abs_add_le ((deriv (φSeq n) x - gHat₀ n x) - ξ₀ x) (ξ₀ x)
              rwa [sub_add_cancel] at htri
            · rw [indicator_of_notMem hm, indicator_of_notMem hm, add_zero]
              exact abs_nonneg _
          exact (h_xil1 n).trans hmono
        dsimp [B_f]; linarith
      have hB_lim : Tendsto B_f atTop (𝓝 0) := by
        simpa [B_f] using (hδ_lim.const_mul (4 * K)).add (hxi₀_l1_lim.add hdom_tail)
      exact squeeze_zero (fun _ ↦ flatNormIoo_nonneg _) hbd hB_lim
    have hγ₀_tend : Tendsto (fun n ↦ flatNormIoo a b (γHat₀ n - γ)) atTop (𝓝 0) :=
      tendsto_flatMeasureIoo_iff.mp hconv₀.2
    refine squeeze_zero (fun _ ↦ flatNormIoo_nonneg _) (fun n ↦ ?_)
      (by simpa using hflat_diff.add hγ₀_tend)
    rw [show γHat n - γ = (γHat n - γHat₀ n) + (γHat₀ n - γ) by abel]
    exact flatNormIoo_add_le _ _
  have hlimsup_le :
      limsup (fun n ↦ limitEnergy a b c₀ K (uHat n) (γHat n)) atTop ≤
        limitEnergy a b c₀ K u γ := by
    let B_new : ℕ → ℝ := fun n ↦ B_en n + 2 * c₀ * (err n + 1 / ((n : ℝ) + 1))
    have hEHat_le (n : ℕ) : limitEnergy a b c₀ K (uHat n) (γHat n) ≤ (B_new n : EReal) := by
      have haN_ioo : aN n ∈ Ioo a b :=
        ⟨lt_add_of_pos_right a (hδ_pos n), (habN n).trans (sub_lt_self b (hδ_pos n))⟩
      have hbN_ioo : bN n ∈ Ioo a b :=
        ⟨(lt_add_of_pos_right a (hδ_pos n)).trans (habN n), sub_lt_self b (hδ_pos n)⟩
      have hcL : |φSeq n (aN n) - approxRightLim u a| ≤ err n + 1 / ((n : ℝ) + 1) := by
        have hstep_a : stepSum (FSeq n) (cSeq n) (aN n) = 0 := by
          rw [stepSum_apply]
          exact Finset.sum_eq_zero fun y hy ↦ ite_eq_right (hδ_F n y hy).1.not_ge
        rw [show φSeq n (aN n) - approxRightLim u a =
            (φSeq n (aN n) + stepSum (FSeq n) (cSeq n) (aN n) - uR (aN n)) +
              (uR (aN n) - approxRightLim u a) by rw [hstep_a]; ring]
        exact (abs_add_le _ _).trans (add_le_add (hv₀_unif n (aN n) haN_ioo) (hδ_ua n).le)
      have hcR : |approxLeftLim u b - (φSeq n (bN n) + stepSum (FSeq n) (cSeq n) (bN n))| ≤
          err n + 1 / ((n : ℝ) + 1) := by
        rw [show approxLeftLim u b - (φSeq n (bN n) + stepSum (FSeq n) (cSeq n) (bN n)) =
            (approxLeftLim u b - uR (bN n)) +
              (uR (bN n) - (φSeq n (bN n) + stepSum (FSeq n) (cSeq n) (bN n))) by ring]
        have h1 : |approxLeftLim u b - uR (bN n)| ≤ 1 / ((n : ℝ) + 1) := by
          rw [abs_sub_comm]; exact (hδ_ub n).le
        have h2 : |uR (bN n) - (φSeq n (bN n) + stepSum (FSeq n) (cSeq n) (bN n))| ≤ err n := by
          rw [abs_sub_comm]; exact hv₀_unif n (bN n) hbN_ioo
        exact (abs_add_le _ _).trans (by linarith)
      exact h_en n (B_en n) (err n + 1 / ((n : ℝ) + 1)) (hBen_bound n) hcL hcR
    have hB_new_lim : Tendsto B_new atTop (𝓝 E_lim) := by
      have h0 : Tendsto (fun n ↦ 2 * c₀ * (err n + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (herr_lim.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 * c₀)
      simpa [B_new] using hBen_lim.add h0
    have hB_ereal : Tendsto (fun n ↦ (B_new n : EReal)) atTop (𝓝 (E_lim : EReal)) :=
      (continuous_coe_real_ereal.tendsto E_lim).comp hB_new_lim
    rw [hE_lim_eq, ← hB_ereal.limsup_eq]
    exact limsup_le_limsup (Filter.Eventually.of_forall hEHat_le)
  exact ⟨uHat, γHat, gHat, δ, fun n ↦ ⟨hδ_pos n, habN n⟩, hδ_lim,
    fun n ↦ ⟨h_sbv n, h_K n, hg_int n, h_γ n, h_l2 n⟩, h_ta, h_tb, ⟨huHat_tend, hγHat_tend⟩,
    hlimsup_le⟩

end Papers.arxiv_2106_06470
