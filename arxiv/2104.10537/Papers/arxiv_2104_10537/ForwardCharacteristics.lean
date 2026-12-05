module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10537.ForwardCharacteristicSlopes

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Forward Characteristic Curves: a.e. ODE, Existence/Uniqueness, and Errata Counterexamples

Proves the a.e. characteristic ODE `HasDerivAt X (velocity ... (X t) t) t` on `(t₀, T)` and
measurability of `velocity (X t) t` (`arXiv:2104.10537v1`, Lemma ``), establishes
canonical existence and uniqueness of `forwardCharCurve` whenever `G(0, τ) < F(0, τ)` (including
`u₀ ≥ 0`), and provides explicit rational counterexamples to unconditional uniqueness at `x = 0`
and unconditional global existence.

## Formalization Notes

- Lemma `` (`IBV_PGD_ArXiv18_04_21.tex`, lines 580--582) states existence and
  uniqueness unconditionally for all `t₁ > 0`. At `x₁ = 0` inside a boundary rarefaction
  (`G(0, t₁) < F(0, t₁)`), infinitely many rays `X_α(t) = α(t - t₁)` satisfy `IsForwardCharCurve`
  (`erratum_curves_bdry_rarefaction_nonunique`). Across negative-velocity crossings where `F < G`
  reverts to `G < F`, `(1/100, 11/10)` admits no `IsForwardCharCurveOn` up to `t = 3`
  (`erratum_curves_crossing_nonexistence`). Existence and uniqueness hold for all `x₁, t₁ > 0`
  when `∀ τ > 0, G(0, τ) < F(0, τ)`, while Lipschitz continuity and right-derivative formulas hold
  unconditionally.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology NNReal

namespace Papers.arxiv_2104_10537

section ForwardODEAndExistence

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
/-- Points `t` where `F(0, t) = G(0, t)` immediately followed by a right neighborhood of `F < G`
form a countable set. -/
theorem countable_zero_eq_of_eventually_init_lt :
    ({t | initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ),
        initPotential ρ₀ u₀ 0 s < bdryPotential ρ_b u_b 0 s} : Set ℝ).Countable := by
  classical
  let E : Set ℝ := {t | initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t ∧
    ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), initPotential ρ₀ u₀ 0 s < bdryPotential ρ_b u_b 0 s}
  choose δ hδ_pos hδ_lt using fun t (ht : t ∈ E) ↦ ht.2
  let J (t : ℝ) : Set ℝ := if ht : t ∈ E then Set.Ioo t (t + δ t ht) else ∅
  have hdisj : E.PairwiseDisjoint J := by
    intro t₁ ht₁ t₂ ht₂ hne; dsimp only [Function.onFun, J]; split_ifs
    rw [Set.disjoint_left]; intro s hs₁ hs₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact absurd ht₂.1 (hδ_lt t₁ ht₁ t₂ ⟨h12, hs₂.1.trans hs₁.2⟩).ne
    · exact absurd ht₁.1 (hδ_lt t₂ ht₂ t₁ ⟨h21, hs₁.1.trans hs₂.2⟩).ne
  exact hdisj.countable_of_isOpen
    (fun t ht ↦ by dsimp only [J]; split_ifs; exact isOpen_Ioo)
    (fun t ht ↦ by dsimp only [J]; split_ifs; exact ⟨t + δ t ht / 2,
      by linarith [hδ_pos t ht], by linarith [hδ_pos t ht]⟩)

/-- Whenever a nonnegative curve `X` avoids `G(0, s) < F(0, s)` at its boundary-contact times, any
non-right-isolated contact point with `F(0, t) = G(0, t)` outside the countable departure set
has `velocity 0 t = 0`. -/
theorem velocity_zero_eq_zero_of_not_eventually_pos {X : ℝ → ℝ} {t₀ T t : ℝ} (ht₀ : 0 < t₀)
    (ht : t ∈ Set.Ioo t₀ T) (hX_nn : ∀ s ∈ Set.Icc t₀ T, 0 ≤ X s)
    (hX0_le : ∀ s ∈ Set.Ioo t₀ T, X s = 0 →
      initPotential ρ₀ u₀ 0 s ≤ bdryPotential ρ_b u_b 0 s)
    (hx0 : X t = 0) (hFeq : initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t)
    (hnot_ev : ¬ ∀ᶠ s in 𝓝[>] t, 0 < X s)
    (hnot_E : ¬ ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ),
      initPotential ρ₀ u₀ 0 s < bdryPotential ρ_b u_b 0 s) :
    velocity ρ₀ u₀ ρ_b u_b (X t) t = 0 := by
  have ht_pos : 0 < t := ht₀.trans ht.1
  have hτ0 {s : ℝ} (hs : 0 ≤ s) :=
    tauMax_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs
  let Num : ℝ := (∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) +
    ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η
  have hNum0 : Num = 0 := by
    rcases lt_trichotomy Num 0 with hneg | hzero | hpos
    · exfalso; apply hnot_E
      obtain ⟨M_b, _, hub_le⟩ := exists_pos_ub_le hub_bdd
      obtain ⟨C_ρb, hC_ρb⟩ := isBounded_iff_forall_norm_le.mp
        (hρb_bdd T (ht₀.le.trans (ht.1.trans ht.2).le))
      let C_b : ℝ := max 0 (C_ρb * M_b ^ 2)
      refine ⟨min (T - t) ((-Num) / (2 * (C_b + 1))),
        lt_min (sub_pos.mpr ht.2) (div_pos (neg_pos.mpr hneg) (by positivity)), fun s hs ↦ ?_⟩
      have hsT : s ≤ T := by linarith [hs.2, min_le_left (T - t) ((-Num) / (2 * (C_b + 1)))]
      have hyM := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
      have hF_bd : initPotential ρ₀ u₀ 0 s - initPotential ρ₀ u₀ 0 t ≤
          (s - t) * ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η := by
        have h1 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hyM 0 s
        have h2 := initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
        have h3 := initPotentialFun_sub_time hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hyM 0 s t; linarith
      have hG_bd : -(s - t) * (∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) - C_b * (s - t) ^ 2 ≤
          bdryPotential ρ_b u_b 0 s - bdryPotential ρ_b u_b 0 t := by
        have hGs :=
          bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl s
        have hGt :=
          bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl t
        rw [hτ0 (ht_pos.le.trans hs.1.le)] at hGs; rw [hτ0 ht_pos.le] at hGt
        have hsub_τ := bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd
          ht_pos.le (ht_pos.le.trans hs.1.le) 0 s
        have hsub_t := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd ht_pos.le 0 s t
        have hint_lo : -(C_b * (s - t) ^ 2) ≤
            ∫ η in t..s, (0 - u_b η * (s - η)) * ρ_b η * u_b η := by
          rw [show -(C_b * (s - t) ^ 2) = ∫ _ in t..s, -(C_b * (s - t)) from by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
          refine intervalIntegral.integral_mono_on hs.1.le intervalIntegrable_const
            (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd
              0 s ht_pos.le (ht_pos.le.trans hs.1.le)) fun η hη ↦ ?_
          have hη0 : 0 ≤ η := ht_pos.le.trans hη.1
          have hρ_le : ρ_b η ≤ C_ρb := (Real.norm_eq_abs _ ▸ (abs_of_pos (hρb_pos η hη0))).symm ▸
            hC_ρb _ ⟨η, ⟨hη0, hη.2.trans hsT⟩, rfl⟩
          have hprod_le : ρ_b η * u_b η ^ 2 ≤ C_b := (mul_le_mul hρ_le
            (pow_le_pow_left₀ (hub_pos η hη0).le (hub_le η hη0) 2)
            (sq_nonneg _) (le_trans (hρb_pos η hη0).le hρ_le)).trans (le_max_right _ _)
          nlinarith [mul_le_mul (show s - η ≤ s - t by linarith [hη.1]) hprod_le
            (mul_nonneg (hρb_pos η hη0).le (sq_nonneg (u_b η))) (sub_nonneg.mpr hs.1.le)]
        linarith
      have hCb_small : Num + C_b * (s - t) < 0 := by
        have h1 : s - t < (-Num) / (2 * (C_b + 1)) := by
          linarith [hs.2, min_le_right (T - t) ((-Num) / (2 * (C_b + 1)))]
        have hC_nn : 0 ≤ C_b := le_max_left _ _
        nlinarith [mul_lt_mul_of_pos_left h1 (by positivity : 0 < C_b + 1),
          div_mul_cancel₀ (-Num) (by positivity : (2 * (C_b + 1)) ≠ 0)]
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hs.1) hCb_small]
    · exact hzero
    · exfalso; apply hnot_ev
      have hp_lim : Tendsto (fun s : ℝ ↦ ((0 : ℝ), s)) (𝓝[>] t) (𝓝 (0, t)) :=
        tendsto_const_nhds.prodMk_nhds (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
      have hy_lim : Tendsto (fun s ↦ yMin ρ₀ u₀ 0 s) (𝓝[>] t) (𝓝 (yMax ρ₀ u₀ 0 t)) :=
        tendsto_order.mpr ⟨fun a ha ↦ eventually_mem_nhdsWithin.mono fun s hs ↦
            ha.trans_le (yMax_zero_le_yMin_zero_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
              ht_pos hs),
          fun b hb ↦ (hp_lim.eventually (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos
            hρ₀_bdd hu₀_bdd (0, t) b hb)).mono fun s hs ↦
              (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 s).trans_lt hs⟩
      have hnum_lim : Tendsto (fun s ↦ (∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) +
          ∫ η in (0 : ℝ)..yMin ρ₀ u₀ 0 s, (u₀ * ρ₀) η) (𝓝[>] t) (𝓝 Num) :=
        tendsto_const_nhds.add (tendsto_primitive_comp (fun _ hy ↦
          intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy) hy_lim
          (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t)
          (Eventually.of_forall fun s ↦ yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 s))
      filter_upwards [Ioo_mem_nhdsGT ht.2, hnum_lim.eventually (lt_mem_nhds hpos)]
        with s hs hsum_pos
      refine (hX_nn s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩).lt_of_ne' fun hXs ↦ ?_
      have hFG_le := hX0_le s ⟨ht.1.trans hs.1, hs.2⟩ hXs
      have hym := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 s
      have hF_bd : (s - t) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ 0 s, u₀ η * ρ₀ η ≤
          initPotential ρ₀ u₀ 0 s - initPotential ρ₀ u₀ 0 t := by
        have h1 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hym 0 t
        have h2 := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 s
        have h3 := initPotentialFun_sub_time hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hym 0 s t; linarith
      have hG_bd : bdryPotential ρ_b u_b 0 s - bdryPotential ρ_b u_b 0 t ≤
          -(s - t) * ∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2 := by
        have h1 :=
          bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht_pos.le s
        have h2 :=
          bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl t
        rw [hτ0 ht_pos.le] at h2
        have h3 := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd ht_pos.le 0 s t
        linarith
      dsimp only [Pi.mul_apply] at hsum_pos; nlinarith [mul_pos (sub_pos.mpr hs.1) hsum_pos]
  rw [hx0, velocity_zero_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos hFeq,
    show (∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) + ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η =
      Num from rfl, hNum0, zero_div]

/-- Almost-everywhere characteristic ODE `HasDerivAt X (velocity ... (X t) t) t` on `(t₀, T)`. -/
theorem ae_hasDerivAt_velocity_of_monotoneOn_charTriangle {X : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (htT : t₀ < T) (hX_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ X t)
    (hmono : MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Icc t₀ T)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo t₀ T)),
      HasDerivAt X (velocity ρ₀ u₀ ρ_b u_b (X t) t) t := by
  classical
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_monotoneOn_charTriangle hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    (fun s (hs : s ∈ Set.Icc t₀ T) ↦ ht₀.trans_le hs.1) hX_nn hmono
  obtain ⟨g, hg_lip, hg_eq⟩ := hK.extend_real
  have hE_cnt :
      ({t | initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t ∧
        ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ),
          initPotential ρ₀ u₀ 0 s < bdryPotential ρ_b u_b 0 s} : Set ℝ).Countable :=
    countable_zero_eq_of_eventually_init_lt
  have himp_le : ∀ s ∈ Set.Ioo t₀ T, X s = 0 →
      initPotential ρ₀ u₀ 0 s ≤ bdryPotential ρ_b u_b 0 s := fun s hs hXs ↦ by
    by_contra! hG
    have hmem : (X t₀, t₀) ∈ charTriangle ρ₀ u₀ ρ_b u_b 0 s := hXs ▸ hmono ⟨le_rfl, htT.le⟩
      ⟨hs.1.le, hs.2.le⟩ hs.1.le (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (X t₀) t₀)
    rw [charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (ht₀.trans hs.1).le hG, Set.mem_singleton_iff] at hmem
    linarith [(Prod.ext_iff.mp hmem).2, hs.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (hE_cnt.measure_zero volume)),
    ae_restrict_of_ae hg_lip.ae_differentiableAt_real] with t ht htE hgd
  have ht_pos : 0 < t := ht₀.trans ht.1
  have hX_has : HasDerivAt X (deriv X t) t :=
    (hgd.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem ht).mono fun s hs ↦
      hg_eq ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
  have hmono_t := hmono.mono (Set.Icc_subset_Icc_left ht.1.le)
  have hX_nn_t : ∀ s ∈ Set.Icc t T, 0 ≤ X s := fun s hs ↦ hX_nn s ⟨ht.1.le.trans hs.1, hs.2⟩
  have hof_right : HasDerivWithinAt X (velocity ρ₀ u₀ ρ_b u_b (X t) t) (Set.Ici t) t →
      HasDerivAt X (velocity ρ₀ u₀ ρ_b u_b (X t) t) t := fun hr ↦ by
    rwa [← UniqueDiffWithinAt.eq_deriv (Set.Ici t) (uniqueDiffWithinAt_Ici t)
      hX_has.hasDerivWithinAt hr]
  have hdrv := fun hb ↦ hof_right (hasDerivWithinAt_velocity_of_monotoneOn_charTriangle hρ₀_meas
    hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    ht_pos ht.2 hX_nn_t hmono_t hb)
  rcases (hX_nn t ⟨ht.1.le, ht.2.le⟩).eq_or_lt with hx0 | hx_pos
  · rcases lt_trichotomy (initPotential ρ₀ u₀ 0 t) (bdryPotential ρ_b u_b 0 t) with
      hF | hFeq | hG
    · exact hdrv (Or.inr (Or.inl hF))
    · by_cases hev : ∀ᶠ s in 𝓝[>] t, 0 < X s
      · exact hdrv (Or.inr (Or.inr ⟨hFeq, hev⟩))
      · have hmin : IsLocalMin X t := (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦
          hx0 ▸ hX_nn s ⟨hs.1.le, hs.2.le⟩
        have hvel0 := velocity_zero_eq_zero_of_not_eventually_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ ht hX_nn himp_le hx0.symm
          hFeq hev fun h ↦ htE ⟨hFeq, h⟩
        rwa [hvel0, ← hmin.deriv_eq_zero]
    · exact absurd (himp_le t ht hx0.symm) (not_le_of_gt hG)
  · exact hdrv (Or.inl hx_pos)

theorem IsForwardCharCurve.ae_hasDerivAt {x₁ t₁ : ℝ} {X : ℝ → ℝ} (ht₁ : 0 < t₁)
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi t₁)), HasDerivAt X (velocity ρ₀ u₀ ρ_b u_b (X t) t) t := by
  have hi : Set.Ioi t₁ = ⋃ n : ℕ, Set.Ioo t₁ (t₁ + (n + 1 : ℝ)) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - t₁); ⟨n, ht, by linarith⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [hi, ae_restrict_iUnion_iff]; intro n
  exact ae_hasDerivAt_velocity_of_monotoneOn_charTriangle hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₁ (by linarith : t₁ < t₁ + (n + 1 : ℝ))
    (fun _ hs ↦ hX.nonneg hs.1) (hX.monotoneOn.mono fun _ hs ↦ hs.1)

/-- Measurability of `t ↦ if t ∈ s then velocity ... (X t) t else 0` along a nonnegative
continuous curve on a measurable set `s ⊆ (0, ∞)`. -/
theorem measurable_velocity_comp_of_continuousOn {X : ℝ → ℝ} {s : Set ℝ}
    [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) (hs_pos : s ⊆ Set.Ioi 0) (hX_nn : ∀ t ∈ s, 0 ≤ X t)
    (hX_cont : ContinuousOn X s) :
    Measurable (fun t ↦ if t ∈ s then velocity ρ₀ u₀ ρ_b u_b (X t) t else 0) := by
  have hm_s : Measurable (s.domRestrict X) :=
    (continuousOn_iff_continuous_domRestrict.mp hX_cont).measurable
  have hm_ext : Measurable (fun t ↦ if t ∈ s then X t else 0) := by
    classical
    intro U hU
    have him : MeasurableSet (Subtype.val '' (s.domRestrict X ⁻¹' U)) :=
      (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hm_s hU)
    have heq : (fun t ↦ if t ∈ s then X t else 0) ⁻¹' U =
        if (0 : ℝ) ∈ U then (Subtype.val '' (s.domRestrict X ⁻¹' U)) ∪ sᶜ
        else Subtype.val '' (s.domRestrict X ⁻¹' U) := by
      ext t; by_cases h0 : (0 : ℝ) ∈ U <;> by_cases ht : t ∈ s <;> simp [h0, ht]
    rw [heq]; split_ifs; exacts [him.union hs.compl, him]
  have hm_v := (measurable_ite_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp (hm_ext.prodMk measurable_id)
  have heq : (fun t ↦ if t ∈ s then velocity ρ₀ u₀ ρ_b u_b (X t) t else 0) =
      fun t ↦ if t ∈ s then (if 0 ≤ (if t ∈ s then X t else 0) ∧ 0 < t then
        velocity ρ₀ u₀ ρ_b u_b (if t ∈ s then X t else 0) t else 0) else 0 := by
    ext t
    by_cases ht : t ∈ s
    · simp [ht, hX_nn t ht, Set.mem_Ioi.mp (hs_pos ht)]
    · simp [ht]
  rw [heq]; exact Measurable.ite hs hm_v measurable_const

theorem IsForwardCharCurve.measurable_velocity_comp {x₁ t₁ : ℝ} {X : ℝ → ℝ} (ht₁ : 0 < t₁)
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) :
    Measurable (fun t ↦ if t ∈ Set.Ici t₁ then velocity ρ₀ u₀ ρ_b u_b (X t) t else 0) := by
  simpa using measurable_velocity_comp_of_continuousOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd measurableSet_Ici
    (fun _ ht ↦ ht₁.trans_le ht) (fun _ ht ↦ hX.nonneg ht)
    (hX.continuousOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos
      hub_pos hρb_bdd hub_bdd ht₁)

/-! ### 4. Existence and Uniqueness of Forward Characteristic Curves -/

/-- Uniqueness of the apex `x ≥ 0` whose time-`t` triangle contains `(x₁, t₁) ∈ (0, ∞)²`. -/
theorem eq_forwardCharCurve_of_mem_charTriangle {x₁ t₁ x t : ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (hx : 0 ≤ x) (ht : 0 < t) (hmem : (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b x t) :
    x = forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t := by
  have heq : {z ∈ Set.Ici 0 | (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b z t} = {x} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz, hzmem⟩ ↦ ?_, fun hzx ↦ hzx ▸ ⟨hx, hmem⟩⟩
    by_contra hne
    have hemp := (subsingleton_charTriangle_inter_boundary_of_ne hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hz hx hne).2
    exact Set.eq_empty_iff_forall_notMem.mp hemp (x₁, t₁) ⟨⟨hzmem, hmem⟩, hx₁, ht₁⟩
  rw [forwardCharCurve_def, heq, csInf_singleton]

theorem mem_charTriangle_forwardCharCurve {x₁ t₁ t : ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (htt : t₁ ≤ t) :
    0 ≤ forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t ∧
      (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b (forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t) t := by
  have ht : 0 < t := ht₁.trans_le htt
  have hcov : (x₁, t₁) ∈ ⋃ z ∈ Set.Ici 0, charTriangle ρ₀ u₀ ρ_b u_b z t := by
    rw [iUnion_charTriangle_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd ht]; exact ⟨hx₁.le, ht₁.le, htt⟩
  obtain ⟨z, hz, hmem⟩ := Set.mem_iUnion₂.mp hcov
  have hzx := eq_forwardCharCurve_of_mem_charTriangle hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ hz ht hmem
  rw [← hzx]; exact ⟨hz, hmem⟩

theorem forwardCharCurve_pos_of_bdry_lt {x₁ t₁ t : ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (htt : t₁ ≤ t) (hG : bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t) :
    0 < forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t := by
  obtain ⟨hnn, hmem⟩ := mem_charTriangle_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ htt
  refine hnn.lt_of_ne' fun h0 ↦ ?_
  rw [h0, charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    (ht₁.trans_le htt).le hG, Set.mem_singleton_iff] at hmem
  exact hx₁.ne' (Prod.ext_iff.mp hmem).1

theorem eq_forwardCharCurve_of_isForwardCharCurveOn {x₁ t₁ T : ℝ} {X : ℝ → ℝ} (hx₁ : 0 < x₁)
    (ht₁ : 0 < t₁) (hX : IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ T) : X t = forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t :=
  eq_forwardCharCurve_of_mem_charTriangle hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ (hX.nonneg ht) (ht₁.trans_le ht.1)
    (hX.eq_at ▸ hX.mem_charTriangle ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

theorem eq_forwardCharCurve_of_isForwardCharCurve {x₁ t₁ : ℝ} {X : ℝ → ℝ} (hx₁ : 0 < x₁)
    (ht₁ : 0 < t₁) (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) {t : ℝ} (ht : t₁ ≤ t) :
    X t = forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t :=
  eq_forwardCharCurve_of_isForwardCharCurveOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ hX.isForwardCharCurveOn ⟨ht, le_rfl⟩

theorem IsForwardCharCurve.eqOn_of_pos {x₁ t₁ : ℝ} {X₁ X₂ : ℝ → ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (hX₁ : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X₁)
    (hX₂ : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X₂) : Set.EqOn X₁ X₂ (Set.Ici t₁) := fun _ ht ↦
  (eq_forwardCharCurve_of_isForwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ hX₁ ht).trans
    (eq_forwardCharCurve_of_isForwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ hX₂ ht).symm

theorem isForwardCharCurveOn_forwardCharCurve {x₁ t₁ T : ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (hbd0 : ∀ τ ∈ Set.Ioc 0 T, bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ) :
    IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T (forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁) := by
  rw [isForwardCharCurveOn_iff]
  refine ⟨forwardCharCurve_self hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd hx₁.le ht₁,
    fun t ht ↦ (mem_charTriangle_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ ht.1).1,
    fun s hs t ht hst ↦ ?_⟩
  rcases hst.eq_or_lt with rfl | hlt; · exact Subset.rfl
  have hs_pos := ht₁.trans_le hs.1; have ht_pos := hs_pos.trans hlt
  have hxs_pos := forwardCharCurve_pos_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ hs.1 (hbd0 s ⟨hs_pos, hs.2⟩)
  have hxt_pos := forwardCharCurve_pos_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ ht.1 (hbd0 t ⟨ht_pos, ht.2⟩)
  have hmem_s := (mem_charTriangle_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ hs.1).2
  have hmem_t := (mem_charTriangle_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ ht.1).2
  rcases charTriangle_subset_or_subset_of_inter_interior hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hxs_pos hs_pos hxt_pos ht_pos
      (fun τ hτ ↦ (hbd0 τ ⟨hτ.1, hτ.2.trans (max_le hs.2 ht.2)⟩).le)
      ⟨(x₁, t₁), ⟨hmem_s, hmem_t⟩, hx₁, ht₁⟩ with hsub | hsup
  · exact hsub
  · exfalso
    exact hlt.not_ge (charTriangle_subset_Ici_prod_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hxs_pos.le hs_pos.le
        (hsup (self_mem_charTriangle ρ₀ u₀ ρ_b u_b _ t))).2.2

theorem isForwardCharCurve_forwardCharCurve {x₁ t₁ : ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (hbd0 : ∀ τ > 0, bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ) :
    IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ (forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁) := by
  rw [isForwardCharCurve_iff]
  exact ⟨forwardCharCurve_self hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd hx₁.le ht₁,
    fun _ ht ↦ (mem_charTriangle_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ ht).1,
    fun _ hs _ ht hst ↦ (isForwardCharCurveOn_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁
      (fun τ hτ ↦ hbd0 τ hτ.1)).monotoneOn ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst⟩

theorem isForwardCharCurve_forwardCharCurve_of_u₀_nonneg {x₁ t₁ : ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (hu₀_nn : ∀ y ≥ 0, 0 ≤ u₀ y) :
    IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ (forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁) :=
  isForwardCharCurve_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ fun _ hτ ↦
      bdryPotential_zero_lt_initPotential_zero_of_u₀_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_nn hτ

theorem forwardCharCurve_hasDerivWithinAt {x₁ t₁ t : ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (htt : t₁ ≤ t) (hbd0 : ∀ τ > 0, bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ) :
    HasDerivWithinAt (forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁)
      (velocity ρ₀ u₀ ρ_b u_b (forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t) t) (Set.Ici t) t :=
  (isForwardCharCurve_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ hbd0).hasDerivWithinAt hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₁ htt
    (Or.inl (forwardCharCurve_pos_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ htt (hbd0 t (ht₁.trans_le htt))))

theorem forwardCharCurve_ae_hasDerivAt {x₁ t₁ : ℝ} (hx₁ : 0 < x₁) (ht₁ : 0 < t₁)
    (hbd0 : ∀ τ > 0, bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi t₁)),
      HasDerivAt (forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁)
        (velocity ρ₀ u₀ ρ_b u_b (forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t) t) t :=
  (isForwardCharCurve_forwardCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht₁ hbd0).ae_hasDerivAt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₁

end ForwardODEAndExistence

/-! ### 5. Counterexamples to Unconditional Uniqueness and Existence -/

private lemma integral_affine_ex (a b c₁ c₀ : ℝ) :
    (∫ η in a..b, (c₁ * η + c₀)) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  have hderiv : ∀ η ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ c₁ / 2 * s ^ 2 + c₀ * s) (c₁ * η + c₀) η := fun η _ ↦ by
    have h := (((hasDerivAt_id η).mul (hasDerivAt_id η)).const_mul (c₁ / 2)).add
      ((hasDerivAt_id η).const_mul c₀)
    exact (h.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext s; simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun η : ℝ ↦ c₁ * η + c₀).intervalIntegrable a b)]; ring

private lemma rarefBdry_eval {x t τ : ℝ} (hτ : 0 ≤ τ) :
    let ρ_b : ℝ → ℝ := fun _ ↦ 1; let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 2 else 1
    bdryPotentialFun ρ_b u_b τ x t =
      if τ ≤ 1 then 2 * τ ^ 2 + (2 * x - 4 * t) * τ
      else (2 + 2 * x - 4 * t) + ((τ ^ 2 - 1) / 2 + (x - t) * (τ - 1)) := by
  intro ρ_b u_b
  have hle1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      bdryPotentialFun ρ_b u_b s x t = 2 * s ^ 2 + (2 * x - 4 * t) * s := fun s hs ↦ by
    rw [bdryPotentialFun_apply, intervalIntegral.integral_of_le hs.1]
    have hc : (∫ η in Set.Ioc 0 s, (x - u_b η * (t - η)) * ρ_b η * u_b η) =
        ∫ η in Set.Ioc 0 s, (4 * η + (2 * x - 4 * t)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ by
        dsimp only [u_b, ρ_b]; rw [ite_eq_left (hη.2.trans hs.2)]; ring
    rw [hc, ← intervalIntegral.integral_of_le hs.1, integral_affine_ex]; ring
  split_ifs with hτ1
  · exact hle1 τ ⟨hτ, hτ1⟩
  · push Not at hτ1
    have h1 := hle1 1 ⟨zero_le_one, le_rfl⟩
    have hρ_b : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R) := fun _ _ ↦
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ_b]⟩
    have hu_b : Bornology.IsBounded (u_b '' Set.Ici 0) := isBounded_iff_forall_norm_le.mpr
      ⟨2, by rintro _ ⟨_, _, rfl⟩; dsimp only [u_b]; split_ifs <;> norm_num⟩
    have hsub := bdryPotentialFun_sub_eq_intervalIntegral measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const) hρ_b hu_b
      zero_le_one hτ x t
    have hc : (∫ η in (1 : ℝ)..τ, (x - u_b η * (t - η)) * ρ_b η * u_b η) =
        ∫ η in (1 : ℝ)..τ, (1 * η + (x - t)) := by
      rw [intervalIntegral.integral_of_le hτ1.le, intervalIntegral.integral_of_le hτ1.le]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ by
        dsimp only [u_b, ρ_b]; rw [ite_eq_right (not_le.mpr hη.1)]; ring
    rw [hc, integral_affine_ex] at hsub; linarith

/-- Explicit piecewise-constant rational counterexample showing non-uniqueness in Lemma
`lem:curves` at `x₁ = 0` inside a boundary rarefaction. -/
theorem erratum_curves_bdry_rarefaction_nonunique :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1; let u₀ : ℝ → ℝ := fun _ ↦ 3
    let ρ_b : ℝ → ℝ := fun _ ↦ 1; let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 2 else 1
    let X₁ : ℝ → ℝ := fun t ↦ t - 1; let X₂ : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧ Measurable ρ_b ∧ Measurable u_b ∧
      (∀ t ≥ 0, 0 < ρ_b t) ∧ (∀ t ≥ 0, 0 < u_b t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧ IsForwardCharCurve ρ₀ u₀ ρ_b u_b 0 1 X₁ ∧
      IsForwardCharCurve ρ₀ u₀ ρ_b u_b 0 1 X₂ ∧ X₁ 2 ≠ X₂ 2 := by
  intro ρ₀ u₀ ρ_b u_b X₁ X₂
  have hρ₀_m : Measurable ρ₀ := measurable_const; have hu₀_m : Measurable u₀ := measurable_const
  have hρ₀_p : ∀ x ≥ 0, 0 < ρ₀ x := fun _ _ ↦ zero_lt_one
  have hρ₀_b : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ₀]⟩
  have hu₀_b : Bornology.IsBounded (u₀ '' Set.Ici 0) :=
    isBounded_iff_forall_norm_le.mpr ⟨3, by rintro _ ⟨_, _, rfl⟩; norm_num [u₀]⟩
  have hρb_m : Measurable ρ_b := measurable_const
  have hub_m : Measurable u_b := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hρb_p : ∀ t ≥ 0, 0 < ρ_b t := fun _ _ ↦ zero_lt_one
  have hub_p : ∀ t ≥ 0, 0 < u_b t := fun t _ ↦ by dsimp only [u_b]; split_ifs <;> norm_num
  have hρb_b : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ_b]⟩
  have hub_b : Bornology.IsBounded (u_b '' Set.Ici 0) := isBounded_iff_forall_norm_le.mpr
    ⟨2, by rintro _ ⟨_, _, rfl⟩; dsimp only [u_b]; split_ifs <;> norm_num⟩
  have hF0 {x t : ℝ} (ht : 1 ≤ t) (hx : x ≤ 2 * (t - 1)) : initPotential ρ₀ u₀ x t = 0 := by
    refine le_antisymm (initPotential_nonpos hρ₀_m hu₀_m hρ₀_p hρ₀_b hu₀_b x t)
      (le_csInf ⟨0, 0, le_rfl, initPotentialFun_zero _ _ _ _⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩; dsimp only
    rw [initPotentialFun_apply, intervalIntegral.integral_of_le hy]
    have hc : (∫ η in Set.Ioc 0 y, (t * u₀ η + η - x) * ρ₀ η) =
        ∫ η in Set.Ioc 0 y, (1 * η + (3 * t - x)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η _ ↦ by dsimp [u₀, ρ₀]; ring
    have h3 : 0 ≤ 3 * t - x := by linarith
    have hy0 : 0 ≤ y := hy
    rw [hc, ← intervalIntegral.integral_of_le hy, integral_affine_ex]
    nlinarith [sq_nonneg y, mul_nonneg h3 hy0]
  have hΔ_seg {x t : ℝ} (ht : 1 ≤ t) (hx_lo : t - 1 ≤ x) (hx_hi : x ≤ 2 * (t - 1)) :
      charTriangle ρ₀ u₀ ρ_b u_b x t = convexHull ℝ {(x, t), (0, 1)} := by
    have hG_eq : bdryPotential ρ_b u_b x t = 2 + 2 * x - 4 * t := by
      refine IsLeast.csInf_eq ⟨⟨1, zero_le_one, by
          dsimp only; rw [rarefBdry_eval zero_le_one]; norm_num; ring⟩, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [rarefBdry_eval hτ]; split_ifs with hτ1
      · have : 2 * τ ^ 2 + (2 * x - 4 * t) * τ - (2 + 2 * x - 4 * t) =
            (1 - τ) * ((4 * t - 2 * x - 2) - 2 * τ) := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ1)
          (show 0 ≤ (4 * t - 2 * x - 2) - 2 * τ by linarith)]
      · push Not at hτ1
        have : (2 + 2 * x - 4 * t) + ((τ ^ 2 - 1) / 2 + (x - t) * (τ - 1)) -
            (2 + 2 * x - 4 * t) = (τ - 1) * ((τ + 1) / 2 + x - t) := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ1.le) (show 0 ≤ (τ + 1) / 2 + x - t by linarith)]
    have harg : bdryArgmin ρ_b u_b x t = {1} := by
      ext τ; simp only [mem_bdryArgmin_iff, hG_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hτ, heq⟩ ↦ ?_, fun h ↦ h ▸ ⟨zero_le_one, by
        rw [rarefBdry_eval zero_le_one]; norm_num; ring⟩⟩
      rw [rarefBdry_eval hτ] at heq; split_ifs at heq with hτ1
      · rcases mul_eq_zero.mp (by linarith : (1 - τ) * ((2 * t - x - 1) - τ) = 0) with
          h0 | h0 <;> linarith
      · push Not at hτ1
        linarith [mul_pos (sub_pos.mpr hτ1) (show 0 < (τ + 1) / 2 + x - t by linarith)]
    have hGF : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t := by
      rw [hG_eq, hF0 ht hx_hi]; linarith
    have hτm : tauMin ρ_b u_b x t = 1 := by rw [tauMin_def, harg, csInf_singleton]
    have hτM : tauMax ρ_b u_b x t = 1 := by rw [tauMax_def, harg, csSup_singleton]
    rw [charTriangle_of_bdry_lt hGF, hτm, hτM]
    congr 1; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
  have hcurve {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) :
      IsForwardCharCurve ρ₀ u₀ ρ_b u_b 0 1 (fun t ↦ α * (t - 1)) := by
    rw [isForwardCharCurve_iff]
    refine ⟨by ring, fun t ht ↦ mul_nonneg (by linarith) (sub_nonneg.mpr ht),
        fun s hs t ht hst ↦ ?_⟩
    have hs1 : 1 ≤ s := hs; have ht1 : 1 ≤ t := ht; dsimp only
    rw [hΔ_seg hs1 (by nlinarith [sub_nonneg.mpr hs1]) (by nlinarith [sub_nonneg.mpr hs1]),
      hΔ_seg ht1 (by nlinarith [sub_nonneg.mpr ht1]) (by nlinarith [sub_nonneg.mpr ht1])]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro p (rfl | rfl)
    · rcases hst.eq_or_lt with rfl | hslt; · exact subset_convexHull ℝ _ (by simp)
      have hden : 0 < t - 1 := sub_pos.mpr (hs1.trans_lt hslt)
      rw [convexHull_pair]
      refine ⟨(s - 1) / (t - 1), 1 - (s - 1) / (t - 1), div_nonneg (sub_nonneg.mpr hs1) hden.le,
        sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)), add_sub_cancel _ 1, ?_⟩
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, add_zero]
      · field_simp [hden.ne']
      · field_simp [hden.ne']; ring
    · exact subset_convexHull ℝ _ (by simp)
  exact ⟨hρ₀_m, hu₀_m, hρ₀_p, hρ₀_b, hu₀_b, hρb_m, hub_m, hρb_p, hub_p, hρb_b, hub_b,
    by simpa [X₁] using hcurve le_rfl (by norm_num), hcurve (by norm_num) le_rfl,
    by norm_num [X₁, X₂]⟩

/-- Explicit rational counterexample showing non-existence in Lemma `lem:curves` when negative
initial velocity produces an early sticky-boundary phase later overtaken by boundary influx. -/
theorem erratum_curves_crossing_nonexistence :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1; let u₀ : ℝ → ℝ := fun y ↦ if y ≤ 2 then -40 else 0
    let ρ_b : ℝ → ℝ := fun _ ↦ 1; let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 10 else 1 / 10
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧ Measurable ρ_b ∧ Measurable u_b ∧
      (∀ t ≥ 0, 0 < ρ_b t) ∧ (∀ t ≥ 0, 0 < u_b t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      ¬ ∃ X : ℝ → ℝ, IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b (1 / 100) (11 / 10) 3 X := by
  obtain ⟨hρ₀_m, hu₀_m, hρ₀_p, hρ₀_b, hu₀_b, hρb_m, hub_m, hρb_p, hub_p, hρb_b, hub_b,
    ⟨p, ⟨hp₁, hp₂⟩, hp_int⟩, hnot_sub, _⟩ := erratum_l4_crossing_counterexample
  refine ⟨hρ₀_m, hu₀_m, hρ₀_p, hρ₀_b, hu₀_b, hρb_m, hub_m, hρb_p, hub_p, hρb_b, hub_b, ?_⟩
  rintro ⟨X, hX⟩
  have hsub := hX.charTriangle_subset ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  rw [hX.eq_at] at hsub
  have hx3_eq : X 3 = 1 / 5 := by
    by_contra hne
    have hemp := (subsingleton_charTriangle_inter_boundary_of_ne hρ₀_m hu₀_m hρ₀_p hρ₀_b hu₀_b
      hρb_m hub_m hρb_p hub_p hρb_b hub_b (by norm_num : (0 : ℝ) < 3)
      (hX.nonneg ⟨by norm_num, le_rfl⟩) (by norm_num : (0 : ℝ) ≤ 1 / 5) hne).2
    exact Set.eq_empty_iff_forall_notMem.mp hemp p ⟨⟨hsub hp₁, hp₂⟩, hp_int⟩
  exact hnot_sub (hx3_eq ▸ hsub)

end Papers.arxiv_2104_10537
