module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vitalii Konarovskyi, "On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics",
arXiv:2102.10943v2 (submitted 2021-02-22, updated 2021-04-29),
https://arxiv.org/abs/2102.10943v2. Original paper copyright (c)
2021 Vitalii Konarovskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.VariationalSPDE.Solution

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import TauCeti.Probability.Process.HittingTime

/-!
# Raw-Filtration Stopping Lemmas for Continuous Martingales and Supermartingales

This module proves the three stochastic-calculus tools invoked in Section 3 of Vitalii Konarovskyi's
preprint *On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics*
(`arXiv:2102.10943`), working entirely on raw filtrations without right-continuity or
null-completeness assumptions on `ℱ`:

1. `martingale_ae_forall_eq_of_sq_sub_martingale`: if `M` is a continuous `ℱ`-martingale and
   `M ^ 2 - Q` is an `ℱ`-martingale for a continuous, adapted, monotone, integrable process `Q`,
   then almost surely `Q b = Q a` implies `M` is constant on `[a, b]`.
2. `isCylindricalHSWienerIntegral_martingale_sq_sub_energy`: for any real-valued cylindrical
   Hilbert–Schmidt Wiener integral `M` of `Φ` on `[0, T]`, the compensated square
   `t ↦ M (min t T) ^ 2 - ∫ s in [0, min t T], ‖Φ s‖_HS ^ 2` is an `ℱ`-martingale.
3. `supermartingale_ae_forall_eq_zero_of_le_of_nonneg_of_continuous`: every nonnegative continuous
   `ℱ`-supermartingale stays at zero almost surely once it hits zero.

## Main declarations

* `Papers.«arxiv-2102.10943».martingale_ae_forall_eq_of_sq_sub_martingale`
* `Papers.«arxiv-2102.10943».isCylindricalHSWienerIntegral_martingale_sq_sub_energy`
* `Papers.«arxiv-2102.10943».supermartingale_ae_forall_eq_zero_of_le_of_nonneg_of_continuous`

## Source correspondence

* `Konarovskyi.tex`, Section 3:
  * Constancy of a continuous martingale where its quadratic variation is flat
    (citing Ikeda–Watanabe, *Stochastic Differential Equations and Diffusion Processes*, Theorem
    II.7.2'): `martingale_ae_forall_eq_of_sq_sub_martingale`, combined with
    `isCylindricalHSWienerIntegral_martingale_sq_sub_energy`.
  * Zero-absorption for nonnegative continuous supermartingales (citing Revuz–Yor, *Continuous
    Martingales and Brownian Motion*, Proposition II.3.4):
    `supermartingale_ae_forall_eq_zero_of_le_of_nonneg_of_continuous`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2102_10943

private lemma untopA_coe {α : Type*} [Nonempty α] (x : α) :
    (x : WithTop α).untopA = x := by
  simp [WithTop.untopA, WithTop.untopD_coe]

private lemma coe_untopA {α : Type*} [Nonempty α] {x : WithTop α} (hx : x ≠ ⊤) :
    (x.untopA : WithTop α) = x := by
  simp [WithTop.untopA_eq_untop, hx]

/-! ### Part 1: Martingale constancy on flat intervals of its quadratic variation -/

section FlatQuadraticVariation

private lemma adapted_shift_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Q : ℝ≥0 → Ω → ℝ} (hQ : StronglyAdapted ℱ Q) (a : ℝ≥0) :
    Adapted ℱ (fun t ω ↦ Q (max t a) ω - Q a ω) := by
  refine StronglyAdapted.adapted fun t ↦ ?_
  by_cases hta : t ≤ a
  · have hzero : (fun ω ↦ Q (max t a) ω - Q a ω) = 0 := by
      ext ω; simp [max_eq_right hta]
    rw [hzero]
    exact stronglyMeasurable_zero
  · have hat : a ≤ t := le_of_not_ge hta
    have hmax : (fun ω ↦ Q (max t a) ω - Q a ω) = fun ω ↦ Q t ω - Q a ω := by
      ext ω; rw [max_eq_left hat]
    rw [hmax]
    exact (hQ t).sub ((hQ a).mono (ℱ.mono hat))

private lemma stoppedValue_sub_le_of_hittingAfter {Ω : Type*} {Q : ℝ≥0 → Ω → ℝ}
    (hQc : ∀ ω, Continuous (Q · ω)) (hQm : ∀ ω, Monotone (Q · ω)) {a b : ℝ≥0} (hab : a ≤ b)
    {ε : ℝ} (hε : 0 < ε) (ω : Ω) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (max t a) ω - Q a ω
    let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (hittingAfter Y (Set.Ici ε) a ω) (b : WithTop ℝ≥0)
    a ≤ (σ ω).untopA ∧ (σ ω).untopA ≤ b ∧
      0 ≤ stoppedValue Q σ ω - Q a ω ∧ stoppedValue Q σ ω - Q a ω ≤ ε := by
  intro Y σ
  have ha_le_σ : (a : WithTop ℝ≥0) ≤ σ ω :=
    le_min (le_hittingAfter ω) (WithTop.coe_le_coe.mpr hab)
  have hσ_le_b : σ ω ≤ (b : WithTop ℝ≥0) := min_le_right _ _
  have hσ_ne_top : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hσ_le_b
  let u : ℝ≥0 := (σ ω).untopA
  have hu_coe : (u : WithTop ℝ≥0) = σ ω := coe_untopA hσ_ne_top
  have hau : a ≤ u := WithTop.coe_le_coe.mp (hu_coe.symm ▸ ha_le_σ)
  have hub : u ≤ b := WithTop.coe_le_coe.mp (hu_coe ▸ hσ_le_b)
  have hnn : 0 ≤ stoppedValue Q σ ω - Q a ω := by
    change 0 ≤ Q u ω - Q a ω
    exact sub_nonneg.mpr (hQm ω hau)
  refine ⟨hau, hub, hnn, ?_⟩
  change Q u ω - Q a ω ≤ ε
  rcases hau.eq_or_lt with h_eq | hlt_au
  · rw [← h_eq, sub_self]; exact hε.le
  · have hu_le_τ : (u : WithTop ℝ≥0) ≤ hittingAfter Y (Set.Ici ε) a ω :=
      hu_coe.symm ▸ min_le_left _ _
    let tSeq : ℕ → ℝ≥0 := fun n ↦ a + (u - a) * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
    have ht_ge (n : ℕ) : a ≤ tSeq n := le_self_add
    have ht_lt (n : ℕ) : tSeq n < u := by
      have hpos : 0 < u - a := tsub_pos_of_lt hlt_au
      have hfrac : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (lt_add_one _)
      have hmul : (u - a) * ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) < u - a :=
        mul_lt_of_lt_one_right hpos hfrac
      have hsum_lt : a + (u - a) * ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) < a + (u - a) :=
        add_lt_add_of_le_of_lt le_rfl hmul
      exact hsum_lt.trans_eq (add_tsub_cancel_of_le hlt_au.le)
    have ht_lim : Tendsto tSeq atTop (𝓝 u) := by
      rw [← NNReal.tendsto_coe]
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
            fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
          ext n; field_simp; ring
        rw [hrew]
        simpa using tendsto_const_nhds.sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hcoe : (fun n : ℕ ↦ (tSeq n : ℝ)) =
          fun n : ℕ ↦ (a : ℝ) + ((u - a : ℝ≥0) : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) := by
        ext n; simp [tSeq]
      rw [hcoe]
      simpa [NNReal.coe_sub hlt_au.le] using
        (tendsto_const_nhds (x := (a : ℝ))).add (hdiv.const_mul ((u - a : ℝ≥0) : ℝ))
    have hlt_ε (n : ℕ) : Q (tSeq n) ω - Q a ω < ε := by
      have hnot : Y (tSeq n) ω ∉ Set.Ici ε :=
        notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.mpr (ht_lt n)).trans_le hu_le_τ) (ht_ge n)
      simpa [Y, max_eq_left (ht_ge n), Set.mem_Ici, not_le] using hnot
    have hQ_lim : Tendsto (fun n ↦ Q (tSeq n) ω - Q a ω) atTop (𝓝 (Q u ω - Q a ω)) :=
      (((hQc ω).tendsto u).comp ht_lim).sub tendsto_const_nhds
    exact le_of_tendsto hQ_lim (Eventually.of_forall fun n ↦ (hlt_ε n).le)

private lemma eq_end_of_hittingAfter_flat {Ω : Type*} {Q : ℝ≥0 → Ω → ℝ}
    (hQm : ∀ ω, Monotone (Q · ω)) {a b : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    {ω : Ω} (hflat : Q b ω = Q a ω) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (max t a) ω - Q a ω
    min (hittingAfter Y (Set.Ici ε) a ω) (b : WithTop ℝ≥0) = (b : WithTop ℝ≥0) := by
  intro Y
  refine min_eq_right ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj, hj_mem⟩ := hittingAfter_lt_iff.mp hlt
  have hj_le : Q j ω ≤ Q b ω := hQm ω hj.2.le
  have hj_ge : Q a ω ≤ Q j ω := hQm ω hj.1
  have hj_eq : Q j ω = Q a ω := le_antisymm (hj_le.trans_eq hflat) hj_ge
  have h0 : Y j ω = 0 := by simp [Y, max_eq_left hj.1, hj_eq]
  rw [Set.mem_Ici, h0] at hj_mem
  linarith

private lemma continuous_stoppedProcess_sub_const {Ω : Type*} {M : ℝ≥0 → Ω → ℝ}
    (hMc : ∀ ω, Continuous (M · ω)) {σ : Ω → WithTop ℝ≥0} {a b : ℝ≥0}
    (hσ_le : ∀ ω, σ ω ≤ (b : WithTop ℝ≥0)) (ω : Ω) :
    Continuous (fun t ↦
      (stoppedProcess M σ - stoppedProcess M (fun _ ↦ (a : WithTop ℝ≥0))) t ω) := by
  have hσ_ne : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσ_le ω)
  have h1 (t : ℝ≥0) : stoppedProcess M σ t ω = M (min t (σ ω).untopA) ω := by
    have hm : (min (t : WithTop ℝ≥0) (σ ω)).untopA = min t (σ ω).untopA := by
      nth_rw 1 [← coe_untopA hσ_ne]
      rw [← WithTop.coe_min, untopA_coe]
    rw [stoppedProcess, hm]
  have h2 (t : ℝ≥0) :
      stoppedProcess M (fun _ ↦ (a : WithTop ℝ≥0)) t ω = M (min t a) ω := by
    rw [stoppedProcess, ← WithTop.coe_min, untopA_coe]
  have hD_eq :
      (fun t ↦ (stoppedProcess M σ - stoppedProcess M (fun _ ↦ (a : WithTop ℝ≥0))) t ω) =
        fun t ↦ M (min t (σ ω).untopA) ω - M (min t a) ω := by
    ext t; dsimp only [Pi.sub_apply]; rw [h1 t, h2 t]
  rw [hD_eq]
  exact ((hMc ω).comp (continuous_id.min continuous_const)).sub
    ((hMc ω).comp (continuous_id.min continuous_const))

private lemma integral_mul_stoppedValue_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) {σ : Ω → WithTop ℝ≥0}
    (hMσ : Martingale (stoppedProcess M σ) ℱ P)
    {a b : ℝ≥0} (hab : a ≤ b) (hσ_ge : ∀ ω, (a : WithTop ℝ≥0) ≤ σ ω)
    (hσ_le : ∀ ω, σ ω ≤ (b : WithTop ℝ≥0))
    (hMa_mem : MemLp (M a) 2 P) (hMσ_mem : MemLp (stoppedValue M σ) 2 P) :
    ∫ ω, M a ω * (stoppedValue M σ ω - M a ω) ∂P = 0 := by
  have hMσ_eq : stoppedProcess M σ b = stoppedValue M σ := by
    ext ω; rw [stoppedProcess_eq_of_ge (hσ_le ω)]; rfl
  have hMσ_a_eq : stoppedProcess M σ a = M a := by
    ext ω; rw [stoppedProcess_eq_of_le (hσ_ge ω)]
  have hmul_int : Integrable (fun ω ↦ M a ω * (stoppedValue M σ ω - M a ω)) P :=
    hMa_mem.integrable_mul (hMσ_mem.sub hMa_mem)
  have hsub_int : Integrable (fun ω ↦ stoppedValue M σ ω - M a ω) P :=
    (hMσ_mem.sub hMa_mem).integrable one_le_two
  have hcond_mul :
      P[fun ω ↦ M a ω * (stoppedValue M σ - M a) ω | ℱ a] =ᵐ[P]
        fun ω ↦ M a ω * P[stoppedValue M σ - M a | ℱ a] ω :=
    condExp_mul_of_stronglyMeasurable_left (hM.stronglyAdapted a) hmul_int hsub_int
  have hcond_sub : P[stoppedValue M σ - M a | ℱ a] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have h1 : P[stoppedValue M σ | ℱ a] =ᵐ[P] M a := by
      simpa [hMσ_eq, hMσ_a_eq] using hMσ.condExp_ae_eq hab
    have h2 : P[M a | ℱ a] =ᵐ[P] M a :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le a) (hM.stronglyAdapted a)
        (hM.integrable a))
    have hsub := (condExp_sub (hMσ_mem.integrable one_le_two) (hM.integrable a) (ℱ a)).trans
      (h1.sub h2)
    filter_upwards [hsub] with ω hω
    simpa only [Pi.sub_apply, sub_self] using hω
  have hcond_zero :
      P[fun ω ↦ M a ω * (stoppedValue M σ - M a) ω | ℱ a] =ᵐ[P] fun _ ↦ (0 : ℝ) :=
    hcond_mul.trans
      ((EventuallyEq.rfl.mul hcond_sub).trans (EventuallyEq.of_eq (by ext ω; simp)))
  have hint_mul : ∫ ω, M a ω * (stoppedValue M σ - M a) ω ∂P = 0 := by
    rw [← integral_condExp (ℱ.le a), integral_congr_ae hcond_zero]
    simp
  exact hint_mul

private lemma stoppedProcess_eq_sub_sq_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {M Q : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hMc : ∀ ω, Continuous (M · ω))
    (hQ_adp : StronglyAdapted ℱ Q) (hQc : ∀ ω, Continuous (Q · ω))
    (hQm : ∀ ω, Monotone (Q · ω)) (hQ_int : ∀ t, Integrable (Q t) P)
    (hMQ : Martingale (fun t ω ↦ M t ω ^ 2 - Q t ω) ℱ P)
    {a b : ℝ≥0} (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (max t a) ω - Q a ω
    let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (hittingAfter Y (Set.Ici ε) a ω) (b : WithTop ℝ≥0)
    let D : ℝ≥0 → Ω → ℝ := stoppedProcess M σ - stoppedProcess M (fun _ ↦ (a : WithTop ℝ≥0))
    Martingale D ℱ P ∧ (∀ ω, Continuous (D · ω)) ∧
      MemLp (D b) 2 P ∧ ∫ ω, D b ω ^ 2 ∂P ≤ ε := by
  intro Y σ D
  have hY_adp : Adapted ℱ Y := adapted_shift_sub hQ_adp a
  have hYc (ω : Ω) : Continuous (Y · ω) :=
    ((hQc ω).comp (continuous_id.max continuous_const)).sub continuous_const
  have hτ : IsStoppingTime ℱ (hittingAfter Y (Set.Ici ε) a) :=
    hY_adp.isStoppingTime_hittingAfter_of_isClosed hYc isClosed_Ici a
  have hσ : IsStoppingTime ℱ σ := hτ.min_const b
  have hα : IsStoppingTime ℱ (fun _ ↦ (a : WithTop ℝ≥0)) := isStoppingTime_const ℱ a
  have hMσ : Martingale (stoppedProcess M σ) ℱ P := hM.stoppedProcess_of_continuous hMc hσ
  have hMα : Martingale (stoppedProcess M (fun _ ↦ (a : WithTop ℝ≥0))) ℱ P :=
    hM.stoppedProcess_of_continuous hMc hα
  have hD : Martingale D ℱ P := hMσ.sub hMα
  have hMQc (ω : Ω) : Continuous (fun t ↦ M t ω ^ 2 - Q t ω) :=
    ((hMc ω).pow 2).sub (hQc ω)
  have hMQσ : Martingale (stoppedProcess (fun t ω ↦ M t ω ^ 2 - Q t ω) σ) ℱ P :=
    hMQ.stoppedProcess_of_continuous hMQc hσ
  have hσ_bd (ω : Ω) := stoppedValue_sub_le_of_hittingAfter hQc hQm hab hε ω
  have hσ_le_b (ω : Ω) : σ ω ≤ (b : WithTop ℝ≥0) := min_le_right _ _
  have hσ_ge_a (ω : Ω) : (a : WithTop ℝ≥0) ≤ σ ω :=
    le_min (le_hittingAfter ω) (WithTop.coe_le_coe.mpr hab)
  have hDc (ω : Ω) : Continuous (D · ω) := continuous_stoppedProcess_sub_const hMc hσ_le_b ω
  have hQ_prog : IsStronglyProgressive ℱ Q :=
    hQ_adp.isStronglyProgressive_of_continuous hQc
  have hQσ_sm : StronglyMeasurable[ℱ b] (stoppedValue Q σ) :=
    stronglyMeasurable_stoppedValue_of_le hQ_prog hσ hσ_le_b
  have hQσ_int : Integrable (stoppedValue Q σ) P := by
    refine ((hQ_int a).abs.add (integrable_const ε)).mono'
      ((hQσ_sm.mono (ℱ.le b)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    have hbd := hσ_bd ω
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    have hle1 : stoppedValue Q σ ω ≤ Q a ω + ε := by linarith [hbd.2.2.2]
    have hle2 : Q a ω ≤ stoppedValue Q σ ω := by linarith [hbd.2.2.1]
    exact ⟨by linarith [neg_abs_le (Q a ω), hε.le], by linarith [le_abs_self (Q a ω)]⟩
  have hMa_sq_int : Integrable (fun ω ↦ M a ω ^ 2) P := by
    have heq : (fun ω ↦ M a ω ^ 2) = fun ω ↦ (M a ω ^ 2 - Q a ω) + Q a ω := by ext ω; ring
    rw [heq]; exact (hMQ.integrable a).add (hQ_int a)
  have hMa_mem : MemLp (M a) 2 P :=
    (memLp_two_iff_integrable_sq ((hM.stronglyAdapted a).mono (ℱ.le a)).aestronglyMeasurable).mpr
      hMa_sq_int
  have hMσ_eq : stoppedProcess M σ b = stoppedValue M σ := by
    ext ω; rw [stoppedProcess_eq_of_ge (hσ_le_b ω)]; rfl
  have hMα_b_eq : stoppedProcess M (fun _ ↦ (a : WithTop ℝ≥0)) b = M a := by
    ext ω
    rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (a : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hab)]
    exact congrFun (congrArg M (untopA_coe a)) ω
  have hMQσ_b_eq :
      stoppedProcess (fun t ω ↦ M t ω ^ 2 - Q t ω) σ b =
        fun ω ↦ stoppedValue M σ ω ^ 2 - stoppedValue Q σ ω := by
    ext ω; rw [stoppedProcess_eq_of_ge (hσ_le_b ω)]; rfl
  have hMQσ_a_eq :
      stoppedProcess (fun t ω ↦ M t ω ^ 2 - Q t ω) σ a =
        fun ω ↦ M a ω ^ 2 - Q a ω := by
    ext ω; rw [stoppedProcess_eq_of_le (hσ_ge_a ω)]
  have hMσ_sq_int : Integrable (fun ω ↦ stoppedValue M σ ω ^ 2) P := by
    have heq : (fun ω ↦ stoppedValue M σ ω ^ 2) =
        fun ω ↦ stoppedProcess (fun t ω ↦ M t ω ^ 2 - Q t ω) σ b ω + stoppedValue Q σ ω := by
      ext ω; rw [hMQσ_b_eq]; ring
    rw [heq]; exact (hMQσ.integrable b).add hQσ_int
  have hMσ_mem : MemLp (stoppedValue M σ) 2 P := by
    refine (memLp_two_iff_integrable_sq ?_).mpr hMσ_sq_int
    rw [← hMσ_eq]
    exact ((hMσ.stronglyAdapted b).mono (ℱ.le b)).aestronglyMeasurable
  have hDb_eq : D b = fun ω ↦ stoppedValue M σ ω - M a ω := by
    ext ω; dsimp only [D, Pi.sub_apply]; rw [hMσ_eq, hMα_b_eq]
  have hDb_mem : MemLp (D b) 2 P := by rw [hDb_eq]; exact hMσ_mem.sub hMa_mem
  have hcross : ∫ ω, M a ω * (stoppedValue M σ ω - M a ω) ∂P = 0 :=
    integral_mul_stoppedValue_sub_eq_zero hM hMσ hab hσ_ge_a hσ_le_b hMa_mem hMσ_mem
  have hdiff_sq :
      ∫ ω, (stoppedValue M σ ω ^ 2 - M a ω ^ 2) ∂P =
        ∫ ω, (stoppedValue Q σ ω - Q a ω) ∂P := by
    have hmart_int :
        ∫ ω, (stoppedValue M σ ω ^ 2 - stoppedValue Q σ ω) ∂P =
          ∫ ω, (M a ω ^ 2 - Q a ω) ∂P := by
      have hset := hMQσ.setIntegral_eq hab MeasurableSet.univ
      simpa only [setIntegral_univ, hMQσ_a_eq, hMQσ_b_eq] using hset.symm
    rw [integral_sub hMσ_sq_int hQσ_int, integral_sub hMa_sq_int (hQ_int a)] at hmart_int
    rw [integral_sub hMσ_sq_int hMa_sq_int, integral_sub hQσ_int (hQ_int a)]
    linarith
  have hQ_le : ∫ ω, (stoppedValue Q σ ω - Q a ω) ∂P ≤ ε := by
    have hle : ∫ ω, (stoppedValue Q σ ω - Q a ω) ∂P ≤ ∫ _ : Ω, ε ∂P :=
      integral_mono (hQσ_int.sub (hQ_int a)) (integrable_const ε) fun ω ↦ (hσ_bd ω).2.2.2
    simpa using hle
  have hDb_le : ∫ ω, D b ω ^ 2 ∂P ≤ ε := by
    have hexp :
        ∫ ω, D b ω ^ 2 ∂P =
          ∫ ω, (stoppedValue M σ ω ^ 2 - M a ω ^ 2) ∂P -
            2 * ∫ ω, M a ω * (stoppedValue M σ ω - M a ω) ∂P := by
      have h1 : Integrable (fun ω ↦ stoppedValue M σ ω ^ 2 - M a ω ^ 2) P :=
        hMσ_sq_int.sub hMa_sq_int
      have h2 : Integrable (fun ω ↦ 2 * (M a ω * (stoppedValue M σ ω - M a ω))) P :=
        (hMa_mem.integrable_mul (hMσ_mem.sub hMa_mem)).const_mul 2
      rw [← integral_const_mul, ← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      rw [hDb_eq]; dsimp only; ring
    linarith
  exact ⟨hD, hDc, hDb_mem, hDb_le⟩

/-- If `M` is a continuous `ℱ`-martingale and `M ^ 2 - Q` is an `ℱ`-martingale for a continuous,
adapted, monotone, integrable process `Q`, then almost surely `Q b = Q a` implies `M` is constant
on `[a, b]`. -/
theorem martingale_ae_forall_eq_of_sq_sub_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M Q : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hMc : ∀ ω, Continuous (M · ω))
    (hQ_adp : StronglyAdapted ℱ Q) (hQc : ∀ ω, Continuous (Q · ω))
    (hQm : ∀ ω, Monotone (Q · ω)) (hQ_int : ∀ t, Integrable (Q t) P)
    (hMQ : Martingale (fun t ω ↦ M t ω ^ 2 - Q t ω) ℱ P)
    {a b : ℝ≥0} (hab : a ≤ b) :
    ∀ᵐ ω ∂P, Q b ω = Q a ω → ∀ t ∈ Set.Icc a b, M t ω = M a ω := by
  let E (m : ℕ) : Set Ω :=
    {ω | Q b ω = Q a ω ∧ ∃ t ∈ Set.Icc a b, 1 / ((m : ℝ) + 1) ≤ |M t ω - M a ω|}
  have hE_null (m : ℕ) : P (E m) = 0 := by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hbound (k : ℕ) : P (E m) ≤ ENNReal.ofReal (4 * (1 / ((k : ℝ) + 1)) / δ ^ 2) := by
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q (max t a) ω - Q a ω
      let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (hittingAfter Y (Set.Ici ε) a ω) (b : WithTop ℝ≥0)
      let D : ℝ≥0 → Ω → ℝ := stoppedProcess M σ - stoppedProcess M (fun _ ↦ (a : WithTop ℝ≥0))
      obtain ⟨hD, hDc, hDb_mem, hDb_le⟩ :=
        stoppedProcess_eq_sub_sq_integral_le hM hMc hQ_adp hQc hQm hQ_int hMQ hab hε
      let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |D t ω|) '' Set.Icc 0 b)
      have hS_mem : MemLp S 2 P := hD.memLp_sSup_abs_Icc (.of_forall hDc) b hDb_mem
      have hS_sq_le : ∫ ω, S ω ^ 2 ∂P ≤ 4 * ε :=
        (hD.integral_sq_sSup_abs_Icc_le (.of_forall hDc) b hDb_mem).trans
          (mul_le_mul_of_nonneg_left hDb_le (by norm_num))
      have hsub : E m ⊆ {ω | δ ^ 2 ≤ S ω ^ 2} := by
        rintro ω ⟨hflat, t, ht, hδt⟩
        have hσ_eq : σ ω = (b : WithTop ℝ≥0) := eq_end_of_hittingAfter_flat hQm hε hflat
        have hDt : D t ω = M t ω - M a ω := by
          have h1 : stoppedProcess M σ t ω = M t ω := by
            rw [stoppedProcess_eq_of_le (hσ_eq ▸ WithTop.coe_le_coe.mpr ht.2)]
          have h2 : stoppedProcess M (fun _ ↦ (a : WithTop ℝ≥0)) t ω = M a ω := by
            rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (a : WithTop ℝ≥0))
              (WithTop.coe_le_coe.mpr ht.1)]
            exact congrFun (congrArg M (untopA_coe a)) ω
          dsimp only [D, Pi.sub_apply]
          rw [h1, h2]
        have hbdd : BddAbove ((fun s ↦ |D s ω|) '' Set.Icc 0 b) :=
          (isCompact_Icc.image (hDc ω).abs).bddAbove
        have hleS : δ ≤ S ω :=
          hδt.trans (hDt ▸ le_csSup hbdd ⟨t, ⟨zero_le, ht.2⟩, rfl⟩)
        exact pow_le_pow_left₀ hδ.le hleS 2
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ sq_nonneg (S ω)) hS_mem.integrable_sq (δ ^ 2)
      have hreal_le : P.real {ω | δ ^ 2 ≤ S ω ^ 2} ≤ 4 * ε / δ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hδ 2), mul_comm]
        exact hmarkov.trans hS_sq_le
      calc P (E m) ≤ P {ω | δ ^ 2 ≤ S ω ^ 2} := measure_mono hsub
        _ = ENNReal.ofReal (P.real {ω | δ ^ 2 ≤ S ω ^ 2}) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        _ ≤ ENNReal.ofReal (4 * ε / δ ^ 2) := ENNReal.ofReal_le_ofReal hreal_le
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (4 * (1 / ((k : ℝ) + 1)) / δ ^ 2))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 4 * (1 / ((k : ℝ) + 1)) / δ ^ 2) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (hinv.const_mul 4).div_const (δ ^ 2)
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp h0
    exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) bot_le
  have hunion : P (⋃ m : ℕ, E m) = 0 := measure_iUnion_null hE_null
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hunion
  push Not at hω
  obtain ⟨hflat, t, ht, hne⟩ := hω
  have hpos : 0 < |M t ω - M a ω| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  exact Set.mem_iUnion.mpr ⟨m, hflat, t, ht, hm.le⟩

end FlatQuadraticVariation

/-! ### Part 2: Compensated square martingale for cylindrical HS Wiener integrals -/

section CylindricalSquareMartingale

private lemma isStronglyProgressiveOn_setIntegral_Icc {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T) {f : ℝ≥0 → Ω → E}
    (hf : ProbabilityTheory.IsStronglyProgressiveOn ℱ T f) :
    StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, f s.toNNReal ω) := by
  let mP : MeasurableSpace (ℝ × Ω) := MeasurableSpace.prod inferInstance (ℱ t)
  let φ : ℝ × Ω → Set.Iic t × Ω := fun p ↦ (⟨min p.1.toNNReal t, min_le_right _ _⟩, p.2)
  have hφ : @Measurable (ℝ × Ω) (Set.Iic t × Ω) mP
      (Subtype.instMeasurableSpace.prod (ℱ t)) φ :=
    (((continuous_real_toNNReal.measurable.comp (@measurable_fst ℝ Ω _ (ℱ t))).min
      measurable_const).subtype_mk).prodMk (@measurable_snd ℝ Ω _ (ℱ t))
  have hbase : StronglyMeasurable[mP] (fun p : ℝ × Ω ↦ f (min p.1.toNNReal t) p.2) :=
    (hf t ht).comp_measurable hφ
  have hint : StronglyMeasurable[ℱ t]
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, f (min s.toNNReal t) ω) :=
    @StronglyMeasurable.integral_prod_left' ℝ Ω E _ (ℱ t)
      (volume.restrict (Set.Icc (0 : ℝ) t)) _ _ _ _ hbase
  have heq : (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, f (min s.toNNReal t) ω) =
      fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, f s.toNNReal ω := by
    ext ω
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
  rwa [heq] at hint

private lemma setIntegral_indicator_Ioc_hilbertSchmidtNorm_sq
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {e : HilbertBasis κ ℝ U} {T a b' : ℝ≥0} (hab' : a ≤ b') (hb'T : b' ≤ T)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M : ℝ≥0 → Ω → ℝ}
    (hM : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ M)
    {A : Set Ω} (hA : MeasurableSet[ℱ a] A)
    (L : Ω → (ℝ →L[ℝ] ℝ)) (hL_mem : ∀ ω ∈ A, L ω = ContinuousLinearMap.id ℝ ℝ)
    (hL_not : ∀ ω ∉ A, L ω = 0) :
    ∫ ω, (∫ s in Set.Icc (0 : ℝ) b',
      ((if s.toNNReal ∈ Set.Ioc a b' then (L ω).comp (Φ s.toNNReal ω)
        else 0)).hilbertSchmidtNorm ^ 2) ∂P =
      ∫ ω in A,
        ((∫ s in Set.Icc (0 : ℝ) b', (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) -
          ∫ s in Set.Icc (0 : ℝ) a, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  rw [← integral_indicator (ℱ.le a A hA)]
  refine integral_congr_ae (hM.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦ ?_)
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA]
    dsimp only
    rw [integral_Icc_eq_integral_Ioc]
    have heq_s : ∫ s in Set.Ioc (0 : ℝ) (b' : ℝ),
        ((if s.toNNReal ∈ Set.Ioc a b' then (L ω).comp (Φ s.toNNReal ω)
          else 0)).hilbertSchmidtNorm ^ 2 =
        ∫ s in Set.Ioc (0 : ℝ) (b' : ℝ),
          (Set.Ioc (a : ℝ) (b' : ℝ)).indicator
            (fun r : ℝ ↦ (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hiff : s.toNNReal ∈ Set.Ioc a b' ↔ s ∈ Set.Ioc (a : ℝ) (b' : ℝ) := by
        have hs0 : 0 ≤ s := hs.1.le
        simp only [Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦
          ⟨by simpa [Real.coe_toNNReal s hs0] using NNReal.coe_lt_coe.mpr h1,
           by simpa [Real.coe_toNNReal s hs0] using NNReal.coe_le_coe.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦
            ⟨Real.lt_toNNReal_iff_coe_lt.mpr h1, Real.toNNReal_le_iff_le_coe.mpr h2⟩⟩
      by_cases hmem : s ∈ Set.Ioc (a : ℝ) (b' : ℝ)
      · simp [hL_mem ω hωA, hiff.mpr hmem, hmem]
      · simp [show s.toNNReal ∉ Set.Ioc a b' from fun h ↦ hmem (hiff.mp h), hmem]
    have hinter : Set.Ioc (0 : ℝ) (b' : ℝ) ∩ Set.Ioc (a : ℝ) (b' : ℝ) =
        Set.Ioc (a : ℝ) (b' : ℝ) :=
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left a.2)
    rw [heq_s, setIntegral_indicator measurableSet_Ioc, hinter]
    have hIoc := hω.mono_set (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hb'T)))
    have hunion : Set.Ioc (0 : ℝ) (b' : ℝ) =
        Set.Ioc (0 : ℝ) (a : ℝ) ∪ Set.Ioc (a : ℝ) (b' : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc a.2 (NNReal.coe_le_coe.mpr hab')).symm
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, hunion,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hIoc.mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab')))
        (hIoc.mono_set (Set.Ioc_subset_Ioc_left a.2))]
    ring
  · simp [hL_not ω hωA, hωA]

private lemma martingale_sq_sub_energy_of_separable
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    (hβ : ProbabilityTheory.IsNormalCylindricalBrownian ℱ β P)
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M : ℝ≥0 → Ω → ℝ}
    (hM : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ M) :
    Martingale (fun t ω ↦ M (min t T) ω ^ 2 -
      ∫ s in Set.Icc (0 : ℝ) (min t T), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ℱ P := by
  classical
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Q (t : ℝ≥0) (ω : Ω) : ℝ :=
    ∫ s in Set.Icc (0 : ℝ) (min t T), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  let Y (t : ℝ≥0) (ω : Ω) : ℝ := M (min t T) ω ^ 2 - Q t ω
  have hΦ_sq_prog :
      ProbabilityTheory.IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ (Φ s ω).hilbertSchmidtNorm ^ 2) :=
    ProbabilityTheory.isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hM.isStronglyProgressiveOn
      (fun s hs ω ↦ hM.isHilbertSchmidt hs ω)
  have hQ_sm (t : ℝ≥0) : StronglyMeasurable[ℱ t] (Q t) :=
    (isStronglyProgressiveOn_setIntegral_Icc (min_le_right t T) hΦ_sq_prog).mono
      (ℱ.mono (min_le_left t T))
  have hQ_int (t : ℝ≥0) : Integrable (Q t) P := by
    refine hM.integrable_integral_hilbertSchmidtNorm_sq.mono'
      ((hQ_sm t).mono (ℱ.le t)).aestronglyMeasurable ?_
    filter_upwards [hM.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right t T))))
  have hM_sq_int (t : ℝ≥0) : Integrable (fun ω ↦ M (min t T) ω ^ 2) P :=
    (hM.hasContinuousSupMoment.memLp_eval (min_le_right t T)).integrable_sq
  have hY_sa : StronglyAdapted ℱ Y := fun t ↦
    (((hM.hasContinuousSupMoment.stronglyAdapted (min_le_right t T)).mono
      (ℱ.mono (min_le_left t T))).pow 2).sub (hQ_sm t)
  have hY_int (t : ℝ≥0) : Integrable (Y t) P := (hM_sq_int t).sub (hQ_int t)
  refine (hY_sa.martingale_iff_setIntegral_eq hY_int).mpr fun a b hab A hA ↦ ?_
  by_cases haT : T ≤ a
  · have ha_eq : min a T = T := min_eq_right haT
    have hb_eq : min b T = T := min_eq_right (haT.trans hab)
    have hEq : Y a = Y b := by
      ext ω; dsimp only [Y, Q]
      rw [← NNReal.coe_min, ← NNReal.coe_min, ha_eq, hb_eq]
    rw [hEq]
  · have ha_le_T : a ≤ T := (lt_of_not_ge haT).le
    let b' : ℝ≥0 := min b T
    have hab' : a ≤ b' := le_min hab ha_le_T
    have hb'T : b' ≤ T := min_le_right b T
    have hMa_mem : MemLp (M a) 2 P := hM.hasContinuousSupMoment.memLp_eval ha_le_T
    have hMb'_mem : MemLp (M b') 2 P := hM.hasContinuousSupMoment.memLp_eval hb'T
    let L : Ω → (ℝ →L[ℝ] ℝ) := fun ω ↦ if ω ∈ A then ContinuousLinearMap.id ℝ ℝ else 0
    have hL_meas : StronglyMeasurable[ℱ a] L := by
      have heq : L = A.indicator (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) := by
        ext ω; by_cases hω : ω ∈ A <;> simp [L, hω]
      rw [heq]
      exact stronglyMeasurable_const.indicator hA
    have hL_bd (ω : Ω) : ‖L ω‖ ≤ 1 := by
      by_cases hω : ω ∈ A
      · simp [L, hω]
      · simp [L, hω]
    have hJ := hM.indicator_Ioc_comp_left hβ hab' hb'T hL_meas zero_le_one hL_bd
    have hiso := hJ.integral_norm_sq_eq hb'T
    have hlhs :
        ∫ ω, ‖L ω (M (min (max b' a) b') ω - M a ω)‖ ^ 2 ∂P =
          ∫ ω in A, (M b' ω - M a ω) ^ 2 ∂P := by
      rw [← integral_indicator (ℱ.le a A hA)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      rw [max_eq_left hab', min_self]
      by_cases hω : ω ∈ A
      · simp [L, hω, Real.norm_eq_abs, sq_abs]
      · simp [L, hω]
    have hrhs :
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) b',
          ((if s.toNNReal ∈ Set.Ioc a b' then (L ω).comp (Φ s.toNNReal ω)
            else 0)).hilbertSchmidtNorm ^ 2) ∂P =
          ∫ ω in A, (Q b' ω - Q a ω) ∂P := by
      have hbase := setIntegral_indicator_Ioc_hilbertSchmidtNorm_sq hab' hb'T hM hA L
        (fun ω hω ↦ by simp [L, hω]) (fun ω hω ↦ by simp [L, hω])
      simpa only [Q, ← NNReal.coe_min, min_eq_left hb'T, min_eq_left ha_le_T] using hbase
    have hcross : ∫ ω in A, M a ω * (M b' ω - M a ω) ∂P = 0 := by
      have hmart := hM.mart_min hβ
      let g : Ω → ℝ := A.indicator (M a)
      have hg_sm : StronglyMeasurable[ℱ a] g :=
        (hM.hasContinuousSupMoment.stronglyAdapted ha_le_T).indicator hA
      have hg_mem : MemLp g 2 P := hMa_mem.indicator (ℱ.le a A hA).nullMeasurableSet
      have hdiff_mem : MemLp (M b' - M a) 2 P := hMb'_mem.sub hMa_mem
      have hmul_int : Integrable (fun ω ↦ g ω * (M b' - M a) ω) P :=
        hg_mem.integrable_mul hdiff_mem
      have hcond_mul :
          P[fun ω ↦ g ω * (M b' - M a) ω | ℱ a] =ᵐ[P]
            fun ω ↦ g ω * P[M b' - M a | ℱ a] ω :=
        condExp_mul_of_stronglyMeasurable_left hg_sm hmul_int (hdiff_mem.integrable one_le_two)
      have hcond_diff : P[M b' - M a | ℱ a] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        have h1 : P[fun ω ↦ M (min b' T) ω | ℱ a] =ᵐ[P] fun ω ↦ M (min a T) ω :=
          hmart.condExp_ae_eq hab'
        have h2 : P[M a | ℱ a] =ᵐ[P] M a :=
          EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le a)
            (hM.hasContinuousSupMoment.stronglyAdapted ha_le_T) (hMa_mem.integrable one_le_two))
        simp only [min_eq_left hb'T, min_eq_left ha_le_T] at h1
        have hsub := (condExp_sub (hMb'_mem.integrable one_le_two)
          (hMa_mem.integrable one_le_two) (ℱ a)).trans (h1.sub h2)
        filter_upwards [hsub] with ω hω
        simpa only [Pi.sub_apply, sub_self] using hω
      have hcond_zero : P[fun ω ↦ g ω * (M b' - M a) ω | ℱ a] =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        hcond_mul.trans
          ((EventuallyEq.rfl.mul hcond_diff).trans (EventuallyEq.of_eq (by ext ω; simp)))
      have hint_g : ∫ ω, g ω * (M b' - M a) ω ∂P = 0 := by
        rw [← integral_condExp (ℱ.le a), integral_congr_ae hcond_zero]
        simp
      rw [← integral_indicator (ℱ.le a A hA)]
      convert hint_g using 1
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [g, hω]
    have hMa_sq_on : IntegrableOn (fun ω ↦ M a ω ^ 2) A P := by
      have hsub := (hM_sq_int a).integrableOn (s := A)
      simpa [min_eq_left ha_le_T] using hsub
    have hMb'_sq_on : IntegrableOn (fun ω ↦ M b' ω ^ 2) A P := by
      have hsub := (hM_sq_int b).integrableOn (s := A)
      simpa [b'] using hsub
    have hQa_on : IntegrableOn (Q a) A P := (hQ_int a).integrableOn
    have hQb'_on : IntegrableOn (Q b') A P := by
      have heq : Q b = Q b' := by ext ω; simp [Q, b']
      exact (heq ▸ hQ_int b).integrableOn
    have hexp :
        ∫ ω in A, (M b' ω - M a ω) ^ 2 ∂P =
          (∫ ω in A, M b' ω ^ 2 ∂P - ∫ ω in A, M a ω ^ 2 ∂P) -
            2 * ∫ ω in A, M a ω * (M b' ω - M a ω) ∂P := by
      have h1 : IntegrableOn (fun ω ↦ M b' ω ^ 2 - M a ω ^ 2) A P := hMb'_sq_on.sub hMa_sq_on
      have h2 : IntegrableOn (fun ω ↦ 2 * (M a ω * (M b' ω - M a ω))) A P :=
        (hMa_mem.integrable_mul (hMb'_mem.sub hMa_mem)).integrableOn.const_mul 2
      rw [← integral_sub hMb'_sq_on hMa_sq_on, ← integral_const_mul, ← integral_sub h1 h2]
      refine setIntegral_congr_fun (ℱ.le a A hA) fun ω _ ↦ ?_
      ring
    have hQ_eq : ∫ ω in A, (Q b' ω - Q a ω) ∂P = ∫ ω in A, Q b' ω ∂P - ∫ ω in A, Q a ω ∂P :=
      integral_sub hQb'_on hQa_on
    have hYb_eq : Y b = fun ω ↦ M b' ω ^ 2 - Q b' ω := by ext ω; simp [Y, Q, b']
    have hYa_eq : Y a = fun ω ↦ M a ω ^ 2 - Q a ω := by
      ext ω; simp [Y, Q, min_eq_left ha_le_T]
    rw [hYa_eq, hYb_eq, integral_sub hMa_sq_on hQa_on, integral_sub hMb'_sq_on hQb'_on]
    rw [hlhs, hrhs] at hiso
    linarith

private lemma separableSpace_of_countable_hilbertBasis
    {U S : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Countable S]
    (e : HilbertBasis S ℝ U) : TopologicalSpace.SeparableSpace U := by
  classical
  let f : List (S × ℚ) → U := fun l ↦ (l.map fun p ↦ (p.2 : ℝ) • e p.1).sum
  have hf_dense : DenseRange f := by
    rw [Metric.denseRange_iff]
    intro x r hr
    obtain ⟨F, hF⟩ :=
      ((e.hasSum_repr x).eventually (Metric.ball_mem_nhds x (half_pos hr))).exists
    let δ : ℝ := r / (2 * ((F.card : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hrat (s : S) : ∃ q : ℚ, |(q : ℝ) - e.repr x s| < δ := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show e.repr x s - δ < e.repr x s + δ by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hrat
    let l : List (S × ℚ) := F.toList.map fun s ↦ (s, q s)
    have hl_sum : f l = ∑ s ∈ F, (q s : ℝ) • e s := by
      simp only [f, l, List.map_map, Function.comp_def]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hdist1 : dist (∑ s ∈ F, (q s : ℝ) • e s) (∑ s ∈ F, e.repr x s • e s) < r / 2 := by
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      calc ‖∑ s ∈ F, ((q s : ℝ) • e s - e.repr x s • e s)‖
          ≤ ∑ s ∈ F, ‖(q s : ℝ) • e s - e.repr x s • e s‖ := norm_sum_le _ _
        _ = ∑ s ∈ F, |(q s : ℝ) - e.repr x s| := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← sub_smul, norm_smul, Real.norm_eq_abs, e.orthonormal.1 s, mul_one]
        _ ≤ ∑ _ ∈ F, δ := Finset.sum_le_sum fun s _ ↦ (hq s).le
        _ = (F.card : ℝ) * δ := by simp
        _ < r / 2 := by
            dsimp only [δ]
            have hpos : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [half_pos hr]
    have hdist2 : dist (∑ s ∈ F, e.repr x s • e s) x < r / 2 := Metric.mem_ball.mp hF
    refine ⟨l, ?_⟩
    rw [dist_comm, hl_sum]
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  exact ⟨⟨Set.range f, Set.countable_range f, hf_dense⟩⟩

private lemma hsNorm_sq_comp_subtypeL_eq {κ U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {e : HilbertBasis κ ℝ U} {S : Set κ} (U' : Submodule ℝ U) [CompleteSpace U']
    (e' : HilbertBasis S ℝ U') (he' : ∀ s : S, (e' s : U) = e s.1)
    {L : U →L[ℝ] ℝ} (hL : L.IsHilbertSchmidt) (hsupp : ∀ k ∉ S, L (e k) = 0) :
    (L.comp U'.subtypeL).hilbertSchmidtNorm ^ 2 = L.hilbertSchmidtNorm ^ 2 := by
  have hL' : (L.comp U'.subtypeL).IsHilbertSchmidt := hL.comp_right U'.subtypeL
  rw [← hL'.tsum_norm_sq_apply e', ← hL.tsum_norm_sq_apply e]
  have heq_s (s : S) : ‖(L.comp U'.subtypeL) (e' s)‖ ^ 2 = ‖L (e s.1)‖ ^ 2 := by
    simp [he' s]
  simp_rw [heq_s]
  refine tsum_subtype_eq_of_support_subset
    (f := fun k : κ ↦ ‖L (e k)‖ ^ 2) (s := S) fun k hk ↦ ?_
  by_contra hkS
  simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero] at hk
  exact hk (hsupp k hkS)

private lemma mem_orthogonal_span_iff {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {s : Set U} {x : U} : x ∈ (Submodule.span ℝ s)ᗮ ↔ ∀ y ∈ s, ⟪y, x⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h y hy ↦ h y (Submodule.subset_span hy), fun h u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact inner_zero_left x
  | add u₁ u₂ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
  | smul c u _ ih => rw [inner_smul_left, ih, mul_zero]

private lemma exists_countable_basis_support {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0} {Φ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M : ℝ≥0 → Ω → ℝ}
    (hM : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ M) :
    ∃ S : Set κ, S.Countable ∧ ∀ {t : ℝ≥0}, t ≤ T → ∀ ω {k : κ}, k ∉ S → Φ t ω (e k) = 0 := by
  classical
  let f : Set.Iic T × Ω → (U →L[ℝ] ℝ) := fun p ↦ Φ p.1 p.2
  have hf_sm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ T)] f :=
    hM.isStronglyProgressiveOn T le_rfl
  have hsep_range : TopologicalSpace.IsSeparable (Set.range f) := hf_sm.isSeparable_range
  have : TopologicalSpace.SeparableSpace (Set.range f) := hsep_range.separableSpace
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Set.range f)
  let D : Set (U →L[ℝ] ℝ) := Subtype.val '' D₀
  have hD_cnt : D.Countable := hD₀_cnt.image _
  have hD_sub : D ⊆ Set.range f := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hrange_closure : Set.range f ⊆ closure D := by
    intro y hy
    have hmem : (⟨y, hy⟩ : Set.range f) ∈ closure D₀ := by
      rw [hD₀_dense.closure_eq]; exact Set.mem_univ _
    exact image_closure_subset_closure_image continuous_subtype_val (Set.mem_image_of_mem _ hmem)
  let S : Set κ := ⋃ d ∈ D, {k : κ | d (e k) ≠ 0}
  have hS_cnt : S.Countable := by
    refine hD_cnt.biUnion fun d hd ↦ ?_
    obtain ⟨⟨⟨t, ht⟩, ω⟩, rfl⟩ := hD_sub hd
    have hsum : Summable fun k : κ ↦ ‖Φ t ω (e k)‖ ^ 2 :=
      (hM.isHilbertSchmidt ht ω).summable_norm_sq_apply e
    have heq : {k : κ | Φ t ω (e k) ≠ 0} = Function.support fun k : κ ↦ ‖Φ t ω (e k)‖ ^ 2 := by
      ext k; simp
    rw [heq]
    exact hsum.countable_support
  refine ⟨S, hS_cnt, fun {t} ht ω {k} hk ↦ ?_⟩
  let K : Set (U →L[ℝ] ℝ) := {L | L (e k) = 0}
  have hK_closed : IsClosed K :=
    isClosed_singleton.preimage (ContinuousLinearMap.apply ℝ ℝ (e k)).continuous
  have hD_sub_K : D ⊆ K := fun d hd ↦ by
    by_contra hne
    exact hk (Set.mem_biUnion hd hne)
  have hmem : Φ t ω ∈ Set.range f := ⟨(⟨t, ht⟩, ω), rfl⟩
  exact hK_closed.closure_subset_iff.mpr hD_sub_K (hrange_closure hmem)

private lemma isCylindricalHSWienerIntegral_restrict_submodule
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M : ℝ≥0 → Ω → ℝ}
    (hM : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ M)
    {S : Set κ} (hΦ_vanish : ∀ {t : ℝ≥0}, t ≤ T → ∀ ω {k : κ}, k ∉ S → Φ t ω (e k) = 0)
    (U' : Submodule ℝ U) [CompleteSpace U']
    (e' : HilbertBasis S ℝ U') (he' : ∀ s : S, (e' s : U) = e s.1)
    (projU' : U →L[ℝ] U') (hproj_mem : ∀ s : S, projU' (e s.1) = e' s) :
    ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P (fun s : S ↦ β s.1) e' T
      (fun t ω ↦ (Φ t ω).comp U'.subtypeL) M := by
  classical
  let β' : S → ℝ≥0 → Ω → ℝ := fun s ↦ β s.1
  let Φ' : ℝ≥0 → Ω → (U' →L[ℝ] ℝ) := fun t ω ↦ (Φ t ω).comp U'.subtypeL
  have hΦ'_prog : ProbabilityTheory.IsStronglyProgressiveOn ℱ T Φ' :=
    hM.isStronglyProgressiveOn.comp_continuous
      ((ContinuousLinearMap.compL ℝ U' U ℝ).flip U'.subtypeL).continuous
  have hΦ'_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (Φ' t ω).IsHilbertSchmidt :=
    (hM.isHilbertSchmidt ht ω).comp_right U'.subtypeL
  have hnorm_eq {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
      (Φ' t ω).hilbertSchmidtNorm ^ 2 = (Φ t ω).hilbertSchmidtNorm ^ 2 :=
    hsNorm_sq_comp_subtypeL_eq U' e' he' (hM.isHilbertSchmidt ht ω)
      (fun _ hk ↦ hΦ_vanish ht ω hk)
  have hΦ'_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ' s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) := by
    filter_upwards [hM.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    refine hω.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    exact (hnorm_eq (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).symm
  have hΦ'_int :
      Integrable (fun ω ↦
        ∫ s in Set.Icc (0 : ℝ) T, (Φ' s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    refine hM.integrable_integral_hilbertSchmidtNorm_sq.congr (Eventually.of_forall fun ω ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    exact (hnorm_eq (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).symm
  refine ⟨hΦ'_prog, hΦ'_hs, hΦ'_ae, hΦ'_int, hM.hasContinuousSupMoment, hM.eval_zero,
    fun t ht ↦ hM.integral_eq_zero ht, fun t ht ↦ ?_, fun t ht n F' τ Ψ' hτ hΨ'm hΨ'₂ hlim' ↦ ?_⟩
  · rw [hM.integral_norm_sq_eq ht]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    exact (hnorm_eq ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω).symm
  · let valEmb : S ↪ κ := ⟨Subtype.val, Subtype.val_injective⟩
    let F (m : ℕ) : Finset κ := (F' m).map valEmb
    let Ψ (m i : ℕ) (ω : Ω) : U →L[ℝ] ℝ := (Ψ' m i ω).comp projU'
    have hΨm (m i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
        StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ m i ω (e k)) := by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hk
      simpa [Ψ, valEmb, hproj_mem s] using hΨ'm m i hi s hs
    have hΨ₂ (m i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
        MemLp (fun ω ↦ Ψ m i ω (e k)) 2 P := by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hk
      simpa [Ψ, valEmb, hproj_mem s] using hΨ'₂ m i hi s hs
    have hlim : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (Φ s.toNNReal ω -
          ProbabilityTheory.hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2)
          ∂P) atTop (𝓝 0) := by
      refine hlim'.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      let step := ProbabilityTheory.hsStepApprox e (F m) (τ m) (Ψ m) (n m) r ω
      let step' := ProbabilityTheory.hsStepApprox e' (F' m) (τ m) (Ψ' m) (n m) r ω
      have hhs_step : step.IsHilbertSchmidt :=
        ProbabilityTheory.hsStepApprox_isHilbertSchmidt e (F m) (τ m) (Ψ m) (n m) r ω
      have hhs_step' : step'.IsHilbertSchmidt :=
        ProbabilityTheory.hsStepApprox_isHilbertSchmidt e' (F' m) (τ m) (Ψ' m) (n m) r ω
      have hdiff_hs : (Φ r.toNNReal ω - step).IsHilbertSchmidt :=
        (hM.isHilbertSchmidt hrT ω).sub hhs_step
      have hdiff'_hs : (Φ' r.toNNReal ω - step').IsHilbertSchmidt :=
        (hΦ'_hs r.toNNReal hrT ω).sub hhs_step'
      rw [← hdiff'_hs.tsum_norm_sq_apply e', ← hdiff_hs.tsum_norm_sq_apply e]
      have heq_step (s : S) : step (e s.1) = step' (e' s) := by
        simp only [step, step', ProbabilityTheory.hsStepApprox_def, FunLike.coe_sum,
          Finset.sum_apply, Set.indicator_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hrI
        · simp only [FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          have horth : ⟪e s'.1, e s.1⟫_ℝ = ⟪e' s', e' s⟫_ℝ := by
            have h1 := orthonormal_iff_ite.mp e.orthonormal s'.1 s.1
            have h2 := orthonormal_iff_ite.mp e'.orthonormal s' s
            simp only [Subtype.ext_iff] at h2
            rw [h1, h2]
          simp [valEmb, Ψ, hproj_mem s', horth]
        · rfl
      have hstep_vanish {k : κ} (hk : k ∉ S) : step (e k) = 0 := by
        apply ProbabilityTheory.hsStepApprox_apply_of_notMem
        intro hmem
        obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hmem
        exact hk s.2
      have hpt_s (s : S) :
          ‖(Φ' r.toNNReal ω - step') (e' s)‖ ^ 2 = ‖(Φ r.toNNReal ω - step) (e s.1)‖ ^ 2 := by
        simp [Φ', he' s, heq_step s]
      simp_rw [hpt_s]
      refine tsum_subtype_eq_of_support_subset
        (f := fun k : κ ↦ ‖(Φ r.toNNReal ω - step) (e k)‖ ^ 2) (s := S) fun k hk ↦ ?_
      by_contra hkS
      simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero] at hk
      exact hk (by simp [sub_apply, hΦ_vanish hrT ω hkS, hstep_vanish hkS])
    have helem := hM.tendsto_elemIntegral ht hτ hΨm hΨ₂ hlim
    refine helem.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hce_eq :
        ProbabilityTheory.cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m)
            ω =
          ProbabilityTheory.cylindricalElemIntegral e' β' (fun i ↦ min (τ m i) t) (Ψ' m)
            (F' m) (n m) ω := by
      simp only [ProbabilityTheory.cylindricalElemIntegral_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [valEmb, β', Ψ, hproj_mem s]
    rw [hce_eq]

/-- For any real-valued cylindrical Hilbert–Schmidt Wiener integral `M` of `Φ` on `[0, T]`, the
compensated square `t ↦ M (min t T) ^ 2 - ∫ s in [0, min t T], ‖Φ s‖_HS ^ 2` is an
`ℱ`-martingale. -/
theorem isCylindricalHSWienerIntegral_martingale_sq_sub_energy
    {Ω κ U : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (hβ : ProbabilityTheory.IsNormalCylindricalBrownian ℱ β P)
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {M : ℝ≥0 → Ω → ℝ}
    (hM : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ M) :
    Martingale (fun t ω ↦ M (min t T) ω ^ 2 -
      ∫ s in Set.Icc (0 : ℝ) (min t T), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ℱ P := by
  classical
  obtain ⟨S, hS_cnt, hΦ_vanish⟩ := exists_countable_basis_support hM
  have : Countable S := hS_cnt.to_subtype
  let U₀ : Submodule ℝ U := Submodule.span ℝ (Set.range fun s : S ↦ e s.1)
  let U' : Submodule ℝ U := U₀.topologicalClosure
  have : CompleteSpace U' := U₀.isClosed_topologicalClosure.completeSpace_coe
  let v : S → U' := fun s ↦
    ⟨e s.1, Submodule.le_topologicalClosure U₀ (Submodule.subset_span ⟨s, rfl⟩)⟩
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro s₁ s₂
    change ⟪e s₁.1, e s₂.1⟫_ℝ = if s₁ = s₂ then 1 else 0
    simpa [Subtype.ext_iff] using orthonormal_iff_ite.mp e.orthonormal s₁.1 s₂.1
  have hv_orth_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hxU : (x : U) ∈ U₀ᗮ := by
      rw [mem_orthogonal_span_iff]
      rintro _ ⟨s, rfl⟩
      exact hx (v s) (Submodule.subset_span ⟨s, rfl⟩)
    rw [← Submodule.orthogonal_closure] at hxU
    exact Subtype.ext (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal x.2 hxU))
  let e' : HilbertBasis S ℝ U' := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_orth_bot
  have he' (s : S) : (e' s : U) = e s.1 := by
    have hcoe : ⇑e' = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_orth_bot
    exact congrArg Subtype.val (congrFun hcoe s)
  have : TopologicalSpace.SeparableSpace U' := separableSpace_of_countable_hilbertBasis e'
  let projU' : U →L[ℝ] U' := U'.starProjection.codRestrict U' U'.starProjection_apply_mem
  have hproj_mem (s : S) : projU' (e s.1) = e' s := by
    apply Subtype.ext
    change U'.starProjection (e s.1) = (e' s : U)
    rw [he' s]
    exact U'.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure U₀ (Submodule.subset_span ⟨s, rfl⟩))
  have hβ' : ProbabilityTheory.IsNormalCylindricalBrownian ℱ (fun s : S ↦ β s.1) P := by
    rw [ProbabilityTheory.isNormalCylindricalBrownian_iff]
    exact ⟨hβ.isProbabilityMeasure,
      hβ.isCylindricalPreBrownian.comp_injective Subtype.val_injective,
      fun s ↦ hβ.continuous_path s.1,
      hβ.iIndepFun.precomp Subtype.val_injective,
      fun _ hN hPN ↦ hβ.measurableSet_zero_of_null hN hPN,
      hβ.isRightContinuous⟩
  have hM' := isCylindricalHSWienerIntegral_restrict_submodule hM hΦ_vanish U' e' he' projU'
    hproj_mem
  have hmart := martingale_sq_sub_energy_of_separable hβ' hM'
  have hprocess_eq :
      (fun t ω ↦ M (min t T) ω ^ 2 -
        ∫ s in Set.Icc (0 : ℝ) (min t T),
          ((Φ s.toNNReal ω).comp U'.subtypeL).hilbertSchmidtNorm ^ 2) =
      fun t ω ↦ M (min t T) ω ^ 2 -
        ∫ s in Set.Icc (0 : ℝ) (min t T), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    ext t ω
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (min_le_right t T)
    exact hsNorm_sq_comp_subtypeL_eq U' e' he' (hM.isHilbertSchmidt hsT ω)
      (fun _ hk ↦ hΦ_vanish hsT ω hk)
  rwa [hprocess_eq] at hmart

end CylindricalSquareMartingale

/-! ### Part 3: Zero-absorption for nonnegative continuous supermartingales -/

section ZeroAbsorption

private lemma supermartingale_min_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {V : ℝ≥0 → Ω → ℝ}
    (hV : Supermartingale V ℱ P) (hV0 : ∀ ω t, 0 ≤ V t ω) :
    Supermartingale (fun t ω ↦ min (V t ω) 1) ℱ P := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ min (V t ω) 1
  have hW_sa (t : ℝ≥0) : StronglyMeasurable[ℱ t] (W t) :=
    (continuous_id.min continuous_const).comp_stronglyMeasurable (hV.stronglyAdapted t)
  have hW_int (t : ℝ≥0) : Integrable (W t) P := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hW_sa t).mono (ℱ.le t)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (hV0 ω t) zero_le_one)]
    exact min_le_right _ _
  refine ⟨hW_sa, fun s t hst ↦ ?_, hW_int⟩
  have h1 : P[W t | ℱ s] ≤ᵐ[P] P[V t | ℱ s] :=
    condExp_mono (hW_int t) (hV.integrable t) (Eventually.of_forall fun ω ↦ min_le_left _ _)
  have h2 : P[W t | ℱ s] ≤ᵐ[P] P[fun _ ↦ (1 : ℝ) | ℱ s] :=
    condExp_mono (hW_int t) (integrable_const 1) (Eventually.of_forall fun ω ↦ min_le_right _ _)
  have h1_const : P[fun _ : Ω ↦ (1 : ℝ) | ℱ s] = fun _ ↦ (1 : ℝ) := condExp_const (ℱ.le s) 1
  rw [h1_const] at h2
  filter_upwards [h1, hV.condExp_ae_le hst, h2] with ω hω1 hωV hω2
  exact le_min (hω1.trans hωV) hω2

private lemma isStoppingTime_dyadicCeil_hit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (q : ℝ≥0)
    (n : ℕ) :
    let M : ℕ := ⌈q * (2 : ℝ≥0) ^ n⌉₊ + 1
    let s : ℕ → ℝ≥0 := fun j ↦ min ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) q
    let 𝒢 : Filtration ℕ mΩ :=
      ⟨fun j ↦ ℱ (s j), fun _ _ hij ↦ ℱ.mono (min_le_min_right q
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le)), fun j ↦ ℱ.le (s j)⟩
    let k : Ω → ℕ := fun ω ↦
      if τ ω ≤ (q : WithTop ℝ≥0) then min ⌈(τ ω).untopA * (2 : ℝ≥0) ^ n⌉₊ M else M
    (∀ j₁ j₂, j₁ ≤ j₂ → s j₁ ≤ s j₂) ∧ s M = q ∧ (∀ ω, k ω ≤ M) ∧
      (∀ ω, τ ω ≤ (q : WithTop ℝ≥0) → k ω = ⌈(τ ω).untopA * (2 : ℝ≥0) ^ n⌉₊) ∧
      IsStoppingTime 𝒢 (fun ω ↦ (k ω : WithTop ℕ)) := by
  intro M s 𝒢 k
  have hs_mono : ∀ j₁ j₂, j₁ ≤ j₂ → s j₁ ≤ s j₂ := fun a b hab ↦
    min_le_min_right q (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le)
  have hq_le_div : q ≤ (M : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    rw [le_div_iff₀ (by positivity)]
    dsimp only [M]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈q * (2 : ℝ≥0) ^ n⌉₊)
  have hsM : s M = q := min_eq_right hq_le_div
  have hk_le_M (ω : Ω) : k ω ≤ M := by
    dsimp only [k]; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hk_eq {ω : Ω} (hτq : τ ω ≤ (q : WithTop ℝ≥0)) :
      k ω = ⌈(τ ω).untopA * (2 : ℝ≥0) ^ n⌉₊ := by
    have hτ_ne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτq
    have hτ_le_q : (τ ω).untopA ≤ q :=
      WithTop.coe_le_coe.mp (by rwa [coe_untopA hτ_ne])
    have hceil_le : ⌈(τ ω).untopA * (2 : ℝ≥0) ^ n⌉₊ ≤ M :=
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right hτ_le_q zero_le)).trans (Nat.le_succ _)
    simp only [k, hτq, ↓reduceIte, min_eq_left hceil_le]
  refine ⟨hs_mono, hsM, hk_le_M, fun _ ↦ hk_eq, ?_⟩
  intro j
  by_cases hj : M ≤ j
  · have heq : {ω | (k ω : WithTop ℕ) ≤ j} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ by exact_mod_cast (hk_le_M ω).trans hj
    change MeasurableSet[𝒢 j] {ω | (k ω : WithTop ℕ) ≤ j}
    rw [heq]; exact MeasurableSet.univ
  · have hj_lt : j < M := lt_of_not_ge hj
    have heq : {ω | (k ω : WithTop ℕ) ≤ j} = {ω | τ ω ≤ (s j : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      norm_cast
      by_cases hτq : τ ω ≤ (q : WithTop ℝ≥0)
      · have hτ_ne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτq
        have hτ_le_q : (τ ω).untopA ≤ q :=
          WithTop.coe_le_coe.mp (by rwa [coe_untopA hτ_ne])
        rw [hk_eq hτq, Nat.ceil_le, ← le_div_iff₀ (by positivity)]
        constructor
        · intro hdiv
          have hle : (τ ω).untopA ≤ s j := le_min hdiv hτ_le_q
          rw [← coe_untopA hτ_ne]
          exact WithTop.coe_le_coe.mpr hle
        · intro hτs
          have h1 : (τ ω).untopA ≤ s j :=
            WithTop.coe_le_coe.mp (by rwa [coe_untopA hτ_ne])
          exact h1.trans (min_le_left _ _)
      · have hk_eq_M : k ω = M := by dsimp only [k]; split_ifs; rfl
        rw [hk_eq_M]
        constructor
        · intro hMj; exact False.elim (hj_lt.not_ge hMj)
        · intro hτs
          exact False.elim (hτq (hτs.trans (WithTop.coe_le_coe.mpr (min_le_right _ _))))
    change MeasurableSet[𝒢 j] {ω | (k ω : WithTop ℕ) ≤ j}
    rw [heq]; exact hτ (s j)

private lemma supermartingale_integral_le_dyadic_hit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Supermartingale W ℱ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (q : ℝ≥0) (n : ℕ) :
    let F : Ω → ℝ := fun ω ↦
      W (if τ ω ≤ (q : WithTop ℝ≥0) then
        min ((⌈(τ ω).untopA * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n) q else q) ω
    AEStronglyMeasurable F P ∧ ∫ ω, W q ω ∂P ≤ ∫ ω, F ω ∂P := by
  intro F
  let M : ℕ := ⌈q * (2 : ℝ≥0) ^ n⌉₊ + 1
  let s : ℕ → ℝ≥0 := fun j ↦ min ((j : ℝ≥0) / (2 : ℝ≥0) ^ n) q
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun j ↦ ℱ (s j), fun _ _ hij ↦ ℱ.mono (min_le_min_right q
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le)), fun j ↦ ℱ.le (s j)⟩
  let k : Ω → ℕ := fun ω ↦
    if τ ω ≤ (q : WithTop ℝ≥0) then min ⌈(τ ω).untopA * (2 : ℝ≥0) ^ n⌉₊ M else M
  let κ : Ω → WithTop ℕ := fun ω ↦ (k ω : WithTop ℕ)
  obtain ⟨hs_mono, hsM, hk_le_M, hk_eq, hκ_stop⟩ := isStoppingTime_dyadicCeil_hit hτ q n
  change (∀ j₁ j₂, j₁ ≤ j₂ → s j₁ ≤ s j₂) at hs_mono
  change s M = q at hsM
  change (∀ ω, k ω ≤ M) at hk_le_M
  change (∀ ω, τ ω ≤ (q : WithTop ℝ≥0) → k ω = ⌈(τ ω).untopA * (2 : ℝ≥0) ^ n⌉₊) at hk_eq
  change IsStoppingTime 𝒢 κ at hκ_stop
  let Wd : ℕ → Ω → ℝ := fun j ω ↦ W (s j) ω
  have hWd_sup : Supermartingale Wd 𝒢 P :=
    ⟨fun j ↦ hW.stronglyAdapted (s j),
     fun i j hij ↦ hW.condExp_ae_le (hs_mono i j hij),
     fun j ↦ hW.integrable (s j)⟩
  have hstop_eq : stoppedValue Wd κ = F := by
    ext ω
    change W (s (k ω)) ω = _
    by_cases hτq : τ ω ≤ (q : WithTop ℝ≥0)
    · simp only [F, hτq, ↓reduceIte]
      rw [hk_eq ω hτq]
    · have hk_eq_M : k ω = M := by dsimp only [k]; split_ifs; rfl
      rw [hk_eq_M, hsM]
      dsimp only [F]; split_ifs; rfl
  have hle_M (ω : Ω) : κ ω ≤ (M : WithTop ℕ) := by
    simpa [κ] using WithTop.coe_le_coe.mpr (hk_le_M ω)
  have hmeas : AEStronglyMeasurable F P := by
    rw [← hstop_eq, stoppedValue_eq hle_M]
    exact (Finset.stronglyMeasurable_sum _ fun j _ ↦
      ((hWd_sup.stronglyAdapted j).mono (𝒢.le j)).indicator
        (𝒢.le j _ (hκ_stop.measurableSet_eq j))).aestronglyMeasurable
  have hopt := hWd_sup.neg.expected_stoppedValue_mono hκ_stop (isStoppingTime_const 𝒢 M)
    hle_M (fun _ ↦ le_rfl)
  have hM_eq : Wd M = W q := by ext ω; simp [Wd, hsM]
  simp only [stoppedValue_const, hM_eq, stoppedValue_neg, Pi.neg_apply, integral_neg,
    neg_le_neg_iff] at hopt
  exact ⟨hmeas, hstop_eq ▸ hopt⟩

private lemma supermartingale_ae_hit_zero_imp_rat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {V : ℝ≥0 → Ω → ℝ}
    (hV : Supermartingale V ℱ P) (hV0 : ∀ ω t, 0 ≤ V t ω) (hVc : ∀ ω, Continuous (V · ω))
    (q : ℝ≥0) :
    ∀ᵐ ω ∂P, hittingAfter V {0} 0 ω ≤ (q : WithTop ℝ≥0) → V q ω = 0 := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ min (V t ω) 1
  have hW_nn (ω : Ω) (t : ℝ≥0) : 0 ≤ W t ω := le_min (hV0 ω t) zero_le_one
  have hW_le (ω : Ω) (t : ℝ≥0) : W t ω ≤ 1 := min_le_right _ _
  have hWc (ω : Ω) : Continuous (W · ω) := (hVc ω).min continuous_const
  have hW_sup : Supermartingale W ℱ P := supermartingale_min_one hV hV0
  let τ : Ω → WithTop ℝ≥0 := hittingAfter V {0} 0
  have hτ : IsStoppingTime ℱ τ :=
    hV.stronglyAdapted.adapted.isStoppingTime_hittingAfter_of_isClosed hVc isClosed_singleton 0
  let F : ℕ → Ω → ℝ := fun n ω ↦
    W (if τ ω ≤ (q : WithTop ℝ≥0) then
      min ((⌈(τ ω).untopA * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n) q else q) ω
  have h_step (n : ℕ) : AEStronglyMeasurable (F n) P ∧ ∫ ω, W q ω ∂P ≤ ∫ ω, F n ω ∂P :=
    supermartingale_integral_le_dyadic_hit hW_sup hτ q n
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop
      (𝓝 (Set.indicator {ω | (q : WithTop ℝ≥0) < τ ω} (W q) ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hτq : τ ω ≤ (q : WithTop ℝ≥0)
    · have hnot : ω ∉ {ω | (q : WithTop ℝ≥0) < τ ω} := not_lt.mpr hτq
      rw [Set.indicator_of_notMem hnot]
      have hτ_ne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτq
      obtain ⟨u, hu_eq, _, huV⟩ := isClosed_singleton.exists_hittingAfter_eq (hVc ω) hτ_ne
      have hu_untop : (τ ω).untopA = u := by
        dsimp only [τ]; rw [hu_eq, untopA_coe]
      have hu_le_q : u ≤ q := WithTop.coe_le_coe.mp (hu_eq ▸ hτq)
      have huW : W u ω = 0 := by simp [W, Set.mem_singleton_iff.mp huV]
      have ht_lim : Tendsto (fun n : ℕ ↦ min ((⌈u * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n) q)
          atTop (𝓝 u) := by
        have h1 : Tendsto (fun n : ℕ ↦ (⌈u * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n)
            atTop (𝓝 u) := by
          have hmesh : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0) ^ n)⁻¹) atTop (𝓝 0) := by
            simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ 2⁻¹)
              (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
          have hup : Tendsto (fun n : ℕ ↦ u + ((2 : ℝ≥0) ^ n)⁻¹) atTop (𝓝 u) := by
            simpa using tendsto_const_nhds.add hmesh
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
            (fun n ↦ (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)) (fun n ↦ ?_)
          rw [div_le_iff₀ (by positivity)]
          have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ u * (2 : ℝ≥0) ^ n)
          have hinv : (2 : ℝ≥0) ^ n * ((2 : ℝ≥0) ^ n)⁻¹ = 1 :=
            mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℝ≥0) ≠ 0))
          simpa [add_mul, mul_assoc, hinv] using hlt.le
        simpa [min_eq_left hu_le_q] using h1.min (tendsto_const_nhds (x := q))
      have hW_lim := ((hWc ω).tendsto u).comp ht_lim
      rw [huW] at hW_lim
      refine hW_lim.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only [F, Function.comp_apply]
      simp only [hτq, ↓reduceIte, hu_untop]
    · have hgt : ω ∈ {ω | (q : WithTop ℝ≥0) < τ ω} := lt_of_not_ge hτq
      rw [Set.indicator_of_mem hgt]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      dsimp only [F]
      split_ifs
      · rfl
  have hlim_int : Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop
      (𝓝 (∫ ω, Set.indicator {ω | (q : WithTop ℝ≥0) < τ ω} (W q) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ (h_step n).1)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [F]; rw [Real.norm_of_nonneg (hW_nn ω _)]; exact hW_le ω _)
      hF_lim
  have hle_ind : ∫ ω, W q ω ∂P ≤
      ∫ ω, Set.indicator {ω | (q : WithTop ℝ≥0) < τ ω} (W q) ω ∂P :=
    ge_of_tendsto hlim_int (Eventually.of_forall fun n ↦ (h_step n).2)
  have hτq_meas : MeasurableSet {ω | τ ω ≤ (q : WithTop ℝ≥0)} := ℱ.le q _ (hτ q)
  have hsplit :
      ∫ ω, W q ω ∂P =
        ∫ ω in {ω | τ ω ≤ (q : WithTop ℝ≥0)}, W q ω ∂P +
          ∫ ω in {ω | (q : WithTop ℝ≥0) < τ ω}, W q ω ∂P := by
    rw [← integral_add_compl hτq_meas (hW_sup.integrable q)]
    congr 1
    have hc : {ω | τ ω ≤ (q : WithTop ℝ≥0)}ᶜ = {ω | (q : WithTop ℝ≥0) < τ ω} := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hc]
  have hgt_meas : MeasurableSet {ω | (q : WithTop ℝ≥0) < τ ω} := by
    have hc : {ω | (q : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (q : WithTop ℝ≥0)}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hc]; exact hτq_meas.compl
  rw [integral_indicator hgt_meas, hsplit] at hle_ind
  have hset_le : ∫ ω in {ω | τ ω ≤ (q : WithTop ℝ≥0)}, W q ω ∂P ≤ 0 := by linarith
  have hset_ge : 0 ≤ ∫ ω in {ω | τ ω ≤ (q : WithTop ℝ≥0)}, W q ω ∂P :=
    setIntegral_nonneg hτq_meas fun ω _ ↦ hW_nn ω q
  have hset_zero : ∫ ω in {ω | τ ω ≤ (q : WithTop ℝ≥0)}, W q ω ∂P = 0 :=
    le_antisymm hset_le hset_ge
  have hae_res : ∀ᵐ ω ∂P.restrict {ω | τ ω ≤ (q : WithTop ℝ≥0)}, W q ω = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ hW_nn ω q)
      (hW_sup.integrable q).integrableOn).mp hset_zero
  rw [ae_restrict_iff' hτq_meas] at hae_res
  filter_upwards [hae_res] with ω hω hτq
  have hW0 : min (V q ω) 1 = 0 := hω hτq
  rcases min_choice (V q ω) 1 with hVeq | h1
  · exact hW0 ▸ hVeq.symm
  · exact absurd (h1.symm.trans hW0) one_ne_zero

/-- Every nonnegative continuous `ℱ`-supermartingale stays at zero almost surely once it hits
zero. -/
theorem supermartingale_ae_forall_eq_zero_of_le_of_nonneg_of_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {V : ℝ≥0 → Ω → ℝ}
    (hV : Supermartingale V ℱ P) (hV0 : ∀ ω t, 0 ≤ V t ω)
    (hVc : ∀ ω, Continuous (V · ω)) :
    ∀ᵐ ω ∂P, ∀ t s : ℝ≥0, t ≤ s → V t ω = 0 → V s ω = 0 := by
  let Qnn := {q : ℚ // 0 ≤ q}
  let toNN : Qnn → ℝ≥0 := fun q ↦ ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩
  have : Countable Qnn := Subtype.countable
  have hrat : ∀ᵐ ω ∂P, ∀ q : Qnn,
      hittingAfter V {0} 0 ω ≤ (toNN q : WithTop ℝ≥0) → V (toNN q) ω = 0 :=
    ae_all_iff.mpr fun q ↦ supermartingale_ae_hit_zero_imp_rat hV hV0 hVc (toNN q)
  filter_upwards [hrat] with ω hω t s hts hVt
  have hτt : hittingAfter V {0} 0 ω ≤ (t : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) hVt
  have hτs : hittingAfter V {0} 0 ω ≤ (s : WithTop ℝ≥0) :=
    hτt.trans (WithTop.coe_le_coe.mpr hts)
  have hex (n : ℕ) :
      ∃ q : Qnn, s < toNN q ∧ (q.1 : ℝ) < (s : ℝ) + 1 / ((n : ℝ) + 1) := by
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn (lt_add_of_pos_right (s : ℝ) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    have hq0 : 0 ≤ q := by exact_mod_cast s.2.trans hq1.le
    refine ⟨⟨q, hq0⟩, ?_, hq2⟩
    exact NNReal.coe_lt_coe.mp hq1
  choose q hq_gt hq_lt using hex
  have hq_lim : Tendsto (fun n ↦ toNN (q n)) atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    have hup : Tendsto (fun n : ℕ ↦ (s : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s : ℝ)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ NNReal.coe_le_coe.mpr (hq_gt n).le) (fun n ↦ (hq_lt n).le)
  have hVq (n : ℕ) : V (toNN (q n)) ω = 0 :=
    hω (q n) (hτs.trans (WithTop.coe_le_coe.mpr (hq_gt n).le))
  have hV_lim : Tendsto (fun n ↦ V (toNN (q n)) ω) atTop (𝓝 (V s ω)) :=
    ((hVc ω).tendsto s).comp hq_lim
  simp_rw [hVq] at hV_lim
  exact tendsto_nhds_unique hV_lim tendsto_const_nhds

end ZeroAbsorption

end Papers.arxiv_2102_10943
