module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengru Fang, Jingjing Wang, Yong Ren, Zhu
   Han, H. Vincent Poor, Lajos Hanzo, "Age of Information in Energy Harvesting Aided Massive
   Multiple Access Networks", arXiv:2112.12326 (v1), https://arxiv.org/abs/2112.12326. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.Queueing.AgeOfInformation.ContinuousAoI

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# AoI Trajectory Foundations, Per-Packet AoI, and Closed-Form Peak AoI Functions

This module formalizes the foundational Age of Information (AoI) trajectory definitions, peak
AoI identity, per-packet AoI integral, bridge to
`PaperLib.Probability.AgeOfInformation.ContinuousAoI` (`ProbabilityTheory.ageOfInformation`),
and Eq. (11) discrepancy counterexample/repair of Section III (`AoI_EH_mMTC.tex:318-348`),
together with the closed-form multiple-vacation and start-up threshold peak AoI functions and
FDMA subchannel bandwidth of Sections III-A–C:

- **Instantaneous AoI, peak AoI, and expectations (Eq. (9)–(10))**: `genInterval`,
  `systemDelay`, `peakAoI`, `aoiLatestGen`, `aoiProcess`, linear unit-slope growth on
  `[β (i - 1), β i)`, left-limit convergence to `peakAoI α β i`,
  `peakAoI_eq_genInterval_add_systemDelay`, and expectation linearity `integral_peakAoI_eq_add`.
- **Per-packet AoI trapezoid, `ContinuousAoI` bridge, and Eq. (11) discrepancy**:
  `aoiTrapezoidArea`, `intervalIntegral_aoiProcess_eq_trapezoid`, `aoiTrapezoidArea_eq`,
  `aoiProcess_eq_ageOfInformation_on_Ico`, `intervalIntegral_ageOfInformation_eq_trapezoid`,
  `perPacketAoI`, `perPacketAoI_eq_div_intervalIntegral_ageOfInformation`, repaired identity
  `perPacketAoI_eq_half_add`, expected per-packet AoI `integral_perPacketAoI_eq`, mean
  inter-generation renewal limit `tendsto_div_arrivalCount_eq_meanGenInterval` (`L340`), schedule
  non-vacuity `aoiSchedule_standing_nonvacuous`, and formal counterexamples
  `eq11_middle_expr_ne_perPacketAoI`, `eq11_index_mismatch_example`, and
  `eq11_literal_identity_false` refuting the extraneous factor of `2` and the unshifted
  denominator index in Eq. (11).
- **Closed-form Peak AoI functions and subchannel bandwidth**: `peakAoIMV` (Eq. (21)),
  `peakAoIST` (Eq. (25)), `fdmaSubBandwidth` (Section III-B), and their classical `M/D/1`
  coincidence `peakAoIMV_zero_eq_peakAoIST_one`.

## Source correspondence (`AoI_EH_mMTC.tex`)

- Eq. (9) (L328–332): `aoiLatestGen`, `aoiProcess`, `aoiProcess_eq_of_lt`,
  `tendsto_aoiProcess_left`, `aoiProcess_eq_ageOfInformation_on_Ico`.
- Eq. (10) (L335–339): `genInterval`, `systemDelay`, `peakAoI`,
  `peakAoI_eq_genInterval_add_systemDelay`, `integral_peakAoI_eq_add`.
- Eq. (11) (L340–348): `tendsto_div_arrivalCount_eq_meanGenInterval`,
  `aoiTrapezoidArea`, `intervalIntegral_aoiProcess_eq_trapezoid`,
  `intervalIntegral_ageOfInformation_eq_trapezoid`, `perPacketAoI`,
  `perPacketAoI_eq_div_gen_delay`, `perPacketAoI_eq_div_intervalIntegral_ageOfInformation`,
  `perPacketAoI_eq_half_add`, `integral_perPacketAoI_eq`, `eq11MiddleExpr`,
  `eq11_middle_expr_ne_perPacketAoI`, `eq11_index_mismatch_example`,
  `eq11_literal_identity_false`, `aoiSchedule_standing_nonvacuous`.
- Eq. (21) (L465), Eq. (25) (L501), Section III-B
  (`L528`): `peakAoIMV`, `peakAoIST`, `fdmaSubBandwidth`.

## Source discrepancies

- **Eq. (11) discrepancy (`AoI_EH_mMTC.tex:343`)**: Eq. (11) contains an extraneous factor of `2`
  in the middle denominator `2(G_n^{[i+1]} + D_n^{[i+1]} - D_n^{[i]})` (which yields
  `(D_n + A_p) / 4` instead of `(D_n + A_p) / 2`) and uses `β_n^{[i]} - β_n^{[i-1]}` instead
  of `β_n^{[i+1]} - β_n^{[i]}` in the first fraction relative to `Q^{[i]}`. See
  `eq11_middle_expr_ne_perPacketAoI`, `eq11_index_mismatch_example`,
  `eq11_literal_identity_false`, and the repaired identity `perPacketAoI_eq_half_add`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2112_12326

open Filter MeasureTheory intervalIntegral
open scoped Topology

public section

/-! ### 1. AoI Trajectory, Generation Interval, System Delay, and Peak AoI (Eq. (9)–(10)) -/

/-- Inter-generation interval `G_n^{[i]} = α_n^{[i]} - α_n^{[i-1]}` between consecutive status
updates `i - 1` and `i` (`i ≥ 1`). -/
def genInterval (α : ℕ → ℝ) (i : ℕ) : ℝ :=
  α i - α (i - 1)

/-- Unapplied definitional equality for `genInterval`. -/
theorem genInterval_def : genInterval = fun α i ↦ α i - α (i - 1) := by
  unfold genInterval
  rfl

/-- Pointwise evaluation of `genInterval`. -/
@[simp, grind =]
theorem genInterval_apply (α : ℕ → ℝ) (i : ℕ) : genInterval α i = α i - α (i - 1) := by
  unfold genInterval
  rfl

/-- System delay `D_n^{[i]} = β_n^{[i]} - α_n^{[i]}` of the `i`-th status update from generation
to base-station reception. -/
def systemDelay (α β : ℕ → ℝ) (i : ℕ) : ℝ :=
  β i - α i

/-- Unapplied definitional equality for `systemDelay`. -/
theorem systemDelay_def : systemDelay = fun α β i ↦ β i - α i := by
  unfold systemDelay
  rfl

/-- Pointwise evaluation of `systemDelay`. -/
@[simp, grind =]
theorem systemDelay_apply (α β : ℕ → ℝ) (i : ℕ) : systemDelay α β i = β i - α i := by
  unfold systemDelay
  rfl

/-- Instantaneous peak AoI `A_{p,n}^{[i]} = β_n^{[i]} - α_n^{[i-1]}` just prior to reception of
the `i`-th status update (`i ≥ 1`, Eq. (10)). -/
def peakAoI (α β : ℕ → ℝ) (i : ℕ) : ℝ :=
  β i - α (i - 1)

/-- Unapplied definitional equality for `peakAoI`. -/
theorem peakAoI_def : peakAoI = fun α β i ↦ β i - α (i - 1) := by
  unfold peakAoI
  rfl

/-- Pointwise evaluation of `peakAoI`. -/
@[simp, grind =]
theorem peakAoI_apply (α β : ℕ → ℝ) (i : ℕ) : peakAoI α β i = β i - α (i - 1) := by
  unfold peakAoI
  rfl

/-- Pathwise decomposition of peak AoI into generation interval plus system delay
`A_{p,n}^{[i]} = G_n^{[i]} + D_n^{[i]}` (Eq. (10)). -/
theorem peakAoI_eq_genInterval_add_systemDelay (α β : ℕ → ℝ) (i : ℕ) :
    peakAoI α β i = genInterval α i + systemDelay α β i := by
  rw [peakAoI_apply, genInterval_apply, systemDelay_apply]
  ring

/-- Expectation decomposition of peak AoI `𝔼[A_{p,n}^{[i]}] = 𝔼[G_n^{[i]}] + 𝔼[D_n^{[i]}]`
(Eq. (10)) over random generation/delivery processes `α β : Ω → ℕ → ℝ`. -/
theorem integral_peakAoI_eq_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β : Ω → ℕ → ℝ} (i : ℕ)
    (hG : Integrable (fun ω ↦ genInterval (α ω) i) μ)
    (hD : Integrable (fun ω ↦ systemDelay (α ω) (β ω) i) μ) :
    ∫ ω, peakAoI (α ω) (β ω) i ∂μ =
      (∫ ω, genInterval (α ω) i ∂μ) + (∫ ω, systemDelay (α ω) (β ω) i ∂μ) := by
  simp_rw [peakAoI_eq_genInterval_add_systemDelay]
  exact integral_add hG hD

/-- Generation timestamp of the latest packet delivered before or at time `t` across the window
`[β (i - 1), β i]` (`α_n^{[i]}(t)` in Eq. (9)). -/
noncomputable def aoiLatestGen (α β : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  if t < β i then α (i - 1) else α i

/-- Unapplied definitional equality for `aoiLatestGen`. -/
theorem aoiLatestGen_def :
    aoiLatestGen = fun α β i t ↦ if t < β i then α (i - 1) else α i := by
  unfold aoiLatestGen
  rfl

/-- Pointwise evaluation of `aoiLatestGen`. -/
@[simp, grind =]
theorem aoiLatestGen_apply (α β : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    aoiLatestGen α β i t = if t < β i then α (i - 1) else α i := by
  unfold aoiLatestGen
  rfl

/-- Instantaneous Age of Information `A_n^{[i]}(t) = t - α_n^{[i]}(t)` (Eq. (9)). -/
noncomputable def aoiProcess (α β : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  t - aoiLatestGen α β i t

/-- Unapplied definitional equality for `aoiProcess`. -/
theorem aoiProcess_def : aoiProcess = fun α β i t ↦ t - aoiLatestGen α β i t := by
  unfold aoiProcess
  rfl

/-- Pointwise evaluation of `aoiProcess`. -/
@[simp, grind =]
theorem aoiProcess_apply (α β : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    aoiProcess α β i t = t - aoiLatestGen α β i t := by
  unfold aoiProcess
  rfl

/-- On `[β (i - 1), β i)`, the instantaneous AoI grows linearly as `t - α (i - 1)`. -/
theorem aoiProcess_eq_of_lt {α β : ℕ → ℝ} {i : ℕ} {t : ℝ} (ht : t < β i) :
    aoiProcess α β i t = t - α (i - 1) := by
  rw [aoiProcess_apply, aoiLatestGen_apply]
  split_ifs
  rfl

/-- At the delivery instant `t = β i`, the instantaneous AoI resets to `systemDelay α β i`. -/
theorem aoiProcess_at_delivery (α β : ℕ → ℝ) (i : ℕ) :
    aoiProcess α β i (β i) = systemDelay α β i := by
  rw [aoiProcess_apply, aoiLatestGen_apply, systemDelay_apply]
  split_ifs
  · linarith
  · rfl

/-- As `t` approaches `β i` from the left, the instantaneous AoI converges to `peakAoI α β i`. -/
theorem tendsto_aoiProcess_left (α β : ℕ → ℝ) (i : ℕ) :
    Tendsto (aoiProcess α β i) (𝓝[<] (β i)) (𝓝 (peakAoI α β i)) := by
  have heq : aoiProcess α β i =ᶠ[𝓝[<] (β i)] fun t ↦ t - α (i - 1) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < β i)
    exact aoiProcess_eq_of_lt ht
  refine Tendsto.congr' heq.symm ?_
  rw [peakAoI_apply]
  exact ((continuous_id.sub continuous_const).tendsto (β i)).mono_left nhdsWithin_le_nhds

/-! ### 2. Per-Packet AoI Trapezoid, `ContinuousAoI` Bridge, and Eq. (11) Discrepancy -/

/-- Area `Q^{[i]} = ∫_{β_i}^{β_{i+1}} (t - α_i) dt` of the `i`-th AoI trapezoid between
deliveries `β i` and `β (i + 1)` (Section III & Figure `fig:paoi`). -/
noncomputable def aoiTrapezoidArea (α β : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∫ t in (β i)..(β (i + 1)), (t - α i)

/-- Unapplied definitional equality for `aoiTrapezoidArea`. -/
theorem aoiTrapezoidArea_def :
    aoiTrapezoidArea = fun α β i ↦ ∫ t in (β i)..(β (i + 1)), (t - α i) := by
  unfold aoiTrapezoidArea
  rfl

/-- Pointwise evaluation of `aoiTrapezoidArea`. -/
@[simp, grind =]
theorem aoiTrapezoidArea_apply (α β : ℕ → ℝ) (i : ℕ) :
    aoiTrapezoidArea α β i = ∫ t in (β i)..(β (i + 1)), (t - α i) := by
  unfold aoiTrapezoidArea
  rfl

/-- For consecutive deliveries `β i ≤ β (i + 1)`, the interval integral of `aoiProcess α β (i + 1)`
over `[β i, β (i + 1)]` equals `aoiTrapezoidArea α β i`. -/
theorem intervalIntegral_aoiProcess_eq_trapezoid (α β : ℕ → ℝ) (i : ℕ) (hβ : β i ≤ β (i + 1)) :
    ∫ t in (β i)..(β (i + 1)), aoiProcess α β (i + 1) t = aoiTrapezoidArea α β i := by
  rw [aoiTrapezoidArea_apply]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ β (i + 1) := ae_iff.mpr (by simp)
  filter_upwards [hne] with t ht hmem
  rw [Set.uIoc_of_le hβ] at hmem
  rw [aoiProcess_eq_of_lt (lt_of_le_of_ne hmem.2 ht), Nat.add_sub_cancel]

/-- Closed-form trapezoid area formula
`Q^{[i]} = ((D_n^{[i]} + A_{p,n}^{[i+1]}) / 2) * (β_n^{[i+1]} - β_n^{[i]})`. -/
theorem aoiTrapezoidArea_eq (α β : ℕ → ℝ) (i : ℕ) :
    aoiTrapezoidArea α β i =
      ((systemDelay α β i + peakAoI α β (i + 1)) / 2) * (β (i + 1) - β i) := by
  rw [aoiTrapezoidArea_apply, systemDelay_apply, peakAoI_apply]
  have hint :
      (∫ t in (β i)..(β (i + 1)), (t - α i)) =
        (∫ t in (β i)..(β (i + 1)), t) - ∫ _ in (β i)..(β (i + 1)), α i :=
    intervalIntegral.integral_sub intervalIntegrable_id intervalIntegrable_const
  rw [hint, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  have hsub : i + 1 - 1 = i := Nat.add_sub_cancel i 1
  rw [hsub]
  ring

/-- On `[β (i - 1), β i)` (`i ≥ 1`) with monotone delivery times `β`, `aoiProcess α β i` agrees
with the canonical continuous-time AoI carrier `ProbabilityTheory.ageOfInformation α β`. -/
theorem aoiProcess_eq_ageOfInformation_on_Ico {α β : ℕ → ℝ} {i : ℕ} {t : ℝ}
    (hi : 1 ≤ i) (hβ : Monotone β) (h₁ : β (i - 1) ≤ t) (h₂ : t < β i) :
    aoiProcess α β i t = PaperLib.ProbabilityTheory.ageOfInformation α β t := by
  rw [aoiProcess_eq_of_lt h₂, PaperLib.ProbabilityTheory.ageOfInformation_eq_on_Ico hi hβ h₁ h₂]

/-- For any monotone delivery sequence `β`, the interval integral of the canonical carrier
`ProbabilityTheory.ageOfInformation α β` over `[β i, β (i + 1)]` equals
`aoiTrapezoidArea α β i`. -/
theorem intervalIntegral_ageOfInformation_eq_trapezoid {α β : ℕ → ℝ} (i : ℕ) (hβ : Monotone β) :
    ∫ t in (β i)..(β (i + 1)), PaperLib.ProbabilityTheory.ageOfInformation α β t =
      aoiTrapezoidArea α β i := by
  rw [← intervalIntegral_aoiProcess_eq_trapezoid α β i (hβ (Nat.le_succ i))]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ β (i + 1) := ae_iff.mpr (by simp)
  filter_upwards [hne] with t ht hmem
  rw [Set.uIoc_of_le (hβ (Nat.le_succ i))] at hmem
  have hle : β ((i + 1) - 1) ≤ t := by
    rw [Nat.add_sub_cancel]
    exact hmem.1.le
  exact (aoiProcess_eq_ageOfInformation_on_Ico (Nat.succ_pos i) hβ hle
    (lt_of_le_of_ne hmem.2 ht)).symm

/-- Renewal-counting limit `𝔼[G_n] = lim_{T → ∞} T / ∑_{i=1}^∞ 𝟏_{α_n^{[i]} < T}` relating the
long-run time-to-arrival ratio to the empirical mean inter-generation interval (`L340`). -/
theorem tendsto_div_arrivalCount_eq_meanGenInterval {α : ℕ → ℝ} {μ_G : ℝ}
    (h0 : α 0 = 0) (hmono : StrictMono α) (htop : Tendsto α atTop atTop)
    (hmean :
      Tendsto (fun K : ℕ ↦ (∑ i ∈ Finset.Icc 1 K, genInterval α i) / (K : ℝ)) atTop (𝓝 μ_G))
    (hμ : 0 < μ_G) :
    Tendsto (fun T : ℝ ↦ T / (Nat.card {i : ℕ | 1 ≤ i ∧ α i < T} : ℝ)) atTop (𝓝 μ_G) := by
  have hsum : ∀ K : ℕ, ∑ i ∈ Finset.Icc 1 K, genInterval α i = α K := by
    intro K
    induction K with
    | zero =>
      simp [h0]
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), ih, genInterval_apply, Nat.add_sub_cancel]
      ring
  have hα_div : Tendsto (fun K : ℕ ↦ α K / (K : ℝ)) atTop (𝓝 μ_G) := by
    simpa only [hsum] using hmean
  let S : ℝ → Set ℕ := fun T ↦ {i : ℕ | 1 ≤ i ∧ α i < T}
  let k : ℝ → ℕ := fun T ↦ Nat.card (S T)
  have hS_fin : ∀ T : ℝ, (S T).Finite := by
    intro T
    obtain ⟨N, hN⟩ := (htop.eventually (eventually_ge_atTop T)).exists
    refine (Finset.finite_toSet (Finset.Icc 1 N)).subset fun i hi ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hi.1, ?_⟩
    by_contra hnot
    have hle : N ≤ i := Nat.not_le.mp hnot |>.le
    have hlt : α i < T := hi.2
    linarith [hmono.monotone hle]
  have hS_eq : ∀ {T : ℝ}, α 1 < T → S T = (Finset.Icc 1 (k T) : Set ℕ) := by
    intro T hT
    have hfin := hS_fin T
    have hk_eq : k T = hfin.toFinset.card := by
      simp only [k, Nat.card_coe_set_eq, Set.ncard_def]
      exact (Set.Finite.encard_eq_coe_toFinset_card hfin).symm ▸ rfl
    have hsub : hfin.toFinset ⊆ Finset.Icc 1 hfin.toFinset.card := by
      intro m hm
      rw [Set.Finite.mem_toFinset] at hm
      have hIcc_sub : Finset.Icc 1 m ⊆ hfin.toFinset := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Set.Finite.mem_toFinset]
        exact ⟨hj.1, lt_of_le_of_lt (hmono.monotone hj.2) hm.2⟩
      have hcard_le := Finset.card_le_card hIcc_sub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard_le
      exact Finset.mem_Icc.mpr ⟨hm.1, hcard_le⟩
    have hfeq : hfin.toFinset = Finset.Icc 1 hfin.toFinset.card := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    ext i
    rw [← Set.Finite.mem_toFinset hfin, hfeq, ← hk_eq, Finset.mem_coe]
  have hk_pos : ∀ {T : ℝ}, α 1 < T → 1 ≤ k T := by
    intro T hT
    have hmem1 : 1 ∈ S T := ⟨le_rfl, hT⟩
    have heq := hS_eq hT
    rw [heq] at hmem1
    exact (Finset.mem_Icc.mp hmem1).2
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨α (max M 1) + 1, fun T hT ↦ ?_⟩
    have h1 : α 1 < T := lt_of_le_of_lt (hmono.monotone (le_max_right M 1)) (by linarith)
    have hmem : max M 1 ∈ S T := ⟨le_max_right M 1, by linarith⟩
    rw [hS_eq h1, Finset.mem_coe, Finset.mem_Icc] at hmem
    exact le_trans (le_max_left M 1) hmem.2
  have h_lower : Tendsto (fun T : ℝ ↦ α (k T) / (k T : ℝ)) atTop (𝓝 μ_G) :=
    hα_div.comp hk_top
  have h_succ_ratio : Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) / (K : ℝ)) atTop (𝓝 1) := by
    have heq : (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) / (K : ℝ)) =ᶠ[atTop]
        fun K : ℕ ↦ 1 + (K : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hKne]
    refine Tendsto.congr' heq.symm ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h_upper_seq :
      Tendsto (fun K : ℕ ↦ (α (K + 1) / ((K + 1 : ℕ) : ℝ)) * (((K + 1 : ℕ) : ℝ) / (K : ℝ)))
        atTop (𝓝 μ_G) := by
    simpa [mul_one] using (hα_div.comp (tendsto_add_atTop_nat 1)).mul h_succ_ratio
  have h_upper :
      Tendsto (fun T : ℝ ↦ (α (k T + 1) / ((k T + 1 : ℕ) : ℝ)) * (((k T + 1 : ℕ) : ℝ) / (k T : ℝ)))
        atTop (𝓝 μ_G) :=
    h_upper_seq.comp hk_top
  have hpos_ev : ∀ᶠ K in atTop, 0 < α K / (K : ℝ) :=
    hα_div.eventually (eventually_gt_nhds hμ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (α 1), hk_top.eventually hpos_ev] with T hT hpos
    have hk1 : 1 ≤ k T := hk_pos hT
    have hk_cast_pos : (0 : ℝ) < (k T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα_pos : 0 < α (k T) := (div_pos_iff_of_pos_right hk_cast_pos).mp hpos
    have hmem : k T ∈ S T := by
      rw [hS_eq hT, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hk1, le_rfl⟩
    exact div_le_div_of_nonneg_right (le_of_lt (by linarith [hα_pos, hmem.2])) hk_cast_pos.le
  · filter_upwards [eventually_gt_atTop (α 1)] with T hT
    have hk1 : 1 ≤ k T := hk_pos hT
    have hk_cast_pos : (0 : ℝ) < (k T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_ne : ((k T + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnotmem : k T + 1 ∉ S T := by
      rw [hS_eq hT, Finset.mem_coe, Finset.mem_Icc]
      omega
    have hle_succ : T ≤ α (k T + 1) := by
      by_contra hlt
      exact hnotmem ⟨by omega, not_le.mp hlt⟩
    calc
      T / (k T : ℝ) ≤ α (k T + 1) / (k T : ℝ) :=
        div_le_div_of_nonneg_right hle_succ hk_cast_pos.le
      _ = (α (k T + 1) / ((k T + 1 : ℕ) : ℝ)) * (((k T + 1 : ℕ) : ℝ) / (k T : ℝ)) := by
        field_simp [hk1_ne]

/-- Exact inter-delivery width identity
`β_n^{[i+1]} - β_n^{[i]} = G_n^{[i+1]} + D_n^{[i+1]} - D_n^{[i]}`. -/
theorem deliveryInterval_eq (α β : ℕ → ℝ) (i : ℕ) :
    β (i + 1) - β i = genInterval α (i + 1) + systemDelay α β (i + 1) - systemDelay α β i := by
  rw [genInterval_apply, systemDelay_apply, systemDelay_apply, Nat.add_sub_cancel]
  ring

/-- Repaired per-packet AoI `Ā_n^{[i]} = Q^{[i]} / (β_n^{[i+1]} - β_n^{[i]})` matching the area
of trapezoid `Q^{[i]}` divided by its true base width `[β_n^{[i]}, β_n^{[i+1]}]` (Eq. (11)). -/
noncomputable def perPacketAoI (α β : ℕ → ℝ) (i : ℕ) : ℝ :=
  aoiTrapezoidArea α β i / (β (i + 1) - β i)

/-- Unapplied definitional equality for `perPacketAoI`. -/
theorem perPacketAoI_def :
    perPacketAoI = fun α β i ↦ aoiTrapezoidArea α β i / (β (i + 1) - β i) := by
  unfold perPacketAoI
  rfl

/-- Pointwise evaluation of `perPacketAoI`. -/
@[simp, grind =]
theorem perPacketAoI_apply (α β : ℕ → ℝ) (i : ℕ) :
    perPacketAoI α β i = aoiTrapezoidArea α β i / (β (i + 1) - β i) := by
  unfold perPacketAoI
  rfl

/-- Repaired middle form of Eq. (11) without the spurious factor of `2`:
`Q^{[i]} / (β_n^{[i+1]} - β_n^{[i]}) = Q^{[i]} / (G_n^{[i+1]} + D_n^{[i+1]} - D_n^{[i]})`. -/
theorem perPacketAoI_eq_div_gen_delay (α β : ℕ → ℝ) (i : ℕ) :
    perPacketAoI α β i =
      aoiTrapezoidArea α β i /
        (genInterval α (i + 1) + systemDelay α β (i + 1) - systemDelay α β i) := by
  rw [perPacketAoI_apply, deliveryInterval_eq]

/-- Exact evaluation `perPacketAoI α β i = (D_n^{[i]} + A_{p,n}^{[i+1]}) / 2` whenever
`β_n^{[i]} ≠ β_n^{[i+1]}` (repaired Eq. (11)). -/
theorem perPacketAoI_eq_half_add {α β : ℕ → ℝ} {i : ℕ} (hβ : β i ≠ β (i + 1)) :
    perPacketAoI α β i = (systemDelay α β i + peakAoI α β (i + 1)) / 2 := by
  rw [perPacketAoI_apply, aoiTrapezoidArea_eq]
  have hne : β (i + 1) - β i ≠ 0 := sub_ne_zero.mpr hβ.symm
  field_simp [hne]

/-- Repaired per-packet AoI equals the interval average of the canonical continuous-time AoI
carrier `ProbabilityTheory.ageOfInformation α β` over `[β i, β (i + 1)]`. -/
theorem perPacketAoI_eq_div_intervalIntegral_ageOfInformation {α β : ℕ → ℝ}
    (i : ℕ) (hβ : Monotone β) :
    perPacketAoI α β i =
      (∫ t in (β i)..(β (i + 1)), PaperLib.ProbabilityTheory.ageOfInformation α β t) /
        (β (i + 1) - β i) := by
  rw [perPacketAoI_apply, intervalIntegral_ageOfInformation_eq_trapezoid i hβ]

/-- Expected per-packet AoI identity `𝔼[Ā_n^{[i]}] = (𝔼[D_n^{[i]}] + 𝔼[A_{p,n}^{[i+1]}]) / 2`
(Section III, L348) over random generation/delivery trajectories `α β : Ω → ℕ → ℝ` with a.e.
distinct consecutive deliveries `β ω i ≠ β ω (i + 1)`. -/
theorem integral_perPacketAoI_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β : Ω → ℕ → ℝ} (i : ℕ) (hβ : ∀ᵐ ω ∂μ, β ω i ≠ β ω (i + 1))
    (hD : Integrable (fun ω ↦ systemDelay (α ω) (β ω) i) μ)
    (hAp : Integrable (fun ω ↦ peakAoI (α ω) (β ω) (i + 1)) μ) :
    ∫ ω, perPacketAoI (α ω) (β ω) i ∂μ =
      ((∫ ω, systemDelay (α ω) (β ω) i ∂μ) +
        (∫ ω, peakAoI (α ω) (β ω) (i + 1) ∂μ)) / 2 := by
  have hae : (fun ω ↦ perPacketAoI (α ω) (β ω) i) =ᵐ[μ]
      fun ω ↦ (systemDelay (α ω) (β ω) i + peakAoI (α ω) (β ω) (i + 1)) / 2 :=
    hβ.mono fun _ hω ↦ perPacketAoI_eq_half_add hω
  rw [integral_congr_ae hae, MeasureTheory.integral_div, integral_add hD hAp]

/-- The literal middle expression `Q^{[i]} / (2 * (G_n^{[i+1]} + D_n^{[i+1]} - D_n^{[i]}))`
written in Eq. (11) (`AoI_EH_mMTC.tex:344`). -/
noncomputable def eq11MiddleExpr (α β : ℕ → ℝ) (i : ℕ) : ℝ :=
  aoiTrapezoidArea α β i /
    (2 * (genInterval α (i + 1) + systemDelay α β (i + 1) - systemDelay α β i))

/-- Unapplied definitional equality for `eq11MiddleExpr`. -/
theorem eq11MiddleExpr_def :
    eq11MiddleExpr = fun α β i ↦
      aoiTrapezoidArea α β i /
        (2 * (genInterval α (i + 1) + systemDelay α β (i + 1) - systemDelay α β i)) := by
  unfold eq11MiddleExpr
  rfl

/-- Pointwise evaluation of `eq11MiddleExpr`. -/
@[simp, grind =]
theorem eq11MiddleExpr_apply (α β : ℕ → ℝ) (i : ℕ) :
    eq11MiddleExpr α β i =
      aoiTrapezoidArea α β i /
        (2 * (genInterval α (i + 1) + systemDelay α β (i + 1) - systemDelay α β i)) := by
  unfold eq11MiddleExpr
  rfl

/-- Eq. (11) discrepancy algebraic proof: the literal middle fraction in Eq. (11) simplifies to
`(D_n^{[i]} + A_{p,n}^{[i+1]}) / 4` rather than `(D_n^{[i]} + A_{p,n}^{[i+1]}) / 2`. -/
theorem eq11_middle_expr_eq_quarter_add {α β : ℕ → ℝ} {i : ℕ} (hβ : β i ≠ β (i + 1)) :
    eq11MiddleExpr α β i = (systemDelay α β i + peakAoI α β (i + 1)) / 4 := by
  rw [eq11MiddleExpr_apply, ← deliveryInterval_eq, aoiTrapezoidArea_eq]
  have hne : β (i + 1) - β i ≠ 0 := sub_ne_zero.mpr hβ.symm
  field_simp [hne]
  ring

/-- **Eq. (11) Discrepancy Counterexample Theorem**: for EVERY arrival/delivery schedule with
`α_i < β_i` and `β_i < β_{i+1}`, the literal middle expression `eq11MiddleExpr α β i` of Eq. (11)
is strictly half of `perPacketAoI` and hence strictly unequal to
`(D_n^{[i]} + A_{p,n}^{[i+1]}) / 2`. -/
theorem eq11_middle_expr_ne_perPacketAoI {α β : ℕ → ℝ} {i : ℕ}
    (hgen : α i < β i) (hmonoβ : β i < β (i + 1)) :
    eq11MiddleExpr α β i < perPacketAoI α β i ∧
      eq11MiddleExpr α β i ≠ (systemDelay α β i + peakAoI α β (i + 1)) / 2 := by
  have hne : β i ≠ β (i + 1) := hmonoβ.ne
  rw [eq11_middle_expr_eq_quarter_add hne, perPacketAoI_eq_half_add hne]
  have hDpos : 0 < systemDelay α β i := by
    rw [systemDelay_apply]
    linarith
  have hAppos : 0 < peakAoI α β (i + 1) := by
    rw [peakAoI_apply, Nat.add_sub_cancel]
    linarith
  refine ⟨by linarith, by linarith⟩

/-- Non-vacuity witness showing that the standing arrival and delivery schedule hypotheses
`α k < β k`, `α k ≤ α (k + 1)`, and `β k < β (k + 1)` are jointly satisfiable. -/
theorem aoiSchedule_standing_nonvacuous :
    ∃ (α β : ℕ → ℝ), ∀ k : ℕ, α k < β k ∧ α k ≤ α (k + 1) ∧ β k < β (k + 1) := by
  refine ⟨fun k ↦ (k : ℝ), fun k ↦ (k : ℝ) + 1 / 2, fun k ↦ ?_⟩
  push_cast
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Concrete non-vacuous counterexample witnessing both flaws in Eq. (11)
(`AoI_EH_mMTC.tex:343-344`): with `α k = k` and `β k = k + 1/2` for `k ≤ 1` and `β k = k + 3/2`
for `k ≥ 2` (so consecutive intervals have widths `1` and `2`), all standing assumptions
`α k < β k`, `α k ≤ α (k + 1)`, and `β k < β (k + 1)` hold, yet at `i = 1` the unshifted first
fraction `Q^{[1]} / (β 1 - β 0) = 3`, the middle fraction `eq11MiddleExpr = 3 / 4`, and the true
per-packet AoI `(D_1 + A_{p,2}) / 2` equals `3 / 2`. -/
theorem eq11_index_mismatch_example :
    let α : ℕ → ℝ := fun k ↦ (k : ℝ)
    let β : ℕ → ℝ := fun k ↦ if k ≤ 1 then (k : ℝ) + 1 / 2 else (k : ℝ) + 3 / 2
    (∀ k : ℕ, α k < β k ∧ α k ≤ α (k + 1) ∧ β k < β (k + 1)) ∧
      aoiTrapezoidArea α β 1 / (β 1 - β 0) = 3 ∧
      eq11MiddleExpr α β 1 = 3 / 4 ∧
      perPacketAoI α β 1 = 3 / 2 ∧
      (systemDelay α β 1 + peakAoI α β 2) / 2 = 3 / 2 := by
  dsimp only
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with hk1 hk2 <;> push_cast <;> refine ⟨by linarith, by linarith, by linarith⟩
  · rw [aoiTrapezoidArea_eq, systemDelay_apply, peakAoI_apply]
    norm_num
  · rw [eq11_middle_expr_eq_quarter_add (by norm_num), systemDelay_apply, peakAoI_apply]
    norm_num
  · rw [perPacketAoI_eq_half_add (by norm_num), systemDelay_apply, peakAoI_apply]
    norm_num
  · rw [systemDelay_apply, peakAoI_apply]
    norm_num

/-- Explicit negation of the literal Eq. (11) chain of equalities under all standing arrival
and delivery schedule hypotheses, derived from `eq11_index_mismatch_example`. -/
theorem eq11_literal_identity_false :
    ¬ (∀ (α β : ℕ → ℝ) (i : ℕ), 1 ≤ i →
      (∀ k : ℕ, α k < β k ∧ α k ≤ α (k + 1) ∧ β k < β (k + 1)) →
      aoiTrapezoidArea α β i / (β i - β (i - 1)) = eq11MiddleExpr α β i ∧
        eq11MiddleExpr α β i = (systemDelay α β i + peakAoI α β (i + 1)) / 2) := by
  intro h
  obtain ⟨hsched, _, hmid, _, htrue⟩ := eq11_index_mismatch_example
  have hinst := (h _ _ 1 le_rfl hsched).2
  linarith

/-! ### 3. Closed-Form Peak AoI Functions and FDMA Subchannel Bandwidth (Sections III-A–C) -/

/-- Closed-form average peak AoI function under the multiple-vacation (MV) sleep-scheduling
policy: `A_p^{MV}(λ, τ_b, τ_s) = τ_b + λ τ_b^2 / (2 (1 - λ τ_b)) + λ⁻¹ + τ_s / 2`
(Eq. (21), ). -/
noncomputable def peakAoIMV (lam tau_b tau_s : ℝ) : ℝ :=
  tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹ + tau_s / 2

/-- Unapplied definitional equality for `peakAoIMV`. -/
theorem peakAoIMV_def :
    peakAoIMV = fun lam tau_b tau_s ↦
      tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹ + tau_s / 2 := by
  unfold peakAoIMV
  rfl

/-- Pointwise evaluation of `peakAoIMV`. -/
@[simp, grind =]
theorem peakAoIMV_apply (lam tau_b tau_s : ℝ) :
    peakAoIMV lam tau_b tau_s =
      tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹ + tau_s / 2 := by
  unfold peakAoIMV
  rfl

/-- Closed-form average peak AoI function under the start-up threshold (ST) sleep-scheduling
policy: `A_p^{ST}(λ, τ_b, M) = τ_b + λ τ_b^2 / (2 (1 - λ τ_b)) + λ⁻¹ + (M - 1) / (2 λ)`
(Eq. (25), ). -/
noncomputable def peakAoIST (lam tau_b M : ℝ) : ℝ :=
  tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹ + (M - 1) / (2 * lam)

/-- Unapplied definitional equality for `peakAoIST`. -/
theorem peakAoIST_def :
    peakAoIST = fun lam tau_b M ↦
      tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹ + (M - 1) / (2 * lam) := by
  unfold peakAoIST
  rfl

/-- Pointwise evaluation of `peakAoIST`. -/
@[simp, grind =]
theorem peakAoIST_apply (lam tau_b M : ℝ) :
    peakAoIST lam tau_b M =
      tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹ + (M - 1) / (2 * lam) := by
  unfold peakAoIST
  rfl

/-- Both `peakAoIMV lam tau_b 0` and `peakAoIST lam tau_b 1` reduce to the classical `M/D/1` peak
AoI `tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹`. -/
theorem peakAoIMV_zero_eq_peakAoIST_one (lam tau_b : ℝ) :
    peakAoIMV lam tau_b 0 = peakAoIST lam tau_b 1 := by
  rw [peakAoIMV_apply, peakAoIST_apply]
  ring

/-- Positivity of `peakAoIMV` under stability `0 < lam`, `0 ≤ tau_b`, `lam * tau_b < 1`, and
`0 ≤ tau_s`. -/
theorem peakAoIMV_pos {lam tau_b tau_s : ℝ} (hlam : 0 < lam) (hτb : 0 ≤ tau_b)
    (hrho : lam * tau_b < 1) (hτs : 0 ≤ tau_s) :
    0 < peakAoIMV lam tau_b tau_s := by
  rw [peakAoIMV_apply]
  have h1 : 0 ≤ lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) := by
    have : 0 < 1 - lam * tau_b := sub_pos.mpr hrho
    positivity
  have h2 : 0 < lam⁻¹ := inv_pos.mpr hlam
  linarith

/-- Positivity of `peakAoIST` under stability `0 < lam`, `0 ≤ tau_b`, `lam * tau_b < 1`, and
`1 ≤ M`. -/
theorem peakAoIST_pos {lam tau_b M : ℝ} (hlam : 0 < lam) (hτb : 0 ≤ tau_b)
    (hrho : lam * tau_b < 1) (hM : 1 ≤ M) :
    0 < peakAoIST lam tau_b M := by
  rw [peakAoIST_apply]
  have h1 : 0 ≤ lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) := by
    have : 0 < 1 - lam * tau_b := sub_pos.mpr hrho
    positivity
  have h2 : 0 < lam⁻¹ := inv_pos.mpr hlam
  have h3 : 0 ≤ (M - 1) / (2 * lam) := div_nonneg (sub_nonneg.mpr hM) (by positivity)
  linarith

/-- FDMA subchannel bandwidth `B_{Sub} = N⁻¹ * (B - (N - 1) * Δ_B)` with guard band `Δ_B`
(Section III-B, L528). -/
noncomputable def fdmaSubBandwidth (B deltaB : ℝ) (N : ℕ) : ℝ :=
  (B - ((N : ℝ) - 1) * deltaB) / (N : ℝ)

/-- Unapplied definitional equality for `fdmaSubBandwidth`. -/
theorem fdmaSubBandwidth_def :
    fdmaSubBandwidth = fun (B deltaB : ℝ) (N : ℕ) ↦ (B - ((N : ℝ) - 1) * deltaB) / (N : ℝ) := by
  unfold fdmaSubBandwidth
  rfl

/-- Pointwise evaluation of `fdmaSubBandwidth`. -/
@[simp, grind =]
theorem fdmaSubBandwidth_apply (B deltaB : ℝ) (N : ℕ) :
    fdmaSubBandwidth B deltaB N = (B - ((N : ℝ) - 1) * deltaB) / (N : ℝ) := by
  unfold fdmaSubBandwidth
  rfl

/-- When the guard band vanishes (`Δ_B = 0`), `fdmaSubBandwidth B 0 N = B / N`. -/
theorem fdmaSubBandwidth_zero_guard (B : ℝ) (N : ℕ) :
    fdmaSubBandwidth B 0 N = B / (N : ℝ) := by
  rw [fdmaSubBandwidth_apply, mul_zero, sub_zero]

end

end Papers.arxiv_2112_12326
