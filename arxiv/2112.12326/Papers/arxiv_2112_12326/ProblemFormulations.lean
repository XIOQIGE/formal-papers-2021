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

public import Papers.arxiv_2112_12326.AoIFoundations
public import Papers.arxiv_2112_12326.ConvexDC
public import Papers.arxiv_2112_12326.SystemModel
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Tactic

/-!
# Optimization Formulations and Fixed-Rate Convexity Across Access Protocols

Formalizes the Section IV energy-efficiency formulations and optimization feasible sets of Fang et
al. (`arXiv:2112.12326v1`, `AoI_EH_mMTC.tex:570-777`):

- **Channel gains, transmit powers, and energy efficiency (Section IV-A–C, Eq. (31)–(32),
  Eq. (38) `eq:fdma-1-ee2`, Eq. (41) `OP:EN-1-ee`)**: `fdmaChannelGain`, `tdmaTransmitPower`,
  `fdmaTransmitPower`, `nomaSumTransmitPower` (reconciled with Section II `tdmaMinPower`,
  `fdmaMinPower`, `nomaMinSumPower`), energy efficiencies `tdmaEE`, `tdmaSTEE`, `fdmaMVEE`,
  `fdmaSTEE`, `nomaEE`, and exact `slotPowerCost` threshold equivalences.
- **Feasible sets and fixed-`λ` convexity (Problems `P_1^{TM}` Eq. (33), `P_1^{ST}` Eq. (36),
  `P^{FM}` Eq. (39), `P^{FS}` Eq. (40), `P^{NM}` Eq. (42), `P^{NS}` Eq. (43))**: `IsFeasibleTM`,
  `IsFeasibleST`, `IsFeasibleFM`, `IsFeasibleFS`, `IsFeasibleNM`, `IsFeasibleNS`, together with
  proofs that every fixed-`λ` slice is convex in `(τ_b, τ_s / M, Φ_r)` (Lemma 3, ).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2112_12326

open Set

public section

/-! ### 1. Channel Gains, Transmit Powers, and Energy Efficiency (Section IV-A–C) -/

/-- Normalized FDMA subchannel SNR gain `γ_n = |h_{t,n}|^2 / (B_{Sub} * N_0)` bridging Section II
Eq. (5) with Section IV-B (Eq. (38), `eq:fdma-1-ee2`). -/
noncomputable def fdmaChannelGain (h_sq B_sub N_0 : ℝ) : ℝ :=
  h_sq / (B_sub * N_0)

/-- Unapplied definitional equality for `fdmaChannelGain`. -/
theorem fdmaChannelGain_def :
    fdmaChannelGain = fun h_sq B_sub N_0 ↦ h_sq / (B_sub * N_0) := by
  unfold fdmaChannelGain; rfl

/-- Pointwise evaluation of `fdmaChannelGain`. -/
@[simp, grind =]
theorem fdmaChannelGain_apply (h_sq B_sub N_0 : ℝ) :
    fdmaChannelGain h_sq B_sub N_0 = h_sq / (B_sub * N_0) := by
  unfold fdmaChannelGain; rfl

/-- With zero guard band (`B_{Sub} = B / N`), `fdmaChannelGain` equals `h_sq / ((B / N) * N_0)`. -/
theorem fdmaChannelGain_zero_guard (h_sq B N_0 : ℝ) (N : ℕ) :
    fdmaChannelGain h_sq (fdmaSubBandwidth B 0 N) N_0 = h_sq / ((B / (N : ℝ)) * N_0) := by
  rw [fdmaChannelGain_apply, fdmaSubBandwidth_zero_guard]

/-- TDMA per-MTCD transmit power `Φ_{t,n}^{TM} = [2^((gap + 1) N L / ((τ_b - τ_p) B)) - 1] γ⁻¹`
(`L575`). -/
noncomputable def tdmaTransmitPower (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) : ℝ :=
  (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1) * gamma⁻¹

/-- Unapplied definitional equality for `tdmaTransmitPower`. -/
theorem tdmaTransmitPower_def :
    tdmaTransmitPower = fun (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) ↦
      (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1) * gamma⁻¹ := by
  unfold tdmaTransmitPower; rfl

/-- Pointwise evaluation of `tdmaTransmitPower`. -/
@[simp, grind =]
theorem tdmaTransmitPower_apply (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) :
    tdmaTransmitPower N L gap tau_b tau_p B gamma =
      (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1) * gamma⁻¹ := by
  unfold tdmaTransmitPower; rfl

/-- When `γ = nomaChannelGain h_sq B N_0` and `0 < N`, `tdmaTransmitPower` agrees with Section II
`tdmaMinPower` over per-device slot `(τ_b - τ_p) / N`. -/
theorem tdmaTransmitPower_eq_tdmaMinPower {N : ℕ} (hN : 0 < N)
    (L gap tau_b tau_p B h_sq N_0 : ℝ) :
    tdmaTransmitPower N L gap tau_b tau_p B (nomaChannelGain h_sq B N_0) =
      tdmaMinPower B L gap ((tau_b - tau_p) / (N : ℝ)) h_sq N_0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [tdmaTransmitPower_apply, tdmaMinPower_apply, nomaChannelGain_apply, inv_div]
  have hexp :
      (gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B) =
        (gap + 1) * L / (B * ((tau_b - tau_p) / (N : ℝ))) := by
    by_cases hτ : tau_b - tau_p = 0
    · simp [hτ]
    · by_cases hB : B = 0
      · simp [hB]
      · field_simp [hN0, hτ, hB]
  rw [hexp]

/-- FDMA per-MTCD transmit power `Φ_{t,n}^{FM} = [2^((gap + 1) L / ((τ_b - τ_p) B_{Sub})) - 1] γ⁻¹`
(`L711`). -/
noncomputable def fdmaTransmitPower (L gap tau_b tau_p B_sub gamma : ℝ) : ℝ :=
  (2 ^ ((gap + 1) * L / ((tau_b - tau_p) * B_sub)) - 1) * gamma⁻¹

/-- Unapplied definitional equality for `fdmaTransmitPower`. -/
theorem fdmaTransmitPower_def :
    fdmaTransmitPower = fun L gap tau_b tau_p B_sub gamma ↦
      (2 ^ ((gap + 1) * L / ((tau_b - tau_p) * B_sub)) - 1) * gamma⁻¹ := by
  unfold fdmaTransmitPower; rfl

/-- Pointwise evaluation of `fdmaTransmitPower`. -/
@[simp, grind =]
theorem fdmaTransmitPower_apply (L gap tau_b tau_p B_sub gamma : ℝ) :
    fdmaTransmitPower L gap tau_b tau_p B_sub gamma =
      (2 ^ ((gap + 1) * L / ((tau_b - tau_p) * B_sub)) - 1) * gamma⁻¹ := by
  unfold fdmaTransmitPower; rfl

/-- With zero guard band (`B_{Sub} = fdmaSubBandwidth B 0 N`) and `γ = fdmaChannelGain`,
`fdmaTransmitPower` agrees with Section II `fdmaMinPower`. -/
theorem fdmaTransmitPower_eq_fdmaMinPower {N : ℕ} (hN : 0 < N)
    (L gap tau_b tau_p B h_sq N_0 : ℝ) :
    let B_sub := fdmaSubBandwidth B 0 N
    fdmaTransmitPower L gap tau_b tau_p B_sub (fdmaChannelGain h_sq B_sub N_0) =
      fdmaMinPower N B L gap (tau_b - tau_p) h_sq N_0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp only
  rw [fdmaTransmitPower_apply, fdmaMinPower_apply, fdmaChannelGain_apply,
    fdmaSubBandwidth_zero_guard, inv_div]
  have hexp :
      (gap + 1) * L / ((tau_b - tau_p) * (B / (N : ℝ))) =
        (gap + 1) * (N : ℝ) * L / (B * (tau_b - tau_p)) := by
    by_cases hτ : tau_b - tau_p = 0
    · simp [hτ]
    · by_cases hB : B = 0
      · simp [hB]
      · field_simp [hN0, hτ, hB]
  have hfac : B / (N : ℝ) * N_0 / h_sq = B * N_0 / ((N : ℝ) * h_sq) := by
    field_simp [hN0]
  rw [hexp, hfac]

/-- PD-NOMA total transmit power `P_Σ = [2^((gap + 1) N L / ((τ_b - τ_p) B)) - 1] / γ`
(`L762`). -/
noncomputable def nomaSumTransmitPower (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) : ℝ :=
  (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1) / gamma

/-- Unapplied definitional equality for `nomaSumTransmitPower`. -/
theorem nomaSumTransmitPower_def :
    nomaSumTransmitPower = fun (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) ↦
      (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1) / gamma := by
  unfold nomaSumTransmitPower; rfl

/-- Pointwise evaluation of `nomaSumTransmitPower`. -/
@[simp, grind =]
theorem nomaSumTransmitPower_apply (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) :
    nomaSumTransmitPower N L gap tau_b tau_p B gamma =
      (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1) / gamma := by
  unfold nomaSumTransmitPower; rfl

/-- `nomaSumTransmitPower` equals Section II `nomaMinSumPower` over slot `τ_b - τ_p`. -/
theorem nomaSumTransmitPower_eq_nomaMinSumPower (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) :
    nomaSumTransmitPower N L gap tau_b tau_p B gamma =
      nomaMinSumPower N B L gap (tau_b - tau_p) gamma := by
  rw [nomaSumTransmitPower_apply, nomaMinSumPower_apply, mul_comm (tau_b - tau_p) B]

/-- TDMA-MV energy efficiency `Υ_n^{TM} = N L / ((τ_b - τ_p) Φ_{t,n}^{TM})` (Eq. (31),
`eq:tdma-1-ee`). -/
noncomputable def tdmaEE (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) : ℝ :=
  (N : ℝ) * L / ((tau_b - tau_p) * tdmaTransmitPower N L gap tau_b tau_p B gamma)

/-- Unapplied definitional equality for `tdmaEE`. -/
theorem tdmaEE_def :
    tdmaEE = fun (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) ↦
      (N : ℝ) * L / ((tau_b - tau_p) * tdmaTransmitPower N L gap tau_b tau_p B gamma) := by
  unfold tdmaEE; rfl

/-- Pointwise evaluation of `tdmaEE`. -/
@[simp, grind =]
theorem tdmaEE_apply (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) :
    tdmaEE N L gap tau_b tau_p B gamma =
      (N : ℝ) * L / ((tau_b - tau_p) * tdmaTransmitPower N L gap tau_b tau_p B gamma) := by
  unfold tdmaEE; rfl

/-- Closed-form expression of `tdmaEE` matching Eq. (31) (`eq:tdma-1-ee`) for `γ ≠ 0`. -/
theorem tdmaEE_eq (N : ℕ) (L gap tau_b tau_p B : ℝ) {gamma : ℝ} (hγ : gamma ≠ 0) :
    tdmaEE N L gap tau_b tau_p B gamma =
      gamma * (N : ℝ) * L /
        slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) := by
  rw [tdmaEE_apply, tdmaTransmitPower_apply, slotPowerCost_apply]
  have hexp :
      (gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B) =
        ((gap + 1) * (N : ℝ) * L / B) / (tau_b - tau_p) := by
    by_cases hτ : tau_b - tau_p = 0
    · simp [hτ]
    · by_cases hB : B = 0
      · simp [hB]
      · field_simp [hτ, hB]
  rw [hexp]
  field_simp [hγ]

/-- TDMA-ST energy efficiency `Υ_n^{ST} = L / ((τ_b - τ_p) Φ_{t,n}^{ST})` (`L680`). -/
noncomputable def tdmaSTEE (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) : ℝ :=
  L / ((tau_b - tau_p) * tdmaTransmitPower N L gap tau_b tau_p B gamma)

/-- Unapplied definitional equality for `tdmaSTEE`. -/
theorem tdmaSTEE_def :
    tdmaSTEE = fun (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) ↦
      L / ((tau_b - tau_p) * tdmaTransmitPower N L gap tau_b tau_p B gamma) := by
  unfold tdmaSTEE; rfl

/-- Pointwise evaluation of `tdmaSTEE`. -/
@[simp, grind =]
theorem tdmaSTEE_apply (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) :
    tdmaSTEE N L gap tau_b tau_p B gamma =
      L / ((tau_b - tau_p) * tdmaTransmitPower N L gap tau_b tau_p B gamma) := by
  unfold tdmaSTEE; rfl

/-- FDMA-MV energy efficiency `Υ_n^{FM} = L / ((τ_b - τ_p) Φ_{t,n}^{FM})` (`L711`). -/
noncomputable def fdmaMVEE (L gap tau_b tau_p B_sub gamma : ℝ) : ℝ :=
  L / ((tau_b - tau_p) * fdmaTransmitPower L gap tau_b tau_p B_sub gamma)

/-- Unapplied definitional equality for `fdmaMVEE`. -/
theorem fdmaMVEE_def :
    fdmaMVEE = fun L gap tau_b tau_p B_sub gamma ↦
      L / ((tau_b - tau_p) * fdmaTransmitPower L gap tau_b tau_p B_sub gamma) := by
  unfold fdmaMVEE; rfl

/-- Pointwise evaluation of `fdmaMVEE`. -/
@[simp, grind =]
theorem fdmaMVEE_apply (L gap tau_b tau_p B_sub gamma : ℝ) :
    fdmaMVEE L gap tau_b tau_p B_sub gamma =
      L / ((tau_b - tau_p) * fdmaTransmitPower L gap tau_b tau_p B_sub gamma) := by
  unfold fdmaMVEE; rfl

/-- FDMA-ST energy efficiency `Υ_n^{FS} = N L / ((τ_b - τ_p) Φ_{t,n}^{FS})` (`L729`). -/
noncomputable def fdmaSTEE (N : ℕ) (L gap tau_b tau_p B_sub gamma : ℝ) : ℝ :=
  (N : ℝ) * L / ((tau_b - tau_p) * fdmaTransmitPower L gap tau_b tau_p B_sub gamma)

/-- Unapplied definitional equality for `fdmaSTEE`. -/
theorem fdmaSTEE_def :
    fdmaSTEE = fun (N : ℕ) (L gap tau_b tau_p B_sub gamma : ℝ) ↦
      (N : ℝ) * L / ((tau_b - tau_p) * fdmaTransmitPower L gap tau_b tau_p B_sub gamma) := by
  unfold fdmaSTEE; rfl

/-- Pointwise evaluation of `fdmaSTEE`. -/
@[simp, grind =]
theorem fdmaSTEE_apply (N : ℕ) (L gap tau_b tau_p B_sub gamma : ℝ) :
    fdmaSTEE N L gap tau_b tau_p B_sub gamma =
      (N : ℝ) * L / ((tau_b - tau_p) * fdmaTransmitPower L gap tau_b tau_p B_sub gamma) := by
  unfold fdmaSTEE; rfl

/-- `fdmaSTEE` differs from `fdmaMVEE` by the explicit factor `N` between `L711` and `L729`. -/
theorem fdmaSTEE_eq_mul_fdmaMVEE (N : ℕ) (L gap tau_b tau_p B_sub gamma : ℝ) :
    fdmaSTEE N L gap tau_b tau_p B_sub gamma =
      (N : ℝ) * fdmaMVEE L gap tau_b tau_p B_sub gamma := by
  rw [fdmaSTEE_apply, fdmaMVEE_apply, mul_div_assoc']

/-- PD-NOMA energy efficiency `Υ^{NM} = γ L N / ((τ_b - τ_p) [2^((gap+1) N L / ((τ_b-τ_p) B)) - 1])`
(Eq. (41), `OP:EN-1-ee`, `L747`). -/
noncomputable def nomaEE (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) : ℝ :=
  gamma * L * (N : ℝ) /
    ((tau_b - tau_p) * (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1))

/-- Unapplied definitional equality for `nomaEE`. -/
theorem nomaEE_def :
    nomaEE = fun (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) ↦
      gamma * L * (N : ℝ) /
        ((tau_b - tau_p) * (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1)) := by
  unfold nomaEE; rfl

/-- Pointwise evaluation of `nomaEE`. -/
@[simp, grind =]
theorem nomaEE_apply (N : ℕ) (L gap tau_b tau_p B gamma : ℝ) :
    nomaEE N L gap tau_b tau_p B gamma =
      gamma * L * (N : ℝ) /
        ((tau_b - tau_p) * (2 ^ ((gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B)) - 1)) := by
  unfold nomaEE; rfl

/-- Ratio expression `nomaEE = N L / ((τ_b - τ_p) P_Σ)` matching `nomaSumTransmitPower` when
`γ ≠ 0`. -/
theorem nomaEE_eq_div_sumPower (N : ℕ) (L gap tau_b tau_p B : ℝ) {gamma : ℝ} (hγ : gamma ≠ 0) :
    nomaEE N L gap tau_b tau_p B gamma =
      (N : ℝ) * L / ((tau_b - tau_p) * nomaSumTransmitPower N L gap tau_b tau_p B gamma) := by
  rw [nomaEE_apply, nomaSumTransmitPower_apply]
  field_simp [hγ]

private lemma slotPowerCost_pos_of_pos {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 < slotPowerCost c x := by
  rw [slotPowerCost_apply]
  have hexp : 0 < c / x := div_pos hc hx
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (c / x) := Real.one_lt_rpow (by norm_num) hexp
  exact mul_pos hx (sub_pos.mpr h2)

private lemma ee_ge_iff_slotPowerCost (num c x upsilonMin : ℝ) (hc : 0 < c) (hx : 0 < x) :
    num / slotPowerCost c x ≥ upsilonMin ↔ upsilonMin * slotPowerCost c x ≤ num := by
  have hcost := slotPowerCost_pos_of_pos hc hx
  rw [ge_iff_le, le_div_iff₀ hcost]

/-- Exact equivalence between `tdmaEE ≥ Υ_min` and Eq. (32) (`eq:tdma-1-ee2`) via
`slotPowerCost`. -/
theorem tdmaEE_ge_iff {N : ℕ} (hN : 0 < N) {L gap tau_b tau_p B gamma upsilonMin : ℝ}
    (hL : 0 < L) (hgap : 0 ≤ gap) (hB : 0 < B) (hτ : tau_p < tau_b) (hγ : 0 < gamma) :
    tdmaEE N L gap tau_b tau_p B gamma ≥ upsilonMin ↔
      upsilonMin * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) ≤
        (N : ℝ) * L * gamma := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < (gap + 1) * (N : ℝ) * L / B := by positivity
  rw [tdmaEE_eq N L gap tau_b tau_p B hγ.ne',
    show gamma * (N : ℝ) * L = (N : ℝ) * L * gamma by ring]
  exact ee_ge_iff_slotPowerCost ((N : ℝ) * L * gamma) ((gap + 1) * (N : ℝ) * L / B)
    (tau_b - tau_p) upsilonMin hc (sub_pos.mpr hτ)

/-- Exact equivalence between `tdmaSTEE ≥ Υ_min` and its `slotPowerCost` inequality. -/
theorem tdmaSTEE_ge_iff {N : ℕ} (hN : 0 < N) {L gap tau_b tau_p B gamma upsilonMin : ℝ}
    (hL : 0 < L) (hgap : 0 ≤ gap) (hB : 0 < B) (hτ : tau_p < tau_b) (hγ : 0 < gamma) :
    tdmaSTEE N L gap tau_b tau_p B gamma ≥ upsilonMin ↔
      upsilonMin * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) ≤ L * gamma := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < (gap + 1) * (N : ℝ) * L / B := by positivity
  have hrew : tdmaSTEE N L gap tau_b tau_p B gamma =
      gamma * L / slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) := by
    rw [tdmaSTEE_apply, tdmaTransmitPower_apply, slotPowerCost_apply]
    have hexp : (gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B) =
        ((gap + 1) * (N : ℝ) * L / B) / (tau_b - tau_p) := by
      field_simp [(sub_pos.mpr hτ).ne', hB.ne']
    rw [hexp]; field_simp [hγ.ne']
  rw [hrew, show gamma * L = L * gamma by ring]
  exact ee_ge_iff_slotPowerCost (L * gamma) ((gap + 1) * (N : ℝ) * L / B)
    (tau_b - tau_p) upsilonMin hc (sub_pos.mpr hτ)

/-- Exact equivalence between `fdmaMVEE ≥ Υ_min` and Eq. (38) (`eq:fdma-1-ee2`, `L715`). -/
theorem fdmaMVEE_ge_iff {L gap tau_b tau_p B_sub gamma upsilonMin : ℝ}
    (hL : 0 < L) (hgap : 0 ≤ gap) (hB : 0 < B_sub) (hτ : tau_p < tau_b) (hγ : 0 < gamma) :
    fdmaMVEE L gap tau_b tau_p B_sub gamma ≥ upsilonMin ↔
      upsilonMin * slotPowerCost ((gap + 1) * L / B_sub) (tau_b - tau_p) ≤ gamma * L := by
  have hc : 0 < (gap + 1) * L / B_sub := by positivity
  have hrew : fdmaMVEE L gap tau_b tau_p B_sub gamma =
      gamma * L / slotPowerCost ((gap + 1) * L / B_sub) (tau_b - tau_p) := by
    rw [fdmaMVEE_apply, fdmaTransmitPower_apply, slotPowerCost_apply]
    have hexp : (gap + 1) * L / ((tau_b - tau_p) * B_sub) =
        ((gap + 1) * L / B_sub) / (tau_b - tau_p) := by
      field_simp [(sub_pos.mpr hτ).ne', hB.ne']
    rw [hexp]; field_simp [hγ.ne']
  rw [hrew]
  exact ee_ge_iff_slotPowerCost (gamma * L) ((gap + 1) * L / B_sub)
    (tau_b - tau_p) upsilonMin hc (sub_pos.mpr hτ)

/-- Exact equivalence between `fdmaSTEE ≥ Υ_min` and its `slotPowerCost` inequality (`L729`). -/
theorem fdmaSTEE_ge_iff {N : ℕ} (hN : 0 < N) {L gap tau_b tau_p B_sub gamma upsilonMin : ℝ}
    (hL : 0 < L) (hgap : 0 ≤ gap) (hB : 0 < B_sub) (hτ : tau_p < tau_b) (hγ : 0 < gamma) :
    fdmaSTEE N L gap tau_b tau_p B_sub gamma ≥ upsilonMin ↔
      upsilonMin * slotPowerCost ((gap + 1) * L / B_sub) (tau_b - tau_p) ≤
        gamma * ((N : ℝ) * L) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < (gap + 1) * L / B_sub := by positivity
  have hrew : fdmaSTEE N L gap tau_b tau_p B_sub gamma =
      gamma * ((N : ℝ) * L) / slotPowerCost ((gap + 1) * L / B_sub) (tau_b - tau_p) := by
    rw [fdmaSTEE_apply, fdmaTransmitPower_apply, slotPowerCost_apply]
    have hexp : (gap + 1) * L / ((tau_b - tau_p) * B_sub) =
        ((gap + 1) * L / B_sub) / (tau_b - tau_p) := by
      field_simp [(sub_pos.mpr hτ).ne', hB.ne']
    rw [hexp]; field_simp [hγ.ne']
  rw [hrew]
  exact ee_ge_iff_slotPowerCost (gamma * ((N : ℝ) * L)) ((gap + 1) * L / B_sub)
    (tau_b - tau_p) upsilonMin hc (sub_pos.mpr hτ)

/-- Exact equivalence between `nomaEE ≥ Υ_min` and its `slotPowerCost` inequality (Eq. (41),
`OP:EN-1-ee`). -/
theorem nomaEE_ge_iff {N : ℕ} (hN : 0 < N) {L gap tau_b tau_p B gamma upsilonMin : ℝ}
    (hL : 0 < L) (hgap : 0 ≤ gap) (hB : 0 < B) (hτ : tau_p < tau_b) :
    nomaEE N L gap tau_b tau_p B gamma ≥ upsilonMin ↔
      upsilonMin * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) ≤
        gamma * L * (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < (gap + 1) * (N : ℝ) * L / B := by positivity
  have hrew : nomaEE N L gap tau_b tau_p B gamma =
      gamma * L * (N : ℝ) / slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) := by
    rw [nomaEE_apply, slotPowerCost_apply]
    have hexp : (gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B) =
        ((gap + 1) * (N : ℝ) * L / B) / (tau_b - tau_p) := by
      field_simp [(sub_pos.mpr hτ).ne', hB.ne']
    rw [hexp]
  rw [hrew]
  exact ee_ge_iff_slotPowerCost (gamma * L * (N : ℝ)) ((gap + 1) * (N : ℝ) * L / B)
    (tau_b - tau_p) upsilonMin hc (sub_pos.mpr hτ)

/-! ### 2. Six Access-Protocol Feasible Sets and Fixed-`λ` Convexity -/

/-- Feasible set predicate for TDMA-MV problem `P_1^{TM}` (Eq. (33), `OP:ET-1-1`, `L604–612`) on
decision vector `x = (λ, τ_b, τ_s, Φ_r)`. -/
def IsFeasibleTM (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
    gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
      tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧
    tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧
    lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
    upsilonMin ≤ tdmaEE N L gap x.2.1 tau_p B gamma

/-- Propositional unfolding of `IsFeasibleTM`. -/
@[simp, grind =]
theorem isFeasibleTM_iff (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma x ↔
      ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
          tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧
        tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧
        lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
        upsilonMin ≤ tdmaEE N L gap x.2.1 tau_p B gamma := by
  unfold IsFeasibleTM; exact Iff.rfl

/-- Feasible set predicate for TDMA-ST problem `P_1^{ST}` (Eq. (36), `OP:ST-1`, `L681–692`) on
decision vector `x = (λ, τ_b, M, Φ_r)`. -/
def IsFeasibleST (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
    gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
      tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧
    tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧
    lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
    upsilonMin ≤ tdmaSTEE N L gap x.2.1 tau_p B gamma

/-- Propositional unfolding of `IsFeasibleST`. -/
@[simp, grind =]
theorem isFeasibleST_iff (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma x ↔
      ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
          tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧
        tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧
        lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
        upsilonMin ≤ tdmaSTEE N L gap x.2.1 tau_p B gamma := by
  unfold IsFeasibleST; exact Iff.rfl

/-- Feasible set predicate for FDMA-MV problem `P^{FM}` (Eq. (39), `OP:EF-1`, `L718–727`) on
decision vector `x = (λ, τ_b, τ_s, Φ_r)`. -/
def IsFeasibleFM (B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
    gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  (x.2.1 - tau_p) * fdmaTransmitPower L gap x.2.1 tau_p B_sub gamma ≤ tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧
    tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧
    lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
    upsilonMin ≤ fdmaMVEE L gap x.2.1 tau_p B_sub gamma

/-- Propositional unfolding of `IsFeasibleFM`. -/
@[simp, grind =]
theorem isFeasibleFM_iff (B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
    gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    IsFeasibleFM B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma x ↔
      (x.2.1 - tau_p) * fdmaTransmitPower L gap x.2.1 tau_p B_sub gamma ≤ tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧
        tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧
        lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
        upsilonMin ≤ fdmaMVEE L gap x.2.1 tau_p B_sub gamma := by
  unfold IsFeasibleFM; exact Iff.rfl

/-- Feasible set predicate for FDMA-ST problem `P^{FS}` (Eq. (40), `OP:FST-1`, `L730–739`) on
decision vector `x = (λ, τ_b, M, Φ_r)`. -/
def IsFeasibleFS (N : ℕ) (B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  (x.2.1 - tau_p) * fdmaTransmitPower L gap x.2.1 tau_p B_sub gamma ≤ tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧
    tau_p ≤ x.2.1 ∧ tau_bmin ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧
    lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
    upsilonMin ≤ fdmaSTEE N L gap x.2.1 tau_p B_sub gamma

/-- Propositional unfolding of `IsFeasibleFS`. -/
@[simp, grind =]
theorem isFeasibleFS_iff (N : ℕ) (B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max
    E_bmax upsilonMin gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    IsFeasibleFS N B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max E_bmax
        upsilonMin gamma x ↔
      (x.2.1 - tau_p) * fdmaTransmitPower L gap x.2.1 tau_p B_sub gamma ≤ tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧
        tau_p ≤ x.2.1 ∧ tau_bmin ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧
        lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
        upsilonMin ≤ fdmaSTEE N L gap x.2.1 tau_p B_sub gamma := by
  unfold IsFeasibleFS; exact Iff.rfl

/-- Feasible set predicate for PD-NOMA MV problem `P^{NM}` (Eq. (42), `OP:EN-1`, `L751–760`) on
decision vector `x = (λ, τ_b, τ_s, Φ_Σ)`. -/
def IsFeasibleNM (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
    gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  (x.2.1 - tau_p) * nomaSumTransmitPower N L gap x.2.1 tau_p B gamma ≤ tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧
    tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧
    lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
    upsilonMin ≤ nomaEE N L gap x.2.1 tau_p B gamma

/-- Propositional unfolding of `IsFeasibleNM`. -/
@[simp, grind =]
theorem isFeasibleNM_iff (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    IsFeasibleNM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma x ↔
      (x.2.1 - tau_p) * nomaSumTransmitPower N L gap x.2.1 tau_p B gamma ≤ tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧
        tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧
        lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
        upsilonMin ≤ nomaEE N L gap x.2.1 tau_p B gamma := by
  unfold IsFeasibleNM; exact Iff.rfl

/-- Feasible set predicate for PD-NOMA ST problem `P^{NS}` (Eq. (43), `OP:NST-1`, `L765–775`) on
decision vector `x = (λ, τ_b, M, Φ_Σ)`. -/
def IsFeasibleNS (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
    gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  (x.2.1 - tau_p) * nomaSumTransmitPower N L gap x.2.1 tau_p B gamma ≤ tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧
    tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧
    lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
    upsilonMin ≤ nomaEE N L gap x.2.1 tau_p B gamma

/-- Propositional unfolding of `IsFeasibleNS`. -/
@[simp, grind =]
theorem isFeasibleNS_iff (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    IsFeasibleNS N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma x ↔
      (x.2.1 - tau_p) * nomaSumTransmitPower N L gap x.2.1 tau_p B gamma ≤ tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧
        tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧
        lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        0 < x.1 * x.2.1 ∧ x.1 * x.2.1 < 1 ∧
        upsilonMin ≤ nomaEE N L gap x.2.1 tau_p B gamma := by
  unfold IsFeasibleNS; exact Iff.rfl

private lemma le_convex_comb {x y a b m : ℝ} (hx : m ≤ x) (hy : m ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : m ≤ a * x + b * y := by
  calc m = a * m + b * m := by rw [← add_mul, hab, one_mul]
    _ ≤ a * x + b * y := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)

private lemma convex_comb_le {x y a b M : ℝ} (hx : x ≤ M) (hy : y ≤ M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a * x + b * y ≤ M := by
  calc a * x + b * y ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = M := by rw [← add_mul, hab, one_mul]

private lemma convex_comb_lt {x y a b M : ℝ} (hx : x < M) (hy : y < M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a * x + b * y < M := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have h1 := mul_lt_mul_of_pos_left hx ha_pos
    have h2 := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_fixedLam_slice
    {c coeff_E upsilonMin rhs_EE tau_p tau_bmin tau_bmax z_min z_max E_bmax lam : ℝ}
    (hc : 0 < c) (hE : 0 ≤ coeff_E) (hυ : 0 ≤ upsilonMin) :
    Convex ℝ {q : ℝ × ℝ × ℝ |
      tau_p < q.1 ∧ tau_bmin ≤ q.1 ∧ q.1 ≤ tau_bmax ∧
      z_min ≤ q.2.1 ∧ q.2.1 ≤ z_max ∧
      0 < lam * q.1 ∧ lam * q.1 < 1 ∧
      coeff_E * slotPowerCost c (q.1 - tau_p) ≤ tau_p * q.2.2 ∧
      tau_p * q.2.2 ≤ E_bmax ∧
      upsilonMin * slotPowerCost c (q.1 - tau_p) ≤ rhs_EE} := by
  intro x hx y hy a b ha hb hab
  have h1 : tau_p < (a • x + b • y).1 := (convex_Ioi tau_p) hx.1 hy.1 ha hb hab
  have h1s : (a • x + b • y).1 = a * x.1 + b * y.1 := by simp [smul_eq_mul]
  have h2s : (a • x + b • y).2.1 = a * x.2.1 + b * y.2.1 := by simp [smul_eq_mul]
  have h3s : (a • x + b • y).2.2 = a * x.2.2 + b * y.2.2 := by simp [smul_eq_mul]
  have hx1 : tau_bmin ≤ (a • x + b • y).1 := by
    rw [h1s]; exact le_convex_comb hx.2.1 hy.2.1 ha hb hab
  have hx2 : (a • x + b • y).1 ≤ tau_bmax := by
    rw [h1s]; exact convex_comb_le hx.2.2.1 hy.2.2.1 ha hb hab
  have hz1 : z_min ≤ (a • x + b • y).2.1 := by
    rw [h2s]; exact le_convex_comb hx.2.2.2.1 hy.2.2.2.1 ha hb hab
  have hz2 : (a • x + b • y).2.1 ≤ z_max := by
    rw [h2s]; exact convex_comb_le hx.2.2.2.2.1 hy.2.2.2.2.1 ha hb hab
  have hrho0 : 0 < lam * (a • x + b • y).1 := by
    rw [h1s, show lam * (a * x.1 + b * y.1) = a * (lam * x.1) + b * (lam * y.1) by ring]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.2.2.2.2.2.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.2.2.2.2.2.1)
        (mul_nonneg hb hy.2.2.2.2.2.1.le)
  have hrho1 : lam * (a • x + b • y).1 < 1 := by
    rw [h1s, show lam * (a * x.1 + b * y.1) = a * (lam * x.1) + b * (lam * y.1) by ring]
    exact convex_comb_lt hx.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 ha hb hab
  have hdiff : (a • x + b • y).1 - tau_p = a • (x.1 - tau_p) + b • (y.1 - tau_p) := by
    rw [h1s]; simp only [smul_eq_mul]
    calc a * x.1 + b * y.1 - tau_p = a * x.1 + b * y.1 - (a + b) * tau_p := by rw [hab, one_mul]
      _ = a * (x.1 - tau_p) + b * (y.1 - tau_p) := by ring
  have hcost := (convexOn_slotPowerCost hc).2 (sub_pos.mpr hx.1) (sub_pos.mpr hy.1) ha hb hab
  rw [← hdiff] at hcost
  simp only [smul_eq_mul] at hcost
  have hE_le : coeff_E * slotPowerCost c ((a • x + b • y).1 - tau_p) ≤
      tau_p * (a • x + b • y).2.2 := by
    have hm := mul_le_mul_of_nonneg_left hcost hE
    rw [h3s, show tau_p * (a * x.2.2 + b * y.2.2) = a * (tau_p * x.2.2) + b * (tau_p * y.2.2) by
      ring]
    calc coeff_E * slotPowerCost c ((a • x + b • y).1 - tau_p)
        ≤ a * (coeff_E * slotPowerCost c (x.1 - tau_p)) +
            b * (coeff_E * slotPowerCost c (y.1 - tau_p)) := by linarith
      _ ≤ a * (tau_p * x.2.2) + b * (tau_p * y.2.2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2.2.2.2.2.1 ha)
            (mul_le_mul_of_nonneg_left hy.2.2.2.2.2.2.2.1 hb)
  have hEb : tau_p * (a • x + b • y).2.2 ≤ E_bmax := by
    rw [h3s, show tau_p * (a * x.2.2 + b * y.2.2) = a * (tau_p * x.2.2) + b * (tau_p * y.2.2) by
      ring]
    exact convex_comb_le hx.2.2.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2.2.1 ha hb hab
  have hEE : upsilonMin * slotPowerCost c ((a • x + b • y).1 - tau_p) ≤ rhs_EE := by
    have hm := mul_le_mul_of_nonneg_left hcost hυ
    calc upsilonMin * slotPowerCost c ((a • x + b • y).1 - tau_p)
        ≤ a * (upsilonMin * slotPowerCost c (x.1 - tau_p)) +
            b * (upsilonMin * slotPowerCost c (y.1 - tau_p)) := by linarith
      _ ≤ rhs_EE := convex_comb_le hx.2.2.2.2.2.2.2.2.2 hy.2.2.2.2.2.2.2.2.2 ha hb hab
  exact ⟨h1, hx1, hx2, hz1, hz2, hrho0, hrho1, hE_le, hEb, hEE⟩

/-- Expresses TDMA slot transmit energy as a scaled `slotPowerCost`. -/
theorem tdmaEnergy_eq_slotPowerCost {N : ℕ} (hN : 0 < N) {L gap tau_b tau_p B gamma : ℝ}
    (hτ : tau_p < tau_b) (hB : 0 < B) (hγ : 0 < gamma) :
    ((tau_b - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap tau_b tau_p B gamma =
      ((N : ℝ) * gamma)⁻¹ * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [tdmaTransmitPower_apply, slotPowerCost_apply]
  have hexp : (gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B) =
      ((gap + 1) * (N : ℝ) * L / B) / (tau_b - tau_p) := by
    field_simp [(sub_pos.mpr hτ).ne', hB.ne']
  rw [hexp]; field_simp [hNpos.ne', hγ.ne']

/-- Expresses FDMA slot transmit energy as a scaled `slotPowerCost`. -/
theorem fdmaEnergy_eq_slotPowerCost {L gap tau_b tau_p B_sub gamma : ℝ}
    (hτ : tau_p < tau_b) (hB : 0 < B_sub) (hγ : 0 < gamma) :
    (tau_b - tau_p) * fdmaTransmitPower L gap tau_b tau_p B_sub gamma =
      gamma⁻¹ * slotPowerCost ((gap + 1) * L / B_sub) (tau_b - tau_p) := by
  rw [fdmaTransmitPower_apply, slotPowerCost_apply]
  have hexp : (gap + 1) * L / ((tau_b - tau_p) * B_sub) =
      ((gap + 1) * L / B_sub) / (tau_b - tau_p) := by
    field_simp [(sub_pos.mpr hτ).ne', hB.ne']
  rw [hexp]; field_simp [hγ.ne']

/-- Expresses PD-NOMA total slot transmit energy as a scaled `slotPowerCost`. -/
theorem nomaEnergy_eq_slotPowerCost {N : ℕ} {L gap tau_b tau_p B gamma : ℝ}
    (hτ : tau_p < tau_b) (hB : 0 < B) (hγ : 0 < gamma) :
    (tau_b - tau_p) * nomaSumTransmitPower N L gap tau_b tau_p B gamma =
      gamma⁻¹ * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) := by
  rw [nomaSumTransmitPower_apply, slotPowerCost_apply]
  have hexp : (gap + 1) * (N : ℝ) * L / ((tau_b - tau_p) * B) =
      ((gap + 1) * (N : ℝ) * L / B) / (tau_b - tau_p) := by
    field_simp [(sub_pos.mpr hτ).ne', hB.ne']
  rw [hexp]; field_simp [hγ.ne']

private lemma lt_of_le_div_zero_aux {tau_p tau_b den num upsilonMin : ℝ}
    (hle : tau_p ≤ tau_b) (hυ : 0 < upsilonMin) (hge : upsilonMin ≤ num / ((tau_b - tau_p) * den)) :
    tau_p < tau_b := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [← heq, sub_self, zero_mul, div_zero] at hge
  linarith

/-- For fixed `λ ∈ [λ_min, λ_max]`, the feasible set of `P_1^{TM}` (Eq. (33), `OP:ET-1-1`) in
`(τ_b, τ_s, Φ_r)` is convex when `0 < N`, `0 < B`, `0 < L`, `0 ≤ gap`, `0 < Υ_min`, and `0 < γ`.
-/
theorem convex_fixedLam_feasibleTM {N : ℕ} (hN : 0 < N)
    {B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma lam : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hgap : 0 ≤ gap) (hυ : 0 < upsilonMin) (hγ : 0 < gamma)
    (hlam : lam ∈ Icc lam_min lam_max) :
    Convex ℝ {q : ℝ × ℝ × ℝ |
      IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < (gap + 1) * (N : ℝ) * L / B := by positivity
  have heq : {q : ℝ × ℝ × ℝ |
      IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} =
      {q : ℝ × ℝ × ℝ |
        tau_p < q.1 ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ tau_smax ∧
        0 < lam * q.1 ∧ lam * q.1 < 1 ∧
        ((N : ℝ) * gamma)⁻¹ *
          slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (q.1 - tau_p) ≤ tau_p * q.2.2 ∧
        tau_p * q.2.2 ≤ E_bmax ∧
        upsilonMin * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (q.1 - tau_p) ≤
          (N : ℝ) * L * gamma} := by
    ext q
    simp only [Set.mem_ofPred_eq, isFeasibleTM_iff]
    constructor
    · rintro ⟨hE, hEb, hτlo, htb, hts0, hts1, _, _, hr0, hr1, hEE⟩
      have hEE' := hEE; rw [tdmaEE_apply] at hEE'
      have hτ : tau_p < q.1 := lt_of_le_div_zero_aux hτlo hυ hEE'
      refine ⟨hτ, hτlo, htb, hts0, hts1, hr0, hr1, ?_, hEb, ?_⟩
      · rwa [← tdmaEnergy_eq_slotPowerCost hN hτ hB hγ]
      · exact (tdmaEE_ge_iff hN hL hgap hB hτ hγ).mp hEE
    · rintro ⟨hτ, _, htb, hts0, hts1, hr0, hr1, hE, hEb, hEE⟩
      refine ⟨?_, hEb, hτ.le, htb, hts0, hts1, hlam.1, hlam.2, hr0, hr1, ?_⟩
      · rwa [tdmaEnergy_eq_slotPowerCost hN hτ hB hγ]
      · exact (tdmaEE_ge_iff hN hL hgap hB hτ hγ).mpr hEE
  rw [heq]
  exact convex_fixedLam_slice hc (by positivity) hυ.le

/-- For fixed `λ ∈ [λ_min, λ_max]`, the feasible set of `P_1^{ST}` (Eq. (36), `OP:ST-1`) in
`(τ_b, M, Φ_r)` is convex. -/
theorem convex_fixedLam_feasibleST {N : ℕ} (hN : 0 < N)
    {B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma lam : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hgap : 0 ≤ gap) (hυ : 0 < upsilonMin) (hγ : 0 < gamma)
    (hlam : lam ∈ Icc lam_min lam_max) :
    Convex ℝ {q : ℝ × ℝ × ℝ |
      IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < (gap + 1) * (N : ℝ) * L / B := by positivity
  have heq : {q : ℝ × ℝ × ℝ |
      IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} =
      {q : ℝ × ℝ × ℝ |
        tau_p < q.1 ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ M_min ≤ q.2.1 ∧ q.2.1 ≤ M_max ∧
        0 < lam * q.1 ∧ lam * q.1 < 1 ∧
        ((N : ℝ) * gamma)⁻¹ *
          slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (q.1 - tau_p) ≤ tau_p * q.2.2 ∧
        tau_p * q.2.2 ≤ E_bmax ∧
        upsilonMin * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (q.1 - tau_p) ≤ L * gamma} := by
    ext q
    simp only [Set.mem_ofPred_eq, isFeasibleST_iff]
    constructor
    · rintro ⟨hE, hEb, hτlo, htb, hM0, hM1, _, _, hr0, hr1, hEE⟩
      have hEE' := hEE; rw [tdmaSTEE_apply] at hEE'
      have hτ : tau_p < q.1 := lt_of_le_div_zero_aux hτlo hυ hEE'
      refine ⟨hτ, hτlo, htb, hM0, hM1, hr0, hr1, ?_, hEb, ?_⟩
      · rwa [← tdmaEnergy_eq_slotPowerCost hN hτ hB hγ]
      · exact (tdmaSTEE_ge_iff hN hL hgap hB hτ hγ).mp hEE
    · rintro ⟨hτ, _, htb, hM0, hM1, hr0, hr1, hE, hEb, hEE⟩
      refine ⟨?_, hEb, hτ.le, htb, hM0, hM1, hlam.1, hlam.2, hr0, hr1, ?_⟩
      · rwa [tdmaEnergy_eq_slotPowerCost hN hτ hB hγ]
      · exact (tdmaSTEE_ge_iff hN hL hgap hB hτ hγ).mpr hEE
  rw [heq]
  exact convex_fixedLam_slice hc (by positivity) hυ.le

/-- For fixed `λ ∈ [λ_min, λ_max]`, the feasible set of `P^{FM}` (Eq. (39), `OP:EF-1`) in
`(τ_b, τ_s, Φ_r)` is convex. -/
theorem convex_fixedLam_feasibleFM
    {B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma lam : ℝ}
    (hB : 0 < B_sub) (hL : 0 < L) (hgap : 0 ≤ gap) (hυ : 0 < upsilonMin) (hγ : 0 < gamma)
    (hlam : lam ∈ Icc lam_min lam_max) :
    Convex ℝ {q : ℝ × ℝ × ℝ |
      IsFeasibleFM B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} := by
  have hc : 0 < (gap + 1) * L / B_sub := by positivity
  have heq : {q : ℝ × ℝ × ℝ |
      IsFeasibleFM B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} =
      {q : ℝ × ℝ × ℝ |
        tau_p < q.1 ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ tau_smax ∧
        0 < lam * q.1 ∧ lam * q.1 < 1 ∧
        gamma⁻¹ * slotPowerCost ((gap + 1) * L / B_sub) (q.1 - tau_p) ≤ tau_p * q.2.2 ∧
        tau_p * q.2.2 ≤ E_bmax ∧
        upsilonMin * slotPowerCost ((gap + 1) * L / B_sub) (q.1 - tau_p) ≤ gamma * L} := by
    ext q
    simp only [Set.mem_ofPred_eq, isFeasibleFM_iff]
    constructor
    · rintro ⟨hE, hEb, hτlo, htb, hts0, hts1, _, _, hr0, hr1, hEE⟩
      have hEE' := hEE; rw [fdmaMVEE_apply] at hEE'
      have hτ : tau_p < q.1 := lt_of_le_div_zero_aux hτlo hυ hEE'
      refine ⟨hτ, hτlo, htb, hts0, hts1, hr0, hr1, ?_, hEb, ?_⟩
      · rwa [← fdmaEnergy_eq_slotPowerCost hτ hB hγ]
      · exact (fdmaMVEE_ge_iff hL hgap hB hτ hγ).mp hEE
    · rintro ⟨hτ, _, htb, hts0, hts1, hr0, hr1, hE, hEb, hEE⟩
      refine ⟨?_, hEb, hτ.le, htb, hts0, hts1, hlam.1, hlam.2, hr0, hr1, ?_⟩
      · rwa [fdmaEnergy_eq_slotPowerCost hτ hB hγ]
      · exact (fdmaMVEE_ge_iff hL hgap hB hτ hγ).mpr hEE
  rw [heq]
  exact convex_fixedLam_slice hc (by positivity) hυ.le

/-- For fixed `λ ∈ [λ_min, λ_max]`, the feasible set of `P^{FS}` (Eq. (40), `OP:FST-1`) in
`(τ_b, M, Φ_r)` is convex. -/
theorem convex_fixedLam_feasibleFS {N : ℕ} (hN : 0 < N)
    {B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
      lam : ℝ}
    (hB : 0 < B_sub) (hL : 0 < L) (hgap : 0 ≤ gap) (hυ : 0 < upsilonMin) (hγ : 0 < gamma)
    (hlam : lam ∈ Icc lam_min lam_max) :
    Convex ℝ {q : ℝ × ℝ × ℝ |
      IsFeasibleFS N B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max E_bmax
        upsilonMin gamma (lam, q)} := by
  have hc : 0 < (gap + 1) * L / B_sub := by positivity
  have heq : {q : ℝ × ℝ × ℝ |
      IsFeasibleFS N B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max E_bmax
        upsilonMin gamma (lam, q)} =
      {q : ℝ × ℝ × ℝ |
        tau_p < q.1 ∧ tau_bmin ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ M_min ≤ q.2.1 ∧ q.2.1 ≤ M_max ∧
        0 < lam * q.1 ∧ lam * q.1 < 1 ∧
        gamma⁻¹ * slotPowerCost ((gap + 1) * L / B_sub) (q.1 - tau_p) ≤ tau_p * q.2.2 ∧
        tau_p * q.2.2 ≤ E_bmax ∧
        upsilonMin * slotPowerCost ((gap + 1) * L / B_sub) (q.1 - tau_p) ≤
          gamma * ((N : ℝ) * L)} := by
    ext q
    simp only [Set.mem_ofPred_eq, isFeasibleFS_iff]
    constructor
    · rintro ⟨hE, hEb, hτlo, htbmin, htb, hM0, hM1, _, _, hr0, hr1, hEE⟩
      have hEE' := hEE; rw [fdmaSTEE_apply] at hEE'
      have hτ : tau_p < q.1 := lt_of_le_div_zero_aux hτlo hυ hEE'
      refine ⟨hτ, htbmin, htb, hM0, hM1, hr0, hr1, ?_, hEb, ?_⟩
      · rwa [← fdmaEnergy_eq_slotPowerCost hτ hB hγ]
      · exact (fdmaSTEE_ge_iff hN hL hgap hB hτ hγ).mp hEE
    · rintro ⟨hτ, htbmin, htb, hM0, hM1, hr0, hr1, hE, hEb, hEE⟩
      refine ⟨?_, hEb, hτ.le, htbmin, htb, hM0, hM1, hlam.1, hlam.2, hr0, hr1, ?_⟩
      · rwa [fdmaEnergy_eq_slotPowerCost hτ hB hγ]
      · exact (fdmaSTEE_ge_iff hN hL hgap hB hτ hγ).mpr hEE
  rw [heq]
  exact convex_fixedLam_slice hc (by positivity) hυ.le

/-- For fixed `λ ∈ [λ_min, λ_max]`, the feasible set of `P^{NM}` (Eq. (42), `OP:EN-1`) in
`(τ_b, τ_s, Φ_Σ)` is convex. -/
theorem convex_fixedLam_feasibleNM {N : ℕ} (hN : 0 < N)
    {B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma lam : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hgap : 0 ≤ gap) (hυ : 0 < upsilonMin) (hγ : 0 < gamma)
    (hlam : lam ∈ Icc lam_min lam_max) :
    Convex ℝ {q : ℝ × ℝ × ℝ |
      IsFeasibleNM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < (gap + 1) * (N : ℝ) * L / B := by positivity
  have heq : {q : ℝ × ℝ × ℝ |
      IsFeasibleNM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} =
      {q : ℝ × ℝ × ℝ |
        tau_p < q.1 ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ tau_smax ∧
        0 < lam * q.1 ∧ lam * q.1 < 1 ∧
        gamma⁻¹ * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (q.1 - tau_p) ≤ tau_p * q.2.2 ∧
        tau_p * q.2.2 ≤ E_bmax ∧
        upsilonMin * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (q.1 - tau_p) ≤
          gamma * L * (N : ℝ)} := by
    ext q
    simp only [Set.mem_ofPred_eq, isFeasibleNM_iff]
    constructor
    · rintro ⟨hE, hEb, hτlo, htb, hts0, hts1, _, _, hr0, hr1, hEE⟩
      have hEE' := hEE; rw [nomaEE_apply] at hEE'
      have hτ : tau_p < q.1 := lt_of_le_div_zero_aux hτlo hυ hEE'
      refine ⟨hτ, hτlo, htb, hts0, hts1, hr0, hr1, ?_, hEb, ?_⟩
      · rwa [← nomaEnergy_eq_slotPowerCost hτ hB hγ]
      · exact (nomaEE_ge_iff hN hL hgap hB hτ).mp hEE
    · rintro ⟨hτ, _, htb, hts0, hts1, hr0, hr1, hE, hEb, hEE⟩
      refine ⟨?_, hEb, hτ.le, htb, hts0, hts1, hlam.1, hlam.2, hr0, hr1, ?_⟩
      · rwa [nomaEnergy_eq_slotPowerCost hτ hB hγ]
      · exact (nomaEE_ge_iff hN hL hgap hB hτ).mpr hEE
  rw [heq]
  exact convex_fixedLam_slice hc (by positivity) hυ.le

/-- For fixed `λ ∈ [λ_min, λ_max]`, the feasible set of `P^{NS}` (Eq. (43), `OP:NST-1`) in
`(τ_b, M, Φ_Σ)` is convex. -/
theorem convex_fixedLam_feasibleNS {N : ℕ} (hN : 0 < N)
    {B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma lam : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hgap : 0 ≤ gap) (hυ : 0 < upsilonMin) (hγ : 0 < gamma)
    (hlam : lam ∈ Icc lam_min lam_max) :
    Convex ℝ {q : ℝ × ℝ × ℝ |
      IsFeasibleNS N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : 0 < (gap + 1) * (N : ℝ) * L / B := by positivity
  have heq : {q : ℝ × ℝ × ℝ |
      IsFeasibleNS N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        (lam, q)} =
      {q : ℝ × ℝ × ℝ |
        tau_p < q.1 ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ M_min ≤ q.2.1 ∧ q.2.1 ≤ M_max ∧
        0 < lam * q.1 ∧ lam * q.1 < 1 ∧
        gamma⁻¹ * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (q.1 - tau_p) ≤ tau_p * q.2.2 ∧
        tau_p * q.2.2 ≤ E_bmax ∧
        upsilonMin * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (q.1 - tau_p) ≤
          gamma * L * (N : ℝ)} := by
    ext q
    simp only [Set.mem_ofPred_eq, isFeasibleNS_iff]
    constructor
    · rintro ⟨hE, hEb, hτlo, htb, hM0, hM1, _, _, hr0, hr1, hEE⟩
      have hEE' := hEE; rw [nomaEE_apply] at hEE'
      have hτ : tau_p < q.1 := lt_of_le_div_zero_aux hτlo hυ hEE'
      refine ⟨hτ, hτlo, htb, hM0, hM1, hr0, hr1, ?_, hEb, ?_⟩
      · rwa [← nomaEnergy_eq_slotPowerCost hτ hB hγ]
      · exact (nomaEE_ge_iff hN hL hgap hB hτ).mp hEE
    · rintro ⟨hτ, _, htb, hM0, hM1, hr0, hr1, hE, hEb, hEE⟩
      refine ⟨?_, hEb, hτ.le, htb, hM0, hM1, hlam.1, hlam.2, hr0, hr1, ?_⟩
      · rwa [nomaEnergy_eq_slotPowerCost hτ hB hγ]
      · exact (nomaEE_ge_iff hN hL hgap hB hτ).mpr hEE
  rw [heq]
  exact convex_fixedLam_slice hc (by positivity) hυ.le

end

end Papers.arxiv_2112_12326
