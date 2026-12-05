module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_02403.StabilityLyapunov
public import Papers.arxiv_2102_02403.Topology

import Mathlib.Tactic

/-!
# Co-Design Problem O1 and Repaired Bandwidth Cost Constraints (Proposition 1)

This module formalizes the co-design problem **O1** (``, eqs. `(8a)`–`(8c)`) and
Section III-D (``, ``, eqs.
`(31)`–`(34)`, Appendix G) of Nandini Negi and Aranya Chakrabortty, *Optimal Co-Designs of
Communication and Control in Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.o1Obj`, `Papers.arxiv_2102_02403.IsO1Feasible`,
  `Papers.arxiv_2102_02403.o1Feasible_c_bounds`,
  `Papers.arxiv_2102_02403.exists_bandwidths_of_isO1Feasible`: optimization program **O1**
  and bridge between delay variables `(\tau_d, \tau_o)` and physical bandwidths `(b_{cp}, b_{cc})`.
- `Papers.arxiv_2102_02403.bwDeltaCNum`, `Papers.arxiv_2102_02403.bwDeltaCDen`,
  `Papers.arxiv_2102_02403.bandwidthCostDelays_sub_nonpos_iff_c`,
  `Papers.arxiv_2102_02403.convexOn_bandwidthCostDelays_c`: repaired Proposition 1, Part 1
  (``), fixing `p_2 = -\tau_o^{*2}` and characterizing
  `\delta S_{BW}(c) ≤ 0` by `p_1 c^2 + q_1 c + r_1 ≤ 0`.
- `Papers.arxiv_2102_02403.bwDeltaTauNum`, `Papers.arxiv_2102_02403.bwDeltaTauDen`,
  `Papers.arxiv_2102_02403.bandwidthCostDelays_sub_nonpos_iff_tauO`,
  `Papers.arxiv_2102_02403.concaveOn_bwDeltaTauNum`,
  `Papers.arxiv_2102_02403.bandwidthCostDelays_tauO_le_iff`,
  `Papers.arxiv_2102_02403.bandwidthCostDelays_mono_counts`: repaired Proposition 1, Part 2
  (``) and monotonicity in `(n_{cp}, n_{cc})`.

## Source correspondence

- Optimization program **O1** (``, eqs. `(8a)`–`(8c)`, `MAIN.tex:298-302`).
- Proposition 1 (``, eqs. `(31)`–`(34)`, Appendix G).

## Formalization Notes

Proposition 1 in the source text misprints `p_2 = -\tau_o^*` instead of `-\tau_o^{*2}` and
subtracts the positive denominators `D_1(c)` and `D_2(\tau_o)` from `N_1(c)` and `N_2(\tau_o)`,
replacing `\delta S_{BW} ≤ 0` with `\delta S_{BW} ≤ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder

/-! ### 1. Co-Design Program in Delay and Gain Variables -/

section ProgramO1

/-- Regularized `\mathcal{H}_2` objective `J(K, \tau_o, \tau_d / \tau_o) + g(K)` with respect
to feedback gain `K` and delays `(\tau_d, \tau_o)`. -/
noncomputable def o1Obj {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (g : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauD tauO : ℝ) : ℝ :=
  h2Cost (N := N) wts T K tauO (tauD / tauO) + g K

theorem o1Obj_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (g : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauD tauO : ℝ) :
    o1Obj (N := N) wts T g K tauD tauO =
      h2Cost (N := N) wts T K tauO (tauD / tauO) + g K := rfl

/-- Feasibility predicate for the delay-gain co-design problem under bandwidth budget `S_b`,
requiring positive transmission delays, closed-loop stability, and `S_{BW}(\tau_d, \tau_o, K)
\le S_b`. -/
def IsO1Feasible {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (bp : BandwidthParams) (Sb : ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauD tauO : ℝ) : Prop :=
  bp.tauDpr < tauD ∧
  tauD + bp.tauCpr < tauO ∧
  InStabilitySet (N := N) plant T (K, tauO, tauD / tauO) ∧
  bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
    (interLinkCount K) (intraChannelCount T K) tauD tauO ≤ Sb

/-- Any feasible delay tuple `(\tau_d, \tau_o)` places the delay ratio `c = \tau_d / \tau_o`
inside the open feasible interval `(\tau_{dpr}/\tau_o, 1 - \tau_{cpr}/\tau_o)`. -/
theorem o1Feasible_c_bounds {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    {T : CyberTopology n m ncn} {bp : BandwidthParams} {Sb : ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {tauD tauO : ℝ}
    (hfeas : IsO1Feasible (N := N) plant T bp Sb K tauD tauO) :
    bp.tauDpr / tauO < tauD / tauO ∧ tauD / tauO < 1 - bp.tauCpr / tauO := by
  rcases hfeas with ⟨hlo, hhi, hstab, _⟩
  have htau : 0 < tauO := hstab.1.1
  refine ⟨div_lt_div_of_pos_right hlo htau, ?_⟩
  rw [lt_sub_iff_add_lt, ← add_div, div_lt_one htau]
  exact hhi

/-- Every feasible delay tuple `(\tau_d, \tau_o)` with positive link counts is realized by unique
strictly positive LAN and SDN bandwidths `(b_{cp}, b_{cc})` satisfying
`bandwidthCostFromBandwidths bp b_{cp} b_{cc} ≤ S_b`. -/
theorem exists_bandwidths_of_isO1Feasible {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} {T : CyberTopology n m ncn} {bp : BandwidthParams} {Sb : ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {tauD tauO : ℝ}
    (hfeas : IsO1Feasible (N := N) plant T bp Sb K tauD tauO)
    (hncp : 0 < interLinkCount K) (hncc : 0 < intraChannelCount T K) :
    ∃ bcp bcc : ℝ,
      0 < bcp ∧ 0 < bcc ∧
      interDelay bp K bcp = tauD ∧
      totalDelay (intraDelay T bp K bcc) (interDelay bp K bcp) = tauO ∧
      bandwidthCostFromBandwidths bp bcp bcc ≤ Sb := by
  rcases hfeas with ⟨hlo, hhi, _hstab, hsbw⟩
  let bcp : ℝ := 2 * bp.kappa * (interLinkCount K : ℝ) / (tauD - bp.tauDpr)
  let bcc : ℝ := bp.kappa * (intraChannelCount T K : ℝ) / (tauO - tauD - bp.tauCpr)
  have hd1 : 0 < tauD - bp.tauDpr := sub_pos.mpr hlo
  have hd2 : 0 < tauO - tauD - bp.tauCpr := by linarith
  have hncp_pos : (0 : ℝ) < interLinkCount K := Nat.cast_pos.mpr hncp
  have hncc_pos : (0 : ℝ) < intraChannelCount T K := Nat.cast_pos.mpr hncc
  have hk_pos : 0 < bp.kappa := bp.kappa_pos
  have hbcp : 0 < bcp := by positivity
  have hbcc : 0 < bcc := by positivity
  have hinter : interDelay bp K bcp = tauD := by
    rw [interDelay_def, interTransDelay_def]
    dsimp only [bcp]
    field_simp [hbcp.ne', hd1.ne', hk_pos.ne', hncp_pos.ne']
    ring
  have hintra : intraDelay T bp K bcc = tauO - tauD := by
    rw [intraDelay_def, intraTransDelay_def]
    dsimp only [bcc]
    field_simp [hbcc.ne', hd2.ne', hk_pos.ne', hncc_pos.ne']
    ring
  have htot : totalDelay (intraDelay T bp K bcc) (interDelay bp K bcp) = tauO := by
    rw [totalDelay_def, hintra, hinter]
    ring
  refine ⟨bcp, bcc, hbcp, hbcc, hinter, htot, ?_⟩
  rw [bandwidthCostFromBandwidths_eq_delays T bp K hbcp hbcc hncp hncc, htot, hinter]
  exact hsbw

end ProgramO1

/-! ### 2. Repaired Bandwidth Cost Constraints (``) -/

section BandwidthConstraints

private theorem convexOn_sq_univ : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  linarith

private theorem convexOn_inv_Ioi_pos : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x⁻¹) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  have hpos : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  have h : a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹ =
      a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
    have hden : x * y * (a * x + b * y) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    have hab2 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    have hx0 : x ≠ 0 := hx.ne'
    have hy0 : y ≠ 0 := hy.ne'
    have hpos0 : a * x + b * y ≠ 0 := hpos.ne'
    calc (a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹) * (x * y * (a * x + b * y))
        = a * (x⁻¹ * x) * y * (a * x + b * y) + b * (y⁻¹ * y) * x * (a * x + b * y) -
            ((a * x + b * y)⁻¹ * (a * x + b * y)) * (x * y) := by ring
      _ = a * 1 * y * (a * x + b * y) + b * 1 * x * (a * x + b * y) - 1 * (x * y) := by
            rw [inv_mul_cancel₀ hx0, inv_mul_cancel₀ hy0, inv_mul_cancel₀ hpos0]
      _ = (a + b) ^ 2 * (x * y) - x * y + a * b * (x - y) ^ 2 := by ring
      _ = a * b * (x - y) ^ 2 := by rw [hab2]; ring
  have hnn : 0 ≤ a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by positivity
  linarith

/-- Numerator quadratic coefficient `p_1 = S_{BW}^* \tau_o^{*2}` for fixed `\tau_o^*`. -/
def bwCoeffP1 (SbwStar tauOStar : ℝ) : ℝ := SbwStar * tauOStar ^ 2

/-- Repaired denominator quadratic coefficient `p_2 = -\tau_o^{*2}` for fixed `\tau_o^*`. -/
def bwCoeffP2 (tauOStar : ℝ) : ℝ := -(tauOStar ^ 2)

/-- Numerator linear coefficient `q_1` for fixed `\tau_o^*`. -/
def bwCoeffQ1 (SbwStar tauOStar tauDpr tauCpr mCp mCc : ℝ) (ncpStar nccStar : ℕ) : ℝ :=
  tauOStar * (-SbwStar * (tauOStar + (tauDpr - tauCpr)) -
    2 * mCp * (ncpStar : ℝ) + mCc * (nccStar : ℝ))

/-- Denominator linear coefficient `q_2` for fixed `\tau_o^*`. -/
def bwCoeffQ2 (tauOStar tauDpr tauCpr : ℝ) : ℝ :=
  tauOStar * (tauOStar + (tauDpr - tauCpr))

/-- Numerator constant coefficient `r_1` for fixed `\tau_o^*`. -/
def bwCoeffR1 (SbwStar tauOStar tauDpr tauCpr mCp mCc : ℝ) (ncpStar nccStar : ℕ) : ℝ :=
  (SbwStar * tauDpr + 2 * mCp * (ncpStar : ℝ)) * (tauOStar - tauCpr) -
    mCc * (nccStar : ℝ) * tauDpr

/-- Denominator constant coefficient `r_2` for fixed `\tau_o^*`. -/
def bwCoeffR2 (tauOStar tauDpr tauCpr : ℝ) : ℝ :=
  -tauDpr * (tauOStar - tauCpr)

/-- Numerator quadratic `N_1(c) = p_1 c^2 + q_1 c + r_1` of `\delta S_{BW}(c)`. -/
def bwDeltaCNum (SbwStar tauOStar tauDpr tauCpr mCp mCc : ℝ) (ncpStar nccStar : ℕ)
    (c : ℝ) : ℝ :=
  bwCoeffP1 SbwStar tauOStar * c ^ 2 +
    bwCoeffQ1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar * c +
    bwCoeffR1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar

/-- Denominator quadratic `D_1(c) = p_2 c^2 + q_2 c + r_2` of `\delta S_{BW}(c)`. -/
def bwDeltaCDen (tauOStar tauDpr tauCpr c : ℝ) : ℝ :=
  bwCoeffP2 tauOStar * c ^ 2 + bwCoeffQ2 tauOStar tauDpr tauCpr * c +
    bwCoeffR2 tauOStar tauDpr tauCpr

/-- Factored form of `bwDeltaCDen`. -/
theorem bwDeltaCDen_eq_factor (tauOStar tauDpr tauCpr c : ℝ) :
    bwDeltaCDen tauOStar tauDpr tauCpr c =
      (c * tauOStar - tauDpr) * ((1 - c) * tauOStar - tauCpr) := by
  simp only [bwDeltaCDen, bwCoeffP2, bwCoeffQ2, bwCoeffR2]
  ring

/-- Strict positivity of `bwDeltaCDen` on the open feasible interval for `c`. -/
theorem bwDeltaCDen_pos {tauOStar tauDpr tauCpr c : ℝ} (htau : 0 < tauOStar)
    (hc_lo : tauDpr / tauOStar < c) (hc_hi : c < 1 - tauCpr / tauOStar) :
    0 < bwDeltaCDen tauOStar tauDpr tauCpr c := by
  rw [bwDeltaCDen_eq_factor]
  have h1 : 0 < c * tauOStar - tauDpr := sub_pos.mpr ((div_lt_iff₀ htau).mp hc_lo)
  have h2 : 0 < (1 - c) * tauOStar - tauCpr := by
    have hc' : tauCpr / tauOStar < 1 - c := by linarith
    exact sub_pos.mpr ((div_lt_iff₀ htau).mp hc')
  exact mul_pos h1 h2

/-- Exact rational identity `\delta S_{BW}(c) = N_1(c) / D_1(c)`. -/
theorem bandwidthCostDelays_sub_eq_div_c (SbwStar tauOStar tauDpr tauCpr mCp mCc : ℝ)
    (ncpStar nccStar : ℕ) {c : ℝ} (htau : 0 < tauOStar)
    (hc_lo : tauDpr / tauOStar < c) (hc_hi : c < 1 - tauCpr / tauOStar) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (c * tauOStar) tauOStar - SbwStar =
      bwDeltaCNum SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar c /
        bwDeltaCDen tauOStar tauDpr tauCpr c := by
  have hden1 : c * tauOStar - tauDpr ≠ 0 :=
    (sub_pos.mpr ((div_lt_iff₀ htau).mp hc_lo)).ne'
  have hden2 : tauOStar - c * tauOStar - tauCpr ≠ 0 := by
    have hc' : tauCpr / tauOStar < 1 - c := by linarith
    have hpos : 0 < (1 - c) * tauOStar - tauCpr := sub_pos.mpr ((div_lt_iff₀ htau).mp hc')
    linarith
  have hDpos := (bwDeltaCDen_pos htau hc_lo hc_hi).ne'
  rw [eq_div_iff hDpos, bandwidthCostDelays_def]
  simp only [bwDeltaCNum, bwDeltaCDen, bwCoeffP1, bwCoeffP2, bwCoeffQ1,
    bwCoeffQ2, bwCoeffR1, bwCoeffR2]
  have hfac : -(tauOStar ^ 2) * c ^ 2 + tauOStar * (tauOStar + (tauDpr - tauCpr)) * c +
      -tauDpr * (tauOStar - tauCpr) =
      (c * tauOStar - tauDpr) * (tauOStar - c * tauOStar - tauCpr) := by ring
  rw [hfac]
  calc (2 * mCp * (ncpStar : ℝ) / (c * tauOStar - tauDpr) +
        mCc * (nccStar : ℝ) / (tauOStar - c * tauOStar - tauCpr) - SbwStar) *
        ((c * tauOStar - tauDpr) * (tauOStar - c * tauOStar - tauCpr))
      = (2 * mCp * (ncpStar : ℝ) / (c * tauOStar - tauDpr) * (c * tauOStar - tauDpr)) *
          (tauOStar - c * tauOStar - tauCpr) +
        (mCc * (nccStar : ℝ) / (tauOStar - c * tauOStar - tauCpr) *
          (tauOStar - c * tauOStar - tauCpr)) * (c * tauOStar - tauDpr) -
        SbwStar * ((c * tauOStar - tauDpr) * (tauOStar - c * tauOStar - tauCpr)) := by ring
    _ = 2 * mCp * (ncpStar : ℝ) * (tauOStar - c * tauOStar - tauCpr) +
        mCc * (nccStar : ℝ) * (c * tauOStar - tauDpr) -
        SbwStar * ((c * tauOStar - tauDpr) * (tauOStar - c * tauOStar - tauCpr)) := by
          rw [div_mul_cancel₀ _ hden1, div_mul_cancel₀ _ hden2]
    _ = _ := by ring

/-- On the open interval `(\tau_{dpr}/\tau_o^*, 1 - \tau_{cpr}/\tau_o^*)`,
`\delta S_{BW}(c) ≤ 0` holds iff `p_1 c^2 + q_1 c + r_1 ≤ 0`. -/
theorem bandwidthCostDelays_sub_nonpos_iff_c (SbwStar tauOStar tauDpr tauCpr mCp mCc : ℝ)
    (ncpStar nccStar : ℕ) {c : ℝ} (htau : 0 < tauOStar)
    (hc_lo : tauDpr / tauOStar < c) (hc_hi : c < 1 - tauCpr / tauOStar) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (c * tauOStar) tauOStar -
        SbwStar ≤ 0 ↔
      bwDeltaCNum SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar c ≤ 0 := by
  rw [bandwidthCostDelays_sub_eq_div_c SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar
    htau hc_lo hc_hi, div_le_iff₀ (bwDeltaCDen_pos htau hc_lo hc_hi), zero_mul]

/-- If `S_{BW}^* ≤ S_b` and `N_1(c) ≤ 0`, then `S_{BW}(c) ≤ S_b`. -/
theorem bandwidthCostDelays_le_budget_of_c (SbwStar Sb tauOStar tauDpr tauCpr mCp mCc : ℝ)
    (ncpStar nccStar : ℕ) {c : ℝ} (htau : 0 < tauOStar)
    (hc_lo : tauDpr / tauOStar < c) (hc_hi : c < 1 - tauCpr / tauOStar)
    (hSb : SbwStar ≤ Sb)
    (hnum : bwDeltaCNum SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar c ≤ 0) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (c * tauOStar) tauOStar ≤
      Sb := by
  have hsub := (bandwidthCostDelays_sub_nonpos_iff_c SbwStar tauOStar tauDpr tauCpr mCp mCc
    ncpStar nccStar htau hc_lo hc_hi).mpr hnum
  linarith

/-- Convexity of the numerator quadratic `p_1 c^2 + q_1 c + r_1` on `ℝ` when `0 ≤ S_{BW}^*`. -/
theorem convexOn_bwDeltaCNum {SbwStar : ℝ} (hS : 0 ≤ SbwStar)
    (tauOStar tauDpr tauCpr mCp mCc : ℝ) (ncpStar nccStar : ℕ) :
    ConvexOn ℝ Set.univ
      (bwDeltaCNum SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar) := by
  have hp1 : 0 ≤ bwCoeffP1 SbwStar tauOStar := mul_nonneg hS (sq_nonneg tauOStar)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq := convexOn_sq_univ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul, bwDeltaCNum] at hsq ⊢
  have hlin :
      bwCoeffQ1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar * (a * x + b * y) +
        bwCoeffR1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar =
      a * (bwCoeffQ1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar * x +
        bwCoeffR1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar) +
      b * (bwCoeffQ1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar * y +
        bwCoeffR1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar) := by
    calc _ = bwCoeffQ1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar * (a * x + b * y) +
          (a + b) * bwCoeffR1 SbwStar tauOStar tauDpr tauCpr mCp mCc ncpStar nccStar := by
            rw [hab, one_mul]
      _ = _ := by ring
  nlinarith

/-- Convexity of `c \mapsto S_{BW}(c)` on `(\tau_{dpr}/\tau_o^*, 1 - \tau_{cpr}/\tau_o^*)`
when `m_{cp}, m_{cc} \ge 0`. -/
theorem convexOn_bandwidthCostDelays_c {tauOStar tauDpr tauCpr mCp mCc : ℝ}
    (htau : 0 < tauOStar) (hmCp : 0 ≤ mCp) (hmCc : 0 ≤ mCc) (ncpStar nccStar : ℕ) :
    ConvexOn ℝ (Set.Ioo (tauDpr / tauOStar) (1 - tauCpr / tauOStar))
      (fun c ↦ bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar
        (c * tauOStar) tauOStar) := by
  refine ⟨convex_Ioo _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioo] at hx hy
  simp only [smul_eq_mul]
  rw [bandwidthCostDelays_def, bandwidthCostDelays_def, bandwidthCostDelays_def]
  simp only [div_eq_mul_inv]
  have hx1 : 0 < x * tauOStar - tauDpr := sub_pos.mpr ((div_lt_iff₀ htau).mp hx.1)
  have hy1 : 0 < y * tauOStar - tauDpr := sub_pos.mpr ((div_lt_iff₀ htau).mp hy.1)
  have hinv1 := convexOn_inv_Ioi_pos.2 hx1 hy1 ha hb hab
  have hx2 : 0 < tauOStar - x * tauOStar - tauCpr := by
    have hx' : tauCpr / tauOStar < 1 - x := by linarith [hx.2]
    linarith [(div_lt_iff₀ htau).mp hx']
  have hy2 : 0 < tauOStar - y * tauOStar - tauCpr := by
    have hy' : tauCpr / tauOStar < 1 - y := by linarith [hy.2]
    linarith [(div_lt_iff₀ htau).mp hy']
  have hinv2 := convexOn_inv_Ioi_pos.2 hx2 hy2 ha hb hab
  have hlin1 : (a * x + b * y) * tauOStar - tauDpr =
      a * (x * tauOStar - tauDpr) + b * (y * tauOStar - tauDpr) := by
    calc (a * x + b * y) * tauOStar - tauDpr
        = (a * x + b * y) * tauOStar - (a + b) * tauDpr := by rw [hab, one_mul]
      _ = _ := by ring
  have hlin2 : tauOStar - (a * x + b * y) * tauOStar - tauCpr =
      a * (tauOStar - x * tauOStar - tauCpr) + b * (tauOStar - y * tauOStar - tauCpr) := by
    calc tauOStar - (a * x + b * y) * tauOStar - tauCpr
        = (a + b) * (tauOStar - tauCpr) - (a * x + b * y) * tauOStar := by rw [hab, one_mul]; ring
      _ = _ := by ring
  simp only [smul_eq_mul] at hinv1 hinv2
  rw [hlin1, hlin2]
  have hc1 : 0 ≤ 2 * mCp * (ncpStar : ℝ) := by positivity
  have hc2 : 0 ≤ mCc * (nccStar : ℝ) := by positivity
  nlinarith

/-- Denominator quadratic coefficient `p_4 = c^* (1 - c^*)` for fixed `c^*`. -/
def bwCoeffP4 (cStar : ℝ) : ℝ := cStar * (1 - cStar)

/-- Numerator quadratic coefficient `p_3 = -S_{BW}^* c^* (1 - c^*)` for fixed `c^*`. -/
def bwCoeffP3 (SbwStar cStar : ℝ) : ℝ := -SbwStar * bwCoeffP4 cStar

/-- Numerator linear coefficient `q_3` for fixed `c^*`. -/
def bwCoeffQ3 (SbwStar cStar tauDpr tauCpr mCp mCc : ℝ) (ncpStar nccStar : ℕ) : ℝ :=
  2 * mCp * (ncpStar : ℝ) * (1 - cStar) + mCc * (nccStar : ℝ) * cStar +
    SbwStar * (cStar * tauCpr + (1 - cStar) * tauDpr)

/-- Denominator linear coefficient `q_4` for fixed `c^*`. -/
def bwCoeffQ4 (cStar tauDpr tauCpr : ℝ) : ℝ :=
  -cStar * tauCpr - (1 - cStar) * tauDpr

/-- Numerator constant coefficient `r_3` for fixed `c^*`. -/
def bwCoeffR3 (SbwStar tauDpr tauCpr mCp mCc : ℝ) (ncpStar nccStar : ℕ) : ℝ :=
  -(SbwStar * tauDpr * tauCpr + 2 * mCp * (ncpStar : ℝ) * tauCpr +
    mCc * (nccStar : ℝ) * tauDpr)

/-- Denominator constant coefficient `r_4` for fixed `c^*`. -/
def bwCoeffR4 (tauDpr tauCpr : ℝ) : ℝ := tauDpr * tauCpr

/-- Numerator quadratic `N_2(\tau_o) = p_3 \tau_o^2 + q_3 \tau_o + r_3` of
`\delta S_{BW}(\tau_o)`. -/
def bwDeltaTauNum (SbwStar cStar tauDpr tauCpr mCp mCc : ℝ) (ncpStar nccStar : ℕ)
    (tauO : ℝ) : ℝ :=
  bwCoeffP3 SbwStar cStar * tauO ^ 2 +
    bwCoeffQ3 SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar * tauO +
    bwCoeffR3 SbwStar tauDpr tauCpr mCp mCc ncpStar nccStar

/-- Denominator quadratic `D_2(\tau_o) = p_4 \tau_o^2 + q_4 \tau_o + r_4` of
`\delta S_{BW}(\tau_o)`. -/
def bwDeltaTauDen (cStar tauDpr tauCpr tauO : ℝ) : ℝ :=
  bwCoeffP4 cStar * tauO ^ 2 + bwCoeffQ4 cStar tauDpr tauCpr * tauO + bwCoeffR4 tauDpr tauCpr

/-- Exact affine constraint on transmission delays `(\tau_{dtr}, \tau_{ctr})` holding the delay
ratio `c = \tau_d / \tau_o = c^*` constant. -/
theorem interRatio_eq_iff_transDelay_affine {cStar tauDpr tauCpr tauDtr tauCtr : ℝ}
    (htau : 0 < tauDtr + tauCtr + tauDpr + tauCpr) :
    (tauDtr + tauDpr) / (tauDtr + tauCtr + tauDpr + tauCpr) = cStar ↔
      cStar * tauCtr - (1 - cStar) * tauDtr = (1 - cStar) * tauDpr - cStar * tauCpr := by
  rw [div_eq_iff htau.ne']
  constructor <;> intro h <;> linarith

/-- Factored form of `bwDeltaTauDen`. -/
theorem bwDeltaTauDen_eq_factor (cStar tauDpr tauCpr tauO : ℝ) :
    bwDeltaTauDen cStar tauDpr tauCpr tauO =
      (cStar * tauO - tauDpr) * ((1 - cStar) * tauO - tauCpr) := by
  simp only [bwDeltaTauDen, bwCoeffP4, bwCoeffQ4, bwCoeffR4]
  ring

/-- Strict positivity of `bwDeltaTauDen` for `c^* ∈ (0, 1)` and sufficiently large `\tau_o`. -/
theorem bwDeltaTauDen_pos {cStar tauDpr tauCpr tauO : ℝ} (hc0 : 0 < cStar) (hc1 : cStar < 1)
    (htau1 : tauDpr / cStar < tauO) (htau2 : tauCpr / (1 - cStar) < tauO) :
    0 < bwDeltaTauDen cStar tauDpr tauCpr tauO := by
  rw [bwDeltaTauDen_eq_factor]
  have h1 : 0 < cStar * tauO - tauDpr := by
    have := (div_lt_iff₀ hc0).mp htau1
    linarith
  have h2 : 0 < (1 - cStar) * tauO - tauCpr := by
    have := (div_lt_iff₀ (sub_pos.mpr hc1)).mp htau2
    linarith
  exact mul_pos h1 h2

/-- Exact rational identity `\delta S_{BW}(\tau_o) = N_2(\tau_o) / D_2(\tau_o)`. -/
theorem bandwidthCostDelays_sub_eq_div_tauO (SbwStar cStar tauDpr tauCpr mCp mCc : ℝ)
    (ncpStar nccStar : ℕ) {tauO : ℝ} (hc0 : 0 < cStar) (hc1 : cStar < 1)
    (htau1 : tauDpr / cStar < tauO) (htau2 : tauCpr / (1 - cStar) < tauO) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauO) tauO - SbwStar =
      bwDeltaTauNum SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar tauO /
        bwDeltaTauDen cStar tauDpr tauCpr tauO := by
  have hden1 : cStar * tauO - tauDpr ≠ 0 := by
    have := (div_lt_iff₀ hc0).mp htau1
    linarith
  have hden2 : tauO - cStar * tauO - tauCpr ≠ 0 := by
    have := (div_lt_iff₀ (sub_pos.mpr hc1)).mp htau2
    linarith
  have hDpos := (bwDeltaTauDen_pos hc0 hc1 htau1 htau2).ne'
  rw [eq_div_iff hDpos, bandwidthCostDelays_def]
  simp only [bwDeltaTauNum, bwDeltaTauDen, bwCoeffP3, bwCoeffP4, bwCoeffQ3,
    bwCoeffQ4, bwCoeffR3, bwCoeffR4]
  have hfac : cStar * (1 - cStar) * tauO ^ 2 + (-cStar * tauCpr - (1 - cStar) * tauDpr) * tauO +
      tauDpr * tauCpr = (cStar * tauO - tauDpr) * (tauO - cStar * tauO - tauCpr) := by ring
  rw [hfac]
  calc (2 * mCp * (ncpStar : ℝ) / (cStar * tauO - tauDpr) +
        mCc * (nccStar : ℝ) / (tauO - cStar * tauO - tauCpr) - SbwStar) *
        ((cStar * tauO - tauDpr) * (tauO - cStar * tauO - tauCpr))
      = (2 * mCp * (ncpStar : ℝ) / (cStar * tauO - tauDpr) * (cStar * tauO - tauDpr)) *
          (tauO - cStar * tauO - tauCpr) +
        (mCc * (nccStar : ℝ) / (tauO - cStar * tauO - tauCpr) *
          (tauO - cStar * tauO - tauCpr)) * (cStar * tauO - tauDpr) -
        SbwStar * ((cStar * tauO - tauDpr) * (tauO - cStar * tauO - tauCpr)) := by ring
    _ = 2 * mCp * (ncpStar : ℝ) * (tauO - cStar * tauO - tauCpr) +
        mCc * (nccStar : ℝ) * (cStar * tauO - tauDpr) -
        SbwStar * ((cStar * tauO - tauDpr) * (tauO - cStar * tauO - tauCpr)) := by
          rw [div_mul_cancel₀ _ hden1, div_mul_cancel₀ _ hden2]
    _ = _ := by ring

/-- For fixed `c^* ∈ (0, 1)` and `\tau_o > \max(\tau_{dpr}/c^*, \tau_{cpr}/(1 - c^*))`,
`\delta S_{BW}(\tau_o) ≤ 0` holds iff `p_3 \tau_o^2 + q_3 \tau_o + r_3 ≤ 0`. -/
theorem bandwidthCostDelays_sub_nonpos_iff_tauO (SbwStar cStar tauDpr tauCpr mCp mCc : ℝ)
    (ncpStar nccStar : ℕ) {tauO : ℝ} (hc0 : 0 < cStar) (hc1 : cStar < 1)
    (htau1 : tauDpr / cStar < tauO) (htau2 : tauCpr / (1 - cStar) < tauO) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauO) tauO - SbwStar ≤ 0 ↔
      bwDeltaTauNum SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar tauO ≤ 0 := by
  rw [bandwidthCostDelays_sub_eq_div_tauO SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar
    hc0 hc1 htau1 htau2, div_le_iff₀ (bwDeltaTauDen_pos hc0 hc1 htau1 htau2), zero_mul]

/-- If `S_{BW}^* ≤ S_b` and `N_2(\tau_o) ≤ 0`, then `S_{BW}(\tau_o) ≤ S_b`. -/
theorem bandwidthCostDelays_le_budget_of_tauO (SbwStar Sb cStar tauDpr tauCpr mCp mCc : ℝ)
    (ncpStar nccStar : ℕ) {tauO : ℝ} (hc0 : 0 < cStar) (hc1 : cStar < 1)
    (htau1 : tauDpr / cStar < tauO) (htau2 : tauCpr / (1 - cStar) < tauO)
    (hSb : SbwStar ≤ Sb)
    (hnum : bwDeltaTauNum SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar tauO ≤ 0) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauO) tauO ≤ Sb := by
  have hsub := (bandwidthCostDelays_sub_nonpos_iff_tauO SbwStar cStar tauDpr tauCpr mCp mCc
    ncpStar nccStar hc0 hc1 htau1 htau2).mpr hnum
  linarith

/-- Concavity of `p_3 \tau_o^2 + q_3 \tau_o + r_3` on `ℝ` when `0 ≤ S_{BW}^*` and
`c^* ∈ [0, 1]`. -/
theorem concaveOn_bwDeltaTauNum {SbwStar cStar : ℝ} (hS : 0 ≤ SbwStar) (hc0 : 0 ≤ cStar)
    (hc1 : cStar ≤ 1) (tauDpr tauCpr mCp mCc : ℝ) (ncpStar nccStar : ℕ) :
    ConcaveOn ℝ Set.univ
      (bwDeltaTauNum SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar) := by
  have hp4 : 0 ≤ bwCoeffP4 cStar := mul_nonneg hc0 (sub_nonneg.mpr hc1)
  have hp3 : bwCoeffP3 SbwStar cStar ≤ 0 := by
    simp only [bwCoeffP3]
    nlinarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq := convexOn_sq_univ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul, bwDeltaTauNum] at hsq ⊢
  have hlin :
      bwCoeffQ3 SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar * (a * x + b * y) +
        bwCoeffR3 SbwStar tauDpr tauCpr mCp mCc ncpStar nccStar =
      a * (bwCoeffQ3 SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar * x +
        bwCoeffR3 SbwStar tauDpr tauCpr mCp mCc ncpStar nccStar) +
      b * (bwCoeffQ3 SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar * y +
        bwCoeffR3 SbwStar tauDpr tauCpr mCp mCc ncpStar nccStar) := by
    calc _ = bwCoeffQ3 SbwStar cStar tauDpr tauCpr mCp mCc ncpStar nccStar * (a * x + b * y) +
          (a + b) * bwCoeffR3 SbwStar tauDpr tauCpr mCp mCc ncpStar nccStar := by
            rw [hab, one_mul]
      _ = _ := by ring
  nlinarith

/-- Equivalence `S_{BW}(\tau_o) ≤ S_{BW}(\tau_o^*) ↔ \tau_o^* ≤ \tau_o` when at least one
communication-link weight is strictly positive. -/
theorem bandwidthCostDelays_tauO_le_iff {cStar tauDpr tauCpr mCp mCc tauOStar tauO : ℝ}
    {ncpStar nccStar : ℕ} (hc0 : 0 < cStar) (hc1 : cStar < 1)
    (hmCp : 0 < mCp) (hmCc : 0 < mCc) (hcnt : 0 < ncpStar ∨ 0 < nccStar)
    (h1star : tauDpr / cStar < tauOStar) (h2star : tauCpr / (1 - cStar) < tauOStar)
    (h1 : tauDpr / cStar < tauO) (h2 : tauCpr / (1 - cStar) < tauO) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauO) tauO ≤
        bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauOStar) tauOStar ↔
      tauOStar ≤ tauO := by
  have hd1s : 0 < cStar * tauOStar - tauDpr := by linarith [(div_lt_iff₀ hc0).mp h1star]
  have hd2s : 0 < tauOStar - cStar * tauOStar - tauCpr := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hc1)).mp h2star]
  have hd1 : 0 < cStar * tauO - tauDpr := by linarith [(div_lt_iff₀ hc0).mp h1]
  have hd2 : 0 < tauO - cStar * tauO - tauCpr := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hc1)).mp h2]
  have hdiff :
      bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauO) tauO -
          bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauOStar) tauOStar =
        (tauOStar - tauO) * (2 * mCp * (ncpStar : ℝ) * cStar /
            ((cStar * tauO - tauDpr) * (cStar * tauOStar - tauDpr)) +
          mCc * (nccStar : ℝ) * (1 - cStar) /
            ((tauO - cStar * tauO - tauCpr) * (tauOStar - cStar * tauOStar - tauCpr))) := by
    have hdiff1 : 2 * mCp * (ncpStar : ℝ) / (cStar * tauO - tauDpr) -
        2 * mCp * (ncpStar : ℝ) / (cStar * tauOStar - tauDpr) =
        (tauOStar - tauO) * (2 * mCp * (ncpStar : ℝ) * cStar /
          ((cStar * tauO - tauDpr) * (cStar * tauOStar - tauDpr))) := by
      rw [div_sub_div _ _ hd1.ne' hd1s.ne', ← mul_div_assoc]
      congr 1
      ring
    have hdiff2 : mCc * (nccStar : ℝ) / (tauO - cStar * tauO - tauCpr) -
        mCc * (nccStar : ℝ) / (tauOStar - cStar * tauOStar - tauCpr) =
        (tauOStar - tauO) * (mCc * (nccStar : ℝ) * (1 - cStar) /
          ((tauO - cStar * tauO - tauCpr) * (tauOStar - cStar * tauOStar - tauCpr))) := by
      rw [div_sub_div _ _ hd2.ne' hd2s.ne', ← mul_div_assoc]
      congr 1
      ring
    calc bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauO) tauO -
          bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar (cStar * tauOStar) tauOStar
        = (2 * mCp * (ncpStar : ℝ) / (cStar * tauO - tauDpr) -
            2 * mCp * (ncpStar : ℝ) / (cStar * tauOStar - tauDpr)) +
          (mCc * (nccStar : ℝ) / (tauO - cStar * tauO - tauCpr) -
            mCc * (nccStar : ℝ) / (tauOStar - cStar * tauOStar - tauCpr)) := by
            rw [bandwidthCostDelays_def, bandwidthCostDelays_def]
            ring
      _ = _ := by rw [hdiff1, hdiff2]; ring
  have hcoeff_pos : 0 < 2 * mCp * (ncpStar : ℝ) * cStar /
        ((cStar * tauO - tauDpr) * (cStar * tauOStar - tauDpr)) +
      mCc * (nccStar : ℝ) * (1 - cStar) /
        ((tauO - cStar * tauO - tauCpr) * (tauOStar - cStar * tauOStar - tauCpr)) := by
    have hA_nonneg : 0 ≤ 2 * mCp * (ncpStar : ℝ) * cStar /
        ((cStar * tauO - tauDpr) * (cStar * tauOStar - tauDpr)) := by positivity
    have hB_nonneg : 0 ≤ mCc * (nccStar : ℝ) * (1 - cStar) /
        ((tauO - cStar * tauO - tauCpr) * (tauOStar - cStar * tauOStar - tauCpr)) := by
      have hc1' : 0 ≤ 1 - cStar := (sub_pos.mpr hc1).le
      positivity
    rcases hcnt with hncp | hncc
    · have hA_pos : 0 < 2 * mCp * (ncpStar : ℝ) * cStar /
          ((cStar * tauO - tauDpr) * (cStar * tauOStar - tauDpr)) := by
        have : (0 : ℝ) < ncpStar := Nat.cast_pos.mpr hncp
        positivity
      linarith
    · have hB_pos : 0 < mCc * (nccStar : ℝ) * (1 - cStar) /
          ((tauO - cStar * tauO - tauCpr) * (tauOStar - cStar * tauOStar - tauCpr)) := by
        have : (0 : ℝ) < nccStar := Nat.cast_pos.mpr hncc
        have hc1' : 0 < 1 - cStar := sub_pos.mpr hc1
        positivity
      linarith
  rw [← sub_nonpos, hdiff]
  constructor
  · intro hmul
    by_contra! hlt
    have hpos : 0 < (tauOStar - tauO) * (2 * mCp * (ncpStar : ℝ) * cStar /
          ((cStar * tauO - tauDpr) * (cStar * tauOStar - tauDpr)) +
        mCc * (nccStar : ℝ) * (1 - cStar) /
          ((tauO - cStar * tauO - tauCpr) * (tauOStar - cStar * tauOStar - tauCpr))) :=
      mul_pos (sub_pos.mpr hlt) hcoeff_pos
    linarith
  · intro hle
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hcoeff_pos.le

/-- Monotonicity of `bandwidthCostDelays` in `(n_{cp}, n_{cc})`. -/
theorem bandwidthCostDelays_mono_counts {tauDpr tauCpr mCp mCc tauD tauO : ℝ}
    (hmCp : 0 ≤ mCp) (hmCc : 0 ≤ mCc) (hd1 : tauDpr < tauD) (hd2 : tauD + tauCpr < tauO)
    {ncp ncpStar ncc nccStar : ℕ} (hncp : ncp ≤ ncpStar) (hncc : ncc ≤ nccStar) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncp ncc tauD tauO ≤
      bandwidthCostDelays tauDpr tauCpr mCp mCc ncpStar nccStar tauD tauO := by
  rw [bandwidthCostDelays_def, bandwidthCostDelays_def]
  have hp1 : 0 < tauD - tauDpr := sub_pos.mpr hd1
  have hp2 : 0 < tauO - tauD - tauCpr := by linarith
  have hncpR : (ncp : ℝ) ≤ (ncpStar : ℝ) := Nat.cast_le.mpr hncp
  have hnccR : (ncc : ℝ) ≤ (nccStar : ℝ) := Nat.cast_le.mpr hncc
  gcongr

end BandwidthConstraints

end Papers.arxiv_2102_02403
