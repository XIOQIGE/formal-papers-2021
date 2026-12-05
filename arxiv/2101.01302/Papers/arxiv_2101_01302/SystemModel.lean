module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Zhang, Kanapathippillai Cumanan,
   Jeyarajan Thiyagalingam, Yanqun Tang, Wei Wang, Zhiguo Ding, Octavia A. Dobre, "Exploiting
   Deep Learning for Secure Transmission in an Underlay Cognitive Radio Network",
   arXiv:2101.01302 (v1), https://arxiv.org/abs/2101.01302. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Underlay Cognitive Radio System Model and Fractional Reformulation

This module formalizes the single-antenna underlay cognitive radio (CR) wiretap system model and
the fractional secrecy-rate reformulation under perfect channel state information (CSI) from
`arXiv:2101.01302v1`.

## Main declarations

* `CRNetworkParams`: System parameters for the five-terminal underlay CR network under perfect CSI.
* `RobustCRParams`: System parameters with estimated channels and ellipsoidal uncertainty radii
  under imperfect CSI, together with the zero-uncertainty embedding `CRNetworkParams.toRobust`.
* `CRNetworkParams.denomS`, `CRNetworkParams.denomE`, `CRNetworkParams.gainS`,
  `CRNetworkParams.gainE`: Interference-plus-noise denominators and normalized channel gains.
* `CRNetworkParams.sinrS`, `CRNetworkParams.sinrE`, `CRNetworkParams.interferenceLeakage`,
  `CRNetworkParams.secrecyRate`, `CRNetworkParams.sinrRatio`: Instantaneous SINRs, primary
  interference leakage, achievable secrecy rate, and fractional SINR ratio.
* `CRNetworkParams.perfectFeasible`, `CRNetworkParams.maxFeasiblePower`: Feasible secondary
  transmit power interval `[0, maxFeasiblePower]`.
* `CRNetworkParams.isMaxOn_secrecyRate_iff_isMaxOn_sinrRatio`: Equivalence between global
  maximizers of the secrecy rate and global maximizers of the fractional SINR ratio when
  `gainE < gainS`.
* `eq7_eq8_reverse_counterexample`: Constructive counterexample showing that when
  `gainS < gainE` and `0 < maxFeasiblePower`, `maxFeasiblePower` maximizes `secrecyRate`
  identically at `0` while failing to maximize `sinrRatio`.
* `sectionVPerfectParams`: Concrete parameter tuple instantiated from the simulation setup.

## Source correspondence

* Section II (`Sec_Ori`): `CRNetworkParams`, `sinrS`, `sinrE`, `secrecyRate`,
  `interferenceLeakage`, `perfectFeasible`.
* Section III-A: `sinrRatio`, `isMaxOn_secrecyRate_of_isMaxOn_sinrRatio`,
  `isMaxOn_sinrRatio_of_isMaxOn_secrecyRate`, `isMaxOn_secrecyRate_iff_isMaxOn_sinrRatio`,
  `eq7_eq8_reverse_counterexample`.
* Section III-B (`uncertain_hs`--`robust_ori`): `RobustCRParams`, `CRNetworkParams.toRobust`.
* Section V: `sectionVPerfectParams`, `sectionVPerfectParams_positive_secrecy`.

## Formalization Notes

* In Section III-A of `arXiv:2101.01302v1` (lines 231--236), the fractional SINR ratio problem
  (Eq. (8)) is stated as unconditionally equivalent to the secrecy rate problem (Eq. (7),
  ``). While every maximizer of Eq. (8) maximizes Eq. (7), the converse fails
  whenever `gainS < gainE` and `0 < maxFeasiblePower` because `[·]⁺` clamps `secrecyRate`
  identically to `0` on `[0, maxFeasiblePower]` (`eq7_eq8_reverse_counterexample`). Under
  `gainE < gainS` (or trivially when `maxFeasiblePower = 0`), both problems are equivalent.
-/

@[expose] public section

namespace Papers.arxiv_2101_01302

/-- System parameters for the five-terminal underlay cognitive radio wiretap network under
perfect channel state information (CSI). -/
@[ext]
structure CRNetworkParams where
  /-- Channel coefficient from PU-Tx to PU-Rx. -/
  g_p : ℂ
  /-- Channel coefficient from PU-Tx to SU-Rx. -/
  g_s : ℂ
  /-- Channel coefficient from PU-Tx to EVE. -/
  g_e : ℂ
  /-- Channel coefficient from SU-Tx to PU-Rx. -/
  h_p : ℂ
  /-- Channel coefficient from SU-Tx to SU-Rx. -/
  h_s : ℂ
  /-- Channel coefficient from SU-Tx to EVE. -/
  h_e : ℂ
  /-- Transmit power at PU-Tx. -/
  P_p : ℝ
  /-- Additive noise variance at SU-Rx. -/
  σ_s_sq : ℝ
  /-- Additive noise variance at EVE. -/
  σ_e_sq : ℝ
  /-- Maximum interference leakage tolerance at PU-Rx. -/
  q : ℝ
  /-- Maximum available transmit power at SU-Tx. -/
  P_t : ℝ
  /-- Nonnegativity of primary transmit power. -/
  P_p_nonneg : 0 ≤ P_p
  /-- Positivity of noise variance at SU-Rx. -/
  σ_s_sq_pos : 0 < σ_s_sq
  /-- Positivity of noise variance at EVE. -/
  σ_e_sq_pos : 0 < σ_e_sq
  /-- Nonnegativity of interference leakage tolerance. -/
  q_nonneg : 0 ≤ q
  /-- Nonnegativity of maximum secondary transmit power. -/
  P_t_nonneg : 0 ≤ P_t

/-- System parameters for the underlay cognitive radio wiretap network under imperfect CSI with
deterministic norm-bounded channel estimation errors. -/
@[ext]
structure RobustCRParams where
  /-- Channel coefficient from PU-Tx to SU-Rx. -/
  g_s : ℂ
  /-- Channel coefficient from PU-Tx to EVE. -/
  g_e : ℂ
  /-- Estimated channel coefficient from SU-Tx to PU-Rx. -/
  h_p_hat : ℂ
  /-- Estimated channel coefficient from SU-Tx to SU-Rx. -/
  h_s_hat : ℂ
  /-- Estimated channel coefficient from SU-Tx to EVE. -/
  h_e_hat : ℂ
  /-- Transmit power at PU-Tx. -/
  P_p : ℝ
  /-- Additive noise variance at SU-Rx. -/
  σ_s_sq : ℝ
  /-- Additive noise variance at EVE. -/
  σ_e_sq : ℝ
  /-- Maximum interference leakage tolerance at PU-Rx. -/
  q : ℝ
  /-- Maximum available transmit power at SU-Tx. -/
  P_t : ℝ
  /-- Uncertainty radius for the SU-Tx to SU-Rx channel. -/
  ε_s : ℝ
  /-- Uncertainty radius for the SU-Tx to EVE channel. -/
  ε_e : ℝ
  /-- Uncertainty radius for the SU-Tx to PU-Rx channel. -/
  ε_p : ℝ
  /-- Nonnegativity of primary transmit power. -/
  P_p_nonneg : 0 ≤ P_p
  /-- Positivity of noise variance at SU-Rx. -/
  σ_s_sq_pos : 0 < σ_s_sq
  /-- Positivity of noise variance at EVE. -/
  σ_e_sq_pos : 0 < σ_e_sq
  /-- Nonnegativity of interference leakage tolerance. -/
  q_nonneg : 0 ≤ q
  /-- Nonnegativity of maximum secondary transmit power. -/
  P_t_nonneg : 0 ≤ P_t
  /-- Nonnegativity of the SU-Rx channel uncertainty bound. -/
  ε_s_nonneg : 0 ≤ ε_s
  /-- Nonnegativity of the EVE channel uncertainty bound. -/
  ε_e_nonneg : 0 ≤ ε_e
  /-- Nonnegativity of the PU-Rx channel uncertainty bound. -/
  ε_p_nonneg : 0 ≤ ε_p

namespace RobustCRParams

/-- Interference-plus-noise power denominator at SU-Rx under imperfect CSI. -/
def denomS (p : RobustCRParams) : ℝ :=
  p.P_p * Complex.normSq p.g_s + p.σ_s_sq

/-- Definitional unfolding lemma for `RobustCRParams.denomS`. -/
theorem denomS_def (p : RobustCRParams) :
    p.denomS = p.P_p * Complex.normSq p.g_s + p.σ_s_sq := rfl

/-- Interference-plus-noise power denominator at EVE under imperfect CSI. -/
def denomE (p : RobustCRParams) : ℝ :=
  p.P_p * Complex.normSq p.g_e + p.σ_e_sq

/-- Definitional unfolding lemma for `RobustCRParams.denomE`. -/
theorem denomE_def (p : RobustCRParams) :
    p.denomE = p.P_p * Complex.normSq p.g_e + p.σ_e_sq := rfl

/-- Strict positivity of the interference-plus-noise denominator at SU-Rx. -/
theorem denomS_pos (p : RobustCRParams) : 0 < p.denomS := by
  have hp : 0 ≤ p.P_p := p.P_p_nonneg
  have hg : 0 ≤ Complex.normSq p.g_s := Complex.normSq_nonneg p.g_s
  have hσ : 0 < p.σ_s_sq := p.σ_s_sq_pos
  rw [denomS_def]
  positivity

/-- Strict positivity of the interference-plus-noise denominator at EVE. -/
theorem denomE_pos (p : RobustCRParams) : 0 < p.denomE := by
  have hp : 0 ≤ p.P_p := p.P_p_nonneg
  have hg : 0 ≤ Complex.normSq p.g_e := Complex.normSq_nonneg p.g_e
  have hσ : 0 < p.σ_e_sq := p.σ_e_sq_pos
  rw [denomE_def]
  positivity

end RobustCRParams

namespace CRNetworkParams

/-- Embeds a perfect-CSI parameter tuple into `RobustCRParams` with zero error bounds. -/
def toRobust (p : CRNetworkParams) : RobustCRParams where
  g_s := p.g_s
  g_e := p.g_e
  h_p_hat := p.h_p
  h_s_hat := p.h_s
  h_e_hat := p.h_e
  P_p := p.P_p
  σ_s_sq := p.σ_s_sq
  σ_e_sq := p.σ_e_sq
  q := p.q
  P_t := p.P_t
  ε_s := 0
  ε_e := 0
  ε_p := 0
  P_p_nonneg := p.P_p_nonneg
  σ_s_sq_pos := p.σ_s_sq_pos
  σ_e_sq_pos := p.σ_e_sq_pos
  q_nonneg := p.q_nonneg
  P_t_nonneg := p.P_t_nonneg
  ε_s_nonneg := le_rfl
  ε_e_nonneg := le_rfl
  ε_p_nonneg := le_rfl

/-- Definitional unfolding lemma for `CRNetworkParams.toRobust`. -/
theorem toRobust_def (p : CRNetworkParams) :
    p.toRobust =
      { g_s := p.g_s
        g_e := p.g_e
        h_p_hat := p.h_p
        h_s_hat := p.h_s
        h_e_hat := p.h_e
        P_p := p.P_p
        σ_s_sq := p.σ_s_sq
        σ_e_sq := p.σ_e_sq
        q := p.q
        P_t := p.P_t
        ε_s := 0
        ε_e := 0
        ε_p := 0
        P_p_nonneg := p.P_p_nonneg
        σ_s_sq_pos := p.σ_s_sq_pos
        σ_e_sq_pos := p.σ_e_sq_pos
        q_nonneg := p.q_nonneg
        P_t_nonneg := p.P_t_nonneg
        ε_s_nonneg := le_rfl
        ε_e_nonneg := le_rfl
        ε_p_nonneg := le_rfl } := rfl

@[simp, grind =] theorem toRobust_g_s (p : CRNetworkParams) : p.toRobust.g_s = p.g_s := rfl
@[simp, grind =] theorem toRobust_g_e (p : CRNetworkParams) : p.toRobust.g_e = p.g_e := rfl
@[simp, grind =] theorem toRobust_h_p_hat (p : CRNetworkParams) : p.toRobust.h_p_hat = p.h_p := rfl
@[simp, grind =] theorem toRobust_h_s_hat (p : CRNetworkParams) : p.toRobust.h_s_hat = p.h_s := rfl
@[simp, grind =] theorem toRobust_h_e_hat (p : CRNetworkParams) : p.toRobust.h_e_hat = p.h_e := rfl
@[simp, grind =] theorem toRobust_P_p (p : CRNetworkParams) : p.toRobust.P_p = p.P_p := rfl
@[simp, grind =] theorem toRobust_σ_s_sq (p : CRNetworkParams) : p.toRobust.σ_s_sq = p.σ_s_sq := rfl
@[simp, grind =] theorem toRobust_σ_e_sq (p : CRNetworkParams) : p.toRobust.σ_e_sq = p.σ_e_sq := rfl
@[simp, grind =] theorem toRobust_q (p : CRNetworkParams) : p.toRobust.q = p.q := rfl
@[simp, grind =] theorem toRobust_P_t (p : CRNetworkParams) : p.toRobust.P_t = p.P_t := rfl
@[simp, grind =] theorem toRobust_ε_s (p : CRNetworkParams) : p.toRobust.ε_s = 0 := rfl
@[simp, grind =] theorem toRobust_ε_e (p : CRNetworkParams) : p.toRobust.ε_e = 0 := rfl
@[simp, grind =] theorem toRobust_ε_p (p : CRNetworkParams) : p.toRobust.ε_p = 0 := rfl

/-- Interference-plus-noise power denominator at SU-Rx. -/
def denomS (p : CRNetworkParams) : ℝ :=
  p.P_p * Complex.normSq p.g_s + p.σ_s_sq

/-- Definitional unfolding lemma for `CRNetworkParams.denomS`. -/
theorem denomS_def (p : CRNetworkParams) :
    p.denomS = p.P_p * Complex.normSq p.g_s + p.σ_s_sq := rfl

/-- Interference-plus-noise power denominator at EVE. -/
def denomE (p : CRNetworkParams) : ℝ :=
  p.P_p * Complex.normSq p.g_e + p.σ_e_sq

/-- Definitional unfolding lemma for `CRNetworkParams.denomE`. -/
theorem denomE_def (p : CRNetworkParams) :
    p.denomE = p.P_p * Complex.normSq p.g_e + p.σ_e_sq := rfl

/-- Strict positivity of the interference-plus-noise denominator at SU-Rx. -/
theorem denomS_pos (p : CRNetworkParams) : 0 < p.denomS :=
  p.toRobust.denomS_pos

/-- Strict positivity of the interference-plus-noise denominator at EVE. -/
theorem denomE_pos (p : CRNetworkParams) : 0 < p.denomE :=
  p.toRobust.denomE_pos

/-- Effective channel gain-to-noise-plus-interference ratio at SU-Rx. -/
noncomputable def gainS (p : CRNetworkParams) : ℝ :=
  Complex.normSq p.h_s / p.denomS

/-- Definitional unfolding lemma for `CRNetworkParams.gainS`. -/
theorem gainS_def (p : CRNetworkParams) :
    p.gainS = Complex.normSq p.h_s / p.denomS := rfl

/-- Effective channel gain-to-noise-plus-interference ratio at EVE. -/
noncomputable def gainE (p : CRNetworkParams) : ℝ :=
  Complex.normSq p.h_e / p.denomE

/-- Definitional unfolding lemma for `CRNetworkParams.gainE`. -/
theorem gainE_def (p : CRNetworkParams) :
    p.gainE = Complex.normSq p.h_e / p.denomE := rfl

/-- Nonnegativity of the effective channel gain ratio at SU-Rx. -/
theorem gainS_nonneg (p : CRNetworkParams) : 0 ≤ p.gainS :=
  div_nonneg (Complex.normSq_nonneg p.h_s) p.denomS_pos.le

/-- Nonnegativity of the effective channel gain ratio at EVE. -/
theorem gainE_nonneg (p : CRNetworkParams) : 0 ≤ p.gainE :=
  div_nonneg (Complex.normSq_nonneg p.h_e) p.denomE_pos.le

/-- Instantaneous SINR at SU-Rx for secondary transmit power `P_s`. -/
noncomputable def sinrS (p : CRNetworkParams) (P_s : ℝ) : ℝ :=
  (P_s * Complex.normSq p.h_s) / p.denomS

/-- Definitional unfolding lemma for `CRNetworkParams.sinrS`. -/
theorem sinrS_def (p : CRNetworkParams) (P_s : ℝ) :
    p.sinrS P_s = (P_s * Complex.normSq p.h_s) / p.denomS := rfl

/-- Instantaneous SINR at EVE for secondary transmit power `P_s`. -/
noncomputable def sinrE (p : CRNetworkParams) (P_s : ℝ) : ℝ :=
  (P_s * Complex.normSq p.h_e) / p.denomE

/-- Definitional unfolding lemma for `CRNetworkParams.sinrE`. -/
theorem sinrE_def (p : CRNetworkParams) (P_s : ℝ) :
    p.sinrE P_s = (P_s * Complex.normSq p.h_e) / p.denomE := rfl

/-- Expresses the SU-Rx SINR as transmit power times effective gain `gainS`. -/
theorem sinrS_eq_mul_gainS (p : CRNetworkParams) (P_s : ℝ) : p.sinrS P_s = P_s * p.gainS :=
  mul_div_assoc P_s (Complex.normSq p.h_s) p.denomS

/-- Expresses the EVE SINR as transmit power times effective gain `gainE`. -/
theorem sinrE_eq_mul_gainE (p : CRNetworkParams) (P_s : ℝ) : p.sinrE P_s = P_s * p.gainE :=
  mul_div_assoc P_s (Complex.normSq p.h_e) p.denomE

private theorem sinrS_nonneg (p : CRNetworkParams) {P_s : ℝ} (hP : 0 ≤ P_s) : 0 ≤ p.sinrS P_s :=
  div_nonneg (mul_nonneg hP (Complex.normSq_nonneg p.h_s)) p.denomS_pos.le

private theorem sinrE_nonneg (p : CRNetworkParams) {P_s : ℝ} (hP : 0 ≤ P_s) : 0 ≤ p.sinrE P_s :=
  div_nonneg (mul_nonneg hP (Complex.normSq_nonneg p.h_e)) p.denomE_pos.le

/-- Interference leakage power from SU-Tx to PU-Rx. -/
def interferenceLeakage (p : CRNetworkParams) (P_s : ℝ) : ℝ :=
  P_s * Complex.normSq p.h_p

/-- Definitional unfolding lemma for `CRNetworkParams.interferenceLeakage`. -/
theorem interferenceLeakage_def (p : CRNetworkParams) (P_s : ℝ) :
    p.interferenceLeakage P_s = P_s * Complex.normSq p.h_p := rfl

/-- Achievable secrecy rate `[log_2(1 + sinrS P_s) - log_2(1 + sinrE P_s)]^+` at SU-Rx. -/
noncomputable def secrecyRate (p : CRNetworkParams) (P_s : ℝ) : ℝ :=
  max (Real.logb 2 (1 + p.sinrS P_s) - Real.logb 2 (1 + p.sinrE P_s)) 0

/-- Definitional unfolding lemma for `CRNetworkParams.secrecyRate`. -/
theorem secrecyRate_def (p : CRNetworkParams) (P_s : ℝ) :
    p.secrecyRate P_s =
      max (Real.logb 2 (1 + p.sinrS P_s) - Real.logb 2 (1 + p.sinrE P_s)) 0 := rfl

/-- Fractional SINR ratio `(1 + sinrS P_s) / (1 + sinrE P_s)` in the reformulated objective. -/
noncomputable def sinrRatio (p : CRNetworkParams) (P_s : ℝ) : ℝ :=
  (1 + p.sinrS P_s) / (1 + p.sinrE P_s)

/-- Definitional unfolding lemma for `CRNetworkParams.sinrRatio`. -/
theorem sinrRatio_def (p : CRNetworkParams) (P_s : ℝ) :
    p.sinrRatio P_s = (1 + p.sinrS P_s) / (1 + p.sinrE P_s) := rfl

/-- Feasible set of secondary transmit powers satisfying nonnegativity, maximum transmit power,
and primary interference leakage constraints. -/
def perfectFeasible (p : CRNetworkParams) : Set ℝ :=
  {P_s : ℝ | 0 ≤ P_s ∧ P_s ≤ p.P_t ∧ p.interferenceLeakage P_s ≤ p.q}

/-- Definitional unfolding lemma for `CRNetworkParams.perfectFeasible`. -/
theorem perfectFeasible_def (p : CRNetworkParams) :
    p.perfectFeasible = {P_s : ℝ | 0 ≤ P_s ∧ P_s ≤ p.P_t ∧ p.interferenceLeakage P_s ≤ p.q} :=
  rfl

/-- Membership characterization for `CRNetworkParams.perfectFeasible`. -/
@[simp, grind =]
theorem mem_perfectFeasible_iff (p : CRNetworkParams) (P_s : ℝ) :
    P_s ∈ p.perfectFeasible ↔ 0 ≤ P_s ∧ P_s ≤ p.P_t ∧ p.interferenceLeakage P_s ≤ p.q :=
  Iff.rfl

/-- Upper endpoint of the feasible transmit power interval under perfect CSI. -/
noncomputable def maxFeasiblePower (p : CRNetworkParams) : ℝ :=
  if p.h_p = 0 then p.P_t else min p.P_t (p.q / Complex.normSq p.h_p)

/-- Definitional unfolding lemma for `CRNetworkParams.maxFeasiblePower`. -/
theorem maxFeasiblePower_def (p : CRNetworkParams) :
    p.maxFeasiblePower = if p.h_p = 0 then p.P_t else min p.P_t (p.q / Complex.normSq p.h_p) :=
  rfl

/-- Nonnegativity of `maxFeasiblePower`. -/
theorem maxFeasiblePower_nonneg (p : CRNetworkParams) : 0 ≤ p.maxFeasiblePower := by
  rw [maxFeasiblePower_def]
  split_ifs
  · exact p.P_t_nonneg
  · exact le_min p.P_t_nonneg (div_nonneg p.q_nonneg (Complex.normSq_nonneg p.h_p))

/-- Characterization of the feasible power set `perfectFeasible` as `[0, maxFeasiblePower]`. -/
theorem perfectFeasible_eq_Icc (p : CRNetworkParams) :
    p.perfectFeasible = Set.Icc 0 p.maxFeasiblePower := by
  ext P_s
  rw [mem_perfectFeasible_iff, interferenceLeakage_def, maxFeasiblePower_def, Set.mem_Icc]
  split_ifs with hp
  · simp [hp, p.q_nonneg]
  · have hnorm : 0 < Complex.normSq p.h_p := Complex.normSq_pos.mpr hp
    rw [le_min_iff, ← le_div_iff₀ hnorm]

/-- Zero transmit power is always feasible under perfect CSI. -/
theorem zero_mem_perfectFeasible (p : CRNetworkParams) : (0 : ℝ) ∈ p.perfectFeasible := by
  rw [p.perfectFeasible_eq_Icc, Set.mem_Icc]
  exact ⟨le_rfl, p.maxFeasiblePower_nonneg⟩

/-- The maximum feasible transmit power `maxFeasiblePower` belongs to `perfectFeasible`. -/
theorem maxFeasiblePower_mem_perfectFeasible (p : CRNetworkParams) :
    p.maxFeasiblePower ∈ p.perfectFeasible := by
  rw [p.perfectFeasible_eq_Icc, Set.mem_Icc]
  exact ⟨p.maxFeasiblePower_nonneg, le_rfl⟩

/-- Positivity of `sinrRatio P_s` for nonnegative transmit power `P_s`. -/
theorem sinrRatio_pos_of_nonneg (p : CRNetworkParams) {P_s : ℝ} (hP : 0 ≤ P_s) :
    0 < p.sinrRatio P_s := by
  have hs : 0 ≤ p.sinrS P_s := p.sinrS_nonneg hP
  have he : 0 ≤ p.sinrE P_s := p.sinrE_nonneg hP
  rw [sinrRatio_def]
  positivity

/-- Expresses `secrecyRate P_s` as `log_2 (max (sinrRatio P_s) 1)` for `0 ≤ P_s`. -/
theorem secrecyRate_eq_logb_max_sinrRatio (p : CRNetworkParams) {P_s : ℝ} (hP : 0 ≤ P_s) :
    p.secrecyRate P_s = Real.logb 2 (max (p.sinrRatio P_s) 1) := by
  have hs : 0 < 1 + p.sinrS P_s := by linarith [p.sinrS_nonneg hP]
  have he : 0 < 1 + p.sinrE P_s := by linarith [p.sinrE_nonneg hP]
  have hr : 0 < p.sinrRatio P_s := p.sinrRatio_pos_of_nonneg hP
  have hb : (1 : ℝ) < 2 := by norm_num
  rw [secrecyRate_def, ← Real.logb_div hs.ne' he.ne', ← sinrRatio_def, ← Real.logb_one (b := 2)]
  rcases le_total (p.sinrRatio P_s) 1 with hle | hge
  · rw [max_eq_right hle, max_eq_right (Real.logb_le_logb_of_le hb hr hle)]
  · rw [max_eq_left hge, max_eq_left (Real.logb_le_logb_of_le hb zero_lt_one hge)]

/-- Monotonicity equivalence between `secrecyRate` and `sinrRatio` when `1 ≤ sinrRatio P₂`. -/
theorem secrecyRate_le_iff_of_one_le (p : CRNetworkParams) {P₁ P₂ : ℝ} (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂)
    (hr₂ : 1 ≤ p.sinrRatio P₂) :
    p.secrecyRate P₁ ≤ p.secrecyRate P₂ ↔ p.sinrRatio P₁ ≤ p.sinrRatio P₂ := by
  rw [p.secrecyRate_eq_logb_max_sinrRatio h₁, p.secrecyRate_eq_logb_max_sinrRatio h₂,
    max_eq_left hr₂, Real.logb_le_logb (by norm_num) (lt_max_of_lt_right zero_lt_one)
      (zero_lt_one.trans_le hr₂), max_le_iff, and_iff_left hr₂]

/-- Every global maximizer of `sinrRatio` on `perfectFeasible` also maximizes `secrecyRate`. -/
theorem isMaxOn_secrecyRate_of_isMaxOn_sinrRatio (p : CRNetworkParams) {P_star : ℝ}
    (hP : P_star ∈ p.perfectFeasible) (hmax : IsMaxOn p.sinrRatio p.perfectFeasible P_star) :
    IsMaxOn p.secrecyRate p.perfectFeasible P_star := by
  have hr₀ : p.sinrRatio 0 = 1 := by
    rw [sinrRatio_def, sinrS_def, sinrE_def]
    simp
  have hr_star : 1 ≤ p.sinrRatio P_star := by
    simpa [hr₀] using hmax p.zero_mem_perfectFeasible
  intro P_s hP_s
  exact (p.secrecyRate_le_iff_of_one_le hP_s.1 hP.1 hr_star).mpr (hmax hP_s)

/-- Whenever `gainE < gainS`, every global maximizer of `secrecyRate` on `perfectFeasible` also
maximizes `sinrRatio`. -/
theorem isMaxOn_sinrRatio_of_isMaxOn_secrecyRate (p : CRNetworkParams) (hgain : p.gainE < p.gainS)
    {P_star : ℝ} (hP : P_star ∈ p.perfectFeasible)
    (hmax : IsMaxOn p.secrecyRate p.perfectFeasible P_star) :
    IsMaxOn p.sinrRatio p.perfectFeasible P_star := by
  rcases p.maxFeasiblePower_nonneg.eq_or_lt with hzero | hpos
  · have hP0 : P_star = 0 := by
      rw [p.perfectFeasible_eq_Icc, ← hzero, Set.mem_Icc] at hP
      linarith
    intro P_s hP_s
    rw [p.perfectFeasible_eq_Icc, ← hzero, Set.mem_Icc] at hP_s
    have hPs0 : P_s = 0 := by linarith
    change p.sinrRatio P_s ≤ p.sinrRatio P_star
    rw [hP0, hPs0]
  · set P₀ : ℝ := p.maxFeasiblePower
    have hP₀_mem : P₀ ∈ p.perfectFeasible := p.maxFeasiblePower_mem_perfectFeasible
    have hsinr_lt : p.sinrE P₀ < p.sinrS P₀ := by
      rw [p.sinrE_eq_mul_gainE P₀, p.sinrS_eq_mul_gainS P₀]
      exact mul_lt_mul_of_pos_left hgain hpos
    have he_pos : 0 < 1 + p.sinrE P₀ := by linarith [p.sinrE_nonneg hpos.le]
    have hr₀ : 1 < p.sinrRatio P₀ := by
      rw [sinrRatio_def, one_lt_div he_pos]
      linarith
    have hrate₀ : 0 < p.secrecyRate P₀ := by
      rw [p.secrecyRate_eq_logb_max_sinrRatio hpos.le, max_eq_left hr₀.le]
      exact Real.logb_pos (by norm_num) hr₀
    have hrate_star : 0 < p.secrecyRate P_star := lt_of_lt_of_le hrate₀ (hmax hP₀_mem)
    rw [p.secrecyRate_eq_logb_max_sinrRatio hP.1,
      Real.logb_pos_iff (by norm_num) (lt_max_of_lt_right zero_lt_one), lt_max_iff] at hrate_star
    have hr_star : 1 ≤ p.sinrRatio P_star := by
      rcases hrate_star with h | h
      · exact h.le
      · exact absurd h (lt_irrefl 1)
    intro P_s hP_s
    exact (p.secrecyRate_le_iff_of_one_le hP_s.1 hP.1 hr_star).mp (hmax hP_s)

/-- Equivalence of global maximizers between `secrecyRate` and `sinrRatio` on `perfectFeasible`
whenever `gainE < gainS`. -/
theorem isMaxOn_secrecyRate_iff_isMaxOn_sinrRatio (p : CRNetworkParams) (hgain : p.gainE < p.gainS)
    {P_star : ℝ} (hP : P_star ∈ p.perfectFeasible) :
    IsMaxOn p.secrecyRate p.perfectFeasible P_star ↔
      IsMaxOn p.sinrRatio p.perfectFeasible P_star :=
  ⟨p.isMaxOn_sinrRatio_of_isMaxOn_secrecyRate hgain hP,
    p.isMaxOn_secrecyRate_of_isMaxOn_sinrRatio hP⟩

end CRNetworkParams

/-- Counterexample showing that the converse equivalence between secrecy-rate maximization and
fractional SINR-ratio maximization fails without `gainE < gainS`: when `gainS < gainE` and
`0 < maxFeasiblePower`, `secrecyRate` is identically `0` on `perfectFeasible`, so
`maxFeasiblePower` maximizes `secrecyRate` while strictly failing to maximize `sinrRatio`. -/
theorem eq7_eq8_reverse_counterexample :
    ∃ (p : CRNetworkParams),
      p.gainS < p.gainE ∧
      0 < p.maxFeasiblePower ∧
      p.maxFeasiblePower ∈ p.perfectFeasible ∧
      IsMaxOn p.secrecyRate p.perfectFeasible p.maxFeasiblePower ∧
      ¬ IsMaxOn p.sinrRatio p.perfectFeasible p.maxFeasiblePower := by
  let p : CRNetworkParams :=
    { g_p := 1
      g_s := 0
      g_e := 0
      h_p := 1
      h_s := 0
      h_e := 1
      P_p := 0
      σ_s_sq := 1
      σ_e_sq := 1
      q := 1
      P_t := 1
      P_p_nonneg := by norm_num
      σ_s_sq_pos := by norm_num
      σ_e_sq_pos := by norm_num
      q_nonneg := by norm_num
      P_t_nonneg := by norm_num }
  have hds : p.denomS = 1 := by simp [CRNetworkParams.denomS_def, p]
  have hde : p.denomE = 1 := by simp [CRNetworkParams.denomE_def, p]
  have hgs : p.gainS = 0 := by simp [CRNetworkParams.gainS_def, hds, p]
  have hge : p.gainE = 1 := by simp [CRNetworkParams.gainE_def, hde, p]
  have hmaxP : p.maxFeasiblePower = 1 := by
    rw [CRNetworkParams.maxFeasiblePower_def]
    simp [p]
  have hrate_zero : ∀ P_s : ℝ, 0 ≤ P_s → p.secrecyRate P_s = 0 := fun P_s hP ↦ by
    rw [CRNetworkParams.secrecyRate_def, CRNetworkParams.sinrS_eq_mul_gainS, hgs, mul_zero,
      add_zero, Real.logb_one, zero_sub,
      CRNetworkParams.sinrE_eq_mul_gainE, hge, mul_one]
    have hlog : 0 ≤ Real.logb 2 (1 + P_s) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    exact max_eq_right (by linarith)
  refine ⟨p, ?_, ?_, p.maxFeasiblePower_mem_perfectFeasible, ?_, ?_⟩
  · linarith
  · linarith
  · intro P_s hP_s
    change p.secrecyRate P_s ≤ p.secrecyRate p.maxFeasiblePower
    rw [hrate_zero P_s hP_s.1, hrate_zero p.maxFeasiblePower p.maxFeasiblePower_nonneg]
  · intro hmax
    have hle := hmax p.zero_mem_perfectFeasible
    change p.sinrRatio 0 ≤ p.sinrRatio p.maxFeasiblePower at hle
    rw [CRNetworkParams.sinrRatio_def, CRNetworkParams.sinrRatio_def,
      CRNetworkParams.sinrS_eq_mul_gainS, CRNetworkParams.sinrS_eq_mul_gainS,
      CRNetworkParams.sinrE_eq_mul_gainE, CRNetworkParams.sinrE_eq_mul_gainE,
      hgs, hge, hmaxP] at hle
    norm_num at hle

/-- Concrete `CRNetworkParams` witness with primary transmit power `P_p = 60`, noise variances
`σ_s² = σ_e² = 0.001`, interference tolerance `q = 6`, and maximum secondary power `P_t = 100`. -/
noncomputable def sectionVPerfectParams : CRNetworkParams where
  g_p := 1
  g_s := 1 / 2
  g_e := 1 / 2
  h_p := 1
  h_s := 1
  h_e := 1 / 2
  P_p := 60
  σ_s_sq := 1 / 1000
  σ_e_sq := 1 / 1000
  q := 6
  P_t := 100
  P_p_nonneg := by norm_num
  σ_s_sq_pos := by norm_num
  σ_e_sq_pos := by norm_num
  q_nonneg := by norm_num
  P_t_nonneg := by norm_num

/-- Definitional unfolding lemma for `sectionVPerfectParams`. -/
theorem sectionVPerfectParams_def :
    sectionVPerfectParams =
      { g_p := 1
        g_s := 1 / 2
        g_e := 1 / 2
        h_p := 1
        h_s := 1
        h_e := 1 / 2
        P_p := 60
        σ_s_sq := 1 / 1000
        σ_e_sq := 1 / 1000
        q := 6
        P_t := 100
        P_p_nonneg := by norm_num
        σ_s_sq_pos := by norm_num
        σ_e_sq_pos := by norm_num
        q_nonneg := by norm_num
        P_t_nonneg := by norm_num } := rfl

/-- Verifies that `sectionVPerfectParams` satisfies the positive-secrecy hypotheses
`gainE < gainS` and `0 < maxFeasiblePower`. -/
theorem sectionVPerfectParams_positive_secrecy :
    sectionVPerfectParams.gainE < sectionVPerfectParams.gainS ∧
      0 < sectionVPerfectParams.maxFeasiblePower := by
  rw [CRNetworkParams.gainE_def, CRNetworkParams.gainS_def, CRNetworkParams.denomE_def,
    CRNetworkParams.denomS_def, CRNetworkParams.maxFeasiblePower_def, sectionVPerfectParams_def]
  dsimp only
  norm_num

end Papers.arxiv_2101_01302
