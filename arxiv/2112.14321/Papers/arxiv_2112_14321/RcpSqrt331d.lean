module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos F. Borges,
   "A Correctly Rounded Newton Step for the Reciprocal Square Root",
   arXiv:2112.14321v1, https://arxiv.org/abs/2112.14321. Original paper copyright (c) 2021
   Carlos F. Borges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binary64
public import Papers.arxiv_2112_14321.NewtonFaithful

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IEEE-754 `Binary64` `RcpSqrt331d` and Algorithm 4 `RcpSqrt331dHalley` (`arXiv:2112.14321v1`)

Exact IEEE-754 `Binary64` formalization of Subsection 2.4
(`\subsection{Developing a fast square-root free variant}`, `lines 252–291`, Algorithm 4
) of Carlos F. Borges,
*A Correctly Rounded Newton Step for the Reciprocal Square Root* (`arXiv:2112.14321v1`):

- **`rcpSqrt331dInitial` and `rcpSqrt331d` (`lines 252–270`)**: formalizes Moroz et al.'s
  bit-level switching-magic-constant square-root-free reciprocal square root estimator on
  `FloatingPoint.Binary64`.
- **`rcpSqrt331dHalley` (Algorithm 4, `lines 274–287`)**: formalizes Borges's Algorithm 4
  replacement of the final Newton step with one IEEE-754 `Binary64` division and five FMA
  instructions.
- **Exact IEEE-754 `Binary64` verification (`line 291`)**:
  `rcpSqrt331dHalley_one_sub_two_unitRoundoff_eq` proves that on the normal `Binary64` input
  `x = Binary64.ofBits 0x3feffffffffffffe` (`x.toReal = 1 - 2 * binary64UnitRoundoff`),
  `rcpSqrt331dHalley x` outputs the exact correctly rounded `Binary64` reciprocal square root
  `Binary64.ofBits 0x3ff0000000000001` ($1 + 2\mathbf{u}$), whereas uncompensated `rcpSqrt331d x`
  outputs `Binary64.ofBits 0x3ff0000000000000` ($1.0$).

## Main declarations

- `Papers.arxiv_2112_14321.rcpSqrt331dInitial`,
  `Papers.arxiv_2112_14321.rcpSqrt331d`,
  `Papers.arxiv_2112_14321.rcpSqrt331dHalley`,
  `Papers.arxiv_2112_14321.rcpSqrt331dHalley_one_sub_two_unitRoundoff_eq`.

## Source correspondence

- `main.tex` (`arXiv:2112.14321v1`, Subsection 2.4,
  `lines 252–291`):
  - `RcpSqrt331d(x::Float64)` (`lines 252–270`): `rcpSqrt331dInitial`, `rcpSqrt331d`.
  - Algorithm 4 (`lines 274–287`): `rcpSqrt331dHalley`.
  - Exact double-precision test at $x = 1 - 2\mathbf{u}$ (`line 291`):
    `rcpSqrt331dHalley_one_sub_two_unitRoundoff_eq`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2112_14321

open FloatingPoint

/-! ### IEEE-754 `Binary64` `RcpSqrt331d` and `RcpSqrt331dHalley` -/

section RcpSqrt331dBinary64

/-- Initial square-root-free `RcpSqrt331d` estimate on IEEE-754 `Binary64` before the final
compensation step: inspects bit 52 (`i &&& 0x0010000000000000`) to choose between the magic
constants `0x5fdb3d14170034b6` and `0x5fe33d18a2b9ef5f`, subtracts `i >>> 1`, and performs two
FMA Newton-like refinements. -/
noncomputable def rcpSqrt331dInitial (x : Binary64) : Binary64 :=
  let i : Int64 := x.toInt64
  let k : Int64 := i &&& (0x0010000000000000 : Int64)
  let y1 : Binary64 :=
    if k != 0 then
      let i1 : Int64 := (0x5fdb3d14170034b6 : Int64) - (i >>> (1 : Int64))
      let y0 : Binary64 := Binary64.ofInt64 i1
      let c1 : Binary64 := Binary64.ofBits 0x4002a66503773f5e
      let c2 : Binary64 := Binary64.ofBits 0x3ff133178ba10840
      (c1.rnMul y0).rnMul (Binary64.rnFma x.neg (y0.rnMul y0) c2)
    else
      let i1 : Int64 := (0x5fe33d18a2b9ef5f : Int64) - (i >>> (1 : Int64))
      let y0 : Binary64 := Binary64.ofInt64 i1
      let c3 : Binary64 := Binary64.ofBits 0x3fea60016a83e45a
      let c4 : Binary64 := Binary64.ofBits 0x40013318b8ba43c1
      (c3.rnMul y0).rnMul (Binary64.rnFma x.neg (y0.rnMul y0) c4)
  let mxhalf : Binary64 := (Binary64.ofBits 0xbfe0000000000000).rnMul x
  let c5 : Binary64 := Binary64.ofBits 0x3ff8000000f01794
  y1.rnMul (Binary64.rnFma mxhalf (y1.rnMul y1) c5)

/-- Definitional expansion of `rcpSqrt331dInitial`. -/
theorem rcpSqrt331dInitial_def (x : Binary64) :
    rcpSqrt331dInitial x =
      let i : Int64 := x.toInt64
      let k : Int64 := i &&& (0x0010000000000000 : Int64)
      let y1 : Binary64 :=
        if k != 0 then
          let i1 : Int64 := (0x5fdb3d14170034b6 : Int64) - (i >>> (1 : Int64))
          let y0 : Binary64 := Binary64.ofInt64 i1
          let c1 : Binary64 := Binary64.ofBits 0x4002a66503773f5e
          let c2 : Binary64 := Binary64.ofBits 0x3ff133178ba10840
          (c1.rnMul y0).rnMul (Binary64.rnFma x.neg (y0.rnMul y0) c2)
        else
          let i1 : Int64 := (0x5fe33d18a2b9ef5f : Int64) - (i >>> (1 : Int64))
          let y0 : Binary64 := Binary64.ofInt64 i1
          let c3 : Binary64 := Binary64.ofBits 0x3fea60016a83e45a
          let c4 : Binary64 := Binary64.ofBits 0x40013318b8ba43c1
          (c3.rnMul y0).rnMul (Binary64.rnFma x.neg (y0.rnMul y0) c4)
      let mxhalf : Binary64 := (Binary64.ofBits 0xbfe0000000000000).rnMul x
      let c5 : Binary64 := Binary64.ofBits 0x3ff8000000f01794
      y1.rnMul (Binary64.rnFma mxhalf (y1.rnMul y1) c5) := by rfl

/-- Bitwise IEEE-754 `Binary64` square-root-free reciprocal square root `RcpSqrt331d`: appends a
standard two-FMA Newton step to `rcpSqrt331dInitial x`. -/
noncomputable def rcpSqrt331d (x : Binary64) : Binary64 :=
  let y : Binary64 := rcpSqrt331dInitial x
  let mxhalf : Binary64 := (Binary64.ofBits 0xbfe0000000000000).rnMul x
  let half : Binary64 := Binary64.ofBits 0x3fe0000000000000
  let r : Binary64 := Binary64.rnFma mxhalf (y.rnMul y) half
  Binary64.rnFma y r y

/-- Definitional expansion of `rcpSqrt331d`. -/
theorem rcpSqrt331d_def (x : Binary64) :
    rcpSqrt331d x =
      let y : Binary64 := rcpSqrt331dInitial x
      let mxhalf : Binary64 := (Binary64.ofBits 0xbfe0000000000000).rnMul x
      let half : Binary64 := Binary64.ofBits 0x3fe0000000000000
      let r : Binary64 := Binary64.rnFma mxhalf (y.rnMul y) half
      Binary64.rnFma y r y := by rfl

/-- Halley-compensated `RcpSqrt331dHalley`: replaces the final Newton step of `rcpSqrt331d` with
one division and five FMA steps implementing Halley compensation. -/
noncomputable def rcpSqrt331dHalley (x : Binary64) : Binary64 :=
  let y : Binary64 := rcpSqrt331dInitial x
  let mxhalf : Binary64 := (Binary64.ofBits 0xbfe0000000000000).rnMul x
  let one : Binary64 := Binary64.ofBits 0x3ff0000000000000
  let half : Binary64 := Binary64.ofBits 0x3fe0000000000000
  let threeHalves : Binary64 := Binary64.ofBits 0x3ff8000000000000
  let r : Binary64 := one.rnDiv x
  let sigma : Binary64 := Binary64.rnFma r mxhalf half
  let tau : Binary64 := Binary64.rnFma y y r.neg
  let nubar : Binary64 := Binary64.rnFma mxhalf tau sigma
  let nu : Binary64 := Binary64.rnFma (threeHalves.rnMul nubar) nubar nubar
  Binary64.rnFma y nu y

/-- Definitional expansion of `rcpSqrt331dHalley`. -/
theorem rcpSqrt331dHalley_def (x : Binary64) :
    rcpSqrt331dHalley x =
      let y : Binary64 := rcpSqrt331dInitial x
      let mxhalf : Binary64 := (Binary64.ofBits 0xbfe0000000000000).rnMul x
      let one : Binary64 := Binary64.ofBits 0x3ff0000000000000
      let half : Binary64 := Binary64.ofBits 0x3fe0000000000000
      let threeHalves : Binary64 := Binary64.ofBits 0x3ff8000000000000
      let r : Binary64 := one.rnDiv x
      let sigma : Binary64 := Binary64.rnFma r mxhalf half
      let tau : Binary64 := Binary64.rnFma y y r.neg
      let nubar : Binary64 := Binary64.rnFma mxhalf tau sigma
      let nu : Binary64 := Binary64.rnFma (threeHalves.rnMul nubar) nubar nubar
      Binary64.rnFma y nu y := by rfl

private lemma rnBinade53_eq_of_rat (q r : ℝ) (e m : ℤ)
    (h : (2 : ℝ) ^ e ≤ q ∧ q < (2 : ℝ) ^ (e + 1) ∧
      |q / (2 : ℝ) ^ (e - 52) - (m : ℝ)| < 1 / 2 ∧
      (m : ℝ) * (2 : ℝ) ^ (e - 52) = r) :
    rnBinade 53 q = r := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) h.1
  have hexp : binadeExponent q = e := by
    rw [binadeExponent_eq_iff hq_pos.ne', abs_of_pos hq_pos]; exact ⟨h.1, h.2.1⟩
  have hulp : binadeUlp 53 q = (2 : ℝ) ^ (e - 52) := by
    rw [binadeUlp_of_ne_zero 53 hq_pos.ne', hexp]; congr 1; omega
  rw [rnBinade_of_ne_zero 53 hq_pos.ne', hulp, roundEven_eq_of_abs_sub_lt_half h.2.2.1, h.2.2.2]

private lemma rnBinade53_neg_eq_of_rat (q r : ℝ) (e m : ℤ)
    (h : (2 : ℝ) ^ e ≤ -q ∧ -q < (2 : ℝ) ^ (e + 1) ∧
      |(-q) / (2 : ℝ) ^ (e - 52) - (m : ℝ)| < 1 / 2 ∧
      (m : ℝ) * (2 : ℝ) ^ (e - 52) = -r) :
    rnBinade 53 q = r := by
  have hpos := rnBinade53_eq_of_rat (-q) (-r) e m h
  rw [rnBinade_neg] at hpos
  linarith

private lemma binary64_rn_eq_ofBits (q : ℝ) (b : BitVec 64)
    (hb : b.toNat < 2 ^ 63) (hlo : 1 ≤ b.toNat / 2 ^ 52) (hhi : b.toNat / 2 ^ 52 < 2047)
    (hrn : rnBinade 53 q = (Binary64.ofBits b).toReal) :
    Binary64.rn q = Binary64.ofBits b := by
  have hpn0 := Binary64.isPosNormal_ofBits_ofNat_lt hb hlo hhi
  have hpn := hpn0
  have hbounds := Binary64.toReal_bounds_of_isPosNormal hpn0
  rw [Binary64.isPosNormal_iff, Binary64.isNormal_iff] at hpn
  have he_lo : (-1022 : ℤ) ≤ ((Binary64.ofBits b).biasedExp : ℤ) - 1023 := by
    have := hpn.2.1; omega
  have he_hi : ((Binary64.ofBits b).biasedExp : ℤ) - 1022 ≤ 1024 := by
    have := hpn.2.2; omega
  have hrange :
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |rnBinade 53 q| ∧ |rnBinade 53 q| < (2 : ℝ) ^ (1024 : ℤ) := by
    rw [hrn, abs_of_pos (lt_of_lt_of_le (by positivity) hbounds.1)]
    exact ⟨le_trans (zpow_le_zpow_right₀ (by norm_num) he_lo) hbounds.1,
      lt_of_lt_of_le hbounds.2 (zpow_le_zpow_right₀ (by norm_num) he_hi)⟩
  have hbridge := Binary64.toReal_rn_eq_rnBinade (Or.inr hrange)
  have hne : rnBinade 53 q ≠ 0 := by
    rw [hrn]; exact (lt_of_lt_of_le (by positivity) hbounds.1).ne'
  have hnorm := hbridge.2 hne
  have heq_real : (Binary64.rn q).toReal = (Binary64.ofBits b).toReal := hbridge.1.trans hrn
  have hsign_eq : (Binary64.rn q).sign = false := by
    by_contra hs
    have hst : (Binary64.rn q).sign = true := Bool.not_eq_false _ ▸ hs
    have hneg : (Binary64.rn q).toReal < 0 := by
      rw [Binary64.toReal_of_isNormal hnorm, hst]
      simp only [↓reduceIte]
      have hpos_prod :
          (0 : ℝ) <
            ((2 ^ 52 + (Binary64.rn q).mantissa : ℕ) : ℝ) *
              (2 : ℝ) ^ (((Binary64.rn q).biasedExp : ℤ) - 1075) := by positivity
      linarith
    linarith [lt_of_lt_of_le (by positivity) hbounds.1]
  have hexp_eq : (Binary64.rn q).biasedExp = (Binary64.ofBits b).biasedExp := by
    have h1 := Binary64.binadeExponent_toReal_of_isNormal hnorm
    have h2 := Binary64.binadeExponent_toReal_of_isNormal ((Binary64.isNormal_iff _).mpr hpn.2)
    rw [heq_real, h2] at h1; omega
  have hmant_eq : (Binary64.rn q).mantissa = (Binary64.ofBits b).mantissa := by
    have h1 :=
      Binary64.toReal_of_isPosNormal ((Binary64.isPosNormal_iff _).mpr ⟨hsign_eq, hnorm⟩)
    have h2 := Binary64.toReal_of_isPosNormal hpn0
    rw [heq_real, h2, hexp_eq] at h1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (((Binary64.ofBits b).biasedExp : ℤ) - 1075) := by
      positivity
    have hcast := mul_right_cancel₀ hpow.ne' h1
    have hnat : 2 ^ 52 + (Binary64.rn q).mantissa = 2 ^ 52 + (Binary64.ofBits b).mantissa := by
      exact_mod_cast hcast.symm
    omega
  ext1
  apply BitVec.eq_of_toNat_eq
  rw [Binary64.toNat_eq, Binary64.toNat_eq, hsign_eq, hpn.1, hexp_eq, hmant_eq]

private lemma binary64_rn_neg_eq_ofBits (q : ℝ) (b : BitVec 64)
    (hb : b.toNat < 2 ^ 63) (hlo : 1 ≤ b.toNat / 2 ^ 52) (hhi : b.toNat / 2 ^ 52 < 2047)
    (hrn : rnBinade 53 q = (Binary64.ofBits b).neg.toReal) :
    Binary64.rn q = (Binary64.ofBits b).neg := by
  have hpn := Binary64.isPosNormal_ofBits_ofNat_lt hb hlo hhi
  have hbounds := Binary64.toReal_bounds_of_isPosNormal hpn
  rw [Binary64.isPosNormal_iff, Binary64.isNormal_iff] at hpn
  have he_lo : (-1022 : ℤ) ≤ ((Binary64.ofBits b).biasedExp : ℤ) - 1023 := by
    have := hpn.2.1; omega
  have he_hi : ((Binary64.ofBits b).biasedExp : ℤ) - 1022 ≤ 1024 := by
    have := hpn.2.2; omega
  have hpos_val : 0 < (Binary64.ofBits b).toReal := lt_of_lt_of_le (by positivity) hbounds.1
  have habs_val : |rnBinade 53 q| = (Binary64.ofBits b).toReal := by
    rw [hrn, Binary64.toReal_neg, abs_neg, abs_of_pos hpos_val]
  have hrange :
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |rnBinade 53 q| ∧ |rnBinade 53 q| < (2 : ℝ) ^ (1024 : ℤ) := by
    rw [habs_val]
    exact ⟨le_trans (zpow_le_zpow_right₀ (by norm_num) he_lo) hbounds.1,
      lt_of_lt_of_le hbounds.2 (zpow_le_zpow_right₀ (by norm_num) he_hi)⟩
  have hbridge := Binary64.toReal_rn_eq_rnBinade (Or.inr hrange)
  have hne : rnBinade 53 q ≠ 0 := by rw [hrn, Binary64.toReal_neg]; linarith
  have hnorm := hbridge.2 hne
  have heq_real : (Binary64.rn q).toReal = (Binary64.ofBits b).neg.toReal := hbridge.1.trans hrn
  have hsign_eq : (Binary64.rn q).sign = true := by
    by_contra hs
    have hsf : (Binary64.rn q).sign = false := Bool.not_eq_true _ ▸ hs
    have hpos : 0 < (Binary64.rn q).toReal :=
      lt_of_lt_of_le (by positivity)
        (Binary64.toReal_bounds_of_isPosNormal ((Binary64.isPosNormal_iff _).mpr ⟨hsf, hnorm⟩)).1
    rw [heq_real, Binary64.toReal_neg] at hpos; linarith
  have hneg_norm : (Binary64.ofBits b).neg.isNormal :=
    (Binary64.isNormal_neg _).mpr ((Binary64.isNormal_iff _).mpr hpn.2)
  have hexp_eq : (Binary64.rn q).biasedExp = (Binary64.ofBits b).neg.biasedExp := by
    have h1 := Binary64.binadeExponent_toReal_of_isNormal hnorm
    have h2 := Binary64.binadeExponent_toReal_of_isNormal hneg_norm
    rw [heq_real, h2] at h1; omega
  have hmant_eq : (Binary64.rn q).mantissa = (Binary64.ofBits b).neg.mantissa := by
    have h1 := Binary64.toReal_of_isNormal hnorm
    have h2 := Binary64.toReal_of_isNormal hneg_norm
    rw [heq_real, h2, hexp_eq, hsign_eq, Binary64.sign_neg, hpn.1] at h1
    simp only [Bool.not_false, ↓reduceIte] at h1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (((Binary64.ofBits b).neg.biasedExp : ℤ) - 1075) := by
      positivity
    have hmul_eq := mul_right_cancel₀ hpow.ne' h1
    have hcast : ((2 ^ 52 + (Binary64.rn q).mantissa : ℕ) : ℝ) =
        ((2 ^ 52 + (Binary64.ofBits b).neg.mantissa : ℕ) : ℝ) := by linarith
    have hnat : 2 ^ 52 + (Binary64.rn q).mantissa =
        2 ^ 52 + (Binary64.ofBits b).neg.mantissa := by exact_mod_cast hcast
    omega
  ext1
  apply BitVec.eq_of_toNat_eq
  rw [Binary64.toNat_eq, Binary64.toNat_eq, hsign_eq, Binary64.sign_neg, hpn.1, hexp_eq,
    hmant_eq]
  rfl

private lemma toReal_ofBits_val (b : BitVec 64)
    (hb : b.toNat < 2 ^ 63) (hlo : 1 ≤ b.toNat / 2 ^ 52) (hhi : b.toNat / 2 ^ 52 < 2047) :
    (Binary64.ofBits b).toReal =
      ((2 ^ 52 + b.toNat % 2 ^ 52 : ℕ) : ℝ) *
        (2 : ℝ) ^ (((b.toNat / 2 ^ 52 : ℕ) : ℤ) - 1075) :=
  Binary64.toReal_ofBits_ofNat_lt hb hlo hhi

private lemma ofBits_neg_eq (b1 b2 : BitVec 64) (h : b1 = b2 ^^^ (1 <<< 63)) :
    Binary64.ofBits b1 = (Binary64.ofBits b2).neg := by
  ext1; simp [h]

/-- Exact IEEE-754 `Binary64` witness at `x = Binary64.ofBits 0x3feffffffffffffe`
(`x.toReal = 1 - 2 * binary64UnitRoundoff`): `rcpSqrt331dHalley x` produces the exact correctly
rounded `Binary64` reciprocal square root `Binary64.ofBits 0x3ff0000000000001`
(`1 + 2 * binary64UnitRoundoff`), whereas uncompensated `rcpSqrt331d x` outputs
`Binary64.ofBits 0x3ff0000000000000` (`1.0`). -/
theorem rcpSqrt331dHalley_one_sub_two_unitRoundoff_eq :
    let x : Binary64 := Binary64.ofBits 0x3feffffffffffffe
    x.isPosNormal ∧
      x.toReal = 1 - 2 * binary64UnitRoundoff ∧
      rcpSqrt331d x = Binary64.ofBits 0x3ff0000000000000 ∧
      rcpSqrt331dHalley x = Binary64.ofBits 0x3ff0000000000001 ∧
      (rcpSqrt331dHalley x).toReal = rnSqrt 53 (1 / x.toReal) := by
  intro x
  have hx_pn : x.isPosNormal :=
    Binary64.isPosNormal_ofBits_ofNat_lt (by decide) (by decide) (by decide)
  have hx_real : x.toReal = (2 ^ 53 - 2 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hx_u : x.toReal = 1 - 2 * binary64UnitRoundoff := by
    rw [hx_real, binary64UnitRoundoff_eq]; norm_num
  have hk_zero : (x.toInt64 &&& (0x0010000000000000 : Int64) != 0) = false := by
    dsimp only [x]; rw [Binary64.toInt64_def, Binary64.bits_ofBits]; decide
  have hy0_bits :
      Binary64.ofInt64 ((0x5fe33d18a2b9ef5f : Int64) - (x.toInt64 >>> (1 : Int64))) =
        Binary64.ofBits 0x3feb3d18a2b9ef60 := by
    ext1; dsimp only [x]
    simp only [Binary64.bits_ofInt64, Binary64.toInt64_def, Binary64.bits_ofBits]; decide
  set y0 : Binary64 := Binary64.ofBits 0x3feb3d18a2b9ef60
  set c3 : Binary64 := Binary64.ofBits 0x3fea60016a83e45a
  set c4 : Binary64 := Binary64.ofBits 0x40013318b8ba43c1
  set c5 : Binary64 := Binary64.ofBits 0x3ff8000000f01794
  set half : Binary64 := Binary64.ofBits 0x3fe0000000000000
  set mhalf : Binary64 := Binary64.ofBits 0xbfe0000000000000
  set one : Binary64 := Binary64.ofBits 0x3ff0000000000000
  set threeHalves : Binary64 := Binary64.ofBits 0x3ff8000000000000
  have hy0_r : y0.toReal = 7667000389791584 * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hc3_r : c3.toReal = 7423908592739418 * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hc4_r : c4.toReal = 4841255875527617 * (2 : ℝ) ^ (-51 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hc5_r : c5.toReal = 6755399456790420 * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hhalf_r : half.toReal = 1 / 2 := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hmhalf_r : mhalf.toReal = -1 / 2 := by
    have heq : mhalf = half.neg := ofBits_neg_eq _ _ (by decide)
    rw [heq, Binary64.toReal_neg, hhalf_r]; norm_num
  have hone_r : one.toReal = 1 := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have h32_r : threeHalves.toReal = 3 / 2 := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  set y0sq : Binary64 := Binary64.ofBits 0x3fe72f8e38992025
  have hy0sq_r : y0sq.toReal = 6526212345765925 * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hy0sq_eq : y0.rnMul y0 = y0sq := by
    rw [Binary64.rnMul_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hy0_r, hy0sq_r]
    exact rnBinade53_eq_of_rat _ _ (-1) 6526212345765925
      ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  set t1 : Binary64 := Binary64.ofBits 0x3ff6ce6a5527f770
  have ht1_r : t1.toReal = 6419405578172272 * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have ht1_eq : Binary64.rnFma x.neg y0sq c4 = t1 := by
    rw [Binary64.rnFma_def, Binary64.toReal_neg]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hx_real, hy0sq_r, hc4_r, ht1_r]
    exact rnBinade53_eq_of_rat _ _ 0 6419405578172272
      ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  set t2 : Binary64 := Binary64.ofBits 0x3fe6735c82b2ab7a
  have ht2_r : t2.toReal = 6319290654567290 * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have ht2_eq : c3.rnMul y0 = t2 := by
    rw [Binary64.rnMul_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hc3_r, hy0_r, ht2_r]
    exact rnBinade53_eq_of_rat _ _ (-1) 6319290654567290
      ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  set y1 : Binary64 := Binary64.ofBits 0x3ff00020d7451cf1
  have hy1_r : y1.toReal = 4503740677954801 * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hy1_eq : t2.rnMul t1 = y1 := by
    rw [Binary64.rnMul_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [ht2_r, ht1_r, hy1_r]
    exact rnBinade53_eq_of_rat _ _ 0 4503740677954801
      ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  set mxhalf : Binary64 := Binary64.ofBits 0xbfdffffffffffffe
  have hmx_r : mxhalf.toReal = -((2 ^ 53 - 2 : ℝ) * (2 : ℝ) ^ (-54 : ℤ)) := by
    have heq : mxhalf = (Binary64.ofBits 0x3fdffffffffffffe).neg := ofBits_neg_eq _ _ (by decide)
    rw [heq, Binary64.toReal_neg, toReal_ofBits_val _ (by decide) (by decide) (by decide)]
    norm_num
  have hmx_eq : mhalf.rnMul x = mxhalf := by
    have heq : mxhalf = (Binary64.ofBits 0x3fdffffffffffffe).neg := ofBits_neg_eq _ _ (by decide)
    rw [Binary64.rnMul_def, heq]
    refine binary64_rn_neg_eq_ofBits _ (b := (0x3fdffffffffffffe : BitVec 64))
      (by decide) (by decide) (by decide) ?_
    rw [hmhalf_r, hx_real, ← heq, hmx_r]
    exact rnBinade53_neg_eq_of_rat _ _ (-2) (2 ^ 53 - 2)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  set y1sq : Binary64 := Binary64.ofBits 0x3ff00041aecda247
  have hy1sq_r : y1sq.toReal = 4503881732956743 * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hy1sq_eq : y1.rnMul y1 = y1sq := by
    rw [Binary64.rnMul_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hy1_r, hy1sq_r]
    exact rnBinade53_eq_of_rat _ _ 0 4503881732956743
      ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  set t3 : Binary64 := Binary64.ofBits 0x3fefffbe53128ce2
  have ht3_r : t3.toReal = 9006917180624098 * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have ht3_eq : Binary64.rnFma mxhalf y1sq c5 = t3 := by
    rw [Binary64.rnFma_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hmx_r, hy1sq_r, hc5_r, ht3_r]
    exact rnBinade53_eq_of_rat _ _ (-1) 9006917180624098
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  set y2 : Binary64 := Binary64.ofBits 0x3ff00000008afca5
  have hy2_r : y2.toReal = 4503599636479141 * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hy2_eq : y1.rnMul t3 = y2 := by
    rw [Binary64.rnMul_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hy1_r, ht3_r, hy2_r]
    exact rnBinade53_eq_of_rat _ _ 0 4503599636479141
      ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  have hinit : rcpSqrt331dInitial x = y2 := by
    rw [rcpSqrt331dInitial]
    dsimp only
    rw [hk_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, hy0_bits, hy0sq_eq]
    rw [ht1_eq, ht2_eq, hy1_eq, hmx_eq, hy1sq_eq, ht3_eq, hy2_eq]
  set y2sq : Binary64 := Binary64.ofBits 0x3ff000000115f94a
  have hy2sq_r : y2sq.toReal = 4503599645587786 * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hy2sq_eq : y2.rnMul y2 = y2sq := by
    rw [Binary64.rnMul_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hy2_r, hy2sq_r]
    exact rnBinade53_eq_of_rat _ _ 0 4503599645587786
      ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  set rstd : Binary64 := Binary64.ofBits 0xbe215f948fffffff
  have hrstd_r : rstd.toReal = -(4890166279798783 * (2 : ℝ) ^ (-81 : ℤ)) := by
    have heq : rstd = (Binary64.ofBits 0x3e215f948fffffff).neg := ofBits_neg_eq _ _ (by decide)
    rw [heq, Binary64.toReal_neg, toReal_ofBits_val _ (by decide) (by decide) (by decide)]
    norm_num
  have hrstd_eq : Binary64.rnFma mxhalf y2sq half = rstd := by
    have heq : rstd = (Binary64.ofBits 0x3e215f948fffffff).neg := ofBits_neg_eq _ _ (by decide)
    rw [Binary64.rnFma_def, heq]
    refine binary64_rn_neg_eq_ofBits _ (b := (0x3e215f948fffffff : BitVec 64))
      (by decide) (by decide) (by decide) ?_
    rw [hmx_r, hy2sq_r, hhalf_r, ← heq, hrstd_r]
    exact rnBinade53_neg_eq_of_rat _ _ (-29) 4890166279798783
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hystd_eq : Binary64.rnFma y2 rstd y2 = one := by
    rw [Binary64.rnFma_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hy2_r, hrstd_r, hone_r]
    exact rnBinade53_eq_of_rat _ _ 0 (2 ^ 52)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hrcp_std : rcpSqrt331d x = Binary64.ofBits 0x3ff0000000000000 := by
    rw [rcpSqrt331d, hinit, hmx_eq, hy2sq_eq, hrstd_eq, hystd_eq]
  set r : Binary64 := Binary64.ofBits 0x3ff0000000000001
  have hr_r : r.toReal = (2 ^ 52 + 1 : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hr_eq : one.rnDiv x = r := by
    rw [Binary64.rnDiv_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hone_r, hx_real, hr_r]
    exact rnBinade53_eq_of_rat _ _ 0 (2 ^ 52 + 1)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  set sigma : Binary64 := Binary64.ofBits 0x3960000000000000
  have hsig_r : sigma.toReal = (2 : ℝ) ^ (-105 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have hsig_eq : Binary64.rnFma r mxhalf half = sigma := by
    rw [Binary64.rnFma_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hr_r, hmx_r, hhalf_r, hsig_r]
    exact rnBinade53_eq_of_rat _ _ (-105) (2 ^ 52)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  set tau : Binary64 := Binary64.ofBits 0x3e315f94904b755b
  have htau_r : tau.toReal = 4890166284744027 * (2 : ℝ) ^ (-80 : ℤ) := by
    rw [toReal_ofBits_val _ (by decide) (by decide) (by decide)]; norm_num
  have htau_eq : Binary64.rnFma y2 y2 r.neg = tau := by
    rw [Binary64.rnFma_def, Binary64.toReal_neg]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hy2_r, hr_r, htau_r]
    exact rnBinade53_eq_of_rat _ _ (-28) 4890166284744027
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  set nubar : Binary64 := Binary64.ofBits 0xbe215f94904b755a
  have hnubar_r : nubar.toReal = -(4890166284744026 * (2 : ℝ) ^ (-81 : ℤ)) := by
    have heq : nubar = (Binary64.ofBits 0x3e215f94904b755a).neg := ofBits_neg_eq _ _ (by decide)
    rw [heq, Binary64.toReal_neg, toReal_ofBits_val _ (by decide) (by decide) (by decide)]
    norm_num
  have hnubar_eq : Binary64.rnFma mxhalf tau sigma = nubar := by
    have heq : nubar = (Binary64.ofBits 0x3e215f94904b755a).neg := ofBits_neg_eq _ _ (by decide)
    rw [Binary64.rnFma_def, heq]
    refine binary64_rn_neg_eq_ofBits _ (b := (0x3e215f94904b755a : BitVec 64))
      (by decide) (by decide) (by decide) ?_
    rw [hmx_r, htau_r, hsig_r, ← heq, hnubar_r]
    exact rnBinade53_neg_eq_of_rat _ _ (-29) 4890166284744026
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  set t32n : Binary64 := Binary64.ofBits 0xbe2a0f5ed8713007
  have ht32n_r : t32n.toReal = -(7335249427116039 * (2 : ℝ) ^ (-81 : ℤ)) := by
    have heq : t32n = (Binary64.ofBits 0x3e2a0f5ed8713007).neg := ofBits_neg_eq _ _ (by decide)
    rw [heq, Binary64.toReal_neg, toReal_ofBits_val _ (by decide) (by decide) (by decide)]
    norm_num
  have ht32n_eq : threeHalves.rnMul nubar = t32n := by
    have heq : t32n = (Binary64.ofBits 0x3e2a0f5ed8713007).neg := ofBits_neg_eq _ _ (by decide)
    rw [Binary64.rnMul_def, heq]
    refine binary64_rn_neg_eq_ofBits _ (b := (0x3e2a0f5ed8713007 : BitVec 64))
      (by decide) (by decide) (by decide) ?_
    rw [h32_r, hnubar_r, ← heq, ht32n_r]
    exact rnBinade53_neg_eq_of_rat _ _ (-29) 7335249427116039
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  set nu : Binary64 := Binary64.ofBits 0xbe215f948f69154a
  have hnu_r : nu.toReal = -(4890166269908298 * (2 : ℝ) ^ (-81 : ℤ)) := by
    have heq : nu = (Binary64.ofBits 0x3e215f948f69154a).neg := ofBits_neg_eq _ _ (by decide)
    rw [heq, Binary64.toReal_neg, toReal_ofBits_val _ (by decide) (by decide) (by decide)]
    norm_num
  have hnu_eq : Binary64.rnFma t32n nubar nubar = nu := by
    have heq : nu = (Binary64.ofBits 0x3e215f948f69154a).neg := ofBits_neg_eq _ _ (by decide)
    rw [Binary64.rnFma_def, heq]
    refine binary64_rn_neg_eq_ofBits _ (b := (0x3e215f948f69154a : BitVec 64))
      (by decide) (by decide) (by decide) ?_
    rw [ht32n_r, hnubar_r, ← heq, hnu_r]
    exact rnBinade53_neg_eq_of_rat _ _ (-29) 4890166269908298
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hyhalley_eq : Binary64.rnFma y2 nu y2 = r := by
    rw [Binary64.rnFma_def]
    refine binary64_rn_eq_ofBits _ _ (by decide) (by decide) (by decide) ?_
    rw [hy2_r, hnu_r, hr_r]
    exact rnBinade53_eq_of_rat _ _ 0 (2 ^ 52 + 1)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hrcp_halley : rcpSqrt331dHalley x = Binary64.ofBits 0x3ff0000000000001 := by
    rw [rcpSqrt331dHalley]
    rw [hinit, hmx_eq, hr_eq, hsig_eq, htau_eq, hnubar_eq, ht32n_eq, hnu_eq, hyhalley_eq]
  have hcr := (trace_one_sub_two_u_unit (p := 53) (by omega)).2.2.2.2.2.2.2.2
  rw [← binary64UnitRoundoff_def, ← hx_u] at hcr
  have hcr_r : rnSqrt 53 (1 / x.toReal) = r.toReal := by
    rw [hcr, hr_r, binary64UnitRoundoff_eq]; norm_num
  exact ⟨hx_pn, hx_u, hrcp_std, hrcp_halley, by rw [hrcp_halley, hcr_r]⟩

end RcpSqrt331dBinary64

end Papers.arxiv_2112_14321
