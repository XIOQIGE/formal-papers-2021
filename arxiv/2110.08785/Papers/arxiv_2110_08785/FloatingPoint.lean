module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, "Correct Probabilistic
   Model Checking with Floating-Point Arithmetic", arXiv:2110.08785,
   https://arxiv.org/abs/2110.08785. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary IEEE 754 Floating-Point Arithmetic and Directed Rounding

Formalizes Section 3 (`sec:Floats`, `main.tex:416-486`) of Arnd Hartmanns,
"Correct Probabilistic Model Checking with Floating-Point Arithmetic" (`arXiv:2110.08785`).

## Main definitions

* `ExtVal`: extended rational values `{-∞} ∪ ℚ ∪ {+∞}` modelling finite floating-point numbers
  and IEEE 754 signed infinities.
* `FloatFormat`: binary floating-point format parameterized by significand precision `prec` and
  exponent bounds `[emin, emax]`, instantiated as `FloatFormat.binary32` (32-bit single),
  `FloatFormat.binary64` (64-bit double), and `FloatFormat.x87Extended` (80-bit extended)
  (`main.tex:422-423`).
* `RoundingMode`: the four IEEE 754 rounding modes (`rne`, `rtz`, `rtp`, `rtn`,
  `main.tex:428, 479-482`).
* `FloatFormat.roundDown`, `FloatFormat.roundUp`, `FloatFormat.roundNearestEven`,
  `FloatFormat.round`: exact IEEE 754 rounding operators.
* `FloatFormat.fpAdd`, `FloatFormat.fpSub`, `FloatFormat.fpMul`, `FloatFormat.fpDiv`,
  `FloatFormat.fpFMA`: rounded IEEE 754 operations (including AVX-512 fused multiply-add,
  `main.tex:513`).

## Main results

* `FloatFormat.no_representable_between`: adjacent representable grid spacing lemma.
* `FloatFormat.roundDown_le`, `FloatFormat.le_roundUp`, `FloatFormat.roundDown_mono`,
  `FloatFormat.roundUp_mono`: directed rounding soundness and monotonicity.
* `FloatFormat.round_error_le_gap`: single-operation rounding error bound (`main.tex:431`).
* `FloatFormat.half_isRepresentable`, `FloatFormat.seven_eighths_isRepresentable`,
  `FloatFormat.one_tenth_not_isRepresentable`: representability examples (`main.tex:426`).
* `FloatFormat.roundNearestEven_binary32_one_tenth`: single-precision rounding of `1/10` to
  `13421773 * 2^(-27)` (`main.tex:429-430`).
* `FloatFormat.roundNearestEven_binary64_half_add_1e18`,
  `FloatFormat.roundNearestEven_x87Extended_half_add_1e18`: rounding of `1/2 + 10^(-18)` in
  64-bit double and 80-bit extended precision (`main.tex:450, 473`).
-/

public section

namespace Papers.arxiv_2110_08785

/-- Extended rational values `{-∞} ∪ ℚ ∪ {+∞}` representing finite binary floating-point
values together with IEEE 754 infinities (`main.tex:399, 427`). -/
inductive ExtVal
  | negInf
  | fin (val : ℚ)
  | posInf
  deriving DecidableEq, Repr

namespace ExtVal

/-- Order-preserving bijection with `WithBot (WithTop ℚ)`. -/
def toWithBotTop : ExtVal → WithBot (WithTop ℚ)
  | .negInf => ⊥
  | .fin q => (q : WithTop ℚ)
  | .posInf => (⊤ : WithTop ℚ)

theorem toWithBotTop_injective : Function.Injective toWithBotTop := by
  intro a b h
  cases a <;> cases b <;> simp_all [toWithBotTop]

/-- Order relation on `ExtVal`: `-∞ < fin q < +∞`. -/
@[expose] def le (a b : ExtVal) : Prop :=
  a.toWithBotTop ≤ b.toWithBotTop

/-- Strict order on `ExtVal`. -/
@[expose] def lt (a b : ExtVal) : Prop :=
  a.toWithBotTop < b.toWithBotTop

instance : LE ExtVal := ⟨ExtVal.le⟩
instance : LT ExtVal := ⟨ExtVal.lt⟩

instance : DecidableRel (· ≤ · : ExtVal → ExtVal → Prop) := fun a b =>
  inferInstanceAs (Decidable (a.toWithBotTop ≤ b.toWithBotTop))

instance : DecidableRel (· < · : ExtVal → ExtVal → Prop) := fun a b =>
  inferInstanceAs (Decidable (a.toWithBotTop < b.toWithBotTop))

instance : LinearOrder ExtVal :=
  LinearOrder.lift' toWithBotTop toWithBotTop_injective

@[simp]
theorem negInf_le (x : ExtVal) : ExtVal.negInf ≤ x := by
  change ExtVal.negInf.toWithBotTop ≤ x.toWithBotTop
  simp [toWithBotTop]

@[simp]
theorem le_posInf (x : ExtVal) : x ≤ ExtVal.posInf := by
  change x.toWithBotTop ≤ ExtVal.posInf.toWithBotTop
  cases x <;> simp [toWithBotTop]

@[simp]
theorem fin_le_fin_iff (a b : ℚ) : ExtVal.fin a ≤ ExtVal.fin b ↔ a ≤ b := by
  change (ExtVal.fin a).toWithBotTop ≤ (ExtVal.fin b).toWithBotTop ↔ a ≤ b
  simp [toWithBotTop]

@[simp]
theorem fin_lt_fin_iff (a b : ℚ) : ExtVal.fin a < ExtVal.fin b ↔ a < b := by
  change (ExtVal.fin a).toWithBotTop < (ExtVal.fin b).toWithBotTop ↔ a < b
  simp [toWithBotTop]

@[simp]
theorem not_posInf_le_fin (a : ℚ) : ¬(ExtVal.posInf ≤ ExtVal.fin a) := by
  change ¬((ExtVal.posInf).toWithBotTop ≤ (ExtVal.fin a).toWithBotTop)
  simp [toWithBotTop]

@[simp]
theorem not_fin_le_negInf (a : ℚ) : ¬(ExtVal.fin a ≤ ExtVal.negInf) := by
  change ¬((ExtVal.fin a).toWithBotTop ≤ (ExtVal.negInf).toWithBotTop)
  simp [toWithBotTop]

@[simp]
theorem not_posInf_le_negInf : ¬(ExtVal.posInf ≤ ExtVal.negInf) := by
  change ¬((ExtVal.posInf).toWithBotTop ≤ (ExtVal.negInf).toWithBotTop)
  simp [toWithBotTop]

/-- Canonical embedding of `ExtVal` into `EReal`. -/
noncomputable def toEReal : ExtVal → EReal
  | .negInf => ⊥
  | .fin q => ((q : ℝ) : EReal)
  | .posInf => ⊤

@[simp] theorem toEReal_negInf : toEReal .negInf = ⊥ := (rfl)
@[simp] theorem toEReal_fin (q : ℚ) : toEReal (.fin q) = ((q : ℝ) : EReal) := (rfl)
@[simp] theorem toEReal_posInf : toEReal .posInf = ⊤ := (rfl)

theorem toEReal_le_iff {x y : ExtVal} : x.toEReal ≤ y.toEReal ↔ x ≤ y := by
  cases x <;> cases y <;> simp [toEReal]

theorem toEReal_lt_iff {x y : ExtVal} : x.toEReal < y.toEReal ↔ x < y := by
  rw [lt_iff_le_not_ge, toEReal_le_iff, toEReal_le_iff]
  exact lt_iff_le_not_ge.symm

@[gcongr]
theorem toEReal_mono {x y : ExtVal} (h : x ≤ y) : x.toEReal ≤ y.toEReal :=
  toEReal_le_iff.mpr h

end ExtVal

/-- The four IEEE 754 rounding modes (`main.tex:428, 479-482`). -/
inductive RoundingMode
  /-- Round to nearest, ties to even (default). -/
  | rne
  /-- Round towards zero (truncation). -/
  | rtz
  /-- Round towards `+∞` (always round up). -/
  | rtp
  /-- Round towards `-∞` (always round down). -/
  | rtn
  deriving DecidableEq, Repr

/-- Binary floating-point format parameterized by significand precision `prec` (total bits
including the implicit/explicit leading bit) and normal exponent range `[emin, emax]`
(`main.tex:420-424`). -/
@[ext]
structure FloatFormat where
  /-- Number of significand bits `p` (`24` for binary32, `53` for binary64, `64` for x87). -/
  prec : ℕ
  /-- Minimum normal unbiased exponent (`-126`, `-1022`, `-16382`). -/
  emin : ℤ
  /-- Maximum normal unbiased exponent (`127`, `1023`, `16383`). -/
  emax : ℤ
  /-- Precision is positive. -/
  prec_pos : 0 < prec
  /-- `0` is at least `emin` so `1` is representable. -/
  emin_le_zero : emin ≤ 0
  /-- `0` is at most `emax` so `1` is representable. -/
  zero_le_emax : 0 ≤ emax

namespace FloatFormat

/-- IEEE 754 32-bit single precision (`1` sign, `23` fraction + `1` implicit bit, `8` exponent
bits, `main.tex:423`). -/
def binary32 : FloatFormat where
  prec := 24
  emin := -126
  emax := 127
  prec_pos := by omega
  emin_le_zero := by omega
  zero_le_emax := by omega

/-- IEEE 754 64-bit double precision (`1` sign, `52` fraction + `1` implicit bit, `11` exponent
bits, `main.tex:422`). -/
def binary64 : FloatFormat where
  prec := 53
  emin := -1022
  emax := 1023
  prec_pos := by omega
  emin_le_zero := by omega
  zero_le_emax := by omega

/-- 80-bit x87 extended precision (`1` sign, `64` significand bits, `15` exponent bits,
`main.tex:423`). -/
def x87Extended : FloatFormat where
  prec := 64
  emin := -16382
  emax := 16383
  prec_pos := by omega
  emin_le_zero := by omega
  zero_le_emax := by omega

/-- Minimum scaled exponent `emin - (prec - 1)` (the subnormal quantum exponent). -/
@[expose] def minSubnormalExp (fmt : FloatFormat) : ℤ :=
  fmt.emin - ((fmt.prec - 1 : ℕ) : ℤ)

/-- Maximum scaled exponent `emax - (prec - 1)`. -/
@[expose] def maxScaledExp (fmt : FloatFormat) : ℤ :=
  fmt.emax - ((fmt.prec - 1 : ℕ) : ℤ)

theorem minSubnormalExp_le_maxScaledExp (fmt : FloatFormat) :
    fmt.minSubnormalExp ≤ fmt.maxScaledExp := by
  unfold minSubnormalExp maxScaledExp
  linarith [fmt.emin_le_zero, fmt.zero_le_emax]

@[simp] theorem binary32_prec : binary32.prec = 24 := (rfl)
@[simp] theorem binary32_emin : binary32.emin = -126 := (rfl)
@[simp] theorem binary32_emax : binary32.emax = 127 := (rfl)
@[simp] theorem binary32_minSubnormalExp : binary32.minSubnormalExp = -149 := (rfl)
@[simp] theorem binary32_maxScaledExp : binary32.maxScaledExp = 104 := (rfl)

@[simp] theorem binary64_prec : binary64.prec = 53 := (rfl)
@[simp] theorem binary64_emin : binary64.emin = -1022 := (rfl)
@[simp] theorem binary64_emax : binary64.emax = 1023 := (rfl)
@[simp] theorem binary64_minSubnormalExp : binary64.minSubnormalExp = -1074 := (rfl)
@[simp] theorem binary64_maxScaledExp : binary64.maxScaledExp = 971 := (rfl)

@[simp] theorem x87Extended_prec : x87Extended.prec = 64 := (rfl)
@[simp] theorem x87Extended_emin : x87Extended.emin = -16382 := (rfl)
@[simp] theorem x87Extended_emax : x87Extended.emax = 16383 := (rfl)
@[simp] theorem x87Extended_minSubnormalExp : x87Extended.minSubnormalExp = -16445 := (rfl)
@[simp] theorem x87Extended_maxScaledExp : x87Extended.maxScaledExp = 16320 := (rfl)

/-- Largest finite representable positive value `(2^prec - 1) * 2^(emax - prec + 1)`. -/
def maxFinite (fmt : FloatFormat) : ℚ :=
  ((2 ^ fmt.prec - 1 : ℕ) : ℚ) * (2 : ℚ) ^ fmt.maxScaledExp

/-- A rational number `x` is representable in `fmt` if `x = ±m * 2^e` with `0 ≤ m < 2^prec`
and `minSubnormalExp ≤ e ≤ maxScaledExp` (`main.tex:420-425`). -/
def IsRepresentable (fmt : FloatFormat) (x : ℚ) : Prop :=
  ∃ (s : Bool) (m : ℕ) (e : ℤ),
    m < 2 ^ fmt.prec ∧
    fmt.minSubnormalExp ≤ e ∧
    e ≤ fmt.maxScaledExp ∧
    x = (if s then -1 else 1) * (m : ℚ) * (2 : ℚ) ^ e

private theorem two_zpow_pos (e : ℤ) : (0 : ℚ) < (2 : ℚ) ^ e :=
  zpow_pos (by norm_num) e

theorem isRepresentable_of_nonneg (fmt : FloatFormat) {m : ℕ} {e : ℤ}
    (hm : m < 2 ^ fmt.prec) (he₁ : fmt.minSubnormalExp ≤ e) (he₂ : e ≤ fmt.maxScaledExp) :
    fmt.IsRepresentable ((m : ℚ) * (2 : ℚ) ^ e) :=
  ⟨false, m, e, hm, he₁, he₂, by simp⟩

theorem zero_isRepresentable (fmt : FloatFormat) : fmt.IsRepresentable 0 := by
  refine ⟨false, 0, fmt.minSubnormalExp, ?_, le_rfl, fmt.minSubnormalExp_le_maxScaledExp, ?_⟩
  · positivity
  · simp

theorem one_isRepresentable (fmt : FloatFormat) : fmt.IsRepresentable 1 := by
  refine ⟨false, 2 ^ (fmt.prec - 1), -((fmt.prec - 1 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · exact Nat.pow_lt_pow_right (by norm_num) (Nat.sub_lt fmt.prec_pos zero_lt_one)
  · unfold minSubnormalExp; linarith [fmt.emin_le_zero]
  · unfold maxScaledExp; linarith [fmt.zero_le_emax]
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg,
      zpow_natCast]
    have hpos : ((2 : ℚ) ^ (fmt.prec - 1)) ≠ 0 := by positivity
    exact (mul_inv_cancel₀ hpos).symm

theorem neg_isRepresentable (fmt : FloatFormat) {x : ℚ} (hx : fmt.IsRepresentable x) :
    fmt.IsRepresentable (-x) := by
  rcases hx with ⟨s, m, e, hm, he₁, he₂, rfl⟩
  refine ⟨!s, m, e, hm, he₁, he₂, ?_⟩
  cases s <;> simp

theorem abs_le_maxFinite_of_isRepresentable (fmt : FloatFormat) {x : ℚ}
    (hx : fmt.IsRepresentable x) : |x| ≤ fmt.maxFinite := by
  rcases hx with ⟨s, m, e, hm, _, he₂, rfl⟩
  have hpow : (2 : ℚ) ^ e ≤ (2 : ℚ) ^ fmt.maxScaledExp :=
    zpow_le_zpow_right₀ (by norm_num) he₂
  have hm_le : (m : ℚ) ≤ ((2 ^ fmt.prec - 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.le_sub_one_of_lt hm
  have hnonneg_pow : (0 : ℚ) ≤ (2 : ℚ) ^ e := (two_zpow_pos e).le
  have hm_nonneg : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have habs : |(if s then (-1 : ℚ) else 1) * (m : ℚ) * (2 : ℚ) ^ e| = (m : ℚ) * (2 : ℚ) ^ e := by
    cases s <;> simp [abs_mul, abs_of_nonneg hm_nonneg, abs_of_nonneg hnonneg_pow]
  rw [habs]
  unfold maxFinite
  exact mul_le_mul hm_le hpow hnonneg_pow (Nat.cast_nonneg _)

theorem maxFinite_isRepresentable (fmt : FloatFormat) : fmt.IsRepresentable fmt.maxFinite := by
  refine fmt.isRepresentable_of_nonneg ?_ fmt.minSubnormalExp_le_maxScaledExp le_rfl
  exact Nat.sub_lt (by positivity) zero_lt_one

/-- Finite set of all finite representable rationals in `fmt`. -/
def representableFinset (fmt : FloatFormat) : Finset ℚ :=
  ((Finset.univ : Finset Bool) ×ˢ
    (Finset.range (2 ^ fmt.prec) ×ˢ Finset.Icc fmt.minSubnormalExp fmt.maxScaledExp)).image
    (fun p => (if p.1 then (-1 : ℚ) else 1) * (p.2.1 : ℚ) * (2 : ℚ) ^ p.2.2)

@[simp]
theorem mem_representableFinset_iff (fmt : FloatFormat) (x : ℚ) :
    x ∈ fmt.representableFinset ↔ fmt.IsRepresentable x := by
  unfold representableFinset IsRepresentable
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and, Prod.exists]
  constructor
  · rintro ⟨s, m, e, ⟨hm, he₁, he₂⟩, rfl⟩
    exact ⟨s, m, e, hm, he₁, he₂, rfl⟩
  · rintro ⟨s, m, e, hm, he₁, he₂, rfl⟩
    exact ⟨s, m, e, ⟨hm, he₁, he₂⟩, rfl⟩

/-- Key grid-spacing lemma: no representable value lies strictly between `m * 2^e` and
`(m + 1) * 2^e` when `(m, e)` is in canonical normal or subnormal range. -/
theorem no_representable_between (fmt : FloatFormat) {m : ℕ} {e : ℤ}
    (hcanon : 2 ^ (fmt.prec - 1) ≤ m ∨ e = fmt.minSubnormalExp)
    {y : ℚ} (hy : fmt.IsRepresentable y) (hgt : (m : ℚ) * (2 : ℚ) ^ e < y) :
    ((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ e ≤ y := by
  rcases hy with ⟨s, m', e', hm', he'₁, _, rfl⟩
  have hme_nonneg : (0 : ℚ) ≤ (m : ℚ) * (2 : ℚ) ^ e :=
    mul_nonneg (Nat.cast_nonneg m) (two_zpow_pos e).le
  have hpos_rhs : (0 : ℚ) < (if s then (-1 : ℚ) else 1) * (m' : ℚ) * (2 : ℚ) ^ e' :=
    lt_of_le_of_lt hme_nonneg hgt
  cases s with
  | true =>
    have hle0 : (-1 : ℚ) * (m' : ℚ) * (2 : ℚ) ^ e' ≤ 0 := by
      have : (0 : ℚ) ≤ (m' : ℚ) * (2 : ℚ) ^ e' :=
        mul_nonneg (Nat.cast_nonneg m') (two_zpow_pos e').le
      linarith
    simp only [↓reduceIte] at hpos_rhs
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hgt ⊢
    by_cases hge : e ≤ e'
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hge)
      have he' : e' = e + (k : ℤ) := by linarith
      rw [he', zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, ← mul_assoc] at hgt ⊢
      have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ e := two_zpow_pos e
      have hm_lt : (m : ℚ) < (m' : ℚ) * (2 : ℚ) ^ k := by
        have h1 : (m : ℚ) * (2 : ℚ) ^ e < ((m' : ℚ) * (2 : ℚ) ^ k) * (2 : ℚ) ^ e := by
          linarith [mul_comm ((2 : ℚ) ^ e) ((2 : ℚ) ^ k)]
        exact lt_of_mul_lt_mul_right h1 hpow_pos.le
      have hm_lt_nat : m < m' * 2 ^ k := by exact_mod_cast hm_lt
      have hm_le_nat : m + 1 ≤ m' * 2 ^ k := hm_lt_nat
      have hm_le : ((m + 1 : ℕ) : ℚ) ≤ (m' : ℚ) * (2 : ℚ) ^ k := by exact_mod_cast hm_le_nat
      calc
        ((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ e ≤ ((m' : ℚ) * (2 : ℚ) ^ k) * (2 : ℚ) ^ e :=
          mul_le_mul_of_nonneg_right hm_le hpow_pos.le
        _ = (m' : ℚ) * (2 : ℚ) ^ e * (2 : ℚ) ^ k := by ring
    · push Not at hge
      rcases hcanon with hnorm | hsub
      · have he'_le : e' ≤ e - 1 := by omega
        have hpow_le : (2 : ℚ) ^ e' ≤ (2 : ℚ) ^ (e - 1) :=
          zpow_le_zpow_right₀ (by norm_num) he'_le
        have hm'_lt : (m' : ℚ) < (2 : ℚ) ^ fmt.prec := by exact_mod_cast hm'
        have h2pow : ((2 : ℚ) ^ fmt.prec) * (2 : ℚ) ^ (e - 1) =
            ((2 : ℚ) ^ (fmt.prec - 1)) * (2 : ℚ) ^ e := by
          have hp : (fmt.prec : ℤ) = ((fmt.prec - 1 : ℕ) : ℤ) + 1 := by
            have := fmt.prec_pos; omega
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
            ← zpow_add₀ (by norm_num)]
          congr 1
          omega
        have hnorm_q : ((2 : ℚ) ^ (fmt.prec - 1)) ≤ (m : ℚ) := by exact_mod_cast hnorm
        have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ e := two_zpow_pos e
        have hlt_bound : (m' : ℚ) * (2 : ℚ) ^ e' < (m : ℚ) * (2 : ℚ) ^ e := by
          calc
            (m' : ℚ) * (2 : ℚ) ^ e' ≤ (m' : ℚ) * (2 : ℚ) ^ (e - 1) :=
              mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg m')
            _ < ((2 : ℚ) ^ fmt.prec) * (2 : ℚ) ^ (e - 1) :=
              mul_lt_mul_of_pos_right hm'_lt (two_zpow_pos _)
            _ = ((2 : ℚ) ^ (fmt.prec - 1)) * (2 : ℚ) ^ e := h2pow
            _ ≤ (m : ℚ) * (2 : ℚ) ^ e := mul_le_mul_of_nonneg_right hnorm_q hpow_pos.le
        linarith
      · omega

/-- Directed rounding towards `-∞`: greatest representable value `≤ x` (or `-∞` on underflow
below `-maxFinite`). -/
def roundDown (fmt : FloatFormat) (x : ℚ) : ExtVal :=
  if h : (fmt.representableFinset.filter (fun y => y ≤ x)).Nonempty then
    .fin ((fmt.representableFinset.filter (fun y => y ≤ x)).max' h)
  else
    .negInf

/-- Directed rounding towards `+∞`: least representable value `≥ x` (or `+∞` on overflow
above `maxFinite`). -/
def roundUp (fmt : FloatFormat) (x : ℚ) : ExtVal :=
  if h : (fmt.representableFinset.filter (fun y => x ≤ y)).Nonempty then
    .fin ((fmt.representableFinset.filter (fun y => x ≤ y)).min' h)
  else
    .posInf

theorem roundDown_le (fmt : FloatFormat) (x : ℚ) : fmt.roundDown x ≤ .fin x := by
  let _ := fmt.prec; unfold roundDown
  split_ifs with h
  · have hmem := Finset.max'_mem _ h
    exact (ExtVal.fin_le_fin_iff _ _).mpr (Finset.mem_filter.mp hmem).2
  · exact ExtVal.negInf_le _

theorem le_roundUp (fmt : FloatFormat) (x : ℚ) : .fin x ≤ fmt.roundUp x := by
  let _ := fmt.prec; unfold roundUp
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    exact (ExtVal.fin_le_fin_iff _ _).mpr (Finset.mem_filter.mp hmem).2
  · exact ExtVal.le_posInf _

theorem roundDown_le_roundUp (fmt : FloatFormat) (x : ℚ) :
    fmt.roundDown x ≤ fmt.roundUp x :=
  le_trans (fmt.roundDown_le x) (fmt.le_roundUp x)

theorem isRepresentable_of_roundDown_eq_fin (fmt : FloatFormat) {x a : ℚ}
    (h : fmt.roundDown x = .fin a) : fmt.IsRepresentable a := by
  unfold roundDown at h
  split_ifs at h with hne
  injection h with ha
  subst ha
  exact (fmt.mem_representableFinset_iff _).mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1

theorem isRepresentable_of_roundUp_eq_fin (fmt : FloatFormat) {x b : ℚ}
    (h : fmt.roundUp x = .fin b) : fmt.IsRepresentable b := by
  unfold roundUp at h
  split_ifs at h with hne
  injection h with hb
  subst hb
  exact (fmt.mem_representableFinset_iff _).mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

theorem le_roundDown_of_isRepresentable (fmt : FloatFormat) {x a : ℚ}
    (ha : fmt.IsRepresentable a) (hax : a ≤ x) : .fin a ≤ fmt.roundDown x := by
  unfold roundDown
  have hmem : a ∈ fmt.representableFinset.filter (fun y => y ≤ x) :=
    Finset.mem_filter.mpr ⟨(fmt.mem_representableFinset_iff a).mpr ha, hax⟩
  have hne : (fmt.representableFinset.filter (fun y => y ≤ x)).Nonempty := ⟨a, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact (ExtVal.fin_le_fin_iff _ _).mpr (Finset.le_max' _ a hmem)

theorem roundUp_le_of_isRepresentable (fmt : FloatFormat) {x b : ℚ}
    (hb : fmt.IsRepresentable b) (hxb : x ≤ b) : fmt.roundUp x ≤ .fin b := by
  unfold roundUp
  have hmem : b ∈ fmt.representableFinset.filter (fun y => x ≤ y) :=
    Finset.mem_filter.mpr ⟨(fmt.mem_representableFinset_iff b).mpr hb, hxb⟩
  have hne : (fmt.representableFinset.filter (fun y => x ≤ y)).Nonempty := ⟨b, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact (ExtVal.fin_le_fin_iff _ _).mpr (Finset.min'_le _ b hmem)

theorem roundDown_eq_self (fmt : FloatFormat) {x : ℚ} (hx : fmt.IsRepresentable x) :
    fmt.roundDown x = .fin x :=
  le_antisymm (fmt.roundDown_le x) (fmt.le_roundDown_of_isRepresentable hx le_rfl)

theorem roundUp_eq_self (fmt : FloatFormat) {x : ℚ} (hx : fmt.IsRepresentable x) :
    fmt.roundUp x = .fin x :=
  le_antisymm (fmt.roundUp_le_of_isRepresentable hx le_rfl) (fmt.le_roundUp x)

@[gcongr]
theorem roundDown_mono (fmt : FloatFormat) {x y : ℚ} (hxy : x ≤ y) :
    fmt.roundDown x ≤ fmt.roundDown y := by
  cases hx : fmt.roundDown x with
  | negInf => exact ExtVal.negInf_le _
  | posInf =>
    have := fmt.roundDown_le x
    rw [hx] at this
    exact (ExtVal.not_posInf_le_fin x this).elim
  | fin a =>
    have ha : fmt.IsRepresentable a := fmt.isRepresentable_of_roundDown_eq_fin hx
    have hax : a ≤ x := by
      have := fmt.roundDown_le x
      rwa [hx, ExtVal.fin_le_fin_iff] at this
    exact fmt.le_roundDown_of_isRepresentable ha (le_trans hax hxy)

@[gcongr]
theorem roundUp_mono (fmt : FloatFormat) {x y : ℚ} (hxy : x ≤ y) :
    fmt.roundUp x ≤ fmt.roundUp y := by
  cases hy : fmt.roundUp y with
  | posInf => exact ExtVal.le_posInf _
  | negInf =>
    have := fmt.le_roundUp y
    rw [hy] at this
    exact (ExtVal.not_fin_le_negInf y this).elim
  | fin b =>
    have hb : fmt.IsRepresentable b := fmt.isRepresentable_of_roundUp_eq_fin hy
    have hyb : y ≤ b := by
      have := fmt.le_roundUp y
      rwa [hy, ExtVal.fin_le_fin_iff] at this
    exact fmt.roundUp_le_of_isRepresentable hb (le_trans hxy hyb)

/-- Exact characterization of `roundDown fmt x = .fin a`. -/
theorem roundDown_eq_fin_iff (fmt : FloatFormat) {x a : ℚ} :
    fmt.roundDown x = .fin a ↔
      fmt.IsRepresentable a ∧ a ≤ x ∧ ∀ y, fmt.IsRepresentable y → y ≤ x → y ≤ a := by
  constructor
  · intro h
    refine ⟨fmt.isRepresentable_of_roundDown_eq_fin h, ?_, ?_⟩
    · have := fmt.roundDown_le x
      rwa [h, ExtVal.fin_le_fin_iff] at this
    · intro y hy hyx
      have := fmt.le_roundDown_of_isRepresentable hy hyx
      rwa [h, ExtVal.fin_le_fin_iff] at this
  · rintro ⟨ha, hax, hmax⟩
    apply le_antisymm
    · cases hr : fmt.roundDown x with
      | negInf => exact ExtVal.negInf_le _
      | posInf =>
        have := fmt.roundDown_le x
        rw [hr] at this
        exact (ExtVal.not_posInf_le_fin x this).elim
      | fin y =>
        have hy := fmt.isRepresentable_of_roundDown_eq_fin hr
        have hyx : y ≤ x := by
          have := fmt.roundDown_le x
          rwa [hr, ExtVal.fin_le_fin_iff] at this
        exact (ExtVal.fin_le_fin_iff _ _).mpr (hmax y hy hyx)
    · exact fmt.le_roundDown_of_isRepresentable ha hax

/-- Exact characterization of `roundUp fmt x = .fin b`. -/
theorem roundUp_eq_fin_iff (fmt : FloatFormat) {x b : ℚ} :
    fmt.roundUp x = .fin b ↔
      fmt.IsRepresentable b ∧ x ≤ b ∧ ∀ y, fmt.IsRepresentable y → x ≤ y → b ≤ y := by
  constructor
  · intro h
    refine ⟨fmt.isRepresentable_of_roundUp_eq_fin h, ?_, ?_⟩
    · have := fmt.le_roundUp x
      rwa [h, ExtVal.fin_le_fin_iff] at this
    · intro y hy hxy
      have := fmt.roundUp_le_of_isRepresentable hy hxy
      rwa [h, ExtVal.fin_le_fin_iff] at this
  · rintro ⟨hb, hxb, hmin⟩
    apply le_antisymm
    · exact fmt.roundUp_le_of_isRepresentable hb hxb
    · cases hr : fmt.roundUp x with
      | posInf => exact ExtVal.le_posInf _
      | negInf =>
        have := fmt.le_roundUp x
        rw [hr] at this
        exact (ExtVal.not_fin_le_negInf x this).elim
      | fin y =>
        have hy := fmt.isRepresentable_of_roundUp_eq_fin hr
        have hxy : x ≤ y := by
          have := fmt.le_roundUp x
          rwa [hr, ExtVal.fin_le_fin_iff] at this
        exact (ExtVal.fin_le_fin_iff _ _).mpr (hmin y hy hxy)

/-- Grid-bracketing theorem for `roundDown`. -/
theorem roundDown_of_grid (fmt : FloatFormat) {m : ℕ} {e : ℤ} {x : ℚ}
    (hm : m < 2 ^ fmt.prec) (he₁ : fmt.minSubnormalExp ≤ e) (he₂ : e ≤ fmt.maxScaledExp)
    (hcanon : 2 ^ (fmt.prec - 1) ≤ m ∨ e = fmt.minSubnormalExp)
    (hle : (m : ℚ) * (2 : ℚ) ^ e ≤ x) (hlt : x < ((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ e) :
    fmt.roundDown x = .fin ((m : ℚ) * (2 : ℚ) ^ e) := by
  rw [roundDown_eq_fin_iff]
  refine ⟨fmt.isRepresentable_of_nonneg hm he₁ he₂, hle, fun y hy hyx => ?_⟩
  by_contra hnot
  push Not at hnot
  have hge := fmt.no_representable_between hcanon hy hnot
  linarith

/-- Grid-bracketing theorem for `roundUp`. -/
theorem roundUp_of_grid (fmt : FloatFormat) {m : ℕ} {e : ℤ} {x : ℚ}
    (hm : m + 1 < 2 ^ fmt.prec) (he₁ : fmt.minSubnormalExp ≤ e) (he₂ : e ≤ fmt.maxScaledExp)
    (hcanon : 2 ^ (fmt.prec - 1) ≤ m ∨ e = fmt.minSubnormalExp)
    (hgt : (m : ℚ) * (2 : ℚ) ^ e < x) (hle : x ≤ ((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ e) :
    fmt.roundUp x = .fin (((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ e) := by
  rw [roundUp_eq_fin_iff]
  refine ⟨fmt.isRepresentable_of_nonneg hm he₁ he₂, hle, fun y hy hxy => ?_⟩
  exact fmt.no_representable_between hcanon hy (lt_of_lt_of_le hgt hxy)

/-- Predicate stating that `x` has an even canonical significand in `fmt` (for IEEE 754
ties-to-even tie-breaking). -/
def HasEvenSignificand (fmt : FloatFormat) (x : ℚ) : Prop :=
  ∃ (s : Bool) (m : ℕ) (e : ℤ),
    Even m ∧ m < 2 ^ fmt.prec ∧ fmt.minSubnormalExp ≤ e ∧ e ≤ fmt.maxScaledExp ∧
    (2 ^ (fmt.prec - 1) ≤ m ∨ e = fmt.minSubnormalExp) ∧
    x = (if s then -1 else 1) * (m : ℚ) * (2 : ℚ) ^ e

/-- Round towards zero (truncation, `main.tex:480`). -/
def roundZero (fmt : FloatFormat) (x : ℚ) : ExtVal :=
  if 0 ≤ x then fmt.roundDown x else fmt.roundUp x

/-- Round to nearest, ties to even (IEEE 754 default, `main.tex:428`). -/
noncomputable def roundNearestEven (fmt : FloatFormat) (x : ℚ) : ExtVal := by
  classical
  exact match fmt.roundDown x, fmt.roundUp x with
  | .fin a, .fin b =>
    if x - a < b - x then .fin a
    else if b - x < x - a then .fin b
    else if fmt.HasEvenSignificand a then .fin a else .fin b
  | .negInf, _ =>
    if x ≤ -(fmt.maxFinite + (2 : ℚ) ^ (fmt.maxScaledExp - 1)) then .negInf
    else .fin (-fmt.maxFinite)
  | _, .posInf =>
    if fmt.maxFinite + (2 : ℚ) ^ (fmt.maxScaledExp - 1) ≤ x then .posInf
    else .fin fmt.maxFinite
  | .posInf, _ => .posInf
  | _, .negInf => .negInf

/-- General IEEE 754 rounding operator parameterized by `RoundingMode`. -/
noncomputable def round (fmt : FloatFormat) (rm : RoundingMode) (x : ℚ) : ExtVal :=
  match rm with
  | .rne => fmt.roundNearestEven x
  | .rtz => fmt.roundZero x
  | .rtp => fmt.roundUp x
  | .rtn => fmt.roundDown x

@[simp] theorem round_rtn (fmt : FloatFormat) (x : ℚ) :
    fmt.round .rtn x = fmt.roundDown x := by rfl
@[simp] theorem round_rtp (fmt : FloatFormat) (x : ℚ) :
    fmt.round .rtp x = fmt.roundUp x := by rfl
@[simp] theorem round_rtz (fmt : FloatFormat) (x : ℚ) :
    fmt.round .rtz x = fmt.roundZero x := by rfl
@[simp] theorem round_rne (fmt : FloatFormat) (x : ℚ) :
    fmt.round .rne x = fmt.roundNearestEven x := by rfl

theorem roundNearestEven_eq_of_lt_left (fmt : FloatFormat) {x a b : ℚ}
    (hd : fmt.roundDown x = .fin a) (hu : fmt.roundUp x = .fin b)
    (hlt : x - a < b - x) : fmt.roundNearestEven x = .fin a := by
  let _ := fmt.prec; unfold roundNearestEven
  rw [hd, hu]
  simp [hlt]

theorem roundNearestEven_eq_of_lt_right (fmt : FloatFormat) {x a b : ℚ}
    (hd : fmt.roundDown x = .fin a) (hu : fmt.roundUp x = .fin b)
    (hlt : b - x < x - a) : fmt.roundNearestEven x = .fin b := by
  let _ := fmt.prec; unfold roundNearestEven
  rw [hd, hu]
  have hnot : ¬(x - a < b - x) := not_lt.mpr hlt.le
  simp [hnot, hlt]

theorem roundNearestEven_eq_self (fmt : FloatFormat) {x : ℚ} (hx : fmt.IsRepresentable x) :
    fmt.roundNearestEven x = .fin x := by
  unfold roundNearestEven
  rw [fmt.roundDown_eq_self hx, fmt.roundUp_eq_self hx]
  simp

/-- `roundDown x ≤ roundNearestEven x` for every rational `x`. -/
theorem roundDown_le_roundNearestEven (fmt : FloatFormat) (x : ℚ) :
    fmt.roundDown x ≤ fmt.roundNearestEven x := by
  classical
  unfold roundNearestEven
  cases hd : fmt.roundDown x with
  | negInf => exact ExtVal.negInf_le _
  | posInf =>
    have := fmt.roundDown_le x
    rw [hd] at this
    exact (ExtVal.not_posInf_le_fin x this).elim
  | fin a =>
    cases hu : fmt.roundUp x with
    | negInf =>
      have := fmt.le_roundUp x
      rw [hu] at this
      exact (ExtVal.not_fin_le_negInf x this).elim
    | posInf =>
      have ha : a ≤ fmt.maxFinite := by
        have := fmt.isRepresentable_of_roundDown_eq_fin hd
        exact (abs_le.mp (fmt.abs_le_maxFinite_of_isRepresentable this)).2
      dsimp only
      split_ifs
      · exact ExtVal.le_posInf _
      · exact (ExtVal.fin_le_fin_iff _ _).mpr ha
    | fin b =>
      have hab : a ≤ b := by
        have h1 := fmt.roundDown_le x
        have h2 := fmt.le_roundUp x
        rw [hd, ExtVal.fin_le_fin_iff] at h1
        rw [hu, ExtVal.fin_le_fin_iff] at h2
        exact le_trans h1 h2
      dsimp only
      split_ifs <;> simp [ExtVal.fin_le_fin_iff, hab]

/-- `roundNearestEven x ≤ roundUp x` for every rational `x`. -/
theorem roundNearestEven_le_roundUp (fmt : FloatFormat) (x : ℚ) :
    fmt.roundNearestEven x ≤ fmt.roundUp x := by
  classical
  unfold roundNearestEven
  cases hu : fmt.roundUp x with
  | posInf => exact ExtVal.le_posInf _
  | negInf =>
    have := fmt.le_roundUp x
    rw [hu] at this
    exact (ExtVal.not_fin_le_negInf x this).elim
  | fin b =>
    cases hd : fmt.roundDown x with
    | posInf =>
      have := fmt.roundDown_le x
      rw [hd] at this
      exact (ExtVal.not_posInf_le_fin x this).elim
    | negInf =>
      have hb : -fmt.maxFinite ≤ b := by
        have := fmt.isRepresentable_of_roundUp_eq_fin hu
        exact (abs_le.mp (fmt.abs_le_maxFinite_of_isRepresentable this)).1
      dsimp only
      split_ifs
      · exact ExtVal.negInf_le _
      · exact (ExtVal.fin_le_fin_iff _ _).mpr hb
    | fin a =>
      have hab : a ≤ b := by
        have h1 := fmt.roundDown_le x
        have h2 := fmt.le_roundUp x
        rw [hd, ExtVal.fin_le_fin_iff] at h1
        rw [hu, ExtVal.fin_le_fin_iff] at h2
        exact le_trans h1 h2
      dsimp only
      split_ifs <;> simp [ExtVal.fin_le_fin_iff, hab]

/-- Single-operation rounding error bound (`main.tex:431`): for any `x` with finite bracketing
`roundDown x = .fin a` and `roundUp x = .fin b`, any rounding mode `rm` returns a representable
value within distance `b - a` of `x`. -/
theorem round_error_le_gap (fmt : FloatFormat) (rm : RoundingMode) {x a b : ℚ}
    (hd : fmt.roundDown x = .fin a) (hu : fmt.roundUp x = .fin b) :
    ∃ r : ℚ, fmt.round rm x = .fin r ∧ fmt.IsRepresentable r ∧ |r - x| ≤ b - a := by
  have hax : a ≤ x := by
    have := fmt.roundDown_le x; rwa [hd, ExtVal.fin_le_fin_iff] at this
  have hxb : x ≤ b := by
    have := fmt.le_roundUp x; rwa [hu, ExtVal.fin_le_fin_iff] at this
  have ha := fmt.isRepresentable_of_roundDown_eq_fin hd
  have hb := fmt.isRepresentable_of_roundUp_eq_fin hu
  have hba_a : |a - x| ≤ b - a := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hba_b : |b - x| ≤ b - a := by
    rw [abs_of_nonneg (by linarith)]; linarith
  cases rm with
  | rtn => exact ⟨a, hd, ha, hba_a⟩
  | rtp => exact ⟨b, hu, hb, hba_b⟩
  | rtz =>
    unfold round roundZero
    split_ifs
    · exact ⟨a, hd, ha, hba_a⟩
    · exact ⟨b, hu, hb, hba_b⟩
  | rne =>
    classical
    dsimp only [round]
    unfold roundNearestEven
    rw [hd, hu]
    dsimp only
    split_ifs
    · exact ⟨a, rfl, ha, hba_a⟩
    · exact ⟨b, rfl, hb, hba_b⟩
    · exact ⟨a, rfl, ha, hba_a⟩
    · exact ⟨b, rfl, hb, hba_b⟩

/-- Unit-interval closure: rounding any `x ∈ [0, 1]` down stays finite and representable in
`[0, x] ⊆ [0, 1]`. -/
theorem roundDown_unit_interval (fmt : FloatFormat) {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    ∃ a : ℚ, fmt.roundDown x = .fin a ∧ fmt.IsRepresentable a ∧ 0 ≤ a ∧ a ≤ x ∧ a ≤ 1 := by
  have h0 : .fin 0 ≤ fmt.roundDown x :=
    fmt.le_roundDown_of_isRepresentable fmt.zero_isRepresentable hx₀
  have h1 : fmt.roundDown x ≤ .fin x := fmt.roundDown_le x
  cases hr : fmt.roundDown x with
  | negInf => rw [hr] at h0; exact (ExtVal.not_fin_le_negInf _ h0).elim
  | posInf => rw [hr] at h1; exact (ExtVal.not_posInf_le_fin _ h1).elim
  | fin a =>
    rw [hr, ExtVal.fin_le_fin_iff] at h0 h1
    exact ⟨a, rfl, fmt.isRepresentable_of_roundDown_eq_fin hr, h0, h1, le_trans h1 hx₁⟩

/-- Unit-interval closure: rounding any `x ∈ [0, 1]` up stays finite and representable in
`[x, 1] ⊆ [0, 1]`. -/
theorem roundUp_unit_interval (fmt : FloatFormat) {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    ∃ b : ℚ, fmt.roundUp x = .fin b ∧ fmt.IsRepresentable b ∧ 0 ≤ b ∧ x ≤ b ∧ b ≤ 1 := by
  have h0 : .fin x ≤ fmt.roundUp x := fmt.le_roundUp x
  have h1 : fmt.roundUp x ≤ .fin 1 :=
    fmt.roundUp_le_of_isRepresentable fmt.one_isRepresentable hx₁
  cases hr : fmt.roundUp x with
  | negInf => rw [hr] at h0; exact (ExtVal.not_fin_le_negInf _ h0).elim
  | posInf => rw [hr] at h1; exact (ExtVal.not_posInf_le_fin _ h1).elim
  | fin b =>
    rw [hr, ExtVal.fin_le_fin_iff] at h0 h1
    exact ⟨b, rfl, fmt.isRepresentable_of_roundUp_eq_fin hr, le_trans hx₀ h0, h0, h1⟩

/-- IEEE 754 rounded addition (`main.tex:427`). -/
noncomputable def fpAdd (fmt : FloatFormat) (rm : RoundingMode) : ExtVal → ExtVal → ExtVal
  | .fin a, .fin b => fmt.round rm (a + b)
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf

/-- IEEE 754 rounded subtraction (`main.tex:427, 550`). -/
noncomputable def fpSub (fmt : FloatFormat) (rm : RoundingMode) : ExtVal → ExtVal → ExtVal
  | .fin a, .fin b => fmt.round rm (a - b)
  | .posInf, _ => .posInf
  | _, .negInf => .posInf
  | .negInf, _ => .negInf
  | _, .posInf => .negInf

/-- IEEE 754 rounded multiplication (`main.tex:427`). -/
noncomputable def fpMul (fmt : FloatFormat) (rm : RoundingMode) : ExtVal → ExtVal → ExtVal
  | .fin a, .fin b => fmt.round rm (a * b)
  | .posInf, .fin b => if 0 < b then .posInf else if b < 0 then .negInf else .fin 0
  | .fin a, .posInf => if 0 < a then .posInf else if a < 0 then .negInf else .fin 0
  | .negInf, .fin b => if 0 < b then .negInf else if b < 0 then .posInf else .fin 0
  | .fin a, .negInf => if 0 < a then .negInf else if a < 0 then .posInf else .fin 0
  | .posInf, .posInf => .posInf
  | .negInf, .negInf => .posInf
  | .posInf, .negInf => .negInf
  | .negInf, .posInf => .negInf

/-- IEEE 754 rounded division, with positive division by zero yielding `+∞`
(`main.tex:399, 550, 556-557`). -/
noncomputable def fpDiv (fmt : FloatFormat) (rm : RoundingMode) : ExtVal → ExtVal → ExtVal
  | .fin a, .fin b =>
    if b = 0 then
      if 0 < a then .posInf else if a < 0 then .negInf else .fin 0
    else fmt.round rm (a / b)
  | .posInf, .fin b => if 0 ≤ b then .posInf else .negInf
  | .negInf, .fin b => if 0 ≤ b then .negInf else .posInf
  | .fin _, .posInf => .fin 0
  | .fin _, .negInf => .fin 0
  | _, _ => .posInf

/-- IEEE 754 / AVX-512 rounded fused multiply-add `round rm (a * b + c)` (`main.tex:513, 627`). -/
noncomputable def fpFMA (fmt : FloatFormat) (rm : RoundingMode) :
    ExtVal → ExtVal → ExtVal → ExtVal
  | .fin a, .fin b, .fin c => fmt.round rm (a * b + c)
  | a, b, c => fmt.fpAdd rm (fmt.fpMul rm a b) c

theorem fpAdd_fin (fmt : FloatFormat) (rm : RoundingMode) (a b : ℚ) :
    fmt.fpAdd rm (.fin a) (.fin b) = fmt.round rm (a + b) := by rfl

theorem fpAdd_posInf_left (fmt : FloatFormat) (rm : RoundingMode) (y : ExtVal) :
    fmt.fpAdd rm .posInf y = .posInf := by rfl

theorem fpAdd_posInf_right (fmt : FloatFormat) (rm : RoundingMode) {x : ExtVal}
    (hx : .fin 0 ≤ x) : fmt.fpAdd rm x .posInf = .posInf := by
  let _ := fmt.prec; cases x with
  | negInf => exact (ExtVal.not_fin_le_negInf 0 hx).elim
  | fin _ => rfl
  | posInf => rfl

theorem fpSub_fin (fmt : FloatFormat) (rm : RoundingMode) (a b : ℚ) :
    fmt.fpSub rm (.fin a) (.fin b) = fmt.round rm (a - b) := by rfl

theorem fpMul_fin (fmt : FloatFormat) (rm : RoundingMode) (a b : ℚ) :
    fmt.fpMul rm (.fin a) (.fin b) = fmt.round rm (a * b) := by rfl

theorem fpMul_posInf_posInf (fmt : FloatFormat) (rm : RoundingMode) :
    fmt.fpMul rm .posInf .posInf = .posInf := by rfl

theorem fpMul_fin_posInf_of_pos (fmt : FloatFormat) (rm : RoundingMode) {a : ℚ} (ha : 0 < a) :
    fmt.fpMul rm (.fin a) .posInf = .posInf := by
  let _ := fmt.prec; unfold fpMul; simp only [ha, ↓reduceIte]

theorem fpDiv_fin_of_ne_zero (fmt : FloatFormat) (rm : RoundingMode) {a b : ℚ} (hb : b ≠ 0) :
    fmt.fpDiv rm (.fin a) (.fin b) = fmt.round rm (a / b) := by
  let _ := fmt.prec; unfold fpDiv; simp only [hb, ↓reduceIte]

theorem fpDiv_fin_zero_of_pos (fmt : FloatFormat) (rm : RoundingMode) {a : ℚ} (ha : 0 < a) :
    fmt.fpDiv rm (.fin a) (.fin 0) = .posInf := by
  let _ := fmt.prec; unfold fpDiv; simp only [↓reduceIte, ha]

theorem fpDiv_posInf_fin_of_nonneg (fmt : FloatFormat) (rm : RoundingMode) {b : ℚ} (hb : 0 ≤ b) :
    fmt.fpDiv rm .posInf (.fin b) = .posInf := by
  let _ := fmt.prec; unfold fpDiv; simp only [hb, ↓reduceIte]

theorem fpFMA_fin (fmt : FloatFormat) (rm : RoundingMode) (a b c : ℚ) :
    fmt.fpFMA rm (.fin a) (.fin b) (.fin c) = fmt.round rm (a * b + c) := by rfl

theorem fpFMA_posInf_right (fmt : FloatFormat) (rm : RoundingMode) {a b : ExtVal}
    (hmul : .fin 0 ≤ fmt.fpMul rm a b) :
    fmt.fpFMA rm a b .posInf = .posInf := by
  cases a <;> cases b <;> dsimp [fpFMA] <;>
    exact fmt.fpAdd_posInf_right rm hmul

theorem fpFMA_of_mid_posInf (fmt : FloatFormat) (rm : RoundingMode) (a c : ExtVal) :
    fmt.fpFMA rm a .posInf c = fmt.fpAdd rm (fmt.fpMul rm a .posInf) c := by
  let _ := fmt.prec; cases a <;> cases c <;> rfl

theorem fpAdd_rtn_isRepresentable (fmt : FloatFormat) {x y : ExtVal} {r : ℚ}
    (hr : fmt.fpAdd .rtn x y = .fin r) : fmt.IsRepresentable r := by
  cases x <;> cases y <;> dsimp only [fpAdd] at hr
  all_goals first
    | cases hr
    | (rw [round_rtn] at hr; exact fmt.isRepresentable_of_roundDown_eq_fin hr)

theorem fpAdd_rtp_isRepresentable (fmt : FloatFormat) {x y : ExtVal} {r : ℚ}
    (hr : fmt.fpAdd .rtp x y = .fin r) : fmt.IsRepresentable r := by
  cases x <;> cases y <;> dsimp only [fpAdd] at hr
  all_goals first
    | cases hr
    | (rw [round_rtp] at hr; exact fmt.isRepresentable_of_roundUp_eq_fin hr)

theorem fpFMA_rtn_isRepresentable (fmt : FloatFormat) {a b c : ExtVal} {r : ℚ}
    (hr : fmt.fpFMA .rtn a b c = .fin r) : fmt.IsRepresentable r := by
  cases a <;> cases b <;> cases c <;> dsimp only [fpFMA] at hr
  all_goals first
    | (rw [round_rtn] at hr; exact fmt.isRepresentable_of_roundDown_eq_fin hr)
    | (exact fmt.fpAdd_rtn_isRepresentable hr)

theorem fpFMA_rtp_isRepresentable (fmt : FloatFormat) {a b c : ExtVal} {r : ℚ}
    (hr : fmt.fpFMA .rtp a b c = .fin r) : fmt.IsRepresentable r := by
  cases a <;> cases b <;> cases c <;> dsimp only [fpFMA] at hr
  all_goals first
    | (rw [round_rtp] at hr; exact fmt.isRepresentable_of_roundUp_eq_fin hr)
    | (exact fmt.fpAdd_rtp_isRepresentable hr)

/-! ### Directed-rounding soundness and monotonicity of IEEE 754 operations -/

theorem fpAdd_rtn_le (fmt : FloatFormat) {a b : ℚ} :
    fmt.fpAdd .rtn (.fin a) (.fin b) ≤ .fin (a + b) :=
  fmt.roundDown_le (a + b)

theorem le_fpAdd_rtp (fmt : FloatFormat) {a b : ℚ} :
    .fin (a + b) ≤ fmt.fpAdd .rtp (.fin a) (.fin b) :=
  fmt.le_roundUp (a + b)

theorem fpMul_rtn_le (fmt : FloatFormat) {a b : ℚ} :
    fmt.fpMul .rtn (.fin a) (.fin b) ≤ .fin (a * b) :=
  fmt.roundDown_le (a * b)

theorem le_fpMul_rtp (fmt : FloatFormat) {a b : ℚ} :
    .fin (a * b) ≤ fmt.fpMul .rtp (.fin a) (.fin b) :=
  fmt.le_roundUp (a * b)

theorem fpFMA_rtn_le (fmt : FloatFormat) {a b c : ℚ} :
    fmt.fpFMA .rtn (.fin a) (.fin b) (.fin c) ≤ .fin (a * b + c) :=
  fmt.roundDown_le (a * b + c)

theorem le_fpFMA_rtp (fmt : FloatFormat) {a b c : ℚ} :
    .fin (a * b + c) ≤ fmt.fpFMA .rtp (.fin a) (.fin b) (.fin c) :=
  fmt.le_roundUp (a * b + c)

private theorem fpMul_nonneg_of_round (fmt : FloatFormat) (rm : RoundingMode)
    (hmono : ∀ {a b : ℚ}, a ≤ b → fmt.round rm a ≤ fmt.round rm b)
    (hzero : fmt.round rm 0 = .fin 0) {x y : ExtVal}
    (hx : .fin 0 ≤ x) (hy : .fin 0 ≤ y) : .fin 0 ≤ fmt.fpMul rm x y := by
  cases x with
  | negInf => exact (ExtVal.not_fin_le_negInf 0 hx).elim
  | posInf =>
    cases y with
    | negInf => exact (ExtVal.not_fin_le_negInf 0 hy).elim
    | posInf => simp [fpMul]
    | fin b =>
      rw [ExtVal.fin_le_fin_iff] at hy
      dsimp only [fpMul]
      split_ifs <;> first | (simp; done) | linarith
  | fin a =>
    rw [ExtVal.fin_le_fin_iff] at hx
    cases y with
    | negInf => exact (ExtVal.not_fin_le_negInf 0 hy).elim
    | posInf =>
      dsimp only [fpMul]
      split_ifs <;> first | (simp; done) | linarith
    | fin b =>
      rw [ExtVal.fin_le_fin_iff] at hy
      rw [← hzero]
      exact hmono (mul_nonneg hx hy)

private theorem fpAdd_nonneg_of_round (fmt : FloatFormat) (rm : RoundingMode)
    (hmono : ∀ {a b : ℚ}, a ≤ b → fmt.round rm a ≤ fmt.round rm b)
    (hzero : fmt.round rm 0 = .fin 0) {x y : ExtVal}
    (hx : .fin 0 ≤ x) (hy : .fin 0 ≤ y) : .fin 0 ≤ fmt.fpAdd rm x y := by
  cases x with
  | negInf => exact (ExtVal.not_fin_le_negInf 0 hx).elim
  | posInf => simp [fpAdd]
  | fin a =>
    rw [ExtVal.fin_le_fin_iff] at hx
    cases y with
    | negInf => exact (ExtVal.not_fin_le_negInf 0 hy).elim
    | posInf => simp [fpAdd]
    | fin b =>
      rw [ExtVal.fin_le_fin_iff] at hy
      rw [← hzero]
      exact hmono (add_nonneg hx hy)

private theorem fpAdd_mono_of_round (fmt : FloatFormat) (rm : RoundingMode)
    (hmono : ∀ {a b : ℚ}, a ≤ b → fmt.round rm a ≤ fmt.round rm b)
    {x₁ x₂ y₁ y₂ : ExtVal} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hx₁ : .fin 0 ≤ x₁) (hy₁ : .fin 0 ≤ y₁) :
    fmt.fpAdd rm x₁ y₁ ≤ fmt.fpAdd rm x₂ y₂ := by
  cases x₁ with
  | negInf => exact (ExtVal.not_fin_le_negInf 0 hx₁).elim
  | posInf =>
    cases x₂ with
    | negInf => exact (ExtVal.not_posInf_le_negInf hx).elim
    | fin _ => exact (ExtVal.not_posInf_le_fin _ hx).elim
    | posInf => simp [fpAdd]
  | fin a₁ =>
    cases y₁ with
    | negInf => exact (ExtVal.not_fin_le_negInf 0 hy₁).elim
    | posInf =>
      cases y₂ with
      | negInf => exact (ExtVal.not_posInf_le_negInf hy).elim
      | fin _ => exact (ExtVal.not_posInf_le_fin _ hy).elim
      | posInf =>
        rw [fmt.fpAdd_posInf_right rm (le_trans hx₁ hx)]
        exact ExtVal.le_posInf _
    | fin b₁ =>
      cases x₂ with
      | negInf => exact (ExtVal.not_fin_le_negInf _ hx).elim
      | posInf => simp [fpAdd]
      | fin a₂ =>
        cases y₂ with
        | negInf => exact (ExtVal.not_fin_le_negInf _ hy).elim
        | posInf => simp [fpAdd]
        | fin b₂ =>
          rw [ExtVal.fin_le_fin_iff] at hx hy
          exact hmono (add_le_add hx hy)

private theorem fpMul_mono_of_round (fmt : FloatFormat) (rm : RoundingMode)
    (hmono : ∀ {a b : ℚ}, a ≤ b → fmt.round rm a ≤ fmt.round rm b)
    (hzero : fmt.round rm 0 = .fin 0) {x₁ x₂ y₁ y₂ : ExtVal}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hx₁ : .fin 0 ≤ x₁) (hy₁ : .fin 0 ≤ y₁) :
    fmt.fpMul rm x₁ y₁ ≤ fmt.fpMul rm x₂ y₂ := by
  cases x₁ with
  | negInf => exact (ExtVal.not_fin_le_negInf 0 hx₁).elim
  | posInf =>
    cases x₂ with
    | negInf => exact (ExtVal.not_posInf_le_negInf hx).elim
    | fin _ => exact (ExtVal.not_posInf_le_fin _ hx).elim
    | posInf =>
      cases y₁ with
      | negInf => exact (ExtVal.not_fin_le_negInf 0 hy₁).elim
      | posInf =>
        cases y₂ with
        | negInf => exact (ExtVal.not_posInf_le_negInf hy).elim
        | fin _ => exact (ExtVal.not_posInf_le_fin _ hy).elim
        | posInf => simp [fpMul]
      | fin b₁ =>
        rw [ExtVal.fin_le_fin_iff] at hy₁
        cases y₂ with
        | negInf => exact (ExtVal.not_fin_le_negInf _ hy).elim
        | posInf => dsimp only [fpMul]; split_ifs <;> simp
        | fin b₂ =>
          rw [ExtVal.fin_le_fin_iff] at hy
          dsimp only [fpMul]; split_ifs <;> first | (simp; done) | linarith
  | fin a₁ =>
    rw [ExtVal.fin_le_fin_iff] at hx₁
    cases y₁ with
    | negInf => exact (ExtVal.not_fin_le_negInf 0 hy₁).elim
    | posInf =>
      cases y₂ with
      | negInf => exact (ExtVal.not_posInf_le_negInf hy).elim
      | fin _ => exact (ExtVal.not_posInf_le_fin _ hy).elim
      | posInf =>
        cases x₂ with
        | negInf => exact (ExtVal.not_fin_le_negInf _ hx).elim
        | posInf => dsimp only [fpMul]; split_ifs <;> simp
        | fin a₂ =>
          rw [ExtVal.fin_le_fin_iff] at hx
          dsimp only [fpMul]; split_ifs <;> first | (simp; done) | linarith
    | fin b₁ =>
      rw [ExtVal.fin_le_fin_iff] at hy₁
      cases x₂ with
      | negInf => exact (ExtVal.not_fin_le_negInf _ hx).elim
      | posInf =>
        cases y₂ with
        | negInf => exact (ExtVal.not_fin_le_negInf _ hy).elim
        | posInf => simp [fpMul]
        | fin b₂ =>
          rw [ExtVal.fin_le_fin_iff] at hy
          dsimp only [fpMul]
          split_ifs with h1 h2
          · simp
          · linarith
          · have hb10 : b₁ = 0 := by linarith
            rw [hb10, mul_zero, hzero]
            exact le_rfl
      | fin a₂ =>
        rw [ExtVal.fin_le_fin_iff] at hx
        cases y₂ with
        | negInf => exact (ExtVal.not_fin_le_negInf _ hy).elim
        | posInf =>
          dsimp only [fpMul]
          split_ifs with h1 h2
          · simp
          · linarith
          · have ha10 : a₁ = 0 := by linarith
            rw [ha10, zero_mul, hzero]
            exact le_rfl
        | fin b₂ =>
          rw [ExtVal.fin_le_fin_iff] at hy
          exact hmono (mul_le_mul hx hy hy₁ (le_trans hx₁ hx))

private theorem fpFMA_mono_of_round (fmt : FloatFormat) (rm : RoundingMode)
    (hmono : ∀ {a b : ℚ}, a ≤ b → fmt.round rm a ≤ fmt.round rm b)
    (hzero : fmt.round rm 0 = .fin 0) {a₁ a₂ b₁ b₂ c₁ c₂ : ExtVal}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (ha₁ : .fin 0 ≤ a₁) (hb₁ : .fin 0 ≤ b₁) (hc₁ : .fin 0 ≤ c₁) :
    fmt.fpFMA rm a₁ b₁ c₁ ≤ fmt.fpFMA rm a₂ b₂ c₂ := by
  have hmul₁ : .fin 0 ≤ fmt.fpMul rm a₁ b₁ := fmt.fpMul_nonneg_of_round rm hmono hzero ha₁ hb₁
  have hmul₂ : .fin 0 ≤ fmt.fpMul rm a₂ b₂ :=
    fmt.fpMul_nonneg_of_round rm hmono hzero (le_trans ha₁ ha) (le_trans hb₁ hb)
  cases a₁ with
  | negInf => exact (ExtVal.not_fin_le_negInf 0 ha₁).elim
  | posInf =>
    cases a₂ with
    | negInf => exact (ExtVal.not_posInf_le_negInf ha).elim
    | fin _ => exact (ExtVal.not_posInf_le_fin _ ha).elim
    | posInf =>
      dsimp only [fpFMA]
      exact fmt.fpAdd_mono_of_round rm hmono
        (fmt.fpMul_mono_of_round rm hmono hzero le_rfl hb ha₁ hb₁) hc hmul₁ hc₁
  | fin x₁ =>
    rw [ExtVal.fin_le_fin_iff] at ha₁
    cases b₁ with
    | negInf => exact (ExtVal.not_fin_le_negInf 0 hb₁).elim
    | posInf =>
      cases b₂ with
      | negInf => exact (ExtVal.not_posInf_le_negInf hb).elim
      | fin _ => exact (ExtVal.not_posInf_le_fin _ hb).elim
      | posInf =>
        cases a₂ with
        | negInf => exact (ExtVal.not_fin_le_negInf _ ha).elim
        | posInf =>
          dsimp only [fpFMA]
          exact fmt.fpAdd_mono_of_round rm hmono
            (fmt.fpMul_mono_of_round rm hmono hzero ha le_rfl (by simpa) hb₁) hc hmul₁ hc₁
        | fin _ =>
          dsimp only [fpFMA]
          exact fmt.fpAdd_mono_of_round rm hmono
            (fmt.fpMul_mono_of_round rm hmono hzero ha le_rfl (by simpa) hb₁) hc hmul₁ hc₁
    | fin y₁ =>
      rw [ExtVal.fin_le_fin_iff] at hb₁
      cases c₁ with
      | negInf => exact (ExtVal.not_fin_le_negInf 0 hc₁).elim
      | posInf =>
        cases c₂ with
        | negInf => exact (ExtVal.not_posInf_le_negInf hc).elim
        | fin _ => exact (ExtVal.not_posInf_le_fin _ hc).elim
        | posInf =>
          have hr : fmt.fpFMA rm a₂ b₂ .posInf = .posInf := by
            cases a₂ <;> cases b₂ <;> dsimp [fpFMA] <;>
              exact fmt.fpAdd_posInf_right rm hmul₂
          rw [hr]
          exact ExtVal.le_posInf _
      | fin z₁ =>
        rw [ExtVal.fin_le_fin_iff] at hc₁
        cases c₂ with
        | negInf => exact (ExtVal.not_fin_le_negInf _ hc).elim
        | posInf =>
          have hr : fmt.fpFMA rm a₂ b₂ .posInf = .posInf := by
            cases a₂ <;> cases b₂ <;> dsimp [fpFMA] <;>
              exact fmt.fpAdd_posInf_right rm hmul₂
          rw [hr]
          exact ExtVal.le_posInf _
        | fin z₂ =>
          rw [ExtVal.fin_le_fin_iff] at hc
          cases a₂ with
          | negInf => exact (ExtVal.not_fin_le_negInf _ ha).elim
          | posInf =>
            cases b₂ with
            | negInf => exact (ExtVal.not_fin_le_negInf _ hb).elim
            | posInf => simp [fpFMA, fpAdd, fpMul]
            | fin y₂ =>
              rw [ExtVal.fin_le_fin_iff] at hb
              dsimp only [fpFMA, fpMul]
              split_ifs with h1 h2
              · simp [fpAdd]
              · linarith
              · have hy10 : y₁ = 0 := by linarith
                simp only [fpAdd, zero_add, hy10, mul_zero]
                exact hmono hc
          | fin x₂ =>
            rw [ExtVal.fin_le_fin_iff] at ha
            cases b₂ with
            | negInf => exact (ExtVal.not_fin_le_negInf _ hb).elim
            | posInf =>
              dsimp only [fpFMA, fpMul]
              split_ifs with h1 h2
              · simp [fpAdd]
              · linarith
              · have hx10 : x₁ = 0 := by linarith
                simp only [fpAdd, zero_add, hx10, zero_mul]
                exact hmono hc
            | fin y₂ =>
              rw [ExtVal.fin_le_fin_iff] at hb
              exact hmono (add_le_add (mul_le_mul ha hb hb₁ (le_trans ha₁ ha)) hc)

theorem fpMul_nonneg_rtn (fmt : FloatFormat) {x y : ExtVal}
    (hx : .fin 0 ≤ x) (hy : .fin 0 ≤ y) : .fin 0 ≤ fmt.fpMul .rtn x y :=
  fmt.fpMul_nonneg_of_round .rtn (fun h => fmt.roundDown_mono h)
    (fmt.roundDown_eq_self fmt.zero_isRepresentable) hx hy

theorem fpMul_nonneg_rtp (fmt : FloatFormat) {x y : ExtVal}
    (hx : .fin 0 ≤ x) (hy : .fin 0 ≤ y) : .fin 0 ≤ fmt.fpMul .rtp x y :=
  fmt.fpMul_nonneg_of_round .rtp (fun h => fmt.roundUp_mono h)
    (fmt.roundUp_eq_self fmt.zero_isRepresentable) hx hy

theorem fpAdd_nonneg_rtn (fmt : FloatFormat) {x y : ExtVal}
    (hx : .fin 0 ≤ x) (hy : .fin 0 ≤ y) : .fin 0 ≤ fmt.fpAdd .rtn x y :=
  fmt.fpAdd_nonneg_of_round .rtn (fun h => fmt.roundDown_mono h)
    (fmt.roundDown_eq_self fmt.zero_isRepresentable) hx hy

theorem fpAdd_nonneg_rtp (fmt : FloatFormat) {x y : ExtVal}
    (hx : .fin 0 ≤ x) (hy : .fin 0 ≤ y) : .fin 0 ≤ fmt.fpAdd .rtp x y :=
  fmt.fpAdd_nonneg_of_round .rtp (fun h => fmt.roundUp_mono h)
    (fmt.roundUp_eq_self fmt.zero_isRepresentable) hx hy

theorem fpAdd_rtn_mono (fmt : FloatFormat) {x₁ x₂ y₁ y₂ : ExtVal}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hx₁ : .fin 0 ≤ x₁) (hy₁ : .fin 0 ≤ y₁) :
    fmt.fpAdd .rtn x₁ y₁ ≤ fmt.fpAdd .rtn x₂ y₂ :=
  fmt.fpAdd_mono_of_round .rtn (fun h => fmt.roundDown_mono h) hx hy hx₁ hy₁

theorem fpAdd_rtp_mono (fmt : FloatFormat) {x₁ x₂ y₁ y₂ : ExtVal}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hx₁ : .fin 0 ≤ x₁) (hy₁ : .fin 0 ≤ y₁) :
    fmt.fpAdd .rtp x₁ y₁ ≤ fmt.fpAdd .rtp x₂ y₂ :=
  fmt.fpAdd_mono_of_round .rtp (fun h => fmt.roundUp_mono h) hx hy hx₁ hy₁

theorem fpMul_rtn_mono (fmt : FloatFormat) {x₁ x₂ y₁ y₂ : ExtVal}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hx₁ : .fin 0 ≤ x₁) (hy₁ : .fin 0 ≤ y₁) :
    fmt.fpMul .rtn x₁ y₁ ≤ fmt.fpMul .rtn x₂ y₂ :=
  fmt.fpMul_mono_of_round .rtn (fun h => fmt.roundDown_mono h)
    (fmt.roundDown_eq_self fmt.zero_isRepresentable) hx hy hx₁ hy₁

theorem fpMul_rtp_mono (fmt : FloatFormat) {x₁ x₂ y₁ y₂ : ExtVal}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hx₁ : .fin 0 ≤ x₁) (hy₁ : .fin 0 ≤ y₁) :
    fmt.fpMul .rtp x₁ y₁ ≤ fmt.fpMul .rtp x₂ y₂ :=
  fmt.fpMul_mono_of_round .rtp (fun h => fmt.roundUp_mono h)
    (fmt.roundUp_eq_self fmt.zero_isRepresentable) hx hy hx₁ hy₁

theorem fpFMA_rtn_mono (fmt : FloatFormat) {a₁ a₂ b₁ b₂ c₁ c₂ : ExtVal}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (ha₁ : .fin 0 ≤ a₁) (hb₁ : .fin 0 ≤ b₁) (hc₁ : .fin 0 ≤ c₁) :
    fmt.fpFMA .rtn a₁ b₁ c₁ ≤ fmt.fpFMA .rtn a₂ b₂ c₂ :=
  fmt.fpFMA_mono_of_round .rtn (fun h => fmt.roundDown_mono h)
    (fmt.roundDown_eq_self fmt.zero_isRepresentable) ha hb hc ha₁ hb₁ hc₁

theorem fpFMA_rtp_mono (fmt : FloatFormat) {a₁ a₂ b₁ b₂ c₁ c₂ : ExtVal}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (ha₁ : .fin 0 ≤ a₁) (hb₁ : .fin 0 ≤ b₁) (hc₁ : .fin 0 ≤ c₁) :
    fmt.fpFMA .rtp a₁ b₁ c₁ ≤ fmt.fpFMA .rtp a₂ b₂ c₂ :=
  fmt.fpFMA_mono_of_round .rtp (fun h => fmt.roundUp_mono h)
    (fmt.roundUp_eq_self fmt.zero_isRepresentable) ha hb hc ha₁ hb₁ hc₁

/-- Soundness of upward-rounded relative error `(u - l) / l` (`main.tex:548-550`): if
`0 < l`, then the exact relative difference `(u - l) / l` is at most the upward-rounded
floating-point evaluation. -/
theorem relDiff_le_fpDiv_rtp (fmt : FloatFormat) {l u : ℚ} (hl : 0 < l) :
    .fin ((u - l) / l) ≤ fmt.fpDiv .rtp (fmt.fpSub .rtp (.fin u) (.fin l)) (.fin l) := by
  have hsub : .fin (u - l) ≤ fmt.fpSub .rtp (.fin u) (.fin l) := fmt.le_roundUp (u - l)
  cases hd : fmt.fpSub .rtp (.fin u) (.fin l) with
  | negInf => rw [hd] at hsub; exact (ExtVal.not_fin_le_negInf _ hsub).elim
  | posInf =>
    unfold fpDiv
    simp [hl.le]
  | fin d =>
    rw [hd, ExtVal.fin_le_fin_iff] at hsub
    unfold fpDiv
    simp only [ne_of_gt hl, ↓reduceIte, round_rtp]
    have hdiv : ExtVal.fin ((u - l) / l) ≤ ExtVal.fin (d / l) :=
      (ExtVal.fin_le_fin_iff _ _).mpr (div_le_div_of_nonneg_right hsub hl.le)
    exact le_trans hdiv (fmt.le_roundUp (d / l))

/-! ### Section 3 concrete representability and rounding results (`main.tex:426-476`) -/

/-- `1/2` is representable whenever `emin ≤ -1` (in particular in `binary32`, `binary64`, and
`x87Extended`, `main.tex:426`). -/
theorem half_isRepresentable (fmt : FloatFormat) (he : fmt.emin ≤ -1) :
    fmt.IsRepresentable (1 / 2 : ℚ) := by
  refine ⟨false, 2 ^ (fmt.prec - 1), -(fmt.prec : ℤ), ?_, ?_, ?_, ?_⟩
  · exact Nat.pow_lt_pow_right (by norm_num) (Nat.sub_lt fmt.prec_pos zero_lt_one)
  · unfold minSubnormalExp; omega
  · unfold maxScaledExp; have := fmt.prec_pos; have := fmt.zero_le_emax; omega
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    have hexp : ((fmt.prec - 1 : ℕ) : ℤ) + -(fmt.prec : ℤ) = -1 := by
      have := fmt.prec_pos; omega
    rw [hexp]
    norm_num

/-- `7/8` is representable whenever `prec ≥ 3` and `emin ≤ -1` (in particular in `binary32`,
`binary64`, and `x87Extended`, `main.tex:426`). -/
theorem seven_eighths_isRepresentable (fmt : FloatFormat) (hp : 3 ≤ fmt.prec)
    (he : fmt.emin ≤ -1) : fmt.IsRepresentable (7 / 8 : ℚ) := by
  refine ⟨false, 7 * 2 ^ (fmt.prec - 3), -(fmt.prec : ℤ), ?_, ?_, ?_, ?_⟩
  · have h8 : 7 * 2 ^ (fmt.prec - 3) < 8 * 2 ^ (fmt.prec - 3) :=
      Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    have hpow : 8 * 2 ^ (fmt.prec - 3) = 2 ^ fmt.prec := by
      calc
        8 * 2 ^ (fmt.prec - 3) = 2 ^ 3 * 2 ^ (fmt.prec - 3) := by norm_num
        _ = 2 ^ (3 + (fmt.prec - 3)) := (pow_add 2 3 _).symm
        _ = 2 ^ fmt.prec := by congr 1; omega
    omega
  · unfold minSubnormalExp; omega
  · unfold maxScaledExp; have := fmt.zero_le_emax; omega
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    have hexp : ((fmt.prec - 3 : ℕ) : ℤ) + -(fmt.prec : ℤ) = -3 := by omega
    rw [hexp]
    norm_num

/-- `1/10` is not representable in any binary floating-point format (`main.tex:426`). -/
theorem one_tenth_not_isRepresentable (fmt : FloatFormat) :
    ¬fmt.IsRepresentable (1 / 10 : ℚ) := by
  rintro ⟨s, m, e, _, _, _, h⟩
  cases s with
  | true =>
    have hle : (-1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ e ≤ 0 := by
      have : (0 : ℚ) ≤ (m : ℚ) * (2 : ℚ) ^ e :=
        mul_nonneg (Nat.cast_nonneg m) (two_zpow_pos e).le
      linarith
    simp only [↓reduceIte] at h
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
    by_cases he0 : 0 ≤ e
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he0
      have h10 : (1 : ℚ) = 10 * (m : ℚ) * (2 : ℚ) ^ k := by
        rw [zpow_natCast] at h
        linarith
      have hnat : 1 = 10 * m * 2 ^ k := by exact_mod_cast h10
      have hdiv10 : 10 ∣ 1 := ⟨m * 2 ^ k, by linarith⟩
      omega
    · push Not at he0
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by omega)
      have hek : e = -(k : ℤ) := by omega
      rw [hek, zpow_neg, zpow_natCast] at h
      have hpow : ((2 : ℚ) ^ k) ≠ 0 := by positivity
      have h10 : (2 : ℚ) ^ k = 10 * (m : ℚ) := by
        field_simp [hpow] at h
        linarith
      have hnat : 2 ^ k = 10 * m := by exact_mod_cast h10
      have h5 : 5 ∣ 2 ^ k := ⟨2 * m, by linarith⟩
      have hcop : Nat.Coprime 5 (2 ^ k) := (by decide : Nat.Coprime 5 2).pow_right k
      have hdiv1 : 5 ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl 5) h5
        rwa [hcop.gcd_eq_one] at this
      omega

/-- In IEEE 754 single precision (`binary32`), `1/10` rounds under RNE to `13421773 * 2^(-27)`
(`= 0.100000001490116119384765625`, `main.tex:429-430`). -/
theorem roundNearestEven_binary32_one_tenth :
    binary32.roundNearestEven (1 / 10 : ℚ) = .fin (13421773 * (2 : ℚ) ^ (-27 : ℤ)) := by
  have hd : binary32.roundDown (1 / 10 : ℚ) = .fin ((13421772 : ℕ) * (2 : ℚ) ^ (-27 : ℤ)) := by
    apply binary32.roundDown_of_grid (m := 13421772) (e := -27)
    · norm_num [binary32]
    · norm_num [binary32, minSubnormalExp]
    · norm_num [binary32, maxScaledExp]
    · left; norm_num [binary32]
    · norm_num
    · norm_num
  have hu : binary32.roundUp (1 / 10 : ℚ) =
      .fin (((13421772 + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (-27 : ℤ)) := by
    apply binary32.roundUp_of_grid (m := 13421772) (e := -27)
    · norm_num [binary32]
    · norm_num [binary32, minSubnormalExp]
    · norm_num [binary32, maxScaledExp]
    · left; norm_num [binary32]
    · norm_num
    · norm_num
  have hr := binary32.roundNearestEven_eq_of_lt_right hd hu (by norm_num)
  simpa using hr

/-- In IEEE 754 double precision (`binary64`), `1/2 + 10^(-18)` rounds down to `1/2`
(`main.tex:449-450`). -/
theorem roundDown_binary64_half_add_1e18 :
    binary64.roundDown (1 / 2 + (10 : ℚ) ^ (-18 : ℤ)) = .fin (1 / 2 : ℚ) := by
  have h := binary64.roundDown_of_grid (m := 2 ^ 52) (e := -53)
    (x := 1 / 2 + (10 : ℚ) ^ (-18 : ℤ))
    (by norm_num [binary64]) (by norm_num [binary64, minSubnormalExp])
    (by norm_num [binary64, maxScaledExp]) (Or.inl (by norm_num [binary64]))
    (by norm_num) (by norm_num)
  have heq : ((2 ^ 52 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ) = (1 / 2 : ℚ) := by norm_num
  rwa [heq] at h

/-- In IEEE 754 double precision (`binary64`), `1/2 + 10^(-18)` rounds up to `1/2 + 2^(-53)`. -/
theorem roundUp_binary64_half_add_1e18 :
    binary64.roundUp (1 / 2 + (10 : ℚ) ^ (-18 : ℤ)) = .fin (1 / 2 + (2 : ℚ) ^ (-53 : ℤ)) := by
  have h := binary64.roundUp_of_grid (m := 2 ^ 52) (e := -53)
    (x := 1 / 2 + (10 : ℚ) ^ (-18 : ℤ))
    (by norm_num [binary64]) (by norm_num [binary64, minSubnormalExp])
    (by norm_num [binary64, maxScaledExp]) (Or.inl (by norm_num [binary64]))
    (by norm_num) (by norm_num)
  have heq : (((2 ^ 52 + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ)) = 1 / 2 + (2 : ℚ) ^ (-53 : ℤ) := by
    norm_num
  rwa [heq] at h

/-- `1/2 + 10^(-18)` is not representable in IEEE 754 double precision (`main.tex:450`). -/
theorem half_add_1e18_not_isRepresentable_binary64 :
    ¬binary64.IsRepresentable (1 / 2 + (10 : ℚ) ^ (-18 : ℤ)) := by
  intro hrep
  have h1 := binary64.roundDown_eq_self hrep
  rw [roundDown_binary64_half_add_1e18] at h1
  injection h1 with heq
  norm_num at heq

/-- In IEEE 754 double precision, `1/2 + 10^(-18)` rounds to `1/2` under default RNE
(`main.tex:450`). -/
theorem roundNearestEven_binary64_half_add_1e18 :
    binary64.roundNearestEven (1 / 2 + (10 : ℚ) ^ (-18 : ℤ)) = .fin (1 / 2 : ℚ) :=
  binary64.roundNearestEven_eq_of_lt_left
    roundDown_binary64_half_add_1e18 roundUp_binary64_half_add_1e18 (by norm_num)

/-- In 80-bit x87 extended precision (`x87Extended`), `1/2 + 10^(-18)` rounds under RNE to
`1/2 + 18 * 2^(-64) > 1/2` (`≈ 0.50000000000000000097578…`, `main.tex:470-473`). -/
theorem roundNearestEven_x87Extended_half_add_1e18 :
    x87Extended.roundNearestEven (1 / 2 + (10 : ℚ) ^ (-18 : ℤ)) =
      .fin (1 / 2 + 18 * (2 : ℚ) ^ (-64 : ℤ)) := by
  have hd := x87Extended.roundDown_of_grid (m := 2 ^ 63 + 18) (e := -64)
    (x := 1 / 2 + (10 : ℚ) ^ (-18 : ℤ))
    (by norm_num [x87Extended]) (by norm_num [x87Extended, minSubnormalExp])
    (by norm_num [x87Extended, maxScaledExp]) (Or.inl (by norm_num [x87Extended]))
    (by norm_num) (by norm_num)
  have hu := x87Extended.roundUp_of_grid (m := 2 ^ 63 + 18) (e := -64)
    (x := 1 / 2 + (10 : ℚ) ^ (-18 : ℤ))
    (by norm_num [x87Extended]) (by norm_num [x87Extended, minSubnormalExp])
    (by norm_num [x87Extended, maxScaledExp]) (Or.inl (by norm_num [x87Extended]))
    (by norm_num) (by norm_num)
  have hr := x87Extended.roundNearestEven_eq_of_lt_left hd hu (by norm_num)
  have heq : (((2 ^ 63 + 18 : ℕ) : ℚ) * (2 : ℚ) ^ (-64 : ℤ)) =
      1 / 2 + 18 * (2 : ℚ) ^ (-64 : ℤ) := by
    norm_num
  rwa [heq] at hr

/-- Universal fixed-precision limitation (`main.tex:463, 476`): for any binary floating-point
format with `emin ≤ -1` and any positive `δ < 2^(-(prec + 1))`, `1/2 + δ` rounds to `1/2`
under RNE. -/
theorem roundNearestEven_half_add_eq_half_of_lt (fmt : FloatFormat) (he : fmt.emin ≤ -1)
    {δ : ℚ} (hδ₀ : 0 < δ) (hδ₁ : δ < (2 : ℚ) ^ (-((fmt.prec : ℤ) + 1))) :
    fmt.roundNearestEven (1 / 2 + δ) = .fin (1 / 2 : ℚ) := by
  have hpow_half : ((2 ^ (fmt.prec - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (-(fmt.prec : ℤ)) = (1 / 2 : ℚ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    have hexp : ((fmt.prec - 1 : ℕ) : ℤ) + -(fmt.prec : ℤ) = -1 := by
      have := fmt.prec_pos; omega
    rw [hexp]; norm_num
  have hpow_next : (((2 ^ (fmt.prec - 1) + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (-(fmt.prec : ℤ))) =
      1 / 2 + (2 : ℚ) ^ (-(fmt.prec : ℤ)) := by
    push_cast
    rw [add_mul, one_mul, show ((2 : ℚ) ^ (fmt.prec - 1)) * (2 : ℚ) ^ (-(fmt.prec : ℤ)) =
      (1 / 2 : ℚ) by simpa using hpow_half]
  have hhalf_gap : (2 : ℚ) ^ (-((fmt.prec : ℤ) + 1)) * 2 = (2 : ℚ) ^ (-(fmt.prec : ℤ)) := by
    calc
      (2 : ℚ) ^ (-((fmt.prec : ℤ) + 1)) * 2 =
          (2 : ℚ) ^ (-((fmt.prec : ℤ) + 1)) * (2 : ℚ) ^ (1 : ℤ) := by norm_num
      _ = (2 : ℚ) ^ (-((fmt.prec : ℤ) + 1) + 1) := (zpow_add₀ (by norm_num) _ _).symm
      _ = (2 : ℚ) ^ (-(fmt.prec : ℤ)) := by congr 1; omega
  have hδ_lt : δ < (2 : ℚ) ^ (-(fmt.prec : ℤ)) := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((fmt.prec : ℤ) + 1)) := two_zpow_pos _
    linarith
  have hm_succ : 2 ^ (fmt.prec - 1) + 1 < 2 ^ fmt.prec ∨ fmt.prec = 1 := by
    by_cases h1 : fmt.prec = 1
    · exact Or.inr h1
    · left
      have hge2 : 2 ≤ fmt.prec := by have := fmt.prec_pos; omega
      have hpow : 2 ^ fmt.prec = 2 ^ (fmt.prec - 1) + 2 ^ (fmt.prec - 1) := by
        calc
          2 ^ fmt.prec = 2 ^ ((fmt.prec - 1) + 1) := by congr 1; omega
          _ = 2 ^ (fmt.prec - 1) * 2 := pow_succ _ _
          _ = 2 ^ (fmt.prec - 1) + 2 ^ (fmt.prec - 1) := by ring
      have h2 : 2 ≤ 2 ^ (fmt.prec - 1) := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (fmt.prec - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hd : fmt.roundDown (1 / 2 + δ) = .fin (1 / 2 : ℚ) := by
    have h := fmt.roundDown_of_grid (m := 2 ^ (fmt.prec - 1)) (e := -(fmt.prec : ℤ))
      (x := 1 / 2 + δ)
      (Nat.pow_lt_pow_right (by norm_num) (Nat.sub_lt fmt.prec_pos zero_lt_one))
      (by unfold minSubnormalExp; omega)
      (by unfold maxScaledExp; have := fmt.prec_pos; have := fmt.zero_le_emax; omega)
      (Or.inl le_rfl) (by rw [hpow_half]; linarith) (by rw [hpow_next]; linarith)
    rwa [hpow_half] at h
  rcases hm_succ with hlt2 | hp1
  · have hu : fmt.roundUp (1 / 2 + δ) = .fin (1 / 2 + (2 : ℚ) ^ (-(fmt.prec : ℤ))) := by
      have h := fmt.roundUp_of_grid (m := 2 ^ (fmt.prec - 1)) (e := -(fmt.prec : ℤ))
        (x := 1 / 2 + δ) hlt2
        (by unfold minSubnormalExp; omega)
        (by unfold maxScaledExp; have := fmt.prec_pos; have := fmt.zero_le_emax; omega)
        (Or.inl le_rfl) (by rw [hpow_half]; linarith) (by rw [hpow_next]; linarith)
      rwa [hpow_next] at h
    exact fmt.roundNearestEven_eq_of_lt_left hd hu (by linarith)
  · have hu : fmt.roundUp (1 / 2 + δ) = .fin (1 : ℚ) := by
      rw [roundUp_eq_fin_iff]
      refine ⟨fmt.one_isRepresentable, by rw [hp1] at hδ_lt; norm_num at hδ_lt; linarith, ?_⟩
      intro y hy hxy
      have hge := fmt.no_representable_between (m := 2 ^ (fmt.prec - 1)) (e := -(fmt.prec : ℤ))
        (Or.inl le_rfl) hy (by rw [hpow_half]; linarith)
      rw [hpow_next, hp1] at hge; norm_num at hge; exact hge
    exact fmt.roundNearestEven_eq_of_lt_left hd hu (by
      rw [hp1] at hδ₁; norm_num at hδ₁; linarith)

end FloatFormat

end Papers.arxiv_2110_08785
