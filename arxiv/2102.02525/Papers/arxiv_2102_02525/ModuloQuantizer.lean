module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# One-Dimensional Modulo Quantizer and Unbiasedness Lemma

This module formalizes the one-dimensional stochastic modulo quantizer $Q_{\mathrm{M}}$ from
Section III-1 and its unbiasedness and error properties from Lemma 4 of Liang and Wu
(`arXiv:2102.02525v1`), together with the canonical uniform
probability measure on $[0, 1)$ used for dithered rounding.

## Main declarations

- `unitIntervalMeasure`, `isProbabilityMeasure_unitIntervalMeasure`: Lebesgue measure restricted
  to $[0, 1)$, equipped with an `IsProbabilityMeasure` instance and step-function integration.
- `moduloFrac`, `moduloGridInt`, `moduloEncodeInt`, `moduloEncodeFin`, `moduloDecodeZ`,
  `moduloDecode`, `moduloQuantize`: Encoder and decoder of the 1D modulo quantizer
  $Q_{\mathrm{M}}$, guarded at $\varepsilon \le 0$.
- `bitEquivModuloFin`: Binary representation equivalence `Fin (2 ^ b) ≃ (Fin b → Bool)`.
- `abs_moduloDecode_sub_le`, `moduloDecode_closest`: Closest-point bound in
  $\mathbb{Z}_{m, \varepsilon}$.
- `moduloQuantize_eq_grid`, `abs_moduloQuantize_sub_lt`, `integral_moduloQuantize`,
  `integral_moduloQuantize_sub_sq_le`: Exact rounding identity, error bound
  $|Q_{\mathrm{M}}(x) - x| < \varepsilon$, unbiasedness $\mathbb{E}[Q_{\mathrm{M}}(x)] = x$, and
  variance bound $\mathbb{E}[(Q_{\mathrm{M}}(x) - x)^2] \le \varepsilon^2 / 4$.
- `integrable_moduloQuantize`, `integrable_moduloQuantize_sub_sq`: Unconditional integrability
  on `unitIntervalMeasure`.

## Source correspondence

- `final.tex` lines 176–198: `moduloFrac`, `moduloGridInt`, `moduloEncodeInt`,
  `moduloEncodeFin`, `moduloDecodeZ`, `moduloDecode`, `moduloQuantize`, `bitEquivModuloFin`.
- `final.tex` lines 675–687 (`\label{cqpe}`, `\eqref{condk}`): `moduloQuantize_eq_grid`,
  `abs_moduloQuantize_sub_lt`, `integral_moduloQuantize`, `integral_moduloQuantize_sub_sq_le`.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory Real

/-! ### One-Dimensional Unit Interval Probability Space -/

/-- The canonical uniform probability measure on the half-open unit interval $[0, 1)$,
defined as Lebesgue measure restricted to `Set.Ico (0 : ℝ) 1`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Unfolding lemma for `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) := by rfl

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
scoped instance isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one]

/-- Almost every point under `unitIntervalMeasure` lies in `[0, 1)`. -/
theorem ae_unitIntervalMeasure_mem :
    ∀ᵐ u ∂unitIntervalMeasure, u ∈ Set.Ico (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]
  exact ae_restrict_mem measurableSet_Ico

/-- The `unitIntervalMeasure`-probability of `Set.Iio p` for `p ∈ [0, 1]` equals `p`. -/
theorem unitIntervalMeasure_real_Iio {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure.real (Set.Iio p) = p := by
  rw [unitIntervalMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) p := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, lt_of_lt_of_le h.2 hp.2⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp.1]

/-- The `unitIntervalMeasure`-probability of `(Set.Iio p)ᶜ` for `p ∈ [0, 1]` equals `1 - p`. -/
theorem unitIntervalMeasure_real_Iio_compl {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure.real (Set.Iio p)ᶜ = 1 - p := by
  rw [measureReal_compl measurableSet_Iio, measureReal_def, measure_univ, ENNReal.toReal_one,
    unitIntervalMeasure_real_Iio hp]

/-- Any two-valued threshold step function `fun u ↦ if u < p then a else b` is integrable with
respect to `unitIntervalMeasure`. -/
theorem integrable_unitIntervalMeasure_ite_lt (p a b : ℝ) :
    Integrable (fun u : ℝ ↦ if u < p then a else b) unitIntervalMeasure := by
  refine Integrable.of_bound
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
    (max |a| |b|) (ae_of_all _ fun u ↦ ?_)
  split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Integration formula on `unitIntervalMeasure` for a step function `if u < p then a else b`
with threshold `p ∈ [0, 1]`. -/
theorem integral_unitIntervalMeasure_ite_lt {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    (∫ u : ℝ, (if u < p then a else b) ∂unitIntervalMeasure) = p * a + (1 - p) * b := by
  have hfun : (fun u : ℝ ↦ if u < p then a else b) =
      fun u ↦ Set.indicator (Set.Iio p) (fun _ ↦ a) u +
        Set.indicator (Set.Iio p)ᶜ (fun _ ↦ b) u := by
    ext u
    simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_compl_iff]
    split_ifs <;> ring
  have h1 : Integrable ((Set.Iio p).indicator (fun _ ↦ a)) unitIntervalMeasure :=
    (integrable_const a).indicator measurableSet_Iio
  have h2 : Integrable ((Set.Iio p)ᶜ.indicator (fun _ ↦ b)) unitIntervalMeasure :=
    (integrable_const b).indicator measurableSet_Iio.compl
  rw [hfun, integral_add h1 h2, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Iio.compl, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, unitIntervalMeasure_real_Iio hp,
    unitIntervalMeasure_real_Iio_compl hp]

/-! ### Bit-String Equivalence for Resolution $k = 2^b$ -/

/-- Explicit equivalence between `Fin (2 ^ b)` and `b`-bit binary strings `Fin b → Bool`,
confirming that a quantizer message in `Fin k` uses $\log_2 k$ bits when $k = 2^b$. -/
def bitEquivModuloFin : (b : ℕ) → Fin (2 ^ b) ≃ (Fin b → Bool)
  | 0 =>
      { toFun := fun _ ↦ Fin.elim0
        invFun := fun _ ↦ ⟨0, by simp⟩
        left_inv := fun x ↦ Fin.ext (by have := x.isLt; simp at this; omega)
        right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  | b + 1 =>
      let eBool : Fin 2 ≃ Bool :=
        { toFun := fun i ↦ decide (i.val = 1)
          invFun := fun c ↦ if c then 1 else 0
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun c ↦ by cases c <;> rfl }
      let ePow : Fin (2 ^ (b + 1)) ≃ Fin 2 × Fin (2 ^ b) :=
        (finCongr (by rw [Nat.pow_succ'])).trans finProdFinEquiv.symm
      (ePow.trans (eBool.prodCongr (bitEquivModuloFin b))).trans (Fin.consEquiv (fun _ ↦ Bool))

/-- Injection embedding `Fin k` into `b`-bit binary strings whenever `k ≤ 2 ^ b`. -/
def moduloFinToBits {k b : ℕ} (hk : k ≤ 2 ^ b) : Fin k → (Fin b → Bool) :=
  fun m ↦ bitEquivModuloFin b (Fin.castLE hk m)

/-- The `b`-bit encoding `moduloFinToBits` is injective whenever `k ≤ 2 ^ b`. -/
theorem moduloFinToBits_injective {k b : ℕ} (hk : k ≤ 2 ^ b) :
    Function.Injective (moduloFinToBits hk) :=
  (bitEquivModuloFin b).injective.comp (Fin.castLE_injective hk)

/-! ### Modulo Quantizer Definitions and Basic Properties -/

/-- Fractional part $x/\varepsilon - \lfloor x/\varepsilon \rfloor \in [0, 1)$ used as the
upward-rounding probability in the 1D modulo quantizer $Q_{\mathrm{M}}$. -/
noncomputable def moduloFrac (ε x : ℝ) : ℝ :=
  x / ε - (Int.floor (x / ε) : ℝ)

/-- Unfolding lemma for `moduloFrac`. -/
theorem moduloFrac_def (ε x : ℝ) :
    moduloFrac ε x = x / ε - (Int.floor (x / ε) : ℝ) := by rfl

/-- `moduloFrac` equals `Int.fract (x / ε)`. -/
theorem moduloFrac_eq_fract (ε x : ℝ) :
    moduloFrac ε x = Int.fract (x / ε) := by rfl

/-- Nonnegativity of `moduloFrac`. -/
theorem moduloFrac_nonneg (ε x : ℝ) : 0 ≤ moduloFrac ε x := by
  rw [moduloFrac_def]; linarith [Int.floor_le (x / ε)]

/-- Strict upper bound `moduloFrac ε x < 1`. -/
theorem moduloFrac_lt_one (ε x : ℝ) : moduloFrac ε x < 1 := by
  rw [moduloFrac_def]; linarith [Int.lt_floor_add_one (x / ε)]

/-- Membership `moduloFrac ε x ∈ Set.Ico 0 1`. -/
theorem moduloFrac_mem_Ico (ε x : ℝ) : moduloFrac ε x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨moduloFrac_nonneg ε x, moduloFrac_lt_one ε x⟩

/-- Membership `moduloFrac ε x ∈ Set.Icc 0 1`. -/
theorem moduloFrac_mem_Icc (ε x : ℝ) : moduloFrac ε x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ico_subset_Icc_self (moduloFrac_mem_Ico ε x)

/-- Composition measurability of `moduloFrac`. -/
theorem measurable_moduloFrac {α : Type*} [MeasurableSpace α]
    (ε : ℝ) {x : α → ℝ} (hx : Measurable x) :
    Measurable (fun a ↦ moduloFrac ε (x a)) := by
  have heq : (fun a ↦ moduloFrac ε (x a)) = fun a ↦ x a / ε - (Int.floor (x a / ε) : ℝ) :=
    funext fun a ↦ moduloFrac_def ε (x a)
  rw [heq]
  exact (hx.div_const ε).sub
    ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
      (Int.measurable_floor.comp (hx.div_const ε)))

/-- Randomized lattice integer selected by the 1D modulo quantizer at randomness realization `u`:
`⌊x / ε⌋ + 1` if `u < moduloFrac ε x`, and `⌊x / ε⌋` otherwise. -/
noncomputable def moduloGridInt (ε x u : ℝ) : ℤ :=
  if u < moduloFrac ε x then Int.floor (x / ε) + 1 else Int.floor (x / ε)

/-- Unfolding lemma for `moduloGridInt`. -/
theorem moduloGridInt_def (ε x u : ℝ) :
    moduloGridInt ε x u =
      if u < moduloFrac ε x then Int.floor (x / ε) + 1 else Int.floor (x / ε) := by rfl

/-- When `0 ≤ u < moduloFrac ε x`, `moduloGridInt ε x u` equals `Int.ceil (x / ε)`. -/
theorem moduloGridInt_eq_ceil_of_lt {ε x u : ℝ} (hu : 0 ≤ u) (hlt : u < moduloFrac ε x) :
    moduloGridInt ε x u = Int.ceil (x / ε) := by
  rw [moduloGridInt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
  have hpos : (Int.floor (x / ε) : ℝ) < x / ε := by rw [moduloFrac_def] at hlt; linarith
  have hle : Int.ceil (x / ε) ≤ Int.floor (x / ε) + 1 :=
    Int.ceil_le.mpr (by push_cast; exact le_of_lt (Int.lt_floor_add_one (x / ε)))
  have hltc : Int.floor (x / ε) < Int.ceil (x / ε) := by
    by_contra hnot
    have h2 : (Int.ceil (x / ε) : ℝ) ≤ (Int.floor (x / ε) : ℝ) :=
      Int.cast_le.mpr (not_lt.mp hnot)
    linarith [Int.le_ceil (x / ε)]
  omega

/-- When `moduloFrac ε x ≤ u`, `moduloGridInt ε x u` equals `Int.floor (x / ε)`. -/
theorem moduloGridInt_eq_floor_of_le {ε x u : ℝ} (hle : moduloFrac ε x ≤ u) :
    moduloGridInt ε x u = Int.floor (x / ε) := by
  rw [moduloGridInt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hle))]

/-- Distance between the randomized lattice integer and `x / ε` is strictly less than `1`
whenever `0 ≤ u`. -/
theorem abs_moduloGridInt_sub_div_lt {ε x u : ℝ} (hu : 0 ≤ u) :
    |(moduloGridInt ε x u : ℝ) - x / ε| < 1 := by
  rw [moduloGridInt_def]
  have hnn : 0 ≤ moduloFrac ε x := moduloFrac_nonneg ε x
  have hlt1 : moduloFrac ε x < 1 := moduloFrac_lt_one ε x
  split_ifs with h
  · push_cast
    have hdiff : (Int.floor (x / ε) : ℝ) + 1 - x / ε = 1 - moduloFrac ε x := by
      rw [moduloFrac_def]; ring
    rw [hdiff, abs_of_pos (by linarith)]
    linarith
  · have hdiff : (Int.floor (x / ε) : ℝ) - x / ε = -moduloFrac ε x := by
      rw [moduloFrac_def]; ring
    rw [hdiff, abs_neg, abs_of_nonneg hnn]
    exact hlt1

/-- Lattice rounding error bound `|(moduloGridInt ε x u : ℝ) * ε - x| < ε` for `0 < ε`
and `0 ≤ u`. -/
theorem abs_moduloGridInt_mul_sub_lt {ε x u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    |(moduloGridInt ε x u : ℝ) * ε - x| < ε := by
  have hmul : (moduloGridInt ε x u : ℝ) * ε - x = ((moduloGridInt ε x u : ℝ) - x / ε) * ε := by
    field_simp [hε.ne']
  rw [hmul, abs_mul, abs_of_pos hε]
  simpa using mul_lt_mul_of_pos_right (abs_moduloGridInt_sub_div_lt hu) hε

/-- Composition measurability of `moduloGridInt`. -/
theorem measurable_moduloGridInt {α : Type*} [MeasurableSpace α]
    (ε : ℝ) {x u : α → ℝ} (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun a ↦ moduloGridInt ε (x a) (u a)) := by
  have heq : (fun a ↦ moduloGridInt ε (x a) (u a)) =
      fun a ↦ if u a < moduloFrac ε (x a) then
        Int.floor (x a / ε) + 1 else Int.floor (x a / ε) :=
    funext fun a ↦ moduloGridInt_def ε (x a) (u a)
  rw [heq]
  have hf2 : Measurable (fun a ↦ Int.floor (x a / ε)) :=
    Int.measurable_floor.comp (hx.div_const ε)
  exact Measurable.ite (measurableSet_lt hu (measurable_moduloFrac ε hx))
    (hf2.add measurable_const) hf2

/-- Integer coset representative `moduloGridInt ε x u % k` sent by the encoder
of $Q_{\mathrm{M}}$. -/
noncomputable def moduloEncodeInt (k : ℕ) (ε x u : ℝ) : ℤ :=
  moduloGridInt ε x u % (k : ℤ)

/-- Unfolding lemma for `moduloEncodeInt`. -/
theorem moduloEncodeInt_def (k : ℕ) (ε x u : ℝ) :
    moduloEncodeInt k ε x u = moduloGridInt ε x u % (k : ℤ) := by rfl

/-- Nonnegativity of `moduloEncodeInt` when `k ≠ 0`. -/
theorem moduloEncodeInt_nonneg (k : ℕ) [NeZero k] (ε x u : ℝ) :
    0 ≤ moduloEncodeInt k ε x u := by
  rw [moduloEncodeInt_def]
  exact Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne k))

/-- Strict upper bound `moduloEncodeInt k ε x u < k` when `k ≠ 0`. -/
theorem moduloEncodeInt_lt (k : ℕ) [NeZero k] (ε x u : ℝ) :
    moduloEncodeInt k ε x u < (k : ℤ) := by
  rw [moduloEncodeInt_def]
  exact Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (NeZero.pos k))

/-- Composition measurability of `moduloEncodeInt`. -/
theorem measurable_moduloEncodeInt {α : Type*} [MeasurableSpace α]
    (k : ℕ) (ε : ℝ) {x u : α → ℝ} (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun a ↦ moduloEncodeInt k ε (x a) (u a)) := by
  have heq : (fun a ↦ moduloEncodeInt k ε (x a) (u a)) =
      fun a ↦ moduloGridInt ε (x a) (u a) % (k : ℤ) :=
    funext fun a ↦ moduloEncodeInt_def k ε (x a) (u a)
  rw [heq]
  exact (measurable_from_top : Measurable (fun z : ℤ ↦ z % (k : ℤ))).comp
    (measurable_moduloGridInt ε hx hu)

/-- Encoded message in `Fin k` produced by the 1D modulo encoder $Q_{\mathrm{M}}^{\mathrm{e}}$. -/
noncomputable def moduloEncodeFin (k : ℕ) [NeZero k] (ε x u : ℝ) : Fin k :=
  ⟨(moduloEncodeInt k ε x u).toNat, by
    have hnn := moduloEncodeInt_nonneg k ε x u
    have hlt := moduloEncodeInt_lt k ε x u
    omega⟩

/-- Value projection lemma for `moduloEncodeFin`. -/
theorem moduloEncodeFin_val (k : ℕ) [NeZero k] (ε x u : ℝ) :
    (moduloEncodeFin k ε x u).val = (moduloEncodeInt k ε x u).toNat := by rfl

/-- Integer coercion of `(moduloEncodeFin k ε x u).val` recovers `moduloEncodeInt k ε x u`. -/
@[simp]
theorem moduloEncodeFin_val_cast (k : ℕ) [NeZero k] (ε x u : ℝ) :
    ((moduloEncodeFin k ε x u).val : ℤ) = moduloEncodeInt k ε x u := by
  rw [moduloEncodeFin_val, Int.toNat_of_nonneg (moduloEncodeInt_nonneg k ε x u)]

/-- Composition measurability of `moduloEncodeFin`. -/
theorem measurable_moduloEncodeFin {α : Type*} [MeasurableSpace α]
    (k : ℕ) [NeZero k] (ε : ℝ) {x u : α → ℝ} (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun a ↦ moduloEncodeFin k ε (x a) (u a)) := by
  have heq : (fun a ↦ moduloEncodeFin k ε (x a) (u a)) =
      (fun z : ℤ ↦ (⟨z.toNat % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k)) ∘
        fun a ↦ moduloEncodeInt k ε (x a) (u a) := by
    ext a
    have hlt := moduloEncodeInt_lt k ε (x a) (u a)
    have hnn := moduloEncodeInt_nonneg k ε (x a) (u a)
    simp [moduloEncodeFin_val,
      Nat.mod_eq_of_lt (by omega : (moduloEncodeInt k ε (x a) (u a)).toNat < k)]
  rw [heq]
  exact measurable_from_top.comp (measurable_moduloEncodeInt k ε hx hu)

/-- Coset index $z \in \mathbb{Z}$ minimizing $|(zk + m)\varepsilon - h|$ for decoder side
information $h$ and coset residue $m$. -/
noncomputable def moduloDecodeZ (k : ℕ) (ε h : ℝ) (m : ℤ) : ℤ :=
  Int.floor ((h / ε - (m : ℝ)) / (k : ℝ) + 1 / 2)

/-- Unfolding lemma for `moduloDecodeZ`. -/
theorem moduloDecodeZ_def (k : ℕ) (ε h : ℝ) (m : ℤ) :
    moduloDecodeZ k ε h m = Int.floor ((h / ε - (m : ℝ)) / (k : ℝ) + 1 / 2) := by rfl

/-- Rounding error bound `|moduloDecodeZ k ε h m - (h / ε - m) / k| ≤ 1 / 2`. -/
theorem abs_moduloDecodeZ_sub_le (k : ℕ) (ε h : ℝ) (m : ℤ) :
    |(moduloDecodeZ k ε h m : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)| ≤ 1 / 2 := by
  rw [moduloDecodeZ_def, abs_le]
  set t : ℝ := (h / ε - (m : ℝ)) / (k : ℝ)
  constructor <;> linarith [Int.floor_le (t + 1 / 2), Int.lt_floor_add_one (t + 1 / 2)]

/-- Composition measurability of `moduloDecodeZ`. -/
theorem measurable_moduloDecodeZ {α : Type*} [MeasurableSpace α]
    (k : ℕ) (ε : ℝ) {h : α → ℝ} {m : α → ℤ} (hh : Measurable h) (hm : Measurable m) :
    Measurable (fun a ↦ moduloDecodeZ k ε (h a) (m a)) := by
  have heq : (fun a ↦ moduloDecodeZ k ε (h a) (m a)) =
      fun a ↦ Int.floor ((h a / ε - (m a : ℝ)) / (k : ℝ) + 1 / 2) :=
    funext fun a ↦ moduloDecodeZ_def k ε (h a) (m a)
  rw [heq]
  have hmR : Measurable (fun a ↦ (m a : ℝ)) :=
    (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp hm
  exact Int.measurable_floor.comp
    ((((hh.div_const ε).sub hmR).div_const (k : ℝ)).add measurable_const)

/-- Decoder $Q_{\mathrm{M}}^{\mathrm{d}}(m, h)$ of the 1D modulo quantizer, guarded so that
when $\varepsilon \le 0$ it returns $h$ directly. -/
noncomputable def moduloDecode (k : ℕ) (ε h : ℝ) (m : ℤ) : ℝ :=
  if ε ≤ 0 then h else ((moduloDecodeZ k ε h m : ℝ) * (k : ℝ) + (m : ℝ)) * ε

/-- Unfolding lemma for `moduloDecode`. -/
theorem moduloDecode_def (k : ℕ) (ε h : ℝ) (m : ℤ) :
    moduloDecode k ε h m =
      if ε ≤ 0 then h else ((moduloDecodeZ k ε h m : ℝ) * (k : ℝ) + (m : ℝ)) * ε := by rfl

/-- Simplification of `moduloDecode` when `ε ≤ 0`. -/
@[simp]
theorem moduloDecode_of_nonpos {k : ℕ} {ε : ℝ} (hε : ε ≤ 0) (h : ℝ) (m : ℤ) :
    moduloDecode k ε h m = h := by
  rw [moduloDecode_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hε hn)]

/-- Evaluation of `moduloDecode` when `0 < ε`. -/
theorem moduloDecode_of_pos {k : ℕ} {ε : ℝ} (hε : 0 < ε) (h : ℝ) (m : ℤ) :
    moduloDecode k ε h m = ((moduloDecodeZ k ε h m : ℝ) * (k : ℝ) + (m : ℝ)) * ε := by
  rw [moduloDecode_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hε))]

/-- Composition measurability of `moduloDecode`. -/
theorem measurable_moduloDecode {α : Type*} [MeasurableSpace α]
    (k : ℕ) (ε : ℝ) {h : α → ℝ} {m : α → ℤ} (hh : Measurable h) (hm : Measurable m) :
    Measurable (fun a ↦ moduloDecode k ε (h a) (m a)) := by
  by_cases hε : ε ≤ 0
  · have heq : (fun a ↦ moduloDecode k ε (h a) (m a)) = h :=
      funext fun a ↦ moduloDecode_of_nonpos hε (h a) (m a)
    rw [heq]; exact hh
  · have hε' : 0 < ε := not_le.mp hε
    have heq : (fun a ↦ moduloDecode k ε (h a) (m a)) =
        fun a ↦ ((moduloDecodeZ k ε (h a) (m a) : ℝ) * (k : ℝ) + (m a : ℝ)) * ε :=
      funext fun a ↦ moduloDecode_of_pos hε' (h a) (m a)
    rw [heq]
    have hz : Measurable (fun a ↦ (moduloDecodeZ k ε (h a) (m a) : ℝ)) :=
      (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
        (measurable_moduloDecodeZ k ε hh hm)
    have hmR : Measurable (fun a ↦ (m a : ℝ)) :=
      (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp hm
    exact ((hz.mul measurable_const).add hmR).mul measurable_const

/-- Full 1D modulo quantizer $Q_{\mathrm{M}}(x, h, u)$, returning $h$ when $\varepsilon \le 0$
and decoding `moduloEncodeFin k ε x u` with side information $h$ when $\varepsilon > 0$. -/
noncomputable def moduloQuantize (k : ℕ) [NeZero k] (ε h x u : ℝ) : ℝ :=
  if ε ≤ 0 then h else moduloDecode k ε h ((moduloEncodeFin k ε x u).val : ℤ)

/-- Unfolding lemma for `moduloQuantize`. -/
theorem moduloQuantize_def (k : ℕ) [NeZero k] (ε h x u : ℝ) :
    moduloQuantize k ε h x u =
      if ε ≤ 0 then h else moduloDecode k ε h ((moduloEncodeFin k ε x u).val : ℤ) := by rfl

/-- Simplification of `moduloQuantize` when `ε ≤ 0`. -/
@[simp]
theorem moduloQuantize_of_nonpos {k : ℕ} [NeZero k] {ε : ℝ} (hε : ε ≤ 0) (h x u : ℝ) :
    moduloQuantize k ε h x u = h := by
  rw [moduloQuantize_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hε hn)]

/-- Evaluation of `moduloQuantize` when `0 < ε`. -/
theorem moduloQuantize_of_pos {k : ℕ} [NeZero k] {ε : ℝ} (hε : 0 < ε) (h x u : ℝ) :
    moduloQuantize k ε h x u = moduloDecode k ε h ((moduloEncodeFin k ε x u).val : ℤ) := by
  rw [moduloQuantize_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hε))]

/-- Direct expression of `moduloQuantize` in terms of `moduloDecode` and `moduloEncodeInt`. -/
theorem moduloQuantize_eq_moduloDecode (k : ℕ) [NeZero k] (ε h x u : ℝ) :
    moduloQuantize k ε h x u = moduloDecode k ε h (moduloEncodeInt k ε x u) := by
  by_cases hε : ε ≤ 0
  · simp [hε]
  · rw [moduloQuantize_of_pos (not_le.mp hε), moduloEncodeFin_val_cast]

/-- Composition measurability of `moduloQuantize`: if `h`, `x`, and `u` are measurable functions
into `ℝ`, then `fun a ↦ moduloQuantize k ε (h a) (x a) (u a)` is measurable. -/
theorem measurable_moduloQuantize_comp {α : Type*} [MeasurableSpace α]
    (k : ℕ) [NeZero k] (ε : ℝ) {h x u : α → ℝ}
    (hh : Measurable h) (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun a ↦ moduloQuantize k ε (h a) (x a) (u a)) := by
  have heq : (fun a ↦ moduloQuantize k ε (h a) (x a) (u a)) =
      fun a ↦ moduloDecode k ε (h a) (moduloEncodeInt k ε (x a) (u a)) :=
    funext fun a ↦ moduloQuantize_eq_moduloDecode k ε (h a) (x a) (u a)
  rw [heq]
  exact measurable_moduloDecode k ε hh (measurable_moduloEncodeInt k ε hx hu)

/-- Measurability of `u ↦ moduloQuantize k ε h x u` for fixed parameters. -/
theorem measurable_moduloQuantize_u (k : ℕ) [NeZero k] (ε h x : ℝ) :
    Measurable (fun u : ℝ ↦ moduloQuantize k ε h x u) :=
  measurable_moduloQuantize_comp k ε measurable_const measurable_const measurable_id

/-! ### Closest-Point Bound, Exactness, Unbiasedness, and Variance -/

/-- Unconditional closest-point bound in $\mathbb{Z}_{m, \varepsilon}$: for any $k \ge 1$ and
$\varepsilon \ge 0$, the decoded point lies within $k \varepsilon / 2$ of the side
information $h$. -/
theorem abs_moduloDecode_sub_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ℝ) (m : ℤ) :
    |moduloDecode k ε h m - h| ≤ (k : ℝ) * ε / 2 := by
  rcases hε.eq_or_lt with rfl | hεpos
  · simp
  · rw [moduloDecode_of_pos hεpos]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hdiff : ((moduloDecodeZ k ε h m : ℝ) * (k : ℝ) + (m : ℝ)) * ε - h =
        ((moduloDecodeZ k ε h m : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)) * ((k : ℝ) * ε) := by
      field_simp [hεpos.ne', hkpos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (mul_pos hkpos hεpos)]
    calc
      |(moduloDecodeZ k ε h m : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)| * ((k : ℝ) * ε) ≤
          (1 / 2) * ((k : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right (abs_moduloDecodeZ_sub_le k ε h m)
          (mul_pos hkpos hεpos).le
      _ = (k : ℝ) * ε / 2 := by ring

/-- `moduloDecode` achieves the minimum distance to `h` over the coset lattice
$\mathbb{Z}_{m, \varepsilon} = \{(zk + m)\varepsilon : z \in \mathbb{Z}\}$. -/
theorem moduloDecode_closest {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ℝ) (m z : ℤ) :
    |moduloDecode k ε h m - h| ≤ |((z : ℝ) * (k : ℝ) + (m : ℝ)) * ε - h| := by
  rcases hε.eq_or_lt with rfl | hεpos
  · simp
  · by_cases hz : z = moduloDecodeZ k ε h m
    · subst hz; rw [moduloDecode_of_pos hεpos]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
      have hzdist : (1 : ℝ) ≤ |(z : ℝ) - (moduloDecodeZ k ε h m : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hz)
      have htri : (1 : ℝ) ≤
          |(z : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)| +
            |(moduloDecodeZ k ε h m : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)| := by
        calc
          (1 : ℝ) ≤ |(z : ℝ) - (moduloDecodeZ k ε h m : ℝ)| := hzdist
          _ = |((z : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)) -
              ((moduloDecodeZ k ε h m : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ))| := by ring_nf
          _ ≤ _ := abs_sub _ _
      have hzlower : (1 / 2 : ℝ) ≤ |(z : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)| := by
        linarith [abs_moduloDecodeZ_sub_le k ε h m]
      have hdiff : ((z : ℝ) * (k : ℝ) + (m : ℝ)) * ε - h =
          ((z : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)) * ((k : ℝ) * ε) := by
        field_simp [hεpos.ne', hkpos.ne']; ring
      calc
        |moduloDecode k ε h m - h| ≤ (k : ℝ) * ε / 2 := abs_moduloDecode_sub_le hk hε h m
        _ = (1 / 2) * ((k : ℝ) * ε) := by ring
        _ ≤ |(z : ℝ) - (h / ε - (m : ℝ)) / (k : ℝ)| * ((k : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hzlower (mul_pos hkpos hεpos).le
        _ = |((z : ℝ) * (k : ℝ) + (m : ℝ)) * ε - h| := by
          rw [hdiff, abs_mul, abs_of_pos (mul_pos hkpos hεpos)]

/-- Unconditional deviation bound `|moduloQuantize k ε h x u - h| ≤ k * ε / 2`. -/
theorem abs_moduloQuantize_sub_h_le (k : ℕ) [NeZero k] {ε : ℝ} (hε : 0 ≤ ε)
    (h x u : ℝ) :
    |moduloQuantize k ε h x u - h| ≤ (k : ℝ) * ε / 2 := by
  rw [moduloQuantize_eq_moduloDecode]
  exact abs_moduloDecode_sub_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)) hε h _

/-- Unconditional deviation bound `|moduloQuantize k ε h x u - h| ≤ k * ε`. -/
theorem abs_moduloQuantize_sub_h_le_mul (k : ℕ) [NeZero k] {ε : ℝ} (hε : 0 ≤ ε)
    (h x u : ℝ) :
    |moduloQuantize k ε h x u - h| ≤ (k : ℝ) * ε := by
  linarith [abs_moduloQuantize_sub_h_le k hε h x u,
    mul_nonneg (Nat.cast_nonneg k) hε]

/-- Unconditional integrability of `u ↦ moduloQuantize k ε h x u` on `unitIntervalMeasure`. -/
theorem integrable_moduloQuantize (k : ℕ) [NeZero k] (ε h x : ℝ) :
    Integrable (fun u : ℝ ↦ moduloQuantize k ε h x u) unitIntervalMeasure := by
  by_cases hε : ε ≤ 0
  · have hconst : (fun u : ℝ ↦ moduloQuantize k ε h x u) = fun _ ↦ h :=
      funext fun u ↦ moduloQuantize_of_nonpos hε h x u
    rw [hconst]; exact integrable_const h
  · refine Integrable.of_bound (measurable_moduloQuantize_u k ε h x).aestronglyMeasurable
      (|h| + (k : ℝ) * ε / 2) (ae_of_all _ fun u ↦ ?_)
    have htri : |moduloQuantize k ε h x u| ≤ |moduloQuantize k ε h x u - h| + |h| := by
      calc |moduloQuantize k ε h x u| = |(moduloQuantize k ε h x u - h) + h| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [Real.norm_eq_abs]
    linarith [abs_moduloQuantize_sub_h_le k (not_le.mp hε).le h x u]

/-- Unconditional integrability of `u ↦ (moduloQuantize k ε h x u - x) ^ 2` on
`unitIntervalMeasure`. -/
theorem integrable_moduloQuantize_sub_sq (k : ℕ) [NeZero k] (ε h x : ℝ) :
    Integrable (fun u : ℝ ↦ (moduloQuantize k ε h x u - x) ^ 2) unitIntervalMeasure := by
  by_cases hε : ε ≤ 0
  · have hconst : (fun u : ℝ ↦ (moduloQuantize k ε h x u - x) ^ 2) = fun _ ↦ (h - x) ^ 2 :=
      funext fun u ↦ by rw [moduloQuantize_of_nonpos hε h x u]
    rw [hconst]; exact integrable_const _
  · have hmeas : Measurable (fun u : ℝ ↦ (moduloQuantize k ε h x u - x) ^ 2) :=
      ((measurable_moduloQuantize_u k ε h x).sub measurable_const).pow_const 2
    let B : ℝ := (k : ℝ) * ε / 2 + |h - x|
    refine Integrable.of_bound hmeas.aestronglyMeasurable (B ^ 2) (ae_of_all _ fun u ↦ ?_)
    have hq : |moduloQuantize k ε h x u - x| ≤ B := by
      have htri : |moduloQuantize k ε h x u - x| ≤
          |moduloQuantize k ε h x u - h| + |h - x| := by
        calc |moduloQuantize k ε h x u - x| =
              |(moduloQuantize k ε h x u - h) + (h - x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hsub := abs_moduloQuantize_sub_h_le k (not_le.mp hε).le h x u
      dsimp [B]; linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hq 2

/-- Under the modulo-quantizer spacing condition `2 * (ε + Δ') ≤ k * ε` and `|x - h| ≤ Δ'`,
decoding with side information `h` recovers the exact randomized lattice point
`moduloGridInt ε x u * ε` for all `u ∈ [0, 1)`. -/
theorem moduloQuantize_eq_grid {k : ℕ} [NeZero k] {ε Δ' x h u : ℝ}
    (hε : 0 < ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ')
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    moduloQuantize k ε h x u = (moduloGridInt ε x u : ℝ) * ε := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  set g : ℤ := moduloGridInt ε x u
  set m : ℤ := moduloEncodeInt k ε x u
  set z : ℤ := moduloDecodeZ k ε h m
  have hg_lt : |(g : ℝ) * ε - h| < (k : ℝ) * ε / 2 := by
    have htri : |(g : ℝ) * ε - h| ≤ |(g : ℝ) * ε - x| + |x - h| := by
      calc |(g : ℝ) * ε - h| = |((g : ℝ) * ε - x) + (x - h)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith [abs_moduloGridInt_mul_sub_lt (x := x) hε hu.1]
  have hdiff_lt : |moduloQuantize k ε h x u - (g : ℝ) * ε| < (k : ℝ) * ε := by
    have htri : |moduloQuantize k ε h x u - (g : ℝ) * ε| ≤
        |moduloQuantize k ε h x u - h| + |h - (g : ℝ) * ε| := by
      calc |moduloQuantize k ε h x u - (g : ℝ) * ε| =
            |(moduloQuantize k ε h x u - h) + (h - (g : ℝ) * ε)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_sub_comm h ((g : ℝ) * ε)] at htri
    linarith [abs_moduloQuantize_sub_h_le k hε.le h x u]
  have hmod : (m : ℤ) + (k : ℤ) * (g / (k : ℤ)) = g := Int.emod_add_mul_ediv g (k : ℤ)
  set d : ℤ := z - g / (k : ℤ)
  have hzd : z * (k : ℤ) + m - g = d * (k : ℤ) := by
    calc z * (k : ℤ) + m - g = z * (k : ℤ) + m - (m + (k : ℤ) * (g / (k : ℤ))) := by rw [hmod]
      _ = d * (k : ℤ) := by dsimp [d]; ring
  have hreal : moduloQuantize k ε h x u - (g : ℝ) * ε = (d : ℝ) * ((k : ℝ) * ε) := by
    rw [moduloQuantize_eq_moduloDecode, moduloDecode_of_pos hε]
    have hcast : ((z : ℝ) * (k : ℝ) + (m : ℝ) - (g : ℝ)) = (d : ℝ) * (k : ℝ) := by
      exact_mod_cast hzd
    calc ((z : ℝ) * (k : ℝ) + (m : ℝ)) * ε - (g : ℝ) * ε =
          ((z : ℝ) * (k : ℝ) + (m : ℝ) - (g : ℝ)) * ε := by ring
      _ = (d : ℝ) * ((k : ℝ) * ε) := by rw [hcast]; ring
  rw [hreal, abs_mul, abs_of_pos (mul_pos hkpos hε)] at hdiff_lt
  have hd_lt : |(d : ℝ)| < 1 := by nlinarith [mul_pos hkpos hε]
  have hd_zero : d = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hd_lt)
  exact sub_eq_zero.mp (by rw [hreal, hd_zero]; simp)

/-- Almost-everywhere exactness on `unitIntervalMeasure`: `moduloQuantize k ε h x u` equals
`moduloGridInt ε x u * ε` almost surely. -/
theorem moduloQuantize_eq_grid_ae {k : ℕ} [NeZero k] {ε Δ' x h : ℝ}
    (hε : 0 < ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ') :
    ∀ᵐ u ∂unitIntervalMeasure, moduloQuantize k ε h x u = (moduloGridInt ε x u : ℝ) * ε := by
  filter_upwards [ae_unitIntervalMeasure_mem] with u hu
  exact moduloQuantize_eq_grid hε hk hxh hu

/-- Pointwise strict quantization error bound `|moduloQuantize k ε h x u - x| < ε` for
`0 < ε`, `2 * (ε + Δ') ≤ k * ε`, `|x - h| ≤ Δ'`, and `u ∈ [0, 1)`. -/
theorem abs_moduloQuantize_sub_lt {k : ℕ} [NeZero k] {ε Δ' x h u : ℝ}
    (hε : 0 < ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ')
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    |moduloQuantize k ε h x u - x| < ε := by
  rw [moduloQuantize_eq_grid hε hk hxh hu]
  exact abs_moduloGridInt_mul_sub_lt hε hu.1

/-- Non-strict quantization error bound `|moduloQuantize k ε h x u - x| ≤ ε`, including the
degenerate `ε = 0` case (where `|x - h| ≤ Δ'` and `2 * Δ' ≤ 0` force `x = h`). -/
theorem abs_moduloQuantize_sub_le {k : ℕ} [NeZero k] {ε Δ' x h u : ℝ}
    (hε : 0 ≤ ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ')
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    |moduloQuantize k ε h x u - x| ≤ ε := by
  rcases hε.eq_or_lt with rfl | hεpos
  · have hΔ : Δ' ≤ 0 := by linarith
    have hzero : x = h :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_trans hxh hΔ) (abs_nonneg _)))
    subst hzero; simp
  · exact le_of_lt (abs_moduloQuantize_sub_lt hεpos hk hxh hu)

/-- Almost-everywhere strict quantization error bound on `unitIntervalMeasure`. -/
theorem abs_moduloQuantize_sub_lt_ae {k : ℕ} [NeZero k] {ε Δ' x h : ℝ}
    (hε : 0 < ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ') :
    ∀ᵐ u ∂unitIntervalMeasure, |moduloQuantize k ε h x u - x| < ε := by
  filter_upwards [ae_unitIntervalMeasure_mem] with u hu
  exact abs_moduloQuantize_sub_lt hε hk hxh hu

/-- Unbiasedness of the 1D modulo quantizer: under `2 * (ε + Δ') ≤ k * ε` and `|x - h| ≤ Δ'`,
`∫ u, moduloQuantize k ε h x u ∂unitIntervalMeasure = x`. -/
theorem integral_moduloQuantize {k : ℕ} [NeZero k] {ε Δ' x h : ℝ}
    (hε : 0 ≤ ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ') :
    (∫ u : ℝ, moduloQuantize k ε h x u ∂unitIntervalMeasure) = x := by
  rcases hε.eq_or_lt with rfl | hεpos
  · have hΔ : Δ' ≤ 0 := by linarith
    have hzero : x = h :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_trans hxh hΔ) (abs_nonneg _)))
    subst hzero; simp [integral_const]
  · set p : ℝ := moduloFrac ε x
    set q : ℝ := (Int.floor (x / ε) : ℝ)
    have hae : (fun u : ℝ ↦ moduloQuantize k ε h x u) =ᵐ[unitIntervalMeasure]
        (fun u : ℝ ↦ if u < p then (q + 1) * ε else q * ε) := by
      filter_upwards [moduloQuantize_eq_grid_ae hεpos hk hxh] with u hu
      rw [hu, moduloGridInt_def]
      split_ifs <;> push_cast <;> rfl
    rw [integral_congr_ae hae, integral_unitIntervalMeasure_ite_lt (moduloFrac_mem_Icc ε x)]
    have hxp : q + p = x / ε := by dsimp [p, q]; rw [moduloFrac_def]; ring
    calc p * ((q + 1) * ε) + (1 - p) * (q * ε) = (q + p) * ε := by ring
      _ = (x / ε) * ε := by rw [hxp]
      _ = x := div_mul_cancel₀ x hεpos.ne'

/-- Exact second moment of the quantization error:
`∫ u, (moduloQuantize k ε h x u - x) ^ 2 ∂unitIntervalMeasure = p * (1 - p) * ε ^ 2`
where `p = moduloFrac ε x`. -/
theorem integral_moduloQuantize_sub_sq {k : ℕ} [NeZero k] {ε Δ' x h : ℝ}
    (hε : 0 ≤ ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ') :
    (∫ u : ℝ, (moduloQuantize k ε h x u - x) ^ 2 ∂unitIntervalMeasure) =
      moduloFrac ε x * (1 - moduloFrac ε x) * ε ^ 2 := by
  rcases hε.eq_or_lt with rfl | hεpos
  · have hΔ : Δ' ≤ 0 := by linarith
    have hzero : x = h :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_trans hxh hΔ) (abs_nonneg _)))
    subst hzero; simp
  · set p : ℝ := moduloFrac ε x
    have hqx : (Int.floor (x / ε) : ℝ) * ε - x = -(p * ε) := by
      have hp : p = x / ε - (Int.floor (x / ε) : ℝ) := moduloFrac_def ε x
      have := congrArg (· * ε) hp
      rw [sub_mul, div_mul_cancel₀ _ hεpos.ne'] at this
      linarith
    have hae : (fun u : ℝ ↦ (moduloQuantize k ε h x u - x) ^ 2) =ᵐ[unitIntervalMeasure]
        (fun u : ℝ ↦ if u < p then ((1 - p) * ε) ^ 2 else (p * ε) ^ 2) := by
      filter_upwards [moduloQuantize_eq_grid_ae hεpos hk hxh] with u hu
      rw [hu, moduloGridInt_def]
      split_ifs
      · have hmul : ((Int.floor (x / ε) + 1 : ℤ) : ℝ) * ε - x = (1 - p) * ε := by
          push_cast; linarith [hqx]
        rw [hmul]
      · rw [hqx, neg_sq]
    rw [integral_congr_ae hae, integral_unitIntervalMeasure_ite_lt (moduloFrac_mem_Icc ε x)]
    ring

/-- Variance bound `∫ u, (moduloQuantize k ε h x u - x) ^ 2 ∂unitIntervalMeasure ≤ ε ^ 2 / 4`
for the 1D modulo quantizer. -/
theorem integral_moduloQuantize_sub_sq_le {k : ℕ} [NeZero k] {ε Δ' x h : ℝ}
    (hε : 0 ≤ ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ') :
    (∫ u : ℝ, (moduloQuantize k ε h x u - x) ^ 2 ∂unitIntervalMeasure) ≤ ε ^ 2 / 4 := by
  rw [integral_moduloQuantize_sub_sq hε hk hxh]
  have hp : moduloFrac ε x * (1 - moduloFrac ε x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (moduloFrac ε x - 1 / 2)]
  calc moduloFrac ε x * (1 - moduloFrac ε x) * ε ^ 2 ≤ (1 / 4) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hp (sq_nonneg ε)
    _ = ε ^ 2 / 4 := by ring

/-- Coarser variance bound
`∫ u, (moduloQuantize k ε h x u - x) ^ 2 ∂unitIntervalMeasure ≤ ε ^ 2`. -/
theorem integral_moduloQuantize_sub_sq_le_sq {k : ℕ} [NeZero k] {ε Δ' x h : ℝ}
    (hε : 0 ≤ ε) (hk : 2 * (ε + Δ') ≤ (k : ℝ) * ε) (hxh : |x - h| ≤ Δ') :
    (∫ u : ℝ, (moduloQuantize k ε h x u - x) ^ 2 ∂unitIntervalMeasure) ≤ ε ^ 2 := by
  linarith [integral_moduloQuantize_sub_sq_le hε hk hxh, sq_nonneg ε]

end Papers.arxiv_2102_02525
