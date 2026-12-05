module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lampel, Alex Alvarado, Frans M. J.
   Willems, "Orthogonal Time Frequency Space Modulation: A Discrete Zak Transform Approach",
   arXiv:2106.12828 (v1), https://arxiv.org/abs/2106.12828, DOI:
   https://doi.org/10.3390/e24121704. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Core Definitions for Discrete Zak Transform and OTFS Modulation

Foundational discrete harmonic-analysis definitions for `arXiv:2106.12828v1` (Section 2.1):
the discrete Zak transform (DZT), downsampled subsequences, unitary DFT/IDFT, Kronecker and
periodic Dirac deltas, polar principal phase, periodic sequence inner product, circular
convolution, and time-frequency shift operators, together with canonical bridges to Mathlib's
`ZMod.dft` and `ZMod.unitaryDFT` / `ZMod.cyclicConv`.

## Main declarations

* `dzt`, `downsample`, `dft`, `idft`: Discrete Zak transform `Z_x^{(L,K)}`, downsampled
  sequence `x^{(n,L)}`, and unitary DFT/IDFT.
* `kroneckerDelta`, `periodicDelta`, `sum_exp_neg_two_pi_I_mul_div`: Kronecker and periodic
  delta sequences and the root-of-unity orthogonality identity.
* `principalPhase`, `norm_mul_exp_principalPhase`: polar representation with phase in `[-π, π)`.
* `idzt_time`, `idzt_time_shift`, `dzt_periodic_right`, `dzt_quasiPeriodic_left`: inversion,
  periodicity, and quasi-periodicity of the DZT.
* `dzt_one_right`, `dzt_one_left`, `dzt_one_left_zero`, `dft_circularShift`,
  `dzt_one_left_eq_exp_mul_dft`, `idft_from_dzt`: `K = 1` and `L = 1` specializations.
* `seqInner`, `circConv`, `tfShift`, `dft_eq_unitaryDFT`, `circConv_eq_cyclicConv`,
  `dft_circConv`: signal inner product, circular convolution, time-frequency shifts, and
  canonical `ZMod` bridges.

## Source correspondence

* `DZT.tex`: `eq:DZT`, `eq:IDZTtime`, `eq:delta_train`, polar phase (`DZT.tex:25-27`),
  `eq:dzt_K1`, `eq:dzt_dft`, `eq:DFT`, `eq:DFT_1`, `eq:DFT_shift`, `eq:DFT_shifted`, `eq:IDFT`,
  `eq:periodic`, `eq:quasi_periodic`, `eq:IDZT2`, `eq:DZTproductInv`, `eq:convProp`.
* `overlay.tex`: `eq:OFDM_mod`, `eq:ofdm_analysis`.

## Formalization notes

None in this module (see `README.md ## Formalization Notes` for downstream items).
-/

public section

open scoped BigOperators InnerProductSpace ComplexConjugate Real ZMod

namespace Papers.arxiv_2106_12828

private lemma sum_zmod_eq_sum_range {M : ℕ} [NeZero M] {α : Type*} [AddCommMonoid α]
    (f : ZMod M → α) : ∑ j : ZMod M, f j = ∑ j ∈ Finset.range M, f (j : ZMod M) := by
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun _ _ _ _ h ↦ ZMod.val_injective M h)
    (fun i hi ↦ ⟨i, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
    (fun x _ ↦ ?_)
  rw [ZMod.natCast_zmod_val]

section PhaseAndDeltas

/-- Unimodular complex exponential `exp (2π i a / M)`. -/
noncomputable def expPhase (M : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ))

theorem expPhase_def (M : ℕ) (a : ℤ) :
    expPhase M a = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ)) := by rfl

@[simp]
theorem expPhase_zero (M : ℕ) : expPhase M 0 = 1 := by simp [expPhase]

theorem expPhase_add (M : ℕ) (a b : ℤ) :
    expPhase M (a + b) = expPhase M a * expPhase M b := by
  simp only [expPhase, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem expPhase_neg (M : ℕ) (a : ℤ) :
    expPhase M (-a) = star (expPhase M a) := by
  rw [expPhase, expPhase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

theorem expPhase_sub (M : ℕ) (a b : ℤ) :
    expPhase M (a - b) = expPhase M a * star (expPhase M b) := by
  rw [sub_eq_add_neg, expPhase_add, expPhase_neg]

theorem expPhase_eq_stdAddChar (M : ℕ) [NeZero M] (a : ℤ) :
    expPhase M a = ZMod.stdAddChar (a : ZMod M) := by
  rw [expPhase, ZMod.stdAddChar_coe]

theorem expPhase_neg_eq_stdAddChar (M : ℕ) [NeZero M] (a : ℤ) :
    expPhase M (-a) = ZMod.stdAddChar (-(a : ZMod M)) := by
  rw [expPhase_eq_stdAddChar, Int.cast_neg]

theorem expPhase_add_mul_period (M : ℕ) [NeZero M] (a q : ℤ) :
    expPhase M (a + q * M) = expPhase M a := by
  simp only [expPhase_eq_stdAddChar, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, add_zero]

theorem expPhase_mul_period (M : ℕ) [NeZero M] (q : ℤ) :
    expPhase M (q * M) = 1 := by
  simpa using expPhase_add_mul_period M 0 q

theorem expPhase_mul_left_cancel {M : ℕ} (a : ℤ) :
    expPhase M a * expPhase M (-a) = 1 := by
  rw [← expPhase_add, add_neg_cancel, expPhase_zero]

/-- Discrete Kronecker delta `δ[n]` on `ℤ`: `1` if `n = 0`, else `0`. -/
def kroneckerDelta (n : ℤ) : ℂ := if n = 0 then 1 else 0

theorem kroneckerDelta_def (n : ℤ) :
    kroneckerDelta n = if n = 0 then 1 else 0 := by rfl

theorem kroneckerDelta_zero : kroneckerDelta 0 = 1 := by simp [kroneckerDelta]

@[simp]
theorem kroneckerDelta_apply (n : ℤ) :
    kroneckerDelta n = if n = 0 then 1 else 0 := by rfl

/-- `M`-periodic discrete Dirac comb `∑ m : ℤ, δ[l - m * M]`, i.e. `1` iff `(M : ℤ) ∣ l`. -/
def periodicDelta (M : ℕ) (l : ℤ) : ℂ := if (M : ℤ) ∣ l then 1 else 0

theorem periodicDelta_def (M : ℕ) (l : ℤ) :
    periodicDelta M l = if (M : ℤ) ∣ l then 1 else 0 := by rfl

@[simp]
theorem periodicDelta_apply (M : ℕ) (l : ℤ) :
    periodicDelta M l = if (M : ℤ) ∣ l then 1 else 0 := by rfl

theorem hasSum_kroneckerDelta_eq_periodicDelta (M : ℕ) [NeZero M] (l : ℤ) :
    HasSum (fun m : ℤ ↦ kroneckerDelta (l - m * M)) (periodicDelta M l) := by
  have hM : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne M)
  by_cases hdiv : (M : ℤ) ∣ l
  · obtain ⟨q, rfl⟩ := hdiv
    rw [periodicDelta_apply]
    simp only [dvd_mul_right, ↓reduceIte]
    have hsingle : (fun m : ℤ ↦ kroneckerDelta ((M : ℤ) * q - m * (M : ℤ))) =
        fun m ↦ if m = q then (1 : ℂ) else 0 := by
      ext m
      by_cases hm : m = q
      · subst hm; simp [mul_comm]
      · have hne : (M : ℤ) * q - m * (M : ℤ) ≠ 0 := by
          intro heq
          have : (M : ℤ) * (q - m) = 0 := by linear_combination heq
          rcases mul_eq_zero.mp this with h0 | h0
          · exact hM h0
          · exact hm (sub_eq_zero.mp h0).symm
        simp [kroneckerDelta_apply, hne, hm]
    rw [hsingle]
    exact hasSum_ite_eq q (1 : ℂ)
  · rw [periodicDelta_apply]
    simp only [hdiv, ↓reduceIte]
    have hzero : (fun m : ℤ ↦ kroneckerDelta (l - m * (M : ℤ))) = 0 := by
      ext m
      have hne : l - m * (M : ℤ) ≠ 0 := by
        intro heq
        exact hdiv ⟨m, by linear_combination heq⟩
      simp [kroneckerDelta_apply, hne]
    rw [hzero]
    exact hasSum_zero

/-- Root-of-unity orthogonality (`eq:delta_train`):
`∑ k ∈ Finset.range K, exp (-2π i l k / K) = K * periodicDelta K l`. -/
theorem sum_exp_neg_two_pi_I_mul_div (K : ℕ) [NeZero K] (l : ℤ) :
    ∑ k ∈ Finset.range K,
      Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (K : ℂ))) =
        (K : ℂ) * periodicDelta K l := by
  have hsum_zmod :
      ∑ k ∈ Finset.range K,
        Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (K : ℂ))) =
        ∑ k : ZMod K, ZMod.stdAddChar ((-(l : ZMod K)) * k) := by
    rw [sum_zmod_eq_sum_range (fun k : ZMod K ↦ ZMod.stdAddChar ((-(l : ZMod K)) * k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show -(2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (K : ℂ)) =
        2 * Real.pi * Complex.I * ((-(l * (k : ℤ)) : ℤ) : ℂ) / (K : ℂ) by push_cast; ring,
      ← ZMod.stdAddChar_coe]
    simp
  rw [hsum_zmod, periodicDelta_apply]
  by_cases hdiv : (K : ℤ) ∣ l
  · have hl0 : (l : ZMod K) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd l K).mpr hdiv
    simp [hl0, hdiv, ZMod.card]
  · have hl0 : -(l : ZMod K) ≠ 0 := by
      rw [neg_ne_zero]
      exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd l K).mp hdiv
    have h0 := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar K hl0)
    simp only [AddChar.mulShift_apply] at h0
    simp only [hdiv, ↓reduceIte, mul_zero]
    exact h0

/-- Positive-exponent root-of-unity orthogonality:
`∑ k ∈ Finset.range K, exp (2π i l k / K) = K * periodicDelta K l`. -/
theorem sum_exp_pos_two_pi_I_mul_div (K : ℕ) [NeZero K] (l : ℤ) :
    ∑ k ∈ Finset.range K,
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (K : ℂ)) =
        (K : ℂ) * periodicDelta K l := by
  have h := sum_exp_neg_two_pi_I_mul_div K (-l)
  have hdiv : (K : ℤ) ∣ -l ↔ (K : ℤ) ∣ l := dvd_neg
  simpa only [Int.cast_neg, mul_neg, neg_mul, neg_div, neg_neg, periodicDelta_apply, hdiv] using h

/-- Principal polar phase in `[-π, π)`, matching `DZT.tex:25-27` (`-1` maps to `-π`). -/
noncomputable def principalPhase (z : ℂ) : ℝ :=
  if Complex.arg z = Real.pi then -Real.pi else Complex.arg z

theorem principalPhase_def (z : ℂ) :
    principalPhase z = if Complex.arg z = Real.pi then -Real.pi else Complex.arg z := by rfl

theorem principalPhase_mem_Ico (z : ℂ) :
    principalPhase z ∈ Set.Ico (-Real.pi) Real.pi := by
  rw [principalPhase_def]
  split_ifs with h
  · exact ⟨le_rfl, neg_lt_self Real.pi_pos⟩
  · have hlt := Complex.neg_pi_lt_arg z
    have hle := Complex.arg_le_pi z
    exact ⟨hlt.le, lt_of_le_of_ne hle h⟩

theorem norm_mul_exp_principalPhase (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * (principalPhase z : ℂ)) = z := by
  rw [principalPhase_def]
  split_ifs with h
  · have hexp : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      rw [Complex.ofReal_neg, mul_neg, mul_comm Complex.I, Complex.exp_neg_pi_mul_I,
        Complex.exp_pi_mul_I]
    rw [hexp, ← h, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  · rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

end PhaseAndDeltas

section CoreTransforms

/-- Downsampled subsequence `x^{(n,L)}[l] = x[n + l L]` (`DZT.tex:6-8`). -/
def downsample (L : ℕ) (n : ℤ) (x : ℤ → ℂ) (l : ℤ) : ℂ :=
  x (n + l * L)

theorem downsample_def (L : ℕ) (n : ℤ) (x : ℤ → ℂ) :
    downsample L n x = fun l ↦ x (n + l * L) := by rfl

@[simp]
theorem downsample_apply (L : ℕ) (n : ℤ) (x : ℤ → ℂ) (l : ℤ) :
    downsample L n x l = x (n + l * L) := by rfl

theorem downsample_periodic {L K : ℕ} {x : ℤ → ℂ} (hx : Function.Periodic x (K * L : ℤ))
    (n : ℤ) : Function.Periodic (downsample L n x) (K : ℤ) := by
  intro l
  simp only [downsample_apply]
  have harg : n + (l + (K : ℤ)) * (L : ℤ) = (n + l * (L : ℤ)) + (K * L : ℤ) := by ring
  rw [harg]
  exact hx (n + l * L)

/-- Discrete Zak Transform `Z_x^{(L,K)}[n,k]` (`DZT.tex:6`, `eq:DZT`). -/
noncomputable def dzt (L K : ℕ) (x : ℤ → ℂ) (n k : ℤ) : ℂ :=
  (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
    x (n + l * L) * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)))

theorem dzt_def (L K : ℕ) (x : ℤ → ℂ) (n k : ℤ) :
    dzt L K x n k = (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
      x (n + l * L) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) := by rfl

@[simp]
theorem dzt_apply (L K : ℕ) (x : ℤ → ℂ) (n k : ℤ) :
    dzt L K x n k = (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
      x (n + l * L) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) := by rfl

/-- Unitary `M`-point Discrete Fourier Transform `X[k]` (`DZT.tex:70`, `eq:DFT_1`). -/
noncomputable def dft (M : ℕ) (x : ℤ → ℂ) (k : ℤ) : ℂ :=
  (Real.sqrt M : ℂ)⁻¹ * ∑ l ∈ Finset.range M,
    x l * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (M : ℂ)))

theorem dft_def (M : ℕ) (x : ℤ → ℂ) (k : ℤ) :
    dft M x k = (Real.sqrt M : ℂ)⁻¹ * ∑ l ∈ Finset.range M,
      x l * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (M : ℂ))) := by rfl

@[simp]
theorem dft_apply (M : ℕ) (x : ℤ → ℂ) (k : ℤ) :
    dft M x k = (Real.sqrt M : ℂ)⁻¹ * ∑ l ∈ Finset.range M,
      x l * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (M : ℂ))) := by rfl

/-- Unitary `M`-point Inverse Discrete Fourier Transform (`DZT.tex:87`, `eq:IDFT`). -/
noncomputable def idft (M : ℕ) (X : ℤ → ℂ) (n : ℤ) : ℂ :=
  (Real.sqrt M : ℂ)⁻¹ * ∑ k ∈ Finset.range M,
    X k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ))

theorem idft_def (M : ℕ) (X : ℤ → ℂ) (n : ℤ) :
    idft M X n = (Real.sqrt M : ℂ)⁻¹ * ∑ k ∈ Finset.range M,
      X k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ)) := by rfl

@[simp]
theorem idft_apply (M : ℕ) (X : ℤ → ℂ) (n : ℤ) :
    idft M X n = (Real.sqrt M : ℂ)⁻¹ * ∑ k ∈ Finset.range M,
      X k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ)) := by rfl

theorem dzt_zero (L K : ℕ) (n k : ℤ) : dzt L K 0 n k = 0 := by simp [dzt]

theorem dzt_add (L K : ℕ) (x y : ℤ → ℂ) (n k : ℤ) :
    dzt L K (x + y) n k = dzt L K x n k + dzt L K y n k := by
  simp only [dzt_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem dzt_smul (L K : ℕ) (c : ℂ) (x : ℤ → ℂ) (n k : ℤ) :
    dzt L K (c • x) n k = c * dzt L K x n k := by
  simp only [dzt_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- DZT as the unitary DFT of the downsampled sequence `x^{(n,L)}` (`DZT.tex:8`). -/
theorem dzt_eq_dft_downsample (L K : ℕ) (x : ℤ → ℂ) (n k : ℤ) :
    dzt L K x n k = dft K (downsample L n x) k := by
  simp [dzt_apply, dft_apply, downsample_apply]

/-- Canonical periodic extension of a finite vector `f : ZMod M → ℂ` to `ℤ → ℂ`. -/
def zmodToSeq (M : ℕ) (f : ZMod M → ℂ) (n : ℤ) : ℂ :=
  f (n : ZMod M)

theorem zmodToSeq_periodic (M : ℕ) (f : ZMod M → ℂ) :
    Function.Periodic (zmodToSeq M f) (M : ℤ) := by
  intro n
  simp [zmodToSeq]

/-- Restrict an `M`-periodic sequence `x : ℤ → ℂ` to `ZMod M → ℂ`. -/
def seqToZMod (M : ℕ) (x : ℤ → ℂ) (j : ZMod M) : ℂ :=
  x (j.val : ℤ)

theorem zmodToSeq_seqToZMod {M : ℕ} [NeZero M] {x : ℤ → ℂ} (hx : Function.Periodic x (M : ℤ))
    (n : ℤ) : zmodToSeq M (seqToZMod M x) n = x n := by
  simp only [zmodToSeq, seqToZMod]
  have hval : ((n : ZMod M).val : ℤ) = n % (M : ℤ) := by
    simpa using ZMod.val_intCast n (n := M)
  rw [hval]
  have hq : x (n % (M : ℤ) + (n / (M : ℤ)) * (M : ℤ)) = x (n % (M : ℤ)) := by
    simpa only [Int.cast_id] using hx.int_mul (n / (M : ℤ)) (n % (M : ℤ))
  have hdecomp : n % (M : ℤ) + (n / (M : ℤ)) * (M : ℤ) = n := by
    linarith [Int.emod_add_mul_ediv n M]
  rw [hdecomp] at hq
  exact hq.symm

/-- Bridge between `dft` on `ℤ → ℂ` and `ZMod.unitaryDFT` on `EuclideanSpace ℂ (ZMod M)`. -/
theorem dft_eq_unitaryDFT {M : ℕ} [NeZero M] (x : ℤ → ℂ) (k : ℤ) :
    dft M x k = ZMod.unitaryDFT M (WithLp.toLp 2 (seqToZMod M x)) (k : ZMod M) := by
  rw [dft_apply, ZMod.unitaryDFT_apply, ZMod.dft_apply, WithLp.ofLp_toLp,
    sum_zmod_eq_sum_range (fun j : ZMod M ↦ ZMod.stdAddChar (-(j * (k : ZMod M))) •
      seqToZMod M x j)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < M := Finset.mem_range.mp hj
  rw [seqToZMod, ZMod.val_natCast_of_lt hj_lt, smul_eq_mul, mul_comm _ (x (j : ℤ))]
  congr 1
  rw [show -(2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) =
      2 * Real.pi * Complex.I * ((-(k * (j : ℤ)) : ℤ) : ℂ) / (M : ℂ) by push_cast; ring,
    ← ZMod.stdAddChar_coe]
  simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, mul_comm (k : ZMod M)]

/-- Bridge between `idft` on `ℤ → ℂ` and `(ZMod.unitaryDFT M).symm`. -/
theorem idft_eq_unitaryDFT_symm {M : ℕ} [NeZero M] (X : ℤ → ℂ) (n : ℤ) :
    idft M X n = (ZMod.unitaryDFT M).symm (WithLp.toLp 2 (seqToZMod M X)) (n : ZMod M) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hsq : (Real.sqrt M : ℂ) * (M : ℂ)⁻¹ = (Real.sqrt M : ℂ)⁻¹ := by
    have hsq0 : (Real.sqrt M : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hM).ne'
    calc (Real.sqrt M : ℂ) * (M : ℂ)⁻¹
        = (Real.sqrt M : ℂ) * ((Real.sqrt M : ℂ) * (Real.sqrt M : ℂ))⁻¹ := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM.le, Complex.ofReal_natCast]
      _ = (Real.sqrt M : ℂ)⁻¹ := by rw [mul_inv]; field_simp [hsq0]
  rw [idft_apply, ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply, WithLp.ofLp_toLp, smul_eq_mul,
    ← mul_assoc, hsq,
    sum_zmod_eq_sum_range (fun k : ZMod M ↦ ZMod.stdAddChar (k * (n : ZMod M)) • seqToZMod M X k)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < M := Finset.mem_range.mp hk
  rw [seqToZMod, ZMod.val_natCast_of_lt hk_lt, smul_eq_mul, mul_comm _ (X (k : ℤ))]
  congr 1
  rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * ((((k : ℤ) * n) : ℤ) : ℂ) / (M : ℂ) by push_cast; ring,
    ← ZMod.stdAddChar_coe]
  push_cast; rfl

end CoreTransforms

section InversionAndPeriodicity

/-- Inverse DZT in time (`DZT.tex:12`, `eq:IDZTtime`):
`x[n] = (1/√K) ∑_{k=0}^{K-1} Z_x^{(L,K)}[n,k]`. -/
theorem idzt_time (L K : ℕ) [NeZero K] (x : ℤ → ℂ) (n : ℤ) :
    x n = (Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K, dzt L K x n k := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hsq : (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K),
      Complex.ofReal_natCast]
  simp only [dzt_apply]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, hsq, Finset.sum_comm]
  have hterm : ∀ l ∈ Finset.range K,
      ∑ k ∈ Finset.range K, x (n + (l : ℤ) * (L : ℤ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (l : ℂ) / (K : ℂ))) =
        if l = 0 then (K : ℂ) * x n else 0 := by
    intro l hl
    rw [← Finset.mul_sum]
    have hexp : ∑ k ∈ Finset.range K,
        Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (l : ℂ) / (K : ℂ))) =
        (K : ℂ) * periodicDelta K l := by
      convert sum_exp_neg_two_pi_I_mul_div K l using 2 with k
      congr 2; push_cast; ring
    rw [hexp, periodicDelta_apply]
    have hl_lt : l < K := Finset.mem_range.mp hl
    by_cases hl0 : l = 0
    · subst hl0; simp [mul_comm]
    · have hndvd : ¬ (K : ℤ) ∣ (l : ℤ) := by
        intro hd
        have := Int.le_of_dvd (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hl0)) hd
        omega
      simp [hl0, hndvd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (NeZero.pos K), ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hK,
    one_mul]

/-- Periodicity of the DZT in the frequency variable `k` (`DZT.tex:128`, `eq:periodic`):
`Z_x^{(L,K)}[n, k + mK] = Z_x^{(L,K)}[n, k]`. -/
theorem dzt_periodic_right (L K : ℕ) [NeZero K] (x : ℤ → ℂ) (n k m : ℤ) :
    dzt L K x n (k + m * K) = dzt L K x n k := by
  simp only [dzt_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have h := expPhase_add_mul_period K (-(k * (l : ℤ))) (-m * (l : ℤ))
  have harg1 : -(k * (l : ℤ)) + -m * (l : ℤ) * (K : ℤ) = -((k + m * (K : ℤ)) * (l : ℤ)) := by
    ring
  rw [harg1, expPhase_def, expPhase_def] at h
  convert h using 2 <;> (push_cast; ring)

/-- Periodicity of `dft` in `k` (`DZT.tex:126`). -/
theorem dft_periodic (M : ℕ) [NeZero M] (x : ℤ → ℂ) (k m : ℤ) :
    dft M x (k + m * M) = dft M x k := by
  have h := dzt_periodic_right 1 M x 0 k m
  simp only [dzt_apply, zero_add, Nat.cast_one, mul_one, dft_apply] at h ⊢
  exact h

/-- Quasi-periodicity of the DZT in the time variable `n` (`DZT.tex:133`, `eq:quasi_periodic`):
`Z_x^{(L,K)}[n + mL, k] = exp(2π i k m / K) * Z_x^{(L,K)}[n, k]`. -/
theorem dzt_quasiPeriodic_left {L K : ℕ} [NeZero K] {x : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ)) (n k m : ℤ) :
    dzt L K x (n + m * L) k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (K : ℂ)) * dzt L K x n k := by
  have hper : ∀ l : ℤ, x (n + (m + l) * L) =
      x (n + ((m + l) % (K : ℤ)) * L) := by
    intro l
    have hq : x (n + ((m + l) % (K : ℤ)) * (L : ℤ) + ((m + l) / (K : ℤ)) * (K * L : ℤ)) =
        x (n + ((m + l) % (K : ℤ)) * (L : ℤ)) := by
      simpa only [Int.cast_id] using
        hx.int_mul ((m + l) / (K : ℤ)) (n + ((m + l) % (K : ℤ)) * (L : ℤ))
    have hdiv : ((m + l) % (K : ℤ)) + ((m + l) / (K : ℤ)) * (K : ℤ) = m + l := by
      linarith [Int.emod_add_mul_ediv (m + l) K]
    have harg : n + ((m + l) % (K : ℤ)) * (L : ℤ) + ((m + l) / (K : ℤ)) * (K * L : ℤ) =
        n + (m + l) * (L : ℤ) := by
      linear_combination (L : ℤ) * hdiv
    rw [harg] at hq
    exact hq
  have hbij : ∑ l ∈ Finset.range K,
      x (n + m * (L : ℤ) + (l : ℤ) * (L : ℤ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (K : ℂ)) *
        ∑ r ∈ Finset.range K,
          x (n + (r : ℤ) * (L : ℤ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (K : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun l _ ↦ ((m + (l : ℤ)) % (K : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro l _
      rw [Finset.mem_range]
      have hpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
      have h0 : 0 ≤ (m + (l : ℤ)) % (K : ℤ) := Int.emod_nonneg _ hpos.ne'
      have hlt : (m + (l : ℤ)) % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos _ hpos
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_range] at hl₁ hl₂
      have hpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
      have h01 : 0 ≤ (m + (l₁ : ℤ)) % (K : ℤ) := Int.emod_nonneg _ hpos.ne'
      have h02 : 0 ≤ (m + (l₂ : ℤ)) % (K : ℤ) := Int.emod_nonneg _ hpos.ne'
      have hmod : (m + (l₁ : ℤ)) % (K : ℤ) = (m + (l₂ : ℤ)) % (K : ℤ) := by omega
      have hzmod : ((m + (l₁ : ℤ) : ℤ) : ZMod K) = ((m + (l₂ : ℤ) : ℤ) : ZMod K) :=
        (ZMod.intCast_eq_intCast_iff _ _ K).mpr hmod
      have hl_zmod : (l₁ : ZMod K) = (l₂ : ZMod K) := by
        simpa [add_left_cancel_iff] using hzmod
      have hval := congrArg ZMod.val hl_zmod
      rwa [ZMod.val_natCast_of_lt hl₁, ZMod.val_natCast_of_lt hl₂] at hval
    · intro r hr
      rw [Finset.mem_range] at hr
      have hpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
      refine ⟨(((r : ℤ) - m) % (K : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · have h0 : 0 ≤ ((r : ℤ) - m) % (K : ℤ) := Int.emod_nonneg _ hpos.ne'
        have hlt : ((r : ℤ) - m) % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos _ hpos
        omega
      · have h0 : 0 ≤ ((r : ℤ) - m) % (K : ℤ) := Int.emod_nonneg _ hpos.ne'
        rw [Int.toNat_of_nonneg h0, Int.add_emod, Int.emod_emod, ← Int.add_emod,
          show m + ((r : ℤ) - m) = (r : ℤ) by ring,
          Int.emod_eq_of_lt (Int.natCast_nonneg r) (Int.ofNat_lt.mpr hr), Int.toNat_natCast]
    · intro l _
      have hpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
      have h0 : 0 ≤ (m + (l : ℤ)) % (K : ℤ) := Int.emod_nonneg _ hpos.ne'
      set rZ : ℤ := (m + (l : ℤ)) % (K : ℤ)
      have hrZ : ((rZ.toNat : ℕ) : ℤ) = rZ := Int.toNat_of_nonneg h0
      have hxr : x (n + m * (L : ℤ) + (l : ℤ) * (L : ℤ)) = x (n + rZ * (L : ℤ)) := by
        rw [show n + m * (L : ℤ) + (l : ℤ) * (L : ℤ) = n + (m + (l : ℤ)) * (L : ℤ) by ring]
        exact hper l
      rw [hrZ, hxr, mul_left_comm (Complex.exp _)]
      congr 1
      have hq : m + (l : ℤ) = rZ + (K : ℤ) * ((m + (l : ℤ)) / (K : ℤ)) := by
        linarith [Int.emod_add_mul_ediv (m + (l : ℤ)) K]
      have hexp := expPhase_add_mul_period K (-(k * (l : ℤ)))
        (k * ((m + (l : ℤ)) / (K : ℤ)))
      have harg2 : -(k * (l : ℤ)) + k * ((m + (l : ℤ)) / (K : ℤ)) * (K : ℤ) =
          k * m - k * rZ := by
        linear_combination -k * hq
      rw [harg2, expPhase_def, expPhase_def] at hexp
      calc Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)))
          = Complex.exp (2 * Real.pi * Complex.I * ((k * m - k * rZ : ℤ) : ℂ) / (K : ℂ)) := by
            convert hexp.symm using 2; push_cast; ring
        _ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (K : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (rZ : ℂ) / (K : ℂ))) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (K : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((rZ.toNat : ℕ) : ℂ) /
                (K : ℂ))) := by
            rw [show ((rZ.toNat : ℕ) : ℂ) = (rZ : ℂ) by exact_mod_cast hrZ]
  calc dzt L K x (n + m * L) k
      = (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
          x (n + m * (L : ℤ) + (l : ℤ) * (L : ℤ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) := rfl
    _ = (Real.sqrt K : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (K : ℂ)) *
          ∑ r ∈ Finset.range K, x (n + (r : ℤ) * (L : ℤ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (K : ℂ)))) := by
          rw [hbij]
    _ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (K : ℂ)) *
          dzt L K x n k := by rw [dzt_apply]; ring

/-- Shifted IDZT (`DZT.tex:140`, `eq:IDZT2`):
`x[n + lL] = (1/√K) ∑_{k=0}^{K-1} Z_x^{(L,K)}[n,k] exp(2π i k l / K)`. -/
theorem idzt_time_shift {L K : ℕ} [NeZero K] {x : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ)) (n l : ℤ) :
    x (n + l * L) = (Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
      dzt L K x n k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)) := by
  have h := idzt_time L K x (n + l * L)
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dzt_quasiPeriodic_left hx n k l, mul_comm (dzt L K x n k)]
  simp

end InversionAndPeriodicity

section SpecializationsAndOperators

/-- Case `K = 1` (`DZT.tex:55`, `eq:dzt_K1`): `Z_x^{(L,1)}[n,k] = x[n]`. -/
theorem dzt_one_right (L : ℕ) (x : ℤ → ℂ) (n k : ℤ) :
    dzt L 1 x n k = x n := by
  simp [dzt_apply]

/-- Case `L = 1` (`DZT.tex:60`, `eq:dzt_dft`): `Z_x^{(1,K)}[n,k]` is the DFT of shifted `x`. -/
theorem dzt_one_left (K : ℕ) (x : ℤ → ℂ) (n k : ℤ) :
    dzt 1 K x n k = (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
      x (n + l) * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) := by
  simp [dzt_apply]

/-- Case `L = 1, n = 0` (`DZT.tex:65`, `eq:DFT`): `Z_x^{(1,K)}[0,k] = X[k]`. -/
theorem dzt_one_left_zero (K : ℕ) (x : ℤ → ℂ) (k : ℤ) :
    dzt 1 K x 0 k = dft K x k := by
  simp [dzt_apply, dft_apply]

/-- Circular shift property of the unitary DFT (`DZT.tex:76`, `eq:DFT_shift`):
if `x` is `K`-periodic, the DFT of `n ↦ x (n - n₀)` is `exp(-2π i k n₀ / K) * dft K x k`. -/
theorem dft_circularShift {K : ℕ} [NeZero K] {x : ℤ → ℂ} (hx : Function.Periodic x (K : ℤ))
    (n₀ k : ℤ) :
    dft K (fun n ↦ x (n - n₀)) k =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n₀ : ℂ) / (K : ℂ))) * dft K x k := by
  have hx1 : Function.Periodic x ((K * 1 : ℕ) : ℤ) := by simpa using hx
  have h1 := dzt_quasiPeriodic_left (L := 1) (K := K) hx1 0 k (-n₀)
  simp only [dzt_apply, zero_add, Int.cast_neg, mul_neg, Nat.cast_one, mul_one] at h1
  rw [show -(2 * Real.pi * Complex.I * (k : ℂ) * (n₀ : ℂ)) / (K : ℂ) =
      -(2 * Real.pi * Complex.I * (k : ℂ) * (n₀ : ℂ) / (K : ℂ)) by ring] at h1
  calc dft K (fun n ↦ x (n - n₀)) k
      = (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, x (-n₀ + (l : ℤ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) := by
          rw [dft_apply]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 2; ring
    _ = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n₀ : ℂ) / (K : ℂ))) *
          ((Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, x (l : ℤ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)))) := h1
    _ = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n₀ : ℂ) / (K : ℂ))) * dft K x k := by
          rw [dft_apply]

/-- Relation between `Z_x^{(1,K)}[n,k]` and `X[k]` (`DZT.tex:81`, `eq:DFT_shifted`). -/
theorem dzt_one_left_eq_exp_mul_dft {K : ℕ} [NeZero K] {x : ℤ → ℂ}
    (hx : Function.Periodic x (K : ℤ)) (n k : ℤ) :
    dzt 1 K x n k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (K : ℂ)) * dft K x k := by
  have hx1 : Function.Periodic x ((K * 1 : ℕ) : ℤ) := by simpa using hx
  have h := dzt_quasiPeriodic_left (L := 1) (K := K) hx1 0 k n
  simpa [dzt_one_left_zero] using h

/-- Inverse DFT recovered from `L = 1` of the IDZT (`DZT.tex:87`, `eq:IDFT`). -/
theorem idft_from_dzt {K : ℕ} [NeZero K] {x : ℤ → ℂ} (hx : Function.Periodic x (K : ℤ)) (n : ℤ) :
    x n = idft K (dft K x) n := by
  have h := idzt_time 1 K x n
  rw [h, idft_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dzt_one_left_eq_exp_mul_dft hx n k, mul_comm]
  simp

/-- Discrete inner product `⟨x, y⟩ = ∑_{n=0}^{M-1} x[n] y*[n]` (`DZT.tex:186`, `overlay.tex:25`).
Note the conjugate on the second argument `y`, matching the paper's convention. -/
def seqInner (M : ℕ) (x y : ℤ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range M, x n * star (y n)

theorem seqInner_def (M : ℕ) (x y : ℤ → ℂ) :
    seqInner M x y = ∑ n ∈ Finset.range M, x n * star (y n) := by rfl

@[simp]
theorem seqInner_apply (M : ℕ) (x y : ℤ → ℂ) :
    seqInner M x y = ∑ n ∈ Finset.range M, x n * star (y n) := by rfl

theorem seqInner_eq_inner_zmod {M : ℕ} [NeZero M] (x y : ℤ → ℂ) :
    seqInner M x y =
      ⟪WithLp.toLp 2 (seqToZMod M y), WithLp.toLp 2 (seqToZMod M x)⟫_ℂ := by
  rw [PiLp.inner_apply, seqInner_apply,
    sum_zmod_eq_sum_range (fun i : ZMod M ↦ ⟪(WithLp.toLp 2 (seqToZMod M y)).ofLp i,
      (WithLp.toLp 2 (seqToZMod M x)).ofLp i⟫_ℂ)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < M := Finset.mem_range.mp hj
  simp only [seqToZMod, RCLike.inner_apply, ZMod.val_natCast_of_lt hj_lt]
  rfl

/-- Circular convolution `(x ⊛ y)[n] = ∑_{m=0}^{M-1} x[m] y[n - m]` (`DZT.tex:229`). -/
def circConv (M : ℕ) (x y : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ m ∈ Finset.range M, x m * y (n - m)

theorem circConv_def (M : ℕ) (x y : ℤ → ℂ) (n : ℤ) :
    circConv M x y n = ∑ m ∈ Finset.range M, x m * y (n - m) := by rfl

@[simp]
theorem circConv_apply (M : ℕ) (x y : ℤ → ℂ) (n : ℤ) :
    circConv M x y n = ∑ m ∈ Finset.range M, x m * y (n - m) := by rfl

theorem circConv_periodic {M : ℕ} {x y : ℤ → ℂ} (hy : Function.Periodic y (M : ℤ)) :
    Function.Periodic (circConv M x y) (M : ℤ) := by
  intro n
  simp only [circConv_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show n + (M : ℤ) - (m : ℤ) = (n - (m : ℤ)) + (M : ℤ) by ring, hy]

/-- Bridge between `circConv` on periodic sequences and `ZMod.cyclicConv`. -/
theorem circConv_eq_cyclicConv {M : ℕ} [NeZero M] {x y : ℤ → ℂ}
    (hy : Function.Periodic y (M : ℤ)) (n : ℤ) :
    circConv M x y n = ZMod.cyclicConv (seqToZMod M x) (seqToZMod M y) (n : ZMod M) := by
  rw [circConv_apply, ZMod.cyclicConv_apply,
    sum_zmod_eq_sum_range (fun t : ZMod M ↦ seqToZMod M x t * seqToZMod M y ((n : ZMod M) - t))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < M := Finset.mem_range.mp hm
  rw [seqToZMod, ZMod.val_natCast_of_lt hm_lt]
  congr 1
  have hdiff : ((n : ZMod M) - (m : ZMod M)) = ((n - (m : ℤ) : ℤ) : ZMod M) := by
    push_cast; rfl
  rw [hdiff, ← zmodToSeq_seqToZMod hy (n - (m : ℤ)), zmodToSeq]

/-- Circular convolution theorem for the unitary DFT:
`dft M (circConv M x y) k = √M * dft M x k * dft M y k` (`appendix_conv.tex:3`). -/
theorem dft_circConv {M : ℕ} [NeZero M] {x y : ℤ → ℂ}
    (hy : Function.Periodic y (M : ℤ)) (k : ℤ) :
    dft M (circConv M x y) k = (Real.sqrt M : ℂ) * dft M x k * dft M y k := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hsq : (Real.sqrt M : ℂ) * ((Real.sqrt M : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹) =
      (Real.sqrt M : ℂ)⁻¹ := by
    have hs : (Real.sqrt M : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hM0).ne'
    field_simp [hs]
  rw [dft_eq_unitaryDFT, dft_eq_unitaryDFT, dft_eq_unitaryDFT]
  simp only [ZMod.unitaryDFT_apply]
  have hseq : seqToZMod M (circConv M x y) =
      ZMod.cyclicConv (seqToZMod M x) (seqToZMod M y) := by
    ext j
    rw [seqToZMod, circConv_eq_cyclicConv hy (j.val : ℤ)]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hseq, ZMod.dft_cyclicConv_apply]
  calc (Real.sqrt M : ℂ)⁻¹ * (𝓕 (seqToZMod M x) (k : ZMod M) * 𝓕 (seqToZMod M y) (k : ZMod M))
      = (Real.sqrt M : ℂ) * ((Real.sqrt M : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹) *
          (𝓕 (seqToZMod M x) (k : ZMod M) * 𝓕 (seqToZMod M y) (k : ZMod M)) := by rw [hsq]
    _ = (Real.sqrt M : ℂ) * ((Real.sqrt M : ℂ)⁻¹ * 𝓕 (seqToZMod M x) (k : ZMod M)) *
          ((Real.sqrt M : ℂ)⁻¹ * 𝓕 (seqToZMod M y) (k : ZMod M)) := by ring

/-- Time-frequency shifted pulse `g_{m,l}[n] = g[n - mL] exp(2π i l n / L)` (`DZT.tex:189`,
`overlay.tex:22, 28`). -/
noncomputable def tfShift (L : ℕ) (g : ℤ → ℂ) (m l n : ℤ) : ℂ :=
  g (n - m * L) * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ))

theorem tfShift_def (L : ℕ) (g : ℤ → ℂ) (m l n : ℤ) :
    tfShift L g m l n =
      g (n - m * L) * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)) := by
  rfl

@[simp]
theorem tfShift_apply (L : ℕ) (g : ℤ → ℂ) (m l n : ℤ) :
    tfShift L g m l n =
      g (n - m * L) * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (n : ℂ) / (L : ℂ)) := by
  rfl

end SpecializationsAndOperators

end Papers.arxiv_2106_12828
