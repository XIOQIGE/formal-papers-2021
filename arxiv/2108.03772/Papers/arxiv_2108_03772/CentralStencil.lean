module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pui Ho Lam, Hing Cheung So, Cheung Fat
   Chan, "Arbitrary order of convergence for Riesz fractional derivative via central difference
   method", arXiv:2108.03772v1, https://arxiv.org/abs/2108.03772. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.RieszKernel
public import PaperLib.NumericalAnalysis.FiniteDifference.RieszDerivative

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integer Central Difference Stencils, Fourier Symbols, and Fractional Riesz Kernel Bridge

Formalizes Section 1 of Lam, So, and Chan (`arXiv:2108.03772`):

1. **Discrete convolution and shift operators**: two-sided discrete convolution `discreteConv`,
   finite-support discrete convolution `finDiscreteConv`, lattice shift `intShift`, and
   continuous translation `contShift`.
2. **Integer central difference stencils**: recursive construction `integerCentralStencil`
   ($H_0 = \delta_0$, $H_{k+1} = H_k \ast [1, -1]$) and closed-form binomial identification
   `integerCentralStencil_eq_choose` giving $(H_k)_m = (-1)^m \binom{k}{m}$ for $0 \le m \le k$.
3. **Discrete-time Fourier transform (DTFT)**: `dtft` and the binomial symbol identity
   `dtft_integerCentralStencil` showing $\mathcal{F}\{H_k\}(\omega) = (1 - e^{-i\omega})^k$.
4. **Continuous $k$-th central difference operator**: `centralDiffOp` and its continuous Fourier
   transform `fourierIntegral_centralDiffOp` with symbol $(i\omega\,\mathrm{sinc}(\omega h / 2))^k$.
5. **Fractional Riesz central difference kernel**: bridges to the Ortigueira--Çelik--Duman
   centered fractional Riesz weights and scaled kernel (`NumericalAnalysis.rieszCentralWeight`,
   `NumericalAnalysis.rieszCentralKernel`) via `hasSum_rieszCentralKernel_fourier`,
   `rieszCentralWeight_eq_fourierCoeff`, `rieszCentralKernel_eq_fourierIntegral`, and the
   second-order consistency identity `rieszCentralKernel_two_order_sum_eq_neg_centralDiffOp`.

## Main declarations

* `discreteConv`, `finDiscreteConv`, `intShift`, `contShift`,
  `discreteConv_eq_finDiscreteConv`.
* `kroneckerDelta`, `twoPointDiffStencil`, `integerCentralStencil`,
  `integerCentralStencil_succ_eq_discreteConv`, `integerCentralStencil_eq_choose`.
* `dtft`, `dtft_eq_sum_of_support`, `dtft_intShift`, `dtft_integerCentralStencil`.
* `centralDiffOp`, `fourierIntegral_contShift`, `fourierIntegral_centralDiffOp`.
* `hasSum_rieszCentralKernel_fourier`, `rieszCentralWeight_eq_fourierCoeff`,
  `rieszCentralKernel_eq_fourierIntegral`,
  `rieszCentralKernel_two_order_sum_eq_neg_centralDiffOp`.

## Source correspondence

`RCDpdflatex.tex` (Section 1 of `arXiv:2108.03772v1`):
* Discrete convolution & shift operators (following Eq. (8)): `discreteConv`, `finDiscreteConv`,
  `intShift`, `contShift`.
* Recursive central stencil $H_k$ (Eqs. (10)–(11)): `integerCentralStencil`,
  `integerCentralStencil_succ_eq_discreteConv`.
* DTFT of $H_k$ (Eq. (12)) and binomial entries (following Eq. (12)):
  `dtft`, `dtft_integerCentralStencil`, `integerCentralStencil_eq_choose`.
* Continuous $k$-th central difference $\mathrm{D}_h^k f$ (Eq. (9)) and Fourier transform
  (Eq. (13)): `centralDiffOp`, `fourierIntegral_centralDiffOp`.
* Fractional Riesz central kernel (Eqs. (17)–(20)): `hasSum_rieszCentralKernel_fourier`,
  `rieszCentralWeight_eq_fourierCoeff`, `rieszCentralKernel_eq_fourierIntegral`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval Real

namespace Papers.arxiv_2108_03772

/-! ### 1. Discrete Convolution and Shift Operators -/

/-- Two-sided discrete convolution $(f \ast g)[n] = \sum_{m \in \mathbb{Z}} f(n - m)\,g(m)$. -/
noncomputable def discreteConv (f g : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' m : ℤ, f (n - m) * g m

/-- Definitional unfolding of `discreteConv`. -/
theorem discreteConv_def (f g : ℤ → ℂ) (n : ℤ) :
    discreteConv f g n = ∑' m : ℤ, f (n - m) * g m :=
  rfl

/-- Finite-support discrete convolution over an index set $S \subseteq \mathbb{Z}$. -/
def finDiscreteConv (s : Finset ℤ) (f g : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ m ∈ s, f (n - m) * g m

/-- Definitional unfolding of `finDiscreteConv`. -/
theorem finDiscreteConv_def (s : Finset ℤ) (f g : ℤ → ℂ) (n : ℤ) :
    finDiscreteConv s f g n = ∑ m ∈ s, f (n - m) * g m :=
  rfl

/-- When `g` vanishes outside a finite set `s`, `discreteConv f g` reduces to `finDiscreteConv`. -/
theorem discreteConv_eq_finDiscreteConv {s : Finset ℤ} (f g : ℤ → ℂ)
    (hg : ∀ m : ℤ, m ∉ s → g m = 0) (n : ℤ) :
    discreteConv f g n = finDiscreteConv s f g n := by
  rw [discreteConv_def, finDiscreteConv_def, tsum_eq_sum]
  intro m hm
  rw [hg m hm, mul_zero]

/-- Integer lattice shift operator $(S_t f)[n] = f(n + t)$. -/
def intShift (t : ℤ) (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  f (n + t)

/-- Definitional unfolding of `intShift`. -/
@[simp]
theorem intShift_def (t : ℤ) (f : ℤ → ℂ) (n : ℤ) :
    intShift t f n = f (n + t) :=
  rfl

/-- Zero lattice shift is the identity. -/
@[simp]
theorem intShift_zero (f : ℤ → ℂ) : intShift 0 f = f := by
  ext n
  simp

/-- Composition of integer lattice shifts adds the offsets. -/
theorem intShift_add (s t : ℤ) (f : ℤ → ℂ) :
    intShift s (intShift t f) = intShift (s + t) f := by
  ext n
  simp only [intShift_def]
  congr 1
  ring

/-- Continuous translation operator $(S_\delta f)(x) = f(x + \delta)$. -/
def contShift (δ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f (x + δ)

/-- Definitional unfolding of `contShift`. -/
@[simp]
theorem contShift_def (δ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    contShift δ f x = f (x + δ) :=
  rfl

/-- Zero continuous translation is the identity. -/
@[simp]
theorem contShift_zero (f : ℝ → ℂ) : contShift 0 f = f := by
  ext x
  simp

/-- Composition of continuous translations adds the offsets. -/
theorem contShift_add (δ₁ δ₂ : ℝ) (f : ℝ → ℂ) :
    contShift δ₁ (contShift δ₂ f) = contShift (δ₁ + δ₂) f := by
  ext x
  simp only [contShift_def]
  congr 1
  ring

/-! ### 2. Integer Central Difference Stencils -/

/-- Discrete Kronecker delta $\delta_0[n] = \mathbf{1}_{n = 0}$. -/
def kroneckerDelta (n : ℤ) : ℝ :=
  if n = 0 then 1 else 0

/-- Elementary two-point forward difference stencil $[1, -1]$ at indices $0$ and $1$. -/
def twoPointDiffStencil (m : ℤ) : ℝ :=
  if m = 0 then 1 else if m = 1 then -1 else 0

/-- Recursive $k$-th integer central difference stencil $H_k$:
$H_0 = \delta_0$ and $H_{k+1} = H_k \ast [1, -1]$. -/
def integerCentralStencil : ℕ → ℤ → ℝ
  | 0 => kroneckerDelta
  | k + 1 => fun n ↦
      ∑ m ∈ ({0, 1} : Finset ℤ), integerCentralStencil k (n - m) * twoPointDiffStencil m

/-- Base case $H_0 = \delta_0$. -/
@[simp]
theorem integerCentralStencil_zero (n : ℤ) :
    integerCentralStencil 0 n = if n = 0 then 1 else 0 :=
  rfl

/-- Recursive step $H_{k+1}[n] = H_k[n] - H_k[n - 1]$. -/
theorem integerCentralStencil_succ (k : ℕ) (n : ℤ) :
    integerCentralStencil (k + 1) n =
      integerCentralStencil k n - integerCentralStencil k (n - 1) := by
  simp only [integerCentralStencil, Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1),
    twoPointDiffStencil]
  norm_num
  ring

/-- Complexified recursive step expressed as `discreteConv` with `twoPointDiffStencil`. -/
theorem integerCentralStencil_succ_eq_discreteConv (k : ℕ) (n : ℤ) :
    (integerCentralStencil (k + 1) n : ℂ) =
      discreteConv (fun m ↦ (integerCentralStencil k m : ℂ))
        (fun m ↦ (twoPointDiffStencil m : ℂ)) n := by
  rw [discreteConv_eq_finDiscreteConv (s := {0, 1}) _ _ fun m hm ↦ ?_]
  · simp only [finDiscreteConv_def, integerCentralStencil, Complex.ofReal_sum, Complex.ofReal_mul]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [twoPointDiffStencil, hm.1, hm.2]

/-- First-order stencil value $H_1[0] = 1$. -/
@[simp]
theorem integerCentralStencil_one_zero : integerCentralStencil 1 0 = 1 := by
  simp [integerCentralStencil_succ]

/-- First-order stencil value $H_1[1] = -1$. -/
@[simp]
theorem integerCentralStencil_one_one : integerCentralStencil 1 1 = -1 := by
  simp [integerCentralStencil_succ]

/-- Second-order stencil values $H_2[0] = 1$, $H_2[1] = -2$, $H_2[2] = 1$. -/
theorem integerCentralStencil_two_values :
    integerCentralStencil 2 0 = 1 ∧
      integerCentralStencil 2 1 = -2 ∧
      integerCentralStencil 2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [integerCentralStencil_succ]
  · simp [integerCentralStencil_succ]; norm_num
  · simp [integerCentralStencil_succ]

/-- `integerCentralStencil k n` vanishes for $n < 0$. -/
theorem integerCentralStencil_eq_zero_of_lt_zero :
    ∀ (k : ℕ) {n : ℤ}, n < 0 → integerCentralStencil k n = 0
  | 0, n, hn => by simp [hn.ne]
  | k + 1, n, hn => by
    rw [integerCentralStencil_succ,
      integerCentralStencil_eq_zero_of_lt_zero k hn,
      integerCentralStencil_eq_zero_of_lt_zero k (by omega), sub_self]

/-- `integerCentralStencil k n` vanishes for $n > k$. -/
theorem integerCentralStencil_eq_zero_of_gt :
    ∀ (k : ℕ) {n : ℤ}, (k : ℤ) < n → integerCentralStencil k n = 0
  | 0, n, hn => by simp [show n ≠ 0 by omega]
  | k + 1, n, hn => by
    rw [integerCentralStencil_succ,
      integerCentralStencil_eq_zero_of_gt k (by omega),
      integerCentralStencil_eq_zero_of_gt k (by omega), sub_self]

/-- Natural-indexed binomial formula: for $k, m \in \mathbb{N}$,
$H_k[m] = (-1)^m \binom{k}{m}$ when $m \le k$ and $0$ otherwise. -/
theorem integerCentralStencil_nat :
    ∀ (k m : ℕ), integerCentralStencil k (m : ℤ) =
      if m ≤ k then (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) else 0
  | 0, 0 => by simp
  | 0, m + 1 => by simp; omega
  | k + 1, 0 => by
    simp only [integerCentralStencil_succ, Nat.cast_zero, zero_sub,
      integerCentralStencil_eq_zero_of_lt_zero k (by omega : (-1 : ℤ) < 0), sub_zero]
    simpa using integerCentralStencil_nat k 0
  | k + 1, m + 1 => by
    have hsub : (((m + 1 : ℕ) : ℤ) - 1 : ℤ) = (m : ℤ) := by push_cast; ring
    rw [integerCentralStencil_succ, hsub, integerCentralStencil_nat k (m + 1),
      integerCentralStencil_nat k m]
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have h1 : m + 1 ≤ k := by omega
      have h2 : m ≤ k := by omega
      have h3 : m + 1 ≤ k + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    · have h1 : ¬ (m + 1 ≤ m) := by omega
      simp only [h1, le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, pow_succ]
      ring
    · have h1 : ¬ (m + 1 ≤ k) := by omega
      have h2 : ¬ (m ≤ k) := by omega
      have h3 : ¬ (m + 1 ≤ k + 1) := by omega
      simp [h1, h2, h3]

/-- Closed-form integer-indexed binomial formula for $H_k$:
$(H_k)_n = (-1)^n \binom{k}{n}$ for $0 \le n \le k$ and $0$ otherwise. -/
theorem integerCentralStencil_eq_choose (k : ℕ) (n : ℤ) :
    integerCentralStencil k n =
      if 0 ≤ n ∧ n ≤ (k : ℤ) then (-1 : ℝ) ^ n * (Nat.choose k n.toNat : ℝ) else 0 := by
  by_cases hn : 0 ≤ n ∧ n ≤ (k : ℤ)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    have hm : m ≤ k := by omega
    simp only [hn, and_self, ↓reduceIte, integerCentralStencil_nat, hm, Int.toNat_natCast,
      zpow_natCast]
  · simp only [hn, ↓reduceIte]
    rcases lt_or_ge n 0 with hneg | hnonneg
    · exact integerCentralStencil_eq_zero_of_lt_zero k hneg
    · exact integerCentralStencil_eq_zero_of_gt k (by omega)

/-! ### 3. Discrete-Time Fourier Transform (DTFT) -/

/-- Discrete-time Fourier transform
$\mathcal{F}\{u\}(\omega) = \sum_{m \in \mathbb{Z}} u[m]\,e^{-i m \omega}$. -/
noncomputable def dtft (u : ℤ → ℂ) (ω : ℝ) : ℂ :=
  ∑' m : ℤ, u m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ))

/-- Definitional unfolding of `dtft`. -/
theorem dtft_def (u : ℤ → ℂ) (ω : ℝ) :
    dtft u ω = ∑' m : ℤ, u m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) :=
  rfl

/-- Finite-sum evaluation of `dtft` when `u` vanishes outside a finite set `s`. -/
theorem dtft_eq_sum_of_support {s : Finset ℤ} (u : ℤ → ℂ)
    (hu : ∀ m : ℤ, m ∉ s → u m = 0) (ω : ℝ) :
    dtft u ω = ∑ m ∈ s, u m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) := by
  rw [dtft_def, tsum_eq_sum]
  intro m hm
  rw [hu m hm, zero_mul]

/-- DTFT shift property:
$\mathcal{F}\{S_t u\}(\omega) = e^{i t \omega}\,\mathcal{F}\{u\}(\omega)$. -/
theorem dtft_intShift (t : ℤ) (ω : ℝ) (u : ℤ → ℂ) :
    dtft (intShift t u) ω = Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * dtft u ω := by
  rw [dtft_def, dtft_def, ← tsum_mul_left,
    ← (Equiv.addRight t).tsum_eq
      (fun m : ℤ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        (u m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ))))]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.coe_addRight, intShift_def, Int.cast_add]
  have hexp : Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        Complex.exp (-Complex.I * ((m : ℂ) + (t : ℂ)) * (ω : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- DTFT of the $k$-th integer central difference stencil:
$\mathcal{F}\{H_k\}(\omega) = (1 - e^{-i\omega})^k$. -/
theorem dtft_integerCentralStencil (k : ℕ) (ω : ℝ) :
    dtft (fun m ↦ (integerCentralStencil k m : ℂ)) ω =
      (1 - Complex.exp (-Complex.I * (ω : ℂ))) ^ k := by
  rw [dtft_eq_sum_of_support (s := Finset.Icc (0 : ℤ) (k : ℤ)) _ fun m hm ↦ ?_]
  · have hbij : ∑ m ∈ Finset.Icc (0 : ℤ) (k : ℤ),
        (integerCentralStencil k m : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) =
        ∑ m ∈ Finset.range (k + 1),
          (integerCentralStencil k (m : ℤ) : ℂ) *
            Complex.exp (-Complex.I * ((m : ℕ) : ℂ) * (ω : ℂ)) := by
      refine Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ)) ?_ ?_ ?_ ?_ |>.symm
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ hab
        exact Int.ofNat_inj.mp hab
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_Icc] at hz
        refine ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        exact Int.toNat_of_nonneg hz.1
      · intro m _
        rfl
    rw [hbij]
    have hbin := add_pow (-Complex.exp (-Complex.I * (ω : ℂ))) 1 k
    rw [neg_add_eq_sub] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    simp only [integerCentralStencil_nat, hm_le, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast,
      one_pow, mul_one]
    have hexp : Complex.exp (-Complex.I * ((m : ℕ) : ℂ) * (ω : ℂ)) =
        (Complex.exp (-Complex.I * (ω : ℂ))) ^ m := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hexp, neg_pow]
    ring
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hlt | hgt
    · simp [integerCentralStencil_eq_zero_of_lt_zero k hlt]
    · simp [integerCentralStencil_eq_zero_of_gt k hgt]

/-! ### 4. Continuous $k$-th Central Difference Operator and Fourier Symbol -/

/-- Continuous $k$-th central difference operator
$$(\mathrm{D}_h^k f)(x) = h^{-k} \sum_{m=0}^k (H_k)_m\,
f\!\left(x + \left(\frac{k}{2} - m\right) h\right).$$ -/
noncomputable def centralDiffOp (k : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((h ^ (-(k : ℤ)) : ℝ) : ℂ) *
    ∑ m ∈ Finset.range (k + 1),
      (integerCentralStencil k (m : ℤ) : ℂ) * f (x + ((k : ℝ) / 2 - (m : ℝ)) * h)

/-- Definitional unfolding of `centralDiffOp`. -/
theorem centralDiffOp_def (k : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centralDiffOp k h f x =
      ((h ^ (-(k : ℤ)) : ℝ) : ℂ) *
        ∑ m ∈ Finset.range (k + 1),
          (integerCentralStencil k (m : ℤ) : ℂ) * f (x + ((k : ℝ) / 2 - (m : ℝ)) * h) :=
  rfl

/-- At order $k = 0$, `centralDiffOp 0 h f = f`. -/
@[simp]
theorem centralDiffOp_zero (h : ℝ) (f : ℝ → ℂ) :
    centralDiffOp 0 h f = f := by
  ext x
  simp [centralDiffOp_def]

/-- At order $k = 1$, `centralDiffOp 1 h f x = (f(x + h/2) - f(x - h/2)) / h`. -/
theorem centralDiffOp_one (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    centralDiffOp 1 h f x = (f (x + h / 2) - f (x - h / 2)) / (h : ℂ) := by
  simp only [centralDiffOp_def, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_one, Nat.cast_zero, integerCentralStencil_one_zero, integerCentralStencil_one_one,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, zero_add, zpow_neg_one, Complex.ofReal_inv]
  have h1 : x + ((1 : ℝ) / 2 - 0) * h = x + h / 2 := by ring
  have h2 : x + ((1 : ℝ) / 2 - 1) * h = x - h / 2 := by ring
  rw [h1, h2]
  ring

/-- Continuous Fourier transform of a translated function:
$\int_{\mathbb{R}} e^{-i\omega x} f(x + \delta)\,dx =
e^{i\omega\delta} \int_{\mathbb{R}} e^{-i\omega x} f(x)\,dx$. -/
theorem fourierIntegral_contShift (ω δ : ℝ) (f : ℝ → ℂ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * contShift δ f x =
      Complex.exp (Complex.I * (ω : ℂ) * (δ : ℂ)) *
        ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * f x := by
  rw [← integral_const_mul]
  have htrans := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * contShift δ f x) (-δ)
  rw [← htrans]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [contShift_def, Complex.ofReal_add, Complex.ofReal_neg]
  have hsub : x + -δ + δ = x := by ring
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * ((x : ℂ) + -(δ : ℂ))) =
      Complex.exp (Complex.I * (ω : ℂ) * (δ : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hsub, hexp]
  ring

private lemma integrable_cexp_mul_shift (ω δ : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * f (x + δ)) := by
  have hshift : Integrable (fun x : ℝ ↦ f (x + δ)) := hf.comp_add_right δ
  refine hshift.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hshift.aestronglyMeasurable) ?_
  filter_upwards with x
  have hre : (-Complex.I * (ω : ℂ) * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]

/-- Continuous Fourier transform of the $k$-th central difference operator:
for $h \ne 0$ and integrable $f : \mathbb{R} \to \mathbb{C}$,
$$\int_{\mathbb{R}} e^{-i\omega x} (\mathrm{D}_h^k f)(x)\,dx =
  \bigl(i\omega\,\mathrm{sinc}(\omega h / 2)\bigr)^k \int_{\mathbb{R}} e^{-i\omega x} f(x)\,dx.$$ -/
theorem fourierIntegral_centralDiffOp (k : ℕ) {h : ℝ} (hh : h ≠ 0) (ω : ℝ)
    {f : ℝ → ℂ} (hf : Integrable f) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * centralDiffOp k h f x =
      (Complex.I * (ω : ℂ) * (Real.sinc (ω * h / 2) : ℂ)) ^ k *
        ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * f x := by
  have hrewrite :
      (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * centralDiffOp k h f x) =
        fun x : ℝ ↦ ((h ^ (-(k : ℤ)) : ℝ) : ℂ) *
          ∑ m ∈ Finset.range (k + 1),
            (integerCentralStencil k (m : ℤ) : ℂ) *
              (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
                contShift (((k : ℝ) / 2 - (m : ℝ)) * h) f x) := by
    ext x
    simp only [centralDiffOp_def, contShift_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrewrite, integral_const_mul,
    integral_finsetSum (Finset.range (k + 1))
      (f := fun (m : ℕ) (x : ℝ) ↦ (integerCentralStencil k (m : ℤ) : ℂ) *
        (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
          contShift (((k : ℝ) / 2 - (m : ℝ)) * h) f x))
      fun m _ ↦ (integrable_cexp_mul_shift ω (((k : ℝ) / 2 - (m : ℝ)) * h) hf).const_mul _]
  simp_rw [integral_const_mul]
  simp_rw [fourierIntegral_contShift ω _ f, ← mul_assoc, ← Finset.sum_mul]
  rw [← mul_assoc]
  congr 1
  have hsum_eq :
      ((h ^ (-(k : ℤ)) : ℝ) : ℂ) *
        ∑ m ∈ Finset.range (k + 1),
          (integerCentralStencil k (m : ℤ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * ((((k : ℝ) / 2 - (m : ℝ)) * h : ℝ) : ℂ)) =
      ((h ^ (-(k : ℤ)) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (ω : ℂ) * (((k : ℝ) / 2 * h : ℝ) : ℂ)) *
          dtft (fun m ↦ (integerCentralStencil k m : ℂ)) (ω * h)) := by
    congr 1
    rw [dtft_eq_sum_of_support (s := Finset.Icc (0 : ℤ) (k : ℤ)) _ fun m hm ↦ ?_]
    · have hbij : ∑ m ∈ Finset.Icc (0 : ℤ) (k : ℤ),
          (integerCentralStencil k m : ℂ) *
            Complex.exp (-Complex.I * (m : ℂ) * ((ω * h : ℝ) : ℂ)) =
          ∑ m ∈ Finset.range (k + 1),
            (integerCentralStencil k (m : ℤ) : ℂ) *
              Complex.exp (-Complex.I * ((m : ℕ) : ℂ) * ((ω * h : ℝ) : ℂ)) := by
        refine Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ)) ?_ ?_ ?_ ?_ |>.symm
        · intro m hm
          rw [Finset.mem_range] at hm
          rw [Finset.mem_Icc]
          omega
        · intro a _ b _ hab
          exact Int.ofNat_inj.mp hab
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_Icc] at hz
          refine ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          exact Int.toNat_of_nonneg hz.1
        · intro _ _
          rfl
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      rcases hm with hlt | hgt
      · simp [integerCentralStencil_eq_zero_of_lt_zero k hlt]
      · simp [integerCentralStencil_eq_zero_of_gt k hgt]
  rw [hsum_eq, dtft_integerCentralStencil]
  have hexp_half :
      Complex.exp (Complex.I * (ω : ℂ) * (((k : ℝ) / 2 * h : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * ((ω * h / 2 : ℝ) : ℂ))) ^ k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow_comb :
      ((h ^ (-(k : ℤ)) : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * ((ω * h / 2 : ℝ) : ℂ))) ^ k *
          (1 - Complex.exp (-Complex.I * ((ω * h : ℝ) : ℂ))) ^ k) =
      (((h : ℂ)⁻¹) *
        (Complex.exp (Complex.I * ((ω * h / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((ω * h / 2 : ℝ) : ℂ)))) ^ k := by
    rw [zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, ← inv_pow,
      ← mul_pow, ← mul_pow]
    congr 1
    have hexp_prod :
        Complex.exp (Complex.I * ((ω * h / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((ω * h : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((ω * h / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_sub, mul_one, hexp_prod]
  rw [hexp_half, hpow_comb]
  congr 1
  have hsin_euler :
      Complex.exp (Complex.I * ((ω * h / 2 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((ω * h / 2 : ℝ) : ℂ)) =
      2 * Complex.I * (Real.sin (ω * h / 2) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.I * ((ω * h / 2 : ℝ) : ℂ) = ((ω * h / 2 : ℝ) : ℂ) * Complex.I := by ring
    have h2 : -Complex.I * ((ω * h / 2 : ℝ) : ℂ) = -(((ω * h / 2 : ℝ) : ℂ) * Complex.I) := by
      ring
    rw [h1, h2]
    field_simp
    simp only [Complex.I_sq]
    ring
  rw [hsin_euler]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · have harg : ω * h / 2 ≠ 0 := div_ne_zero (mul_ne_zero hω hh) two_ne_zero
    rw [Real.sinc_of_ne_zero harg, Complex.ofReal_div]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    push_cast
    field_simp [hhC, hωC]

/-! ### 5. Fractional Generalization to the Riesz Central Difference Kernel -/

/-- Scaled sinc Fourier frequency response of the second-order centered fractional Riesz kernel
$K_h^{(\alpha)}$: for $\alpha > 0$, $h > 0$, and $\omega \in \mathbb{R}$,
$\sum_{n \in \mathbb{Z}} K_h^{(\alpha)}(n)\,e^{-i\omega n h} =
|\omega\,\mathrm{sinc}(\omega h / 2)|^\alpha$. -/
theorem hasSum_rieszCentralKernel_fourier {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (ω : ℝ) :
    HasSum (fun n : ℤ ↦ (NumericalAnalysis.rieszCentralKernel α h n : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ)))
      ((|ω * Real.sinc (ω * h / 2)| ^ α : ℝ) : ℂ) :=
  NumericalAnalysis.hasSum_rieszCentralKernel_fourier hα hh ω

/-- Fourier coefficient integral representation of the centered fractional binomial weights:
for $\alpha > 0$ and $n \in \mathbb{Z}$,
$w_n^{(\alpha)} = \frac{1}{2\pi} \int_{-\pi}^{\pi}
e^{-i n \theta} |2\sin(\theta/2)|^\alpha\,d\theta$. -/
theorem rieszCentralWeight_eq_fourierCoeff {α : ℝ} (hα : 0 < α) (n : ℤ) :
    (NumericalAnalysis.rieszCentralWeight α n : ℂ) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            ((|2 * Real.sin (θ / 2)| ^ α : ℝ) : ℂ) :=
  NumericalAnalysis.rieszCentralWeight_eq_fourierCoeff hα n

/-- Scaled Fourier coefficient integral representation of $K_h^{(\alpha)}(|n|)$:
for $\alpha > 0$, $h \in \mathbb{R}$, and $n \in \mathbb{Z}$,
$K_h^{(\alpha)}(|n|) = \frac{h^{-\alpha}}{2\pi} \int_{-\pi}^{\pi}
e^{-i |n| \theta} |2\sin(\theta/2)|^\alpha\,d\theta$. -/
theorem rieszCentralKernel_eq_fourierIntegral {α : ℝ} (hα : 0 < α) (h : ℝ) (n : ℤ) :
    (NumericalAnalysis.rieszCentralKernel α h |n| : ℂ) =
      ((h ^ (-α) : ℝ) : ℂ) * ((2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * ((|n| : ℤ) : ℂ) * (θ : ℂ)) *
            ((|2 * Real.sin (θ / 2)| ^ α : ℝ) : ℂ)) := by
  rw [NumericalAnalysis.rieszCentralKernel_def, Complex.ofReal_mul,
    rieszCentralWeight_eq_fourierCoeff hα |n|]

/-- Second-order specialization ($\alpha = 2$): for any $h \in \mathbb{R}$, the discrete
convolution of $K_h^{(2)}$ with $f$ at $x$ equals $-\mathrm{D}_h^2 f(x)$ (matching the Riesz
derivative symbol $-|\omega|^2$ versus the second derivative symbol $(i\omega)^2 = -\omega^2$). -/
theorem rieszCentralKernel_two_order_sum_eq_neg_centralDiffOp
    (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    ∑' n : ℤ, (NumericalAnalysis.rieszCentralKernel 2 h n : ℂ) * f (x - (n : ℝ) * h) =
      -centralDiffOp 2 h f x := by
  have hsupp : ∀ n : ℤ, n ∉ ({-1, 0, 1} : Finset ℤ) →
      (NumericalAnalysis.rieszCentralKernel 2 h n : ℂ) * f (x - (n : ℝ) * h) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have habs : 2 ≤ |n| := by
      rcases le_total 0 n with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_nonpos h0]; omega
    rw [NumericalAnalysis.rieszCentralKernel_two_order_of_two_le_abs h habs,
      Complex.ofReal_zero, zero_mul]
  rw [tsum_eq_sum hsupp]
  have hpair : ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
      (NumericalAnalysis.rieszCentralKernel 2 h n : ℂ) * f (x - (n : ℝ) * h) =
      (NumericalAnalysis.rieszCentralKernel 2 h (-1) : ℂ) * f (x + h) +
        (NumericalAnalysis.rieszCentralKernel 2 h 0 : ℂ) * f x +
        (NumericalAnalysis.rieszCentralKernel 2 h 1 : ℂ) * f (x - h) := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hm1 : x - ((-1 : ℤ) : ℝ) * h = x + h := by push_cast; ring
    have h0 : x - ((0 : ℤ) : ℝ) * h = x := by push_cast; ring
    have h1 : x - ((1 : ℤ) : ℝ) * h = x - h := by push_cast; ring
    rw [hm1, h0, h1]
    ring
  rw [hpair, NumericalAnalysis.rieszCentralKernel_two_order_neg_one,
    NumericalAnalysis.rieszCentralKernel_two_order_zero,
    NumericalAnalysis.rieszCentralKernel_two_order_one]
  simp only [centralDiffOp_def, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add]
  have hst := integerCentralStencil_two_values
  rw [hst.1, hst.2.1, hst.2.2]
  have hzpow : (h ^ (-(2 : ℤ)) : ℝ) = h ^ (-(2 : ℝ)) := by
    norm_cast
  have hx0 : x + (2 / 2 - (0 : ℝ)) * h = x + h := by ring
  have hx1 : x + (2 / 2 - (1 : ℝ)) * h = x := by ring
  have hx2 : x + (2 / 2 - (2 : ℝ)) * h = x - h := by ring
  rw [hzpow, hx0, hx1, hx2]
  push_cast
  ring

end Papers.arxiv_2108_03772
