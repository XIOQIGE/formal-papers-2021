/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.NumberTheory.SelbergClass.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Multiset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Meromorphic.Counting.Jensen

/-!
# Definitions for Strong Multiplicity One in the Selberg Class

Core definitions for Michael Farmer, *"Strong multiplicity one for the Selberg class"*
(`arXiv:2101.02771`):

1. **Thin prime sets and zero multisets** (`multisetSymmDiff`, `primeSetCount`, `IsThinPrimeSet`,
   `zeroOrdinateMultiset`): counting primes in an exceptional set $E \subseteq \mathbb{N}$ and
   constructing the multiset $Z_F(T)$ of critical-line zero ordinates $\gamma_F \in [-T, T]$
   counted with analytic multiplicity.
2. **Hypothesis regimes and unified growth parameters** (`HasZeroCoincidenceBound`,
   `primeSquareMeanSum`, `HasPrimeSquareMeanBound`, `rhoBound`, `auxGrowth`): the zero-coincidence
   hypothesis (i) $|Z_F(T) \triangle Z_G(T)| = O(T \log T / \log \log T)$ and prime-square mean
   hypothesis (ii) $\sum_{p \le e^x} |a_F(p^2) - a_G(p^2)|^2 p^{-1} \log p \ll_\varepsilon
   \exp(\varepsilon x / \log x)$, together with $\rho(T)$ and $A_\varepsilon(x)$.
3. **Bessel-type test functions and explicit formula terms** (`farmerKernelNorm`,
   `farmerKernel`, `farmerFourier`, `farmerConstC`, `farmerErrorE`, `archimedeanLogDerivSum`,
   `archimedeanTerm`, `dirichletTerm`, `zeroSumTerm`): the compactly supported kernel $g_\mu$,
   its Fourier transform $h_\mu$, and the archimedean, Dirichlet, and critical-line zero sums
   $H_F(t, L, \mu)$, $D_F(t, L, \mu)$, and $Z_F(t, L, \mu)$.

## Main declarations

- `Papers.«arxiv-2101.02771».multisetSymmDiff`, `primeSetCount`, `IsThinPrimeSet`
- `Papers.«arxiv-2101.02771».zeroOrdinateMultiset`, `HasZeroCoincidenceBound`,
  `primeSquareMeanSum`, `HasPrimeSquareMeanBound`
- `Papers.«arxiv-2101.02771».rhoBound`, `auxGrowth`
- `Papers.«arxiv-2101.02771».farmerKernelNorm`, `farmerKernel`, `farmerFourier`,
  `farmerConstC`, `farmerErrorE`
- `Papers.«arxiv-2101.02771».archimedeanLogDerivSum`, `archimedeanTerm`, `dirichletTerm`,
  `zeroSumTerm`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 1.3 (Theorem 1.1, eq. (1), (i), (ii)): `multisetSymmDiff`, `primeSetCount`,
    `IsThinPrimeSet`, `zeroOrdinateMultiset`, `HasZeroCoincidenceBound`, `primeSquareMeanSum`,
    `HasPrimeSquareMeanBound`, `rhoBound`.
  - Section 2 (Lemma 2.1): `auxGrowth`, `farmerKernelNorm`, `farmerKernel`, `farmerFourier`,
    `farmerConstC`, `farmerErrorE`, `archimedeanLogDerivSum`, `archimedeanTerm`, `dirichletTerm`.
  - Section 3 (eq. (10)): `zeroSumTerm`.
-/

@[expose] public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass
open scoped BigOperators

noncomputable section

/-! ### 1. Thin Prime Sets and Critical-Line Zero Multisets -/

/-- Symmetric difference $A \triangle B = (A \setminus B) \cup (B \setminus A)$ of multisets. -/
def multisetSymmDiff {α : Type*} [DecidableEq α] (A B : Multiset α) : Multiset α :=
  (A - B) + (B - A)

theorem multisetSymmDiff_def {α : Type*} [DecidableEq α] (A B : Multiset α) :
    multisetSymmDiff A B = (A - B) + (B - A) := rfl

theorem count_multisetSymmDiff {α : Type*} [DecidableEq α] (A B : Multiset α) (x : α) :
    (multisetSymmDiff A B).count x = (A.count x - B.count x) + (B.count x - A.count x) := by
  simp [multisetSymmDiff_def]

@[simp]
theorem multisetSymmDiff_self {α : Type*} [DecidableEq α] (A : Multiset α) :
    multisetSymmDiff A A = 0 := by
  simp [multisetSymmDiff_def]

/-- Number of primes $p \in E$ with $p \le x$. -/
def primeSetCount (E : Set ℕ) (x : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊x⌋₊).filter fun p ↦ p.Prime ∧ p ∈ E).card

theorem primeSetCount_def (E : Set ℕ) (x : ℝ) :
    primeSetCount E x =
      let _ := Classical.decPred (· ∈ E)
      ((Finset.Icc 1 ⌊x⌋₊).filter fun p ↦ p.Prime ∧ p ∈ E).card := rfl

@[simp]
theorem primeSetCount_empty (x : ℝ) : primeSetCount ∅ x = 0 := by
  classical simp [primeSetCount_def]

/-- A set of primes $E$ is thin with exponent $\delta > 0$ if
$\#\{p \in E : p \le x\} \ll x^{1/2 - \delta}$ for all $x \ge 1$. -/
def IsThinPrimeSet (E : Set ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → (primeSetCount E x : ℝ) ≤ C * x ^ (1 / 2 - δ)

theorem isThinPrimeSet_def (E : Set ℕ) (δ : ℝ) :
    IsThinPrimeSet E δ ↔
      0 < δ ∧ ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → (primeSetCount E x : ℝ) ≤ C * x ^ (1 / 2 - δ) :=
  Iff.rfl

/-- Every finite set of primes is thin with exponent $\delta = 1/4$. -/
theorem isThinPrimeSet_of_finite {E : Set ℕ} (hE : E.Finite) : IsThinPrimeSet E (1 / 4) := by
  refine ⟨by norm_num, (hE.toFinset.card : ℝ), fun x hx ↦ ?_⟩
  have hle : primeSetCount E x ≤ hE.toFinset.card := by
    classical
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    exact hE.mem_toFinset.mpr hp.2.2
  have hpow : (1 : ℝ) ≤ x ^ (1 / 2 - (1 / 4 : ℝ)) :=
    Real.one_le_rpow hx (by norm_num)
  calc
    (primeSetCount E x : ℝ) ≤ (hE.toFinset.card : ℝ) := Nat.cast_le.mpr hle
    _ = (hE.toFinset.card : ℝ) * 1 := (mul_one _).symm
    _ ≤ (hE.toFinset.card : ℝ) * x ^ (1 / 2 - (1 / 4 : ℝ)) := by gcongr

/-- Finiteness of the critical-line zero ordinates $\gamma \in [-T, T]$ of `F.xiFunction` for
any $F \in \mathcal{S}$. -/
theorem finite_criticalLineZeroOrdinates {F : SelbergLFunction} (hF : F.IsSelbergClass)
    (T : ℝ) :
    {γ : ℝ | |γ| ≤ T ∧ F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0}.Finite := by
  let R : ℝ := |T| + 2
  let K : Set ℂ := Metric.closedBall (1 / 2 : ℂ) R
  have hf_an : AnalyticOnNhd ℂ F.xiFunction K := fun z _ ↦ hF.xiEntire.analyticAt z
  have hdiv_fin : (K ∩ Function.support (MeromorphicOn.divisor F.xiFunction K)).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact
      (isCompact_closedBall _ _) subset_rfl subset_rfl
  have hzero_fin : {z ∈ K | F.xiFunction z = 0}.Finite := by
    have huniv : AnalyticOnNhd ℂ F.xiFunction Set.univ := fun z _ ↦ hF.xiEntire.analyticAt z
    have hall_ne_top : ∀ z, analyticOrderAt F.xiFunction z ≠ ⊤ := fun z htop ↦ by
      have hev : F.xiFunction =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
      have hzero_all := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq huniv
        (fun _ _ ↦ analyticAt_const) isPreconnected_univ (Set.mem_univ z)
        (hev.filter_mono nhdsWithin_le_nhds).frequently
      exact hF.xiFunction_ne_zero_of_one_lt_re (s := 2) (by norm_num)
        (hzero_all (Set.mem_univ (2 : ℂ)))
    refine hdiv_fin.subset fun z ⟨hzK, hfz⟩ ↦ ⟨hzK, ?_⟩
    rw [Function.mem_support, ne_eq, MeromorphicOn.AnalyticOnNhd.divisor_apply hf_an hzK]
    have hord_ne : analyticOrderAt F.xiFunction z ≠ 0 :=
      (hf_an z hzK).analyticOrderAt_ne_zero.mpr hfz
    have htop := hall_ne_top z
    cases h : analyticOrderAt F.xiFunction z with
    | top => exact absurd h htop
    | coe n =>
      have hn : n ≠ 0 := fun hn0 ↦ hord_ne (by simp [h, hn0])
      simp [hn]
  refine (hzero_fin.preimage (f := fun γ : ℝ ↦ (1 / 2 : ℂ) + Complex.I * (γ : ℂ))
    fun a _ b _ hab ↦ ?_).subset fun γ hγ ↦ ?_
  · have hI : Complex.I * (a : ℂ) = Complex.I * (b : ℂ) := by linear_combination hab
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hI)
  · refine ⟨?_, hγ.2⟩
    simp only [K, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, R]
    linarith [hγ.1, le_abs_self T]

/-- The multiset $Z_F(T)$ of real critical-line zero ordinates $\gamma_F \in [-T, T]$
(so $\rho_F = 1/2 + i\gamma_F$ is a zero of $\xi_F$) counted with analytic multiplicity. -/
def zeroOrdinateMultiset (F : SelbergLFunction) (T : ℝ) : Multiset ℝ := by
  classical
  exact if hF : F.IsSelbergClass then
    (finite_criticalLineZeroOrdinates hF T).toFinset.val.bind fun γ ↦
      Multiset.replicate (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ : ℂ))) γ
  else 0

theorem count_zeroOrdinateMultiset {F : SelbergLFunction} (hF : F.IsSelbergClass)
    {T γ : ℝ} (hγT : |γ| ≤ T) :
    (zeroOrdinateMultiset F T).count γ =
      analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) := by
  classical
  simp only [zeroOrdinateMultiset, hF, ↓reduceDIte, Multiset.count_bind]
  change ∑ x ∈ (finite_criticalLineZeroOrdinates hF T).toFinset,
    (Multiset.replicate (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (x : ℂ))) x).count γ =
      analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ : ℂ))
  by_cases hzero : F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0
  · have hmem : γ ∈ (finite_criticalLineZeroOrdinates hF T).toFinset :=
      (finite_criticalLineZeroOrdinates hF T).mem_toFinset.mpr ⟨hγT, hzero⟩
    rw [Finset.sum_eq_single γ]
    · simp
    · intro x _ hx; simp [Multiset.count_replicate, hx]
    · intro hnot; exact absurd hmem hnot
  · have hnotmem : γ ∉ (finite_criticalLineZeroOrdinates hF T).toFinset := by
      rw [(finite_criticalLineZeroOrdinates hF T).mem_toFinset]; exact fun h ↦ hzero h.2
    have hord : analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0 := by
      rw [analyticOrderNatAt, ENat.toNat_eq_zero]
      exact Or.inl (analyticOrderAt_eq_zero.mpr (Or.inr hzero))
    rw [hord, Finset.sum_eq_zero]
    intro x hx
    have hne : x ≠ γ := fun h ↦ hnotmem (h ▸ hx)
    simp [Multiset.count_replicate, hne]

theorem count_zeroOrdinateMultiset_of_gt {F : SelbergLFunction} (hF : F.IsSelbergClass)
    {T γ : ℝ} (hγT : T < |γ|) :
    (zeroOrdinateMultiset F T).count γ = 0 := by
  classical
  simp only [zeroOrdinateMultiset, hF, ↓reduceDIte, Multiset.count_bind]
  let S := (finite_criticalLineZeroOrdinates hF T).toFinset
  change ∑ x ∈ S,
    (Multiset.replicate
      (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (x : ℂ))) x).count γ = 0
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [(finite_criticalLineZeroOrdinates hF T).mem_toFinset] at hx
  have hne : x ≠ γ := fun h ↦ by subst h; linarith [hx.1]
  simp [Multiset.count_replicate, hne]

@[simp]
theorem zeroOrdinateMultiset_one (T : ℝ) : zeroOrdinateMultiset SelbergLFunction.one T = 0 := by
  classical
  simp only [zeroOrdinateMultiset, SelbergLFunction.isSelbergClass_one, ↓reduceDIte]
  ext γ
  simp only [Multiset.count_bind, Multiset.count_zero]
  let S := (finite_criticalLineZeroOrdinates SelbergLFunction.isSelbergClass_one T).toFinset
  change ∑ x ∈ S,
    (Multiset.replicate
      (analyticOrderNatAt SelbergLFunction.one.xiFunction
        (1 / 2 + Complex.I * (x : ℂ))) x).count γ = 0
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [(finite_criticalLineZeroOrdinates SelbergLFunction.isSelbergClass_one T).mem_toFinset] at hx
  simp at hx

/-! ### 2. Hypothesis Regimes (i) & (ii) and Auxiliary Growth Functions -/

/-- Case (i) hypothesis: $|Z_F(T) \triangle Z_G(T)| = O(T \log T / \log \log T)$ for large $T$. -/
def HasZeroCoincidenceBound (F G : SelbergLFunction) : Prop := by
  classical
  exact ∃ C : ℝ, ∃ T₀ : ℝ, 4 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T →
      ((multisetSymmDiff (zeroOrdinateMultiset F T) (zeroOrdinateMultiset G T)).card : ℝ) ≤
        C * T * (Real.log T / Real.log (Real.log T))

/-- Prime-square mean sum $\sum_{p \le e^x} |a_F(p^2) - a_G(p^2)|^2 p^{-1} \log p$. -/
def primeSquareMeanSum (F G : SelbergLFunction) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iic ⌊Real.exp x⌋₊).filter Nat.Prime,
    ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ)

theorem primeSquareMeanSum_def (F G : SelbergLFunction) (x : ℝ) :
    primeSquareMeanSum F G x =
      ∑ p ∈ (Finset.Iic ⌊Real.exp x⌋₊).filter Nat.Prime,
        ‖F.coeff (p ^ 2) - G.coeff (p ^ 2)‖ ^ 2 / (p : ℝ) * Real.log (p : ℝ) := rfl

theorem primeSquareMeanSum_self (F : SelbergLFunction) (x : ℝ) :
    primeSquareMeanSum F F x = 0 := by
  simp [primeSquareMeanSum_def]

/-- Case (ii) hypothesis: for every $\varepsilon > 0$,
$\sum_{p \le e^x} |a_F(p^2) - a_G(p^2)|^2 p^{-1} \log p \ll_\varepsilon
\exp(\varepsilon x / \log x)$. -/
def HasPrimeSquareMeanBound (F G : SelbergLFunction) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ x₀ : ℝ, 2 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → primeSquareMeanSum F G x ≤ C * Real.exp (ε * x / Real.log x)

/-- Unified zero-density growth rate $\rho(T)$: $\log T / \log \log T$ in case (i) and
$\log T$ in case (ii). -/
def rhoBound (isCase1 : Bool) (T : ℝ) : ℝ :=
  if isCase1 then Real.log T / Real.log (Real.log T) else Real.log T

theorem rhoBound_def (isCase1 : Bool) (T : ℝ) :
    rhoBound isCase1 T =
      if isCase1 then Real.log T / Real.log (Real.log T) else Real.log T := rfl

/-- Auxiliary prime-square growth function $A_\varepsilon(x)$: $\exp(\varepsilon x)$ in case (i)
and $\exp(\varepsilon x / \log x)$ in case (ii). -/
def auxGrowth (isCase1 : Bool) (ε x : ℝ) : ℝ :=
  if isCase1 then Real.exp (ε * x) else Real.exp (ε * x / Real.log x)

theorem auxGrowth_def (isCase1 : Bool) (ε x : ℝ) :
    auxGrowth isCase1 ε x =
      if isCase1 then Real.exp (ε * x) else Real.exp (ε * x / Real.log x) := rfl

/-! ### 3. Bessel-Type Kernel $g_\mu$, Fourier Transform $h_\mu$, and Explicit Formula Terms -/

/-- Normalization factor $\frac{\Gamma(\mu + 1)}{\sqrt{\pi \mu}\,\Gamma(\mu + 1/2)}$ of $g_\mu$,
equal to $\frac{2^{2\mu}}{\pi \sqrt{\mu} \binom{2\mu}{\mu}}$ for $\mu \in \mathbb{N}$. -/
def farmerKernelNorm (μ : ℝ) : ℝ :=
  Real.Gamma (μ + 1) / (Real.sqrt (Real.pi * μ) * Real.Gamma (μ + 1 / 2))

theorem farmerKernelNorm_def (μ : ℝ) :
    farmerKernelNorm μ =
      Real.Gamma (μ + 1) / (Real.sqrt (Real.pi * μ) * Real.Gamma (μ + 1 / 2)) := rfl

/-- Compactly supported kernel $g_\mu(x)$ supported on $[-1, 1]$. -/
def farmerKernel (μ x : ℝ) : ℝ :=
  if |x| ≤ 1 then farmerKernelNorm μ * (1 - x ^ 2) ^ (μ - 1 / 2) else 0

theorem farmerKernel_def (μ x : ℝ) :
    farmerKernel μ x =
      if |x| ≤ 1 then farmerKernelNorm μ * (1 - x ^ 2) ^ (μ - 1 / 2) else 0 := rfl

@[simp]
theorem farmerKernel_zero (μ : ℝ) : farmerKernel μ 0 = farmerKernelNorm μ := by
  simp [farmerKernel_def]

theorem farmerKernel_eq_zero_of_one_lt_abs {μ x : ℝ} (hx : 1 < |x|) :
    farmerKernel μ x = 0 := by
  simp [farmerKernel_def, not_le.mpr hx]

/-- Fourier transform $h_\mu(t) = \int_{-\infty}^\infty g_\mu(x) e^{ixt}\,dx$, given by
$\frac{\Gamma(\mu + 1)}{\sqrt{\mu}} J_\mu(|t|) (2 / |t|)^\mu$ for $t \ne 0$ and $1 / \sqrt{\mu}$
at $t = 0$. -/
def farmerFourier (μ t : ℝ) : ℝ :=
  if t = 0 then 1 / Real.sqrt μ
  else (Real.Gamma (μ + 1) / Real.sqrt μ) * Real.besselJ μ |t| * (2 / |t|) ^ μ

theorem farmerFourier_def (μ t : ℝ) :
    farmerFourier μ t =
      if t = 0 then 1 / Real.sqrt μ
      else (Real.Gamma (μ + 1) / Real.sqrt μ) * Real.besselJ μ |t| * (2 / |t|) ^ μ := rfl

@[simp]
theorem farmerFourier_zero (μ : ℝ) : farmerFourier μ 0 = 1 / Real.sqrt μ := by
  simp [farmerFourier_def]

/-- Constant $C_\mu = \Gamma(\mu + 1) 2^\mu / \sqrt{\mu}$ controlling the tail decay of $h_\mu$. -/
def farmerConstC (μ : ℝ) : ℝ :=
  Real.Gamma (μ + 1) * (2 : ℝ) ^ μ / Real.sqrt μ

theorem farmerConstC_def (μ : ℝ) :
    farmerConstC μ = Real.Gamma (μ + 1) * (2 : ℝ) ^ μ / Real.sqrt μ := rfl

/-- Error function $E_\mu(T) = C_\mu / T + 1$. -/
def farmerErrorE (μ T : ℝ) : ℝ :=
  farmerConstC μ / T + 1

theorem farmerErrorE_def (μ T : ℝ) :
    farmerErrorE μ T = farmerConstC μ / T + 1 := rfl

/-- Archimedean logarithmic derivative integrand
$2 \log Q_F + \frac{\Gamma_F'}{\Gamma_F}(\frac{1}{2} + ir) +
\frac{\overline{\Gamma_F'}}{\overline{\Gamma_F}}(\frac{1}{2} - ir)$. -/
def archimedeanLogDerivSum (F : SelbergLFunction) (r : ℝ) : ℂ :=
  2 * (Real.log F.conductor : ℂ) +
    ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
      (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
        starRingEnd ℂ
          (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j)))

theorem archimedeanLogDerivSum_def (F : SelbergLFunction) (r : ℝ) :
    archimedeanLogDerivSum F r =
      2 * (Real.log F.conductor : ℂ) +
        ∑ j : Fin F.numGamma, (F.gammaScale j : ℂ) *
          (Complex.digamma ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j) +
            starRingEnd ℂ
              (Complex.digamma
                ((F.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + F.gammaShift j))) := rfl

/-- Archimedean term $H_F(t, L, \mu)$ in the shifted explicit formula. -/
def archimedeanTerm (F : SelbergLFunction) (t L μ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ r : ℝ, (farmerFourier μ (L * (r - t)) : ℂ) * archimedeanLogDerivSum F r

theorem archimedeanTerm_def (F : SelbergLFunction) (t L μ : ℝ) :
    archimedeanTerm F t L μ =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ r : ℝ, (farmerFourier μ (L * (r - t)) : ℂ) * archimedeanLogDerivSum F r := rfl

/-- Prime-power Dirichlet term $D_F(t, L, \mu)$ in the shifted explicit formula. -/
def dirichletTerm (F : SelbergLFunction) (t L μ : ℝ) : ℂ :=
  (1 / (L : ℂ)) * ∑' m : ℕ,
    ((F.genVonMangoldt m / ((m : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
        (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) +
      (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
        (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ))

theorem dirichletTerm_def (F : SelbergLFunction) (t L μ : ℝ) :
    dirichletTerm F t L μ =
      (1 / (L : ℂ)) * ∑' m : ℕ,
        ((F.genVonMangoldt m / ((m : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
            (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) +
          (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
            (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ)) := rfl

/-- Critical-line zero sum $Z_F(t, L, \mu) = \sum_{\gamma_F \in \mathbb{R}} h_\mu(L(\gamma_F - t))$
weighted by analytic multiplicity. -/
def zeroSumTerm (F : SelbergLFunction) (t L μ : ℝ) : ℂ :=
  ∑' γ : {γ : ℝ // F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0},
    (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ.1 : ℂ)) : ℂ) *
      (farmerFourier μ (L * (γ.1 - t)) : ℂ)

theorem zeroSumTerm_def (F : SelbergLFunction) (t L μ : ℝ) :
    zeroSumTerm F t L μ =
      ∑' γ : {γ : ℝ // F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0},
        (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ.1 : ℂ)) : ℂ) *
          (farmerFourier μ (L * (γ.1 - t)) : ℂ) := rfl

end

end Papers.arxiv_2101_02771
