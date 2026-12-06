module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638,
   https://arxiv.org/abs/2110.00638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SokhotskiLimit
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tempered Distributions $\Theta(x)/x^{n+1}$, $\mathrm{PV}\frac{1}{x}$, $\mathrm{Pf}\frac{1}{|x|}$,
and Lemma 2.1

This module constructs the one-dimensional tempered distributions used in Sections 1.1, 2, and
Appendix A of Cyril Belardinelli, *A short study of generalized Dirichlet Integrals via tempered
distributions*, `arXiv:2110.00638`:

1. **Heaviside unit step function `heavisideFun`** (`Real.balancedHeaviside`, Section 1.1,
   line 118) and its associated tempered distribution `heavisideDist`
   (`TemperedDistribution.heavisideReal`).
2. **Hadamard finite-part distributions** `heavisideDivPowDist n` ($\Theta(x)/x^{n+1}$),
   `heavisideDivXDist` ($\Theta(x)/x$), Cauchy principal value `pvInvDist`
   ($\mathrm{PV}\frac{1}{x}$), and Hadamard finite part `pfAbsInvDist` ($\mathrm{Pf}\frac{1}{|x|}$),
   proving both the Appendix A $\varepsilon \to 0^+$ limit representations
   (`tendsto_pvInvDist_trunc`, `tendsto_pfAbsInvDist_trunc`), the decompositions
   $\frac{\Theta(x)}{x} = \frac{1}{2}\mathrm{Pf}\frac{1}{|x|} + \frac{1}{2}\mathrm{PV}\frac{1}{x}$
   and $\mathrm{Pf}\frac{1}{|x|} = 2\frac{\Theta(x)}{x} - \mathrm{PV}\frac{1}{x}$, and
   $x \cdot \frac{\Theta(x)}{x} = \Theta$.
3. **Dirac derivatives `diracDeriv n`** ($\delta^{(n)}$, bridged to
   `TemperedDistribution.diracDeriv1D`), the coordinate-power identity
   $x^n \delta^{(n)} = (-1)^n n!\,\delta$, and **Lemma 2.1** (`iteratedDeriv_heavisideDivXDist`):
   $$\left(\frac{\Theta}{x}\right)^{(n)} = -\delta^{(n)}(x) \sum_{l=1}^{n} \frac{1}{l} +
     (-1)^n n!\,\frac{\Theta(x)}{x^{n+1}}.$$

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

open Complex Filter LineDeriv MeasureTheory Set
open scoped BigOperators Finset SchwartzMap Topology

/-! ### 1. Heaviside Unit Step Function and Distribution -/

/-- Heaviside's unit step function (`arXiv:2110.00638`, Section 1.1, lines 118–122):
$\Theta(x) = 1$ for $x > 0$, $\Theta(0) = \frac{1}{2}$, and $\Theta(x) = 0$ for $x < 0$,
reusing `Real.balancedHeaviside`. -/
noncomputable abbrev heavisideFun : ℝ → ℝ := Real.balancedHeaviside

theorem heavisideFun_pos {x : ℝ} (hx : 0 < x) : heavisideFun x = 1 :=
  Real.balancedHeaviside_of_pos hx

theorem heavisideFun_zero : heavisideFun 0 = (1 / 2 : ℝ) :=
  Real.balancedHeaviside_zero

theorem heavisideFun_neg {x : ℝ} (hx : x < 0) : heavisideFun x = 0 :=
  Real.balancedHeaviside_of_neg hx

/-- `heavisideFun` agrees almost everywhere with the indicator of `(0, ∞)`. -/
theorem heavisideFun_ae_eq_indicator :
    heavisideFun =ᵐ[volume] (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) :=
  Real.ae_eq_balancedHeaviside_indicator

/-- The Heaviside unit step function as a 1D tempered distribution on `ℝ`. -/
@[expose] noncomputable def heavisideDist : 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.heavisideReal

theorem heavisideDist_apply (φ : 𝓢(ℝ, ℂ)) :
    heavisideDist φ = ∫ x in Set.Ioi (0 : ℝ), φ x :=
  TemperedDistribution.heavisideReal_apply φ

/-- Integral representation of `heavisideDist` against `heavisideFun`. -/
theorem heavisideDist_apply_eq_integral (φ : 𝓢(ℝ, ℂ)) :
    heavisideDist φ = ∫ x : ℝ, (heavisideFun x : ℂ) * φ x := by
  rw [heavisideDist_apply, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [heavisideFun_ae_eq_indicator] with x hx
  rw [hx]
  by_cases hmem : x ∈ Set.Ioi (0 : ℝ) <;> simp [hmem]

/-- Distributional derivative of `heavisideDist` is the Dirac delta at $0$
(`arXiv:2110.00638`, line 163: $\Theta'(x) = \delta(x)$). -/
@[simp]
theorem lineDerivOp_heavisideDist :
    ∂_{(1 : ℝ)} heavisideDist = TemperedDistribution.delta (0 : ℝ) :=
  TemperedDistribution.lineDerivOp_heavisideReal

/-! ### 2. Taylor Remainder Bounds on `(0, 1]` -/

private lemma hasDerivAt_ofReal_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) x := by
  induction k with
  | zero =>
    simpa using (hasDerivAt_id x).ofReal_comp
  | succ k ih =>
    have h1 := ih.mul (hasDerivAt_id x).ofReal_comp
    convert h1 using 1
    · ext t
      simp only [Pi.mul_apply, id_eq, pow_succ']
      ring
    · simp only [id_eq, Complex.ofReal_one, mul_one]
      push_cast
      ring

private noncomputable def taylorRem (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  φ x - ∑ j ∈ Finset.range (n + 1),
    (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j

private lemma taylorRem_zero_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) : taylorRem n φ 0 = 0 := by
  simp [taylorRem, Finset.sum_range_succ']

private lemma hasDerivAt_taylorRem (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (taylorRem (n + 1) φ) (taylorRem n (∂_{(1 : ℝ)} φ) x) x := by
  have hderiv_phi : HasDerivAt (φ : ℝ → ℂ) ((∂_{(1 : ℝ)} φ) x) x := by
    simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] using φ.hasDerivAt x
  have hsum_fn :
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        (iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 / ((j + 1).factorial : ℂ)) *
          (t : ℂ) ^ (j + 1)) =
      ∑ j ∈ Finset.range (n + 1), fun t : ℝ ↦
        (iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 / ((j + 1).factorial : ℂ)) *
          (t : ℂ) ^ (j + 1) := by
    ext t
    simp
  have hsum_full :
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 2),
        (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (t : ℂ) ^ j) =
      (fun _ : ℝ ↦ iteratedDeriv 0 (φ : ℝ → ℂ) 0 / ((0 : ℕ).factorial : ℂ)) +
        fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
          (iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 / ((j + 1).factorial : ℂ)) *
            (t : ℂ) ^ (j + 1) := by
    ext t
    simp only [Pi.add_apply]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    ring
  have hsum_deriv :
      HasDerivAt
        (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 2),
          (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (t : ℂ) ^ j)
        (∑ j ∈ Finset.range (n + 1),
          (iteratedDeriv j ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 / (j.factorial : ℂ)) *
            (x : ℂ) ^ j) x := by
    rw [hsum_full]
    have hconst :
        HasDerivAt (fun _ : ℝ ↦ iteratedDeriv 0 (φ : ℝ → ℂ) 0 / ((0 : ℕ).factorial : ℂ)) 0 x :=
      hasDerivAt_const x _
    have hterms :
        HasDerivAt
          (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
            (iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 / ((j + 1).factorial : ℂ)) *
              (t : ℂ) ^ (j + 1))
          (∑ j ∈ Finset.range (n + 1),
            (iteratedDeriv j ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 / (j.factorial : ℂ)) *
              (x : ℂ) ^ j) x := by
      rw [hsum_fn]
      refine HasDerivAt.sum fun j _ ↦ ?_
      have hterm := (hasDerivAt_ofReal_pow j x).const_mul
        (iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 / ((j + 1).factorial : ℂ))
      convert hterm using 1
      have hiter :
          iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 =
            iteratedDeriv j ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
        rw [iteratedDeriv_succ']
        refine congr_fun (congr_arg (iteratedDeriv j) ?_) 0
        ext t
        simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rw [hiter, Nat.factorial_succ, Nat.cast_mul]
      have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hj1, hjf]
    simpa only [zero_add] using hconst.add hterms
  have hsub_fn :
      taylorRem (n + 1) φ =
        (φ : ℝ → ℂ) - fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 2),
          (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (t : ℂ) ^ j := by
    ext t
    simp [taylorRem]
  rw [hsub_fn]
  exact hderiv_phi.sub hsum_deriv

private lemma continuous_taylorRem (n : ℕ) (φ : 𝓢(ℝ, ℂ)) : Continuous (taylorRem n φ) := by
  unfold taylorRem
  refine φ.continuous.sub ?_
  induction (Finset.range (n + 1)) using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuous_const.mul (Complex.continuous_ofReal.pow a)).add ih

private lemma norm_taylorRem_le (n : ℕ) (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖taylorRem n φ x‖ ≤
      (SchwartzMap.seminorm ℂ 0 (n + 1) φ / ((n + 1).factorial : ℝ)) * x ^ (n + 1) := by
  induction n generalizing φ x with
  | zero =>
    have hftc :
        ∫ t in (0 : ℝ)..x, (∂_{(1 : ℝ)} φ) t = taylorRem 0 φ x := by
      have h0 : taylorRem 0 φ 0 = 0 := taylorRem_zero_apply 0 φ
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (taylorRem 0 φ) ((∂_{(1 : ℝ)} φ) t) t := by
        intro t _
        have hd : HasDerivAt (φ : ℝ → ℂ) ((∂_{(1 : ℝ)} φ) t) t := by
          simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] using
            φ.hasDerivAt t
        have hfn : taylorRem 0 φ = fun s : ℝ ↦ φ s - φ 0 := by
          ext s
          simp [taylorRem]
        rw [hfn]
        exact hd.sub_const (φ 0)
      have hint : IntervalIntegrable (fun t : ℝ ↦ (∂_{(1 : ℝ)} φ) t) volume 0 x :=
        ((∂_{(1 : ℝ)} φ).continuous).intervalIntegrable 0 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, h0, sub_zero]
    rw [← hftc]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) x, ‖(∂_{(1 : ℝ)} φ) t‖ ≤ SchwartzMap.seminorm ℂ 0 1 φ := by
      intro t _
      have h := φ.le_seminorm' ℂ 0 1 t
      simp only [pow_zero, one_mul, iteratedDeriv_one] at h
      have hd : deriv (φ : ℝ → ℂ) t = (∂_{(1 : ℝ)} φ) t := by
        simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rwa [hd] at h
    calc
      ‖∫ t in (0 : ℝ)..x, (∂_{(1 : ℝ)} φ) t‖
        ≤ SchwartzMap.seminorm ℂ 0 1 φ * |x - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun t : ℝ ↦ (∂_{(1 : ℝ)} φ) t) hbound
      _ = (SchwartzMap.seminorm ℂ 0 1 φ / ((1 : ℕ).factorial : ℝ)) * x ^ 1 := by
          rw [sub_zero, abs_of_nonneg hx0]
          simp [mul_comm]
  | succ n ih =>
    have hftc :
        ∫ t in (0 : ℝ)..x, taylorRem n (∂_{(1 : ℝ)} φ) t = taylorRem (n + 1) φ x := by
      have h0 : taylorRem (n + 1) φ 0 = 0 := taylorRem_zero_apply (n + 1) φ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_taylorRem n φ t)
        ((continuous_taylorRem n (∂_{(1 : ℝ)} φ)).intervalIntegrable 0 x), h0, sub_zero]
    rw [← hftc, intervalIntegral.integral_of_le hx0]
    have hsem :
        SchwartzMap.seminorm ℂ 0 (n + 1) (∂_{(1 : ℝ)} φ) ≤
          SchwartzMap.seminorm ℂ 0 (n + 2) φ := by
      refine SchwartzMap.seminorm_le_bound ℂ 0 (n + 1) (∂_{(1 : ℝ)} φ)
        (apply_nonneg _ _) fun t ↦ ?_
      simp only [pow_zero, one_mul]
      have hiter :
          iteratedDeriv (n + 1) ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t =
            iteratedDeriv (n + 2) (φ : ℝ → ℂ) t := by
        rw [iteratedDeriv_succ' (n := n + 1)]
        refine congr_fun (congr_arg (iteratedDeriv (n + 1) (F := ℂ)) ?_) t
        ext s
        simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hnf :
          ‖iteratedFDeriv ℝ (n + 1) ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t‖ =
            ‖iteratedDeriv (n + 1) ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t‖ :=
        norm_iteratedFDeriv_eq_norm_iteratedDeriv (F := ℂ)
          (f := ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ))
      rw [hnf, hiter]
      have hle := φ.le_seminorm' ℂ 0 (n + 2) t
      simp only [pow_zero, one_mul] at hle
      exact hle
    let C : ℝ := SchwartzMap.seminorm ℂ 0 (n + 2) φ / ((n + 1).factorial : ℝ)
    have hC : 0 ≤ C := by
      unfold C
      positivity
    have hdom :
        ∀ t ∈ Set.Ioc (0 : ℝ) x, ‖taylorRem n (∂_{(1 : ℝ)} φ) t‖ ≤ C * t ^ (n + 1) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2.trans hx1
      refine (ih (∂_{(1 : ℝ)} φ) ht0 ht1).trans ?_
      dsimp only [C]
      have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
      gcongr
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ C * t ^ (n + 1)) (Set.Ioc (0 : ℝ) x) volume :=
      ((continuous_const.mul (continuous_pow (n + 1))).integrableOn_Ioc)
    calc
      ‖∫ t in Set.Ioc (0 : ℝ) x, taylorRem n (∂_{(1 : ℝ)} φ) t‖
        ≤ ∫ t in Set.Ioc (0 : ℝ) x, ‖taylorRem n (∂_{(1 : ℝ)} φ) t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) x, C * t ^ (n + 1) :=
          setIntegral_mono_on (continuous_taylorRem n (∂_{(1 : ℝ)} φ)).norm.integrableOn_Ioc
            hint_rhs measurableSet_Ioc hdom
      _ = C * ((x ^ (n + 2) - 0 ^ (n + 2)) / ((n + 1 : ℕ) + 1 : ℝ)) := by
          rw [← intervalIntegral.integral_of_le hx0, intervalIntegral.integral_const_mul,
            integral_pow]
      _ = (SchwartzMap.seminorm ℂ 0 (n + 2) φ / ((n + 2).factorial : ℝ)) * x ^ (n + 2) := by
          have h0 : (0 : ℝ) ^ (n + 2) = 0 := zero_pow (Nat.succ_ne_zero _)
          rw [h0, sub_zero]
          unfold C
          rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
          have hf1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
          have hf2 : (((n + 1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          field_simp [hf1, hf2]
          push_cast
          ring

private lemma integrableOn_taylorRem_div_Ioc (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ taylorRem n φ x / (x : ℂ) ^ (n + 1)) (Set.Ioc (0 : ℝ) 1) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ taylorRem n φ x / (x : ℂ) ^ (n + 1)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuous_taylorRem n φ).aemeasurable.div
      ((Complex.continuous_ofReal.pow (n + 1)).aemeasurable)).aestronglyMeasurable
  let C : ℝ := SchwartzMap.seminorm ℂ 0 (n + 1) φ / ((n + 1).factorial : ℝ)
  refine Integrable.mono' (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hrem := norm_taylorRem_le n φ hx0.le hx.2
  have hpow_pos : 0 < x ^ (n + 1) := pow_pos hx0 (n + 1)
  exact (div_le_iff₀ hpow_pos).mpr hrem

private lemma integrableOn_schwartz_div_Ioi (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ) ^ (n + 1)) (Set.Ioi (1 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ φ x / (x : ℂ) ^ (n + 1)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (φ.continuous.aemeasurable.div
      ((Complex.continuous_ofReal.pow (n + 1)).aemeasurable)).aestronglyMeasurable
  let C : ℝ := SchwartzMap.seminorm ℂ 2 0 φ
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ C * x ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
  refine hint_rpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hsem := φ.le_seminorm' ℂ 2 0 x
  simp only [iteratedDeriv_zero, abs_of_pos hx0] at hsem
  have hpow_ge : x ^ 1 ≤ x ^ (n + 1) :=
    pow_le_pow_right₀ hx.le (Nat.le_add_left 1 n)
  rw [pow_one] at hpow_ge
  have hinv_le : (x ^ (n + 1))⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hpow_ge
  have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
  calc
    ‖φ x‖ / x ^ (n + 1) = ‖φ x‖ * (x ^ (n + 1))⁻¹ := div_eq_mul_inv _ _
    _ ≤ ‖φ x‖ * x⁻¹ := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
    _ = (x ^ 2 * ‖φ x‖) * (x ^ 2)⁻¹ * x⁻¹ := by
          field_simp [hx0.ne']
    _ ≤ C * (x ^ 2)⁻¹ * 1 := by
          have hinv1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
          have hC : 0 ≤ C := apply_nonneg _ _
          gcongr
    _ = C * x ^ (-2 : ℝ) := by rw [hrpow, mul_one]

/-! ### 3. Hadamard Finite-Part Distributions $\Theta(x)/x^{n+1}$, $\mathrm{PV}\frac{1}{x}$,
and $\mathrm{Pf}\frac{1}{|x|}$ -/

private noncomputable def heavisideDivPowPairing (n : ℕ) (φ : 𝓢(ℝ, ℂ)) : ℂ :=
  (∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n φ x / (x : ℂ) ^ (n + 1)) +
    (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1)) -
    ∑ j ∈ Finset.range n,
      iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ))

private lemma heavisideDivPowPairing_add (n : ℕ) (φ ψ : 𝓢(ℝ, ℂ)) :
    heavisideDivPowPairing n (φ + ψ) =
      heavisideDivPowPairing n φ + heavisideDivPowPairing n ψ := by
  unfold heavisideDivPowPairing
  have hrem_add : ∀ x : ℝ,
      taylorRem n (φ + ψ) x / (x : ℂ) ^ (n + 1) =
        taylorRem n φ x / (x : ℂ) ^ (n + 1) + taylorRem n ψ x / (x : ℂ) ^ (n + 1) := by
    intro x
    have hiter : ∀ j : ℕ,
        iteratedDeriv j ((φ + ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 =
          iteratedDeriv j (φ : ℝ → ℂ) 0 + iteratedDeriv j (ψ : ℝ → ℂ) 0 := by
      intro j
      have hfun : ((φ + ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = (φ : ℝ → ℂ) + (ψ : ℝ → ℂ) := rfl
      rw [hfun, iteratedDeriv_add (φ.smooth j).contDiffAt (ψ.smooth j).contDiffAt]
    have hsum :
        (∑ j ∈ Finset.range (n + 1),
          ((iteratedDeriv j (φ : ℝ → ℂ) 0 + iteratedDeriv j (ψ : ℝ → ℂ) 0) /
            (j.factorial : ℂ)) * (x : ℂ) ^ j) =
        (∑ j ∈ Finset.range (n + 1),
          (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j) +
        ∑ j ∈ Finset.range (n + 1),
          (iteratedDeriv j (ψ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [taylorRem, add_apply, hiter]
    rw [hsum]
    ring
  have h1 :
      ∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n (φ + ψ) x / (x : ℂ) ^ (n + 1) =
        (∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n φ x / (x : ℂ) ^ (n + 1)) +
          ∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n ψ x / (x : ℂ) ^ (n + 1) := by
    simp_rw [hrem_add]
    exact integral_add (integrableOn_taylorRem_div_Ioc n φ) (integrableOn_taylorRem_div_Ioc n ψ)
  have h2 :
      ∫ x in Set.Ioi (1 : ℝ), (φ + ψ) x / (x : ℂ) ^ (n + 1) =
        (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1)) +
          ∫ x in Set.Ioi (1 : ℝ), ψ x / (x : ℂ) ^ (n + 1) := by
    simp_rw [add_apply, add_div]
    exact integral_add (integrableOn_schwartz_div_Ioi n φ) (integrableOn_schwartz_div_Ioi n ψ)
  have h3 :
      ∑ j ∈ Finset.range n,
        iteratedDeriv j ((φ + ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ)) =
      (∑ j ∈ Finset.range n,
        iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ))) +
      ∑ j ∈ Finset.range n,
        iteratedDeriv j (ψ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : ((φ + ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = (φ : ℝ → ℂ) + (ψ : ℝ → ℂ) := rfl
    rw [hfun, iteratedDeriv_add (φ.smooth j).contDiffAt (ψ.smooth j).contDiffAt, add_div]
  rw [h1, h2, h3]
  ring

private lemma heavisideDivPowPairing_smul (n : ℕ) (c : ℂ) (φ : 𝓢(ℝ, ℂ)) :
    heavisideDivPowPairing n (c • φ) = c * heavisideDivPowPairing n φ := by
  unfold heavisideDivPowPairing
  have hiter : ∀ j : ℕ,
      iteratedDeriv j ((c • φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 = c * iteratedDeriv j (φ : ℝ → ℂ) 0 := by
    intro j
    have hfun : ((c • φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = c • (φ : ℝ → ℂ) := rfl
    rw [hfun, iteratedDeriv_const_smul (φ.smooth j).contDiffAt, smul_eq_mul]
  have h1 :
      ∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n (c • φ) x / (x : ℂ) ^ (n + 1) =
        c * ∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n φ x / (x : ℂ) ^ (n + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    have hsum :
        (∑ j ∈ Finset.range (n + 1),
          (c * iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j) =
        c * ∑ j ∈ Finset.range (n + 1),
          (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [taylorRem, smul_apply, smul_eq_mul, hiter]
    rw [hsum]
    ring
  have h2 :
      ∫ x in Set.Ioi (1 : ℝ), (c • φ) x / (x : ℂ) ^ (n + 1) =
        c * ∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    ring
  have h3 :
      ∑ j ∈ Finset.range n,
        iteratedDeriv j ((c • φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ)) =
      c * ∑ j ∈ Finset.range n,
        iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hiter]
    ring
  rw [h1, h2, h3]
  ring

private lemma norm_heavisideDivPowPairing_le (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    ‖heavisideDivPowPairing n φ‖ ≤
      ((1 / ((n + 1).factorial : ℝ)) + 1 +
          ∑ j ∈ Finset.range n, 1 / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))) *
        (({(0, n + 1), (2, 0)} ∪ (Finset.range n).image (fun j ↦ (0, j))).sup
          (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  let s : Finset (ℕ × ℕ) := {(0, n + 1), (2, 0)} ∪ (Finset.range n).image (fun j ↦ (0, j))
  let M : ℝ := (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ
  have hM_nonneg : 0 ≤ M := apply_nonneg _ _
  have hsem_le : ∀ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 φ ≤ M := fun p hp ↦
    Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) hp) φ
  have h1 :
      ‖∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n φ x / (x : ℂ) ^ (n + 1)‖ ≤
        (1 / ((n + 1).factorial : ℝ)) * M := by
    let C1 : ℝ := SchwartzMap.seminorm ℂ 0 (n + 1) φ / ((n + 1).factorial : ℝ)
    calc
      ‖∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n φ x / (x : ℂ) ^ (n + 1)‖
        ≤ ∫ x in Set.Ioc (0 : ℝ) 1, ‖taylorRem n φ x / (x : ℂ) ^ (n + 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, C1 := by
          refine setIntegral_mono_on (integrableOn_taylorRem_div_Ioc n φ).norm
            (integrableOn_const (C := C1) (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun x hx ↦ ?_
          have hx0 : 0 < x := hx.1
          have hpow_pos : 0 < x ^ (n + 1) := pow_pos hx0 (n + 1)
          rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
          exact (div_le_iff₀ hpow_pos).mpr (norm_taylorRem_le n φ hx0.le hx.2)
      _ = C1 * (volume.real (Set.Ioc (0 : ℝ) 1)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (1 / ((n + 1).factorial : ℝ)) * M := by
          rw [Real.volume_real_Ioc_of_le zero_le_one, sub_zero, mul_one]
          unfold C1
          rw [div_eq_mul_inv, one_div, mul_comm]
          have hmem : (0, n + 1) ∈ s := by simp [s]
          have hle := hsem_le (0, n + 1) hmem
          gcongr
  have h2 :
      ‖∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1)‖ ≤ 1 * M := by
    let C : ℝ := SchwartzMap.seminorm ℂ 2 0 φ
    have hint_rpow : IntegrableOn (fun x : ℝ ↦ C * x ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
    calc
      ‖∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1)‖
        ≤ ∫ x in Set.Ioi (1 : ℝ), ‖φ x / (x : ℂ) ^ (n + 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (1 : ℝ), C * x ^ (-2 : ℝ) := by
          refine setIntegral_mono_on (integrableOn_schwartz_div_Ioi n φ).norm hint_rpow
            measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
          have hx0 : 0 < x := lt_trans zero_lt_one hx
          rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
          have hsem := φ.le_seminorm' ℂ 2 0 x
          simp only [iteratedDeriv_zero, abs_of_pos hx0] at hsem
          have hpow_ge : x ^ 1 ≤ x ^ (n + 1) := pow_le_pow_right₀ hx.le (Nat.le_add_left 1 n)
          rw [pow_one] at hpow_ge
          have hinv_le : (x ^ (n + 1))⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hpow_ge
          have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
              Real.rpow_natCast]
          calc
            ‖φ x‖ / x ^ (n + 1) = ‖φ x‖ * (x ^ (n + 1))⁻¹ := div_eq_mul_inv _ _
            _ ≤ ‖φ x‖ * x⁻¹ := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
            _ = (x ^ 2 * ‖φ x‖) * (x ^ 2)⁻¹ * x⁻¹ := by field_simp [hx0.ne']
            _ ≤ C * (x ^ 2)⁻¹ * 1 := by
                  have hinv1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
                  have hC : 0 ≤ C := apply_nonneg _ _
                  gcongr
            _ = C * x ^ (-2 : ℝ) := by rw [hrpow, mul_one]
      _ = C := by
          rw [integral_const_mul,
            integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
          norm_num
      _ ≤ 1 * M := by
          rw [one_mul]
          have hmem : (2, 0) ∈ s := by simp [s]
          exact hsem_le (2, 0) hmem
  have h3 :
      ‖∑ j ∈ Finset.range n,
          iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ))‖ ≤
        (∑ j ∈ Finset.range n, 1 / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))) * M := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hjn : j < n := Finset.mem_range.mp hj
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hsem := φ.le_seminorm' ℂ 0 j 0
    simp only [pow_zero, one_mul] at hsem
    have hmem : (0, j) ∈ s :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hle : ‖iteratedDeriv j (φ : ℝ → ℂ) 0‖ ≤ M := hsem.trans (hsem_le (0, j) hmem)
    have hden_pos : 0 < (j.factorial : ℝ) * ((n - j : ℕ) : ℝ) := by
      have h1 : 0 < (j.factorial : ℝ) := by positivity
      have h2 : 0 < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjn)
      positivity
    rw [div_eq_mul_inv, one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hden_pos.le)
  unfold heavisideDivPowPairing
  calc
    ‖(∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n φ x / (x : ℂ) ^ (n + 1)) +
        (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1)) -
        ∑ j ∈ Finset.range n,
          iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ))‖
      ≤ ‖(∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n φ x / (x : ℂ) ^ (n + 1)) +
          (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1))‖ +
        ‖∑ j ∈ Finset.range n,
          iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ))‖ :=
          norm_sub_le _ _
    _ ≤ ‖∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n φ x / (x : ℂ) ^ (n + 1)‖ +
        ‖∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1)‖ +
        ‖∑ j ∈ Finset.range n,
          iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ))‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (1 / ((n + 1).factorial : ℝ)) * M + 1 * M +
          (∑ j ∈ Finset.range n, 1 / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))) * M := by
          gcongr
    _ = ((1 / ((n + 1).factorial : ℝ)) + 1 +
          ∑ j ∈ Finset.range n, 1 / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))) * M := by ring

/-- Hadamard finite-part tempered distribution $\Theta(x)/x^{n+1}$ on `ℝ` (`arXiv:2110.00638`,
Sections 1.1, 2, and Appendix A). -/
noncomputable def heavisideDivPowDist (n : ℕ) : 𝓢'(ℝ, ℂ) :=
  let P : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := heavisideDivPowPairing n
      map_add' := heavisideDivPowPairing_add n
      map_smul' := fun c φ ↦ by simpa using heavisideDivPowPairing_smul n c φ }
  let L : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
    { toLinearMap := P
      cont := by
        refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
          (norm_withSeminorms ℂ ℂ) P (.of_real fun _ ↦ ?_)
        refine ⟨{(0, n + 1), (2, 0)} ∪ (Finset.range n).image (fun j ↦ (0, j)),
          (1 / ((n + 1).factorial : ℝ)) + 1 +
            ∑ j ∈ Finset.range n, 1 / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ)),
          fun φ ↦ ?_⟩
        exact norm_heavisideDivPowPairing_le n φ }
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ L

theorem heavisideDivPowDist_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    heavisideDivPowDist n φ =
      (∫ x in Set.Ioc (0 : ℝ) 1,
          (φ x - ∑ j ∈ Finset.range (n + 1),
            (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j) /
            (x : ℂ) ^ (n + 1)) +
        (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 1)) -
        ∑ j ∈ Finset.range n,
          iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ)) := by
  dsimp only [heavisideDivPowDist, heavisideDivPowPairing, taylorRem]
  rfl

/-- The tempered distribution $\Theta(x)/x$ (`arXiv:2110.00638`, Section 1.1 and Appendix A). -/
noncomputable def heavisideDivXDist : 𝓢'(ℝ, ℂ) := heavisideDivPowDist 0

theorem heavisideDivXDist_apply (φ : 𝓢(ℝ, ℂ)) :
    heavisideDivXDist φ =
      (∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ 0) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) := by
  simp [heavisideDivXDist, heavisideDivPowDist_apply]

/-- Multiplication by the coordinate $x$ sends $\Theta(x)/x$ to the Heaviside distribution
$\Theta(x)$. -/
theorem smulLeftCLM_coord_heavisideDivXDist :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) heavisideDivXDist =
      heavisideDist := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, heavisideDivXDist_apply, heavisideDist_apply]
  have h1 :
      ∫ x in Set.Ioc (0 : ℝ) 1,
        (SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) φ x -
          SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) φ 0) / (x : ℂ) =
      ∫ x in Set.Ioc (0 : ℝ) 1, φ x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    simp [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, hxne]
  have h2 :
      ∫ x in Set.Ioi (1 : ℝ),
        SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) φ x / (x : ℂ) =
      ∫ x in Set.Ioi (1 : ℝ), φ x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one hx).ne'
    simp [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, hxne]
  rw [h1, h2, ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    φ.integrable.integrableOn φ.integrable.integrableOn, Set.Ioc_union_Ioi_eq_Ioi zero_le_one]

/-- Cauchy Principal Value $\mathrm{PV}\frac{1}{x}$ as a tempered distribution on `ℝ`
(`arXiv:2110.00638`, Appendix A, line 299). -/
noncomputable def pvInvDist : 𝓢'(ℝ, ℂ) :=
  heavisideDivXDist -
    PointwiseConvergenceCLM.precomp ℂ
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv)
      heavisideDivXDist

theorem pvInvDist_apply (φ : 𝓢(ℝ, ℂ)) :
    pvInvDist φ =
      (∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ (-x)) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), (φ x - φ (-x)) / (x : ℂ) := by
  have hneg :
      (PointwiseConvergenceCLM.precomp ℂ
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv)
        heavisideDivXDist) φ =
      (∫ x in Set.Ioc (0 : ℝ) 1, (φ (-x) - φ 0) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), φ (-x) / (x : ℂ) := by
    change heavisideDivXDist _ = _
    rw [heavisideDivXDist_apply]
    simp
  rw [pvInvDist, sub_apply, heavisideDivXDist_apply, hneg]
  let ψ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv φ
  have hint_ioc1 : IntegrableOn (fun x : ℝ ↦ (φ x - φ 0) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume :=
    by simpa [taylorRem] using integrableOn_taylorRem_div_Ioc 0 φ
  have hint_ioc2 : IntegrableOn (fun x : ℝ ↦ (φ (-x) - φ 0) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume :=
    by simpa [taylorRem, ψ] using integrableOn_taylorRem_div_Ioc 0 ψ
  have hint_ioi1 : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume :=
    by simpa using integrableOn_schwartz_div_Ioi 0 φ
  have hint_ioi2 : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume :=
    by simpa [ψ] using integrableOn_schwartz_div_Ioi 0 ψ
  have hioc :
      (∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ 0) / (x : ℂ)) -
        (∫ x in Set.Ioc (0 : ℝ) 1, (φ (-x) - φ 0) / (x : ℂ)) =
      ∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ (-x)) / (x : ℂ) := by
    rw [← integral_sub hint_ioc1 hint_ioc2]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    ring
  have hioi :
      (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ)) -
        (∫ x in Set.Ioi (1 : ℝ), φ (-x) / (x : ℂ)) =
      ∫ x in Set.Ioi (1 : ℝ), (φ x - φ (-x)) / (x : ℂ) := by
    rw [← integral_sub hint_ioi1 hint_ioi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  calc
    (∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ 0) / (x : ℂ)) +
        (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ)) -
      ((∫ x in Set.Ioc (0 : ℝ) 1, (φ (-x) - φ 0) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), φ (-x) / (x : ℂ))
      = ((∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ 0) / (x : ℂ)) -
          ∫ x in Set.Ioc (0 : ℝ) 1, (φ (-x) - φ 0) / (x : ℂ)) +
        ((∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ)) -
          ∫ x in Set.Ioi (1 : ℝ), φ (-x) / (x : ℂ)) := by ring
    _ = (∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ (-x)) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), (φ x - φ (-x)) / (x : ℂ) := by rw [hioc, hioi]

/-- Hadamard finite part $\mathrm{Pf}\frac{1}{|x|}$ as a tempered distribution on `ℝ`
(`arXiv:2110.00638`, Appendix A, line 300). -/
noncomputable def pfAbsInvDist : 𝓢'(ℝ, ℂ) :=
  heavisideDivXDist +
    PointwiseConvergenceCLM.precomp ℂ
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv)
      heavisideDivXDist

theorem pfAbsInvDist_apply (φ : 𝓢(ℝ, ℂ)) :
    pfAbsInvDist φ =
      (∫ x in Set.Ioc (0 : ℝ) 1, (φ x + φ (-x) - 2 * φ 0) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), (φ x + φ (-x)) / (x : ℂ) := by
  have hneg :
      (PointwiseConvergenceCLM.precomp ℂ
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv)
        heavisideDivXDist) φ =
      (∫ x in Set.Ioc (0 : ℝ) 1, (φ (-x) - φ 0) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), φ (-x) / (x : ℂ) := by
    change heavisideDivXDist _ = _
    rw [heavisideDivXDist_apply]
    simp
  rw [pfAbsInvDist, add_apply, heavisideDivXDist_apply, hneg]
  let ψ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv φ
  have hint_ioc1 : IntegrableOn (fun x : ℝ ↦ (φ x - φ 0) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume :=
    by simpa [taylorRem] using integrableOn_taylorRem_div_Ioc 0 φ
  have hint_ioc2 : IntegrableOn (fun x : ℝ ↦ (φ (-x) - φ 0) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume :=
    by simpa [taylorRem, ψ] using integrableOn_taylorRem_div_Ioc 0 ψ
  have hint_ioi1 : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume :=
    by simpa using integrableOn_schwartz_div_Ioi 0 φ
  have hint_ioi2 : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume :=
    by simpa [ψ] using integrableOn_schwartz_div_Ioi 0 ψ
  have hioc :
      (∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ 0) / (x : ℂ)) +
        (∫ x in Set.Ioc (0 : ℝ) 1, (φ (-x) - φ 0) / (x : ℂ)) =
      ∫ x in Set.Ioc (0 : ℝ) 1, (φ x + φ (-x) - 2 * φ 0) / (x : ℂ) := by
    rw [← integral_add hint_ioc1 hint_ioc2]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    ring
  have hioi :
      (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ)) +
        (∫ x in Set.Ioi (1 : ℝ), φ (-x) / (x : ℂ)) =
      ∫ x in Set.Ioi (1 : ℝ), (φ x + φ (-x)) / (x : ℂ) := by
    rw [← integral_add hint_ioi1 hint_ioi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  calc
    (∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ 0) / (x : ℂ)) +
        (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ)) +
      ((∫ x in Set.Ioc (0 : ℝ) 1, (φ (-x) - φ 0) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), φ (-x) / (x : ℂ))
      = ((∫ x in Set.Ioc (0 : ℝ) 1, (φ x - φ 0) / (x : ℂ)) +
          ∫ x in Set.Ioc (0 : ℝ) 1, (φ (-x) - φ 0) / (x : ℂ)) +
        ((∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ)) +
          ∫ x in Set.Ioi (1 : ℝ), φ (-x) / (x : ℂ)) := by ring
    _ = (∫ x in Set.Ioc (0 : ℝ) 1, (φ x + φ (-x) - 2 * φ 0) / (x : ℂ)) +
        ∫ x in Set.Ioi (1 : ℝ), (φ x + φ (-x)) / (x : ℂ) := by rw [hioc, hioi]

/-- Appendix A identity (`arXiv:2110.00638`, line 294):
$\Theta(x)/x = \frac{1}{2}\mathrm{Pf}\frac{1}{|x|} + \frac{1}{2}\mathrm{PV}\frac{1}{x}$. -/
theorem heavisideDivXDist_eq_half_pfAbsInv_add_half_pvInv :
    heavisideDivXDist =
      ((1 / 2 : ℂ) • pfAbsInvDist) + ((1 / 2 : ℂ) • pvInvDist) := by
  ext φ
  simp only [add_apply, smul_apply, smul_eq_mul, pfAbsInvDist, pvInvDist, sub_apply]
  ring

/-- Appendix A identity (`arXiv:2110.00638`, line 312):
$\mathrm{Pf}\frac{1}{|x|} = 2\,\Theta(x)/x - \mathrm{PV}\frac{1}{x}$. -/
theorem pfAbsInvDist_eq_two_mul_heavisideDivX_sub_pvInv :
    pfAbsInvDist = ((2 : ℂ) • heavisideDivXDist) - pvInvDist := by
  ext φ
  simp only [sub_apply, smul_apply, smul_eq_mul, pfAbsInvDist, pvInvDist, add_apply]
  ring

private lemma tendsto_setIntegral_Ioc_zero_one {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioc ε 1, g x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Set.Ioc (0 : ℝ) 1, g x)) := by
  have hlim :
      Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, (Set.Ioc ε 1).indicator g x)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Set.Ioc (0 : ℝ) 1, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun ε ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self g x)
      hg.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < x :=
      eventually_nhdsWithin_iff.mpr ((eventually_lt_nhds hx.1).mono fun ε hε _ ↦ hε)
    exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ by simp [Set.mem_Ioc, hε, hx.2])
  refine hlim.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    eventually_nhdsWithin_iff.mpr
      ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).mono fun _ h1 h0 ↦ ⟨h0, h1⟩)
  filter_upwards [hmem] with ε hε
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hε.1.le)]

/-- **Appendix A definition of $\mathrm{PV}\frac{1}{x}$** (`arXiv:2110.00638`, line 299):
$$\mathrm{PV}\frac{1}{x}(\varphi) =
  \lim_{\varepsilon \to 0^+} \int_{|x| > \varepsilon} \frac{\varphi(x)}{x}\,\mathrm{d}x.$$ -/
theorem tendsto_pvInvDist_trunc (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        (∫ x in Set.Iio (-ε), φ x / (x : ℂ)) + ∫ x in Set.Ioi ε, φ x / (x : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (pvInvDist φ)) := by
  let ψ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv φ
  have hint_ioc :
      IntegrableOn (fun x : ℝ ↦ (φ x - φ (-x)) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ (φ x - φ 0) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume := by
      simpa [taylorRem] using integrableOn_taylorRem_div_Ioc 0 φ
    have h2 : IntegrableOn (fun x : ℝ ↦ (φ (-x) - φ 0) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume := by
      simpa [taylorRem, ψ] using integrableOn_taylorRem_div_Ioc 0 ψ
    refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
    dsimp only [Pi.sub_apply]
    ring
  have hint_ioi :
      IntegrableOn (fun x : ℝ ↦ (φ x - φ (-x)) / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
      simpa using integrableOn_schwartz_div_Ioi 0 φ
    have h2 : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
      simpa [ψ] using integrableOn_schwartz_div_Ioi 0 ψ
    refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    ring
  have hlim :
      Tendsto
        (fun ε : ℝ ↦
          (∫ x in Set.Ioc ε 1, (φ x - φ (-x)) / (x : ℂ)) +
            ∫ x in Set.Ioi (1 : ℝ), (φ x - φ (-x)) / (x : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (pvInvDist φ)) := by
    rw [pvInvDist_apply]
    exact (tendsto_setIntegral_Ioc_zero_one hint_ioc).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le
  have hneg_int :
      (∫ x in Set.Iio (-ε), φ x / (x : ℂ)) = -(∫ x in Set.Ioi ε, φ (-x) / (x : ℂ)) := by
    have hpre : (Neg.neg ⁻¹' Set.Iio (-ε) : Set ℝ) = Set.Ioi ε := by
      ext x
      simp
    have hmp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Iio (-ε))
    rw [hpre] at hmp
    rw [← hmp, ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hε0 hx).ne'
    simp [div_neg]
  have hint_pos : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioi ε) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioc ε 1) volume := by
      have hcont : ContinuousOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Icc ε 1) :=
        φ.continuous.continuousOn.div Complex.continuous_ofReal.continuousOn
          fun x hx ↦ Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hε0 hx.1).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
      simpa using integrableOn_schwartz_div_Ioi 0 φ
    rw [← Set.Ioc_union_Ioi_eq_Ioi hε1]
    exact h1.union h2
  have hint_neg : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioi ε) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioc ε 1) volume := by
      have hcont : ContinuousOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Icc ε 1) :=
        (φ.continuous.comp continuous_neg).continuousOn.div Complex.continuous_ofReal.continuousOn
          fun x hx ↦ Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hε0 hx.1).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
      simpa [ψ] using integrableOn_schwartz_div_Ioi 0 ψ
    rw [← Set.Ioc_union_Ioi_eq_Ioi hε1]
    exact h1.union h2
  have hsub_int :
      (∫ x in Set.Ioi ε, (φ x - φ (-x)) / (x : ℂ)) =
        (∫ x in Set.Ioc ε 1, (φ x - φ (-x)) / (x : ℂ)) +
          ∫ x in Set.Ioi (1 : ℝ), (φ x - φ (-x)) / (x : ℂ) := by
    have hint_s :
        IntegrableOn (fun x : ℝ ↦ (φ x - φ (-x)) / (x : ℂ)) (Set.Ioi ε) volume := by
      refine (hint_pos.sub hint_neg).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.sub_apply]
      ring
    rw [← Set.Ioc_union_Ioi_eq_Ioi hε1,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_s.mono_set Set.Ioc_subset_Ioi_self)
        (hint_s.mono_set (Set.Ioi_subset_Ioi hε1))]
  rw [hneg_int, neg_add_eq_sub, ← MeasureTheory.integral_sub hint_pos hint_neg, ← hsub_int]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  ring

/-- **Appendix A Hadamard finite-part definition of $\mathrm{Pf}\frac{1}{|x|}$**
(`arXiv:2110.00638`, line 300):
$$\mathrm{Pf}\frac{1}{|x|}(\varphi) =
  \lim_{\varepsilon \to 0^+} \left(\int_{|x| > \varepsilon} \frac{\varphi(x)}{|x|}\,\mathrm{d}x +
    2\varphi(0)\ln\varepsilon\right).$$ -/
theorem tendsto_pfAbsInvDist_trunc (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        ((∫ x in Set.Iio (-ε), φ x / ((|x| : ℝ) : ℂ)) +
          ∫ x in Set.Ioi ε, φ x / ((|x| : ℝ) : ℂ)) + 2 * φ 0 * (Real.log ε : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (pfAbsInvDist φ)) := by
  let ψ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv φ
  have hint_ioc :
      IntegrableOn (fun x : ℝ ↦ (φ x + φ (-x) - 2 * φ 0) / (x : ℂ))
        (Set.Ioc (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ (φ x - φ 0) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume := by
      simpa [taylorRem] using integrableOn_taylorRem_div_Ioc 0 φ
    have h2 : IntegrableOn (fun x : ℝ ↦ (φ (-x) - φ 0) / (x : ℂ)) (Set.Ioc (0 : ℝ) 1) volume := by
      simpa [taylorRem, ψ] using integrableOn_taylorRem_div_Ioc 0 ψ
    refine (h1.add h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
    dsimp only [Pi.add_apply]
    ring
  have hlim :
      Tendsto
        (fun ε : ℝ ↦
          (∫ x in Set.Ioc ε 1, (φ x + φ (-x) - 2 * φ 0) / (x : ℂ)) +
            ∫ x in Set.Ioi (1 : ℝ), (φ x + φ (-x)) / (x : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (pfAbsInvDist φ)) := by
    rw [pfAbsInvDist_apply]
    exact (tendsto_setIntegral_Ioc_zero_one hint_ioc).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le
  have hneg_int :
      (∫ x in Set.Iio (-ε), φ x / ((|x| : ℝ) : ℂ)) = ∫ x in Set.Ioi ε, φ (-x) / (x : ℂ) := by
    have hpre : (Neg.neg ⁻¹' Set.Iio (-ε) : Set ℝ) = Set.Ioi ε := by
      ext x
      simp
    have hmp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ ↦ φ x / ((|x| : ℝ) : ℂ))
        (Set.Iio (-ε))
    rw [hpre] at hmp
    rw [← hmp]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp [abs_neg, abs_of_pos (lt_trans hε0 hx)]
  have hpos_int :
      (∫ x in Set.Ioi ε, φ x / ((|x| : ℝ) : ℂ)) = ∫ x in Set.Ioi ε, φ x / (x : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_of_pos (lt_trans hε0 hx)]
  have hint_pos : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioi ε) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioc ε 1) volume := by
      have hcont : ContinuousOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Icc ε 1) :=
        φ.continuous.continuousOn.div Complex.continuous_ofReal.continuousOn
          fun x hx ↦ Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hε0 hx.1).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
      simpa using integrableOn_schwartz_div_Ioi 0 φ
    rw [← Set.Ioc_union_Ioi_eq_Ioi hε1]
    exact h1.union h2
  have hint_neg : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioi ε) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioc ε 1) volume := by
      have hcont : ContinuousOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Icc ε 1) :=
        (φ.continuous.comp continuous_neg).continuousOn.div Complex.continuous_ofReal.continuousOn
          fun x hx ↦ Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hε0 hx.1).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun x : ℝ ↦ φ (-x) / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
      simpa [ψ] using integrableOn_schwartz_div_Ioi 0 ψ
    rw [← Set.Ioc_union_Ioi_eq_Ioi hε1]
    exact h1.union h2
  have hlog_int :
      (∫ x in Set.Ioc ε 1, (2 * φ 0) / (x : ℂ)) = -(2 * φ 0 * (Real.log ε : ℂ)) := by
    have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc ε 1) volume := by
      have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Icc ε 1) :=
        continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le hε0 hx.1).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h1 :
        (∫ x in Set.Ioc ε 1, (2 * φ 0) / (x : ℂ)) =
          (2 * φ 0) * ((∫ x in Set.Ioc ε 1, x⁻¹ : ℝ) : ℂ) := by
      have hcomm := (Complex.ofRealCLM.integral_comp_comm hint_inv).symm
      change ((∫ x in Set.Ioc ε 1, x⁻¹ : ℝ) : ℂ) = ∫ x in Set.Ioc ε 1, ((x⁻¹ : ℝ) : ℂ) at hcomm
      rw [hcomm, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      push_cast
      ring
    rw [h1, ← intervalIntegral.integral_of_le hε1, integral_inv_of_pos hε0 zero_lt_one,
      one_div, Real.log_inv]
    push_cast
    ring
  have hioc_eq :
      (∫ x in Set.Ioc ε 1, (φ x + φ (-x)) / (x : ℂ)) + 2 * φ 0 * (Real.log ε : ℂ) =
        ∫ x in Set.Ioc ε 1, (φ x + φ (-x) - 2 * φ 0) / (x : ℂ) := by
    have hint_c : IntegrableOn (fun x : ℝ ↦ (2 * φ 0) / (x : ℂ)) (Set.Ioc ε 1) volume := by
      have hcont : ContinuousOn (fun x : ℝ ↦ (2 * φ 0) / (x : ℂ)) (Set.Icc ε 1) :=
        continuousOn_const.div Complex.continuous_ofReal.continuousOn
          fun x hx ↦ Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hε0 hx.1).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_s : IntegrableOn (fun x : ℝ ↦ (φ x + φ (-x)) / (x : ℂ)) (Set.Ioc ε 1) volume := by
      refine ((hint_pos.add hint_neg).mono_set Set.Ioc_subset_Ioi_self).congr_fun
        (fun x _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioc
    have hsub := MeasureTheory.integral_sub hint_s hint_c
    rw [hlog_int] at hsub
    have hring :
        (∫ x in Set.Ioc ε 1, (φ x + φ (-x)) / (x : ℂ)) - -(2 * φ 0 * (Real.log ε : ℂ)) =
          (∫ x in Set.Ioc ε 1, (φ x + φ (-x)) / (x : ℂ)) + 2 * φ 0 * (Real.log ε : ℂ) := by ring
    rw [← hring, ← hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    ring
  have hsplit :
      (∫ x in Set.Ioi ε, φ (-x) / (x : ℂ) + φ x / (x : ℂ)) =
        (∫ x in Set.Ioc ε 1, (φ x + φ (-x)) / (x : ℂ)) +
          ∫ x in Set.Ioi (1 : ℝ), (φ x + φ (-x)) / (x : ℂ) := by
    have hint_sum :
        IntegrableOn (fun x : ℝ ↦ (φ x + φ (-x)) / (x : ℂ)) (Set.Ioi ε) volume := by
      refine (hint_pos.add hint_neg).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.add_apply]
      ring
    have heq_ioi :
        (∫ x in Set.Ioi ε, φ (-x) / (x : ℂ) + φ x / (x : ℂ)) =
          ∫ x in Set.Ioi ε, (φ x + φ (-x)) / (x : ℂ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      ring
    rw [heq_ioi, ← Set.Ioc_union_Ioi_eq_Ioi hε1,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_sum.mono_set Set.Ioc_subset_Ioi_self)
        (hint_sum.mono_set (Set.Ioi_subset_Ioi hε1))]
  rw [hneg_int, hpos_int, ← MeasureTheory.integral_add hint_neg hint_pos, hsplit]
  linear_combination -hioc_eq

/-! ### 4. Dirac Derivatives and Lemma 2.1 -/

/-- The $n$-th derivative $\delta^{(n)}$ of the 1D Dirac delta distribution on `ℝ`
(`arXiv:2110.00638`, Section 2, line 150). -/
@[expose] noncomputable def diracDeriv (n : ℕ) : 𝓢'(ℝ, ℂ) :=
  (LineDeriv.lineDerivOp (1 : ℝ))^[n] (TemperedDistribution.delta (0 : ℝ))

@[simp]
theorem diracDeriv_zero : diracDeriv 0 = TemperedDistribution.delta (0 : ℝ) := rfl

theorem diracDeriv_succ (n : ℕ) :
    diracDeriv (n + 1) = ∂_{(1 : ℝ)} (diracDeriv n) :=
  Function.iterate_succ_apply' _ n _

@[simp]
theorem lineDerivOp_diracDeriv (n : ℕ) :
    ∂_{(1 : ℝ)} (diracDeriv n) = diracDeriv (n + 1) :=
  (diracDeriv_succ n).symm

/-- Canonical identification of `diracDeriv n` on `ℝ` with `TemperedDistribution.diracDeriv1D n`
on `EuclideanSpace ℝ (Fin 1)` via `TemperedDistribution.realToFin1CLE`. -/
theorem realToFin1CLE_diracDeriv (n : ℕ) :
    TemperedDistribution.realToFin1CLE (diracDeriv n) = TemperedDistribution.diracDeriv1D n := by
  induction n with
  | zero =>
    rw [diracDeriv_zero, TemperedDistribution.diracDeriv1D_zero,
      TemperedDistribution.realToFin1CLE_delta]
    congr 1
    ext i
    simp
  | succ n ih =>
    rw [diracDeriv_succ, ← TemperedDistribution.lineDerivOp_realToFin1CLE, ih,
      TemperedDistribution.diracDeriv1D_succ]

@[simp]
theorem diracDeriv_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    diracDeriv n φ = (-1 : ℂ) ^ n * iteratedDeriv n (φ : ℝ → ℂ) 0 := by
  induction n generalizing φ with
  | zero => simp [diracDeriv]
  | succ n ih =>
    rw [diracDeriv_succ, TemperedDistribution.lineDerivOp_apply_apply, map_neg, ih,
      iteratedDeriv_succ', pow_succ']
    have hderiv :
        ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv (φ : ℝ → ℂ) := by
      ext x
      simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hderiv]
    ring

/-- Coordinate-power identity for Dirac derivatives (`arXiv:2110.00638`, line 178:
$x^n \delta^{(n)}(x) = (-1)^n n!\,\delta(x)$), deduced from
`TemperedDistribution.smulLeftCLM_pow_diracDeriv1D_of_le` via
`TemperedDistribution.realToFin1CLE`. -/
theorem smulLeftCLM_pow_diracDeriv (n : ℕ) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n) (diracDeriv n) =
      ((-1 : ℂ) ^ n * (n.factorial : ℂ)) • TemperedDistribution.delta (0 : ℝ) := by
  apply TemperedDistribution.realToFin1CLE.injective
  have h1 :=
    TemperedDistribution.smulLeftCLM_realToFin1CLE (F := ℂ)
      (g := fun x : ℝ ↦ (x : ℂ) ^ n) (Complex.hasTemperateGrowth_ofReal.pow n) (diracDeriv n)
  have h2 := TemperedDistribution.smulLeftCLM_pow_diracDeriv1D_of_le (le_rfl : n ≤ n)
  rw [Nat.sub_self, Nat.descFactorial_self, TemperedDistribution.diracDeriv1D_zero,
    ← realToFin1CLE_diracDeriv n] at h2
  have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
    ext i
    simp
  rw [← h1, h2, map_smul, TemperedDistribution.realToFin1CLE_delta, h0]

private lemma tendsto_taylorRem_div_nhdsGT_zero (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ taylorRem (n + 1) φ ε / (ε : ℂ) ^ (n + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C : ℝ := SchwartzMap.seminorm ℂ 0 (n + 2) φ / ((n + 2).factorial : ℝ)
  have hC : 0 ≤ C := by
    unfold C
    positivity
  have hzero : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [self_mem_nhdsWithin] with _ _
    exact norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : 0 < ε := hε.1
    rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    have hrem : ‖taylorRem (n + 1) φ ε‖ ≤ C * ε ^ (n + 2) :=
      norm_taylorRem_le (n + 1) φ hε0.le hε.2.le
    have hpow_pos : 0 < ε ^ (n + 1) := pow_pos hε0 (n + 1)
    refine (div_le_iff₀ hpow_pos).mpr ?_
    calc
      ‖taylorRem (n + 1) φ ε‖
        ≤ C * ε ^ (n + 2) := hrem
      _ = (C * ε) * ε ^ (n + 1) := by
          rw [pow_succ]
          ring

private lemma hasDerivAt_taylorRem_div {n : ℕ} (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ taylorRem (n + 1) φ t / (t : ℂ) ^ (n + 1))
      (taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1) -
        ((n + 1 : ℕ) : ℂ) * (taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2))) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hpow_ne : (x : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hxC
  have hquot := (hasDerivAt_taylorRem n φ x).div (hasDerivAt_ofReal_pow n x) hpow_ne
  convert hquot using 1
  rw [pow_succ (x : ℂ) (n + 1), pow_succ (x : ℂ) n]
  field_simp [hxC]

private lemma hasDerivAt_schwartz_div {n : ℕ} (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ φ t / (t : ℂ) ^ (n + 1))
      ((∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1) -
        ((n + 1 : ℕ) : ℂ) * (φ x / (x : ℂ) ^ (n + 2))) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hpow_ne : (x : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hxC
  have hd : HasDerivAt (φ : ℝ → ℂ) ((∂_{(1 : ℝ)} φ) x) x := by
    simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] using φ.hasDerivAt x
  have hquot := hd.div (hasDerivAt_ofReal_pow n x) hpow_ne
  convert hquot using 1
  rw [pow_succ (x : ℂ) (n + 1), pow_succ (x : ℂ) n]
  field_simp [hxC]

/-- Single-step distributional derivative of $\Theta(x)/x^{n+1}$ (`arXiv:2110.00638`, Section 2,
lines 156 and 171):
$$\left(\frac{\Theta(x)}{x^{n+1}}\right)' = \frac{(-1)^{n+1}}{(n+1)!} \delta^{(n+1)}(x) -
  (n + 1) \frac{\Theta(x)}{x^{n+2}}.$$ -/
theorem lineDerivOp_heavisideDivPowDist (n : ℕ) :
    ∂_{(1 : ℝ)} (heavisideDivPowDist n) =
      ((-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) • diracDeriv (n + 1) -
        ((n + 1 : ℕ) : ℂ) • heavisideDivPowDist (n + 1) := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, sub_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, diracDeriv_apply, heavisideDivPowDist_apply,
    heavisideDivPowDist_apply]
  -- 1. Integration by parts on Ioc 0 1 via ε → 0⁺
  have hint_ioc :
      (∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1)) -
        ((n + 1 : ℕ) : ℂ) *
          (∫ x in Set.Ioc (0 : ℝ) 1, taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2)) =
      taylorRem (n + 1) φ 1 := by
    have hlim_lhs :
        Tendsto
          (fun ε : ℝ ↦
            (∫ x in Set.Ioc ε 1, taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1)) -
              ((n + 1 : ℕ) : ℂ) *
                (∫ x in Set.Ioc ε 1, taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2)))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1)) -
            ((n + 1 : ℕ) : ℂ) *
              (∫ x in Set.Ioc (0 : ℝ) 1, taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2)))) :=
      (tendsto_setIntegral_Ioc_zero_one (integrableOn_taylorRem_div_Ioc n (∂_{(1 : ℝ)} φ))).sub
        ((tendsto_setIntegral_Ioc_zero_one
          (integrableOn_taylorRem_div_Ioc (n + 1) φ)).const_mul _)
    have hlim_rhs :
        Tendsto
          (fun ε : ℝ ↦ taylorRem (n + 1) φ 1 - taylorRem (n + 1) φ ε / (ε : ℂ) ^ (n + 1))
          (𝓝[>] (0 : ℝ))
          (𝓝 (taylorRem (n + 1) φ 1)) := by
      simpa using tendsto_const_nhds.sub (tendsto_taylorRem_div_nhdsGT_zero n φ)
    have heq_ev :
        (fun ε : ℝ ↦
          (∫ x in Set.Ioc ε 1, taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1)) -
            ((n + 1 : ℕ) : ℂ) *
              (∫ x in Set.Ioc ε 1, taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ ↦ taylorRem (n + 1) φ 1 - taylorRem (n + 1) φ ε / (ε : ℂ) ^ (n + 1)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hε0 : 0 < ε := hε.1
      have hε1 : ε ≤ 1 := hε.2.le
      have hint1 :
          IntegrableOn (fun x : ℝ ↦ taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1))
            (Set.Ioc ε 1) volume :=
        (integrableOn_taylorRem_div_Ioc n (∂_{(1 : ℝ)} φ)).mono_set (Set.Ioc_subset_Ioc_left hε0.le)
      have hint2 :
          IntegrableOn (fun x : ℝ ↦ taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2))
            (Set.Ioc ε 1) volume :=
        (integrableOn_taylorRem_div_Ioc (n + 1) φ).mono_set (Set.Ioc_subset_Ioc_left hε0.le)
      rw [← integral_const_mul, ← integral_sub hint1 (hint2.const_mul _),
        ← intervalIntegral.integral_of_le hε1]
      have hderiv_on : ∀ x ∈ Set.uIcc ε 1,
          HasDerivAt (fun t : ℝ ↦ taylorRem (n + 1) φ t / (t : ℂ) ^ (n + 1))
            (taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1) -
              ((n + 1 : ℕ) : ℂ) * (taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2))) x := by
        intro x hx
        rw [Set.uIcc_of_le hε1] at hx
        exact hasDerivAt_taylorRem_div φ (lt_of_lt_of_le hε0 hx.1).ne'
      have hint_int :
          IntervalIntegrable
            (fun x : ℝ ↦ taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1) -
              ((n + 1 : ℕ) : ℂ) * (taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2)))
            volume ε 1 := by
        have hint_sub :
            IntegrableOn
              (fun x : ℝ ↦ taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1) -
                ((n + 1 : ℕ) : ℂ) * (taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2)))
              (Set.Ioc ε 1) volume :=
          hint1.sub (hint2.const_mul _)
        rw [intervalIntegrable_iff, Set.uIoc_of_le hε1]
        exact hint_sub
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_int]
      simp
    exact tendsto_nhds_unique (hlim_lhs.congr' heq_ev) hlim_rhs
  -- 2. Integration by parts on Ioi 1
  have hint_ioi :
      (∫ x in Set.Ioi (1 : ℝ), (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1)) -
        ((n + 1 : ℕ) : ℂ) * (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 2)) = -φ 1 := by
    have hint1 :
        IntegrableOn (fun x : ℝ ↦ (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_schwartz_div_Ioi n (∂_{(1 : ℝ)} φ)
    have hint2 :
        IntegrableOn (fun x : ℝ ↦ φ x / (x : ℂ) ^ (n + 2)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_schwartz_div_Ioi (n + 1) φ
    rw [← integral_const_mul, ← integral_sub hint1 (hint2.const_mul _)]
    have htend : Tendsto (fun x : ℝ ↦ φ x / (x : ℂ) ^ (n + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hzero : Tendsto (fun x : ℝ ↦ SchwartzMap.seminorm ℂ 0 0 φ * x⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := SchwartzMap.seminorm ℂ 0 0 φ)).mul
          tendsto_inv_atTop_zero
      refine squeeze_zero' ?_ ?_ hzero
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x (hx : 1 < x)
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        have hsem := φ.le_seminorm' ℂ 0 0 x
        simp only [pow_zero, one_mul, iteratedDeriv_zero] at hsem
        have hpow_ge : x ^ 1 ≤ x ^ (n + 1) := pow_le_pow_right₀ hx.le (Nat.le_add_left 1 n)
        rw [pow_one] at hpow_ge
        have hinv_le : (x ^ (n + 1))⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hpow_ge
        calc
          ‖φ x‖ / x ^ (n + 1) = ‖φ x‖ * (x ^ (n + 1))⁻¹ := div_eq_mul_inv _ _
          _ ≤ SchwartzMap.seminorm ℂ 0 0 φ * x⁻¹ := by
                have hC : 0 ≤ SchwartzMap.seminorm ℂ 0 0 φ := apply_nonneg _ _
                gcongr
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t : ℝ ↦ φ t / (t : ℂ) ^ (n + 1))
      (f' := fun t : ℝ ↦ (∂_{(1 : ℝ)} φ) t / (t : ℂ) ^ (n + 1) -
        ((n + 1 : ℕ) : ℂ) * (φ t / (t : ℂ) ^ (n + 2)))
      (a := 1) (m := 0)
      (by
        refine ContinuousAt.continuousWithinAt ?_
        exact (φ.continuous.continuousAt).div
          ((Complex.continuous_ofReal.pow (n + 1)).continuousAt)
          (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr one_ne_zero)))
      (fun x (hx : 1 < x) ↦ hasDerivAt_schwartz_div φ (lt_trans zero_lt_one hx).ne')
      (hint1.sub (hint2.const_mul _)) htend
    rw [hftc]
    simp
  -- 3. Combine boundary sums
  have hiter_deriv : ∀ j : ℕ,
      iteratedDeriv j ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 =
        iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 := by
    intro j
    rw [iteratedDeriv_succ']
    refine congr_fun (congr_arg (iteratedDeriv j) ?_) 0
    ext t
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hsum_combine :
      (∑ j ∈ Finset.range (n + 2),
          iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) +
        ∑ j ∈ Finset.range n,
          iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ)) =
      iteratedDeriv (n + 1) (φ : ℝ → ℂ) 0 / ((n + 1).factorial : ℂ) +
        ((n + 1 : ℕ) : ℂ) *
          ∑ j ∈ Finset.range (n + 1),
            iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n + 1 - j : ℕ) : ℂ)) := by
    have hshift :
        ∑ j ∈ Finset.range n,
          iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ)) =
        ∑ k ∈ Finset.range (n + 1),
          (k : ℂ) * iteratedDeriv k (φ : ℝ → ℂ) 0 /
            ((k.factorial : ℂ) * ((n + 1 - k : ℕ) : ℂ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ, Nat.cast_mul]
      have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      field_simp [hj1]
    rw [Finset.sum_range_succ, hshift, add_right_comm, ← Finset.sum_add_distrib, Finset.mul_sum,
      add_comm (iteratedDeriv (n + 1) (φ : ℝ → ℂ) 0 / ((n + 1).factorial : ℂ)),
      add_right_cancel_iff]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n + 1 := Finset.mem_range.mp hk
    have hsub_ne : ((n + 1 - k : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hkn)
    have hsub_cast : ((n + 1 - k : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) - (k : ℂ) := by
      rw [Nat.cast_sub hkn.le]
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hsub_cast] at hsub_ne ⊢
    field_simp [hkf, hsub_ne]
    ring
  -- 4. Put everything together
  have hsign_sq :
      ((-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
          ((-1 : ℂ) ^ (n + 1) * iteratedDeriv (n + 1) (φ : ℝ → ℂ) 0) =
        iteratedDeriv (n + 1) (φ : ℝ → ℂ) 0 / ((n + 1).factorial : ℂ) := by
    have hm1 : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      ((-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
          ((-1 : ℂ) ^ (n + 1) * iteratedDeriv (n + 1) (φ : ℝ → ℂ) 0)
        = (((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1)) *
            iteratedDeriv (n + 1) (φ : ℝ → ℂ) 0) / ((n + 1).factorial : ℂ) := by ring
      _ = iteratedDeriv (n + 1) (φ : ℝ → ℂ) 0 / ((n + 1).factorial : ℂ) := by
            rw [hm1, one_mul]
  have hrem1 :
      taylorRem (n + 1) φ 1 =
        φ 1 - ∑ j ∈ Finset.range (n + 2),
          iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ) := by
    simp [taylorRem]
  have hgoal :
      -(((∫ x in Set.Ioc (0 : ℝ) 1, taylorRem n (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1)) +
          (∫ x in Set.Ioi (1 : ℝ), (∂_{(1 : ℝ)} φ) x / (x : ℂ) ^ (n + 1))) -
        ∑ j ∈ Finset.range n,
          iteratedDeriv (j + 1) (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n - j : ℕ) : ℂ))) =
      iteratedDeriv (n + 1) (φ : ℝ → ℂ) 0 / ((n + 1).factorial : ℂ) -
        ((n + 1 : ℕ) : ℂ) *
          (((∫ x in Set.Ioc (0 : ℝ) 1, taylorRem (n + 1) φ x / (x : ℂ) ^ (n + 2)) +
              (∫ x in Set.Ioi (1 : ℝ), φ x / (x : ℂ) ^ (n + 2))) -
            ∑ j ∈ Finset.range (n + 1),
              iteratedDeriv j (φ : ℝ → ℂ) 0 / ((j.factorial : ℂ) * ((n + 1 - j : ℕ) : ℂ))) := by
    linear_combination -hint_ioc - hint_ioi - hrem1 + hsum_combine
  simp only [taylorRem, hiter_deriv, Nat.add_assoc] at hgoal
  rw [hsign_sq]
  simp only [hiter_deriv, Nat.add_assoc]
  rw [show n + (1 + 1) = n + 2 from rfl]
  exact hgoal

/-- **Lemma 2.1** (`arXiv:2110.00638`, Section 2, lines 144–151):
$$\left(\frac{\Theta}{x}\right)^{(n)} = -\delta^{(n)}(x) \sum_{l=1}^{n} \frac{1}{l} +
  (-1)^n n!\,\frac{\Theta(x)}{x^{n+1}}.$$ -/
theorem iteratedDeriv_heavisideDivXDist (n : ℕ) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[n] heavisideDivXDist =
      -(∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) • diracDeriv n +
        ((-1 : ℂ) ^ n * (n.factorial : ℂ)) • heavisideDivPowDist n := by
  induction n with
  | zero =>
    simp [heavisideDivXDist]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul,
      LineDeriv.lineDerivOp_smul, lineDerivOp_diracDeriv, lineDerivOp_heavisideDivPowDist]
    rw [smul_sub, smul_smul, smul_smul, Finset.sum_range_succ, neg_add, add_smul]
    have hcoeff1 :
        ((-1 : ℂ) ^ n * (n.factorial : ℂ)) *
            ((-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) =
          -(1 / ((n + 1 : ℕ) : ℂ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hm1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        ((-1 : ℂ) ^ n * (n.factorial : ℂ)) *
            ((-1 : ℂ) ^ n * (-1 : ℂ) / (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)))
          = (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (-1 : ℂ) * (n.factorial : ℂ)) /
              (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)) := by ring
        _ = (-1 : ℂ) / ((n + 1 : ℕ) : ℂ) := by
              rw [hm1, one_mul]
              field_simp [hnf, hn1]
        _ = -(1 / ((n + 1 : ℕ) : ℂ)) := by ring
    have hcoeff2 :
        ((-1 : ℂ) ^ n * (n.factorial : ℂ)) * ((n + 1 : ℕ) : ℂ) =
          -((-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    simp only [hcoeff1, hcoeff2, neg_smul, sub_neg_eq_add]
    abel

end Papers.arxiv_2110_00638
