module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvind K. Saibaba,
   "Approximating monomials using Chebyshev polynomials", arXiv:2101.06818 (v1),
   https://arxiv.org/abs/2101.06818. Original paper copyright (c) 2021 Arvind K. Saibaba,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

import PaperLib.Analysis.Fourier.Modulus
import PaperLib.NumericalAnalysis.Approximation.ChebyshevAliasing.FoxParker
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chebyshev Polynomials, Orthogonality, and Lipschitz Series Convergence

This module formalizes the foundational properties of first-kind Chebyshev polynomials and their
uniform series expansions from Section 2 ("Chebyshev polynomials") of Arvind K. Saibaba,
*"Approximating monomials using Chebyshev polynomials"* (`arXiv:2101.06818v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

We establish:
- base evaluations `T_0(x) = 1`, `T_1(x) = x`, the three-term recurrence
  `T_{n + 1}(x) = 2 x T_n(x) - T_{n - 1}(x)` for `1 ≤ n`, and the trigonometric identity
  `T_n(x) = cos (n arccos x)` on `[-1, 1]`;
- orthogonality of distinct Chebyshev polynomials `T_j` and `T_k` (`j ≠ k`) on `[-1, 1]` against
  the Chebyshev weight `√(1 - x ^ 2)⁻¹`, together with the weighted inner product and interval
  integral formulas for `chebyshevCosCoeff f j`;
- Bernstein absolute summability of `chebyshevCosCoeff f` and uniform supremum-norm convergence
  of the Chebyshev series `(1 / 2) c_0 T_0 + ∑_{j ≥ 1} c_j T_j` and its partial sums in
  `C(Set.Icc (-1) 1, ℝ)` for Lipschitz continuous functions on `[-1, 1]`.

## Main declarations

* `Papers.arxiv_2101_06818.eval_T_zero`,
  `Papers.arxiv_2101_06818.eval_T_one`,
  `Papers.arxiv_2101_06818.eval_T_recurrence`,
  `Papers.arxiv_2101_06818.eval_T_eq_cos_mul_arccos`
* `Papers.arxiv_2101_06818.integral_T_mul_T_eq_zero_of_ne`,
  `Papers.arxiv_2101_06818.chebyshevCosCoeff_eq_integral_measureT`,
  `Papers.arxiv_2101_06818.chebyshevCosCoeff_eq_intervalIntegral`
* `Papers.arxiv_2101_06818.summable_abs_chebyshevCosCoeff_of_lipschitzOnWith`,
  `Papers.arxiv_2101_06818.hasSum_chebyshevSeries_of_summable`,
  `Papers.arxiv_2101_06818.hasSum_chebyshevSeries_of_lipschitzOnWith`,
  `Papers.arxiv_2101_06818.tendsto_chebyshevPartialSum_of_lipschitzOnWith`

## Source correspondence

* `sec:cheby` (Section 2, Chebyshev polynomials):
  - Base values, three-term recurrence, and trigonometric representation: `eval_T_zero`,
    `eval_T_one`, `eval_T_recurrence`, `eval_T_eq_cos_mul_arccos`.
  - Orthogonality and weighted inner product formulas: `integral_T_mul_T_eq_zero_of_ne`,
    `chebyshevCosCoeff_eq_integral_measureT`, `chebyshevCosCoeff_eq_intervalIntegral`.
  - Uniformly convergent Chebyshev series for Lipschitz functions on `[-1, 1]`:
    `summable_abs_chebyshevCosCoeff_of_lipschitzOnWith`, `hasSum_chebyshevSeries_of_summable`,
    `hasSum_chebyshevSeries_of_lipschitzOnWith`, `tendsto_chebyshevPartialSum_of_lipschitzOnWith`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06818

open AddCircle Filter MeasureTheory Polynomial Polynomial.Chebyshev Set Topology
open scoped Polynomial Real NNReal

/-! ### Trigonometric representation, recurrence, and weighted orthogonality -/

/-- The `0`-th Chebyshev polynomial of the first kind satisfies `T_0(x) = 1`. -/
theorem eval_T_zero (x : ℝ) : (T ℝ 0).eval x = 1 := by
  rw [T_zero, Polynomial.eval_one]

/-- The `1`-st Chebyshev polynomial of the first kind satisfies `T_1(x) = x`. -/
theorem eval_T_one (x : ℝ) : (T ℝ 1).eval x = x := by
  rw [T_one, Polynomial.eval_X]

/-- Three-term recurrence for first-kind Chebyshev polynomials:
`T_{n + 1}(x) = 2 x T_n(x) - T_{n - 1}(x)` for `1 ≤ n`. -/
theorem eval_T_recurrence {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (T ℝ (n + 1)).eval x = 2 * x * (T ℝ n).eval x - (T ℝ (n - 1)).eval x := by
  have hrec := congrArg (Polynomial.eval x) (T_add_two ℝ ((n - 1 : ℕ) : ℤ))
  have h2 : (((n - 1 : ℕ) : ℤ) + 2) = (n : ℤ) + 1 := by omega
  have h1 : (((n - 1 : ℕ) : ℤ) + 1) = (n : ℤ) := by omega
  have h0 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [h2, h1, h0] at hrec
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    using hrec

/-- For `x ∈ [-1, 1]` and `n : ℕ`, the `n`-th Chebyshev polynomial of the first kind satisfies
`T_n(x) = cos (n * arccos x)`. -/
theorem eval_T_eq_cos_mul_arccos {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (n : ℕ) :
    (T ℝ n).eval x = Real.cos ((n : ℝ) * Real.arccos x) := by
  conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
  rw [T_real_cos, Int.cast_natCast]

/-- Orthogonality of distinct Chebyshev polynomials of the first kind on `[-1, 1]` with respect
to the weight `√(1 - x ^ 2)⁻¹`. -/
theorem integral_T_mul_T_eq_zero_of_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ x in (-1 : ℝ)..1, (T ℝ j).eval x * (T ℝ k).eval x * √(1 - x ^ 2)⁻¹ = 0 := by
  rw [← integral_measureT (fun x ↦ (T ℝ j).eval x * (T ℝ k).eval x),
    integral_eval_T_real_mul_eval_T_real_measureT_of_ne hjk]

/-- The `j`-th Chebyshev cosine coefficient `chebyshevCosCoeff f j` equals `(2 / π)` times the
Chebyshev-weighted inner product `∫ x, f x * (T ℝ j).eval x ∂measureT`. -/
theorem chebyshevCosCoeff_eq_integral_measureT (f : ℝ → ℝ) (j : ℕ) :
    chebyshevCosCoeff f j = (2 / Real.pi) * ∫ x, f x * (T ℝ j).eval x ∂measureT := by
  rw [chebyshevCosCoeff_def, integral_measureT_eq_integral_cos]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [T_real_cos, Int.cast_natCast]

/-- Explicit interval-integral form of `chebyshevCosCoeff f j` against `√(1 - x ^ 2)⁻¹` on
`[-1, 1]`. -/
theorem chebyshevCosCoeff_eq_intervalIntegral (f : ℝ → ℝ) (j : ℕ) :
    chebyshevCosCoeff f j =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x * (T ℝ j).eval x * √(1 - x ^ 2)⁻¹ := by
  rw [chebyshevCosCoeff_eq_integral_measureT, integral_measureT]

/-! ### Absolute summability and uniform convergence for Lipschitz functions -/

private noncomputable def cosPeriodicLift (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  let hper : Function.Periodic (fun θ ↦ (f (Real.cos θ) : ℂ)) (2 * Real.pi) :=
    fun θ ↦ by simp [Real.cos_periodic θ]
  ⟨hper.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp
    (hf.comp_continuous Real.continuous_cos
      fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩))⟩

private lemma cosPeriodicLift_coe {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) (θ : ℝ) :
    cosPeriodicLift f hf (θ : AddCircle (2 * Real.pi)) = (f (Real.cos θ) : ℂ) :=
  Function.Periodic.lift_coe
    (f := fun θ ↦ (f (Real.cos θ) : ℂ)) (c := 2 * Real.pi)
    (fun θ ↦ by simp [Real.cos_periodic θ]) θ

private lemma fourierCoeff_cosPeriodicLift (hT : Fact (0 < 2 * Real.pi)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) (m : ℤ) :
    fourierCoeff (⇑(cosPeriodicLift f hf)) m = ((chebyshevCosCoeff f m.natAbs / 2 : ℝ) : ℂ) := by
  let G : ℝ → ℂ := fun θ ↦ (f (Real.cos θ) : ℂ)
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (hf.comp_continuous Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  rw [fourierCoeff_eq_intervalIntegral (⇑(cosPeriodicLift f hf)) m (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let h_int : ℝ → ℂ := fun x ↦ fourier (-m) (x : AddCircle (2 * Real.pi)) • G x
  have hint_cont : Continuous h_int :=
    ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).smul hG_cont
  have hg_int : (∫ x in (-Real.pi)..Real.pi,
      fourier (-m) (x : AddCircle (2 * Real.pi)) •
        cosPeriodicLift f hf (x : AddCircle (2 * Real.pi))) =
      ∫ x in (-Real.pi)..Real.pi, h_int x :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [cosPeriodicLift_coe]
  have hsplit_int : ∫ x in (-Real.pi)..Real.pi, h_int x =
      ∫ θ in (0 : ℝ)..Real.pi, (h_int (-θ) + h_int θ) := by
    have hneg_int : ∫ x in (-Real.pi)..(0 : ℝ), h_int x =
        ∫ θ in (0 : ℝ)..Real.pi, h_int (-θ) := by
      have hc := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) h_int
      simp only [neg_zero] at hc; exact hc.symm
    have hfun_neg : Continuous (fun θ : ℝ ↦ h_int (-θ)) := hint_cont.comp continuous_neg
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_cont.intervalIntegrable (-Real.pi) 0) (hint_cont.intervalIntegrable 0 Real.pi),
      hneg_int, ← intervalIntegral.integral_add (hfun_neg.intervalIntegrable 0 Real.pi)
        (hint_cont.intervalIntegrable 0 Real.pi)]
  rw [hg_int, hsplit_int]
  have hpair : ∀ θ : ℝ, h_int (-θ) + h_int θ =
      ((2 * (f (Real.cos θ) * Real.cos ((m.natAbs : ℝ) * θ)) : ℝ) : ℂ) := fun θ ↦ by
    simp only [h_int, G, Real.cos_neg, smul_eq_mul, ← add_mul, fourier_coe_apply]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    let ψ : ℂ := (((m : ℝ) * θ : ℝ) : ℂ)
    have he1 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑(-θ) / ↑(2 * Real.pi) = ψ * Complex.I := by
      dsimp only [ψ]; push_cast; field_simp [hpi]
    have he2 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑θ / ↑(2 * Real.pi) = -ψ * Complex.I := by
      dsimp only [ψ]; push_cast; field_simp [hpi]
    have hcos_abs : Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := by
      rcases le_or_gt 0 m with hm0 | hm0
      · rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) from (Int.cast_natCast _).symm,
          Int.natAbs_of_nonneg hm0]
      · rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) from (Int.cast_natCast _).symm,
          Int.ofNat_natAbs_of_nonpos hm0.le, Int.cast_neg, neg_mul, Real.cos_neg]
    rw [he1, he2, show Complex.exp (ψ * Complex.I) + Complex.exp (-ψ * Complex.I) =
      2 * Complex.cos ψ by rw [Complex.cos]; ring,
      show ψ = (((m : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos, hcos_abs]
    push_cast; ring
  simp_rw [hpair, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    chebyshevCosCoeff_def, Complex.real_smul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- **Bernstein summability for Chebyshev expansions**: if `f : ℝ → ℝ` is `K`-Lipschitz on
`[-1, 1]`, then its Chebyshev cosine coefficients `chebyshevCosCoeff f` are absolutely summable. -/
theorem summable_abs_chebyshevCosCoeff_of_lipschitzOnWith {K : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (-1) 1)) :
    Summable (fun j : ℕ ↦ |chebyshevCosCoeff f j|) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hf_cont : ContinuousOn f (Set.Icc (-1) 1) := hf.continuousOn
  set g := cosPeriodicLift f hf_cont
  have hG_lip : ∀ θ₁ θ₂ : ℝ,
      ‖(f (Real.cos θ₁) : ℂ) - (f (Real.cos θ₂) : ℂ)‖ ≤ (K : ℝ) * |θ₁ - θ₂| := fun θ₁ θ₂ ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
    have hd := hf.dist_le_mul (Real.cos θ₁) ⟨Real.neg_one_le_cos θ₁, Real.cos_le_one θ₁⟩
      (Real.cos θ₂) ⟨Real.neg_one_le_cos θ₂, Real.cos_le_one θ₂⟩
    rw [Real.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ₁ θ₂) K.coe_nonneg)
  have hdyadic : ∀ r : ℕ,
      ∑ m ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), |chebyshevCosCoeff f m| ≤
        (K : ℝ) * Real.pi * (3 / 4 : ℝ) ^ r := by
    intro r
    let h : ℝ := Real.pi / (2 ^ (r + 1) : ℝ)
    have hh_pos : 0 < h := by positivity
    let y : AddCircle (2 * Real.pi) := (h : AddCircle (2 * Real.pi))
    let φ : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨fun u ↦ g (u + y) - g u,
        (g.continuous.comp (continuous_id.add continuous_const)).sub g.continuous⟩
    have hφ_norm : ∀ u : AddCircle (2 * Real.pi), ‖φ u‖ ^ 2 ≤ ((K : ℝ) * h) ^ 2 := fun u ↦ by
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective u
      have hval : φ (θ : AddCircle (2 * Real.pi)) =
          (f (Real.cos (θ + h)) : ℂ) - (f (Real.cos θ) : ℂ) := by
        change g ((θ : AddCircle (2 * Real.pi)) + (h : AddCircle (2 * Real.pi))) -
          g (θ : AddCircle (2 * Real.pi)) = _
        rw [← QuotientAddGroup.mk_add, cosPeriodicLift_coe, cosPeriodicLift_coe]
      have hle : ‖φ (θ : AddCircle (2 * Real.pi))‖ ≤ (K : ℝ) * h := by
        rw [hval]
        exact (hG_lip (θ + h) θ).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hh_pos])
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hφ_fc : ∀ m : ℕ, fourierCoeff (⇑φ) (m : ℤ) =
        (fourier (T := 2 * Real.pi) (m : ℤ) y - 1) * fourierCoeff (⇑g) (m : ℤ) := fun m ↦ by
      have hg_int : Integrable (⇑g) haarAddCircle :=
        g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have htr_int : Integrable (fun u ↦ g (u + y)) haarAddCircle :=
        (g.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hsub : (⇑φ : AddCircle (2 * Real.pi) → ℂ) =
          (fun u ↦ g (u + y)) + ((-1 : ℂ) • ⇑g) := by ext u; simp [φ, sub_eq_add_neg]
      rw [hsub, congrFun (fourierCoeff.add htr_int (hg_int.smul (-1 : ℂ))) (m : ℤ),
        Pi.add_apply, AddCircle.fourierCoeff_comp_add_right, fourierCoeff.const_smul]
      simp only [smul_eq_mul]; ring
    have hmult_ge : ∀ m : ℕ, m ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)) →
        1 ≤ ‖fourier (T := 2 * Real.pi) (m : ℤ) y - 1‖ := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      let ψ : ℝ := (m : ℝ) * h
      have hψ_ge : Real.pi / 2 ≤ ψ := by
        dsimp only [ψ, h]
        rw [← mul_div_assoc, show (2 ^ (r + 1) : ℝ) = 2 * (2 ^ r : ℝ) by ring]
        have hm_ge : (2 ^ r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        have hp2 : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
        calc Real.pi / 2 = (2 ^ r : ℝ) * Real.pi / (2 * (2 ^ r : ℝ)) := by field_simp [hp2.ne']
          _ ≤ (m : ℝ) * Real.pi / (2 * (2 ^ r : ℝ)) := by gcongr
      have hψ_le : ψ ≤ Real.pi := by
        dsimp only [ψ, h]; rw [← mul_div_assoc]
        have hm_le : (m : ℝ) ≤ (2 ^ (r + 1) : ℝ) := by exact_mod_cast hm.2.le
        have hp : (0 : ℝ) < (2 ^ (r + 1) : ℝ) := by positivity
        rw [div_le_iff₀ hp, mul_comm Real.pi]
        exact mul_le_mul_of_nonneg_right hm_le Real.pi_pos.le
      have hcos_nonpos : Real.cos ψ ≤ 0 := by
        have hanti := Real.strictAntiOn_cos.antitoneOn
          (⟨by positivity, by linarith⟩ : Real.pi / 2 ∈ Set.Icc 0 Real.pi)
          ⟨by linarith, hψ_le⟩ hψ_ge
        rwa [Real.cos_pi_div_two] at hanti
      have hfour_eq : fourier (T := 2 * Real.pi) (m : ℤ) y = Complex.exp ((ψ : ℂ) * Complex.I) := by
        dsimp only [y, ψ]; rw [fourier_coe_apply]
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
        congr 1; push_cast; field_simp [hpi]
      rw [hfour_eq]
      have hre : (Complex.exp ((ψ : ℂ) * Complex.I) - 1).re = Real.cos ψ - 1 := by
        rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
      calc (1 : ℝ) ≤ 1 - Real.cos ψ := by linarith
        _ = |Real.cos ψ - 1| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        _ = |(Complex.exp ((ψ : ℂ) * Complex.I) - 1).re| := by rw [hre]
        _ ≤ ‖Complex.exp ((ψ : ℂ) * Complex.I) - 1‖ := Complex.abs_re_le_norm _
    have hφ_memLp : MemLp (⇑φ) 2 haarAddCircle :=
      MemLp.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
        (Eventually.of_forall fun u ↦ ContinuousMap.norm_coe_le_norm φ u)
    let φ_L2 := hφ_memLp.toLp (⇑φ)
    have hparseval := hasSum_sq_fourierCoeff φ_L2
    have hint_eq : ∫ u : AddCircle (2 * Real.pi), ‖φ_L2 u‖ ^ 2 ∂haarAddCircle =
        ∫ u : AddCircle (2 * Real.pi), ‖φ u‖ ^ 2 ∂haarAddCircle :=
      integral_congr_ae (hφ_memLp.coeFn_toLp.mono fun u hu ↦ by dsimp only [φ_L2]; rw [hu])
    have hint_le : ∫ u : AddCircle (2 * Real.pi), ‖φ u‖ ^ 2 ∂haarAddCircle ≤
        ((K : ℝ) * h) ^ 2 := by
      calc ∫ u : AddCircle (2 * Real.pi), ‖φ u‖ ^ 2 ∂haarAddCircle
          ≤ ∫ _u : AddCircle (2 * Real.pi), ((K : ℝ) * h) ^ 2 ∂haarAddCircle :=
            integral_mono
              (((continuous_norm.comp φ.continuous).pow 2).integrable_of_hasCompactSupport
                (.of_compactSpace _))
              (integrable_const _) hφ_norm
        _ = ((K : ℝ) * h) ^ 2 := by simp
    let S_nat : Finset ℕ := Finset.Ico (2 ^ r) (2 ^ (r + 1))
    let emb : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
    have hsum_sq_fc : ∑ m ∈ S_nat, ‖fourierCoeff (⇑g) (m : ℤ)‖ ^ 2 ≤ ((K : ℝ) * h) ^ 2 := by
      calc ∑ m ∈ S_nat, ‖fourierCoeff (⇑g) (m : ℤ)‖ ^ 2
          ≤ ∑ m ∈ S_nat, ‖fourierCoeff (⇑φ) (m : ℤ)‖ ^ 2 := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [hφ_fc m, norm_mul, mul_pow]
            exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hmult_ge m hm))
        _ = ∑ z ∈ S_nat.map emb, ‖fourierCoeff φ_L2 z‖ ^ 2 := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [fourierCoeff_congr_ae hφ_memLp.coeFn_toLp]; rfl
        _ ≤ ∫ u : AddCircle (2 * Real.pi), ‖φ_L2 u‖ ^ 2 ∂haarAddCircle :=
            sum_le_hasSum (S_nat.map emb) (fun _ _ ↦ sq_nonneg _) hparseval
        _ ≤ ((K : ℝ) * h) ^ 2 := hint_eq.le.trans hint_le
    have hsum_sq_c : ∑ m ∈ S_nat, |chebyshevCosCoeff f m| ^ 2 ≤ 4 * ((K : ℝ) * h) ^ 2 := by
      have hterm : ∀ m : ℕ, |chebyshevCosCoeff f m| ^ 2 =
          4 * ‖fourierCoeff (⇑g) (m : ℤ)‖ ^ 2 := fun m ↦ by
        have hnorm : ‖fourierCoeff (⇑g) (m : ℤ)‖ = |chebyshevCosCoeff f m| / 2 := by
          rw [fourierCoeff_cosPeriodicLift ‹_› hf_cont (m : ℤ), Int.natAbs_natCast,
            Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
        rw [hnorm]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_sq_fc (by norm_num)
    have hcard : (S_nat.card : ℝ) = (2 ^ r : ℝ) := by
      dsimp only [S_nat]
      rw [Nat.card_Ico, show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ]; omega,
        Nat.cast_pow, Nat.cast_ofNat]
    have hcs : (∑ m ∈ S_nat, |chebyshevCosCoeff f m|) ^ 2 ≤
        ((K : ℝ) * Real.pi * (3 / 4 : ℝ) ^ r) ^ 2 := by
      calc (∑ m ∈ S_nat, |chebyshevCosCoeff f m|) ^ 2
          ≤ (S_nat.card : ℝ) * ∑ m ∈ S_nat, |chebyshevCosCoeff f m| ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ (2 ^ r : ℝ) * (4 * ((K : ℝ) * h) ^ 2) := by
            rw [hcard]; exact mul_le_mul_of_nonneg_left hsum_sq_c (by positivity)
        _ = ((K : ℝ) * Real.pi) ^ 2 * (1 / 2 : ℝ) ^ r := by
            dsimp only [h]
            rw [pow_succ, one_div, inv_pow]
            have hp2 : (2 : ℝ) ^ r ≠ 0 := by positivity
            field_simp [hp2]; ring
        _ ≤ ((K : ℝ) * Real.pi) ^ 2 * (((3 / 4 : ℝ) ^ 2) ^ r) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (sq_nonneg _)
        _ = ((K : ℝ) * Real.pi * (3 / 4 : ℝ) ^ r) ^ 2 := by
            rw [← pow_mul, mul_comm 2 r, pow_mul]; ring
    have hrhs_nn : 0 ≤ (K : ℝ) * Real.pi * (3 / 4 : ℝ) ^ r := by positivity
    nlinarith [sq_nonneg (∑ m ∈ S_nat, |chebyshevCosCoeff f m| -
      (K : ℝ) * Real.pi * (3 / 4 : ℝ) ^ r)]
  have hpow_sum : ∀ N : ℕ, ∑ j ∈ Finset.range (2 ^ N), |chebyshevCosCoeff f j| ≤
      |chebyshevCosCoeff f 0| +
        ∑ r ∈ Finset.range N, (K : ℝ) * Real.pi * (3 / 4 : ℝ) ^ r := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hle : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
      rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_range_succ, ← add_assoc]
      exact add_le_add ih (hdyadic N)
  have hgeom : ∀ N : ℕ, ∑ r ∈ Finset.range N, (3 / 4 : ℝ) ^ r ≤ 4 := fun N ↦ by
    rw [geom_sum_eq (x := (3 / 4 : ℝ)) (by norm_num) N]
    have hnonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N := by positivity
    have heq : ((3 / 4 : ℝ) ^ N - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ N) := by ring
    linarith
  refine summable_of_sum_range_le (fun j ↦ abs_nonneg _)
    (c := |chebyshevCosCoeff f 0| + 4 * ((K : ℝ) * Real.pi)) fun M ↦ ?_
  calc ∑ j ∈ Finset.range M, |chebyshevCosCoeff f j|
      ≤ ∑ j ∈ Finset.range (2 ^ M), |chebyshevCosCoeff f j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_two_pow_self.le)
          fun _ _ _ ↦ abs_nonneg _
    _ ≤ |chebyshevCosCoeff f 0| +
          ((K : ℝ) * Real.pi) * ∑ r ∈ Finset.range M, (3 / 4 : ℝ) ^ r := by
        simpa only [Finset.mul_sum] using hpow_sum M
    _ ≤ |chebyshevCosCoeff f 0| + ((K : ℝ) * Real.pi) * 4 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgeom M) (by positivity))
    _ = |chebyshevCosCoeff f 0| + 4 * ((K : ℝ) * Real.pi) := by ring

/-- If `f` is continuous on `[-1, 1]` and its Chebyshev cosine coefficients are absolutely summable,
its Chebyshev series converges uniformly in `C(Set.Icc (-1) 1, ℝ)` to `f`. -/
theorem hasSum_chebyshevSeries_of_summable {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun j : ℕ ↦ |chebyshevCosCoeff f j|)) :
    HasSum
      (fun j : ℕ ↦
        (if j = 0 then (1 / 2 : ℝ) * chebyshevCosCoeff f 0 else chebyshevCosCoeff f j) •
          (T ℝ j).toContinuousMapOn (Set.Icc (-1) 1))
      ⟨fun x ↦ f x.1, hf.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ := by
  refine (Polynomial.Chebyshev.hasSum_chebyshevCosCoeff hf hsum).congr_fun fun j ↦ ?_
  congr 1
  split_ifs <;> ring

/-- **Uniform Chebyshev series expansion for Lipschitz functions**: for any `f : ℝ → ℝ` that is
`K`-Lipschitz on `[-1, 1]`, the series `(1 / 2) c_0 T_0 + ∑_{j ≥ 1} c_j T_j` converges uniformly
in `C(Set.Icc (-1) 1, ℝ)` to `f`. -/
theorem hasSum_chebyshevSeries_of_lipschitzOnWith {K : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (-1) 1)) :
    HasSum
      (fun j : ℕ ↦
        (if j = 0 then (1 / 2 : ℝ) * chebyshevCosCoeff f 0 else chebyshevCosCoeff f j) •
          (T ℝ j).toContinuousMapOn (Set.Icc (-1) 1))
      ⟨fun x ↦ f x.1, hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ :=
  hasSum_chebyshevSeries_of_summable hf.continuousOn
    (summable_abs_chebyshevCosCoeff_of_lipschitzOnWith hf)

/-- **Uniform partial-sum convergence of Chebyshev expansions for Lipschitz functions**: for any
`f : ℝ → ℝ` that is `K`-Lipschitz on `[-1, 1]`, the partial sums
`(1 / 2) c_0 T_0 + ∑_{j = 1}^N c_j T_j` converge in the supremum norm on `C(Set.Icc (-1) 1, ℝ)`
to `f` as `N → ∞`. -/
theorem tendsto_chebyshevPartialSum_of_lipschitzOnWith {K : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (-1) 1)) :
    Tendsto
      (fun N : ℕ ↦
        (1 / 2 : ℝ) • chebyshevCosCoeff f 0 • (T ℝ 0).toContinuousMapOn (Set.Icc (-1) 1) +
          ∑ j ∈ Finset.Icc 1 N,
            chebyshevCosCoeff f j • (T ℝ j).toContinuousMapOn (Set.Icc (-1) 1))
      atTop
      (𝓝 ⟨fun x ↦ f x.1,
        hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩) := by
  have hsum := (hasSum_chebyshevSeries_of_lipschitzOnWith hf).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  refine hsum.congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [↓reduceIte, mul_smul, Nat.cast_zero]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
  simp [hj0]

end Papers.arxiv_2101_06818

end
