module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Davis, "Benchmarks for quantum
   computers from Shor's algorithm", arXiv:2111.13856, https://arxiv.org/abs/2111.13856.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13856.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2111_13856.LargeRExpansion
import Papers.arxiv_2111_13856.LimitProbability
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euler–Maclaurin Asymptotic Analysis of `P^(𝔮)(r_o)`

This file formalizes Section 3 and Appendix C of E. D. Davis,
*Benchmarks for quantum computers from Shor's algorithm* (`arXiv:2111.13856`), proving the
Euler–Maclaurin expansions of `P^(𝔮)(r_o)` for `𝔮 ≥ 1`, `𝔮 = 0`, and `𝔮 < 0`.

## Main definitions

* `Papers.arxiv_2111_13856.scaledDeviation`: the scaled deviation
  `D^(𝔮)(r_o) = r_o (P^(𝔮)(r_o) - P_∞^(𝔮))` from Table 3 (`tb:qc3`).

## Main results

* `sincSqSum_eulerMaclaurin`: exact Euler–Maclaurin representation (`eq:EMexp`, `main.tex:921-928`).
* `exists_asymp_sincSqSum_of_pos`: `O(r_o⁻⁶)` asymptotic expansion for `𝔮 ≥ 1` (`eq:asympq`).
* `endpointZero_eq`, `integral_zero_endpointZero_eq`, `normSinc_sq_endpointZero_eq`,
  `deriv_normSinc_sq_endpointZero_eq`, `exists_asymp_sincSqSum_zero`:
  Appendix C identities (`eq:a0i1`, `eq:fexp`) and `O(r_o⁻³)` expansion for `𝔮 = 0` (`eq:asymp0`).
* `exists_asymp_sincSqSum_of_neg`, `tendsto_scaledDeviation_of_neg`: `O(r_o⁻²)` expansion and
  residue-class limit for `𝔮 < 0` (`eq:asympn`, Table 3 `tb:qc3`).
* `eventually_limitSuccessProb_lt_sincSqSum`: `P_∞^(𝔮) < P^(𝔮)(r_o)` for `𝔮 ≥ 0` and large odd
  `r_o` (`main.tex:780-781`).
-/

public section

namespace Papers.arxiv_2111_13856

open MeasureTheory Filter Topology

/-! ### 3. Bernoulli constants and Euler–Maclaurin master formula (`eq:EMexp`) -/

private theorem bernoulli_two_eq : bernoulli 2 = 1 / 6 := by
  rw [bernoulli_two]
  norm_num

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    bernoulli_zero, bernoulli_one, bernoulli_two_eq, h3] at h
  norm_num at h
  linarith

/-- Odd derivatives of the even function `x ↦ normSinc x ^ 2` vanish at `0` (`main.tex:928`). -/
private theorem iteratedDeriv_normSinc_sq_odd_zero (k : ℕ) (hk : Odd k) :
    iteratedDeriv k (fun x : ℝ ↦ normSinc x ^ 2) 0 = 0 := by
  have heven : (fun x : ℝ ↦ normSinc (-x) ^ 2) = fun x : ℝ ↦ normSinc x ^ 2 := by
    ext x; simp [normSinc_neg]
  have h := iteratedDeriv_comp_neg k (fun x : ℝ ↦ normSinc x ^ 2) (0 : ℝ)
  rw [heven, neg_zero, smul_eq_mul, hk.neg_one_pow] at h
  linarith

/-- Master Euler–Maclaurin representation of `P^(𝔮)(r_o)` (`eq:EMexp`, `main.tex:921-928`).
For any `rOdd ≥ 1`, `q : ℤ`, and order `m ≥ 1`, letting `N = ⌊2^q * rOdd / 2⌋₊` and
`a = N / rOdd`, `sincSqSum rOdd q` equals the integral term, boundary term, odd-derivative terms
up to order `2m - 3`, and the periodic Bernoulli remainder of order `2m`. -/
theorem sincSqSum_eulerMaclaurin {rOdd : ℕ} (hr : 1 ≤ rOdd) (q : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    let N : ℕ := ⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊
    let a : ℝ := (N : ℝ) / (rOdd : ℝ)
    let f : ℝ → ℝ := fun x ↦ normSinc x ^ 2
    sincSqSum rOdd q =
      (2 * ∫ x in (0 : ℝ)..a, f x) +
      f a / (rOdd : ℝ) +
      2 * ∑ s ∈ Finset.Ico 1 m,
        ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
          iteratedDeriv (2 * s - 1) f a / (rOdd : ℝ) ^ (2 * s) +
      (2 / (rOdd : ℝ) ^ (2 * m + 1)) *
        ∫ t in (0 : ℝ)..(N : ℝ),
          (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
            ((2 * m).factorial : ℝ)) *
          iteratedDeriv (2 * m) f (t / (rOdd : ℝ)) := by
  intro N a f
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  have hsym : ∑ j ∈ absLeastResidues ((2 : ℝ) ^ q * (rOdd : ℝ)), f ((j : ℝ) / (rOdd : ℝ)) =
      2 * (∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), f ((j : ℝ) / (rOdd : ℝ))) - f 0 := by
    have hIcc : absLeastResidues ((2 : ℝ) ^ q * (rOdd : ℝ)) = Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      ext j; simp [mem_absLeastResidues, N]
    rw [hIcc]
    have hsplit : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f ((j : ℝ) / (rOdd : ℝ)) =
        (∑ j ∈ Finset.Ico (-(N : ℤ)) 0, f ((j : ℝ) / (rOdd : ℝ))) +
        ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), f ((j : ℝ) / (rOdd : ℝ)) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2; omega)]
      congr 1; ext j
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      omega
    have hneg_sum : ∑ j ∈ Finset.Ico (-(N : ℤ)) 0, f ((j : ℝ) / (rOdd : ℝ)) =
        ∑ j ∈ Finset.Ioc (0 : ℤ) (N : ℤ), f ((j : ℝ) / (rOdd : ℝ)) := by
      refine Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨-j, ?_, by omega⟩) (fun j _ ↦ ?_)
      · simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
      · simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
      · simp only [f, Int.cast_neg, neg_div, normSinc_neg]
    have hzero_split : ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), f ((j : ℝ) / (rOdd : ℝ)) =
        f 0 + ∑ j ∈ Finset.Ioc (0 : ℤ) (N : ℤ), f ((j : ℝ) / (rOdd : ℝ)) := by
      have h0mem : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (N : ℤ) := by simp
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      · simp
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioc]; omega
    linarith
  rw [sincSqSum_eq, hsym]
  -- Split `N = 0` vs `N ≥ 1`.
  rcases eq_or_ne N 0 with hN0 | hN0
  · have ha0 : a = 0 := by simp [a, hN0]
    have hsum0 : ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), f ((j : ℝ) / (rOdd : ℝ)) = f 0 := by
      simp [hN0]
    have hodd0 : ∀ s ∈ Finset.Ico 1 m, iteratedDeriv (2 * s - 1) f 0 = 0 := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      exact iteratedDeriv_normSinc_sq_odd_zero (2 * s - 1) ⟨s - 1, by omega⟩
    rw [hsum0, ha0, hN0]
    simp only [Nat.cast_zero, intervalIntegral.integral_same, mul_zero]
    have hsum_zero : ∑ s ∈ Finset.Ico 1 m,
        ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
          iteratedDeriv (2 * s - 1) f 0 / (rOdd : ℝ) ^ (2 * s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by rw [hodd0 s hs]; ring
    rw [hsum_zero]
    ring
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    let g : ℝ → ℝ := fun t ↦ f (t / (rOdd : ℝ))
    have hg_smooth : ContDiff ℝ ⊤ g :=
      contDiff_normSinc_sq.comp (contDiff_id.div_const (rOdd : ℝ))
    have hEM := TauCeti.sum_Icc_eq_eulerMaclaurin (f := g) (a := (0 : ℤ)) (n := (N : ℤ))
      (Int.natCast_nonneg N) hm (hg_smooth.of_le le_top).contDiffOn
    have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (N : ℝ)) := uniqueDiffOn_Icc hN_pos
    have hderiv_g : ∀ k : ℕ, ∀ t : ℝ,
        iteratedDeriv k g t = (rOdd : ℝ)⁻¹ ^ k * iteratedDeriv k f (t / (rOdd : ℝ)) := by
      intro k t
      have hmul_eq : g = fun x : ℝ ↦ f ((rOdd : ℝ)⁻¹ * x) := by
        ext x; simp [g, div_eq_inv_mul]
      rw [hmul_eq, congrFun (TauCeti.iteratedDeriv_comp_mul_left k (rOdd : ℝ)⁻¹ f) t,
        smul_eq_mul, inv_mul_eq_div]
    have hwithin : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (N : ℝ),
        iteratedDerivWithin k g (Set.Icc (0 : ℝ) (N : ℝ)) t =
          (rOdd : ℝ)⁻¹ ^ k * iteratedDeriv k f (t / (rOdd : ℝ)) := by
      intro k t ht
      rw [iteratedDerivWithin_eq_iteratedDeriv hU ((hg_smooth.of_le le_top).contDiffAt) ht,
        hderiv_g]
    have hint_g : ∫ t in (0 : ℝ)..(N : ℝ), g t = (rOdd : ℝ) * ∫ x in (0 : ℝ)..a, f x := by
      have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := (N : ℝ))
        (f := f) hr_pos.ne'
      simpa [g, a, smul_eq_mul] using h
    have hsum_terms :
        ∑ s ∈ Finset.Ico 1 m, ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) •
          (iteratedDerivWithin (2 * s - 1) g (Set.Icc (0 : ℝ) (N : ℝ)) (N : ℝ) -
            iteratedDerivWithin (2 * s - 1) g (Set.Icc (0 : ℝ) (N : ℝ)) (0 : ℝ)) =
        ∑ s ∈ Finset.Ico 1 m, ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
          ((rOdd : ℝ)⁻¹ ^ (2 * s - 1) * iteratedDeriv (2 * s - 1) f a) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      rw [hwithin (2 * s - 1) (N : ℝ) ⟨hN_pos.le, le_rfl⟩,
        hwithin (2 * s - 1) 0 ⟨le_rfl, hN_pos.le⟩, zero_div,
        iteratedDeriv_normSinc_sq_odd_zero (2 * s - 1) ⟨s - 1, by omega⟩,
        mul_zero, sub_zero, smul_eq_mul]
    have hrem :
        ∫ t in (0 : ℝ)..(N : ℝ),
            (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
              ((2 * m).factorial : ℝ)) •
            iteratedDerivWithin (2 * m) g (Set.Icc (0 : ℝ) (N : ℝ)) t =
        (rOdd : ℝ)⁻¹ ^ (2 * m) *
          ∫ t in (0 : ℝ)..(N : ℝ),
            (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
              ((2 * m).factorial : ℝ)) *
            iteratedDeriv (2 * m) f (t / (rOdd : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) (N : ℝ) := by
        simpa [Set.uIcc_of_le hN_pos.le] using ht
      rw [hwithin (2 * m) t ht', smul_eq_mul]
      ring
    have hEM' : ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), f ((j : ℝ) / (rOdd : ℝ)) =
        (rOdd : ℝ) * (∫ x in (0 : ℝ)..a, f x) + (2 : ℝ)⁻¹ * f 0 + (2 : ℝ)⁻¹ * f a +
        (∑ s ∈ Finset.Ico 1 m, ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
          ((rOdd : ℝ)⁻¹ ^ (2 * s - 1) * iteratedDeriv (2 * s - 1) f a)) +
        (rOdd : ℝ)⁻¹ ^ (2 * m) *
          ∫ t in (0 : ℝ)..(N : ℝ),
            (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
              ((2 * m).factorial : ℝ)) *
            iteratedDeriv (2 * m) f (t / (rOdd : ℝ)) := by
      rw [Int.cast_zero, Int.cast_natCast] at hEM
      rw [hint_g, hsum_terms, hrem] at hEM
      simpa only [g, a, zero_div, smul_eq_mul] using hEM
    rw [hEM']
    have hpow_sum :
        (rOdd : ℝ)⁻¹ * (2 * ∑ s ∈ Finset.Ico 1 m,
          ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
            ((rOdd : ℝ)⁻¹ ^ (2 * s - 1) * iteratedDeriv (2 * s - 1) f a)) =
        2 * ∑ s ∈ Finset.Ico 1 m,
          ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
            iteratedDeriv (2 * s - 1) f a / (rOdd : ℝ) ^ (2 * s) := by
      rw [← mul_assoc, mul_comm (rOdd : ℝ)⁻¹ 2, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hpow : (rOdd : ℝ)⁻¹ * (rOdd : ℝ)⁻¹ ^ (2 * s - 1) = ((rOdd : ℝ) ^ (2 * s))⁻¹ := by
        rw [← pow_succ', show 2 * s - 1 + 1 = 2 * s by omega, inv_pow]
      calc
        (rOdd : ℝ)⁻¹ * (((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
            ((rOdd : ℝ)⁻¹ ^ (2 * s - 1) * iteratedDeriv (2 * s - 1) f a))
          = ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
              iteratedDeriv (2 * s - 1) f a * ((rOdd : ℝ)⁻¹ * (rOdd : ℝ)⁻¹ ^ (2 * s - 1)) := by
            ring
        _ = ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
              iteratedDeriv (2 * s - 1) f a / (rOdd : ℝ) ^ (2 * s) := by
            rw [hpow, ← div_eq_mul_inv]
    have hpow_rem : (rOdd : ℝ)⁻¹ * (2 * (rOdd : ℝ)⁻¹ ^ (2 * m)) =
        2 / (rOdd : ℝ) ^ (2 * m + 1) := by
      rw [div_eq_mul_inv, pow_succ', mul_inv, inv_pow]; ring
    calc
      (rOdd : ℝ)⁻¹ * (2 * ((rOdd : ℝ) * (∫ x in (0 : ℝ)..a, f x) + (2 : ℝ)⁻¹ * f 0 +
          (2 : ℝ)⁻¹ * f a +
          (∑ s ∈ Finset.Ico 1 m, ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
            ((rOdd : ℝ)⁻¹ ^ (2 * s - 1) * iteratedDeriv (2 * s - 1) f a)) +
          (rOdd : ℝ)⁻¹ ^ (2 * m) *
            ∫ t in (0 : ℝ)..(N : ℝ),
              (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
                ((2 * m).factorial : ℝ)) *
              iteratedDeriv (2 * m) f (t / (rOdd : ℝ))) - f 0)
        = 2 * ((rOdd : ℝ)⁻¹ * (rOdd : ℝ)) * (∫ x in (0 : ℝ)..a, f x) + f a * (rOdd : ℝ)⁻¹ +
          (rOdd : ℝ)⁻¹ * (2 * ∑ s ∈ Finset.Ico 1 m,
            ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
              ((rOdd : ℝ)⁻¹ ^ (2 * s - 1) * iteratedDeriv (2 * s - 1) f a)) +
          ((rOdd : ℝ)⁻¹ * (2 * (rOdd : ℝ)⁻¹ ^ (2 * m))) *
            ∫ t in (0 : ℝ)..(N : ℝ),
              (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
                ((2 * m).factorial : ℝ)) *
              iteratedDeriv (2 * m) f (t / (rOdd : ℝ)) := by ring
      _ = _ := by
          rw [inv_mul_cancel₀ hr_pos.ne', mul_one, ← div_eq_mul_inv, hpow_sum, hpow_rem]

/-- Uniform `O(r_o^(-2m))` bound on the Euler–Maclaurin remainder when `0 ≤ a ≤ A`. -/
private theorem abs_eulerMaclaurin_rem_le (m : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {rOdd : ℕ}, 1 ≤ rOdd → ∀ {N : ℕ}, (N : ℝ) / (rOdd : ℝ) ≤ A →
      |(2 / (rOdd : ℝ) ^ (2 * m + 1)) *
        ∫ t in (0 : ℝ)..(N : ℝ),
          (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
            ((2 * m).factorial : ℝ)) *
          iteratedDeriv (2 * m) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ))| ≤
        C / (rOdd : ℝ) ^ (2 * m) := by
  -- Bound `|B_{2m} - B_{2m}(u)| / (2m)!` on compact `[0, 1]`.
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun u : ℝ ↦ ((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) u) /
      ((2 * m).factorial : ℝ))
    (((continuous_const.sub (continuous_bernoulliFun (k := 2 * m))).div_const _).continuousOn)
  -- Bound `|f^(2m)(x)|` on compact `[0, A]`.
  have hf_cont : Continuous (iteratedDeriv (2 * m) (fun x : ℝ ↦ normSinc x ^ 2)) :=
    contDiff_normSinc_sq.continuous_iteratedDeriv (2 * m) (by simp)
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  set M₁' := max M₁ 0
  set M₂' := max M₂ 0
  refine ⟨2 * A * M₁' * M₂', by positivity, ?_⟩
  intro rOdd hr N hNA
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (rOdd : ℝ) ^ (2 * m + 1))]
  have hint_bound : |∫ t in (0 : ℝ)..(N : ℝ),
      (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
        ((2 * m).factorial : ℝ)) *
      iteratedDeriv (2 * m) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ))| ≤
      (M₁' * M₂') * (N : ℝ) := by
    have h : ‖∫ t in (0 : ℝ)..(N : ℝ),
        (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
          ((2 * m).factorial : ℝ)) *
        iteratedDeriv (2 * m) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ))‖ ≤
        (M₁' * M₂') * |(N : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        have ht0 : 0 ≤ t := by
          rw [Set.uIoc_of_le (Nat.cast_nonneg N)] at ht; exact ht.1.le
        have htN : t ≤ (N : ℝ) := by
          rw [Set.uIoc_of_le (Nat.cast_nonneg N)] at ht; exact ht.2
        have hfr : Int.fract t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
        have htr : t / (rOdd : ℝ) ∈ Set.Icc (0 : ℝ) A :=
          ⟨by positivity, (div_le_div_of_nonneg_right htN hr_pos.le).trans hNA⟩
        rw [Real.norm_eq_abs, abs_mul]
        have hb1 : |((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
            ((2 * m).factorial : ℝ)| ≤ M₁' := by
          have h1 := hM₁ (Int.fract t) hfr
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (le_max_left _ _)
        have hb2 : |iteratedDeriv (2 * m) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ))| ≤ M₂' := by
          have h2 := hM₂ (t / (rOdd : ℝ)) htr
          rw [Real.norm_eq_abs] at h2
          exact h2.trans (le_max_left _ _)
        exact mul_le_mul hb1 hb2 (abs_nonneg _) (le_max_right _ _)
    rw [Real.norm_eq_abs] at h
    simpa [sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using h
  calc
    (2 / (rOdd : ℝ) ^ (2 * m + 1)) *
        |∫ t in (0 : ℝ)..(N : ℝ),
          (((bernoulli (2 * m) : ℝ) - bernoulliFun (2 * m) (Int.fract t)) /
            ((2 * m).factorial : ℝ)) *
          iteratedDeriv (2 * m) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ))|
      ≤ (2 / (rOdd : ℝ) ^ (2 * m + 1)) * (M₁' * M₂' * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = (2 * ((N : ℝ) / (rOdd : ℝ)) * M₁' * M₂') / (rOdd : ℝ) ^ (2 * m) := by
        rw [pow_succ]; field_simp [hr_pos.ne']
    _ ≤ (2 * A * M₁' * M₂') / (rOdd : ℝ) ^ (2 * m) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hM : 0 ≤ M₁' * M₂' := by positivity
        nlinarith

/-! ### 4. Asymptotic expansion for `𝔮 ≥ 1` (`eq:asympq`) -/

/-- Exact value, first derivative, and third derivative of `f(x) = normSinc x ^ 2` at any
nonzero integer `a : ℤ`: `f(a) = 0`, `f'(a) = 0`, and `f'''(a) = -12 / a³`. -/
private theorem iteratedDeriv_normSinc_sq_int {a : ℤ} (ha : a ≠ 0) :
    normSinc (a : ℝ) ^ 2 = 0 ∧
    iteratedDeriv 1 (fun x : ℝ ↦ normSinc x ^ 2) (a : ℝ) = 0 ∧
    iteratedDeriv 3 (fun x : ℝ ↦ normSinc x ^ 2) (a : ℝ) = -12 / ((a : ℝ) ^ 3) := by
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hfa : normSinc (a : ℝ) ^ 2 = 0 := by rw [normSinc_int_of_ne_zero ha, zero_pow two_ne_zero]
  refine ⟨hfa, ?_, ?_⟩
  · -- `f(a + h) = h^2 * q(h)` near `0`, where `q(h) = (a + h)^(-2) * f(h)`.
    have hd1 : HasDerivAt (fun x : ℝ ↦ normSinc x ^ 2) 0 (a : ℝ) := by
      have h := hasDerivAt_normSinc_sq (a : ℝ)
      simp only [haR, ↓reduceIte] at h
      have hsin : Real.sinc (2 * Real.pi * (a : ℝ)) = 0 := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) haR)]
        have : 2 * Real.pi * (a : ℝ) = ((2 * a : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [this, Real.sin_int_mul_pi, zero_div]
      simpa [hsin, hfa] using h
    rw [iteratedDeriv_one, hd1.deriv]
  · -- Use the local factorization `f (a + h) = h ^ 2 * ((a + h) ^ (-2) * f h)` for `|h| < |a|`.
    let f : ℝ → ℝ := fun x ↦ normSinc x ^ 2
    let q : ℝ → ℝ := fun h ↦ ((a : ℝ) + h)⁻¹ ^ 2 * f h
    have hfeq : ∀ᶠ h in 𝓝 (0 : ℝ), f (h + (a : ℝ)) = h ^ 2 * q h := by
      have hmem : {h : ℝ | (a : ℝ) + h ≠ 0} ∈ 𝓝 (0 : ℝ) :=
        (continuous_const.add continuous_id).continuousAt.eventually_ne (by simpa using haR)
      filter_upwards [hmem] with h hh
      by_cases hh0 : h = 0
      · subst hh0; simp [f, hfa]
      · simp only [f, q]
        have hh' : h + (a : ℝ) ≠ 0 := by rw [add_comm]; exact hh
        rw [normSinc_of_ne_zero hh', normSinc_of_ne_zero hh0]
        have hsin : Real.sin (Real.pi * (h + (a : ℝ))) ^ 2 = Real.sin (Real.pi * h) ^ 2 := by
          rw [mul_add, Real.sin_add, show Real.pi * (a : ℝ) = (a : ℝ) * Real.pi by ring,
            Real.sin_int_mul_pi, mul_zero, add_zero, mul_pow, Real.cos_int_mul_pi]
          have : ((-1 : ℝ) ^ a) ^ 2 = 1 := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
          rw [this, mul_one]
        rw [div_pow, div_pow, hsin]
        have h1 : h + (a : ℝ) = (a : ℝ) + h := add_comm _ _
        rw [h1]
        field_simp [hh, hh0, Real.pi_ne_zero]
    let U : Set ℝ := Set.Ioo (-|(a : ℝ)|) |(a : ℝ)|
    have hU_open : IsOpen U := isOpen_Ioo
    have h0U : (0 : ℝ) ∈ U := by
      simp only [U, Set.mem_Ioo, Left.neg_neg_iff]
      exact ⟨abs_pos.mpr haR, abs_pos.mpr haR⟩
    have hU_ne : ∀ h ∈ U, (a : ℝ) + h ≠ 0 := by
      intro h hh heq
      have h1 : h = -(a : ℝ) := by linarith
      have habs : |h| < |(a : ℝ)| := abs_lt.mpr hh
      rw [h1, abs_neg] at habs
      exact lt_irrefl _ habs
    have hq_smooth : ContDiffOn ℝ ⊤ q U := by
      have hinv : ContDiffOn ℝ ⊤ (fun h : ℝ ↦ ((a : ℝ) + h)⁻¹) U :=
        (contDiffOn_const.add contDiffOn_id).inv hU_ne
      exact (hinv.pow 2).mul contDiff_normSinc_sq.contDiffOn
    have hq1_smooth : ContDiffOn ℝ ⊤ (deriv q) U :=
      hq_smooth.deriv_of_isOpen hU_open (by simp)
    have hq2_smooth : ContDiffOn ℝ ⊤ (deriv (deriv q)) U :=
      hq1_smooth.deriv_of_isOpen hU_open (by simp)
    have hq_d1 : HasDerivAt q (-2 / ((a : ℝ) ^ 3)) 0 := by
      have hinv : HasDerivAt (fun h : ℝ ↦ ((a : ℝ) + h)⁻¹ ^ 2) (-2 / ((a : ℝ) ^ 3)) 0 := by
        have h1 : HasDerivAt (fun h : ℝ ↦ (a : ℝ) + h) 1 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (a : ℝ)
        have h2 := (h1.inv (by simpa using haR)).pow 2
        convert h2 using 1
        simp only [Pi.inv_apply, add_zero, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
        rw [div_eq_mul_inv, div_eq_mul_inv,
          show (a : ℝ) ^ 3 = (a : ℝ) * (a : ℝ) ^ 2 by ring, mul_inv]
        ring
      have hf0 : HasDerivAt f 0 0 := by
        simpa [f] using hasDerivAt_normSinc_sq 0
      have hmul := hinv.mul hf0
      convert hmul using 1
      simp [f, normSinc_zero]
    -- Compute `iteratedDeriv 3 (h ↦ h ^ 2 * q h) 0 = 6 * deriv q 0`.
    have hprod3 : iteratedDeriv 3 (fun h : ℝ ↦ h ^ 2 * q h) 0 = 6 * deriv q 0 := by
      have hd1_eq : ∀ᶠ h in 𝓝 (0 : ℝ),
          deriv (fun t : ℝ ↦ t ^ 2 * q t) h = 2 * h * q h + h ^ 2 * deriv q h := by
        filter_upwards [hU_open.mem_nhds h0U] with h hh
        have hqdiff : DifferentiableAt ℝ q h :=
          (hq_smooth.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hh)
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * h) h := by
          simpa using hasDerivAt_pow 2 h
        exact (h1.mul hqdiff.hasDerivAt).deriv
      have hd2_eq : ∀ᶠ h in 𝓝 (0 : ℝ),
          deriv (deriv (fun t : ℝ ↦ t ^ 2 * q t)) h =
            2 * q h + 4 * h * deriv q h + h ^ 2 * deriv (deriv q) h := by
        filter_upwards [hd1_eq.eventually_nhds, hU_open.mem_nhds h0U] with h hh1 hh
        rw [Filter.EventuallyEq.deriv_eq hh1]
        have hq_d1 : DifferentiableAt ℝ q h :=
          (hq_smooth.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hh)
        have hq_d2 : DifferentiableAt ℝ (deriv q) h :=
          (hq1_smooth.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hh)
        have ha1 : HasDerivAt (fun t : ℝ ↦ 2 * t * q t) (2 * q h + 2 * h * deriv q h) h := by
          have ht : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 h := by
            simpa using (hasDerivAt_id' h).const_mul 2
          exact ht.mul hq_d1.hasDerivAt
        have ha2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * deriv q t)
            (2 * h * deriv q h + h ^ 2 * deriv (deriv q) h) h := by
          have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * h) h := by
            simpa using hasDerivAt_pow 2 h
          exact ht.mul hq_d2.hasDerivAt
        convert (ha1.add ha2).deriv using 1; ring
      have hd3_eq : deriv (deriv (deriv (fun t : ℝ ↦ t ^ 2 * q t))) 0 = 6 * deriv q 0 := by
        rw [Filter.EventuallyEq.deriv_eq hd2_eq]
        have hq_d1 : DifferentiableAt ℝ q 0 :=
          (hq_smooth.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds h0U)
        have hq_d2 : DifferentiableAt ℝ (deriv q) 0 :=
          (hq1_smooth.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds h0U)
        have hq_d3 : DifferentiableAt ℝ (deriv (deriv q)) 0 :=
          (hq2_smooth.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds h0U)
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * q t) (2 * deriv q 0) 0 :=
          hq_d1.hasDerivAt.const_mul 2
        have h2 : HasDerivAt (fun t : ℝ ↦ 4 * t * deriv q t) (4 * deriv q 0) 0 := by
          have ht : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 4
          convert ht.mul hq_d2.hasDerivAt using 1; ring
        have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * deriv (deriv q) t) 0 0 := by
          have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ)) 0 := by
            simpa using hasDerivAt_pow 2 (0 : ℝ)
          convert ht.mul hq_d3.hasDerivAt using 1; ring
        convert ((h1.add h2).add h3).deriv using 1; ring
      simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hd3_eq
    have hshift : iteratedDeriv 3 f (a : ℝ) = iteratedDeriv 3 (fun h : ℝ ↦ f (h + (a : ℝ))) 0 := by
      have h := congrFun (iteratedDeriv_comp_add_const (n := 3) (f := f) (s := (a : ℝ))) 0
      simpa using h.symm
    rw [hshift, Filter.EventuallyEq.iteratedDeriv_eq 3 hfeq, hprod3, hq_d1.deriv]
    ring

/-- Asymptotic expansion of `P^(𝔮)(r_o)` for `𝔮 ≥ 1` (`eq:asympq`, `main.tex:460-464`):
`P^(𝔮)(r_o) = (2/π) Si(2^𝔮 π) + (4 / (15 * 8^𝔮)) / r_o⁴ + O(1 / r_o⁶)`. -/
theorem exists_asymp_sincSqSum_of_pos {q : ℤ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {rOdd : ℕ}, 1 ≤ rOdd →
      |sincSqSum rOdd q -
          ((2 / Real.pi) * sineIntegral ((2 : ℝ) ^ q * Real.pi) +
            (4 / (15 * (8 : ℝ) ^ q.toNat)) / (rOdd : ℝ) ^ 4)| ≤
        C / (rOdd : ℝ) ^ 6 := by
  have hA_pos : 0 ≤ (2 : ℝ) ^ (q - 1) := by positivity
  obtain ⟨C, hC_nn, hC⟩ := abs_eulerMaclaurin_rem_le 3 ((2 : ℝ) ^ (q - 1)) hA_pos
  refine ⟨C, hC_nn, ?_⟩
  intro rOdd hr
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  have hEM := sincSqSum_eulerMaclaurin hr q (m := 3) (by norm_num)
  dsimp only at hEM
  -- Compute `N = 2^(q-1) * rOdd`, hence `a = 2^(q-1)` is a positive integer!
  set k : ℕ := (q - 1).toNat
  have hk_eq : (k : ℤ) = q - 1 := Int.toNat_of_nonneg (by omega)
  have hq_nat : q.toNat = k + 1 := by omega
  have hN_eq : ⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ = 2 ^ k * rOdd := by
    have hval : (2 : ℝ) ^ q * (rOdd : ℝ) / 2 = ((2 ^ k * rOdd : ℕ) : ℝ) := by
      rw [mul_div_right_comm, div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← hk_eq, zpow_natCast]
      push_cast; rfl
    rw [hval, Nat.floor_natCast]
  have ha_eq : ((⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ : ℕ) : ℝ) / (rOdd : ℝ) = (2 : ℝ) ^ (q - 1) := by
    rw [hN_eq, Nat.cast_mul, mul_div_cancel_right₀ _ hr_pos.ne', ← hk_eq]
    norm_cast
  have ha_int : (2 : ℝ) ^ (q - 1) = (((2 ^ k : ℕ) : ℤ) : ℝ) := by
    rw [← hk_eq]; norm_cast
  have ha_ne : (((2 ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  obtain ⟨hf0, hf1, hf3⟩ := iteratedDeriv_normSinc_sq_int ha_ne
  rw [← ha_int] at hf0 hf1 hf3
  have hint_eq : 2 * ∫ x in (0 : ℝ)..((2 : ℝ) ^ (q - 1)), normSinc x ^ 2 =
      (2 / Real.pi) * sineIntegral ((2 : ℝ) ^ q * Real.pi) := by
    rw [two_mul_integral_zero_normSinc_sq_eq, hf0, mul_zero, sub_zero]
    have hmul : 2 * Real.pi * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q * Real.pi := by
      have : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
        rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
      rw [this]; ring
    rw [hmul]
  have hsum_eq :
      2 * ∑ s ∈ Finset.Ico 1 3,
          ((bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ)) *
            iteratedDeriv (2 * s - 1) (fun x : ℝ ↦ normSinc x ^ 2) ((2 : ℝ) ^ (q - 1)) /
            (rOdd : ℝ) ^ (2 * s) =
        (4 / (15 * (8 : ℝ) ^ q.toNat)) / (rOdd : ℝ) ^ 4 := by
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    simp only [mul_one, show 2 - 1 = 1 by rfl, show 2 * 2 = 4 by rfl, show 4 - 1 = 3 by rfl]
    rw [hf1, hf3, bernoulli_four_eq]
    have h8 : ((2 : ℝ) ^ (q - 1)) ^ 3 = (8 : ℝ) ^ q.toNat / 8 := by
      rw [← hk_eq, zpow_natCast, hq_nat, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num,
        ← pow_mul, ← pow_mul, show k * 3 = 3 * k by ring,
        show 3 * (k + 1) = 3 * k + 3 by ring, pow_add]
      field_simp
    rw [h8]
    simp only [Nat.factorial]
    push_cast
    field_simp [hr_pos.ne']
    ring
  have hdiff : sincSqSum rOdd q -
      ((2 / Real.pi) * sineIntegral ((2 : ℝ) ^ q * Real.pi) +
        (4 / (15 * (8 : ℝ) ^ q.toNat)) / (rOdd : ℝ) ^ 4) =
      (2 / (rOdd : ℝ) ^ (2 * 3 + 1)) *
        ∫ t in (0 : ℝ)..((⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ : ℕ) : ℝ),
          (((bernoulli (2 * 3) : ℝ) - bernoulliFun (2 * 3) (Int.fract t)) /
            ((2 * 3).factorial : ℝ)) *
          iteratedDeriv (2 * 3) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ)) := by
    rw [hEM, ha_eq, hint_eq, hf0, zero_div, add_zero, hsum_eq]
    ring
  rw [hdiff]
  exact hC hr (by rw [ha_eq])

/-! ### 5. Appendix C identities and asymptotic expansion for `𝔮 = 0` (`eq:asymp0`) -/

/-- Endpoint `a₀ = (1 - 1 / r_o) / 2` for odd `r_o` (`main.tex:933`). -/
theorem endpointZero_eq {rOdd : ℕ} (hodd : Odd rOdd) :
    ((⌊(2 : ℝ) ^ (0 : ℤ) * (rOdd : ℝ) / 2⌋₊ : ℕ) : ℝ) / (rOdd : ℝ) =
      (1 - (rOdd : ℝ)⁻¹) / 2 := by
  rcases hodd with ⟨m, rfl⟩
  have hr_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
  have hfl : ⌊(2 : ℝ) ^ (0 : ℤ) * ((2 * m + 1 : ℕ) : ℝ) / 2⌋₊ = m := by
    rw [zpow_zero, one_mul]
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast; constructor <;> linarith
  rw [hfl]
  push_cast
  field_simp [hr_pos.ne']
  ring

/-- Exact integral at `a₀ = (1 - 1 / r_o) / 2` (`eq:a0i1`, `main.tex:937-939`). -/
theorem integral_zero_endpointZero_eq (rOdd : ℕ) :
    let a₀ : ℝ := (1 - (rOdd : ℝ)⁻¹) / 2
    2 * ∫ x in (0 : ℝ)..a₀, normSinc x ^ 2 =
      (2 / Real.pi) * sineIntegral (Real.pi - Real.pi / (rOdd : ℝ)) -
        (1 - (rOdd : ℝ)⁻¹) * normSinc a₀ ^ 2 := by
  intro a₀
  rw [two_mul_integral_zero_normSinc_sq_eq]
  have h1 : 2 * Real.pi * a₀ = Real.pi - Real.pi / (rOdd : ℝ) := by
    simp only [a₀, div_eq_mul_inv]; ring
  have h2 : 2 * a₀ = 1 - (rOdd : ℝ)⁻¹ := by simp only [a₀]; ring
  rw [h1, h2]

/-- Exact value of `f(a₀) = normSinc a₀ ^ 2` (`main.tex:940`). -/
theorem normSinc_sq_endpointZero_eq {rOdd : ℕ} (hr : 3 ≤ rOdd) :
    let a₀ : ℝ := (1 - (rOdd : ℝ)⁻¹) / 2
    normSinc a₀ ^ 2 =
      (2 / Real.pi) ^ 2 *
        (Real.cos (Real.pi / (2 * (rOdd : ℝ))) / (1 - (rOdd : ℝ)⁻¹)) ^ 2 := by
  intro a₀
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  have h1mu : (1 : ℝ) - (rOdd : ℝ)⁻¹ ≠ 0 := by
    have hinv : (rOdd : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div, one_div_le_one_div hr_pos (by norm_num)]
      exact_mod_cast hr
    linarith
  have ha0_ne : a₀ ≠ 0 := by simp only [a₀]; exact div_ne_zero h1mu (by norm_num)
  rw [normSinc_of_ne_zero ha0_ne]
  have harg : Real.pi * a₀ = Real.pi / 2 - Real.pi / (2 * (rOdd : ℝ)) := by
    simp only [a₀, div_eq_mul_inv]; ring
  rw [harg, Real.sin_pi_div_two_sub]
  have hden : Real.pi / 2 - Real.pi / (2 * (rOdd : ℝ)) = Real.pi * (1 - (rOdd : ℝ)⁻¹) / 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [hden]
  field_simp [Real.pi_ne_zero, h1mu]

/-- Exact first derivative `f'(a₀)` (`main.tex:941`). -/
theorem deriv_normSinc_sq_endpointZero_eq {rOdd : ℕ} (hr : 3 ≤ rOdd) :
    let a₀ : ℝ := (1 - (rOdd : ℝ)⁻¹) / 2
    deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ =
      (4 / (1 - (rOdd : ℝ)⁻¹)) *
        (Real.sin (Real.pi / (rOdd : ℝ)) / (Real.pi * (1 - (rOdd : ℝ)⁻¹)) -
          normSinc a₀ ^ 2) := by
  intro a₀
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  have h1mu : (1 : ℝ) - (rOdd : ℝ)⁻¹ ≠ 0 := by
    have hinv : (rOdd : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div, one_div_le_one_div hr_pos (by norm_num)]
      exact_mod_cast hr
    linarith
  have ha0_ne : a₀ ≠ 0 := by simp only [a₀]; exact div_ne_zero h1mu (by norm_num)
  have hd := hasDerivAt_normSinc_sq a₀
  simp only [ha0_ne, ↓reduceIte] at hd
  rw [hd.deriv]
  have h2pia0 : 2 * Real.pi * a₀ = Real.pi - Real.pi / (rOdd : ℝ) := by
    simp only [a₀, div_eq_mul_inv]; ring
  have h2pia0_ne : Real.pi - Real.pi / (rOdd : ℝ) ≠ 0 := by
    have hlt : Real.pi / (rOdd : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hr_pos]
      have : (3 : ℝ) ≤ (rOdd : ℝ) := by exact_mod_cast hr
      nlinarith [Real.pi_pos]
    linarith
  rw [h2pia0, Real.sinc_of_ne_zero h2pia0_ne, Real.sin_pi_sub]
  have hden : Real.pi - Real.pi / (rOdd : ℝ) = Real.pi * (1 - (rOdd : ℝ)⁻¹) := by
    rw [div_eq_mul_inv]; ring
  rw [hden]
  simp only [a₀]
  field_simp [h1mu]
  ring

/-- Fourth-order Taylor upper bound `cos x ≤ 1 - x² / 2 + x⁴ / 24` for `x ≥ 0`. -/
private theorem cos_le_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hsin : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 6 ≤ Real.sin s := by
    intro s hs
    have hint : ∫ t in (0 : ℝ)..s, (1 - t ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..s, Real.cos t :=
      intervalIntegral.integral_mono_on hs
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Real.continuous_cos.intervalIntegrable _ _)
        (fun t _ ↦ Real.one_sub_sq_div_two_le_cos)
    have hL : ∫ t in (0 : ℝ)..s, (1 - t ^ 2 / 2) = s - s ^ 3 / 6 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        intro t _
        have h := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
        convert h using 1; ring
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      simpa using this
    have hR : ∫ t in (0 : ℝ)..s, Real.cos t = Real.sin s := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
        (fun t _ ↦ Real.hasDerivAt_sin t) (Real.continuous_cos.intervalIntegrable _ _)
      simpa using this
    linarith
  have hint : ∫ s in (0 : ℝ)..x, (s - s ^ 3 / 6) ≤ ∫ s in (0 : ℝ)..x, Real.sin s :=
    intervalIntegral.integral_mono_on hx
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Real.continuous_sin.intervalIntegrable _ _)
      (fun s hs ↦ hsin s hs.1)
  have hL : ∫ s in (0 : ℝ)..x, (s - s ^ 3 / 6) = x ^ 2 / 2 - x ^ 4 / 24 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 4 / 24) (t - t ^ 3 / 6) t := by
      intro t _
      have h := ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 24)
      convert h using 1; ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simpa using this
  have hR : ∫ s in (0 : ℝ)..x, Real.sin s = 1 - Real.cos x := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun y : ℝ ↦ -Real.cos y) (Real.sin t) t := by
      intro t _
      simpa [Pi.neg_def] using (Real.hasDerivAt_cos t).neg
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Real.continuous_sin.intervalIntegrable _ _)
    rw [Real.cos_zero] at h
    linarith
  linarith

/-- Expansion of `-(1 - 2u) * f((1-u)/2)` to `O(u³)` (`eq:fexp`, `main.tex:944-948`). -/
private theorem abs_endpointZero_comb_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 3) :
    let a₀ : ℝ := (1 - u) / 2
    |-(1 - 2 * u) * normSinc a₀ ^ 2 -
        (-(2 / Real.pi) ^ 2 + (1 + (2 / Real.pi) ^ 2) * u ^ 2)| ≤ 64 * u ^ 3 := by
  intro a₀
  have h1mu_ge : (2 / 3 : ℝ) ≤ 1 - u := by linarith
  have h1mu_ne : 1 - u ≠ 0 := by linarith
  have ha0_ne : a₀ ≠ 0 := by simp only [a₀]; exact div_ne_zero h1mu_ne (by norm_num)
  have hf_eq : normSinc a₀ ^ 2 =
      (4 / Real.pi ^ 2) * (Real.cos (Real.pi * u / 2) ^ 2 / (1 - u) ^ 2) := by
    rw [normSinc_of_ne_zero ha0_ne]
    have harg : Real.pi * a₀ = Real.pi / 2 - Real.pi * u / 2 := by simp only [a₀]; ring
    rw [harg, Real.sin_pi_div_two_sub]
    have hden : Real.pi / 2 - Real.pi * u / 2 = Real.pi * (1 - u) / 2 := by ring
    rw [hden]
    field_simp [Real.pi_ne_zero, h1mu_ne]
    ring
  have hcos_eq : Real.cos (Real.pi * u / 2) ^ 2 = (1 + Real.cos (Real.pi * u)) / 2 := by
    have h := Real.cos_two_mul (Real.pi * u / 2)
    rw [show 2 * (Real.pi * u / 2) = Real.pi * u by ring] at h
    linarith
  have hcos_approx : |Real.cos (Real.pi * u) - (1 - (Real.pi * u) ^ 2 / 2)| ≤
      (Real.pi * u) ^ 4 / 24 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * u)
    have h2 := cos_le_one_sub_sq_div_two_add_pow_four (by positivity : 0 ≤ Real.pi * u)
    rw [abs_le]
    constructor <;> linarith
  -- Set `c := cos(πu/2)^2 - (1 - π^2 u^2 / 4)`.
  set δc : ℝ := Real.cos (Real.pi * u / 2) ^ 2 - (1 - Real.pi ^ 2 * u ^ 2 / 4)
  have hδc : |δc| ≤ Real.pi ^ 4 * u ^ 4 / 48 := by
    have h : δc = (Real.cos (Real.pi * u) - (1 - (Real.pi * u) ^ 2 / 2)) / 2 := by
      simp only [δc, hcos_eq]; ring
    rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      |Real.cos (Real.pi * u) - (1 - (Real.pi * u) ^ 2 / 2)| / 2
        ≤ ((Real.pi * u) ^ 4 / 24) / 2 := div_le_div_of_nonneg_right hcos_approx (by norm_num)
      _ = Real.pi ^ 4 * u ^ 4 / 48 := by ring
  -- Key algebraic identity: `(1 - 2u) / (1 - u)^2 = 1 - u^2 / (1 - u)^2`.
  have hrat : (1 - 2 * u) / (1 - u) ^ 2 = 1 - u ^ 2 / (1 - u) ^ 2 := by
    field_simp [h1mu_ne]; ring
  have hdecomp :
      -(1 - 2 * u) * normSinc a₀ ^ 2 -
        (-(2 / Real.pi) ^ 2 + (1 + (2 / Real.pi) ^ 2) * u ^ 2) =
      -(4 / Real.pi ^ 2) * ((1 - 2 * u) / (1 - u) ^ 2 * δc) +
      (4 / Real.pi ^ 2) * (u ^ 2 * (1 / (1 - u) ^ 2 - 1)) -
      u ^ 4 / (1 - u) ^ 2 := by
    rw [hf_eq]
    have hcos2 : Real.cos (Real.pi * u / 2) ^ 2 = 1 - Real.pi ^ 2 * u ^ 2 / 4 + δc := by
      simp only [δc]; ring
    rw [hcos2]
    have h1 :
        -(1 - 2 * u) *
          (4 / Real.pi ^ 2 * ((1 - Real.pi ^ 2 * u ^ 2 / 4 + δc) / (1 - u) ^ 2)) =
        -(4 / Real.pi ^ 2) * ((1 - 2 * u) / (1 - u) ^ 2) * (1 - Real.pi ^ 2 * u ^ 2 / 4 + δc) := by
      ring
    rw [h1, hrat]
    field_simp [Real.pi_ne_zero, h1mu_ne]
    ring
  rw [hdecomp]
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have h4pi2 : 4 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h1mu2_ge : (4 / 9 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith
  have h1mu2_inv : 1 / (1 - u) ^ 2 ≤ 9 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hrat_abs : |(1 - 2 * u) / (1 - u) ^ 2| ≤ 3 := by
    rw [abs_of_nonneg (by apply div_nonneg (by linarith) (sq_nonneg _))]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hterm1 : |-(4 / Real.pi ^ 2) * ((1 - 2 * u) / (1 - u) ^ 2 * δc)| ≤ 16 * u ^ 3 := by
    rw [neg_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi ^ 2)]
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith only [hpi_lt4, Real.pi_pos]
    have hpi4 : Real.pi ^ 4 ≤ 256 := by
      have : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
      rw [this]; nlinarith only [hpi2, sq_nonneg Real.pi]
    have hu4 : u ^ 4 ≤ u ^ 3 := by
      have : u ^ 4 = u * u ^ 3 := by ring
      rw [this]; nlinarith only [hu, pow_nonneg hu0 3]
    calc
      4 / Real.pi ^ 2 * (|(1 - 2 * u) / (1 - u) ^ 2| * |δc|)
        ≤ 1 * (3 * (Real.pi ^ 4 * u ^ 4 / 48)) :=
          mul_le_mul h4pi2 (mul_le_mul hrat_abs hδc (abs_nonneg _) (by norm_num))
            (by positivity) (by norm_num)
      _ ≤ 1 * (3 * (256 * u ^ 3 / 48)) := by
          have : Real.pi ^ 4 * u ^ 4 ≤ 256 * u ^ 3 :=
            mul_le_mul hpi4 hu4 (pow_nonneg hu0 4) (by norm_num)
          linarith
      _ = 16 * u ^ 3 := by ring
  have hterm2 : |(4 / Real.pi ^ 2) * (u ^ 2 * (1 / (1 - u) ^ 2 - 1))| ≤ 5 * u ^ 3 := by
    have hdiff_eq : 1 / (1 - u) ^ 2 - 1 = (2 * u - u ^ 2) / (1 - u) ^ 2 := by
      field_simp [h1mu_ne]; ring
    have hdiff_nn : 0 ≤ 1 / (1 - u) ^ 2 - 1 := by
      rw [hdiff_eq]; exact div_nonneg (by nlinarith only [hu0, hu]) (sq_nonneg _)
    have hdiff_le : 1 / (1 - u) ^ 2 - 1 ≤ 5 * u := by
      rw [hdiff_eq, div_le_iff₀ (by positivity)]
      nlinarith only [hu0, hu, h1mu2_ge]
    rw [abs_of_nonneg (by positivity)]
    calc
      4 / Real.pi ^ 2 * (u ^ 2 * (1 / (1 - u) ^ 2 - 1))
        ≤ 1 * (u ^ 2 * (5 * u)) :=
          mul_le_mul h4pi2 (mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg u))
            (by positivity) (by norm_num)
      _ = 5 * u ^ 3 := by ring
  have hterm3 : |u ^ 4 / (1 - u) ^ 2| ≤ u ^ 3 := by
    rw [abs_of_nonneg (div_nonneg (pow_nonneg hu0 4) (sq_nonneg _)), div_le_iff₀ (by positivity)]
    have hle : u ≤ (1 - u) ^ 2 := by linarith [hu, h1mu2_ge]
    have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hu0 3)
    have : u ^ 4 = u ^ 3 * u := by ring
    linarith
  calc
    |-(4 / Real.pi ^ 2) * ((1 - 2 * u) / (1 - u) ^ 2 * δc) +
        (4 / Real.pi ^ 2) * (u ^ 2 * (1 / (1 - u) ^ 2 - 1)) -
        u ^ 4 / (1 - u) ^ 2|
      ≤ |-(4 / Real.pi ^ 2) * ((1 - 2 * u) / (1 - u) ^ 2 * δc) +
          (4 / Real.pi ^ 2) * (u ^ 2 * (1 / (1 - u) ^ 2 - 1))| +
        |u ^ 4 / (1 - u) ^ 2| := abs_sub _ _
    _ ≤ |-(4 / Real.pi ^ 2) * ((1 - 2 * u) / (1 - u) ^ 2 * δc)| +
        |(4 / Real.pi ^ 2) * (u ^ 2 * (1 / (1 - u) ^ 2 - 1))| +
        |u ^ 4 / (1 - u) ^ 2| := by
        linarith [abs_add_le (-(4 / Real.pi ^ 2) * ((1 - 2 * u) / (1 - u) ^ 2 * δc))
          ((4 / Real.pi ^ 2) * (u ^ 2 * (1 / (1 - u) ^ 2 - 1)))]
    _ ≤ 16 * u ^ 3 + 5 * u ^ 3 + u ^ 3 := by linarith
    _ ≤ 64 * u ^ 3 := by linarith [pow_nonneg hu0 3]

/-- Expansion of `(2 / π) * (Si(π - πu) - Si(π)) = -u² + O(u³)` (`main.tex:951`). -/
private theorem abs_sineIntegral_pi_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 3) :
    |(2 / Real.pi) * (sineIntegral (Real.pi - Real.pi * u) - sineIntegral Real.pi) + u ^ 2| ≤
      8 * u ^ 3 := by
  have hdiff : sineIntegral (Real.pi - Real.pi * u) - sineIntegral Real.pi =
      -∫ s in (0 : ℝ)..(Real.pi * u), Real.sinc (Real.pi - s) := by
    rw [sineIntegral_eq, sineIntegral_eq]
    have hint := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := Real.pi - Real.pi * u) (c := Real.pi)
      (Real.continuous_sinc.intervalIntegrable _ _)
      (Real.continuous_sinc.intervalIntegrable _ _)
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi * u)
      (f := Real.sinc) Real.pi
    simp only [sub_zero] at hcomp
    linarith
  have hu2 : u ^ 2 = (2 / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi * u), (s / Real.pi) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 2 / (2 * Real.pi)) (f' := fun t : ℝ ↦ t / Real.pi)
      (a := (0 : ℝ)) (b := Real.pi * u)
      (fun x _ ↦ by
        have h := (hasDerivAt_pow 2 x).div_const (2 * Real.pi)
        convert h using 1; field_simp [Real.pi_ne_zero]; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hdiff, hu2]
  have hcomb : (2 / Real.pi) * (-∫ s in (0 : ℝ)..(Real.pi * u), Real.sinc (Real.pi - s)) +
      (2 / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi * u), (s / Real.pi) =
      (2 / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi * u), (s / Real.pi - Real.sinc (Real.pi - s)) := by
    rw [intervalIntegral.integral_sub
      (f := fun s : ℝ ↦ s / Real.pi) (g := fun s : ℝ ↦ Real.sinc (Real.pi - s))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [hcomb, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  -- For `s ∈ [0, πu]` (`u ≤ 1/3`), `|s / π - sin(s) / (π - s)| ≤ (1 / 2) * s ^ 2`.
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) (Real.pi * u),
      ‖s / Real.pi - Real.sinc (Real.pi - s)‖ ≤ (1 / 2) * s ^ 2 := by
    intro s hs
    rw [Set.uIoc_of_le (by positivity)] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs_le : s ≤ Real.pi / 3 := by nlinarith [hs.2, Real.pi_pos]
    have hpis_pos : (2 / 3) * Real.pi ≤ Real.pi - s := by linarith
    have hpis_ne : Real.pi - s ≠ 0 := by nlinarith [Real.pi_pos]
    rw [Real.sinc_of_ne_zero hpis_ne, Real.sin_pi_sub, Real.norm_eq_abs]
    have hsplit : s / Real.pi - Real.sin s / (Real.pi - s) =
        (s - Real.sin s) / (Real.pi - s) - s ^ 2 / (Real.pi * (Real.pi - s)) := by
      field_simp [Real.pi_ne_zero, hpis_ne]; ring
    rw [hsplit]
    have hsin_le : Real.sin s ≤ s := Real.sin_le hs0
    have hsin_ge : s - s ^ 3 / 6 ≤ Real.sin s := by
      have h := one_sub_sq_div_six_le_sinc s
      by_cases hs_z : s = 0
      · subst hs_z; simp
      · rw [Real.sinc_of_ne_zero hs_z, le_div_iff₀ (lt_of_le_of_ne hs0 (Ne.symm hs_z))] at h
        linarith
    have h1 : |(s - Real.sin s) / (Real.pi - s)| ≤ (1 / 4) * s ^ 2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (by nlinarith [Real.pi_pos]))]
      rw [div_le_iff₀ (by nlinarith [Real.pi_pos])]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have : s ^ 3 / 6 ≤ (1 / 4) * s ^ 2 * (Real.pi - s) := by
        have hs_le_2 : s ≤ 2 := by linarith
        nlinarith [sq_nonneg s]
      linarith
    have h2 : |s ^ 2 / (Real.pi * (Real.pi - s))| ≤ (1 / 4) * s ^ 2 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg s) (by nlinarith [Real.pi_pos]))]
      rw [div_le_iff₀ (by nlinarith [Real.pi_pos])]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hdenom : 4 ≤ Real.pi * (Real.pi - s) := by nlinarith
      nlinarith [sq_nonneg s]
    calc
      |(s - Real.sin s) / (Real.pi - s) - s ^ 2 / (Real.pi * (Real.pi - s))|
        ≤ |(s - Real.sin s) / (Real.pi - s)| + |s ^ 2 / (Real.pi * (Real.pi - s))| :=
          abs_sub _ _
      _ ≤ (1 / 4) * s ^ 2 + (1 / 4) * s ^ 2 := by linarith
      _ = (1 / 2) * s ^ 2 := by ring
  have hint_le : |∫ s in (0 : ℝ)..(Real.pi * u), (s / Real.pi - Real.sinc (Real.pi - s))| ≤
      ∫ s in (0 : ℝ)..(Real.pi * u), (1 / 2) * s ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (a := (0 : ℝ)) (b := Real.pi * u) (by positivity)
      (ae_of_all _ fun s hs ↦ hpt s (by rw [Set.uIoc_of_le (by positivity)]; exact hs))
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    simpa [Real.norm_eq_abs] using h
  have hcubic : ∫ s in (0 : ℝ)..(Real.pi * u), (1 / 2 : ℝ) * s ^ 2 = (Real.pi * u) ^ 3 / 6 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi * u),
        HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) ((1 / 2 : ℝ) * x ^ 2) x := by
      intro x _; convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    simpa using this
  calc
    (2 / Real.pi) * |∫ s in (0 : ℝ)..(Real.pi * u), (s / Real.pi - Real.sinc (Real.pi - s))|
      ≤ (2 / Real.pi) * ((Real.pi * u) ^ 3 / 6) := by
        rw [← hcubic]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (Real.pi ^ 2 / 3) * u ^ 3 := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ 8 * u ^ 3 := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
        nlinarith [pow_nonneg hu0 3]

/-- First-order approximation `|f'(a₀) + 4(2/π)²| ≤ 48 / r_o` for `r_o ≥ 3`. -/
private theorem abs_deriv_endpointZero_sub_le {rOdd : ℕ} (hr : 3 ≤ rOdd) :
    let u : ℝ := (rOdd : ℝ)⁻¹
    let a₀ : ℝ := (1 - u) / 2
    |deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2| ≤ 48 * u := by
  intro u a₀
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  have hu0 : 0 ≤ u := by positivity
  have hu_le : u ≤ 1 / 3 := by
    simp only [u]
    rw [inv_eq_one_div, one_div_le_one_div hr_pos (by norm_num)]
    exact_mod_cast hr
  have h1mu_ge : (2 / 3 : ℝ) ≤ 1 - u := by linarith
  have h1mu_ne : 1 - u ≠ 0 := by linarith
  have h4pi2 : (2 / Real.pi) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have hf_approx : |normSinc a₀ ^ 2 - (2 / Real.pi) ^ 2| ≤ 5 * u := by
    rw [show a₀ = (1 - (rOdd : ℝ)⁻¹) / 2 from rfl, normSinc_sq_endpointZero_eq hr]
    have hsplit : (2 / Real.pi) ^ 2 * (Real.cos (Real.pi / (2 * (rOdd : ℝ))) / (1 - u)) ^ 2 -
        (2 / Real.pi) ^ 2 =
        (2 / Real.pi) ^ 2 *
          (((Real.cos (Real.pi / (2 * (rOdd : ℝ))) ^ 2 - 1) / (1 - u) ^ 2) +
            (2 * u - u ^ 2) / (1 - u) ^ 2) := by
      field_simp [h1mu_ne]; ring
    rw [hsplit, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / Real.pi) ^ 2)]
    have hcos_b : |Real.cos (Real.pi / (2 * (rOdd : ℝ))) ^ 2 - 1| ≤ (4 / 3) * u := by
      have h1 : 1 - Real.cos (Real.pi / (2 * (rOdd : ℝ))) ^ 2 =
          Real.sin (Real.pi / (2 * (rOdd : ℝ))) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * (rOdd : ℝ)))]
      rw [show Real.cos (Real.pi / (2 * (rOdd : ℝ))) ^ 2 - 1 =
        -(Real.sin (Real.pi / (2 * (rOdd : ℝ))) ^ 2) by linarith,
        abs_neg, abs_of_nonneg (sq_nonneg _)]
      have hsin_le : |Real.sin (Real.pi / (2 * (rOdd : ℝ)))| ≤ Real.pi / (2 * (rOdd : ℝ)) :=
        Real.abs_sin_le_abs.trans (by rw [abs_of_pos (by positivity)])
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have harg : Real.pi / (2 * (rOdd : ℝ)) ≤ 2 * u := by
        simp only [u, div_eq_mul_inv, mul_inv]; nlinarith [inv_pos.mpr hr_pos]
      have hsq : Real.sin (Real.pi / (2 * (rOdd : ℝ))) ^ 2 ≤ (2 * u) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (Real.pi / (2 * (rOdd : ℝ))))]
      nlinarith
    have h1mu2_ge : (4 / 9 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith
    have hpartA : |(Real.cos (Real.pi / (2 * (rOdd : ℝ))) ^ 2 - 1) / (1 - u) ^ 2| ≤ 3 * u := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 - u) ^ 2),
        div_le_iff₀ (by positivity)]
      nlinarith
    have hpartB : |(2 * u - u ^ 2) / (1 - u) ^ 2| ≤ 5 * u := by
      rw [abs_of_nonneg (div_nonneg (by nlinarith) (sq_nonneg _)),
        div_le_iff₀ (by positivity)]
      nlinarith
    have hsum : |(Real.cos (Real.pi / (2 * (rOdd : ℝ))) ^ 2 - 1) / (1 - u) ^ 2 +
        (2 * u - u ^ 2) / (1 - u) ^ 2| ≤ 8 * u :=
      (abs_add_le _ _).trans (by linarith)
    calc
      (2 / Real.pi) ^ 2 * |(Real.cos (Real.pi / (2 * (rOdd : ℝ))) ^ 2 - 1) / (1 - u) ^ 2 +
          (2 * u - u ^ 2) / (1 - u) ^ 2|
        ≤ (1 / 2) * (8 * u) := mul_le_mul h4pi2 hsum (abs_nonneg _) (by norm_num)
      _ ≤ 5 * u := by linarith
  rw [show a₀ = (1 - (rOdd : ℝ)⁻¹) / 2 from rfl, deriv_normSinc_sq_endpointZero_eq hr]
  have hsin_term : |Real.sin (Real.pi / (rOdd : ℝ)) / (Real.pi * (1 - u))| ≤ (3 / 2) * u := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.pi * (1 - u)),
      div_le_iff₀ (by positivity)]
    have hsin_le : |Real.sin (Real.pi / (rOdd : ℝ))| ≤ Real.pi * u := by
      calc |Real.sin (Real.pi / (rOdd : ℝ))|
        _ ≤ |Real.pi / (rOdd : ℝ)| := Real.abs_sin_le_abs
        _ = Real.pi * u := by rw [abs_of_pos (by positivity), div_eq_mul_inv]
    have hpu : 0 ≤ Real.pi * u := by positivity
    nlinarith [hsin_le, h1mu_ge, hpu]
  have hsplit_d :
      (4 / (1 - u)) * (Real.sin (Real.pi / (rOdd : ℝ)) / (Real.pi * (1 - u)) - normSinc a₀ ^ 2) +
        4 * (2 / Real.pi) ^ 2 =
      (4 / (1 - u)) * (Real.sin (Real.pi / (rOdd : ℝ)) / (Real.pi * (1 - u))) -
      (4 / (1 - u)) * (normSinc a₀ ^ 2 - (2 / Real.pi) ^ 2) -
      (4 * u / (1 - u)) * (2 / Real.pi) ^ 2 := by
    field_simp [h1mu_ne]; ring
  rw [show (rOdd : ℝ)⁻¹ = u from rfl, hsplit_d]
  have h4_le : 4 / (1 - u) ≤ 6 := by rw [div_le_iff₀ (by linarith)]; linarith
  have ht1 : |(4 / (1 - u)) * (Real.sin (Real.pi / (rOdd : ℝ)) / (Real.pi * (1 - u)))| ≤
      9 * u := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / (1 - u))]
    calc
      4 / (1 - u) * |Real.sin (Real.pi / (rOdd : ℝ)) / (Real.pi * (1 - u))|
        ≤ 6 * ((3 / 2) * u) := mul_le_mul h4_le hsin_term (abs_nonneg _) (by norm_num)
      _ = 9 * u := by ring
  have ht2 : |(4 / (1 - u)) * (normSinc a₀ ^ 2 - (2 / Real.pi) ^ 2)| ≤ 30 * u := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / (1 - u))]
    calc
      4 / (1 - u) * |normSinc a₀ ^ 2 - (2 / Real.pi) ^ 2|
        ≤ 6 * (5 * u) := mul_le_mul h4_le hf_approx (abs_nonneg _) (by norm_num)
      _ = 30 * u := by ring
  have ht3 : |(4 * u / (1 - u)) * (2 / Real.pi) ^ 2| ≤ 3 * u := by
    rw [abs_of_nonneg (by positivity)]
    calc
      (4 * u / (1 - u)) * (2 / Real.pi) ^ 2
        = (4 / (1 - u)) * u * (2 / Real.pi) ^ 2 := by ring
      _ ≤ 6 * u * (1 / 2) := by
          have h1 : 4 / (1 - u) * u ≤ 6 * u := mul_le_mul_of_nonneg_right h4_le hu0
          exact mul_le_mul h1 h4pi2 (by positivity) (by positivity)
      _ = 3 * u := by ring
  have htri1 := abs_sub
    ((4 / (1 - u)) * (Real.sin (Real.pi / (rOdd : ℝ)) / (Real.pi * (1 - u))) -
      (4 / (1 - u)) * (normSinc a₀ ^ 2 - (2 / Real.pi) ^ 2))
    ((4 * u / (1 - u)) * (2 / Real.pi) ^ 2)
  have htri2 := abs_sub
    ((4 / (1 - u)) * (Real.sin (Real.pi / (rOdd : ℝ)) / (Real.pi * (1 - u))))
    ((4 / (1 - u)) * (normSinc a₀ ^ 2 - (2 / Real.pi) ^ 2))
  linarith

/-- Asymptotic expansion of `P^(0)(r_o)` for odd `r_o ≥ 3` (`eq:asymp0`, Appendix C,
`main.tex:468-470, 931-954`):
`P^(0)(r_o) = (2/π) (Si(π) - 2/π) + (4 / (3π²)) / r_o² + O(1 / r_o³)`. -/
theorem exists_asymp_sincSqSum_zero :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {rOdd : ℕ}, 3 ≤ rOdd → Odd rOdd →
      |sincSqSum rOdd 0 -
          ((2 / Real.pi) * (sineIntegral Real.pi - 2 / Real.pi) +
            (4 / (3 * Real.pi ^ 2)) / (rOdd : ℝ) ^ 2)| ≤
        C / (rOdd : ℝ) ^ 3 := by
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := abs_eulerMaclaurin_rem_le 2 (1 / 2) (by norm_num)
  refine ⟨Crem + 128, by positivity, ?_⟩
  intro rOdd hr hodd
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  set u : ℝ := (rOdd : ℝ)⁻¹
  have hu0 : 0 ≤ u := by positivity
  have hu_le : u ≤ 1 / 3 := by
    simp only [u]
    rw [inv_eq_one_div, one_div_le_one_div hr_pos (by norm_num)]
    exact_mod_cast hr
  have hEM := sincSqSum_eulerMaclaurin (by omega : 1 ≤ rOdd) 0 (m := 2) (by norm_num)
  dsimp only at hEM
  have ha0 : ((⌊(2 : ℝ) ^ (0 : ℤ) * (rOdd : ℝ) / 2⌋₊ : ℕ) : ℝ) / (rOdd : ℝ) = (1 - u) / 2 :=
    endpointZero_eq hodd
  set a₀ : ℝ := (1 - u) / 2
  have ha0_le : a₀ ≤ 1 / 2 := by simp only [a₀]; linarith
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton] at hEM
  simp only [mul_one, show 2 - 1 = 1 by rfl, iteratedDeriv_one, bernoulli_two_eq] at hEM
  rw [show (2 : ℕ).factorial = 2 by rfl] at hEM
  -- Rewrite the integral using `eq:a0i1`.
  have hint := integral_zero_endpointZero_eq rOdd
  -- Bound the remainder term by `Crem * u ^ 4 ≤ Crem * u ^ 3`.
  have hrem := hCrem (by omega : 1 ≤ rOdd) (N := ⌊(2 : ℝ) ^ (0 : ℤ) * (rOdd : ℝ) / 2⌋₊)
    (by rw [ha0]; exact ha0_le)
  have hrem3 : |(2 / (rOdd : ℝ) ^ (2 * 2 + 1)) *
      ∫ t in (0 : ℝ)..((⌊(2 : ℝ) ^ (0 : ℤ) * (rOdd : ℝ) / 2⌋₊ : ℕ) : ℝ),
        (((bernoulli (2 * 2) : ℝ) - bernoulliFun (2 * 2) (Int.fract t)) /
          ((2 * 2).factorial : ℝ)) *
        iteratedDeriv (2 * 2) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ))| ≤
      Crem / (rOdd : ℝ) ^ 3 := by
    have h43 : Crem / (rOdd : ℝ) ^ 4 ≤ Crem / (rOdd : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_left hCrem_nn (by positivity)
      have hr1 : (1 : ℝ) ≤ (rOdd : ℝ) := by exact_mod_cast (by omega : 1 ≤ rOdd)
      have h4 : (rOdd : ℝ) ^ 4 = (rOdd : ℝ) * (rOdd : ℝ) ^ 3 := by ring
      rw [h4]
      nlinarith [pow_nonneg hr_pos.le 3]
    exact hrem.trans h43
  have hderiv_approx := abs_deriv_endpointZero_sub_le hr
  dsimp only at hderiv_approx
  -- Assemble all four error pieces.
  have hcomb := abs_endpointZero_comb_sub_le hu0 hu_le
  have hsi := abs_sineIntegral_pi_sub_le hu0 hu_le
  set rem : ℝ := (2 / (rOdd : ℝ) ^ (2 * 2 + 1)) *
      ∫ t in (0 : ℝ)..((⌊(2 : ℝ) ^ (0 : ℤ) * (rOdd : ℝ) / 2⌋₊ : ℕ) : ℝ),
        (((bernoulli (2 * 2) : ℝ) - bernoulliFun (2 * 2) (Int.fract t)) /
          ((2 * 2).factorial : ℝ)) *
        iteratedDeriv (2 * 2) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ))
  have hsplit_all :
      sincSqSum rOdd 0 -
        ((2 / Real.pi) * (sineIntegral Real.pi - 2 / Real.pi) +
          (4 / (3 * Real.pi ^ 2)) / (rOdd : ℝ) ^ 2) =
      ((2 / Real.pi) * (sineIntegral (Real.pi - Real.pi * u) - sineIntegral Real.pi) + u ^ 2) +
      (-(1 - 2 * u) * normSinc a₀ ^ 2 -
        (-(2 / Real.pi) ^ 2 + (1 + (2 / Real.pi) ^ 2) * u ^ 2)) +
      (1 / 6) * (deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2) * u ^ 2 +
      rem := by
    rw [hEM, ha0]
    have hint' : 2 * ∫ x in (0 : ℝ)..a₀, normSinc x ^ 2 =
        (2 / Real.pi) * sineIntegral (Real.pi - Real.pi * u) - (1 - u) * normSinc a₀ ^ 2 := by
      simpa [a₀, u, div_eq_mul_inv] using hint
    rw [hint']
    have hdiv_u : ∀ x : ℝ, x / (rOdd : ℝ) = x * u := fun x ↦ div_eq_mul_inv x (rOdd : ℝ)
    have hdiv_u2 : ∀ x : ℝ, x / (rOdd : ℝ) ^ 2 = x * u ^ 2 := fun x ↦ by
      rw [div_eq_mul_inv, inv_pow]
    simp only [hdiv_u, hdiv_u2]
    push_cast
    ring
  rw [hsplit_all]
  have hd_term : |(1 / 6) * (deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2) *
      u ^ 2| ≤ 8 * u ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_of_nonneg (sq_nonneg u)]
    calc
      (1 / 6) * |deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2| * u ^ 2
        ≤ (1 / 6) * (48 * u) * u ^ 2 := by
          have : (1 / 6 : ℝ) * |deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2| ≤
              (1 / 6) * (48 * u) := mul_le_mul_of_nonneg_left hderiv_approx (by norm_num)
          exact mul_le_mul_of_nonneg_right this (sq_nonneg u)
      _ = 8 * u ^ 3 := by ring
  have hu3 : u ^ 3 = 1 / (rOdd : ℝ) ^ 3 := by simp [u, inv_pow, one_div]
  have htri1 := abs_add_le
    (((2 / Real.pi) * (sineIntegral (Real.pi - Real.pi * u) - sineIntegral Real.pi) + u ^ 2) +
      (-(1 - 2 * u) * normSinc a₀ ^ 2 -
        (-(2 / Real.pi) ^ 2 + (1 + (2 / Real.pi) ^ 2) * u ^ 2)) +
      (1 / 6) * (deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2) * u ^ 2)
    rem
  have htri2 := abs_add_le
    (((2 / Real.pi) * (sineIntegral (Real.pi - Real.pi * u) - sineIntegral Real.pi) + u ^ 2) +
      (-(1 - 2 * u) * normSinc a₀ ^ 2 -
        (-(2 / Real.pi) ^ 2 + (1 + (2 / Real.pi) ^ 2) * u ^ 2)))
    ((1 / 6) * (deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2) * u ^ 2)
  have htri3 := abs_add_le
    ((2 / Real.pi) * (sineIntegral (Real.pi - Real.pi * u) - sineIntegral Real.pi) + u ^ 2)
    (-(1 - 2 * u) * normSinc a₀ ^ 2 -
      (-(2 / Real.pi) ^ 2 + (1 + (2 / Real.pi) ^ 2) * u ^ 2))
  have hsum_ub :
      |((2 / Real.pi) * (sineIntegral (Real.pi - Real.pi * u) - sineIntegral Real.pi) + u ^ 2) +
          (-(1 - 2 * u) * normSinc a₀ ^ 2 -
            (-(2 / Real.pi) ^ 2 + (1 + (2 / Real.pi) ^ 2) * u ^ 2)) +
          (1 / 6) * (deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2) * u ^ 2 +
          rem| ≤
        8 * u ^ 3 + 64 * u ^ 3 + 8 * u ^ 3 + Crem / (rOdd : ℝ) ^ 3 := by
    linarith
  calc
    |((2 / Real.pi) * (sineIntegral (Real.pi - Real.pi * u) - sineIntegral Real.pi) + u ^ 2) +
        (-(1 - 2 * u) * normSinc a₀ ^ 2 -
          (-(2 / Real.pi) ^ 2 + (1 + (2 / Real.pi) ^ 2) * u ^ 2)) +
        (1 / 6) * (deriv (fun x : ℝ ↦ normSinc x ^ 2) a₀ + 4 * (2 / Real.pi) ^ 2) * u ^ 2 + rem|
      ≤ 8 * u ^ 3 + 64 * u ^ 3 + 8 * u ^ 3 + Crem / (rOdd : ℝ) ^ 3 := hsum_ub
    _ ≤ (Crem + 128) / (rOdd : ℝ) ^ 3 := by
        rw [hu3]
        ring_nf
        linarith [pow_nonneg (inv_nonneg.mpr hr_pos.le) 3]

/-! ### 6. Asymptotic expansion for `𝔮 < 0` (`eq:asympn`) and scaled deviation (Table 3) -/

/-- Scaled deviation `D^(𝔮)(r_o) = r_o * (P^(𝔮)(r_o) - P_∞^(𝔮))` (`tb:qc3`, `main.tex:480`). -/
noncomputable def scaledDeviation (rOdd : ℕ) (q : ℤ) : ℝ :=
  (rOdd : ℝ) * (sincSqSum rOdd q - limitSuccessProb q)

theorem scaledDeviation_eq (rOdd : ℕ) (q : ℤ) :
    scaledDeviation rOdd q = (rOdd : ℝ) * (sincSqSum rOdd q - limitSuccessProb q) := by rfl

/-- Asymptotic expansion of `P^(𝔮)(r_o)` for `𝔮 < 0` (`eq:asympn`, `main.tex:494-502`):
`P^(𝔮)(r_o) = P_∞^(𝔮) + sinc²(2^(𝔮-1)) * (1 - ν / 2^|𝔮|) / r_o + O(1 / r_o²)`,
where `ν = r_o mod 2^(|𝔮|+1)`. -/
theorem exists_asymp_sincSqSum_of_neg {q : ℤ} (hq : q < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {rOdd : ℕ}, 1 ≤ rOdd →
      let k : ℕ := (-q).toNat
      let ν : ℕ := rOdd % 2 ^ (k + 1)
      |sincSqSum rOdd q -
          (limitSuccessProb q +
            normSinc ((2 : ℝ) ^ (q - 1)) ^ 2 * (1 - (ν : ℝ) / (2 : ℝ) ^ k) / (rOdd : ℝ))| ≤
        C / (rOdd : ℝ) ^ 2 := by
  set k : ℕ := (-q).toNat
  have hk_eq : (k : ℤ) = -q := Int.toNat_of_nonneg (by omega)
  set A : ℝ := (2 : ℝ) ^ (q - 1)
  have hA_eq : A = ((2 : ℝ) ^ (k + 1))⁻¹ := by
    simp only [A]
    have hq1 : q - 1 = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hq1, zpow_neg, zpow_natCast]
  have hA_pos : 0 < A := by positivity
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := abs_eulerMaclaurin_rem_le 1 A hA_pos.le
  refine ⟨Crem + 3 * Real.pi, by positivity, ?_⟩
  intro rOdd hr
  dsimp only
  set ν : ℕ := rOdd % 2 ^ (k + 1)
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  have hEM := sincSqSum_eulerMaclaurin hr q (m := 1) le_rfl
  dsimp only at hEM
  rw [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at hEM
  -- Compute `N = rOdd / 2^(k+1)`, so `a = N / rOdd = A - δ` with `δ = ν / (2^(k+1) * rOdd)`.
  have hN_eq : ⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ = rOdd / 2 ^ (k + 1) := by
    have hval : (2 : ℝ) ^ q * (rOdd : ℝ) / 2 = (rOdd : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [mul_div_right_comm, div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 : ℝ) ^ (q - 1) = A from rfl, hA_eq]
      push_cast; rw [inv_mul_eq_div]
    rw [hval, Nat.floor_eq_iff (by positivity)]
    have hd_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hd_pos, div_lt_iff₀ hd_pos]
    have h1 : (rOdd / 2 ^ (k + 1)) * 2 ^ (k + 1) ≤ rOdd := Nat.div_mul_le_self rOdd _
    have h2 : rOdd < (rOdd / 2 ^ (k + 1) + 1) * 2 ^ (k + 1) := by
      have hdm := Nat.div_add_mod rOdd (2 ^ (k + 1))
      have hml := Nat.mod_lt rOdd (by positivity : 0 < 2 ^ (k + 1))
      nlinarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  set δ : ℝ := (ν : ℝ) / ((2 : ℝ) ^ (k + 1) * (rOdd : ℝ))
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_lt : δ < (rOdd : ℝ)⁻¹ := by
    simp only [δ]
    have hν_lt : (ν : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast Nat.mod_lt rOdd (by positivity)
    rw [div_lt_iff₀ (by positivity), mul_comm ((2 : ℝ) ^ (k + 1)), ← mul_assoc,
      inv_mul_cancel₀ hr_pos.ne', one_mul]
    exact hν_lt
  have ha_eq : ((⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ : ℕ) : ℝ) / (rOdd : ℝ) = A - δ := by
    rw [hN_eq]
    have hdiv : 2 ^ (k + 1) * (rOdd / 2 ^ (k + 1)) + ν = rOdd := Nat.div_add_mod rOdd (2 ^ (k + 1))
    have hdivR : (2 : ℝ) ^ (k + 1) * ((rOdd / 2 ^ (k + 1) : ℕ) : ℝ) + (ν : ℝ) = (rOdd : ℝ) := by
      exact_mod_cast hdiv
    simp only [hA_eq, δ]
    have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp [hr_pos.ne', h2ne]
    linarith
  have ha_le : A - δ ≤ A := by linarith
  have hlim : limitSuccessProb q = 2 * ∫ x in (0 : ℝ)..A, normSinc x ^ 2 := by
    rw [limitSuccessProb_eq_integral, integral_normSinc_sq_eq,
      ← two_mul_integral_zero_normSinc_sq_eq]
  have hint_split : (2 * ∫ x in (0 : ℝ)..(A - δ), normSinc x ^ 2) - limitSuccessProb q =
      -(2 * ∫ x in (A - δ)..A, normSinc x ^ 2) := by
    rw [hlim]
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f := fun x : ℝ ↦ normSinc x ^ 2) (a := (0 : ℝ)) (b := A - δ) (c := A)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [← h]
    ring
  have h2δ_eq : normSinc A ^ 2 / (rOdd : ℝ) - 2 * δ * normSinc A ^ 2 =
      normSinc A ^ 2 * (1 - (ν : ℝ) / (2 : ℝ) ^ k) / (rOdd : ℝ) := by
    simp only [δ, pow_succ]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hr_pos.ne', h2k]
  set rem := (2 / (rOdd : ℝ) ^ (2 * 1 + 1)) *
      ∫ t in (0 : ℝ)..((⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ : ℕ) : ℝ),
        (((bernoulli (2 * 1) : ℝ) - bernoulliFun (2 * 1) (Int.fract t)) /
          ((2 * 1).factorial : ℝ)) *
        iteratedDeriv (2 * 1) (fun x : ℝ ↦ normSinc x ^ 2) (t / (rOdd : ℝ))
  have hdecomp :
      sincSqSum rOdd q -
        (limitSuccessProb q +
          normSinc A ^ 2 * (1 - (ν : ℝ) / (2 : ℝ) ^ k) / (rOdd : ℝ)) =
      -(2 * ∫ x in (A - δ)..A, (normSinc x ^ 2 - normSinc A ^ 2)) +
      (normSinc (A - δ) ^ 2 - normSinc A ^ 2) / (rOdd : ℝ) +
      rem := by
    rw [hEM, ha_eq]
    have hconst : ∫ _x in (A - δ)..A, normSinc A ^ 2 = δ * normSinc A ^ 2 := by
      simp [intervalIntegral.integral_const]
    have hsub : ∫ x in (A - δ)..A, (normSinc x ^ 2 - normSinc A ^ 2) =
        (∫ x in (A - δ)..A, normSinc x ^ 2) - δ * normSinc A ^ 2 := by
      rw [intervalIntegral.integral_sub (f := fun x : ℝ ↦ normSinc x ^ 2)
        (g := fun _ : ℝ ↦ normSinc A ^ 2)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const, hconst]
    rw [hsub, sub_div]
    linear_combination hint_split + h2δ_eq
  rw [hdecomp]
  -- Bound the three terms by `2π / r_o²`, `π / r_o²`, and `Crem / r_o²`.
  have hb1 : |-(2 * ∫ x in (A - δ)..A, (normSinc x ^ 2 - normSinc A ^ 2))| ≤
      2 * Real.pi / (rOdd : ℝ) ^ 2 := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpt : ∀ x ∈ Set.uIoc (A - δ) A, ‖normSinc x ^ 2 - normSinc A ^ 2‖ ≤ Real.pi * δ := by
      intro x hx
      rw [Set.uIoc_of_le ha_le] at hx
      rw [Real.norm_eq_abs]
      have hlip := abs_normSinc_sq_sub_le x A
      have hdx : |x - A| ≤ δ := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      exact hlip.trans (mul_le_mul_of_nonneg_left hdx Real.pi_pos.le)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, show A - (A - δ) = δ by ring, abs_of_nonneg hδ_nn] at hint
    calc
      2 * |∫ x in (A - δ)..A, (normSinc x ^ 2 - normSinc A ^ 2)|
        ≤ 2 * (Real.pi * δ * δ) := mul_le_mul_of_nonneg_left hint (by norm_num)
      _ ≤ 2 * (Real.pi * (rOdd : ℝ)⁻¹ * (rOdd : ℝ)⁻¹) := by
          have hsq : δ * δ ≤ (rOdd : ℝ)⁻¹ * (rOdd : ℝ)⁻¹ :=
            mul_le_mul hδ_lt.le hδ_lt.le hδ_nn (inv_nonneg.mpr hr_pos.le)
          nlinarith [Real.pi_pos]
      _ = 2 * Real.pi / (rOdd : ℝ) ^ 2 := by field_simp [hr_pos.ne']
  have hb2 : |(normSinc (A - δ) ^ 2 - normSinc A ^ 2) / (rOdd : ℝ)| ≤
      Real.pi / (rOdd : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos hr_pos]
    have hlip := abs_normSinc_sq_sub_le (A - δ) A
    rw [show A - δ - A = -δ by ring, abs_neg, abs_of_nonneg hδ_nn] at hlip
    calc
      |normSinc (A - δ) ^ 2 - normSinc A ^ 2| / (rOdd : ℝ)
        ≤ (Real.pi * δ) / (rOdd : ℝ) := div_le_div_of_nonneg_right hlip hr_pos.le
      _ ≤ (Real.pi * (rOdd : ℝ)⁻¹) / (rOdd : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_lt.le Real.pi_pos.le) hr_pos.le
      _ = Real.pi / (rOdd : ℝ) ^ 2 := by field_simp [hr_pos.ne']
  have hb3 : |rem| ≤ Crem / (rOdd : ℝ) ^ 2 :=
    hCrem hr (N := ⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊) (by rw [ha_eq]; exact ha_le)
  calc
    |-(2 * ∫ x in (A - δ)..A, (normSinc x ^ 2 - normSinc A ^ 2)) +
        (normSinc (A - δ) ^ 2 - normSinc A ^ 2) / (rOdd : ℝ) + rem|
      ≤ |-(2 * ∫ x in (A - δ)..A, (normSinc x ^ 2 - normSinc A ^ 2)) +
          (normSinc (A - δ) ^ 2 - normSinc A ^ 2) / (rOdd : ℝ)| + |rem| := abs_add_le _ _
    _ ≤ |-(2 * ∫ x in (A - δ)..A, (normSinc x ^ 2 - normSinc A ^ 2))| +
        |(normSinc (A - δ) ^ 2 - normSinc A ^ 2) / (rOdd : ℝ)| + |rem| := by
        linarith [abs_add_le (-(2 * ∫ x in (A - δ)..A, (normSinc x ^ 2 - normSinc A ^ 2)))
          ((normSinc (A - δ) ^ 2 - normSinc A ^ 2) / (rOdd : ℝ))]
    _ ≤ 2 * Real.pi / (rOdd : ℝ) ^ 2 + Real.pi / (rOdd : ℝ) ^ 2 + Crem / (rOdd : ℝ) ^ 2 := by
        linarith
    _ = (Crem + 3 * Real.pi) / (rOdd : ℝ) ^ 2 := by ring

/-- Limit of the scaled deviation `D^(𝔮)(r_o)` along any fixed residue class
`r_o ≡ ν (mod 2^(|𝔮|+1))` for `𝔮 < 0` (Table 3 `tb:qc3`, `main.tex:479-502`). -/
theorem tendsto_scaledDeviation_of_neg {q : ℤ} (hq : q < 0) {ν : ℕ}
    (hν : ν < 2 ^ ((-q).toNat + 1)) :
    Tendsto (fun n : ℕ ↦ scaledDeviation (2 ^ ((-q).toNat + 1) * (n + 1) + ν) q) atTop
      (𝓝 (normSinc ((2 : ℝ) ^ (q - 1)) ^ 2 * (1 - (ν : ℝ) / (2 : ℝ) ^ (-q).toNat))) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_asymp_sincSqSum_of_neg hq
  set k : ℕ := (-q).toNat
  set L : ℝ := normSinc ((2 : ℝ) ^ (q - 1)) ^ 2 * (1 - (ν : ℝ) / (2 : ℝ) ^ k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set rOdd : ℕ := 2 ^ (k + 1) * (n + 1) + ν
  have hr_ge : 1 ≤ rOdd :=
    Nat.le_add_right_of_le (Nat.mul_pos (by positivity) (Nat.succ_pos n))
  have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
  have hmod : rOdd % 2 ^ (k + 1) = ν := by
    simp only [rOdd]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hν]
  have hb := hC hr_ge
  dsimp only at hb
  rw [hmod] at hb
  rw [Real.dist_eq, scaledDeviation_eq]
  have hmul : |(rOdd : ℝ) * (sincSqSum rOdd q - limitSuccessProb q) - L| =
      (rOdd : ℝ) * |sincSqSum rOdd q - (limitSuccessProb q + L / (rOdd : ℝ))| := by
    rw [show (rOdd : ℝ) * (sincSqSum rOdd q - limitSuccessProb q) - L =
        (rOdd : ℝ) * (sincSqSum rOdd q - (limitSuccessProb q + L / (rOdd : ℝ))) by
          field_simp [hr_pos.ne']; ring,
      abs_mul, abs_of_pos hr_pos]
  rw [hmul]
  calc
    (rOdd : ℝ) * |sincSqSum rOdd q - (limitSuccessProb q + L / (rOdd : ℝ))|
      ≤ (rOdd : ℝ) * (C / (rOdd : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hb hr_pos.le
    _ = C / (rOdd : ℝ) := by field_simp [hr_pos.ne']
    _ < ε := by
        rw [div_lt_iff₀ hr_pos]
        have hr_gt_n : (N₀ : ℝ) < (rOdd : ℝ) := by
          have hmul : n + 1 ≤ 2 ^ (k + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
          have : N₀ < rOdd := by omega
          exact_mod_cast this
        have h1 : C / ε < (rOdd : ℝ) := hN₀.trans hr_gt_n
        rw [div_lt_iff₀ hε] at h1
        linarith

/-! ### 7. Eventual lower-bound property for `𝔮 ≥ 0` (`main.tex:780-781`) -/

/-- For every `𝔮 ≥ 0`, `P_∞^(𝔮)` is a strict lower bound to `P^(𝔮)(r_o)` for all sufficiently
large odd `r_o` (`main.tex:457-475, 780-781`). -/
theorem eventually_limitSuccessProb_lt_sincSqSum {q : ℤ} (hq : 0 ≤ q) :
    ∃ R₀ : ℕ, ∀ {rOdd : ℕ}, R₀ ≤ rOdd → Odd rOdd → limitSuccessProb q < sincSqSum rOdd q := by
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨C, _, hC⟩ := exists_asymp_sincSqSum_zero
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (C / (4 / (3 * Real.pi ^ 2)))
    refine ⟨max R₀ 3, fun {rOdd} hr hodd ↦ ?_⟩
    have hr3 : 3 ≤ rOdd := le_trans (le_max_right _ _) hr
    have hrR₀ : (R₀ : ℝ) ≤ (rOdd : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hr
    have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
    have hb := (abs_le.mp (hC hr3 hodd)).1
    rw [limitSuccessProb_zero]
    have hcoeff_pos : (0 : ℝ) < 4 / (3 * Real.pi ^ 2) := by positivity
    have hstrict : C / (rOdd : ℝ) ^ 3 < (4 / (3 * Real.pi ^ 2)) / (rOdd : ℝ) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hgt : C / (4 / (3 * Real.pi ^ 2)) < (rOdd : ℝ) := lt_of_lt_of_le hR₀ hrR₀
      rw [div_lt_iff₀ hcoeff_pos] at hgt
      have : C * (rOdd : ℝ) ^ 2 < 4 / (3 * Real.pi ^ 2) * (rOdd : ℝ) ^ 3 := by
        have hsq : (0 : ℝ) < (rOdd : ℝ) ^ 2 := by positivity
        nlinarith
      exact this
    linarith
  · have hq1 : 1 ≤ q := by omega
    obtain ⟨C, _, hC⟩ := exists_asymp_sincSqSum_of_pos hq1
    set c : ℝ := 4 / (15 * (8 : ℝ) ^ q.toNat)
    have hc_pos : 0 < c := by positivity
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (Real.sqrt (C / c))
    refine ⟨max R₀ 1, fun {rOdd} hr _ ↦ ?_⟩
    have hr1 : 1 ≤ rOdd := le_trans (le_max_right _ _) hr
    have hrR₀ : (R₀ : ℝ) ≤ (rOdd : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hr
    have hr_pos : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast (by omega : 0 < rOdd)
    have hb := (abs_le.mp (hC hr1)).1
    rw [limitSuccessProb_of_pos hq1]
    have hstrict : C / (rOdd : ℝ) ^ 6 < c / (rOdd : ℝ) ^ 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hgt : Real.sqrt (C / c) < (rOdd : ℝ) := lt_of_lt_of_le hR₀ hrR₀
      have hsq : C / c < (rOdd : ℝ) ^ 2 := by
        by_cases hC0 : C ≤ 0
        · have : C / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hC0 hc_pos.le
          linarith [sq_pos_of_pos hr_pos]
        · push Not at hC0
          have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (C / c)]) hgt
          rwa [Real.sq_sqrt (div_nonneg hC0.le hc_pos.le)] at this
      rw [div_lt_iff₀ hc_pos] at hsq
      have h4 : (0 : ℝ) < (rOdd : ℝ) ^ 4 := by positivity
      have hpow6 : (rOdd : ℝ) ^ 6 = (rOdd : ℝ) ^ 2 * (rOdd : ℝ) ^ 4 := by ring
      rw [hpow6]
      nlinarith
    linarith

end Papers.arxiv_2111_13856
