module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahan Claes, Wim van Dam, "Instance
   Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models
   at Infinite Size", arXiv:2102.12043, https://arxiv.org/abs/2102.12043, DOI:
   https://doi.org/10.22331/q-2021-09-15-542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12043.Polynomials
public import Papers.arxiv_2102_12043.Sketches
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Large-`n` Asymptotics of `ḡ_q`, `B^b_{n,t}`, and `T^{a,b}_ξ`

This module proves the asymptotic limits from Sections 4.5 and 4.9 of `arXiv:2102.12043`:

- `tendsto_gBar_div`: for `1 ≤ q` and fixed `t`, `ḡ_q(n, t) / (2 n^{q-1}) → 2 t / (q - 1)!`
  as `n → ∞` (Section 4.5, line 482).
- `tendsto_sketchTermB_div_pow`: for fixed `b, t`, `B^b_{n,t} / n^b → cos^b(2β)` as `n → ∞`
  (Section 4.5, Eq. `eq:Bt`, line 452).
- `sketchSumTLimit` and `tendsto_sketchSumT`: for `a + b ≤ ξ`,
  `T^{a,b}_ξ(n) → (-i)^a exp(-2 a γ^2 ξ'(1)) sin^a(2β) cos^b(2β)` if `a + b = ξ` and `0` if
  `a + b < ξ` (Section 4.5, Eqs. `eq:Tab` and `eq:Tab-final`, lines 471–491).
- `sketchSumTLimit_mul` and `sketchSumTLimit_sum`: multiplicativity of `sketchSumTLimit`
  under addition of indices (Section 4.9, line 548).
-/

public section

namespace Papers.arxiv_2102_12043

open scoped BigOperators
open Complex Filter Topology

/-! ### Elementary binomial and polynomial ratio limits -/

private lemma tendsto_nat_inv_real :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_nat_pow_inv_real {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  have h := (tendsto_nat_inv_real.pow k)
  rw [h0] at h
  simpa only [inv_pow] using h

private lemma tendsto_one_sub_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (𝓝 1) := by
  have hc : Tendsto (fun n : ℕ ↦ c * (n : ℝ)⁻¹) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul tendsto_nat_inv_real
  simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hc

/-- For any fixed `t, r : ℕ`, `C(n - t, r) / n^r → (r!)⁻¹` as `n → ∞`. -/
theorem tendsto_choose_sub_div_pow (t r : ℕ) :
    Tendsto (fun n : ℕ ↦ (Nat.choose (n - t) r : ℝ) / (n : ℝ) ^ r) atTop
      (𝓝 ((Nat.factorial r : ℝ)⁻¹)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (Nat.choose (n - t) r : ℝ) / (n : ℝ) ^ r =
        (Nat.factorial r : ℝ)⁻¹ *
          ∏ j ∈ Finset.range r, (1 - ((t + j : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (t + r + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    have hdesc : (Nat.choose (n - t) r : ℝ) =
        (Nat.factorial r : ℝ)⁻¹ * ((n - t).descFactorial r : ℝ) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (n - t) r
      have hR : ((n - t).descFactorial r : ℝ) =
          (Nat.factorial r : ℝ) * (Nat.choose (n - t) r : ℝ) := by exact_mod_cast h
      rw [hR, inv_mul_cancel_left₀ hfac]
    rw [hdesc, mul_div_assoc]
    congr 1
    have hprod : ((n - t).descFactorial r : ℝ) =
        ∏ j ∈ Finset.range r, ((n : ℝ) - ((t + j : ℕ) : ℝ)) := by
      have hnt : t + r ≤ n := by omega
      clear hdesc hfac hn0 hn
      induction r with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih (by omega)]
        rw [Nat.cast_sub (by omega : k ≤ n - t), Nat.cast_sub (by omega : t ≤ n), Nat.cast_add]
        ring
    rw [hprod]
    have hpow : (n : ℝ) ^ r = ∏ _j ∈ Finset.range r, (n : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sub_div, div_self hn0]
  have hlim : Tendsto (fun n : ℕ ↦ (Nat.factorial r : ℝ)⁻¹ *
      ∏ j ∈ Finset.range r, (1 - ((t + j : ℕ) : ℝ) / (n : ℝ))) atTop
      (𝓝 ((Nat.factorial r : ℝ)⁻¹ * ∏ _j ∈ Finset.range r, (1 : ℝ))) := by
    refine tendsto_const_nhds.mul ?_
    exact tendsto_finsetProd (Finset.range r) fun j _ ↦
      tendsto_one_sub_const_div_nat ((t + j : ℕ) : ℝ)
  simp only [Finset.prod_const_one, mul_one] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- For fixed `t, r, s : ℕ` with `r < s`, `C(n - t, r) / n^s → 0` as `n → ∞`. -/
theorem tendsto_choose_sub_div_pow_of_lt (t : ℕ) {r s : ℕ} (hrs : r < s) :
    Tendsto (fun n : ℕ ↦ (Nat.choose (n - t) r : ℝ) / (n : ℝ) ^ s) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (Nat.choose (n - t) r : ℝ) / (n : ℝ) ^ s =
        ((Nat.choose (n - t) r : ℝ) / (n : ℝ) ^ r) * ((n : ℝ) ^ (s - r))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hpow : (n : ℝ) ^ s = (n : ℝ) ^ r * (n : ℝ) ^ (s - r) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hrs)]
    rw [hpow, div_mul_eq_div_div, div_eq_mul_inv]
  have hlim := (tendsto_choose_sub_div_pow t r).mul (tendsto_nat_pow_inv_real (k :=
    s - r) (by omega))
  rw [mul_zero] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Large-`n` asymptotics of `ḡ_q` (Section 4.5, line 482) -/

/-- Large-`n` limit of `ḡ_q(n, t) / (2 n^{q-1})` for `1 ≤ q` (Section 4.5, line 482):
`ḡ_q(n, t) / (2 n^{q-1}) → 2 t / (q - 1)!`. -/
theorem tendsto_gBar_div {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    Tendsto (fun n : ℕ ↦ gBar n q t / (2 * (n : ℝ) ^ (q - 1))) atTop
      (𝓝 (2 * (t : ℝ) / (Nat.factorial (q - 1) : ℝ))) := by
  have hrew : ∀ n : ℕ, gBar n q t / (2 * (n : ℝ) ^ (q - 1)) =
      2 * ∑ k ∈ (Finset.range (q + 1)).filter Odd,
        (Nat.choose t k : ℝ) * ((Nat.choose (n - t) (q - k) : ℝ) / (n : ℝ) ^ (q - 1)) := by
    intro n
    rw [gBar_eq_sum]
    have hdiv : ∀ x : ℝ, 4 * x / (2 * (n : ℝ) ^ (q - 1)) = 2 * (x / (n : ℝ) ^ (q - 1)) := by
      intro x; ring
    rw [hdiv, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, mul_div_assoc]
  simp_rw [hrew]
  have h1mem : 1 ∈ (Finset.range (q + 1)).filter Odd := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, odd_one⟩
  have hterm : ∀ k ∈ (Finset.range (q + 1)).filter Odd,
      Tendsto (fun n : ℕ ↦ (Nat.choose t k : ℝ) *
        ((Nat.choose (n - t) (q - k) : ℝ) / (n : ℝ) ^ (q - 1))) atTop
        (𝓝 (if k = 1 then (t : ℝ) * (Nat.factorial (q - 1) : ℝ)⁻¹ else 0)) := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte, Nat.choose_one_right]
      exact tendsto_const_nhds.mul (tendsto_choose_sub_div_pow t (q - 1))
    · simp only [hk1, ↓reduceIte]
      have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have hodd : Odd k := (Finset.mem_filter.mp hk).2
      have hk3 : 3 ≤ k := by
        rcases hodd with ⟨m, rfl⟩
        omega
      have hlt : q - k < q - 1 := by omega
      simpa using tendsto_const_nhds.mul (tendsto_choose_sub_div_pow_of_lt t hlt)
  have hsum := tendsto_finsetSum ((Finset.range (q + 1)).filter Odd) hterm
  have hval : ∑ k ∈ (Finset.range (q + 1)).filter Odd,
      (if k = 1 then (t : ℝ) * (Nat.factorial (q - 1) : ℝ)⁻¹ else 0) =
      (t : ℝ) * (Nat.factorial (q - 1) : ℝ)⁻¹ := by
    simp [h1mem]
  rw [hval] at hsum
  have hfinal := tendsto_const_nhds (x := (2 : ℝ)).mul hsum
  simpa only [div_eq_mul_inv, mul_assoc] using hfinal

/-- Large-`n` limit of the Gaussian exponential factor in `T^{a,b}_ξ(n)`. -/
theorem tendsto_exp_gBar (d : ℕ) (σ : ℕ → ℝ) (γ : ℝ) (t : ℕ) :
    Tendsto (fun n : ℕ ↦ Complex.exp (-∑ q' ∈ Finset.Icc 1 d,
      (((γ ^ 2 * gBar n q' t * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ)))) atTop
      (𝓝 (Complex.exp ((-2 * (t : ℝ) * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ))) := by
  have hreal : Tendsto (fun n : ℕ ↦ -∑ q' ∈ Finset.Icc 1 d,
      γ ^ 2 * gBar n q' t * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1)))) atTop
      (𝓝 (-2 * (t : ℝ) * γ ^ 2 * mixtureDerivOne d σ)) := by
    have hterm : ∀ q' ∈ Finset.Icc 1 d,
        Tendsto (fun n : ℕ ↦ γ ^ 2 * gBar n q' t * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1)))) atTop
          (𝓝 (2 * (t : ℝ) * γ ^ 2 * ((σ q') ^ 2 / (Nat.factorial (q' - 1) : ℝ)))) := by
      intro q' hq'
      have hq1 : 1 ≤ q' := (Finset.mem_Icc.mp hq').1
      have hrew : ∀ n : ℕ,
          γ ^ 2 * gBar n q' t * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) =
            (γ ^ 2 * (σ q') ^ 2) * (gBar n q' t / (2 * (n : ℝ) ^ (q' - 1))) := by
        intro n; ring
      simp_rw [hrew]
      have hlim := tendsto_const_nhds (x := γ ^ 2 * (σ q') ^ 2).mul (tendsto_gBar_div hq1 t)
      convert hlim using 2
      ring
    have hsum := (tendsto_finsetSum (Finset.Icc 1 d) hterm).neg
    have hval : -(∑ q' ∈ Finset.Icc 1 d,
        2 * (t : ℝ) * γ ^ 2 * ((σ q') ^ 2 / (Nat.factorial (q' - 1) : ℝ))) =
        -2 * (t : ℝ) * γ ^ 2 * mixtureDerivOne d σ := by
      rw [mixtureDerivOne_eq_sum, ← Finset.mul_sum]; ring
    rwa [hval] at hsum
  have hC : Tendsto (fun n : ℕ ↦
      ((-∑ q' ∈ Finset.Icc 1 d,
        γ ^ 2 * gBar n q' t * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ)) atTop
      (𝓝 ((-2 * (t : ℝ) * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hC
  simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_sum] using hexp

/-! ### Large-`n` asymptotics of `B^b_{n,t}` (Section 4.5, Eq. `eq:Bt`) -/

private lemma tendsto_sub_div_nat_complex (t : ℕ) :
    Tendsto (fun n : ℕ ↦ (((n - t : ℕ) : ℂ) / (n : ℂ))) atTop (𝓝 1) := by
  have hR : Tendsto (fun n : ℕ ↦ ((n - t : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((n - t : ℕ) : ℝ) / (n : ℝ) = 1 - (t : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (t + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : t ≤ n), sub_div, div_self hn0]
    exact (tendsto_one_sub_const_div_nat (t : ℝ)).congr' (hev.mono fun _ h ↦ h.symm)
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one] using hC

private lemma tendsto_nat_pow_inv_complex {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (((n : ℂ) ^ k)⁻¹)) atTop (𝓝 0) := by
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_nat_pow_inv_real hk)
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_zero] using hC

private lemma tendsto_poly_eval_sub_div_pow_zero (p : Polynomial ℤ) (t : ℕ) {b : ℕ}
    (hdeg : p.natDegree < b) :
    Tendsto (fun n : ℕ ↦ ((p.eval ((n - t : ℕ) : ℤ) : ℤ) : ℂ) / (n : ℂ) ^ b) atTop (𝓝 0) := by
  have hrew : ∀ n : ℕ,
      ((p.eval ((n - t : ℕ) : ℤ) : ℤ) : ℂ) / (n : ℂ) ^ b =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          ((p.coeff i : ℤ) : ℂ) * ((((n - t : ℕ) : ℂ) ^ i) / (n : ℂ) ^ b) := by
    intro n
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hrew]
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i : ℤ) : ℂ) * ((((n - t : ℕ) : ℂ) ^ i) / (n : ℂ) ^ b)) atTop
      (𝓝 (∑ _i ∈ Finset.range (p.natDegree + 1), (0 : ℂ))) := by
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hib : i < b := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
    have hev : ∀ᶠ n : ℕ in atTop,
        ((p.coeff i : ℤ) : ℂ) * ((((n - t : ℕ) : ℂ) ^ i) / (n : ℂ) ^ b) =
          ((p.coeff i : ℤ) : ℂ) * ((((n - t : ℕ) : ℂ) / (n : ℂ)) ^ i *
            (((n : ℂ) ^ (b - i))⁻¹)) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hpow : (n : ℂ) ^ b = (n : ℂ) ^ i * (n : ℂ) ^ (b - i) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hib)]
      rw [hpow, div_pow]
      ring
    have hlim : Tendsto (fun n : ℕ ↦ ((p.coeff i : ℤ) : ℂ) *
        ((((n - t : ℕ) : ℂ) / (n : ℂ)) ^ i * (((n : ℂ) ^ (b - i))⁻¹))) atTop
        (𝓝 (((p.coeff i : ℤ) : ℂ) * ((1 : ℂ) ^ i * 0))) :=
      tendsto_const_nhds.mul
        (((tendsto_sub_div_nat_complex t).pow i).mul (tendsto_nat_pow_inv_complex (by omega)))
    simp only [one_pow, mul_zero] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  simpa using hsum

private lemma tendsto_descPochhammer_sub_div_pow (t b : ℕ) :
    Tendsto (fun n : ℕ ↦
      (((descPochhammer ℤ b).eval ((n - t : ℕ) : ℤ) : ℤ) : ℂ) / (n : ℂ) ^ b) atTop (𝓝 1) := by
  have hR : Tendsto (fun n : ℕ ↦ ((Nat.factorial b : ℝ) *
      ((Nat.choose (n - t) b : ℝ) / (n : ℝ) ^ b))) atTop (𝓝 1) := by
    have hfac : (Nat.factorial b : ℝ) ≠ 0 := by positivity
    have hlim := tendsto_const_nhds (x := (Nat.factorial b : ℝ)).mul
      (tendsto_choose_sub_div_pow t b)
    rwa [mul_inv_cancel₀ hfac] at hlim
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  rw [Complex.ofReal_one] at hC
  refine hC.congr' ?_
  filter_upwards [eventually_ge_atTop (t + b)] with n _
  dsimp only [Function.comp_def]
  have hpoch : (descPochhammer ℤ b).eval ((n - t : ℕ) : ℤ) =
      (((n - t).descFactorial b : ℕ) : ℤ) := by
    simpa using descPochhammer_eval_eq_descFactorial (R := ℤ) (n - t) b
  rw [hpoch, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

/-- Large-`n` limit of `B^b_{n,t} / n^b` (Section 4.5, Eq. `eq:Bt`, line 452):
`B^b_{n,t} / n^b → cos^b(2β)`. -/
theorem tendsto_sketchTermB_div_pow (β : ℝ) (b t : ℕ) :
    Tendsto (fun n : ℕ ↦ sketchTermB β n b t / (n : ℂ) ^ b) atTop
      (𝓝 ((Real.cos (2 * β) : ℂ) ^ b)) := by
  have hrew : ∀ n : ℕ, sketchTermB β n b t / (n : ℂ) ^ b =
      ∑ j ∈ Finset.range (b + 1),
        ((((uvPoly b j).eval ((n - t : ℕ) : ℤ) : ℤ) : ℂ) / (n : ℂ) ^ b) *
          ((Real.cos (2 * β) : ℂ)) ^ j := by
    intro n
    rw [sketchTermB_eq_uvPoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hrew]
  have hterm : ∀ j ∈ Finset.range (b + 1),
      Tendsto (fun n : ℕ ↦
        ((((uvPoly b j).eval ((n - t : ℕ) : ℤ) : ℤ) : ℂ) / (n : ℂ) ^ b) *
          ((Real.cos (2 * β) : ℂ)) ^ j) atTop
        (𝓝 (if j = b then ((Real.cos (2 * β) : ℂ)) ^ b else 0)) := by
    intro j hj
    by_cases hjb : j = b
    · subst hjb
      simp only [↓reduceIte, uvPoly_diag]
      simpa using (tendsto_descPochhammer_sub_div_pow t j).mul
        (tendsto_const_nhds (x := ((Real.cos (2 * β) : ℂ)) ^ j))
    · simp only [hjb, ↓reduceIte]
      have hlt : j < b := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        omega
      have hdeg : (uvPoly b j).natDegree < b := by
        have := two_mul_natDegree_uvPoly_le b j
        omega
      simpa using (tendsto_poly_eval_sub_div_pow_zero (uvPoly b j) t hdeg).mul
        (tendsto_const_nhds (x := ((Real.cos (2 * β) : ℂ)) ^ j))
  have hsum := tendsto_finsetSum (Finset.range (b + 1)) hterm
  have hval : ∑ j ∈ Finset.range (b + 1),
      (if j = b then ((Real.cos (2 * β) : ℂ)) ^ b else 0) =
      ((Real.cos (2 * β) : ℂ)) ^ b := by
    simp [Finset.mem_range.mpr (Nat.lt_succ_self b)]
  rwa [hval] at hsum

/-! ### Large-`n` limit of `T^{a,b}_ξ(n)` (Section 4.5, Eq. `eq:Tab-final`) -/

/-- Exact asymptotic limit of `T^{a,b}_ξ(n)` as `n → ∞` (Section 4.5, Eq. `eq:Tab-final`,
lines 486–490). -/
noncomputable def sketchSumTLimit (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) (a b ξ : ℕ) : ℂ :=
  if a + b = ξ then
    (-Complex.I) ^ a *
      Complex.exp ((-2 * (a : ℝ) * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ) *
      ((Real.sin (2 * β) : ℂ)) ^ a * ((Real.cos (2 * β) : ℂ)) ^ b
  else 0

/-- Evaluation of `sketchSumTLimit` when `a + b = ξ`. -/
theorem sketchSumTLimit_of_eq (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) {a b ξ : ℕ} (h : a + b = ξ) :
    sketchSumTLimit d σ β γ a b ξ =
      (-Complex.I) ^ a *
        Complex.exp ((-2 * (a : ℝ) * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ) *
        ((Real.sin (2 * β) : ℂ)) ^ a * ((Real.cos (2 * β) : ℂ)) ^ b := by
  simp [sketchSumTLimit, h]

/-- Evaluation of `sketchSumTLimit` when `a + b ≠ ξ`. -/
theorem sketchSumTLimit_of_ne (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) {a b ξ : ℕ} (h : a + b ≠ ξ) :
    sketchSumTLimit d σ β γ a b ξ = 0 := by
  simp [sketchSumTLimit, h]

/-- Large-`n` limit of `T^{a,b}_ξ(n)` for all `a + b ≤ ξ` (Section 4.5, Eqs. `eq:Tab` and
`eq:Tab-final`, lines 471–491). -/
theorem tendsto_sketchSumT (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) {a b ξ : ℕ} (hξ : a + b ≤ ξ) :
    Tendsto (fun n : ℕ ↦ sketchSumT d σ β γ a b ξ n) atTop
      (𝓝 (sketchSumTLimit d σ β γ a b ξ)) := by
  -- For `n ≥ a`, the `t`-sum in `sketchSumT_eq_sum_AB` truncates to `t ∈ Finset.range (a + 1)`
  have hev : ∀ᶠ n : ℕ in atTop,
      sketchSumT d σ β γ a b ξ n =
        ∑ t ∈ Finset.range (a + 1),
          (((Nat.choose n t : ℕ) : ℂ) / (n : ℂ) ^ t) *
            Complex.exp (-∑ q' ∈ Finset.Icc 1 d,
              (((γ ^ 2 * gBar n q' t * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ))) *
            sketchTermA β a t *
            (sketchTermB β n b t / (n : ℂ) ^ b) *
            (((n : ℂ) ^ (ξ - (t + b)))⁻¹) := by
    filter_upwards [eventually_ge_atTop (a + 1)] with n hn
    rw [sketchSumT_eq_sum_AB]
    have hsub : Finset.range (a + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hta : t ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hn0 : (n : ℂ) ≠ 0 := by
        have : (0 : ℕ) < n := by omega
        exact_mod_cast this.ne'
      have hpow : (n : ℂ) ^ ξ = (n : ℂ) ^ t * (n : ℂ) ^ b * (n : ℂ) ^ (ξ - (t + b)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le (by omega : t + b ≤ ξ)]
      have hcast : (((n : ℝ) ^ ξ)⁻¹ : ℂ) = ((n : ℂ) ^ ξ)⁻¹ := by push_cast; rfl
      rw [hcast, hpow]
      field_simp [hn0]
    · intro t _ ht
      have hgt : a < t := by
        rw [Finset.mem_range] at ht
        omega
      rw [sketchTermA_eq_zero_of_lt β hgt, mul_zero, zero_mul]
  -- Compute the limit of each fixed `t ∈ Finset.range (a + 1)`
  have hterm : ∀ t ∈ Finset.range (a + 1),
      Tendsto (fun n : ℕ ↦
        (((Nat.choose n t : ℕ) : ℂ) / (n : ℂ) ^ t) *
          Complex.exp (-∑ q' ∈ Finset.Icc 1 d,
            (((γ ^ 2 * gBar n q' t * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ))) *
          sketchTermA β a t *
          (sketchTermB β n b t / (n : ℂ) ^ b) *
          (((n : ℂ) ^ (ξ - (t + b)))⁻¹)) atTop
        (𝓝 (if t = a then sketchSumTLimit d σ β γ a b ξ else 0)) := by
    intro t ht
    have hta : t ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hchooseC : Tendsto (fun n : ℕ ↦ ((Nat.choose n t : ℕ) : ℂ) / (n : ℂ) ^ t) atTop
        (𝓝 ((Nat.factorial t : ℂ)⁻¹)) := by
      have hR := tendsto_choose_sub_div_pow 0 t
      simp only [Nat.sub_zero] at hR
      have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hR
      simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_pow, Complex.ofReal_inv] using hC
    have hprod4 :=
      (((hchooseC.mul (tendsto_exp_gBar d σ γ t)).mul
          (tendsto_const_nhds (x := sketchTermA β a t))).mul
        (tendsto_sketchTermB_div_pow β b t))
    by_cases htEq : t = a
    · subst htEq
      simp only [↓reduceIte]
      by_cases hsum : t + b = ξ
      · have hsub0 : ξ - (t + b) = 0 := by omega
        have hlim := hprod4.mul (tendsto_const_nhds (x := (1 : ℂ)))
        have heq_fn : ∀ n : ℕ,
            (((Nat.choose n t : ℕ) : ℂ) / (n : ℂ) ^ t) *
              Complex.exp (-∑ q' ∈ Finset.Icc 1 d,
                (((γ ^ 2 * gBar n q' t *
                  ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ))) *
              sketchTermA β t t *
              (sketchTermB β n b t / (n : ℂ) ^ b) *
              (((n : ℂ) ^ (ξ - (t + b)))⁻¹) =
            (((Nat.choose n t : ℕ) : ℂ) / (n : ℂ) ^ t) *
              Complex.exp (-∑ q' ∈ Finset.Icc 1 d,
                (((γ ^ 2 * gBar n q' t *
                  ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ))) *
              sketchTermA β t t *
              (sketchTermB β n b t / (n : ℂ) ^ b) * 1 := by
          intro n; rw [hsub0, pow_zero, inv_one]
        simp_rw [heq_fn]
        have hEq : (Nat.factorial t : ℂ)⁻¹ *
            Complex.exp ((-2 * (t : ℝ) * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ) *
            sketchTermA β t t * (Real.cos (2 * β) : ℂ) ^ b * 1 =
            sketchSumTLimit d σ β γ t b ξ := by
          rw [sketchSumTLimit_of_eq d σ β γ hsum, sketchTermA_self]
          have hfac : (Nat.factorial t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
          field_simp [hfac]
        rwa [hEq] at hlim
      · have hsubpos : 1 ≤ ξ - (t + b) := by omega
        have hlim := hprod4.mul (tendsto_nat_pow_inv_complex hsubpos)
        rw [mul_zero, ← sketchSumTLimit_of_ne d σ β γ hsum] at hlim
        exact hlim
    · simp only [htEq, ↓reduceIte]
      have hsubpos : 1 ≤ ξ - (t + b) := by omega
      have hlim := hprod4.mul (tendsto_nat_pow_inv_complex hsubpos)
      rwa [mul_zero] at hlim
  have hsum := tendsto_finsetSum (Finset.range (a + 1)) hterm
  have hval : ∑ t ∈ Finset.range (a + 1),
      (if t = a then sketchSumTLimit d σ β γ a b ξ else 0) =
      sketchSumTLimit d σ β γ a b ξ := by
    simp [Finset.mem_range.mpr (Nat.lt_succ_self a)]
  rw [hval] at hsum
  exact hsum.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Multiplicativity of `sketchSumTLimit` (Section 4.9, line 548) -/

/-- Multiplicativity of `sketchSumTLimit` for pairs of indices with `a₁ + b₁ ≤ ξ₁`,
`a₂ + b₂ ≤ ξ₂`. -/
theorem sketchSumTLimit_mul (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ)
    {a₁ b₁ ξ₁ a₂ b₂ ξ₂ : ℕ} (h₁ : a₁ + b₁ ≤ ξ₁) (h₂ : a₂ + b₂ ≤ ξ₂) :
    sketchSumTLimit d σ β γ (a₁ + a₂) (b₁ + b₂) (ξ₁ + ξ₂) =
      sketchSumTLimit d σ β γ a₁ b₁ ξ₁ * sketchSumTLimit d σ β γ a₂ b₂ ξ₂ := by
  by_cases heq1 : a₁ + b₁ = ξ₁
  · by_cases heq2 : a₂ + b₂ = ξ₂
    · have hsum : (a₁ + a₂) + (b₁ + b₂) = ξ₁ + ξ₂ := by omega
      rw [sketchSumTLimit_of_eq _ _ _ _ hsum, sketchSumTLimit_of_eq _ _ _ _ heq1,
        sketchSumTLimit_of_eq _ _ _ _ heq2]
      have hexp : (((-2 * ((a₁ + a₂ : ℕ) : ℝ) * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ)) =
          ((-2 * (a₁ : ℝ) * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ) +
            ((-2 * (a₂ : ℝ) * γ ^ 2 * mixtureDerivOne d σ : ℝ) : ℂ) := by
        push_cast; ring
      rw [pow_add, pow_add, pow_add, hexp, Complex.exp_add]
      ring
    · have hne : (a₁ + a₂) + (b₁ + b₂) ≠ ξ₁ + ξ₂ := by omega
      rw [sketchSumTLimit_of_ne _ _ _ _ hne, sketchSumTLimit_of_ne _ _ _ _ heq2, mul_zero]
  · have hne : (a₁ + a₂) + (b₁ + b₂) ≠ ξ₁ + ξ₂ := by omega
    rw [sketchSumTLimit_of_ne _ _ _ _ hne, sketchSumTLimit_of_ne _ _ _ _ heq1, zero_mul]

/-- Multiplicativity of `sketchSumTLimit` over any finite index set `s` (Section 4.9, line 548). -/
theorem sketchSumTLimit_sum {ι : Type*} (s : Finset ι) (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ)
    (a b ξ : ι → ℕ) (hξ : ∀ i ∈ s, a i + b i ≤ ξ i) :
    sketchSumTLimit d σ β γ (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, ξ i) =
      ∏ i ∈ s, sketchSumTLimit d σ β γ (a i) (b i) (ξ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [sketchSumTLimit_of_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hi_le : a i + b i ≤ ξ i := hξ i (Finset.mem_insert_self i s)
    have hs_le : ∀ j ∈ s, a j + b j ≤ ξ j := fun j hj ↦ hξ j (Finset.mem_insert_of_mem hj)
    have hsum_le : (∑ j ∈ s, a j) + (∑ j ∈ s, b j) ≤ ∑ j ∈ s, ξ j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hs_le
    rw [sketchSumTLimit_mul d σ β γ hi_le hsum_le, ih hs_le]

end Papers.arxiv_2102_12043
