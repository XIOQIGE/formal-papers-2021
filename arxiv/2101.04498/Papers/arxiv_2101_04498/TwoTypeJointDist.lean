module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04498.TwoTypePDEBridge

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Exact Joint Distribution $P_{m,n}(t)$ for the Two-Type Immortal Branching Process

Formalizes the exact joint probability distribution $P_{m,n}(t)$ (`main.tex:682-701`) for the
symmetric two-type immortal branching process ($r = 1/4$, $\gamma = 1$, $\beta > 0$) of Krapivsky
and Redner (`arXiv:2101.04498`), its initial and boundary specializations, its two-variable
generating function expansion (`hasSum_twoTypeSpecialProb_mul_pow`,
`twoTypeGenFun_twoTypeSpecialProb`), and shared 1D/2D power-series coefficient uniqueness and
summability helpers, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### 1. Exact Joint Probability Distribution $P_{m,n}(t)$ for $r = 1/4, \gamma = 1$ -/

/-- Exact joint probability distribution $P_{m,n}(t)$ for the two-type immortal branching process
at $r = 1/4$ and $\gamma = 1$:
$$P_{m,n}(t) = \frac{e^{\beta(1 - e^{-t})}}{(1 + t/2)^{4\beta}}
  \sum_{k = 0}^n \frac{[-\beta(1 - e^{-t})]^k}{k!}
  \frac{\Gamma(m + n - k + 4\beta)}{\Gamma(4\beta)\,\Gamma(m + 1)\,\Gamma(n - k + 1)}
  \left(\frac{t/4}{1 + t/2}\right)^{m + n - k}.$$ -/
noncomputable def twoTypeSpecialProb (β : ℝ) (m n : ℕ) (t : ℝ) : ℝ :=
  (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)) *
    ∑ k ∈ Finset.range (n + 1),
      ((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ)) *
        (Real.Gamma ((m + (n - k) : ℕ) + 4 * β) /
          (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1) *
            Real.Gamma (((n - k : ℕ) : ℝ) + 1))) *
        ((t / 4) / (1 + t / 2)) ^ (m + (n - k))

/-- Explicit formula lemma for `twoTypeSpecialProb`. -/
theorem twoTypeSpecialProb_def (β : ℝ) (m n : ℕ) (t : ℝ) :
    twoTypeSpecialProb β m n t =
      (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)) *
        ∑ k ∈ Finset.range (n + 1),
          ((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ)) *
            (Real.Gamma ((m + (n - k) : ℕ) + 4 * β) /
              (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1) *
                Real.Gamma (((n - k : ℕ) : ℝ) + 1))) *
            ((t / 4) / (1 + t / 2)) ^ (m + (n - k)) := by
  rfl

/-- Initial condition $P_{m,n}(0) = \delta_{m,0}\,\delta_{n,0}$ for `twoTypeSpecialProb β`
when $\beta > 0$. -/
theorem twoTypeSpecialProb_zero_time {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    twoTypeSpecialProb β m n 0 = if m = 0 ∧ n = 0 then 1 else 0 := by
  have hΓ : Real.Gamma (4 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rcases m with _ | m' <;> rcases n with _ | n'
  · simp [twoTypeSpecialProb, Real.Gamma_one, hΓ]
  · simp only [twoTypeSpecialProb, neg_zero, Real.exp_zero, sub_self, mul_zero, zero_div,
      add_zero, Real.one_rpow, div_one, zero_add, one_mul]
    rw [Finset.sum_eq_zero]
    · simp
    · intro k hk
      rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · simp [hk0]
  · simp [twoTypeSpecialProb, Nat.add_eq_zero_iff]
  · simp [twoTypeSpecialProb, Nat.add_eq_zero_iff]

/-- Evaluation at $m = n = 0$: $P_{0,0}(t)$ reduces to `twoTypeEmptyProb β t` (`\eqref{P00}`). -/
theorem twoTypeSpecialProb_zero_zero {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    twoTypeSpecialProb β 0 0 t = twoTypeEmptyProb β t := by
  have hΓ : Real.Gamma (4 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [twoTypeEmptyProb_def]
  simp [twoTypeSpecialProb, Real.Gamma_one, hΓ]

/-- Evaluation at $n = 0$: $P_{m,0}(t)$ reduces to `twoTypeProgenitorOnlyProb β m t`
(`\eqref{Pm0-special}`). -/
theorem twoTypeSpecialProb_zero_right {β : ℝ} (m : ℕ) (t : ℝ) :
    twoTypeSpecialProb β m 0 t = twoTypeProgenitorOnlyProb β m t := by
  rw [twoTypeProgenitorOnlyProb_def]
  simp [twoTypeSpecialProb, Real.Gamma_one]
  ring

/-- Product summability from linear-times-geometric bounds on `ℕ × ℕ`. -/
lemma summable_prod_of_bound (f : ℕ → ℕ → ℝ) {a b C : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hf : ∀ m n : ℕ, |f m n| ≤ C * ((m : ℝ) + (n : ℝ) + 1) * a ^ m * b ^ n) :
    Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
  have ha_norm : ‖a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ha]; exact ha1
  have hb_norm : ‖b‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hb]; exact hb1
  have hA0 : Summable (fun m : ℕ ↦ a ^ m) := summable_geometric_of_lt_one ha ha1
  have hA1 : Summable (fun m : ℕ ↦ (m : ℝ) * a ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 ha_norm
  have hB0 : Summable (fun n : ℕ ↦ b ^ n) := summable_geometric_of_lt_one hb hb1
  have hB1 : Summable (fun n : ℕ ↦ (n : ℝ) * b ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hb_norm
  have h1 : Summable (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) * a ^ p.1) * b ^ p.2) :=
    Summable.mul_of_nonneg hA1 hB0 (fun m ↦ by positivity) (fun n ↦ by positivity)
  have h2 : Summable (fun p : ℕ × ℕ ↦ a ^ p.1 * ((p.2 : ℝ) * b ^ p.2)) :=
    Summable.mul_of_nonneg hA0 hB1 (fun m ↦ by positivity) (fun n ↦ by positivity)
  have h3 : Summable (fun p : ℕ × ℕ ↦ a ^ p.1 * b ^ p.2) :=
    Summable.mul_of_nonneg hA0 hB0 (fun m ↦ by positivity) (fun n ↦ by positivity)
  have hdom : Summable (fun p : ℕ × ℕ ↦
      C * (((p.1 : ℝ) * a ^ p.1) * b ^ p.2 + a ^ p.1 * ((p.2 : ℝ) * b ^ p.2) +
        a ^ p.1 * b ^ p.2)) :=
    ((h1.add h2).add h3).mul_left C
  refine Summable.of_norm_bounded hdom fun p ↦ ?_
  rw [Real.norm_eq_abs]
  refine (hf p.1 p.2).trans_eq ?_
  ring

private lemma ringChoose_add_one (a : ℝ) (j : ℕ) :
    Ring.choose (a + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) =
      ((a + (j : ℝ)) / ((j : ℝ) + 1)) * Ring.choose (a + (j : ℝ) - 1) j := by
  have h1 := @BinomialRing.factorial_nsmul_multichoose ℝ _ inferInstance _ a (j + 1)
  have h0 := @BinomialRing.factorial_nsmul_multichoose ℝ _ inferInstance _ a j
  have hm1 : Ring.choose (a + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) = Ring.multichoose a (j + 1) := by
    rw [Ring.choose]; congr 1; push_cast; ring
  have hm0 : Ring.choose (a + (j : ℝ) - 1) j = Ring.multichoose a j := by
    rw [Ring.choose]; congr 1; ring
  rw [hm1, hm0]
  have hasc : (ascPochhammer ℕ (j + 1)).smeval a =
      (ascPochhammer ℕ j).smeval a * (a + (j : ℝ)) := by
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]
  rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h1
  rw [nsmul_eq_mul] at h0
  change ((j : ℝ) + 1) * (j.factorial : ℝ) * Ring.multichoose a (j + 1) =
    (ascPochhammer ℕ (j + 1)).smeval a at h1
  change (j.factorial : ℝ) * Ring.multichoose a j = (ascPochhammer ℕ j).smeval a at h0
  rw [hasc, ← h0] at h1
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  calc Ring.multichoose a (j + 1)
      = (((j : ℝ) + 1) * (j.factorial : ℝ)) * Ring.multichoose a (j + 1) /
          (((j : ℝ) + 1) * (j.factorial : ℝ)) := by field_simp
    _ = ((j.factorial : ℝ) * Ring.multichoose a j * (a + (j : ℝ))) /
          (((j : ℝ) + 1) * (j.factorial : ℝ)) := by rw [h1]
    _ = ((a + (j : ℝ)) / ((j : ℝ) + 1)) * Ring.multichoose a j := by
        field_simp

private lemma ringChoose_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ Ring.choose (a + (n : ℝ) - 1) n := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [ringChoose_add_one a j]
    positivity

/-- Rewrites the two-type Gamma ratio as a generalized binomial coefficient times `Nat.choose`. -/
lemma gammaRatio_eq_ringChoose {β : ℝ} (hβ : 0 < β) (m k : ℕ) :
    Real.Gamma ((m + k : ℕ) + 4 * β) /
        (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) =
      Ring.choose (4 * β + ((m + k : ℕ) : ℝ) - 1) (m + k) *
        (((m + k).choose m : ℕ) : ℝ) := by
  have hΓ_mk : Real.Gamma (((m + k : ℕ) : ℝ) + 4 * β) /
      (Real.Gamma (((m + k + 1 : ℕ) : ℝ)) * Real.Gamma (4 * β)) =
      Ring.choose (4 * β + ((m + k : ℕ) : ℝ) - 1) (m + k) := by
    induction (m + k) with
    | zero =>
      have hΓ : Real.Gamma (4 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      simp [Real.Gamma_one, hΓ]
    | succ j ih =>
      have hstep1 : (((j + 1 : ℕ) : ℝ) + 4 * β) = ((j : ℝ) + 4 * β) + 1 := by push_cast; ring
      have hstep2 : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hstep1, hstep2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
      have hΓ1 : Real.Gamma ((j + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hΓ4 : Real.Gamma (4 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hdiv : ((j : ℝ) + 4 * β) * Real.Gamma ((j : ℝ) + 4 * β) /
          (((j + 1 : ℕ) : ℝ) * Real.Gamma ((j + 1 : ℕ) : ℝ) * Real.Gamma (4 * β)) =
          ((4 * β + (j : ℝ)) / ((j : ℝ) + 1)) *
            (Real.Gamma ((j : ℝ) + 4 * β) /
              (Real.Gamma ((j + 1 : ℕ) : ℝ) * Real.Gamma (4 * β))) := by
        push_cast
        field_simp
        ring
      rw [hdiv, ih]
      exact (ringChoose_add_one (4 * β) j).symm
  have hfac_m : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial m
  have hfac_k : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  have hfac_mk : Real.Gamma (((m + k + 1 : ℕ) : ℝ)) = ((m + k).factorial : ℝ) := by
    rw [show ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (m + k)
  rw [← hΓ_mk, hfac_m, hfac_k, hfac_mk]
  have hchoose : (((m + k).choose m : ℕ) : ℝ) =
      ((m + k).factorial : ℝ) / ((m.factorial : ℝ) * (k.factorial : ℝ)) := by
    have hch := Nat.choose_eq_factorial_div_factorial (Nat.le_add_right m k)
    have hdvd : m.factorial * (m + k - m).factorial ∣ (m + k).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right m k)
    rw [Nat.add_sub_cancel_left] at hch hdvd
    rw [hch, Nat.cast_div hdvd (by positivity), Nat.cast_mul]
  rw [hchoose]
  have hΓ4 : Real.Gamma (4 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

private def doubleRangeEquiv : (j : ℕ) × Finset.range (j + 1) ≃ ℕ × ℕ where
  toFun := fun ⟨j, m⟩ ↦ (m.1, j - m.1)
  invFun := fun ⟨m, k⟩ ↦
    ⟨m + k, ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m k))⟩⟩
  left_inv := by
    rintro ⟨j, ⟨m, hm⟩⟩
    have hmj : m + (j - m) = j :=
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    exact Sigma.subtype_ext hmj rfl
  right_inv := by
    rintro ⟨m, k⟩
    exact Prod.ext rfl (Nat.add_sub_cancel_left m k)

private lemma summable_of_double_range_nonneg {f : ℕ → ℕ → ℝ} (hf : ∀ m k : ℕ, 0 ≤ f m k)
    {s : ℝ} (hsum : HasSum (fun j : ℕ ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m)) s) :
    Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
  rw [← doubleRangeEquiv.summable_iff]
  refine (summable_sigma_of_nonneg (fun q : (j : ℕ) × Finset.range (j + 1) ↦
    hf q.2.1 (q.1 - q.2.1))).mpr ⟨fun j ↦ ?_, ?_⟩
  · exact (hasSum_fintype (fun c : Finset.range (j + 1) ↦ f c.1 (j - c.1))).summable
  · have hcongr : (fun j : ℕ ↦ ∑' c : Finset.range (j + 1), f c.1 (j - c.1)) =
        fun j : ℕ ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m) := by
      ext j
      rw [tsum_fintype, Finset.sum_coe_sort (Finset.range (j + 1)) (fun m ↦ f m (j - m))]
    rw [hcongr]
    exact hsum.summable

private lemma hasSum_of_double_range {f : ℕ → ℕ → ℝ} {s : ℝ}
    (hsum : HasSum (fun j : ℕ ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m)) s)
    (habs : Summable (fun p : ℕ × ℕ ↦ |f p.1 p.2|)) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2) s := by
  have hprod_summ : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) :=
    Summable.of_norm_bounded habs fun p ↦ le_rfl
  have hsig_summ : Summable (fun q : (j : ℕ) × Finset.range (j + 1) ↦ f q.2.1 (q.1 - q.2.1)) :=
    (doubleRangeEquiv.summable_iff.mpr hprod_summ).congr fun _ ↦ rfl
  have hsig : HasSum (fun j : ℕ ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m))
      (∑' q : (j : ℕ) × Finset.range (j + 1), f q.2.1 (q.1 - q.2.1)) := by
    refine hsig_summ.hasSum.sigma fun j ↦ ?_
    have hfin := hasSum_fintype (fun c : Finset.range (j + 1) ↦ f c.1 (j - c.1))
    rwa [Finset.sum_coe_sort (Finset.range (j + 1)) (fun m ↦ f m (j - m))] at hfin
  have heq := hsig.unique hsum
  rw [← heq]
  exact (doubleRangeEquiv.hasSum_iff).mp hsig_summ.hasSum

/-- Two-variable Taylor coefficient of `(1 - (u + v))⁻¹ ^ a` at index `(m, k)`. -/
noncomputable def invPowCoeff (a : ℝ) (m k : ℕ) : ℝ :=
  Ring.choose (a + ((m + k : ℕ) : ℝ) - 1) (m + k) * (((m + k).choose m : ℕ) : ℝ)

/-- Explicit formula lemma for `invPowCoeff`. -/
theorem invPowCoeff_def (a : ℝ) (m k : ℕ) :
    invPowCoeff a m k =
      Ring.choose (a + ((m + k : ℕ) : ℝ) - 1) (m + k) * (((m + k).choose m : ℕ) : ℝ) := by
  rfl

/-- Nonnegativity of `invPowCoeff a m k` for `0 ≤ a`. -/
lemma invPowCoeff_nonneg {a : ℝ} (ha : 0 ≤ a) (m k : ℕ) : 0 ≤ invPowCoeff a m k :=
  mul_nonneg (ringChoose_nonneg_of_nonneg ha (m + k)) (Nat.cast_nonneg _)

private lemma hasSum_inv_one_sub_add_rpow_aux (a u v : ℝ) (huv : |u| + |v| < 1) :
    HasSum (fun j : ℕ ↦
      ∑ m ∈ Finset.range (j + 1), invPowCoeff a m (j - m) * u ^ m * v ^ (j - m))
      (1 / (1 - (u + v)) ^ a) := by
  have huv' : ‖u + v‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le u v).trans_lt huv
  have hfps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum
    (y := u + v) (by simpa [edist_dist] using huv')
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hfps
  refine hfps.congr_fun fun j ↦ ?_
  rw [add_pow u v j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmj : m + (j - m) = j :=
    Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  dsimp [invPowCoeff]
  rw [hmj]
  ring

private lemma summable_inv_one_sub_add_rpow_abs {a : ℝ} (ha : 0 ≤ a) {u v : ℝ}
    (huv : |u| + |v| < 1) :
    Summable (fun p : ℕ × ℕ ↦ |invPowCoeff a p.1 p.2 * u ^ p.1 * v ^ p.2|) := by
  have habs_uv : |(|u|)| + |(|v|)| < 1 := by simpa [abs_abs] using huv
  have h1d_abs := hasSum_inv_one_sub_add_rpow_aux a |u| |v| habs_uv
  have hpos_summ := summable_of_double_range_nonneg
    (f := fun m k : ℕ ↦ invPowCoeff a m k * |u| ^ m * |v| ^ k)
    (fun m k ↦ mul_nonneg (mul_nonneg (invPowCoeff_nonneg ha m k)
      (pow_nonneg (abs_nonneg u) m)) (pow_nonneg (abs_nonneg v) k))
    h1d_abs
  refine hpos_summ.congr fun p ↦ ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (invPowCoeff_nonneg ha p.1 p.2), abs_pow, abs_pow]

/-- Two-variable power-series expansion of `1 / (1 - (u + v)) ^ a` for `0 ≤ a` and
`|u| + |v| < 1`. -/
lemma hasSum_inv_one_sub_add_rpow {a : ℝ} (ha : 0 ≤ a) {u v : ℝ} (huv : |u| + |v| < 1) :
    HasSum (fun p : ℕ × ℕ ↦ invPowCoeff a p.1 p.2 * u ^ p.1 * v ^ p.2)
      (1 / (1 - (u + v)) ^ a) :=
  hasSum_of_double_range (f := fun m k : ℕ ↦ invPowCoeff a m k * u ^ m * v ^ k)
    (hasSum_inv_one_sub_add_rpow_aux a u v huv) (summable_inv_one_sub_add_rpow_abs ha huv)

private lemma hasSum_twoTypeSpecialProb_unscaled {β t x y : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (hxy : (t / 4) * (|x| + |y|) < 1 + t / 2) :
    HasSum (fun p : ℕ × ℕ ↦
        x ^ p.1 * y ^ p.2 *
          ∑ k ∈ Finset.range (p.2 + 1),
            ((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ)) *
              (Real.Gamma ((p.1 + (p.2 - k) : ℕ) + 4 * β) /
                (Real.Gamma (4 * β) * Real.Gamma ((p.1 : ℝ) + 1) *
                  Real.Gamma (((p.2 - k : ℕ) : ℝ) + 1))) *
              ((t / 4) / (1 + t / 2)) ^ (p.1 + (p.2 - k)))
      (Real.exp (-β * (1 - Real.exp (-t)) * y) /
        (1 - ((t / 4) / (1 + t / 2)) * (x + y)) ^ (4 * β)) := by
  have h1t : 0 < 1 + t / 2 := by linarith
  let q : ℝ := (t / 4) / (1 + t / 2)
  have hq_nonneg : 0 ≤ q := by positivity
  let a : ℝ := -β * (1 - Real.exp (-t))
  have huv : |q * x| + |q * y| < 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq_nonneg, ← mul_add]
    dsimp [q]
    rw [div_mul_eq_mul_div, div_lt_one h1t]
    exact hxy
  have hpow := hasSum_inv_one_sub_add_rpow (by positivity : 0 ≤ 4 * β) huv
  have hpow_rew : HasSum (fun p : ℕ × ℕ ↦
      (Real.Gamma ((p.1 + p.2 : ℕ) + 4 * β) /
        (Real.Gamma (4 * β) * Real.Gamma ((p.1 : ℝ) + 1) * Real.Gamma ((p.2 : ℝ) + 1))) *
        q ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2)
      (1 / (1 - q * (x + y)) ^ (4 * β)) := by
    have h1 : (fun p : ℕ × ℕ ↦ invPowCoeff (4 * β) p.1 p.2 * (q * x) ^ p.1 * (q * y) ^ p.2) =
        fun p : ℕ × ℕ ↦
          (Real.Gamma ((p.1 + p.2 : ℕ) + 4 * β) /
            (Real.Gamma (4 * β) * Real.Gamma ((p.1 : ℝ) + 1) * Real.Gamma ((p.2 : ℝ) + 1))) *
            q ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2 := by
      ext p
      dsimp [invPowCoeff]
      rw [gammaRatio_eq_ringChoose hβ p.1 p.2, mul_pow, mul_pow, pow_add]
      ring
    have hq_eq : q * x + q * y = q * (x + y) := by ring
    rw [h1, hq_eq] at hpow
    exact hpow
  have hexp_sum : HasSum (fun k : ℕ ↦ (a ^ k / (k.factorial : ℝ)) * y ^ k) (Real.exp (a * y)) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (a * y)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    refine hexp.congr_fun fun k ↦ ?_
    ring_nf
  have hexp_norm : Summable (fun k : ℕ ↦ ‖(a ^ k / (k.factorial : ℝ)) * y ^ k‖) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (|a * y|)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hexp.summable
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_pow, abs_mul a y, mul_pow]
    exact le_of_eq (by ring)
  have hpow_norm : Summable (fun p : ℕ × ℕ ↦
      ‖(Real.Gamma ((p.1 + p.2 : ℕ) + 4 * β) /
        (Real.Gamma (4 * β) * Real.Gamma ((p.1 : ℝ) + 1) * Real.Gamma ((p.2 : ℝ) + 1))) *
        q ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2‖) := by
    have habs := summable_inv_one_sub_add_rpow_abs (by positivity : 0 ≤ 4 * β) huv
    refine habs.congr fun p ↦ ?_
    rw [Real.norm_eq_abs, invPowCoeff_def, gammaRatio_eq_ringChoose hβ p.1 p.2, mul_pow, mul_pow,
      pow_add]
    congr 1
    ring
  let F : ℕ → ℝ := fun k ↦ (a ^ k / (k.factorial : ℝ)) * y ^ k
  let G : ℕ × ℕ → ℝ := fun p ↦
    (Real.Gamma ((p.1 + p.2 : ℕ) + 4 * β) /
      (Real.Gamma (4 * β) * Real.Gamma ((p.1 : ℝ) + 1) * Real.Gamma ((p.2 : ℝ) + 1))) *
      q ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2
  have hprod_summ : Summable (fun z : ℕ × (ℕ × ℕ) ↦ F z.1 * G z.2) := by
    have hnorm : Summable (fun z : ℕ × (ℕ × ℕ) ↦ ‖F z.1‖ * ‖G z.2‖) :=
      Summable.mul_of_nonneg hexp_norm hpow_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    exact Summable.of_norm_bounded hnorm fun z ↦ (norm_mul _ _).le
  have hprod_sum : HasSum (fun z : ℕ × (ℕ × ℕ) ↦ F z.1 * G z.2)
      (Real.exp (a * y) * (1 / (1 - q * (x + y)) ^ (4 * β))) :=
    hexp_sum.mul hpow_rew hprod_summ
  let φ : ℕ × (ℕ × ℕ) → (p : ℕ × ℕ) × Finset.range (p.2 + 1) :=
    fun ⟨k, ⟨m, l⟩⟩ ↦ ⟨(m, k + l),
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right k l))⟩⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k₁, ⟨m₁, l₁⟩⟩ ⟨k₂, ⟨m₂, l₂⟩⟩ h
      simp only [φ, Sigma.mk.inj_iff, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, hkl⟩, hk_heq⟩ := h
      have hk : k₁ = k₂ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hkl])).mp hk_heq
      subst hk
      have hl : l₁ = l₂ := Nat.add_left_cancel hkl
      subst hl
      rfl
    · rintro ⟨⟨m, n⟩, ⟨k, hk⟩⟩
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine ⟨⟨k, ⟨m, n - k⟩⟩, ?_⟩
      have hadd : k + (n - k) = n := Nat.add_sub_cancel' hkn
      exact Sigma.subtype_ext (Prod.ext rfl hadd) rfl
  let e : ℕ × (ℕ × ℕ) ≃ (p : ℕ × ℕ) × Finset.range (p.2 + 1) :=
    Equiv.ofBijective φ hφ_bij
  have hsig_sum : HasSum (fun q' : (p : ℕ × ℕ) × Finset.range (p.2 + 1) ↦
      F q'.2.1 * G (q'.1.1, q'.1.2 - q'.2.1))
      (Real.exp (a * y) * (1 / (1 - q * (x + y)) ^ (4 * β))) := by
    rw [← e.hasSum_iff]
    refine hprod_sum.congr_fun fun ⟨k, ⟨m, l⟩⟩ ↦ ?_
    simp [e, φ]
  have hfin_sum : ∀ p : ℕ × ℕ,
      HasSum (fun c : Finset.range (p.2 + 1) ↦ F c.1 * G (p.1, p.2 - c.1))
        (x ^ p.1 * y ^ p.2 *
          ∑ k ∈ Finset.range (p.2 + 1),
            ((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ)) *
              (Real.Gamma ((p.1 + (p.2 - k) : ℕ) + 4 * β) /
                (Real.Gamma (4 * β) * Real.Gamma ((p.1 : ℝ) + 1) *
                  Real.Gamma (((p.2 - k : ℕ) : ℝ) + 1))) *
              ((t / 4) / (1 + t / 2)) ^ (p.1 + (p.2 - k))) := by
    intro p
    have hfin := hasSum_fintype (fun c : Finset.range (p.2 + 1) ↦ F c.1 * G (p.1, p.2 - c.1))
    rw [Finset.sum_coe_sort (Finset.range (p.2 + 1)) (fun k ↦ F k * G (p.1, p.2 - k))] at hfin
    convert hfin using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_y : y ^ p.2 = y ^ k * y ^ (p.2 - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    dsimp [F, G, a, q]
    rw [hpow_y]
    ring
  have hfinal := hsig_sum.sigma hfin_sum
  rwa [mul_one_div] at hfinal

/-- Joint probability generating function expansion (`main.tex:682-683`): for $\beta > 0$,
$t \ge 0$, and $(t/4)(|x| + |y|) < 1 + t/2$,
$$\sum_{m, n \ge 0} x^m y^n P_{m,n}(t) =
  \frac{\exp[\beta(1 - e^{-t})(1 - y)]}{\left[1 + \frac{t}{4}(2 - x - y)\right]^{4\beta}}.$$ -/
theorem hasSum_twoTypeSpecialProb_mul_pow {β t x y : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (hxy : (t / 4) * (|x| + |y|) < 1 + t / 2) :
    HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * twoTypeSpecialProb β p.1 p.2 t)
      (twoTypeSpecialGenFun β x y t) := by
  have h1t : 0 < 1 + t / 2 := by linarith
  have hbase := hasSum_twoTypeSpecialProb_unscaled hβ ht hxy
  have hscaled := hbase.mul_left (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β))
  have hfun : (fun p : ℕ × ℕ ↦
        (Real.exp (β * (1 - Real.exp (-t))) / (1 + t / 2) ^ (4 * β)) *
          (x ^ p.1 * y ^ p.2 *
            ∑ k ∈ Finset.range (p.2 + 1),
              ((-β * (1 - Real.exp (-t))) ^ k / (k.factorial : ℝ)) *
                (Real.Gamma ((p.1 + (p.2 - k) : ℕ) + 4 * β) /
                  (Real.Gamma (4 * β) * Real.Gamma ((p.1 : ℝ) + 1) *
                    Real.Gamma (((p.2 - k : ℕ) : ℝ) + 1))) *
                ((t / 4) / (1 + t / 2)) ^ (p.1 + (p.2 - k)))) =
      fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * twoTypeSpecialProb β p.1 p.2 t := by
    ext p
    rw [twoTypeSpecialProb_def]
    ring
  rw [hfun] at hscaled
  convert hscaled using 1
  rw [twoTypeSpecialGenFun_def]
  have hexp_eq : Real.exp (β * (1 - Real.exp (-t))) * Real.exp (-β * (1 - Real.exp (-t)) * y) =
      Real.exp (β * (1 - Real.exp (-t)) * (1 - y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden_pos : 0 < 1 - ((t / 4) / (1 + t / 2)) * (x + y) := by
    have hab : ((t / 4) / (1 + t / 2)) * (x + y) ≤ ((t / 4) / (1 + t / 2)) * (|x| + |y|) := by
      have hq : 0 ≤ (t / 4) / (1 + t / 2) := by positivity
      exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self x) (le_abs_self y)) hq
    have hlt : ((t / 4) / (1 + t / 2)) * (|x| + |y|) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one h1t]
      exact hxy
    linarith
  have hden_eq : (1 + t / 2) ^ (4 * β) * (1 - ((t / 4) / (1 + t / 2)) * (x + y)) ^ (4 * β) =
      (1 + (t / 4) * (2 - x - y)) ^ (4 * β) := by
    rw [← Real.mul_rpow h1t.le hden_pos.le]
    congr 1
    field_simp [h1t.ne']
    ring
  rw [div_mul_div_comm, hexp_eq, hden_eq]

/-- Generating function identity `twoTypeGenFun (twoTypeSpecialProb β) x y t =
twoTypeSpecialGenFun β x y t` on the domain of absolute convergence. -/
theorem twoTypeGenFun_twoTypeSpecialProb {β t x y : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (hxy : (t / 4) * (|x| + |y|) < 1 + t / 2) :
    twoTypeGenFun (twoTypeSpecialProb β) x y t = twoTypeSpecialGenFun β x y t := by
  rw [twoTypeGenFun_def]
  exact (hasSum_twoTypeSpecialProb_mul_pow hβ ht hxy).tsum_eq

/-! ### 2. Power Series Coefficient Uniqueness -/

private lemma eq_zero_of_hasSum_pow_zero {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ x : ℝ, |x| < r → HasSum (fun n : ℕ ↦ c n * x ^ n) 0) (n : ℕ) :
    c n = 0 := by
  let r₁ : NNReal := ⟨r / 2, by positivity⟩
  have hr₁_eq : (r₁ : ℝ) = r / 2 := rfl
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by rw [hr₁_eq]; positivity
  have hr₁_lt : (r₁ : ℝ) < r := by rw [hr₁_eq]; linarith
  have hs : Summable (fun k : ℕ ↦ c k * (r₁ : ℝ) ^ k) :=
    (hsum (r₁ : ℝ) (by rw [abs_of_pos hr₁_pos]; exact hr₁_lt)).summable
  have htend : Filter.Tendsto (fun k : ℕ ↦ ‖c k * (r₁ : ℝ) ^ k‖) Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖c k * (r₁ : ℝ) ^ k‖
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hbound : ∀ k : ℕ, ‖p k‖ * (r₁ : ℝ) ^ k ≤ C := by
    intro k
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hnorm : ‖c k‖ * (r₁ : ℝ) ^ k = ‖c k * (r₁ : ℝ) ^ k‖ := by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hr₁_pos.le]
    rw [hnorm]
    by_cases hk : k < N
    · have hle := Finset.single_le_sum
        (fun j _ ↦ norm_nonneg (c j * (r₁ : ℝ) ^ j)) (Finset.mem_range.mpr hk)
      linarith
    · have hle : ‖c k * (r₁ : ℝ) ^ k‖ < 1 := by
        simpa [Real.dist_eq, sub_zero] using hN k (not_lt.mp hk)
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, ‖c j * (r₁ : ℝ) ^ j‖ :=
        Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      linarith
  have hrad : (r₁ : ENNReal) ≤ p.radius := p.le_radius_of_bound C hbound
  have hr₁_nn : (0 : NNReal) < r₁ := by exact_mod_cast hr₁_pos
  have hfps : HasFPowerSeriesOnBall (fun _ : ℝ ↦ (0 : ℝ)) p 0 (r₁ : ENNReal) :=
    ⟨hrad, ENNReal.coe_pos.mpr hr₁_nn, fun {y} hy ↦ by
      have hy' : |y| < (r₁ : ℝ) := by
        simpa [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero] using hy
      have h := hsum y (hy'.trans hr₁_lt)
      simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h⟩
  have hp0 : p = 0 := hfps.hasFPowerSeriesAt.eq_zero
  have hpn : p n = 0 := congr_fun hp0 n
  exact (FormalMultilinearSeries.ofScalars_eq_zero ℝ n).mp hpn

/-- Uniqueness of 1D real power-series coefficients on an open interval `(-r, r)`. -/
lemma eq_of_hasSum_pow_eq {a b : ℕ → ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ x : ℝ, |x| < r → HasSum (fun n : ℕ ↦ x ^ n * a n) (f x))
    (hb : ∀ x : ℝ, |x| < r → HasSum (fun n : ℕ ↦ x ^ n * b n) (f x)) (n : ℕ) :
    a n = b n := by
  have hdiff : ∀ x : ℝ, |x| < r → HasSum (fun k : ℕ ↦ (a k - b k) * x ^ k) 0 := by
    intro x hx
    have h := (ha x hx).sub (hb x hx)
    rw [sub_self] at h
    exact h.congr_fun fun k ↦ by ring
  exact sub_eq_zero.mp (eq_zero_of_hasSum_pow_zero hr hdiff n)

private lemma summable_col_of_hasSum_pow2d {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ x y : ℝ, |x| < r → |y| < r →
      HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * a p.1 p.2) (f x y))
    {x : ℝ} (hx : |x| < r) (n : ℕ) :
    Summable (fun m : ℕ ↦ x ^ m * a m n) := by
  have hy0_lt : |r / 2| < r := by rw [abs_of_pos (by positivity)]; linarith
  have hs0 := (ha x (r / 2) hx hy0_lt).summable.comp_injective (Prod.mk_left_injective n)
  have hrn : (r / 2) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  refine (hs0.mul_left ((r / 2) ^ n)⁻¹).congr fun m ↦ ?_
  dsimp only [Function.comp_def]
  field_simp [hrn]

private lemma hasSum_snd_of_prod_pow {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ x y : ℝ, |x| < r → |y| < r →
      HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * a p.1 p.2) (f x y))
    {x y : ℝ} (hx : |x| < r) (hy : |y| < r) :
    HasSum (fun n : ℕ ↦ y ^ n * ∑' m : ℕ, x ^ m * a m n) (f x y) := by
  have hs_comm : Summable (fun p : ℕ × ℕ ↦ x ^ p.2 * y ^ p.1 * a p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr (ha x y hx hy).summable
  have hsum_comm : HasSum (fun p : ℕ × ℕ ↦ x ^ p.2 * y ^ p.1 * a p.2 p.1) (f x y) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (ha x y hx hy)
  have hsig : HasSum (fun n : ℕ ↦ ∑' m : ℕ, x ^ m * y ^ n * a m n) (f x y) := by
    have hfin : ∀ n : ℕ, HasSum (fun m : ℕ ↦ x ^ m * y ^ n * a m n)
        (∑' m : ℕ, x ^ m * y ^ n * a m n) :=
      fun n ↦ (hs_comm.comp_injective (Prod.mk_right_injective n)).hasSum
    exact ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hsum_comm).sigma hfin
  refine hsig.congr_fun fun n ↦ ?_
  have hm := summable_col_of_hasSum_pow2d hr ha hx n
  rw [← hm.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  ring

/-- Uniqueness of 2D real power-series coefficients on the square `(-r, r) × (-r, r)`. -/
lemma eq_of_hasSum_pow2d_eq {a b : ℕ → ℕ → ℝ} {f : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ x y : ℝ, |x| < r → |y| < r →
      HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * a p.1 p.2) (f x y))
    (hb : ∀ x y : ℝ, |x| < r → |y| < r →
      HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * b p.1 p.2) (f x y))
    (m n : ℕ) : a m n = b m n := by
  have hrow : ∀ x : ℝ, |x| < r →
      (∑' k : ℕ, x ^ k * a k n) = (∑' k : ℕ, x ^ k * b k n) := by
    intro x hx
    exact eq_of_hasSum_pow_eq hr (fun y hy ↦ hasSum_snd_of_prod_pow hr ha hx hy)
      (fun y hy ↦ hasSum_snd_of_prod_pow hr hb hx hy) n
  refine eq_of_hasSum_pow_eq (f := fun x ↦ ∑' k : ℕ, x ^ k * a k n) hr
    (fun x hx ↦ (summable_col_of_hasSum_pow2d hr ha hx n).hasSum)
    (fun x hx ↦ by
      rw [hrow x hx]
      exact (summable_col_of_hasSum_pow2d hr hb hx n).hasSum) m

end Papers.arxiv_2101_04498

end
