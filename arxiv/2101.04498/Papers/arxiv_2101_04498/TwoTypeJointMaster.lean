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

public import Papers.arxiv_2101_04498.TwoTypeJointDist

import Papers.arxiv_2101_04498.TwoTypeJointMeasure
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Verification of the Two-Type Master Equation for $P_{m,n}(t)$

Verifies that the exact joint probability distribution `twoTypeSpecialProb β` satisfies the
two-type immortal branching master equation (`main.tex:501-505`, `main.tex:682-701`) of Krapivsky
and Redner (`arXiv:2101.04498`) at $r = 1/4$, $\gamma = 1$, and $\beta > 0$, via termwise time
differentiation of the generating-function series and 2D power-series coefficient uniqueness, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### 1. Explicit Time Derivative of `twoTypeSpecialProb` -/

private noncomputable def twoTypeGammaCoeff (β : ℝ) (m j : ℕ) : ℝ :=
  Real.Gamma ((m + j : ℕ) + 4 * β) /
    (Real.Gamma (4 * β) * Real.Gamma ((m : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1))

private noncomputable def specialProbPrefactor (β τ : ℝ) : ℝ :=
  Real.exp (β * (1 - Real.exp (-τ))) / (1 + τ / 2) ^ (4 * β)

private noncomputable def specialProbPrefactorDeriv (β τ : ℝ) : ℝ :=
  specialProbPrefactor β τ * (β * Real.exp (-τ) - 2 * β / (1 + τ / 2))

private noncomputable def specialProbPoly (β : ℝ) (m n : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ((-β * (1 - Real.exp (-τ))) ^ k / (k.factorial : ℝ)) *
      twoTypeGammaCoeff β m (n - k) * ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k))

private noncomputable def specialProbPolyDeriv (β : ℝ) (m n : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (twoTypeGammaCoeff β m (n - k) / (k.factorial : ℝ)) *
      ((k : ℝ) * (-β * (1 - Real.exp (-τ))) ^ (k - 1) * (-β * Real.exp (-τ)) *
          ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k)) +
        (-β * (1 - Real.exp (-τ))) ^ k * (((m + (n - k) : ℕ) : ℝ) *
          ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k) - 1) * ((1 / 4) / (1 + τ / 2) ^ 2)))

private noncomputable def specialProbDeriv (β : ℝ) (m n : ℕ) (τ : ℝ) : ℝ :=
  specialProbPrefactorDeriv β τ * specialProbPoly β m n τ +
    specialProbPrefactor β τ * specialProbPolyDeriv β m n τ

private lemma twoTypeSpecialProb_eq_prefactor_mul_poly (β : ℝ) (m n : ℕ) (s : ℝ) :
    twoTypeSpecialProb β m n s = specialProbPrefactor β s * specialProbPoly β m n s := by
  rw [twoTypeSpecialProb_def]
  rfl

private lemma hasDerivAt_twoTypeSpecialProb (β : ℝ) (m n : ℕ) {τ : ℝ} (hτ : -1 / 2 < τ) :
    HasDerivAt (twoTypeSpecialProb β m n) (specialProbDeriv β m n τ) τ := by
  have h1τ : 0 < 1 + τ / 2 := by linarith
  have heq : twoTypeSpecialProb β m n =
      fun s ↦ specialProbPrefactor β s * specialProbPoly β m n s :=
    funext fun s ↦ twoTypeSpecialProb_eq_prefactor_mul_poly β m n s
  rw [heq]
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
    simpa using (hasDerivAt_id' τ).neg.exp
  have hd_a : HasDerivAt (fun s : ℝ ↦ -β * (1 - Real.exp (-s))) (-β * Real.exp (-τ)) τ := by
    simpa using ((he.const_sub 1).const_mul (-β)).congr_deriv (by ring)
  have hd_q : HasDerivAt (fun s : ℝ ↦ (s / 4) / (1 + s / 2)) ((1 / 4) / (1 + τ / 2) ^ 2) τ := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) τ := by
      simpa using (hasDerivAt_id' τ).div_const 4
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) τ := by
      simpa using ((hasDerivAt_id' τ).div_const 2).const_add 1
    refine (HasDerivAt.div hd1 hd2 h1τ.ne').congr_deriv ?_
    field_simp [h1τ.ne']; ring
  have hd_pref : HasDerivAt (specialProbPrefactor β) (specialProbPrefactorDeriv β τ) τ := by
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (β * (1 - Real.exp (-s))))
        (Real.exp (β * (1 - Real.exp (-τ))) * (β * Real.exp (-τ))) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ β * (1 - Real.exp (-s))) (β * Real.exp (-τ)) τ := by
        simpa using ((he.const_sub 1).const_mul β).congr_deriv (by ring)
      exact h1.exp
    have hd_den : HasDerivAt (fun s : ℝ ↦ (1 + s / 2) ^ (4 * β))
        ((1 / 2) * (4 * β) * (1 + τ / 2) ^ (4 * β - 1)) τ :=
      HasDerivAt.rpow_const
        (by simpa using ((hasDerivAt_id' τ).div_const 2).const_add 1) (Or.inl h1τ.ne')
    have hpow_ne : (1 + τ / 2) ^ (4 * β) ≠ 0 := (Real.rpow_pos_of_pos h1τ _).ne'
    refine (HasDerivAt.div hd_exp hd_den hpow_ne).congr_deriv ?_
    dsimp [specialProbPrefactorDeriv, specialProbPrefactor]
    rw [Real.rpow_sub h1τ, Real.rpow_one]
    field_simp [h1τ.ne', hpow_ne]; ring
  have hd_poly : HasDerivAt (specialProbPoly β m n) (specialProbPolyDeriv β m n τ) τ := by
    have hterm : ∀ k ∈ Finset.range (n + 1), HasDerivAt
        (fun s : ℝ ↦ ((-β * (1 - Real.exp (-s))) ^ k / (k.factorial : ℝ)) *
          twoTypeGammaCoeff β m (n - k) * ((s / 4) / (1 + s / 2)) ^ (m + (n - k)))
        ((twoTypeGammaCoeff β m (n - k) / (k.factorial : ℝ)) *
          ((k : ℝ) * (-β * (1 - Real.exp (-τ))) ^ (k - 1) * (-β * Real.exp (-τ)) *
              ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k)) +
            (-β * (1 - Real.exp (-τ))) ^ k * (((m + (n - k) : ℕ) : ℝ) *
              ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k) - 1) * ((1 / 4) / (1 + τ / 2) ^ 2)))) τ := by
      intro k _
      have h1 := ((hd_a.pow k).div_const (k.factorial : ℝ)).mul_const
        (twoTypeGammaCoeff β m (n - k))
      have h2 := hd_q.pow (m + (n - k))
      refine (HasDerivAt.mul h1 h2).congr_deriv ?_
      simp only [Pi.pow_apply]
      ring
    refine (HasDerivAt.sum hterm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp [specialProbPoly]; simp only [Finset.sum_apply]
  exact HasDerivAt.mul hd_pref hd_poly

/-! ### 2. Uniform Geometric Bounds on `twoTypeSpecialProb` and Its Time Derivative -/

private lemma sum_if_pos_taylor_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then (0 : ℝ) else a ^ (k - 1) / ((k - 1).factorial : ℝ)) ≤ Real.exp a := by
  have h : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1),
      (if k = 0 then (0 : ℝ) else a ^ (k - 1) / ((k - 1).factorial : ℝ)) =
      ∑ j ∈ Finset.range m, a ^ j / (j.factorial : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; simp
  rw [h n]
  exact Real.sum_le_exp_of_nonneg ha n

private lemma abs_specialProbPoly_le {β r M ρ A : ℝ} (hβ : 0 < β) (hρ_pos : 0 < ρ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) {m n : ℕ} {τ : ℝ}
    (hq_le : |(τ / 4) / (1 + τ / 2)| ≤ r)
    (ha_le : |-β * (1 - Real.exp (-τ))| ≤ A)
    (hgam_le : ∀ k ∈ Finset.range (n + 1),
      twoTypeGammaCoeff β m (n - k) * r ^ (m + (n - k)) ≤ M * ρ ^ m * ρ ^ n * (ρ⁻¹) ^ k) :
    |specialProbPoly β m n τ| ≤ M * Real.exp (A * ρ⁻¹) * ρ ^ m * ρ ^ n := by
  dsimp [specialProbPoly]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm0 : ∀ k ∈ Finset.range (n + 1),
      |((-β * (1 - Real.exp (-τ))) ^ k / (k.factorial : ℝ)) *
        twoTypeGammaCoeff β m (n - k) * ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k))| ≤
        M * ρ ^ m * ρ ^ n * ((A * ρ⁻¹) ^ k / (k.factorial : ℝ)) := by
    intro k hk
    have hgam_nonneg : 0 ≤ twoTypeGammaCoeff β m (n - k) := by
      dsimp [twoTypeGammaCoeff]; positivity
    rw [abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_pow, abs_of_nonneg hgam_nonneg]
    have h1 := hgam_le k hk
    have hqpow : |(τ / 4) / (1 + τ / 2)| ^ (m + (n - k)) ≤ r ^ (m + (n - k)) :=
      pow_le_pow_left₀ (abs_nonneg _) hq_le _
    have hapow : |-β * (1 - Real.exp (-τ))| ^ k ≤ A ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) ha_le _
    calc (|-β * (1 - Real.exp (-τ))| ^ k / (k.factorial : ℝ)) *
          twoTypeGammaCoeff β m (n - k) * |(τ / 4) / (1 + τ / 2)| ^ (m + (n - k))
        ≤ (A ^ k / (k.factorial : ℝ)) * (twoTypeGammaCoeff β m (n - k) * r ^ (m + (n - k))) := by
          calc _ = (|-β * (1 - Real.exp (-τ))| ^ k / (k.factorial : ℝ)) *
                (twoTypeGammaCoeff β m (n - k) *
                  |(τ / 4) / (1 + τ / 2)| ^ (m + (n - k))) := by ring
            _ ≤ _ := by gcongr
      _ ≤ (A ^ k / (k.factorial : ℝ)) * (M * ρ ^ m * ρ ^ n * (ρ⁻¹) ^ k) := by gcongr
      _ = M * ρ ^ m * ρ ^ n * ((A * ρ⁻¹) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
  have hsum_exp_n : ∑ k ∈ Finset.range (n + 1), (A * ρ⁻¹) ^ k / (k.factorial : ℝ) ≤
      Real.exp (A * ρ⁻¹) := Real.sum_le_exp_of_nonneg (by positivity) (n + 1)
  calc ∑ k ∈ Finset.range (n + 1), |_|
      ≤ ∑ k ∈ Finset.range (n + 1),
          M * ρ ^ m * ρ ^ n * ((A * ρ⁻¹) ^ k / (k.factorial : ℝ)) := Finset.sum_le_sum hterm0
    _ = M * ρ ^ m * ρ ^ n *
          ∑ k ∈ Finset.range (n + 1), (A * ρ⁻¹) ^ k / (k.factorial : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ M * ρ ^ m * ρ ^ n * Real.exp (A * ρ⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_exp_n (by positivity)
    _ = M * Real.exp (A * ρ⁻¹) * ρ ^ m * ρ ^ n := by ring

private lemma abs_specialProbPolyDeriv_le {β r M ρ A : ℝ} (hβ : 0 < β) (hr_pos : 0 < r)
    (hρ_pos : 0 < ρ) (hM : 0 ≤ M) (hA : 0 ≤ A) {m n : ℕ} {τ : ℝ}
    (h34 : (3 / 4 : ℝ) < 1 + τ / 2)
    (hq_le : |(τ / 4) / (1 + τ / 2)| ≤ r)
    (hexp_le : Real.exp (-τ) ≤ Real.exp (1 / 2))
    (ha_le : |-β * (1 - Real.exp (-τ))| ≤ A)
    (hgam_le : ∀ k ∈ Finset.range (n + 1),
      twoTypeGammaCoeff β m (n - k) * r ^ (m + (n - k)) ≤ M * ρ ^ m * ρ ^ n * (ρ⁻¹) ^ k) :
    |specialProbPolyDeriv β m n τ| ≤
      M * Real.exp (A * ρ⁻¹) * (β * Real.exp (1 / 2) * ρ⁻¹ + 1 / r) *
        ((m : ℝ) + (n : ℝ) + 1) * ρ ^ m * ρ ^ n := by
  dsimp [specialProbPolyDeriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hq2_le : |(1 / 4 : ℝ) / (1 + τ / 2) ^ 2| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]; nlinarith
  have hterm_le : ∀ k ∈ Finset.range (n + 1),
      |(twoTypeGammaCoeff β m (n - k) / (k.factorial : ℝ)) *
        ((k : ℝ) * (-β * (1 - Real.exp (-τ))) ^ (k - 1) * (-β * Real.exp (-τ)) *
            ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k)) +
          (-β * (1 - Real.exp (-τ))) ^ k * (((m + (n - k) : ℕ) : ℝ) *
            ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k) - 1) * ((1 / 4) / (1 + τ / 2) ^ 2)))| ≤
        M * ρ ^ m * ρ ^ n * (β * Real.exp (1 / 2) * ρ⁻¹) *
            (if k = 0 then (0 : ℝ) else (A * ρ⁻¹) ^ (k - 1) / ((k - 1).factorial : ℝ)) +
          M * ρ ^ m * ρ ^ n * (1 / r) * ((m : ℝ) + (n : ℝ) + 1) *
            ((A * ρ⁻¹) ^ k / (k.factorial : ℝ)) := by
    intro k hk
    have hgam_nonneg : 0 ≤ twoTypeGammaCoeff β m (n - k) := by
      dsimp [twoTypeGammaCoeff]; positivity
    rw [abs_mul, abs_div, abs_of_nonneg hgam_nonneg, Nat.abs_cast]
    have htri := abs_add_le
      ((k : ℝ) * (-β * (1 - Real.exp (-τ))) ^ (k - 1) * (-β * Real.exp (-τ)) *
        ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k)))
      ((-β * (1 - Real.exp (-τ))) ^ k * (((m + (n - k) : ℕ) : ℝ) *
        ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k) - 1) * ((1 / 4) / (1 + τ / 2) ^ 2)))
    have hp1 : (twoTypeGammaCoeff β m (n - k) / (k.factorial : ℝ)) *
        |(k : ℝ) * (-β * (1 - Real.exp (-τ))) ^ (k - 1) * (-β * Real.exp (-τ)) *
          ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k))| ≤
        M * ρ ^ m * ρ ^ n * (β * Real.exp (1 / 2) * ρ⁻¹) *
          (if k = 0 then (0 : ℝ) else (A * ρ⁻¹) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
      rcases k with _ | k'
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_mul (-β) (Real.exp (-τ)),
          abs_neg, abs_of_pos hβ, abs_of_pos (Real.exp_pos _), abs_pow]
        have hfac : ((k' + 1 : ℕ) : ℝ) / ((k' + 1).factorial : ℝ) = 1 / (k'.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; field_simp
        have hle_r : twoTypeGammaCoeff β m (n - (k' + 1)) * r ^ (m + (n - (k' + 1))) ≤
            M * ρ ^ m * ρ ^ n * ((ρ⁻¹) ^ k' * ρ⁻¹) := by
          simpa [pow_succ] using hgam_le (k' + 1) hk
        have hqpow := pow_le_pow_left₀ (abs_nonneg _) hq_le (m + (n - (k' + 1)))
        have hapow := pow_le_pow_left₀ (abs_nonneg _) ha_le k'
        have h1_bd := (mul_le_mul_of_nonneg_left hqpow hgam_nonneg).trans hle_r
        have h2_bd := mul_le_mul hapow (mul_le_mul_of_nonneg_left hexp_le hβ.le)
          (by positivity) (by positivity)
        calc _ = (twoTypeGammaCoeff β m (n - (k' + 1)) *
                |(τ / 4) / (1 + τ / 2)| ^ (m + (n - (k' + 1)))) *
                (((k' + 1 : ℕ) : ℝ) / ((k' + 1).factorial : ℝ)) *
                (|-β * (1 - Real.exp (-τ))| ^ k' * (β * Real.exp (-τ))) := by ring
          _ ≤ (M * ρ ^ m * ρ ^ n * ((ρ⁻¹) ^ k' * ρ⁻¹)) * (1 / (k'.factorial : ℝ)) *
                (A ^ k' * (β * Real.exp (1 / 2))) := by
              rw [hfac]
              exact mul_le_mul (mul_le_mul_of_nonneg_right h1_bd (by positivity)) h2_bd
                (by positivity) (by positivity)
          _ = _ := by rw [mul_pow]; ring
    have hp2 : (twoTypeGammaCoeff β m (n - k) / (k.factorial : ℝ)) *
        |(-β * (1 - Real.exp (-τ))) ^ k * (((m + (n - k) : ℕ) : ℝ) *
          ((τ / 4) / (1 + τ / 2)) ^ (m + (n - k) - 1) * ((1 / 4) / (1 + τ / 2) ^ 2))| ≤
        M * ρ ^ m * ρ ^ n * (1 / r) * ((m : ℝ) + (n : ℝ) + 1) *
          ((A * ρ⁻¹) ^ k / (k.factorial : ℝ)) := by
      rcases Nat.eq_zero_or_pos (m + (n - k)) with hd0 | hd_pos
      · simp only [hd0, CharP.cast_eq_zero, zero_mul, mul_zero, abs_zero]
        positivity
      · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
        have hd_le : ((m + (n - k) : ℕ) : ℝ) ≤ (m : ℝ) + (n : ℝ) + 1 := by
          exact_mod_cast (by have := Nat.sub_le n k; omega : m + (n - k) ≤ m + n + 1)
        have hr_sub : r ^ (m + (n - k) - 1) = r ^ (m + (n - k)) * (1 / r) := by
          conv_rhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
          field_simp [hr_pos.ne']
        have hqpow := pow_le_pow_left₀ (abs_nonneg _) hq_le (m + (n - k) - 1)
        have hapow := pow_le_pow_left₀ (abs_nonneg _) ha_le k
        have h1_bd : twoTypeGammaCoeff β m (n - k) *
            |(τ / 4) / (1 + τ / 2)| ^ (m + (n - k) - 1) ≤
            M * ρ ^ m * ρ ^ n * (ρ⁻¹) ^ k * (1 / r) := by
          calc twoTypeGammaCoeff β m (n - k) * |(τ / 4) / (1 + τ / 2)| ^ (m + (n - k) - 1)
              ≤ twoTypeGammaCoeff β m (n - k) * r ^ (m + (n - k) - 1) :=
                mul_le_mul_of_nonneg_left hqpow hgam_nonneg
            _ = twoTypeGammaCoeff β m (n - k) * r ^ (m + (n - k)) * (1 / r) := by
                rw [hr_sub]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hgam_le k hk) (by positivity)
        have h2_bd : (|-β * (1 - Real.exp (-τ))| ^ k / (k.factorial : ℝ)) ≤
            A ^ k / (k.factorial : ℝ) := div_le_div_of_nonneg_right hapow (by positivity)
        calc _ = (twoTypeGammaCoeff β m (n - k) *
                |(τ / 4) / (1 + τ / 2)| ^ (m + (n - k) - 1)) *
                (|-β * (1 - Real.exp (-τ))| ^ k / (k.factorial : ℝ)) *
                ((m + (n - k) : ℕ) : ℝ) * |(1 / 4) / (1 + τ / 2) ^ 2| := by ring
          _ ≤ (M * ρ ^ m * ρ ^ n * (ρ⁻¹) ^ k * (1 / r)) *
                (A ^ k / (k.factorial : ℝ)) * ((m : ℝ) + (n : ℝ) + 1) * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul h1_bd h2_bd (by positivity) (by positivity))
                hd_le (by positivity) (by positivity)) hq2_le (abs_nonneg _) (by positivity)
          _ = _ := by rw [mul_pow]; ring
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans
      ((mul_add _ _ _).le.trans (add_le_add hp1 hp2))
  have hsum1 := sum_if_pos_taylor_le (by positivity : 0 ≤ A * ρ⁻¹) n
  have hsum_exp_n := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ A * ρ⁻¹) (n + 1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + (n : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) m; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hpart1 := (mul_le_mul_of_nonneg_left hsum1
    (show 0 ≤ M * ρ ^ m * ρ ^ n * (β * Real.exp (1 / 2) * ρ⁻¹) by positivity)).trans
    (le_mul_of_one_le_right (by positivity) hm1)
  have hpart2 := mul_le_mul_of_nonneg_left hsum_exp_n
    (show 0 ≤ M * ρ ^ m * ρ ^ n * (1 / r) * ((m : ℝ) + (n : ℝ) + 1) by positivity)
  have hsum_split : (∑ k ∈ Finset.range (n + 1),
      (M * ρ ^ m * ρ ^ n * (β * Real.exp (1 / 2) * ρ⁻¹) *
          (if k = 0 then (0 : ℝ) else (A * ρ⁻¹) ^ (k - 1) / ((k - 1).factorial : ℝ)) +
        M * ρ ^ m * ρ ^ n * (1 / r) * ((m : ℝ) + (n : ℝ) + 1) *
          ((A * ρ⁻¹) ^ k / (k.factorial : ℝ)))) ≤
      M * ρ ^ m * ρ ^ n * (β * Real.exp (1 / 2) * ρ⁻¹) * Real.exp (A * ρ⁻¹) *
          ((m : ℝ) + (n : ℝ) + 1) +
        M * ρ ^ m * ρ ^ n * (1 / r) * ((m : ℝ) + (n : ℝ) + 1) * Real.exp (A * ρ⁻¹) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add hpart1 hpart2
  exact ((Finset.sum_le_sum hterm_le).trans hsum_split).trans_eq (by ring)

private lemma abs_specialProb_and_deriv_le {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    ∃ B C ρ : ℝ, 0 < B ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ m n : ℕ, |twoTypeSpecialProb β m n t| ≤ B) ∧
      (∀ m n : ℕ, ∀ τ ∈ Set.Ioo (-1 / 2 : ℝ) (t + 1),
        |specialProbDeriv β m n τ| ≤ C * ((m : ℝ) + (n : ℝ) + 1) * ρ ^ m * ρ ^ n) := by
  let r : ℝ := max (1 / 6) (((t + 1) / 4) / (1 + (t + 1) / 2))
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 / 2 := max_lt (by norm_num) (by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + (t + 1) / 2) (by norm_num : (0 : ℝ) < 2)]
    linarith)
  let r₁ : ℝ := (r + 1 / 2) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hrr₁ : r < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < 1 / 2 := by dsimp [r₁]; linarith
  have h1r₁ : 0 < 1 - 2 * r₁ := by linarith
  let ρ : ℝ := r / r₁
  have hρ_pos : 0 < ρ := div_pos hr_pos hr₁_pos
  have hρ_lt : ρ < 1 := (div_lt_one hr₁_pos).mpr hrr₁
  let M : ℝ := 1 / (1 - 2 * r₁) ^ (4 * β)
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hsum_M := hasSum_inv_one_sub_add_rpow (by positivity : 0 ≤ 4 * β)
    (u := r₁) (v := r₁) (by rw [abs_of_pos hr₁_pos]; linarith)
  have hcoeff_r : ∀ m j : ℕ, twoTypeGammaCoeff β m j * r ^ (m + j) ≤ M * ρ ^ (m + j) := by
    intro m j
    have hle := hsum_M.summable.le_tsum (m, j) fun p _ ↦
      mul_nonneg (mul_nonneg (invPowCoeff_nonneg (by positivity) p.1 p.2)
        (pow_nonneg hr₁_pos.le p.1)) (pow_nonneg hr₁_pos.le p.2)
    dsimp only at hle
    rw [hsum_M.tsum_eq, show 1 - (r₁ + r₁) = 1 - 2 * r₁ by ring] at hle
    have hgam : twoTypeGammaCoeff β m j = invPowCoeff (4 * β) m j := by
      rw [invPowCoeff_def]; exact gammaRatio_eq_ringChoose hβ m j
    have hpow_r : r ^ (m + j) = r₁ ^ m * r₁ ^ j * ρ ^ (m + j) := by
      rw [← pow_add, show ρ ^ (m + j) = r ^ (m + j) / r₁ ^ (m + j) from div_pow r r₁ (m + j),
        mul_div_cancel₀ _ (pow_ne_zero _ hr₁_pos.ne')]
    rw [hgam, hpow_r, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hρ_pos.le _)
  let A : ℝ := β * (1 + Real.exp (1 / 2))
  have hA_nonneg : 0 ≤ A := by positivity
  let E_A : ℝ := Real.exp (A * ρ⁻¹)
  let K₀ : ℝ := Real.exp (β * (1 + Real.exp (1 / 2))) / (3 / 4 : ℝ) ^ (4 * β)
  let K₁ : ℝ := K₀ * (β * Real.exp (1 / 2) + 2 * β * (4 / 3))
  let B : ℝ := max 1 (K₀ * (M * E_A))
  let C : ℝ := K₁ * (M * E_A) + K₀ * (M * E_A * (β * Real.exp (1 / 2) * ρ⁻¹ + 1 / r))
  have hρ_split : ∀ m n : ℕ, ∀ k ∈ Finset.range (n + 1),
      ρ ^ (m + (n - k)) = ρ ^ m * ρ ^ n * (ρ⁻¹) ^ k := by
    intro m n k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hadd : m + (n - k) + k = m + n := by omega
    calc ρ ^ (m + (n - k))
        = ρ ^ (m + (n - k)) * (ρ ^ k * (ρ⁻¹) ^ k) := by
          rw [← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, mul_one]
      _ = ρ ^ (m + (n - k) + k) * (ρ⁻¹) ^ k := by rw [pow_add]; ring
      _ = ρ ^ m * ρ ^ n * (ρ⁻¹) ^ k := by rw [hadd, pow_add]
  have hgam_le : ∀ m n : ℕ, ∀ k ∈ Finset.range (n + 1),
      twoTypeGammaCoeff β m (n - k) * r ^ (m + (n - k)) ≤
        M * ρ ^ m * ρ ^ n * (ρ⁻¹) ^ k := fun m n k hk ↦ by
    simpa [hρ_split m n k hk, mul_assoc] using hcoeff_r m (n - k)
  have hpt : ∀ τ ∈ Set.Ioo (-1 / 2 : ℝ) (t + 1),
      (3 / 4 : ℝ) < 1 + τ / 2 ∧ |(τ / 4) / (1 + τ / 2)| ≤ r ∧
      Real.exp (-τ) ≤ Real.exp (1 / 2) ∧ |-β * (1 - Real.exp (-τ))| ≤ A ∧
      |specialProbPrefactor β τ| ≤ K₀ ∧ |specialProbPrefactorDeriv β τ| ≤ K₁ := by
    intro τ hτ
    have h34 : (3 / 4 : ℝ) < 1 + τ / 2 := by linarith [hτ.1]
    have hq_le : |(τ / 4) / (1 + τ / 2)| ≤ r := by
      rcases le_or_gt 0 τ with hτ0 | hτ0
      · rw [abs_of_nonneg (by positivity)]
        refine le_trans ?_ (le_max_right _ _)
        rw [div_le_div_iff₀ (by linarith) (by linarith : (0 : ℝ) < 1 + (t + 1) / 2)]
        nlinarith [hτ.2]
      · rw [abs_div, abs_of_pos (by linarith : 0 < 1 + τ / 2),
          abs_of_neg (by linarith : τ / 4 < 0)]
        refine le_trans ?_ (le_max_left _ _)
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 6)]; linarith [hτ.1]
    have hexp_le : Real.exp (-τ) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [hτ.1])
    have ha_le : |-β * (1 - Real.exp (-τ))| ≤ A := by
      rw [abs_mul, abs_neg, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left ((abs_sub (1 : ℝ) _).trans (by
        rw [abs_one, abs_of_pos (Real.exp_pos _)]; linarith)) hβ.le
    have hpref0 : |specialProbPrefactor β τ| ≤ K₀ := by
      dsimp [specialProbPrefactor, K₀]
      rw [abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      have hexp_b : Real.exp (β * (1 - Real.exp (-τ))) ≤ Real.exp (β * (1 + Real.exp (1 / 2))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-τ)]) hβ.le)
      have hrpow : (3 / 4 : ℝ) ^ (4 * β) ≤ (1 + τ / 2) ^ (4 * β) :=
        Real.rpow_le_rpow (by norm_num) h34.le (by positivity)
      exact div_le_div₀ (Real.exp_pos _).le hexp_b (by positivity) hrpow
    have hpref1 : |specialProbPrefactorDeriv β τ| ≤ K₁ := by
      dsimp [specialProbPrefactorDeriv, K₁]
      rw [abs_mul]
      have hinv : 1 / (1 + τ / 2) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hdiff_le : |β * Real.exp (-τ) - 2 * β / (1 + τ / 2)| ≤
          β * Real.exp (1 / 2) + 2 * β * (4 / 3) :=
        (abs_sub _ _).trans (by
          rw [abs_mul, abs_of_pos hβ, abs_of_pos (Real.exp_pos _), abs_div,
            abs_of_pos (by positivity : 0 < 2 * β), abs_of_pos (by linarith : 0 < 1 + τ / 2),
            div_eq_mul_inv]
          gcongr
          simpa [one_div] using hinv)
      exact mul_le_mul hpref0 hdiff_le (abs_nonneg _) (by positivity)
    exact ⟨h34, hq_le, hexp_le, ha_le, hpref0, hpref1⟩
  refine ⟨B, C, ρ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), by positivity, hρ_pos, hρ_lt,
    fun m n ↦ ?_, fun m n τ hτ ↦ ?_⟩
  · have ht_mem : t ∈ Set.Ioo (-1 / 2 : ℝ) (t + 1) := ⟨by linarith, by linarith⟩
    obtain ⟨_, hq_le, _, ha_le, hpref0, _⟩ := hpt t ht_mem
    have hpoly0 : |specialProbPoly β m n t| ≤ M * E_A * ρ ^ m * ρ ^ n :=
      abs_specialProbPoly_le hβ hρ_pos hM_nonneg hA_nonneg hq_le ha_le (hgam_le m n)
    have hρm : ρ ^ m ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt.le
    have hρn : ρ ^ n ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt.le
    have hρmn : ρ ^ m * ρ ^ n ≤ 1 :=
      (mul_le_mul_of_nonneg_left hρn (pow_nonneg hρ_pos.le m)).trans (by linarith)
    have hpoly_le : |specialProbPoly β m n t| ≤ M * E_A :=
      ((by simpa [mul_assoc] using hpoly0 : |specialProbPoly β m n t| ≤
          (M * E_A) * (ρ ^ m * ρ ^ n)).trans
        (mul_le_mul_of_nonneg_left hρmn (by positivity))).trans_eq (mul_one _)
    rw [twoTypeSpecialProb_eq_prefactor_mul_poly, abs_mul]
    exact (mul_le_mul hpref0 hpoly_le (abs_nonneg _) (by positivity)).trans (le_max_right _ _)
  · obtain ⟨h34, hq_le, hexp_le, ha_le, hpref0, hpref1⟩ := hpt τ hτ
    have hpoly0 := abs_specialProbPoly_le hβ hρ_pos hM_nonneg hA_nonneg hq_le ha_le (hgam_le m n)
    have hpoly1 := abs_specialProbPolyDeriv_le hβ hr_pos hρ_pos hM_nonneg hA_nonneg h34 hq_le
      hexp_le ha_le (hgam_le m n)
    have hmn1 : (1 : ℝ) ≤ (m : ℝ) + (n : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) m; have := Nat.cast_nonneg (α := ℝ) n; linarith
    have ht1 := (mul_le_mul hpref1 hpoly0 (abs_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hmn1)
    have ht2 := mul_le_mul hpref0 hpoly1 (abs_nonneg _) (by positivity)
    dsimp [specialProbDeriv]
    refine ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans ?_
    exact (add_le_add ht1 ht2).trans_eq (by dsimp [C, E_A]; ring)

/-! ### 3. Scaling Helpers for Bounded Sequences and Verification of the Master Equation -/

private lemma abs_twoTypeMasterRhs_special_of_bdd {β B t : ℝ} (hβ : 0 < β) (hB : 0 ≤ B)
    {P : ℕ → ℕ → ℝ → ℝ} (hbdd : ∀ m n : ℕ, |P m n t| ≤ B) (m n : ℕ) :
    |twoTypeMasterRhs (1 / 4) 1 β P m n t| ≤ (4 + 2 * β) * B * ((m : ℝ) + (n : ℝ) + 1) := by
  rw [twoTypeMasterRhs_def]
  have h1 : |if m = 0 then (0 : ℝ) else ((1 / 4 : ℝ) * ((m : ℝ) - 1) + β) * P (m - 1) n t| ≤
      ((1 / 4 : ℝ) * (m : ℝ) + β) * B := by
    split_ifs with hm
    · simp only [abs_zero]; positivity
    · rw [abs_mul]
      have hm1 : |(m : ℝ) - 1| ≤ (m : ℝ) := by
        have := Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hm)
        rw [abs_of_nonneg (by linarith)]; linarith
      have hc : |(1 / 4 : ℝ) * ((m : ℝ) - 1) + β| ≤ (1 / 4 : ℝ) * (m : ℝ) + β :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num), abs_of_pos hβ]; gcongr)
      exact mul_le_mul hc (hbdd (m - 1) n) (abs_nonneg _) (by positivity)
  have h2 : |if n < 2 then (0 : ℝ) else (1 / 4 : ℝ) * ((m : ℝ) + 1) * P (m + 1) (n - 2) t| ≤
      (1 / 4 : ℝ) * ((m : ℝ) + 1) * B := by
    split_ifs
    · simp only [abs_zero]; positivity
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hbdd (m + 1) (n - 2)) (by positivity)
  have h3 : |if n = 0 then (0 : ℝ) else (1 - 2 * (1 / 4 : ℝ)) * (m : ℝ) * P m (n - 1) t| ≤
      (1 / 2 : ℝ) * (m : ℝ) * B := by
    split_ifs
    · simp only [abs_zero]; positivity
    · rw [abs_mul, abs_mul, show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num,
        abs_of_pos (by norm_num), Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hbdd m (n - 1)) (by positivity)
  have h4 : |(1 : ℝ) * ((n : ℝ) + 1) * P m (n + 1) t| ≤ ((n : ℝ) + 1) * B := by
    rw [one_mul, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbdd m (n + 1)) (by positivity)
  have h5 : |((m : ℝ) + 1 * (n : ℝ) + β) * P m n t| ≤ ((m : ℝ) + (n : ℝ) + β) * B := by
    rw [one_mul, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbdd m n) (by positivity)
  have htri := (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)
  have hsum_coeff : ((1 / 4 : ℝ) * (m : ℝ) + β) + (1 / 4 : ℝ) * ((m : ℝ) + 1) +
      (1 / 2 : ℝ) * (m : ℝ) + ((n : ℝ) + 1) + ((m : ℝ) + (n : ℝ) + β) ≤
      (4 + 2 * β) * ((m : ℝ) + (n : ℝ) + 1) := by
    have hm := Nat.cast_nonneg (α := ℝ) m; have hn := Nat.cast_nonneg (α := ℝ) n; nlinarith
  have hmul := mul_le_mul_of_nonneg_right hsum_coeff hB
  linarith

private lemma tsum_twoTypeMasterRhs_eq_of_bdd_const (r γ β : ℝ) (P : ℕ → ℕ → ℝ → ℝ)
    {B x y t : ℝ} (hB : 0 < B) (hbdd : ∀ m n : ℕ, |P m n t| ≤ B) (hx : |x| < 1) (hy : |y| < 1) :
    (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β P p.1 p.2 t) =
      -twoTypeU r x y * deriv (fun ξ ↦ twoTypeGenFun P ξ y t) x -
        twoTypeV γ y * deriv (fun η ↦ twoTypeGenFun P x η t) y +
        twoTypeW β x * twoTypeGenFun P x y t := by
  let Q : ℕ → ℕ → ℝ → ℝ := fun m n τ ↦ P m n τ / B
  have hQbdd : ∀ m n : ℕ, |Q m n t| ≤ 1 := fun m n ↦ by
    dsimp [Q]; rw [abs_div, abs_of_pos hB, div_le_one hB]; exact hbdd m n
  have hQ_rhs : ∀ m n : ℕ, twoTypeMasterRhs r γ β Q m n t = twoTypeMasterRhs r γ β P m n t / B :=
    fun m n ↦ by rw [twoTypeMasterRhs_def, twoTypeMasterRhs_def]; dsimp [Q]; split_ifs <;> ring
  have hQ_gen : ∀ ξ η : ℝ, twoTypeGenFun Q ξ η t = twoTypeGenFun P ξ η t / B := fun ξ η ↦ by
    rw [twoTypeGenFun_def, twoTypeGenFun_def]
    rw [show (fun p : ℕ × ℕ ↦ ξ ^ p.1 * η ^ p.2 * Q p.1 p.2 t) =
      fun p : ℕ × ℕ ↦ (ξ ^ p.1 * η ^ p.2 * P p.1 p.2 t) * B⁻¹ from
      funext fun p ↦ by dsimp [Q]; ring, tsum_mul_right, div_eq_mul_inv]
  have hQ_dx : deriv (fun ξ ↦ twoTypeGenFun Q ξ y t) x =
      deriv (fun ξ ↦ twoTypeGenFun P ξ y t) x / B := by
    rw [show (fun ξ ↦ twoTypeGenFun Q ξ y t) = fun ξ ↦ twoTypeGenFun P ξ y t / B from
      funext fun ξ ↦ hQ_gen ξ y, deriv_div_const]
  have hQ_dy : deriv (fun η ↦ twoTypeGenFun Q x η t) y =
      deriv (fun η ↦ twoTypeGenFun P x η t) y / B := by
    rw [show (fun η ↦ twoTypeGenFun Q x η t) = fun η ↦ twoTypeGenFun P x η t / B from
      funext fun η ↦ hQ_gen x η, deriv_div_const]
  have hmasterQ := tsum_twoTypeMasterRhs_eq_of_bdd r γ β Q hQbdd hx hy
  have htsum_Q : (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β Q p.1 p.2 t) =
      (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β P p.1 p.2 t) / B := by
    rw [show (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β Q p.1 p.2 t) =
      fun p : ℕ × ℕ ↦ (x ^ p.1 * y ^ p.2 * twoTypeMasterRhs r γ β P p.1 p.2 t) * B⁻¹ from
      funext fun p ↦ by rw [hQ_rhs]; ring, tsum_mul_right, div_eq_mul_inv]
  rw [htsum_Q, hQ_dx, hQ_dy, hQ_gen] at hmasterQ
  have hmul := congr_arg (· * B) hmasterQ
  field_simp [hB.ne'] at hmul
  linarith

private lemma quarter_mul_abs_add_lt {t x y : ℝ} (ht : 0 ≤ t) (hx : |x| < 1 / 2)
    (hy : |y| < 1 / 2) : (t / 4) * (|x| + |y|) < 1 + t / 2 := by
  have hle : (t / 4) * (|x| + |y|) ≤ (t / 4) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

private lemma one_add_quarter_mul_pos {t x y : ℝ} (ht : 0 ≤ t) (hx : |x| < 1 / 2)
    (hy : |y| < 1 / 2) : 0 < 1 + (t / 4) * (2 - x - y) := by
  have h2 : 0 < 2 - x - y := by linarith [(abs_lt.mp hx).2, (abs_lt.mp hy).2]
  positivity

private lemma hasSum_specialProbDeriv_eq_deriv_genFun {β t C ρ x y : ℝ}
    (hβ : 0 < β) (ht : 0 ≤ t) (hC : 0 ≤ C) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hderiv_bd : ∀ m n : ℕ, ∀ τ ∈ Set.Ioo (-1 / 2 : ℝ) (t + 1),
      |specialProbDeriv β m n τ| ≤ C * ((m : ℝ) + (n : ℝ) + 1) * ρ ^ m * ρ ^ n)
    (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) :
    HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * specialProbDeriv β p.1 p.2 t)
      (deriv (fun τ ↦ twoTypeSpecialGenFun β x y τ) t) := by
  have hxρ : |x| * ρ < 1 :=
    (mul_le_mul_of_nonneg_left hρ_lt.le (abs_nonneg x)).trans_lt (by linarith)
  have hyρ : |y| * ρ < 1 :=
    (mul_le_mul_of_nonneg_left hρ_lt.le (abs_nonneg y)).trans_lt (by linarith)
  have hu : Summable (fun p : ℕ × ℕ ↦ C * ((p.1 : ℝ) + (p.2 : ℝ) + 1) *
      (|x| * ρ) ^ p.1 * (|y| * ρ) ^ p.2) :=
    summable_prod_of_bound
      (fun i j ↦ C * ((i : ℝ) + (j : ℝ) + 1) * (|x| * ρ) ^ i * (|y| * ρ) ^ j)
      (by positivity) hxρ (by positivity) hyρ (C := C)
      fun i j ↦ (abs_of_nonneg (by positivity)).le
  have hdom_pt : ∀ p : ℕ × ℕ, ∀ τ ∈ Set.Ioo (-1 / 2 : ℝ) (t + 1),
      ‖x ^ p.1 * y ^ p.2 * specialProbDeriv β p.1 p.2 τ‖ ≤
        C * ((p.1 : ℝ) + (p.2 : ℝ) + 1) * (|x| * ρ) ^ p.1 * (|y| * ρ) ^ p.2 := by
    intro p τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    calc |x| ^ p.1 * |y| ^ p.2 * |specialProbDeriv β p.1 p.2 τ|
        ≤ |x| ^ p.1 * |y| ^ p.2 * (C * ((p.1 : ℝ) + (p.2 : ℝ) + 1) * ρ ^ p.1 * ρ ^ p.2) :=
          mul_le_mul_of_nonneg_left (hderiv_bd p.1 p.2 τ hτ) (by positivity)
      _ = C * ((p.1 : ℝ) + (p.2 : ℝ) + 1) * (|x| * ρ) ^ p.1 * (|y| * ρ) ^ p.2 := by
          rw [mul_pow, mul_pow]; ring
  have ht_mem : t ∈ Set.Ioo (-1 / 2 : ℝ) (t + 1) := ⟨by linarith, by linarith⟩
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : ℕ × ℕ) (τ : ℝ) ↦ x ^ p.1 * y ^ p.2 * twoTypeSpecialProb β p.1 p.2 τ)
    (g' := fun (p : ℕ × ℕ) (τ : ℝ) ↦ x ^ p.1 * y ^ p.2 * specialProbDeriv β p.1 p.2 τ)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun p τ hτ ↦ (hasDerivAt_twoTypeSpecialProb β p.1 p.2 hτ.1).const_mul _)
    hdom_pt ht_mem
    (hasSum_twoTypeSpecialProb_mul_pow hβ ht (quarter_mul_abs_add_lt ht hx hy)).summable ht_mem
  have hd_summ := Summable.of_norm_bounded hu fun p ↦ hdom_pt p t ht_mem
  have hpos := one_add_quarter_mul_pos ht hx hy
  have hd_gen : HasDerivAt (fun τ : ℝ ↦ twoTypeSpecialGenFun β x y τ)
      (deriv (fun τ ↦ twoTypeSpecialGenFun β x y τ) t) t := by
    have hd_e := HasDerivAt.exp
      ((((((hasDerivAt_id' t).neg.exp).const_sub 1).const_mul β).mul_const (1 - y)))
    have hd_d := HasDerivAt.rpow_const (p := 4 * β)
      (((hasDerivAt_id' t).div_const 4).mul_const (2 - x - y) |>.const_add 1) (Or.inl hpos.ne')
    have hdiff : DifferentiableAt ℝ (fun τ : ℝ ↦ twoTypeSpecialGenFun β x y τ) t := by
      rw [show (fun τ : ℝ ↦ twoTypeSpecialGenFun β x y τ) = fun τ ↦
        Real.exp (β * (1 - Real.exp (-τ)) * (1 - y)) / (1 + (τ / 4) * (2 - x - y)) ^ (4 * β) from
        funext fun τ ↦ twoTypeSpecialGenFun_def β x y τ]
      exact (HasDerivAt.div hd_e hd_d (Real.rpow_pos_of_pos hpos _).ne').differentiableAt
    exact hdiff.hasDerivAt
  have htsum_within : HasDerivWithinAt (fun τ ↦ twoTypeSpecialGenFun β x y τ)
      (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * specialProbDeriv β p.1 p.2 t) (Set.Ici 0) t :=
    HasDerivWithinAt.congr_of_eventuallyEq_of_mem hd_tsum.hasDerivWithinAt
      (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ by
        dsimp only
        rw [← twoTypeGenFun_def]
        exact (twoTypeGenFun_twoTypeSpecialProb hβ hτ
          (quarter_mul_abs_add_lt (Set.mem_Ici.mp hτ) hx hy)).symm) ht
  have hderiv_eq : (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 * specialProbDeriv β p.1 p.2 t) =
      deriv (fun τ ↦ twoTypeSpecialGenFun β x y τ) t :=
    (HasDerivWithinAt.derivWithin htsum_within ((uniqueDiffOn_Ici 0) t ht)).symm.trans
      (HasDerivWithinAt.derivWithin hd_gen.hasDerivWithinAt ((uniqueDiffOn_Ici 0) t ht))
  rw [← hderiv_eq]
  exact hd_summ.hasSum

private lemma hasSum_twoTypeMasterRhs_special_eq_deriv_genFun {β t B x y : ℝ}
    (hβ : 0 < β) (ht : 0 ≤ t) (hB : 0 < B)
    (hbdd : ∀ m n : ℕ, |twoTypeSpecialProb β m n t| ≤ B)
    (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) :
    HasSum (fun p : ℕ × ℕ ↦
        x ^ p.1 * y ^ p.2 * twoTypeMasterRhs (1 / 4) 1 β (twoTypeSpecialProb β) p.1 p.2 t)
      (deriv (fun τ ↦ twoTypeSpecialGenFun β x y τ) t) := by
  have hs_rhs : Summable (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ p.2 * twoTypeMasterRhs (1 / 4) 1 β (twoTypeSpecialProb β) p.1 p.2 t) :=
    summable_prod_of_bound
      (fun i j ↦ x ^ i * y ^ j * twoTypeMasterRhs (1 / 4) 1 β (twoTypeSpecialProb β) i j t)
      (abs_nonneg x) (by linarith) (abs_nonneg y) (by linarith) (C := (4 + 2 * β) * B)
      fun i j ↦ by
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        exact (mul_le_mul_of_nonneg_left (abs_twoTypeMasterRhs_special_of_bdd hβ hB.le hbdd i j)
          (by positivity)).trans_eq (by ring)
  have hpde := twoTypeSpecialGenFun_pde (β := β) (one_add_quarter_mul_pos ht hx hy)
  have hx_eq : deriv (fun ξ ↦ twoTypeSpecialGenFun β ξ y t) x =
      deriv (fun ξ ↦ twoTypeGenFun (twoTypeSpecialProb β) ξ y t) x :=
    Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < 1 / 2 - |x|)] with ξ hξ
      have hξ' : |ξ| < 1 / 2 := by
        rw [Metric.mem_ball, Real.dist_eq] at hξ; linarith [abs_sub_abs_le_abs_sub ξ x]
      exact (twoTypeGenFun_twoTypeSpecialProb hβ ht (quarter_mul_abs_add_lt ht hξ' hy)).symm
  have hy_eq : deriv (fun η ↦ twoTypeSpecialGenFun β x η t) y =
      deriv (fun η ↦ twoTypeGenFun (twoTypeSpecialProb β) x η t) y :=
    Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [Metric.ball_mem_nhds y (by linarith : 0 < 1 / 2 - |y|)] with η hη
      have hη' : |η| < 1 / 2 := by
        rw [Metric.mem_ball, Real.dist_eq] at hη; linarith [abs_sub_abs_le_abs_sub η y]
      exact (twoTypeGenFun_twoTypeSpecialProb hβ ht (quarter_mul_abs_add_lt ht hx hη')).symm
  have hmaster := tsum_twoTypeMasterRhs_eq_of_bdd_const (1 / 4) 1 β (twoTypeSpecialProb β)
    hB hbdd (by linarith : |x| < 1) (by linarith : |y| < 1)
  have htsum_eq : (∑' p : ℕ × ℕ, x ^ p.1 * y ^ p.2 *
      twoTypeMasterRhs (1 / 4) 1 β (twoTypeSpecialProb β) p.1 p.2 t) =
      deriv (fun τ ↦ twoTypeSpecialGenFun β x y τ) t := by
    rw [hmaster, ← hx_eq, ← hy_eq,
      twoTypeGenFun_twoTypeSpecialProb hβ ht (quarter_mul_abs_add_lt ht hx hy)]
    linarith [hpde]
  rw [← htsum_eq]
  exact hs_rhs.hasSum

/-- Exact joint distribution `twoTypeSpecialProb β` solves the two-type master equation
`\eqref{master_long}` (`main.tex:501-505`) for $r = 1/4$, $\gamma = 1$, and $\beta > 0$. -/
theorem isTwoTypeBranchingSol_twoTypeSpecialProb {β : ℝ} (hβ : 0 < β) :
    IsTwoTypeBranchingSol (1 / 4) 1 β (twoTypeSpecialProb β) := by
  rw [isTwoTypeBranchingSol_def]
  intro m n t ht
  obtain ⟨B, C, ρ, hB, hC, hρ_pos, hρ_lt, hbdd, hderiv_bd⟩ :=
    abs_specialProb_and_deriv_le hβ ht
  have heq_t : specialProbDeriv β m n t =
      twoTypeMasterRhs (1 / 4) 1 β (twoTypeSpecialProb β) m n t :=
    eq_of_hasSum_pow2d_eq
      (a := fun i j ↦ specialProbDeriv β i j t)
      (b := fun i j ↦ twoTypeMasterRhs (1 / 4) 1 β (twoTypeSpecialProb β) i j t)
      (f := fun x y ↦ deriv (fun τ ↦ twoTypeSpecialGenFun β x y τ) t)
      (by norm_num : (0 : ℝ) < 1 / 2)
      (fun x y hx hy ↦ hasSum_specialProbDeriv_eq_deriv_genFun hβ ht hC hρ_pos hρ_lt hderiv_bd
        hx hy)
      (fun x y hx hy ↦ hasSum_twoTypeMasterRhs_special_eq_deriv_genFun hβ ht hB hbdd hx hy)
      m n
  rw [← heq_t]
  exact (hasDerivAt_twoTypeSpecialProb β m n (by linarith)).hasDerivWithinAt

/-- Generating function `twoTypeGenFun (twoTypeSpecialProb β)` satisfies the first-order PDE
`\eqref{P-eq}` (`main.tex:509-516`) on the open polydisc $\{|x| < 1,\, |y| < 1,\, t > 0\}$ for
$r = 1/4$, $\gamma = 1$, and $\beta > 0$. -/
theorem isTwoTypeGenFunPDE_twoTypeGenFun_twoTypeSpecialProb {β : ℝ} (hβ : 0 < β) :
    IsTwoTypeGenFunPDE (1 / 4) 1 β {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ |p.2.1| < 1 ∧ 0 < p.2.2}
      (twoTypeGenFun (twoTypeSpecialProb β)) :=
  isTwoTypeGenFunPDE_twoTypeGenFun_of_sol _ _ _ _ (isTwoTypeBranchingSol_twoTypeSpecialProb hβ)
    fun m n _ ht ↦ abs_twoTypeSpecialProb_le_one hβ ht m n

end Papers.arxiv_2101_04498

end
