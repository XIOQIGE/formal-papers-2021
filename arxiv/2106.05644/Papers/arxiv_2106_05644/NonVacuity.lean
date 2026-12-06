module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Zirui Zhou, Anthony
   Man-Cho So, "Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power
   Method", arXiv:2106.05644, https://arxiv.org/abs/2106.05644. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05644.Defs
public import Papers.arxiv_2106_05644.ContractionAndTail
public import Papers.arxiv_2106_05644.Concentration
public import Papers.arxiv_2106_05644.Recovery
public import Papers.arxiv_2106_05644.SparseSolver

import Papers.arxiv_2106_05644.Projection
import Papers.arxiv_2106_05644.TimeComplexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

This module establishes intended-domain joint non-vacuity for the exact recovery and
time-complexity guarantees of `arXiv:2106.05644v1` (Wang–Liu–Zhou–So) under standard Lean axioms:

- `exists_sbm_recovery_instance`: for every valid parameter tuple `(K, α, β)` satisfying
  `2 ≤ K`, `0 < β`, and `√K < √α - √β`, constructs a balanced size `n`, a genuine symmetric SBM
  probability space `(Ω, P, Hstar, A)` with `p = α log n / n`, `q = β log n / n`,
  `ppmThresholdN < n`, and a strictly unbalanced corrupted initialization
  `H₀ ∈ clusteringMatrices n K \ discreteFeasibleSet n K` satisfying `partialRecoveryCond`, on
  which the solver recovery and time-complexity probability exceeds `1 / 2`.
- `exists_intended_sbm_recovery_instance`: specializes this witness at concrete
  `(K = 3, α = 20, β = 1)`.

## Main declarations

- `Papers.arxiv_2106_05644.exists_sbm_recovery_instance`
- `Papers.arxiv_2106_05644.exists_intended_sbm_recovery_instance`

## Source correspondence

- `PPM.tex`, and `\label{coro:time}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix MeasureTheory Optimization.MinCostAssignment ProbabilityTheory Real
open scoped BigOperators Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

private theorem beta_lt_alpha_nv {K : ℕ} (hK : 0 < K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) : β < α := by
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hsqrt_lt : Real.sqrt β < Real.sqrt α := by linarith
  exact (Real.sqrt_lt_sqrt_iff hβ.le).mp hsqrt_lt

private theorem alpha_log_div_mem_Icc {n : ℕ} (hn_pos : 0 < n) {α : ℝ} (hα : 0 < α)
    (hn_ge : 4 * α ^ 2 ≤ (n : ℝ)) :
    α * Real.log n / n ∈ Set.Icc (0 : ℝ) 1 := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
  refine ⟨div_nonneg (mul_nonneg hα.le hlog_nn) hnR_pos.le, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR_pos
  have hlog_le : Real.log n ≤ 2 * Real.sqrt n := by
    have hlog_sqrt : Real.log n = 2 * Real.log (Real.sqrt n) := by
      calc
        Real.log n = Real.log (Real.sqrt n ^ 2) := by rw [Real.sq_sqrt hnR_pos.le]
        _ = 2 * Real.log (Real.sqrt n) := by rw [Real.log_pow]; norm_num
    rw [hlog_sqrt]
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have htwo_alpha : 2 * α ≤ Real.sqrt n := by
    have hsq : (2 * α) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnR_pos.le]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg n) hsq
  have hprod : α * Real.log n ≤ n := by
    calc
      α * Real.log n ≤ α * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left hlog_le hα.le
      _ = (2 * α) * Real.sqrt n := by ring
      _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right htwo_alpha (Real.sqrt_nonneg n)
      _ = n := Real.mul_self_sqrt hnR_pos.le
  exact (div_le_one hnR_pos).mpr hprod

private theorem exists_corrupted_init {n K : ℕ} (hn_pos : 0 < n) (hK : 2 ≤ K)
    (fstar : Fin n → Fin K) (hfstar : IsFeasibleAssignment (fun _ ↦ n / K) fstar) :
    ∃ H₀ : Matrix (Fin n) (Fin K) ℝ,
      H₀ ∈ clusteringMatrices n K ∧ H₀ ∉ discreteFeasibleSet n K ∧
        ‖H₀ - (assignmentMatrix fstar : Matrix (Fin n) (Fin K) ℝ) *
          (1 : Matrix (Fin K) (Fin K) ℝ)‖ = Real.sqrt 2 := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let k₀ : Fin K := fstar i₀
  let k₁ : Fin K := ⟨(k₀.val + 1) % K, Nat.mod_lt _ hK_pos⟩
  have hk01 : k₁ ≠ k₀ := by
    intro heq
    have hval : (k₀.val + 1) % K = k₀.val := congrArg Fin.val heq
    have hk0_lt : k₀.val < K := k₀.isLt
    by_cases hlast : k₀.val + 1 = K
    · rw [hlast, Nat.mod_self] at hval
      omega
    · have hlt : k₀.val + 1 < K := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval
      omega
  let f₀ : Fin n → Fin K := fun i ↦ if i = i₀ then k₁ else fstar i
  let H₀ : Matrix (Fin n) (Fin K) ℝ := assignmentMatrix f₀
  refine ⟨H₀, mem_clusteringMatrices_iff_exists_assign.mpr ⟨f₀, fun i k ↦ by
      simp [H₀, assignmentMatrix_apply]⟩, ?_, ?_⟩
  · intro hmem
    have hcol := (mem_discreteFeasibleSet_iff.mp hmem).2.1 k₀
    have hsum_f0 : ∑ i : Fin n, H₀ i k₀ =
        ((Finset.univ.filter fun i : Fin n ↦ f₀ i = k₀).card : ℝ) := by
      simp only [H₀, assignmentMatrix_apply, Finset.sum_boole]
    have hsum_fstar : ((Finset.univ.filter fun i : Fin n ↦ fstar i = k₀).card : ℝ) =
        ((n / K : ℕ) : ℝ) := by
      have hfcol : ∑ i : Fin n,
          (assignmentMatrix fstar : Matrix (Fin n) (Fin K) ℝ) i k₀ = ((n / K : ℕ) : ℝ) :=
        hfstar.assignmentMatrix_col_sum k₀
      simpa [assignmentMatrix_apply, Finset.sum_boole] using hfcol
    have hfilt_eq : (Finset.univ.filter fun i : Fin n ↦ f₀ i = k₀) =
        (Finset.univ.filter fun i : Fin n ↦ fstar i = k₀).erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, f₀]
      by_cases hi : i = i₀
      · subst hi; simp [hk01]
      · simp [hi]
    have hi0_mem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ fstar i = k₀ := by simp [k₀]
    rw [hsum_f0, hfilt_eq, Finset.card_erase_of_mem hi0_mem] at hcol
    have hcard_ge : 1 ≤ (Finset.univ.filter fun i : Fin n ↦ fstar i = k₀).card :=
      Finset.card_pos.mpr ⟨i₀, hi0_mem⟩
    have hcast : (((Finset.univ.filter fun i : Fin n ↦ fstar i = k₀).card - 1 : ℕ) : ℝ) =
        ((Finset.univ.filter fun i : Fin n ↦ fstar i = k₀).card : ℝ) - 1 := by
      rw [Nat.cast_sub hcard_ge, Nat.cast_one]
    rw [hcast, hsum_fstar] at hcol
    linarith
  · have hsq :
        ‖H₀ - (assignmentMatrix fstar : Matrix (Fin n) (Fin K) ℝ) *
          (1 : Matrix (Fin K) (Fin K) ℝ)‖ ^ 2 = 2 := by
      rw [Matrix.mul_one, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      have hterm : ∀ i : Fin n,
          ∑ k : Fin K,
            (H₀ - (assignmentMatrix fstar : Matrix (Fin n) (Fin K) ℝ)) i k *
              (H₀ - (assignmentMatrix fstar : Matrix (Fin n) (Fin K) ℝ)) i k =
            if i = i₀ then (2 : ℝ) else 0 := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          have hk0_eq : fstar i₀ = k₀ := rfl
          have hrow : ∀ k : Fin K,
              (H₀ - (assignmentMatrix fstar : Matrix (Fin n) (Fin K) ℝ)) i₀ k *
                (H₀ - (assignmentMatrix fstar : Matrix (Fin n) (Fin K) ℝ)) i₀ k =
                if k = k₀ ∨ k = k₁ then (1 : ℝ) else 0 := fun k ↦ by
            simp only [Matrix.sub_apply, H₀, assignmentMatrix_apply, f₀, hk0_eq, ↓reduceIte]
            by_cases hk0 : k = k₀
            · subst hk0; simp [hk01]
            · by_cases hk1 : k = k₁
              · subst hk1; simp [hk01.symm]
              · simp [hk0, hk1, Ne.symm hk0, Ne.symm hk1]
          simp_rw [hrow]
          have hpair : ∑ k : Fin K, (if k = k₀ ∨ k = k₁ then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun k : Fin K ↦ k = k₀ ∨ k = k₁).card : ℝ) := by
            simp [Finset.sum_boole]
          have hfilt : (Finset.univ.filter fun k : Fin K ↦ k = k₀ ∨ k = k₁) = {k₀, k₁} := by
            ext k; simp
          rw [hpair, hfilt, Finset.card_pair hk01.symm]
          simp
        · simp only [Matrix.sub_apply, H₀, assignmentMatrix_apply, f₀, hi, ↓reduceIte, sub_self,
            mul_zero, Finset.sum_const_zero]
      simp_rw [hterm]
      simp
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [hsq, Real.sq_sqrt (by norm_num)]

/-- **Parametric intended-domain joint non-vacuity**: for every valid parameter tuple
`(K, α, β)` satisfying `2 ≤ K`, `0 < β`, and `√K < √α - √β`, there exist a balanced graph size `n`,
a genuine symmetric SBM probability space `(Ω, P, Hstar, A)` with `p = α log n / n`,
`q = β log n / n`, `ppmThresholdN < n`, and a strictly unbalanced corrupted initialization
`H₀ ∈ clusteringMatrices n K \ discreteFeasibleSet n K` satisfying `partialRecoveryCond`, on which
both the recovery and time-complexity probability bounds exceed `1 / 2`. -/
theorem exists_sbm_recovery_instance {K : ℕ} (hK : 2 ≤ K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    ∃ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (p q : ℝ)
      (Hstar H₀ : Matrix (Fin n) (Fin K) ℝ) (A : Ω → Matrix (Fin n) (Fin n) ℝ),
      2 ≤ n ∧ K ∣ n ∧
      IsSymmetricSBM P p q Hstar A ∧
      p = α * Real.log n / n ∧ q = β * Real.log n / n ∧
      ppmThresholdN K α β (ppmGamma K α β) (ppmC₁ α) < n ∧
      H₀ ∉ discreteFeasibleSet n K ∧
      partialRecoveryCond H₀ Hstar (ppmTheta K α β (ppmGamma K α β)) ∧
      (1 / 2 : ℝ) <
        1 - (n : ℝ) ^ (-(3 : ℝ)) - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) -
          2 * (n : ℝ) ^ (1 - (α + ((K : ℝ) - 1) * β) / K) ∧
      (1 / 2 : ℝ) <
        P.real {ω | ∀ G₀ : Matrix (Fin n) (Fin K) ℝ,
          partialRecoveryCond G₀ Hstar (ppmTheta K α β (ppmGamma K α β)) →
          ∃ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix ∧
            let res :=
              runPpmSolver (lt_of_lt_of_le (by decide) hK)
                (adjOfMatrix (A ω)) G₀ (ppmTotalIters n - 1)
            res.1 = Hstar * Q ∧
              (res.2 : ℝ) ≤
                910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
                  (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hβα : β < α := beta_lt_alpha_nv hK_pos hβ hthr
  have hα : 0 < α := hβ.trans hβα
  set γ : ℝ := ppmGamma K α β
  set c₁ : ℝ := ppmC₁ α
  set c₂ : ℝ := ppmC₂ K α β
  set θ : ℝ := ppmTheta K α β γ
  have hγ_pos : 0 < γ := ppmGamma_pos hK_pos hβ hthr
  have hc₁_pos : 0 < c₁ := ppmC₁_pos hα
  have hc₂_pos : 0 < c₂ := ppmC₂_pos hK_pos hthr
  have hθ_eq : θ = (1 / 4 : ℝ) * (γ * Real.sqrt K / (16 * (α - β))) :=
    ppmTheta_ppmGamma_eq hK hβ hthr
  have hθ_pos : 0 < θ := by
    rw [hθ_eq]
    have hsub : 0 < α - β := sub_pos.mpr hβα
    have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
    positivity
  set c₃ : ℝ := (α + ((K : ℝ) - 1) * β) / K - 1
  have hc₃_pos : 0 < c₃ := by
    have hlt := one_sub_avgDeg_lt_zero hK hβ hthr
    dsimp [c₃]
    linarith
  set c : ℝ := min (min (3 : ℝ) c₂) c₃
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set R : ℝ := max (max (ppmThresholdN K α β γ c₁) (max (4 * α ^ 2) (2 / θ ^ 2)))
    (max (2 : ℝ) ((2 * (3 + (K : ℝ))) ^ (1 / c)))
  obtain ⟨m, hm⟩ := exists_nat_gt (R / (K : ℝ) + 1)
  have hm_pos : 0 < m := by
    have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hR_pos : 0 < R :=
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h1 : (1 : ℝ) < (m : ℝ) := lt_trans (by linarith [div_pos hR_pos hKR_pos]) hm
    exact Nat.cast_pos.mp (lt_trans zero_lt_one h1)
  set n : ℕ := K * m
  have hdvd : K ∣ n := dvd_mul_right K m
  have hn_gt_R : R < (n : ℝ) := by
    have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hKm : R + (K : ℝ) < (K : ℝ) * (m : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hm hKR_pos
      have heq : (K : ℝ) * (R / (K : ℝ) + 1) = R + (K : ℝ) := by
        field_simp [hKR_pos.ne']
      linarith
    have hn_cast : (n : ℝ) = (K : ℝ) * (m : ℝ) := by exact_mod_cast (rfl : n = K * m)
    linarith
  have hn_thr : ppmThresholdN K α β γ c₁ < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn_gt_R
  have hn_alpha : 4 * α ^ 2 ≤ (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn_gt_R.le)
  have hn_beta : 4 * β ^ 2 ≤ (n : ℝ) := by nlinarith
  have hn_theta : 2 / θ ^ 2 < (n : ℝ) :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      hn_gt_R
  have hn_gt2 : (2 : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn_gt_R
  have hn_ge2 : 2 ≤ n := by exact_mod_cast hn_gt2.le
  have hn_pos : 0 < n := by omega
  have hn_pow : (2 * (3 + (K : ℝ))) ^ (1 / c) < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn_gt_R
  set p : ℝ := α * Real.log n / n
  set q : ℝ := β * Real.log n / n
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := alpha_log_div_mem_Icc hn_pos hα hn_alpha
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := alpha_log_div_mem_Icc hn_pos hβ hn_beta
  obtain ⟨Hstar, hHstar_disc⟩ := discreteFeasibleSet_nonempty hK_pos hdvd
  have hHstar_bal : Hstar ∈ balancedClusteringMatrices n K := by
    rwa [← discreteFeasibleSet_eq_balancedClusteringMatrices]
  obtain ⟨fstar, hfstar, rfl⟩ :=
    mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mp hHstar_disc
  obtain ⟨H₀, hH₀_clust, hH₀_not_disc, hH₀_norm⟩ :=
    exists_corrupted_init hn_pos hK fstar hfstar
  have hH₀_dist :
      ‖H₀ - (assignmentMatrix fstar : Matrix (Fin n) (Fin K) ℝ) *
        (1 : Matrix (Fin K) (Fin K) ℝ)‖ ≤ θ * Real.sqrt n := by
    rw [hH₀_norm]
    have hlt : 2 < θ ^ 2 * (n : ℝ) := (div_lt_iff₀' (by positivity)).mp hn_theta
    have hsq : (Real.sqrt 2) ^ 2 ≤ (θ * Real.sqrt n) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact hlt.le
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have h1_perm : (1 : Matrix (Fin K) (Fin K) ℝ).IsPermutationMatrix :=
    (Matrix.isPermutationMatrix_def _).mpr ⟨1, Matrix.permMatrix_one.symm⟩
  have hpartial : partialRecoveryCond H₀ (assignmentMatrix fstar) θ :=
    partialRecoveryCond_iff.mpr ⟨hH₀_clust, 1, h1_perm, hH₀_dist⟩
  obtain ⟨Ω, hM, P, A, hSBM⟩ := exists_isSymmetricSBM hn_ge2 hK hp_mem hq_mem hHstar_bal
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnc : 2 * (3 + (K : ℝ)) < (n : ℝ) ^ c := by
    have h1 : ((2 * (3 + (K : ℝ))) ^ (1 / c)) ^ c = 2 * (3 + (K : ℝ)) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc_pos.ne', Real.rpow_one]
    rw [← h1]
    exact Real.rpow_lt_rpow (by positivity) hn_pow hc_pos
  have hc_le_3 : c ≤ 3 := (min_le_left (min (3 : ℝ) c₂) c₃).trans (min_le_left 3 c₂)
  have hc_le_c₂ : c ≤ c₂ := (min_le_left (min (3 : ℝ) c₂) c₃).trans (min_le_right 3 c₂)
  have hc_le_c₃ : c ≤ c₃ := min_le_right (min (3 : ℝ) c₂) c₃
  have hprob_gt_half :
      (1 / 2 : ℝ) <
        1 - (n : ℝ) ^ (-(3 : ℝ)) - (K : ℝ) * (n : ℝ) ^ (-c₂) -
          2 * (n : ℝ) ^ (1 - (α + ((K : ℝ) - 1) * β) / K) := by
    have h3_le : (n : ℝ) ^ (-(3 : ℝ)) ≤ (n : ℝ) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hn_gt_one.le (by linarith)
    have hc₂_le : (n : ℝ) ^ (-c₂) ≤ (n : ℝ) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hn_gt_one.le (by linarith)
    have hc₃_le : (n : ℝ) ^ (-c₃) ≤ (n : ℝ) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hn_gt_one.le (by linarith)
    have hneg_c₃ : 1 - (α + ((K : ℝ) - 1) * β) / K = -c₃ := by dsimp [c₃]; ring
    have hn_inv : (3 + (K : ℝ)) * (n : ℝ) ^ (-c) < 1 / 2 := by
      have hnc_pos : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos (lt_trans zero_lt_one hn_gt_one) c
      rw [Real.rpow_neg (lt_trans zero_lt_one hn_gt_one).le]
      rw [mul_inv_lt_iff₀ hnc_pos]
      linarith
    have herr_lt :
        (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-c₂) +
            2 * (n : ℝ) ^ (1 - (α + ((K : ℝ) - 1) * β) / K) < 1 / 2 := by
      rw [hneg_c₃]
      calc
        (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-c₂) + 2 * (n : ℝ) ^ (-c₃)
            ≤ (n : ℝ) ^ (-c) + (K : ℝ) * (n : ℝ) ^ (-c) + 2 * (n : ℝ) ^ (-c) := by gcongr
        _ = (3 + (K : ℝ)) * (n : ℝ) ^ (-c) := by ring
        _ < 1 / 2 := hn_inv
    linarith
  have hexp_bound := coro_time_explicit hSBM hβ hthr rfl rfl hn_thr
  have hsub_ev :
      {ω | ∀ G₀ : Matrix (Fin n) (Fin K) ℝ, ∀ Q : Matrix (Fin K) (Fin K) ℝ,
        G₀ ∈ clusteringMatrices n K → Q.IsPermutationMatrix →
        ‖G₀ - assignmentMatrix fstar * Q‖ ≤ θ * Real.sqrt n →
        let res :=
          runPpmSolver (lt_of_lt_of_le (by decide) hSBM.two_le_K)
            (adjOfMatrix (A ω)) G₀ (ppmTotalIters n - 1)
        res.1 = assignmentMatrix fstar * Q ∧
          (res.2 : ℝ) ≤
            910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
              (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} ⊆
      {ω | ∀ G₀ : Matrix (Fin n) (Fin K) ℝ,
        partialRecoveryCond G₀ (assignmentMatrix fstar) θ →
        ∃ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix ∧
          let res :=
            runPpmSolver (lt_of_lt_of_le (by decide) hK)
              (adjOfMatrix (A ω)) G₀ (ppmTotalIters n - 1)
          res.1 = assignmentMatrix fstar * Q ∧
            (res.2 : ℝ) ≤
              910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
                (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} := by
    intro ω hω G₀ hinit
    obtain ⟨hG₀, Q, hQ, hdist⟩ := partialRecoveryCond_iff.mp hinit
    obtain ⟨hrec, hcost⟩ := hω G₀ Q hG₀ hQ hdist
    exact ⟨Q, hQ, hrec, hcost⟩
  have : IsProbabilityMeasure P := hSBM.isProbabilityMeasure
  exact ⟨n, Ω, hM, P, p, q, assignmentMatrix fstar, H₀, A, hn_ge2, hdvd, hSBM, rfl, rfl, hn_thr,
    hH₀_not_disc, hpartial, hprob_gt_half,
    lt_of_lt_of_le hprob_gt_half
      (hexp_bound.trans (measureReal_mono hsub_ev (measure_ne_top P _)))⟩

/-- **Concrete intended-domain joint non-vacuity at `(K = 3, α = 20, β = 1)`**: witnesses
non-degenerate `n`, balanced `Hstar`, symmetric SBM `(Ω, P, A)`, threshold `ppmThresholdN < n`,
strictly unbalanced initialization `H₀ ∈ clusteringMatrices n 3 \ discreteFeasibleSet n 3`
satisfying `partialRecoveryCond`, and solver success probability strictly above `1 / 2`. -/
theorem exists_intended_sbm_recovery_instance :
    ∃ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (p q : ℝ)
      (Hstar H₀ : Matrix (Fin n) (Fin 3) ℝ) (A : Ω → Matrix (Fin n) (Fin n) ℝ),
      2 ≤ n ∧ 3 ∣ n ∧
      IsSymmetricSBM P p q Hstar A ∧
      p = 20 * Real.log n / n ∧ q = 1 * Real.log n / n ∧
      ppmThresholdN 3 20 1 (ppmGamma 3 20 1) (ppmC₁ 20) < n ∧
      H₀ ∉ discreteFeasibleSet n 3 ∧
      partialRecoveryCond H₀ Hstar (ppmTheta 3 20 1 (ppmGamma 3 20 1)) ∧
      (1 / 2 : ℝ) <
        P.real {ω | ∀ G₀ : Matrix (Fin n) (Fin 3) ℝ,
          partialRecoveryCond G₀ Hstar (ppmTheta 3 20 1 (ppmGamma 3 20 1)) →
          ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsPermutationMatrix ∧
            let res :=
              runPpmSolver (by decide : 0 < 3)
                (adjOfMatrix (A ω)) G₀ (ppmTotalIters n - 1)
            res.1 = Hstar * Q ∧
              (res.2 : ℝ) ≤
                910 * (((3 : ℝ) ^ 2 + 3 * 20 + 3 * ((3 : ℝ) - 1) * 1) *
                  (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} := by
  have hthr : Real.sqrt 3 < Real.sqrt 20 - Real.sqrt 1 := by
    have hsqrt3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt20 : 4 < Real.sqrt 20 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [Real.sqrt_one]
    linarith
  obtain ⟨n, Ω, hM, P, p, q, Hstar, H₀, A, hn2, hdvd, hSBM, hp, hq, hthrN, hnot, hpart, _, hprob⟩ :=
    exists_sbm_recovery_instance (by decide : 2 ≤ 3) (by norm_num : (0 : ℝ) < 1) hthr
  exact ⟨n, Ω, hM, P, p, q, Hstar, H₀, A, hn2, hdvd, hSBM, hp, hq, hthrN, hnot, hpart, hprob⟩

end NonVacuity

end Papers.arxiv_2106_05644
