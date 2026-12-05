module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.SpecialPerturbation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Quantum Phase Estimation (Corollary 2) and Robust Phase Estimation (Appendix G)

This module proves Corollary 2 (improved Quantum Phase Estimation step-size, Trotter number, and
circuit-depth scaling under the special-perturbation hypothesis of Lemma 3) and the Appendix G
analysis of Robust Phase Estimation under Trotterized evolution from Changhao Yi and Elizabeth
Crosson, *Spectral Analysis of Product Formulas for Quantum Simulation* (`arXiv:2102.12655`),
unconditionally under standard Lean axioms.

## Main results

* `qpe_trotter_scaling`: Corollary 2 (`main.tex:379-387`), explicit Trotter step size `δt`,
  step count `L`, and QPE circuit depth ensuring `|Ẽ_k - E_k| * t₀ ≤ ξ`.
* `rpeAlpha`, `rpeBeta`, `rpe_exact_probs`, `rpe_tan_identity`, `rpe_trotter_prob_bounds`,
  `rpe_trotter_phase_diff_bound`: Appendix G (`main.tex:725-773`) analysis of Robust Phase
  Estimation under Trotterized evolution.
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator

section Corollary2QPE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma qpe_trotter_arith {g N cH cA cB t₀ ξ K c_dt δt : ℝ} {L : ℕ}
    (hN1 : 1 ≤ N) (hcH : 0 ≤ cH) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (ht₀ : 0 < t₀) (hξ : 0 < ξ) (hξ_le : ξ ≤ t₀) (hg_pos : 0 < g)
    (hK : K = cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB) + 1)
    (hc_dt : c_dt = min (1 / (32 * (cH + cA + cB + 1))) (1 / Real.sqrt K))
    (hδt : δt = (c_dt / N) * Real.sqrt (ξ / t₀) * min 1 g)
    (hL : L = Nat.ceil (t₀ / δt)) :
    0 < δt ∧
    δt ≤ 1 / (32 * (cH + cA + cB + 1) * N) ∧
    δt ≤ 1 ∧
    (cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
      N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2) * t₀ ≤ ξ ∧
    (L : ℝ) ≤ (1 / c_dt) * (N * Real.sqrt (t₀ ^ 3 / ξ) * max 1 (1 / g)) + 1 ∧
    (L : ℝ) / ξ ≤
      (1 / c_dt) * (Real.sqrt (N ^ 3 * t₀ ^ 3 / ξ ^ 3) * max 1 (1 / g)) + 1 / ξ := by
  have hK_ge1 : 1 ≤ K := by
    have h1 : 0 ≤ cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB) := by
      positivity
    linarith
  have hK_pos : 0 < K := by linarith
  have hN_pos : 0 < N := by linarith
  have hc_pos : 0 < c_dt := by
    rw [hc_dt]; exact lt_min (by positivity) (by positivity)
  have hmin_pos : 0 < min 1 g := lt_min zero_lt_one hg_pos
  have hsqrt_pos : 0 < Real.sqrt (ξ / t₀) := Real.sqrt_pos.mpr (div_pos hξ ht₀)
  have hδt_pos : 0 < δt := by
    rw [hδt]; exact mul_pos (mul_pos (div_pos hc_pos hN_pos) hsqrt_pos) hmin_pos
  have hsqrt_le1 : Real.sqrt (ξ / t₀) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (div_le_one ht₀).mpr hξ_le
  have hmin_le1 : min 1 g ≤ 1 := min_le_left _ _
  have hc_le1 : c_dt ≤ 1 / (32 * (cH + cA + cB + 1)) := by rw [hc_dt]; exact min_le_left _ _
  have hc_leK : c_dt ≤ 1 / Real.sqrt K := by rw [hc_dt]; exact min_le_right _ _
  have hδt_le_small : δt ≤ 1 / (32 * (cH + cA + cB + 1) * N) := by
    rw [hδt]
    have h1 : (c_dt / N) * Real.sqrt (ξ / t₀) * min 1 g ≤ (c_dt / N) * 1 * 1 := by
      have ha : (c_dt / N) * Real.sqrt (ξ / t₀) ≤ (c_dt / N) * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le1 (div_nonneg hc_pos.le hN_pos.le)
      exact mul_le_mul ha hmin_le1 hmin_pos.le
        (mul_nonneg (div_nonneg hc_pos.le hN_pos.le) zero_le_one)
    calc
      (c_dt / N) * Real.sqrt (ξ / t₀) * min 1 g ≤ (c_dt / N) * 1 * 1 := h1
      _ = c_dt / N := by ring
      _ ≤ (1 / (32 * (cH + cA + cB + 1))) / N := div_le_div_of_nonneg_right hc_le1 hN_pos.le
      _ = 1 / (32 * (cH + cA + cB + 1) * N) := div_div _ _ _
  have hδt_le1 : δt ≤ 1 := by
    have hden : 1 ≤ 32 * (cH + cA + cB + 1) * N := by nlinarith
    exact hδt_le_small.trans ((div_le_one (by linarith)).mpr hden)
  have hmin_max : (min 1 g) ^ 2 * max 1 (1 / g ^ 2) = 1 := by
    by_cases hg1 : 1 ≤ g
    · have h1 : min 1 g = 1 := min_eq_left hg1
      have h2 : max 1 (1 / g ^ 2) = 1 := max_eq_left
        ((div_le_one (pow_pos hg_pos 2)).mpr (by nlinarith))
      rw [h1, h2]; norm_num
    · push Not at hg1
      have h1 : min 1 g = g := min_eq_right hg1.le
      have h2 : max 1 (1 / g ^ 2) = 1 / g ^ 2 := max_eq_right
        ((one_le_div (pow_pos hg_pos 2)).mpr (by nlinarith))
      rw [h1, h2]; field_simp [hg_pos.ne']
  have hsq_K : c_dt ^ 2 * K ≤ 1 := by
    have h1 : c_dt ^ 2 ≤ (1 / Real.sqrt K) ^ 2 := pow_le_pow_left₀ hc_pos.le hc_leK 2
    rw [div_pow, one_pow, Real.sq_sqrt hK_pos.le] at h1
    calc
      c_dt ^ 2 * K ≤ (1 / K) * K := mul_le_mul_of_nonneg_right h1 hK_pos.le
      _ = 1 := by field_simp [hK_pos.ne']
  have hcoeff : cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB) ≤ K := by
    linarith
  have hδt_sq : N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2) = c_dt ^ 2 * (ξ / t₀) := by
    have hsq : Real.sqrt (ξ / t₀) ^ 2 = ξ / t₀ := Real.sq_sqrt (div_nonneg hξ.le ht₀.le)
    calc
      N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2)
          = c_dt ^ 2 * (N ^ 2 / N ^ 2) * Real.sqrt (ξ / t₀) ^ 2 *
              ((min 1 g) ^ 2 * max 1 (1 / g ^ 2)) := by rw [hδt]; ring
      _ = c_dt ^ 2 * 1 * (ξ / t₀) * 1 := by
          rw [div_self (pow_ne_zero 2 hN_pos.ne'), hsq, hmin_max]
      _ = c_dt ^ 2 * (ξ / t₀) := by ring
  have henergy_arith :
      (cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
        N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2) * t₀ ≤ ξ := by
    have hbound :
        (cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
          N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2) ≤ ξ / t₀ := by
      calc
        (cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
            N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2)
            = (cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
                (N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2)) := by ring
        _ ≤ K * (c_dt ^ 2 * (ξ / t₀)) := by
            rw [hδt_sq]
            exact mul_le_mul_of_nonneg_right hcoeff
              (mul_nonneg (sq_nonneg c_dt) (div_nonneg hξ.le ht₀.le))
        _ = (c_dt ^ 2 * K) * (ξ / t₀) := by ring
        _ ≤ 1 * (ξ / t₀) := mul_le_mul_of_nonneg_right hsq_K (div_nonneg hξ.le ht₀.le)
        _ = ξ / t₀ := one_mul _
    calc
      (cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB)) *
          N ^ 2 * δt ^ 2 * max 1 (1 / g ^ 2) * t₀
          ≤ (ξ / t₀) * t₀ := mul_le_mul_of_nonneg_right hbound ht₀.le
      _ = ξ := div_mul_cancel₀ ξ ht₀.ne'
  have hinv_min : (min 1 g)⁻¹ = max 1 (1 / g) := by
    by_cases hg1 : 1 ≤ g
    · rw [min_eq_left hg1, inv_one, max_eq_left ((div_le_one hg_pos).mpr hg1)]
    · push Not at hg1
      rw [min_eq_right hg1.le, one_div, max_eq_right (one_le_inv₀ hg_pos |>.mpr hg1.le)]
  have hratio : t₀ / δt = (1 / c_dt) * (N * Real.sqrt (t₀ ^ 3 / ξ) * max 1 (1 / g)) := by
    have hsqrt_eq : t₀ / Real.sqrt (ξ / t₀) = Real.sqrt (t₀ ^ 3 / ξ) := by
      calc
        t₀ / Real.sqrt (ξ / t₀) = Real.sqrt (t₀ ^ 2) / Real.sqrt (ξ / t₀) := by
          rw [Real.sqrt_sq ht₀.le]
        _ = Real.sqrt (t₀ ^ 2 / (ξ / t₀)) := (Real.sqrt_div (sq_nonneg t₀) _).symm
        _ = Real.sqrt (t₀ ^ 3 / ξ) := by congr 1; field_simp [ht₀.ne', hξ.ne']
    calc
      t₀ / δt = (1 / c_dt) * N * (t₀ / Real.sqrt (ξ / t₀)) * (min 1 g)⁻¹ := by
          rw [hδt]; field_simp [hc_pos.ne', hN_pos.ne', hsqrt_pos.ne', hmin_pos.ne']
      _ = (1 / c_dt) * (N * Real.sqrt (t₀ ^ 3 / ξ) * max 1 (1 / g)) := by
          rw [hsqrt_eq, hinv_min]; ring
  have hL_bound : (L : ℝ) ≤ (1 / c_dt) * (N * Real.sqrt (t₀ ^ 3 / ξ) * max 1 (1 / g)) + 1 := by
    rw [hL]
    have hceil : (Nat.ceil (t₀ / δt) : ℝ) ≤ t₀ / δt + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg ht₀.le hδt_pos.le)).le
    exact hceil.trans_eq (by rw [hratio])
  have hdepth : (L : ℝ) / ξ ≤
      (1 / c_dt) * (Real.sqrt (N ^ 3 * t₀ ^ 3 / ξ ^ 3) * max 1 (1 / g)) + 1 / ξ := by
    have hN_le : N * Real.sqrt (t₀ ^ 3 / ξ) / ξ ≤ Real.sqrt (N ^ 3 * t₀ ^ 3 / ξ ^ 3) := by
      have h1 : N * Real.sqrt (t₀ ^ 3 / ξ) / ξ = Real.sqrt (N ^ 2 * t₀ ^ 3 / ξ ^ 3) := by
        calc
          N * Real.sqrt (t₀ ^ 3 / ξ) / ξ
              = Real.sqrt (N ^ 2) * Real.sqrt (t₀ ^ 3 / ξ) / Real.sqrt (ξ ^ 2) := by
                rw [Real.sqrt_sq hN_pos.le, Real.sqrt_sq hξ.le]
          _ = Real.sqrt (N ^ 2 * (t₀ ^ 3 / ξ)) / Real.sqrt (ξ ^ 2) := by
                rw [← Real.sqrt_mul (sq_nonneg N)]
          _ = Real.sqrt ((N ^ 2 * (t₀ ^ 3 / ξ)) / ξ ^ 2) :=
                (Real.sqrt_div (mul_nonneg (sq_nonneg N) (div_nonneg (pow_nonneg ht₀.le 3) hξ.le))
                  _).symm
          _ = Real.sqrt (N ^ 2 * t₀ ^ 3 / ξ ^ 3) := by congr 1; field_simp [hξ.ne']
      rw [h1]
      apply Real.sqrt_le_sqrt
      have hN23 : N ^ 2 ≤ N ^ 3 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg N) hN1
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hN23 (pow_nonneg ht₀.le 3)) (pow_nonneg hξ.le 3)
    have hmax_nonneg : 0 ≤ max 1 (1 / g) := le_trans zero_le_one (le_max_left _ _)
    calc
      (L : ℝ) / ξ ≤ ((1 / c_dt) * (N * Real.sqrt (t₀ ^ 3 / ξ) * max 1 (1 / g)) + 1) / ξ :=
          div_le_div_of_nonneg_right hL_bound hξ.le
      _ = (1 / c_dt) * ((N * Real.sqrt (t₀ ^ 3 / ξ) / ξ) * max 1 (1 / g)) + 1 / ξ := by ring
      _ ≤ (1 / c_dt) * (Real.sqrt (N ^ 3 * t₀ ^ 3 / ξ ^ 3) * max 1 (1 / g)) + 1 / ξ :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hN_le hmax_nonneg)
            (div_nonneg zero_le_one hc_pos.le)) (le_refl _)
  exact ⟨hδt_pos, hδt_le_small, hδt_le1, henergy_arith, hL_bound, hdepth⟩

/-- **Corollary 2 (QPE Trotter Scaling, `main.tex:379-387`)**:
In the setting of Lemma 3 (`‖H‖ ≤ cH N`, `α ≤ cA N`, `β ≤ cB N` with `N ≥ 1`, `⟨ψ_k | V | ψ_k⟩ = 0`,
spectral gap `g > 0`), for any evolution time `t₀ > 0` and target QPE phase precision `ξ > 0`
(with `ξ ≤ t₀`, matching the QPE regime `ξ = O(2^{-l})`), choosing the explicit step size
`δt = (c_dt / N) * √(ξ / t₀) * min 1 g` (Eq. (20)) guarantees:
1. The Magnus small-step condition holds and `|Ẽ_k - E_k| * t₀ ≤ ξ`.
2. The Trotter step count `L = ⌈t₀ / δt⌉₊` satisfies `L = O(N √(t₀³ / ξ) max{1, 1/g})` (Eq. (21)).
3. The QPE repeated-`U` depth `L / ξ` (and with per-step width factor `≤ √N`) satisfies
   `O(√(N³ t₀³ / ξ³) max{1, 1/g})` (Eq. (22)). -/
theorem qpe_trotter_scaling {Γ : ℕ} {H : Fin Γ → Matrix ι ι ℂ}
    (hH : ∀ j, (H j).IsHermitian) {E_k g N cH cA cB t₀ ξ : ℝ} {ψ_k : EuclideanSpace ℂ ι}
    {k₀ : Fin (Fintype.card ι)}
    (hN1 : 1 ≤ N) (hcH : 0 ≤ cH) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hH_le : ‖hamiltonianSum H‖ ≤ cH * N)
    (hA_le : alphaParam H ≤ cA * N)
    (hB_le : betaParam H ≤ cB * N)
    (ht₀ : 0 < t₀) (hξ : 0 < ξ) (hξ_le : ξ ≤ t₀)
    (hψ_norm : ‖ψ_k‖ = 1)
    (hψ_eig : (hamiltonianSum H).toEuclideanLin ψ_k = (E_k : ℂ) • ψ_k)
    (hgap : HasSpectralGap (hamiltonianSum H) (Cslib.Quantum.pureState ψ_k) g)
    (hk₀ : (isHermitian_hamiltonianSum hH).eigenvalues₀ k₀ = E_k)
    (hoff : inner ℂ ψ_k ((firstOrderPerturb H).toEuclideanLin ψ_k) = 0) :
    let K : ℝ := cA ^ 2 + (1 / 3 : ℝ) * cB + (4 / 3 : ℝ) * (cA + cB) * (cH + cA + cB) + 1
    let c_dt : ℝ := min (1 / (32 * (cH + cA + cB + 1))) (1 / Real.sqrt K)
    let δt : ℝ := (c_dt / N) * Real.sqrt (ξ / t₀) * min 1 g
    let L : ℕ := Nat.ceil (t₀ / δt)
    0 < δt ∧
    δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32 ∧
    (∀ hHeff : (effectiveHamiltonian H δt).IsHermitian,
      |hHeff.eigenvalues₀ k₀ - E_k| * t₀ ≤ ξ) ∧
    (L : ℝ) ≤ (1 / c_dt) * (N * Real.sqrt (t₀ ^ 3 / ξ) * max 1 (1 / g)) + 1 ∧
    (L : ℝ) / ξ ≤
      (1 / c_dt) * (Real.sqrt (N ^ 3 * t₀ ^ 3 / ξ ^ 3) * max 1 (1 / g)) + 1 / ξ := by
  intro K c_dt δt L
  obtain ⟨hδt_pos, hδt_le_small, hδt_le1, henergy_arith, hL_bound, hdepth⟩ :=
    qpe_trotter_arith (K := K) (c_dt := c_dt) (δt := δt) (L := L)
      hN1 hcH hcA hcB ht₀ hξ hξ_le hgap.pos rfl rfl rfl rfl
  have hsmall : δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2) ≤ 1 / 32 := by
    have hα0 := alphaParam_nonneg H
    have hβ0 := betaParam_nonneg H
    have hδ2 : δt ^ 2 ≤ 1 := by nlinarith
    have h1 : alphaParam H * δt ≤ alphaParam H := mul_le_of_le_one_right hα0 hδt_le1
    have h2 : betaParam H * δt ^ 2 ≤ betaParam H := mul_le_of_le_one_right hβ0 hδ2
    have hsum_le : ‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2 ≤
        (cH + cA + cB + 1) * N := by nlinarith
    have hden_pos : 0 < 32 * (cH + cA + cB + 1) * N := by nlinarith
    have hsum_nn : 0 ≤ ‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2 :=
      add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hα0 hδt_pos.le))
        (mul_nonneg hβ0 (sq_nonneg _))
    calc
      δt * (‖hamiltonianSum H‖ + alphaParam H * δt + betaParam H * δt ^ 2)
          ≤ (1 / (32 * (cH + cA + cB + 1) * N)) * ((cH + cA + cB + 1) * N) :=
            mul_le_mul hδt_le_small hsum_le hsum_nn (div_nonneg zero_le_one hden_pos.le)
      _ = 1 / 32 := by field_simp [hden_pos.ne']
  have henergy : ∀ hHeff : (effectiveHamiltonian H δt).IsHermitian,
      |hHeff.eigenvalues₀ k₀ - E_k| * t₀ ≤ ξ := by
    intro hHeff
    have hloc := special_perturbation_local_scaling hH hN1 hcH hcA hcB hH_le hA_le hB_le
      hδt_pos.le hδt_le1 hsmall hψ_norm hψ_eig hgap hk₀ hoff
    exact (mul_le_mul_of_nonneg_right hloc ht₀.le).trans henergy_arith
  exact ⟨hδt_pos, hsmall, henergy, hL_bound, hdepth⟩

end Corollary2QPE

section AppendixGRPE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probe state `|α⟩ = (|0⟩ + |1⟩) / √2` for Robust Phase Estimation (Appendix G,
`main.tex:729`). -/
noncomputable def rpeAlpha (v₀ v₁ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v₀ + v₁)

/-- Probe state `|β⟩ = (|0⟩ + i |1⟩) / √2` for Robust Phase Estimation (Appendix G,
`main.tex:730`). -/
noncomputable def rpeBeta (v₀ v₁ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (v₀ + Complex.I • v₁)

omit [DecidableEq ι] in
theorem rpeAlpha_norm {v₀ v₁ : EuclideanSpace ℂ ι}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (horth : inner ℂ v₀ v₁ = 0) :
    ‖rpeAlpha v₀ v₁‖ = 1 := by
  have hsq : ‖v₀ + v₁‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), hv₀, hv₁, horth]
    norm_num
  have hnorm : ‖v₀ + v₁‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (v₀ + v₁)), hsq]
  rw [rpeAlpha, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))), hnorm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

omit [DecidableEq ι] in
theorem rpeBeta_norm {v₀ v₁ : EuclideanSpace ℂ ι}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (horth : inner ℂ v₀ v₁ = 0) :
    ‖rpeBeta v₀ v₁‖ = 1 := by
  have hsq : ‖v₀ + Complex.I • v₁‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), hv₀, norm_smul, Complex.norm_I, one_mul, hv₁,
      inner_smul_right, horth, mul_zero]
    norm_num
  have hnorm : ‖v₀ + Complex.I • v₁‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [rpeBeta, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))), hnorm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- Exact Robust Phase Estimation probabilities (`main.tex:734-735`):
for orthonormal eigenstates `v₀, v₁` of `U` with eigenvalues `e^{-i E₀ t}, e^{-i E₁ t}`,
`P_α = (1 + cos((E₁ - E₀) t)) / 2` and `P_β = (1 + sin((E₁ - E₀) t)) / 2`. -/
theorem rpe_exact_probs {U : Matrix ι ι ℂ} {E₀ E₁ t : ℝ} {v₀ v₁ : EuclideanSpace ℂ ι}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (horth : inner ℂ v₀ v₁ = 0)
    (hU₀ : U.toEuclideanLin v₀ = Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • v₀)
    (hU₁ : U.toEuclideanLin v₁ = Complex.exp (-Complex.I * (E₁ : ℂ) * (t : ℂ)) • v₁) :
    ‖inner ℂ (rpeAlpha v₀ v₁) (U.toEuclideanLin (rpeAlpha v₀ v₁))‖ ^ 2 =
      (1 + Real.cos ((E₁ - E₀) * t)) / 2 ∧
    ‖inner ℂ (rpeAlpha v₀ v₁) (U.toEuclideanLin (rpeBeta v₀ v₁))‖ ^ 2 =
      (1 + Real.sin ((E₁ - E₀) * t)) / 2 := by
  have horth' : inner ℂ v₁ v₀ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hn0 : inner ℂ v₀ v₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₀]; simp
  have hn1 : inner ℂ v₁ v₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₁]; simp
  have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hα : inner ℂ (rpeAlpha v₀ v₁) (U.toEuclideanLin (rpeAlpha v₀ v₁)) =
      (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) +
        Complex.exp (-Complex.I * (E₁ : ℂ) * (t : ℂ))) := by
    simp only [rpeAlpha, map_smul, map_add, hU₀, hU₁, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_add_left, inner_add_right, hn0, hn1, horth, horth',
      mul_one, add_zero, zero_add]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
            Complex.exp (-Complex.I * (E₁ : ℂ) * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) +
                Complex.exp (-Complex.I * (E₁ : ℂ) * (t : ℂ))) := by ring
      _ = _ := by rw [hc2]
  have hβ : inner ℂ (rpeAlpha v₀ v₁) (U.toEuclideanLin (rpeBeta v₀ v₁)) =
      (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) +
        Complex.I * Complex.exp (-Complex.I * (E₁ : ℂ) * (t : ℂ))) := by
    simp only [rpeAlpha, rpeBeta, map_smul, map_add, hU₀, hU₁, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_add_left, inner_add_right, hn0, hn1, horth, horth',
      mul_one, add_zero, zero_add]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
            Complex.I * (Complex.exp (-Complex.I * (E₁ : ℂ) * (t : ℂ)) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) +
                Complex.I * Complex.exp (-Complex.I * (E₁ : ℂ) * (t : ℂ))) := by ring
      _ = _ := by rw [hc2]
  have hfactor : Complex.exp (-Complex.I * (E₁ : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
        Complex.exp (-(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hnorm_e0 : ‖Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (E₀ : ℂ) * (t : ℂ) = ((-(E₀ * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  constructor
  · rw [hα, hfactor]
    have hfac1 : Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) +
        Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
          Complex.exp (-(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
          (1 + Complex.exp (-(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I)) := by ring
    rw [hfac1, ← mul_assoc, norm_mul, norm_mul, hnorm_e0, mul_one]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [hhalf, mul_pow]
    have hexp_val : 1 + Complex.exp (-(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I) =
        ((1 + Real.cos ((E₁ - E₀) * t) : ℝ) : ℂ) +
        ((-Real.sin ((E₁ - E₀) * t) : ℝ) : ℂ) * Complex.I := by
      rw [show -(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I =
          (((-((E₁ - E₀) * t) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_neg]
      ring
    rw [hexp_val, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add]
    have hcs := Real.sin_sq_add_cos_sq ((E₁ - E₀) * t)
    nlinarith
  · rw [hβ, hfactor]
    have hfac2 : Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) +
        Complex.I * (Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
          Complex.exp (-(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) *
          (1 + Complex.I * Complex.exp (-(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I)) := by ring
    rw [hfac2, ← mul_assoc, norm_mul, norm_mul, hnorm_e0, mul_one]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [hhalf, mul_pow]
    have hexp_val : 1 + Complex.I * Complex.exp (-(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I) =
        ((1 + Real.sin ((E₁ - E₀) * t) : ℝ) : ℂ) +
        ((Real.cos ((E₁ - E₀) * t) : ℝ) : ℂ) * Complex.I := by
      rw [show -(((E₁ - E₀) * t : ℝ) : ℂ) * Complex.I =
          (((-((E₁ - E₀) * t) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_add, Complex.ofReal_one]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -Complex.sin (((E₁ - E₀) * t : ℝ) : ℂ) * hI2
    rw [hexp_val, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add]
    have hcs := Real.sin_sq_add_cos_sq ((E₁ - E₀) * t)
    nlinarith

/-- Tangent phase-difference extraction identity (`main.tex:739`):
`tan((E₁ - E₀) t) = (2 P_β - 1) / (2 P_α - 1)`. -/
theorem rpe_tan_identity (θ : ℝ) :
    (2 * ((1 + Real.sin θ) / 2) - 1) / (2 * ((1 + Real.cos θ) / 2) - 1) = Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos]
  ring

/-- Trotterized RPE probability perturbation bounds (`main.tex:755-756`):
if the initial eigenstates `v₀, v₁` are close to orthonormal eigenstates `v₀', v₁'` of the
Trotterized unitary `U_eff` (`‖v₀ - v₀'‖ ≤ η₀`, `‖v₁ - v₁'‖ ≤ η₁`), then the measured probabilities
`P̃_α, P̃_β` approximate the effective-Hamiltonian probabilities within `2 √2 (η₀ + η₁)`. -/
theorem rpe_trotter_prob_bounds {U_eff : Matrix ι ι ℂ} {E₀' E₁' t η₀ η₁ : ℝ}
    {v₀ v₁ v₀' v₁' : EuclideanSpace ℂ ι}
    (hU : U_eff ∈ Matrix.unitaryGroup ι ℂ)
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (horth : inner ℂ v₀ v₁ = 0)
    (hv₀' : ‖v₀'‖ = 1) (hv₁' : ‖v₁'‖ = 1) (horth_eff : inner ℂ v₀' v₁' = 0)
    (hU₀ : U_eff.toEuclideanLin v₀' = Complex.exp (-Complex.I * (E₀' : ℂ) * (t : ℂ)) • v₀')
    (hU₁ : U_eff.toEuclideanLin v₁' = Complex.exp (-Complex.I * (E₁' : ℂ) * (t : ℂ)) • v₁')
    (hη₀ : ‖v₀ - v₀'‖ ≤ η₀) (hη₁ : ‖v₁ - v₁'‖ ≤ η₁) :
    |‖inner ℂ (rpeAlpha v₀ v₁) (U_eff.toEuclideanLin (rpeAlpha v₀ v₁))‖ ^ 2 -
      (1 + Real.cos ((E₁' - E₀') * t)) / 2| ≤ 2 * Real.sqrt 2 * (η₀ + η₁) ∧
    |‖inner ℂ (rpeAlpha v₀ v₁) (U_eff.toEuclideanLin (rpeBeta v₀ v₁))‖ ^ 2 -
      (1 + Real.sin ((E₁' - E₀') * t)) / 2| ≤ 2 * Real.sqrt 2 * (η₀ + η₁) := by
  have ⟨hexα, hexβ⟩ := rpe_exact_probs hv₀' hv₁' horth_eff hU₀ hU₁
  have hα_norm : ‖rpeAlpha v₀ v₁‖ = 1 := rpeAlpha_norm hv₀ hv₁ horth
  have hβ_norm : ‖rpeBeta v₀ v₁‖ = 1 := rpeBeta_norm hv₀ hv₁ horth
  have hα'_norm : ‖rpeAlpha v₀' v₁'‖ = 1 := rpeAlpha_norm hv₀' hv₁' horth_eff
  have hβ'_norm : ‖rpeBeta v₀' v₁'‖ = 1 := rpeBeta_norm hv₀' hv₁' horth_eff
  have hdα : ‖rpeAlpha v₀ v₁ - rpeAlpha v₀' v₁'‖ ≤ (Real.sqrt 2)⁻¹ * (η₀ + η₁) := by
    have hsub : rpeAlpha v₀ v₁ - rpeAlpha v₀' v₁' =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((v₀ - v₀') + (v₁ - v₁')) := by
      simp only [rpeAlpha, ← smul_sub]
      congr 1; abel
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hη₀ hη₁)) (by positivity)
  have hdβ : ‖rpeBeta v₀ v₁ - rpeBeta v₀' v₁'‖ ≤ (Real.sqrt 2)⁻¹ * (η₀ + η₁) := by
    have hsub : rpeBeta v₀ v₁ - rpeBeta v₀' v₁' =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((v₀ - v₀') + Complex.I • (v₁ - v₁')) := by
      simp only [rpeBeta, ← smul_sub, ← smul_sub]
      congr 1; rw [smul_sub]; abel
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
    have h1 : ‖(v₀ - v₀') + Complex.I • (v₁ - v₁')‖ ≤ η₀ + η₁ := by
      calc
        ‖(v₀ - v₀') + Complex.I • (v₁ - v₁')‖ ≤ ‖v₀ - v₀'‖ + ‖Complex.I • (v₁ - v₁')‖ :=
            norm_add_le _ _
        _ = ‖v₀ - v₀'‖ + ‖v₁ - v₁'‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        _ ≤ η₀ + η₁ := add_le_add hη₀ hη₁
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsq_diff : ∀ (x y x' y' : EuclideanSpace ℂ ι),
      ‖x‖ = 1 → ‖y‖ = 1 → ‖x'‖ = 1 → ‖y'‖ = 1 →
      |‖inner ℂ x (U_eff.toEuclideanLin y)‖ ^ 2 - ‖inner ℂ x' (U_eff.toEuclideanLin y')‖ ^ 2| ≤
        2 * (‖x - x'‖ + ‖y - y'‖) := by
    intro x y x' y' hx hy hx' hy'
    have hb1 : ‖inner ℂ x (U_eff.toEuclideanLin y)‖ ≤ 1 := by
      calc
        ‖inner ℂ x (U_eff.toEuclideanLin y)‖ ≤ ‖x‖ * ‖U_eff.toEuclideanLin y‖ :=
            norm_inner_le_norm _ _
        _ = 1 := by rw [hx, norm_toEuclideanLin_unitary hU, hy, mul_one]
    have hb2 : ‖inner ℂ x' (U_eff.toEuclideanLin y')‖ ≤ 1 := by
      calc
        ‖inner ℂ x' (U_eff.toEuclideanLin y')‖ ≤ ‖x'‖ * ‖U_eff.toEuclideanLin y'‖ :=
            norm_inner_le_norm _ _
        _ = 1 := by rw [hx', norm_toEuclideanLin_unitary hU, hy', mul_one]
    have hdiff_in : ‖inner ℂ x (U_eff.toEuclideanLin y) - inner ℂ x' (U_eff.toEuclideanLin y')‖ ≤
        ‖x - x'‖ + ‖y - y'‖ := by
      have hsplit : inner ℂ x (U_eff.toEuclideanLin y) - inner ℂ x' (U_eff.toEuclideanLin y') =
          inner ℂ (x - x') (U_eff.toEuclideanLin y) +
          inner ℂ x' (U_eff.toEuclideanLin (y - y')) := by
        rw [inner_sub_left, map_sub, inner_sub_right]; ring
      rw [hsplit]
      calc
        ‖inner ℂ (x - x') (U_eff.toEuclideanLin y) +
            inner ℂ x' (U_eff.toEuclideanLin (y - y'))‖
            ≤ ‖inner ℂ (x - x') (U_eff.toEuclideanLin y)‖ +
              ‖inner ℂ x' (U_eff.toEuclideanLin (y - y'))‖ := norm_add_le _ _
        _ ≤ ‖x - x'‖ * ‖U_eff.toEuclideanLin y‖ +
              ‖x'‖ * ‖U_eff.toEuclideanLin (y - y')‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ = ‖x - x'‖ + ‖y - y'‖ := by
            rw [norm_toEuclideanLin_unitary hU, norm_toEuclideanLin_unitary hU, hy, hx', mul_one,
              one_mul]
    have hnorm_sub : |‖inner ℂ x (U_eff.toEuclideanLin y)‖ -
        ‖inner ℂ x' (U_eff.toEuclideanLin y')‖| ≤ ‖x - x'‖ + ‖y - y'‖ :=
      (abs_norm_sub_norm_le _ _).trans hdiff_in
    have hfac : ‖inner ℂ x (U_eff.toEuclideanLin y)‖ ^ 2 -
        ‖inner ℂ x' (U_eff.toEuclideanLin y')‖ ^ 2 =
        (‖inner ℂ x (U_eff.toEuclideanLin y)‖ + ‖inner ℂ x' (U_eff.toEuclideanLin y')‖) *
        (‖inner ℂ x (U_eff.toEuclideanLin y)‖ - ‖inner ℂ x' (U_eff.toEuclideanLin y')‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      (‖inner ℂ x (U_eff.toEuclideanLin y)‖ + ‖inner ℂ x' (U_eff.toEuclideanLin y')‖) *
          |‖inner ℂ x (U_eff.toEuclideanLin y)‖ - ‖inner ℂ x' (U_eff.toEuclideanLin y')‖|
          ≤ (1 + 1) * (‖x - x'‖ + ‖y - y'‖) :=
            mul_le_mul (add_le_add hb1 hb2) hnorm_sub (abs_nonneg _) (by norm_num)
      _ = 2 * (‖x - x'‖ + ‖y - y'‖) := by ring
  have h2sqrt : 2 * ((Real.sqrt 2)⁻¹ * (η₀ + η₁) + (Real.sqrt 2)⁻¹ * (η₀ + η₁)) =
      2 * Real.sqrt 2 * (η₀ + η₁) := by
    have hinv : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      rw [eq_comm, ← Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [Real.sq_sqrt (by norm_num)]
    calc
      2 * ((Real.sqrt 2)⁻¹ * (η₀ + η₁) + (Real.sqrt 2)⁻¹ * (η₀ + η₁))
          = 2 * (2 * (Real.sqrt 2)⁻¹) * (η₀ + η₁) := by ring
      _ = 2 * Real.sqrt 2 * (η₀ + η₁) := by rw [hinv]
  constructor
  · rw [← hexα]
    exact (hsq_diff _ _ _ _ hα_norm hα_norm hα'_norm hα'_norm).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hdα hdα) zero_le_two).trans_eq h2sqrt)
  · rw [← hexβ]
    exact (hsq_diff _ _ _ _ hα_norm hβ_norm hα'_norm hβ'_norm).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hdα hdβ) zero_le_two).trans_eq h2sqrt)

/-- Trotterized RPE phase-difference error bound (`main.tex:759-772`):
when `θ' = (E₁' - E₀') t ∈ (-π/2, π/2)` and the probability perturbation `ε` satisfies
`16 ε ≤ |cos θ'|` (matching the non-degeneracy condition of `main.tex:767`), the extracted phase
difference `δθ' = arctan((2 Pβ' - 1) / (2 Pα' - 1))` satisfies
`|δθ' - (E₁ - E₀) t| ≤ |(E₁' - E₁) - (E₀' - E₀)| * |t| + 8 ε` (without `1 / |cos θ'|` blowup,
because `1 / (1 + tan² θ') = cos² θ'` cancels the denominator). -/
theorem rpe_trotter_phase_diff_bound {E₀ E₁ E₀' E₁' t Pα' Pβ' ε : ℝ}
    (hθ_lo : -(Real.pi / 2) < (E₁' - E₀') * t) (hθ_hi : (E₁' - E₀') * t < Real.pi / 2)
    (hε0 : 0 ≤ ε)
    (hα : |Pα' - (1 + Real.cos ((E₁' - E₀') * t)) / 2| ≤ ε)
    (hβ : |Pβ' - (1 + Real.sin ((E₁' - E₀') * t)) / 2| ≤ ε)
    (hcos : 16 * ε ≤ |Real.cos ((E₁' - E₀') * t)|)
    (hcos_ne : Real.cos ((E₁' - E₀') * t) ≠ 0) :
    |Real.arctan ((2 * Pβ' - 1) / (2 * Pα' - 1)) - (E₁ - E₀) * t| ≤
      |(E₁' - E₁) - (E₀' - E₀)| * |t| + 8 * ε := by
  set θ' : ℝ := (E₁' - E₀') * t
  set c : ℝ := Real.cos θ'
  set s : ℝ := Real.sin θ'
  set c' : ℝ := 2 * Pα' - 1
  set s' : ℝ := 2 * Pβ' - 1
  have hc_pos : 0 < |c| := abs_pos.mpr hcos_ne
  have hda : |c' - c| ≤ 2 * ε := by
    have h1 : c' - c = 2 * (Pα' - (1 + c) / 2) := by dsimp only [c']; ring
    rw [h1, abs_mul, abs_of_pos zero_lt_two]
    linarith
  have hdb : |s' - s| ≤ 2 * ε := by
    have h1 : s' - s = 2 * (Pβ' - (1 + s) / 2) := by dsimp only [s']; ring
    rw [h1, abs_mul, abs_of_pos zero_lt_two]
    linarith
  have hε_small : 16 * ε ≤ 1 := hcos.trans (Real.abs_cos_le_one θ')
  set cu : ℝ → ℝ := fun u => c + u * (c' - c)
  set su : ℝ → ℝ := fun u => s + u * (s' - s)
  set φ : ℝ → ℝ := fun u => Real.arctan (su u / cu u)
  have hcu_ne : ∀ u ∈ Set.Icc (0 : ℝ) 1, cu u ≠ 0 := by
    intro u hu
    have h1 : |u * (c' - c)| ≤ 2 * ε := by
      rw [abs_mul, abs_of_nonneg hu.1]
      calc
        u * |c' - c| ≤ 1 * (2 * ε) := mul_le_mul hu.2 hda (abs_nonneg _) zero_le_one
        _ = 2 * ε := one_mul _
    have htri := abs_sub_abs_le_abs_sub c (-(u * (c' - c)))
    rw [sub_neg_eq_add, abs_neg] at htri
    have hpos : 0 < |cu u| := by dsimp only [cu]; linarith
    exact abs_pos.mp hpos
  have hnorm_sq_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ cu u ^ 2 + su u ^ 2 := by
    intro u hu
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq θ'; dsimp only [c, s]; linarith
    have hc1 : |c * (c' - c)| ≤ 2 * ε := by
      rw [abs_mul]
      calc
        |c| * |c' - c| ≤ 1 * (2 * ε) :=
          mul_le_mul (Real.abs_cos_le_one θ') hda (abs_nonneg _) zero_le_one
        _ = 2 * ε := one_mul _
    have hs1 : |s * (s' - s)| ≤ 2 * ε := by
      rw [abs_mul]
      calc
        |s| * |s' - s| ≤ 1 * (2 * ε) :=
          mul_le_mul (Real.abs_sin_le_one θ') hdb (abs_nonneg _) zero_le_one
        _ = 2 * ε := one_mul _
    have hlin_c : -(2 * ε) ≤ c * (c' - c) := (abs_le.mp hc1).1
    have hlin_s : -(2 * ε) ≤ s * (s' - s) := (abs_le.mp hs1).1
    have hexp : cu u ^ 2 + su u ^ 2 =
        (c ^ 2 + s ^ 2) + 2 * u * (c * (c' - c) + s * (s' - s)) +
          u ^ 2 * ((c' - c) ^ 2 + (s' - s) ^ 2) := by
      dsimp only [cu, su]; ring
    rw [hexp, hcs]
    have hquad : 0 ≤ u ^ 2 * ((c' - c) ^ 2 + (s' - s) ^ 2) := by positivity
    have hmid : -(8 * ε) ≤ 2 * u * (c * (c' - c) + s * (s' - s)) := by
      have hsum : -(4 * ε) ≤ c * (c' - c) + s * (s' - s) := by linarith
      nlinarith [hu.1, hu.2]
    linarith
  have hφ_deriv := fun u (hu : u ∈ Set.Icc (0 : ℝ) 1) => by
    have hcu_d := ((hasDerivAt_const u c).add ((hasDerivAt_id u).mul_const (c' - c))).congr_deriv
      (show 0 + 1 * (c' - c) = c' - c by ring)
    have hcu_d' := hcu_d.congr_of_eventuallyEq (f₁ := cu) (Filter.Eventually.of_forall fun _ => rfl)
    have hsu_d := ((hasDerivAt_const u s).add ((hasDerivAt_id u).mul_const (s' - s))).congr_deriv
      (show 0 + 1 * (s' - s) = s' - s by ring)
    have hsu_d' := hsu_d.congr_of_eventuallyEq (f₁ := su) (Filter.Eventually.of_forall fun _ => rfl)
    have hdiv_d := hsu_d'.div hcu_d' (hcu_ne u hu)
    have hcomp := (Real.hasDerivAt_arctan (su u / cu u)).comp u hdiv_d
    exact hcomp.congr_deriv (show _ = ((s' - s) * c - (c' - c) * s) / (cu u ^ 2 + su u ^ 2) by
      have hcu0 := hcu_ne u hu
      have hden0 : cu u ^ 2 + su u ^ 2 ≠ 0 := by linarith [hnorm_sq_ge u hu]
      have hnum : (s' - s) * cu u - su u * (c' - c) = (s' - s) * c - (c' - c) * s := by
        dsimp only [cu, su]; ring
      field_simp [hcu0, hden0]
      nlinarith [hnum])
  have hderiv_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖((s' - s) * c - (c' - c) * s) / (cu u ^ 2 + su u ^ 2)‖ ≤ 8 * ε := by
    intro u hu
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < cu u ^ 2 + su u ^ 2 by linarith [hnorm_sq_ge u hu])]
    have hnum : |(s' - s) * c - (c' - c) * s| ≤ 4 * ε := by
      calc
        |(s' - s) * c - (c' - c) * s| ≤ |(s' - s) * c| + |(c' - c) * s| := abs_sub _ _
        _ = |s' - s| * |c| + |c' - c| * |s| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * ε) * 1 + (2 * ε) * 1 :=
            add_le_add
              (mul_le_mul hdb (Real.abs_cos_le_one θ') (abs_nonneg _) (by positivity))
              (mul_le_mul hda (Real.abs_sin_le_one θ') (abs_nonneg _) (by positivity))
        _ = 4 * ε := by ring
    calc
      |(s' - s) * c - (c' - c) * s| / (cu u ^ 2 + su u ^ 2)
          ≤ (4 * ε) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) (hnorm_sq_ge u hu)
      _ = 8 * ε := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun u => ((s' - s) * c - (c' - c) * s) / (cu u ^ 2 + su u ^ 2))
    (C := 8 * ε) (fun u (hu : u ∈ Set.Icc (0 : ℝ) 1) => (hφ_deriv u hu).hasDerivWithinAt)
    hderiv_bound ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩
  have hφ0 : φ 0 = θ' := by
    simp only [φ, su, cu, s, c, zero_mul, add_zero, ← Real.tan_eq_sin_div_cos]
    exact Real.arctan_tan hθ_lo hθ_hi
  have hφ1 : φ 1 = Real.arctan (s' / c') := by
    simp only [φ, su, cu, one_mul, add_sub_cancel]
  rw [hφ1, hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  have h2 : |θ' - (E₁ - E₀) * t| = |(E₁' - E₁) - (E₀' - E₀)| * |t| := by
    rw [show θ' - (E₁ - E₀) * t = ((E₁' - E₁) - (E₀' - E₀)) * t by dsimp only [θ']; ring, abs_mul]
  have htri : |Real.arctan (s' / c') - (E₁ - E₀) * t| ≤
      |Real.arctan (s' / c') - θ'| + |θ' - (E₁ - E₀) * t| := by
    have hsub : Real.arctan (s' / c') - (E₁ - E₀) * t =
        (Real.arctan (s' / c') - θ') + (θ' - (E₁ - E₀) * t) := by ring
    rw [hsub]
    exact abs_add_le _ _
  linarith

end AppendixGRPE

end Papers.arxiv_2102_12655

end
