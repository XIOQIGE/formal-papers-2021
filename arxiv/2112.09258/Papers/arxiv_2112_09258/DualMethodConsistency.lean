module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel B. Dubovski and Jeffrey Slepoi,
"Dual Approach as Empirical Reliability for Fractional Differential Equations",
arXiv:2112.09258 (v1), https://arxiv.org/abs/2112.09258 (published in Journal of Physics:
Conference Series 2099 (2021) 012004, DOI: 10.1088/174206596/2099/1/012004).
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2112_09258.DualMethodSchemes

/-!
# Convergence and Asymptotic Consistency of the Dual Discretization Schemes

Establishes $O(h^2)$ stencil-perturbation estimates, endpoint convergence as $N \to \infty$
($h = T / N$), and asymptotic dual reliability on smooth exact solutions for the substitution and
integration-by-parts Caputo schemes of Sections 1, 4.1, 4.2, and 5 of Pavel B. Dubovski and
Jeffrey Slepoi, *Dual Approach as Empirical Reliability for Fractional Differential Equations*
(`arXiv:2112.09258v1`).

## Main declarations

- `Papers.arxiv_2112_09258.abs_discreteCaputoSubstFirstOrder_sub_substCaputoApprox_le`:
  $O(h^2)$ perturbation bound between `discreteCaputoSubstFirstOrder` on sampled $C^3$ values and
  `substCaputoApprox`.
- `Papers.arxiv_2112_09258.abs_discreteCaputoByPartsFirstOrder_sub_ibpCaputoApprox_le`:
  $O(h^2)$ perturbation bound between `discreteCaputoByPartsFirstOrder` on sampled $C^4$ values
  and `ibpCaputoApprox`.
- `Papers.arxiv_2112_09258.tendsto_discreteCaputoSubstFirstOrder_endpoint`,
  `Papers.arxiv_2112_09258.tendsto_discreteCaputoByPartsFirstOrder_endpoint`: endpoint convergence
  as $N \to \infty$ ($h = T / N$) of both discrete Caputo operators to `caputoDerivPaper α u T`.
- `Papers.arxiv_2112_09258.isDualReliableOnGrid_of_smooth_solution`: asymptotic dual-approach
  reliability on uniform grids for smooth exact solutions of quasilinear Caputo equations.

## Source correspondence

* `Dubovski-Slepoi.Reliability_-_Copy.tex` (`arXiv:2112.09258v1`):
  - Sections 1, 4.1–4.3 & 5 (lines 101, 185–221, 252–253, 260–316):
    `abs_discreteCaputoSubstFirstOrder_sub_substCaputoApprox_le`,
    `abs_discreteCaputoByPartsFirstOrder_sub_ibpCaputoApprox_le`,
    `tendsto_discreteCaputoSubstFirstOrder_endpoint`,
    `tendsto_discreteCaputoByPartsFirstOrder_endpoint`,
    `isDualReliableOnGrid_of_smooth_solution`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_09258

private lemma uniformGridNode_mul_step {h : ℝ} {m j : ℕ} (hm : 1 ≤ m) :
    uniformGridNode ((m : ℝ) * h) m j = (j : ℝ) * h := by
  rw [uniformGridNode_def]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_comm (m : ℝ) h, mul_div_cancel_right₀ h hm_ne]

private lemma substGridNode_mul_step {α h : ℝ} {m j : ℕ} (hm : 1 ≤ m) :
    substGridNode 1 α ((m : ℝ) * h) m j = (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) := by
  rw [substGridNode_def, uniformGridNode_mul_step hm, Nat.cast_one]
  congr 1; ring

private lemma nonneg_of_abs_le_on_Icc {a b M : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hM : ∀ y ∈ Icc a b, |g y| ≤ M) : 0 ≤ M :=
  (abs_nonneg (g a)).trans (hM a ⟨le_rfl, hab⟩)

private lemma abs_discreteCaputoSubstFirstOrder_sub_substCaputoApprox_le_of_bound
    {N m : ℕ} {α h δ₁ : ℝ} {u : ℝ → ℝ} {U : Fin (N + 1) → ℝ}
    (hmN : m ≤ N) (hh : 0 ≤ h) (hα : α < 1)
    (hdiff : ∀ k ≤ N, |discreteFirstDerivSubst U h k - deriv u ((k : ℝ) * h)| ≤ δ₁) :
    |discreteCaputoSubstFirstOrder α h U m - substCaputoApprox 1 α u ((m : ℝ) * h) m| ≤
      (Real.Gamma (2 - α))⁻¹ * δ₁ * ((m : ℝ) * h) ^ (1 - α) := by
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [discreteCaputoSubstFirstOrder_zero, substCaputoApprox_def, substGridNode_def,
      Real.zero_rpow (sub_ne_zero.mpr hα.ne')]
  · rw [discreteCaputoSubstFirstOrder_def, substCaputoApprox_def,
      Nat.cast_one, show (1 : ℝ) + 1 - α = 2 - α by ring, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hG_pos), ← Finset.sum_sub_distrib]
    have hsum :
        |∑ k ∈ Finset.Icc 1 m,
          (((discreteFirstDerivSubst U h k + discreteFirstDerivSubst U h (k - 1)) / 2) *
              ((((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (1 - α) -
                (((m : ℝ) - (k : ℝ)) * h) ^ (1 - α)) -
            ((iteratedDeriv 1 u (uniformGridNode ((m : ℝ) * h) m k) +
              iteratedDeriv 1 u (uniformGridNode ((m : ℝ) * h) m (k - 1))) / 2) *
              (substGridNode 1 α ((m : ℝ) * h) m (k - 1) -
                substGridNode 1 α ((m : ℝ) * h) m k))| ≤
        ∑ k ∈ Finset.Icc 1 m,
          δ₁ * (substGridNode 1 α ((m : ℝ) * h) m (k - 1) -
            substGridNode 1 α ((m : ℝ) * h) m k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [Finset.mem_Icc] at hk
      rw [substGridNode_mul_step hm_pos, substGridNode_mul_step hm_pos,
        uniformGridNode_mul_step hm_pos, uniformGridNode_mul_step hm_pos,
        iteratedDeriv_one]
      have hinc_nn : 0 ≤ (((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (1 - α) -
          (((m : ℝ) - (k : ℝ)) * h) ^ (1 - α) := by
        rcases eq_or_lt_of_le hh with rfl | hh_pos
        · simp
        · rw [← substGridNode_mul_step hm_pos, ← substGridNode_mul_step hm_pos]
          exact sub_nonneg.mpr
            (substGridNode_strictAnti (by positivity) (by norm_num; exact hα) hk.2 hk.1).le
      have hterm :
          ((discreteFirstDerivSubst U h k + discreteFirstDerivSubst U h (k - 1)) / 2) *
              ((((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (1 - α) -
                (((m : ℝ) - (k : ℝ)) * h) ^ (1 - α)) -
            ((deriv u ((k : ℝ) * h) + deriv u (((k - 1 : ℕ) : ℝ) * h)) / 2) *
              ((((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (1 - α) -
                (((m : ℝ) - (k : ℝ)) * h) ^ (1 - α)) =
          (((discreteFirstDerivSubst U h k - deriv u ((k : ℝ) * h)) +
            (discreteFirstDerivSubst U h (k - 1) - deriv u (((k - 1 : ℕ) : ℝ) * h))) / 2) *
            ((((m : ℝ) - ((k - 1 : ℕ) : ℝ)) * h) ^ (1 - α) -
              (((m : ℝ) - (k : ℝ)) * h) ^ (1 - α)) := by ring
      rw [hterm, abs_mul, abs_of_nonneg hinc_nn]
      have hmid :
          |((discreteFirstDerivSubst U h k - deriv u ((k : ℝ) * h)) +
            (discreteFirstDerivSubst U h (k - 1) - deriv u (((k - 1 : ℕ) : ℝ) * h))) / 2| ≤
          δ₁ := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ (two_pos : (0 : ℝ) < 2)]
        have h1 := hdiff k (hk.2.trans hmN)
        have h2 := hdiff (k - 1) ((Nat.sub_le k 1).trans (hk.2.trans hmN))
        linarith [abs_add_le (discreteFirstDerivSubst U h k - deriv u ((k : ℝ) * h))
          (discreteFirstDerivSubst U h (k - 1) - deriv u (((k - 1 : ℕ) : ℝ) * h))]
      exact mul_le_mul_of_nonneg_right hmid hinc_nn
    have htele :
        ∑ k ∈ Finset.Icc 1 m,
          δ₁ * (substGridNode 1 α ((m : ℝ) * h) m (k - 1) -
            substGridNode 1 α ((m : ℝ) * h) m k) =
        δ₁ * ((m : ℝ) * h) ^ (1 - α) := by
      rw [← Finset.mul_sum, sum_substGridNode_sub (by omega : m ≠ 0) (by norm_num; exact hα),
        Nat.cast_one]
    calc (Real.Gamma (2 - α))⁻¹ * _
        ≤ (Real.Gamma (2 - α))⁻¹ * (δ₁ * ((m : ℝ) * h) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left (hsum.trans_eq htele) (inv_nonneg.mpr hG_pos.le)
      _ = (Real.Gamma (2 - α))⁻¹ * δ₁ * ((m : ℝ) * h) ^ (1 - α) := by ring

/-- $O(h^2)$ perturbation bound between `discreteCaputoSubstFirstOrder` evaluated on sampled
values of a $C^3$ function $u$ and the exact-derivative quadrature `substCaputoApprox`. -/
theorem abs_discreteCaputoSubstFirstOrder_sub_substCaputoApprox_le
    {N m : ℕ} {α h M : ℝ} {u : ℝ → ℝ}
    (hN : 4 ≤ N) (hmN : m ≤ N) (hh : 0 < h) (hα : α < 1)
    (hu : ∀ y ∈ Icc 0 ((N : ℝ) * h), ContDiffAt ℝ 3 u y)
    (hM : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 3 u y| ≤ M) :
    |discreteCaputoSubstFirstOrder α h (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) m -
      substCaputoApprox 1 α u ((m : ℝ) * h) m| ≤
      (Real.Gamma (2 - α))⁻¹ * (4 / 9 * M * h ^ 2) * ((m : ℝ) * h) ^ (1 - α) := by
  have hM0 : 0 ≤ M := nonneg_of_abs_le_on_Icc (by positivity) hM
  exact abs_discreteCaputoSubstFirstOrder_sub_substCaputoApprox_le_of_bound hmN hh.le hα
    fun k hk ↦ abs_discreteFirstDerivSubst_sub_deriv_le hN hh hu hM hk

private lemma abs_discreteCaputoByPartsFirstOrder_sub_ibpCaputoApprox_le_of_bounds
    {N m : ℕ} {α h δ₁ δ₂ : ℝ} {u : ℝ → ℝ} {U : Fin (N + 1) → ℝ}
    (hmN : m ≤ N) (hh : 0 ≤ h) (hα : α < 1) (hδ₂ : 0 ≤ δ₂)
    (hdiff1 : |discreteFirstDerivSubst U h 0 - deriv u 0| ≤ δ₁)
    (hdiff2 : ∀ j ≤ N, |discreteSecondDerivByParts U h j - iteratedDeriv 2 u ((j : ℝ) * h)| ≤ δ₂) :
    |discreteCaputoByPartsFirstOrder α h U m - ibpCaputoApprox 1 α u ((m : ℝ) * h) m| ≤
      (Real.Gamma (2 - α))⁻¹ * (δ₁ + ((m : ℝ) * h) * δ₂) * ((m : ℝ) * h) ^ (1 - α) := by
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hμ : 0 < 1 - α := sub_pos.mpr hα
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [discreteCaputoByPartsFirstOrder_zero hα, ibpCaputoApprox_def, ibpIntegralTrapApprox_def,
      Real.zero_rpow hμ.ne']
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : ((m : ℝ) * h) / (m : ℝ) = h := by
      rw [mul_comm (m : ℝ) h, mul_div_cancel_right₀ h hm_ne]
    rw [discreteCaputoByPartsFirstOrder_def, ibpCaputoApprox_def, ibpIntegralTrapApprox_def,
      Nat.cast_one, show (1 : ℝ) + 1 - α = 2 - α by ring, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hG_pos)]
    have hsplit :
        (discreteFirstDerivSubst U h 0 * ((m : ℝ) * h) ^ (1 - α) +
          (h / 2) * (((m : ℝ) * h) ^ (1 - α) * discreteSecondDerivByParts U h 0 +
            2 * ∑ j ∈ Finset.Icc 1 (m - 1),
              (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) * discreteSecondDerivByParts U h j)) -
        (iteratedDeriv 1 u 0 * ((m : ℝ) * h) ^ (1 - α) +
          (((m : ℝ) * h) / (m : ℝ) / 2) *
            (((m : ℝ) * h) ^ (1 - α) * iteratedDeriv (1 + 1) u 0 +
              2 * ∑ j ∈ Finset.Icc 1 (m - 1),
                ((m : ℝ) * h - uniformGridNode ((m : ℝ) * h) m j) ^ (1 - α) *
                  iteratedDeriv (1 + 1) u (uniformGridNode ((m : ℝ) * h) m j))) =
        (discreteFirstDerivSubst U h 0 - deriv u 0) * ((m : ℝ) * h) ^ (1 - α) +
          (h / 2) *
            (((m : ℝ) * h) ^ (1 - α) *
                (discreteSecondDerivByParts U h 0 - iteratedDeriv 2 u 0) +
              2 * ∑ j ∈ Finset.Icc 1 (m - 1),
                (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) *
                  (discreteSecondDerivByParts U h j - iteratedDeriv 2 u ((j : ℝ) * h))) := by
      rw [hstep, iteratedDeriv_one, show (1 + 1 : ℕ) = 2 by rfl]
      have hcongr :
          ∑ j ∈ Finset.Icc 1 (m - 1),
            ((m : ℝ) * h - uniformGridNode ((m : ℝ) * h) m j) ^ (1 - α) *
              iteratedDeriv 2 u (uniformGridNode ((m : ℝ) * h) m j) =
          ∑ j ∈ Finset.Icc 1 (m - 1),
            (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) * iteratedDeriv 2 u ((j : ℝ) * h) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [uniformGridNode_mul_step hm_pos]
        congr 2; ring
      rw [hcongr]
      have hsub_sum :
          ∑ j ∈ Finset.Icc 1 (m - 1),
              (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) * discreteSecondDerivByParts U h j -
            ∑ j ∈ Finset.Icc 1 (m - 1),
              (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) * iteratedDeriv 2 u ((j : ℝ) * h) =
          ∑ j ∈ Finset.Icc 1 (m - 1),
            (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) *
              (discreteSecondDerivByParts U h j - iteratedDeriv 2 u ((j : ℝ) * h)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc _ = (discreteFirstDerivSubst U h 0 - deriv u 0) * ((m : ℝ) * h) ^ (1 - α) +
            (h / 2) *
              (((m : ℝ) * h) ^ (1 - α) *
                  (discreteSecondDerivByParts U h 0 - iteratedDeriv 2 u 0) +
                2 * (∑ j ∈ Finset.Icc 1 (m - 1),
                    (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) * discreteSecondDerivByParts U h j -
                  ∑ j ∈ Finset.Icc 1 (m - 1),
                    (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) * iteratedDeriv 2 u ((j : ℝ) * h))) := by
              ring
        _ = _ := by rw [hsub_sum]
    rw [hsplit]
    have hmh_nn : 0 ≤ ((m : ℝ) * h) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
    have hb1 : |(discreteFirstDerivSubst U h 0 - deriv u 0) * ((m : ℝ) * h) ^ (1 - α)| ≤
        δ₁ * ((m : ℝ) * h) ^ (1 - α) := by
      rw [abs_mul, abs_of_nonneg hmh_nn]
      exact mul_le_mul_of_nonneg_right hdiff1 hmh_nn
    have hsum_j :
        |∑ j ∈ Finset.Icc 1 (m - 1),
          (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) *
            (discreteSecondDerivByParts U h j - iteratedDeriv 2 u ((j : ℝ) * h))| ≤
        ∑ _j ∈ Finset.Icc 1 (m - 1), ((m : ℝ) * h) ^ (1 - α) * δ₂ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [Finset.mem_Icc] at hj
      have hj_le : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      have hpow_le : (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) ≤ ((m : ℝ) * h) ^ (1 - α) :=
        Real.rpow_le_rpow (by nlinarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) hμ.le
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by nlinarith) _)]
      exact mul_le_mul hpow_le (hdiff2 j (by omega)) (abs_nonneg _) hmh_nn
    have hsum_eval :
        (∑ _j ∈ Finset.Icc 1 (m - 1), ((m : ℝ) * h) ^ (1 - α) * δ₂) =
        ((m - 1 : ℕ) : ℝ) * (((m : ℝ) * h) ^ (1 - α) * δ₂) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hb2 :
        |(h / 2) *
          (((m : ℝ) * h) ^ (1 - α) *
              (discreteSecondDerivByParts U h 0 - iteratedDeriv 2 u 0) +
            2 * ∑ j ∈ Finset.Icc 1 (m - 1),
              (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) *
                (discreteSecondDerivByParts U h j - iteratedDeriv 2 u ((j : ℝ) * h)))| ≤
        ((m : ℝ) * h) * δ₂ * ((m : ℝ) * h) ^ (1 - α) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h / 2)]
      have hinner :
          |((m : ℝ) * h) ^ (1 - α) *
              (discreteSecondDerivByParts U h 0 - iteratedDeriv 2 u 0) +
            2 * ∑ j ∈ Finset.Icc 1 (m - 1),
              (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) *
                (discreteSecondDerivByParts U h j - iteratedDeriv 2 u ((j : ℝ) * h))| ≤
          (2 * (m : ℝ)) * (((m : ℝ) * h) ^ (1 - α) * δ₂) := by
        have h0 : |((m : ℝ) * h) ^ (1 - α) *
            (discreteSecondDerivByParts U h 0 - iteratedDeriv 2 u 0)| ≤
            ((m : ℝ) * h) ^ (1 - α) * δ₂ := by
          rw [abs_mul, abs_of_nonneg hmh_nn]
          exact mul_le_mul_of_nonneg_left (by simpa using hdiff2 0 (Nat.zero_le N)) hmh_nn
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm_pos, Nat.cast_one]
        have h2sum : |2 * ∑ j ∈ Finset.Icc 1 (m - 1),
            (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) *
              (discreteSecondDerivByParts U h j - iteratedDeriv 2 u ((j : ℝ) * h))| ≤
            2 * (((m : ℝ) - 1) * (((m : ℝ) * h) ^ (1 - α) * δ₂)) := by
          rw [abs_mul, abs_of_pos two_pos, ← hcast, ← hsum_eval]
          exact mul_le_mul_of_nonneg_left hsum_j two_pos.le
        have htri := abs_add_le
          (((m : ℝ) * h) ^ (1 - α) * (discreteSecondDerivByParts U h 0 - iteratedDeriv 2 u 0))
          (2 * ∑ j ∈ Finset.Icc 1 (m - 1),
            (((m : ℝ) - (j : ℝ)) * h) ^ (1 - α) *
              (discreteSecondDerivByParts U h j - iteratedDeriv 2 u ((j : ℝ) * h)))
        nlinarith [mul_nonneg hmh_nn hδ₂]
      calc (h / 2) * _
          ≤ (h / 2) * ((2 * (m : ℝ)) * (((m : ℝ) * h) ^ (1 - α) * δ₂)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = ((m : ℝ) * h) * δ₂ * ((m : ℝ) * h) ^ (1 - α) := by ring
    calc (Real.Gamma (2 - α))⁻¹ * _
        ≤ (Real.Gamma (2 - α))⁻¹ *
            (δ₁ * ((m : ℝ) * h) ^ (1 - α) + ((m : ℝ) * h) * δ₂ * ((m : ℝ) * h) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2))
            (inv_nonneg.mpr hG_pos.le)
      _ = (Real.Gamma (2 - α))⁻¹ * (δ₁ + ((m : ℝ) * h) * δ₂) * ((m : ℝ) * h) ^ (1 - α) := by
          ring

/-- $O(h^2)$ perturbation bound between `discreteCaputoByPartsFirstOrder` evaluated on sampled
values of a $C^4$ function $u$ and the exact-derivative quadrature `ibpCaputoApprox`. -/
theorem abs_discreteCaputoByPartsFirstOrder_sub_ibpCaputoApprox_le
    {N m : ℕ} {α h M₃ M₄ : ℝ} {u : ℝ → ℝ}
    (hN : 5 ≤ N) (hmN : m ≤ N) (hh : 0 < h) (hα : α < 1)
    (hu : ∀ y ∈ Icc 0 ((N : ℝ) * h), ContDiffAt ℝ 4 u y)
    (hM₃ : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 3 u y| ≤ M₃)
    (hM₄ : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 4 u y| ≤ M₄) :
    |discreteCaputoByPartsFirstOrder α h (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) m -
      ibpCaputoApprox 1 α u ((m : ℝ) * h) m| ≤
      (Real.Gamma (2 - α))⁻¹ *
        (4 / 9 * M₃ * h ^ 2 + ((m : ℝ) * h) * (11 / 12 * M₄ * h ^ 2)) *
        ((m : ℝ) * h) ^ (1 - α) := by
  have hM3_0 : 0 ≤ M₃ := nonneg_of_abs_le_on_Icc (by positivity) hM₃
  have hM4_0 : 0 ≤ M₄ := nonneg_of_abs_le_on_Icc (by positivity) hM₄
  have hd0 := abs_discreteFirstDerivSubst_sub_deriv_le (u := u) (show 4 ≤ N by omega) hh
    (fun y hy ↦ (hu y hy).of_le (by norm_num)) hM₃ (Nat.zero_le N)
  rw [Nat.cast_zero, zero_mul] at hd0
  exact abs_discreteCaputoByPartsFirstOrder_sub_ibpCaputoApprox_le_of_bounds hmN hh.le hα
    (by positivity) hd0
    (fun j hj ↦ abs_discreteSecondDerivByParts_sub_iteratedDeriv_two_le hN hh hu hM₄ hj)

private lemma exists_lipschitz_iteratedDeriv_on_Icc {u : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hu : ContDiff ℝ (k + 1) u) :
    ∃ L ≥ 0, ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      |iteratedDeriv k u x - iteratedDeriv k u y| ≤ L * |x - y| := by
  have hcont : ContinuousOn (iteratedDeriv (k + 1) u) (Icc 0 T) :=
    (hu.continuous_iteratedDeriv (k + 1) le_rfl).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right M 0, fun x hx y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ Icc 0 T, HasDerivWithinAt (iteratedDeriv k u)
      (iteratedDeriv (k + 1) u z) (Icc 0 T) z := fun z _ ↦ by
    rw [iteratedDeriv_succ]
    exact ((hu.differentiable_iteratedDeriv k (by norm_cast; omega)).differentiableAt.hasDerivAt
      ).hasDerivWithinAt
  have hbd : ∀ z ∈ Icc 0 T, ‖iteratedDeriv (k + 1) u z‖ ≤ max M 0 := fun z hz ↦
    (hM z hz).trans (le_max_left M 0)
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_Icc 0 T) hy hx
  simpa only [Real.norm_eq_abs] using hlip

private lemma uniform_ibp_error_on_grid {α T : ℝ} {u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hu : ContDiff ℝ 3 u) :
    ∃ C ≥ 0, ∀ {N k : ℕ}, 5 ≤ N → 1 ≤ k → k ≤ N →
      |discreteCaputoByPartsFirstOrder α (T / (N : ℝ))
          (fun i : Fin (N + 1) ↦ u ((i : ℕ) * (T / (N : ℝ)))) k -
        caputoDerivPaper α u ((k : ℝ) * (T / (N : ℝ)))| ≤ C * (T / (N : ℝ)) := by
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hμ : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuous_iteratedDeriv 3 le_rfl).continuousOn)
  obtain ⟨L₂, hL₂_nn, hL₂⟩ := exists_lipschitz_iteratedDeriv_on_Icc (T := T) (k := 2) hu
  set B₂ : ℝ := max M₂ 0
  set B₃ : ℝ := max M₃ 0
  have hB₂ : 0 ≤ B₂ := le_max_right M₂ 0
  have hB₃ : 0 ≤ B₃ := le_max_right M₃ 0
  refine ⟨(Real.Gamma (2 - α))⁻¹ *
      (4 / 9 * B₃ * T + T * (32 / 3 * B₃) + B₂ + L₂ * T) * T ^ (1 - α),
    by positivity, ?_⟩
  intro N k hN hk1 hkN
  set h : ℝ := T / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < h := div_pos hT hN_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set t_k : ℝ := (k : ℝ) * h
  have ht_pos : 0 < t_k := mul_pos hk_pos hh
  have ht_le_T : t_k ≤ T := by
    calc (k : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hh.le
      _ = T := mul_div_cancel₀ T hN_pos.ne'
  have hNh_eq : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
  have hB3_on : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 3 u y| ≤ B₃ := fun y hy ↦ by
    rw [hNh_eq] at hy
    simpa only [Real.norm_eq_abs] using (hM₃ y hy).trans (le_max_left M₃ 0)
  have hB2_on : ∀ y ∈ Icc 0 T, |iteratedDeriv 2 u y| ≤ B₂ := fun y hy ↦ by
    simpa only [Real.norm_eq_abs] using (hM₂ y hy).trans (le_max_left M₂ 0)
  have hd0 := abs_discreteFirstDerivSubst_sub_deriv_le_of_contDiff
    (u := u) (show 4 ≤ N by omega) hh hu hB3_on (Nat.zero_le N)
  rw [Nat.cast_zero, zero_mul] at hd0
  have hpert := abs_discreteCaputoByPartsFirstOrder_sub_ibpCaputoApprox_le_of_bounds
    (u := u) (U := fun i : Fin (N + 1) ↦ u ((i : ℕ) * h))
    hkN hh.le hα1 (by positivity) hd0
    (fun j hj ↦ abs_discreteSecondDerivByParts_sub_iteratedDeriv_two_le_of_c3 hN hh hu hB3_on hj)
  have hquad : |ibpCaputoApprox 1 α u t_k k - caputoDerivPaper α u t_k| ≤
      (Real.Gamma (2 - α))⁻¹ * (B₂ + L₂ * T) * t_k ^ (1 - α) * h := by
    rw [caputoDerivPaper_eq_ibp le_rfl (by norm_num; exact hα0.le) (by norm_num; exact hα1)
      ht_pos.le (fun x _ ↦ by
        rw [iteratedDeriv_succ (n := 1)]
        exact (hu.differentiable_iteratedDeriv 1 (by norm_num)).differentiableAt.hasDerivAt)
      ((hu.continuous_iteratedDeriv 2 (by norm_num)).continuousOn.intervalIntegrable_of_Icc
        ht_pos.le),
      ibpCaputoApprox_def, Nat.cast_one, show (1 : ℝ) + 1 - α = 2 - α by ring, ← mul_sub,
      add_sub_add_left_eq_sub, abs_mul, abs_of_pos (inv_pos.mpr hG_pos)]
    have hIcc_succ : ∀ a b : ℕ, a ≤ b + 1 →
        Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := fun a b hab ↦ by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    let φ : ℝ → ℝ := fun x ↦ (t_k - x) ^ (1 - α) * iteratedDeriv 2 u x
    have hφ_cont : ContinuousOn φ (Icc 0 t_k) :=
      (((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr hμ.le).continuousOn).mul
        ((hu.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)
    have hφ_int : IntervalIntegrable φ volume 0 t_k := hφ_cont.intervalIntegrable_of_Icc ht_pos.le
    have hz_mono : ∀ i j : ℕ, i ≤ j → j ≤ k →
        uniformGridNode t_k k i ≤ uniformGridNode t_k k j := fun i j hij _ ↦ by
      rw [uniformGridNode_def, uniformGridNode_def]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
        (div_nonneg ht_pos.le (Nat.cast_nonneg k))
    have hsplit : (∫ x in (0 : ℝ)..t_k, φ x) =
        ∑ j ∈ Finset.Icc 1 k,
          ∫ x in uniformGridNode t_k k (j - 1)..uniformGridNode t_k k j, φ x := by
      have h0 : uniformGridNode t_k k 0 = 0 := uniformGridNode_zero t_k k
      have hk_eq : uniformGridNode t_k k k = t_k := uniformGridNode_self (by omega : k ≠ 0)
      have hsum : ∑ j ∈ Finset.Icc 1 k,
          ∫ x in uniformGridNode t_k k (j - 1)..uniformGridNode t_k k j, φ x =
          ∫ x in uniformGridNode t_k k 0..uniformGridNode t_k k k, φ x := by
        have hrec : ∀ r : ℕ, r ≤ k →
            ∑ j ∈ Finset.Icc 1 r,
              ∫ x in uniformGridNode t_k k (j - 1)..uniformGridNode t_k k j, φ x =
            ∫ x in uniformGridNode t_k k 0..uniformGridNode t_k k r, φ x := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ih =>
            intro hrk
            rw [hIcc_succ 1 r (by omega), Finset.sum_insert (by simp),
              ih (Nat.le_of_succ_le hrk), Nat.add_sub_cancel, add_comm]
            exact intervalIntegral.integral_add_adjacent_intervals
              (hφ_int.mono_set (by
                rw [uIcc_of_le (hz_mono 0 r (Nat.zero_le r) (Nat.le_of_succ_le hrk)),
                  uIcc_of_le ht_pos.le]
                exact Icc_subset_Icc (by simp [uniformGridNode_zero])
                  ((hz_mono r k (Nat.le_of_succ_le hrk) le_rfl).trans_eq hk_eq)))
              (hφ_int.mono_set (by
                rw [uIcc_of_le (hz_mono r (r + 1) (Nat.le_succ r) hrk), uIcc_of_le ht_pos.le]
                exact Icc_subset_Icc
                  (h0.symm.trans_le (hz_mono 0 r (Nat.zero_le r) (Nat.le_of_succ_le hrk)))
                  ((hz_mono (r + 1) k hrk le_rfl).trans_eq hk_eq)))
        exact hrec k le_rfl
      rw [hsum, h0, hk_eq]
    have htrap : ibpIntegralTrapApprox 1 α u t_k k =
        ∑ j ∈ Finset.Icc 1 k,
          ((φ (uniformGridNode t_k k (j - 1)) + φ (uniformGridNode t_k k j)) / 2) * h := by
      let ψ : ℕ → ℝ := fun j ↦ φ (uniformGridNode t_k k j)
      have hψ0 : ψ 0 = t_k ^ (1 - α) * iteratedDeriv 2 u 0 := by simp [ψ, φ]
      have hψk : ψ k = 0 := by
        simp [ψ, φ, uniformGridNode_self (by omega : k ≠ 0), Real.zero_rpow hμ.ne']
      have hstep_k : t_k / (k : ℝ) = h := by
        dsimp [t_k]; rw [mul_comm (k : ℝ) h, mul_div_cancel_right₀ h hk_pos.ne']
      have hpair : ∀ r : ℕ, 1 ≤ r →
          ∑ j ∈ Finset.Icc 1 r, (ψ (j - 1) + ψ j) =
            ψ 0 + 2 * (∑ j ∈ Finset.Icc 1 (r - 1), ψ j) + ψ r := by
        intro r hr
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨s, rfl⟩
        induction s with
        | zero => simp
        | succ s ih =>
          have h1 : ∑ j ∈ Finset.Icc 1 (s + 2), (ψ (j - 1) + ψ j) =
              (∑ j ∈ Finset.Icc 1 (s + 1), (ψ (j - 1) + ψ j)) + (ψ (s + 1) + ψ (s + 2)) := by
            rw [show s + 2 = (s + 1) + 1 by omega, hIcc_succ 1 (s + 1) (by omega),
              Finset.sum_insert (by simp), Nat.add_sub_cancel, add_comm]
          have h2 : ∑ j ∈ Finset.Icc 1 (s + 1), ψ j =
              (∑ j ∈ Finset.Icc 1 s, ψ j) + ψ (s + 1) := by
            rw [hIcc_succ 1 s (by omega), Finset.sum_insert (by simp), add_comm]
          have ih' := ih (by omega)
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih' ⊢
          rw [h1, ih', h2]
          ring
      rw [ibpIntegralTrapApprox_def, Nat.cast_one, show (1 + 1 : ℕ) = 2 by rfl, hstep_k,
        ← hψ0, ← add_zero (_ + 2 * _), ← hψk, ← hpair k hk1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ψ]; ring
    rw [htrap, hsplit, ← Finset.sum_sub_distrib]
    have hsum_bd :
        |∑ j ∈ Finset.Icc 1 k,
          (((φ (uniformGridNode t_k k (j - 1)) + φ (uniformGridNode t_k k j)) / 2) * h -
            ∫ x in uniformGridNode t_k k (j - 1)..uniformGridNode t_k k j, φ x)| ≤
        ∑ j ∈ Finset.Icc 1 k,
          (B₂ * ((t_k - uniformGridNode t_k k (j - 1)) ^ (1 - α) -
              (t_k - uniformGridNode t_k k j) ^ (1 - α)) + L₂ * t_k ^ (1 - α) * h) * h := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [Finset.mem_Icc] at hj
      set a := uniformGridNode t_k k (j - 1)
      set b := uniformGridNode t_k k j
      have hba : b - a = h := by
        dsimp [a, b]
        rw [uniformGridNode_def, uniformGridNode_def, Nat.cast_sub hj.1, Nat.cast_one]
        have hstep_k : t_k / (k : ℝ) = h := by
          dsimp [t_k]; rw [mul_comm (k : ℝ) h, mul_div_cancel_right₀ h hk_pos.ne']
        rw [hstep_k]; ring
      have hab : a ≤ b := by linarith
      have ha_mem : a ∈ Icc 0 T :=
        ⟨(uniformGridNode_mem_Icc ht_pos.le ((Nat.sub_le j 1).trans hj.2)).1,
          (uniformGridNode_mem_Icc ht_pos.le ((Nat.sub_le j 1).trans hj.2)).2.trans ht_le_T⟩
      have hb_mem : b ∈ Icc 0 T :=
        ⟨(uniformGridNode_mem_Icc ht_pos.le hj.2).1,
          (uniformGridNode_mem_Icc ht_pos.le hj.2).2.trans ht_le_T⟩
      have hsub_int : IntervalIntegrable φ volume a b :=
        hφ_int.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le ht_pos.le]
          exact Icc_subset_Icc (uniformGridNode_mem_Icc ht_pos.le ((Nat.sub_le j 1).trans hj.2)).1
            (uniformGridNode_mem_Icc ht_pos.le hj.2).2)
      have hconst : ((φ a + φ b) / 2) * h = ∫ _ in a..b, ((φ a + φ b) / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, hba]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hsub_int]
      have hpt : ∀ x ∈ Icc a b,
          |(φ a + φ b) / 2 - φ x| ≤
            B₂ * ((t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α)) + L₂ * t_k ^ (1 - α) * h := by
        intro x hx
        have hx_mem : x ∈ Icc 0 T := ⟨ha_mem.1.trans hx.1, hx.2.trans hb_mem.2⟩
        have hpt1 : ∀ z ∈ Icc a b, |φ z - φ x| ≤
            B₂ * ((t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α)) + L₂ * t_k ^ (1 - α) * h := by
          intro z hz
          have hz_mem : z ∈ Icc 0 T := ⟨ha_mem.1.trans hz.1, hz.2.trans hb_mem.2⟩
          have htk_b : 0 ≤ t_k - b := by
            have hb_tk := (uniformGridNode_mem_Icc ht_pos.le hj.2).2
            linarith
          have htk_x : 0 ≤ t_k - x := by linarith [hx.2]
          have htk_z : 0 ≤ t_k - z := by linarith [hz.2]
          have hpow_diff : |(t_k - z) ^ (1 - α) - (t_k - x) ^ (1 - α)| ≤
              (t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α) := by
            have hlo_z : (t_k - b) ^ (1 - α) ≤ (t_k - z) ^ (1 - α) :=
              Real.rpow_le_rpow htk_b (by linarith [hz.2]) hμ.le
            have hhi_z : (t_k - z) ^ (1 - α) ≤ (t_k - a) ^ (1 - α) :=
              Real.rpow_le_rpow htk_z (by linarith [hz.1]) hμ.le
            have hlo_x : (t_k - b) ^ (1 - α) ≤ (t_k - x) ^ (1 - α) :=
              Real.rpow_le_rpow htk_b (by linarith [hx.2]) hμ.le
            have hhi_x : (t_k - x) ^ (1 - α) ≤ (t_k - a) ^ (1 - α) :=
              Real.rpow_le_rpow htk_x (by linarith [hx.1]) hμ.le
            rw [abs_le]; constructor <;> linarith
          have hpow_le : (t_k - z) ^ (1 - α) ≤ t_k ^ (1 - α) :=
            Real.rpow_le_rpow htk_z (by linarith [hz_mem.1]) hμ.le
          have hzx : |z - x| ≤ h := by
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
          have hdecomp : φ z - φ x =
              ((t_k - z) ^ (1 - α) - (t_k - x) ^ (1 - α)) * iteratedDeriv 2 u x +
              (t_k - z) ^ (1 - α) * (iteratedDeriv 2 u z - iteratedDeriv 2 u x) := by
            dsimp [φ]; ring
          rw [hdecomp]
          calc |((t_k - z) ^ (1 - α) - (t_k - x) ^ (1 - α)) * iteratedDeriv 2 u x +
                  (t_k - z) ^ (1 - α) * (iteratedDeriv 2 u z - iteratedDeriv 2 u x)|
              ≤ |(t_k - z) ^ (1 - α) - (t_k - x) ^ (1 - α)| * |iteratedDeriv 2 u x| +
                  |(t_k - z) ^ (1 - α)| * |iteratedDeriv 2 u z - iteratedDeriv 2 u x| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ ((t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α)) * B₂ +
                  t_k ^ (1 - α) * (L₂ * h) := by
                rw [abs_of_nonneg (Real.rpow_nonneg htk_z _)]
                exact add_le_add
                  (mul_le_mul hpow_diff (hB2_on x hx_mem) (abs_nonneg _)
                    (sub_nonneg.mpr (Real.rpow_le_rpow htk_b (by linarith) hμ.le)))
                  (mul_le_mul hpow_le ((hL₂ z hz_mem x hx_mem).trans
                    (mul_le_mul_of_nonneg_left hzx hL₂_nn)) (abs_nonneg _)
                    (Real.rpow_nonneg ht_pos.le _))
            _ = B₂ * ((t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α)) + L₂ * t_k ^ (1 - α) * h := by
                ring
        have hmid_eq : (φ a + φ b) / 2 - φ x = ((φ a - φ x) + (φ b - φ x)) / 2 := by ring
        rw [hmid_eq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
          div_le_iff₀ (two_pos : (0 : ℝ) < 2)]
        have ha_bd := hpt1 a ⟨le_rfl, hab⟩
        have hb_bd := hpt1 b ⟨hab, le_rfl⟩
        linarith [abs_add_le (φ a - φ x) (φ b - φ x)]
      calc |∫ x in a..b, ((φ a + φ b) / 2 - φ x)|
          ≤ ∫ x in a..b, |((φ a + φ b) / 2 - φ x)| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ _ in a..b,
              (B₂ * ((t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α)) + L₂ * t_k ^ (1 - α) * h) :=
            intervalIntegral.integral_mono_on hab
              (IntervalIntegrable.sub intervalIntegrable_const hsub_int).abs
              intervalIntegrable_const hpt
        _ = (B₂ * ((t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α)) + L₂ * t_k ^ (1 - α) * h) * h := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, hba]
    have htele :
        ∑ j ∈ Finset.Icc 1 k,
          (B₂ * ((t_k - uniformGridNode t_k k (j - 1)) ^ (1 - α) -
              (t_k - uniformGridNode t_k k j) ^ (1 - α)) + L₂ * t_k ^ (1 - α) * h) * h =
        (B₂ * t_k ^ (1 - α) + L₂ * t_k ^ (1 - α) * ((k : ℝ) * h)) * h := by
      have h1 : ∀ j : ℕ,
          (B₂ * ((t_k - uniformGridNode t_k k (j - 1)) ^ (1 - α) -
              (t_k - uniformGridNode t_k k j) ^ (1 - α)) + L₂ * t_k ^ (1 - α) * h) * h =
          B₂ * h * (substGridNode 1 α t_k k (j - 1) - substGridNode 1 α t_k k j) +
            L₂ * t_k ^ (1 - α) * h * h := fun j ↦ by
        rw [substGridNode_def, substGridNode_def, Nat.cast_one]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_substGridNode_sub (n := 1) (by omega : k ≠ 0) (by norm_num; exact hα1), Nat.cast_one,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    calc (Real.Gamma (2 - α))⁻¹ * _
        ≤ (Real.Gamma (2 - α))⁻¹ *
            ((B₂ * t_k ^ (1 - α) + L₂ * t_k ^ (1 - α) * t_k) * h) :=
          mul_le_mul_of_nonneg_left (hsum_bd.trans_eq htele) (inv_nonneg.mpr hG_pos.le)
      _ ≤ (Real.Gamma (2 - α))⁻¹ *
            ((B₂ * t_k ^ (1 - α) + L₂ * t_k ^ (1 - α) * T) * h) := by
          gcongr
      _ = (Real.Gamma (2 - α))⁻¹ * (B₂ + L₂ * T) * t_k ^ (1 - α) * h := by ring
  have htk_pow : t_k ^ (1 - α) ≤ T ^ (1 - α) :=
    Real.rpow_le_rpow ht_pos.le ht_le_T hμ.le
  have htri := abs_sub_le
    (discreteCaputoByPartsFirstOrder α h (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) k)
    (ibpCaputoApprox 1 α u t_k k)
    (caputoDerivPaper α u t_k)
  have h1 : (Real.Gamma (2 - α))⁻¹ *
      (4 / 9 * B₃ * h ^ 2 + t_k * (32 / 3 * B₃ * h)) * t_k ^ (1 - α) ≤
      (Real.Gamma (2 - α))⁻¹ * (4 / 9 * B₃ * T + T * (32 / 3 * B₃)) * T ^ (1 - α) * h := by
    have hh_T : h ≤ T := by
      calc T / (N : ℝ) ≤ T / 1 :=
            div_le_div_of_nonneg_left hT.le zero_lt_one (by exact_mod_cast (by omega : 1 ≤ N))
        _ = T := div_one T
    have hh2 : h ^ 2 ≤ T * h := by nlinarith
    calc (Real.Gamma (2 - α))⁻¹ *
          (4 / 9 * B₃ * h ^ 2 + t_k * (32 / 3 * B₃ * h)) * t_k ^ (1 - α)
        ≤ (Real.Gamma (2 - α))⁻¹ *
            (4 / 9 * B₃ * (T * h) + T * (32 / 3 * B₃ * h)) * T ^ (1 - α) := by
          gcongr
      _ = (Real.Gamma (2 - α))⁻¹ * (4 / 9 * B₃ * T + T * (32 / 3 * B₃)) * T ^ (1 - α) * h := by
          ring
  have h2 : (Real.Gamma (2 - α))⁻¹ * (B₂ + L₂ * T) * t_k ^ (1 - α) * h ≤
      (Real.Gamma (2 - α))⁻¹ * (B₂ + L₂ * T) * T ^ (1 - α) * h := by
    gcongr
  linarith

private lemma uniform_subst_error_on_grid {α T : ℝ} {u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hu : ContDiff ℝ 3 u) :
    ∃ C ≥ 0, ∀ {N k : ℕ}, 4 ≤ N → 1 ≤ k → k ≤ N →
      |discreteCaputoSubstFirstOrder α (T / (N : ℝ))
          (fun i : Fin (N + 1) ↦ u ((i : ℕ) * (T / (N : ℝ)))) k -
        caputoDerivPaper α u ((k : ℝ) * (T / (N : ℝ)))| ≤ C * (T / (N : ℝ)) := by
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hμ : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuous_iteratedDeriv 3 le_rfl).continuousOn)
  obtain ⟨L₁, hL₁_nn, hL₁⟩ :=
    exists_lipschitz_iteratedDeriv_on_Icc (u := u) (T := T) (k := 1) (hu.of_le (by norm_num))
  set B₃ : ℝ := max M₃ 0
  have hB₃ : 0 ≤ B₃ := le_max_right M₃ 0
  refine ⟨(Real.Gamma (2 - α))⁻¹ * (4 / 9 * B₃ * T + L₁ / 2) * T ^ (1 - α),
    by positivity, ?_⟩
  intro N k hN hk1 hkN
  set h : ℝ := T / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < h := div_pos hT hN_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set t_k : ℝ := (k : ℝ) * h
  have ht_pos : 0 < t_k := mul_pos hk_pos hh
  have ht_le_T : t_k ≤ T := by
    calc (k : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hh.le
      _ = T := mul_div_cancel₀ T hN_pos.ne'
  have hNh_eq : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
  have hB3_on : ∀ y ∈ Icc 0 ((N : ℝ) * h), |iteratedDeriv 3 u y| ≤ B₃ := fun y hy ↦ by
    rw [hNh_eq] at hy
    simpa only [Real.norm_eq_abs] using (hM₃ y hy).trans (le_max_left M₃ 0)
  have hpert := abs_discreteCaputoSubstFirstOrder_sub_substCaputoApprox_le
    (u := u) hN hkN hh hα1 (fun _ _ ↦ hu.contDiffAt) hB3_on
  have hquad := abs_substCaputoApprox_sub_le_of_lipschitz (n := 1) (α := α) (t := t_k) (L := L₁)
    (f := u) (m := k) le_rfl (by norm_num; exact hα0.le) (by norm_num; exact hα1)
    ht_pos.le (by omega)
    (fun x hx y hy ↦ hL₁ x ⟨hx.1, hx.2.trans ht_le_T⟩ y ⟨hy.1, hy.2.trans ht_le_T⟩)
  have htk_pow : t_k ^ (1 - α) ≤ T ^ (1 - α) := Real.rpow_le_rpow ht_pos.le ht_le_T hμ.le
  have hh_T : h ≤ T := by
    calc T / (N : ℝ) ≤ T / 1 :=
          div_le_div_of_nonneg_left hT.le zero_lt_one (by exact_mod_cast (by omega : 1 ≤ N))
      _ = T := div_one T
  have hh2 : h ^ 2 ≤ T * h := by nlinarith
  have h1 : (Real.Gamma (2 - α))⁻¹ * (4 / 9 * B₃ * h ^ 2) * t_k ^ (1 - α) ≤
      (Real.Gamma (2 - α))⁻¹ * (4 / 9 * B₃ * T) * T ^ (1 - α) * h := by
    calc (Real.Gamma (2 - α))⁻¹ * (4 / 9 * B₃ * h ^ 2) * t_k ^ (1 - α)
        ≤ (Real.Gamma (2 - α))⁻¹ * (4 / 9 * B₃ * (T * h)) * T ^ (1 - α) := by gcongr
      _ = (Real.Gamma (2 - α))⁻¹ * (4 / 9 * B₃ * T) * T ^ (1 - α) * h := by ring
  have h2 : L₁ * t_k ^ ((1 : ℝ) + 1 - α) / (2 * Real.Gamma ((1 : ℝ) + 1 - α) * (k : ℝ)) ≤
      (Real.Gamma (2 - α))⁻¹ * (L₁ / 2) * T ^ (1 - α) * h := by
    have hrpow : t_k ^ ((1 : ℝ) + 1 - α) = t_k * t_k ^ (1 - α) := by
      rw [show (1 : ℝ) + 1 - α = 1 + (1 - α) by ring, Real.rpow_add ht_pos, Real.rpow_one]
    have htk_div : t_k / (k : ℝ) = h := by
      dsimp [t_k]; rw [mul_div_cancel_left₀ h hk_pos.ne']
    rw [hrpow, show (1 : ℝ) + 1 - α = 2 - α by ring,
      show L₁ * (t_k * t_k ^ (1 - α)) / (2 * Real.Gamma (2 - α) * (k : ℝ)) =
        (Real.Gamma (2 - α))⁻¹ * (L₁ / 2) * t_k ^ (1 - α) * (t_k / (k : ℝ)) by ring, htk_div]
    gcongr
  have htri := abs_sub_le
    (discreteCaputoSubstFirstOrder α h (fun i : Fin (N + 1) ↦ u ((i : ℕ) * h)) k)
    (substCaputoApprox 1 α u t_k k)
    (caputoDerivPaper α u t_k)
  linarith

/-- **Endpoint convergence of the discrete substitution Caputo operator**: for $0 < \alpha < 1$,
$T \ge 0$, and $u \in C^3$, as $N \to \infty$ with step $h = T / N$,
$$\lim_{N \to \infty} \mathrm{discreteCaputoSubstFirstOrder}\ \alpha\ (T/N)\
  \bigl(k \mapsto u(k T / N)\bigr)\ N = D^\alpha u(T).$$ -/
theorem tendsto_discreteCaputoSubstFirstOrder_endpoint
    {α T : ℝ} {u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hu : ContDiff ℝ 3 u) :
    Tendsto
      (fun N : ℕ ↦
        discreteCaputoSubstFirstOrder α (T / (N : ℝ))
          (fun i : Fin (N + 1) ↦ u ((i : ℕ) * (T / (N : ℝ)))) N)
      atTop (𝓝 (caputoDerivPaper α u T)) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [caputoDerivPaper_at_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    simp [discreteCaputoSubstFirstOrder_def, Real.zero_rpow (sub_ne_zero.mpr hα1.ne')]
  · obtain ⟨C, hC0, hC⟩ := uniform_subst_error_on_grid hα0 hα1 hT_pos hu
    have hlim : Tendsto (fun N : ℕ ↦ C * (T / (N : ℝ))) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using
        (tendsto_const_nhds (x := C * T)).div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 4] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNT : (N : ℝ) * (T / (N : ℝ)) = T := mul_div_cancel₀ T hN_pos.ne'
    simpa only [Real.norm_eq_abs, hNT] using hC hN (by omega) le_rfl

/-- **Endpoint convergence of the discrete integration-by-parts Caputo operator**: for
$0 < \alpha < 1$, $T \ge 0$, and $u \in C^3$, as $N \to \infty$ with step $h = T / N$,
$$\lim_{N \to \infty} \mathrm{discreteCaputoByPartsFirstOrder}\ \alpha\ (T/N)\
  \bigl(k \mapsto u(k T / N)\bigr)\ N = D^\alpha u(T).$$ -/
theorem tendsto_discreteCaputoByPartsFirstOrder_endpoint
    {α T : ℝ} {u : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hu : ContDiff ℝ 3 u) :
    Tendsto
      (fun N : ℕ ↦
        discreteCaputoByPartsFirstOrder α (T / (N : ℝ))
          (fun i : Fin (N + 1) ↦ u ((i : ℕ) * (T / (N : ℝ)))) N)
      atTop (𝓝 (caputoDerivPaper α u T)) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [caputoDerivPaper_at_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    simp [discreteCaputoByPartsFirstOrder_def, Real.zero_rpow (sub_ne_zero.mpr hα1.ne')]
  · obtain ⟨C, hC0, hC⟩ := uniform_ibp_error_on_grid hα0 hα1 hT_pos hu
    have hlim : Tendsto (fun N : ℕ ↦ C * (T / (N : ℝ))) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using
        (tendsto_const_nhds (x := C * T)).div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 5] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNT : (N : ℝ) * (T / (N : ℝ)) = T := mul_div_cancel₀ T hN_pos.ne'
    simpa only [Real.norm_eq_abs, hNT] using hC hN (by omega) le_rfl

/-- **Asymptotic dual reliability on smooth exact solutions** (Sections 1, 4.1, 4.2, and 5):
for any $C^3$ exact solution $u$ of the first-order quasilinear Caputo equation on $[0, T]$
($T > 0$, $0 < \alpha_i < 1$, continuous coefficients $K_i$) and any positive tolerances
$\varepsilon_{\mathrm{res}}, \varepsilon_{\mathrm{dual}} > 0$, for all sufficiently large $N$,
sampling $U_k = u(k T / N)$ satisfies `IsDualReliableOnGrid` with $U_{\mathrm{subst}} =
U_{\mathrm{ibp}} = U$. -/
theorem isDualReliableOnGrid_of_smooth_solution
    {ι : Type*} [Fintype ι] {T ε_res ε_dual : ℝ}
    {α : ι → ℝ} {K : ι → ℝ → ℝ → ℝ} {f g u : ℝ → ℝ}
    (hT : 0 < T) (hε_res : 0 < ε_res) (hε_dual : 0 < ε_dual)
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hK : ∀ i, Continuous (Function.uncurry (K i)))
    (hu : ContDiff ℝ 3 u)
    (hsol : IsQuasilinearCaputoSolutionOn α K f g u (Icc 0 T)) :
    ∀ᶠ N : ℕ in atTop,
      let h := T / (N : ℝ)
      let U : Fin (N + 1) → ℝ := fun k ↦ u ((k : ℕ) * h)
      IsDualReliableOnGrid h (u 0) ε_res ε_dual α K f g U U := by
  have hK_bd : ∀ i : ι, ∃ B ≥ 0, ∀ x ∈ Icc 0 T, |K i (u x) x| ≤ B := fun i ↦ by
    have hcont : ContinuousOn (fun x ↦ K i (u x) x) (Icc 0 T) :=
      ((hK i).comp (hu.continuous.prodMk continuous_id)).continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max B 0, le_max_right B 0, fun x hx ↦
      by simpa only [Real.norm_eq_abs] using (hB x hx).trans (le_max_left B 0)⟩
  choose BK hBK0 hBK using hK_bd
  have hsubst_unif : ∀ i : ι, ∃ C ≥ 0, ∀ {N k : ℕ}, 5 ≤ N → 1 ≤ k → k ≤ N →
      |discreteCaputoSubstFirstOrder (α i) (T / (N : ℝ))
          (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k -
        caputoDerivPaper (α i) u ((k : ℝ) * (T / (N : ℝ)))| ≤ C * (T / (N : ℝ)) := fun i ↦ by
    obtain ⟨C, hC0, hC⟩ := uniform_subst_error_on_grid (hα0 i) (hα1 i) hT hu
    exact ⟨C, hC0, fun hN hk1 hkN ↦ hC (by omega) hk1 hkN⟩
  have hibp_unif : ∀ i : ι, ∃ C ≥ 0, ∀ {N k : ℕ}, 5 ≤ N → 1 ≤ k → k ≤ N →
      |discreteCaputoByPartsFirstOrder (α i) (T / (N : ℝ))
          (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k -
        caputoDerivPaper (α i) u ((k : ℝ) * (T / (N : ℝ)))| ≤ C * (T / (N : ℝ)) := fun i ↦
    uniform_ibp_error_on_grid (hα0 i) (hα1 i) hT hu
  choose Cs hCs0 hCs using hsubst_unif
  choose Cb hCb0 hCb using hibp_unif
  set Ctot : ℝ := ∑ i : ι, BK i * max (Cs i) (Cb i)
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hBK0 i) (le_trans (hCs0 i) (le_max_left _ _))
  have hlim : Tendsto (fun N : ℕ ↦ Ctot * (T / (N : ℝ))) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (tendsto_const_nhds (x := Ctot * T)).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 5, hlim.eventually (Iio_mem_nhds hε_res)] with N hN hN_lt
  dsimp only
  rw [isDualReliableOnGrid_iff]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_nn : 0 ≤ T / (N : ℝ) := div_nonneg hT.le hN_pos.le
  have hu0 : |(fun k : Fin (N + 1) ↦ u ((k : ℕ) * (T / (N : ℝ)))) 0 - u 0| ≤ ε_res := by
    simp [hε_res.le]
  have hx_mem : ∀ (k : ℕ), k ≤ N → (k : ℝ) * (T / (N : ℝ)) ∈ Icc 0 T := fun k hk ↦
    ⟨by positivity, by
      calc (k : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_nn
        _ = T := mul_div_cancel₀ T hN_pos.ne'⟩
  have hres_subst : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N),
      |discreteQLSubstResidualFirstOrder α K f g
        (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) (T / (N : ℝ)) ⟨k, by omega⟩| ≤
        ε_res := by
    intro k hk
    set x := (k : ℝ) * (T / (N : ℝ))
    have hexact := hsol x (hx_mem k hk.2)
    rw [quasilinearCaputoLHS_def] at hexact
    rw [discreteQLSubstResidualFirstOrder_def]
    dsimp only
    have heq : g (u x) - ((∑ i, K i (u x) x *
        discreteCaputoSubstFirstOrder (α i) (T / (N : ℝ))
          (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k) + f x) =
        ∑ i, K i (u x) x * (caputoDerivPaper (α i) u x -
          discreteCaputoSubstFirstOrder (α i) (T / (N : ℝ))
            (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k) := by
      rw [← hexact, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq]
    calc |∑ i, K i (u x) x * (caputoDerivPaper (α i) u x -
            discreteCaputoSubstFirstOrder (α i) (T / (N : ℝ))
              (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k)|
        ≤ ∑ i, |K i (u x) x * (caputoDerivPaper (α i) u x -
            discreteCaputoSubstFirstOrder (α i) (T / (N : ℝ))
              (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (BK i * max (Cs i) (Cb i)) * (T / (N : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
          have h1 := hBK i x (hx_mem k hk.2)
          have h2 : |discreteCaputoSubstFirstOrder (α i) (T / (N : ℝ))
                (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k -
              caputoDerivPaper (α i) u x| ≤ max (Cs i) (Cb i) * (T / (N : ℝ)) :=
            (hCs i hN hk.1 hk.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_nn)
          calc |K i (u x) x| * _
              ≤ BK i * (max (Cs i) (Cb i) * (T / (N : ℝ))) :=
                mul_le_mul h1 h2 (abs_nonneg _) (hBK0 i)
            _ = (BK i * max (Cs i) (Cb i)) * (T / (N : ℝ)) := by ring
      _ = Ctot * (T / (N : ℝ)) := by rw [← Finset.sum_mul]
      _ ≤ ε_res := le_of_lt hN_lt
  have hres_ibp : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N),
      |discreteQLByPartsResidualFirstOrder α K f g
        (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) (T / (N : ℝ)) ⟨k, by omega⟩| ≤
        ε_res := by
    intro k hk
    set x := (k : ℝ) * (T / (N : ℝ))
    have hexact := hsol x (hx_mem k hk.2)
    rw [quasilinearCaputoLHS_def] at hexact
    rw [discreteQLByPartsResidualFirstOrder_def]
    dsimp only
    have heq : g (u x) - ((∑ i, K i (u x) x *
        discreteCaputoByPartsFirstOrder (α i) (T / (N : ℝ))
          (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k) + f x) =
        ∑ i, K i (u x) x * (caputoDerivPaper (α i) u x -
          discreteCaputoByPartsFirstOrder (α i) (T / (N : ℝ))
            (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k) := by
      rw [← hexact, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq]
    calc |∑ i, K i (u x) x * (caputoDerivPaper (α i) u x -
            discreteCaputoByPartsFirstOrder (α i) (T / (N : ℝ))
              (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k)|
        ≤ ∑ i, |K i (u x) x * (caputoDerivPaper (α i) u x -
            discreteCaputoByPartsFirstOrder (α i) (T / (N : ℝ))
              (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (BK i * max (Cs i) (Cb i)) * (T / (N : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
          have h1 := hBK i x (hx_mem k hk.2)
          have h2 : |discreteCaputoByPartsFirstOrder (α i) (T / (N : ℝ))
                (fun j : Fin (N + 1) ↦ u ((j : ℕ) * (T / (N : ℝ)))) k -
              caputoDerivPaper (α i) u x| ≤ max (Cs i) (Cb i) * (T / (N : ℝ)) :=
            (hCb i hN hk.1 hk.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh_nn)
          calc |K i (u x) x| * _
              ≤ BK i * (max (Cs i) (Cb i) * (T / (N : ℝ))) :=
                mul_le_mul h1 h2 (abs_nonneg _) (hBK0 i)
            _ = (BK i * max (Cs i) (Cb i)) * (T / (N : ℝ)) := by ring
      _ = Ctot * (T / (N : ℝ)) := by rw [← Finset.sum_mul]
      _ ≤ ε_res := le_of_lt hN_lt
  exact ⟨hu0, hu0, hres_subst, hres_ibp, fun k ↦ by simp [hε_dual.le]⟩

end Papers.arxiv_2112_09258
