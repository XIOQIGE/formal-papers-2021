module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Defs

import Mathlib.Tactic

/-!
# Dual-Correlation Memorization Bound (`thm::other-memo`)

Formalization of the dual-correlation loss-derivative bound `lossDerivSum_le_of_dual_bound` and
Theorem `thm::other-memo` (`memorization_of_dual_bound`) from Section 4 and Appendix A
(`text.tex:567-571, 955-1011`) of `arXiv:2104.11895v1`.

## Main declarations

- `Papers.arxiv_2104_11895.lossDerivSum_le_of_dual_bound`: bounds
  $\sum_{i=1}^n \ell'(-y_i f(x_i; \theta)) \le (C + 2E)/\gamma$ from a dual correlation bound
  over the $d - r + 1$ periodic mask templates.
- `Papers.arxiv_2104_11895.memorization_of_dual_bound`: Theorem `thm::other-memo`, bounding
  $R_n(\theta; f) \le (C + 2E) / (\ell'(0)\gamma n)$ (generalizing the paper statement by not
  requiring $m \ge (n + 1)(d - r + 1)$, $C > 0$, or $n \ge 1$).
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators
open Finset

namespace Papers.arxiv_2104_11895

private lemma abs_sum_lossDeriv_mul_teacher_le {d r n m : ℕ} {ℓ : ℝ → ℝ}
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {C : ℝ} {θ : NetParams d m}
    (hφ : IsPeriodicMaskSeries d r φ)
    (hdual : ∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i *
        relu ⟪u, maskProd (x i) (φ s.1)⟫_ℝ| ≤ C)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : h ∈ teacherClass φ) :
    |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i * h (x i)| ≤ C := by
  rcases hh with ⟨M, c, v, _, hc, hv, hrepr⟩
  let ell' : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet φ θ (x i)))
  have hswap :
      (∑ i : Fin n, ell' i * y i * h (x i)) =
        ∑ j : Fin M, c j *
          (∑ i : Fin n, ell' i * y i * relu ⟪v j, maskProd (x i) (φ j.1)⟫_ℝ) := by
    calc (∑ i : Fin n, ell' i * y i * h (x i))
        = ∑ i : Fin n, ell' i * y i *
            (∑ j : Fin M, c j * relu ⟪v j, maskProd (x i) (φ j.1)⟫_ℝ) := by
            simp_rw [hrepr]
      _ = ∑ i : Fin n, ∑ j : Fin M,
            c j * (ell' i * y i * relu ⟪v j, maskProd (x i) (φ j.1)⟫_ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ j : Fin M, ∑ i : Fin n,
            c j * (ell' i * y i * relu ⟪v j, maskProd (x i) (φ j.1)⟫_ℝ) := Finset.sum_comm
      _ = ∑ j : Fin M, c j *
            (∑ i : Fin n, ell' i * y i * relu ⟪v j, maskProd (x i) (φ j.1)⟫_ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]
  change |∑ i : Fin n, ell' i * y i * h (x i)| ≤ C
  rw [hswap]
  calc |∑ j : Fin M, c j *
          (∑ i : Fin n, ell' i * y i * relu ⟪v j, maskProd (x i) (φ j.1)⟫_ℝ)|
      ≤ ∑ j : Fin M, |c j *
          (∑ i : Fin n, ell' i * y i * relu ⟪v j, maskProd (x i) (φ j.1)⟫_ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin M, |c j| *
          |∑ i : Fin n, ell' i * y i * relu ⟪v j, maskProd (x i) (φ j.1)⟫_ℝ| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin M, |c j| * C := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          let s : Fin (d - r + 1) :=
            ⟨j.1 % (d - r + 1), Nat.mod_lt j.1 (isPeriodicMaskSeries_period_pos hφ)⟩
          have hmod : φ j.1 = φ s.1 := isPeriodicMaskSeries_mod hφ j.1
          simpa only [ell', hmod] using hdual s (v j) (hv j).le
    _ = (∑ j : Fin M, |c j|) * C := (Finset.sum_mul _ _ _).symm
    _ = C := by rw [hc, one_mul]

private lemma sum_lossDeriv_mul_teacher_ge {d r n : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {E gamma : ℝ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : IsPeriodicMaskSeries d r φ) (hℓ : LossAssumptions ℓ a)
    (hdata : DatasetAssumptions φ x y E gamma)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : h ∈ teacherClass φ)
    (hmargin : (n : ℝ) - E ≤
      ((Finset.univ.filter fun i : Fin n ↦ gamma ≤ y i * h (x i)).card : ℝ)) :
    gamma * (∑ i : Fin n, deriv ℓ (-(y i * f (x i)))) - 2 * E ≤
      ∑ i : Fin n, deriv ℓ (-(y i * f (x i))) * y i * h (x i) := by
  let ell' : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * f (x i)))
  let p : Fin n → Prop := fun i ↦ gamma ≤ y i * h (x i)
  classical
  let Ω : Finset (Fin n) := Finset.univ.filter p
  let Ωc : Finset (Fin n) := Finset.univ.filter (fun i ↦ ¬ p i)
  have hsplit_main :
      (∑ i : Fin n, ell' i * y i * h (x i)) =
        (∑ i ∈ Ω, ell' i * y i * h (x i)) + (∑ i ∈ Ωc, ell' i * y i * h (x i)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm
  have hsplit_ell :
      (∑ i : Fin n, ell' i) = (∑ i ∈ Ω, ell' i) + (∑ i ∈ Ωc, ell' i) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ p ell').symm
  have hΩ_ge : (∑ i ∈ Ω, ell' i) * gamma ≤ ∑ i ∈ Ω, ell' i * y i * h (x i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hp : gamma ≤ y i * h (x i) := (Finset.mem_filter.mp hi).2
    calc ell' i * gamma ≤ ell' i * (y i * h (x i)) :=
          mul_le_mul_of_nonneg_left hp (hℓ.deriv_nonneg _)
      _ = ell' i * y i * h (x i) := by ring
  have hcard_sum : (Ω.card : ℝ) + (Ωc.card : ℝ) = (n : ℝ) := by
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ p (fun _ : Fin n ↦ (1 : ℝ))
    simpa [Ω, Ωc] using hs
  have hΩc_card : (Ωc.card : ℝ) ≤ E := by linarith
  have hΩc_le : ∑ i ∈ Ωc, ell' i * (gamma - y i * h (x i)) ≤ 2 * E := by
    calc ∑ i ∈ Ωc, ell' i * (gamma - y i * h (x i))
        ≤ ∑ _i ∈ Ωc, (2 : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hnot : ¬ gamma ≤ y i * h (x i) := (Finset.mem_filter.mp hi).2
          have hy_abs : |y i| = 1 := by
            rcases hdata.y_pm_one i with hy | hy <;> simp [hy]
          have hh_abs : |h (x i)| ≤ 1 :=
            abs_le_one_of_mem_teacherClass hφ.binary hh (hdata.x_norm_le i)
          have hyh_abs : |y i * h (x i)| ≤ 1 := by
            rw [abs_mul, hy_abs, one_mul]
            exact hh_abs
          have hyh_ge : -1 ≤ y i * h (x i) := neg_le_of_abs_le hyh_abs
          have hdiff_nn : 0 ≤ gamma - y i * h (x i) := by linarith [not_le.mp hnot]
          have hdiff_le : gamma - y i * h (x i) ≤ 2 := by linarith [hdata.gamma_le_one]
          calc ell' i * (gamma - y i * h (x i))
              ≤ 1 * 2 := mul_le_mul (hℓ.deriv_le_one _) hdiff_le hdiff_nn zero_le_one
            _ = 2 := one_mul 2
      _ = (Ωc.card : ℝ) * 2 := by simp
      _ ≤ 2 * E := by linarith
  change gamma * (∑ i : Fin n, ell' i) - 2 * E ≤ ∑ i : Fin n, ell' i * y i * h (x i)
  have halg :
      (∑ i : Fin n, ell' i) * gamma - ∑ i ∈ Ωc, ell' i * (gamma - y i * h (x i)) =
        (∑ i ∈ Ω, ell' i) * gamma + ∑ i ∈ Ωc, ell' i * y i * h (x i) := by
    rw [hsplit_ell, add_mul]
    have hmul_c : (∑ i ∈ Ωc, ell' i) * gamma = ∑ i ∈ Ωc, ell' i * gamma :=
      Finset.sum_mul _ _ _
    have hsub :
        (∑ i ∈ Ωc, ell' i * gamma) - ∑ i ∈ Ωc, ell' i * (gamma - y i * h (x i)) =
          ∑ i ∈ Ωc, ell' i * y i * h (x i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  rw [hsplit_main]
  linarith

/-- **Loss-derivative sum bound** (`eq::other-memo::1` in Appendix A of `arXiv:2104.11895v1`):
under `IsPeriodicMaskSeries`, `LossAssumptions`, and `DatasetAssumptions`, a uniform dual
correlation bound `C` across the `d - r + 1` unique mask templates implies
`∑ i, ℓ'(-y_i f(x_i; θ)) ≤ (C + 2 E) / γ`. -/
theorem lossDerivSum_le_of_dual_bound {d r n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {E gamma C : ℝ} {θ : NetParams d m}
    (hφ : IsPeriodicMaskSeries d r φ) (hℓ : LossAssumptions ℓ a)
    (hdata : DatasetAssumptions φ x y E gamma)
    (hdual : ∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i *
        relu ⟪u, maskProd (x i) (φ s.1)⟫_ℝ| ≤ C) :
    ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) ≤ (C + 2 * E) / gamma := by
  obtain ⟨h, hh, hmargin⟩ := hdata.margin_teacher
  have h_upper := abs_sum_lossDeriv_mul_teacher_le hφ hdual hh
  have h_lower := sum_lossDeriv_mul_teacher_ge (reluNet φ θ) hφ hℓ hdata hh hmargin
  have h_le : ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i * h (x i) ≤ C :=
    (le_abs_self _).trans h_upper
  have hmul : (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i)))) * gamma ≤ C + 2 * E := by
    linarith
  exact (le_div_iff₀ hdata.gamma_pos).mpr hmul

/-- **Theorem `thm::other-memo` (Memorization)**: under `IsPeriodicMaskSeries`, `LossAssumptions`,
and `DatasetAssumptions`, any parameter vector `θ` whose dual correlation across the `d - r + 1`
periodic mask templates is at most `C` achieves training error at most `(C + 2 E) / (ℓ'(0) γ n)`.
(Generalizes the paper statement by requiring neither `m ≥ (n + 1)(d - r + 1)`, `C > 0`, nor
`n ≥ 1`.) -/
theorem memorization_of_dual_bound {d r n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ}
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {E gamma C : ℝ} {θ : NetParams d m}
    (hφ : IsPeriodicMaskSeries d r φ) (hℓ : LossAssumptions ℓ a)
    (hdata : DatasetAssumptions φ x y E gamma)
    (hdual : ∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i *
        relu ⟪u, maskProd (x i) (φ s.1)⟫_ℝ| ≤ C) :
    trainingError φ x y θ ≤ (C + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    rw [trainingError_def]
    simp
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let S : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦ y i ≠ classSign (reluNet φ θ (x i))
    have hcard_le : (S.card : ℝ) * deriv ℓ 0 ≤ (C + 2 * E) / gamma := by
      calc (S.card : ℝ) * deriv ℓ 0
          = ∑ _i ∈ S, deriv ℓ 0 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, deriv ℓ (-(y i * reluNet φ θ (x i))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hne : y i ≠ classSign (reluNet φ θ (x i)) := (Finset.mem_filter.mp hi).2
            exact hℓ.deriv_zero_le_of_nonneg (neg_mul_nonneg_of_ne_classSign (hdata.y_pm_one i) hne)
        _ ≤ ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ hℓ.deriv_nonneg _
        _ ≤ (C + 2 * E) / gamma := lossDerivSum_le_of_dual_bound hφ hℓ hdata hdual
    have hden_pos : 0 < deriv ℓ 0 * gamma * (n : ℝ) :=
      mul_pos (mul_pos hℓ.deriv_zero_pos hdata.gamma_pos) hn_pos
    have hte : trainingError φ x y θ = (S.card : ℝ) / (n : ℝ) := by
      rw [trainingError_def]
      split_ifs
      rfl
    rw [hte, div_le_div_iff₀ hn_pos hden_pos]
    have hmul : (S.card : ℝ) * deriv ℓ 0 * gamma ≤ C + 2 * E :=
      (le_div_iff₀ hdata.gamma_pos).mp hcard_le
    calc (S.card : ℝ) * (deriv ℓ 0 * gamma * (n : ℝ))
        = ((S.card : ℝ) * deriv ℓ 0 * gamma) * (n : ℝ) := by ring
      _ ≤ (C + 2 * E) * (n : ℝ) := mul_le_mul_of_nonneg_right hmul hn_pos.le

end Papers.arxiv_2104_11895
