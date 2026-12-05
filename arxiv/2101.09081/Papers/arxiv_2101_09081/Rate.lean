module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan
   Li, Qiao-Li Dong, "Convergence Analysis of Projection Method for Variational Inequalities",
   arXiv:2101.09081 (v1), https://arxiv.org/abs/2101.09081, DOI:
   https://doi.org/10.1007/s40314-019-0955-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09081.Algorithm

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sublinear Convergence Rate of the Inertial Projection-Type Method

This module formalizes Section 5 (`\label{Sec:Rate}`) of Yekini Shehu, Olaniyi S. Iyiola,
Xiao-Huan Li, and Qiao-Li Dong, *Convergence Analysis of Projection Method for Variational
Inequalities* (`arXiv:2101.09081v1`), establishing the nonasymptotic $O(1/n)$ convergence rate of
the squared step-projection residual $\|x_{i+1} - w_i\|^2$ for the inertial projection-type
algorithm, together with the exact stopping characterization $x_{n+1} = w_n \implies x_{n+1} \in
\mathrm{SOL}$, the resulting $O(1/\varepsilon)$ iteration complexity bound, the zero-inertia
specialization $\alpha_n = 0$, and a one-dimensional counterexample showing that the minimum over
$1 \le i \le n$ cannot be dropped at $i = n$ when $\alpha_n = 0$.

## Main declarations

- **Convergence-rate constant and parameter bounds**:
  `Papers.«arxiv-2101.09081».rateConstant`,
  `Papers.«arxiv-2101.09081».rateConstant_def`,
  `Papers.«arxiv-2101.09081».rateConstant_apply`,
  `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.one_le_rateConstant`,
  `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.rateConstant_pos`.
- **Partial-sum and nonasymptotic $O(1/n)$ bounds**:
  `Papers.«arxiv-2101.09081».sum_norm_algSeq_succ_sub_algW_sq_le_sharp_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».sum_norm_algSeq_succ_sub_algW_sq_le_sharp`,
  `Papers.«arxiv-2101.09081».sum_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».sum_norm_algSeq_succ_sub_algW_sq_le`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_algW_sq_le`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_algW_sq_le_rateConstant`,
  `Papers.«arxiv-2101.09081».exists_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».exists_norm_algSeq_succ_sub_algW_sq_le`,
  `Papers.«arxiv-2101.09081».inf_norm_rawAlgSeq_succ_sub_rawAlgW_sq_le_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».inf_norm_rawAlgSeq_succ_sub_rawAlgW_sq_le`.
- **Exact stopping optimality, $O(1/\varepsilon)$ complexity, and zero-inertia rate**:
  `Papers.«arxiv-2101.09081».algW_eq_algZ_of_algSeq_succ_eq_algW`,
  `Papers.«arxiv-2101.09081».mem_viSolSet_of_algSeq_succ_eq_algW`,
  `Papers.«arxiv-2101.09081».mem_viSolSet_of_algSeq_succ_eq_algW_raw`,
  `Papers.«arxiv-2101.09081».exists_norm_algSeq_succ_sub_algW_sq_lt_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».exists_norm_algSeq_succ_sub_algW_sq_lt`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_sq_le_zero_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_sq_le_of_zero_inertia`,
  `Papers.«arxiv-2101.09081».exists_counterexample_zero_inertia_last_iterate`.

## Source correspondence

Anchored to `YN_Weak-PseudoVI_012018__1_.tex` (`arXiv:2101.09081v1`,
Section 5 `\label{Sec:Rate}`):

- Theorem 5.1 (`\label{t33}`, `\eqref{asusu8}`): `Papers.«arxiv-2101.09081».rateConstant`,
  `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.one_le_rateConstant`,
  `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.rateConstant_pos`,
  `Papers.«arxiv-2101.09081».sum_norm_algSeq_succ_sub_algW_sq_le_sharp_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».sum_norm_algSeq_succ_sub_algW_sq_le_sharp`,
  `Papers.«arxiv-2101.09081».sum_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».sum_norm_algSeq_succ_sub_algW_sq_le`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_algW_sq_le`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_algW_sq_le_rateConstant`,
  `Papers.«arxiv-2101.09081».exists_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».exists_norm_algSeq_succ_sub_algW_sq_le`,
  `Papers.«arxiv-2101.09081».inf_norm_rawAlgSeq_succ_sub_rawAlgW_sq_le_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».inf_norm_rawAlgSeq_succ_sub_rawAlgW_sq_le`.
- Remark 5.2 (`\label{Rem:DiscussionConvergence}`):
  `Papers.«arxiv-2101.09081».algW_eq_algZ_of_algSeq_succ_eq_algW`,
  `Papers.«arxiv-2101.09081».mem_viSolSet_of_algSeq_succ_eq_algW`,
  `Papers.«arxiv-2101.09081».mem_viSolSet_of_algSeq_succ_eq_algW_raw`,
  `Papers.«arxiv-2101.09081».exists_norm_algSeq_succ_sub_algW_sq_lt_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».exists_norm_algSeq_succ_sub_algW_sq_lt`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_sq_le_zero_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_sq_le_of_zero_inertia`,
  `Papers.«arxiv-2101.09081».exists_counterexample_zero_inertia_last_iterate`.

## Formalization notes

- **Statement discrepancy in Remark 5.2 (`\label{Rem:DiscussionConvergence}`,
  `arXiv:2101.09081v1`, lines 839–840)**:
  The final sentence of Remark 5.2 states that if $\alpha_n = 0$ for all $n$, then the minimum
  $\min_{1 \le i \le n}$ in Theorem 5.1 (`\label{t33}`) can be removed by setting $i = n$. Because
  the Armijo step size $\eta_n = \gamma^{m_n}$ and separating half-space $C_n$ vary with $n$, the
  step displacements $\|x_{i+1} - x_i\|$ need not be nonincreasing when $\alpha_n = 0$: an early
  Armijo backtracking step can produce a small first step $\|x_2 - x_1\|$ followed by a larger step
  $\|x_3 - x_2\|$, violating the unminimized $i = n$ inequality at $n = 2$. This is witnessed on
  `ℝ` (`C = Set.univ`, where `algSeq` and `rawAlgSeq` coincide) by
  `Papers.«arxiv-2101.09081».exists_counterexample_zero_inertia_last_iterate` using
  $F(t) = \min(100t, \max(1/2, 2t - 9/10))$, $\sigma = 1/2$, $\gamma = 1/10$, and $x_0 = 1$, for
  which $0 \in \mathrm{SOL}$, $x_2 = 89/100$, $x_3 = 1/100$, and
  $\|x_3 - w_2\|^2 = 484/625 > 1/2 = \|x_0 - 0\|^2 / 2$ (and strictly exceeds
  $\mathrm{rateConstant}(\alpha, 0, \beta)\|x_0 - 0\|^2 / 2$ as well). Retaining
  $\min_{1 \le i \le n}$ while simplifying $w_i = x_i$ and the rate constant to $1$ gives the
  repaired zero-inertia bounds
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_sq_le_zero_of_pseudoMonotone` and
  `Papers.«arxiv-2101.09081».inf_norm_algSeq_succ_sub_sq_le_of_zero_inertia`.
-/

public section

namespace Papers.arxiv_2101_09081

open Filter Finset Set Topology
open scoped InnerProductSpace

/-! ### Convergence-Rate Constant and Polynomial Dominance -/

section RateConstant

/-- Nonasymptotic convergence-rate constant
`1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - α₀) / (1 - α))` bounding the scaled squared
step-projection residual sum of the inertial projection-type method. -/
noncomputable def rateConstant (α α₀ β : ℝ) : ℝ :=
  1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - α₀) / (1 - α))

theorem rateConstant_def (α α₀ β : ℝ) :
    rateConstant α α₀ β =
      1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - α₀) / (1 - α)) := by
  unfold rateConstant
  rfl

@[simp, grind =]
theorem rateConstant_apply (α α₀ β : ℝ) :
    rateConstant α α₀ β =
      1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - α₀) / (1 - α)) :=
  rateConstant_def α α₀ β

/-- Under `IsAdmissibleParamSchedule αSeq α β δ σ`, the rate constant
`rateConstant α (αSeq 0) β` is at least `1`. -/
theorem IsAdmissibleParamSchedule.one_le_rateConstant {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) :
    1 ≤ rateConstant α (αSeq 0) β := by
  rw [rateConstant_def]
  have hα : 0 ≤ α := h.alpha_nonneg
  have h1α : 0 < 1 - α := h.one_sub_alpha_pos
  have hβ : 0 < β := h.beta_pos
  have h1α₀ : 0 ≤ 1 - αSeq 0 := by linarith [h.alphaSeq_le 0, h.alpha_lt_one]
  have hnonneg :
      0 ≤ (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α)) := by
    positivity
  linarith

/-- Strict positivity `0 < rateConstant α (αSeq 0) β` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.rateConstant_pos {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) :
    0 < rateConstant α (αSeq 0) β :=
  zero_lt_one.trans_le h.one_le_rateConstant

private lemma beta_le_one_sub_three_mul_alpha {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : β ≤ 1 - 3 * α := by
  have hden : 0 < α + δ * σ := h.alpha_add_delta_sigma_pos
  have hmul : β * (α + δ * σ) < δ * σ - (α * (1 + α) + α * σ * δ) * (α + δ * σ) := by
    have hlt : β + (α * (1 + α) + α * σ * δ) < δ * σ / (α + δ * σ) := by linarith [h.beta_bound]
    linarith [(lt_div_iff₀ hden).mp hlt]
  have hid : δ * σ - (α * (1 + α) + α * σ * δ) * (α + δ * σ) =
      (1 - 3 * α) * (α + δ * σ) - α * (α + δ * σ - 1) ^ 2 := by ring
  have hsq : 0 ≤ α * (α + δ * σ - 1) ^ 2 := mul_nonneg h.alpha_nonneg (sq_nonneg _)
  exact (mul_lt_mul_iff_left₀ hden).mp (by linarith) |>.le

private lemma sharp_factor_le_rateConstant_at_crit {a a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₀_le : a₀ ≤ a) (ha : a < 1 / 3) :
    (1 - a₀) * (1 - a) ^ 2 / (1 - 3 * a) ≤
      1 + (a / (1 - a) + a * (1 - a) / (1 - 3 * a)) * (1 + (1 - a₀) / (1 - a)) := by
  set p : ℝ := 1 - 3 * a
  set q : ℝ := 1 - a
  have hp : 0 < p := by dsimp only [p]; linarith
  have hq : 0 < q := by dsimp only [q]; linarith
  have hs : 0 ≤ a - a₀ := sub_nonneg.mpr ha₀_le
  rw [div_le_iff₀ hp]
  have hrew : (1 + (a / q + a * q / p) * (1 + (1 - a₀) / q)) * (p * q ^ 2) =
      p * q ^ 2 + a * (p + q ^ 2) * (q + (1 - a₀)) := by field_simp
  have hid : p * q ^ 2 + a * (p + q ^ 2) * (q + (1 - a₀)) - (1 - a₀) * q ^ 4 =
      a₀ * ((16 + 176 * p + 114 * p ^ 2 + 17 * p ^ 3 + p ^ 4) / 81) +
        (a - a₀) * ((4 + 57 * p + 18 * p ^ 2 + 2 * p ^ 3) / 27) := by
    dsimp only [p, q]
    ring
  have hdiff : 0 ≤ p * q ^ 2 + a * (p + q ^ 2) * (q + (1 - a₀)) - (1 - a₀) * q ^ 4 := by
    rw [hid]
    positivity
  have hmul : (1 - a₀) * q ^ 2 * q ^ 2 ≤
      (1 + (a / q + a * q / p) * (1 + (1 - a₀) / q)) * p * q ^ 2 := by
    nlinarith [hrew, hdiff]
  exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hq)

private lemma sharp_factor_le_rateConstant {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) :
    (1 - αSeq 1) * (1 - α) ^ 2 / (1 - 3 * α) ≤ rateConstant α (αSeq 0) β := by
  have hα3 : α < 1 / 3 := h.alpha_lt_one_third
  have h13 : 0 < 1 - 3 * α := by linarith
  have h1α : 0 < 1 - α := h.one_sub_alpha_pos
  have hstep1 : (1 - αSeq 1) * (1 - α) ^ 2 / (1 - 3 * α) ≤
      (1 - αSeq 0) * (1 - α) ^ 2 / (1 - 3 * α) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [h.alphaSeq_mono 0]) (sq_nonneg _)) h13.le
  have hstep2 := sharp_factor_le_rateConstant_at_crit (h.alphaSeq_nonneg 0) (h.alphaSeq_le 0) hα3
  have hstep3 :
      1 + (α / (1 - α) + α * (1 - α) / (1 - 3 * α)) * (1 + (1 - αSeq 0) / (1 - α)) ≤
        rateConstant α (αSeq 0) β := by
    rw [rateConstant_def]
    have h1α₀ : 0 ≤ 1 - αSeq 0 := by linarith [h.alphaSeq_le 0, h.alpha_lt_one]
    have hfac2 : 0 ≤ 1 + (1 - αSeq 0) / (1 - α) := by positivity
    have hdiv : α * (1 - α) / (1 - 3 * α) ≤ α * (1 - α) / β :=
      div_le_div_of_nonneg_left (mul_nonneg h.alpha_nonneg h1α.le) h.beta_pos
        (beta_le_one_sub_three_mul_alpha h)
    nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

private lemma inf_Icc_one_le_div_of_sum_le {f : ℕ → ℝ} {B : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hsum : ∑ i ∈ Finset.Icc 1 n, f i ≤ B) :
    (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) f ≤ B / (n : ℝ) := by
  set m := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) f
  have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hmul : (n : ℝ) * m ≤ ∑ i ∈ Finset.Icc 1 n, f i := by
    calc (n : ℝ) * m = (Finset.Icc 1 n).card • m := by rw [hcard, nsmul_eq_mul]
      _ = ∑ _i ∈ Finset.Icc 1 n, m := (Finset.sum_const m).symm
      _ ≤ ∑ i ∈ Finset.Icc 1 n, f i := Finset.sum_le_sum fun i hi ↦ Finset.inf'_le f hi
  exact (le_div_iff₀' (Nat.cast_pos.mpr (by omega))).mpr (hmul.trans hsum)

end RateConstant

/-! ### Sharp Lyapunov Telescoping and Nonasymptotic $O(1/n)$ Rate Bounds -/

section LyapunovIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma lyapunov_nonneg {αSeq : ℕ → ℝ} {α : ℝ}
    (hα_nonneg : ∀ k, 0 ≤ αSeq k) (hα_le : ∀ k, αSeq k ≤ α) (hα₁ : α < 1)
    (x : ℕ → H) (xStar : H) (k : ℕ) :
    0 ≤ ‖x k - xStar‖ ^ 2 - αSeq k * ‖x (k - 1) - xStar‖ ^ 2 +
      (α * (1 + α) / (1 - α)) * ‖x k - x (k - 1)‖ ^ 2 := by
  have hα : 0 ≤ α := (hα_nonneg 0).trans (hα_le 0)
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have h1αk : 0 < 1 - αSeq k := by linarith [hα_le k]
  have hid := norm_affine_combo_sq_eq (1 - αSeq k) (x k - xStar) (x k - x (k - 1))
  have hsub1 : 1 - (1 - αSeq k) = αSeq k := by ring
  have hsub2 : (x k - xStar) - (x k - x (k - 1)) = x (k - 1) - xStar := by abel
  rw [hsub1, hsub2] at hid
  have hsq : 0 ≤ (1 - αSeq k) * ‖x k - xStar‖ ^ 2 + αSeq k * ‖x k - x (k - 1)‖ ^ 2 -
      (1 - αSeq k) * αSeq k * ‖x (k - 1) - xStar‖ ^ 2 := by
    rw [← hid]
    exact sq_nonneg _
  have hdiv : 0 ≤ ‖x k - xStar‖ ^ 2 - αSeq k * ‖x (k - 1) - xStar‖ ^ 2 +
      (αSeq k / (1 - αSeq k)) * ‖x k - x (k - 1)‖ ^ 2 := by
    have hmul : 0 ≤ (1 - αSeq k) * (‖x k - xStar‖ ^ 2 - αSeq k * ‖x (k - 1) - xStar‖ ^ 2 +
        (αSeq k / (1 - αSeq k)) * ‖x k - x (k - 1)‖ ^ 2) := by
      have hrew : (1 - αSeq k) * (‖x k - xStar‖ ^ 2 - αSeq k * ‖x (k - 1) - xStar‖ ^ 2 +
          (αSeq k / (1 - αSeq k)) * ‖x k - x (k - 1)‖ ^ 2) =
          (1 - αSeq k) * ‖x k - xStar‖ ^ 2 + αSeq k * ‖x k - x (k - 1)‖ ^ 2 -
            (1 - αSeq k) * αSeq k * ‖x (k - 1) - xStar‖ ^ 2 := by
        field_simp
        ring
      rwa [hrew]
    exact nonneg_of_mul_nonneg_right hmul h1αk
  have hcoef : αSeq k / (1 - αSeq k) ≤ α * (1 + α) / (1 - α) := by
    rw [div_le_div_iff₀ h1αk h1α]
    nlinarith [hα_nonneg k, hα_le k, sq_nonneg α]
  linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x k - x (k - 1)‖)]

private lemma norm_sub_inertial_sq_bound (u v : H) {a : ℝ} (ha : 0 ≤ a) :
    (1 - a) * ‖u‖ ^ 2 ≤ ‖u - a • v‖ ^ 2 + a * (1 - a) * ‖v‖ ^ 2 := by
  have hexp : ‖u - a • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * a * ⟪u, v⟫_ℝ + a ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha, mul_pow]
    ring
  have hcs : 2 * ⟪u, v⟫_ℝ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖u - v‖, norm_sub_sq_real u v]
  nlinarith

end LyapunovIdentities

section ConvergenceRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma lyapunov_step_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α σ γ : ℝ}
    (hα_nonneg : ∀ k, 0 ≤ αSeq k) (hα_mono : ∀ k, αSeq k ≤ αSeq (k + 1))
    (hα_le : ∀ k, αSeq k ≤ α) (hα₃ : α < 1 / 3)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {i : ℕ} (hi : 1 ≤ i) :
    ((1 - 3 * α) / (1 - α) ^ 2) *
        ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 +
      (‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - xStar‖ ^ 2 -
        αSeq (i + 1) * ‖algSeq (C : Set H) F αSeq σ γ x₀ i - xStar‖ ^ 2 +
        (α * (1 + α) / (1 - α)) *
          ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) -
            algSeq (C : Set H) F αSeq σ γ x₀ i‖ ^ 2) ≤
      ‖algSeq (C : Set H) F αSeq σ γ x₀ i - xStar‖ ^ 2 -
        αSeq i * ‖algSeq (C : Set H) F αSeq σ γ x₀ (i - 1) - xStar‖ ^ 2 +
        (α * (1 + α) / (1 - α)) *
          ‖algSeq (C : Set H) F αSeq σ γ x₀ i -
            algSeq (C : Set H) F αSeq σ γ x₀ (i - 1)‖ ^ 2 := by
  set x := algSeq (C : Set H) F αSeq σ γ x₀
  set w := algW (C : Set H) F αSeq σ γ x₀
  set K := (C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ i
  have hxStar_mem : xStar ∈ K :=
    mem_inter_algHalfspace_of_mem_viSolSet_of_pseudoMonotone hC_closed hF_pmon hγ₀ hγ₁ hx₀ hxStar i
  have hK_closed : IsClosed K := hC_closed.inter (isClosed_algHalfspace (C : Set H) F αSeq σ γ x₀ i)
  have hK_conv : Convex ℝ K := C.convex.inter (convex_algHalfspace (C : Set H) F αSeq σ γ x₀ i)
  have hproj : ‖x (i + 1) - xStar‖ ^ 2 ≤ ‖w i - xStar‖ ^ 2 - ‖x (i + 1) - w i‖ ^ 2 := by
    have hp := norm_nearestPointProj_sub_sq_le ⟨xStar, hxStar_mem⟩ hK_closed hK_conv (w i)
      hxStar_mem
    dsimp only [x]
    rw [← algSeq_succ_of_one_le (C : Set H) F αSeq σ γ x₀ hi] at hp
    rwa [norm_sub_rev (w i) (algSeq (C : Set H) F αSeq σ γ x₀ (i + 1))] at hp
  have hw_aff : w i - xStar =
      (1 + αSeq i) • (x i - xStar) + (1 - (1 + αSeq i)) • (x (i - 1) - xStar) := by
    have h1 : 1 - (1 + αSeq i) = -αSeq i := by ring
    dsimp only [w, x]; rw [algW_def, h1, add_smul, one_smul, neg_smul, smul_sub, smul_sub, smul_sub]
    abel
  have hw_sq : ‖w i - xStar‖ ^ 2 = (1 + αSeq i) * ‖x i - xStar‖ ^ 2 -
      αSeq i * ‖x (i - 1) - xStar‖ ^ 2 + αSeq i * (1 + αSeq i) * ‖x i - x (i - 1)‖ ^ 2 := by
    have haff := norm_affine_combo_sq_eq (1 + αSeq i) (x i - xStar) (x (i - 1) - xStar)
    have hdiff : (x i - xStar) - (x (i - 1) - xStar) = x i - x (i - 1) := by abel
    rw [← hw_aff, hdiff] at haff; linarith
  have hstep_sub : x (i + 1) - w i = (x (i + 1) - x i) - αSeq i • (x i - x (i - 1)) := by
    dsimp only [w, x]; rw [algW_def]; abel
  have hstep_sq : (1 - αSeq i) * ‖x (i + 1) - x i‖ ^ 2 ≤
      ‖x (i + 1) - w i‖ ^ 2 + αSeq i * (1 - αSeq i) * ‖x i - x (i - 1)‖ ^ 2 := by
    rw [hstep_sub]
    exact norm_sub_inertial_sq_bound (x (i + 1) - x i) (x i - x (i - 1)) (hα_nonneg i)
  have hα : 0 ≤ α := (hα_nonneg 0).trans (hα_le 0)
  have h1α : 0 < 1 - α := by linarith
  have h13 : 0 < 1 - 3 * α := by linarith
  set θ : ℝ := α * (1 + α) / (1 - α) ^ 2
  set c : ℝ := α * (1 + α) / (1 - α)
  have hθ_nonneg : 0 ≤ θ := by positivity
  have h1_sub_θ : 1 - θ = (1 - 3 * α) / (1 - α) ^ 2 := by
    dsimp only [θ]; field_simp; ring
  have h1_sub_θ_pos : 0 < 1 - θ := by rw [h1_sub_θ]; positivity
  have hc_eq : c = θ * (1 - α) := by dsimp only [c, θ]; field_simp
  have hc_le : c ≤ θ * (1 - αSeq i) := by
    rw [hc_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [hα_le i]) hθ_nonneg
  have hc_step : c * ‖x (i + 1) - x i‖ ^ 2 ≤
      θ * ‖x (i + 1) - w i‖ ^ 2 + θ * αSeq i * (1 - αSeq i) * ‖x i - x (i - 1)‖ ^ 2 := by
    calc c * ‖x (i + 1) - x i‖ ^ 2
        ≤ (θ * (1 - αSeq i)) * ‖x (i + 1) - x i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
      _ = θ * ((1 - αSeq i) * ‖x (i + 1) - x i‖ ^ 2) := by ring
      _ ≤ θ * (‖x (i + 1) - w i‖ ^ 2 + αSeq i * (1 - αSeq i) * ‖x i - x (i - 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep_sq hθ_nonneg
      _ = θ * ‖x (i + 1) - w i‖ ^ 2 + θ * αSeq i * (1 - αSeq i) * ‖x i - x (i - 1)‖ ^ 2 := by ring
  have hmono_term : αSeq i * ‖x i - xStar‖ ^ 2 ≤ αSeq (i + 1) * ‖x i - xStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hα_mono i) (sq_nonneg _)
  have hcoef_le : αSeq i * (1 + αSeq i) + θ * αSeq i * (1 - αSeq i) ≤ c := by
    have hquad : αSeq i * (1 + αSeq i) + θ * αSeq i * (1 - αSeq i) =
        (1 + θ) * αSeq i + (1 - θ) * (αSeq i) ^ 2 := by ring
    have hquad_α : (1 + θ) * α + (1 - θ) * α ^ 2 = c := by
      have h1 : (1 + θ) * α + (1 - θ) * α ^ 2 = α * (1 + α) + (θ * (1 - α)) * α := by ring
      rw [h1, ← hc_eq]
      dsimp only [c]; field_simp; ring
    rw [hquad, ← hquad_α]
    nlinarith [hα_le i, pow_le_pow_left₀ (hα_nonneg i) (hα_le i) 2]
  have hprev_term := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖x i - x (i - 1)‖)
  rw [← h1_sub_θ]
  linarith [hproj, hw_sq, hc_step, hmono_term, hprev_term]

private lemma sum_norm_sq_le_sharp_aux {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α σ γ : ℝ}
    (hα_nonneg : ∀ k, 0 ≤ αSeq k) (hα_mono : ∀ k, αSeq k ≤ αSeq (k + 1))
    (hα_le : ∀ k, αSeq k ≤ α) (hα₃ : α < 1 / 3)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 ≤
      (1 - αSeq 1) * (1 - α) ^ 2 / (1 - 3 * α) * ‖x₀ - xStar‖ ^ 2 := by
  have hα : 0 ≤ α := (hα_nonneg 0).trans (hα_le 0)
  have h1α : 0 < 1 - α := by linarith
  have h13 : 0 < 1 - 3 * α := by linarith
  have h1α1 : 0 ≤ 1 - αSeq 1 := by linarith [hα_le 1]
  cases n with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    positivity
  | succ m =>
    set x := algSeq (C : Set H) F αSeq σ γ x₀
    set w := algW (C : Set H) F αSeq σ γ x₀
    set c : ℝ := α * (1 + α) / (1 - α)
    set L : ℕ → ℝ := fun k ↦
      ‖x k - xStar‖ ^ 2 - αSeq k * ‖x (k - 1) - xStar‖ ^ 2 + c * ‖x k - x (k - 1)‖ ^ 2
    have htel : ∀ k : ℕ,
        ∑ i ∈ Finset.Icc 1 (k + 1),
          (((1 - 3 * α) / (1 - α) ^ 2) * ‖x (i + 1) - w i‖ ^ 2) + L (k + 2) ≤ L 1 := by
      intro k
      induction k with
      | zero =>
        rw [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
        exact lyapunov_step_of_pseudoMonotone (σ := σ) hC_closed hF_pmon hα_nonneg hα_mono hα_le
          hα₃ hγ₀ hγ₁ hx₀ hxStar le_rfl
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (k + 1))]
        have hstep :
            ((1 - 3 * α) / (1 - α) ^ 2) * ‖x (k + 1 + 1 + 1) - w (k + 1 + 1)‖ ^ 2 +
              L (k + 1 + 2) ≤ L (k + 2) :=
          lyapunov_step_of_pseudoMonotone (σ := σ) hC_closed hF_pmon hα_nonneg
            hα_mono hα_le hα₃ hγ₀ hγ₁ hx₀ hxStar (Nat.le_add_left 1 (k + 1))
        linarith
    have hL_end : 0 ≤ L (m + 2) := lyapunov_nonneg hα_nonneg hα_le (by linarith) x xStar (m + 2)
    have hL1 : L 1 = (1 - αSeq 1) * ‖x₀ - xStar‖ ^ 2 := by
      dsimp only [L, x]
      simp only [Nat.sub_self, algSeq_one, algSeq_zero, sub_self, norm_zero]; ring
    have hsum_scaled :
        ((1 - 3 * α) / (1 - α) ^ 2) * ∑ i ∈ Finset.Icc 1 (m + 1), ‖x (i + 1) - w i‖ ^ 2 ≤
          (1 - αSeq 1) * ‖x₀ - xStar‖ ^ 2 := by
      have ht := htel m; rw [← mul_sum, hL1] at ht; linarith
    have hdiv := (le_div_iff₀' (by positivity : 0 < (1 - 3 * α) / (1 - α) ^ 2)).mpr hsum_scaled
    have hrhs : ((1 - αSeq 1) * ‖x₀ - xStar‖ ^ 2) / ((1 - 3 * α) / (1 - α) ^ 2) =
        (1 - αSeq 1) * (1 - α) ^ 2 / (1 - 3 * α) * ‖x₀ - xStar‖ ^ 2 := by field_simp
    rwa [hrhs] at hdiv

/-- Sharp partial-sum bound for a pseudo-monotone operator `F` on a closed affine subspace `C`:
for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `n : ℕ`,
`∑ i ∈ Finset.Icc 1 n, ‖x_{i+1} - w_i‖ ^ 2 ≤ (1 - αSeq 1) * (1 - α) ^ 2 / (1 - 3 * α) *
‖x₀ - xStar‖ ^ 2`. -/
theorem sum_norm_algSeq_succ_sub_algW_sq_le_sharp_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 ≤
      (1 - αSeq 1) * (1 - α) ^ 2 / (1 - 3 * α) * ‖x₀ - xStar‖ ^ 2 :=
  sum_norm_sq_le_sharp_aux hC_closed hF_pmon hparam.alphaSeq_nonneg hparam.alphaSeq_mono
    hparam.alphaSeq_le hparam.alpha_lt_one_third hγ₀ hγ₁ hx₀ hxStar n

/-- Sharp partial-sum bound for a monotone operator `F` on a closed affine subspace `C`:
for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `n : ℕ`,
`∑ i ∈ Finset.Icc 1 n, ‖x_{i+1} - w_i‖ ^ 2 ≤ (1 - αSeq 1) * (1 - α) ^ 2 / (1 - 3 * α) *
‖x₀ - xStar‖ ^ 2`. -/
theorem sum_norm_algSeq_succ_sub_algW_sq_le_sharp {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 ≤
      (1 - αSeq 1) * (1 - α) ^ 2 / (1 - 3 * α) * ‖x₀ - xStar‖ ^ 2 :=
  sum_norm_algSeq_succ_sub_algW_sq_le_sharp_of_pseudoMonotone hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hparam hγ₀ hγ₁ hx₀ hxStar n

/-- Partial-sum bound with `rateConstant` for a pseudo-monotone operator `F` on a closed affine
subspace `C`: for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `n : ℕ`,
`∑ i ∈ Finset.Icc 1 n, ‖x_{i+1} - w_i‖ ^ 2 ≤ rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2`. -/
theorem sum_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 ≤
      rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2 :=
  (sum_norm_algSeq_succ_sub_algW_sq_le_sharp_of_pseudoMonotone hC_closed hF_pmon hparam hγ₀ hγ₁
    hx₀ hxStar n).trans
    (mul_le_mul_of_nonneg_right (sharp_factor_le_rateConstant hparam) (sq_nonneg _))

/-- Partial-sum bound with `rateConstant` for a monotone operator `F` on a closed affine subspace
`C`: for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `n : ℕ`,
`∑ i ∈ Finset.Icc 1 n, ‖x_{i+1} - w_i‖ ^ 2 ≤ rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2`. -/
theorem sum_norm_algSeq_succ_sub_algW_sq_le {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 ≤
      rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2 :=
  sum_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hparam hγ₀ hγ₁ hx₀ hxStar n

/-- Nonasymptotic $O(1/n)$ convergence-rate bound for a pseudo-monotone operator `F` on a closed
affine subspace `C`: for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `1 ≤ n`,
`min_{1 ≤ i ≤ n} ‖x_{i+1} - w_i‖ ^ 2 ≤
(1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) * ‖x₀ - xStar‖ ^ 2 / n`. -/
theorem inf_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2) ≤
      (1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) *
        ‖x₀ - xStar‖ ^ 2 / (n : ℝ) := by
  rw [← rateConstant_def]
  exact inf_Icc_one_le_div_of_sum_le hn
    (sum_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone hC_closed hF_pmon hparam hγ₀ hγ₁ hx₀
      hxStar n)

/-- Nonasymptotic $O(1/n)$ convergence-rate bound for a monotone operator `F` on a closed affine
subspace `C`: for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `1 ≤ n`,
`min_{1 ≤ i ≤ n} ‖x_{i+1} - w_i‖ ^ 2 ≤
(1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) * ‖x₀ - xStar‖ ^ 2 / n`. -/
theorem inf_norm_algSeq_succ_sub_algW_sq_le {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2) ≤
      (1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) *
        ‖x₀ - xStar‖ ^ 2 / (n : ℝ) :=
  inf_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hparam hγ₀ hγ₁ hx₀ hxStar hn

/-- Nonasymptotic $O(1/n)$ convergence-rate bound expressed via `rateConstant` for a monotone
operator `F` on a closed affine subspace `C`. -/
theorem inf_norm_algSeq_succ_sub_algW_sq_le_rateConstant {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2) ≤
      rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2 / (n : ℝ) := by
  rw [rateConstant_def]
  exact inf_norm_algSeq_succ_sub_algW_sq_le hC_closed hF_mon hparam hγ₀ hγ₁ hx₀ hxStar hn

/-- Existential $O(1/n)$ step-residual bound for a pseudo-monotone operator `F` on a closed affine
subspace `C`: for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `1 ≤ n`, there exists an
iteration index `i ∈ Finset.Icc 1 n` achieving the $O(1/n)$ bound. -/
theorem exists_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 ≤
        (1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) *
          ‖x₀ - xStar‖ ^ 2 / (n : ℝ) := by
  obtain ⟨i, hi, heq⟩ := (Finset.Icc 1 n).exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hn)
    fun i ↦ ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2
  refine ⟨i, hi, ?_⟩
  rw [← heq]
  exact inf_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone hC_closed hF_pmon hparam hγ₀ hγ₁ hx₀
    hxStar hn

/-- Existential $O(1/n)$ step-residual bound for a monotone operator `F` on a closed affine
subspace `C`: for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `1 ≤ n`, there exists an
iteration index `i ∈ Finset.Icc 1 n` achieving the $O(1/n)$ bound. -/
theorem exists_norm_algSeq_succ_sub_algW_sq_le {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 ≤
        (1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) *
          ‖x₀ - xStar‖ ^ 2 / (n : ℝ) :=
  exists_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hparam hγ₀ hγ₁ hx₀ hxStar hn

/-- Unconstrained ambient nonasymptotic $O(1/n)$ convergence-rate bound for `rawAlgSeq` on `univ`
under global pseudo-monotonicity of `F`. -/
theorem inf_norm_rawAlgSeq_succ_sub_rawAlgW_sq_le_of_pseudoMonotone
    {F : H → H} (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn univ F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x₀ : H)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet univ F) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
      ‖rawAlgSeq univ F αSeq σ γ x₀ (i + 1) - rawAlgW univ F αSeq σ γ x₀ i‖ ^ 2) ≤
      (1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) *
        ‖x₀ - xStar‖ ^ 2 / (n : ℝ) := by
  simp_rw [← algSeq_univ_eq_rawAlgSeq, ← algW_univ_eq_rawAlgW]
  exact inf_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone (C := ⊤)
    (by simp) (by simpa using hF_pmon) hparam hγ₀ hγ₁
    (AffineSubspace.mem_top ℝ H x₀) (by simpa using hxStar) hn

/-- Unconstrained ambient nonasymptotic $O(1/n)$ convergence-rate bound for `rawAlgSeq` on `univ`
under global monotonicity of `F`. -/
theorem inf_norm_rawAlgSeq_succ_sub_rawAlgW_sq_le
    {F : H → H} (hF_mon : GameTheory.IsMonotoneOperatorOn univ F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (x₀ : H)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet univ F) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
      ‖rawAlgSeq univ F αSeq σ γ x₀ (i + 1) - rawAlgW univ F αSeq σ γ x₀ i‖ ^ 2) ≤
      (1 + (α / (1 - α) + α * (1 - α) / β) * (1 + (1 - αSeq 0) / (1 - α))) *
        ‖x₀ - xStar‖ ^ 2 / (n : ℝ) :=
  inf_norm_rawAlgSeq_succ_sub_rawAlgW_sq_le_of_pseudoMonotone
    hF_mon.isPseudoMonotoneOperatorOn hparam hγ₀ hγ₁ x₀ hxStar hn

end ConvergenceRate

/-! ### Exact Stopping Optimality, $O(1/\varepsilon)$ Complexity, and Zero-Inertia Specialization -/

section StoppingAndComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) = algW (C : Set H) F αSeq σ γ x₀ n` for some
`1 ≤ n`, then under continuity of `F` on `C`, `0 < σ < 2`, `0 < γ < 1`, and `x₀ ∈ C`, the inertial
extrapolation point `w_n` coincides with its projected forward step `z_n`. -/
theorem algW_eq_algZ_of_algSeq_succ_eq_algW {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H} (hF_cont : ContinuousOn F (C : Set H))
    {αSeq : ℕ → ℝ} {σ γ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) {n : ℕ} (hn : 1 ≤ n)
    (heq : algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) = algW (C : Set H) F αSeq σ γ x₀ n) :
    algW (C : Set H) F αSeq σ γ x₀ n = algZ (C : Set H) F αSeq σ γ x₀ n := by
  have hmem := (algSeq_succ_mem_inter_algHalfspace (F := F) (αSeq := αSeq) (σ := σ)
    hC_closed hγ₀.le hγ₁.le hx₀ hn).2
  rw [heq, mem_algHalfspace_iff_sepFunc] at hmem
  by_contra hne
  linarith [sepFunc_algW_pos_of_ne hC_closed hF_cont hσ₀ hσ₂ hγ₀ hγ₁ hx₀ hne]

/-- Exact stopping optimality: if
`algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) = algW (C : Set H) F αSeq σ γ x₀ n` for some `1 ≤ n`,
then under continuity of `F` on `C`, `0 < σ < 2`, `0 < γ < 1`, and `x₀ ∈ C`, the iterate
`algSeq (C : Set H) F αSeq σ γ x₀ (n + 1)` belongs to `GameTheory.viSolSet (C : Set H) F`. -/
theorem mem_viSolSet_of_algSeq_succ_eq_algW {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H} (hF_cont : ContinuousOn F (C : Set H))
    {αSeq : ℕ → ℝ} {σ γ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) {n : ℕ} (hn : 1 ≤ n)
    (heq : algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) = algW (C : Set H) F αSeq σ γ x₀ n) :
    algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) ∈ GameTheory.viSolSet (C : Set H) F := by
  have hwz := algW_eq_algZ_of_algSeq_succ_eq_algW hC_closed hF_cont hσ₀ hσ₂ hγ₀ hγ₁ hx₀ hn heq
  have hr : viResidual (C : Set H) F (algW (C : Set H) F αSeq σ γ x₀ n) = 0 := by
    rw [viResidual_algW, sub_eq_zero]; exact hwz
  rwa [heq, ← viResidual_eq_zero_iff_mem_viSolSet ⟨x₀, hx₀⟩ hC_closed C.convex]

/-- Ambient exact stopping optimality on `univ`: if
`rawAlgSeq univ F αSeq σ γ x₀ (n + 1) = rawAlgW univ F αSeq σ γ x₀ n` for some `1 ≤ n`, then under
`ContinuousOn F univ`, `0 < σ < 2`, and `0 < γ < 1`, the iterate
`rawAlgSeq univ F αSeq σ γ x₀ (n + 1)` belongs to `GameTheory.viSolSet univ F`. -/
theorem mem_viSolSet_of_algSeq_succ_eq_algW_raw {F : H → H} (hF_cont : ContinuousOn F univ)
    {αSeq : ℕ → ℝ} {σ γ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ : H} {n : ℕ} (hn : 1 ≤ n)
    (heq : rawAlgSeq univ F αSeq σ γ x₀ (n + 1) = rawAlgW univ F αSeq σ γ x₀ n) :
    rawAlgSeq univ F αSeq σ γ x₀ (n + 1) ∈ GameTheory.viSolSet univ F := by
  rw [← algSeq_univ_eq_rawAlgSeq, ← algW_univ_eq_rawAlgW] at heq
  rw [← algSeq_univ_eq_rawAlgSeq]
  simpa using mem_viSolSet_of_algSeq_succ_eq_algW (C := ⊤) (by simp) (by simpa using hF_cont)
    hσ₀ hσ₂ hγ₀ hγ₁ (AffineSubspace.mem_top ℝ H x₀) hn (by simpa using heq)

/-- Nonasymptotic $O(1/\varepsilon)$ iteration complexity for a pseudo-monotone operator `F` on a
closed affine subspace `C`: for any accuracy `0 < ε` and horizon `n` satisfying
`rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2 / ε < n`, there exists `i ∈ Finset.Icc 1 n` such
that `‖x_{i+1} - w_i‖ ^ 2 < ε`. -/
theorem exists_norm_algSeq_succ_sub_algW_sq_lt_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2 / ε < (n : ℝ)) :
    ∃ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 < ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    (div_nonneg (mul_nonneg hparam.rateConstant_pos.le (sq_nonneg _)) hε.le).trans_lt hn
  obtain ⟨i, hi, hle⟩ := exists_norm_algSeq_succ_sub_algW_sq_le_of_pseudoMonotone hC_closed
    hF_pmon hparam hγ₀ hγ₁ hx₀ hxStar (Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos))
  rw [← rateConstant_def] at hle
  have hmul_lt := (div_lt_iff₀ hε).mp hn
  exact ⟨i, hi, hle.trans_lt ((div_lt_iff₀ hn_pos).mpr (by linarith))⟩

/-- Nonasymptotic $O(1/\varepsilon)$ iteration complexity for a monotone operator `F` on a closed
affine subspace `C`: for any accuracy `0 < ε` and horizon `n` satisfying
`rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2 / ε < n`, there exists `i ∈ Finset.Icc 1 n` such
that `‖x_{i+1} - w_i‖ ^ 2 < ε`. -/
theorem exists_norm_algSeq_succ_sub_algW_sq_lt {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : rateConstant α (αSeq 0) β * ‖x₀ - xStar‖ ^ 2 / ε < (n : ℝ)) :
    ∃ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F αSeq σ γ x₀ (i + 1) - algW (C : Set H) F αSeq σ γ x₀ i‖ ^ 2 < ε :=
  exists_norm_algSeq_succ_sub_algW_sq_lt_of_pseudoMonotone hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hparam hγ₀ hγ₁ hx₀ hxStar hε hn

/-- Zero-inertia nonasymptotic $O(1/n)$ convergence rate for a pseudo-monotone operator `F` on a
closed affine subspace `C`: when `αSeq = 0`, `min_{1 ≤ i ≤ n} ‖x_{i+1} - x_i‖ ^ 2 ≤
‖x₀ - xStar‖ ^ 2 / n` for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `1 ≤ n`. -/
theorem inf_norm_algSeq_succ_sub_sq_le_zero_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F) {σ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
      ‖algSeq (C : Set H) F 0 σ γ x₀ (i + 1) - algSeq (C : Set H) F 0 σ γ x₀ i‖ ^ 2) ≤
      ‖x₀ - xStar‖ ^ 2 / (n : ℝ) := by
  have hsum := sum_norm_sq_le_sharp_aux (αSeq := 0) (α := 0) (σ := σ) hC_closed hF_pmon
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (by norm_num) hγ₀ hγ₁ hx₀ hxStar n
  have hw_zero (i : ℕ) : algW (C : Set H) F 0 σ γ x₀ i = algSeq (C : Set H) F 0 σ γ x₀ i := by
    rw [algW_def, Pi.zero_apply, zero_smul, add_zero]
  simp_rw [hw_zero] at hsum
  have hsum' : ∑ i ∈ Finset.Icc 1 n,
      ‖algSeq (C : Set H) F 0 σ γ x₀ (i + 1) - algSeq (C : Set H) F 0 σ γ x₀ i‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 := by simpa using hsum
  exact inf_Icc_one_le_div_of_sum_le hn hsum'

/-- Zero-inertia nonasymptotic $O(1/n)$ convergence rate for a monotone operator `F` on a closed
affine subspace `C`: when `αSeq = 0`, `min_{1 ≤ i ≤ n} ‖x_{i+1} - x_i‖ ^ 2 ≤
‖x₀ - xStar‖ ^ 2 / n` for every `xStar ∈ GameTheory.viSolSet (C : Set H) F` and `1 ≤ n`. -/
theorem inf_norm_algSeq_succ_sub_sq_le_of_zero_inertia {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F) {σ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    {xStar : H} (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun i ↦
      ‖algSeq (C : Set H) F 0 σ γ x₀ (i + 1) - algSeq (C : Set H) F 0 σ γ x₀ i‖ ^ 2) ≤
      ‖x₀ - xStar‖ ^ 2 / (n : ℝ) :=
  inf_norm_algSeq_succ_sub_sq_le_zero_of_pseudoMonotone hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hγ₀ hγ₁ hx₀ hxStar hn

end StoppingAndComplexity

/-! ### Zero-Inertia Last-Iterate Counterexample -/

section ZeroInertiaCounterexample

private lemma proj_sepHalfspaceAt_real_eq_of_pos (F : ℝ → ℝ) {y w : ℝ}
    (hFy : 0 < F y) (hyw : y ≤ w) :
    Metric.nearestPointProj (sepHalfspaceAt F y) w = y := by
  symm
  refine (eq_nearestPointProj_iff_inner_le_zero (sepHalfspaceAt_nonempty F y)
    (isClosed_sepHalfspaceAt F y) (convex_sepHalfspaceAt F y)).mpr
    ⟨self_mem_sepHalfspaceAt F y, fun u hu ↦ ?_⟩
  rw [mem_sepHalfspaceAt_iff, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real] at hu
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  have huy : u ≤ y := by nlinarith
  nlinarith

/-- Concrete one-dimensional counterexample on `ℝ` (`C = univ`, where `algSeq` and `rawAlgSeq`
coincide) satisfying global monotonicity, `L`-Lipschitz continuity (`0 < L`), uniform continuity,
uniform continuity on bounded subsets, sequential weak continuity, `0 ∈ GameTheory.viSolSet univ F`,
and `IsAdmissibleParamSchedule` for `αSeq = 0` both with `α = 0` and with `0 < α`, while at `n = 2`
the unminimized last-iterate residual `‖x_{2+1} - w_2‖ ^ 2` strictly exceeds both
`rateConstant α 0 β * ‖x₀ - 0‖ ^ 2 / 2` and `rateConstant 0 0 β * ‖x₀ - 0‖ ^ 2 / 2`. -/
theorem exists_counterexample_zero_inertia_last_iterate :
    ∃ (F : ℝ → ℝ) (L α β δ σ γ x₀ : ℝ),
      0 < L ∧
      GameTheory.IsMonotoneOperatorOn univ F ∧
      IsLipschitzOperatorOn univ L F ∧
      UniformContinuous F ∧
      IsUniformContinuousOnBounded univ F ∧
      IsSeqWeaklyContinuous F ∧
      (0 : ℝ) ∈ GameTheory.viSolSet univ F ∧
      0 < α ∧
      IsAdmissibleParamSchedule 0 0 β δ σ ∧
      IsAdmissibleParamSchedule 0 α β δ σ ∧
      σ ∈ Set.Ioo 0 1 ∧
      γ ∈ Set.Ioo 0 1 ∧
      rateConstant α 0 β * ‖x₀ - (0 : ℝ)‖ ^ 2 / (2 : ℝ) <
        ‖rawAlgSeq univ F 0 σ γ x₀ (2 + 1) - rawAlgW univ F 0 σ γ x₀ 2‖ ^ 2 ∧
      rateConstant 0 0 β * ‖x₀ - (0 : ℝ)‖ ^ 2 / (2 : ℝ) <
        ‖algSeq univ F 0 σ γ x₀ (2 + 1) - algW univ F 0 σ γ x₀ 2‖ ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ min (100 * t) (max (1 / 2) (2 * t - 9 / 10))
  have hF_mono : Monotone F := by
    intro a b hab
    exact min_le_min (by linarith) (max_le_max le_rfl (by linarith))
  have hF_mon : GameTheory.IsMonotoneOperatorOn univ F := by
    refine GameTheory.isMonotoneOperatorOn_iff.mpr fun x _ y _ ↦ ?_
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr (hF_mono hxy))
    · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (hF_mono hyx))
  have hF_lip : IsLipschitzOperatorOn univ 100 F := by
    refine isLipschitzOperatorOn_iff.mpr fun x _ y _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |100 * x - 100 * y| ≤ 100 * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    have h2 : |max (1 / 2 : ℝ) (2 * x - 9 / 10) - max (1 / 2) (2 * y - 9 / 10)| ≤
        100 * |x - y| := by
      refine (abs_max_sub_max_le_max (1 / 2) (2 * x - 9 / 10) (1 / 2) (2 * y - 9 / 10)).trans ?_
      refine max_le (by rw [sub_self, abs_zero]; positivity) ?_
      have hlin : (2 * x - 9 / 10) - (2 * y - 9 / 10) = 2 * (x - y) := by ring
      rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (x - y)]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)
  have hF_uc : UniformContinuous F :=
    uniformContinuousOn_univ.mp (uniformContinuousOn_of_isLipschitzOperatorOn hF_lip)
  have hF_ucb : IsUniformContinuousOnBounded univ F := hF_lip.isUniformContinuousOnBounded
  have hF_swc : IsSeqWeaklyContinuous F := by
    refine isSeqWeaklyContinuous_iff.mpr fun u x hlim ↦ ?_
    have hu : Tendsto u atTop (𝓝 x) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (ContinuousLinearMap.id ℝ ℝ)
    exact ((toWeakSpaceCLM ℝ ℝ).continuous.tendsto _).comp ((hF_uc.continuous.tendsto x).comp hu)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    norm_num
  have h0_sol : (0 : ℝ) ∈ GameTheory.viSolSet univ F := by
    refine mem_viSolSet_iff.mpr ⟨Set.mem_univ 0, fun y _ ↦ ?_⟩
    rw [hF0, inner_zero_left]
  have hres_univ (u : ℝ) : viResidual univ F u = F u := by
    rw [viResidual_def, nearestPointProj_eq_self_of_mem (Set.mem_univ _)]
    ring
  have hF1 : F 1 = 11 / 10 := by dsimp only [F]; norm_num
  have hF_neg : F (-1 / 10) = -10 := by dsimp only [F]; norm_num
  have hF89 : F (89 / 100) = 22 / 25 := by dsimp only [F]; norm_num
  have hF01 : F (1 / 100) = 1 / 2 := by dsimp only [F]; norm_num
  have h0_not_armijo1 : 0 ∉ armijoSet univ F (1 / 2) (1 / 10) 1 := by
    rw [mem_armijoSet_iff_viResidual, hres_univ, hF1, pow_zero, smul_eq_mul]
    have hpt : (1 : ℝ) - 1 * (11 / 10) = -1 / 10 := by norm_num
    rw [hpt, hF_neg, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs]
    norm_num
  have h1_armijo1 : 1 ∈ armijoSet univ F (1 / 2) (1 / 10) 1 := by
    rw [mem_armijoSet_iff_viResidual, hres_univ, hF1, pow_one, smul_eq_mul]
    have hpt : (1 : ℝ) - 1 / 10 * (11 / 10) = 89 / 100 := by norm_num
    rw [hpt, hF89, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs]
    norm_num
  have hexp1 : armijoExp univ F (1 / 2) (1 / 10) 1 = 1 := by
    rw [armijoExp_def]
    refine le_antisymm (Nat.sInf_le h1_armijo1) ?_
    have hm := Nat.sInf_mem ⟨1, h1_armijo1⟩
    by_contra hlt
    have h0 : sInf (armijoSet univ F (1 / 2) (1 / 10) 1) = 0 := by omega
    rw [h0] at hm
    exact h0_not_armijo1 hm
  have hy1 : armijoPoint univ F (1 / 2) (1 / 10) 1 = 89 / 100 := by
    rw [armijoPoint_def, armijoStepSize_def, hexp1, hres_univ, hF1, smul_eq_mul]
    norm_num
  have hx2 : rawAlgSeq univ F 0 (1 / 2) (1 / 10) 1 2 = 89 / 100 := by
    rw [rawAlgSeq_succ_of_one_le _ _ _ _ _ _ le_rfl, rawAlgW_one, hy1]
    exact proj_sepHalfspaceAt_real_eq_of_pos F (by linarith [hF89]) (by norm_num)
  have hw2 : rawAlgW univ F 0 (1 / 2) (1 / 10) 1 2 = 89 / 100 := by
    rw [rawAlgW_def, hx2, Pi.zero_apply, zero_smul, add_zero]
  have h0_armijo2 : 0 ∈ armijoSet univ F (1 / 2) (1 / 10) (89 / 100) := by
    rw [mem_armijoSet_iff_viResidual, hres_univ, hF89, pow_zero, smul_eq_mul]
    have hpt : (89 / 100 : ℝ) - 1 * (22 / 25) = 1 / 100 := by norm_num
    rw [hpt, hF01, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs]
    norm_num
  have hexp2 : armijoExp univ F (1 / 2) (1 / 10) (89 / 100) = 0 := by
    rw [armijoExp_def]
    exact Nat.sInf_eq_zero.mpr (Or.inl h0_armijo2)
  have hy2 : armijoPoint univ F (1 / 2) (1 / 10) (89 / 100) = 1 / 100 := by
    rw [armijoPoint_def, armijoStepSize_def, hexp2, hres_univ, hF89, smul_eq_mul]
    norm_num
  have hx3 : rawAlgSeq univ F 0 (1 / 2) (1 / 10) 1 3 = 1 / 100 := by
    rw [rawAlgSeq_succ_of_one_le _ _ _ _ _ _ (by omega : 1 ≤ 2), hw2, hy2]
    exact proj_sepHalfspaceAt_real_eq_of_pos F (by linarith [hF01]) (by norm_num)
  have hparam0 : IsAdmissibleParamSchedule 0 0 (1 / 2) 2 (1 / 2) := by
    simp only [isAdmissibleParamSchedule_iff, Pi.zero_apply]
    norm_num
  have hparamα : IsAdmissibleParamSchedule 0 (1 / 100) (1 / 2) 2 (1 / 2) := by
    simp only [isAdmissibleParamSchedule_iff, Pi.zero_apply]
    norm_num
  refine ⟨F, 100, 1 / 100, 1 / 2, 2, 1 / 2, 1 / 10, 1, by norm_num, hF_mon, hF_lip, hF_uc,
    hF_ucb, hF_swc, h0_sol, by norm_num, hparam0, hparamα, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [rateConstant_def, hx3, hw2, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
  · rw [algSeq_univ_eq_rawAlgSeq, algW_univ_eq_rawAlgW, rateConstant_def, hx3, hw2,
      Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num

end ZeroInertiaCounterexample

end Papers.arxiv_2101_09081
