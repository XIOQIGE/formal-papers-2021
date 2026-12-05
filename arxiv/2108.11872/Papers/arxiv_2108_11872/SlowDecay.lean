module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.IndividualGD
public import Papers.arxiv_2108_11872.IndividualRidge
public import Papers.arxiv_2108_11872.Setup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Slow Power-Law Eigenvalue Decay: Gradient Descent vs. Ridge Regression

Formalization of the relative sub-optimality bounds comparing fixed-stepsize gradient descent
against uniform-grid and logarithmic-grid ridge regression when the positive empirical covariance
eigenvalues decay according to a slow power law $s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$.

## Main declarations

- `Papers.arxiv_2108_11872.slowDecayTailJ`,
  `Papers.arxiv_2108_11872.slowDecayRemainderA`,
  `Papers.arxiv_2108_11872.slowDecayUpperRankThreshold`,
  `Papers.arxiv_2108_11872.slowDecayLowerRankThreshold`,
  `Papers.arxiv_2108_11872.slowDecayRankThreshold`,
  `Papers.arxiv_2108_11872.one_lt_slowDecayRankThreshold`: spectral tail functional
  $\mathcal{J}_{\alpha, \lambda_{\star}}(k, \lambda_{\min})$, remainder term
  $A(k, r, \alpha, \lambda_{\star}, \lambda_{\min})$, and explicit rank thresholds.
- `Papers.arxiv_2108_11872.sum_inv_sq_slow_poly_le`,
  `Papers.arxiv_2108_11872.sum_slow_poly_tail_ge`,
  `Papers.arxiv_2108_11872.sum_cube_slow_poly_le`,
  `Papers.arxiv_2108_11872.sum_low_tail_slow_poly_ge`: integral-comparison partial sum bounds
  for slow power-law eigenvalues.
- `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_upper`,
  `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_lower`: finite-sample upper and lower
  bounds on $\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k),
  \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k))$.

## Source correspondence

- Finite-sample upper and lower bounds and rank thresholds for slow power-law eigenvalue decay:
  Section 2.2 and Appendix B.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2108_11872

/-! ### Helper Definitions and Partial Sum Bounds -/

/-- Spectral tail integral bound $\mathcal{J}_{\alpha, \lambda_{\star}}(k, \lambda_{\min})$
controlling the intermediate-eigenvalue cubic sum $\sum_{\lambda_{\star}^2 / (k \lambda_{\min})
< s_i \le \lambda_{\star}} s_i^3$ for $s_i = i^{-\alpha}$. -/
def slowDecayTailJ (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) : ℝ :=
  1 + if (1 / 3 : ℝ) < α then lamStar ^ (3 - α⁻¹) / (3 * α - 1)
    else if α = 1 / 3 then 3 * Real.log (k * lamMin / lamStar)
    else ((k * lamMin / lamStar ^ 2) ^ (α⁻¹ - 3)) / (1 - 3 * α)

theorem slowDecayTailJ_def (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) :
    slowDecayTailJ α lamStar k lamMin =
      1 + if (1 / 3 : ℝ) < α then lamStar ^ (3 - α⁻¹) / (3 * α - 1)
        else if α = 1 / 3 then 3 * Real.log (k * lamMin / lamStar)
        else ((k * lamMin / lamStar ^ 2) ^ (α⁻¹ - 3)) / (1 - 3 * α) :=
  rfl

@[simp, grind =]
theorem slowDecayTailJ_apply (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) :
    slowDecayTailJ α lamStar k lamMin =
      1 + if (1 / 3 : ℝ) < α then lamStar ^ (3 - α⁻¹) / (3 * α - 1)
        else if α = 1 / 3 then 3 * Real.log (k * lamMin / lamStar)
        else ((k * lamMin / lamStar ^ 2) ^ (α⁻¹ - 3)) / (1 - 3 * α) :=
  rfl

/-- Finite-rank remainder term $A(k, r, \alpha, \lambda_{\star}, \lambda_{\min})$ in the
slow power-law relative sub-optimality upper bound. -/
def slowDecayRemainderA (k r : ℕ) (α lamStar lamMin : ℝ) : ℝ :=
  ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
    (lamStar ^ (-(α⁻¹ - 1)) + slowDecayTailJ α lamStar k lamMin)

theorem slowDecayRemainderA_def (k r : ℕ) (α lamStar lamMin : ℝ) :
    slowDecayRemainderA k r α lamStar lamMin =
      ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
        (lamStar ^ (-(α⁻¹ - 1)) + slowDecayTailJ α lamStar k lamMin) :=
  rfl

@[simp, grind =]
theorem slowDecayRemainderA_apply (k r : ℕ) (α lamStar lamMin : ℝ) :
    slowDecayRemainderA k r α lamStar lamMin =
      ((k : ℝ) ^ 2 / (r : ℝ) ^ (1 - α)) *
        (lamStar ^ (-(α⁻¹ - 1)) + slowDecayTailJ α lamStar k lamMin) :=
  rfl

/-- Rank threshold $r_{\lambda_{\star}, \alpha, k, \lambda_{\min}}^{\mathrm{Upper}}$ above
which the remainder term $A(k, r, \alpha, \lambda_{\star}, \lambda_{\min})$ is dominated by
$\lambda_{\star}^4 / \lambda_{\min}^2$. -/
def slowDecayUpperRankThreshold (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) : ℝ :=
  (lamMin * k / lamStar ^ 2) ^ (2 / (1 - α)) *
    (lamStar ^ (-(α⁻¹ - 1)) + slowDecayTailJ α lamStar k lamMin) ^ (1 / (1 - α))

theorem slowDecayUpperRankThreshold_def (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) :
    slowDecayUpperRankThreshold α lamStar k lamMin =
      (lamMin * k / lamStar ^ 2) ^ (2 / (1 - α)) *
        (lamStar ^ (-(α⁻¹ - 1)) + slowDecayTailJ α lamStar k lamMin) ^ (1 / (1 - α)) :=
  rfl

@[simp, grind =]
theorem slowDecayUpperRankThreshold_apply (α lamStar : ℝ) (k : ℕ) (lamMin : ℝ) :
    slowDecayUpperRankThreshold α lamStar k lamMin =
      (lamMin * k / lamStar ^ 2) ^ (2 / (1 - α)) *
        (lamStar ^ (-(α⁻¹ - 1)) + slowDecayTailJ α lamStar k lamMin) ^ (1 / (1 - α)) :=
  rfl

/-- Rank threshold $r_{\lambda_{\star}, \alpha, k, \lambda_{\min}}^{\mathrm{Lower}}$ above
which the slow power-law relative sub-optimality lower bound is positive of order
$\lambda_{\star}^4 / \lambda_{\min}^2$. -/
def slowDecayLowerRankThreshold (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) : ℝ :=
  (4 / (1 - α)) ^ (1 / (1 - α)) * (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ α⁻¹

theorem slowDecayLowerRankThreshold_def (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) :
    slowDecayLowerRankThreshold α lamStar k lamMin κ =
      (4 / (1 - α)) ^ (1 / (1 - α)) * (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ α⁻¹ :=
  rfl

@[simp, grind =]
theorem slowDecayLowerRankThreshold_apply (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) :
    slowDecayLowerRankThreshold α lamStar k lamMin κ =
      (4 / (1 - α)) ^ (1 / (1 - α)) * (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ α⁻¹ :=
  rfl

/-- Combined explicit rank threshold for the two-sided slow power-law relative sub-optimality
equivalence. -/
def slowDecayRankThreshold (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) : ℝ :=
  max (max (slowDecayUpperRankThreshold α lamStar k lamMin)
      (2 ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹))))
    (slowDecayLowerRankThreshold α lamStar k lamMin κ)

theorem slowDecayRankThreshold_def (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) :
    slowDecayRankThreshold α lamStar k lamMin κ =
      max (max (slowDecayUpperRankThreshold α lamStar k lamMin)
          (2 ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹))))
        (slowDecayLowerRankThreshold α lamStar k lamMin κ) :=
  rfl

@[simp, grind =]
theorem slowDecayRankThreshold_apply (α lamStar : ℝ) (k : ℕ) (lamMin κ : ℝ) :
    slowDecayRankThreshold α lamStar k lamMin κ =
      max (max (slowDecayUpperRankThreshold α lamStar k lamMin)
          (2 ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹))))
        (slowDecayLowerRankThreshold α lamStar k lamMin κ) :=
  rfl

private lemma rpow_neg_cancel {x p q : ℝ} (hx : 0 < x) (hpq : p * q = 1) :
    (x ^ p) ^ q = x := by
  rw [← Real.rpow_mul hx.le, hpq, Real.rpow_one]

private lemma rpow_neg_lt_iff_gt {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 < α) :
    y < x ^ (-α) ↔ x < y ^ (-α⁻¹) := by
  constructor <;> intro h
  · have h1 := Real.rpow_lt_rpow_of_neg hy h (neg_lt_zero.mpr (inv_pos.mpr hα))
    rwa [rpow_neg_cancel hx (neg_mul_neg α α⁻¹ ▸ mul_inv_cancel₀ hα.ne')] at h1
  · have h1 := Real.rpow_lt_rpow_of_neg hx h (neg_lt_zero.mpr hα)
    rwa [rpow_neg_cancel hy (neg_mul_neg α⁻¹ α ▸ inv_mul_cancel₀ hα.ne')] at h1

private lemma rpow_neg_le_iff_ge {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 < α) :
    x ^ (-α) ≤ y ↔ y ^ (-α⁻¹) ≤ x := by
  rw [← not_lt, ← not_lt]
  exact not_congr (rpow_neg_lt_iff_gt hx hy hα)

private lemma antitoneOn_rpow_neg_Icc {a b : ℕ} (ha : 1 ≤ a) {p : ℝ} (hp : p ≤ 0) :
    AntitoneOn (fun x : ℝ => x ^ p) (Set.Icc (a : ℝ) (b : ℝ)) := by
  intro x hx y hy hxy
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  exact Real.rpow_le_rpow_of_nonpos (ha_pos.trans_le hx.1) hxy hp

private lemma integral_rpow_neg_Icc {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) {p : ℝ}
    (hp : p ≠ -1) :
    ∫ x in c..d, x ^ p = (d ^ (p + 1) - c ^ (p + 1)) / (p + 1) := by
  refine integral_rpow (Or.inr ⟨hp, fun hmem => ?_⟩)
  rw [Set.uIcc_of_le hcd] at hmem
  linarith [hmem.1]

private lemma sum_range_pred_Ico_le (r M₁ M₂ : ℕ) (hM₁ : 1 ≤ M₁) (p : ℝ) :
    ∑ m ∈ Finset.range r,
        (if m + 1 ∈ Finset.Ico M₁ M₂ then ((m + 1 : ℕ) : ℝ) ^ p else 0) ≤
      ∑ j ∈ Finset.Ico M₁ M₂, (j : ℝ) ^ p := by
  calc
    ∑ m ∈ Finset.range r,
        (if m + 1 ∈ Finset.Ico M₁ M₂ then ((m + 1 : ℕ) : ℝ) ^ p else 0)
      ≤ ∑ m ∈ Finset.range (r + M₂),
          (if m + 1 ∈ Finset.Ico M₁ M₂ then ((m + 1 : ℕ) : ℝ) ^ p else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => by split_ifs <;> positivity
    _ = ∑ j ∈ Finset.Ico 1 (r + M₂ + 1),
          (if j ∈ Finset.Ico M₁ M₂ then (j : ℝ) ^ p else 0) := by
          have h := Finset.sum_Ico_add
            (fun j : ℕ => if j ∈ Finset.Ico M₁ M₂ then (j : ℝ) ^ p else 0) 0 (r + M₂) 1
          rw [Nat.Ico_zero_eq_range] at h
          simpa only [zero_add, add_comm 1] using h
    _ = ∑ j ∈ Finset.Ico M₁ M₂, (j : ℝ) ^ p := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp only [Finset.mem_filter, Finset.mem_Ico]
          omega

private lemma sum_Ico_rpow_neg_le_integral (M₁ M₂ : ℕ) (hM₁ : 1 ≤ M₁) (hlt : M₁ < M₂)
    {c d p : ℝ} (hc : 0 < c) (hcM : c ≤ M₁) (hMd : ((M₂ - 1 : ℕ) : ℝ) ≤ d)
    (hp : p ≤ 0) :
    ∑ j ∈ Finset.Ico M₁ M₂, (j : ℝ) ^ p ≤ 1 + ∫ x in c..d, x ^ p := by
  have hsplit :
      ∑ j ∈ Finset.Ico M₁ M₂, (j : ℝ) ^ p =
        (M₁ : ℝ) ^ p + ∑ j ∈ Finset.Ico (M₁ + 1) M₂, (j : ℝ) ^ p :=
    Finset.sum_eq_sum_Ico_succ_bot hlt (fun j : ℕ => (j : ℝ) ^ p)
  have hbot : (M₁ : ℝ) ^ p ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM₁) hp
  have hshift :
      ∑ j ∈ Finset.Ico (M₁ + 1) M₂, (j : ℝ) ^ p =
        ∑ j ∈ Finset.Ico M₁ (M₂ - 1), ((j + 1 : ℕ) : ℝ) ^ p := by
    have h := Finset.sum_Ico_add (fun j : ℕ => (j : ℝ) ^ p) M₁ (M₂ - 1) 1
    have hsub : M₂ - 1 + 1 = M₂ := Nat.sub_add_cancel (by omega)
    rw [hsub] at h
    simpa only [add_comm 1] using h.symm
  have hint1 :
      ∑ j ∈ Finset.Ico M₁ (M₂ - 1), ((j + 1 : ℕ) : ℝ) ^ p ≤
        ∫ x in (M₁ : ℝ)..((M₂ - 1 : ℕ) : ℝ), x ^ p :=
    (antitoneOn_rpow_neg_Icc hM₁ hp).sum_le_integral_Ico (by omega)
  have hM₁_le : (M₁ : ℝ) ≤ ((M₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₁ ≤ M₂ - 1)
  have hcd : c ≤ d := hcM.trans (hM₁_le.trans hMd)
  have hint2 :
      ∫ x in (M₁ : ℝ)..((M₂ - 1 : ℕ) : ℝ), x ^ p ≤ ∫ x in c..d, x ^ p := by
    refine intervalIntegral.integral_mono_interval hcM hM₁_le hMd
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
        Real.rpow_nonneg (hc.le.trans hx.1.le) p) ?_
    exact (continuousOn_id.rpow_const fun x hx => Or.inl (by
      rw [Set.uIcc_of_le hcd] at hx
      exact (hc.trans_le hx.1).ne')).intervalIntegrable
  linarith

/-- The explicit rank threshold `slowDecayRankThreshold` strictly exceeds `1` whenever
`0 < α < 1`, `0 < lamStar`, and `0 < lamMin`. -/
theorem one_lt_slowDecayRankThreshold {α lamStar : ℝ} {k : ℕ} {lamMin κ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam0 : 0 < lamStar) :
    1 < slowDecayRankThreshold α lamStar k lamMin κ := by
  rw [slowDecayRankThreshold_apply]
  refine lt_of_lt_of_le ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hpow : 1 < (2 : ℝ) ^ (1 / (1 - α)) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr h1m)
  have htail : 1 < 1 + lamStar ^ (-α⁻¹) := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlam0 _)
  nlinarith

/-- Upper bound on the large-eigenvalue inverse-square sum for slow power-law eigenvalues
$s_i = (i + 1)^{-\alpha}$ with $\alpha > 0$ and $\lambda_{\star} > 0$:
$$\sum_{i : s_i > \lambda_{\star}} \frac{1}{s_i^2} \le \lambda_{\star}^{-(2 + 1/\alpha)}.$$ -/
theorem sum_inv_sq_slow_poly_le (r : ℕ) {α lamStar : ℝ} (hα0 : 0 < α) (hlam0 : 0 < lamStar) :
    ∑ i : Fin r, (if lamStar < ((i : ℕ) + 1 : ℝ) ^ (-α)
      then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤
      lamStar ^ (-(2 + α⁻¹)) := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
    if lamStar < (m + 1 : ℝ) ^ (-α) then ((m + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0)]
  set N : ℕ := Nat.floor (lamStar ^ (-α⁻¹))
  have hterm_le : ∀ m : ℕ,
      (if lamStar < (m + 1 : ℝ) ^ (-α) then ((m + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤
        if m ∈ Finset.range N then lamStar ^ (-2 : ℝ) else 0 := by
    intro m
    split_ifs with hlt hmem
    · have hinv : ((m + 1 : ℝ) ^ (-α))⁻¹ ≤ lamStar⁻¹ := inv_anti₀ hlam0 hlt.le
      have hsq : (((m + 1 : ℝ) ^ (-α))⁻¹) ^ 2 ≤ (lamStar⁻¹) ^ 2 := by gcongr
      rwa [← Real.rpow_neg_one lamStar, ← Real.rpow_natCast (lamStar ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul hlam0.le, show (-1 : ℝ) * (2 : ℕ) = -2 by norm_num] at hsq
    · exfalso
      apply hmem
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle_N : m + 1 ≤ N :=
        Nat.le_floor (by simpa using ((rpow_neg_lt_iff_gt hm_pos hlam0 hα0).mp hlt).le)
      exact Finset.mem_range.mpr (by omega)
    · positivity
    · exact le_rfl
  calc
    ∑ m ∈ Finset.range r,
        (if lamStar < (m + 1 : ℝ) ^ (-α) then ((m + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0)
      ≤ ∑ m ∈ Finset.range r, (if m ∈ Finset.range N then lamStar ^ (-2 : ℝ) else 0) :=
          Finset.sum_le_sum fun m _ => hterm_le m
    _ = ((Finset.range r ∩ Finset.range N).card : ℝ) * lamStar ^ (-2 : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * lamStar ^ (-2 : ℝ) := by
          gcongr
          exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range N)
    _ ≤ lamStar ^ (-α⁻¹) * lamStar ^ (-2 : ℝ) := by
          gcongr
          exact Nat.floor_le (by positivity)
    _ = lamStar ^ (-(2 + α⁻¹)) := by
          rw [← Real.rpow_add hlam0, show -α⁻¹ + (-2 : ℝ) = -(2 + α⁻¹) by ring]

/-- Lower bound on the small-eigenvalue tail sum for slow power-law eigenvalues
$s_i = (i + 1)^{-\alpha}$ with $\alpha \in (0, 1)$, $0 < \lambda_{\star} \le 1$, and
$r \ge 2^{1 / (1 - \alpha)} (1 + \lambda_{\star}^{-1/\alpha})$:
$$\sum_{i : s_i \le \lambda_{\star}} s_i \ge \frac{r^{1 - \alpha}}{2}.$$ -/
theorem sum_slow_poly_tail_ge (r : ℕ) {α lamStar : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam0 : 0 < lamStar) (hlam1 : lamStar ≤ 1)
    (hr : (2 : ℝ) ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹)) ≤ r) :
    (r : ℝ) ^ (1 - α) / 2 ≤
      ∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
    if (m + 1 : ℝ) ^ (-α) ≤ lamStar then (m + 1 : ℝ) ^ (-α) else 0)]
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  set M₀ : ℕ := Nat.ceil (lamStar ^ (-α⁻¹))
  have hone_le_rpow : 1 ≤ lamStar ^ (-α⁻¹) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam0 hlam1 (neg_nonpos.mpr (inv_pos.mpr hα0).le)
  have hM₀_pos : 1 ≤ M₀ := Nat.ceil_pos.mpr (by linarith)
  have hpow2_gt : 1 < (2 : ℝ) ^ (1 / (1 - α)) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr h1m)
  have hM₀_lt_r : (M₀ : ℝ) < r := by
    have hceil : (M₀ : ℝ) < lamStar ^ (-α⁻¹) + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hM₀_le_r : M₀ ≤ r := Nat.lt_of_lt_of_le (Nat.cast_lt.mp hM₀_lt_r) le_rfl |>.le
  set k₀ : ℕ := M₀ - 1
  have hk₀_add : k₀ + 1 = M₀ := Nat.sub_add_cancel hM₀_pos
  have hk₀_le_r : k₀ ≤ r := by omega
  have hsum_ge_Ico :
      ∑ m ∈ Finset.Ico k₀ r, ((m + 1 : ℕ) : ℝ) ^ (-α) ≤
        ∑ m ∈ Finset.range r, (if ((m : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
          then ((m : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
    rw [← Finset.sum_range_add_sum_Ico (fun m : ℕ =>
        if ((m : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar then ((m : ℕ) + 1 : ℝ) ^ (-α) else 0) hk₀_le_r]
    have h0 : 0 ≤ ∑ m ∈ Finset.range k₀,
        (if ((m : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar then ((m : ℕ) + 1 : ℝ) ^ (-α) else 0) :=
      Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
    have hIco :
        ∑ m ∈ Finset.Ico k₀ r, ((m + 1 : ℕ) : ℝ) ^ (-α) =
          ∑ m ∈ Finset.Ico k₀ r, (if ((m : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
            then ((m : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_ge : M₀ ≤ m + 1 := by
        rw [← hk₀_add]; exact Nat.add_le_add_right (Finset.mem_Ico.mp hm).1 1
      have hceil_le : lamStar ^ (-α⁻¹) ≤ ((m + 1 : ℕ) : ℝ) := Nat.ceil_le.mp hm_ge
      have hle : ((m : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar :=
        (rpow_neg_le_iff_ge (by positivity) hlam0 hα0).mpr (by simpa using hceil_le)
      rw [ite_eq_left_iff.mpr fun h => absurd hle h]
      norm_cast
    linarith
  have hshift :
      ∑ m ∈ Finset.Ico k₀ r, ((m + 1 : ℕ) : ℝ) ^ (-α) =
        ∑ i ∈ Finset.Ico M₀ (r + 1), (i : ℝ) ^ (-α) := by
    have h := Finset.sum_Ico_add (fun i : ℕ => (i : ℝ) ^ (-α)) k₀ r 1
    rw [hk₀_add] at h
    simpa only [add_comm 1] using h
  have hint_le :
      ∫ x in (M₀ : ℝ)..((r + 1 : ℕ) : ℝ), x ^ (-α) ≤
        ∑ i ∈ Finset.Ico M₀ (r + 1), (i : ℝ) ^ (-α) :=
    (antitoneOn_rpow_neg_Icc hM₀_pos (neg_nonpos.mpr hα0.le)).integral_le_sum_Ico (by omega)
  have hint_eq :
      ∫ x in (M₀ : ℝ)..((r + 1 : ℕ) : ℝ), x ^ (-α) =
        (((r + 1 : ℕ) : ℝ) ^ (1 - α) - (M₀ : ℝ) ^ (1 - α)) / (1 - α) := by
    rw [integral_rpow_neg_Icc (Nat.cast_pos.mpr hM₀_pos) (by exact_mod_cast (by omega : M₀ ≤ r + 1))
      (by linarith)]
    ring_nf
  have hr1_ge : (r : ℝ) ^ (1 - α) ≤ ((r + 1 : ℕ) : ℝ) ^ (1 - α) := by
    gcongr; norm_num
  have hM₀_le_half : (M₀ : ℝ) ^ (1 - α) ≤ (r : ℝ) ^ (1 - α) / 2 := by
    have h1 : (M₀ : ℝ) ≤ 1 + lamStar ^ (-α⁻¹) :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (add_comm _ 1)
    have h2 : (M₀ : ℝ) ^ (1 - α) ≤ (1 + lamStar ^ (-α⁻¹)) ^ (1 - α) := by gcongr
    have h3 : ((2 : ℝ) ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹))) ^ (1 - α) ≤ (r : ℝ) ^ (1 - α) := by
      gcongr
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel h1m.ne', Real.rpow_one] at h3
    linarith
  have hdiv_ge : (r : ℝ) ^ (1 - α) / 2 ≤
      (((r + 1 : ℕ) : ℝ) ^ (1 - α) - (M₀ : ℝ) ^ (1 - α)) / (1 - α) := by
    have hr_nn : 0 ≤ (r : ℝ) ^ (1 - α) := by positivity
    have hnum : (r : ℝ) ^ (1 - α) / 2 ≤ ((r + 1 : ℕ) : ℝ) ^ (1 - α) - (M₀ : ℝ) ^ (1 - α) := by
      linarith
    have hden : ((r + 1 : ℕ) : ℝ) ^ (1 - α) - (M₀ : ℝ) ^ (1 - α) ≤
        (((r + 1 : ℕ) : ℝ) ^ (1 - α) - (M₀ : ℝ) ^ (1 - α)) / (1 - α) :=
      le_div_self (by linarith) h1m (by linarith)
    linarith
  linarith

/-- Upper bound on the intermediate-eigenvalue cubic sum for slow power-law eigenvalues
$s_i = (i + 1)^{-\alpha}$:
$$\sum_{i : \lambda_{\star}^2 / (k \lambda_{\min}) < s_i \le \lambda_{\star}} s_i^3 \le
  \mathcal{J}_{\alpha, \lambda_{\star}}(k, \lambda_{\min}).$$ -/
theorem sum_cube_slow_poly_le (r : ℕ) {α lamStar lamMin : ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlamStar0 : 0 < lamStar) (hlamStar1 : lamStar ≤ 1)
    (hlamMin0 : 0 < lamMin) (hk : 1 ≤ k) (hk_ge : lamStar ≤ (k : ℝ) * lamMin) :
    ∑ i : Fin r, (if lamStar ^ 2 / ((k : ℝ) * lamMin) < ((i : ℕ) + 1 : ℝ) ^ (-α) ∧
        ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
      then (((i : ℕ) + 1 : ℝ) ^ (-α)) ^ 3 else 0) ≤
      slowDecayTailJ α lamStar k lamMin := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set a : ℝ := lamStar ^ 2 / ((k : ℝ) * lamMin)
  have ha_pos : 0 < a := by positivity
  have hJ_ge_one : 1 ≤ slowDecayTailJ α lamStar k lamMin := by
    rw [slowDecayTailJ_apply]
    have hnonneg : 0 ≤ if (1 / 3 : ℝ) < α then lamStar ^ (3 - α⁻¹) / (3 * α - 1)
        else if α = 1 / 3 then 3 * Real.log (k * lamMin / lamStar)
        else ((k * lamMin / lamStar ^ 2) ^ (α⁻¹ - 3)) / (1 - 3 * α) := by
      split_ifs with h1 h2
      · have : 0 < 3 * α - 1 := by linarith
        positivity
      · have hratio : 1 ≤ (k : ℝ) * lamMin / lamStar := (one_le_div hlamStar0).mpr hk_ge
        exact mul_nonneg (by norm_num) (Real.log_nonneg hratio)
      · have : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp h1) h2]
        positivity
    linarith
  set Mb : ℕ := Nat.ceil (lamStar ^ (-α⁻¹))
  set Ma : ℕ := Nat.ceil (a ^ (-α⁻¹))
  have hone_le_b : 1 ≤ lamStar ^ (-α⁻¹) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlamStar0 hlamStar1
      (neg_nonpos.mpr (inv_pos.mpr hα0).le)
  have hMb_pos : 1 ≤ Mb := Nat.ceil_pos.mpr (by linarith)
  have hsum_le_Ico :
      ∑ i : Fin r, (if a < ((i : ℕ) + 1 : ℝ) ^ (-α) ∧ ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
        then (((i : ℕ) + 1 : ℝ) ^ (-α)) ^ 3 else 0) ≤
      ∑ j ∈ Finset.Ico Mb Ma, (j : ℝ) ^ (-3 * α) := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      if a < (m + 1 : ℝ) ^ (-α) ∧ (m + 1 : ℝ) ^ (-α) ≤ lamStar
        then ((m + 1 : ℝ) ^ (-α)) ^ 3 else 0)]
    have hterm : ∀ m : ℕ,
        (if a < (m + 1 : ℝ) ^ (-α) ∧ (m + 1 : ℝ) ^ (-α) ≤ lamStar
          then ((m + 1 : ℝ) ^ (-α)) ^ 3 else 0) ≤
        if m + 1 ∈ Finset.Ico Mb Ma then ((m + 1 : ℕ) : ℝ) ^ (-3 * α) else 0 := by
      intro m
      split_ifs with hcond hmem
      · have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [← Real.rpow_natCast (((m : ℝ) + 1) ^ (-α)) 3, ← Real.rpow_mul hm_pos.le]
        norm_num [mul_comm]
      · exfalso
        apply hmem
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [Finset.mem_Ico]
        refine ⟨Nat.ceil_le.mpr ?_, Nat.lt_ceil.mpr ?_⟩
        · simpa using (rpow_neg_le_iff_ge hm_pos hlamStar0 hα0).mp hcond.2
        · simpa using (rpow_neg_lt_iff_gt hm_pos ha_pos hα0).mp hcond.1
      · positivity
      · exact le_rfl
    exact (Finset.sum_le_sum fun m _ => hterm m).trans
      (sum_range_pred_Ico_le r Mb Ma hMb_pos (-3 * α))
  rcases le_or_gt Ma Mb with hMaMb | hMbMa
  · rw [Finset.Ico_eq_empty (not_lt.mpr hMaMb), Finset.sum_empty] at hsum_le_Ico
    exact hsum_le_Ico.trans (by linarith)
  · have ha_le_b : a ≤ lamStar := by
      dsimp [a]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hb_rpow_pos : 0 < lamStar ^ (-α⁻¹) := Real.rpow_pos_of_pos hlamStar0 _
    have ha_rpow_pos : 0 < a ^ (-α⁻¹) := Real.rpow_pos_of_pos ha_pos _
    have hbr_le_ar : lamStar ^ (-α⁻¹) ≤ a ^ (-α⁻¹) :=
      Real.rpow_le_rpow_of_nonpos ha_pos ha_le_b (neg_nonpos.mpr (inv_pos.mpr hα0).le)
    have hMa_sub_lt : ((Ma - 1 : ℕ) : ℝ) < a ^ (-α⁻¹) := by
      have h1 : (Ma : ℝ) < a ^ (-α⁻¹) + 1 := Nat.ceil_lt_add_one ha_rpow_pos.le
      have h2 : ((Ma - 1 : ℕ) : ℝ) = (Ma : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hint1 :
        ∑ j ∈ Finset.Ico Mb Ma, (j : ℝ) ^ (-3 * α) ≤
          1 + ∫ x in (lamStar ^ (-α⁻¹))..(a ^ (-α⁻¹)), x ^ (-3 * α) :=
      sum_Ico_rpow_neg_le_integral Mb Ma hMb_pos hMbMa hb_rpow_pos (Nat.le_ceil _)
        hMa_sub_lt.le (by linarith)
    have hint2 :
        ∫ x in (lamStar ^ (-α⁻¹))..(a ^ (-α⁻¹)), x ^ (-3 * α) ≤
          slowDecayTailJ α lamStar k lamMin - 1 := by
      rw [slowDecayTailJ_apply, add_sub_cancel_left]
      by_cases h1 : (1 / 3 : ℝ) < α
      · have hne3 : 3 * α - 1 ≠ 0 := by linarith
        have hne1 : 1 - 3 * α ≠ 0 := by linarith
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h,
          integral_rpow_neg_Icc hb_rpow_pos hbr_le_ar (by linarith),
          show -3 * α + 1 = 1 - 3 * α by ring, ← Real.rpow_mul ha_pos.le,
          ← Real.rpow_mul hlamStar0.le,
          show (-α⁻¹) * (1 - 3 * α) = 3 - α⁻¹ from by field_simp; ring,
          show (a ^ (3 - α⁻¹) - lamStar ^ (3 - α⁻¹)) / (1 - 3 * α) =
            (lamStar ^ (3 - α⁻¹) - a ^ (3 - α⁻¹)) / (3 * α - 1) from by
            rw [div_eq_div_iff hne1 hne3]; ring]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        linarith [Real.rpow_pos_of_pos ha_pos (3 - α⁻¹)]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
        by_cases h2 : α = 1 / 3
        · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
          have hfn : (fun x : ℝ => x ^ (-3 * α)) = fun x : ℝ => x⁻¹ := by
            ext x; rw [h2, show -3 * (1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          rw [hfn, integral_inv_of_pos hb_rpow_pos ha_rpow_pos]
          have hinv : -α⁻¹ = -3 := by rw [h2]; norm_num
          have hlog_eq : Real.log (a ^ (-α⁻¹) / lamStar ^ (-α⁻¹)) =
              3 * Real.log (k * lamMin / lamStar) := by
            rw [hinv, show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg ha_pos.le,
              Real.rpow_neg hlamStar0.le, Real.rpow_natCast, Real.rpow_natCast,
              show (a ^ 3)⁻¹ / (lamStar ^ 3)⁻¹ = (k * lamMin / lamStar) ^ 3 by
                dsimp [a]; field_simp,
              Real.log_pow]
            ring
          exact hlog_eq.le
        · have hne : -3 * α ≠ -1 := by
            intro heq
            apply h2
            linarith
          rw [ite_eq_right_iff.mpr fun h => absurd h h2,
            integral_rpow_neg_Icc hb_rpow_pos hbr_le_ar hne,
            show -3 * α + 1 = 1 - 3 * α by ring, ← Real.rpow_mul ha_pos.le,
            ← Real.rpow_mul hlamStar0.le,
            show (-α⁻¹) * (1 - 3 * α) = -(α⁻¹ - 3) from by field_simp,
            Real.rpow_neg ha_pos.le, ← Real.inv_rpow ha_pos.le,
            show a⁻¹ = (k : ℝ) * lamMin / lamStar ^ 2 from by dsimp [a]; field_simp]
          have hpos_den : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp h1) h2]
          refine div_le_div_of_nonneg_right ?_ hpos_den.le
          linarith [Real.rpow_pos_of_pos hlamStar0 (-(α⁻¹ - 3))]
    linarith

private lemma sum_tail_sub_le_low_tail (r : ℕ) {α lamStar lamMin κ : ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlamStar0 : 0 < lamStar) (hlamStar1 : lamStar ≤ 1)
    (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hk : 2 ≤ k) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    (∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) -
      (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ (α⁻¹ - 1) / (1 - α) ≤
    ∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar ^ 2 * κ / (4 * k * lamMin)
      then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  set b : ℝ := lamStar ^ 2 * κ / (4 * k * lamMin)
  have hb_pos : 0 < b := by positivity
  have hlamSq_le : lamStar ^ 2 ≤ 1 := by nlinarith
  have hb_lt_one : b < 1 := by
    dsimp [b]
    rw [div_lt_one (by positivity)]
    nlinarith
  have hsplit_sum :
      ∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
      ∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ b
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) +
      ∑ i : Fin r, (if b < ((i : ℕ) + 1 : ℝ) ^ (-α)
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (i : ℕ) + 1) (-α)]
  have hmid_le :
      ∑ i : Fin r, (if b < ((i : ℕ) + 1 : ℝ) ^ (-α)
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) ≤
      (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ (α⁻¹ - 1) / (1 - α) := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      if b < (m + 1 : ℝ) ^ (-α) then (m + 1 : ℝ) ^ (-α) else 0)]
    have hb_rpow_gt : 1 < b ^ (-α⁻¹) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hb_pos hb_lt_one (neg_lt_zero.mpr (inv_pos.mpr hα0))
    set Mb : ℕ := Nat.ceil (b ^ (-α⁻¹))
    have hMb_ge : 2 ≤ Mb := by
      by_contra hlt
      push Not at hlt
      have h1 : Mb ≤ 1 := by omega
      have h2 : b ^ (-α⁻¹) ≤ (1 : ℕ) := Nat.ceil_le.mp h1
      linarith
    have hterm : ∀ m : ℕ,
        (if b < (m + 1 : ℝ) ^ (-α) then (m + 1 : ℝ) ^ (-α) else 0) ≤
          if m + 1 ∈ Finset.Ico 1 Mb then ((m + 1 : ℕ) : ℝ) ^ (-α) else 0 := by
      intro m
      split_ifs with hlt hmem
      · norm_cast
      · exfalso
        apply hmem
        rw [Finset.mem_Ico]
        refine ⟨by omega, Nat.lt_ceil.mpr ?_⟩
        simpa using (rpow_neg_lt_iff_gt (by positivity) hb_pos hα0).mp hlt
      · positivity
      · exact le_rfl
    have hsum1 :
        ∑ m ∈ Finset.range r, (if b < (m + 1 : ℝ) ^ (-α) then (m + 1 : ℝ) ^ (-α) else 0) ≤
          ∑ j ∈ Finset.Ico 1 Mb, (j : ℝ) ^ (-α) :=
      (Finset.sum_le_sum fun m _ => hterm m).trans
        (sum_range_pred_Ico_le r 1 Mb le_rfl (-α))
    have hMb_sub_lt : ((Mb - 1 : ℕ) : ℝ) < b ^ (-α⁻¹) := by
      have h1 : (Mb : ℝ) < b ^ (-α⁻¹) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : ((Mb - 1 : ℕ) : ℝ) = (Mb : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hint1 :
        ∑ j ∈ Finset.Ico 1 Mb, (j : ℝ) ^ (-α) ≤
          1 + ∫ x in (1 : ℝ)..(b ^ (-α⁻¹)), x ^ (-α) :=
      sum_Ico_rpow_neg_le_integral 1 Mb le_rfl (by omega) one_pos (by norm_num)
        hMb_sub_lt.le (neg_nonpos.mpr hα0.le)
    have hint_eq :
        ∫ x in (1 : ℝ)..(b ^ (-α⁻¹)), x ^ (-α) =
          (b ^ (1 - α⁻¹) - 1) / (1 - α) := by
      rw [integral_rpow_neg_Icc one_pos hb_rpow_gt.le (by linarith)]
      have hexp : -α + 1 = 1 - α := by ring
      have hmul_exp : (-α⁻¹) * (1 - α) = 1 - α⁻¹ := by field_simp; ring
      rw [hexp, Real.one_rpow, ← Real.rpow_mul hb_pos.le, hmul_exp]
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have halg : 1 + (b ^ (1 - α⁻¹) - 1) / (1 - α) ≤ b ^ (1 - α⁻¹) / (1 - α) := by
      rw [show 1 + (b ^ (1 - α⁻¹) - 1) / (1 - α) = (b ^ (1 - α⁻¹) - α) / (1 - α) from by
        field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) h1m.le
    have hpow_eq : b ^ (1 - α⁻¹) = (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ (α⁻¹ - 1) := by
      rw [show (1 - α⁻¹ : ℝ) = -(α⁻¹ - 1) by ring, Real.rpow_neg hb_pos.le,
        ← Real.inv_rpow hb_pos.le]
      congr 1
      dsimp [b]
      field_simp
    rw [hpow_eq] at hint_eq halg
    linarith
  linarith

/-- Lower bound on the very-small-eigenvalue tail sum for slow power-law eigenvalues
$s_i = (i + 1)^{-\alpha}$:
$$\sum_{i : s_i \le \frac{\lambda_{\star}^2 \kappa}{4 k \lambda_{\min}}} s_i \ge
  \frac{r^{1 - \alpha}}{2} -
  \frac{(4 k \lambda_{\min} / (\lambda_{\star}^2 \kappa))^{1/\alpha - 1}}{1 - \alpha}.$$ -/
theorem sum_low_tail_slow_poly_ge (r : ℕ) {α lamStar lamMin κ : ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlamStar0 : 0 < lamStar) (hlamStar1 : lamStar ≤ 1)
    (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hk : 2 ≤ k) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hr : (2 : ℝ) ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹)) ≤ r) :
    (r : ℝ) ^ (1 - α) / 2 -
        (4 * k * lamMin / (lamStar ^ 2 * κ)) ^ (α⁻¹ - 1) / (1 - α) ≤
      ∑ i : Fin r, (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ lamStar ^ 2 * κ / (4 * k * lamMin)
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
  have h1 := sum_slow_poly_tail_ge r hα0 hα1 hlamStar0 hlamStar1 hr
  have h2 := sum_tail_sub_le_low_tail r hα0 hα1 hlamStar0 hlamStar1 hlamMin_gt hk hκ0 hκ1
  linarith



/-! ### Finite-Sample Relative Sub-Optimality Bounds -/

private lemma relSuboptimality_eq {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    (C₁ C₂ : Finset (ℝ → ℝ)) :
    M.relSuboptimality C₁ C₂ = M.classExcessRisk C₁ / M.classExcessRisk C₂ :=
  rfl

private lemma optLam_eq {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) :
    M.optLam = M.σ ^ 2 * d / (M.ψ * n) :=
  rfl

private lemma eigenvalues_zero_eq_posEigenvalues_zero {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    (hr : 0 < M.sampleCov.rank) :
    M.eigenvalues ⟨0, NeZero.pos d⟩ = M.posEigenvalues ⟨0, hr⟩ :=
  rfl

private lemma classExcessRisk_nonneg {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {C : Finset (ℝ → ℝ)} (hC : C.Nonempty) :
    0 ≤ M.classExcessRisk C :=
  (M.le_classExcessRisk_iff C hC 0).mpr fun _ _ => M.excessRisk_spectralShrinker_nonneg _

private lemma rank_pos_of_slow_ge {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {α : ℝ}
    (hα1 : α < 1) (hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank) :
    0 < M.sampleCov.rank := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hpow : 1 < (2 : ℝ) ^ (1 / (1 - α)) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr h1m)
  have htail : 1 < 1 + M.optLam ^ (-α⁻¹) :=
    lt_add_of_pos_right 1 (Real.rpow_pos_of_pos M.optLam_pos _)
  have hr_gt : (1 : ℝ) < M.sampleCov.rank := by nlinarith
  exact Nat.cast_pos.mp (lt_trans zero_lt_one hr_gt)

private lemma eta_bounds_slow {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {lamMin α η : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_le : lamMin ≤ M.optLam)
    (hoptLam_le : M.optLam ≤ 1) (hη_def : η = (k * lamMin)⁻¹)
    (hr_pos : 0 < M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) :
    0 < η ∧ η ≤ (max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam)⁻¹ ∧
      Nat.ceil (η * M.optLam)⁻¹ ≤ k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  have hη0 : 0 < η := by rw [hη_def]; positivity
  have heig0 : M.eigenvalues ⟨0, NeZero.pos d⟩ = 1 := by
    rw [eigenvalues_zero_eq_posEigenvalues_zero M hr_pos, heig ⟨0, hr_pos⟩]
    norm_num
  have hmax_le : max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam ≤ 1 := by
    rw [heig0]
    exact max_le le_rfl hoptLam_le
  have hη1 : η ≤ (max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam)⁻¹ := by
    rw [hη_def]
    refine (inv_anti₀ (by norm_num) (by linarith : (1 : ℝ) ≤ k * lamMin)).trans ?_
    exact inv_anti₀ (lt_of_lt_of_le M.optLam_pos (le_max_right _ _)) hmax_le
  have hceil : Nat.ceil (η * M.optLam)⁻¹ ≤ k := by
    refine Nat.ceil_le.mpr ?_
    have h_eq : (η * M.optLam)⁻¹ = ((k : ℝ) * lamMin) / M.optLam := by
      rw [hη_def]; field_simp
    rw [h_eq]
    exact div_le_of_le_mul₀ M.optLam_pos.le (Nat.cast_nonneg k) (by nlinarith)
  exact ⟨hη0, hη1, hceil⟩

private lemma integral_gdErrorFun_slow {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {lamMin α η : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_le : lamMin ≤ M.optLam)
    (hoptLam_le : M.optLam ≤ 1) (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) :
    ∫ s, gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) ≤
      (d : ℝ)⁻¹ * (1 / M.optLam ^ 4) *
        (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin +
          (M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) *
            ∑ i : Fin M.sampleCov.rank,
              (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
                then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  have hη0 : 0 < η := by rw [hη_def]; positivity
  have hlam : 0 < M.optLam := M.optLam_pos
  rw [M.integral_spectralMeasure_of_zero_eq_zero (gdErrorFun_zero hlam hη0.le)]
  have hηlam_le : η * M.optLam ≤ 1 := by
    rw [hη_def, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have hηlamSq_le : η * M.optLam ^ 2 ≤ M.optLam := by nlinarith
  have hcut_eq : η * M.optLam ^ 2 = M.optLam ^ 2 / ((k : ℝ) * lamMin) := by
    rw [hη_def]; ring
  have hterm_le : ∀ i : Fin M.sampleCov.rank,
      gdErrorFun M.optLam η (M.posEigenvalues i) ≤
        (1 / M.optLam ^ 4) *
          (M.optLam ^ 3 * (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
            then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
          (if M.optLam ^ 2 / ((k : ℝ) * lamMin) < ((i : ℕ) + 1 : ℝ) ^ (-α) ∧
              ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
            then (((i : ℕ) + 1 : ℝ) ^ (-α)) ^ 3 else 0) +
          (M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) *
            (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
              then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) := by
    intro i
    rw [heig i, gdErrorFun_eq_piecewise_of_le hηlamSq_le, hcut_eq]
    set s : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-α)
    have hs_pos : 0 < s := by positivity
    by_cases hs1 : s ≤ M.optLam ^ 2 / ((k : ℝ) * lamMin)
    · have hs_le_opt : s ≤ M.optLam := hs1.trans (hcut_eq ▸ hηlamSq_le)
      have h_not_gt : ¬ M.optLam < s := not_lt.mpr hs_le_opt
      have h_not_mid : ¬ (M.optLam ^ 2 / ((k : ℝ) * lamMin) < s) := not_lt_of_ge hs1
      simp only [hs1, hs_le_opt, h_not_gt, h_not_mid, and_true, ↓reduceIte, hη_def]
      exact le_of_eq (by field_simp; ring)
    · by_cases hs2 : s ≤ M.optLam
      · have h_not_gt : ¬ M.optLam < s := not_lt.mpr hs2
        have h_mid : M.optLam ^ 2 / ((k : ℝ) * lamMin) < s ∧ s ≤ M.optLam :=
          ⟨not_le.mp hs1, hs2⟩
        simp only [hs1, hs2, h_not_gt, h_mid, ↓reduceIte, mul_zero, zero_add]
        have hnonneg :
            0 ≤ (1 / M.optLam ^ 4) * ((M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) * s) :=
          by positivity
        have heq : s ^ 3 / M.optLam ^ 4 = (1 / M.optLam ^ 4) * s ^ 3 := by ring
        rw [heq, mul_add]
        exact le_add_of_nonneg_right hnonneg
      · have h_gt : M.optLam < s := not_le.mp hs2
        simp only [hs1, hs2, h_gt, and_false, ↓reduceIte, mul_zero, add_zero]
        have hlam_le_inv : M.optLam ≤ (1 / M.optLam ^ 4) * M.optLam ^ 3 := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          have hsq : M.optLam ^ 2 ≤ 1 := by nlinarith
          nlinarith [pow_pos hlam 3]
        calc
          M.optLam / s ^ 2 = M.optLam * s⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
          _ ≤ ((1 / M.optLam ^ 4) * M.optLam ^ 3) * s⁻¹ ^ 2 :=
              mul_le_mul_of_nonneg_right hlam_le_inv (by positivity)
          _ = (1 / M.optLam ^ 4) * (M.optLam ^ 3 * s⁻¹ ^ 2) := by ring
  have hsum_le :
      ∑ i : Fin M.sampleCov.rank, gdErrorFun M.optLam η (M.posEigenvalues i) ≤
        (1 / M.optLam ^ 4) *
          (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin +
            (M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) *
              ∑ i : Fin M.sampleCov.rank,
                (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
                  then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) := by
    calc
      ∑ i : Fin M.sampleCov.rank, gdErrorFun M.optLam η (M.posEigenvalues i)
        ≤ ∑ i : Fin M.sampleCov.rank, (1 / M.optLam ^ 4) *
            (M.optLam ^ 3 * (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
              then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
            (if M.optLam ^ 2 / ((k : ℝ) * lamMin) < ((i : ℕ) + 1 : ℝ) ^ (-α) ∧
                ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
              then (((i : ℕ) + 1 : ℝ) ^ (-α)) ^ 3 else 0) +
            (M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) *
              (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
                then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) :=
            Finset.sum_le_sum fun i _ => hterm_le i
      _ = (1 / M.optLam ^ 4) *
            (M.optLam ^ 3 * ∑ i : Fin M.sampleCov.rank,
                (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
                  then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
              ∑ i : Fin M.sampleCov.rank,
                (if M.optLam ^ 2 / ((k : ℝ) * lamMin) < ((i : ℕ) + 1 : ℝ) ^ (-α) ∧
                    ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
                  then (((i : ℕ) + 1 : ℝ) ^ (-α)) ^ 3 else 0) +
              (M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) *
                ∑ i : Fin M.sampleCov.rank,
                  (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
                    then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / M.optLam ^ 4) *
            (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin +
              (M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) *
                ∑ i : Fin M.sampleCov.rank,
                  (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
                    then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) := by
            have h1 := sum_inv_sq_slow_poly_le M.sampleCov.rank hα0 hlam
            have h2 := sum_cube_slow_poly_le (k := k) M.sampleCov.rank hα0 hα1 hlam hoptLam_le
              hlamMin0 (by omega) (by linarith)
            have h3 : M.optLam ^ 3 * M.optLam ^ (-(2 + α⁻¹)) = M.optLam ^ (-(α⁻¹ - 1)) := by
              rw [← Real.rpow_natCast M.optLam 3, ← Real.rpow_add hlam,
                show ((3 : ℕ) : ℝ) + -(2 + α⁻¹) = -(α⁻¹ - 1) by push_cast; ring]
            gcongr
            exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h3
  rw [mul_assoc (d : ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

private lemma integral_gdErrorFun_Ioc_slow {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {lamMin α η κ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hoptLam_le : M.optLam ≤ 1)
    (hκ1 : κ < 1) (hη_def : η = (k * lamMin)⁻¹)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) :
    ∫ s in Set.Ioc 0 (η * M.optLam ^ 2 * κ / 4),
        gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ((k : ℝ) * lamMin)⁻¹ ^ 2 *
        ∑ i : Fin M.sampleCov.rank,
          (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam ^ 2 * κ / (4 * k * lamMin)
            then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  have hη0 : 0 < η := by rw [hη_def]; positivity
  have hηlam_le : η * M.optLam ≤ 1 := by
    rw [hη_def, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  rw [← integral_indicator measurableSet_Ioc,
    M.integral_spectralMeasure_of_zero_eq_zero
      (Set.indicator_of_notMem (Set.notMem_Ioc_of_le le_rfl) _)]
  have hcut : η * M.optLam ^ 2 * κ / 4 = M.optLam ^ 2 * κ / (4 * k * lamMin) := by
    rw [hη_def]; ring
  rw [mul_assoc (d : ℝ)⁻¹]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heig i, hcut]
  set s : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-α)
  have hs_pos : 0 < s := by positivity
  by_cases hs : s ≤ M.optLam ^ 2 * κ / (4 * k * lamMin)
  · have hmem : s ∈ Set.Ioc 0 (M.optLam ^ 2 * κ / (4 * k * lamMin)) := ⟨hs_pos, hs⟩
    rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h => absurd hs h, gdErrorFun_apply]
    split_ifs with h1 h2
    · exfalso
      have : M.optLam ^ 2 * κ / (4 * k * lamMin) ≤ M.optLam := by
        rw [← hcut]
        have : η * M.optLam ^ 2 ≤ M.optLam := by nlinarith [M.optLam_pos]
        nlinarith [mul_pos hη0 (sq_pos_of_pos M.optLam_pos)]
      linarith
    · exfalso
      have : M.optLam ^ 2 * κ / (4 * k * lamMin) ≤ η * M.optLam ^ 2 := by
        rw [← hcut]
        nlinarith [mul_pos hη0 (sq_pos_of_pos M.optLam_pos)]
      linarith
    · rw [hη_def]
  · have hnmem : s ∉ Set.Ioc 0 (M.optLam ^ 2 * κ / (4 * k * lamMin)) :=
      fun h => hs h.2
    rw [Set.indicator_of_notMem hnmem, ite_eq_right_iff.mpr fun h => absurd h hs, mul_zero]

private lemma integral_ridgeErrorFun_slow {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {lamMin α δ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hopt1 : M.optLam ≤ 1)
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hα0 : 0 < α) (hα1 : α < 1)
    (hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) :
    let S_tail := ∑ i : Fin M.sampleCov.rank,
      (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)
    (d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 4)) * S_tail ≤
      ∫ s, ridgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) ∧
    ∫ s, ridgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) ≤
      (d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k - 1 : ℝ) ^ 2 * M.optLam ^ 4)) * (2 * S_tail) ∧
    0 < S_tail := by
  intro S_tail
  have hlam : 0 < M.optLam := M.optLam_pos
  have htail_lb : (M.sampleCov.rank : ℝ) ^ (1 - α) / 2 ≤ S_tail :=
    sum_slow_poly_tail_ge M.sampleCov.rank hα0 hα1 hlam hopt1 hr_ge
  have hr_pos : 0 < M.sampleCov.rank := rank_pos_of_slow_ge M hα1 hr_ge
  have hS_pos : 0 < S_tail := lt_of_lt_of_le (by positivity) htail_lb
  rw [M.integral_spectralMeasure_of_zero_eq_zero (ridgeErrorFun_zero hlam.le δ)]
  have hsum_eq :
      ∑ i : Fin M.sampleCov.rank, ridgeErrorFun M.optLam δ (M.posEigenvalues i) =
        (δ ^ 2 / M.optLam ^ 4) *
          (M.optLam ^ 3 * ∑ i : Fin M.sampleCov.rank,
              (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
                then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
            S_tail) := by
    have hterm : ∀ i : Fin M.sampleCov.rank,
        ridgeErrorFun M.optLam δ (M.posEigenvalues i) =
          (δ ^ 2 / M.optLam ^ 4) *
            (M.optLam ^ 3 * (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
              then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
            (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam
              then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)) := by
      intro i
      rw [ridgeErrorFun_apply, heig i]
      set s : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-α)
      have hs_pos : 0 < s := by positivity
      by_cases h1 : M.optLam < s
      · have h2 : ¬ s ≤ M.optLam := not_le.mpr h1
        simp only [h1, h2, ↓reduceIte, add_zero]
        field_simp
      · have h2 : s ≤ M.optLam := not_lt.mp h1
        simp only [h1, h2, ↓reduceIte, mul_zero, zero_add]
        field_simp
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_eq]
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hδ_sq_ge : (1 - lamMin) ^ 2 / (k : ℝ) ^ 2 ≤ δ ^ 2 := by
    rw [hδ_def, div_pow]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    gcongr
    linarith
  have hδ_sq_eq : δ ^ 2 = (1 - lamMin) ^ 2 / ((k : ℝ) - 1) ^ 2 := by
    rw [hδ_def, div_pow]
  have hfirst_nn : 0 ≤ M.optLam ^ 3 * ∑ i : Fin M.sampleCov.rank,
      (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
        then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hfirst_le :
      M.optLam ^ 3 * ∑ i : Fin M.sampleCov.rank,
          (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
            then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤ S_tail := by
    have h1 := sum_inv_sq_slow_poly_le M.sampleCov.rank hα0 hlam
    have h2 : M.optLam ^ 3 * M.optLam ^ (-(2 + α⁻¹)) = M.optLam ^ (1 - α⁻¹) := by
      rw [← Real.rpow_natCast M.optLam 3, ← Real.rpow_add hlam,
        show ((3 : ℕ) : ℝ) + -(2 + α⁻¹) = 1 - α⁻¹ by push_cast; ring]
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have h3 : M.optLam ^ (1 - α⁻¹) ≤ (M.sampleCov.rank : ℝ) ^ (1 - α) / 2 := by
      have ha : ((2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹))) ^ (1 - α) ≤
          (M.sampleCov.rank : ℝ) ^ (1 - α) := by gcongr
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        one_div_mul_cancel h1m.ne', Real.rpow_one] at ha
      have hb : (M.optLam ^ (-α⁻¹)) ^ (1 - α) ≤ (1 + M.optLam ^ (-α⁻¹)) ^ (1 - α) := by
        gcongr; linarith
      rw [← Real.rpow_mul hlam.le, show (-α⁻¹) * (1 - α) = 1 - α⁻¹ by field_simp; ring] at hb
      linarith
    have h4 : M.optLam ^ 3 * ∑ i : Fin M.sampleCov.rank,
        (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
          then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) ≤ M.optLam ^ (1 - α⁻¹) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h2
    linarith
  refine ⟨?_, ?_, hS_pos⟩
  · have hstep1 : (1 - lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 4) * S_tail ≤
        (δ ^ 2 / M.optLam ^ 4) * S_tail := by
      rw [show (1 - lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 4) =
          ((1 - lamMin) ^ 2 / (k : ℝ) ^ 2) / M.optLam ^ 4 by ring]
      gcongr
    have hstep2 : (δ ^ 2 / M.optLam ^ 4) * S_tail ≤
        (δ ^ 2 / M.optLam ^ 4) *
          (M.optLam ^ 3 * ∑ i : Fin M.sampleCov.rank,
              (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-α)
                then (((i : ℕ) + 1 : ℝ) ^ (-α))⁻¹ ^ 2 else 0) +
            S_tail) := by
      gcongr
      linarith
    rw [mul_assoc (d : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (by positivity)
  · rw [hδ_sq_eq, div_div, mul_assoc (d : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)

/-- Finite-sample upper bound on the relative sub-optimality of fixed-stepsize gradient descent
versus uniform-grid ridge regression under slow power-law eigenvalue decay
$s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$:
$$\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k))
  \le \frac{1152}{\min\{1 - \varepsilon, \varepsilon\}^2 (1 - \lambda_{\min})^2}
  \left( A(k, r, \alpha, \lambda_{\star}, \lambda_{\min}) +
    \frac{\lambda_{\star}^4}{\lambda_{\min}^2} \right).$$ -/
theorem relSuboptimality_slow_decay_upper
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin α eps δ η : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_le : lamMin ≤ M.optLam)
    (hoptLam_le : M.optLam ≤ 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : M.optLam = lamMin + ((j : ℝ) + eps) * δ) (hψ : M.ψ = 1) :
    M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
      (1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
        (slowDecayRemainderA k M.sampleCov.rank α M.optLam lamMin +
          M.optLam ^ 4 / lamMin ^ 2) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hlam : 0 < M.optLam := M.optLam_pos
  have hr_pos : 0 < M.sampleCov.rank := rank_pos_of_slow_ge M hα1 hr_ge
  rcases eq_or_lt_of_le (hlamMin_le.trans hoptLam_le) with hlamMin1 | hlamMin_lt1
  · have hgrid : uniformRidgeGrid lamMin k = {ridgeShrinker M.optLam} := by
      have hopt1 : M.optLam = 1 := by linarith
      change @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
        (fun m : ℕ => ridgeShrinker (lamMin + (m : ℝ) * ((1 - lamMin) / (k - 1 : ℝ))))
        (Finset.range k) = {ridgeShrinker M.optLam}
      ext f
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨m, _, rfl⟩
        rw [hlamMin1, hopt1, sub_self, zero_div, mul_zero, add_zero]
      · rintro rfl
        refine ⟨0, by omega, ?_⟩
        rw [hlamMin1, hopt1, Nat.cast_zero, zero_mul, add_zero]
    have hrisk0 : M.classExcessRisk (uniformRidgeGrid lamMin k) = 0 := by
      have hex0 : M.excessRisk (M.spectralShrinker (ridgeShrinker M.optLam)) = 0 := by
        rw [M.excessRisk_spectralShrinker]
        have hsum0 : ∑ i : Fin M.sampleCov.rank,
            (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
              (1 - ridgeShrinker M.optLam (M.posEigenvalues i) * M.posEigenvalues i -
                M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hs_pos : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
          rw [ridgeShrinker_apply]
          have hsub : 1 - (M.posEigenvalues i + M.optLam)⁻¹ * M.posEigenvalues i -
              M.optLam / (M.optLam + M.posEigenvalues i) = 0 := by
            field_simp
            ring
          rw [hsub, zero_pow two_ne_zero, mul_zero]
        rw [hsum0, mul_zero]
      rw [hgrid, M.classExcessRisk_eq_min' _ (Finset.singleton_nonempty _)]
      simp [hex0]
    rw [relSuboptimality_eq, hrisk0, div_zero, hlamMin1, sub_self,
      zero_pow two_ne_zero, mul_zero, div_zero, zero_mul]
  · have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hδ_pos : 0 < δ := by rw [hδ_def]; exact div_pos (sub_pos.mpr hlamMin_lt1) hk1_pos
    have hδ_le : δ ≤ M.optLam := by
      have h1 : 1 - lamMin ≤ 1 := by linarith
      have h2 : 1 / ((k : ℝ) - 1) ≤ 2 / (k : ℝ) := by
        rw [div_le_div_iff₀ hk1_pos hk_pos]
        linarith
      calc
        δ = (1 - lamMin) * (1 / ((k : ℝ) - 1)) := by rw [hδ_def]; ring
        _ ≤ 1 * (2 / (k : ℝ)) := mul_le_mul h1 h2 (div_nonneg zero_le_one hk1_pos.le) zero_le_one
        _ ≤ M.optLam := by linarith
    obtain ⟨hη0, hη1, hceil⟩ :=
      eta_bounds_slow M hk hlamMin_gt hlamMin_le hoptLam_le hη_def hr_pos heig
    have hgd_ub := gd_fine_discretization_upper M hη0 hη1 hceil
    rw [hψ, mul_one] at hgd_ub
    have hridge_lb := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0.le hlamMin_le
      hoptLam_le hδ_pos hδ_le hj heps0.le heps1.le hopt_eq hψ).1
    have hgd_int :=
      integral_gdErrorFun_slow M hk hlamMin_gt hlamMin_le hoptLam_le hη_def hα0 hα1 heig
    obtain ⟨hridge_int_lb, _, hS_pos⟩ :=
      integral_ridgeErrorFun_slow M hk hoptLam_le hδ_def hα0 hα1 hr_ge heig
    set S_tail := ∑ i : Fin M.sampleCov.rank,
      (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)
    have htail_ge : (M.sampleCov.rank : ℝ) ^ (1 - α) / 2 ≤ S_tail :=
      sum_slow_poly_tail_ge M.sampleCov.rank hα0 hα1 hlam hoptLam_le hr_ge
    have heps_min_pos : 0 < min (1 - eps) eps ^ 2 :=
      sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hnum_nn : 0 ≤ M.classExcessRisk (gdGrid η k) :=
      classExcessRisk_nonneg M (gdGrid_nonempty η (by omega))
    have hnum_le : M.classExcessRisk (gdGrid η k) ≤
        18 * M.optLam * ((d : ℝ)⁻¹ * (1 / M.optLam ^ 4) *
          (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin +
            (M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) * S_tail)) :=
      hgd_ub.trans (mul_le_mul_of_nonneg_left hgd_int (by positivity))
    have hden_ge : (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
        ((d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 4)) * S_tail) ≤
        M.classExcessRisk (uniformRidgeGrid lamMin k) :=
      (mul_le_mul_of_nonneg_left hridge_int_lb (by positivity)).trans hridge_lb
    have hden_lb_pos : 0 < (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
        ((d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 4)) * S_tail) := by
      have : 0 < 1 - lamMin := sub_pos.mpr hlamMin_lt1
      positivity
    rw [relSuboptimality_eq]
    refine (div_le_div₀ (hnum_nn.trans hnum_le) hnum_le hden_lb_pos hden_ge).trans ?_
    have h1m_ne : 1 - lamMin ≠ 0 := (sub_pos.mpr hlamMin_lt1).ne'
    have hratio_eq :
        (18 * M.optLam * ((d : ℝ)⁻¹ * (1 / M.optLam ^ 4) *
          (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin +
            (M.optLam ^ 4 / ((k : ℝ) ^ 2 * lamMin ^ 2)) * S_tail))) /
        ((1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 4)) * S_tail)) =
        (576 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
          (((k : ℝ) ^ 2 / S_tail) *
              (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin) +
            M.optLam ^ 4 / lamMin ^ 2) := by
      field_simp
      ring
    rw [hratio_eq]
    have hJ_nn : 0 ≤ M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin := by
      have h1 : 1 ≤ slowDecayTailJ α M.optLam k lamMin := by
        rw [slowDecayTailJ_apply]
        have : 0 ≤ if (1 / 3 : ℝ) < α then M.optLam ^ (3 - α⁻¹) / (3 * α - 1)
            else if α = 1 / 3 then 3 * Real.log (k * lamMin / M.optLam)
            else ((k * lamMin / M.optLam ^ 2) ^ (α⁻¹ - 3)) / (1 - 3 * α) := by
          split_ifs with ha hb
          · have : 0 < 3 * α - 1 := by linarith
            positivity
          · have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
            have : 1 ≤ (k : ℝ) * lamMin / M.optLam := (one_le_div hlam).mpr (by linarith)
            exact mul_nonneg (by norm_num) (Real.log_nonneg this)
          · have : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp ha) hb]
            positivity
        linarith
      positivity
    have hS_inv_le : (k : ℝ) ^ 2 / S_tail ≤
        2 * ((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) := by
      rw [show 2 * ((k : ℝ) ^ 2 / (M.sampleCov.rank : ℝ) ^ (1 - α)) =
          (k : ℝ) ^ 2 / ((M.sampleCov.rank : ℝ) ^ (1 - α) / 2) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) htail_ge
    have hterm1_le :
        ((k : ℝ) ^ 2 / S_tail) *
            (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin) ≤
          2 * slowDecayRemainderA k M.sampleCov.rank α M.optLam lamMin := by
      rw [slowDecayRemainderA_apply, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hS_inv_le hJ_nn
    have hterm2_le : M.optLam ^ 4 / lamMin ^ 2 ≤ 2 * (M.optLam ^ 4 / lamMin ^ 2) := by
      linarith [show 0 ≤ M.optLam ^ 4 / lamMin ^ 2 by positivity]
    have hpre_nn : 0 ≤ 576 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2) := by positivity
    calc
      (576 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
          (((k : ℝ) ^ 2 / S_tail) *
              (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin) +
            M.optLam ^ 4 / lamMin ^ 2)
        ≤ (576 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
            (2 * slowDecayRemainderA k M.sampleCov.rank α M.optLam lamMin +
              2 * (M.optLam ^ 4 / lamMin ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1_le hterm2_le) hpre_nn
      _ = (1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
            (slowDecayRemainderA k M.sampleCov.rank α M.optLam lamMin +
              M.optLam ^ 4 / lamMin ^ 2) := by ring

/-- Finite-sample lower bound on the relative sub-optimality of fixed-stepsize gradient descent
versus uniform-grid ridge regression under slow power-law eigenvalue decay
$s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$:
$$\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k))
  \ge \frac{\min\{1 - \kappa, \kappa\}^2}{512 \min\{1 - \varepsilon, \varepsilon\}^2
    (1 - \lambda_{\min})^2}
  \left( 1 - \frac{2 (4 k \lambda_{\min} / (\lambda_{\star}^2 \kappa))^{1/\alpha - 1}}
    {(1 - \alpha) r^{1 - \alpha}} \right)
  \frac{\lambda_{\star}^4}{\lambda_{\min}^2}.$$ -/
theorem relSuboptimality_slow_decay_lower
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin α eps δ η κ : ℝ} {k j : ℕ} {ℓ : ℤ}
    (hk : 2 ≤ k) (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_le : lamMin ≤ M.optLam)
    (hoptLam_le : M.optLam ≤ 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα0 : 0 < α) (hα1 : α < 1)
    (hr_ge : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : M.optLam = lamMin + ((j : ℝ) + eps) * δ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hdiv : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ)
    (hψ : M.ψ = 1) :
    (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
        (1 - 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
          ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α))) *
        (M.optLam ^ 4 / lamMin ^ 2) ≤
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have hlam : 0 < M.optLam := M.optLam_pos
  have hr_pos : 0 < M.sampleCov.rank := rank_pos_of_slow_ge M hα1 hr_ge
  have hlamMin_lt1 : lamMin < 1 := by
    by_contra hge
    push Not at hge
    have h1 : lamMin = 1 := by linarith
    have h2 : M.optLam = 1 := by linarith
    have h3 : (η * M.optLam)⁻¹ = (k : ℝ) := by rw [hη_def, h1, h2, mul_one, mul_one, inv_inv]
    have h4 : (ℓ : ℝ) + κ = (k : ℝ) := hdiv.symm.trans h3
    have h5 : κ = ((k - ℓ : ℤ) : ℝ) := by push_cast; linarith
    have hlt_int : (0 : ℤ) < k - ℓ := by exact_mod_cast (h5 ▸ hκ0)
    have hge_one : (1 : ℝ) ≤ ((k - ℓ : ℤ) : ℝ) := by exact_mod_cast hlt_int
    linarith
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact div_pos (sub_pos.mpr hlamMin_lt1) hk1_pos
  have hδ_le : δ ≤ M.optLam := by
    have h1 : 1 - lamMin ≤ 1 := by linarith
    have h2 : 1 / ((k : ℝ) - 1) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ hk1_pos hk_pos]
      linarith
    calc
      δ = (1 - lamMin) * (1 / ((k : ℝ) - 1)) := by rw [hδ_def]; ring
      _ ≤ 1 * (2 / (k : ℝ)) := mul_le_mul h1 h2 (div_nonneg zero_le_one hk1_pos.le) zero_le_one
      _ ≤ M.optLam := by linarith
  have hrel_nn : 0 ≤ M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
    rw [relSuboptimality_eq]
    exact div_nonneg (classExcessRisk_nonneg M (gdGrid_nonempty η (by omega)))
      (classExcessRisk_nonneg M (uniformRidgeGrid_nonempty lamMin (by omega)))
  set rem := 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
    ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α))
  rcases le_or_gt 1 rem with hrem_ge | hrem_lt
  · have h1 : (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
        (1 - rem) * (M.optLam ^ 4 / lamMin ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hrem_ge)) (by positivity)
    exact h1.trans hrel_nn
  · obtain ⟨hη0, hη1, _⟩ :=
      eta_bounds_slow M hk hlamMin_gt hlamMin_le hoptLam_le hη_def hr_pos heig
    have hgd_lb := gd_fine_discretization_lower M hη0 hη1 (by omega : 1 ≤ k) hκ0 hκ1 hdiv
    rw [hψ, mul_one] at hgd_lb
    have hgd_int :=
      integral_gdErrorFun_Ioc_slow M hk hlamMin_gt hoptLam_le hκ1 hη_def heig
    rw [hgd_int] at hgd_lb
    have hridge_ub := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0.le hlamMin_le
      hoptLam_le hδ_pos hδ_le hj heps0.le heps1.le hopt_eq hψ).2
    obtain ⟨hridge_int_lb, hridge_int_ub, hS_pos⟩ :=
      integral_ridgeErrorFun_slow M hk hoptLam_le hδ_def hα0 hα1 hr_ge heig
    set S_tail := ∑ i : Fin M.sampleCov.rank,
      (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)
    set S_low := ∑ i : Fin M.sampleCov.rank,
      (if ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ M.optLam ^ 2 * κ / (4 * k * lamMin)
        then ((i : ℕ) + 1 : ℝ) ^ (-α) else 0)
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have htail_ge : (M.sampleCov.rank : ℝ) ^ (1 - α) / 2 ≤ S_tail :=
      sum_slow_poly_tail_ge M.sampleCov.rank hα0 hα1 hlam hoptLam_le hr_ge
    have hlow_ge : S_tail * (1 - rem) ≤ S_low := by
      have h1 : S_tail -
          (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) / (1 - α) ≤ S_low :=
        sum_tail_sub_le_low_tail (k := k) M.sampleCov.rank hα0 hα1 hlam hoptLam_le hlamMin_gt
          hk hκ0 hκ1
      have h2 : (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) / (1 - α) =
          ((M.sampleCov.rank : ℝ) ^ (1 - α) / 2) * rem := by
        dsimp [rem]
        have : (M.sampleCov.rank : ℝ) ^ (1 - α) ≠ 0 := by positivity
        have : 1 - α ≠ 0 := h1m.ne'
        field_simp
      have hrem_nn : 0 ≤ rem := by positivity
      have h3 : ((M.sampleCov.rank : ℝ) ^ (1 - α) / 2) * rem ≤ S_tail * rem :=
        mul_le_mul_of_nonneg_right htail_ge hrem_nn
      linarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have h1mlam_pos : 0 < 1 - lamMin := sub_pos.mpr hlamMin_lt1
    have heps_min_pos : 0 < min (1 - eps) eps ^ 2 :=
      sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
    have hnum_ge : (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 * M.optLam *
        ((d : ℝ)⁻¹ * ((k : ℝ) * lamMin)⁻¹ ^ 2 * (S_tail * (1 - rem))) ≤
        M.classExcessRisk (gdGrid η k) := by
      refine le_trans ?_ hgd_lb
      gcongr
    have hden_le : M.classExcessRisk (uniformRidgeGrid lamMin k) ≤
        4 * min (1 - eps) eps ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k - 1 : ℝ) ^ 2 * M.optLam ^ 4)) * (2 * S_tail)) :=
      hridge_ub.trans (mul_le_mul_of_nonneg_left hridge_int_ub (by positivity))
    have hden_pos : 0 < M.classExcessRisk (uniformRidgeGrid lamMin k) := by
      have h1 := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0.le hlamMin_le
        hoptLam_le hδ_pos hδ_le hj heps0.le heps1.le hopt_eq hψ).1
      have h2 : 0 < (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 4)) * S_tail) := by
        positivity
      have h3 : (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k : ℝ) ^ 2 * M.optLam ^ 4)) * S_tail) ≤
          M.classExcessRisk (uniformRidgeGrid lamMin k) :=
        (mul_le_mul_of_nonneg_left hridge_int_lb (by positivity)).trans h1
      linarith
    have hnum_lb_nn : 0 ≤ (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 * M.optLam *
        ((d : ℝ)⁻¹ * ((k : ℝ) * lamMin)⁻¹ ^ 2 * (S_tail * (1 - rem))) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (mul_nonneg hS_pos.le (sub_nonneg.mpr hrem_lt.le)))
    have hratio_ge :
        (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
          (1 - rem) * (M.optLam ^ 4 / lamMin ^ 2) ≤
        ((1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * ((k : ℝ) * lamMin)⁻¹ ^ 2 * (S_tail * (1 - rem)))) /
        (4 * min (1 - eps) eps ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k - 1 : ℝ) ^ 2 * M.optLam ^ 4)) *
            (2 * S_tail))) := by
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
      have hS_ne : S_tail ≠ 0 := hS_pos.ne'
      have heq :
          ((1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 * M.optLam *
            ((d : ℝ)⁻¹ * ((k : ℝ) * lamMin)⁻¹ ^ 2 * (S_tail * (1 - rem)))) /
          (4 * min (1 - eps) eps ^ 2 * M.optLam *
            ((d : ℝ)⁻¹ * ((1 - lamMin) ^ 2 / ((k - 1 : ℝ) ^ 2 * M.optLam ^ 4)) *
              (2 * S_tail))) =
          ((min (1 - κ) κ ^ 2 / (128 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
            (1 - rem) * (M.optLam ^ 4 / lamMin ^ 2)) * (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) := by
        field_simp
        ring
      rw [heq]
      have hk_ratio : (1 / 4 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hpre_nn : 0 ≤ (min (1 - κ) κ ^ 2 / (128 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
          (1 - rem) * (M.optLam ^ 4 / lamMin ^ 2) :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hrem_lt.le)) (by positivity)
      calc
        (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
            (1 - rem) * (M.optLam ^ 4 / lamMin ^ 2)
          = ((min (1 - κ) κ ^ 2 / (128 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
              (1 - rem) * (M.optLam ^ 4 / lamMin ^ 2)) * (1 / 4 : ℝ) := by field_simp; ring
        _ ≤ ((min (1 - κ) κ ^ 2 / (128 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
              (1 - rem) * (M.optLam ^ 4 / lamMin ^ 2)) *
              (((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hk_ratio hpre_nn
    rw [relSuboptimality_eq]
    exact hratio_ge.trans (div_le_div₀ (hnum_lb_nn.trans hnum_ge) hnum_ge hden_pos hden_le)

end Papers.arxiv_2108_11872
