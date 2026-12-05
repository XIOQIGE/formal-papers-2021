module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02747.EvenFloorIntegrals

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Scaling Asymptotics and Trigonometric Bounds for Even-Floor Exponents

Second part of Section 6 analytic infrastructure for non-integer exponents $\alpha > 2$ with
$\lfloor \alpha \rfloor$ even:

1. **Small-$\lambda$ two-term asymptotic expansion (Lemma 6.3)**: proves the $\mathrm{o}(\lambda)$
   expansion as $\lambda \to 0^+$ of
   $\int_0^{1/\lambda} s^{\alpha - 1}(1 - \lambda s)^{\alpha k} / D_\alpha(s)\,ds$ via the
   Fundamental Theorem of Calculus and Lebesgue's Dominated Convergence Theorem.
2. **Dirichlet cosine sums and trigonometric coefficient estimates**: evaluates the symmetric
   cosine sum over $\{-m, \dots, m\}$, proves its upper bound $\alpha (1 + \lambda)^2$ on
   $[1/2, 1]$ by elementary algebra, and establishes negativity of the derivative and
   small-$\lambda$ linear coefficients.

## Main declarations

* `isLittleO_integral_evenFloorScaled`: two-term $\mathrm{o}(\lambda)$ expansion as
  $\lambda \to 0^+$.
* `sum_Icc_cos_two_pi_div`, `sum_Icc_one_add_two_cos_le`: symmetric Dirichlet cosine sum
  identity and upper bound $\alpha (1 + \lambda)^2$ for $\lambda \in [1/2, 1]$.
* `sin_evenFloor_div_sin_lt_one`, `two_mul_floor_div_three_add_two_sub_lt_zero`,
  `evenFloor_linearCoeff_lt_zero`, `cos_two_pi_mul_div_add_lt_zero`: trigonometric and
  floor inequalities for $\lambda \in (0, 1/2)$.

## Source correspondence

* `mittag-leffler06.tex`, Section 6 (`\label{se:even}`):
  - `\eqref{eq:goal3a}`, `\eqref{eq:j sum}` (in `\label{le:big la}`):
    `sum_Icc_cos_two_pi_div`, `sum_Icc_one_add_two_cos_le`.
  - Lemma 6.3 (`\label{le:int asympt}`): `isLittleO_integral_evenFloorScaled`.
  - `\eqref{eq:tbc}`, `\eqref{eq:with sine}` (in `\label{le:decrease}`):
    `cos_two_pi_mul_div_add_lt_zero`, `sin_evenFloor_div_sin_lt_one`,
    `two_mul_floor_div_three_add_two_sub_lt_zero`.
  - `\eqref{eq:final goal}` (in `\label{le:la small}`): `evenFloor_linearCoeff_lt_zero`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Small-$\lambda$ two-term asymptotic expansion -/

private lemma rpow_one_sub_linear_approx {q u : ℝ} (hq : 1 < q) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ ((1 - u) ^ q - 1 + q * u) / u ∧
      ((1 - u) ^ q - 1 + q * u) / u ≤ q * (1 - (1 - u) ^ (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ q - 1 + q * t
  let g' : ℝ → ℝ := fun t ↦ q * (1 - (1 - t) ^ (q - 1))
  have hcont_g : ContinuousOn g (Icc 0 u) := fun t _ ↦
    (((continuousWithinAt_const.sub continuousWithinAt_id).rpow_const (Or.inr hq0.le)).sub
      continuousWithinAt_const).add (continuousWithinAt_const.mul continuousWithinAt_id)
  have hderiv_g : ∀ t ∈ Ioo 0 u, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_pos : 0 < 1 - t := by linarith [ht.2]
    have hd1 := (((hasDerivAt_id t).const_sub 1).rpow_const
      (p := q) (Or.inl ht_pos.ne')).congr_deriv (by ring : -1 * q * (1 - t) ^ (q - 1) =
        -(q * (1 - t) ^ (q - 1)))
    exact ((hd1.sub_const 1).add ((hasDerivAt_id t).const_mul q)).congr_deriv
      (by dsimp only [g']; ring)
  have hcont_g' : ContinuousOn g' (uIcc 0 u) := by
    rw [uIcc_of_le hu0.le]
    exact fun t _ ↦ continuousWithinAt_const.mul (continuousWithinAt_const.sub
      ((continuousWithinAt_const.sub continuousWithinAt_id).rpow_const (Or.inr hq1.le)))
  have hftc : (∫ t in (0 : ℝ)..u, g' t) = (1 - u) ^ q - 1 + q * u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0.le hcont_g hderiv_g
      hcont_g'.intervalIntegrable]
    dsimp only [g]; rw [sub_zero, Real.one_rpow]; ring
  have hlo : 0 ≤ ∫ t in (0 : ℝ)..u, g' t :=
    intervalIntegral.integral_nonneg hu0.le fun t ht ↦
      mul_nonneg hq0.le (sub_nonneg.mpr (Real.rpow_le_one (by linarith [ht.2])
        (by linarith [ht.1]) hq1.le))
  have hhi : (∫ t in (0 : ℝ)..u, g' t) ≤ u * (q * (1 - (1 - u) ^ (q - 1))) := by
    calc (∫ t in (0 : ℝ)..u, g' t)
        ≤ ∫ _t in (0 : ℝ)..u, q * (1 - (1 - u) ^ (q - 1)) :=
          intervalIntegral.integral_mono_on hu0.le hcont_g'.intervalIntegrable
            intervalIntegrable_const fun t ht ↦
              mul_le_mul_of_nonneg_left
                (sub_le_sub_left (Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) hq1.le) 1)
                hq0.le
      _ = u * (q * (1 - (1 - u) ^ (q - 1))) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← hftc]
  exact ⟨div_nonneg hlo hu0.le, (div_le_iff₀ hu0).mpr (by linarith)⟩

/-- Small-$\lambda$ two-term $\mathrm{o}(\lambda)$ asymptotic expansion of the scaled integral
$\int_0^{1/\lambda} s^{\alpha - 1}(1 - \lambda s)^{\alpha k} / D_\alpha(s)\,ds$ as
$\lambda \to 0^+$ for $\alpha > 2$ with $\alpha \notin \mathbb{N}$, $\lfloor \alpha \rfloor_+$
even, and $k > 0$. -/
theorem isLittleO_integral_evenFloorScaled {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) {k : ℕ} (hk : 0 < k) :
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun lam : ℝ ↦
        (∫ s in (0 : ℝ)..(1 / lam),
            s ^ (α - 1) * (1 - lam * s) ^ (α * (k : ℝ)) /
              (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1)) -
          ((∫ s in Ioi (0 : ℝ),
              s ^ (α - 1) / (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1)) -
            α * (k : ℝ) * lam *
              ∫ s in Ioi (0 : ℝ),
                s ^ α / (s ^ (2 * α) - 2 * s ^ α * Real.cos (α * Real.pi) + 1)))
      id := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 < α := by linarith
  set q : ℝ := α * (k : ℝ)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq1 : 1 < q := by dsimp only [q]; nlinarith
  have hq0 : 0 < q := by linarith
  have hint_sub : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) / evenFloorDenom α s) (Ioi 0) :=
    integrableOn_rpow_sub_one_div_evenFloorDenom hα0 hnotint heven
  have hint_top : IntegrableOn (fun s : ℝ ↦ s ^ α / evenFloorDenom α s) (Ioi 0) :=
    integrableOn_rpow_div_evenFloorDenom hα1 hnotint heven
  let K : ℝ → ℝ → ℝ := fun lam s ↦
    ((Iic (1 / lam)).indicator
        (fun t : ℝ ↦ t ^ (α - 1) * (1 - lam * t) ^ q / evenFloorDenom α t) s -
      s ^ (α - 1) / evenFloorDenom α s +
      q * lam * (s ^ α / evenFloorDenom α s)) / lam
  have hK_le : ∀ {lam s : ℝ}, 0 < lam → 0 < s → s ≤ 1 / lam →
      K lam s =
        (s ^ α / evenFloorDenom α s) * (((1 - lam * s) ^ q - 1 + q * (lam * s)) / (lam * s)) := by
    intro lam s hlam hs hs_le
    have hden_pos := evenFloorDenom_pos hα0 hnotint heven hs.le
    dsimp only [K]
    rw [indicator_of_mem hs_le, Real.rpow_sub_one hs.ne']
    field_simp [hlam.ne', hs.ne', hden_pos.ne']
  have hK_bound : ∀ {lam s : ℝ}, 0 < lam → 0 < s →
      ‖K lam s‖ ≤ q * (s ^ α / evenFloorDenom α s) := by
    intro lam s hlam hs
    have hden_pos := evenFloorDenom_pos hα0 hnotint heven hs.le
    by_cases hs_le : s ≤ 1 / lam
    · obtain ⟨h1, h2⟩ := rpow_one_sub_linear_approx hq1 (mul_pos hlam hs)
        ((le_div_iff₀' hlam).mp hs_le)
      rw [hK_le hlam hs hs_le, Real.norm_of_nonneg
        (mul_nonneg (div_nonneg (Real.rpow_nonneg hs.le α) hden_pos.le) h1)]
      have hpow_nn : 0 ≤ (1 - lam * s) ^ (q - 1) :=
        Real.rpow_nonneg (by have := (le_div_iff₀' hlam).mp hs_le; linarith) _
      simpa only [mul_comm q] using mul_le_mul_of_nonneg_left (h2.trans (by nlinarith))
        (div_nonneg (Real.rpow_nonneg hs.le α) hden_pos.le)
    · have hls_gt : 1 < lam * s := (div_lt_iff₀' hlam).mp (lt_of_not_ge hs_le)
      have hinv_le : (lam * s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hls_gt.le
      have hinv_pos : 0 < (lam * s)⁻¹ := inv_pos.mpr (by linarith)
      have hK_gt : K lam s = (s ^ α / evenFloorDenom α s) * (q - (lam * s)⁻¹) := by
        dsimp only [K]
        rw [indicator_of_notMem hs_le, zero_sub, Real.rpow_sub_one hs.ne']
        field_simp [hlam.ne', hs.ne', hden_pos.ne']
        ring
      rw [hK_gt, Real.norm_of_nonneg
        (mul_nonneg (div_nonneg (Real.rpow_nonneg hs.le α) hden_pos.le) (by linarith))]
      simpa only [mul_comm q] using
        mul_le_mul_of_nonneg_left (by linarith : q - (lam * s)⁻¹ ≤ q)
          (div_nonneg (Real.rpow_nonneg hs.le α) hden_pos.le)
  have hK_tendsto : ∀ s > (0 : ℝ), Tendsto (fun lam : ℝ ↦ K lam s) (𝓝[>] 0) (𝓝 0) := by
    intro s hs
    have hden_pos := evenFloorDenom_pos hα0 hnotint heven hs.le
    have hupper : Tendsto (fun lam : ℝ ↦
        (s ^ α / evenFloorDenom α s) * (q * (1 - (1 - lam * s) ^ (q - 1)))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun lam : ℝ ↦
          (s ^ α / evenFloorDenom α s) * (q * (1 - (1 - lam * s) ^ (q - 1)))) 0 :=
        continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.sub
          ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
            (Or.inl (by simp)))))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hs)] with lam hlam
      have hs_le : s ≤ 1 / lam := (le_div_iff₀' hlam.1).mpr
        ((mul_le_mul_of_nonneg_right hlam.2.le hs.le).trans_eq (inv_mul_cancel₀ hs.ne'))
      obtain ⟨h1, _⟩ := rpow_one_sub_linear_approx hq1 (mul_pos hlam.1 hs)
        ((le_div_iff₀' hlam.1).mp hs_le)
      rw [hK_le hlam.1 hs hs_le]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg hs.le α) hden_pos.le) h1
    · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hs)] with lam hlam
      have hs_le : s ≤ 1 / lam := (le_div_iff₀' hlam.1).mpr
        ((mul_le_mul_of_nonneg_right hlam.2.le hs.le).trans_eq (inv_mul_cancel₀ hs.ne'))
      obtain ⟨_, h2⟩ := rpow_one_sub_linear_approx hq1 (mul_pos hlam.1 hs)
        ((le_div_iff₀' hlam.1).mp hs_le)
      rw [hK_le hlam.1 hs hs_le]
      exact mul_le_mul_of_nonneg_left h2 (div_nonneg (Real.rpow_nonneg hs.le α) hden_pos.le)
  have h_ind_int : ∀ {lam : ℝ}, 0 < lam →
      IntegrableOn ((Iic (1 / lam)).indicator
        (fun t : ℝ ↦ t ^ (α - 1) * (1 - lam * t) ^ q / evenFloorDenom α t)) (Ioi 0) := by
    intro lam hlam
    have hcont : ContinuousOn
        (fun t : ℝ ↦ t ^ (α - 1) * (1 - lam * t) ^ q / evenFloorDenom α t)
        (Ioc 0 (1 / lam)) := fun t ht ↦
      (((continuousAt_id.rpow_const (Or.inl ht.1.ne')).continuousWithinAt).mul
        ((continuousWithinAt_const.sub
          (continuousWithinAt_const.mul continuousWithinAt_id)).rpow_const (Or.inr hq0.le))).div
        ((continuousOn_evenFloorDenom_Ici hα0 t ht.1.le).mono fun _ hx ↦ hx.1.le)
        (evenFloorDenom_pos hα0 hnotint heven ht.1.le).ne'
    have hmeas_ind : AEStronglyMeasurable
        ((Iic (1 / lam)).indicator
          (fun t : ℝ ↦ t ^ (α - 1) * (1 - lam * t) ^ q / evenFloorDenom α t))
        (volume.restrict (Ioi 0)) := by
      refine (aestronglyMeasurable_indicator_iff measurableSet_Iic).mpr ?_
      rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    refine hint_sub.mono' hmeas_ind ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hden_pos := evenFloorDenom_pos hα0 hnotint heven hs.le
    by_cases hs_le : s ≤ 1 / lam
    · rw [indicator_of_mem hs_le]
      have h0 : 0 ≤ 1 - lam * s := by have := (le_div_iff₀' hlam).mp hs_le; linarith
      have hpow_le : (1 - lam * s) ^ q ≤ 1 :=
        Real.rpow_le_one h0 (by nlinarith [mul_pos hlam hs]) hq0.le
      rw [Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg h0 _)) hden_pos.le)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Real.rpow_nonneg hs.le _) hpow_le) hden_pos.le
    · rw [indicator_of_notMem hs_le, norm_zero]
      exact div_nonneg (Real.rpow_nonneg hs.le _) hden_pos.le
  have hK_int : ∀ {lam : ℝ}, 0 < lam → IntegrableOn (K lam) (Ioi 0) := fun {lam} hlam ↦
    (((h_ind_int hlam).sub hint_sub).add (hint_top.const_mul (q * lam))).div_const lam
  have hdct : Tendsto (fun lam : ℝ ↦ ∫ s in Ioi (0 : ℝ), K lam s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun _ ↦ (0 : ℝ)) (fun s : ℝ ↦ q * (s ^ α / evenFloorDenom α s))
        (by
          filter_upwards [self_mem_nhdsWithin] with lam hlam
          exact (hK_int hlam).aestronglyMeasurable)
        (by
          filter_upwards [self_mem_nhdsWithin] with lam hlam
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact hK_bound hlam hs)
        (hint_top.const_mul q)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hK_tendsto s hs)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam_pos : 0 < lam := hlam
    have hi_eq : (∫ s in (0 : ℝ)..(1 / lam),
          s ^ (α - 1) * (1 - lam * s) ^ q / evenFloorDenom α s) =
        ∫ s in Ioi (0 : ℝ), (Iic (1 / lam)).indicator
          (fun t : ℝ ↦ t ^ (α - 1) * (1 - lam * t) ^ q / evenFloorDenom α t) s := by
      rw [intervalIntegral.integral_of_le (by positivity),
        ← Ioi_inter_Iic, inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
        integral_indicator measurableSet_Iic]
    simp_rw [← evenFloorDenom_def]
    dsimp only [id]
    change (∫ s in Ioi (0 : ℝ), K lam s) =
      ((∫ s in (0 : ℝ)..(1 / lam), s ^ (α - 1) * (1 - lam * s) ^ q / evenFloorDenom α s) -
        ((∫ s in Ioi (0 : ℝ), s ^ (α - 1) / evenFloorDenom α s) -
          q * lam * ∫ s in Ioi (0 : ℝ), s ^ α / evenFloorDenom α s)) / lam
    rw [hi_eq]
    have hsub_int : IntegrableOn (fun s : ℝ ↦
        (Iic (1 / lam)).indicator
          (fun t : ℝ ↦ t ^ (α - 1) * (1 - lam * t) ^ q / evenFloorDenom α t) s -
        s ^ (α - 1) / evenFloorDenom α s) (Ioi 0) :=
      (h_ind_int hlam_pos).sub hint_sub
    dsimp only [K]
    rw [integral_div, integral_add hsub_int (hint_top.const_mul (q * lam)),
      integral_sub (h_ind_int hlam_pos) hint_sub, integral_const_mul]
    ring
  · filter_upwards [self_mem_nhdsWithin] with lam hlam h0
    exact absurd h0 (ne_of_gt hlam)

/-! ### Dirichlet cosine sums and trigonometric coefficient estimates -/

private lemma intFloor_eq_two_mul_of_bounds {α : ℝ} {m : ℕ}
    (hlo : 2 * (m : ℝ) < α) (hhi : α < 2 * (m : ℝ) + 1) :
    ⌊α⌋ = 2 * (m : ℤ) :=
  Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Closed-form evaluation of the symmetric Dirichlet cosine sum
$\sum_{j = -m}^m (1 + 2\lambda \cos(2 j \pi / \alpha) + \lambda^2)$ for $m > 0$ and
$2m < \alpha < 2m + 1$. -/
theorem sum_Icc_cos_two_pi_div {m : ℕ} {α : ℝ} (hm : 0 < m)
    (hlo : (2 * m : ℝ) < α) (hhi : α < 2 * m + 1) (lam : ℝ) :
    (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2)) =
      (2 * (m : ℝ) + 1) * (1 + lam ^ 2) +
        2 * lam * (1 + 2 * Real.cos (((m : ℝ) + 1) * Real.pi / α) *
          Real.sin ((m : ℝ) * Real.pi / α) / Real.sin (Real.pi / α)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα0 : 0 < α := by linarith
  set θ : ℝ := Real.pi / α
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hα0)
    (by dsimp only [θ]; rw [div_lt_iff₀ hα0]; nlinarith [Real.pi_pos])
  have hbij : (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2)) =
      ∑ k ∈ Finset.range (2 * m + 1),
        (1 + 2 * lam * Real.cos (2 * ((k : ℝ) - (m : ℝ)) * θ) + lam ^ 2) := by
    refine Finset.sum_bij (fun (j : ℤ) _ ↦ (j + (m : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨(k : ℤ) - (m : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_eq : (((j + (m : ℤ)).toNat : ℕ) : ℝ) - (m : ℝ) = (j : ℝ) := by
        have hto : ((j + (m : ℤ)).toNat : ℤ) = j + (m : ℤ) := Int.toNat_of_nonneg (by omega)
        have hcast : (((j + (m : ℤ)).toNat : ℕ) : ℝ) = ((j + (m : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hto
        rw [hcast]; push_cast; ring
      rw [hj_eq]; dsimp only [θ]; ring_nf
  rw [hbij]
  have hcos_sum : (∑ k ∈ Finset.range (2 * m + 1), Real.cos (2 * ((k : ℝ) - (m : ℝ)) * θ)) =
      Real.sin ((2 * (m : ℝ) + 1) * θ) / Real.sin θ := by
    have htele : ∀ k : ℕ,
        2 * Real.sin θ * Real.cos (2 * ((k : ℝ) - (m : ℝ)) * θ) =
          Real.sin ((2 * ((k + 1 : ℕ) : ℝ) - 2 * (m : ℝ) - 1) * θ) -
            Real.sin ((2 * (k : ℝ) - 2 * (m : ℝ) - 1) * θ) := fun k ↦ by
      rw [show (2 * ((k + 1 : ℕ) : ℝ) - 2 * (m : ℝ) - 1) * θ =
          2 * ((k : ℝ) - (m : ℝ)) * θ + θ by push_cast; ring,
        show (2 * (k : ℝ) - 2 * (m : ℝ) - 1) * θ =
          2 * ((k : ℝ) - (m : ℝ)) * θ - θ by ring,
        Real.sin_add, Real.sin_sub]
      ring
    have hmul : 2 * Real.sin θ *
          (∑ k ∈ Finset.range (2 * m + 1), Real.cos (2 * ((k : ℝ) - (m : ℝ)) * θ)) =
        2 * Real.sin ((2 * (m : ℝ) + 1) * θ) := by
      rw [Finset.mul_sum]
      simp_rw [htele]
      rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sin ((2 * (k : ℝ) - 2 * (m : ℝ) - 1) * θ))]
      push_cast
      rw [show (2 * (2 * (m : ℝ) + 1) - 2 * (m : ℝ) - 1) * θ = (2 * (m : ℝ) + 1) * θ by ring,
        show (2 * (0 : ℝ) - 2 * (m : ℝ) - 1) * θ = -((2 * (m : ℝ) + 1) * θ) by ring, Real.sin_neg]
      ring
    rw [eq_div_iff hsinθ.ne']; linarith
  have hsplit : (∑ k ∈ Finset.range (2 * m + 1),
        (1 + 2 * lam * Real.cos (2 * ((k : ℝ) - (m : ℝ)) * θ) + lam ^ 2)) =
      (∑ _k ∈ Finset.range (2 * m + 1), (1 + lam ^ 2)) +
        2 * lam * ∑ k ∈ Finset.range (2 * m + 1), Real.cos (2 * ((k : ℝ) - (m : ℝ)) * θ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, hcos_sum]
  have htrig : Real.sin ((2 * (m : ℝ) + 1) * θ) =
      Real.sin θ + 2 * Real.cos (((m : ℝ) + 1) * θ) * Real.sin ((m : ℝ) * θ) := by
    rw [show (2 * (m : ℝ) + 1) * θ = ((m : ℝ) + 1) * θ + (m : ℝ) * θ by ring, Real.sin_add,
      show Real.sin θ = Real.sin (((m : ℝ) + 1) * θ - (m : ℝ) * θ) from
        congrArg Real.sin (by ring), Real.sin_sub]
    ring
  rw [htrig, add_div, div_self hsinθ.ne']
  dsimp only [θ]
  simp only [← mul_div_assoc]

/-- Elementary upper bound $\sum_{j = -m}^m (1 + 2\lambda \cos(2 j \pi / \alpha) + \lambda^2) \le
\alpha (1 + \lambda)^2$ for $m > 0$, $2m < \alpha < 2m + 1$, and $\lambda \in [1/2, 1]$. -/
theorem sum_Icc_one_add_two_cos_le {m : ℕ} {α lam : ℝ} (hm : 0 < m)
    (hlo : (2 * m : ℝ) < α) (hhi : α < 2 * m + 1)
    (hlam_lo : 1 / 2 ≤ lam) (hlam_hi : lam ≤ 1) :
    (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (1 + 2 * lam * Real.cos (2 * (j : ℝ) * Real.pi / α) + lam ^ 2)) ≤
      α * (1 + lam) ^ 2 := by
  rw [sum_Icc_cos_two_pi_div hm hlo hhi lam]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα0 : 0 < α := by linarith
  have hsin_d : 0 < Real.sin (Real.pi / α) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hα0)
      (by rw [div_lt_iff₀ hα0]; nlinarith [Real.pi_pos])
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · simp only [Nat.cast_one] at hlo hhi ⊢
    rw [show 1 + 2 * Real.cos ((1 + 1) * Real.pi / α) *
          Real.sin (1 * Real.pi / α) / Real.sin (Real.pi / α) =
        1 + 2 * Real.cos (2 * Real.pi / α) by
      rw [one_mul, mul_div_cancel_right₀ _ hsin_d.ne']; norm_num]
    have hcos_lt : Real.cos (2 * Real.pi / α) < -1 / 2 := by
      rw [show (-1 : ℝ) / 2 = Real.cos (2 * Real.pi / 3) by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; ring]
      refine Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by rw [div_le_iff₀ hα0]; nlinarith [Real.pi_pos]⟩ ?_
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hα0]; nlinarith [Real.pi_pos]
    nlinarith
  · have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hsin_m : 0 < Real.sin ((m : ℝ) * Real.pi / α) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (by positivity) Real.pi_pos) hα0)
        (by rw [div_lt_iff₀ hα0]; nlinarith [Real.pi_pos])
    have hcos_neg : Real.cos (((m : ℝ) + 1) * Real.pi / α) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt
        (by rw [lt_div_iff₀ hα0]; nlinarith [Real.pi_pos])
        (by rw [div_lt_iff₀ hα0]; nlinarith [Real.pi_pos])
    have hfrac_neg : 2 * Real.cos (((m : ℝ) + 1) * Real.pi / α) *
        Real.sin ((m : ℝ) * Real.pi / α) / Real.sin (Real.pi / α) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hsin_m) hsin_d
    have h2 : (2 * (m : ℝ) + 1) * (1 + lam ^ 2) + 2 * lam ≤ 2 * (m : ℝ) * (1 + lam) ^ 2 := by
      nlinarith
    have h3 : 2 * (m : ℝ) * (1 + lam) ^ 2 < α * (1 + lam) ^ 2 :=
      mul_lt_mul_of_pos_right hlo (by positivity)
    nlinarith

/-- For $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even,
$\sin\bigl(\frac{\lfloor \alpha \rfloor + 1}{\alpha}\pi\bigr) /
\sin\bigl(\frac{\alpha + 1}{\alpha}\pi\bigr) < 1$. -/
theorem sin_evenFloor_div_sin_lt_one {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) :
    Real.sin (((⌊α⌋ + 1 : ℝ) / α) * Real.pi) /
        Real.sin (((α + 1) / α) * Real.pi) < 1 := by
  obtain ⟨m, _, hlo, hhi⟩ := evenFloorCond_iff.mp ⟨hα, hnotint, heven⟩
  have hα0 : 0 < α := by linarith
  rw [show (⌊α⌋ : ℝ) = 2 * (m : ℝ) by
    rw [intFloor_eq_two_mul_of_bounds hlo hhi]; push_cast; ring]
  set u₁ : ℝ := (2 * (m : ℝ) + 1 - α) / α * Real.pi
  set u₂ : ℝ := Real.pi / α
  have hu₁_pos : 0 < u₁ := mul_pos (div_pos (by linarith) hα0) Real.pi_pos
  have hu₁_lt : u₁ < u₂ := by
    dsimp only [u₁, u₂]; rw [mul_comm, ← mul_div_assoc, div_lt_div_iff_of_pos_right hα0]
    nlinarith [Real.pi_pos]
  have hu₂_le : u₂ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hα.le
  have hsin_lt : Real.sin u₁ < Real.sin u₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hu₂_le hu₁_lt
  have hsin_u₂_pos : 0 < Real.sin u₂ :=
    Real.sin_pos_of_pos_of_lt_pi (hu₁_pos.trans hu₁_lt) (by linarith [Real.pi_pos])
  rw [show ((2 * (m : ℝ) + 1) / α) * Real.pi = u₁ + Real.pi by
      dsimp only [u₁]; field_simp [hα0.ne']; ring, Real.sin_add_pi,
    show ((α + 1) / α) * Real.pi = u₂ + Real.pi by
      dsimp only [u₂]; field_simp [hα0.ne']; ring, Real.sin_add_pi,
    neg_div_neg_eq, div_lt_one hsin_u₂_pos]
  exact hsin_lt

/-- For $\alpha > 2$ with $\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even,
$2 \lfloor \alpha / 3 \rfloor + 2 - \alpha < 0$. -/
theorem two_mul_floor_div_three_add_two_sub_lt_zero {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) :
    2 * (⌊α / 3⌋ : ℝ) + 2 - α < 0 := by
  obtain ⟨m, hm, hlo, hhi⟩ := evenFloorCond_iff.mp ⟨hα, hnotint, heven⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · norm_num at hlo hhi
    have hfl : ⌊α / 3⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl, Int.cast_zero]
    linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with rfl | hm3
    · norm_num at hlo hhi
      have hfl : ⌊α / 3⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hfl, Int.cast_one]
      linarith
    · have hm3_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith [Int.floor_le (α / 3)]

/-- Negativity of the small-$\lambda$ linear coefficient
$2 \lfloor \alpha / 3 \rfloor + 1 - \alpha + \sin\bigl(\frac{\lfloor \alpha \rfloor + 1}{\alpha}
\pi\bigr) / \sin\bigl(\frac{\alpha + 1}{\alpha}\pi\bigr)$ for $\alpha > 2$ with
$\alpha \notin \mathbb{N}$ and $\lfloor \alpha \rfloor_+$ even. -/
theorem evenFloor_linearCoeff_lt_zero {α : ℝ} (hα : 2 < α)
    (hnotint : ∀ n : ℕ, α ≠ n) (heven : Even ⌊α⌋₊) :
    2 * (⌊α / 3⌋ : ℝ) + 1 - α +
        Real.sin (((⌊α⌋ + 1 : ℝ) / α) * Real.pi) /
          Real.sin (((α + 1) / α) * Real.pi) < 0 := by
  linarith [two_mul_floor_div_three_add_two_sub_lt_zero hα hnotint heven,
    sin_evenFloor_div_sin_lt_one hα hnotint heven]

/-- For $\alpha > 0$, $\lambda < 1/2$, and $\alpha / 3 < j \le \alpha / 2$,
$\cos(2 j \pi / \alpha) + \lambda < 0$. -/
theorem cos_two_pi_mul_div_add_lt_zero {α lam j : ℝ} (hα : 0 < α) (hlam : lam < 1 / 2)
    (hhi : j ≤ α / 2) (hlo : α / 3 < j) :
    Real.cos (2 * j * Real.pi / α) + lam < 0 := by
  have hcos_lt : Real.cos (2 * j * Real.pi / α) < -1 / 2 := by
    rw [show (-1 : ℝ) / 2 = Real.cos (2 * Real.pi / 3) by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring]
    refine Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) hα.le,
        by rw [div_le_iff₀ hα]; nlinarith [Real.pi_pos]⟩ ?_
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hα]; nlinarith [Real.pi_pos]
  linarith

end Papers.arxiv_2111_02747
