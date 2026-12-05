module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Michael Penrod, Scott
   Rodney, "Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting",
   arXiv:2108.09514v1, https://arxiv.org/abs/2108.09514. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative Continuity Bounds for the Vector `p`-Laplace Nonlinearity

This module proves quantitative continuity bounds for the vector `p`-Laplace nonlinearity
`J_p(ξ) = ‖ξ‖ ^ (p - 2) • ξ` (`TauCeti.PDE.pLaplaceVec`) on a real inner product space `E`,
covering both the superquadratic regime `2 ≤ p` and the subquadratic regime `1 < p ≤ 2`:

- `norm_pLaplaceVec_sub_le_of_two_le`: for `2 ≤ p`,
  `‖J_p(r) - J_p(s)‖ ≤ (p - 1) * (‖r‖ + ‖s‖) ^ (p - 2) * ‖r - s‖`.
- `norm_pLaplaceVec_sub_le_of_le_two`: for `1 < p ≤ 2`,
  `‖J_p(r) - J_p(s)‖ ≤ 4 * ‖r - s‖ ^ (p - 1)`.

## Source correspondence

- `main.tex` (`arXiv:2108.09514v1`):
  - Section 4 (`\label{section:PC->N}`, `main.tex:1525` and `main.tex:1590`): pointwise
    continuity estimates for `|r|^{p-2} r - |s|^{p-2} s` cited from Lindqvist (2006) and
    Biegert (2010).

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2108_09514

section PLaplacianContinuity

private lemma hasDerivAt_reg_pLaplace_pairing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p ε : ℝ) (r s w : E) (t : ℝ)
    (hpos : 0 < ‖s + t • (r - s)‖ ^ 2 + ε) :
    HasDerivAt
      (fun u : ℝ ↦ (‖s + u • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪s + u • (r - s), w⟫_ℝ)
      ((‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪r - s, w⟫_ℝ +
        (p - 2) * (‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) *
          ⟪s + t • (r - s), r - s⟫_ℝ * ⟪s + t • (r - s), w⟫_ℝ) t := by
  let δ := r - s
  let γ : ℝ → E := fun u ↦ s + u • δ
  have hγ : HasDerivAt γ δ t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const δ).const_add s
  have hsq : HasDerivAt (fun u : ℝ ↦ ‖γ u‖ ^ 2 + ε) (2 * ⟪γ t, δ⟫_ℝ) t := by
    simpa [Function.comp_def, smul_eq_mul] using
      ((hasStrictFDerivAt_norm_sq (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).add_const ε
  have hrpow : HasDerivAt (fun u : ℝ ↦ (‖γ u‖ ^ 2 + ε) ^ ((p - 2) / 2))
      ((p - 2) * (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪γ t, δ⟫_ℝ) t :=
    (hsq.rpow_const (p := (p - 2) / 2) (Or.inl hpos.ne')).congr_deriv (by ring)
  have hlin : HasDerivAt (fun u : ℝ ↦ ⟪γ u, w⟫_ℝ) ⟪δ, w⟫_ℝ t :=
    (hγ.inner ℝ (hasDerivAt_const t w)).congr_deriv (by simp)
  exact (hrpow.mul hlin).congr_deriv (by ring)

private lemma abs_reg_pLaplace_deriv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p ε : ℝ) (r s w : E) (hw : ‖w‖ = 1) (t : ℝ)
    (hpos : 0 < ‖s + t • (r - s)‖ ^ 2 + ε) (hε : 0 ≤ ε) :
    |(‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪r - s, w⟫_ℝ +
      (p - 2) * (‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) *
        ⟪s + t • (r - s), r - s⟫_ℝ * ⟪s + t • (r - s), w⟫_ℝ| ≤
      (1 + |p - 2|) * (‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖r - s‖ := by
  set γt := s + t • (r - s)
  set δ := r - s
  set base := ‖γt‖ ^ 2 + ε
  have hbase_nn : 0 ≤ base := hpos.le
  have hcs1 : |⟪δ, w⟫_ℝ| ≤ ‖δ‖ := by
    simpa [hw] using abs_real_inner_le_norm δ w
  have hcs2 : |⟪γt, δ⟫_ℝ * ⟪γt, w⟫_ℝ| ≤ base * ‖δ‖ := by
    rw [abs_mul]
    have h1 := abs_real_inner_le_norm γt δ
    have h2 : |⟪γt, w⟫_ℝ| ≤ ‖γt‖ := by
      simpa [hw] using abs_real_inner_le_norm γt w
    calc |⟪γt, δ⟫_ℝ| * |⟪γt, w⟫_ℝ|
        ≤ (‖γt‖ * ‖δ‖) * ‖γt‖ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = ‖γt‖ ^ 2 * ‖δ‖ := by ring
      _ ≤ base * ‖δ‖ := by
          have : ‖γt‖ ^ 2 ≤ base := le_add_of_nonneg_right hε
          gcongr
  have hrpow_comb : base ^ ((p - 2) / 2 - 1) * base = base ^ ((p - 2) / 2) := by
    rw [← Real.rpow_add_one hpos.ne' ((p - 2) / 2 - 1)]
    congr 1; ring
  have hterm1 : |base ^ ((p - 2) / 2) * ⟪δ, w⟫_ℝ| ≤ base ^ ((p - 2) / 2) * ‖δ‖ := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hbase_nn _)]
    gcongr
  have hterm2 : |(p - 2) * base ^ ((p - 2) / 2 - 1) * ⟪γt, δ⟫_ℝ * ⟪γt, w⟫_ℝ| ≤
      |p - 2| * base ^ ((p - 2) / 2) * ‖δ‖ := by
    have hassoc : (p - 2) * base ^ ((p - 2) / 2 - 1) * ⟪γt, δ⟫_ℝ * ⟪γt, w⟫_ℝ =
        (p - 2) * base ^ ((p - 2) / 2 - 1) * (⟪γt, δ⟫_ℝ * ⟪γt, w⟫_ℝ) := by ring
    rw [hassoc, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hbase_nn _)]
    calc |p - 2| * base ^ ((p - 2) / 2 - 1) * |⟪γt, δ⟫_ℝ * ⟪γt, w⟫_ℝ|
        ≤ |p - 2| * base ^ ((p - 2) / 2 - 1) * (base * ‖δ‖) := by gcongr
      _ = |p - 2| * (base ^ ((p - 2) / 2 - 1) * base) * ‖δ‖ := by ring
      _ = |p - 2| * base ^ ((p - 2) / 2) * ‖δ‖ := by rw [hrpow_comb]
  calc |base ^ ((p - 2) / 2) * ⟪δ, w⟫_ℝ +
          (p - 2) * base ^ ((p - 2) / 2 - 1) * ⟪γt, δ⟫_ℝ * ⟪γt, w⟫_ℝ|
      ≤ |base ^ ((p - 2) / 2) * ⟪δ, w⟫_ℝ| +
          |(p - 2) * base ^ ((p - 2) / 2 - 1) * ⟪γt, δ⟫_ℝ * ⟪γt, w⟫_ℝ| := abs_add_le _ _
    _ ≤ base ^ ((p - 2) / 2) * ‖δ‖ + |p - 2| * base ^ ((p - 2) / 2) * ‖δ‖ :=
          add_le_add hterm1 hterm2
    _ = (1 + |p - 2|) * base ^ ((p - 2) / 2) * ‖δ‖ := by ring

private lemma norm_seg_le_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r s : E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖s + t • (r - s)‖ ≤ ‖r‖ + ‖s‖ := by
  have heq : s + t • (r - s) = (1 - t) • s + t • r := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  calc ‖(1 - t) • s + t • r‖
      ≤ ‖(1 - t) • s‖ + ‖t • r‖ := norm_add_le _ _
    _ = (1 - t) * ‖s‖ + t * ‖r‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          Real.norm_of_nonneg ht0]
    _ ≤ 1 * ‖s‖ + 1 * ‖r‖ := by gcongr; linarith
    _ = ‖r‖ + ‖s‖ := by ring

private lemma tendsto_reg_pLaplace_pairing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 < p) (x w : E) :
    Tendsto (fun ε : ℝ ↦ (‖x‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪x, w⟫_ℝ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ⟪TauCeti.PDE.pLaplaceVec p x, w⟫_ℝ) := by
  have hpow_pos : 0 < (p - 2) / 2 := div_pos (sub_pos.mpr hp) zero_lt_two
  have hcont : Continuous (fun ε : ℝ ↦ (‖x‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪x, w⟫_ℝ) :=
    ((continuous_const.add continuous_id).rpow_const
      (fun _ ↦ Or.inr hpow_pos.le)).mul continuous_const
  have h0 : ((‖x‖ ^ 2 + (0 : ℝ)) ^ ((p - 2) / 2) * ⟪x, w⟫_ℝ) =
      ⟪TauCeti.PDE.pLaplaceVec p x, w⟫_ℝ := by
    rw [add_zero, TauCeti.PDE.pLaplaceVec_def, real_inner_smul_left]
    congr 1
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
    congr 1; push_cast; ring
  exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **Superquadratic local Lipschitz bound for `p`-Laplacian (`2 ≤ p`)**:
for every `2 ≤ p` and `r, s : E` in a real inner product space,
`‖J_p(r) - J_p(s)‖ ≤ (p - 1) * (‖r‖ + ‖s‖) ^ (p - 2) * ‖r - s‖`. -/
theorem norm_pLaplaceVec_sub_le_of_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) (r s : E) :
    ‖TauCeti.PDE.pLaplaceVec p r - TauCeti.PDE.pLaplaceVec p s‖ ≤
      (p - 1) * (‖r‖ + ‖s‖) ^ (p - 2) * ‖r - s‖ := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp only [TauCeti.PDE.pLaplaceVec_two, sub_self, Real.rpow_zero, mul_one]
    norm_num
  · set d := TauCeti.PDE.pLaplaceVec p r - TauCeti.PDE.pLaplaceVec p s
    rcases eq_or_ne d 0 with hd0 | hdne
    · rw [hd0, norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
        (norm_nonneg _)
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hdne
      let w : E := ‖d‖⁻¹ • d
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
          inv_mul_cancel₀ hd_pos.ne']
      have hdw : ⟪d, w⟫_ℝ = ‖d‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hd_pos.ne', one_mul]
      have h_eps : ∀ ε : ℝ, 0 < ε →
          |(‖r‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪r, w⟫_ℝ -
            (‖s‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪s, w⟫_ℝ| ≤
            (p - 1) * ((‖r‖ + ‖s‖) ^ 2 + ε) ^ ((p - 2) / 2) * ‖r - s‖ := by
        intro ε hε
        let g : ℝ → ℝ := fun u ↦
          (‖s + u • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪s + u • (r - s), w⟫_ℝ
        let g' : ℝ → ℝ := fun u ↦
          (‖s + u • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪r - s, w⟫_ℝ +
          (p - 2) * (‖s + u • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) *
            ⟪s + u • (r - s), r - s⟫_ℝ * ⟪s + u • (r - s), w⟫_ℝ
        have hderiv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦
          hasDerivAt_reg_pLaplace_pairing p ε r s w u (by positivity)
        obtain ⟨t, ⟨ht0, ht1⟩, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
          (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt) (fun u _ ↦ hderiv u)
        rw [sub_zero, div_one] at hslope
        have hg1 : g 1 = (‖r‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪r, w⟫_ℝ := by
          dsimp only [g]
          rw [one_smul, add_sub_cancel]
        have hg0 : g 0 = (‖s‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪s, w⟫_ℝ := by
          dsimp only [g]
          rw [zero_smul, add_zero]
        rw [← hg1, ← hg0, ← hslope]
        have h1 : |g' t| ≤ (1 + |p - 2|) * (‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖r - s‖ :=
          abs_reg_pLaplace_deriv_le p ε r s w hw t (by positivity) hε.le
        have hp_abs : 1 + |p - 2| = p - 1 := by
          rw [abs_of_pos (sub_pos.mpr hp2)]
          ring
        have hseg := norm_seg_le_add r s ht0.le ht1.le
        have hbase_le : ‖s + t • (r - s)‖ ^ 2 + ε ≤ (‖r‖ + ‖s‖) ^ 2 + ε := by
          gcongr
        have hrpow_le : (‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) ≤
            ((‖r‖ + ‖s‖) ^ 2 + ε) ^ ((p - 2) / 2) :=
          Real.rpow_le_rpow (by positivity) hbase_le (by linarith)
        calc |g' t|
            ≤ (1 + |p - 2|) * (‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖r - s‖ := h1
          _ = (p - 1) * (‖s + t • (r - s)‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖r - s‖ := by rw [hp_abs]
          _ ≤ (p - 1) * ((‖r‖ + ‖s‖) ^ 2 + ε) ^ ((p - 2) / 2) * ‖r - s‖ := by
              gcongr; linarith
      have hlim_lhs : Tendsto
          (fun ε : ℝ ↦ |(‖r‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪r, w⟫_ℝ -
            (‖s‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪s, w⟫_ℝ|)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ‖d‖) := by
        have hsub :=
          (tendsto_reg_pLaplace_pairing hp2 r w).sub (tendsto_reg_pLaplace_pairing hp2 s w)
        rw [← inner_sub_left] at hsub
        have habs := hsub.norm
        rwa [Real.norm_eq_abs, hdw, abs_of_pos hd_pos] at habs
      have hlim_rhs : Tendsto
          (fun ε : ℝ ↦ (p - 1) * ((‖r‖ + ‖s‖) ^ 2 + ε) ^ ((p - 2) / 2) * ‖r - s‖)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((p - 1) * (‖r‖ + ‖s‖) ^ (p - 2) * ‖r - s‖)) := by
        have hpow_pos : 0 < (p - 2) / 2 := div_pos (sub_pos.mpr hp2) zero_lt_two
        have hcont : Continuous
            (fun ε : ℝ ↦ (p - 1) * ((‖r‖ + ‖s‖) ^ 2 + ε) ^ ((p - 2) / 2) * ‖r - s‖) :=
          (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
            (fun _ ↦ Or.inr hpow_pos.le))).mul continuous_const
        have h0 : (p - 1) * ((‖r‖ + ‖s‖) ^ 2 + (0 : ℝ)) ^ ((p - 2) / 2) * ‖r - s‖ =
            (p - 1) * (‖r‖ + ‖s‖) ^ (p - 2) * ‖r - s‖ := by
          rw [add_zero, ← Real.rpow_natCast (‖r‖ + ‖s‖) 2, ← Real.rpow_mul (by positivity)]
          push_cast; congr 1; ring
        exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)

/-- **Subquadratic Hölder continuity bound for `p`-Laplacian (`1 < p ≤ 2`)**:
for every `1 < p ≤ 2` and `r, s : E` in a real inner product space,
`‖J_p(r) - J_p(s)‖ ≤ 4 * ‖r - s‖ ^ (p - 1)`. -/
theorem norm_pLaplaceVec_sub_le_of_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (r s : E) :
    ‖TauCeti.PDE.pLaplaceVec p r - TauCeti.PDE.pLaplaceVec p s‖ ≤
      4 * ‖r - s‖ ^ (p - 1) := by
  have hp_sub1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hp_sub1_le1 : p - 1 ≤ 1 := by linarith
  rcases eq_or_ne r s with rfl | hrs
  · simp [Real.zero_rpow hp_sub1_pos.ne']
  · have hδ_pos : 0 < ‖r - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrs)
    rcases le_or_gt (max ‖r‖ ‖s‖) (2 * ‖r - s‖) with hsmall | hlarge
    · have hr_le : ‖r‖ ≤ 2 * ‖r - s‖ := (le_max_left _ _).trans hsmall
      have hs_le : ‖s‖ ≤ 2 * ‖r - s‖ := (le_max_right _ _).trans hsmall
      have h2pow : (2 : ℝ) ^ (p - 1) ≤ 2 := by
        calc (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hp_sub1_le1
          _ = 2 := Real.rpow_one 2
      have hr_pow : ‖r‖ ^ (p - 1) ≤ 2 * ‖r - s‖ ^ (p - 1) := by
        calc ‖r‖ ^ (p - 1)
            ≤ (2 * ‖r - s‖) ^ (p - 1) :=
              Real.rpow_le_rpow (norm_nonneg r) hr_le hp_sub1_pos.le
          _ = (2 : ℝ) ^ (p - 1) * ‖r - s‖ ^ (p - 1) :=
              Real.mul_rpow zero_le_two hδ_pos.le
          _ ≤ 2 * ‖r - s‖ ^ (p - 1) := by gcongr
      have hs_pow : ‖s‖ ^ (p - 1) ≤ 2 * ‖r - s‖ ^ (p - 1) := by
        calc ‖s‖ ^ (p - 1)
            ≤ (2 * ‖r - s‖) ^ (p - 1) :=
              Real.rpow_le_rpow (norm_nonneg s) hs_le hp_sub1_pos.le
          _ = (2 : ℝ) ^ (p - 1) * ‖r - s‖ ^ (p - 1) :=
              Real.mul_rpow zero_le_two hδ_pos.le
          _ ≤ 2 * ‖r - s‖ ^ (p - 1) := by gcongr
      calc ‖TauCeti.PDE.pLaplaceVec p r - TauCeti.PDE.pLaplaceVec p s‖
          ≤ ‖TauCeti.PDE.pLaplaceVec p r‖ + ‖TauCeti.PDE.pLaplaceVec p s‖ := norm_sub_le _ _
        _ = ‖r‖ ^ (p - 1) + ‖s‖ ^ (p - 1) := by
            rw [TauCeti.PDE.norm_pLaplaceVec hp1, TauCeti.PDE.norm_pLaplaceVec hp1]
        _ ≤ 2 * ‖r - s‖ ^ (p - 1) + 2 * ‖r - s‖ ^ (p - 1) := add_le_add hr_pow hs_pow
        _ = 4 * ‖r - s‖ ^ (p - 1) := by ring
    · set d := TauCeti.PDE.pLaplaceVec p r - TauCeti.PDE.pLaplaceVec p s
      rcases eq_or_ne d 0 with hd0 | hdne
      · rw [hd0, norm_zero]
        positivity
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hdne
        let w : E := ‖d‖⁻¹ • d
        have hw : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
            inv_mul_cancel₀ hd_pos.ne']
        have hdw : ⟪d, w⟫_ℝ = ‖d‖ := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hd_pos.ne', one_mul]
        have hseg_lower : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖r - s‖ ≤ ‖s + t • (r - s)‖ := by
          intro t ht0 ht1
          rcases le_total ‖r‖ ‖s‖ with hle | hge
          · rw [max_eq_right hle] at hlarge
            have heq : s = (s + t • (r - s)) - t • (r - s) := by abel
            have htri : ‖s‖ ≤ ‖s + t • (r - s)‖ + ‖t • (r - s)‖ := by
              calc ‖s‖ = ‖(s + t • (r - s)) - t • (r - s)‖ := congrArg norm heq
                _ ≤ ‖s + t • (r - s)‖ + ‖t • (r - s)‖ := norm_sub_le _ _
            rw [norm_smul, Real.norm_of_nonneg ht0] at htri
            have ht_le : t * ‖r - s‖ ≤ 1 * ‖r - s‖ := by gcongr
            linarith
          · rw [max_eq_left hge] at hlarge
            have heq : r = (s + t • (r - s)) + (1 - t) • (r - s) := by
              rw [sub_smul, one_smul]; abel
            have htri : ‖r‖ ≤ ‖s + t • (r - s)‖ + ‖(1 - t) • (r - s)‖ := by
              calc ‖r‖ = ‖(s + t • (r - s)) + (1 - t) • (r - s)‖ := congrArg norm heq
                _ ≤ ‖s + t • (r - s)‖ + ‖(1 - t) • (r - s)‖ := norm_add_le _ _
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)] at htri
            have ht_le : (1 - t) * ‖r - s‖ ≤ 1 * ‖r - s‖ := by gcongr; linarith
            linarith
        let g : ℝ → ℝ := fun u ↦
          (‖s + u • (r - s)‖ ^ 2 + 0) ^ ((p - 2) / 2) * ⟪s + u • (r - s), w⟫_ℝ
        let g' : ℝ → ℝ := fun u ↦
          (‖s + u • (r - s)‖ ^ 2 + 0) ^ ((p - 2) / 2) * ⟪r - s, w⟫_ℝ +
          (p - 2) * (‖s + u • (r - s)‖ ^ 2 + 0) ^ ((p - 2) / 2 - 1) *
            ⟪s + u • (r - s), r - s⟫_ℝ * ⟪s + u • (r - s), w⟫_ℝ
        have hpos_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ‖s + u • (r - s)‖ ^ 2 + 0 := by
          intro u hu
          have hge := hseg_lower u hu.1 hu.2
          have : 0 < ‖s + u • (r - s)‖ := hδ_pos.trans_le hge
          positivity
        have hcontOn : ContinuousOn g (Set.Icc 0 1) := by
          intro u hu
          exact (hasDerivAt_reg_pLaplace_pairing p 0 r s w u
            (hpos_Icc u hu)).continuousAt.continuousWithinAt
        have hderivOn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' u) u := fun u hu ↦
          hasDerivAt_reg_pLaplace_pairing p 0 r s w u
            (hpos_Icc u (Set.Ioo_subset_Icc_self hu))
        obtain ⟨t, ⟨ht0, ht1⟩, hslope⟩ :=
          exists_hasDerivAt_eq_slope g g' zero_lt_one hcontOn hderivOn
        rw [sub_zero, div_one] at hslope
        have hg1 : g 1 = ⟪TauCeti.PDE.pLaplaceVec p r, w⟫_ℝ := by
          dsimp only [g]
          rw [one_smul, add_sub_cancel, add_zero, TauCeti.PDE.pLaplaceVec_def,
            real_inner_smul_left]
          congr 1
          rw [← Real.rpow_natCast ‖r‖ 2, ← Real.rpow_mul (norm_nonneg r)]
          congr 1; push_cast; ring
        have hg0 : g 0 = ⟪TauCeti.PDE.pLaplaceVec p s, w⟫_ℝ := by
          dsimp only [g]
          rw [zero_smul, add_zero, add_zero, TauCeti.PDE.pLaplaceVec_def,
            real_inner_smul_left]
          congr 1
          rw [← Real.rpow_natCast ‖s‖ 2, ← Real.rpow_mul (norm_nonneg s)]
          congr 1; push_cast; ring
        have hgd : g 1 - g 0 = ‖d‖ := by
          rw [hg1, hg0, ← inner_sub_left, hdw]
        have h1 : |g' t| ≤ (1 + |p - 2|) * (‖s + t • (r - s)‖ ^ 2 + 0) ^ ((p - 2) / 2) * ‖r - s‖ :=
          abs_reg_pLaplace_deriv_le p 0 r s w hw t
            (hpos_Icc t (Set.Ioo_subset_Icc_self ⟨ht0, ht1⟩)) le_rfl
        have hp_abs : 1 + |p - 2| ≤ 2 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hp2)]
          linarith
        have ht_ge := hseg_lower t ht0.le ht1.le
        have hbase_eq : (‖s + t • (r - s)‖ ^ 2 + 0) ^ ((p - 2) / 2) =
            ‖s + t • (r - s)‖ ^ (p - 2) := by
          rw [add_zero, ← Real.rpow_natCast ‖s + t • (r - s)‖ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; push_cast; ring
        have hrpow_le : ‖s + t • (r - s)‖ ^ (p - 2) ≤ ‖r - s‖ ^ (p - 2) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos ht_ge (sub_nonpos.mpr hp2)
        have hpow_comb : ‖r - s‖ ^ (p - 2) * ‖r - s‖ = ‖r - s‖ ^ (p - 1) := by
          rw [← Real.rpow_add_one hδ_pos.ne' (p - 2)]
          congr 1; ring
        calc ‖d‖ = |g 1 - g 0| := by rw [hgd, abs_of_pos hd_pos]
          _ = |g' t| := by rw [← hslope]
          _ ≤ (1 + |p - 2|) * (‖s + t • (r - s)‖ ^ 2 + 0) ^ ((p - 2) / 2) * ‖r - s‖ := h1
          _ = (1 + |p - 2|) * ‖s + t • (r - s)‖ ^ (p - 2) * ‖r - s‖ := by rw [hbase_eq]
          _ ≤ 2 * ‖r - s‖ ^ (p - 2) * ‖r - s‖ := by gcongr
          _ = 2 * (‖r - s‖ ^ (p - 2) * ‖r - s‖) := by ring
          _ = 2 * ‖r - s‖ ^ (p - 1) := by rw [hpow_comb]
          _ ≤ 4 * ‖r - s‖ ^ (p - 1) := by gcongr; norm_num

end PLaplacianContinuity

end Papers.arxiv_2108_09514
