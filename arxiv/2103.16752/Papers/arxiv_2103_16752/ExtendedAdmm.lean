module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.Convergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extension of ADMM-LQP for Composite Convex Optimization (`arXiv:2103.16752` §4)

Formalizes the linearized proximal extension `eADMM-LQP` for multi-block separable convex
optimization with a smooth-plus-nonsmooth block `g(y) + h(y)`, including the Lipschitz-gradient
descent inequality, proximal subproblem equivalence, extended metric operators, and prediction
and variational descent/contraction inequalities.

## Main declarations

- `lipschitz_grad_descent`, `smooth_convex_linearized_bound`: quadratic upper bound from
  Lipschitz-continuous gradient.
- `eadmm_y_subproblem_prox_equiv`: equivalence between the linearized `D`-proximal `y`-subproblem
  and the standard proximal mapping `\mathrm{prox}_{h,\sigma}(y_c^k)`.
- `EAdmmLqpIterates`, `extOpN`, `extOpQ`, `extOpH`, `extOpG`: iterate sequence and block
  metric operators for `eADMM-LQP`.
- `eadmm_prediction_step_vi`, `eadmm_descent_ineq`, `eadmm_contraction_ineq`: prediction step,
  variational descent, and contraction inequalities (`Theorem 7`).

## Source correspondence

- `main.tex` Section 4 (`\label{Sec4-1j}`, `Theorem 7`).

## Formalization notes

- Equation (49) in `main.tex` line 1154 writes `\|g(y)-g(\bar{y})\| \le L_g\|y-\bar{y}\|` instead
  of `\|\nabla g(y)-\nabla g(\bar{y})\| \le L_g\|y-\bar{y}\|` before deducing the Taylor quadratic
  upper bound.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix
open Filter Topology

public section

private lemma inner_toEuclideanLin_transpose_ext {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin Mᵀ y) = inner ℝ (Matrix.toEuclideanLin M x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma toEuclideanLin_mul_apply_ext {n k d : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin k) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i
  change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma inner_symm_matrix_comm {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (Matrix.toEuclideanLin D v) = inner ℝ v (Matrix.toEuclideanLin D u) := by
  conv_lhs => rw [← hD.eq]
  rw [inner_toEuclideanLin_transpose_ext, real_inner_comm]

/-- Quadratic upper bound for a differentiable function with `L`-Lipschitz gradient. -/
theorem lipschitz_grad_descent {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ L * ‖y - yBar‖)
    (y yBar : EuclideanSpace ℝ (Fin d)) :
    g y ≤ g yBar + inner ℝ (gradG yBar) (y - yBar) + (L / 2) * ‖y - yBar‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := y - yBar
  let φ : ℝ → ℝ := fun t ↦ g (yBar + t • v)
  let φ' : ℝ → ℝ := fun t ↦ inner ℝ (gradG (yBar + t • v)) v
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    rw [hasDerivAt_iff_tendsto]
    by_cases hv0 : v = 0
    · simp [hv0, φ, φ']
    · have hline_cont : Continuous (fun s : ℝ ↦ yBar + s • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hg_lim := (hasGradientAt_iff_tendsto.mp (hgrad (yBar + t • v))).comp
        (hline_cont.tendsto t)
      have hmul_lim : Filter.Tendsto
          (fun s : ℝ ↦ ‖v‖ * (‖(yBar + s • v) - (yBar + t • v)‖⁻¹ *
            ‖g (yBar + s • v) - g (yBar + t • v) -
              inner ℝ (gradG (yBar + t • v)) ((yBar + s • v) - (yBar + t • v))‖))
          (nhds t) (nhds 0) := by
        simpa using tendsto_const_nhds.mul hg_lim
      refine hmul_lim.congr fun s ↦ ?_
      have hdiff : (yBar + s • v) - (yBar + t • v) = (s - t) • v := by module
      rw [hdiff, inner_smul_right, norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
      dsimp only [φ, φ']
      by_cases hst : ‖s - t‖ = 0
      · simp [hst]
      · have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        have hlin : (s - t) • inner ℝ (gradG (yBar + t • v)) v =
            (s - t) * inner ℝ (gradG (yBar + t • v)) v := rfl
        rw [hlin]
        field_simp [hst, hv_ne]
  have hgrad_cont : Continuous gradG := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun x' hx' ↦ ?_⟩
    rw [dist_eq_norm] at hx' ⊢
    have h1 := hlip x' x
    have h2 : L * ‖x' - x‖ ≤ (L + 1) * ‖x' - x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h3 : (L + 1) * ‖x' - x‖ < ε := (lt_div_iff₀' (by linarith)).mp hx'
    linarith
  have hφ'_cont : Continuous φ' := by
    have hline_cont : Continuous (fun t : ℝ ↦ yBar + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hgrad_cont.comp hline_cont).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = g y - g yBar := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hφ'_cont.intervalIntegrable 0 1)
    have h1 : φ 1 = g y := by simp [φ, v]
    have h0 : φ 0 = g yBar := by simp [φ]
    rw [h1, h0] at h
    exact h
  have hconst_int : ∫ _t in (0 : ℝ)..1, inner ℝ (gradG yBar) v = inner ℝ (gradG yBar) v := by
    simp [intervalIntegral.integral_const]
  have hbound_pt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      φ' t - inner ℝ (gradG yBar) v ≤ (L * ‖v‖ ^ 2) * t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp [φ']
    rw [← inner_sub_left]
    have hcs := real_inner_le_norm (gradG (yBar + t • v) - gradG yBar) v
    have hlip_t : ‖gradG (yBar + t • v) - gradG yBar‖ ≤ L * (t * ‖v‖) := by
      have h1 := hlip (yBar + t • v) yBar
      have hsub : yBar + t • v - yBar = t • v := add_sub_cancel_left yBar (t • v)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
      exact h1
    have hmul : ‖gradG (yBar + t • v) - gradG yBar‖ * ‖v‖ ≤ (L * (t * ‖v‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right hlip_t (norm_nonneg v)
    have hring : (L * (t * ‖v‖)) * ‖v‖ = (L * ‖v‖ ^ 2) * t := by ring
    linarith
  have hint_sub :
      (∫ t in (0 : ℝ)..1, (φ' t - inner ℝ (gradG yBar) v)) =
      g y - g yBar - inner ℝ (gradG yBar) v := by
    rw [intervalIntegral.integral_sub (hφ'_cont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), hftc, hconst_int]
  have hint_mono :
      (∫ t in (0 : ℝ)..1, (φ' t - inner ℝ (gradG yBar) v)) ≤
      ∫ t in (0 : ℝ)..1, (L * ‖v‖ ^ 2) * t :=
    intervalIntegral.integral_mono_on zero_le_one
      ((hφ'_cont.sub continuous_const).intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      (fun t ht ↦ hbound_pt t (by rwa [Set.uIcc_of_le zero_le_one]))
  have hint_rhs : (∫ t in (0 : ℝ)..1, (L * ‖v‖ ^ 2) * t) = (L / 2) * ‖v‖ ^ 2 := by
    let c : ℝ := L * ‖v‖ ^ 2
    have hF : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2) (c * t) t := fun t ↦ by
      rw [hasDerivAt_iff_tendsto]
      have hlim : Filter.Tendsto (fun s : ℝ ↦ |c / 2| * ‖s - t‖) (nhds t) (nhds 0) := by
        have hc_norm : Continuous (fun s : ℝ ↦ ‖s - t‖) :=
          (continuous_id.sub continuous_const).norm
        simpa using tendsto_const_nhds.mul (hc_norm.tendsto t)
      refine squeeze_zero (fun _ ↦ by positivity) (fun s ↦ ?_) hlim
      have hid : (c / 2) * s ^ 2 - (c / 2) * t ^ 2 - (s - t) • (c * t) =
          (c / 2) * (s - t) ^ 2 := by
        simp only [smul_eq_mul]; ring
      rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
      by_cases hst : |s - t| = 0
      · simp [hst]
      · exact le_of_eq (by field_simp [hst])
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    dsimp only [c] at h
    linarith
  dsimp only [v] at hint_sub hint_rhs
  linarith

/-- Combined convexity and gradient-Lipschitz linearization bound. -/
theorem smooth_convex_linearized_bound {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ConvexOn ℝ Set.univ g)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ L * ‖y - yBar‖)
    (y yk yTilde : EuclideanSpace ℝ (Fin d)) :
    g yTilde ≤ g y + inner ℝ (gradG yk) (yTilde - y) + (L / 2) * ‖yTilde - yk‖ ^ 2 := by
  have hdesc := lipschitz_grad_descent hgrad hL hlip yTilde yk
  have hconv_grad : g yk + inner ℝ (gradG yk) (y - yk) ≤ g y := by
    by_cases hy0 : y = yk
    · subst hy0; simp
    · let d0 : EuclideanSpace ℝ (Fin d) := y - yk
      have hd0_ne : d0 ≠ 0 := sub_ne_zero.mpr hy0
      have hd0_pos : 0 < ‖d0‖ := norm_pos_iff.mpr hd0_ne
      let tSeq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2)⁻¹
      have ht_pos : ∀ m, 0 < tSeq m := fun m ↦ by dsimp [tSeq]; positivity
      have ht_lt1 : ∀ m, tSeq m < 1 := fun m ↦ by
        dsimp [tSeq]
        exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have ht_lim : Filter.Tendsto tSeq Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
        exact tendsto_inv_atTop_zero.comp h1
      have hy_lim : Filter.Tendsto (fun m : ℕ ↦ yk + tSeq m • d0) Filter.atTop (nhds yk) := by
        simpa using tendsto_const_nhds.add (ht_lim.smul_const d0)
      have hrem_lim : Filter.Tendsto
          (fun m : ℕ ↦ (tSeq m)⁻¹ *
            (g (yk + tSeq m • d0) - g yk - inner ℝ (gradG yk) (tSeq m • d0)))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hg_lim := (hasGradientAt_iff_tendsto.mp (hgrad yk)).comp hy_lim
        have hmul_lim : Filter.Tendsto
            (fun m : ℕ ↦ ‖d0‖ * (‖(yk + tSeq m • d0) - yk‖⁻¹ *
              ‖g (yk + tSeq m • d0) - g yk - inner ℝ (gradG yk) ((yk + tSeq m • d0) - yk)‖))
            Filter.atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul hg_lim
        refine hmul_lim.congr fun m ↦ ?_
        have hsub : (yk + tSeq m • d0) - yk = tSeq m • d0 := add_sub_cancel_left yk _
        rw [hsub, norm_smul, norm_mul, Real.norm_eq_abs, abs_of_pos (ht_pos m),
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos m))]
        field_simp [ne_of_gt (ht_pos m), ne_of_gt hd0_pos]
      have hrem_le : ∀ m : ℕ,
          (tSeq m)⁻¹ * (g (yk + tSeq m • d0) - g yk - inner ℝ (gradG yk) (tSeq m • d0)) ≤
          g y - g yk - inner ℝ (gradG yk) d0 := by
        intro m
        have hcomb : (1 - tSeq m) • yk + tSeq m • y = yk + tSeq m • d0 := by
          dsimp [d0]; module
        have hc := hg.2 (Set.mem_univ yk) (Set.mem_univ y)
          (sub_nonneg.mpr (le_of_lt (ht_lt1 m))) (le_of_lt (ht_pos m)) (by ring)
        rw [hcomb] at hc
        simp only [smul_eq_mul] at hc
        have h1 : g (yk + tSeq m • d0) - g yk ≤ tSeq m * (g y - g yk) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt (ht_pos m)))
        rw [inv_mul_cancel_left₀ (ne_of_gt (ht_pos m))] at h2
        rw [inner_smul_right, mul_sub, inv_mul_cancel_left₀ (ne_of_gt (ht_pos m))]
        linarith
      have hlim_le := le_of_tendsto hrem_lim (Filter.Eventually.of_forall hrem_le)
      dsimp only [d0] at hlim_le
      linarith
  have hsplit : inner ℝ (gradG yk) (yTilde - yk) =
      inner ℝ (gradG yk) (y - yk) + inner ℝ (gradG yk) (yTilde - y) := by
    rw [← inner_add_right]
    congr 1
    abel
  linarith

/-- Proximal-operator reformulation of the linearized `y`-subproblem when
`D = \sigma I - \beta B^\top B` and `\sigma > 0` (`\label{Sec4-2j}`, lines 1172–1176). -/
theorem eadmm_y_subproblem_prox_equiv {n d : ℕ}
    (B : Matrix (Fin n) (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradGyk yk : EuclideanSpace ℝ (Fin d))
    (lamHalf resAxb : EuclideanSpace ℝ (Fin n))
    {β σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    let yc : EuclideanSpace ℝ (Fin d) :=
      yk - σ⁻¹ • (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf +
        β • Matrix.toEuclideanLin Bᵀ (resAxb + Matrix.toEuclideanLin B yk))
    (h y + inner ℝ y (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf) +
      (β / 2) * ‖resAxb + Matrix.toEuclideanLin B y‖ ^ 2 +
      (1 / 2 : ℝ) * inner ℝ (y - yk) (Matrix.toEuclideanLin D (y - yk))) -
    (h yc + inner ℝ yc (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf) +
      (β / 2) * ‖resAxb + Matrix.toEuclideanLin B yc‖ ^ 2 +
      (1 / 2 : ℝ) * inner ℝ (yc - yk) (Matrix.toEuclideanLin D (yc - yk))) =
    (h y + (σ / 2) * ‖y - yc‖ ^ 2) - (h yc + (σ / 2) * ‖yc - yc‖ ^ 2) := by
  intro D yc
  have hD_quad : ∀ u : EuclideanSpace ℝ (Fin d),
      inner ℝ (u - yk) (Matrix.toEuclideanLin D (u - yk)) =
      σ * ‖u - yk‖ ^ 2 - β * ‖Matrix.toEuclideanLin B (u - yk)‖ ^ 2 := by
    intro u
    have hD_apply : Matrix.toEuclideanLin D (u - yk) =
        σ • (u - yk) - β • Matrix.toEuclideanLin (Bᵀ * B) (u - yk) := by
      ext j
      change ((σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)) *ᵥ (u - yk).ofLp) j = _
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
      ring
    rw [hD_apply, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      toEuclideanLin_mul_apply_ext, inner_toEuclideanLin_transpose_ext,
      real_inner_self_eq_norm_sq]
  have hquad_id : ∀ u : EuclideanSpace ℝ (Fin d),
      inner ℝ u (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf) +
        (β / 2) * ‖resAxb + Matrix.toEuclideanLin B u‖ ^ 2 +
        (1 / 2 : ℝ) * inner ℝ (u - yk) (Matrix.toEuclideanLin D (u - yk)) =
      (σ / 2) * ‖u - yc‖ ^ 2 +
        (inner ℝ yc (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf) +
          (β / 2) * ‖resAxb + Matrix.toEuclideanLin B yc‖ ^ 2 +
          (1 / 2 : ℝ) * inner ℝ (yc - yk) (Matrix.toEuclideanLin D (yc - yk))) := by
    intro u
    rw [hD_quad u, hD_quad yc]
    have hB_expand : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖resAxb + Matrix.toEuclideanLin B z‖ ^ 2 =
        ‖resAxb‖ ^ 2 + 2 * inner ℝ z (Matrix.toEuclideanLin Bᵀ resAxb) +
          ‖Matrix.toEuclideanLin B z‖ ^ 2 := by
      intro z
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (Matrix.toEuclideanLin B z) resAxb, ← inner_toEuclideanLin_transpose_ext]
      ring
    have hBy_sq : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖Matrix.toEuclideanLin B (z - yk)‖ ^ 2 =
        ‖Matrix.toEuclideanLin B z‖ ^ 2 -
          2 * inner ℝ z (Matrix.toEuclideanLin Bᵀ (Matrix.toEuclideanLin B yk)) +
          ‖Matrix.toEuclideanLin B yk‖ ^ 2 := by
      intro z
      rw [map_sub,
        ← real_inner_self_eq_norm_sq (Matrix.toEuclideanLin B z - Matrix.toEuclideanLin B yk),
        inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq,
        real_inner_comm (Matrix.toEuclideanLin B z) (Matrix.toEuclideanLin B yk),
        ← inner_toEuclideanLin_transpose_ext]
      ring
    have hdiff_sq : ∀ z w : EuclideanSpace ℝ (Fin d),
        ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z w + ‖w‖ ^ 2 := by
      intro z w
      rw [← real_inner_self_eq_norm_sq (z - w), inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w z]
      ring
    have hgrad_yc :
        σ • yc = σ • yk - (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf +
          β • Matrix.toEuclideanLin Bᵀ (resAxb + Matrix.toEuclideanLin B yk)) := by
      dsimp only [yc]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ, one_smul]
    have hinner_yc : ∀ z : EuclideanSpace ℝ (Fin d),
        σ * inner ℝ z yc =
        σ * inner ℝ z yk - inner ℝ z (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf) -
          β * inner ℝ z (Matrix.toEuclideanLin Bᵀ resAxb) -
          β * inner ℝ z (Matrix.toEuclideanLin Bᵀ (Matrix.toEuclideanLin B yk)) := by
      intro z
      rw [← inner_smul_right, hgrad_yc, map_add, smul_add, inner_sub_right, inner_add_right,
        inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
      ring
    have hinner_grad : ∀ z : EuclideanSpace ℝ (Fin d),
        inner ℝ z (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf) =
        σ * inner ℝ z yk - σ * inner ℝ z yc -
          β * inner ℝ z (Matrix.toEuclideanLin Bᵀ resAxb) -
          β * inner ℝ z (Matrix.toEuclideanLin Bᵀ (Matrix.toEuclideanLin B yk)) :=
      fun z ↦ by linarith [hinner_yc z]
    have h_lin : ∀ z : EuclideanSpace ℝ (Fin d),
        inner ℝ z (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf) +
          (β / 2) * ‖resAxb + Matrix.toEuclideanLin B z‖ ^ 2 +
          (1 / 2 : ℝ) * (σ * ‖z - yk‖ ^ 2 - β * ‖Matrix.toEuclideanLin B (z - yk)‖ ^ 2) =
        (σ / 2) * ‖z‖ ^ 2 - σ * inner ℝ z yc +
          ((β / 2) * ‖resAxb‖ ^ 2 - (β / 2) * ‖Matrix.toEuclideanLin B yk‖ ^ 2 +
            (σ / 2) * ‖yk‖ ^ 2) := by
      intro z
      rw [hinner_grad z, hB_expand z, hdiff_sq z yk, hBy_sq z]
      ring
    rw [h_lin u, h_lin yc, hdiff_sq u yc, real_inner_self_eq_norm_sq yc]
    ring
  have h1 := hquad_id y
  have h2 := hquad_id yc
  simp only [sub_self, norm_zero, sq, mul_zero, zero_add] at h2 ⊢
  linarith

/-- Minimizer equivalence between the linearized `D`-proximal `y`-subproblem
and the proximal operator `\mathrm{prox}_{h,\sigma}(y_c^k)` (Section 4, lines 1172–1176). -/
theorem eadmm_y_subproblem_isMinOn_iff_prox {n d : ℕ}
    (B : Matrix (Fin n) (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradGyk yk : EuclideanSpace ℝ (Fin d))
    (lamHalf resAxb : EuclideanSpace ℝ (Fin n))
    {β σ : ℝ} (hσ : σ ≠ 0) (yStar : EuclideanSpace ℝ (Fin d)) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    let yc : EuclideanSpace ℝ (Fin d) :=
      yk - σ⁻¹ • (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf +
        β • Matrix.toEuclideanLin Bᵀ (resAxb + Matrix.toEuclideanLin B yk))
    IsMinOn (fun y ↦ h y + inner ℝ y (gradGyk - Matrix.toEuclideanLin Bᵀ lamHalf) +
      (β / 2) * ‖resAxb + Matrix.toEuclideanLin B y‖ ^ 2 +
      (1 / 2 : ℝ) * inner ℝ (y - yk) (Matrix.toEuclideanLin D (y - yk))) Set.univ yStar ↔
    IsMinOn (fun y ↦ h y + (σ / 2) * ‖y - yc‖ ^ 2) Set.univ yStar := by
  intro D yc
  have hid_y := fun y ↦
    eadmm_y_subproblem_prox_equiv (β := β) B h gradGyk yk lamHalf resAxb hσ y
  have hid_star :=
    eadmm_y_subproblem_prox_equiv (β := β) B h gradGyk yk lamHalf resAxb hσ yStar
  dsimp only at hid_y hid_star
  constructor
  · intro hmin y hy
    have hle := hmin hy
    have hy1 := hid_y y
    dsimp only [D, yc] at hle ⊢
    change _ ≤ _ at hle
    change _ ≤ _
    linarith
  · intro hmin y hy
    have hle := hmin hy
    have hy1 := hid_y y
    dsimp only [D, yc] at hle ⊢
    change _ ≤ _ at hle
    change _ ≤ _
    linarith

/-- Sequence of iterates `\mathbf{w}^k = (\mathbf{x}^k, y^k, \lambda^k)` generated by
`eADMM-LQP` (`\label{Sec4-1j}`, lines 1164–1195). -/
structure EAdmmLqpIterates {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) where
  /-- Sequence of primal-dual iterates `\mathbf{w}^k = (\mathbf{x}^k, y^k, \lambda^k)`. -/
  w : ℕ → VarW p n d m
  /-- Intermediate dual variable `\lambda^{k + 1/2}`. -/
  lamHalf : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Initial primal blocks `x_i^0 \in \mathbb{R}_{++}^{m_i}`. -/
  x0_pos : ∀ i : Fin p, (w 0).1 i ∈ posOrthant (m i)
  /-- Updated primal blocks `x_i^{k+1} \in \mathbb{R}_{++}^{m_i}`. -/
  x_succ_pos : ∀ k : ℕ, ∀ i : Fin p, (w (k + 1)).1 i ∈ posOrthant (m i)
  /-- First-order variational inequality for each `x_i^{k+1}` subproblem. -/
  x_succ_vi : ∀ k : ℕ, ∀ i : Fin p, ∀ x : EuclideanSpace ℝ (Fin (m i)),
    x ∈ nonnegOrthant (m i) →
      0 ≤ f i x - f i ((w (k + 1)).1 i) +
        inner ℝ (x - (w (k + 1)).1 i)
          (-(Matrix.toEuclideanLin (A i)ᵀ (w k).2.2) +
            β • Matrix.toEuclideanLin (A i)ᵀ
              (Matrix.toEuclideanLin (A i) ((w (k + 1)).1 i) +
                (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) ((w k).1 j)) +
                Matrix.toEuclideanLin B (w k).2.1 - b) +
            r i • lqpGrad μ ((w k).1 i) ((w (k + 1)).1 i))
  /-- First dual update
  `\lambda^{k+1/2} = \lambda^k - \alpha\beta(A\mathbf{x}^{k+1} + By^k - b)`. -/
  lamHalf_eq : ∀ k : ℕ,
    lamHalf k = (w k).2.2 -
      (α * β) • (blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w k).2.1 - b)
  /-- First-order variational inequality for the linearized `y^{k+1}` subproblem
  (`\label{Sec4-2j}`, lines 1190–1195). -/
  y_succ_vi : ∀ k : ℕ, ∀ y : EuclideanSpace ℝ (Fin d),
    0 ≤ h y - h ((w (k + 1)).2.1) +
      inner ℝ (y - (w (k + 1)).2.1)
        (gradG (w k).2.1 - Matrix.toEuclideanLin Bᵀ (lamHalf k) +
          β • Matrix.toEuclideanLin Bᵀ
            (blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w (k + 1)).2.1 - b) +
          Matrix.toEuclideanLin D ((w (k + 1)).2.1 - (w k).2.1))
  /-- Second dual update
  `\lambda^{k+1} = \lambda^{k+1/2} - \tau\beta(A\mathbf{x}^{k+1} + By^{k+1} - b)`. -/
  lam_succ_eq : ∀ k : ℕ,
    (w (k + 1)).2.2 = lamHalf k -
      (τ * β) • (blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w (k + 1)).2.1 - b)

/-- Block operator `N_{\mathrm{ext}} = \mathrm{diag}(N_1, \frac{L_g}{2} I, 0)` for `eADMM-LQP`
(Section 4, lines 1226–1230). -/
noncomputable def extOpN {p n d : ℕ} {m : Fin p → ℕ}
    (r : Fin p → ℝ) (μ Lg : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w := (fun i ↦ (μ * r i) • w.1 i, (Lg / 2) • w.2.1, 0)
  map_add' u v := by ext i <;> simp [smul_add]
  map_smul' c w := by ext i <;> simp [smul_smul, mul_left_comm, mul_comm]

@[simp]
lemma extOpN_apply_fst {p n d : ℕ} {m : Fin p → ℕ} (r : Fin p → ℝ) (μ Lg : ℝ)
    (w : VarW p n d m) (i : Fin p) :
    (extOpN r μ Lg w).1 i = (μ * r i) • w.1 i :=
  by rfl

@[simp]
lemma extOpN_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ} (r : Fin p → ℝ) (μ Lg : ℝ)
    (w : VarW p n d m) :
    (extOpN r μ Lg w).2.1 = (Lg / 2) • w.2.1 :=
  by rfl

@[simp]
lemma extOpN_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ} (r : Fin p → ℝ) (μ Lg : ℝ)
    (w : VarW p n d m) :
    (extOpN r μ Lg w).2.2 = 0 :=
  by rfl

/-- Prediction-step block operator `Q_{\mathrm{ext}} = \mathrm{diag}(Q_1, Q_{2,\mathrm{ext}})`
for `eADMM-LQP`. -/
noncomputable def extOpQ {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w :=
    ((opQ A B r μ β α w).1,
     β • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 + Matrix.toEuclideanLin D w.2.1 -
       α • Matrix.toEuclideanLin Bᵀ w.2.2,
     -Matrix.toEuclideanLin B w.2.1 + β⁻¹ • w.2.2)
  map_add' u v := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · exact congrFun (congrArg Prod.fst ((opQ A B r μ β α).map_add u v)) i
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
  map_smul' c w := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · exact congrFun (congrArg Prod.fst ((opQ A B r μ β α).map_smul c w)) i
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module

@[simp]
lemma extOpQ_apply_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) (w : VarW p n d m) :
    (extOpQ A B D r μ β α w).1 = (opQ A B r μ β α w).1 :=
  by rfl

@[simp]
lemma extOpQ_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) (w : VarW p n d m) :
    (extOpQ A B D r μ β α w).2.1 =
      β • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 + Matrix.toEuclideanLin D w.2.1 -
        α • Matrix.toEuclideanLin Bᵀ w.2.2 :=
  by rfl

@[simp]
lemma extOpQ_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) (w : VarW p n d m) :
    (extOpQ A B D r μ β α w).2.2 =
      -Matrix.toEuclideanLin B w.2.1 + β⁻¹ • w.2.2 :=
  by rfl

/-- Metric operator
`H_{\mathrm{ext}} = Q_{\mathrm{ext}} M^{-1} = \mathrm{diag}(Q_1, H_{2,\mathrm{ext}})`
for `eADMM-LQP` (Section 4, lines 1247–1251). -/
noncomputable def extOpH {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w :=
    ((opH A B r μ β α τ w).1,
     (opH A B r μ β α τ w).2.1 + Matrix.toEuclideanLin D w.2.1,
     (opH A B r μ β α τ w).2.2)
  map_add' u v := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Pi.add_apply, map_add]
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      abel
    · simp only [Prod.snd_add, map_add]
  map_smul' c w := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, map_smul, RingHom.id_apply]
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module
    · simp only [Prod.smul_snd, map_smul, RingHom.id_apply]

@[simp]
lemma extOpH_apply_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) :
    (extOpH A B D r μ β α τ w).1 = (opH A B r μ β α τ w).1 :=
  by rfl

@[simp]
lemma extOpH_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) :
    (extOpH A B D r μ β α τ w).2.1 =
      (opH A B r μ β α τ w).2.1 + Matrix.toEuclideanLin D w.2.1 :=
  by rfl

@[simp]
lemma extOpH_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) :
    (extOpH A B D r μ β α τ w).2.2 = (opH A B r μ β α τ w).2.2 :=
  by rfl

/-- Symmetric block operator `G_{\mathrm{ext}}` defined by
`Q_{\mathrm{ext}}^\top + Q_{\mathrm{ext}} - M^\top H_{\mathrm{ext}} M - 2N_{\mathrm{ext}}`
for `eADMM-LQP` (Section 4, lines 1254–1259). -/
noncomputable def extOpG {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ Lg : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w :=
    ((opG A B r μ β α τ w).1,
     (opG A B r μ β α τ w).2.1 + Matrix.toEuclideanLin D w.2.1 - Lg • w.2.1,
     (opG A B r μ β α τ w).2.2)
  map_add' u v := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Pi.add_apply, map_add]
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
    · simp only [Prod.snd_add, map_add]
  map_smul' c w := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, map_smul, RingHom.id_apply]
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module
    · simp only [Prod.smul_snd, map_smul, RingHom.id_apply]

@[simp]
lemma extOpG_apply_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ Lg : ℝ) (w : VarW p n d m) :
    (extOpG A B D r μ β α τ Lg w).1 = (opG A B r μ β α τ w).1 :=
  by rfl

@[simp]
lemma extOpG_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ Lg : ℝ) (w : VarW p n d m) :
    (extOpG A B D r μ β α τ Lg w).2.1 =
      (opG A B r μ β α τ w).2.1 + Matrix.toEuclideanLin D w.2.1 - Lg • w.2.1 :=
  by rfl

@[simp]
lemma extOpG_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ Lg : ℝ) (w : VarW p n d m) :
    (extOpG A B D r μ β α τ Lg w).2.2 = (opG A B r μ β α τ w).2.2 :=
  by rfl

/-- Factorization `H_{\mathrm{ext}} M = Q_{\mathrm{ext}}` (Section 4, line 1246). -/
theorem extOpH_comp_opM {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) {μ β α τ : ℝ} (hβ : β ≠ 0) (hat : α + τ ≠ 0)
    (w : VarW p n d m) :
    extOpH A B D r μ β α τ (opM B β α τ w) = extOpQ A B D r μ β α w := by
  have hbase := opH_comp_opM (μ := μ) A B r hβ hat w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [extOpH_apply_fst, extOpQ_apply_fst, hbase]
  · have h21 := congrArg (fun z : VarW p n d m ↦ z.2.1) hbase
    simp only [extOpH_apply_snd_fst, extOpQ_apply_snd_fst, opM_apply_snd_fst] at h21 ⊢
    simp only [opQ_apply_snd_fst] at h21
    rw [h21]
    abel
  · rw [extOpH_apply_snd_snd, hbase, opQ_apply_snd_snd, extOpQ_apply_snd_snd]

/-- Symmetry of `H_{\mathrm{ext}}` when `D` is symmetric (Section 4, line 1246). -/
theorem extOpH_isSymmetric {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (u v : VarW p n d m) :
    innerW u (extOpH A B D r μ β α τ v) = innerW (extOpH A B D r μ β α τ u) v := by
  have hbase := opH_isSymmetric A B r μ β α τ u v
  simp only [innerW_def, extOpH_apply_fst, extOpH_apply_snd_fst, extOpH_apply_snd_snd] at hbase ⊢
  rw [inner_add_right, inner_add_left, inner_symm_matrix_comm hD u.2.1 v.2.1,
    real_inner_comm (Matrix.toEuclideanLin D u.2.1) v.2.1]
  linarith

/-- Quadratic form identity for `G_{\mathrm{ext}}` (Section 4, lines 1240–1260). -/
theorem inner_extOpG_eq {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (_hD : D.IsSymm)
    (r : Fin p → ℝ) {μ β α τ Lg : ℝ} (hβ : β ≠ 0) (hat : α + τ ≠ 0)
    (u : VarW p n d m) :
    innerW u (extOpG A B D r μ β α τ Lg u) =
      2 * innerW u (extOpQ A B D r μ β α u) -
        innerW (opM B β α τ u) (extOpH A B D r μ β α τ (opM B β α τ u)) -
        2 * innerW u (extOpN r μ Lg u) := by
  have hbase := inner_opG_eq (μ := μ) A B r hβ hat u
  have hQ21 : (extOpQ A B D r μ β α u).2.1 =
      (opQ A B r μ β α u).2.1 + Matrix.toEuclideanLin D u.2.1 := by
    simp only [extOpQ_apply_snd_fst, opQ_apply_snd_fst]
    abel
  have hQ22 : (extOpQ A B D r μ β α u).2.2 = (opQ A B r μ β α u).2.2 := by
    simp only [extOpQ_apply_snd_snd, opQ_apply_snd_snd]
  have hN1 : ∀ i : Fin p, (extOpN r μ Lg u).1 i = (opN r μ u).1 i :=
    fun i ↦ by simp only [extOpN_apply_fst, opN_apply_fst]
  simp only [innerW_def, extOpG_apply_fst, extOpG_apply_snd_fst, extOpG_apply_snd_snd,
    extOpQ_apply_fst, hQ21, hQ22,
    extOpH_apply_fst, extOpH_apply_snd_fst, extOpH_apply_snd_snd,
    hN1, extOpN_apply_snd_fst, extOpN_apply_snd_snd, opM_apply_snd_fst,
    inner_zero_right]
  simp only [innerW_def, opN_apply_snd_fst, opN_apply_snd_snd, opM_apply_snd_fst,
    inner_zero_right] at hbase
  rw [inner_sub_right, inner_add_right, inner_smul_right, inner_add_right,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- Coercivity of `H_{\mathrm{ext}}` when `D = \sigma I - \beta B^\top B` with
`\sigma \ge \beta \|B^\top B\|` (Section 4, line 1235). -/
theorem extOpH_coercive {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {r : Fin p → ℝ} {μ γ β α τ σ : ℝ}
    (hμ0 : 0 < μ) (hγ : ((p : ℝ) - 1) / (1 + μ) < γ)
    (hβ : 0 < β)
    (hr : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hα : α < 1) (hat : 0 < α + τ)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ ≤ σ) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    ∃ c : ℝ, 0 < c ∧ ∀ w : VarW p n d m,
      c * normSqW w ≤ innerW w (extOpH A B D r μ β α τ w) := by
  intro D
  obtain ⟨c, hc_pos, hc⟩ := opH_coercive hA_inj hB_inj hμ0 hγ hβ hr hα hat
  refine ⟨c, hc_pos, fun w ↦ ?_⟩
  have hD_nn : 0 ≤ inner ℝ w.2.1 (Matrix.toEuclideanLin D w.2.1) := by
    have hD_apply : Matrix.toEuclideanLin D w.2.1 =
        σ • w.2.1 - β • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 := by
      ext j
      change ((σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)) *ᵥ w.2.1.ofLp) j = _
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hD_apply, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hop : inner ℝ w.2.1 (Matrix.toEuclideanLin (Bᵀ * B) w.2.1) ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ * ‖w.2.1‖ ^ 2 := by
      have hcs := real_inner_le_norm w.2.1 (Matrix.toEuclideanLin (Bᵀ * B) w.2.1)
      have hclm : ‖Matrix.toEuclideanLin (Bᵀ * B) w.2.1‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ * ‖w.2.1‖ := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)).le_opNorm w.2.1
      nlinarith [norm_nonneg w.2.1]
    have hmul1 : β * inner ℝ w.2.1 (Matrix.toEuclideanLin (Bᵀ * B) w.2.1) ≤
        β * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ * ‖w.2.1‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hop (le_of_lt hβ)
    have hmul2 :
        (β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖) * ‖w.2.1‖ ^ 2 ≤ σ * ‖w.2.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
    linarith
  have hcw := hc w
  simp only [innerW_def, extOpH_apply_fst, extOpH_apply_snd_fst, extOpH_apply_snd_snd] at hcw ⊢
  rw [inner_add_right]
  linarith

/-- Prediction-step variational inequality for `eADMM-LQP`. -/
theorem eadmm_prediction_step_vi {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin d) ℝ}
    (hg : ConvexOn ℝ Set.univ g)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ β α τ : ℝ} (hμ : 0 < μ) (hβ : β ≠ 0)
    (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ)
    (k : ℕ) (w : VarW p n d m) (hw : w ∈ feasibleSet m Set.univ) :
    0 ≤ thetaObj f (fun y ↦ g y + h y) w -
        thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w k) +
      innerW (w - wTilde A B b β iter.w k)
        (viOp A B b (wTilde A B b β iter.w k) +
          extOpQ A B D r μ β α (wTilde A B b β iter.w k - iter.w k)) +
      innerW (iter.w k - wTilde A B b β iter.w k)
        (extOpN r μ Lg (iter.w k - wTilde A B b β iter.w k)) := by
  let wt := wTilde A B b β iter.w k
  have hx_part :
      0 ≤ (∑ i : Fin p, (f i (w.1 i) - f i (wt.1 i))) +
        (∑ i : Fin p, inner ℝ (w.1 i - wt.1 i)
          ((viOp A B b wt).1 i + (extOpQ A B D r μ β α (wt - iter.w k)).1 i)) +
        ∑ i : Fin p, inner ℝ ((iter.w k - wt).1 i) ((extOpN r μ Lg (iter.w k - wt)).1 i) := by
    have h_each : ∀ i : Fin p,
        0 ≤ f i (w.1 i) - f i (wt.1 i) +
          inner ℝ (w.1 i - wt.1 i)
            ((viOp A B b wt).1 i + (extOpQ A B D r μ β α (wt - iter.w k)).1 i) +
          inner ℝ ((iter.w k - wt).1 i) ((extOpN r μ Lg (iter.w k - wt)).1 i) := by
      intro i
      let q_i : EuclideanSpace ℝ (Fin (m i)) → EuclideanSpace ℝ (Fin (m i)) := fun z ↦
        -(Matrix.toEuclideanLin (A i)ᵀ (iter.w k).2.2) +
          β • Matrix.toEuclideanLin (A i)ᵀ
            (Matrix.toEuclideanLin (A i) z +
              (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) ((iter.w k).1 j)) +
              Matrix.toEuclideanLin B (iter.w k).2.1 - b)
      have hsol_i : ∀ v ∈ nonnegOrthant (m i),
          0 ≤ f i v - f i (wt.1 i) +
            inner ℝ (v - wt.1 i)
              (q_i (wt.1 i) +
                Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin (m i) ↦ r i))
                  (lqpGrad μ ((iter.w k).1 i) (wt.1 i))) := by
        intro v hv
        have hdiag_id :
            Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin (m i) ↦ r i))
              (lqpGrad μ ((iter.w k).1 i) (wt.1 i)) =
            r i • lqpGrad μ ((iter.w k).1 i) (wt.1 i) := by
          ext j
          change (Matrix.diagonal (fun _ : Fin (m i) ↦ r i) *ᵥ
            (lqpGrad μ ((iter.w k).1 i) (wt.1 i)).ofLp) j = _
          simp [Matrix.mulVec_diagonal]
        rw [hdiag_id]
        exact iter.x_succ_vi k i v hv
      have hfund := lqp_vi_fundamental_ineq (fun _ ↦ hr i) hμ (iter.x_succ_pos k i)
        hsol_i (w.1 i) (hw.1 i)
      have hq_rewrite :
          q_i (wt.1 i) =
          (viOp A B b wt).1 i +
            β • ∑ j : Fin p, if j = i then 0 else
              Matrix.toEuclideanLin ((A i)ᵀ * A j) ((iter.w k).1 j - (wt.1 j)) := by
        have hsplit_sum :
            (∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin n))
              else Matrix.toEuclideanLin (A j) ((iter.w k).1 j)) =
            (∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin n))
              else Matrix.toEuclideanLin (A j) (wt.1 j)) +
            (∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin n))
              else Matrix.toEuclideanLin (A j) ((iter.w k).1 j - wt.1 j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · simp
          · rw [map_sub, add_sub_cancel]
        have hfull_sum :
            Matrix.toEuclideanLin (A i) (wt.1 i) +
              (∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin n))
                else Matrix.toEuclideanLin (A j) (wt.1 j)) =
            blockMul A wt.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), blockMul_def,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [(Finset.mem_erase.mp hj).1]
        have hAt_sum :
            Matrix.toEuclideanLin (A i)ᵀ
              (∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin n))
                else Matrix.toEuclideanLin (A j) ((iter.w k).1 j - wt.1 j)) =
            ∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
              else Matrix.toEuclideanLin ((A i)ᵀ * A j) ((iter.w k).1 j - wt.1 j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · simp
          · rw [toEuclideanLin_mul_apply_ext]
        dsimp only [q_i]
        rw [hsplit_sum, ← add_assoc, hfull_sum]
        have hlam_eq :
            -(Matrix.toEuclideanLin (A i)ᵀ (iter.w k).2.2) +
              β • Matrix.toEuclideanLin (A i)ᵀ
                (blockMul A wt.1 + Matrix.toEuclideanLin B (iter.w k).2.1 - b) =
            (viOp A B b wt).1 i := by
          simp only [wt, wTilde_fst, wTilde_snd_snd, viOp_fst, map_sub, map_smul]
          module
        have h_add_assoc :
            blockMul A wt.1 +
              (∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin n))
                else Matrix.toEuclideanLin (A j) ((iter.w k).1 j - wt.1 j)) +
              Matrix.toEuclideanLin B (iter.w k).2.1 - b =
            (blockMul A wt.1 + Matrix.toEuclideanLin B (iter.w k).2.1 - b) +
              (∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin n))
                else Matrix.toEuclideanLin (A j) ((iter.w k).1 j - wt.1 j)) := by abel
        rw [h_add_assoc, map_add, smul_add, ← add_assoc, hlam_eq, hAt_sum]
      have hdiag_lhs1 :
          (1 + μ) * inner ℝ ((iter.w k).1 i - wt.1 i)
            (Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin (m i) ↦ r i))
              (w.1 i - wt.1 i)) =
          inner ℝ (w.1 i - wt.1 i) (((1 + μ) * r i) • ((iter.w k).1 i - wt.1 i)) := by
        have hdiag_v :
            Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin (m i) ↦ r i)) (w.1 i - wt.1 i) =
            r i • (w.1 i - wt.1 i) := by
          ext j
          change (Matrix.diagonal (fun _ : Fin (m i) ↦ r i) *ᵥ (w.1 i - wt.1 i).ofLp) j = _
          simp [Matrix.mulVec_diagonal]
        rw [hdiag_v, inner_smul_right, inner_smul_right, real_inner_comm]
        ring
      have hdiag_lhs2 :
          μ * inner ℝ ((iter.w k).1 i - wt.1 i)
            (Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin (m i) ↦ r i))
              ((iter.w k).1 i - wt.1 i)) =
          inner ℝ ((iter.w k - wt).1 i) ((extOpN r μ Lg (iter.w k - wt)).1 i) := by
        have hdiag_v :
            Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin (m i) ↦ r i))
              ((iter.w k).1 i - wt.1 i) =
            r i • ((iter.w k).1 i - wt.1 i) := by
          ext j
          change (Matrix.diagonal (fun _ : Fin (m i) ↦ r i) *ᵥ ((iter.w k).1 i - wt.1 i).ofLp) j = _
          simp [Matrix.mulVec_diagonal]
        simp only [extOpN_apply_fst, Prod.fst_sub, Pi.sub_apply]
        rw [hdiag_v, inner_smul_right, inner_smul_right]
        ring
      have hQ1_i :
          (extOpQ A B D r μ β α (wt - iter.w k)).1 i =
          -((1 + μ) * r i) • ((iter.w k).1 i - wt.1 i) +
            β • ∑ j : Fin p, if j = i then 0 else
              Matrix.toEuclideanLin ((A i)ᵀ * A j) ((iter.w k).1 j - wt.1 j) := by
        simp only [extOpQ_apply_fst, opQ_apply_fst, Prod.fst_sub, Pi.sub_apply]
        have h1 : wt.1 i - (iter.w k).1 i = -((iter.w k).1 i - wt.1 i) := by abel
        have hsum :
            (∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
              else Matrix.toEuclideanLin ((A i)ᵀ * A j) (wt.1 j - (iter.w k).1 j)) =
            -(∑ j : Fin p, if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
              else Matrix.toEuclideanLin ((A i)ᵀ * A j) ((iter.w k).1 j - wt.1 j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · simp
          · have hj : wt.1 j - (iter.w k).1 j = -((iter.w k).1 j - wt.1 j) := by abel
            rw [hj, map_neg]
        rw [h1, hsum]
        module
      have hwt_i : (iter.w (k + 1)).1 i = wt.1 i := rfl
      rw [hwt_i] at hfund
      rw [hq_rewrite, hdiag_lhs1, hdiag_lhs2, inner_add_right] at hfund
      rw [hQ1_i, neg_smul, inner_add_right, inner_add_right, inner_neg_right]
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_each i
    simpa [Finset.sum_add_distrib] using hsum
  have hy_part :
      0 ≤ (g w.2.1 + h w.2.1) - (g wt.2.1 + h wt.2.1) +
        inner ℝ (w.2.1 - wt.2.1)
          ((viOp A B b wt).2.1 + (extOpQ A B D r μ β α (wt - iter.w k)).2.1) +
        inner ℝ ((iter.w k - wt).2.1) ((extOpN r μ Lg (iter.w k - wt)).2.1) := by
    have hy_vi := iter.y_succ_vi k w.2.1
    have hlamHalf_rewrite :
        iter.lamHalf k = wt.2.2 + (1 - α) • ((iter.w k).2.2 - wt.2.2) := by
      rw [iter.lamHalf_eq k]
      simp only [wt, wTilde_snd_snd]
      module
    have hres_refor :
        β • (blockMul A wt.1 + Matrix.toEuclideanLin B wt.2.1 - b) =
        ((iter.w k).2.2 - wt.2.2) + β • Matrix.toEuclideanLin B (wt.2.1 - (iter.w k).2.1) := by
      simp only [wt, wTilde_fst, wTilde_snd_fst, wTilde_snd_snd, map_sub]
      module
    have hwt1 : (iter.w (k + 1)).1 = wt.1 := rfl
    have hwt2 : (iter.w (k + 1)).2.1 = wt.2.1 := rfl
    have hvec_eq :
        gradG (iter.w k).2.1 - Matrix.toEuclideanLin Bᵀ (iter.lamHalf k) +
          β • Matrix.toEuclideanLin Bᵀ
            (blockMul A wt.1 + Matrix.toEuclideanLin B wt.2.1 - b) +
          Matrix.toEuclideanLin D (wt.2.1 - (iter.w k).2.1) =
        gradG (iter.w k).2.1 + (viOp A B b wt).2.1 +
          (extOpQ A B D r μ β α (wt - iter.w k)).2.1 := by
      rw [hlamHalf_rewrite, ← map_smul, hres_refor]
      simp only [viOp_snd_fst, extOpQ_apply_snd_fst, Prod.snd_sub, Prod.fst_sub,
        toEuclideanLin_mul_apply_ext, map_add, map_sub, map_smul]
      module
    rw [hwt1, hwt2] at hy_vi
    rw [hvec_eq, inner_add_right, inner_add_right] at hy_vi
    have hlin_g := smooth_convex_linearized_bound hg hgrad hLg hlip w.2.1 (iter.w k).2.1 wt.2.1
    have hgrad_flip : inner ℝ (gradG (iter.w k).2.1) (wt.2.1 - w.2.1) =
        -inner ℝ (w.2.1 - wt.2.1) (gradG (iter.w k).2.1) := by
      rw [real_inner_comm, show wt.2.1 - w.2.1 = -(w.2.1 - wt.2.1) by abel, inner_neg_left]
    have hN21 :
        inner ℝ ((iter.w k - wt).2.1) ((extOpN r μ Lg (iter.w k - wt)).2.1) =
        (Lg / 2) * ‖wt.2.1 - (iter.w k).2.1‖ ^ 2 := by
      simp only [extOpN_apply_snd_fst, Prod.snd_sub, Prod.fst_sub, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hnorm : ‖(iter.w k).2.1 - wt.2.1‖ ^ 2 = ‖wt.2.1 - (iter.w k).2.1‖ ^ 2 := by
        rw [← norm_neg, neg_sub]
      rw [hnorm]
    rw [inner_add_right, hN21]
    linarith
  have hlam_part :
      0 = inner ℝ (w.2.2 - wt.2.2)
        ((viOp A B b wt).2.2 + (extOpQ A B D r μ β α (wt - iter.w k)).2.2) := by
    have hvec_zero :
        (viOp A B b wt).2.2 + (extOpQ A B D r μ β α (wt - iter.w k)).2.2 = 0 := by
      simp only [wt, viOp_snd_snd, extOpQ_apply_snd_snd, wTilde_fst, wTilde_snd_fst,
        wTilde_snd_snd, Prod.snd_sub, map_sub, smul_sub, smul_smul, inv_mul_cancel₀ hβ, one_smul]
      abel
    rw [hvec_zero, inner_zero_right]
  rw [Finset.sum_sub_distrib] at hx_part
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] at hx_part hy_part
  simp only [thetaObj_apply, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, extOpN_apply_snd_snd, inner_zero_right, add_zero]
  dsimp only [wt] at hx_part hy_part hlam_part
  linarith

/-- Variational descent inequality for `eADMM-LQP` (`Theorem 7`). -/
theorem eadmm_descent_ineq {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm)
    (hg : ConvexOn ℝ Set.univ g)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ β α τ : ℝ} (hμ : 0 < μ) (hβ : β ≠ 0) (hat : α + τ ≠ 0)
    (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ)
    (k : ℕ) (w : VarW p n d m) (hw : w ∈ feasibleSet m Set.univ) :
    (1 / 2 : ℝ) *
        (innerW (w - iter.w (k + 1)) (extOpH A B D r μ β α τ (w - iter.w (k + 1))) -
          innerW (w - iter.w k) (extOpH A B D r μ β α τ (w - iter.w k))) +
      (1 / 2 : ℝ) *
        innerW (iter.w k - wTilde A B b β iter.w k)
          (extOpG A B D r μ β α τ Lg (iter.w k - wTilde A B b β iter.w k)) ≤
    thetaObj f (fun y ↦ g y + h y) w -
      thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w k) +
      innerW (w - wTilde A B b β iter.w k) (viOp A B b w) := by
  let wk := iter.w k
  let wk1 := iter.w (k + 1)
  let wt := wTilde A B b β iter.w k
  have hpred := eadmm_prediction_step_vi hg hgrad hLg hlip hr hμ hβ iter k w hw
  have hskew := viOp_skew A B b w wt
  have hcorr : wk - wk1 = opM B β α τ (wk - wt) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [wk, wk1, wt]
    · simp [wk, wk1, wt]
    · simp only [wk, wk1, wt, Prod.fst_sub, Prod.snd_sub, opM_apply_snd_snd,
        wTilde_snd_snd, wTilde_snd_fst]
      have h1 : blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w (k + 1)).2.1 - b =
          (blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w k).2.1 - b) +
            Matrix.toEuclideanLin B ((iter.w (k + 1)).2.1 - (iter.w k).2.1) := by
        rw [map_sub]
        abel
      rw [iter.lam_succ_eq k, iter.lamHalf_eq k, h1, smul_add]
      have hsub : (iter.w k).2.2 -
          ((iter.w k).2.2 -
            β • (blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w k).2.1 - b)) =
          β • (blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w k).2.1 - b) := by
        abel
      rw [hsub, map_sub, map_sub]
      module
  have hQ_to_H :
      innerW (w - wt) (extOpQ A B D r μ β α (wk - wt)) =
      innerW (w - wt) (extOpH A B D r μ β α τ (wk - wk1)) := by
    rw [hcorr, extOpH_comp_opM A B D r hβ hat]
  have hfour :
      innerW (w - wt) (extOpH A B D r μ β α τ (wk - wk1)) =
      (1 / 2 : ℝ) *
        (innerW (w - wk1) (extOpH A B D r μ β α τ (w - wk1)) -
          innerW (w - wk) (extOpH A B D r μ β α τ (w - wk))) +
      (1 / 2 : ℝ) *
        (innerW (wk - wt) (extOpH A B D r μ β α τ (wk - wt)) -
          innerW (wk1 - wt) (extOpH A B D r μ β α τ (wk1 - wt))) := by
    let H := extOpH A B D r μ β α τ
    have hsym : ∀ u v, innerW u (H v) = innerW v (H u) :=
      fun u v ↦ (extOpH_isSymmetric A B hD r μ β α τ u v).trans (innerW_comm _ _)
    have h1 : innerW (w - wk1) (H (w - wk1)) =
        innerW w (H w) - 2 * innerW w (H wk1) + innerW wk1 (H wk1) := by
      rw [H.map_sub, innerW_sub_left, innerW_sub_right, innerW_sub_right, hsym wk1 w]
      ring
    have h2 : innerW (w - wk) (H (w - wk)) =
        innerW w (H w) - 2 * innerW w (H wk) + innerW wk (H wk) := by
      rw [H.map_sub, innerW_sub_left, innerW_sub_right, innerW_sub_right, hsym wk w]
      ring
    have h3 : innerW (wk - wt) (H (wk - wt)) =
        innerW wk (H wk) - 2 * innerW wk (H wt) + innerW wt (H wt) := by
      rw [H.map_sub, innerW_sub_left, innerW_sub_right, innerW_sub_right, hsym wt wk]
      ring
    have h4 : innerW (wk1 - wt) (H (wk1 - wt)) =
        innerW wk1 (H wk1) - 2 * innerW wk1 (H wt) + innerW wt (H wt) := by
      rw [H.map_sub, innerW_sub_left, innerW_sub_right, innerW_sub_right, hsym wt wk1]
      ring
    have h0 : innerW (w - wt) (H (wk - wk1)) =
        innerW w (H wk) - innerW w (H wk1) - innerW wk (H wt) + innerW wk1 (H wt) := by
      rw [H.map_sub, innerW_sub_left, innerW_sub_right, innerW_sub_right, hsym wt wk, hsym wt wk1]
      ring
    rw [h0, h1, h2, h3, h4]
    ring
  have hG_part :
      (1 / 2 : ℝ) *
        (innerW (wk - wt) (extOpH A B D r μ β α τ (wk - wt)) -
          innerW (wk1 - wt) (extOpH A B D r μ β α τ (wk1 - wt))) -
      innerW (wk - wt) (extOpN r μ Lg (wk - wt)) =
      (1 / 2 : ℝ) *
        innerW (wk - wt) (extOpG A B D r μ β α τ Lg (wk - wt)) := by
    let u := wk - wt
    have hwk1_wt : wk1 - wt = u - opM B β α τ u := by
      dsimp only [u]
      rw [← hcorr]
      abel
    rw [hwk1_wt]
    let H := extOpH A B D r μ β α τ
    have hsym : ∀ x y, innerW x (H y) = innerW y (H x) :=
      fun x y ↦ (extOpH_isSymmetric A B hD r μ β α τ x y).trans (innerW_comm _ _)
    have hexp : innerW (u - opM B β α τ u) (H (u - opM B β α τ u)) =
        innerW u (H u) - 2 * innerW u (H (opM B β α τ u)) +
          innerW (opM B β α τ u) (H (opM B β α τ u)) := by
      rw [H.map_sub, innerW_sub_left, innerW_sub_right, innerW_sub_right, hsym (opM B β α τ u) u]
      ring
    have hHM : H (opM B β α τ u) = extOpQ A B D r μ β α u :=
      extOpH_comp_opM A B D r hβ hat u
    have hG := inner_extOpG_eq (μ := μ) (Lg := Lg) A B hD r hβ hat u
    dsimp only [H] at hexp hHM ⊢
    rw [hHM] at hexp hG
    rw [hexp]
    dsimp only [u] at hG ⊢
    linarith
  have hflip_Q :
      innerW (w - wt) (extOpQ A B D r μ β α (wt - wk)) =
      -innerW (w - wt) (extOpQ A B D r μ β α (wk - wt)) := by
    rw [show wt - wk = -(wk - wt) by abel, map_neg, innerW_neg_right]
  have hvi_swap :
      innerW (w - wt) (viOp A B b w) = innerW (w - wt) (viOp A B b wt) := by
    rw [← sub_eq_zero, ← innerW_sub_right]
    exact hskew
  have hpred_split : innerW (w - wt) (viOp A B b wt + extOpQ A B D r μ β α (wt - wk)) =
      innerW (w - wt) (viOp A B b wt) + innerW (w - wt) (extOpQ A B D r μ β α (wt - wk)) :=
    innerW_add_right _ _ _
  dsimp only [wk, wk1, wt] at hQ_to_H hfour hG_part hflip_Q hvi_swap hpred_split
  linarith

/-- Fejér-type contraction inequality for `eADMM-LQP` (`Theorem 7`, second part, line 1261). -/
theorem eadmm_contraction_ineq {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm)
    (hg : ConvexOn ℝ Set.univ g)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ β α τ : ℝ} (hμ : 0 < μ) (hβ : β ≠ 0) (hat : α + τ ≠ 0)
    (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ)
    {wStar : VarW p n d m}
    (hwStar : IsVISol A B b f (fun y ↦ g y + h y) Set.univ wStar)
    (k : ℕ) :
    innerW (iter.w (k + 1) - wStar) (extOpH A B D r μ β α τ (iter.w (k + 1) - wStar)) ≤
      innerW (iter.w k - wStar) (extOpH A B D r μ β α τ (iter.w k - wStar)) -
        innerW (iter.w k - wTilde A B b β iter.w k)
          (extOpG A B D r μ β α τ Lg (iter.w k - wTilde A B b β iter.w k)) := by
  have hdesc := eadmm_descent_ineq hD hg hgrad hLg hlip hr hμ hβ hat iter k wStar hwStar.1
  have hvi := (isVISol_iff.mp hwStar).2 (wTilde A B b β iter.w k)
    ⟨fun i ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos k i), Set.mem_univ _⟩
  have hnorm_sym : ∀ u : VarW p n d m,
      innerW (wStar - u) (extOpH A B D r μ β α τ (wStar - u)) =
      innerW (u - wStar) (extOpH A B D r μ β α τ (u - wStar)) := by
    intro u
    rw [show wStar - u = -(u - wStar) by abel, map_neg, innerW_neg_left, innerW_neg_right,
      neg_neg]
  rw [hnorm_sym (iter.w (k + 1)), hnorm_sym (iter.w k)] at hdesc
  have hvi_neg :
      innerW (wTilde A B b β iter.w k - wStar) (viOp A B b wStar) =
      -innerW (wStar - wTilde A B b β iter.w k) (viOp A B b wStar) := by
    rw [show wTilde A B b β iter.w k - wStar = -(wStar - wTilde A B b β iter.w k) by abel,
      innerW_neg_left]
  linarith

end

end Papers.arxiv_2103_16752
