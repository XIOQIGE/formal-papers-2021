module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Ortega-Moreno, "The complex plank
   problem, revisited", arXiv:2111.03961 (v2), https://arxiv.org/abs/2111.03961. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Equal-Weight and Weighted Maximizers for Ortega-Moreno's Complex Plank Proof

Formalization (under standard Lean axioms) in arbitrary complex inner product spaces
`[InnerProductSpace ℂ H]`
(without finite-dimensionality or completeness hypotheses) of the hyperplane-avoidance lemma,
non-vanishing on product maximizers, equal-weight Lagrange multiplier equation (`\label{eq1}`),
equal-weight maximizer lower bound, and weighted Lagrange multiplier equation from Oscar
Ortega-Moreno's *The complex plank problem, revisited* (`arXiv:2111.03961`, 2021).

Mathlib's `InnerProductSpace ℂ H` is conjugate-linear in the first argument and linear in the
second argument (`⟪x, y⟫_ℂ`), whereas Ortega-Moreno uses first-argument linearity
(`⟨v_k, u⟩_OM = ⟪u, v k⟫_ℂ`). Every Lagrange identity below accounts for this convention via
`⟪u, v k⟫_ℂ⁻¹ • v k`.

## Main declarations

- `InnerProductSpace.exists_unit_norm_forall_inner_ne_zero`
- `InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner_rpow`
- `InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner`
- `InnerProductSpace.eq_inv_sum_of_isMaxOn_prod_norm_inner`
- `InnerProductSpace.inv_sqrt_le_norm_inner_of_isMaxOn_prod_norm_inner`
- `InnerProductSpace.eq_weighted_sum_of_isMaxOn_prod_norm_inner_rpow`
- `InnerProductSpace.isMaxOn_nonOrthogonalPair_finTwo`
- `InnerProductSpace.isMaxOn_weightedOrthonormal_finTwo`

## Source correspondence

Source: `main.tex`:
- Unnumbered remark (`|⟨v_k, u⟩| > 0`, line 71) and hyperplane avoidance:
  `InnerProductSpace.exists_unit_norm_forall_inner_ne_zero`,
  `InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner_rpow`,
  `InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner`.
- Equal-weight Lagrange multiplier lemma (`\label{eq1}`, lines 59–64):
  `InnerProductSpace.eq_inv_sum_of_isMaxOn_prod_norm_inner`.
- Equal-weight maximizer lower bound theorem (lines 68–86):
  `InnerProductSpace.inv_sqrt_le_norm_inner_of_isMaxOn_prod_norm_inner`.
- Weighted Lagrange multiplier lemma (lines 92–97):
  `InnerProductSpace.eq_weighted_sum_of_isMaxOn_prod_norm_inner_rpow`.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2111_03961

/-! ### 1. Hyperplane avoidance and non-vanishing on maximizers -/

section HyperplaneAvoidance

private lemma exists_ne_zero_forall_inner_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (hn : 0 < n) (v : Fin n → H) (hv : ∀ k, ‖v k‖ = 1)
    (s : Finset (Fin n)) :
    ∃ x : H, x ≠ 0 ∧ ∀ k ∈ s, ⟪v k, x⟫_ℂ ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨v ⟨0, hn⟩, ?_, fun _ hk ↦ by simp at hk⟩
    intro h0
    simpa [h0] using hv ⟨0, hn⟩
  | insert k s _ ih =>
    obtain ⟨x, hx0, hxs⟩ := ih
    by_cases hkx : ⟪v k, x⟫_ℂ = 0
    · let bad : Finset ℂ := insert 0 (s.image fun i ↦ -(⟪v i, x⟫_ℂ / ⟪v i, v k⟫_ℂ))
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      have hc0 : c ≠ 0 := fun h ↦ hc (by simp [bad, h])
      have hinner_k : ⟪v k, x + c • v k⟫_ℂ = c := by
        rw [inner_add_right, hkx, zero_add, inner_smul_right, inner_self_eq_norm_sq_to_K, hv k]
        simp
      refine ⟨x + c • v k, ?_, ?_⟩
      · intro h0
        apply hc0
        rw [← hinner_k, h0, inner_zero_right]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [hinner_k]
          exact hc0
        · rw [inner_add_right, inner_smul_right]
          by_cases hik : ⟪v i, v k⟫_ℂ = 0
          · simpa [hik] using hxs i his
          · intro h0
            apply hc
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, his, ?_⟩)
            have h1 : c * ⟪v i, v k⟫_ℂ = -⟪v i, x⟫_ℂ :=
              eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)
            rw [eq_div_of_mul_eq hik h1, neg_div]
    · refine ⟨x, hx0, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hkx
      · exact hxs i his

/-- For any nonempty finite family of unit vectors `v : Fin n → H` in a complex inner product
space `H`, there exists a unit vector `u₀ ∈ Metric.sphere (0 : H) 1` such that `⟪v k, u₀⟫_ℂ ≠ 0`
for all `k`. -/
theorem InnerProductSpace.exists_unit_norm_forall_inner_ne_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} (hn : 0 < n) (v : Fin n → H)
    (hv : ∀ k, ‖v k‖ = 1) :
    ∃ u₀ ∈ Metric.sphere (0 : H) 1, ∀ k, ⟪v k, u₀⟫_ℂ ≠ 0 := by
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_forall_inner_ne_zero hn v hv Finset.univ
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, fun k ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  · rw [inner_smul_right]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hx_pos.ne'))
      (hx k (Finset.mem_univ k))

/-- If `v : Fin n → H` are unit vectors, `w : Fin n → ℝ` are strictly positive weights, and `u`
maximizes `∏ k, ‖⟪v k, x⟫_ℂ‖ ^ w k` on the unit sphere `Metric.sphere (0 : H) 1`, then
`⟪v k, u⟫_ℂ ≠ 0` for every `k`. -/
theorem InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner_rpow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {v : Fin n → H}
    (hv : ∀ k, ‖v k‖ = 1) {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) {u : H}
    (hmax : IsMaxOn (fun x : H ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖ ^ w k) (Metric.sphere (0 : H) 1) u) :
    ∀ k, ⟪v k, u⟫_ℂ ≠ 0 := by
  intro k hk
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ :=
    InnerProductSpace.exists_unit_norm_forall_inner_ne_zero (Fin.pos k) v hv
  have hpos : 0 < ∏ j, ‖⟪v j, u₀⟫_ℂ‖ ^ w j :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (hu₀_ne j)) (w j)
  have hzero : (∏ j, ‖⟪v j, u⟫_ℂ‖ ^ w j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, Real.zero_rpow (hw k).ne'])
  have hle : (∏ j, ‖⟪v j, u₀⟫_ℂ‖ ^ w j) ≤ ∏ j, ‖⟪v j, u⟫_ℂ‖ ^ w j := hmax hu₀_mem
  linarith

/-- Equal-weight specialization of `inner_ne_zero_of_isMaxOn_prod_norm_inner_rpow`: if `u`
maximizes `∏ k, ‖⟪v k, x⟫_ℂ‖` on `Metric.sphere (0 : H) 1`, then `⟪v k, u⟫_ℂ ≠ 0` for all `k`. -/
theorem InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {v : Fin n → H}
    (hv : ∀ k, ‖v k‖ = 1) {u : H}
    (hmax : IsMaxOn (fun x : H ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖) (Metric.sphere (0 : H) 1) u) :
    ∀ k, ⟪v k, u⟫_ℂ ≠ 0 := by
  have hmax' : IsMaxOn (fun x : H ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖ ^ (1 : ℝ)) (Metric.sphere (0 : H) 1) u := by
    simpa [Real.rpow_one] using hmax
  exact InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner_rpow hv
    (fun _ ↦ zero_lt_one) hmax'

end HyperplaneAvoidance

/-! ### 2. Unified Lagrange multiplier identity for positive weights -/

section LagrangeMultiplier

private lemma hasDerivAt_norm_inner_add_smul_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y z : H) :
    HasDerivAt (fun ε : ℝ ↦ ‖⟪x, y + (ε : ℂ) • z⟫_ℂ‖ ^ 2)
      (2 * (star ⟪x, y⟫_ℂ * ⟪x, z⟫_ℂ).re) 0 := by
  let a : ℂ := ⟪x, y⟫_ℂ
  let b : ℂ := ⟪x, z⟫_ℂ
  have hsq : ∀ ε : ℝ, ‖⟪x, y + (ε : ℂ) • z⟫_ℂ‖ ^ 2 =
      (a.re + ε * b.re) ^ 2 + (a.im + ε * b.im) ^ 2 := fun ε ↦ by
    rw [inner_add_right, inner_smul_right, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [a, b, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  simp_rw [hsq]
  have hre : HasDerivAt (fun ε : ℝ ↦ (a.re + ε * b.re) ^ 2) (2 * a.re * b.re) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const b.re).const_add a.re
    simpa using h1.fun_pow 2
  have him : HasDerivAt (fun ε : ℝ ↦ (a.im + ε * b.im) ^ 2) (2 * a.im * b.im) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const b.im).const_add a.im
    simpa using h1.fun_pow 2
  convert hre.fun_add him using 1
  simp only [a, b, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma eq_weighted_sum_of_isMaxOn_prod_norm_inner_pos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} (hn : 0 < n) {v : Fin n → H}
    (hv : ∀ k, ‖v k‖ = 1) {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) {u : H}
    (hu : u ∈ Metric.sphere (0 : H) 1)
    (hmax : IsMaxOn (fun x : H ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖ ^ w k) (Metric.sphere (0 : H) 1) u) :
    u = ((∑ k, w k : ℝ) : ℂ)⁻¹ • ∑ k, (((w k : ℝ) : ℂ) / ⟪u, v k⟫_ℂ) • v k := by
  let W : ℝ := ∑ k, w k
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hw k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hW_ne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW_pos.ne'
  have hu_norm : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu
  have hinner_ne : ∀ k, ⟪v k, u⟫_ℂ ≠ 0 :=
    InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner_rpow hv hw hmax
  have hinner_ne' : ∀ k, ⟪u, v k⟫_ℂ ≠ 0 := fun k hk ↦
    hinner_ne k (by rw [← inner_conj_symm, hk, map_zero])
  let S : H := (W : ℂ)⁻¹ • ∑ k, (((w k : ℝ) : ℂ) / ⟪u, v k⟫_ℂ) • v k
  have huS : ⟪u, S⟫_ℂ = 1 := by
    simp only [S, inner_smul_right, inner_sum]
    have hterm : ∀ k, (((w k : ℝ) : ℂ) / ⟪u, v k⟫_ℂ) * ⟪u, v k⟫_ℂ = (w k : ℂ) := fun k ↦
      div_mul_cancel₀ _ (hinner_ne' k)
    simp_rw [hterm, ← Complex.ofReal_sum]
    exact inv_mul_cancel₀ hW_ne
  let h : H := S - u
  have huh : ⟪u, h⟫_ℂ = 0 := by
    rw [inner_sub_right, huS, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have hnorm_sq : ∀ ε : ℝ, ‖u + (ε : ℂ) • h‖ ^ 2 = 1 + ε ^ 2 * ‖h‖ ^ 2 := fun ε ↦ by
    have horth : ⟪u, (ε : ℂ) • h⟫_ℂ = 0 := by rw [inner_smul_right, huh, mul_zero]
    rw [norm_add_sq (𝕜 := ℂ) u ((ε : ℂ) • h), horth, RCLike.zero_re, mul_zero, add_zero,
      hu_norm, one_pow, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hden_pos : ∀ ε : ℝ, 0 < 1 + ε ^ 2 * ‖h‖ ^ 2 := fun ε ↦ by
    nlinarith [sq_nonneg ε, sq_nonneg ‖h‖]
  have hu_eps_pos : ∀ ε : ℝ, 0 < ‖u + (ε : ℂ) • h‖ := fun ε ↦
    (norm_nonneg _).lt_of_ne' (sq_pos_iff.mp (by rw [hnorm_sq]; exact hden_pos ε))
  let γ : ℝ → H := fun ε ↦ ((‖u + (ε : ℂ) • h‖⁻¹ : ℝ) : ℂ) • (u + (ε : ℂ) • h)
  have hγ_mem : ∀ ε : ℝ, γ ε ∈ Metric.sphere (0 : H) 1 := fun ε ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hu_eps_pos ε).le),
      inv_mul_cancel₀ (hu_eps_pos ε).ne']
  let φ : ℝ → ℝ := fun ε ↦
    ∑ k, w k * Real.log (‖⟪v k, u + (ε : ℂ) • h⟫_ℂ‖ ^ 2) - W * Real.log (1 + ε ^ 2 * ‖h‖ ^ 2)
  have hφ_eq : ∀ ε : ℝ, (∀ k, ⟪v k, u + (ε : ℂ) • h⟫_ℂ ≠ 0) →
      φ ε = 2 * Real.log (∏ k, ‖⟪v k, γ ε⟫_ℂ‖ ^ w k) := fun ε hne ↦ by
    have hγ_norm : ∀ k, 0 < ‖⟪v k, γ ε⟫_ℂ‖ := fun k ↦ by
      rw [norm_pos_iff]
      simp only [γ, inner_smul_right]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (hu_eps_pos ε).ne')) (hne k)
    have hlog_prod : Real.log (∏ k, ‖⟪v k, γ ε⟫_ℂ‖ ^ w k) =
        ∑ k, w k * Real.log ‖⟪v k, γ ε⟫_ℂ‖ := by
      rw [Real.log_prod (fun k _ ↦ (Real.rpow_pos_of_pos (hγ_norm k) (w k)).ne')]
      refine Finset.sum_congr rfl fun k _ ↦ Real.log_rpow (hγ_norm k) (w k)
    rw [hlog_prod, Finset.mul_sum]
    have hterm : ∀ k, 2 * (w k * Real.log ‖⟪v k, γ ε⟫_ℂ‖) =
        w k * Real.log (‖⟪v k, u + (ε : ℂ) • h⟫_ℂ‖ ^ 2) - w k * Real.log (1 + ε ^ 2 * ‖h‖ ^ 2) :=
      fun k ↦ by
        have hsq_γ : ‖⟪v k, γ ε⟫_ℂ‖ ^ 2 =
            ‖⟪v k, u + (ε : ℂ) • h⟫_ℂ‖ ^ 2 / (1 + ε ^ 2 * ‖h‖ ^ 2) := by
          simp only [γ, inner_smul_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (hu_eps_pos ε).le), inv_mul_eq_div]
          rw [div_pow, hnorm_sq ε]
        have hnum_ne : ‖⟪v k, u + (ε : ℂ) • h⟫_ℂ‖ ^ 2 ≠ 0 :=
          (sq_pos_of_pos (norm_pos_iff.mpr (hne k))).ne'
        have h2 : (2 : ℝ) * Real.log ‖⟪v k, γ ε⟫_ℂ‖ = Real.log (‖⟪v k, γ ε⟫_ℂ‖ ^ 2) := by
          rw [Real.log_pow]
          norm_num
        rw [mul_left_comm, h2, hsq_γ, Real.log_div hnum_ne (hden_pos ε).ne', mul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hlocal : IsLocalMax φ 0 := by
    have hev : ∀ᶠ (ε : ℝ) in 𝓝 (0 : ℝ), ∀ k : Fin n, ⟪v k, u + (ε : ℂ) • h⟫_ℂ ≠ 0 := by
      rw [Filter.eventually_all]
      intro k
      have hcont : Continuous fun ε : ℝ ↦ ⟪v k, u + (ε : ℂ) • h⟫_ℂ := by fun_prop
      exact hcont.continuousAt.eventually_ne (by simpa using hinner_ne k)
    refine hev.mono fun ε hne ↦ ?_
    have hγ_pos : 0 < ∏ k, ‖⟪v k, γ ε⟫_ℂ‖ ^ w k := Finset.prod_pos fun k _ ↦ by
      refine Real.rpow_pos_of_pos (norm_pos_iff.mpr ?_) (w k)
      simp only [γ, inner_smul_right]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (hu_eps_pos ε).ne')) (hne k)
    have hγ0 : γ 0 = u := by
      simp [γ, hu_norm]
    rw [hφ_eq ε hne, hφ_eq 0 (by simpa using hinner_ne), hγ0]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hγ_pos (hmax (hγ_mem ε))) zero_le_two
  have hterm_deriv : ∀ k : Fin n,
      HasDerivAt (fun ε : ℝ ↦ w k * Real.log (‖⟪v k, u + (ε : ℂ) • h⟫_ℂ‖ ^ 2))
        (2 * w k * (⟪v k, h⟫_ℂ / ⟪v k, u⟫_ℂ).re) 0 := fun k ↦ by
    have hsq := hasDerivAt_norm_inner_add_smul_sq (v k) u h
    have hne0 : ‖⟪v k, u + ((0 : ℝ) : ℂ) • h⟫_ℂ‖ ^ 2 ≠ 0 := by
      simpa using (sq_pos_of_pos (norm_pos_iff.mpr (hinner_ne k))).ne'
    have hlog := (hsq.log hne0).const_mul (w k)
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hlog
    have hdiv : (star ⟪v k, u⟫_ℂ * ⟪v k, h⟫_ℂ).re / ‖⟪v k, u⟫_ℂ‖ ^ 2 =
        (⟪v k, h⟫_ℂ / ⟪v k, u⟫_ℂ).re := by
      have hmc : star ⟪v k, u⟫_ℂ * ⟪v k, u⟫_ℂ = ((‖⟪v k, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hstar_ne : star ⟪v k, u⟫_ℂ ≠ 0 := star_ne_zero.mpr (hinner_ne k)
      calc (star ⟪v k, u⟫_ℂ * ⟪v k, h⟫_ℂ).re / ‖⟪v k, u⟫_ℂ‖ ^ 2
          = ((star ⟪v k, u⟫_ℂ * ⟪v k, h⟫_ℂ) / ((‖⟪v k, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re := by
            rw [Complex.div_ofReal_re]
        _ = ((star ⟪v k, u⟫_ℂ * ⟪v k, h⟫_ℂ) / (star ⟪v k, u⟫_ℂ * ⟪v k, u⟫_ℂ)).re := by rw [hmc]
        _ = (⟪v k, h⟫_ℂ / ⟪v k, u⟫_ℂ).re := by rw [mul_div_mul_left _ _ hstar_ne]
    have hval : w k * (2 * (star ⟪v k, u⟫_ℂ * ⟪v k, h⟫_ℂ).re / ‖⟪v k, u⟫_ℂ‖ ^ 2) =
        2 * w k * (⟪v k, h⟫_ℂ / ⟪v k, u⟫_ℂ).re := by
      calc w k * (2 * (star ⟪v k, u⟫_ℂ * ⟪v k, h⟫_ℂ).re / ‖⟪v k, u⟫_ℂ‖ ^ 2)
          = 2 * w k * ((star ⟪v k, u⟫_ℂ * ⟪v k, h⟫_ℂ).re / ‖⟪v k, u⟫_ℂ‖ ^ 2) := by ring
        _ = 2 * w k * (⟪v k, h⟫_ℂ / ⟪v k, u⟫_ℂ).re := by rw [hdiv]
    rw [hval] at hlog
    exact hlog
  have hden_deriv : HasDerivAt (fun ε : ℝ ↦ W * Real.log (1 + ε ^ 2 * ‖h‖ ^ 2)) 0 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε ^ 2 * ‖h‖ ^ 2) 0 0 := by
      have hp := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖h‖ ^ 2)).const_add (1 : ℝ)
      simpa using hp
    simpa using (h1.log (by norm_num)).const_mul W
  have hφ_deriv : HasDerivAt φ (2 * W * ‖h‖ ^ 2) 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm_deriv k
    convert hsum.sub hden_deriv using 1
    have hSh : ⟪S, h⟫_ℂ = (‖h‖ ^ 2 : ℂ) := by
      have hS_eq : S = u + h := by simp [h]
      rw [hS_eq, inner_add_left, huh, zero_add, inner_self_eq_norm_sq_to_K]
      simp
    have hS_inner : (W : ℂ) * ⟪S, h⟫_ℂ = ∑ k, (w k : ℂ) * (⟪v k, h⟫_ℂ / ⟪v k, u⟫_ℂ) := by
      simp only [S, inner_smul_left, sum_inner, starRingEnd_apply, star_inv₀, star_div₀]
      have hW_conj : star (W : ℂ) = (W : ℂ) := by simp
      rw [hW_conj, ← mul_assoc, mul_inv_cancel₀ hW_ne, one_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw_conj : star (w k : ℂ) = (w k : ℂ) := by simp
      have hconj : star ⟪u, v k⟫_ℂ = ⟪v k, u⟫_ℂ := inner_conj_symm _ _
      rw [hw_conj, hconj]
      ring
    have hre_eq : W * ‖h‖ ^ 2 = ∑ k, w k * (⟪v k, h⟫_ℂ / ⟪v k, u⟫_ℂ).re := by
      have hre := congrArg Complex.re hS_inner
      rw [hSh, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_sum]
        at hre
      simpa [Complex.mul_re] using hre
    rw [sub_zero, mul_assoc, hre_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hderiv_zero : 2 * W * ‖h‖ ^ 2 = 0 := hlocal.hasDerivAt_eq_zero hφ_deriv
  have hh_norm : ‖h‖ = 0 := by
    have hsq0 : ‖h‖ ^ 2 = 0 := (mul_eq_zero.mp hderiv_zero).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp hsq0
  exact (sub_eq_zero.mp (norm_eq_zero.mp hh_norm)).symm

end LagrangeMultiplier

/-! ### 3. Equal-weight Lagrange multiplier equation and maximizer lower bound -/

section EqualWeight

/-- **Equal-weight Lagrange multiplier lemma (`\label{eq1}`)**: if `0 < n` unit vectors
`v : Fin n → H` in a complex inner product space `H` have a unit maximizer `u` of
`w ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖` on `Metric.sphere (0 : H) 1`, then
`u = (n : ℂ)⁻¹ • ∑ k, (⟪u, v k⟫_ℂ)⁻¹ • v k`. -/
theorem InnerProductSpace.eq_inv_sum_of_isMaxOn_prod_norm_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} (hn : 0 < n) {v : Fin n → H}
    (hv : ∀ k, ‖v k‖ = 1) {u : H} (hu : u ∈ Metric.sphere (0 : H) 1)
    (hmax : IsMaxOn (fun w : H ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖) (Metric.sphere (0 : H) 1) u) :
    u = (n : ℂ)⁻¹ • ∑ k, (⟪u, v k⟫_ℂ)⁻¹ • v k := by
  have hmax' : IsMaxOn (fun w : H ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖ ^ (1 : ℝ)) (Metric.sphere (0 : H) 1) u := by
    simpa [Real.rpow_one] using hmax
  have heq := eq_weighted_sum_of_isMaxOn_prod_norm_inner_pos hn hv (fun _ ↦ zero_lt_one) hu hmax'
  simpa [div_eq_mul_inv] using heq

private lemma hasDerivAt_re_prod_erase_ray {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (hn : 0 < n) {v : Fin n → H} {u : H} (k : Fin n)
    (hvk_norm : ‖v k‖ = 1) (hinner_ne : ∀ j, ⟪v j, u⟫_ℂ ≠ 0)
    (hlag : u = (n : ℂ)⁻¹ • ∑ j, (⟪u, v j⟫_ℂ)⁻¹ • v j) :
    HasDerivAt
      (fun s : ℝ ↦
        (∏ j ∈ Finset.univ.erase k,
          (⟪v j, (((-s : ℝ) : ℂ) * ⟪v k, u⟫_ℂ) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ)).re)
      (1 - (n : ℝ) * ‖⟪v k, u⟫_ℂ‖ ^ 2) 0 := by
  let α : ℂ := ⟪v k, u⟫_ℂ
  have hα_ne : α ≠ 0 := hinner_ne k
  let z_ray : ℝ → ℂ := fun s ↦ ((-s : ℝ) : ℂ) * α
  have hz_deriv : HasDerivAt z_ray (-α) 0 := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [z_ray] using h1.mul_const α
  have hfactor : ∀ j ∈ Finset.univ.erase k,
      HasDerivAt (fun s : ℝ ↦ ⟪v j, (z_ray s) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ)
        ((-α) * (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ)) 0 := fun j _ ↦ by
    have hlin : (fun s : ℝ ↦ ⟪v j, (z_ray s) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ) =
        fun s : ℝ ↦ z_ray s * (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ) + 1 := by
      ext s
      simp only [inner_add_right, inner_smul_right]
      rw [add_div, div_self (hinner_ne j), mul_div_assoc]
    rw [hlin]
    exact (hz_deriv.mul_const (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ)).add_const 1
  have hprod_deriv := HasDerivAt.fun_finsetProd hfactor
  have hval0 : ∀ j ∈ Finset.univ.erase k,
      ⟪v j, (z_ray 0) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ = 1 := fun j _ ↦ by
    simp [z_ray, div_self (hinner_ne j)]
  have hsum_eq : ∑ j ∈ Finset.univ.erase k,
      (∏ m ∈ (Finset.univ.erase k).erase j, (⟪v m, (z_ray 0) • v k + u⟫_ℂ / ⟪v m, u⟫_ℂ)) •
        ((-α) * (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ)) =
      (-α) * ∑ j ∈ Finset.univ.erase k, ⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_congr rfl (fun m hm ↦ hval0 m (Finset.erase_subset _ _ hm)),
      Finset.prod_const_one, one_smul]
  have hlag_inner : ⟪u, v k⟫_ℂ = (n : ℂ)⁻¹ * ∑ j, ⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ := by
    conv_lhs => rw [hlag]
    simp only [inner_smul_left, sum_inner, starRingEnd_apply, star_inv₀]
    have hn_conj : star (n : ℂ) = (n : ℂ) := by simp
    rw [hn_conj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_conj_symm (v j) u, Complex.star_def, div_eq_inv_mul]
  have hall_sum : ∑ j, ⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ = (n : ℂ) * star α := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hst : ⟪u, v k⟫_ℂ = star α := by rw [← inner_conj_symm]; rfl
    rw [hst] at hlag_inner
    calc ∑ j, ⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ
        = (n : ℂ) * ((n : ℂ)⁻¹ * ∑ j, ⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      _ = (n : ℂ) * star α := by rw [← hlag_inner]
  have hsub : ∑ j ∈ Finset.univ.erase k, ⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ =
      (n : ℂ) * star α - α⁻¹ := by
    have hkk : ⟪v k, v k⟫_ℂ / ⟪v k, u⟫_ℂ = α⁻¹ := by
      rw [inner_self_eq_norm_sq_to_K, hvk_norm]
      simp [α]
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ ⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ)
      (Finset.mem_univ k)
    rw [hall_sum, hkk] at hadd
    exact eq_sub_of_add_eq' hadd
  have hprod_val : (-α) * ((n : ℂ) * star α - α⁻¹) = 1 - (n : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    have hmc : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (-α) * ((n : ℂ) * star α - α⁻¹)
        = -((n : ℂ) * (star α * α)) + α⁻¹ * α := by ring
      _ = 1 - (n : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [hmc, inv_mul_cancel₀ hα_ne]; ring
  have hp_ray :
      HasDerivAt
        (fun s : ℝ ↦ ∏ j ∈ Finset.univ.erase k, (⟪v j, (z_ray s) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ))
        (1 - (n : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ)) 0 := by
    convert hprod_deriv using 1
    rw [hsum_eq, hsub, hprod_val]
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp_ray
  convert hre using 1
  · ext s
    simp [z_ray, α]
  · simp [-Complex.ofReal_pow, α]

/-- **Equal-weight maximizer lower bound (Ortega-Moreno)**: if `v : Fin n → H` are unit vectors
in a complex inner product space `H` and `u ∈ Metric.sphere (0 : H) 1` maximizes
`w ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖` on `Metric.sphere (0 : H) 1`, then `1 / √n ≤ ‖⟪v k, u⟫_ℂ‖` for every
`k`. -/
theorem InnerProductSpace.inv_sqrt_le_norm_inner_of_isMaxOn_prod_norm_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {v : Fin n → H}
    (hv : ∀ k, ‖v k‖ = 1) {u : H} (hu : u ∈ Metric.sphere (0 : H) 1)
    (hmax : IsMaxOn (fun w : H ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖) (Metric.sphere (0 : H) 1) u) :
    ∀ k, 1 / Real.sqrt n ≤ ‖⟪v k, u⟫_ℂ‖ := by
  intro k
  by_contra hlt
  push Not at hlt
  have hn : 0 < n := Fin.pos k
  have hu_norm : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu
  have hinner_ne : ∀ j, ⟪v j, u⟫_ℂ ≠ 0 :=
    InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner hv hmax
  have hlag := InnerProductSpace.eq_inv_sum_of_isMaxOn_prod_norm_inner hn hv hu hmax
  let α : ℂ := ⟪v k, u⟫_ℂ
  have hα_ne : α ≠ 0 := hinner_ne k
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
  let u_z : ℂ → H := fun z ↦ z • v k + u
  have hu_z_sq : ∀ z : ℂ, ‖u_z z‖ ^ 2 = ‖z + α‖ ^ 2 - ‖α‖ ^ 2 + 1 := fun z ↦ by
    have h1 := norm_add_sq (𝕜 := ℂ) (z • v k) u
    have h2 := norm_add_sq (𝕜 := ℂ) (z • (1 : ℂ)) α
    have hre : RCLike.re ⟪z • v k, u⟫_ℂ = RCLike.re ⟪z • (1 : ℂ), α⟫_ℂ := by
      simp [inner_smul_left, α]
      ring
    simp only [norm_smul, hv k, mul_one, hu_norm, one_pow, norm_one] at h1 h2
    rw [smul_eq_mul, mul_one] at h2 hre
    change ‖z • v k + u‖ ^ 2 = _ at h1
    linarith
  have hC_sphere : ∀ z ∈ frontier (Metric.ball (-α) ‖α‖), u_z z ∈ Metric.sphere (0 : H) 1 := by
    intro z hz
    rw [frontier_ball (-α) hα_pos.ne', mem_sphere_iff_norm, sub_neg_eq_add] at hz
    have hsq : ‖u_z z‖ ^ 2 = 1 := by rw [hu_z_sq, hz]; ring
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (u_z z)])
  have hvk_uz : ∀ z : ℂ, ⟪v k, u_z z⟫_ℂ = z + α := fun z ↦ by
    simp only [u_z, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv k]
    simp [α]
  let p : ℂ → ℂ := fun z ↦
    ∏ j ∈ Finset.univ.erase k, (⟪v j, u_z z⟫_ℂ / ⟪v j, u⟫_ℂ)
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    have h0 : ∀ j, ⟪v j, u_z 0⟫_ℂ / ⟪v j, u⟫_ℂ = 1 := fun j ↦ by
      simp [u_z, div_self (hinner_ne j)]
    simp [h0]
  have hp_bd : ∀ z ∈ frontier (Metric.ball (-α) ‖α‖), ‖p z‖ ≤ 1 := by
    intro z hz
    have hmem := hC_sphere z hz
    rw [frontier_ball (-α) hα_pos.ne', mem_sphere_iff_norm, sub_neg_eq_add] at hz
    have hprod_le : ∏ j, ‖⟪v j, u_z z⟫_ℂ‖ ≤ ∏ j, ‖⟪v j, u⟫_ℂ‖ := hmax hmem
    have hsplit_uz : ∏ j, ‖⟪v j, u_z z⟫_ℂ‖ =
        ‖α‖ * ∏ j ∈ Finset.univ.erase k, ‖⟪v j, u_z z⟫_ℂ‖ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖⟪v j, u_z z⟫_ℂ‖) (Finset.mem_univ k),
        hvk_uz, hz]
    have hsplit_u : ∏ j, ‖⟪v j, u⟫_ℂ‖ =
        ‖α‖ * ∏ j ∈ Finset.univ.erase k, ‖⟪v j, u⟫_ℂ‖ :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ‖⟪v j, u⟫_ℂ‖) (Finset.mem_univ k)).symm
    rw [hsplit_uz, hsplit_u] at hprod_le
    have herase_le := le_of_mul_le_mul_left hprod_le hα_pos
    have hden_pos : 0 < ∏ j ∈ Finset.univ.erase k, ‖⟪v j, u⟫_ℂ‖ :=
      Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hinner_ne j)
    calc ‖p z‖ = ∏ j ∈ Finset.univ.erase k, (‖⟪v j, u_z z⟫_ℂ‖ / ‖⟪v j, u⟫_ℂ‖) := by
          simp only [p, norm_prod, norm_div]
      _ = (∏ j ∈ Finset.univ.erase k, ‖⟪v j, u_z z⟫_ℂ‖) /
            (∏ j ∈ Finset.univ.erase k, ‖⟪v j, u⟫_ℂ‖) := by
          simp [Finset.prod_div_distrib]
      _ ≤ 1 := (div_le_one hden_pos).mpr herase_le
  let P : Polynomial ℂ :=
    ∏ j ∈ Finset.univ.erase k, (Polynomial.C (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ) * Polynomial.X + 1)
  have hP_eval : ∀ z : ℂ, P.eval z = p z := fun z ↦ by
    simp only [P, p, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [u_z, inner_add_right, inner_smul_right]
    rw [add_div, div_self (hinner_ne j), mul_div_assoc]
    ring
  let z_ray : ℝ → ℂ := fun s ↦ ((-s : ℝ) : ℂ) * α
  have hre_deriv : HasDerivAt (fun s : ℝ ↦ (p (z_ray s)).re) (1 - (n : ℝ) * ‖α‖ ^ 2) 0 :=
    hasDerivAt_re_prod_erase_ray hn k (hv k) hinner_ne hlag
  have hderiv_pos : 0 < 1 - (n : ℝ) * ‖α‖ ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq_lt : ‖α‖ ^ 2 < (1 / Real.sqrt n) ^ 2 := by
      have hlt' : ‖α‖ < 1 / Real.sqrt n := hlt
      exact pow_lt_pow_left₀ hlt' (norm_nonneg α) two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le] at hsq_lt
    have hmul : (n : ℝ) * ‖α‖ ^ 2 < 1 := by
      calc (n : ℝ) * ‖α‖ ^ 2 < (n : ℝ) * (1 / (n : ℝ)) :=
            mul_lt_mul_of_pos_left hsq_lt hn_pos
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    linarith
  have htend := hre_deriv.tendsto_slope_zero_right
  have hev_slope : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s⁻¹ * ((p (z_ray s)).re - (p (z_ray 0)).re) := by
    simpa only [zero_add, smul_eq_mul] using htend.eventually (Ioi_mem_nhds hderiv_pos)
  have hev_lt1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨s, hs_slope, hs_lt1, hs_pos⟩ := (hev_slope.and (hev_lt1.and self_mem_nhdsWithin)).exists
  change 0 < s at hs_pos
  have hz_ball : z_ray s ∈ Metric.ball (-α) ‖α‖ := by
    rw [mem_ball_iff_norm, sub_neg_eq_add]
    have hadd : z_ray s + α = ((1 - s : ℝ) : ℂ) * α := by
      simp [z_ray]
      ring
    rw [hadd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs_lt1).le]
    exact mul_lt_of_lt_one_left hα_pos (sub_lt_self 1 hs_pos)
  have hnorm_gt1 : 1 < ‖P.eval (z_ray s)‖ := by
    have hdiff_pos : 0 < (p (z_ray s)).re - (p (z_ray 0)).re := by
      have h := mul_pos hs_pos hs_slope
      rwa [mul_inv_cancel_left₀ hs_pos.ne'] at h
    have hz0 : z_ray 0 = 0 := by simp [z_ray]
    rw [hz0, hp0, Complex.one_re] at hdiff_pos
    have hre_gt1 : 1 < (p (z_ray s)).re := by linarith
    rw [hP_eval]
    exact hre_gt1.trans_le (Complex.re_le_norm _)
  have hnorm_le1 : ‖P.eval (z_ray s)‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      P.differentiable.diffContOnCl (fun z hz ↦ by rw [hP_eval]; exact hp_bd z hz)
      (subset_closure hz_ball)
  linarith

end EqualWeight

/-! ### 4. Weighted Lagrange multiplier equation -/

section Weighted

/-- **Weighted Lagrange multiplier lemma (Ortega-Moreno)**: if `v : Fin n → H` are unit vectors
in a complex inner product space `H`, `t : Fin n → ℝ` are positive weights satisfying
`∑ k, t k ^ 2 = 1`, and `u ∈ Metric.sphere (0 : H) 1` maximizes
`w ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖ ^ (t k ^ 2)` on `Metric.sphere (0 : H) 1`, then
`u = ∑ k, (((t k ^ 2 : ℝ) : ℂ) / ⟪u, v k⟫_ℂ) • v k`. -/
theorem InnerProductSpace.eq_weighted_sum_of_isMaxOn_prod_norm_inner_rpow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {v : Fin n → H}
    (hv : ∀ k, ‖v k‖ = 1) {t : Fin n → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_sum : ∑ k, t k ^ 2 = 1)
    {u : H} (hu : u ∈ Metric.sphere (0 : H) 1)
    (hmax : IsMaxOn (fun w : H ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖ ^ (t k ^ 2)) (Metric.sphere (0 : H) 1) u) :
    u = ∑ k, (((t k ^ 2 : ℝ) : ℂ) / ⟪u, v k⟫_ℂ) • v k := by
  have hn : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst h0
    simp at ht_sum
  have heq := eq_weighted_sum_of_isMaxOn_prod_norm_inner_pos hn hv
    (fun k ↦ sq_pos_of_pos (ht_pos k)) hu hmax
  simpa [ht_sum] using heq

end Weighted

/-! ### 5. Non-orthogonal and weighted joint non-vacuity witnesses -/

section Witnesses

/-- Non-orthogonal benchmark witness on `EuclideanSpace ℂ (Fin 2)`: the unit pair
`v₀ = (1, 0)` and `v₁ = (3/5, 4/5)` achieves `IsMaxOn (fun w ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖)` on
`Metric.sphere 0 1` at `u₀ = (2/√5, 1/√5)`, jointly witnessing all hypotheses of
`InnerProductSpace.eq_inv_sum_of_isMaxOn_prod_norm_inner` and
`InnerProductSpace.inv_sqrt_le_norm_inner_of_isMaxOn_prod_norm_inner`. -/
theorem InnerProductSpace.isMaxOn_nonOrthogonalPair_finTwo :
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦
      if i = 0 then WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 0)
      else WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 / 5 : ℂ) else 4 / 5)
    let u₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then ((2 / Real.sqrt 5 : ℝ) : ℂ)
        else ((1 / Real.sqrt 5 : ℝ) : ℂ))
    (∀ k, ‖v k‖ = 1) ∧ ⟪v 0, v 1⟫_ℂ ≠ 0 ∧ u₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      IsMaxOn (fun w : EuclideanSpace ℂ (Fin 2) ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖)
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) u₀ := by
  intro v u₀
  have hv : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    fin_cases k
    · have hsq : ‖v 0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v 0)])
    · have hsq : ‖v 1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]
        norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v 1)])
  have hnonorth : ⟪v 0, v 1⟫_ℂ ≠ 0 := by
    have heq : ⟪v 0, v 1⟫_ℂ = (3 / 5 : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [v]
    rw [heq]
    norm_num
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖((2 / Real.sqrt 5 : ℝ) : ℂ)‖ ^ 2 + ‖((1 / Real.sqrt 5 : ℝ) : ℂ)‖ ^ 2 = 1
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u₀])
  have hprod_u₀ : (∏ k, ‖⟪v k, u₀⟫_ℂ‖) = 4 / 5 := by
    have h0 : ⟪v 0, u₀⟫_ℂ = ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [v, u₀]
    have h1 : ⟪v 1, u₀⟫_ℂ = ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [v, u₀]
      ring
    rw [Fin.prod_univ_two, h0, h1]
    simp only [Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_two (Real.sqrt_nonneg 5))]
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  refine ⟨hv, hnonorth, hu₀_mem, fun w hw ↦ ?_⟩
  change (∏ k, ‖⟪v k, w⟫_ℂ‖) ≤ ∏ k, ‖⟪v k, u₀⟫_ℂ‖
  rw [hprod_u₀, Fin.prod_univ_two]
  have hw_sq : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm] at hw
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hw
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa using h
  have hw0 : ‖⟪v 0, w⟫_ℂ‖ = ‖w 0‖ := by
    have heq : ⟪v 0, w⟫_ℂ = w 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [v]
    rw [heq]
  have hw1 : ‖⟪v 1, w⟫_ℂ‖ ≤ (3 / 5 : ℝ) * ‖w 0‖ + (4 / 5 : ℝ) * ‖w 1‖ := by
    have heq : ⟪v 1, w⟫_ℂ = (3 / 5 : ℂ) * w 0 + (4 / 5 : ℂ) * w 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [v]
      ring
    rw [heq]
    calc ‖(3 / 5 : ℂ) * w 0 + (4 / 5 : ℂ) * w 1‖
        ≤ ‖(3 / 5 : ℂ) * w 0‖ + ‖(4 / 5 : ℂ) * w 1‖ := norm_add_le _ _
      _ = (3 / 5 : ℝ) * ‖w 0‖ + (4 / 5 : ℝ) * ‖w 1‖ := by
          rw [norm_mul, norm_mul]
          norm_num
  have halg : ‖w 0‖ * ((3 / 5 : ℝ) * ‖w 0‖ + (4 / 5 : ℝ) * ‖w 1‖) ≤ 4 / 5 := by
    have hdiff : 4 / 5 - ‖w 0‖ * ((3 / 5 : ℝ) * ‖w 0‖ + (4 / 5 : ℝ) * ‖w 1‖) =
        1 / 5 * (‖w 0‖ - 2 * ‖w 1‖) ^ 2 := by
      calc 4 / 5 - ‖w 0‖ * ((3 / 5 : ℝ) * ‖w 0‖ + (4 / 5 : ℝ) * ‖w 1‖)
          = 4 / 5 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) -
              ‖w 0‖ * ((3 / 5 : ℝ) * ‖w 0‖ + (4 / 5 : ℝ) * ‖w 1‖) := by rw [hw_sq, mul_one]
        _ = 1 / 5 * (‖w 0‖ - 2 * ‖w 1‖) ^ 2 := by ring
    nlinarith [sq_nonneg (‖w 0‖ - 2 * ‖w 1‖)]
  calc ‖⟪v 0, w⟫_ℂ‖ * ‖⟪v 1, w⟫_ℂ‖
      ≤ ‖w 0‖ * ((3 / 5 : ℝ) * ‖w 0‖ + (4 / 5 : ℝ) * ‖w 1‖) := by
        rw [hw0]
        exact mul_le_mul_of_nonneg_left hw1 (norm_nonneg (w 0))
    _ ≤ 4 / 5 := halg

/-- Weighted joint non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: with orthonormal basis
vectors and unequal positive weights `t = (3/5, 4/5)` (`t₀² + t₁² = 1`), the unit vector
`u₀ = (3/5, 4/5)` maximizes `∏ k, ‖⟪e_k, w⟫_ℂ‖ ^ (t_k ^ 2)` on `Metric.sphere 0 1`, jointly
satisfying all hypotheses of
`InnerProductSpace.eq_weighted_sum_of_isMaxOn_prod_norm_inner_rpow`. -/
theorem InnerProductSpace.isMaxOn_weightedOrthonormal_finTwo :
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ
    let t : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 / 5 else 4 / 5
    let u₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun j : Fin 2 ↦ ((t j : ℝ) : ℂ))
    (∀ k, ‖v k‖ = 1) ∧ (∀ k, 0 < t k) ∧ (∑ k, t k ^ 2 = 1) ∧
      u₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      IsMaxOn (fun w : EuclideanSpace ℂ (Fin 2) ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖ ^ (t k ^ 2))
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) u₀ := by
  intro v t u₀
  have hv : ∀ k, ‖v k‖ = 1 := fun k ↦ (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by fin_cases k <;> norm_num [t]
  have ht_sum : ∑ k, t k ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [t]
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖((t 0 : ℝ) : ℂ)‖ ^ 2 + ‖((t 1 : ℝ) : ℂ)‖ ^ 2 = 1
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (ht_pos 0).le,
        Real.norm_of_nonneg (ht_pos 1).le]
      norm_num [t]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u₀])
  refine ⟨hv, ht_pos, ht_sum, hu₀_mem, fun w hw ↦ ?_⟩
  have hw_sq : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm] at hw
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hw
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa using h
  have hinner_w : ∀ k, ‖⟪v k, w⟫_ℂ‖ = ‖w k‖ := fun k ↦ by
    dsimp only [v]
    rw [EuclideanSpace.basisFun_inner]
  have hinner_u₀ : ∀ k, ‖⟪v k, u₀⟫_ℂ‖ = t k := fun k ↦ by
    dsimp only [v]
    rw [EuclideanSpace.basisFun_inner]
    change ‖((t k : ℝ) : ℂ)‖ = t k
    rw [Complex.norm_real, Real.norm_of_nonneg (ht_pos k).le]
  change (∏ k, ‖⟪v k, w⟫_ℂ‖ ^ (t k ^ 2)) ≤ ∏ k, ‖⟪v k, u₀⟫_ℂ‖ ^ (t k ^ 2)
  simp_rw [Fin.prod_univ_two, hinner_w, hinner_u₀]
  let a : ℝ := t 0 ^ 2
  let b : ℝ := t 1 ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos (ht_pos 0)
  have hb_pos : 0 < b := sq_pos_of_pos (ht_pos 1)
  have hab : a + b = 1 := by simpa [a, b, Fin.sum_univ_two] using ht_sum
  have hamgm := Real.geom_mean_le_arith_mean2_weighted ha_pos.le hb_pos.le
    (div_nonneg (sq_nonneg ‖w 0‖) ha_pos.le) (div_nonneg (sq_nonneg ‖w 1‖) hb_pos.le) hab
  have hrhs : a * (‖w 0‖ ^ 2 / a) + b * (‖w 1‖ ^ 2 / b) = 1 := by
    rw [mul_div_cancel₀ _ ha_pos.ne', mul_div_cancel₀ _ hb_pos.ne', hw_sq]
  rw [hrhs, Real.div_rpow (sq_nonneg _) ha_pos.le, Real.div_rpow (sq_nonneg _) hb_pos.le] at hamgm
  have hmul : (‖w 0‖ ^ 2) ^ a * (‖w 1‖ ^ 2) ^ b ≤ a ^ a * b ^ b := by
    calc (‖w 0‖ ^ 2) ^ a * (‖w 1‖ ^ 2) ^ b
        = ((‖w 0‖ ^ 2) ^ a / a ^ a * ((‖w 1‖ ^ 2) ^ b / b ^ b)) * (a ^ a * b ^ b) := by
          field_simp [(Real.rpow_pos_of_pos ha_pos a).ne', (Real.rpow_pos_of_pos hb_pos b).ne']
      _ ≤ 1 * (a ^ a * b ^ b) :=
          mul_le_mul_of_nonneg_right hamgm (mul_nonneg (Real.rpow_nonneg ha_pos.le a)
            (Real.rpow_nonneg hb_pos.le b))
      _ = a ^ a * b ^ b := one_mul _
  have hsq_rpow : (‖w 0‖ ^ a * ‖w 1‖ ^ b) ^ 2 ≤ (t 0 ^ a * t 1 ^ b) ^ 2 := by
    have hpow : ∀ x : ℝ, 0 ≤ x → ∀ c : ℝ, (x ^ c) ^ 2 = (x ^ 2) ^ c := fun x hx c ↦ by
      rw [← Real.rpow_natCast (x ^ c) 2, ← Real.rpow_mul hx, mul_comm c _, Real.rpow_mul hx,
        Real.rpow_natCast]
    rw [mul_pow, mul_pow, hpow _ (norm_nonneg _) a, hpow _ (norm_nonneg _) b,
      hpow _ (ht_pos 0).le a, hpow _ (ht_pos 1).le b]
    exact hmul
  exact le_of_sq_le_sq hsq_rpow (mul_nonneg (Real.rpow_nonneg (ht_pos 0).le a)
    (Real.rpow_nonneg (ht_pos 1).le b))

end Witnesses

end Papers.arxiv_2111_03961
