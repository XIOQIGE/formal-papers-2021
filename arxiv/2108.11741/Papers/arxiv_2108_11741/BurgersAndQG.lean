module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11741.Defs

/-!
# Section 1 Potential Burgers Dissipation (`\eqref{e12}`) and 1D QG Identity

This module formalizes the two Section 1 analytical identities and counterexample for special
cases of `\eqref{e11}` in Zhang, Xu, and Li:

1. **Potential Burgers energy dissipation (`\eqref{e12}`, lines 105–116)**: for the equation
   `u_t - u_x^2 + κ Λ^α u = 0` (`a = 0, b = 1` in `\eqref{e11}`), differentiating in `x` yields
   `v_t - 2 v v_x + κ Λ^α v = 0` for `v = u_x` (`derivative_burgersPotentialRHS_eq`), and the `H⁰`
   inner product of `(u_x^2)_x` against `u_x` vanishes identically on real-valued periodic
   profiles (`inner_derivative_derivative_sq_self_zero`), yielding the homogeneous `Ḣ¹` energy
   dissipation identity
   `Re ⟪(u_x^2 - κ Λ^α u)_x, u_x⟫_{H⁰} = -κ ‖Λ^{α/2} u_x‖_{H⁰}^2 ≤ 0`
   (`burgersPotential_h1_seminorm_dissipation`). By contrast, on `u(x) = 2 cos x + 2 cos(2 x)`
   (`burgersTestProfile`) and its scalar multiples `r • u`, both the `H⁰` (`L²`) pairing and the
   full `H¹` pairing are strictly positive for every `κ ≥ 0` and `0 < α ≤ 2`
   (`exists_counterexample_burgersPotential_h0_pairing`,
   `exists_counterexample_burgersPotential_h1_pairing`).
2. **Differentiated 1D quasi-geostrophic identity (lines 125–131)**: setting `θ = u_x`,
   differentiating `nonlocalTransportRHS κ α hα hα1 u` yields `(θ H θ)_x - κ Λ^α θ`
   (`derivative_nonlocalTransportRHS_eq_qg`).

## Main declarations

* `Papers.arxiv_2108_11741.burgersPotentialRHS`: right-hand side `u_x^2 - κ Λ^α u` of
  `\eqref{e12}`.
* `Papers.arxiv_2108_11741.derivative_burgersPotentialRHS_eq`: differentiated potential Burgers
  right-hand side `2 u_x u_{xx} - κ Λ^α u_x`.
* `Papers.arxiv_2108_11741.inner_derivative_derivative_sq_self_zero`,
  `Papers.arxiv_2108_11741.burgersPotential_h1_seminorm_dissipation`: exact `Ḣ¹` energy
  dissipation identity for `\eqref{e12}`.
* `Papers.arxiv_2108_11741.burgersTestProfile`,
  `Papers.arxiv_2108_11741.exists_counterexample_burgersPotential_h0_pairing`,
  `Papers.arxiv_2108_11741.exists_counterexample_burgersPotential_h1_pairing`: genuine-carrier
  counterexamples showing that neither the `H⁰` (`L²`) nor the full `H¹` pairing in `\eqref{e12}`
  is nonpositive on real-valued `H³` profiles.
* `Papers.arxiv_2108_11741.derivative_nonlocalTransportRHS_eq_qg`: differentiated 1D QG form
  `θ_t - (θ H θ)_x + κ Λ^α θ = 0` for `θ = u_x`.

## Source correspondence

* `main.tex`:
  - `\eqref{e12}` (lines 105–116): `Papers.arxiv_2108_11741.burgersPotentialRHS`,
    `Papers.arxiv_2108_11741.derivative_burgersPotentialRHS_eq`,
    `Papers.arxiv_2108_11741.inner_derivative_derivative_sq_self_zero`,
    `Papers.arxiv_2108_11741.burgersPotential_h1_seminorm_dissipation`,
    `Papers.arxiv_2108_11741.exists_counterexample_burgersPotential_h0_pairing`,
    `Papers.arxiv_2108_11741.exists_counterexample_burgersPotential_h1_pairing`.
  - Section 1 differentiated QG system (lines 125–131):
    `Papers.arxiv_2108_11741.derivative_nonlocalTransportRHS_eq_qg`.

## Formalization Notes

* In `\eqref{e12}` (line 114), the paper writes `d/dt ‖u(t)‖_{H¹} ≤ 0`; the `Ḣ¹` seminorm
  `‖u_x(t)‖_{L²}^2` satisfies `d/dt ‖u_x(t)‖_{L²}^2 = -2 κ ‖Λ^{α/2} u_x‖_{L²}^2 ≤ 0`
  unconditionally (`burgersPotential_h1_seminorm_dissipation`), whereas both the `H⁰` (`L²`) and
  full `H¹` pairings are strictly positive on `r • burgersTestProfile` for every `κ ≥ 0` and
  `0 < α ≤ 2` (`exists_counterexample_burgersPotential_h0_pairing`,
  `exists_counterexample_burgersPotential_h1_pairing`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

/-- On `AddCircle (2 * π)`, `(derivative (2 * π) h a).coeff k = i k a.coeff k`. -/
private lemma coeff_derivative_two_pi_aux {s t : ℝ} (h : s + 1 ≤ t)
    (a : CircleSobolev t ℂ) (k : ℤ) :
    (derivative (2 * π) h a).coeff k = Complex.I * (k : ℂ) * a.coeff k := by
  rw [coeff_derivative]
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [smul_eq_mul]
  push_cast
  field_simp [h2pi]

/-- Right-hand side `u_x^2 - κ Λ^α u` of `\eqref{e12}` (`a = 0, b = 1` in `\eqref{e11}`), mapping
`CircleSobolev 3 ℂ` into `CircleSobolev 1 ℂ` for `0 < α ≤ 2`. -/
def burgersPotentialRHS (κ α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2)
    (u : CircleSobolev 3 ℂ) : CircleSobolev 1 ℂ :=
  inclusion (by norm_num : (1 : ℝ) ≤ 2)
      (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u *
        derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) -
    (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u

/-- Differentiating `burgersPotentialRHS κ α hα hα2 u` yields `2 u_x u_{xx} - κ Λ^α u_x`
(Section 1, lines 110–113: `v_t - 2 v v_x + κ Λ^α v = 0` for `v = u_x`). -/
theorem derivative_burgersPotentialRHS_eq (κ α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2)
    (u : CircleSobolev 3 ℂ) :
    derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (burgersPotentialRHS κ α hα hα2 u) =
      (2 : ℂ) •
          inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (convolution (by norm_num : (1 / 2 : ℝ) < 1) (.mul ℂ ℂ)
              (inclusion (by norm_num : (1 : ℝ) ≤ 2)
                (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u))
              (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
                (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u))) -
        (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (0 : ℝ) + α ≤ 2)
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) := by
  ext k
  dsimp [burgersPotentialRHS]
  obtain ⟨v, hv⟩ : ∃ v, v = derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u := ⟨_, rfl⟩
  rw [← hv]
  have hprod :
      Complex.I * (k : ℂ) * (v * v).coeff k =
        (2 : ℂ) *
          (convolution (by norm_num : (1 / 2 : ℝ) < 1) (.mul ℂ ℂ)
            (inclusion (by norm_num : (1 : ℝ) ≤ 2) v)
            (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v)).coeff k := by
    rw [coeff_mul, coeff_convolution_apply]
    simp only [ContinuousLinearMap.mul_apply', ← tsum_mul_left]
    have hdv_summ : Summable fun l : ℤ ↦ |(l : ℝ)| * ‖v.coeff l‖ := by
      have h1 := summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1)
        (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v)
      refine h1.congr fun l ↦ ?_
      rw [coeff_derivative_two_pi_aux, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast]
    have hv_bound : ∀ m : ℤ, ‖v.coeff m‖ ≤ ‖v‖ := by
      intro m
      have hsq : weight (2 * 2) m * ‖v.coeff m‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        (hasSum_norm_sq v).tsum_eq ▸ (hasSum_norm_sq v).summable.le_tsum m fun _ _ ↦
          mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
      have hw : 1 ≤ weight (2 * 2) m := by
        rw [weight_def]
        exact Real.one_le_rpow (by linarith [abs_nonneg (m : ℝ)]) (by norm_num)
      have hsq1 : ‖v.coeff m‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v.coeff m‖]
      nlinarith [norm_nonneg (v.coeff m), norm_nonneg v]
    have hs1 : Summable fun l : ℤ ↦
        (inclusion (by norm_num : (1 : ℝ) ≤ 2) v).coeff (k - l) *
          (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v).coeff l := by
      refine Summable.of_norm_bounded (hdv_summ.mul_left ‖v‖) fun l ↦ ?_
      rw [norm_mul, coeff_inclusion, coeff_derivative_two_pi_aux, norm_mul,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_right (hv_bound (k - l))
        (mul_nonneg (abs_nonneg (l : ℝ)) (norm_nonneg (v.coeff l)))
    have hs2 : Summable fun l : ℤ ↦
        (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v).coeff (k - l) *
          (inclusion (by norm_num : (1 : ℝ) ≤ 2) v).coeff l := by
      let e : ℤ ≃ ℤ :=
        { toFun := fun l ↦ k - l
          invFun := fun l ↦ k - l
          left_inv := fun l ↦ sub_sub_cancel k l
          right_inv := fun l ↦ sub_sub_cancel k l }
      rw [← e.summable_iff]
      refine hs1.congr fun l ↦ ?_
      dsimp [e]
      rw [sub_sub_cancel, mul_comm]
    have hterm_eq : ∀ l : ℤ,
        Complex.I * (k : ℂ) * (v.coeff (k - l) * v.coeff l) =
          (inclusion (by norm_num : (1 : ℝ) ≤ 2) v).coeff (k - l) *
            (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v).coeff l +
          (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v).coeff (k - l) *
            (inclusion (by norm_num : (1 : ℝ) ≤ 2) v).coeff l := by
      intro l
      rw [coeff_inclusion, coeff_derivative_two_pi_aux, coeff_derivative_two_pi_aux]
      have hsub : ((k - l : ℤ) : ℂ) = (k : ℂ) - (l : ℂ) := Int.cast_sub k l
      rw [hsub]
      ring
    simp_rw [hterm_eq]
    rw [hs1.tsum_add hs2]
    let e : ℤ ≃ ℤ :=
      { toFun := fun l ↦ k - l
        invFun := fun l ↦ k - l
        left_inv := fun l ↦ sub_sub_cancel k l
        right_inv := fun l ↦ sub_sub_cancel k l }
    have hswap : ∑' l : ℤ,
        (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v).coeff (k - l) *
          (inclusion (by norm_num : (1 : ℝ) ≤ 2) v).coeff l =
        ∑' l : ℤ, (inclusion (by norm_num : (1 : ℝ) ≤ 2) v).coeff (k - l) *
          (derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v).coeff l := by
      rw [← e.tsum_eq]
      refine tsum_congr fun l ↦ ?_
      dsimp [e]
      rw [sub_sub_cancel, mul_comm]
    rw [hswap, ← two_mul, ← tsum_mul_left]
  simp only [coeff_derivative_two_pi_aux, coeff_sub, coeff_smul, coeff_inclusion,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sub, hprod, coeff_real_smul, coeff_real_smul, Pi.smul_apply, Pi.smul_apply,
    Complex.real_smul, Complex.real_smul, coeff_fracLaplacian_two_pi,
    coeff_fracLaplacian_two_pi, hv, coeff_derivative_two_pi_aux, smul_eq_mul, smul_eq_mul]
  ring

/-- Frequency-space real-profile preservation under `derivative (2 * π)`. -/
private lemma isRealProfile_derivative_two_pi {s t : ℝ} (h : s + 1 ≤ t)
    {u : CircleSobolev t ℂ} (hu : IsRealProfile u) :
    IsRealProfile (derivative (2 * π) h u) := by
  rw [isRealProfile_iff] at hu ⊢
  intro k
  rw [coeff_derivative_two_pi_aux, coeff_derivative_two_pi_aux, hu k, map_mul, map_mul,
    Complex.conj_I, Int.cast_neg, map_intCast]
  ring

/-- Three-cycle bijection `(a, b) ↦ (b, -(a + b))` on `ℤ × ℤ` used to cancel the cubic transport
flux `∑_{a + b + c = 0} (a + b) v_a v_b v_c = 0`. -/
private def threeCycleEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, -(p.1 + p.2))
  invFun p := (-(p.1 + p.2), p.1)
  left_inv p := by
    ext <;> dsimp; ring
  right_inv p := by
    ext <;> dsimp; ring

/-- Exact cancellation `∫_{-π}^π (u_x^2)_x u_x dx = 0` (`H⁰` inner product) for every real-valued
profile `u ∈ CircleSobolev 3 ℂ`. -/
theorem inner_derivative_derivative_sq_self_zero (u : CircleSobolev 3 ℂ) (hu : IsRealProfile u) :
    inner ℂ
        (derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2)
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u *
            derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u))
        (inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u)) = 0 := by
  let v : CircleSobolev 2 ℂ := derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u
  have hv_real : IsRealProfile v := isRealProfile_derivative_two_pi _ hu
  let dv : CircleSobolev 1 ℂ := derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) v
  have hdv_summ : Summable fun a : ℤ ↦ |(a : ℝ)| * ‖v.coeff a‖ := by
    have h1 := summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1) dv
    refine h1.congr fun a ↦ ?_
    dsimp [dv]
    rw [coeff_derivative_two_pi_aux, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast]
  have hv_summ : Summable fun b : ℤ ↦ ‖v.coeff b‖ :=
    summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 2) v
  have hv_norm_bound : ∀ k : ℤ, ‖v.coeff k‖ ≤ ‖v‖ := by
    intro k
    have hsq_le : weight (2 * 2) k * ‖v.coeff k‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      (hasSum_norm_sq v).tsum_eq ▸ (hasSum_norm_sq v).summable.le_tsum k fun _ _ ↦
        mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
    have hw : 1 ≤ weight (2 * 2) k := by
      rw [weight_def]
      exact Real.one_le_rpow (by linarith [abs_nonneg (k : ℝ)]) (by norm_num)
    have hsq1 : ‖v.coeff k‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v.coeff k‖]
    nlinarith [norm_nonneg (v.coeff k), norm_nonneg v]
  let g : ℤ × ℤ → ℂ := fun p ↦
    Complex.I * ((p.1 + p.2 : ℤ) : ℂ) * v.coeff p.1 * v.coeff p.2 * v.coeff (-(p.1 + p.2))
  have hg_summ : Summable g := by
    have h1 : Summable fun p : ℤ × ℤ ↦ (|(p.1 : ℝ)| * ‖v.coeff p.1‖) * ‖v.coeff p.2‖ :=
      hdv_summ.mul_of_nonneg hv_summ (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _)
    have h2 : Summable fun p : ℤ × ℤ ↦ ‖v.coeff p.1‖ * (|(p.2 : ℝ)| * ‖v.coeff p.2‖) :=
      hv_summ.mul_of_nonneg hdv_summ (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
    have hbound : Summable fun p : ℤ × ℤ ↦
        ((|(p.1 : ℝ)| * ‖v.coeff p.1‖) * ‖v.coeff p.2‖ +
          ‖v.coeff p.1‖ * (|(p.2 : ℝ)| * ‖v.coeff p.2‖)) * ‖v‖ :=
      (h1.add h2).mul_right ‖v‖
    refine Summable.of_norm_bounded hbound fun p ↦ ?_
    dsimp [g]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, Int.cast_add]
    have habs : |(p.1 : ℝ) + (p.2 : ℝ)| ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := abs_add_le _ _
    have hc : ‖v.coeff (-(p.1 + p.2))‖ ≤ ‖v‖ := hv_norm_bound (-(p.1 + p.2))
    have hnonneg : 0 ≤ ‖v.coeff p.1‖ * ‖v.coeff p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hstep1 : |(p.1 : ℝ) + (p.2 : ℝ)| * (‖v.coeff p.1‖ * ‖v.coeff p.2‖) ≤
        (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (‖v.coeff p.1‖ * ‖v.coeff p.2‖) :=
      mul_le_mul_of_nonneg_right habs hnonneg
    calc |(p.1 : ℝ) + (p.2 : ℝ)| * ‖v.coeff p.1‖ * ‖v.coeff p.2‖ * ‖v.coeff (-(p.1 + p.2))‖
        = (|(p.1 : ℝ) + (p.2 : ℝ)| * (‖v.coeff p.1‖ * ‖v.coeff p.2‖)) *
            ‖v.coeff (-(p.1 + p.2))‖ := by ring
      _ ≤ ((|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (‖v.coeff p.1‖ * ‖v.coeff p.2‖)) * ‖v‖ :=
          mul_le_mul hstep1 hc (norm_nonneg _)
            (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hnonneg)
      _ = ((|(p.1 : ℝ)| * ‖v.coeff p.1‖) * ‖v.coeff p.2‖ +
            ‖v.coeff p.1‖ * (|(p.2 : ℝ)| * ‖v.coeff p.2‖)) * ‖v‖ := by ring
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun q ↦ (q.1 - q.2, q.2)
      left_inv := fun p ↦ by ext <;> dsimp; ring
      right_inv := fun q ↦ by ext <;> dsimp; ring }
  have hge_summ : Summable (fun q : ℤ × ℤ ↦ g (e.symm q)) :=
    (e.symm.summable_iff).2 hg_summ
  have hcol_summ : ∀ k : ℤ, Summable fun b : ℤ ↦ g (e.symm (k, b)) := by
    intro k
    have hbound : Summable fun b : ℤ ↦ |(k : ℝ)| * ‖v‖ ^ 2 * ‖v.coeff b‖ :=
      hv_summ.mul_left (|(k : ℝ)| * ‖v‖ ^ 2)
    refine Summable.of_norm_bounded hbound fun b ↦ ?_
    dsimp [g, e]
    have hsub : k - b + b = k := sub_add_cancel k b
    rw [hsub, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast]
    have h1 := hv_norm_bound (k - b)
    have h2 := hv_norm_bound (-k)
    have hprod : ‖v.coeff (k - b)‖ * ‖v.coeff (-k)‖ ≤ ‖v‖ * ‖v‖ :=
      mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    calc |(k : ℝ)| * ‖v.coeff (k - b)‖ * ‖v.coeff b‖ * ‖v.coeff (-k)‖
        = |(k : ℝ)| * (‖v.coeff (k - b)‖ * ‖v.coeff (-k)‖) * ‖v.coeff b‖ := by ring
      _ ≤ |(k : ℝ)| * (‖v‖ * ‖v‖) * ‖v.coeff b‖ := by gcongr
      _ = |(k : ℝ)| * ‖v‖ ^ 2 * ‖v.coeff b‖ := by ring
  have hconj_eq : inner ℂ
      (inclusion (by norm_num : (0 : ℝ) ≤ 2) v)
      (derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2) (v * v)) = ∑' p : ℤ × ℤ, g p := by
    rw [inner_eq_tsum]
    have hterm : ∀ k : ℤ,
        (weight (2 * 0) k : ℂ) *
            inner ℂ ((inclusion (by norm_num : (0 : ℝ) ≤ 2) v).coeff k)
              ((derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2) (v * v)).coeff k) =
          ∑' b : ℤ, g (e.symm (k, b)) := by
      intro k
      rw [mul_zero, weight_zero_left, Complex.ofReal_one, one_mul, coeff_inclusion,
        RCLike.inner_apply, coeff_derivative_two_pi_aux, coeff_mul,
        ← (isRealProfile_iff v).1 hv_real k, ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun b ↦ ?_
      dsimp [g, e]
      have hsub : k - b + b = k := sub_add_cancel k b
      rw [hsub]
      ring
    simp_rw [hterm]
    have hprod_split : ∑' q : ℤ × ℤ, g (e.symm q) =
        ∑' k : ℤ, ∑' b : ℤ, g (e.symm (k, b)) :=
      hge_summ.tsum_prod' hcol_summ
    rw [← e.symm.tsum_eq g, hprod_split]
  have h3 : (3 : ℂ) * ∑' p : ℤ × ℤ, g p = 0 := by
    have h1 : ∑' p : ℤ × ℤ, g p = ∑' p : ℤ × ℤ, g (threeCycleEquiv p) :=
      (threeCycleEquiv.tsum_eq g).symm
    have h2 : ∑' p : ℤ × ℤ, g p = ∑' p : ℤ × ℤ, g (threeCycleEquiv (threeCycleEquiv p)) := by
      rw [h1, ← threeCycleEquiv.tsum_eq (fun p ↦ g (threeCycleEquiv p))]
    have hs1 : Summable fun p : ℤ × ℤ ↦ g (threeCycleEquiv p) :=
      threeCycleEquiv.summable_iff.2 hg_summ
    have hs2 : Summable fun p : ℤ × ℤ ↦ g (threeCycleEquiv (threeCycleEquiv p)) :=
      threeCycleEquiv.summable_iff.2 hs1
    have hsum3 : (3 : ℂ) * ∑' p : ℤ × ℤ, g p =
        ∑' p : ℤ × ℤ, (g p + g (threeCycleEquiv p) + g (threeCycleEquiv (threeCycleEquiv p))) := by
      calc (3 : ℂ) * ∑' p : ℤ × ℤ, g p
          = (∑' p : ℤ × ℤ, g p) + (∑' p : ℤ × ℤ, g (threeCycleEquiv p)) +
              (∑' p : ℤ × ℤ, g (threeCycleEquiv (threeCycleEquiv p))) := by
            rw [← h1, ← h2]; ring
        _ = ∑' p : ℤ × ℤ, (g p + g (threeCycleEquiv p) +
              g (threeCycleEquiv (threeCycleEquiv p))) := by
            rw [← hg_summ.tsum_add hs1, ← (hg_summ.add hs1).tsum_add hs2]
    rw [hsum3]
    have hzero_fn : ∀ p : ℤ × ℤ,
        g p + g (threeCycleEquiv p) + g (threeCycleEquiv (threeCycleEquiv p)) = 0 := by
      intro p
      dsimp [g, threeCycleEquiv]
      have hcyc1 : -(p.2 + -(p.1 + p.2)) = p.1 := by ring
      have hcyc2 : -(-(p.1 + p.2) + p.1) = p.2 := by ring
      rw [hcyc1, hcyc2]
      simp only [Int.cast_add, Int.cast_neg]
      ring
    simp_rw [hzero_fn]
    exact tsum_zero
  have hg_zero : ∑' p : ℤ × ℤ, g p = 0 :=
    (mul_eq_zero.1 h3).resolve_left (by norm_num)
  rw [← inner_conj_symm, hconj_eq, hg_zero, map_zero]

/-- Homogeneous `Ḣ¹` energy dissipation identity (`\eqref{e12}`, lines 113–116): for every
real-valued `u ∈ CircleSobolev 3 ℂ` and `κ ≥ 0, 0 < α ≤ 2`,
`Re ⟪(burgersPotentialRHS κ α hα hα2 u)_x, u_x⟫_{H⁰} = -κ ‖Λ^{α/2} u_x‖_{H⁰}^2 ≤ 0`. -/
theorem burgersPotential_h1_seminorm_dissipation {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα2 : α ≤ 2} (u : CircleSobolev 3 ℂ) (hu : IsRealProfile u) :
    (inner ℂ
        (derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (burgersPotentialRHS κ α hα hα2 u))
        (inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u))).re =
      -κ * ‖fracLaplacian (2 * π) (half_pos hα) (by linarith : (0 : ℝ) + α / 2 ≤ 2)
        (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u)‖ ^ 2 ∧
    (inner ℂ
        (derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (burgersPotentialRHS κ α hα hα2 u))
        (inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u))).re ≤ 0 := by
  let v : CircleSobolev 2 ℂ := derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u
  have hcomm1 : derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v * v)) =
      derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2) (v * v) := by
    ext k
    simp only [coeff_derivative_two_pi_aux, coeff_inclusion]
  have hcomm2 : derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u) =
      fracLaplacian (2 * π) hα le_rfl
        (inclusion (by linarith : (0 : ℝ) + α ≤ 2) v) := by
    ext k
    simp only [v, coeff_derivative_two_pi_aux, coeff_fracLaplacian_two_pi, coeff_inclusion]
    ring
  have hderiv_rhs : derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (burgersPotentialRHS κ α hα hα2 u) =
      derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2) (v * v) -
        (κ : ℂ) • fracLaplacian (2 * π) hα le_rfl
          (inclusion (by linarith : (0 : ℝ) + α ≤ 2) v) := by
    rw [burgersPotentialRHS, map_sub, map_smul, hcomm1, hcomm2]
  have hfrac_id := re_inner_fracLaplacian_self (2 * π) hα
    (inclusion (by linarith : (0 : ℝ) + α ≤ 2) v)
  rw [inclusion_inclusion] at hfrac_id
  have hid : (inner ℂ
      (derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (burgersPotentialRHS κ α hα hα2 u))
      (inclusion (by norm_num : (0 : ℝ) ≤ 2) v)).re =
      -κ * ‖fracLaplacian (2 * π) (half_pos hα) (by linarith : (0 : ℝ) + α / 2 ≤ 2) v‖ ^ 2 := by
    rw [hderiv_rhs, inner_sub_left, inner_smul_left, sub_re, mul_re,
      inner_derivative_derivative_sq_self_zero u hu, Complex.zero_re, zero_sub,
      Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hfrac_id,
      fracLaplacian_inclusion]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnorm : 0 ≤ ‖fracLaplacian (2 * π) (half_pos hα)
      (by linarith : (0 : ℝ) + α / 2 ≤ 2) v‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Fourier coefficients of `u(x) = 2 cos x + 2 cos(2 x)` (`u_k = 1` for `k ∈ {-2, -1, 1, 2}`). -/
def burgersTestCoeff (k : ℤ) : ℂ :=
  if k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 then 1 else 0

private def burgersTestSupport : Finset ℤ := {1, -1, 2, -2}

private lemma burgersTestCoeff_eq_zero_of_notMem {k : ℤ} (hk : k ∉ burgersTestSupport) :
    burgersTestCoeff k = 0 := by
  simp only [burgersTestSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  unfold burgersTestCoeff
  split_ifs <;> tauto

/-- Smooth real-valued trigonometric polynomial `u(x) = 2 cos x + 2 cos(2 x) ∈ CircleSobolev 3 ℂ`
whose `H⁰` (`L²`) and `H¹` inner products with `burgersPotentialRHS` are strictly positive. -/
def burgersTestProfile : CircleSobolev 3 ℂ where
  coeff := burgersTestCoeff
  memℓp_weight_smul_coeff := by
    rw [memℓp_weight_smul_iff]
    refine summable_of_ne_finset_zero (s := burgersTestSupport) fun k hk ↦ ?_
    rw [burgersTestCoeff_eq_zero_of_notMem hk, norm_zero, sq, mul_zero, mul_zero]

/-- `burgersTestProfile` is real-valued (`IsRealProfile`). -/
theorem isRealProfile_burgersTestProfile : IsRealProfile burgersTestProfile := by
  rw [isRealProfile_iff]
  intro k
  change burgersTestCoeff (-k) = star (burgersTestCoeff k)
  unfold burgersTestCoeff
  split_ifs <;> simp_all <;> omega

/-- Exact nonlinear Fourier modes `(u_x^2)_k` on `burgersTestSupport` for
`u = burgersTestProfile`: `(u_x^2)_{±1} = 4` and `(u_x^2)_{±2} = -1`. -/
private lemma burgersTest_dv_sq_coeffs :
    let v := derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) burgersTestProfile
    (v * v).coeff 1 = 4 ∧ (v * v).coeff (-1) = 4 ∧
      (v * v).coeff 2 = -1 ∧ (v * v).coeff (-2) = -1 := by
  intro v
  have hv_coeff : ∀ k : ℤ, v.coeff k = Complex.I * (k : ℂ) * burgersTestCoeff k := by
    intro k
    dsimp [v]
    rw [coeff_derivative_two_pi_aux]
    rfl
  have hv_zero : ∀ k : ℤ, k ∉ burgersTestSupport → v.coeff k = 0 := by
    intro k hk
    rw [hv_coeff k, burgersTestCoeff_eq_zero_of_notMem hk, mul_zero]
  have hvv_coeff : ∀ k : ℤ, (v * v).coeff k =
      ∑ m ∈ burgersTestSupport, v.coeff (k - m) * v.coeff m := by
    intro k
    rw [coeff_mul]
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [hv_zero m hm, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvv_coeff]
    dsimp [burgersTestSupport]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hv_coeff, burgersTestCoeff]
    norm_num
    ring_nf
    rw [show (Complex.I : ℂ) ^ 2 = -1 from Complex.I_sq]
    ring
  · rw [hvv_coeff]
    dsimp [burgersTestSupport]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hv_coeff, burgersTestCoeff]
    norm_num
    ring_nf
    rw [show (Complex.I : ℂ) ^ 2 = -1 from Complex.I_sq]
    ring
  · rw [hvv_coeff]
    dsimp [burgersTestSupport]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hv_coeff, burgersTestCoeff]
    norm_num
  · rw [hvv_coeff]
    dsimp [burgersTestSupport]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hv_coeff, burgersTestCoeff]
    norm_num

/-- Exact `H⁰` inner product `Re ⟪(burgersTestProfile_x)^2, burgersTestProfile⟫_{H⁰} = 6`
(corresponding to `∫_{-π}^π u u_x^2 dx = 12 π` in unnormalized `L²(-π, π]`). -/
private lemma burgersTest_h0_nonlin_pairing :
    let v := derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) burgersTestProfile
    (inner ℂ (inclusion (by norm_num : (0 : ℝ) ≤ 2) (v * v))
      (inclusion (by norm_num : (0 : ℝ) ≤ 3) burgersTestProfile)).re = 6 := by
  intro v
  obtain ⟨hvv1, hvvm1, hvv2, hvvm2⟩ := burgersTest_dv_sq_coeffs
  have hsum_expand : ∑ k ∈ burgersTestSupport,
      (weight (2 * 0) k : ℂ) *
        inner ℂ ((inclusion (by norm_num : (0 : ℝ) ≤ 2) (v * v)).coeff k)
          ((inclusion (by norm_num : (0 : ℝ) ≤ 3) burgersTestProfile).coeff k) =
      inner ℂ ((v * v).coeff 1) (burgersTestCoeff 1) +
        (inner ℂ ((v * v).coeff (-1)) (burgersTestCoeff (-1)) +
          (inner ℂ ((v * v).coeff 2) (burgersTestCoeff 2) +
            inner ℂ ((v * v).coeff (-2)) (burgersTestCoeff (-2)))) := by
    dsimp [burgersTestSupport]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [mul_zero, weight_zero_left, Complex.ofReal_one, one_mul, coeff_inclusion]
    rfl
  rw [inner_eq_tsum, tsum_eq_sum (s := burgersTestSupport)]
  · rw [hsum_expand, hvv1, hvvm1, hvv2, hvvm2]
    simp only [burgersTestCoeff, RCLike.inner_apply]
    norm_num
  · intro k hk
    have huk : burgersTestProfile.coeff k = 0 := burgersTestCoeff_eq_zero_of_notMem hk
    simp [coeff_inclusion, huk]

/-- Exact `H¹` inner product `Re ⟪(burgersTestProfile_x)^2, burgersTestProfile⟫_{H¹} = 14`. -/
private lemma burgersTest_h1_nonlin_pairing :
    let v := derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) burgersTestProfile
    (inner ℂ (inclusion (by norm_num : (1 : ℝ) ≤ 2) (v * v))
      (inclusion (by norm_num : (1 : ℝ) ≤ 3) burgersTestProfile)).re = 14 := by
  intro v
  obtain ⟨hvv1, hvvm1, hvv2, hvvm2⟩ := burgersTest_dv_sq_coeffs
  have hw1 : weight 2 1 = 4 := by rw [weight_def]; norm_num
  have hwm1 : weight 2 (-1) = 4 := by rw [weight_def]; norm_num
  have hw2 : weight 2 2 = 9 := by rw [weight_def]; norm_num
  have hwm2 : weight 2 (-2) = 9 := by rw [weight_def]; norm_num
  have hsum_expand : ∑ k ∈ burgersTestSupport,
      (weight (2 * 1) k : ℂ) *
        inner ℂ ((inclusion (by norm_num : (1 : ℝ) ≤ 2) (v * v)).coeff k)
          ((inclusion (by norm_num : (1 : ℝ) ≤ 3) burgersTestProfile).coeff k) =
      (weight 2 1 : ℂ) * inner ℂ ((v * v).coeff 1) (burgersTestCoeff 1) +
        ((weight 2 (-1) : ℂ) * inner ℂ ((v * v).coeff (-1)) (burgersTestCoeff (-1)) +
          ((weight 2 2 : ℂ) * inner ℂ ((v * v).coeff 2) (burgersTestCoeff 2) +
            (weight 2 (-2) : ℂ) * inner ℂ ((v * v).coeff (-2)) (burgersTestCoeff (-2)))) := by
    dsimp [burgersTestSupport]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [coeff_inclusion, show (2 * 1 : ℝ) = 2 by norm_num]
    rfl
  rw [inner_eq_tsum, tsum_eq_sum (s := burgersTestSupport)]
  · rw [hsum_expand, hvv1, hvvm1, hvv2, hvvm2, hw1, hwm1, hw2, hwm2]
    simp only [burgersTestCoeff, RCLike.inner_apply]
    norm_num
  · intro k hk
    have huk : burgersTestProfile.coeff k = 0 := burgersTestCoeff_eq_zero_of_notMem hk
    simp [coeff_inclusion, huk]

/-- Scaling identity for `burgersPotentialRHS` under real scalar multiplication `r • u`. -/
private lemma burgersPotentialRHS_real_smul {κ α : ℝ} {hα : 0 < α} {hα2 : α ≤ 2}
    (r : ℝ) (u : CircleSobolev 3 ℂ) :
    burgersPotentialRHS κ α hα hα2 (r • u) =
      ((r ^ 2 : ℝ) : ℂ) •
          inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u *
              derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) -
        ((κ * r : ℝ) : ℂ) • fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u := by
  ext k
  dsimp [burgersPotentialRHS]
  simp only [coeff_sub, coeff_inclusion, coeff_real_smul,
    coeff_fracLaplacian_two_pi, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hmul :
      (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (r • u) *
        derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (r • u)).coeff k =
      ((r ^ 2 : ℝ) : ℂ) *
        (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u *
          derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u).coeff k := by
    rw [coeff_mul, coeff_mul, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [coeff_derivative_two_pi_aux, coeff_derivative_two_pi_aux, coeff_derivative_two_pi_aux,
      coeff_derivative_two_pi_aux, coeff_real_smul, Pi.smul_apply, Pi.smul_apply,
      Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [hmul]
  push_cast
  ring

/-- Counterexample showing that the `H⁰` (`L²(-π, π]`) energy pairing in `\eqref{e12}` is strictly
positive for every `κ ≥ 0` and `0 < α ≤ 2`: taking `u = r • burgersTestProfile` for sufficiently
large `r ≥ 1` makes the cubic nonlinear term dominate the quadratic dissipation term. -/
theorem exists_counterexample_burgersPotential_h0_pairing {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα2 : α ≤ 2} :
    ∃ u : CircleSobolev 3 ℂ, IsRealProfile u ∧
      0 < (inner ℂ (inclusion (by norm_num : (0 : ℝ) ≤ 1) (burgersPotentialRHS κ α hα hα2 u))
        (inclusion (by norm_num : (0 : ℝ) ≤ 3) u)).re := by
  let u₀ := burgersTestProfile
  let v₀ := derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u₀
  let d₀ := (inner ℂ
      (inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u₀))
      (inclusion (by norm_num : (0 : ℝ) ≤ 3) u₀)).re
  let r : ℝ := max 1 (κ * |d₀| + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := by linarith
  refine ⟨r • u₀, ?_, ?_⟩
  · rw [isRealProfile_iff]
    intro k
    rw [coeff_real_smul, Pi.smul_apply, Pi.smul_apply, Complex.real_smul,
      Complex.real_smul, map_mul, Complex.conj_ofReal,
      (isRealProfile_iff u₀).1 isRealProfile_burgersTestProfile k]
  · have hscale :
        (inner ℂ (inclusion (by norm_num : (0 : ℝ) ≤ 1) (burgersPotentialRHS κ α hα hα2 (r • u₀)))
          (inclusion (by norm_num : (0 : ℝ) ≤ 3) (r • u₀))).re =
        r ^ 2 * (6 * r - κ * d₀) := by
      have h1 : inclusion (by norm_num : (0 : ℝ) ≤ 1) (burgersPotentialRHS κ α hα hα2 (r • u₀)) =
          ((r ^ 2 : ℝ) : ℂ) • inclusion (by norm_num : (0 : ℝ) ≤ 2) (v₀ * v₀) -
            ((κ * r : ℝ) : ℂ) • inclusion (by norm_num : (0 : ℝ) ≤ 1)
              (fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u₀) := by
        ext k
        simp only [coeff_inclusion, burgersPotentialRHS_real_smul, coeff_sub, coeff_smul,
          Pi.sub_apply, Pi.smul_apply]
        rfl
      have h2 : inclusion (by norm_num : (0 : ℝ) ≤ 3) (r • u₀) =
          (r : ℂ) • inclusion (by norm_num : (0 : ℝ) ≤ 3) u₀ := by
        ext k
        rw [coeff_inclusion, coeff_real_smul, coeff_smul, coeff_inclusion, Pi.smul_apply,
          Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [h1, h2, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, sub_re, mul_re, mul_re, mul_re, mul_re]
      simp only [Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hnonlin := burgersTest_h0_nonlin_pairing
      dsimp [u₀, v₀, d₀] at hnonlin ⊢
      rw [hnonlin]
      ring
    rw [hscale]
    have hkd : κ * d₀ ≤ κ * |d₀| := mul_le_mul_of_nonneg_left (le_abs_self d₀) hκ
    have hr_bound : κ * |d₀| + 1 ≤ r := le_max_right _ _
    have hpos : 0 < 6 * r - κ * d₀ := by linarith
    exact mul_pos (sq_pos_of_pos hr0) hpos

/-- Counterexample showing that the full `H¹` energy pairing in `\eqref{e12}` is strictly positive
for every `κ ≥ 0` and `0 < α ≤ 2`: on `u = r • burgersTestProfile` for large `r ≥ 1`,
`Re ⟪burgersPotentialRHS κ α hα hα2 u, u⟫_{H¹} > 0` (and equals `14` at `κ = 0, r = 1`). -/
theorem exists_counterexample_burgersPotential_h1_pairing {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα2 : α ≤ 2} :
    ∃ u : CircleSobolev 3 ℂ, IsRealProfile u ∧
      0 < (inner ℂ (burgersPotentialRHS κ α hα hα2 u)
        (inclusion (by norm_num : (1 : ℝ) ≤ 3) u)).re := by
  let u₀ := burgersTestProfile
  let v₀ := derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u₀
  let d₀ := (inner ℂ
      (fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 3) u₀)
      (inclusion (by norm_num : (1 : ℝ) ≤ 3) u₀)).re
  let r : ℝ := max 1 (κ * |d₀| + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := by linarith
  refine ⟨r • u₀, ?_, ?_⟩
  · rw [isRealProfile_iff]
    intro k
    rw [coeff_real_smul, Pi.smul_apply, Pi.smul_apply, Complex.real_smul,
      Complex.real_smul, map_mul, Complex.conj_ofReal,
      (isRealProfile_iff u₀).1 isRealProfile_burgersTestProfile k]
  · have hscale :
        (inner ℂ (burgersPotentialRHS κ α hα hα2 (r • u₀))
          (inclusion (by norm_num : (1 : ℝ) ≤ 3) (r • u₀))).re =
        r ^ 2 * (14 * r - κ * d₀) := by
      have h2 : inclusion (by norm_num : (1 : ℝ) ≤ 3) (r • u₀) =
          (r : ℂ) • inclusion (by norm_num : (1 : ℝ) ≤ 3) u₀ := by
        ext k
        rw [coeff_inclusion, coeff_real_smul, coeff_smul, coeff_inclusion, Pi.smul_apply,
          Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [burgersPotentialRHS_real_smul, h2, inner_sub_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, sub_re, mul_re, mul_re, mul_re, mul_re]
      simp only [Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hnonlin := burgersTest_h1_nonlin_pairing
      dsimp [u₀, v₀, d₀] at hnonlin ⊢
      rw [hnonlin]
      ring
    rw [hscale]
    have hkd : κ * d₀ ≤ κ * |d₀| := mul_le_mul_of_nonneg_left (le_abs_self d₀) hκ
    have hr_bound : κ * |d₀| + 1 ≤ r := le_max_right _ _
    have hpos : 0 < 14 * r - κ * d₀ := by linarith
    exact mul_pos (sq_pos_of_pos hr0) hpos

/-- Differentiated 1D quasi-geostrophic identity (Section 1, lines 125–131): setting `θ = u_x`,
differentiating `nonlocalTransportRHS κ α hα hα1 u` gives `(θ H θ)_x - κ Λ^α θ`. -/
theorem derivative_nonlocalTransportRHS_eq_qg (κ α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (u : CircleSobolev 3 ℂ) :
    derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (nonlocalTransportRHS κ α hα hα1 u) =
      derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u *
            hilbertTransform (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u)) -
        (κ : ℂ) • fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 2)
          (derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u) := by
  let θ : CircleSobolev 2 ℂ := derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) u
  have h1 : derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) (hilbertTransform u) =
      hilbertTransform θ := by
    dsimp [θ]
    rw [derivative_hilbertTransform]
  have h2 : derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (fracLaplacian (2 * π) hα (by linarith : (2 : ℝ) + α ≤ 3) u) =
      fracLaplacian (2 * π) hα (by linarith : (1 : ℝ) + α ≤ 2) θ := by
    ext k
    simp only [θ, coeff_derivative_two_pi_aux, coeff_fracLaplacian_two_pi]
    ring
  rw [nonlocalTransportRHS_def, map_sub, map_smul, h1, h2, mul_comm (hilbertTransform θ) θ]

end Papers.arxiv_2108_11741
