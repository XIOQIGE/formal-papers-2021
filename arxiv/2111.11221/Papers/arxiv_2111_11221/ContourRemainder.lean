module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.HolomorphicTemmeMap

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Contour Representation of the Remainder and Recursive Integrands

This module formalizes the transformed pole-carrying and desingularized integrands `temmeF`
(``) and `temmeG` (``), their analyticity across $[0, \infty)$,
the exact contour-integral representation and saddle-point evaluation in Theorem 3.5
(``, `` and ``), and the recursive
integration-by-parts coefficient functions `temmeCoeffG` and `temmeCoeffH` (``) of
Swaine L. Chen and Nico M. Temme (`arXiv:2111.11221v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_11221.temmeF` / `temmeG` / `temmeGDomain` / `analyticOnNhd_temmeG`:
  transformed contour functions $f(t) = z'(t) / (z(t) - \theta)$ and
  $g(t) = f(t) - 1 / (t - \tau)$ analytic across $[0, \infty)$.
* `Papers.arxiv_2111_11221.remainderR_eq_circleIntegral` / `temmeF_and_temmeG_saddlePointT0`:
  Theorem 3.5 contour integral representation of $R'_{n+1,m+1}(\theta)$ and saddle-point formulas
  for $f(t_0)$ and $g(t_0)$.
* `Papers.arxiv_2111_11221.temmeCoeffG` / `temmeCoeffH`: recursive functions $G_k(t)$ and
  $H_k(t)$ analytic on `temmeGDomain`.

## Source correspondence

* `SumAsy02-Rev.tex`, ``–``,
  ``, ``, `` (`arXiv:2111.11221v1`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Filter Polynomial Topology

/-! ### Transformed integrands `temmeF` and `temmeG` on `temmeGDomain` -/

/-- Transformed pole-carrying contour factor `f(t) = z'(t) / (z(t) - θ)` (``). -/
def temmeF (n m : ℕ) (θ : ℝ) (t : ℂ) : ℂ :=
  deriv (temmeZComplex n m) t / (temmeZComplex n m t - (θ : ℂ))

theorem temmeF_def (n m : ℕ) (θ : ℝ) (t : ℂ) :
    temmeF n m θ t = deriv (temmeZComplex n m) t / (temmeZComplex n m t - (θ : ℂ)) := by rfl

/-- Open complex domain of analyticity of `temmeG n m θ`, where `t ∈ temmeDomain n m` and the
divided difference `dslope (temmeZComplex n m) (tauParam n m θ) t` is nonzero. -/
def temmeGDomain (n m : ℕ) (θ : ℝ) : Set ℂ :=
  {t ∈ temmeDomain n m | dslope (temmeZComplex n m) (tauParam n m θ : ℂ) t ≠ 0}

/-- Desingularized saddle-point integrand `g(t) = f(t) - 1 / (t - τ)` (``),
continuously and holomorphically extended across the removable singularity `t = τ` via the
logarithmic derivative of `dslope (temmeZComplex n m) τ`. -/
def temmeG (n m : ℕ) (θ : ℝ) (t : ℂ) : ℂ :=
  if t = (tauParam n m θ : ℂ) then
    deriv (dslope (temmeZComplex n m) (tauParam n m θ : ℂ)) t /
      dslope (temmeZComplex n m) (tauParam n m θ : ℂ) t
  else
    temmeF n m θ t - 1 / (t - (tauParam n m θ : ℂ))

/-- Exact difference formula `g(t) = f(t) - 1 / (t - τ)` for all `t ≠ τ` (``). -/
theorem temmeG_of_ne (n m : ℕ) (θ : ℝ) {t : ℂ} (ht : t ≠ (tauParam n m θ : ℂ)) :
    temmeG n m θ t = temmeF n m θ t - 1 / (t - (tauParam n m θ : ℂ)) :=
  ite_eq_right (fun h ↦ absurd h ht)

/-- Openness of `temmeGDomain n m θ`. -/
theorem isOpen_temmeGDomain (n m : ℕ) (θ : ℝ) : IsOpen (temmeGDomain n m θ) := by
  have han : AnalyticOnNhd ℂ (dslope (temmeZComplex n m) (tauParam n m θ : ℂ)) (temmeDomain n m) :=
    (analyticOnNhd_temmeZComplex n m).dslope _
  exact han.continuousOn.isOpen_inter_preimage (isOpen_temmeDomain n m) isOpen_compl_singleton

/-- Every nonnegative real `t ≥ 0` (including `0`, `t_0`, and `τ`) lies in `temmeGDomain n m θ`
for `1 ≤ m < n` and `θ > 0`. -/
theorem ofReal_mem_temmeGDomain {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ)
    {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) ∈ temmeGDomain n m θ := by
  refine ⟨ofReal_mem_temmeDomain hm hmn ht, ?_⟩
  set τ := tauParam n m θ
  have hτ : 0 < τ := (tauParam_spec hm hmn hθ).1
  by_cases hne : (t : ℂ) = (τ : ℂ)
  · rw [hne, dslope_same, deriv_temmeZComplex_ofReal hm hmn hτ]
    exact Complex.ofReal_ne_zero.mpr (deriv_temmeZOfT_pos hm hmn hτ).ne'
  · rw [dslope_of_ne _ hne, slope_def_field, temmeZComplex_ofReal hm hmn ht,
      temmeZComplex_ofReal hm hmn hτ.le]
    have hτ_z : temmeZOfT n m τ = θ := by
      rw [show τ = temmeTOfZ n m θ from tauParam_def n m θ]
      exact temmeZOfT_temmeTOfZ hm hmn hθ
    rw [hτ_z]
    refine div_ne_zero ?_ (sub_ne_zero.mpr hne)
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact (temmeZOfT_zero n m).symm ▸ hθ.ne
    · intro heq
      apply hne
      congr 1
      exact (strictMonoOn_temmeZOfT hm hmn).injOn ht_pos hτ (heq.trans hτ_z.symm)

/-- Existence of a positive closed-disk radius `σ > 0` inside `temmeGDomain n m θ` for `1 ≤ m < n`
and `θ > 0`. -/
theorem exists_pos_closedBall_subset_temmeGDomain {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ σ : ℝ, 0 < σ ∧ Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ := by
  have h0 : (0 : ℂ) ∈ temmeGDomain n m θ := by
    simpa using ofReal_mem_temmeGDomain hm hmn hθ (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_temmeGDomain n m θ) 0 h0
  exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub⟩

/-- Logarithmic-derivative representation
`temmeG n m θ t = deriv (dslope z τ) t / dslope z τ t` on `temmeGDomain n m θ`. -/
theorem temmeG_eq_logDeriv_dslope {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ)
    {t : ℂ} (ht : t ∈ temmeGDomain n m θ) :
    temmeG n m θ t =
      deriv (dslope (temmeZComplex n m) (tauParam n m θ : ℂ)) t /
        dslope (temmeZComplex n m) (tauParam n m θ : ℂ) t := by
  set τ := tauParam n m θ
  have hτ : 0 < τ := (tauParam_spec hm hmn hθ).1
  by_cases hne : t = (τ : ℂ)
  · subst hne; rw [temmeG, ite_eq_left rfl]
  · rw [temmeG_of_ne n m θ hne, temmeF_def]
    set h := dslope (temmeZComplex n m) (τ : ℂ)
    have hh_ne : h t ≠ 0 := ht.2
    have ht_sub_ne : t - (τ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hzτ : temmeZComplex n m (τ : ℂ) = (θ : ℂ) := by
      rw [temmeZComplex_ofReal hm hmn hτ.le, show τ = temmeTOfZ n m θ from tauParam_def n m θ,
        temmeZOfT_temmeTOfZ hm hmn hθ]
    have hmul_eq : ∀ w : ℂ, (w - (τ : ℂ)) * h w = temmeZComplex n m w - (θ : ℂ) := fun w ↦ by
      simpa [h, hzτ, smul_eq_mul] using sub_smul_dslope (temmeZComplex n m) (τ : ℂ) w
    have hh_an : AnalyticAt ℂ h t :=
      ((analyticOnNhd_temmeZComplex n m).dslope (τ : ℂ)) t ht.1
    have hderiv_mul : HasDerivAt (fun w ↦ (w - (τ : ℂ)) * h w)
        (1 * h t + (t - (τ : ℂ)) * deriv h t) t :=
      ((hasDerivAt_id t).sub_const (τ : ℂ)).mul hh_an.differentiableAt.hasDerivAt
    have hderiv_z : deriv (temmeZComplex n m) t = h t + (t - (τ : ℂ)) * deriv h t := by
      have hz_an : AnalyticAt ℂ (temmeZComplex n m) t := analyticOnNhd_temmeZComplex n m t ht.1
      have h1 := (hz_an.differentiableAt.hasDerivAt.sub_const (θ : ℂ)).deriv
      have h2 := (hderiv_mul.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (hmul_eq w).symm)).deriv
      linear_combination -h1 + h2
    rw [hderiv_z, ← hmul_eq t]
    change (h t + (t - (τ : ℂ)) * deriv h t) / ((t - (τ : ℂ)) * h t) - 1 / (t - (τ : ℂ)) =
      deriv h t / h t
    field_simp
    ring

/-- Complex analyticity of `temmeG n m θ` on `temmeGDomain n m θ` for `1 ≤ m < n` and `θ > 0`. -/
theorem analyticOnNhd_temmeG {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ) :
    AnalyticOnNhd ℂ (temmeG n m θ) (temmeGDomain n m θ) := by
  intro t ht
  set h := dslope (temmeZComplex n m) (tauParam n m θ : ℂ)
  have hh_an : AnalyticOnNhd ℂ h (temmeDomain n m) :=
    (analyticOnNhd_temmeZComplex n m).dslope _
  have hquot : AnalyticAt ℂ (fun w ↦ deriv h w / h w) t :=
    ((hh_an.deriv) t ht.1).div (hh_an t ht.1) ht.2
  refine hquot.congr ?_
  filter_upwards [(isOpen_temmeGDomain n m θ).mem_nhds ht] with w hw
  exact (temmeG_eq_logDeriv_dslope hm hmn hθ hw).symm

/-! ### Theorem 3.5 (``): Contour representation and saddle-point values -/

private lemma one_div_sub_eq_geom_sum_add {z w : ℂ} (m : ℕ) (hw : w ≠ 0) (hzw : z ≠ w) :
    1 / (z - w) = -(∑ j ∈ Finset.range m, z ^ j / w ^ (j + 1)) +
      (z ^ m / w ^ m) * (1 / (z - w)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hzw_sub : z - w ≠ 0 := sub_ne_zero.mpr hzw
    have hwm : w ^ m ≠ 0 := pow_ne_zero m hw
    have hwm1 : w ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hw
    calc 1 / (z - w)
        = -(∑ j ∈ Finset.range m, z ^ j / w ^ (j + 1)) +
            (z ^ m / w ^ m) * (1 / (z - w)) := ih
      _ = -(∑ j ∈ Finset.range m, z ^ j / w ^ (j + 1) + z ^ m / w ^ (m + 1)) +
            (z ^ (m + 1) / w ^ (m + 1)) * (1 / (z - w)) := by
          rw [pow_succ z m, pow_succ w m]
          field_simp
          ring

private lemma circleIntegral_zpow_mul_deriv_eq_zero {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Metric.sphere (0 : ℂ) r, AnalyticAt ℂ f t ∧ f t ≠ 0)
    {p : ℤ} (hp : p ≠ -1) :
    (∮ t in C(0, r), (f t) ^ p * deriv f t) = 0 := by
  have hp1 : (p + 1 : ℂ) ≠ 0 := by
    intro h0
    have : (p : ℂ) = -1 := by linear_combination h0
    exact hp (by exact_mod_cast this)
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.le
    (f := fun t ↦ (f t) ^ (p + 1) / (p + 1 : ℂ)) fun t ht ↦ ?_
  obtain ⟨han, hne⟩ := hf t ht
  have hd : HasDerivAt (fun w ↦ (f w) ^ (p + 1) / (p + 1 : ℂ))
      (((p + 1 : ℤ) : ℂ) * (f t) ^ (p + 1 - 1) * deriv f t / (p + 1 : ℂ)) t := by
    have hzpow :=
      (hasDerivAt_zpow (p + 1) (f t) (Or.inl hne)).comp t han.differentiableAt.hasDerivAt
    simpa [mul_assoc] using hzpow.div_const (p + 1 : ℂ)
  rw [add_sub_cancel_right] at hd
  push_cast at hd
  have hcancel : (((p : ℂ) + 1) * (f t) ^ p * deriv f t / ((p : ℂ) + 1)) =
      (f t) ^ p * deriv f t := by field_simp
  rw [hcancel] at hd
  exact hd.hasDerivWithinAt

private lemma sphere_zero_ne_zero_local {r : ℝ} (hr : 0 < r) {t : ℂ}
    (ht : t ∈ Metric.sphere (0 : ℂ) r) : t ≠ 0 := by
  intro h0; subst h0
  rw [Metric.mem_sphere, dist_zero_right, norm_zero] at ht
  exact hr.ne ht

private lemma circleIntegral_small_temmeF {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
      ((stirlingSumS (n + 1) (m + 1) θ - 1 : ℝ) : ℂ) =
        (Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∮ t in C(0, r), ((t + 1) ^ n / t ^ m) * temmeF n m θ t := by
  set zf := temmeZComplex n m
  set u := dslope zf 0
  have han0 : AnalyticAt ℂ zf 0 :=
    analyticOnNhd_temmeZComplex n m 0 (ofReal_mem_temmeDomain hm hmn le_rfl)
  have hu_an0 : AnalyticAt ℂ u 0 := han0.dslope 0
  have hu0_ne : u 0 ≠ 0 := by simpa [u, dslope_same] using deriv_temmeZComplex_zero_ne_zero hm hmn
  have hzf0 : zf 0 = 0 := temmeZComplex_zero hm hmn
  have hev : ∀ᶠ t : ℂ in 𝓝 0,
      t ∈ temmeDomain n m ∧ AnalyticAt ℂ u t ∧ u t ≠ 0 ∧ ‖zf t‖ < θ := by
    have h1 := (isOpen_temmeDomain n m).mem_nhds (ofReal_mem_temmeDomain hm hmn le_rfl)
    have h2 := hu_an0.eventually_analyticAt
    have h3 := hu_an0.continuousAt.eventually_ne hu0_ne
    have h4 : ∀ᶠ t : ℂ in 𝓝 0, ‖zf t‖ < θ := by
      have hc : Tendsto (fun t : ℂ ↦ ‖zf t‖) (𝓝 0) (𝓝 ‖zf 0‖) :=
        han0.continuousAt.norm.tendsto
      rw [hzf0, norm_zero] at hc
      exact hc.eventually (eventually_lt_nhds hθ)
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    exact ⟨ht1, ht2, ht3, ht4⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  have hcb : ∀ t ∈ Metric.closedBall (0 : ℂ) r,
      t ∈ temmeDomain n m ∧ AnalyticAt ℂ u t ∧ u t ≠ 0 ∧ ‖zf t‖ < θ :=
    fun t ht ↦ hball (Metric.closedBall_subset_ball hrr₀ ht)
  set τ := tauParam n m θ
  have hτ : 0 < τ := (tauParam_spec hm hmn hθ).1
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hexp_ratio : Complex.exp (-(chi n m τ : ℂ)) * (Real.exp (chi n m (saddlePointT0 n m)) : ℂ) =
      Complex.exp (-(phi n m θ : ℂ)) * (Real.exp (phi n m (saddlePointZ0 n m)) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hph := (tauParam_spec hm hmn hθ).2.1
    have hph_c : ((phi n m θ : ℂ) - (phi n m (saddlePointZ0 n m) : ℂ)) =
        ((chi n m τ : ℂ) - (chi n m (saddlePointT0 n m) : ℂ)) := by
      have := congrArg Complex.ofReal hph
      push_cast at this
      exact this
    linear_combination hph_c
  have hzf_mul_u : ∀ w : ℂ, zf w = w * u w := fun w ↦ by
    simpa [u, hzf0, smul_eq_mul] using (sub_smul_dslope_of_zero hzf0 w).symm
  have hcongr_main : Set.EqOn
      (fun t : ℂ ↦ Complex.exp (-(chi n m τ : ℂ)) * (((t + 1) ^ n / t ^ m) * temmeF n m θ t))
      (fun t : ℂ ↦ Complex.exp (-(phi n m θ : ℂ)) *
        (((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
          (deriv zf t / (zf t - (θ : ℂ)))))
      (Metric.sphere (0 : ℂ) r) := fun t ht ↦ by
    dsimp only
    obtain ⟨ht_dom, _, hut_ne, _⟩ := hcb t (Metric.sphere_subset_closedBall ht)
    have ht_ne : t ≠ 0 := sphere_zero_ne_zero_local hr ht
    have hzt_ne : zf t ≠ 0 := by rw [hzf_mul_u t]; exact mul_ne_zero ht_ne hut_ne
    have hph := temmeZComplex_phase_eq ht_dom
    have he1 : (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ) =
        ((Real.exp (chi n m (saddlePointT0 n m)) : ℂ))⁻¹ := by
      rw [Real.exp_neg, Complex.ofReal_inv]
    have he2 : (Real.exp (-phi n m (saddlePointZ0 n m)) : ℂ) =
        ((Real.exp (phi n m (saddlePointZ0 n m)) : ℂ))⁻¹ := by
      rw [Real.exp_neg, Complex.ofReal_inv]
    rw [he1, he2] at hph
    have hex1_ne : (Real.exp (chi n m (saddlePointT0 n m)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hex2_ne : (Real.exp (phi n m (saddlePointZ0 n m)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have htm_ne : t ^ m ≠ 0 := pow_ne_zero m ht_ne
    have hzm_ne : (zf t) ^ m ≠ 0 := pow_ne_zero m hzt_ne
    have hkey : Complex.exp (-(chi n m τ : ℂ)) * ((t + 1) ^ n / t ^ m) =
        Complex.exp (-(phi n m θ : ℂ)) *
          ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) := by
      apply mul_right_cancel₀ hex1_ne
      calc Complex.exp (-(chi n m τ : ℂ)) * ((t + 1) ^ n / t ^ m) *
              (Real.exp (chi n m (saddlePointT0 n m)) : ℂ)
          = (Complex.exp (-(chi n m τ : ℂ)) * (Real.exp (chi n m (saddlePointT0 n m)) : ℂ)) *
              ((t + 1) ^ n / t ^ m) := by ring
        _ = Complex.exp (-(phi n m θ : ℂ)) * (Real.exp (phi n m (saddlePointZ0 n m)) : ℂ) *
              ((t + 1) ^ n / t ^ m) := by rw [hexp_ratio]
        _ = Complex.exp (-(phi n m θ : ℂ)) *
              ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
              (Real.exp (chi n m (saddlePointT0 n m)) : ℂ) := by
            have hph_clear : (zf t) ^ m * (t + 1) ^ n *
                (Real.exp (phi n m (saddlePointZ0 n m)) : ℂ) =
                t ^ m * (ascPochhammer ℂ n).eval (zf t + 1) *
                  (Real.exp (chi n m (saddlePointT0 n m)) : ℂ) := by
              change (temmeZComplex n m t) ^ m * (t + 1) ^ n *
                  (Real.exp (phi n m (saddlePointZ0 n m)) : ℂ) =
                  t ^ m * (ascPochhammer ℂ n).eval (temmeZComplex n m t + 1) *
                    (Real.exp (chi n m (saddlePointT0 n m)) : ℂ)
              field_simp at hph ⊢
              exact hph
            calc Complex.exp (-(phi n m θ : ℂ)) *
                    (Real.exp (phi n m (saddlePointZ0 n m)) : ℂ) * ((t + 1) ^ n / t ^ m)
                = Complex.exp (-(phi n m θ : ℂ)) *
                    ((zf t) ^ m * (t + 1) ^ n * (Real.exp (phi n m (saddlePointZ0 n m)) : ℂ)) /
                    ((zf t) ^ m * t ^ m) := by field_simp
              _ = Complex.exp (-(phi n m θ : ℂ)) *
                    (t ^ m * (ascPochhammer ℂ n).eval (zf t + 1) *
                      (Real.exp (chi n m (saddlePointT0 n m)) : ℂ)) /
                    ((zf t) ^ m * t ^ m) := by rw [hph_clear]
              _ = Complex.exp (-(phi n m θ : ℂ)) *
                    ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
                    (Real.exp (chi n m (saddlePointT0 n m)) : ℂ) := by field_simp
    rw [temmeF_def, ← mul_assoc, hkey, mul_assoc]
  let holTerm : ℂ → ℂ := fun t ↦
    ((ascPochhammer ℂ n).eval (zf t + 1) / (θ : ℂ) ^ m) * (deriv zf t / (zf t - (θ : ℂ)))
  have hhol_zero : (∮ t in C(0, r), holTerm t) = 0 := by
    have han_cb : ∀ t ∈ Metric.closedBall (0 : ℂ) r, AnalyticAt ℂ holTerm t := fun t ht ↦ by
      obtain ⟨ht_dom, _, _, hnorm⟩ := hcb t ht
      have hzt_an : AnalyticAt ℂ zf t := analyticOnNhd_temmeZComplex n m t ht_dom
      have hp_an : AnalyticAt ℂ (fun w ↦ (ascPochhammer ℂ n).eval (zf w + 1)) t := by
        simp_rw [ascPochhammer_eval_add_one]
        exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (hzt_an.pow k)
      have hne_θ : zf t - (θ : ℂ) ≠ 0 := by
        intro h0
        have heq : zf t = (θ : ℂ) := sub_eq_zero.mp h0
        rw [heq, Complex.norm_real, Real.norm_of_nonneg hθ.le] at hnorm
        exact lt_irrefl θ hnorm
      exact (hp_an.div analyticAt_const (pow_ne_zero m hθc)).mul
        (hzt_an.deriv.div (hzt_an.sub analyticAt_const) hne_θ)
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      Set.countable_empty
      (fun t ht ↦ (han_cb t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ (han_cb t (Metric.ball_subset_closedBall ht.1)).differentiableAt
  have hzpow_eval : ∀ p : ℤ,
      (∮ t in C(0, r), (zf t) ^ p * deriv zf t) =
        if p = -1 then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
    intro p
    split_ifs with hp
    · subst hp
      have hlog_eq : Set.EqOn (fun t : ℂ ↦ (zf t) ^ (-1 : ℤ) * deriv zf t)
          (fun t : ℂ ↦ (t - 0)⁻¹ + deriv u t / u t) (Metric.sphere (0 : ℂ) r) := fun t ht ↦ by
        dsimp only
        obtain ⟨_, hut_an, hut_ne, _⟩ := hcb t (Metric.sphere_subset_closedBall ht)
        have ht_ne : t ≠ 0 := sphere_zero_ne_zero_local hr ht
        have hderiv : deriv zf t = u t + t * deriv u t := by
          have hm1 : HasDerivAt (fun w ↦ w * u w) (1 * u t + t * deriv u t) t :=
            (hasDerivAt_id t).mul hut_an.differentiableAt.hasDerivAt
          simpa [one_mul] using (hm1.congr_of_eventuallyEq (Eventually.of_forall hzf_mul_u)).deriv
        rw [zpow_neg_one, hzf_mul_u t, hderiv, sub_zero]
        field_simp
      have hu_int : (∮ t in C(0, r), deriv u t / u t) = 0 := by
        have han_u : ∀ t ∈ Metric.closedBall (0 : ℂ) r, AnalyticAt ℂ (fun w ↦ deriv u w / u w) t :=
          fun t ht ↦ ((hcb t ht).2.1.deriv).div (hcb t ht).2.1 (hcb t ht).2.2.1
        exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
          Set.countable_empty
          (fun t ht ↦ (han_u t ht).continuousAt.continuousWithinAt)
          fun t ht ↦ (han_u t (Metric.ball_subset_closedBall ht.1)).differentiableAt
      have hc1 : CircleIntegrable (fun t : ℂ ↦ (t - 0)⁻¹) 0 r :=
        ContinuousOn.circleIntegrable hr.le <|
          (continuousOn_id.sub continuousOn_const).inv₀ fun t ht ↦ by
            simpa only [Pi.sub_apply, id_eq, sub_zero] using sphere_zero_ne_zero_local hr ht
      have hc2 : CircleIntegrable (fun t : ℂ ↦ deriv u t / u t) 0 r :=
        ContinuousOn.circleIntegrable hr.le fun t ht ↦
          (((hcb t (Metric.sphere_subset_closedBall ht)).2.1.deriv.div
            (hcb t (Metric.sphere_subset_closedBall ht)).2.1
            (hcb t (Metric.sphere_subset_closedBall ht)).2.2.1)).continuousAt.continuousWithinAt
      rw [circleIntegral.integral_congr hr.le hlog_eq, circleIntegral.integral_add hc1 hc2,
        circleIntegral.integral_sub_center_inv 0 hr.ne', hu_int, add_zero]
    · refine circleIntegral_zpow_mul_deriv_eq_zero hr (fun t ht ↦ ?_) hp
      obtain ⟨ht_dom, _, hut_ne, _⟩ := hcb t (Metric.sphere_subset_closedBall ht)
      have ht_ne : t ≠ 0 := sphere_zero_ne_zero_local hr ht
      exact ⟨analyticOnNhd_temmeZComplex n m t ht_dom,
        by rw [hzf_mul_u t]; exact mul_ne_zero ht_ne hut_ne⟩
  let termKJ : ℕ → ℕ → ℂ → ℂ := fun k j t ↦
    -((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (j + 1)) *
      ((zf t) ^ ((k : ℤ) + (j : ℤ) - (m : ℤ)) * deriv zf t)
  have hdecomp : Set.EqOn
      (fun t : ℂ ↦ ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
        (deriv zf t / (zf t - (θ : ℂ))))
      (fun t : ℂ ↦ (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range m, termKJ k j t) + holTerm t)
      (Metric.sphere (0 : ℂ) r) := fun t ht ↦ by
    dsimp only [termKJ, holTerm]
    obtain ⟨_, _, hut_ne, hnorm⟩ := hcb t (Metric.sphere_subset_closedBall ht)
    have ht_ne : t ≠ 0 := sphere_zero_ne_zero_local hr ht
    have hzt_ne : zf t ≠ 0 := by rw [hzf_mul_u t]; exact mul_ne_zero ht_ne hut_ne
    have hzw : zf t ≠ (θ : ℂ) := by
      intro heq; rw [heq, Complex.norm_real, Real.norm_of_nonneg hθ.le] at hnorm
      exact lt_irrefl θ hnorm
    have hgeom := one_div_sub_eq_geom_sum_add m hθc hzw
    have hexp1 : ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
        (deriv zf t / (zf t - (θ : ℂ))) =
        (-((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
          (∑ j ∈ Finset.range m, (zf t) ^ j / (θ : ℂ) ^ (j + 1))) * deriv zf t +
        ((ascPochhammer ℂ n).eval (zf t + 1) / (θ : ℂ) ^ m) * (deriv zf t / (zf t - (θ : ℂ))) := by
      have hzm_ne : (zf t) ^ m ≠ 0 := pow_ne_zero m hzt_ne
      calc ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) * (deriv zf t / (zf t - (θ : ℂ)))
          = ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
              (1 / (zf t - (θ : ℂ))) * deriv zf t := by ring
        _ = ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
              (-(∑ j ∈ Finset.range m, (zf t) ^ j / (θ : ℂ) ^ (j + 1)) +
                ((zf t) ^ m / (θ : ℂ) ^ m) * (1 / (zf t - (θ : ℂ)))) * deriv zf t := by
              rw [← hgeom]
        _ = (-((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
              (∑ j ∈ Finset.range m, (zf t) ^ j / (θ : ℂ) ^ (j + 1))) * deriv zf t +
            ((ascPochhammer ℂ n).eval (zf t + 1) / (θ : ℂ) ^ m) *
              (deriv zf t / (zf t - (θ : ℂ))) := by field_simp
    rw [hexp1]; congr 1
    rw [ascPochhammer_eval_add_one]
    calc (-((∑ k ∈ Finset.range (n + 1),
              (Nat.stirlingFirst (n + 1) (k + 1) : ℂ) * (zf t) ^ k) / (zf t) ^ m) *
            ∑ j ∈ Finset.range m, (zf t) ^ j / (θ : ℂ) ^ (j + 1)) * deriv zf t
        = -(((∑ k ∈ Finset.range (n + 1),
              ((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) * (zf t) ^ k / (zf t) ^ m)) *
            ∑ j ∈ Finset.range m, (zf t) ^ j / (θ : ℂ) ^ (j + 1)) * deriv zf t) := by
          rw [Finset.sum_div]; ring
      _ = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range m,
            -((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (j + 1)) *
              ((zf t) ^ ((k : ℤ) + (j : ℤ) - (m : ℤ)) * deriv zf t) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpow_z : ((zf t) ^ k / (zf t) ^ m) * (zf t) ^ j =
              (zf t) ^ ((k : ℤ) + (j : ℤ) - (m : ℤ)) := by
            rw [← zpow_natCast (zf t) k, ← zpow_natCast (zf t) m, ← zpow_natCast (zf t) j,
              ← zpow_sub₀ hzt_ne, ← zpow_add₀ hzt_ne]
            congr 1; ring
          calc -(((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) * (zf t) ^ k / (zf t) ^ m) *
                  ((zf t) ^ j / (θ : ℂ) ^ (j + 1)) * deriv zf t)
              = -((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (j + 1)) *
                  (((zf t) ^ k / (zf t) ^ m * (zf t) ^ j) * deriv zf t) := by ring
            _ = -((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (j + 1)) *
                  ((zf t) ^ ((k : ℤ) + (j : ℤ) - (m : ℤ)) * deriv zf t) := by rw [hpow_z]
  have hint_kj : ∀ k j, CircleIntegrable (termKJ k j) 0 r := fun k j ↦ by
    refine ContinuousOn.circleIntegrable hr.le fun t ht ↦ ?_
    obtain ⟨ht_dom, _, hut_ne, _⟩ := hcb t (Metric.sphere_subset_closedBall ht)
    have ht_ne : t ≠ 0 := sphere_zero_ne_zero_local hr ht
    have hzt_an : AnalyticAt ℂ zf t := analyticOnNhd_temmeZComplex n m t ht_dom
    have hzt_ne : zf t ≠ 0 := by rw [hzf_mul_u t]; exact mul_ne_zero ht_ne hut_ne
    exact (continuousAt_const.mul
      ((ContinuousAt.zpow₀ hzt_an.continuousAt _ (Or.inl hzt_ne)).mul
        hzt_an.deriv.continuousAt)).continuousWithinAt
  have hint_zero : CircleIntegrable (fun _ : ℂ ↦ (0 : ℂ)) 0 r :=
    continuousOn_const.circleIntegrable hr.le
  have hint_sum_j : ∀ k, CircleIntegrable (fun t ↦ ∑ j ∈ Finset.range m, termKJ k j t) 0 r :=
    fun k ↦ by
      classical
      have : ∀ (s : Finset ℕ), CircleIntegrable (fun t ↦ ∑ j ∈ s, termKJ k j t) 0 r := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [hint_zero]
        | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hint_kj k a).add ih
      exact this (Finset.range m)
  have hint_sum_k : CircleIntegrable
      (fun t ↦ ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range m, termKJ k j t) 0 r := by
    classical
    have : ∀ (s : Finset ℕ),
        CircleIntegrable (fun t ↦ ∑ k ∈ s, ∑ j ∈ Finset.range m, termKJ k j t) 0 r := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [hint_zero]
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hint_sum_j a).add ih
    exact this (Finset.range (n + 1))
  have hint_hol : CircleIntegrable holTerm 0 r := by
    refine ContinuousOn.circleIntegrable hr.le fun t ht ↦ ?_
    obtain ⟨ht_dom, _, _, hnorm⟩ := hcb t (Metric.sphere_subset_closedBall ht)
    have hzt_an : AnalyticAt ℂ zf t := analyticOnNhd_temmeZComplex n m t ht_dom
    have hp_an : AnalyticAt ℂ (fun w ↦ (ascPochhammer ℂ n).eval (zf w + 1)) t := by
      simp_rw [ascPochhammer_eval_add_one]
      exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (hzt_an.pow k)
    have hne_θ : zf t - (θ : ℂ) ≠ 0 := by
      intro h0
      have heq : zf t = (θ : ℂ) := sub_eq_zero.mp h0
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hθ.le] at hnorm
      exact lt_irrefl θ hnorm
    exact ((hp_an.div analyticAt_const (pow_ne_zero m hθc)).mul
      (hzt_an.deriv.div (hzt_an.sub analyticAt_const) hne_θ)).continuousAt.continuousWithinAt
  have hsum_int_eval :
      (∮ t in C(0, r), ((ascPochhammer ℂ n).eval (zf t + 1) / (zf t) ^ m) *
        (deriv zf t / (zf t - (θ : ℂ)))) =
      -(2 * (Real.pi : ℂ) * Complex.I) *
        ∑ k ∈ Finset.range m, (Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (m - k) := by
    rw [circleIntegral.integral_congr hr.le hdecomp,
      circleIntegral.integral_add hint_sum_k hint_hol, hhol_zero, add_zero]
    have hpull_k : ∀ s : Finset ℕ,
        (∮ t in C(0, r), ∑ k ∈ s, ∑ j ∈ Finset.range m, termKJ k j t) =
          ∑ k ∈ s, ∮ t in C(0, r), ∑ j ∈ Finset.range m, termKJ k j t := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp [circleIntegral]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hs_int :
            CircleIntegrable (fun t ↦ ∑ k ∈ s, ∑ j ∈ Finset.range m, termKJ k j t) 0 r := by
          clear ha ih; induction s using Finset.induction_on with
          | empty => simp [hint_zero]
          | insert b s hb ihb => simp_rw [Finset.sum_insert hb]; exact (hint_sum_j b).add ihb
        rw [circleIntegral.integral_add (hint_sum_j a) hs_int, ih]
    have hpull_j : ∀ k (s : Finset ℕ),
        (∮ t in C(0, r), ∑ j ∈ s, termKJ k j t) = ∑ j ∈ s, ∮ t in C(0, r), termKJ k j t := by
      intro k s; classical
      induction s using Finset.induction_on with
      | empty => simp [circleIntegral]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hs_int : CircleIntegrable (fun t ↦ ∑ j ∈ s, termKJ k j t) 0 r := by
          clear ha ih; induction s using Finset.induction_on with
          | empty => simp [hint_zero]
          | insert b s hb ihb => simp_rw [Finset.sum_insert hb]; exact (hint_kj k b).add ihb
        rw [circleIntegral.integral_add (hint_kj k a) hs_int, ih]
    rw [hpull_k]
    simp_rw [hpull_j]
    have hterm_eval : ∀ k j, (∮ t in C(0, r), termKJ k j t) =
        if j = m - 1 - k ∧ k < m then
          -((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (m - k)) *
            (2 * (Real.pi : ℂ) * Complex.I)
        else 0 := fun k j ↦ by
      dsimp only [termKJ]
      rw [circleIntegral.integral_const_mul, hzpow_eval]
      by_cases hcond : j = m - 1 - k ∧ k < m
      · rw [ite_eq_left hcond, ite_eq_left (by omega : (k : ℤ) + (j : ℤ) - (m : ℤ) = -1)]
        rw [show j + 1 = m - k by omega]
      · rw [ite_eq_right hcond]
        by_cases hp : (k : ℤ) + (j : ℤ) - (m : ℤ) = -1
        · exact absurd ⟨by omega, by omega⟩ hcond
        · rw [ite_eq_right hp, mul_zero]
    simp_rw [hterm_eval]
    have hinner : ∀ k, (∑ j ∈ Finset.range m,
        if j = m - 1 - k ∧ k < m then
          -((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (m - k)) *
            (2 * (Real.pi : ℂ) * Complex.I)
        else 0) =
        if k < m then
          -((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (m - k)) *
            (2 * (Real.pi : ℂ) * Complex.I)
        else 0 := fun k ↦ by
      by_cases hkm : k < m
      · have hiff : ∀ j, (j = m - 1 - k ∧ k < m) ↔ j = m - 1 - k :=
          fun j ↦ ⟨And.left, fun h ↦ ⟨h, hkm⟩⟩
        simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left (by omega : m - 1 - k < m),
          ite_eq_left hkm]
      · simp_rw [show ∀ j, ¬ (j = m - 1 - k ∧ k < m) from fun j h ↦ hkm h.2, ite_false,
          Finset.sum_const_zero, ite_eq_right hkm]
    simp_rw [hinner]
    rw [show Finset.range (n + 1) = Finset.range m ∪ Finset.Ico m (n + 1) from by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega)]
    have htail0 : (∑ k ∈ Finset.Ico m (n + 1),
        if k < m then
          -((Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (m - k)) *
            (2 * (Real.pi : ℂ) * Complex.I)
        else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by simp only [Finset.mem_Ico] at hk; omega)
    rw [htail0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left (Finset.mem_range.mp hk)]; ring
  have hasc_cast : (((ascPochhammer ℝ n).eval (θ + 1) : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval ((θ : ℂ) + 1) := by
    rw [ascPochhammer_eval_add_one, ascPochhammer_eval_add_one]; push_cast; rfl
  have hexp_φθ : Complex.exp (-(phi n m θ : ℂ)) =
      (θ : ℂ) ^ m / (ascPochhammer ℂ n).eval ((θ : ℂ) + 1) := by
    rw [phi_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hp_pos : 0 < (ascPochhammer ℝ n).eval (θ + 1) := ascPochhammer_pos n (θ + 1) (by linarith)
    rw [show -(Real.log ((ascPochhammer ℝ n).eval (θ + 1)) - (m : ℂ) * (Real.log θ : ℂ)) =
      (m : ℂ) * (Real.log θ : ℂ) - (Real.log ((ascPochhammer ℝ n).eval (θ + 1)) : ℂ) by ring,
      Complex.exp_sub, Complex.exp_nat_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Real.exp_log hθ, Real.exp_log hp_pos, hasc_cast]
  have hrhs_eq : (Complex.exp (-(chi n m τ : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (∮ t in C(0, r), ((t + 1) ^ n / t ^ m) * temmeF n m θ t) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (∮ t in C(0, r), Complex.exp (-(chi n m τ : ℂ)) *
          (((t + 1) ^ n / t ^ m) * temmeF n m θ t)) := by
    rw [circleIntegral.integral_const_mul]; ring
  rw [hrhs_eq, circleIntegral.integral_congr hr.le hcongr_main,
    circleIntegral.integral_const_mul, hsum_int_eval, hexp_φθ]
  have hS_sub_one : stirlingSumS (n + 1) (m + 1) θ - 1 = -stirlingSumT (n + 1) (m + 1) θ := by
    rw [stirlingSumT_eq_one_sub (n + 1) (m + 1) hθ]
    ring
  rw [hS_sub_one, ← (shiftedStirlingSum_eq n m hθ).2, shiftedStirlingSumT_def]
  have hnum : (∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k) =
      ∑ k ∈ Finset.range m, (Nat.stirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show n - k = n + 1 - (k + 1) by omega, neg_one_pow_mul_signedStirlingFirst]
  rw [hnum, Complex.ofReal_neg, Complex.ofReal_div, hasc_cast]
  push_cast
  have hpow_sum : (θ : ℂ) ^ m *
      (∑ k ∈ Finset.range m, (Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (m - k)) =
      ∑ k ∈ Finset.range m, (Nat.stirlingFirst (n + 1) (k + 1) : ℂ) * (θ : ℂ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hdiv : (θ : ℂ) ^ m / (θ : ℂ) ^ (m - k) = (θ : ℂ) ^ k := by
      rw [show (θ : ℂ) ^ m = (θ : ℂ) ^ k * (θ : ℂ) ^ (m - k) by
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hk).le],
        mul_div_cancel_right₀ _ (pow_ne_zero _ hθc)]
    rw [← mul_div_assoc, mul_comm ((θ : ℂ) ^ m), mul_div_assoc, hdiv]
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpoch_ne : (ascPochhammer ℂ n).eval ((θ : ℂ) + 1) ≠ 0 := by
    rw [← hasc_cast]
    exact Complex.ofReal_ne_zero.mpr (ascPochhammer_pos n (θ + 1) (by linarith)).ne'
  rw [show (θ : ℂ) ^ m / (ascPochhammer ℂ n).eval ((θ : ℂ) + 1) *
      (-(2 * (Real.pi : ℂ) * Complex.I) *
        ∑ k ∈ Finset.range m, (Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (m - k)) =
      -(2 * (Real.pi : ℂ) * Complex.I) *
        (((θ : ℂ) ^ m *
          ∑ k ∈ Finset.range m, (Nat.stirlingFirst (n + 1) (k + 1) : ℂ) / (θ : ℂ) ^ (m - k)) /
          (ascPochhammer ℂ n).eval ((θ : ℂ) + 1)) by ring, hpow_sum]
  field_simp

/-- Theorem 3.5 (``, ``): Cauchy contour integral representation
`R'_{n+1,m+1}(θ) = (exp(-χ(τ)) / (2πi)) ∮_{|t|=σ} ((t + 1)^n / t^m) g(t) dt` on any circle `C(0, σ)`
(`σ > 0`) whose closed disk lies inside `temmeGDomain n m θ`. -/
theorem remainderR_eq_circleIntegral {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ σ : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hdom : Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ) :
    ((remainderR n m θ : ℝ) : ℂ) =
      (Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeG n m θ t := by
  set τ := tauParam n m θ
  have hτ : 0 < τ := (tauParam_spec hm hmn hθ).1
  obtain ⟨r₀, hr₀, hsmall⟩ := circleIntegral_small_temmeF hm hmn hθ
  set r := min (σ / 2) (min (r₀ / 2) (τ / 2))
  have hr_pos : 0 < r :=
    lt_min (half_pos hσ) (lt_min (half_pos hr₀) (half_pos hτ))
  have hr_le_σ : r ≤ σ := (min_le_left _ _).trans (half_lt_self hσ).le
  have hr_lt_r₀ : r < r₀ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hr_lt_τ : r < τ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hτ))
  have hann : (∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeG n m θ t) =
      ∮ t in C(0, r), ((t + 1) ^ n / t ^ m) * temmeG n m θ t := by
    have han_on : ∀ t ∈ Metric.closedBall (0 : ℂ) σ \ Metric.ball (0 : ℂ) r,
        AnalyticAt ℂ (fun w ↦ ((w + 1) ^ n / w ^ m) * temmeG n m θ w) t := fun t ht ↦ by
      have ht_ne : t ≠ 0 := by
        intro h0; subst h0; exact ht.2 (Metric.mem_ball_self hr_pos)
      exact (((analyticAt_id.add analyticAt_const).pow n).div (analyticAt_id.pow m)
        (pow_ne_zero m ht_ne)).mul (analyticOnNhd_temmeG hm hmn hθ t (hdom ht.1))
    exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr_pos hr_le_σ
      Set.countable_empty
      (fun t ht ↦ (han_on t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ (han_on t ⟨Metric.ball_subset_closedBall ht.1.1,
        fun hmem ↦ ht.1.2 (Metric.ball_subset_closedBall hmem)⟩).differentiableAt
  rw [hann]
  have hG_split : Set.EqOn
      (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeG n m θ t)
      (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeF n m θ t -
        ((t + 1) ^ n / t ^ m) * (1 / (t - (τ : ℂ))))
      (Metric.sphere (0 : ℂ) r) := fun t ht ↦ by
    dsimp only
    have hne : t ≠ (τ : ℂ) := by
      intro heq
      rw [heq, mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hτ.le] at ht
      exact hr_lt_τ.ne ht.symm
    rw [temmeG_of_ne n m θ hne, mul_sub]
  have hint_G : CircleIntegrable (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeG n m θ t) 0 r := by
    refine ContinuousOn.circleIntegrable hr_pos.le fun t ht ↦ ?_
    have ht_ne : t ≠ 0 := sphere_zero_ne_zero_local hr_pos ht
    have ht_dom : t ∈ temmeGDomain n m θ :=
      hdom (Metric.closedBall_subset_closedBall hr_le_σ (Metric.sphere_subset_closedBall ht))
    exact ((((analyticAt_id.add analyticAt_const).pow n).div (analyticAt_id.pow m)
      (pow_ne_zero m ht_ne)).mul
      (analyticOnNhd_temmeG hm hmn hθ t ht_dom)).continuousAt.continuousWithinAt
  have hint_pole : CircleIntegrable
      (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * (1 / (t - (τ : ℂ)))) 0 r := by
    refine ContinuousOn.circleIntegrable hr_pos.le fun t ht ↦ ?_
    have ht_ne : t ≠ 0 := sphere_zero_ne_zero_local hr_pos ht
    have ht_τ : t - (τ : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
      rw [heq, mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hτ.le] at ht
      exact hr_lt_τ.ne ht.symm
    exact ((((continuousAt_id.add continuousAt_const).pow n).div (continuousAt_id.pow m)
      (pow_ne_zero m ht_ne)).mul
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) ht_τ)).continuousWithinAt
  have hint_F : CircleIntegrable (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeF n m θ t) 0 r := by
    have hsum := hint_G.add hint_pole
    refine hsum.congr fun t _ ↦ ?_
    have ht_sphere : circleMap 0 r t ∈ Metric.sphere (0 : ℂ) r :=
      circleMap_mem_sphere 0 hr_pos.le t
    have hsp := hG_split ht_sphere
    dsimp only at hsp ⊢
    change ((circleMap 0 r t + 1) ^ n / (circleMap 0 r t) ^ m) * temmeG n m θ (circleMap 0 r t) +
        ((circleMap 0 r t + 1) ^ n / (circleMap 0 r t) ^ m) * (1 / (circleMap 0 r t - (τ : ℂ))) =
        ((circleMap 0 r t + 1) ^ n / (circleMap 0 r t) ^ m) * temmeF n m θ (circleMap 0 r t)
    rw [hsp]
    ring
  rw [circleIntegral.integral_congr hr_pos.le hG_split,
    circleIntegral.integral_sub hint_F hint_pole, mul_sub]
  have hexp_chi : Complex.exp (-(chi n m τ : ℂ)) = (τ : ℂ) ^ m / (1 + (τ : ℂ)) ^ n := by
    rw [chi_def, show -(((n : ℝ) * Real.log (τ + 1) - (m : ℝ) * Real.log τ : ℝ) : ℂ) =
      (m : ℂ) * (Real.log τ : ℂ) - (n : ℂ) * (Real.log (τ + 1) : ℂ) by push_cast; ring,
      Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_log hτ,
      Real.exp_log (by linarith : 0 < τ + 1)]
    push_cast; rw [add_comm (1 : ℂ) (τ : ℂ)]
  have hbeta := regularizedIncompleteBeta_sub_one_eq_circleIntegral_lt hm hmn.le hτ hr_pos hr_lt_τ
  rw [← hsmall r hr_pos hr_lt_r₀, hexp_chi, ← hbeta, remainderR_def]
  push_cast; ring

/-- Saddle-point formulas `f(t_0) = (1 / (z_0 - θ)) √(χ''(t_0) / φ''(z_0))` and
`g(t_0) = f(t_0) - 1 / (t_0 - τ)` in Theorem 3.5 (``) for `1 ≤ m < n`,
`θ > 0`, and `θ ≠ z_0`. -/
theorem temmeF_and_temmeG_saddlePointT0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ}
    (hθ : 0 < θ) (hne : θ ≠ saddlePointZ0 n m) :
    temmeF n m θ (saddlePointT0 n m : ℂ) =
        (((1 / (saddlePointZ0 n m - θ)) *
          Real.sqrt (iteratedDeriv 2 (chi n m) (saddlePointT0 n m) /
            iteratedDeriv 2 (phi n m) (saddlePointZ0 n m)) : ℝ) : ℂ) ∧
      temmeG n m θ (saddlePointT0 n m : ℂ) =
        temmeF n m θ (saddlePointT0 n m : ℂ) -
          1 / ((saddlePointT0 n m : ℂ) - (tauParam n m θ : ℂ)) := by
  set z₀ := saddlePointZ0 n m
  set t₀ := saddlePointT0 n m
  have ht₀ : 0 < t₀ := saddlePointT0_pos hm hmn
  have ht₀_ne : (t₀ : ℂ) ≠ (tauParam n m θ : ℂ) := by
    intro heq
    apply hne
    have hreal : t₀ = tauParam n m θ := Complex.ofReal_inj.mp heq
    have := congrArg (temmeZOfT n m) hreal.symm
    rwa [tauParam_def, temmeZOfT_temmeTOfZ hm hmn hθ, temmeZOfT_saddlePointT0 hm hmn] at this
  refine ⟨?_, temmeG_of_ne n m θ ht₀_ne⟩
  rw [temmeF_def, deriv_temmeZComplex_ofReal hm hmn ht₀,
    (hasDerivAt_temmeZOfT_saddlePointT0 hm hmn).deriv,
    temmeZComplex_ofReal hm hmn ht₀.le, temmeZOfT_saddlePointT0 hm hmn]
  push_cast; ring

/-! ### Recursive asymptotic integrands `temmeCoeffG` and `temmeCoeffH` (``) -/

/-- Recursive integration-by-parts functions `G_k(t)` (``), starting from
`G_0(t) = g(t)` (`temmeG n m θ`) and iterating `G_{k+1}(t) = - d/dt (t (1 + t) H_k(t))` with
`H_k = dslope G_k t_0`. -/
def temmeCoeffG (n m : ℕ) (θ : ℝ) : ℕ → ℂ → ℂ
  | 0 => temmeG n m θ
  | k + 1 => fun t ↦ -deriv
      (fun w ↦ w * (1 + w) * dslope (temmeCoeffG n m θ k) (saddlePointT0 n m : ℂ) w) t

/-- Divided-difference companion `H_k(t) = (G_k(t) - G_k(t_0)) / (t - t_0)` (``)
extended holomorphically across `t = t_0` via `dslope`. -/
def temmeCoeffH (n m : ℕ) (θ : ℝ) (k : ℕ) : ℂ → ℂ :=
  dslope (temmeCoeffG n m θ k) (saddlePointT0 n m : ℂ)

@[simp]
theorem temmeCoeffG_zero (n m : ℕ) (θ : ℝ) : temmeCoeffG n m θ 0 = temmeG n m θ := by rfl

theorem temmeCoeffH_def (n m : ℕ) (θ : ℝ) (k : ℕ) :
    temmeCoeffH n m θ k = dslope (temmeCoeffG n m θ k) (saddlePointT0 n m : ℂ) := by rfl

theorem temmeCoeffH_of_ne (n m : ℕ) (θ : ℝ) (k : ℕ) {t : ℂ} (ht : t ≠ (saddlePointT0 n m : ℂ)) :
    temmeCoeffH n m θ k t =
      (temmeCoeffG n m θ k t - temmeCoeffG n m θ k (saddlePointT0 n m : ℂ)) /
        (t - (saddlePointT0 n m : ℂ)) := by
  rw [temmeCoeffH_def, dslope_of_ne _ ht, slope_def_field]

theorem temmeCoeffG_succ (n m : ℕ) (θ : ℝ) (k : ℕ) (t : ℂ) :
    temmeCoeffG n m θ (k + 1) t =
      -deriv (fun w ↦ w * (1 + w) * temmeCoeffH n m θ k w) t := by rfl

/-- Complex analyticity of `G_k` on `temmeGDomain n m θ` for all `k : ℕ`. -/
theorem analyticOnNhd_temmeCoeffG {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ)
    (k : ℕ) :
    AnalyticOnNhd ℂ (temmeCoeffG n m θ k) (temmeGDomain n m θ) := by
  induction k with
  | zero => exact analyticOnNhd_temmeG hm hmn hθ
  | succ k ih =>
    have hprod : AnalyticOnNhd ℂ
        (fun w ↦ w * (1 + w) * dslope (temmeCoeffG n m θ k) (saddlePointT0 n m : ℂ) w)
        (temmeGDomain n m θ) :=
      fun w hw ↦ ((analyticAt_id.mul (analyticAt_const.add analyticAt_id)).mul
        ((ih.dslope _) w hw))
    intro t ht
    exact (hprod.deriv t ht).neg

/-- Complex analyticity of `H_k` on `temmeGDomain n m θ` for all `k : ℕ`. -/
theorem analyticOnNhd_temmeCoeffH {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ)
    (k : ℕ) :
    AnalyticOnNhd ℂ (temmeCoeffH n m θ k) (temmeGDomain n m θ) :=
  (analyticOnNhd_temmeCoeffG hm hmn hθ k).dslope _

end Papers.arxiv_2111_11221
