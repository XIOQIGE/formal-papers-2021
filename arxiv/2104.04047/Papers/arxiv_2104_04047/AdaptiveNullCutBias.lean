module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.AdaptiveNullCutBounds

/-!
# Deterministic Odd-Cut Bias and Plug-In Estimator Stability Bounds

This module establishes the deterministic bias and perturbation estimates for the odd-cut
expectation $\mathbb{E}_0[A_{D, D^c}]$, the diagonal excess $W_D^m / m! - \mathbb{E}_0[A_D]$,
and the plug-in estimator $\widehat{p}_{D, m}$ used in the Type I error analysis of Theorem 3.1
(`main.tex:387–391`) of Mingao Yuan and Zuofeng Shang, *Heterogeneous Dense Subhypergraph Detection*
(`arXiv:2104.04047v1`).

## Main declarations

- `Papers.arxiv_2104_04047.adaptiveRootDiff_ge_of_ideal_close`: lower perturbation bound for
  $2^{-m} (x^{1/m} - (x - 2y)^{1/m})^m$ around ideal weights $(x_0, y_0)$.
- `Papers.arxiv_2104_04047.idealOddCutWeightSum_sub_nullExpectedOddCut_le`: relative gap
  between the ordered-tuple odd-cut weight sum and $\mathbb{E}_0[A_{D, D^c}]$.
- `Papers.arxiv_2104_04047.one_add_sum_sq_div_mul_nullExpectedEdges_le`: lower bound on the
  diagonal excess $W_D^m / m! - \mathbb{E}_0[A_D]$ via $\sum_{i \in D} W_i^2 / W_D^2$.

## Source correspondence

- `main.tex`:
  - Section 3 (Proof of Theorem 3.1, `main.tex:450–482`):
    `adaptiveRootDiff_ge_of_ideal_close`, `idealOddCutWeightSum_sub_nullExpectedOddCut_le`,
    `one_add_sum_sq_div_mul_nullExpectedEdges_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

section AdaptiveNullCutBias

private lemma card_mul_wMin_le_weightSum_bias {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : (D.card : ℝ) * wMin W ≤ weightSum W D := by
  rw [weightSum_def]
  calc
    (D.card : ℝ) * wMin W = ∑ _i ∈ D, wMin W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ D, (W i : ℝ) := Finset.sum_le_sum fun i _ ↦ wMin_le W i

private lemma weightSum_le_card_mul_wMax_bias {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : weightSum W D ≤ (D.card : ℝ) * wMax W := by
  rw [weightSum_def]
  calc
    ∑ i ∈ D, (W i : ℝ) ≤ ∑ _i ∈ D, wMax W := Finset.sum_le_sum fun i _ ↦ le_wMax W i
    _ = (D.card : ℝ) * wMax W := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma rpow_sub_rpow_antitone_of_le {m : ℕ} (hm : 1 ≤ m) {h w z : ℝ}
    (hh0 : 0 ≤ h) (hw0 : 0 ≤ w) (hwz : w ≤ z) :
    (z + h) ^ (1 / (m : ℝ)) - z ^ (1 / (m : ℝ)) ≤
      (w + h) ^ (1 / (m : ℝ)) - w ^ (1 / (m : ℝ)) := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh)
    by_cases hw_eq : w = z
    · subst hw_eq; exact le_rfl
    · have hwz_lt : w < z := lt_of_le_of_ne hwz hw_eq
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hz_pos : 0 < z := lt_of_le_of_lt hw0 hwz_lt
      have hzh_pos : 0 < z + h := by linarith
      let t : ℝ := (z - w) / (z - w + h)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h1 : (1 - t) * (z + h) + t * w = w + h := by
        dsimp only [t]; field_simp [show z - w + h ≠ 0 by linarith]; ring
      have h2 : t * (z + h) + (1 - t) * w = z := by
        dsimp only [t]; field_simp [show z - w + h ≠ 0 by linarith]; ring
      let f : ℝ → ℝ := fun u ↦ u ^ (1 / (m : ℝ))
      have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f := by
        refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
        dsimp only [f]
        let A : ℝ := (a * u + b * v) ^ (1 / (m : ℝ))
        have hA0 : 0 ≤ A := Real.rpow_nonneg (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)) _
        have hAm : A ^ m = a * u + b * v := by
          rw [← Real.rpow_natCast,
            ← Real.rpow_mul (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)),
            one_div_mul_cancel hm_ne, Real.rpow_one]
        let U : ℝ := u ^ (1 / (m : ℝ))
        let V : ℝ := v ^ (1 / (m : ℝ))
        have hU0 : 0 ≤ U := Real.rpow_nonneg hu _
        have hV0 : 0 ≤ V := Real.rpow_nonneg hv _
        have hUm : U ^ m = u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu, one_div_mul_cancel hm_ne, Real.rpow_one]
        have hVm : V ^ m = v := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hv, one_div_mul_cancel hm_ne, Real.rpow_one]
        have hconv := (convexOn_pow m).2 (Set.mem_Ici.mpr hU0) (Set.mem_Ici.mpr hV0) ha hb hab
        simp only [smul_eq_mul] at hconv
        rw [hUm, hVm, ← hAm] at hconv
        by_contra hlt; push Not at hlt
        have hlt_m : A ^ m < (a * U + b * V) ^ m :=
          pow_lt_pow_left₀ hlt hA0 (by omega)
        linarith
      have hc1 := hconc.2 (Set.mem_Ici.mpr hzh_pos.le) (Set.mem_Ici.mpr hw0)
        ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
      have hc2 := hconc.2 (Set.mem_Ici.mpr hzh_pos.le) (Set.mem_Ici.mpr hw0)
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hc1 hc2
      rw [h2] at hc1
      rw [h1] at hc2
      dsimp only [f] at hc1 hc2
      linarith

private lemma sub_pow_eq_sub_mul_geom_sum_bias (m : ℕ) (u v : ℝ) :
    u ^ m - v ^ m = (u - v) * ∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]; simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum : (∑ x ∈ Finset.range m, u ^ x * v ^ (m - x)) =
        v * ∑ x ∈ Finset.range m, u ^ x * v ^ (m - 1 - x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hpow : v ^ (m - j) = v * v ^ (m - 1 - j) := by rw [← pow_succ']; congr 1; omega
      rw [hpow]; ring
    rw [hsum]; simp only [pow_succ']
    linear_combination v * ih

private lemma one_sub_rpow_one_sub_mul_ge {m : ℕ} (hm : 1 ≤ m) {γ z : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (1 - (1 - γ) / (1 - z)) * (1 - (1 - z) ^ (1 / (m : ℝ))) ≤
      1 - (1 - γ * z) ^ (1 / (m : ℝ)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz1
    have h1γz_pos : 0 < 1 - γ * z := by nlinarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    let u : ℝ := (1 - z) ^ (1 / (m : ℝ))
    let v : ℝ := (1 - γ * z) ^ (1 / (m : ℝ))
    have hu_pos : 0 < u := Real.rpow_pos_of_pos h1z_pos _
    have hv_pos : 0 < v := Real.rpow_pos_of_pos h1γz_pos _
    have huv : u ≤ v :=
      Real.rpow_le_rpow h1z_pos.le (by nlinarith) (one_div_nonneg.mpr hm_pos.le)
    have hv1 : v ≤ 1 :=
      Real.rpow_le_one h1γz_pos.le (by nlinarith) (one_div_nonneg.mpr hm_pos.le)
    have hu1 : u ≤ 1 := huv.trans hv1
    have hum : u ^ m = 1 - z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1z_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]
    have hvm : v ^ m = 1 - γ * z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1γz_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]
    have h1u : 1 - u ^ m = (1 - u) * ∑ j ∈ Finset.range m, u ^ j := by
      have h := sub_pow_eq_sub_mul_geom_sum_bias m 1 u
      simp only [one_pow, one_mul] at h
      simpa [Finset.sum_range_reflect] using h
    have hvu_eq : v ^ m - u ^ m = (v - u) * ∑ j ∈ Finset.range m, v ^ j * u ^ (m - 1 - j) :=
      sub_pow_eq_sub_mul_geom_sum_bias m v u
    have hnum_le : (∑ j ∈ Finset.range m, u ^ j) ≤ (m : ℝ) := by
      calc
        ∑ j ∈ Finset.range m, u ^ j ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hu_pos.le hu1
        _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hden_ge : (m : ℝ) * u ^ (m - 1) ≤ ∑ j ∈ Finset.range m, v ^ j * u ^ (m - 1 - j) := by
      calc
        (m : ℝ) * u ^ (m - 1) = ∑ _j ∈ Finset.range m, u ^ (m - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range m, v ^ j * u ^ (m - 1 - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < m := Finset.mem_range.mp hj
          have hexp : j + (m - 1 - j) = m - 1 := by omega
          calc
            u ^ (m - 1) = u ^ j * u ^ (m - 1 - j) := by rw [← pow_add, hexp]
            _ ≤ v ^ j * u ^ (m - 1 - j) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu_pos.le huv j) (pow_nonneg hu_pos.le _)
    have hvu_nonneg : 0 ≤ v - u := sub_nonneg.mpr huv
    have h1u_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hprod_le : (v - u) * ((m : ℝ) * u ^ (m - 1)) ≤ (1 - γ) * ((1 - u) * (m : ℝ)) := by
      have hstep1 : (v - u) * ((m : ℝ) * u ^ (m - 1)) ≤ (1 - γ) * z := by
        calc
          (v - u) * ((m : ℝ) * u ^ (m - 1))
            ≤ (v - u) * ∑ j ∈ Finset.range m, v ^ j * u ^ (m - 1 - j) :=
              mul_le_mul_of_nonneg_left hden_ge hvu_nonneg
          _ = v ^ m - u ^ m := hvu_eq.symm
          _ = (1 - γ) * z := by rw [hvm, hum]; ring
      have hz_eq : z = (1 - u) * ∑ j ∈ Finset.range m, u ^ j := by rw [← h1u, hum]; ring
      have hstep2 : (1 - γ) * z ≤ (1 - γ) * ((1 - u) * (m : ℝ)) := by
        rw [hz_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnum_le h1u_nonneg) (by linarith)
      exact hstep1.trans hstep2
    have hu_pow_ge : 1 - z ≤ u ^ (m - 1) := by
      rw [← hum]
      have hle : u ^ m ≤ u ^ (m - 1) := by
        have := mul_le_mul_of_nonneg_right hu1 (pow_nonneg hu_pos.le (m - 1))
        simpa [← pow_succ', Nat.sub_add_cancel hm] using this
      exact hle
    have hvu_bound : (v - u) * (1 - z) ≤ (1 - γ) * (1 - u) := by
      have h1 : (v - u) * ((m : ℝ) * (1 - z)) ≤ (1 - γ) * ((1 - u) * (m : ℝ)) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_pow_ge hm_pos.le)
          hvu_nonneg).trans hprod_le
      have h2 : (m : ℝ) * ((v - u) * (1 - z)) ≤ (m : ℝ) * ((1 - γ) * (1 - u)) := by
        linarith
      exact le_of_mul_le_mul_left h2 hm_pos
    have hdiv : v - u ≤ ((1 - γ) / (1 - z)) * (1 - u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1z_pos]
      exact hvu_bound
    change (1 - (1 - γ) / (1 - z)) * (1 - u) ≤ 1 - v
    linarith

/-- Lower perturbation bound for $2^{-m} (x^{1/m} - (x - 2y)^{1/m})^m$ when
$x \le \beta x_0$ with $\beta \ge 1$, $y \ge \alpha y_0$ with $\alpha \in [0, 1]$, and
$2 y_0 < x_0$. -/
lemma adaptiveRootDiff_ge_of_ideal_close {m : ℕ} (hm : 1 ≤ m) {α β x0 y0 x y : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ1 : 1 ≤ β) (hy0 : 0 ≤ y0) (h2y0 : 2 * y0 < x0)
    (hx_upp : x ≤ β * x0) (hy_low : α * y0 ≤ y) (h2yx : 2 * y ≤ x)
    (hcoef_nn : 0 ≤ 1 - (1 - α / β) / (1 - 2 * y0 / x0)) :
    (1 - (1 - α / β) / (1 - 2 * y0 / x0)) ^ m *
        ((1 / (2 : ℝ) ^ m) * (x0 ^ (1 / (m : ℝ)) - (x0 - 2 * y0) ^ (1 / (m : ℝ))) ^ m) ≤
      (1 / (2 : ℝ) ^ m) * (x ^ (1 / (m : ℝ)) - (x - 2 * y) ^ (1 / (m : ℝ))) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hx0_pos : 0 < x0 := by linarith
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ1
  have hαy0 : 0 ≤ α * y0 := mul_nonneg hα0 hy0
  have hx_ge_2αy0 : 2 * (α * y0) ≤ x := by linarith
  have h1 :
      x ^ (1 / (m : ℝ)) - (x - 2 * (α * y0)) ^ (1 / (m : ℝ)) ≤
        x ^ (1 / (m : ℝ)) - (x - 2 * y) ^ (1 / (m : ℝ)) :=
    sub_le_sub_left
      (Real.rpow_le_rpow (sub_nonneg.mpr h2yx) (by linarith) (one_div_nonneg.mpr hm_pos.le)) _
  have h2 :
      (β * x0) ^ (1 / (m : ℝ)) - (β * x0 - 2 * (α * y0)) ^ (1 / (m : ℝ)) ≤
        x ^ (1 / (m : ℝ)) - (x - 2 * (α * y0)) ^ (1 / (m : ℝ)) := by
    have hanti := rpow_sub_rpow_antitone_of_le hm (by positivity : 0 ≤ 2 * (α * y0))
      (sub_nonneg.mpr hx_ge_2αy0) (sub_le_sub_right hx_upp (2 * (α * y0)))
    rwa [sub_add_cancel, sub_add_cancel] at hanti
  let γ : ℝ := α / β
  let z : ℝ := 2 * y0 / x0
  have hγ0 : 0 ≤ γ := div_nonneg hα0 hβ_pos.le
  have hγ1 : γ ≤ 1 := (div_le_one hβ_pos).mpr (hα1.trans hβ1)
  have hz0 : 0 ≤ z := div_nonneg (by positivity) hx0_pos.le
  have hz1 : z < 1 := (div_lt_one hx0_pos).mpr h2y0
  have hscale_exact :
      (β * x0) ^ (1 / (m : ℝ)) - (β * x0 - 2 * (α * y0)) ^ (1 / (m : ℝ)) =
        (β ^ (1 / (m : ℝ)) * x0 ^ (1 / (m : ℝ))) * (1 - (1 - γ * z) ^ (1 / (m : ℝ))) := by
    have hx_sub_eq : β * x0 - 2 * (α * y0) = (β * x0) * (1 - γ * z) := by
      dsimp only [γ, z]; field_simp [hβ_pos.ne', hx0_pos.ne']
    have h1γz_nn : 0 ≤ 1 - γ * z := by nlinarith
    rw [hx_sub_eq, Real.mul_rpow hβ_pos.le hx0_pos.le,
      Real.mul_rpow (mul_nonneg hβ_pos.le hx0_pos.le) h1γz_nn,
      Real.mul_rpow hβ_pos.le hx0_pos.le]
    ring
  have hideal_eq :
      x0 ^ (1 / (m : ℝ)) - (x0 - 2 * y0) ^ (1 / (m : ℝ)) =
        x0 ^ (1 / (m : ℝ)) * (1 - (1 - z) ^ (1 / (m : ℝ))) := by
    have hx0_sub_eq : x0 - 2 * y0 = x0 * (1 - z) := by
      dsimp only [z]; field_simp [hx0_pos.ne']
    rw [hx0_sub_eq, Real.mul_rpow hx0_pos.le (sub_nonneg.mpr hz1.le)]
    ring
  have hβ_rpow_ge1 : 1 ≤ β ^ (1 / (m : ℝ)) :=
    Real.one_le_rpow hβ1 (one_div_nonneg.mpr hm_pos.le)
  have hratio_ge := one_sub_rpow_one_sub_mul_ge hm hγ0 hγ1 hz0 hz1
  have h3 :
      (1 - (1 - α / β) / (1 - 2 * y0 / x0)) *
          (x0 ^ (1 / (m : ℝ)) - (x0 - 2 * y0) ^ (1 / (m : ℝ))) ≤
        (β * x0) ^ (1 / (m : ℝ)) - (β * x0 - 2 * (α * y0)) ^ (1 / (m : ℝ)) := by
    rw [hideal_eq, hscale_exact]
    have h1x_nn : 0 ≤ 1 - (1 - z) ^ (1 / (m : ℝ)) :=
      sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr hz1.le) (by linarith)
        (one_div_nonneg.mpr hm_pos.le))
    have h1γz_nn : 0 ≤ 1 - (1 - γ * z) ^ (1 / (m : ℝ)) :=
      sub_nonneg.mpr (Real.rpow_le_one (by nlinarith) (by nlinarith)
        (one_div_nonneg.mpr hm_pos.le))
    have hx0_rpow_nn : 0 ≤ x0 ^ (1 / (m : ℝ)) := Real.rpow_nonneg hx0_pos.le _
    calc
      (1 - (1 - γ) / (1 - z)) * (x0 ^ (1 / (m : ℝ)) * (1 - (1 - z) ^ (1 / (m : ℝ))))
        = x0 ^ (1 / (m : ℝ)) * ((1 - (1 - γ) / (1 - z)) * (1 - (1 - z) ^ (1 / (m : ℝ)))) := by
            ring
      _ ≤ x0 ^ (1 / (m : ℝ)) * (1 - (1 - γ * z) ^ (1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hratio_ge hx0_rpow_nn
      _ ≤ (β ^ (1 / (m : ℝ)) * x0 ^ (1 / (m : ℝ))) * (1 - (1 - γ * z) ^ (1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left hx0_rpow_nn hβ_rpow_ge1) h1γz_nn
  have hdiff_ge :
      (1 - (1 - α / β) / (1 - 2 * y0 / x0)) *
          (x0 ^ (1 / (m : ℝ)) - (x0 - 2 * y0) ^ (1 / (m : ℝ))) ≤
        x ^ (1 / (m : ℝ)) - (x - 2 * y) ^ (1 / (m : ℝ)) :=
    h3.trans (h2.trans h1)
  have hbase_nn : 0 ≤ x0 ^ (1 / (m : ℝ)) - (x0 - 2 * y0) ^ (1 / (m : ℝ)) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr h2y0.le) (by linarith)
      (one_div_nonneg.mpr hm_pos.le))
  have hpow := pow_le_pow_left₀ (mul_nonneg hcoef_nn hbase_nn) hdiff_ge m
  rw [mul_pow] at hpow
  calc
    (1 - (1 - α / β) / (1 - 2 * y0 / x0)) ^ m *
        ((1 / (2 : ℝ) ^ m) * (x0 ^ (1 / (m : ℝ)) - (x0 - 2 * y0) ^ (1 / (m : ℝ))) ^ m)
      = (1 / (2 : ℝ) ^ m) * ((1 - (1 - α / β) / (1 - 2 * y0 / x0)) ^ m *
          (x0 ^ (1 / (m : ℝ)) - (x0 - 2 * y0) ^ (1 / (m : ℝ))) ^ m) := by ring
    _ ≤ (1 / (2 : ℝ) ^ m) * (x ^ (1 / (m : ℝ)) - (x - 2 * y) ^ (1 / (m : ℝ))) ^ m :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma card_image_univ_eq_iff_injective_fin {m N : ℕ} (idx : Fin m → Fin N) :
    (Finset.univ.image idx).card = m ↔ Function.Injective idx := by
  simpa [Set.injOn_univ] using
    (Finset.card_image_iff (s := (Finset.univ : Finset (Fin m))) (f := idx))

private lemma card_univ_filter_image_eq_factorial {m N : ℕ} (e : Finset (Fin N))
    (he : e.card = m) :
    ((Finset.univ : Finset (Fin m → Fin N)).filter
      fun idx ↦ Finset.univ.image idx = e).card = m.factorial := by
  let F := (Finset.univ : Finset (Fin m → Fin N)).filter
    fun idx ↦ Finset.univ.image idx = e
  change F.card = m.factorial; rw [← Fintype.card_coe]
  have hbij : ∀ idx : F, Function.Bijective (fun i : Fin m ↦ (⟨idx.1 i, by
      rw [← (Finset.mem_filter.mp idx.2).2]
      exact Finset.mem_image_of_mem idx.1 (Finset.mem_univ i)⟩ : e)) := fun idx ↦ by
    have hinj : Function.Injective idx.1 :=
      (card_image_univ_eq_iff_injective_fin idx.1).mp (Eq.symm (Finset.mem_filter.mp idx.2).2 ▸ he)
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_coe, he]
    exact ⟨fun i j hij ↦ hinj (Subtype.ext_iff.mp hij), rfl⟩
  let toEquiv : F → (Fin m ≃ e) := fun idx ↦ Equiv.ofBijective _ (hbij idx)
  let ofEquiv : (Fin m ≃ e) → F := fun τ ↦ ⟨fun i ↦ (τ i : Fin N), by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (τ i).2, fun hv ↦ ⟨Equiv.symm τ ⟨v, hv⟩, by simp⟩⟩⟩
  have hEquiv : F ≃ (Fin m ≃ e) :=
    { toFun := toEquiv, invFun := ofEquiv,
      left_inv := fun idx ↦ by ext i; simp [toEquiv, ofEquiv],
      right_inv := fun τ ↦ by ext i; simp [toEquiv, ofEquiv] }
  have hev : e ≃ Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_coe, he, Fintype.card_fin])
  calc
    Fintype.card F = Fintype.card (Fin m ≃ e) := Fintype.card_congr hEquiv
    _ = Fintype.card (Equiv.Perm (Fin m)) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) hev)
    _ = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Relative bias bound comparing the ordered-tuple odd-cut weight sum `idealOddCutWeightSum`
against the true null expected odd-cut edge count $\mathbb{E}_0[A_{D, D^c}]$ when
$W_D \le W_{\mathcal{V}} / 2$. -/
lemma idealOddCutWeightSum_sub_nullExpectedOddCut_le {m N n : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) (hwMin : 0 < wMin W) (hn : m ≤ n ∧ n < N) (_h2nN : 2 * n ≤ N)
    {D : Finset (Fin N)} (hD1 : 1 ≤ D.card)
    (hWD_half : weightSum W D ≤ (1 / 2) * weightSum W Finset.univ) :
    (1 - (m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1) *
        (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
          (∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W Finset.univ) ^ 2)) *
        idealOddCutWeightSum m W D ≤
      nullExpectedOddCut (rankOneProb (m := m) W) D := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hN0 : 0 < N := by omega
  have hn1 : 1 ≤ n := hm1.trans hn.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD1
  have hwMax_pos : 0 < wMax W :=
    hwMin.trans_le ((wMin_le W ⟨0, hN0⟩).trans (le_wMax W ⟨0, hN0⟩))
  let WV := weightSum W Finset.univ
  let WD := weightSum W D
  let WDc := weightSum W Dᶜ
  have hWV_ge : (N : ℝ) * wMin W ≤ WV := by
    simpa [WV] using card_mul_wMin_le_weightSum_bias W (Finset.univ : Finset (Fin N))
  have hWV_pos : 0 < WV := (mul_pos hN_pos hwMin).trans_le hWV_ge
  have hWD_ge : (D.card : ℝ) * wMin W ≤ WD := card_mul_wMin_le_weightSum_bias W D
  have hWD_pos : 0 < WD := (mul_pos hD_pos hwMin).trans_le hWD_ge
  let Podd := (Finset.univ : Finset (Fin m → Fin N)).filter
    fun idx ↦ Odd (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card
  let Pinj := Podd.filter Function.Injective
  have hPodd_sum :
      (∑ idx ∈ Podd, ∏ r : Fin m, (W (idx r) : ℝ)) =
        (m.factorial : ℝ) * idealOddCutWeightSum m W D := by
    have hsum_add : (WDc + WD) ^ m = ∑ idx : Fin m → Fin N, ∏ r : Fin m, (W (idx r) : ℝ) := by
      have huniv : WDc + WD = WV := by
        dsimp only [WD, WDc, WV]
        rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
        exact Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ))
      have hWV_sum : WV ^ m = ∏ _r : Fin m, ∑ i : Fin N, (W i : ℝ) := by
        dsimp only [WV]
        rw [weightSum_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [huniv, hWV_sum]
      exact Finset.prod_univ_sum (fun _ : Fin m ↦ (Finset.univ : Finset (Fin N)))
        (fun (_ : Fin m) (i : Fin N) ↦ (W i : ℝ))
    have hsum_sub :
        (WDc - WD) ^ m =
          ∑ idx : Fin m → Fin N,
            ((-1 : ℝ) ^ (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card *
              ∏ r : Fin m, (W (idx r) : ℝ)) := by
      have hcoord : WDc - WD = ∑ i : Fin N, (if i ∈ D then (-1 : ℝ) else 1) * (W i : ℝ) := by
        simp_rw [ite_mul, neg_one_mul, one_mul, Finset.sum_ite]
        have h1 : (Finset.univ : Finset (Fin N)).filter (· ∈ D) = D := by ext x; simp
        have h2 : (Finset.univ : Finset (Fin N)).filter (· ∉ D) = Dᶜ := by ext x; simp
        rw [h1, h2]; simp only [Finset.sum_neg_distrib, WD, WDc, weightSum_def]; ring
      rw [show (WDc - WD) ^ m =
            ∏ _r : Fin m, ∑ i : Fin N, (if i ∈ D then (-1 : ℝ) else 1) * (W i : ℝ) by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcoord],
        Finset.prod_univ_sum (fun _ : Fin m ↦ (Finset.univ : Finset (Fin N)))
          (fun (_ : Fin m) (i : Fin N) ↦ (if i ∈ D then (-1 : ℝ) else 1) * (W i : ℝ))]
      exact Finset.sum_congr rfl fun idx _ ↦ by
        rw [Finset.prod_mul_distrib, Finset.prod_ite]; simp
    have hdiff :
        (WDc + WD) ^ m - (WDc - WD) ^ m =
          2 * ∑ idx ∈ Podd, ∏ r : Fin m, (W (idx r) : ℝ) := by
      rw [hsum_add, hsum_sub, ← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → Fin N))
          (fun idx ↦ Odd (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card)]
      have hnot :
          (∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter
              (fun idx ↦ ¬Odd (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card),
            ((∏ r : Fin m, (W (idx r) : ℝ)) -
              (-1 : ℝ) ^ (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card *
                ∏ r : Fin m, (W (idx r) : ℝ))) = 0 :=
        Finset.sum_eq_zero fun idx hidx ↦ by
          have hev := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hidx).2
          rw [hev.neg_one_pow, one_mul, sub_self]
      rw [hnot, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx hidx ↦ by
        rw [((Finset.mem_filter.mp hidx).2).neg_one_pow]; ring
    have hbinom := sub_pow_eq_add_pow_sub_two_mul_odd_sum hm1 WDc WD
    have hfact_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    rw [idealOddCutWeightSum_def, ← mul_assoc, mul_one_div_cancel hfact_ne, one_mul]
    dsimp only [WD, WDc] at hbinom hdiff
    linarith
  have hPinj_eq :
      (∑ idx ∈ Pinj, ∏ r : Fin m, (W (idx r) : ℝ)) =
        (m.factorial : ℝ) * nullExpectedOddCut (rankOneProb (m := m) W) D := by
    let E : Finset (Finset (Fin N)) := (oddCutHyperedges m D).map
      ⟨fun e : Hyperedge m N ↦ (e : Finset (Fin N)), Subtype.val_injective⟩
    have hmaps : ∀ idx ∈ Pinj, Finset.univ.image idx ∈ E := by
      intro idx hidx
      rcases Finset.mem_filter.mp hidx with ⟨hPodd, hinj⟩
      have hcard : (Finset.univ.image idx).card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      refine Finset.mem_map.mpr ⟨(⟨Finset.univ.image idx, hcard⟩ : Hyperedge m N), ?_, rfl⟩
      rw [mem_oddCutHyperedges_iff]
      change Odd ((Finset.univ.image idx) ∩ D).card
      have hinter : (Finset.univ.image idx) ∩ D =
          (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).image idx := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨⟨a, ha⟩, hv⟩ ↦ ⟨a, ha ▸ hv, ha⟩, fun ⟨a, haD, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ haD⟩⟩
      rw [hinter, Finset.card_image_of_injective _ hinj]
      exact (Finset.mem_filter.mp hPodd).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber :
        ∀ e ∈ E,
          (∑ idx ∈ Pinj.filter (fun idx ↦ Finset.univ.image idx = e),
            ∏ r : Fin m, (W (idx r) : ℝ)) =
          (m.factorial : ℝ) * ∏ i ∈ e, (W i : ℝ) := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
      have he_odd : Odd ((e' : Finset (Fin N)) ∩ D).card :=
        (mem_oddCutHyperedges_iff (e := e')).mp he'
      have hfilter_eq :
          Pinj.filter (fun idx ↦ Finset.univ.image idx = (e' : Finset (Fin N))) =
            (Finset.univ : Finset (Fin m → Fin N)).filter
              (fun idx ↦ Finset.univ.image idx = (e' : Finset (Fin N))) := by
        ext idx
        simp only [Pinj, Podd, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ?_⟩
        have hinj := (card_image_univ_eq_iff_injective_fin idx).mp (heq ▸ e'.2)
        have hinter : (Finset.univ.image idx) ∩ D =
            (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).image idx := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_filter]
          exact ⟨fun ⟨⟨a, ha⟩, hv⟩ ↦ ⟨a, ha ▸ hv, ha⟩,
            fun ⟨a, haD, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ haD⟩⟩
        have hcard_eq :
            (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card =
              ((e' : Finset (Fin N)) ∩ D).card := by
          rw [← heq, hinter, Finset.card_image_of_injective _ hinj]
        exact ⟨⟨hcard_eq ▸ he_odd, hinj⟩, heq⟩
      have hterm :
          ∀ idx ∈ Pinj.filter (fun idx ↦ Finset.univ.image idx = (e' : Finset (Fin N))),
            (∏ r : Fin m, (W (idx r) : ℝ)) = ∏ i ∈ (e' : Finset (Fin N)), (W i : ℝ) :=
        fun idx hidx ↦ by
          rcases Finset.mem_filter.mp hidx with ⟨hPinj, heq⟩
          rw [← heq, Finset.prod_image (fun x _ y _ hxy ↦ (Finset.mem_filter.mp hPinj).2 hxy)]
      dsimp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hfilter_eq]
      congr 1
      exact_mod_cast card_univ_filter_image_eq_factorial (e' : Finset (Fin N)) e'.2
    rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum]
    congr 1
    dsimp only [E]
    rw [Finset.sum_map, nullExpectedOddCut_def]
    exact Finset.sum_congr rfl fun e _ ↦ by
      dsimp only [Function.Embedding.coeFn_mk]
      exact (coe_rankOneProb W e).symm
  let badSet := Podd.filter (fun idx ↦ ¬Function.Injective idx)
  have hsplit_Podd :
      (∑ idx ∈ Podd, ∏ r : Fin m, (W (idx r) : ℝ)) =
        (∑ idx ∈ Pinj, ∏ r : Fin m, (W (idx r) : ℝ)) +
          (∑ idx ∈ badSet, ∏ r : Fin m, (W (idx r) : ℝ)) := by
    simpa [Pinj, badSet] using
      (Finset.sum_filter_add_sum_filter_not Podd Function.Injective
        (fun idx ↦ ∏ r : Fin m, (W (idx r) : ℝ))).symm
  let triples :=
    ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) ×ˢ
      (Finset.univ : Finset (Fin m))).filter
      fun t : Fin m × Fin m × Fin m ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hbad_sub :
      badSet ⊆
        triples.biUnion fun tr ↦
          (Finset.univ : Finset (Fin m → Fin N)).filter
            fun idx ↦ idx tr.1 = idx tr.2.1 ∧ idx tr.2.2 ∈ D := by
    intro idx hidx
    rcases Finset.mem_filter.mp hidx with ⟨hPodd, hnotInj⟩
    have hodd := (Finset.mem_filter.mp hPodd).2
    have hnotInj' : ∃ a b : Fin m, a ≠ b ∧ idx a = idx b := by
      by_contra h; push Not at h; exact hnotInj fun a b hab ↦ by_contra fun hne ↦ h a b hne hab
    rcases hnotInj' with ⟨a, b, hab, hidx_ab⟩
    by_cases haD : idx a ∈ D
    · have hbD : idx b ∈ D := hidx_ab ▸ haD
      have hsub2 : {a, b} ⊆ Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> simp [haD, hbD]
      have hcard2 : 2 ≤ (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card := by
        simpa [hab] using Finset.card_le_card hsub2
      have hcard3 : 3 ≤ (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card := by
        rcases hodd with ⟨k, hk⟩; omega
      have hdiff_ne :
          ((Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)) \ {a, b}).Nonempty := by
        rw [← Finset.card_pos]
        have hle := Finset.card_sdiff_add_card_eq_card hsub2
        have hab_card : ({a, b} : Finset (Fin m)).card = 2 := Finset.card_pair hab
        omega
      rcases hdiff_ne with ⟨c, hc⟩
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      refine Finset.mem_biUnion.mpr ⟨(a, b, c), ?_, ?_⟩
      · simp [triples, hab, Ne.symm hc.2.1, Ne.symm hc.2.2]
      · simp [hidx_ab, hc.1]
    · have hpos : 0 < (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card :=
        Odd.pos hodd
      rcases Finset.card_pos.mp hpos with ⟨c, hc⟩
      have hcD : idx c ∈ D := (Finset.mem_filter.mp hc).2
      have hca : c ≠ a := fun h ↦ haD (h ▸ hcD)
      have hcb : c ≠ b := fun h ↦ haD (hidx_ab ▸ h ▸ hcD)
      refine Finset.mem_biUnion.mpr ⟨(a, b, c), ?_, ?_⟩
      · simp [triples, hab, Ne.symm hca, Ne.symm hcb]
      · simp [hidx_ab, hcD]
  have htriple_bound :
      ∀ tr ∈ triples,
        (∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter
            (fun idx ↦ idx tr.1 = idx tr.2.1 ∧ idx tr.2.2 ∈ D),
          ∏ r : Fin m, (W (idx r) : ℝ)) ≤
        (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
          (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) *
        (WD * WV ^ (m - 1)) := by
    intro tr htr
    rcases Finset.mem_filter.mp htr with ⟨_, hab, hac, hbc⟩
    let S_tr := (Finset.univ : Finset (Fin m → Fin N)).filter
      fun idx ↦ idx tr.1 = idx tr.2.1 ∧ idx tr.2.2 ∈ D
    let restIdx : Finset (Fin m) := Finset.univ \ {tr.1, tr.2.1, tr.2.2}
    have hrest_card : restIdx.card = m - 3 := by
      have hsub : ({tr.1, tr.2.1, tr.2.2} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have h3 : ({tr.1, tr.2.1, tr.2.2} : Finset (Fin m)).card = 3 := by
        simp [hab, hac, hbc]
      have hcard_eq := Finset.card_sdiff_add_card_eq_card hsub
      rw [h3, Finset.card_univ, Fintype.card_fin] at hcard_eq
      exact Nat.eq_sub_of_add_eq hcard_eq
    have hsum_eq :
        (∑ idx ∈ S_tr, ∏ r : Fin m, (W (idx r) : ℝ)) =
          (∑ i : Fin N, (W i : ℝ) ^ 2) * (WD * WV ^ (m - 3)) := by
      let Φ : (Fin N × D × (restIdx → Fin N)) → (Fin m → Fin N) := fun ⟨i, cVal, g⟩ r ↦
        if hr1 : r = tr.1 then i
        else if hr2 : r = tr.2.1 then i
        else if hr3 : r = tr.2.2 then cVal.1
        else g ⟨r, by simp [restIdx, hr1, hr2, hr3]⟩
      have hΦ_mem : ∀ z, Φ z ∈ S_tr := by
        rintro ⟨i, cVal, g⟩
        simp [S_tr, Φ, Ne.symm hac, Ne.symm hbc, cVal.2]
      have hΦ_inj : Function.Injective Φ := by
        rintro ⟨i₁, c₁, g₁⟩ ⟨i₂, c₂, g₂⟩ heq
        have hi : i₁ = i₂ := by simpa [Φ] using congrFun heq tr.1
        have hc : c₁ = c₂ :=
          Subtype.ext (by simpa [Φ, Ne.symm hac, Ne.symm hbc] using congrFun heq tr.2.2)
        have hg : g₁ = g₂ := by
          ext ⟨r, hr⟩
          simp only [restIdx, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hr
          have h := congrFun heq r
          simp only [Φ, hr.1, hr.2.1, hr.2.2, ↓reduceDIte] at h
          exact congrArg Fin.val h
        rw [hi, hc, hg]
      have hΦ_surj : ∀ idx ∈ S_tr, ∃ z, Φ z = idx := by
        intro idx hidx
        rcases Finset.mem_filter.mp hidx with ⟨_, h12, h3⟩
        refine ⟨(idx tr.1, ⟨idx tr.2.2, h3⟩, fun r ↦ idx r.1), ?_⟩
        ext r
        by_cases hr1 : r = tr.1
        · simp [Φ, hr1]
        · by_cases hr2 : r = tr.2.1
          · simp [Φ, Ne.symm hab, hr2, h12]
          · by_cases hr3 : r = tr.2.2
            · simp [Φ, Ne.symm hac, Ne.symm hbc, hr3]
            · simp [Φ, hr1, hr2, hr3]
      have hS_tr_eq : S_tr = Finset.univ.image Φ := by
        ext idx; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨hΦ_surj idx, fun ⟨z, hz⟩ ↦ hz ▸ hΦ_mem z⟩
      have hprod_Φ :
          ∀ z : Fin N × D × (restIdx → Fin N),
            (∏ r : Fin m, (W (Φ z r) : ℝ)) =
              (W z.1 : ℝ) ^ 2 * ((W z.2.1.1 : ℝ) * ∏ r : restIdx, (W (z.2.2 r) : ℝ)) := by
        rintro ⟨i, cVal, g⟩
        have hpart : (Finset.univ : Finset (Fin m)) =
            insert tr.1 (insert tr.2.1 (insert tr.2.2 restIdx)) := by
          ext r; simp [restIdx]; tauto
        rw [hpart, Finset.prod_insert (by simp [hab, hac, restIdx]),
          Finset.prod_insert (by simp [hbc, restIdx]),
          Finset.prod_insert (by simp [restIdx])]
        have hrest_prod :
            (∏ r ∈ restIdx, (W (Φ (i, cVal, g) r) : ℝ)) = ∏ r : restIdx, (W (g r) : ℝ) := by
          rw [← Finset.prod_attach restIdx]
          refine Finset.prod_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
          simp only [restIdx, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hr
          simp [Φ, hr.1, hr.2.1, hr.2.2]
        simp [Φ, Ne.symm hac, Ne.symm hbc, hrest_prod]
        ring
      calc
        ∑ idx ∈ S_tr, ∏ r : Fin m, (W (idx r) : ℝ)
          = ∑ idx ∈ Finset.univ.image Φ, ∏ r : Fin m, (W (idx r) : ℝ) := by rw [hS_tr_eq]
        _ = ∑ z : Fin N × D × (restIdx → Fin N), ∏ r : Fin m, (W (Φ z r) : ℝ) :=
            Finset.sum_image fun a _ b _ h ↦ hΦ_inj h
        _ = ∑ z : Fin N × D × (restIdx → Fin N),
              (W z.1 : ℝ) ^ 2 * ((W z.2.1.1 : ℝ) * ∏ r : restIdx, (W (z.2.2 r) : ℝ)) := by
            simp_rw [hprod_Φ]
        _ = (∑ i : Fin N, (W i : ℝ) ^ 2) * (WD * WV ^ (m - 3)) := by
            rw [Fintype.sum_prod_type]
            have houter :
                ∀ i : Fin N,
                  (∑ y : D × (restIdx → Fin N),
                    (W i : ℝ) ^ 2 * ((W y.1.1 : ℝ) * ∏ r : restIdx, (W (y.2 r) : ℝ))) =
                  (W i : ℝ) ^ 2 *
                    ∑ y : D × (restIdx → Fin N),
                      (W y.1.1 : ℝ) * ∏ r : restIdx, (W (y.2 r) : ℝ) := fun i ↦ by
              rw [Finset.mul_sum]
            simp_rw [houter, ← Finset.sum_mul]
            congr 1
            rw [Fintype.sum_prod_type]
            have hinner :
                ∀ c : D,
                  (∑ g : restIdx → Fin N,
                    (W c.1 : ℝ) * ∏ r : restIdx, (W (g r) : ℝ)) =
                  (W c.1 : ℝ) * ∑ g : restIdx → Fin N, ∏ r : restIdx, (W (g r) : ℝ) := fun c ↦ by
              rw [Finset.mul_sum]
            simp_rw [hinner, ← Finset.sum_mul]
            congr 1
            · dsimp only [WD]
              rw [weightSum_def]
              exact Finset.sum_coe_sort D (fun i ↦ (W i : ℝ))
            · have hprod_eq :
                  (∑ x : restIdx → Fin N, ∏ r : restIdx, (W (x r) : ℝ)) =
                    ∏ _r : restIdx, ∑ i : Fin N, (W i : ℝ) := by
                simpa using (Fintype.prod_sum (fun (_r : restIdx) (i : Fin N) ↦ (W i : ℝ))).symm
              rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hrest_card]
              dsimp only [WV]
              rw [weightSum_def]
    have hsq_sum :
        (∑ i : Fin N, (W i : ℝ) ^ 2) =
          (∑ i ∈ Dᶜ, (W i : ℝ) ^ 2) + (∑ i ∈ D, (W i : ℝ) ^ 2) := by
      rw [add_comm]; exact (Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ) ^ 2)).symm
    have hsq_Dc :
        (∑ i ∈ Dᶜ, (W i : ℝ) ^ 2) ≤ 2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) * WV ^ 2 := by
      have h1 : (∑ i ∈ Dᶜ, (W i : ℝ) ^ 2) ≤ wMax W * WDc := by
        dsimp only [WDc]
        rw [weightSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right (le_wMax W i) (unitInterval.nonneg (W i))
      have h2 : WDc ≤ WV := by
        dsimp only [WDc, WV]
        rw [weightSum_def, weightSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Dᶜ)
          fun i _ _ ↦ unitInterval.nonneg (W i)
      have h3 : wMax W ≤ 2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) * WV := by
        have hN_half : ((N : ℝ) / 2) * wMin W ≤ WV :=
          (mul_le_mul_of_nonneg_right (by linarith) hwMin.le).trans hWV_ge
        calc
          wMax W = (2 * ((1 / (N : ℝ)) * (wMax W / wMin W))) * (((N : ℝ) / 2) * wMin W) := by
              field_simp [hN_pos.ne', hwMin.ne']
          _ ≤ (2 * ((1 / (N : ℝ)) * (wMax W / wMin W))) * WV :=
              mul_le_mul_of_nonneg_left hN_half (by positivity)
      calc
        (∑ i ∈ Dᶜ, (W i : ℝ) ^ 2) ≤ wMax W * WDc := h1
        _ ≤ (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) * WV) * WV :=
            mul_le_mul h3 h2 (weightSum_nonneg W Dᶜ) (by positivity)
        _ = 2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) * WV ^ 2 := by ring
    have hsq_D :
        (∑ i ∈ D, (W i : ℝ) ^ 2) =
          ((∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) * WV ^ 2 :=
      (div_mul_cancel₀ _ (pow_ne_zero 2 hWV_pos.ne')).symm
    have hm3 : 3 ≤ m := by
      have : triples.Nonempty := ⟨tr, htr⟩
      rcases Finset.mem_filter.mp htr with ⟨_, h1, h2, h3⟩
      have hcard3 : ({tr.1, tr.2.1, tr.2.2} : Finset (Fin m)).card = 3 := by simp [h1, h2, h3]
      have hle := Finset.card_le_univ ({tr.1, tr.2.1, tr.2.2} : Finset (Fin m))
      rw [hcard3, Fintype.card_fin] at hle; exact hle
    have hWV_pow2 : WV ^ 2 * (WD * WV ^ (m - 3)) = WD * WV ^ (m - 1) := by
      have hexp : 2 + (m - 3) = m - 1 := by omega
      calc
        WV ^ 2 * (WD * WV ^ (m - 3)) = WD * (WV ^ 2 * WV ^ (m - 3)) := by ring
        _ = WD * WV ^ (2 + (m - 3)) := by rw [← pow_add]
        _ = WD * WV ^ (m - 1) := by rw [hexp]
    rw [hsum_eq, hsq_sum]
    calc
      ((∑ i ∈ Dᶜ, (W i : ℝ) ^ 2) + (∑ i ∈ D, (W i : ℝ) ^ 2)) * (WD * WV ^ (m - 3))
        ≤ ((2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
            (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) * WV ^ 2) * (WD * WV ^ (m - 3)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsq_Dc, hsq_D]) (by positivity)
      _ = (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
            (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) * (WD * WV ^ (m - 1)) := by
          rw [mul_assoc, hWV_pow2]
  have htriples_card : (triples.card : ℝ) ≤ (m : ℝ) ^ 3 := by
    have hsub : triples ⊆
        (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) ×ˢ
          (Finset.univ : Finset (Fin m)) := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    have hcast : (triples.card : ℝ) ≤ ((m * (m * m) : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hcast; linarith only [hcast]
  have hbiUnion_le :
      (∑ idx ∈ triples.biUnion (fun tr ↦ (Finset.univ : Finset (Fin m → Fin N)).filter
          (fun idx ↦ idx tr.1 = idx tr.2.1 ∧ idx tr.2.2 ∈ D)),
        ∏ r : Fin m, (W (idx r) : ℝ)) ≤
      ∑ tr ∈ triples,
        ∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter
          (fun idx ↦ idx tr.1 = idx tr.2.1 ∧ idx tr.2.2 ∈ D),
          ∏ r : Fin m, (W (idx r) : ℝ) := by
    classical
    induction triples using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      let f_a := (Finset.univ : Finset (Fin m → Fin N)).filter
        (fun idx ↦ idx a.1 = idx a.2.1 ∧ idx a.2.2 ∈ D)
      let f_s := s.biUnion (fun tr ↦ (Finset.univ : Finset (Fin m → Fin N)).filter
        (fun idx ↦ idx tr.1 = idx tr.2.1 ∧ idx tr.2.2 ∈ D))
      have hunion :
          (∑ idx ∈ f_a ∪ f_s, ∏ r : Fin m, (W (idx r) : ℝ)) ≤
            (∑ idx ∈ f_a, ∏ r : Fin m, (W (idx r) : ℝ)) +
              (∑ idx ∈ f_s, ∏ r : Fin m, (W (idx r) : ℝ)) := by
        rw [← Finset.union_sdiff_self_eq_union,
          Finset.sum_union Finset.disjoint_sdiff]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ unitInterval.nonneg _)
      exact hunion.trans (add_le_add le_rfl ih)
  have hbad_sum :
      (∑ idx ∈ badSet, ∏ r : Fin m, (W (idx r) : ℝ)) ≤
        (m : ℝ) ^ 3 *
          (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
            (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) *
          (WD * WV ^ (m - 1)) := by
    let coef : ℝ :=
      (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
        (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) * (WD * WV ^ (m - 1))
    calc
      (∑ idx ∈ badSet, ∏ r : Fin m, (W (idx r) : ℝ))
        ≤ ∑ idx ∈ triples.biUnion (fun tr ↦ (Finset.univ : Finset (Fin m → Fin N)).filter
              (fun idx ↦ idx tr.1 = idx tr.2.1 ∧ idx tr.2.2 ∈ D)),
            ∏ r : Fin m, (W (idx r) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbad_sub
            fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ unitInterval.nonneg _
      _ ≤ ∑ tr ∈ triples,
            ∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter
              (fun idx ↦ idx tr.1 = idx tr.2.1 ∧ idx tr.2.2 ∈ D),
              ∏ r : Fin m, (W (idx r) : ℝ) := hbiUnion_le
      _ ≤ ∑ _tr ∈ triples, coef := Finset.sum_le_sum htriple_bound
      _ = (triples.card : ℝ) * coef := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 3 * coef := mul_le_mul_of_nonneg_right htriples_card (by positivity)
      _ = (m : ℝ) ^ 3 *
            (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
              (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) *
            (WD * WV ^ (m - 1)) := by dsimp only [coef]; ring
  have hideal_ge_WDWV :
      WD * WV ^ (m - 1) ≤ (m.factorial : ℝ) * ((2 : ℝ) ^ (m - 1) * idealOddCutWeightSum m W D) := by
    have hmem1 : 1 ∈ Finset.Icc 1 (halfIndex m) := by
      rw [Finset.mem_Icc, halfIndex_eq_add_one_div_two]; omega
    have hterm1_le :
        (m : ℝ) * WD * WDc ^ (m - 1) ≤ (m.factorial : ℝ) * idealOddCutWeightSum m W D := by
      rw [idealOddCutWeightSum_def, ← mul_assoc,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'), one_mul,
        ← Finset.add_sum_erase _ _ hmem1]
      have h1 : (m.choose (2 * 1 - 1) : ℝ) * WDc ^ (m - (2 * 1 - 1)) * WD ^ (2 * 1 - 1) =
          (m : ℝ) * WD * WDc ^ (m - 1) := by
        change (m.choose 1 : ℝ) * WDc ^ (m - 1) * WD ^ 1 = _
        rw [Nat.choose_one_right, pow_one]; ring
      have hrest_nn : 0 ≤ ∑ j ∈ (Finset.Icc 1 (halfIndex m)).erase 1,
          (m.choose (2 * j - 1) : ℝ) * WDc ^ (m - (2 * j - 1)) * WD ^ (2 * j - 1) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (weightSum_nonneg W Dᶜ) _))
          (pow_nonneg hWD_pos.le _)
      linarith
    have hWDc_ge : (1 / 2 : ℝ) * WV ≤ WDc := by
      have hsum_eq : WDc + WD = WV := by
        dsimp only [WD, WDc, WV]; rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
        exact Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ))
      have hWD_le : WD ≤ (1 / 2 : ℝ) * WV := hWD_half
      linarith
    have hpow_ge : ((1 / 2 : ℝ) * WV) ^ (m - 1) ≤ WDc ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) hWDc_ge (m - 1)
    rw [mul_pow, one_div_pow, one_div] at hpow_ge
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h1 : WD * WV ^ (m - 1) ≤ (2 : ℝ) ^ (m - 1) * ((m : ℝ) * WD * WDc ^ (m - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_ge
        (mul_nonneg (zero_le_one.trans hm_ge1) hWD_pos.le)
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
      have hcancel : (2 : ℝ) ^ (m - 1) * ((m : ℝ) * WD * (((2 : ℝ) ^ (m - 1))⁻¹ * WV ^ (m - 1))) =
          (m : ℝ) * WD * WV ^ (m - 1) := by field_simp [h2m_pos.ne']
      nlinarith [mul_nonneg hWD_pos.le (pow_nonneg hWV_pos.le (m - 1)),
        mul_le_mul_of_nonneg_right hm_ge1 (mul_nonneg hWD_pos.le (pow_nonneg hWV_pos.le (m - 1)))]
    calc
      WD * WV ^ (m - 1) ≤ (2 : ℝ) ^ (m - 1) * ((m : ℝ) * WD * WDc ^ (m - 1)) := h1
      _ ≤ (2 : ℝ) ^ (m - 1) * ((m.factorial : ℝ) * idealOddCutWeightSum m W D) :=
          mul_le_mul_of_nonneg_left hterm1_le (pow_nonneg zero_le_two (m - 1))
      _ = (m.factorial : ℝ) * ((2 : ℝ) ^ (m - 1) * idealOddCutWeightSum m W D) := by ring
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [hPodd_sum, hPinj_eq] at hsplit_Podd
  have hdiff_le :
      (m.factorial : ℝ) * (idealOddCutWeightSum m W D -
        nullExpectedOddCut (rankOneProb (m := m) W) D) ≤
      (m.factorial : ℝ) * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1) *
        (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
          (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) *
        idealOddCutWeightSum m W D) := by
    calc
      (m.factorial : ℝ) * (idealOddCutWeightSum m W D -
          nullExpectedOddCut (rankOneProb (m := m) W) D)
        = ∑ idx ∈ badSet, ∏ r : Fin m, (W (idx r) : ℝ) := by linarith only [hsplit_Podd]
      _ ≤ (m : ℝ) ^ 3 *
            (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
              (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) *
            (WD * WV ^ (m - 1)) := hbad_sum
      _ ≤ (m : ℝ) ^ 3 *
            (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
              (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) *
            ((m.factorial : ℝ) * ((2 : ℝ) ^ (m - 1) * idealOddCutWeightSum m W D)) :=
          mul_le_mul_of_nonneg_left hideal_ge_WDWV (by positivity)
      _ = (m.factorial : ℝ) * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1) *
            (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) +
              (∑ i ∈ D, (W i : ℝ) ^ 2) / WV ^ 2) *
            idealOddCutWeightSum m W D) := by ring
  have hdiv := le_of_mul_le_mul_left hdiff_le hfact_pos
  linarith

/-- Lower bound on the diagonal excess $W_D^m / m! - \mathbb{E}_0[A_D]$ in terms of the squared
weight ratio $\sum_{i \in D} W_i^2 / W_D^2$. -/
lemma one_add_sum_sq_div_mul_nullExpectedEdges_le {m N : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {D : Finset (Fin N)} (hWD : 0 < weightSum W D) :
    (1 + (∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W D) ^ 2) *
        nullExpectedEdges (rankOneProb (m := m) W) D ≤
      (weightSum W D) ^ m / (m.factorial : ℝ) := by
  classical
  let f0 : Fin m := ⟨0, by omega⟩
  let f1 : Fin m := ⟨1, by omega⟩
  have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  let rest : Finset (Fin m) := Finset.univ \ {f0, f1}
  have hrest_card : rest.card = m - 2 := by
    have hsub : ({f0, f1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have h2 : ({f0, f1} : Finset (Fin m)).card = 2 := Finset.card_pair hf01
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hsub
    rw [h2, Finset.card_univ, Fintype.card_fin] at hcard_eq
    exact Nat.eq_sub_of_add_eq hcard_eq
  let Ψ : (D × (rest → D)) → (Fin m → Fin N) := fun ⟨i0, g⟩ r ↦
    if hr0 : r = f0 then i0.1
    else if hr1 : r = f1 then i0.1
    else (g ⟨r, by simp [rest, hr0, hr1]⟩).1
  have hΨ_noninj :
      ∀ z : D × (rest → D),
        Ψ z ∈ (Fintype.piFinset fun _ : Fin m ↦ D).filter (fun idx ↦ ¬Function.Injective idx) := by
    rintro ⟨i0, g⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun r ↦ ?_, fun hinj ↦ hf01 (hinj ?_)⟩
    · dsimp only [Ψ]
      split_ifs
      · exact i0.2
      · exact i0.2
      · exact (g _).2
    · simp [Ψ]
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨i₁, g₁⟩ ⟨i₂, g₂⟩ heq
    have hi : i₁ = i₂ := Subtype.ext (by simpa [Ψ] using congrFun heq f0)
    have hg : g₁ = g₂ := by
      ext ⟨r, hr⟩
      simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hr
      have h := congrFun heq r
      simp only [Ψ, hr.1, hr.2, ↓reduceDIte] at h
      exact congrArg Fin.val h
    rw [hi, hg]
  have hnoninj_ge :
      (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ (m - 2) ≤
        nonInjectiveWeightSum m W D := by
    rw [nonInjectiveWeightSum_def]
    calc
      (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ (m - 2)
        = ∑ z : D × (rest → D), ∏ r : Fin m, (W (Ψ z r) : ℝ) := by
            have hprod :
                ∀ z : D × (rest → D),
                  (∏ r : Fin m, (W (Ψ z r) : ℝ)) =
                    (W z.1.1 : ℝ) ^ 2 * ∏ r : rest, (W (z.2 r).1 : ℝ) := by
              rintro ⟨i0, g⟩
              have hpart : (Finset.univ : Finset (Fin m)) = insert f0 (insert f1 rest) := by
                ext r; simp [rest]; tauto
              rw [hpart, Finset.prod_insert (by simp [hf01, rest]),
                Finset.prod_insert (by simp [rest])]
              have hrest_prod :
                  (∏ r ∈ rest, (W (Ψ (i0, g) r) : ℝ)) = ∏ r : rest, (W (g r).1 : ℝ) := by
                rw [← Finset.prod_attach rest]
                refine Finset.prod_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
                simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, not_or] at hr
                simp [Ψ, hr.1, hr.2]
              simp [Ψ, Ne.symm hf01, hrest_prod]
              ring
            simp_rw [hprod]
            rw [Fintype.sum_prod_type]
            have houter :
                ∀ i0 : D,
                  (∑ g : rest → D, (W i0.1 : ℝ) ^ 2 * ∏ r : rest, (W (g r).1 : ℝ)) =
                    (W i0.1 : ℝ) ^ 2 * ∑ g : rest → D, ∏ r : rest, (W (g r).1 : ℝ) := fun i0 ↦ by
              rw [Finset.mul_sum]
            simp_rw [houter, ← Finset.sum_mul]
            congr 1
            · exact (Finset.sum_coe_sort D fun i ↦ (W i : ℝ) ^ 2).symm
            · have hprod_eq :
                  (∑ g : rest → D, ∏ r : rest, (W (g r).1 : ℝ)) =
                    ∏ _r : rest, ∑ i : D, (W i.1 : ℝ) := by
                simpa using (Fintype.prod_sum (fun (_r : rest) (i : D) ↦ (W i.1 : ℝ))).symm
              rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hrest_card,
                weightSum_def, Finset.sum_coe_sort D (fun i ↦ (W i : ℝ))]
      _ = ∑ idx ∈ Finset.univ.image Ψ, ∏ r : Fin m, (W (idx r) : ℝ) :=
            (Finset.sum_image (f := fun idx : Fin m → Fin N ↦ ∏ r : Fin m, (W (idx r) : ℝ))
              (fun a _ b _ h ↦ hΨ_inj h)).symm
      _ ≤ ∑ idx ∈ (Fintype.piFinset fun _ : Fin m ↦ D).filter (fun idx ↦ ¬Function.Injective idx),
            ∏ r : Fin m, (W (idx r) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr fun z _ ↦ hΨ_noninj z)
              fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ unitInterval.nonneg _
  have hdecomp := weightSum_pow_eq_factorial_mul_nullExpectedEdges_add m W D
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp_le :
      nullExpectedEdges (rankOneProb (m := m) W) D ≤ (weightSum W D) ^ m / (m.factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos, mul_comm]; linarith [nonInjectiveWeightSum_nonneg m W D]
  have hWD_pow : (weightSum W D) ^ m = (weightSum W D) ^ 2 * (weightSum W D) ^ (m - 2) := by
    rw [← pow_add]; congr 1; omega
  have hratio_mul :
      ((∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W D) ^ 2) * (weightSum W D) ^ m =
        (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ (m - 2) := by
    rw [hWD_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hWD.ne')]
  have hstep :
      ((∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W D) ^ 2) *
          nullExpectedEdges (rankOneProb (m := m) W) D ≤
        nonInjectiveWeightSum m W D / (m.factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    calc
      ((∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W D) ^ 2) *
            nullExpectedEdges (rankOneProb (m := m) W) D * (m.factorial : ℝ)
        ≤ ((∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W D) ^ 2) *
            ((weightSum W D) ^ m / (m.factorial : ℝ)) * (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hfact_pos.le
      _ = ((∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W D) ^ 2) * (weightSum W D) ^ m := by
          rw [mul_assoc, div_mul_cancel₀ _ hfact_pos.ne']
      _ = (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ (m - 2) := hratio_mul
      _ ≤ nonInjectiveWeightSum m W D := hnoninj_ge
  have hdiv_decomp :
      nullExpectedEdges (rankOneProb (m := m) W) D +
        nonInjectiveWeightSum m W D / (m.factorial : ℝ) =
      (weightSum W D) ^ m / (m.factorial : ℝ) := by
    rw [eq_div_iff hfact_pos.ne', add_mul, div_mul_cancel₀ _ hfact_pos.ne']; linarith
  linarith [show (1 + (∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W D) ^ 2) *
      nullExpectedEdges (rankOneProb (m := m) W) D =
    nullExpectedEdges (rankOneProb (m := m) W) D +
      ((∑ i ∈ D, (W i : ℝ) ^ 2) / (weightSum W D) ^ 2) *
        nullExpectedEdges (rankOneProb (m := m) W) D by ring]

end AdaptiveNullCutBias

end Papers.arxiv_2104_04047
