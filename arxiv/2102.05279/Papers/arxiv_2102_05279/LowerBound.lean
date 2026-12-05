module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.LowerBoundDrift

/-!
# Total-Variation Lower Bound Before the Cutoff Time

This module formalizes the pre-cutoff total-variation lower bound (`\thlabel{lowerbound}`) from
Section 5.2 of Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on
complete multipartite graphs in the high temperature regime* (`arXiv:2102.05279`), proving in the
high-temperature regime $\beta < \beta_{\mathrm{cr}}$ (`0 < upsilon p β`) that
$1 - C e^{-2 \gamma \upsilon} \le d_n(\lfloor t_n - \gamma n \rfloor)$ eventually in $n$,
$\lim_{\gamma \to \infty} \liminf_{n \to \infty} d_n(\lfloor t_n - \gamma n \rfloor) = 1$, and
$d_n(\lfloor (1 - \varepsilon) t_n \rfloor) \to 1$.

## Main declarations

- `eventually_glauberMaxTvDist_sub_ge`
- `eventually_one_sub_le_glauberMaxTvDist_sub`
- `tendsto_liminf_glauberMaxTvDist_sub`
- `tendsto_glauberMaxTvDist_one_sub_mul`

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- `\thlabel{lowerbound}`: `eventually_glauberMaxTvDist_sub_ge`,
  `eventually_one_sub_le_glauberMaxTvDist_sub`, `tendsto_liminf_glauberMaxTvDist_sub`,
  `tendsto_glauberMaxTvDist_one_sub_mul`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### Pre-cutoff lower bound (`\thlabel{lowerbound}`) -/

section LowerBound

private lemma sum_perronLeftVec_mul_partProp_pos {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) : 0 < ∑ i : Fin m, perronLeftVec p i * p i := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos (fun i _ ↦ mul_pos (perronLeftVec_pos hp i) (hp i)) Finset.univ_nonempty

private lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have h4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set u : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hu4 : (n : ℝ) = u ^ 4 := by
      dsimp only [u]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hn_pos.le]
    have hlog : Real.log (n : ℝ) ≤ 4 * u := by
      rw [hu4, Real.log_pow, Nat.cast_ofNat]
      have hle := Real.log_le_sub_one_of_pos hu_pos
      linarith
    have hsq : Real.sqrt (n : ℝ) = u ^ 2 := by
      dsimp only [u]
      exact (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    rw [hsq, div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu_pos]
    calc Real.log (n : ℝ) * u ≤ (4 * u) * u := mul_le_mul_of_nonneg_right hlog hu_pos.le
      _ = 4 * u ^ 2 := by ring

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_log_div_sqrt_atTop ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      nlinarith [Real.sq_sqrt (zero_le_one.trans hn1), Real.sqrt_nonneg (n : ℝ)]
    exact div_le_div_of_nonneg_left (Real.log_nonneg hn1) (Real.sqrt_pos.mpr (by linarith)) hsq

private lemma eventually_pow_perronEigenvalue_sub_ge {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (γ * upsilon p β) / (2 * Real.sqrt (n : ℝ)) ≤
        perronEigenvalue (partProp (canonicalSizes p n)) n β ^
          ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊ := by
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  have hamin_pos : 0 < perronLeftMin hm p := perronLeftMin_pos hm hp
  set υ : ℝ := upsilon p β
  set C₁ : ℝ := β * (m : ℝ) / perronLeftMin hm p
  set C₂ : ℝ := 2 * (C₁ + 2 * υ ^ 2) / υ
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have htend_υ : Tendsto (fun n : ℕ ↦ upsilon (partProp (canonicalSizes p n)) β) atTop (𝓝 υ) :=
    tendsto_upsilon hp (fun i ↦ tendsto_partProp_canonicalSizes hp_nn hp_sum i) β
  have hev_υ_lo : ∀ᶠ n : ℕ in atTop, υ / 2 ≤ upsilon (partProp (canonicalSizes p n)) β :=
    htend_υ.eventually (Ici_mem_nhds (half_lt_self hυ))
  have hev_υ_hi : ∀ᶠ n : ℕ in atTop, upsilon (partProp (canonicalSizes p n)) β ≤ 2 * υ :=
    htend_υ.eventually (Iic_mem_nhds (by linarith))
  have hev_n_υ : ∀ᶠ n : ℕ in atTop, 4 * υ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * υ)
  have hev_cut : ∀ᶠ n : ℕ in atTop, γ * (2 * υ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (γ * (2 * υ))
  have hev_err : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ) / 2) * (C₂ / (n : ℝ)) ≤ Real.log 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ (C₂ / 2) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C₂ / 2)).mul tendsto_log_div_self_atTop
    filter_upwards [hlim.eventually (Iic_mem_nhds (Real.log_pos one_lt_two))] with n hn
    convert hn using 1
    ring
  filter_upwards [eventually_ge_atTop 2, eventually_canonicalSizes_pos hp hp_sum, hev_υ_lo,
    hev_υ_hi, hev_n_υ, hev_cut, hev_err]
    with n hn2 hcan_pos hυ_lo hυ_hi hn_υ hcut herr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set pn : Fin m → ℝ := partProp (canonicalSizes p n)
  have hpn_pos : ∀ i, 0 < pn i := fun i ↦ partProp_pos (hcan_pos i)
  set υn : ℝ := upsilon pn β
  have hυn_pos : 0 < υn := lt_of_lt_of_le (half_pos hυ) hυ_lo
  have hdiff_nυ : (n : ℝ) - υn ≥ (n : ℝ) / 2 := by linarith
  have hnυ_pos : 0 < (n : ℝ) - υn := by linarith
  have hg_eq : perronEigenvalue pn n β = 1 - υn / (n : ℝ) :=
    perronEigenvalue_eq_one_sub_upsilon_div pn n β
  have hg_pos : 0 < perronEigenvalue pn n β := by
    rw [hg_eq, sub_pos, div_lt_one hn_pos]
    linarith
  have hg_exp : Real.exp (-υn / ((n : ℝ) - υn)) ≤ perronEigenvalue pn n β := by
    have h1 := Real.add_one_le_exp (υn / ((n : ℝ) - υn))
    have hinv_eq : (perronEigenvalue pn n β)⁻¹ = υn / ((n : ℝ) - υn) + 1 := by
      rw [hg_eq]
      field_simp [hn_pos.ne', hnυ_pos.ne']
      ring
    rw [← hinv_eq] at h1
    have h2 := inv_anti₀ (inv_pos.mpr hg_pos) h1
    rwa [inv_inv, ← Real.exp_neg, ← neg_div] at h2
  set T : ℕ := ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊
  have hT_le : (T : ℝ) ≤ (Real.log (n : ℝ) / 2 - γ * υ) * ((n : ℝ) / υ) := by
    have hnonneg : 0 ≤ cutoffTime p β n - γ * (n : ℝ) := by
      rw [cutoffTime_def]
      have : γ * (2 * υ) ≤ Real.log (n : ℝ) := hcut
      have hdiv : γ ≤ Real.log (n : ℝ) / (2 * υ) := (le_div_iff₀ (by positivity)).mpr this
      have hmul := mul_le_mul_of_nonneg_right hdiv hn_pos.le
      refine sub_nonneg.mpr ?_
      calc γ * (n : ℝ) ≤ (Real.log (n : ℝ) / (2 * υ)) * (n : ℝ) := hmul
        _ = (1 / (2 * υ)) * (n : ℝ) * Real.log (n : ℝ) := by ring
    refine (Nat.floor_le hnonneg).trans_eq ?_
    rw [cutoffTime_def]
    dsimp only [υ] at hυ ⊢
    field_simp [hυ.ne']
  have hlog_sub_nn : 0 ≤ Real.log (n : ℝ) / 2 - γ * υ := by linarith
  have hυ_diff : |υn - υ| ≤ C₁ / (n : ℝ) := by
    have hdiff_p : ∀ i, |pn i - p i| ≤ (m : ℝ) / (n : ℝ) :=
      abs_partProp_canonicalSizes_sub_le hp_nn hp_sum (by omega)
    have hinv_le := abs_invBetaCr_sub_le hm hp hpn_pos (by positivity) hdiff_p
    rw [show υn - υ = -β * (invBetaCr pn - invBetaCr p) by
        dsimp only [υn, υ]; rw [upsilon_def, upsilon_def]; ring,
      abs_mul, abs_neg, abs_of_nonneg hβ]
    calc β * |invBetaCr pn - invBetaCr p|
        ≤ β * (((m : ℝ) / (n : ℝ)) / perronLeftMin hm p) := mul_le_mul_of_nonneg_left hinv_le hβ
      _ = C₁ / (n : ℝ) := by dsimp only [C₁]; ring
  have hratio_le : (n : ℝ) * υn / (υ * ((n : ℝ) - υn)) ≤ 1 + C₂ / (n : ℝ) := by
    have hsub : (n : ℝ) * υn / (υ * ((n : ℝ) - υn)) - 1 =
        ((n : ℝ) * (υn - υ) + υ * υn) / (υ * ((n : ℝ) - υn)) := by
      field_simp [hυ.ne', hnυ_pos.ne']
      ring
    have hnum_le : (n : ℝ) * (υn - υ) + υ * υn ≤ C₁ + 2 * υ ^ 2 := by
      have h1 : (n : ℝ) * (υn - υ) ≤ C₁ := by
        calc (n : ℝ) * (υn - υ) ≤ (n : ℝ) * |υn - υ| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hn_pos.le
          _ ≤ (n : ℝ) * (C₁ / (n : ℝ)) := mul_le_mul_of_nonneg_left hυ_diff hn_pos.le
          _ = C₁ := mul_div_cancel₀ C₁ hn_pos.ne'
      have h2 : υ * υn ≤ 2 * υ ^ 2 := by nlinarith
      linarith
    have hden_ge : υ * ((n : ℝ) / 2) ≤ υ * ((n : ℝ) - υn) :=
      mul_le_mul_of_nonneg_left hdiff_nυ hυ.le
    have hdiv_le : ((n : ℝ) * (υn - υ) + υ * υn) / (υ * ((n : ℝ) - υn)) ≤ C₂ / (n : ℝ) := by
      calc ((n : ℝ) * (υn - υ) + υ * υn) / (υ * ((n : ℝ) - υn))
          ≤ (C₁ + 2 * υ ^ 2) / (υ * ((n : ℝ) - υn)) :=
            div_le_div_of_nonneg_right hnum_le (mul_pos hυ hnυ_pos).le
        _ ≤ (C₁ + 2 * υ ^ 2) / (υ * ((n : ℝ) / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = C₂ / (n : ℝ) := by dsimp only [C₂]; ring
    linarith
  have hexp_arg : (T : ℝ) * υn / ((n : ℝ) - υn) ≤ Real.log (n : ℝ) / 2 - γ * υ + Real.log 2 := by
    calc (T : ℝ) * υn / ((n : ℝ) - υn)
        ≤ ((Real.log (n : ℝ) / 2 - γ * υ) * ((n : ℝ) / υ)) * (υn / ((n : ℝ) - υn)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hT_le (div_nonneg hυn_pos.le hnυ_pos.le)
      _ = (Real.log (n : ℝ) / 2 - γ * υ) * ((n : ℝ) * υn / (υ * ((n : ℝ) - υn))) := by
          field_simp [hυ.ne', hnυ_pos.ne']
      _ ≤ (Real.log (n : ℝ) / 2 - γ * υ) * (1 + C₂ / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_le hlog_sub_nn
      _ = Real.log (n : ℝ) / 2 - γ * υ + (Real.log (n : ℝ) / 2 - γ * υ) * (C₂ / (n : ℝ)) := by
          ring
      _ ≤ Real.log (n : ℝ) / 2 - γ * υ + (Real.log (n : ℝ) / 2) * (C₂ / (n : ℝ)) := by
          have h1 : (Real.log (n : ℝ) / 2 - γ * υ) * (C₂ / (n : ℝ)) ≤
              (Real.log (n : ℝ) / 2) * (C₂ / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hγ hυ.le]) (by positivity)
          linarith
      _ ≤ Real.log (n : ℝ) / 2 - γ * υ + Real.log 2 := by linarith
  have hexp_lhs : Real.exp (γ * υ) / (2 * Real.sqrt (n : ℝ)) =
      Real.exp (-(Real.log (n : ℝ) / 2 - γ * υ + Real.log 2)) := by
    have hsqrt : Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
      refine ((Real.sqrt_eq_iff_eq_sq hn_pos.le (Real.exp_pos _).le).mpr ?_).symm
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hn_pos]
    rw [show -(Real.log (n : ℝ) / 2 - γ * υ + Real.log 2) =
      γ * υ + -(Real.log (n : ℝ) / 2) + -Real.log 2 by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log two_pos, hsqrt]
    ring
  rw [hexp_lhs]
  calc Real.exp (-(Real.log (n : ℝ) / 2 - γ * υ + Real.log 2))
      ≤ Real.exp (-(T : ℝ) * υn / ((n : ℝ) - υn)) := by
        rw [neg_mul, neg_div]
        exact Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-υn / ((n : ℝ) - υn)) ^ T := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ perronEigenvalue pn n β ^ T :=
        pow_le_pow_left₀ (Real.exp_pos _).le hg_exp T

private noncomputable def canonicalPosState {m : ℕ} (p : Fin m → ℝ) (ζ : ℝ) (hζ : ζ ≤ 1)
    (n : ℕ) : MagState (canonicalSizes p n) :=
  fun i ↦ ⟨⌈(canonicalSizes p n i : ℝ) * ((1 + ζ) / 2)⌉₊,
    Nat.lt_succ_of_le (Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)))⟩

private lemma canonicalPosState_magOfState_ge {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) {ζ : ℝ} (hζ : ζ ≤ 1)
    {n : ℕ} (hn : 0 < n) (i : Fin m) :
    ζ * partProp (canonicalSizes p n) i ≤
      magOfState (canonicalSizes p n) (canonicalPosState p ζ hζ n) i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [magOfState_def, partProp_def, totalVertices_canonicalSizes hm hp_nn hp_sum n,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  have hceil : (canonicalSizes p n i : ℝ) * ((1 + ζ) / 2) ≤
      ((canonicalPosState p ζ hζ n i).1 : ℝ) := Nat.le_ceil _
  change _ ≤ 2 * ((canonicalPosState p ζ hζ n i).1 : ℝ) - (canonicalSizes p n i : ℝ)
  linarith

private lemma canonicalPosState_magOfState_le {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) {n : ℕ} (hn : 0 < n) (i : Fin m) :
    magOfState (canonicalSizes p n) (canonicalPosState p ζ hζ1 n) i ≤
      ζ * partProp (canonicalSizes p n) i + 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [magOfState_def, partProp_def, totalVertices_canonicalSizes hm hp_nn hp_sum n,
    show ζ * ((canonicalSizes p n i : ℝ) / (n : ℝ)) + 2 / (n : ℝ) =
      (ζ * (canonicalSizes p n i : ℝ) + 2) / (n : ℝ) by ring]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ (canonicalSizes p n i : ℝ) * ((1 + ζ) / 2) by positivity)
  change ((canonicalPosState p ζ hζ1 n i).1 : ℝ) < _ at hceil
  linarith

private lemma tendsto_canonicalPosState_magOfState {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (i : Fin m) :
    Tendsto (fun n : ℕ ↦ magOfState (canonicalSizes p n) (canonicalPosState p ζ hζ1 n) i)
      atTop (𝓝 (ζ * p i)) := by
  have hp_tend := tendsto_partProp_canonicalSizes hp_nn hp_sum i
  have hlo : Tendsto (fun n : ℕ ↦ ζ * partProp (canonicalSizes p n) i) atTop (𝓝 (ζ * p i)) :=
    tendsto_const_nhds.mul hp_tend
  have hinv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hhi : Tendsto (fun n : ℕ ↦ ζ * partProp (canonicalSizes p n) i + 2 / (n : ℝ))
      atTop (𝓝 (ζ * p i)) := by simpa using hlo.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact canonicalPosState_magOfState_ge hm hp_nn hp_sum hζ1 hn i
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact canonicalPosState_magOfState_le hm hp_nn hp_sum hζ0 hζ1 hn i

/-- **Quantitative pre-cutoff total-variation lower bound** (`\thlabel{lowerbound}`):
for `0 < m`, strictly positive block proportions `p` summing to `1`, `0 ≤ β`, and
`0 < upsilon p β`, there exists `C ≥ 0` (independent of `γ` and `n`) such that for every
`γ ≥ 0`, eventually in `n`,
$$1 - \frac{C}{e^{2\gamma \upsilon}}
  \le d_n\bigl(\lfloor t_n - \gamma n \rfloor\bigr).$$ -/
theorem eventually_glauberMaxTvDist_sub_ge {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 ≤ γ → ∀ᶠ n : ℕ in atTop,
      1 - C / Real.exp (2 * γ * upsilon p β) ≤
        glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊ := by
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  set υ : ℝ := upsilon p β
  set a : Fin m → ℝ := perronLeftVec p
  set α : ℝ := ∑ i : Fin m, a i * p i
  have hα_pos : 0 < α := sum_perronLeftVec_mul_partProp_pos hm hp
  set ζ : ℝ := min (1 / 2) (3 * υ / (2 * (β ^ 2 + 1)))
  have hζ_pos : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ_le_half : ζ ≤ 1 / 2 := min_le_left _ _
  have hζ_le_one : ζ ≤ 1 := hζ_le_half.trans (by norm_num)
  have hζ_drift : β ^ 2 * ζ ≤ 3 * υ / 2 := by
    have h1 : ζ ≤ 3 * υ / (2 * (β ^ 2 + 1)) := min_le_right _ _
    have h2 : β ^ 2 * ζ ≤ (β ^ 2 / (β ^ 2 + 1)) * (3 * υ / 2) := by
      have h2' := mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
      rwa [show β ^ 2 * (3 * υ / (2 * (β ^ 2 + 1))) =
        (β ^ 2 / (β ^ 2 + 1)) * (3 * υ / 2) by
        have : β ^ 2 + 1 ≠ 0 := by positivity
        field_simp] at h2'
    have h3 : β ^ 2 / (β ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc β ^ 2 * ζ ≤ (β ^ 2 / (β ^ 2 + 1)) * (3 * υ / 2) := h2
      _ ≤ 1 * (3 * υ / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 3 * υ / 2 := one_mul _
  set ε₀ : ℝ := α * ζ / 4
  have hε₀_pos : 0 < ε₀ := by positivity
  set C : ℝ := 8 * (8 * (m : ℝ) ^ 2 / υ) / (ε₀ / 2) ^ 2
  refine ⟨C, by positivity, fun γ hγ ↦ ?_⟩
  let qn : ℕ → Fin m → ℝ := fun n ↦ partProp (canonicalSizes p n)
  have hq_tend : ∀ i : Fin m, Tendsto (fun n ↦ qn n i) atTop (𝓝 (p i)) :=
    fun i ↦ tendsto_partProp_canonicalSizes hp_nn hp_sum i
  have ha_tend (i : Fin m) : Tendsto (fun n ↦ perronLeftVec (qn n) i) atTop (𝓝 (a i)) :=
    tendsto_perronLeftVec hp hq_tend i
  have hamin_tend : Tendsto (fun n ↦ perronLeftMin hm (qn n)) atTop (𝓝 (perronLeftMin hm p)) :=
    tendsto_perronLeftMin hm hp hq_tend
  have hamax_tend : Tendsto (fun n ↦ perronLeftMax hm (qn n)) atTop (𝓝 (perronLeftMax hm p)) :=
    tendsto_perronLeftMax hm hp hq_tend
  have hυn_tend : Tendsto (fun n ↦ upsilon (qn n) β) atTop (𝓝 υ) :=
    tendsto_upsilon hp hq_tend β
  have hs_tend (i : Fin m) :
      Tendsto (fun n ↦ magOfState (canonicalSizes p n) (canonicalPosState p ζ hζ_le_one n) i)
        atTop (𝓝 (ζ * p i)) :=
    tendsto_canonicalPosState_magOfState hm hp_nn hp_sum hζ_pos.le hζ_le_one i
  have hg_tend : Tendsto (fun n : ℕ ↦ perronEigenvalue (qn n) n β) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ upsilon (qn n) β / (n : ℝ)) atTop (𝓝 0) :=
      hυn_tend.div_atTop tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ ↦ perronEigenvalue (qn n) n β) =
        fun n ↦ 1 - upsilon (qn n) β / (n : ℝ) := by
      ext n; exact perronEigenvalue_eq_one_sub_upsilon_div (qn n) n β
    rw [heq]
    simpa using tendsto_const_nhds.sub hdiv
  have hαn_tend : Tendsto (fun n : ℕ ↦ ∑ i : Fin m, perronLeftVec (qn n) i * qn n i)
      atTop (𝓝 α) :=
    tendsto_finsetSum _ fun i _ ↦ (ha_tend i).mul (hq_tend i)
  have hZ₀_tend : Tendsto (fun n : ℕ ↦ ∑ i : Fin m,
        perronLeftVec (qn n) i *
          magOfState (canonicalSizes p n) (canonicalPosState p ζ hζ_le_one n) i)
      atTop (𝓝 (α * ζ)) := by
    have hlim : ∑ i : Fin m, a i * (ζ * p i) = α * ζ := by
      dsimp only [α]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hlim]
    exact tendsto_finsetSum _ fun i _ ↦ (ha_tend i).mul (hs_tend i)
  have hQn_tend : Tendsto (fun n : ℕ ↦ ∑ i : Fin m,
        magOfState (canonicalSizes p n) (canonicalPosState p ζ hζ_le_one n) i ^ 2 / qn n i)
      atTop (𝓝 (ζ ^ 2)) := by
    have hlim : ∑ i : Fin m, (ζ * p i) ^ 2 / p i = ζ ^ 2 := by
      calc ∑ i : Fin m, (ζ * p i) ^ 2 / p i
          = ∑ i : Fin m, ζ ^ 2 * p i := Finset.sum_congr rfl fun i _ ↦ by
            have := (hp i).ne'
            field_simp
        _ = ζ ^ 2 := by rw [← Finset.mul_sum, hp_sum, mul_one]
    rw [← hlim]
    exact tendsto_finsetSum _ fun i _ ↦ ((hs_tend i).pow 2).div (hq_tend i) (hp i).ne'
  let Vn : ℕ → ℝ := fun n ↦
    4 * (m : ℝ) ^ 2 * perronLeftMax hm (qn n) ^ 2 /
      (perronLeftMin hm (qn n) ^ 2 * upsilon (qn n) β * (n : ℝ))
  let nVn : ℕ → ℝ := fun n ↦
    4 * (m : ℝ) ^ 2 * perronLeftMax hm (qn n) ^ 2 /
      (perronLeftMin hm (qn n) ^ 2 * upsilon (qn n) β)
  have hamin_pos : 0 < perronLeftMin hm p := perronLeftMin_pos hm hp
  have hnVn_tend : Tendsto nVn atTop
      (𝓝 (4 * (m : ℝ) ^ 2 * perronLeftMax hm p ^ 2 / (perronLeftMin hm p ^ 2 * υ))) := by
    refine Tendsto.div (tendsto_const_nhds.mul (hamax_tend.pow 2))
      ((hamin_tend.pow 2).mul hυn_tend) ?_
    exact (mul_pos (sq_pos_of_pos hamin_pos) hυ).ne'
  have hterm1_tend : Tendsto (fun n : ℕ ↦
        β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) *
          (∑ i : Fin m, magOfState (canonicalSizes p n)
            (canonicalPosState p ζ hζ_le_one n) i ^ 2 / qn n i) /
          (3 * upsilon (qn n) β * perronEigenvalue (qn n) n β))
      atTop (𝓝 (β ^ 2 * α * ζ ^ 2 / (3 * υ))) := by
    have hnum := ((tendsto_const_nhds (x := β ^ 2)).mul hαn_tend).mul hQn_tend
    have hden := ((tendsto_const_nhds (x := (3 : ℝ))).mul hυn_tend).mul hg_tend
    have hdiv := hnum.div hden (by positivity)
    simpa [Pi.div_def] using hdiv
  have hterm2_bd_tend : Tendsto (fun n : ℕ ↦
        (2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
          (6 * υ * perronEigenvalue (qn n) n β)) *
          (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (nVn n))
      atTop (𝓝 0) := by
    have hfac1 : Tendsto (fun n : ℕ ↦
          2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
            (6 * υ * perronEigenvalue (qn n) n β))
        atTop (𝓝 (2 * β ^ 2 * α / (6 * υ * 1))) :=
      ((tendsto_const_nhds.mul hαn_tend).div
        (tendsto_const_nhds.mul hg_tend) (by positivity))
    simpa using (hfac1.mul tendsto_log_div_sqrt_atTop).mul hnVn_tend.sqrt
  have hterm3_bd_tend : Tendsto (fun n : ℕ ↦
        (4 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
          (3 * upsilon (qn n) β)) * nVn n / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have hnum := (((tendsto_const_nhds (x := 4 * β ^ 2)).mul hαn_tend).div
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hυn_tend) (by positivity)).mul hnVn_tend
    exact hnum.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiff_lim : α * ζ - β ^ 2 * α * ζ ^ 2 / (3 * υ) ≥ 2 * ε₀ := by
    have hstep : α * ζ - β ^ 2 * α * ζ ^ 2 / (3 * υ) = α * ζ * (1 - β ^ 2 * ζ / (3 * υ)) := by
      field_simp [hυ.ne']
    have hge : 1 - β ^ 2 * ζ / (3 * υ) ≥ 1 / 2 := by
      have : β ^ 2 * ζ / (3 * υ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    rw [hstep]
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ α * ζ)
    dsimp only [ε₀]
    linarith
  have hev_drift : ∀ᶠ n : ℕ in atTop,
      ε₀ ≤ ∑ i : Fin m, perronLeftVec (qn n) i *
          magOfState (canonicalSizes p n) (canonicalPosState p ζ hζ_le_one n) i -
        (β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) *
            (∑ i : Fin m, magOfState (canonicalSizes p n)
              (canonicalPosState p ζ hζ_le_one n) i ^ 2 / qn n i) /
            (3 * upsilon (qn n) β * perronEigenvalue (qn n) n β) +
          2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) *
            (⌊cutoffTime p β n - γ * (n : ℝ)⌋₊ : ℝ) * Real.sqrt (Vn n) /
            (3 * (n : ℝ) * perronEigenvalue (qn n) n β) +
          2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) * Vn n /
            (3 * upsilon (qn n) β *
              perronEigenvalue (qn n) n β ^ ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊)) := by
    have hev_z : ∀ᶠ n : ℕ in atTop,
        α * ζ - ε₀ / 3 ≤ ∑ i : Fin m, perronLeftVec (qn n) i *
          magOfState (canonicalSizes p n) (canonicalPosState p ζ hζ_le_one n) i :=
      hZ₀_tend.eventually (Ici_mem_nhds (by linarith))
    have hev_t1 : ∀ᶠ n : ℕ in atTop,
        β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) *
            (∑ i : Fin m, magOfState (canonicalSizes p n)
              (canonicalPosState p ζ hζ_le_one n) i ^ 2 / qn n i) /
            (3 * upsilon (qn n) β * perronEigenvalue (qn n) n β) ≤
          β ^ 2 * α * ζ ^ 2 / (3 * υ) + ε₀ / 3 :=
      hterm1_tend.eventually (Iic_mem_nhds (by linarith))
    have hev_t2 : ∀ᶠ n : ℕ in atTop,
        (2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
          (6 * υ * perronEigenvalue (qn n) n β)) *
          (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (nVn n) ≤ ε₀ / 6 :=
      hterm2_bd_tend.eventually (Iic_mem_nhds (by linarith))
    have hev_t3 : ∀ᶠ n : ℕ in atTop,
        (4 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
          (3 * upsilon (qn n) β)) * nVn n / Real.sqrt (n : ℝ) ≤ ε₀ / 6 :=
      hterm3_bd_tend.eventually (Iic_mem_nhds (by linarith))
    have hev_υ_lo : ∀ᶠ n : ℕ in atTop, υ / 2 ≤ upsilon (qn n) β :=
      hυn_tend.eventually (Ici_mem_nhds (half_lt_self hυ))
    have hev_g_pos : ∀ᶠ n : ℕ in atTop, 0 < perronEigenvalue (qn n) n β :=
      hg_tend.eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop 1, eventually_canonicalSizes_pos hp hp_sum,
      eventually_pow_perronEigenvalue_sub_ge hm hp hp_sum hβ hυ hγ, hev_z, hev_t1, hev_t2,
      hev_t3, hev_υ_lo, hev_g_pos]
      with n hn1 hcan_pos hpow_ge hz ht1 ht2 ht3 hυn_lo hg_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpn_pos : ∀ i, 0 < qn n i := fun i ↦ partProp_pos (hcan_pos i)
    have hυn_pos : 0 < upsilon (qn n) β := lt_of_lt_of_le (half_pos hυ) hυn_lo
    have hαn_nn : 0 ≤ ∑ i : Fin m, perronLeftVec (qn n) i * qn n i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (perronLeftVec_pos hpn_pos i).le (hpn_pos i).le
    have hnVn_nn : 0 ≤ nVn n := by
      dsimp only [nVn]
      have := perronLeftMin_pos hm hpn_pos
      positivity
    have hVn_eq : Vn n = nVn n / (n : ℝ) := by dsimp only [Vn, nVn]; ring
    have hsqrt_Vn : Real.sqrt (Vn n) = Real.sqrt (nVn n) / Real.sqrt (n : ℝ) := by
      rw [hVn_eq, Real.sqrt_div hnVn_nn]
    set T : ℕ := ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊
    have hT_le : (T : ℝ) ≤ cutoffTime p β n := by
      by_cases hnonneg : 0 ≤ cutoffTime p β n - γ * (n : ℝ)
      · exact (Nat.floor_le hnonneg).trans (by linarith [mul_nonneg hγ hn_pos.le])
      · dsimp only [T]
        rw [Nat.floor_of_nonpos (le_of_not_ge hnonneg), Nat.cast_zero, cutoffTime_def]
        exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn1))
    have ht2_le : 2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) *
          (T : ℝ) * Real.sqrt (Vn n) / (3 * (n : ℝ) * perronEigenvalue (qn n) n β) ≤ ε₀ / 6 := by
      have hbd : 2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) *
            (T : ℝ) * Real.sqrt (Vn n) / (3 * (n : ℝ) * perronEigenvalue (qn n) n β) ≤
          (2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
            (6 * υ * perronEigenvalue (qn n) n β)) *
            (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (nVn n) := by
        calc 2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) *
              (T : ℝ) * Real.sqrt (Vn n) / (3 * (n : ℝ) * perronEigenvalue (qn n) n β)
            ≤ 2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) *
                cutoffTime p β n * Real.sqrt (Vn n) /
                (3 * (n : ℝ) * perronEigenvalue (qn n) n β) := by
              gcongr
          _ = (2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
                (6 * υ * perronEigenvalue (qn n) n β)) *
                (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (nVn n) := by
              rw [cutoffTime_def, hsqrt_Vn]
              dsimp only [υ]
              field_simp [hυ.ne', hn_pos.ne', hg_pos.ne']
              ring
      exact hbd.trans ht2
    have hpow_ge1 : 1 / (2 * Real.sqrt (n : ℝ)) ≤ perronEigenvalue (qn n) n β ^ T := by
      have h1 : 1 ≤ Real.exp (γ * υ) := Real.one_le_exp (mul_nonneg hγ hυ.le)
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hpow_ge
    have ht3_le : 2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) * Vn n /
          (3 * upsilon (qn n) β * perronEigenvalue (qn n) n β ^ T) ≤ ε₀ / 6 := by
      have hpow_pos : 0 < perronEigenvalue (qn n) n β ^ T := pow_pos hg_pos T
      have hbd : 2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) * Vn n /
            (3 * upsilon (qn n) β * perronEigenvalue (qn n) n β ^ T) ≤
          (4 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
            (3 * upsilon (qn n) β)) * nVn n / Real.sqrt (n : ℝ) := by
        calc 2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) * Vn n /
              (3 * upsilon (qn n) β * perronEigenvalue (qn n) n β ^ T)
            ≤ 2 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) * Vn n /
                (3 * upsilon (qn n) β * (1 / (2 * Real.sqrt (n : ℝ)))) := by
              refine div_le_div_of_nonneg_left (by rw [hVn_eq]; positivity) (by positivity) ?_
              exact mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
          _ = (4 * β ^ 2 * (∑ i : Fin m, perronLeftVec (qn n) i * qn n i) /
                (3 * upsilon (qn n) β)) * nVn n / Real.sqrt (n : ℝ) := by
              rw [hVn_eq]
              have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
              field_simp [hn_pos.ne', hυn_pos.ne', hsq_pos.ne']
              rw [Real.sq_sqrt hn_pos.le]
              ring
      exact hbd.trans ht3
    linarith
  have hev_υ_lo : ∀ᶠ n : ℕ in atTop, υ / 2 ≤ upsilon (qn n) β :=
    hυn_tend.eventually (Ici_mem_nhds (half_lt_self hυ))
  filter_upwards [eventually_ge_atTop 2, eventually_canonicalSizes_pos hp hp_sum,
    eventually_pow_perronEigenvalue_sub_ge hm hp hp_sum hβ hυ hγ, hev_drift, hev_υ_lo]
    with n hn2 hcan_pos hpow_ge hdrift_ge hυn_lo
  have htot : totalVertices (canonicalSizes p n) = n :=
    totalVertices_canonicalSizes hm hp_nn hp_sum n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpn_pos : ∀ i, 0 < qn n i := fun i ↦ partProp_pos (hcan_pos i)
  have hυn_pos : 0 < upsilon (qn n) β := lt_of_lt_of_le (half_pos hυ) hυn_lo
  have hg_pos : 0 < perronEigenvalue (qn n) (totalVertices (canonicalSizes p n)) β :=
    perronEigenvalue_pos (qn n) (by omega) hβ
  set T : ℕ := ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊
  set s := canonicalPosState p ζ hζ_le_one n
  set σ : Config (canonicalSizes p n) := canonConfigOfMagState (canonicalSizes p n) s
  have hs_nn : ∀ i, 0 ≤ magOfState (canonicalSizes p n) s i := fun i ↦
    (mul_nonneg hζ_pos.le (hpn_pos i).le).trans
      (canonicalPosState_magOfState_ge hm hp_nn hp_sum hζ_le_one (by omega) i)
  have hmag_ge := vecExpect_pow_magMatrix_sum_perronLeftVec_mul_ge
    hm hcan_pos hβ hυn_pos hg_pos s hs_nn T
  rw [htot] at hmag_ge
  have hexp_ge : (ε₀ / 2) * Real.exp (γ * υ) / Real.sqrt (n : ℝ) ≤
      vecExpect ((glauberMatrix (canonicalSizes p n) β ^ T) σ)
        (fun τ ↦ ∑ i : Fin m, perronLeftVec (qn n) i * blockMag (canonicalSizes p n) τ i) := by
    have hlump := vecExpect_pow_glauberMatrix_comp_configToMagState (canonicalSizes p n) β T σ
      (fun u ↦ ∑ i : Fin m, perronLeftVec (qn n) i * magOfState (canonicalSizes p n) u i)
    rw [configToMagState_canonConfigOfMagState] at hlump
    have hcomp_eq :
        (fun τ ↦ ∑ i : Fin m, perronLeftVec (qn n) i * blockMag (canonicalSizes p n) τ i) =
        fun τ ↦ ∑ i : Fin m, perronLeftVec (qn n) i *
          magOfState (canonicalSizes p n) (configToMagState (canonicalSizes p n) τ) i := by
      ext τ; simp only [magOfState_configToMagState]
    rw [hcomp_eq, hlump]
    have hpow_nn : 0 ≤ perronEigenvalue (qn n) n β ^ T :=
      pow_nonneg (perronEigenvalue_nonneg (qn n) (by omega) hβ) T
    calc (ε₀ / 2) * Real.exp (γ * υ) / Real.sqrt (n : ℝ)
        = (Real.exp (γ * υ) / (2 * Real.sqrt (n : ℝ))) * ε₀ := by ring
      _ ≤ perronEigenvalue (qn n) n β ^ T * ε₀ :=
          mul_le_mul_of_nonneg_right hpow_ge hε₀_pos.le
      _ ≤ vecExpect ((magMatrix (canonicalSizes p n) β ^ T) s)
            (fun u ↦ ∑ i : Fin m, perronLeftVec (qn n) i * magOfState (canonicalSizes p n) u i) :=
          (mul_le_mul_of_nonneg_left hdrift_ge hpow_nn).trans hmag_ge
  set f : Config (canonicalSizes p n) → ℝ :=
    fun τ ↦ ∑ i : Fin m, perronLeftVec (qn n) i * blockMag (canonicalSizes p n) τ i
  set ν₁ : Config (canonicalSizes p n) → ℝ := (glauberMatrix (canonicalSizes p n) β ^ T) σ
  set ν₂ : Config (canonicalSizes p n) → ℝ := gibbsVec (canonicalSizes p n) β
  have hP := (isStochasticMatrix_glauberMatrix (by rw [htot]; omega) β).pow T
  have hν₁ : IsProbDist ν₁ := ⟨hP.nonneg σ, hP.row_sum σ⟩
  have hν₂ : IsProbDist ν₂ := isProbDist_gibbsVec (canonicalSizes p n) β
  have h48 : 4 * (m : ℝ) ^ 2 / (upsilon (qn n) β * (n : ℝ)) ≤ 8 * (m : ℝ) ^ 2 / (υ * (n : ℝ)) := by
    have h1 : 4 * (m : ℝ) ^ 2 / (upsilon (qn n) β * (n : ℝ)) ≤
        4 * (m : ℝ) ^ 2 / ((υ / 2) * (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hυn_lo hn_pos.le)
    refine h1.trans_eq ?_
    field_simp [hυ.ne', hn_pos.ne']
    norm_num
  have hvar1 : vecVar ν₁ f ≤ 8 * (m : ℝ) ^ 2 / (υ * (n : ℝ)) := by
    have hv := vecVar_pow_magMatrix_sum_perronLeftVec_mul_le_div hm hcan_pos hβ hυn_pos s T
    have hv_eq : vecVar ν₁ f =
        vecVar ((magMatrix (canonicalSizes p n) β ^ T) s)
          (fun u ↦ ∑ i : Fin m, perronLeftVec (qn n) i * magOfState (canonicalSizes p n) u i) := by
      have := vecVar_pow_glauberMatrix_comp_configToMagState (canonicalSizes p n) β T σ
        (fun u ↦ ∑ i : Fin m, perronLeftVec (qn n) i * magOfState (canonicalSizes p n) u i)
      simpa only [f, ν₁, σ, configToMagState_canonConfigOfMagState, magOfState_configToMagState]
        using this
    rw [htot] at hv
    rw [hv_eq]
    exact hv.trans h48
  have hvar2 : vecVar ν₂ f ≤ 8 * (m : ℝ) ^ 2 / (υ * (n : ℝ)) := by
    have hv := vecVar_gibbsVec_sum_perronLeftVec_mul_le_div hm hcan_pos hβ hυn_pos
    rw [htot] at hv
    exact hv.trans h48
  have hmax_var : max (vecVar ν₁ f) (vecVar ν₂ f) ≤ 8 * (m : ℝ) ^ 2 / (υ * (n : ℝ)) :=
    max_le hvar1 hvar2
  have hE2 : vecExpect ν₂ f = 0 := vecExpect_gibbsVec_sum_perronLeftVec_mul_eq_zero _ β
  have hE1_pos : 0 < vecExpect ν₁ f := lt_of_lt_of_le (by positivity) hexp_ge
  have hne : vecExpect ν₁ f ≠ vecExpect ν₂ f := by linarith
  set r : ℝ := ((ε₀ / 2) * Real.exp (γ * υ)) / Real.sqrt (8 * (m : ℝ) ^ 2 / υ)
  have hr_pos : 0 < r := by
    have hnum : 0 < (ε₀ / 2) * Real.exp (γ * υ) := by positivity
    have hden : 0 < Real.sqrt (8 * (m : ℝ) ^ 2 / υ) := Real.sqrt_pos.mpr (by positivity)
    exact div_pos hnum hden
  have hsep : r * Real.sqrt (max (vecVar ν₁ f) (vecVar ν₂ f)) ≤
      |vecExpect ν₁ f - vecExpect ν₂ f| := by
    have hsqrt_le : Real.sqrt (max (vecVar ν₁ f) (vecVar ν₂ f)) ≤
        Real.sqrt (8 * (m : ℝ) ^ 2 / υ) / Real.sqrt (n : ℝ) := by
      calc Real.sqrt (max (vecVar ν₁ f) (vecVar ν₂ f))
          ≤ Real.sqrt (8 * (m : ℝ) ^ 2 / (υ * (n : ℝ))) := Real.sqrt_le_sqrt hmax_var
        _ = Real.sqrt (8 * (m : ℝ) ^ 2 / υ) / Real.sqrt (n : ℝ) := by
            rw [show 8 * (m : ℝ) ^ 2 / (υ * (n : ℝ)) = (8 * (m : ℝ) ^ 2 / υ) / (n : ℝ) by ring,
              Real.sqrt_div (by positivity)]
    have hden_ne : Real.sqrt (8 * (m : ℝ) ^ 2 / υ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    calc r * Real.sqrt (max (vecVar ν₁ f) (vecVar ν₂ f))
        ≤ r * (Real.sqrt (8 * (m : ℝ) ^ 2 / υ) / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hr_pos.le
      _ = (ε₀ / 2) * Real.exp (γ * υ) / Real.sqrt (n : ℝ) := by
          dsimp only [r]; field_simp [hden_ne]
      _ ≤ vecExpect ν₁ f := hexp_ge
      _ ≤ |vecExpect ν₁ f - vecExpect ν₂ f| := by rw [hE2, sub_zero]; exact le_abs_self _
  have htv := tvDistVec_ge_one_sub_eight_div_sq hν₁ hν₂ f hr_pos hne hsep
  have hr_eq : 8 / r ^ 2 = C / Real.exp (2 * γ * υ) := by
    dsimp only [r, C]
    have hsq_rt : Real.sqrt (8 * (m : ℝ) ^ 2 / υ) ^ 2 = 8 * (m : ℝ) ^ 2 / υ :=
      Real.sq_sqrt (by positivity)
    have hexp2 : Real.exp (γ * υ) ^ 2 = Real.exp (2 * γ * υ) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [div_pow, mul_pow, hsq_rt, hexp2, div_div_eq_mul_div]
    ring
  have htv_le : tvDistVec ν₁ ν₂ ≤ glauberMaxTvDist (canonicalSizes p n) β T := by
    have hrow : ν₁ = Pi.single σ (1 : ℝ) ᵥ* (glauberMatrix (canonicalSizes p n) β ^ T) := by
      ext τ; simp [ν₁, Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [hrow, glauberMaxTvDist_def]
    exact Matrix.tvDistVec_vecMul_pow_le_maxTvDist _ _ T (isProbDist_pi_single σ)
  rw [hr_eq] at htv
  exact htv.trans htv_le

/-- For any `ε > 0`, there exists `γ₀ ≥ 0` such that for all `γ ≥ γ₀`, eventually in `n`,
`1 - ε ≤ glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊`. -/
theorem eventually_one_sub_le_glauberMaxTvDist_sub {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 ≤ γ₀ ∧ ∀ γ : ℝ, γ₀ ≤ γ → ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊ := by
  obtain ⟨C, hC_nn, hbound⟩ := eventually_glauberMaxTvDist_sub_ge hm hp hp_sum hβ hυ
  set γ₀ : ℝ := max 0 (Real.log ((C + 1) / ε) / (2 * upsilon p β))
  refine ⟨γ₀, le_max_left _ _, fun γ hγ ↦ ?_⟩
  have hγ_nn : 0 ≤ γ := (le_max_left _ _).trans hγ
  have hγ_hi : Real.log ((C + 1) / ε) / (2 * upsilon p β) ≤ γ := (le_max_right _ _).trans hγ
  have hexp_ge : C / ε ≤ Real.exp (2 * γ * upsilon p β) := by
    have hlog : Real.log ((C + 1) / ε) ≤ 2 * γ * upsilon p β := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * upsilon p β)).mp hγ_hi
      linarith
    have h1 := (Real.exp_log (by positivity : 0 < (C + 1) / ε)).symm.le.trans
      (Real.exp_le_exp.mpr hlog)
    exact (div_le_div_of_nonneg_right (by linarith) hε.le).trans h1
  have hdiv_le : C / Real.exp (2 * γ * upsilon p β) ≤ ε := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have := (div_le_iff₀ hε).mp hexp_ge
    linarith
  filter_upwards [hbound γ hγ_nn] with n hn
  linarith

/-- **Cutoff lower bound (`\thlabel{lowerbound}`)**:
$$\lim_{\gamma \to \infty} \liminf_{n \to \infty}
  d_n\bigl(\lfloor t_n - \gamma n \rfloor\bigr) = 1.$$ -/
theorem tendsto_liminf_glauberMaxTvDist_sub {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) :
    Tendsto (fun γ : ℝ ↦
      Filter.liminf (fun n : ℕ ↦
        glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊) atTop)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨γ₀, -, hbound⟩ :=
    eventually_one_sub_le_glauberMaxTvDist_sub hm hp hp_sum hβ hυ (half_pos hε)
  refine ⟨γ₀, fun γ hγ ↦ ?_⟩
  have hev_lo : ∀ᶠ n : ℕ in atTop,
      1 - ε / 2 ≤ glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊ :=
    hbound γ hγ
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊ ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos_tot : 0 < totalVertices (canonicalSizes p n) := by
      rw [totalVertices_canonicalSizes hm (fun i ↦ (hp i).le) hp_sum n]
      omega
    exact glauberMaxTvDist_le_one hpos_tot β _
  have hev_nn : ∀ᶠ n : ℕ in atTop,
      0 ≤ glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊ :=
    Eventually.of_forall fun n ↦ glauberMaxTvDist_nonneg _ β _
  have hlim_lo : 1 - ε / 2 ≤
      Filter.liminf (fun n : ℕ ↦
        glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊) atTop :=
    Filter.le_liminf_of_le
      (Filter.isBoundedUnder_of_eventually_le hev_hi).isCoboundedUnder_ge hev_lo
  have hlim_hi :
      Filter.liminf (fun n : ℕ ↦
        glauberMaxTvDist (canonicalSizes p n) β ⌊cutoffTime p β n - γ * (n : ℝ)⌋₊) atTop ≤ 1 :=
    Filter.liminf_le_of_frequently_le
      hev_hi.frequently (Filter.isBoundedUnder_of_eventually_ge hev_nn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Sublinear-cutoff lower bound: for any `0 < ε`,
`glauberMaxTvDist (canonicalSizes p n) β ⌊(1 - ε) * cutoffTime p β n⌋₊ → 1` as `n → ∞`. -/
theorem tendsto_glauberMaxTvDist_one_sub_mul {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon p β) {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      glauberMaxTvDist (canonicalSizes p n) β ⌊(1 - ε) * cutoffTime p β n⌋₊)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨γ₀, -, hbound⟩ :=
    eventually_one_sub_le_glauberMaxTvDist_sub hm hp hp_sum hβ hυ (half_pos hδ)
  have hev_cut : ∀ᶠ n : ℕ in atTop, γ₀ * (2 * upsilon p β) / ε ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (γ₀ * (2 * upsilon p β) / ε)
  have hev_all : ∀ᶠ n : ℕ in atTop,
      1 - δ / 2 ≤ glauberMaxTvDist (canonicalSizes p n) β ⌊(1 - ε) * cutoffTime p β n⌋₊ ∧
        glauberMaxTvDist (canonicalSizes p n) β ⌊(1 - ε) * cutoffTime p β n⌋₊ ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, hev_cut, hbound γ₀ le_rfl] with n hn1 hcut hlo
    have htot : totalVertices (canonicalSizes p n) = n :=
      totalVertices_canonicalSizes hm (fun i ↦ (hp i).le) hp_sum n
    have hpos_tot : 0 < totalVertices (canonicalSizes p n) := by omega
    have hle_time : (1 - ε) * cutoffTime p β n ≤ cutoffTime p β n - γ₀ * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : γ₀ * (2 * upsilon p β) ≤ ε * Real.log (n : ℝ) :=
        ((div_le_iff₀ hε0).mp hcut).trans_eq (mul_comm _ _)
      have h2 : γ₀ ≤ ε * Real.log (n : ℝ) / (2 * upsilon p β) :=
        (le_div_iff₀ (by positivity)).mpr h1
      have h3 : γ₀ * (n : ℝ) ≤ ε * cutoffTime p β n := by
        rw [cutoffTime_def]
        calc γ₀ * (n : ℝ) ≤ (ε * Real.log (n : ℝ) / (2 * upsilon p β)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h2 hn_pos.le
          _ = ε * ((1 / (2 * upsilon p β)) * (n : ℝ) * Real.log (n : ℝ)) := by ring
      linarith
    have hanti := glauberMaxTvDist_antitone hpos_tot β (Nat.floor_mono hle_time)
    exact ⟨hlo.trans hanti, glauberMaxTvDist_le_one hpos_tot β _⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LowerBound

end Papers.arxiv_2102_05279
