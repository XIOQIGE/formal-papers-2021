module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.LyapunovStep

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Preliminary Iterate Rate and Preconditioner Frobenius Rate

Formalization of Steps 1 and 2a of the non-asymptotic convergence rate proof
(`theo:rates-nonasymp`) for *A stochastic Gauss-Newton algorithm for regularized semi-discrete
optimal transport* (`arXiv:2107.05291`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Discrete recursions and moment inequalities (`rpow_recursion_bound`,
   `sq_integral_abs_le_integral_sq`)**: polynomial decay for damped recursions and Cesàro
   recursions, plus the second-moment inequality `(E[|f|])^2 ≤ E[f^2]`.
2. **Step 1 (Preliminary polynomial iterate rate)**: combining
   `condExp_lyapPhi_sgnV_succ_le_proj` with `kl_inequality_general`, `eigMin_sgnS_inv_ge`, and
   `exists_eigMax_sgnS_inv_le_rpow` yields `E[‖V̂_n - v*‖²] = O(n^{-(1 - 2(α + β))})`.
3. **Step 2a (Preconditioner Frobenius rate, `\eqref{eq:ratebarSn}` and `\eqref{eq:nonasymp1}`
   part 2)**: expanding `‖Σ̄_{n+1} - G_*‖_F²` and applying Cesàro recursion gives
   `E[‖Σ̄_n - G_*‖_F²] = O(n^{-(1 - 2(α + β))})` (`sgnSigmaBar_mse_rate`), whence
   `E[‖S̄_n - G_*‖_F²] = O(n^{-2β})` (`sgnSBar_mse_rate`) since `4β < 1 - 2α`.

## Source correspondence

* Section 3.4 (`theo:rates-nonasymp`, `\eqref{eq:nonasymp1}` part 2) and Section 6.4
  (`\eqref{eq:Uphislow}`, `\eqref{eq:rateRn}`, `\eqref{eq:rectSn}`, `\eqref{eq:ratebarSn}`) of
  `arXiv:2107.05291`.

## Formalization Notes

* An intermediate line in Section 6.4 writes `2 * 4^2 + 2 * 4 = 40` (vs. `2 * 4^2 + 2 * 4^2 = 64`)
  for `2 ‖g gᵀ‖_F² + 2 ‖Σ̄_n‖_F²`; the sharp constant `64` is used below without affecting the
  asymptotic rate.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Elementary Discrete Recursion Lemmas and Probability Moment Inequalities -/

section DiscreteRecursions

private lemma rpow_sub_succ_le {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    (1 - r / (n : ℝ)) * (n : ℝ) ^ (-r) ≤ ((n + 1 : ℕ) : ℝ) ^ (-r) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : ℝ → ℝ := fun x ↦ x ^ (-r)
  have hf_deriv : ∀ x ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt f (-r * x ^ (-r - 1)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    simpa [f] using Real.hasDerivAt_rpow_const (p := -r) (Or.inl hx_pos.ne')
  have hf_bd : ∀ x ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
      ‖deriv f x‖ ≤ r * (n : ℝ) ^ (-r - 1) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    rw [(hf_deriv x hx).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hr,
      abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have hpow : x ^ (-r - 1) ≤ (n : ℝ) ^ (-r - 1) := by
      rw [show -r - 1 = -(r + 1) by ring, Real.rpow_neg hx_pos.le, Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos (r + 1))
        (Real.rpow_le_rpow hn_pos.le hx.1 (by positivity))
    exact mul_le_mul_of_nonneg_left hpow hr.le
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (hf_deriv x hx).differentiableAt) hf_bd (convex_Icc (n : ℝ) (n + 1 : ℝ))
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have hdist : ‖(n + 1 : ℝ) - (n : ℝ)‖ = 1 := by simp
  rw [hdist, mul_one, Real.norm_eq_abs] at hmvt
  have hdiff : (n : ℝ) ^ (-r) - (n + 1 : ℝ) ^ (-r) ≤ (r / (n : ℝ)) * (n : ℝ) ^ (-r) := by
    have h1 := (abs_le.mp hmvt).1
    have hid : r * (n : ℝ) ^ (-r - 1) = (r / (n : ℝ)) * (n : ℝ) ^ (-r) := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one, div_eq_mul_inv]
      ring
    dsimp only [f] at h1
    linarith
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith

/-- Polynomial decay bound for a damped non-negative recursion:
if `u (n + 1) ≤ (1 - c₁ n^{-(1 - α)}) u n + c₂ n^{-b}` for `n ≥ n₀` with `1 - α < b`,
then `u n ≤ C / n^{b - (1 - α)}` for all `n ≥ 1`. -/
theorem rpow_recursion_bound {u : ℕ → ℝ} {n₀ : ℕ}
    {α c₁ c₂ b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc₁ : 0 < c₁)
    (hb : 1 - α < b)
    (hrec : ∀ n ≥ n₀,
      u (n + 1) ≤ (1 - c₁ * (n : ℝ) ^ (-(1 - α))) * u n + c₂ * (n : ℝ) ^ (-b)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → u n ≤ C / (n : ℝ) ^ (b - (1 - α)) := by
  let r : ℝ := b - (1 - α)
  have hr : 0 < r := sub_pos.mpr hb
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have ht1 : Tendsto (fun n : ℕ ↦ c₁ * (n : ℝ) ^ (-(1 - α))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop h1mα).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using h0.const_mul c₁
  have ht2 : Tendsto (fun n : ℕ ↦ r * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using h0.const_mul r
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht1.eventually (ge_mem_nhds one_pos))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht2.eventually (ge_mem_nhds (half_pos hc₁)))
  let N : ℕ := max (max n₀ 1) (max N₁ N₂)
  have hN1 : 1 ≤ N := (le_max_right n₀ 1).trans (le_max_left _ _)
  let S : Finset ℕ := Finset.Icc 1 N
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
  let C_init : ℝ := S.sup' hS_ne fun k ↦ u k * (k : ℝ) ^ r
  let C : ℝ := max 1 (max (2 * c₂ / c₁) C_init)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc2_le : c₂ ≤ (c₁ / 2) * C := by
    have h1 : 2 * c₂ / c₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 2 * c₂ ≤ C * c₁ := (div_le_iff₀ hc₁).mp h1
    linarith
  have htail : ∀ m : ℕ, u (N + m) ≤ C / ((N + m : ℕ) : ℝ) ^ r := by
    intro m
    induction m with
    | zero =>
      rw [add_zero]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hle : u N * (N : ℝ) ^ r ≤ C_init :=
        Finset.le_sup' (fun k ↦ u k * (k : ℝ) ^ r) (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩)
      have hleC : u N * (N : ℝ) ^ r ≤ C :=
        hle.trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hN_pos r)).mpr hleC
    | succ k ih =>
      let n : ℕ := N + k
      have hn_n0 : n₀ ≤ n :=
        ((le_max_left n₀ 1).trans (le_max_left _ _)).trans (Nat.le_add_right N k)
      have hn_1 : 1 ≤ n := hN1.trans (Nat.le_add_right N k)
      have hn_N1 : N₁ ≤ n :=
        ((le_max_left N₁ N₂).trans (le_max_right _ _)).trans (Nat.le_add_right N k)
      have hn_N2 : N₂ ≤ n :=
        ((le_max_right N₁ N₂).trans (le_max_right _ _)).trans (Nat.le_add_right N k)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_1
      have hcoeff_nn : 0 ≤ 1 - c₁ * (n : ℝ) ^ (-(1 - α)) := sub_nonneg.mpr (hN₁ n hn_N1)
      have hr_le : r / (n : ℝ) ≤ (c₁ / 2) * (n : ℝ) ^ (-(1 - α)) := by
        have h2 : r * (n : ℝ) ^ (-α) ≤ c₁ / 2 := hN₂ n hn_N2
        have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le (-(1 - α)))
        have hid1 : r * (n : ℝ) ^ (-α) * (n : ℝ) ^ (-(1 - α)) = r / (n : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]
          have he : -α + -(1 - α) = -1 := by ring
          rw [he, Real.rpow_neg_one, div_eq_mul_inv]
        rwa [hid1] at hmul
      have hih' : u n ≤ C * (n : ℝ) ^ (-r) := by
        simpa only [div_eq_mul_inv, Real.rpow_neg hn_pos.le] using ih
      have hb_split : (n : ℝ) ^ (-b) = (n : ℝ) ^ (-(1 - α)) * (n : ℝ) ^ (-r) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [r]; ring
      have hstep := hrec n hn_n0
      have hstep1 : (1 - c₁ * (n : ℝ) ^ (-(1 - α))) * u n + c₂ * (n : ℝ) ^ (-b) ≤
          C * (1 - (c₁ / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ (-r) := by
        have hA := mul_le_mul_of_nonneg_left hih' hcoeff_nn
        have hB := mul_le_mul_of_nonneg_right hc2_le (Real.rpow_nonneg hn_pos.le (-b))
        rw [hb_split] at hB ⊢
        have hid : (1 - c₁ * (n : ℝ) ^ (-(1 - α))) * (C * (n : ℝ) ^ (-r)) +
            (c₁ / 2) * C * ((n : ℝ) ^ (-(1 - α)) * (n : ℝ) ^ (-r)) =
            C * (1 - (c₁ / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ (-r) := by ring
        linarith
      have hstep2 : C * (1 - (c₁ / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ (-r) ≤
          C * (1 - r / (n : ℝ)) * (n : ℝ) ^ (-r) := by
        have h1 : 1 - (c₁ / 2) * (n : ℝ) ^ (-(1 - α)) ≤ 1 - r / (n : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_pos.le)
          (Real.rpow_nonneg hn_pos.le _)
      have hstep3 : C * ((1 - r / (n : ℝ)) * (n : ℝ) ^ (-r)) ≤
          C * ((n + 1 : ℕ) : ℝ) ^ (-r) :=
        mul_le_mul_of_nonneg_left (rpow_sub_succ_le hr hn_1) hC_pos.le
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hfinal : u (n + 1) ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-r) := by
        calc u (n + 1) ≤ (1 - c₁ * (n : ℝ) ^ (-(1 - α))) * u n + c₂ * (n : ℝ) ^ (-b) := hstep
          _ ≤ C * (1 - (c₁ / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ (-r) := hstep1
          _ ≤ C * (1 - r / (n : ℝ)) * (n : ℝ) ^ (-r) := hstep2
          _ = C * ((1 - r / (n : ℝ)) * (n : ℝ) ^ (-r)) := by ring
          _ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-r) := hstep3
      rw [show N + (k + 1) = n + 1 by omega]
      simpa only [div_eq_mul_inv, Real.rpow_neg hn1_pos.le] using hfinal
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  by_cases hnN : n ≤ N
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : u n * (n : ℝ) ^ r ≤ C_init :=
      Finset.le_sup' (fun k ↦ u k * (k : ℝ) ^ r) (Finset.mem_Icc.mpr ⟨hn, hnN⟩)
    have hleC : u n * (n : ℝ) ^ r ≤ C :=
      hle.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hn_pos r)).mpr hleC
  · have hNle : N ≤ n := le_of_not_ge hnN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNle
    exact htail m

private lemma cesaro_recursion_bound {v : ℕ → ℝ} (hv_nn : ∀ n, 0 ≤ v n) {n₀ : ℕ}
    {c₁ c₂ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hrec : ∀ n ≥ n₀,
      v (n + 1) ≤ (1 - 1 / (n + 1 : ℝ)) * v n +
        c₁ / ((n + 1 : ℝ) ^ 2) + c₂ / ((n + 1 : ℝ) * (n : ℝ) ^ r)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → v n ≤ C / (n : ℝ) ^ r := by
  let n₁ : ℕ := max n₀ 1
  have hn₁_1 : 1 ≤ n₁ := le_max_right n₀ 1
  let S : ℕ → ℝ := fun n ↦ (n : ℝ) * v n
  have hS_step : ∀ n ≥ n₁, S (n + 1) ≤ S n + (c₁ + c₂) * (n : ℝ) ^ (-r) := fun n hn ↦ by
    have hn_n0 : n₀ ≤ n := (le_max_left n₀ 1).trans hn
    have hn_1 : 1 ≤ n := hn₁_1.trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_1
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_1
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hrec n hn_n0) hnp1_pos.le
    have hLHS : (n + 1 : ℝ) * v (n + 1) = S (n + 1) := by
      dsimp only [S]; push_cast; ring
    have h1 : (n + 1 : ℝ) * ((1 - 1 / (n + 1 : ℝ)) * v n) = S n := by
      dsimp only [S]
      field_simp [hnp1_pos.ne']
      ring
    have h2 : (n + 1 : ℝ) * (c₁ / ((n + 1 : ℝ) ^ 2)) = c₁ / (n + 1 : ℝ) := by
      field_simp [hnp1_pos.ne']
    have h3 : (n + 1 : ℝ) * (c₂ / ((n + 1 : ℝ) * (n : ℝ) ^ r)) = c₂ / (n : ℝ) ^ r := by
      have hr_pos : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn_pos r
      field_simp [hnp1_pos.ne', hr_pos.ne']
    have hinv_le : (n + 1 : ℝ)⁻¹ ≤ (n : ℝ) ^ (-r) := by
      have h1_le : (n : ℝ) ^ r ≤ (n : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn_ge1 hr1.le
      have h2_le : (n : ℝ)⁻¹ ≤ ((n : ℝ) ^ r)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hn_pos r) h1_le
      have h3_le : (n + 1 : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos (by linarith)
      rw [Real.rpow_neg hn_pos.le]
      exact h3_le.trans h2_le
    have h4 : c₁ / (n + 1 : ℝ) + c₂ / (n : ℝ) ^ r ≤ (c₁ + c₂) * (n : ℝ) ^ (-r) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hinv_le hc₁) le_rfl
    rw [hLHS] at hmul
    linarith
  have hS_sum : ∀ n ≥ n₁,
      S n ≤ S n₁ + (c₁ + c₂) * ∑ k ∈ Finset.Ico n₁ n, (k : ℝ) ^ (-r) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, mul_add]
      linarith [ih, hS_step k hk]
  let C_tail : ℝ := S n₁ + (c₁ + c₂) / (1 - r)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hS_nn : 0 ≤ S n₁ := mul_nonneg (Nat.cast_nonneg _) (hv_nn n₁)
  have hCtail_nn : 0 ≤ C_tail := by positivity
  let T : Finset ℕ := Finset.Icc 1 n₁
  have hT_ne : T.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn₁_1⟩⟩
  let C_init : ℝ := T.sup' hT_ne fun k ↦ v k * (k : ℝ) ^ r
  let C : ℝ := max 1 (max C_tail C_init)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hnn₁ : n ≤ n₁
  · have hle : v n * (n : ℝ) ^ r ≤ C_init :=
      Finset.le_sup' (fun k ↦ v k * (k : ℝ) ^ r) (Finset.mem_Icc.mpr ⟨hn, hnn₁⟩)
    have hleC : v n * (n : ℝ) ^ r ≤ C :=
      hle.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hn_pos r)).mpr hleC
  · have hn₁_n : n₁ ≤ n := le_of_not_ge hnn₁
    have hsub : Finset.Ico n₁ n ⊆ Finset.Icc 1 n := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_Icc]
      exact ⟨hn₁_1.trans hk.1, hk.2.le⟩
    have hsum_le : ∑ k ∈ Finset.Ico n₁ n, (k : ℝ) ^ (-r) ≤ (n : ℝ) ^ (1 - r) / (1 - r) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (sum_Icc_rpow_neg_le hr0.le hr1 n)
    have hSn : S n ≤ S n₁ + (c₁ + c₂) / (1 - r) * (n : ℝ) ^ (1 - r) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (add_nonneg hc₁ hc₂)
      have h2 : (c₁ + c₂) * ((n : ℝ) ^ (1 - r) / (1 - r)) =
          (c₁ + c₂) / (1 - r) * (n : ℝ) ^ (1 - r) := by ring
      linarith [hS_sum n hn₁_n, h1]
    have hvn : v n ≤ S n₁ / (n : ℝ) + (c₁ + c₂) / (1 - r) / (n : ℝ) ^ r := by
      have hdiv := (div_le_div_iff_of_pos_right hn_pos).mpr hSn
      have hid1 : S n / (n : ℝ) = v n := by
        dsimp only [S]; field_simp [hn_pos.ne']
      have hid2 : (n : ℝ) ^ (1 - r) / (n : ℝ) = ((n : ℝ) ^ r)⁻¹ := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
        field_simp [hn_pos.ne']
      calc v n = S n / (n : ℝ) := hid1.symm
        _ ≤ (S n₁ + (c₁ + c₂) / (1 - r) * (n : ℝ) ^ (1 - r)) / (n : ℝ) := hdiv
        _ = S n₁ / (n : ℝ) + (c₁ + c₂) / (1 - r) * ((n : ℝ) ^ (1 - r) / (n : ℝ)) := by ring
        _ = S n₁ / (n : ℝ) + (c₁ + c₂) / (1 - r) / (n : ℝ) ^ r := by rw [hid2]; ring
    have hpow_le : (n : ℝ) ^ r ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn_ge1 hr1.le
    have hSn1_le : S n₁ / (n : ℝ) ≤ S n₁ / (n : ℝ) ^ r :=
      div_le_div_of_nonneg_left hS_nn (Real.rpow_pos_of_pos hn_pos r) hpow_le
    have hCtail_le : C_tail ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc v n ≤ S n₁ / (n : ℝ) ^ r + (c₁ + c₂) / (1 - r) / (n : ℝ) ^ r := by linarith
      _ = C_tail / (n : ℝ) ^ r := by dsimp only [C_tail]; ring
      _ ≤ C / (n : ℝ) ^ r := div_le_div_of_nonneg_right hCtail_le (Real.rpow_nonneg hn_pos.le r)

/-- Second-moment inequality `(E[|f|])^2 ≤ E[f^2]` on a probability space. -/
theorem sq_integral_abs_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μProb : Measure Ω} [IsProbabilityMeasure μProb] {f : Ω → ℝ}
    (hf_int : Integrable f μProb) (hf_sq : Integrable (fun ω ↦ f ω ^ 2) μProb) :
    (∫ ω, |f ω| ∂μProb) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μProb := by
  let m : ℝ := ∫ ω, |f ω| ∂μProb
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * |f ω|) μProb :=
    hf_sq.sub (hf_int.abs.const_mul (2 * m))
  have h0 : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂μProb := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun ω ↦ (|f ω| - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * |f ω|) + m ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  rw [heq, integral_add h1 (integrable_const (m ^ 2)),
    integral_sub hf_sq (hf_int.abs.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h0
  dsimp only [m] at h0 ⊢
  linarith

end DiscreteRecursions

/-! ### 2. Step 1: Preliminary Polynomial Rate for `Φ(Û_n)` and `‖V̂_n - v*‖²` -/

section PreliminaryRates

/-- Pointwise comparison `‖V̂_n - v*‖² ≤ C_v Φ(Û_n)` for SGN iterates in `vJOrth J`. -/
theorem norm_sgnV_sub_sq_le_lyapPhi {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    ∃ C_v > 0, ∀ (n : ℕ) (ω : Ω),
      ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ≤
        C_v * lyapPhi (hTilde c ε μ ν vStar)
          ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
            (sgnV c ε ν Xseq V₀ α γ β n ω)) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let G := gradCov c ε μ ν vStar
  let S₁ := CFC.sqrt G
  let S := CFC.sqrt G.covariancePseudoInverse
  let uStar := S₁.toEuclideanLin vStar
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hG_vJ : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  obtain ⟨d, hd_pos, hd⟩ :=
    norm_sub_uStar_sq_le_lyapPhi c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hGpos
  refine ⟨(orthLambdaMin G)⁻¹ * d, mul_pos (inv_pos.mpr hGpos) hd_pos, fun n ω ↦ ?_⟩
  let Vn := sgnV c ε ν Xseq V₀ α γ β n ω
  let Un := S₁.toEuclideanLin Vn
  have hVn_orth : Vn ∈ vJOrth J := sgnV_mem_vJOrth hJ c ε ν Xseq V₀ α γ β hV0_orth n ω
  have hUn_orth : Un ∈ vJOrth J := by
    refine (projJ_mulVec_eq_self_iff hJ _).mp ?_
    have hcomp : (projJ J).toEuclideanLin (S₁.toEuclideanLin Vn) =
        (projJ J * S₁).toEuclideanLin Vn := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    dsimp only [Un]
    rw [hcomp, projJ_mul_cfc_sqrt hG_psd hG_vJ]
  have hSUn : S.toEuclideanLin Un = Vn := by
    have hcomp : S.toEuclideanLin (S₁.toEuclideanLin Vn) = (S * S₁).toEuclideanLin Vn := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    dsimp only [Un]
    rw [hcomp, cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt hG_psd hG_vJ hGpos,
      (projJ_mulVec_eq_self_iff hJ Vn).mpr hVn_orth]
  have hSuStar : S.toEuclideanLin uStar = vStar :=
    cfc_sqrt_pinv_toEuclideanLin_uStar c ε μ hν hν_sum hc_aem hvStar_orth hGpos
  have hdiff : Vn - vStar = S.toEuclideanLin (Un - uStar) := by
    rw [map_sub, hSUn, hSuStar]
  have hnorm_sq : ‖Vn - vStar‖ ^ 2 ≤ (orthLambdaMin G)⁻¹ * ‖Un - uStar‖ ^ 2 := by
    rw [hdiff]
    have hmul := norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G.covariancePseudoInverse)
      (Un - uStar)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [mul_pow, eigMax_cfc_sqrt_sq hJ (posSemidef_covariancePseudoInverse G),
      eigMax_covariancePseudoInverse hJ2 hG_psd hG_vJ hGpos] at hsq
    exact hsq
  calc ‖Vn - vStar‖ ^ 2 ≤ (orthLambdaMin G)⁻¹ * ‖Un - uStar‖ ^ 2 := hnorm_sq
    _ ≤ (orthLambdaMin G)⁻¹ * (d * lyapPhi (hTilde c ε μ ν vStar) Un) :=
        mul_le_mul_of_nonneg_left (hd Un hUn_orth) (inv_pos.mpr hGpos).le
    _ = ((orthLambdaMin G)⁻¹ * d) * lyapPhi (hTilde c ε μ ν vStar) Un := by ring

/-- Integrability of `‖V̂_n - v*‖²` from `integrable_lyapPhi_sgnV`. -/
theorem integrable_norm_sgnV_sub_sq {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (β : ℝ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) (n : ℕ) :
    Integrable (fun ω ↦ ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2) μProb := by
  obtain ⟨C_v, _, hC_v⟩ := norm_sgnV_sub_sq_le_lyapPhi c hε μ hν hν_sum hc_int Xseq V₀ α γ β
    hV0_orth hvStar_orth hvStar_min hGpos
  have hadpV := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hPhi_int := integrable_lyapPhi_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ β hc_meas hc_int
    hX_meas hV0_meas hvStar_min hPhi0_int n
  have hsm : StronglyMeasurable (fun ω ↦ ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2) :=
    (((hadpV n).mono (ℱ.le n)).sub stronglyMeasurable_const).norm.pow 2
  refine (hPhi_int.const_mul C_v).mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hC_v n ω

private lemma lyapPhi_and_norm_sq_prelim_rate {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ4 : 4 * β < 1 - 2 * α)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    ∃ C_V > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb ≤
        C_V / (n : ℝ) ^ (1 - 2 * (α + β)) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hβ1 : β < 1 := by linarith
  have hαβ : α + β < 1 / 2 := by linarith
  let G := gradCov c ε μ ν vStar
  let S₁ := CFC.sqrt G
  obtain ⟨m, _, hm_pos, _, hm_kl⟩ :=
    kl_inequality_general c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hGpos
  obtain ⟨n₀, c_ε, _, hc_ε_pos, hcond_step⟩ := condExp_lyapPhi_sgnV_succ_le_proj c hε μProb μ hν
    hν_sum Xseq V₀ hα0.le hα1 hβ0 hαβ hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth
    hvStar_orth hvStar_min hGpos hPhi0_int hm_pos (fun u hu hne ↦ (hm_kl u hu hne).1)
  obtain ⟨N₁, K_S, _, h1N₁, hKS_pos, hKS_le⟩ :=
    exists_eigMax_sgnS_inv_le_rpow hJ c ε hν Xseq V₀ α hγ hβ0 hβ1
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  let C_min : ℝ := 1 + (4 + 2 * γ * Mν)
  have hC_min_pos : 0 < C_min := by positivity
  let c₁ : ℝ := m * orthLambdaMin G / (2 * C_min)
  have hc₁_pos : 0 < c₁ := by positivity
  let c₂ : ℝ := c_ε * K_S ^ 2
  let u : ℕ → ℝ := fun n ↦
    ∫ ω, lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) ∂μProb
  have hPhi_nn : ∀ n ω, 0 ≤ lyapPhi (hTilde c ε μ ν vStar)
      (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) := fun n ω ↦ by
    rw [lyapPhi_def]
    exact mul_nonneg (hTilde_nonneg c ε μ ν hvStar_min _) (Real.exp_pos _).le
  let N_rec : ℕ := max n₀ N₁
  have hrec : ∀ n ≥ N_rec,
      u (n + 1) ≤ (1 - c₁ * (n : ℝ) ^ (-(1 - α))) * u n + c₂ * (n : ℝ) ^ (-2 * (1 - α - β)) :=
    fun n hn ↦ by
      have hn_n0 : n₀ ≤ n := (le_max_left n₀ N₁).trans hn
      have hn_N1 : N₁ ≤ n := (le_max_right n₀ N₁).trans hn
      have hn1 : 1 ≤ n := h1N₁.trans hn_N1
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hPhi_int_n := integrable_lyapPhi_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β
        hc_meas hc_int hX_meas hV0_meas hvStar_min hPhi0_int n
      have hPhi_int_np1 := integrable_lyapPhi_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β
        hc_meas hc_int hX_meas hV0_meas hvStar_min hPhi0_int (n + 1)
      have hdom_int : Integrable (fun ω ↦
          (1 - c₁ * (n : ℝ) ^ (-(1 - α))) *
            lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) +
          c₂ * (n : ℝ) ^ (-2 * (1 - α - β))) μProb :=
        (hPhi_int_n.const_mul _).add (integrable_const _)
      have hmono_ae : μProb[fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
          (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β (n + 1) ω)) | ℱ n] ≤ᵐ[μProb]
          fun ω ↦ (1 - c₁ * (n : ℝ) ^ (-(1 - α))) *
            lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) +
          c₂ * (n : ℝ) ^ (-2 * (1 - α - β)) := by
        filter_upwards [hcond_step n hn_n0] with ω hω
        have hmin_ge : (C_min * (n : ℝ))⁻¹ ≤ eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
          have h1 := eigMin_sgnS_inv_ge hJ c ε hν hν_sum Xseq V₀ α hγ.le β hβ0 n ω
          have hden : 1 + (4 + 2 * γ * Mν) * (n : ℝ) ≤ C_min * (n : ℝ) := by
            dsimp only [C_min]; nlinarith [hn_ge1]
          exact (inv_anti₀ (by positivity) hden).trans h1
        have hcoeff_ge : c₁ * (n : ℝ) ^ (-(1 - α)) ≤
            (m * (n : ℝ) ^ α * orthLambdaMin G * eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2 := by
          have hrp : (n : ℝ) ^ (-(1 - α)) = (n : ℝ) ^ α * (n : ℝ)⁻¹ := by
            rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv]
          rw [hrp]
          calc c₁ * ((n : ℝ) ^ α * (n : ℝ)⁻¹)
              = (m * (n : ℝ) ^ α * orthLambdaMin G * (C_min * (n : ℝ))⁻¹) / 2 := by
                dsimp only [c₁]; field_simp [hC_min_pos.ne', hn_pos.ne']
            _ ≤ (m * (n : ℝ) ^ α * orthLambdaMin G * eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmin_ge (by positivity)) (by norm_num)
        have hSn_inv_psd := (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef
        have hPn_psd : (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J).PosSemidef := by
          have hP : (projJ J)ᴴ = projJ J := (isHermitian_projJ (J := J)).eq
          have h1 := hSn_inv_psd.conjTranspose_mul_mul_same (projJ J)
          rwa [hP] at h1
        have hPn_le : eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤
            K_S * (n : ℝ) ^ (-(1 - β)) :=
          (eigMax_projJ_conj_le hJ hSn_inv_psd).trans (hKS_le n hn_N1 ω)
        have hPn_sq : (eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ≤
            K_S ^ 2 * (n : ℝ) ^ (-2 * (1 - β)) := by
          have h1 := pow_le_pow_left₀ (eigMax_nonneg_of_posSemidef hJ hPn_psd) hPn_le 2
          refine h1.trans_eq ?_
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 - β))) 2, ← Real.rpow_mul hn_pos.le]
          congr 2; ring
        have hdrift : c_ε * (n : ℝ) ^ (2 * α) *
            (eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ≤
            c₂ * (n : ℝ) ^ (-2 * (1 - α - β)) := by
          have hrp : (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * (1 - β)) =
              (n : ℝ) ^ (-2 * (1 - α - β)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          calc c_ε * (n : ℝ) ^ (2 * α) *
                (eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2
              ≤ c_ε * (n : ℝ) ^ (2 * α) * (K_S ^ 2 * (n : ℝ) ^ (-2 * (1 - β))) :=
                mul_le_mul_of_nonneg_left hPn_sq (by positivity)
            _ = c₂ * ((n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * (1 - β))) := by
                dsimp only [c₂]; ring
            _ = c₂ * (n : ℝ) ^ (-2 * (1 - α - β)) := by rw [hrp]
        have hlin_le : (1 - (m * (n : ℝ) ^ α * orthLambdaMin G *
            eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2) *
            lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) ≤
            (1 - c₁ * (n : ℝ) ^ (-(1 - α))) *
            lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β n ω)) :=
          mul_le_mul_of_nonneg_right (by linarith) (hPhi_nn n ω)
        exact hω.trans (add_le_add hlin_le hdrift)
      have hint_mono := integral_mono_ae integrable_condExp hdom_int hmono_ae
      rw [integral_condExp (ℱ.le n), integral_add (hPhi_int_n.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_mono
      exact hint_mono
  have hrec' : ∀ n ≥ N_rec, u (n + 1) ≤ (1 - c₁ * (n : ℝ) ^ (-(1 - α))) * u n +
      c₂ * (n : ℝ) ^ (-(2 * (1 - α - β))) := fun n hn ↦ by
    simpa only [neg_mul] using hrec n hn
  have hb_gt : 1 - α < 2 * (1 - α - β) := by linarith
  obtain ⟨C_Φ, hC_Φ_pos, hC_Φ⟩ :=
    rpow_recursion_bound hα0 (by linarith : α < 1) hc₁_pos hb_gt hrec'
  obtain ⟨C_v, hCv_pos, hCv⟩ := norm_sgnV_sub_sq_le_lyapPhi c hε μ hν hν_sum hc_int Xseq V₀ α γ β
    hV0_orth hvStar_orth hvStar_min hGpos
  refine ⟨C_v * C_Φ, mul_pos hCv_pos hC_Φ_pos, fun n hn ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hV_int := integrable_norm_sgnV_sub_sq c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
    hX_meas hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int n
  have hPhi_int := integrable_lyapPhi_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int
    hX_meas hV0_meas hvStar_min hPhi0_int n
  have hint_le : ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb ≤ C_v * u n := by
    have h1 := integral_mono hV_int (hPhi_int.const_mul C_v) (hCv n)
    rwa [integral_const_mul] at h1
  have hexp_le : (n : ℝ) ^ (1 - 2 * (α + β)) ≤ (n : ℝ) ^ (2 * (1 - α - β) - (1 - α)) := by
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    linarith
  have hdiv_le : C_Φ / (n : ℝ) ^ (2 * (1 - α - β) - (1 - α)) ≤
      C_Φ / (n : ℝ) ^ (1 - 2 * (α + β)) :=
    div_le_div_of_nonneg_left hC_Φ_pos.le (Real.rpow_pos_of_pos hn_pos _) hexp_le
  calc ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb
      ≤ C_v * u n := hint_le
    _ ≤ C_v * (C_Φ / (n : ℝ) ^ (2 * (1 - α - β) - (1 - α))) :=
        mul_le_mul_of_nonneg_left (hC_Φ n hn) hCv_pos.le
    _ ≤ C_v * (C_Φ / (n : ℝ) ^ (1 - 2 * (α + β))) :=
        mul_le_mul_of_nonneg_left hdiv_le hCv_pos.le
    _ = (C_v * C_Φ) / (n : ℝ) ^ (1 - 2 * (α + β)) := by ring

end PreliminaryRates

/-! ### 3. Step 2a: Preconditioner Frobenius Rate (`\eqref{eq:nonasymp1}` Part 2) -/

section PreconditionerFrobeniusRate

/-- Empirical average of rank-one stochastic gradient outer products `Σ̄_n`. -/
noncomputable def sgnSigmaBar {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n,
    Matrix.vecMulVec
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp

/-- Defining equation for `sgnSigmaBar`. -/
theorem sgnSigmaBar_def {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnSigmaBar c ε ν Xseq V₀ α γ β n ω =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n,
        Matrix.vecMulVec
          (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
          (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp := by
  rfl

private def frobInner {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  ∑ i : Fin J, ∑ j : Fin J, A i j * B i j

private lemma frobInner_sq_self {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    frobInner A A = ‖A‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_eq_sqrt_sum_sq]
  have hnn : 0 ≤ ∑ i : Fin J, ∑ j : Fin J, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnn]
  simp only [frobInner, sq]

private lemma frobenius_norm_add_sq {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * frobInner A B + ‖B‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← frobInner_sq_self (A + B), ← frobInner_sq_self A, ← frobInner_sq_self B]
  simp only [frobInner, Matrix.add_apply]
  have hex : ∀ i j : Fin J, (A i j + B i j) * (A i j + B i j) =
      A i j * A i j + 2 * (A i j * B i j) + B i j * B i j := fun _ _ ↦ by ring
  simp_rw [hex, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma abs_frobInner_le {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    |frobInner A B| ≤ ‖A‖ * ‖B‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : (frobInner A B) ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    have hflat : frobInner A B = ∑ p : Fin J × Fin J, A p.1 p.2 * B p.1 p.2 := by
      simpa only [frobInner] using
        (Fintype.sum_prod_type (fun p : Fin J × Fin J ↦ A p.1 p.2 * B p.1 p.2)).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J × Fin J))
      (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
    rw [← hflat] at hcs
    have hA : ∑ p : Fin J × Fin J, A p.1 p.2 ^ 2 = ‖A‖ ^ 2 := by
      rw [← frobInner_sq_self A, Fintype.sum_prod_type]
      simp only [frobInner, sq]
    have hB : ∑ p : Fin J × Fin J, B p.1 p.2 ^ 2 = ‖B‖ ^ 2 := by
      rw [← frobInner_sq_self B, Fintype.sum_prod_type]
      simp only [frobInner, sq]
    rw [hA, hB, ← mul_pow] at hcs
    exact hcs
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (by simpa [sq_abs] using hsq)

private lemma sgnSBar_eq_add_sgnSigmaBar {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnSBar c ε ν Xseq V₀ α γ β n ω =
      (n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ) +
      (n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n +
      sgnSigmaBar c ε ν Xseq V₀ α γ β n ω := by
  rw [sgnSBar_def, sgnS_eq_one_add_sum, sgnSigmaBar, smul_add, smul_add]
  abel

private lemma sgnSigmaBar_succ {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    let Gstep := Matrix.vecMulVec
      (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp
      (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp
    sgnSigmaBar c ε ν Xseq V₀ α γ β (n + 1) ω =
      sgnSigmaBar c ε ν Xseq V₀ α γ β n ω +
        ((n : ℝ) + 1)⁻¹ • (Gstep - sgnSigmaBar c ε ν Xseq V₀ α γ β n ω) := by
  dsimp only
  simp only [sgnSigmaBar, Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.add_sub_cancel]
  rcases n with _ | k
  · simp
  · have hn_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnp1_ne : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    ext i j
    simp only [Nat.cast_add, Nat.cast_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
    field_simp [hn_ne, hnp1_ne]
    ring

private lemma frobenius_norm_sgnSigmaBar_le {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ) (n : ℕ) (ω : Ω) :
    open scoped Matrix.Norms.Frobenius in
    ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω‖ ≤ 4 := by
  open scoped Matrix.Norms.Frobenius in
  rcases n with _ | k
  · simp [sgnSigmaBar]
  · have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hterm : ∀ m ∈ Finset.Icc 1 (k + 1),
        ‖Matrix.vecMulVec
          (gradhEps c ε ν (Xseq m ω) (sgnV c ε ν Xseq V₀ α γ β (m - 1) ω)).ofLp
          (gradhEps c ε ν (Xseq m ω) (sgnV c ε ν Xseq V₀ α γ β (m - 1) ω)).ofLp‖ ≤ 4 :=
      fun m _ ↦ by
        rw [frobenius_norm_vecMulVec_self]
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_gradhEps_le c ε hν hν_sum (Xseq m ω) (sgnV c ε ν Xseq V₀ α γ β (m - 1) ω)) 2
        linarith
    rw [sgnSigmaBar, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (((k + 1 : ℕ) : ℝ))⁻¹ * ‖∑ m ∈ Finset.Icc 1 (k + 1),
            Matrix.vecMulVec
              (gradhEps c ε ν (Xseq m ω) (sgnV c ε ν Xseq V₀ α γ β (m - 1) ω)).ofLp
              (gradhEps c ε ν (Xseq m ω) (sgnV c ε ν Xseq V₀ α γ β (m - 1) ω)).ofLp‖
        ≤ (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ m ∈ Finset.Icc 1 (k + 1),
            ‖Matrix.vecMulVec
              (gradhEps c ε ν (Xseq m ω) (sgnV c ε ν Xseq V₀ α γ β (m - 1) ω)).ofLp
              (gradhEps c ε ν (Xseq m ω) (sgnV c ε ν Xseq V₀ α γ β (m - 1) ω)).ofLp‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ _m ∈ Finset.Icc 1 (k + 1), (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hn_pos.le)
      _ = 4 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : k + 1 + 1 - 1 = k + 1 := by omega
          rw [hcard]
          field_simp [hn_pos.ne']

private lemma measurable_of_eval_matrix_sub {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A : Ω → Matrix (Fin J) (Fin J) ℝ} (h : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) :
    Measurable[m] A :=
  Measurable.of_eval_matrix _ h

private lemma measurable_eval_matrix_sub {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) (i j : Fin J) :
    Measurable[m] (fun ω ↦ A ω i j) :=
  hA.eval_matrix (i := i) (j := j)

private lemma measurable_sgnSigmaBar {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (n : ℕ) :
    Measurable[ℱ n] (sgnSigmaBar c ε ν Xseq V₀ α γ β n) := by
  have hadpV := adapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  refine measurable_of_eval_matrix_sub fun i j ↦ ?_
  simp only [sgnSigmaBar, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 n) fun k hk ↦ ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hXk : Measurable[ℱ n] (Xseq k) := by
    have h1 := (hX_meas (k - 1)).mono (ℱ.mono (by omega : k - 1 + 1 ≤ n)) le_rfl
    rwa [Nat.sub_add_cancel hk1] at h1
  have hVk : Measurable[ℱ n] (sgnV c ε ν Xseq V₀ α γ β (k - 1)) :=
    (hadpV (k - 1)).mono (ℱ.mono (by omega : k - 1 ≤ n)) le_rfl
  have hg := measurable_gradhEps_comp c ε ν hc_meas hXk hVk
  exact ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) i).measurable.comp hg).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hg)

private lemma integrable_frobenius_sq_sgnSigmaBar_sub {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (vStar : EuclideanSpace ℝ (Fin J)) (n : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    Integrable (fun ω ↦ ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2)
      μProb := by
  open scoped Matrix.Norms.Frobenius in
  let G := gradCov c ε μ ν vStar
  have hm_sig := (measurable_sgnSigmaBar c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n).mono
    (ℱ.le n) le_rfl
  have hmeas : StronglyMeasurable (fun ω ↦ ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2) := by
    have heq : (fun ω ↦ ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2) =
        fun ω ↦ ∑ i : Fin J, ∑ j : Fin J, (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω i j - G i j) ^ 2 :=
      funext fun ω ↦ by rw [← frobInner_sq_self]; simp only [frobInner, Matrix.sub_apply, sq]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact (((hm_sig.eval_matrix (i := i) (j := j)).sub_const (G i j)).pow_const
      2).stronglyMeasurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((4 + ‖G‖) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - G‖ ≤ 4 + ‖G‖ :=
    (norm_sub_le _ _).trans
      (add_le_add (frobenius_norm_sgnSigmaBar_le c ε hν hν_sum Xseq V₀ α γ β n ω) le_rfl)
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Integrability of `‖S̄_n - G_*‖_F²`. -/
theorem integrable_frobenius_sq_sgnSBar_sub {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (vStar : EuclideanSpace ℝ (Fin J)) (n : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    Integrable (fun ω ↦ ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2) μProb := by
  open scoped Matrix.Norms.Frobenius in
  let G := gradCov c ε μ ν vStar
  have hadpS := (adapted_sgnS c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n).mono (ℱ.le n) le_rfl
  have hmeas : StronglyMeasurable (fun ω ↦ ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2) := by
    have heq : (fun ω ↦ ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2) =
        fun ω ↦ ∑ i : Fin J, ∑ j : Fin J, (sgnSBar c ε ν Xseq V₀ α γ β n ω i j - G i j) ^ 2 :=
      funext fun ω ↦ by rw [← frobInner_sq_self]; simp only [frobInner, Matrix.sub_apply, sq]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hm : Measurable (fun ω ↦ sgnSBar c ε ν Xseq V₀ α γ β n ω i j) := by
      simp only [sgnSBar_def, Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.mul (hadpS.eval_matrix (i := i) (j := j))
    exact ((hm.sub_const (G i j)).pow_const 2).stronglyMeasurable
  let R₀ : ℝ := ‖(n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ)‖ +
    ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ + 4 + ‖G‖
  refine Integrable.of_bound hmeas.aestronglyMeasurable (R₀ ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - G‖ ≤ R₀ := by
    rw [sgnSBar_eq_add_sgnSigmaBar]
    have h1 := norm_sub_le ((n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ) +
      (n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n + sgnSigmaBar c ε ν Xseq V₀ α γ β n ω) G
    have h2 := norm_add_le ((n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ) +
      (n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω)
    have h3 := norm_add_le ((n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ))
      ((n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n)
    have h4 := frobenius_norm_sgnSigmaBar_le c ε hν hν_sum Xseq V₀ α γ β n ω
    linarith
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

private lemma frobenius_norm_gradCov_le_four {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    open scoped Matrix.Norms.Frobenius in
    ‖gradCov c ε μ ν v‖ ≤ 4 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_eq_sqrt_sum_sq]
  have hg_m := (integrable_gradhEps c ε μ hν hν_sum hc_meas v).aestronglyMeasurable
  have hcomp_bd : ∀ (x : X) (i : Fin J), |(gradhEps c ε ν x v).ofLp i| ≤ 2 := fun x i ↦
    (PiLp.norm_apply_le _ i).trans (norm_gradhEps_le c ε hν hν_sum x v)
  have hf_int : ∀ i j : Fin J,
      Integrable (fun x ↦ (gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) μ :=
    fun i j ↦ by
      have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg_m
      have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hg_m
      refine Integrable.of_bound (hi.mul hj) 4 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hcomp_bd x i, hcomp_bd x j, abs_nonneg ((gradhEps c ε ν x v).ofLp i),
        abs_nonneg ((gradhEps c ε ν x v).ofLp j)]
  have hf_sq_int : ∀ i j : Fin J,
      Integrable (fun x ↦ ((gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) ^ 2) μ :=
    fun i j ↦ by
      have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg_m
      have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hg_m
      refine Integrable.of_bound ((hi.mul hj).pow 2) 16 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have h1 : (gradhEps c ε ν x v).ofLp i ^ 2 ≤ 4 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hcomp_bd x i) 2
        rw [sq_abs] at hsq; linarith
      have h2 : (gradhEps c ε ν x v).ofLp j ^ 2 ≤ 4 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hcomp_bd x j) 2
        rw [sq_abs] at hsq; linarith
      nlinarith [sq_nonneg ((gradhEps c ε ν x v).ofLp i), sq_nonneg ((gradhEps c ε ν x v).ofLp j)]
  have hentry : ∀ i j : Fin J, (gradCov c ε μ ν v i j) ^ 2 ≤
      ∫ x, ((gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) ^ 2 ∂μ := fun i j ↦ by
    rw [gradCov_apply]
    have h1 : |∫ x, (gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j ∂μ| ≤
        ∫ x, |(gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j| ∂μ :=
      abs_integral_le_integral_abs
    have h2 : (∫ x, (gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j ∂μ) ^ 2 ≤
        (∫ x, |(gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j| ∂μ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact h2.trans (sq_integral_abs_le_integral_sq (hf_int i j) (hf_sq_int i j))
  have hsum_le : ∑ i : Fin J, ∑ j : Fin J, (gradCov c ε μ ν v i j) ^ 2 ≤ 16 := by
    calc ∑ i : Fin J, ∑ j : Fin J, (gradCov c ε μ ν v i j) ^ 2
        ≤ ∑ i : Fin J, ∑ j : Fin J,
            ∫ x, ((gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) ^ 2 ∂μ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ∫ x, ∑ i : Fin J, ∑ j : Fin J,
            ((gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) ^ 2 ∂μ := by
          rw [integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hf_sq_int i j]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (integral_finsetSum Finset.univ fun j _ ↦ hf_sq_int i j).symm
      _ ≤ ∫ _x : X, (16 : ℝ) ∂μ := by
          refine integral_mono
            (integrable_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ hf_sq_int i j)
            (integrable_const 16) fun x ↦ ?_
          have hfac : ∑ i : Fin J, ∑ j : Fin J,
              ((gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j) ^ 2 =
              (‖gradhEps c ε ν x v‖ ^ 2) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq,
              Real.norm_eq_abs, sq_abs, sq]
          rw [hfac]
          have hn2 : ‖gradhEps c ε ν x v‖ ^ 2 ≤ 4 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_gradhEps_le c ε hν hν_sum x v) 2
            linarith
          nlinarith [sq_nonneg ‖gradhEps c ε ν x v‖]
      _ = 16 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (gradCov c ε μ ν v i j) ^ 2)
      ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hsum_le
    _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Non-asymptotic Frobenius MSE rate for the empirical gradient covariance average `Σ̄_n`:
`E[‖Σ̄_n - G_*‖_F²] ≤ C_Sig / n^{1 - 2(α + β)}` for all `n ≥ 1`. -/
theorem sgnSigmaBar_mse_rate {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ4 : 4 * β < 1 - 2 * α)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    open scoped Matrix.Norms.Frobenius in
    ∃ C_Sig > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 ∂μProb ≤
        C_Sig / (n : ℝ) ^ (1 - 2 * (α + β)) := by
  open scoped Matrix.Norms.Frobenius in
  let G := gradCov c ε μ ν vStar
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  obtain ⟨C_V, hCV_pos, hCV⟩ := lyapPhi_and_norm_sq_prelim_rate c hε μProb μ hν hν_sum Xseq V₀
    hα0 hα1 hβ0 hαβ4 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth
    hvStar_min hGpos hPhi0_int
  let v : ℕ → ℝ := fun n ↦ ∫ ω, ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - G‖ ^ 2 ∂μProb
  have hv_nn : ∀ n, 0 ≤ v n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let r : ℝ := 1 - 2 * (α + β)
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let c₂ : ℝ := (16 * (J : ℝ) / ε ^ 2) * C_V
  have hc₂_nn : 0 ≤ c₂ := by positivity
  have hadpV := adapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hcont_G : Continuous (gradCov c ε μ ν) := continuous_gradCov c hε μ hν hν_sum hc_aem
  have hrec : ∀ n ≥ 1, v (n + 1) ≤ (1 - 1 / (n + 1 : ℝ)) * v n +
      64 / ((n + 1 : ℝ) ^ 2) + c₂ / ((n + 1 : ℝ) * (n : ℝ) ^ r) := fun n hn1 ↦ by
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let Δ : Ω → Matrix (Fin J) (Fin J) ℝ := fun ω ↦ sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - G
    let Gstep : Ω → Matrix (Fin J) (Fin J) ℝ := fun ω ↦
      Matrix.vecMulVec
        (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp
        (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp
    let D : Ω → Matrix (Fin J) (Fin J) ℝ := fun ω ↦
      Gstep ω - sgnSigmaBar c ε ν Xseq V₀ α γ β n ω
    have hΔ_meas : Measurable[ℱ n] Δ :=
      (measurable_sgnSigmaBar c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n).sub_const G
    have hGstep_bdd : ∀ ω, ‖Gstep ω‖ ≤ 4 := fun ω ↦ by
      dsimp only [Gstep]
      rw [frobenius_norm_vecMulVec_self]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_gradhEps_le c ε hν hν_sum (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)) 2
      linarith
    have hD_bdd : ∀ ω, ‖D ω‖ ^ 2 ≤ 64 := fun ω ↦ by
      have h1 : ‖D ω‖ ≤ 8 := by
        calc ‖Gstep ω - sgnSigmaBar c ε ν Xseq V₀ α γ β n ω‖
            ≤ ‖Gstep ω‖ + ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω‖ := norm_sub_le _ _
          _ ≤ 4 + 4 := add_le_add (hGstep_bdd ω)
              (frobenius_norm_sgnSigmaBar_le c ε hν hν_sum Xseq V₀ α γ β n ω)
          _ = 8 := by norm_num
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    have hΔ_bdd : ∀ ω, ‖Δ ω‖ ≤ 4 + ‖G‖ := fun ω ↦
      (norm_sub_le _ _).trans
        (add_le_add (frobenius_norm_sgnSigmaBar_le c ε hν hν_sum Xseq V₀ α γ β n ω) le_rfl)
    have hexpand : ∀ ω, ‖sgnSigmaBar c ε ν Xseq V₀ α γ β (n + 1) ω - G‖ ^ 2 =
        ‖Δ ω‖ ^ 2 + (2 / ((n : ℝ) + 1)) * frobInner (Δ ω) (D ω) +
          (((n : ℝ) + 1) ^ 2)⁻¹ * ‖D ω‖ ^ 2 := fun ω ↦ by
      have hsucc : sgnSigmaBar c ε ν Xseq V₀ α γ β (n + 1) ω - G =
          Δ ω + ((n : ℝ) + 1)⁻¹ • D ω := by
        rw [sgnSigmaBar_succ]; dsimp only [Δ, D, Gstep]; abel
      rw [hsucc, frobenius_norm_add_sq]
      have hsm_in : frobInner (Δ ω) (((n : ℝ) + 1)⁻¹ • D ω) =
          ((n : ℝ) + 1)⁻¹ * frobInner (Δ ω) (D ω) := by
        simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hsm_sq : ‖((n : ℝ) + 1)⁻¹ • D ω‖ ^ 2 = (((n : ℝ) + 1) ^ 2)⁻¹ * ‖D ω‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnp1_pos.le), mul_pow,
          inv_pow]
      rw [hsm_in, hsm_sq]
      ring
    let F : X → EuclideanSpace ℝ (Fin J) × Matrix (Fin J) (Fin J) ℝ → ℝ :=
      fun x p ↦ ∑ i : Fin J, ∑ j : Fin J,
        p.2 i j * ((gradhEps c ε ν x p.1).ofLp i * (gradhEps c ε ν x p.1).ofLp j)
    have hF_meas : Measurable (Function.uncurry F) := by
      let Z := X × (EuclideanSpace ℝ (Fin J) × Matrix (Fin J) (Fin J) ℝ)
      have hg := measurable_gradhEps_comp c ε ν hc_meas
        (measurable_fst : Measurable (fun z : Z ↦ z.1))
        (measurable_fst.comp (measurable_snd : Measurable (fun z : Z ↦ z.2)))
      refine Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hp2 : Measurable (fun z : Z ↦ z.2.2 i j) :=
        (Matrix.measurable_apply (i := i) (j := j)).comp (measurable_snd.comp measurable_snd)
      exact hp2.mul (((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) i).measurable.comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hg))
    have hFG_int : Integrable (fun ω ↦ F (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω, Δ ω))
        μProb := by
      have hsm : Measurable (fun ω ↦ F (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω, Δ ω)) :=
        hF_meas.comp (((hX_meas n).mono (ℱ.le (n + 1)) le_rfl).prodMk
          (((hadpV n).mono (ℱ.le n) le_rfl).prodMk (hΔ_meas.mono (ℱ.le n) le_rfl)))
      refine Integrable.of_bound hsm.stronglyMeasurable.aestronglyMeasurable
        ((4 + ‖G‖) * 4) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have hcs := abs_frobInner_le (Δ ω) (Gstep ω)
      change |frobInner (Δ ω) (Gstep ω)| ≤ (4 + ‖G‖) * 4
      exact hcs.trans (mul_le_mul (hΔ_bdd ω) (hGstep_bdd ω) (norm_nonneg _) (by positivity))
    have hΔSig_sm : StronglyMeasurable[ℱ n]
        (fun ω ↦ frobInner (Δ ω) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω)) := by
      have hm : Measurable[ℱ n] (fun ω ↦ frobInner (Δ ω) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω)) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_eval_matrix_sub hΔ_meas i j).mul
            (measurable_eval_matrix_sub
              (measurable_sgnSigmaBar c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n) i j)
      exact hm.stronglyMeasurable
    have hΔSig_int : Integrable
        (fun ω ↦ frobInner (Δ ω) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω)) μProb := by
      refine Integrable.of_bound (hΔSig_sm.mono (ℱ.le n)).aestronglyMeasurable ((4 + ‖G‖) * 4)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_frobInner_le _ _).trans (mul_le_mul (hΔ_bdd ω)
        (frobenius_norm_sgnSigmaBar_le c ε hν hν_sum Xseq V₀ α γ β n ω) (norm_nonneg _)
        (by positivity))
    have hD_int : Integrable (fun ω ↦ frobInner (Δ ω) (D ω)) μProb := by
      have heq : (fun ω ↦ frobInner (Δ ω) (D ω)) = fun ω ↦
          F (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω, Δ ω) -
            frobInner (Δ ω) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω) := by
        ext ω
        simp only [F, frobInner, D, Gstep, Matrix.sub_apply, Matrix.vecMulVec_apply, mul_sub,
          Finset.sum_sub_distrib]
      rw [heq]
      exact hFG_int.sub hΔSig_int
    have hcond_F := condExp_comp_of_indep (ℱ.le n) ((hX_meas n).mono (ℱ.le (n + 1)) le_rfl)
      (hX_law n) (hX_indep n) ((hadpV n).prodMk hΔ_meas) hF_meas hFG_int
    have hF_exp : ∀ ω, ∫ x, F x (sgnV c ε ν Xseq V₀ α γ β n ω, Δ ω) ∂μ =
        frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω)) := fun ω ↦ by
      have hint_ij : ∀ i j : Fin J, Integrable (fun x ↦ Δ ω i j *
          ((gradhEps c ε ν x (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp i *
            (gradhEps c ε ν x (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp j)) μ := fun i j ↦ by
        have hg_m := (integrable_gradhEps c ε μ hν hν_sum hc_aem
          (sgnV c ε ν Xseq V₀ α γ β n ω)).aestronglyMeasurable
        have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg_m
        have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hg_m
        refine Integrable.of_bound ((aestronglyMeasurable_const).mul (hi.mul hj))
          (|Δ ω i j| * 4) (ae_of_all _ fun x ↦ ?_)
        have hb := norm_gradhEps_le c ε hν hν_sum x (sgnV c ε ν Xseq V₀ α γ β n ω)
        have h1 : |(gradhEps c ε ν x (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp i| ≤ 2 :=
          (PiLp.norm_apply_le _ i).trans hb
        have h2 : |(gradhEps c ε ν x (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp j| ≤ 2 :=
          (PiLp.norm_apply_le _ j).trans hb
        have hprod : |(gradhEps c ε ν x (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp i| *
            |(gradhEps c ε ν x (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp j| ≤ 4 := by
          nlinarith [abs_nonneg ((gradhEps c ε ν x (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp i),
            abs_nonneg ((gradhEps c ε ν x (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp j)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      simp only [F, frobInner, gradCov_apply]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hE_D : ∫ ω, frobInner (Δ ω) (D ω) ∂μProb =
        ∫ ω, (frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G) -
          ‖Δ ω‖ ^ 2) ∂μProb := by
      have heq_sub : (fun ω ↦ frobInner (Δ ω) (D ω)) = fun ω ↦
          F (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω, Δ ω) -
            frobInner (Δ ω) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω) := by
        ext ω
        simp only [F, frobInner, D, Gstep, Matrix.sub_apply, Matrix.vecMulVec_apply, mul_sub,
          Finset.sum_sub_distrib]
      rw [heq_sub, integral_sub hFG_int hΔSig_int, ← integral_condExp (ℱ.le n) (f := fun ω ↦
        F (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω, Δ ω)), integral_congr_ae hcond_F]
      simp_rw [hF_exp]
      have hFG_exp_int : Integrable (fun ω ↦
          frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))) μProb := by
        have hm : Measurable (fun ω ↦
            frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))) :=
          Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
            ((hΔ_meas.mono (ℱ.le n) le_rfl).eval_matrix (i := i) (j := j)).mul
              ((Continuous.matrix_elem hcont_G i j).measurable.comp
                ((hadpV n).mono (ℱ.le n) le_rfl))
        refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ((4 + ‖G‖) * 4)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        have hG_norm : ‖gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω)‖ ≤ 4 :=
          frobenius_norm_gradCov_le_four c ε μ hν hν_sum hc_aem
            (sgnV c ε ν Xseq V₀ α γ β n ω)
        exact (abs_frobInner_le _ _).trans
          (mul_le_mul (hΔ_bdd ω) hG_norm (norm_nonneg _) (by positivity))
      rw [← integral_sub hFG_exp_int hΔSig_int]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hdiff : frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω)) -
          frobInner (Δ ω) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω) =
          frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G) -
            frobInner (Δ ω) (Δ ω) := by
        simp only [frobInner, Δ, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      dsimp only
      rw [hdiff, frobInner_sq_self]
    have hΔ_sq_int : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) μProb :=
      integrable_frobenius_sq_sgnSigmaBar_sub c ε μProb μ hν hν_sum Xseq V₀ α γ β hc_meas hX_meas
        hV0_meas vStar n
    have hD_sq_int : Integrable (fun ω ↦ ‖D ω‖ ^ 2) μProb := by
      have hGstep_m : Measurable Gstep := by
        refine Measurable.of_eval_matrix _ fun i j ↦ ?_
        simp only [Gstep, Matrix.vecMulVec_apply]
        have hg := measurable_gradhEps_comp c ε ν hc_meas
          ((hX_meas n).mono (ℱ.le (n + 1)) le_rfl) ((hadpV n).mono (ℱ.le n) le_rfl)
        exact ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) i).measurable.comp hg).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hg)
      have hSig_m : Measurable (sgnSigmaBar c ε ν Xseq V₀ α γ β n) :=
        (measurable_sgnSigmaBar c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas n).mono (ℱ.le n)
          le_rfl
      have hD_m : Measurable D :=
        Measurable.of_eval_matrix _ fun i j ↦
          (hGstep_m.eval_matrix (i := i) (j := j)).sub (hSig_m.eval_matrix (i := i) (j := j))
      have hsm : StronglyMeasurable (fun ω ↦ ‖D ω‖ ^ 2) := by
        have heq : (fun ω ↦ ‖D ω‖ ^ 2) = fun ω ↦ ∑ i : Fin J, ∑ j : Fin J, (D ω i j) ^ 2 :=
          funext fun ω ↦ by rw [← frobInner_sq_self]; simp only [frobInner, sq]
        rw [heq]
        exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((hD_m.eval_matrix (i := i) (j := j)).pow_const 2).stronglyMeasurable
      refine Integrable.of_bound hsm.aestronglyMeasurable 64 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hD_bdd ω
    have hV_sq_int : Integrable (fun ω ↦ ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2) μProb :=
      integrable_norm_sgnV_sub_sq c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas hc_int hX_meas
        hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int n
    have hD_exp_le : 2 * ∫ ω, frobInner (Δ ω) (D ω) ∂μProb ≤
        (16 * (J : ℝ) / ε ^ 2) * ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb - v n := by
      rw [hE_D]
      have hlip_int : Integrable (fun ω ↦
          (16 * (J : ℝ) / ε ^ 2) * ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 - ‖Δ ω‖ ^ 2)
          μProb := (hV_sq_int.const_mul _).sub hΔ_sq_int
      have hFG_sub_int : Integrable (fun ω ↦
          frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G) - ‖Δ ω‖ ^ 2)
          μProb := by
        have h1 : Integrable (fun ω ↦
            frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω)) -
              frobInner (Δ ω) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω)) μProb := by
          have hm : Measurable (fun ω ↦
              frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))) :=
            Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
              ((hΔ_meas.mono (ℱ.le n) le_rfl).eval_matrix (i := i) (j := j)).mul
                ((Continuous.matrix_elem hcont_G i j).measurable.comp
                  ((hadpV n).mono (ℱ.le n) le_rfl))
          refine (Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable
            ((4 + ‖G‖) * 4) (ae_of_all _ fun ω ↦ ?_)).sub hΔSig_int
          rw [Real.norm_eq_abs]
          exact (abs_frobInner_le _ _).trans (mul_le_mul (hΔ_bdd ω)
            (frobenius_norm_gradCov_le_four c ε μ hν hν_sum hc_aem _)
            (norm_nonneg _) (by positivity))
        refine h1.congr (ae_of_all _ fun ω ↦ ?_)
        have hdiff : frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω)) -
            frobInner (Δ ω) (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω) =
            frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G) -
              frobInner (Δ ω) (Δ ω) := by
          simp only [frobInner, Δ, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
          ring
        dsimp only
        rw [hdiff, frobInner_sq_self]
      have hmono := integral_mono (hFG_sub_int.const_mul 2) hlip_int fun ω ↦ by
        have hcs : frobInner (Δ ω) (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G) ≤
            ‖Δ ω‖ * ‖gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G‖ :=
          (le_abs_self _).trans (abs_frobInner_le _ _)
        have hyoung : 2 * (‖Δ ω‖ * ‖gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G‖) ≤
            ‖Δ ω‖ ^ 2 + ‖gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G‖ ^ 2 := by
          nlinarith [sq_nonneg (‖Δ ω‖ - ‖gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G‖)]
        have hlip := frobenius_norm_gradCov_sub_le c hε μ hν hν_sum hc_aem vStar
          (sgnV c ε ν Xseq V₀ α γ β n ω)
        have hlip_sq : ‖gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - G‖ ^ 2 ≤
            (16 * (J : ℝ) / ε ^ 2) * ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
          refine h1.trans_eq ?_
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg J)]
          ring
        linarith
      rw [integral_const_mul, integral_sub (hV_sq_int.const_mul _) hΔ_sq_int,
        integral_const_mul] at hmono
      exact hmono
    have hD_sq_exp : ∫ ω, ‖D ω‖ ^ 2 ∂μProb ≤ 64 := by
      calc ∫ ω, ‖D ω‖ ^ 2 ∂μProb ≤ ∫ _ω : Ω, (64 : ℝ) ∂μProb :=
            integral_mono hD_sq_int (integrable_const 64) hD_bdd
        _ = 64 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hv_eq : v (n + 1) = v n + (2 / ((n : ℝ) + 1)) * ∫ ω, frobInner (Δ ω) (D ω) ∂μProb +
        (((n : ℝ) + 1) ^ 2)⁻¹ * ∫ ω, ‖D ω‖ ^ 2 ∂μProb := by
      dsimp only [v]
      simp_rw [hexpand]
      have h12 : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2 + (2 / ((n : ℝ) + 1)) * frobInner (Δ ω) (D ω))
          μProb := hΔ_sq_int.add (hD_int.const_mul _)
      rw [integral_add h12 (hD_sq_int.const_mul _), integral_add hΔ_sq_int (hD_int.const_mul _),
        integral_const_mul, integral_const_mul]
    have hterm1 : (2 / ((n : ℝ) + 1)) * ∫ ω, frobInner (Δ ω) (D ω) ∂μProb ≤
        -(1 / ((n : ℝ) + 1)) * v n + c₂ / (((n : ℝ) + 1) * (n : ℝ) ^ r) := by
      have h1 : (2 / ((n : ℝ) + 1)) * ∫ ω, frobInner (Δ ω) (D ω) ∂μProb =
          ((n : ℝ) + 1)⁻¹ * (2 * ∫ ω, frobInner (Δ ω) (D ω) ∂μProb) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hD_exp_le (inv_nonneg.mpr hnp1_pos.le)
      have h3 : (16 * (J : ℝ) / ε ^ 2) * ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb ≤
          c₂ / (n : ℝ) ^ r := by
        have hCV_n := hCV n hn1
        dsimp only [c₂, r]
        calc (16 * (J : ℝ) / ε ^ 2) * ∫ ω, ‖sgnV c ε ν Xseq V₀ α γ β n ω - vStar‖ ^ 2 ∂μProb
            ≤ (16 * (J : ℝ) / ε ^ 2) * (C_V / (n : ℝ) ^ (1 - 2 * (α + β))) :=
              mul_le_mul_of_nonneg_left hCV_n (by positivity)
          _ = (16 * (J : ℝ) / ε ^ 2) * C_V / (n : ℝ) ^ (1 - 2 * (α + β)) := by ring
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hnp1_pos.le)
      have h5 : ((n : ℝ) + 1)⁻¹ * (c₂ / (n : ℝ) ^ r) = c₂ / (((n : ℝ) + 1) * (n : ℝ) ^ r) := by
        have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) r
        field_simp [hnp1_pos.ne', hnr_pos.ne']
      have h6 : ((n : ℝ) + 1)⁻¹ * v n = (1 / ((n : ℝ) + 1)) * v n := by ring
      linarith
    have hterm2 : (((n : ℝ) + 1) ^ 2)⁻¹ * ∫ ω, ‖D ω‖ ^ 2 ∂μProb ≤ 64 / ((n : ℝ) + 1) ^ 2 := by
      calc (((n : ℝ) + 1) ^ 2)⁻¹ * ∫ ω, ‖D ω‖ ^ 2 ∂μProb
          ≤ (((n : ℝ) + 1) ^ 2)⁻¹ * 64 :=
            mul_le_mul_of_nonneg_left hD_sq_exp (inv_nonneg.mpr (sq_nonneg _))
        _ = 64 / ((n : ℝ) + 1) ^ 2 := by ring
    linarith
  exact cesaro_recursion_bound hv_nn hr0 hr1 (by norm_num : (0 : ℝ) ≤ 64) hc₂_nn hrec

/-- **Preconditioner Frobenius MSE rate (`\eqref{eq:ratebarSn}`, `\eqref{eq:nonasymp1}` part 2)**:
for `0 < α < 1/2`, `0 ≤ β`, `4β < 1 - 2α`, and `0 < γ`, there exists `C_S > 0` such that
`E[‖S̄_n - G_*‖_F²] ≤ C_S / n^{2β}` for all `n ≥ 1`. -/
theorem sgnSBar_mse_rate {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ4 : 4 * β < 1 - 2 * α)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    open scoped Matrix.Norms.Frobenius in
    ∃ C_S > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 ∂μProb ≤
        C_S / (n : ℝ) ^ (2 * β) := by
  open scoped Matrix.Norms.Frobenius in
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hβ1 : β < 1 := by linarith
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  obtain ⟨C_Sig, hCSig_pos, hCSig⟩ := sgnSigmaBar_mse_rate c hε μProb μ hν hν_sum Xseq V₀ hα0 hα1
    hβ0 hαβ4 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth hvStar_min
    hGpos hPhi0_int
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  let C_det : ℝ := Real.sqrt J + Real.sqrt J * γ * Mν / (1 - β)
  have hCdet_nn : 0 ≤ C_det := by positivity
  let C_S : ℝ := 2 * C_det ^ 2 + 2 * C_Sig
  have hCS_pos : 0 < C_S := by positivity
  have h1_frob : ‖(1 : Matrix (Fin J) (Fin J) ℝ)‖ = Real.sqrt J := by
    rw [frobenius_norm_eq_sqrt_sum_sq]
    congr 1
    have hrow : ∀ i : Fin J, ∑ j : Fin J, ((1 : Matrix (Fin J) (Fin J) ℝ) i j) ^ 2 = 1 :=
      fun i ↦ by
        have hite : ∀ j : Fin J, ((1 : Matrix (Fin J) (Fin J) ℝ) i j) ^ 2 =
            if i = j then 1 else 0 := fun j ↦ by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨C_S, hCS_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let D_n : Matrix (Fin J) (Fin J) ℝ :=
    (n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ) + (n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n
  have hDn_le : ‖D_n‖ ≤ C_det / (n : ℝ) ^ β := by
    have hterm1 : ‖(n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ)‖ ≤ Real.sqrt J / (n : ℝ) ^ β := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), h1_frob,
        inv_mul_eq_div]
      refine div_le_div_of_nonneg_left (Real.sqrt_nonneg J) (Real.rpow_pos_of_pos hn_pos β) ?_
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn_ge1 hβ1.le
    have hterm2 := frobenius_norm_inv_smul_sgnRegMatrix_le hJ (fun j ↦ (hν j).le) hγ.le hβ0 hβ1 hn
    calc ‖D_n‖ ≤ ‖(n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ)‖ +
            ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ := norm_add_le _ _
      _ ≤ Real.sqrt J / (n : ℝ) ^ β + (Real.sqrt J * γ * Mν / (1 - β)) / (n : ℝ) ^ β :=
          add_le_add hterm1 hterm2
      _ = C_det / (n : ℝ) ^ β := by dsimp only [C_det]; ring
  have hDn_sq : ‖D_n‖ ^ 2 ≤ C_det ^ 2 / (n : ℝ) ^ (2 * β) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hDn_le 2
    refine h1.trans_eq ?_
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ β) 2, ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  have hpt : ∀ ω, ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 ≤
      2 * (C_det ^ 2 / (n : ℝ) ^ (2 * β)) +
        2 * ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 := fun ω ↦ by
    have hsplit : sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar =
        D_n + (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar) := by
      rw [sgnSBar_eq_add_sgnSigmaBar]; dsimp only [D_n]; abel
    rw [hsplit]
    have htri := norm_add_le D_n (sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖D_n‖ - ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖),
      hDn_sq]
  have hS_int := integrable_frobenius_sq_sgnSBar_sub c ε μProb μ hν hν_sum Xseq V₀ α γ β hc_meas
    hX_meas hV0_meas vStar n
  have hSig_int := integrable_frobenius_sq_sgnSigmaBar_sub c ε μProb μ hν hν_sum Xseq V₀ α γ β
    hc_meas hX_meas hV0_meas vStar n
  have hint_le := integral_mono hS_int
    ((integrable_const (2 * (C_det ^ 2 / (n : ℝ) ^ (2 * β)))).add (hSig_int.const_mul 2)) hpt
  simp only [Pi.add_apply] at hint_le
  rw [integral_add (integrable_const _) (hSig_int.const_mul 2), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul] at hint_le
  have hexp : (n : ℝ) ^ (2 * β) ≤ (n : ℝ) ^ (1 - 2 * (α + β)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hSig_le : ∫ ω, ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 ∂μProb ≤
      C_Sig / (n : ℝ) ^ (2 * β) :=
    (hCSig n hn).trans (div_le_div_of_nonneg_left hCSig_pos.le (Real.rpow_pos_of_pos hn_pos _) hexp)
  calc ∫ ω, ‖sgnSBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 ∂μProb
      ≤ 2 * (C_det ^ 2 / (n : ℝ) ^ (2 * β)) +
          2 * ∫ ω, ‖sgnSigmaBar c ε ν Xseq V₀ α γ β n ω - gradCov c ε μ ν vStar‖ ^ 2 ∂μProb :=
        hint_le
    _ ≤ 2 * (C_det ^ 2 / (n : ℝ) ^ (2 * β)) + 2 * (C_Sig / (n : ℝ) ^ (2 * β)) := by linarith
    _ = C_S / (n : ℝ) ^ (2 * β) := by dsimp only [C_S]; ring

end PreconditionerFrobeniusRate

end Papers.arxiv_2107_05291
