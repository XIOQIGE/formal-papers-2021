module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05446.AdaptiveParametersAndRollouts

/-!
# Non-Constant Discrete Grönwall Bounds and Convergence Helpers (`arXiv:2105.05446`)

This module formalizes the non-constant discrete Grönwall product and exponential error bounds
from Section 4 (``) of Samala Rathan and Deepit Shah, *Construction and comparative
study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`), together with shared
quadratic shape-parameter, uniform-grid, and $h \to 0^+$ convergence helper lemmas reused by the
adaptive IMQ-RBF and IQ-RBF global convergence modules.

## Main declarations

* **Discrete Grönwall bounds (``)**:
  `Papers.arxiv_2105_05446.discreteGronwall_prod_le`,
  `Papers.arxiv_2105_05446.gronwallEnvelope_mono_right`,
  `Papers.arxiv_2105_05446.gronwallEnvelope_le_exp_mul`,
  `Papers.arxiv_2105_05446.discreteGronwall_le_gronwallEnvelope`,
  `Papers.arxiv_2105_05446.discreteGronwall_le_exp`,
  `Papers.arxiv_2105_05446.discreteGronwall_le_exp_of_zero`.
* **Shared convergence and bounded-shape-parameter helpers**:
  `Papers.arxiv_2105_05446.abs_mul_sq_bound`,
  `Papers.arxiv_2105_05446.one_add_mul_sq_pos_of_bound`,
  `Papers.arxiv_2105_05446.inv_one_add_le_of_bound`,
  `Papers.arxiv_2105_05446.uniformGrid_global_error_le_of_step`,
  `Papers.arxiv_2105_05446.tendsto_global_error_zero_of_step`.
* **Sanity check**: `Papers.arxiv_2105_05446.discreteGronwall_sanity`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 4 (``): `discreteGronwall_prod_le`, `discreteGronwall_le_gronwallEnvelope`,
  `discreteGronwall_le_exp`, `discreteGronwall_le_exp_of_zero`.

## Formalization Notes

None (the Section 4.1 and 4.2 inductive-sum and fixed-step convergence errata are recorded in
`RbfConvergence.lean` and `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Topology

/-! ### 1. Non-Constant Discrete Grönwall Inequalities (``) -/

/-- Inductive product form of the non-constant discrete Grönwall inequality: if
$0 \le A_j$ and $E_{j+1} \le A_j E_j + h \lvert \tau_j \rvert$ for all $j < n$, then
$E_n \le (\prod_{j=0}^{n-1} A_j) E_0 + h \sum_{j=0}^{n-1} (\prod_{m=j+1}^{n-1} A_m)
\lvert \tau_j \rvert$. -/
theorem discreteGronwall_prod_le {E τ A : ℕ → ℝ} {h : ℝ} {n : ℕ}
    (hA_nonneg : ∀ j < n, 0 ≤ A j) (hstep : ∀ j < n, E (j + 1) ≤ A j * E j + h * |τ j|) :
    E n ≤ (∏ j ∈ Finset.range n, A j) * E 0 +
      h * ∑ j ∈ Finset.range n, (∏ m ∈ Finset.Ico (j + 1) n, A m) * |τ j| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun j hj ↦ hA_nonneg j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)))
      (hA_nonneg k (Nat.lt_succ_self k))
    have hstep_k := hstep k (Nat.lt_succ_self k)
    have hprod_succ :
        (∏ j ∈ Finset.range (k + 1), A j) = A k * ∏ j ∈ Finset.range k, A j := by
      rw [Finset.prod_range_succ, mul_comm]
    have hsum_succ :
        (∑ j ∈ Finset.range (k + 1), (∏ m ∈ Finset.Ico (j + 1) (k + 1), A m) * |τ j|) =
          (A k * ∑ j ∈ Finset.range k, (∏ m ∈ Finset.Ico (j + 1) k, A m) * |τ j|) + |τ k| := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
      ring
    rw [hprod_succ, hsum_succ]
    linarith

/-- Right-argument monotonicity of `gronwallEnvelope Λ` when `0 ≤ Λ`. -/
theorem gronwallEnvelope_mono_right {Λ t₁ t₂ : ℝ} (hΛ : 0 ≤ Λ) (ht : t₁ ≤ t₂) :
    gronwallEnvelope Λ t₁ ≤ gronwallEnvelope Λ t₂ := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [ht]
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hΛ_pos.le)) 1)
      hΛ_pos.le

/-- Upper bound `gronwallEnvelope Λ T ≤ Real.exp (Λ * T) * T` for all `0 ≤ Λ` and `T : ℝ`. -/
theorem gronwallEnvelope_le_exp_mul {Λ T : ℝ} (hΛ : 0 ≤ Λ) :
    gronwallEnvelope Λ T ≤ Real.exp (Λ * T) * T := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', div_le_iff₀ hΛ_pos]
    have hadd : 1 - Λ * T ≤ Real.exp (-(Λ * T)) := by
      linarith [Real.add_one_le_exp (-(Λ * T))]
    have hmul := mul_le_mul_of_nonneg_left hadd (Real.exp_pos (Λ * T)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith

private lemma mul_geom_sum_le_gronwallEnvelope' {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (n : ℕ) :
    h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ (n * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · rw [geom_sum_eq (by linarith [mul_pos hh_pos hΛ_pos]),
        gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'
        have := hΛ_pos.ne'
        field_simp
        ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

/-- Exponential `gronwallEnvelope` bound for a non-constant discrete Grönwall recursion with
uniform amplification ceiling `A j ≤ 1 + h * Λ` (`0 ≤ Λ`, `0 ≤ h`, `n * h ≤ T`). -/
theorem discreteGronwall_le_gronwallEnvelope {E τ A : ℕ → ℝ} {h Λ T τMax : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hE0 : 0 ≤ E 0) (hτMax : 0 ≤ τMax)
    (hA_nonneg : ∀ j < n, 0 ≤ A j) (hA_le : ∀ j < n, A j ≤ 1 + h * Λ)
    (hstep : ∀ j < n, E (j + 1) ≤ A j * E j + h * |τ j|)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    E n ≤ Real.exp (Λ * T) * E 0 + gronwallEnvelope Λ T * τMax := by
  have hprod := discreteGronwall_prod_le hA_nonneg hstep
  have hprod_le : ∏ j ∈ Finset.range n, A j ≤ (1 + h * Λ) ^ n := by
    simpa [Finset.prod_const, Finset.card_range] using
      Finset.prod_le_prod₀ (fun j hj ↦ hA_nonneg j (Finset.mem_range.mp hj))
        (fun j hj ↦ hA_le j (Finset.mem_range.mp hj))
  have hpow_exp : (1 + h * Λ) ^ n ≤ Real.exp (Λ * T) := calc
    (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
    _ = Real.exp (Λ * ((n : ℝ) * h)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Λ * T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT hΛ)
  have hsum_le :
      ∑ j ∈ Finset.range n, (∏ m ∈ Finset.Ico (j + 1) n, A m) * |τ j| ≤
        τMax * ∑ k ∈ Finset.range n, (1 + h * Λ) ^ k := by
    have hitem : ∀ j ∈ Finset.range n,
        (∏ m ∈ Finset.Ico (j + 1) n, A m) * |τ j| ≤ (1 + h * Λ) ^ (n - 1 - j) * τMax := by
      intro j hj
      have hico : ∏ m ∈ Finset.Ico (j + 1) n, A m ≤ (1 + h * Λ) ^ (n - 1 - j) := calc
        ∏ m ∈ Finset.Ico (j + 1) n, A m ≤ ∏ _m ∈ Finset.Ico (j + 1) n, (1 + h * Λ) :=
          Finset.prod_le_prod₀ (fun m hm ↦ hA_nonneg m (Finset.mem_Ico.mp hm).2)
            (fun m hm ↦ hA_le m (Finset.mem_Ico.mp hm).2)
        _ = (1 + h * Λ) ^ (n - (j + 1)) := by rw [Finset.prod_const, Nat.card_Ico]
        _ = (1 + h * Λ) ^ (n - 1 - j) := by congr 1; omega
      exact mul_le_mul hico (hτ j (Finset.mem_range.mp hj)) (abs_nonneg _) (by positivity)
    calc
      ∑ j ∈ Finset.range n, (∏ m ∈ Finset.Ico (j + 1) n, A m) * |τ j|
          ≤ ∑ j ∈ Finset.range n, (1 + h * Λ) ^ (n - 1 - j) * τMax :=
            Finset.sum_le_sum hitem
      _ = τMax * ∑ k ∈ Finset.range n, (1 + h * Λ) ^ k := by
          rw [← Finset.sum_mul, mul_comm,
            Finset.sum_range_reflect (fun k ↦ (1 + h * Λ) ^ k) n]
  have hterm1 := mul_le_mul_of_nonneg_right (hprod_le.trans hpow_exp) hE0
  have hterm2 : h * ∑ j ∈ Finset.range n, (∏ m ∈ Finset.Ico (j + 1) n, A m) * |τ j| ≤
      gronwallEnvelope Λ T * τMax := by
    have h1 : h * ∑ j ∈ Finset.range n, (∏ m ∈ Finset.Ico (j + 1) n, A m) * |τ j| ≤
        (h * ∑ k ∈ Finset.range n, (1 + h * Λ) ^ k) * τMax := by
      linarith [mul_le_mul_of_nonneg_left hsum_le hh]
    exact h1.trans
      ((mul_le_mul_of_nonneg_right (mul_geom_sum_le_gronwallEnvelope' hh hΛ n) hτMax).trans
        (mul_le_mul_of_nonneg_right (gronwallEnvelope_mono_right hΛ hnT) hτMax))
  exact hprod.trans (add_le_add hterm1 hterm2)

/-- Exponential discrete Grönwall bound for general initial error `E 0 ≥ 0`:
$E_n \le e^{\Lambda T} E_0 + e^{\Lambda T} T \tau_{\max}$. -/
theorem discreteGronwall_le_exp {E τ A : ℕ → ℝ} {h Λ T τMax : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hE0 : 0 ≤ E 0) (hτMax : 0 ≤ τMax)
    (hA_nonneg : ∀ j < n, 0 ≤ A j) (hA_le : ∀ j < n, A j ≤ 1 + h * Λ)
    (hstep : ∀ j < n, E (j + 1) ≤ A j * E j + h * |τ j|)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    E n ≤ Real.exp (Λ * T) * E 0 + Real.exp (Λ * T) * T * τMax := by
  have hgron :=
    discreteGronwall_le_gronwallEnvelope hh hΛ hE0 hτMax hA_nonneg hA_le hstep hτ hnT
  linarith [mul_le_mul_of_nonneg_right (gronwallEnvelope_le_exp_mul (T := T) hΛ) hτMax]

/-- Exponential discrete Grönwall bound when the initial error vanishes ($E_0 = 0$):
$E_n \le e^{\Lambda T} T \tau_{\max}$. -/
theorem discreteGronwall_le_exp_of_zero {E τ A : ℕ → ℝ} {h Λ T τMax : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hE0 : E 0 = 0) (hτMax : 0 ≤ τMax)
    (hA_nonneg : ∀ j < n, 0 ≤ A j) (hA_le : ∀ j < n, A j ≤ 1 + h * Λ)
    (hstep : ∀ j < n, E (j + 1) ≤ A j * E j + h * |τ j|)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    E n ≤ Real.exp (Λ * T) * T * τMax := by
  simpa [hE0] using
    discreteGronwall_le_exp hh hΛ (by simp [hE0]) hτMax hA_nonneg hA_le hstep hτ hnT

/-! ### 2. Shared Shape-Parameter and Convergence Helper Lemmas -/

/-- Two-sided quadratic bound $-M h^2 \le \varepsilon^2 h^2 \le M h^2$ whenever
$\lvert \varepsilon^2 \rvert \le M$. -/
theorem abs_mul_sq_bound {epsSq h M : ℝ} (hM : |epsSq| ≤ M) :
    -(M * h ^ 2) ≤ epsSq * h ^ 2 ∧ epsSq * h ^ 2 ≤ M * h ^ 2 := by
  have habs : |epsSq * h ^ 2| ≤ M * h ^ 2 := by
    rw [abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_right hM (sq_nonneg h)
  exact abs_le.mp habs

/-- Positivity of $1 + \varepsilon^2 h^2$ whenever $\lvert \varepsilon^2 \rvert \le M$ and
$M h^2 \le 1/2$. -/
theorem one_add_mul_sq_pos_of_bound {epsSq h M : ℝ}
    (hM : |epsSq| ≤ M) (hMh : M * h ^ 2 ≤ 1 / 2) : 0 < 1 + epsSq * h ^ 2 := by
  linarith [(abs_mul_sq_bound (h := h) hM).1]

/-- Reciprocal upper bound $1 / (1 + x) \le 1 + 2 m$ whenever $0 \le m \le 1/2$ and
$-m \le x$. -/
theorem inv_one_add_le_of_bound {x m : ℝ} (hm_nn : 0 ≤ m) (hx_lo : -m ≤ x) (hm : m ≤ 1 / 2) :
    1 / (1 + x) ≤ 1 + 2 * m := by
  have hy_pos : 0 < 1 + x := by linarith
  rw [div_le_iff₀ hy_pos]
  have hlow : (1 + 2 * m) * (1 - m) ≤ (1 + 2 * m) * (1 + x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hrem : (1 + 2 * m) * (1 - m) - 1 = m * (1 - 2 * m) := by ring
  nlinarith [mul_nonneg hm_nn (show 0 ≤ 1 - 2 * m by linarith)]

/-- Generic uniform-grid global error reduction connecting `paramEulerSeq` to an exact step
decomposition along `uniformGrid a b N` for $n \le N$ ($a < b$, $N \ne 0$). -/
theorem uniformGrid_global_error_le_of_step
    {step : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ}
    {err : (ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {vExact : ℝ → ℝ} {epsSeq : ℕ → ℝ}
    {a b u₀ τMax B : ℝ} {N n : ℕ}
    (hab : a < b) (hN : N ≠ 0) (hn : n ≤ N) (hinit : vExact a = u₀)
    (herr_eq : ∀ epsSq h t, h ≠ 0 →
      vExact (t + h) = step f epsSq h t (vExact t) + h * err vExact f epsSq h t)
    (hτ : ∀ j < n,
      |err vExact f (epsSeq j) ((b - a) / (N : ℝ)) (uniformGrid a b N j)| ≤ τMax)
    (hstep : ∀ (t u v τ : ℕ → ℝ), 0 ≤ (b - a) / (N : ℝ) → v 0 = u 0 →
      (n : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a →
      (∀ j < n, u (j + 1) = step f (epsSeq j) ((b - a) / (N : ℝ)) (t j) (u j)) →
      (∀ j < n, v (j + 1) = step f (epsSeq j) ((b - a) / (N : ℝ)) (t j) (v j) +
        ((b - a) / (N : ℝ)) * τ j) →
      (∀ j < n, |τ j| ≤ τMax) → |v n - u n| ≤ B) :
    let h : ℝ := (b - a) / (N : ℝ)
    |vExact (uniformGrid a b N n) - paramEulerSeq (step f) epsSeq a h u₀ n| ≤ B := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_pos
  have hnT : (n : ℝ) * h ≤ b - a := calc
    (n : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh_pos.le
    _ = b - a := mul_div_cancel₀ _ hN_pos.ne'
  exact hstep (uniformGrid a b N) (paramEulerSeq (step f) epsSeq a h u₀)
    (fun j ↦ vExact (uniformGrid a b N j))
    (fun j ↦ err vExact f (epsSeq j) h (uniformGrid a b N j))
    hh_pos.le (by simp [hinit]) hnT
    (fun j _ ↦ by rw [paramEulerSeq_succ, uniformGrid_apply])
    (fun j _ ↦ by rw [uniformGrid_succ]; exact herr_eq (epsSeq j) h _ hh_pos.ne') hτ

/-- Generic $h \to 0^+$ global convergence reduction from an $O(M h + L_f M h^2)$-shifted
exponential step bound when initial and local truncation errors vanish as $h \to 0^+$. -/
theorem tendsto_global_error_zero_of_step
    {step : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {epsSeq u v τ : ℝ → ℕ → ℝ} {t : ℝ → ℕ → ℝ} {n : ℝ → ℕ} {τMax : ℝ → ℝ}
    {c Lf M T : ℝ}
    (heps : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j < n h, |epsSeq h j| ≤ M)
    (hτMax_nn : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ τMax h)
    (hf : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, |f (t h j) (v h j) - f (t h j) (u h j)| ≤ Lf * |v h j - u h j|)
    (hu : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, u h (j + 1) = step f (epsSeq h j) h (t h j) (u h j))
    (hv : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, v h (j + 1) = step f (epsSeq h j) h (t h j) (v h j) + h * τ h j)
    (hτ : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j < n h, |τ h j| ≤ τMax h)
    (hnT : ∀ᶠ h in 𝓝[>] (0 : ℝ), (n h : ℝ) * h ≤ T)
    (hstep : ∀ h : ℝ, 0 ≤ h →
      (∀ j < n h, |epsSeq h j| ≤ M) → M * h ^ 2 ≤ 1 / 2 → 0 ≤ τMax h →
      (∀ j < n h, |f (t h j) (v h j) - f (t h j) (u h j)| ≤ Lf * |v h j - u h j|) →
      (∀ j < n h, u h (j + 1) = step f (epsSeq h j) h (t h j) (u h j)) →
      (∀ j < n h, v h (j + 1) = step f (epsSeq h j) h (t h j) (v h j) + h * τ h j) →
      (∀ j < n h, |τ h j| ≤ τMax h) → (n h : ℝ) * h ≤ T →
      |v h (n h) - u h (n h)| ≤
        Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * T) * |v h 0 - u h 0| +
          Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * T) * T * τMax h)
    (hinit : Tendsto (fun h ↦ |v h 0 - u h 0|) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hτ_tendsto : Tendsto τMax (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun h ↦ |v h (n h) - u h (n h)|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hMh : ∀ᶠ h in 𝓝[>] (0 : ℝ), M * h ^ 2 ≤ 1 / 2 := by
    have hcont : ContinuousAt (fun h : ℝ ↦ M * h ^ 2) 0 := by fun_prop
    have ht : Tendsto (fun h : ℝ ↦ M * h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |v h (n h) - u h (n h)| ≤
        Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * T) * |v h 0 - u h 0| +
          Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * T) * T * τMax h := by
    filter_upwards [eventually_mem_nhdsWithin, heps, hMh, hτMax_nn, hf, hu, hv, hτ, hnT] with
      h hh h1 h2 h3 h4 h5 h6 h7 h8
    exact hstep h (le_of_lt hh) h1 h2 h3 h4 h5 h6 h7 h8
  have hexp : Tendsto (fun h : ℝ ↦ Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * T))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (Lf * T))) := by
    have hcont :
        ContinuousAt (fun h : ℝ ↦ Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * T)) 0 := by
      fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto
      (fun h ↦ Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * T) * |v h 0 - u h 0|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hexp.mul hinit
  have h2 : Tendsto
      (fun h ↦ Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * T) * T * τMax h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using (hexp.mul_const T).mul hτ_tendsto
  exact squeeze_zero' (Filter.Eventually.of_forall fun h ↦ abs_nonneg _) hbound
    (by simpa using h1.add h2)

/-! ### 3. Non-Vacuity Sanity Check -/

/-- Non-vacuity witness showing the hypotheses of `discreteGronwall_le_exp_of_zero`,
`gronwallEnvelope_le_exp_mul`, and `inv_one_add_le_of_bound` hold jointly on concrete non-trivial
data ($E_0 = 0$, $E_1 = 1/2$, $E_2 = 5/4$, $A_j = 3/2$, $h = 1/2$, $\Lambda = 1$, $T = 1$). -/
theorem discreteGronwall_sanity :
    let E : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | 1 => 1 / 2 | _ + 2 => 5 / 4
    E 2 = 5 / 4 ∧ gronwallEnvelope 1 1 ≤ Real.exp 1 * 1 ∧
      E 2 ≤ Real.exp (1 * 1) * 1 * 1 ∧
      1 / (1 + (-1 / 4 : ℝ)) ≤ 1 + 2 * (1 / 4 : ℝ) := by
  intro E
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simpa only [mul_one] using gronwallEnvelope_le_exp_mul (Λ := 1) (T := 1) (by norm_num)
  · exact discreteGronwall_le_exp_of_zero (E := E) (τ := fun _ ↦ 1) (A := fun _ ↦ 3 / 2)
      (h := 1 / 2) (Λ := 1) (T := 1) (τMax := 1) (n := 2)
      (by norm_num) (by norm_num) rfl (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun j hj ↦ by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num [E])
      (fun _ _ ↦ by norm_num) (by norm_num)
  · exact inv_one_add_le_of_bound (x := -1 / 4) (m := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num)

end Papers.arxiv_2105_05446
