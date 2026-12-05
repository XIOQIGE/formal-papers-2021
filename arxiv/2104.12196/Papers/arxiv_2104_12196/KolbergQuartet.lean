module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Des crit\`eres de
   transcendance inspir\'es par un texte de kolberg dat\'e de 1962. II", arXiv:2104.12196,
   https://arxiv.org/abs/2104.12196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12196.Quartets

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecificLimits.Basic


/-!
# Kolberg's Quartet and Fertility

This module formalizes Kolberg's quartet $\mathcal{K} = (F, G, H, K)$ from Labib Haddad's
`arXiv:2104.12196` (`main.tex`, lines 304–307 and 318–325):

1. **Kolberg's quartet** (`kolbergDomainY`, `kolbergTerm`, `kolbergH`, `kolbergQuartet`):
   analyticity of $H_k(x, y) = \sum_{n=0}^{\infty} (y + n)^{n - k} \frac{x^n}{n!}$ on
   $\|x\| < e^{-1}$ and relation `(3k)` without restricting $x$ to `Complex.slitPlane`.
2. **Fertility** (`kolbergH_one`, `kolbergR`, `ratFuncCoeffPoles_kolbergR`,
   `kolbergG_eq_exp_mul_ratFunc`, `kolbergFertileQuartet`): the base identity $H_1(x, y) =
   y^{-1} e^{y T(x)}$, the exact pole set $\mathrm{poles}(R_k) = Y_k^c$, and the factorization
   $G_k(t, y) = e^{y t} R_k(t, y)$ on `kolbergDomain`.
-/

namespace Papers.arxiv_2104_12196

public section

noncomputable section

open Complex Finset Filter
open scoped Nat Topology RatFunc Polynomial

section KolbergQuartet

/-- Parameter domain $Y_k = \{y \in \mathbb{C} \mid \forall n \in \mathbb{N},\, n < k \to
y \ne -n\}$ for Kolberg's quartet $\mathcal{K}$. -/
def kolbergDomainY (k : ℤ) : Set ℂ :=
  {y : ℂ | ∀ n : ℕ, (n : ℤ) < k → y ≠ -(n : ℂ)}

/-- Definitional unfolding of `kolbergDomainY`. -/
theorem kolbergDomainY_def (k : ℤ) :
    kolbergDomainY k = {y : ℂ | ∀ n : ℕ, (n : ℤ) < k → y ≠ -(n : ℂ)} := by rfl

/-- Membership characterization for `kolbergDomainY`. -/
@[simp, grind =]
theorem mem_kolbergDomainY_iff {k : ℤ} {y : ℂ} :
    y ∈ kolbergDomainY k ↔ ∀ n : ℕ, (n : ℤ) < k → y ≠ -(n : ℂ) := Iff.rfl

/-- For nonpositive indices `k ≤ 0`, `kolbergDomainY k = Set.univ`. -/
@[simp]
theorem kolbergDomainY_of_nonpos {k : ℤ} (hk : k ≤ 0) : kolbergDomainY k = Set.univ := by
  ext y; simp only [mem_kolbergDomainY_iff, Set.mem_univ, iff_true]; intro n hn; omega

/-- Monotonicity of `kolbergDomainY`: `kolbergDomainY` is antitone in `k`. -/
theorem kolbergDomainY_antitone {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    kolbergDomainY k₂ ⊆ kolbergDomainY k₁ :=
  fun _ hy n hn ↦ hy n (hn.trans_le hk)

/-- The complement of `kolbergDomainY k` is finite for every `k : ℤ`. -/
theorem finite_compl_kolbergDomainY (k : ℤ) : (kolbergDomainY k)ᶜ.Finite := by
  refine ((Finset.range k.toNat).image (fun n : ℕ ↦ -(n : ℂ))).finite_toSet.subset fun y hy ↦ ?_
  simp only [Set.mem_compl_iff, mem_kolbergDomainY_iff, not_forall, Classical.not_not] at hy
  obtain ⟨n, hn, rfl⟩ := hy
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)

/-- The $n$-th term $(y + n)^{n - k} \frac{x^n}{n!}$ of Kolberg's series $H_k(x, y)$. -/
def kolbergTerm (k : ℤ) (n : ℕ) (x y : ℂ) : ℂ :=
  (y + (n : ℂ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ)

/-- Definitional unfolding of `kolbergTerm`. -/
theorem kolbergTerm_def (k : ℤ) (n : ℕ) (x y : ℂ) :
    kolbergTerm k n x y = (y + (n : ℂ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ) := by rfl

/-- Kolberg's power series $H_k(x, y) = \sum_{n=0}^{\infty} (y + n)^{n - k} \frac{x^n}{n!}$. -/
def kolbergH (k : ℤ) (x y : ℂ) : ℂ :=
  ∑' n : ℕ, kolbergTerm k n x y

/-- Definitional unfolding of `kolbergH`. -/
theorem kolbergH_def (k : ℤ) (x y : ℂ) : kolbergH k x y = ∑' n : ℕ, kolbergTerm k n x y := by rfl

@[simp]
theorem kolbergTerm_at_zero (k : ℤ) {n : ℕ} (hn : n ≠ 0) (y : ℂ) :
    kolbergTerm k n 0 y = 0 := by simp [kolbergTerm_def, hn]

@[simp]
theorem kolbergH_zero (k : ℤ) (y : ℂ) : kolbergH k 0 y = y ^ (-k) := by
  rw [kolbergH_def, tsum_eq_single 0 fun _ hn ↦ kolbergTerm_at_zero k hn y]
  simp [kolbergTerm_def]

private lemma mul_exp_one_lt_one {r : ℝ} (hr : r < Real.exp (-1)) : r * Real.exp 1 < 1 :=
  (mul_lt_mul_of_pos_right hr (Real.exp_pos 1)).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

private lemma norm_kolberg_coeff_le {k : ℤ} {R_y : ℝ} (hRy : 0 ≤ R_y) {y : ℂ} (hy : ‖y‖ ≤ R_y)
    {n : ℕ} (hn : Nat.ceil R_y + 1 ≤ n) :
    ‖(y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ)‖ ≤
      Real.exp R_y * (2 : ℝ) ^ k.natAbs * ((n : ℝ) ^ k.natAbs * (Real.exp 1) ^ n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hRn : R_y < (n : ℝ) :=
    (Nat.le_ceil R_y).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hn)
  have hge1 : 1 ≤ ‖y + (n : ℂ)‖ := by
    have htri : (n : ℝ) ≤ ‖y + (n : ℂ)‖ + ‖y‖ := by simpa using norm_sub_le (y + (n : ℂ)) y
    have h1 : (Nat.ceil R_y : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil R_y]
  have hyn0 : y + (n : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hle_sum : ‖y + (n : ℂ)‖ ≤ (n : ℝ) + R_y := by
    linarith [norm_add_le y (n : ℂ), Complex.norm_natCast n]
  have hexp : (1 + R_y / (n : ℝ)) ^ n ≤ Real.exp R_y := calc
    (1 + R_y / (n : ℝ)) ^ n ≤ (Real.exp (R_y / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) ((add_comm 1 _).le.trans (Real.add_one_le_exp _)) n
    _ = Real.exp ((n : ℝ) * (R_y / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp R_y := by rw [mul_div_cancel₀ _ hn_pos.ne']
  have hpow_n : ‖y + (n : ℂ)‖ ^ n ≤ (n : ℝ) ^ n * Real.exp R_y := calc
    ‖y + (n : ℂ)‖ ^ n ≤ ((n : ℝ) + R_y) ^ n := pow_le_pow_left₀ (norm_nonneg _) hle_sum n
    _ = (n : ℝ) ^ n * (1 + R_y / (n : ℝ)) ^ n := by
      rw [← mul_pow, show (n : ℝ) * (1 + R_y / (n : ℝ)) = (n : ℝ) + R_y by
        field_simp [hn_pos.ne']]
    _ ≤ (n : ℝ) ^ n * Real.exp R_y := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hpow_k : ‖y + (n : ℂ)‖ ^ (-k) ≤ (2 : ℝ) ^ k.natAbs * (n : ℝ) ^ k.natAbs := by
    rcases le_or_gt 0 (-k) with hk | hk
    · rw [show -k = (k.natAbs : ℤ) by omega, zpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle_sum.trans (by linarith)) _
    · rw [show -k = -(k.natAbs : ℤ) by omega, zpow_neg, zpow_natCast]
      exact (inv_le_one_of_one_le₀ (one_le_pow₀ hge1)).trans
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hn1))
  have hfac : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]; exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n
  have hsplit : (y + (n : ℂ)) ^ ((n : ℤ) - k) = (y + (n : ℂ)) ^ (n : ℤ) * (y + (n : ℂ)) ^ (-k) := by
    rw [← zpow_add₀ hyn0, sub_eq_add_neg]
  rw [norm_div, hsplit, norm_mul, norm_zpow, norm_zpow, zpow_natCast, Complex.norm_natCast]
  calc ‖y + (n : ℂ)‖ ^ n * ‖y + (n : ℂ)‖ ^ (-k) / (n.factorial : ℝ)
      ≤ ((n : ℝ) ^ n * Real.exp R_y) * ((2 : ℝ) ^ k.natAbs * (n : ℝ) ^ k.natAbs) /
          (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul hpow_n hpow_k (by positivity) (by positivity))
          (by positivity)
    _ = Real.exp R_y * (2 : ℝ) ^ k.natAbs *
          ((n : ℝ) ^ k.natAbs * ((n : ℝ) ^ n / (n.factorial : ℝ))) := by ring
    _ ≤ Real.exp R_y * (2 : ℝ) ^ k.natAbs * ((n : ℝ) ^ k.natAbs * (Real.exp 1) ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity)

private lemma summable_kolberg_tail {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.exp (-1))
    (C : ℝ) : Summable fun n : ℕ ↦ C * ((n : ℝ) ^ m * (r * Real.exp 1) ^ n) := by
  have hq : ‖r * Real.exp 1‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hr0 (Real.exp_pos 1).le)]; exact mul_exp_one_lt_one hr
  exact (summable_pow_mul_geometric_of_norm_lt_one m hq).mul_left C

/-- Summability of the power-series coefficient norms for `kolbergH k · y` on radii `< e⁻¹`. -/
theorem summable_norm_kolberg_coeff (k : ℤ) (y : ℂ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < Real.exp (-1)) :
    Summable fun n : ℕ ↦ ‖(y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ)‖ * r ^ n := by
  let N := Nat.ceil ‖y‖ + 1
  rw [← summable_nat_add_iff N]
  refine ((summable_kolberg_tail (m := k.natAbs) hr0 hr
    (Real.exp ‖y‖ * (2 : ℝ) ^ k.natAbs)).comp_injective (add_left_injective N)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) fun n ↦ ?_
  have hle := mul_le_mul_of_nonneg_right
    (norm_kolberg_coeff_le (k := k) (norm_nonneg y) le_rfl (Nat.le_add_left N n))
    (pow_nonneg hr0 (n + N))
  refine hle.trans_eq ?_; dsimp only [Function.comp_apply]; rw [mul_pow]; ring

/-- Summability of `kolbergTerm k n x y` on the disk `‖x‖ < e⁻¹`. -/
theorem summable_kolbergTerm (k : ℤ) {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) (y : ℂ) :
    Summable fun n : ℕ ↦ kolbergTerm k n x y :=
  Summable.of_norm <| (summable_norm_kolberg_coeff k y (norm_nonneg x) hx).congr fun n ↦ by
    simp only [kolbergTerm_def, div_eq_mul_inv, mul_assoc, norm_mul, norm_pow, norm_inv,
      Complex.norm_natCast]; ring

/-- Analyticity of `x ↦ kolbergH k x y` on `Metric.ball 0 (Real.exp (-1))`. -/
theorem analyticOnNhd_kolbergH (k : ℤ) (y : ℂ) :
    AnalyticOnNhd ℂ (fun x ↦ kolbergH k x y) (Metric.ball 0 (Real.exp (-1))) := by
  let c : ℕ → ℂ := fun n ↦ (y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ)
  have heq : (fun x : ℂ ↦ ∑' n : ℕ, c n * x ^ n) = fun x : ℂ ↦ kolbergH k x y := by
    ext x; rw [kolbergH_def]; exact tsum_congr fun n ↦ by simp only [c, kolbergTerm_def]; ring
  rw [← heq]
  exact analyticOnNhd_tsum_of_summable_norm (Real.exp_pos (-1))
    fun r hr0 hr ↦ summable_norm_kolberg_coeff k y hr0 hr

/-- Continuity of `y ↦ kolbergH k x y` on `kolbergDomainY k` for `‖x‖ < e⁻¹`. -/
theorem continuousAt_kolbergH_y (k : ℤ) {x y₀ : ℂ} (hx : ‖x‖ < Real.exp (-1))
    (hy₀ : y₀ ∈ kolbergDomainY k) : ContinuousAt (fun y ↦ kolbergH k x y) y₀ := by
  have hopen : IsOpen (kolbergDomainY k) := by
    simpa using (finite_compl_kolbergDomainY k).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hy₀
  let δ : ℝ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hε)
  let s : Set ℂ := Metric.closedBall y₀ δ
  have hs_sub : s ⊆ kolbergDomainY k := fun y hy ↦ hball <|
    (Metric.mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
  have hs_norm : ∀ y ∈ s, ‖y‖ ≤ ‖y₀‖ + 1 := fun y hy ↦ by
    have hd : dist y y₀ ≤ 1 := (Metric.mem_closedBall.mp hy).trans (min_le_left _ _)
    linarith [norm_le_norm_sub_add y y₀, Complex.dist_eq y y₀]
  let N : ℕ := Nat.ceil (‖y₀‖ + 1) + 1
  have hcont_term (n : ℕ) : ContinuousOn (fun y : ℂ ↦ kolbergTerm k n x y) s := by
    rcases lt_or_ge (n : ℤ) k with hnk | hkn
    · refine ((continuousOn_id.add continuousOn_const).zpow₀ _ fun y hy ↦ Or.inl fun h0 ↦ ?_).mul
        continuousOn_const |>.div_const _
      exact hs_sub hy n hnk (by simp only [Pi.add_apply, id_eq] at h0; linear_combination h0)
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℤ) - k = d := ⟨((n : ℤ) - k).toNat, by omega⟩
      rw [show (fun y : ℂ ↦ kolbergTerm k n x y) = fun y ↦ (y + (n : ℂ)) ^ d * x ^ n /
          (n.factorial : ℂ) from funext fun y ↦ by rw [kolbergTerm_def, hd, zpow_natCast]]
      exact (((continuous_id.add continuous_const).pow _).mul continuous_const).div_const
        _ |>.continuousOn
  have hbound_head (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ s, ‖kolbergTerm k n x y‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall y₀ δ).bddAbove_image (hcont_term n).norm
    exact ⟨max M 0, le_max_right _ _, fun y hy ↦ (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  let u : ℕ → ℝ := fun n ↦ if n < N then (hbound_head n).choose else
    Real.exp (‖y₀‖ + 1) * (2 : ℝ) ^ k.natAbs *
      ((n : ℝ) ^ k.natAbs * (‖x‖ * Real.exp 1) ^ n)
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff N]
    exact ((summable_kolberg_tail (m := k.natAbs) (norm_nonneg x) hx
      (Real.exp (‖y₀‖ + 1) * (2 : ℝ) ^ k.natAbs)).comp_injective
      (add_left_injective N)).congr fun n ↦ by simp [u, show ¬(n + N < N) by omega]
  have hle_u (n : ℕ) (y : ℂ) (hy : y ∈ s) : ‖kolbergTerm k n x y‖ ≤ u n := by
    by_cases hn : n < N
    · simp only [u, hn, ↓reduceIte]; exact (hbound_head n).choose_spec.2 y hy
    · simp only [u, hn, ↓reduceIte]
      have hle := mul_le_mul_of_nonneg_right
        (norm_kolberg_coeff_le (k := k) (by positivity : 0 ≤ ‖y₀‖ + 1) (hs_norm y hy)
          (le_of_not_gt hn)) (pow_nonneg (norm_nonneg x) n)
      rw [kolbergTerm_def, show (y + (n : ℂ)) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ) =
          ((y + (n : ℂ)) ^ ((n : ℤ) - k) / (n.factorial : ℂ)) * x ^ n by ring, norm_mul, norm_pow]
      refine hle.trans_eq ?_; rw [mul_pow]; ring
  exact (continuousOn_tsum hcont_term hu_sum hle_u).continuousAt (Metric.closedBall_mem_nhds y₀ hδ)

/-- Termwise `n`-th derivative at `0` of a convergent complex power series. -/
theorem iteratedDeriv_tsum_pow_zero {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ ‖c n‖ * r ^ n) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ ∑' m : ℕ, c m * z ^ m) 0 = (n.factorial : ℂ) * c n := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal R ≤ p.radius := ENNReal.le_of_forall_nnreal_lt fun r hr ↦ by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hr
    exact FormalMultilinearSeries.le_radius_of_summable_norm p
      (by simpa [p, FormalMultilinearSeries.ofScalars_norm] using hc r r.coe_nonneg hr)
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR) hrad)
  have hsum_eq : p.sum = fun z : ℂ ↦ ∑' m : ℕ, c m * z ^ m := funext fun z ↦
    tsum_congr fun m ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [← hsum_eq, iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul (1 : ℂ) n,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one, nsmul_eq_mul]

/-- `n`-th derivative at `0` of `z ↦ z * f z` for `f` analytic at `0`. -/
theorem iteratedDeriv_id_mul_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ n : ℕ, iteratedDeriv n (fun z : ℂ ↦ z * f z) 0 =
      if n = 0 then 0 else (n : ℂ) * iteratedDeriv (n - 1) f 0
  | 0 => by simp
  | n + 1 => by
    have hlin (k : ℕ) : iteratedDeriv k (fun z : ℂ ↦ z) 0 = if k = 1 then 1 else 0 := by
      rcases k with _ | _ | j <;> simp [iteratedDeriv_fun_id]
    rw [iteratedDeriv_fun_mul contDiffAt_fun_id hf.contDiffAt, Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_eq_zero fun j _ ↦ by rw [hlin]; simp]
    simp [hlin]

/-- Identity theorem on a preconnected domain from matching iterated derivatives at `0`. -/
theorem analytic_eq_of_iteratedDeriv_zero {f g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPreconnected U) (h0U : (0 : ℂ) ∈ U) (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U) (hiter : ∀ n : ℕ, iteratedDeriv n f 0 = iteratedDeriv n g 0)
    {x : ℂ} (hx : x ∈ U) : f x = g x := by
  have hsub : AnalyticOnNhd ℂ (fun z ↦ f z - g z) U := hf.sub hg
  have h0 : AnalyticAt ℂ (fun z ↦ f z - g z) 0 := hsub 0 h0U
  have hdiff (n : ℕ) : iteratedDeriv n (fun z ↦ f z - g z) 0 = 0 := by
    rw [iteratedDeriv_fun_sub (hf 0 h0U).contDiffAt (hg 0 h0U).contDiffAt, hiter n, sub_self]
  have hord : analyticOrderAt (fun z ↦ f z - g z) 0 = ⊤ := by
    by_contra hne; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ f z - g z) 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0).mpr fun i _ ↦ hdiff i
    exact Nat.not_succ_le_self m (Nat.cast_le.mp (hm ▸ hle))
  exact sub_eq_zero.mp (hsub.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0U
    (analyticOrderAt_eq_top.mp hord) hx)

/-- Differential relation `(3k)` for `kolbergH` on `Metric.ball 0 (Real.exp (-1))`. -/
theorem kolbergH_rel3 (k : ℤ) {y : ℂ} (hy : y ∈ kolbergDomainY k ∩ kolbergDomainY (k + 1))
    {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) (Real.exp (-1))) :
    x * deriv (fun z ↦ kolbergH (k + 1) z y) x + y * kolbergH (k + 1) x y = kolbergH k x y := by
  let f : ℂ → ℂ := fun z ↦ kolbergH (k + 1) z y
  let g : ℂ → ℂ := fun z ↦ kolbergH k z y
  have hf := analyticOnNhd_kolbergH (k + 1) y
  have hg := analyticOnNhd_kolbergH k y
  have hL : AnalyticOnNhd ℂ (fun z ↦ z * deriv f z + y * f z) (Metric.ball 0 (Real.exp (-1))) :=
    fun z hz ↦ (analyticAt_id.mul (hf.deriv z hz)).add (analyticAt_const.mul (hf z hz))
  have hiter_H (j : ℤ) (n : ℕ) :
      iteratedDeriv n (fun z ↦ kolbergH j z y) 0 = (y + (n : ℂ)) ^ ((n : ℤ) - j) := by
    rw [show (fun z ↦ kolbergH j z y) = fun z : ℂ ↦
        ∑' m : ℕ, ((y + (m : ℂ)) ^ ((m : ℤ) - j) / (m.factorial : ℂ)) * z ^ m from funext fun z ↦ by
      rw [kolbergH_def]; exact tsum_congr fun m ↦ by simp only [kolbergTerm_def]; ring,
      iteratedDeriv_tsum_pow_zero (Real.exp_pos (-1)) fun r hr0 hr ↦
        summable_norm_kolberg_coeff j y hr0 hr]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  have hf0 : AnalyticAt ℂ f 0 := hf 0 (Metric.mem_ball_self (Real.exp_pos (-1)))
  refine analytic_eq_of_iteratedDeriv_zero (convex_ball (0 : ℂ) (Real.exp (-1))).isPreconnected
    (Metric.mem_ball_self (Real.exp_pos (-1))) hL hg (fun n ↦ ?_) hx
  rw [iteratedDeriv_fun_add (contDiffAt_fun_id.mul hf0.deriv.contDiffAt)
    (contDiffAt_const.mul hf0.contDiffAt), iteratedDeriv_id_mul_zero hf0.deriv,
    iteratedDeriv_const_mul _ hf0.contDiffAt, hiter_H k n]
  rcases n with _ | m
  · simp only [↓reduceIte, zero_add, Nat.cast_zero, zero_sub, add_zero]
    rw [iteratedDeriv_zero, show f 0 = y ^ (-(k + 1)) from kolbergH_zero (k + 1) y]
    rcases le_or_gt (k + 1) 0 with hk | hk
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, -(k + 1) = d := ⟨(-k - 1).toNat, by omega⟩
      rw [hd, show -k = ((d + 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ']
    · rw [show -k = 1 + -(k + 1) by omega, zpow_add₀ (by simpa using hy.2 0 hk), zpow_one]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← iteratedDeriv_succ']
    rw [show iteratedDeriv (m + 1) f 0 =
        (y + ((m + 1 : ℕ) : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - (k + 1)) from hiter_H (k + 1) (m + 1)]
    have hfac : ((m + 1 : ℕ) : ℂ) * (y + ((m + 1 : ℕ) : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - (k + 1)) +
        y * (y + ((m + 1 : ℕ) : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - (k + 1)) =
        (y + ((m + 1 : ℕ) : ℂ)) *
          (y + ((m + 1 : ℕ) : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - (k + 1)) := by ring
    rw [hfac]
    by_cases hym : y + ((m + 1 : ℕ) : ℂ) = 0
    · have hk_le : k + 1 ≤ ((m + 1 : ℕ) : ℤ) := by
        by_contra hlt; exact hy.2 (m + 1) (not_le.mp hlt) (by linear_combination hym)
      obtain ⟨d, hd⟩ : ∃ d : ℕ, ((m + 1 : ℕ) : ℤ) - (k + 1) = d :=
        ⟨((m + 1 : ℤ) - (k + 1)).toNat, by omega⟩
      rw [hym, hd, show ((m + 1 : ℕ) : ℤ) - k = ((d + 1 : ℕ) : ℤ) by omega, zpow_natCast,
        zpow_natCast, pow_succ']
    · rw [show ((m + 1 : ℕ) : ℤ) - k = 1 + (((m + 1 : ℕ) : ℤ) - (k + 1)) by omega,
        zpow_add₀ hym, zpow_one]

/-- Kolberg's quartet $\mathcal{K} = (F, G, H, K)$ (`main.tex` lines 304–307). -/
def kolbergQuartet : Quartet :=
  Quartet.ofH kolbergH kolbergDomainY (fun k y _ ↦ analyticOnNhd_kolbergH k y) kolbergH_rel3

@[simp] theorem kolbergQuartet_F (k : ℤ) (t y : ℂ) :
    kolbergQuartet.F k t y = (t * Complex.exp (-t)) ^ y * kolbergH k (t * Complex.exp (-t)) y :=
  Quartet.ofH_F _ _ _ _ k t y
@[simp] theorem kolbergQuartet_G (k : ℤ) (t y : ℂ) :
    kolbergQuartet.G k t y = kolbergH k (t * Complex.exp (-t)) y := Quartet.ofH_G _ _ _ _ k t y
@[simp] theorem kolbergQuartet_H (k : ℤ) (x y : ℂ) :
    kolbergQuartet.H k x y = kolbergH k x y := Quartet.ofH_H _ _ _ _ k x y
@[simp] theorem kolbergQuartet_K (k : ℤ) (x y : ℂ) :
    kolbergQuartet.K k x y = x ^ y * kolbergH k x y := Quartet.ofH_K _ _ _ _ k x y
@[simp] theorem kolbergQuartet_domainY (k : ℤ) :
    kolbergQuartet.domainY k = kolbergDomainY k := Quartet.ofH_domainY _ _ _ _ k

end KolbergQuartet

section KolbergFertility

/-- Base identity $k = 1$ for Kolberg's series: for $y \ne 0$ and $\|x\| < e^{-1}$,
$H_1(x, y) = y^{-1} \exp(y T(x))$. -/
theorem kolbergH_one {x y : ℂ} (hy : y ≠ 0) (hx : ‖x‖ < Real.exp (-1)) :
    kolbergH 1 x y = y⁻¹ * Complex.exp (y * treeSeries x) := by
  let v : ℕ → ℂ := fun m ↦ y ^ m * y⁻¹
  let u : ℕ → ℂ := fun n ↦ (y + (n : ℂ)) ^ ((n : ℤ) - 1)
  have huv : u = associatedToOrigSeq v := by
    ext n; rcases n with _ | m
    · simp [u, v]
    · rw [associatedToOrigSeq_succ]
      have hreidx :
          ∑ k ∈ Icc 1 (m + 1), (m.choose (k - 1) : ℂ) * ((m : ℂ) + 1) ^ (m + 1 - k) * v k =
            ∑ j ∈ range (m + 1), y ^ j * ((m : ℂ) + 1) ^ (m - j) * (m.choose j : ℂ) := by
        refine sum_nbij' (· - 1) (· + 1)
          (fun k hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega))
          (fun j hj ↦ mem_Icc.mpr ⟨Nat.le_add_left 1 j, Nat.succ_le_of_lt (mem_range.mp hj)⟩)
          (fun k hk ↦ Nat.sub_add_cancel (mem_Icc.mp hk).1) (fun j _ ↦ Nat.add_sub_cancel j 1)
          fun k hk ↦ ?_
        have hk_mem := mem_Icc.mp hk
        have hyk : y ^ k * y⁻¹ = y ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_mem.1, pow_succ]
          rw [mul_assoc, mul_inv_cancel₀ hy, mul_one]
        rw [show m + 1 - k = m - (k - 1) by omega]; simp only [v]; rw [hyk]; ring
      rw [hreidx, ← add_pow y ((m : ℂ) + 1) m]
      simp only [u, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]
  have hu : ∀ r : ℝ, 0 ≤ r → r < Real.exp (-1) →
      Summable fun n : ℕ ↦ ‖u n‖ * r ^ n / (n.factorial : ℝ) := fun r hr0 hr ↦
    (summable_norm_kolberg_coeff 1 y hr0 hr).congr fun n ↦ by
      simp only [u, norm_div, Complex.norm_natCast, div_mul_eq_mul_div]
  have hGsum : ∃ δ > 0, ∀ t : ℂ, ‖t‖ < δ →
      HasSum (fun k : ℕ ↦ v k * t ^ k / (k.factorial : ℂ)) (y⁻¹ * Complex.exp (y * t)) :=
    ⟨1, zero_lt_one, fun t _ ↦
      ((Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (y * t)).mul_left y⁻¹).congr
        fun k ↦ by simp only [v, mul_pow]; ring⟩
  have hev := tsum_egf_eq_apply_treeSeries huv hu
    (fun _ _ ↦ analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp) hGsum hx
  dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] at hev
  rw [← hev, kolbergH_def]; exact tsum_congr fun n ↦ by simp only [kolbergTerm_def, u]

/-- Evaluation of `kolbergQuartet.G 1` on `kolbergDomain` for `y ≠ 0`. -/
theorem kolbergQuartet_G_one {t y : ℂ} (ht : t ∈ kolbergDomain) (hy : y ≠ 0) :
    kolbergQuartet.G 1 t y = y⁻¹ * Complex.exp (y * t) := by
  rw [kolbergQuartet_G, kolbergH_one hy ht.2, treeSeries_mul_exp_neg_eq_self ht]

private lemma ratFunc_X_add_nat_ne_zero (j : ℕ) : (RatFunc.X + (j : AlgC⟮X⟯)) ≠ 0 := by
  rw [← map_natCast RatFunc.C j, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero (j : AlgC))

private lemma one_sub_ratFunc_X_ne_zero {K : Type*} [Field K] : (1 - RatFunc.X : K⟮X⟯) ≠ 0 := by
  intro h0
  rw [← map_one (algebraMap K[X] K⟮X⟯), ← RatFunc.algebraMap_X, ← map_sub] at h0
  simpa using congrArg (Polynomial.eval 0)
    (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))

private def kolbergPolyPosStep (Q : AlgC⟮X⟯[X]) : AlgC⟮X⟯[X] :=
  let R : AlgC⟮X⟯[X] := (1 - Polynomial.X) * Q
  ∑ j ∈ R.support, Polynomial.C (R.coeff j * (RatFunc.X + (j : AlgC⟮X⟯))⁻¹) * Polynomial.X ^ j

private lemma kolbergPolyPosStep_ode (Q : AlgC⟮X⟯[X]) :
    Polynomial.C RatFunc.X * kolbergPolyPosStep Q +
        Polynomial.X * (kolbergPolyPosStep Q).derivative =
      (1 - Polynomial.X) * Q := by
  ext j
  have hL : (Polynomial.C RatFunc.X * kolbergPolyPosStep Q +
      Polynomial.X * (kolbergPolyPosStep Q).derivative).coeff j =
      (RatFunc.X + (j : AlgC⟮X⟯)) * (kolbergPolyPosStep Q).coeff j := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases j <;> simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; ring
  rw [hL, kolbergPolyPosStep, coeff_sum_C_mul_X_pow]
  split_ifs with hj
  · rw [mul_left_comm, mul_inv_cancel₀ (ratFunc_X_add_nat_ne_zero j), mul_one]
  · rw [mul_zero, Polynomial.notMem_support_iff.mp hj]

private def kolbergPolyPos : ℕ → AlgC⟮X⟯[X]
  | 0 => Polynomial.C (RatFunc.X⁻¹)
  | m + 1 => kolbergPolyPosStep (kolbergPolyPos m)

private lemma kolbergPolyPos_natDegree_and_coeff :
    ∀ m : ℕ, (kolbergPolyPos m).natDegree = m ∧ (kolbergPolyPos m).coeff m =
      (-1 : AlgC⟮X⟯) ^ m * ∏ j ∈ Finset.range (m + 1), (RatFunc.X + (j : AlgC⟮X⟯))⁻¹
  | 0 => by simp [kolbergPolyPos]
  | m + 1 => by
    obtain ⟨hdeg, hcoeff⟩ := kolbergPolyPos_natDegree_and_coeff m
    let Q := kolbergPolyPos m; let R : AlgC⟮X⟯[X] := (1 - Polynomial.X) * Q
    have hQm_ne : Q.coeff m ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (ratFunc_X_add_nat_ne_zero j))
    have hQ_m1 : Q.coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [Q]; omega)
    have hR_m1 : R.coeff (m + 1) = -Q.coeff m := by
      simp only [R, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, hQ_m1, zero_sub]
    have hmem : m + 1 ∈ R.support :=
      Polynomial.mem_support_iff.mpr (by rw [hR_m1]; exact neg_ne_zero.mpr hQm_ne)
    have hcs (j : ℕ) : (kolbergPolyPos (m + 1)).coeff j =
        if j ∈ R.support then R.coeff j * (RatFunc.X + (j : AlgC⟮X⟯))⁻¹ else 0 := by
      rw [kolbergPolyPos, kolbergPolyPosStep, coeff_sum_C_mul_X_pow]
    have htop_ne : (kolbergPolyPos (m + 1)).coeff (m + 1) ≠ 0 := by
      rw [hcs, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hR_m1]
      exact mul_ne_zero (neg_ne_zero.mpr hQm_ne) (inv_ne_zero (ratFunc_X_add_nat_ne_zero (m + 1)))
    have hdeg_le : (kolbergPolyPos (m + 1)).natDegree ≤ m + 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
        rw [hcs]; split_ifs with hmj
        · have hle := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hmj)
          have hRd : R.natDegree ≤ m + 1 := Polynomial.natDegree_mul_le.trans (by
            rw [show (1 - Polynomial.X : AlgC⟮X⟯[X]) = -(Polynomial.X - Polynomial.C 1) by
                rw [Polynomial.C_1]; ring,
              Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C, hdeg]; omega)
          omega
        · rfl
    refine ⟨le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero htop_ne), ?_⟩
    rw [hcs, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hR_m1, hcoeff,
      Finset.prod_range_succ (n := m + 1), pow_succ]; ring

private lemma kolbergPolyPos_ne_zero (m : ℕ) : kolbergPolyPos m ≠ 0 := fun h0 ↦ by
  have h := (kolbergPolyPos_natDegree_and_coeff m).2; rw [h0, Polynomial.coeff_zero] at h
  exact mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (ratFunc_X_add_nat_ne_zero j)) h.symm

private lemma ratFuncPoles_subset_of_div {p q : AlgC[X]} (hq : q ≠ 0) :
    ratFuncPoles (algebraMap AlgC[X] AlgC⟮X⟯ p / algebraMap AlgC[X] AlgC⟮X⟯ q) ⊆
      {y : ℂ | Polynomial.aeval y q = 0} := fun y hy ↦ by
  rw [mem_ratFuncPoles_iff] at hy; by_contra hne
  exact aeval_ne_zero_of_dvd (denom_dvd_of_div hq rfl) hne hy

private lemma ratFuncPoles_sub_subset (a b : AlgC⟮X⟯) :
    ratFuncPoles (a - b) ⊆ ratFuncPoles a ∪ ratFuncPoles b := by
  have hneg : ratFuncPoles (-b) ⊆ ratFuncPoles b := by
    rw [show -b = algebraMap AlgC[X] AlgC⟮X⟯ (-b.num) / algebraMap AlgC[X] AlgC⟮X⟯ b.denom by
      rw [map_neg, neg_div, RatFunc.num_div_denom]]
    exact (ratFuncPoles_subset_of_div (RatFunc.denom_ne_zero b)).trans fun y hy ↦
      by simpa [mem_ratFuncPoles_iff] using hy
  rw [sub_eq_add_neg, ratFunc_add_eq a (-b)]
  refine (ratFuncPoles_subset_of_div (mul_ne_zero (RatFunc.denom_ne_zero a)
    (RatFunc.denom_ne_zero (-b)))).trans fun y hy ↦ ?_
  simp only [map_mul, mul_eq_zero, Set.mem_ofPred_eq, Set.mem_union] at hy ⊢
  rw [← mem_ratFuncPoles_iff, ← mem_ratFuncPoles_iff] at hy
  exact hy.imp id fun h ↦ hneg h

private lemma ratFuncPoles_mul_subset (a b : AlgC⟮X⟯) :
    ratFuncPoles (a * b) ⊆ ratFuncPoles a ∪ ratFuncPoles b := by
  rw [ratFunc_mul_eq a b]
  refine (ratFuncPoles_subset_of_div (mul_ne_zero (RatFunc.denom_ne_zero a)
    (RatFunc.denom_ne_zero b))).trans fun y hy ↦ ?_
  simpa [map_mul, mul_eq_zero, mem_ratFuncPoles_iff] using hy

private lemma ratFuncPoles_inv_X_add_nat (j : ℕ) :
    ratFuncPoles ((RatFunc.X + (j : AlgC⟮X⟯))⁻¹) ⊆ {-(j : ℂ)} := by
  rw [show (RatFunc.X + (j : AlgC⟮X⟯))⁻¹ = algebraMap AlgC[X] AlgC⟮X⟯ 1 /
      algebraMap AlgC[X] AlgC⟮X⟯ (Polynomial.X + Polynomial.C (j : AlgC)) by
    rw [inv_eq_one_div, ← map_one (algebraMap AlgC[X] AlgC⟮X⟯), ← map_natCast RatFunc.C j,
      ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]]
  refine (ratFuncPoles_subset_of_div (Polynomial.X_add_C_ne_zero (j : AlgC))).trans fun y hy ↦ ?_
  simp only [map_add, Polynomial.aeval_X, map_natCast, Set.mem_ofPred_eq] at hy
  rw [Set.mem_singleton_iff]; linear_combination hy

private lemma ratFuncPoles_kolbergPolyPos_coeff_subset :
    ∀ m j : ℕ, ratFuncPoles ((kolbergPolyPos m).coeff j) ⊆ {y : ℂ | ∃ i ≤ m, y = -(i : ℂ)}
  | 0, j => by
    rw [kolbergPolyPos, Polynomial.coeff_C]; split_ifs
    · rw [show (RatFunc.X⁻¹ : AlgC⟮X⟯) = (RatFunc.X + ((0 : ℕ) : AlgC⟮X⟯))⁻¹ by simp]
      exact (ratFuncPoles_inv_X_add_nat 0).trans fun y hy ↦ ⟨0, le_rfl, by simpa using hy⟩
    · simp
  | m + 1, j => by
    let Q := kolbergPolyPos m; let R : AlgC⟮X⟯[X] := (1 - Polynomial.X) * Q
    rw [show (kolbergPolyPos (m + 1)).coeff j =
        if j ∈ R.support then R.coeff j * (RatFunc.X + (j : AlgC⟮X⟯))⁻¹ else 0 by
      rw [kolbergPolyPos, kolbergPolyPosStep, coeff_sum_C_mul_X_pow]]
    split_ifs with hj
    · have hj_le : j ≤ m + 1 :=
        (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans
          (Polynomial.natDegree_mul_le.trans (by
            rw [show (1 - Polynomial.X : AlgC⟮X⟯[X]) = -(Polynomial.X - Polynomial.C 1) by
                rw [Polynomial.C_1]; ring,
              Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C,
              (kolbergPolyPos_natDegree_and_coeff m).1]; omega))
      have hR_sub : ratFuncPoles (R.coeff j) ⊆ {y : ℂ | ∃ i ≤ m, y = -(i : ℂ)} := by
        rw [show R.coeff j = Q.coeff j - if j = 0 then 0 else Q.coeff (j - 1) by
          cases j <;> simp [R, sub_mul, Polynomial.coeff_X_mul]]
        refine (ratFuncPoles_sub_subset _ _).trans (Set.union_subset
          (ratFuncPoles_kolbergPolyPos_coeff_subset m j) ?_)
        split_ifs <;> [simp; exact ratFuncPoles_kolbergPolyPos_coeff_subset m (j - 1)]
      exact (ratFuncPoles_mul_subset _ _).trans (Set.union_subset
        (hR_sub.trans fun y ⟨i, hi, hy⟩ ↦ ⟨i, by omega, hy⟩)
        ((ratFuncPoles_inv_X_add_nat j).trans fun y hy ↦ ⟨j, hj_le, by simpa using hy⟩))
    · simp

private lemma ratFuncCoeffPoles_kolbergPolyPos (m : ℕ) :
    ratFuncCoeffPoles (algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (kolbergPolyPos m)) =
      (kolbergDomainY ((m + 1 : ℕ) : ℤ))ᶜ := by
  ext y
  rw [mem_ratFuncCoeffPoles_iff, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp only [Set.mem_compl_iff, mem_kolbergDomainY_iff, not_forall, Classical.not_not]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · obtain ⟨i, hi, rfl⟩ := ratFuncPoles_kolbergPolyPos_coeff_subset m j hj
      exact ⟨i, by omega, rfl⟩
    · have : ratFuncPoles ((1 : AlgC⟮X⟯[X]).coeff j) = ∅ := by
        rw [Polynomial.coeff_one]; split_ifs <;> simp
      simp [this] at hj
  · rintro ⟨i, hi, rfl⟩; refine Or.inl ⟨m, ?_⟩; rw [mem_ratFuncPoles_iff]
    let Q : AlgC[X] := ∏ j ∈ Finset.range (m + 1), (Polynomial.X + Polynomial.C (j : AlgC))
    have hQ_monic : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C _
    let num0 : AlgC[X] := Polynomial.C ((-1 : AlgC) ^ m)
    have hcoeff_eq : (kolbergPolyPos m).coeff m =
        algebraMap AlgC[X] AlgC⟮X⟯ num0 / algebraMap AlgC[X] AlgC⟮X⟯ Q := by
      rw [(kolbergPolyPos_natDegree_and_coeff m).2]
      simp only [num0, Q, map_prod, map_add, RatFunc.algebraMap_X, map_natCast,
        Finset.prod_inv_distrib, map_pow, map_neg, map_one, div_eq_mul_inv]
    have hQ_dvd : Q ∣ ((kolbergPolyPos m).coeff m).denom := by
      have hmul := ratFunc_num_mul_eq (p := num0) hQ_monic.ne_zero
      rw [← hcoeff_eq] at hmul
      refine ⟨Polynomial.C ((-1 : AlgC) ^ m) * ((kolbergPolyPos m).coeff m).num, ?_⟩
      have hnum0_sq : num0 * num0 = 1 := by
        simp only [num0, ← Polynomial.C_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          Polynomial.C_1]
      have hmul2 := congrArg (num0 * ·) hmul
      rw [← mul_assoc num0 num0, hnum0_sq, one_mul] at hmul2
      rw [← hmul2]; dsimp only [num0]; ring
    have hden_eq : ((kolbergPolyPos m).coeff m).denom = Q :=
      Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) hQ_monic
        (associated_of_dvd_dvd (hcoeff_eq ▸ denom_dvd_of_div hQ_monic.ne_zero rfl) hQ_dvd)
    rw [hden_eq]; simp only [Q, map_prod, map_add, Polynomial.aeval_X, map_natCast,
      Finset.prod_eq_zero_iff, Finset.mem_range]
    exact ⟨i, by omega, by ring⟩

private def kolbergRNeg : ℕ → AlgC⟮X⟯⟮X⟯
  | 0 => (1 - RatFunc.X)⁻¹
  | n + 1 => (RatFunc.C (RatFunc.X : AlgC⟮X⟯) * kolbergRNeg n +
      RatFunc.X * RatFunc.deriv (kolbergRNeg n)) / (1 - RatFunc.X)

private lemma kolbergRNeg_prop :
    ∀ n : ℕ, ∃ d : ℕ, ∃ P₀ : AlgC[X][X],
      (P₀.map (algebraMap AlgC[X] AlgC⟮X⟯)).eval 0 ≠ 0 ∧
        kolbergRNeg n =
          algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (P₀.map (algebraMap AlgC[X] AlgC⟮X⟯)) /
            algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ ((Polynomial.X - 1) ^ d)
  | 0 => ⟨1, -1, by simp, by
      rw [kolbergRNeg, Polynomial.map_neg, Polynomial.map_one, map_neg, map_one, pow_one, map_sub,
        map_one, RatFunc.algebraMap_X, inv_eq_one_div,
        show (1 - RatFunc.X : AlgC⟮X⟯⟮X⟯) = -(RatFunc.X - 1) by ring, div_neg, neg_div]⟩
  | n + 1 => by
    obtain ⟨d, P₀, hP0, hR⟩ := kolbergRNeg_prop n
    let ι := algebraMap AlgC[X] AlgC⟮X⟯; let aM := algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯
    let P := P₀.map ι; let Q₀ : AlgC[X][X] := (Polynomial.X - 1) ^ d
    let Q : AlgC⟮X⟯[X] := (Polynomial.X - 1) ^ d
    have hQ_map : Q₀.map ι = Q := by simp [Q₀, Q]
    let P₀' : AlgC[X][X] := -(Polynomial.C Polynomial.X * P₀ * Q₀ +
      Polynomial.X * (Q₀ * P₀.derivative - P₀ * Q₀.derivative))
    have hP'_map : P₀'.map ι = -(Polynomial.C RatFunc.X * P * Q +
        Polynomial.X * (Q * P.derivative - P * Q.derivative)) := by
      simp only [P₀', P, hQ_map, ι, Polynomial.map_neg, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← Polynomial.derivative_map,
        RatFunc.algebraMap_X]
    have hP0' : (P₀'.map ι).eval 0 ≠ 0 := by
      rw [hP'_map]
      simp only [Q, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, zero_sub, zero_mul, add_zero, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero RatFunc.X_ne_zero hP0)
        (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))
    have hQ_a : aM Q = (RatFunc.X - 1) ^ d := by simp [aM, Q, RatFunc.algebraMap_X]
    refine ⟨2 * d + 1, P₀', hP0', ?_⟩
    rw [kolbergRNeg, hR, RatFunc.deriv_div P Q, map_pow aM Q 2,
      show (1 - RatFunc.X : AlgC⟮X⟯⟮X⟯) = -(RatFunc.X - 1) by ring,
      show aM ((Polynomial.X - 1) ^ (2 * d + 1)) = aM Q ^ 2 * (RatFunc.X - 1) by
        simp only [aM, Q, map_pow, map_sub, map_one, RatFunc.algebraMap_X]; ring, hQ_a, hP'_map]
    dsimp only [P]; simp only [aM, map_neg, map_add, map_sub, map_mul, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, hQ_a]
    field_simp [show (RatFunc.X - 1 : AlgC⟮X⟯⟮X⟯) ≠ 0 from
      fun h ↦ one_sub_ratFunc_X_ne_zero (by linear_combination -h)]; ring

private lemma monic_eq_X_sub_one_pow_of_dvd {K : Type*} [Field K] :
    ∀ (d : ℕ) {P : K[X]} {N : ℕ}, P.natDegree = d → P.Monic → P ∣ (Polynomial.X - 1) ^ N →
      P = (Polynomial.X - 1) ^ P.natDegree := fun d ↦ by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P N hdeg hP hdvd; rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · rw [hdeg, pow_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hP hdeg
    · have hX1_dvd : Polynomial.X - 1 ∣ P := by
        by_contra hndvd
        have hirr : Irreducible (Polynomial.X - 1 : K[X]) := by
          simpa using Polynomial.irreducible_X_sub_C (1 : K)
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit
          ((hirr.coprime_iff_not_dvd.mpr hndvd).symm.pow_right.isUnit_of_dvd' dvd_rfl hdvd)
        omega
      obtain ⟨P₁, rfl⟩ := hX1_dvd
      have hX1_m : (Polynomial.X - 1 : K[X]).Monic := Polynomial.monic_X_sub_C 1
      have hP₁_m : P₁.Monic := hX1_m.of_mul_monic_left hP
      have hP₁_deg : P₁.natDegree + 1 = d := by
        rw [← hdeg, mul_comm, hP₁_m.natDegree_mul' hX1_m.ne_zero, ← Polynomial.C_1,
          Polynomial.natDegree_X_sub_C]
      have hP₁_eq := ih P₁.natDegree (by omega) rfl hP₁_m ((dvd_mul_left P₁ _).trans hdvd)
      rw [mul_comm, hP₁_m.natDegree_mul' hX1_m.ne_zero, ← Polynomial.C_1,
        Polynomial.natDegree_X_sub_C, Polynomial.C_1]
      conv_lhs => rw [mul_comm, hP₁_eq]
      rw [pow_succ, mul_comm]

private lemma ratFuncCoeffPoles_kolbergRNeg (n : ℕ) : ratFuncCoeffPoles (kolbergRNeg n) = ∅ := by
  obtain ⟨d, P₀, _, hR⟩ := kolbergRNeg_prop n; let ι := algebraMap AlgC[X] AlgC⟮X⟯
  have hX1_ne : ((Polynomial.X - 1 : AlgC⟮X⟯[X]) ^ d) ≠ 0 := by
    rw [← Polynomial.C_1]; exact ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow d).ne_zero
  have hdvd : (kolbergRNeg n).denom ∣ (Polynomial.X - 1) ^ d := denom_dvd_of_div hX1_ne hR
  have hden_eq := monic_eq_X_sub_one_pow_of_dvd _ rfl (RatFunc.monic_denom (kolbergRNeg n)) hdvd
  set m := (kolbergRNeg n).denom.natDegree
  have hm_le : m ≤ d := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hX1_ne
    rwa [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one] at hle
  have hrel : (kolbergRNeg n).num * (Polynomial.X - 1) ^ d = P₀.map ι * (Polynomial.X - 1) ^ m := by
    rw [← hden_eq]; have h := ratFunc_num_mul_eq (p := P₀.map ι) hX1_ne; rwa [← hR] at h
  have hnum_mul : (kolbergRNeg n).num * (Polynomial.X - 1) ^ (d - m) = P₀.map ι := by
    have hne : ((Polynomial.X - 1 : AlgC⟮X⟯[X]) ^ m) ≠ 0 := by
      rw [← Polynomial.C_1]; exact ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow m).ne_zero
    exact mul_right_cancel₀ hne (by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm_le, hrel])
  let Q₀ : AlgC[X][X] := (Polynomial.X - 1) ^ (d - m)
  have hQ₀_m : Q₀.Monic := by
    dsimp only [Q₀]; rw [← Polynomial.C_1]; exact (Polynomial.monic_X_sub_C (1 : AlgC[X])).pow _
  have hnum_eq : (kolbergRNeg n).num = (P₀ /ₘ Q₀).map ι := by
    have hQm : ((Polynomial.X - 1 : AlgC⟮X⟯[X]) ^ (d - m)).Monic := by
      rw [← Polynomial.C_1]; exact (Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow _
    rw [Polynomial.map_divByMonic ι hQ₀_m,
      show Q₀.map ι = (Polynomial.X - 1 : AlgC⟮X⟯[X]) ^ (d - m) by simp [Q₀],
      ← hnum_mul, mul_comm]
    exact (Polynomial.mul_divByMonic_cancel_left _ hQm).symm
  have hden_map : (kolbergRNeg n).denom = ((Polynomial.X - 1 : AlgC[X][X]) ^ m).map ι := by
    rw [hden_eq]; simp
  have hden_one (p : AlgC[X]) : (algebraMap AlgC[X] AlgC⟮X⟯ p).denom = 1 :=
    Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) Polynomial.monic_one
      (associated_of_dvd_dvd (denom_dvd_of_div (p := p) one_ne_zero (by rw [map_one, div_one]))
        (one_dvd _))
  ext y; dsimp only [ι] at hnum_eq hden_map; rw [mem_ratFuncCoeffPoles_iff, hnum_eq, hden_map]
  simp only [Polynomial.coeff_map, mem_ratFuncPoles_iff, hden_one, map_one, one_ne_zero,
    exists_false, or_self, Set.mem_empty_iff_false]

/-- Two-variable rational factors $R_k(t, y) \in \overline{\mathbb{Q}}(y)(t)^*$ for Kolberg's
quartet $\mathcal{K}$. -/
def kolbergR (k : ℤ) : AlgC⟮X⟯⟮X⟯ :=
  if 1 ≤ k then algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (kolbergPolyPos (k - 1).toNat)
  else kolbergRNeg (-k).toNat

@[simp] theorem kolbergR_one : kolbergR 1 = RatFunc.C (RatFunc.X⁻¹ : AlgC⟮X⟯) := by
  simp only [kolbergR, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, kolbergPolyPos,
    RatFunc.algebraMap_C]

@[simp] theorem kolbergR_zero : kolbergR 0 = (1 - RatFunc.X)⁻¹ := by simp [kolbergR, kolbergRNeg]

theorem kolbergR_ne_zero (k : ℤ) : kolbergR k ≠ 0 := by
  rw [kolbergR]; split_ifs
  · exact RatFunc.algebraMap_ne_zero (kolbergPolyPos_ne_zero _)
  · obtain ⟨d, P₀, hP0, hR⟩ := kolbergRNeg_prop (-k).toNat; rw [hR]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero fun h0 ↦ hP0 (by simp [h0]))
      (RatFunc.algebraMap_ne_zero ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow d).ne_zero)

/-- The denominator of `kolbergR k` divides a power of `Polynomial.X - 1`. -/
theorem kolbergR_denom_dvd (k : ℤ) :
    ∃ d : ℕ, (kolbergR k).denom ∣ (Polynomial.X - 1) ^ d := by
  rw [kolbergR]; split_ifs
  · exact ⟨0, (RatFunc.denom_dvd (one_ne_zero (α := AlgC⟮X⟯[X]))).mpr
      ⟨kolbergPolyPos (k - 1).toNat, by simp⟩⟩
  · obtain ⟨d, _, _, hR⟩ := kolbergRNeg_prop (-k).toNat
    exact ⟨d, denom_dvd_of_div ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow d).ne_zero hR⟩

/-- Exact characterization of the coefficient pole set of `kolbergR k`:
`ratFuncCoeffPoles (kolbergR k) = (kolbergDomainY k)ᶜ` for every `k : ℤ`. -/
theorem ratFuncCoeffPoles_kolbergR (k : ℤ) :
    ratFuncCoeffPoles (kolbergR k) = (kolbergDomainY k)ᶜ := by
  rw [kolbergR]; split_ifs with hk
  · rw [ratFuncCoeffPoles_kolbergPolyPos]; congr 2; omega
  · rw [ratFuncCoeffPoles_kolbergRNeg, kolbergDomainY_of_nonpos (by omega), Set.compl_univ]

private lemma kolbergR_ode (k : ℤ) :
    RatFunc.C (RatFunc.X : AlgC⟮X⟯) * kolbergR (k + 1) +
        RatFunc.X * RatFunc.deriv (kolbergR (k + 1)) =
      (1 - RatFunc.X) * kolbergR k := by
  by_cases hk : 1 ≤ k
  · let p := kolbergPolyPos (k - 1).toNat
    simp only [kolbergR, hk, show 1 ≤ k + 1 by omega, ↓reduceIte,
      show (k + 1 - 1).toNat = (k - 1).toNat + 1 by omega, kolbergPolyPos]
    rw [RatFunc.deriv_algebraMap,
      ← RatFunc.algebraMap_C (RatFunc.X : AlgC⟮X⟯), ← map_mul,
      ← RatFunc.algebraMap_X (K := AlgC⟮X⟯), ← map_mul, ← map_add, kolbergPolyPosStep_ode,
      map_mul, map_sub, map_one, RatFunc.algebraMap_X]
  · by_cases hk0 : k = 0
    · subst hk0
      rw [zero_add, kolbergR_one, kolbergR_zero, RatFunc.deriv_C (K := AlgC⟮X⟯), mul_zero,
        add_zero, ← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one,
        mul_inv_cancel₀ one_sub_ratFunc_X_ne_zero]
    · simp only [kolbergR, hk, show ¬1 ≤ k + 1 by omega, ↓reduceIte,
        show (-k).toNat = (-(k + 1)).toNat + 1 by omega, kolbergRNeg]
      rw [mul_comm (1 - RatFunc.X), div_mul_cancel₀ _ (one_sub_ratFunc_X_ne_zero (K := AlgC⟮X⟯))]

/-- Every point of `kolbergDomain` is distinct from `1`. -/
theorem kolbergDomain_ne_one {t : ℂ} (ht : t ∈ kolbergDomain) : t ≠ 1 :=
  fun h ↦ lt_irrefl 1 (by simpa [h] using ht.1)

/-- Polynomial evaluation `z ↦ Polynomial.aeval z p` is complex analytic everywhere. -/
theorem analyticAt_polynomial_aeval {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (p : R[X]) (t : ℂ) : AnalyticAt ℂ (fun z ↦ Polynomial.aeval z p) t := by
  have heq : (fun z ↦ Polynomial.aeval z p) =
      fun z ↦ ∑ i ∈ p.support, algebraMap R ℂ (p.coeff i) * z ^ i := funext fun z ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact heq ▸ Finset.analyticAt_fun_sum p.support fun i _ ↦
    analyticAt_const.mul (analyticAt_id.pow i)

private lemma kolbergG_rat_analytic (k : ℤ) {y : ℂ} (hy : y ∈ kolbergDomainY k) :
    AnalyticOnNhd ℂ (fun t ↦ Complex.exp (y * t) * ratFuncEvalXY (kolbergR k) t y)
      kolbergDomain := fun t ht ↦ by
  have hpy : y ∉ ratFuncCoeffPoles (kolbergR k) := by
    rw [ratFuncCoeffPoles_kolbergR]; exact fun h ↦ h hy
  let g := ratFuncEvalYComplex (kolbergR k) y
  exact (analyticAt_const.mul analyticAt_id).cexp.mul <| by
    simpa only [ratFuncEvalXY_def, RatFunc.eval, Polynomial.aeval_def, Algebra.algebraMap_self,
      Pi.div_def] using (analyticAt_polynomial_aeval g.num t).div
      (analyticAt_polynomial_aeval g.denom t)
      (aeval_polyEvalYComplex_denom_ne_zero (kolbergR_denom_dvd k).choose_spec hpy
        (kolbergDomain_ne_one ht)).2

private lemma kolbergG_rat_rel5 (k : ℤ) {y : ℂ}
    (hy : y ∈ kolbergDomainY k ∩ kolbergDomainY (k + 1)) {t : ℂ} (ht : t ∈ kolbergDomain) :
    (t / (1 - t)) * deriv (fun z ↦ Complex.exp (y * z) * ratFuncEvalXY (kolbergR (k + 1)) z y) t +
        y * (Complex.exp (y * t) * ratFuncEvalXY (kolbergR (k + 1)) t y) =
      Complex.exp (y * t) * ratFuncEvalXY (kolbergR k) t y := by
  have hy₁ : y ∉ ratFuncCoeffPoles (kolbergR (k + 1)) := by
    rw [ratFuncCoeffPoles_kolbergR]; exact fun h ↦ h hy.2
  have hy₀ : y ∉ ratFuncCoeffPoles (kolbergR k) := by
    rw [ratFuncCoeffPoles_kolbergR]; exact fun h ↦ h hy.1
  let g₁ := ratFuncEvalYComplex (kolbergR (k + 1)) y
  obtain ⟨hp₁, hden₁⟩ := aeval_polyEvalYComplex_denom_ne_zero
    (kolbergR_denom_dvd (k + 1)).choose_spec hy₁ (kolbergDomain_ne_one ht)
  obtain ⟨hp₀, _⟩ := aeval_polyEvalYComplex_denom_ne_zero
    (kolbergR_denom_dvd k).choose_spec hy₀ (kolbergDomain_ne_one ht)
  have hprod_der := (((hasDerivAt_id t).const_mul y).cexp.mul (by
    simpa only [ratFuncEvalXY_def] using hasDerivAt_ratFunc_eval g₁ hden₁)).deriv
  simp only [Pi.mul_def, id_eq, ratFuncEvalXY_def, g₁] at *; rw [hprod_der]
  have hode := ratFuncEvalYComplex_ode_eval (kolbergR_ode k) hy₁ hy₀
    (by simpa [Polynomial.aeval_def, Algebra.algebraMap_self] using hp₁)
    (by simpa [Polynomial.aeval_def, Algebra.algebraMap_self] using hp₀)
  field_simp [sub_ne_zero.mpr (kolbergDomain_ne_one ht).symm]; linear_combination hode

private lemma kolbergG_eq_of_not_neg_nat (k : ℤ) {y : ℂ} (hy : ∀ n : ℕ, y ≠ -(n : ℂ))
    {t : ℂ} (ht : t ∈ kolbergDomain) :
    kolbergQuartet.G k t y = Complex.exp (y * t) * ratFuncEvalXY (kolbergR k) t y := by
  have hy_all : ∀ j : ℤ, y ∈ kolbergDomainY j := fun j n _ ↦ hy n
  have hk1 (z : ℂ) (hz : z ∈ kolbergDomain) :
      kolbergQuartet.G 1 z y = Complex.exp (y * z) * ratFuncEvalXY (kolbergR 1) z y := by
    have hy0 : y ≠ 0 := by simpa using hy 0
    have hval : ratFuncEvalXY (kolbergR 1) z y = y⁻¹ := by
      rw [kolbergR_one, ratFuncEvalXY_def, ratFuncEvalYComplex_C, RatFunc.eval_C,
        show (RatFunc.X⁻¹ : AlgC⟮X⟯) = algebraMap AlgC[X] AlgC⟮X⟯ 1 /
            algebraMap AlgC[X] AlgC⟮X⟯ Polynomial.X by
          rw [inv_eq_one_div, ← map_one (algebraMap AlgC[X] AlgC⟮X⟯), RatFunc.algebraMap_X],
        (ratFunc_eval_div_poly (algebraMap AlgC ℂ) y 1 Polynomial.X (by simpa using hy0)).2,
        Polynomial.eval₂_one, Polynomial.eval₂_X, inv_eq_one_div]; rfl
    rw [kolbergQuartet_G_one hz hy0, hval, mul_comm y⁻¹]
  have hdown (m : ℕ) : ∀ z ∈ kolbergDomain,
      kolbergQuartet.G (1 - m) z y =
        Complex.exp (y * z) * ratFuncEvalXY (kolbergR (1 - m)) z y := by
    induction m with
    | zero => simpa using hk1
    | succ m ih =>
      intro z hz; have heq : 1 - ((m + 1 : ℕ) : ℤ) + 1 = 1 - (m : ℤ) := by push_cast; omega
      have hLHS := kolbergQuartet.rel5 (k := 1 - ((m + 1 : ℕ) : ℤ))
        ⟨by rw [kolbergQuartet_domainY]; exact hy_all _,
         by rw [kolbergQuartet_domainY]; exact hy_all _⟩ hz
      have hRHS := kolbergG_rat_rel5 (1 - ((m + 1 : ℕ) : ℤ)) ⟨hy_all _, hy_all _⟩ hz
      have hderiv : deriv (fun w ↦ kolbergQuartet.G (1 - ((m + 1 : ℕ) : ℤ) + 1) w y) z =
          deriv (fun w ↦ Complex.exp (y * w) *
            ratFuncEvalXY (kolbergR (1 - ((m + 1 : ℕ) : ℤ) + 1)) w y) z :=
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_kolbergDomain.mem_nhds hz)
          fun w hw ↦ by simpa only [heq] using ih w hw)
      rw [← hLHS, ← hRHS, hderiv, heq, ih z hz]
  have hup (m : ℕ) : ∀ z ∈ kolbergDomain,
      kolbergQuartet.G (1 + m) z y =
        Complex.exp (y * z) * ratFuncEvalXY (kolbergR (1 + m)) z y := by
    induction m with
    | zero => simpa using hk1
    | succ m ih =>
      intro z hz; let k₁ : ℤ := 1 + ((m + 1 : ℕ) : ℤ)
      have heq : 1 + (m : ℤ) + 1 = k₁ := by dsimp only [k₁]; push_cast; omega
      let D : ℂ → ℂ := fun w ↦
        kolbergQuartet.G k₁ w y - Complex.exp (y * w) * ratFuncEvalXY (kolbergR k₁) w y
      have hD_an : AnalyticOnNhd ℂ D kolbergDomain :=
        (kolbergQuartet.analytic_G k₁ (by rw [kolbergQuartet_domainY]; exact hy_all _)).sub
          (kolbergG_rat_analytic k₁ (hy_all _))
      have hD_ode (w : ℂ) (hw : w ∈ kolbergDomain) : (w / (1 - w)) * deriv D w + y * D w = 0 := by
        have hd := deriv_fun_sub ((kolbergQuartet.analytic_G k₁
            (by rw [kolbergQuartet_domainY]; exact hy_all _) w hw).differentiableAt)
          ((kolbergG_rat_analytic k₁ (hy_all _) w hw).differentiableAt)
        have h1 := kolbergQuartet.rel5 (k := 1 + (m : ℤ))
          ⟨by rw [kolbergQuartet_domainY]; exact hy_all _,
           by rw [kolbergQuartet_domainY]; exact hy_all _⟩ hw
        have h2 := kolbergG_rat_rel5 (1 + (m : ℤ)) ⟨hy_all _, hy_all _⟩ hw
        dsimp only [D] at hd ⊢; rw [hd]; rw [heq] at h1 h2; linear_combination h1 - h2 + ih w hw
      exact sub_eq_zero.mp (analytic_ode_five_k_unique hD_an hy hD_ode z hz)
  rcases le_or_gt 1 k with hk | hk
  · rw [← show (1 : ℤ) + ((k - 1).toNat : ℤ) = k by omega]; exact hup (k - 1).toNat t ht
  · rw [← show (1 : ℤ) - ((1 - k).toNat : ℤ) = k by omega]; exact hdown (1 - k).toNat t ht

/-- Rational factorization $G_k(t, y) = e^{y t} R_k(t, y)$ for Kolberg's quartet on
`kolbergDomain` for all `k : ℤ` and `y ∈ kolbergDomainY k`. -/
theorem kolbergG_eq_exp_mul_ratFunc (k : ℤ) {y : ℂ} (hy : y ∈ kolbergDomainY k)
    {t : ℂ} (ht : t ∈ kolbergDomain) :
    kolbergQuartet.G k t y = Complex.exp (y * t) * ratFuncEvalXY (kolbergR k) t y := by
  let ySeq : ℕ → ℂ := fun j ↦ y + 1 / ((j : ℂ) + 1)
  have hy_tend : Tendsto ySeq atTop (𝓝 y) := by
    simpa [ySeq] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hy_ev : ∀ᶠ j in atTop, ∀ n : ℕ, ySeq j ≠ -(n : ℂ) := by
    let M : ℕ := Nat.ceil ‖y‖ + 2
    have hfin : ∀ n ∈ Finset.range M, ∀ᶠ j in atTop, ySeq j ≠ -(n : ℂ) := fun n _ ↦ by
      by_cases hyn : y + (n : ℂ) = 0
      · refine Filter.Eventually.of_forall fun j h0 ↦ one_ne_zero (div_eq_zero_iff.mp (by
          have : ySeq j + (n : ℂ) = 0 := by linear_combination h0
          simpa only [ySeq, add_right_comm, hyn, zero_add] using this :
            (1 : ℂ) / ((j : ℂ) + 1) = 0) |>.resolve_right (by exact_mod_cast Nat.add_one_ne_zero j))
      · exact (hy_tend.add (tendsto_const_nhds (x := (n : ℂ)))).eventually_ne hyn |>.mono
          fun j hj h0 ↦ hj (by linear_combination h0)
    refine ((Finset.eventually_all (Finset.range M)).mpr hfin).mono fun j hj n ↦ ?_
    by_cases hn : n < M
    · exact hj n (Finset.mem_range.mpr hn)
    · intro h0
      have h1 : ‖(1 : ℂ) / ((j : ℂ) + 1)‖ ≤ 1 := by
        rw [norm_div, norm_one, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring,
          Complex.norm_natCast, div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos j
      have hnorm : ‖ySeq j‖ ≤ ‖y‖ + 1 := (norm_add_le y _).trans (add_le_add_right h1 _)
      have hM_le : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_not_gt hn
      have hceil : ‖y‖ + 1 < (M : ℝ) := by
        have := Nat.le_ceil ‖y‖; simp only [M, Nat.cast_add, Nat.cast_ofNat]; linarith
      have hyn : ‖ySeq j‖ = (n : ℝ) := by simp [h0]
      linarith
  have hLHS : Tendsto (fun j ↦ kolbergQuartet.G k t (ySeq j)) atTop
      (𝓝 (kolbergQuartet.G k t y)) := by
    simp only [kolbergQuartet_G]; exact (continuousAt_kolbergH_y k ht.2 hy).tendsto.comp hy_tend
  have hpy : y ∉ ratFuncCoeffPoles (kolbergR k) := by
    rw [ratFuncCoeffPoles_kolbergR]; exact fun h ↦ h hy
  have hp_den := (aeval_polyEvalYComplex_denom_ne_zero (kolbergR_denom_dvd k).choose_spec hpy
    (kolbergDomain_ne_one ht)).1
  have hRHS := ((Complex.continuous_exp.continuousAt.comp
      (continuousAt_id.mul (continuousAt_const (y := t)))).tendsto.comp hy_tend).mul
    ((continuousAt_ratFuncEvalXY_of_denom_ne_zero (kolbergR k) hpy hp_den).tendsto.comp hy_tend)
  exact tendsto_nhds_unique
    (hLHS.congr' (hy_ev.mono fun j hj ↦ kolbergG_eq_of_not_neg_nat k hj ht)) hRHS

/-- Kolberg's fertile quartet $\mathcal{K}$ (`main.tex` lines 304–307 and 318–325). -/
def kolbergFertileQuartet : FertileQuartet where
  toQuartet := kolbergQuartet
  R := kolbergR
  R_ne_zero := kolbergR_ne_zero
  domainY_subset k := by rw [kolbergQuartet_domainY, ratFuncCoeffPoles_kolbergR, compl_compl]
  domainY_cofinite k := by rw [kolbergQuartet_domainY]; exact finite_compl_kolbergDomainY k
  F_eq_ratFunc k y hy t ht _ := by
    rw [kolbergQuartet.F_eq_cpow_mul_exp_mul_G hy ht.1,
      kolbergG_eq_exp_mul_ratFunc k (by simpa using hy) ht.1, mul_assoc,
      ← mul_assoc (Complex.exp (-y * t)), ← Complex.exp_add, show -y * t + y * t = 0 by ring,
      Complex.exp_zero, one_mul]

@[simp] theorem kolbergFertileQuartet_toQuartet :
    kolbergFertileQuartet.toQuartet = kolbergQuartet := by rfl
@[simp] theorem kolbergFertileQuartet_R (k : ℤ) : kolbergFertileQuartet.R k = kolbergR k := by rfl

theorem kolbergFertileQuartet_poleSet_eq (I : Set ℤ) :
    kolbergFertileQuartet.poleSet I = ⋃ k ∈ I, (kolbergDomainY k)ᶜ := by
  ext y; simp [FertileQuartet.poleSet_def, ratFuncCoeffPoles_kolbergR]

theorem mem_kolbergDomainY_of_not_mem_poleSet {I : Finset ℤ} {y : ℂ}
    (hy : y ∉ kolbergFertileQuartet.poleSet (I : Set ℤ)) {k : ℤ} (hk : k ∈ I) :
    y ∈ kolbergDomainY k := by
  by_contra hnot
  exact hy (FertileQuartet.mem_poleSet_iff.mpr
    ⟨k, hk, by rw [kolbergFertileQuartet_R, ratFuncCoeffPoles_kolbergR]; exact hnot⟩)

end KolbergFertility

end

end

end Papers.arxiv_2104_12196
