module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_08468.AsymptoticProfile

/-!
# Optimal $L^2(\mathbb{R}^n)$ Decay Rates of Plate Solutions

Optimal subcritical, low-dimensional supercritical, and high-dimensional supercritical $L^2$ decay
rate estimates (`arXiv:2104.08468`, Section 4.5, Theorems 1.4--1.6 under standard Lean axioms):

- Fourier-side and spatial $L^2$ norm-squared upper bounds `fourierSol_norm_sq_le_sum_rpow` and
  `plateSolution_norm_sq_le_sum_rpow` (`\eqref{expressaou}`).
- Subcritical and critical decay rate `theorem_subcritical_decay_uniform` (with constant `C` and
  threshold `T₀` depending only on `n`) and `theorem_subcritical_decay` (Theorem 1.4,
  ``).
- Supercritical two-sided optimal decay rate `theorem_supercritical_optimal_decay`
  (`\eqref{eq5.3}`) and its concrete cases `theorem_optimal_decay_low_dim` (Theorem 1.5,
  ``) and `theorem_optimal_decay_high_dim` (Theorem 1.6, ``).

## Main declarations

- `fourierSol_norm_sq_le_sum_rpow`, `plateSolution_norm_sq_le_sum_rpow`
- `theorem_subcritical_decay_uniform`, `theorem_subcritical_decay`
- `theorem_supercritical_optimal_decay`, `theorem_optimal_decay_low_dim`,
  `theorem_optimal_decay_high_dim`

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Solution upper bound `\eqref{expressaou}` (Section 4.5, lines 1694--1698):
    `fourierSol_norm_sq_le_sum_rpow`, `plateSolution_norm_sq_le_sum_rpow`.
  - Theorem 1.4 (``, lines 243--248, 1705--1709): `theorem_subcritical_decay_uniform`,
    `theorem_subcritical_decay`.
  - Supercritical lower bound `\eqref{eq5.3}` (lines 1741--1778), Theorem 1.5 (``,
    lines 251--258), and Theorem 1.6 (``, lines 260--266):
    `theorem_supercritical_optimal_decay`, `theorem_optimal_decay_low_dim`,
    `theorem_optimal_decay_high_dim`.

## Formalization Notes

None (all optimal decay theorems in Section 4.5 already carry the linear factor `I_{0,l}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_08468

private lemma norm_add_two_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])

private lemma norm_sub_two_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_two_sq_le a (-b)

private lemma four_mul_norm_sq_ge_profilePhi1 (u p1 p2 : ℂ) :
    ‖p1‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 + 2 * ‖p2‖ ^ 2 + 4 * ‖u - (p1 + p2)‖ ^ 2 := by
  have h1 : ‖p1‖ ^ 2 ≤ 2 * ‖p1 + p2‖ ^ 2 + 2 * ‖p2‖ ^ 2 :=
    (show ‖p1‖ ^ 2 = ‖(p1 + p2) - p2‖ ^ 2 by congr 2; ring).trans_le (norm_sub_two_sq_le _ _)
  have h2 : ‖p1 + p2‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖u - (p1 + p2)‖ ^ 2 :=
    (show ‖p1 + p2‖ ^ 2 = ‖u - (u - (p1 + p2))‖ ^ 2 by congr 2; ring).trans_le
      (norm_sub_two_sq_le _ _)
  linarith

private lemma sqrt_mul_sq_rpow_le {J K I t β : ℝ} (hK : 0 ≤ K) (hI : 0 ≤ I) (ht : 0 < t)
    (hJ : J ≤ K * I ^ 2 * t ^ (2 * β)) : Real.sqrt J ≤ Real.sqrt K * I * t ^ β := by
  have hpow : t ^ (2 * β) = (t ^ β) ^ 2 := by
    rw [← Real.rpow_natCast (t ^ β) 2, ← Real.rpow_mul ht.le]; congr 1; ring
  calc Real.sqrt J
    _ ≤ Real.sqrt (K * (I * t ^ β) ^ 2) := Real.sqrt_le_sqrt (hJ.trans_eq (by rw [hpow]; ring))
    _ = Real.sqrt K * Real.sqrt ((I * t ^ β) ^ 2) := Real.sqrt_mul hK _
    _ = Real.sqrt K * I * t ^ β := by
      rw [Real.sqrt_sq (mul_nonneg hI (Real.rpow_nonneg ht.le _)), mul_assoc]

private lemma sqrt_sum_rpow_le {J C₀ I t β p q : ℝ} (hC₀ : 0 < C₀) (hI : 0 ≤ I) (ht1 : 1 ≤ t)
    (hp : p ≤ 2 * β) (hq : q ≤ 2 * β) (hJ : J ≤ C₀ * I ^ 2 * (t ^ p + t ^ q)) :
    Real.sqrt J ≤ Real.sqrt (2 * C₀) * I * t ^ β := by
  have hsum : t ^ p + t ^ q ≤ 2 * t ^ (2 * β) := by
    linarith [Real.rpow_le_rpow_of_exponent_le ht1 hp, Real.rpow_le_rpow_of_exponent_le ht1 hq]
  exact sqrt_mul_sq_rpow_le (by positivity) hI (lt_of_lt_of_le zero_lt_one ht1)
    (hJ.trans ((mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₀.le (sq_nonneg I))).trans_eq
      (by ring)))

private lemma integrable_norm_sq_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun ξ ↦ ‖f ξ - g ξ‖ ^ 2) := (hf.sub hg).norm.integrable_sq

private lemma integral_le_const_mul_add {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ} (hf : Integrable f μ)
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) (hpw : ∀ ξ, f ξ ≤ c₁ * g₁ ξ + c₂ * g₂ ξ) :
    (∫ ξ, f ξ ∂μ) ≤ c₁ * (∫ ξ, g₁ ξ ∂μ) + c₂ * (∫ ξ, g₂ ξ ∂μ) := by
  have hi : Integrable (fun ξ ↦ c₁ * g₁ ξ + c₂ * g₂ ξ) μ :=
    (hg₁.const_mul c₁).add (hg₂.const_mul c₂)
  exact (integral_mono hf hi hpw).trans_eq ((integral_add (hg₁.const_mul c₁)
    (hg₂.const_mul c₂)).trans (congrArg₂ (· + ·) (integral_const_mul c₁ g₁)
      (integral_const_mul c₂ g₂)))

private lemma integral_le_const_mul_add3 {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f g₁ g₂ g₃ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ c₃ : ℝ} (hf : Integrable f μ)
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) (hg₃ : Integrable g₃ μ)
    (hpw : ∀ ξ, f ξ ≤ c₁ * g₁ ξ + c₂ * g₂ ξ + c₃ * g₃ ξ) :
    (∫ ξ, f ξ ∂μ) ≤ c₁ * (∫ ξ, g₁ ξ ∂μ) + c₂ * (∫ ξ, g₂ ξ ∂μ) + c₃ * (∫ ξ, g₃ ξ ∂μ) := by
  have hi12 : Integrable (fun ξ ↦ c₁ * g₁ ξ + c₂ * g₂ ξ) μ :=
    (hg₁.const_mul c₁).add (hg₂.const_mul c₂)
  exact (integral_mono hf (hi12.add (hg₃.const_mul c₃)) hpw).trans_eq
    (((integral_add hi12 (hg₃.const_mul c₃)).trans
      (congrArg₂ (· + ·) (integral_add (hg₁.const_mul c₁) (hg₂.const_mul c₂))
        (integral_const_mul c₃ g₃))).trans
      (congrArg (· + c₃ * ∫ ξ, g₃ ξ ∂μ) (congrArg₂ (· + ·) (integral_const_mul c₁ g₁)
        (integral_const_mul c₂ g₂))))

private lemma fourierSol_norm_sq_le_sum_rpow_uniform {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    ∃ K > 0, ∃ T₀ > (n : ℝ) / 4, ∀ l ∈ Set.Icc (0 : ℝ) L,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          (∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
            K * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1))) := by
  obtain ⟨C_a, hC_a, T_a, hT_a, ha⟩ := lemma_profile_phi_approx_uniform hn hL
  obtain ⟨C_p, hC_p, T_p, _, hp⟩ := profilePhi_decay_uniform hn L
  let T₀ : ℝ := max (max T_a T_p) 1
  have hT₀ : (n : ℝ) / 4 < T₀ := lt_of_lt_of_le hT_a (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨2 * C_a + 2 * C_p, by positivity, T₀, hT₀, fun l hl u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  have ht_a : T_a ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht_p : T_p ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht_n4 : (n : ℝ) / 4 < t := lt_of_lt_of_le hT₀ ht
  have hm_u : MemLp (fun ξ ↦ paperFourierLp n (plateSolution u₀ u₁ t) ξ) 2 volume :=
    Lp.memLp (paperFourierLp n (plateSolution u₀ u₁ t))
  have hm_p := memLp_profilePhi hn u₀ u₁ ht_n4
  have hstep := integral_le_const_mul_add hm_u.norm.integrable_sq
    (integrable_norm_sq_sub hm_u hm_p) hm_p.norm.integrable_sq fun ξ ↦
      (show ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2 =
        ‖(paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ) +
          profilePhi u₀ u₁ t ξ‖ ^ 2 by congr 2; ring).trans_le (norm_add_two_sq_le _ _)
  have hba := ha l hl u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht_a
  have hbp := hp l hl u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht_p
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add (Real.rpow_le_rpow_of_exponent_le ht1
        (show -((n : ℝ) + 2) / 2 ≤ -(n : ℝ) / 2 by linarith))
      (Real.rpow_le_rpow_of_exponent_le ht1 (show -(l + 3) ≤ -(l + 1) by linarith)))
    (mul_nonneg hC_a.le (sq_nonneg (initialDataNorm l u₀ u₁)))
  linarith [show C_a * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) * initialDataNorm l u₀ u₁ ^ 2 =
    C_a * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) by ring,
    show (2 * C_a + 2 * C_p) * initialDataNorm l u₀ u₁ ^ 2 *
      (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1))) =
    2 * (C_a * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1)))) +
      2 * (C_p * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1)))) by ring]

/-- Whole-space Fourier-side $L^2$ upper bound for $\hat{u}(t, \xi)$:
$\int_{\mathbb{R}^n} |\hat{u}(t, \xi)|^2\,d\xi \le K I_{0,l}^2 (t^{-n/2} + t^{-(l+1)})$ for
sufficiently large $t$. -/
theorem fourierSol_norm_sq_le_sum_rpow {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    ∃ K > 0, ∃ T₀ > (n : ℝ) / 4,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          (∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
            K * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1))) := by
  obtain ⟨K, hK, T₀, hT₀, h⟩ := fourierSol_norm_sq_le_sum_rpow_uniform hn hl
  exact ⟨K, hK, T₀, hT₀, h l ⟨hl, le_rfl⟩⟩

private lemma plateSolution_norm_sq_le_sum_rpow_uniform {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    ∃ K > 0, ∃ T₀ > 0, ∀ l ∈ Set.Icc (0 : ℝ) L,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          ‖plateSolution u₀ u₁ t‖ ^ 2 ≤
            K * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1))) := by
  obtain ⟨K₀, hK₀, T₀, hT₀, h0⟩ := fourierSol_norm_sq_le_sum_rpow_uniform hn hL
  have hpi : 0 < (2 * Real.pi) ^ n := pow_pos (mul_pos two_pos Real.pi_pos) n
  refine ⟨K₀ / (2 * Real.pi) ^ n, by positivity, T₀,
    lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg n) (by norm_num)) hT₀,
    fun l hl u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  have hb := h0 l hl u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht
  rw [integral_norm_sq_paperFourierLp] at hb
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpi]; linarith

/-- Spatial $L^2(\mathbb{R}^n)$ norm-squared decay bound for `plateSolution u₀ u₁ t`:
$\|u(t)\|_2^2 \le K I_{0,l}^2 (t^{-n/2} + t^{-(l+1)})$ for sufficiently large $t$. -/
theorem plateSolution_norm_sq_le_sum_rpow {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 ≤ l) :
    ∃ K > 0, ∃ T₀ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          ‖plateSolution u₀ u₁ t‖ ^ 2 ≤
            K * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) + t ^ (-(l + 1))) := by
  obtain ⟨K, hK, T₀, hT₀, h⟩ := plateSolution_norm_sq_le_sum_rpow_uniform hn hl
  exact ⟨K, hK, T₀, hT₀, h l ⟨hl, le_rfl⟩⟩

/-- Uniform-in-`l` subcritical and critical $L^2(\mathbb{R}^n)$ decay rate (Theorem 1.4): for
`2 ≤ n` (in particular `4 ≤ n`), there exist `C > 0` and `T₀ > 0` depending only on `n` such that
for all `0 ≤ l ≤ n / 2 - 1`, $\|u(t)\|_2 \le C I_{0,l} t^{-(l+1)/2}$ for all `t ≥ T₀`. -/
theorem theorem_subcritical_decay_uniform {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∃ T₀ > 0,
      ∀ {l : ℝ}, 0 ≤ l → l ≤ (n : ℝ) / 2 - 1 →
        ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
          MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
          MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
            ‖plateSolution u₀ u₁ t‖ ≤ C * initialDataNorm l u₀ u₁ * t ^ (-(l + 1) / 2) := by
  have hL : 0 ≤ (n : ℝ) / 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨K, hK, T₁, hT₁, h0⟩ :=
    plateSolution_norm_sq_le_sum_rpow_uniform (Nat.le_trans (by decide : 1 ≤ 2) hn) hL
  refine ⟨Real.sqrt (2 * K), by positivity, max T₁ 1, lt_of_lt_of_le hT₁ (le_max_left _ _),
    fun {l} hl0 hl u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht ↦ ?_⟩
  have hsq := sqrt_sum_rpow_le (β := -(l + 1) / 2) hK (initialDataNorm_nonneg l u₀ u₁)
    (le_trans (le_max_right _ _) ht) (by linarith) (by linarith)
    (h0 l ⟨hl0, hl⟩ u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t (le_trans (le_max_left _ _) ht))
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsq

/-- Subcritical and critical $L^2(\mathbb{R}^n)$ decay rate: when `0 ≤ l` and `l ≤ n / 2 - 1`
(in particular for `4 ≤ n` and `1 ≤ l ≤ n / 2 - 1`), the solution satisfies
$\|u(t)\|_2 \le C I_{0,l} t^{-(l+1)/2}$ for sufficiently large $t$. -/
theorem theorem_subcritical_decay {n : ℕ} {l : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ (n : ℝ) / 2 - 1) :
    ∃ C > 0, ∃ T₀ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ → ∀ t ≥ T₀,
          ‖plateSolution u₀ u₁ t‖ ≤ C * initialDataNorm l u₀ u₁ * t ^ (-(l + 1) / 2) := by
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by linarith)
  obtain ⟨C, hC, T₀, hT₀, h⟩ := theorem_subcritical_decay_uniform hn
  exact ⟨C, hC, T₀, hT₀, h hl0 hl⟩

/-- Supercritical two-sided optimal $L^2(\mathbb{R}^n)$ decay rate: when `1 ≤ n`, `0 ≤ l`, and
`n / 2 - 1 < l`, there exist constants `C₁, C₂ > 0` independent of `(u₀, u₁, t)` such that
whenever $P_0 + P_1 \ne 0$, for all sufficiently large $t$,
$C_1 |P_0 + P_1| t^{-n/4} \le \|u(t)\|_2 \le C_2 I_{0,l} t^{-n/4}$. -/
theorem theorem_supercritical_optimal_decay {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : (n : ℝ) / 2 - 1 < l) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (l + 1) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY l u₁ →
        fourierMass (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) +
          fourierMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ≠ 0 →
        ∃ T₁ > 0, ∀ t ≥ T₁,
          C₁ * ‖fourierMass (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) +
              fourierMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)‖ * t ^ (-(n : ℝ) / 4) ≤
            ‖plateSolution u₀ u₁ t‖ ∧
          ‖plateSolution u₀ u₁ t‖ ≤ C₂ * initialDataNorm l u₀ u₁ * t ^ (-(n : ℝ) / 4) := by
  obtain ⟨K, hK, T_up, hT_up, hup⟩ := plateSolution_norm_sq_le_sum_rpow hn hl0
  obtain ⟨C_a, hC_a, T_a, _, ha⟩ := lemma_profile_phi_approx hn hl0
  obtain ⟨c₁, hc₁, _, _, T_p1, hT_p1, hp1⟩ := lemma_profilePhi1_decay hn
  obtain ⟨C_2, hC_2, hp2⟩ := lemma_profilePhi2_decay n hl0
  have hpi : 0 < (2 * Real.pi) ^ n := pow_pos (mul_pos two_pos Real.pi_pos) n
  let C₁ : ℝ := Real.sqrt (c₁ / (8 * (2 * Real.pi) ^ n))
  let δ : ℝ := min 1 (l + 1 - (n : ℝ) / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  let M : ℝ := C_2 / 2 + 2 * C_a
  have hM : 0 < M := by positivity
  refine ⟨C₁, Real.sqrt_pos.2 (by positivity), Real.sqrt (2 * K), by positivity,
    fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y hP ↦ ?_⟩
  let P : ℝ := ‖fourierMass (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) +
    fourierMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)‖
  have hP_pos : 0 < P := norm_pos_iff.2 hP
  let I : ℝ := initialDataNorm l u₀ u₁
  let B : ℝ := 8 * M * (I ^ 2 + 1) / (c₁ * P ^ 2)
  have hB_pos : 0 < B := by positivity
  let T₁ : ℝ := max (max (max T_a T_p1) (max T_up 1)) (B ^ (1 / δ))
  refine ⟨T₁, lt_of_lt_of_le hT_up (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))), fun t ht ↦ ?_⟩
  have ht_l : max (max T_a T_p1) (max T_up 1) ≤ t := le_trans (le_max_left _ _) ht
  have ht_a : T_a ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht_l)
  have ht_p1 : T_p1 ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht_l)
  have ht_up : T_up ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht_l)
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_l)
  have ht_B : B ^ (1 / δ) ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_n4 : (n : ℝ) / 4 < t := lt_of_lt_of_le hT_p1 ht_p1
  constructor
  · have hm_u : MemLp (fun ξ ↦ paperFourierLp n (plateSolution u₀ u₁ t) ξ) 2 volume :=
      Lp.memLp (paperFourierLp n (plateSolution u₀ u₁ t))
    have hrev := integral_le_const_mul_add3
      (integrable_norm_sq_profilePhi1 hn (u₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ht_n4) hm_u.norm.integrable_sq
      (memLp_profilePhi2 u₀ u₁ ht_pos.le).norm.integrable_sq
      (integrable_norm_sq_sub hm_u (memLp_profilePhi hn u₀ u₁ ht_n4))
      fun ξ ↦ by rw [profilePhi_apply]; exact four_mul_norm_sq_ge_profilePhi1 _ _ _
    have hlow1 := (hp1 _ _ (memL1Weighted_iff.1 hu₀L).1 (memL1Weighted_iff.1 hu₁L).1 t ht_p1).1
    have hhi2 := hp2 u₀ u₁ hu₀Y hu₁Y t ht_pos
    have hhia := ha u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht_a
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ l + 1 - (n : ℝ) / 2 := min_le_right _ _
    have hr1 : t ^ (-(l + 1)) ≤ t ^ (-(n : ℝ) / 2) * t ^ (-δ) :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans_eq (Real.rpow_add ht_pos _ _)
    have hr2 : t ^ (-((n : ℝ) + 2) / 2) ≤ t ^ (-(n : ℝ) / 2) * t ^ (-δ) :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans_eq (Real.rpow_add ht_pos _ _)
    have hr3 : t ^ (-(l + 3)) ≤ t ^ (-(n : ℝ) / 2) * t ^ (-δ) :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans_eq (Real.rpow_add ht_pos _ _)
    have hrem : (1 / 2) * (∫ ξ, ‖profilePhi2 u₀ u₁ t ξ‖ ^ 2) +
          (∫ ξ, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ - profilePhi u₀ u₁ t ξ‖ ^ 2) ≤
        M * I ^ 2 * t ^ (-δ) * t ^ (-(n : ℝ) / 2) := by
      have hm2 := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hC_2.le (sq_nonneg I))
      have hma := mul_le_mul_of_nonneg_left (add_le_add hr2 hr3) (mul_nonneg hC_a.le (sq_nonneg I))
      dsimp only [M, I] at hm2 hma ⊢
      linarith [show C_a * initialDataNorm l u₀ u₁ ^ 2 *
          (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) =
        C_a * (t ^ (-((n : ℝ) + 2) / 2) + t ^ (-(l + 3))) * initialDataNorm l u₀ u₁ ^ 2 by ring,
        show (C_2 / 2 + 2 * C_a) * initialDataNorm l u₀ u₁ ^ 2 * t ^ (-δ) * t ^ (-(n : ℝ) / 2) =
          (1 / 2) * (C_2 * initialDataNorm l u₀ u₁ ^ 2 * (t ^ (-(n : ℝ) / 2) * t ^ (-δ))) +
          C_a * initialDataNorm l u₀ u₁ ^ 2 *
            (t ^ (-(n : ℝ) / 2) * t ^ (-δ) + t ^ (-(n : ℝ) / 2) * t ^ (-δ)) by ring]
    have hB_le_td : B ≤ t ^ δ := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) ht_B hδ.le
      rwa [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
    have htd_inv : t ^ (-δ) ≤ B⁻¹ := by
      rw [Real.rpow_neg ht_pos.le]
      exact (inv_le_inv₀ (lt_of_lt_of_le hB_pos hB_le_td) hB_pos).2 hB_le_td
    have hsmall : M * I ^ 2 * t ^ (-δ) ≤ (c₁ / 8) * P ^ 2 := by
      have hI1 : 0 < I ^ 2 + 1 := by positivity
      calc M * I ^ 2 * t ^ (-δ)
        _ ≤ M * (I ^ 2 + 1) * B⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hM.le) htd_inv
            (Real.rpow_nonneg ht_pos.le _) (by positivity)
        _ = (c₁ / 8) * P ^ 2 := by dsimp only [B]; rw [inv_div]; field_simp [hM.ne', hI1.ne']
    have hrem' := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg ht_pos.le (-(n : ℝ) / 2))
    have hu_int : (c₁ / 8) * P ^ 2 * t ^ (-(n : ℝ) / 2) ≤
        ∫ ξ, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2 := by
      dsimp only [P] at hlow1 hrem' ⊢; linarith
    rw [integral_norm_sq_paperFourierLp] at hu_int
    have hsq_le : (C₁ * P * t ^ (-(n : ℝ) / 4)) ^ 2 ≤ ‖plateSolution u₀ u₁ t‖ ^ 2 := by
      have hpow : (t ^ (-(n : ℝ) / 4)) ^ 2 = t ^ (-(n : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; congr 1; ring
      have hlhs : (C₁ * P * t ^ (-(n : ℝ) / 4)) ^ 2 =
          (c₁ * P ^ 2 * t ^ (-(n : ℝ) / 2)) / (8 * (2 * Real.pi) ^ n) := by
        rw [mul_pow, mul_pow, hpow]; dsimp only [C₁]; rw [Real.sq_sqrt (by positivity)]; ring
      rw [hlhs, div_le_iff₀ (show 0 < 8 * (2 * Real.pi) ^ n by positivity)]; linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  · have hsq := sqrt_sum_rpow_le (β := -(n : ℝ) / 4) hK (initialDataNorm_nonneg l u₀ u₁) ht1
      (by linarith) (by linarith) (hup u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y t ht_up)
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsq

/-- Optimal two-sided $L^2(\mathbb{R}^n)$ decay rate in low dimensions `1 ≤ n ≤ 3`: for initial
data in `(L^{1,1}(ℝⁿ) ∩ Y²) × (L^{1,1}(ℝⁿ) ∩ Y¹)` with $P_0 + P_1 \ne 0$, the solution satisfies
$C_1 |P_0 + P_1| t^{-n/4} \le \|u(t)\|_2 \le C_2 I_{0,1} t^{-n/4}$ for sufficiently large $t$. -/
theorem theorem_optimal_decay_low_dim {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY 2 u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY 1 u₁ →
        fourierMass (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) +
          fourierMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ≠ 0 →
        ∃ T₁ > 0, ∀ t ≥ T₁,
          C₁ * ‖fourierMass (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) +
              fourierMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)‖ * t ^ (-(n : ℝ) / 4) ≤
            ‖plateSolution u₀ u₁ t‖ ∧
          ‖plateSolution u₀ u₁ t‖ ≤ C₂ * initialDataNorm 1 u₀ u₁ * t ^ (-(n : ℝ) / 4) := by
  have hl : (n : ℝ) / 2 - 1 < (1 : ℝ) := by
    have h3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
    linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, h⟩ := theorem_supercritical_optimal_decay hn1 (zero_le_one' ℝ) hl
  refine ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y hP ↦ ?_⟩
  rw [show (2 : ℝ) = 1 + 1 by norm_num] at hu₀Y
  exact h u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y hP

/-- Optimal two-sided $L^2(\mathbb{R}^n)$ decay rate in dimensions `n ≥ 4` above the critical
regularity (`ε > 0`): for initial data in
`(L^{1,1}(ℝⁿ) ∩ Y^{n/2+ε}) × (L^{1,1}(ℝⁿ) ∩ Y^{(n-2)/2+ε})` with $P_0 + P_1 \ne 0$, the solution
satisfies $C_1 |P_0 + P_1| t^{-n/4} \le \|u(t)\|_2 \le C_2 I_{0,n/2+ε-1} t^{-n/4}$ for
sufficiently large $t$. -/
theorem theorem_optimal_decay_high_dim {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemL1Weighted 1 (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY ((n : ℝ) / 2 + ε) u₀ →
        MemL1Weighted 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) → MemY (((n : ℝ) - 2) / 2 + ε) u₁ →
        fourierMass (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) +
          fourierMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ≠ 0 →
        ∃ T₁ > 0, ∀ t ≥ T₁,
          C₁ * ‖fourierMass (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) +
              fourierMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)‖ * t ^ (-(n : ℝ) / 4) ≤
            ‖plateSolution u₀ u₁ t‖ ∧
          ‖plateSolution u₀ u₁ t‖ ≤
            C₂ * initialDataNorm ((n : ℝ) / 2 + ε - 1) u₀ u₁ * t ^ (-(n : ℝ) / 4) := by
  let l : ℝ := (n : ℝ) / 2 + ε - 1
  have hl0 : 0 ≤ l := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [l]; linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, h⟩ := theorem_supercritical_optimal_decay
    (Nat.le_trans (by decide : 1 ≤ 4) hn) hl0 (by dsimp only [l]; linarith)
  refine ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y hP ↦ ?_⟩
  rw [show (n : ℝ) / 2 + ε = l + 1 by dsimp only [l]; ring] at hu₀Y
  rw [show ((n : ℝ) - 2) / 2 + ε = l by dsimp only [l]; ring] at hu₁Y
  exact h u₀ u₁ hu₀L hu₀Y hu₁L hu₁Y hP

end Papers.arxiv_2104_08468
