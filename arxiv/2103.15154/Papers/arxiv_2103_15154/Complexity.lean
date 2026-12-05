module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v1), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_15154.JointBeamforming
public import Papers.arxiv_2103_15154.SelfInterference

/-!
# Computational Complexity Analysis

Formalizes the step-by-step and overall computational complexity analysis for Algorithm 1 and
Algorithm 2:
1. structural dimension identities linking `(P_2)`, `(P_3)`, and Algorithm 2 normal-equation
   matrices to `K * M` and `N`;
2. stepwise operation-count formulas for Algorithm 1 and Algorithm 2;
3. explicit uniform dominance bounds and `Asymptotics.IsBigO` reductions to
   `O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))` and `O(I_s K N^3)` both over the valid
   parameter domain (`Filter.principal`) and along asymptotic product filters (`Filter.atTop` and
   `𝓝[>] 0`).

## Main declarations

* `algorithm_matrix_dimensions`
* `alg1RhoComplexity`, `alg1VarpiComplexity`, `alg1WComplexity`, `alg1PsiComplexity`,
  `alg1IterComplexity`, `alg1TotalComplexity`, `alg1TargetComplexity`
* `alg1WComplexity_le`, `alg1PsiComplexity_le`, `alg1TotalComplexity_le`,
  `alg1TotalComplexity_isBigO_principal`, `alg1TotalComplexity_isBigO_atTop`
* `alg2StepComplexity`, `alg2TotalComplexity`, `alg2TargetComplexity`, `alg2TotalComplexity_le`,
  `alg2TotalComplexity_isBigO_principal`, `alg2TotalComplexity_isBigO_atTop`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v1`):
* Section VI-B: computational complexity of Algorithm 1 via Eqs. (14),
  (15), (17), and (20), yielding `O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))`; and of
  Algorithm 2 via Eqs. (30)-(31), yielding `O(I_s K N^3)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2103_15154

/-- Structural matrix dimensions underlying the complexity of `(P_2)`, `(P_3)`, `φ`, and `φ'`:
`p2SystemMatrix` has dimension `K M × K M` while `p3SystemMatrix`, `siPhiMatrix`, and
`siPhiPrimeMatrix` have dimension `N × N`. -/
theorem algorithm_matrix_dimensions (sys : ActiveRISSystem) :
    Fintype.card (Fin sys.K × Fin sys.M) = sys.K * sys.M ∧
      Fintype.card (Fin sys.N) = sys.N :=
  ⟨by simp [Fintype.card_prod], Fintype.card_fin _⟩

/-- Complexity `KM` of updating `ρ` in Algorithm 1. -/
def alg1RhoComplexity (K M : ℕ) : ℝ :=
  (K : ℝ) * (M : ℝ)

lemma alg1RhoComplexity_def :
    alg1RhoComplexity = fun (K M : ℕ) ↦ (K : ℝ) * (M : ℝ) := by rfl

@[simp] lemma alg1RhoComplexity_apply (K M : ℕ) :
    alg1RhoComplexity K M = (K : ℝ) * (M : ℝ) := by rfl

/-- Complexity `K^2 M + K N` of updating `ϖ` in Algorithm 1. -/
def alg1VarpiComplexity (K M N : ℕ) : ℝ :=
  (K : ℝ) ^ 2 * (M : ℝ) + (K : ℝ) * (N : ℝ)

lemma alg1VarpiComplexity_def :
    alg1VarpiComplexity = fun (K M N : ℕ) ↦ (K : ℝ) ^ 2 * (M : ℝ) + (K : ℝ) * (N : ℝ) := by rfl

@[simp] lemma alg1VarpiComplexity_apply (K M N : ℕ) :
    alg1VarpiComplexity K M N = (K : ℝ) ^ 2 * (M : ℝ) + (K : ℝ) * (N : ℝ) := by rfl

/-- Complexity `log₂(1/ε) √(MK + 2) (1 + MK) M^3 K^3` of updating `w` via `(P_2)`. -/
def alg1WComplexity (M K : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (1 / ε) * Real.sqrt ((M : ℝ) * K + 2) * (1 + (M : ℝ) * K) *
    ((M : ℝ) ^ 3 * (K : ℝ) ^ 3)

lemma alg1WComplexity_def :
    alg1WComplexity = fun (M K : ℕ) (ε : ℝ) ↦
      Real.logb 2 (1 / ε) * Real.sqrt ((M : ℝ) * K + 2) * (1 + (M : ℝ) * K) *
        ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) := by rfl

@[simp] lemma alg1WComplexity_apply (M K : ℕ) (ε : ℝ) :
    alg1WComplexity M K ε =
      Real.logb 2 (1 / ε) * Real.sqrt ((M : ℝ) * K + 2) * (1 + (M : ℝ) * K) *
        ((M : ℝ) ^ 3 * (K : ℝ) ^ 3) := by rfl

/-- Complexity `log₂(1/ε) √(N + 1) (1 + 2N) N^3` of updating `Ψ` via `(P_3)`. -/
def alg1PsiComplexity (N : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (1 / ε) * Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3

lemma alg1PsiComplexity_def :
    alg1PsiComplexity = fun (N : ℕ) (ε : ℝ) ↦
      Real.logb 2 (1 / ε) * Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3 := by rfl

@[simp] lemma alg1PsiComplexity_apply (N : ℕ) (ε : ℝ) :
    alg1PsiComplexity N ε =
      Real.logb 2 (1 / ε) * Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3 := by rfl

/-- Per-iteration combined complexity of Algorithm 1 summing all four subproblem steps. -/
def alg1IterComplexity (M N K : ℕ) (ε : ℝ) : ℝ :=
  alg1RhoComplexity K M + alg1VarpiComplexity K M N +
    alg1WComplexity M K ε + alg1PsiComplexity N ε

lemma alg1IterComplexity_def :
    alg1IterComplexity = fun (M N K : ℕ) (ε : ℝ) ↦
      alg1RhoComplexity K M + alg1VarpiComplexity K M N +
        alg1WComplexity M K ε + alg1PsiComplexity N ε := by rfl

@[simp] lemma alg1IterComplexity_apply (M N K : ℕ) (ε : ℝ) :
    alg1IterComplexity M N K ε =
      alg1RhoComplexity K M + alg1VarpiComplexity K M N +
        alg1WComplexity M K ε + alg1PsiComplexity N ε := by rfl

/-- Total `I_o`-iteration complexity of Algorithm 1. -/
def alg1TotalComplexity (Io M N K : ℕ) (ε : ℝ) : ℝ :=
  (Io : ℝ) * alg1IterComplexity M N K ε

lemma alg1TotalComplexity_def :
    alg1TotalComplexity = fun (Io M N K : ℕ) (ε : ℝ) ↦
      (Io : ℝ) * alg1IterComplexity M N K ε := by rfl

@[simp] lemma alg1TotalComplexity_apply (Io M N K : ℕ) (ε : ℝ) :
    alg1TotalComplexity Io M N K ε = (Io : ℝ) * alg1IterComplexity M N K ε := by rfl

/-- Target overall asymptotic complexity `log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5})` of
Algorithm 1. -/
def alg1TargetComplexity (Io M N K : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (1 / ε) * (Io : ℝ) *
    ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))

lemma alg1TargetComplexity_def :
    alg1TargetComplexity = fun (Io M N K : ℕ) (ε : ℝ) ↦
      Real.logb 2 (1 / ε) * (Io : ℝ) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := by rfl

@[simp] lemma alg1TargetComplexity_apply (Io M N K : ℕ) (ε : ℝ) :
    alg1TargetComplexity Io M N K ε =
      Real.logb 2 (1 / ε) * (Io : ℝ) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := by rfl

/-- Per-update complexity `(K + 1) N^3 + (K + 1) N^2` of updating `φ` or `φ'` in Algorithm 2. -/
def alg2StepComplexity (K N : ℕ) : ℝ :=
  ((K : ℝ) + 1) * (N : ℝ) ^ 3 + ((K : ℝ) + 1) * (N : ℝ) ^ 2

lemma alg2StepComplexity_def :
    alg2StepComplexity =
      fun (K N : ℕ) ↦ ((K : ℝ) + 1) * (N : ℝ) ^ 3 + ((K : ℝ) + 1) * (N : ℝ) ^ 2 := by rfl

@[simp] lemma alg2StepComplexity_apply (K N : ℕ) :
    alg2StepComplexity K N =
      ((K : ℝ) + 1) * (N : ℝ) ^ 3 + ((K : ℝ) + 1) * (N : ℝ) ^ 2 := by rfl

/-- Total `I_s`-iteration complexity of Algorithm 2 (two updates per iteration). -/
def alg2TotalComplexity (Is K N : ℕ) : ℝ :=
  (Is : ℝ) * (2 * alg2StepComplexity K N)

lemma alg2TotalComplexity_def :
    alg2TotalComplexity = fun (Is K N : ℕ) ↦ (Is : ℝ) * (2 * alg2StepComplexity K N) := by rfl

@[simp] lemma alg2TotalComplexity_apply (Is K N : ℕ) :
    alg2TotalComplexity Is K N = (Is : ℝ) * (2 * alg2StepComplexity K N) := by rfl

/-- Target overall asymptotic complexity `I_s K N^3` of Algorithm 2. -/
def alg2TargetComplexity (Is K N : ℕ) : ℝ :=
  (Is : ℝ) * (K : ℝ) * (N : ℝ) ^ 3

lemma alg2TargetComplexity_def :
    alg2TargetComplexity = fun (Is K N : ℕ) ↦ (Is : ℝ) * (K : ℝ) * (N : ℝ) ^ 3 := by rfl

@[simp] lemma alg2TargetComplexity_apply (Is K N : ℕ) :
    alg2TargetComplexity Is K N = (Is : ℝ) * (K : ℝ) * (N : ℝ) ^ 3 := by rfl

private lemma one_le_logb_two_one_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ Real.logb 2 (1 / ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2le : 2 ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  rw [Real.logb, one_le_div hlog2]
  exact Real.log_le_log zero_lt_two h2le

private lemma rpow_half_mul_self_mul_cube {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x * x ^ 3 = x ^ (4.5 : ℝ) := by
  have h1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
  have h3 : x ^ (3 : ℕ) = x ^ (3 : ℝ) := by rw [← Real.rpow_natCast x 3]; norm_num
  rw [h3]
  nth_rw 2 [h1]
  rw [← Real.rpow_add hx, ← Real.rpow_add hx]
  norm_num

/-- Explicit upper bound `alg1WComplexity ≤ 2 √3 · log₂(1/ε) M^{4.5} K^{4.5}` for `M, K ≥ 1`
and `0 < ε ≤ 1/2`. -/
theorem alg1WComplexity_le {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    alg1WComplexity M K ε ≤
      2 * Real.sqrt 3 * (Real.logb 2 (1 / ε) * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ))) := by
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set x : ℝ := (M : ℝ) * K
  have hx_ge : 1 ≤ x := one_le_mul_of_one_le_of_one_le hM_ge hK_ge
  have hx_pos : 0 < x := by linarith
  have hsqrt : Real.sqrt (x + 2) ≤ Real.sqrt 3 * x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1x : 1 + x ≤ 2 * x := by linarith
  have hprod : Real.sqrt (x + 2) * (1 + x) * x ^ 3 ≤
      (2 * Real.sqrt 3) * (x ^ (1 / 2 : ℝ) * x * x ^ 3) := by
    have h1 : Real.sqrt (x + 2) * (1 + x) ≤ (Real.sqrt 3 * x ^ (1 / 2 : ℝ)) * (2 * x) :=
      mul_le_mul hsqrt h1x (by positivity) (by positivity)
    have h2 : Real.sqrt (x + 2) * (1 + x) * x ^ 3 ≤
        (Real.sqrt 3 * x ^ (1 / 2 : ℝ)) * (2 * x) * x ^ 3 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [h2, show (Real.sqrt 3 * x ^ (1 / 2 : ℝ)) * (2 * x) * x ^ 3 =
      (2 * Real.sqrt 3) * (x ^ (1 / 2 : ℝ) * x * x ^ 3) by ring]
  rw [rpow_half_mul_self_mul_cube hx_pos,
    show x ^ (4.5 : ℝ) = (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) from
      Real.mul_rpow (by positivity) (by positivity)] at hprod
  have hlog : 0 ≤ Real.logb 2 (1 / ε) := le_trans zero_le_one (one_le_logb_two_one_div hε0 hε1)
  rw [alg1WComplexity_apply, show (M : ℝ) ^ 3 * (K : ℝ) ^ 3 = x ^ 3 by simp only [x]; ring]
  have hmul := mul_le_mul_of_nonneg_left hprod hlog
  linarith [hmul, show Real.logb 2 (1 / ε) * Real.sqrt (x + 2) * (1 + x) * x ^ 3 =
    Real.logb 2 (1 / ε) * (Real.sqrt (x + 2) * (1 + x) * x ^ 3) by ring]

/-- Explicit upper bound `alg1PsiComplexity ≤ 3 √2 · log₂(1/ε) N^{4.5}` for `N ≥ 1` and
`0 < ε ≤ 1/2`. -/
theorem alg1PsiComplexity_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    alg1PsiComplexity N ε ≤ 3 * Real.sqrt 2 * (Real.logb 2 (1 / ε) * (N : ℝ) ^ (4.5 : ℝ)) := by
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hsqrt : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1N : 1 + 2 * (N : ℝ) ≤ 3 * (N : ℝ) := by linarith
  have hprod : Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3 ≤
      (3 * Real.sqrt 2) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) ^ 3) := by
    have h1 : Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) ≤
        (Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (3 * (N : ℝ)) :=
      mul_le_mul hsqrt h1N (by positivity) (by positivity)
    have h2 : Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3 ≤
        (Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (3 * (N : ℝ)) * (N : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [h2, show (Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (3 * (N : ℝ)) * (N : ℝ) ^ 3 =
      (3 * Real.sqrt 2) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) ^ 3) by ring]
  rw [rpow_half_mul_self_mul_cube hN_pos] at hprod
  have hlog : 0 ≤ Real.logb 2 (1 / ε) := le_trans zero_le_one (one_le_logb_two_one_div hε0 hε1)
  rw [alg1PsiComplexity_apply]
  have hmul := mul_le_mul_of_nonneg_left hprod hlog
  linarith [hmul, show Real.logb 2 (1 / ε) * Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) *
      (N : ℝ) ^ 3 =
    Real.logb 2 (1 / ε) * (Real.sqrt ((N : ℝ) + 1) * (1 + 2 * (N : ℝ)) * (N : ℝ) ^ 3) by ring]

/-- Uniform pointwise dominance of Algorithm 1's total operation count by
`(3 + 2 √3 + 3 √2) · log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5})`. -/
theorem alg1TotalComplexity_le {Io M N K : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 1 ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ‖alg1TotalComplexity Io M N K ε‖ ≤
      (3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) * ‖alg1TargetComplexity Io M N K ε‖ := by
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog : 1 ≤ Real.logb 2 (1 / ε) := one_le_logb_two_one_div hε0 hε1
  have hM45 : (M : ℝ) ≤ (M : ℝ) ^ (4.5 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hM_ge (by norm_num : (1 : ℝ) ≤ 4.5)
  have hK45 : (K : ℝ) ≤ (K : ℝ) ^ (4.5 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hK_ge (by norm_num : (1 : ℝ) ≤ 4.5)
  have hK2_45 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ (4.5 : ℝ) := by
    rw [show (K : ℝ) ^ (2 : ℕ) = (K : ℝ) ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hK_ge (by norm_num : (2 : ℝ) ≤ 4.5)
  have hN2_45 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (4.5 : ℝ) := by
    rw [show (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge (by norm_num : (2 : ℝ) ≤ 4.5)
  have h1_M45 : (1 : ℝ) ≤ (M : ℝ) ^ (4.5 : ℝ) := le_trans hM_ge hM45
  have hKM : (K : ℝ) * M ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
    calc
      (K : ℝ) * M = M * K := mul_comm _ _
      _ ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
        mul_le_mul hM45 hK45 (by positivity) (by positivity)
  have hK2M : (K : ℝ) ^ 2 * M ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
    calc
      (K : ℝ) ^ 2 * M = M * (K : ℝ) ^ 2 := mul_comm _ _
      _ ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
        mul_le_mul hM45 hK2_45 (by positivity) (by positivity)
  have hKN : (K : ℝ) * N ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ) := by
    rcases le_total (K : ℝ) (N : ℝ) with hle | hle
    · have h1 : (K : ℝ) * N ≤ (N : ℝ) ^ 2 := by nlinarith
      linarith [h1, hN2_45, show (0 : ℝ) ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) by positivity]
    · have h1 : (K : ℝ) * N ≤ (K : ℝ) ^ 2 := by nlinarith
      have h2 : (K : ℝ) ^ 2 ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) := by
        calc
          (K : ℝ) ^ 2 = 1 * (K : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) :=
            mul_le_mul h1_M45 hK2_45 (by positivity) (by positivity)
      linarith [h1, h2, show (0 : ℝ) ≤ (N : ℝ) ^ (4.5 : ℝ) by positivity]
  have hS_pos : 0 ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ) := by
    positivity
  have hrho : alg1RhoComplexity K M ≤
      Real.logb 2 (1 / ε) * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := by
    rw [alg1RhoComplexity_apply]
    calc
      (K : ℝ) * M ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ) := by
        linarith [hKM, show (0 : ℝ) ≤ (N : ℝ) ^ (4.5 : ℝ) by positivity]
      _ = 1 * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := (one_mul _).symm
      _ ≤ Real.logb 2 (1 / ε) *
            ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog hS_pos
  have hvarpi : alg1VarpiComplexity K M N ≤
      2 * (Real.logb 2 (1 / ε) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by
    rw [alg1VarpiComplexity_apply]
    have hsum : (K : ℝ) ^ 2 * M + (K : ℝ) * N ≤
        2 * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := by
      linarith [hK2M, hKN, show (0 : ℝ) ≤ (N : ℝ) ^ (4.5 : ℝ) by positivity]
    calc
      (K : ℝ) ^ 2 * M + (K : ℝ) * N
          ≤ 2 * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)) := hsum
      _ = 2 * (1 * ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by ring
      _ ≤ 2 * (Real.logb 2 (1 / ε) *
            ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog hS_pos) zero_le_two
  have hw : alg1WComplexity M K ε ≤
      2 * Real.sqrt 3 * (Real.logb 2 (1 / ε) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by
    refine (alg1WComplexity_le hM hK hε0 hε1).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
    linarith [show (0 : ℝ) ≤ (N : ℝ) ^ (4.5 : ℝ) by positivity]
  have hpsi : alg1PsiComplexity N ε ≤
      3 * Real.sqrt 2 * (Real.logb 2 (1 / ε) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by
    refine (alg1PsiComplexity_le hN hε0 hε1).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
    linarith [show (0 : ℝ) ≤ (M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) by positivity]
  have hiter : alg1IterComplexity M N K ε ≤ (3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) *
      (Real.logb 2 (1 / ε) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) := by
    rw [alg1IterComplexity_apply]
    linarith [hrho, hvarpi, hw, hpsi]
  have htot : alg1TotalComplexity Io M N K ε ≤
      (3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) * alg1TargetComplexity Io M N K ε := by
    rw [alg1TotalComplexity_apply, alg1TargetComplexity_apply]
    have hmul := mul_le_mul_of_nonneg_left hiter (Nat.cast_nonneg Io)
    linarith [hmul, show (Io : ℝ) * ((3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) *
        (Real.logb 2 (1 / ε) *
          ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ)))) =
      (3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2) * (Real.logb 2 (1 / ε) * (Io : ℝ) *
        ((M : ℝ) ^ (4.5 : ℝ) * (K : ℝ) ^ (4.5 : ℝ) + (N : ℝ) ^ (4.5 : ℝ))) by ring]
  have htot_nn : 0 ≤ alg1TotalComplexity Io M N K ε := by
    rw [alg1TotalComplexity_apply, alg1IterComplexity_apply]
    have hlog_nn : 0 ≤ Real.logb 2 (1 / ε) := le_trans zero_le_one hlog
    have hw_nn : 0 ≤ alg1WComplexity M K ε := by rw [alg1WComplexity_apply]; positivity
    have hpsi_nn : 0 ≤ alg1PsiComplexity N ε := by rw [alg1PsiComplexity_apply]; positivity
    have hrho_nn : 0 ≤ alg1RhoComplexity K M := by rw [alg1RhoComplexity_apply]; positivity
    have hvarpi_nn : 0 ≤ alg1VarpiComplexity K M N := by rw [alg1VarpiComplexity_apply]; positivity
    positivity
  have htarg_nn : 0 ≤ alg1TargetComplexity Io M N K ε := by
    rw [alg1TargetComplexity_apply]
    have hlog_nn : 0 ≤ Real.logb 2 (1 / ε) := le_trans zero_le_one hlog
    positivity
  rwa [Real.norm_of_nonneg htot_nn, Real.norm_of_nonneg htarg_nn]

/-- **Overall Algorithm 1 complexity (`IsBigO` over the full parameter domain)**:
`alg1TotalComplexity Io M N K ε = O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))` uniformly over all
`Io ≥ 0`, `M, N, K ≥ 1`, and `0 < ε ≤ 1/2`. -/
theorem alg1TotalComplexity_isBigO_principal :
    (fun p : (ℕ × ℕ × ℕ × ℕ) × ℝ ↦
        alg1TotalComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) =O[
      Filter.principal {p : (ℕ × ℕ × ℕ × ℕ) × ℝ |
        1 ≤ p.1.2.1 ∧ 1 ≤ p.1.2.2.1 ∧ 1 ≤ p.1.2.2.2 ∧ 0 < p.2 ∧ p.2 ≤ 1 / 2}]
      (fun p ↦ alg1TargetComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2, Filter.eventually_principal.mpr fun p hp ↦ ?_⟩
  exact alg1TotalComplexity_le hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

/-- **Overall Algorithm 1 complexity (`IsBigO` along the asymptotic filter)**:
`alg1TotalComplexity = O(log₂(1/ε) I_o (M^{4.5} K^{4.5} + N^{4.5}))` as `I_o, M, N, K → ∞` and
`ε → 0⁺`. -/
theorem alg1TotalComplexity_isBigO_atTop :
    (fun p : (ℕ × ℕ × ℕ × ℕ) × ℝ ↦
        alg1TotalComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) =O[
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p ↦ alg1TargetComplexity p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 + 2 * Real.sqrt 3 + 3 * Real.sqrt 2, ?_⟩
  have hM : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), 1 ≤ p.1.2.1 :=
    (Filter.tendsto_fst.comp (Filter.tendsto_snd.comp Filter.tendsto_fst)).eventually
      (eventually_ge_atTop 1)
  have hN : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), 1 ≤ p.1.2.2.1 :=
    (Filter.tendsto_fst.comp (Filter.tendsto_snd.comp (Filter.tendsto_snd.comp
      Filter.tendsto_fst))).eventually (eventually_ge_atTop 1)
  have hK : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), 1 ≤ p.1.2.2.2 :=
    (Filter.tendsto_snd.comp (Filter.tendsto_snd.comp (Filter.tendsto_snd.comp
      Filter.tendsto_fst))).eventually (eventually_ge_atTop 1)
  have hε0 : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), 0 < p.2 :=
    Filter.tendsto_snd.eventually eventually_mem_nhdsWithin
  have hε1 : ∀ᶠ p : (ℕ × ℕ × ℕ × ℕ) × ℝ in
      (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) ×ˢ 𝓝[>] (0 : ℝ), p.2 ≤ 1 / 2 :=
    Filter.tendsto_snd.eventually
      (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
        nhdsWithin_le_nhds).mono fun _ h ↦ h.le)
  filter_upwards [hM, hN, hK, hε0, hε1] with p hm hn hk h0 h1
  exact alg1TotalComplexity_le hm hn hk h0 h1

/-- Uniform pointwise dominance of Algorithm 2's total operation count by `8 I_s K N^3`. -/
theorem alg2TotalComplexity_le {Is K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    ‖alg2TotalComplexity Is K N‖ ≤ 8 * ‖alg2TargetComplexity Is K N‖ := by
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hstep : alg2StepComplexity K N ≤ 4 * ((K : ℝ) * (N : ℝ) ^ 3) := by
    rw [alg2StepComplexity_apply]
    have hK1 : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
    have hN23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
    have h1 : ((K : ℝ) + 1) * (N : ℝ) ^ 3 ≤ 2 * (K : ℝ) * (N : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ (N : ℝ) ^ 3)
      linarith
    have h2 : ((K : ℝ) + 1) * (N : ℝ) ^ 2 ≤ 2 * (K : ℝ) * (N : ℝ) ^ 3 :=
      (mul_le_mul hK1 hN23 (by positivity) (by positivity)).trans_eq (by ring)
    linarith
  have htot : alg2TotalComplexity Is K N ≤ 8 * alg2TargetComplexity Is K N := by
    rw [alg2TotalComplexity_apply, alg2TargetComplexity_apply]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep zero_le_two)
      (Nat.cast_nonneg Is)
    linarith
  have htot_nn : 0 ≤ alg2TotalComplexity Is K N := by
    rw [alg2TotalComplexity_apply, alg2StepComplexity_apply]; positivity
  have htarg_nn : 0 ≤ alg2TargetComplexity Is K N := by
    rw [alg2TargetComplexity_apply]; positivity
  rwa [Real.norm_of_nonneg htot_nn, Real.norm_of_nonneg htarg_nn]

/-- **Overall Algorithm 2 complexity (`IsBigO` over the full parameter domain)**:
`alg2TotalComplexity Is K N = O(I_s K N^3)` uniformly over all `I_s ≥ 0` and `K, N ≥ 1`. -/
theorem alg2TotalComplexity_isBigO_principal :
    (fun p : ℕ × ℕ × ℕ ↦ alg2TotalComplexity p.1 p.2.1 p.2.2) =O[
      Filter.principal {p : ℕ × ℕ × ℕ | 1 ≤ p.2.1 ∧ 1 ≤ p.2.2}]
      (fun p ↦ alg2TargetComplexity p.1 p.2.1 p.2.2) := by
  rw [Asymptotics.isBigO_iff]
  exact ⟨8, Filter.eventually_principal.mpr fun p hp ↦ alg2TotalComplexity_le hp.1 hp.2⟩

/-- **Overall Algorithm 2 complexity (`IsBigO` along `atTop ×ˢ atTop ×ˢ atTop`)**:
`alg2TotalComplexity Is K N = O(I_s K N^3)` as `I_s, K, N → ∞`. -/
theorem alg2TotalComplexity_isBigO_atTop :
    (fun p : ℕ × ℕ × ℕ ↦ alg2TotalComplexity p.1 p.2.1 p.2.2) =O[
      atTop ×ˢ atTop ×ˢ atTop]
      (fun p ↦ alg2TargetComplexity p.1 p.2.1 p.2.2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
  have hK : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.1 :=
    (Filter.tendsto_fst.comp Filter.tendsto_snd).eventually (eventually_ge_atTop 1)
  have hN : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.2 :=
    (Filter.tendsto_snd.comp Filter.tendsto_snd).eventually (eventually_ge_atTop 1)
  filter_upwards [hK, hN] with p hk hn
  exact alg2TotalComplexity_le hk hn

end Papers.arxiv_2103_15154
