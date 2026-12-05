module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Li, Hongyu Qin, Jiwei Zhang,
   "Sharp pointwise-in-time error estimate of L1 scheme for nonlinear subdiffusion equations",
   arXiv:2101.04554, https://arxiv.org/abs/2101.04554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04554.TruncationError
public import Papers.arxiv_2101_04554.FractionalGronwall

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Main Convergence Theorem and Corollaries for `arxiv-2101.04554`

Formalization of Section 2 (Theorem 2.1 and Remark 2.2) of Dongfang Li, Hongyu Qin, and Jiwei
Zhang, *"Sharp pointwise-in-time error estimate of L1 scheme for nonlinear subdiffusion equations"*
(`arXiv:2101.04554`), using only standard Lean axioms:

- `exists_unique_fullyDiscreteSolution`: existence and uniqueness of the fully discrete L1 +
  central finite difference scheme (Theorem 2.1, part 1, `main.tex:337-340`), proved via the Banach
  fixed-point theorem on `InteriorGrid d M → ℝ`.
- `caputoL1Diff_error_norm_le`: discrete maximum principle error inequality for the $\ell^\infty$
  error norm (`main.tex:361-387`, eq. (2.8)).
- `theorem_2_1_lt_one`, `theorem_2_1_gt_one`, `theorem_2_1`: sharp pointwise-in-time error
  estimates for both regularity regimes $0 < \sigma < 1$ and $1 < \sigma \le 2$ (Theorem 2.1,
  eq. (2.7)).
- `remark_2_2_near_zero`, `remark_2_2_away_from_zero`, `remark_2_2_global_max`: the three
  corollaries of Remark 2.2 (`main.tex:400-422`, eqs. (2.9)–(2.11)).
- `nonvacuity_stationary_sine` and `theorem_2_1_nonvacuous_instantiation`: explicit non-zero
  stationary sine solution inhabiting all standing hypotheses of Theorem 2.1.
-/

namespace Papers.arxiv_2101_04554

open MeasureTheory NumericalAnalysis Set

public section

/-! ### Existence and Uniqueness of the Fully Discrete Scheme -/

/-- Sum of the $2d$ axial neighbor values of a grid function (extended by $0$ on $\partial\Omega$)
around an interior index `i`. -/
private noncomputable def neighborSum {d M : ℕ} (V : InteriorGrid d M → ℝ)
    (i : InteriorGrid d M) : ℝ :=
  ∑ j : Fin d,
    (gridExt V (Function.update (interiorToInt i) j (interiorToInt i j - 1)) +
      gridExt V (Function.update (interiorToInt i) j (interiorToInt i j + 1)))

/-- Linearity of `neighborSum` under subtraction. -/
private lemma neighborSum_sub {d M : ℕ} (V W : InteriorGrid d M → ℝ) (i : InteriorGrid d M) :
    neighborSum V i - neighborSum W i = neighborSum (fun k ↦ V k - W k) i := by
  dsimp only [neighborSum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gridExt_sub, gridExt_sub]
  ring

/-- $\ell^\infty$ bound $|{\rm neighborSum}(V, i)| \le 2 d \|V\|_\infty$. -/
private lemma abs_neighborSum_le {d M : ℕ} (V : InteriorGrid d M → ℝ) (i : InteriorGrid d M) :
    |neighborSum V i| ≤ 2 * (d : ℝ) * ‖V‖ := by
  dsimp only [neighborSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin d,
        |gridExt V (Function.update (interiorToInt i) j (interiorToInt i j - 1)) +
          gridExt V (Function.update (interiorToInt i) j (interiorToInt i j + 1))|
      ≤ ∑ _j : Fin d, (2 * ‖V‖) := by
        refine Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans ?_
        have h1 := abs_gridExt_le_norm V
          (Function.update (interiorToInt i) j (interiorToInt i j - 1))
        have h2 := abs_gridExt_le_norm V
          (Function.update (interiorToInt i) j (interiorToInt i j + 1))
        linarith
    _ = 2 * (d : ℝ) * ‖V‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- History contribution at time level `n` in the L1 scheme:
$\tau^{-\alpha} \bigl(\sum_{k = 1}^{n - 1} (a_{n - k - 1}^{(\alpha)} - a_{n - k}^{(\alpha)})
U^k_i + a_{n - 1}^{(\alpha)} U^0_i\bigr)$. -/
private noncomputable def stepHistory {d M : ℕ} (α τ : ℝ)
    (U : ℕ → InteriorGrid d M → ℝ) (n : ℕ) (i : InteriorGrid d M) : ℝ :=
  ((∑ k ∈ Finset.Ico 1 n,
      (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * U k i) +
    caputoL1Weight α (n - 1) * U 0 i) / τ ^ α

/-- Fixed-point operator for a single implicit time step of the fully discrete L1 scheme. -/
private noncomputable def stepMap {d M : ℕ} (c₀ h : ℝ) (f : ℝ → ℝ)
    (H : InteriorGrid d M → ℝ) (V : InteriorGrid d M → ℝ) : InteriorGrid d M → ℝ :=
  fun i ↦
    (1 / (c₀ + 2 * (d : ℝ) / h ^ 2)) * ((1 / h ^ 2) * neighborSum V i + f (V i) + H i)

/-- Neighbor sum decomposition of the discrete central finite difference Laplacian. -/
private lemma discreteLaplacian_eq_neighbor_sub {d M : ℕ} (h : ℝ)
    (V : InteriorGrid d M → ℝ) (i : InteriorGrid d M) :
    discreteLaplacian h V i =
      (1 / h ^ 2) * neighborSum V i - (2 * (d : ℝ) / h ^ 2) * V i := by
  rw [discreteLaplacian_def, neighborSum]
  have hterm : ∀ j : Fin d,
      centralDiffDir h V i j =
        (1 / h ^ 2) *
          (gridExt V (Function.update (interiorToInt i) j (interiorToInt i j - 1)) +
            gridExt V (Function.update (interiorToInt i) j (interiorToInt i j + 1))) -
          (2 / h ^ 2) * V i := fun j ↦ by
    rw [centralDiffDir_def]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Decomposition of `caputoL1Diff` into the diagonal term at step `n` minus the history term. -/
private lemma caputoL1Diff_eq_diag_sub_history {d M : ℕ} (α τ : ℝ)
    (U : ℕ → InteriorGrid d M → ℝ) (n : ℕ) (i : InteriorGrid d M) :
    caputoL1Diff α τ (fun k ↦ U k i) n =
      (caputoL1Weight α 0 / τ ^ α) * U n i - stepHistory α τ U n i := by
  rw [caputoL1Diff_def, stepHistory]
  ring

/-- `stepHistory` at step `n ≥ 1` depends only on grid values at indices strictly less than `n`. -/
private lemma stepHistory_congr {d M : ℕ} (α τ : ℝ)
    {U₁ U₂ : ℕ → InteriorGrid d M → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hprev : ∀ k < n, U₁ k = U₂ k) :
    stepHistory α τ U₁ n = stepHistory α τ U₂ n := by
  funext i
  dsimp only [stepHistory]
  have h0 : U₁ 0 i = U₂ 0 i := congrFun (hprev 0 (by omega)) i
  have hsum :
      ∑ k ∈ Finset.Ico 1 n,
        (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * U₁ k i =
      ∑ k ∈ Finset.Ico 1 n,
        (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * U₂ k i :=
    Finset.sum_congr rfl fun k hk ↦ by rw [congrFun (hprev k (Finset.mem_Ico.mp hk).2) i]
  rw [h0, hsum]

/-- At step `n`, a grid function satisfies the discrete PDE if and only if it is a fixed point of
`stepMap`. -/
private lemma discretePDE_iff_isFixedPt {d M : ℕ} {α τ h : ℝ} {f : ℝ → ℝ}
    (hc₀ : 0 < caputoL1Weight α 0 / τ ^ α) (hh : 0 < h)
    (U : ℕ → InteriorGrid d M → ℝ) (n : ℕ) :
    (∀ i : InteriorGrid d M,
      caputoL1Diff α τ (fun k ↦ U k i) n = discreteLaplacian h (U n) i + f (U n i)) ↔
    Function.IsFixedPt (stepMap (caputoL1Weight α 0 / τ ^ α) h f (stepHistory α τ U n)) (U n) := by
  set c₀ := caputoL1Weight α 0 / τ ^ α
  set denom := c₀ + 2 * (d : ℝ) / h ^ 2
  have hdenom_pos : 0 < denom := by positivity
  rw [Function.IsFixedPt, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [caputoL1Diff_eq_diag_sub_history, discreteLaplacian_eq_neighbor_sub]
  dsimp only [stepMap]
  constructor
  · intro heq
    have hmul : denom * U n i =
        (1 / h ^ 2) * neighborSum (U n) i + f (U n i) + stepHistory α τ U n i := by
      dsimp only [denom, c₀] at *; linarith
    rw [← hmul, ← mul_assoc, one_div_mul_cancel hdenom_pos.ne', one_mul]
  · intro hfix
    have hmul := congrArg (denom * ·) hfix
    rw [← mul_assoc, mul_one_div_cancel hdenom_pos.ne', one_mul] at hmul
    dsimp only [denom, c₀] at hmul
    linarith

/-- `stepMap` is a strict contraction in the $\ell^\infty$ norm whenever $L < c_0$. -/
private lemma stepMap_contractingWith {d M : ℕ} {c₀ h L : ℝ} {f : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hh : 0 < h) (hL : 0 ≤ L) (hLc₀ : L < c₀)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (H : InteriorGrid d M → ℝ) :
    ContractingWith
      ⟨(2 * (d : ℝ) / h ^ 2 + L) / (c₀ + 2 * (d : ℝ) / h ^ 2), by positivity⟩
      (stepMap c₀ h f H) := by
  set denom := c₀ + 2 * (d : ℝ) / h ^ 2
  have hdenom_pos : 0 < denom := by positivity
  set K : NNReal := ⟨(2 * (d : ℝ) / h ^ 2 + L) / denom, by positivity⟩
  have hK_val : (K : ℝ) = (2 * (d : ℝ) / h ^ 2 + L) / denom := rfl
  have hK_lt_one : K < 1 := by
    change ((2 * (d : ℝ) / h ^ 2 + L) / denom : ℝ) < 1
    rw [div_lt_one hdenom_pos]
    dsimp only [denom]; linarith
  refine ⟨hK_lt_one, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))).2 fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  dsimp only [stepMap]
  have hdiff :
      1 / denom * (1 / h ^ 2 * neighborSum V i + f (V i) + H i) -
        1 / denom * (1 / h ^ 2 * neighborSum W i + f (W i) + H i) =
      1 / denom * (1 / h ^ 2 * neighborSum (fun k ↦ V k - W k) i + (f (V i) - f (W i))) := by
    rw [← neighborSum_sub]; ring
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hdenom_pos)]
  have hsum_bd : |neighborSum (fun k ↦ V k - W k) i| ≤ 2 * (d : ℝ) * ‖V - W‖ :=
    abs_neighborSum_le (V - W) i
  have hf_bd : |f (V i) - f (W i)| ≤ L * ‖V - W‖ :=
    (hf (V i) (W i)).trans (mul_le_mul_of_nonneg_left
      (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (V - W) i) hL)
  have hinner :
      |1 / h ^ 2 * neighborSum (fun k ↦ V k - W k) i + (f (V i) - f (W i))| ≤
        (2 * (d : ℝ) / h ^ 2 + L) * ‖V - W‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 2)]
    have h1 := mul_le_mul_of_nonneg_left hsum_bd (by positivity : (0 : ℝ) ≤ 1 / h ^ 2)
    have h2 : 1 / h ^ 2 * (2 * (d : ℝ) * ‖V - W‖) = (2 * (d : ℝ) / h ^ 2) * ‖V - W‖ := by ring
    linarith
  calc 1 / denom * |1 / h ^ 2 * neighborSum (fun k ↦ V k - W k) i + (f (V i) - f (W i))|
      ≤ 1 / denom * ((2 * (d : ℝ) / h ^ 2 + L) * ‖V - W‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (K : ℝ) * ‖V - W‖ := by rw [hK_val]; ring

/-- **Theorem 2.1 (part 1: existence and uniqueness)** of Li, Qin, and Zhang (`arXiv:2101.04554`,
`main.tex:337-340`): whenever $\Gamma(2 - \alpha) L \tau^\alpha < 1$, the fully discrete L1 +
central finite difference scheme admits a unique solution on time steps $0 \le n \le N$. -/
theorem exists_unique_fullyDiscreteSolution {d M N : ℕ} {α Ldom T L : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ}
    (hα1 : α < 1) (hLdom : 0 < Ldom) (hT : 0 < T)
    (hL : 0 ≤ L) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hτ : Real.Gamma (2 - α) * L * (T / (N : ℝ)) ^ α < 1) :
    (∃ U : ℕ → InteriorGrid d M → ℝ,
      IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U) ∧
    (∀ U₁ U₂ : ℕ → InteriorGrid d M → ℝ,
      IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U₁ →
      IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U₂ →
      ∀ n ≤ N, U₁ n = U₂ n) := by
  set τ : ℝ := T / (N : ℝ)
  set h : ℝ := Ldom / (M : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hτ_pos : 0 < τ := div_pos hT hNpos
  have hh_pos : 0 < h := div_pos hLdom hMpos
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hτα_pos : 0 < τ ^ α := Real.rpow_pos_of_pos hτ_pos α
  set c₀ : ℝ := caputoL1Weight α 0 / τ ^ α
  have hc₀_eq : c₀ = 1 / (Real.Gamma (2 - α) * τ ^ α) := by
    dsimp only [c₀]; rw [caputoL1Weight_zero]; ring
  have hc₀_pos : 0 < c₀ := by rw [hc₀_eq]; positivity
  have hLc₀ : L < c₀ := by
    rw [hc₀_eq, lt_div_iff₀ (mul_pos hG2α hτα_pos)]; linarith
  have hcontr : ∀ H : InteriorGrid d M → ℝ,
      ContractingWith
        ⟨(2 * (d : ℝ) / h ^ 2 + L) / (c₀ + 2 * (d : ℝ) / h ^ 2), by positivity⟩
        (stepMap c₀ h f H) :=
    fun H ↦ stepMap_contractingWith hc₀_pos hh_pos hL hLc₀ hf H
  constructor
  · have hstep_exists : ∀ (m : ℕ),
        ∃ U : ℕ → InteriorGrid d M → ℝ,
          (∀ i : InteriorGrid d M, U 0 i = u0 (gridPoint Ldom M i)) ∧
          (∀ n : ℕ, 1 ≤ n → n ≤ m → ∀ i : InteriorGrid d M,
            caputoL1Diff α τ (fun k ↦ U k i) n = discreteLaplacian h (U n) i + f (U n i)) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ i ↦ u0 (gridPoint Ldom M i), fun _ ↦ rfl, fun n hn1 hn0 ↦ by omega⟩
      | succ m ih =>
        obtain ⟨Uprev, hU0, hUpde⟩ := ih
        set H := stepHistory α τ Uprev (m + 1)
        obtain ⟨V, hVfix, -, -⟩ :=
          (hcontr H).exists_fixedPoint (0 : InteriorGrid d M → ℝ) (edist_ne_top _ _)
        let Unext : ℕ → InteriorGrid d M → ℝ := fun k ↦ if k = m + 1 then V else Uprev k
        have hprev_eq : ∀ k < m + 1, Unext k = Uprev k := fun k hk ↦
          ite_eq_right_iff.mpr fun hEq ↦ by omega
        refine ⟨Unext, fun i ↦ by rw [hprev_eq 0 (Nat.succ_pos m), hU0 i], ?_⟩
        intro n hn1 hnm1
        rcases eq_or_lt_of_le hnm1 with rfl | hlt
        · rw [discretePDE_iff_isFixedPt hc₀_pos hh_pos]
          have hH_eq : stepHistory α τ Unext (m + 1) = H :=
            stepHistory_congr α τ (Nat.succ_pos m) hprev_eq
          have hUnext_top : Unext (m + 1) = V := ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
          rwa [hH_eq, hUnext_top]
        · intro i
          have hUnext_n : Unext n = Uprev n := hprev_eq n hlt
          have hdiff_eq : caputoL1Diff α τ (fun k ↦ Unext k i) n =
              caputoL1Diff α τ (fun k ↦ Uprev k i) n := by
            rw [caputoL1Diff_eq_diag_sub_history, caputoL1Diff_eq_diag_sub_history, hUnext_n]
            congr 1
            exact congrFun
              (stepHistory_congr α τ hn1 fun k hk ↦ hprev_eq k (lt_trans hk hlt)) i
          rw [hdiff_eq, hUnext_n]
          exact hUpde n hn1 (by omega) i
    obtain ⟨U, hU0, hUpde⟩ := hstep_exists N
    exact ⟨U, (isFullyDiscreteSolution_iff α Ldom T f u0 U).mpr ⟨hU0, hUpde⟩⟩
  · intro U₁ U₂ hU₁ hU₂ n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      rw [isFullyDiscreteSolution_iff] at hU₁ hU₂
      rcases eq_or_ne n 0 with rfl | hn0
      · funext i; rw [hU₁.1 i, hU₂.1 i]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hprev : ∀ k < n, U₁ k = U₂ k := fun k hk ↦ ih k hk (le_trans hk.le hnN)
        have hH : stepHistory α τ U₁ n = stepHistory α τ U₂ n :=
          stepHistory_congr α τ hn1 hprev
        have hfix₁ : Function.IsFixedPt (stepMap c₀ h f (stepHistory α τ U₁ n)) (U₁ n) :=
          (discretePDE_iff_isFixedPt hc₀_pos hh_pos U₁ n).mp (hU₁.2 n hn1 hnN)
        have hfix₂ : Function.IsFixedPt (stepMap c₀ h f (stepHistory α τ U₁ n)) (U₂ n) := by
          rw [hH]
          exact (discretePDE_iff_isFixedPt hc₀_pos hh_pos U₂ n).mp (hU₂.2 n hn1 hnN)
        exact ((hcontr (stepHistory α τ U₁ n)).fixedPoint_unique hfix₁).trans
          ((hcontr (stepHistory α τ U₁ n)).fixedPoint_unique hfix₂).symm

/-! ### Discrete Maximum Principle Error Inequality -/

/-- Upper bound $n \cdot (T / N) \le T$ for any grid step $n \le N$ with $N \ge 1$ and $T > 0$. -/
private lemma time_grid_le_T {T : ℝ} {n N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) (hnN : n ≤ N) :
    (n : ℝ) * (T / (N : ℝ)) ≤ T := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [mul_div_assoc', div_le_iff₀ hNpos]
  have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  nlinarith

/-- **Discrete maximum principle error inequality** (`main.tex:361-387`, eq. (2.8)):
at each time level $1 \le n \le N$, the $\ell^\infty$ grid error norm $e^n = u^n - U^n$ satisfies
$$D_\tau^\alpha \|e^n\|_\infty \le L \|e^n\|_\infty + R_t + \frac{d C_x}{12} h^2$$
whenever $|r^n_i| \le R_t$ for all interior grid points $i$. -/
theorem caputoL1Diff_error_norm_le {d M N : ℕ} {α σ Ldom T C_t C_x L R_t : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    {U : ℕ → InteriorGrid d M → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hLdom : 0 < Ldom) (hT : 0 < T)
    (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u)
    (hU : IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hRt : ∀ i : InteriorGrid d M,
      |caputoL1Residual α (T / (N : ℝ)) (u (gridPoint Ldom M i)) n| ≤ R_t) :
    let τ := T / (N : ℝ)
    let h := Ldom / (M : ℝ)
    let e : ℕ → InteriorGrid d M → ℝ := fun k i ↦ u (gridPoint Ldom M i) ((k : ℝ) * τ) - U k i
    caputoL1Diff α τ (fun k ↦ ‖e k‖) n ≤
      L * ‖e n‖ + R_t + (d : ℝ) * C_x / 12 * h ^ 2 := by
  intro τ h e
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hτ_pos : 0 < τ := div_pos hT hNpos
  have hh_pos : 0 < h := div_pos hLdom hMpos
  have hτα_pos : 0 < τ ^ α := Real.rpow_pos_of_pos hτ_pos α
  have hgrid_nonempty : (Finset.univ : Finset (InteriorGrid d M)).Nonempty :=
    ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |e n i|) hgrid_nonempty
  have hnorm_eq : ‖e n‖ = |e n i₀| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ by
      rw [Real.norm_eq_abs]; exact hi₀_max i (Finset.mem_univ i))
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (e n) i₀)
  set x₀ : Fin d → ℝ := gridPoint Ldom M i₀
  set t_n : ℝ := (n : ℝ) * τ
  have hx₀ : x₀ ∈ boxDomain d Ldom := gridPoint_mem_boxDomain hLdom hM i₀
  have ht_pos : 0 < t_n := mul_pos (by exact_mod_cast (by omega : 0 < n)) hτ_pos
  have ht_le : t_n ≤ T := time_grid_le_T hT hN hnN
  have hpde := hsol.pde x₀ hx₀ t_n ⟨ht_pos, ht_le⟩
  have hcap := caputoDeriv_eq_caputoL1Diff_add_residual α τ (u x₀) n
  have hdisc := ((isFullyDiscreteSolution_iff α Ldom T f u0 U).mp hU).2 n hn1 hnN i₀
  set r_t : ℝ := caputoL1Residual α τ (u x₀) n
  set R_x : ℝ :=
    spatialLaplacian (fun y ↦ u y t_n) x₀ -
      discreteLaplacian h (fun k ↦ u (gridPoint Ldom M k) t_n) i₀
  have herr_eq :
      caputoL1Diff α τ (fun k ↦ e k i₀) n =
        discreteLaplacian h (e n) i₀ + (f (u x₀ t_n) - f (U n i₀)) - r_t + R_x := by
    have h1 := caputoL1Diff_sub α τ (fun k ↦ u x₀ ((k : ℝ) * τ)) (fun k ↦ U k i₀) n
    have h2 := discreteLaplacian_sub h (fun k ↦ u (gridPoint Ldom M k) t_n) (U n) i₀
    dsimp only [e, r_t, R_x, t_n, x₀] at *
    linarith
  set c₀ : ℝ := caputoL1Weight α 0 / τ ^ α
  have hc₀_pos : 0 < c₀ := div_pos (caputoL1Weight_pos hα1 0) hτα_pos
  set denom : ℝ := c₀ + 2 * (d : ℝ) / h ^ 2
  have hdenom_pos : 0 < denom := by positivity
  have hrearr :
      denom * e n i₀ =
        (1 / h ^ 2) * neighborSum (e n) i₀ +
        stepHistory α τ e n i₀ + (f (u x₀ t_n) - f (U n i₀)) - r_t + R_x := by
    rw [caputoL1Diff_eq_diag_sub_history, discreteLaplacian_eq_neighbor_sub] at herr_eq
    dsimp only [denom, c₀]; linarith
  have hneigh_bd : |(1 / h ^ 2) * neighborSum (e n) i₀| ≤ (2 * (d : ℝ) / h ^ 2) * ‖e n‖ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 2)]
    calc 1 / h ^ 2 * |neighborSum (e n) i₀|
        ≤ 1 / h ^ 2 * (2 * (d : ℝ) * ‖e n‖) :=
          mul_le_mul_of_nonneg_left (abs_neighborSum_le (e n) i₀) (by positivity)
      _ = (2 * (d : ℝ) / h ^ 2) * ‖e n‖ := by ring
  have hhist_bd :
      |stepHistory α τ e n i₀| ≤
        ((∑ k ∈ Finset.Ico 1 n,
            (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * ‖e k‖) +
          caputoL1Weight α (n - 1) * ‖e 0‖) / τ ^ α := by
    dsimp only [stepHistory]
    rw [abs_div, abs_of_pos hτα_pos]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hτα_pos.le
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
      have hw_nonneg : 0 ≤ caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k) :=
        sub_nonneg.mpr (caputoL1Weight_strictAnti hα0 hα1 (by omega : n - k - 1 < n - k)).le
      rw [abs_mul, abs_of_nonneg hw_nonneg]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (e k) i₀) hw_nonneg
    · have hw0 : 0 ≤ caputoL1Weight α (n - 1) := (caputoL1Weight_pos hα1 (n - 1)).le
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (e 0) i₀) hw0
  have hf_bd : |f (u x₀ t_n) - f (U n i₀)| ≤ L * ‖e n‖ := by
    rw [hnorm_eq]; exact hf (u x₀ t_n) (U n i₀)
  have hrt_bd : |r_t| ≤ R_t := hRt i₀
  have hrx_bd : |R_x| ≤ (d : ℝ) * C_x / 12 * h ^ 2 :=
    spatial_truncation_error hsol hLdom hM ⟨ht_pos.le, ht_le⟩ i₀
  have habs : denom * ‖e n‖ ≤
      (2 * (d : ℝ) / h ^ 2) * ‖e n‖ +
      ((∑ k ∈ Finset.Ico 1 n,
          (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * ‖e k‖) +
        caputoL1Weight α (n - 1) * ‖e 0‖) / τ ^ α +
      L * ‖e n‖ + R_t + (d : ℝ) * C_x / 12 * h ^ 2 := by
    have h1 : denom * ‖e n‖ = |denom * e n i₀| := by
      rw [abs_mul, abs_of_pos hdenom_pos, hnorm_eq]
    rw [h1, hrearr]
    have htri : ∀ a₁ a₂ a₃ a₄ a₅ : ℝ,
        |a₁ + a₂ + a₃ - a₄ + a₅| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := fun a₁ a₂ a₃ a₄ a₅ ↦ by
      calc |a₁ + a₂ + a₃ - a₄ + a₅|
          ≤ |a₁ + a₂ + a₃ - a₄| + |a₅| := abs_add_le _ _
        _ ≤ |a₁ + a₂ + a₃| + |a₄| + |a₅| := by linarith [abs_sub (a₁ + a₂ + a₃) a₄]
        _ ≤ |a₁ + a₂| + |a₃| + |a₄| + |a₅| := by linarith [abs_add_le (a₁ + a₂) a₃]
        _ ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := by linarith [abs_add_le a₁ a₂]
    exact (htri _ _ _ _ _).trans (by linarith)
  rw [caputoL1Diff_def]
  have hre :
      (caputoL1Weight α 0 * ‖e n‖ -
        ∑ k ∈ Finset.Ico 1 n,
          (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * ‖e k‖ -
        caputoL1Weight α (n - 1) * ‖e 0‖) / τ ^ α =
      c₀ * ‖e n‖ -
        ((∑ k ∈ Finset.Ico 1 n,
            (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * ‖e k‖) +
          caputoL1Weight α (n - 1) * ‖e 0‖) / τ ^ α := by
    dsimp only [c₀]; ring
  rw [hre]
  dsimp only [denom] at habs
  linarith

/-! ### Theorem 2.1: Sharp Pointwise-in-Time Error Estimates -/

/-- Power identity $\tau^{\sigma + 1 - \alpha} (n \tau)^{\alpha - 1} =
\tau^\sigma n^{\alpha - 1}$ for $\tau > 0$ and $n \ge 1$. -/
private lemma rpow_time_lt_one_eq {α σ τ : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 1 ≤ n) :
    τ ^ (σ + 1 - α) * ((n : ℝ) * τ) ^ (α - 1) = τ ^ σ * (n : ℝ) ^ (α - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.mul_rpow hn_pos.le hτ.le]
  have hpow : τ ^ (σ + 1 - α) * τ ^ (α - 1) = τ ^ σ := by
    rw [← Real.rpow_add hτ]; ring_nf
  calc τ ^ (σ + 1 - α) * ((n : ℝ) ^ (α - 1) * τ ^ (α - 1))
      = (τ ^ (σ + 1 - α) * τ ^ (α - 1)) * (n : ℝ) ^ (α - 1) := by ring
    _ = τ ^ σ * (n : ℝ) ^ (α - 1) := by rw [hpow]

/-- Power identity $\tau^{2 - \alpha} (n \tau)^{\alpha + \sigma - 2} =
\tau^\sigma n^{\alpha + \sigma - 2}$ for $\tau > 0$ and $n \ge 1$. -/
private lemma rpow_time_gt_one_eq {α σ τ : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 1 ≤ n) :
    τ ^ (2 - α) * ((n : ℝ) * τ) ^ (α + σ - 2) = τ ^ σ * (n : ℝ) ^ (α + σ - 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.mul_rpow hn_pos.le hτ.le]
  have hpow : τ ^ (2 - α) * τ ^ (α + σ - 2) = τ ^ σ := by
    rw [← Real.rpow_add hτ]; ring_nf
  calc τ ^ (2 - α) * ((n : ℝ) ^ (α + σ - 2) * τ ^ (α + σ - 2))
      = (τ ^ (2 - α) * τ ^ (α + σ - 2)) * (n : ℝ) ^ (α + σ - 2) := by ring
    _ = τ ^ σ * (n : ℝ) ^ (α + σ - 2) := by rw [hpow]

/-- Helper extracting $\Gamma(2 - \alpha) L \tau^\alpha < 1$ from the Gronwall step-size bound
$\tau \le (2 \Gamma(2 - \alpha) \max(L, 1))^{-1/\alpha}$. -/
private lemma gamma_mul_L_mul_rpow_lt_one {α L τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ (1 / (2 * Real.Gamma (2 - α) * max L 1)) ^ (1 / α)) :
    Real.Gamma (2 - α) * L * τ ^ α < 1 := by
  set lam : ℝ := max L 1
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hbase_pos : 0 < 1 / (2 * Real.Gamma (2 - α) * lam) := by positivity
  have hpow := Real.rpow_le_rpow hτ_pos.le hτ_le hα0.le
  rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hpow
  have hmul : Real.Gamma (2 - α) * lam * τ ^ α ≤ 1 / 2 := by
    calc Real.Gamma (2 - α) * lam * τ ^ α
        ≤ Real.Gamma (2 - α) * lam * (1 / (2 * Real.Gamma (2 - α) * lam)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / 2 := by field_simp [hG2α.ne', hlam_pos.ne']
  have hL_le : L ≤ lam := le_max_left L 1
  have hpos : 0 ≤ Real.Gamma (2 - α) * τ ^ α := by positivity
  nlinarith

/-- At $k = 0$, the grid error $u(x_i, 0) - U^0_i$ vanishes identically. -/
private lemma error_zero_norm {d M N : ℕ} {α σ Ldom T C_t C_x : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    {U : ℕ → InteriorGrid d M → ℝ}
    (hLdom : 0 < Ldom) (hM : 2 ≤ M)
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u)
    (hU : IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U) (τ : ℝ) :
    ‖fun i : InteriorGrid d M ↦ u (gridPoint Ldom M i) ((0 : ℕ) * τ) - U 0 i‖ = 0 := by
  have hzero : (fun i : InteriorGrid d M ↦ u (gridPoint Ldom M i) ((0 : ℕ) * τ) - U 0 i) = 0 := by
    funext i
    simp only [Nat.cast_zero, zero_mul, Pi.zero_apply]
    rw [hsol.init (gridPoint Ldom M i) (gridPoint_mem_boxDomain hLdom hM i),
      ((isFullyDiscreteSolution_iff α Ldom T f u0 U).mp hU).1 i, sub_self]
  rw [hzero, norm_zero]

/-- **Theorem 2.1 (case $0 < \sigma < 1$)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.7)):
for $0 < \alpha < 1$, $0 < \sigma < 1$, globally Lipschitz $f$, and an exact solution satisfying
`IsSubdiffusionSolution`, there exist $\tau_0 > 0$ and $C > 0$ such that for all $N \ge 1$,
$M \ge 2$ with $\tau = T / N \le \tau_0$, the fully discrete scheme has a unique solution $U$ and
$$\|u^n - U^n\|_\infty \le C \bigl(\tau^{\sigma + 1 - \alpha} t_n^{\alpha - 1} +
  t_n^\alpha h^2\bigr) \qquad (1 \le n \le N).$$ -/
theorem theorem_2_1_lt_one {d : ℕ} {α σ Ldom T C_t C_x L : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hLdom : 0 < Ldom) (hT : 0 < T) (hCt : 0 ≤ C_t) (hCx : 0 ≤ C_x) (hL : 0 ≤ L)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ (N M : ℕ), 1 ≤ N → 2 ≤ M → T / (N : ℝ) ≤ τ₀ →
      (∃ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U) ∧
      (∀ U₁ U₂ : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U₁ →
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U₂ →
        ∀ n ≤ N, U₁ n = U₂ n) ∧
      (∀ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U →
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          let τ := T / (N : ℝ)
          let h := Ldom / (M : ℝ)
          let t_n := (n : ℝ) * τ
          ‖fun i : InteriorGrid d M ↦ u (gridPoint Ldom M i) t_n - U n i‖ ≤
            C * (τ ^ (σ + 1 - α) * t_n ^ (α - 1) + t_n ^ α * h ^ 2)) := by
  set lam : ℝ := max L 1
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  set τ₀ : ℝ := (1 / (2 * Real.Gamma (2 - α) * lam)) ^ (1 / α)
  have hτ₀_pos : 0 < τ₀ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨C_r, hCr_pos, hCr⟩ := lemma_2_1_lt_one hα0 hα1 hσ0 hσ1 hCt
  set σ₁ : ℝ := min (1 + α) (2 - σ)
  have hσ₁ : 1 < σ₁ := lt_min (by linarith) (by linarith)
  obtain ⟨C_g, hCg_pos, hCg⟩ := lemma_2_2 hα0 hα1 hσ₁ (by norm_num : (0 : ℝ) < 1) hlam_pos hT
  set C : ℝ := C_g * max C_r ((d : ℝ) * C_x / 12)
  have hC_pos : 0 < C := mul_pos hCg_pos (lt_of_lt_of_le hCr_pos (le_max_left _ _))
  refine ⟨τ₀, hτ₀_pos, C, hC_pos, fun N M hN hM hτ_le ↦ ?_⟩
  set τ : ℝ := T / (N : ℝ)
  set h : ℝ := Ldom / (M : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ_pos : 0 < τ := div_pos hT hNpos
  have hγL := gamma_mul_L_mul_rpow_lt_one hα0 hα1 hτ_pos hτ_le
  obtain ⟨hex, huniq⟩ :=
    exists_unique_fullyDiscreteSolution (M := M) (u0 := u0) hα1 hLdom hT hL (by omega) hN hf
      hγL
  refine ⟨hex, huniq, fun U hU n hn1 hnN ↦ ?_⟩
  let e : ℕ → InteriorGrid d M → ℝ := fun k i ↦ u (gridPoint Ldom M i) ((k : ℝ) * τ) - U k i
  let y : ℕ → ℝ := fun k ↦ ‖e k‖
  have hNT : (N : ℝ) * τ ≤ T := time_grid_le_T hT hN le_rfl
  have hμ₁ : 0 ≤ C_r * τ ^ (σ - α) := mul_nonneg hCr_pos.le (Real.rpow_nonneg hτ_pos.le _)
  have hη : 0 ≤ (d : ℝ) * C_x / 12 * h ^ 2 := by positivity
  have hineq : ∀ k, 1 ≤ k → k ≤ N →
      caputoL1Diff α τ y k ≤
        lam * y k + (C_r * τ ^ (σ - α)) * (k : ℝ) ^ (-σ₁) +
          0 * (k : ℝ) ^ (-(0 : ℝ)) + (d : ℝ) * C_x / 12 * h ^ 2 := by
    intro k hk1 hkN
    have hkt_le : (k : ℝ) * τ ≤ T := time_grid_le_T hT hN hkN
    have hRt : ∀ i : InteriorGrid d M,
        |caputoL1Residual α τ (u (gridPoint Ldom M i)) k| ≤
          (C_r * τ ^ (σ - α)) * (k : ℝ) ^ (-σ₁) := fun i ↦ by
      have hx := gridPoint_mem_boxDomain hLdom hM i
      exact hCr τ hτ_pos k hk1 (u (gridPoint Ldom M i))
        ((hsol.cont_time _ hx).mono (Icc_subset_Icc_right hkt_le))
        ((hsol.smooth_time _ hx).mono (Ioc_subset_Ioc_right hkt_le))
        (fun t ht ↦ hsol.deriv1_bound _ hx t (Ioc_subset_Ioc_right hkt_le ht))
        (fun t ht ↦ hsol.deriv2_bound _ hx t (Ioc_subset_Ioc_right hkt_le ht))
    have hmp := caputoL1Diff_error_norm_le hα0 hα1 hLdom hT hM hN hf hsol hU hk1 hkN hRt
    have hLy : L * y k ≤ lam * y k :=
      mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)
    have hz : (0 : ℝ) * (k : ℝ) ^ (-(0 : ℝ)) = 0 := zero_mul _
    linarith
  have hgron := hCg τ hτ_pos hτ_le N hN hNT (C_r * τ ^ (σ - α)) 0 ((d : ℝ) * C_x / 12 * h ^ 2)
    hμ₁ le_rfl hη y (fun _ _ ↦ norm_nonneg _) hineq n hn1 hnN
  have hy0 : y 0 = 0 := error_zero_norm hLdom hM hsol hU τ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm1 :
      (C_r * τ ^ (σ - α)) * τ ^ α * (n : ℝ) ^ (α - 1) =
        C_r * (τ ^ (σ + 1 - α) * ((n : ℝ) * τ) ^ (α - 1)) := by
    rw [rpow_time_lt_one_eq hτ_pos hn1]
    have h1 : τ ^ (σ - α) * τ ^ α = τ ^ σ := by rw [← Real.rpow_add hτ_pos]; ring_nf
    calc (C_r * τ ^ (σ - α)) * τ ^ α * (n : ℝ) ^ (α - 1)
        = C_r * (τ ^ (σ - α) * τ ^ α) * (n : ℝ) ^ (α - 1) := by ring
      _ = C_r * (τ ^ σ * (n : ℝ) ^ (α - 1)) := by rw [h1]; ring
  have hterm2 :
      (d : ℝ) * C_x / 12 * h ^ 2 * τ ^ α * (n : ℝ) ^ α =
        ((d : ℝ) * C_x / 12) * (((n : ℝ) * τ) ^ α * h ^ 2) := by
    rw [Real.mul_rpow hn_pos.le hτ_pos.le]; ring
  rw [hy0, zero_add, zero_mul, zero_mul, add_zero, hterm1, hterm2] at hgron
  have hbd_inner :
      C_r * (τ ^ (σ + 1 - α) * ((n : ℝ) * τ) ^ (α - 1)) +
        ((d : ℝ) * C_x / 12) * (((n : ℝ) * τ) ^ α * h ^ 2) ≤
      max C_r ((d : ℝ) * C_x / 12) *
        (τ ^ (σ + 1 - α) * ((n : ℝ) * τ) ^ (α - 1) + ((n : ℝ) * τ) ^ α * h ^ 2) := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact hgron.trans (by
    dsimp only [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbd_inner hCg_pos.le)

/-- **Theorem 2.1 (case $1 < \sigma \le 2$)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.7)):
for $0 < \alpha < 1$, $1 < \sigma \le 2$, globally Lipschitz $f$, and an exact solution satisfying
`IsSubdiffusionSolution`, there exist $\tau_0 > 0$ and $C > 0$ such that for all $N \ge 1$,
$M \ge 2$ with $\tau = T / N \le \tau_0$, the fully discrete scheme has a unique solution $U$ and
$$\|u^n - U^n\|_\infty \le C \bigl(\tau^{2 - \alpha} t_n^{\alpha + \sigma - 2} +
  t_n^\alpha h^2\bigr) \qquad (1 \le n \le N).$$ -/
theorem theorem_2_1_gt_one {d : ℕ} {α σ Ldom T C_t C_x L : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2)
    (hLdom : 0 < Ldom) (hT : 0 < T) (hCt : 0 ≤ C_t) (hCx : 0 ≤ C_x) (hL : 0 ≤ L)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ (N M : ℕ), 1 ≤ N → 2 ≤ M → T / (N : ℝ) ≤ τ₀ →
      (∃ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U) ∧
      (∀ U₁ U₂ : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U₁ →
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U₂ →
        ∀ n ≤ N, U₁ n = U₂ n) ∧
      (∀ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U →
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          let τ := T / (N : ℝ)
          let h := Ldom / (M : ℝ)
          let t_n := (n : ℝ) * τ
          ‖fun i : InteriorGrid d M ↦ u (gridPoint Ldom M i) t_n - U n i‖ ≤
            C * (τ ^ (2 - α) * t_n ^ (α + σ - 2) + t_n ^ α * h ^ 2)) := by
  set lam : ℝ := max L 1
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  set τ₀ : ℝ := (1 / (2 * Real.Gamma (2 - α) * lam)) ^ (1 / α)
  have hτ₀_pos : 0 < τ₀ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨C_r, hCr_pos, hCr⟩ := lemma_2_1_gt_one hα0 hα1 hσ1 hσ2 hCt
  set σ₂ : ℝ := 2 - σ
  have hσ₂ : σ₂ < 1 := by dsimp only [σ₂]; linarith
  obtain ⟨C_g, hCg_pos, hCg⟩ := lemma_2_2 hα0 hα1 (by norm_num : (1 : ℝ) < 2) hσ₂ hlam_pos hT
  set C : ℝ := C_g * max C_r ((d : ℝ) * C_x / 12)
  have hC_pos : 0 < C := mul_pos hCg_pos (lt_of_lt_of_le hCr_pos (le_max_left _ _))
  refine ⟨τ₀, hτ₀_pos, C, hC_pos, fun N M hN hM hτ_le ↦ ?_⟩
  set τ : ℝ := T / (N : ℝ)
  set h : ℝ := Ldom / (M : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ_pos : 0 < τ := div_pos hT hNpos
  have hγL := gamma_mul_L_mul_rpow_lt_one hα0 hα1 hτ_pos hτ_le
  obtain ⟨hex, huniq⟩ :=
    exists_unique_fullyDiscreteSolution (M := M) (u0 := u0) hα1 hLdom hT hL (by omega) hN hf
      hγL
  refine ⟨hex, huniq, fun U hU n hn1 hnN ↦ ?_⟩
  let e : ℕ → InteriorGrid d M → ℝ := fun k i ↦ u (gridPoint Ldom M i) ((k : ℝ) * τ) - U k i
  let y : ℕ → ℝ := fun k ↦ ‖e k‖
  have hNT : (N : ℝ) * τ ≤ T := time_grid_le_T hT hN le_rfl
  have hμ₂ : 0 ≤ C_r * τ ^ (σ - α) := mul_nonneg hCr_pos.le (Real.rpow_nonneg hτ_pos.le _)
  have hη : 0 ≤ (d : ℝ) * C_x / 12 * h ^ 2 := by positivity
  have hineq : ∀ k, 1 ≤ k → k ≤ N →
      caputoL1Diff α τ y k ≤
        lam * y k + 0 * (k : ℝ) ^ (-(2 : ℝ)) +
          (C_r * τ ^ (σ - α)) * (k : ℝ) ^ (-σ₂) + (d : ℝ) * C_x / 12 * h ^ 2 := by
    intro k hk1 hkN
    have hkt_le : (k : ℝ) * τ ≤ T := time_grid_le_T hT hN hkN
    have hRt : ∀ i : InteriorGrid d M,
        |caputoL1Residual α τ (u (gridPoint Ldom M i)) k| ≤
          (C_r * τ ^ (σ - α)) * (k : ℝ) ^ (-σ₂) := fun i ↦ by
      have hx := gridPoint_mem_boxDomain hLdom hM i
      have hres := hCr τ hτ_pos k hk1 (u (gridPoint Ldom M i))
        ((hsol.cont_time _ hx).mono (Icc_subset_Icc_right hkt_le))
        ((hsol.smooth_time _ hx).mono (Ioc_subset_Ioc_right hkt_le))
        (fun t ht ↦ hsol.deriv1_bound _ hx t (Ioc_subset_Ioc_right hkt_le ht))
        (fun t ht ↦ hsol.deriv2_bound _ hx t (Ioc_subset_Ioc_right hkt_le ht))
      rwa [show -2 + σ = -σ₂ by dsimp only [σ₂]; ring] at hres
    have hmp := caputoL1Diff_error_norm_le hα0 hα1 hLdom hT hM hN hf hsol hU hk1 hkN hRt
    have hLy : L * y k ≤ lam * y k :=
      mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)
    have hz : (0 : ℝ) * (k : ℝ) ^ (-(2 : ℝ)) = 0 := zero_mul _
    linarith
  have hgron := hCg τ hτ_pos hτ_le N hN hNT 0 (C_r * τ ^ (σ - α)) ((d : ℝ) * C_x / 12 * h ^ 2)
    le_rfl hμ₂ hη y (fun _ _ ↦ norm_nonneg _) hineq n hn1 hnN
  have hy0 : y 0 = 0 := error_zero_norm hLdom hM hsol hU τ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm1 :
      (C_r * τ ^ (σ - α)) * τ ^ α * (n : ℝ) ^ (α - σ₂) =
        C_r * (τ ^ (2 - α) * ((n : ℝ) * τ) ^ (α + σ - 2)) := by
    rw [show α - σ₂ = α + σ - 2 by dsimp only [σ₂]; ring, rpow_time_gt_one_eq hτ_pos hn1]
    have h1 : τ ^ (σ - α) * τ ^ α = τ ^ σ := by rw [← Real.rpow_add hτ_pos]; ring_nf
    calc (C_r * τ ^ (σ - α)) * τ ^ α * (n : ℝ) ^ (α + σ - 2)
        = C_r * (τ ^ (σ - α) * τ ^ α) * (n : ℝ) ^ (α + σ - 2) := by ring
      _ = C_r * (τ ^ σ * (n : ℝ) ^ (α + σ - 2)) := by rw [h1]; ring
  have hterm2 :
      (d : ℝ) * C_x / 12 * h ^ 2 * τ ^ α * (n : ℝ) ^ α =
        ((d : ℝ) * C_x / 12) * (((n : ℝ) * τ) ^ α * h ^ 2) := by
    rw [Real.mul_rpow hn_pos.le hτ_pos.le]; ring
  rw [hy0, zero_add, zero_mul, zero_mul, zero_add, hterm1, hterm2] at hgron
  have hbd_inner :
      C_r * (τ ^ (2 - α) * ((n : ℝ) * τ) ^ (α + σ - 2)) +
        ((d : ℝ) * C_x / 12) * (((n : ℝ) * τ) ^ α * h ^ 2) ≤
      max C_r ((d : ℝ) * C_x / 12) *
        (τ ^ (2 - α) * ((n : ℝ) * τ) ^ (α + σ - 2) + ((n : ℝ) * τ) ^ α * h ^ 2) := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact hgron.trans (by
    dsimp only [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbd_inner hCg_pos.le)

/-- **Theorem 2.1 (combined)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.7)):
existence, uniqueness, and sharp pointwise-in-time error estimate of the fully discrete L1 +
central finite difference scheme for both $\sigma \in (0, 1)$ and $\sigma \in (1, 2]$. -/
theorem theorem_2_1 {d : ℕ} {α σ Ldom T C_t C_x L : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : (0 < σ ∧ σ < 1) ∨ (1 < σ ∧ σ ≤ 2))
    (hLdom : 0 < Ldom) (hT : 0 < T) (hCt : 0 ≤ C_t) (hCx : 0 ≤ C_x) (hL : 0 ≤ L)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ (N M : ℕ), 1 ≤ N → 2 ≤ M → T / (N : ℝ) ≤ τ₀ →
      (∃ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U) ∧
      (∀ U₁ U₂ : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U₁ →
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U₂ →
        ∀ n ≤ N, U₁ n = U₂ n) ∧
      (∀ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U →
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          let τ := T / (N : ℝ)
          let h := Ldom / (M : ℝ)
          let t_n := (n : ℝ) * τ
          ‖fun i : InteriorGrid d M ↦ u (gridPoint Ldom M i) t_n - U n i‖ ≤
            C * (if σ < 1 then τ ^ (σ + 1 - α) * t_n ^ (α - 1) + t_n ^ α * h ^ 2
                 else τ ^ (2 - α) * t_n ^ (α + σ - 2) + t_n ^ α * h ^ 2)) := by
  rcases hσ with ⟨hσ0, hσ1⟩ | ⟨hσ1, hσ2⟩
  · obtain ⟨τ₀, hτ₀, C, hC, hmain⟩ :=
      theorem_2_1_lt_one hα0 hα1 hσ0 hσ1 hLdom hT hCt hCx hL hf hsol
    refine ⟨τ₀, hτ₀, C, hC, fun N M hN hM hτ_le ↦ ?_⟩
    obtain ⟨hex, huniq, herr⟩ := hmain N M hN hM hτ_le
    refine ⟨hex, huniq, fun U hU n hn1 hnN ↦ ?_⟩
    dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ1 hnot]
    exact herr U hU n hn1 hnN
  · obtain ⟨τ₀, hτ₀, C, hC, hmain⟩ :=
      theorem_2_1_gt_one hα0 hα1 hσ1 hσ2 hLdom hT hCt hCx hL hf hsol
    refine ⟨τ₀, hτ₀, C, hC, fun N M hN hM hτ_le ↦ ?_⟩
    obtain ⟨hex, huniq, herr⟩ := hmain N M hN hM hτ_le
    refine ⟨hex, huniq, fun U hU n hn1 hnN ↦ ?_⟩
    dsimp only
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hσ1.le)]
    exact herr U hU n hn1 hnN

/-! ### Remark 2.2 Corollaries -/

/-- Monotonicity helper scaling a two-term error bound by a constant factor $A$. -/
private lemma mul_add_le_mul_mul_add {C₁ A a b B_t B_x : ℝ}
    (hC₁ : 0 ≤ C₁) (ht : a ≤ A * B_t) (hx : b ≤ A * B_x) :
    C₁ * (a + b) ≤ C₁ * A * (B_t + B_x) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  rw [mul_add]
  exact add_le_add ht hx

/-- **Remark 2.2 (near $t = 0$)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.9)):
for any fixed time-step window $1 \le n \le \min(K, N)$ ($K \ge 1$),
$$\|u^n - U^n\|_\infty \le C (\tau^\sigma + \tau^\alpha h^2).$$ -/
theorem remark_2_2_near_zero {d : ℕ} {α σ Ldom T C_t C_x L : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : (0 < σ ∧ σ < 1) ∨ (1 < σ ∧ σ ≤ 2))
    (hLdom : 0 < Ldom) (hT : 0 < T) (hCt : 0 ≤ C_t) (hCx : 0 ≤ C_x) (hL : 0 ≤ L)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u)
    (K : ℕ) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ (N M : ℕ), 1 ≤ N → 2 ≤ M → T / (N : ℝ) ≤ τ₀ →
      ∀ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U →
        ∀ n : ℕ, 1 ≤ n → n ≤ min K N →
          let τ := T / (N : ℝ)
          let h := Ldom / (M : ℝ)
          ‖fun i : InteriorGrid d M ↦ u (gridPoint Ldom M i) ((n : ℝ) * τ) - U n i‖ ≤
            C * (τ ^ σ + τ ^ α * h ^ 2) := by
  obtain ⟨τ₀, hτ₀, C₁, hC₁, hmain⟩ :=
    theorem_2_1 hα0 hα1 hσ hLdom hT hCt hCx hL hf hsol
  set A : ℝ := max (max 1 ((K : ℝ) ^ (α + σ - 2))) ((K : ℝ) ^ α)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨τ₀, hτ₀, C₁ * A, mul_pos hC₁ hA_pos, fun N M hN hM hτ_le U hU n hn1 hnmin ↦ ?_⟩
  have hnK : n ≤ K := le_trans hnmin (min_le_left K N)
  have hnN : n ≤ N := le_trans hnmin (min_le_right K N)
  intro τ h
  have hτ_pos : 0 < τ := div_pos hT (by exact_mod_cast (by omega : 0 < N))
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  have hn_leK : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
  have hspatial : ((n : ℝ) * τ) ^ α * h ^ 2 ≤ A * (τ ^ α * h ^ 2) := by
    have htn : ((n : ℝ) * τ) ^ α ≤ (K : ℝ) ^ α * τ ^ α := by
      rw [Real.mul_rpow hn_pos.le hτ_pos.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn_pos.le hn_leK hα0.le)
        (Real.rpow_nonneg hτ_pos.le _)
    calc ((n : ℝ) * τ) ^ α * h ^ 2
        ≤ (K : ℝ) ^ α * (τ ^ α * h ^ 2) := by nlinarith [sq_nonneg h]
      _ ≤ A * (τ ^ α * h ^ 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have herr := (hmain N M hN hM hτ_le).2.2 U hU n hn1 hnN
  dsimp only at herr
  rcases hσ with ⟨_, hσ1⟩ | ⟨hσ1, _⟩
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ1 hnot] at herr
    refine herr.trans (mul_add_le_mul_mul_add hC₁.le ?_ hspatial)
    rw [rpow_time_lt_one_eq hτ_pos hn1]
    have hn_bd : (n : ℝ) ^ (α - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (show α - 1 ≤ 0 by linarith)
    calc τ ^ σ * (n : ℝ) ^ (α - 1)
        ≤ 1 * τ ^ σ := by nlinarith [Real.rpow_nonneg hτ_pos.le σ]
      _ ≤ A * τ ^ σ := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) (Real.rpow_nonneg hτ_pos.le _)
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hσ1.le)] at herr
    refine herr.trans (mul_add_le_mul_mul_add hC₁.le ?_ hspatial)
    rw [rpow_time_gt_one_eq hτ_pos hn1]
    have hn_bd : (n : ℝ) ^ (α + σ - 2) ≤ max 1 ((K : ℝ) ^ (α + σ - 2)) := by
      rcases le_total (α + σ - 2) 0 with hle | hge
      · exact le_trans (by simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 hle)
          (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow hn_pos.le hn_leK hge) (le_max_right _ _)
    calc τ ^ σ * (n : ℝ) ^ (α + σ - 2)
        ≤ max 1 ((K : ℝ) ^ (α + σ - 2)) * τ ^ σ := by nlinarith [Real.rpow_nonneg hτ_pos.le σ]
      _ ≤ A * τ ^ σ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hτ_pos.le _)

/-- **Remark 2.2 (away from $t = 0$)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.10)):
for any positive cutoff $t_{\min} > 0$, at every time level $t_n = n \tau \ge t_{\min}$,
$$\|u^n - U^n\|_\infty \le C \begin{cases}
  \tau^{\sigma + 1 - \alpha} + h^2, & 0 < \sigma < 1, \\
  \tau^{2 - \alpha} + h^2, & 1 < \sigma \le 2.
\end{cases}$$ -/
theorem remark_2_2_away_from_zero {d : ℕ} {α σ Ldom T C_t C_x L : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : (0 < σ ∧ σ < 1) ∨ (1 < σ ∧ σ ≤ 2))
    (hLdom : 0 < Ldom) (hT : 0 < T) (hCt : 0 ≤ C_t) (hCx : 0 ≤ C_x) (hL : 0 ≤ L)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u)
    {t_min : ℝ} (ht_min : 0 < t_min) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ (N M : ℕ), 1 ≤ N → 2 ≤ M → T / (N : ℝ) ≤ τ₀ →
      ∀ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U →
        ∀ n : ℕ, 1 ≤ n → n ≤ N → t_min ≤ (n : ℝ) * (T / (N : ℝ)) →
          let τ := T / (N : ℝ)
          let h := Ldom / (M : ℝ)
          ‖fun i : InteriorGrid d M ↦ u (gridPoint Ldom M i) ((n : ℝ) * τ) - U n i‖ ≤
            C * ((if σ < 1 then τ ^ (σ + 1 - α) else τ ^ (2 - α)) + h ^ 2) := by
  obtain ⟨τ₀, hτ₀, C₁, hC₁, hmain⟩ :=
    theorem_2_1 hα0 hα1 hσ hLdom hT hCt hCx hL hf hsol
  set A : ℝ :=
    max (max (t_min ^ (α - 1)) (max (t_min ^ (α + σ - 2)) (T ^ (α + σ - 2)))) (T ^ α)
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hT α) (le_max_right _ _)
  refine ⟨τ₀, hτ₀, C₁ * A, mul_pos hC₁ hA_pos, fun N M hN hM hτ_le U hU n hn1 hnN ht_ge ↦ ?_⟩
  intro τ h
  have hτ_pos : 0 < τ := div_pos hT (by exact_mod_cast (by omega : 0 < N))
  have htn_pos : 0 < (n : ℝ) * τ := lt_of_lt_of_le ht_min ht_ge
  have htn_leT : (n : ℝ) * τ ≤ T := time_grid_le_T hT hN hnN
  have hspatial : ((n : ℝ) * τ) ^ α * h ^ 2 ≤ A * h ^ 2 :=
    mul_le_mul_of_nonneg_right
      (le_trans (Real.rpow_le_rpow htn_pos.le htn_leT hα0.le) (le_max_right _ _)) (sq_nonneg h)
  have herr := (hmain N M hN hM hτ_le).2.2 U hU n hn1 hnN
  dsimp only at herr
  rcases hσ with ⟨_, hσ1⟩ | ⟨hσ1, _⟩
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ1 hnot] at herr ⊢
    refine herr.trans (mul_add_le_mul_mul_add hC₁.le ?_ hspatial)
    have htn_bd : ((n : ℝ) * τ) ^ (α - 1) ≤ A :=
      le_trans (Real.rpow_le_rpow_of_nonpos ht_min ht_ge (by linarith))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    nlinarith [Real.rpow_nonneg hτ_pos.le (σ + 1 - α)]
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hσ1.le)] at herr ⊢
    refine herr.trans (mul_add_le_mul_mul_add hC₁.le ?_ hspatial)
    have htn_bd : ((n : ℝ) * τ) ^ (α + σ - 2) ≤ A := by
      rcases le_total (α + σ - 2) 0 with hle | hge
      · exact le_trans (Real.rpow_le_rpow_of_nonpos ht_min ht_ge hle)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      · exact le_trans (Real.rpow_le_rpow htn_pos.le htn_leT hge)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    nlinarith [Real.rpow_nonneg hτ_pos.le (2 - α)]

/-- **Remark 2.2 (global maximum error)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.11)):
globally over $1 \le n \le N$,
$$\|u^n - U^n\|_\infty \le C \begin{cases}
  \tau^\sigma + h^2, & \sigma \in (0, 1) \cup (1, 2 - \alpha), \\
  \tau^{2 - \alpha} + h^2, & \sigma \in [2 - \alpha, 2].
\end{cases}$$ -/
theorem remark_2_2_global_max {d : ℕ} {α σ Ldom T C_t C_x L : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : (0 < σ ∧ σ < 1) ∨ (1 < σ ∧ σ ≤ 2))
    (hLdom : 0 < Ldom) (hT : 0 < T) (hCt : 0 ≤ C_t) (hCx : 0 ≤ C_x) (hL : 0 ≤ L)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ (N M : ℕ), 1 ≤ N → 2 ≤ M → T / (N : ℝ) ≤ τ₀ →
      ∀ U : ℕ → InteriorGrid d M → ℝ,
        IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U →
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          let τ := T / (N : ℝ)
          let h := Ldom / (M : ℝ)
          ‖fun i : InteriorGrid d M ↦ u (gridPoint Ldom M i) ((n : ℝ) * τ) - U n i‖ ≤
            C * ((if σ < 2 - α then τ ^ σ else τ ^ (2 - α)) + h ^ 2) := by
  obtain ⟨τ₀, hτ₀, C₁, hC₁, hmain⟩ :=
    theorem_2_1 hα0 hα1 hσ hLdom hT hCt hCx hL hf hsol
  set A : ℝ := max (max 1 (T ^ (α + σ - 2))) (T ^ α)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨τ₀, hτ₀, C₁ * A, mul_pos hC₁ hA_pos, fun N M hN hM hτ_le U hU n hn1 hnN ↦ ?_⟩
  intro τ h
  have hτ_pos : 0 < τ := div_pos hT (by exact_mod_cast (by omega : 0 < N))
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have htn_pos : 0 < (n : ℝ) * τ := mul_pos (lt_of_lt_of_le zero_lt_one hn_ge1) hτ_pos
  have htn_leT : (n : ℝ) * τ ≤ T := time_grid_le_T hT hN hnN
  have hspatial : ((n : ℝ) * τ) ^ α * h ^ 2 ≤ A * h ^ 2 :=
    mul_le_mul_of_nonneg_right
      (le_trans (Real.rpow_le_rpow htn_pos.le htn_leT hα0.le) (le_max_right _ _)) (sq_nonneg h)
  have herr := (hmain N M hN hM hτ_le).2.2 U hU n hn1 hnN
  dsimp only at herr
  rcases hσ with ⟨_, hσ1⟩ | ⟨hσ1, _⟩
  · have hσ_lt : σ < 2 - α := by linarith
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ1 hnot] at herr
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ_lt hnot]
    refine herr.trans (mul_add_le_mul_mul_add hC₁.le ?_ hspatial)
    rw [rpow_time_lt_one_eq hτ_pos hn1]
    have hn_bd : (n : ℝ) ^ (α - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (show α - 1 ≤ 0 by linarith)
    calc τ ^ σ * (n : ℝ) ^ (α - 1)
        ≤ 1 * τ ^ σ := by nlinarith [Real.rpow_nonneg hτ_pos.le σ]
      _ ≤ A * τ ^ σ := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) (Real.rpow_nonneg hτ_pos.le _)
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hσ1.le)] at herr
    by_cases hσ_lt : σ < 2 - α
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ_lt hnot]
      refine herr.trans (mul_add_le_mul_mul_add hC₁.le ?_ hspatial)
      rw [rpow_time_gt_one_eq hτ_pos hn1]
      have hn_bd : (n : ℝ) ^ (α + σ - 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (show α + σ - 2 ≤ 0 by linarith)
      calc τ ^ σ * (n : ℝ) ^ (α + σ - 2)
          ≤ 1 * τ ^ σ := by nlinarith [Real.rpow_nonneg hτ_pos.le σ]
        _ ≤ A * τ ^ σ := mul_le_mul_of_nonneg_right
            (le_trans (le_max_left _ _) (le_max_left _ _)) (Real.rpow_nonneg hτ_pos.le _)
    · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hσ_lt]
      refine herr.trans (mul_add_le_mul_mul_add hC₁.le ?_ hspatial)
      have htn_bd : ((n : ℝ) * τ) ^ (α + σ - 2) ≤ T ^ (α + σ - 2) :=
        Real.rpow_le_rpow htn_pos.le htn_leT (by linarith)
      calc τ ^ (2 - α) * ((n : ℝ) * τ) ^ (α + σ - 2)
          ≤ T ^ (α + σ - 2) * τ ^ (2 - α) := by nlinarith [Real.rpow_nonneg hτ_pos.le (2 - α)]
        _ ≤ A * τ ^ (2 - α) := mul_le_mul_of_nonneg_right
            (le_trans (le_max_right _ _) (le_max_left _ _)) (Real.rpow_nonneg hτ_pos.le _)

/-! ### Non-Vacuity Witnesses -/

/-- Second derivative of `Real.sin` is `-Real.sin`. -/
private lemma iteratedDeriv_two_sin : iteratedDeriv 2 Real.sin = fun s ↦ -Real.sin s := by
  funext s
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]

/-- Fourth derivative of `Real.sin` is `Real.sin`. -/
private lemma iteratedDeriv_four_sin : iteratedDeriv 4 Real.sin = Real.sin := by
  funext s
  rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ, show (3 : ℕ) = 2 + 1 by rfl,
    iteratedDeriv_succ, iteratedDeriv_two_sin]
  have h3 : deriv (fun y ↦ -Real.sin y) = fun y ↦ -Real.cos y :=
    funext fun y ↦ (Real.hasDerivAt_sin y).neg.deriv
  rw [h3]
  have h4 : deriv (fun y ↦ -Real.cos y) s = -(-Real.sin s) := (Real.hasDerivAt_cos s).neg.deriv
  rw [h4, neg_neg]

/-- Non-vacuity witness: on $\Omega = (0, \pi)$ and $T = 1$, the non-zero stationary sine profile
$u(x, t) = \sin(x_0)$ with $u_0(x) = \sin(x_0)$ and $f(v) = v$ jointly inhabits
`IsSubdiffusionSolution` and the global Lipschitz condition for every $0 < \alpha < 1$ and
every $\sigma \in (0, 1) \cup (1, 2]$. -/
theorem nonvacuity_stationary_sine (α σ : ℝ) :
    IsSubdiffusionSolution α σ Real.pi 1 1 1 id
      (fun x : Fin 1 → ℝ ↦ Real.sin (x 0))
      (fun (x : Fin 1 → ℝ) (_ : ℝ) ↦ Real.sin (x 0)) ∧
    (∀ x y : ℝ, |id x - id y| ≤ 1 * |x - y|) ∧
    (∃ x ∈ boxDomain 1 Real.pi, Real.sin (x 0) ≠ 0) := by
  refine ⟨?_, fun x y ↦ by simp, ?_⟩
  · refine
      { init := fun _ _ ↦ rfl
        bdry := fun x hx _ _ ↦ ?_
        pde := fun x _ t _ ↦ ?_
        cont_time := fun _ _ ↦ continuousOn_const
        smooth_time := fun _ _ ↦ contDiffOn_const
        deriv1_bound := fun _ _ t ht ↦ ?_
        deriv2_bound := fun x _ t ht ↦ ?_
        smooth_space := fun x _ _ _ j ↦ ?_
        deriv4_space_bound := fun x _ _ _ j s _ ↦ ?_ }
    · rw [mem_boxBoundary_iff, mem_closedBoxDomain_iff, mem_boxDomain_iff] at hx
      have h0 : x 0 ∈ Icc 0 Real.pi := hx.1 0
      have hnot : x 0 ∉ Ioo 0 Real.pi := fun hmem ↦ hx.2 fun j ↦ by rwa [Fin.eq_zero j]
      rcases eq_or_lt_of_le h0.1 with hzero | hpos
      · rw [← hzero, Real.sin_zero]
      · have hpi : x 0 = Real.pi := by
          by_contra hne; exact hnot ⟨hpos, lt_of_le_of_ne h0.2 hne⟩
        rw [hpi, Real.sin_pi]
    · rw [caputoDeriv_const, spatialLaplacian_def, Fin.sum_univ_one]
      have hslice : coordSlice (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x 0 = Real.sin :=
        funext fun s ↦ by simp [coordSlice_apply]
      rw [hslice, iteratedDeriv_two_sin]; simp
    · rw [deriv_const, abs_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)
    · rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      have h0 : deriv (fun _ : ℝ ↦ Real.sin (x 0)) = fun _ ↦ 0 :=
        funext fun s ↦ deriv_const s _
      rw [h0, deriv_const, abs_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)
    · rw [Fin.eq_zero j]
      have hslice : coordSlice (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x 0 = Real.sin :=
        funext fun s ↦ by simp [coordSlice_apply]
      rw [hslice]
      exact (Real.contDiff_sin.of_le le_top).contDiffOn
    · rw [Fin.eq_zero j]
      have hslice : coordSlice (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x 0 = Real.sin :=
        funext fun s ↦ by simp [coordSlice_apply]
      rw [hslice, iteratedDeriv_four_sin]
      exact Real.abs_sin_le_one s
  · refine ⟨fun _ ↦ Real.pi / 2, ?_, ?_⟩
    · rw [mem_boxDomain_iff]
      intro j; exact ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    · rw [Real.sin_pi_div_two]; exact one_ne_zero

/-- Direct non-vacuous instantiation of `theorem_2_1` on the stationary sine solution
$u(x, t) = \sin(x_0)$ over $\Omega = (0, \pi)$, $T = 1$, $f = \mathrm{id}$. -/
theorem theorem_2_1_nonvacuous_instantiation {α σ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : (0 < σ ∧ σ < 1) ∨ (1 < σ ∧ σ ≤ 2)) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ (N M : ℕ), 1 ≤ N → 2 ≤ M → 1 / (N : ℝ) ≤ τ₀ →
      (∃ U : ℕ → InteriorGrid 1 M → ℝ,
        IsFullyDiscreteSolution (d := 1) (M := M) (N := N) α Real.pi 1 id
          (fun x ↦ Real.sin (x 0)) U) ∧
      (∀ U₁ U₂ : ℕ → InteriorGrid 1 M → ℝ,
        IsFullyDiscreteSolution (d := 1) (M := M) (N := N) α Real.pi 1 id
          (fun x ↦ Real.sin (x 0)) U₁ →
        IsFullyDiscreteSolution (d := 1) (M := M) (N := N) α Real.pi 1 id
          (fun x ↦ Real.sin (x 0)) U₂ →
        ∀ n ≤ N, U₁ n = U₂ n) ∧
      (∀ U : ℕ → InteriorGrid 1 M → ℝ,
        IsFullyDiscreteSolution (d := 1) (M := M) (N := N) α Real.pi 1 id
          (fun x ↦ Real.sin (x 0)) U →
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          let τ := 1 / (N : ℝ)
          let h := Real.pi / (M : ℝ)
          let t_n := (n : ℝ) * τ
          ‖fun i : InteriorGrid 1 M ↦ Real.sin (gridPoint Real.pi M i 0) - U n i‖ ≤
            C * (if σ < 1 then τ ^ (σ + 1 - α) * t_n ^ (α - 1) + t_n ^ α * h ^ 2
                 else τ ^ (2 - α) * t_n ^ (α + σ - 2) + t_n ^ α * h ^ 2)) := by
  obtain ⟨hsol, hlip, -⟩ := nonvacuity_stationary_sine α σ
  obtain ⟨τ₀, hτ₀, C, hC, hmain⟩ := theorem_2_1 (d := 1) hα0 hα1 hσ Real.pi_pos zero_lt_one
    zero_le_one zero_le_one zero_le_one hlip hsol
  exact ⟨τ₀, hτ₀, C, hC, fun N M hN hM hτ ↦
    let ⟨hex, huniq, herr⟩ := hmain N M hN hM hτ
    ⟨hex, huniq, fun U hU n hn1 hnN ↦ herr U hU n hn1 hnN⟩⟩

end

end Papers.arxiv_2101_04554
