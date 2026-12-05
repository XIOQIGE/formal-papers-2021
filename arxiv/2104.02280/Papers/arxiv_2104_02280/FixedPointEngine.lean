module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan
   Amanbek, "Inverse properties of a class of pentadiagonal matrices related to higher order
   difference operators", arXiv:2104.02280 (v1), https://arxiv.org/abs/2104.02280. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02280.Defs
public import PaperLib.Analysis.Matrix.OperatorNormSchur
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Induced `ℓᵖ` Operator-Norm Bridge, Banach Fixed-Point Engine, and Power Sums

Canonical `Matrix.lpOpNorm` bridge lemmas for `p ∈ {1, 2, ∞}` (row/column `ℓ¹` sum
characterizations, Schur's inequality, and diagonal bounds), the discrete nonlinear beam
fixed-point iteration and Banach contraction convergence engine (corresponding to Eqs.
`\eqref{eq5}`, `\eqref{fixed1}`, `\eqref{eq:fixederror}`, and `\eqref{eq:defLp}` of
`arXiv:2104.02280v1`), and closed-form 1-based power-sum identities (`sum_fin_one_based_pow_one`,
`sum_fin_one_based_pow_two`, `sum_fin_one_based_pow_three`). All results are proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2104_02280

open scoped ENNReal NNReal Matrix

/-! ### Induced matrix operator $p$-norm bridge lemmas -/

section MatrixOpNormBridge

/-- Helper extracting `Fact (1 ≤ p)` from membership `p ∈ {1, 2, ⊤}`. -/
theorem fact_one_le_of_mem_one_two_top {p : ℝ≥0∞} (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) :
    Fact (1 ≤ p) := by
  rcases hp with rfl | rfl | rfl
  · exact fact_one_le_one_ennreal
  · exact fact_one_le_two_ennreal
  · exact fact_one_le_top_ennreal

private lemma norm_toLp_le_norm_toLp_of_abs_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    {w z : Fin n → ℝ} (h : ∀ i, |w i| ≤ |z i|) :
    ‖WithLp.toLp p w‖ ≤ ‖WithLp.toLp p z‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [PiLp.norm_toLp, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ ?_
    calc ‖w i‖ = |w i| := Real.norm_eq_abs _
      _ ≤ |z i| := h i
      _ = ‖z i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z‖ := norm_le_pi_norm z i
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ by positivity) ?_ (by positivity)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs]
    exact Real.rpow_le_rpow (abs_nonneg _) (h i) hp_pos.le

private lemma norm_toLp_lt_norm_toLp_of_abs_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    {w z : Fin n → ℝ} (hz : z ≠ 0) (hle : ∀ i, |w i| ≤ |z i|)
    (hlt : ∀ i, z i ≠ 0 → |w i| < |z i|) :
    ‖WithLp.toLp p w‖ < ‖WithLp.toLp p z‖ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, z i₀ ≠ 0 := Function.ne_iff.mp hz
  have : Nonempty (Fin n) := ⟨i₀⟩
  rcases p.dichotomy with rfl | hp
  · rw [PiLp.norm_toLp, PiLp.norm_toLp]
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖w i‖₊)
    have hw_eq : ‖w‖ = |w i₁| := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
      exact (congrArg NNReal.toReal hi₁).trans (Real.norm_eq_abs _)
    rw [hw_eq]
    by_cases hz₁ : z i₁ = 0
    · have hw₁ : |w i₁| = 0 := le_antisymm ((hle i₁).trans (by simp [hz₁])) (abs_nonneg _)
      rw [hw₁]
      exact (abs_pos.mpr hi₀).trans_le ((Real.norm_eq_abs (z i₀)).symm.trans_le
        (norm_le_pi_norm z i₀))
    · exact (hlt i₁ hz₁).trans_le ((Real.norm_eq_abs (z i₁)).symm.trans_le (norm_le_pi_norm z i₁))
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_lt_rpow (Finset.sum_nonneg fun i _ ↦ by positivity) ?_ (by positivity)
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · simp only [Real.norm_eq_abs]; exact Real.rpow_le_rpow (abs_nonneg _) (hle i) hp_pos.le
    · simp only [Real.norm_eq_abs]; exact Real.rpow_lt_rpow (abs_nonneg _) (hlt i₀ hi₀) hp_pos

/-- The induced $\ell^\infty$ operator norm `Matrix.lpOpNorm ⊤ B` equals `B.maxRowL1Norm`. -/
theorem lpOpNorm_top_eq_maxRowL1Norm {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.lpOpNorm ⊤ B = B.maxRowL1Norm := by
  rw [Matrix.lpOpNorm_top_eq_linftyOpNorm, Matrix.linftyOpNorm_def, Matrix.maxRowL1Norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  ext
  simp [Matrix.rowL1Norm_def, NNReal.coe_sum]
  rfl

/-- The induced $\ell^1$ operator norm `Matrix.lpOpNorm 1 B` equals `B.maxColL1Norm`. -/
theorem lpOpNorm_one_eq_maxColL1Norm {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.lpOpNorm 1 B = B.maxColL1Norm := by
  rw [Matrix.lpOpNorm_one_eq_l1OpNorm, Matrix.l1OpNorm_def, ← Matrix.lpOpNorm_top_eq_linftyOpNorm,
    lpOpNorm_top_eq_maxRowL1Norm, Matrix.maxRowL1Norm_transpose]

/-- Every absolute row sum of $B$ is bounded by `Matrix.lpOpNorm ⊤ B`. -/
theorem rowSum_le_lpOpNorm_top {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∑ j : Fin n, |B i j|) ≤ Matrix.lpOpNorm ⊤ B := by
  rw [lpOpNorm_top_eq_maxRowL1Norm]
  simpa [Matrix.rowL1Norm_def, Real.norm_eq_abs] using Matrix.rowL1Norm_le_maxRowL1Norm B i

/-- Characterization of upper bounds on `Matrix.lpOpNorm ⊤ B` via all absolute row sums. -/
theorem lpOpNorm_top_le_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    Matrix.lpOpNorm ⊤ B ≤ C ↔ ∀ i : Fin m, (∑ j : Fin n, |B i j|) ≤ C := by
  rw [lpOpNorm_top_eq_maxRowL1Norm, Matrix.maxRowL1Norm_le_iff]
  simp [hC, Matrix.rowL1Norm_def, Real.norm_eq_abs]

/-- For $m > 0$, `Matrix.lpOpNorm ⊤ B` is attained by the absolute sum of at least one row. -/
theorem exists_rowSum_eq_lpOpNorm_top {m n : ℕ} (hm : 0 < m) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ i : Fin m, Matrix.lpOpNorm ⊤ B = ∑ j : Fin n, |B i j| := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin m ↦ (⟨B.rowL1Norm k, B.rowL1Norm_nonneg k⟩ : ℝ≥0))
  refine ⟨i₀, ?_⟩
  rw [lpOpNorm_top_eq_maxRowL1Norm, Matrix.maxRowL1Norm_def,
    ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact (congrArg NNReal.toReal hi₀).trans (by simp [Matrix.rowL1Norm_def, Real.norm_eq_abs]; rfl)

/-- If row $i_0$ has absolute sum $C$ and every row has absolute sum at most $C$, then
`Matrix.lpOpNorm ⊤ B = C`. -/
theorem lpOpNorm_top_eq_of_rowSum_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (i₀ : Fin m)
    {C : ℝ} (h_eq : (∑ j : Fin n, |B i₀ j|) = C)
    (h_le : ∀ i : Fin m, (∑ j : Fin n, |B i j|) ≤ C) : Matrix.lpOpNorm ⊤ B = C :=
  le_antisymm ((lpOpNorm_top_le_iff B (h_eq ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr h_le)
    (h_eq ▸ rowSum_le_lpOpNorm_top B i₀)

/-- Every absolute column sum of $B$ is bounded by `Matrix.lpOpNorm 1 B`. -/
theorem colSum_le_lpOpNorm_one {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (∑ i : Fin m, |B i j|) ≤ Matrix.lpOpNorm 1 B := by
  rw [lpOpNorm_one_eq_maxColL1Norm]
  simpa [Matrix.colL1Norm_def, Real.norm_eq_abs] using Matrix.colL1Norm_le_maxColL1Norm B j

/-- Characterization of upper bounds on `Matrix.lpOpNorm 1 B` via all absolute column sums. -/
theorem lpOpNorm_one_le_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    Matrix.lpOpNorm 1 B ≤ C ↔ ∀ j : Fin n, (∑ i : Fin m, |B i j|) ≤ C := by
  rw [lpOpNorm_one_eq_maxColL1Norm, Matrix.maxColL1Norm_le_iff]
  simp [hC, Matrix.colL1Norm_def, Real.norm_eq_abs]

/-- For $n > 0$, `Matrix.lpOpNorm 1 B` is attained by the absolute sum of at least one column. -/
theorem exists_colSum_eq_lpOpNorm_one {m n : ℕ} (hn : 0 < n) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ j : Fin n, Matrix.lpOpNorm 1 B = ∑ i : Fin m, |B i j| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin n ↦ (⟨B.colL1Norm k, B.colL1Norm_nonneg k⟩ : ℝ≥0))
  refine ⟨j₀, ?_⟩
  rw [lpOpNorm_one_eq_maxColL1Norm, Matrix.maxColL1Norm_def,
    ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact (congrArg NNReal.toReal hj₀).trans (by simp [Matrix.colL1Norm_def, Real.norm_eq_abs]; rfl)

/-- If column $j_0$ has absolute sum $C$ and every column has absolute sum at most $C$, then
`Matrix.lpOpNorm 1 B = C`. -/
theorem lpOpNorm_one_eq_of_colSum_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (j₀ : Fin n)
    {C : ℝ} (h_eq : (∑ i : Fin m, |B i j₀|) = C)
    (h_le : ∀ j : Fin n, (∑ i : Fin m, |B i j|) ≤ C) : Matrix.lpOpNorm 1 B = C :=
  le_antisymm ((lpOpNorm_one_le_iff B (h_eq ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr h_le)
    (h_eq ▸ colSum_le_lpOpNorm_one B j₀)

/-- For a symmetric square matrix $B$, `Matrix.lpOpNorm 1 B = Matrix.lpOpNorm ⊤ B`. -/
theorem lpOpNorm_one_eq_top_of_isSymm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    Matrix.lpOpNorm 1 B = Matrix.lpOpNorm ⊤ B := by
  rw [lpOpNorm_one_eq_maxColL1Norm, lpOpNorm_top_eq_maxRowL1Norm]
  exact Matrix.maxColL1Norm_eq_maxRowL1Norm_of_isSymm hB

/-- Schur's interpolation inequality $\|B\|_2 \le \sqrt{\|B\|_1 \|B\|_\infty}$. -/
theorem lpOpNorm_two_le_sqrt_one_mul_top {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.lpOpNorm 2 B ≤ Real.sqrt (Matrix.lpOpNorm 1 B * Matrix.lpOpNorm ⊤ B) := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := Fin m) (n := Fin n) (𝕜 := ℝ)
  rw [Matrix.lpOpNorm_two_eq_l2OpNorm, lpOpNorm_one_eq_maxColL1Norm, lpOpNorm_top_eq_maxRowL1Norm,
    mul_comm]
  exact Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 B

/-- Common upper-bound transfer: if $\|B\|_1 \le C$ and $\|B\|_\infty \le C$, then $\|B\|_p \le C$
for every $p \in \{1, 2, \infty\}$. -/
theorem lpOpNorm_le_of_one_le_of_top_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {C : ℝ}
    (h1 : Matrix.lpOpNorm 1 B ≤ C) (htop : Matrix.lpOpNorm ⊤ B ≤ C) : Matrix.lpOpNorm p B ≤ C := by
  have hC : 0 ≤ C := (Matrix.lpOpNorm_nonneg 1 B).trans h1
  rcases hp with rfl | rfl | rfl
  · exact h1
  · calc Matrix.lpOpNorm 2 B ≤ Real.sqrt (Matrix.lpOpNorm 1 B * Matrix.lpOpNorm ⊤ B) :=
          lpOpNorm_two_le_sqrt_one_mul_top B
      _ ≤ Real.sqrt (C * C) :=
          Real.sqrt_le_sqrt (mul_le_mul h1 htop (Matrix.lpOpNorm_nonneg ⊤ B) hC)
      _ = C := Real.sqrt_mul_self hC
  · exact htop

/-- For any $1 \le p \le \infty$, the induced operator $p$-norm of a diagonal matrix is bounded by
any nonnegative upper bound on the absolute values of its diagonal entries. -/
theorem lpOpNorm_diagonal_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (d : Fin n → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) : Matrix.lpOpNorm p (Matrix.diagonal d) ≤ C := by
  rw [Matrix.lpOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hcoord : ∀ i : Fin n, |(Matrix.diagonal d *ᵥ x.ofLp) i| ≤ |(C • x.ofLp) i| := fun i ↦ by
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
  calc ‖Matrix.toPiLpCLM p (Matrix.diagonal d) x‖
      = ‖WithLp.toLp p (Matrix.diagonal d *ᵥ x.ofLp)‖ := by rw [Matrix.toPiLpCLM_apply]
    _ ≤ ‖WithLp.toLp p (C • x.ofLp)‖ := norm_toLp_le_norm_toLp_of_abs_le hcoord
    _ = ‖C • x‖ := by rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
    _ = C * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]

/-- For $n > 0$ and any $1 \le p \le \infty$, if $|d_i| < 1$ for all $i$, then
$\|\mathrm{diag}(d)\|_p < 1$. -/
theorem lpOpNorm_diagonal_lt_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (hn : 0 < n)
    (d : Fin n → ℝ) (hd : ∀ i, |d i| < 1) : Matrix.lpOpNorm p (Matrix.diagonal d) < 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |d i|)
  have hC_nn : 0 ≤ C := (abs_nonneg (d ⟨0, hn⟩)).trans
    (Finset.le_sup' (fun i : Fin n ↦ |d i|) (Finset.mem_univ ⟨0, hn⟩))
  have hC_lt : C < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
  exact (lpOpNorm_diagonal_le p d hC_nn fun i ↦
    Finset.le_sup' (fun k : Fin n ↦ |d k|) (Finset.mem_univ i)).trans_lt hC_lt

end MatrixOpNormBridge

/-! ### Nonlinear finite-difference system and fixed-point iteration engine -/

section FixedPointEngine

/-- Every component of $\exp(-u)$ is strictly positive. -/
theorem vecExpNeg_pos {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : 0 < vecExpNeg u i := by
  rw [vecExpNeg_apply]; exact Real.exp_pos (-u i)

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
  ((hasDerivAt_id t).neg).exp.congr_deriv (by simp)

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have haux : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Icc x y) := by fun_prop
      obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope _ _ hlt hcont fun t _ ↦ hasDerivAt_exp_neg t
      have hexp_le : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.trans_lt hc.1])
      have hdiff : Real.exp (-x) - Real.exp (-y) = Real.exp (-c) * (y - x) := by
        have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope; linarith
      rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (sub_pos.mpr hlt),
        abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_of_le_one_left (sub_pos.mpr hlt).le hexp_le
  rcases le_total a b with hab | hba
  · exact haux ha hab
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a b]; exact haux hb hba

/-- `fixedPointIter` coincides with function iteration of `fixedPointStep`. -/
theorem fixedPointIter_eq_iterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ)
    (u₀ : Fin n → ℝ) (ℓ : ℕ) : fixedPointIter A h K u₀ ℓ = (fixedPointStep A h K)^[ℓ] u₀ := by
  induction ℓ with
  | zero => rw [fixedPointIter_zero, Function.iterate_zero_apply]
  | succ m ih => rw [fixedPointIter_succ, Function.iterate_succ_apply', ih]

/-- For $K \ge 0$, the contraction factor $L_p = h^4 K \|A^{-1}\|_p$ is nonnegative. -/
theorem contractionFactor_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ contractionFactor p A h K := by
  rw [contractionFactor_def]
  exact mul_nonneg (mul_nonneg (even_two_mul 2 |>.pow_nonneg h) hK) (Matrix.lpOpNorm_nonneg p A⁻¹)

/-- For $h, K > 0$, $L_p < 1$ is equivalent to $\|A^{-1}\|_p < 1 / (h^4 K)$. -/
theorem contractionFactor_lt_one_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {h K : ℝ} (hh : 0 < h) (hK : 0 < K) :
    contractionFactor p A h K < 1 ↔ Matrix.lpOpNorm p A⁻¹ < 1 / (h ^ 4 * K) := by
  rw [contractionFactor_def, mul_comm (h ^ 4 * K), lt_div_iff₀ (mul_pos (pow_pos hh 4) hK)]

/-- When $A$ is nonsingular, $u$ solves $A u = h^4 K \exp(-u)$ iff `fixedPointStep A h K u = u`. -/
theorem isDiscreteBeamSolution_iff_fixedPointStep {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (h K : ℝ) (u : Fin n → ℝ) :
    IsDiscreteBeamSolution A h K u ↔ fixedPointStep A h K u = u := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨fun hsol ↦ ?_, fun hfp ↦ ?_⟩
  · rw [isDiscreteBeamSolution_iff] at hsol
    calc fixedPointStep A h K u = A⁻¹ *ᵥ ((h ^ 4 * K) • vecExpNeg u) := by
          rw [fixedPointStep_def, Matrix.mulVec_smul]
      _ = A⁻¹ *ᵥ (A *ᵥ u) := by rw [hsol]
      _ = (A⁻¹ * A) *ᵥ u := by rw [Matrix.mulVec_mulVec]
      _ = u := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  · rw [isDiscreteBeamSolution_iff]; conv_lhs => rw [← hfp]
    rw [fixedPointStep_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- When $A^{-1} > 0$ entrywise and $h, K > 0$, `fixedPointStep A h K u > 0` for all $u$. -/
theorem fixedPointStep_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_pos : ∀ i j, 0 < A⁻¹ i j) {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (u : Fin n → ℝ) (i : Fin n) : 0 < fixedPointStep A h K u i := by
  have : Nonempty (Fin n) := ⟨i⟩
  rw [fixedPointStep_apply]; refine mul_pos (mul_pos (pow_pos hh 4) hK) ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hA_pos i j) (vecExpNeg_pos u j)) Finset.univ_nonempty

/-- Every solution of $A u = h^4 K \exp(-u)$ for nonsingular $A$ satisfies
$u = h^4 K A^{-1} \exp(-u)$. -/
theorem IsDiscreteBeamSolution.eq_fixedPointStep {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {h K : ℝ} {u : Fin n → ℝ} (hu : IsDiscreteBeamSolution A h K u) :
    u = fixedPointStep A h K u :=
  ((isDiscreteBeamSolution_iff_fixedPointStep hA h K u).mp hu).symm

/-- When $A$ is nonsingular with $A^{-1} > 0$ entrywise and $h, K > 0$, every solution $u$ of
$A u = h^4 K \exp(-u)$ is entrywise strictly positive. -/
theorem IsDiscreteBeamSolution.pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hA_pos : ∀ i j, 0 < A⁻¹ i j) {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    {u : Fin n → ℝ} (hu : IsDiscreteBeamSolution A h K u) (i : Fin n) : 0 < u i := by
  rw [hu.eq_fixedPointStep hA]; exact fixedPointStep_pos hA_pos hh hK u i

/-- When $A^{-1} > 0$ entrywise and $h, K > 0$, every iterate $u^\ell$ for $\ell \ge 1$ is
entrywise strictly positive regardless of $u_0$. -/
theorem fixedPointIter_pos_of_one_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_pos : ∀ i j, 0 < A⁻¹ i j) {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (u₀ : Fin n → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin n) :
    0 < fixedPointIter A h K u₀ ℓ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [fixedPointIter_succ]; exact fixedPointStep_pos hA_pos hh hK (fixedPointIter A h K u₀ m) i

/-- When $A^{-1} > 0$ entrywise, $h, K > 0$, and $u_0 > 0$, all iterates $u^\ell$ ($\ell \ge 0$)
are entrywise strictly positive. -/
theorem fixedPointIter_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_pos : ∀ i j, 0 < A⁻¹ i j) {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    {u₀ : Fin n → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (ℓ : ℕ) (i : Fin n) :
    0 < fixedPointIter A h K u₀ ℓ i := by
  cases ℓ with
  | zero => rw [fixedPointIter_zero]; exact hu₀ i
  | succ m =>
    rw [fixedPointIter_succ]
    exact fixedPointStep_pos hA_pos hh hK (fixedPointIter A h K u₀ m) i

/-- Coordinatewise Mean-Value Theorem representation for $\exp(-u) - \exp(-v)$ on positive vectors
$u, v > 0$: there exists $\xi > 0$ such that $\exp(-u) - \exp(-v) = -\mathrm{diag}(e^{-\xi})(u - v)$
and $\|\xi - v\|_p < \|u - v\|_p$ whenever $u \ne v$. -/
theorem exists_pos_vecExpNeg_sub_eq_diagonal_mulVec {n : ℕ} {u v : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∃ ξ : Fin n → ℝ, (∀ i, 0 < ξ i) ∧
      vecExpNeg u - vecExpNeg v = Matrix.diagonal (fun i ↦ -Real.exp (-ξ i)) *ᵥ (u - v) ∧
      (∀ i, |ξ i - v i| ≤ |u i - v i|) ∧ (∀ i, u i ≠ v i → |ξ i - v i| < |u i - v i|) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], u ≠ v →
        ‖WithLp.toLp p (ξ - v)‖ < ‖WithLp.toLp p (u - v)‖ := by
  have hcoord : ∀ i : Fin n, ∃ c : ℝ, 0 < c ∧
      Real.exp (-u i) - Real.exp (-v i) = -Real.exp (-c) * (u i - v i) ∧
      |c - v i| ≤ |u i - v i| ∧ (u i ≠ v i → |c - v i| < |u i - v i|) := fun i ↦ by
    rcases lt_trichotomy (u i) (v i) with hlt | heq | hgt
    · have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Icc (u i) (v i)) := by fun_prop
      obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope _ _ hlt hcont fun t _ ↦ hasDerivAt_exp_neg t
      have hmul := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
      have habs : |c - v i| < |u i - v i| := by
        rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hc.1]
      exact ⟨c, (hu i).trans hc.1, by linarith, habs.le, fun _ ↦ habs⟩
    · exact ⟨v i, hv i, by simp [heq], by simp, fun hne ↦ False.elim (hne heq)⟩
    · have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Icc (v i) (u i)) := by fun_prop
      obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope _ _ hgt hcont fun t _ ↦ hasDerivAt_exp_neg t
      have hmul := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
      have habs : |c - v i| < |u i - v i| := by
        rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hc.2]
      exact ⟨c, (hv i).trans hc.1, by linarith, habs.le, fun _ ↦ habs⟩
  choose ξ hξ_pos hξ_eq hξ_le hξ_lt using hcoord
  refine ⟨ξ, hξ_pos, ?_, hξ_le, hξ_lt, fun p _ huv ↦ ?_⟩
  · ext i; simp only [Pi.sub_apply, vecExpNeg_apply, Matrix.mulVec_diagonal]; exact hξ_eq i
  · exact norm_toLp_lt_norm_toLp_of_abs_lt (sub_ne_zero.mpr huv) hξ_le
      fun i hi ↦ hξ_lt i (sub_ne_zero.mp hi)

/-- Diagonal Mean-Value Theorem error relation and strict single-step contraction bound for
$u^\ell = h^4 K A^{-1} \exp(-u^{\ell-1})$ ($\ell \ge 2$, $u_0 > 0$): there exists $\xi > 0$ in the
$\ell^p$-ball around $u^{\ell-2}$ of radius $\|u^{\ell-1} - u^{\ell-2}\|_p$ such that
$G = -\mathrm{diag}(e^{-\xi})$ satisfies $\|G\|_p < 1$,
$\|u^\ell - u^{\ell-1}\|_p \le h^4 K \|A^{-1}\|_p \|G\|_p \|u^{\ell-1} - u^{\ell-2}\|_p$, and
strict inequality $< L_p \|u^{\ell-1} - u^{\ell-2}\|_p$ holds if $u^{\ell-1} \ne u^{\ell-2}$. -/
theorem exists_fixedPointIter_error_diagonal (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_pos : ∀ i j, 0 < A⁻¹ i j) {h K : ℝ}
    (hh : 0 < h) (hK : 0 < K) {u₀ : Fin n → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let uPrev := fixedPointIter A h K u₀ (ℓ - 1)
    let uPrev2 := fixedPointIter A h K u₀ (ℓ - 2)
    ∃ ξ : Fin n → ℝ, (∀ i, 0 < ξ i) ∧
      (uPrev ≠ uPrev2 → ‖WithLp.toLp p (ξ - uPrev2)‖ < ‖WithLp.toLp p (uPrev - uPrev2)‖) ∧
      Matrix.lpOpNorm p (Matrix.diagonal (fun i ↦ -Real.exp (-ξ i))) < 1 ∧
      ‖WithLp.toLp p (fixedPointIter A h K u₀ ℓ - uPrev)‖ ≤
        h ^ 4 * K * Matrix.lpOpNorm p A⁻¹ *
          Matrix.lpOpNorm p (Matrix.diagonal (fun i ↦ -Real.exp (-ξ i))) *
          ‖WithLp.toLp p (uPrev - uPrev2)‖ ∧
      (uPrev ≠ uPrev2 →
        ‖WithLp.toLp p (fixedPointIter A h K u₀ ℓ - uPrev)‖ <
          contractionFactor p A h K * ‖WithLp.toLp p (uPrev - uPrev2)‖) := by
  dsimp only
  set uPrev := fixedPointIter A h K u₀ (ℓ - 1)
  set uPrev2 := fixedPointIter A h K u₀ (ℓ - 2)
  obtain ⟨ξ, hξ_pos, hξ_mvt, _, _, hξ_ball⟩ :=
    exists_pos_vecExpNeg_sub_eq_diagonal_mulVec
      (fixedPointIter_pos hA_pos hh hK hu₀ (ℓ - 1))
      (fixedPointIter_pos hA_pos hh hK hu₀ (ℓ - 2))
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ -Real.exp (-ξ i))
  have hG_lt : Matrix.lpOpNorm p G < 1 := lpOpNorm_diagonal_lt_one p hn _ fun i ↦ by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hξ_pos i))
  have hstep_cur : fixedPointIter A h K u₀ ℓ = fixedPointStep A h K uPrev := by
    have h1 : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [h1, fixedPointIter_succ]
  have hstep_prev : uPrev = fixedPointStep A h K uPrev2 := by
    change fixedPointIter A h K u₀ (ℓ - 1) = fixedPointStep A h K uPrev2
    have h2 : ℓ - 1 = (ℓ - 2) + 1 := by omega
    rw [h2, fixedPointIter_succ]
  have hdiff_eq : fixedPointIter A h K u₀ ℓ - uPrev =
      (h ^ 4 * K) • (A⁻¹ *ᵥ (G *ᵥ (uPrev - uPrev2))) :=
    (congrArg₂ (· - ·) hstep_cur hstep_prev).trans (by
      rw [fixedPointStep_def, fixedPointStep_def, ← smul_sub, ← Matrix.mulVec_sub, hξ_mvt])
  have hhK : 0 < h ^ 4 * K := mul_pos (pow_pos hh 4) hK
  have hle_G : ‖WithLp.toLp p (fixedPointIter A h K u₀ ℓ - uPrev)‖ ≤
      h ^ 4 * K * Matrix.lpOpNorm p A⁻¹ * Matrix.lpOpNorm p G *
        ‖WithLp.toLp p (uPrev - uPrev2)‖ := by
    rw [hdiff_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hhK]
    calc h ^ 4 * K * ‖WithLp.toLp p (A⁻¹ *ᵥ (G *ᵥ (uPrev - uPrev2)))‖
        ≤ h ^ 4 * K * (Matrix.lpOpNorm p A⁻¹ * ‖WithLp.toLp p (G *ᵥ (uPrev - uPrev2))‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toLp_mulVec_le p A⁻¹ _) hhK.le
      _ ≤ h ^ 4 * K * (Matrix.lpOpNorm p A⁻¹ *
            (Matrix.lpOpNorm p G * ‖WithLp.toLp p (uPrev - uPrev2)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Matrix.norm_toLp_mulVec_le p G _) (Matrix.lpOpNorm_nonneg p A⁻¹)) hhK.le
      _ = h ^ 4 * K * Matrix.lpOpNorm p A⁻¹ * Matrix.lpOpNorm p G *
            ‖WithLp.toLp p (uPrev - uPrev2)‖ := by ring
  refine ⟨ξ, hξ_pos, hξ_ball p, hG_lt, hle_G, fun hne ↦ ?_⟩
  have hnorm_pos : 0 < ‖WithLp.toLp p (uPrev - uPrev2)‖ :=
    norm_pos_iff.mpr ((WithLp.toLp_eq_zero p).not.mpr (sub_ne_zero.mpr hne))
  have hAinv_pos : 0 < Matrix.lpOpNorm p A⁻¹ :=
    (hA_pos ⟨0, hn⟩ ⟨0, hn⟩).trans_le <|
      (le_abs_self _).trans <|
        (Real.norm_eq_abs _).symm.trans_le (Matrix.norm_apply_le_lpOpNorm p A⁻¹ ⟨0, hn⟩ ⟨0, hn⟩)
  have hLp_pos : 0 < contractionFactor p A h K := by
    rw [contractionFactor_def]; exact mul_pos hhK hAinv_pos
  calc ‖WithLp.toLp p (fixedPointIter A h K u₀ ℓ - uPrev)‖
      ≤ contractionFactor p A h K * Matrix.lpOpNorm p G * ‖WithLp.toLp p (uPrev - uPrev2)‖ := by
        rw [contractionFactor_def]; exact hle_G
    _ < contractionFactor p A h K * 1 * ‖WithLp.toLp p (uPrev - uPrev2)‖ :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hG_lt hLp_pos) hnorm_pos
    _ = contractionFactor p A h K * ‖WithLp.toLp p (uPrev - uPrev2)‖ := by rw [mul_one]

/-- Lipschitz contraction bound $\|F(u) - F(v)\|_p \le L_p \|u - v\|_p$ on $\{u : u \ge 0\}$. -/
theorem norm_toLp_fixedPointStep_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {h K : ℝ} (hK : 0 ≤ K) {u v : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ‖WithLp.toLp p (fixedPointStep A h K u - fixedPointStep A h K v)‖ ≤
      contractionFactor p A h K * ‖WithLp.toLp p (u - v)‖ := by
  have hhK : 0 ≤ h ^ 4 * K := mul_nonneg (even_two_mul 2 |>.pow_nonneg h) hK
  have hexp_le : ‖WithLp.toLp p (vecExpNeg u - vecExpNeg v)‖ ≤ ‖WithLp.toLp p (u - v)‖ :=
    norm_toLp_le_norm_toLp_of_abs_le fun i ↦ by
      simpa only [Pi.sub_apply, vecExpNeg_apply] using abs_exp_neg_sub_exp_neg_le (hu i) (hv i)
  rw [fixedPointStep_def, fixedPointStep_def, ← smul_sub, ← Matrix.mulVec_sub, WithLp.toLp_smul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hhK, contractionFactor_def]
  calc h ^ 4 * K * ‖WithLp.toLp p (A⁻¹ *ᵥ (vecExpNeg u - vecExpNeg v))‖
      ≤ h ^ 4 * K * (Matrix.lpOpNorm p A⁻¹ * ‖WithLp.toLp p (vecExpNeg u - vecExpNeg v)‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toLp_mulVec_le p A⁻¹ _) hhK
    _ ≤ h ^ 4 * K * (Matrix.lpOpNorm p A⁻¹ * ‖WithLp.toLp p (u - v)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le (Matrix.lpOpNorm_nonneg p A⁻¹)) hhK
    _ = h ^ 4 * K * Matrix.lpOpNorm p A⁻¹ * ‖WithLp.toLp p (u - v)‖ := by ring

/-- Banach contraction theorem for the nonlinear finite-difference beam system: when $A$ is
nonsingular with $A^{-1} > 0$ entrywise, $h, K > 0$, and $L_p = h^4 K \|A^{-1}\|_p < 1$, there
exists a unique solution $u^* \in \mathbb{R}^n$ to $A u = h^4 K \exp(-u)$, satisfying $u^* > 0$
entrywise, and from any $u_0 \ge 0$ the iterates converge to $u^*$ at geometric rate $L_p^\ell$. -/
theorem fixedPointIter_converges_of_contractionFactor_lt_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (hA_pos : ∀ i j, 0 < A⁻¹ i j)
    {h K : ℝ} (hh : 0 < h) (hK : 0 < K) (hL : contractionFactor p A h K < 1) :
    ∃ uStar : Fin n → ℝ, IsDiscreteBeamSolution A h K uStar ∧
      (∀ v : Fin n → ℝ, IsDiscreteBeamSolution A h K v → v = uStar) ∧ (∀ i : Fin n, 0 < uStar i) ∧
      ∀ u₀ : Fin n → ℝ, (∀ i, 0 ≤ u₀ i) →
        Filter.Tendsto (fixedPointIter A h K u₀) Filter.atTop (nhds uStar) ∧
        ∀ ℓ : ℕ, ‖WithLp.toLp p (fixedPointIter A h K u₀ ℓ - uStar)‖ ≤
          (contractionFactor p A h K) ^ ℓ * ‖WithLp.toLp p (u₀ - uStar)‖ := by
  let S : Set (WithLp p (Fin n → ℝ)) := {x | ∀ i : Fin n, 0 ≤ x.ofLp i}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ i : Fin n, {x : WithLp p (Fin n → ℝ) | 0 ≤ x.ofLp i} := by ext x; simp [S]
    rw [hS_eq]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((continuous_apply i).comp (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin n ↦ ℝ)).continuous)
  let F : WithLp p (Fin n → ℝ) → WithLp p (Fin n → ℝ) :=
    fun x ↦ WithLp.toLp p (fixedPointStep A h K x.ofLp)
  have hSF : Set.MapsTo F S S := fun x _ i ↦ (fixedPointStep_pos hA_pos hh hK x.ofLp i).le
  let Lnn : ℝ≥0 := ⟨contractionFactor p A h K, contractionFactor_nonneg p A h hK.le⟩
  have hLip : LipschitzWith Lnn (hSF.restrict F S S) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (F x.1) (F y.1) ≤ contractionFactor p A h K * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    change ‖WithLp.toLp p (fixedPointStep A h K x.1.ofLp) -
        WithLp.toLp p (fixedPointStep A h K y.1.ofLp)‖ ≤ contractionFactor p A h K * ‖x.1 - y.1‖
    rw [← WithLp.toLp_sub, ← WithLp.toLp_ofLp p x.1, ← WithLp.toLp_ofLp p y.1, ← WithLp.toLp_sub]
    exact norm_toLp_fixedPointStep_sub_le p A hK.le x.2 y.2
  have hContract : ContractingWith Lnn (hSF.restrict F S S) := ⟨by exact_mod_cast hL, hLip⟩
  obtain ⟨yStar, _, hy_fp, _, _⟩ := hContract.exists_fixedPoint' hS_closed.isComplete hSF
    (fun _ ↦ le_rfl : (0 : WithLp p (Fin n → ℝ)) ∈ S) (edist_ne_top 0 (F 0))
  let uStar : Fin n → ℝ := yStar.ofLp
  have huStar_fp : fixedPointStep A h K uStar = uStar := congrArg WithLp.ofLp hy_fp
  have huStar_sol : IsDiscreteBeamSolution A h K uStar :=
    (isDiscreteBeamSolution_iff_fixedPointStep hA h K uStar).mpr huStar_fp
  have huStar_pos : ∀ i : Fin n, 0 < uStar i := huStar_sol.pos hA hA_pos hh hK
  have huStar_nn : ∀ i : Fin n, 0 ≤ uStar i := fun i ↦ (huStar_pos i).le
  have hunique : ∀ v : Fin n → ℝ, IsDiscreteBeamSolution A h K v → v = uStar := fun v hv_sol ↦ by
    have hv_nn : ∀ i : Fin n, 0 ≤ v i := fun i ↦ (hv_sol.pos hA hA_pos hh hK i).le
    have hv_fp : fixedPointStep A h K v = v :=
      (isDiscreteBeamSolution_iff_fixedPointStep hA h K v).mp hv_sol
    have hbound : ‖WithLp.toLp p (v - uStar)‖ ≤
        contractionFactor p A h K * ‖WithLp.toLp p (v - uStar)‖ := by
      calc ‖WithLp.toLp p (v - uStar)‖
          = ‖WithLp.toLp p (fixedPointStep A h K v - fixedPointStep A h K uStar)‖ := by
            rw [hv_fp, huStar_fp]
        _ ≤ contractionFactor p A h K * ‖WithLp.toLp p (v - uStar)‖ :=
            norm_toLp_fixedPointStep_sub_le p A hK.le hv_nn huStar_nn
    have hzero : ‖WithLp.toLp p (v - uStar)‖ = 0 := by
      nlinarith [norm_nonneg (WithLp.toLp p (v - uStar))]
    exact sub_eq_zero.mp ((WithLp.toLp_eq_zero p).mp (norm_eq_zero.mp hzero))
  refine ⟨uStar, huStar_sol, hunique, huStar_pos, fun u₀ hu₀ ↦ ?_⟩
  have hiter_nn : ∀ ℓ i, 0 ≤ fixedPointIter A h K u₀ ℓ i := fun ℓ i ↦ by
    cases ℓ with
    | zero => rw [fixedPointIter_zero]; exact hu₀ i
    | succ m => rw [fixedPointIter_succ]; exact (fixedPointStep_pos hA_pos hh hK _ i).le
  have hgeom : ∀ ℓ : ℕ, ‖WithLp.toLp p (fixedPointIter A h K u₀ ℓ - uStar)‖ ≤
      (contractionFactor p A h K) ^ ℓ * ‖WithLp.toLp p (u₀ - uStar)‖ := fun ℓ ↦ by
    induction ℓ with
    | zero => simp
    | succ m ih =>
      calc ‖WithLp.toLp p (fixedPointIter A h K u₀ (m + 1) - uStar)‖
          = ‖WithLp.toLp p (fixedPointStep A h K (fixedPointIter A h K u₀ m) -
              fixedPointStep A h K uStar)‖ := by rw [fixedPointIter_succ, huStar_fp]
        _ ≤ contractionFactor p A h K * ‖WithLp.toLp p (fixedPointIter A h K u₀ m - uStar)‖ :=
            norm_toLp_fixedPointStep_sub_le p A hK.le (hiter_nn m) huStar_nn
        _ ≤ contractionFactor p A h K *
              ((contractionFactor p A h K) ^ m * ‖WithLp.toLp p (u₀ - uStar)‖) :=
            mul_le_mul_of_nonneg_left ih (contractionFactor_nonneg p A h hK.le)
        _ = (contractionFactor p A h K) ^ (m + 1) * ‖WithLp.toLp p (u₀ - uStar)‖ := by
            rw [pow_succ', mul_assoc]
  have htendsto_lp : Filter.Tendsto (fun ℓ ↦ WithLp.toLp p (fixedPointIter A h K u₀ ℓ))
      Filter.atTop (nhds (WithLp.toLp p uStar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrhs : Filter.Tendsto
        (fun ℓ : ℕ ↦ (contractionFactor p A h K) ^ ℓ * ‖WithLp.toLp p (u₀ - uStar)‖)
        Filter.atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (contractionFactor_nonneg p A h hK.le) hL).mul_const
          ‖WithLp.toLp p (u₀ - uStar)‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun ℓ ↦ by rw [← WithLp.toLp_sub]; exact hgeom ℓ) hrhs
  exact ⟨((PiLp.continuousLinearEquiv p ℝ (fun _ : Fin n ↦ ℝ)).continuous.tendsto
    (WithLp.toLp p uStar)).comp htendsto_lp, hgeom⟩

/-- Under $L_p = h^4 K \|A^{-1}\|_p < 1$, $A u = h^4 K \exp(-u)$ admits a unique solution in
$\mathbb{R}^n$. -/
theorem existsUnique_isDiscreteBeamSolution_of_contractionFactor_lt_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (hA_pos : ∀ i j, 0 < A⁻¹ i j)
    {h K : ℝ} (hh : 0 < h) (hK : 0 < K) (hL : contractionFactor p A h K < 1) :
    ∃! uStar : Fin n → ℝ, IsDiscreteBeamSolution A h K uStar := by
  obtain ⟨uStar, hsol, hunique, _, _⟩ :=
    fixedPointIter_converges_of_contractionFactor_lt_one p hA hA_pos hh hK hL
  exact ⟨uStar, hsol, hunique⟩

end FixedPointEngine

/-! ### Closed-form 1-based power sums -/

section PowerSums

/-- Sum $\sum_{k=0}^{n-1} (k + 1) = n(n + 1)/2$ over `Finset.range n` in $\mathbb{R}$. -/
theorem sum_range_one_based_pow_one (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sum $\sum_{k=0}^{n-1} (k + 1)^2 = n(n + 1)(2n + 1)/6$ over `Finset.range n` in $\mathbb{R}$. -/
theorem sum_range_one_based_pow_two (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sum $\sum_{k=0}^{n-1} (k + 1)^3 = (n(n + 1)/2)^2$ over `Finset.range n` in $\mathbb{R}$. -/
theorem sum_range_one_based_pow_three (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 3) = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sum $\sum_{i : \mathrm{Fin}\, n} (i + 1) = n(n + 1)/2$ in $\mathbb{R}$. -/
theorem sum_fin_one_based_pow_one (n : ℕ) :
    (∑ i : Fin n, ((i.1 : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1)) n]; exact sum_range_one_based_pow_one n

/-- Sum $\sum_{i : \mathrm{Fin}\, n} (i + 1)^2 = n(n + 1)(2n + 1)/6$ in $\mathbb{R}$. -/
theorem sum_fin_one_based_pow_two (n : ℕ) :
    (∑ i : Fin n, ((i.1 : ℝ) + 1) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) n]
  exact sum_range_one_based_pow_two n

/-- Sum $\sum_{i : \mathrm{Fin}\, n} (i + 1)^3 = (n(n + 1)/2)^2$ in $\mathbb{R}$. -/
theorem sum_fin_one_based_pow_three (n : ℕ) :
    (∑ i : Fin n, ((i.1 : ℝ) + 1) ^ 3) = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 3) n]
  exact sum_range_one_based_pow_three n

end PowerSums

end Papers.arxiv_2104_02280
