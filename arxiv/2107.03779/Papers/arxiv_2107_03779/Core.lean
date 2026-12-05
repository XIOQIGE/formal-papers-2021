module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vyacheslav Kungurtsev and Vladimir Shikhman, "Regularized quasi-monotone method for stochastic
optimization", arXiv:2107.03779 (v1), https://arxiv.org/abs/2107.03779. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Regularized Quasi-Monotone Method: Proximal Conjugate and Algorithm Recursion

This module establishes the deterministic convex-duality foundation and iterate recursion of the
Regularized Quasi-Monotone (RQM) method on a real Hilbert space `E` equipped with an arbitrary
general norm `p` and its dual norm `q` (`TauCeti.IsDualNormPair p q`):

1. **Cumulative weights and strong convexity parameters**: `Papers.arxiv_2107_03779.cumWeight`
   ($A_k = \sum_{\ell=0}^{k} a_\ell$) and `Papers.arxiv_2107_03779.strongParam`
   ($\mu_k = A_k \sigma + \gamma_k \beta$), satisfying `A_{k+1} = A_k + a_{k+1}` and `0 < μ_k`.
2. **Composite regularized Fenchel conjugate**: for a convex regularizer `g` ($\sigma$-strongly
   convex w.r.t. `p` on a convex domain `D`) and a prox-function `Ψ` ($\beta$-strongly convex
   w.r.t. `p` on `D`), the auxiliary conjugate
   $$\varphi_k(s) = \sup_{x \in D} \{\langle s, x \rangle - A_k g(x) - \gamma_k \Psi(x)\}$$
   is well-defined and finite everywhere whenever every subproblem admits a minimizer on `D`,
   attains its supremum at the unique minimizer `proxArgmin`, is Fréchet differentiable everywhere
   with gradient `proxArgmin (-s)` (`Papers.arxiv_2107_03779.hasGradientAt_proxConj`), and
   satisfies the
   `(1 / μ_k)`-smoothness descent bound (`Papers.arxiv_2107_03779.proxConj_le_add_inner_add_sq`)
   and
   `(1 / μ_k)`-Lipschitz continuity of the gradient
   (`Papers.arxiv_2107_03779.primal_norm_sub_le_inv_mul_dual_norm`).
3. **RQM iterate recursion**: given initial `x_0 = proxArgmin 0`, cumulative subgradient estimates
   `s_k`, forecasts `x^+_k = proxArgmin s_k`, and primal averages
   `x_{k+1} = (A_k / A_{k+1}) x_k + (a_{k+1} / A_{k+1}) x^+_k`, we prove that every iterate stays
   in `D` and equals the convex combination
   `(1 / A_k) (a_0 x_0 + ∑_{\ell=1}^k a_\ell x^+_{\ell-1})`.

## Main declarations

* `Papers.arxiv_2107_03779.cumWeight`, `Papers.arxiv_2107_03779.strongParam`: cumulative weights
  $A_k$ and strong
  convexity moduli $\mu_k$.
* `Papers.arxiv_2107_03779.isDualNormPair_add_le_left`,
  `Papers.arxiv_2107_03779.isDualNormPair_add_le_right`,
  `Papers.arxiv_2107_03779.isDualNormPair_dual_le_of_primal_ge`,
  `Papers.arxiv_2107_03779.exists_norm_bounds_of_isDualNormPair`: triangle inequalities for
  general
  dual-norm pairs and two-sided norm equivalence on finite-dimensional real inner product spaces.
* `Papers.arxiv_2107_03779.proxObjective`, `Papers.arxiv_2107_03779.proxConj`,
  `Papers.arxiv_2107_03779.proxArgmin`:
  auxiliary subproblem objective, Fenchel conjugate $\varphi_k$, and unique minimizer.
* `Papers.arxiv_2107_03779.proxConj_le_add_inner_add_sq`,
  `Papers.arxiv_2107_03779.hasFDerivAt_proxConj`,
  `Papers.arxiv_2107_03779.hasGradientAt_proxConj`,
  `Papers.arxiv_2107_03779.isSmoothWrt_proxConj`,
  `Papers.arxiv_2107_03779.continuous_proxConj`,
  `Papers.arxiv_2107_03779.primal_norm_sub_le_inv_mul_dual_norm`,
  `Papers.arxiv_2107_03779.continuous_proxArgmin`:
  smoothness descent inequality, exact gradient identity $\nabla \varphi_k(-s) = x^+$,
  global $(1 / \mu_k)$-smoothness (`TauCeti.IsSmoothWrt`), $(1 / \mu_k)$-Lipschitz continuity of
  $\nabla \varphi_k$ with respect to the dual-norm pair, and continuity of $\varphi_k$ and
  `proxArgmin`.
* `Papers.arxiv_2107_03779.primalAvg`, `Papers.arxiv_2107_03779.Trajectory`,
  `Papers.arxiv_2107_03779.mkTrajectory`,
  `Papers.arxiv_2107_03779.mkTrajectory_x_zero`, `Papers.arxiv_2107_03779.mkTrajectory_s_zero`,
  `Papers.arxiv_2107_03779.mkTrajectory_x_succ`, `Papers.arxiv_2107_03779.mkTrajectory_s_succ`,
  `Papers.arxiv_2107_03779.mkTrajectory_xPlus`,
  `Papers.arxiv_2107_03779.primalAvg_eq_convex_comb`:
  the RQM algorithm recursion, canonical trajectory API, and convex-combination representation.

## Source correspondence

Corresponds to `rqm1.tex` (arXiv:2107.03779v1, Sections 2–3):
* `\label{eq:Ak}`, `\label{eq:gamma-k}`: `cumWeight`, `cumWeight_succ`, `cumWeight_pos`.
* Section 2 general primal/dual norm setup (`‖·‖`, `‖·‖_*`):
  `isDualNormPair_add_le_left`, `isDualNormPair_add_le_right`,
  `isDualNormPair_dual_le_of_primal_ge`, `exists_norm_bounds_of_isDualNormPair`.
* Algorithm (RQM) Steps 0–4, and Theorem 1 iterate
  identities: `primalAvg`, `cumWeight_smul_primalAvg_succ`, `primalAvg_sub_linear_comb`,
  `Trajectory`, `mkTrajectory`, `mkTrajectory_x_zero`, `mkTrajectory_s_zero`,
  `mkTrajectory_x_succ`, `mkTrajectory_s_succ`, `mkTrajectory_xPlus`,
  `primalAvg_eq_convex_comb`, `Trajectory.x_eq_convex_comb`.
* `\label{eq:phi-k}`, `\label{eq:phi-plus}`:
  `proxConj`, `strongParam`, `proxConj_le_add_inner_add_sq`, `hasFDerivAt_proxConj`,
  `hasGradientAt_proxConj`, `isSmoothWrt_proxConj`, `continuous_proxConj`,
  `primal_norm_sub_le_inv_mul_dual_norm`, `continuous_proxArgmin`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2107_03779

/-! ### 1. Cumulative weights and strong convexity parameters -/

section Weights

/-- Cumulative weight $A_k = \sum_{\ell=0}^{k} a_\ell$ associated with a step-weight sequence
$a$. -/
def cumWeight (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1), a l

/-- Definitional unfolding of `Papers.arxiv_2107_03779.cumWeight`. -/
theorem cumWeight_def (a : ℕ → ℝ) (k : ℕ) :
    cumWeight a k = ∑ l ∈ Finset.range (k + 1), a l := rfl

@[simp, grind =]
theorem cumWeight_zero (a : ℕ → ℝ) : cumWeight a 0 = a 0 := by
  simp [cumWeight_def]

@[simp, grind =]
theorem cumWeight_succ (a : ℕ → ℝ) (k : ℕ) :
    cumWeight a (k + 1) = cumWeight a k + a (k + 1) := by
  simp [cumWeight_def, Finset.sum_range_succ]

/-- Positivity of $A_k$ when all step weights $a_\ell$ are positive. -/
theorem cumWeight_pos {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (k : ℕ) : 0 < cumWeight a k := by
  induction k with
  | zero => simpa using ha 0
  | succ k ih => rw [cumWeight_succ]; linarith [ha (k + 1)]

/-- Monotonicity of cumulative weights $A_k \le A_{k+1}$ for nonnegative $a$. -/
theorem cumWeight_le_succ {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (k : ℕ) :
    cumWeight a k ≤ cumWeight a (k + 1) := by
  rw [cumWeight_succ]; linarith [ha (k + 1)]

/-- Strong convexity modulus $\mu_k = A_k \sigma + \gamma_k \beta$ of $A_k g + \gamma_k \Psi$. -/
def strongParam (a γ : ℕ → ℝ) (σ β : ℝ) (k : ℕ) : ℝ :=
  cumWeight a k * σ + γ k * β

/-- Definitional unfolding of `Papers.arxiv_2107_03779.strongParam`. -/
theorem strongParam_def (a γ : ℕ → ℝ) (σ β : ℝ) (k : ℕ) :
    strongParam a γ σ β k = cumWeight a k * σ + γ k * β := rfl

/-- Positivity of $\mu_k$ under $a_\ell > 0$, $\gamma_k > 0$, $\sigma \ge 0$, $\beta > 0$. -/
theorem strongParam_pos {a γ : ℕ → ℝ} {σ β : ℝ} (ha : ∀ k, 0 < a k) (hγ : ∀ k, 0 < γ k)
    (hσ : 0 ≤ σ) (hβ : 0 < β) (k : ℕ) : 0 < strongParam a γ σ β k := by
  rw [strongParam_def]
  have h1 : 0 ≤ cumWeight a k * σ := mul_nonneg (cumWeight_pos ha k).le hσ
  have h2 : 0 < γ k * β := mul_pos (hγ k) hβ
  linarith

/-- Lower bound $\gamma_k \beta \le \mu_k$ when all step weights $a_\ell$ are positive and
$\sigma \ge 0$. -/
theorem mul_le_strongParam_right {a γ : ℕ → ℝ} {σ β : ℝ} (ha : ∀ k, 0 < a k) (hσ : 0 ≤ σ)
    (k : ℕ) : γ k * β ≤ strongParam a γ σ β k := by
  rw [strongParam_def]
  linarith [mul_nonneg (cumWeight_pos ha k).le hσ]

/-- Lower bound $A_k \sigma \le \mu_k$ when all $\gamma_\ell > 0$ and $\beta > 0$. -/
theorem mul_le_strongParam_left {a γ : ℕ → ℝ} {σ β : ℝ} (hγ : ∀ k, 0 < γ k) (hβ : 0 < β)
    (k : ℕ) : cumWeight a k * σ ≤ strongParam a γ σ β k := by
  rw [strongParam_def]
  linarith [mul_pos (hγ k) hβ]

end Weights

/-! ### 2. Dual-norm subadditivity and finite-dimensional norm equivalence -/

section DualNormBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subadditivity $p(x + y) \le p(x) + p(y)$ of the primal gauge in a dual-norm pair `(p, q)`. -/
theorem isDualNormPair_add_le_left {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q) (x y : E) :
    p (x + y) ≤ p x + p y := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hle⟩ := hd.exists_dual_left (x + y) (half_pos hε)
  rw [inner_add_left] at hle
  have hx : ⟪x, v⟫_ℝ ≤ p x :=
    (hd.inner_le x v).trans (mul_le_of_le_one_right (hd.nonneg_left x) hv)
  have hy : ⟪y, v⟫_ℝ ≤ p y :=
    (hd.inner_le y v).trans (mul_le_of_le_one_right (hd.nonneg_left y) hv)
  linarith

/-- Subadditivity $q(u + v) \le q(u) + q(v)$ of the dual gauge in a dual-norm pair `(p, q)`. -/
theorem isDualNormPair_add_le_right {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q) (u v : E) :
    q (u + v) ≤ q u + q v :=
  isDualNormPair_add_le_left hd.symm u v

private lemma isDualNormPair_sum_le_left {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q)
    {ι : Type*} (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hd.map_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (isDualNormPair_add_le_left hd _ _).trans (add_le_add_right ih _)

/-- If the primal gauge in a dual-norm pair `(p, q)` satisfies $c \|x\| \le p(x)$ with $c > 0$,
then the dual gauge satisfies $q(v) \le c^{-1} \|v\|$. -/
theorem isDualNormPair_dual_le_of_primal_ge {p q : E → ℝ} {c : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hc : 0 < c) (hp_ge : ∀ x, c * ‖x‖ ≤ p x) (v : E) :
    q v ≤ c⁻¹ * ‖v‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨x, hx, hle⟩ := hd.exists_dual_right v (half_pos hε)
  have hx_norm : ‖x‖ ≤ c⁻¹ := by
    calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left ((hp_ge x).trans hx) (inv_nonneg.mpr hc.le)
      _ = c⁻¹ := mul_one _
  have hcs : ⟪x, v⟫_ℝ ≤ c⁻¹ * ‖v‖ :=
    (real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx_norm (norm_nonneg v))
  linarith

/-- On a finite-dimensional real inner product space `E`, any definite primal gauge `p` in a
dual-norm pair `(p, q)` is two-sidedly equivalent to the ambient norm `‖·‖`, and `q` is bounded
above by `c⁻¹ * ‖·‖`. -/
theorem exists_norm_bounds_of_isDualNormPair [FiniteDimensional ℝ E] {p q : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hp_def : ∀ x, p x = 0 → x = 0) :
    ∃ c > 0, ∃ C > 0, (∀ x, c * ‖x‖ ≤ p x) ∧ (∀ x, p x ≤ C * ‖x‖) ∧
      (∀ v, q v ≤ c⁻¹ * ‖v‖) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ ?_, fun x ↦ ?_, fun v ↦ ?_⟩
    · rw [Subsingleton.elim x 0, norm_zero, mul_zero, hd.map_zero_left]
    · rw [Subsingleton.elim x 0, norm_zero, mul_zero, hd.map_zero_left]
    · rw [Subsingleton.elim v 0, norm_zero, mul_zero, hd.map_zero_right]
  · let b := stdOrthonormalBasis ℝ E
    set C : ℝ := (∑ i, p (b i)) + 1
    have hsum_nn : 0 ≤ ∑ i, p (b i) := Finset.sum_nonneg fun i _ ↦ hd.nonneg_left (b i)
    have hC : 0 < C := by linarith
    have hp_le : ∀ x : E, p x ≤ C * ‖x‖ := fun x ↦ by
      have hterm : ∀ i, p (⟪b i, x⟫_ℝ • b i) ≤ p (b i) * ‖x‖ := fun i ↦ by
        rw [hd.smul_left]
        have hin : |⟪b i, x⟫_ℝ| ≤ ‖x‖ := by
          simpa only [b.orthonormal.1 i, one_mul] using abs_real_inner_le_norm (b i) x
        calc |⟪b i, x⟫_ℝ| * p (b i)
            ≤ ‖x‖ * p (b i) := mul_le_mul_of_nonneg_right hin (hd.nonneg_left (b i))
          _ = p (b i) * ‖x‖ := mul_comm _ _
      calc p x = p (∑ i, ⟪b i, x⟫_ℝ • b i) := by rw [b.sum_repr' x]
        _ ≤ ∑ i, p (⟪b i, x⟫_ℝ • b i) := isDualNormPair_sum_le_left hd Finset.univ _
        _ ≤ ∑ i, p (b i) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i, p (b i)) * ‖x‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
    have hp_lip : ∀ x y : E, |p x - p y| ≤ C * ‖x - y‖ := fun x y ↦ by
      have h1 : p x - p y ≤ p (x - y) := by
        have h := isDualNormPair_add_le_left hd (x - y) y
        rw [sub_add_cancel] at h
        linarith
      have h2 : p y - p x ≤ p (x - y) := by
        have h := isDualNormPair_add_le_left hd (y - x) x
        rw [sub_add_cancel, ← neg_sub x y, hd.neg_left] at h
        linarith
      exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hp_le (x - y))
    have hp_cont : Continuous p := Metric.continuous_iff.mpr fun x ε hε ↦
      ⟨ε / C, div_pos hε hC, fun y hy ↦ by
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hy
        have hlt : C * ‖y - x‖ < C * (ε / C) := mul_lt_mul_of_pos_left hy hC
        rw [mul_div_cancel₀ ε hC.ne'] at hlt
        exact (hp_lip y x).trans_lt hlt⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hsph_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hsph_ne hp_cont.continuousOn
    set c : ℝ := p x₀
    have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀_mem
    have hc : 0 < c := by
      refine lt_of_le_of_ne (hd.nonneg_left x₀) fun h0 ↦ ?_
      have hx₀_zero : x₀ = 0 := hp_def x₀ h0.symm
      rw [hx₀_zero, norm_zero] at hx₀_norm
      exact zero_ne_one hx₀_norm
    have hp_ge : ∀ x : E, c * ‖x‖ ≤ p x := fun x ↦ by
      by_cases hx : x = 0
      · rw [hx, norm_zero, mul_zero]
        exact hd.nonneg_left 0
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hu_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
        have hmin_u : c ≤ p (‖x‖⁻¹ • x) := hx₀_min hu_mem
        rw [hd.smul_left, abs_of_nonneg (inv_nonneg.mpr hnx.le)] at hmin_u
        calc c * ‖x‖ ≤ (‖x‖⁻¹ * p x) * ‖x‖ := mul_le_mul_of_nonneg_right hmin_u hnx.le
          _ = p x := by field_simp [hnx.ne']
    exact ⟨c, hc, C, hC, hp_ge, hp_le, isDualNormPair_dual_le_of_primal_ge hd hc hp_ge⟩

end DualNormBounds

/-! ### 3. Proximal auxiliary objective, conjugate $\varphi_k$, and smoothness duality -/

section ProxConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary subproblem objective $x \mapsto \langle s, x \rangle + A g(x) + \gamma \Psi(x)$. -/
def proxObjective (g Ψ : E → ℝ) (A γ : ℝ) (s x : E) : ℝ :=
  ⟪s, x⟫_ℝ + A * g x + γ * Ψ x

/-- Definitional unfolding of `Papers.arxiv_2107_03779.proxObjective`. -/
theorem proxObjective_def (g Ψ : E → ℝ) (A γ : ℝ) (s x : E) :
    proxObjective g Ψ A γ s x = ⟪s, x⟫_ℝ + A * g x + γ * Ψ x := rfl

/-- Auxiliary dual conjugate
$\varphi(s) = \sup_{x \in D} \{\langle s, x \rangle - A g(x) - \gamma \Psi(x)\}$. -/
def proxConj (D : Set E) (g Ψ : E → ℝ) (A γ : ℝ) (s : E) : ℝ :=
  sSup ((fun x ↦ ⟪s, x⟫_ℝ - A * g x - γ * Ψ x) '' D)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.proxConj`. -/
theorem proxConj_def (D : Set E) (g Ψ : E → ℝ) (A γ : ℝ) (s : E) :
    proxConj D g Ψ A γ s = sSup ((fun x ↦ ⟪s, x⟫_ℝ - A * g x - γ * Ψ x) '' D) := rfl

/-- Strong convexity of $x \mapsto \langle s, x \rangle + A g(x) + \gamma \Psi(x)$ on `D` with
modulus $\mu = A \sigma + \gamma \beta$ when $A \ge 0$, $\gamma \ge 0$. -/
theorem isStronglyConvexWrt_proxObjective {D : Set E} {p g Ψ : E → ℝ} {A γ σ β : ℝ}
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hg : TauCeti.IsStronglyConvexWrt D p σ g)
    (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ) (s : E) :
    TauCeti.IsStronglyConvexWrt D p (A * σ + γ * β) (proxObjective g Ψ A γ s) := by
  have hlin : TauCeti.IsStronglyConvexWrt D p 0 (fun x ↦ ⟪s, x⟫_ℝ) := by
    refine ⟨hg.convex, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [inner_add_right, inner_smul_right, zero_div, zero_mul, mul_zero, sub_zero, le_refl]
  have hsum := (hlin.add (hg.const_mul hA)).add (hΨ.const_mul hγ)
  have hfun : (fun x ↦ ⟪s, x⟫_ℝ + A * g x + γ * Ψ x) = proxObjective g Ψ A γ s :=
    funext fun _ ↦ rfl
  simpa only [zero_add, hfun] using hsum

/-- Quadratic growth of the auxiliary subproblem around a minimizer `xHat ∈ D`. -/
theorem proxObjective_quadratic_growth {D : Set E} {p g Ψ : E → ℝ} {A γ σ β : ℝ}
    (heven : ∀ v, p (-v) = p v) (hA : 0 ≤ A) (hγ : 0 ≤ γ)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    {s xHat y : E} (hxHat : xHat ∈ D) (hmin : IsMinOn (proxObjective g Ψ A γ s) D xHat)
    (hy : y ∈ D) :
    ((A * σ + γ * β) / 2) * (p (y - xHat)) ^ 2 ≤
      proxObjective g Ψ A γ s y - proxObjective g Ψ A γ s xHat :=
  GameTheory.mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn
    (isStronglyConvexWrt_proxObjective hA hγ hg hΨ s) heven hxHat hmin hy

/-- Uniqueness of minimizers of the auxiliary subproblem when $A \sigma + \gamma \beta > 0$ and
$p$ is definite (`p v = 0 → v = 0`). -/
theorem proxObjective_minimizer_unique {D : Set E} {p g Ψ : E → ℝ} {A γ σ β : ℝ}
    (heven : ∀ v, p (-v) = p v) (hp_def : ∀ v, p v = 0 → v = 0)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    {s x₁ x₂ : E} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hmin₁ : IsMinOn (proxObjective g Ψ A γ s) D x₁)
    (hmin₂ : IsMinOn (proxObjective g Ψ A γ s) D x₂) : x₁ = x₂ := by
  have hq := proxObjective_quadratic_growth heven hA hγ hg hΨ hx₁ hmin₁ hx₂
  have hle : proxObjective g Ψ A γ s x₂ ≤ proxObjective g Ψ A γ s x₁ := hmin₂ hx₁
  have hsq : (p (x₂ - x₁)) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (p (x₂ - x₁))]
  have hp0 : p (x₂ - x₁) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact (sub_eq_zero.mp (hp_def (x₂ - x₁) hp0)).symm

/-- When `xHat ∈ D` minimizes `proxObjective g Ψ A γ (-s)` on `D`, `proxConj D g Ψ A γ s` equals
`⟪s, xHat⟫ - A * g xHat - γ * Ψ xHat`. -/
theorem proxConj_eq_of_isMinOn {D : Set E} {g Ψ : E → ℝ} {A γ : ℝ} {s xHat : E}
    (hxHat : xHat ∈ D) (hmin : IsMinOn (proxObjective g Ψ A γ (-s)) D xHat) :
    proxConj D g Ψ A γ s = ⟪s, xHat⟫_ℝ - A * g xHat - γ * Ψ xHat := by
  rw [proxConj_def]
  have hle_all : ∀ y ∈ D,
      ⟪s, y⟫_ℝ - A * g y - γ * Ψ y ≤ ⟪s, xHat⟫_ℝ - A * g xHat - γ * Ψ xHat := by
    intro y hy
    have hle : proxObjective g Ψ A γ (-s) xHat ≤ proxObjective g Ψ A γ (-s) y := hmin hy
    simp only [proxObjective_def, inner_neg_left] at hle
    linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨xHat, hxHat⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hle_all y hy
  · refine le_csSup ?_ ⟨xHat, hxHat, rfl⟩
    refine ⟨⟪s, xHat⟫_ℝ - A * g xHat - γ * Ψ xHat, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hle_all y hy

/-- Lower bound $\langle s, x \rangle - A g(x) - \gamma \Psi(x) \le \varphi(s)$ for any $x \in D$
whenever the subproblem at $-s$ attains a minimizer on $D$. -/
theorem sub_le_proxConj {D : Set E} {g Ψ : E → ℝ} {A γ : ℝ} {s x : E}
    (hex : ∃ xHat ∈ D, IsMinOn (proxObjective g Ψ A γ (-s)) D xHat) (hx : x ∈ D) :
    ⟪s, x⟫_ℝ - A * g x - γ * Ψ x ≤ proxConj D g Ψ A γ s := by
  obtain ⟨xHat, hxHat, hmin⟩ := hex
  rw [proxConj_eq_of_isMinOn hxHat hmin]
  have hle : proxObjective g Ψ A γ (-s) xHat ≤ proxObjective g Ψ A γ (-s) x := hmin hx
  simp only [proxObjective_def, inner_neg_left] at hle
  linarith

/-- Strong-convexity-to-smoothness descent bound for $\varphi$:
if `xHat ∈ D` minimizes `proxObjective g Ψ A γ (-s)` on `D` and the subproblem at `-s'` admits a
minimizer on `D`, then
$$\varphi(s') \le \varphi(s) + \langle \hat{x}, s' - s \rangle + \frac{1}{2 \mu} q(s' - s)^2,$$
where $\mu = A \sigma + \gamma \beta > 0$ and `(p, q)` is a dual-norm pair. -/
theorem proxConj_le_add_inner_add_sq {D : Set E} {p q g Ψ : E → ℝ} {A γ σ β : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    {s s' xHat : E} (hxHat : xHat ∈ D) (hmin : IsMinOn (proxObjective g Ψ A γ (-s)) D xHat)
    (hex' : ∃ yHat ∈ D, IsMinOn (proxObjective g Ψ A γ (-s')) D yHat) :
    proxConj D g Ψ A γ s' ≤
      proxConj D g Ψ A γ s + ⟪xHat, s' - s⟫_ℝ +
        (1 / (2 * (A * σ + γ * β))) * (q (s' - s)) ^ 2 := by
  obtain ⟨yHat, hyHat, hmin'⟩ := hex'
  rw [proxConj_eq_of_isMinOn hyHat hmin', proxConj_eq_of_isMinOn hxHat hmin]
  have hq := proxObjective_quadratic_growth hd.neg_left hA hγ hg hΨ hxHat hmin hyHat
  simp only [proxObjective_def, inner_neg_left] at hq
  have hholder : ⟪yHat - xHat, s' - s⟫_ℝ ≤ p (yHat - xHat) * q (s' - s) :=
    hd.inner_le (yHat - xHat) (s' - s)
  set μ := A * σ + γ * β
  have hsq : 0 ≤ (μ * p (yHat - xHat) - q (s' - s)) ^ 2 / (2 * μ) := by positivity
  have hyoung : (1 / (2 * μ)) * (q (s' - s)) ^ 2 -
      (p (yHat - xHat) * q (s' - s) - (μ / 2) * (p (yHat - xHat)) ^ 2) =
      (μ * p (yHat - xHat) - q (s' - s)) ^ 2 / (2 * μ) := by
    field_simp [hμ.ne']
    ring
  have hinner : ⟪s', yHat⟫_ℝ - ⟪s, yHat⟫_ℝ = ⟪xHat, s' - s⟫_ℝ + ⟪yHat - xHat, s' - s⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm s' yHat, real_inner_comm s yHat]
    ring
  linarith

/-- Lower linear support inequality for $\varphi$: if `xHat ∈ D` minimizes
`proxObjective g Ψ A γ (-s)` and the subproblem at `-s'` admits a minimizer, then
$\varphi(s) + \langle \hat{x}, s' - s \rangle \le \varphi(s')$. -/
theorem proxConj_add_inner_le {D : Set E} {g Ψ : E → ℝ} {A γ : ℝ} {s s' xHat : E}
    (hxHat : xHat ∈ D) (hmin : IsMinOn (proxObjective g Ψ A γ (-s)) D xHat)
    (hex' : ∃ yHat ∈ D, IsMinOn (proxObjective g Ψ A γ (-s')) D yHat) :
    proxConj D g Ψ A γ s + ⟪xHat, s' - s⟫_ℝ ≤ proxConj D g Ψ A γ s' := by
  have hle := sub_le_proxConj hex' hxHat
  rw [proxConj_eq_of_isMinOn hxHat hmin]
  have hinner : ⟪s, xHat⟫_ℝ + ⟪xHat, s' - s⟫_ℝ = ⟪s', xHat⟫_ℝ := by
    rw [real_inner_comm (s' - s) xHat, inner_sub_left]
    ring
  linarith

/-- Exact Fréchet derivative of $\varphi$ at $s$: whenever every subproblem admits a minimizer on
`D`, `xHat ∈ D` minimizes `proxObjective g Ψ A γ (-s)` on `D`, and `q` is bounded by a multiple
`C` of the ambient norm (`q v ≤ C * ‖v‖`), `proxConj D g Ψ A γ` has Fréchet derivative
`innerSL ℝ xHat` at `s`. -/
theorem hasFDerivAt_proxConj {D : Set E} {p q g Ψ : E → ℝ} {A γ σ β C : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hq_le : ∀ v, q v ≤ C * ‖v‖)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    (hex : ∀ u : E, ∃ yHat ∈ D, IsMinOn (proxObjective g Ψ A γ (-u)) D yHat)
    {s xHat : E} (hxHat : xHat ∈ D) (hmin : IsMinOn (proxObjective g Ψ A γ (-s)) D xHat) :
    HasFDerivAt (proxConj D g Ψ A γ) (innerSL ℝ xHat) s := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  set M := (1 / (2 * (A * σ + γ * β))) * C ^ 2
  have hM : 0 ≤ M := by positivity
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < c / (M + 1) by positivity)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hlow := proxConj_add_inner_le (s' := s + h) hxHat hmin (hex (s + h))
  have hup := proxConj_le_add_inner_add_sq (s' := s + h) hd hA hγ hμ hg hΨ hxHat hmin
    (hex (s + h))
  simp only [add_sub_cancel_left] at hlow hup
  have hqsq : (q h) ^ 2 ≤ (C * ‖h‖) ^ 2 :=
    sq_le_sq' (by linarith [hd.nonneg_right h, hq_le h]) (hq_le h)
  have hcoeff : 0 ≤ 1 / (2 * (A * σ + γ * β)) := by positivity
  have hmul : (1 / (2 * (A * σ + γ * β))) * (q h) ^ 2 ≤ M * ‖h‖ ^ 2 := by
    calc (1 / (2 * (A * σ + γ * β))) * (q h) ^ 2
        ≤ (1 / (2 * (A * σ + γ * β))) * (C * ‖h‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hqsq hcoeff
      _ = M * ‖h‖ ^ 2 := by simp only [M]; ring
  have hMlt : M * ‖h‖ ≤ c := by
    calc M * ‖h‖ ≤ (M + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (lt_add_one M).le (norm_nonneg h)
      _ ≤ (M + 1) * (c / (M + 1)) := mul_le_mul_of_nonneg_left hh.le (by positivity)
      _ = c := mul_div_cancel₀ c (by positivity)
  rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc proxConj D g Ψ A γ (s + h) - proxConj D g Ψ A γ s - ⟪xHat, h⟫_ℝ
      ≤ M * ‖h‖ ^ 2 := by linarith
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hMlt (norm_nonneg h)

/-- Exact gradient identity $\nabla \varphi(s) = \hat{x}$ (`HasGradientAt`) on a real Hilbert space
whenever every subproblem admits a minimizer on `D`, $\hat{x} \in D$ minimizes
`proxObjective g Ψ A γ (-s)` on `D`, and `q` is bounded by `C * ‖·‖`. -/
theorem hasGradientAt_proxConj [CompleteSpace E] {D : Set E} {p q g Ψ : E → ℝ}
    {A γ σ β C : ℝ} (hd : TauCeti.IsDualNormPair p q) (hq_le : ∀ v, q v ≤ C * ‖v‖)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    (hex : ∀ u : E, ∃ yHat ∈ D, IsMinOn (proxObjective g Ψ A γ (-u)) D yHat)
    {s xHat : E} (hxHat : xHat ∈ D) (hmin : IsMinOn (proxObjective g Ψ A γ (-s)) D xHat) :
    HasGradientAt (proxConj D g Ψ A γ) xHat s := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_proxConj hd hq_le hA hγ hμ hg hΨ hex hxHat hmin using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- Global `(1 / (A * σ + γ * β))`-smoothness of `proxConj D g Ψ A γ` on `Set.univ` with respect to
the dual gauge `q`. -/
theorem isSmoothWrt_proxConj {D : Set E} {p q g Ψ : E → ℝ} {A γ σ β C : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hq_le : ∀ v, q v ≤ C * ‖v‖)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    (hex : ∀ u : E, ∃ yHat ∈ D, IsMinOn (proxObjective g Ψ A γ (-u)) D yHat) :
    TauCeti.IsSmoothWrt Set.univ q (1 / (A * σ + γ * β)) (proxConj D g Ψ A γ) := by
  rw [TauCeti.isSmoothWrt_def]
  refine ⟨fun s _ ↦ ?_, fun s _ s' _ ↦ ?_⟩
  · obtain ⟨xHat, hxHat, hmin⟩ := hex s
    exact (hasFDerivAt_proxConj hd hq_le hA hγ hμ hg hΨ hex hxHat hmin).differentiableAt
  · obtain ⟨xHat, hxHat, hmin⟩ := hex s
    have hdf := hasFDerivAt_proxConj hd hq_le hA hγ hμ hg hΨ hex hxHat hmin
    have hdesc := proxConj_le_add_inner_add_sq hd hA hγ hμ hg hΨ hxHat hmin (hex s')
    rw [hdf.bregmanDivergence_eq, innerSL_apply_apply]
    have hcoeff : 1 / (2 * (A * σ + γ * β)) = 1 / (A * σ + γ * β) / 2 := by
      field_simp [hμ.ne']
    rw [hcoeff] at hdesc
    linarith

/-- Continuity of the auxiliary conjugate `proxConj D g Ψ A γ` whenever every subproblem admits a
minimizer on `D` and `q` is bounded by `C * ‖·‖`. -/
theorem continuous_proxConj {D : Set E} {p q g Ψ : E → ℝ} {A γ σ β C : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hq_le : ∀ v, q v ≤ C * ‖v‖)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    (hex : ∀ u : E, ∃ yHat ∈ D, IsMinOn (proxObjective g Ψ A γ (-u)) D yHat) :
    Continuous (proxConj D g Ψ A γ) := by
  have hsm := isSmoothWrt_proxConj hd hq_le hA hγ hμ hg hΨ hex
  exact Differentiable.continuous fun s ↦ hsm.differentiableAt (mem_univ s)

/-- $(1 / \mu)$-Lipschitz bound for subproblem minimizers with respect to the dual-norm pair
`(p, q)`:
$$p(x_1 - x_2) \le \frac{1}{A \sigma + \gamma \beta} q(s_1 - s_2).$$ -/
theorem primal_norm_sub_le_inv_mul_dual_norm {D : Set E} {p q g Ψ : E → ℝ} {A γ σ β : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    {s₁ s₂ x₁ x₂ : E} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hmin₁ : IsMinOn (proxObjective g Ψ A γ (-s₁)) D x₁)
    (hmin₂ : IsMinOn (proxObjective g Ψ A γ (-s₂)) D x₂) :
    p (x₁ - x₂) ≤ (1 / (A * σ + γ * β)) * q (s₁ - s₂) := by
  have h1 := proxObjective_quadratic_growth hd.neg_left hA hγ hg hΨ hx₁ hmin₁ hx₂
  have h2 := proxObjective_quadratic_growth hd.neg_left hA hγ hg hΨ hx₂ hmin₂ hx₁
  simp only [proxObjective_def, inner_neg_left] at h1 h2
  rw [← neg_sub x₁ x₂, hd.neg_left] at h1
  have hsum : (A * σ + γ * β) * (p (x₁ - x₂)) ^ 2 ≤ ⟪x₁ - x₂, s₁ - s₂⟫_ℝ := by
    have hinner : ⟪x₁ - x₂, s₁ - s₂⟫_ℝ =
        ⟪s₁, x₁⟫_ℝ - ⟪s₁, x₂⟫_ℝ - ⟪s₂, x₁⟫_ℝ + ⟪s₂, x₂⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_comm x₁ s₁, real_inner_comm x₁ s₂, real_inner_comm x₂ s₁,
        real_inner_comm x₂ s₂]
      ring
    linarith
  have hholder := hd.inner_le (x₁ - x₂) (s₁ - s₂)
  by_cases hp0 : p (x₁ - x₂) = 0
  · rw [hp0]; exact mul_nonneg (by positivity) (hd.nonneg_right _)
  · have hp_pos : 0 < p (x₁ - x₂) := lt_of_le_of_ne (hd.nonneg_left _) (Ne.symm hp0)
    have hlin : (A * σ + γ * β) * p (x₁ - x₂) ≤ q (s₁ - s₂) := by
      nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hμ]
    exact hlin

/-- Choice of the unique minimizer $\arg\min_{x \in D} \{\langle s, x \rangle + A g(x) +
\gamma \Psi(x)\}$ when existence holds. -/
def proxArgmin (D : Set E) (g Ψ : E → ℝ) (A γ : ℝ) (s : E)
    (hex : ∃ xHat ∈ D, IsMinOn (proxObjective g Ψ A γ s) D xHat) : E :=
  hex.choose

/-- Definitional specification of `Papers.arxiv_2107_03779.proxArgmin`: membership in `D` and
minimality. -/
theorem proxArgmin_spec {D : Set E} {g Ψ : E → ℝ} {A γ : ℝ} {s : E}
    (hex : ∃ xHat ∈ D, IsMinOn (proxObjective g Ψ A γ s) D xHat) :
    proxArgmin D g Ψ A γ s hex ∈ D ∧
      IsMinOn (proxObjective g Ψ A γ s) D (proxArgmin D g Ψ A γ s hex) :=
  hex.choose_spec

/-- Membership of `proxArgmin` in the domain `D`. -/
theorem proxArgmin_mem {D : Set E} {g Ψ : E → ℝ} {A γ : ℝ} {s : E}
    (hex : ∃ xHat ∈ D, IsMinOn (proxObjective g Ψ A γ s) D xHat) :
    proxArgmin D g Ψ A γ s hex ∈ D :=
  (proxArgmin_spec hex).1

/-- Minimality of `proxArgmin` on `D`. -/
theorem proxArgmin_isMinOn {D : Set E} {g Ψ : E → ℝ} {A γ : ℝ} {s : E}
    (hex : ∃ xHat ∈ D, IsMinOn (proxObjective g Ψ A γ s) D xHat) :
    IsMinOn (proxObjective g Ψ A γ s) D (proxArgmin D g Ψ A γ s hex) :=
  (proxArgmin_spec hex).2

/-- Uniqueness characterization of `proxArgmin` under strict positive strong convexity. -/
theorem eq_proxArgmin_of_isMinOn {D : Set E} {p g Ψ : E → ℝ} {A γ σ β : ℝ}
    (heven : ∀ v, p (-v) = p v) (hp_def : ∀ v, p v = 0 → v = 0)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    {s xHat : E} (hex : ∃ y ∈ D, IsMinOn (proxObjective g Ψ A γ s) D y)
    (hxHat : xHat ∈ D) (hmin : IsMinOn (proxObjective g Ψ A γ s) D xHat) :
    xHat = proxArgmin D g Ψ A γ s hex :=
  proxObjective_minimizer_unique heven hp_def hA hγ hμ hg hΨ hxHat (proxArgmin_mem hex)
    hmin (proxArgmin_isMinOn hex)

/-- Continuity of `s ↦ proxArgmin D g Ψ A γ s (hex s)` when `p` is bounded below by `c * ‖·‖`
(`c > 0`), `q` is bounded above by `C * ‖·‖` (`C ≥ 0`), and `A * σ + γ * β > 0`. -/
theorem continuous_proxArgmin {D : Set E} {p q g Ψ : E → ℝ} {A γ σ β c C : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hc : 0 < c) (hp_ge : ∀ x, c * ‖x‖ ≤ p x)
    (hC : 0 ≤ C) (hq_le : ∀ v, q v ≤ C * ‖v‖)
    (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hμ : 0 < A * σ + γ * β)
    (hg : TauCeti.IsStronglyConvexWrt D p σ g) (hΨ : TauCeti.IsStronglyConvexWrt D p β Ψ)
    (hex : ∀ s : E, ∃ y ∈ D, IsMinOn (proxObjective g Ψ A γ s) D y) :
    Continuous (fun s ↦ proxArgmin D g Ψ A γ s (hex s)) := by
  set K : ℝ := C / (c * (A * σ + γ * β))
  have hden_pos : 0 < c * (A * σ + γ * β) := mul_pos hc hμ
  have hK_nn : 0 ≤ K := div_nonneg hC hden_pos.le
  have hlip : ∀ s₁ s₂ : E,
      ‖proxArgmin D g Ψ A γ s₁ (hex s₁) - proxArgmin D g Ψ A γ s₂ (hex s₂)‖ ≤
        K * ‖s₁ - s₂‖ := fun s₁ s₂ ↦ by
    set x₁ := proxArgmin D g Ψ A γ s₁ (hex s₁)
    set x₂ := proxArgmin D g Ψ A γ s₂ (hex s₂)
    have hmin₁ : IsMinOn (proxObjective g Ψ A γ (-(-s₁))) D x₁ := by
      simpa only [neg_neg] using proxArgmin_isMinOn (hex s₁)
    have hmin₂ : IsMinOn (proxObjective g Ψ A γ (-(-s₂))) D x₂ := by
      simpa only [neg_neg] using proxArgmin_isMinOn (hex s₂)
    have hprim := primal_norm_sub_le_inv_mul_dual_norm (s₁ := -s₁) (s₂ := -s₂)
      hd hA hγ hμ hg hΨ (proxArgmin_mem (hex s₁)) (proxArgmin_mem (hex s₂)) hmin₁ hmin₂
    have hneg_sub : -s₁ - -s₂ = -(s₁ - s₂) := by abel
    rw [hneg_sub, hd.neg_right] at hprim
    have hqb : (1 / (A * σ + γ * β)) * q (s₁ - s₂) ≤
        (1 / (A * σ + γ * β)) * (C * ‖s₁ - s₂‖) :=
      mul_le_mul_of_nonneg_left (hq_le (s₁ - s₂)) (by positivity)
    have hcb : c * ‖x₁ - x₂‖ ≤ (1 / (A * σ + γ * β)) * (C * ‖s₁ - s₂‖) :=
      (hp_ge (x₁ - x₂)).trans (hprim.trans hqb)
    calc ‖x₁ - x₂‖ = c⁻¹ * (c * ‖x₁ - x₂‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ((1 / (A * σ + γ * β)) * (C * ‖s₁ - s₂‖)) :=
          mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr hc.le)
      _ = K * ‖s₁ - s₂‖ := by simp only [K]; field_simp [hc.ne', hμ.ne']
  exact Metric.continuous_iff.mpr fun s ε hε ↦
    ⟨ε / (K + 1), div_pos hε (by positivity), fun s' hs' ↦ by
      rw [dist_eq_norm] at hs' ⊢
      have h1 : K * ‖s' - s‖ ≤ (K + 1) * ‖s' - s‖ :=
        mul_le_mul_of_nonneg_right (lt_add_one K).le (norm_nonneg _)
      have h2 : (K + 1) * ‖s' - s‖ < (K + 1) * (ε / (K + 1)) :=
        mul_lt_mul_of_pos_left hs' (by positivity)
      rw [mul_div_cancel₀ ε (by positivity)] at h2
      exact ((hlip s' s).trans h1).trans_lt h2⟩

end ProxConjugate

/-! ### 4. Deterministic RQM iterate recursion and convex-combination identity -/

section IterateRecursion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex-combination iterate sequence generated from an initial point `x₀`, a forecast sequence
`xPlus`, and step weights `a`:
$$x_0 = x_0, \qquad x_{k+1} = \frac{A_k}{A_{k+1}} x_k + \frac{a_{k+1}}{A_{k+1}} x^+_k.$$ -/
def primalAvg (a : ℕ → ℝ) (x₀ : E) (xPlus : ℕ → E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      (cumWeight a k / cumWeight a (k + 1)) • primalAvg a x₀ xPlus k +
        (a (k + 1) / cumWeight a (k + 1)) • xPlus k

/-- Definitional unfolding of `Papers.arxiv_2107_03779.primalAvg` at `0`. -/
@[simp, grind =]
theorem primalAvg_zero (a : ℕ → ℝ) (x₀ : E) (xPlus : ℕ → E) :
    primalAvg a x₀ xPlus 0 = x₀ := rfl

/-- Definitional unfolding of `Papers.arxiv_2107_03779.primalAvg` at `k + 1`. -/
@[simp, grind =]
theorem primalAvg_succ (a : ℕ → ℝ) (x₀ : E) (xPlus : ℕ → E) (k : ℕ) :
    primalAvg a x₀ xPlus (k + 1) =
      (cumWeight a k / cumWeight a (k + 1)) • primalAvg a x₀ xPlus k +
        (a (k + 1) / cumWeight a (k + 1)) • xPlus k := rfl

/-- Scaled recursion identity $A_{k+1} x_{k+1} = A_k x_k + a_{k+1} x^+_k$ for positive step
weights $a$. -/
theorem cumWeight_smul_primalAvg_succ {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (x₀ : E) (xPlus : ℕ → E)
    (k : ℕ) :
    cumWeight a (k + 1) • primalAvg a x₀ xPlus (k + 1) =
      cumWeight a k • primalAvg a x₀ xPlus k + a (k + 1) • xPlus k := by
  have hpos : cumWeight a (k + 1) ≠ 0 := (cumWeight_pos ha (k + 1)).ne'
  rw [primalAvg_succ, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ hpos, mul_div_cancel₀ _ hpos]

/-- Linear-combination difference identity around a reference point $x_*$:
$$a_{k+1} (x_{k+1} - x_*) + A_k (x_{k+1} - x_k) = a_{k+1} (x^+_k - x_*).$$ -/
theorem primalAvg_sub_linear_comb {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (x₀ : E) (xPlus : ℕ → E)
    (xStar : E) (k : ℕ) :
    a (k + 1) • (primalAvg a x₀ xPlus (k + 1) - xStar) +
        cumWeight a k • (primalAvg a x₀ xPlus (k + 1) - primalAvg a x₀ xPlus k) =
      a (k + 1) • (xPlus k - xStar) := by
  have hsc := cumWeight_smul_primalAvg_succ ha x₀ xPlus k
  have hAk : cumWeight a (k + 1) = cumWeight a k + a (k + 1) := cumWeight_succ a k
  have h1 : a (k + 1) • primalAvg a x₀ xPlus (k + 1) +
      cumWeight a k • primalAvg a x₀ xPlus (k + 1) =
      cumWeight a (k + 1) • primalAvg a x₀ xPlus (k + 1) := by
    rw [← add_smul, add_comm, ← hAk]
  calc a (k + 1) • (primalAvg a x₀ xPlus (k + 1) - xStar) +
          cumWeight a k • (primalAvg a x₀ xPlus (k + 1) - primalAvg a x₀ xPlus k)
      = (a (k + 1) • primalAvg a x₀ xPlus (k + 1) +
          cumWeight a k • primalAvg a x₀ xPlus (k + 1)) -
          cumWeight a k • primalAvg a x₀ xPlus k - a (k + 1) • xStar := by
        simp only [smul_sub]; abel
    _ = cumWeight a (k + 1) • primalAvg a x₀ xPlus (k + 1) -
          cumWeight a k • primalAvg a x₀ xPlus k - a (k + 1) • xStar := by rw [h1]
    _ = a (k + 1) • xPlus k - a (k + 1) • xStar := by rw [hsc]; abel
    _ = a (k + 1) • (xPlus k - xStar) := (smul_sub _ _ _).symm

/-- Every primal-average iterate belongs to the convex domain `D` whenever `x₀ ∈ D`, all step
weights `a k` are positive, and all forecasts `xPlus k ∈ D`. -/
theorem primalAvg_mem {D : Set E} (hD : Convex ℝ D) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x₀ : E} (hx₀ : x₀ ∈ D) {xPlus : ℕ → E} (hxPlus : ∀ k, xPlus k ∈ D) (k : ℕ) :
    primalAvg a x₀ xPlus k ∈ D := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [primalAvg_succ]
    have hpos : 0 < cumWeight a (k + 1) := cumWeight_pos ha (k + 1)
    refine hD ih (hxPlus k) (div_nonneg (cumWeight_pos ha k).le hpos.le)
      (div_nonneg (ha (k + 1)).le hpos.le) ?_
    rw [← add_div, ← cumWeight_succ, div_self hpos.ne']

/-- Explicit convex-combination representation of `primalAvg` for positive step weights:
$$x_k = \frac{1}{A_k} \left( a_0 x_0 + \sum_{\ell=1}^{k} a_\ell x^+_{\ell-1} \right).$$ -/
theorem primalAvg_eq_convex_comb {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (x₀ : E) (xPlus : ℕ → E)
    (k : ℕ) :
    primalAvg a x₀ xPlus k =
      (cumWeight a k)⁻¹ •
        (a 0 • x₀ + ∑ l ∈ Finset.Icc 1 k, a l • xPlus (l - 1)) := by
  suffices h : cumWeight a k • primalAvg a x₀ xPlus k =
      a 0 • x₀ + ∑ l ∈ Finset.Icc 1 k, a l • xPlus (l - 1) by
    rw [← h, inv_smul_smul₀ (cumWeight_pos ha k).ne']
  induction k with
  | zero => simp [cumWeight_zero]
  | succ k ih =>
    rw [cumWeight_smul_primalAvg_succ ha x₀ xPlus k, ih,
      show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    abel

/-- Convexity inequality for a convex function `g` on `D` along `primalAvg`:
$$A_{k+1} g(x_{k+1}) \le A_k g(x_k) + a_{k+1} g(x^+_k).$$ -/
theorem cumWeight_mul_le_of_convexOn {D : Set E} {g : E → ℝ} (hg : ConvexOn ℝ D g)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) {x₀ : E} (hx₀ : x₀ ∈ D) {xPlus : ℕ → E}
    (hxPlus : ∀ k, xPlus k ∈ D) (k : ℕ) :
    cumWeight a (k + 1) * g (primalAvg a x₀ xPlus (k + 1)) ≤
      cumWeight a k * g (primalAvg a x₀ xPlus k) + a (k + 1) * g (xPlus k) := by
  have hpos : 0 < cumWeight a (k + 1) := cumWeight_pos ha (k + 1)
  have hxk : primalAvg a x₀ xPlus k ∈ D := primalAvg_mem hg.1 ha hx₀ hxPlus k
  have hconv := hg.2 hxk (hxPlus k) (div_nonneg (cumWeight_pos ha k).le hpos.le)
    (div_nonneg (ha (k + 1)).le hpos.le) (by rw [← add_div, ← cumWeight_succ, div_self hpos.ne'])
  rw [← primalAvg_succ] at hconv
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hpos.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hpos.ne',
    mul_div_cancel₀ _ hpos.ne'] at hmul
  exact hmul

/-- Trajectory of the regularized quasi-monotone recursion on a single sample path `ξ : ℕ → Ξ`,
recording the primal iterates `x`, forecast points `xPlus`, and cumulative subgradient estimates
`s` generated from an oracle `w`. -/
@[ext]
structure Trajectory (D : Set E) (g Ψ : E → ℝ) (a γ : ℕ → ℝ) {Ξ : Type*}
    (w : E → Ξ → E) (ξ : ℕ → Ξ) where
  /-- Primal iterates `x_k` (`k ≥ 0`). -/
  x : ℕ → E
  /-- Forecast points `x^+_k` (`k ≥ 0`). -/
  xPlus : ℕ → E
  /-- Cumulative weighted subgradient estimates `s_k` (`k ≥ 0`). -/
  s : ℕ → E
  /-- Initial primal iterate `x 0` lies in the domain `D`. -/
  x_zero_mem : x 0 ∈ D
  /-- Initial primal iterate `x 0` minimizes `A_0 g + γ_0 Ψ` over `D`. -/
  x_zero_isMinOn : IsMinOn (proxObjective g Ψ (cumWeight a 0) (γ 0) 0) D (x 0)
  /-- Initial cumulative subgradient estimate `s 0 = a 0 • w (x 0) (ξ 0)`. -/
  s_zero : s 0 = a 0 • w (x 0) (ξ 0)
  /-- Cumulative subgradient update `s (k + 1) = s k + a (k + 1) • w (x (k + 1)) (ξ (k + 1))`. -/
  s_succ : ∀ k, s (k + 1) = s k + a (k + 1) • w (x (k + 1)) (ξ (k + 1))
  /-- Forecast point `xPlus k` lies in `D` at every iteration `k`. -/
  xPlus_mem : ∀ k, xPlus k ∈ D
  /-- Forecast point `xPlus k` minimizes `proxObjective g Ψ A_{k+1} γ_{k+1} (s k)` over `D`. -/
  xPlus_isMinOn : ∀ k, IsMinOn (proxObjective g Ψ (cumWeight a (k + 1)) (γ (k + 1)) (s k)) D
    (xPlus k)
  /-- Primal convex-combination update
  `x (k + 1) = (A_k / A_{k+1}) • x k + (a_{k+1} / A_{k+1}) • xPlus k`. -/
  x_succ : ∀ k, x (k + 1) =
    (cumWeight a k / cumWeight a (k + 1)) • x k +
      (a (k + 1) / cumWeight a (k + 1)) • xPlus k

/-- Recursive triple `(x_k, x^+_k, s_k)` advancing a trajectory from iteration `k` to `k + 1`. -/
def trajectoryStep {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    (w : E → Ξ → E) (ξ : ℕ → Ξ)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y) :
    ℕ → E × E × E
  | 0 =>
      let x0 := proxArgmin D g Ψ (cumWeight a 0) (γ 0) 0 (hex 0 0)
      let s0 := a 0 • w x0 (ξ 0)
      let xp0 := proxArgmin D g Ψ (cumWeight a 1) (γ 1) s0 (hex 1 s0)
      (x0, xp0, s0)
  | k + 1 =>
      let prev := trajectoryStep w ξ hex k
      let xNext := (cumWeight a k / cumWeight a (k + 1)) • prev.1 +
        (a (k + 1) / cumWeight a (k + 1)) • prev.2.1
      let sNext := prev.2.2 + a (k + 1) • w xNext (ξ (k + 1))
      let xpNext := proxArgmin D g Ψ (cumWeight a (k + 2)) (γ (k + 2)) sNext (hex (k + 2) sNext)
      (xNext, xpNext, sNext)

/-- Canonical recursive construction of a `Trajectory` whenever every auxiliary subproblem admits a
minimizer on `D`. -/
def mkTrajectory {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    (w : E → Ξ → E) (ξ : ℕ → Ξ)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y) :
    Trajectory D g Ψ a γ w ξ where
  x := fun k ↦ (trajectoryStep w ξ hex k).1
  xPlus := fun k ↦ (trajectoryStep w ξ hex k).2.1
  s := fun k ↦ (trajectoryStep w ξ hex k).2.2
  x_zero_mem := proxArgmin_mem (hex 0 0)
  x_zero_isMinOn := proxArgmin_isMinOn (hex 0 0)
  s_zero := rfl
  s_succ := fun _ ↦ rfl
  xPlus_mem := fun k ↦ by
    cases k with
    | zero => exact proxArgmin_mem (hex 1 _)
    | succ k => exact proxArgmin_mem (hex (k + 2) _)
  xPlus_isMinOn := fun k ↦ by
    cases k with
    | zero => exact proxArgmin_isMinOn (hex 1 _)
    | succ k => exact proxArgmin_isMinOn (hex (k + 2) _)
  x_succ := fun _ ↦ rfl

/-- Initial primal iterate of `mkTrajectory` at step `0`. -/
@[simp, grind =]
theorem mkTrajectory_x_zero {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    (w : E → Ξ → E) (ξ : ℕ → Ξ)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y) :
    (mkTrajectory w ξ hex).x 0 = proxArgmin D g Ψ (cumWeight a 0) (γ 0) 0 (hex 0 0) := rfl

/-- Initial cumulative subgradient estimate of `mkTrajectory` at step `0`. -/
@[simp, grind =]
theorem mkTrajectory_s_zero {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    (w : E → Ξ → E) (ξ : ℕ → Ξ)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y) :
    (mkTrajectory w ξ hex).s 0 = a 0 • w ((mkTrajectory w ξ hex).x 0) (ξ 0) := rfl

/-- Primal iterate recursion of `mkTrajectory` at step `k + 1`. -/
@[simp, grind =]
theorem mkTrajectory_x_succ {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    (w : E → Ξ → E) (ξ : ℕ → Ξ)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y) (k : ℕ) :
    (mkTrajectory w ξ hex).x (k + 1) =
      (cumWeight a k / cumWeight a (k + 1)) • (mkTrajectory w ξ hex).x k +
        (a (k + 1) / cumWeight a (k + 1)) • (mkTrajectory w ξ hex).xPlus k := rfl

/-- Cumulative subgradient recursion of `mkTrajectory` at step `k + 1`. -/
@[simp, grind =]
theorem mkTrajectory_s_succ {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    (w : E → Ξ → E) (ξ : ℕ → Ξ)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y) (k : ℕ) :
    (mkTrajectory w ξ hex).s (k + 1) =
      (mkTrajectory w ξ hex).s k + a (k + 1) • w ((mkTrajectory w ξ hex).x (k + 1)) (ξ (k + 1)) :=
  rfl

/-- Forecast iterate formula of `mkTrajectory` at step `k` in terms of `proxArgmin`. -/
@[simp, grind =]
theorem mkTrajectory_xPlus {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    (w : E → Ξ → E) (ξ : ℕ → Ξ)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y) (k : ℕ) :
    (mkTrajectory w ξ hex).xPlus k =
      proxArgmin D g Ψ (cumWeight a (k + 1)) (γ (k + 1)) ((mkTrajectory w ξ hex).s k)
        (hex (k + 1) ((mkTrajectory w ξ hex).s k)) := by
  cases k <;> rfl

/-- The primal iterate sequence of any `Trajectory` coincides with `primalAvg a (T.x 0) T.xPlus`. -/
theorem Trajectory.x_eq_primalAvg {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    {w : E → Ξ → E} {ξ : ℕ → Ξ} (T : Trajectory D g Ψ a γ w ξ) (k : ℕ) :
    T.x k = primalAvg a (T.x 0) T.xPlus k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [T.x_succ k, ih, primalAvg_succ]

/-- Every primal iterate of a `Trajectory` stays in the convex domain `D` when all step weights are
positive. -/
theorem Trajectory.x_mem {D : Set E} (hD : Convex ℝ D) {g Ψ : E → ℝ} {a γ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) {Ξ : Type*} {w : E → Ξ → E} {ξ : ℕ → Ξ}
    (T : Trajectory D g Ψ a γ w ξ) (k : ℕ) : T.x k ∈ D := by
  rw [T.x_eq_primalAvg]
  exact primalAvg_mem hD ha T.x_zero_mem T.xPlus_mem k

/-- Explicit convex-combination identity for the primal iterates of any `Trajectory` with positive
step weights. -/
theorem Trajectory.x_eq_convex_comb {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) {Ξ : Type*} {w : E → Ξ → E} {ξ : ℕ → Ξ}
    (T : Trajectory D g Ψ a γ w ξ) (k : ℕ) :
    T.x k = (cumWeight a k)⁻¹ •
      (a 0 • T.x 0 + ∑ l ∈ Finset.Icc 1 k, a l • T.xPlus (l - 1)) := by
  rw [T.x_eq_primalAvg]
  exact primalAvg_eq_convex_comb ha (T.x 0) T.xPlus k

/-- Cumulative subgradient sum identity $s_k = \sum_{\ell=0}^k a_\ell w(x_\ell, \xi_\ell)$. -/
theorem Trajectory.s_eq_sum {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} {Ξ : Type*}
    {w : E → Ξ → E} {ξ : ℕ → Ξ} (T : Trajectory D g Ψ a γ w ξ) (k : ℕ) :
    T.s k = ∑ l ∈ Finset.range (k + 1), a l • w (T.x l) (ξ l) := by
  induction k with
  | zero => simp [T.s_zero]
  | succ k ih => rw [T.s_succ, ih, ← Finset.sum_range_succ]

end IterateRecursion

end Papers.arxiv_2107_03779
