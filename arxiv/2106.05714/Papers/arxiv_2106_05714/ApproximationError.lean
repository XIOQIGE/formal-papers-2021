module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Heidari, Maryam Mohammadi, Stefano
   De Marchi, "A shape preserving quasi-interpolation operator based on a new transcendental
   RBF", arXiv:2106.05714 (v1), https://arxiv.org/abs/2106.05714. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2106_05714.ShapePreservation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Approximation Accuracy and Numerical Benchmark Suite for RTH Quasi-Interpolation

This module formalizes the scattered and uniform mesh step sizes, the sharp piecewise-linear error
estimate, the telescoping modulus-residual bound, counterexamples to uncoupled-$c$ and
truncated-step quadratic error claims, the sharp two-parameter $O(h^2 + c^2)$ and coupled
$c = O(h) \Rightarrow O(h^2)$ uniform convergence theorems in both pointwise and
$C([a, b], \mathbb{R})$ supremum-norm forms, and all six numerical benchmark functions from Sections
3 and 4 of Heidari, Mohammadi, and De Marchi (`arXiv:2106.05714v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_05714.meshStep`, `Papers.arxiv_2106_05714.truncMeshStep`,
  `Papers.arxiv_2106_05714.uniformNodes`, `Papers.arxiv_2106_05714.restrictIccContinuousMap`,
  `Papers.arxiv_2106_05714.contDiff_rthQuasiInterp`.
* `Papers.arxiv_2106_05714.abs_sub_absQuasiInterp_le`,
  `Papers.arxiv_2106_05714.sum_sub_mul_abs_rthBasis_sub_abs_le`,
  `Papers.arxiv_2106_05714.abs_rthQuasiInterp_sub_absQuasiInterp_le_c2`.
* `Papers.arxiv_2106_05714.counterexample_rthQuasiInterp_uncoupled_c`,
  `Papers.arxiv_2106_05714.badFirstPanelNodes`,
  `Papers.arxiv_2106_05714.counterexample_rthQuasiInterp_truncMeshStep`.
* `Papers.arxiv_2106_05714.abs_sub_rthQuasiInterp_le_c2`,
  `Papers.arxiv_2106_05714.norm_sub_rthQuasiInterp_le_c2`,
  `Papers.arxiv_2106_05714.exists_quadratic_error_bound_of_lipschitz_deriv2`,
  `Papers.arxiv_2106_05714.exists_quadratic_error_bound_of_differentiable_lipschitz_deriv2`.
* `Papers.arxiv_2106_05714.testFun1` – `Papers.arxiv_2106_05714.testFun6`,
  `Papers.arxiv_2106_05714.exists_lipschitzOnWith_deriv2_of_contDiff`,
  `Papers.arxiv_2106_05714.quadratic_convergence_testFun1` –
  `Papers.arxiv_2106_05714.quadratic_convergence_testFun4`.

## Source correspondence

Corresponds to `TANH10.tex` (`arXiv:2106.05714v1`):
* Mesh step size `\label{points}` (Section 1 line 158; Section 2.2 line 548): `meshStep`,
  `truncMeshStep`, `uniformNodes`.
* Section 3, Theorem 3.1 (lines 665–704): `abs_sub_absQuasiInterp_le`,
  `sum_sub_mul_abs_rthBasis_sub_abs_le`, `counterexample_rthQuasiInterp_uncoupled_c`,
  `counterexample_rthQuasiInterp_truncMeshStep`, `abs_sub_rthQuasiInterp_le_c2`,
  `norm_sub_rthQuasiInterp_le_c2`, `exists_quadratic_error_bound_of_lipschitz_deriv2`,
  `exists_quadratic_error_bound_of_differentiable_lipschitz_deriv2`.
* Section 4, Test problems 1–6 (lines 706–1056): `testFun1`–`testFun6`,
  `testFun1_eq_tanh_div_two`, `contDiff_testFun1`–`contDiff_testFun4`, `testFun5_of_mem_Icc`,
  `continuousOn_testFun5_Icc`, `not_continuousAt_testFun5`, `tendsto_testFun6_nhdsLT_zero`,
  `tendsto_testFun6_nhdsGT_zero`, `not_continuousAt_testFun6_zero`,
  `quadratic_convergence_testFun1`–`quadratic_convergence_testFun4`.

## Formalization Notes

* Statement discrepancies in `arXiv:2106.05714v1`, Section 2.2 line 548 and
  Section 3 lines 667–704 (Theorem 3.1):
  1. Theorem 3.1 states $\|f - \mathcal{L}_{RTH} f\|_\infty \le k h^2$ with $k$ independent of
     both $h$ and $c$, without coupling the shape parameter $c > 0$ to the step size $h$. In line
     697 of the proof, $|\phi_j(x)|$ is bounded by $|x - x_j|$ (which leaves an uncancelled $O(1)$
     sum over $|x - x_j| > h$ in lines 700–701). In fact, for $f(y) = y^2$ on $[0, 1]$ with fixed
     $c = 1$ on uniform nodes $x_j = j / n$, the error $|f(0) - (\mathcal{L}_{RTH} f)(0)|$ is at
     least $\Omega(1 / n)$ and cannot be bounded by $k h^2 = k / n^2$ for any constant $k$
     (`counterexample_rthQuasiInterp_uncoupled_c`).
  2. Display `\label{points}` (line 548, and line 158) writes
     $h := \max_{2 \le j \le n} (x_j - x_{j-1})$, omitting the first panel width $x_1 - x_0$. If
     $x_0 = 0$, $x_1 = 1$, and $x_j = 1 + (j - 1) / (n - 1)$ for $2 \le j \le n$ on $[0, 2]$, then
     $\max_{2 \le j \le n} (x_j - x_{j-1}) = 1 / (n - 1) \to 0$, yet even with coupled shape
     parameter $c_n = 1 / (n - 1)$, $|f(1 / 2) - (\mathcal{L}_{RTH} f)(1 / 2)|$ stays bounded away
     from $0$ for $f(y) = y^2$ (`counterexample_rthQuasiInterp_truncMeshStep`).
  3. With the full mesh step `meshStep x` $= \max_{1 \le j \le n} (x_j - x_{j-1})$, the operator
     satisfies the sharp two-parameter uniform bound
     $\|f - \mathcal{L}_{RTH} f\|_\infty \le M (\frac{9}{8} h^2 + 9 c^2)$ whenever $|f''| \le M$ on
     $[x_0, x_n]$ (`abs_sub_rthQuasiInterp_le_c2`, `norm_sub_rthQuasiInterp_le_c2`), and achieves
     uniform $O(h^2)$ convergence $\|f - \mathcal{L}_{RTH} f\|_\infty \le k h^2$ with $k > 0$
     independent of $n$, $x$, $h$, and $c$ across the entire regime $0 < c \le \mu h$ (matching
     the numerical experiments $c \in \{2h, h, 0.5h, 0.2h, 0.1h\}$ in Section 4)
     (`exists_quadratic_error_bound_of_lipschitz_deriv2`).
-/

public section

open Filter Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2106_05714

/-! ### 1. Mesh Step Sizes, Uniform Grids, Smoothness, and `C([a, b], ℝ)` Restriction -/

/-- Full maximum mesh step size $h = \max_{0 \le j < n} (x_{j+1} - x_j)$ of a node tuple
$x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$, equal to $0$ when $n = 0$. -/
noncomputable def meshStep {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  if hn : 1 ≤ n then
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ x j.succ - x j.castSucc)
  else 0

/-- Definitional formula for `meshStep`. -/
theorem meshStep_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    meshStep x =
      if hn : 1 ≤ n then
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ x j.succ - x j.castSucc)
      else 0 := by rfl

/-- Vanishing of `meshStep` on a single-node tuple ($n = 0$). -/
@[simp, grind =]
theorem meshStep_zero (x : Fin 1 → ℝ) : meshStep x = 0 := by
  rw [meshStep_def]; simp

/-- Explicit `Finset.sup'` formula for `meshStep` when $n \ge 1$. -/
theorem meshStep_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) :
    meshStep x =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ x j.succ - x j.castSucc) := by
  rw [meshStep_def, dite_eq_left hn]

/-- Every adjacent panel width $x_{j+1} - x_j$ is bounded above by `meshStep x`. -/
theorem sub_le_meshStep {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin n) :
    x j.succ - x j.castSucc ≤ meshStep x := by
  have hn : 1 ≤ n := Nat.one_le_of_lt j.isLt
  rw [meshStep_of_one_le hn]
  exact Finset.le_sup' (fun k : Fin n ↦ x k.succ - x k.castSucc) (Finset.mem_univ j)

/-- Strict positivity of `meshStep x` for $n \ge 1$ and strictly increasing nodes `x`. -/
theorem meshStep_pos {n : ℕ} (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    0 < meshStep x := by
  let j₀ : Fin n := ⟨0, hn⟩
  exact (sub_pos.mpr (hx j₀.castSucc_lt_succ)).trans_le (sub_le_meshStep x j₀)

/-- Nonnegativity of `meshStep x` for any monotone node tuple `x`. -/
theorem meshStep_nonneg {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x) :
    0 ≤ meshStep x := by
  by_cases hn : 1 ≤ n
  · let j₀ : Fin n := ⟨0, hn⟩
    exact (sub_nonneg.mpr (hx j₀.castSucc_lt_succ.le)).trans (sub_le_meshStep x j₀)
  · rw [meshStep_def, dite_eq_right hn]

/-- Truncated maximum step size $\max_{2 \le j \le n} (x_j - x_{j-1})$ omitting the first panel
$x_1 - x_0$, equal to $0$ when $n < 2$. -/
noncomputable def truncMeshStep {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  if hn : 2 ≤ n then
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin (n - 1) ↦ x ⟨(j : ℕ) + 2, by omega⟩ - x ⟨(j : ℕ) + 1, by omega⟩)
  else 0

/-- Definitional formula for `truncMeshStep`. -/
theorem truncMeshStep_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    truncMeshStep x =
      if hn : 2 ≤ n then
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j : Fin (n - 1) ↦ x ⟨(j : ℕ) + 2, by omega⟩ - x ⟨(j : ℕ) + 1, by omega⟩)
      else 0 := by rfl

/-- Vanishing of `truncMeshStep` on a single-node tuple ($n = 0$). -/
@[simp, grind =]
theorem truncMeshStep_zero (x : Fin 1 → ℝ) : truncMeshStep x = 0 := by
  rw [truncMeshStep_def]; simp

/-- Vanishing of `truncMeshStep` on a two-node tuple ($n = 1$). -/
@[simp, grind =]
theorem truncMeshStep_one (x : Fin 2 → ℝ) : truncMeshStep x = 0 := by
  rw [truncMeshStep_def]; simp

/-- Dominance `truncMeshStep x ≤ meshStep x` for every monotone node tuple `x`. -/
theorem truncMeshStep_le_meshStep {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x) :
    truncMeshStep x ≤ meshStep x := by
  rw [truncMeshStep_def]
  split_ifs with hn
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    let k : Fin n := ⟨(j : ℕ) + 1, by omega⟩
    have hk_succ : x k.succ = x ⟨(j : ℕ) + 2, by omega⟩ := rfl
    have hk_cast : x k.castSucc = x ⟨(j : ℕ) + 1, by omega⟩ := rfl
    rw [← hk_succ, ← hk_cast]
    exact sub_le_meshStep x k
  · exact meshStep_nonneg hx

/-- Equidistant node tuple $x_j = a + j (b - a) / n$ on $[a, b]$ with $n + 1$ points. -/
noncomputable def uniformNodes (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  a + (j : ℝ) * ((b - a) / (n : ℝ))

/-- Definitional formula for `uniformNodes`. -/
theorem uniformNodes_def (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    uniformNodes a b n j = a + (j : ℝ) * ((b - a) / (n : ℝ)) := by rfl

/-- Left endpoint value `uniformNodes a b n 0 = a`. -/
@[simp, grind =]
theorem uniformNodes_zero (a b : ℝ) (n : ℕ) : uniformNodes a b n 0 = a := by
  simp [uniformNodes_def]

/-- Right endpoint value `uniformNodes a b n (Fin.last n) = b` for $n \ge 1$. -/
theorem uniformNodes_last (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    uniformNodes a b n (Fin.last n) = b := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uniformNodes_def, Fin.val_last, mul_div_cancel₀ _ hn_ne]
  ring

/-- Constant panel width `uniformNodes a b n j.succ - uniformNodes a b n j.castSucc = (b - a) / n`
for every $j \in \mathrm{Fin}\,n$. -/
theorem uniformNodes_sub_castSucc (a b : ℝ) (n : ℕ) (j : Fin n) :
    uniformNodes a b n j.succ - uniformNodes a b n j.castSucc = (b - a) / (n : ℝ) := by
  rw [uniformNodes_def, uniformNodes_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Strict monotonicity of `uniformNodes a b n` when $a < b$ and $n \ge 1$. -/
theorem strictMono_uniformNodes {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (uniformNodes a b n) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ sub_pos.mp ?_
  rw [uniformNodes_sub_castSucc]
  exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))

/-- Exact mesh step size `meshStep (uniformNodes a b n) = (b - a) / n` for $n \ge 1$. -/
theorem meshStep_uniformNodes (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    meshStep (uniformNodes a b n) = (b - a) / (n : ℝ) := by
  rw [meshStep_of_one_le hn]
  simp_rw [uniformNodes_sub_castSucc]
  exact Finset.sup'_const _ _

/-- Global $C^\infty$ smoothness of `rthQuasiInterp c x f` on $\mathbb{R}$ for every nonzero shape
parameter $c \ne 0$, every node count $n \in \mathbb{N}$, and every function $f : \mathbb{R} \to
\mathbb{R}$. -/
theorem contDiff_rthQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) : ContDiff ℝ ⊤ (rthQuasiInterp c x f) := by
  cases n with
  | zero =>
    have hfn : rthQuasiInterp c x f = fun _ ↦ f (x 0) := funext (rthQuasiInterp_zero c x f)
    rw [hfn]
    exact contDiff_const
  | succ m =>
    have hfn : rthQuasiInterp c x f = wuSchabackQuasiInterp (rthApprox c) x f :=
      funext (rthQuasiInterp_def c x f)
    rw [hfn]
    exact contDiff_wuSchabackQuasiInterp (contDiff_rthApprox hc) (Nat.succ_pos m) x f

/-- Restriction of a scalar function $g : \mathbb{R} \to \mathbb{R}$ satisfying `ContinuousOn g
(Set.Icc a b)` to a bundled element of the Banach space $C([a, b], \mathbb{R})$. -/
def restrictIccContinuousMap (a b : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    C(Icc a b, ℝ) :=
  ⟨fun t ↦ g t.1, hg.comp_continuous continuous_subtype_val fun t ↦ t.2⟩

/-- Definitional formula for `restrictIccContinuousMap`. -/
theorem restrictIccContinuousMap_def (a b : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    restrictIccContinuousMap a b hg =
      ⟨fun t ↦ g t.1, hg.comp_continuous continuous_subtype_val fun t ↦ t.2⟩ := by rfl

/-- Evaluation of `restrictIccContinuousMap` at a point $t \in [a, b]$. -/
@[simp, grind =]
theorem restrictIccContinuousMap_apply (a b : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (t : Icc a b) : restrictIccContinuousMap a b hg t = g t.1 := by rfl

private lemma norm_restrictIccContinuousMap_sub_le (a b : ℝ) {C : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc a b, |f t - g t| ≤ C) :
    ‖restrictIccContinuousMap a b hf - restrictIccContinuousMap a b hg‖ ≤ C := by
  rw [ContinuousMap.norm_le _ hC]
  intro t
  simpa only [ContinuousMap.sub_apply, restrictIccContinuousMap_apply, Real.norm_eq_abs] using
    h t.1 t.2

/-! ### 2. Sharp Piecewise-Linear Secant Error and Telescoping RTH Residual Bounds -/

private lemma abs_sub_secant_le_eighth_mul_sq {a b M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hM : ∀ s ∈ Icc a b, |deriv (deriv f) s| ≤ M)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |f t - (f a + (b - a)⁻¹ * (t - a) * (f b - f a))| ≤ (1 / 8 : ℝ) * M * (b - a) ^ 2 := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le))
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp only [sub_self, mul_zero, zero_mul, add_zero, abs_zero]
    positivity
  · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · have hval : f b - (f a + (b - a)⁻¹ * (b - a) * (f b - f a)) = 0 := by
        rw [inv_mul_cancel₀ hba_ne]; ring
      rw [htb_eq, hval, abs_zero]
      positivity
    · have hf_diff : ∀ s ∈ Ioo a b, HasDerivAt f (deriv f s) s := fun s hs ↦
        ((hf.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
      have hdf_diff : ∀ s ∈ Ioo a b, HasDerivAt (deriv f) (deriv (deriv f) s) s := fun s hs ↦ by
        have hca : ContDiffAt ℝ 2 f s := hf.contDiffAt (Icc_mem_nhds hs.1 hs.2)
        exact ((hca.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
      let slope_ab : ℝ := (b - a)⁻¹ * (f b - f a)
      let e : ℝ → ℝ := fun s ↦ f s - (f a + slope_ab * (s - a))
      let w : ℝ := (t - a) * (t - b)
      have hw_ne : w ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hat.ne') (sub_ne_zero.mpr htb.ne)
      let c₀ : ℝ := e t / w
      let g : ℝ → ℝ := fun s ↦ e s - c₀ * ((s - a) * (s - b))
      let g' : ℝ → ℝ := fun s ↦ deriv f s - slope_ab - c₀ * (2 * s - a - b)
      have hg_cont : ContinuousOn g (Icc a b) := by
        dsimp [g, e]
        exact (hf.continuousOn.sub (continuousOn_const.add
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).sub
          (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
            (continuousOn_id.sub continuousOn_const)))
      have hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s := fun s hs ↦ by
        have hlin : HasDerivAt (fun u ↦ f a + slope_ab * (u - a)) slope_ab s := by
          simpa using (((hasDerivAt_id' s).sub_const a).const_mul slope_ab).const_add (f a)
        have hquad : HasDerivAt (fun u ↦ c₀ * ((u - a) * (u - b)))
            (c₀ * (2 * s - a - b)) s := by
          refine ((((hasDerivAt_id' s).sub_const a).fun_mul
            ((hasDerivAt_id' s).sub_const b)).const_mul c₀).congr_deriv ?_
          ring
        exact ((hf_diff s hs).fun_sub hlin).fun_sub hquad
      have hga : g a = 0 := by simp [g, e]
      have hgb : g b = 0 := by
        have hmul : slope_ab * (b - a) = f b - f a := by
          dsimp [slope_ab]; rw [mul_right_comm, inv_mul_cancel₀ hba_ne, one_mul]
        dsimp [g, e]; rw [hmul]; ring
      have hgt : g t = 0 := by
        dsimp [g, c₀]
        rw [div_mul_cancel₀ _ hw_ne, sub_self]
      obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_zero hat
        (hg_cont.mono (Icc_subset_Icc le_rfl htb.le)) (hga.trans hgt.symm)
        (fun s hs ↦ hg_deriv s ⟨hs.1, hs.2.trans htb⟩)
      obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_zero htb
        (hg_cont.mono (Icc_subset_Icc hat.le le_rfl)) (hgt.trans hgb.symm)
        (fun s hs ↦ hg_deriv s ⟨hat.trans hs.1, hs.2⟩)
      have hξ_lt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
      have hG_deriv : ∀ s ∈ Icc ξ₁ ξ₂, HasDerivAt g' (deriv (deriv f) s - 2 * c₀) s :=
        fun s hs ↦ by
          have hs_ab : s ∈ Ioo a b := ⟨lt_of_lt_of_le hξ₁.1 hs.1, lt_of_le_of_lt hs.2 hξ₂.2⟩
          have hlin' : HasDerivAt (fun u ↦ c₀ * (2 * u - a - b)) (2 * c₀) s := by
            refine ((((((hasDerivAt_id' s).const_mul 2).sub_const a).sub_const b)).const_mul
              c₀).congr_deriv ?_
            ring
          exact ((hdf_diff s hs_ab).sub_const slope_ab).fun_sub hlin'
      obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_zero hξ_lt
        (fun s hs ↦ (hG_deriv s hs).continuousAt.continuousWithinAt)
        (hξ₁_eq.trans hξ₂_eq.symm)
        (fun s hs ↦ hG_deriv s (Ioo_subset_Icc_self hs))
      have hη_mem : η ∈ Icc a b := ⟨(hξ₁.1.trans hη.1).le, (hη.2.trans hξ₂.2).le⟩
      have het_eq : e t = (1 / 2 : ℝ) * deriv (deriv f) η * w := by
        have hc₀_eq : deriv (deriv f) η = 2 * c₀ := sub_eq_zero.mp hη_eq
        have hew : e t = c₀ * w := (div_mul_cancel₀ (e t) hw_ne).symm
        rw [hew, hc₀_eq]; ring
      have hw_abs : |w| ≤ (b - a) ^ 2 / 4 := by
        have hpos1 : 0 < t - a := sub_pos.mpr hat
        have hpos2 : 0 < b - t := sub_pos.mpr htb
        have hw_neg : w = -((t - a) * (b - t)) := by dsimp [w]; ring
        rw [hw_neg, abs_neg, abs_of_pos (mul_pos hpos1 hpos2)]
        nlinarith [sq_nonneg ((t - a) - (b - t))]
      have hlhs : f t - (f a + (b - a)⁻¹ * (t - a) * (f b - f a)) = e t := by
        dsimp [e, slope_ab]; ring
      rw [hlhs, het_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc
        (1 / 2 : ℝ) * |deriv (deriv f) η| * |w|
          ≤ (1 / 2 : ℝ) * M * ((b - a) ^ 2 / 4) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hM η hη_mem) (by norm_num)) hw_abs
              (abs_nonneg w) (by positivity)
        _ = (1 / 8 : ℝ) * M * (b - a) ^ 2 := by ring

/-- Sharp piecewise-linear approximation bound on arbitrary strictly increasing nodes: if
$f \in C^2[x_0, x_n]$ satisfies $|f''(t)| \le M$ on $[x_0, x_n]$, then
$|f(t) - (\mathcal{L}_{\mathrm{abs}} f)(t)| \le \frac{1}{8} M h^2$ for all $t \in [x_0, x_n]$,
where $h = \mathrm{meshStep}\,x$. -/
theorem abs_sub_absQuasiInterp_le {n : ℕ} (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {M : ℝ} (hf : ContDiffOn ℝ 2 f (Icc (x 0) (x (Fin.last n))))
    (hM : ∀ t ∈ Icc (x 0) (x (Fin.last n)), |deriv (deriv f) t| ≤ M)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last n))) :
    |f t - absQuasiInterp x f t| ≤ (1 / 8 : ℝ) * M * (meshStep x) ^ 2 := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM t ht)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hsub : Order.IsStrictIntervalSubdivision x (x 0) (x (Fin.last (m + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, rfl⟩
  have ht_union : t ∈ ⋃ k : Fin (m + 1), Icc (x k.castSucc) (x k.succ) := by
    rwa [hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos m)]
  obtain ⟨k, hk⟩ := mem_iUnion.mp ht_union
  rw [absQuasiInterp_eq_polygonalInterp hx f ht,
    TauCeti.polygonalInterp_eq_secantAffineMap hx (f ∘ x) k hk,
    TauCeti.secantAffineMap_apply]
  simp only [Function.comp_apply, smul_eq_mul]
  have hIcc_sub : Icc (x k.castSucc) (x k.succ) ⊆ Icc (x 0) (x (Fin.last (m + 1))) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hpanel := abs_sub_secant_le_eighth_mul_sq (hx k.castSucc_lt_succ) (hf.mono hIcc_sub)
    (fun s hs ↦ hM s (hIcc_sub hs)) hk
  have hstep_nn : 0 ≤ x k.succ - x k.castSucc := sub_nonneg.mpr (hx k.castSucc_lt_succ).le
  have hstep_le : (x k.succ - x k.castSucc) ^ 2 ≤ (meshStep x) ^ 2 :=
    pow_le_pow_left₀ hstep_nn (sub_le_meshStep x k) 2
  exact hpanel.trans (mul_le_mul_of_nonneg_left hstep_le (by positivity))

private lemma sum_fin_sub_apply {m : ℕ} (x : Fin (m + 2) → ℝ) (ψ : ℝ → ℝ) :
    (∑ k : Fin (m + 1), (ψ (x k.succ) - ψ (x k.castSucc))) =
      ψ (x (Fin.last (m + 1))) - ψ (x 0) := by
  induction m with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcomp := ih (x ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at hcomp
    have hlhs : (∑ i : Fin (m + 1), (ψ (x i.castSucc.succ) - ψ (x i.castSucc.castSucc))) =
        ∑ i : Fin (m + 1), (ψ (x i.succ.castSucc) - ψ (x i.castSucc.castSucc)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hlhs, hcomp]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma panel_rthApprox_residual_le_telescoping {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    {a b y : ℝ} (hab : a ≤ b) (hbh : b - a ≤ h) (hy : y ∈ Icc a b) (t : ℝ) :
    (b - a) * |(|t - y| - rthApprox c (t - y))| ≤
      c * (max (t - 2 * h) (min (t + 2 * h) b) - max (t - 2 * h) (min (t + 2 * h) a)) +
        8 * c ^ 3 * (1 / (c + max 0 (t - b)) - 1 / (c + max 0 (t - a))) +
        8 * c ^ 3 * (1 / (c + max 0 (a - t)) - 1 / (c + max 0 (b - t))) := by
  have hclamp_nn :
      0 ≤ max (t - 2 * h) (min (t + 2 * h) b) - max (t - 2 * h) (min (t + 2 * h) a) :=
    sub_nonneg.mpr (max_le_max_left _ (min_le_min_left _ hab))
  have hφL_nn : 0 ≤ 1 / (c + max 0 (t - b)) - 1 / (c + max 0 (t - a)) := by
    refine sub_nonneg.mpr (one_div_le_one_div_of_le ?_ ?_)
    · exact add_pos_of_pos_of_nonneg hc (le_max_left 0 _)
    · exact add_le_add_right (max_le_max_left 0 (sub_le_sub_left hab t)) c
  have hφR_nn : 0 ≤ 1 / (c + max 0 (a - t)) - 1 / (c + max 0 (b - t)) := by
    refine sub_nonneg.mpr (one_div_le_one_div_of_le ?_ ?_)
    · exact add_pos_of_pos_of_nonneg hc (le_max_left 0 _)
    · exact add_le_add_right (max_le_max_left 0 (sub_le_sub_right hab t)) c
  have hc1_nn : 0 ≤ c * (max (t - 2 * h) (min (t + 2 * h) b) -
      max (t - 2 * h) (min (t + 2 * h) a)) := mul_nonneg hc.le hclamp_nn
  have hc2_nn : 0 ≤ 8 * c ^ 3 * (1 / (c + max 0 (t - b)) - 1 / (c + max 0 (t - a))) :=
    mul_nonneg (by positivity) hφL_nn
  have hc3_nn : 0 ≤ 8 * c ^ 3 * (1 / (c + max 0 (a - t)) - 1 / (c + max 0 (b - t))) :=
    mul_nonneg (by positivity) hφR_nn
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  by_cases hleft : b < t - h
  · have htb_pos : 0 < t - b := by linarith
    have hta_pos : 0 < t - a := by linarith
    have hty_pos : 0 < t - y := by linarith [hy.2]
    have habs_ty : |t - y| = t - y := abs_of_pos hty_pos
    have hmax_b : max 0 (t - b) = t - b := max_eq_right htb_pos.le
    have hmax_a : max 0 (t - a) = t - a := max_eq_right hta_pos.le
    have hd_b_pos : 0 < c + (t - b) := by positivity
    have hd_a_pos : 0 < c + (t - a) := by positivity
    have hd_b_le : c + (t - b) ≤ c + |t - y| := by linarith [hy.2, habs_ty]
    have hd_a_le : c + (t - a) ≤ 2 * (c + |t - y|) := by
      have hta_le : t - a ≤ 2 * (t - y) := by linarith [hy.2]
      linarith [habs_ty]
    have hprod_pos : 0 < (c + (t - b)) * (c + (t - a)) := mul_pos hd_b_pos hd_a_pos
    have hprod_le : (c + (t - b)) * (c + (t - a)) ≤ 2 * (c + |t - y|) ^ 2 := by
      calc
        (c + (t - b)) * (c + (t - a))
          ≤ (c + |t - y|) * (2 * (c + |t - y|)) :=
            mul_le_mul hd_b_le hd_a_le hd_a_pos.le (by positivity)
        _ = 2 * (c + |t - y|) ^ 2 := by ring
    have hdiff_eq : 1 / (c + max 0 (t - b)) - 1 / (c + max 0 (t - a)) =
        (b - a) / ((c + (t - b)) * (c + (t - a))) := by
      rw [hmax_b, hmax_a]
      field_simp [hd_b_pos.ne', hd_a_pos.ne']
      ring
    have htail : (b - a) * |(|t - y| - rthApprox c (t - y))| ≤
        8 * c ^ 3 * (1 / (c + max 0 (t - b)) - 1 / (c + max 0 (t - a))) := by
      calc
        (b - a) * |(|t - y| - rthApprox c (t - y))|
          ≤ (b - a) * (4 * c ^ 3 / (c + |t - y|) ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_abs_sub_rthApprox_le_cube_div_sq hc (t - y)) hba_nn
        _ = 8 * c ^ 3 * ((b - a) / (2 * (c + |t - y|) ^ 2)) := by
            rw [← div_div (b - a) 2]; ring
        _ ≤ 8 * c ^ 3 * ((b - a) / ((c + (t - b)) * (c + (t - a)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left hba_nn hprod_pos hprod_le
        _ = 8 * c ^ 3 * (1 / (c + max 0 (t - b)) - 1 / (c + max 0 (t - a))) := by
            rw [← hdiff_eq]
    linarith
  · by_cases hright : t + h < a
    · have hat_pos : 0 < a - t := by linarith
      have hbt_pos : 0 < b - t := by linarith
      have hyt_pos : 0 < y - t := by linarith [hy.1]
      have habs_ty : |t - y| = y - t := by rw [abs_sub_comm, abs_of_pos hyt_pos]
      have hmax_a : max 0 (a - t) = a - t := max_eq_right hat_pos.le
      have hmax_b : max 0 (b - t) = b - t := max_eq_right hbt_pos.le
      have hd_a_pos : 0 < c + (a - t) := by positivity
      have hd_b_pos : 0 < c + (b - t) := by positivity
      have hd_a_le : c + (a - t) ≤ c + |t - y| := by linarith [hy.1, habs_ty]
      have hd_b_le : c + (b - t) ≤ 2 * (c + |t - y|) := by
        have hbt_le : b - t ≤ 2 * (y - t) := by linarith [hy.1]
        linarith [habs_ty]
      have hprod_pos : 0 < (c + (a - t)) * (c + (b - t)) := mul_pos hd_a_pos hd_b_pos
      have hprod_le : (c + (a - t)) * (c + (b - t)) ≤ 2 * (c + |t - y|) ^ 2 := by
        calc
          (c + (a - t)) * (c + (b - t))
            ≤ (c + |t - y|) * (2 * (c + |t - y|)) :=
              mul_le_mul hd_a_le hd_b_le hd_b_pos.le (by positivity)
          _ = 2 * (c + |t - y|) ^ 2 := by ring
      have hdiff_eq : 1 / (c + max 0 (a - t)) - 1 / (c + max 0 (b - t)) =
          (b - a) / ((c + (a - t)) * (c + (b - t))) := by
        rw [hmax_a, hmax_b]
        field_simp [hd_a_pos.ne', hd_b_pos.ne']
        ring
      have htail : (b - a) * |(|t - y| - rthApprox c (t - y))| ≤
          8 * c ^ 3 * (1 / (c + max 0 (a - t)) - 1 / (c + max 0 (b - t))) := by
        calc
          (b - a) * |(|t - y| - rthApprox c (t - y))|
            ≤ (b - a) * (4 * c ^ 3 / (c + |t - y|) ^ 2) :=
              mul_le_mul_of_nonneg_left (abs_abs_sub_rthApprox_le_cube_div_sq hc (t - y)) hba_nn
          _ = 8 * c ^ 3 * ((b - a) / (2 * (c + |t - y|) ^ 2)) := by
              rw [← div_div (b - a) 2]; ring
          _ ≤ 8 * c ^ 3 * ((b - a) / ((c + (a - t)) * (c + (b - t)))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div_of_nonneg_left hba_nn hprod_pos hprod_le
          _ = 8 * c ^ 3 * (1 / (c + max 0 (a - t)) - 1 / (c + max 0 (b - t))) := by
              rw [← hdiff_eq]
      linarith
    · have hb_ge : t - h ≤ b := not_lt.mp hleft
      have ha_le : a ≤ t + h := not_lt.mp hright
      have hclamp_b : max (t - 2 * h) (min (t + 2 * h) b) = b := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hclamp_a : max (t - 2 * h) (min (t + 2 * h) a) = a := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hnear : (b - a) * |(|t - y| - rthApprox c (t - y))| ≤
          c * (max (t - 2 * h) (min (t + 2 * h) b) -
            max (t - 2 * h) (min (t + 2 * h) a)) := by
        rw [hclamp_b, hclamp_a, mul_comm c (b - a)]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_rthApprox_lt_self hc (t - y)).le hba_nn
      linarith

/-- Global telescoping bound for the span-weighted RTH-to-modulus residual sum on any strictly
increasing node sequence $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ ($n \ge 1$) and any $c > 0$:
$\sum_{i=0}^{n-2} (x_{i+2} - x_i) |\phi_{i+1}(t) - |t - x_{i+1}|| \le 8 h c + 32 c^2$. -/
theorem sum_sub_mul_abs_rthBasis_sub_abs_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (t : ℝ) :
    ∑ i : Fin (n - 1),
      (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
        |(rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|)| ≤
      8 * meshStep x * c + 32 * c ^ 2 := by
  set h : ℝ := meshStep x
  have hh : 0 < h := meshStep_pos hn hx
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Fin.sum_univ_zero]
    positivity
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn2).symm⟩
    let clamp : ℝ → ℝ := fun u ↦ max (t - 2 * h) (min (t + 2 * h) u)
    let φL : ℝ → ℝ := fun u ↦ 1 / (c + max 0 (t - u))
    let φR : ℝ → ℝ := fun u ↦ 1 / (c + max 0 (u - t))
    let B : Fin (m + 2) → ℝ := fun k ↦
      c * (clamp (x k.succ) - clamp (x k.castSucc)) +
        8 * c ^ 3 * (φL (x k.succ) - φL (x k.castSucc)) +
        8 * c ^ 3 * (φR (x k.castSucc) - φR (x k.succ))
    have hB_nn : ∀ k : Fin (m + 2), 0 ≤ B k := fun k ↦ by
      have hab : x k.castSucc ≤ x k.succ := (hx k.castSucc_lt_succ).le
      have h1 : 0 ≤ clamp (x k.succ) - clamp (x k.castSucc) :=
        sub_nonneg.mpr (max_le_max_left _ (min_le_min_left _ hab))
      have h2 : 0 ≤ φL (x k.succ) - φL (x k.castSucc) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le
          (add_pos_of_pos_of_nonneg hc (le_max_left 0 _))
          (add_le_add_right (max_le_max_left 0 (sub_le_sub_left hab t)) c))
      have h3 : 0 ≤ φR (x k.castSucc) - φR (x k.succ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le
          (add_pos_of_pos_of_nonneg hc (le_max_left 0 _))
          (add_le_add_right (max_le_max_left 0 (sub_le_sub_right hab t)) c))
      dsimp [B]
      exact add_nonneg (add_nonneg (mul_nonneg hc.le h1) (mul_nonneg (by positivity) h2))
        (mul_nonneg (by positivity) h3)
    have hsum_B : (∑ k : Fin (m + 2), B k) ≤ 4 * h * c + 16 * c ^ 2 := by
      have htel : (∑ k : Fin (m + 2), B k) =
          c * (clamp (x (Fin.last (m + 2))) - clamp (x 0)) +
            8 * c ^ 3 * (φL (x (Fin.last (m + 2))) - φL (x 0)) -
            8 * c ^ 3 * (φR (x (Fin.last (m + 2))) - φR (x 0)) := by
        dsimp [B]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hR_neg : (∑ k : Fin (m + 2), (φR (x k.castSucc) - φR (x k.succ))) =
            -(∑ k : Fin (m + 2), (φR (x k.succ) - φR (x k.castSucc))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [sum_fin_sub_apply x clamp, sum_fin_sub_apply x φL, hR_neg, sum_fin_sub_apply x φR]
        ring
      have hclamp_diff : clamp (x (Fin.last (m + 2))) - clamp (x 0) ≤ 4 * h := by
        have h_hi : clamp (x (Fin.last (m + 2))) ≤ t + 2 * h :=
          max_le (by linarith) (min_le_left _ _)
        have h_lo : t - 2 * h ≤ clamp (x 0) := le_max_left _ _
        linarith
      have hφL_diff : φL (x (Fin.last (m + 2))) - φL (x 0) ≤ 1 / c := by
        have h_hi : φL (x (Fin.last (m + 2))) ≤ 1 / c :=
          one_div_le_one_div_of_le hc (le_add_of_nonneg_right (le_max_left 0 _))
        have h_lo : 0 ≤ φL (x 0) :=
          one_div_nonneg.mpr (add_pos_of_pos_of_nonneg hc (le_max_left 0 _)).le
        linarith
      have hφR_diff : φR (x 0) - φR (x (Fin.last (m + 2))) ≤ 1 / c := by
        have h_hi : φR (x 0) ≤ 1 / c :=
          one_div_le_one_div_of_le hc (le_add_of_nonneg_right (le_max_left 0 _))
        have h_lo : 0 ≤ φR (x (Fin.last (m + 2))) :=
          one_div_nonneg.mpr (add_pos_of_pos_of_nonneg hc (le_max_left 0 _)).le
        linarith
      have hc_cancel : 8 * c ^ 3 * (1 / c) = 8 * c ^ 2 := by field_simp [hc.ne']
      calc
        (∑ k : Fin (m + 2), B k)
          = c * (clamp (x (Fin.last (m + 2))) - clamp (x 0)) +
              8 * c ^ 3 * (φL (x (Fin.last (m + 2))) - φL (x 0)) +
              8 * c ^ 3 * (φR (x 0) - φR (x (Fin.last (m + 2)))) := by rw [htel]; ring
        _ ≤ c * (4 * h) + 8 * c ^ 3 * (1 / c) + 8 * c ^ 3 * (1 / c) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hclamp_diff hc.le)
              (mul_le_mul_of_nonneg_left hφL_diff (by positivity)))
              (mul_le_mul_of_nonneg_left hφR_diff (by positivity))
        _ = 4 * h * c + 16 * c ^ 2 := by rw [hc_cancel]; ring
    have hsplit :
        (∑ i : Fin (m + 2 - 1),
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            |(rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|)|) =
        (∑ i : Fin (m + 1),
          (x i.castSucc.succ - x i.castSucc.castSucc) *
            |(|t - x i.castSucc.succ| - rthApprox c (t - x i.castSucc.succ))|) +
        (∑ i : Fin (m + 1),
          (x i.succ.succ - x i.succ.castSucc) *
            |(|t - x i.succ.castSucc| - rthApprox c (t - x i.succ.castSucc))|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx0 : x i.castSucc.castSucc = x ⟨i, by omega⟩ := rfl
      have hx1 : x i.castSucc.succ = x ⟨(i : ℕ) + 1, by omega⟩ := rfl
      have hx1' : x i.succ.castSucc = x ⟨(i : ℕ) + 1, by omega⟩ := rfl
      have hx2 : x i.succ.succ = x ⟨(i : ℕ) + 2, by omega⟩ := rfl
      rw [hx0, hx1, hx1', hx2, rthBasis_eq_rthApprox,
        abs_sub_comm (rthApprox c _) (|t - x ⟨(i : ℕ) + 1, by omega⟩|)]
      ring
    have hS1 : (∑ i : Fin (m + 1),
        (x i.castSucc.succ - x i.castSucc.castSucc) *
          |(|t - x i.castSucc.succ| - rthApprox c (t - x i.castSucc.succ))|) ≤
        ∑ k : Fin (m + 2), B k := by
      calc
        _ ≤ ∑ i : Fin (m + 1), B i.castSucc := Finset.sum_le_sum fun i _ ↦
            panel_rthApprox_residual_le_telescoping hc hh (hx i.castSucc.castSucc_lt_succ).le
              (sub_le_meshStep x i.castSucc) ⟨(hx i.castSucc.castSucc_lt_succ).le, le_rfl⟩ t
        _ ≤ (∑ i : Fin (m + 1), B i.castSucc) + B (Fin.last (m + 1)) :=
            le_add_of_nonneg_right (hB_nn _)
        _ = ∑ k : Fin (m + 2), B k := (Fin.sum_univ_castSucc B).symm
    have hS2 : (∑ i : Fin (m + 1),
        (x i.succ.succ - x i.succ.castSucc) *
          |(|t - x i.succ.castSucc| - rthApprox c (t - x i.succ.castSucc))|) ≤
        ∑ k : Fin (m + 2), B k := by
      calc
        _ ≤ ∑ i : Fin (m + 1), B i.succ := Finset.sum_le_sum fun i _ ↦
            panel_rthApprox_residual_le_telescoping hc hh (hx i.succ.castSucc_lt_succ).le
              (sub_le_meshStep x i.succ) ⟨le_rfl, (hx i.succ.castSucc_lt_succ).le⟩ t
        _ ≤ B 0 + ∑ i : Fin (m + 1), B i.succ := le_add_of_nonneg_left (hB_nn 0)
        _ = ∑ k : Fin (m + 2), B k := (Fin.sum_univ_succ B).symm
    rw [hsplit]
    linarith [hS1, hS2, hsum_B]

/-! ### 3. Counterexamples to Uncoupled-$c$ and Truncated-Step Quadratic Error Claims -/

private lemma divDiff2_sq_eq_one {x₀ x₁ x₂ : ℝ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) :
    divDiff2 (fun y : ℝ ↦ y ^ 2) x₀ x₁ x₂ = 1 := by
  have h10 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr h01.ne'
  have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
  have h20 : x₂ - x₀ ≠ 0 := sub_ne_zero.mpr (h01.trans h12).ne'
  rw [divDiff2_def, divDiff1_def, divDiff1_def]
  field_simp [h10, h21, h20]
  ring

private lemma deriv_deriv_sq : deriv (deriv (fun y : ℝ ↦ y ^ 2)) = fun _ ↦ 2 := by
  have hd1 : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := by
    ext y
    rw [((hasDerivAt_id' y).fun_pow 2).deriv]; simp
  rw [hd1]
  ext y
  rw [((hasDerivAt_id' y).const_mul (2 : ℝ)).deriv]; simp

/-- Counterexample refuting an uncoupled-$c$ $O(h^2)$ bound: for the smooth function
$f(y) = y^2$ on $[0, 1]$ (whose second derivative is identically $2$, hence $0$-Lipschitz on
$[0, 1]$) and fixed shape parameter $c = 1$, there exists no constant $k \in \mathbb{R}$ bounding
$|f(0) - (\mathcal{L}_{RTH} f)(0)| \le k (\mathrm{meshStep}\,(\mathrm{uniformNodes}\,0\,1\,n))^2$
for all $n \ge 3$. -/
theorem counterexample_rthQuasiInterp_uncoupled_c :
    let f : ℝ → ℝ := fun y ↦ y ^ 2
    ContDiff ℝ ⊤ f ∧
      LipschitzOnWith 0 (deriv (deriv f)) (Icc 0 1) ∧
      ¬ ∃ k : ℝ, ∀ (n : ℕ), 3 ≤ n →
        |f 0 - rthQuasiInterp 1 (uniformNodes 0 1 n) f 0| ≤
          k * (meshStep (uniformNodes 0 1 n)) ^ 2 := by
  dsimp only
  let f : ℝ → ℝ := fun y ↦ y ^ 2
  refine ⟨contDiff_id.pow 2, ?_, ?_⟩
  · rw [deriv_deriv_sq]
    exact (LipschitzWith.const' (2 : ℝ)).lipschitzOnWith
  · rintro ⟨k, hk⟩
    have h1_sub_pos : 0 < 1 - Real.tanh 1 := by
      have hlt : Real.tanh 1 < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-1)]
      linarith
    set δ : ℝ := (2 / 3 : ℝ) * (1 - Real.tanh 1)
    have hδ_pos : 0 < δ := mul_pos (by norm_num) h1_sub_pos
    let m : ℕ := max 2 (Nat.ceil (max 0 k / δ))
    let n : ℕ := m + 1
    have hm2 : 2 ≤ m := le_max_left _ _
    have hn3 : 3 ≤ n := Nat.succ_le_succ hm2
    have hn_gt : max 0 k / δ < (n : ℝ) := by
      have hceil : Nat.ceil (max 0 k / δ) + 1 ≤ n := Nat.succ_le_succ (le_max_right _ _)
      have hcast : (Nat.ceil (max 0 k / δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil (max 0 k / δ)]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let x : Fin (n + 1) → ℝ := uniformNodes 0 1 n
    have hx_mono : StrictMono x := strictMono_uniformNodes zero_lt_one (by omega)
    have habs0 : absQuasiInterp x f 0 = 0 := by
      have h0_mem : (0 : ℝ) ∈ Icc (x 0) (x (Fin.last (m + 1))) := by
        dsimp [x]
        rw [uniformNodes_zero, uniformNodes_last 0 1 (by omega)]
        exact ⟨le_rfl, zero_le_one⟩
      have hx0 : x 0 = 0 := uniformNodes_zero 0 1 n
      rw [← hx0, absQuasiInterp_eq_polygonalInterp hx_mono f (hx0.symm ▸ h0_mem),
        TauCeti.polygonalInterp_node hx_mono (f ∘ x) 0]
      simp [f, hx0]
    have hdiff := rthQuasiInterp_sub_absQuasiInterp 1 (by omega : 1 ≤ n) x f 0
    rw [habs0, sub_zero] at hdiff
    have hrth_neg : -rthQuasiInterp 1 x f 0 =
        (1 / 2 : ℝ) * ∑ i : Fin (n - 1),
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            (|x ⟨(i : ℕ) + 1, by omega⟩| - rthApprox 1 (x ⟨(i : ℕ) + 1, by omega⟩)) := by
      rw [hdiff, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd2 : divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩)
          (x ⟨(i : ℕ) + 2, by omega⟩) = 1 :=
        divDiff2_sq_eq_one (hx_mono (Fin.lt_def.mpr (by dsimp; omega)))
          (hx_mono (Fin.lt_def.mpr (by dsimp; omega)))
      rw [hd2, rthBasis_eq_rthApprox, zero_sub, rthApprox_even, abs_neg]
      ring
    let i₀ : Fin (n - 1) := ⟨n - 2, by omega⟩
    have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))),
        0 ≤ (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
          (|x ⟨(i : ℕ) + 1, by omega⟩| - rthApprox 1 (x ⟨(i : ℕ) + 1, by omega⟩)) := fun i _ ↦
      mul_nonneg (sub_pos.mpr (hx_mono (Fin.lt_def.mpr (by dsimp; omega)))).le
        (sub_rthApprox_nonneg one_pos _)
    have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_univ i₀)
    have hy₀_val : x ⟨(i₀ : ℕ) + 1, by omega⟩ = ((n : ℝ) - 1) / (n : ℝ) := by
      dsimp [x, i₀]
      rw [uniformNodes_def]
      have hidx : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have hsub1 : n - 2 + 1 = n - 1 := by omega
        rw [hsub1, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hidx]
      ring
    have hy₀_bounds : (2 / 3 : ℝ) ≤ x ⟨(i₀ : ℕ) + 1, by omega⟩ ∧
        x ⟨(i₀ : ℕ) + 1, by omega⟩ ≤ 1 := by
      rw [hy₀_val]
      have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      exact ⟨(le_div_iff₀ hn_pos).mpr (by linarith), (div_le_one hn_pos).mpr (by linarith)⟩
    have hspan_i₀ : x ⟨(i₀ : ℕ) + 2, by omega⟩ - x ⟨i₀, by omega⟩ = 2 / (n : ℝ) := by
      dsimp [x, i₀]
      rw [uniformNodes_def, uniformNodes_def]
      have hidx2 : ((n - 2 + 2 : ℕ) : ℝ) = (n : ℝ) := by
        have hs : n - 2 + 2 = n := by omega
        rw [hs]
      have hidx0 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hidx2, hidx0]
      ring
    have htanh_mono : Real.tanh (x ⟨(i₀ : ℕ) + 1, by omega⟩) ≤ Real.tanh 1 := by
      have hdiff_tanh : ∀ s : ℝ, HasDerivAt Real.tanh (1 / (Real.cosh s) ^ 2) s := fun s ↦ by
        have h := (Real.hasDerivAt_sinh s).fun_div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
        have hfn : (fun u ↦ Real.sinh u / Real.cosh u) = Real.tanh :=
          funext fun u ↦ (Real.tanh_eq_sinh_div_cosh u).symm
        rw [hfn] at h
        refine h.congr_deriv ?_
        have hc_ne : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
        field_simp [hc_ne]
        exact Real.cosh_sq_sub_sinh_sq s
      exact (strictMono_of_deriv_pos fun s ↦ by
        rw [(hdiff_tanh s).deriv]; positivity).monotone hy₀_bounds.2
    have hres_i₀ : 2 * δ / (n : ℝ) ≤
        (x ⟨(i₀ : ℕ) + 2, by omega⟩ - x ⟨i₀, by omega⟩) *
          (|x ⟨(i₀ : ℕ) + 1, by omega⟩| - rthApprox 1 (x ⟨(i₀ : ℕ) + 1, by omega⟩)) := by
      set y₀ : ℝ := x ⟨(i₀ : ℕ) + 1, by omega⟩
      have hy₀_nn : 0 ≤ y₀ := by linarith [hy₀_bounds.1]
      rw [hspan_i₀, abs_of_nonneg hy₀_nn, rthApprox_def, div_one]
      have h1 : δ ≤ y₀ * (1 - Real.tanh y₀) := by
        dsimp [δ]
        have hsub_le : 1 - Real.tanh 1 ≤ 1 - Real.tanh y₀ := by linarith
        calc
          (2 / 3 : ℝ) * (1 - Real.tanh 1) ≤ y₀ * (1 - Real.tanh 1) :=
            mul_le_mul_of_nonneg_right hy₀_bounds.1 h1_sub_pos.le
          _ ≤ y₀ * (1 - Real.tanh y₀) := mul_le_mul_of_nonneg_left hsub_le hy₀_nn
      calc
        2 * δ / (n : ℝ) = (2 / (n : ℝ)) * δ := by ring
        _ ≤ (2 / (n : ℝ)) * (y₀ * (1 - Real.tanh y₀)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 / (n : ℝ)) * (y₀ - y₀ * Real.tanh y₀) := by ring
    have herr_lb : δ / (n : ℝ) ≤ |f 0 - rthQuasiInterp 1 x f 0| := by
      have hf0 : f 0 = 0 := by simp [f]
      have hpos_rhs : δ / (n : ℝ) ≤ -rthQuasiInterp 1 x f 0 := by
        have hstep := hres_i₀.trans hsingle
        rw [mul_div_assoc] at hstep
        rw [hrth_neg]
        linarith
      rw [hf0, zero_sub]
      exact hpos_rhs.trans (le_abs_self _)
    have herr_ub : |f 0 - rthQuasiInterp 1 x f 0| ≤ k / (n : ℝ) ^ 2 := by
      have hkn := hk n hn3
      rw [meshStep_uniformNodes 0 1 (by omega), sub_zero, one_div_pow, mul_one_div] at hkn
      exact hkn
    have hcomb : δ / (n : ℝ) ≤ max 0 k / (n : ℝ) ^ 2 :=
      (herr_lb.trans herr_ub).trans (div_le_div_of_nonneg_right (le_max_right 0 k) (by positivity))
    have hmul : δ * (n : ℝ) ≤ max 0 k := by
      have hsq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
      have hm := mul_le_mul_of_nonneg_right hcomb hsq_pos.le
      have hl : δ / (n : ℝ) * (n : ℝ) ^ 2 = δ * (n : ℝ) := by field_simp [hn_pos.ne']
      have hr : max 0 k / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = max 0 k := div_mul_cancel₀ _ hsq_pos.ne'
      linarith
    have hlt_mul : max 0 k < δ * (n : ℝ) := (div_lt_iff₀' hδ_pos).mp hn_gt
    linarith

/-- Partition of $[0, 2]$ with fixed wide first panel $[0, 1]$ and $n - 1$ fine panels of width
$1 / (n - 1)$ on $[1, 2]$: $x_0 = 0$ and $x_j = 1 + (j - 1) / (n - 1)$ for $j \ge 1$. -/
noncomputable def badFirstPanelNodes (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) = 0 then 0 else 1 + ((j : ℝ) - 1) / ((n : ℝ) - 1)

/-- Definitional formula for `badFirstPanelNodes`. -/
theorem badFirstPanelNodes_def (n : ℕ) (j : Fin (n + 1)) :
    badFirstPanelNodes n j =
      if (j : ℕ) = 0 then 0 else 1 + ((j : ℝ) - 1) / ((n : ℝ) - 1) := by rfl

/-- Left endpoint value `badFirstPanelNodes n 0 = 0`. -/
@[simp, grind =]
theorem badFirstPanelNodes_zero (n : ℕ) : badFirstPanelNodes n 0 = 0 := by
  simp [badFirstPanelNodes_def]

/-- Right endpoint value `badFirstPanelNodes n (Fin.last n) = 2` for $n \ge 2$. -/
theorem badFirstPanelNodes_last {n : ℕ} (hn : 2 ≤ n) :
    badFirstPanelNodes n (Fin.last n) = 2 := by
  have hn0 : (Fin.last n : ℕ) ≠ 0 := by simp; omega
  have hsub_ne : (n : ℝ) - 1 ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [badFirstPanelNodes_def, ite_eq_right hn0, Fin.val_last, div_self hsub_ne]
  norm_num

/-- Strict monotonicity of `badFirstPanelNodes n` for $n \ge 2$. -/
theorem strictMono_badFirstPanelNodes {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (badFirstPanelNodes n) := by
  have hn_gt1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
  · have hcast0 : (j.castSucc : ℕ) = 0 := hj0
    have hsucc1 : (j.succ : ℕ) = 1 := by simp [hj0]
    have hsucc_ne : (j.succ : ℕ) ≠ 0 := by omega
    rw [badFirstPanelNodes_def, badFirstPanelNodes_def, ite_eq_left hcast0, ite_eq_right hsucc_ne,
      hsucc1]
    norm_num
  · have hcast_ne : (j.castSucc : ℕ) ≠ 0 := hj0
    have hsucc_ne : (j.succ : ℕ) ≠ 0 := by simp
    rw [badFirstPanelNodes_def, badFirstPanelNodes_def, ite_eq_right hcast_ne,
      ite_eq_right hsucc_ne, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have hdiff : (1 + ((j : ℝ) + 1 - 1) / ((n : ℝ) - 1)) -
        (1 + ((j : ℝ) - 1) / ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) := by ring
    linarith [one_div_pos.mpr hn_gt1, hdiff]

/-- Exact evaluation `truncMeshStep (badFirstPanelNodes n) = 1 / (n - 1)` for $n \ge 2$, tending
to $0$ as $n \to \infty$ despite the fixed width $x_1 - x_0 = 1$. -/
theorem truncMeshStep_badFirstPanelNodes {n : ℕ} (hn : 2 ≤ n) :
    truncMeshStep (badFirstPanelNodes n) = 1 / ((n : ℝ) - 1) := by
  rw [truncMeshStep_def, dite_eq_left hn]
  have hconst : ∀ j : Fin (n - 1),
      badFirstPanelNodes n ⟨(j : ℕ) + 2, by omega⟩ -
        badFirstPanelNodes n ⟨(j : ℕ) + 1, by omega⟩ = 1 / ((n : ℝ) - 1) := fun j ↦ by
    have h2 : ¬ ((j : ℕ) + 2 = 0) := by omega
    have h1 : ¬ ((j : ℕ) + 1 = 0) := by omega
    rw [badFirstPanelNodes_def, badFirstPanelNodes_def, ite_eq_right h2, ite_eq_right h1]
    push_cast
    ring
  simp_rw [hconst]
  exact Finset.sup'_const _ _

/-- Counterexample refuting quadratic convergence in the truncated step size
$\max_{2 \le j \le n} (x_j - x_{j-1})$ when $x_1 - x_0$ is omitted: on `badFirstPanelNodes n`
spanning $[0, 2]$, even with coupled shape parameter $c_n = 1 / (n - 1) = \mathrm{truncMeshStep}$
and $f(y) = y^2$ ($0$-Lipschitz $f''$), there is no constant $k$ bounding
$|f(1 / 2) - (\mathcal{L}_{RTH} f)(1 / 2)| \le k (\mathrm{truncMeshStep})^2$ for all $n \ge 3$. -/
theorem counterexample_rthQuasiInterp_truncMeshStep :
    let f : ℝ → ℝ := fun y ↦ y ^ 2
    ContDiff ℝ ⊤ f ∧
      LipschitzOnWith 0 (deriv (deriv f)) (Icc 0 2) ∧
      (∀ n : ℕ, 3 ≤ n → StrictMono (badFirstPanelNodes n) ∧
        badFirstPanelNodes n 0 = 0 ∧
        badFirstPanelNodes n (Fin.last n) = 2 ∧
        truncMeshStep (badFirstPanelNodes n) = 1 / ((n : ℝ) - 1)) ∧
      ¬ ∃ k : ℝ, ∀ (n : ℕ), 3 ≤ n →
        |f (1 / 2) - rthQuasiInterp (1 / ((n : ℝ) - 1)) (badFirstPanelNodes n) f (1 / 2)| ≤
          k * (truncMeshStep (badFirstPanelNodes n)) ^ 2 := by
  dsimp only
  let f : ℝ → ℝ := fun y ↦ y ^ 2
  refine ⟨contDiff_id.pow 2, ?_, ?_, ?_⟩
  · rw [deriv_deriv_sq]
    exact (LipschitzWith.const' (2 : ℝ)).lipschitzOnWith
  · intro n hn
    exact ⟨strictMono_badFirstPanelNodes (by omega), badFirstPanelNodes_zero n,
      badFirstPanelNodes_last (by omega), truncMeshStep_badFirstPanelNodes (by omega)⟩
  · rintro ⟨k, hk⟩
    let m : ℕ := max 2 (Nat.ceil (16 * max 0 k))
    let n : ℕ := m + 2
    have hm2 : 2 ≤ m := le_max_left _ _
    have hn4 : 4 ≤ n := Nat.add_le_add_right hm2 2
    have hn3 : 3 ≤ n := by omega
    have hn_sub_gt : 16 * max 0 k < (n : ℝ) - 1 := by
      have hceil : Nat.ceil (16 * max 0 k) + 2 ≤ n := Nat.add_le_add_right (le_max_right _ _) 2
      have hcast : (Nat.ceil (16 * max 0 k) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil (16 * max 0 k)]
    have hn_sub_ge3 : (3 : ℝ) ≤ (n : ℝ) - 1 := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    let x : Fin (n + 1) → ℝ := badFirstPanelNodes n
    let c : ℝ := 1 / ((n : ℝ) - 1)
    have hc_pos : 0 < c := one_div_pos.mpr (by linarith)
    have hc_le : c ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn_sub_ge3
    have hx_mono : StrictMono x := strictMono_badFirstPanelNodes (by omega)
    have hx1 : x ⟨1, by omega⟩ = 1 := by
      let j₁ : Fin (n + 1) := ⟨1, by omega⟩
      have hj₁_ne : (j₁ : ℕ) ≠ 0 := Nat.one_ne_zero
      have hj₁_real : (j₁ : ℝ) = 1 := by exact_mod_cast (rfl : (j₁ : ℕ) = 1)
      change badFirstPanelNodes n j₁ = 1
      rw [badFirstPanelNodes_def, ite_eq_right hj₁_ne, hj₁_real]; norm_num
    have habs_half : absQuasiInterp x f (1 / 2) = 1 / 2 := by
      have hmem_all : (1 / 2 : ℝ) ∈ Icc (x 0) (x (Fin.last (m + 1 + 1))) := by
        dsimp [x]; rw [badFirstPanelNodes_zero, badFirstPanelNodes_last (by omega)]; norm_num
      let k₀ : Fin (m + 1 + 1) := ⟨0, by omega⟩
      have hk₀_cast : x k₀.castSucc = 0 := badFirstPanelNodes_zero n
      have hk₀_succ : x k₀.succ = 1 := hx1
      have hmem0 : (1 / 2 : ℝ) ∈ Icc (x k₀.castSucc) (x k₀.succ) := by
        rw [hk₀_cast, hk₀_succ]; norm_num
      rw [absQuasiInterp_eq_polygonalInterp hx_mono f hmem_all,
        TauCeti.polygonalInterp_eq_secantAffineMap hx_mono (f ∘ x) k₀ hmem0,
        TauCeti.secantAffineMap_apply]
      simp only [Function.comp_apply, hk₀_cast, hk₀_succ, smul_eq_mul, f]; norm_num
    have hsum_span : (∑ i : Fin (n - 1),
        |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩)| *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩)) ≤ 4 := by
      let D : Fin (m + 2) → ℝ := fun k ↦ x k.succ - x k.castSucc
      have hD_nn : ∀ k : Fin (m + 2), 0 ≤ D k := fun k ↦
        sub_nonneg.mpr (hx_mono k.castSucc_lt_succ).le
      have hD_sum : (∑ k : Fin (m + 2), D k) = x (Fin.last (m + 2)) - x 0 := sum_fin_sub_apply x id
      have hterm_eq : ∀ i : Fin (m + 1),
          |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩)| *
            (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) =
          D i.castSucc + D i.succ := fun i ↦ by
        have hx0' : x i.castSucc.castSucc = x ⟨i, by omega⟩ := rfl
        have hx1' : x i.castSucc.succ = x ⟨(i : ℕ) + 1, by omega⟩ := rfl
        have hx2' : x i.succ.succ = x ⟨(i : ℕ) + 2, by omega⟩ := rfl
        dsimp [D]
        rw [hx0', hx1', hx2',
          divDiff2_sq_eq_one (hx_mono (Fin.lt_def.mpr (by dsimp; omega)))
            (hx_mono (Fin.lt_def.mpr (by dsimp; omega))), abs_one, one_mul]; ring
      change (∑ i : Fin (m + 1), _) ≤ 4
      simp_rw [hterm_eq, Finset.sum_add_distrib]
      have hs1 : (∑ i : Fin (m + 1), D i.castSucc) ≤ x (Fin.last (m + 2)) - x 0 := by
        rw [← hD_sum, Fin.sum_univ_castSucc D]; exact le_add_of_nonneg_right (hD_nn _)
      have hs2 : (∑ i : Fin (m + 1), D i.succ) ≤ x (Fin.last (m + 2)) - x 0 := by
        rw [← hD_sum, Fin.sum_univ_succ D]; exact le_add_of_nonneg_left (hD_nn 0)
      have hx0 : x 0 = 0 := badFirstPanelNodes_zero n
      have hxl : x (Fin.last (m + 2)) = 2 := badFirstPanelNodes_last (by omega)
      linarith
    have hrth_diff : |rthQuasiInterp c x f (1 / 2) - 1 / 2| ≤ 14 / 75 := by
      calc
        |rthQuasiInterp c x f (1 / 2) - 1 / 2|
          = |rthQuasiInterp c x f (1 / 2) - absQuasiInterp x f (1 / 2)| := by rw [habs_half]
        _ ≤ (14 / 100 : ℝ) * c * ∑ i : Fin (n - 1),
              |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩)
                  (x ⟨(i : ℕ) + 2, by omega⟩)| *
                (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) :=
            abs_rthQuasiInterp_sub_absQuasiInterp_le hc_pos (by omega) hx_mono f (1 / 2)
        _ ≤ (14 / 100 : ℝ) * (1 / 3) * 4 := by
            have h1 : (14 / 100 : ℝ) * c ≤ (14 / 100 : ℝ) * (1 / 3) :=
              mul_le_mul_of_nonneg_left hc_le (by norm_num)
            have hsum_nn : 0 ≤ ∑ i : Fin (n - 1),
                |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩)
                    (x ⟨(i : ℕ) + 2, by omega⟩)| *
                  (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) :=
              Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
                (sub_pos.mpr (hx_mono (Fin.lt_def.mpr (by dsimp; omega)))).le
            exact mul_le_mul h1 hsum_span hsum_nn (by norm_num)
        _ = 14 / 75 := by norm_num
    have herr_lb : (1 / 16 : ℝ) < |f (1 / 2) - rthQuasiInterp c x f (1 / 2)| := by
      have hf_half : f (1 / 2) = 1 / 4 := by norm_num [f]
      linarith [(abs_le.mp hrth_diff).1, hf_half,
        neg_le_abs (f (1 / 2) - rthQuasiInterp c x f (1 / 2))]
    have herr_ub : |f (1 / 2) - rthQuasiInterp c x f (1 / 2)| ≤ 1 / 16 := by
      have hkn := hk n hn3
      rw [truncMeshStep_badFirstPanelNodes (by omega)] at hkn
      have hsq_le : (1 / ((n : ℝ) - 1)) ^ 2 ≤ 1 / ((n : ℝ) - 1) := by
        rw [one_div_pow]; exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
      calc
        |f (1 / 2) - rthQuasiInterp c x f (1 / 2)| ≤ k * (1 / ((n : ℝ) - 1)) ^ 2 := hkn
        _ ≤ max 0 k * (1 / ((n : ℝ) - 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right 0 k) (sq_nonneg _)
        _ ≤ max 0 k * (1 / ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left hsq_le (le_max_left 0 k)
        _ ≤ 1 / 16 := by
            rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)]; linarith
    linarith

/-! ### 4. Sharp Repaired Uniform Convergence Theorems ($O(h^2 + c^2)$ and $c = O(h)$) -/

/-- Two-parameter global uniform bound on the smoothing residual between `rthQuasiInterp` and
`absQuasiInterp`: whenever $f \in C^2[x_0, x_n]$ satisfies $|f''| \le M$ on $[x_0, x_n]$,
$|(\mathcal{L}_{RTH} f)(t) - (\mathcal{L}_{\mathrm{abs}} f)(t)| \le M (2 h c + 8 c^2)$ for every
$t \in \mathbb{R}$. -/
theorem abs_rthQuasiInterp_sub_absQuasiInterp_le_c2 {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (x 0) (x (Fin.last n))))
    (hM : ∀ s ∈ Icc (x 0) (x (Fin.last n)), |deriv (deriv f) s| ≤ M) (t : ℝ) :
    |rthQuasiInterp c x f t - absQuasiInterp x f t| ≤ M * (2 * meshStep x * c + 8 * c ^ 2) := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans
    (hM (x 0) ⟨le_rfl, hx.monotone (Fin.zero_le (Fin.last n))⟩)
  rw [rthQuasiInterp_sub_absQuasiInterp c hn x f t, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) * |∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|)|
      ≤ (1 / 2 : ℝ) * ∑ i : Fin (n - 1),
          |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
            (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
              (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin (n - 1),
          (M / 2) * ((x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            |(rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|)|) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
        have h01 : x ⟨i, by omega⟩ < x ⟨(i : ℕ) + 1, by omega⟩ :=
          hx (Fin.lt_def.mpr (by dsimp; omega))
        have h12 : x ⟨(i : ℕ) + 1, by omega⟩ < x ⟨(i : ℕ) + 2, by omega⟩ :=
          hx (Fin.lt_def.mpr (by dsimp; omega))
        have hsub : Icc (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) ⊆
            Icc (x 0) (x (Fin.last n)) :=
          Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
        have hd2 : |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩)
            (x ⟨(i : ℕ) + 2, by omega⟩)| ≤ M / 2 :=
          abs_divDiff2_le_half h01 h12 (hf.mono hsub) (fun s hs ↦ hM s (hsub hs))
        have hspan_pos : 0 < x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩ :=
          sub_pos.mpr (h01.trans h12)
        rw [abs_mul, abs_mul, abs_of_pos hspan_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_right hd2 (mul_nonneg hspan_pos.le (abs_nonneg _))
    _ = (M / 4) * ∑ i : Fin (n - 1),
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            |(rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|)| := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (M / 4) * (8 * meshStep x * c + 32 * c ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sub_mul_abs_rthBasis_sub_abs_le hc hn hx t) (by positivity)
    _ = M * (2 * meshStep x * c + 8 * c ^ 2) := by ring

/-- Pointwise two-parameter error bound on $[x_0, x_n]$: for $c > 0$, $n \ge 1$, strictly
increasing nodes $x$, and $f \in C^2[x_0, x_n]$ with $|f''| \le M$ on $[x_0, x_n]$,
$|f(t) - (\mathcal{L}_{RTH} f)(t)| \le M (\frac{9}{8} h^2 + 9 c^2)$ for all $t \in [x_0, x_n]$. -/
theorem abs_sub_rthQuasiInterp_le_c2 {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (x 0) (x (Fin.last n))))
    (hM : ∀ t ∈ Icc (x 0) (x (Fin.last n)), |deriv (deriv f) t| ≤ M)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last n))) :
    |f t - rthQuasiInterp c x f t| ≤ M * ((9 / 8 : ℝ) * (meshStep x) ^ 2 + 9 * c ^ 2) := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM t ht)
  have h1 := abs_sub_absQuasiInterp_le hn hx hf hM ht
  have h2 := abs_rthQuasiInterp_sub_absQuasiInterp_le_c2 hc hn hx hf hM t
  have htri : |f t - rthQuasiInterp c x f t| ≤
      |f t - absQuasiInterp x f t| + |rthQuasiInterp c x f t - absQuasiInterp x f t| := by
    rw [abs_sub_comm (rthQuasiInterp c x f t) (absQuasiInterp x f t)]
    exact abs_sub_le (f t) (absQuasiInterp x f t) (rthQuasiInterp c x f t)
  have h2hc : 2 * meshStep x * c ≤ (meshStep x) ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (meshStep x - c)]
  have hmul : M * (2 * meshStep x * c + 8 * c ^ 2) ≤ M * ((meshStep x) ^ 2 + 9 * c ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hM_nn
  linarith

/-- Uniform Banach-space norm bound in $C([x_0, x_n], \mathbb{R})$: for $c > 0$, $n \ge 1$,
strictly increasing nodes $x$, and $f \in C^2[x_0, x_n]$ with $|f''| \le M$ on $[x_0, x_n]$,
$\|f - \mathcal{L}_{RTH} f\|_{C([x_0, x_n], \mathbb{R})} \le M (\frac{9}{8} h^2 + 9 c^2)$. -/
theorem norm_sub_rthQuasiInterp_le_c2 {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (x 0) (x (Fin.last n))))
    (hM : ∀ t ∈ Icc (x 0) (x (Fin.last n)), |deriv (deriv f) t| ≤ M) :
    ‖restrictIccContinuousMap (x 0) (x (Fin.last n)) hf.continuousOn -
        restrictIccContinuousMap (x 0) (x (Fin.last n))
          (contDiff_rthQuasiInterp hc.ne' x f).continuous.continuousOn‖ ≤
      M * ((9 / 8 : ℝ) * (meshStep x) ^ 2 + 9 * c ^ 2) := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans
    (hM (x 0) ⟨le_rfl, hx.monotone (Fin.zero_le (Fin.last n))⟩)
  exact norm_restrictIccContinuousMap_sub_le (x 0) (x (Fin.last n)) hf.continuousOn
    (contDiff_rthQuasiInterp hc.ne' x f).continuous.continuousOn (by positivity)
    fun t ht ↦ abs_sub_rthQuasiInterp_le_c2 hc hn hx hf hM ht

/-- Quadratic uniform convergence of `rthQuasiInterp` on $[a, b]$ ($a < b$) for any function
$f \in C^2[a, b]$ whose second derivative is Lipschitz on $[a, b]$: for every scaling constant
$\mu \in \mathbb{R}$, there exists $k > 0$ independent of $n$, $x$, $\mathrm{meshStep}\,x$, and $c$
such that $\|f - \mathcal{L}_{RTH} f\|_{C([a, b], \mathbb{R})} \le k (\mathrm{meshStep}\,x)^2$
and $|f(t) - (\mathcal{L}_{RTH} f)(t)| \le k (\mathrm{meshStep}\,x)^2$ on $[a, b]$ for all strictly
increasing partitions $x$ of $[a, b]$ and all $0 < c \le \mu\,\mathrm{meshStep}\,x$. -/
theorem exists_quadratic_error_bound_of_lipschitz_deriv2 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    {L : ℝ≥0} (μ : ℝ) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hLip : LipschitzOnWith L (deriv (deriv f)) (Icc a b)) :
    ∃ k > 0, ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      StrictMono x → x 0 = a → x (Fin.last n) = b →
      ∀ {c : ℝ} (hc : 0 < c), c ≤ μ * meshStep x →
        ‖restrictIccContinuousMap a b hf.continuousOn -
            restrictIccContinuousMap a b
              (contDiff_rthQuasiInterp hc.ne' x f).continuous.continuousOn‖ ≤
          k * (meshStep x) ^ 2 ∧
        ∀ t ∈ Icc a b, |f t - rthQuasiInterp c x f t| ≤ k * (meshStep x) ^ 2 := by
  let M : ℝ := |deriv (deriv f) a| + (L : ℝ) * (b - a) + 1
  have hM_pos : 0 < M := by
    have hba : 0 ≤ (L : ℝ) * (b - a) := mul_nonneg L.coe_nonneg (sub_pos.mpr hab).le
    have habs : 0 ≤ |deriv (deriv f) a| := abs_nonneg _
    dsimp [M]; linarith
  have hM_bound : ∀ t ∈ Icc a b, |deriv (deriv f) t| ≤ M := fun t ht ↦ by
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip t ht a (left_mem_Icc.mpr hab.le)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdist
    have hta : (L : ℝ) * (t - a) ≤ (L : ℝ) * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) L.coe_nonneg
    have htri := abs_sub_abs_le_abs_sub (deriv (deriv f) t) (deriv (deriv f) a)
    dsimp [M]; linarith
  let k : ℝ := M * (9 / 8 + 9 * μ ^ 2)
  have hk_pos : 0 < k := mul_pos hM_pos (by positivity)
  refine ⟨k, hk_pos, fun n x hx hx0 hxn {c} hc hch ↦ ?_⟩
  have hn : 1 ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact absurd (hx0.symm.trans hxn) hab.ne
    · omega
  have hpt : ∀ t ∈ Icc a b, |f t - rthQuasiInterp c x f t| ≤ k * (meshStep x) ^ 2 := fun t ht ↦ by
    have hf' : ContDiffOn ℝ 2 f (Icc (x 0) (x (Fin.last n))) := by rwa [hx0, hxn]
    have hM' : ∀ s ∈ Icc (x 0) (x (Fin.last n)), |deriv (deriv f) s| ≤ M := by rwa [hx0, hxn]
    have ht' : t ∈ Icc (x 0) (x (Fin.last n)) := by rwa [hx0, hxn]
    have hc2 : c ^ 2 ≤ μ ^ 2 * (meshStep x) ^ 2 :=
      (pow_le_pow_left₀ hc.le hch 2).trans_eq (mul_pow μ (meshStep x) 2)
    calc
      |f t - rthQuasiInterp c x f t|
        ≤ M * ((9 / 8 : ℝ) * (meshStep x) ^ 2 + 9 * c ^ 2) :=
          abs_sub_rthQuasiInterp_le_c2 hc hn hx hf' hM' ht'
      _ ≤ M * ((9 / 8 : ℝ) * (meshStep x) ^ 2 + 9 * (μ ^ 2 * (meshStep x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
      _ = k * (meshStep x) ^ 2 := by dsimp [k]; ring
  refine ⟨norm_restrictIccContinuousMap_sub_le a b hf.continuousOn
    (contDiff_rthQuasiInterp hc.ne' x f).continuous.continuousOn (by positivity) hpt, hpt⟩

private lemma contDiffOn_two_Icc_of_differentiable_lipschitz {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf₁ : Differentiable ℝ f) (hf₂ : Differentiable ℝ (deriv f))
    (hLip : LipschitzOnWith L (deriv (deriv f)) (Icc a b)) :
    ContDiffOn ℝ 2 f (Icc a b) := by
  have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hd1_eq : EqOn (derivWithin f (Icc a b)) (deriv f) (Icc a b) := fun t ht ↦
    (hf₁ t).hasDerivAt.hasDerivWithinAt.derivWithin (hs t ht)
  have hd2_eq : EqOn (derivWithin (deriv f) (Icc a b)) (deriv (deriv f)) (Icc a b) := fun t ht ↦
    (hf₂ t).hasDerivAt.hasDerivWithinAt.derivWithin (hs t ht)
  have hc1_df : ContDiffOn ℝ 1 (deriv f) (Icc a b) :=
    (contDiffOn_one_iff_derivWithin hs).mpr
      ⟨hf₂.differentiableOn, hLip.continuousOn.congr hd2_eq⟩
  have hc1_dw : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hc1_df.congr hd1_eq
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞ω) + 1 from rfl]
  exact (contDiffOn_succ_iff_derivWithin hs).mpr ⟨hf₁.differentiableOn, by simp, hc1_dw⟩

/-- Quadratic uniform convergence of `rthQuasiInterp` formulated directly under global
twice-differentiability (`Differentiable ℝ f`, `Differentiable ℝ (deriv f)`) and Lipschitz
continuity of `deriv (deriv f)` on $[a, b]$. -/
theorem exists_quadratic_error_bound_of_differentiable_lipschitz_deriv2 {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} {L : ℝ≥0} (μ : ℝ) (hf₁ : Differentiable ℝ f)
    (hf₂ : Differentiable ℝ (deriv f))
    (hLip : LipschitzOnWith L (deriv (deriv f)) (Icc a b)) :
    ∃ k > 0, ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      StrictMono x → x 0 = a → x (Fin.last n) = b →
      ∀ {c : ℝ} (hc : 0 < c), c ≤ μ * meshStep x →
        ‖restrictIccContinuousMap a b hf₁.continuous.continuousOn -
            restrictIccContinuousMap a b
              (contDiff_rthQuasiInterp hc.ne' x f).continuous.continuousOn‖ ≤
          k * (meshStep x) ^ 2 ∧
        ∀ t ∈ Icc a b, |f t - rthQuasiInterp c x f t| ≤ k * (meshStep x) ^ 2 := by
  have hf_c2 : ContDiffOn ℝ 2 f (Icc a b) :=
    contDiffOn_two_Icc_of_differentiable_lipschitz hab hf₁ hf₂ hLip
  obtain ⟨k, hk_pos, hk⟩ := exists_quadratic_error_bound_of_lipschitz_deriv2 hab μ hf_c2 hLip
  exact ⟨k, hk_pos, fun n x hx hx0 hxn {c} hc hch ↦ hk n x hx hx0 hxn hc hch⟩

/-! ### 5. Benchmark Test Functions and Concrete Intended-Domain Instantiations -/

/-- Smooth hyperbolic benchmark function $f_1(x) = \sinh x / (1 + \cosh x)$ on $[-3, 3]$. -/
noncomputable def testFun1 (x : ℝ) : ℝ :=
  Real.sinh x / (1 + Real.cosh x)

/-- Definitional formula for `testFun1`. -/
theorem testFun1_def (x : ℝ) : testFun1 x = Real.sinh x / (1 + Real.cosh x) := by rfl

/-- Vanishing of `testFun1` at the origin. -/
@[simp, grind =]
theorem testFun1_zero : testFun1 0 = 0 := by simp [testFun1_def]

/-- Half-angle hyperbolic tangent identity $\sinh x / (1 + \cosh x) = \tanh(x / 2)$ for all
$x \in \mathbb{R}$. -/
theorem testFun1_eq_tanh_div_two (x : ℝ) : testFun1 x = Real.tanh (x / 2) := by
  rw [testFun1_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq,
    Real.cosh_eq]
  set e : ℝ := Real.exp (x / 2)
  have he_pos : 0 < e := Real.exp_pos (x / 2)
  have hex : Real.exp x = e ^ 2 := by
    dsimp [e]; rw [sq, ← Real.exp_add]; ring_nf
  have henx : Real.exp (-x) = (e ^ 2)⁻¹ := by rw [Real.exp_neg, hex]
  have henh : Real.exp (-(x / 2)) = e⁻¹ := Real.exp_neg (x / 2)
  rw [hex, henx, henh]
  have hd1 : 1 + (e ^ 2 + (e ^ 2)⁻¹) / 2 ≠ 0 := by positivity
  have hd2 : (e + e⁻¹) / 2 ≠ 0 := by positivity
  field_simp [he_pos.ne', hd1, hd2]
  ring

/-- Global $C^\infty$ smoothness of `testFun1` on $\mathbb{R}$. -/
theorem contDiff_testFun1 : ContDiff ℝ ⊤ testFun1 := by
  have hfn : testFun1 = fun x ↦ Real.sinh x / (1 + Real.cosh x) := funext testFun1_def
  rw [hfn]
  exact Real.contDiff_sinh.div (contDiff_const.add Real.contDiff_cosh) fun x ↦ by
    linarith [Real.cosh_pos x]

/-- Smooth oscillatory trigonometric benchmark function
$f_2(x) = \sin(x / 2) - 2 \cos x + 4 \sin(\pi x)$ on $[-4, 4]$. -/
noncomputable def testFun2 (x : ℝ) : ℝ :=
  Real.sin (x / 2) - 2 * Real.cos x + 4 * Real.sin (Real.pi * x)

/-- Definitional formula for `testFun2`. -/
theorem testFun2_def (x : ℝ) :
    testFun2 x = Real.sin (x / 2) - 2 * Real.cos x + 4 * Real.sin (Real.pi * x) := by rfl

/-- Evaluation of `testFun2` at $x = 0$. -/
@[simp, grind =]
theorem testFun2_zero : testFun2 0 = -2 := by simp [testFun2_def]

/-- Global $C^\infty$ smoothness of `testFun2` on $\mathbb{R}$. -/
theorem contDiff_testFun2 : ContDiff ℝ ⊤ testFun2 := by
  have hfn : testFun2 = fun x ↦ Real.sin (x / 2) - 2 * Real.cos x + 4 * Real.sin (Real.pi * x) :=
    funext testFun2_def
  rw [hfn]
  exact ((Real.contDiff_sin.comp (contDiff_id.div_const 2)).sub
    (contDiff_const.mul Real.contDiff_cos)).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- Smooth Gaussian-plus-quadratic benchmark function $f_3(x) = 10 e^{-x^2} + x^2$ on $[-3, 3]$. -/
noncomputable def testFun3 (x : ℝ) : ℝ :=
  10 * Real.exp (-x ^ 2) + x ^ 2

/-- Definitional formula for `testFun3`. -/
theorem testFun3_def (x : ℝ) : testFun3 x = 10 * Real.exp (-x ^ 2) + x ^ 2 := by rfl

/-- Evaluation of `testFun3` at $x = 0$. -/
@[simp, grind =]
theorem testFun3_zero : testFun3 0 = 10 := by simp [testFun3_def]

/-- Global $C^\infty$ smoothness of `testFun3` on $\mathbb{R}$. -/
theorem contDiff_testFun3 : ContDiff ℝ ⊤ testFun3 := by
  have hfn : testFun3 = fun x ↦ 10 * Real.exp (-x ^ 2) + x ^ 2 := funext testFun3_def
  rw [hfn]
  exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)).add
    (contDiff_id.pow 2)

/-- Classical Runge benchmark function $f_4(x) = 1 / (1 + 25 x^2)$ on $[-1, 1]$. -/
noncomputable def testFun4 (x : ℝ) : ℝ :=
  1 / (1 + 25 * x ^ 2)

/-- Definitional formula for `testFun4`. -/
theorem testFun4_def (x : ℝ) : testFun4 x = 1 / (1 + 25 * x ^ 2) := by rfl

/-- Peak value `testFun4 0 = 1` at the origin. -/
@[simp, grind =]
theorem testFun4_zero : testFun4 0 = 1 := by simp [testFun4_def]

/-- Global $C^\infty$ smoothness of the Runge function `testFun4` on $\mathbb{R}$. -/
theorem contDiff_testFun4 : ContDiff ℝ ⊤ testFun4 := by
  have hfn : testFun4 = fun x ↦ 1 / (1 + 25 * x ^ 2) := funext testFun4_def
  rw [hfn]
  exact contDiff_const.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    fun x ↦ by positivity

/-- Piecewise-linear-and-step Gibbs benchmark function $f_5$ on $[0, 1]$:
$f_5(x) = \frac{10}{3} x$ for $x \le 3 / 10$, $1$ for $3 / 10 < x \le 6 / 10$, and $0$ for
$x > 6 / 10$. -/
noncomputable def testFun5 (x : ℝ) : ℝ :=
  if x ≤ 3 / 10 then (10 / 3 : ℝ) * x else if x ≤ 6 / 10 then 1 else 0

/-- Definitional formula for `testFun5`. -/
theorem testFun5_def (x : ℝ) :
    testFun5 x = if x ≤ 3 / 10 then (10 / 3 : ℝ) * x else if x ≤ 6 / 10 then 1 else 0 := by rfl

/-- Vanishing of `testFun5` at $x = 0$. -/
@[simp, grind =]
theorem testFun5_zero : testFun5 0 = 0 := by norm_num [testFun5_def]

/-- Ramp branch `testFun5 x = (10 / 3) * x` for $x \le 3 / 10$. -/
theorem testFun5_of_le_three_tenths {x : ℝ} (hx : x ≤ 3 / 10) :
    testFun5 x = (10 / 3 : ℝ) * x := by
  rw [testFun5_def, ite_eq_left hx]

/-- Plateau branch `testFun5 x = 1` for $x \in (3 / 10, 6 / 10]$. -/
theorem testFun5_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (3 / 10 : ℝ) (6 / 10)) :
    testFun5 x = 1 := by
  rw [testFun5_def, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]

/-- Plateau branch `testFun5 x = 1` on the closed interval $[3 / 10, 6 / 10]$. -/
theorem testFun5_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (3 / 10 : ℝ) (6 / 10)) :
    testFun5 x = 1 := by
  rw [testFun5_def]
  split_ifs with h1
  · rw [le_antisymm h1 hx.1]; norm_num
  · rfl
  · linarith [hx.2]

/-- Zero branch `testFun5 x = 0` for $x > 6 / 10$. -/
theorem testFun5_of_gt_six_tenths {x : ℝ} (hx : 6 / 10 < x) :
    testFun5 x = 0 := by
  have h1 : ¬ (x ≤ 3 / 10) := by linarith
  have h2 : ¬ (x ≤ 6 / 10) := not_le.mpr hx
  rw [testFun5_def, ite_eq_right h1, ite_eq_right h2]

/-- Continuity of `testFun5` across the corner $x = 3 / 10$ on $[0, 6 / 10]$. -/
theorem continuousOn_testFun5_Icc : ContinuousOn testFun5 (Icc 0 (6 / 10)) := by
  have heq : EqOn testFun5 (fun x : ℝ ↦ min ((10 / 3 : ℝ) * x) 1) (Icc 0 (6 / 10)) :=
    fun x hx ↦ by
      rw [testFun5_def]
      split_ifs with h1
      · exact (min_eq_left (by linarith)).symm
      · exact (min_eq_right (by linarith)).symm
      · linarith [hx.2]
  exact ((continuous_const.mul continuous_id).min continuous_const).continuousOn.congr heq

/-- Jump discontinuity of `testFun5` at $x = 6 / 10$ (jumping from $1$ on the left to $0$ on the
right). -/
theorem not_continuousAt_testFun5 : ¬ ContinuousAt testFun5 (6 / 10) := by
  intro hcont
  have hval : testFun5 (6 / 10) = 1 := testFun5_of_mem_Ioc ⟨by norm_num, le_rfl⟩
  have hlim1 : Tendsto testFun5 (𝓝[>] (6 / 10)) (𝓝 1) := by
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto testFun5 (𝓝[>] (6 / 10)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 6 / 10 < x)
    exact (testFun5_of_gt_six_tenths hx).symm
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hlim0
  norm_num at heq

/-- Piecewise analytic Gibbs benchmark function $f_6$ on $[-1, 1]$:
$f_6(x) = \sin x$ for $x < 0$, $\cos x$ for $x > 0$, and $0$ at $x = 0$. -/
noncomputable def testFun6 (x : ℝ) : ℝ :=
  if x < 0 then Real.sin x else if 0 < x then Real.cos x else 0

/-- Definitional formula for `testFun6`. -/
theorem testFun6_def (x : ℝ) :
    testFun6 x = if x < 0 then Real.sin x else if 0 < x then Real.cos x else 0 := by rfl

/-- Value `testFun6 0 = 0` at the jump point $x = 0$. -/
@[simp, grind =]
theorem testFun6_zero : testFun6 0 = 0 := by simp [testFun6_def]

/-- Negative branch `testFun6 x = Real.sin x` for $x < 0$. -/
theorem testFun6_of_neg {x : ℝ} (hx : x < 0) : testFun6 x = Real.sin x := by
  rw [testFun6_def, ite_eq_left hx]

/-- Positive branch `testFun6 x = Real.cos x` for $x > 0$. -/
theorem testFun6_of_pos {x : ℝ} (hx : 0 < x) : testFun6 x = Real.cos x := by
  rw [testFun6_def, ite_eq_right (not_lt_of_gt hx), ite_eq_left hx]

/-- Left-hand limit $\lim_{x \to 0^-} f_6(x) = 0$. -/
theorem tendsto_testFun6_nhdsLT_zero : Tendsto testFun6 (𝓝[<] 0) (𝓝 0) := by
  have hsin : Tendsto Real.sin (𝓝[<] 0) (𝓝 0) := by
    simpa [Real.sin_zero] using
      (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hsin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
  exact (testFun6_of_neg hx).symm

/-- Right-hand limit $\lim_{x \to 0^+} f_6(x) = 1$. -/
theorem tendsto_testFun6_nhdsGT_zero : Tendsto testFun6 (𝓝[>] 0) (𝓝 1) := by
  have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hcos.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (testFun6_of_pos hx).symm

/-- Jump discontinuity of `testFun6` at $x = 0$. -/
theorem not_continuousAt_testFun6_zero : ¬ ContinuousAt testFun6 0 := by
  intro hcont
  have hlim0 : Tendsto testFun6 (𝓝[>] 0) (𝓝 0) := by
    simpa [testFun6_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 tendsto_testFun6_nhdsGT_zero
  norm_num at heq

/-- Every $C^3$ function $f : \mathbb{R} \to \mathbb{R}$ has a Lipschitz second derivative on any
compact interval $[a, b]$. -/
theorem exists_lipschitzOnWith_deriv2_of_contDiff {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) :
    ∃ L : ℝ≥0, LipschitzOnWith L (deriv (deriv f)) (Icc a b) := by
  have hf1 : ContDiff ℝ 2 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf1).2.2
  obtain ⟨hdiff, hcont⟩ := contDiff_one_iff_deriv.mp hf2
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
    (continuous_nnNorm.comp hcont).continuousOn
  exact ⟨L, (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le (fun t _ ↦ hdiff t)
    fun t ht ↦ hL (mem_image_of_mem _ ht)⟩

/-- Uniform $O(h^2)$ convergence of `rthQuasiInterp` on $[-3, 3]$ for the smooth hyperbolic
benchmark function `testFun1` across all strictly increasing partitions and all shape parameters
$0 < c \le 2\,\mathrm{meshStep}\,x$. -/
theorem quadratic_convergence_testFun1 :
    ∃ k > 0, ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      StrictMono x → x 0 = -3 → x (Fin.last n) = 3 →
      ∀ {c : ℝ} (hc : 0 < c), c ≤ 2 * meshStep x →
        ‖restrictIccContinuousMap (-3) 3 contDiff_testFun1.continuous.continuousOn -
            restrictIccContinuousMap (-3) 3
              (contDiff_rthQuasiInterp hc.ne' x testFun1).continuous.continuousOn‖ ≤
          k * (meshStep x) ^ 2 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, |testFun1 t - rthQuasiInterp c x testFun1 t| ≤
          k * (meshStep x) ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_deriv2_of_contDiff (a := -3) (b := 3)
    (contDiff_testFun1.of_le le_top)
  exact exists_quadratic_error_bound_of_lipschitz_deriv2 (by norm_num) 2
    ((contDiff_testFun1.of_le le_top).contDiffOn) hL

/-- Uniform $O(h^2)$ convergence of `rthQuasiInterp` on $[-4, 4]$ for the oscillatory benchmark
function `testFun2` across all strictly increasing partitions and all shape parameters
$0 < c \le 2\,\mathrm{meshStep}\,x$. -/
theorem quadratic_convergence_testFun2 :
    ∃ k > 0, ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      StrictMono x → x 0 = -4 → x (Fin.last n) = 4 →
      ∀ {c : ℝ} (hc : 0 < c), c ≤ 2 * meshStep x →
        ‖restrictIccContinuousMap (-4) 4 contDiff_testFun2.continuous.continuousOn -
            restrictIccContinuousMap (-4) 4
              (contDiff_rthQuasiInterp hc.ne' x testFun2).continuous.continuousOn‖ ≤
          k * (meshStep x) ^ 2 ∧
        ∀ t ∈ Icc (-4 : ℝ) 4, |testFun2 t - rthQuasiInterp c x testFun2 t| ≤
          k * (meshStep x) ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_deriv2_of_contDiff (a := -4) (b := 4)
    (contDiff_testFun2.of_le le_top)
  exact exists_quadratic_error_bound_of_lipschitz_deriv2 (by norm_num) 2
    ((contDiff_testFun2.of_le le_top).contDiffOn) hL

/-- Uniform $O(h^2)$ convergence of `rthQuasiInterp` on $[-3, 3]$ for the Gaussian-plus-quadratic
benchmark function `testFun3` across all strictly increasing partitions and all shape parameters
$0 < c \le 2\,\mathrm{meshStep}\,x$. -/
theorem quadratic_convergence_testFun3 :
    ∃ k > 0, ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      StrictMono x → x 0 = -3 → x (Fin.last n) = 3 →
      ∀ {c : ℝ} (hc : 0 < c), c ≤ 2 * meshStep x →
        ‖restrictIccContinuousMap (-3) 3 contDiff_testFun3.continuous.continuousOn -
            restrictIccContinuousMap (-3) 3
              (contDiff_rthQuasiInterp hc.ne' x testFun3).continuous.continuousOn‖ ≤
          k * (meshStep x) ^ 2 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, |testFun3 t - rthQuasiInterp c x testFun3 t| ≤
          k * (meshStep x) ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_deriv2_of_contDiff (a := -3) (b := 3)
    (contDiff_testFun3.of_le le_top)
  exact exists_quadratic_error_bound_of_lipschitz_deriv2 (by norm_num) 2
    ((contDiff_testFun3.of_le le_top).contDiffOn) hL

/-- Uniform $O(h^2)$ convergence of `rthQuasiInterp` on $[-1, 1]$ for the Runge benchmark function
`testFun4` across all strictly increasing partitions and all shape parameters
$0 < c \le 2\,\mathrm{meshStep}\,x$. -/
theorem quadratic_convergence_testFun4 :
    ∃ k > 0, ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      StrictMono x → x 0 = -1 → x (Fin.last n) = 1 →
      ∀ {c : ℝ} (hc : 0 < c), c ≤ 2 * meshStep x →
        ‖restrictIccContinuousMap (-1) 1 contDiff_testFun4.continuous.continuousOn -
            restrictIccContinuousMap (-1) 1
              (contDiff_rthQuasiInterp hc.ne' x testFun4).continuous.continuousOn‖ ≤
          k * (meshStep x) ^ 2 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, |testFun4 t - rthQuasiInterp c x testFun4 t| ≤
          k * (meshStep x) ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_deriv2_of_contDiff (a := -1) (b := 1)
    (contDiff_testFun4.of_le le_top)
  exact exists_quadratic_error_bound_of_lipschitz_deriv2 (by norm_num) 2
    ((contDiff_testFun4.of_le le_top).contDiffOn) hL

end Papers.arxiv_2106_05714
