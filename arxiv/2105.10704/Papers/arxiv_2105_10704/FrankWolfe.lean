module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Hosseini, Vijay V. Vazirani,
   "Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
   Arrow-Debreu", arXiv:2105.10704, https://arxiv.org/abs/2105.10704. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2105_10704.CuttingPlane
public import Papers.arxiv_2105_10704.LinearModels
public import Papers.arxiv_2105_10704.NashBargaining

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frank–Wolfe Algorithm for *1LAD* and *2LF* and Sublinear $O(1/t)$ Convergence

Formalization of Section 5.2 (Algorithm 2 `pseudo-code-frank-wolfe`, Theorem 6 `thm.fw-rate`,
duality gap `eq:gap-fw`, and the *2LF* extension) of Hosseini and Vazirani,
*Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
Arrow-Debreu* (`arXiv:2105.10704`, `main.tex:815-869`).

## Main definitions

* `Papers.arxiv_2105_10704.matrixInner`, `fwGrad`, `fwGradTwoSided`: Frobenius inner product
  and gradients of the *1LAD* (`main.tex:833`) and *2LF* (`main.tex:867`) convex objectives.
* `Papers.arxiv_2105_10704.IsFrankWolfeRun` and `IsFrankWolfeTwoSidedRun`: execution traces
  of Algorithm 2 (`pseudo-code-frank-wolfe`, `main.tex:830-849`) using integral permutation
  atoms and exact line search on *1LAD* and *2LF*.

## Main results

* `Papers.arxiv_2105_10704.exists_permMatrix_isMaxOn_linear`: by Birkhoff–von Neumann,
  every linear maximization over the matching polyhedron $\mathcal{X}$ is attained at an
  integral permutation matrix (`main.tex:826-828, 834-837`).
* `Papers.arxiv_2105_10704.fw_no_integral_strictly_feasible_start_counterexample`: public
  counterexample witnessing that feasible *1LF*/*1LAD* instances need not admit a strictly
  feasible integral perfect matching (`main.tex:831`).
* `Papers.arxiv_2105_10704.exists_frankWolfeRun` and `fw_iterate_convex_comb`: constructive
  existence of Algorithm 2 runs from any strictly feasible fractional matching $x^{(0)}$, with
  every iterate $x^{(t)}$ represented as a convex combination of $x^{(0)}$ and $t$ integral
  permutation atoms.
* `Papers.arxiv_2105_10704.fw_duality_gap_le` and `fw_twoSided_duality_gap_le`: Frank–Wolfe
  duality gap upper bounds (`eq:gap-fw`, `main.tex:858-862`).
* `Papers.arxiv_2105_10704.thm_fw_sublinear_rate` and `thm_fw_twoSided_sublinear_rate`:
  unconditional $O(1/t)$ objective convergence and $O(1/\sqrt{t})$ utility convergence
  (Theorem 6 `thm.fw-rate`, `main.tex:853-856`, and *2LF* extension `main.tex:865-867`).
* `Papers.arxiv_2105_10704.fw_nondegenerate_witness`: concrete 2-agent *1LAD* and *2LF*
  witnesses satisfying all hypotheses of both convergence theorems.
-/

public section

namespace Papers.arxiv_2105_10704

open scoped BigOperators

/-! ### Generic Line Search, Smoothness Descent, and Sublinear Recurrence Lemmas -/

section GenericFWAnalysis

/-- Elementary 1D superlevel-compactness existence of exact line search for a log-sum objective
$\phi(\gamma) = \sum_i \log((1 - \gamma) a_i + \gamma b_i)$ over $[0, 1]$ with $a_i > 0$. -/
private theorem exists_lineSearch_max_logSum {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) :
    ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      (∀ i, 0 < (1 - γ) * a i + γ * b i) ∧
      ∀ γ' ∈ Set.Icc (0 : ℝ) 1, (∀ i, 0 < (1 - γ') * a i + γ' * b i) →
        ∑ i : ι, Real.log ((1 - γ') * a i + γ' * b i) ≤
          ∑ i : ι, Real.log ((1 - γ) * a i + γ * b i) := by
  classical
  by_cases hι : Nonempty ι
  · let φ : ℝ → ℝ := fun γ ↦ ∑ i : ι, Real.log ((1 - γ) * a i + γ * b i)
    let B : ℝ := 1 + ∑ i : ι, (|a i| + |b i|)
    have hB_ge1 : 1 ≤ B := by
      dsimp only [B]
      have hnn : 0 ≤ ∑ i : ι, (|a i| + |b i|) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    have hval_le_B : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ i : ι, (1 - γ) * a i + γ * b i ≤ B := by
      intro γ hγ i
      have h1 : (1 - γ) * a i ≤ |a i| := by
        calc
          (1 - γ) * a i ≤ (1 - γ) * |a i| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hγ.2)
          _ ≤ 1 * |a i| := mul_le_mul_of_nonneg_right (by linarith [hγ.1]) (abs_nonneg _)
          _ = |a i| := one_mul _
      have h2 : γ * b i ≤ |b i| := by
        calc
          γ * b i ≤ γ * |b i| := mul_le_mul_of_nonneg_left (le_abs_self _) hγ.1
          _ ≤ 1 * |b i| := mul_le_mul_of_nonneg_right hγ.2 (abs_nonneg _)
          _ = |b i| := one_mul _
      have h3 : |a i| + |b i| ≤ ∑ j : ι, (|a j| + |b j|) :=
        Finset.single_le_sum (f := fun j : ι ↦ |a j| + |b j|)
          (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      dsimp only [B]; linarith
    let δ : ℝ := Real.exp (φ 0 - ((Fintype.card ι : ℝ) - 1) * Real.log B)
    have hδ_pos : 0 < δ := Real.exp_pos _
    have hmargin : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
        (∀ i, 0 < (1 - γ) * a i + γ * b i) → φ 0 ≤ φ γ →
        ∀ i, δ ≤ (1 - γ) * a i + γ * b i := by
      intro γ hγ hpos hge i
      have hlog_le : ∀ j : ι, Real.log ((1 - γ) * a j + γ * b j) ≤ Real.log B := fun j ↦
        Real.log_le_log (hpos j) (hval_le_B γ hγ j)
      have hrest : ∑ j ∈ Finset.univ.erase i, Real.log ((1 - γ) * a j + γ * b j) ≤
          ((Fintype.card ι : ℝ) - 1) * Real.log B := by
        calc
          ∑ j ∈ Finset.univ.erase i, Real.log ((1 - γ) * a j + γ * b j) ≤
              ∑ _j ∈ Finset.univ.erase i, Real.log B := Finset.sum_le_sum fun j _ ↦ hlog_le j
          _ = ((Finset.univ.erase i).card : ℝ) * Real.log B := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((Fintype.card ι : ℝ) - 1) * Real.log B := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
            have h1 : 1 ≤ Fintype.card ι := Finset.one_le_card.mpr ⟨i, Finset.mem_univ i⟩
            rw [Nat.cast_sub h1, Nat.cast_one]
      have hsplit : φ γ = Real.log ((1 - γ) * a i + γ * b i) +
          ∑ j ∈ Finset.univ.erase i, Real.log ((1 - γ) * a j + γ * b j) := by
        dsimp only [φ]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hlog_i : φ 0 - ((Fintype.card ι : ℝ) - 1) * Real.log B ≤
          Real.log ((1 - γ) * a i + γ * b i) := by linarith
      have hexp := Real.exp_le_exp.mpr hlog_i
      rwa [Real.exp_log (hpos i)] at hexp
    let S : Set ℝ := {γ ∈ Set.Icc (0 : ℝ) 1 | ∀ i, δ ≤ (1 - γ) * a i + γ * b i}
    have h0_mem : (0 : ℝ) ∈ S :=
      ⟨⟨le_rfl, zero_le_one⟩, hmargin 0 ⟨le_rfl, zero_le_one⟩
        (fun i ↦ by simpa using ha i) le_rfl⟩
    have hS_comp : IsCompact S := by
      have hcl : IsClosed {γ : ℝ | ∀ i, δ ≤ (1 - γ) * a i + γ * b i} := by
        have heq : {γ : ℝ | ∀ i, δ ≤ (1 - γ) * a i + γ * b i} =
            ⋂ i : ι, {γ : ℝ | δ ≤ (1 - γ) * a i + γ * b i} := by ext γ; simp
        rw [heq]
        exact isClosed_iInter fun i ↦ isClosed_le continuous_const
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
      exact isCompact_Icc.inter_right hcl
    have hφ_cont : ContinuousOn φ S := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      have hlin : Continuous (fun γ : S ↦ (1 - (γ : ℝ)) * a i + (γ : ℝ) * b i) :=
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      exact hlin.log fun γ ↦ ne_of_gt (lt_of_lt_of_le hδ_pos (γ.2.2 i))
    rcases hS_comp.exists_isMaxOn ⟨0, h0_mem⟩ hφ_cont with ⟨γstar, hγstar_S, hγstar_max⟩
    refine ⟨γstar, hγstar_S.1, fun i ↦ lt_of_lt_of_le hδ_pos (hγstar_S.2 i), ?_⟩
    intro γ' hγ'_Icc hγ'_pos
    by_cases hge : φ 0 ≤ φ γ'
    · exact hγstar_max ⟨hγ'_Icc, hmargin γ' hγ'_Icc hγ'_pos hge⟩
    · exact le_trans (le_of_not_ge hge) (hγstar_max h0_mem)
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun i ↦ False.elim (hι ⟨i⟩), fun _ _ _ ↦ ?_⟩
    have : IsEmpty ι := not_nonempty_iff.mp hι
    simp

/-- Elementary 1D quadratic lower bound for `t ↦ Real.log (a + t * d)` on `[0, γ]`:
when $a \ge \delta > 0$, $|d| \le D$, and $0 \le \gamma \le \delta / (2 D)$,
$\log(a + \gamma d) \ge \log a + \gamma (d / a) - (D^2 / \delta^2) \gamma^2$. -/
private theorem log_taylor_lower_1d {a d δ D γ : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (ha : δ ≤ a) (hd : |d| ≤ D) (hγ0 : 0 ≤ γ) (hγ_le : γ ≤ δ / (2 * D)) :
    δ / 2 ≤ a + γ * d ∧
    Real.log a + γ * (d / a) - (D ^ 2 / δ ^ 2) * γ ^ 2 ≤ Real.log (a + γ * d) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hδ ha
  have hpos_t : ∀ t ∈ Set.Icc (0 : ℝ) γ, δ / 2 ≤ a + t * d := by
    intro t ht
    have htd : -D ≤ d := (abs_le.mp hd).1
    have h1 : -(t * D) ≤ t * d := by nlinarith [ht.1]
    have h2 : t * D ≤ δ / 2 := by
      have hle : t ≤ δ / (2 * D) := le_trans ht.2 hγ_le
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hD)
      have hR : δ / (2 * D) * D = δ / 2 := by field_simp
      linarith
    linarith
  refine ⟨hpos_t γ ⟨hγ0, le_rfl⟩, ?_⟩
  let g : ℝ → ℝ := fun t ↦ Real.log (a + t * d) - Real.log a - t * (d / a) + (D ^ 2 / δ ^ 2) * t ^ 2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) γ,
      HasDerivAt g (d / (a + t * d) - d / a + 2 * (D ^ 2 / δ ^ 2) * t) t := by
    intro t ht
    have harg_pos : 0 < a + t * d := lt_of_lt_of_le (by linarith) (hpos_t t ht)
    have h1 : HasDerivAt (fun s : ℝ ↦ a + s * d) d t := by
      simpa using ((hasDerivAt_id t).mul_const d).const_add a
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (a + s * d)) (d / (a + t * d)) t :=
      h1.log (ne_of_gt harg_pos)
    have h3 : HasDerivAt (fun s : ℝ ↦ s * (d / a)) (d / a) t := by
      simpa using (hasDerivAt_id t).mul_const (d / a)
    have h4 : HasDerivAt (fun s : ℝ ↦ (D ^ 2 / δ ^ 2) * s ^ 2) (2 * (D ^ 2 / δ ^ 2) * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (D ^ 2 / δ ^ 2)).congr_deriv (by norm_num; ring)
    exact (((h2.sub (hasDerivAt_const t (Real.log a))).sub h3).add h4).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) γ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 γ) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) γ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv]
      have harg_ge : δ / 2 ≤ a + t * d := hpos_t t ht_mem
      have harg_pos : 0 < a + t * d := by linarith
      have hrewrite : d / (a + t * d) - d / a + 2 * (D ^ 2 / δ ^ 2) * t =
          t * (2 * (D ^ 2 / δ ^ 2) - d ^ 2 / (a * (a + t * d))) := by
        have ha_ne : a ≠ 0 := ne_of_gt ha_pos
        have harg_ne : a + t * d ≠ 0 := ne_of_gt harg_pos
        have hdiff_eq : d / (a + t * d) - d / a = -(t * d ^ 2) / (a * (a + t * d)) := by
          rw [div_sub_div _ _ harg_ne ha_ne]
          congr 1 <;> ring
        rw [hdiff_eq]
        ring
      rw [hrewrite]
      refine mul_nonneg (le_of_lt ht.1) (sub_nonneg.mpr ?_)
      have hd_sq : d ^ 2 ≤ D ^ 2 := by
        have habs : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
        rw [habs]
        exact sq_le_sq' (by linarith [abs_nonneg d]) hd
      have hden_ge : δ ^ 2 / 2 ≤ a * (a + t * d) := by nlinarith
      have hden_pos : 0 < δ ^ 2 / 2 := by positivity
      calc
        d ^ 2 / (a * (a + t * d)) ≤ D ^ 2 / (a * (a + t * d)) :=
          div_le_div_of_nonneg_right hd_sq (le_of_lt (mul_pos ha_pos harg_pos))
        _ ≤ D ^ 2 / (δ ^ 2 / 2) := div_le_div_of_nonneg_left (sq_nonneg D) hden_pos hden_ge
        _ = 2 * (D ^ 2 / δ ^ 2) := by ring
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hmono (Set.left_mem_Icc.mpr hγ0) (Set.right_mem_Icc.mpr hγ0) hγ0
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- Multivariate quadratic lower bound along a line segment for a log-sum objective. -/
private theorem logSum_taylor_lower {ι : Type*} [Fintype ι] {a b : ι → ℝ} {δ D γ : ℝ}
    (hδ : 0 < δ) (hD : 0 < D) (ha : ∀ i, δ ≤ a i) (hdiff : ∀ i, |b i - a i| ≤ D)
    (hγ0 : 0 ≤ γ) (hγ_le : γ ≤ δ / (2 * D)) :
    (∀ i, δ / 2 ≤ (1 - γ) * a i + γ * b i) ∧
    (∑ i : ι, Real.log (a i)) + γ * (∑ i : ι, (b i - a i) / a i) -
      ((Fintype.card ι : ℝ) * D ^ 2 / δ ^ 2) * γ ^ 2 ≤
      ∑ i : ι, Real.log ((1 - γ) * a i + γ * b i) := by
  have hrew : ∀ i : ι, (1 - γ) * a i + γ * b i = a i + γ * (b i - a i) := fun i ↦ by ring
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hrew i]
    exact (log_taylor_lower_1d hδ hD (ha i) (hdiff i) hγ0 hγ_le).1
  · have hsum : ∑ i : ι, (Real.log (a i) + γ * ((b i - a i) / a i) - (D ^ 2 / δ ^ 2) * γ ^ 2) ≤
        ∑ i : ι, Real.log ((1 - γ) * a i + γ * b i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hrew i]
      exact (log_taylor_lower_1d hδ hD (ha i) (hdiff i) hγ0 hγ_le).2
    have hlhs : ∑ i : ι, (Real.log (a i) + γ * ((b i - a i) / a i) - (D ^ 2 / δ ^ 2) * γ ^ 2) =
        (∑ i : ι, Real.log (a i)) + γ * (∑ i : ι, (b i - a i) / a i) -
          ((Fintype.card ι : ℝ) * D ^ 2 / δ ^ 2) * γ ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    linarith

/-- Standard Frank–Wolfe $O(1/t)$ recurrence lemma: if $0 \le h_t$ and
$h_{t+1} \le (1 - \gamma) h_t + C_L \gamma^2$ for all $\gamma \in [0, \bar{\gamma}]$
with $0 < \bar{\gamma} \le 1$, then $h_t \le K / (t + t_0)$ for explicit $K > 0$, $t_0 \ge 1$. -/
private theorem fw_recurrence_rate {h : ℕ → ℝ} {γbar CL : ℝ}
    (hγbar_pos : 0 < γbar) (hγbar_le : γbar ≤ 1) (hCL_nn : 0 ≤ CL)
    (hh_nn : ∀ t, 0 ≤ h t)
    (hstep : ∀ t, ∀ γ ∈ Set.Icc (0 : ℝ) γbar, h (t + 1) ≤ (1 - γ) * h t + CL * γ ^ 2) :
    ∃ K > 0, ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, h t ≤ K / ((t : ℝ) + t₀) := by
  let t₀ : ℕ := Nat.ceil (2 / γbar) + 2
  have ht₀_ge1 : 1 ≤ t₀ := by dsimp only [t₀]; omega
  have ht₀_ge_2γ : 2 / γbar ≤ (t₀ : ℝ) := by
    have h1 : 2 / γbar ≤ (Nat.ceil (2 / γbar) : ℝ) := Nat.le_ceil _
    have h2 : (t₀ : ℝ) = (Nat.ceil (2 / γbar) : ℝ) + 2 := by dsimp only [t₀]; push_cast; rfl
    linarith
  let K : ℝ := max ((t₀ : ℝ) * h 0) (4 * CL) + 1
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ (t₀ : ℝ) * h 0 := mul_nonneg (Nat.cast_nonneg _) (hh_nn 0)
    have h2 : 0 ≤ max ((t₀ : ℝ) * h 0) (4 * CL) := le_trans h1 (le_max_left _ _)
    dsimp only [K]; linarith
  refine ⟨K, hK_pos, t₀, ht₀_ge1, fun t ↦ ?_⟩
  induction t with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ ht₀_pos]
    have h1 : (t₀ : ℝ) * h 0 ≤ K := by
      dsimp only [K]; linarith [le_max_left ((t₀ : ℝ) * h 0) (4 * CL)]
    linarith
  | succ t ih =>
    have hden_pos : (0 : ℝ) < (t : ℝ) + t₀ := by positivity
    have hden1_pos : (0 : ℝ) < (t : ℝ) + t₀ + 1 := by positivity
    let γ : ℝ := 2 / ((t : ℝ) + t₀)
    have hγ0 : 0 ≤ γ := by positivity
    have hγ_le_bar : γ ≤ γbar := by
      dsimp only [γ]
      rw [div_le_iff₀ hden_pos]
      have h1 : 2 ≤ γbar * (t₀ : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ hγbar_pos).mp ht₀_ge_2γ
      have h2 : 0 ≤ γbar * (t : ℝ) := mul_nonneg (le_of_lt hγbar_pos) (Nat.cast_nonneg _)
      linarith
    have hγ_le1 : γ ≤ 1 := le_trans hγ_le_bar hγbar_le
    have hrec := hstep t γ ⟨hγ0, hγ_le_bar⟩
    have h1m_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_le1
    have h4CL : 4 * CL ≤ K := by
      dsimp only [K]; linarith [le_max_right ((t₀ : ℝ) * h 0) (4 * CL)]
    have hstep1 : (1 - γ) * h t + CL * γ ^ 2 ≤
        (1 - γ) * (K / ((t : ℝ) + t₀)) + CL * γ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left ih h1m_nn) le_rfl
    have halg : (1 - γ) * (K / ((t : ℝ) + t₀)) + CL * γ ^ 2 ≤ K / (((t + 1 : ℕ) : ℝ) + t₀) := by
      have hcast : (((t + 1 : ℕ) : ℝ) + t₀) = (t : ℝ) + t₀ + 1 := by push_cast; ring
      rw [hcast]
      set s : ℝ := (t : ℝ) + t₀
      have hs_pos : 0 < s := hden_pos
      have hs1_pos : 0 < s + 1 := hden1_pos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs1_ne : s + 1 ≠ 0 := ne_of_gt hs1_pos
      have hL : (1 - 2 / s) * (K / s) + CL * (2 / s) ^ 2 =
          ((s - 2) * K + 4 * CL) / s ^ 2 := by field_simp; ring
      dsimp only [γ]
      rw [hL, div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs1_pos]
      nlinarith
    exact le_trans hrec (le_trans hstep1 halg)

end GenericFWAnalysis

/-! ### Matching Polyhedron Linear Maximization & Algorithm 2 for *1LAD* -/

section OneSidedFrankWolfe

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Frobenius inner product $\sum_{i, j} g_{ij} x_{ij}$ on `Matrix A A ℝ`. -/
def matrixInner (g x : Matrix A A ℝ) : ℝ :=
  ∑ i : A, ∑ j : A, g i j * x i j

omit [DecidableEq A] in
/-- Formula for `matrixInner`. -/
theorem matrixInner_apply (g x : Matrix A A ℝ) :
    matrixInner g x = ∑ i : A, ∑ j : A, g i j * x i j := by
  rfl

/-- **Integral atom theorem (`main.tex:826-828, 834-837`)**: by Birkhoff–von Neumann, every linear
objective `matrixInner g` over the matching polyhedron `doublyStochastic ℝ A` attains its maximum
at an integral permutation matrix `σ.permMatrix ℝ`. -/
theorem exists_permMatrix_isMaxOn_linear (g : Matrix A A ℝ) :
    ∃ σ : Equiv.Perm A,
      IsMaxOn (matrixInner g) (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (σ.permMatrix ℝ) := by
  rcases Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm A))
      (fun τ : Equiv.Perm A ↦ matrixInner g (τ.permMatrix ℝ)) Finset.univ_nonempty with
    ⟨σ, _, hσ_max⟩
  refine ⟨σ, fun x hx ↦ ?_⟩
  change matrixInner g x ≤ matrixInner g (σ.permMatrix ℝ)
  rcases exists_eq_sum_perm_of_mem_doublyStochastic hx with ⟨w, hw_nn, hw_sum, hw_eq⟩
  have hlin : matrixInner g x = ∑ τ : Equiv.Perm A, w τ * matrixInner g (τ.permMatrix ℝ) := by
    rw [← hw_eq, matrixInner_apply]
    have hswap : ∀ i j : A, g i j * (∑ τ : Equiv.Perm A, w τ • τ.permMatrix ℝ) i j =
        ∑ τ : Equiv.Perm A, w τ * (g i j * (τ.permMatrix ℝ) i j) := by
      intro i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by ring
    calc
      ∑ i : A, ∑ j : A, g i j * (∑ τ : Equiv.Perm A, w τ • τ.permMatrix ℝ) i j =
          ∑ i : A, ∑ j : A, ∑ τ : Equiv.Perm A, w τ * (g i j * (τ.permMatrix ℝ) i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hswap i j
      _ = ∑ i : A, ∑ τ : Equiv.Perm A, ∑ j : A, w τ * (g i j * (τ.permMatrix ℝ) i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ τ : Equiv.Perm A, ∑ i : A, ∑ j : A, w τ * (g i j * (τ.permMatrix ℝ) i j) :=
        Finset.sum_comm
      _ = ∑ τ : Equiv.Perm A, w τ * matrixInner g (τ.permMatrix ℝ) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [matrixInner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  rw [hlin]
  calc
    ∑ τ : Equiv.Perm A, w τ * matrixInner g (τ.permMatrix ℝ) ≤
        ∑ τ : Equiv.Perm A, w τ * matrixInner g (σ.permMatrix ℝ) :=
      Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hσ_max τ (Finset.mem_univ τ)) (hw_nn τ)
    _ = (∑ τ : Equiv.Perm A, w τ) * matrixInner g (σ.permMatrix ℝ) := (Finset.sum_mul ..).symm
    _ = matrixInner g (σ.permMatrix ℝ) := by rw [hw_sum, one_mul]

/-- Gradient matrix $g_{ij}(x) = \frac{\partial}{\partial x_{ij}} f(x) =
\frac{u_{ij}}{u_i(x) - c_i}$ of the *1LAD* objective (`main.tex:833`). -/
noncomputable def fwGrad (M : OneSidedLinearAD A) (x : Matrix A A ℝ) : Matrix A A ℝ :=
  Matrix.of fun i j ↦ M.u i j / (M.agentUtility x i - M.disagreement i)

/-- Formula for `fwGrad`. -/
theorem fwGrad_apply (M : OneSidedLinearAD A) (x : Matrix A A ℝ) (i j : A) :
    fwGrad M x i j = M.u i j / (M.agentUtility x i - M.disagreement i) := by
  rfl

/-- Frobenius inner product with `fwGrad M x` equals the utility-space directional derivative. -/
theorem matrixInner_fwGrad (M : OneSidedLinearAD A) (x y : Matrix A A ℝ) :
    matrixInner (fwGrad M x) y =
      ∑ i : A, logGrad M.disagreement (M.agentUtility x) i * M.agentUtility y i := by
  rw [matrixInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OneSidedLinearAD.agentUtility_apply, logGrad_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fwGrad_apply]
  ring

/-- Difference form of `matrixInner_fwGrad`. -/
theorem matrixInner_fwGrad_sub (M : OneSidedLinearAD A) (x y : Matrix A A ℝ) :
    matrixInner (fwGrad M x) (y - x) =
      ∑ i : A, logGrad M.disagreement (M.agentUtility x) i *
        (M.agentUtility y i - M.agentUtility x i) := by
  have hsub : matrixInner (fwGrad M x) (y - x) =
      matrixInner (fwGrad M x) y - matrixInner (fwGrad M x) x := by
    simp only [matrixInner_apply, Matrix.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub, matrixInner_fwGrad, matrixInner_fwGrad, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Frank–Wolfe duality gap bound (`eq:gap-fw`, `main.tex:858-862`)**: for any strictly feasible
$x$, any optimal $x^*$, and any atom $\hat{x} \in \mathcal{X}$ maximizing `matrixInner (fwGrad M x)`
over $\mathcal{X}$, $f(x^*) - f(x) \le \langle \nabla f(x), \hat{x} - x \rangle$. -/
theorem fw_duality_gap_le (M : OneSidedLinearAD A) {x xstar xhat : Matrix A A ℝ}
    (hx : M.IsStrictlyFeasible x) (hxstar : M.IsStrictlyFeasible xstar)
    (hxhat_max : IsMaxOn (matrixInner (fwGrad M x))
      (doublyStochastic ℝ A : Set (Matrix A A ℝ)) xhat) :
    M.cpObj xstar - M.cpObj x ≤ matrixInner (fwGrad M x) (xhat - x) := by
  have hx' := (OneSidedLinearAD.isStrictlyFeasible_iff M x).mp hx
  have hxstar' := (OneSidedLinearAD.isStrictlyFeasible_iff M xstar).mp hxstar
  have hcut := logObj_le_tangentCut hx'.2 hxstar'.2
  rw [tangentCut_apply, ← M.cpObj_eq_logObj, ← M.cpObj_eq_logObj] at hcut
  have h1 : ∑ i : A, logGrad M.disagreement (M.agentUtility x) i *
      (M.agentUtility xstar i - M.agentUtility x i) =
      matrixInner (fwGrad M x) (xstar - x) := (matrixInner_fwGrad_sub M x xstar).symm
  have h2 : matrixInner (fwGrad M x) xstar ≤ matrixInner (fwGrad M x) xhat := hxhat_max hxstar'.1
  have h3 : matrixInner (fwGrad M x) (xstar - x) ≤ matrixInner (fwGrad M x) (xhat - x) := by
    have ha : matrixInner (fwGrad M x) (xstar - x) =
        matrixInner (fwGrad M x) xstar - matrixInner (fwGrad M x) x := by
      simp only [matrixInner_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hb : matrixInner (fwGrad M x) (xhat - x) =
        matrixInner (fwGrad M x) xhat - matrixInner (fwGrad M x) x := by
      simp only [matrixInner_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  linarith

/-- **Algorithm 2 (`pseudo-code-frank-wolfe`, `main.tex:830-849`)**: execution trace on *1LAD*
starting from a strictly feasible fractional perfect matching $x^{(0)}$, computing an integral
permutation atom $\hat{x}^{(t)} = P_{\sigma^{(t)}}$ maximizing $\langle \nabla f(x^{(t)}), x
\rangle$ over $\mathcal{X}$, selecting step size $\gamma^{(t)} \in [0, 1]$ by exact line search,
and updating $x^{(t+1)} = (1 - \gamma^{(t)}) x^{(t)} + \gamma^{(t)} \hat{x}^{(t)}$. -/
def IsFrankWolfeRun (M : OneSidedLinearAD A) (xSeq : ℕ → Matrix A A ℝ)
    (σSeq : ℕ → Equiv.Perm A) (γSeq : ℕ → ℝ) : Prop :=
  M.IsStrictlyFeasible (xSeq 0) ∧
  ∀ t : ℕ,
    IsMaxOn (matrixInner (fwGrad M (xSeq t))) (doublyStochastic ℝ A : Set (Matrix A A ℝ))
      ((σSeq t).permMatrix ℝ) ∧
    γSeq t ∈ Set.Icc (0 : ℝ) 1 ∧
    M.IsStrictlyFeasible ((1 - γSeq t) • xSeq t + γSeq t • (σSeq t).permMatrix ℝ) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      M.IsStrictlyFeasible ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) →
      M.cpObj ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) ≤
        M.cpObj ((1 - γSeq t) • xSeq t + γSeq t • (σSeq t).permMatrix ℝ)) ∧
    xSeq (t + 1) = (1 - γSeq t) • xSeq t + γSeq t • (σSeq t).permMatrix ℝ

/-- Every iterate `xSeq t` of `IsFrankWolfeRun` is strictly feasible. -/
theorem IsFrankWolfeRun.isStrictlyFeasible {M : OneSidedLinearAD A}
    {xSeq : ℕ → Matrix A A ℝ} {σSeq : ℕ → Equiv.Perm A} {γSeq : ℕ → ℝ}
    (hrun : IsFrankWolfeRun M xSeq σSeq γSeq) (t : ℕ) :
    M.IsStrictlyFeasible (xSeq t) := by
  cases t with
  | zero => exact hrun.1
  | succ k =>
    have hk := hrun.2 k
    rw [hk.2.2.2.2]
    exact hk.2.2.1

/-- Objective values along `IsFrankWolfeRun` are nondecreasing:
`M.cpObj (xSeq t) ≤ M.cpObj (xSeq (t + 1))`. -/
theorem IsFrankWolfeRun.cpObj_mono {M : OneSidedLinearAD A}
    {xSeq : ℕ → Matrix A A ℝ} {σSeq : ℕ → Equiv.Perm A} {γSeq : ℕ → ℝ}
    (hrun : IsFrankWolfeRun M xSeq σSeq γSeq) (t : ℕ) :
    M.cpObj (xSeq t) ≤ M.cpObj (xSeq (t + 1)) := by
  have ht := hrun.2 t
  have h0_eq : (1 - (0 : ℝ)) • xSeq t + (0 : ℝ) • (σSeq t).permMatrix ℝ = xSeq t := by
    simp
  have h0_sf : M.IsStrictlyFeasible ((1 - (0 : ℝ)) • xSeq t + (0 : ℝ) • (σSeq t).permMatrix ℝ) := by
    rw [h0_eq]; exact hrun.isStrictlyFeasible t
  have hle := ht.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ h0_sf
  rw [h0_eq, ← ht.2.2.2.2] at hle
  exact hle

/-- Convex-combination representation (`main.tex:828`): every iterate `xSeq t` of Algorithm 2 is
a convex combination of `xSeq 0` and the first `t` integral permutation atoms. -/
theorem fw_iterate_convex_comb {M : OneSidedLinearAD A}
    {xSeq : ℕ → Matrix A A ℝ} {σSeq : ℕ → Equiv.Perm A} {γSeq : ℕ → ℝ}
    (hrun : IsFrankWolfeRun M xSeq σSeq γSeq) (t : ℕ) :
    ∃ (w₀ : ℝ) (w : Fin t → ℝ),
      0 ≤ w₀ ∧ (∀ k, 0 ≤ w k) ∧ w₀ + ∑ k : Fin t, w k = 1 ∧
      xSeq t = w₀ • xSeq 0 + ∑ k : Fin t, w k • (σSeq k.val).permMatrix ℝ := by
  induction t with
  | zero =>
    refine ⟨1, Fin.elim0, zero_le_one, fun k ↦ Fin.elim0 k, by simp, by simp⟩
  | succ t ih =>
    rcases ih with ⟨w₀, w, hw₀, hw, hsum, heq⟩
    have hγ := (hrun.2 t).2.1
    have hupd := (hrun.2 t).2.2.2.2
    let w' : Fin (t + 1) → ℝ := Fin.snoc (fun k : Fin t ↦ (1 - γSeq t) * w k) (γSeq t)
    refine ⟨(1 - γSeq t) * w₀, w', mul_nonneg (sub_nonneg.mpr hγ.2) hw₀, fun k ↦ ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [w', hγ.1]
      · simp [w', mul_nonneg (sub_nonneg.mpr hγ.2) (hw i)]
    · rw [Fin.sum_univ_castSucc]
      simp only [w', Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum]
      have : (1 - γSeq t) * w₀ + ((1 - γSeq t) * ∑ i : Fin t, w i + γSeq t) =
          (1 - γSeq t) * (w₀ + ∑ i : Fin t, w i) + γSeq t := by ring
      rw [this, hsum]; ring
    · rw [hupd, heq, Fin.sum_univ_castSucc]
      simp only [w', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
        smul_add, smul_smul, Finset.smul_sum]
      rw [← add_assoc]

/-- Constructive existence of an infinite Algorithm 2 run (`IsFrankWolfeRun`) from any strictly
feasible fractional perfect matching `x₀`. -/
theorem exists_frankWolfeRun (M : OneSidedLinearAD A) {x₀ : Matrix A A ℝ}
    (hx₀ : M.IsStrictlyFeasible x₀) :
    ∃ xSeq σSeq γSeq, xSeq 0 = x₀ ∧ IsFrankWolfeRun M xSeq σSeq γSeq := by
  have hstep_ex : ∀ x : Matrix A A ℝ, M.IsStrictlyFeasible x →
      ∃ (σ : Equiv.Perm A) (γ : ℝ),
        IsMaxOn (matrixInner (fwGrad M x)) (doublyStochastic ℝ A : Set (Matrix A A ℝ))
          (σ.permMatrix ℝ) ∧
        γ ∈ Set.Icc (0 : ℝ) 1 ∧
        M.IsStrictlyFeasible ((1 - γ) • x + γ • σ.permMatrix ℝ) ∧
        ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
          M.IsStrictlyFeasible ((1 - γ') • x + γ' • σ.permMatrix ℝ) →
          M.cpObj ((1 - γ') • x + γ' • σ.permMatrix ℝ) ≤
            M.cpObj ((1 - γ) • x + γ • σ.permMatrix ℝ) := by
    intro x hx
    have hx' := (OneSidedLinearAD.isStrictlyFeasible_iff M x).mp hx
    rcases exists_permMatrix_isMaxOn_linear (fwGrad M x) with ⟨σ, hσ_max⟩
    have hlin_u : ∀ γ : ℝ, ∀ i : A,
        M.agentUtility ((1 - γ) • x + γ • σ.permMatrix ℝ) i - M.disagreement i =
          (1 - γ) * (M.agentUtility x i - M.disagreement i) +
            γ * (M.agentUtility (σ.permMatrix ℝ) i - M.disagreement i) := by
      intro γ i
      simp only [OneSidedLinearAD.agentUtility_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      have : ∑ j : A, M.u i j * ((1 - γ) * x i j + γ * (σ.permMatrix ℝ) i j) =
          (1 - γ) * ∑ j : A, M.u i j * x i j +
            γ * ∑ j : A, M.u i j * (σ.permMatrix ℝ) i j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rcases exists_lineSearch_max_logSum
        (a := fun i ↦ M.agentUtility x i - M.disagreement i)
        (b := fun i ↦ M.agentUtility (σ.permMatrix ℝ) i - M.disagreement i)
        (fun i ↦ sub_pos.mpr (hx'.2 i)) with ⟨γ, hγ_Icc, hγ_pos, hγ_max⟩
    have hds_comb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsFractionalPerfectMatching ((1 - t) • x + t • σ.permMatrix ℝ) := fun t ht ↦
      convex_doublyStochastic hx'.1 permMatrix_mem_doublyStochastic (sub_nonneg.mpr ht.2) ht.1
        (by ring)
    refine ⟨σ, γ, hσ_max, hγ_Icc, ?_, ?_⟩
    · rw [OneSidedLinearAD.isStrictlyFeasible_iff]
      refine ⟨hds_comb γ hγ_Icc, fun i ↦ ?_⟩
      have hi := hγ_pos i
      rw [← hlin_u γ i] at hi
      linarith
    · intro γ' hγ'_Icc hγ'_sf
      have hγ'_pos : ∀ i, 0 < (1 - γ') * (M.agentUtility x i - M.disagreement i) +
          γ' * (M.agentUtility (σ.permMatrix ℝ) i - M.disagreement i) := fun i ↦ by
        rw [← hlin_u γ' i]
        exact sub_pos.mpr (((OneSidedLinearAD.isStrictlyFeasible_iff M _).mp hγ'_sf).2 i)
      have hle := hγ_max γ' hγ'_Icc hγ'_pos
      rw [OneSidedLinearAD.cpObj_apply, OneSidedLinearAD.cpObj_apply]
      simpa only [← hlin_u] using hle
  -- Recursively define the state sequence `t ↦ (x_t, hx_t, σ_t, γ_t)` by `Nat.rec`.
  let next : {x : Matrix A A ℝ // M.IsStrictlyFeasible x} →
      {x : Matrix A A ℝ // M.IsStrictlyFeasible x} × Equiv.Perm A × ℝ := fun ⟨x, hx⟩ ↦
    let hex := hstep_ex x hx
    let σ := Classical.choose hex
    let hσ := Classical.choose_spec hex
    let γ := Classical.choose hσ
    let hγ := Classical.choose_spec hσ
    (⟨(1 - γ) • x + γ • σ.permMatrix ℝ, hγ.2.2.1⟩, σ, γ)
  let xState : ℕ → {x : Matrix A A ℝ // M.IsStrictlyFeasible x} :=
    Nat.rec ⟨x₀, hx₀⟩ fun _ prev ↦ (next prev).1
  refine ⟨fun t ↦ (xState t).1, fun t ↦ (next (xState t)).2.1, fun t ↦ (next (xState t)).2.2,
    rfl, hx₀, fun t ↦ ?_⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (hstep_ex (xState t).1 (xState t).2))
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, rfl⟩

/-- **Formalization note counterexample (`main.tex:831`)**: Algorithm 2 asks for an initial
*integral* perfect matching $x^{(0)}$, but feasible *1LF*/*1LAD* instances need not possess any
strictly feasible integral perfect matching. On $n = 2$, $u = \begin{pmatrix} 1 & 0 \\ 1 & 0
\end{pmatrix}$, $c = 0$, the fractional matching $\frac{1}{2} J$ is strictly feasible, whereas
no permutation matrix $\sigma.\mathrm{permMatrix}\ \mathbb{R}$ is strictly feasible. -/
theorem fw_no_integral_strictly_feasible_start_counterexample :
    ∃ M : OneSidedLinearAD (Fin 2),
      M.disagreement = 0 ∧
      ∀ σ : Equiv.Perm (Fin 2), ¬ M.IsStrictlyFeasible (σ.permMatrix ℝ) := by
  let u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let xhalf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  have hxhalf_ds : IsFractionalPerfectMatching xhalf := by
    rw [isFractionalPerfectMatching_iff]
    refine ⟨fun _ _ ↦ by dsimp [xhalf]; norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [xhalf]
    · simp [xhalf]
  have hu_nn : ∀ i j : Fin 2, 0 ≤ u i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [u]
  let M : OneSidedLinearAD (Fin 2) := OneSidedLinearAD.ofLinearFisher u hu_nn
    ⟨xhalf, hxhalf_ds, fun i ↦ by
      fin_cases i <;> simp [u, xhalf]⟩
  have hM_c : ∀ i : Fin 2, M.disagreement i = 0 := fun i ↦
    congr_fun (OneSidedLinearAD.ofLinearFisher_disagreement u hu_nn _) i
  refine ⟨M, funext hM_c, fun σ hsf ↦ ?_⟩
  have hsf' := (OneSidedLinearAD.isStrictlyFeasible_iff M _).mp hsf
  have h0 := hsf'.2 0
  have h1 := hsf'.2 1
  rw [hM_c 0, OneSidedLinearAD.agentUtility_apply] at h0
  rw [hM_c 1, OneSidedLinearAD.agentUtility_apply] at h1
  simp only [M, OneSidedLinearAD.ofLinearFisher_u, u, Fin.sum_univ_two, Matrix.of_apply,
    ↓reduceIte, one_mul, Fin.reduceEq, zero_mul, add_zero] at h0 h1
  have hcol : (σ.permMatrix ℝ) 0 0 + (σ.permMatrix ℝ) 1 0 = 1 := by
    have h := sum_col_of_mem_doublyStochastic (permMatrix_mem_doublyStochastic (R := ℝ) (σ := σ)) 0
    rwa [Fin.sum_univ_two] at h
  have h0_eq : (σ.permMatrix ℝ) 0 0 = if σ 0 = 0 then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have h1_eq : (σ.permMatrix ℝ) 1 0 = if σ 1 = 0 then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [h0_eq] at h0 hcol
  rw [h1_eq] at h1 hcol
  split_ifs at h0 h1 hcol <;> linarith

/-- **Theorem 6 (`thm.fw-rate`, Jaggi 2013, `main.tex:853-856`) — Sublinear $O(1/t)$ convergence
of Frank–Wolfe Algorithm 2 for *1LAD***: for every feasible *1LAD* market `M`, every execution
`IsFrankWolfeRun M xSeq σSeq γSeq`, and every optimal allocation `xstar`, there exist explicit
$K > 0$ and $t_0 \ge 1$ such that for all $t \in \mathbb{N}$,
$0 \le f(x^*) - f(x^{(t)}) \le K / (t + t_0)$ and
$\|u(x^{(t)}) - v^*\|_2 \le \sqrt{2 B_M^2 K / (t + t_0)}$. -/
theorem thm_fw_sublinear_rate (M : OneSidedLinearAD A)
    {xSeq : ℕ → Matrix A A ℝ} {σSeq : ℕ → Equiv.Perm A} {γSeq : ℕ → ℝ}
    (hrun : IsFrankWolfeRun M xSeq σSeq γSeq)
    {xstar : Matrix A A ℝ} (hxstar_sf : M.IsStrictlyFeasible xstar)
    (hxstar_opt : M.agentUtility xstar = nashSolution M.toNashGame) :
    ∃ K > 0, ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ,
        0 ≤ M.cpObj xstar - M.cpObj (xSeq t) ∧
        M.cpObj xstar - M.cpObj (xSeq t) ≤ K / ((t : ℝ) + t₀) ∧
        l2Dist (M.agentUtility (xSeq t)) (nashSolution M.toNashGame) ≤
          Real.sqrt (2 * M.utilityBound ^ 2 * K / ((t : ℝ) + t₀)) := by
  let δ : ℝ := M.superlevelMargin (xSeq 0)
  have hδ_pos : 0 < δ := M.superlevelMargin_pos (xSeq 0)
  let B : ℝ := M.utilityBound
  have hB_ge1 : 1 ≤ B := M.one_le_utilityBound
  have hB_pos : 0 < B := by linarith
  -- Every iterate has `M.cpObj (xSeq 0) ≤ M.cpObj (xSeq t)`, hence surplus `≥ δ`.
  have hcp_ge0 : ∀ t : ℕ, M.cpObj (xSeq 0) ≤ M.cpObj (xSeq t) := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (hrun.cpObj_mono k)
  have hmargin : ∀ t : ℕ, ∀ i : A, δ ≤ M.agentUtility (xSeq t) i - M.disagreement i := fun t i ↦ by
    have hmem := M.mem_safeguardedDomain_of_cpObj_le (hrun.isStrictlyFeasible t) (hcp_ge0 t)
    linarith [((OneSidedLinearAD.mem_safeguardedDomain_iff M δ _).mp hmem).2 i]
  let D : ℝ := 1 + ∑ i : A, ∑ j : A, M.u i j
  have hD_pos : 0 < D := by
    dsimp only [D]
    have hnn : 0 ≤ ∑ i : A, ∑ j : A, M.u i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ M.u_nonneg i j
    linarith
  have hdiff_le : ∀ (x y : Matrix A A ℝ), IsFractionalPerfectMatching x →
      IsFractionalPerfectMatching y → ∀ i : A,
      |(M.agentUtility y i - M.disagreement i) - (M.agentUtility x i - M.disagreement i)| ≤ D := by
    intro x y hx hy i
    have hu_le : ∀ z : Matrix A A ℝ, IsFractionalPerfectMatching z →
        0 ≤ M.agentUtility z i ∧ M.agentUtility z i ≤ D := by
      intro z hz
      rw [OneSidedLinearAD.agentUtility_apply]
      refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.u_nonneg i j)
        (nonneg_of_mem_doublyStochastic hz), ?_⟩
      have h1 : ∑ j : A, M.u i j * z i j ≤ ∑ j : A, M.u i j :=
        Finset.sum_le_sum fun j _ ↦ by
          have hle1 : z i j ≤ 1 := le_one_of_mem_doublyStochastic hz
          nlinarith [M.u_nonneg i j]
      have h2 : ∑ j : A, M.u i j ≤ ∑ i' : A, ∑ j : A, M.u i' j :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ M.u_nonneg i' j)
          (Finset.mem_univ i)
      dsimp only [D]; linarith
    have hx_b := hu_le x hx
    have hy_b := hu_le y hy
    rw [abs_le]; constructor <;> linarith
  let h : ℕ → ℝ := fun t ↦ M.cpObj xstar - M.cpObj (xSeq t)
  have hh_nn : ∀ t : ℕ, 0 ≤ h t := fun t ↦ sub_nonneg.mpr
    ((M.eq_nashSolution_iff_isMaxOn_cp hxstar_sf).mp hxstar_opt (hrun.isStrictlyFeasible t))
  let γbar : ℝ := min 1 (δ / (2 * D))
  have hγbar_pos : 0 < γbar := lt_min zero_lt_one (by positivity)
  have hγbar_le1 : γbar ≤ 1 := min_le_left _ _
  let CL : ℝ := (Fintype.card A : ℝ) * D ^ 2 / δ ^ 2
  have hCL_nn : 0 ≤ CL := by positivity
  have hstep : ∀ t : ℕ, ∀ γ ∈ Set.Icc (0 : ℝ) γbar, h (t + 1) ≤ (1 - γ) * h t + CL * γ ^ 2 := by
    intro t γ hγ
    have hγ_le_1 : γ ≤ 1 := le_trans hγ.2 hγbar_le1
    have hγ_le_ratio : γ ≤ δ / (2 * D) := le_trans hγ.2 (min_le_right _ _)
    have ht_sf := hrun.isStrictlyFeasible t
    have ht_ds : IsFractionalPerfectMatching (xSeq t) :=
      ((OneSidedLinearAD.isStrictlyFeasible_iff M _).mp ht_sf).1
    have hlin_u : ∀ i : A,
        M.agentUtility ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) i - M.disagreement i =
          (1 - γ) * (M.agentUtility (xSeq t) i - M.disagreement i) +
            γ * (M.agentUtility ((σSeq t).permMatrix ℝ) i - M.disagreement i) := by
      intro i
      simp only [OneSidedLinearAD.agentUtility_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      have : ∑ j : A, M.u i j * ((1 - γ) * xSeq t i j + γ * ((σSeq t).permMatrix ℝ) i j) =
          (1 - γ) * ∑ j : A, M.u i j * xSeq t i j +
            γ * ∑ j : A, M.u i j * ((σSeq t).permMatrix ℝ) i j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have htay := logSum_taylor_lower
      (a := fun i ↦ M.agentUtility (xSeq t) i - M.disagreement i)
      (b := fun i ↦ M.agentUtility ((σSeq t).permMatrix ℝ) i - M.disagreement i)
      hδ_pos hD_pos (hmargin t)
      (hdiff_le (xSeq t) ((σSeq t).permMatrix ℝ) ht_ds permMatrix_mem_doublyStochastic)
      hγ.1 hγ_le_ratio
    have hcomb_sf : M.IsStrictlyFeasible ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) := by
      rw [OneSidedLinearAD.isStrictlyFeasible_iff]
      refine ⟨convex_doublyStochastic ht_ds permMatrix_mem_doublyStochastic
        (sub_nonneg.mpr hγ_le_1) hγ.1 (by ring), fun i ↦ ?_⟩
      have hi := htay.1 i
      rw [← hlin_u i] at hi
      linarith
    have hls : M.cpObj ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) ≤ M.cpObj (xSeq (t + 1)) := by
      have h1 := (hrun.2 t).2.2.2.1 γ ⟨hγ.1, hγ_le_1⟩ hcomb_sf
      rwa [← (hrun.2 t).2.2.2.2] at h1
    have hgap : h t ≤ ∑ i : A,
        (M.agentUtility ((σSeq t).permMatrix ℝ) i - M.disagreement i -
          (M.agentUtility (xSeq t) i - M.disagreement i)) /
          (M.agentUtility (xSeq t) i - M.disagreement i) := by
      have hg := fw_duality_gap_le M ht_sf hxstar_sf (hrun.2 t).1
      rw [matrixInner_fwGrad_sub] at hg
      have hrew : ∑ i : A, logGrad M.disagreement (M.agentUtility (xSeq t)) i *
          (M.agentUtility ((σSeq t).permMatrix ℝ) i - M.agentUtility (xSeq t) i) =
          ∑ i : A,
            (M.agentUtility ((σSeq t).permMatrix ℝ) i - M.disagreement i -
              (M.agentUtility (xSeq t) i - M.disagreement i)) /
              (M.agentUtility (xSeq t) i - M.disagreement i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [logGrad_apply]; ring
      linarith
    have hlow : M.cpObj (xSeq t) + γ * h t - CL * γ ^ 2 ≤ M.cpObj (xSeq (t + 1)) := by
      have h1 := htay.2
      rw [← OneSidedLinearAD.cpObj_apply] at h1
      have h2 : ∑ i : A, Real.log ((1 - γ) * (M.agentUtility (xSeq t) i - M.disagreement i) +
          γ * (M.agentUtility ((σSeq t).permMatrix ℝ) i - M.disagreement i)) =
          M.cpObj ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) := by
        rw [OneSidedLinearAD.cpObj_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hlin_u i]
      rw [h2] at h1
      have h3 : γ * h t ≤ γ * ∑ i : A,
          (M.agentUtility ((σSeq t).permMatrix ℝ) i - M.disagreement i -
            (M.agentUtility (xSeq t) i - M.disagreement i)) /
            (M.agentUtility (xSeq t) i - M.disagreement i) :=
        mul_le_mul_of_nonneg_left hgap hγ.1
      dsimp only [CL]
      linarith
    dsimp only [h] at hlow ⊢
    linarith
  rcases fw_recurrence_rate hγbar_pos hγbar_le1 hCL_nn hh_nn hstep with
    ⟨K, hK_pos, t₀, ht₀_ge1, hrate⟩
  refine ⟨K, hK_pos, t₀, ht₀_ge1, fun t ↦ ⟨hh_nn t, hrate t, ?_⟩⟩
  -- Deduce `O(1/√t)` utility convergence via strong concavity of `logObj`.
  have ht_sf := (OneSidedLinearAD.isStrictlyFeasible_iff M _).mp (hrun.isStrictlyFeasible t)
  have hxstar' := (OneSidedLinearAD.isStrictlyFeasible_iff M _).mp hxstar_sf
  have hvstar_str : ∀ i : A, M.disagreement i < nashSolution M.toNashGame i := fun i ↦ by
    rw [← hxstar_opt]; exact hxstar'.2 i
  have hvstar_leB : ∀ i : A, nashSolution M.toNashGame i - M.disagreement i ≤ B := fun i ↦ by
    rw [← hxstar_opt]; exact M.utility_sub_le_utilityBound hxstar'.1 i
  have hsc := logObj_strongConcave (c := M.disagreement)
    (u := nashSolution M.toNashGame) (v := M.agentUtility (xSeq t)) (B := B)
    hvstar_str ht_sf.2 hvstar_leB (fun i ↦ M.utility_sub_le_utilityBound ht_sf.1 i)
  have hfo : ∑ i : A, logGrad M.disagreement (nashSolution M.toNashGame) i *
      (M.agentUtility (xSeq t) i - nashSolution M.toNashGame i) ≤ 0 := by
    have h1 := nashSolution_firstOrder M.toNashGame
      (M.agentUtility_mem_toNashGame_feasible ht_sf.1)
    have hrew : ∑ i : A, logGrad M.disagreement (nashSolution M.toNashGame) i *
        (M.agentUtility (xSeq t) i - nashSolution M.toNashGame i) =
        ∑ i : A, (M.agentUtility (xSeq t) i - nashSolution M.toNashGame i) /
          (nashSolution M.toNashGame i - M.disagreement i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [logGrad_apply]; ring
    rw [hrew]
    simpa only [OneSidedLinearAD.toNashGame_disagreement] using h1
  have hsc2 : (1 / (2 * B ^ 2)) * l2DistSq (M.agentUtility (xSeq t)) (nashSolution M.toNashGame) ≤
      h t := by
    have hlog_star : logObj M.disagreement (nashSolution M.toNashGame) = M.cpObj xstar := by
      rw [M.cpObj_eq_logObj, hxstar_opt]
    rw [tangentCut_apply, hlog_star, ← M.cpObj_eq_logObj] at hsc
    dsimp only [h]; linarith
  have hsq_le : l2DistSq (M.agentUtility (xSeq t)) (nashSolution M.toNashGame) ≤
      2 * B ^ 2 * K / ((t : ℝ) + t₀) := by
    have h2B2 : 0 < 2 * B ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsc2 (hrate t)) (le_of_lt h2B2)
    have hL : 2 * B ^ 2 * (1 / (2 * B ^ 2) *
        l2DistSq (M.agentUtility (xSeq t)) (nashSolution M.toNashGame)) =
        l2DistSq (M.agentUtility (xSeq t)) (nashSolution M.toNashGame) := by field_simp
    have hR : 2 * B ^ 2 * (K / ((t : ℝ) + t₀)) = 2 * B ^ 2 * K / ((t : ℝ) + t₀) := by ring
    linarith
  rw [l2Dist_apply]
  exact Real.sqrt_le_sqrt hsq_le

end OneSidedFrankWolfe

/-! ### Frank–Wolfe Extension to *2LF* (`main.tex:865-867`) -/

section TwoSidedFrankWolfe

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Gradient matrix $g_{ij}(x) = \frac{u_{ij}}{u_i(x)} + \frac{w_{ij}}{w_j(x)}$ of the *2LF*
objective (`main.tex:867`). -/
noncomputable def fwGradTwoSided (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) : Matrix A A ℝ :=
  Matrix.of fun i j ↦ M.u i j / M.workerUtility x i + M.w i j / M.firmUtility x j

/-- Formula for `fwGradTwoSided`. -/
theorem fwGradTwoSided_apply (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) (i j : A) :
    fwGradTwoSided M x i j = M.u i j / M.workerUtility x i + M.w i j / M.firmUtility x j := by
  rfl

/-- Frobenius inner product with `fwGradTwoSided M x` equals the combined utility-space directional
derivative. -/
theorem matrixInner_fwGradTwoSided (M : TwoSidedLinearFisher A) (x y : Matrix A A ℝ) :
    matrixInner (fwGradTwoSided M x) y =
      ∑ s : A ⊕ A, logGrad 0 (M.combinedUtility x) s * M.combinedUtility y s := by
  rw [matrixInner_apply, Fintype.sum_sum_type]
  have hsplit : ∑ i : A, ∑ j : A, fwGradTwoSided M x i j * y i j =
      (∑ i : A, ∑ j : A, (M.u i j / M.workerUtility x i) * y i j) +
      (∑ j : A, ∑ i : A, (M.w i j / M.firmUtility x j) * y i j) := by
    calc
      ∑ i : A, ∑ j : A, fwGradTwoSided M x i j * y i j =
          ∑ i : A, ((∑ j : A, (M.u i j / M.workerUtility x i) * y i j) +
            ∑ j : A, (M.w i j / M.firmUtility x j) * y i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [fwGradTwoSided_apply]; ring
      _ = (∑ i : A, ∑ j : A, (M.u i j / M.workerUtility x i) * y i j) +
            ∑ i : A, ∑ j : A, (M.w i j / M.firmUtility x j) * y i j := Finset.sum_add_distrib
      _ = (∑ i : A, ∑ j : A, (M.u i j / M.workerUtility x i) * y i j) +
            ∑ j : A, ∑ i : A, (M.w i j / M.firmUtility x j) * y i j := by
        congr 1; exact Finset.sum_comm
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [TwoSidedLinearFisher.combinedUtility_inl, logGrad_apply, Pi.zero_apply, sub_zero,
      TwoSidedLinearFisher.workerUtility_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [TwoSidedLinearFisher.combinedUtility_inr, logGrad_apply, Pi.zero_apply, sub_zero,
      TwoSidedLinearFisher.firmUtility_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Difference form of `matrixInner_fwGradTwoSided`. -/
theorem matrixInner_fwGradTwoSided_sub (M : TwoSidedLinearFisher A) (x y : Matrix A A ℝ) :
    matrixInner (fwGradTwoSided M x) (y - x) =
      ∑ s : A ⊕ A, logGrad 0 (M.combinedUtility x) s *
        (M.combinedUtility y s - M.combinedUtility x s) := by
  have hsub : matrixInner (fwGradTwoSided M x) (y - x) =
      matrixInner (fwGradTwoSided M x) y - matrixInner (fwGradTwoSided M x) x := by
    simp only [matrixInner_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub, matrixInner_fwGradTwoSided, matrixInner_fwGradTwoSided, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- `M.cpObj x` equals `logObj 0 (M.combinedUtility x)`. -/
theorem TwoSidedLinearFisher.cpObj_eq_logObj (M : TwoSidedLinearFisher A) (x : Matrix A A ℝ) :
    M.cpObj x = logObj 0 (M.combinedUtility x) := by
  rw [TwoSidedLinearFisher.cpObj_apply, logObj_apply, Fintype.sum_sum_type]
  simp [TwoSidedLinearFisher.combinedUtility_inl, TwoSidedLinearFisher.combinedUtility_inr]

/-- **Frank–Wolfe duality gap bound for *2LF* (`main.tex:865-867`)**. -/
theorem fw_twoSided_duality_gap_le (M : TwoSidedLinearFisher A) {x xstar xhat : Matrix A A ℝ}
    (hx : M.IsStrictlyFeasible x) (hxstar : M.IsStrictlyFeasible xstar)
    (hxhat_max : IsMaxOn (matrixInner (fwGradTwoSided M x))
      (doublyStochastic ℝ A : Set (Matrix A A ℝ)) xhat) :
    M.cpObj xstar - M.cpObj x ≤ matrixInner (fwGradTwoSided M x) (xhat - x) := by
  have hx' := (TwoSidedLinearFisher.isStrictlyFeasible_iff M x).mp hx
  have hxstar' := (TwoSidedLinearFisher.isStrictlyFeasible_iff M xstar).mp hxstar
  have hx_pos : ∀ s : A ⊕ A, (0 : A ⊕ A → ℝ) s < M.combinedUtility x s := fun s ↦ by
    cases s with
    | inl i => rw [Pi.zero_apply, TwoSidedLinearFisher.combinedUtility_inl]; exact hx'.2.1 i
    | inr j => rw [Pi.zero_apply, TwoSidedLinearFisher.combinedUtility_inr]; exact hx'.2.2 j
  have hxstar_pos : ∀ s : A ⊕ A, (0 : A ⊕ A → ℝ) s < M.combinedUtility xstar s := fun s ↦ by
    cases s with
    | inl i => rw [Pi.zero_apply, TwoSidedLinearFisher.combinedUtility_inl]; exact hxstar'.2.1 i
    | inr j => rw [Pi.zero_apply, TwoSidedLinearFisher.combinedUtility_inr]; exact hxstar'.2.2 j
  have hcut := logObj_le_tangentCut hx_pos hxstar_pos
  rw [tangentCut_apply, ← M.cpObj_eq_logObj, ← M.cpObj_eq_logObj] at hcut
  have h1 := (matrixInner_fwGradTwoSided_sub M x xstar).symm
  have h2 : matrixInner (fwGradTwoSided M x) xstar ≤ matrixInner (fwGradTwoSided M x) xhat :=
    hxhat_max hxstar'.1
  have h3 : matrixInner (fwGradTwoSided M x) (xstar - x) ≤
      matrixInner (fwGradTwoSided M x) (xhat - x) := by
    have ha : matrixInner (fwGradTwoSided M x) (xstar - x) =
        matrixInner (fwGradTwoSided M x) xstar - matrixInner (fwGradTwoSided M x) x := by
      simp only [matrixInner_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hb : matrixInner (fwGradTwoSided M x) (xhat - x) =
        matrixInner (fwGradTwoSided M x) xhat - matrixInner (fwGradTwoSided M x) x := by
      simp only [matrixInner_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  linarith

/-- **Algorithm 2 extended to *2LF* (`main.tex:865-867`)**: execution trace with integral
permutation atoms and exact line search on the two-sided Fisher objective `M.cpObj`. -/
def IsFrankWolfeTwoSidedRun (M : TwoSidedLinearFisher A) (xSeq : ℕ → Matrix A A ℝ)
    (σSeq : ℕ → Equiv.Perm A) (γSeq : ℕ → ℝ) : Prop :=
  M.IsStrictlyFeasible (xSeq 0) ∧
  ∀ t : ℕ,
    IsMaxOn (matrixInner (fwGradTwoSided M (xSeq t)))
      (doublyStochastic ℝ A : Set (Matrix A A ℝ)) ((σSeq t).permMatrix ℝ) ∧
    γSeq t ∈ Set.Icc (0 : ℝ) 1 ∧
    M.IsStrictlyFeasible ((1 - γSeq t) • xSeq t + γSeq t • (σSeq t).permMatrix ℝ) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      M.IsStrictlyFeasible ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) →
      M.cpObj ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) ≤
        M.cpObj ((1 - γSeq t) • xSeq t + γSeq t • (σSeq t).permMatrix ℝ)) ∧
    xSeq (t + 1) = (1 - γSeq t) • xSeq t + γSeq t • (σSeq t).permMatrix ℝ

/-- Every iterate of `IsFrankWolfeTwoSidedRun` is strictly feasible. -/
theorem IsFrankWolfeTwoSidedRun.isStrictlyFeasible {M : TwoSidedLinearFisher A}
    {xSeq : ℕ → Matrix A A ℝ} {σSeq : ℕ → Equiv.Perm A} {γSeq : ℕ → ℝ}
    (hrun : IsFrankWolfeTwoSidedRun M xSeq σSeq γSeq) (t : ℕ) :
    M.IsStrictlyFeasible (xSeq t) := by
  cases t with
  | zero => exact hrun.1
  | succ k =>
    have hk := hrun.2 k
    rw [hk.2.2.2.2]
    exact hk.2.2.1

/-- Objective values along `IsFrankWolfeTwoSidedRun` are nondecreasing. -/
theorem IsFrankWolfeTwoSidedRun.cpObj_mono {M : TwoSidedLinearFisher A}
    {xSeq : ℕ → Matrix A A ℝ} {σSeq : ℕ → Equiv.Perm A} {γSeq : ℕ → ℝ}
    (hrun : IsFrankWolfeTwoSidedRun M xSeq σSeq γSeq) (t : ℕ) :
    M.cpObj (xSeq t) ≤ M.cpObj (xSeq (t + 1)) := by
  have ht := hrun.2 t
  have h0_eq : (1 - (0 : ℝ)) • xSeq t + (0 : ℝ) • (σSeq t).permMatrix ℝ = xSeq t := by simp
  have h0_sf : M.IsStrictlyFeasible ((1 - (0 : ℝ)) • xSeq t + (0 : ℝ) • (σSeq t).permMatrix ℝ) := by
    rw [h0_eq]; exact hrun.isStrictlyFeasible t
  have hle := ht.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ h0_sf
  rw [h0_eq, ← ht.2.2.2.2] at hle
  exact hle

/-- Constructive existence of an infinite *2LF* Frank–Wolfe run from any strictly feasible `x₀`. -/
theorem exists_frankWolfeTwoSidedRun (M : TwoSidedLinearFisher A) {x₀ : Matrix A A ℝ}
    (hx₀ : M.IsStrictlyFeasible x₀) :
    ∃ xSeq σSeq γSeq, xSeq 0 = x₀ ∧ IsFrankWolfeTwoSidedRun M xSeq σSeq γSeq := by
  have hstep_ex : ∀ x : Matrix A A ℝ, M.IsStrictlyFeasible x →
      ∃ (σ : Equiv.Perm A) (γ : ℝ),
        IsMaxOn (matrixInner (fwGradTwoSided M x)) (doublyStochastic ℝ A : Set (Matrix A A ℝ))
          (σ.permMatrix ℝ) ∧
        γ ∈ Set.Icc (0 : ℝ) 1 ∧
        M.IsStrictlyFeasible ((1 - γ) • x + γ • σ.permMatrix ℝ) ∧
        ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
          M.IsStrictlyFeasible ((1 - γ') • x + γ' • σ.permMatrix ℝ) →
          M.cpObj ((1 - γ') • x + γ' • σ.permMatrix ℝ) ≤
            M.cpObj ((1 - γ) • x + γ • σ.permMatrix ℝ) := by
    intro x hx
    have hx' := (TwoSidedLinearFisher.isStrictlyFeasible_iff M x).mp hx
    rcases exists_permMatrix_isMaxOn_linear (fwGradTwoSided M x) with ⟨σ, hσ_max⟩
    have hlin_c : ∀ γ : ℝ, ∀ s : A ⊕ A,
        M.combinedUtility ((1 - γ) • x + γ • σ.permMatrix ℝ) s =
          (1 - γ) * M.combinedUtility x s + γ * M.combinedUtility (σ.permMatrix ℝ) s := by
      intro γ s
      cases s with
      | inl i =>
        simp only [TwoSidedLinearFisher.combinedUtility_inl,
          TwoSidedLinearFisher.workerUtility_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      | inr j =>
        simp only [TwoSidedLinearFisher.combinedUtility_inr,
          TwoSidedLinearFisher.firmUtility_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rcases exists_lineSearch_max_logSum
        (a := M.combinedUtility x) (b := M.combinedUtility (σ.permMatrix ℝ))
        (fun s ↦ by
          cases s with
          | inl i => rw [TwoSidedLinearFisher.combinedUtility_inl]; exact hx'.2.1 i
          | inr j => rw [TwoSidedLinearFisher.combinedUtility_inr]; exact hx'.2.2 j) with
      ⟨γ, hγ_Icc, hγ_pos, hγ_max⟩
    have hds_comb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsFractionalPerfectMatching ((1 - t) • x + t • σ.permMatrix ℝ) := fun t ht ↦
      convex_doublyStochastic hx'.1 permMatrix_mem_doublyStochastic (sub_nonneg.mpr ht.2) ht.1
        (by ring)
    refine ⟨σ, γ, hσ_max, hγ_Icc, ?_, ?_⟩
    · rw [TwoSidedLinearFisher.isStrictlyFeasible_iff]
      refine ⟨hds_comb γ hγ_Icc, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := hγ_pos (Sum.inl i)
        rw [← hlin_c γ (Sum.inl i), TwoSidedLinearFisher.combinedUtility_inl] at hi
        exact hi
      · have hj := hγ_pos (Sum.inr j)
        rw [← hlin_c γ (Sum.inr j), TwoSidedLinearFisher.combinedUtility_inr] at hj
        exact hj
    · intro γ' hγ'_Icc hγ'_sf
      have hγ'_sf' := (TwoSidedLinearFisher.isStrictlyFeasible_iff M _).mp hγ'_sf
      have hγ'_pos : ∀ s : A ⊕ A,
          0 < (1 - γ') * M.combinedUtility x s + γ' * M.combinedUtility (σ.permMatrix ℝ) s := by
        intro s; rw [← hlin_c γ' s]
        cases s with
        | inl i => rw [TwoSidedLinearFisher.combinedUtility_inl]; exact hγ'_sf'.2.1 i
        | inr j => rw [TwoSidedLinearFisher.combinedUtility_inr]; exact hγ'_sf'.2.2 j
      have hle := hγ_max γ' hγ'_Icc hγ'_pos
      rw [M.cpObj_eq_logObj, M.cpObj_eq_logObj, logObj_apply, logObj_apply]
      simpa only [Pi.zero_apply, sub_zero, ← hlin_c] using hle
  let next : {x : Matrix A A ℝ // M.IsStrictlyFeasible x} →
      {x : Matrix A A ℝ // M.IsStrictlyFeasible x} × Equiv.Perm A × ℝ := fun ⟨x, hx⟩ ↦
    let hex := hstep_ex x hx
    let σ := Classical.choose hex
    let hσ := Classical.choose_spec hex
    let γ := Classical.choose hσ
    let hγ := Classical.choose_spec hσ
    (⟨(1 - γ) • x + γ • σ.permMatrix ℝ, hγ.2.2.1⟩, σ, γ)
  let xState : ℕ → {x : Matrix A A ℝ // M.IsStrictlyFeasible x} :=
    Nat.rec ⟨x₀, hx₀⟩ fun _ prev ↦ (next prev).1
  refine ⟨fun t ↦ (xState t).1, fun t ↦ (next (xState t)).2.1, fun t ↦ (next (xState t)).2.2,
    rfl, hx₀, fun t ↦ ?_⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (hstep_ex (xState t).1 (xState t).2))
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, rfl⟩

/-- Uniform upper bound $B_M = 1 + \sum_{i,j} (u_{ij} + w_{ij})$ on all worker and firm utilities
in a *2LF* market. -/
def TwoSidedLinearFisher.utilityBound (M : TwoSidedLinearFisher A) : ℝ :=
  1 + ∑ i : A, ∑ j : A, (M.u i j + M.w i j)

/-- **Sublinear $O(1/t)$ convergence of Frank–Wolfe Algorithm 2 for *2LF* (`main.tex:865-867`)**:
for every *2LF* market `M`, every execution `IsFrankWolfeTwoSidedRun M xSeq σSeq γSeq`, and every
optimal allocation `xstar`, there exist explicit $K > 0$ and $t_0 \ge 1$ such that for all
$t \in \mathbb{N}$, $0 \le f(x^*) - f(x^{(t)}) \le K / (t + t_0)$ and
$\|(u(x^{(t)}), w(x^{(t)})) - v^*\|_2 \le \sqrt{2 B_M^2 K / (t + t_0)}$. -/
theorem thm_fw_twoSided_sublinear_rate (M : TwoSidedLinearFisher A)
    {xSeq : ℕ → Matrix A A ℝ} {σSeq : ℕ → Equiv.Perm A} {γSeq : ℕ → ℝ}
    (hrun : IsFrankWolfeTwoSidedRun M xSeq σSeq γSeq)
    {xstar : Matrix A A ℝ} (hxstar_sf : M.IsStrictlyFeasible xstar)
    (hxstar_opt : M.combinedUtility xstar = nashSolution M.toNashGame) :
    ∃ K > 0, ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ,
        0 ≤ M.cpObj xstar - M.cpObj (xSeq t) ∧
        M.cpObj xstar - M.cpObj (xSeq t) ≤ K / ((t : ℝ) + t₀) ∧
        l2Dist (M.combinedUtility (xSeq t)) (nashSolution M.toNashGame) ≤
          Real.sqrt (2 * M.utilityBound ^ 2 * K / ((t : ℝ) + t₀)) := by
  let B : ℝ := M.utilityBound
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B, TwoSidedLinearFisher.utilityBound]
    have hnn : 0 ≤ ∑ i : A, ∑ j : A, (M.u i j + M.w i j) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        add_nonneg (M.u_nonneg i j) (M.w_nonneg i j)
    linarith
  have hB_pos : 0 < B := by linarith
  have hcomb_leB : ∀ x : Matrix A A ℝ, IsFractionalPerfectMatching x →
      ∀ s : A ⊕ A, M.combinedUtility x s ≤ B := by
    intro x hx s
    dsimp only [B, TwoSidedLinearFisher.utilityBound]
    cases s with
    | inl i =>
      have h1 : M.workerUtility x i ≤ ∑ j : A, (M.u i j + M.w i j) := by
        rw [TwoSidedLinearFisher.workerUtility_apply]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle1 : x i j ≤ 1 := le_one_of_mem_doublyStochastic hx
        nlinarith [M.u_nonneg i j, M.w_nonneg i j]
      have h2 : ∑ j : A, (M.u i j + M.w i j) ≤ ∑ i' : A, ∑ j : A, (M.u i' j + M.w i' j) :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦
          add_nonneg (M.u_nonneg i' j) (M.w_nonneg i' j)) (Finset.mem_univ i)
      simp only [TwoSidedLinearFisher.combinedUtility_inl]; linarith
    | inr j =>
      have h1 : M.firmUtility x j ≤ ∑ i : A, (M.u i j + M.w i j) := by
        rw [TwoSidedLinearFisher.firmUtility_apply]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle1 : x i j ≤ 1 := le_one_of_mem_doublyStochastic hx
        nlinarith [M.u_nonneg i j, M.w_nonneg i j]
      have h2 : ∑ i : A, (M.u i j + M.w i j) ≤ ∑ j' : A, ∑ i : A, (M.u i j' + M.w i j') :=
        Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun i _ ↦
          add_nonneg (M.u_nonneg i j') (M.w_nonneg i j')) (Finset.mem_univ j)
      rw [Finset.sum_comm] at h2
      simp only [TwoSidedLinearFisher.combinedUtility_inr]; linarith
  have hcomb_nn : ∀ x : Matrix A A ℝ, IsFractionalPerfectMatching x →
      ∀ s : A ⊕ A, 0 ≤ M.combinedUtility x s := by
    intro x hx s
    cases s with
    | inl i =>
      rw [TwoSidedLinearFisher.combinedUtility_inl, TwoSidedLinearFisher.workerUtility_apply]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (M.u_nonneg i j) (nonneg_of_mem_doublyStochastic hx)
    | inr j =>
      rw [TwoSidedLinearFisher.combinedUtility_inr, TwoSidedLinearFisher.firmUtility_apply]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (M.w_nonneg i j) (nonneg_of_mem_doublyStochastic hx)
  let δ : ℝ := Real.exp (M.cpObj (xSeq 0) - ((Fintype.card (A ⊕ A) : ℝ) - 1) * Real.log B)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hcp_ge0 : ∀ t : ℕ, M.cpObj (xSeq 0) ≤ M.cpObj (xSeq t) := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (hrun.cpObj_mono k)
  have hmargin : ∀ t : ℕ, ∀ s : A ⊕ A, δ ≤ M.combinedUtility (xSeq t) s := by
    intro t s
    have ht_sf := (TwoSidedLinearFisher.isStrictlyFeasible_iff M _).mp (hrun.isStrictlyFeasible t)
    have hpos : ∀ s' : A ⊕ A, 0 < M.combinedUtility (xSeq t) s' := fun s' ↦ by
      cases s' with
      | inl i => rw [TwoSidedLinearFisher.combinedUtility_inl]; exact ht_sf.2.1 i
      | inr j => rw [TwoSidedLinearFisher.combinedUtility_inr]; exact ht_sf.2.2 j
    have hlog_le : ∀ s' : A ⊕ A, Real.log (M.combinedUtility (xSeq t) s') ≤ Real.log B := fun s' ↦
      Real.log_le_log (hpos s') (hcomb_leB (xSeq t) ht_sf.1 s')
    have hrest : ∑ s' ∈ Finset.univ.erase s, Real.log (M.combinedUtility (xSeq t) s') ≤
        ((Fintype.card (A ⊕ A) : ℝ) - 1) * Real.log B := by
      calc
        ∑ s' ∈ Finset.univ.erase s, Real.log (M.combinedUtility (xSeq t) s') ≤
            ∑ _s' ∈ Finset.univ.erase s, Real.log B := Finset.sum_le_sum fun s' _ ↦ hlog_le s'
        _ = ((Finset.univ.erase s).card : ℝ) * Real.log B := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card (A ⊕ A) : ℝ) - 1) * Real.log B := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
          have h1 : 1 ≤ Fintype.card (A ⊕ A) := Finset.one_le_card.mpr ⟨s, Finset.mem_univ s⟩
          rw [Nat.cast_sub h1, Nat.cast_one]
    have hsplit : M.cpObj (xSeq t) = Real.log (M.combinedUtility (xSeq t) s) +
        ∑ s' ∈ Finset.univ.erase s, Real.log (M.combinedUtility (xSeq t) s') := by
      rw [M.cpObj_eq_logObj, logObj_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      simp
    have hlog_s : M.cpObj (xSeq 0) - ((Fintype.card (A ⊕ A) : ℝ) - 1) * Real.log B ≤
        Real.log (M.combinedUtility (xSeq t) s) := by linarith [hcp_ge0 t]
    have hexp := Real.exp_le_exp.mpr hlog_s
    rwa [Real.exp_log (hpos s)] at hexp
  have hdiff_le : ∀ x y : Matrix A A ℝ, IsFractionalPerfectMatching x →
      IsFractionalPerfectMatching y → ∀ s : A ⊕ A,
      |M.combinedUtility y s - M.combinedUtility x s| ≤ B := fun x y hx hy s ↦ by
    rw [abs_le]
    constructor <;> linarith [hcomb_nn x hx s, hcomb_nn y hy s, hcomb_leB x hx s, hcomb_leB y hy s]
  let h : ℕ → ℝ := fun t ↦ M.cpObj xstar - M.cpObj (xSeq t)
  have hh_nn : ∀ t : ℕ, 0 ≤ h t := fun t ↦ sub_nonneg.mpr
    ((M.eq_nashSolution_iff_isMaxOn_cp hxstar_sf).mp hxstar_opt (hrun.isStrictlyFeasible t))
  let γbar : ℝ := min 1 (δ / (2 * B))
  have hγbar_pos : 0 < γbar := lt_min zero_lt_one (by positivity)
  have hγbar_le1 : γbar ≤ 1 := min_le_left _ _
  let CL : ℝ := (Fintype.card (A ⊕ A) : ℝ) * B ^ 2 / δ ^ 2
  have hCL_nn : 0 ≤ CL := by positivity
  have hstep : ∀ t : ℕ, ∀ γ ∈ Set.Icc (0 : ℝ) γbar, h (t + 1) ≤ (1 - γ) * h t + CL * γ ^ 2 := by
    intro t γ hγ
    have hγ_le_1 : γ ≤ 1 := le_trans hγ.2 hγbar_le1
    have hγ_le_ratio : γ ≤ δ / (2 * B) := le_trans hγ.2 (min_le_right _ _)
    have ht_sf := hrun.isStrictlyFeasible t
    have ht_ds : IsFractionalPerfectMatching (xSeq t) :=
      ((TwoSidedLinearFisher.isStrictlyFeasible_iff M _).mp ht_sf).1
    have hlin_c : ∀ s : A ⊕ A,
        M.combinedUtility ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) s =
          (1 - γ) * M.combinedUtility (xSeq t) s +
            γ * M.combinedUtility ((σSeq t).permMatrix ℝ) s := by
      intro s
      cases s with
      | inl i =>
        simp only [TwoSidedLinearFisher.combinedUtility_inl,
          TwoSidedLinearFisher.workerUtility_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      | inr j =>
        simp only [TwoSidedLinearFisher.combinedUtility_inr,
          TwoSidedLinearFisher.firmUtility_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    have htay := logSum_taylor_lower
      (a := M.combinedUtility (xSeq t))
      (b := M.combinedUtility ((σSeq t).permMatrix ℝ))
      hδ_pos hB_pos (hmargin t)
      (hdiff_le (xSeq t) ((σSeq t).permMatrix ℝ) ht_ds permMatrix_mem_doublyStochastic)
      hγ.1 hγ_le_ratio
    have hcomb_sf : M.IsStrictlyFeasible ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) := by
      rw [TwoSidedLinearFisher.isStrictlyFeasible_iff]
      refine ⟨convex_doublyStochastic ht_ds permMatrix_mem_doublyStochastic
        (sub_nonneg.mpr hγ_le_1) hγ.1 (by ring), fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := htay.1 (Sum.inl i)
        rw [← hlin_c (Sum.inl i), TwoSidedLinearFisher.combinedUtility_inl] at hi
        linarith
      · have hj := htay.1 (Sum.inr j)
        rw [← hlin_c (Sum.inr j), TwoSidedLinearFisher.combinedUtility_inr] at hj
        linarith
    have hls : M.cpObj ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) ≤ M.cpObj (xSeq (t + 1)) := by
      have h1 := (hrun.2 t).2.2.2.1 γ ⟨hγ.1, hγ_le_1⟩ hcomb_sf
      rwa [← (hrun.2 t).2.2.2.2] at h1
    have hgap : h t ≤ ∑ s : A ⊕ A,
        (M.combinedUtility ((σSeq t).permMatrix ℝ) s - M.combinedUtility (xSeq t) s) /
          M.combinedUtility (xSeq t) s := by
      have hg := fw_twoSided_duality_gap_le M ht_sf hxstar_sf (hrun.2 t).1
      rw [matrixInner_fwGradTwoSided_sub] at hg
      have hrew : ∑ s : A ⊕ A, logGrad 0 (M.combinedUtility (xSeq t)) s *
          (M.combinedUtility ((σSeq t).permMatrix ℝ) s - M.combinedUtility (xSeq t) s) =
          ∑ s : A ⊕ A,
            (M.combinedUtility ((σSeq t).permMatrix ℝ) s - M.combinedUtility (xSeq t) s) /
              M.combinedUtility (xSeq t) s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [logGrad_apply, Pi.zero_apply, sub_zero]; ring
      linarith
    have hlow : M.cpObj (xSeq t) + γ * h t - CL * γ ^ 2 ≤ M.cpObj (xSeq (t + 1)) := by
      have h1 := htay.2
      have h0_eq : ∑ s : A ⊕ A, Real.log (M.combinedUtility (xSeq t) s) = M.cpObj (xSeq t) := by
        rw [M.cpObj_eq_logObj, logObj_apply]; simp
      have h2_eq : ∑ s : A ⊕ A, Real.log ((1 - γ) * M.combinedUtility (xSeq t) s +
          γ * M.combinedUtility ((σSeq t).permMatrix ℝ) s) =
          M.cpObj ((1 - γ) • xSeq t + γ • (σSeq t).permMatrix ℝ) := by
        rw [M.cpObj_eq_logObj, logObj_apply]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [hlin_c s]
      rw [h0_eq, h2_eq] at h1
      have h3 : γ * h t ≤ γ * ∑ s : A ⊕ A,
          (M.combinedUtility ((σSeq t).permMatrix ℝ) s - M.combinedUtility (xSeq t) s) /
            M.combinedUtility (xSeq t) s := mul_le_mul_of_nonneg_left hgap hγ.1
      dsimp only [CL]; linarith
    dsimp only [h] at hlow ⊢
    linarith
  rcases fw_recurrence_rate hγbar_pos hγbar_le1 hCL_nn hh_nn hstep with
    ⟨K, hK_pos, t₀, ht₀_ge1, hrate⟩
  refine ⟨K, hK_pos, t₀, ht₀_ge1, fun t ↦ ⟨hh_nn t, hrate t, ?_⟩⟩
  have ht_sf := (TwoSidedLinearFisher.isStrictlyFeasible_iff M _).mp (hrun.isStrictlyFeasible t)
  have hxstar' := (TwoSidedLinearFisher.isStrictlyFeasible_iff M _).mp hxstar_sf
  have hv_str : ∀ s : A ⊕ A, (0 : A ⊕ A → ℝ) s < M.combinedUtility (xSeq t) s := fun s ↦ by
    cases s with
    | inl i => rw [Pi.zero_apply, TwoSidedLinearFisher.combinedUtility_inl]; exact ht_sf.2.1 i
    | inr j => rw [Pi.zero_apply, TwoSidedLinearFisher.combinedUtility_inr]; exact ht_sf.2.2 j
  have hvstar_str : ∀ s : A ⊕ A, (0 : A ⊕ A → ℝ) s < nashSolution M.toNashGame s := fun s ↦ by
    rw [← hxstar_opt]
    cases s with
    | inl i => rw [Pi.zero_apply, TwoSidedLinearFisher.combinedUtility_inl]; exact hxstar'.2.1 i
    | inr j => rw [Pi.zero_apply, TwoSidedLinearFisher.combinedUtility_inr]; exact hxstar'.2.2 j
  have hv_leB : ∀ s : A ⊕ A, M.combinedUtility (xSeq t) s - (0 : A ⊕ A → ℝ) s ≤ B := fun s ↦ by
    simpa using hcomb_leB (xSeq t) ht_sf.1 s
  have hvstar_leB : ∀ s : A ⊕ A, nashSolution M.toNashGame s - (0 : A ⊕ A → ℝ) s ≤ B := fun s ↦ by
    rw [← hxstar_opt]; simpa using hcomb_leB xstar hxstar'.1 s
  have hsc := logObj_strongConcave (c := (0 : A ⊕ A → ℝ))
    (u := nashSolution M.toNashGame) (v := M.combinedUtility (xSeq t)) (B := B)
    hvstar_str hv_str hvstar_leB hv_leB
  have hfo : ∑ s : A ⊕ A, logGrad 0 (nashSolution M.toNashGame) s *
      (M.combinedUtility (xSeq t) s - nashSolution M.toNashGame s) ≤ 0 := by
    have h1 := nashSolution_firstOrder M.toNashGame
      (M.combinedUtility_mem_toNashGame_feasible ht_sf.1)
    have hrew : ∑ s : A ⊕ A, logGrad 0 (nashSolution M.toNashGame) s *
        (M.combinedUtility (xSeq t) s - nashSolution M.toNashGame s) =
        ∑ s : A ⊕ A, (M.combinedUtility (xSeq t) s - nashSolution M.toNashGame s) /
          (nashSolution M.toNashGame s - (0 : A ⊕ A → ℝ) s) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [logGrad_apply]; ring
    rw [hrew]
    simpa only [TwoSidedLinearFisher.toNashGame_disagreement] using h1
  have hsc2 : (1 / (2 * B ^ 2)) *
      l2DistSq (M.combinedUtility (xSeq t)) (nashSolution M.toNashGame) ≤ h t := by
    have hlog_star : logObj 0 (nashSolution M.toNashGame) = M.cpObj xstar := by
      rw [M.cpObj_eq_logObj, hxstar_opt]
    rw [tangentCut_apply, hlog_star, ← M.cpObj_eq_logObj] at hsc
    dsimp only [h]; linarith
  have hsq_le : l2DistSq (M.combinedUtility (xSeq t)) (nashSolution M.toNashGame) ≤
      2 * B ^ 2 * K / ((t : ℝ) + t₀) := by
    have h2B2 : 0 < 2 * B ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsc2 (hrate t)) (le_of_lt h2B2)
    have hL : 2 * B ^ 2 * (1 / (2 * B ^ 2) *
        l2DistSq (M.combinedUtility (xSeq t)) (nashSolution M.toNashGame)) =
        l2DistSq (M.combinedUtility (xSeq t)) (nashSolution M.toNashGame) := by field_simp
    have hR : 2 * B ^ 2 * (K / ((t : ℝ) + t₀)) = 2 * B ^ 2 * K / ((t : ℝ) + t₀) := by ring
    linarith
  rw [l2Dist_apply]
  exact Real.sqrt_le_sqrt hsq_le

/-- Joint non-degenerate 2-agent witness instantiating both `thm_fw_sublinear_rate` (*1LAD*) and
`thm_fw_twoSided_sublinear_rate` (*2LF*). -/
theorem fw_nondegenerate_witness :
    ∃ (M1 : OneSidedLinearAD (Fin 2)) (M2 : TwoSidedLinearFisher (Fin 2))
      (x1 x2 : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (σ1 σ2 : ℕ → Equiv.Perm (Fin 2)) (γ1 γ2 : ℕ → ℝ)
      (K1 K2 : ℝ) (t1 t2 : ℕ),
      0 < K1 ∧ 1 ≤ t1 ∧ IsFrankWolfeRun M1 x1 σ1 γ1 ∧
      (∀ t, l2Dist (M1.agentUtility (x1 t)) (nashSolution M1.toNashGame) ≤
        Real.sqrt (2 * M1.utilityBound ^ 2 * K1 / ((t : ℝ) + t1))) ∧
      0 < K2 ∧ 1 ≤ t2 ∧ IsFrankWolfeTwoSidedRun M2 x2 σ2 γ2 ∧
      (∀ t, l2Dist (M2.combinedUtility (x2 t)) (nashSolution M2.toNashGame) ≤
        Real.sqrt (2 * M2.utilityBound ^ 2 * K2 / ((t : ℝ) + t2))) := by
  let u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 1
  let w : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have h1_ds : IsFractionalPerfectMatching (1 : Matrix (Fin 2) (Fin 2) ℝ) := OneMemClass.one_mem _
  have hu1 : ∀ i : Fin 2, (1 / 2 : ℝ) < ∑ j : Fin 2, u i j * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    fun i ↦ by fin_cases i <;> simp [u, Matrix.one_apply] <;> norm_num
  have hw1 : ∀ j : Fin 2, (0 : ℝ) < ∑ i : Fin 2, w i j * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    fun j ↦ by fin_cases j <;> simp [w, Matrix.one_apply]
  let M1 : OneSidedLinearAD (Fin 2) :=
    { u := u
      u_nonneg := fun i j ↦ by dsimp [u]; split_ifs <;> norm_num
      disagreement := fun _ ↦ 1 / 2
      disagreement_nonneg := fun _ ↦ by norm_num
      exists_strictlyFeasible := ⟨1, h1_ds, hu1⟩ }
  let M2 : TwoSidedLinearFisher (Fin 2) :=
    { u := u
      w := w
      u_nonneg := fun i j ↦ by dsimp [u]; split_ifs <;> norm_num
      w_nonneg := fun i j ↦ by dsimp [w]; split_ifs <;> norm_num
      exists_strictlyFeasible := ⟨1, h1_ds, fun i ↦ by linarith [hu1 i], hw1⟩ }
  have h1_sf1 : M1.IsStrictlyFeasible 1 :=
    (OneSidedLinearAD.isStrictlyFeasible_iff M1 1).mpr
      ⟨h1_ds, fun i ↦ by rw [OneSidedLinearAD.agentUtility_apply]; exact hu1 i⟩
  have h1_sf2 : M2.IsStrictlyFeasible 1 :=
    (TwoSidedLinearFisher.isStrictlyFeasible_iff M2 1).mpr
      ⟨h1_ds, fun i ↦ by rw [TwoSidedLinearFisher.workerUtility_apply]; linarith [hu1 i],
        fun j ↦ by rw [TwoSidedLinearFisher.firmUtility_apply]; exact hw1 j⟩
  rcases exists_frankWolfeRun M1 h1_sf1 with ⟨x1, σ1, γ1, _, hrun1⟩
  rcases exists_frankWolfeTwoSidedRun M2 h1_sf2 with ⟨x2, σ2, γ2, _, hrun2⟩
  rcases M1.exists_optimal_allocation with ⟨xs1, hxs1_sf, hxs1_opt⟩
  rcases M2.exists_optimal_allocation with ⟨xs2, hxs2_sf, hxs2_opt⟩
  rcases thm_fw_sublinear_rate M1 hrun1 hxs1_sf hxs1_opt with ⟨K1, hK1, t1, ht1, hrate1⟩
  rcases thm_fw_twoSided_sublinear_rate M2 hrun2 hxs2_sf hxs2_opt with ⟨K2, hK2, t2, ht2, hrate2⟩
  exact ⟨M1, M2, x1, x2, σ1, σ2, γ1, γ2, K1, K2, t1, t2, hK1, ht1, hrun1,
    fun t ↦ (hrate1 t).2.2, hK2, ht2, hrun2, fun t ↦ (hrate2 t).2.2⟩

end TwoSidedFrankWolfe

end Papers.arxiv_2105_10704
