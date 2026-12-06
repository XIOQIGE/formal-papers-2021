module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, S. Baskar, "Adaptive
   Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions", arXiv:2110.07173,
   https://arxiv.org/abs/2110.07173. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Papers.arxiv_2110_07173.ChebyshevApprox
public import Papers.arxiv_2110_07173.PadeChebyshevError

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Piecewise Padé–Chebyshev Type Approximation and $L^1$ Error Estimates

Formalization under standard Lean axioms of the piecewise Padé–Chebyshev type (PiPCT)
construction, cellwise Boutroux–Cartan $L^1$ error estimates, and uniform-mesh asymptotics
from Akansha and Baskar, *"Adaptive Padé-Chebyshev Type Approximation of Piecewise Smooth
Functions"* (`arXiv:2110.07173`, `arXiv:2110.07173v1`), built on `IntervalSubdivision`.

## Main declarations

* Cell geometry (`Papers.arxiv_2110_07173`): `cellLeftPt`, `cellRightPt`, `cellLen`, `cellIcc`,
  `cellIoo`, `minCellLen`
* Evaluators: `pipctEval`, `pichebEval`
* Parameters & constants: `pipctDeltaStar`, `pipctMinDenDeg`, `pipctDelta`, `pipctConstK'`,
  `pipctConstK''`, `pipctConstK`, `pipctConstK_pos`, `pipctGoodSet`
* Error estimates: `sum_chebIntervalApprox_l1_le`, `pipct_error_estimate_explicit`,
  `pipct_error_estimate`
* Uniform asymptotics: `chebyshevTNorm_le_pi_mul_bound`,
  `tendsto_cellBoutrouxScale_uniform_atTop`, `tendsto_summed_cellBoutrouxScale_uniform_atTop`,
  `tendsto_cellBoutrouxScale_denDeg_atTop`, `pipctErrorBound_uniform_eq`,
  `tendsto_pipct_error_estimate_uniform_atTop`

## Source correspondence & formalization notes

* `lpca_paper.tex` (`\label{piecewise.implementation.ssec}`):
  `eq:bijection`, `PPC.eq`, `errorestimate.thm`, `Error.Est.PiPCT`, `Term1.Estim.eq`,
  `Term2.Estim.eq`, Observations 1–2, and `Remark.OrderAccuracyHypothesis`.
* Notes on `errorestimate.thm`: global $V_k < \infty$ does not imply subinterval finiteness
  $V_k^j < \infty$ at interior nodes (so cellwise integrability `hint_cell` is required);
  cellwise Padé normality $\det A_{n_p^j}^{(n_q^j)} \ne 0$ and
  $\det A_{n_p^j + 1}^{(n_q^j)} \ne 0$ ensures well-defined $q_j^*$, $\deg Q_{n_q^j} = n_q^j$,
  and $V_k^0 > 0$ for strict `<`; cell indices start at $j = 0$; and
  $K = \max(1, h / 2) K' + K''$ handles arbitrary $b - a > 0$.
* Notes on Observations 1–2 (`\label{piecewise.implementation.ssec}`):
  - Observation 1: for fixed $n_q \ge 1$, $\eta > k$, and $\nu \in (0, 1)$, each cell's
    Boutroux–Cartan scale $H_j(N)$ decays as $O(N^{-\nu / n_q}) \to 0$ as $N \to \infty$
    (`tendsto_cellBoutrouxScale_uniform_atTop`), whereas the summed unit-circle radius bound
    across all $N$ cells grows as $N^{1 - \nu / n_q} \to \infty$
    (`tendsto_summed_cellBoutrouxScale_uniform_atTop`), the uniform-in-$\nu$ scale `H_sup`
    stays bounded away from $0$, and for fixed $N$ with $n_q \le \eta(n_q) \le c n_q$ the scale
    $\delta_j(n_q)$ converges to $1$ (`tendsto_cellBoutrouxScale_denDeg_atTop`) rather than
    tending to a countable exceptional set.
  - Observation 2: asserting the $O(N^{-(k + 1 - \nu)})$ convergence rate from `errorestimate.thm`
    as $N \to \infty$ requires uniform bounds across $N$ on cellwise variation $V_k^j$ (e.g.
    from $|(f^{(k)})'(x)| \le M_f$ via `chebyshevTNorm_le_pi_mul_bound`), uniform cellwise
    Toeplitz normality (`hA`, `hA1`), and `pctDenRatio ≤ M_q`
    (`tendsto_pipct_error_estimate_uniform_atTop`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Polynomial Real

namespace Papers.arxiv_2110_07173

/-! ### 1. Cell geometry helpers on `IntervalSubdivision` -/

section SubdivisionHelpers

variable {a b : ℝ}

/-- Left endpoint $a_j = t_j$ of the $j$-th cell of `P`. -/
def cellLeftPt (P : IntervalSubdivision a b) (j : Fin P.n) : ℝ := P.pts j.castSucc

/-- Explicit unfolding of `cellLeftPt`. -/
theorem cellLeftPt_def (P : IntervalSubdivision a b) (j : Fin P.n) :
    cellLeftPt P j = P.pts j.castSucc := by rfl

/-- Right endpoint $b_j = t_{j + 1}$ of the $j$-th cell of `P`. -/
def cellRightPt (P : IntervalSubdivision a b) (j : Fin P.n) : ℝ := P.pts j.succ

/-- Explicit unfolding of `cellRightPt`. -/
theorem cellRightPt_def (P : IntervalSubdivision a b) (j : Fin P.n) :
    cellRightPt P j = P.pts j.succ := by rfl

/-- Length $b_j - a_j$ of the $j$-th cell of `P`. -/
def cellLen (P : IntervalSubdivision a b) (j : Fin P.n) : ℝ :=
  cellRightPt P j - cellLeftPt P j

/-- Explicit unfolding of `cellLen`. -/
theorem cellLen_def (P : IntervalSubdivision a b) (j : Fin P.n) :
    cellLen P j = cellRightPt P j - cellLeftPt P j := by rfl

/-- Closed $j$-th cell $[a_j, b_j]$ of `P`. -/
def cellIcc (P : IntervalSubdivision a b) (j : Fin P.n) : Set ℝ :=
  Set.Icc (cellLeftPt P j) (cellRightPt P j)

/-- Explicit unfolding of `cellIcc`. -/
theorem cellIcc_def (P : IntervalSubdivision a b) (j : Fin P.n) :
    cellIcc P j = Set.Icc (cellLeftPt P j) (cellRightPt P j) := by rfl

/-- Open $j$-th cell $(a_j, b_j)$ of `P`. -/
def cellIoo (P : IntervalSubdivision a b) (j : Fin P.n) : Set ℝ :=
  Set.Ioo (cellLeftPt P j) (cellRightPt P j)

/-- Explicit unfolding of `cellIoo`. -/
theorem cellIoo_def (P : IntervalSubdivision a b) (j : Fin P.n) :
    cellIoo P j = Set.Ioo (cellLeftPt P j) (cellRightPt P j) := by rfl

/-- Minimum cell length $l_* = \min_{0 \le j < P.n} (b_j - a_j)$ of `P`. -/
noncomputable def minCellLen (P : IntervalSubdivision a b) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ (cellLen P)

/-- Explicit unfolding of `minCellLen`. -/
theorem minCellLen_def (P : IntervalSubdivision a b) :
    minCellLen P = Finset.inf' Finset.univ ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ (cellLen P) := by rfl

/-- Each cell satisfies $a_j \le b_j$. -/
theorem cellLeftPt_le_cellRightPt (P : IntervalSubdivision a b) (j : Fin P.n) :
    cellLeftPt P j ≤ cellRightPt P j := P.pts_castSucc_le_succ j

/-- When `P.pts` is strictly monotone, each cell has strict orientation $a_j < b_j$. -/
theorem cellLeftPt_lt_cellRightPt (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    (j : Fin P.n) : cellLeftPt P j < cellRightPt P j := hstrict Fin.castSucc_lt_succ

/-- Every cell's left endpoint satisfies $a \le a_j$. -/
theorem a_le_cellLeftPt (P : IntervalSubdivision a b) (j : Fin P.n) : a ≤ cellLeftPt P j :=
  (P.pts_mem_Icc j.castSucc).1

/-- Every cell's right endpoint satisfies $b_j \le b$. -/
theorem cellRightPt_le_b (P : IntervalSubdivision a b) (j : Fin P.n) : cellRightPt P j ≤ b :=
  (P.pts_mem_Icc j.succ).2

/-- Every closed cell of `P` is contained in $[a, b]$. -/
theorem cellIcc_subset_Icc (P : IntervalSubdivision a b) (j : Fin P.n) :
    cellIcc P j ⊆ Set.Icc a b := Set.Icc_subset_Icc (a_le_cellLeftPt P j) (cellRightPt_le_b P j)

/-- Whenever $i < j$, the right endpoint of cell $i$ is at most the left endpoint of cell $j$. -/
theorem cellRightPt_le_cellLeftPt_of_lt (P : IntervalSubdivision a b) {i j : Fin P.n}
    (hij : i < j) : cellRightPt P i ≤ cellLeftPt P j :=
  P.monotone (Fin.succ_le_castSucc_iff.mpr hij)

/-- Nonnegativity $0 \le b_j - a_j$ of each cell length. -/
theorem cellLen_nonneg (P : IntervalSubdivision a b) (j : Fin P.n) : 0 ≤ cellLen P j :=
  P.sub_nonneg_pts j

/-- Strict positivity $0 < b_j - a_j$ of each cell length when `P.pts` is strictly monotone. -/
theorem cellLen_pos (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts) (j : Fin P.n) :
    0 < cellLen P j := sub_pos.mpr (cellLeftPt_lt_cellRightPt P hstrict j)

/-- Telescoping sum $\sum_{j=0}^{P.n - 1} (b_j - a_j) = b - a$ of cell lengths across `P`. -/
@[simp]
theorem sum_cellLen (P : IntervalSubdivision a b) : ∑ j : Fin P.n, cellLen P j = b - a := by
  simpa only [cellLen_def, cellRightPt_def, cellLeftPt_def] using
    Order.sum_sub_apply_of_endpoints (fun x : ℝ ↦ x) P.pts_zero P.pts_last

/-- Open cells of distinct indices are disjoint. -/
theorem disjoint_cellIoo (P : IntervalSubdivision a b) {i j : Fin P.n} (hij : i ≠ j) :
    Disjoint (cellIoo P i) (cellIoo P j) := by
  rw [cellIoo_def, cellIoo_def, cellLeftPt_def, cellRightPt_def]
  exact Order.pairwiseDisjoint_Ioo_castSucc_succ P.monotone trivial trivial hij

/-- Each cell length is bounded above by `P.mesh`. -/
theorem cellLen_le_mesh (P : IntervalSubdivision a b) (j : Fin P.n) : cellLen P j ≤ P.mesh :=
  P.sub_le_mesh j

/-- Strict positivity $0 < P.\mathrm{mesh}$ when `P.pts` is strictly monotone. -/
theorem mesh_pos (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts) : 0 < P.mesh :=
  (cellLen_pos P hstrict ⟨0, P.hn⟩).trans_le (cellLen_le_mesh P ⟨0, P.hn⟩)

/-- `minCellLen` bounds every cell length from below. -/
theorem minCellLen_le_cellLen (P : IntervalSubdivision a b) (j : Fin P.n) :
    minCellLen P ≤ cellLen P j :=
  minCellLen_def P ▸ Finset.inf'_le (s := Finset.univ) (cellLen P) (Finset.mem_univ j)

/-- Nonnegativity $0 \le l_*$ of `minCellLen`. -/
theorem minCellLen_nonneg (P : IntervalSubdivision a b) : 0 ≤ minCellLen P :=
  minCellLen_def P ▸ (Finset.le_inf'_iff _ (cellLen P)).mpr fun j _ ↦ cellLen_nonneg P j

/-- Strict positivity $0 < l_*$ of `minCellLen` when `P.pts` is strictly monotone. -/
theorem minCellLen_pos (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts) :
    0 < minCellLen P :=
  minCellLen_def P ▸ (Finset.lt_inf'_iff _).mpr fun j _ ↦ cellLen_pos P hstrict j

/-- The minimum cell length of `P` is at most $(b - a) / P.n$. -/
theorem minCellLen_le_div (P : IntervalSubdivision a b) :
    minCellLen P ≤ (b - a) / (P.n : ℝ) := by
  have hsum : (P.n : ℝ) * minCellLen P ≤ ∑ j : Fin P.n, cellLen P j := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ minCellLen_le_cellLen P j
  rw [sum_cellLen] at hsum; exact (le_div_iff₀' (Nat.cast_pos.mpr P.hn)).mpr hsum

/-- Left endpoint of cell `j` of `IntervalSubdivision.uniform hab N hN`. -/
@[simp]
theorem cellLeftPt_uniform (hab : a ≤ b) (N : ℕ) (hN : 0 < N) (j : Fin N) :
    cellLeftPt (IntervalSubdivision.uniform hab N hN) j =
      a + (j.1 : ℝ) * ((b - a) / (N : ℝ)) := cellLeftPt_def _ _

/-- Right endpoint of cell `j` of `IntervalSubdivision.uniform hab N hN`. -/
@[simp]
theorem cellRightPt_uniform (hab : a ≤ b) (N : ℕ) (hN : 0 < N) (j : Fin N) :
    cellRightPt (IntervalSubdivision.uniform hab N hN) j =
      a + ((j.1 : ℝ) + 1) * ((b - a) / (N : ℝ)) :=
  (cellRightPt_def _ _).trans <| by
    change a + ((j.1 + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)) = _; push_cast; rfl

/-- Every cell of `IntervalSubdivision.uniform hab N hN` has length $(b - a) / N$. -/
@[simp]
theorem cellLen_uniform (hab : a ≤ b) (N : ℕ) (hN : 0 < N) (j : Fin N) :
    cellLen (IntervalSubdivision.uniform hab N hN) j = (b - a) / (N : ℝ) :=
  (cellLen_def _ _).trans (by rw [cellRightPt_uniform, cellLeftPt_uniform]; ring)

/-- `minCellLen` of `IntervalSubdivision.uniform hab N hN` equals $(b - a) / N$. -/
@[simp]
theorem minCellLen_uniform (hab : a ≤ b) (N : ℕ) (hN : 0 < N) :
    minCellLen (IntervalSubdivision.uniform hab N hN) = (b - a) / (N : ℝ) :=
  le_antisymm ((minCellLen_le_cellLen _ ⟨0, hN⟩).trans_eq (cellLen_uniform hab N hN _))
    (minCellLen_def _ ▸ Finset.le_inf' _ _ fun j _ ↦ (cellLen_uniform hab N hN j).ge)

end SubdivisionHelpers

/-! ### 2. Piecewise Padé–Chebyshev and piecewise Chebyshev evaluators -/

section Evaluators

variable {a b : ℝ}

private lemma cellIdx_eq_min' (P : IntervalSubdivision a b) {x : ℝ} {i : Fin P.n}
    (h1 : P.pts i.castSucc ≤ x) (h2 : x ≤ P.pts i.succ) :
    let S := Finset.univ.filter fun j : Fin P.n ↦ P.pts j.castSucc ≤ x ∧ x ≤ P.pts j.succ
    P.cellIdx x = S.min' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩ := by
  intro S; rw [P.cellIdx_def]
  exact dite_eq_left ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩

/-- On $(a_j, b_j]$, `P.cellIdx x` selects cell index `j`. -/
theorem cellIdx_of_mem_Ioc (P : IntervalSubdivision a b) {j : Fin P.n} {x : ℝ}
    (hx : x ∈ Set.Ioc (cellLeftPt P j) (cellRightPt P j)) : P.cellIdx x = j := by
  rw [cellLeftPt_def, cellRightPt_def] at hx
  have hjS : j ∈ Finset.univ.filter
      (fun i : Fin P.n ↦ P.pts i.castSucc ≤ x ∧ x ≤ P.pts i.succ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx.1.le, hx.2⟩
  rw [cellIdx_eq_min' P hx.1.le hx.2]; refine le_antisymm (Finset.min'_le _ j hjS) ?_
  by_contra! hlt
  exact not_lt.mpr ((Finset.mem_filter.mp (Finset.min'_mem _ ⟨j, hjS⟩)).2.2.trans
    (P.monotone (Fin.succ_le_castSucc_iff.mpr hlt))) hx.1

/-- On the initial closed cell $[a_0, b_0]$, `P.cellIdx x` selects `⟨0, P.hn⟩`. -/
theorem cellIdx_cell_zero (P : IntervalSubdivision a b) {x : ℝ}
    (hx : x ∈ cellIcc P ⟨0, P.hn⟩) : P.cellIdx x = ⟨0, P.hn⟩ := by
  rw [cellIcc_def, cellLeftPt_def, cellRightPt_def] at hx
  rw [cellIdx_eq_min' P hx.1 hx.2]
  exact Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp (Finset.min'_le _ ⟨0, P.hn⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1, hx.2⟩))))

/-- Piecewise Padé–Chebyshev type (PiPCT) approximant on `P`, selecting the cell containing `x`
via `P.cellIdx x` and evaluating `pctEvalR` on that cell (returning $0$ outside $[a, b]$). -/
noncomputable def pipctEval (P : IntervalSubdivision a b) (f : ℝ → ℝ) (n : ℕ)
    (n_p n_q : Fin P.n → ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc a b then
    let j := P.cellIdx x
    pctEvalR (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j) x
  else 0

/-- Explicit unfolding of `pipctEval`. -/
theorem pipctEval_def (P : IntervalSubdivision a b) (f : ℝ → ℝ) (n : ℕ)
    (n_p n_q : Fin P.n → ℕ) (x : ℝ) :
    pipctEval P f n n_p n_q x =
      if x ∈ Set.Icc a b then
        let j := P.cellIdx x
        pctEvalR (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j) x
      else 0 := by rfl

/-- Outside $[a, b]$, `pipctEval` returns $0$. -/
theorem pipctEval_of_not_mem_Icc (P : IntervalSubdivision a b) (f : ℝ → ℝ) (n : ℕ)
    (n_p n_q : Fin P.n → ℕ) {x : ℝ} (hx : x ∉ Set.Icc a b) : pipctEval P f n n_p n_q x = 0 :=
  (pipctEval_def P f n n_p n_q x).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hx)

/-- On $(a_j, b_j]$, `pipctEval` agrees with cell $j$'s PCT approximant `pctEvalR`. -/
theorem pipctEval_of_mem_Ioc (P : IntervalSubdivision a b) (f : ℝ → ℝ) (n : ℕ)
    (n_p n_q : Fin P.n → ℕ) {j : Fin P.n} {x : ℝ}
    (hx : x ∈ Set.Ioc (cellLeftPt P j) (cellRightPt P j)) :
    pipctEval P f n n_p n_q x =
      pctEvalR (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j) x := by
  rw [pipctEval_def, ite_eq_left_iff.mpr fun h ↦ absurd
    (cellIcc_subset_Icc P j (cellIcc_def P j ▸ Set.Ioc_subset_Icc_self hx)) h,
    cellIdx_of_mem_Ioc P hx]

/-- On the open cell $(a_j, b_j)$, `pipctEval` agrees with cell $j$'s `pctEvalR`. -/
theorem pipctEval_of_mem_cellIoo (P : IntervalSubdivision a b) (f : ℝ → ℝ) (n : ℕ)
    (n_p n_q : Fin P.n → ℕ) {j : Fin P.n} {x : ℝ} (hx : x ∈ cellIoo P j) :
    pipctEval P f n n_p n_q x =
      pctEvalR (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j) x :=
  pipctEval_of_mem_Ioc P f n n_p n_q (Set.Ioo_subset_Ioc_self (cellIoo_def P j ▸ hx))

/-- On the initial closed cell $I_0 = [a_0, b_0]$, `pipctEval` agrees with cell $0$'s
`pctEvalR`. -/
theorem pipctEval_cell_zero (P : IntervalSubdivision a b) (f : ℝ → ℝ) (n : ℕ)
    (n_p n_q : Fin P.n → ℕ) {x : ℝ} (hx : x ∈ cellIcc P ⟨0, P.hn⟩) :
    pipctEval P f n n_p n_q x =
      pctEvalR (cellLeftPt P ⟨0, P.hn⟩) (cellRightPt P ⟨0, P.hn⟩) f n
        (n_p ⟨0, P.hn⟩) (n_q ⟨0, P.hn⟩) x := by
  rw [pipctEval_def, ite_eq_left_iff.mpr fun h ↦ absurd (cellIcc_subset_Icc P ⟨0, P.hn⟩ hx) h,
    cellIdx_cell_zero P hx]

/-- When `P` has a single cell ($P.n = 1$), `pipctEval` coincides on $[a, b]$ with
`pctEvalR a b f n (n_p 0) (n_q 0)`. -/
theorem pipctEval_of_n_eq_one (P : IntervalSubdivision a b) (hn1 : P.n = 1)
    (f : ℝ → ℝ) (n : ℕ) (n_p n_q : Fin P.n → ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    pipctEval P f n n_p n_q x =
      pctEvalR a b f n (n_p ⟨0, P.hn⟩) (n_q ⟨0, P.hn⟩) x := by
  have hl : cellLeftPt P ⟨0, P.hn⟩ = a := (cellLeftPt_def P _).trans P.pts_zero
  have hr : cellRightPt P ⟨0, P.hn⟩ = b := (cellRightPt_def P _).trans <| by
    rw [show (⟨0, P.hn⟩ : Fin P.n).succ = Fin.last P.n from Fin.ext (by simp [hn1]), P.pts_last]
  simpa only [hl, hr] using
    pipctEval_cell_zero P f n n_p n_q (by rw [cellIcc_def, hl, hr]; exact hx)

/-- Piecewise Chebyshev quadrature approximant on `P`, selecting the cell containing `x` via
`P.cellIdx x` and evaluating `chebIntervalApprox` on that cell (returning $0$ outside
$[a, b]$). -/
noncomputable def pichebEval (P : IntervalSubdivision a b) (f : ℝ → ℝ) (d : Fin P.n → ℕ)
    (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc a b then
    let j := P.cellIdx x
    chebIntervalApprox (cellLeftPt P j) (cellRightPt P j) f (d j) n x
  else 0

/-- Explicit unfolding of `pichebEval`. -/
theorem pichebEval_def (P : IntervalSubdivision a b) (f : ℝ → ℝ) (d : Fin P.n → ℕ)
    (n : ℕ) (x : ℝ) :
    pichebEval P f d n x =
      if x ∈ Set.Icc a b then
        let j := P.cellIdx x
        chebIntervalApprox (cellLeftPt P j) (cellRightPt P j) f (d j) n x
      else 0 := by rfl

/-- On $(a_j, b_j]$, `pichebEval` agrees with cell $j$'s `chebIntervalApprox`. -/
theorem pichebEval_of_mem_Ioc (P : IntervalSubdivision a b) (f : ℝ → ℝ) (d : Fin P.n → ℕ)
    (n : ℕ) {j : Fin P.n} {x : ℝ} (hx : x ∈ Set.Ioc (cellLeftPt P j) (cellRightPt P j)) :
    pichebEval P f d n x =
      chebIntervalApprox (cellLeftPt P j) (cellRightPt P j) f (d j) n x := by
  rw [pichebEval_def, ite_eq_left_iff.mpr fun h ↦ absurd
    (cellIcc_subset_Icc P j (cellIcc_def P j ▸ Set.Ioc_subset_Icc_self hx)) h,
    cellIdx_of_mem_Ioc P hx]

/-- On the open cell $(a_j, b_j)$, `pichebEval` agrees with cell $j$'s `chebIntervalApprox`. -/
theorem pichebEval_of_mem_cellIoo (P : IntervalSubdivision a b) (f : ℝ → ℝ) (d : Fin P.n → ℕ)
    (n : ℕ) {j : Fin P.n} {x : ℝ} (hx : x ∈ cellIoo P j) :
    pichebEval P f d n x =
      chebIntervalApprox (cellLeftPt P j) (cellRightPt P j) f (d j) n x :=
  pichebEval_of_mem_Ioc P f d n (Set.Ioo_subset_Ioc_self (cellIoo_def P j ▸ hx))

end Evaluators

/-! ### 3. PiPCT error parameters `pipctDeltaStar`, `pipctMinDenDeg`, and `pipctDelta` -/

/-- Piecewise Chebyshev truncation parameter $\Delta^*$ taking the maximum across cells of
$(d^j - k)^{-k}$ when $d^j < n$ and $(n - n_0 + 1)^{-k}$ when $n \le d^j$
($d^j = n_p^j + n_q^j$). -/
noncomputable def pipctDeltaStar {N : ℕ} (hN : 0 < N) (k n₀ n : ℕ) (n_p n_q : Fin N → ℕ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j ↦
    if n_p j + n_q j < n then 1 / (((n_p j + n_q j : ℕ) : ℝ) - (k : ℝ)) ^ k
    else 1 / ((n : ℝ) - (n₀ : ℝ) + 1) ^ k

/-- Explicit unfolding of `pipctDeltaStar`. -/
theorem pipctDeltaStar_def {N : ℕ} (hN : 0 < N) (k n₀ n : ℕ) (n_p n_q : Fin N → ℕ) :
    pipctDeltaStar hN k n₀ n n_p n_q =
      Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j ↦
        if n_p j + n_q j < n then 1 / (((n_p j + n_q j : ℕ) : ℝ) - (k : ℝ)) ^ k
        else 1 / ((n : ℝ) - (n₀ : ℝ) + 1) ^ k := by rfl

/-- Strict positivity of `pipctDeltaStar` when $n_0 \le n$ and $k + 1 \le n_p^j$ on all cells. -/
theorem pipctDeltaStar_pos {N : ℕ} (hN : 0 < N) {k n₀ n : ℕ} (hn : n₀ ≤ n)
    {n_p n_q : Fin N → ℕ} (hnp : ∀ j, k + 1 ≤ n_p j) :
    0 < pipctDeltaStar hN k n₀ n n_p n_q := by
  rw [pipctDeltaStar_def]; let j₀ : Fin N := ⟨0, hN⟩
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (s := Finset.univ) (f := fun j ↦
    if n_p j + n_q j < n then 1 / (((n_p j + n_q j : ℕ) : ℝ) - (k : ℝ)) ^ k
    else 1 / ((n : ℝ) - (n₀ : ℝ) + 1) ^ k) (Finset.mem_univ j₀))
  split_ifs
  · exact one_div_pos.mpr
      (pow_pos (sub_pos.mpr (Nat.cast_lt.mpr (by have := hnp j₀; omega))) k)
  · exact one_div_pos.mpr
      (pow_pos (by have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith) k)

/-- Upper bound `pipctDeltaStar ≤ 1` when $n_0 \le n$ and $k + 1 \le n_p^j$ on all cells. -/
theorem pipctDeltaStar_le_one {N : ℕ} (hN : 0 < N) {k n₀ n : ℕ} (hn : n₀ ≤ n)
    {n_p n_q : Fin N → ℕ} (hnp : ∀ j, k + 1 ≤ n_p j) :
    pipctDeltaStar hN k n₀ n n_p n_q ≤ 1 := by
  rw [pipctDeltaStar_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hdiv1 {x : ℝ} (hx : 1 ≤ x) : 1 / x ^ k ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ hx) (pow_nonneg (zero_le_one.trans hx) k)
  split_ifs
  · have : ((k + 1 : ℕ) : ℝ) ≤ ((n_p j + n_q j : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by have := hnp j; omega)
    rw [Nat.cast_add, Nat.cast_one] at this; exact hdiv1 (by linarith)
  · exact hdiv1 (by have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)

/-- Minimum denominator degree $n_q^* = \min_{0 \le j < N} n_q^j$ across all cells. -/
def pipctMinDenDeg {N : ℕ} (hN : 0 < N) (n_q : Fin N → ℕ) : ℕ :=
  Finset.inf' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩ n_q

/-- Explicit unfolding of `pipctMinDenDeg`. -/
theorem pipctMinDenDeg_def {N : ℕ} (hN : 0 < N) (n_q : Fin N → ℕ) :
    pipctMinDenDeg hN n_q = Finset.inf' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩ n_q := by rfl

/-- `pipctMinDenDeg` is at most every cell's denominator degree $n_q^j$. -/
theorem pipctMinDenDeg_le {N : ℕ} (hN : 0 < N) (n_q : Fin N → ℕ) (j : Fin N) :
    pipctMinDenDeg hN n_q ≤ n_q j :=
  pipctMinDenDeg_def hN n_q ▸ Finset.inf'_le (s := Finset.univ) n_q (Finset.mem_univ j)

/-- If $1 \le n_q^j$ on all cells, then $1 \le n_q^*$. -/
theorem one_le_pipctMinDenDeg {N : ℕ} (hN : 0 < N) {n_q : Fin N → ℕ} (hnq1 : ∀ j, 1 ≤ n_q j) :
    1 ≤ pipctMinDenDeg hN n_q :=
  pipctMinDenDeg_def hN n_q ▸ (Finset.le_inf'_iff _ n_q).mpr fun j _ ↦ hnq1 j

/-- Combined PiPCT degree-decay factor $\Delta = \max(\Delta^*, (2 n_q^*)^{-\nu})$. -/
noncomputable def pipctDelta {N : ℕ} (hN : 0 < N) (k n₀ n : ℕ) (n_p n_q : Fin N → ℕ)
    (ν : ℝ) : ℝ :=
  max (pipctDeltaStar hN k n₀ n n_p n_q) (1 / (2 * (pipctMinDenDeg hN n_q : ℝ)) ^ ν)

/-- Explicit unfolding of `pipctDelta`. -/
theorem pipctDelta_def {N : ℕ} (hN : 0 < N) (k n₀ n : ℕ) (n_p n_q : Fin N → ℕ) (ν : ℝ) :
    pipctDelta hN k n₀ n n_p n_q ν =
      max (pipctDeltaStar hN k n₀ n n_p n_q)
        (1 / (2 * (pipctMinDenDeg hN n_q : ℝ)) ^ ν) := by rfl

/-- Strict positivity of `pipctDelta` when $n_0 \le n$ and $k + 1 \le n_p^j$ on all cells. -/
theorem pipctDelta_pos {N : ℕ} (hN : 0 < N) {k n₀ n : ℕ} (hn : n₀ ≤ n)
    {n_p n_q : Fin N → ℕ} (hnp : ∀ j, k + 1 ≤ n_p j) (ν : ℝ) :
    0 < pipctDelta hN k n₀ n n_p n_q ν :=
  (pipctDeltaStar_pos hN hn hnp).trans_le
    ((pipctDelta_def hN k n₀ n n_p n_q ν).symm ▸ le_max_left _ _)

/-- Upper bound `pipctDelta ≤ 1` when $n_0 \le n$, $k + 1 \le n_p^j$, $1 \le n_q^j$, and
$0 \le \nu$. -/
theorem pipctDelta_le_one {N : ℕ} (hN : 0 < N) {k n₀ n : ℕ} (hn : n₀ ≤ n)
    {n_p n_q : Fin N → ℕ} (hnp : ∀ j, k + 1 ≤ n_p j) (hnq1 : ∀ j, 1 ≤ n_q j)
    {ν : ℝ} (hν : 0 ≤ ν) : pipctDelta hN k n₀ n n_p n_q ν ≤ 1 := by
  rw [pipctDelta_def]; refine max_le (pipctDeltaStar_le_one hN hn hnp) ?_
  have h1 : (1 : ℝ) ≤ 2 * (pipctMinDenDeg hN n_q : ℝ) := by
    exact_mod_cast (by have := one_le_pipctMinDenDeg hN hnq1; omega :
      1 ≤ 2 * pipctMinDenDeg hN n_q)
  exact div_le_one_of_le₀ (Real.one_le_rpow h1 hν) (Real.rpow_nonneg (zero_le_one.trans h1) ν)

/-! ### 4. Piecewise Chebyshev $L^1$ error bound -/

/-- Cellwise Chebyshev-variation constant $K' = \max_j \frac{6 V_k^j}{k \pi}$ for `P`. -/
noncomputable def pipctConstK' {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ fun j ↦
    6 * Polynomial.Chebyshev.chebyshevTNorm (cellLeftPt P j) (cellRightPt P j)
      (iteratedDeriv k f) / ((k : ℝ) * Real.pi)

/-- Explicit unfolding of `pipctConstK'`. -/
theorem pipctConstK'_def {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ) (k : ℕ) :
    pipctConstK' P f k =
      Finset.sup' Finset.univ ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ fun j ↦
        6 * Polynomial.Chebyshev.chebyshevTNorm (cellLeftPt P j) (cellRightPt P j)
          (iteratedDeriv k f) / ((k : ℝ) * Real.pi) := by rfl

/-- Nonnegativity of `pipctConstK'`. -/
theorem pipctConstK'_nonneg {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ) (k : ℕ) :
    0 ≤ pipctConstK' P f k := by
  rw [pipctConstK'_def]
  let g : Fin P.n → ℝ := fun j ↦ 6 * Polynomial.Chebyshev.chebyshevTNorm
    (cellLeftPt P j) (cellRightPt P j) (iteratedDeriv k f) / ((k : ℝ) * Real.pi)
  exact le_trans (div_nonneg (mul_nonneg (by norm_num)
    (Polynomial.Chebyshev.chebyshevTNorm_nonneg _ _ _)) (by positivity))
    (Finset.le_sup' g (Finset.mem_univ ⟨0, P.hn⟩))

private lemma cell_ac {a b : ℝ} (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts) {k : ℕ}
    {f : ℝ → ℝ} (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (j : Fin P.n) :
    ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) (cellLeftPt P j)
      (cellRightPt P j) := fun m hm ↦ (hac m hm).mono <| by
  rw [uIcc_of_le (cellLeftPt_lt_cellRightPt P hstrict j).le, uIcc_of_le P.hab]
  exact Set.Icc_subset_Icc (a_le_cellLeftPt P j) (cellRightPt_le_b P j)

private lemma piProd_sum_le_two_div {k η : ℕ} (hk : 1 ≤ k) (hη : (k : ℝ) < (η : ℝ))
    {β₁ β₂ β₃ β₄ : ℤ} (h1 : 0 ≤ β₁) (h2 : 0 ≤ β₂) (h3 : -1 ≤ β₃) (h4 : -1 ≤ β₄) :
    (if k % 2 = 0 then Polynomial.Chebyshev.piProd (k / 2) 1 β₁ (η : ℝ) +
        Polynomial.Chebyshev.piProd (k / 2) 1 β₂ (η : ℝ)
      else Polynomial.Chebyshev.piProd (k / 2) 0 β₃ (η : ℝ) +
        Polynomial.Chebyshev.piProd (k / 2) 0 β₄ (η : ℝ)) ≤ 2 / ((η : ℝ) - (k : ℝ)) ^ k := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.mul_mod_right 2 s) h),
      Nat.mul_div_right s two_pos]
    exact (add_le_add (Polynomial.Chebyshev.piProd_le_inv_pow hk (Or.inl ⟨rfl, rfl, h1⟩) hη)
      (Polynomial.Chebyshev.piProd_le_inv_pow hk (Or.inl ⟨rfl, rfl, h2⟩) hη)).trans_eq (by ring)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), show (2 * s + 1) / 2 = s by omega]
    exact (add_le_add (Polynomial.Chebyshev.piProd_le_inv_pow hk (Or.inr ⟨rfl, rfl, h3⟩) hη)
      (Polynomial.Chebyshev.piProd_le_inv_pow hk (Or.inr ⟨rfl, rfl, h4⟩) hη)).trans_eq (by ring)

private lemma chebUpperBoundT_le_cell_delta {a_j b_j V_j : ℝ} (hab_j : a_j ≤ b_j) (hV : 0 ≤ V_j)
    {k n₀ n n_p_j n_q_j : ℕ} (hk : 1 ≤ k) (hn : n₀ ≤ n)
    (hnp : k + 1 ≤ n_p_j) (hnq1 : 1 ≤ n_q_j) (hd : n_p_j + n_q_j ≤ n + n₀ - k - 1) :
    chebUpperBoundT a_j b_j V_j k (n_p_j + n_q_j) n ≤
      ((b_j - a_j) / 2) ^ (k + 1) * (b_j - a_j) * (6 * V_j / ((k : ℝ) * Real.pi)) *
        (if n_p_j + n_q_j < n then 1 / (((n_p_j + n_q_j : ℕ) : ℝ) - (k : ℝ)) ^ k
        else 1 / ((n : ℝ) - (n₀ : ℝ) + 1) ^ k) := by
  let d := n_p_j + n_q_j
  have hk_pi : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have hpow_nn : 0 ≤ ((b_j - a_j) / 2) ^ (k + 2) :=
    pow_nonneg (div_nonneg (sub_nonneg.mpr hab_j) zero_le_two) _
  by_cases hlt : d < n
  · rw [chebUpperBoundT_of_lt hlt, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hgt : (k : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : k < d)
    have hpi := piProd_sum_le_two_div hk hgt (β₁ := 1) (β₂ := 2) (β₃ := 0) (β₄ := 1)
      (by decide) (by decide) (by decide) (by decide)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith : 4 * V_j ≤ 6 * V_j) hk_pi.le) hpow_nn)
      (div_nonneg zero_le_two (pow_pos (sub_pos.mpr hgt) k).le)
    refine ((mul_le_mul_of_nonneg_left hpi (by positivity)).trans hmul).trans_eq ?_
    rw [pow_succ ((b_j - a_j) / 2) (k + 1)]; ring
  · rw [chebUpperBoundT_of_ge (Nat.le_of_not_lt hlt), ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    let η : ℕ := 2 * n - d
    have hgt : (k : ℝ) < (η : ℝ) := by exact_mod_cast (by omega : k < η)
    have hpi := piProd_sum_le_two_div hk hgt (β₁ := 0) (β₂ := 1) (β₃ := -1) (β₄ := 0)
      (by decide) (by decide) (by decide) (by decide)
    have hnn0 : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hsub_ge : (n : ℝ) - (n₀ : ℝ) + 1 ≤ (η : ℝ) - (k : ℝ) := by
      have hcast : ((n - n₀ + k + 1 : ℕ) : ℝ) ≤ (η : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one] at hcast; linarith
    refine (mul_le_mul_of_nonneg_left (hpi.trans (div_le_div_of_nonneg_left zero_le_two
      (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hsub_ge k)))
      (by positivity)).trans_eq ?_
    rw [pow_succ ((b_j - a_j) / 2) (k + 1)]; ring

/-- Piecewise Chebyshev quadrature $L^1$ error estimate across a strict subdivision `P` of
$[a, b]$ in terms of mesh size `P.mesh`, `pipctConstK' P f k`, and `pipctDeltaStar`. -/
theorem sum_chebIntervalApprox_l1_le {a b : ℝ} (P : IntervalSubdivision a b)
    (hstrict : StrictMono P.pts) {k n₀ n : ℕ} (hk : 1 ≤ k) (hn0 : k + 2 ≤ n₀) (hn : n₀ ≤ n)
    {n_p n_q : Fin P.n → ℕ} (hnp : ∀ j, k + 1 ≤ n_p j) (hnq1 : ∀ j, 1 ≤ n_q j)
    (hd : ∀ j, n_p j + n_q j ≤ n + n₀ - k - 1) {f : ℝ → ℝ}
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint_cell : ∀ j : Fin P.n, IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f)
        (Polynomial.Chebyshev.affineIntervalMap (cellLeftPt P j) (cellRightPt P j) (Real.cos θ)))
      volume 0 Real.pi) :
    ∑ j : Fin P.n,
        (∫ t in cellLeftPt P j..cellRightPt P j,
          |f t - chebIntervalApprox (cellLeftPt P j) (cellRightPt P j) f
            (n_p j + n_q j) n t|) ≤
      (P.mesh / 2) ^ (k + 1) * (b - a) * pipctConstK' P f k *
        pipctDeltaStar P.hn k n₀ n n_p n_q := by
  let fk : Fin P.n → ℝ := fun j ↦ 6 * Polynomial.Chebyshev.chebyshevTNorm
    (cellLeftPt P j) (cellRightPt P j) (iteratedDeriv k f) / ((k : ℝ) * Real.pi)
  let δf : Fin P.n → ℝ := fun j ↦
    if n_p j + n_q j < n then 1 / (((n_p j + n_q j : ℕ) : ℝ) - (k : ℝ)) ^ k
    else 1 / ((n : ℝ) - (n₀ : ℝ) + 1) ^ k
  have hk_pi : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have hcell : ∀ j : Fin P.n,
      (∫ t in cellLeftPt P j..cellRightPt P j,
        |f t - chebIntervalApprox (cellLeftPt P j) (cellRightPt P j) f (n_p j + n_q j) n t|) ≤
      ((P.mesh / 2) ^ (k + 1) * pipctConstK' P f k * pipctDeltaStar P.hn k n₀ n n_p n_q) *
        cellLen P j := by
    intro j
    have h1 := integral_abs_sub_chebIntervalApprox_le (n := n) (d := n_p j + n_q j)
      (cellLeftPt_lt_cellRightPt P hstrict j) hk (by omega)
      (by have := hnp j; have := hnq1 j; omega)
      (by have := hd j; omega) (cell_ac P hstrict hac j) (hint_cell j)
    have h2 := chebUpperBoundT_le_cell_delta (cellLeftPt_le_cellRightPt P j)
      (Polynomial.Chebyshev.chebyshevTNorm_nonneg (cellLeftPt P j) (cellRightPt P j)
        (iteratedDeriv k f)) hk hn (hnp j) (hnq1 j) (hd j)
    rw [← cellLen_def] at h2
    have hmesh : (cellLen P j / 2) ^ (k + 1) ≤ (P.mesh / 2) ^ (k + 1) :=
      pow_le_pow_left₀ (div_nonneg (cellLen_nonneg P j) zero_le_two)
        (div_le_div_of_nonneg_right (cellLen_le_mesh P j) zero_le_two) (k + 1)
    have hδj0 : 0 ≤ δf j := by
      dsimp only [δf]; split_ifs
      · exact one_div_nonneg.mpr
          (pow_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by have := hnp j; omega))) k)
      · exact one_div_nonneg.mpr
          (pow_nonneg (by have : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith) k)
    have hk_le : fk j ≤ pipctConstK' P f k :=
      (pipctConstK'_def P f k).symm ▸ Finset.le_sup' (s := Finset.univ) fk (Finset.mem_univ j)
    have hδj_le : δf j ≤ pipctDeltaStar P.hn k n₀ n n_p n_q :=
      (pipctDeltaStar_def P.hn k n₀ n n_p n_q).symm ▸
        Finset.le_sup' (s := Finset.univ) δf (Finset.mem_univ j)
    have hk0 : 0 ≤ fk j := div_nonneg (mul_nonneg (by norm_num)
      (Polynomial.Chebyshev.chebyshevTNorm_nonneg _ _ _)) hk_pi.le
    have hm0 : 0 ≤ (P.mesh / 2) ^ (k + 1) := pow_nonneg (div_nonneg P.mesh_nonneg zero_le_two) _
    exact ((h1.trans h2).trans_eq (by dsimp only [fk, δf]; ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hmesh hk_le hk0 hm0) hδj_le
        hδj0 (mul_nonneg hm0 (pipctConstK'_nonneg P f k))) (cellLen_nonneg P j))
  refine (Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq ?_
  rw [← Finset.mul_sum, sum_cellLen]; ring

/-! ### 5. Cellwise Boutroux–Cartan PiPCT $L^1$ error estimates -/

/-- Cellwise Padé denominator ratio constant $K'' = \frac{4}{k \pi} \max_j (V_k^j q_j^*)$. -/
noncomputable def pipctConstK'' {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ)
    (k n : ℕ) (n_p n_q : Fin P.n → ℕ) (hnq1 : ∀ j, 1 ≤ n_q j) : ℝ :=
  4 * (Finset.sup' Finset.univ ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ fun j ↦
    Polynomial.Chebyshev.chebyshevTNorm (cellLeftPt P j) (cellRightPt P j) (iteratedDeriv k f) *
      pctDenRatio (pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j))
        (n_q j) (hnq1 j)) /
    ((k : ℝ) * Real.pi)

/-- Explicit unfolding of `pipctConstK''`. -/
theorem pipctConstK''_def {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ)
    (k n : ℕ) (n_p n_q : Fin P.n → ℕ) (hnq1 : ∀ j, 1 ≤ n_q j) :
    pipctConstK'' P f k n n_p n_q hnq1 =
      4 * (Finset.sup' Finset.univ ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ fun j ↦
        Polynomial.Chebyshev.chebyshevTNorm (cellLeftPt P j) (cellRightPt P j)
          (iteratedDeriv k f) *
          pctDenRatio (pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j))
            (n_q j) (hnq1 j)) /
        ((k : ℝ) * Real.pi) := by rfl

/-- Nonnegativity of `pipctConstK''`. -/
theorem pipctConstK''_nonneg {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ)
    (k n : ℕ) (n_p n_q : Fin P.n → ℕ) (hnq1 : ∀ j, 1 ≤ n_q j) :
    0 ≤ pipctConstK'' P f k n n_p n_q hnq1 := by
  rw [pipctConstK''_def]
  let Vq : Fin P.n → ℝ := fun j ↦ Polynomial.Chebyshev.chebyshevTNorm
    (cellLeftPt P j) (cellRightPt P j) (iteratedDeriv k f) * pctDenRatio
    (pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)) (n_q j) (hnq1 j)
  exact div_nonneg (mul_nonneg (by norm_num) (le_trans (mul_nonneg
    (Polynomial.Chebyshev.chebyshevTNorm_nonneg _ _ _) (pctDenRatio_nonneg _ _ (hnq1 ⟨0, P.hn⟩)))
    (Finset.le_sup' (s := Finset.univ) Vq (Finset.mem_univ ⟨0, P.hn⟩)))) (by positivity)

/-- Explicit PiPCT error constant $K = \max(1, P.\mathrm{mesh} / 2) K' + K''$. -/
noncomputable def pipctConstK {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ)
    (k n : ℕ) (n_p n_q : Fin P.n → ℕ) (hnq1 : ∀ j, 1 ≤ n_q j) : ℝ :=
  max 1 (P.mesh / 2) * pipctConstK' P f k + pipctConstK'' P f k n n_p n_q hnq1

/-- Explicit unfolding of `pipctConstK`. -/
theorem pipctConstK_def {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ)
    (k n : ℕ) (n_p n_q : Fin P.n → ℕ) (hnq1 : ∀ j, 1 ≤ n_q j) :
    pipctConstK P f k n n_p n_q hnq1 =
      max 1 (P.mesh / 2) * pipctConstK' P f k + pipctConstK'' P f k n n_p n_q hnq1 := by rfl

/-- Nonnegativity of `pipctConstK`. -/
theorem pipctConstK_nonneg {a b : ℝ} (P : IntervalSubdivision a b) (f : ℝ → ℝ)
    (k n : ℕ) (n_p n_q : Fin P.n → ℕ) (hnq1 : ∀ j, 1 ≤ n_q j) :
    0 ≤ pipctConstK P f k n n_p n_q hnq1 :=
  (pipctConstK_def P f k n n_p n_q hnq1).symm ▸ add_nonneg (mul_nonneg
    (zero_le_one.trans (le_max_left 1 _)) (pipctConstK'_nonneg P f k))
    (pipctConstK''_nonneg P f k n n_p n_q hnq1)

/-- Strict positivity $0 < K$ of `pipctConstK` under cellwise Padé normality. -/
theorem pipctConstK_pos {a b : ℝ} (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    {k n₀ n : ℕ} (hk : 1 ≤ k) (hn : n₀ ≤ n) {n_p n_q : Fin P.n → ℕ}
    (hnp : ∀ j, k + 1 ≤ n_p j) (hnq1 : ∀ j, 1 ≤ n_q j)
    (hd : ∀ j, n_p j + n_q j ≤ n + n₀ - k - 1) {f : ℝ → ℝ}
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint_cell : ∀ j : Fin P.n, IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap (cellLeftPt P j) (cellRightPt P j) (Real.cos θ)))
      volume 0 Real.pi)
    (hA : ∀ j : Fin P.n,
      (pctAMatrix (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)).det ≠ 0)
    (hA1 : ∀ j : Fin P.n,
      (pctAMatrix (cellLeftPt P j) (cellRightPt P j) f n (n_p j + 1) (n_q j)).det ≠ 0) :
    0 < pipctConstK P f k n n_p n_q hnq1 := by
  let j₀ : Fin P.n := ⟨0, P.hn⟩
  let Vq : Fin P.n → ℝ := fun j ↦ Polynomial.Chebyshev.chebyshevTNorm
    (cellLeftPt P j) (cellRightPt P j) (iteratedDeriv k f) * pctDenRatio
    (pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)) (n_q j) (hnq1 j)
  have hV0 := chebTNorm_pos_of_det_succ_ne_zero (cellLeftPt_lt_cellRightPt P hstrict j₀) hk hn
    (hnp j₀) (hnq1 j₀) (hd j₀) (cell_ac P hstrict hac j₀) (hint_cell j₀) (hA1 j₀)
  have hq0 := pctDenRatio_pos (hnq1 j₀) (coeff_n_q_pctDenPoly_ne_zero (hA j₀) (hA1 j₀))
  have hK''_pos : 0 < pipctConstK'' P f k n n_p n_q hnq1 :=
    (pipctConstK''_def P f k n n_p n_q hnq1).symm ▸ div_pos (mul_pos (by norm_num)
      ((mul_pos hV0 hq0).trans_le (Finset.le_sup' (s := Finset.univ) Vq (Finset.mem_univ j₀))))
      (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos)
  exact (pipctConstK_def P f k n n_p n_q hnq1).symm ▸ add_pos_of_nonneg_of_pos
    (mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (pipctConstK'_nonneg P f k)) hK''_pos

/-- Subset $\mathcal{I}_{\mathbf{n}_q} \subseteq [a, b]$ avoiding the pullback of the cellwise
Boutroux–Cartan exceptional disks `(c j i, r j i)`. -/
def pipctGoodSet {a b : ℝ} (P : IntervalSubdivision a b) {m : Fin P.n → ℕ}
    (c : ∀ j, Fin (m j) → ℂ) (r : ∀ j, Fin (m j) → ℝ) : Set ℝ :=
  ⋃ j : Fin P.n, {t ∈ cellIcc P j | Complex.exp (Complex.I * Real.arccos
    (Polynomial.Chebyshev.affineIntervalInv (cellLeftPt P j) (cellRightPt P j) t)) ∉
      ⋃ i, Metric.closedBall (c j i) (r j i)}

/-- Explicit unfolding of `pipctGoodSet`. -/
theorem pipctGoodSet_def {a b : ℝ} (P : IntervalSubdivision a b) {m : Fin P.n → ℕ}
    (c : ∀ j, Fin (m j) → ℂ) (r : ∀ j, Fin (m j) → ℝ) :
    pipctGoodSet P c r = ⋃ j : Fin P.n, {t ∈ cellIcc P j | Complex.exp (Complex.I *
      Real.arccos (Polynomial.Chebyshev.affineIntervalInv (cellLeftPt P j) (cellRightPt P j) t))
        ∉ ⋃ i, Metric.closedBall (c j i) (r j i)} := by rfl

private lemma continuous_cellCircleMap (a_j b_j : ℝ) :
    Continuous fun t : ℝ ↦ Complex.exp
      (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a_j b_j t)) :=
  Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp <|
    Real.continuous_arccos.comp (Polynomial.Chebyshev.continuous_affineIntervalInv a_j b_j)

private lemma isOpen_avoid_balls (a_j b_j : ℝ) {m : ℕ} (c : Fin m → ℂ) (r : Fin m → ℝ) :
    IsOpen {t : ℝ | Complex.exp (Complex.I * Real.arccos
      (Polynomial.Chebyshev.affineIntervalInv a_j b_j t)) ∉
        ⋃ i, Metric.closedBall (c i) (r i)} :=
  (isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall).isOpen_compl.preimage
    (continuous_cellCircleMap a_j b_j)

private lemma continuousOn_pctEvalR_of_root_cover {a_j b_j : ℝ} {f : ℝ → ℝ}
    {n n_p_j n_q_j m_j : ℕ} {c_j : Fin m_j → ℂ} {r_j : Fin m_j → ℝ}
    (hcov : ∀ z : ℂ, ((pctDenPoly a_j b_j f n n_p_j n_q_j).map Complex.ofRealHom).IsRoot z →
      ∃ i, z ∈ Metric.closedBall (c_j i) (r_j i))
    {s : Set ℝ} (hs : ∀ t ∈ s, Complex.exp
      (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a_j b_j t)) ∉
        ⋃ i, Metric.closedBall (c_j i) (r_j i)) :
    ContinuousOn (pctEvalR a_j b_j f n n_p_j n_q_j) s := by
  let z_map : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a_j b_j t))
  let P_ℂ : ℂ[X] := (pctNumPoly a_j b_j f n n_p_j n_q_j).map Complex.ofRealHom
  let Q_ℂ : ℂ[X] := (pctDenPoly a_j b_j f n n_p_j n_q_j).map Complex.ofRealHom
  have hcz : Continuous z_map := continuous_cellCircleMap a_j b_j
  exact Complex.continuous_re.comp_continuousOn
    (((P_ℂ.continuous.comp hcz).continuousOn).div ((Q_ℂ.continuous.comp hcz).continuousOn)
      fun t ht h0 ↦ let ⟨i, hi⟩ := hcov (z_map t) h0; hs t ht (Set.mem_iUnion.mpr ⟨i, hi⟩))

private lemma setIntegral_lt_mul_cellLen_of_lt {a_j b_j M : ℝ} (hab_j : a_j < b_j)
    (hM : 0 < M) {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Set.Ioo a_j b_j)
    {u : ℝ → ℝ} (hu_int : IntegrableOn u s volume) (hu_lt : ∀ t ∈ s, u t < M) :
    ∫ t in s, u t < M * (b_j - a_j) := by
  have hs_lt_top : volume s < ⊤ :=
    lt_of_le_of_lt (measure_mono hs_sub) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  rcases eq_zero_or_pos (volume s) with hs0 | hs_pos
  · rw [Measure.restrict_eq_zero.mpr hs0, integral_zero_measure]
    exact mul_pos hM (sub_pos.mpr hab_j)
  · have hM_int : IntegrableOn (fun _ : ℝ ↦ M) s volume := integrableOn_const hs_lt_top.ne
    have hdiff_nn : 0 ≤ᵐ[volume.restrict s] fun t ↦ M - u t := (ae_restrict_iff' hs_meas).mpr <|
      Filter.Eventually.of_forall fun t ht ↦ (sub_pos.mpr (hu_lt t ht)).le
    have hpos : 0 < ∫ t in s, (M - u t) :=
      (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn (hM_int.sub hu_int)).mpr
        (hs_pos.trans_le (measure_mono fun t ht ↦ ⟨(sub_pos.mpr (hu_lt t ht)).ne', ht⟩))
    rw [integral_sub hM_int hu_int, setIntegral_const, smul_eq_mul, sub_pos] at hpos
    exact hpos.trans_le ((mul_comm (volume.real s) M).trans_le (mul_le_mul_of_nonneg_left
      ((MeasureTheory.measureReal_mono hs_sub
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).trans_eq
        (Real.volume_real_Ioo_of_le hab_j.le)) hM.le))

/-- Explicit $L^1$ error estimate for the PiPCT approximant valid for all smoothness orders
$1 \le k$, with explicit cellwise Boutroux–Cartan exceptional disk covers and constants
`pipctConstK'` and `pipctConstK''`. -/
theorem pipct_error_estimate_explicit {a b : ℝ} (P : IntervalSubdivision a b)
    (hstrict : StrictMono P.pts) {k n₀ n : ℕ} (hk : 1 ≤ k) (hn0 : k + 2 ≤ n₀) (hn : n₀ ≤ n)
    {n_p n_q : Fin P.n → ℕ} (hnp : ∀ j, k + 1 ≤ n_p j) (hnq1 : ∀ j, 1 ≤ n_q j)
    (hd : ∀ j, n_p j + n_q j ≤ n + n₀ - k - 1) {f : ℝ → ℝ}
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint_cell : ∀ j : Fin P.n, IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap (cellLeftPt P j) (cellRightPt P j) (Real.cos θ)))
      volume 0 Real.pi)
    (hA : ∀ j : Fin P.n,
      (pctAMatrix (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)).det ≠ 0)
    (hA1 : ∀ j : Fin P.n,
      (pctAMatrix (cellLeftPt P j) (cellRightPt P j) f n (n_p j + 1) (n_q j)).det ≠ 0) :
    let η : Fin P.n → ℕ := fun j ↦
      if n_p j + n_q j < n then n_p j else min (n_p j + 1) (2 * n - (n_p j + n_q j))
    let H_sup : Fin P.n → ℝ := fun j ↦
      (((n_q j : ℝ) * max 1 ((n_q j : ℝ) * cellLen P j)) / ((η j : ℝ) - (k : ℝ)) ^ k) ^
        (1 / (n_q j : ℝ))
    ∃ (m : Fin P.n → ℕ) (_ : ∀ j, 1 ≤ m j) (_ : ∀ j, m j ≤ n_q j)
      (c : ∀ j, Fin (m j) → ℂ) (r : ∀ j, Fin (m j) → ℝ),
      (∀ j i, 0 < r j i) ∧ (∀ j, ∑ i, r j i ≤ 2 * Real.exp 1 * H_sup j) ∧
      (∀ j (z : ℂ), ((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)).map
        Complex.ofRealHom).IsRoot z → ∃ i, z ∈ Metric.closedBall (c j i) (r j i)) ∧
      pipctGoodSet P c r ⊆ Set.Icc a b ∧ MeasurableSet (pipctGoodSet P c r) ∧
      ∀ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∫ t in pipctGoodSet P c r, |f t - pipctEval P f n n_p n_q t| <
          (P.mesh / 2) ^ (k + 1) * (b - a) * pipctConstK' P f k *
              pipctDeltaStar P.hn k n₀ n n_p n_q +
            (pipctConstK'' P f k n n_p n_q hnq1 / (2 * (pipctMinDenDeg P.hn n_q : ℝ)) ^ ν) *
              (P.mesh / 2) ^ ((k : ℝ) + 1 - ν) * (b - a) := by
  intro η H_sup
  have hab : a < b := (P.isStrictIntervalSubdivision hstrict).lt_of_pos P.hn
  choose m hm1 hmn c r hspec using fun j : Fin P.n ↦ abs_chebInterval_sub_pctEvalR_lt
    (cellLeftPt_lt_cellRightPt P hstrict j) hk hn (hnp j) (hnq1 j) (hd j)
    (cell_ac P hstrict hac j) (hint_cell j) (hA j) (hA1 j)
  refine ⟨m, hm1, hmn, c, r, (fun j ↦ (hspec j).1), (fun j ↦ by
    simpa only [H_sup, η, cellLen_def] using (hspec j).2.1), (fun j ↦ (hspec j).2.2.1), ?_⟩
  let z_map : Fin P.n → ℝ → ℂ := fun j t ↦ Complex.exp (Complex.I * Real.arccos
    (Polynomial.Chebyshev.affineIntervalInv (cellLeftPt P j) (cellRightPt P j) t))
  let B : Fin P.n → Set ℂ := fun j ↦ ⋃ i, Metric.closedBall (c j i) (r j i)
  let I_open : Fin P.n → Set ℝ := fun j ↦ {t ∈ cellIoo P j | z_map j t ∉ B j}
  have hopen_pre : ∀ j : Fin P.n, IsOpen {t : ℝ | z_map j t ∉ B j} :=
    fun j ↦ isOpen_avoid_balls (cellLeftPt P j) (cellRightPt P j) (c j) (r j)
  have hmeas_open : ∀ j : Fin P.n, MeasurableSet (I_open j) :=
    fun j ↦ (cellIoo_def P j ▸ measurableSet_Ioo).inter (hopen_pre j).measurableSet
  refine ⟨Set.iUnion_subset fun j _ ht ↦ cellIcc_subset_Icc P j ht.1,
    MeasurableSet.iUnion fun j ↦ (cellIcc_def P j ▸ measurableSet_Icc).inter
      (hopen_pre j).measurableSet, fun ν hν ↦ ?_⟩
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    simpa only [iteratedDeriv_zero, uIcc_of_le hab.le] using (hac 0 (Nat.zero_le k)).continuousOn
  have hoo_sub_icc : ∀ j, cellIoo P j ⊆ cellIcc P j :=
    fun j ↦ cellIoo_def P j ▸ cellIcc_def P j ▸ Set.Ioo_subset_Icc_self
  have hae_union : (⋃ j : Fin P.n, I_open j) =ᵐ[volume] pipctGoodSet P c r := by
    have hsub_u : (⋃ j : Fin P.n, I_open j) ⊆ pipctGoodSet P c r :=
      Set.iUnion_mono fun j _ ht ↦ ⟨hoo_sub_icc j ht.1, ht.2⟩
    have hdiff_sub : pipctGoodSet P c r \ (⋃ j : Fin P.n, I_open j) ⊆
        ⋃ j : Fin P.n, ({cellLeftPt P j, cellRightPt P j} : Set ℝ) := fun t ⟨ht_in, ht_not⟩ ↦ by
      obtain ⟨j, hj1, hj2⟩ := Set.mem_iUnion.mp ht_in
      have hno : t ∉ cellIoo P j := fun hoo ↦ ht_not (Set.mem_iUnion.mpr ⟨j, hoo, hj2⟩)
      rw [cellIcc_def] at hj1; rw [cellIoo_def, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hno
      exact Set.mem_iUnion.mpr ⟨j, hno.imp (le_antisymm · hj1.1) (le_antisymm hj1.2 ·)⟩
    exact (ae_eq_set.mpr ⟨measure_mono_null hdiff_sub ((Set.countable_iUnion fun _ ↦
      (Set.Finite.insert _ (Set.finite_singleton _)).countable).measure_zero volume),
      by rw [Set.sdiff_eq_empty.mpr hsub_u, measure_empty]⟩).symm
  let C_j : Fin P.n → ℝ → ℝ :=
    fun j ↦ chebIntervalApprox (cellLeftPt P j) (cellRightPt P j) f (n_p j + n_q j) n
  let R_j : Fin P.n → ℝ → ℝ :=
    fun j ↦ pctEvalR (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)
  let Vq : Fin P.n → ℝ := fun j ↦ Polynomial.Chebyshev.chebyshevTNorm
    (cellLeftPt P j) (cellRightPt P j) (iteratedDeriv k f) * pctDenRatio
    (pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)) (n_q j) (hnq1 j)
  let M_cell : Fin P.n → ℝ := fun j ↦ (1 / (2 * (n_q j : ℝ)) ^ ν) *
    (4 * Vq j / ((k : ℝ) * Real.pi)) * (cellLen P j / 2) ^ ((k : ℝ) + 1 - ν)
  have hpt_cell : ∀ j t, t ∈ I_open j → |C_j j t - R_j j t| < M_cell j := fun j t ht ↦ by
    have h1 := hoo_sub_icc j ht.1; rw [cellIcc_def] at h1
    simpa only [C_j, R_j, M_cell, Vq, chebIntervalApprox_def, cellLen_def, mul_assoc] using
      (hspec j).2.2.2 ν hν t h1 ht.2
  have hk_pi : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have hM_pos : ∀ j : Fin P.n, 0 < M_cell j := fun j ↦ by
    have hV := chebTNorm_pos_of_det_succ_ne_zero (cellLeftPt_lt_cellRightPt P hstrict j) hk hn
      (hnp j) (hnq1 j) (hd j) (cell_ac P hstrict hac j) (hint_cell j) (hA1 j)
    have hq := pctDenRatio_pos (hnq1 j) (coeff_n_q_pctDenPoly_ne_zero (hA j) (hA1 j))
    have : (0 : ℝ) < (n_q j : ℝ) := Nat.cast_pos.mpr (hnq1 j)
    have := cellLen_pos P hstrict j; positivity
  have hcont_R : ∀ j : Fin P.n, ContinuousOn (R_j j) (I_open j) := fun j ↦
    continuousOn_pctEvalR_of_root_cover (hspec j).2.2.1 fun _ (ht : _ ∈ I_open j) ↦ ht.2
  have hint_fC : ∀ j : Fin P.n, IntegrableOn (fun t ↦ |f t - C_j j t|) (cellIcc P j) volume :=
    fun j ↦ cellIcc_def P j ▸ ((hf_cont.mono (cellIcc_def P j ▸ cellIcc_subset_Icc P j)).sub
      (continuous_chebIntervalApprox _ _ _ _ _).continuousOn).abs.integrableOn_Icc
  have hint_CR_open : ∀ j : Fin P.n,
      IntegrableOn (fun t ↦ |C_j j t - R_j j t|) (I_open j) volume := fun j ↦
    (integrableOn_const (C := M_cell j) (lt_of_le_of_lt
      (measure_mono fun _ (ht : _ ∈ I_open j) ↦ ht.1)
      (by rw [cellIoo_def, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne).mono'
      (((continuous_chebIntervalApprox _ _ _ _ _).continuousOn.sub
        (hcont_R j)).abs.aestronglyMeasurable (hmeas_open j))
      ((ae_restrict_iff' (hmeas_open j)).mpr <| Filter.Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact (hpt_cell j t ht).le)
  let g_err : ℝ → ℝ := fun t ↦ |f t - pipctEval P f n n_p n_q t|
  have htri_pt : ∀ j t, |f t - R_j j t| ≤ |f t - C_j j t| + |C_j j t - R_j j t| := fun j t ↦
    (congrArg abs (by ring : f t - R_j j t = (f t - C_j j t) + (C_j j t - R_j j t))).trans_le
      (abs_add_le _ _)
  have hint_fR_open : ∀ j : Fin P.n, IntegrableOn (fun t ↦ |f t - R_j j t|) (I_open j) volume :=
    fun j ↦ (((hint_fC j).mono_set fun _ (ht : _ ∈ I_open j) ↦ hoo_sub_icc j ht.1).add
      (hint_CR_open j)).mono' (((hf_cont.mono fun _ (ht : _ ∈ I_open j) ↦
        cellIcc_subset_Icc P j (hoo_sub_icc j ht.1)).sub (hcont_R j)).abs.aestronglyMeasurable
        (hmeas_open j)) ((ae_restrict_iff' (hmeas_open j)).mpr <|
          Filter.Eventually.of_forall fun t _ ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact htri_pt j t)
  have heq_g : ∀ j : Fin P.n, Set.EqOn g_err (fun t ↦ |f t - R_j j t|) (I_open j) :=
    fun j t ht ↦ by dsimp only [g_err, R_j]; rw [pipctEval_of_mem_cellIoo P f n n_p n_q ht.1]
  have hint_eq_sum :
      ∫ t in pipctGoodSet P c r, g_err t = ∑ j : Fin P.n, ∫ t in I_open j, g_err t := by
    rw [← MeasureTheory.setIntegral_congr_set hae_union,
      show (⋃ j : Fin P.n, I_open j) = ⋃ j ∈ (Finset.univ : Finset (Fin P.n)), I_open j by simp,
      MeasureTheory.integral_biUnion_finset Finset.univ (fun j _ ↦ hmeas_open j)
        (fun i _ j _ hij ↦ (disjoint_cellIoo P hij).mono
          (fun _ (ht : _ ∈ I_open i) ↦ ht.1) (fun _ (ht : _ ∈ I_open j) ↦ ht.1))
        (fun j _ ↦ (hint_fR_open j).congr_fun (heq_g j).symm (hmeas_open j))]
  have hcell_split : ∀ j : Fin P.n, ∫ t in I_open j, g_err t ≤
      (∫ t in cellLeftPt P j..cellRightPt P j, |f t - C_j j t|) +
        ∫ t in I_open j, |C_j j t - R_j j t| := fun j ↦ by
    have hint_fC_o := (hint_fC j).mono_set fun _ (ht : _ ∈ I_open j) ↦ hoo_sub_icc j ht.1
    have htri := (integral_add hint_fC_o (hint_CR_open j)).symm ▸ setIntegral_mono_on
      (hint_fR_open j) (hint_fC_o.add (hint_CR_open j)) (hmeas_open j) fun t _ ↦ htri_pt j t
    have hfC_le : ∫ t in I_open j, |f t - C_j j t| ≤
        ∫ t in cellLeftPt P j..cellRightPt P j, |f t - C_j j t| := by
      rw [intervalIntegral.integral_of_le (cellLeftPt_le_cellRightPt P j),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← cellIcc_def]
      exact setIntegral_mono_set (hint_fC j) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ (ht : _ ∈ I_open j) ↦ hoo_sub_icc j ht.1)
    exact (MeasureTheory.setIntegral_congr_fun (μ := volume) (hmeas_open j) (heq_g j)).trans_le
      (htri.trans (add_le_add_left hfC_le _))
  let K'' := pipctConstK'' P f k n n_p n_q hnq1
  let qmin : ℝ := pipctMinDenDeg P.hn n_q
  have hterm2_cell : ∀ j : Fin P.n, ∫ t in I_open j, |C_j j t - R_j j t| <
      ((K'' / (2 * qmin) ^ ν) * (P.mesh / 2) ^ ((k : ℝ) + 1 - ν)) * cellLen P j := fun j ↦ by
    have hlt_M := (cellLen_def P j).symm ▸ setIntegral_lt_mul_cellLen_of_lt
      (cellLeftPt_lt_cellRightPt P hstrict j) (hM_pos j) (hmeas_open j)
      (fun _ (ht : _ ∈ I_open j) ↦ cellIoo_def P j ▸ ht.1) (hint_CR_open j) (hpt_cell j)
    have hmin_pos : 0 < 2 * qmin :=
      mul_pos two_pos (Nat.cast_pos.mpr (one_le_pipctMinDenDeg P.hn hnq1))
    have hnq_mono : 1 / (2 * (n_q j : ℝ)) ^ ν ≤ 1 / (2 * qmin) ^ ν := one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos hmin_pos ν) (Real.rpow_le_rpow hmin_pos.le
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pipctMinDenDeg_le P.hn n_q j))
          zero_le_two) hν.1.le)
    have hK''_le : 4 * Vq j / ((k : ℝ) * Real.pi) ≤ K'' := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (s := Finset.univ) Vq (Finset.mem_univ j))
        (by norm_num)) hk_pi.le).trans_eq (pipctConstK''_def P f k n n_p n_q hnq1).symm
    have hmesh_rpow : (cellLen P j / 2) ^ ((k : ℝ) + 1 - ν) ≤ (P.mesh / 2) ^ ((k : ℝ) + 1 - ν) :=
      Real.rpow_le_rpow (div_nonneg (cellLen_nonneg P j) zero_le_two)
        (div_le_div_of_nonneg_right (cellLen_le_mesh P j) zero_le_two)
        (by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith [hν.2])
    have hVq_nn : 0 ≤ 4 * Vq j / ((k : ℝ) * Real.pi) := div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (Polynomial.Chebyshev.chebyshevTNorm_nonneg _ _ _)
        (pctDenRatio_nonneg _ _ (hnq1 j)))) hk_pi.le
    have h12 : (1 / (2 * (n_q j : ℝ)) ^ ν) * (4 * Vq j / ((k : ℝ) * Real.pi)) ≤
        K'' / (2 * qmin) ^ ν := by
      rw [div_eq_inv_mul K'', ← one_div]
      exact mul_le_mul hnq_mono hK''_le hVq_nn
        (one_div_nonneg.mpr (Real.rpow_nonneg hmin_pos.le ν))
    exact hlt_M.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul h12 hmesh_rpow
      (Real.rpow_nonneg (div_nonneg (cellLen_nonneg P j) zero_le_two) _)
      (div_nonneg (hVq_nn.trans hK''_le) (Real.rpow_nonneg hmin_pos.le ν))) (cellLen_nonneg P j))
  have hterm2 : ∑ j : Fin P.n, ∫ t in I_open j, |C_j j t - R_j j t| <
      (K'' / (2 * qmin) ^ ν) * (P.mesh / 2) ^ ((k : ℝ) + 1 - ν) * (b - a) := by
    have h := Finset.sum_lt_sum_of_nonempty ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ fun j _ ↦ hterm2_cell j
    rwa [← Finset.mul_sum, sum_cellLen] at h
  calc ∫ t in pipctGoodSet P c r, g_err t
      = ∑ j : Fin P.n, ∫ t in I_open j, g_err t := hint_eq_sum
    _ ≤ (∑ j : Fin P.n, ∫ t in cellLeftPt P j..cellRightPt P j, |f t - C_j j t|) +
          ∑ j : Fin P.n, ∫ t in I_open j, |C_j j t - R_j j t| :=
      (Finset.sum_le_sum fun j _ ↦ hcell_split j).trans_eq Finset.sum_add_distrib
    _ < _ := add_lt_add_of_le_of_lt
      (sum_chebIntervalApprox_l1_le P hstrict hk hn0 hn hnp hnq1 hd hac hint_cell) hterm2

private lemma pipct_explicit_bound_le_const {a b : ℝ} (P : IntervalSubdivision a b)
    (hstrict : StrictMono P.pts) {k n₀ n : ℕ} (hn : n₀ ≤ n) {n_p n_q : Fin P.n → ℕ}
    (hnp : ∀ j, k + 1 ≤ n_p j) (hnq1 : ∀ j, 1 ≤ n_q j) (f : ℝ → ℝ) {ν : ℝ}
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    (P.mesh / 2) ^ (k + 1) * (b - a) * pipctConstK' P f k * pipctDeltaStar P.hn k n₀ n n_p n_q +
        (pipctConstK'' P f k n n_p n_q hnq1 / (2 * (pipctMinDenDeg P.hn n_q : ℝ)) ^ ν) *
          (P.mesh / 2) ^ ((k : ℝ) + 1 - ν) * (b - a) ≤
      pipctConstK P f k n n_p n_q hnq1 * (b - a) * pipctDelta P.hn k n₀ n n_p n_q ν *
        (P.mesh / 2) ^ ((k : ℝ) + 1 - ν) := by
  let h2 : ℝ := P.mesh / 2
  have hh2_pos : 0 < h2 := div_pos (mesh_pos P hstrict) two_pos
  have hh2_split : h2 ^ (k + 1) = h2 ^ ν * h2 ^ ((k : ℝ) + 1 - ν) := by
    rw [← Real.rpow_natCast h2 (k + 1), ← Real.rpow_add hh2_pos]; congr 1; push_cast; ring
  have hh2_nu_le : h2 ^ ν ≤ max 1 h2 := by
    rcases le_or_gt h2 1 with hle | hgt
    · exact (Real.rpow_le_one hh2_pos.le hle hν.1.le).trans (le_max_left 1 h2)
    · exact (Real.rpow_le_rpow_of_exponent_le hgt.le hν.2.le).trans
        (by rw [Real.rpow_one]; exact le_max_right 1 h2)
  have hfac_pos : 0 < (b - a) * h2 ^ ((k : ℝ) + 1 - ν) := mul_pos
    (sub_pos.mpr ((P.isStrictIntervalSubdivision hstrict).lt_of_pos P.hn))
    (Real.rpow_pos_of_pos hh2_pos _)
  let Δ := pipctDelta P.hn k n₀ n n_p n_q ν
  have hΔ1 : pipctDeltaStar P.hn k n₀ n n_p n_q ≤ Δ :=
    (le_max_left _ _).trans_eq (pipctDelta_def P.hn k n₀ n n_p n_q ν).symm
  have hΔ2 : 1 / (2 * (pipctMinDenDeg P.hn n_q : ℝ)) ^ ν ≤ Δ :=
    (le_max_right _ _).trans_eq (pipctDelta_def P.hn k n₀ n n_p n_q ν).symm
  have hK'_nn : 0 ≤ pipctConstK' P f k := pipctConstK'_nonneg P f k
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right hh2_nu_le hK'_nn) hΔ1
    (pipctDeltaStar_pos P.hn hn hnp).le (mul_nonneg (zero_le_one.trans (le_max_left 1 h2)) hK'_nn)
  have ht1 : h2 ^ (k + 1) * (b - a) * pipctConstK' P f k * pipctDeltaStar P.hn k n₀ n n_p n_q ≤
      (max 1 h2 * pipctConstK' P f k) * (b - a) * Δ * h2 ^ ((k : ℝ) + 1 - ν) := by
    rw [hh2_split]
    exact ((mul_le_mul_of_nonneg_right hm hfac_pos.le).trans_eq' (by ring)).trans_eq (by ring)
  have ht2 : (pipctConstK'' P f k n n_p n_q hnq1 / (2 * (pipctMinDenDeg P.hn n_q : ℝ)) ^ ν) *
        h2 ^ ((k : ℝ) + 1 - ν) * (b - a) ≤
      pipctConstK'' P f k n n_p n_q hnq1 * (b - a) * Δ * h2 ^ ((k : ℝ) + 1 - ν) :=
    ((mul_le_mul_of_nonneg_right hΔ2 (mul_nonneg (pipctConstK''_nonneg P f k n n_p n_q hnq1)
      hfac_pos.le)).trans_eq' (by ring)).trans_eq (by ring)
  exact (add_le_add ht1 ht2).trans_eq (by rw [pipctConstK_def]; dsimp only [h2, Δ]; ring)

/-- Consolidated $L^1(\mathcal{I}_{\mathbf{n}_q})$ error estimate for the PiPCT approximant for
$k > 1$ with a positive constant $K > 0$, combined decay parameter `pipctDelta`, and explicit
cellwise Boutroux–Cartan exceptional disk covers. -/
theorem pipct_error_estimate {a b : ℝ} (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    {k n₀ n : ℕ} (hk : 1 < k) (hn0 : k + 2 ≤ n₀) (hn : n₀ ≤ n)
    {n_p n_q : Fin P.n → ℕ} (hnp : ∀ j, k + 1 ≤ n_p j) (hnq1 : ∀ j, 1 ≤ n_q j)
    (hd : ∀ j, n_p j + n_q j ≤ n + n₀ - k - 1) {f : ℝ → ℝ}
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint_cell : ∀ j : Fin P.n, IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap (cellLeftPt P j) (cellRightPt P j) (Real.cos θ)))
      volume 0 Real.pi)
    (hA : ∀ j : Fin P.n,
      (pctAMatrix (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)).det ≠ 0)
    (hA1 : ∀ j : Fin P.n,
      (pctAMatrix (cellLeftPt P j) (cellRightPt P j) f n (n_p j + 1) (n_q j)).det ≠ 0) :
    let η : Fin P.n → ℕ := fun j ↦
      if n_p j + n_q j < n then n_p j else min (n_p j + 1) (2 * n - (n_p j + n_q j))
    let H_sup : Fin P.n → ℝ := fun j ↦
      (((n_q j : ℝ) * max 1 ((n_q j : ℝ) * cellLen P j)) / ((η j : ℝ) - (k : ℝ)) ^ k) ^
        (1 / (n_q j : ℝ))
    ∃ K > 0,
      ∃ (m : Fin P.n → ℕ) (_ : ∀ j, 1 ≤ m j) (_ : ∀ j, m j ≤ n_q j)
        (c : ∀ j, Fin (m j) → ℂ) (r : ∀ j, Fin (m j) → ℝ),
        (∀ j i, 0 < r j i) ∧ (∀ j, ∑ i, r j i ≤ 2 * Real.exp 1 * H_sup j) ∧
        (∀ j (z : ℂ), ((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)).map
          Complex.ofRealHom).IsRoot z → ∃ i, z ∈ Metric.closedBall (c j i) (r j i)) ∧
        pipctGoodSet P c r ⊆ Set.Icc a b ∧ MeasurableSet (pipctGoodSet P c r) ∧
        ∀ ν ∈ Set.Ioo (0 : ℝ) 1,
          ∫ t in pipctGoodSet P c r, |f t - pipctEval P f n n_p n_q t| <
            K * (b - a) * pipctDelta P.hn k n₀ n n_p n_q ν *
              (P.mesh / 2) ^ ((k : ℝ) + 1 - ν) := by
  obtain ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hsub, hmeas, hbd⟩ :=
    pipct_error_estimate_explicit P hstrict hk.le hn0 hn hnp hnq1 hd hac hint_cell hA hA1
  exact ⟨pipctConstK P f k n n_p n_q hnq1,
    pipctConstK_pos P hstrict hk.le hn hnp hnq1 hd hac hint_cell hA hA1,
    m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hsub, hmeas, fun ν hν ↦
    (hbd ν hν).trans_le (pipct_explicit_bound_le_const P hstrict hn hnp hnq1 f hν)⟩

/-! ### 6. Uniform-partition Boutroux–Cartan scale behavior and $L^1$ convergence rate -/

/-- Uniform bound on `chebyshevTNorm` over any subinterval $[c, d] \subseteq [a, b]$ from a
pointwise derivative bound $|g'(x)| \le M$ on $[a, b]$. -/
theorem chebyshevTNorm_le_pi_mul_bound {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    {g : ℝ → ℝ} {M : ℝ} (hbd : ∀ x ∈ Set.Icc a b, |deriv g x| ≤ M)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv g (Polynomial.Chebyshev.affineIntervalMap c d (Real.cos θ)))
      volume 0 Real.pi) :
    Polynomial.Chebyshev.chebyshevTNorm c d g ≤ Real.pi * M := by
  rw [Polynomial.Chebyshev.chebyshevTNorm_def]
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on Real.pi_pos.le hint.abs intervalIntegrable_const
      fun θ _ ↦ hbd _ (Set.Icc_subset_Icc hac hdb
        (Polynomial.Chebyshev.affineIntervalMap_mem_Icc hcd
          ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩))

private lemma pipctConstK_le_of_bound {a b : ℝ} (P : IntervalSubdivision a b) {k n : ℕ}
    (hk : 1 ≤ k) {f : ℝ → ℝ} {M_f M_q : ℝ} (hMf : 0 ≤ M_f)
    (hf_bd : ∀ x ∈ Set.Icc a b, |deriv (iteratedDeriv k f) x| ≤ M_f)
    (hint_cell : ∀ j : Fin P.n, IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap (cellLeftPt P j) (cellRightPt P j) (Real.cos θ)))
      volume 0 Real.pi)
    {n_p n_q : Fin P.n → ℕ} (hnq1 : ∀ j, 1 ≤ n_q j)
    (hq_le : ∀ j : Fin P.n, pctDenRatio
      (pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) (n_q j)) (n_q j) (hnq1 j) ≤ M_q)
    (hmesh : P.mesh / 2 ≤ 1) :
    pipctConstK P f k n n_p n_q hnq1 ≤ (6 * M_f + 4 * M_f * M_q) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkpi : 0 < (k : ℝ) * Real.pi := mul_pos hk_pos Real.pi_pos
  have hV : ∀ j : Fin P.n, Polynomial.Chebyshev.chebyshevTNorm
      (cellLeftPt P j) (cellRightPt P j) (iteratedDeriv k f) ≤ Real.pi * M_f := fun j ↦
    chebyshevTNorm_le_pi_mul_bound (a_le_cellLeftPt P j) (cellLeftPt_le_cellRightPt P j)
      (cellRightPt_le_b P j) hf_bd (hint_cell j)
  have hK' : pipctConstK' P f k ≤ 6 * M_f / (k : ℝ) :=
    (pipctConstK'_def P f k).symm ▸ Finset.sup'_le _ _ fun j _ ↦ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hV j) (by norm_num : (0 : ℝ) ≤ 6)) hkpi.le).trans_eq
      (by field_simp [hk_pos.ne', Real.pi_ne_zero])
  have hK'' : pipctConstK'' P f k n n_p n_q hnq1 ≤ 4 * M_f * M_q / (k : ℝ) :=
    (pipctConstK''_def P f k n n_p n_q hnq1).symm ▸ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun j _ ↦ mul_le_mul (hV j) (hq_le j)
        (pctDenRatio_nonneg _ _ (hnq1 j)) (mul_nonneg Real.pi_pos.le hMf))
        (by norm_num : (0 : ℝ) ≤ 4)) hkpi.le).trans_eq
      (by field_simp [hk_pos.ne', Real.pi_ne_zero])
  rw [pipctConstK_def, max_eq_left hmesh, one_mul]
  exact (add_le_add hK' hK'').trans_eq (by ring)

private lemma cellBoutrouxScale_uniform_eq {a b : ℝ} (hab : a ≤ b) {k η n_q : ℕ}
    (hnq : 1 ≤ n_q) (hη : k < η) {ν : ℝ} (N : ℕ) :
    let P := IntervalSubdivision.uniform hab (N + 1) (Nat.succ_pos N)
    (((n_q : ℝ) ^ (ν + 1) * P.mesh ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^ (1 / (n_q : ℝ)) =
      ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν / ((η : ℝ) - (k : ℝ)) ^ k) ^ (1 / (n_q : ℝ)) *
        ((N + 1 : ℕ) : ℝ) ^ (-(ν / (n_q : ℝ))) := by
  have : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr hnq
  have : (k : ℝ) < (η : ℝ) := Nat.cast_lt.mpr hη
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  dsimp only
  rw [IntervalSubdivision.mesh_uniform hab (N + 1) (Nat.succ_pos N),
    Real.div_rpow hba_nn hN_pos.le ν, show ((n_q : ℝ) ^ (ν + 1) * ((b - a) ^ ν /
      ((N + 1 : ℕ) : ℝ) ^ ν)) / ((η : ℝ) - (k : ℝ)) ^ k = ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν /
        ((η : ℝ) - (k : ℝ)) ^ k) * (((N + 1 : ℕ) : ℝ) ^ ν)⁻¹ by ring,
    Real.mul_rpow (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg hN_pos.le ν)),
    Real.inv_rpow (Real.rpow_nonneg hN_pos.le ν),
    ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
  congr 2; ring

/-- On uniform partitions `IntervalSubdivision.uniform hab (N + 1) (Nat.succ_pos N)` of
$[a, b]$, for fixed $k < \eta$, $1 \le n_q$, and $\nu > 0$, each cell's fixed-$\nu$
Boutroux–Cartan radius scale tends to $0$ as $N \to \infty$. -/
theorem tendsto_cellBoutrouxScale_uniform_atTop {a b : ℝ} (hab : a ≤ b)
    {k η n_q : ℕ} (hnq : 1 ≤ n_q) (hη : k < η) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun N : ℕ ↦
      let P := IntervalSubdivision.uniform hab (N + 1) (Nat.succ_pos N)
      (((n_q : ℝ) ^ (ν + 1) * P.mesh ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^
        (1 / (n_q : ℝ))) atTop (𝓝 0) := by
  let C : ℝ := ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν / ((η : ℝ) - (k : ℝ)) ^ k) ^ (1 / (n_q : ℝ))
  have hdecay : Tendsto (fun N : ℕ ↦ C * ((N + 1 : ℕ) : ℝ) ^ (-(ν / (n_q : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (div_pos hν (Nat.cast_pos.mpr hnq))).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul C
  exact hdecay.congr fun N ↦ (cellBoutrouxScale_uniform_eq hab hnq hη N).symm

/-- On uniform partitions `IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)` with
$a < b$, $1 \le n_q$, $k < \eta$, and $\nu \in (0, 1)$, the total summed cell Boutroux–Cartan
scale $P.n \cdot \delta_j(P)$ diverges to $+\infty$ as $N \to \infty$ (since
$1 - \nu / n_q > 0$). -/
theorem tendsto_summed_cellBoutrouxScale_uniform_atTop {a b : ℝ} (hab : a < b)
    {k η n_q : ℕ} (hnq : 1 ≤ n_q) (hη : k < η) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
      let P := IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)
      (P.n : ℝ) *
        (((n_q : ℝ) ^ (ν + 1) * P.mesh ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^
          (1 / (n_q : ℝ))) atTop atTop := by
  have hnq_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr hnq
  have : (k : ℝ) < (η : ℝ) := Nat.cast_lt.mpr hη
  have : 0 < b - a := sub_pos.mpr hab
  let C : ℝ := ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν / ((η : ℝ) - (k : ℝ)) ^ k) ^ (1 / (n_q : ℝ))
  have hexp : 0 < 1 - ν / (n_q : ℝ) :=
    sub_pos.mpr ((div_lt_one hnq_pos).mpr (hν.2.trans_le (Nat.one_le_cast.mpr hnq)))
  refine (Filter.Tendsto.const_mul_atTop (by positivity : 0 < C) ((tendsto_rpow_atTop hexp).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).congr fun N ↦ ?_
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  dsimp only [Function.comp_def]
  rw [IntervalSubdivision.uniform_n, cellBoutrouxScale_uniform_eq hab.le hnq hη N,
    show 1 - ν / (n_q : ℝ) = 1 + -(ν / (n_q : ℝ)) by ring, Real.rpow_add hN_pos, Real.rpow_one]
  ring

private lemma tendsto_const_mul_rpow_inv_nat (A p : ℝ) (hA : 0 < A) :
    Tendsto (fun n : ℕ ↦ (A * (n : ℝ) ^ p) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hA1 : Tendsto (fun n : ℕ ↦ A ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow hA.ne' (b := (0 : ℝ))).tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp hlog
  have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := hexp.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), mul_one_div]
  have hlim : Tendsto (fun n : ℕ ↦ A ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ p)
      atTop (𝓝 1) := by
    simpa only [Real.one_rpow, mul_one] using
      hA1.mul (hn1.rpow tendsto_const_nhds (Or.inl one_ne_zero))
  refine hlim.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.mul_rpow hA.le (Real.rpow_nonneg hn_pos.le p), ← Real.rpow_mul hn_pos.le,
    ← Real.rpow_mul hn_pos.le, mul_comm p _]

/-- Under linear coupling $n_q \le \eta(n_q) \le c n_q$ with fixed interval $[a, b]$ ($a < b$) and
exponent $\nu \in \mathbb{R}$, the Boutroux–Cartan disk radius scale $\delta(n_q)$ converges to
$1$ as $n_q \to \infty$ (even when $\delta(n_q)^{n_q} \to 0$). -/
theorem tendsto_cellBoutrouxScale_denDeg_atTop {a b ν : ℝ} (hab : a < b)
    {k : ℕ} {η : ℕ → ℕ} (hη_ge : ∀ᶠ n_q in atTop, n_q ≤ η n_q)
    (hη_le : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n_q in atTop, (η n_q : ℝ) ≤ c * (n_q : ℝ)) :
    Tendsto (fun n_q : ℕ ↦
      (((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((η n_q : ℝ) - (k : ℝ)) ^ k) ^
        (1 / (n_q : ℝ))) atTop (𝓝 1) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hη_le; have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hlo := tendsto_const_mul_rpow_inv_nat (c ^ (-(k : ℤ)) * (b - a) ^ ν) (ν + 1 - (k : ℝ))
    (mul_pos (zpow_pos hc_pos _) (Real.rpow_pos_of_pos hba_pos _))
  have hhi := tendsto_const_mul_rpow_inv_nat ((2 : ℝ) ^ k * (b - a) ^ ν) (ν + 1 - (k : ℝ))
    (mul_pos (pow_pos two_pos k) (Real.rpow_pos_of_pos hba_pos _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hη_ge, hc_le, Filter.eventually_ge_atTop (max 1 (k + 1))] with n_q hge hle hnq
    have hnq_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_pos : 0 < (η n_q : ℝ) - (k : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (by omega : k < η n_q))
    have hsub_le : (η n_q : ℝ) - (k : ℝ) ≤ c * (n_q : ℝ) :=
      sub_le_self _ (Nat.cast_nonneg k) |>.trans hle
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hnq_pos.le (ν + 1))
      (Real.rpow_nonneg hba_pos.le ν)) (pow_pos hsub_pos k)
      (pow_le_pow_left₀ hsub_pos.le hsub_le k)
    refine Real.rpow_le_rpow (by positivity) (le_of_eq_of_le ?_ hdiv) (by positivity)
    have : c ^ k ≠ 0 := (pow_pos hc_pos k).ne'
    have : (n_q : ℝ) ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnq_pos _).ne'
    rw [mul_pow, zpow_neg, zpow_natCast, ← Real.rpow_natCast (n_q : ℝ) k, Real.rpow_sub hnq_pos]
    field_simp
  · filter_upwards [hη_ge, Filter.eventually_ge_atTop (max 1 (2 * k))] with n_q hge hnq
    have hnq_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhalf : (n_q : ℝ) / 2 ≤ (η n_q : ℝ) - (k : ℝ) := by
      have : (2 : ℝ) * (k : ℝ) ≤ (n_q : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n_q)
      have : (n_q : ℝ) ≤ (η n_q : ℝ) := Nat.cast_le.mpr hge; linarith
    have hsub_pos : 0 < (η n_q : ℝ) - (k : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hnq_pos.le (ν + 1))
      (Real.rpow_nonneg hba_pos.le ν)) (pow_pos (div_pos hnq_pos two_pos) k)
      (pow_le_pow_left₀ (div_pos hnq_pos two_pos).le hhalf k)
    refine Real.rpow_le_rpow (div_nonneg (mul_nonneg (Real.rpow_nonneg hnq_pos.le _)
      (Real.rpow_nonneg hba_pos.le _)) (pow_pos hsub_pos k).le) (hdiv.trans_eq ?_) (by positivity)
    have : (2 : ℝ) ^ k ≠ 0 := (pow_pos (two_pos : (0 : ℝ) < 2) k).ne'
    have : (n_q : ℝ) ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnq_pos _).ne'
    rw [div_pow, ← Real.rpow_natCast (n_q : ℝ) k, Real.rpow_sub hnq_pos]; field_simp

/-- On `IntervalSubdivision.uniform hab N hN`, the PiPCT error bound factors explicitly into a
mesh-independent prefactor times $N^{-(k + 1 - \nu)}$. -/
theorem pipctErrorBound_uniform_eq (a b : ℝ) (hab : a < b) {N : ℕ} (hN : 0 < N)
    (K Δ ν : ℝ) (k : ℕ) :
    let P := IntervalSubdivision.uniform hab.le N hN
    K * (b - a) * Δ * (P.mesh / 2) ^ ((k : ℝ) + 1 - ν) =
      K * (b - a) * Δ * ((b - a) / 2) ^ ((k : ℝ) + 1 - ν) *
        (P.n : ℝ) ^ (-((k : ℝ) + 1 - ν)) := by
  intro P; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; dsimp only [P]
  rw [IntervalSubdivision.uniform_n, IntervalSubdivision.mesh_uniform hab.le N hN,
    show (b - a) / (N : ℝ) / 2 = ((b - a) / 2) / (N : ℝ) by ring,
    Real.div_rpow (div_nonneg (sub_pos.mpr hab).le zero_le_two) hN_pos.le,
    div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]; ring

/-- Uniform-partition $L^1(\mathcal{I}_{\mathbf{n}_q, N})$ convergence rate for PiPCT as
$N \to \infty$ under a uniform bound $|(f^{(k)})'(x)| \le M_f$ on $[a, b]$, eventual parameter
admissibility and cellwise Toeplitz normality, and uniformly bounded denominator ratios
$q_j^* \le M_q$: the exact witness constant `pipctConstK` stays uniformly bounded by
$(6 M_f + 4 M_f M_q) / k$ and the `pipct_error_estimate` $L^1$ error is bounded by
$C N^{-(k + 1 - \nu)}$ and converges to $0$ as $N \to \infty$. -/
theorem tendsto_pipct_error_estimate_uniform_atTop {a b : ℝ} (hab : a < b) {k : ℕ}
    (hk : 1 < k) {f : ℝ → ℝ}
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    {M_f M_q : ℝ} (hf_deriv_bd : ∀ x ∈ Set.Icc a b, |deriv (iteratedDeriv k f) x| ≤ M_f)
    {n₀ n : ℕ → ℕ} {n_p n_q : ∀ N : ℕ, Fin (N + 1) → ℕ}
    (hn0 : ∀ᶠ N in atTop, k + 2 ≤ n₀ N) (hn : ∀ᶠ N in atTop, n₀ N ≤ n N)
    (hnp : ∀ᶠ N in atTop, ∀ j : Fin (N + 1), k + 1 ≤ n_p N j)
    (hnq1 : ∀ N (j : Fin (N + 1)), 1 ≤ n_q N j)
    (hd : ∀ᶠ N in atTop, ∀ j : Fin (N + 1), n_p N j + n_q N j ≤ n N + n₀ N - k - 1)
    (hint_cell : ∀ᶠ N in atTop, ∀ j : Fin (N + 1), IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (Polynomial.Chebyshev.affineIntervalMap
        (cellLeftPt (IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)) j)
        (cellRightPt (IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)) j)
        (Real.cos θ))) volume 0 Real.pi)
    (hA : ∀ᶠ N in atTop, ∀ j : Fin (N + 1), (pctAMatrix
      (cellLeftPt (IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)) j)
      (cellRightPt (IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)) j)
      f (n N) (n_p N j) (n_q N j)).det ≠ 0)
    (hA1 : ∀ᶠ N in atTop, ∀ j : Fin (N + 1), (pctAMatrix
      (cellLeftPt (IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)) j)
      (cellRightPt (IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)) j)
      f (n N) (n_p N j + 1) (n_q N j)).det ≠ 0)
    (hq_le : ∀ᶠ N in atTop, ∀ j : Fin (N + 1), pctDenRatio (pctDenPoly
      (cellLeftPt (IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)) j)
      (cellRightPt (IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)) j)
      f (n N) (n_p N j) (n_q N j)) (n_q N j) (hnq1 N j) ≤ M_q) :
    let P : ℕ → IntervalSubdivision a b :=
      fun N ↦ IntervalSubdivision.uniform hab.le (N + 1) (Nat.succ_pos N)
    let η : ∀ N, Fin (N + 1) → ℕ := fun N j ↦
      if n_p N j + n_q N j < n N then n_p N j
      else min (n_p N j + 1) (2 * n N - (n_p N j + n_q N j))
    let H_sup : ∀ N, Fin (N + 1) → ℝ := fun N j ↦
      (((n_q N j : ℝ) * max 1 ((n_q N j : ℝ) * cellLen (P N) j)) /
        ((η N j : ℝ) - (k : ℝ)) ^ k) ^ (1 / (n_q N j : ℝ))
    ∃ (m_c : ∀ N, Fin (N + 1) → ℕ)
      (c : ∀ N j, Fin (m_c N j) → ℂ) (r : ∀ N j, Fin (m_c N j) → ℝ),
      (∀ᶠ N in atTop, (∀ j, 1 ≤ m_c N j) ∧ (∀ j, m_c N j ≤ n_q N j) ∧
        (∀ j i, 0 < r N j i) ∧ (∀ j, ∑ i, r N j i ≤ 2 * Real.exp 1 * H_sup N j) ∧
        (∀ j (z : ℂ), ((pctDenPoly (cellLeftPt (P N) j) (cellRightPt (P N) j) f (n N)
          (n_p N j) (n_q N j)).map Complex.ofRealHom).IsRoot z →
          ∃ i, z ∈ Metric.closedBall (c N j i) (r N j i)) ∧
        pipctGoodSet (P N) (c N) (r N) ⊆ Set.Icc a b ∧
        MeasurableSet (pipctGoodSet (P N) (c N) (r N)) ∧
        pipctConstK (P N) f k (n N) (n_p N) (n_q N) (hnq1 N) ≤
          (6 * M_f + 4 * M_f * M_q) / (k : ℝ)) ∧
      (∀ ν ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
        (∀ᶠ N in atTop, ∫ t in pipctGoodSet (P N) (c N) (r N),
            |f t - pipctEval (P N) f (n N) (n_p N) (n_q N) t| <
          C * (N : ℝ) ^ (-((k : ℝ) + 1 - ν))) ∧
        Tendsto (fun N : ℕ ↦ ∫ t in pipctGoodSet (P N) (c N) (r N),
          |f t - pipctEval (P N) f (n N) (n_p N) (n_q N) t|) atTop (𝓝 0)) := by
  intro P η H_sup
  have hstrict : ∀ N, StrictMono (P N).pts :=
    fun N ↦ IntervalSubdivision.strictMono_uniform hab (N + 1) (Nat.succ_pos N)
  let Good : ℕ → Prop := fun N ↦ k + 2 ≤ n₀ N ∧ n₀ N ≤ n N ∧ (∀ j, k + 1 ≤ n_p N j) ∧
    (∀ j, n_p N j + n_q N j ≤ n N + n₀ N - k - 1) ∧
    (∀ j : Fin (N + 1), IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap (cellLeftPt (P N) j) (cellRightPt (P N) j)
        (Real.cos θ))) volume 0 Real.pi) ∧
    (∀ j : Fin (N + 1), (pctAMatrix (cellLeftPt (P N) j) (cellRightPt (P N) j) f
      (n N) (n_p N j) (n_q N j)).det ≠ 0) ∧
    (∀ j : Fin (N + 1), (pctAMatrix (cellLeftPt (P N) j) (cellRightPt (P N) j) f
      (n N) (n_p N j + 1) (n_q N j)).det ≠ 0) ∧
    (∀ j : Fin (N + 1), pctDenRatio (pctDenPoly (cellLeftPt (P N) j) (cellRightPt (P N) j) f
      (n N) (n_p N j) (n_q N j)) (n_q N j) (hnq1 N j) ≤ M_q)
  have hGood_ev : ∀ᶠ N in atTop, Good N :=
    hn0.and (hn.and (hnp.and (hd.and (hint_cell.and (hA.and (hA1.and hq_le))))))
  have hex_all : ∀ N : ℕ, ∃ (mN : Fin (N + 1) → ℕ)
      (cN : ∀ j, Fin (mN j) → ℂ) (rN : ∀ j, Fin (mN j) → ℝ), Good N →
      (∀ j, 1 ≤ mN j) ∧ (∀ j, mN j ≤ n_q N j) ∧ (∀ j i, 0 < rN j i) ∧
      (∀ j, ∑ i, rN j i ≤ 2 * Real.exp 1 * H_sup N j) ∧
      (∀ j (z : ℂ), ((pctDenPoly (cellLeftPt (P N) j) (cellRightPt (P N) j) f (n N)
        (n_p N j) (n_q N j)).map Complex.ofRealHom).IsRoot z →
        ∃ i, z ∈ Metric.closedBall (cN j i) (rN j i)) ∧
      pipctGoodSet (P N) cN rN ⊆ Set.Icc a b ∧ MeasurableSet (pipctGoodSet (P N) cN rN) ∧
      ∀ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∫ t in pipctGoodSet (P N) cN rN, |f t - pipctEval (P N) f (n N) (n_p N) (n_q N) t| <
          pipctConstK (P N) f k (n N) (n_p N) (n_q N) (hnq1 N) * (b - a) *
            pipctDelta (P N).hn k (n₀ N) (n N) (n_p N) (n_q N) ν *
            ((P N).mesh / 2) ^ ((k : ℝ) + 1 - ν) := by
    intro N; by_cases hG : Good N
    · obtain ⟨mN, hm1, hmn, cN, rN, hr_pos, hr_sum, hcov, hsub, hmeas, hbd⟩ :=
        pipct_error_estimate_explicit (P N) (hstrict N) hk.le hG.1 hG.2.1 hG.2.2.1 (hnq1 N)
          hG.2.2.2.1 hac hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
      exact ⟨mN, cN, rN, fun _ ↦ ⟨hm1, hmn, hr_pos, hr_sum, hcov, hsub, hmeas, fun ν hν ↦
        (hbd ν hν).trans_le
          (pipct_explicit_bound_le_const (P N) (hstrict N) hG.2.1 hG.2.2.1 (hnq1 N) f hν)⟩⟩
    · exact ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ absurd h hG⟩
  choose m_c c r hspec using hex_all
  have hM_f : 0 ≤ M_f := (abs_nonneg _).trans (hf_deriv_bd a (Set.left_mem_Icc.mpr hab.le))
  have hmesh_small : ∀ᶠ N in atTop, (P N).mesh / 2 ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((b - a) / 2))] with N hN
    have hle : (b - a) / 2 ≤ ((N + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((b - a) / 2) ≤ N + 1))
    rw [IntervalSubdivision.mesh_uniform hab.le (N + 1) (Nat.succ_pos N), div_div,
      div_le_one (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) two_pos)]; linarith
  refine ⟨m_c, c, r, ?_, ?_⟩
  · filter_upwards [hGood_ev, hmesh_small] with N hG hm1
    have hs := hspec N hG
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      pipctConstK_le_of_bound (P N) hk.le hM_f hf_deriv_bd hG.2.2.2.2.1 (hnq1 N)
        hG.2.2.2.2.2.2.2 hm1⟩
  · intro ν hν
    obtain ⟨N₀, hG₀⟩ := hGood_ev.exists
    let j₀ : Fin (P N₀).n := ⟨0, (P N₀).hn⟩
    have hV0 := chebTNorm_pos_of_det_succ_ne_zero (cellLeftPt_lt_cellRightPt (P N₀)
      (hstrict N₀) j₀) hk.le hG₀.2.1 (hG₀.2.2.1 j₀) (hnq1 N₀ j₀) (hG₀.2.2.2.1 j₀)
      (cell_ac (P N₀) (hstrict N₀) hac j₀) (hG₀.2.2.2.2.1 j₀) (hG₀.2.2.2.2.2.2.1 j₀)
    have hMf_pos : 0 < M_f := (div_pos hV0 Real.pi_pos).trans_le ((div_le_iff₀' Real.pi_pos).mpr
      (chebyshevTNorm_le_pi_mul_bound (a_le_cellLeftPt (P N₀) j₀)
        (cellLeftPt_le_cellRightPt (P N₀) j₀) (cellRightPt_le_b (P N₀) j₀) hf_deriv_bd
        (hG₀.2.2.2.2.1 j₀)))
    have hMq_pos : 0 < M_q := (pctDenRatio_pos (hnq1 N₀ j₀) (coeff_n_q_pctDenPoly_ne_zero
      (hG₀.2.2.2.2.2.1 j₀) (hG₀.2.2.2.2.2.2.1 j₀))).trans_le (hG₀.2.2.2.2.2.2.2 j₀)
    let K_max : ℝ := (6 * M_f + 4 * M_f * M_q) / (k : ℝ)
    let C : ℝ := K_max * (b - a) * ((b - a) / 2) ^ ((k : ℝ) + 1 - ν)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hexp_pos : 0 < (k : ℝ) + 1 - ν := by linarith [hν.2]
    have hbound : ∀ᶠ N in atTop, ∫ t in pipctGoodSet (P N) (c N) (r N),
        |f t - pipctEval (P N) f (n N) (n_p N) (n_q N) t| <
          C * (N : ℝ) ^ (-((k : ℝ) + 1 - ν)) := by
      filter_upwards [hGood_ev, hmesh_small, Filter.eventually_ge_atTop 1] with N hG hm1 hN1
      have hfac := pipctErrorBound_uniform_eq a b hab (Nat.succ_pos N) K_max 1 ν k
      dsimp only at hfac; rw [IntervalSubdivision.uniform_n, Nat.cast_succ] at hfac
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hpow_mono : ((N : ℝ) + 1) ^ (-((k : ℝ) + 1 - ν)) ≤
          (N : ℝ) ^ (-((k : ℝ) + 1 - ν)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hN_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
          (Real.rpow_le_rpow hN_pos.le (by linarith) hexp_pos.le)
      refine ((hspec N hG).2.2.2.2.2.2.2 ν hν).trans_le ((mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (pipctConstK_le_of_bound (P N) hk.le hM_f hf_deriv_bd
          hG.2.2.2.2.1 (hnq1 N) hG.2.2.2.2.2.2.2 hm1) hba_pos.le)
        (pipctDelta_le_one (P N).hn hG.2.1 hG.2.2.1 (hnq1 N) hν.1.le)
        (pipctDelta_pos (P N).hn hG.2.1 hG.2.2.1 (n_q := n_q N) ν).le
        (mul_nonneg (by positivity : 0 ≤ K_max) hba_pos.le))
        (Real.rpow_pos_of_pos (div_pos (mesh_pos (P N) (hstrict N)) two_pos) _).le).trans ?_)
      rw [hfac]; refine (mul_le_mul_of_nonneg_left hpow_mono (by positivity)).trans_eq ?_
      dsimp only [C]; ring
    refine ⟨C, by positivity, hbound, squeeze_zero' ?_ ?_ (by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul C)⟩
    · filter_upwards [hGood_ev] with N hG
      exact MeasureTheory.setIntegral_nonneg (hspec N hG).2.2.2.2.2.2.1 fun _ _ ↦ abs_nonneg _
    · filter_upwards [hbound] with N hlt; exact hlt.le

end Papers.arxiv_2110_07173
