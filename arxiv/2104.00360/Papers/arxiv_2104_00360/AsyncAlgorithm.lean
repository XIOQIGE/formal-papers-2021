module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, "Distributed synchronous and asynchronous algorithms for semi-definite programming with
   diagonal constraints", arXiv:2104.00360v1, https://arxiv.org/abs/2104.00360. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Papers.arxiv_2104_00360.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed Asynchronous Algorithm, Compact Form, and Coordinate Descent

Formalization of the distributed asynchronous optimization algorithm (`Algorithm 2`),
asynchronous step-size bounds (Eq. (11)), the compact delayed-gradient form (`Lemma 4.6`),
and the exact coordinate descent identity with counterexample and sharp repair (`Lemma 4.7`) for
*Distributed synchronous and asynchronous algorithms for semi-definite programming with diagonal
constraints* (`arXiv:2104.00360v1`).

## Main declarations

- `Papers.arxiv_2104_00360.localGradLip`, `Papers.arxiv_2104_00360.maxLocalGradLip`,
  `Papers.arxiv_2104_00360.norm_gradVec_Mbar_le`,
  `Papers.arxiv_2104_00360.two_mul_abs_Mbar_le_localGradLip`.
- `Papers.arxiv_2104_00360.ValidAsyncStepSize`,
  `Papers.arxiv_2104_00360.validAsyncStepSize_row_lt_one`.
- `Papers.arxiv_2104_00360.ParentReceiptMode`, `Papers.arxiv_2104_00360.daaParentTime`,
  `Papers.arxiv_2104_00360.daaEffTime`, `Papers.arxiv_2104_00360.daaDelayedField`,
  `Papers.arxiv_2104_00360.daaStep`, `Papers.arxiv_2104_00360.daaLocalSeq`,
  `Papers.arxiv_2104_00360.daaSeq`, `Papers.arxiv_2104_00360.asyn_comp`.
- `Papers.arxiv_2104_00360.daaDir`, `Papers.arxiv_2104_00360.coor_descent_eq`,
  `Papers.arxiv_2104_00360.coor_descent_repaired`,
  `Papers.arxiv_2104_00360.coor_descent_counterexample`.

## Source correspondence

- `bare_jrnl.tex`:
  Eq. (11), `Algorithm 2`, Eq. (12), `Lemma 4.6`, Eq. (37), `Lemma 4.7`.

## Formalization Notes

- In `Lemma 4.7` (`bare_jrnl.tex:1315`), the algebraic derivation omits the factor
  `1 / 2` in `1 - ⟪v_j(t), v_j(t+1)⟫ = (1 / 2) ‖v_j(t+1) - v_j(t)‖^2`, yielding the false literal
  bound `⟪s_j(t), h_j⟫ ≤ -‖s_j(t)‖^2` whenever `y_j(t) < 1` and `s_j(t) ≠ 0`. We prove both a
  rational counterexample (`coor_descent_counterexample`) and the sharp identity/repair
  (`coor_descent_eq`, `coor_descent_repaired`).
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2104_00360

section LipschitzAndStepSize

/-- Every `AgentDecomposition m n` has at least one agent (`0 < m`). -/
theorem agentCount_pos {m n : ℕ} (d : AgentDecomposition m n) : 0 < m := by
  have hn : 0 < n := Nat.zero_lt_of_lt d.hm_lt_n
  obtain ⟨i, _⟩ := d.cover ⟨0, hn⟩
  exact Nat.zero_lt_of_lt i.isLt

/-- Every `AgentDecomposition m n` has strictly more than one variable (`1 < n`). -/
theorem one_lt_n {m n : ℕ} (d : AgentDecomposition m n) : 1 < n := by
  have hm := agentCount_pos d
  have hmn := d.hm_lt_n
  omega

/-- Best Euclidean Lipschitz constant $l_i = \|2 \overline{M}^i\|_2$ of $\nabla \tilde{f}_i$
on $(\mathbb{R}^p)^n$ (`bare_jrnl.tex:884`). -/
@[nolint defsWithUnderscore]
noncomputable def localGradLip {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) : ℝ :=
  Matrix.l2OpNorm ((2 : ℝ) • d.Mbar i)

theorem localGradLip_def {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    localGradLip d i = Matrix.l2OpNorm ((2 : ℝ) • d.Mbar i) := by rfl

theorem localGradLip_nonneg {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    0 ≤ localGradLip d i := by
  rw [localGradLip_def]
  exact Matrix.l2OpNorm_nonneg _

/-- Maximum local gradient Lipschitz constant $L = \max_i l_i$ (`bare_jrnl.tex:884`). -/
@[nolint defsWithUnderscore]
noncomputable def maxLocalGradLip {m n : ℕ} (d : AgentDecomposition m n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, agentCount_pos d⟩, Finset.mem_univ _⟩ (fun i ↦ localGradLip d i)

theorem maxLocalGradLip_def {m n : ℕ} (d : AgentDecomposition m n) :
    maxLocalGradLip d =
      Finset.univ.sup' ⟨⟨0, agentCount_pos d⟩, Finset.mem_univ _⟩ (fun i ↦ localGradLip d i) :=
  by rfl

theorem localGradLip_le_maxLocalGradLip {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    localGradLip d i ≤ maxLocalGradLip d := by
  rw [maxLocalGradLip_def]
  exact Finset.le_sup' (fun k ↦ localGradLip d k) (Finset.mem_univ i)

theorem maxLocalGradLip_nonneg {m n : ℕ} (d : AgentDecomposition m n) :
    0 ≤ maxLocalGradLip d :=
  le_trans (localGradLip_nonneg d ⟨0, agentCount_pos d⟩)
    (localGradLip_le_maxLocalGradLip d ⟨0, agentCount_pos d⟩)

theorem maxLocalGradLip_le_iff {m n : ℕ} (d : AgentDecomposition m n) {c : ℝ} :
    maxLocalGradLip d ≤ c ↔ ∀ i : Fin m, localGradLip d i ≤ c := by
  constructor
  · intro h i
    exact (localGradLip_le_maxLocalGradLip d i).trans h
  · intro h
    rw [maxLocalGradLip_def]
    exact Finset.sup'_le _ _ fun i _ ↦ h i

private theorem euclid_sum_apply {ι : Type*} (s : Finset ι) {p : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    (∑ x ∈ s, f x).ofLp r = ∑ x ∈ s, (f x).ofLp r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Exact Frobenius-norm Lipschitz bound for the local Euclidean gradient $2 g^i(U)$:
$\sum_j \|2 g^i_j(U)\|^2 \le l_i^2 \sum_l \|U_l\|^2$. -/
theorem norm_gradVec_Mbar_le {m n p : ℕ} (d : AgentDecomposition m n) (i : Fin m)
    (U : Fin n → EuclideanSpace ℝ (Fin p)) :
    ∑ j : Fin n, ‖(2 : ℝ) • gradVec (d.Mbar i) U j‖ ^ 2 ≤
      (localGradLip d i) ^ 2 * ∑ l : Fin n, ‖U l‖ ^ 2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • d.Mbar i
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap A
  have hcoord : ∀ r : Fin p,
      ∑ j : Fin n, (((2 : ℝ) • gradVec (d.Mbar i) U j) r) ^ 2 ≤
        (localGradLip d i) ^ 2 * ∑ l : Fin n, (U l r) ^ 2 := by
    intro r
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun l ↦ U l r)
    have hx_sq : ‖x‖ ^ 2 = ∑ l : Fin n, (U l r) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    have hAx_sq : ‖T x‖ ^ 2 = ∑ j : Fin n, (((2 : ℝ) • gradVec (d.Mbar i) U j) r) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      have hmul : (T x).ofLp j = ∑ l : Fin n, A j l * x.ofLp l := by
        simp [T, Matrix.mulVec, dotProduct]
      change (T x).ofLp j = ((2 : ℝ) • gradVec (d.Mbar i) U j).ofLp r
      rw [hmul, gradVec_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change (2 * d.Mbar i j l) * (U l).ofLp r = 2 * (d.Mbar i j l * (U l).ofLp r)
      ring
    have hop : ‖T x‖ ≤ localGradLip d i * ‖x‖ := by
      rw [localGradLip_def, Matrix.l2OpNorm_def]
      exact T.le_opNorm x
    have hsq : ‖T x‖ ^ 2 ≤ (localGradLip d i * ‖x‖) ^ 2 := by
      nlinarith [norm_nonneg (T x), mul_nonneg (localGradLip_nonneg d i) (norm_nonneg x)]
    rw [hAx_sq, mul_pow, hx_sq] at hsq
    exact hsq
  calc ∑ j : Fin n, ‖(2 : ℝ) • gradVec (d.Mbar i) U j‖ ^ 2
      = ∑ j : Fin n, ∑ r : Fin p, (((2 : ℝ) • gradVec (d.Mbar i) U j) r) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
    _ = ∑ r : Fin p, ∑ j : Fin n, (((2 : ℝ) • gradVec (d.Mbar i) U j) r) ^ 2 := Finset.sum_comm
    _ ≤ ∑ r : Fin p, (localGradLip d i) ^ 2 * ∑ l : Fin n, (U l r) ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ hcoord r
    _ = (localGradLip d i) ^ 2 * ∑ r : Fin p, ∑ l : Fin n, (U l r) ^ 2 := by
        rw [Finset.mul_sum]
    _ = (localGradLip d i) ^ 2 * ∑ l : Fin n, ∑ r : Fin p, (U l r) ^ 2 := by
        rw [Finset.sum_comm]
    _ = (localGradLip d i) ^ 2 * ∑ l : Fin n, ‖U l‖ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]

/-- Entrywise Lipschitz bound: $2 |\overline{M}^i_{j, l}| \le l_i$. -/
theorem two_mul_abs_Mbar_le_localGradLip {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m)
    (j l : Fin n) :
    2 * |d.Mbar i j l| ≤ localGradLip d i := by
  have h := Matrix.norm_entry_le_l2OpNorm ((2 : ℝ) • d.Mbar i) j l
  rw [← localGradLip_def] at h
  simpa [Real.norm_eq_abs, abs_mul] using h

/-- Access to the local-equals-global property of `AsynAssump`. -/
theorem AsynAssump.Mbar_eq_globalMatrix {m n : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) {i : Fin m} {j l : Fin n} (hj : j ∈ d.R_par i) (hl : l ∈ d.J i) :
    d.Mbar i j l = d.globalMatrix j l := by
  rw [asynAssump_def] at hasyn
  exact hasyn.1 i j l hj hl

/-- Access to the exclusive-access property of `AsynAssump`. -/
theorem AsynAssump.Mbar_eq_zero_or_eq_zero {m n : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j l : Fin n) :
    d.Mbar i₁ j l = 0 ∨ d.Mbar i₂ j l = 0 := by
  rw [asynAssump_def] at hasyn
  exact hasyn.2 i₁ i₂ j l hne

/-- Under `AsynAssump`, each entry of the global matrix satisfies $2 |M_{j, l}| \le L$. -/
theorem two_mul_abs_globalMatrix_le_maxLocalGradLip {m n : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) (j l : Fin n) :
    2 * |d.globalMatrix j l| ≤ maxLocalGradLip d := by
  by_cases hall : ∀ i : Fin m, d.Mbar i j l = 0
  · have hz : d.globalMatrix j l = 0 := by
      rw [d.globalMatrix_apply]
      exact Finset.sum_eq_zero fun i _ ↦ hall i
    rw [hz, abs_zero, mul_zero]
    exact maxLocalGradLip_nonneg d
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hglob : d.globalMatrix j l = d.Mbar i j l := by
      rw [d.globalMatrix_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rcases hasyn.Mbar_eq_zero_or_eq_zero hki j l with hk0 | hi0
        · exact hk0
        · exact False.elim (hi hi0)
      · intro hi'
        exact False.elim (hi' (Finset.mem_univ i))
    rw [hglob]
    exact (two_mul_abs_Mbar_le_localGradLip d i j l).trans (localGradLip_le_maxLocalGradLip d i)

/-- Asynchronous step-size condition Eq. (11) (`bare_jrnl.tex:882`):
$0 < \theta_j < \frac{1}{(1 + B + nB) L}$. -/
@[nolint defsWithUnderscore]
def ValidAsyncStepSize {m n : ℕ} (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (θ : Fin n → ℝ) : Prop :=
  ∀ j : Fin n,
    0 < θ j ∧ θ j * ((1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d) < 1

theorem validAsyncStepSize_def {m n : ℕ} (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (θ : Fin n → ℝ) :
    ValidAsyncStepSize d asyn θ =
      ∀ j : Fin n,
        0 < θ j ∧ θ j * ((1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d) < 1 :=
  by rfl

theorem ValidAsyncStepSize.pos {m n : ℕ} {d : AgentDecomposition m n} {asyn : PartialAsynch d}
    {θ : Fin n → ℝ} (hθ : ValidAsyncStepSize d asyn θ) (j : Fin n) :
    0 < θ j :=
  (hθ j).1

theorem ValidAsyncStepSize.mul_lt_one {m n : ℕ} {d : AgentDecomposition m n}
    {asyn : PartialAsynch d} {θ : Fin n → ℝ} (hθ : ValidAsyncStepSize d asyn θ) (j : Fin n) :
    θ j * ((1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d) < 1 :=
  (hθ j).2

/-- Under `AsynAssump` and `ValidAsyncStepSize`, every row $\ell^1$-norm scaled by $\theta_j$
is strictly less than $1$: $\theta_j \sum_l |M_{j, l}| < 1$. -/
theorem validAsyncStepSize_row_lt_one {m n : ℕ} {d : AgentDecomposition m n}
    {asyn : PartialAsynch d} {θ : Fin n → ℝ} (hasyn : AsynAssump d)
    (hθ : ValidAsyncStepSize d asyn θ) (j : Fin n) :
    θ j * (∑ l : Fin n, |d.globalMatrix j l|) < 1 := by
  have hrow_le : ∑ l : Fin n, |d.globalMatrix j l| ≤ (n : ℝ) * (maxLocalGradLip d / 2) := by
    calc ∑ l : Fin n, |d.globalMatrix j l|
        ≤ ∑ _l : Fin n, (maxLocalGradLip d / 2) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          linarith [two_mul_abs_globalMatrix_le_maxLocalGradLip hasyn j l]
      _ = (n : ℝ) * (maxLocalGradLip d / 2) := by
          simp
  have hB : (1 : ℝ) ≤ (asyn.B : ℝ) := by exact_mod_cast asyn.hB
  have hL : 0 ≤ maxLocalGradLip d := maxLocalGradLip_nonneg d
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdiff_nn : 0 ≤ (1 + (asyn.B : ℝ) + (n : ℝ) * ((asyn.B : ℝ) - 1 / 2)) *
      maxLocalGradLip d :=
    mul_nonneg (by linarith [mul_nonneg hn (show (0 : ℝ) ≤ (asyn.B : ℝ) - 1 / 2 by linarith)]) hL
  have hcoeff : (n : ℝ) * (maxLocalGradLip d / 2) ≤
      (1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d := by
    linarith
  have hle : ∑ l : Fin n, |d.globalMatrix j l| ≤
      (1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d :=
    hrow_le.trans hcoeff
  have hmul : θ j * (∑ l : Fin n, |d.globalMatrix j l|) ≤
      θ j * ((1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d) :=
    mul_le_mul_of_nonneg_left hle (hθ.pos j).le
  exact lt_of_le_of_lt hmul (hθ.mul_lt_one j)

/-- Any gradient vector `h` bounded by the row $\ell^1$-norm produces a strictly positive
normalization denominator $\|v - \theta_j h\| \ge 1 - \theta_j \sum_l |M_{j, l}| > 0$. -/
theorem daa_denom_lower_bound {m n p : ℕ} {d : AgentDecomposition m n}
    {asyn : PartialAsynch d} {θ : Fin n → ℝ} (hasyn : AsynAssump d)
    (hθ : ValidAsyncStepSize d asyn θ) (j : Fin n) (v : SphereVec p)
    {h : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ ≤ ∑ l : Fin n, |d.globalMatrix j l|) :
    0 < 1 - θ j * (∑ l : Fin n, |d.globalMatrix j l|) ∧
      1 - θ j * (∑ l : Fin n, |d.globalMatrix j l|) ≤
        ‖(v : EuclideanSpace ℝ (Fin p)) - θ j • h‖ := by
  have hlt : θ j * (∑ l : Fin n, |d.globalMatrix j l|) < 1 :=
    validAsyncStepSize_row_lt_one hasyn hθ j
  have hpos : 0 < 1 - θ j * (∑ l : Fin n, |d.globalMatrix j l|) := sub_pos.mpr hlt
  have hrev : ‖(v : EuclideanSpace ℝ (Fin p))‖ - ‖θ j • h‖ ≤
      ‖(v : EuclideanSpace ℝ (Fin p)) - θ j • h‖ :=
    norm_sub_norm_le _ _
  rw [norm_coe_sphereVec, norm_smul, Real.norm_of_nonneg (hθ.pos j).le] at hrev
  have hscaled : θ j * ‖h‖ ≤ θ j * (∑ l : Fin n, |d.globalMatrix j l|) :=
    mul_le_mul_of_nonneg_left hh (hθ.pos j).le
  exact ⟨hpos, by linarith⟩

theorem daa_denom_ne_zero {m n p : ℕ} {d : AgentDecomposition m n}
    {asyn : PartialAsynch d} {θ : Fin n → ℝ} (hasyn : AsynAssump d)
    (hθ : ValidAsyncStepSize d asyn θ) (j : Fin n) (v : SphereVec p)
    {h : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ ≤ ∑ l : Fin n, |d.globalMatrix j l|) :
    (v : EuclideanSpace ℝ (Fin p)) - θ j • h ≠ 0 := by
  obtain ⟨hpos, hle⟩ := daa_denom_lower_bound hasyn hθ j v hh
  exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos hle))

end LipschitzAndStepSize

section TreeSupportStructure

/-- In a `UniqueParentTree`, every coupling variable $l \in \mathcal{S}_{i, \mathrm{par}(i)}$ is
owned by the unique parent of agent $i$. -/
theorem UniqueParentTree.owner_mem_parentSet_of_mem_S_par {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) {i : Fin m} {l : Fin n} (hl : l ∈ d.S_par i) :
    d.owner l ∈ d.parentSet i := by
  obtain ⟨hli, k, hk_par, hlk⟩ := (d.mem_S_par_iff i l).mp hl
  have hi_ch : i ∈ d.ch k := (d.mem_ch_iff k i).mpr ((d.mem_parentSet_iff i k).mp hk_par)
  have hts : TwoShare d := twoShare_of_uniqueParent htree
  rw [twoShare_def] at hts
  have hl_R : l ∈ d.R_par k := hts k i hi_ch (Finset.mem_inter.mpr ⟨hli, hlk⟩)
  have hown : d.owner l = k := (d.mem_R_par_iff_owner k l).mp hl_R
  rwa [hown]

/-- In a `UniqueParentTree`, every coupling variable $l \in \mathcal{S}_{i, \mathrm{par}(i)}$ has
strictly smaller owning agent $\mathrm{owner}(l) < i$. -/
theorem UniqueParentTree.owner_lt_of_mem_S_par {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) {i : Fin m} {l : Fin n} (hl : l ∈ d.S_par i) :
    d.owner l < i :=
  ((d.mem_parentSet_iff i (d.owner l)).mp (htree.owner_mem_parentSet_of_mem_S_par hl)).1

/-- Under `AsynAssump` and `UniqueParentTree`, a child's local matrix vanishes on
$(j, l) \in \mathcal{R}_i \times \mathcal{S}_{r, i}$ (`bare_jrnl.tex:1281`). -/
theorem AsynAssump.Mbar_eq_zero_of_mem_S_par_ch {m n : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) (htree : UniqueParentTree d) {i r : Fin m} {j l : Fin n}
    (hj : j ∈ d.R_par i) (hr : r ∈ d.ch i) (hl : l ∈ d.S_par r) :
    d.Mbar r j l = 0 := by
  have hir : i ≠ r := ne_of_lt ((d.mem_ch_iff i r).mp hr).1
  have hpar_eq : d.parentSet r = {i} := htree.parentSet_eq_singleton hr
  obtain ⟨_, k, hk_par, hlk⟩ := (d.mem_S_par_iff r l).mp hl
  rw [hpar_eq, Finset.mem_singleton] at hk_par
  rw [hk_par] at hlk
  have hi_eq : d.Mbar i j l = d.globalMatrix j l := hasyn.Mbar_eq_globalMatrix hj hlk
  by_contra hr_ne
  have hglob : d.globalMatrix j l = d.Mbar r j l := by
    rw [d.globalMatrix_apply, Finset.sum_eq_single r]
    · intro k' _ hk'
      rcases hasyn.Mbar_eq_zero_or_eq_zero hk' j l with hk0 | hr0
      · exact hk0
      · exact False.elim (hr_ne hr0)
    · intro hr'
      exact False.elim (hr' (Finset.mem_univ r))
  have hi0 : d.Mbar i j l = 0 := by
    rcases hasyn.Mbar_eq_zero_or_eq_zero hir j l with h0 | hr0
    · exact h0
    · exact False.elim (hr_ne hr0)
  rw [hi0, hglob] at hi_eq
  exact hr_ne hi_eq.symm

/-- Under `AsynAssump` and `UniqueParentTree`, a child's local matrix equals the global matrix on
$(j, l) \in \mathcal{R}_i \times \mathcal{R}_r$ (`bare_jrnl.tex:1279`). -/
theorem AsynAssump.Mbar_eq_globalMatrix_of_mem_R_par_ch {m n : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) (htree : UniqueParentTree d) {i r : Fin m} {j l : Fin n}
    (hj : j ∈ d.R_par i) (hr : r ∈ d.ch i) (hl : l ∈ d.R_par r) :
    d.Mbar r j l = d.globalMatrix j l := by
  by_cases hjr : j ∈ d.J r
  · have hsym := hasyn.Mbar_eq_globalMatrix hl hjr
    rw [← (d.Mbar_symm r).apply j l, ← d.globalMatrix_isSymm.apply j l]
    exact hsym
  · have hr0 : d.Mbar r j l = 0 := d.Mbar_support r j l (Or.inl hjr)
    have hown_j : d.owner j = i := (d.mem_R_par_iff_owner i j).mp hj
    have hown_l : d.owner l = r := (d.mem_R_par_iff_owner r l).mp hl
    have hlt : d.owner j < d.owner l := by
      rw [hown_j, hown_l]
      exact ((d.mem_ch_iff i r).mp hr).1
    have hglob0 : d.globalMatrix j l = 0 := by
      rw [d.globalMatrix_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_contra hk_ne
      have hjk : j ∈ d.J k := by
        by_contra hnot
        exact hk_ne (d.Mbar_support k j l (Or.inl hnot))
      have hlk : l ∈ d.J k := by
        by_contra hnot
        exact hk_ne (d.Mbar_support k j l (Or.inr hnot))
      have hk_eq : k = d.owner l := (htree.eq_owner_of_mem_J_pair hlt hjk hlk).1
      rw [hk_eq, hown_l] at hjk
      exact hjr hjk
    rw [hr0, hglob0]

/-- In a `UniqueParentTree`, for $j \in \mathcal{R}_i$, $M_{j, l} = 0$ outside
$\mathcal{R}_i \cup \mathcal{S}_i \cup \bigcup_{r \in \mathrm{ch}(i)} \mathcal{R}_r$. -/
theorem UniqueParentTree.globalMatrix_eq_zero_of_not_neighbor {m n : ℕ}
    {d : AgentDecomposition m n} (htree : UniqueParentTree d) {i : Fin m} {j l : Fin n}
    (hj : j ∈ d.R_par i) (hR : l ∉ d.R_par i) (hS : l ∉ d.S_par i)
    (hch : ∀ r ∈ d.ch i, l ∉ d.R_par r) :
    d.globalMatrix j l = 0 := by
  have hown_j : d.owner j = i := (d.mem_R_par_iff_owner i j).mp hj
  rw [d.globalMatrix_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_contra hk_ne
  have hjk : j ∈ d.J k := by
    by_contra hnot
    exact hk_ne (d.Mbar_support k j l (Or.inl hnot))
  have hlk : l ∈ d.J k := by
    by_contra hnot
    exact hk_ne (d.Mbar_support k j l (Or.inr hnot))
  rcases lt_trichotomy (d.owner l) i with hlt | heq | hgt
  · have hlt' : d.owner l < d.owner j := hown_j.symm ▸ hlt
    obtain ⟨hk_eq, hi_ch⟩ := htree.eq_owner_of_mem_J_pair hlt' hlk hjk
    rw [hown_j] at hi_ch
    have hli : l ∈ d.J i := (hk_eq.trans hown_j) ▸ hlk
    have hpar : d.owner l ∈ d.parentSet i :=
      (d.mem_parentSet_iff i (d.owner l)).mpr ((d.mem_ch_iff (d.owner l) i).mp hi_ch)
    exact hS ((d.mem_S_par_iff i l).mpr ⟨hli, d.owner l, hpar, d.owner_mem_J l⟩)
  · exact hR ((d.mem_R_par_iff_owner i l).mpr heq)
  · have hgt' : d.owner j < d.owner l := hown_j.symm ▸ hgt
    obtain ⟨_, hl_ch⟩ := htree.eq_owner_of_mem_J_pair hgt' hjk hlk
    rw [hown_j] at hl_ch
    exact hch (d.owner l) hl_ch ((d.mem_R_par_iff_owner (d.owner l) l).mpr rfl)

private theorem disjoint_R_par_ch {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    Disjoint (d.R_par i) ((d.ch i).biUnion d.R_par) := by
  rw [Finset.disjoint_left]
  intro l hlR hlch
  rw [Finset.mem_biUnion] at hlch
  obtain ⟨r, hr, hlr⟩ := hlch
  have h1 : d.owner l = i := (d.mem_R_par_iff_owner i l).mp hlR
  have h2 : d.owner l = r := (d.mem_R_par_iff_owner r l).mp hlr
  have hlt : i < r := ((d.mem_ch_iff i r).mp hr).1
  omega

private theorem disjoint_S_par_ch {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) (i : Fin m) :
    Disjoint (d.S_par i) ((d.ch i).biUnion d.R_par) := by
  rw [Finset.disjoint_left]
  intro l hlS hlch
  rw [Finset.mem_biUnion] at hlch
  obtain ⟨r, hr, hlr⟩ := hlch
  have h1 : d.owner l < i := htree.owner_lt_of_mem_S_par hlS
  have h2 : d.owner l = r := (d.mem_R_par_iff_owner r l).mp hlr
  have hlt : i < r := ((d.mem_ch_iff i r).mp hr).1
  omega

private theorem pairwiseDisjoint_ch_R_par {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    (d.ch i : Set (Fin m)).PairwiseDisjoint d.R_par := by
  intro r₁ _ r₂ _ hne
  change Disjoint (d.R_par r₁) (d.R_par r₂)
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  have h1 : d.owner l = r₁ := (d.mem_R_par_iff_owner r₁ l).mp hl₁
  have h2 : d.owner l = r₂ := (d.mem_R_par_iff_owner r₂ l).mp hl₂
  exact hne (h1.symm.trans h2)

/-- Raw distributed gradient sum $p_j^i + \sum_{r \in \mathrm{ch}(i)} \varpi_j^{r, i}$
splits cleanly over $\mathcal{R}_i$, $\mathcal{S}_i$, and $\mathcal{R}_r$ ($r \in \mathrm{ch}(i)$)
under `AsynAssump` and `UniqueParentTree`. -/
private theorem distributed_field_split {m n p : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) (htree : UniqueParentTree d) {i : Fin m} {j : Fin n}
    (hj : j ∈ d.R_par i) (uSelf : Fin n → EuclideanSpace ℝ (Fin p))
    (uChild : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    (∑ l ∈ d.J i, d.Mbar i j l • uSelf l) +
      (∑ r ∈ d.ch i, ∑ l ∈ d.J r, d.Mbar r j l • uChild r l) =
      (∑ l ∈ d.R_par i, d.globalMatrix j l • uSelf l) +
        (∑ l ∈ d.S_par i, d.globalMatrix j l • uSelf l) +
        (∑ r ∈ d.ch i, ∑ l ∈ d.R_par r, d.globalMatrix j l • uChild r l) := by
  have hp : (∑ l ∈ d.J i, d.Mbar i j l • uSelf l) =
      (∑ l ∈ d.R_par i, d.globalMatrix j l • uSelf l) +
        (∑ l ∈ d.S_par i, d.globalMatrix j l • uSelf l) := by
    rw [← d.R_par_union_S_par i, Finset.sum_union (d.R_par_disjoint_S_par i)]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hasyn.Mbar_eq_globalMatrix hj (d.R_par_subset_J i hl)]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hasyn.Mbar_eq_globalMatrix hj (d.S_par_subset_J i hl)]
  have hch : (∑ r ∈ d.ch i, ∑ l ∈ d.J r, d.Mbar r j l • uChild r l) =
      ∑ r ∈ d.ch i, ∑ l ∈ d.R_par r, d.globalMatrix j l • uChild r l := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← d.R_par_union_S_par r, Finset.sum_union (d.R_par_disjoint_S_par r)]
    have hS0 : (∑ l ∈ d.S_par r, d.Mbar r j l • uChild r l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [hasyn.Mbar_eq_zero_of_mem_S_par_ch htree hj hr hl, zero_smul]
    rw [hS0, add_zero]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hasyn.Mbar_eq_globalMatrix_of_mem_R_par_ch htree hj hr hl]
  rw [hp, hch]

private theorem norm_distributed_field_le {m n p : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) (htree : UniqueParentTree d) {i : Fin m} {j : Fin n}
    (hj : j ∈ d.R_par i) (uSelf : Fin n → SphereVec p)
    (uChild : Fin m → Fin n → SphereVec p) :
    ‖(∑ l ∈ d.J i, d.Mbar i j l • (uSelf l : EuclideanSpace ℝ (Fin p))) +
      (∑ r ∈ d.ch i, ∑ l ∈ d.J r,
        d.Mbar r j l • (uChild r l : EuclideanSpace ℝ (Fin p)))‖ ≤
      ∑ l : Fin n, |d.globalMatrix j l| := by
  rw [distributed_field_split hasyn htree hj
    (fun l ↦ (uSelf l : EuclideanSpace ℝ (Fin p)))
    (fun r l ↦ (uChild r l : EuclideanSpace ℝ (Fin p)))]
  have h1 : ‖∑ l ∈ d.R_par i, d.globalMatrix j l • (uSelf l : EuclideanSpace ℝ (Fin p))‖ ≤
      ∑ l ∈ d.R_par i, |d.globalMatrix j l| := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]
  have h2 : ‖∑ l ∈ d.S_par i, d.globalMatrix j l • (uSelf l : EuclideanSpace ℝ (Fin p))‖ ≤
      ∑ l ∈ d.S_par i, |d.globalMatrix j l| := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]
  have h3 : ‖∑ r ∈ d.ch i, ∑ l ∈ d.R_par r,
        d.globalMatrix j l • (uChild r l : EuclideanSpace ℝ (Fin p))‖ ≤
      ∑ l ∈ (d.ch i).biUnion d.R_par, |d.globalMatrix j l| := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_ch_R_par d i)]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun r _ ↦ ?_
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]
  have hdisj_RS : Disjoint (d.R_par i) (d.S_par i) := d.R_par_disjoint_S_par i
  have hdisj_Uch : Disjoint (d.R_par i ∪ d.S_par i) ((d.ch i).biUnion d.R_par) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_R_par_ch d i, disjoint_S_par_ch htree i⟩
  have hsum_le : (∑ l ∈ d.R_par i, |d.globalMatrix j l|) +
      (∑ l ∈ d.S_par i, |d.globalMatrix j l|) +
      (∑ l ∈ (d.ch i).biUnion d.R_par, |d.globalMatrix j l|) ≤
      ∑ l : Fin n, |d.globalMatrix j l| := by
    rw [← Finset.sum_union hdisj_RS, ← Finset.sum_union hdisj_Uch]
    exact Finset.sum_le_univ_sum_of_nonneg fun l ↦ abs_nonneg _
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans
    hsum_le

end TreeSupportStructure

section DistributedAsynchronousAlgorithm

/-- Parent-copy buffer update semantics in `Algorithm 2` (`bare_jrnl.tex:896, 914, 1278`). -/
inductive ParentReceiptMode : Type
  /-- Continuous receipt (`bare_jrnl.tex:914, 1278`): for `l ∈ S_par i`, agent `i` reads
  `v_l^{par(i)}(τ_l^i(t))` directly, giving delay bound `B - 1`. -/
  | continuous
  /-- Active-only buffer update (`bare_jrnl.tex:896, 902`): for `l ∈ S_par i`, agent `i` refreshes
  its local copy to `v_l^{par(i)}(τ_l^i(t))` only when `t ∈ T^i`, giving delay bound `2B - 1`. -/
  | activeOnly

/-- Upper delay-window parameter associated with a `ParentReceiptMode` (`B` for continuous
receipt, `2 * B` for active-only buffer update). -/
@[nolint defsWithUnderscore]
def ParentReceiptMode.delayBound (mode : ParentReceiptMode) (B : ℕ) : ℕ :=
  match mode with
  | .continuous => B
  | .activeOnly => 2 * B

@[simp]
theorem ParentReceiptMode.delayBound_continuous (B : ℕ) :
    ParentReceiptMode.continuous.delayBound B = B := by rfl

@[simp]
theorem ParentReceiptMode.delayBound_activeOnly (B : ℕ) :
    ParentReceiptMode.activeOnly.delayBound B = 2 * B := by rfl

theorem ParentReceiptMode.delayBound_pos (mode : ParentReceiptMode) {B : ℕ} (hB : 0 < B) :
    0 < mode.delayBound B := by
  cases mode <;> simp <;> omega

/-- Effective timestamp of the parent-owned variable $v_l^{\mathrm{par}(i)}$ read by agent $i$
for $l \in \mathcal{S}_{i, \mathrm{par}(i)}$ at time $t$. -/
@[nolint defsWithUnderscore]
noncomputable def daaParentTime {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) : ℕ → ℕ
  | 0 => match mode with | .continuous => asyn.τ i l 0 | .activeOnly => 0
  | t + 1 =>
    match mode with
    | .continuous => asyn.τ i l (t + 1)
    | .activeOnly =>
      @ite _ (t ∈ asyn.T i) (Classical.propDecidable _)
        (asyn.τ i l t) (daaParentTime .activeOnly asyn i l t)

@[simp]
theorem daaParentTime_continuous {m n : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    daaParentTime .continuous asyn i l t = asyn.τ i l t := by
  cases t <;> exact @rfl ℕ (asyn.τ i l _)

@[simp]
theorem daaParentTime_activeOnly_zero {m n : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) :
    daaParentTime .activeOnly asyn i l 0 = 0 := by rfl

theorem daaParentTime_activeOnly_succ {m n : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    daaParentTime .activeOnly asyn i l (t + 1) =
      @ite _ (t ∈ asyn.T i) (Classical.propDecidable _)
        (asyn.τ i l t) (daaParentTime .activeOnly asyn i l t) := by rfl

theorem daaParentTime_le {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    daaParentTime mode asyn i l t ≤ t := by
  cases mode with
  | continuous => rw [daaParentTime_continuous]; exact asyn.delay_le i l t
  | activeOnly =>
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [daaParentTime_activeOnly_succ]
      classical
      split_ifs
      · exact (asyn.delay_le i l t).trans (Nat.le_succ t)
      · exact ih.trans (Nat.le_succ t)

theorem daaParentTime_delay_continuous {m n : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    t + 1 ≤ daaParentTime .continuous asyn i l t + asyn.B := by
  rw [daaParentTime_continuous]; exact asyn.delay_ge i l t

private theorem daaParentTime_activeOnly_ge_of_active {m n : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) {s : ℕ} (hs : s ∈ asyn.T i) :
    ∀ t : ℕ, s < t → s + 1 ≤ daaParentTime .activeOnly asyn i l t + asyn.B := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro hlt
    rw [daaParentTime_activeOnly_succ]
    classical
    split_ifs with ht
    · have hge := asyn.delay_ge i l t; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact ih h
      · exact False.elim (ht hs)

theorem daaParentTime_delay_activeOnly {m n : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    t + 1 ≤ daaParentTime .activeOnly asyn i l t + 2 * asyn.B := by
  by_cases ht : t < asyn.B
  · omega
  · obtain ⟨s, hs_ge, hs_lt, hs_mem⟩ := asyn.active_window i (t - asyn.B)
    have hbound := daaParentTime_activeOnly_ge_of_active asyn i l hs_mem t (by omega)
    omega

theorem daaParentTime_delay_bound {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    t + 1 ≤ daaParentTime mode asyn i l t + mode.delayBound asyn.B := by
  cases mode with
  | continuous => exact daaParentTime_delay_continuous asyn i l t
  | activeOnly => exact daaParentTime_delay_activeOnly asyn i l t

/-- Unified effective timestamp $\tau_{\mathrm{eff}}(i, l, t)$ for variable $l$ at agent $i$:
`t` for $l \in \mathcal{R}_i$, `daaParentTime mode asyn i l t` for $l \in \mathcal{S}_i$, and
`asyn.τ i l t` otherwise (in particular for $l \in \mathcal{R}_r$, $r \in \mathrm{ch}(i)$). -/
@[nolint defsWithUnderscore]
noncomputable def daaEffTime {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) : ℕ :=
  if l ∈ d.R_par i then t
  else if l ∈ d.S_par i then daaParentTime mode asyn i l t
  else asyn.τ i l t

theorem daaEffTime_def {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    daaEffTime mode asyn i l t =
      if l ∈ d.R_par i then t
      else if l ∈ d.S_par i then daaParentTime mode asyn i l t
      else asyn.τ i l t := by rfl

theorem daaEffTime_of_mem_R_par {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) {i : Fin m} {l : Fin n}
    (hl : l ∈ d.R_par i) (t : ℕ) :
    daaEffTime mode asyn i l t = t := by
  rw [daaEffTime_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hl))]

theorem daaEffTime_of_mem_S_par {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) {i : Fin m} {l : Fin n}
    (hl : l ∈ d.S_par i) (t : ℕ) :
    daaEffTime mode asyn i l t = daaParentTime mode asyn i l t := by
  have hnotR : l ∉ d.R_par i := Finset.disjoint_right.mp (d.R_par_disjoint_S_par i) hl
  rw [daaEffTime_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotR h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hl))]

theorem daaEffTime_of_mem_R_par_ch {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) (mode : ParentReceiptMode) (asyn : PartialAsynch d)
    {i r : Fin m} {l : Fin n} (hr : r ∈ d.ch i) (hl : l ∈ d.R_par r) (t : ℕ) :
    daaEffTime mode asyn i l t = asyn.τ i l t := by
  have hl_ch : l ∈ (d.ch i).biUnion d.R_par := Finset.mem_biUnion.mpr ⟨r, hr, hl⟩
  have hnotR : l ∉ d.R_par i := Finset.disjoint_right.mp (disjoint_R_par_ch d i) hl_ch
  have hnotS : l ∉ d.S_par i := Finset.disjoint_right.mp (disjoint_S_par_ch htree i) hl_ch
  rw [daaEffTime_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotR h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotS h))]

theorem daaEffTime_le {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    daaEffTime mode asyn i l t ≤ t := by
  rw [daaEffTime_def]; split_ifs
  · exact le_rfl
  · exact daaParentTime_le mode asyn i l t
  · exact asyn.delay_le i l t

theorem daaEffTime_delay_bound {m n : ℕ} {d : AgentDecomposition m n}
    (mode : ParentReceiptMode) (asyn : PartialAsynch d) (i : Fin m) (l : Fin n) (t : ℕ) :
    t + 1 ≤ daaEffTime mode asyn i l t + mode.delayBound asyn.B := by
  have hB : 0 < asyn.B := asyn.hB
  have hB_le : asyn.B ≤ mode.delayBound asyn.B := by
    cases mode
    · simp
    · simp; omega
  rw [daaEffTime_def]; split_ifs
  · omega
  · exact daaParentTime_delay_bound mode asyn i l t
  · have hge := asyn.delay_ge i l t; omega

/-- Delayed gradient field $\mathbf{h}_j(\mathbf{V}^{\tilde i}(t))$ of `Lemma 4.6`
(`bare_jrnl.tex:1268`). -/
@[nolint defsWithUnderscore]
noncomputable def daaDelayedField {m n p : ℕ} (d : AgentDecomposition m n)
    (mode : ParentReceiptMode) (asyn : PartialAsynch d)
    (V : ℕ → SphereConfig p n) (i : Fin m) (j : Fin n) (t : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  (∑ l ∈ d.R_par i, d.globalMatrix j l • (V t l : EuclideanSpace ℝ (Fin p))) +
    (∑ l ∈ d.S_par i,
      d.globalMatrix j l • (V (daaParentTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p))) +
    (∑ r ∈ d.ch i, ∑ l ∈ d.R_par r,
      d.globalMatrix j l • (V (asyn.τ i l t) l : EuclideanSpace ℝ (Fin p)))

theorem daaDelayedField_def {m n p : ℕ} (d : AgentDecomposition m n)
    (mode : ParentReceiptMode) (asyn : PartialAsynch d)
    (V : ℕ → SphereConfig p n) (i : Fin m) (j : Fin n) (t : ℕ) :
    daaDelayedField d mode asyn V i j t =
      (∑ l ∈ d.R_par i, d.globalMatrix j l • (V t l : EuclideanSpace ℝ (Fin p))) +
        (∑ l ∈ d.S_par i,
          d.globalMatrix j l • (V (daaParentTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p))) +
        (∑ r ∈ d.ch i, ∑ l ∈ d.R_par r,
          d.globalMatrix j l • (V (asyn.τ i l t) l : EuclideanSpace ℝ (Fin p))) := by rfl

/-- In a `UniqueParentTree`, for $j \in \mathcal{R}_i$, `daaDelayedField` equals the full sum
$\sum_{l} M_{j, l} v_l(\tau_{\mathrm{eff}}(i, l, t))$. -/
theorem daaDelayedField_eq_sum_univ {m n p : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) (mode : ParentReceiptMode) (asyn : PartialAsynch d)
    (V : ℕ → SphereConfig p n) {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i) (t : ℕ) :
    daaDelayedField d mode asyn V i j t =
      ∑ l : Fin n,
        d.globalMatrix j l • (V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)) := by
  rw [daaDelayedField_def]
  have h1 : (∑ l ∈ d.R_par i, d.globalMatrix j l • (V t l : EuclideanSpace ℝ (Fin p))) =
      ∑ l ∈ d.R_par i,
        d.globalMatrix j l • (V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)) :=
    Finset.sum_congr rfl fun l hl ↦ by rw [daaEffTime_of_mem_R_par mode asyn hl t]
  have h2 : (∑ l ∈ d.S_par i,
      d.globalMatrix j l • (V (daaParentTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p))) =
      ∑ l ∈ d.S_par i,
        d.globalMatrix j l • (V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)) :=
    Finset.sum_congr rfl fun l hl ↦ by rw [daaEffTime_of_mem_S_par mode asyn hl t]
  have h3 : (∑ r ∈ d.ch i, ∑ l ∈ d.R_par r,
      d.globalMatrix j l • (V (asyn.τ i l t) l : EuclideanSpace ℝ (Fin p))) =
      ∑ l ∈ (d.ch i).biUnion d.R_par,
        d.globalMatrix j l • (V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)) := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_ch_R_par d i)]
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [daaEffTime_of_mem_R_par_ch htree mode asyn hr hl t]
  rw [h1, h2, h3]
  have hdisj_Uch : Disjoint (d.R_par i ∪ d.S_par i) ((d.ch i).biUnion d.R_par) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_R_par_ch d i, disjoint_S_par_ch htree i⟩
  rw [← Finset.sum_union (d.R_par_disjoint_S_par i), ← Finset.sum_union hdisj_Uch]
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl_not ↦ ?_
  have hnotR : l ∉ d.R_par i := fun h ↦
    hl_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnotS : l ∉ d.S_par i := fun h ↦
    hl_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnotch : ∀ r ∈ d.ch i, l ∉ d.R_par r := fun r hr h ↦
    hl_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, h⟩))
  rw [htree.globalMatrix_eq_zero_of_not_neighbor hj hnotR hnotS hnotch, zero_smul]

theorem norm_daaDelayedField_le {m n p : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) (mode : ParentReceiptMode) (asyn : PartialAsynch d)
    (V : ℕ → SphereConfig p n) {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i) (t : ℕ) :
    ‖daaDelayedField d mode asyn V i j t‖ ≤ ∑ l : Fin n, |d.globalMatrix j l| := by
  rw [daaDelayedField_eq_sum_univ htree mode asyn V hj t]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]

theorem daaDelayedField_denom_ne_zero {m n p : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) (htree : UniqueParentTree d) (mode : ParentReceiptMode)
    (asyn : PartialAsynch d) {θ : Fin n → ℝ} (hθ : ValidAsyncStepSize d asyn θ)
    (V : ℕ → SphereConfig p n) {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i) (t : ℕ) :
    (V t j : EuclideanSpace ℝ (Fin p)) - θ j • daaDelayedField d mode asyn V i j t ≠ 0 :=
  daa_denom_ne_zero hasyn hθ j (V t j) (norm_daaDelayedField_le htree mode asyn V hj t)

/-- One compact asynchronous coordinate update step on `SphereVec p`: normalizes
$v - \theta_j h$ when $t \in T^i$ and leaves $v$ unchanged when $t \notin T^i$. -/
@[nolint defsWithUnderscore]
noncomputable def daaStep {m n p : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (θ : Fin n → ℝ) (i : Fin m) (j : Fin n) (t : ℕ)
    (v : SphereVec p) (h : EuclideanSpace ℝ (Fin p))
    (hne : (v : EuclideanSpace ℝ (Fin p)) - θ j • h ≠ 0) : SphereVec p :=
  @ite _ (t ∈ asyn.T i) (Classical.propDecidable _)
    (normalizeSphere ((v : EuclideanSpace ℝ (Fin p)) - θ j • h) hne) v

theorem daaStep_def {m n p : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (θ : Fin n → ℝ) (i : Fin m) (j : Fin n) (t : ℕ)
    (v : SphereVec p) (h : EuclideanSpace ℝ (Fin p))
    (hne : (v : EuclideanSpace ℝ (Fin p)) - θ j • h ≠ 0) :
    daaStep asyn θ i j t v h hne =
      @ite _ (t ∈ asyn.T i) (Classical.propDecidable _)
        (normalizeSphere ((v : EuclideanSpace ℝ (Fin p)) - θ j • h) hne) v := by rfl

theorem daaStep_of_mem {m n p : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (θ : Fin n → ℝ) (i : Fin m) (j : Fin n) (t : ℕ)
    (v : SphereVec p) (h : EuclideanSpace ℝ (Fin p))
    (hne : (v : EuclideanSpace ℝ (Fin p)) - θ j • h ≠ 0) (ht : t ∈ asyn.T i) :
    daaStep asyn θ i j t v h hne =
      normalizeSphere ((v : EuclideanSpace ℝ (Fin p)) - θ j • h) hne := by
  rw [daaStep_def asyn θ i j t v h hne]
  classical
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)

theorem daaStep_of_not_mem {m n p : ℕ} {d : AgentDecomposition m n}
    (asyn : PartialAsynch d) (θ : Fin n → ℝ) (i : Fin m) (j : Fin n) (t : ℕ)
    (v : SphereVec p) (h : EuclideanSpace ℝ (Fin p))
    (hne : (v : EuclideanSpace ℝ (Fin p)) - θ j • h ≠ 0) (ht : t ∉ asyn.T i) :
    daaStep asyn θ i j t v h hne = v := by
  rw [daaStep_def asyn θ i j t v h hne]
  classical
  exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (ht hmem)

private def appendHist {α : Type*} {t : ℕ} (f : Fin (t + 1) → α) (x : α) :
    Fin (t + 2) → α :=
  fun k ↦ if hk : k.val ≤ t then f ⟨k.val, Nat.lt_succ_of_le hk⟩ else x

private theorem appendHist_last {α : Type*} {t : ℕ} (f : Fin (t + 1) → α) (x : α) :
    appendHist f x (Fin.last (t + 1)) = x :=
  dite_eq_right_iff.mpr fun h ↦ False.elim (Nat.not_succ_le_self t h)

private theorem appendHist_le {α : Type*} {t : ℕ} (f : Fin (t + 1) → α) (x : α)
    {s : ℕ} (hs : s ≤ t) :
    appendHist f x ⟨s, Nat.lt_succ_of_le (Nat.le_succ_of_le hs)⟩ =
      f ⟨s, Nat.lt_succ_of_le hs⟩ := by
  simp [appendHist, hs]

private noncomputable def daaSelfBuf {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d) {t : ℕ}
    (prev : Fin (t + 1) → Fin m → Fin n → SphereVec p) (i : Fin m) (l : Fin n) : SphereVec p :=
  match mode with
  | .continuous =>
    if l ∈ d.S_par i then
      prev ⟨asyn.τ i l t, Nat.lt_succ_of_le (asyn.delay_le i l t)⟩ (d.owner l) l
    else
      prev (Fin.last t) i l
  | .activeOnly => prev (Fin.last t) i l

private noncomputable def daaNext {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ) (t : ℕ)
    (prev : Fin (t + 1) → Fin m → Fin n → SphereVec p) (i : Fin m) (j : Fin n) : SphereVec p :=
  @ite _ (t ∈ asyn.T i) (Classical.propDecidable _)
    (if hjR : j ∈ d.R_par i then
      let buf : Fin n → SphereVec p := daaSelfBuf mode d asyn prev i
      let chBuf : Fin m → Fin n → SphereVec p := fun r l ↦
        prev ⟨asyn.τ i l t, Nat.lt_succ_of_le (asyn.delay_le i l t)⟩ r l
      let hraw : EuclideanSpace ℝ (Fin p) :=
        (∑ l ∈ d.J i, d.Mbar i j l • (buf l : EuclideanSpace ℝ (Fin p))) +
          (∑ r ∈ d.ch i, ∑ l ∈ d.J r,
            d.Mbar r j l • (chBuf r l : EuclideanSpace ℝ (Fin p)))
      have hne : (prev (Fin.last t) i j : EuclideanSpace ℝ (Fin p)) - θ j • hraw ≠ 0 :=
        daa_denom_ne_zero hasyn hθ j (prev (Fin.last t) i j)
          (norm_distributed_field_le hasyn htree hjR buf chBuf)
      normalizeSphere ((prev (Fin.last t) i j : EuclideanSpace ℝ (Fin p)) - θ j • hraw) hne
    else if j ∈ d.S_par i then
      prev ⟨asyn.τ i j t, Nat.lt_succ_of_le (asyn.delay_le i j t)⟩ (d.owner j) j
    else
      prev (Fin.last t) i j)
    (prev (Fin.last t) i j)

/-- History-preserving local distributed state sequence for `Algorithm 2`
(`bare_jrnl.tex:880-929`). -/
private noncomputable def daaHist {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) :
    (t : ℕ) → Fin (t + 1) → Fin m → Fin n → SphereVec p
  | 0 => fun _ _ j ↦ V₀ j
  | t + 1 =>
    let prev := daaHist mode d asyn hasyn htree θ hθ V₀ t
    appendHist prev (daaNext mode d asyn hasyn htree θ hθ t prev)

/-- Local distributed variable trajectory $v_j^{\tilde i}(t)$ generated by `Algorithm 2`
(`bare_jrnl.tex:880-929`). -/
@[nolint defsWithUnderscore]
noncomputable def daaLocalSeq {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (t : ℕ) (i : Fin m) (j : Fin n) : SphereVec p :=
  daaHist mode d asyn hasyn htree θ hθ V₀ t (Fin.last t) i j

private theorem daaHist_eq_daaLocalSeq {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) :
    ∀ (t s : ℕ) (hs : s ≤ t),
      daaHist mode d asyn hasyn htree θ hθ V₀ t ⟨s, Nat.lt_succ_of_le hs⟩ =
        daaLocalSeq mode d asyn hasyn htree θ hθ V₀ s := by
  intro t
  induction t with
  | zero =>
    intro s hs
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0; rfl
  | succ t ih =>
    intro s hs
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · rfl
    · have hsle : s ≤ t := Nat.lt_succ_iff.mp hlt
      change appendHist (daaHist mode d asyn hasyn htree θ hθ V₀ t) _
        ⟨s, Nat.lt_succ_of_le (Nat.le_succ_of_le hsle)⟩ = _
      rw [appendHist_le _ _ hsle]
      exact ih s hsle

@[simp]
theorem daaLocalSeq_zero {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (i : Fin m) (j : Fin n) :
    daaLocalSeq mode d asyn hasyn htree θ hθ V₀ 0 i j = V₀ j := by rfl

/-- Canonical global owned trajectory $V(t) \in (S^{p-1})^n$ extracted from `daaLocalSeq` via
$v_j(t) = v_j^{\mathrm{owner}(j)}(t)$ (`bare_jrnl.tex:1257`). -/
@[nolint defsWithUnderscore]
noncomputable def daaSeq {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (t : ℕ) : SphereConfig p n :=
  fun j ↦ daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t (d.owner j) j

theorem daaSeq_def {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (t : ℕ) :
    daaSeq mode d asyn hasyn htree θ hθ V₀ t =
      fun j ↦ daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t (d.owner j) j := by rfl

@[simp]
theorem daaSeq_apply {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (t : ℕ) (j : Fin n) :
    daaSeq mode d asyn hasyn htree θ hθ V₀ t j =
      daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t (d.owner j) j := by rfl

theorem daaSeq_zero {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (j : Fin n) :
    daaSeq mode d asyn hasyn htree θ hθ V₀ 0 j = V₀ j := by rfl

/-- One-step update law for a coupling variable `l ∈ d.S_par i` in `daaLocalSeq`:
when `t ∈ asyn.T i`, agent `i` refreshes from `daaSeq` at `asyn.τ i l t`; otherwise it keeps its
value from time `t`. -/
theorem daaLocalSeq_succ_S_par {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (t : ℕ) {i : Fin m} {l : Fin n} (hl : l ∈ d.S_par i) :
    daaLocalSeq mode d asyn hasyn htree θ hθ V₀ (t + 1) i l =
      @ite _ (t ∈ asyn.T i) (Classical.propDecidable _)
        (daaSeq mode d asyn hasyn htree θ hθ V₀ (asyn.τ i l t) l)
        (daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t i l) := by
  have hnotR : l ∉ d.R_par i := Finset.disjoint_right.mp (d.R_par_disjoint_S_par i) hl
  change appendHist (daaHist mode d asyn hasyn htree θ hθ V₀ t) _ (Fin.last (t + 1)) i l = _
  rw [appendHist_last]
  dsimp only [daaNext]
  classical
  by_cases ht : t ∈ asyn.T i
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)),
      dite_eq_right_iff.mpr (fun h ↦ False.elim (hnotR h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hl))]
    have hprev := daaHist_eq_daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t (asyn.τ i l t)
      (asyn.delay_le i l t)
    exact congr_fun (congr_fun hprev (d.owner l)) l
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h))]
    rfl

private theorem daaLocalSeq_activeOnly_S_par {m n p : ℕ}
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) {i : Fin m} {l : Fin n} (hl : l ∈ d.S_par i) :
    ∀ t : ℕ,
      daaLocalSeq .activeOnly d asyn hasyn htree θ hθ V₀ t i l =
        daaSeq .activeOnly d asyn hasyn htree θ hθ V₀
          (daaParentTime .activeOnly asyn i l t) l := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [daaLocalSeq_succ_S_par .activeOnly d asyn hasyn htree θ hθ V₀ t hl,
      daaParentTime_activeOnly_succ]
    classical
    split_ifs
    · rfl
    · exact ih

/-- **`Lemma 4.6` (`bare_jrnl.tex:1258-1269`)**: compact global update form of the
distributed asynchronous algorithm (`Algorithm 2`), valid for both continuous parent-copy receipt
(`delay ≤ B - 1`) and active-only buffer updates (`delay ≤ 2B - 1`). -/
theorem asyn_comp {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (i : Fin m) {j : Fin n} (hj : j ∈ d.R_par i) (t : ℕ) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    let hj_vec := daaDelayedField d mode asyn V i j t
    (t ∈ asyn.T i →
      V (t + 1) j = normalizeSphere ((V t j : EuclideanSpace ℝ (Fin p)) - θ j • hj_vec)
        (daaDelayedField_denom_ne_zero hasyn htree mode asyn hθ V hj t)) ∧
    (t ∉ asyn.T i → V (t + 1) j = V t j) := by
  dsimp only
  have hown : d.owner j = i := (d.mem_R_par_iff_owner i j).mp hj
  have hV_succ : daaSeq mode d asyn hasyn htree θ hθ V₀ (t + 1) j =
      daaLocalSeq mode d asyn hasyn htree θ hθ V₀ (t + 1) i j := by
    rw [daaSeq_apply, hown]
  have hV_curr : daaSeq mode d asyn hasyn htree θ hθ V₀ t j =
      daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t i j := by
    rw [daaSeq_apply, hown]
  constructor
  · intro ht
    rw [hV_succ]
    change appendHist (daaHist mode d asyn hasyn htree θ hθ V₀ t) _ (Fin.last (t + 1)) i j = _
    rw [appendHist_last]
    dsimp only [daaNext]
    classical
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)]
    split_ifs
    apply Subtype.ext
    rw [coe_normalizeSphere, coe_normalizeSphere]
    congr 1
    have hv_eq : (daaHist mode d asyn hasyn htree θ hθ V₀ t (Fin.last t) i j :
        EuclideanSpace ℝ (Fin p)) =
        (daaSeq mode d asyn hasyn htree θ hθ V₀ t j : EuclideanSpace ℝ (Fin p)) := by
      rw [hV_curr]; rfl
    rw [hv_eq]
    congr 1
    congr 1
    let prev := daaHist mode d asyn hasyn htree θ hθ V₀ t
    let buf : Fin n → SphereVec p := daaSelfBuf mode d asyn prev i
    let chBuf : Fin m → Fin n → SphereVec p := fun r l ↦
      prev ⟨asyn.τ i l t, Nat.lt_succ_of_le (asyn.delay_le i l t)⟩ r l
    rw [distributed_field_split hasyn htree hj
      (fun l ↦ (buf l : EuclideanSpace ℝ (Fin p)))
      (fun r l ↦ (chBuf r l : EuclideanSpace ℝ (Fin p))), daaDelayedField_def]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hown_l : d.owner l = i := (d.mem_R_par_iff_owner i l).mp hl
        have hnotS : l ∉ d.S_par i := Finset.disjoint_left.mp (d.R_par_disjoint_S_par i) hl
        have hbuf_l : buf l = daaSeq mode d asyn hasyn htree θ hθ V₀ t l := by
          cases mode with
          | continuous =>
            dsimp only [buf, daaSelfBuf]
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnotS h), daaSeq_apply, hown_l]; rfl
          | activeOnly =>
            dsimp only [buf, daaSelfBuf]
            rw [daaSeq_apply, hown_l]; rfl
        rw [hbuf_l]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hbuf_l : buf l =
            daaSeq mode d asyn hasyn htree θ hθ V₀ (daaParentTime mode asyn i l t) l := by
          cases mode with
          | continuous =>
            dsimp only [buf, daaSelfBuf]
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hl), daaParentTime_continuous,
              daaSeq_apply]
            have hprev := daaHist_eq_daaLocalSeq .continuous d asyn hasyn htree θ hθ V₀ t
              (asyn.τ i l t) (asyn.delay_le i l t)
            exact congr_fun (congr_fun hprev (d.owner l)) l
          | activeOnly =>
            exact daaLocalSeq_activeOnly_S_par d asyn hasyn htree θ hθ V₀ hl t
        rw [hbuf_l]
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
      have hown_l : d.owner l = r := (d.mem_R_par_iff_owner r l).mp hl
      have hch_l : chBuf r l = daaSeq mode d asyn hasyn htree θ hθ V₀ (asyn.τ i l t) l := by
        dsimp only [chBuf]
        rw [daaSeq_apply, hown_l]
        have hprev := daaHist_eq_daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t
          (asyn.τ i l t) (asyn.delay_le i l t)
        exact congr_fun (congr_fun hprev r) l
      rw [hch_l]
  · intro ht
    rw [hV_succ, hV_curr]
    change appendHist (daaHist mode d asyn hasyn htree θ hθ V₀ t) _ (Fin.last (t + 1)) i j = _
    rw [appendHist_last]
    dsimp only [daaNext]
    classical
    rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (ht hmem)]
    rfl

/-- Compact `daaStep` form of `Lemma 4.6`. -/
theorem asyn_comp_eq_daaStep {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (i : Fin m) {j : Fin n} (hj : j ∈ d.R_par i) (t : ℕ) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    let hj_vec := daaDelayedField d mode asyn V i j t
    V (t + 1) j = daaStep asyn θ i j t (V t j) hj_vec
      (daaDelayedField_denom_ne_zero hasyn htree mode asyn hθ V hj t) := by
  dsimp only
  obtain ⟨hmem, hnot⟩ := asyn_comp mode d asyn hasyn htree θ hθ V₀ i hj t
  by_cases ht : t ∈ asyn.T i
  · rw [daaStep_of_mem _ _ _ _ _ _ _ _ ht]
    exact hmem ht
  · rw [daaStep_of_not_mem _ _ _ _ _ _ _ _ ht]
    exact hnot ht

end DistributedAsynchronousAlgorithm

section CoordinateDescent

/-- Asynchronous coordinate update direction
$s_j(t) = \theta_j^{-1}(v_j(t + 1) - v_j(t))$ (Eq. (37), `bare_jrnl.tex:1304`). -/
@[nolint defsWithUnderscore]
noncomputable def daaDir {n p : ℕ} (θ : Fin n → ℝ) (j : Fin n)
    (V_t V_next : SphereConfig p n) : EuclideanSpace ℝ (Fin p) :=
  (θ j)⁻¹ • ((V_next j : EuclideanSpace ℝ (Fin p)) - (V_t j : EuclideanSpace ℝ (Fin p)))

theorem daaDir_def {n p : ℕ} (θ : Fin n → ℝ) (j : Fin n)
    (V_t V_next : SphereConfig p n) :
    daaDir θ j V_t V_next =
      (θ j)⁻¹ • ((V_next j : EuclideanSpace ℝ (Fin p)) - (V_t j : EuclideanSpace ℝ (Fin p))) := by
  rfl

@[simp]
theorem daaDir_apply {n p : ℕ} (θ : Fin n → ℝ) (j : Fin n)
    (V_t V_next : SphereConfig p n) (r : Fin p) :
    daaDir θ j V_t V_next r =
      (θ j)⁻¹ * ((V_next j : EuclideanSpace ℝ (Fin p)) r - (V_t j : EuclideanSpace ℝ (Fin p)) r) :=
  by rfl

/-- At inactive times $t \notin T^i$, the update direction $s_j(t)$ vanishes for
$j \in \mathcal{R}_i$ (`bare_jrnl.tex:1310`). -/
theorem daaDir_eq_zero_of_not_mem {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i)
    {t : ℕ} (ht : t ∉ asyn.T i) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    daaDir θ j (V t) (V (t + 1)) = 0 := by
  dsimp only
  have heq := (asyn_comp mode d asyn hasyn htree θ hθ V₀ i hj t).2 ht
  rw [daaDir_def, heq, sub_self, smul_zero]

/-- Exact algebraic sphere-retraction identity: for any unit vector $v$, step size $\eta > 0$,
and $v' = (v - \eta h) / \|v - \eta h\|$, the direction $s = \eta^{-1}(v' - v)$ satisfies
$\langle s, h \rangle = -\frac{1 + \|v - \eta h\|}{2} \|s\|^2$. -/
theorem sphere_step_inner_eq {p : ℕ} (v : SphereVec p) (h : EuclideanSpace ℝ (Fin p))
    {η : ℝ} (hη : 0 < η) (hne : (v : EuclideanSpace ℝ (Fin p)) - η • h ≠ 0) :
    let u := (v : EuclideanSpace ℝ (Fin p)) - η • h
    let v' := normalizeSphere u hne
    let s := η⁻¹ • ((v' : EuclideanSpace ℝ (Fin p)) - (v : EuclideanSpace ℝ (Fin p)))
    ⟪s, h⟫_ℝ = -((1 + ‖u‖) / 2) * ‖s‖ ^ 2 := by
  intro u v' s
  have hy_ne : ‖u‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hne)
  have hη_ne : η ≠ 0 := ne_of_gt hη
  have hv'_smul : ‖u‖ • (v' : EuclideanSpace ℝ (Fin p)) = u := by
    rw [coe_normalizeSphere, normalizeVec_def, smul_smul, mul_inv_cancel₀ hy_ne, one_smul]
  have hh_eq : h = η⁻¹ • ((v : EuclideanSpace ℝ (Fin p)) -
      ‖u‖ • (v' : EuclideanSpace ℝ (Fin p))) := by
    rw [hv'_smul]
    have hu : (v : EuclideanSpace ℝ (Fin p)) - u = η • h := by simp [u]
    rw [hu, smul_smul, inv_mul_cancel₀ hη_ne, one_smul]
  have hinner_core :
      ⟪(v' : EuclideanSpace ℝ (Fin p)) - (v : EuclideanSpace ℝ (Fin p)),
        (v : EuclideanSpace ℝ (Fin p)) - ‖u‖ • (v' : EuclideanSpace ℝ (Fin p))⟫_ℝ =
      -(1 + ‖u‖) * (1 - ⟪(v' : EuclideanSpace ℝ (Fin p)),
        (v : EuclideanSpace ℝ (Fin p))⟫_ℝ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_sphereVec v', real_inner_self_sphereVec v,
      real_inner_comm (v : EuclideanSpace ℝ (Fin p)) (v' : EuclideanSpace ℝ (Fin p))]
    ring
  have hnorm_diff :
      ‖(v' : EuclideanSpace ℝ (Fin p)) - (v : EuclideanSpace ℝ (Fin p))‖ ^ 2 =
        2 * (1 - ⟪(v' : EuclideanSpace ℝ (Fin p)), (v : EuclideanSpace ℝ (Fin p))⟫_ℝ) := by
    rw [norm_sub_sq_real, norm_coe_sphereVec v', norm_coe_sphereVec v]; ring
  have hnorm_s : ‖s‖ ^ 2 =
      (η⁻¹) ^ 2 * ‖(v' : EuclideanSpace ℝ (Fin p)) - (v : EuclideanSpace ℝ (Fin p))‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le), mul_pow]
  calc ⟪s, h⟫_ℝ
      = ⟪η⁻¹ • ((v' : EuclideanSpace ℝ (Fin p)) - (v : EuclideanSpace ℝ (Fin p))),
          η⁻¹ • ((v : EuclideanSpace ℝ (Fin p)) - ‖u‖ • (v' : EuclideanSpace ℝ (Fin p)))⟫_ℝ := by
        rw [hh_eq]
    _ = η⁻¹ * (η⁻¹ *
          ⟪(v' : EuclideanSpace ℝ (Fin p)) - (v : EuclideanSpace ℝ (Fin p)),
            (v : EuclideanSpace ℝ (Fin p)) - ‖u‖ • (v' : EuclideanSpace ℝ (Fin p))⟫_ℝ) := by
        rw [real_inner_smul_left, real_inner_smul_right]
    _ = -((1 + ‖u‖) / 2) *
          ((η⁻¹) ^ 2 * ‖(v' : EuclideanSpace ℝ (Fin p)) - (v : EuclideanSpace ℝ (Fin p))‖ ^ 2) := by
        rw [hinner_core, hnorm_diff]; ring
    _ = -((1 + ‖u‖) / 2) * ‖s‖ ^ 2 := by rw [hnorm_s]

/-- **Exact coordinate descent identity (repair of `Lemma 4.7`,
`bare_jrnl.tex:1312-1333`)**: for every agent $i$, owned variable $j \in \mathcal{R}_i$, and time
$t$,
$$\langle s_j(t), \mathbf{h}_j(\mathbf{V}^i(t)) \rangle
  = -\frac{1 + y_j(t)}{2} \|s_j(t)\|^2,$$
where $y_j(t) = \|v_j(t) - \theta_j \mathbf{h}_j(\mathbf{V}^i(t))\|$. -/
theorem coor_descent_eq {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (i : Fin m) {j : Fin n} (hj : j ∈ d.R_par i) (t : ℕ) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    let hj_vec := daaDelayedField d mode asyn V i j t
    let sj := daaDir θ j (V t) (V (t + 1))
    let yj := ‖(V t j : EuclideanSpace ℝ (Fin p)) - θ j • hj_vec‖
    ⟪sj, hj_vec⟫_ℝ = -((1 + yj) / 2) * ‖sj‖ ^ 2 := by
  dsimp only
  by_cases ht : t ∈ asyn.T i
  · have hstep := (asyn_comp mode d asyn hasyn htree θ hθ V₀ i hj t).1 ht
    rw [daaDir_def, hstep]
    exact sphere_step_inner_eq _ _ (hθ.pos j)
      (daaDelayedField_denom_ne_zero hasyn htree mode asyn hθ _ hj t)
  · have hs0 := daaDir_eq_zero_of_not_mem mode d asyn hasyn htree θ hθ V₀ hj ht
    rw [hs0, inner_zero_left, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- **Sharp repaired `Lemma 4.7` (`bare_jrnl.tex:1315`)**:
$\langle s_j(t), \mathbf{h}_j(\mathbf{V}^i(t)) \rangle \le -\frac{1}{2}\|s_j(t)\|^2$,
and equivalently with the true Euclidean gradient factor $2$,
$\langle s_j(t), 2 \mathbf{h}_j(\mathbf{V}^i(t)) \rangle \le -\|s_j(t)\|^2$. -/
theorem coor_descent_repaired {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (i : Fin m) {j : Fin n} (hj : j ∈ d.R_par i) (t : ℕ) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    let hj_vec := daaDelayedField d mode asyn V i j t
    let sj := daaDir θ j (V t) (V (t + 1))
    ⟪sj, hj_vec⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖sj‖ ^ 2 ∧
      ⟪sj, (2 : ℝ) • hj_vec⟫_ℝ ≤ -‖sj‖ ^ 2 := by
  dsimp only
  have heq := coor_descent_eq mode d asyn hasyn htree θ hθ V₀ i hj t
  dsimp only at heq
  have hy_nn : 0 ≤ ‖(daaSeq mode d asyn hasyn htree θ hθ V₀ t j : EuclideanSpace ℝ (Fin p)) -
      θ j • daaDelayedField d mode asyn (daaSeq mode d asyn hasyn htree θ hθ V₀) i j t‖ :=
    norm_nonneg _
  have hs_nn : 0 ≤ ‖daaDir θ j (daaSeq mode d asyn hasyn htree θ hθ V₀ t)
      (daaSeq mode d asyn hasyn htree θ hθ V₀ (t + 1))‖ ^ 2 := sq_nonneg _
  have h1 : ⟪daaDir θ j (daaSeq mode d asyn hasyn htree θ hθ V₀ t)
        (daaSeq mode d asyn hasyn htree θ hθ V₀ (t + 1)),
      daaDelayedField d mode asyn (daaSeq mode d asyn hasyn htree θ hθ V₀) i j t⟫_ℝ ≤
      -(1 / 2 : ℝ) * ‖daaDir θ j (daaSeq mode d asyn hasyn htree θ hθ V₀ t)
        (daaSeq mode d asyn hasyn htree θ hθ V₀ (t + 1))‖ ^ 2 := by rw [heq]; nlinarith
  exact ⟨h1, by rw [real_inner_smul_right]; linarith⟩

/-- **Counterexample to the literal inequality in `Lemma 4.7` (`bare_jrnl.tex:1315`)**:
on the concrete rational instance $m = 2$, $n = 3$, $p = 3$, $B = 1$, $\theta_j = 1/12$,
$M_{0,1} = M_{1,0} = 1$, $v_0(0) = (1, 0, 0)$, $v_1(0) = (3/5, 4/5, 0)$, every standing and
asynchronous hypothesis holds, yet the literal inequality
$\langle s_0(0), \mathbf{h}_0(\mathbf{V}^1(0)) \rangle \le -\|s_0(0)\|^2$ fails (for both
`ParentReceiptMode.continuous` and `ParentReceiptMode.activeOnly`). -/
theorem coor_descent_counterexample (mode : ParentReceiptMode) :
    ∃ (d : AgentDecomposition 2 3) (asyn : PartialAsynch d) (θ : Fin 3 → ℝ)
      (V₀ : SphereConfig 3 3) (hasyn : AsynAssump d) (htree : UniqueParentTree d)
      (hθ : ValidAsyncStepSize d asyn θ),
      AssumptionPro d 3 ∧ SRIndice d ∧ TwoShare d ∧
      ∃ (i : Fin 2) (j : Fin 3), j ∈ d.R_par i ∧
        let V := daaSeq mode d asyn hasyn htree θ hθ V₀
        let hj_vec := daaDelayedField d mode asyn V i j 0
        let sj := daaDir θ j (V 0) (V 1)
        ¬ (⟪sj, hj_vec⟫_ℝ ≤ -‖sj‖ ^ 2) := by
  let G : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
  let J : Fin 2 → Finset (Fin 3) := ![{1, 2}, {0, 1}]
  let M₀ : Matrix (Fin 3) (Fin 3) ℝ := 0
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
  let Mbar : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![M₀, M₁]
  have hconn : G.Connected := ⟨fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · exact SimpleGraph.Reachable.refl i
    · exact SimpleGraph.Adj.reachable (by simp [G, hij])⟩
  let d : AgentDecomposition 2 3 :=
    { G := G, J := J, Mbar := Mbar, hm_lt_n := by norm_num, G_connected := hconn
      overlap_adj := fun i j hij _ ↦ by simp [G, hij]
      Mbar_symm := fun i ↦ by
        fin_cases i
        · ext a b; simp [Mbar, M₀]
        · ext a b; fin_cases a <;> fin_cases b <;> simp [Mbar, M₁]
      Mbar_support := fun i j k hjk ↦ by
        fin_cases i
        · simp [Mbar, M₀]
        · rcases hjk with hj | hk
          · fin_cases j <;> simp [J] at hj; fin_cases k <;> simp [Mbar, M₁]
          · fin_cases k <;> simp [J] at hk; fin_cases j <;> simp [Mbar, M₁]
      cover := fun j ↦ by fin_cases j <;> [exact ⟨1, by simp [J]⟩;
        exact ⟨0, by simp [J]⟩; exact ⟨0, by simp [J]⟩] }
  let asyn : PartialAsynch d :=
    { B := 1, hB := by norm_num, T := fun _ ↦ Set.univ, τ := fun _ _ t ↦ t
      active_window := fun _ t ↦ ⟨t, le_rfl, by omega, trivial⟩
      delay_le := fun _ _ _ ↦ le_rfl, delay_ge := fun _ _ _ ↦ le_rfl
      self_no_delay := fun _ _ _ _ ↦ rfl }
  have htree : UniqueParentTree d := by
    rw [uniqueParentTree_def]; intro i; fin_cases i
    · have h0 : d.parentSet 0 = ∅ := by
        ext k; fin_cases k <;> simp [AgentDecomposition.mem_parentSet_iff]
      change (d.parentSet 0).card ≤ 1; rw [h0]; simp
    · have h1 : d.parentSet 1 = {0} := by
        ext k; fin_cases k <;> simp [AgentDecomposition.mem_parentSet_iff, d, J]
      change (d.parentSet 1).card ≤ 1; rw [h1]; simp
  have hpro : AssumptionPro d 3 :=
    { M_nonneg := fun j l ↦ by
        fin_cases j <;> fin_cases l <;>
          simp [AgentDecomposition.globalMatrix_apply, d, Mbar, M₀, M₁]
      M_diag_zero := fun j ↦ by
        fin_cases j <;> simp [AgentDecomposition.globalMatrix_apply, d, Mbar, M₀, M₁]
      p_gt_sqrt := by rw [Real.sqrt_lt' (by positivity)]; norm_num }
  have hR0 : d.R_par 0 = {1, 2} := by
    ext j; fin_cases j <;> simp [d.mem_R_par_iff, d.mem_S_par_iff, d.mem_parentSet_iff, d, J]
  have hR1 : d.R_par 1 = {0} := by
    ext j; fin_cases j <;> simp [d.mem_R_par_iff, d.mem_S_par_iff, d.mem_parentSet_iff, d, J]
  have hS0 : d.S_par 0 = ∅ := by
    ext j; fin_cases j <;> simp [d.mem_S_par_iff, d.mem_parentSet_iff]
  have hS1 : d.S_par 1 = {1} := by
    ext j; fin_cases j <;> simp [d.mem_S_par_iff, d.mem_parentSet_iff, d, J]
  have hSR : SRIndice d := by
    rw [srIndice_def]; intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨fun r hr j hj l hl ↦ ?_, fun l _ q hq ↦ ?_⟩
      · have hr1 : r = 1 := by
          rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
          · simp [d.mem_ch_iff] at hr
          · rfl
        rw [hr1, hR1] at hj; rw [hR0] at hl
        simp only [Finset.mem_singleton, Finset.mem_insert] at hj hl
        rcases hl with rfl | rfl <;> rw [hj] <;> decide
      · rw [hS0] at hq; simp at hq
    · refine ⟨fun r hr _ _ _ _ ↦ ?_, fun l hl q hq ↦ ?_⟩
      · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp [d.mem_ch_iff] at hr
      · rw [hR1] at hl; rw [hS1] at hq
        rw [Finset.mem_singleton.mp hl, Finset.mem_singleton.mp hq]; decide
  have hMbar0 : d.Mbar 0 = M₀ := rfl
  have hMbar1 : d.Mbar 1 = M₁ := rfl
  have hJ0 : d.J 0 = {1, 2} := rfl
  have hglob : ∀ a b, d.globalMatrix a b = M₁ a b := fun a b ↦ by
    rw [AgentDecomposition.globalMatrix_apply, Fin.sum_univ_two, hMbar0, hMbar1]; simp [M₀]
  have hasyn : AsynAssump d := by
    rw [asynAssump_def]
    refine ⟨fun i j l hj hl ↦ ?_, fun i₁ i₂ j l hi ↦ ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [hR0] at hj; rw [hJ0] at hl; rw [hMbar0, hglob]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj hl
        rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [M₀, M₁]
      · rw [hMbar1, hglob]
    · rcases (by omega : i₁ = 0 ∨ i₁ = 1) with rfl | rfl <;>
        rcases (by omega : i₂ = 0 ∨ i₂ = 1) with rfl | rfl
      · exact False.elim (hi rfl)
      · left; simp [hMbar0, M₀]
      · right; simp [hMbar0, M₀]
      · exact False.elim (hi rfl)
  have hL_le : maxLocalGradLip d ≤ 2 := by
    rw [maxLocalGradLip_le_iff]; intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [localGradLip_def, hMbar0]; simp [M₀]
    · rw [localGradLip_def, hMbar1, Matrix.l2OpNorm_smul, Real.norm_of_nonneg (by positivity)]
      have hM1_le : Matrix.l2OpNorm M₁ ≤ 1 := by
        let T₁ := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 3) (n := Fin 3)).trans
          LinearMap.toContinuousLinearMap M₁
        rw [Matrix.l2OpNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound T₁ zero_le_one fun x ↦ ?_
        rw [one_mul]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have h0 : (T₁ x).ofLp 0 = x.ofLp 1 := by
          simp [T₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M₁]
        have h1 : (T₁ x).ofLp 1 = x.ofLp 0 := by
          simp [T₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M₁]
        have h2 : (T₁ x).ofLp 2 = 0 := by
          simp [T₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M₁]
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        change ‖(T₁ x).ofLp 0‖ ^ 2 + ‖(T₁ x).ofLp 1‖ ^ 2 + ‖(T₁ x).ofLp 2‖ ^ 2 ≤
          ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2
        rw [h0, h1, h2, norm_zero]; nlinarith [sq_nonneg ‖x.ofLp 2‖]
      linarith
  let θ : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 12
  have hθ : ValidAsyncStepSize d asyn θ := by
    rw [validAsyncStepSize_def]; intro j
    refine ⟨by norm_num [θ], ?_⟩
    have hL_nn : 0 ≤ maxLocalGradLip d := maxLocalGradLip_nonneg d
    have hB_eq : (asyn.B : ℝ) = 1 := by simp [asyn]
    rw [hB_eq]; dsimp only [θ]; nlinarith
  let e0 : SphereVec 3 :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [Metric.mem_sphere, dist_zero_right]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num⟩
  let w1 : SphereVec 3 :=
    ⟨WithLp.toLp 2 ![(3 : ℝ) / 5, (4 : ℝ) / 5, 0], by
      rw [Metric.mem_sphere, dist_zero_right]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num⟩
  let V₀ : SphereConfig 3 3 := ![e0, w1, e0]
  refine ⟨d, asyn, θ, V₀, hasyn, htree, hθ, hpro, hSR, twoShare_of_uniqueParent htree,
    1, 0, by rw [hR1]; simp, ?_⟩
  dsimp only
  let V := daaSeq mode d asyn hasyn htree θ hθ V₀
  have hj0 : (0 : Fin 3) ∈ d.R_par 1 := by rw [hR1]; simp
  have heq := coor_descent_eq mode d asyn hasyn htree θ hθ V₀ 1 hj0 0
  dsimp only at heq
  have hh0 : daaDelayedField d mode asyn V 1 0 0 = (w1 : EuclideanSpace ℝ (Fin 3)) := by
    rw [daaDelayedField_eq_sum_univ htree mode asyn V hj0 0, Fin.sum_univ_three]
    have ht0 : ∀ l : Fin 3, daaEffTime mode asyn 1 l 0 = 0 := fun l ↦
      Nat.eq_zero_of_le_zero (daaEffTime_le mode asyn 1 l 0)
    simp only [ht0, hglob, V, daaSeq_zero]
    have hM00 : M₁ 0 0 = 0 := rfl
    have hM01 : M₁ 0 1 = 1 := rfl
    have hM02 : M₁ 0 2 = 0 := rfl
    rw [hM00, hM01, hM02]; simp [V₀]
  have hV0_0 : V 0 0 = e0 := rfl
  let u0 : EuclideanSpace ℝ (Fin 3) :=
    (V 0 0 : EuclideanSpace ℝ (Fin 3)) - θ 0 • daaDelayedField d mode asyn V 1 0 0
  have hu0_sq : ‖u0‖ ^ 2 = (3265 : ℝ) / 3600 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [u0, hV0_0, hh0, θ, e0, w1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hu0_lt_one : ‖u0‖ < 1 := by have hnn := norm_nonneg u0; nlinarith [hu0_sq]
  have hu0_pos : 0 < ‖u0‖ := by have hnn := norm_nonneg u0; nlinarith [hu0_sq]
  have hs0_ne : daaDir θ 0 (V 0) (V 1) ≠ 0 := by
    intro hs0
    have hstep : V 1 0 = normalizeSphere u0
        (daaDelayedField_denom_ne_zero hasyn htree mode asyn hθ V hj0 0) :=
      (asyn_comp mode d asyn hasyn htree θ hθ V₀ 1 hj0 0).1 (by simp [asyn])
    have hcoord1 : (daaDir θ 0 (V 0) (V 1)).ofLp 1 = 0 := congr_arg (fun z ↦ z.ofLp 1) hs0
    rw [daaDir_def, hstep, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, coe_normalizeSphere]
      at hcoord1
    change (θ 0)⁻¹ * (normalizeVec u0 1 - (V 0 0 : EuclideanSpace ℝ (Fin 3)).ofLp 1) = 0
      at hcoord1
    rw [normalizeVec_apply] at hcoord1
    have hu0_1 : u0.ofLp 1 = -(1 : ℝ) / 15 := by
      simp only [u0, hV0_0, hh0, θ, e0, w1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num
    have hv0_1 : (V 0 0 : EuclideanSpace ℝ (Fin 3)).ofLp 1 = 0 := by simp [hV0_0, e0]
    change (θ 0)⁻¹ * (‖u0‖⁻¹ * u0.ofLp 1 - (V 0 0 : EuclideanSpace ℝ (Fin 3)).ofLp 1) = 0
      at hcoord1
    rw [hu0_1, hv0_1, sub_zero] at hcoord1
    exact mul_ne_zero (by norm_num [θ])
      (mul_ne_zero (inv_ne_zero (ne_of_gt hu0_pos)) (by norm_num)) hcoord1
  have hs_sq_pos : 0 < ‖daaDir θ 0 (V 0) (V 1)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs0_ne)
  change ¬ (⟪daaDir θ 0 (V 0) (V 1), daaDelayedField d mode asyn V 1 0 0⟫_ℝ ≤
    -‖daaDir θ 0 (V 0) (V 1)‖ ^ 2)
  rw [heq]
  change ¬ (-((1 + ‖u0‖) / 2) * ‖daaDir θ 0 (V 0) (V 1)‖ ^ 2 ≤
    -‖daaDir θ 0 (V 0) (V 1)‖ ^ 2)
  nlinarith

end CoordinateDescent

end Papers.arxiv_2104_00360
