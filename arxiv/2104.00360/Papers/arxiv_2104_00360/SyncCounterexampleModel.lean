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

public import Papers.arxiv_2104_00360.SyncAlgorithm

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style

/-!
# Counterexample Instance, Local Minimum, and PL Inequality for `Theorem 3.1`

Construction of the explicit `m = 4, n = 10, p = 5` path-tree decomposition (`decomp_ce`, `M_ce`,
`θ_ce`), the spurious critical point `V_star_ce` (`f = -17`), the strictly better point
`V_better_ce` (`f = -2163 / 125`), and the local Polyak–Łojasiewicz inequality on a ball around
`V_star_ce` via rational SOS certificates for
*Distributed synchronous and asynchronous algorithms for semi-definite programming with diagonal
constraints* (`arXiv:2104.00360v1`).

## Main declarations

- `Papers.arxiv_2104_00360.pairIdx`, `Papers.arxiv_2104_00360.evenFin`,
  `Papers.arxiv_2104_00360.oddFin`.
- `Papers.arxiv_2104_00360.A_ce`, `Papers.arxiv_2104_00360.M_ce`,
  `Papers.arxiv_2104_00360.decomp_ce`, `Papers.arxiv_2104_00360.θ_ce`.
- `Papers.arxiv_2104_00360.V_star_ce`, `Papers.arxiv_2104_00360.pairSum`,
  `Papers.arxiv_2104_00360.V_better_ce`.
- `Papers.arxiv_2104_00360.A_ce_submatrix_sos`,
  `Papers.arxiv_2104_00360.A_ce_submatrix_norm_sq`,
  `Papers.arxiv_2104_00360.bmObjective_M_ce_lower_of_ball`,
  `Papers.arxiv_2104_00360.pl_inequality_ball`.

## Source correspondence

- `bare_jrnl.tex`:
  counterexample construction refuting `Theorem 3.1` (`bare_jrnl.tex:820-822`).

## Formalization Notes

- Prepares the explicit counterexample refuting `Theorem 3.1` (`bare_jrnl.tex:820-822`),
  completed in `Papers.arxiv_2104_00360.SyncCounterexample`.
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2104_00360

section PathTreeCounterexample

/-- Pair index `k = j / 2` in `Fin 5` associated with coordinate `j : Fin 10`. -/
@[nolint defsWithUnderscore]
def pairIdx (j : Fin 10) : Fin 5 := ⟨j.val / 2, by omega⟩

theorem pairIdx_def (j : Fin 10) : pairIdx j = ⟨j.val / 2, by omega⟩ := by rfl

/-- Even coordinate `2 * k` in `Fin 10` for pair `k : Fin 5`. -/
@[nolint defsWithUnderscore]
def evenFin (k : Fin 5) : Fin 10 := ⟨2 * k.val, by omega⟩

/-- Odd coordinate `2 * k + 1` in `Fin 10` for pair `k : Fin 5`. -/
@[nolint defsWithUnderscore]
def oddFin (k : Fin 5) : Fin 10 := ⟨2 * k.val + 1, by omega⟩

@[simp]
theorem pairIdx_evenFin (k : Fin 5) : pairIdx (evenFin k) = k := by ext; simp [pairIdx, evenFin]

@[simp]
theorem pairIdx_oddFin (k : Fin 5) : pairIdx (oddFin k) = k := by
  ext; simp only [pairIdx, oddFin]; omega

private lemma sum_fin10_eq_sum_pairs {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ j : Fin 10, f j = ∑ k : Fin 5, (f (evenFin k) + f (oddFin k)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, evenFin, oddFin]; dsimp; abel

/-- Path matrix `A = (17 / 10) I_5 + P_5` on `Fin 5`. -/
@[nolint defsWithUnderscore]
noncomputable def A_ce : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun k l ↦
    if k = l then (17 / 10 : ℝ) else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1 else 0

theorem A_ce_def :
    A_ce = Matrix.of fun k l ↦ if k = l then (17 / 10 : ℝ)
      else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1 else 0 := by rfl

theorem A_ce_apply (k l : Fin 5) :
    A_ce k l = if k = l then (17 / 10 : ℝ)
      else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1 else 0 := by rfl

theorem A_ce_isSymm : A_ce.IsSymm := by
  ext k l; simp only [transpose_apply, A_ce_apply, eq_comm, or_comm]

theorem A_ce_nonneg (k l : Fin 5) : 0 ≤ A_ce k l := by
  simp only [A_ce_apply]; split_ifs <;> norm_num

private lemma A_ce_row_sum_le (k : Fin 5) : ∑ l : Fin 5, A_ce k l ≤ (37 / 10 : ℝ) := by
  fin_cases k <;> simp only [Fin.sum_univ_five, A_ce_apply] <;> norm_num

/-- Row-wise squared `ℓ²` bound for `A_ce`: `∑ l, (A_ce k l)^2 ≤ 9`. -/
theorem A_ce_row_sq_sum_le (k : Fin 5) : ∑ l : Fin 5, A_ce k l ^ 2 ≤ (9 : ℝ) := by
  fin_cases k <;> simp only [Fin.sum_univ_five, A_ce_apply] <;> norm_num

private lemma A_ce_offdiag_sq_sum_le (i : Fin 5) :
    ∑ k : Fin 5 with k ≠ i, A_ce k i ^ 2 ≤ (2 : ℝ) := by
  rw [Finset.sum_filter, Fin.sum_univ_five]; fin_cases i <;> simp only [A_ce_apply] <;> norm_num

/-- Global `10 × 10` matrix `M_ce = [[A, A], [A, A]] - (17/10) I_{10}` in paired ordering. -/
@[nolint defsWithUnderscore]
noncomputable def M_ce : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun j l ↦ if j = l then 0 else A_ce (pairIdx j) (pairIdx l)

theorem M_ce_def :
    M_ce = Matrix.of fun j l ↦ if j = l then 0 else A_ce (pairIdx j) (pairIdx l) := by rfl

theorem M_ce_apply (j l : Fin 10) :
    M_ce j l = if j = l then 0 else A_ce (pairIdx j) (pairIdx l) := by rfl

theorem M_ce_apply_eq_sub (j l : Fin 10) :
    M_ce j l = A_ce (pairIdx j) (pairIdx l) - if j = l then (17 / 10 : ℝ) else 0 := by
  by_cases h : j = l
  · subst h; simp [M_ce_apply, A_ce_apply]
  · simp [M_ce_apply, h]

theorem M_ce_isSymm : M_ce.IsSymm := by
  ext j l; simp only [transpose_apply, M_ce_apply]
  by_cases h : l = j
  · subst h; simp
  · simp [h, Ne.symm h, A_ce_isSymm.apply]

theorem M_ce_nonneg (j l : Fin 10) : 0 ≤ M_ce j l := by
  rw [M_ce_apply]; split_ifs; exacts [le_rfl, A_ce_nonneg _ _]

theorem M_ce_diag_zero (j : Fin 10) : M_ce j j = 0 := by simp [M_ce_apply]

/-- Equality between the off-diagonal `ℓ¹` row sum and total row sum of `M_ce`. -/
theorem sum_abs_M_ce_ne_eq (j : Fin 10) :
    ∑ l : Fin 10 with l ≠ j, |M_ce j l| = ∑ l : Fin 10, M_ce j l := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlj : l = j <;> simp [hlj, M_ce_diag_zero, abs_of_nonneg (M_ce_nonneg j l)]

theorem M_ce_row_sum_le (j : Fin 10) : ∑ l : Fin 10 with l ≠ j, |M_ce j l| ≤ (57 / 10 : ℝ) := by
  rw [sum_abs_M_ce_ne_eq, sum_fin10_eq_sum_pairs, Fin.sum_univ_five]
  fin_cases j <;> simp only [evenFin, oddFin, M_ce_apply, pairIdx, A_ce_apply] <;> norm_num

theorem M_ce_row_sum_ge (j : Fin 10) : (37 / 10 : ℝ) ≤ ∑ l : Fin 10 with l ≠ j, |M_ce j l| := by
  rw [sum_abs_M_ce_ne_eq, sum_fin10_eq_sum_pairs, Fin.sum_univ_five]
  fin_cases j <;> simp only [evenFin, oddFin, M_ce_apply, pairIdx, A_ce_apply] <;> norm_num

private def G_ce : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private def J_ce : Fin 4 → Finset (Fin 10) :=
  ![{6, 7, 8, 9}, {4, 5, 6, 7}, {2, 3, 4, 5}, {0, 1, 2, 3}]

private def owner_ce (j : Fin 10) : Fin 4 :=
  if 6 ≤ j.val then 0 else if 4 ≤ j.val then 1 else if 2 ≤ j.val then 2 else 3

private noncomputable def Mbar_ce (i : Fin 4) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun j l ↦ if max (owner_ce j) (owner_ce l) = i then M_ce j l else 0

private lemma G_ce_connected : G_ce.Connected := by
  have h01 : G_ce.Reachable 0 1 := SimpleGraph.Adj.reachable (Or.inl rfl)
  have h12 : G_ce.Reachable 1 2 := SimpleGraph.Adj.reachable (Or.inl rfl)
  have h0 : ∀ i : Fin 4, G_ce.Reachable 0 i := fun i ↦ by
    fin_cases i; exacts [.refl 0, h01, h01.trans h12,
      (h01.trans h12).trans (SimpleGraph.Adj.reachable (Or.inl rfl))]
  exact ⟨fun i j ↦ (h0 i).symm.trans (h0 j)⟩

private lemma mem_J_ce_iff (i : Fin 4) (j : Fin 10) :
    j ∈ J_ce i ↔ (i = 0 ∧ 6 ≤ j.val) ∨ (i = 1 ∧ 4 ≤ j.val ∧ j.val ≤ 7) ∨
      (i = 2 ∧ 2 ≤ j.val ∧ j.val ≤ 5) ∨ (i = 3 ∧ j.val ≤ 3) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma mem_J_ce_of_max_owner {i : Fin 4} {j l : Fin 10}
    (hmax : max (owner_ce j) (owner_ce l) = i) (hM : M_ce j l ≠ 0) :
    j ∈ J_ce i ∧ l ∈ J_ce i := by
  have hpair : j.val / 2 = l.val / 2 ∨ j.val / 2 + 1 = l.val / 2 ∨
      l.val / 2 + 1 = j.val / 2 := by
    by_contra hnot; apply hM; simp only [M_ce_apply, A_ce_apply, pairIdx]
    split_ifs with h1 h2 h3
    exacts [rfl, False.elim (hnot (Or.inl (congrArg Fin.val h2))),
      False.elim (hnot (Or.inr h3)), rfl]
  have hval : (max (owner_ce j) (owner_ce l)).val = max (owner_ce j).val (owner_ce l).val := by
    rcases le_total (owner_ce j) (owner_ce l) with h | h <;>
      simp only [max_eq_right, max_eq_left, h, Fin.le_def.mp h]
  have ho : ∀ a : Fin 10, (owner_ce a).val = if 6 ≤ a.val then 0
      else if 4 ≤ a.val then 1 else if 2 ≤ a.val then 2 else 3 := fun _ ↦ by
    dsimp only [owner_ce]; split_ifs <;> rfl
  have hiv := (congrArg Fin.val hmax).symm.trans hval
  rw [ho j, ho l] at hiv; rw [mem_J_ce_iff, mem_J_ce_iff]
  fin_cases i <;> simp only [Fin.ext_iff] <;> norm_num at * <;> split_ifs at hiv <;> omega

/-- Concrete 4-agent path-tree decomposition over `n = 10` variables. -/
@[nolint defsWithUnderscore]
noncomputable def decomp_ce : AgentDecomposition 4 10 where
  G := G_ce
  J := J_ce
  Mbar := Mbar_ce
  hm_lt_n := by decide
  G_connected := G_ce_connected
  overlap_adj := fun i j hij hne ↦ by
    obtain ⟨x, hx⟩ := hne; rw [Finset.mem_inter] at hx
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact Or.inl rfl | exact Or.inr rfl |
        (exfalso; revert x hx; decide)
  Mbar_symm := fun i ↦ by
    ext j l; simp only [Mbar_ce, transpose_apply, of_apply]; rw [max_comm, M_ce_isSymm.apply j l]
  Mbar_support := fun i j l hjl ↦ by
    simp only [Mbar_ce, of_apply]; split_ifs with hmax
    · by_contra hM; obtain ⟨hj, hl⟩ := mem_J_ce_of_max_owner hmax hM
      exact hjl.elim (fun h ↦ h hj) (fun h ↦ h hl)
    · rfl
  cover := fun j ↦ ⟨owner_ce j, by fin_cases j <;> decide⟩

theorem decomp_ce_globalMatrix : decomp_ce.globalMatrix = M_ce := by
  ext j l; rw [AgentDecomposition.globalMatrix_apply]
  change ∑ i : Fin 4, (if max (owner_ce j) (owner_ce l) = i then M_ce j l else 0) = M_ce j l
  simp_rw [eq_comm (a := max (owner_ce j) (owner_ce l))]; rw [Finset.sum_ite_eq']; simp

theorem decomp_ce_Mbar_diag (i : Fin 4) (j : Fin 10) : decomp_ce.Mbar i j j = 0 := by
  change (if max (owner_ce j) (owner_ce j) = i then M_ce j j else 0) = 0; simp [M_ce_diag_zero]

theorem decomp_ce_assumptionPro : AssumptionPro decomp_ce 5 where
  M_nonneg := fun j l ↦ by rw [decomp_ce_globalMatrix]; exact M_ce_nonneg j l
  M_diag_zero := fun j ↦ by rw [decomp_ce_globalMatrix]; exact M_ce_diag_zero j
  p_gt_sqrt := by rw [Real.sqrt_lt' (by positivity)]; norm_num

private lemma decomp_ce_J : decomp_ce.J = J_ce := rfl

private lemma decomp_ce_parentSet_eq (i : Fin 4) :
    decomp_ce.parentSet i = match i with | 0 => ∅ | 1 => {0} | 2 => {1} | 3 => {2} := by
  ext k; rw [AgentDecomposition.mem_parentSet_iff, decomp_ce_J]
  fin_cases i <;> fin_cases k <;> decide

private lemma decomp_ce_ch_eq (i : Fin 4) :
    decomp_ce.ch i = match i with | 0 => {1} | 1 => {2} | 2 => {3} | 3 => ∅ := by
  ext r; rw [AgentDecomposition.mem_ch_iff, decomp_ce_J]; fin_cases i <;> fin_cases r <;> decide

private lemma decomp_ce_S_par_eq (i : Fin 4) :
    decomp_ce.S_par i = match i with | 0 => ∅ | 1 => {6, 7} | 2 => {4, 5} | 3 => {2, 3} := by
  ext j; rw [AgentDecomposition.mem_S_par_iff, decomp_ce_parentSet_eq, decomp_ce_J]
  fin_cases i <;> fin_cases j <;> decide

private lemma decomp_ce_R_par_eq (i : Fin 4) :
    decomp_ce.R_par i =
      match i with | 0 => {6, 7, 8, 9} | 1 => {4, 5} | 2 => {2, 3} | 3 => {0, 1} := by
  ext j; rw [AgentDecomposition.mem_R_par_iff, decomp_ce_S_par_eq, decomp_ce_J]
  fin_cases i <;> fin_cases j <;> decide

theorem decomp_ce_uniqueParent : UniqueParentTree decomp_ce := by
  rw [uniqueParentTree_def]; intro i; rw [decomp_ce_parentSet_eq]; fin_cases i <;> decide

theorem decomp_ce_twoShare : TwoShare decomp_ce :=
  twoShare_of_uniqueParent decomp_ce_uniqueParent

theorem decomp_ce_srIndice : SRIndice decomp_ce := by
  rw [srIndice_def]; intro i; refine ⟨fun r hr j hj l hl ↦ ?_, fun l hl q hq ↦ ?_⟩
  · rw [decomp_ce_ch_eq] at hr; rw [decomp_ce_R_par_eq] at hj hl
    fin_cases i <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hr
    all_goals (subst hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hj hl; omega)
  · rw [decomp_ce_R_par_eq] at hl; rw [decomp_ce_S_par_eq] at hq
    fin_cases i <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hl hq <;> omega

/-- Explicit valid synchronous step size `θ_j = 1 / 6` for `decomp_ce`. -/
@[nolint defsWithUnderscore]
noncomputable def θ_ce : Fin 10 → ℝ := fun _ ↦ (1 / 6 : ℝ)

@[simp]
theorem θ_ce_apply (j : Fin 10) : θ_ce j = (1 / 6 : ℝ) := by rfl

theorem validSyncStepSize_theta_ce : ValidSyncStepSize decomp_ce θ_ce := by
  rw [validSyncStepSize_def]; intro i j _; refine ⟨by norm_num, ?_⟩
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun s ↦ ∑ l : Fin 10, |decomp_ce.Mbar s j l|)
    (Finset.subset_univ (insert i (decomp_ce.ch i)))
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have heq : (∑ s : Fin 4, ∑ l : Fin 10, |decomp_ce.Mbar s j l|) = ∑ l : Fin 10, M_ce j l := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnn : ∀ s : Fin 4, 0 ≤ decomp_ce.Mbar s j l := fun s ↦ by
      change 0 ≤ if max (owner_ce j) (owner_ce l) = s then M_ce j l else 0
      split_ifs; exacts [M_ce_nonneg j l, le_rfl]
    simp_rw [fun s ↦ abs_of_nonneg (hnn s), ← AgentDecomposition.globalMatrix_apply,
      decomp_ce_globalMatrix]
  nlinarith only [hsub, heq, sum_abs_M_ce_ne_eq j, M_ce_row_sum_le j, θ_ce_apply j]

theorem validSyncStepSize_decomp_ce_lt_third {θ : Fin 10 → ℝ}
    (hθ : ValidSyncStepSize decomp_ce θ) (j : Fin 10) : 0 < θ j ∧ θ j < (1 / 3 : ℝ) := by
  obtain ⟨hpos, hlt⟩ := validSyncStepSize_globalRow_lt_one' hθ j
  rw [decomp_ce_globalMatrix] at hlt
  exact ⟨hpos, by linarith only [hlt, mul_le_mul_of_nonneg_left (M_ce_row_sum_ge j) hpos.le]⟩

end PathTreeCounterexample

section SpuriousLocalMinAndBetterConfig

/-- Standard basis vector `e_k ∈ ℝ^5`. -/
@[nolint defsWithUnderscore]
noncomputable def eVec (k : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm (Pi.single k 1)

theorem eVec_def (k : Fin 5) :
    eVec k = (WithLp.equiv 2 (Fin 5 → ℝ)).symm (Pi.single k 1) := by rfl

@[simp]
theorem eVec_apply (k r : Fin 5) : eVec k r = if r = k then 1 else 0 := by simp [eVec_def]

theorem norm_eVec (k : Fin 5) : ‖eVec k‖ = 1 := by
  have hsq : ‖eVec k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith only [hsq, norm_nonneg (eVec k)]

@[simp]
theorem inner_eVec_right (x : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) : ⟪x, eVec k⟫_ℝ = x k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [eVec_apply]

@[simp]
theorem inner_eVec_left (k : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) : ⟪eVec k, x⟫_ℝ = x k := by
  rw [real_inner_comm, inner_eVec_right]

/-- Spurious local minimum `V_star_ce : SphereConfig 5 10` (`v_{2k} = e_k, v_{2k+1} = -e_k`). -/
@[nolint defsWithUnderscore]
noncomputable def V_star_ce : SphereConfig 5 10 := fun j ↦
  if j.val % 2 = 0 then ⟨eVec (pairIdx j), by rw [Metric.mem_sphere, dist_zero_right, norm_eVec]⟩
  else ⟨-eVec (pairIdx j), by rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_eVec]⟩

theorem V_star_ce_even (k : Fin 5) :
    (V_star_ce (evenFin k) : EuclideanSpace ℝ (Fin 5)) = eVec k := by
  have h : (evenFin k).val % 2 = 0 := by simp [evenFin]
  simp [V_star_ce, h]

theorem V_star_ce_odd (k : Fin 5) :
    (V_star_ce (oddFin k) : EuclideanSpace ℝ (Fin 5)) = -eVec k := by
  have h : (oddFin k).val % 2 ≠ 0 := by simp [oddFin]
  simp [V_star_ce, h]

/-- Pair sum `s_k(V) = v_{2k} + v_{2k+1}` for `V : SphereConfig 5 10`. -/
@[nolint defsWithUnderscore]
def pairSum (V : SphereConfig 5 10) (k : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  (V (evenFin k) : EuclideanSpace ℝ (Fin 5)) + (V (oddFin k) : EuclideanSpace ℝ (Fin 5))

theorem pairSum_def (V : SphereConfig 5 10) (k : Fin 5) :
    pairSum V k = (V (evenFin k) : EuclideanSpace ℝ (Fin 5)) +
      (V (oddFin k) : EuclideanSpace ℝ (Fin 5)) := by rfl

@[simp]
theorem pairSum_V_star_ce (k : Fin 5) : pairSum V_star_ce k = 0 := by
  rw [pairSum_def, V_star_ce_even, V_star_ce_odd, add_neg_cancel]

/-- Exact quadratic identity `bmObjective M_ce V + 17 = ∑_{k,l} A_{k,l} ⟪s_k, s_l⟫`. -/
theorem bmObjective_M_ce_add_17 (V : SphereConfig 5 10) :
    bmObjective M_ce (configVecs V) + 17 =
      ∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * ⟪pairSum V k, pairSum V l⟫_ℝ := by
  rw [bmObjective_def]
  have hdiag : (∑ j : Fin 10, ∑ l : Fin 10,
      (if j = l then (17 / 10 : ℝ) else 0) * ⟪configVecs V j, configVecs V l⟫_ℝ) = 17 := by
    have h1 : ∀ j : Fin 10, ∑ l : Fin 10,
        (if j = l then (17 / 10 : ℝ) else 0) * ⟪configVecs V j, configVecs V l⟫_ℝ = 17 / 10 :=
      fun j ↦ by simp [ite_mul, configVecs_apply]
    simp_rw [h1]; norm_num
  have hsplit : ∑ j : Fin 10, ∑ l : Fin 10, M_ce j l * ⟪configVecs V j, configVecs V l⟫_ℝ =
      (∑ j : Fin 10, ∑ l : Fin 10,
        A_ce (pairIdx j) (pairIdx l) * ⟪configVecs V j, configVecs V l⟫_ℝ) - 17 := by
    simp_rw [fun j l ↦ show M_ce j l * ⟪configVecs V j, configVecs V l⟫_ℝ =
        A_ce (pairIdx j) (pairIdx l) * ⟪configVecs V j, configVecs V l⟫_ℝ -
        (if j = l then (17 / 10 : ℝ) else 0) * ⟪configVecs V j, configVecs V l⟫_ℝ by
      rw [M_ce_apply_eq_sub, sub_mul], Finset.sum_sub_distrib, hdiag]
  rw [hsplit, sub_add_cancel, sum_fin10_eq_sum_pairs]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hin (j : Fin 10) : (∑ l : Fin 10, A_ce (pairIdx j) (pairIdx l) *
      ⟪configVecs V j, configVecs V l⟫_ℝ) =
      ∑ l : Fin 5, A_ce (pairIdx j) l * ⟪configVecs V j, pairSum V l⟫_ℝ := by
    rw [sum_fin10_eq_sum_pairs]; exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [pairIdx_evenFin, pairIdx_oddFin, pairSum_def, configVecs_apply, inner_add_right]
      ring
  rw [hin (evenFin k), hin (oddFin k), pairIdx_evenFin, pairIdx_oddFin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp only [pairSum_def, configVecs_apply, inner_add_left]; ring

theorem bmObjective_M_ce_add_17_le (V : SphereConfig 5 10) :
    bmObjective M_ce (configVecs V) + 17 ≤ (37 / 10 : ℝ) * ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 := by
  rw [bmObjective_M_ce_add_17]
  calc _ ≤ ∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * ((‖pairSum V k‖ ^ 2 + ‖pairSum V l‖ ^ 2) / 2) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (by
          nlinarith only [real_inner_le_norm (pairSum V k) (pairSum V l),
            sq_nonneg (‖pairSum V k‖ - ‖pairSum V l‖)]) (A_ce_nonneg k l)
    _ = ∑ k : Fin 5, (∑ l : Fin 5, A_ce k l) * ‖pairSum V k‖ ^ 2 := by
        simp_rw [fun k l ↦ show A_ce k l * ((‖pairSum V k‖ ^ 2 + ‖pairSum V l‖ ^ 2) / 2) =
            A_ce k l * (‖pairSum V k‖ ^ 2 / 2) + A_ce l k * (‖pairSum V l‖ ^ 2 / 2) by
          rw [A_ce_isSymm.apply k l]; ring, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun k l ↦ A_ce l k * (‖pairSum V l‖ ^ 2 / 2)),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul]; ring
    _ ≤ (37 / 10 : ℝ) * ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (A_ce_row_sum_le k) (sq_nonneg _)

theorem bmObjective_V_star_ce : bmObjective M_ce (configVecs V_star_ce) = (-17 : ℝ) := by
  have h := bmObjective_M_ce_add_17 V_star_ce
  simp only [pairSum_V_star_ce, inner_zero_left, mul_zero, Finset.sum_const_zero] at h
  linarith only [h]

/-- Invariance of tangent projection under subtracting a scalar multiple of the base sphere vector.
-/
theorem tangentProj_sub_smul {p : ℕ} (v : SphereVec p)
    (u : EuclideanSpace ℝ (Fin p)) (c : ℝ) :
    tangentProj (v : EuclideanSpace ℝ (Fin p)) (u - c • (v : EuclideanSpace ℝ (Fin p))) =
      tangentProj (v : EuclideanSpace ℝ (Fin p)) u := by
  simp only [tangentProj_def, inner_sub_right, inner_smul_right, real_inner_self_sphereVec, mul_one]
  rw [sub_smul]; abel

theorem gradVec_M_ce_eq (V : SphereConfig 5 10) (j : Fin 10) :
    gradVec M_ce (configVecs V) j = (∑ m : Fin 5, A_ce (pairIdx j) m • pairSum V m) -
      (17 / 10 : ℝ) • (V j : EuclideanSpace ℝ (Fin 5)) := by
  rw [gradVec_apply]
  have hdiag : ∑ l : Fin 10, (if j = l then (17 / 10 : ℝ) else 0) • configVecs V l =
      (17 / 10 : ℝ) • (V j : EuclideanSpace ℝ (Fin 5)) := by simp [ite_smul, configVecs_apply]
  have h1 : ∑ l : Fin 10, M_ce j l • configVecs V l =
      (∑ l : Fin 10, A_ce (pairIdx j) (pairIdx l) • configVecs V l) -
        (17 / 10 : ℝ) • (V j : EuclideanSpace ℝ (Fin 5)) := by
    simp_rw [fun l ↦ show M_ce j l • configVecs V l = A_ce (pairIdx j) (pairIdx l) •
        configVecs V l - (if j = l then (17 / 10 : ℝ) else 0) • configVecs V l by
      rw [M_ce_apply_eq_sub, sub_smul], Finset.sum_sub_distrib, hdiag]
  rw [h1, sum_fin10_eq_sum_pairs]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp only [pairIdx_evenFin, pairIdx_oddFin, pairSum_def, configVecs_apply, smul_add]

theorem riemannianGrad_M_ce_eq (V : SphereConfig 5 10) (j : Fin 10) :
    riemannianGrad M_ce V j = (2 : ℝ) • tangentProj (V j : EuclideanSpace ℝ (Fin 5))
      (∑ m : Fin 5, A_ce (pairIdx j) m • pairSum V m) := by
  rw [riemannianGrad_def, gradVec_M_ce_eq, tangentProj_sub_smul]

theorem isCriticalPoint_V_star_ce : IsCriticalPoint M_ce V_star_ce := by
  rw [isCriticalPoint_def]; intro j; rw [riemannianGrad_M_ce_eq]; simp [pairSum_V_star_ce]

private noncomputable def w_better : Fin 5 → ℝ := ![(3 / 5 : ℝ), -1, 1, -1, (3 / 5 : ℝ)]
private noncomputable def y_better : Fin 5 → ℝ := ![(4 / 5 : ℝ), 0, 0, 0, (4 / 5 : ℝ)]

private noncomputable def v_better (j : Fin 10) : EuclideanSpace ℝ (Fin 5) :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![w_better (pairIdx j),
    if j.val % 2 = 0 then y_better (pairIdx j) else -y_better (pairIdx j), 0, 0, 0]

private lemma norm_v_better (j : Fin 10) : ‖v_better j‖ = 1 := by
  have hsq : ‖v_better j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hwy : w_better (pairIdx j) ^ 2 + y_better (pairIdx j) ^ 2 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k : Fin 5, pairIdx j = k := ⟨pairIdx j, rfl⟩
      rw [hk]; fin_cases k <;> norm_num [w_better, y_better]
    simp only [v_better, Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
    change w_better (pairIdx j) ^ 2 + (if j.val % 2 = 0 then y_better (pairIdx j) else
      -y_better (pairIdx j)) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    split_ifs <;> linarith only [hwy]
  nlinarith only [hsq, norm_nonneg (v_better j)]

/-- Better feasible point `V_better_ce : SphereConfig 5 10` with objective `-2163 / 125 < -17`. -/
@[nolint defsWithUnderscore]
noncomputable def V_better_ce : SphereConfig 5 10 :=
  fun j ↦ ⟨v_better j, by rw [Metric.mem_sphere, dist_zero_right, norm_v_better j]⟩

theorem bmObjective_V_better_ce :
    bmObjective M_ce (configVecs V_better_ce) = (-2163 / 125 : ℝ) := by
  have hid := bmObjective_M_ce_add_17 V_better_ce
  have hpair (k : Fin 5) : pairSum V_better_ce k = (2 * w_better k) • eVec 0 := by
    ext r; rw [pairSum_def]
    change v_better (evenFin k) r + v_better (oddFin k) r = (2 * w_better k) * eVec 0 r
    have hev : (evenFin k).val % 2 = 0 := by simp [evenFin]
    have hod : (oddFin k).val % 2 ≠ 0 := by simp [oddFin]
    fin_cases r <;> simp [v_better, hev, hod, pairIdx_evenFin, pairIdx_oddFin, eVec_apply, two_mul]
  have hsum : ∑ k : Fin 5, ∑ l : Fin 5,
      A_ce k l * ⟪pairSum V_better_ce k, pairSum V_better_ce l⟫_ℝ = (-38 / 125 : ℝ) := by
    have hin (k l : Fin 5) : ⟪pairSum V_better_ce k, pairSum V_better_ce l⟫_ℝ =
        4 * w_better k * w_better l := by
      rw [hpair k, hpair l, inner_smul_left, inner_smul_right, inner_eVec_right, eVec_apply]
      norm_num; ring
    simp_rw [hin, Fin.sum_univ_five, A_ce_apply, w_better]; norm_num
  linarith only [hid, hsum]

theorem bmObjective_V_better_ce_lt :
    bmObjective M_ce (configVecs V_better_ce) < bmObjective M_ce (configVecs V_star_ce) := by
  rw [bmObjective_V_better_ce, bmObjective_V_star_ce]; norm_num

end SpuriousLocalMinAndBetterConfig

section SOSAndPLInequality

/-- Exact rational SOS certificates establishing `A_{-i} ⪰ (3 / 40) I_4` for all `i : Fin 5`. -/
theorem A_ce_submatrix_sos (i : Fin 5) (x : Fin 5 → ℝ) (hx : x i = 0) :
    (3 / 40 : ℝ) * ∑ k : Fin 5, x k ^ 2 ≤
      ∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * x k * x l := by
  have hquad : (∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * x k * x l) -
      (3 / 40 : ℝ) * ∑ k : Fin 5, x k ^ 2 = (13 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
      x 3 ^ 2 + x 4 ^ 2) + 2 * x 0 * x 1 + 2 * x 1 * x 2 + 2 * x 2 * x 3 + 2 * x 3 * x 4 := by
    simp only [Fin.sum_univ_five, A_ce_apply]; norm_num; ring
  rw [← sub_nonneg, hquad]; fin_cases i <;> dsimp at hx <;> rw [hx]
  · rw [show (13 / 8 : ℝ) * (0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) + 2 * 0 * x 1 +
        2 * x 1 * x 2 + 2 * x 2 * x 3 + 2 * x 3 * x 4 = (13 / 8 : ℝ) * (x 1 + 8 / 13 * x 2) ^ 2 +
        105 / 104 * (x 2 + 104 / 105 * x 3) ^ 2 + 533 / 840 * (x 3 + 840 / 533 * x 4) ^ 2 +
        209 / 4264 * x 4 ^ 2 by ring]; positivity
  · rw [show (13 / 8 : ℝ) * (x 0 ^ 2 + 0 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) + 2 * x 0 * 0 +
        2 * 0 * x 2 + 2 * x 2 * x 3 + 2 * x 3 * x 4 = (13 / 8 : ℝ) * x 0 ^ 2 +
        1 / 20 * (5 * x 2 + 4 * x 3) ^ 2 + 1 / 20 * (5 * x 4 + 4 * x 3) ^ 2 +
        3 / 8 * x 2 ^ 2 + 1 / 40 * x 3 ^ 2 + 3 / 8 * x 4 ^ 2 by ring]; positivity
  · rw [show (13 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + 0 ^ 2 + x 3 ^ 2 + x 4 ^ 2) + 2 * x 0 * x 1 +
        2 * x 1 * 0 + 2 * 0 * x 3 + 2 * x 3 * x 4 = (x 0 + x 1) ^ 2 + 5 / 8 * x 0 ^ 2 +
        5 / 8 * x 1 ^ 2 + (x 3 + x 4) ^ 2 + 5 / 8 * x 3 ^ 2 + 5 / 8 * x 4 ^ 2 by ring]; positivity
  · rw [show (13 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 0 ^ 2 + x 4 ^ 2) + 2 * x 0 * x 1 +
        2 * x 1 * x 2 + 2 * x 2 * 0 + 2 * 0 * x 4 = 1 / 20 * (5 * x 0 + 4 * x 1) ^ 2 +
        1 / 20 * (5 * x 2 + 4 * x 1) ^ 2 + 3 / 8 * x 0 ^ 2 + 1 / 40 * x 1 ^ 2 +
        3 / 8 * x 2 ^ 2 + 13 / 8 * x 4 ^ 2 by ring]; positivity
  · rw [show (13 / 8 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 0 ^ 2) + 2 * x 0 * x 1 +
        2 * x 1 * x 2 + 2 * x 2 * x 3 + 2 * x 3 * 0 = (13 / 8 : ℝ) * (x 0 + 8 / 13 * x 1) ^ 2 +
        105 / 104 * (x 1 + 104 / 105 * x 2) ^ 2 + 533 / 840 * (x 2 + 840 / 533 * x 3) ^ 2 +
        209 / 4264 * x 3 ^ 2 by ring]; positivity

theorem A_ce_submatrix_norm_sq (i : Fin 5) (x : Fin 5 → ℝ) (hx : x i = 0) :
    (9 / 1600 : ℝ) * ∑ k : Fin 5, x k ^ 2 ≤
      ∑ k : Fin 5 with k ≠ i, (∑ m : Fin 5, A_ce k m * x m) ^ 2 := by
  have hsos := A_ce_submatrix_sos i x hx
  have hre : ∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * x k * x l =
      ∑ k : Fin 5 with k ≠ i, x k * ∑ m : Fin 5, A_ce k m * x m := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [hx]
    · simp only [hki, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hre] at hsos
  by_cases hzero : ∑ k : Fin 5, x k ^ 2 = 0
  · rw [hzero, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hpos : 0 < ∑ k : Fin 5, x k ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hzero)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (· ≠ i)) x
      (fun k ↦ ∑ m : Fin 5, A_ce k m * x m)
    have hrhs : (∑ k : Fin 5 with k ≠ i, x k ^ 2) ≤ ∑ k : Fin 5, x k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hprod := hcs.trans (mul_le_mul_of_nonneg_right hrhs
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    nlinarith only [(by nlinarith only [hsos, hpos] : (9 / 1600 : ℝ) * (∑ k : Fin 5, x k ^ 2) ^ 2 ≤
      (∑ k : Fin 5 with k ≠ i, x k * ∑ m : Fin 5, A_ce k m * x m) ^ 2).trans hprod, hpos]

theorem pairSum_diag_coord_le {V : SphereConfig 5 10} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hV : ∀ j : Fin 10, ‖(V j : EuclideanSpace ℝ (Fin 5)) -
      (V_star_ce j : EuclideanSpace ℝ (Fin 5))‖ ≤ δ) (i : Fin 5) :
    |pairSum V i i| ≤ δ * ‖pairSum V i‖ := by
  let x := (V (evenFin i) : EuclideanSpace ℝ (Fin 5)) - eVec i
  let y := (V (oddFin i) : EuclideanSpace ℝ (Fin 5)) + eVec i
  have hx_norm : ‖x‖ ≤ δ := by simpa [x, V_star_ce_even] using hV (evenFin i)
  have hy_norm : ‖y‖ ≤ δ := by simpa [y, V_star_ce_odd, sub_neg_eq_add] using hV (oddFin i)
  have hx_inner : ⟪eVec i, x⟫_ℝ = -(‖x‖ ^ 2 / 2) := by
    have h1 : ‖eVec i + x‖ ^ 2 = 1 := by
      rw [show eVec i + x = (V (evenFin i) : EuclideanSpace ℝ (Fin 5)) by simp [x],
        norm_coe_sphereVec, one_pow]
    rw [norm_add_sq_real, norm_eVec] at h1; linarith only [h1]
  have hy_inner : ⟪eVec i, y⟫_ℝ = ‖y‖ ^ 2 / 2 := by
    have h1 : ‖y - eVec i‖ ^ 2 = 1 := by
      rw [show y - eVec i = (V (oddFin i) : EuclideanSpace ℝ (Fin 5)) by simp [y],
        norm_coe_sphereVec, one_pow]
    rw [norm_sub_sq_real, norm_eVec, real_inner_comm] at h1; linarith only [h1]
  have hxy : x + y = pairSum V i := by simp only [x, y, pairSum_def]; abel
  have hcoord : pairSum V i i = (‖y‖ ^ 2 - ‖x‖ ^ 2) / 2 := by
    rw [← inner_eVec_left i (pairSum V i), ← hxy, inner_add_right, hx_inner, hy_inner]; ring
  have hdiff : |‖y‖ - ‖x‖| ≤ ‖pairSum V i‖ := by
    have h := abs_norm_sub_norm_le (-x) y
    rwa [norm_neg, show -x - y = -(x + y) by abel, norm_neg, hxy, abs_sub_comm] at h
  rw [hcoord, abs_div, show |(2 : ℝ)| = 2 by norm_num,
    show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
  linarith only [mul_le_mul hdiff (by linarith only [hx_norm, hy_norm] : ‖y‖ + ‖x‖ ≤ 2 * δ)
    (add_nonneg (norm_nonneg y) (norm_nonneg x)) (norm_nonneg _)]

private lemma sum_split_coord (f : Fin 5 → ℝ) (i : Fin 5) :
    ∑ k : Fin 5, f k ^ 2 = (∑ k : Fin 5, (if k = i then 0 else f k) ^ 2) + f i ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_comm]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]

private lemma weighted_sq_sum_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {B : ℝ} (hB : ∑ i ∈ s, w i ≤ B) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ B * ∑ i ∈ s, w i * a i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * a i)
  rw [show ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ s, w i * a i from
      Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)],
    show ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i from
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi),
    show ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * a i ^ 2 from
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hB
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)))

private lemma sum_coord_sq_eq_sum_norm_sq (V : SphereConfig 5 10) :
    ∑ i : Fin 5, ∑ k : Fin 5, pairSum V k i ^ 2 = ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

private lemma sum_diag_pairSum_sq_le {V : SphereConfig 5 10}
    (hV : ∀ j : Fin 10, ‖(V j : EuclideanSpace ℝ (Fin 5)) -
      (V_star_ce j : EuclideanSpace ℝ (Fin 5))‖ ≤ (1 / 1000 : ℝ)) :
    ∑ i : Fin 5, pairSum V i i ^ 2 ≤ (1 / 1000000 : ℝ) * ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (pairSum_diag_coord_le (by norm_num) hV i) 2
  rw [sq_abs] at hsq; linarith only [hsq]

theorem bmObjective_M_ce_lower_of_ball {V : SphereConfig 5 10}
    (hV : ∀ j : Fin 10, ‖(V j : EuclideanSpace ℝ (Fin 5)) -
      (V_star_ce j : EuclideanSpace ℝ (Fin 5))‖ ≤ (1 / 1000 : ℝ)) :
    (1 / 25 : ℝ) * ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 ≤ bmObjective M_ce (configVecs V) + 17 := by
  rw [bmObjective_M_ce_add_17]
  have hswap : (∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * ⟪pairSum V k, pairSum V l⟫_ℝ) =
      ∑ i : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * pairSum V k i * pairSum V l i := by
    simp_rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hswap]
  have hi_lb : ∀ i : Fin 5,
      (1 / 20 : ℝ) * (∑ k : Fin 5, pairSum V k i ^ 2) - 80 * pairSum V i i ^ 2 ≤
        ∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * pairSum V k i * pairSum V l i := fun i ↦ by
    let x : Fin 5 → ℝ := fun k ↦ if k = i then 0 else pairSum V k i
    have hsos := A_ce_submatrix_sos i x (ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl))
    have hpt : ∀ k l : Fin 5, A_ce k l * pairSum V k i * pairSum V l i = A_ce k l * x k * x l +
        (if k = i then (if l = i then (17 / 10 : ℝ) * pairSum V i i ^ 2 else 0) else 0) +
        (if k = i then (if l ≠ i then A_ce i l * pairSum V i i * x l else 0) else 0) +
        (if l = i then (if k ≠ i then A_ce i k * pairSum V i i * x k else 0) else 0) := by
      intro k l; by_cases hk : k = i <;> by_cases hl : l = i
      · rw [hk, hl]; simp [x, A_ce_apply]; ring
      · rw [hk]; simp [x, hl]
      · rw [hl]; simp [x, hk, A_ce_isSymm.apply k i]; ring
      · simp [x, hk, hl]
    have hsplit : (∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * pairSum V k i * pairSum V l i) =
        (∑ k : Fin 5, ∑ l : Fin 5, A_ce k l * x k * x l) + (17 / 10 : ℝ) * pairSum V i i ^ 2 +
        2 * ∑ l : Fin 5 with l ≠ i, A_ce i l * pairSum V i i * x l := by
      have hi1 (g : Fin 5 → ℝ) :
          (∑ k : Fin 5, ∑ l : Fin 5, if k = i then g l else 0) = ∑ l : Fin 5, g l := by
        rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hpt, Finset.sum_add_distrib, hi1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_filter]; ring
    have hcross : -(2 * ∑ l : Fin 5 with l ≠ i, A_ce i l * pairSum V i i * x l) ≤
        (1 / 40 : ℝ) * (∑ l : Fin 5 with l ≠ i, x l ^ 2) + 80 * pairSum V i i ^ 2 := by
      calc -(2 * ∑ l : Fin 5 with l ≠ i, A_ce i l * pairSum V i i * x l)
          = ∑ l : Fin 5 with l ≠ i, -(2 * (A_ce i l * pairSum V i i * x l)) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ ≤ ∑ l : Fin 5 with l ≠ i,
              ((1 / 40 : ℝ) * x l ^ 2 + 40 * A_ce l i ^ 2 * pairSum V i i ^ 2) :=
            Finset.sum_le_sum fun l _ ↦ by
              rw [A_ce_isSymm.apply l i]
              nlinarith only [sq_nonneg (x l + 40 * A_ce l i * pairSum V i i)]
        _ = (1 / 40 : ℝ) * (∑ l : Fin 5 with l ≠ i, x l ^ 2) +
              40 * (∑ l : Fin 5 with l ≠ i, A_ce l i ^ 2) * pairSum V i i ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := by nlinarith only [A_ce_offdiag_sq_sum_le i, sq_nonneg (pairSum V i i)]
    have hx_sum : ∑ k : Fin 5, x k ^ 2 = ∑ k : Fin 5 with k ≠ i, x k ^ 2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hki : k = i <;> simp [hki, x]
    have hx_eq : ∑ k : Fin 5, x k ^ 2 =
        ∑ k : Fin 5, (if k = i then 0 else pairSum V k i) ^ 2 := rfl
    linarith only [hsos, hsplit, hcross, hx_sum,
      sum_split_coord (fun k ↦ pairSum V k i) i, hx_eq, sq_nonneg (pairSum V i i)]
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_lb i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_coord_sq_eq_sum_norm_sq] at hsum_i
  have hS_nn : 0 ≤ ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [hsum_i, sum_diag_pairSum_sq_le hV, hS_nn]

private lemma tangentProj_neg {p : ℕ} (v u : EuclideanSpace ℝ (Fin p)) :
    tangentProj (-v) u = tangentProj v u := by
  rw [tangentProj_def, tangentProj_def, inner_neg_left, neg_smul, smul_neg, neg_neg]

private lemma norm_tangentProj_sub_le {p : ℕ} (v e : SphereVec p) (u : EuclideanSpace ℝ (Fin p)) :
    ‖tangentProj (v : EuclideanSpace ℝ (Fin p)) u -
        tangentProj (e : EuclideanSpace ℝ (Fin p)) u‖ ≤
      2 * ‖(v : EuclideanSpace ℝ (Fin p)) - (e : EuclideanSpace ℝ (Fin p))‖ * ‖u‖ := by
  let vv := (v : EuclideanSpace ℝ (Fin p)); let ee := (e : EuclideanSpace ℝ (Fin p))
  have heq : tangentProj vv u - tangentProj ee u = ⟪ee - vv, u⟫_ℝ • ee + ⟪vv, u⟫_ℝ • (ee - vv) := by
    simp only [tangentProj_def, inner_sub_left, sub_smul, smul_sub]; abel
  have h1 : ‖⟪ee - vv, u⟫_ℝ • ee‖ ≤ ‖vv - ee‖ * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one, ← norm_neg, neg_sub]
    exact abs_real_inner_le_norm _ _
  have h2 : ‖⟪vv, u⟫_ℝ • (ee - vv)‖ ≤ ‖vv - ee‖ * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← norm_neg (ee - vv), neg_sub]
    exact (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans_eq
      (by rw [norm_coe_sphereVec, one_mul])) (norm_nonneg _)).trans_eq (mul_comm _ _)
  change ‖tangentProj vv u - tangentProj ee u‖ ≤ 2 * ‖vv - ee‖ * ‖u‖
  rw [heq]; linarith only [norm_add_le (⟪ee - vv, u⟫_ℝ • ee) (⟪vv, u⟫_ℝ • (ee - vv)), h1, h2]

/-- Local Polyak–Łojasiewicz inequality `(1 / 370) (f(V) + 17) ≤ ‖grad f(V)‖²` on the
`1 / 1000`-neighborhood of `V_star_ce`. -/
theorem pl_inequality_ball {V : SphereConfig 5 10}
    (hV : ∀ j : Fin 10, ‖(V j : EuclideanSpace ℝ (Fin 5)) -
      (V_star_ce j : EuclideanSpace ℝ (Fin 5))‖ ≤ (1 / 1000 : ℝ)) :
    (1 / 370 : ℝ) * (bmObjective M_ce (configVecs V) + 17) ≤
      ∑ j : Fin 10, ‖riemannianGrad M_ce V j‖ ^ 2 := by
  let G : Fin 5 → EuclideanSpace ℝ (Fin 5) := fun k ↦ ∑ m : Fin 5, A_ce k m • pairSum V m
  have hgrad_pairs : ∑ j : Fin 10, ‖riemannianGrad M_ce V j‖ ^ 2 = 4 * ∑ k : Fin 5,
      (‖tangentProj (V (evenFin k) : EuclideanSpace ℝ (Fin 5)) (G k)‖ ^ 2 +
        ‖tangentProj (V (oddFin k) : EuclideanSpace ℝ (Fin 5)) (G k)‖ ^ 2) := by
    rw [sum_fin10_eq_sum_pairs, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [riemannianGrad_M_ce_eq, riemannianGrad_M_ce_eq, pairIdx_evenFin, pairIdx_oddFin,
      norm_smul, norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num]
    change (2 * ‖tangentProj (V (evenFin k) : EuclideanSpace ℝ (Fin 5)) (G k)‖) ^ 2 +
        (2 * ‖tangentProj (V (oddFin k) : EuclideanSpace ℝ (Fin 5)) (G k)‖) ^ 2 = _
    ring
  have hhalf_sq : ∀ (a b : EuclideanSpace ℝ (Fin 5)),
      (1 / 2 : ℝ) * ‖b‖ ^ 2 - ‖a - b‖ ^ 2 ≤ ‖a‖ ^ 2 := fun a b ↦ by
    have htri : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
      calc ‖b‖ = ‖a - (a - b)‖ := by congr 1; abel
        _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
    nlinarith only [htri, norm_nonneg a, norm_nonneg b,
      norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖a - b‖)]
  have hproj_k : ∀ k : Fin 5,
      ‖tangentProj (eVec k) (G k)‖ ^ 2 - 8 * (1 / 1000000 : ℝ) * ‖G k‖ ^ 2 ≤
        ‖tangentProj (V (evenFin k) : EuclideanSpace ℝ (Fin 5)) (G k)‖ ^ 2 +
          ‖tangentProj (V (oddFin k) : EuclideanSpace ℝ (Fin 5)) (G k)‖ ^ 2 := fun k ↦ by
    have hpt_bd : ∀ (v e : SphereVec 5), (e : EuclideanSpace ℝ (Fin 5)) = eVec k ∨
        (e : EuclideanSpace ℝ (Fin 5)) = -eVec k →
        ‖(v : EuclideanSpace ℝ (Fin 5)) - (e : EuclideanSpace ℝ (Fin 5))‖ ≤ 1 / 1000 →
        (1 / 2 : ℝ) * ‖tangentProj (eVec k) (G k)‖ ^ 2 - 4 * (1 / 1000000 : ℝ) * ‖G k‖ ^ 2 ≤
          ‖tangentProj (v : EuclideanSpace ℝ (Fin 5)) (G k)‖ ^ 2 := fun v e he hv ↦ by
      have hd : ‖tangentProj (v : EuclideanSpace ℝ (Fin 5)) (G k) -
          tangentProj (eVec k) (G k)‖ ≤ 2 * (1 / 1000 : ℝ) * ‖G k‖ := by
        have hm := (norm_tangentProj_sub_le v e (G k)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) (norm_nonneg _))
        rcases he with h | h <;> rw [h] at hm
        · exact hm
        · rwa [tangentProj_neg] at hm
      have hsq : ‖tangentProj (v : EuclideanSpace ℝ (Fin 5)) (G k) -
          tangentProj (eVec k) (G k)‖ ^ 2 ≤ 4 * (1 / 1000000 : ℝ) * ‖G k‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (by ring)
      linarith only [hhalf_sq (tangentProj (v : EuclideanSpace ℝ (Fin 5)) (G k))
        (tangentProj (eVec k) (G k)), hsq]
    linarith only [
      hpt_bd (V (evenFin k)) ⟨eVec k, by rw [Metric.mem_sphere, dist_zero_right, norm_eVec]⟩
        (Or.inl rfl) (by simpa [V_star_ce_even] using hV (evenFin k)),
      hpt_bd (V (oddFin k))
        ⟨-eVec k, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_eVec]⟩
        (Or.inr rfl) (by simpa [V_star_ce_odd] using hV (oddFin k))]
  have hproj_norm : ∑ k : Fin 5, ‖tangentProj (eVec k) (G k)‖ ^ 2 =
      ∑ i : Fin 5, ∑ k : Fin 5 with k ≠ i, (G k i) ^ 2 := by
    have hk_eq : ∀ k : Fin 5, ‖tangentProj (eVec k) (G k)‖ ^ 2 =
        ∑ i : Fin 5 with i ≠ k, (G k i) ^ 2 := fun k ↦ by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [tangentProj_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eVec_left,
        eVec_apply, Real.norm_eq_abs, sq_abs]; by_cases hik : i = k <;> simp [hik]
    simp_rw [hk_eq, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases hki : k = i <;> simp [hki, Ne.symm]
  have hi_lb : ∀ i : Fin 5,
      (9 / 3200 : ℝ) * (∑ k : Fin 5, pairSum V k i ^ 2) - 3 * pairSum V i i ^ 2 ≤
        ∑ k : Fin 5 with k ≠ i, (G k i) ^ 2 := fun i ↦ by
    let x : Fin 5 → ℝ := fun k ↦ if k = i then 0 else pairSum V k i
    have hsub := A_ce_submatrix_norm_sq i x (ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl))
    have hGk : ∀ k : Fin 5, k ≠ i →
        G k i = (∑ m : Fin 5, A_ce k m * x m) + A_ce k i * pairSum V i i := fun k _ ↦ by
      rw [← inner_eVec_left i (G k)]; dsimp only [G]
      rw [inner_sum]; simp_rw [real_inner_smul_right, inner_eVec_left]
      rw [← Finset.add_sum_erase Finset.univ (fun m ↦ A_ce k m * pairSum V m i) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun m ↦ A_ce k m * x m) (Finset.mem_univ i)]
      simp only [x, ↓reduceIte, mul_zero, zero_add, add_comm]
      congr 1; exact Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
    have hsum_k : (1 / 2 : ℝ) * (∑ k : Fin 5 with k ≠ i, (∑ m : Fin 5, A_ce k m * x m) ^ 2) -
          (∑ k : Fin 5 with k ≠ i, A_ce k i ^ 2) * pairSum V i i ^ 2 ≤
        ∑ k : Fin 5 with k ≠ i, (G k i) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_; rw [hGk k (Finset.mem_filter.mp hk).2]
      nlinarith only [sq_nonneg ((∑ m : Fin 5, A_ce k m * x m) + 2 * (A_ce k i * pairSum V i i)),
        show (A_ce k i * pairSum V i i) ^ 2 = A_ce k i ^ 2 * pairSum V i i ^ 2 by ring]
    rw [sum_split_coord (fun k ↦ pairSum V k i) i]
    nlinarith only [hsub, hsum_k, A_ce_offdiag_sq_sum_le i, sq_nonneg (pairSum V i i)]
  have hG_sq_sum : ∑ k : Fin 5, ‖G k‖ ^ 2 ≤ (14 : ℝ) * ∑ m : Fin 5, ‖pairSum V m‖ ^ 2 := by
    have hGk : ∀ k : Fin 5, ‖G k‖ ^ 2 ≤
        (37 / 10 : ℝ) * ∑ m : Fin 5, A_ce k m * ‖pairSum V m‖ ^ 2 := fun k ↦ by
      have h1 : ‖G k‖ ≤ ∑ m : Fin 5, A_ce k m * ‖pairSum V m‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (A_ce_nonneg k m)])
      exact (pow_le_pow_left₀ (norm_nonneg (G k)) h1 2).trans (weighted_sq_sum_le Finset.univ
        (A_ce k) (fun m ↦ ‖pairSum V m‖) (fun m _ ↦ A_ce_nonneg k m) (A_ce_row_sum_le k))
    have hswap : (∑ k : Fin 5, (37 / 10 : ℝ) * ∑ m : Fin 5, A_ce k m * ‖pairSum V m‖ ^ 2) =
        (37 / 10 : ℝ) * ∑ m : Fin 5, (∑ k : Fin 5, A_ce m k) * ‖pairSum V m‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ by
        rw [← Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [A_ce_isSymm.apply k m]
    have hle2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun m _ ↦
        mul_le_mul_of_nonneg_right (A_ce_row_sum_le m) (sq_nonneg ‖pairSum V m‖))
      (by norm_num : (0 : ℝ) ≤ 37 / 10)
    rw [← Finset.mul_sum] at hle2
    have hsum_nn : 0 ≤ ∑ m : Fin 5, ‖pairSum V m‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith only [((Finset.sum_le_sum fun k _ ↦ hGk k).trans_eq hswap).trans hle2, hsum_nn]
  have hsum_proj := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hproj_k k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hproj_norm] at hsum_proj
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_lb i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_coord_sq_eq_sum_norm_sq] at hsum_i
  have hS_nn : 0 ≤ ∑ k : Fin 5, ‖pairSum V k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hgrad_pairs]
  linarith only [hsum_proj, hsum_i, sum_diag_pairSum_sq_le hV, hS_nn,
    bmObjective_M_ce_add_17_le V, hG_sq_sum]

end SOSAndPLInequality

end Papers.arxiv_2104_00360
