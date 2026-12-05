module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, "Distributed synchronous and asynchronous algorithms for semi-definite programming with
   diagonal constraints", arXiv:2104.00360, https://arxiv.org/abs/2104.00360. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2104_00360.AsyncAlgorithm

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Sequences

/-!
# Convergence of the Distributed Asynchronous Algorithm

Formalization of the convergence analysis (`Theorem \ref{asyn_theo}`) for
*Distributed synchronous and asynchronous algorithms for semi-definite programming with diagonal
constraints* (`arXiv:2104.00360`), valid uniformly for both continuous parent-copy receipt
(`ParentReceiptMode.continuous`, delay bound `B - 1`) and active-only buffer updates
(`ParentReceiptMode.activeOnly`, delay bound `2B - 1`).

## Main declarations

- `Papers.arxiv_2104_00360.bmObjective_ge_neg_sum_abs`,
  `Papers.arxiv_2104_00360.bmObjective_ge_neg_sum_of_pro`,
  `Papers.arxiv_2104_00360.bmObjective_neg_example`,
  `Papers.arxiv_2104_00360.bmObjective_add`.
- `Papers.arxiv_2104_00360.tree_delay_coeff_lt`,
  `Papers.arxiv_2104_00360.asyn_theo_lyapunov`.
- `Papers.arxiv_2104_00360.asyn_theo_step_tendsto_zero`,
  `Papers.arxiv_2104_00360.asyn_theo_effTime_gap_tendsto_zero`,
  `Papers.arxiv_2104_00360.asyn_theo_parentTime_gap_tendsto_zero`,
  `Papers.arxiv_2104_00360.asyn_theo_consensus`.
- `Papers.arxiv_2104_00360.tangentProj_daaDelayedField_of_mem`,
  `Papers.arxiv_2104_00360.asyn_theo_riemannianGrad_tendsto_zero`,
  `Papers.arxiv_2104_00360.continuous_riemannianGrad`,
  `Papers.arxiv_2104_00360.isClosed_isCriticalPoint`,
  `Papers.arxiv_2104_00360.asyn_theo_limit_point_critical`,
  `Papers.arxiv_2104_00360.asyn_theo_infDist_tendsto_zero`,
  `Papers.arxiv_2104_00360.asyn_theo_general`,
  `Papers.arxiv_2104_00360.asyn_theo`.

## Source correspondence

- `bare_jrnl.tex`:
  `Theorem \ref{asyn_theo}` (lines 957–960, proof lines 1334–1368), equations `\eqref{s_lim}`,
  `\eqref{Vgap}`, `\eqref{vv}`, `\eqref{ViVgap}`.

## Formalization Notes

- At `bare_jrnl.tex:1335`, the proof claims that `Assumption \ref{pro_assump}` implies
  `f(V) ≥ 0`; in fact `f(V)` can be negative when unit vectors point in opposite directions
  (`bmObjective_neg_example`), while the uniform lower bound
  `- ∑ j, ∑ l, |M j l| ≤ bmObjective M (configVecs V)` (`bmObjective_ge_neg_sum_abs`) suffices
  for the Lyapunov telescoping argument.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2104_00360

section ObjectiveBoundsAndExpansion

/-- Uniform lower bound on the quadratic Burer–Monteiro objective over the product of unit
spheres: $-\sum_{j,l} |M_{j,l}| \le f(V)$. -/
theorem bmObjective_ge_neg_sum_abs {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : SphereConfig p n) :
    -(∑ j : Fin n, ∑ l : Fin n, |M j l|) ≤ bmObjective M (configVecs V) := by
  rw [bmObjective_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun l _ ↦ neg_le_of_abs_le ?_
  have hinner : |⟪configVecs V j, configVecs V l⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans_eq (by
      rw [configVecs_apply, configVecs_apply, norm_coe_sphereVec, norm_coe_sphereVec, mul_one])
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_eq (mul_one _)

/-- Under `AssumptionPro`, entrywise nonnegativity simplifies the uniform lower bound to
$-\sum_{j,l} M_{j,l} \le f(V)$. -/
theorem bmObjective_ge_neg_sum_of_pro {m n p : ℕ} {d : AgentDecomposition m n}
    (hpro : AssumptionPro d p) (V : SphereConfig p n) :
    -(∑ j : Fin n, ∑ l : Fin n, d.globalMatrix j l) ≤
      bmObjective d.globalMatrix (configVecs V) := by
  have h := bmObjective_ge_neg_sum_abs d.globalMatrix V
  have heq : (∑ j : Fin n, ∑ l : Fin n, |d.globalMatrix j l|) =
      ∑ j : Fin n, ∑ l : Fin n, d.globalMatrix j l :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
      abs_of_nonneg (hpro.M_nonneg j l)
  rwa [heq] at h

/-- Counterexample to the remark at `bare_jrnl.tex:1335` claiming `f(V) ≥ 0` under
`Assumption \ref{pro_assump}`: when `M_{0,1} = M_{1,0} = 1` and `v_1 = -v_0`, we obtain
`f(V) = -2 < 0`. -/
theorem bmObjective_neg_example :
    ∃ (d : AgentDecomposition 2 3) (V : SphereConfig 3 3),
      AssumptionPro d 3 ∧ bmObjective d.globalMatrix (configVecs V) < 0 := by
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
        fin_cases i <;> [ (ext a b; simp [Mbar, M₀]);
          (ext a b; fin_cases a <;> fin_cases b <;> simp [Mbar, M₁]) ]
      Mbar_support := fun i j k hjk ↦ by
        fin_cases i
        · simp [Mbar, M₀]
        · fin_cases j <;> fin_cases k <;> simp_all [Mbar, M₁, J]
      cover := fun j ↦ by
        fin_cases j <;> [exact ⟨1, by simp [J]⟩; exact ⟨0, by simp [J]⟩; exact ⟨0, by simp [J]⟩] }
  have hpro : AssumptionPro d 3 :=
    { M_nonneg := fun j l ↦ by
        fin_cases j <;> fin_cases l <;>
          simp [AgentDecomposition.globalMatrix_apply, d, Mbar, M₀, M₁]
      M_diag_zero := fun j ↦ by
        fin_cases j <;> simp [AgentDecomposition.globalMatrix_apply, d, Mbar, M₀, M₁]
      p_gt_sqrt := by rw [Real.sqrt_lt' (by positivity)]; norm_num }
  let e0 : SphereVec 3 := ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [Metric.mem_sphere, dist_zero_right]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num⟩
  let neg_e0 : SphereVec 3 := ⟨-(e0 : EuclideanSpace ℝ (Fin 3)), by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_coe_sphereVec]⟩
  refine ⟨d, ![e0, neg_e0, e0], hpro, ?_⟩
  have hglob : ∀ a b, d.globalMatrix a b = M₁ a b := fun a b ↦ by
    rw [AgentDecomposition.globalMatrix_apply, Fin.sum_univ_two]; simp [d, Mbar, M₀]
  have hinner : ⟪(e0 : EuclideanSpace ℝ (Fin 3)), (neg_e0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1 := by
    change ⟪(e0 : EuclideanSpace ℝ (Fin 3)), -(e0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1
    rw [inner_neg_right, real_inner_self_sphereVec]
  have hinner' : ⟪(neg_e0 : EuclideanSpace ℝ (Fin 3)), (e0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1 := by
    rw [real_inner_comm, hinner]
  rw [bmObjective_def]; simp_rw [Fin.sum_univ_three, hglob, configVecs_apply]
  simp only [M₁, of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, real_inner_self_sphereVec]
  rw [hinner, hinner']
  norm_num

/-- Exact quadratic expansion of `bmObjective M` for symmetric `M`:
$f(U + \Delta) - f(U) = \sum_j \langle 2 g_j(U), \Delta_j \rangle + f(\Delta)$. -/
theorem bmObjective_add {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (U Δ : Fin n → EuclideanSpace ℝ (Fin p)) :
    bmObjective M (fun j ↦ U j + Δ j) - bmObjective M U =
      (∑ j : Fin n, ⟪(2 : ℝ) • gradVec M U j, Δ j⟫_ℝ) + bmObjective M Δ := by
  have hexpand : bmObjective M (fun j ↦ U j + Δ j) = bmObjective M U +
      (∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U j, Δ l⟫_ℝ) +
      (∑ j : Fin n, ∑ l : Fin n, M j l * ⟪Δ j, U l⟫_ℝ) + bmObjective M Δ := by
    simp only [bmObjective_def]
    have hterm : ∀ j l : Fin n, M j l * ⟪U j + Δ j, U l + Δ l⟫_ℝ =
        (M j l * ⟪U j, U l⟫_ℝ + M j l * ⟪U j, Δ l⟫_ℝ) +
          (M j l * ⟪Δ j, U l⟫_ℝ + M j l * ⟪Δ j, Δ l⟫_ℝ) := fun j l ↦ by
      rw [inner_add_left, inner_add_right, inner_add_right]; ring
    simp_rw [hterm, Finset.sum_add_distrib]; ring
  have hcross_eq : (∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U j, Δ l⟫_ℝ) =
      ∑ j : Fin n, ∑ l : Fin n, M j l * ⟪Δ j, U l⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hM.apply j l, real_inner_comm]
  have hgrad : (∑ j : Fin n, ⟪(2 : ℝ) • gradVec M U j, Δ j⟫_ℝ) =
      2 * ∑ j : Fin n, ∑ l : Fin n, M j l * ⟪Δ j, U l⟫_ℝ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, gradVec_apply, sum_inner, Finset.mul_sum]
    have h1 : ∀ l : Fin n, 2 * ⟪M j l • U l, Δ j⟫_ℝ = 2 * (M j l * ⟪Δ j, U l⟫_ℝ) := fun l ↦ by
      rw [real_inner_smul_left, real_inner_comm]
    simp_rw [h1, ← Finset.mul_sum]
  linarith [hexpand, hcross_eq, hgrad]

end ObjectiveBoundsAndExpansion

section TreeLyapunovBound

private theorem disjoint_R_par_ch' {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    Disjoint (d.R_par i) ((d.ch i).biUnion d.R_par) := by
  rw [Finset.disjoint_left]; intro l hlR hlch
  obtain ⟨r, hr, hlr⟩ := Finset.mem_biUnion.mp hlch
  have h1 := (d.mem_R_par_iff_owner i l).mp hlR
  have h2 := (d.mem_R_par_iff_owner r l).mp hlr
  have hlt := ((d.mem_ch_iff i r).mp hr).1
  omega

private theorem disjoint_S_par_ch' {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) (i : Fin m) :
    Disjoint (d.S_par i) ((d.ch i).biUnion d.R_par) := by
  rw [Finset.disjoint_left]; intro l hlS hlch
  obtain ⟨r, hr, hlr⟩ := Finset.mem_biUnion.mp hlch
  have h1 := htree.owner_lt_of_mem_S_par hlS
  have h2 := (d.mem_R_par_iff_owner r l).mp hlr
  have hlt := ((d.mem_ch_iff i r).mp hr).1
  omega

private theorem pairwiseDisjoint_R_par {m n : ℕ} (d : AgentDecomposition m n)
    (S : Set (Fin m)) : S.PairwiseDisjoint d.R_par := fun i₁ _ i₂ _ hne ↦ by
  change Disjoint (d.R_par i₁) (d.R_par i₂); rw [Finset.disjoint_left]; intro l hl₁ hl₂
  exact hne (((d.mem_R_par_iff_owner i₁ l).mp hl₁).symm.trans ((d.mem_R_par_iff_owner i₂ l).mp hl₂))

private theorem biUnion_R_par_eq_univ {m n : ℕ} (d : AgentDecomposition m n) :
    (Finset.univ : Finset (Fin m)).biUnion d.R_par = Finset.univ := by
  ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨d.owner j, (d.mem_R_par_iff_owner (d.owner j) j).mpr rfl⟩

private theorem sum_univ_eq_sum_R_par {m n : ℕ} {α : Type*} [AddCommMonoid α]
    (d : AgentDecomposition m n) (f : Fin n → α) :
    (∑ j : Fin n, f j) = ∑ i : Fin m, ∑ j ∈ d.R_par i, f j := by
  rw [← biUnion_R_par_eq_univ d, Finset.sum_biUnion (pairwiseDisjoint_R_par d _)]

private theorem mem_R_par_of_mem_S_par_ch {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) {i r : Fin m} (hr : r ∈ d.ch i) {l : Fin n}
    (hl : l ∈ d.S_par r) : l ∈ d.R_par i := by
  have hmem := htree.owner_mem_parentSet_of_mem_S_par hl
  rw [htree.parentSet_eq_singleton hr, Finset.mem_singleton] at hmem
  exact (d.mem_R_par_iff_owner i l).mpr hmem

private theorem sum_ch_eq_sum_parentSet {m n : ℕ} {α : Type*} [AddCommMonoid α]
    (d : AgentDecomposition m n) (g : Fin m → Fin m → α) :
    (∑ i : Fin m, ∑ r ∈ d.ch i, g i r) = ∑ r : Fin m, ∑ i ∈ d.parentSet r, g i r := by
  have h1 : (∑ i : Fin m, ∑ r ∈ d.ch i, g i r) =
      ∑ i : Fin m, ∑ r : Fin m, if r ∈ d.ch i then g i r else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun r ↦ r ∈ d.ch i) (f := g i)]
      congr 1; ext r; simp
  have h2 : (∑ r : Fin m, ∑ i ∈ d.parentSet r, g i r) =
      ∑ r : Fin m, ∑ i : Fin m, if i ∈ d.parentSet r then g i r else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun i ↦ i ∈ d.parentSet r)
        (f := fun i ↦ g i r)]
      congr 1; ext i; simp
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : r ∈ d.ch i ↔ i ∈ d.parentSet r := by rw [d.mem_ch_iff, d.mem_parentSet_iff]
  simp only [hiff]

private theorem sum_inner_gradVec_Mbar_le {m n p : ℕ} (d : AgentDecomposition m n) (r : Fin m)
    (S : Finset (Fin n)) (U W : Fin n → EuclideanSpace ℝ (Fin p)) :
    (∑ j ∈ S, ⟪(2 : ℝ) • gradVec (d.Mbar r) U j, W j⟫_ℝ) ≤
      maxLocalGradLip d * Real.sqrt (∑ l : Fin n, ‖U l‖ ^ 2) *
        Real.sqrt (∑ j ∈ S, ‖W j‖ ^ 2) := by
  have h1 : (∑ j ∈ S, ⟪(2 : ℝ) • gradVec (d.Mbar r) U j, W j⟫_ℝ) ≤
      ∑ j ∈ S, ‖(2 : ℝ) • gradVec (d.Mbar r) U j‖ * ‖W j‖ :=
    Finset.sum_le_sum fun j _ ↦ real_inner_le_norm _ _
  have hcs : (∑ j ∈ S, ‖(2 : ℝ) • gradVec (d.Mbar r) U j‖ * ‖W j‖) ^ 2 ≤
      (∑ j ∈ S, ‖(2 : ℝ) • gradVec (d.Mbar r) U j‖ ^ 2) * (∑ j ∈ S, ‖W j‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S _ _
  have hsub : (∑ j ∈ S, ‖(2 : ℝ) • gradVec (d.Mbar r) U j‖ ^ 2) ≤
      (maxLocalGradLip d) ^ 2 * ∑ l : Fin n, ‖U l‖ ^ 2 := by
    have hle_all := Finset.sum_le_univ_sum_of_nonneg (s := S)
      (f := fun j ↦ ‖(2 : ℝ) • gradVec (d.Mbar r) U j‖ ^ 2) fun _ ↦ sq_nonneg _
    have hL : (localGradLip d r) ^ 2 ≤ (maxLocalGradLip d) ^ 2 :=
      (sq_le_sq₀ (localGradLip_nonneg d r) (maxLocalGradLip_nonneg d)).mpr
        (localGradLip_le_maxLocalGradLip d r)
    exact hle_all.trans ((norm_gradVec_Mbar_le d r U).trans
      (mul_le_mul_of_nonneg_right hL (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hW_nn : 0 ≤ ∑ j ∈ S, ‖W j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hU_nn : 0 ≤ ∑ l : Fin n, ‖U l‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (∑ j ∈ S, ‖(2 : ℝ) • gradVec (d.Mbar r) U j‖ * ‖W j‖) ^ 2 ≤
      (maxLocalGradLip d * Real.sqrt (∑ l : Fin n, ‖U l‖ ^ 2) *
        Real.sqrt (∑ j ∈ S, ‖W j‖ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hU_nn, Real.sq_sqrt hW_nn]
    exact hcs.trans (mul_le_mul_of_nonneg_right hsub hW_nn)
  exact h1.trans ((sq_le_sq₀
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg (maxLocalGradLip_nonneg d) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))).mp hsq)

private theorem block_grad_Mbar_bound {m n p : ℕ} (d : AgentDecomposition m n)
    (r : Fin m) (S_row S_col : Finset (Fin n)) (U W : Fin n → EuclideanSpace ℝ (Fin p))
    (hM_eq : ∀ j ∈ S_row, ∀ l ∈ S_col, d.Mbar r j l = d.globalMatrix j l) :
    2 * (∑ j ∈ S_row, ∑ l ∈ S_col, d.globalMatrix j l * ⟪W j, U l⟫_ℝ) ≤
      maxLocalGradLip d * Real.sqrt (∑ l ∈ S_col, ‖U l‖ ^ 2) *
        Real.sqrt (∑ j ∈ S_row, ‖W j‖ ^ 2) := by
  let U' : Fin n → EuclideanSpace ℝ (Fin p) := fun l ↦ if l ∈ S_col then U l else 0
  have hU'_norm : ∑ l : Fin n, ‖U' l‖ ^ 2 = ∑ l ∈ S_col, ‖U l‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S_col) fun l _ hl ↦ by
      dsimp only [U']; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hl h), norm_zero]; norm_num]
    exact Finset.sum_congr rfl fun l hl ↦ by
      dsimp only [U']; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hl)]
  have h2eq : 2 * (∑ j ∈ S_row, ∑ l ∈ S_col, d.globalMatrix j l * ⟪W j, U l⟫_ℝ) =
      ∑ j ∈ S_row, ⟪(2 : ℝ) • gradVec (d.Mbar r) U' j, W j⟫_ℝ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [real_inner_smul_left, gradVec_apply, sum_inner, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ S_col) fun l _ hl ↦ by
        dsimp only [U']; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hl h), smul_zero,
          inner_zero_left],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    dsimp only [U']; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hl), real_inner_smul_left,
      hM_eq j hj l hl, real_inner_comm]
  have hb := sum_inner_gradVec_Mbar_le d r S_row U' W
  rwa [hU'_norm, ← h2eq] at hb

private theorem tree_cauchy_schwarz {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin m, ∑ r ∈ d.ch i, a r * a i) ≤
      Real.sqrt ((m : ℝ) - 1) * ∑ i : Fin m, a i ^ 2 := by
  let E : Finset (Σ _ : Fin m, Fin m) := Finset.univ.sigma d.ch
  have hE : (∑ i : Fin m, ∑ r ∈ d.ch i, a r * a i) = ∑ e ∈ E, a e.2 * a e.1 :=
    (Finset.sum_sigma (s := Finset.univ) (t := d.ch) (f := fun e ↦ a e.2 * a e.1)).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun e ↦ a e.2) (fun e ↦ a e.1)
  have hchild : (∑ e ∈ E, a e.2 ^ 2) ≤ ∑ r : Fin m, a r ^ 2 := by
    rw [Finset.sum_sigma, sum_ch_eq_sum_parentSet d (fun _ r ↦ a r ^ 2)]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]; rw [uniqueParentTree_def] at htree
    have hcard : ((d.parentSet r).card : ℝ) ≤ 1 := by exact_mod_cast htree r
    nlinarith [sq_nonneg (a r)]
  have hpar : (∑ e ∈ E, a e.1 ^ 2) ≤ ((m : ℝ) - 1) * ∑ i : Fin m, a i ^ 2 := by
    rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
    have hsub : d.ch i ⊆ Finset.univ.erase i := fun r hr ↦
      Finset.mem_erase.mpr ⟨ne_of_gt ((d.mem_ch_iff i r).mp hr).1, Finset.mem_univ r⟩
    have hcn : (d.ch i).card ≤ m - 1 := (Finset.card_le_card hsub).trans
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
    have hc : ((d.ch i).card : ℝ) ≤ (m : ℝ) - 1 := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (agentCount_pos d), Nat.cast_one]
      rw [← this]; exact_mod_cast hcn
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hm1 : 0 ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast agentCount_pos d
    linarith
  have hS : 0 ≤ ∑ i : Fin m, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hE]
  refine (sq_le_sq₀ (Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e.2) (ha e.1))
    (mul_nonneg (Real.sqrt_nonneg _) hS)).mp ?_
  calc (∑ e ∈ E, a e.2 * a e.1) ^ 2
      ≤ (∑ e ∈ E, a e.2 ^ 2) * (∑ e ∈ E, a e.1 ^ 2) := hcs
    _ ≤ (∑ r : Fin m, a r ^ 2) * (((m : ℝ) - 1) * ∑ i : Fin m, a i ^ 2) :=
        mul_le_mul hchild hpar (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS
    _ = (Real.sqrt ((m : ℝ) - 1) * ∑ i : Fin m, a i ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm1]; ring

private theorem sum_shift_mul_le {T : ℕ} (k : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) :
    (∑ t ∈ Finset.range T, if k ≤ t then f (t - k) * g t else 0) ≤
      Real.sqrt (∑ t ∈ Finset.range T, f t ^ 2) * Real.sqrt (∑ t ∈ Finset.range T, g t ^ 2) := by
  let a : ℕ → ℝ := fun t ↦ if k ≤ t then f (t - k) else 0
  let b : ℕ → ℝ := fun t ↦ if k ≤ t then g t else 0
  have hprod : ∀ t, (if k ≤ t then f (t - k) * g t else 0) = a t * b t := fun t ↦ by
    by_cases h : k ≤ t <;> simp [a, b, h]
  simp_rw [hprod]
  have ha_sq : (∑ t ∈ Finset.range T, a t ^ 2) ≤ ∑ t ∈ Finset.range T, f t ^ 2 := by
    have ha_eq : (∑ t ∈ Finset.range T, a t ^ 2) =
        ∑ t ∈ (Finset.range T).filter (fun t ↦ k ≤ t), f (t - k) ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : k ≤ t <;> simp [a, h]
    rw [ha_eq, ← Finset.sum_image (f := fun u ↦ f u ^ 2) (g := fun t ↦ t - k)
      fun x hx y hy hxy ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at hxy; omega]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.mem_image] at hu; obtain ⟨t, ht, rfl⟩ := hu
    rw [Finset.mem_filter, Finset.mem_range] at ht; rw [Finset.mem_range]; omega
  have hb_sq : (∑ t ∈ Finset.range T, b t ^ 2) ≤ ∑ t ∈ Finset.range T, g t ^ 2 :=
    Finset.sum_le_sum fun t _ ↦ by by_cases h : k ≤ t <;> simp [b, h, sq_nonneg]
  have hf_nn : 0 ≤ ∑ t ∈ Finset.range T, f t ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_nn : 0 ≤ ∑ t ∈ Finset.range T, g t ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀
    (Finset.sum_nonneg fun t _ ↦ by by_cases h : k ≤ t <;> simp [a, b, h, mul_nonneg (hf _) (hg _)])
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  calc (∑ t ∈ Finset.range T, a t * b t) ^ 2
      ≤ (∑ t ∈ Finset.range T, a t ^ 2) * (∑ t ∈ Finset.range T, b t ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ t ∈ Finset.range T, f t ^ 2) * (∑ t ∈ Finset.range T, g t ^ 2) :=
        mul_le_mul ha_sq hb_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hf_nn
    _ = (Real.sqrt (∑ t ∈ Finset.range T, f t ^ 2) *
          Real.sqrt (∑ t ∈ Finset.range T, g t ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]

private theorem sum_range_shift_ch_le {m n T : ℕ} (d : AgentDecomposition m n) (D : ℕ)
    (blk : ℕ → Fin m → ℝ) (X : Fin m → ℝ)
    (hX_eq : ∀ i : Fin m, X i = Real.sqrt (∑ t ∈ Finset.range T, blk t i ^ 2))
    (hblk_nn : ∀ t i, 0 ≤ blk t i) (swapIdx : Bool) :
    (∑ t ∈ Finset.range T, ∑ k ∈ Finset.Ico 1 D,
      if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i,
        (if swapIdx then blk (t - k) r * blk t i else blk (t - k) i * blk t r) else 0) ≤
      ((D - 1 : ℕ) : ℝ) * ∑ i : Fin m, ∑ r ∈ d.ch i, X r * X i := by
  rw [Finset.sum_comm]
  have hle_k : ∀ k ∈ Finset.Ico 1 D,
      (∑ t ∈ Finset.range T, if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i,
        (if swapIdx then blk (t - k) r * blk t i else blk (t - k) i * blk t r) else 0) ≤
      ∑ i : Fin m, ∑ r ∈ d.ch i, X r * X i := fun k _ ↦ by
    have h1 : ∀ t, (if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i,
          (if swapIdx then blk (t - k) r * blk t i else blk (t - k) i * blk t r) else 0) =
        ∑ i : Fin m, ∑ r ∈ d.ch i, if k ≤ t then
          (if swapIdx then blk (t - k) r * blk t i else blk (t - k) i * blk t r) else 0 :=
      fun t ↦ by by_cases h : k ≤ t <;> simp [h]
    simp_rw [h1]; rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
    cases swapIdx
    · simpa [hX_eq i, hX_eq r, mul_comm] using
        sum_shift_mul_le (T := T) k (fun t ↦ blk t i) (fun t ↦ blk t r)
          (fun t ↦ hblk_nn t i) (fun t ↦ hblk_nn t r)
    · simpa [hX_eq i, hX_eq r] using
        sum_shift_mul_le (T := T) k (fun t ↦ blk t r) (fun t ↦ blk t i)
          (fun t ↦ hblk_nn t r) (fun t ↦ hblk_nn t i)
  calc _ ≤ ∑ _k ∈ Finset.Ico 1 D, ∑ i : Fin m, ∑ r ∈ d.ch i, X r * X i := Finset.sum_le_sum hle_k
    _ = ((D - 1 : ℕ) : ℝ) * ∑ i : Fin m, ∑ r ∈ d.ch i, X r * X i := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private theorem bmObjective_tree_bound {m n p : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (Δ : Fin n → EuclideanSpace ℝ (Fin p)) :
    bmObjective d.globalMatrix Δ ≤
      (1 / 2 : ℝ) * maxLocalGradLip d * (∑ i : Fin m, ∑ j ∈ d.R_par i, ‖Δ j‖ ^ 2) +
      maxLocalGradLip d * (∑ i : Fin m, ∑ r ∈ d.ch i,
        Real.sqrt (∑ l ∈ d.R_par r, ‖Δ l‖ ^ 2) * Real.sqrt (∑ j ∈ d.R_par i, ‖Δ j‖ ^ 2)) := by
  let block : Fin m → Fin m → ℝ := fun i k ↦
    ∑ j ∈ d.R_par i, ∑ l ∈ d.R_par k, d.globalMatrix j l * ⟪Δ j, Δ l⟫_ℝ
  have hobj_split : bmObjective d.globalMatrix Δ = ∑ i : Fin m, ∑ k : Fin m, block i k := by
    rw [bmObjective_def, sum_univ_eq_sum_R_par d]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun j _ ↦ sum_univ_eq_sum_R_par d _, Finset.sum_comm]
  have hblock_symm : ∀ i k : Fin m, block i k = block k i := fun i k ↦ by
    dsimp only [block]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [d.globalMatrix_isSymm.apply l j, real_inner_comm]
  have hblock_zero : ∀ i k : Fin m, k ≠ i → k ∉ d.ch i → i ∉ d.ch k → block i k = 0 := by
    intro i k hne hk_not hi_not
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have hnotR : l ∉ d.R_par i := fun h ↦
      hne (((d.mem_R_par_iff_owner k l).mp hl).symm.trans ((d.mem_R_par_iff_owner i l).mp h))
    have hnotS : l ∉ d.S_par i := fun h ↦ by
      have hpar := htree.owner_mem_parentSet_of_mem_S_par h
      rw [(d.mem_R_par_iff_owner k l).mp hl] at hpar
      exact hi_not ((d.mem_ch_iff k i).mpr ((d.mem_parentSet_iff i k).mp hpar))
    have hnotch : ∀ r ∈ d.ch i, l ∉ d.R_par r := fun r hr hlr ↦
      hk_not ((((d.mem_R_par_iff_owner r l).mp hlr).symm.trans
        ((d.mem_R_par_iff_owner k l).mp hl)) ▸ hr)
    rw [htree.globalMatrix_eq_zero_of_not_neighbor hj hnotR hnotS hnotch, zero_mul]
  have hsplit_sum : (∑ i : Fin m, ∑ k : Fin m, block i k) =
      (∑ i : Fin m, block i i) + 2 * (∑ i : Fin m, ∑ r ∈ d.ch i, block i r) := by
    have hrow : ∀ i : Fin m, (∑ k : Fin m, block i k) =
        block i i + (∑ r ∈ d.ch i, block i r) + (∑ k ∈ d.parentSet i, block i k) := fun i ↦ by
      have hdisj1 : Disjoint ({i} : Finset (Fin m)) (d.ch i) :=
        Finset.disjoint_singleton_left.mpr fun h ↦ lt_irrefl i ((d.mem_ch_iff i i).mp h).1
      have hdisj2 : Disjoint ({i} ∪ d.ch i) (d.parentSet i) := by
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr fun h ↦
          lt_irrefl i ((d.mem_parentSet_iff i i).mp h).1, Finset.disjoint_left.mpr fun r hr hp ↦ ?_⟩
        have h1 := ((d.mem_ch_iff i r).mp hr).1; have h2 := ((d.mem_parentSet_iff i r).mp hp).1
        omega
      have hsub : (∑ k ∈ ({i} ∪ d.ch i) ∪ d.parentSet i, block i k) = ∑ k : Fin m, block i k :=
        Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hblock_zero i k
          (fun h ↦ hk (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_singleton.mpr h))))
          (fun h ↦ hk (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          (fun h ↦ hk (Finset.mem_union_right _
            ((d.mem_parentSet_iff i k).mpr ((d.mem_ch_iff k i).mp h))))
      rw [← hsub, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    have hpar_eq : (∑ i : Fin m, ∑ k ∈ d.parentSet i, block i k) =
        ∑ i : Fin m, ∑ r ∈ d.ch i, block i r := by
      rw [← sum_ch_eq_sum_parentSet d (fun k i ↦ block i k)]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hblock_symm i k
    simp_rw [hrow, Finset.sum_add_distrib]; linarith [hpar_eq]
  have hsum_diag : (∑ i : Fin m, block i i) ≤
      (1 / 2 : ℝ) * maxLocalGradLip d * ∑ i : Fin m, ∑ j ∈ d.R_par i, ‖Δ j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb := block_grad_Mbar_bound d i (d.R_par i) (d.R_par i) Δ Δ
      fun j hj l hl ↦ hasyn.Mbar_eq_globalMatrix hj (d.R_par_subset_J i hl)
    change 2 * block i i ≤ _ at hb
    rw [mul_assoc, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hb; linarith
  have hsum_off : 2 * (∑ i : Fin m, ∑ r ∈ d.ch i, block i r) ≤
      maxLocalGradLip d * ∑ i : Fin m, ∑ r ∈ d.ch i,
        Real.sqrt (∑ l ∈ d.R_par r, ‖Δ l‖ ^ 2) * Real.sqrt (∑ j ∈ d.R_par i, ‖Δ j‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    have hb := block_grad_Mbar_bound d r (d.R_par i) (d.R_par r) Δ Δ
      fun j hj l hl ↦ hasyn.Mbar_eq_globalMatrix_of_mem_R_par_ch htree hj hr hl
    rwa [mul_assoc] at hb
  rw [hobj_split, hsplit_sum]; linarith

private theorem vec_sub_eq_sum_Ico {p : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin p))
    {τ t D : ℕ} (hτ_le : τ ≤ t) (hdelay : t + 1 ≤ τ + D) :
    v t - v τ = ∑ k ∈ Finset.Ico 1 D,
      if k ≤ t ∧ τ ≤ t - k then v (t - k + 1) - v (t - k) else 0 := by
  have htele : v t - v τ = ∑ u ∈ Finset.Ico τ t, (v (u + 1) - v u) := by
    induction t with
    | zero =>
      obtain rfl : τ = 0 := by omega
      simp
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le hτ_le with rfl | hlt
      · simp
      · have hle : τ ≤ t := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hle, ← ih hle (by omega)]; abel
  rw [htele, ← Finset.sum_filter (p := fun k ↦ k ≤ t ∧ τ ≤ t - k) (s := Finset.Ico 1 D)]
  refine Finset.sum_nbij (fun u ↦ t - u) ?_ ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_Ico] at hu; rw [Finset.mem_filter, Finset.mem_Ico]; omega
  · intro u₁ hu₁ u₂ hu₂ h; rw [Finset.mem_coe, Finset.mem_Ico] at hu₁ hu₂
    dsimp only at h; omega
  · intro k hk; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hk
    exact ⟨t - k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hk.2.2, by omega⟩),
      by dsimp only; omega⟩
  · intro u hu; rw [Finset.mem_Ico] at hu
    have hsub : t - (t - u) = u := by omega
    rw [hsub]

private theorem gradVec_sub_daaDelayedField {m n p : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) (mode : ParentReceiptMode) (asyn : PartialAsynch d)
    (V : ℕ → SphereConfig p n) {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i) (t : ℕ) :
    gradVec d.globalMatrix (configVecs (V t)) j - daaDelayedField d mode asyn V i j t =
      (∑ l ∈ d.S_par i, d.globalMatrix j l •
        ((V t l : EuclideanSpace ℝ (Fin p)) -
          (V (daaParentTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)))) +
      (∑ r ∈ d.ch i, ∑ l ∈ d.R_par r, d.globalMatrix j l •
        ((V t l : EuclideanSpace ℝ (Fin p)) -
          (V (asyn.τ i l t) l : EuclideanSpace ℝ (Fin p)))) := by
  rw [gradVec_apply, daaDelayedField_eq_sum_univ htree mode asyn V hj t, ← Finset.sum_sub_distrib]
  have hsub : ∀ l : Fin n,
      d.globalMatrix j l • configVecs (V t) l -
        d.globalMatrix j l • (V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)) =
      d.globalMatrix j l • ((V t l : EuclideanSpace ℝ (Fin p)) -
        (V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p))) := fun l ↦ by
    rw [configVecs_apply, smul_sub]
  simp_rw [hsub]
  have hdisj_Uch : Disjoint (d.R_par i ∪ d.S_par i) ((d.ch i).biUnion d.R_par) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_R_par_ch' d i, disjoint_S_par_ch' htree i⟩
  rw [← Finset.sum_subset (Finset.subset_univ ((d.R_par i ∪ d.S_par i) ∪ (d.ch i).biUnion d.R_par))
    (fun l _ hl_not ↦ by
      have hnotR : l ∉ d.R_par i := fun h ↦
        hl_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnotS : l ∉ d.S_par i := fun h ↦
        hl_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotch : ∀ r ∈ d.ch i, l ∉ d.R_par r := fun r hr h ↦
        hl_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, h⟩))
      rw [htree.globalMatrix_eq_zero_of_not_neighbor hj hnotR hnotS hnotch, zero_smul])]
  rw [Finset.sum_union hdisj_Uch, Finset.sum_union (d.R_par_disjoint_S_par i)]
  have hR0 : (∑ l ∈ d.R_par i, d.globalMatrix j l • ((V t l : EuclideanSpace ℝ (Fin p)) -
      (V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)))) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [daaEffTime_of_mem_R_par mode asyn hl t, sub_self, smul_zero]
  rw [hR0, zero_add]; congr 1
  · exact Finset.sum_congr rfl fun l hl ↦ by rw [daaEffTime_of_mem_S_par mode asyn hl t]
  · rw [Finset.sum_biUnion (pairwiseDisjoint_R_par d _)]
    exact Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun l hl ↦ by
      rw [daaEffTime_of_mem_R_par_ch htree mode asyn hr hl t]

private theorem delay_block_error_bound {m n p : ℕ} (d : AgentDecomposition m n)
    (V : ℕ → SphereConfig p n) (t D : ℕ) (lipAgent : Fin m)
    (S_row S_col S_sup : Finset (Fin n)) (hsub : S_col ⊆ S_sup) (τ : Fin n → ℕ)
    (hτ_le : ∀ l ∈ S_col, τ l ≤ t) (hτ_delay : ∀ l ∈ S_col, t + 1 ≤ τ l + D)
    (hM_eq : ∀ j ∈ S_row, ∀ l ∈ S_col, d.Mbar lipAgent j l = d.globalMatrix j l) :
    let Δ : ℕ → Fin n → EuclideanSpace ℝ (Fin p) := fun u l ↦
      (V (u + 1) l : EuclideanSpace ℝ (Fin p)) - (V u l : EuclideanSpace ℝ (Fin p))
    (∑ j ∈ S_row, ⟪(2 : ℝ) • ∑ l ∈ S_col, d.globalMatrix j l •
        ((V t l : EuclideanSpace ℝ (Fin p)) - (V (τ l) l : EuclideanSpace ℝ (Fin p))), Δ t j⟫_ℝ) ≤
      maxLocalGradLip d * ∑ k ∈ Finset.Ico 1 D,
        if k ≤ t then Real.sqrt (∑ l ∈ S_sup, ‖Δ (t - k) l‖ ^ 2) *
          Real.sqrt (∑ j ∈ S_row, ‖Δ t j‖ ^ 2) else 0 := by
  intro Δ
  let U : ℕ → Fin n → EuclideanSpace ℝ (Fin p) := fun k l ↦
    if k ≤ t ∧ τ l ≤ t - k then Δ (t - k) l else 0
  have htele_eq : (∑ j ∈ S_row, ⟪(2 : ℝ) • ∑ l ∈ S_col, d.globalMatrix j l •
        ((V t l : EuclideanSpace ℝ (Fin p)) - (V (τ l) l : EuclideanSpace ℝ (Fin p))), Δ t j⟫_ℝ) =
      ∑ k ∈ Finset.Ico 1 D,
        2 * (∑ j ∈ S_row, ∑ l ∈ S_col, d.globalMatrix j l * ⟪Δ t j, U k l⟫_ℝ) := by
    have hrow : ∀ j ∈ S_row, ⟪(2 : ℝ) • ∑ l ∈ S_col, d.globalMatrix j l •
          ((V t l : EuclideanSpace ℝ (Fin p)) - (V (τ l) l : EuclideanSpace ℝ (Fin p))), Δ t j⟫_ℝ =
        ∑ k ∈ Finset.Ico 1 D, 2 * ∑ l ∈ S_col, d.globalMatrix j l * ⟪Δ t j, U k l⟫_ℝ := fun j _ ↦ by
      have hl_exp : ∀ l ∈ S_col, d.globalMatrix j l • ((V t l : EuclideanSpace ℝ (Fin p)) -
            (V (τ l) l : EuclideanSpace ℝ (Fin p))) =
          ∑ k ∈ Finset.Ico 1 D, d.globalMatrix j l • U k l := fun l hl ↦ by
        rw [vec_sub_eq_sum_Ico (fun u ↦ (V u l : EuclideanSpace ℝ (Fin p)))
          (hτ_le l hl) (hτ_delay l hl), Finset.smul_sum]
      rw [Finset.sum_congr rfl hl_exp, Finset.sum_comm, Finset.smul_sum, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, sum_inner, Finset.mul_sum]
      have hterm : ∀ l : Fin n, 2 * ⟪d.globalMatrix j l • U k l, Δ t j⟫_ℝ =
          2 * (d.globalMatrix j l * ⟪Δ t j, U k l⟫_ℝ) := fun l ↦ by
        rw [real_inner_smul_left, real_inner_comm]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [htele_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hkt : k ≤ t
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hkt)]
    have hb := block_grad_Mbar_bound d lipAgent S_row S_col (U k) (Δ t) hM_eq
    have hU_le : ∑ l ∈ S_col, ‖U k l‖ ^ 2 ≤ ∑ l ∈ S_sup, ‖Δ (t - k) l‖ ^ 2 :=
      (Finset.sum_le_sum fun l _ ↦ by dsimp only [U]; split_ifs <;> [exact le_rfl; simp]).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
    rw [mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hU_le) (Real.sqrt_nonneg _)) (maxLocalGradLip_nonneg d))
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkt h), mul_zero]
    have hU0 : ∀ l, U k l = 0 := fun l ↦ by
      dsimp only [U]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hkt h.1)
    simp_rw [hU0, inner_zero_right, mul_zero, Finset.sum_const_zero, mul_zero, le_rfl]

private theorem sum_ch_mul_Ico_eq {m n t D : ℕ} (d : AgentDecomposition m n) (c : ℝ)
    (g : ℕ → Fin m → Fin m → ℝ) :
    (∑ i : Fin m, ∑ r ∈ d.ch i, c * ∑ k ∈ Finset.Ico 1 D, if k ≤ t then g k i r else 0) =
      c * ∑ k ∈ Finset.Ico 1 D, if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, g k i r else 0 := by
  simp only [← Finset.mul_sum]; congr 1
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkt : k ≤ t <;> simp [hkt]

private theorem delayed_grad_error_bound {m n p : ℕ} {d : AgentDecomposition m n}
    (hasyn : AsynAssump d) (htree : UniqueParentTree d) (mode : ParentReceiptMode)
    (asyn : PartialAsynch d) (V : ℕ → SphereConfig p n) (t : ℕ) :
    let Δ : ℕ → Fin n → EuclideanSpace ℝ (Fin p) := fun u l ↦
      (V (u + 1) l : EuclideanSpace ℝ (Fin p)) - (V u l : EuclideanSpace ℝ (Fin p))
    let blk : ℕ → Fin m → ℝ := fun u i ↦ Real.sqrt (∑ l ∈ d.R_par i, ‖Δ u l‖ ^ 2)
    (∑ j : Fin n,
      ⟪(2 : ℝ) • (gradVec d.globalMatrix (configVecs (V t)) j -
        daaDelayedField d mode asyn V (d.owner j) j t), Δ t j⟫_ℝ) ≤
      maxLocalGradLip d *
        (∑ k ∈ Finset.Ico 1 (mode.delayBound asyn.B),
          if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) i * blk t r else 0) +
      maxLocalGradLip d *
        (∑ k ∈ Finset.Ico 1 asyn.B,
          if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) r * blk t i else 0) := by
  intro Δ blk
  let termS : Fin m → Fin n → EuclideanSpace ℝ (Fin p) := fun i j ↦
    ∑ l ∈ d.S_par i, d.globalMatrix j l •
      ((V t l : EuclideanSpace ℝ (Fin p)) -
        (V (daaParentTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)))
  let termR : Fin m → Fin m → Fin n → EuclideanSpace ℝ (Fin p) := fun i r j ↦
    ∑ l ∈ d.R_par r, d.globalMatrix j l •
      ((V t l : EuclideanSpace ℝ (Fin p)) - (V (asyn.τ i l t) l : EuclideanSpace ℝ (Fin p)))
  have hsplit : (∑ j : Fin n, ⟪(2 : ℝ) • (gradVec d.globalMatrix (configVecs (V t)) j -
      daaDelayedField d mode asyn V (d.owner j) j t), Δ t j⟫_ℝ) =
      (∑ r : Fin m, ∑ j ∈ d.R_par r, ⟪(2 : ℝ) • termS r j, Δ t j⟫_ℝ) +
      (∑ i : Fin m, ∑ r ∈ d.ch i, ∑ j ∈ d.R_par i, ⟪(2 : ℝ) • termR i r j, Δ t j⟫_ℝ) := by
    rw [sum_univ_eq_sum_R_par d, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∀ j ∈ d.R_par i, ⟪(2 : ℝ) • (gradVec d.globalMatrix (configVecs (V t)) j -
          daaDelayedField d mode asyn V (d.owner j) j t), Δ t j⟫_ℝ =
        ⟪(2 : ℝ) • termS i j, Δ t j⟫_ℝ +
          ∑ r ∈ d.ch i, ⟪(2 : ℝ) • termR i r j, Δ t j⟫_ℝ := fun j hj ↦ by
      rw [(d.mem_R_par_iff_owner i j).mp hj, gradVec_sub_daaDelayedField htree mode asyn V hj t,
        smul_add, inner_add_left, Finset.smul_sum (r := (2 : ℝ)), sum_inner]
      congr 1; rw [Finset.smul_sum, sum_inner]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
  let fA : Fin m → ℝ := fun r ↦ ∑ j ∈ d.R_par r, ⟪(2 : ℝ) • termS r j, Δ t j⟫_ℝ
  have hreidx : (∑ r : Fin m, fA r) = ∑ i : Fin m, ∑ r ∈ d.ch i, fA r := by
    rw [sum_ch_eq_sum_parentSet d (fun _ r ↦ fA r)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases Finset.eq_empty_or_nonempty (d.parentSet r) with hemp | ⟨i, hi⟩
    · have hS0 : d.S_par r = ∅ := by ext l; simp [d.mem_S_par_iff, hemp]
      rw [hemp, Finset.sum_empty]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp only [termS, hS0, Finset.sum_empty, smul_zero, inner_zero_left]
    · rw [htree.parentSet_eq_singleton ((d.mem_ch_iff i r).mpr ((d.mem_parentSet_iff r i).mp hi)),
        Finset.sum_singleton]
  have h2A : (∑ r : Fin m, fA r) ≤ maxLocalGradLip d *
      ∑ k ∈ Finset.Ico 1 (mode.delayBound asyn.B),
        if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) i * blk t r else 0 := by
    have hb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_le_sum fun r hr ↦
      delay_block_error_bound d V t (mode.delayBound asyn.B) r (d.R_par r) (d.S_par r) (d.R_par i)
        (fun _ hl ↦ mem_R_par_of_mem_S_par_ch htree hr hl) (fun l ↦ daaParentTime mode asyn r l t)
        (fun l _ ↦ daaParentTime_le mode asyn r l t)
        (fun l _ ↦ daaParentTime_delay_bound mode asyn r l t)
        (fun _ hj _ hl ↦ hasyn.Mbar_eq_globalMatrix hj (d.S_par_subset_J r hl))
    rw [hreidx]
    exact hb.trans_eq
      (sum_ch_mul_Ico_eq d (maxLocalGradLip d) (fun k i r ↦ blk (t - k) i * blk t r))
  have h2B : (∑ i : Fin m, ∑ r ∈ d.ch i, ∑ j ∈ d.R_par i, ⟪(2 : ℝ) • termR i r j, Δ t j⟫_ℝ) ≤
      maxLocalGradLip d * ∑ k ∈ Finset.Ico 1 asyn.B,
        if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) r * blk t i else 0 := by
    have hb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_le_sum fun r hr ↦
      delay_block_error_bound d V t asyn.B r (d.R_par i) (d.R_par r) (d.R_par r) Subset.rfl
        (fun l ↦ asyn.τ i l t) (fun l _ ↦ asyn.delay_le i l t) (fun l _ ↦ asyn.delay_ge i l t)
        (fun _ hj _ hl ↦ hasyn.Mbar_eq_globalMatrix_of_mem_R_par_ch htree hj hr hl)
    exact hb.trans_eq
      (sum_ch_mul_Ico_eq d (maxLocalGradLip d) (fun k i r ↦ blk (t - k) r * blk t i))
  rw [hsplit]; exact add_le_add h2A h2B

/-- Strict comparison of the tree Lipschitz-delay coefficient against the step-size denominator
`(1 + B + n B) L` (`\eqref{asyn_step}`), covering both `B - 1` and `2B - 1` delay regimes. -/
theorem tree_delay_coeff_lt {m n : ℕ} (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hL : 0 < maxLocalGradLip d) :
    (0.5 + (3 * (asyn.B : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1)) * maxLocalGradLip d <
      (1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d := by
  refine mul_lt_mul_of_pos_right ?_ hL
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast agentCount_pos d
  have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast d.hm_lt_n
  have hB : (1 : ℝ) ≤ (asyn.B : ℝ) := by exact_mod_cast asyn.hB
  have hsqrt_lt : 3 * Real.sqrt ((m : ℝ) - 1) < (m : ℝ) + 2 := by
    refine (sq_lt_sq₀ (by positivity) (by linarith)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg ((m : ℝ) - 2.5)]
  have hterm : (3 * (asyn.B : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) <
      (asyn.B : ℝ) * ((m : ℝ) + 2) := by
    have h1 : (3 * (asyn.B : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) ≤
        (asyn.B : ℝ) * (3 * Real.sqrt ((m : ℝ) - 1)) := by
      nlinarith [Real.sqrt_nonneg ((m : ℝ) - 1)]
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hsqrt_lt (by linarith))
  nlinarith

private theorem asyn_theo_step_lyapunov {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ) (V₀ : SphereConfig p n) (t : ℕ) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    let s : Fin n → EuclideanSpace ℝ (Fin p) := fun j ↦ daaDir θ j (V t) (V (t + 1))
    let Δ : ℕ → Fin n → EuclideanSpace ℝ (Fin p) := fun u l ↦
      (V (u + 1) l : EuclideanSpace ℝ (Fin p)) - (V u l : EuclideanSpace ℝ (Fin p))
    let blk : ℕ → Fin m → ℝ := fun u i ↦ Real.sqrt (∑ j ∈ d.R_par i, ‖Δ u j‖ ^ 2)
    bmObjective d.globalMatrix (configVecs (V (t + 1))) -
        bmObjective d.globalMatrix (configVecs (V t)) ≤
      -(∑ j : Fin n, θ j * ‖s j‖ ^ 2) +
        (1 / 2 : ℝ) * maxLocalGradLip d * (∑ i : Fin m, blk t i ^ 2) +
        maxLocalGradLip d * (∑ i : Fin m, ∑ r ∈ d.ch i, blk t r * blk t i) +
        maxLocalGradLip d * (∑ k ∈ Finset.Ico 1 (mode.delayBound asyn.B),
          if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) i * blk t r else 0) +
        maxLocalGradLip d * (∑ k ∈ Finset.Ico 1 asyn.B,
          if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) r * blk t i else 0) := by
  dsimp only
  let V := daaSeq mode d asyn hasyn htree θ hθ V₀
  let s : Fin n → EuclideanSpace ℝ (Fin p) := fun j ↦ daaDir θ j (V t) (V (t + 1))
  let Δ : ℕ → Fin n → EuclideanSpace ℝ (Fin p) := fun u l ↦
    (V (u + 1) l : EuclideanSpace ℝ (Fin p)) - (V u l : EuclideanSpace ℝ (Fin p))
  let blk : ℕ → Fin m → ℝ := fun u i ↦ Real.sqrt (∑ j ∈ d.R_par i, ‖Δ u j‖ ^ 2)
  have hΔ_eq : ∀ j, Δ t j = θ j • s j := fun j ↦ by
    dsimp only [Δ, s]; rw [daaDir_def, smul_smul, mul_inv_cancel₀ (ne_of_gt (hθ.pos j)), one_smul]
  have hVsucc : configVecs (V (t + 1)) = fun j ↦ configVecs (V t) j + Δ t j := by
    ext j r; simp [Δ]
  have hquad := bmObjective_add d.globalMatrix_isSymm (configVecs (V t)) (Δ t)
  rw [← hVsucc] at hquad
  have hlin_split : (∑ j : Fin n, ⟪(2 : ℝ) • gradVec d.globalMatrix (configVecs (V t)) j,
        Δ t j⟫_ℝ) =
      (∑ j : Fin n, θ j * ⟪s j, (2 : ℝ) • daaDelayedField d mode asyn V (d.owner j) j t⟫_ℝ) +
      (∑ j : Fin n, ⟪(2 : ℝ) • (gradVec d.globalMatrix (configVecs (V t)) j -
        daaDelayedField d mode asyn V (d.owner j) j t), Δ t j⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub, inner_sub_left, hΔ_eq j, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (daaDelayedField d mode asyn V (d.owner j) j t)]
    ring
  have hdesc : (∑ j : Fin n,
        θ j * ⟪s j, (2 : ℝ) • daaDelayedField d mode asyn V (d.owner j) j t⟫_ℝ) ≤
      -(∑ j : Fin n, θ j * ‖s j‖ ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hc := (coor_descent_repaired mode d asyn hasyn htree θ hθ V₀ (d.owner j)
      ((d.mem_R_par_iff_owner (d.owner j) j).mpr rfl) t).2
    have hmul := mul_le_mul_of_nonneg_left hc (hθ.pos j).le
    linarith
  have hobj_b := bmObjective_tree_bound hasyn htree (Δ t)
  have hsub1 : (∑ i : Fin m, ∑ j ∈ d.R_par i, ‖Δ t j‖ ^ 2) = ∑ i : Fin m, blk t i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  rw [hsub1] at hobj_b
  have herr_b := delayed_grad_error_bound hasyn htree mode asyn V t
  change _ ≤ maxLocalGradLip d * (∑ k ∈ Finset.Ico 1 (mode.delayBound asyn.B),
    if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) i * blk t r else 0) +
    maxLocalGradLip d * (∑ k ∈ Finset.Ico 1 asyn.B,
      if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) r * blk t i else 0) at herr_b
  linarith [hquad, hlin_split, hdesc, hobj_b, herr_b]

/-- **Finite-horizon Lyapunov descent inequality for DAA** (uniform over `ParentReceiptMode`):
under `UniqueParentTree`, `AsynAssump`, and `ValidAsyncStepSize`, there exists `c > 0` such that
`c * ∑ t < T, ∑ j, ‖s_j(t)‖^2 ≤ f(V(0)) - f(V(T))` for every horizon `T : ℕ`. -/
theorem asyn_theo_lyapunov {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) :
    ∃ c > 0, ∀ T : ℕ,
      let V := daaSeq mode d asyn hasyn htree θ hθ V₀
      c * (∑ t ∈ Finset.range T, ∑ j : Fin n, ‖daaDir θ j (V t) (V (t + 1))‖ ^ 2) ≤
        bmObjective d.globalMatrix (configVecs (V 0)) -
          bmObjective d.globalMatrix (configVecs (V T)) := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt d.hm_lt_n
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  let θmax : ℝ := Finset.univ.sup' hne θ
  let θmin : ℝ := Finset.univ.inf' hne θ
  have hθmin_pos : 0 < θmin := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hθ.pos j
  have hθmax_pos : 0 < θmax := lt_of_lt_of_le hθmin_pos
    ((Finset.inf'_le θ (Finset.mem_univ ⟨0, hn0⟩)).trans
      (Finset.le_sup' θ (Finset.mem_univ ⟨0, hn0⟩)))
  have hθmax_lt : θmax * ((1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d) < 1 := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne θ
    change Finset.univ.sup' hne θ * _ < 1; rw [hj₀]; exact hθ.mul_lt_one j₀
  let K : ℝ := (0.5 + (3 * (asyn.B : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1)) * maxLocalGradLip d
  have hα_pos : 0 < 1 - θmax * K := by
    rcases eq_or_lt_of_le (maxLocalGradLip_nonneg d) with hL0 | hLpos
    · have hK0 : K = 0 := by simp [K, ← hL0]
      rw [hK0, mul_zero]; norm_num
    · have h1 := mul_lt_mul_of_pos_left (tree_delay_coeff_lt d asyn hLpos) hθmax_pos
      change θmax * K < θmax * ((1 + (asyn.B : ℝ) + (n : ℝ) * (asyn.B : ℝ)) * maxLocalGradLip d)
        at h1
      linarith
  refine ⟨(1 - θmax * K) * θmin, mul_pos hα_pos hθmin_pos, fun T ↦ ?_⟩
  dsimp only
  let V := daaSeq mode d asyn hasyn htree θ hθ V₀
  let s : ℕ → Fin n → EuclideanSpace ℝ (Fin p) := fun t j ↦ daaDir θ j (V t) (V (t + 1))
  let Δ : ℕ → Fin n → EuclideanSpace ℝ (Fin p) := fun t j ↦
    (V (t + 1) j : EuclideanSpace ℝ (Fin p)) - (V t j : EuclideanSpace ℝ (Fin p))
  let blk : ℕ → Fin m → ℝ := fun t i ↦ Real.sqrt (∑ j ∈ d.R_par i, ‖Δ t j‖ ^ 2)
  let X : Fin m → ℝ := fun i ↦ Real.sqrt (∑ t ∈ Finset.range T, blk t i ^ 2)
  have hΔ_eq : ∀ t j, Δ t j = θ j • s t j := fun t j ↦ by
    dsimp only [Δ, s]; rw [daaDir_def, smul_smul, mul_inv_cancel₀ (ne_of_gt (hθ.pos j)), one_smul]
  have htele : bmObjective d.globalMatrix (configVecs (V T)) -
      bmObjective d.globalMatrix (configVecs (V 0)) =
      ∑ t ∈ Finset.range T,
        (bmObjective d.globalMatrix (configVecs (V (t + 1))) -
          bmObjective d.globalMatrix (configVecs (V t))) := by
    induction T with | zero => simp | succ T ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hdiag_T : (∑ t ∈ Finset.range T, ∑ i : Fin m, blk t i ^ 2) = ∑ i : Fin m, X i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hoff_T : (∑ t ∈ Finset.range T, ∑ i : Fin m, ∑ r ∈ d.ch i, blk t r * blk t i) ≤
      ∑ i : Fin m, ∑ r ∈ d.ch i, X r * X i := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
    simpa [X] using sum_shift_mul_le (T := T) 0 (fun t ↦ blk t r) (fun t ↦ blk t i)
      (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
  have h2A_T := sum_range_shift_ch_le d (mode.delayBound asyn.B) blk X (fun _ ↦ rfl)
    (fun _ _ ↦ Real.sqrt_nonneg _) false
  have h2B_T := sum_range_shift_ch_le d asyn.B blk X (fun _ ↦ rfl)
    (fun _ _ ↦ Real.sqrt_nonneg _) true
  simp only [Bool.false_eq_true, ↓reduceIte] at h2A_T h2B_T
  have htree_X := tree_cauchy_schwarz htree X (fun _ ↦ Real.sqrt_nonneg _)
  have hB1 : (1 : ℝ) ≤ (asyn.B : ℝ) := by exact_mod_cast asyn.hB
  have hD_le : (1 : ℝ) + ((mode.delayBound asyn.B - 1 : ℕ) : ℝ) + ((asyn.B - 1 : ℕ) : ℝ) ≤
      3 * (asyn.B : ℝ) - 1 := by
    have hBc : ((asyn.B - 1 : ℕ) : ℝ) = (asyn.B : ℝ) - 1 := by
      rw [Nat.cast_sub asyn.hB, Nat.cast_one]
    cases mode with
    | continuous => simp only [ParentReceiptMode.delayBound_continuous, hBc]; linarith
    | activeOnly =>
      have h2B_ge : 1 ≤ 2 * asyn.B := by have := asyn.hB; omega
      have h2B_c : ((2 * asyn.B - 1 : ℕ) : ℝ) = 2 * (asyn.B : ℝ) - 1 := by
        rw [Nat.cast_sub h2B_ge, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      simp only [ParentReceiptMode.delayBound_activeOnly, h2B_c, hBc]; linarith
  have hX_le_weighted : (∑ i : Fin m, X i ^ 2) ≤
      θmax * ∑ t ∈ Finset.range T, ∑ j : Fin n, θ j * ‖s t j‖ ^ 2 := by
    rw [← hdiag_T, Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    have hblk_sum : (∑ i : Fin m, blk t i ^ 2) = ∑ j : Fin n, ‖Δ t j‖ ^ 2 := by
      rw [sum_univ_eq_sum_R_par d]
      exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hblk_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hΔ_eq t j, norm_smul, Real.norm_of_nonneg (hθ.pos j).le, mul_pow]
    have hle : θ j ≤ θmax := Finset.le_sup' θ (Finset.mem_univ j)
    have hpos : 0 ≤ θ j * ‖s t j‖ ^ 2 := mul_nonneg (hθ.pos j).le (sq_nonneg _)
    nlinarith
  have hL_nn : 0 ≤ maxLocalGradLip d := maxLocalGradLip_nonneg d
  have hS_nn : 0 ≤ ∑ i : Fin m, ∑ r ∈ d.ch i, X r * X i :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hK_nn : 0 ≤ K := mul_nonneg (by nlinarith [Real.sqrt_nonneg ((m : ℝ) - 1)]) hL_nn
  have hsum_step : (∑ t ∈ Finset.range T,
        (bmObjective d.globalMatrix (configVecs (V (t + 1))) -
          bmObjective d.globalMatrix (configVecs (V t)))) ≤
      -(∑ t ∈ Finset.range T, ∑ j : Fin n, θ j * ‖s t j‖ ^ 2) +
        (1 / 2 : ℝ) * maxLocalGradLip d * ∑ i : Fin m, X i ^ 2 +
        maxLocalGradLip d *
          (∑ t ∈ Finset.range T, ∑ i : Fin m, ∑ r ∈ d.ch i, blk t r * blk t i) +
        maxLocalGradLip d * (∑ t ∈ Finset.range T, ∑ k ∈ Finset.Ico 1 (mode.delayBound asyn.B),
          if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) i * blk t r else 0) +
        maxLocalGradLip d * (∑ t ∈ Finset.range T, ∑ k ∈ Finset.Ico 1 asyn.B,
          if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) r * blk t i else 0) := by
    have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      asyn_theo_step_lyapunov mode d asyn hasyn htree θ hθ V₀ t
    dsimp only at hs
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hs
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    change _ ≤ _ + (1 / 2 : ℝ) * maxLocalGradLip d * ∑ t ∈ Finset.range T, ∑ i : Fin m,
        blk t i ^ 2 + _ + _ + _ at hs
    rwa [hdiag_T] at hs
  have hch_bound : maxLocalGradLip d * (∑ t ∈ Finset.range T,
        ∑ i : Fin m, ∑ r ∈ d.ch i, blk t r * blk t i) +
      maxLocalGradLip d * (∑ t ∈ Finset.range T, ∑ k ∈ Finset.Ico 1 (mode.delayBound asyn.B),
        if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) i * blk t r else 0) +
      maxLocalGradLip d * (∑ t ∈ Finset.range T, ∑ k ∈ Finset.Ico 1 asyn.B,
        if k ≤ t then ∑ i : Fin m, ∑ r ∈ d.ch i, blk (t - k) r * blk t i else 0) ≤
      (3 * (asyn.B : ℝ) - 1) * (maxLocalGradLip d *
        (Real.sqrt ((m : ℝ) - 1) * ∑ i : Fin m, X i ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hoff_T hL_nn
    have h2 := mul_le_mul_of_nonneg_left h2A_T hL_nn
    have h3 := mul_le_mul_of_nonneg_left h2B_T hL_nn
    have h4 := mul_le_mul_of_nonneg_right hD_le (mul_nonneg hL_nn hS_nn)
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htree_X hL_nn)
      (by linarith : (0 : ℝ) ≤ 3 * (asyn.B : ℝ) - 1)
    linarith
  have hmain : bmObjective d.globalMatrix (configVecs (V T)) -
      bmObjective d.globalMatrix (configVecs (V 0)) ≤
      -(1 - θmax * K) * ∑ t ∈ Finset.range T, ∑ j : Fin n, θ j * ‖s t j‖ ^ 2 := by
    have h6 := mul_le_mul_of_nonneg_left hX_le_weighted hK_nn
    have hcomb : (1 / 2 : ℝ) * maxLocalGradLip d * (∑ i : Fin m, X i ^ 2) +
        (3 * (asyn.B : ℝ) - 1) * (maxLocalGradLip d *
          (Real.sqrt ((m : ℝ) - 1) * ∑ i : Fin m, X i ^ 2)) = K * (∑ i : Fin m, X i ^ 2) := by
      dsimp only [K]; ring
    rw [htele]; linarith [hsum_step, hch_bound, h6, hcomb]
  have hθmin_bound : θmin * (∑ t ∈ Finset.range T, ∑ j : Fin n, ‖s t j‖ ^ 2) ≤
      ∑ t ∈ Finset.range T, ∑ j : Fin n, θ j * ‖s t j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le θ (Finset.mem_univ j)) (sq_nonneg _)
  nlinarith [hmain, hθmin_bound, hα_pos]

end TreeLyapunovBound

section StepAndDelayConvergence

private theorem asyn_theo_step_tendsto_zero_of_lower_bound {m n p : ℕ}
    (mode : ParentReceiptMode) (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n)
    (hbound : ∃ C : ℝ, ∀ t : ℕ, C ≤
      bmObjective d.globalMatrix (configVecs (daaSeq mode d asyn hasyn htree θ hθ V₀ t))) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    (∀ j : Fin n, Tendsto (fun t ↦ daaDir θ j (V t) (V (t + 1))) atTop (𝓝 0)) ∧
    (∀ j : Fin n, Tendsto (fun t ↦
      ‖(V (t + 1) j : EuclideanSpace ℝ (Fin p)) - (V t j : EuclideanSpace ℝ (Fin p))‖)
      atTop (𝓝 0)) := by
  dsimp only
  let V := daaSeq mode d asyn hasyn htree θ hθ V₀
  obtain ⟨c, hc_pos, hlyap⟩ := asyn_theo_lyapunov mode d asyn hasyn htree θ hθ V₀
  obtain ⟨C, hC⟩ := hbound
  let f : ℕ → ℝ := fun t ↦ ∑ j : Fin n, ‖daaDir θ j (V t) (V (t + 1))‖ ^ 2
  have hf_bound : ∀ T : ℕ, ∑ t ∈ Finset.range T, f t ≤
      (bmObjective d.globalMatrix (configVecs (V 0)) - C) / c := fun T ↦ by
    have hT := hlyap T; dsimp only at hT; have hCT := hC T; rw [le_div_iff₀ hc_pos]; linarith
  have hf_lim : Tendsto f atTop (𝓝 0) :=
    (summable_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hf_bound).tendsto_atTop_zero
  have hs_lim : ∀ j : Fin n, Tendsto (fun t ↦ daaDir θ j (V t) (V (t + 1))) atTop (𝓝 0) := by
    intro j
    have hsq_lim : Tendsto (fun t ↦ ‖daaDir θ j (V t) (V (t + 1))‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun t ↦ Finset.single_le_sum (f := fun l ↦ ‖daaDir θ l (V t) (V (t + 1))‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) hf_lim
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _))
  refine ⟨hs_lim, fun j ↦ ?_⟩
  have hscaled := (tendsto_zero_iff_norm_tendsto_zero.mp (hs_lim j)).const_mul (θ j)
  rw [mul_zero] at hscaled
  refine hscaled.congr fun t ↦ ?_
  have hdiff : (V (t + 1) j : EuclideanSpace ℝ (Fin p)) - (V t j : EuclideanSpace ℝ (Fin p)) =
      θ j • daaDir θ j (V t) (V (t + 1)) := by
    rw [daaDir_def, smul_smul, mul_inv_cancel₀ (ne_of_gt (hθ.pos j)), one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (hθ.pos j).le]

/-- **Step convergence (`\eqref{s_lim}`, `\eqref{Vgap}`, `bare_jrnl.tex:1345-1349`)**:
both the scaled directions `s_j(t)` and consecutive iterate gaps `‖v_j(t+1) - v_j(t)‖` vanish as
`t → ∞`. -/
theorem asyn_theo_step_tendsto_zero {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    (∀ j : Fin n, Tendsto (fun t ↦ daaDir θ j (V t) (V (t + 1))) atTop (𝓝 0)) ∧
    (∀ j : Fin n, Tendsto (fun t ↦
      ‖(V (t + 1) j : EuclideanSpace ℝ (Fin p)) - (V t j : EuclideanSpace ℝ (Fin p))‖)
      atTop (𝓝 0)) :=
  asyn_theo_step_tendsto_zero_of_lower_bound mode d asyn hasyn htree θ hθ V₀
    ⟨-(∑ j : Fin n, ∑ l : Fin n, |d.globalMatrix j l|),
      fun _ ↦ bmObjective_ge_neg_sum_abs d.globalMatrix _⟩

private theorem norm_delay_gap_tendsto_zero {p : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin p))
    (hstep : Tendsto (fun t ↦ ‖v (t + 1) - v t‖) atTop (𝓝 0))
    (D : ℕ) (τ : ℕ → ℕ) (hτ_le : ∀ t, τ t ≤ t) (hτ_delay : ∀ t, t + 1 ≤ τ t + D) :
    Tendsto (fun t ↦ ‖v (τ t) - v t‖) atTop (𝓝 0) := by
  have hsum_lim : Tendsto (fun t ↦ ∑ k ∈ Finset.Ico 1 D,
      if k ≤ t then ‖v (t - k + 1) - v (t - k)‖ else 0) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.Ico 1 D, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hcomp := hstep.comp (f := fun t : ℕ ↦ t - k)
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun t ht ↦ by omega⟩)
    exact hcomp.congr' (by filter_upwards [Filter.eventually_ge_atTop k] with t ht; simp [ht])
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum_lim
  rw [norm_sub_rev, vec_sub_eq_sum_Ico v (hτ_le t) (hτ_delay t)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hkt : k ≤ t
  · by_cases hτk : τ t ≤ t - k <;> simp [hkt, hτk, norm_nonneg]
  · simp [hkt]

private theorem norm_forward_gap_tendsto_zero {p : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin p))
    (hstep : Tendsto (fun t ↦ ‖v (t + 1) - v t‖) atTop (𝓝 0))
    (B : ℕ) (s : ℕ → ℕ) (hs_ge : ∀ t, t ≤ s t) (hs_lt : ∀ t, s t < t + B) :
    Tendsto (fun t ↦ ‖v (s t) - v t‖) atTop (𝓝 0) := by
  have hsum_lim : Tendsto (fun t ↦ ∑ k ∈ Finset.range B,
      ‖v (t + k + 1) - v (t + k)‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.range B, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun k _ ↦
      hstep.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ by omega⟩)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum_lim
  have htele : v (s t) - v t = ∑ u ∈ Finset.Ico t (s t), (v (u + 1) - v u) := by
    have hle := hs_ge t; generalize s t = N at hle
    induction N with
    | zero =>
      obtain rfl : t = 0 := by omega
      simp
    | succ N ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ← ih (Nat.lt_succ_iff.mp hlt)]; abel
  rw [htele]
  have hsub : Finset.Ico t (s t) ⊆ (Finset.range B).image (fun k ↦ t + k) := fun u hu ↦ by
    rw [Finset.mem_Ico] at hu; have := hs_lt t
    exact Finset.mem_image.mpr ⟨u - t, Finset.mem_range.mpr (by omega), by omega⟩
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans ?_)
  rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]

/-- Effective delayed iterates `v_l(τ_eff(i, l, t))` converge asymptotically to `v_l(t)`
for every agent `i` and coordinate `l` (`\eqref{vv}`). -/
theorem asyn_theo_effTime_gap_tendsto_zero {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (i : Fin m) (l : Fin n) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    Tendsto (fun t ↦
      ‖(V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p)) -
        (V t l : EuclideanSpace ℝ (Fin p))‖) atTop (𝓝 0) :=
  norm_delay_gap_tendsto_zero
    (fun t ↦ (daaSeq mode d asyn hasyn htree θ hθ V₀ t l : EuclideanSpace ℝ (Fin p)))
    ((asyn_theo_step_tendsto_zero mode d asyn hasyn htree θ hθ V₀).2 l)
    (mode.delayBound asyn.B) (fun t ↦ daaEffTime mode asyn i l t)
    (fun t ↦ daaEffTime_le mode asyn i l t)
    (fun t ↦ daaEffTime_delay_bound mode asyn i l t)

/-- Delayed parent-copy iterates `v_l(daaParentTime mode' asyn i l t)` converge asymptotically to
`v_l(t)` under either parent-receipt mode (`\eqref{vv}`, `\eqref{ViVgap}`). -/
theorem asyn_theo_parentTime_gap_tendsto_zero {m n p : ℕ} (mode mode' : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (i : Fin m) (l : Fin n) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    Tendsto (fun t ↦
      ‖(V (daaParentTime mode' asyn i l t) l : EuclideanSpace ℝ (Fin p)) -
        (V t l : EuclideanSpace ℝ (Fin p))‖) atTop (𝓝 0) :=
  norm_delay_gap_tendsto_zero
    (fun t ↦ (daaSeq mode d asyn hasyn htree θ hθ V₀ t l : EuclideanSpace ℝ (Fin p)))
    ((asyn_theo_step_tendsto_zero mode d asyn hasyn htree θ hθ V₀).2 l)
    (mode'.delayBound asyn.B) (fun t ↦ daaParentTime mode' asyn i l t)
    (fun t ↦ daaParentTime_le mode' asyn i l t)
    (fun t ↦ daaParentTime_delay_bound mode' asyn i l t)

private theorem daaLocalSeq_S_par_eq {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) {i : Fin m} {l : Fin n} (hl : l ∈ d.S_par i) :
    ∀ t : ℕ,
      daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t i l =
        daaSeq mode d asyn hasyn htree θ hθ V₀ (daaParentTime .activeOnly asyn i l t) l := by
  intro t; induction t with
  | zero => rw [daaLocalSeq_zero, daaParentTime_activeOnly_zero, daaSeq_zero]
  | succ t ih =>
    rw [daaLocalSeq_succ_S_par mode d asyn hasyn htree θ hθ V₀ t hl, daaParentTime_activeOnly_succ]
    classical
    split_ifs
    · rfl
    · exact ih

private theorem asyn_theo_consensus_of_gap {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ) (V₀ : SphereConfig p n)
    (hgap : ∀ j : Fin n, Tendsto (fun t ↦
      ‖(daaSeq mode d asyn hasyn htree θ hθ V₀ (t + 1) j : EuclideanSpace ℝ (Fin p)) -
        (daaSeq mode d asyn hasyn htree θ hθ V₀ t j : EuclideanSpace ℝ (Fin p))‖)
      atTop (𝓝 0))
    (i : Fin m) {j : Fin n} (hj : j ∈ d.J i) :
    Tendsto (fun t ↦
      ‖(daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t i j : EuclideanSpace ℝ (Fin p)) -
        (daaSeq mode d asyn hasyn htree θ hθ V₀ t j : EuclideanSpace ℝ (Fin p))‖)
      atTop (𝓝 0) := by
  rw [← d.R_par_union_S_par i, Finset.mem_union] at hj
  rcases hj with hjR | hjS
  · have hzero : ∀ t, (daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t i j :
        EuclideanSpace ℝ (Fin p)) =
        (daaSeq mode d asyn hasyn htree θ hθ V₀ t j : EuclideanSpace ℝ (Fin p)) := fun t ↦ by
      rw [daaSeq_apply, (d.mem_R_par_iff_owner i j).mp hjR]
    simp_rw [hzero, sub_self, norm_zero]; exact tendsto_const_nhds
  · simp_rw [daaLocalSeq_S_par_eq mode d asyn hasyn htree θ hθ V₀ hjS]
    exact norm_delay_gap_tendsto_zero
      (fun t ↦ (daaSeq mode d asyn hasyn htree θ hθ V₀ t j : EuclideanSpace ℝ (Fin p)))
      (hgap j) (ParentReceiptMode.activeOnly.delayBound asyn.B)
      (fun t ↦ daaParentTime .activeOnly asyn i j t)
      (fun t ↦ daaParentTime_le .activeOnly asyn i j t)
      (fun t ↦ daaParentTime_delay_bound .activeOnly asyn i j t)

/-- **Asymptotic consensus (`\eqref{ViVgap}`, `bare_jrnl.tex:1359-1361`)**:
every agent's local coordinate estimate `v_j^i(t)` (`j ∈ J_i`) converges asymptotically to the
global coordinate `v_j(t)`. -/
theorem asyn_theo_consensus {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (i : Fin m) {j : Fin n} (hj : j ∈ d.J i) :
    Tendsto (fun t ↦
      ‖(daaLocalSeq mode d asyn hasyn htree θ hθ V₀ t i j : EuclideanSpace ℝ (Fin p)) -
        (daaSeq mode d asyn hasyn htree θ hθ V₀ t j : EuclideanSpace ℝ (Fin p))‖)
      atTop (𝓝 0) :=
  asyn_theo_consensus_of_gap mode d asyn hasyn htree θ hθ V₀
    (asyn_theo_step_tendsto_zero mode d asyn hasyn htree θ hθ V₀).2 i hj

end StepAndDelayConvergence

section CriticalityAndMainTheorem

private theorem norm_tangentProj_le {p : ℕ} (v : SphereVec p) (u : EuclideanSpace ℝ (Fin p)) :
    ‖tangentProj (v : EuclideanSpace ℝ (Fin p)) u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [tangentProj_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_coe_sphereVec,
    mul_one, inner_smul_right, real_inner_comm u (v : EuclideanSpace ℝ (Fin p)), sq_abs]
  nlinarith [sq_nonneg ⟪(v : EuclideanSpace ℝ (Fin p)), u⟫_ℝ]

private theorem norm_tangentProj_sub_le {p : ℕ} (v w : SphereVec p)
    (u₁ u₂ : EuclideanSpace ℝ (Fin p)) :
    ‖tangentProj (v : EuclideanSpace ℝ (Fin p)) u₁ -
        tangentProj (w : EuclideanSpace ℝ (Fin p)) u₂‖ ≤
      2 * ‖u₁ - u₂‖ +
        2 * ‖u₂‖ * ‖(v : EuclideanSpace ℝ (Fin p)) - (w : EuclideanSpace ℝ (Fin p))‖ := by
  let vv : EuclideanSpace ℝ (Fin p) := v
  let ww : EuclideanSpace ℝ (Fin p) := w
  have heq : tangentProj vv u₁ - tangentProj ww u₂ =
      (u₁ - u₂) - ⟪vv, u₁ - u₂⟫_ℝ • vv - ⟪vv - ww, u₂⟫_ℝ • vv - ⟪ww, u₂⟫_ℝ • (vv - ww) := by
    rw [tangentProj_def, tangentProj_def, inner_sub_right, inner_sub_left, sub_smul, sub_smul,
      smul_sub]; abel
  have h1 : ‖⟪vv, u₁ - u₂⟫_ℝ • vv‖ ≤ ‖u₁ - u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]
    exact (abs_real_inner_le_norm vv (u₁ - u₂)).trans_eq (by rw [norm_coe_sphereVec, one_mul])
  have h2 : ‖⟪vv - ww, u₂⟫_ℝ • vv‖ ≤ ‖u₂‖ * ‖vv - ww‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]
    exact (abs_real_inner_le_norm (vv - ww) u₂).trans_eq (mul_comm _ _)
  have h3 : ‖⟪ww, u₂⟫_ℝ • (vv - ww)‖ ≤ ‖u₂‖ * ‖vv - ww‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hw : |⟪ww, u₂⟫_ℝ| ≤ ‖u₂‖ :=
      (abs_real_inner_le_norm ww u₂).trans_eq (by rw [norm_coe_sphereVec, one_mul])
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  rw [heq]
  linarith [norm_sub_le ((u₁ - u₂) - ⟪vv, u₁ - u₂⟫_ℝ • vv - ⟪vv - ww, u₂⟫_ℝ • vv)
      (⟪ww, u₂⟫_ℝ • (vv - ww)),
    norm_sub_le ((u₁ - u₂) - ⟪vv, u₁ - u₂⟫_ℝ • vv) (⟪vv - ww, u₂⟫_ℝ • vv),
    norm_sub_le (u₁ - u₂) (⟪vv, u₁ - u₂⟫_ℝ • vv)]

/-- Exact tangent-projection identity at any active time `t ∈ asyn.T i`:
`tangentProj (v_j(t)) (h_j(t)) = - y_j(t) • tangentProj (v_j(t)) (s_j(t))`. -/
theorem tangentProj_daaDelayedField_of_mem {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) {i : Fin m} {j : Fin n} (hj : j ∈ d.R_par i)
    {t : ℕ} (ht : t ∈ asyn.T i) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    let h := daaDelayedField d mode asyn V i j t
    let y := ‖(V t j : EuclideanSpace ℝ (Fin p)) - θ j • h‖
    tangentProj (V t j : EuclideanSpace ℝ (Fin p)) h =
      -y • tangentProj (V t j : EuclideanSpace ℝ (Fin p)) (daaDir θ j (V t) (V (t + 1))) := by
  dsimp only
  let V := daaSeq mode d asyn hasyn htree θ hθ V₀
  let h := daaDelayedField d mode asyn V i j t
  let u := (V t j : EuclideanSpace ℝ (Fin p)) - θ j • h
  have hne : u ≠ 0 := daaDelayedField_denom_ne_zero hasyn htree mode asyn hθ V hj t
  have hy_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hstep : V (t + 1) j = normalizeSphere u hne :=
    (asyn_comp mode d asyn hasyn htree θ hθ V₀ i hj t).1 ht
  have hv_next : ‖u‖ • (V (t + 1) j : EuclideanSpace ℝ (Fin p)) = u := by
    rw [hstep, coe_normalizeSphere, normalizeVec_def, smul_smul, mul_inv_cancel₀ hy_ne, one_smul]
  have hΔ : (V (t + 1) j : EuclideanSpace ℝ (Fin p)) =
      (V t j : EuclideanSpace ℝ (Fin p)) + θ j • daaDir θ j (V t) (V (t + 1)) := by
    rw [daaDir_def, smul_smul, mul_inv_cancel₀ (ne_of_gt (hθ.pos j)), one_smul]; abel
  have hθh : θ j • h = (1 - ‖u‖) • (V t j : EuclideanSpace ℝ (Fin p)) -
      (‖u‖ * θ j) • daaDir θ j (V t) (V (t + 1)) := by
    calc θ j • h
        = (V t j : EuclideanSpace ℝ (Fin p)) - u := by dsimp only [u]; abel
      _ = (V t j : EuclideanSpace ℝ (Fin p)) - ‖u‖ • (V (t + 1) j : EuclideanSpace ℝ (Fin p)) := by
          rw [hv_next]
      _ = (1 - ‖u‖) • (V t j : EuclideanSpace ℝ (Fin p)) -
            (‖u‖ * θ j) • daaDir θ j (V t) (V (t + 1)) := by
          rw [hΔ, smul_add, sub_smul, one_smul, smul_smul]
          ext r; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hinv : h = (θ j)⁻¹ • (θ j • h) := by
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hθ.pos j)), one_smul]
  have hcoeff : (θ j)⁻¹ * (‖u‖ * θ j) = ‖u‖ := by
    rw [mul_comm ‖u‖ (θ j), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hθ.pos j)), one_mul]
  have hh_eq : h = ((θ j)⁻¹ * (1 - ‖u‖)) • (V t j : EuclideanSpace ℝ (Fin p)) +
      (-‖u‖) • daaDir θ j (V t) (V (t + 1)) := by
    rw [hinv, hθh, smul_sub, smul_smul, smul_smul, hcoeff, neg_smul, sub_eq_add_neg]
  change tangentProj (V t j : EuclideanSpace ℝ (Fin p)) h =
    -‖u‖ • tangentProj (V t j : EuclideanSpace ℝ (Fin p)) (daaDir θ j (V t) (V (t + 1)))
  rw [hh_eq, tangentProj_def, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_sphereVec, mul_one, tangentProj_def, smul_sub, add_smul]
  ext r; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem asyn_theo_riemannianGrad_tendsto_zero_of_step {m n p : ℕ}
    (mode : ParentReceiptMode) (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ) (V₀ : SphereConfig p n)
    (hs_lim : ∀ j : Fin n, Tendsto (fun t ↦
      daaDir θ j (daaSeq mode d asyn hasyn htree θ hθ V₀ t)
        (daaSeq mode d asyn hasyn htree θ hθ V₀ (t + 1))) atTop (𝓝 0))
    (hgap_lim : ∀ j : Fin n, Tendsto (fun t ↦
      ‖(daaSeq mode d asyn hasyn htree θ hθ V₀ (t + 1) j : EuclideanSpace ℝ (Fin p)) -
        (daaSeq mode d asyn hasyn htree θ hθ V₀ t j : EuclideanSpace ℝ (Fin p))‖)
      atTop (𝓝 0))
    (j : Fin n) :
    Tendsto (fun t ↦ riemannianGrad d.globalMatrix
      (daaSeq mode d asyn hasyn htree θ hθ V₀ t) j) atTop (𝓝 0) := by
  let V := daaSeq mode d asyn hasyn htree θ hθ V₀
  let i := d.owner j
  have hj : j ∈ d.R_par i := (d.mem_R_par_iff_owner i j).mpr rfl
  let act : ℕ → ℕ := fun t ↦ Classical.choose (asyn.active_window i t)
  have hact_ge : ∀ t, t ≤ act t := fun t ↦ (Classical.choose_spec (asyn.active_window i t)).1
  have hact_lt : ∀ t, act t < t + asyn.B := fun t ↦
    (Classical.choose_spec (asyn.active_window i t)).2.1
  have hact_mem : ∀ t, act t ∈ asyn.T i := fun t ↦
    (Classical.choose_spec (asyn.active_window i t)).2.2
  have hact_top : Tendsto act atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ le_trans ht (hact_ge t)⟩
  let g := fun t ↦ gradVec d.globalMatrix (configVecs (V t)) j
  let h := fun t ↦ daaDelayedField d mode asyn V i j t
  have htproj_h : Tendsto (fun t ↦
      ‖tangentProj (V (act t) j : EuclideanSpace ℝ (Fin p)) (h (act t))‖) atTop (𝓝 0) := by
    have hbound : Tendsto (fun t ↦ 2 * ‖daaDir θ j (V (act t)) (V (act t + 1))‖) atTop (𝓝 0) := by
      simpa using
        ((tendsto_zero_iff_norm_tendsto_zero.mp (hs_lim j)).comp hact_top).const_mul (2 : ℝ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hbound
    rw [tangentProj_daaDelayedField_of_mem mode d asyn hasyn htree θ hθ V₀ hj (hact_mem t),
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (norm_nonneg _)]
    have hy_le : ‖(V (act t) j : EuclideanSpace ℝ (Fin p)) - θ j • h (act t)‖ ≤ 2 := by
      have htri := norm_sub_le (V (act t) j : EuclideanSpace ℝ (Fin p)) (θ j • h (act t))
      rw [norm_coe_sphereVec, norm_smul, Real.norm_of_nonneg (hθ.pos j).le] at htri
      have hh := norm_daaDelayedField_le htree mode asyn V hj (act t)
      have hrow := validAsyncStepSize_row_lt_one hasyn hθ j
      have hmul := mul_le_mul_of_nonneg_left hh (hθ.pos j).le; linarith
    exact (mul_le_mul_of_nonneg_left (norm_tangentProj_le _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hy_le (norm_nonneg _))
  have hgrad_diff (w : ℕ → Fin n → EuclideanSpace ℝ (Fin p))
      (hw : ∀ l : Fin n, Tendsto (fun t ↦ ‖w t l - (V t l : EuclideanSpace ℝ (Fin p))‖)
        atTop (𝓝 0)) :
      Tendsto (fun t ↦ ‖g t - ∑ l : Fin n, d.globalMatrix j l • w t l‖) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun t ↦ ∑ l : Fin n, |d.globalMatrix j l| *
        ‖w t l - (V t l : EuclideanSpace ℝ (Fin p))‖) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _l : Fin n, (0 : ℝ) by simp]
      exact tendsto_finsetSum _ fun l _ ↦ by simpa using (hw l).const_mul |d.globalMatrix j l|
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum_lim
    rw [show g t = gradVec d.globalMatrix (configVecs (V t)) j from rfl, gradVec_apply,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [configVecs_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  have hgh_act : Tendsto (fun t ↦ ‖g (act t) - h (act t)‖) atTop (𝓝 0) := by
    have hgh_all := hgrad_diff (fun t l ↦ (V (daaEffTime mode asyn i l t) l :
        EuclideanSpace ℝ (Fin p))) fun l ↦
      norm_delay_gap_tendsto_zero (fun t ↦ (V t l : EuclideanSpace ℝ (Fin p))) (hgap_lim l)
        (mode.delayBound asyn.B) (fun t ↦ daaEffTime mode asyn i l t)
        (fun t ↦ daaEffTime_le mode asyn i l t) (fun t ↦ daaEffTime_delay_bound mode asyn i l t)
    have hgh_eq : ∀ t, ‖g t - ∑ l : Fin n, d.globalMatrix j l •
          (V (daaEffTime mode asyn i l t) l : EuclideanSpace ℝ (Fin p))‖ = ‖g t - h t‖ :=
      fun t ↦ by
        rw [show h t = daaDelayedField d mode asyn V i j t from rfl,
          daaDelayedField_eq_sum_univ htree mode asyn V hj t]
    exact (hgh_all.congr hgh_eq).comp hact_top
  have hfwd_l : ∀ l : Fin n, Tendsto (fun t ↦
      ‖(V (act t) l : EuclideanSpace ℝ (Fin p)) - (V t l : EuclideanSpace ℝ (Fin p))‖)
      atTop (𝓝 0) := fun l ↦
    norm_forward_gap_tendsto_zero (fun t ↦ (V t l : EuclideanSpace ℝ (Fin p)))
      (hgap_lim l) asyn.B act hact_ge hact_lt
  have hgg_act : Tendsto (fun t ↦ ‖g t - g (act t)‖) atTop (𝓝 0) :=
    (hgrad_diff (fun t l ↦ (V (act t) l : EuclideanSpace ℝ (Fin p))) hfwd_l).congr fun t ↦ by
      rw [show g (act t) = gradVec d.globalMatrix (configVecs (V (act t))) j from rfl,
        gradVec_apply]
      simp_rw [configVecs_apply]
  let Mrow : ℝ := ∑ l : Fin n, |d.globalMatrix j l|
  have hgrad_le : ∀ t, ‖g t‖ ≤ Mrow := fun t ↦ by
    rw [show g t = gradVec d.globalMatrix (configVecs (V t)) j from rfl, gradVec_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [configVecs_apply, norm_smul, Real.norm_eq_abs, norm_coe_sphereVec, mul_one]
  have htproj_lim : Tendsto (fun t ↦
      ‖tangentProj (V t j : EuclideanSpace ℝ (Fin p)) (g t)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 2 * ‖g t - g (act t)‖) atTop (𝓝 0) := by
      simpa using hgg_act.const_mul (2 : ℝ)
    have h2 : Tendsto (fun t ↦ 2 * Mrow *
        ‖(V (act t) j : EuclideanSpace ℝ (Fin p)) - (V t j : EuclideanSpace ℝ (Fin p))‖)
        atTop (𝓝 0) := by simpa using (hfwd_l j).const_mul (2 * Mrow)
    have hupper : Tendsto (fun t ↦
        (2 * ‖g t - g (act t)‖ + 2 * Mrow *
          ‖(V (act t) j : EuclideanSpace ℝ (Fin p)) - (V t j : EuclideanSpace ℝ (Fin p))‖) +
        (‖g (act t) - h (act t)‖ +
          ‖tangentProj (V (act t) j : EuclideanSpace ℝ (Fin p)) (h (act t))‖)) atTop (𝓝 0) := by
      simpa using (h1.add h2).add (hgh_act.add htproj_h)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hupper
    have htri1 := norm_le_norm_sub_add (tangentProj (V t j : EuclideanSpace ℝ (Fin p)) (g t))
      (tangentProj (V (act t) j : EuclideanSpace ℝ (Fin p)) (g (act t)))
    have hlip := norm_tangentProj_sub_le (V t j) (V (act t) j) (g t) (g (act t))
    rw [norm_sub_rev (V t j : EuclideanSpace ℝ (Fin p))
      (V (act t) j : EuclideanSpace ℝ (Fin p))] at hlip
    have hlip' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hgrad_le (act t)) zero_le_two)
      (norm_nonneg ((V (act t) j : EuclideanSpace ℝ (Fin p)) - (V t j : EuclideanSpace ℝ (Fin p))))
    have hsub_eq : tangentProj (V (act t) j : EuclideanSpace ℝ (Fin p)) (g (act t)) -
        tangentProj (V (act t) j : EuclideanSpace ℝ (Fin p)) (h (act t)) =
        tangentProj (V (act t) j : EuclideanSpace ℝ (Fin p)) (g (act t) - h (act t)) := by
      simp only [tangentProj_def, inner_sub_right, sub_smul]; abel
    have htri_act := norm_le_norm_sub_add
      (tangentProj (V (act t) j : EuclideanSpace ℝ (Fin p)) (g (act t)))
      (tangentProj (V (act t) j : EuclideanSpace ℝ (Fin p)) (h (act t)))
    rw [hsub_eq] at htri_act
    linarith [norm_tangentProj_le (V (act t) j) (g (act t) - h (act t))]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h2 := htproj_lim.const_mul (2 : ℝ); rw [mul_zero] at h2
  exact h2.congr fun t ↦ by rw [riemannianGrad_def, norm_smul, Real.norm_of_nonneg zero_le_two]

/-- The Riemannian gradient along the DAA trajectory vanishes asymptotically in every
coordinate (`Theorem \ref{asyn_theo}`, `bare_jrnl.tex:1362-1368`). -/
theorem asyn_theo_riemannianGrad_tendsto_zero {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) (j : Fin n) :
    Tendsto (fun t ↦ riemannianGrad d.globalMatrix
      (daaSeq mode d asyn hasyn htree θ hθ V₀ t) j) atTop (𝓝 0) :=
  let h := asyn_theo_step_tendsto_zero mode d asyn hasyn htree θ hθ V₀
  asyn_theo_riemannianGrad_tendsto_zero_of_step mode d asyn hasyn htree θ hθ V₀ h.1 h.2 j

/-- Continuity of the coordinate Riemannian gradient map on `SphereConfig p n`. -/
theorem continuous_riemannianGrad {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    Continuous (fun V : SphereConfig p n ↦ riemannianGrad M V j) := by
  have hcoord : ∀ l : Fin n,
      Continuous (fun V : SphereConfig p n ↦ (V l : EuclideanSpace ℝ (Fin p))) := fun l ↦
    continuous_subtype_val.comp (continuous_apply l)
  have hgrad : Continuous (fun V : SphereConfig p n ↦ gradVec M (configVecs V) j) := by
    have heq : (fun V : SphereConfig p n ↦ gradVec M (configVecs V) j) =
        fun V ↦ ∑ l : Fin n, M j l • (V l : EuclideanSpace ℝ (Fin p)) := by
      ext V r; simp [gradVec_apply, configVecs_apply]
    rw [heq]
    exact continuous_finsetSum _ fun l _ ↦ (hcoord l).const_smul (M j l)
  have heq : (fun V : SphereConfig p n ↦ riemannianGrad M V j) =
      fun V ↦ (2 : ℝ) • (gradVec M (configVecs V) j -
        ⟪(V j : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) j⟫_ℝ •
          (V j : EuclideanSpace ℝ (Fin p))) := by
    ext V r; simp [riemannianGrad_def]
  rw [heq]
  exact Continuous.const_smul
    (hgrad.sub ((Continuous.inner (𝕜 := ℝ) (hcoord j) hgrad).smul (hcoord j))) (2 : ℝ)

/-- The set of first-order critical points of `bmObjective M` on `SphereConfig p n` is closed. -/
theorem isClosed_isCriticalPoint {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsClosed {V : SphereConfig p n | IsCriticalPoint M V} := by
  have heq : {V : SphereConfig p n | IsCriticalPoint M V} =
      ⋂ j : Fin n, {V : SphereConfig p n | riemannianGrad M V j = 0} := by
    ext V; simp [isCriticalPoint_def]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_eq (continuous_riemannianGrad M j) continuous_const

private theorem limit_point_critical_of_grad_tendsto {p n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {V : ℕ → SphereConfig p n}
    (hgrad : ∀ j : Fin n, Tendsto (fun t ↦ riemannianGrad M (V t) j) atTop (𝓝 0))
    {Vstar : SphereConfig p n} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (V ∘ φ) atTop (𝓝 Vstar)) :
    IsCriticalPoint M Vstar := by
  rw [isCriticalPoint_def]
  intro j
  exact tendsto_nhds_unique (((continuous_riemannianGrad M j).tendsto Vstar).comp hlim)
    ((hgrad j).comp hφ)

private theorem infDist_tendsto_zero_of_grad_tendsto {p n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {V : ℕ → SphereConfig p n}
    (hgrad : ∀ j : Fin n, Tendsto (fun t ↦ riemannianGrad M (V t) j) atTop (𝓝 0)) :
    Tendsto (fun t ↦ Metric.infDist (V t) {Vstar | IsCriticalPoint M Vstar}) atTop (𝓝 0) := by
  have : CompactSpace (SphereVec p) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
  have : CompactSpace (SphereConfig p n) := Pi.compactSpace
  let C : Set (SphereConfig p n) := {Vstar | IsCriticalPoint M Vstar}
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
  have hfreq : ∃ᶠ t in atTop, ε ≤ Metric.infDist (V t) C := by
    rw [Filter.frequently_atTop]; intro N; obtain ⟨t, htN, htε⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at htε; exact ⟨t, htN, htε⟩
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨Vstar, _, ψ, hψ_mono, hψ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := V ∘ φ) (fun _ ↦ Set.mem_univ _)
  have hVstar_mem : Vstar ∈ C := limit_point_critical_of_grad_tendsto hgrad
    (hφ_mono.comp hψ_mono).tendsto_atTop hψ_lim
  have hinf_lim : Tendsto (fun k ↦ Metric.infDist (V (φ (ψ k))) C) atTop (𝓝 0) := by
    have hc := (Metric.continuous_infDist_pt C).tendsto Vstar
    rw [Metric.infDist_zero_of_mem hVstar_mem] at hc; exact hc.comp hψ_lim
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hinf_lim) ε hε
  have hlt := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt; linarith [hφ_ge (ψ K)]

/-- Every subsequential limit point of the DAA sequence is a first-order critical point of
`bmObjective d.globalMatrix` (`Theorem \ref{asyn_theo}`, `bare_jrnl.tex:1362-1368`). -/
theorem asyn_theo_limit_point_critical {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) {Vstar : SphereConfig p n} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun k ↦ daaSeq mode d asyn hasyn htree θ hθ V₀ (φ k)) atTop (𝓝 Vstar)) :
    IsCriticalPoint d.globalMatrix Vstar :=
  limit_point_critical_of_grad_tendsto
    (asyn_theo_riemannianGrad_tendsto_zero mode d asyn hasyn htree θ hθ V₀) hφ hlim

/-- Distance from the DAA iterates `V(t)` to the set of first-order critical points converges to
zero (`Theorem \ref{asyn_theo}`, `bare_jrnl.tex:957-960`). -/
theorem asyn_theo_infDist_tendsto_zero {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) :
    Tendsto (fun t ↦ Metric.infDist (daaSeq mode d asyn hasyn htree θ hθ V₀ t)
      {Vstar | IsCriticalPoint d.globalMatrix Vstar}) atTop (𝓝 0) :=
  infDist_tendsto_zero_of_grad_tendsto
    (asyn_theo_riemannianGrad_tendsto_zero mode d asyn hasyn htree θ hθ V₀)

/-- General convergence theorem for DAA without requiring entrywise nonnegativity of `M` or
`p > √(2n)`, valid for both continuous parent-copy receipt and active-only buffer updates. -/
theorem asyn_theo_general {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    let Vloc := daaLocalSeq mode d asyn hasyn htree θ hθ V₀
    (∀ j : Fin n, Tendsto (fun t ↦ riemannianGrad d.globalMatrix (V t) j) atTop (𝓝 0)) ∧
    (∀ (Vstar : SphereConfig p n) (φ : ℕ → ℕ),
      Tendsto φ atTop atTop → Tendsto (fun k ↦ V (φ k)) atTop (𝓝 Vstar) →
      IsCriticalPoint d.globalMatrix Vstar) ∧
    Tendsto (fun t ↦ Metric.infDist (V t) {Vstar | IsCriticalPoint d.globalMatrix Vstar})
      atTop (𝓝 0) ∧
    (∀ i : Fin m, ∀ j ∈ d.J i,
      Tendsto (fun t ↦ ‖(Vloc t i j : EuclideanSpace ℝ (Fin p)) -
        (V t j : EuclideanSpace ℝ (Fin p))‖) atTop (𝓝 0)) :=
  ⟨asyn_theo_riemannianGrad_tendsto_zero mode d asyn hasyn htree θ hθ V₀,
   fun _ _ hφ hlim ↦ asyn_theo_limit_point_critical mode d asyn hasyn htree θ hθ V₀ hφ hlim,
   asyn_theo_infDist_tendsto_zero mode d asyn hasyn htree θ hθ V₀,
   fun i _ hj ↦ asyn_theo_consensus mode d asyn hasyn htree θ hθ V₀ i hj⟩

/-- **`Theorem \ref{asyn_theo}` (`bare_jrnl.tex:957-960`)**: under `Assumption \ref{pro_assump}`
through `Assumption \ref{asyn_assump}` and valid asynchronous step sizes `\eqref{asyn_step}`, the
DAA iterates `{V(t)}` and local agent variables `{V^i(t)}` satisfy:
1. every coordinate Riemannian gradient vanishes asymptotically;
2. every subsequential limit point is a first-order critical point of `(\ref{non-convex_pro})`;
3. the distance from `V(t)` to the set of first-order critical points converges to `0`;
4. every local variable `v_j^i(t)` (`j ∈ J_i`) reaches consensus with `v_j(t)`. -/
theorem asyn_theo {m n p : ℕ} (mode : ParentReceiptMode)
    (d : AgentDecomposition m n) (asyn : PartialAsynch d)
    (hpro : AssumptionPro d p) (hasyn : AsynAssump d) (htree : UniqueParentTree d)
    (θ : Fin n → ℝ) (hθ : ValidAsyncStepSize d asyn θ)
    (V₀ : SphereConfig p n) :
    let V := daaSeq mode d asyn hasyn htree θ hθ V₀
    let Vloc := daaLocalSeq mode d asyn hasyn htree θ hθ V₀
    (∀ j : Fin n, Tendsto (fun t ↦ riemannianGrad d.globalMatrix (V t) j) atTop (𝓝 0)) ∧
    (∀ (Vstar : SphereConfig p n) (φ : ℕ → ℕ),
      Tendsto φ atTop atTop → Tendsto (fun k ↦ V (φ k)) atTop (𝓝 Vstar) →
      IsCriticalPoint d.globalMatrix Vstar) ∧
    Tendsto (fun t ↦ Metric.infDist (V t) {Vstar | IsCriticalPoint d.globalMatrix Vstar})
      atTop (𝓝 0) ∧
    (∀ i : Fin m, ∀ j ∈ d.J i,
      Tendsto (fun t ↦ ‖(Vloc t i j : EuclideanSpace ℝ (Fin p)) -
        (V t j : EuclideanSpace ℝ (Fin p))‖) atTop (𝓝 0)) := by
  have hstep := asyn_theo_step_tendsto_zero_of_lower_bound mode d asyn hasyn htree θ hθ V₀
    ⟨-(∑ j : Fin n, ∑ l : Fin n, d.globalMatrix j l),
      fun _ ↦ bmObjective_ge_neg_sum_of_pro hpro _⟩
  have hgrad : ∀ j : Fin n, Tendsto (fun t ↦ riemannianGrad d.globalMatrix
      (daaSeq mode d asyn hasyn htree θ hθ V₀ t) j) atTop (𝓝 0) :=
    asyn_theo_riemannianGrad_tendsto_zero_of_step mode d asyn hasyn htree θ hθ V₀ hstep.1 hstep.2
  exact ⟨hgrad,
    fun _ _ hφ hlim ↦ limit_point_critical_of_grad_tendsto hgrad hφ hlim,
    infDist_tendsto_zero_of_grad_tendsto hgrad,
    fun i _ hj ↦ asyn_theo_consensus_of_gap mode d asyn hasyn htree θ hθ V₀ hstep.2 i hj⟩

end CriticalityAndMainTheorem

end Papers.arxiv_2104_00360
