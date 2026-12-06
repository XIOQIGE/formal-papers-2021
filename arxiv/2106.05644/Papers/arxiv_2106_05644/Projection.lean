module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Zirui Zhou, Anthony
   Man-Cho So, "Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power
   Method", arXiv:2106.05644, https://arxiv.org/abs/2106.05644. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05644.Defs
public import Papers.arxiv_2106_05644.ContractionAndTail
public import PaperLib.Optimization.Combinatorial.MinCostAssignment
public import PaperLib.Optimization.Combinatorial.AssignmentSolver
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Projection Operator, Linear Programming Duality, Perturbation Bound, and Assignment Solver

This module formalizes the structural, variational, perturbation, and algorithmic theory of the
projected-power projection operator `\mathcal{T}` from `arXiv:2106.05644v1` (Wang–Liu–Zhou–So)
under standard Lean axioms:

- **Inner-product reformulation (`lpArgmax`, `mem_ppmProjection_iff_inner`)**: since every
  `H ∈ discreteFeasibleSet n K` has Frobenius norm `√n`, minimizing `‖H - C‖_F` over
  `discreteFeasibleSet n K` is equivalent to maximizing `⟪C, H⟫_ℝ` over `discreteFeasibleSet n K`.
- **Extreme-point equivalence (`extremePoints_clusteringPolytope_eq`, `lemma_form_H_tfae`)**:
  equivalence among `H ∈ discreteFeasibleSet n K`,
  `H ∈ Set.extremePoints ℝ (clusteringPolytope n K)`, and `H ∈ balancedClusteringMatrices n K`
  via total unimodularity of complete bipartite incidence matrices.
- **Linear-program relationship (`ppmProjection_eq_discrete_inter_lpArgmax`,
  `ppmProjection_eq_extremePoints_lpArgmax`, `ppmProjection_eq_lpArgmax_of_subset`)**:
  unconditional identities `ppmProjection C = discreteFeasibleSet n K ∩ lpArgmax C` and
  `ppmProjection C = Set.extremePoints ℝ (lpArgmax C)`, with `ppmProjection C = lpArgmax C`
  whenever `lpArgmax C ⊆ discreteFeasibleSet n K`.
- **Minimum-cost assignment bridge and potentials
  (`mem_ppmProjection_iff_isOptimalAssignment`, `mem_ppmProjection_iff_exists_potentials`)**:
  exact equivalence with minimum-cost balanced `π`-assignments for cost `-C` and explicit
  cluster-potential optimality conditions.
- **Column-permutation equivariance (`mem_ppmProjection_mul_perm_iff`,
  `exists_isPermutationMatrix_mem_ppmProjection_iff`)**: equivariance of `ppmProjection` under
  right multiplication by `K × K` permutation matrices.
- **Unique optimum and Lipschitz-type perturbation bound under a strict block gap
  (`lpArgmax_eq_singleton_of_gap`, `ppmProjection_eq_singleton_of_gap`,
  `ppmProjection_lipschitz_of_gap`)**: when a balanced partition `I` has margin
  `C i k - C i l ≥ δ > 0` for `i ∈ I k` and `k ≠ l`, `lpArgmax C = ppmProjection C = {V}` and
  `‖V - V'‖_F ≤ 2 ‖C - C'‖_F / δ` for every `C'` and `V' ∈ ppmProjection C'`.
- **Constructive `O(K^2 n log n)` projection solver (`solvePpmProjection`,
  `solvePpmProjection_spec`)**: wraps `Optimization.MinCostAssignment.solveFin` on cost `-C`
  with explicit step-count bound `32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1)`.

## Main declarations

- `Papers.arxiv_2106_05644.lpArgmax`, `Papers.arxiv_2106_05644.mem_ppmProjection_iff_inner`
- `Papers.arxiv_2106_05644.extremePoints_clusteringPolytope_eq`,
  `Papers.arxiv_2106_05644.lemma_form_H_tfae`
- `Papers.arxiv_2106_05644.ppmProjection_eq_discrete_inter_lpArgmax`,
  `Papers.arxiv_2106_05644.ppmProjection_eq_extremePoints_lpArgmax`,
  `Papers.arxiv_2106_05644.ppmProjection_zero_ne_lpArgmax_zero`
- `Papers.arxiv_2106_05644.mem_ppmProjection_iff_isOptimalAssignment`,
  `Papers.arxiv_2106_05644.mem_ppmProjection_iff_exists_potentials`
- `Papers.arxiv_2106_05644.mem_ppmProjection_mul_perm_iff`
- `Papers.arxiv_2106_05644.ppmProjection_eq_singleton_of_gap`,
  `Papers.arxiv_2106_05644.ppmProjection_lipschitz_of_gap`
- `Papers.arxiv_2106_05644.solvePpmProjection`,
  `Papers.arxiv_2106_05644.solvePpmProjection_spec`

## Source correspondence

- `PPM.tex`, `\label{lem:LP-cont}`.

## Formalization Notes

- In `\label{prop:LP}` (`PPM.tex`, `\eqref{LP-H}`, `arXiv:2106.05644v1`), the set equality
  `\mathcal{T}(C) = \arg\max\{\langle C, H \rangle : H \in \mathcal{P}\}` does not hold
  literally when the linear program admits multiple optimal vertices:
  `\mathcal{T}(C) ⊆ \mathcal{H}` consists solely of `{0, 1}` matrices, whereas
  `\arg\max_{H \in \mathcal{P}} \langle C, H \rangle` is a convex face of `\mathcal{P}`
  containing all convex combinations of optimal vertices (for instance at `C = 0` for any
  `n, K ≥ 2` with `K ∣ n`, where the constant `(1 / K)` matrix lies in
  `lpArgmax 0 \ ppmProjection 0`; see `ppmProjection_zero_ne_lpArgmax_zero`). The exact
  relations holding unconditionally are `ppmProjection C = discreteFeasibleSet n K ∩ lpArgmax C`
  and `ppmProjection C = Set.extremePoints ℝ (lpArgmax C)`, with `ppmProjection C = lpArgmax C`
  whenever `lpArgmax C ⊆ discreteFeasibleSet n K` (in particular under `\label{lem:LP-cont}`).
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix Optimization.MinCostAssignment Real
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius

/-! ### Linear Objective Equivalence and Polytope Inclusion -/

section LinearObjective

/-- The set of maximizers of the Frobenius inner product `⟪C, H⟫_ℝ` over the balanced
transportation polytope `clusteringPolytope n K`. -/
def lpArgmax {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ) : Set (Matrix (Fin n) (Fin K) ℝ) :=
  {H | H ∈ clusteringPolytope n K ∧ ∀ G ∈ clusteringPolytope n K, ⟪C, G⟫_ℝ ≤ ⟪C, H⟫_ℝ}

/-- Definitional unfolding of `lpArgmax`. -/
theorem lpArgmax_def {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ) :
    lpArgmax C =
      {H | H ∈ clusteringPolytope n K ∧ ∀ G ∈ clusteringPolytope n K, ⟪C, G⟫_ℝ ≤ ⟪C, H⟫_ℝ} := by
  rfl

/-- Membership characterization for `lpArgmax`. -/
@[simp, grind =]
theorem mem_lpArgmax_iff {n K : ℕ} {C H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ lpArgmax C ↔
      H ∈ clusteringPolytope n K ∧ ∀ G ∈ clusteringPolytope n K, ⟪C, G⟫_ℝ ≤ ⟪C, H⟫_ℝ := by
  rfl

/-- Every discrete balanced clustering matrix lies in `clusteringPolytope n K`. -/
theorem discreteFeasibleSet_subset_clusteringPolytope (n K : ℕ) :
    discreteFeasibleSet n K ⊆ clusteringPolytope n K := fun _ hH ↦
  let ⟨hrow, hcol, h01⟩ := mem_discreteFeasibleSet_iff.mp hH
  mem_clusteringPolytope_iff.mpr
    ⟨fun i k ↦ by rcases h01 i k with h | h <;> linarith, hrow, hcol⟩

/-- For every `H ∈ discreteFeasibleSet n K` and `C`,
`‖H - C‖ ^ 2 = n - 2 * ⟪C, H⟫_ℝ + ‖C‖ ^ 2`. -/
theorem norm_sub_sq_eq_of_mem_discreteFeasibleSet {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ}
    (hH : H ∈ discreteFeasibleSet n K) (C : Matrix (Fin n) (Fin K) ℝ) :
    ‖H - C‖ ^ 2 = n - 2 * ⟪C, H⟫_ℝ + ‖C‖ ^ 2 := by
  have hnorm : ‖H‖ ^ 2 = (n : ℝ) := by
    rw [frobenius_norm_of_mem_discreteFeasibleSet hH, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [norm_sub_sq_real, hnorm, real_inner_comm]

/-- Minimizing `‖H - C‖` over `discreteFeasibleSet n K` is equivalent to maximizing `⟪C, H⟫_ℝ`
over `discreteFeasibleSet n K`. -/
theorem mem_ppmProjection_iff_inner {n K : ℕ} {C H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ ppmProjection C ↔
      H ∈ discreteFeasibleSet n K ∧ ∀ G ∈ discreteFeasibleSet n K, ⟪C, G⟫_ℝ ≤ ⟪C, H⟫_ℝ := by
  rw [mem_ppmProjection_iff]
  refine and_congr_right fun hH ↦ forall₂_congr fun G hG ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg (H - C)) (norm_nonneg (G - C)),
    norm_sub_sq_eq_of_mem_discreteFeasibleSet hH C,
    norm_sub_sq_eq_of_mem_discreteFeasibleSet hG C]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end LinearObjective

/-! ### Extreme Points of the Balanced Transportation Polytope -/

section ExtremePoints

/-- The extreme points of `clusteringPolytope n K` are precisely `discreteFeasibleSet n K`. -/
theorem extremePoints_clusteringPolytope_eq (n K : ℕ) :
    Set.extremePoints ℝ (clusteringPolytope n K) = discreteFeasibleSet n K := by
  ext H
  have hcast : (fun _ : Fin K ↦ ((n / K : ℕ) : ℝ)) = fun _ : Fin K ↦ (((n / K : ℕ) : ℤ) : ℝ) :=
    funext fun _ ↦ (Int.cast_natCast (n / K)).symm
  rw [clusteringPolytope_def, hcast,
    Matrix.extremePoints_unitTransportationPolytope_iff (fun _ : Fin K ↦ ((n / K : ℕ) : ℤ)),
    Matrix.mem_transportationPolytope_iff, mem_discreteFeasibleSet_iff]
  simp only [Int.cast_natCast]
  exact ⟨fun ⟨⟨_, hrow, hcol⟩, h01⟩ ↦ ⟨hrow, hcol, h01⟩, fun ⟨hrow, hcol, h01⟩ ↦
    ⟨⟨fun i k ↦ by rcases h01 i k with h | h <;> linarith, hrow, hcol⟩, h01⟩⟩

/-- A matrix lies in `discreteFeasibleSet n K` iff it is an extreme point of
`clusteringPolytope n K`. -/
theorem mem_discreteFeasibleSet_iff_extremePoints {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ discreteFeasibleSet n K ↔ H ∈ Set.extremePoints ℝ (clusteringPolytope n K) := by
  rw [extremePoints_clusteringPolytope_eq]

/-- Three-way equivalence among membership in `discreteFeasibleSet n K`, being an extreme point
of `clusteringPolytope n K`, and membership in `balancedClusteringMatrices n K`. -/
theorem lemma_form_H_tfae {n K : ℕ} (H : Matrix (Fin n) (Fin K) ℝ) :
    [H ∈ discreteFeasibleSet n K,
     H ∈ Set.extremePoints ℝ (clusteringPolytope n K),
     H ∈ balancedClusteringMatrices n K].TFAE := by
  tfae_have 1 ↔ 2 := mem_discreteFeasibleSet_iff_extremePoints
  tfae_have 1 ↔ 3 := by rw [discreteFeasibleSet_eq_balancedClusteringMatrices]
  tfae_finish

end ExtremePoints

/-! ### Minimum-Cost Assignment Bridge and Linear Program Duality -/

section AssignmentAndLinearProgram

/-- Every matrix in `discreteFeasibleSet n K` is the `assignmentMatrix` of a balanced feasible
assignment `f : Fin n → Fin K` with capacities `n / K`. -/
theorem mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment {n K : ℕ}
    {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ discreteFeasibleSet n K ↔
      ∃ f : Fin n → Fin K,
        IsFeasibleAssignment (fun _ ↦ n / K) f ∧ H = assignmentMatrix f := by
  rw [mem_discreteFeasibleSet_iff]
  exact ⟨fun ⟨hrow, hcol, h01⟩ ↦ exists_assignment_eq_of_matrix_zero_one h01 hrow hcol,
    fun ⟨f, hf, hH⟩ ↦ hH ▸ ⟨assignmentMatrix_row_sum f, hf.assignmentMatrix_col_sum,
      assignmentMatrix_zero_or_one f⟩⟩

private theorem inner_assignmentMatrix_eq_neg_cost {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ)
    (f : Fin n → Fin K) :
    ⟪C, (assignmentMatrix f : Matrix (Fin n) (Fin K) ℝ)⟫_ℝ =
      -assignmentCost (fun i k ↦ -C i k) f := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul,
    sum_mul_assignmentMatrix_eq_assignmentCost (fun i k ↦ C i k) f,
    assignmentCost_apply, assignmentCost_apply, Finset.sum_neg_distrib, neg_neg]

private theorem sum_apply_of_isFeasible {n K : ℕ} {f : Fin n → Fin K}
    (hf : IsFeasibleAssignment (fun _ ↦ n / K) f) (w : Fin K → ℝ) :
    ∑ i : Fin n, w (f i) = ∑ k : Fin K, w k * ((n / K : ℕ) : ℝ) := by
  calc
    ∑ i : Fin n, w (f i) = assignmentCost (fun _ k ↦ w k) f := by rw [assignmentCost_apply]
    _ = ∑ i : Fin n, ∑ k : Fin K, w k * assignmentMatrix f i k :=
      (sum_mul_assignmentMatrix_eq_assignmentCost (fun _ k ↦ w k) f).symm
    _ = ∑ k : Fin K, w k * ∑ i : Fin n, assignmentMatrix f i k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ k : Fin K, w k * ((n / K : ℕ) : ℝ) := by simp_rw [hf.assignmentMatrix_col_sum]

/-- `H ∈ ppmProjection C` iff `H` is the `assignmentMatrix` of an optimal balanced assignment for
the negated cost `-C`. -/
theorem mem_ppmProjection_iff_isOptimalAssignment {n K : ℕ} {C H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ ppmProjection C ↔
      ∃ f : Fin n → Fin K,
        IsOptimalAssignment (fun _ ↦ n / K) (fun i k ↦ -C i k) f ∧ H = assignmentMatrix f := by
  rw [mem_ppmProjection_iff_inner]
  constructor
  · rintro ⟨hH, hmax⟩
    obtain ⟨f, hf, rfl⟩ := mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mp hH
    refine ⟨f, isOptimalAssignment_iff.mpr ⟨hf, fun g hg ↦ ?_⟩, rfl⟩
    have hg_mem := mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mpr ⟨g, hg, rfl⟩
    have hle := hmax _ hg_mem
    rw [inner_assignmentMatrix_eq_neg_cost, inner_assignmentMatrix_eq_neg_cost] at hle
    linarith
  · rintro ⟨f, hf_opt, rfl⟩
    obtain ⟨hf, hcost⟩ := isOptimalAssignment_iff.mp hf_opt
    refine ⟨mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mpr ⟨f, hf, rfl⟩,
      fun G hG ↦ ?_⟩
    obtain ⟨g, hg, rfl⟩ := mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mp hG
    have hle := hcost g hg
    rw [inner_assignmentMatrix_eq_neg_cost, inner_assignmentMatrix_eq_neg_cost]
    linarith

/-- Unconditional relationship between `ppmProjection C` and the linear program `lpArgmax C`:
`ppmProjection C = discreteFeasibleSet n K ∩ lpArgmax C`. -/
theorem ppmProjection_eq_discrete_inter_lpArgmax {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ) :
    ppmProjection C = discreteFeasibleSet n K ∩ lpArgmax C := by
  ext H
  simp only [Set.mem_inter_iff, mem_lpArgmax_iff]
  rw [mem_ppmProjection_iff_inner]
  constructor
  · rintro ⟨hH, hmax⟩
    refine ⟨hH, discreteFeasibleSet_subset_clusteringPolytope n K hH, fun G hG ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [show G = H from Matrix.ext fun i ↦ Fin.elim0 i]
    · have hH_bal : H ∈ balancedClusteringMatrices n K := by
        rwa [← discreteFeasibleSet_eq_balancedClusteringMatrices]
      have hdvd : K ∣ n := dvd_of_mem_balancedClusteringMatrices hH_bal
      have hK_pos : 0 < K := Nat.pos_of_ne_zero fun hK0 ↦
        hn_pos.ne' (zero_dvd_iff.mp (hK0 ▸ hdvd))
      have hπ : ∑ _ : Fin K, n / K = n := by simp [Nat.mul_div_cancel' hdvd]
      obtain ⟨hopt, hpot, _⟩ := solveFin_spec hK_pos (fun i k ↦ -C i k) (fun _ ↦ n / K) hπ
      set f := (solveFin n K hK_pos (fun i k ↦ -C i k) (fun _ ↦ n / K)).1
      set v := (solveFin n K hK_pos (fun i k ↦ -C i k) (fun _ ↦ n / K)).2.1
      let w : Fin K → ℝ := fun k ↦ -v k
      let u : Fin n → ℝ := fun i ↦ C i (f i) - w (f i)
      have huw : ∀ i k, C i k ≤ u i + w k := fun i k ↦ by
        have hp := hpot i (f i) k rfl; dsimp [u, w]; linarith
      obtain ⟨hG_nn, hG_row, hG_col⟩ := mem_clusteringPolytope_iff.mp hG
      have hG_le : ⟪C, G⟫_ℝ ≤ ∑ i : Fin n, u i + ∑ k : Fin K, w k * ((n / K : ℕ) : ℝ) := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]
        calc
          ∑ i : Fin n, ∑ k : Fin K, C i k * G i k
              ≤ ∑ i : Fin n, ∑ k : Fin K, (u i + w k) * G i k :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (huw i k) (hG_nn i k)
          _ = ∑ i : Fin n, u i * (∑ k : Fin K, G i k) +
                ∑ k : Fin K, w k * (∑ i : Fin n, G i k) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ i : Fin n, u i + ∑ k : Fin K, w k * ((n / K : ℕ) : ℝ) := by
            simp_rw [hG_row, mul_one, hG_col]
      have hf_mem : (assignmentMatrix f : Matrix (Fin n) (Fin K) ℝ) ∈ discreteFeasibleSet n K :=
        mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mpr ⟨f, hopt.feasible, rfl⟩
      have hf_eq : ⟪C, (assignmentMatrix f : Matrix (Fin n) (Fin K) ℝ)⟫_ℝ =
          ∑ i : Fin n, u i + ∑ k : Fin K, w k * ((n / K : ℕ) : ℝ) := by
        rw [inner_assignmentMatrix_eq_neg_cost, assignmentCost_apply, Finset.sum_neg_distrib,
          neg_neg, ← sum_apply_of_isFeasible hopt.feasible w, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; ring
      exact (hG_le.trans_eq hf_eq.symm).trans (hmax _ hf_mem)
  · rintro ⟨hH, _, hmax⟩
    exact ⟨hH, fun G hG ↦ hmax G (discreteFeasibleSet_subset_clusteringPolytope n K hG)⟩

/-- Whenever `0 < K` and `K ∣ n`, `lpArgmax C` is nonempty. -/
theorem lpArgmax_nonempty {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n)
    (C : Matrix (Fin n) (Fin K) ℝ) :
    (lpArgmax C).Nonempty := by
  obtain ⟨H, hH⟩ := ppmProjection_nonempty hK hdvd C
  rw [ppmProjection_eq_discrete_inter_lpArgmax] at hH
  exact ⟨H, hH.2⟩

/-- `ppmProjection C` equals the set of extreme points of `lpArgmax C`. -/
theorem ppmProjection_eq_extremePoints_lpArgmax {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ) :
    ppmProjection C = Set.extremePoints ℝ (lpArgmax C) := by
  rw [ppmProjection_eq_discrete_inter_lpArgmax, ← extremePoints_clusteringPolytope_eq]
  ext H
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hH_ext, hH_lp⟩
    obtain ⟨_, hH_seg⟩ := mem_extremePoints.mp hH_ext
    exact mem_extremePoints.mpr ⟨hH_lp, fun H₁ hH₁ H₂ hH₂ hseg ↦
      hH_seg H₁ (mem_lpArgmax_iff.mp hH₁).1 H₂ (mem_lpArgmax_iff.mp hH₂).1 hseg⟩
  · intro hH_ext
    obtain ⟨hH_lp, hH_seg⟩ := mem_extremePoints.mp hH_ext
    obtain ⟨hH_poly, hH_max⟩ := mem_lpArgmax_iff.mp hH_lp
    refine ⟨mem_extremePoints.mpr ⟨hH_poly, fun H₁ hH₁ H₂ hH₂ hseg ↦ ?_⟩, hH_lp⟩
    rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
    have hinner : a * ⟪C, H₁⟫_ℝ + b * ⟪C, H₂⟫_ℝ = ⟪C, H⟫_ℝ := by
      rw [← heq, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have habH : a * ⟪C, H⟫_ℝ + b * ⟪C, H⟫_ℝ = ⟪C, H⟫_ℝ := by rw [← add_mul, hab, one_mul]
    have hle₁ := hH_max H₁ hH₁
    have hle₂ := hH_max H₂ hH₂
    have heq₁ : ⟪C, H₁⟫_ℝ = ⟪C, H⟫_ℝ := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle₁ hne) ha
      have := mul_le_mul_of_nonneg_left hle₂ hb.le
      linarith
    have heq₂ : ⟪C, H₂⟫_ℝ = ⟪C, H⟫_ℝ := by
      by_contra hne
      have := mul_le_mul_of_nonneg_left hle₁ ha.le
      have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle₂ hne) hb
      linarith
    exact hH_seg H₁ (mem_lpArgmax_iff.mpr ⟨hH₁, fun G hG ↦ (hH_max G hG).trans_eq heq₁.symm⟩)
      H₂ (mem_lpArgmax_iff.mpr ⟨hH₂, fun G hG ↦ (hH_max G hG).trans_eq heq₂.symm⟩)
      ⟨a, b, ha, hb, hab, heq⟩

/-- Whenever every optimal solution of the linear program lies in `discreteFeasibleSet n K`,
`ppmProjection C = lpArgmax C`. -/
theorem ppmProjection_eq_lpArgmax_of_subset {n K : ℕ} {C : Matrix (Fin n) (Fin K) ℝ}
    (hsub : lpArgmax C ⊆ discreteFeasibleSet n K) :
    ppmProjection C = lpArgmax C := by
  rw [ppmProjection_eq_discrete_inter_lpArgmax]
  exact Set.inter_eq_self_of_subset_right hsub

/-- Counterexample to the literal equality `ppmProjection C = lpArgmax C` when `C` has tied
optimal vertices: for every `n ≥ 2`, `K ≥ 2` with `K ∣ n`, the constant `(1 / K)` matrix lies
in `lpArgmax 0` but not in `ppmProjection 0`. -/
theorem ppmProjection_zero_ne_lpArgmax_zero {n K : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K) (hdvd : K ∣ n) :
    ppmProjection (0 : Matrix (Fin n) (Fin K) ℝ) ≠ lpArgmax (0 : Matrix (Fin n) (Fin K) ℝ) := by
  intro heq
  have hn_pos : 0 < n := lt_of_lt_of_le (by decide) hn
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  let M : Matrix (Fin n) (Fin K) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / (K : ℝ)
  have hM_poly : M ∈ clusteringPolytope n K := by
    refine mem_clusteringPolytope_iff.mpr
      ⟨fun _ _ ↦ by dsimp [M]; positivity, fun _ ↦ by simp [M, mul_inv_cancel₀ hK_ne], fun _ ↦ ?_⟩
    have hm_eq : (n : ℝ) = (K : ℝ) * ((n / K : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    simp only [M, Matrix.of_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hm_eq]; field_simp [hK_ne]
  have hM_lp : M ∈ lpArgmax (0 : Matrix (Fin n) (Fin K) ℝ) :=
    mem_lpArgmax_iff.mpr ⟨hM_poly, fun _ _ ↦ by simp⟩
  rw [← heq, mem_ppmProjection_iff] at hM_lp
  have h01 := (mem_discreteFeasibleSet_iff.mp hM_lp.1).2.2 ⟨0, hn_pos⟩ ⟨0, hK_pos⟩
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hM_pos : 0 < M ⟨0, hn_pos⟩ ⟨0, hK_pos⟩ := by dsimp [M]; positivity
  have hM_lt : M ⟨0, hn_pos⟩ ⟨0, hK_pos⟩ < 1 := by
    dsimp [M]; rw [div_lt_one (by positivity)]; linarith
  rcases h01 with h0 | h1 <;> linarith

/-- Explicit characterization of `ppmProjection C` via balanced partitions and dual cluster
potentials `w : Fin K → ℝ`. -/
theorem mem_ppmProjection_iff_exists_potentials {n K : ℕ} {C H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ ppmProjection C ↔
      ∃ I : Fin K → Finset (Fin n),
        (∀ k l, k ≠ l → Disjoint (I k) (I l)) ∧
        (Finset.univ.biUnion I = Finset.univ) ∧
        (∀ k, (I k).card = n / K) ∧
        (∀ i k, H i k = if i ∈ I k then 1 else 0) ∧
        ∃ w : Fin K → ℝ, ∀ k l, k ≠ l → ∀ i ∈ I k, ∀ j ∈ I l,
          w k - w l ≤ C i k - C i l ∧ C j k - C j l ≤ w k - w l := by
  constructor
  · intro hH
    obtain ⟨f, hf_opt, rfl⟩ := mem_ppmProjection_iff_isOptimalAssignment.mp hH
    have hf : IsFeasibleAssignment (fun _ ↦ n / K) f := hf_opt.feasible
    obtain ⟨v, hv⟩ := (isOptimalAssignment_iff_exists_potentials hf).mp hf_opt
    let I : Fin K → Finset (Fin n) := fun k ↦ Finset.univ.filter fun i ↦ f i = k
    refine ⟨I, fun k l hkl ↦ ?_, by ext i; simp [I], fun k ↦ isFeasibleAssignment_iff.mp hf k,
      fun i k ↦ by simp [I, assignmentMatrix_apply], ⟨fun k ↦ -v k, ?_⟩⟩
    · rw [Finset.disjoint_left]
      intro i hik hil
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hik hil
      exact hkl (hik.symm.trans hil)
    · intro k l _ i hi j hj
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact ⟨by linarith [hv i k l hi], by linarith [hv j l k hj]⟩
  · rintro ⟨I, hdisj, hunion, hcard, hHI, ⟨w, hw⟩⟩
    have hbal : H ∈ balancedClusteringMatrices n K :=
      mem_balancedClusteringMatrices_iff.mpr ⟨I, hdisj, hunion, hcard, hHI⟩
    have hdisc : H ∈ discreteFeasibleSet n K := by
      rwa [discreteFeasibleSet_eq_balancedClusteringMatrices]
    obtain ⟨f, hf, hHf⟩ := mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mp hdisc
    have hmem_I : ∀ i k, f i = k ↔ i ∈ I k := fun i k ↦ by
      have hentry : H i k = assignmentMatrix f i k := congrFun (congrFun hHf i) k
      rw [hHI i k, assignmentMatrix_apply] at hentry
      by_cases h1 : i ∈ I k <;> by_cases h2 : f i = k <;> simp [h1, h2] at hentry ⊢
    refine mem_ppmProjection_iff_isOptimalAssignment.mpr ⟨f, ?_, hHf⟩
    refine (isOptimalAssignment_iff_exists_potentials hf).mpr ⟨fun k ↦ -w k, fun i k l hfk ↦ ?_⟩
    by_cases hkl : k = l
    · subst hkl; linarith
    · have hi : i ∈ I k := (hmem_I i k).mp hfk
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (by rw [hcard l, ← hcard k]; exact Finset.card_pos.mpr ⟨i, hi⟩ : 0 < (I l).card)
      linarith [(hw k l hkl i hi j hj).1]

end AssignmentAndLinearProgram

/-! ### Column-Permutation Equivariance -/

section PermutationEquivariance

private theorem isPermutationMatrix_transpose {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) : Qᵀ.IsPermutationMatrix := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  rw [Matrix.transpose_permMatrix]; exact (Matrix.isPermutationMatrix_def _).mpr ⟨σ⁻¹, rfl⟩

private theorem permMatrix_mul_transpose {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) : Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul,
    inv_mul_cancel, mul_inv_cancel, Matrix.permMatrix_one]
  exact ⟨rfl, rfl⟩

private theorem mem_ppmProjection_mul_perm_of_mem {n K : ℕ} {C H : Matrix (Fin n) (Fin K) ℝ}
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q.IsPermutationMatrix) (hH : H ∈ ppmProjection C) :
    H * Q ∈ ppmProjection (C * Q) := by
  obtain ⟨hH_mem, hH_min⟩ := mem_ppmProjection_iff.mp hH
  refine mem_ppmProjection_iff.mpr ⟨mul_perm_mem_discreteFeasibleSet hH_mem hQ, fun G hG ↦ ?_⟩
  calc
    ‖H * Q - C * Q‖ = ‖H - C‖ := by rw [← Matrix.sub_mul, frobenius_norm_mul_perm _ hQ]
    _ ≤ ‖G * Qᵀ - C‖ :=
      hH_min (G * Qᵀ) (mul_perm_mem_discreteFeasibleSet hG (isPermutationMatrix_transpose hQ))
    _ = ‖G - C * Q‖ := by
      rw [← frobenius_norm_mul_perm (G * Qᵀ - C) hQ, Matrix.sub_mul, Matrix.mul_assoc,
        (permMatrix_mul_transpose hQ).2, Matrix.mul_one]

/-- Right multiplication by any permutation matrix `Q` preserves membership in `ppmProjection`:
`H * Q ∈ ppmProjection (C * Q) ↔ H ∈ ppmProjection C`. -/
theorem mem_ppmProjection_mul_perm_iff {n K : ℕ} {C H : Matrix (Fin n) (Fin K) ℝ}
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q.IsPermutationMatrix) :
    H * Q ∈ ppmProjection (C * Q) ↔ H ∈ ppmProjection C := by
  refine ⟨fun hHQ ↦ ?_, mem_ppmProjection_mul_perm_of_mem hQ⟩
  have h := mem_ppmProjection_mul_perm_of_mem (isPermutationMatrix_transpose hQ) hHQ
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, (permMatrix_mul_transpose hQ).1,
    Matrix.mul_one, Matrix.mul_one] at h

/-- Existential permutation characterization of `ppmProjection`: `H * Q ∈ ppmProjection (C * Q)`
for some permutation matrix `Q` if and only if `H ∈ ppmProjection C`. -/
theorem exists_isPermutationMatrix_mem_ppmProjection_iff {n K : ℕ}
    {C H : Matrix (Fin n) (Fin K) ℝ} :
    (∃ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix ∧ H * Q ∈ ppmProjection (C * Q)) ↔
      H ∈ ppmProjection C :=
  ⟨fun ⟨_, hQ, hHQ⟩ ↦ (mem_ppmProjection_mul_perm_iff hQ).mp hHQ,
    fun hH ↦ ⟨1, (Matrix.isPermutationMatrix_def _).mpr ⟨1, Matrix.permMatrix_one.symm⟩,
      by simpa using hH⟩⟩

end PermutationEquivariance

/-! ### Unique Optimum and Perturbation Bound under a Strict Margin -/

section GapAndPerturbation

/-- Under a strict margin `C i k - C i l ≥ δ > 0` across a balanced partition `I`, the linear
program `lpArgmax C` has the unique solution `Matrix.of fun i k ↦ if i ∈ I k then 1 else 0`. -/
theorem lpArgmax_eq_singleton_of_gap {n K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {C : Matrix (Fin n) (Fin K) ℝ} {I : Fin K → Finset (Fin n)}
    (hdisj : ∀ k l, k ≠ l → Disjoint (I k) (I l))
    (hunion : Finset.univ.biUnion I = Finset.univ)
    (hcard : ∀ k, (I k).card = n / K)
    (hgap : ∀ k l, k ≠ l → ∀ i ∈ I k, δ ≤ C i k - C i l) :
    lpArgmax C = {Matrix.of fun i k ↦ if i ∈ I k then 1 else 0} := by
  let V₀ : Matrix (Fin n) (Fin K) ℝ := Matrix.of fun i k ↦ if i ∈ I k then 1 else 0
  have hV₀_bal : V₀ ∈ balancedClusteringMatrices n K :=
    mem_balancedClusteringMatrices_iff.mpr ⟨I, hdisj, hunion, hcard, fun _ _ ↦ rfl⟩
  have hV₀_poly : V₀ ∈ clusteringPolytope n K :=
    discreteFeasibleSet_subset_clusteringPolytope n K
      ((discreteFeasibleSet_eq_balancedClusteringMatrices n K).symm ▸ hV₀_bal)
  have hrow_bound : ∀ G ∈ clusteringPolytope n K, ∀ k : Fin K, ∀ i ∈ I k,
      δ * (1 - G i k) ≤ ∑ l : Fin K, C i l * V₀ i l - ∑ l : Fin K, C i l * G i l := by
    intro G hG k i hi
    obtain ⟨hG_nn, hG_row, _⟩ := mem_clusteringPolytope_iff.mp hG
    have hV₀_row : ∑ l : Fin K, C i l * V₀ i l = C i k := by
      refine (Finset.sum_eq_single k (fun l _ hlk ↦ ?_)
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans (by simp [V₀, hi])
      simp [V₀, fun hil ↦ (Finset.disjoint_left.mp (hdisj k l hlk.symm)) hi hil]
    have hCik : C i k = ∑ l : Fin K, C i k * G i l := by rw [← Finset.mul_sum, hG_row i, mul_one]
    have h1_sub : 1 - G i k = ∑ l ∈ Finset.univ.erase k, G i l := by
      have hr := hG_row i
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ G i l) (Finset.mem_univ k)] at hr; linarith
    rw [hV₀_row, hCik, ← Finset.sum_sub_distrib, h1_sub, Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun l ↦ C i k * G i l - C i l * G i l)
        (Finset.mem_univ k)]
    simp only [sub_self, zero_add]
    exact Finset.sum_le_sum fun l hl ↦ by
      have hg := hgap k l (Finset.mem_erase.mp hl).1.symm i hi
      nlinarith [hG_nn i l]
  have hentry_le_one : ∀ G ∈ clusteringPolytope n K, ∀ i k, G i k ≤ 1 := fun G hG i k ↦ by
    obtain ⟨hG_nn, hG_row, _⟩ := mem_clusteringPolytope_iff.mp hG
    linarith [Finset.single_le_sum (fun l _ ↦ hG_nn i l) (Finset.mem_univ k), hG_row i]
  have hrow_le : ∀ G ∈ clusteringPolytope n K, ∀ i : Fin n,
      ∑ l : Fin K, C i l * G i l ≤ ∑ l : Fin K, C i l * V₀ i l := fun G hG i ↦ by
    obtain ⟨k, _, hik⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ i)
    nlinarith [hrow_bound G hG k i hik, hentry_le_one G hG i k]
  have hV₀_lp : V₀ ∈ lpArgmax C := by
    refine mem_lpArgmax_iff.mpr ⟨hV₀_poly, fun G hG ↦ ?_⟩
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hrow_le G hG i
  ext G
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hG_lp ↦ ?_, fun hG ↦ hG ▸ hV₀_lp⟩
  obtain ⟨hG_poly, hG_max⟩ := mem_lpArgmax_iff.mp hG_lp
  obtain ⟨hG_nn, hG_row, _⟩ := mem_clusteringPolytope_iff.mp hG_poly
  have hle_V₀ : ⟪C, V₀⟫_ℝ ≤ ⟪C, G⟫_ℝ := hG_max V₀ hV₀_poly
  have hrow_eq : ∀ i : Fin n, ∑ l : Fin K, C i l * V₀ i l = ∑ l : Fin K, C i l * G i l := by
    intro i; by_contra hne
    have hlt_i := lt_of_le_of_ne (hrow_le G hG_poly i) (Ne.symm hne)
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hrow_le G hG_poly j)
      ⟨i, Finset.mem_univ i, hlt_i⟩
    rw [Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul] at hle_V₀
    linarith
  ext i l
  obtain ⟨k, _, hik⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ i)
  have hrb := hrow_bound G hG_poly k i hik
  rw [hrow_eq i, sub_self] at hrb
  have hGik : G i k = 1 := by nlinarith [hentry_le_one G hG_poly i k]
  by_cases hkl : k = l
  · subst hkl; simp [hik, hGik]
  · have hnot : i ∉ I l := fun hil ↦ (Finset.disjoint_left.mp (hdisj k l hkl)) hik hil
    have hpair_le : G i k + G i l ≤ ∑ r : Fin K, G i r := by
      have hsub : ({k, l} : Finset (Fin K)) ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
      simpa [Finset.sum_pair hkl] using
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hG_nn i r
    have hGil : G i l = 0 := by linarith [hG_row i, hG_nn i l]
    simp [hnot, hGil]

/-- Under a strict margin `C i k - C i l ≥ δ > 0` across a balanced partition `I`,
`ppmProjection C = {Matrix.of fun i k ↦ if i ∈ I k then 1 else 0}`. -/
theorem ppmProjection_eq_singleton_of_gap {n K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {C : Matrix (Fin n) (Fin K) ℝ} {I : Fin K → Finset (Fin n)}
    (hdisj : ∀ k l, k ≠ l → Disjoint (I k) (I l))
    (hunion : Finset.univ.biUnion I = Finset.univ)
    (hcard : ∀ k, (I k).card = n / K)
    (hgap : ∀ k l, k ≠ l → ∀ i ∈ I k, δ ≤ C i k - C i l) :
    ppmProjection C = {Matrix.of fun i k ↦ if i ∈ I k then 1 else 0} := by
  have hlp := lpArgmax_eq_singleton_of_gap hδ hdisj hunion hcard hgap
  have hbal : (Matrix.of fun i k ↦ if i ∈ I k then (1 : ℝ) else 0) ∈
      balancedClusteringMatrices n K :=
    mem_balancedClusteringMatrices_iff.mpr ⟨I, hdisj, hunion, hcard, fun _ _ ↦ rfl⟩
  have hdisc : (Matrix.of fun i k ↦ if i ∈ I k then (1 : ℝ) else 0) ∈ discreteFeasibleSet n K :=
    (discreteFeasibleSet_eq_balancedClusteringMatrices n K).symm ▸ hbal
  rw [ppmProjection_eq_lpArgmax_of_subset (hlp ▸ Set.singleton_subset_iff.mpr hdisc), hlp]

/-- Convenience form of `lpArgmax_eq_singleton_of_gap` stated directly on a balanced clustering
matrix `H` and `clusterPartition H`. -/
theorem lpArgmax_eq_singleton_of_clusterPartition_gap {n K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {C H : Matrix (Fin n) (Fin K) ℝ} (hH : H ∈ balancedClusteringMatrices n K)
    (hgap : ∀ k l, k ≠ l → ∀ i ∈ clusterPartition H k, δ ≤ C i k - C i l) :
    lpArgmax C = {H} := by
  obtain ⟨I, hdisj, hunion, hcard, hHI⟩ := mem_balancedClusteringMatrices_iff.mp hH
  have hgap' : ∀ k l, k ≠ l → ∀ i ∈ I k, δ ≤ C i k - C i l := fun k l hkl i hi ↦
    hgap k l hkl i ((clusterPartition_eq_of_spec hHI k).symm ▸ hi)
  rw [lpArgmax_eq_singleton_of_gap hδ hdisj hunion hcard hgap',
    show (Matrix.of fun i k ↦ if i ∈ I k then (1 : ℝ) else 0) = H from
      Matrix.ext fun i k ↦ (hHI i k).symm]

/-- Convenience form of `ppmProjection_eq_singleton_of_gap` stated directly on a balanced
clustering matrix `H` and `clusterPartition H`. -/
theorem ppmProjection_eq_singleton_of_clusterPartition_gap {n K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {C H : Matrix (Fin n) (Fin K) ℝ} (hH : H ∈ balancedClusteringMatrices n K)
    (hgap : ∀ k l, k ≠ l → ∀ i ∈ clusterPartition H k, δ ≤ C i k - C i l) :
    ppmProjection C = {H} := by
  have hlp := lpArgmax_eq_singleton_of_clusterPartition_gap hδ hH hgap
  have hdisc : H ∈ discreteFeasibleSet n K :=
    (discreteFeasibleSet_eq_balancedClusteringMatrices n K).symm ▸ hH
  rw [ppmProjection_eq_lpArgmax_of_subset (hlp ▸ Set.singleton_subset_iff.mpr hdisc), hlp]

private theorem frobenius_norm_sub_sq_eq_sum {n K : ℕ} (A B : Matrix (Fin n) (Fin K) ℝ) :
    ∑ i : Fin n, ∑ k : Fin K, (A i k - B i k) ^ 2 = ‖A - B‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    simp [Matrix.sub_apply, sq]

/-- Lipschitz-type perturbation bound for `ppmProjection`: if `C` satisfies the strict margin
`C i k - C i l ≥ δ > 0` across a balanced partition `I`, then for every `V ∈ ppmProjection C`,
`C'`, and `V' ∈ ppmProjection C'`, `‖V - V'‖ ≤ 2 * ‖C - C'‖ / δ`. -/
theorem ppmProjection_lipschitz_of_gap {n K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {C : Matrix (Fin n) (Fin K) ℝ} {I : Fin K → Finset (Fin n)}
    (hdisj : ∀ k l, k ≠ l → Disjoint (I k) (I l))
    (hunion : Finset.univ.biUnion I = Finset.univ)
    (hcard : ∀ k, (I k).card = n / K)
    (hgap : ∀ k l, k ≠ l → ∀ i ∈ I k, δ ≤ C i k - C i l)
    {V C' V' : Matrix (Fin n) (Fin K) ℝ}
    (hV : V ∈ ppmProjection C) (hV' : V' ∈ ppmProjection C') :
    ‖V - V'‖ ≤ 2 * ‖C - C'‖ / δ := by
  have hV_sing : V = Matrix.of fun i k ↦ if i ∈ I k then 1 else 0 :=
    Set.mem_singleton_iff.mp ((ppmProjection_eq_singleton_of_gap hδ hdisj hunion hcard hgap) ▸ hV)
  obtain ⟨f, hf_opt, hVf⟩ := mem_ppmProjection_iff_isOptimalAssignment.mp hV
  obtain ⟨g, hg_opt, hV'g⟩ := mem_ppmProjection_iff_isOptimalAssignment.mp hV'
  have hf : IsFeasibleAssignment (fun _ ↦ n / K) f := hf_opt.feasible
  have hg : IsFeasibleAssignment (fun _ ↦ n / K) g := hg_opt.feasible
  obtain ⟨v', hv'⟩ := (isOptimalAssignment_iff_exists_potentials hg).mp hg_opt
  let w' : Fin K → ℝ := fun k ↦ -v' k
  have hfi_mem : ∀ i : Fin n, i ∈ I (f i) := fun i ↦ by
    have hentry := congrFun (congrFun (hVf.symm.trans hV_sing) i) (f i)
    simp only [assignmentMatrix_apply, ↓reduceIte, Matrix.of_apply] at hentry
    by_contra hnot; simp [hnot] at hentry
  have hrow_ineq : ∀ i : Fin n,
      (1 / 4 : ℝ) * δ ^ 2 * (∑ k : Fin K, (V i k - V' i k) ^ 2) + δ * (w' (g i) - w' (f i)) ≤
        ∑ k : Fin K, (C i k - C' i k) ^ 2 := by
    intro i
    by_cases hfg : f i = g i
    · have hzero : ∑ k : Fin K, (V i k - V' i k) ^ 2 = 0 := by
        rw [hVf, hV'g]; exact Finset.sum_eq_zero fun k _ ↦ by simp [assignmentMatrix_apply, hfg]
      rw [hzero, hfg, sub_self, mul_zero, mul_zero, add_zero]
      exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    · have hV_row : ∑ k : Fin K, (V i k - V' i k) ^ 2 = 2 := by
        rw [hVf, hV'g]
        have hsub : ({f i, g i} : Finset (Fin K)) ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hfg]; simp [assignmentMatrix_apply, hfg, Ne.symm hfg]; norm_num
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [assignmentMatrix_apply, Ne.symm hk.1, Ne.symm hk.2]
      have hC_pair : (C i (f i) - C' i (f i)) ^ 2 + (C i (g i) - C' i (g i)) ^ 2 ≤
          ∑ k : Fin K, (C i k - C' i k) ^ 2 := by
        have hsub : ({f i, g i} : Finset (Fin K)) ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
        simpa [Finset.sum_pair hfg] using
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ sq_nonneg (C i k - C' i k)
      have hgap_i : δ ≤ C i (f i) - C i (g i) := hgap (f i) (g i) hfg i (hfi_mem i)
      have hpot_i : C' i (f i) - C' i (g i) ≤ w' (f i) - w' (g i) := by
        have hp := hv' i (g i) (f i) rfl; dsimp [w']; linarith
      let a : ℝ := C i (f i) - C' i (f i)
      let b : ℝ := C' i (g i) - C i (g i)
      let y : ℝ := w' (g i) - w' (f i)
      let x : ℝ := a + b - y
      have hx_ge : δ ≤ x := by dsimp [x, a, b, y]; linarith
      have hid : a ^ 2 + (C i (g i) - C' i (g i)) ^ 2 =
          ((1 / 2 : ℝ) * δ ^ 2 + δ * y) + (1 / 2 : ℝ) * (a - b) ^ 2 +
            (1 / 2 : ℝ) * (y + x - δ) ^ 2 + δ * (x - δ) := by dsimp [x, a, b, y]; ring
      have hpair_ge : (1 / 4 : ℝ) * δ ^ 2 * 2 + δ * y ≤
          a ^ 2 + (C i (g i) - C' i (g i)) ^ 2 := by
        rw [hid]
        nlinarith [sq_nonneg (a - b), sq_nonneg (y + x - δ),
          mul_nonneg hδ.le (sub_nonneg.mpr hx_ge)]
      rw [hV_row]; exact hpair_ge.trans hC_pair
  have hw_eq : ∑ i : Fin n, w' (g i) = ∑ i : Fin n, w' (f i) :=
    (sum_apply_of_isFeasible hg w').trans (sum_apply_of_isFeasible hf w').symm
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow_ineq i
  have hlhs_eq : ∑ i : Fin n,
      ((1 / 4 : ℝ) * δ ^ 2 * (∑ k : Fin K, (V i k - V' i k) ^ 2) + δ * (w' (g i) - w' (f i))) =
      (1 / 4 : ℝ) * δ ^ 2 * ‖V - V'‖ ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, frobenius_norm_sub_sq_eq_sum V V',
      ← Finset.mul_sum, Finset.sum_sub_distrib, hw_eq, sub_self, mul_zero, add_zero]
  rw [hlhs_eq, frobenius_norm_sub_sq_eq_sum C C'] at hsum_ineq
  have hsq_le : (δ * ‖V - V'‖) ^ 2 ≤ (2 * ‖C - C'‖) ^ 2 := by nlinarith
  have hmul_le : ‖V - V'‖ * δ ≤ 2 * ‖C - C'‖ := by
    linarith [(sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg _))
      (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq_le]
  exact (le_div_iff₀ hδ).mpr hmul_le

/-- Convenience form of `ppmProjection_lipschitz_of_gap` stated directly on a balanced clustering
matrix `H` and `clusterPartition H`. -/
theorem ppmProjection_lipschitz_of_clusterPartition_gap {n K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {C H : Matrix (Fin n) (Fin K) ℝ} (hH : H ∈ balancedClusteringMatrices n K)
    (hgap : ∀ k l, k ≠ l → ∀ i ∈ clusterPartition H k, δ ≤ C i k - C i l)
    {V C' V' : Matrix (Fin n) (Fin K) ℝ}
    (hV : V ∈ ppmProjection C) (hV' : V' ∈ ppmProjection C') :
    ‖V - V'‖ ≤ 2 * ‖C - C'‖ / δ := by
  obtain ⟨I, hdisj, hunion, hcard, hHI⟩ := mem_balancedClusteringMatrices_iff.mp hH
  exact ppmProjection_lipschitz_of_gap hδ hdisj hunion hcard
    (fun k l hkl i hi ↦ hgap k l hkl i ((clusterPartition_eq_of_spec hHI k).symm ▸ hi)) hV hV'

end GapAndPerturbation

/-! ### Constructive `O(K^2 n log n)` Projection Solver -/

section ProjectionSolver

/-- Constructive solver for `ppmProjection C`, reducing to
`Optimization.MinCostAssignment.solveFin` with cost `-C` and uniform capacities `n / K`, returning
`(H, clusterPotentials, stepCount)`. -/
noncomputable def solvePpmProjection {n K : ℕ} (hK : 0 < K) (C : Matrix (Fin n) (Fin K) ℝ) :
    Matrix (Fin n) (Fin K) ℝ × (Fin K → ℝ) × ℕ :=
  let res := solveFin n K hK (fun i k ↦ -C i k) (fun _ ↦ n / K)
  (assignmentMatrix res.1, fun k ↦ -res.2.1 k, res.2.2)

/-- Definitional unfolding of `solvePpmProjection`. -/
theorem solvePpmProjection_def {n K : ℕ} (hK : 0 < K) (C : Matrix (Fin n) (Fin K) ℝ) :
    solvePpmProjection hK C =
      let res := solveFin n K hK (fun i k ↦ -C i k) (fun _ ↦ n / K)
      (assignmentMatrix res.1, fun k ↦ -res.2.1 k, res.2.2) := by
  rfl

/-- Correctness and `O(K^2 n log n)` step-count guarantee for `solvePpmProjection`: when `0 < K`
and `K ∣ n`, `(solvePpmProjection hK C).1 ∈ ppmProjection C` and the step count is at most
`32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1)`. -/
theorem solvePpmProjection_spec {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n)
    (C : Matrix (Fin n) (Fin K) ℝ) :
    let sol := solvePpmProjection hK C
    sol.1 ∈ ppmProjection C ∧ sol.2.2 ≤ 32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) := by
  obtain ⟨hopt, _, hsteps⟩ := solveFin_spec hK (fun i k ↦ -C i k) (fun _ ↦ n / K)
    (by simp [Nat.mul_div_cancel' hdvd])
  rw [solvePpmProjection_def]
  exact ⟨mem_ppmProjection_iff_isOptimalAssignment.mpr ⟨_, hopt, rfl⟩, hsteps⟩

/-- Dual-potential certificate returned by `solvePpmProjection`: when `0 < K` and `K ∣ n`, for
every row `i` assigned to community `k` (`sol.1 i k = 1`) and every `l`,
`sol.2.1 k - sol.2.1 l ≤ C i k - C i l`. -/
theorem solvePpmProjection_potentials {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n)
    (C : Matrix (Fin n) (Fin K) ℝ) {i : Fin n} {k : Fin K}
    (hik : (solvePpmProjection hK C).1 i k = 1) (l : Fin K) :
    (solvePpmProjection hK C).2.1 k - (solvePpmProjection hK C).2.1 l ≤ C i k - C i l := by
  obtain ⟨_, hpot, _⟩ := solveFin_spec hK (fun i k ↦ -C i k) (fun _ ↦ n / K)
    (by simp [Nat.mul_div_cancel' hdvd])
  rw [solvePpmProjection_def] at hik ⊢; dsimp only at hik ⊢
  rw [assignmentMatrix_apply] at hik
  have hfk : (solveFin n K hK (fun i k ↦ -C i k) (fun _ ↦ n / K)).1 i = k := by
    by_contra hne; simp [hne] at hik
  linarith [hpot i k l hfk]

end ProjectionSolver

end Papers.arxiv_2106_05644
