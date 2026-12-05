module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid B. Sokolinsky, Irina M.
   Sokolinskaya, "FRaGenLP: A Generator of Random Linear Programming Problems for Cluster
   Computing Systems", arXiv:2105.10384 (v1), https://arxiv.org/abs/2105.10384, DOI:
   https://doi.org/10.1007/978-3-030-81691-9_12. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10384.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import Papers.arxiv_2105_10384.Geometry
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Support Polytope Optimality, Inner-Ball Containment, and Compactness for FRaGenLP

Polytope geometry and optimality theorems for the FRaGenLP random linear programming generator in
`EuclideanSpace ℝ (Fin n)`:

- Coordinate and list characterizations of the support polytope `(1)`
  (`mem_supportFeasible_iff_coords`, `mem_supportFeasible_iff_list`), and hypercube-vertex
  cut-off characterization (`topCorner_not_mem_supportFeasible`,
  `hypercubeVertex_mem_supportFeasible`).
- Unique optimality of `supportMaximizer n α = (α, ..., α, α / 2)` when `d = 0`
  (`support_lp_unique_optimal`, formula `(5)`), plus counterexamples for all `n ≥ 2`
  (`not_isOptimal_supportMaximizer_reversedObjective_of_two_le`,
  `not_isOptimal_supportMaximizer_reversedObjective`) refuting the reversed objective indexing
  in the pseudocode of Algorithms 1 and 2 (lines 160 and 201).
- Containment of the inner hypersphere `Metric.closedBall (center n α) ρ` inside the support
  polytope and generated feasible region (`closedBall_subset_supportFeasible`,
  `closedBall_subset_feasibleSet_of_accepted`).
- Convex-polyhedrality (`isConvexPolyhedron_supportFeasible`, `isConvexPolyhedron_feasibleSet`),
  convexity, closedness, boundedness, compactness, and attainment of an optimal solution for every
  generated linear program (`convex_feasibleSet`, `isCompact_feasibleSet`,
  `exists_isOptimal_of_accepted`).
- General pairwise dissimilarity of the `2 * n + 1` support constraints
  (`supportConstraintsList_pairwiseDissimilar`,
  `supportConstraintsList_pairwiseDissimilar_of_le_seven_tenths`,
  `supportConstraintsList_pairwiseDissimilar_one`).

## Main declarations

- `Papers.arxiv_2105_10384.mem_supportFeasible_iff_coords`: coordinate characterization of the
  support polytope `(1)`.
- `Papers.arxiv_2105_10384.topCorner_not_mem_supportFeasible`,
  `Papers.arxiv_2105_10384.hypercubeVertex_mem_supportFeasible`: hypercube-vertex cut-off
  characterization of the support polytope (Section 5, line 318).
- `Papers.arxiv_2105_10384.support_lp_unique_optimal`: existence and uniqueness of the optimal
  solution `x̄ = (α, ..., α, α / 2)` when `d = 0` (formula `(5)`).
- `Papers.arxiv_2105_10384.not_isOptimal_supportMaximizer_reversedObjective_of_two_le`,
  `Papers.arxiv_2105_10384.not_isOptimal_supportMaximizer_reversedObjective`: counterexample
  for all `n ≥ 2` showing `supportMaximizer n α` is not optimal under the reversed pseudocode
  indexing `c_j = θ * (j + 1)`.
- `Papers.arxiv_2105_10384.center_mem_feasibleSet_of_accepted`,
  `Papers.arxiv_2105_10384.closedBall_subset_supportFeasible`,
  `Papers.arxiv_2105_10384.closedBall_subset_supportFeasible_of_three_le`,
  `Papers.arxiv_2105_10384.closedBall_subset_feasibleSet_of_accepted`,
  `Papers.arxiv_2105_10384.closedBall_subset_feasibleSet_of_accepted_of_three_le`: center
  feasibility and inner-hypersphere containment in generated linear programs.
- `Papers.arxiv_2105_10384.isConvexPolyhedron_supportFeasible`,
  `Papers.arxiv_2105_10384.isConvexPolyhedron_feasibleSet`,
  `Papers.arxiv_2105_10384.convex_feasibleSet`,
  `Papers.arxiv_2105_10384.isCompact_feasibleSet`,
  `Papers.arxiv_2105_10384.exists_isOptimal_of_nonempty_of_isCompact`,
  `Papers.arxiv_2105_10384.exists_isOptimal_of_accepted`: polyhedrality, convexity, compactness,
  and optimal solution existence.
- `Papers.arxiv_2105_10384.supportConstraintsList_pairwiseDissimilar`,
  `Papers.arxiv_2105_10384.supportConstraintsList_pairwiseDissimilar_of_le_seven_tenths`,
  `Papers.arxiv_2105_10384.supportConstraintsList_pairwiseDissimilar_one`: pairwise dissimilarity
  of `supportConstraintsList n α` for `n ≥ 2` and `n = 1`.

## Source correspondence

Formalizes Section 2 (``, formulas `(1)`--`(5)` and inner-hypersphere
feasibility, lines 63--150) and Section 5 (lines 318--319) of Leonid B. Sokolinsky and Irina M.
Sokolinskaya, *FRaGenLP: A Generator of Random Linear Programming Problems for Cluster Computing
Systems*, `arXiv:2105.10384v1` (`21_CCIS-LPP_Generator.tex`).

## Formalization notes

In `21_CCIS-LPP_Generator.tex`, Algorithm 1 Step 5 (line 160) and Algorithm 2 Master Step 5
(line 201) write `for j = n ... 1 do c_j := θ · j`, assigning `c_j` in increasing order instead of
the decreasing vector `c = θ(n, n - 1, ..., 1)` in formula `(3)` (line 82). Theorem
`not_isOptimal_supportMaximizer_reversedObjective_of_two_le` verifies for every `n ≥ 2`, `α > 0`,
and `θ > 0` that `supportMaximizer n α` is not optimal for the reversed vector; see
`Papers/arxiv_2105_10384/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2105_10384

open scoped RealInnerProductSpace

noncomputable section

/-! ### Support Polytope Characterization and Unique `d = 0` Maximizer -/

private theorem inner_single_one {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single j (1 : ℝ), x⟫ = x j := by
  rw [PiLp.inner_apply]; simp [EuclideanSpace.single]

private theorem inner_ones_vec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), x⟫ = ∑ j : Fin n, x j := by
  rw [PiLp.inner_apply]; simp

/-- Coordinate characterization of the support polytope `(1)`: `x ∈ supportFeasible n α` if and
only if `0 ≤ x_j ≤ α` for all `j` and `∑ j, x_j ≤ (n - 1) * α + α / 2`. -/
theorem mem_supportFeasible_iff_coords (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ supportFeasible n α ↔
      (∀ j : Fin n, 0 ≤ x j ∧ x j ≤ α) ∧
        ∑ j : Fin n, x j ≤ ((n : ℝ) - 1) * α + α / 2 := by
  rw [mem_supportFeasible_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩, fun ⟨hcoord, hsum⟩ i ↦ ?_⟩
  · have hi := h ⟨j.val + n, by omega⟩
    rw [supportConstraint_def] at hi; split_ifs at hi with h1 h2
    · dsimp at h1; omega
    · rw [inner_neg_left, inner_single_one] at hi
      have hidx : (⟨j.val + n - n, by omega⟩ : Fin n) = j := by ext; dsimp; omega
      rw [hidx] at hi; linarith
    · dsimp at h2; omega
  · have hi := h ⟨j.val, by omega⟩
    rw [supportConstraint_def] at hi; split_ifs at hi with h1 h2
    · rw [inner_single_one] at hi; exact hi
    · dsimp at h1; omega
    · dsimp at h1; omega
  · have hi := h ⟨2 * n, by omega⟩
    rw [supportConstraint_def] at hi; split_ifs at hi with h1 h2
    · dsimp at h1; omega
    · dsimp at h2; omega
    · rw [inner_ones_vec] at hi; exact hi
  · rw [supportConstraint_def]; split_ifs with h1 h2
    · rw [inner_single_one]; exact (hcoord ⟨i.val, h1⟩).2
    · rw [inner_neg_left, inner_single_one]; linarith [(hcoord ⟨i.val - n, by omega⟩).1]
    · rw [inner_ones_vec]; exact hsum

/-- List-membership characterization of `supportFeasible n α` in terms of
`supportConstraintsList n α`. -/
theorem mem_supportFeasible_iff_list (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ supportFeasible n α ↔
      ∀ p ∈ supportConstraintsList n α, ⟪p.1, x⟫ ≤ p.2 := by
  rw [mem_supportFeasible_iff, supportConstraintsList_def]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

/-- For `n > 0` and `α > 0`, the bounding hypercube center `h = (α / 2, ..., α / 2)` belongs to
the support polytope `supportFeasible n α`. -/
theorem center_mem_supportFeasible {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    center n α ∈ supportFeasible n α := by
  rw [mem_supportFeasible_iff_coords]
  refine ⟨fun _ ↦ by rw [center_apply]; constructor <;> linarith, ?_⟩
  simp only [center_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private theorem sum_supportMaximizer {n : ℕ} (α : ℝ) (hn : 0 < n) :
    ∑ j : Fin n, supportMaximizer n α j = ((n : ℝ) - 1) * α + α / 2 := by
  let j₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hj₀ : supportMaximizer n α j₀ = α / 2 := by
    rw [supportMaximizer_apply, ite_eq_right_iff.mpr (by dsimp [j₀]; omega)]
  have herase : ∑ j ∈ Finset.univ.erase j₀, supportMaximizer n α j = ((n : ℝ) - 1) * α := by
    have hterm : ∀ j ∈ Finset.univ.erase j₀, supportMaximizer n α j = α := by
      intro j hj
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rw [supportMaximizer_apply, ite_eq_left_iff.mpr]
      have hval : j.val ≠ n - 1 := fun hv ↦ hne (Fin.ext hv)
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hj₀, herase, add_comm]

/-- For `n > 0` and `α > 0`, the candidate point `x̄ = (α, ..., α, α / 2)` belongs to
`supportFeasible n α`. -/
theorem supportMaximizer_mem_supportFeasible {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    supportMaximizer n α ∈ supportFeasible n α := by
  rw [mem_supportFeasible_iff_coords]
  refine ⟨fun j ↦ ?_, (sum_supportMaximizer α hn).le⟩
  rw [supportMaximizer_apply]; split_ifs <;> constructor <;> linarith

/-- For `0 < α`, the corner point `(α, ..., α)` is cut off by the `(2 * n + 1)`-st support
inequality (and for `0 < n`, this is the hypercube vertex farthest from the origin; Section 5,
line 318 of `arXiv:2105.10384v1`). -/
theorem topCorner_not_mem_supportFeasible {n : ℕ} {α : ℝ} (hα : 0 < α) :
    WithLp.toLp 2 (fun _ : Fin n ↦ α) ∉ supportFeasible n α := by
  intro hmem
  have hsum := ((mem_supportFeasible_iff_coords n α _).mp hmem).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith

/-- For `0 < α`, every vertex `v ∈ {0, α}^n` of the bounding hypercube `[0, α]^n` other than
the farthest vertex `(α, ..., α)` (i.e., having at least one zero coordinate) belongs to
`supportFeasible n α` (Section 5, line 318 of `arXiv:2105.10384v1`). -/
theorem hypercubeVertex_mem_supportFeasible {n : ℕ} {α : ℝ} (hα : 0 < α)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ∀ j : Fin n, v j = 0 ∨ v j = α)
    (hzero : ∃ j : Fin n, v j = 0) :
    v ∈ supportFeasible n α := by
  rw [mem_supportFeasible_iff_coords]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases hv j with h0 | ha
    · rw [h0]; exact ⟨le_rfl, hα.le⟩
    · rw [ha]; exact ⟨hα.le, le_rfl⟩
  · obtain ⟨j₀, hj₀⟩ := hzero
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ j₀), hj₀, zero_add]
    have herase : ∑ j ∈ Finset.univ.erase j₀, v j ≤ ((n : ℝ) - 1) * α := by
      calc
        ∑ j ∈ Finset.univ.erase j₀, v j ≤ ∑ _ ∈ Finset.univ.erase j₀, α :=
          Finset.sum_le_sum fun j _ ↦ by
            rcases hv j with h0 | ha
            · linarith
            · exact ha.le
        _ = ((n : ℝ) - 1) * α := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (Nat.succ_le_of_lt j₀.pos), Nat.cast_one]
    linarith

private theorem coeff_mul_diff_ge {n : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ supportFeasible n α) (j : Fin n) :
    supportMaximizer n α j - x j ≤
      ((n - j.val : ℕ) : ℝ) * (supportMaximizer n α j - x j) := by
  have hcoord := ((mem_supportFeasible_iff_coords n α x).mp hx).1 j
  rw [supportMaximizer_apply]; split_ifs with hlt
  · have hdiff : 0 ≤ α - x j := sub_nonneg.mpr hcoord.2
    have hc : (1 : ℝ) ≤ ((n - j.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - j.val)
    nlinarith
  · have heq : n - j.val = 1 := by omega
    rw [heq]; simp

private theorem weighted_diff_eq {n : ℕ} (α θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    objectiveVal n θ (supportMaximizer n α) - objectiveVal n θ x =
      θ * ∑ j : Fin n, ((n - j.val : ℕ) : ℝ) * (supportMaximizer n α j - x j) := by
  rw [objectiveVal_eq_sum, objectiveVal_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For `n > 0` and `θ > 0`, every feasible point `x ∈ supportFeasible n α` satisfies
`objectiveVal n θ x ≤ objectiveVal n θ (supportMaximizer n α)`. -/
theorem objectiveVal_le_supportMaximizer {n : ℕ} {α θ : ℝ} (hn : 0 < n)
    (hθ : 0 < θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ supportFeasible n α) :
    objectiveVal n θ x ≤ objectiveVal n θ (supportMaximizer n α) := by
  rw [← sub_nonneg, weighted_diff_eq]
  refine mul_nonneg hθ.le ?_
  calc
    (0 : ℝ) ≤ ∑ j : Fin n, (supportMaximizer n α j - x j) := by
      rw [Finset.sum_sub_distrib, sum_supportMaximizer α hn, sub_nonneg]
      exact ((mem_supportFeasible_iff_coords n α x).mp hx).2
    _ ≤ ∑ j : Fin n, ((n - j.val : ℕ) : ℝ) * (supportMaximizer n α j - x j) :=
      Finset.sum_le_sum fun j _ ↦ coeff_mul_diff_ge hx j

/-- For `n > 0` and `θ > 0`, any point `x ∈ supportFeasible n α` achieving objective value at least
`objectiveVal n θ (supportMaximizer n α)` must equal `supportMaximizer n α`. -/
theorem eq_supportMaximizer_of_objectiveVal_ge {n : ℕ} {α θ : ℝ} (hn : 0 < n)
    (hθ : 0 < θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ supportFeasible n α)
    (hopt : objectiveVal n θ (supportMaximizer n α) ≤ objectiveVal n θ x) :
    x = supportMaximizer n α := by
  have hsum_le : ∑ j : Fin n, ((n - j.val : ℕ) : ℝ) * (supportMaximizer n α j - x j) ≤ 0 := by
    have hsub := sub_nonpos.mpr hopt
    rw [weighted_diff_eq] at hsub
    exact nonpos_of_mul_nonpos_right hsub hθ
  have hdiff_nonneg : 0 ≤ ∑ j : Fin n, (supportMaximizer n α j - x j) := by
    rw [Finset.sum_sub_distrib, sum_supportMaximizer α hn, sub_nonneg]
    exact ((mem_supportFeasible_iff_coords n α x).mp hx).2
  have hsum_eq :
      ∑ j : Fin n, ((n - j.val : ℕ) : ℝ) * (supportMaximizer n α j - x j) =
        ∑ j : Fin n, (supportMaximizer n α j - x j) :=
    le_antisymm (hsum_le.trans hdiff_nonneg)
      (Finset.sum_le_sum fun j _ ↦ coeff_mul_diff_ge hx j)
  have hzero_term : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ((n - j.val : ℕ) : ℝ) * (supportMaximizer n α j - x j) -
        (supportMaximizer n α j - x j) = 0 := by
    rw [← Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (coeff_mul_diff_ge hx j),
      Finset.sum_sub_distrib, sub_eq_zero]
    exact hsum_eq
  have hinit : ∀ j : Fin n, j.val + 1 < n → x j = supportMaximizer n α j := by
    intro j hj
    have hz := hzero_term j (Finset.mem_univ j)
    have hfac : (((n - j.val : ℕ) : ℝ) - 1) * (supportMaximizer n α j - x j) = 0 := by linarith
    have hpos : (0 : ℝ) < ((n - j.val : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((n - j.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - j.val)
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  have hsum_zero : ∑ j : Fin n, (supportMaximizer n α j - x j) = 0 :=
    le_antisymm (hsum_eq ▸ hsum_le) hdiff_nonneg
  let j₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hsum_zero
  have herase_zero : ∑ j ∈ Finset.univ.erase j₀, (supportMaximizer n α j - x j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hval : j.val ≠ n - 1 := fun hv ↦ hne (Fin.ext hv)
      linarith [hinit j (by omega)]
  rw [herase_zero, add_zero] at hsum_zero
  ext j; by_cases hlt : j.val + 1 < n
  · exact hinit j hlt
  · have heq : j = j₀ := by ext; dsimp [j₀]; omega
    subst heq; linarith

/-- Unique optimality for `d = 0` (formula `(5)` in `arXiv:2105.10384v1`): when only the
`2 * n + 1` support constraints are present, `supportMaximizer n α = (α, ..., α, α / 2)` is the
unique optimal solution. -/
theorem support_lp_unique_optimal {n : ℕ} {α θ : ℝ} (hn : 0 < n) (hα : 0 < α) (hθ : 0 < θ) :
    let lp : LinearProgram n := ⟨supportConstraintsList n α, objectiveVec n θ⟩
    lp.isOptimal (supportMaximizer n α) ∧ ∀ x, lp.isOptimal x → x = supportMaximizer n α := by
  intro lp
  have hfeas_iff : ∀ x, x ∈ lp.feasibleSet ↔ x ∈ supportFeasible n α := fun x ↦ by
    rw [lp.mem_feasibleSet_iff, mem_supportFeasible_iff_list]
  have hmax_mem := (hfeas_iff _).mpr (supportMaximizer_mem_supportFeasible hn hα)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [lp.isOptimal_def]
    refine ⟨hmax_mem, fun y hy ↦ ?_⟩
    rw [← objectiveVal_def, ← objectiveVal_def]
    exact objectiveVal_le_supportMaximizer hn hθ ((hfeas_iff y).mp hy)
  · rw [lp.isOptimal_def] at hx
    have hge := hx.2 (supportMaximizer n α) hmax_mem
    rw [← objectiveVal_def, ← objectiveVal_def] at hge
    exact eq_supportMaximizer_of_objectiveVal_ge hn hθ ((hfeas_iff x).mp hx.1) hge

/-- Counterexample for the reversed objective indexing `c_j = θ * (j + 1)` in Algorithm 1 Step 5
(line 160) and Algorithm 2 Master Step 5 (line 201) of `arXiv:2105.10384v1`: for every `n ≥ 2`,
`α > 0`, and `θ > 0`, swapping the last two coordinates of `supportMaximizer n α` produces a
feasible point `y` with `⟪cRev, y⟫ - ⟪cRev, supportMaximizer n α⟫ = θ * (α / 2) > 0`, so
`supportMaximizer n α` is not optimal for the reversed objective vector. -/
theorem not_isOptimal_supportMaximizer_reversedObjective_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    let cRev : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun j : Fin n ↦ θ * ((j.val + 1 : ℕ) : ℝ))
    let lpRev : LinearProgram n := ⟨supportConstraintsList n α, cRev⟩
    ¬ lpRev.isOptimal (supportMaximizer n α) := by
  intro cRev lpRev hopt
  let j₂ : Fin n := ⟨n - 2, by omega⟩
  let j₁ : Fin n := ⟨n - 1, by omega⟩
  have hj_ne : j₂ ≠ j₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [j₂, j₁] at hv; omega
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ if j = j₂ then α / 2 else α)
  have hy_apply (j : Fin n) : y j = if j = j₂ then α / 2 else α := rfl
  have hy_j₂ : y j₂ = α / 2 := by rw [hy_apply]; simp
  have hy_ne {j : Fin n} (hj : j ≠ j₂) : y j = α := by rw [hy_apply]; simp [hj]
  have hy_mem : y ∈ lpRev.feasibleSet := by
    rw [lpRev.mem_feasibleSet_iff, ← mem_supportFeasible_iff_list, mem_supportFeasible_iff_coords]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hy_apply]; split_ifs <;> constructor <;> linarith
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂), hy_j₂]
      have hterm : ∀ j ∈ Finset.univ.erase j₂, y j = α :=
        fun j hj ↦ hy_ne (Finset.mem_erase.mp hj).1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j₂), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
  have hle : ⟪cRev, y⟫ ≤ ⟪cRev, supportMaximizer n α⟫ :=
    ((lpRev.isOptimal_def _).mp hopt).2 y hy_mem
  have hdiff : ⟪cRev, y⟫ - ⟪cRev, supportMaximizer n α⟫ = θ * (α / 2) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
    simp_rw [show ∀ j : Fin n,
        inner ℝ (cRev j) (y j) - inner ℝ (cRev j) (supportMaximizer n α j) =
          cRev j * (y j - supportMaximizer n α j) from fun j ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂),
      ← Finset.add_sum_erase (Finset.univ.erase j₂) _
        (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₂).erase j₁,
        cRev j * (y j - supportMaximizer n α j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne₁ : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        have hne₂ : j ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hmxj : supportMaximizer n α j = α := by
          rw [supportMaximizer_apply]; split_ifs with h
          · rfl
          · exact False.elim (hne₁ (Fin.ext (by dsimp [j₁]; omega)))
        rw [hy_ne hne₂, hmxj, sub_self, mul_zero]
    have hc₂ : cRev j₂ = θ * ((n : ℝ) - 1) := by
      change θ * ((j₂.val + 1 : ℕ) : ℝ) = θ * ((n : ℝ) - 1)
      have : j₂.val + 1 = n - 1 := by dsimp [j₂]; omega
      rw [this, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hmx₂ : supportMaximizer n α j₂ = α := by
      rw [supportMaximizer_apply]; split_ifs with h
      · rfl
      · dsimp [j₂] at h; omega
    have hc₁ : cRev j₁ = θ * (n : ℝ) := by
      change θ * ((j₁.val + 1 : ℕ) : ℝ) = θ * (n : ℝ)
      have : j₁.val + 1 = n := by dsimp [j₁]; omega
      rw [this]
    have hmx₁ : supportMaximizer n α j₁ = α / 2 := by
      rw [supportMaximizer_apply]; split_ifs with h
      · dsimp [j₁] at h; omega
      · rfl
    rw [hrest, add_zero, hc₂, hy_j₂, hmx₂, hc₁, hy_ne hj_ne.symm, hmx₁]
    ring
  have hpos : 0 < θ * (α / 2) := by positivity
  linarith

/-- Counterexample for the reversed objective indexing `c_j = θ * (j + 1)` in Algorithm 1 Step 5
(line 160) and Algorithm 2 Master Step 5 (line 201) of `arXiv:2105.10384v1`: for `n = 2`, `α > 0`,
and `θ > 0`, `supportMaximizer 2 α` is not optimal for the reversed objective vector. -/
theorem not_isOptimal_supportMaximizer_reversedObjective {α θ : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) :
    let cRev : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun j : Fin 2 ↦ θ * ((j.val + 1 : ℕ) : ℝ))
    let lpRev : LinearProgram 2 := ⟨supportConstraintsList 2 α, cRev⟩
    ¬ lpRev.isOptimal (supportMaximizer 2 α) :=
  not_isOptimal_supportMaximizer_reversedObjective_of_two_le (by omega) hα hθ

/-! ### Inner-Ball Containment, Convexity, Compactness, and Optimal Existence -/

/-- If `lp.constraints = supportConstraintsList n α ++ randomCs` and every constraint in `randomCs`
satisfies `acceptRandomConstraint n α θ ρ`, then `center n α ∈ lp.feasibleSet` (so
`lp.feasibleSet` is nonempty). -/
theorem center_mem_feasibleSet_of_accepted {n : ℕ} {α θ ρ : ℝ}
    (hn : 0 < n) (hα : 0 < α) (lp : LinearProgram n)
    (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (hcons : lp.constraints = supportConstraintsList n α ++ randomCs)
    (hacc : ∀ p ∈ randomCs, acceptRandomConstraint n α θ ρ p.1 p.2) :
    center n α ∈ lp.feasibleSet := by
  rw [lp.mem_feasibleSet_iff, hcons]; intro p hp
  rcases List.mem_append.mp hp with hpS | hpR
  · exact (mem_supportFeasible_iff_list n α (center n α)).mp
      (center_mem_supportFeasible hn hα) p hpS
  · exact ((acceptRandomConstraint_def n α θ ρ p.1 p.2).mp (hacc p hpR)).1

/-- Inner-hypersphere containment in the support polytope: whenever `ρ ≤ α / 2` and
`ρ * √n ≤ (n - 1) * (α / 2)`, the entire closed ball `Metric.closedBall (center n α) ρ` lies
inside `supportFeasible n α`. -/
theorem closedBall_subset_supportFeasible {n : ℕ} {α ρ : ℝ}
    (hρ_half : ρ ≤ α / 2) (hρ_sum : ρ * Real.sqrt n ≤ ((n : ℝ) - 1) * (α / 2)) :
    Metric.closedBall (center n α) ρ ⊆ supportFeasible n α := by
  intro x hx
  have hnorm_sub : ‖x - center n α‖ ≤ ρ := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hx
  rw [mem_supportFeasible_iff_coords]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hcoord : |x j - α / 2| ≤ ρ := by
      have h1 : |x j - α / 2| ≤ ‖x - center n α‖ := by
        rw [← center_apply n α j, ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x - center n α) j
      exact h1.trans hnorm_sub
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hcoord.trans hρ_half)
    exact ⟨by linarith, by linarith⟩
  · rcases Nat.eq_zero_or_pos n with rfl | _hn
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero,
        zero_sub] at hρ_sum ⊢
      linarith
    · set ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      have hnorm_ones : ‖ones‖ = Real.sqrt n := by
        rw [EuclideanSpace.norm_eq]
        simp [ones]
      have hdiff_sum : ∑ j : Fin n, x j - (n : ℝ) * (α / 2) = ⟪ones, x - center n α⟫ := by
        rw [inner_ones_vec]
        simp only [PiLp.sub_apply, center_apply, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcs : ⟪ones, x - center n α⟫ ≤ ρ * Real.sqrt n := by
        calc
          ⟪ones, x - center n α⟫ ≤ ‖ones‖ * ‖x - center n α‖ :=
            real_inner_le_norm ones (x - center n α)
          _ = Real.sqrt n * ‖x - center n α‖ := by rw [hnorm_ones]
          _ ≤ Real.sqrt n * ρ := mul_le_mul_of_nonneg_left hnorm_sub (Real.sqrt_nonneg _)
          _ = ρ * Real.sqrt n := mul_comm _ _
      linarith

/-- Inner-hypersphere containment in the generated feasible region (Section 2, line 150 and
Section 5, line 319 of `arXiv:2105.10384v1`): if `0 ≤ ρ`, `ρ ≤ α / 2`,
`ρ * √n ≤ (n - 1) * (α / 2)`, `lp.constraints = supportConstraintsList n α ++ randomCs`, and
every constraint in `randomCs` satisfies `acceptRandomConstraint n α θ ρ`, then
`Metric.closedBall (center n α) ρ ⊆ lp.feasibleSet`. -/
theorem closedBall_subset_feasibleSet_of_accepted {n : ℕ} {α θ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ_half : ρ ≤ α / 2)
    (hρ_sum : ρ * Real.sqrt n ≤ ((n : ℝ) - 1) * (α / 2))
    (lp : LinearProgram n) (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (hcons : lp.constraints = supportConstraintsList n α ++ randomCs)
    (hacc : ∀ p ∈ randomCs, acceptRandomConstraint n α θ ρ p.1 p.2) :
    Metric.closedBall (center n α) ρ ⊆ lp.feasibleSet := by
  intro x hx
  rw [lp.mem_feasibleSet_iff, hcons]
  intro p hp
  rcases List.mem_append.mp hp with hpS | hpR
  · exact (mem_supportFeasible_iff_list n α x).mp
      (closedBall_subset_supportFeasible hρ_half hρ_sum hx) p hpS
  · exact closedBall_subset_halfspace_of_accept hρ (hacc p hpR) hx

private theorem mul_sqrt_le_pred_mul_half {n : ℕ} {α ρ : ℝ}
    (hn : 3 ≤ n) (hρ : 0 ≤ ρ) (hρ_half : ρ ≤ α / 2) :
    ρ * Real.sqrt n ≤ ((n : ℝ) - 1) * (α / 2) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt n ≤ (n : ℝ) - 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc
    ρ * Real.sqrt n ≤ (α / 2) * ((n : ℝ) - 1) :=
      mul_le_mul hρ_half hsqrt (Real.sqrt_nonneg _) (by linarith)
    _ = ((n : ℝ) - 1) * (α / 2) := mul_comm _ _

/-- Inner-hypersphere containment in the support polytope for `n ≥ 3`: whenever `0 ≤ ρ` and
`ρ ≤ α / 2`, the bound `ρ * √n ≤ (n - 1) * (α / 2)` holds automatically, so
`Metric.closedBall (center n α) ρ ⊆ supportFeasible n α`. -/
theorem closedBall_subset_supportFeasible_of_three_le {n : ℕ} {α ρ : ℝ}
    (hn : 3 ≤ n) (hρ : 0 ≤ ρ) (hρ_half : ρ ≤ α / 2) :
    Metric.closedBall (center n α) ρ ⊆ supportFeasible n α :=
  closedBall_subset_supportFeasible hρ_half (mul_sqrt_le_pred_mul_half hn hρ hρ_half)

/-- Inner-hypersphere containment in the generated feasible region for `n ≥ 3`: whenever `0 ≤ ρ`,
`ρ ≤ α / 2`, `lp.constraints = supportConstraintsList n α ++ randomCs`, and every constraint in
`randomCs` satisfies `acceptRandomConstraint n α θ ρ`, `Metric.closedBall (center n α) ρ` is
contained in `lp.feasibleSet`. -/
theorem closedBall_subset_feasibleSet_of_accepted_of_three_le {n : ℕ} {α θ ρ : ℝ}
    (hn : 3 ≤ n) (hρ : 0 ≤ ρ) (hρ_half : ρ ≤ α / 2)
    (lp : LinearProgram n) (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (hcons : lp.constraints = supportConstraintsList n α ++ randomCs)
    (hacc : ∀ p ∈ randomCs, acceptRandomConstraint n α θ ρ p.1 p.2) :
    Metric.closedBall (center n α) ρ ⊆ lp.feasibleSet :=
  closedBall_subset_feasibleSet_of_accepted hρ hρ_half
    (mul_sqrt_le_pred_mul_half hn hρ hρ_half) lp randomCs hcons hacc

/-- Any linear program containing `supportConstraintsList n α` has feasible set contained in
`supportFeasible n α`. -/
theorem feasibleSet_subset_supportFeasible {n : ℕ} {α : ℝ} (lp : LinearProgram n)
    (hsupp : ∀ p ∈ supportConstraintsList n α, p ∈ lp.constraints) :
    lp.feasibleSet ⊆ supportFeasible n α := by
  intro x hx; rw [mem_supportFeasible_iff_list]
  exact fun p hp ↦ (lp.mem_feasibleSet_iff x).mp hx p (hsupp p hp)

private def constraintAffine {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  (innerSL ℝ p.1).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) p.2

private theorem constraintAffine_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    constraintAffine p x = ⟪p.1, x⟫ - p.2 := by
  simp [constraintAffine]

/-- The support polytope `supportFeasible n α` is a convex polyhedron. -/
theorem isConvexPolyhedron_supportFeasible (n : ℕ) (α : ℝ) :
    TauCeti.IsConvexPolyhedron (supportFeasible n α) := by
  have heq : supportFeasible n α =
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin (2 * n + 1), constraintAffine (supportConstraint n α i) x ≤ 0} := by
    ext x
    simp [mem_supportFeasible_iff, constraintAffine_apply]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- The feasible set of any linear program is a convex polyhedron. -/
theorem isConvexPolyhedron_feasibleSet {n : ℕ} (lp : LinearProgram n) :
    TauCeti.IsConvexPolyhedron lp.feasibleSet := by
  have heq : lp.feasibleSet =
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin lp.constraints.length, constraintAffine lp.constraints[i] x ≤ 0} := by
    ext x
    simp only [lp.mem_feasibleSet_iff, Set.mem_ofPred_eq, constraintAffine_apply, sub_nonpos,
      List.forall_mem_iff_getElem]
    exact ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- The feasible set of any linear program is convex. -/
theorem convex_feasibleSet {n : ℕ} (lp : LinearProgram n) :
    Convex ℝ lp.feasibleSet :=
  (isConvexPolyhedron_feasibleSet lp).convex

/-- The feasible set of any linear program is closed. -/
theorem isClosed_feasibleSet {n : ℕ} (lp : LinearProgram n) :
    IsClosed lp.feasibleSet :=
  (isConvexPolyhedron_feasibleSet lp).isClosed

/-- For `α > 0`, `supportFeasible n α` is contained in the closed ball of radius `α * √n`
centered at the origin. -/
theorem supportFeasible_subset_closedBall {n : ℕ} {α : ℝ} (hα : 0 < α) :
    supportFeasible n α ⊆ Metric.closedBall 0 (α * Real.sqrt n) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hcoord := ((mem_supportFeasible_iff_coords n α x).mp hx).1
  have hsum : ∑ j : Fin n, ‖x j‖ ^ 2 ≤ (n : ℝ) * α ^ 2 := by
    calc
      ∑ j : Fin n, ‖x j‖ ^ 2 ≤ ∑ _ : Fin n, α ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hcoord j).1, (hcoord j).2]
      _ = (n : ℝ) * α ^ 2 := by simp
  calc
    Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) ≤ Real.sqrt ((n : ℝ) * α ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * Real.sqrt (α ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) (α ^ 2)
    _ = α * Real.sqrt n := by rw [Real.sqrt_sq hα.le, mul_comm]

/-- For `α > 0`, `supportFeasible n α` is bounded. -/
theorem isBounded_supportFeasible {n : ℕ} {α : ℝ} (hα : 0 < α) :
    Bornology.IsBounded (supportFeasible n α) :=
  Metric.isBounded_closedBall.subset (supportFeasible_subset_closedBall hα)

/-- For `α > 0`, the feasible set of any linear program containing `supportConstraintsList n α`
is compact. -/
theorem isCompact_feasibleSet {n : ℕ} {α : ℝ} (hα : 0 < α) (lp : LinearProgram n)
    (hsupp : ∀ p ∈ supportConstraintsList n α, p ∈ lp.constraints) :
    IsCompact lp.feasibleSet :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 (α * Real.sqrt n))
    (isClosed_feasibleSet lp)
    ((feasibleSet_subset_supportFeasible lp hsupp).trans (supportFeasible_subset_closedBall hα))

/-- Any linear program with a nonempty compact feasible set attains an optimal solution. -/
theorem exists_isOptimal_of_nonempty_of_isCompact {n : ℕ} (lp : LinearProgram n)
    (hne : lp.feasibleSet.Nonempty) (hcomp : IsCompact lp.feasibleSet) :
    ∃ x : EuclideanSpace ℝ (Fin n), lp.isOptimal x := by
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪lp.objective, x⟫)
      lp.feasibleSet :=
    (Continuous.inner continuous_const continuous_id).continuousOn
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨x, (lp.isOptimal_def x).mpr ⟨hx, fun y hy ↦ hmax hy⟩⟩

/-- Existence of an optimal solution for any FRaGenLP-generated linear program: if `0 < n`,
`0 < α`, `lp.constraints = supportConstraintsList n α ++ randomCs`, and every constraint in
`randomCs` satisfies `acceptRandomConstraint n α θ ρ`, then `lp` attains an optimal solution. -/
theorem exists_isOptimal_of_accepted {n : ℕ} {α θ ρ : ℝ}
    (hn : 0 < n) (hα : 0 < α) (lp : LinearProgram n)
    (randomCs : List (EuclideanSpace ℝ (Fin n) × ℝ))
    (hcons : lp.constraints = supportConstraintsList n α ++ randomCs)
    (hacc : ∀ p ∈ randomCs, acceptRandomConstraint n α θ ρ p.1 p.2) :
    ∃ x : EuclideanSpace ℝ (Fin n), lp.isOptimal x :=
  exists_isOptimal_of_nonempty_of_isCompact lp
    ⟨center n α, center_mem_feasibleSet_of_accepted hn hα lp randomCs hcons hacc⟩
    (isCompact_feasibleSet hα lp fun p hp ↦ by
      rw [hcons]; exact List.mem_append_left randomCs hp)

/-! ### Pairwise Dissimilarity of Support Constraints -/

private theorem sqrt_two_sub_sqrt_two_le_parallelMeasure {n : ℕ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hdot : ⟪(‖a₁‖⁻¹) • a₁, (‖a₂‖⁻¹) • a₂⟫ ≤ Real.sqrt 2 / 2) :
    Real.sqrt (2 - Real.sqrt 2) ≤ parallelMeasure a₁ a₂ := by
  have hu : ∀ {v : EuclideanSpace ℝ (Fin n)}, v ≠ 0 → ‖(‖v‖⁻¹) • v‖ = 1 := fun hv ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hsq : 2 - Real.sqrt 2 ≤ ‖(‖a₁‖⁻¹) • a₁ - (‖a₂‖⁻¹) • a₂‖ ^ 2 := by
    rw [norm_sub_pow_two_real, hu ha₁, hu ha₂]; linarith
  rw [parallelMeasure_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

private theorem inner_single_one_single_one_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫ = 0 := by
  rw [inner_single_one]; simp [EuclideanSpace.single, hjk]

private theorem inner_single_one_single_one_nonneg {n : ℕ} (j k : Fin n) :
    0 ≤ ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫ := by
  rw [inner_single_one]; simp only [EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> norm_num

private theorem norm_ones_vec (n : ℕ) :
    ‖WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))‖ = Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]; simp

private theorem supportConstraint_fst_cases {n : ℕ} (α : ℝ) (i : Fin (2 * n + 1)) :
    (∃ h : i.val < n, (supportConstraint n α i).1 = EuclideanSpace.single ⟨i.val, h⟩ 1) ∨
    (∃ _ : n ≤ i.val, ∃ h2 : i.val < 2 * n,
      (supportConstraint n α i).1 = -EuclideanSpace.single ⟨i.val - n, by omega⟩ 1) ∨
    (i.val = 2 * n ∧
      (supportConstraint n α i).1 = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) := by
  have hi := i.isLt
  rw [supportConstraint_def]; split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨by omega, rfl⟩)

/-- For every `n ≥ 2` and any `α, sMin : ℝ`, the `2 * n + 1` support constraints in
`supportConstraintsList n α` are pairwise dissimilar whenever `lMax ≤ √(2 - √2)`. -/
theorem supportConstraintsList_pairwiseDissimilar {n : ℕ} (hn : 2 ≤ n) (α sMin : ℝ)
    {lMax : ℝ} (hl : lMax ≤ Real.sqrt (2 - Real.sqrt 2)) :
    PairwiseDissimilar lMax sMin (supportConstraintsList n α) := by
  rw [pairwiseDissimilar_def, supportConstraintsList_def, List.pairwise_ofFn]
  intro i j hij hlike
  rw [likeConstraint_def] at hlike
  have hpm : parallelMeasure (supportConstraint n α i).1 (supportConstraint n α j).1 <
      Real.sqrt (2 - Real.sqrt 2) := hlike.1.trans_le hl
  have hne_single : ∀ k : Fin n, EuclideanSpace.single k (1 : ℝ) ≠ 0 := fun k ↦ by
    rw [← norm_ne_zero_iff]; simp
  have hne_ones : WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_ones_vec]
    exact Real.sqrt_ne_zero'.mpr (by exact_mod_cast (by omega : 0 < n))
  have hinv_sqrt_le : (Real.sqrt n)⁻¹ ≤ Real.sqrt 2 / 2 := by
    have h2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; rw [Real.sq_sqrt (by norm_num)]
    rw [← h2]; exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast hn))
  have hij' : i.val < j.val := hij
  have hge : Real.sqrt (2 - Real.sqrt 2) ≤
      parallelMeasure (supportConstraint n α i).1 (supportConstraint n α j).1 := by
    rcases supportConstraint_fst_cases α i with ⟨hi1, hai⟩ | ⟨hi1, hi2, hai⟩ | ⟨hi2, _⟩
    · rw [hai]
      rcases supportConstraint_fst_cases α j with ⟨hj1, haj⟩ | ⟨hj1, hj2, haj⟩ | ⟨_, haj⟩
      · rw [haj]
        refine sqrt_two_sub_sqrt_two_le_parallelMeasure (hne_single _) (hne_single _) ?_
        simp only [PiLp.norm_single, norm_one, inv_one, one_smul]
        rw [inner_single_one_single_one_ne (fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega)]; positivity
      · rw [haj]
        refine sqrt_two_sub_sqrt_two_le_parallelMeasure (hne_single _)
          (neg_ne_zero.mpr (hne_single _)) ?_
        simp only [norm_neg, PiLp.norm_single, norm_one, inv_one, one_smul, inner_neg_right]
        have hnn := inner_single_one_single_one_nonneg ⟨i.val, hi1⟩ ⟨j.val - n, by omega⟩
        have hpos : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
        linarith
      · rw [haj]
        refine sqrt_two_sub_sqrt_two_le_parallelMeasure (hne_single _) hne_ones ?_
        simp only [PiLp.norm_single, norm_one, inv_one, one_smul, norm_ones_vec, inner_smul_right]
        rw [inner_single_one]; simpa only [mul_one] using hinv_sqrt_le
    · rw [hai]
      rcases supportConstraint_fst_cases α j with ⟨hj1, _⟩ | ⟨hj1, hj2, haj⟩ | ⟨_, haj⟩
      · omega
      · rw [haj]
        refine sqrt_two_sub_sqrt_two_le_parallelMeasure (neg_ne_zero.mpr (hne_single _))
          (neg_ne_zero.mpr (hne_single _)) ?_
        simp only [norm_neg, PiLp.norm_single, norm_one, inv_one, one_smul, inner_neg_neg]
        rw [inner_single_one_single_one_ne (fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega)]; positivity
      · rw [haj]
        refine sqrt_two_sub_sqrt_two_le_parallelMeasure (neg_ne_zero.mpr (hne_single _))
          hne_ones ?_
        simp only [norm_neg, PiLp.norm_single, norm_one, inv_one, one_smul, norm_ones_vec,
          inner_neg_left, inner_smul_right]
        rw [inner_single_one]
        have hinv_nn : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
        have hpos : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
        linarith
    · omega
  linarith

/-- For every `n ≥ 2` and any `α, sMin : ℝ`, the `2 * n + 1` support constraints in
`supportConstraintsList n α` are pairwise dissimilar whenever `lMax ≤ 7 / 10`. -/
theorem supportConstraintsList_pairwiseDissimilar_of_le_seven_tenths {n : ℕ} (hn : 2 ≤ n)
    (α sMin : ℝ) {lMax : ℝ} (hl : lMax ≤ 7 / 10) :
    PairwiseDissimilar lMax sMin (supportConstraintsList n α) := by
  have hsqrt2 : Real.sqrt 2 ≤ 151 / 100 := by
    have hsq : Real.sqrt 2 ^ 2 ≤ (151 / 100 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact supportConstraintsList_pairwiseDissimilar hn α sMin
    (hl.trans (Real.le_sqrt_of_sq_le (by linarith)))

/-- In dimension `n = 1`, the three support constraints in `supportConstraintsList 1 α` are
pairwise dissimilar whenever `lMax ≤ 2` and `sMin ≤ |α| / 2`. -/
theorem supportConstraintsList_pairwiseDissimilar_one {α sMin lMax : ℝ}
    (hl : lMax ≤ 2) (hs : sMin ≤ |α| / 2) :
    PairwiseDissimilar lMax sMin (supportConstraintsList 1 α) := by
  rw [pairwiseDissimilar_def, supportConstraintsList_def, List.pairwise_ofFn]
  intro i j hij
  have hij' : i.val < j.val := hij
  have h0 : supportConstraint 1 α ⟨0, by decide⟩ = (EuclideanSpace.single 0 1, α) := by
    rw [supportConstraint_def]; simp
  have h1 : supportConstraint 1 α ⟨1, by decide⟩ = (-EuclideanSpace.single 0 1, 0) := by
    rw [supportConstraint_def]; simp
  have h2 : supportConstraint 1 α ⟨2, by decide⟩ = (EuclideanSpace.single 0 1, α / 2) := by
    rw [supportConstraint_def]; split_ifs with ha hb
    · dsimp at ha; omega
    · dsimp at hb; omega
    · exact Prod.ext (by ext k; fin_cases k; simp [EuclideanSpace.single]) (by ring)
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  have hpar_opp : parallelMeasure (EuclideanSpace.single (0 : Fin 1) 1)
      (-EuclideanSpace.single (0 : Fin 1) 1) = 2 := by
    simp only [parallelMeasure_def, norm_neg, he0_norm, inv_one, one_smul, sub_neg_eq_add]
    rw [← two_smul ℝ, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he0_norm, mul_one]
  fin_cases i <;> fin_cases j <;> (try exact absurd hij' (by decide))
  · rw [h0, h1]; intro hlike; rw [likeConstraint_def] at hlike
    have hp := hlike.1; rw [hpar_opp] at hp; linarith
  · rw [h0, h2]; intro hlike; rw [likeConstraint_def] at hlike
    have hc := hlike.2; rw [closenessMeasure_def, he0_norm, div_one, div_one] at hc
    rw [show α - α / 2 = α / 2 by ring, abs_div] at hc; norm_num at hc; linarith
  · rw [h1, h2]; intro hlike; rw [likeConstraint_def] at hlike
    have hp := hlike.1; rw [parallelMeasure_symm, hpar_opp] at hp; linarith

end

end Papers.arxiv_2105_10384
