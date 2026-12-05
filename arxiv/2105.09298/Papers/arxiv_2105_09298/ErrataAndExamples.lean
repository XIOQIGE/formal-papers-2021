/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, "Distributed
   algorithms for the least square solution of linear equations", arXiv:2105.09298,
   https://arxiv.org/abs/2105.09298. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09298.HeterogeneousCase1
public import Papers.arxiv_2105_09298.HeterogeneousCase2
public import Papers.arxiv_2105_09298.Homogeneous

import Mathlib.Tactic.FinCases

/-!
# Numerical Example (`\eqref{s1}`), Joint Non-Vacuity Witnesses, and Source Discrepancies

1. **Overdetermined simulation system (`distributed_solver_TAC_v4.tex:418-425, 616-631`)**:
   Verifies `simA`, `simB`, unsolvability (`¬ ∃ x, simA *ᵥ x = simB`), exact least-squares
   solution `simXStar`, and joint non-vacuity of the hypotheses of all three main convergence
   results (`Homogeneous`, `HeterogeneousCase1`, and `HeterogeneousCase2`) on genuine
   non-degenerate partitions of `\eqref{s1}`.
2. **Source discrepancy counterexamples (strictly under standard Lean axioms)**:
   - `\eqref{11}` (`distributed_solver_TAC_v4.tex:386`): `(3,3)` block `-\hat{A}\tilde{L}_c`
     differs from `\eqref{10}` and admits an eigenvalue `7 > 0`.
   - `distributed_solver_TAC_v4.tex:394`: omits symmetry of `L₁, L₂` (asymmetric `L₁` with
     `v ⬝ᵥ (L₁ *ᵥ v) ≥ 0` admits purely imaginary eigenvalue `i`) while printing `Y` as PSD
     (whereas arbitrary non-PSD/rectangular `Y` satisfies the spectral conclusion).
   - `distributed_solver_TAC_v4.tex:504, 513-516, 744` (`\eqref{b8}`, Appendix C): swapped
     `\hat{L}`/`\hat{L}_{\mathbb{G}}` breaks cluster-consensus kernel vectors; `A_i \tilde{y}_i^*`
     breaks relative to `A_i^T \tilde{y}_i^* = 0`.
   - `distributed_solver_TAC_v4.tex:594` (`\eqref{a8}`): `(3,2)` block `\Gamma \hat{A}` disagrees
     with `\eqref{a7}` and `\eqref{B1.3}` (`\Gamma \hat{A}^T`).
   - `distributed_solver_TAC_v4.tex:732-734` (Appendix B): homogeneous partitions allow
     distinct row graphs `G_R 0 ≠ G_R 1`, unlike Case 1's single outer graph `\mathbb{G}`.
-/

namespace Papers.arxiv_2105_09298

public section

open Filter Matrix SimpleGraph
open scoped Topology Kronecker

/-! ### Overdetermined Simulation System (`\eqref{s1}`) and Joint Non-Vacuity Witnesses -/

section SimulationAndNonVacuity

/-- Coefficient matrix `A ∈ ℝ^{4×3}` from the simulation example `\eqref{s1}`
(`distributed_solver_TAC_v4.tex:419-423`). -/
def simA : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2  | 0, 2 => 1
    | 1, 0 => 2 | 1, 1 => -1 | 1, 2 => -1
    | 2, 0 => 1 | 2, 1 => -2 | 2, 2 => 4
    | 3, 0 => 2 | 3, 1 => 2  | 3, 2 => -2

/-- Right-hand side vector `b = [3, 2, 1, 2]ᵀ` from `\eqref{s1}`
(`distributed_solver_TAC_v4.tex:423`). -/
def simB : Fin 4 → ℝ
  | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 2

/-- Exact rational least-squares solution `x* = [449/397, 982/1985, 594/1985]ᵀ`
(`≈ [1.1310, 0.4947, 0.2992]ᵀ`) of `\eqref{s1}` (`distributed_solver_TAC_v4.tex:425`). -/
noncomputable def simXStar : Fin 3 → ℝ
  | 0 => 449 / 397 | 1 => 982 / 1985 | 2 => 594 / 1985

/-- The simulation system `simA *ᵥ x = simB` (`\eqref{s1}`) has no exact solution. -/
theorem simA_mulVec_ne_simB : ¬ ∃ x : Fin 3 → ℝ, simA *ᵥ x = simB := by
  rintro ⟨x, hx⟩
  let w : Fin 4 → ℝ := fun i ↦ match i with | 0 => 24 | 1 => 22 | 2 => -14 | 3 => -27
  have hcol : simAᵀ *ᵥ w = 0 := by
    ext j
    fin_cases j <;> simp [simA, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hdot0 : w ⬝ᵥ (simA *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hcol, zero_dotProduct]
  have hdot48 : w ⬝ᵥ simB = 48 := by
    simp [w, simB, dotProduct, Fin.sum_univ_four]; norm_num
  rw [hx, hdot48] at hdot0
  norm_num at hdot0

/-- `simXStar` is a least-squares solution of `simA *ᵥ x = simB` (`\eqref{s1}`). -/
theorem simXStar_isLeastSquares : IsLeastSquaresVector simA simB simXStar := by
  rw [lemma1_isLeastSquaresVector_iff_normal_eq]
  ext j
  fin_cases j <;>
    simp [simA, simB, simXStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three] <;>
    norm_num

/-- `simA` has full column rank (`LinearMap.ker simA.mulVecLin = ⊥`). -/
theorem simA_ker_eq_bot : LinearMap.ker simA.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  simp only [simA, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
    Pi.zero_apply] at h0 h1 h2 h3
  ext j
  fin_cases j <;> simp <;> linarith

/-- `simXStar` is the unique least-squares solution of `simA *ᵥ x = simB` (`\eqref{s1}`). -/
theorem simXStar_unique (x : Fin 3 → ℝ) (hx : IsLeastSquaresVector simA simB x) :
    x = simXStar :=
  isLeastSquaresVector_unique_of_ker_eq_bot simA_ker_eq_bot hx simXStar_isLeastSquares

/-- Numerical approximation `simXStar ≈ [1.1310, 0.4947, 0.2992]ᵀ`
(`distributed_solver_TAC_v4.tex:425`). -/
theorem simXStar_approx :
    |simXStar 0 - 1131 / 1000| < 1 / 10000 ∧
      |simXStar 1 - 4947 / 10000| < 1 / 10000 ∧
      |simXStar 2 - 2992 / 10000| < 1 / 10000 := by
  simp [simXStar]
  norm_num

/-- Row-wise partition of `simB` placing `simB i` on agent `(i, 0)` and `0` elsewhere. -/
def simHomogBPart : Fin 4 → Fin 3 → ℝ := fun i j ↦ if j = 0 then simB i else 0

private lemma simHomogBPart_sum (i : Fin 4) : ∑ j : Fin 3, simHomogBPart i j = simB i := by
  simp [simHomogBPart]

private lemma topSimpleGraph_connected (k : ℕ) [NeZero k] :
    (⊤ : SimpleGraph (Fin k)).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨0, fun v ↦ by
      by_cases hv : v = 0
      · subst hv; rfl
      · exact SimpleGraph.Adj.reachable (Ne.symm hv)⟩

/-- Joint non-vacuity and solvability-verification witness for the homogeneous algorithm on the
overdetermined `4×3` system `\eqref{s1}` (`distributed_solver_TAC_v4.tex:418-425`). -/
theorem homog_sim_joint_nonvacuity :
    let G_R : Fin 4 → SimpleGraph (Fin 3) := fun _ ↦ ⊤
    let G_c : Fin 3 → SimpleGraph (Fin 4) := fun _ ↦ ⊤
    HomogAssumption1 G_R G_c ∧
      ∃ x ξ z : ℝ → Fin 4 → Fin 3 → ℝ,
        IsHomogSol simA simHomogBPart G_R G_c x ξ z ∧ (∀ i j, ξ 0 i j = 0) ∧
        ∃ xStar : Fin 3 → ℝ,
          xStar = simXStar ∧
          IsLeastSquaresVector simA simB xStar ∧
          Tendsto x atTop (𝓝 (fun _ j ↦ xStar j)) ∧
          ¬ Tendsto (homogOutput simA simHomogBPart x ξ) atTop (𝓝 0) := by
  let G_R : Fin 4 → SimpleGraph (Fin 3) := fun _ ↦ ⊤
  let G_c : Fin 3 → SimpleGraph (Fin 4) := fun _ ↦ ⊤
  have hAssump : HomogAssumption1 G_R G_c :=
    homogAssumption1_iff.2 ⟨fun _ ↦ topSimpleGraph_connected 3, fun _ ↦ topSimpleGraph_connected 4⟩
  obtain ⟨x, ξ, z, hsol, _, _, hξ0⟩ :=
    exists_homogSol_of_init simA simHomogBPart G_R G_c 0 0
  obtain ⟨xStar, hxStar, htend, _, hexact⟩ :=
    thm1_homogeneous_convergence simA simHomogBPart simB G_R G_c hAssump simHomogBPart_sum hsol
      hξ0
  have hxEq : xStar = simXStar := simXStar_unique xStar hxStar
  have hno_exact : simA *ᵥ xStar ≠ simB := fun h ↦ simA_mulVec_ne_simB ⟨xStar, h⟩
  refine ⟨hAssump, x, ξ, z, hsol, hξ0, xStar, hxEq, hxStar, htend, fun hy ↦ hno_exact (hexact.2 hy)⟩

/-- Column-block widths `n_i = 1` for the Case 1 partition of `\eqref{s1}`. -/
abbrev simCase1NBlk : Fin 3 → ℕ | 0 => 1 | 1 => 1 | 2 => 1

/-- Cluster agent counts `(3, 2, 3)` for the Case 1 partition of `\eqref{s1}`. -/
abbrev simCase1CSub : Fin 3 → ℕ | 0 => 3 | 1 => 2 | 2 => 3

/-- Sub-block row heights `m_{ij}` for the Case 1 partition of `\eqref{s1}`. -/
abbrev simCase1MSub : ∀ i : Fin 3, Fin (simCase1CSub i) → ℕ
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 1
  | 1, 0 => 2 | 1, 1 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 1

/-- Column-block assembly equivalence for the Case 1 partition of `\eqref{s1}`. -/
def simCase1ColEquiv : (Σ i : Fin 3, Fin (simCase1NBlk i)) ≃ Fin 3 where
  toFun p := p.1
  invFun
    | 0 => ⟨0, 0⟩
    | 1 => ⟨1, 0⟩
    | 2 => ⟨2, 0⟩
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Forward row flattening for the Case 1 partition of `\eqref{s1}`. -/
def simCase1RowFwd : ∀ i : Fin 3, (Σ j : Fin (simCase1CSub i), Fin (simCase1MSub i j)) → Fin 4
  | 0, ⟨0, 0⟩ => 0
  | 0, ⟨1, 0⟩ => 1
  | 0, ⟨1, 1⟩ => 2
  | 0, ⟨2, 0⟩ => 3
  | 1, ⟨0, 0⟩ => 0
  | 1, ⟨0, 1⟩ => 1
  | 1, ⟨1, 0⟩ => 2
  | 1, ⟨1, 1⟩ => 3
  | 2, ⟨0, 0⟩ => 0
  | 2, ⟨0, 1⟩ => 1
  | 2, ⟨1, 0⟩ => 2
  | 2, ⟨2, 0⟩ => 3

/-- Inverse row flattening for the Case 1 partition of `\eqref{s1}`. -/
def simCase1RowInv : ∀ i : Fin 3, Fin 4 → Σ j : Fin (simCase1CSub i), Fin (simCase1MSub i j)
  | 0, 0 => ⟨0, 0⟩
  | 0, 1 => ⟨1, 0⟩
  | 0, 2 => ⟨1, 1⟩
  | 0, 3 => ⟨2, 0⟩
  | 1, 0 => ⟨0, 0⟩
  | 1, 1 => ⟨0, 1⟩
  | 1, 2 => ⟨1, 0⟩
  | 1, 3 => ⟨1, 1⟩
  | 2, 0 => ⟨0, 0⟩
  | 2, 1 => ⟨0, 1⟩
  | 2, 2 => ⟨1, 0⟩
  | 2, 3 => ⟨2, 0⟩

/-- Row-block equivalence for each cluster of the Case 1 partition of `\eqref{s1}`. -/
def simCase1RowEquiv (i : Fin 3) :
    (Σ j : Fin (simCase1CSub i), Fin (simCase1MSub i j)) ≃ Fin 4 where
  toFun := simCase1RowFwd i
  invFun := simCase1RowInv i
  left_inv p := by
    fin_cases i
    · rcases p with ⟨j, r⟩; fin_cases j <;> fin_cases r <;> rfl
    · rcases p with ⟨j, r⟩; fin_cases j <;> fin_cases r <;> rfl
    · rcases p with ⟨j, r⟩; fin_cases j <;> fin_cases r <;> rfl
  right_inv r := by fin_cases i <;> fin_cases r <;> rfl

/-- Sub-block matrices `A_{ij}` for the Case 1 partition of `simA`. -/
def simCase1ABlk :
    ∀ (i : Fin 3) (j : Fin (simCase1CSub i)),
      Matrix (Fin (simCase1MSub i j)) (Fin (simCase1NBlk i)) ℝ
  | 0, j => Matrix.of fun s _ ↦ simA (simCase1RowFwd 0 ⟨j, s⟩) 0
  | 1, j => Matrix.of fun s _ ↦ simA (simCase1RowFwd 1 ⟨j, s⟩) 1
  | 2, j => Matrix.of fun s _ ↦ simA (simCase1RowFwd 2 ⟨j, s⟩) 2

/-- Sub-block right-hand side vectors `b_{ij}` for the Case 1 partition of `simB`. -/
def simCase1BBlk :
    ∀ (i : Fin 3) (j : Fin (simCase1CSub i)), Fin (simCase1MSub i j) → ℝ
  | 0, j => fun s ↦ simB (simCase1RowFwd 0 ⟨j, s⟩)
  | _, _ => 0

private lemma simCase1GlobalA_eq :
    hetCase1GlobalA simCase1ABlk simCase1ColEquiv simCase1RowEquiv = simA := by
  ext r col
  rw [hetCase1GlobalA_apply, hetCase1ClusterA_apply]
  fin_cases r <;> fin_cases col <;> rfl

private lemma simCase1GlobalB_eq :
    hetCase1GlobalB simCase1BBlk simCase1RowEquiv = simB := by
  ext r
  rw [hetCase1GlobalB_apply, Fin.sum_univ_three]
  simp_rw [hetCase1ClusterB_apply]
  fin_cases r
  · change (3 : ℝ) + 0 + 0 = 3; norm_num
  · change (2 : ℝ) + 0 + 0 = 2; norm_num
  · change (1 : ℝ) + 0 + 0 = 1; norm_num
  · change (2 : ℝ) + 0 + 0 = 2; norm_num

/-- Joint non-vacuity and solvability-verification witness for the heterogeneous Case 1
algorithm on the partitioned `\eqref{s1}` system (`distributed_solver_TAC_v4.tex:616-623`). -/
theorem hetCase1_sim_joint_nonvacuity :
    let G_outer : SimpleGraph (Fin 3) := ⊤
    let G_inner : ∀ i : Fin 3, SimpleGraph (Fin (simCase1CSub i)) := fun _ ↦ ⊤
    HetAssumption2 G_outer G_inner ∧
      hetCase1GlobalA simCase1ABlk simCase1ColEquiv simCase1RowEquiv = simA ∧
      hetCase1GlobalB simCase1BBlk simCase1RowEquiv = simB ∧
      ∃ x ξ z, IsHetCase1Sol G_outer G_inner simCase1ABlk simCase1BBlk simCase1RowEquiv x ξ z ∧
        (∀ i j, ξ 0 i j = 0) ∧
        ∃ xStar_blk : ∀ i : Fin 3, Fin (simCase1NBlk i) → ℝ,
          let xStar : Fin 3 → ℝ :=
            fun col ↦ xStar_blk (simCase1ColEquiv.symm col).1 (simCase1ColEquiv.symm col).2
          xStar = simXStar ∧
          IsLeastSquaresVector simA simB xStar ∧
          ¬ Tendsto (hetCase1HatY simCase1ABlk simCase1BBlk simCase1RowEquiv x ξ) atTop (𝓝 0) := by
  let G_outer : SimpleGraph (Fin 3) := ⊤
  let G_inner : ∀ i : Fin 3, SimpleGraph (Fin (simCase1CSub i)) := fun _ ↦ ⊤
  have hAssump : HetAssumption2 G_outer G_inner :=
    hetAssumption2_iff.2 ⟨topSimpleGraph_connected 3, fun i ↦ by
      fin_cases i
      · exact topSimpleGraph_connected 3
      · exact topSimpleGraph_connected 2
      · exact topSimpleGraph_connected 3⟩
  obtain ⟨x, ξ, z, hsol, _, hξ0, _⟩ :=
    exists_hetCase1Sol_of_init G_outer G_inner simCase1ABlk simCase1BBlk simCase1RowEquiv 0 0 0
  have hξ0' : ∀ i j, ξ 0 i j = 0 := fun i j ↦ by simp [hξ0]
  obtain ⟨xStar_blk, _, _, hLS, hexact⟩ :=
    thm2_hetCase1_convergence simCase1ABlk simCase1BBlk simCase1ColEquiv simCase1RowEquiv
      hAssump hsol hξ0'
  let xStar := fun col ↦ xStar_blk (simCase1ColEquiv.symm col).1 (simCase1ColEquiv.symm col).2
  rw [simCase1GlobalA_eq, simCase1GlobalB_eq] at hLS hexact
  have hxEq : xStar = simXStar := simXStar_unique xStar hLS
  have hno : simA *ᵥ xStar ≠ simB := fun h ↦ simA_mulVec_ne_simB ⟨xStar, h⟩
  exact ⟨hAssump, simCase1GlobalA_eq, simCase1GlobalB_eq, x, ξ, z, hsol, hξ0', xStar_blk, hxEq,
    hLS, fun hy ↦ hno (hexact.2 hy)⟩

/-- Row-block heights `(2, 1, 1)` for the Case 2 partition of `\eqref{s1}`. -/
abbrev simCase2MBlk : Fin 3 → ℕ | 0 => 2 | 1 => 1 | 2 => 1

/-- Cluster agent counts `(3, 2, 3)` for the Case 2 partition of `\eqref{s1}`. -/
abbrev simCase2CSub : Fin 3 → ℕ | 0 => 3 | 1 => 2 | 2 => 3

/-- Sub-block column widths `n_{ij}` for the Case 2 partition of `\eqref{s1}`. -/
abbrev simCase2NSub : ∀ i : Fin 3, Fin (simCase2CSub i) → ℕ
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
  | 1, 0 => 2 | 1, 1 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1

/-- Row-block assembly equivalence for the Case 2 partition of `\eqref{s1}`. -/
def simCase2RowEquiv : (Σ i : Fin 3, Fin (simCase2MBlk i)) ≃ Fin 4 where
  toFun
    | ⟨0, 0⟩ => 0
    | ⟨0, 1⟩ => 1
    | ⟨1, 0⟩ => 2
    | ⟨2, 0⟩ => 3
  invFun
    | 0 => ⟨0, 0⟩
    | 1 => ⟨0, 1⟩
    | 2 => ⟨1, 0⟩
    | 3 => ⟨2, 0⟩
  left_inv p := by rcases p with ⟨i, r⟩; fin_cases i <;> fin_cases r <;> rfl
  right_inv p := by fin_cases p <;> rfl

/-- Forward column flattening for the Case 2 partition of `\eqref{s1}`. -/
def simCase2ColFwd : ∀ i : Fin 3, (Σ j : Fin (simCase2CSub i), Fin (simCase2NSub i j)) → Fin 3
  | 0, ⟨0, 0⟩ => 0
  | 0, ⟨1, 0⟩ => 1
  | 0, ⟨2, 0⟩ => 2
  | 1, ⟨0, 0⟩ => 0
  | 1, ⟨0, 1⟩ => 1
  | 1, ⟨1, 0⟩ => 2
  | 2, ⟨0, 0⟩ => 0
  | 2, ⟨1, 0⟩ => 1
  | 2, ⟨2, 0⟩ => 2

/-- Inverse column flattening for the Case 2 partition of `\eqref{s1}`. -/
def simCase2ColInv : ∀ i : Fin 3, Fin 3 → Σ j : Fin (simCase2CSub i), Fin (simCase2NSub i j)
  | 0, 0 => ⟨0, 0⟩
  | 0, 1 => ⟨1, 0⟩
  | 0, 2 => ⟨2, 0⟩
  | 1, 0 => ⟨0, 0⟩
  | 1, 1 => ⟨0, 1⟩
  | 1, 2 => ⟨1, 0⟩
  | 2, 0 => ⟨0, 0⟩
  | 2, 1 => ⟨1, 0⟩
  | 2, 2 => ⟨2, 0⟩

/-- Column-block equivalence for each cluster of the Case 2 partition of `\eqref{s1}`. -/
def simCase2ColEquiv (i : Fin 3) :
    (Σ j : Fin (simCase2CSub i), Fin (simCase2NSub i j)) ≃ Fin 3 where
  toFun := simCase2ColFwd i
  invFun := simCase2ColInv i
  left_inv p := by
    fin_cases i
    · rcases p with ⟨j, s⟩; fin_cases j <;> fin_cases s <;> rfl
    · rcases p with ⟨j, s⟩; fin_cases j <;> fin_cases s <;> rfl
    · rcases p with ⟨j, s⟩; fin_cases j <;> fin_cases s <;> rfl
  right_inv s := by fin_cases i <;> fin_cases s <;> rfl

/-- Row index injection for each cluster of the Case 2 partition of `\eqref{s1}`. -/
def simCase2RowIdx : ∀ i : Fin 3, Fin (simCase2MBlk i) → Fin 4
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | 2, 0 => 3

/-- Sub-block matrices `A_{ij}` for the Case 2 partition of `simA`. -/
def simCase2ABlk :
    ∀ (i : Fin 3) (j : Fin (simCase2CSub i)),
      Matrix (Fin (simCase2MBlk i)) (Fin (simCase2NSub i j)) ℝ :=
  fun i j ↦ Matrix.of fun r s ↦ simA (simCase2RowIdx i r) (simCase2ColFwd i ⟨j, s⟩)

/-- Sub-block right-hand side vectors `b_{ij}` for the Case 2 partition of `simB`. -/
def simCase2BBlk : ∀ i : Fin 3, Fin (simCase2CSub i) → Fin (simCase2MBlk i) → ℝ
  | 0, 0 => fun r ↦ simB (simCase2RowIdx 0 r)
  | 1, 1 => fun r ↦ simB (simCase2RowIdx 1 r)
  | 2, 2 => fun r ↦ simB (simCase2RowIdx 2 r)
  | _, _ => 0

private lemma simCase2GlobalA_eq :
    hetCase2GlobalA simCase2ABlk simCase2RowEquiv simCase2ColEquiv = simA := by
  ext r col
  rw [hetCase2GlobalA_apply, hetCase2ClusterA_apply]
  fin_cases r <;> fin_cases col <;> rfl

private lemma simCase2GlobalB_eq :
    hetCase2GlobalB simCase2BBlk simCase2RowEquiv = simB := by
  ext r
  rw [hetCase2GlobalB_apply]
  simp_rw [hetCase2ClusterB_apply]
  fin_cases r
  · change (∑ j : Fin 3, simCase2BBlk 0 j 0) = 3; rw [Fin.sum_univ_three]
    change (3 : ℝ) + 0 + 0 = 3; norm_num
  · change (∑ j : Fin 3, simCase2BBlk 0 j 1) = 2; rw [Fin.sum_univ_three]
    change (2 : ℝ) + 0 + 0 = 2; norm_num
  · change (∑ j : Fin 2, simCase2BBlk 1 j 0) = 1; rw [Fin.sum_univ_two]
    change (0 : ℝ) + 1 = 1; norm_num
  · change (∑ j : Fin 3, simCase2BBlk 2 j 0) = 2; rw [Fin.sum_univ_three]
    change (0 : ℝ) + 0 + 2 = 2; norm_num

/-- Joint non-vacuity and solvability-verification witness for the heterogeneous Case 2
algorithm on `\eqref{s1}` (`distributed_solver_TAC_v4.tex:625-631`), using nontrivial cluster
weights `c = (3, 2, 3)`. -/
theorem hetCase2_sim_joint_nonvacuity :
    let G_outer : SimpleGraph (Fin 3) := ⊤
    let G_inner : ∀ i : Fin 3, SimpleGraph (Fin (simCase2CSub i)) := fun _ ↦ ⊤
    HetAssumption2 G_outer G_inner ∧
      hetCase2GlobalA simCase2ABlk simCase2RowEquiv simCase2ColEquiv = simA ∧
      hetCase2GlobalB simCase2BBlk simCase2RowEquiv = simB ∧
      hetCase2Gamma 3 simCase2CSub ≠ 1 ∧
      ∃ x ξ z, IsHetCase2Sol simCase2ColEquiv simCase2ABlk simCase2BBlk G_outer G_inner x ξ z ∧
        (∀ i j, ξ 0 i j = 0) ∧
        ∃ xStar : Fin 3 → ℝ,
          xStar = simXStar ∧
          IsLeastSquaresVector simA simB xStar ∧
          ¬ Tendsto (hetCase2HatY simCase2ABlk simCase2BBlk x ξ) atTop (𝓝 0) := by
  let G_outer : SimpleGraph (Fin 3) := ⊤
  let G_inner : ∀ i : Fin 3, SimpleGraph (Fin (simCase2CSub i)) := fun _ ↦ ⊤
  have hAssump : HetAssumption2 G_outer G_inner :=
    hetAssumption2_iff.2 ⟨topSimpleGraph_connected 3, fun i ↦ by
      fin_cases i
      · exact topSimpleGraph_connected 3
      · exact topSimpleGraph_connected 2
      · exact topSimpleGraph_connected 3⟩
  have hGam : hetCase2Gamma 3 simCase2CSub ≠ 1 := by
    intro h
    have h0 := congrFun (congrFun h (0, 0)) (0, 0)
    simp [hetCase2Gamma_def, simCase2CSub] at h0
  obtain ⟨x, ξ, z, hsol, _, hξ0, _⟩ :=
    exists_hetCase2Sol_of_init simCase2ColEquiv simCase2ABlk simCase2BBlk G_outer G_inner 0 0 0
  have hξ0' : ∀ i j, ξ 0 i j = 0 := fun i j ↦ by simp [hξ0]
  obtain ⟨xStar, hLS, _, _, _, hexact⟩ :=
    thm3_hetCase2_convergence simCase2RowEquiv simCase2ColEquiv simCase2ABlk simCase2BBlk
      G_outer G_inner hAssump hsol hξ0'
  rw [simCase2GlobalA_eq, simCase2GlobalB_eq] at hLS hexact
  have hxEq : xStar = simXStar := simXStar_unique xStar hLS
  have hno : simA *ᵥ xStar ≠ simB := fun h ↦ simA_mulVec_ne_simB ⟨xStar, h⟩
  exact ⟨hAssump, simCase2GlobalA_eq, simCase2GlobalB_eq, hGam, x, ξ, z, hsol, hξ0', xStar,
    hxEq, hLS, fun hy ↦ hno (hexact.2 hy)⟩

/-- **Remark 3 (`distributed_solver_TAC_v4.tex:607-609`).** When all clusters have the same agent
count `c_i = c₀`, the weight matrix `Γ = diag(c₁ I_n, …, c_c I_n)` reduces to scalar multiple
`c₀ I_{cn}`. -/
theorem hetCase2Gamma_uniform_weights {c n c₀ : ℕ} {c_sub : Fin c → ℕ}
    (hc : ∀ i : Fin c, c_sub i = c₀) :
    hetCase2Gamma n c_sub = (c₀ : ℝ) • 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : (i, k) = (j, l)
  · cases h
    simp [hetCase2Gamma_def, hc]
  · simp [hetCase2Gamma_def, h]

end SimulationAndNonVacuity

/-! ### Source Discrepancy Counterexamples (Standard Lean Axioms) -/

section ErrataCounterexamples

/-- The literal misprinted system matrix of `\eqref{11}` (`distributed_solver_TAC_v4.tex:386`),
where the `(3,3)` block is `-\hat{A}\tilde{L}_c` instead of `-\tilde{L}_c`. -/
def homogSystemMatrixMisprint11 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj] :
    Matrix ((Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n)))
      ((Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n))) ℝ :=
  let Lc := homogTildeL_c G_c
  let LR := homogHatL_R G_R
  let Ah := homogHatA A
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl a, Sum.inl a' => -Lc a a'
    | Sum.inl a, Sum.inr (Sum.inl b') => -Ah a b'
    | Sum.inl a, Sum.inr (Sum.inr a') => Lc a a'
    | Sum.inr (Sum.inl b), Sum.inl a' => (-Ah * Lc) b a'
    | Sum.inr (Sum.inl b), Sum.inr (Sum.inl b') => (-(Ah * Ah + LR)) b b'
    | Sum.inr (Sum.inl b), Sum.inr (Sum.inr a') => (Ah * Lc) b a'
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inl b') => Ah a b'
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inr a') => (-Ah * Lc) a a'

private lemma homogSystemMatrixMisprint11_mulVec_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (u : (Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n)) → ℝ) (a : Fin m × Fin n) :
    (homogSystemMatrixMisprint11 A G_R G_c *ᵥ u) (Sum.inl a) =
      (-homogTildeL_c G_c *ᵥ (u ∘ Sum.inl) -
        homogHatA A *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
        homogTildeL_c G_c *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) a := by
  simp only [homogSystemMatrixMisprint11, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Matrix.neg_mulVec, Matrix.neg_apply, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Function.comp_apply, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma homogSystemMatrixMisprint11_mulVec_inr_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (u : (Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n)) → ℝ) (b : Fin m × Fin n) :
    (homogSystemMatrixMisprint11 A G_R G_c *ᵥ u) (Sum.inr (Sum.inl b)) =
      (-(homogHatA A * homogTildeL_c G_c) *ᵥ (u ∘ Sum.inl) -
        (homogHatA A * homogHatA A + homogHatL_R G_R) *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
        (homogHatA A * homogTildeL_c G_c) *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) b := by
  simp only [homogSystemMatrixMisprint11, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, Matrix.neg_mulVec, Matrix.neg_apply, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Function.comp_apply, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma homogSystemMatrixMisprint11_mulVec_inr_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G_R : Fin m → SimpleGraph (Fin n)) [∀ i, DecidableRel (G_R i).Adj]
    (G_c : Fin n → SimpleGraph (Fin m)) [∀ j, DecidableRel (G_c j).Adj]
    (u : (Fin m × Fin n) ⊕ ((Fin m × Fin n) ⊕ (Fin m × Fin n)) → ℝ) (a : Fin m × Fin n) :
    (homogSystemMatrixMisprint11 A G_R G_c *ᵥ u) (Sum.inr (Sum.inr a)) =
      (homogHatA A *ᵥ (u ∘ Sum.inr ∘ Sum.inl) +
        (-homogHatA A * homogTildeL_c G_c) *ᵥ (u ∘ Sum.inr ∘ Sum.inr)) a := by
  simp only [homogSystemMatrixMisprint11, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.add_apply,
    Function.comp_apply]

/-- **Erratum 1 (`\eqref{11}`, `distributed_solver_TAC_v4.tex:386`).** Under `HomogAssumption1`
(`m = 2`, `n = 1`, `A = !![-3; -3]`, `G_R _ = K_1`, `G_c _ = K_2`), the literal misprinted
matrix `homogSystemMatrixMisprint11` differs from `homogSystemMatrix` and is unstable,
admitting real positive eigenvalue `7 > 0`. -/
theorem erratum_eq11_misprint_unstable :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -3
    let G_R : Fin 2 → SimpleGraph (Fin 1) := fun _ ↦ ⊤
    let G_c : Fin 1 → SimpleGraph (Fin 2) := fun _ ↦ ⊤
    let M := homogSystemMatrixMisprint11 A G_R G_c
    HomogAssumption1 G_R G_c ∧
      M ≠ homogSystemMatrix A G_R G_c ∧
      ¬ M.IsSemistableNondefectiveZero ∧
      ∃ u : (Fin 2 × Fin 1) ⊕ ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) → ℂ,
        u ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ u = (7 : ℂ) • u := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -3
  let G_R : Fin 2 → SimpleGraph (Fin 1) := fun _ ↦ ⊤
  let G_c : Fin 1 → SimpleGraph (Fin 2) := fun _ ↦ ⊤
  let M := homogSystemMatrixMisprint11 A G_R G_c
  have hAssump : HomogAssumption1 G_R G_c :=
    homogAssumption1_iff.2 ⟨fun _ ↦ topSimpleGraph_connected 1, fun _ ↦ topSimpleGraph_connected 2⟩
  let sgn : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let uReal : (Fin 2 × Fin 1) ⊕ ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) → ℝ :=
    Sum.elim (fun p ↦ sgn p.1) (Sum.elim (fun p ↦ (-3) * sgn p.1) (fun p ↦ 9 * sgn p.1))
  have hLc (k : ℝ) (i : Fin 2) (j : Fin 1) :
      (homogTildeL_c G_c *ᵥ fun p ↦ k * sgn p.1) (i, j) = 2 * (k * sgn i) := by
    rw [homogTildeL_c_mulVec_apply]
    fin_cases j
    fin_cases i
    · have hnb : (G_c 0).neighborFinset 0 = {1} := by decide
      simp [hnb, sgn]; ring
    · have hnb : (G_c 0).neighborFinset 1 = {0} := by decide
      simp [hnb, sgn]; ring
  have hLR (v : Fin 2 × Fin 1 → ℝ) (i : Fin 2) (j : Fin 1) :
      (homogHatL_R G_R *ᵥ v) (i, j) = 0 := by
    rw [homogHatL_R_mulVec_apply]
    fin_cases j
    simp [G_R]
  have heigReal : M *ᵥ uReal = (7 : ℝ) • uReal := by
    ext q
    rcases q with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
    · rw [homogSystemMatrixMisprint11_mulVec_inl]
      have h1 : (homogTildeL_c G_c *ᵥ fun p ↦ sgn p.1) (i, j) = 2 * sgn i := by
        simpa using hLc 1 i j
      have h3 := hLc 9 i j
      simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, uReal]
      change -(homogTildeL_c G_c *ᵥ fun p ↦ sgn p.1) (i, j) -
          (homogHatA A *ᵥ fun p ↦ (-3) * sgn p.1) (i, j) +
          (homogTildeL_c G_c *ᵥ fun p ↦ 9 * sgn p.1) (i, j) = 7 * sgn i
      rw [h1, homogHatA_mulVec_apply, h3]
      simp [A]; ring
    · rw [homogSystemMatrixMisprint11_mulVec_inr_inl]
      simp only [Matrix.neg_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, uReal]
      have hL1 : (homogTildeL_c G_c *ᵥ fun p ↦ sgn p.1) = fun p ↦ 2 * sgn p.1 :=
        funext fun ⟨r, s⟩ ↦ by simpa using hLc 1 r s
      have hL3 : (homogTildeL_c G_c *ᵥ fun p ↦ 9 * sgn p.1) = fun p ↦ 2 * (9 * sgn p.1) :=
        funext fun ⟨r, s⟩ ↦ hLc 9 r s
      have hA1 : (homogHatA A *ᵥ fun p ↦ 2 * sgn p.1) (i, j) = -6 * sgn i := by
        rw [homogHatA_mulVec_apply]; simp [A]; ring
      have hA3 : (homogHatA A *ᵥ fun p ↦ 2 * (9 * sgn p.1)) (i, j) = -54 * sgn i := by
        rw [homogHatA_mulVec_apply]; simp [A]; ring
      have hA2 : (homogHatA A *ᵥ (homogHatA A *ᵥ fun p ↦ (-3) * sgn p.1)) (i, j) = -27 * sgn i := by
        rw [homogHatA_mulVec_apply, homogHatA_mulVec_apply]; simp [A]; ring
      have hLR0 := hLR (fun p ↦ (-3) * sgn p.1) i j
      change -(homogHatA A *ᵥ (homogTildeL_c G_c *ᵥ fun p ↦ sgn p.1)) (i, j) -
          ((homogHatA A *ᵥ (homogHatA A *ᵥ fun p ↦ (-3) * sgn p.1)) (i, j) +
            (homogHatL_R G_R *ᵥ fun p ↦ (-3) * sgn p.1) (i, j)) +
          (homogHatA A *ᵥ (homogTildeL_c G_c *ᵥ fun p ↦ 9 * sgn p.1)) (i, j) =
          7 * ((-3) * sgn i)
      rw [hL1, hL3, hA1, hA2, hA3, hLR0]; ring
    · rw [homogSystemMatrixMisprint11_mulVec_inr_inr]
      simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, uReal]
      have hL3 : (homogTildeL_c G_c *ᵥ fun p ↦ 9 * sgn p.1) = fun p ↦ 2 * (9 * sgn p.1) :=
        funext fun ⟨r, s⟩ ↦ hLc 9 r s
      change (homogHatA A *ᵥ fun p ↦ (-3) * sgn p.1) (i, j) +
          -(homogHatA A *ᵥ (homogTildeL_c G_c *ᵥ fun p ↦ 9 * sgn p.1)) (i, j) = 7 * (9 * sgn i)
      rw [homogHatA_mulVec_apply, hL3, homogHatA_mulVec_apply]; simp [A]; ring
  have hGoodNe : homogSystemMatrix A G_R G_c *ᵥ uReal ≠ (7 : ℝ) • uReal := by
    intro h
    have h0 := congrFun h (Sum.inr (Sum.inr (0, 0)))
    rw [homogSystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inr] at h0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, uReal] at h0
    have hL3 := hLc 9 0 0
    change (homogHatA A *ᵥ fun p ↦ (-3) * sgn p.1) (0, 0) -
        (homogTildeL_c G_c *ᵥ fun p ↦ 9 * sgn p.1) (0, 0) = 7 * (9 * sgn 0) at h0
    rw [homogHatA_mulVec_apply, hL3] at h0
    simp [A, sgn] at h0
    norm_num at h0
  have hne : M ≠ homogSystemMatrix A G_R G_c := by
    intro h
    apply hGoodNe
    rw [← h, heigReal]
  let u : (Fin 2 × Fin 1) ⊕ ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) → ℂ := fun q ↦ (uReal q : ℂ)
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 := congrFun h (Sum.inl (0, 0))
    simp [u, uReal, sgn] at h0
  have heig : (M.map (algebraMap ℝ ℂ)) *ᵥ u = (7 : ℂ) • u := by
    ext q
    have hq := congrArg (algebraMap ℝ ℂ) (congrFun heigReal q)
    simpa [u, Matrix.mulVec, dotProduct] using hq
  have hnot : ¬ M.IsSemistableNondefectiveZero := by
    rw [Matrix.isSemistableNondefectiveZero_iff_eigenvector]
    rintro ⟨hneg, _⟩
    have hlt := hneg 7 u (by norm_num) hu_ne heig
    norm_num at hlt
  exact ⟨hAssump, hne, hnot, u, hu_ne, heig⟩

/-- **Erratum 2a (Lemma 2 without symmetry, `distributed_solver_TAC_v4.tex:394`).** If `L₁` is
assumed only to satisfy `∀ v, 0 ≤ v ⬝ᵥ (L₁ *ᵥ v)` without symmetry, `blockStabilizerMatrix` can
have purely imaginary nonzero eigenvalue `i`, violating Lemma 2(i). -/
theorem erratum_lemma2_asymmetric_counterexample :
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let L₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Y : Matrix (Fin 2) (Fin 1) ℝ := 0
    (∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (L₁ *ᵥ v)) ∧
      ¬ (blockStabilizerMatrix L₁ L₂ Y).IsSemistableNondefectiveZero := by
  let L₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let L₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Y : Matrix (Fin 2) (Fin 1) ℝ := 0
  have hquad : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (L₁ *ᵥ v) := by
    intro v
    have h0 : v ⬝ᵥ (L₁ *ᵥ v) = 0 := by
      simp [L₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [h0]
  let u1 : Fin 2 → ℂ := fun i ↦ match i with | 0 => 1 | 1 => -Complex.I
  let u : Fin 2 ⊕ (Fin 1 ⊕ Fin 2) → ℂ := Sum.elim u1 (Sum.elim 0 0)
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 := congrFun h (Sum.inl 0)
    simp [u, u1] at h0
  have heig :
      ((blockStabilizerMatrix L₁ L₂ Y).map (algebraMap ℝ ℂ)) *ᵥ u = Complex.I • u := by
    ext q
    rcases q with a | (b | a)
    · fin_cases a <;>
        simp [blockStabilizerMatrix_def, weightedBlockStabilizerMatrix_def, L₁, L₂, Y, u, u1,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    · fin_cases b
      simp [blockStabilizerMatrix_def, weightedBlockStabilizerMatrix_def, L₁, L₂, Y, u,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · fin_cases a <;>
        simp [blockStabilizerMatrix_def, weightedBlockStabilizerMatrix_def, L₁, L₂, Y, u,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  refine ⟨hquad, fun hsemi ↦ ?_⟩
  rw [Matrix.isSemistableNondefectiveZero_iff_eigenvector] at hsemi
  have hlt := hsemi.1 Complex.I u Complex.I_ne_zero hu_ne heig
  simp at hlt

/-- **Erratum 2b (Lemma 2 `Y` PSD wording, `distributed_solver_TAC_v4.tex:394`).** Lemma 2 prints
`L₁, L₂, Y` PSD, yet holds for square non-PSD `Y` (and arbitrary rectangular `Y`). -/
theorem erratum_lemma2_non_psd_Y_still_stable :
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
    ¬ Y.PosSemidef ∧ (blockStabilizerMatrix L₁ L₂ Y).IsSemistableNondefectiveZero := by
  let L₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let L₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
  refine ⟨fun hpsd ↦ ?_, lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero Y
    Matrix.PosSemidef.zero Matrix.PosSemidef.zero⟩
  have hnonneg := hpsd.dotProduct_mulVec_nonneg (fun i ↦ if i = 0 then 1 else 0)
  simp [Matrix.mulVec, dotProduct] at hnonneg
  norm_num at hnonneg

/-- Agent counts `(2, 2)` for the matching-dimension Case 1 erratum instance (`\eqref{b8}`). -/
abbrev err3CSub : Fin 2 → ℕ | 0 => 2 | 1 => 2

/-- Row heights `1` for the matching-dimension Case 1 erratum instance (`\eqref{b8}`). -/
abbrev err3MSub : ∀ i : Fin 2, Fin (err3CSub i) → ℕ := fun _ _ ↦ 1

/-- Row-block equivalence for the matching-dimension Case 1 erratum instance (`\eqref{b8}`). -/
def err3RowEquiv : ∀ i : Fin 2, (Σ j : Fin (err3CSub i), Fin (err3MSub i j)) ≃ Fin 2
  | 0 =>
    { toFun := fun p ↦ p.1
      invFun := fun r ↦ ⟨r, 0⟩
      left_inv := fun ⟨j, s⟩ ↦ by fin_cases j <;> fin_cases s <;> rfl
      right_inv := fun r ↦ by fin_cases r <;> rfl }
  | 1 =>
    { toFun := fun p ↦ p.1
      invFun := fun r ↦ ⟨r, 0⟩
      left_inv := fun ⟨j, s⟩ ↦ by fin_cases j <;> fin_cases s <;> rfl
      right_inv := fun r ↦ by fin_cases r <;> rfl }

/-- Index identification `(Σ i, Fin (err3CSub i) × Fin 1) ≃ (Fin 2 × Fin 2)` for `\eqref{b8}`. -/
def err3AlphaEquiv : (Σ i : Fin 2, Fin (err3CSub i) × Fin 1) ≃ (Fin 2 × Fin 2) where
  toFun
    | ⟨0, (j, _)⟩ => (0, j)
    | ⟨1, (j, _)⟩ => (1, j)
  invFun
    | (0, j) => ⟨0, (j, 0)⟩
    | (1, j) => ⟨1, (j, 0)⟩
  left_inv
    | ⟨0, (_, 0)⟩ => rfl
    | ⟨1, (_, 0)⟩ => rfl
  right_inv
    | (0, _) => rfl
    | (1, _) => rfl

/-- Literal swapped `\eqref{b8}` system matrix (`\hat{L}` and `\hat{L}_{\mathbb{G}}` exchanged). -/
noncomputable def err3SwappedB8 :
    Matrix ((Σ i : Fin 2, Fin (err3CSub i) × Fin 1) ⊕
        ((Fin 2 × Fin 2) ⊕ (Σ i : Fin 2, Fin (err3CSub i) × Fin 1)))
      ((Σ i : Fin 2, Fin (err3CSub i) × Fin 1) ⊕
        ((Fin 2 × Fin 2) ⊕ (Σ i : Fin 2, Fin (err3CSub i) × Fin 1))) ℝ :=
  let G_outer : SimpleGraph (Fin 2) := ⊤
  let G_inner : ∀ i : Fin 2, SimpleGraph (Fin (err3CSub i)) := fun _ ↦ ⊤
  let A_blk : ∀ (i : Fin 2) (j : Fin (err3CSub i)), Matrix (Fin (err3MSub i j)) (Fin 1) ℝ :=
    fun _ _ ↦ 0
  let swappedHatL := (hetCase1HatLG G_outer).submatrix err3AlphaEquiv err3AlphaEquiv
  let swappedHatLG := (hetCase1HatL G_inner).submatrix err3AlphaEquiv.symm err3AlphaEquiv.symm
  blockStabilizerMatrix swappedHatL swappedHatLG (hetCase1HatA A_blk err3RowEquiv)ᵀ

/-- **Erratum 3 (`\eqref{b8}` and Appendix C, `distributed_solver_TAC_v4.tex:513-516, 744`).**
1. On a matching-dimension Case 1 instance (`c = 2`, `m = 2`, `c_sub = ![2, 2]`, `n_blk = ![1, 1]`),
   the literal `\eqref{b8}` matrix swapping `\hat{L}` and `\hat{L}_{\mathbb{G}}` differs from
   `hetCase1SystemMatrix` (`\eqref{b7}`) and fails to annihilate cluster-consensus vectors.
2. In Appendix C (`L744`), `A_i *ᵥ y = 0` fails for `y = ![0, 1]` when `A_iᵀ *ᵥ y = 0`. -/
theorem erratum_case1_b8_swap_and_appendixC_transpose :
    let G_outer : SimpleGraph (Fin 2) := ⊤
    let G_inner : ∀ i : Fin 2, SimpleGraph (Fin (err3CSub i)) := fun _ ↦ ⊤
    let A_blk : ∀ (i : Fin 2) (j : Fin (err3CSub i)), Matrix (Fin (err3MSub i j)) (Fin 1) ℝ :=
      fun _ _ ↦ 0
    let xCons : (Σ i : Fin 2, Fin (err3CSub i) × Fin 1) → ℝ :=
      fun ⟨i, _, _⟩ ↦ if i = 0 then 1 else 0
    let uCons := Sum.elim xCons
      (Sum.elim (0 : Fin 2 × Fin 2 → ℝ) (0 : (Σ i : Fin 2, Fin (err3CSub i) × Fin 1) → ℝ))
    HetAssumption2 G_outer G_inner ∧
      err3SwappedB8 ≠ hetCase1SystemMatrix G_outer G_inner A_blk err3RowEquiv ∧
      hetCase1SystemMatrix G_outer G_inner A_blk err3RowEquiv *ᵥ uCons = 0 ∧
      err3SwappedB8 *ᵥ uCons ≠ 0 ∧
      ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ), A₀ᵀ *ᵥ y = 0 ∧ A₀ *ᵥ y ≠ 0 := by
  let G_outer : SimpleGraph (Fin 2) := ⊤
  let G_inner : ∀ i : Fin 2, SimpleGraph (Fin (err3CSub i)) := fun _ ↦ ⊤
  let A_blk : ∀ (i : Fin 2) (j : Fin (err3CSub i)), Matrix (Fin (err3MSub i j)) (Fin 1) ℝ :=
    fun _ _ ↦ 0
  let xCons : (Σ i : Fin 2, Fin (err3CSub i) × Fin 1) → ℝ :=
    fun ⟨i, _, _⟩ ↦ if i = 0 then 1 else 0
  let uCons := Sum.elim xCons
    (Sum.elim (0 : Fin 2 × Fin 2 → ℝ) (0 : (Σ i : Fin 2, Fin (err3CSub i) × Fin 1) → ℝ))
  have hxKer : hetCase1HatL G_inner *ᵥ xCons = 0 := by
    ext ⟨i, j, k⟩
    rw [hetCase1HatL_def, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
    · have hinner : (((G_inner i).lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ
          fun p ↦ xCons ⟨i, p⟩) (j, k) = 0 := by
        rw [kronecker_lapMatrix_one_mulVec_apply]
        have hconn : (G_inner i).Connected := by fin_cases i <;> exact topSimpleGraph_connected 2
        have hlap : (G_inner i).lapMatrix ℝ *ᵥ (fun _ ↦ if i = 0 then (1 : ℝ) else 0) = 0 :=
          (lapMatrix_mulVec_eq_zero_iff_const hconn).2 fun _ _ ↦ rfl
        simpa [Matrix.mulVec, dotProduct, xCons] using congrFun hlap j
      simpa [Matrix.blockDiagonal'_apply, Matrix.mulVec, dotProduct] using hinner
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply, hi'.symm]
    · simp
  have hu_inl : uCons ∘ Sum.inl = xCons := rfl
  have hu_inr_inl : uCons ∘ Sum.inr ∘ Sum.inl = 0 := rfl
  have hu_inr_inr : uCons ∘ Sum.inr ∘ Sum.inr = 0 := rfl
  have hGood : hetCase1SystemMatrix G_outer G_inner A_blk err3RowEquiv *ᵥ uCons = 0 := by
    ext q
    rcases q with p | (q | p)
    · rw [hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inl, hu_inl, hu_inr_inl,
        hu_inr_inr, Matrix.neg_mulVec, hxKer]
      simp
    · rw [hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inl, hu_inl, hu_inr_inl,
        hu_inr_inr, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hxKer]
      simp
    · rw [hetCase1SystemMatrix_def, blockStabilizerMatrix_mulVec_inr_inr, hu_inr_inl, hu_inr_inr]
      simp
  have hBad : err3SwappedB8 *ᵥ uCons ≠ 0 := by
    intro h
    have h0 := congrFun h (Sum.inl ⟨0, (0, 0)⟩)
    change (blockStabilizerMatrix
        ((hetCase1HatLG G_outer).submatrix err3AlphaEquiv err3AlphaEquiv)
        ((hetCase1HatL G_inner).submatrix err3AlphaEquiv.symm err3AlphaEquiv.symm)
        (hetCase1HatA A_blk err3RowEquiv)ᵀ *ᵥ uCons) (Sum.inl ⟨0, (0, 0)⟩) = 0 at h0
    rw [blockStabilizerMatrix_mulVec_inl, hu_inl, hu_inr_inl, hu_inr_inr, Matrix.neg_mulVec,
      Matrix.mulVec_zero, Matrix.mulVec_zero] at h0
    have hL : (((hetCase1HatLG G_outer).submatrix err3AlphaEquiv err3AlphaEquiv) *ᵥ xCons)
        ⟨0, (0, 0)⟩ = 1 := by
      have hsub :
          (((hetCase1HatLG G_outer).submatrix err3AlphaEquiv err3AlphaEquiv) *ᵥ xCons)
              ⟨0, (0, 0)⟩ =
            (hetCase1HatLG G_outer *ᵥ (xCons ∘ err3AlphaEquiv.symm)) (0, 0) :=
        congrFun
          (Matrix.submatrix_mulVec_equiv (hetCase1HatLG G_outer) xCons err3AlphaEquiv
            err3AlphaEquiv) ⟨0, (0, 0)⟩
      rw [hsub, hetCase1HatLG_def, kronecker_lapMatrix_one_mulVec_apply]
      have hrow :
          (∑ j : Fin 2, G_outer.lapMatrix ℝ 0 j * (xCons ∘ err3AlphaEquiv.symm) (j, 0)) =
            (G_outer.lapMatrix ℝ *ᵥ fun j ↦ if j = 0 then (1 : ℝ) else 0) 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        fin_cases j <;> rfl
      rw [hrow, SimpleGraph.lapMatrix_mulVec_apply']
      have hnb : G_outer.neighborFinset 0 = {1} := by decide
      simp [hnb]
    simp only [Pi.add_apply, Pi.neg_apply, sub_zero, hL] at h0
    norm_num at h0
  have hMatNe : err3SwappedB8 ≠ hetCase1SystemMatrix G_outer G_inner A_blk err3RowEquiv := by
    intro h
    apply hBad
    rw [h, hGood]
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let y : Fin 2 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1
  have hATy : A₀ᵀ *ᵥ y = 0 := by
    ext j; fin_cases j <;> simp [A₀, y, Matrix.mulVec, dotProduct]
  have hAy : A₀ *ᵥ y ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [A₀, y, Matrix.mulVec, dotProduct] at h0
  have hAssump : HetAssumption2 G_outer G_inner :=
    hetAssumption2_iff.2 ⟨topSimpleGraph_connected 2, fun i ↦ by
      fin_cases i <;> exact topSimpleGraph_connected 2⟩
  exact ⟨hAssump, hMatNe, hGood, hBad, ⟨A₀, y, hATy, hAy⟩⟩

/-- Agent count `1` for the square Case 2 erratum instance (`\eqref{a8}`). -/
abbrev err4CSub : Fin 1 → ℕ | 0 => 1

/-- Row-block height `2` for the square Case 2 erratum instance (`\eqref{a8}`). -/
abbrev err4MBlk : Fin 1 → ℕ | 0 => 2

/-- Sub-block column width `2` for the square Case 2 erratum instance (`\eqref{a8}`). -/
abbrev err4NSub : ∀ i : Fin 1, Fin (err4CSub i) → ℕ := fun _ _ ↦ 2

/-- Column equivalence for the square Case 2 erratum instance (`\eqref{a8}`). -/
def err4ColEquiv : ∀ i : Fin 1, (Σ j : Fin (err4CSub i), Fin (err4NSub i j)) ≃ Fin 2
  | 0 =>
    { toFun := fun p ↦ p.2
      invFun := fun s ↦ ⟨0, s⟩
      left_inv := fun ⟨j, _⟩ ↦ by fin_cases j; rfl
      right_inv := fun _ ↦ rfl }

/-- Index identification `(Σ i, Fin 1 × Fin 2) ≃ Fin 1 × Fin 2` for `\eqref{a8}`. -/
def err4BetaEquiv :
    (Σ i : Fin 1, Fin (err4CSub i) × Fin (err4MBlk i)) ≃ (Fin 1 × Fin 2) where
  toFun
    | ⟨0, (_, r)⟩ => (0, r)
  invFun
    | (0, r) => ⟨0, (0, r)⟩
  left_inv
    | ⟨0, (0, _)⟩ => rfl
  right_inv
    | (0, _) => rfl

/-- Asymmetric `2×2` block matrix `A₀₀` distinguishing `\Gamma \hat{A}` from `\Gamma \hat{A}ᵀ`. -/
def err4ABlk :
    ∀ (i : Fin 1) (j : Fin (err4CSub i)), Matrix (Fin (err4MBlk i)) (Fin (err4NSub i j)) ℝ
  | 0, 0 => Matrix.of fun r s ↦ if r = 0 ∧ s = 1 then 1 else 0

/-- Literal misprinted Case 2 system matrix of `\eqref{a8}` (`distributed_solver_TAC_v4.tex:594`)
with `\Gamma \hat{A}` in the `(3,2)` block instead of `\Gamma \hat{A}ᵀ`. -/
noncomputable def err4SystemMatrixMisprintA8 :
    Matrix ((Fin 1 × Fin 2) ⊕
        ((Σ i : Fin 1, Fin (err4CSub i) × Fin (err4MBlk i)) ⊕ (Fin 1 × Fin 2)))
      ((Fin 1 × Fin 2) ⊕
        ((Σ i : Fin 1, Fin (err4CSub i) × Fin (err4MBlk i)) ⊕ (Fin 1 × Fin 2))) ℝ :=
  let G_outer : SimpleGraph (Fin 1) := ⊤
  let G_inner : ∀ i : Fin 1, SimpleGraph (Fin (err4CSub i)) := fun _ ↦ ⊤
  let L₁ := hetCase2HatLG 1 2 G_outer
  let L₂ := hetCase2HatL err4CSub err4MBlk G_inner
  let Γ := hetCase2Gamma 2 err4CSub
  let Ah := hetCase2HatA err4ColEquiv err4ABlk
  let misprint32 : Matrix (Fin 1 × Fin 2) (Σ i : Fin 1, Fin (err4CSub i) × Fin (err4MBlk i)) ℝ :=
    Γ * Ah.submatrix err4BetaEquiv.symm err4BetaEquiv
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl a, Sum.inl a' => -L₁ a a'
    | Sum.inl a, Sum.inr (Sum.inl b') => (-Γ * Ahᵀ) a b'
    | Sum.inl a, Sum.inr (Sum.inr a') => L₁ a a'
    | Sum.inr (Sum.inl b), Sum.inl a' => (-Ah * L₁) b a'
    | Sum.inr (Sum.inl b), Sum.inr (Sum.inl b') => (-(Ah * Γ * Ahᵀ + L₂)) b b'
    | Sum.inr (Sum.inl b), Sum.inr (Sum.inr a') => (Ah * L₁) b a'
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inl b') => misprint32 a b'
    | Sum.inr (Sum.inr a), Sum.inr (Sum.inr a') => -L₁ a a'

/-- **Erratum 4 (`\eqref{a8}`, `distributed_solver_TAC_v4.tex:594`).** On a square Case 2 block
instance (`c = 1`, `m = 2`, `n = 2`, `c_sub = ![1]`), printing `\Gamma \hat{A}` in place of
`\Gamma \hat{A}ᵀ` in the `(3,2)` block gives a matrix distinct from `hetCase2SystemMatrix`
(`\eqref{a7}`, `\eqref{B1.3}`). -/
theorem erratum_case2_a8_block32_differs :
    let G_outer : SimpleGraph (Fin 1) := ⊤
    let G_inner : ∀ i : Fin 1, SimpleGraph (Fin (err4CSub i)) := fun _ ↦ ⊤
    G_outer.Connected ∧ (∀ i, (G_inner i).Connected) ∧
      err4SystemMatrixMisprintA8 ≠ hetCase2SystemMatrix err4ColEquiv err4ABlk G_outer G_inner := by
  let G_outer : SimpleGraph (Fin 1) := ⊤
  let G_inner : ∀ i : Fin 1, SimpleGraph (Fin (err4CSub i)) := fun _ ↦ ⊤
  have hne :
      err4SystemMatrixMisprintA8 ≠ hetCase2SystemMatrix err4ColEquiv err4ABlk G_outer G_inner := by
    intro h
    have h01 := congrFun (congrFun h (Sum.inr (Sum.inr (0, 1))))
      (Sum.inr (Sum.inl ⟨0, (0, 0)⟩))
    have hL : err4SystemMatrixMisprintA8 (Sum.inr (Sum.inr (0, 1)))
        (Sum.inr (Sum.inl ⟨0, (0, 0)⟩)) = 0 := by
      change (hetCase2Gamma 2 err4CSub *
          (hetCase2HatA err4ColEquiv err4ABlk).submatrix err4BetaEquiv.symm err4BetaEquiv)
        (0, 1) ⟨0, (0, 0)⟩ = 0
      rw [hetCase2Gamma_def, Matrix.diagonal_mul]
      simp [err4BetaEquiv, hetCase2HatA_apply, hetCase2BarA_apply,
        hetCase2ColSelect_apply, err4ABlk, err4ColEquiv, Matrix.mul_apply]
    have hR : hetCase2SystemMatrix err4ColEquiv err4ABlk G_outer G_inner
        (Sum.inr (Sum.inr (0, 1))) (Sum.inr (Sum.inl ⟨0, (0, 0)⟩)) = 1 := by
      rw [hetCase2SystemMatrix_def, weightedBlockStabilizerMatrix_def]
      change (hetCase2Gamma 2 err4CSub * (hetCase2HatA err4ColEquiv err4ABlk)ᵀ)
        (0, 1) ⟨0, (0, 0)⟩ = 1
      rw [hetCase2Gamma_def, Matrix.diagonal_mul]
      simp [hetCase2HatA_apply, hetCase2BarA_apply, hetCase2ColSelect_apply, err4ABlk,
        err4ColEquiv, Matrix.mul_apply]
    rw [hL, hR] at h01
    norm_num at h01
  have hGi : ∀ i : Fin 1, (G_inner i).Connected := fun i ↦ by
    fin_cases i; exact topSimpleGraph_connected 1
  exact ⟨topSimpleGraph_connected 1, hGi, hne⟩

/-- **Erratum 5 (Appendix B proof of Theorem 1, `distributed_solver_TAC_v4.tex:732-734`).**
Appendix B treats the homogeneous partition `\eqref{3}` as a special case of Case 1 (`\eqref{b5}`
with `c = n`, `c_i = m`), yet Case 1 uses a single outer graph `\mathbb{G}` across all rows whereas
homogeneous Assumption 1 allows distinct connected row graphs `G_R 0 ≠ G_R 1` (`K_3` vs path
`P_3`), which `thm1_homogeneous_convergence` handles directly via Lemma 2. -/
theorem erratum_appendixB_distinct_row_graphs :
    let P₃ : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
    let G_R : Fin 2 → SimpleGraph (Fin 3) := fun i ↦ if i = 0 then ⊤ else P₃
    let G_c : Fin 3 → SimpleGraph (Fin 2) := fun _ ↦ ⊤
    HomogAssumption1 G_R G_c ∧ ¬ ∃ G_outer : SimpleGraph (Fin 3), ∀ i : Fin 2, G_R i = G_outer := by
  let P₃ : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  let G_R : Fin 2 → SimpleGraph (Fin 3) := fun i ↦ if i = 0 then ⊤ else P₃
  let G_c : Fin 3 → SimpleGraph (Fin 2) := fun _ ↦ ⊤
  have hP3 : P₃.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable P₃).2 ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · rfl
    · exact SimpleGraph.Adj.reachable (by simp [P₃])
    · exact (SimpleGraph.Adj.reachable (by simp [P₃] : P₃.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by simp [P₃] : P₃.Adj 1 2))
  have hAssump : HomogAssumption1 G_R G_c := homogAssumption1_iff.2 ⟨fun i ↦ by
    fin_cases i
    · simp [G_R, topSimpleGraph_connected 3]
    · simp [G_R, hP3], fun _ ↦ topSimpleGraph_connected 2⟩
  refine ⟨hAssump, ?_⟩
  rintro ⟨G_outer, hG⟩
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by simp
  have hEq : (⊤ : SimpleGraph (Fin 3)) = P₃ := by
    simpa [G_R] using (hG 0).trans (hG 1).symm
  have hP02 : P₃.Adj 0 2 := hEq ▸ h02
  simp [P₃] at hP02

end ErrataCounterexamples

end

end Papers.arxiv_2105_09298
