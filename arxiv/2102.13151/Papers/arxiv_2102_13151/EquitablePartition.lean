module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13151.PartitionDefs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Equitable Partitions and Exact Macroscopic Reduction of NIMFA

This module formalizes Theorem 1, Corollary 1, and Example 2 from Section 2 of Bastian Prasse,
Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on networks: a geometric
approach"* (`arXiv:2102.13151v1`), under standard Lean axioms:

1. **Exact macroscopic reduction of NIMFA on equitable partitions (Theorem 1 & Corollary 1)**:
   - Intertwining of microscopic and macroscopic NIMFA vector fields
     (`NodePartition.nimfaField_liftVec`, `NodePartition.reducedVec_nimfaField`), NIMFA subspace
     invariance (`NodePartition.isNimfaInvariantSubspace_partitionSubspace`), exact reduction on
     compact intervals (`NodePartition.equitable_nimfa_reduction`) and rays $[a, \infty)$ including
     the POD scalar identity $c_l(t) = \sqrt{|\mathcal{N}_l|} v^\pi_l(t)$
     (`NodePartition.equitable_nimfa_reduction_Ici`), and converse lifting
     (`NodePartition.liftVec_hasDerivAt_of_reduced`,
     `NodePartition.liftVec_isNimfaSolutionOn_of_reduced`).
2. **Six-node equitable partition example (Example 2)**:
   - Partition `example2Partition`, symmetric weighted matrix `example2Matrix`, equitability,
     exact $3 \times 3$ quotient matrix, and a counterexample witnessing the lower-triangular
     asymmetry of $B^\pi$ omitted in the displayed matrix of Example 2.

## Main declarations

* `Papers.«arxiv-2102.13151».NodePartition.nimfaField_liftVec`,
  `Papers.«arxiv-2102.13151».NodePartition.isNimfaInvariantSubspace_partitionSubspace`,
  `Papers.«arxiv-2102.13151».NodePartition.equitable_nimfa_reduction`,
  `Papers.«arxiv-2102.13151».NodePartition.equitable_nimfa_reduction_Ici`,
  `Papers.«arxiv-2102.13151».NodePartition.liftVec_hasDerivAt_of_reduced`,
  `Papers.«arxiv-2102.13151».NodePartition.liftVec_isNimfaSolutionOn_of_reduced`
* `Papers.«arxiv-2102.13151».example2Partition`, `Papers.«arxiv-2102.13151».example2Matrix`,
  `Papers.«arxiv-2102.13151».isEquitable_example2Matrix`,
  `Papers.«arxiv-2102.13151».quotientMatrix_example2Matrix`,
  `Papers.«arxiv-2102.13151».example2Matrix_quotientMatrix_erratum_counterexample`

## Source correspondence

* `\label{theorem:equitableOriginal}`, `\label{kjnkjnertgverg}` (`main.tex:191-200`):
  `NodePartition.nimfaField_liftVec`, `NodePartition.reducedVec_nimfaField`,
  `NodePartition.equitable_nimfa_reduction`, `NodePartition.equitable_nimfa_reduction_Ici`,
  `NodePartition.liftVec_hasDerivAt_of_reduced`
* `\label{corollary:equitable_are_invariant}` (`main.tex:202-211`):
  `NodePartition.isNimfaInvariantSubspace_partitionSubspace`,
  `NodePartition.equitable_nimfa_reduction_Ici`
* `\label{example:equitable_partition}`, `\label{ljnagergergaaaa}` (`main.tex:213-273`):
  `example2Partition`, `example2Matrix`, `isEquitable_example2Matrix`,
  `quotientMatrix_example2Matrix`, `example2Matrix_quotientMatrix_erratum_counterexample`

## Formalization notes

* In `\label{example:equitable_partition}` (`main.tex:247-251`), the $3 \times 3$ quotient matrix
  $B^\pi$ of `\label{ljnagergergaaaa}` for $\pi = \{\{1, 2, 3\}, \{4, 5\}, \{6\}\}$ is displayed
  as symmetric with $(B^\pi)_{21} = d_{12}$ and $(B^\pi)_{31} = d_{13}$. By `\label{khbrffdg}`
  ($(B^\pi)_{pl} = \sum_{k \in \mathcal{N}_l} \beta_{ik}$ for $i \in \mathcal{N}_p$), summing row
  $4$ or $5$ over $\mathcal{N}_1$ gives $(B^\pi)_{21} = \frac{3}{2} d_{12}$ and summing row $6$
  over $\mathcal{N}_1$ gives $(B^\pi)_{31} = 3 d_{13}$ (`quotientMatrix_example2Matrix`,
  `example2Matrix_quotientMatrix_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix
open scoped RealInnerProductSpace

namespace NodePartition

variable {N r : ℕ}

/-! ### Exact macroscopic reduction of NIMFA on equitable partitions -/

/-- For an equitable partition $\pi$ of $B$ and cell-constant curing rates $\delta$, lifting a
reduced vector $w \in \mathbb{R}^r$ intertwines the macroscopic NIMFA vector field on
$(S^\pi, B^\pi)$ with the microscopic NIMFA vector field on $(S, B)$. -/
theorem nimfaField_liftVec {π : NodePartition N r} {B : Matrix (Fin N) (Fin N) ℝ}
    {δ : Fin N → ℝ} (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l)
    (w : EuclideanSpace ℝ (Fin r)) :
    nimfaField δ B (π.liftVec w) =
      π.liftVec (nimfaField (reducedCuringRates rep δ) (π.quotientMatrix B) w) := by
  ext i
  let p := π.cellOf i
  have hi : i ∈ π.cell p := π.cellOf_mem i
  have hδi : δ i = δ (rep p) := (π.isCellConstantVec_iff δ).mp hδ p i hi (rep p) (hrep p)
  have hmul := congr_fun (((π.isEquitable_iff_matrix B).mp hB).mulVec_comp (WithLp.ofLp w)) i
  have hsum :
      (∑ j : Fin N, B i j * w (π.cellOf j)) =
        ∑ l : Fin r, π.quotientMatrix B p l * w l := by
    simpa [Matrix.mulVec, dotProduct, p] using hmul
  simp only [nimfaField_apply, liftVec_apply, reducedCuringRates_apply, hδi, hsum, p]

/-- If $\pi$ is an equitable partition of $B$ and the curing rates $\delta$ are constant on each
cell of $\pi$, then the partition subspace $\mathcal{V}_\pi = \mathrm{span}\{y_1, \dots, y_r\}$ is
an invariant subspace of NIMFA. -/
theorem isNimfaInvariantSubspace_partitionSubspace {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} {δ : Fin N → ℝ}
    (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ) :
    IsNimfaInvariantSubspace δ B π.partitionSubspace := by
  rw [isNimfaInvariantSubspace_iff]
  intro v hv
  rw [mem_partitionSubspace_iff] at hv ⊢
  rw [← π.liftVec_reducedVec_of_isCellConstantVec π.rep_mem_cell hv,
    π.nimfaField_liftVec hB hδ π.rep_mem_cell]
  exact π.isCellConstantVec_liftVec _

/-- On any cell-constant vector $v \in \mathbb{R}^N$, reducing $f_{\mathrm{NIMFA}}(v)$ to cell
representatives yields the reduced NIMFA vector field evaluated at $v^\pi$. -/
theorem reducedVec_nimfaField {π : NodePartition N r} {B : Matrix (Fin N) (Fin N) ℝ}
    {δ : Fin N → ℝ} (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l)
    {v : EuclideanSpace ℝ (Fin N)} (hv : π.IsCellConstantVec v) :
    reducedVec rep (nimfaField δ B v) =
      nimfaField (reducedCuringRates rep δ) (π.quotientMatrix B) (reducedVec rep v) := by
  conv_lhs => rw [← π.liftVec_reducedVec_of_isCellConstantVec hrep hv]
  rw [π.nimfaField_liftVec hB hδ hrep, π.reducedVec_liftVec hrep]

/-- Exact lumping of NIMFA on an equitable partition: if $\pi$ is an equitable partition of $B$,
the curing rates $\delta$ and initial viral state $v(a)$ are constant on each cell of $\pi$, and
$v : [a, b] \to \mathbb{R}^N$ is a continuous trajectory satisfying NIMFA on $(a, b)$ ($a \le b$),
then:
1. $v_i(t) = v_j(t)$ for all $t \in [a, b]$ whenever $i, j$ belong to the same cell $\mathcal{N}_l$;
2. for any choice of cell representatives $i_l \in \mathcal{N}_l$, the reduced viral state vector
   $v^\pi(t) = (v_{i_1}(t), \dots, v_{i_r}(t))^T$ satisfies the reduced $r$-dimensional NIMFA
   differential equation
   $\frac{dv^\pi(t)}{dt} = -S^\pi v^\pi(t) + \mathrm{diag}(u_r - v^\pi(t)) B^\pi v^\pi(t)$
   on $(a, b)$;
3. $v(t) = \sum_{l=1}^r \sqrt{|\mathcal{N}_l|} v^\pi_l(t) y_l$ for all $t \in [a, b]$. -/
theorem equitable_nimfa_reduction {π : NodePartition N r} {B : Matrix (Fin N) (Fin N) ℝ}
    {δ : Fin N → ℝ} (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn v (Icc a b)) (hva : π.IsCellConstantVec (v a))
    (hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (nimfaField δ B (v t)) t)
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l) :
    (∀ t ∈ Icc a b, π.IsCellConstantVec (v t)) ∧
      (∀ t ∈ Ioo a b,
        HasDerivAt (fun τ ↦ reducedVec rep (v τ))
          (nimfaField (reducedCuringRates rep δ) (π.quotientMatrix B)
            (reducedVec rep (v t))) t) ∧
      (∀ t ∈ Icc a b,
        v t = ∑ l : Fin r,
          (Real.sqrt (π.cell l).card * reducedVec rep (v t) l) • π.agitationMode l) := by
  have hmem : ∀ t ∈ Icc a b, v t ∈ π.partitionSubspace :=
    mem_of_isNimfaInvariantSubspace (π.isNimfaInvariantSubspace_partitionSubspace hB hδ) hab
      hv_cont ((π.mem_partitionSubspace_iff (v a)).mpr hva) hv_deriv
  have hconst : ∀ t ∈ Icc a b, π.IsCellConstantVec (v t) :=
    fun t ht ↦ (π.mem_partitionSubspace_iff (v t)).mp (hmem t ht)
  let R_lin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := reducedVec rep
      map_add' := fun x y ↦ by ext l; simp
      map_smul' := fun c x ↦ by ext l; simp }
  let R_CLM : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    R_lin.toContinuousLinearMap
  refine ⟨hconst, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hdt : HasDerivAt (fun τ ↦ R_CLM (v τ)) (R_CLM (nimfaField δ B (v t))) t :=
      R_CLM.hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht)
    simpa only [R_CLM, R_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, π.reducedVec_nimfaField hB hδ hrep (hconst t (Ioo_subset_Icc_self ht))]
      using hdt
  · rw [← π.liftVec_eq_sum_agitationMode (reducedVec rep (v t)),
      π.liftVec_reducedVec_of_isCellConstantVec hrep (hconst t ht)]

/-- Exact lumping and POD reduction of NIMFA on $[a, \infty)$ for an equitable partition
(**Theorem 1** & **Corollary 1**, `main.tex:191-211`): under `π.IsEquitable B` and
`π.IsCellConstantVec δ`, any NIMFA solution `v` on `[a, ∞)` whose initial state `v a` is
cell-constant remains cell-constant (and inside `π.partitionSubspace`), satisfies the reduced
`r`-dimensional NIMFA ODE on `[a, ∞)` via `reducedVec rep (v t)`, and has POD coefficients
`podCoeff π.agitationMode (v t) l = Real.sqrt (π.cell l).card * reducedVec rep (v t) l`. -/
theorem equitable_nimfa_reduction_Ici {π : NodePartition N r} {B : Matrix (Fin N) (Fin N) ℝ}
    {δ : Fin N → ℝ} (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    {v : ℝ → EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (hv : IsNimfaSolutionOn δ B v (Ici a)) (hva : π.IsCellConstantVec (v a))
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l) :
    (∀ t ∈ Ici a, π.IsCellConstantVec (v t) ∧ v t ∈ π.partitionSubspace) ∧
      IsNimfaSolutionOn (reducedCuringRates rep δ) (π.quotientMatrix B)
        (fun τ ↦ reducedVec rep (v τ)) (Ici a) ∧
      (∀ t ∈ Ici a, ∀ l : Fin r,
        podCoeff π.agitationMode (v t) l =
          Real.sqrt (π.cell l).card * reducedVec rep (v t) l) ∧
      (∀ t ∈ Ici a,
        v t = ∑ l : Fin r,
          (Real.sqrt (π.cell l).card * reducedVec rep (v t) l) • π.agitationMode l) := by
  have hconst_mem : ∀ t ∈ Ici a, π.IsCellConstantVec (v t) ∧ v t ∈ π.partitionSubspace := by
    intro t (ht : a ≤ t)
    have hred := π.equitable_nimfa_reduction hB hδ ht
      (hv.continuousOn.mono Icc_subset_Ici_self) hva (fun s hs ↦ hv.hasDerivAt_Ioi hs.1) hrep
    have hc := hred.1 t ⟨ht, le_rfl⟩
    exact ⟨hc, (π.mem_partitionSubspace_iff (v t)).mpr hc⟩
  let R_lin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := reducedVec rep
      map_add' := fun x y ↦ by ext l; simp
      map_smul' := fun c x ↦ by ext l; simp }
  let R_CLM : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    R_lin.toContinuousLinearMap
  have hred_sol : IsNimfaSolutionOn (reducedCuringRates rep δ) (π.quotientMatrix B)
      (fun τ ↦ reducedVec rep (v τ)) (Ici a) := by
    rw [isNimfaSolutionOn_iff]
    intro t ht
    have hdt : HasDerivWithinAt (fun τ ↦ R_CLM (v τ))
        (R_CLM (nimfaField δ B (v t))) (Ici a) t :=
      R_CLM.hasFDerivAt.comp_hasDerivWithinAt t ((isNimfaSolutionOn_iff δ B v (Ici a)).mp hv t ht)
    simpa only [R_CLM, R_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, π.reducedVec_nimfaField hB hδ hrep (hconst_mem t ht).1] using hdt
  have hexpand : ∀ t ∈ Ici a,
      v t = ∑ l : Fin r,
        (Real.sqrt (π.cell l).card * reducedVec rep (v t) l) • π.agitationMode l := by
    intro t ht
    rw [← π.liftVec_eq_sum_agitationMode (reducedVec rep (v t)),
      π.liftVec_reducedVec_of_isCellConstantVec hrep (hconst_mem t ht).1]
  refine ⟨hconst_mem, hred_sol, fun t ht l ↦ ?_, hexpand⟩
  have hv_recon : podRecon π.agitationMode
      (fun k ↦ Real.sqrt (π.cell k).card * reducedVec rep (v t) k) = v t := by
    rw [podRecon_def]
    exact (hexpand t ht).symm
  conv_lhs => rw [← hv_recon]
  exact podCoeff_podRecon π.orthonormal_agitationMode _ l

/-- Converse lifting of reduced NIMFA solutions: if $v^\pi : \mathbb{R} \to \mathbb{R}^r$ has
derivative given by the reduced NIMFA vector field at time $t$, then its cell-lifted trajectory
$v(\tau) = \mathrm{lift}(v^\pi(\tau))$ satisfies the full $N$-dimensional NIMFA equation at $t$. -/
theorem liftVec_hasDerivAt_of_reduced {π : NodePartition N r} {B : Matrix (Fin N) (Fin N) ℝ}
    {δ : Fin N → ℝ} (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l)
    {vπ : ℝ → EuclideanSpace ℝ (Fin r)} {t : ℝ}
    (hvπ : HasDerivAt vπ
      (nimfaField (reducedCuringRates rep δ) (π.quotientMatrix B) (vπ t)) t) :
    HasDerivAt (fun τ ↦ π.liftVec (vπ τ)) (nimfaField δ B (π.liftVec (vπ t))) t := by
  let L_lin : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := π.liftVec
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  let L_CLM : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    L_lin.toContinuousLinearMap
  have hdt : HasDerivAt (fun τ ↦ L_CLM (vπ τ))
      (L_CLM (nimfaField (reducedCuringRates rep δ) (π.quotientMatrix B) (vπ t))) t :=
    L_CLM.hasFDerivAt.comp_hasDerivAt t hvπ
  simpa only [L_CLM, L_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, ← π.nimfaField_liftVec hB hδ hrep (vπ t)] using hdt

/-- Lifting a reduced NIMFA solution on $s \subseteq \mathbb{R}$ produces a full $N$-dimensional
NIMFA solution on $s$. -/
theorem liftVec_isNimfaSolutionOn_of_reduced {π : NodePartition N r}
    {B : Matrix (Fin N) (Fin N) ℝ} {δ : Fin N → ℝ}
    (hB : π.IsEquitable B) (hδ : π.IsCellConstantVec δ)
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l)
    {vπ : ℝ → EuclideanSpace ℝ (Fin r)} {s : Set ℝ}
    (hvπ : IsNimfaSolutionOn (reducedCuringRates rep δ) (π.quotientMatrix B) vπ s) :
    IsNimfaSolutionOn δ B (fun τ ↦ π.liftVec (vπ τ)) s := by
  rw [isNimfaSolutionOn_iff] at hvπ ⊢
  let L_lin : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := π.liftVec
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  let L_CLM : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    L_lin.toContinuousLinearMap
  intro t ht
  have hdt : HasDerivWithinAt (fun τ ↦ L_CLM (vπ τ))
      (L_CLM (nimfaField (reducedCuringRates rep δ) (π.quotientMatrix B) (vπ t))) s t :=
    L_CLM.hasFDerivAt.comp_hasDerivWithinAt t (hvπ t ht)
  simpa only [L_CLM, L_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, ← π.nimfaField_liftVec hB hδ hrep (vπ t)] using hdt

end NodePartition

/-! ### Six-node equitable partition example -/

/-- The 3-cell partition $\pi = \{\{1, 2, 3\}, \{4, 5\}, \{6\}\}$ of the $6$-node network
(indexed in 0-based `Fin 6` as `{{0, 1, 2}, {3, 4}, {5}}`). -/
def example2Partition : NodePartition 6 3 where
  cell := ![{0, 1, 2}, {3, 4}, {5}]
  isNodePartition :=
    ⟨by decide, fun l p hne ↦ by fin_cases l <;> fin_cases p <;> first | contradiction | decide,
      by decide⟩

/-- The $6 \times 6$ weighted infection rate matrix $B$ parameterized by inter-cell degrees
$d_{11}, d_{12}, d_{13}, d_{22}$. -/
noncomputable def example2Matrix (d₁₁ d₁₂ d₁₃ d₂₂ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![d₁₁, 0, 0, 0, d₁₂, d₁₃],
    ![0, 0, d₁₁, d₁₂ / 2, d₁₂ / 2, d₁₃],
    ![0, d₁₁, 0, d₁₂, 0, d₁₃],
    ![0, d₁₂ / 2, d₁₂, 0, d₂₂, 0],
    ![d₁₂, d₁₂ / 2, 0, d₂₂, 0, 0],
    ![d₁₃, d₁₃, d₁₃, 0, 0, 0]]

theorem example2Matrix_def (d₁₁ d₁₂ d₁₃ d₂₂ : ℝ) :
    example2Matrix d₁₁ d₁₂ d₁₃ d₂₂ =
      Matrix.of ![![d₁₁, 0, 0, 0, d₁₂, d₁₃],
        ![0, 0, d₁₁, d₁₂ / 2, d₁₂ / 2, d₁₃],
        ![0, d₁₁, 0, d₁₂, 0, d₁₃],
        ![0, d₁₂ / 2, d₁₂, 0, d₂₂, 0],
        ![d₁₂, d₁₂ / 2, 0, d₂₂, 0, 0],
        ![d₁₃, d₁₃, d₁₃, 0, 0, 0]] := by
  rfl

private theorem sum_cell_example2Matrix (d₁₁ d₁₂ d₁₃ d₂₂ : ℝ) (p l : Fin 3) (i : Fin 6)
    (hi : i ∈ example2Partition.cell p) :
    ∑ k ∈ example2Partition.cell l, example2Matrix d₁₁ d₁₂ d₁₃ d₂₂ i k =
      Matrix.of ![![d₁₁, d₁₂, d₁₃], ![(3 / 2) * d₁₂, d₂₂, 0], ![3 * d₁₃, 0, 0]] p l := by
  fin_cases p <;> fin_cases i <;>
    (try { simp [example2Partition] at hi }) <;>
    fin_cases l <;>
    simp [example2Partition, example2Matrix_def] <;>
    ring

/-- The partition $\pi = \{\{1, 2, 3\}, \{4, 5\}, \{6\}\}$ is equitable for the $6 \times 6$
infection rate matrix $B$. -/
theorem isEquitable_example2Matrix (d₁₁ d₁₂ d₁₃ d₂₂ : ℝ) :
    example2Partition.IsEquitable (example2Matrix d₁₁ d₁₂ d₁₃ d₂₂) := by
  rw [NodePartition.isEquitable_iff]
  intro p l i hi j hj
  rw [sum_cell_example2Matrix d₁₁ d₁₂ d₁₃ d₂₂ p l i hi,
    sum_cell_example2Matrix d₁₁ d₁₂ d₁₃ d₂₂ p l j hj]

/-- The $3 \times 3$ quotient matrix $B^\pi$ of the $6 \times 6$ infection rate matrix $B$ equals
$\begin{pmatrix} d_{11} & d_{12} & d_{13} \\ \frac{3}{2} d_{12} & d_{22} & 0 \\
3 d_{13} & 0 & 0 \end{pmatrix}$. -/
theorem quotientMatrix_example2Matrix (d₁₁ d₁₂ d₁₃ d₂₂ : ℝ) :
    example2Partition.quotientMatrix (example2Matrix d₁₁ d₁₂ d₁₃ d₂₂) =
      Matrix.of ![![d₁₁, d₁₂, d₁₃], ![(3 / 2) * d₁₂, d₂₂, 0], ![3 * d₁₃, 0, 0]] := by
  ext p l
  rw [NodePartition.quotientMatrix_apply]
  exact sum_cell_example2Matrix d₁₁ d₁₂ d₁₃ d₂₂ p l
    (example2Partition.rep p) (example2Partition.rep_mem_cell p)

/-- Counterexample to the symmetric $3 \times 3$ matrix displayed for $B^\pi$ in the $6$-node
equitable partition example: for positive degrees $d_{11} = d_{12} = d_{13} = d_{22} = 1 > 0$,
curing rates $\tilde{\delta}_1 = \tilde{\delta}_2 = \tilde{\delta}_3 = 1 > 0$, and cell-constant
viral state $v = (1/2, 1/2, 1/2, 0, 0, 0)^T \in [0, 1]^6$, both the quotient matrix $B^\pi$ and
the reduced NIMFA vector field differ from those produced by the displayed symmetric matrix. -/
theorem example2Matrix_quotientMatrix_erratum_counterexample :
    ∃ (d₁₁ d₁₂ d₁₃ d₂₂ : ℝ), 0 < d₁₁ ∧ 0 < d₁₂ ∧ 0 < d₁₃ ∧ 0 < d₂₂ ∧
      (example2Matrix d₁₁ d₁₂ d₁₃ d₂₂).IsSymm ∧
      example2Partition.quotientMatrix (example2Matrix d₁₁ d₁₂ d₁₃ d₂₂) ≠
        Matrix.of ![![d₁₁, d₁₂, d₁₃], ![d₁₂, d₂₂, 0], ![d₁₃, 0, 0]] ∧
      let rep : Fin 3 → Fin 6 := ![0, 3, 5]
      let δ : Fin 6 → ℝ := fun _ ↦ 1
      let v : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 0, 0, 0]
      (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ example2Partition.IsCellConstantVec v ∧
        reducedVec rep (nimfaField δ (example2Matrix d₁₁ d₁₂ d₁₃ d₂₂) v) ≠
          nimfaField (reducedCuringRates rep δ)
            (Matrix.of ![![d₁₁, d₁₂, d₁₃], ![d₁₂, d₂₂, 0], ![d₁₃, 0, 0]])
            (reducedVec rep v) := by
  refine ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [example2Matrix_def]
  · rw [quotientMatrix_example2Matrix]
    intro heq
    have h20 := congr_fun (congr_fun heq 2) 0
    simp at h20
  · intro i
    fin_cases i <;> norm_num
  · rw [NodePartition.isCellConstantVec_iff]
    intro l i hi j hj
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp_all [example2Partition]
  · intro heq
    have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) heq
    simp only [reducedVec_apply, nimfaField_apply, example2Matrix_def,
      reducedCuringRates_apply, Fin.sum_univ_six, Fin.sum_univ_three,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons] at h2
    norm_num at h2

end Papers.arxiv_2102_13151
