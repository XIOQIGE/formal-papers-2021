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

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2102_13151.PodInvariance

import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Reduced Vectors, Quotient Matrices, Equitability, Lifting, and Partition Modes

This module formalizes reduced-size state/curing vectors, quotient matrices $B^\pi$, equitability
(`NodePartition.IsEquitable`), cell-constant lifting (`NodePartition.liftVec`), and partition
agitation modes (`NodePartition.agitationMode`, `NodePartition.partitionSubspace`) for Section 2 of
Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on networks: a
geometric approach"* (`arXiv:2102.13151v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.13151».reducedVec`, `Papers.«arxiv-2102.13151».reducedCuringRates`,
  `Papers.«arxiv-2102.13151».reducedCuringMatrix`
* `Papers.«arxiv-2102.13151».NodePartition.IsEquitable`,
  `Papers.«arxiv-2102.13151».NodePartition.quotientMatrix`,
  `Papers.«arxiv-2102.13151».NodePartition.IsCellConstantVec`,
  `Papers.«arxiv-2102.13151».NodePartition.liftVec`
* `Papers.«arxiv-2102.13151».NodePartition.agitationMode`,
  `Papers.«arxiv-2102.13151».NodePartition.partitionSubspace`,
  `Papers.«arxiv-2102.13151».NodePartition.finrank_partitionSubspace`,
  `Papers.«arxiv-2102.13151».NodePartition.mem_partitionSubspace_iff`

## Source correspondence

* `\label{def:equitable_partition}`, `\label{khbrffdg}`, `\label{definition_S_pi}`
  (`main.tex:175-196`): `NodePartition.IsEquitable`, `NodePartition.quotientMatrix`,
  `NodePartition.sum_cell_eq_quotientMatrix`, `reducedVec`, `reducedCuringRates`,
  `reducedCuringMatrix`
* `\label{khjbsenrggaserdtgttr}` (`main.tex:202-211`):
  `NodePartition.agitationMode`, `NodePartition.orthonormal_agitationMode`,
  `NodePartition.partitionSubspace`, `NodePartition.mem_partitionSubspace_iff`

## Formalization notes

None in the definitions and basic partition identities of this module.
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix
open scoped RealInnerProductSpace

/-! ### Reduced-size vectors and curing matrices along cell representatives -/

/-- The reduced-size viral state vector $v^\pi = (v_{i_1}, \dots, v_{i_r})^T \in \mathbb{R}^r$
obtained by sampling $v$ at cell representatives $i_l \in \mathcal{N}_l$. -/
def reducedVec {N r : ℕ} (rep : Fin r → Fin N)
    (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun l ↦ v (rep l))

theorem reducedVec_def {N r : ℕ} (rep : Fin r → Fin N) (v : EuclideanSpace ℝ (Fin N)) :
    reducedVec rep v = WithLp.toLp 2 (fun l ↦ v (rep l)) := by
  rfl

@[simp, grind =]
theorem reducedVec_apply {N r : ℕ} (rep : Fin r → Fin N)
    (v : EuclideanSpace ℝ (Fin N)) (l : Fin r) :
    reducedVec rep v l = v (rep l) := by
  rfl

/-- The reduced-size curing rates $(\delta_{i_1}, \dots, \delta_{i_r})$ sampled at cell
representatives $i_l \in \mathcal{N}_l$. -/
def reducedCuringRates {N r : ℕ} (rep : Fin r → Fin N) (δ : Fin N → ℝ) : Fin r → ℝ :=
  fun l ↦ δ (rep l)

theorem reducedCuringRates_def {N r : ℕ} (rep : Fin r → Fin N) (δ : Fin N → ℝ) :
    reducedCuringRates rep δ = fun l ↦ δ (rep l) := by
  rfl

@[simp, grind =]
theorem reducedCuringRates_apply {N r : ℕ} (rep : Fin r → Fin N)
    (δ : Fin N → ℝ) (l : Fin r) :
    reducedCuringRates rep δ l = δ (rep l) := by
  rfl

/-- The $r \times r$ reduced-size curing rate matrix
$S^\pi = \mathrm{diag}(\delta_{i_1}, \dots, \delta_{i_r})$. -/
def reducedCuringMatrix {N r : ℕ} (rep : Fin r → Fin N) (δ : Fin N → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  curingMatrix (reducedCuringRates rep δ)

theorem reducedCuringMatrix_def {N r : ℕ} (rep : Fin r → Fin N) (δ : Fin N → ℝ) :
    reducedCuringMatrix rep δ = curingMatrix (reducedCuringRates rep δ) := by
  rfl

/-! ### Quotient matrix, equitability, and cell-constant lifting -/

namespace NodePartition

variable {N r : ℕ}

/-- The $r \times r$ quotient matrix $B^\pi$ with entries
$(B^\pi)_{pl} = d_{pl} = \sum_{k \in \mathcal{N}_l} \beta_{i_p k}$. -/
noncomputable def quotientMatrix (π : NodePartition N r)
    (B : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun p l ↦ ∑ k ∈ π.cell l, B (π.rep p) k

theorem quotientMatrix_def (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.quotientMatrix B = fun p l ↦ ∑ k ∈ π.cell l, B (π.rep p) k := by
  rfl

@[simp, grind =]
theorem quotientMatrix_apply (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ)
    (p l : Fin r) :
    π.quotientMatrix B p l = ∑ k ∈ π.cell l, B (π.rep p) k := by
  rfl

/-- Equitability of a node partition $\pi = \{\mathcal{N}_1, \dots, \mathcal{N}_r\}$ for an
infection rate matrix $B$, defined via `PaperLib`'s `Matrix.IsEquitablePartition`:
every node $i \in \mathcal{N}_p$ has constant cell row sum $(B^\pi)_{pl}$. -/
def IsEquitable (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Matrix.IsEquitablePartition π.cellOf (π.quotientMatrix B) B

theorem isEquitable_def (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.IsEquitable B = Matrix.IsEquitablePartition π.cellOf (π.quotientMatrix B) B := by
  rfl

/-- Direct equivalence between `π.IsEquitable B` and `Matrix.IsEquitablePartition`. -/
theorem isEquitable_iff_matrix (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.IsEquitable B ↔ Matrix.IsEquitablePartition π.cellOf (π.quotientMatrix B) B :=
  Iff.rfl

@[simp, grind =]
theorem isEquitable_iff (π : NodePartition N r) (B : Matrix (Fin N) (Fin N) ℝ) :
    π.IsEquitable B ↔
      ∀ p l : Fin r, ∀ i ∈ π.cell p, ∀ j ∈ π.cell p,
        ∑ k ∈ π.cell l, B i k = ∑ k ∈ π.cell l, B j k := by
  rw [isEquitable_iff_matrix, Matrix.isEquitablePartition_iff]
  constructor
  · intro h p l i hi j hj
    have hi' := h i l
    have hj' := h j l
    rw [π.filter_cellOf_eq l, π.cellOf_eq_of_mem hi] at hi'
    rw [π.filter_cellOf_eq l, π.cellOf_eq_of_mem hj] at hj'
    exact hi'.trans hj'.symm
  · intro h i b
    rw [π.filter_cellOf_eq b, quotientMatrix_apply]
    exact h (π.cellOf i) b i (π.cellOf_mem i) (π.rep (π.cellOf i))
      (π.rep_mem_cell (π.cellOf i))

/-- For an equitable partition $\pi$, the sum $\sum_{k \in \mathcal{N}_l} \beta_{ik}$ equals
$(B^\pi)_{pl}$ for every node $i \in \mathcal{N}_p$. -/
theorem sum_cell_eq_quotientMatrix {π : NodePartition N r} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : π.IsEquitable B) {p l : Fin r} {i : Fin N} (hi : i ∈ π.cell p) :
    ∑ k ∈ π.cell l, B i k = π.quotientMatrix B p l := by
  have hi' := ((π.isEquitable_iff_matrix B).mp hB) i l
  rwa [π.filter_cellOf_eq l, π.cellOf_eq_of_mem hi] at hi'

/-- A node-indexed function $x : \mathrm{Fin}\, N \to \mathbb{R}$ is constant on each cell of $\pi$
if $x_i = x_j$ whenever $i, j \in \mathcal{N}_l$. -/
def IsCellConstantVec (π : NodePartition N r) (x : Fin N → ℝ) : Prop :=
  ∀ l : Fin r, ∀ i ∈ π.cell l, ∀ j ∈ π.cell l, x i = x j

theorem isCellConstantVec_def (π : NodePartition N r) (x : Fin N → ℝ) :
    π.IsCellConstantVec x = ∀ l : Fin r, ∀ i ∈ π.cell l, ∀ j ∈ π.cell l, x i = x j := by
  rfl

@[simp, grind =]
theorem isCellConstantVec_iff (π : NodePartition N r) (x : Fin N → ℝ) :
    π.IsCellConstantVec x ↔ ∀ l : Fin r, ∀ i ∈ π.cell l, ∀ j ∈ π.cell l, x i = x j := by
  rfl

/-- The lifted vector in $\mathbb{R}^N$ assigning the $l$-th component $w_l$ of
$w \in \mathbb{R}^r$ to every node $i \in \mathcal{N}_l$. -/
noncomputable def liftVec (π : NodePartition N r)
    (w : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ w (π.cellOf i))

theorem liftVec_def (π : NodePartition N r) (w : EuclideanSpace ℝ (Fin r)) :
    π.liftVec w = WithLp.toLp 2 (fun i ↦ w (π.cellOf i)) := by
  rfl

@[simp, grind =]
theorem liftVec_apply (π : NodePartition N r) (w : EuclideanSpace ℝ (Fin r)) (i : Fin N) :
    π.liftVec w i = w (π.cellOf i) := by
  rfl

/-- Every lifted vector `π.liftVec w` is constant on the cells of `π`. -/
theorem isCellConstantVec_liftVec (π : NodePartition N r) (w : EuclideanSpace ℝ (Fin r)) :
    π.IsCellConstantVec (π.liftVec w) := by
  rw [isCellConstantVec_iff]
  intro l i hi j hj
  simp [π.cellOf_eq_of_mem hi, π.cellOf_eq_of_mem hj]

/-- Lifting the reduced vector of a cell-constant vector $v \in \mathbb{R}^N$ recovers $v$. -/
theorem liftVec_reducedVec_of_isCellConstantVec (π : NodePartition N r)
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l)
    {v : EuclideanSpace ℝ (Fin N)} (hv : π.IsCellConstantVec v) :
    π.liftVec (reducedVec rep v) = v := by
  ext i
  rw [liftVec_apply, reducedVec_apply]
  exact (π.isCellConstantVec_iff v).mp hv (π.cellOf i)
    (rep (π.cellOf i)) (hrep (π.cellOf i)) i (π.cellOf_mem i)

/-- Reducing a lifted vector `π.liftVec w` along any system of cell representatives recovers `w`. -/
@[simp]
theorem reducedVec_liftVec (π : NodePartition N r)
    {rep : Fin r → Fin N} (hrep : ∀ l, rep l ∈ π.cell l) (w : EuclideanSpace ℝ (Fin r)) :
    reducedVec rep (π.liftVec w) = w := by
  ext l
  simp [π.cellOf_eq_of_mem (hrep l)]

/-! ### Partition agitation modes and subspace -/

/-- The normalized indicator agitation mode $y_l \in \mathbb{R}^N$ of cell $\mathcal{N}_l$,
defined by $(y_l)_i = 1 / \sqrt{|\mathcal{N}_l|}$ if $i \in \mathcal{N}_l$ and $0$ otherwise. -/
noncomputable def agitationMode (π : NodePartition N r) (l : Fin r) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ if i ∈ π.cell l then 1 / Real.sqrt (π.cell l).card else 0)

theorem agitationMode_def (π : NodePartition N r) :
    π.agitationMode =
      fun l ↦ WithLp.toLp 2
        (fun i ↦ if i ∈ π.cell l then 1 / Real.sqrt (π.cell l).card else 0) := by
  rfl

@[simp, grind =]
theorem agitationMode_apply (π : NodePartition N r) (l : Fin r) (i : Fin N) :
    π.agitationMode l i = if i ∈ π.cell l then 1 / Real.sqrt (π.cell l).card else 0 := by
  rfl

/-- The agitation modes $y_1, \dots, y_r$ associated with the cells of a partition $\pi$ are
orthonormal. -/
theorem orthonormal_agitationMode (π : NodePartition N r) :
    Orthonormal ℝ π.agitationMode := by
  rw [orthonormal_iff_ite]
  intro l p
  rw [PiLp.inner_apply]
  by_cases hlp : l = p
  · subst hlp
    simp only [RCLike.inner_apply, conj_trivial, agitationMode_apply, mem_cell_iff_cellOf_eq,
      ↓reduceIte]
    rw [← π.sum_biUnion_cell]
    rw [Finset.sum_eq_single l]
    · have hpos : (0 : ℝ) < (π.cell l).card := Nat.cast_pos.mpr (π.card_cell_pos l)
      have hsum :
          (∑ x ∈ π.cell l,
            (if π.cellOf x = l then 1 / Real.sqrt (π.cell l).card else 0) *
              (if π.cellOf x = l then 1 / Real.sqrt (π.cell l).card else 0)) =
            ∑ _x ∈ π.cell l,
              (1 / Real.sqrt (π.cell l).card) * (1 / Real.sqrt (π.cell l).card) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [π.cellOf_eq_of_mem hx]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      field_simp [Real.sqrt_ne_zero'.mpr hpos]
      exact (Real.sq_sqrt hpos.le).symm
    · intro q _ hql
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp [π.cellOf_eq_of_mem hx, hql]
    · simp
  · simp only [hlp, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, agitationMode_apply, mem_cell_iff_cellOf_eq]
    by_cases hil : π.cellOf i = l <;> simp [hil, hlp]

/-- Entrywise multiplication of two partition agitation modes:
$\mathrm{diag}(y_l) y_p = \frac{1}{\sqrt{|\mathcal{N}_l|}} y_l$ if $l = p$, and $0$ otherwise. -/
theorem diagVecMul_agitationMode (π : NodePartition N r) (l p : Fin r) :
    diagVecMul (π.agitationMode l) (π.agitationMode p) =
      if l = p then (1 / Real.sqrt (π.cell l).card) • π.agitationMode l else 0 := by
  ext i
  by_cases hlp : l = p
  · subst hlp
    by_cases hi : i ∈ π.cell l <;> simp [hi]
  · simp only [hlp, ↓reduceIte, diagVecMul_apply, agitationMode_apply, mem_cell_iff_cellOf_eq,
      PiLp.zero_apply]
    by_cases hil : π.cellOf i = l <;> simp [hil, hlp]

/-- The linear combination $\sum_{l=1}^r \sqrt{|\mathcal{N}_l|} y_l$ of the partition agitation
modes equals the all-ones vector $u$. -/
theorem sum_sqrt_card_smul_agitationMode (π : NodePartition N r) :
    ∑ l : Fin r, Real.sqrt (π.cell l).card • π.agitationMode l = allOnesVec N := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, allOnesVec_apply]
  rw [Finset.sum_eq_single (π.cellOf i)]
  · have hpos : (0 : ℝ) < (π.cell (π.cellOf i)).card :=
      Nat.cast_pos.mpr (π.card_cell_pos (π.cellOf i))
    have hne : Real.sqrt (π.cell (π.cellOf i)).card ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    simp [mul_inv_cancel₀ hne]
  · intro l _ hne
    simp [Ne.symm hne]
  · simp

/-- Decomposition of a lifted vector `π.liftVec w` in the partition agitation mode basis:
$\mathrm{lift}(w) = \sum_{l=1}^r (\sqrt{|\mathcal{N}_l|} w_l) y_l$. -/
theorem liftVec_eq_sum_agitationMode (π : NodePartition N r) (w : EuclideanSpace ℝ (Fin r)) :
    π.liftVec w = ∑ l : Fin r, (Real.sqrt (π.cell l).card * w l) • π.agitationMode l := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, liftVec_apply]
  rw [Finset.sum_eq_single (π.cellOf i)]
  · have hpos : (0 : ℝ) < (π.cell (π.cellOf i)).card :=
      Nat.cast_pos.mpr (π.card_cell_pos (π.cellOf i))
    have hne : Real.sqrt (π.cell (π.cellOf i)).card ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    simp only [PiLp.smul_apply, agitationMode_apply, mem_cell_iff_cellOf_eq, ↓reduceIte,
      smul_eq_mul]
    field_simp
  · intro l _ hne
    simp [Ne.symm hne]
  · simp

/-- The $r$-dimensional partition subspace $\mathcal{V}_\pi = \mathrm{span}\{y_1, \dots, y_r\}$
spanned by the normalized cell indicator modes of $\pi$. -/
noncomputable def partitionSubspace (π : NodePartition N r) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  podSubspace π.agitationMode

theorem partitionSubspace_def (π : NodePartition N r) :
    π.partitionSubspace = podSubspace π.agitationMode := by
  rfl

/-- The dimension of the partition subspace $\mathcal{V}_\pi$ equals the number of cells $r$. -/
theorem finrank_partitionSubspace (π : NodePartition N r) :
    Module.finrank ℝ π.partitionSubspace = r := by
  rw [partitionSubspace_def, podSubspace_def,
    finrank_span_eq_card π.orthonormal_agitationMode.linearIndependent, Fintype.card_fin]

/-- A vector $v \in \mathbb{R}^N$ belongs to the partition subspace
$\mathcal{V}_\pi = \mathrm{span}\{y_1, \dots, y_r\}$ if and only if $v$ is constant on each cell
of $\pi$. -/
theorem mem_partitionSubspace_iff (π : NodePartition N r) (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ π.partitionSubspace ↔ π.IsCellConstantVec v := by
  rw [partitionSubspace_def, mem_podSubspace_iff_exists_podRecon]
  constructor
  · rintro ⟨c, rfl⟩
    rw [isCellConstantVec_iff]
    intro l i hi j hj
    simp only [podRecon_apply, agitationMode_apply, mem_cell_iff_cellOf_eq,
      π.cellOf_eq_of_mem hi, π.cellOf_eq_of_mem hj]
  · intro hv
    refine ⟨fun l ↦ Real.sqrt (π.cell l).card * reducedVec π.rep v l, ?_⟩
    rw [podRecon_def, ← π.liftVec_eq_sum_agitationMode (reducedVec π.rep v)]
    exact π.liftVec_reducedVec_of_isCellConstantVec π.rep_mem_cell hv

end NodePartition

end Papers.arxiv_2102_13151
