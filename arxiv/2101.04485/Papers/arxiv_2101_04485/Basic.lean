module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Co-simulation Formalism, Extractors, Rearrangement, Time Partitions, and Coupling

This module formalizes Section 2 (Formalism and notations) of Yohan Eguillon, Bruno Lacabanne, and
Damien Tromeur-Dervout, *IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc*
(`arXiv:2101.04485`).

## Main declarations

- **Explicit ODE co-simulation systems and block indexing**:
  `Papers.«arxiv-2101.04485».ExplicitSystem`,
  `Papers.«arxiv-2101.04485».ExplicitSystem.IsSolution`,
  `Papers.«arxiv-2101.04485».totalDim`, `Papers.«arxiv-2101.04485».blockOffset`,
  `Papers.«arxiv-2101.04485».blockEquiv`, `Papers.«arxiv-2101.04485».concatVec`,
  `Papers.«arxiv-2101.04485».restrictVec`.
- **Extractor matrices**:
  `Papers.«arxiv-2101.04485».extractorMatrix`,
  `Papers.«arxiv-2101.04485».extractorMatrix_mem_zero_one`,
  `Papers.«arxiv-2101.04485».extractorMatrix_mulVec_concatVec`,
  `Papers.«arxiv-2101.04485».extractorMatrix_mulVec`,
  `Papers.«arxiv-2101.04485».extractorMatrix_mul_transpose_self`,
  `Papers.«arxiv-2101.04485».extractorMatrix_mul_transpose_ne`,
  `Papers.«arxiv-2101.04485».sum_transpose_mul_extractorMatrix`.
- **Rearrangement operator**:
  `Papers.«arxiv-2101.04485».interleaveVec`, `Papers.«arxiv-2101.04485».stackVec`,
  `Papers.«arxiv-2101.04485».rearrangementMatrix`,
  `Papers.«arxiv-2101.04485».rearrangementMatrix_mem_zero_one`,
  `Papers.«arxiv-2101.04485».rearrangementMatrix_mulVec_interleaveVec`,
  `Papers.«arxiv-2101.04485».rearrangementMatrix_mul_transpose`,
  `Papers.«arxiv-2101.04485».rearrangementMatrix_transpose_mul`,
  `Papers.«arxiv-2101.04485».isUnit_rearrangementMatrix`,
  `Papers.«arxiv-2101.04485».erratum_rearrangement_dim_ne_totalDim`.
- **Macro-steps and time-domain partitions**:
  `Papers.«arxiv-2101.04485».MacroStep`, `Papers.«arxiv-2101.04485».MacroStep.interval`,
  `Papers.«arxiv-2101.04485».MacroStep.size`,
  `Papers.«arxiv-2101.04485».MacroStep.sInf_interval_eq`,
  `Papers.«arxiv-2101.04485».MacroStep.sSup_interval_eq`,
  `Papers.«arxiv-2101.04485».TimePartition`, `Papers.«arxiv-2101.04485».TimePartition.step`,
  `Papers.«arxiv-2101.04485».TimePartition.stepSize`,
  `Papers.«arxiv-2101.04485».TimePartition.sum_stepSize_eq`,
  `Papers.«arxiv-2101.04485».TimePartition.iUnion_interval_eq`,
  `Papers.«arxiv-2101.04485».TimePartition.pairwiseDisjoint_interval`,
  `Papers.«arxiv-2101.04485».TimePartition.single`.
- **Connection matrix, dispatching, and coupling condition**:
  `Papers.«arxiv-2101.04485».IsConnectionMatrix`,
  `Papers.«arxiv-2101.04485».isConnectionMatrix_iff_col_sum_one`,
  `Papers.«arxiv-2101.04485».IsConnectionMatrix.sourceOf`,
  `Papers.«arxiv-2101.04485».dispatch`,
  `Papers.«arxiv-2101.04485».IsConnectionMatrix.dispatch_eq_comp_sourceOf`,
  `Papers.«arxiv-2101.04485».IsConnectionMatrix.card_eq_of_existsUnique_row`,
  `Papers.«arxiv-2101.04485».IsConnectionMatrix.mul_transpose_eq_one_of_existsUnique_row`,
  `Papers.«arxiv-2101.04485».IsConnectionMatrix.transpose_mul_eq_one_of_existsUnique_row`,
  `Papers.«arxiv-2101.04485».IsConnectionMatrix.exists_equiv_of_existsUnique_row`,
  `Papers.«arxiv-2101.04485».couplingFn`, `Papers.«arxiv-2101.04485».CouplingCondition`,
  `Papers.«arxiv-2101.04485».couplingCondition_iff_eq_dispatch`,
  `Papers.«arxiv-2101.04485».couplingCondition_iff_forall_sourceOf`,
  `Papers.«arxiv-2101.04485».testCasePhi`,
  `Papers.«arxiv-2101.04485».isConnectionMatrix_testCasePhi`,
  `Papers.«arxiv-2101.04485».testCasePhi_mul_transpose`.

## Source correspondence

Anchored to `EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex`
(`arXiv:2101.04485v1`):
- Section 2.2 (Eqs. (1)–(2)): `ExplicitSystem`,
  `ExplicitSystem.IsSolution`, `totalDim`, `blockOffset`, `blockEquiv`, `concatVec`,
  `restrictVec`.
- Section 2.3 (Eqs. (3)–(5)): `extractorMatrix`, `interleaveVec`, `stackVec`,
  `rearrangementMatrix`, and their algebraic identities.
- Section 2.4 (Eqs. (6)–(8)): `MacroStep`, `TimePartition`, step-size summation, union, and
  pairwise disjointness.
- Section 2.7 (Eqs. (14)–(17)) and Section 5.2 (Eq. (32)):
  `IsConnectionMatrix`, `dispatch`, `couplingFn`, `CouplingCondition`, permutation-matrix
  characterization, and `testCasePhi`.

## Formalization notes

In Section 2.3 (line 186 of `EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex`), the text states
$R^{\underline{y}} \in M_{n_{\mathrm{out,tot}}, n_{\mathrm{out,tot}}}(\{0, 1\})$, whereas
Eq. (4) and Eq. (5) define
$R^{\underline{y}}$ as a $2 n_{\mathrm{out,tot}} \times 2 n_{\mathrm{out,tot}}$ block permutation
matrix acting on pairs of outputs and output derivatives. The formalization defines
`rearrangementMatrix` with dimensions $(n_{\mathrm{out,tot}} + n_{\mathrm{out,tot}}) \times
(n_{\mathrm{out,tot}} + n_{\mathrm{out,tot}})$ matching Eq. (4), and
records the dimension discrepancy in `erratum_rearrangement_dim_ne_totalDim`.
-/

namespace Papers.arxiv_2101_04485

open Matrix

public section

/-! ### Explicit ODE systems and block-vector concatenation -/

/-- An explicit ordinary differential equation system with `nSt` state variables, `nIn` inputs,
and `nOut` outputs, representing $\dot{x}_k(t) = f_k(t, x_k(t), u_k(t))$ and
$y_k(t) = g_k(t, x_k(t), u_k(t))$. -/
@[ext]
structure ExplicitSystem (nSt nIn nOut : ℕ) where
  /-- State derivative right-hand side $f_k(t, x, u)$. -/
  rhs : ℝ → (Fin nSt → ℝ) → (Fin nIn → ℝ) → (Fin nSt → ℝ)
  /-- Algebraic output map $g_k(t, x, u)$. -/
  out : ℝ → (Fin nSt → ℝ) → (Fin nIn → ℝ) → (Fin nOut → ℝ)

/-- A triple `(x, u, y)` of time-dependent state, input, and output trajectories is a solution of
the explicit system `S` on the time domain `I` if at every `t ∈ I`, `x` has derivative
`S.rhs t (x t) (u t)` and `y t = S.out t (x t) (u t)`. -/
def ExplicitSystem.IsSolution {nSt nIn nOut : ℕ} (S : ExplicitSystem nSt nIn nOut) (I : Set ℝ)
    (x : ℝ → Fin nSt → ℝ) (u : ℝ → Fin nIn → ℝ) (y : ℝ → Fin nOut → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (S.rhs t (x t) (u t)) t ∧ y t = S.out t (x t) (u t)

theorem ExplicitSystem.isSolution_def {nSt nIn nOut : ℕ} (S : ExplicitSystem nSt nIn nOut)
    (I : Set ℝ) (x : ℝ → Fin nSt → ℝ) (u : ℝ → Fin nIn → ℝ) (y : ℝ → Fin nOut → ℝ) :
    S.IsSolution I x u y =
      ∀ t ∈ I, HasDerivAt x (S.rhs t (x t) (u t)) t ∧ y t = S.out t (x t) (u t) := by
  rfl

@[simp, grind =]
theorem ExplicitSystem.isSolution_iff {nSt nIn nOut : ℕ} (S : ExplicitSystem nSt nIn nOut)
    (I : Set ℝ) (x : ℝ → Fin nSt → ℝ) (u : ℝ → Fin nIn → ℝ) (y : ℝ → Fin nOut → ℝ) :
    S.IsSolution I x u y ↔
      ∀ t ∈ I, HasDerivAt x (S.rhs t (x t) (u t)) t ∧ y t = S.out t (x t) (u t) := by
  rfl

/-- Total dimension $\sum_{k=1}^{n_{\mathrm{sys}}} d_k$ across `nSys` subsystems. -/
@[expose] def totalDim {nSys : ℕ} (dims : Fin nSys → ℕ) : ℕ :=
  ∑ k : Fin nSys, dims k

theorem totalDim_def {nSys : ℕ} (dims : Fin nSys → ℕ) :
    totalDim dims = ∑ k : Fin nSys, dims k :=
  rfl

/-- Starting offset $\sum_{l < k} d_l$ of subsystem `k` inside the concatenated vector of length
`totalDim dims`. -/
def blockOffset {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys) : ℕ :=
  ∑ l ∈ Finset.univ.filter (· < k), dims l

theorem blockOffset_def {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys) :
    blockOffset dims k = ∑ l ∈ Finset.univ.filter (· < k), dims l := by
  rfl

/-- The starting offset of the first block is zero. -/
@[simp, grind =]
theorem blockOffset_zero {nSys : ℕ} (dims : Fin (nSys + 1) → ℕ) :
    blockOffset dims 0 = 0 := by
  have h : Finset.univ.filter (fun l : Fin (nSys + 1) ↦ l < 0) = ∅ := by
    ext l
    simp
  rw [blockOffset_def, h, Finset.sum_empty]

/-- Moving from block `k` to block `k.succ` increases the offset by `dims k.castSucc`. -/
theorem blockOffset_succ {nSys : ℕ} (dims : Fin (nSys + 1) → ℕ) (k : Fin nSys) :
    blockOffset dims k.succ = blockOffset dims k.castSucc + dims k.castSucc := by
  have hset : Finset.univ.filter (fun l : Fin (nSys + 1) ↦ l < k.succ) =
      insert k.castSucc (Finset.univ.filter (fun l : Fin (nSys + 1) ↦ l < k.castSucc)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : k.castSucc ∉ Finset.univ.filter (fun l : Fin (nSys + 1) ↦ l < k.castSucc) := by
    simp
  rw [blockOffset_def, hset, Finset.sum_insert hnotmem, blockOffset_def, add_comm]

/-- For `k₁ < k₂`, the end of block `k₁` does not exceed the start of block `k₂`. -/
theorem blockOffset_add_le_of_lt {nSys : ℕ} (dims : Fin nSys → ℕ) {k₁ k₂ : Fin nSys}
    (h : k₁ < k₂) : blockOffset dims k₁ + dims k₁ ≤ blockOffset dims k₂ := by
  have hsub : insert k₁ (Finset.univ.filter (· < k₁)) ⊆ Finset.univ.filter (· < k₂) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rcases hl with rfl | hl
    · exact h
    · exact lt_trans hl h
  have hnotmem : k₁ ∉ Finset.univ.filter (· < k₁) := by simp
  calc
    blockOffset dims k₁ + dims k₁
        = ∑ l ∈ insert k₁ (Finset.univ.filter (· < k₁)), dims l := by
          rw [Finset.sum_insert hnotmem, blockOffset_def, add_comm]
    _ ≤ ∑ l ∈ Finset.univ.filter (· < k₂), dims l :=
          Finset.sum_le_sum_of_subset hsub
    _ = blockOffset dims k₂ := rfl

/-- The end of every block lies at or below `totalDim dims`. -/
theorem blockOffset_add_le_totalDim {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys) :
    blockOffset dims k + dims k ≤ totalDim dims := by
  have hnotmem : k ∉ Finset.univ.filter (· < k) := by simp
  calc
    blockOffset dims k + dims k
        = ∑ l ∈ insert k (Finset.univ.filter (· < k)), dims l := by
          rw [Finset.sum_insert hnotmem, blockOffset_def, add_comm]
    _ ≤ ∑ l ∈ Finset.univ, dims l :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = totalDim dims := rfl

/-- Any local index `j : Fin (dims k)` shifted by `blockOffset dims k` lies strictly below
`totalDim dims`. -/
theorem blockOffset_add_lt_totalDim {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (j : Fin (dims k)) : blockOffset dims k + j.val < totalDim dims :=
  lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (blockOffset_add_le_totalDim dims k)

/-- Global indices coming from distinct blocks cannot coincide. -/
theorem blockOffset_add_ne_of_ne {nSys : ℕ} (dims : Fin nSys → ℕ) {k₁ k₂ : Fin nSys}
    (hne : k₁ ≠ k₂) (j₁ : Fin (dims k₁)) (j₂ : Fin (dims k₂)) :
    blockOffset dims k₁ + j₁.val ≠ blockOffset dims k₂ + j₂.val := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := blockOffset_add_le_of_lt dims hlt
    omega
  · have hle := blockOffset_add_le_of_lt dims hgt
    omega

/-- Equality of shifted block indices implies equality of both block and local indices. -/
theorem blockOffset_add_inj {nSys : ℕ} (dims : Fin nSys → ℕ) {k₁ k₂ : Fin nSys}
    {j₁ : Fin (dims k₁)} {j₂ : Fin (dims k₂)}
    (h : blockOffset dims k₁ + j₁.val = blockOffset dims k₂ + j₂.val) :
    (⟨k₁, j₁⟩ : Σ k : Fin nSys, Fin (dims k)) = ⟨k₂, j₂⟩ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    exact blockOffset_add_ne_of_ne dims hne j₁ j₂ h
  subst hk
  have hj : j₁ = j₂ := Fin.ext (Nat.add_left_cancel h)
  subst hj
  rfl

private theorem exists_block_of_lt_totalDim {nSys : ℕ} (dims : Fin nSys → ℕ) (m : ℕ)
    (hm : m < totalDim dims) :
    ∃ (k : Fin nSys) (j : Fin (dims k)), blockOffset dims k + j.val = m := by
  induction nSys with
  | zero =>
    simp [totalDim] at hm
  | succ n ih =>
    have htotal : totalDim dims =
        totalDim (fun l : Fin n ↦ dims l.castSucc) + dims (Fin.last n) := by
      simp [totalDim, Fin.sum_univ_castSucc]
    have hlast_off :
        blockOffset dims (Fin.last n) = totalDim (fun l : Fin n ↦ dims l.castSucc) := by
      rw [blockOffset_def, totalDim]
      have hset : Finset.univ.filter (fun l : Fin (n + 1) ↦ l < Fin.last n) =
          Finset.univ.map Fin.castSuccEmb := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        constructor
        · intro hl
          exact ⟨⟨l.val, hl⟩, by ext; rfl⟩
        · rintro ⟨a, rfl⟩
          exact a.isLt
      rw [hset, Finset.sum_map]
      rfl
    by_cases hlt : m < totalDim (fun l : Fin n ↦ dims l.castSucc)
    · obtain ⟨k, j, hkj⟩ := ih (fun l : Fin n ↦ dims l.castSucc) hlt
      refine ⟨k.castSucc, j, ?_⟩
      have hoff : blockOffset dims k.castSucc =
          blockOffset (fun l : Fin n ↦ dims l.castSucc) k := by
        rw [blockOffset_def, blockOffset_def]
        have hset : Finset.univ.filter (fun l : Fin (n + 1) ↦ l < k.castSucc) =
            (Finset.univ.filter (fun l : Fin n ↦ l < k)).map Fin.castSuccEmb := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          constructor
          · intro hl
            have hl' : l.val < n := lt_trans hl k.isLt
            exact ⟨⟨l.val, hl'⟩, hl, by ext; rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ha
        rw [hset, Finset.sum_map]
        rfl
      rw [hoff, hkj]
    · have hge : blockOffset dims (Fin.last n) ≤ m := by
        rw [hlast_off]
        exact le_of_not_gt hlt
      have hsub : m - blockOffset dims (Fin.last n) < dims (Fin.last n) := by
        omega
      refine ⟨Fin.last n, ⟨m - blockOffset dims (Fin.last n), hsub⟩, ?_⟩
      dsimp only
      omega

/-- Canonical equivalence between the disjoint union of local block indices `(Σ k, Fin (dims k))`
and global indices `Fin (totalDim dims)`, sending `⟨k, j⟩` to `blockOffset dims k + j.val`. -/
noncomputable def blockEquiv {nSys : ℕ} (dims : Fin nSys → ℕ) :
    (Σ k : Fin nSys, Fin (dims k)) ≃ Fin (totalDim dims) :=
  Equiv.ofBijective
    (fun p ↦ ⟨blockOffset dims p.1 + p.2.val, blockOffset_add_lt_totalDim dims p.1 p.2⟩)
    ⟨fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h ↦ blockOffset_add_inj dims (congrArg Fin.val h),
     fun m ↦ by
       obtain ⟨k, j, hkj⟩ := exists_block_of_lt_totalDim dims m.val m.isLt
       exact ⟨⟨k, j⟩, Fin.ext hkj⟩⟩

@[simp, grind =]
theorem blockEquiv_apply_val {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys) (j : Fin (dims k)) :
    (blockEquiv dims ⟨k, j⟩).val = blockOffset dims k + j.val := by
  rfl

theorem blockEquiv_symm_apply_of_eq {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (j : Fin (dims k)) (m : Fin (totalDim dims)) (hm : m.val = blockOffset dims k + j.val) :
    (blockEquiv dims).symm m = ⟨k, j⟩ := by
  have hm' : m = blockEquiv dims ⟨k, j⟩ := Fin.ext hm
  rw [hm', Equiv.symm_apply_apply]

/-- Concatenation `(v₁ᵀ, ..., v_{nSys}ᵀ)ᵀ` of subsystem vectors into a global vector of length
`totalDim dims`. -/
noncomputable def concatVec {nSys : ℕ} (dims : Fin nSys → ℕ) (v : ∀ k, Fin (dims k) → ℝ) :
    Fin (totalDim dims) → ℝ :=
  fun m ↦
    let p := (blockEquiv dims).symm m
    v p.1 p.2

theorem concatVec_def {nSys : ℕ} (dims : Fin nSys → ℕ) (v : ∀ k, Fin (dims k) → ℝ) :
    concatVec dims v = fun m ↦ v ((blockEquiv dims).symm m).1 ((blockEquiv dims).symm m).2 := by
  rfl

/-- Restriction of a global vector `w : Fin (totalDim dims) → ℝ` to subsystem `k`. -/
def restrictVec {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys) (w : Fin (totalDim dims) → ℝ) :
    Fin (dims k) → ℝ :=
  fun j ↦ w ⟨blockOffset dims k + j.val, blockOffset_add_lt_totalDim dims k j⟩

theorem restrictVec_def {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (w : Fin (totalDim dims) → ℝ) :
    restrictVec dims k w =
      fun j ↦ w ⟨blockOffset dims k + j.val, blockOffset_add_lt_totalDim dims k j⟩ := by
  rfl

@[simp, grind =]
theorem restrictVec_apply {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (w : Fin (totalDim dims) → ℝ) (j : Fin (dims k)) :
    restrictVec dims k w j =
      w ⟨blockOffset dims k + j.val, blockOffset_add_lt_totalDim dims k j⟩ := by
  rfl

@[simp, grind =]
theorem concatVec_apply_blockEquiv {nSys : ℕ} (dims : Fin nSys → ℕ)
    (v : ∀ k, Fin (dims k) → ℝ) (k : Fin nSys) (j : Fin (dims k)) :
    concatVec dims v (blockEquiv dims ⟨k, j⟩) = v k j := by
  rw [concatVec_def]
  dsimp only
  rw [Equiv.symm_apply_apply]

@[simp, grind =]
theorem restrictVec_concatVec {nSys : ℕ} (dims : Fin nSys → ℕ)
    (v : ∀ k, Fin (dims k) → ℝ) (k : Fin nSys) :
    restrictVec dims k (concatVec dims v) = v k := by
  funext j
  rw [restrictVec_apply]
  exact concatVec_apply_blockEquiv dims v k j

@[simp]
theorem concatVec_restrictVec {nSys : ℕ} (dims : Fin nSys → ℕ)
    (w : Fin (totalDim dims) → ℝ) :
    concatVec dims (fun k ↦ restrictVec dims k w) = w := by
  funext m
  rw [concatVec_def]
  dsimp only
  rw [restrictVec_apply]
  congr 1
  exact Fin.ext (congrArg Fin.val ((blockEquiv dims).apply_symm_apply m))

/-! ### Extractor matrices -/

/-- The extractor matrix $E_k^u \in M_{d_k, d_{\mathrm{tot}}}(\{0, 1\})$ for subsystem `k`, having
an identity block at columns `blockOffset dims k .. blockOffset dims k + dims k - 1` and zeros
elsewhere. -/
def extractorMatrix {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys) :
    Matrix (Fin (dims k)) (Fin (totalDim dims)) ℝ :=
  Matrix.of fun i j ↦ if j.val = blockOffset dims k + i.val then 1 else 0

theorem extractorMatrix_def {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys) :
    extractorMatrix dims k =
      Matrix.of fun i j ↦ if j.val = blockOffset dims k + i.val then 1 else 0 := by
  rfl

@[simp, grind =]
theorem extractorMatrix_apply {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (i : Fin (dims k)) (j : Fin (totalDim dims)) :
    extractorMatrix dims k i j = if j.val = blockOffset dims k + i.val then 1 else 0 := by
  rfl

/-- Every entry of `extractorMatrix dims k` lies in `{0, 1}`. -/
theorem extractorMatrix_mem_zero_one {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (i : Fin (dims k)) (j : Fin (totalDim dims)) :
    extractorMatrix dims k i j = 0 ∨ extractorMatrix dims k i j = 1 := by
  by_cases h : j.val = blockOffset dims k + i.val
  · right; simp [h]
  · left; simp [h]

/-- Multiplying a global vector by `extractorMatrix dims k` extracts subsystem `k`'s vector. -/
@[simp, grind =]
theorem extractorMatrix_mulVec {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (w : Fin (totalDim dims) → ℝ) :
    extractorMatrix dims k *ᵥ w = restrictVec dims k w := by
  funext i
  rw [Matrix.mulVec, dotProduct, restrictVec_apply]
  let j₀ : Fin (totalDim dims) :=
    ⟨blockOffset dims k + i.val, blockOffset_add_lt_totalDim dims k i⟩
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hne
    have hval : j.val ≠ blockOffset dims k + i.val := by
      intro heq
      exact hne (Fin.ext heq)
    simp [hval]
  · intro hmem
    exact (hmem (Finset.mem_univ j₀)).elim

/-- Applying `extractorMatrix dims k` to a concatenated vector recovers component `v k`. -/
@[grind =]
theorem extractorMatrix_mulVec_concatVec {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (v : ∀ l, Fin (dims l) → ℝ) :
    extractorMatrix dims k *ᵥ concatVec dims v = v k := by
  rw [extractorMatrix_mulVec, restrictVec_concatVec]

/-- For each subsystem `k`, $E_k E_k^T = I_{d_k}$. -/
@[simp, grind =]
theorem extractorMatrix_mul_transpose_self {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys) :
    extractorMatrix dims k * (extractorMatrix dims k)ᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let j₀ : Fin (totalDim dims) :=
    ⟨blockOffset dims k + i₁.val, blockOffset_add_lt_totalDim dims k i₁⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [extractorMatrix_apply, Matrix.transpose_apply, j₀, ↓reduceIte, one_mul]
    by_cases h : i₁ = i₂
    · subst h; simp
    · have hne : i₁.val ≠ i₂.val := fun heq ↦ h (Fin.ext heq)
      simp [h, hne]
  · intro j _ hne
    have hval : j.val ≠ blockOffset dims k + i₁.val := fun heq ↦ hne (Fin.ext heq)
    simp [hval]
  · intro hmem
    exact (hmem (Finset.mem_univ j₀)).elim

/-- For distinct subsystems `k₁ ≠ k₂`, $E_{k_1} E_{k_2}^T = 0$. -/
theorem extractorMatrix_mul_transpose_ne {nSys : ℕ} (dims : Fin nSys → ℕ) {k₁ k₂ : Fin nSys}
    (hne : k₁ ≠ k₂) :
    extractorMatrix dims k₁ * (extractorMatrix dims k₂)ᵀ = 0 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h₁ : j.val = blockOffset dims k₁ + i₁.val
  · have h₂ : j.val ≠ blockOffset dims k₂ + i₂.val := by
      rw [h₁]
      exact blockOffset_add_ne_of_ne dims hne i₁ i₂
    simp [Matrix.transpose_apply, h₂]
  · simp [h₁]

/-- The orthogonal projections $E_k^T E_k$ sum to the global identity matrix:
$\sum_k E_k^T E_k = I_{d_{\mathrm{tot}}}$. -/
theorem sum_transpose_mul_extractorMatrix {nSys : ℕ} (dims : Fin nSys → ℕ) :
    ∑ k : Fin nSys, (extractorMatrix dims k)ᵀ * extractorMatrix dims k = 1 := by
  ext m₁ m₂
  rw [Matrix.sum_apply, Matrix.one_apply]
  obtain ⟨k₀, j₀, hkj₀⟩ := exists_block_of_lt_totalDim dims m₁.val m₁.isLt
  rw [Finset.sum_eq_single k₀]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j₀]
    · simp only [Matrix.transpose_apply, extractorMatrix_apply, hkj₀, ↓reduceIte, one_mul]
      by_cases hm : m₁ = m₂
      · subst hm; simp
      · have hne : m₂.val ≠ m₁.val := fun heq ↦ hm (Fin.ext heq.symm)
        simp [hm, hne]
    · intro j _ hjne
      have hne : m₁.val ≠ blockOffset dims k₀ + j.val := by
        rw [← hkj₀]
        intro heq
        exact hjne (Fin.ext (Nat.add_left_cancel heq.symm))
      simp [Matrix.transpose_apply, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ j₀)).elim
  · intro k _ hkne
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : m₁.val ≠ blockOffset dims k + j.val := by
      rw [← hkj₀]
      exact blockOffset_add_ne_of_ne dims hkne.symm j₀ j
    simp [Matrix.transpose_apply, hne]
  · intro hmem
    exact (hmem (Finset.mem_univ k₀)).elim

/-! ### Rearrangement operator for values and derivatives -/

private theorem interleave_val_lt {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (b : Bool) (j : Fin (dims k)) :
    2 * blockOffset dims k + (if b then dims k else 0) + j.val <
      totalDim dims + totalDim dims := by
  have hle := blockOffset_add_le_totalDim dims k
  cases b <;> simp <;> omega

private theorem stack_val_lt {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (b : Bool) (j : Fin (dims k)) :
    (if b then totalDim dims else 0) + blockOffset dims k + j.val <
      totalDim dims + totalDim dims := by
  have hlt := blockOffset_add_lt_totalDim dims k j
  cases b <;> simp <;> omega

private def interleaveIndex {nSys : ℕ} (dims : Fin nSys → ℕ)
    (p : (Σ k : Fin nSys, Fin (dims k)) × Bool) : Fin (totalDim dims + totalDim dims) :=
  ⟨2 * blockOffset dims p.1.1 + (if p.2 then dims p.1.1 else 0) + p.1.2.val,
    interleave_val_lt dims p.1.1 p.2 p.1.2⟩

private def stackIndex {nSys : ℕ} (dims : Fin nSys → ℕ)
    (p : (Σ k : Fin nSys, Fin (dims k)) × Bool) : Fin (totalDim dims + totalDim dims) :=
  ⟨(if p.2 then totalDim dims else 0) + blockOffset dims p.1.1 + p.1.2.val,
    stack_val_lt dims p.1.1 p.2 p.1.2⟩

private theorem interleaveIndex_injective {nSys : ℕ} (dims : Fin nSys → ℕ) :
    Function.Injective (interleaveIndex dims) := by
  rintro ⟨⟨k₁, j₁⟩, b₁⟩ ⟨⟨k₂, j₂⟩, b₂⟩ h
  have hval : 2 * blockOffset dims k₁ + (if b₁ then dims k₁ else 0) + j₁.val =
      2 * blockOffset dims k₂ + (if b₂ then dims k₂ else 0) + j₂.val :=
    congrArg Fin.val h
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := blockOffset_add_le_of_lt dims hlt
      cases b₁ <;> cases b₂ <;> simp at hval <;> omega
    · have hle := blockOffset_add_le_of_lt dims hgt
      cases b₁ <;> cases b₂ <;> simp at hval <;> omega
  subst hk
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
  subst hb
  have hj : j₁ = j₂ := by
    apply Fin.ext
    cases b₁ <;> simp at hval <;> omega
  subst hj
  rfl

private theorem stackIndex_injective {nSys : ℕ} (dims : Fin nSys → ℕ) :
    Function.Injective (stackIndex dims) := by
  rintro ⟨⟨k₁, j₁⟩, b₁⟩ ⟨⟨k₂, j₂⟩, b₂⟩ h
  have hval : (if b₁ then totalDim dims else 0) + blockOffset dims k₁ + j₁.val =
      (if b₂ then totalDim dims else 0) + blockOffset dims k₂ + j₂.val :=
    congrArg Fin.val h
  have hlt₁ := blockOffset_add_lt_totalDim dims k₁ j₁
  have hlt₂ := blockOffset_add_lt_totalDim dims k₂ j₂
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
  subst hb
  have hblock : blockOffset dims k₁ + j₁.val = blockOffset dims k₂ + j₂.val := by
    cases b₁ <;> simp at hval <;> omega
  have hp := blockOffset_add_inj dims hblock
  exact Prod.ext hp rfl

private theorem exists_interleave_of_lt {nSys : ℕ} (dims : Fin nSys → ℕ) (m : ℕ)
    (hm : m < totalDim dims + totalDim dims) :
    ∃ p : (Σ k : Fin nSys, Fin (dims k)) × Bool, (interleaveIndex dims p).val = m := by
  have hsum : totalDim (fun k : Fin nSys ↦ dims k + dims k) = totalDim dims + totalDim dims := by
    simp [totalDim, Finset.sum_add_distrib]
  have hm' : m < totalDim (fun k : Fin nSys ↦ dims k + dims k) := hsum ▸ hm
  obtain ⟨k, j, hkj⟩ := exists_block_of_lt_totalDim (fun k : Fin nSys ↦ dims k + dims k) m hm'
  have hoff : blockOffset (fun l : Fin nSys ↦ dims l + dims l) k = 2 * blockOffset dims k := by
    simp [blockOffset, Finset.sum_add_distrib, two_mul]
  rw [hoff] at hkj
  by_cases hj : j.val < dims k
  · refine ⟨(⟨k, ⟨j.val, hj⟩⟩, false), ?_⟩
    simpa [interleaveIndex] using hkj
  · refine ⟨(⟨k, ⟨j.val - dims k, by omega⟩⟩, true), ?_⟩
    simp only [interleaveIndex, ↓reduceIte]
    omega

private theorem exists_stack_of_lt {nSys : ℕ} (dims : Fin nSys → ℕ) (m : ℕ)
    (hm : m < totalDim dims + totalDim dims) :
    ∃ p : (Σ k : Fin nSys, Fin (dims k)) × Bool, (stackIndex dims p).val = m := by
  by_cases hlt : m < totalDim dims
  · obtain ⟨k, j, hkj⟩ := exists_block_of_lt_totalDim dims m hlt
    refine ⟨(⟨k, j⟩, false), ?_⟩
    simpa [stackIndex] using hkj
  · have hsub : m - totalDim dims < totalDim dims := by omega
    obtain ⟨k, j, hkj⟩ := exists_block_of_lt_totalDim dims (m - totalDim dims) hsub
    refine ⟨(⟨k, j⟩, true), ?_⟩
    simp only [stackIndex, ↓reduceIte]
    omega

/-- Equivalence indexing interleaved pairs `(y₁, dy₁, ..., y_{nSys}, dy_{nSys})`. -/
noncomputable def interleaveEquiv {nSys : ℕ} (dims : Fin nSys → ℕ) :
    ((Σ k : Fin nSys, Fin (dims k)) × Bool) ≃ Fin (totalDim dims + totalDim dims) :=
  Equiv.ofBijective
    (fun p ↦ ⟨2 * blockOffset dims p.1.1 + (if p.2 then dims p.1.1 else 0) + p.1.2.val,
      by exact interleave_val_lt dims p.1.1 p.2 p.1.2⟩)
    ⟨fun p₁ p₂ h ↦ by exact interleaveIndex_injective dims h,
     fun m ↦ by
       obtain ⟨p, hp⟩ := exists_interleave_of_lt dims m.val m.isLt
       exact ⟨p, Fin.ext hp⟩⟩

/-- Equivalence indexing stacked pairs `(y₁, ..., y_{nSys}, dy₁, ..., dy_{nSys})`. -/
noncomputable def stackEquiv {nSys : ℕ} (dims : Fin nSys → ℕ) :
    ((Σ k : Fin nSys, Fin (dims k)) × Bool) ≃ Fin (totalDim dims + totalDim dims) :=
  Equiv.ofBijective
    (fun p ↦ ⟨(if p.2 then totalDim dims else 0) + blockOffset dims p.1.1 + p.1.2.val,
      by exact stack_val_lt dims p.1.1 p.2 p.1.2⟩)
    ⟨fun p₁ p₂ h ↦ by exact stackIndex_injective dims h,
     fun m ↦ by
       obtain ⟨p, hp⟩ := exists_stack_of_lt dims m.val m.isLt
       exact ⟨p, Fin.ext hp⟩⟩

@[simp, grind =]
theorem interleaveEquiv_apply_val {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (j : Fin (dims k)) (b : Bool) :
    (interleaveEquiv dims (⟨k, j⟩, b)).val =
      2 * blockOffset dims k + (if b then dims k else 0) + j.val := by
  rfl

@[simp, grind =]
theorem stackEquiv_apply_val {nSys : ℕ} (dims : Fin nSys → ℕ) (k : Fin nSys)
    (j : Fin (dims k)) (b : Bool) :
    (stackEquiv dims (⟨k, j⟩, b)).val =
      (if b then totalDim dims else 0) + blockOffset dims k + j.val := by
  rfl

/-- Permutation on `Fin (totalDim dims + totalDim dims)` mapping stacked output/derivative indices
to their interleaved positions. -/
noncomputable def rearrangementPerm {nSys : ℕ} (dims : Fin nSys → ℕ) :
    Equiv.Perm (Fin (totalDim dims + totalDim dims)) :=
  (stackEquiv dims).symm.trans (interleaveEquiv dims)

@[simp, grind =]
theorem rearrangementPerm_stackEquiv {nSys : ℕ} (dims : Fin nSys → ℕ)
    (p : (Σ k : Fin nSys, Fin (dims k)) × Bool) :
    rearrangementPerm dims (stackEquiv dims p) = interleaveEquiv dims p := by
  simp [rearrangementPerm]

@[simp, grind =]
theorem rearrangementPerm_symm_interleaveEquiv {nSys : ℕ} (dims : Fin nSys → ℕ)
    (p : (Σ k : Fin nSys, Fin (dims k)) × Bool) :
    (rearrangementPerm dims).symm (interleaveEquiv dims p) = stackEquiv dims p := by
  simp [rearrangementPerm]

/-- Interleaved concatenation `(y₁ᵀ, dy₁ᵀ, ..., y_{nSys}ᵀ, dy_{nSys}ᵀ)ᵀ` of subsystem values and
derivatives, placing `y k` at offset `2 * blockOffset dims k` and `dy k` at offset
`2 * blockOffset dims k + dims k`. -/
noncomputable def interleaveVec {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) : Fin (totalDim dims + totalDim dims) → ℝ :=
  fun m ↦
    let p := (interleaveEquiv dims).symm m
    if p.2 then dy p.1.1 p.1.2 else y p.1.1 p.1.2

theorem interleaveVec_def {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) :
    interleaveVec dims y dy = fun m ↦
      let p := (interleaveEquiv dims).symm m
      if p.2 then dy p.1.1 p.1.2 else y p.1.1 p.1.2 := by
  rfl

@[simp, grind =]
theorem interleaveVec_apply_false {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) (k : Fin nSys) (j : Fin (dims k)) :
    interleaveVec dims y dy (interleaveEquiv dims (⟨k, j⟩, false)) = y k j := by
  rw [interleaveVec_def]
  dsimp only
  rw [Equiv.symm_apply_apply]
  rfl

@[simp, grind =]
theorem interleaveVec_apply_true {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) (k : Fin nSys) (j : Fin (dims k)) :
    interleaveVec dims y dy (interleaveEquiv dims (⟨k, j⟩, true)) = dy k j := by
  rw [interleaveVec_def]
  dsimp only
  rw [Equiv.symm_apply_apply]
  rfl

/-- Stacked concatenation `(concatVec dims y, concatVec dims dy)` placing all output values before
all output derivatives. -/
noncomputable def stackVec {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) : Fin (totalDim dims + totalDim dims) → ℝ :=
  fun m ↦
    if h : m.val < totalDim dims then
      concatVec dims y ⟨m.val, h⟩
    else
      concatVec dims dy ⟨m.val - totalDim dims, by omega⟩

theorem stackVec_def {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) :
    stackVec dims y dy = fun m ↦
      if h : m.val < totalDim dims then
        concatVec dims y ⟨m.val, h⟩
      else
        concatVec dims dy ⟨m.val - totalDim dims, by omega⟩ := by
  rfl

@[simp, grind =]
theorem stackVec_apply_false {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) (k : Fin nSys) (j : Fin (dims k)) :
    stackVec dims y dy (stackEquiv dims (⟨k, j⟩, false)) = y k j := by
  have hlt : (stackEquiv dims (⟨k, j⟩, false)).val < totalDim dims := by
    simpa [stackEquiv_apply_val] using blockOffset_add_lt_totalDim dims k j
  rw [stackVec_def]
  dsimp only
  simp only [hlt, ↓reduceDIte]
  have heq : (⟨(stackEquiv dims (⟨k, j⟩, false)).val, hlt⟩ : Fin (totalDim dims)) =
      blockEquiv dims ⟨k, j⟩ := by
    apply Fin.ext
    simp [stackEquiv_apply_val, blockEquiv_apply_val]
  rw [heq, concatVec_apply_blockEquiv]

@[simp, grind =]
theorem stackVec_apply_true {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) (k : Fin nSys) (j : Fin (dims k)) :
    stackVec dims y dy (stackEquiv dims (⟨k, j⟩, true)) = dy k j := by
  have hnotlt : ¬ (stackEquiv dims (⟨k, j⟩, true)).val < totalDim dims := by
    simp only [stackEquiv_apply_val, ↓reduceIte]
    omega
  rw [stackVec_def]
  dsimp only
  simp only [hnotlt, ↓reduceDIte]
  have heq : (⟨(stackEquiv dims (⟨k, j⟩, true)).val - totalDim dims, by omega⟩ :
      Fin (totalDim dims)) = blockEquiv dims ⟨k, j⟩ := by
    apply Fin.ext
    simp only [stackEquiv_apply_val, ↓reduceIte, blockEquiv_apply_val]
    omega
  rw [heq, concatVec_apply_blockEquiv]

/-- The $2 n_{\mathrm{out,tot}} \times 2 n_{\mathrm{out,tot}}$ rearrangement matrix
$R^{\underline{y}}$ mapping interleaved output/derivative pairs
$(\tilde{y}_1, \tilde{\dot{y}}_1, \dots, \tilde{y}_{n_{\mathrm{sys}}},
\tilde{\dot{y}}_{n_{\mathrm{sys}}})^T$ to the stacked vector
$(\tilde{y}_1, \dots, \tilde{y}_{n_{\mathrm{sys}}}, \tilde{\dot{y}}_1, \dots,
\tilde{\dot{y}}_{n_{\mathrm{sys}}})^T$. -/
noncomputable def rearrangementMatrix {nSys : ℕ} (dims : Fin nSys → ℕ) :
    Matrix (Fin (totalDim dims + totalDim dims)) (Fin (totalDim dims + totalDim dims)) ℝ :=
  Matrix.of fun i j ↦ if j = rearrangementPerm dims i then 1 else 0

theorem rearrangementMatrix_def {nSys : ℕ} (dims : Fin nSys → ℕ) :
    rearrangementMatrix dims =
      Matrix.of fun i j ↦ if j = rearrangementPerm dims i then 1 else 0 := by
  rfl

@[simp, grind =]
theorem rearrangementMatrix_apply {nSys : ℕ} (dims : Fin nSys → ℕ)
    (i j : Fin (totalDim dims + totalDim dims)) :
    rearrangementMatrix dims i j = if j = rearrangementPerm dims i then 1 else 0 := by
  rfl

/-- Every entry of `rearrangementMatrix dims` lies in `{0, 1}`. -/
theorem rearrangementMatrix_mem_zero_one {nSys : ℕ} (dims : Fin nSys → ℕ)
    (i j : Fin (totalDim dims + totalDim dims)) :
    rearrangementMatrix dims i j = 0 ∨ rearrangementMatrix dims i j = 1 := by
  by_cases h : j = rearrangementPerm dims i
  · right; simp [h]
  · left; simp [h]

/-- Multiplying an interleaved output/derivative vector by `rearrangementMatrix dims` produces the
stacked vector `stackVec dims y dy`. -/
@[simp, grind =]
theorem rearrangementMatrix_mulVec_interleaveVec {nSys : ℕ} (dims : Fin nSys → ℕ)
    (y dy : ∀ k, Fin (dims k) → ℝ) :
    rearrangementMatrix dims *ᵥ interleaveVec dims y dy = stackVec dims y dy := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (rearrangementPerm dims i)]
  · simp only [rearrangementMatrix_apply, ↓reduceIte, one_mul]
    rcases h_eq : (stackEquiv dims).symm i with ⟨⟨k, j⟩, b⟩
    have hi : i = stackEquiv dims (⟨k, j⟩, b) := by
      rw [← h_eq, Equiv.apply_symm_apply]
    cases b
    · rw [hi, rearrangementPerm_stackEquiv, interleaveVec_apply_false, stackVec_apply_false]
    · rw [hi, rearrangementPerm_stackEquiv, interleaveVec_apply_true, stackVec_apply_true]
  · intro j _ hne
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- `rearrangementMatrix dims` is orthogonal: $R^{\underline{y}} (R^{\underline{y}})^T = I$. -/
@[simp, grind =]
theorem rearrangementMatrix_mul_transpose {nSys : ℕ} (dims : Fin nSys → ℕ) :
    rearrangementMatrix dims * (rearrangementMatrix dims)ᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (rearrangementPerm dims i₁)]
  · simp only [rearrangementMatrix_apply, Matrix.transpose_apply, ↓reduceIte, one_mul]
    by_cases h : i₁ = i₂
    · subst h; simp
    · have hne : rearrangementPerm dims i₁ ≠ rearrangementPerm dims i₂ :=
        fun heq ↦ h ((rearrangementPerm dims).injective heq)
      simp [h, hne]
  · intro j _ hne
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- `rearrangementMatrix dims` is orthogonal: $(R^{\underline{y}})^T R^{\underline{y}} = I$. -/
@[simp, grind =]
theorem rearrangementMatrix_transpose_mul {nSys : ℕ} (dims : Fin nSys → ℕ) :
    (rearrangementMatrix dims)ᵀ * rearrangementMatrix dims = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((rearrangementPerm dims).symm j₁)]
  · simp only [Matrix.transpose_apply, rearrangementMatrix_apply, Equiv.apply_symm_apply,
      ↓reduceIte, one_mul]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, eq_comm]
  · intro i _ hne
    have hne' : j₁ ≠ rearrangementPerm dims i := by
      intro heq
      apply hne
      rw [heq, Equiv.symm_apply_apply]
    simp [Matrix.transpose_apply, hne']
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- `rearrangementMatrix dims` is an invertible matrix (a unit in the matrix ring). -/
theorem isUnit_rearrangementMatrix {nSys : ℕ} (dims : Fin nSys → ℕ) :
    IsUnit (rearrangementMatrix dims) :=
  ⟨⟨rearrangementMatrix dims, (rearrangementMatrix dims)ᵀ,
    rearrangementMatrix_mul_transpose dims,
    rearrangementMatrix_transpose_mul dims⟩, rfl⟩

/-- Erratum witness for Section 2.3 (line 186): whenever the total output dimension is positive,
the actual size `2 * totalDim dims` of $R^{\underline{y}}$ differs from `totalDim dims`. -/
theorem erratum_rearrangement_dim_ne_totalDim {nSys : ℕ} (dims : Fin nSys → ℕ)
    (hpos : 0 < totalDim dims) :
    totalDim dims + totalDim dims ≠ totalDim dims := by
  omega

/-! ### Time discretization and macro-step partitions -/

/-- A single macro-step $[t_{\mathrm{start}}, t_{\mathrm{stop}}[$ belonging to the set
$\mathbb{T} = \{[a, b[ \mid t^{\mathrm{init}} \le a < b \le t^{\mathrm{end}}\}$. -/
@[ext]
structure MacroStep (tInit tEnd : ℝ) where
  /-- Left endpoint of the macro-step. -/
  tStart : ℝ
  /-- Right endpoint of the macro-step. -/
  tStop : ℝ
  /-- Lower bound $t^{\mathrm{init}} \le t_{\mathrm{start}}$. -/
  tInit_le : tInit ≤ tStart
  /-- Strict ordering $t_{\mathrm{start}} < t_{\mathrm{stop}}$. -/
  tStart_lt : tStart < tStop
  /-- Upper bound $t_{\mathrm{stop}} \le t^{\mathrm{end}}$. -/
  tStop_le : tStop ≤ tEnd

/-- The half-open time interval $[t_{\mathrm{start}}, t_{\mathrm{stop}}[$ of a macro-step. -/
def MacroStep.interval {tInit tEnd : ℝ} (τ : MacroStep tInit tEnd) : Set ℝ :=
  Set.Ico τ.tStart τ.tStop

theorem MacroStep.interval_def {tInit tEnd : ℝ} (τ : MacroStep tInit tEnd) :
    τ.interval = Set.Ico τ.tStart τ.tStop := by
  rfl

/-- The step size $\delta t = t_{\mathrm{stop}} - t_{\mathrm{start}}$ of a macro-step. -/
def MacroStep.size {tInit tEnd : ℝ} (τ : MacroStep tInit tEnd) : ℝ :=
  τ.tStop - τ.tStart

theorem MacroStep.size_def {tInit tEnd : ℝ} (τ : MacroStep tInit tEnd) :
    τ.size = τ.tStop - τ.tStart := by
  rfl

/-- Every macro-step has strictly positive size. -/
theorem MacroStep.size_pos {tInit tEnd : ℝ} (τ : MacroStep tInit tEnd) : 0 < τ.size :=
  sub_pos.mpr τ.tStart_lt

/-- The interval of every macro-step is contained in $[t^{\mathrm{init}}, t^{\mathrm{end}}[$. -/
theorem MacroStep.interval_subset {tInit tEnd : ℝ} (τ : MacroStep tInit tEnd) :
    τ.interval ⊆ Set.Ico tInit tEnd :=
  Set.Ico_subset_Ico τ.tInit_le τ.tStop_le

/-- The infimum of a macro-step interval is its start time. -/
@[simp, grind =]
theorem MacroStep.sInf_interval_eq {tInit tEnd : ℝ} (τ : MacroStep tInit tEnd) :
    sInf τ.interval = τ.tStart :=
  csInf_Ico τ.tStart_lt

/-- The supremum of a macro-step interval is its stop time. -/
@[simp, grind =]
theorem MacroStep.sSup_interval_eq {tInit tEnd : ℝ} (τ : MacroStep tInit tEnd) :
    sSup τ.interval = τ.tStop :=
  csSup_Ico τ.tStart_lt

/-- A time-domain partition $t^{\mathrm{init}} = t^{[0]} < t^{[1]} < \dots < t^{[N_{\max}]} =
t^{\mathrm{end}}$ into `nMax` macro-steps. -/
@[ext]
structure TimePartition (tInit tEnd : ℝ) (nMax : ℕ) where
  /-- Strictly increasing communication times $t^{[0]}, \dots, t^{[N_{\max}]}$. -/
  nodes : Fin (nMax + 1) → ℝ
  /-- Initial endpoint $t^{[0]} = t^{\mathrm{init}}$. -/
  zero_eq : nodes 0 = tInit
  /-- Final endpoint $t^{[N_{\max}]} = t^{\mathrm{end}}$. -/
  last_eq : nodes (Fin.last nMax) = tEnd
  /-- Strict monotonicity $t^{[N]} < t^{[N+1]}$. -/
  strictMono : StrictMono nodes

/-- The `N`-th macro-step $[t^{[N]}, t^{[N+1]}[$ of a time partition. -/
def TimePartition.step {tInit tEnd : ℝ} {nMax : ℕ} (P : TimePartition tInit tEnd nMax)
    (N : Fin nMax) : MacroStep tInit tEnd where
  tStart := P.nodes N.castSucc
  tStop := P.nodes N.succ
  tInit_le := calc
    tInit = P.nodes 0 := P.zero_eq.symm
    _ ≤ P.nodes N.castSucc := P.strictMono.monotone (Fin.zero_le N.castSucc)
  tStart_lt := P.strictMono Fin.castSucc_lt_succ
  tStop_le := calc
    P.nodes N.succ ≤ P.nodes (Fin.last nMax) := P.strictMono.monotone (Fin.le_last N.succ)
    _ = tEnd := P.last_eq

@[simp, grind =]
theorem TimePartition.step_tStart {tInit tEnd : ℝ} {nMax : ℕ} (P : TimePartition tInit tEnd nMax)
    (N : Fin nMax) : (P.step N).tStart = P.nodes N.castSucc := by
  rfl

@[simp, grind =]
theorem TimePartition.step_tStop {tInit tEnd : ℝ} {nMax : ℕ} (P : TimePartition tInit tEnd nMax)
    (N : Fin nMax) : (P.step N).tStop = P.nodes N.succ := by
  rfl

/-- The size $\delta t^{[N]} = t^{[N+1]} - t^{[N]}$ of the `N`-th macro-step. -/
def TimePartition.stepSize {tInit tEnd : ℝ} {nMax : ℕ} (P : TimePartition tInit tEnd nMax)
    (N : Fin nMax) : ℝ :=
  (P.step N).size

theorem TimePartition.stepSize_def {tInit tEnd : ℝ} {nMax : ℕ} (P : TimePartition tInit tEnd nMax)
    (N : Fin nMax) : P.stepSize N = P.nodes N.succ - P.nodes N.castSucc := by
  rfl

/-- Each macro-step size in a time partition is strictly positive. -/
theorem TimePartition.stepSize_pos {tInit tEnd : ℝ} {nMax : ℕ} (P : TimePartition tInit tEnd nMax)
    (N : Fin nMax) : 0 < P.stepSize N :=
  (P.step N).size_pos

/-- The macro-step sizes telescope to the total simulation horizon:
$\sum_{N=0}^{N_{\max}-1} \delta t^{[N]} = t^{\mathrm{end}} - t^{\mathrm{init}}$. -/
theorem TimePartition.sum_stepSize_eq {tInit tEnd : ℝ} {nMax : ℕ}
    (P : TimePartition tInit tEnd nMax) :
    ∑ N : Fin nMax, P.stepSize N = tEnd - tInit := by
  have h : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
      ∑ N : Fin m, (f N.succ - f N.castSucc) = f (Fin.last m) - f 0 := by
    intro m
    induction m with
    | zero =>
      intro f
      simp
    | succ m ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hsub : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
          ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : i.castSucc.succ = i.succ.castSucc := by ext; simp
        rw [h1]
      rw [hsub, ih (fun j ↦ f j.castSucc)]
      have h1 : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      have h2 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
      rw [h1, h2]
      ring
  calc
    ∑ N : Fin nMax, P.stepSize N
        = ∑ N : Fin nMax, (P.nodes N.succ - P.nodes N.castSucc) := by
          simp only [TimePartition.stepSize_def]
    _ = P.nodes (Fin.last nMax) - P.nodes 0 := h nMax P.nodes
    _ = tEnd - tInit := by rw [P.last_eq, P.zero_eq]

/-- The union of the half-open macro-step intervals equals
$[t^{\mathrm{init}}, t^{\mathrm{end}}[$. -/
theorem TimePartition.iUnion_interval_eq {tInit tEnd : ℝ} {nMax : ℕ}
    (P : TimePartition tInit tEnd nMax) :
    ⋃ N : Fin nMax, (P.step N).interval = Set.Ico tInit tEnd := by
  ext t
  simp only [Set.mem_iUnion, MacroStep.interval_def, TimePartition.step_tStart,
    TimePartition.step_tStop, Set.mem_Ico]
  constructor
  · rintro ⟨N, h₁, h₂⟩
    have h0 : tInit ≤ P.nodes N.castSucc := calc
      tInit = P.nodes 0 := P.zero_eq.symm
      _ ≤ P.nodes N.castSucc := P.strictMono.monotone (Fin.zero_le N.castSucc)
    have hl : P.nodes N.succ ≤ tEnd := calc
      P.nodes N.succ ≤ P.nodes (Fin.last nMax) := P.strictMono.monotone (Fin.le_last N.succ)
      _ = tEnd := P.last_eq
    exact ⟨le_trans h0 h₁, lt_of_lt_of_le h₂ hl⟩
  · rintro ⟨ht₁, ht₂⟩
    have haux : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ), StrictMono f →
        f 0 ≤ t → t < f (Fin.last m) →
        ∃ N : Fin m, f N.castSucc ≤ t ∧ t < f N.succ := by
      intro m
      induction m with
      | zero =>
        intro f _ h0 hlast
        exact (not_lt_of_ge h0 hlast).elim
      | succ m ih =>
        intro f hf h0 hlast
        by_cases hmid : t < f (Fin.last m).castSucc
        · obtain ⟨N, hN₁, hN₂⟩ := ih (fun j ↦ f j.castSucc)
            (hf.comp fun _ _ h ↦ h) h0 hmid
          exact ⟨N.castSucc, hN₁, hN₂⟩
        · refine ⟨Fin.last m, le_of_not_gt hmid, ?_⟩
          have h1 : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
          rwa [h1]
    exact haux nMax P.nodes P.strictMono (P.zero_eq.symm ▸ ht₁) (P.last_eq.symm ▸ ht₂)

/-- Distinct macro-steps of a time partition have pairwise disjoint half-open intervals. -/
theorem TimePartition.pairwiseDisjoint_interval {tInit tEnd : ℝ} {nMax : ℕ}
    (P : TimePartition tInit tEnd nMax) :
    Pairwise (Function.onFun Disjoint fun N : Fin nMax ↦ (P.step N).interval) := by
  intro N₁ N₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro t ht₁ ht₂
  simp only [MacroStep.interval_def, TimePartition.step_tStart, TimePartition.step_tStop,
    Set.mem_Ico] at ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : P.nodes N₁.succ ≤ P.nodes N₂.castSucc :=
      P.strictMono.monotone (by
        change N₁.val + 1 ≤ N₂.val
        exact hlt)
    linarith
  · have hle : P.nodes N₂.succ ≤ P.nodes N₁.castSucc :=
      P.strictMono.monotone (by
        change N₂.val + 1 ≤ N₁.val
        exact hgt)
    linarith

/-- Non-vacuity witness: a single-step time partition (`nMax = 1`) on `[tInit, tEnd]` whenever
`tInit < tEnd`. -/
def TimePartition.single {tInit tEnd : ℝ} (h : tInit < tEnd) :
    TimePartition tInit tEnd 1 where
  nodes i := if i = 0 then tInit else tEnd
  zero_eq := rfl
  last_eq := rfl
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

@[simp, grind =]
theorem TimePartition.single_nodes_apply {tInit tEnd : ℝ} (h : tInit < tEnd) (i : Fin 2) :
    (TimePartition.single h).nodes i = if i = 0 then tInit else tEnd := by
  rfl

/-! ### Connection matrix, dispatching, and coupling condition -/

/-- A matrix $\Phi \in M_{n_{\mathrm{out}}, n_{\mathrm{in}}}(\mathbb{R})$ is a connection matrix
if every entry lies in $\{0, 1\}$ and every column (each global input) has a unique entry equal to
$1$ (the unique global output connected to it). -/
def IsConnectionMatrix {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ) : Prop :=
  (∀ i j, Φ i j = 0 ∨ Φ i j = 1) ∧ ∀ j, ∃! i, Φ i j = 1

theorem isConnectionMatrix_def {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ) :
    IsConnectionMatrix Φ = ((∀ i j, Φ i j = 0 ∨ Φ i j = 1) ∧ ∀ j, ∃! i, Φ i j = 1) := by
  rfl

/-- Under `{0, 1}` entries, having a unique `1` in each column is equivalent to every column summing
to `1`. -/
theorem isConnectionMatrix_iff_col_sum_one {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ) :
    IsConnectionMatrix Φ ↔
      (∀ i j, Φ i j = 0 ∨ Φ i j = 1) ∧ ∀ j, ∑ i : Fin nOut, Φ i j = 1 := by
  constructor
  · rintro ⟨h01, huniq⟩
    refine ⟨h01, fun j ↦ ?_⟩
    obtain ⟨i₀, hi₀, hall⟩ := huniq j
    rw [Finset.sum_eq_single i₀]
    · exact hi₀
    · intro i _ hne
      rcases h01 i j with h0 | h1
      · exact h0
      · exact (hne (hall i h1)).elim
    · intro hmem
      exact (hmem (Finset.mem_univ i₀)).elim
  · rintro ⟨h01, hsum⟩
    refine ⟨h01, fun j ↦ ?_⟩
    have hnonneg : ∀ i : Fin nOut, 0 ≤ Φ i j := fun i ↦ by
      rcases h01 i j with h0 | h1 <;> linarith
    have hex : ∃ i : Fin nOut, Φ i j = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ i : Fin nOut, Φ i j = 0 := fun i ↦
        (h01 i j).resolve_right (hno i)
      have hs := hsum j
      simp [hall0] at hs
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
    by_contra hne
    have hle : Φ i₀ j + Φ i j ≤ ∑ k : Fin nOut, Φ k j := by
      have hpair : ({i₀, i} : Finset (Fin nOut)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ k ∈ ({i₀, i} : Finset (Fin nOut)), Φ k j = Φ i₀ j + Φ i j := by
        rw [Finset.sum_pair (Ne.symm hne)]
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ ↦ hnonneg k)
    linarith [hsum j]

/-- For a connection matrix `Φ`, `hΦ.sourceOf j` is the unique global output index connected to
global input `j`. -/
noncomputable def IsConnectionMatrix.sourceOf {nOut nIn : ℕ} {Φ : Matrix (Fin nOut) (Fin nIn) ℝ}
    (hΦ : IsConnectionMatrix Φ) (j : Fin nIn) : Fin nOut :=
  (hΦ.2 j).choose

theorem IsConnectionMatrix.apply_sourceOf {nOut nIn : ℕ} {Φ : Matrix (Fin nOut) (Fin nIn) ℝ}
    (hΦ : IsConnectionMatrix Φ) (j : Fin nIn) :
    Φ (hΦ.sourceOf j) j = 1 :=
  (hΦ.2 j).choose_spec.1

theorem IsConnectionMatrix.eq_sourceOf_of_apply_eq_one {nOut nIn : ℕ}
    {Φ : Matrix (Fin nOut) (Fin nIn) ℝ} (hΦ : IsConnectionMatrix Φ) {i : Fin nOut} {j : Fin nIn}
    (h : Φ i j = 1) : i = hΦ.sourceOf j :=
  (hΦ.2 j).choose_spec.2 i h

theorem IsConnectionMatrix.apply_eq_ite_sourceOf {nOut nIn : ℕ}
    {Φ : Matrix (Fin nOut) (Fin nIn) ℝ} (hΦ : IsConnectionMatrix Φ) (i : Fin nOut) (j : Fin nIn) :
    Φ i j = if i = hΦ.sourceOf j then 1 else 0 := by
  by_cases h : i = hΦ.sourceOf j
  · subst h; simp [hΦ.apply_sourceOf]
  · simp only [h, ↓reduceIte]
    rcases hΦ.1 i j with h0 | h1
    · exact h0
    · exact (h (hΦ.eq_sourceOf_of_apply_eq_one h1)).elim

/-- Dispatching operator $\tilde{\underline{u}} = \Phi^T \tilde{\underline{y}}$ mapping global
outputs to global inputs via the connection matrix $\Phi$. -/
def dispatch {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ) (y : Fin nOut → ℝ) :
    Fin nIn → ℝ :=
  Φᵀ *ᵥ y

theorem dispatch_def {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ) (y : Fin nOut → ℝ) :
    dispatch Φ y = Φᵀ *ᵥ y := by
  rfl

/-- Dispatching along a connection matrix evaluates each input `j` at its unique connected output
`hΦ.sourceOf j`. -/
theorem IsConnectionMatrix.dispatch_eq_comp_sourceOf {nOut nIn : ℕ}
    {Φ : Matrix (Fin nOut) (Fin nIn) ℝ} (hΦ : IsConnectionMatrix Φ) (y : Fin nOut → ℝ) :
    dispatch Φ y = fun j ↦ y (hΦ.sourceOf j) := by
  funext j
  rw [dispatch_def, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (hΦ.sourceOf j)]
  · simp [Matrix.transpose_apply, hΦ.apply_sourceOf]
  · intro i _ hne
    rw [Matrix.transpose_apply, hΦ.apply_eq_ite_sourceOf i j,
      ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- If each output is connected to a unique input in addition to `IsConnectionMatrix Φ`, then
`Φ` is square: `nOut = nIn`. -/
theorem IsConnectionMatrix.card_eq_of_existsUnique_row {nOut nIn : ℕ}
    {Φ : Matrix (Fin nOut) (Fin nIn) ℝ} (hΦ : IsConnectionMatrix Φ)
    (hrow : ∀ i, ∃! j, Φ i j = 1) : nOut = nIn := by
  have hbij : Function.Bijective hΦ.sourceOf := by
    constructor
    · intro j₁ j₂ heq
      have h1 : Φ (hΦ.sourceOf j₁) j₁ = 1 := hΦ.apply_sourceOf j₁
      have h2 : Φ (hΦ.sourceOf j₁) j₂ = 1 := heq ▸ hΦ.apply_sourceOf j₂
      obtain ⟨j₀, _, hj₀⟩ := hrow (hΦ.sourceOf j₁)
      exact (hj₀ j₁ h1).trans (hj₀ j₂ h2).symm
    · intro i
      obtain ⟨j, hj, _⟩ := hrow i
      exact ⟨j, (hΦ.eq_sourceOf_of_apply_eq_one hj).symm⟩
  have hcard := Fintype.card_of_bijective hbij
  simpa using hcard.symm

/-- If each output is connected to a unique input, then `Φ * Φᵀ = 1`. -/
theorem IsConnectionMatrix.mul_transpose_eq_one_of_existsUnique_row {nOut nIn : ℕ}
    {Φ : Matrix (Fin nOut) (Fin nIn) ℝ} (hΦ : IsConnectionMatrix Φ)
    (hrow : ∀ i, ∃! j, Φ i j = 1) : Φ * Φᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨j₁, hj₁, hj₁_uniq⟩ := hrow i₁
  rw [Finset.sum_eq_single j₁]
  · rw [hj₁, one_mul, Matrix.transpose_apply]
    by_cases h : i₁ = i₂
    · subst h; simp [hj₁]
    · simp only [h, ↓reduceIte]
      rcases hΦ.1 i₂ j₁ with h0 | h1
      · exact h0
      · have h1' := hΦ.eq_sourceOf_of_apply_eq_one hj₁
        have h2' := hΦ.eq_sourceOf_of_apply_eq_one h1
        exact (h (h1'.trans h2'.symm)).elim
  · intro j _ hne
    rcases hΦ.1 i₁ j with h0 | h1
    · simp [h0]
    · exact (hne (hj₁_uniq j h1)).elim
  · intro hmem
    exact (hmem (Finset.mem_univ j₁)).elim

/-- If each output is connected to a unique input, then `Φᵀ * Φ = 1`. -/
theorem IsConnectionMatrix.transpose_mul_eq_one_of_existsUnique_row {nOut nIn : ℕ}
    {Φ : Matrix (Fin nOut) (Fin nIn) ℝ} (hΦ : IsConnectionMatrix Φ)
    (hrow : ∀ i, ∃! j, Φ i j = 1) : Φᵀ * Φ = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (hΦ.sourceOf j₁)]
  · rw [Matrix.transpose_apply, hΦ.apply_sourceOf, one_mul]
    by_cases h : j₁ = j₂
    · subst h; simp [hΦ.apply_sourceOf]
    · simp only [h, ↓reduceIte]
      rcases hΦ.1 (hΦ.sourceOf j₁) j₂ with h0 | h1
      · exact h0
      · obtain ⟨j₀, _, hj₀⟩ := hrow (hΦ.sourceOf j₁)
        have heq : j₁ = j₂ := (hj₀ j₁ (hΦ.apply_sourceOf j₁)).trans (hj₀ j₂ h1).symm
        exact (h heq).elim
  · intro i _ hne
    rw [Matrix.transpose_apply, hΦ.apply_eq_ite_sourceOf i j₁,
      ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim), zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- If each output is connected to a unique input, then `Φ` is a permutation matrix represented by
an explicit bijection `e : Fin nOut ≃ Fin nIn` with `Φ i j = if e i = j then 1 else 0`. -/
theorem IsConnectionMatrix.exists_equiv_of_existsUnique_row {nOut nIn : ℕ}
    {Φ : Matrix (Fin nOut) (Fin nIn) ℝ} (hΦ : IsConnectionMatrix Φ)
    (hrow : ∀ i, ∃! j, Φ i j = 1) :
    ∃ e : Fin nOut ≃ Fin nIn, ∀ i j, Φ i j = if e i = j then 1 else 0 := by
  have hbij : Function.Bijective hΦ.sourceOf := by
    constructor
    · intro j₁ j₂ heq
      have h1 : Φ (hΦ.sourceOf j₁) j₁ = 1 := hΦ.apply_sourceOf j₁
      have h2 : Φ (hΦ.sourceOf j₁) j₂ = 1 := heq ▸ hΦ.apply_sourceOf j₂
      obtain ⟨j₀, _, hj₀⟩ := hrow (hΦ.sourceOf j₁)
      exact (hj₀ j₁ h1).trans (hj₀ j₂ h2).symm
    · intro i
      obtain ⟨j, hj, _⟩ := hrow i
      exact ⟨j, (hΦ.eq_sourceOf_of_apply_eq_one hj).symm⟩
  let e : Fin nOut ≃ Fin nIn := (Equiv.ofBijective hΦ.sourceOf hbij).symm
  refine ⟨e, fun i j ↦ ?_⟩
  rw [hΦ.apply_eq_ite_sourceOf i j]
  have hiff : i = hΦ.sourceOf j ↔ e i = j := by
    constructor
    · intro h
      have : e i = e (Equiv.ofBijective hΦ.sourceOf hbij j) := congrArg e h
      simpa [e] using this
    · intro h
      have : Equiv.ofBijective hΦ.sourceOf hbij (e i) = hΦ.sourceOf j := congrArg _ h
      simpa [e] using this
  by_cases h : i = hΦ.sourceOf j
  · have h' : e i = j := hiff.mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim)]
  · have h' : e i ≠ j := fun heq ↦ h (hiff.mpr heq)
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim)]

/-- The coupling function $g_\lambda(\tilde{\underline{u}}, \tilde{\underline{y}}) =
|\tilde{\underline{u}} - \Phi^T \tilde{\underline{y}}|$, taken componentwise. -/
def couplingFn {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ)
    (u : Fin nIn → ℝ) (y : Fin nOut → ℝ) : Fin nIn → ℝ :=
  fun j ↦ |u j - dispatch Φ y j|

theorem couplingFn_def {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ)
    (u : Fin nIn → ℝ) (y : Fin nOut → ℝ) :
    couplingFn Φ u y = fun j ↦ |u j - dispatch Φ y j| := by
  rfl

@[simp, grind =]
theorem couplingFn_apply {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ)
    (u : Fin nIn → ℝ) (y : Fin nOut → ℝ) (j : Fin nIn) :
    couplingFn Φ u y j = |u j - dispatch Φ y j| := by
  rfl

/-- The coupling condition $g_\lambda(\tilde{\underline{u}}, \tilde{\underline{y}}) = 0$. -/
def CouplingCondition {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ)
    (u : Fin nIn → ℝ) (y : Fin nOut → ℝ) : Prop :=
  couplingFn Φ u y = 0

theorem couplingCondition_def {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ)
    (u : Fin nIn → ℝ) (y : Fin nOut → ℝ) :
    CouplingCondition Φ u y = (couplingFn Φ u y = 0) := by
  rfl

/-- The coupling condition holds if and only if the global input vector equals the dispatched
global output vector: $\tilde{\underline{u}} = \Phi^T \tilde{\underline{y}}$. -/
@[simp, grind =]
theorem couplingCondition_iff_eq_dispatch {nOut nIn : ℕ} (Φ : Matrix (Fin nOut) (Fin nIn) ℝ)
    (u : Fin nIn → ℝ) (y : Fin nOut → ℝ) :
    CouplingCondition Φ u y ↔ u = dispatch Φ y := by
  constructor
  · intro h
    funext j
    have hj : |u j - dispatch Φ y j| = 0 := congrFun h j
    exact sub_eq_zero.mp (abs_eq_zero.mp hj)
  · intro h
    funext j
    simp [h]

/-- For a connection matrix `Φ`, the coupling condition holds if and only if every input equals its
unique connected output. -/
theorem couplingCondition_iff_forall_sourceOf {nOut nIn : ℕ} {Φ : Matrix (Fin nOut) (Fin nIn) ℝ}
    (hΦ : IsConnectionMatrix Φ) (u : Fin nIn → ℝ) (y : Fin nOut → ℝ) :
    CouplingCondition Φ u y ↔ ∀ j : Fin nIn, u j = y (hΦ.sourceOf j) := by
  rw [couplingCondition_iff_eq_dispatch, hΦ.dispatch_eq_comp_sourceOf, funext_iff]

/-! ### Intended-domain witness: two-system mechanical test case -/

/-- Connection matrix $\Phi \in M_{3,3}(\mathbb{R})$ for the paper's 2-system mass-spring-damper
test case, routing global outputs $(f_C, v_C, x_C)$ to global inputs $(v_C, x_C, f_C)$:
output `0` ($f_C$) $\to$ input `2`, output `1` ($v_C$) $\to$ input `0`, output `2` ($x_C$) $\to$
input `1`. -/
def testCasePhi : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0

theorem testCasePhi_def :
    testCasePhi = Matrix.of fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  rfl

@[simp, grind =]
theorem testCasePhi_apply (i j : Fin 3) :
    testCasePhi i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  rfl

/-- The 2-system test-case matrix `testCasePhi` is a valid connection matrix. -/
theorem isConnectionMatrix_testCasePhi : IsConnectionMatrix testCasePhi := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro j
    fin_cases j
    · refine ⟨1, by simp, ?_⟩
      intro i hi
      fin_cases i <;> simp at hi ⊢
    · refine ⟨2, by simp, ?_⟩
      intro i hi
      fin_cases i <;> simp at hi ⊢
    · refine ⟨0, by simp, ?_⟩
      intro i hi
      fin_cases i <;> simp at hi ⊢

/-- Each output of the 2-system test case is connected to a unique input. -/
theorem testCasePhi_existsUnique_row (i : Fin 3) : ∃! j : Fin 3, testCasePhi i j = 1 := by
  fin_cases i
  · refine ⟨2, by simp, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj ⊢
  · refine ⟨0, by simp, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj ⊢
  · refine ⟨1, by simp, ?_⟩
    intro j hj
    fin_cases j <;> simp at hj ⊢

/-- The 2-system test-case connection matrix is orthogonal (`testCasePhi * testCasePhiᵀ = 1`). -/
theorem testCasePhi_mul_transpose : testCasePhi * testCasePhiᵀ = 1 :=
  isConnectionMatrix_testCasePhi.mul_transpose_eq_one_of_existsUnique_row
    testCasePhi_existsUnique_row

end

end Papers.arxiv_2101_04485
