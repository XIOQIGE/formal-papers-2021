module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Tactic

/-!
# Cyber-Physical System Topology, Delay Model, and Bandwidth Cost

This module formalizes Section II (``,
``, ``) of Nandini Negi
and Aranya Chakrabortty, *Optimal Co-Designs of Communication and Control in
Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`). Concrete topology examples
(`eg:1` and `eg:2`) live in `Papers.arxiv_2102_02403.TopologyExamples`.

## Main declarations

- `Papers.arxiv_2102_02403.CpsPlant`, `Papers.arxiv_2102_02403.LqrWeights`: physical LTI
  plant matrices `(A, B, Bw)` with stabilizability of `(A, B)` and LQR output weights `(Q, R)`
  with `Q ⪰ 0`, `R ≻ 0`, and detectability of `(A, CFC.sqrt Q)`.
- `Papers.arxiv_2102_02403.CyberTopology`: cyber-physical topology tuple
  `T = (X, U, nVec, mVec)` assigning states and control inputs to `ncn` control nodes (`A.1`–`A.4`
  and Definition 1, ``).
- `Papers.arxiv_2102_02403.interLayerMask`, `Papers.arxiv_2102_02403.intraLayerMask`,
  `Papers.arxiv_2102_02403.gainInter`, `Papers.arxiv_2102_02403.gainIntra`: binary mask
  matrices `I_d`, `I_o` and Hadamard-decomposed feedback gains `K_d`, `K_o`.
- `Papers.arxiv_2102_02403.blockPermutedGain`,
  `Papers.arxiv_2102_02403.outgoingIntraLinks`,
  `Papers.arxiv_2102_02403.intraChannelCount`, `Papers.arxiv_2102_02403.interLinkCount`:
  permuted block matrix `\boldsymbol{\mathcal{K}}(K, T)`, off-diagonal nonzero block counts
  `\mathbf{n}_{off}`, intra-layer channel count `n_cc`, and inter-layer link count `n_cp`.
- `Papers.arxiv_2102_02403.intraDelay`, `Papers.arxiv_2102_02403.interDelay`,
  `Papers.arxiv_2102_02403.totalDelay`, `Papers.arxiv_2102_02403.bandwidthCostDelays`,
  `Papers.arxiv_2102_02403.bandwidthCostFromBandwidths`: delay expressions `\tau_c`, `\tau_d`,
  `\tau_o` (Definitions 2–3) and bandwidth cost `S_BW`.

## Source correspondence

- `` (eq. `(1)`), `` (eq. `(2)`), `` (eq. `(5)`),
  ``–``, ``
- ``, ``, `` (eq. `(6)`),
  `` (eq. `(10)`), `` (eq. `(11)`), `` (eq. `(12)`)

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder

/-! ### 1. Physical Plant and LQR Output Weights -/

section PlantAndWeights

/-- Continuous-time LTI physical plant `(A, B, Bw)` with state dimension `n`, input dimension `m`,
exogenous disturbance dimension `r`, and standing stabilizability of `(A, B)`. -/
@[ext]
structure CpsPlant (n m r : ℕ) where
  /-- State matrix `A : Matrix (Fin n) (Fin n) ℝ`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix `B : Matrix (Fin n) (Fin m) ℝ`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- Exogenous disturbance matrix `Bw : Matrix (Fin n) (Fin r) ℝ`. -/
  Bw : Matrix (Fin n) (Fin r) ℝ
  /-- Standing stabilizability assumption for `(A, B)`. -/
  stabilizable : Matrix.IsContinuousStabilizable A B

/-- LQR output weight matrices `(Q, R)` for a physical plant, with `Q ⪰ 0`, `R ≻ 0`, and
detectability of `(A, CFC.sqrt Q)`. -/
@[ext]
structure LqrWeights {n m r : ℕ} (plant : CpsPlant n m r) where
  /-- State penalty weight matrix `Q ⪰ 0`. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Control penalty weight matrix `R ≻ 0`. -/
  R : Matrix (Fin m) (Fin m) ℝ
  /-- Positive semidefiniteness of `Q`. -/
  Q_posSemidef : Q.PosSemidef
  /-- Positive definiteness of `R`. -/
  R_posDef : R.PosDef
  /-- Standing detectability assumption for `(plant.A, CFC.sqrt Q)`. -/
  detectable : Matrix.IsContinuousDetectable plant.A (CFC.sqrt Q)

/-- Closed-loop output matrix `C = [Q^(1/2); 0]` with `n + m` output rows. -/
noncomputable def plantOutputC {n m r : ℕ} {plant : CpsPlant n m r} (wts : LqrWeights plant) :
    Matrix (Fin n ⊕ Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl i₁ => CFC.sqrt wts.Q i₁ j
    | Sum.inr _ => 0

/-- Evaluates the `Q^(1/2)` block of the plant output matrix `C`. -/
@[simp]
theorem plantOutputC_inl {n m r : ℕ} {plant : CpsPlant n m r} (wts : LqrWeights plant)
    (i : Fin n) (j : Fin n) :
    plantOutputC wts (Sum.inl i) j = CFC.sqrt wts.Q i j := rfl

/-- Evaluates the zero block of the plant output matrix `C`. -/
@[simp]
theorem plantOutputC_inr {n m r : ℕ} {plant : CpsPlant n m r} (wts : LqrWeights plant)
    (i : Fin m) (j : Fin n) :
    plantOutputC wts (Sum.inr i) j = 0 := rfl

/-- Closed-loop feedthrough matrix `D = [0; R^(1/2)]` with `n + m` output rows. -/
noncomputable def plantOutputD {n m r : ℕ} {plant : CpsPlant n m r} (wts : LqrWeights plant) :
    Matrix (Fin n ⊕ Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl _ => 0
    | Sum.inr i₂ => CFC.sqrt wts.R i₂ j

/-- Evaluates the zero block of the plant feedthrough matrix `D`. -/
@[simp]
theorem plantOutputD_inl {n m r : ℕ} {plant : CpsPlant n m r} (wts : LqrWeights plant)
    (i : Fin n) (j : Fin m) :
    plantOutputD wts (Sum.inl i) j = 0 := rfl

/-- Evaluates the `R^(1/2)` block of the plant feedthrough matrix `D`. -/
@[simp]
theorem plantOutputD_inr {n m r : ℕ} {plant : CpsPlant n m r} (wts : LqrWeights plant)
    (i : Fin m) (j : Fin m) :
    plantOutputD wts (Sum.inr i) j = CFC.sqrt wts.R i j := rfl

/-- Orthogonality `Cᵀ * D = 0`. -/
theorem plantOutputC_transpose_mul_D {n m r : ℕ} {plant : CpsPlant n m r}
    (wts : LqrWeights plant) :
    (plantOutputC wts)ᵀ * plantOutputD wts = 0 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Identity `Cᵀ * C = Q`. -/
theorem plantOutputC_transpose_mul_self {n m r : ℕ} {plant : CpsPlant n m r}
    (wts : LqrWeights plant) :
    (plantOutputC wts)ᵀ * plantOutputC wts = wts.Q := by
  have hsq : CFC.sqrt wts.Q * (CFC.sqrt wts.Q)ᵀ = wts.Q :=
    Matrix.PosSemidef.sqrt_mul_transpose_sqrt wts.Q_posSemidef
  have hsymm : (CFC.sqrt wts.Q)ᵀ = CFC.sqrt wts.Q :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg wts.Q)).isHermitian.isSymm
  rw [hsymm] at hsq
  ext i j
  calc ((plantOutputC wts)ᵀ * plantOutputC wts) i j
      = ∑ k : Fin n, CFC.sqrt wts.Q k i * CFC.sqrt wts.Q k j := by
          simp [Matrix.mul_apply, Fintype.sum_sum_type]
    _ = (CFC.sqrt wts.Q * CFC.sqrt wts.Q) i j := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hki : (CFC.sqrt wts.Q)ᵀ k i = CFC.sqrt wts.Q k i := congr_fun (congr_fun hsymm k) i
          rw [← hki, Matrix.transpose_apply]
    _ = wts.Q i j := by rw [hsq]

/-- Identity `Dᵀ * D = R`. -/
theorem plantOutputD_transpose_mul_self {n m r : ℕ} {plant : CpsPlant n m r}
    (wts : LqrWeights plant) :
    (plantOutputD wts)ᵀ * plantOutputD wts = wts.R := by
  have hsq : CFC.sqrt wts.R * (CFC.sqrt wts.R)ᵀ = wts.R :=
    Matrix.PosSemidef.sqrt_mul_transpose_sqrt wts.R_posDef.posSemidef
  have hsymm : (CFC.sqrt wts.R)ᵀ = CFC.sqrt wts.R :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg wts.R)).isHermitian.isSymm
  rw [hsymm] at hsq
  ext i j
  calc ((plantOutputD wts)ᵀ * plantOutputD wts) i j
      = ∑ k : Fin m, CFC.sqrt wts.R k i * CFC.sqrt wts.R k j := by
          simp [Matrix.mul_apply, Fintype.sum_sum_type]
    _ = (CFC.sqrt wts.R * CFC.sqrt wts.R) i j := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hki : (CFC.sqrt wts.R)ᵀ k i = CFC.sqrt wts.R k i := congr_fun (congr_fun hsymm k) i
          rw [← hki, Matrix.transpose_apply]
    _ = wts.R i j := by rw [hsq]

end PlantAndWeights

/-! ### 2. Cyber-Physical Topology Tuple and Communication Masks -/

section TopologyDef

/-- Prefix sums of positive group sizes partitioning a finite index set. -/
def groupPrefix {ncn : ℕ} (sz : Fin ncn → ℕ) (q : Fin ncn) : ℕ :=
  ∑ k ∈ Finset.univ.filter (· < q), sz k

theorem groupPrefix_def {ncn : ℕ} (sz : Fin ncn → ℕ) (q : Fin ncn) :
    groupPrefix sz q = ∑ k ∈ Finset.univ.filter (· < q), sz k := rfl

@[simp]
theorem groupPrefix_zero {ncn : ℕ} (sz : Fin ncn → ℕ) [NeZero ncn] :
    groupPrefix sz 0 = 0 := by
  simp [groupPrefix]

theorem groupPrefix_lt_sum {ncn N : ℕ} (sz : Fin ncn → ℕ) (q : Fin ncn)
    (hsum : ∑ k : Fin ncn, sz k = N) :
    groupPrefix sz q + sz q ≤ N := by
  rw [← hsum, groupPrefix]
  have hdisj : Disjoint (Finset.univ.filter (· < q)) {q} := by
    rw [Finset.disjoint_singleton_right]
    simp
  rw [← Finset.sum_singleton sz q, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _

/-- Every index in `Fin N` belongs to a unique block `[groupPrefix sz q, groupPrefix sz q + sz q)`
when `∑ k, sz k = N` and `1 ≤ sz k` for all `k`. -/
theorem existsUnique_group_of_sum_eq {ncn N : ℕ} (sz : Fin ncn → ℕ)
    (hpos : ∀ k : Fin ncn, 1 ≤ sz k) (hsum : ∑ k : Fin ncn, sz k = N) (idx : Fin N) :
    ∃! q : Fin ncn, groupPrefix sz q ≤ idx.val ∧ idx.val < groupPrefix sz q + sz q := by
  induction ncn generalizing N with
  | zero =>
    exfalso
    have hN : N = 0 := by simpa using hsum.symm
    subst hN
    exact idx.elim0
  | succ k ih =>
    by_cases hlt : idx.val < sz 0
    · refine ⟨0, ⟨by simp, by simpa⟩, fun q hq ↦ ?_⟩
      by_contra hq0
      have h0q : (0 : Fin (k + 1)) < q := Fin.pos_iff_ne_zero.mpr hq0
      have h0mem : (0 : Fin (k + 1)) ∈ Finset.univ.filter (· < q) := by simp [h0q]
      have hle : sz 0 ≤ groupPrefix sz q :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0mem
      omega
    · have hge : sz 0 ≤ idx.val := Nat.le_of_not_lt hlt
      let N' : ℕ := N - sz 0
      have hsum' : ∑ j : Fin k, sz j.succ = N' := by
        have hs : ∑ j : Fin (k + 1), sz j = sz 0 + ∑ j : Fin k, sz j.succ :=
          Fin.sum_univ_succ sz
        omega
      let idx' : Fin N' := ⟨idx.val - sz 0, by omega⟩
      obtain ⟨q', hq', huniq⟩ := ih (fun j ↦ sz j.succ) (fun j ↦ hpos j.succ) hsum' idx'
      have hpref_succ : ∀ j : Fin k,
          groupPrefix sz j.succ = sz 0 + groupPrefix (fun t ↦ sz t.succ) j := by
        intro j
        unfold groupPrefix
        have h1 : Finset.univ.filter (· < j.succ) =
            insert 0 ((Finset.univ.filter (· < j)).map
              ⟨Fin.succ, Fin.succ_injective k⟩) := by
          ext x
          cases x using Fin.cases with
          | zero => simp [Fin.succ_pos]
          | succ x => simp [Fin.succ_lt_succ_iff]
        rw [h1, Finset.sum_insert (by simp), Finset.sum_map]
        rfl
      refine ⟨q'.succ, ?_, ?_⟩
      · change groupPrefix sz q'.succ ≤ idx.val ∧ idx.val < groupPrefix sz q'.succ + sz q'.succ
        rw [hpref_succ]
        dsimp only [idx'] at hq'
        omega
      · intro q hq
        change groupPrefix sz q ≤ idx.val ∧ idx.val < groupPrefix sz q + sz q at hq
        cases q using Fin.cases with
        | zero =>
          simp only [groupPrefix_zero, zero_add] at hq
          omega
        | succ r =>
          rw [hpref_succ] at hq
          have hr : r = q' := huniq r ⟨by dsimp only [idx']; omega, by dsimp only [idx']; omega⟩
          rw [hr]

/-- Cyber-physical system topology for `ncn` control nodes (`2 ≤ ncn ≤ min m n`): `T = (X, U, nVec,
mVec)` consists of state and input orderings `statePerm : Equiv.Perm (Fin n)` and
`inputPerm : Equiv.Perm (Fin m)` together with positive CN state-group sizes `nVec` summing to `n`
and input-group sizes `mVec` summing to `m`. Here `statePerm p` is the physical state index at
position `p` and `inputPerm p` is the physical input index at position `p`. -/
@[ext]
structure CyberTopology (n m ncn : ℕ) where
  /-- At least two control nodes (`2 ≤ ncn`). -/
  two_le_ncn : 2 ≤ ncn
  /-- State ordering as a permutation of `Fin n`. -/
  statePerm : Equiv.Perm (Fin n)
  /-- Input ordering as a permutation of `Fin m`. -/
  inputPerm : Equiv.Perm (Fin m)
  /-- State count `n_i` assigned to CN `i`. -/
  nVec : Fin ncn → ℕ
  /-- Control input count `m_i` assigned to CN `i`. -/
  mVec : Fin ncn → ℕ
  /-- Every CN handles at least one state (`1 ≤ n_i`). -/
  nVec_pos : ∀ i : Fin ncn, 1 ≤ nVec i
  /-- Every CN handles at least one control input (`1 ≤ m_i`). -/
  mVec_pos : ∀ i : Fin ncn, 1 ≤ mVec i
  /-- Partition of all `n` scalar states across the `ncn` CNs (`∑ n_i = n`). -/
  sum_nVec : ∑ i : Fin ncn, nVec i = n
  /-- Partition of all `m` scalar inputs across the `ncn` CNs (`∑ m_i = m`). -/
  sum_mVec : ∑ i : Fin ncn, mVec i = m

namespace CyberTopology

/-- Maximum number of CNs `min m n` permitted when every CN owns at least one state and one
input. -/
def maxNcn (m n : ℕ) : ℕ := min m n

theorem maxNcn_def (m n : ℕ) : maxNcn m n = min m n := rfl

section Methods

variable {n m ncn : ℕ} (T : CyberTopology n m ncn)

/-- Every valid topology satisfies `ncn ≤ min m n`. -/
theorem ncn_le_min (T : CyberTopology n m ncn) : ncn ≤ min m n := by
  have hn : ncn ≤ n := by
    calc ncn = ∑ _i : Fin ncn, 1 := by simp
      _ ≤ ∑ i : Fin ncn, T.nVec i := Finset.sum_le_sum fun i _ ↦ T.nVec_pos i
      _ = n := T.sum_nVec
  have hm : ncn ≤ m := by
    calc ncn = ∑ _i : Fin ncn, 1 := by simp
      _ ≤ ∑ i : Fin ncn, T.mVec i := Finset.sum_le_sum fun i _ ↦ T.mVec_pos i
      _ = m := T.sum_mVec
  exact le_min hm hn

/-- State group membership in terms of permuted positions: physical state `j` belongs to CN `q` iff
`(T.statePerm.symm j).val` lies in the `q`-th block of `T.nVec`. -/
def stateMem (q : Fin ncn) (j : Fin n) : Prop :=
  groupPrefix T.nVec q ≤ (T.statePerm.symm j).val ∧
    (T.statePerm.symm j).val < groupPrefix T.nVec q + T.nVec q

theorem stateMem_def (q : Fin ncn) (j : Fin n) :
    T.stateMem q j =
      (groupPrefix T.nVec q ≤ (T.statePerm.symm j).val ∧
        (T.statePerm.symm j).val < groupPrefix T.nVec q + T.nVec q) := rfl

instance (q : Fin ncn) (j : Fin n) : Decidable (T.stateMem q j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Input group membership in terms of permuted positions: physical input `i` belongs to CN `q` iff
`(T.inputPerm.symm i).val` lies in the `q`-th block of `T.mVec`. -/
def inputMem (q : Fin ncn) (i : Fin m) : Prop :=
  groupPrefix T.mVec q ≤ (T.inputPerm.symm i).val ∧
    (T.inputPerm.symm i).val < groupPrefix T.mVec q + T.mVec q

theorem inputMem_def (q : Fin ncn) (i : Fin m) :
    T.inputMem q i =
      (groupPrefix T.mVec q ≤ (T.inputPerm.symm i).val ∧
        (T.inputPerm.symm i).val < groupPrefix T.mVec q + T.mVec q) := rfl

instance (q : Fin ncn) (i : Fin m) : Decidable (T.inputMem q i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The unique CN owning physical state `j`. -/
noncomputable def stateOwner (j : Fin n) : Fin ncn :=
  Classical.choose
    (existsUnique_group_of_sum_eq T.nVec T.nVec_pos T.sum_nVec (T.statePerm.symm j))

/-- The unique CN owning physical control input `i`. -/
noncomputable def inputOwner (i : Fin m) : Fin ncn :=
  Classical.choose
    (existsUnique_group_of_sum_eq T.mVec T.mVec_pos T.sum_mVec (T.inputPerm.symm i))

theorem stateMem_stateOwner (j : Fin n) : T.stateMem (T.stateOwner j) j :=
  (Classical.choose_spec
    (existsUnique_group_of_sum_eq T.nVec T.nVec_pos T.sum_nVec (T.statePerm.symm j))).1

theorem eq_stateOwner_of_stateMem {q : Fin ncn} {j : Fin n} (h : T.stateMem q j) :
    q = T.stateOwner j :=
  (Classical.choose_spec
    (existsUnique_group_of_sum_eq T.nVec T.nVec_pos T.sum_nVec (T.statePerm.symm j))).2 q h

theorem stateMem_iff_stateOwner_eq (q : Fin ncn) (j : Fin n) :
    T.stateMem q j ↔ T.stateOwner j = q :=
  ⟨fun h ↦ (T.eq_stateOwner_of_stateMem h).symm, fun h ↦ h ▸ T.stateMem_stateOwner j⟩

theorem inputMem_inputOwner (i : Fin m) : T.inputMem (T.inputOwner i) i :=
  (Classical.choose_spec
    (existsUnique_group_of_sum_eq T.mVec T.mVec_pos T.sum_mVec (T.inputPerm.symm i))).1

theorem eq_inputOwner_of_inputMem {q : Fin ncn} {i : Fin m} (h : T.inputMem q i) :
    q = T.inputOwner i :=
  (Classical.choose_spec
    (existsUnique_group_of_sum_eq T.mVec T.mVec_pos T.sum_mVec (T.inputPerm.symm i))).2 q h

theorem inputMem_iff_inputOwner_eq (q : Fin ncn) (i : Fin m) :
    T.inputMem q i ↔ T.inputOwner i = q :=
  ⟨fun h ↦ (T.eq_inputOwner_of_inputMem h).symm, fun h ↦ h ▸ T.inputMem_inputOwner i⟩

/-- Predicate for whether input `i` and state `j` belong to the same CN `q`. -/
def sameCn (i : Fin m) (j : Fin n) : Prop :=
  ∃ q : Fin ncn, T.inputMem q i ∧ T.stateMem q j

theorem sameCn_def (i : Fin m) (j : Fin n) :
    T.sameCn i j = ∃ q : Fin ncn, T.inputMem q i ∧ T.stateMem q j := rfl

theorem sameCn_iff_owner_eq (i : Fin m) (j : Fin n) :
    T.sameCn i j ↔ T.inputOwner i = T.stateOwner j := by
  constructor
  · rintro ⟨q, hi, hj⟩
    rw [← T.eq_inputOwner_of_inputMem hi, ← T.eq_stateOwner_of_stateMem hj]
  · intro h
    refine ⟨T.inputOwner i, T.inputMem_inputOwner i, ?_⟩
    rw [h]
    exact T.stateMem_stateOwner j

end Methods

end CyberTopology

end TopologyDef

/-! ### 3. Binary Mask Matrices, Hadamard Decomposition, and Block Permutation -/

section MasksAndBlocks

variable {n m ncn : ℕ} (T : CyberTopology n m ncn)

/-- Inter-layer binary mask `\mathcal{I}_d \in \mathbb{R}^{m \times n}`: entry `(i, j)` is `1`
if some CN `q` owns both input `i` and state `j`, and `0` otherwise. -/
noncomputable def interLayerMask : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if @Decidable.decide (T.inputOwner i = T.stateOwner j) (Classical.propDecidable _)
    then 1 else 0

/-- Intra-layer binary mask `\mathcal{I}_o \in \mathbb{R}^{m \times n}` (complement of
`\mathcal{I}_d`). -/
noncomputable def intraLayerMask : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if @Decidable.decide (T.inputOwner i = T.stateOwner j) (Classical.propDecidable _)
    then 0 else 1

theorem interLayerMask_def :
    interLayerMask T =
      Matrix.of fun i j ↦
        if @Decidable.decide (T.inputOwner i = T.stateOwner j) (Classical.propDecidable _)
        then (1 : ℝ) else 0 := rfl

theorem intraLayerMask_def :
    intraLayerMask T =
      Matrix.of fun i j ↦
        if @Decidable.decide (T.inputOwner i = T.stateOwner j) (Classical.propDecidable _)
        then (0 : ℝ) else 1 := rfl

theorem interLayerMask_apply (i : Fin m) (j : Fin n) :
    interLayerMask T i j =
      if @Decidable.decide (T.inputOwner i = T.stateOwner j) (Classical.propDecidable _)
      then 1 else 0 := rfl

theorem intraLayerMask_apply (i : Fin m) (j : Fin n) :
    intraLayerMask T i j =
      if @Decidable.decide (T.inputOwner i = T.stateOwner j) (Classical.propDecidable _)
      then 0 else 1 := rfl

theorem interLayerMask_eq_one_iff (i : Fin m) (j : Fin n) :
    interLayerMask T i j = 1 ↔ T.sameCn i j := by
  classical
  rw [interLayerMask_apply, T.sameCn_iff_owner_eq]
  by_cases h : T.inputOwner i = T.stateOwner j <;> simp [h]

theorem interLayerMask_eq_zero_iff (i : Fin m) (j : Fin n) :
    interLayerMask T i j = 0 ↔ ¬ T.sameCn i j := by
  classical
  rw [interLayerMask_apply, T.sameCn_iff_owner_eq]
  by_cases h : T.inputOwner i = T.stateOwner j <;> simp [h]

theorem intraLayerMask_eq_one_iff (i : Fin m) (j : Fin n) :
    intraLayerMask T i j = 1 ↔ ¬ T.sameCn i j := by
  classical
  rw [intraLayerMask_apply, T.sameCn_iff_owner_eq]
  by_cases h : T.inputOwner i = T.stateOwner j <;> simp [h]

theorem intraLayerMask_eq_zero_iff (i : Fin m) (j : Fin n) :
    intraLayerMask T i j = 0 ↔ T.sameCn i j := by
  classical
  rw [intraLayerMask_apply, T.sameCn_iff_owner_eq]
  by_cases h : T.inputOwner i = T.stateOwner j <;> simp [h]

/-- Complement identity `\mathcal{I}_d + \mathcal{I}_o = \mathbf{1}_{m \times n}`. -/
theorem interLayerMask_add_intraLayerMask :
    interLayerMask T + intraLayerMask T = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  classical
  ext i j
  simp only [Matrix.add_apply, interLayerMask_apply, intraLayerMask_apply, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Idempotence of `\mathcal{I}_d` under the Hadamard product. -/
theorem interLayerMask_hadamard_self :
    interLayerMask T ⊙ interLayerMask T = interLayerMask T := by
  classical
  ext i j
  simp only [Matrix.hadamard_apply, interLayerMask_apply]
  split_ifs <;> norm_num

/-- Idempotence of `\mathcal{I}_o` under the Hadamard product. -/
theorem intraLayerMask_hadamard_self :
    intraLayerMask T ⊙ intraLayerMask T = intraLayerMask T := by
  classical
  ext i j
  simp only [Matrix.hadamard_apply, intraLayerMask_apply]
  split_ifs <;> norm_num

/-- Orthogonality of `\mathcal{I}_d` and `\mathcal{I}_o` under the Hadamard product. -/
theorem interLayerMask_hadamard_intraLayerMask :
    interLayerMask T ⊙ intraLayerMask T = 0 := by
  classical
  ext i j
  simp only [Matrix.hadamard_apply, interLayerMask_apply, intraLayerMask_apply, Matrix.zero_apply]
  split_ifs <;> norm_num

/-- Orthogonality of `\mathcal{I}_o` and `\mathcal{I}_d` under the Hadamard product. -/
theorem intraLayerMask_hadamard_interLayerMask :
    intraLayerMask T ⊙ interLayerMask T = 0 := by
  rw [Matrix.hadamard_comm, interLayerMask_hadamard_intraLayerMask]

/-- Inter-layer feedback gain component `K_d = K ⊙ I_d`. -/
noncomputable def gainInter (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  K ⊙ interLayerMask T

/-- Intra-layer feedback gain component `K_o = K ⊙ I_o`. -/
noncomputable def gainIntra (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  K ⊙ intraLayerMask T

theorem gainInter_def (K : Matrix (Fin m) (Fin n) ℝ) :
    gainInter T K = K ⊙ interLayerMask T := rfl

theorem gainIntra_def (K : Matrix (Fin m) (Fin n) ℝ) :
    gainIntra T K = K ⊙ intraLayerMask T := rfl

@[simp]
theorem gainInter_add_gainIntra (K : Matrix (Fin m) (Fin n) ℝ) :
    gainInter T K + gainIntra T K = K := by
  rw [gainInter_def, gainIntra_def, ← Matrix.hadamard_add, interLayerMask_add_intraLayerMask]
  ext i j
  simp

/-- Permuted matrix `\boldsymbol{\mathcal{K}}(K, T) = U K X \in \mathbb{R}^{m \times n}` where
rows are ordered by `T.inputPerm` and columns by `T.statePerm`. -/
def blockPermutedGain (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  K.submatrix T.inputPerm T.statePerm

theorem blockPermutedGain_def (K : Matrix (Fin m) (Fin n) ℝ) :
    blockPermutedGain T K = K.submatrix T.inputPerm T.statePerm := rfl

theorem blockPermutedGain_apply (K : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (c : Fin n) :
    blockPermutedGain T K r c = K (T.inputPerm r) (T.statePerm c) := rfl

/-- Row-permutation matrix `U` corresponding to `T.inputPerm`. -/
def rowPermMatrix : Matrix (Fin m) (Fin m) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ).submatrix T.inputPerm id

theorem rowPermMatrix_def :
    rowPermMatrix T = (1 : Matrix (Fin m) (Fin m) ℝ).submatrix T.inputPerm id := rfl

theorem rowPermMatrix_apply (r i : Fin m) :
    rowPermMatrix T r i = if T.inputPerm r = i then 1 else 0 := rfl

/-- Column-permutation matrix `X` corresponding to `T.statePerm`. -/
def colPermMatrix : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id T.statePerm

theorem colPermMatrix_def :
    colPermMatrix T = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id T.statePerm := rfl

theorem colPermMatrix_apply (j c : Fin n) :
    colPermMatrix T j c = if j = T.statePerm c then 1 else 0 := rfl

theorem blockPermutedGain_eq_mul (K : Matrix (Fin m) (Fin n) ℝ) :
    blockPermutedGain T K = rowPermMatrix T * K * colPermMatrix T := by
  ext r c
  rw [blockPermutedGain_apply, Matrix.mul_assoc]
  simp only [rowPermMatrix, colPermMatrix, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  have hinner : ∀ x : Fin m,
      (∑ y : Fin n, K x y * (if y = T.statePerm c then (1 : ℝ) else 0)) =
        K x (T.statePerm c) := fun x ↦ by
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]
  calc K (T.inputPerm r) (T.statePerm c)
      = ∑ x : Fin m, (if x = T.inputPerm r then K x (T.statePerm c) else 0) := by simp
    _ = ∑ x : Fin m, (if T.inputPerm r = x then 1 else 0) * K x (T.statePerm c) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hr : x = T.inputPerm r
          · subst hr; simp
          · simp [hr, Ne.symm hr]

/-- Predicate indicating that the `(p, q)` block of `\boldsymbol{\mathcal{K}}(K, T)` has at least
one nonzero entry. -/
def blockNonzero (K : Matrix (Fin m) (Fin n) ℝ) (p q : Fin ncn) : Prop :=
  ∃ (i : Fin m) (j : Fin n), T.inputMem p i ∧ T.stateMem q j ∧ K i j ≠ 0

theorem blockNonzero_def (K : Matrix (Fin m) (Fin n) ℝ) (p q : Fin ncn) :
    blockNonzero T K p q =
      ∃ (i : Fin m) (j : Fin n), T.inputMem p i ∧ T.stateMem q j ∧ K i j ≠ 0 := rfl

/-- Equivalently, `(p, q)` is nonzero iff `blockPermutedGain T K` has a nonzero entry in the
`p`-th row group and `q`-th column group. -/
theorem blockNonzero_iff_submatrix (K : Matrix (Fin m) (Fin n) ℝ) (p q : Fin ncn) :
    blockNonzero T K p q ↔
      ∃ (r : Fin m) (c : Fin n),
        groupPrefix T.mVec p ≤ r.val ∧ r.val < groupPrefix T.mVec p + T.mVec p ∧
        groupPrefix T.nVec q ≤ c.val ∧ c.val < groupPrefix T.nVec q + T.nVec q ∧
        blockPermutedGain T K r c ≠ 0 := by
  constructor
  · rintro ⟨i, j, hi, hj, hK⟩
    refine ⟨T.inputPerm.symm i, T.statePerm.symm j, hi.1, hi.2, hj.1, hj.2, ?_⟩
    simpa [blockPermutedGain_apply] using hK
  · rintro ⟨r, c, hr1, hr2, hc1, hc2, hK⟩
    refine ⟨T.inputPerm r, T.statePerm c, ?_, ?_, hK⟩
    · simpa [CyberTopology.inputMem] using And.intro hr1 hr2
    · simpa [CyberTopology.stateMem] using And.intro hc1 hc2

/-- Number of nonzero off-diagonal blocks in the `q`-th block column of
`\boldsymbol{\mathcal{K}}(K, T)`, i.e., `n_{\mathrm{off}_q}(K, T)`. -/
noncomputable def outgoingIntraLinks (K : Matrix (Fin m) (Fin n) ℝ) (q : Fin ncn) : ℕ :=
  (@Finset.filter (Fin ncn) (fun p : Fin ncn ↦ p ≠ q ∧ blockNonzero T K p q)
    (Classical.decPred _) Finset.univ).card

theorem outgoingIntraLinks_def (K : Matrix (Fin m) (Fin n) ℝ) (q : Fin ncn) :
    outgoingIntraLinks T K q =
      (@Finset.filter (Fin ncn) (fun p : Fin ncn ↦ p ≠ q ∧ blockNonzero T K p q)
        (Classical.decPred _) Finset.univ).card := rfl

/-- Total intra-layer channels `n_{cc}(K, T) = \mathbf{n}^T \mathbf{n}_{\mathrm{off}}`. -/
noncomputable def intraChannelCount (K : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  ∑ q : Fin ncn, T.nVec q * outgoingIntraLinks T K q

theorem intraChannelCount_def (K : Matrix (Fin m) (Fin n) ℝ) :
    intraChannelCount T K = ∑ q : Fin ncn, T.nVec q * outgoingIntraLinks T K q := rfl

/-- Number of nonzero rows of `K`, `n_{\mathrm{row}}(K)`. -/
noncomputable def nonzeroRowCount (K : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (@Finset.filter (Fin m) (fun i : Fin m ↦ ∃ j : Fin n, K i j ≠ 0)
    (Classical.decPred _) Finset.univ).card

theorem nonzeroRowCount_def (K : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroRowCount K =
      (@Finset.filter (Fin m) (fun i : Fin m ↦ ∃ j : Fin n, K i j ≠ 0)
        (Classical.decPred _) Finset.univ).card := rfl

/-- Number of nonzero columns of `K`, `n_{\mathrm{col}}(K)`. -/
noncomputable def nonzeroColCount (K : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (@Finset.filter (Fin n) (fun j : Fin n ↦ ∃ i : Fin m, K i j ≠ 0)
    (Classical.decPred _) Finset.univ).card

theorem nonzeroColCount_def (K : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroColCount K =
      (@Finset.filter (Fin n) (fun j : Fin n ↦ ∃ i : Fin m, K i j ≠ 0)
        (Classical.decPred _) Finset.univ).card := rfl

/-- Total inter-layer links `n_{cp}(K) = n_{\mathrm{row}}(K) + n_{\mathrm{col}}(K)`. -/
noncomputable def interLinkCount (K : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  nonzeroRowCount K + nonzeroColCount K

theorem interLinkCount_def (K : Matrix (Fin m) (Fin n) ℝ) :
    interLinkCount K = nonzeroRowCount K + nonzeroColCount K := rfl

end MasksAndBlocks

/-! ### 4. Communication Delays and Bandwidth Cost -/

section DelaysAndBandwidth

/-- Parameters for the communication network link pricing and propagation delays. -/
@[ext]
structure BandwidthParams where
  /-- Positive proportionality constant `\kappa > 0` in the transmission delay formulas. -/
  kappa : ℝ
  /-- Intra-layer propagation delay `\tau_{cpr} > 0`. -/
  tauCpr : ℝ
  /-- Inter-layer propagation delay `\tau_{dpr} > 0`. -/
  tauDpr : ℝ
  /-- Unit price `m_{cc} > 0` for intra-layer SDN bandwidth. -/
  mCc : ℝ
  /-- Unit price `m_{cp} > 0` for inter-layer LAN bandwidth. -/
  mCp : ℝ
  /-- Positivity of `\kappa`. -/
  kappa_pos : 0 < kappa
  /-- Positivity of `\tau_{cpr}`. -/
  tauCpr_pos : 0 < tauCpr
  /-- Positivity of `\tau_{dpr}`. -/
  tauDpr_pos : 0 < tauDpr
  /-- Positivity of `m_{cc}`. -/
  mCc_pos : 0 < mCc
  /-- Positivity of `m_{cp}`. -/
  mCp_pos : 0 < mCp

/-- Intra-layer transmission delay `\tau_{ctr} = \kappa n_{cc}(K, T) / b_{cc}`. -/
noncomputable def intraTransDelay {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcc : ℝ) : ℝ :=
  bp.kappa * ((intraChannelCount T K : ℝ) / bcc)

theorem intraTransDelay_def {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcc : ℝ) :
    intraTransDelay T bp K bcc = bp.kappa * ((intraChannelCount T K : ℝ) / bcc) := rfl

/-- Intra-layer total delay `\tau_c = \tau_{ctr} + \tau_{cpr}`. -/
noncomputable def intraDelay {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcc : ℝ) : ℝ :=
  intraTransDelay T bp K bcc + bp.tauCpr

theorem intraDelay_def {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcc : ℝ) :
    intraDelay T bp K bcc = intraTransDelay T bp K bcc + bp.tauCpr := rfl

/-- Inter-layer transmission delay `\tau_{dtr} = 2 \kappa n_{cp}(K) / b_{cp}`. -/
noncomputable def interTransDelay {n m : ℕ} (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) (bcp : ℝ) : ℝ :=
  2 * bp.kappa * ((interLinkCount K : ℝ) / bcp)

theorem interTransDelay_def {n m : ℕ} (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) (bcp : ℝ) :
    interTransDelay bp K bcp = 2 * bp.kappa * ((interLinkCount K : ℝ) / bcp) := rfl

/-- Inter-layer total delay `\tau_d = \tau_{dtr} + \tau_{dpr}`. -/
noncomputable def interDelay {n m : ℕ} (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) (bcp : ℝ) : ℝ :=
  interTransDelay bp K bcp + bp.tauDpr

theorem interDelay_def {n m : ℕ} (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) (bcp : ℝ) :
    interDelay bp K bcp = interTransDelay bp K bcp + bp.tauDpr := rfl

/-- Total round-trip delay `\tau_o = \tau_c + \tau_d`. -/
noncomputable def totalDelay (tauC tauD : ℝ) : ℝ :=
  tauC + tauD

theorem totalDelay_def (tauC tauD : ℝ) :
    totalDelay tauC tauD = tauC + tauD := rfl

/-- Bandwidth cost `S_{BW} = m_{cp} b_{cp} + m_{cc} b_{cc}`. -/
def bandwidthCostFromBandwidths (bp : BandwidthParams) (bcp bcc : ℝ) : ℝ :=
  bp.mCp * bcp + bp.mCc * bcc

theorem bandwidthCostFromBandwidths_def (bp : BandwidthParams) (bcp bcc : ℝ) :
    bandwidthCostFromBandwidths bp bcp bcc = bp.mCp * bcp + bp.mCc * bcc := rfl

/-- Bandwidth cost expressed in terms of delays `(\tau_d, \tau_o)` and link counts
`n_{cp}, n_{cc}`: `S_{BW} = 2 m_{cp} n_{cp} / (\tau_d - \tau_{dpr}) + m_{cc} n_{cc} /
(\tau_o - \tau_d - \tau_{cpr})`, with `\kappa` absorbed into `m_{cp}, m_{cc}`. -/
noncomputable def bandwidthCostDelays (tauDpr tauCpr mCp mCc : ℝ) (ncp ncc : ℕ)
    (tauD tauO : ℝ) : ℝ :=
  2 * mCp * (ncp : ℝ) / (tauD - tauDpr) + mCc * (ncc : ℝ) / (tauO - tauD - tauCpr)

theorem bandwidthCostDelays_def (tauDpr tauCpr mCp mCc : ℝ) (ncp ncc : ℕ)
    (tauD tauO : ℝ) :
    bandwidthCostDelays tauDpr tauCpr mCp mCc ncp ncc tauD tauO =
      2 * mCp * (ncp : ℝ) / (tauD - tauDpr) + mCc * (ncc : ℝ) / (tauO - tauD - tauCpr) := rfl

/-- Equivalence of the bandwidth-allocation cost and delay-parameterized cost when
`\kappa` is absorbed into `m_{cp}, m_{cc}` and the transmission delays are strictly positive. -/
theorem bandwidthCost_eq_delays {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) {bcp bcc : ℝ}
    (hbcp : 0 < bcp) (hbcc : 0 < bcc) (hncp : 0 < interLinkCount K)
    (hncc : 0 < intraChannelCount T K) :
    bp.mCp * bcp + bp.mCc * bcc =
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount K) (intraChannelCount T K)
        (interDelay bp K bcp)
        (totalDelay (intraDelay T bp K bcc) (interDelay bp K bcp)) := by
  have hncpR : (interLinkCount K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hncp.ne'
  have hnccR : (intraChannelCount T K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hncc.ne'
  have hk : bp.kappa ≠ 0 := bp.kappa_pos.ne'
  have hbcp0 : bcp ≠ 0 := hbcp.ne'
  have hbcc0 : bcc ≠ 0 := hbcc.ne'
  simp only [bandwidthCostDelays, totalDelay, intraDelay, interDelay, intraTransDelay,
    interTransDelay]
  have hd1 : 2 * bp.kappa * ((interLinkCount K : ℝ) / bcp) + bp.tauDpr - bp.tauDpr =
      2 * bp.kappa * ((interLinkCount K : ℝ) / bcp) := by ring
  have hd2 : bp.kappa * ((intraChannelCount T K : ℝ) / bcc) + bp.tauCpr +
      (2 * bp.kappa * ((interLinkCount K : ℝ) / bcp) + bp.tauDpr) -
      (2 * bp.kappa * ((interLinkCount K : ℝ) / bcp) + bp.tauDpr) - bp.tauCpr =
      bp.kappa * ((intraChannelCount T K : ℝ) / bcc) := by ring
  rw [hd1, hd2]
  field_simp [hncpR, hnccR, hk, hbcp0, hbcc0]

/-- Equality between `bandwidthCostFromBandwidths` and `bandwidthCostDelays` under strictly
positive link counts and bandwidths. -/
theorem bandwidthCostFromBandwidths_eq_delays {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) {bcp bcc : ℝ}
    (hbcp : 0 < bcp) (hbcc : 0 < bcc) (hncp : 0 < interLinkCount K)
    (hncc : 0 < intraChannelCount T K) :
    bandwidthCostFromBandwidths bp bcp bcc =
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount K) (intraChannelCount T K)
        (interDelay bp K bcp)
        (totalDelay (intraDelay T bp K bcc) (interDelay bp K bcp)) := by
  rw [bandwidthCostFromBandwidths_def]
  exact bandwidthCost_eq_delays T bp K hbcp hbcc hncp hncc

end DelaysAndBandwidth

end Papers.arxiv_2102_02403
