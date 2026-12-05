/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Mixed Hegselmann-Krause
   Dynamics II", arXiv:2112.13348, https://arxiv.org/abs/2112.13348, DOI:
   https://doi.org/10.3934/dcdsb.2022200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianCheeger
public import Papers.arxiv_2112_13348.Graphs

/-!
# Mixed Hegselmann–Krause Update Matrices, Trajectories, Diameter, and Hitting Times

This module formalizes Equation (1) of Hsin-Lun Li,
*Mixed Hegselmann-Krause Dynamics II* (`arXiv:2112.13348`,
`main.tex`, lines 125–140, 156, 233–239): closed profile
neighborhoods $\mathscr{N}_i(t)$, row-stochastic averaging matrices $A(t)$, mixed update matrices
$B(t) = \mathrm{diag}(\alpha(t)) + (I - \mathrm{diag}(\alpha(t))) A(t)$, the Laplacian
factorization $I - B(t) = (I - \mathrm{diag}(\alpha(t)))(I + D(t))^{-1}\mathscr{L}$, convexity
and opinion-diameter monotonicity, discrete-time trajectories, and the componentwise
$\delta$-triviality hitting time $\tau_\delta$.

## Main declarations

- **Mixed HK update matrices**:
  `Papers.arxiv_2112_13348.closedProfileNeighbors`,
  `Papers.arxiv_2112_13348.opinionAvgMatrix`,
  `Papers.arxiv_2112_13348.mixedHKMatrix`,
  `Papers.arxiv_2112_13348.one_sub_mixedHKMatrix_eq_lapMatrix`.
- **One-step update, diameter, trajectories, and hitting times**:
  `Papers.arxiv_2112_13348.mixedHKStep`,
  `Papers.arxiv_2112_13348.sub_mixedHKStep_eq_one_sub_smul_zero`,
  `Papers.arxiv_2112_13348.norm_sub_mixedHKStep_sq_eq`,
  `Papers.arxiv_2112_13348.le_mixedHKStep_ofLp`,
  `Papers.arxiv_2112_13348.mixedHKStep_ofLp_le`,
  `Papers.arxiv_2112_13348.IsDeltaTrivial.mixedHKStep`,
  `Papers.arxiv_2112_13348.maxDist`,
  `Papers.arxiv_2112_13348.maxDist_mixedHKStep_le`,
  `Papers.arxiv_2112_13348.mixedHKTrajectory`,
  `Papers.arxiv_2112_13348.maxDist_mixedHKTrajectory_antitone`,
  `Papers.arxiv_2112_13348.le_mixedHKTrajectory_ofLp`,
  `Papers.arxiv_2112_13348.mixedHKTrajectory_ofLp_le`,
  `Papers.arxiv_2112_13348.hittingTime`,
  `Papers.arxiv_2112_13348.hittingTime_lt_top_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.13348`):
- Definition 4 (`main.tex`, lines 100–107): `SimpleGraph.IsGenLaplacian` and
  `SimpleGraph.lapMatrix` (`PaperLib.Combinatorics.SpectralGraph.LaplacianCheeger`).
- Equation `(1)` (`\label{mHK-nondeter}`, `main.tex`, lines 125–140, 233–239):
  `Papers.arxiv_2112_13348.closedProfileNeighbors`,
  `Papers.arxiv_2112_13348.opinionAvgMatrix`,
  `Papers.arxiv_2112_13348.mixedHKMatrix`,
  `Papers.arxiv_2112_13348.one_sub_mixedHKMatrix_eq_lapMatrix`,
  `Papers.arxiv_2112_13348.mixedHKStep`,
  `Papers.arxiv_2112_13348.mixedHKTrajectory`.
- Hitting time $\tau_\delta$ (Theorem 5 `\label{Thm:fin}`, `main.tex`, line 156):
  `Papers.arxiv_2112_13348.hittingTime`, `Papers.arxiv_2112_13348.hittingTime_lt_top_iff`.
- Averaging neighborhood convention (`main.tex`, line 130): $\mathscr{N}_i(t)$ includes agent $i$
  itself (closed neighborhood of size $1 + d_i(t)$ in the simple profile graph
  $\tilde{G}(t) \cap \mathscr{G}(t)$), matching lines 81, 144, and 238.
-/

@[expose] public section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2112_13348

/-! ### 1. Closed-Neighborhood Averaging and Mixed Update Matrices -/

section MixedHKMatrix

variable {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]

/-- The **closed profile neighborhood** $\mathscr{N}_i(t)$ of agent `i`, consisting of `i` together
with all neighbors of `i` in `profileGraph ε G_tilde x`. -/
noncomputable def closedProfileNeighbors (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E)
    (i : V) : Finset V := by
  classical exact Finset.univ.filter fun j ↦ j = i ∨ (profileGraph ε G_tilde x).Adj i j

@[simp, grind =]
theorem mem_closedProfileNeighbors {ε : ℝ} {G_tilde : SimpleGraph V} {x : V → E} {i j : V} :
    j ∈ closedProfileNeighbors ε G_tilde x i ↔ j = i ∨ (profileGraph ε G_tilde x).Adj i j := by
  classical
  change j ∈ Finset.univ.filter (fun k ↦ k = i ∨ (profileGraph ε G_tilde x).Adj i k) ↔ _; simp

theorem self_mem_closedProfileNeighbors (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) (i : V) :
    i ∈ closedProfileNeighbors ε G_tilde x i := mem_closedProfileNeighbors.mpr (Or.inl rfl)

theorem closedProfileNeighbors_symm {ε : ℝ} {G_tilde : SimpleGraph V} {x : V → E} {i j : V} :
    j ∈ closedProfileNeighbors ε G_tilde x i ↔ i ∈ closedProfileNeighbors ε G_tilde x j := by
  simp only [mem_closedProfileNeighbors, eq_comm, SimpleGraph.adj_comm]

theorem closedProfileNeighbors_nonempty (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) (i : V) :
    (closedProfileNeighbors ε G_tilde x i).Nonempty :=
  ⟨i, self_mem_closedProfileNeighbors ε G_tilde x i⟩

theorem card_closedProfileNeighbors_pos (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) (i : V) :
    0 < (closedProfileNeighbors ε G_tilde x i).card :=
  (closedProfileNeighbors_nonempty ε G_tilde x i).card_pos

theorem card_closedProfileNeighbors_le_card (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) (i : V) :
    (closedProfileNeighbors ε G_tilde x i).card ≤ Fintype.card V := Finset.card_le_univ _

/-- The size of agent `i`'s closed profile neighborhood equals `1` plus its profile degree. -/
theorem card_closedProfileNeighbors_eq_one_add_degree (ε : ℝ) (G_tilde : SimpleGraph V)
    (x : V → E) [DecidableRel (profileGraph ε G_tilde x).Adj] (i : V) :
    (closedProfileNeighbors ε G_tilde x i).card = 1 + (profileGraph ε G_tilde x).degree i := by
  classical
  let P := profileGraph ε G_tilde x
  have heq : closedProfileNeighbors ε G_tilde x i = insert i (P.neighborFinset i) := by
    ext j; simp [P, SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_insert_of_notMem (P.notMem_neighborFinset_self i),
    P.card_neighborFinset_eq_degree, Nat.add_comm]

/-- The row-stochastic **opinion averaging matrix**
$A_{ij} = \mathbf{1}_{j \in \mathscr{N}_i} / |\mathscr{N}_i|$. -/
noncomputable def opinionAvgMatrix (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ by
    classical exact if j ∈ closedProfileNeighbors ε G_tilde x i then
      ((closedProfileNeighbors ε G_tilde x i).card : ℝ)⁻¹ else 0

theorem opinionAvgMatrix_apply [DecidableEq V] (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E)
    (i j : V) :
    opinionAvgMatrix ε G_tilde x i j =
      if j ∈ closedProfileNeighbors ε G_tilde x i then
        ((closedProfileNeighbors ε G_tilde x i).card : ℝ)⁻¹ else 0 := by
  unfold opinionAvgMatrix; by_cases h : j ∈ closedProfileNeighbors ε G_tilde x i <;> simp [h]

theorem opinionAvgMatrix_apply_of_mem {ε : ℝ} {G_tilde : SimpleGraph V} {x : V → E} {i j : V}
    (h : j ∈ closedProfileNeighbors ε G_tilde x i) :
    opinionAvgMatrix ε G_tilde x i j = ((closedProfileNeighbors ε G_tilde x i).card : ℝ)⁻¹ := by
  classical rw [opinionAvgMatrix_apply]; simp [h]

theorem opinionAvgMatrix_apply_of_notMem {ε : ℝ} {G_tilde : SimpleGraph V} {x : V → E} {i j : V}
    (h : j ∉ closedProfileNeighbors ε G_tilde x i) :
    opinionAvgMatrix ε G_tilde x i j = 0 := by
  classical rw [opinionAvgMatrix_apply]; simp [h]

/-- Every entry of `opinionAvgMatrix` is nonnegative. -/
theorem opinionAvgMatrix_nonneg (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) (i j : V) :
    0 ≤ opinionAvgMatrix ε G_tilde x i j := by
  classical rw [opinionAvgMatrix_apply]; split_ifs <;> positivity

/-- Every row of `opinionAvgMatrix` sums to `1`. -/
theorem sum_opinionAvgMatrix_eq_one (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) (i : V) :
    ∑ j : V, opinionAvgMatrix ε G_tilde x i j = 1 := by
  classical
  simp_rw [opinionAvgMatrix_apply]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter fun j ↦ j ∈ closedProfileNeighbors ε G_tilde x i) =
      closedProfileNeighbors ε G_tilde x i := by ext j; simp
  rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀
    (Nat.cast_pos.mpr (card_closedProfileNeighbors_pos ε G_tilde x i) : (0 : ℝ) < _).ne'

/-- Constant vectors are fixed by `opinionAvgMatrix`. -/
theorem opinionAvgMatrix_mulVec_const (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E) (c : ℝ) :
    opinionAvgMatrix ε G_tilde x *ᵥ (fun _ : V ↦ c) = fun _ : V ↦ c := by
  ext i; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_opinionAvgMatrix_eq_one]

/-- The **mixed Hegselmann–Krause update matrix**
$B = \mathrm{diag}(\alpha) + (I - \mathrm{diag}(\alpha)) A$. -/
noncomputable def mixedHKMatrix (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ by
    classical exact (if i = j then α i else 0) + (1 - α i) * opinionAvgMatrix ε G_tilde x i j

/-- Matrix decomposition `B = diag(α) + (1 - diag(α)) * A` of `mixedHKMatrix`. -/
theorem mixedHKMatrix_eq_diagonal_add [DecidableEq V] (ε : ℝ) (G_tilde : SimpleGraph V)
    (α : V → ℝ) (x : V → E) :
    mixedHKMatrix ε G_tilde α x =
      Matrix.diagonal α + (1 - Matrix.diagonal α) * opinionAvgMatrix ε G_tilde x := by
  ext i j
  have hsub : (1 : Matrix V V ℝ) - Matrix.diagonal α = Matrix.diagonal (fun k ↦ 1 - α k) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [Matrix.add_apply, hsub, Matrix.diagonal_mul]
  unfold mixedHKMatrix; by_cases hij : i = j <;> simp [hij]

theorem mixedHKMatrix_apply_self (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E)
    (i : V) :
    mixedHKMatrix ε G_tilde α x i i =
      α i + (1 - α i) * ((closedProfileNeighbors ε G_tilde x i).card : ℝ)⁻¹ := by
  unfold mixedHKMatrix
  simp [opinionAvgMatrix_apply_of_mem (self_mem_closedProfileNeighbors ε G_tilde x i)]

theorem mixedHKMatrix_apply_ne {ε : ℝ} {G_tilde : SimpleGraph V} {α : V → ℝ} {x : V → E}
    {i j : V} (hij : i ≠ j) :
    mixedHKMatrix ε G_tilde α x i j = (1 - α i) * opinionAvgMatrix ε G_tilde x i j := by
  unfold mixedHKMatrix; simp [hij]

/-- Laplacian factorization `1 - B = diag(1 - α) * diag((1 + d)⁻¹) * P.lapMatrix ℝ` of
`mixedHKMatrix` in terms of the profile graph Laplacian. -/
theorem one_sub_mixedHKMatrix_eq_lapMatrix [DecidableEq V] (ε : ℝ) (G_tilde : SimpleGraph V)
    (α : V → ℝ) (x : V → E) [DecidableRel (profileGraph ε G_tilde x).Adj] :
    1 - mixedHKMatrix ε G_tilde α x =
      Matrix.diagonal (fun i ↦ 1 - α i) *
        Matrix.diagonal (fun i ↦ (1 + ((profileGraph ε G_tilde x).degree i : ℝ))⁻¹) *
        (profileGraph ε G_tilde x).lapMatrix ℝ := by
  ext i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply]
  have hcard : ((closedProfileNeighbors ε G_tilde x i).card : ℝ) =
      1 + ((profileGraph ε G_tilde x).degree i : ℝ) := by
    exact_mod_cast card_closedProfileNeighbors_eq_one_add_degree ε G_tilde x i
  have hpos : (0 : ℝ) < 1 + ((profileGraph ε G_tilde x).degree i : ℝ) := by positivity
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mixedHKMatrix_apply_self, hcard]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte]
    field_simp [hpos.ne']; ring
  · rw [Matrix.one_apply_ne hij, mixedHKMatrix_apply_ne hij]
    by_cases hadj : (profileGraph ε G_tilde x).Adj i j
    · rw [opinionAvgMatrix_apply_of_mem (mem_closedProfileNeighbors.mpr (Or.inr hadj)), hcard]
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]; ring
    · have hnotMem : j ∉ closedProfileNeighbors ε G_tilde x i := by
        rw [mem_closedProfileNeighbors, not_or]; exact ⟨Ne.symm hij, hadj⟩
      rw [opinionAvgMatrix_apply_of_notMem hnotMem]
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]; ring

/-- Entries of `mixedHKMatrix` vanish outside the closed profile neighborhood. -/
theorem mixedHKMatrix_eq_zero_of_not_mem_closedProfileNeighbors {ε : ℝ} {G_tilde : SimpleGraph V}
    {α : V → ℝ} {x : V → E} {i j : V} (h : j ∉ closedProfileNeighbors ε G_tilde x i) :
    mixedHKMatrix ε G_tilde α x i j = 0 := by
  have hij : i ≠ j := fun heq ↦ h (heq ▸ self_mem_closedProfileNeighbors ε G_tilde x i)
  rw [mixedHKMatrix_apply_ne hij, opinionAvgMatrix_apply_of_notMem h, mul_zero]

/-- When `α i ∈ [0, 1]`, all entries in row `i` of `mixedHKMatrix` are nonnegative. -/
theorem mixedHKMatrix_nonneg {ε : ℝ} {G_tilde : SimpleGraph V} {α : V → ℝ} {x : V → E} {i : V}
    (hα : α i ∈ Set.Icc 0 1) (j : V) : 0 ≤ mixedHKMatrix ε G_tilde α x i j := by
  by_cases hij : i = j
  · subst hij; rw [mixedHKMatrix_apply_self]
    have h0 : 0 ≤ α i := hα.1
    have h1 : 0 ≤ 1 - α i := sub_nonneg.mpr hα.2
    positivity
  · rw [mixedHKMatrix_apply_ne hij]
    exact mul_nonneg (sub_nonneg.mpr hα.2) (opinionAvgMatrix_nonneg ε G_tilde x i j)

/-- Every row of `mixedHKMatrix` sums to `1`. -/
theorem sum_mixedHKMatrix_eq_one (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E)
    (i : V) : ∑ j : V, mixedHKMatrix ε G_tilde α x i j = 1 := by
  classical
  rw [mixedHKMatrix_eq_diagonal_add]
  have hsub : (1 : Matrix V V ℝ) - Matrix.diagonal α = Matrix.diagonal (fun k ↦ 1 - α k) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  simp_rw [Matrix.add_apply, hsub, Matrix.diagonal_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_opinionAvgMatrix_eq_one]
  have hdiag : (∑ j : V, Matrix.diagonal α i j) = α i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact Matrix.diagonal_apply_ne _ hji.symm
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hdiag]; ring

/-- Constant vectors are fixed by `mixedHKMatrix`. -/
theorem mixedHKMatrix_mulVec_const (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E)
    (c : ℝ) : mixedHKMatrix ε G_tilde α x *ᵥ (fun _ : V ↦ c) = fun _ : V ↦ c := by
  ext i; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_mixedHKMatrix_eq_one]

/-- Every diagonal entry of `mixedHKMatrix` is bounded below by `(Fintype.card V)⁻¹` when
`α i ∈ [0, 1]`. -/
theorem diag_mixedHKMatrix_ge_inv_card {ε : ℝ} {G_tilde : SimpleGraph V} {α : V → ℝ} {x : V → E}
    {i : V} (hα : α i ∈ Set.Icc 0 1) :
    (Fintype.card V : ℝ)⁻¹ ≤ mixedHKMatrix ε G_tilde α x i i := by
  rw [mixedHKMatrix_apply_self]
  have hcard_pos : (0 : ℝ) < (closedProfileNeighbors ε G_tilde x i).card :=
    Nat.cast_pos.mpr (card_closedProfileNeighbors_pos ε G_tilde x i)
  have hcard_le : ((closedProfileNeighbors ε G_tilde x i).card : ℝ) ≤ Fintype.card V :=
    Nat.cast_le.mpr (card_closedProfileNeighbors_le_card ε G_tilde x i)
  have hone_le : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hinv_le_one : (Fintype.card V : ℝ)⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hone_le
  calc (Fintype.card V : ℝ)⁻¹
      = α i * (Fintype.card V : ℝ)⁻¹ + (1 - α i) * (Fintype.card V : ℝ)⁻¹ := by ring
    _ ≤ α i * 1 + (1 - α i) * ((closedProfileNeighbors ε G_tilde x i).card : ℝ)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left hinv_le_one hα.1)
          (mul_le_mul_of_nonneg_left (inv_anti₀ hcard_pos hcard_le) (sub_nonneg.mpr hα.2))
    _ = α i + (1 - α i) * ((closedProfileNeighbors ε G_tilde x i).card : ℝ)⁻¹ := by ring

/-- Every profile-adjacent off-diagonal entry of `mixedHKMatrix` is bounded below by
`(1 - α i) / Fintype.card V` when `α i ∈ [0, 1]`. -/
theorem offDiag_mixedHKMatrix_ge {ε : ℝ} {G_tilde : SimpleGraph V} {α : V → ℝ} {x : V → E}
    {i j : V} (hadj : (profileGraph ε G_tilde x).Adj i j) (hα : α i ∈ Set.Icc 0 1) :
    (1 - α i) / (Fintype.card V : ℝ) ≤ mixedHKMatrix ε G_tilde α x i j := by
  rw [mixedHKMatrix_apply_ne hadj.ne,
    opinionAvgMatrix_apply_of_mem (mem_closedProfileNeighbors.mpr (Or.inr hadj)), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hα.2)
    (Nat.cast_pos.mpr (card_closedProfileNeighbors_pos ε G_tilde x i))
    (Nat.cast_le.mpr (card_closedProfileNeighbors_le_card ε G_tilde x i))

end MixedHKMatrix

/-! ### 2. One-Step Update, Opinion Diameter, Trajectories, and Hitting Times -/

section MixedHKStep

variable {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the **mixed Hegselmann–Krause update** on `E`:
`(mixedHKStep ε G_tilde α x) i = ∑ j, mixedHKMatrix ε G_tilde α x i j • x j`. -/
noncomputable def mixedHKStep (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E) :
    V → E := fun i ↦ ∑ j : V, mixedHKMatrix ε G_tilde α x i j • x j

theorem mixedHKStep_def (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E) :
    mixedHKStep ε G_tilde α x = fun i ↦ ∑ j : V, mixedHKMatrix ε G_tilde α x i j • x j := rfl

@[simp, grind =] theorem mixedHKStep_apply (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ)
    (x : V → E) (i : V) :
    mixedHKStep ε G_tilde α x i = ∑ j : V, mixedHKMatrix ε G_tilde α x i j • x j := rfl

/-- Explicit closed-neighborhood averaging formula
$x_i^+ = \alpha_i x_i + \frac{1 - \alpha_i}{|\mathscr{N}_i|} \sum_{k \in \mathscr{N}_i} x_k$. -/
theorem mixedHKStep_apply_eq_avg (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E)
    (i : V) :
    mixedHKStep ε G_tilde α x i =
      α i • x i +
        ((1 - α i) / ((closedProfileNeighbors ε G_tilde x i).card : ℝ)) •
          ∑ k ∈ closedProfileNeighbors ε G_tilde x i, x k := by
  classical
  rw [mixedHKStep_apply, mixedHKMatrix_eq_diagonal_add]
  have hsub : (1 : Matrix V V ℝ) - Matrix.diagonal α = Matrix.diagonal (fun k ↦ 1 - α k) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  simp_rw [Matrix.add_apply, hsub, Matrix.diagonal_mul, add_smul]; rw [Finset.sum_add_distrib]
  have h1 : (∑ j : V, Matrix.diagonal α i j • x j) = α i • x i := by
    rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h2 : (∑ j : V, ((1 - α i) * opinionAvgMatrix ε G_tilde x i j) • x j) =
      ((1 - α i) / ((closedProfileNeighbors ε G_tilde x i).card : ℝ)) •
        ∑ k ∈ closedProfileNeighbors ε G_tilde x i, x k := by
    rw [← Finset.sum_subset (Finset.subset_univ (closedProfileNeighbors ε G_tilde x i))]
    · rw [Finset.smul_sum, div_eq_mul_inv]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [opinionAvgMatrix_apply_of_mem hk]
    · intro k _ hk; rw [opinionAvgMatrix_apply_of_notMem hk, mul_zero, zero_smul]
  rw [h1, h2]

/-- Difference identity `x i - mixedHKStep ε G_tilde α x i` in terms of `closedProfileNeighbors`. -/
theorem sub_mixedHKStep_apply_eq_avg (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E)
    (i : V) :
    x i - mixedHKStep ε G_tilde α x i =
      ((1 - α i) / ((closedProfileNeighbors ε G_tilde x i).card : ℝ)) •
        ∑ k ∈ closedProfileNeighbors ε G_tilde x i, (x i - x k) := by
  rw [mixedHKStep_apply_eq_avg, Finset.sum_sub_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, ← mul_smul]
  have hne : ((closedProfileNeighbors ε G_tilde x i).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_closedProfileNeighbors_pos ε G_tilde x i)).ne'
  have hcoeff :
      (1 - α i) / ((closedProfileNeighbors ε G_tilde x i).card : ℝ) *
        ((closedProfileNeighbors ε G_tilde x i).card : ℝ) = 1 - α i :=
    div_mul_cancel₀ _ hne
  rw [hcoeff, sub_smul, one_smul]; abel

/-- Factoring `(1 - α i)` out of the one-step increment `x i - mixedHKStep ε G_tilde α x i`:
it equals `(1 - α i)` times the zero-stubbornness increment `x i - mixedHKStep ε G_tilde 0 x i`. -/
theorem sub_mixedHKStep_eq_one_sub_smul_zero (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ)
    (x : V → E) (i : V) :
    x i - mixedHKStep ε G_tilde α x i =
      (1 - α i) • (x i - mixedHKStep ε G_tilde 0 x i) := by
  rw [sub_mixedHKStep_apply_eq_avg, sub_mixedHKStep_apply_eq_avg, smul_smul]
  congr 1; simp [div_eq_mul_inv]

/-- Squared-norm factorization of the one-step increment in terms of the zero-stubbornness step. -/
theorem norm_sub_mixedHKStep_sq_eq (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E)
    (i : V) :
    ‖x i - mixedHKStep ε G_tilde α x i‖ ^ 2 =
      (1 - α i) ^ 2 * ‖x i - mixedHKStep ε G_tilde 0 x i‖ ^ 2 := by
  rw [sub_mixedHKStep_eq_one_sub_smul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- An absolutely stubborn agent (`α i = 1`) keeps its opinion unchanged under `mixedHKStep`. -/
theorem mixedHKStep_of_stubborn (ε : ℝ) (G_tilde : SimpleGraph V) {α : V → ℝ} (x : V → E)
    {i : V} (hα : α i = 1) : mixedHKStep ε G_tilde α x i = x i := by
  rw [mixedHKStep_apply_eq_avg, hα, one_smul, sub_self, zero_div, zero_smul, add_zero]

/-- Coordinatewise matrix-vector form of `mixedHKStep` on `EuclideanSpace ℝ ι`. -/
theorem mixedHKStep_ofLp_apply {ι : Type*} [Fintype ι] (ε : ℝ) (G_tilde : SimpleGraph V)
    (α : V → ℝ) (x : V → EuclideanSpace ℝ ι) (i : V) (k : ι) :
    (mixedHKStep ε G_tilde α x i).ofLp k =
      (mixedHKMatrix ε G_tilde α x *ᵥ fun j ↦ (x j).ofLp k) i := by
  simp [mixedHKStep_apply, Matrix.mulVec, dotProduct]

/-- Coordinatewise increment identity `(x - mixedHKStep x)_k = (1 - B) *ᵥ x_k` on
`EuclideanSpace ℝ ι`. -/
theorem sub_mixedHKStep_ofLp_apply {ι : Type*} [Fintype ι] [DecidableEq V] (ε : ℝ)
    (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → EuclideanSpace ℝ ι) (i : V) (k : ι) :
    (x i - mixedHKStep ε G_tilde α x i).ofLp k =
      ((1 - mixedHKMatrix ε G_tilde α x) *ᵥ fun j ↦ (x j).ofLp k) i := by
  rw [PiLp.sub_apply, mixedHKStep_ofLp_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]

/-- Convex-hull coordinate lower bound under `mixedHKStep` when `α i ∈ [0, 1]`. -/
theorem le_mixedHKStep_ofLp {ι : Type*} [Fintype ι] {ε : ℝ} {G_tilde : SimpleGraph V}
    {α : V → ℝ} (hα : ∀ i : V, α i ∈ Set.Icc 0 1) {x : V → EuclideanSpace ℝ ι} {k : ι} {m : ℝ}
    (hm : ∀ j : V, m ≤ (x j).ofLp k) (i : V) :
    m ≤ (mixedHKStep ε G_tilde α x i).ofLp k := by
  rw [mixedHKStep_ofLp_apply, Matrix.mulVec, dotProduct]
  calc m = (∑ j : V, mixedHKMatrix ε G_tilde α x i j) * m := by
          rw [sum_mixedHKMatrix_eq_one, one_mul]
    _ = ∑ j : V, mixedHKMatrix ε G_tilde α x i j * m := Finset.sum_mul _ _ _
    _ ≤ ∑ j : V, mixedHKMatrix ε G_tilde α x i j * (x j).ofLp k :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hm j) (mixedHKMatrix_nonneg (hα i) j)

/-- Convex-hull coordinate upper bound under `mixedHKStep` when `α i ∈ [0, 1]`. -/
theorem mixedHKStep_ofLp_le {ι : Type*} [Fintype ι] {ε : ℝ} {G_tilde : SimpleGraph V}
    {α : V → ℝ} (hα : ∀ i : V, α i ∈ Set.Icc 0 1) {x : V → EuclideanSpace ℝ ι} {k : ι} {M : ℝ}
    (hM : ∀ j : V, (x j).ofLp k ≤ M) (i : V) :
    (mixedHKStep ε G_tilde α x i).ofLp k ≤ M := by
  rw [mixedHKStep_ofLp_apply, Matrix.mulVec, dotProduct]
  calc ∑ j : V, mixedHKMatrix ε G_tilde α x i j * (x j).ofLp k
      ≤ ∑ j : V, mixedHKMatrix ε G_tilde α x i j * M :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hM j) (mixedHKMatrix_nonneg (hα i) j)
    _ = (∑ j : V, mixedHKMatrix ε G_tilde α x i j) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_mixedHKMatrix_eq_one, one_mul]

/-- Convexity preservation: if `x` is `δ`-trivial and all stubbornness weights lie in `[0, 1]`,
then `mixedHKStep ε G_tilde α x` remains `δ`-trivial. -/
theorem IsDeltaTrivial.mixedHKStep {δ : ℝ} {x : V → E} (hx : IsDeltaTrivial δ x) {ε : ℝ}
    {G_tilde : SimpleGraph V} {α : V → ℝ} (hα : ∀ i : V, α i ∈ Set.Icc 0 1) :
    IsDeltaTrivial δ (Papers.arxiv_2112_13348.mixedHKStep ε G_tilde α x) := by
  intro i j
  let row_i : V → ℝ := fun k ↦ mixedHKMatrix ε G_tilde α x i k
  let row_j : V → ℝ := fun l ↦ mixedHKMatrix ε G_tilde α x j l
  have hsum_i : ∑ k : V, row_i k = 1 := sum_mixedHKMatrix_eq_one ε G_tilde α x i
  have hsum_j : ∑ l : V, row_j l = 1 := sum_mixedHKMatrix_eq_one ε G_tilde α x j
  have hdiff : Papers.arxiv_2112_13348.mixedHKStep ε G_tilde α x i -
      Papers.arxiv_2112_13348.mixedHKStep ε G_tilde α x j =
      ∑ k : V, ∑ l : V, (row_i k * row_j l) • (x k - x l) := by
    have hlhs1 : Papers.arxiv_2112_13348.mixedHKStep ε G_tilde α x i =
        ∑ k : V, ∑ l : V, (row_i k * row_j l) • x k := by
      rw [mixedHKStep_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, hsum_j, mul_one]
    have hlhs2 : Papers.arxiv_2112_13348.mixedHKStep ε G_tilde α x j =
        ∑ k : V, ∑ l : V, (row_i k * row_j l) • x l := by
      rw [mixedHKStep_apply, Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul, hsum_i, one_mul]
    rw [hlhs1, hlhs2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ (smul_sub (row_i k * row_j l) (x k) (x l)).symm
  have hb_sum : (∑ k : V, ∑ l : V, row_i k * row_j l * δ) = δ := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_j, mul_one, hsum_i, one_mul]
  rw [hdiff]
  calc ‖∑ k : V, ∑ l : V, (row_i k * row_j l) • (x k - x l)‖
      ≤ ∑ k : V, ‖∑ l : V, (row_i k * row_j l) • (x k - x l)‖ := norm_sum_le _ _
    _ ≤ ∑ k : V, ∑ l : V, ‖(row_i k * row_j l) • (x k - x l)‖ :=
        Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _
    _ ≤ ∑ k : V, ∑ l : V, row_i k * row_j l * δ :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ by
          have hnn : 0 ≤ row_i k * row_j l :=
            mul_nonneg (mixedHKMatrix_nonneg (hα i) k) (mixedHKMatrix_nonneg (hα j) l)
          rw [norm_smul, Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hx k l) hnn
    _ = δ := hb_sum

/-- Maximum pairwise opinion distance $\max_{i, j \in V} \|x_i - x_j\|$ (`0` when `V` is empty). -/
noncomputable def maxDist (x : V → E) : ℝ :=
  (((Finset.univ ×ˢ Finset.univ : Finset (V × V)).sup fun p ↦ ‖x p.1 - x p.2‖₊ : ℝ≥0) : ℝ)

omit [NormedSpace ℝ E] in
theorem maxDist_def (x : V → E) :
    maxDist x =
      (((Finset.univ ×ˢ Finset.univ : Finset (V × V)).sup fun p ↦ ‖x p.1 - x p.2‖₊ : ℝ≥0) : ℝ) :=
  rfl

omit [NormedSpace ℝ E] in
theorem maxDist_nonneg (x : V → E) : 0 ≤ maxDist x := NNReal.coe_nonneg _

omit [NormedSpace ℝ E] in
theorem norm_sub_le_maxDist (x : V → E) (i j : V) : ‖x i - x j‖ ≤ maxDist x := by
  have hmem : (i, j) ∈ (Finset.univ : Finset V) ×ˢ Finset.univ := Finset.mem_univ _
  exact_mod_cast (Finset.le_sup (f := fun p : V × V ↦ ‖x p.1 - x p.2‖₊) hmem)

omit [NormedSpace ℝ E] in
theorem isDeltaTrivial_maxDist (x : V → E) : IsDeltaTrivial (maxDist x) x :=
  norm_sub_le_maxDist x

omit [NormedSpace ℝ E] in
theorem maxDist_le_iff {x : V → E} {δ : ℝ} (hδ : 0 ≤ δ) :
    maxDist x ≤ δ ↔ IsDeltaTrivial δ x := by
  refine ⟨fun h i j ↦ (norm_sub_le_maxDist x i j).trans h, fun h ↦ ?_⟩
  rw [maxDist_def, ← Real.coe_toNNReal δ hδ]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun p _ ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal δ hδ]
  exact h p.1 p.2

/-- The opinion diameter `maxDist` is nonincreasing under `mixedHKStep` whenever `α i ∈ [0, 1]`. -/
theorem maxDist_mixedHKStep_le {ε : ℝ} {G_tilde : SimpleGraph V} {α : V → ℝ}
    (hα : ∀ i : V, α i ∈ Set.Icc 0 1) (x : V → E) :
    maxDist (mixedHKStep ε G_tilde α x) ≤ maxDist x :=
  (maxDist_le_iff (maxDist_nonneg x)).mpr ((isDeltaTrivial_maxDist x).mixedHKStep hα)

end MixedHKStep

/-! ### 3. Trajectories and Hitting Times -/

section TrajectoryAndHittingTime

variable {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete-time opinion trajectory generated from `x₀` by iterating `mixedHKStep` along update
graphs `G_tilde` and stubbornness profiles `α`. -/
noncomputable def mixedHKTrajectory (ε : ℝ) (G_tilde : ℕ → SimpleGraph V) (α : ℕ → V → ℝ)
    (x₀ : V → E) : ℕ → V → E
  | 0 => x₀
  | t + 1 => mixedHKStep ε (G_tilde t) (α t) (mixedHKTrajectory ε G_tilde α x₀ t)

@[simp]
theorem mixedHKTrajectory_zero (ε : ℝ) (G_tilde : ℕ → SimpleGraph V) (α : ℕ → V → ℝ)
    (x₀ : V → E) : mixedHKTrajectory ε G_tilde α x₀ 0 = x₀ := rfl

@[simp] theorem mixedHKTrajectory_succ (ε : ℝ) (G_tilde : ℕ → SimpleGraph V) (α : ℕ → V → ℝ)
    (x₀ : V → E) (t : ℕ) :
    mixedHKTrajectory ε G_tilde α x₀ (t + 1) =
      mixedHKStep ε (G_tilde t) (α t) (mixedHKTrajectory ε G_tilde α x₀ t) := rfl

/-- If `x₀` is `δ`-trivial and all stubbornness weights lie in `[0, 1]`, the trajectory remains
`δ`-trivial at every time `t`. -/
theorem IsDeltaTrivial.mixedHKTrajectory {δ : ℝ} {x₀ : V → E} (hx₀ : IsDeltaTrivial δ x₀) {ε : ℝ}
    {G_tilde : ℕ → SimpleGraph V} {α : ℕ → V → ℝ}
    (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) (t : ℕ) :
    IsDeltaTrivial δ (mixedHKTrajectory ε G_tilde α x₀ t) := by
  induction t with
  | zero => exact hx₀
  | succ s ih => exact ih.mixedHKStep (hα s)

/-- The opinion diameter `maxDist` is antitone along `mixedHKTrajectory` when `α t i ∈ [0, 1]`. -/
theorem maxDist_mixedHKTrajectory_antitone {ε : ℝ} {G_tilde : ℕ → SimpleGraph V}
    {α : ℕ → V → ℝ} (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) (x₀ : V → E) :
    Antitone fun t : ℕ ↦ maxDist (mixedHKTrajectory ε G_tilde α x₀ t) :=
  antitone_nat_of_succ_le fun t ↦ maxDist_mixedHKStep_le (hα t) _

/-- Coordinatewise lower bound preserved along `mixedHKTrajectory` when `α t i ∈ [0, 1]`. -/
theorem le_mixedHKTrajectory_ofLp {ι : Type*} [Fintype ι] {ε : ℝ}
    {G_tilde : ℕ → SimpleGraph V} {α : ℕ → V → ℝ}
    (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) {x₀ : V → EuclideanSpace ℝ ι} {k : ι} {m : ℝ}
    (hm : ∀ j : V, m ≤ (x₀ j).ofLp k) (t : ℕ) (i : V) :
    m ≤ (mixedHKTrajectory ε G_tilde α x₀ t i).ofLp k := by
  induction t generalizing i with
  | zero => exact hm i
  | succ s ih =>
    rw [mixedHKTrajectory_succ]
    exact le_mixedHKStep_ofLp (hα s) ih i

/-- Coordinatewise upper bound preserved along `mixedHKTrajectory` when `α t i ∈ [0, 1]`. -/
theorem mixedHKTrajectory_ofLp_le {ι : Type*} [Fintype ι] {ε : ℝ}
    {G_tilde : ℕ → SimpleGraph V} {α : ℕ → V → ℝ}
    (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) {x₀ : V → EuclideanSpace ℝ ι} {k : ι} {M : ℝ}
    (hM : ∀ j : V, (x₀ j).ofLp k ≤ M) (t : ℕ) (i : V) :
    (mixedHKTrajectory ε G_tilde α x₀ t i).ofLp k ≤ M := by
  induction t generalizing i with
  | zero => exact hM i
  | succ s ih =>
    rw [mixedHKTrajectory_succ]
    exact mixedHKStep_ofLp_le (hα s) ih i

/-- First hitting time $\tau_\delta \in \mathbb{N}_\infty$ at which all connected components of the
profile graph become `δ`-trivial (`⊤` if this never occurs). -/
noncomputable def hittingTime (δ ε : ℝ) (G_tilde : ℕ → SimpleGraph V) (α : ℕ → V → ℝ)
    (x₀ : V → E) : ℕ∞ :=
  sInf {τ : ℕ∞ | ∃ t : ℕ, τ = t ∧
    AllComponentsDeltaTrivial δ
      (profileGraph ε (G_tilde t) (mixedHKTrajectory ε G_tilde α x₀ t))
      (mixedHKTrajectory ε G_tilde α x₀ t)}

theorem hittingTime_def (δ ε : ℝ) (G_tilde : ℕ → SimpleGraph V) (α : ℕ → V → ℝ) (x₀ : V → E) :
    hittingTime δ ε G_tilde α x₀ =
      sInf {τ : ℕ∞ | ∃ t : ℕ, τ = t ∧
        AllComponentsDeltaTrivial δ
          (profileGraph ε (G_tilde t) (mixedHKTrajectory ε G_tilde α x₀ t))
          (mixedHKTrajectory ε G_tilde α x₀ t)} := rfl

@[simp] theorem hittingTime_lt_top_iff {δ ε : ℝ} {G_tilde : ℕ → SimpleGraph V} {α : ℕ → V → ℝ}
    {x₀ : V → E} :
    hittingTime δ ε G_tilde α x₀ < ⊤ ↔
      ∃ t : ℕ, AllComponentsDeltaTrivial δ
        (profileGraph ε (G_tilde t) (mixedHKTrajectory ε G_tilde α x₀ t))
        (mixedHKTrajectory ε G_tilde α x₀ t) := by
  rw [hittingTime_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨t, rfl, ht⟩, _⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, ⟨t, rfl, ht⟩, WithTop.coe_lt_top t⟩⟩

@[simp] theorem hittingTime_eq_top_iff {δ ε : ℝ} {G_tilde : ℕ → SimpleGraph V} {α : ℕ → V → ℝ}
    {x₀ : V → E} :
    hittingTime δ ε G_tilde α x₀ = ⊤ ↔
      ∀ t : ℕ, ¬ AllComponentsDeltaTrivial δ
        (profileGraph ε (G_tilde t) (mixedHKTrajectory ε G_tilde α x₀ t))
        (mixedHKTrajectory ε G_tilde α x₀ t) := by
  rw [← not_lt_top_iff, hittingTime_lt_top_iff, not_exists]

end TrajectoryAndHittingTime

end Papers.arxiv_2112_13348
