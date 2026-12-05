module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changxiang He, Jiayuan Zeng, Shuting Liu,
   Guang Zhang, Xiaofei Qin, Xuedian Zhang, Lele Liu, "Generalized Opinion Dynamics Model for
   Social Trust Networks in Opinion Maximization", arXiv:2103.05835 (v1),
   https://arxiv.org/abs/2103.05835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Opinion Dynamics Model (GODM) on Social Trust Networks

Formalization of Section 2 of Changxiang He et al., *Generalized Opinion Dynamics Model for
Social Trust Networks in Opinion Maximization* (`arXiv:2103.05835v1`,
`icme2021template.tex`):

1. **Row diagonal dominance**: equivalence between `Matrix.IsStrictlyRowDiagDominant` and the
   row-wise absolute off-diagonal inequality, determinant nonvanishing, invertibility, and the
   extreme-coordinate injectivity argument.
2. **GODM equilibrium and Friedkin–Johnsen specialization**: weighted signed adjacency matrices,
   signed degree and Laplacian matrices, the GODM matrix $\Lambda + (I - \Lambda)L$,
   invertibility under $0 < \alpha_i \le 1$, uniqueness of the Nash equilibrium of the consensus
   cost game, the $[-1, 1]$ box-invariance bound, and specialization at $\alpha_i = 1/2$ to the
   Friedkin–Johnsen model.
3. **Confidence index, PageRank, overall opinion, and feasibility**: PageRank transition matrix and
   strictly positive normalized PageRank (invariant under positive teleportation rescaling), mean
   predecessor evaluation, ReLU confidence index, counterexamples showing singularity at
   $\alpha_i \in \{0, 2\}$, overall opinion, contribution index vector, and internal opinion
   modification feasibility.

## Main declarations

- `Papers.«arxiv-2103.05835».strictlyRowDiagDominant_det_ne_zero`
- `Papers.«arxiv-2103.05835».trustDigraph`, `Papers.«arxiv-2103.05835».signedDegreeMatrix`,
  `Papers.«arxiv-2103.05835».signedLaplacian`, `Papers.«arxiv-2103.05835».godmMatrix`
- `Papers.«arxiv-2103.05835».godmMatrix_isStrictlyRowDiagDominant`,
  `Papers.«arxiv-2103.05835».godmMatrix_det_ne_zero`
- `Papers.«arxiv-2103.05835».godmCost`, `Papers.«arxiv-2103.05835».godmEqOpinion`,
  `Papers.«arxiv-2103.05835».existsUnique_isNashEquilibrium_godmCost`,
  `Papers.«arxiv-2103.05835».godmEqOpinion_mem_Icc`,
  `Papers.«arxiv-2103.05835».godmEqOpinion_friedkinJohnsen`,
  `Papers.«arxiv-2103.05835».godmEqOpinion_half_eq_frac_filter`,
  `Papers.«arxiv-2103.05835».godmEqOpinion_half_eq_one_add_signedLaplacian_inv`
- `Papers.«arxiv-2103.05835».normPageRank`, `Papers.«arxiv-2103.05835».meanEval`,
  `Papers.«arxiv-2103.05835».linearConfidence_one`,
  `Papers.«arxiv-2103.05835».linearConfidence_zero`,
  `Papers.«arxiv-2103.05835».reluConfidence`,
  `Papers.«arxiv-2103.05835».godmMatrix_discrepancy1_relu_zero_witness`,
  `Papers.«arxiv-2103.05835».linearConfidence_discrepancy_q_swap_witness`,
  `Papers.«arxiv-2103.05835».godm_positive_relu_confidence_witness`
- `Papers.«arxiv-2103.05835».overallOpinion`, `Papers.«arxiv-2103.05835».contribIndex`,
  `Papers.«arxiv-2103.05835».IsInternalOpinionFeasible`

## Source correspondence

- `icme2021template.tex:105-106` (Section 1): negative-network opinion minimization equivalence
  (`overallOpinion_neg`).
- `icme2021template.tex:148` (Section 1): signed OMSTN specialization at $\alpha_i = 1/2$
  (`godmEqOpinion_half_eq_frac_filter`, `godmEqOpinion_half_eq_one_add_signedLaplacian_inv`).
- `icme2021template.tex:160-178` (Definition 1, Proposition 1 `\label{prop:diagonally-dominant}`):
  strictly diagonally dominant matrices and determinant nonvanishing.
- `icme2021template.tex:181-256` (Eq. (2.1)–(2.3) `\label{1}`–`\label{3}`, Theorem 2.1
  `\label{thm:ab}`, Proposition 2 `\label{pro:ab}`): Friedkin–Johnsen and GODM matrices, consensus
  cost, Nash equilibrium, and analytic formula.
- `icme2021template.tex:258-346` (Eq. (2.4)–(2.5) `\label{4}`–`\label{5}`, Definitions 2–4):
  PageRank, mean evaluation, ReLU confidence index, overall opinion, internal opinion feasibility,
  and contribution index.

## Source discrepancies

- Theorem 2.1 (`\label{thm:ab}`, `icme2021template.tex:217-221`) omits $0 < \alpha_i \le 1$, and
  Eq. (2.5) (`\label{5}`, `icme2021template.tex:308`) lands only in $[0, 1]$ rather than $(0, 1]$.
  Both `α = 0` (arising from Eq. (2.5) on a symmetric mutually distrusting `Fin 2` graph) and
  `α = 2` yield singular GODM matrices (`godmMatrix_discrepancy1_relu_zero_witness`,
  `godmMatrix_discrepancy1_alpha_two_witness`).
- In the prose following Eq. (2.4) (`\label{4}`, `icme2021template.tex:300-301`), the boundary
  values $q = 1$ and $q = 0$ are swapped relative to $\alpha_i = q m(i) + (1 - q) r(i)$: setting
  $q = 1$ yields $m(i)$ and $q = 0$ yields $r(i)$ (`linearConfidence_one`, `linearConfidence_zero`,
  `linearConfidence_discrepancy_q_swap_witness`).

## Formalization notes

- Proposition 2 (`\label{pro:ab}`, `icme2021template.tex:233-236`) implicitly assumes looplessness
  `A i i = 0`, which is needed to equate the cost derivative of Eq. (2.2) (`\label{2}`) with
  Eq. (2.3) (`\label{3}`).
- `icme2021template.tex:287` writes $\omega_{ij}$ for $j \in N^-(i)$ (reversed indices from
  outgoing convention); `meanEval` sums incoming weights `A j i`.
-/

public section

namespace Papers.arxiv_2103_05835

open Matrix

/-! ### Strictly Diagonally Dominant Matrices -/

section DiagDominantPrelims

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Characterization of `Matrix.IsStrictlyRowDiagDominant` on real matrices using `|·|`. -/
theorem isStrictlyRowDiagDominant_real_iff (A : Matrix V V ℝ) :
    A.IsStrictlyRowDiagDominant ↔ ∀ i : V, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i| := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  simp only [Matrix.offDiagRowSum_def, Real.norm_eq_abs]

/-- Every strictly row diagonally dominant real square matrix has nonzero determinant. -/
theorem strictlyRowDiagDominant_det_ne_zero {A : Matrix V V ℝ}
    (hA : A.IsStrictlyRowDiagDominant) : A.det ≠ 0 :=
  hA.det_ne_zero

/-- Every strictly row diagonally dominant real square matrix is a unit in `Matrix V V ℝ`. -/
theorem strictlyRowDiagDominant_isUnit {A : Matrix V V ℝ}
    (hA : A.IsStrictlyRowDiagDominant) : IsUnit A :=
  hA.isUnit

/-- Multiplication by a strictly row diagonally dominant real square matrix is bijective. -/
theorem strictlyRowDiagDominant_mulVec_bijective {A : Matrix V V ℝ}
    (hA : A.IsStrictlyRowDiagDominant) : Function.Bijective A.mulVec :=
  hA.mulVec_bijective

/-- Extreme-coordinate proof of homogeneous injectivity from strict row diagonal dominance. -/
theorem eq_zero_of_mulVec_eq_zero_of_isStrictlyRowDiagDominant {A : Matrix V V ℝ}
    (hA : A.IsStrictlyRowDiagDominant) {x : V → ℝ} (hx : A *ᵥ x = 0) : x = 0 := by
  by_contra hne
  have hne_i : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne_i
  have hne_univ : (Finset.univ : Finset V).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨k, _, hk_max⟩ := Finset.exists_mem_eq_sup' hne_univ (fun i ↦ |x i|)
  have hk_ge : ∀ j : V, |x j| ≤ |x k| := fun j ↦ by
    rw [← hk_max]
    exact Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ j)
  have hk_pos : 0 < |x k| := lt_of_lt_of_le (abs_pos.mpr hi₀) (hk_ge i₀)
  have hrow : A k k * x k + ∑ j ∈ Finset.univ.erase k, A k j * x j = 0 := by
    have h0 := congr_fun hx k
    simp only [mulVec, dotProduct, Pi.zero_apply] at h0
    rwa [← Finset.add_sum_erase Finset.univ (fun j ↦ A k j * x j) (Finset.mem_univ k)] at h0
  have heq : |∑ j ∈ Finset.univ.erase k, A k j * x j| = |A k k| * |x k| := by
    have hsub : ∑ j ∈ Finset.univ.erase k, A k j * x j = -(A k k * x k) :=
      eq_neg_of_add_eq_zero_right hrow
    rw [hsub, abs_neg, abs_mul]
  have hstrict : (∑ j ∈ Finset.univ.erase k, |A k j|) * |x k| < |A k k| * |x k| :=
    mul_lt_mul_of_pos_right ((isStrictlyRowDiagDominant_real_iff A).mp hA k) hk_pos
  have hbound : |∑ j ∈ Finset.univ.erase k, A k j * x j| ≤
      (∑ j ∈ Finset.univ.erase k, |A k j|) * |x k| := by
    calc
      |∑ j ∈ Finset.univ.erase k, A k j * x j|
          ≤ ∑ j ∈ Finset.univ.erase k, |A k j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase k, |A k j| * |x j| := by simp_rw [abs_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase k, |A k j| * |x k| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hk_ge j) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase k, |A k j|) * |x k| := (Finset.sum_mul _ _ _).symm
  linarith

end DiagDominantPrelims

/-! ### Social Trust Networks, GODM Matrix, and Nash Equilibrium -/

section TrustGraphDefs

variable {V : Type*}

/-- Directed social trust graph induced by the nonzero entries of a signed weight matrix `A`. -/
def trustDigraph (A : Matrix V V ℝ) : Digraph V where
  Adj i j := A i j ≠ 0

/-- Definitional unfolding of `trustDigraph`. -/
theorem trustDigraph_def (A : Matrix V V ℝ) :
    trustDigraph A = ⟨fun i j ↦ A i j ≠ 0⟩ := (rfl)

/-- Adjacency in `trustDigraph A` means `A i j ≠ 0`. -/
@[simp, grind =]
theorem trustDigraph_adj (A : Matrix V V ℝ) (i j : V) :
    (trustDigraph A).Adj i j ↔ A i j ≠ 0 := (Iff.rfl)

/-- `trustDigraph A` is loopless if and only if every diagonal entry `A i i` vanishes. -/
theorem isLoopless_trustDigraph_iff (A : Matrix V V ℝ) :
    (trustDigraph A).IsLoopless ↔ ∀ i, A i i = 0 := by
  rw [Digraph.isLoopless_iff]
  simp only [trustDigraph_adj, ne_eq, not_not]

/-- Weighted adjacency matrix constructed from a directed graph `G` and weight function `ω`. -/
noncomputable def trustAdjMatrix (G : Digraph V) (ω : V → V → ℝ) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦ if G.Adj i j then ω i j else 0

/-- Entry evaluation of `trustAdjMatrix` on an arc `(i, j)`. -/
@[simp, grind =]
theorem trustAdjMatrix_apply_of_adj {G : Digraph V} (ω : V → V → ℝ) {i j : V}
    (hij : G.Adj i j) : trustAdjMatrix G ω i j = ω i j := by
  classical
  change (if G.Adj i j then ω i j else 0) = ω i j
  exact ite_eq_left_iff.mpr fun h ↦ absurd hij h

/-- Entry evaluation of `trustAdjMatrix` on a non-arc `(i, j)`. -/
@[simp, grind =]
theorem trustAdjMatrix_apply_of_not_adj {G : Digraph V} (ω : V → V → ℝ) {i j : V}
    (hij : ¬ G.Adj i j) : trustAdjMatrix G ω i j = 0 := by
  classical
  change (if G.Adj i j then ω i j else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hij

/-- Restricting a weight matrix `A` to `trustDigraph A` recovers `A`. -/
theorem trustAdjMatrix_trustDigraph (A : Matrix V V ℝ) :
    trustAdjMatrix (trustDigraph A) (fun i j ↦ A i j) = A := by
  ext i j
  by_cases h : A i j = 0
  · exact (trustAdjMatrix_apply_of_not_adj _ fun hadj : A i j ≠ 0 ↦ hadj h).trans h.symm
  · exact trustAdjMatrix_apply_of_adj _ h

/-- Diagonal confidence index matrix `Λ = diag(α_1, ..., α_n)`. -/
def confidenceMatrix [DecidableEq V] (α : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal α

/-- Definitional unfolding of `confidenceMatrix`. -/
theorem confidenceMatrix_def [DecidableEq V] (α : V → ℝ) :
    confidenceMatrix α = Matrix.diagonal α := (rfl)

/-- Entry evaluation of `confidenceMatrix`. -/
@[simp, grind =]
theorem confidenceMatrix_apply [DecidableEq V] (α : V → ℝ) (i j : V) :
    confidenceMatrix α i j = if i = j then α i else 0 := by
  rw [confidenceMatrix_def, Matrix.diagonal_apply]

end TrustGraphDefs

section GODMModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Signed out-degree matrix `D` with diagonal entry `d_{ii} = ∑ j, |A i j|`. -/
def signedDegreeMatrix (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : V, |A i j|

/-- Definitional unfolding of `signedDegreeMatrix`. -/
theorem signedDegreeMatrix_def (A : Matrix V V ℝ) :
    signedDegreeMatrix A = Matrix.diagonal fun i ↦ ∑ j : V, |A i j| := (rfl)

/-- Entry evaluation of `signedDegreeMatrix`. -/
@[simp, grind =]
theorem signedDegreeMatrix_apply (A : Matrix V V ℝ) (i j : V) :
    signedDegreeMatrix A i j = if i = j then ∑ k : V, |A i k| else 0 := by
  rw [signedDegreeMatrix_def, Matrix.diagonal_apply]

/-- Signed Laplacian matrix `L = D - A`. -/
def signedLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ :=
  signedDegreeMatrix A - A

/-- Definitional unfolding of `signedLaplacian`. -/
theorem signedLaplacian_def (A : Matrix V V ℝ) :
    signedLaplacian A = signedDegreeMatrix A - A := (rfl)

/-- Entry evaluation of `signedLaplacian`. -/
@[simp, grind =]
theorem signedLaplacian_apply (A : Matrix V V ℝ) (i j : V) :
    signedLaplacian A i j = (if i = j then ∑ k : V, |A i k| else 0) - A i j := by
  rw [signedLaplacian_def, Matrix.sub_apply, signedDegreeMatrix_apply]

/-- GODM system matrix `Λ + (I - Λ)L`. -/
def godmMatrix (A : Matrix V V ℝ) (α : V → ℝ) : Matrix V V ℝ :=
  confidenceMatrix α + (1 - confidenceMatrix α) * signedLaplacian A

/-- Definitional unfolding of `godmMatrix`. -/
theorem godmMatrix_def (A : Matrix V V ℝ) (α : V → ℝ) :
    godmMatrix A α = confidenceMatrix α + (1 - confidenceMatrix α) * signedLaplacian A := (rfl)

/-- Entry formula for `godmMatrix A α`. -/
theorem godmMatrix_apply (A : Matrix V V ℝ) (α : V → ℝ) (i j : V) :
    godmMatrix A α i j =
      (if i = j then α i else 0) +
        (1 - α i) * ((if i = j then ∑ k : V, |A i k| else 0) - A i j) := by
  rw [godmMatrix_def, Matrix.add_apply, confidenceMatrix_apply, Matrix.mul_apply]
  have hdiag : ∀ k : V, ((1 : Matrix V V ℝ) - confidenceMatrix α) i k =
      if i = k then 1 - α i else 0 := fun k ↦ by
    rw [Matrix.sub_apply, Matrix.one_apply, confidenceMatrix_apply]
    split_ifs <;> simp
  simp [hdiag, ite_mul, zero_mul, signedLaplacian_apply]

/-- Diagonal entry of `godmMatrix A α`. -/
@[simp, grind =]
theorem godmMatrix_apply_self (A : Matrix V V ℝ) (α : V → ℝ) (i : V) :
    godmMatrix A α i i = α i + (1 - α i) * ((∑ k : V, |A i k|) - A i i) := by
  simp [godmMatrix_apply]

/-- Diagonal entry of `godmMatrix A α` when `trustDigraph A` is loopless. -/
theorem godmMatrix_apply_self_of_isLoopless {A : Matrix V V ℝ}
    (hloop : (trustDigraph A).IsLoopless) (α : V → ℝ) (i : V) :
    godmMatrix A α i i = α i + (1 - α i) * ∑ k : V, |A i k| := by
  rw [godmMatrix_apply_self, (isLoopless_trustDigraph_iff A).mp hloop i, sub_zero]

/-- Off-diagonal entry of `godmMatrix A α` for `i ≠ j`. -/
@[simp, grind =]
theorem godmMatrix_apply_ne (A : Matrix V V ℝ) (α : V → ℝ) {i j : V} (hij : i ≠ j) :
    godmMatrix A α i j = -(1 - α i) * A i j := by
  rw [godmMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
    ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  ring

/-- Under `0 < α i ≤ 1` for all nodes `i`, `godmMatrix A α = Λ + (I - Λ)L` is strictly row
diagonally dominant. -/
theorem godmMatrix_isStrictlyRowDiagDominant (A : Matrix V V ℝ) {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) :
    (godmMatrix A α).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_real_iff]
  intro i
  have h1α : 0 ≤ 1 - α i := sub_nonneg.mpr (hα i).2
  have hoff : ∑ j ∈ Finset.univ.erase i, |godmMatrix A α i j| =
      (1 - α i) * ∑ j ∈ Finset.univ.erase i, |A i j| := by
    calc
      ∑ j ∈ Finset.univ.erase i, |godmMatrix A α i j|
          = ∑ j ∈ Finset.univ.erase i, |(1 - α i) * A i j| := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [godmMatrix_apply_ne A α (Finset.ne_of_mem_erase hj).symm, neg_mul, abs_neg]
      _ = ∑ j ∈ Finset.univ.erase i, (1 - α i) * |A i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg h1α]
      _ = (1 - α i) * ∑ j ∈ Finset.univ.erase i, |A i j| := (Finset.mul_sum _ _ _).symm
  have hsplit : (∑ k : V, |A i k|) - A i i =
      (|A i i| - A i i) + ∑ j ∈ Finset.univ.erase i, |A i j| := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |A i k|) (Finset.mem_univ i)]
    ring
  have hdiag_nonneg : 0 ≤ |A i i| - A i i := sub_nonneg.mpr (le_abs_self _)
  have hdiag_pos : 0 ≤ godmMatrix A α i i := by
    rw [godmMatrix_apply_self, hsplit]
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |A i j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [(hα i).1]
  rw [hoff, abs_of_nonneg hdiag_pos, godmMatrix_apply_self, hsplit]
  nlinarith [(hα i).1]

/-- Under `0 < α i ≤ 1` for all nodes `i`, `det (godmMatrix A α) ≠ 0`. -/
theorem godmMatrix_det_ne_zero (A : Matrix V V ℝ) {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) :
    (godmMatrix A α).det ≠ 0 :=
  strictlyRowDiagDominant_det_ne_zero (godmMatrix_isStrictlyRowDiagDominant A hα)

/-- Under `0 < α i ≤ 1` for all nodes `i`, `godmMatrix A α` is invertible (`IsUnit`). -/
theorem godmMatrix_isUnit (A : Matrix V V ℝ) {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) :
    IsUnit (godmMatrix A α) :=
  strictlyRowDiagDominant_isUnit (godmMatrix_isStrictlyRowDiagDominant A hα)

/-- Under `0 < α i ≤ 1` for all nodes `i`, `(godmMatrix A α).mulVec` is bijective. -/
theorem godmMatrix_mulVec_bijective (A : Matrix V V ℝ) {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) :
    Function.Bijective (godmMatrix A α).mulVec :=
  strictlyRowDiagDominant_mulVec_bijective (godmMatrix_isStrictlyRowDiagDominant A hα)

end GODMModel

section GODMCost

variable {V : Type*} [Fintype V]

/-- Consensus cost function `c(z_i)` at node `i` in a signed social trust network. -/
noncomputable def godmCost (A : Matrix V V ℝ) (α s : V → ℝ) (i : V) (z : V → ℝ) : ℝ :=
  α i * (z i - s i) ^ 2 +
    (1 - α i) * ∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) ^ 2

/-- Definitional unfolding of `godmCost`. -/
theorem godmCost_def (A : Matrix V V ℝ) (α s : V → ℝ) (i : V) (z : V → ℝ) :
    godmCost A α s i z =
      α i * (z i - s i) ^ 2 +
        (1 - α i) * ∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) ^ 2 := (rfl)

/-- Sum over all vertices in `godmCost` equals the sum restricted to out-neighbors `N⁺(i)`. -/
theorem godmCost_eq_filter_sum (A : Matrix V V ℝ) (α s : V → ℝ) (i : V)
    [DecidablePred fun j ↦ (trustDigraph A).Adj i j] (z : V → ℝ) :
    godmCost A α s i z =
      α i * (z i - s i) ^ 2 +
        (1 - α i) * ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j),
          |A i j| * (z i - Real.sign (A i j) * z j) ^ 2 := by
  rw [godmCost_def]
  congr 2
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, trustDigraph_adj, ne_eq, true_and,
    not_not] at hj
  simp [hj]

end GODMCost

section GODMEquilibrium

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma abs_mul_sign_eq (r : ℝ) : |r| * Real.sign r = r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [abs_of_neg h, Real.sign_of_neg h]; ring
  · simp
  · rw [abs_of_pos h, Real.sign_of_pos h]; ring

/-- Analytic GODM equilibrium opinion vector `z* = (Λ + (I - Λ)L)⁻¹ Λ s`. -/
noncomputable def godmEqOpinion (A : Matrix V V ℝ) (α s : V → ℝ) : V → ℝ :=
  (godmMatrix A α)⁻¹ *ᵥ (confidenceMatrix α *ᵥ s)

/-- Definitional unfolding of `godmEqOpinion`. -/
theorem godmEqOpinion_def (A : Matrix V V ℝ) (α s : V → ℝ) :
    godmEqOpinion A α s = (godmMatrix A α)⁻¹ *ᵥ (confidenceMatrix α *ᵥ s) := (rfl)

/-- Characterization `(\Lambda + (I - \Lambda)L) z* = \Lambda s`. -/
theorem godmMatrix_mulVec_godmEqOpinion {A : Matrix V V ℝ} {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) (s : V → ℝ) :
    godmMatrix A α *ᵥ godmEqOpinion A α s = confidenceMatrix α *ᵥ s := by
  rw [godmEqOpinion_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (godmMatrix_isUnit A hα)),
    Matrix.one_mulVec]

/-- Additivity of `godmEqOpinion` in the internal opinion vector `s`. -/
theorem godmEqOpinion_add (A : Matrix V V ℝ) (α s₁ s₂ : V → ℝ) :
    godmEqOpinion A α (s₁ + s₂) = godmEqOpinion A α s₁ + godmEqOpinion A α s₂ := by
  simp only [godmEqOpinion_def, Matrix.mulVec_add]

/-- Scalar homogeneity of `godmEqOpinion` in `s`. -/
theorem godmEqOpinion_smul (A : Matrix V V ℝ) (α : V → ℝ) (c : ℝ) (s : V → ℝ) :
    godmEqOpinion A α (c • s) = c • godmEqOpinion A α s := by
  simp only [godmEqOpinion_def, Matrix.mulVec_smul]

/-- Negation equivariance of `godmEqOpinion` in `s`. -/
theorem godmEqOpinion_neg (A : Matrix V V ℝ) (α s : V → ℝ) :
    godmEqOpinion A α (-s) = -godmEqOpinion A α s := by
  simp only [godmEqOpinion_def, Matrix.mulVec_neg]

private lemma godmMatrix_mulVec_apply_eq (A : Matrix V V ℝ) (α s z : V → ℝ) (i : V) :
    (godmMatrix A α *ᵥ z - confidenceMatrix α *ᵥ s) i =
      α i * (z i - s i) +
        (1 - α i) * ∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) := by
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
  have hsum_z : ∑ j : V, godmMatrix A α i j * z j =
      godmMatrix A α i i * z i + ∑ j ∈ Finset.univ.erase i, godmMatrix A α i j * z j :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ godmMatrix A α i j * z j)
      (Finset.mem_univ i)).symm
  have hoff_z : ∑ j ∈ Finset.univ.erase i, godmMatrix A α i j * z j =
      -(1 - α i) * ∑ j ∈ Finset.univ.erase i, A i j * z j := by
    calc
      ∑ j ∈ Finset.univ.erase i, godmMatrix A α i j * z j
          = ∑ j ∈ Finset.univ.erase i, -(1 - α i) * (A i j * z j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [godmMatrix_apply_ne A α (Finset.ne_of_mem_erase hj).symm, mul_assoc]
      _ = -(1 - α i) * ∑ j ∈ Finset.univ.erase i, A i j * z j := (Finset.mul_sum _ _ _).symm
  have hdiag_s : ∑ j : V, confidenceMatrix α i j * s j = α i * s i := by
    simp [confidenceMatrix_apply]
  have hsplit_abs : ∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) =
      (∑ j : V, |A i j|) * z i - ∑ j : V, A i j * z j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc, abs_mul_sign_eq]
  have hsplit_A : ∑ j : V, A i j * z j =
      A i i * z i + ∑ j ∈ Finset.univ.erase i, A i j * z j :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ A i j * z j) (Finset.mem_univ i)).symm
  rw [hsum_z, hoff_z, godmMatrix_apply_self, hdiag_s, hsplit_abs, hsplit_A]
  ring

private lemma godmCost_update_sub_of_isLoopless {A : Matrix V V ℝ}
    (hloop : (trustDigraph A).IsLoopless) (α s : V → ℝ) (i : V) (z : V → ℝ) (y : ℝ) :
    godmCost A α s i (Function.update z i y) - godmCost A α s i z =
      (α i + (1 - α i) * ∑ j : V, |A i j|) * (y - z i) ^ 2 +
        2 * (godmMatrix A α *ᵥ z - confidenceMatrix α *ᵥ s) i * (y - z i) := by
  have hAii : A i i = 0 := (isLoopless_trustDigraph_iff A).mp hloop i
  rw [godmCost_def, godmCost_def, godmMatrix_mulVec_apply_eq]
  have hsum_upd : ∑ j : V, |A i j| *
      (Function.update z i y i - Real.sign (A i j) * Function.update z i y j) ^ 2 =
      ∑ j : V, |A i j| * (y - Real.sign (A i j) * z j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [hAii]
    · rw [Function.update_self, Function.update_of_ne hji]
  rw [hsum_upd]
  have hterm : ∀ j : V, (y - Real.sign (A i j) * z j) ^ 2 - (z i - Real.sign (A i j) * z j) ^ 2 =
      (y - z i) ^ 2 + 2 * (z i - Real.sign (A i j) * z j) * (y - z i) := fun j ↦ by ring
  have hsum_diff : (∑ j : V, |A i j| * (y - Real.sign (A i j) * z j) ^ 2) -
      (∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) ^ 2) =
      (∑ j : V, |A i j|) * (y - z i) ^ 2 +
        2 * (∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j)) * (y - z i) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hmul2 : ∑ x : V, |A i x| * (2 * (z i - Real.sign (A i x) * z x) * (y - z i)) =
        2 * (∑ x : V, |A i x| * (z i - Real.sign (A i x) * z x)) * (y - z i) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul2]
  have hquad : (y - s i) ^ 2 - (z i - s i) ^ 2 = (y - z i) ^ 2 + 2 * (z i - s i) * (y - z i) := by
    ring
  calc
    α i * (Function.update z i y i - s i) ^ 2 +
        (1 - α i) * ∑ j : V, |A i j| * (y - Real.sign (A i j) * z j) ^ 2 -
        (α i * (z i - s i) ^ 2 +
          (1 - α i) * ∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) ^ 2)
        = α i * ((y - s i) ^ 2 - (z i - s i) ^ 2) +
            (1 - α i) * ((∑ j : V, |A i j| * (y - Real.sign (A i j) * z j) ^ 2) -
              (∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) ^ 2)) := by
          rw [Function.update_self]; ring
    _ = _ := by rw [hquad, hsum_diff]; ring

/-- Characterization of Nash equilibria of the GODM consensus game as `z = godmEqOpinion A α s`.
-/
theorem isNashEquilibrium_iff_eq_godmEqOpinion {A : Matrix V V ℝ}
    (hloop : (trustDigraph A).IsLoopless) {α : V → ℝ} (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    (s z : V → ℝ) :
    GameTheory.IsNashEquilibrium (fun i w ↦ -godmCost A α s i w) z ↔
      z = godmEqOpinion A α s := by
  rw [GameTheory.isNashEquilibrium_iff]
  constructor
  · intro hne
    have hmul : godmMatrix A α *ᵥ z = confidenceMatrix α *ᵥ s := by
      ext i
      rw [← sub_eq_zero]
      set g : ℝ := (godmMatrix A α *ᵥ z - confidenceMatrix α *ᵥ s) i
      set d : ℝ := α i + (1 - α i) * ∑ j : V, |A i j|
      have hd : 0 < d := by
        have h1α : 0 ≤ 1 - α i := sub_nonneg.mpr (hα i).2
        have hsum_nn : 0 ≤ ∑ j : V, |A i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith [(hα i).1]
      have hquad : ∀ t : ℝ, 0 ≤ d * t ^ 2 + 2 * g * t := fun t ↦ by
        have hle := hne i (z i + t)
        have hsub : 0 ≤ godmCost A α s i (Function.update z i (z i + t)) - godmCost A α s i z :=
          sub_nonneg.mpr (neg_le_neg_iff.mp hle)
        rw [godmCost_update_sub_of_isLoopless hloop α s i z (z i + t)] at hsub
        simpa only [add_sub_cancel_left, d, g] using hsub
      by_contra hg
      have hneg := hquad (-g / d)
      have hsimp : d * (-g / d) ^ 2 + 2 * g * (-g / d) = -(g ^ 2 / d) := by
        field_simp [hd.ne']; ring
      rw [hsimp] at hneg
      have hpos : 0 < g ^ 2 / d := div_pos (sq_pos_of_ne_zero hg) hd
      linarith
    exact (godmMatrix_mulVec_bijective A hα).1
      (hmul.trans (godmMatrix_mulVec_godmEqOpinion hα s).symm)
  · rintro rfl i y
    have hdiff := godmCost_update_sub_of_isLoopless hloop α s i (godmEqOpinion A α s) y
    have hm := congr_fun (godmMatrix_mulVec_godmEqOpinion (A := A) hα s) i
    have hd : 0 ≤ α i + (1 - α i) * ∑ j : V, |A i j| := by
      have h1α : 0 ≤ 1 - α i := sub_nonneg.mpr (hα i).2
      have hsum_nn : 0 ≤ ∑ j : V, |A i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [(hα i).1]
    have hnonneg : 0 ≤ godmCost A α s i (Function.update (godmEqOpinion A α s) i y) -
        godmCost A α s i (godmEqOpinion A α s) := by
      rw [hdiff, Pi.sub_apply, hm, sub_self, mul_zero, zero_mul, add_zero]
      exact mul_nonneg hd (sq_nonneg _)
    linarith

/-- On a loopless social trust network with `0 < α i ≤ 1`, `godmEqOpinion A α s` is the unique
Nash equilibrium of the GODM consensus game. -/
theorem existsUnique_isNashEquilibrium_godmCost {A : Matrix V V ℝ}
    (hloop : (trustDigraph A).IsLoopless) {α : V → ℝ} (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    (s : V → ℝ) :
    ∃! z : V → ℝ, GameTheory.IsNashEquilibrium (fun i w ↦ -godmCost A α s i w) z := by
  refine ⟨godmEqOpinion A α s,
    (isNashEquilibrium_iff_eq_godmEqOpinion hloop hα s _).mpr rfl, fun z hz ↦ ?_⟩
  exact (isNashEquilibrium_iff_eq_godmEqOpinion hloop hα s z).mp hz

/-- Coordinatewise fixed-point fraction satisfied by `godmEqOpinion A α s` (summed over all nodes;
terms outside `N⁺(i)` vanish). -/
theorem godmEqOpinion_eq_frac {A : Matrix V V ℝ} {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) (s : V → ℝ) (i : V) :
    godmEqOpinion A α s i =
      (α i * s i + (1 - α i) * ∑ j : V, A i j * godmEqOpinion A α s j) /
      (α i + (1 - α i) * ∑ j : V, |A i j|) := by
  set z := godmEqOpinion A α s
  have hm_eq : (godmMatrix A α *ᵥ z - confidenceMatrix α *ᵥ s) i = 0 := by
    rw [Pi.sub_apply, sub_eq_zero]
    exact congr_fun (godmMatrix_mulVec_godmEqOpinion (A := A) hα s) i
  rw [godmMatrix_mulVec_apply_eq] at hm_eq
  have hrewrite : α i * (z i - s i) +
      (1 - α i) * ∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) =
      (α i + (1 - α i) * ∑ j : V, |A i j|) * z i -
        (α i * s i + (1 - α i) * ∑ j : V, A i j * z j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc, abs_mul_sign_eq]
    ring
  rw [hrewrite, sub_eq_zero] at hm_eq
  have hden : 0 < α i + (1 - α i) * ∑ j : V, |A i j| := by
    have h1α : 0 ≤ 1 - α i := sub_nonneg.mpr (hα i).2
    have hsum_nn : 0 ≤ ∑ j : V, |A i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [(hα i).1]
  exact eq_div_of_mul_eq hden.ne' (by linarith [hm_eq])

/-- Out-neighborhood filtered coordinatewise fixed-point equation for `godmEqOpinion A α s`. -/
theorem godmEqOpinion_eq_frac_filter {A : Matrix V V ℝ} {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) (s : V → ℝ) (i : V)
    [DecidablePred fun j ↦ (trustDigraph A).Adj i j] :
    godmEqOpinion A α s i =
      (α i * s i + (1 - α i) * ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j),
        A i j * godmEqOpinion A α s j) /
      (α i + (1 - α i) * ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j),
        |A i j|) := by
  have hsum_adj : ∀ f : V → ℝ, (∀ j, A i j = 0 → f j = 0) →
      ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j), f j = ∑ j : V, f j := by
    intro f hf
    exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, trustDigraph_adj, ne_eq, true_and,
        not_not] at hj
      exact hf j hj
  rw [hsum_adj (fun j ↦ A i j * godmEqOpinion A α s j) (fun j hj ↦ by simp [hj]),
    hsum_adj (fun j ↦ |A i j|) (fun j hj ↦ by simp [hj])]
  exact godmEqOpinion_eq_frac hα s i

/-- Box invariance: when internal opinions lie in `[-1, 1]`, the GODM equilibrium opinion
vector also lies in `[-1, 1]`. -/
theorem godmEqOpinion_mem_Icc {A : Matrix V V ℝ} {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) {s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) (i : V) :
    godmEqOpinion A α s i ∈ Set.Icc (-1 : ℝ) 1 := by
  set z := godmEqOpinion A α s
  suffices h : |z i| ≤ 1 from abs_le.mp h
  by_contra hgt
  push Not at hgt
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨k, _, hk_max⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ |z j|)
  have hk_ge : ∀ j : V, |z j| ≤ |z k| := fun j ↦ by
    rw [← hk_max]; exact Finset.le_sup' (fun j ↦ |z j|) (Finset.mem_univ j)
  have hk1 : 1 < |z k| := lt_of_lt_of_le hgt (hk_ge i)
  have hm_eq : (godmMatrix A α *ᵥ z - confidenceMatrix α *ᵥ s) k = 0 := by
    rw [Pi.sub_apply, sub_eq_zero]
    exact congr_fun (godmMatrix_mulVec_godmEqOpinion (A := A) hα s) k
  rw [godmMatrix_mulVec_apply_eq] at hm_eq
  have hrewrite : α k * (z k - s k) +
      (1 - α k) * ∑ j : V, |A k j| * (z k - Real.sign (A k j) * z j) =
      (α k + (1 - α k) * ∑ j : V, |A k j|) * z k -
        (α k * s k + (1 - α k) * ∑ j : V, A k j * z j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc, abs_mul_sign_eq]
    ring
  rw [hrewrite, sub_eq_zero] at hm_eq
  have h1α : 0 ≤ 1 - α k := sub_nonneg.mpr (hα k).2
  have hsum_nn : 0 ≤ ∑ j : V, |A k j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hden_nn : 0 ≤ α k + (1 - α k) * ∑ j : V, |A k j| := by nlinarith [(hα k).1]
  have hlhs : |α k * s k + (1 - α k) * ∑ j : V, A k j * z j| ≤
      α k * 1 + (1 - α k) * (∑ j : V, |A k j|) * |z k| := by
    calc
      |α k * s k + (1 - α k) * ∑ j : V, A k j * z j|
          ≤ |α k * s k| + |(1 - α k) * ∑ j : V, A k j * z j| := abs_add_le _ _
      _ = α k * |s k| + (1 - α k) * |∑ j : V, A k j * z j| := by
          rw [abs_mul, abs_of_pos (hα k).1, abs_mul, abs_of_nonneg h1α]
      _ ≤ α k * 1 + (1 - α k) * ∑ j : V, |A k j * z j| :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr (hs k)) (hα k).1.le)
            (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h1α)
      _ = α k * 1 + (1 - α k) * ∑ j : V, |A k j| * |z j| := by simp_rw [abs_mul]
      _ ≤ α k * 1 + (1 - α k) * ∑ j : V, |A k j| * |z k| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hk_ge j) (abs_nonneg _)) h1α)
      _ = α k * 1 + (1 - α k) * (∑ j : V, |A k j|) * |z k| := by
          rw [← Finset.sum_mul]; ring
  have hrhs : |α k * s k + (1 - α k) * ∑ j : V, A k j * z j| =
      (α k + (1 - α k) * ∑ j : V, |A k j|) * |z k| := by
    rw [← hm_eq, abs_mul, abs_of_nonneg hden_nn]
  nlinarith [(hα k).1]

/-- Constrained Nash equilibrium equivalence on `[-1, 1]^V` when `s i ∈ [-1, 1]`. -/
theorem isNashEquilibriumOn_iff_eq_godmEqOpinion {A : Matrix V V ℝ}
    (hloop : (trustDigraph A).IsLoopless) {α : V → ℝ} (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    {s : V → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) (z : V → ℝ) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ Set.Icc (-1 : ℝ) 1)
      (fun i w ↦ -godmCost A α s i w) z ↔ z = godmEqOpinion A α s := by
  constructor
  · intro hne
    have hmul : godmMatrix A α *ᵥ z = confidenceMatrix α *ᵥ s := by
      ext i
      rw [← sub_eq_zero]
      set g : ℝ := (godmMatrix A α *ᵥ z - confidenceMatrix α *ᵥ s) i
      set d : ℝ := α i + (1 - α i) * ∑ j : V, |A i j|
      have hd : 0 < d := by
        have h1α : 0 ≤ 1 - α i := sub_nonneg.mpr (hα i).2
        have hsum_nn : 0 ≤ ∑ j : V, |A i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith [(hα i).1]
      have hquad : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ d * (y - z i) ^ 2 + 2 * g * (y - z i) := by
        intro y hy
        have hle := hne.le (i := i) hy
        have hsub : 0 ≤ godmCost A α s i (Function.update z i y) - godmCost A α s i z :=
          sub_nonneg.mpr (neg_le_neg_iff.mp hle)
        rw [godmCost_update_sub_of_isLoopless hloop α s i z y] at hsub
        simpa only [d, g] using hsub
      have hzi_mem : z i ∈ Set.Icc (-1 : ℝ) 1 := hne.mem i
      have hle_y : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g * (y - z i) := by
        intro y hy
        by_contra hlt
        push Not at hlt
        set η : ℝ := g * (y - z i)
        set t : ℝ := min 1 (-η / (d * (y - z i) ^ 2 + 1))
        have hden : 0 < d * (y - z i) ^ 2 + 1 := by positivity
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hden)
        have ht_le : t ≤ 1 := min_le_left _ _
        set y' : ℝ := (1 - t) * z i + t * y
        have hy'_mem : y' ∈ Set.Icc (-1 : ℝ) 1 := by
          refine ⟨by nlinarith [hzi_mem.1, hy.1], by nlinarith [hzi_mem.2, hy.2]⟩
        have hdiff' : y' - z i = t * (y - z i) := by dsimp [y']; ring
        have hq := hquad y' hy'_mem
        rw [hdiff'] at hq
        have ht_bound : t * (d * (y - z i) ^ 2 + 1) ≤ -η :=
          (le_div_iff₀ hden).mp (min_le_right _ _)
        have hq' : 0 ≤ t * (d * t * (y - z i) ^ 2 + 2 * η) := by
          calc
            0 ≤ d * (t * (y - z i)) ^ 2 + 2 * g * (t * (y - z i)) := hq
            _ = t * (d * t * (y - z i) ^ 2 + 2 * η) := by dsimp [η]; ring
        have hlin : d * t * (y - z i) ^ 2 + 2 * η < 0 := by
          have hstep : d * t * (y - z i) ^ 2 ≤ -η := by
            have hnn : 0 ≤ t := ht_pos.le
            nlinarith [sq_nonneg (y - z i)]
          linarith
        nlinarith
      have hideal : g * (z i - s i) ≤ 0 := by
        have h_s := hle_y (s i) (hs i)
        linarith
      have hother : ∀ j : V, g * (z i - Real.sign (A i j) * z j) ≤ 0 := by
        intro j
        have hmem : Real.sign (A i j) * z j ∈ Set.Icc (-1 : ℝ) 1 := by
          have hsgn : |Real.sign (A i j)| ≤ 1 := by
            rcases Real.sign_apply_eq (A i j) with h | h | h <;> rw [h] <;> norm_num
          have hzj : |z j| ≤ 1 := abs_le.mpr (hne.mem j)
          exact abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg (z j)])
        linarith [hle_y (Real.sign (A i j) * z j) hmem]
      have hsq_le : g ^ 2 ≤ 0 := by
        have hnonpos_sum : (1 - α i) * ∑ j : V, |A i j| *
            (g * (z i - Real.sign (A i j) * z j)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hα i).2)
            (Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hother j))
        have hαnonpos : α i * (g * (z i - s i)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hα i).1.le hideal
        have hg_def : g = α i * (z i - s i) +
            (1 - α i) * ∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j) :=
          godmMatrix_mulVec_apply_eq A α s z i
        have hterm2 : g * ∑ j : V, (1 - α i) * (|A i j| * (z i - Real.sign (A i j) * z j)) =
            (1 - α i) * ∑ j : V, |A i j| * (g * (z i - Real.sign (A i j) * z j)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hgg : g * g = α i * (g * (z i - s i)) +
            (1 - α i) * ∑ j : V, |A i j| * (g * (z i - Real.sign (A i j) * z j)) := by
          calc
            g * g = g * (α i * (z i - s i) +
                (1 - α i) * ∑ j : V, |A i j| * (z i - Real.sign (A i j) * z j)) := by
                  nth_rw 2 [hg_def]
            _ = α i * (g * (z i - s i)) +
                g * ∑ j : V, (1 - α i) * (|A i j| * (z i - Real.sign (A i j) * z j)) := by
                  rw [mul_add, Finset.mul_sum]
                  congr 1
                  ring
            _ = α i * (g * (z i - s i)) +
                (1 - α i) * ∑ j : V, |A i j| * (g * (z i - Real.sign (A i j) * z j)) := by
                  rw [hterm2]
        rw [sq, hgg]
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg g))
    exact (godmMatrix_mulVec_bijective A hα).1
      (hmul.trans (godmMatrix_mulVec_godmEqOpinion hα s).symm)
  · rintro rfl
    refine ⟨godmEqOpinion_mem_Icc hα hs, fun i y _ ↦ ?_⟩
    have hunc := (isNashEquilibrium_iff_eq_godmEqOpinion hloop hα s _).mpr rfl
    exact (GameTheory.isNashEquilibrium_iff.mp hunc) i y

/-- Friedkin–Johnsen specialization: when `α_i = 1 / 2` and `A_{ij} ≥ 0` for all `i, j`, the
GODM equilibrium satisfies `z*_i = (s_i + ∑_{j ∈ N⁺(i)} A_{ij} z*_j) / (1 + ∑_{j ∈ N⁺(i)} A_{ij})`.
-/
theorem godmEqOpinion_friedkinJohnsen {A : Matrix V V ℝ}
    (hnonneg : ∀ i j, 0 ≤ A i j) (s : V → ℝ) (i : V)
    [DecidablePred fun j ↦ (trustDigraph A).Adj i j] :
    godmEqOpinion A (fun _ ↦ 1 / 2) s i =
      (s i + ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j),
        A i j * godmEqOpinion A (fun _ ↦ 1 / 2) s j) /
      (1 + ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j), A i j) := by
  have hα : ∀ k : V, (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hfrac := godmEqOpinion_eq_frac_filter (A := A) hα s i
  have habs : ∀ j : V, |A i j| = A i j := fun j ↦ abs_of_nonneg (hnonneg i j)
  simp_rw [habs] at hfrac
  set D : ℝ := ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j), A i j
  set N : ℝ := ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j),
    A i j * godmEqOpinion A (fun _ ↦ 1 / 2) s j
  have hden : 0 < 1 + D := by
    have hsum_nn : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ hnonneg i j
    linarith
  have hden2 : (1 / 2 : ℝ) + (1 - 1 / 2) * D = (1 + D) / 2 := by ring
  rw [hfrac, hden2]
  field_simp [hden.ne']
  ring

/-- Signed OMSTN specialization at `α_i = 1 / 2`: for an arbitrary signed weight matrix `A`, the
GODM equilibrium satisfies
`z*_i = (s_i + ∑_{j ∈ N⁺(i)} A_{ij} z*_j) / (1 + ∑_{j ∈ N⁺(i)} |A_{ij}|)`. -/
theorem godmEqOpinion_half_eq_frac_filter (A : Matrix V V ℝ) (s : V → ℝ) (i : V)
    [DecidablePred fun j ↦ (trustDigraph A).Adj i j] :
    godmEqOpinion A (fun _ ↦ 1 / 2) s i =
      (s i + ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j),
        A i j * godmEqOpinion A (fun _ ↦ 1 / 2) s j) /
      (1 + ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j), |A i j|) := by
  have hα : ∀ k : V, (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hfrac := godmEqOpinion_eq_frac_filter (A := A) hα s i
  set D : ℝ := ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj i j), |A i j|
  have hden : 0 < 1 + D := by
    have hsum_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hden2 : (1 / 2 : ℝ) + (1 - 1 / 2) * D = (1 + D) / 2 := by ring
  rw [hfrac, hden2]
  field_simp [hden.ne']
  ring

/-- Signed OMSTN closed form at `α_i = 1 / 2`: for an arbitrary signed weight matrix `A`,
`godmEqOpinion A (fun _ ↦ 1 / 2) s = (1 + signedLaplacian A)⁻¹ *ᵥ s`. -/
theorem godmEqOpinion_half_eq_one_add_signedLaplacian_inv (A : Matrix V V ℝ) (s : V → ℝ) :
    godmEqOpinion A (fun _ ↦ 1 / 2) s = (1 + signedLaplacian A)⁻¹ *ᵥ s := by
  have hα : ∀ k : V, (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hconf : confidenceMatrix (fun _ : V ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    simp [Matrix.one_apply]
  have hmat : godmMatrix A (fun _ ↦ 1 / 2) = (1 / 2 : ℝ) • (1 + signedLaplacian A) := by
    ext i j
    simp only [godmMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      signedLaplacian_apply, smul_eq_mul]
    split_ifs <;> ring
  have hdet_ne : (1 + signedLaplacian A).det ≠ 0 := by
    have hdet_godm : (godmMatrix A (fun _ ↦ 1 / 2)).det ≠ 0 := godmMatrix_det_ne_zero A hα
    rw [hmat, Matrix.det_smul] at hdet_godm
    exact right_ne_zero_of_mul hdet_godm
  have hdet : IsUnit (1 + signedLaplacian A).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hmul : (1 + signedLaplacian A) *ᵥ godmEqOpinion A (fun _ ↦ 1 / 2) s = s := by
    have hsys := godmMatrix_mulVec_godmEqOpinion (A := A) hα s
    rw [hmat, hconf, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsys
    have hmul2 := congr_arg ((2 : ℝ) • ·) hsys
    simpa [smul_smul] using hmul2
  calc
    godmEqOpinion A (fun _ ↦ 1 / 2) s
        = (1 + signedLaplacian A)⁻¹ *ᵥ ((1 + signedLaplacian A) *ᵥ
            godmEqOpinion A (fun _ ↦ 1 / 2) s) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (1 + signedLaplacian A)⁻¹ *ᵥ s := by rw [hmul]

end GODMEquilibrium

/-! ### PageRank, Mean Evaluation, ReLU Confidence, Overall Opinion, and Feasibility -/

section PageRankSection

variable {V : Type*} [Fintype V]

/-- Row-normalized out-transition matrix `P` of a digraph `G`, where `P u v = (outDegree u)⁻¹` on
outgoing arcs and `0` otherwise. -/
noncomputable def outTransitionMatrix (G : Digraph V) : Matrix V V ℝ := by
  classical exact Matrix.of fun u v ↦ if G.Adj u v then (G.outDegree u : ℝ)⁻¹ else 0

/-- Evaluation of `outTransitionMatrix G` on an outgoing arc `(u, v)`. -/
@[simp, grind =]
theorem outTransitionMatrix_apply_of_adj {G : Digraph V} {u v : V} (huv : G.Adj u v) :
    outTransitionMatrix G u v = (G.outDegree u : ℝ)⁻¹ := by
  classical
  change (if G.Adj u v then (G.outDegree u : ℝ)⁻¹ else 0) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd huv h

/-- Evaluation of `outTransitionMatrix G` on a non-arc `(u, v)`. -/
@[simp, grind =]
theorem outTransitionMatrix_apply_of_not_adj {G : Digraph V} {u v : V} (huv : ¬ G.Adj u v) :
    outTransitionMatrix G u v = 0 := by
  classical
  change (if G.Adj u v then (G.outDegree u : ℝ)⁻¹ else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ absurd h huv

/-- Every entry of `outTransitionMatrix G` is nonnegative. -/
theorem outTransitionMatrix_nonneg (G : Digraph V) (u v : V) :
    0 ≤ outTransitionMatrix G u v := by
  by_cases huv : G.Adj u v
  · rw [outTransitionMatrix_apply_of_adj huv]; positivity
  · rw [outTransitionMatrix_apply_of_not_adj huv]

/-- Every row sum of `outTransitionMatrix G` is at most `1`. -/
theorem sum_outTransitionMatrix_le_one (G : Digraph V) (u : V) :
    ∑ v : V, outTransitionMatrix G u v ≤ 1 := by
  classical
  have hrow : ∑ v : V, outTransitionMatrix G u v =
      ∑ v ∈ Finset.univ.filter (G.Adj u), (G.outDegree u : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp [huv]
    · simp [huv]
  rw [hrow, Finset.sum_const, nsmul_eq_mul, ← G.outDegree_eq_card_filter u]
  rcases Nat.eq_zero_or_pos (G.outDegree u) with h0 | hpos
  · simp [h0]
  · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]

variable [DecidableEq V]

/-- Linear system matrix `I - d • Pᵀ` for PageRank with damping factor `d`. -/
noncomputable def pageRankSystemMatrix (G : Digraph V) (d : ℝ) : Matrix V V ℝ :=
  1 - d • (outTransitionMatrix G)ᵀ

/-- Definitional unfolding of `pageRankSystemMatrix`. -/
theorem pageRankSystemMatrix_def (G : Digraph V) (d : ℝ) :
    pageRankSystemMatrix G d = 1 - d • (outTransitionMatrix G)ᵀ := (rfl)

/-- When `0 ≤ d < 1`, `I - d • Pᵀ` is strictly column diagonally dominant. -/
theorem pageRankSystemMatrix_isStrictlyColDiagDominant (G : Digraph V) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) :
    (pageRankSystemMatrix G d).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]
  intro u
  have hnn : ∀ v : V, 0 ≤ d * outTransitionMatrix G u v := fun v ↦
    mul_nonneg hd0 (outTransitionMatrix_nonneg G u v)
  have hoff : (pageRankSystemMatrix G d).offDiagColSum u =
      d * (∑ v : V, outTransitionMatrix G u v) - d * outTransitionMatrix G u u := by
    rw [Matrix.offDiagColSum_def]
    have hterm : ∑ v ∈ Finset.univ.erase u, ‖pageRankSystemMatrix G d v u‖ =
        ∑ v ∈ Finset.univ.erase u, d * outTransitionMatrix G u v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvu : v ≠ u := Finset.ne_of_mem_erase hv
      rw [pageRankSystemMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne hvu, Matrix.smul_apply,
        Matrix.transpose_apply, smul_eq_mul, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (hnn v)]
    rw [hterm, ← Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun v ↦ outTransitionMatrix G u v) (Finset.mem_univ u)]
    ring
  have hdiag : 1 - d * outTransitionMatrix G u u ≤ ‖pageRankSystemMatrix G d u u‖ := by
    rw [pageRankSystemMatrix_def, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, Real.norm_eq_abs]
    exact le_abs_self _
  have hsum_le : d * ∑ v : V, outTransitionMatrix G u v < 1 := by
    calc
      d * ∑ v : V, outTransitionMatrix G u v ≤ d * 1 :=
        mul_le_mul_of_nonneg_left (sum_outTransitionMatrix_le_one G u) hd0
      _ = d := mul_one d
      _ < 1 := hd1
  linarith

/-- When `0 ≤ d < 1`, `I - d • Pᵀ` is invertible (`IsUnit`). -/
theorem pageRankSystemMatrix_isUnit (G : Digraph V) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    IsUnit (pageRankSystemMatrix G d) :=
  (pageRankSystemMatrix_isStrictlyColDiagDominant G hd0 hd1).isUnit

/-- Unnormalized PageRank vector `(I - d • Pᵀ)⁻¹ *ᵥ const c0`. -/
noncomputable def rawPageRank (G : Digraph V) (d c0 : ℝ) : V → ℝ :=
  (pageRankSystemMatrix G d)⁻¹ *ᵥ fun _ ↦ c0

/-- Definitional unfolding of `rawPageRank`. -/
theorem rawPageRank_def (G : Digraph V) (d c0 : ℝ) :
    rawPageRank G d c0 = (pageRankSystemMatrix G d)⁻¹ *ᵥ fun _ ↦ c0 := (rfl)

/-- Fixed-point equation `r(i) = c0 + d * ∑_{u ∈ N⁻(i)} r(u) / outDegree(u)`. -/
theorem rawPageRank_fixedPoint (G : Digraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (c0 : ℝ) (i : V) :
    rawPageRank G d c0 i =
      c0 + d * ∑ u ∈ Finset.univ.filter (fun u ↦ G.Adj u i),
        rawPageRank G d c0 u / (G.outDegree u : ℝ) := by
  have hdet : IsUnit (pageRankSystemMatrix G d).det :=
    (isUnit_iff_isUnit_det _).mp (pageRankSystemMatrix_isUnit G hd0 hd1)
  have hsys : pageRankSystemMatrix G d *ᵥ rawPageRank G d c0 = fun _ ↦ c0 := by
    rw [rawPageRank_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hi := congr_fun hsys i
  rw [pageRankSystemMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_transpose] at hi
  have hvec : (rawPageRank G d c0 ᵥ* outTransitionMatrix G) i =
      ∑ u ∈ Finset.univ.filter (fun u ↦ G.Adj u i),
        rawPageRank G d c0 u / (G.outDegree u : ℝ) := by
    rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
    have hzero : ∀ u ∈ Finset.univ, u ∉ Finset.univ.filter (fun u ↦ G.Adj u i) →
        (rawPageRank G d c0 u • outTransitionMatrix G u) i = 0 := fun u _ hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp [outTransitionMatrix_apply_of_not_adj hu]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hadj : G.Adj u i := (Finset.mem_filter.mp hu).2
    rw [Pi.smul_apply, outTransitionMatrix_apply_of_adj hadj, smul_eq_mul, div_eq_mul_inv]
  rw [hvec] at hi
  linarith

/-- Positivity lower bound `c0 ≤ rawPageRank G d c0 i` for `0 ≤ d < 1` and `0 ≤ c0`. -/
theorem le_rawPageRank (G : Digraph V) {d c0 : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hc0 : 0 ≤ c0)
    (i : V) : c0 ≤ rawPageRank G d c0 i := by
  classical
  set r := rawPageRank G d c0
  set S : Finset V := Finset.univ.filter (fun j ↦ r j < 0)
  have hr_eq : ∀ j : V, r j - d * ∑ u : V, outTransitionMatrix G u j * r u = c0 := by
    intro j
    have hdet : IsUnit (pageRankSystemMatrix G d).det :=
      (isUnit_iff_isUnit_det _).mp (pageRankSystemMatrix_isUnit G hd0 hd1)
    have hsys : pageRankSystemMatrix G d *ᵥ r = fun _ ↦ c0 := by
      dsimp only [r]
      rw [rawPageRank_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hj := congr_fun hsys j
    simpa [pageRankSystemMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, mul_comm] using hj
  have hnonneg : ∀ j : V, 0 ≤ r j := by
    have hsum_S : ∑ j ∈ S, r j =
        ∑ _j ∈ S, c0 + d * ∑ u : V, (∑ j ∈ S, outTransitionMatrix G u j) * r u := by
      calc
        ∑ j ∈ S, r j = ∑ j ∈ S, (c0 + d * ∑ u : V, outTransitionMatrix G u j * r u) :=
          Finset.sum_congr rfl fun j _ ↦ by linarith [hr_eq j]
        _ = ∑ _j ∈ S, c0 + d * ∑ j ∈ S, ∑ u : V, outTransitionMatrix G u j * r u := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = ∑ _j ∈ S, c0 + d * ∑ u : V, (∑ j ∈ S, outTransitionMatrix G u j) * r u := by
          rw [Finset.sum_comm]
          congr 2
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
    have hc0_sum : 0 ≤ ∑ _j ∈ S, c0 := Finset.sum_nonneg fun _ _ ↦ hc0
    have hcut_ge : ∑ u ∈ S, r u ≤ ∑ u : V, (∑ j ∈ S, outTransitionMatrix G u j) * r u := by
      have hsplit : ∑ u : V, (∑ j ∈ S, outTransitionMatrix G u j) * r u =
          ∑ u ∈ Finset.univ \ S, (∑ j ∈ S, outTransitionMatrix G u j) * r u +
            ∑ u ∈ S, (∑ j ∈ S, outTransitionMatrix G u j) * r u :=
        (Finset.sum_sdiff (Finset.subset_univ S)).symm
      rw [hsplit]
      have hpos_out : 0 ≤ ∑ u ∈ Finset.univ \ S, (∑ j ∈ S, outTransitionMatrix G u j) * r u := by
        refine Finset.sum_nonneg fun u hu ↦ mul_nonneg ?_ ?_
        · exact Finset.sum_nonneg fun j _ ↦ outTransitionMatrix_nonneg G u j
        · have hnotS : u ∉ S := (Finset.mem_sdiff.mp hu).2
          have hnotlt : ¬ r u < 0 := fun hlt ↦
            hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
          exact not_lt.mp hnotlt
      have hle_in : ∑ u ∈ S, r u ≤ ∑ u ∈ S, (∑ j ∈ S, outTransitionMatrix G u j) * r u := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hru : r u < 0 := (Finset.mem_filter.mp hu).2
        have hrow_le : ∑ j ∈ S, outTransitionMatrix G u j ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun j _ _ ↦ outTransitionMatrix_nonneg G u j).trans
            (sum_outTransitionMatrix_le_one G u)
        nlinarith
      linarith
    have hcomb : (1 - d) * ∑ j ∈ S, r j ≥ 0 := by nlinarith
    have hS_nn : 0 ≤ ∑ j ∈ S, r j := nonneg_of_mul_nonneg_right hcomb (sub_pos.mpr hd1)
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hj₀_neg : r j₀ < 0 := (Finset.mem_filter.mp hj₀).2
      have hrest_le : ∑ j ∈ S.erase j₀, r j ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.le
      have hsum_split : ∑ j ∈ S, r j = r j₀ + ∑ j ∈ S.erase j₀, r j :=
        (Finset.add_sum_erase S r hj₀).symm
      linarith
    intro j
    by_contra hj_lt
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hj_lt⟩
    rw [hS_empty] at hj_mem
    exact Finset.notMem_empty j hj_mem
  have hr_sum_nn : 0 ≤ ∑ u : V, outTransitionMatrix G u i * r u :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (outTransitionMatrix_nonneg G u i) (hnonneg u)
  have hdm : 0 ≤ d * ∑ u : V, outTransitionMatrix G u i * r u := mul_nonneg hd0 hr_sum_nn
  linarith [hr_eq i]

/-- Positive scalar equivariance of `rawPageRank` in the teleportation constant `c0`. -/
theorem rawPageRank_smul (G : Digraph V) (d k c0 : ℝ) :
    rawPageRank G d (k * c0) = k • rawPageRank G d c0 := by
  have hvec : (fun _ : V ↦ k * c0) = k • (fun _ : V ↦ c0) := by ext; simp [smul_eq_mul]
  rw [rawPageRank_def, hvec, Matrix.mulVec_smul, rawPageRank_def]

/-- Max-normalized PageRank vector with teleportation weight `(1 + d) / |V|`. -/
noncomputable def normPageRank [Nonempty V] (G : Digraph V) (d : ℝ) : V → ℝ :=
  let r := rawPageRank G d ((1 + d) / (Fintype.card V : ℝ))
  fun i ↦ r i / Finset.univ.sup' Finset.univ_nonempty r

/-- Definitional unfolding of `normPageRank`. -/
theorem normPageRank_def [Nonempty V] (G : Digraph V) (d : ℝ) (i : V) :
    normPageRank G d i =
      let r := rawPageRank G d ((1 + d) / (Fintype.card V : ℝ))
      r i / Finset.univ.sup' Finset.univ_nonempty r := (rfl)

/-- On a nonempty graph with `0 ≤ d < 1`, `normPageRank` is strictly positive and bounded by `1`.
-/
theorem normPageRank_mem_Ioc [Nonempty V] (G : Digraph V) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (i : V) : normPageRank G d i ∈ Set.Ioc (0 : ℝ) 1 := by
  set c0 : ℝ := (1 + d) / (Fintype.card V : ℝ)
  have hc0 : 0 < c0 := div_pos (by linarith) (Nat.cast_pos.mpr Fintype.card_pos)
  set r := rawPageRank G d c0
  have hr_pos : ∀ j : V, 0 < r j := fun j ↦ lt_of_lt_of_le hc0 (le_rawPageRank G hd0 hd1 hc0.le j)
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty r := by
    obtain ⟨j₀, hj₀⟩ := Finset.univ_nonempty (α := V)
    exact lt_of_lt_of_le (hr_pos j₀) (Finset.le_sup' r hj₀)
  have hle_sup : r i ≤ Finset.univ.sup' Finset.univ_nonempty r :=
    Finset.le_sup' r (Finset.mem_univ i)
  rw [normPageRank_def]
  exact ⟨div_pos (hr_pos i) hsup_pos, (div_le_one hsup_pos).mpr hle_sup⟩

/-- Scaling invariance: any positive teleportation constant `c0 > 0` yields the exact same
max-normalized PageRank vector (so `(1 + d) / N` and `(1 - d) / N` agree after normalization). -/
theorem normPageRank_eq_of_const_scale [Nonempty V] (G : Digraph V) {d c0 : ℝ}
    (hd0 : 0 ≤ d) (hc0 : 0 < c0) (i : V) :
    normPageRank G d i =
      rawPageRank G d c0 i / Finset.univ.sup' Finset.univ_nonempty (rawPageRank G d c0) := by
  set cPaper : ℝ := (1 + d) / (Fintype.card V : ℝ)
  have hcPaper : 0 < cPaper := div_pos (by linarith) (Nat.cast_pos.mpr Fintype.card_pos)
  set k : ℝ := cPaper / c0
  have hk : 0 < k := div_pos hcPaper hc0
  have hc_eq : cPaper = k * c0 := by dsimp [k]; field_simp [hc0.ne']
  have hr_eq : rawPageRank G d cPaper = k • rawPageRank G d c0 := by
    rw [hc_eq, rawPageRank_smul]
  obtain ⟨j₀, hj₀, hsup_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (rawPageRank G d c0)
  have hsup_paper : Finset.univ.sup' Finset.univ_nonempty (rawPageRank G d cPaper) =
      k * Finset.univ.sup' Finset.univ_nonempty (rawPageRank G d c0) := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [hr_eq, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ j)) hk.le
    · rw [hsup_eq, ← show rawPageRank G d cPaper j₀ = k * rawPageRank G d c0 j₀ by
        rw [hr_eq, Pi.smul_apply, smul_eq_mul]]
      exact Finset.le_sup' (rawPageRank G d cPaper) hj₀
  rw [normPageRank_def]
  dsimp only
  rw [hsup_paper, hr_eq, Pi.smul_apply, smul_eq_mul]
  field_simp [hk.ne']

end PageRankSection

section MeanEvalAndConfidence

/-- Mean predecessor evaluation `m(i) = (∑ j ∈ N⁻(i), A j i) / d_i⁻` (totalized to `0` when
`d_i⁻ = 0`). -/
noncomputable def meanEval {V : Type*} [Fintype V] (A : Matrix V V ℝ) (i : V) : ℝ :=
  if (trustDigraph A).inDegree i = 0 then 0 else
    (∑ j : V, A j i) / ((trustDigraph A).inDegree i : ℝ)

/-- Definitional unfolding of `meanEval`. -/
theorem meanEval_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (i : V) :
    meanEval A i =
      if (trustDigraph A).inDegree i = 0 then 0 else
        (∑ j : V, A j i) / ((trustDigraph A).inDegree i : ℝ) := (rfl)

/-- In-neighborhood filtered form of `meanEval`. -/
theorem meanEval_eq_filter_div {V : Type*} [Fintype V] (A : Matrix V V ℝ) (i : V)
    [DecidablePred fun j ↦ (trustDigraph A).Adj j i] :
    meanEval A i =
      if (trustDigraph A).inDegree i = 0 then 0 else
        (∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj j i), A j i) /
          ((trustDigraph A).inDegree i : ℝ) := by
  rw [meanEval_def]
  congr 2
  have hsum : ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj j i), A j i =
      ∑ j : V, A j i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, trustDigraph_adj, ne_eq, true_and,
      not_not] at hj
    exact hj
  rw [hsum]

/-- When edge weights lie in `[-1, 1]`, `meanEval A i` also lies in `[-1, 1]`. -/
theorem abs_meanEval_le_one {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : ∀ u v, |A u v| ≤ 1) (i : V) : |meanEval A i| ≤ 1 := by
  classical
  rw [meanEval_eq_filter_div]
  split_ifs with h0
  · simp
  · have hdpos : (0 : ℝ) < (trustDigraph A).inDegree i :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [abs_div, abs_of_pos hdpos, div_le_one hdpos]
    calc
      |∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj j i), A j i|
          ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj j i), |A j i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ (trustDigraph A).Adj j i), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hA j i
      _ = ((trustDigraph A).inDegree i : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, (trustDigraph A).inDegree_eq_card_filter i]

/-- Convex combination `q * m i + (1 - q) * r i` of mean predecessor evaluation and PageRank. -/
def linearConfidence {V : Type*} (q : ℝ) (m r : V → ℝ) (i : V) : ℝ :=
  q * m i + (1 - q) * r i

/-- Definitional unfolding of `linearConfidence`. -/
theorem linearConfidence_def {V : Type*} (q : ℝ) (m r : V → ℝ) :
    linearConfidence q m r = fun x ↦ q * m x + (1 - q) * r x := (rfl)

/-- Pointwise evaluation of `linearConfidence`. -/
@[simp, grind =]
theorem linearConfidence_apply {V : Type*} (q : ℝ) (m r : V → ℝ) (i : V) :
    linearConfidence q m r i = q * m i + (1 - q) * r i := (rfl)

/-- At `q = 1`, `linearConfidence 1 m r i` reduces to the mean predecessor evaluation `m i`. -/
theorem linearConfidence_one {V : Type*} (m r : V → ℝ) (i : V) :
    linearConfidence 1 m r i = m i := by
  rw [linearConfidence_apply]
  ring

/-- At `q = 0`, `linearConfidence 0 m r i` reduces to the normalized PageRank score `r i`. -/
theorem linearConfidence_zero {V : Type*} (m r : V → ℝ) (i : V) :
    linearConfidence 0 m r i = r i := by
  rw [linearConfidence_apply]
  ring

/-- ReLU-clamped confidence index `max 0 (q * m i + (1 - q) * r i)`. -/
def reluConfidence {V : Type*} (q : ℝ) (m r : V → ℝ) (i : V) : ℝ :=
  max 0 (linearConfidence q m r i)

/-- Definitional unfolding of `reluConfidence`. -/
theorem reluConfidence_def {V : Type*} (q : ℝ) (m r : V → ℝ) (i : V) :
    reluConfidence q m r i = max 0 (linearConfidence q m r i) := (rfl)

/-- `reluConfidence` is always nonnegative. -/
theorem reluConfidence_nonneg {V : Type*} (q : ℝ) (m r : V → ℝ) (i : V) :
    0 ≤ reluConfidence q m r i :=
  le_max_left _ _

/-- When `q ∈ [0, 1]`, `m i ≤ 1`, and `r i ≤ 1`, `reluConfidence q m r i ∈ [0, 1]`. -/
theorem reluConfidence_mem_Icc {V : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {m r : V → ℝ} (hm : ∀ i, m i ≤ 1) (hr : ∀ i, r i ≤ 1) (i : V) :
    reluConfidence q m r i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨reluConfidence_nonneg q m r i, max_le zero_le_one ?_⟩
  rw [linearConfidence_apply]
  nlinarith [hm i, hr i]

/-- Boundary singularity witness at `α = 0`: on the symmetric mutually distrusting `Fin 2` network
`A 0 1 = A 1 0 = -1`, `normPageRank` evaluates to `r = (1, 1)` and `meanEval` evaluates to
`m = (-1, -1)`, so `reluConfidence (1 / 2) m r = 0` and `(godmMatrix A α).det = 0`. -/
theorem godmMatrix_discrepancy1_relu_zero_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
    let r : Fin 2 → ℝ := normPageRank (trustDigraph A) (17 / 20)
    let m : Fin 2 → ℝ := meanEval A
    let α : Fin 2 → ℝ := reluConfidence (1 / 2) m r
    r = (fun _ ↦ 1) ∧ m = (fun _ ↦ -1) ∧ α = 0 ∧ (godmMatrix A α).det = 0 := by
  classical
  intro A r m α
  have hd0 : (0 : ℝ) ≤ 17 / 20 := by norm_num
  have hd1 : (17 / 20 : ℝ) < 1 := by norm_num
  have hdet : IsUnit (pageRankSystemMatrix (trustDigraph A) (17 / 20)).det :=
    (isUnit_iff_isUnit_det _).mp (pageRankSystemMatrix_isUnit _ hd0 hd1)
  have hr_eq_1 : rawPageRank (trustDigraph A) (17 / 20) 1 = fun _ ↦ 20 / 3 := by
    have hsys : pageRankSystemMatrix (trustDigraph A) (17 / 20) *ᵥ (fun _ : Fin 2 ↦ (20 / 3 : ℝ)) =
        fun _ ↦ 1 := by
      ext i
      have hdeg0 : (trustDigraph A).outDegree 0 = 1 := by
        rw [(trustDigraph A).outDegree_eq_card_filter 0]
        have hset : Finset.univ.filter (fun x : Fin 2 ↦ (trustDigraph A).Adj 0 x) = {1} := by
          ext x; fin_cases x <;> simp [A]
        rw [hset, Finset.card_singleton]
      have hdeg1 : (trustDigraph A).outDegree 1 = 1 := by
        rw [(trustDigraph A).outDegree_eq_card_filter 1]
        have hset : Finset.univ.filter (fun x : Fin 2 ↦ (trustDigraph A).Adj 1 x) = {0} := by
          ext x; fin_cases x <;> simp [A]
        rw [hset, Finset.card_singleton]
      fin_cases i
      · simp [pageRankSystemMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          hdeg1, A]; norm_num
      · simp [pageRankSystemMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          hdeg0, A]; norm_num
    have hinv : (pageRankSystemMatrix (trustDigraph A) (17 / 20))⁻¹ *ᵥ
        (pageRankSystemMatrix (trustDigraph A) (17 / 20) *ᵥ (fun _ : Fin 2 ↦ (20 / 3 : ℝ))) =
        fun _ : Fin 2 ↦ 20 / 3 := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [rawPageRank_def, ← hsys]
    exact hinv
  have hr_vec : r = fun _ ↦ 1 := by
    ext i
    rw [show r i = normPageRank (trustDigraph A) (17 / 20) i from rfl,
      normPageRank_eq_of_const_scale (trustDigraph A) hd0 one_pos i, hr_eq_1]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (20 / 3 : ℝ)) = 20 / 3 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
      · exact Finset.le_sup' (fun _ : Fin 2 ↦ (20 / 3 : ℝ)) (Finset.mem_univ 0)
    rw [hsup]
    norm_num
  have hm_vec : m = fun _ ↦ -1 := by
    ext i
    have hdeg0 : (trustDigraph A).inDegree 0 = 1 := by
      rw [(trustDigraph A).inDegree_eq_card_filter 0]
      have hset : Finset.univ.filter (fun x : Fin 2 ↦ (trustDigraph A).Adj x 0) = {1} := by
        ext x
        fin_cases x <;> simp [A]
      rw [hset, Finset.card_singleton]
    have hdeg1 : (trustDigraph A).inDegree 1 = 1 := by
      rw [(trustDigraph A).inDegree_eq_card_filter 1]
      have hset : Finset.univ.filter (fun x : Fin 2 ↦ (trustDigraph A).Adj x 1) = {0} := by
        ext x
        fin_cases x <;> simp [A]
      rw [hset, Finset.card_singleton]
    fin_cases i
    · simp [m, meanEval_def, hdeg0, Fin.sum_univ_two, A]
    · simp [m, meanEval_def, hdeg1, Fin.sum_univ_two, A]
  have hα_vec : α = 0 := by
    ext i
    rw [show α i = reluConfidence (1 / 2) m r i from rfl, reluConfidence_def,
      linearConfidence_apply, hr_vec, hm_vec]
    norm_num
  have hdet0 : (godmMatrix A α).det = 0 := by
    have hgodm : godmMatrix A α = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hα_vec, A]
    rw [hgodm, Matrix.det_fin_two]
    norm_num
  exact ⟨hr_vec, hm_vec, hα_vec, hdet0⟩

/-- Singularity witness outside `(0, 1]`: on the `Fin 2` network `A 0 1 = A 1 0 = 1`, taking
`α = (2, 2)` yields `godmMatrix A α = [[1, 1], [1, 1]]` with determinant `0`. -/
theorem godmMatrix_discrepancy1_alpha_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let α : Fin 2 → ℝ := fun _ ↦ 2
    (godmMatrix A α).det = 0 := by
  intro A α
  have hgodm : godmMatrix A α = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, α, Fin.sum_univ_two] <;> norm_num
  rw [hgodm, Matrix.det_fin_two]
  norm_num

/-- Witness separating the `q = 1` and `q = 0` endpoints of `linearConfidence`: on the symmetric
mutually distrusting `Fin 2` network `A 0 1 = A 1 0 = -1`, `r = (1, 1)` and `m = (-1, -1)` are
distinct, `linearConfidence 1 m r = m ≠ r`, and `linearConfidence 0 m r = r ≠ m`. -/
theorem linearConfidence_discrepancy_q_swap_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
    let r : Fin 2 → ℝ := normPageRank (trustDigraph A) (17 / 20)
    let m : Fin 2 → ℝ := meanEval A
    r = (fun _ ↦ 1) ∧ m = (fun _ ↦ -1) ∧
      linearConfidence 1 m r = m ∧ linearConfidence 1 m r ≠ r ∧
      linearConfidence 0 m r = r ∧ linearConfidence 0 m r ≠ m := by
  intro A r m
  obtain ⟨hr, hm, -, -⟩ := godmMatrix_discrepancy1_relu_zero_witness
  have h1 : linearConfidence 1 m r = m := funext (linearConfidence_one m r)
  have h0 : linearConfidence 0 m r = r := funext (linearConfidence_zero m r)
  have hmr : m ≠ r := by
    intro h
    have h0' := congr_fun h 0
    dsimp only [m, r, A] at h0'
    rw [hm, hr] at h0'
    norm_num at h0'
  exact ⟨hr, hm, h1, by rw [h1]; exact hmr, h0, by rw [h0]; exact hmr.symm⟩

/-- Positive intended-domain non-vacuity witness: on a nontrivial loopless `Fin 2` signed trust
network with one positive trust edge `+1` and one negative distrust edge `-1 / 2`, the normalized
PageRank and mean predecessor evaluation yield a ReLU confidence vector `α = ![1 / 4, 1]` lying
strictly in `(0, 1]`, a strictly row diagonally dominant invertible GODM matrix, and a unique
Nash equilibrium inside `[-1, 1]^2`. -/
theorem godm_positive_relu_confidence_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1 / 2, 0]
    let r : Fin 2 → ℝ := normPageRank (trustDigraph A) (17 / 20)
    let m : Fin 2 → ℝ := meanEval A
    let α : Fin 2 → ℝ := reluConfidence (1 / 2) m r
    let s : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    (trustDigraph A).IsLoopless ∧ (∀ u v, |A u v| ≤ 1) ∧
      r = (fun _ ↦ 1) ∧ m = ![-1 / 2, 1] ∧ α = ![1 / 4, 1] ∧
      (∀ i, 0 < α i ∧ α i ≤ 1) ∧
      (godmMatrix A α).IsStrictlyRowDiagDominant ∧ IsUnit (godmMatrix A α) ∧
      (∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∃! z, GameTheory.IsNashEquilibrium (fun i w ↦ -godmCost A α s i w) z ∧
        ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) := by
  classical
  intro A r m α s
  have hloop : (trustDigraph A).IsLoopless := by
    rw [isLoopless_trustDigraph_iff]
    intro i
    fin_cases i <;> simp [A]
  have hA_le : ∀ u v, |A u v| ≤ 1 := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [A]
    norm_num
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
  have hG : trustDigraph A = trustDigraph B := by
    rw [trustDigraph_def, trustDigraph_def]
    congr 1
    funext i j
    fin_cases i <;> fin_cases j <;> simp [A, B]
  have hr : r = fun _ ↦ 1 := by
    obtain ⟨hrB, -, -, -⟩ := godmMatrix_discrepancy1_relu_zero_witness
    simpa only [r, hG] using hrB
  have hm : m = ![-1 / 2, 1] := by
    ext i
    have hdeg0 : (trustDigraph A).inDegree 0 = 1 := by
      rw [(trustDigraph A).inDegree_eq_card_filter 0]
      have hset : Finset.univ.filter (fun x : Fin 2 ↦ (trustDigraph A).Adj x 0) = {1} := by
        ext x; fin_cases x <;> simp [A]
      rw [hset, Finset.card_singleton]
    have hdeg1 : (trustDigraph A).inDegree 1 = 1 := by
      rw [(trustDigraph A).inDegree_eq_card_filter 1]
      have hset : Finset.univ.filter (fun x : Fin 2 ↦ (trustDigraph A).Adj x 1) = {0} := by
        ext x; fin_cases x <;> simp [A]
      rw [hset, Finset.card_singleton]
    fin_cases i
    · simp [m, meanEval_def, hdeg0, Fin.sum_univ_two, A]
    · simp [m, meanEval_def, hdeg1, Fin.sum_univ_two, A]
  have hα_eq : α = ![1 / 4, 1] := by
    ext i
    fin_cases i <;>
      simp [α, reluConfidence_def, linearConfidence_apply, hm, hr]
    norm_num
  have hα : ∀ i, 0 < α i ∧ α i ≤ 1 := by
    intro i
    fin_cases i <;> simp [hα_eq]
    norm_num
  have hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp [s] <;> norm_num
  refine ⟨hloop, hA_le, hr, hm, hα_eq, hα,
    godmMatrix_isStrictlyRowDiagDominant A hα, godmMatrix_isUnit A hα, hs, ?_⟩
  refine ⟨godmEqOpinion A α s,
    ⟨(isNashEquilibrium_iff_eq_godmEqOpinion hloop hα s _).mpr rfl,
      godmEqOpinion_mem_Icc hα hs⟩,
    fun z hz ↦ (isNashEquilibrium_iff_eq_godmEqOpinion hloop hα s z).mp hz.1⟩

end MeanEvalAndConfidence

section OverallOpinionAndFeasibility

/-- Overall opinion `p(z*) = ∑ i, z*_i` summed across all nodes at equilibrium. -/
noncomputable def overallOpinion {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α s : V → ℝ) : ℝ :=
  ∑ i : V, godmEqOpinion A α s i

/-- Definitional unfolding of `overallOpinion`. -/
theorem overallOpinion_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α s : V → ℝ) :
    overallOpinion A α s = ∑ i : V, godmEqOpinion A α s i := (rfl)

/-- Additivity of `overallOpinion` in the internal opinion vector `s`. -/
theorem overallOpinion_add {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α s₁ s₂ : V → ℝ) :
    overallOpinion A α (s₁ + s₂) = overallOpinion A α s₁ + overallOpinion A α s₂ := by
  simp only [overallOpinion_def, godmEqOpinion_add, Pi.add_apply, Finset.sum_add_distrib]

/-- Scalar homogeneity of `overallOpinion` in `s`. -/
theorem overallOpinion_smul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α : V → ℝ) (c : ℝ) (s : V → ℝ) :
    overallOpinion A α (c • s) = c * overallOpinion A α s := by
  simp only [overallOpinion_def, godmEqOpinion_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Negation equivariance of `overallOpinion` in the internal opinion vector `s`. -/
theorem overallOpinion_neg {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α s : V → ℝ) :
    overallOpinion A α (-s) = -overallOpinion A α s := by
  simp only [overallOpinion_def, godmEqOpinion_neg, Pi.neg_apply, Finset.sum_neg_distrib]

/-- Node contribution index vector `g = 1ᵀ (Λ + (I - Λ)L)^{-1} Λ`. -/
noncomputable def contribIndex {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α : V → ℝ) : V → ℝ :=
  Matrix.vecMul (fun _ ↦ 1) ((godmMatrix A α)⁻¹ * confidenceMatrix α)

/-- Definitional unfolding of `contribIndex`. -/
theorem contribIndex_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α : V → ℝ) :
    contribIndex A α =
      Matrix.vecMul (fun _ ↦ 1) ((godmMatrix A α)⁻¹ * confidenceMatrix α) := (rfl)

/-- Linear representation `overallOpinion A α s = contribIndex A α ⬝ᵥ s`. -/
theorem overallOpinion_eq_dotProduct_contribIndex {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α s : V → ℝ) :
    overallOpinion A α s = contribIndex A α ⬝ᵥ s := by
  rw [overallOpinion_def, contribIndex_def]
  have h1 : (∑ i : V, godmEqOpinion A α s i) = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ godmEqOpinion A α s := by
    simp [dotProduct]
  rw [h1, godmEqOpinion_def,
    Matrix.mulVec_mulVec s (godmMatrix A α)⁻¹ (confidenceMatrix α),
    ← Matrix.dotProduct_mulVec]

/-- Affine decomposition of overall opinion under an internal opinion modification `Δs`:
`overallOpinion A α (s + Δs) = overallOpinion A α s + contribIndex A α ⬝ᵥ Δs`. -/
theorem overallOpinion_add_eq_add_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (α s Δs : V → ℝ) :
    overallOpinion A α (s + Δs) = overallOpinion A α s + contribIndex A α ⬝ᵥ Δs := by
  rw [overallOpinion_add, overallOpinion_eq_dotProduct_contribIndex A α Δs]

/-- Feasibility predicate for the internal opinion maximization problem:
`-1 ≤ s_i + Δs_i ≤ 1` for all `i` and `‖Δs‖₁ ≤ μ`. -/
def IsInternalOpinionFeasible {V : Type*} [Fintype V] (s Δs : V → ℝ) (μ : ℝ) : Prop :=
  (∀ i : V, s i + Δs i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ i : V, |Δs i| ≤ μ

/-- Definitional unfolding of `IsInternalOpinionFeasible`. -/
theorem isInternalOpinionFeasible_def {V : Type*} [Fintype V] (s Δs : V → ℝ) (μ : ℝ) :
    IsInternalOpinionFeasible s Δs μ =
      ((∀ i : V, s i + Δs i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ i : V, |Δs i| ≤ μ) := (rfl)

/-- Logical characterization of `IsInternalOpinionFeasible`. -/
@[simp, grind =]
theorem isInternalOpinionFeasible_iff {V : Type*} [Fintype V] {s Δs : V → ℝ} {μ : ℝ} :
    IsInternalOpinionFeasible s Δs μ ↔
      (∀ i : V, s i + Δs i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ i : V, |Δs i| ≤ μ := (Iff.rfl)

/-- Zero modification is feasible whenever `s ∈ [-1, 1]^V` and `0 ≤ μ`. -/
theorem isInternalOpinionFeasible_zero {V : Type*} [Fintype V] {s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    IsInternalOpinionFeasible s 0 μ :=
  ⟨fun i ↦ by simpa using hs i, by simpa using hμ⟩

end OverallOpinionAndFeasibility

end Papers.arxiv_2103_05835
