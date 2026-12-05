module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2111_03213.BallotSubsets
public import Papers.arxiv_2111_03213.JohnsonEigenvalues
public import Papers.arxiv_2111_03213.SliceBlockDecomposition

import Mathlib.Tactic.Linarith

/-!
# Srinivasan–Filmus Harmonic Nullspace Vectors and Slice Eigenvector Basis

This module formalizes the recursive Srinivasan–Filmus harmonic vectors $\chi_{n, S}$, their
nullspace and orthogonality properties, their exact $\ell_2$ norms, and the complete orthogonal and
orthonormal eigenvector basis of the Johnson graph adjacency operator $A_{n, k}$ for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`):

1. **Srinivasan–Filmus recursive harmonic vectors**: size-parameterized recursive definition
   `chiVecAux` avoiding dependent cardinality transports along last-coordinate block embeddings,
   canonical wrapper `chiVec` ($\chi_{n, S} \in \mathrm{Space}\,(\mathrm{Fin}\,n)\,\#S$), and
   exact last-coordinate recurrences (`chiVecAux_succ_of_last_notMem`,
   `chiVecAux_succ_of_last_mem`, `chiVecAux_liftFinset`, `chiVecAux_insert_last_liftFinset`).
2. **Nullspace membership and pairwise orthogonality**:
   `downOp_chiVec_eq_zero` ($P^{\downarrow}_{n, |S|} \chi_{n, S} = 0$) and `inner_chiVec_eq_zero`
   ($\langle \chi_{n, S_1}, \chi_{n, S_2} \rangle = 0$ for distinct equal-size ballot sets).
3. **Exact squared $\ell_2$ norms**:
   `norm_chiVec_sq` ($\|\chi_{n, S}\|_2^2 = \mathrm{ballotNormSq}\,S$) and `norm_iterUpOp_chiVec_sq`
   ($\|P^{\uparrow}_{n, |S|, k} \chi_{n, S}\|_2^2 =
   \frac{(n - 2|S|)!\,(k - |S|)!}{(n - k - |S|)!}\,\mathrm{ballotNormSq}\,S$).
4. **Complete orthogonal and orthonormal eigenvector basis of the slice**:
   `unnormSliceBasisVec` ($P^{\uparrow}_{n, |S|, k} \chi_{n, S}$), normalized `sliceBasisVec`,
   eigenvalue actions (`johnsonAdjOp_unnormSliceBasisVec`, `johnsonAdjOp_sliceBasisVec`), pairwise
   orthogonality and orthonormality, complete `Module.Basis` (`unnormSliceBasis`), and complete
   `OrthonormalBasis` (`sliceOrthonormalBasis`) for `k ≤ n`.

## Main declarations

- `Papers.arxiv_2111_03213.chiVecAux`, `Papers.arxiv_2111_03213.chiVec`,
  `Papers.arxiv_2111_03213.chiVecAux_succ_of_last_notMem`,
  `Papers.arxiv_2111_03213.chiVecAux_succ_of_last_mem`,
  `Papers.arxiv_2111_03213.chiVecAux_liftFinset`,
  `Papers.arxiv_2111_03213.chiVecAux_insert_last_liftFinset`,
  `Papers.arxiv_2111_03213.iterUpOp_chiVecAux`: Srinivasan–Filmus recursive harmonic vectors.
- `Papers.arxiv_2111_03213.downOp_chiVecAux_eq_zero`,
  `Papers.arxiv_2111_03213.downOp_chiVec_eq_zero`,
  `Papers.arxiv_2111_03213.inner_chiVecAux_eq_zero`,
  `Papers.arxiv_2111_03213.inner_chiVec_eq_zero`: nullspace membership and equal-size
  orthogonality.
- `Papers.arxiv_2111_03213.norm_chiVecAux_sq`, `Papers.arxiv_2111_03213.norm_chiVec_sq`,
  `Papers.arxiv_2111_03213.chiVec_ne_zero`, `Papers.arxiv_2111_03213.norm_iterUpOp_chiVec_sq`,
  `Papers.arxiv_2111_03213.norm_iterUpOp_chiVec_pos`: exact squared norms and positivity.
- `Papers.arxiv_2111_03213.unnormSliceBasisVec`, `Papers.arxiv_2111_03213.sliceBasisVec`,
  `Papers.arxiv_2111_03213.johnsonAdjOp_unnormSliceBasisVec`,
  `Papers.arxiv_2111_03213.orthonormal_sliceBasisVec`,
  `Papers.arxiv_2111_03213.unnormSliceBasis`,
  `Papers.arxiv_2111_03213.sliceOrthonormalBasis`: eigenvector basis of the slice.

## Source correspondence

From Shravas Rao, *"The Fourier Transform of Restrictions of Functions on the Slice"*,
`arXiv:2111.03213v1` (`slicenew.tex`):

- Section 3.1, Eq. `\eqref{eq:chidef}` (`slicenew.tex`, lines 403–408): `chiVecAux`, `chiVec`,
  `chiVecAux_succ_of_last_notMem`, `chiVecAux_succ_of_last_mem`, `chiVecAux_liftFinset`,
  `chiVecAux_insert_last_liftFinset`.
- Section 3.1, nullspace and orthogonality (`\label{claim:characnull}`,
  lines 420–492): `downOp_chiVecAux_eq_zero`, `downOp_chiVec_eq_zero`,
  `downOp_chiVec_eq_zero_of_mem_ballotSubsets`, `inner_chiVecAux_eq_zero`, `inner_chiVec_eq_zero`,
  `inner_chiVec_eq_zero_of_mem_ballotSubsets`.
- Section 3.1, orthogonal eigenvector basis (Theorem 3.7, lines 496–505;
  line 499 prints $P^{\uparrow}_{n, |S|} \chi_{n, S}$ without the third subscript $k$, clarified on
  lines 509, 552, and 567 as $P^{\uparrow}_{n, |S|, k} \chi_{n, S}$):
  `unnormSliceBasisVec`, `sliceBasisVec`, `johnsonAdjOp_unnormSliceBasisVec`,
  `pairwise_orthogonal_unnormSliceBasisVec`, `orthonormal_sliceBasisVec`, `unnormSliceBasis`,
  `sliceOrthonormalBasis`.
- Section 3.2, norm computations (Claim 3.8 `\label{claim:normofchi}` and Claim 3.9
  `\label{claim:norm}`, lines 516–561; line 556 prints upper limit $k$ on the product in place of
  $|S|$ from Claim 3.8 / line 520, resolved as `ballotNormSq S` over `Fin #S`):
  `norm_chiVecAux_sq`, `norm_chiVec_sq`, `chiVec_ne_zero`, `norm_iterUpOp_chiVec_sq`,
  `norm_iterUpOp_chiVec_sq_of_mem_ballotSubsets`, `norm_iterUpOp_chiVec_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset Johnson
open scoped RealInnerProductSpace

/-! ### 1. Srinivasan–Filmus Recursive Harmonic Vectors $\chi_{n, S}$ -/

/-- Size-parameterized Srinivasan–Filmus recursive vector
$\chi_{n, S} \in \mathrm{Space}\,(\mathrm{Fin}\,n)\,m$ associated to `S : Finset (Fin n)` with
`#S = m`. -/
noncomputable def chiVecAux : ∀ (n m : ℕ) (S : Finset (Fin n)), #S = m → Space (Fin n) m
  | _, 0, _, _ => WithLp.toLp 2 fun _ ↦ 1
  | 0, _ + 1, S, hS =>
    False.elim (by have := S.card_le_univ; simp [hS] at this)
  | n + 1, m + 1, S, hS =>
    if hlast : Fin.last n ∈ S then
      have hcard : #(eraseLast S) = m := by
        have := card_eraseLast_of_last_mem hlast
        omega
      (-(((n : ℝ) - 2 * (m : ℝ))⁻¹)) •
          embedLastZero (upOp m (chiVecAux n m (eraseLast S) hcard)) +
        embedLastOne (chiVecAux n m (eraseLast S) hcard)
    else
      have hcard : #(eraseLast S) = m + 1 :=
        (card_eraseLast_of_last_notMem hlast).trans hS
      embedLastZero (chiVecAux n (m + 1) (eraseLast S) hcard)

/-- Congruence for `chiVecAux` under equality of underlying subsets at fixed cardinality. -/
theorem chiVecAux_congr {n m : ℕ} {S₁ S₂ : Finset (Fin n)} (h : S₁ = S₂)
    (h₁ : #S₁ = m) (h₂ : #S₂ = m) : chiVecAux n m S₁ h₁ = chiVecAux n m S₂ h₂ := by
  subst h; rfl

/-- At cardinality `0`, `chiVecAux` is the constant all-ones vector on `Slice (Fin n) 0`. -/
@[simp, grind =] theorem chiVecAux_zero (n : ℕ) (S : Finset (Fin n)) (hS : #S = 0) :
    chiVecAux n 0 S hS = WithLp.toLp 2 fun _ ↦ 1 := by cases n <;> rfl

/-- Last-coordinate recurrence for `chiVecAux` when `Fin.last n ∉ S`, valid for all
cardinalities `m : ℕ` (including `m = 0`). -/
theorem chiVecAux_succ_of_last_notMem {n m : ℕ} {S : Finset (Fin (n + 1))} (hS : #S = m)
    (hlast : Fin.last n ∉ S) :
    chiVecAux (n + 1) m S hS =
      embedLastZero
        (chiVecAux n m (eraseLast S) ((card_eraseLast_of_last_notMem hlast).trans hS)) := by
  cases m with
  | zero => ext A; simp [chiVecAux_zero, embedLastZero_apply, card_eq_zero.mp A.2]
  | succ m => simp [chiVecAux, hlast]

/-- Last-coordinate recurrence for `chiVecAux` when `Fin.last n ∈ S` and `#S = m + 1`. -/
theorem chiVecAux_succ_of_last_mem {n m : ℕ} {S : Finset (Fin (n + 1))} (hS : #S = m + 1)
    (hlast : Fin.last n ∈ S) :
    chiVecAux (n + 1) (m + 1) S hS =
      (-(((n : ℝ) - 2 * (m : ℝ))⁻¹)) •
          embedLastZero (upOp m (chiVecAux n m (eraseLast S)
            (by have := card_eraseLast_of_last_mem hlast; omega))) +
        embedLastOne (chiVecAux n m (eraseLast S)
          (by have := card_eraseLast_of_last_mem hlast; omega)) := by
  simp [chiVecAux, hlast]

/-- Action of `chiVecAux` on `liftFinset S`. -/
theorem chiVecAux_liftFinset {n m : ℕ} (S : Finset (Fin n)) (hS : #S = m) :
    chiVecAux (n + 1) m (liftFinset S) (by simp [hS]) = embedLastZero (chiVecAux n m S hS) := by
  rw [chiVecAux_succ_of_last_notMem _ (last_notMem_liftFinset S)]
  exact congrArg embedLastZero (chiVecAux_congr (eraseLast_liftFinset S) _ hS)

/-- Action of `chiVecAux` on `insert (Fin.last n) (liftFinset S)`. -/
theorem chiVecAux_insert_last_liftFinset {n m : ℕ} (S : Finset (Fin n)) (hS : #S = m) :
    chiVecAux (n + 1) (m + 1) (insert (Fin.last n) (liftFinset S))
        (by rw [card_insert_of_notMem (last_notMem_liftFinset S), card_liftFinset, hS]) =
      (-(((n : ℝ) - 2 * (m : ℝ))⁻¹)) • embedLastZero (upOp m (chiVecAux n m S hS)) +
        embedLastOne (chiVecAux n m S hS) := by
  rw [chiVecAux_succ_of_last_mem _ (mem_insert_self _ _)]
  have heq := chiVecAux_congr (eraseLast_insert_last_liftFinset S)
    (by have := card_eraseLast_of_last_mem (mem_insert_self (Fin.last n) (liftFinset S))
        rw [card_insert_of_notMem (last_notMem_liftFinset S), card_liftFinset, hS] at this
        omega) hS
  rw [heq]

/-- The Srinivasan–Filmus harmonic vector $\chi_{n, S} \in \mathrm{Space}\,(\mathrm{Fin}\,n)\,\#S$
associated to `S : Finset (Fin n)`. -/
noncomputable def chiVec {n : ℕ} (S : Finset (Fin n)) : Space (Fin n) #S := chiVecAux n #S S rfl

/-- Definitional unfolding of `chiVec`. -/
theorem chiVec_def {n : ℕ} (S : Finset (Fin n)) : chiVec S = chiVecAux n #S S rfl := by rfl

/-- On the empty subset, `chiVec` is the constant all-ones vector on `Slice (Fin n) 0`. -/
@[simp, grind =] theorem chiVec_empty (n : ℕ) :
    chiVec (∅ : Finset (Fin n)) = WithLp.toLp 2 fun _ ↦ 1 := chiVecAux_zero n ∅ rfl

/-- Applying `iterUpOp m k` to `chiVecAux n m S hS` agrees with `iterUpOp #S k (chiVec S)` without
dependent-type casts in the codomain `Space (Fin n) k`. -/
theorem iterUpOp_chiVecAux {n m k : ℕ} (S : Finset (Fin n)) (hS : #S = m) :
    iterUpOp m k (chiVecAux n m S hS) = iterUpOp #S k (chiVec S) := by subst hS; rfl

/-! ### 2. Nullspace Membership and Orthogonality of $\chi_{n, S}$ -/

private lemma downOp_embedLastOne_of_downOp_eq_zero {n m : ℕ} {w : Space (Fin n) m}
    (hw : downOp m w = 0) :
    downOp (m + 1) (embedLastOne w) = embedLastZero w := by
  cases m with
  | zero => exact downOp_one_embedLastOne n w
  | succ m' => rw [downOp_succ_succ_embedLastOne, hw, map_zero, add_zero]

private lemma wedgeOp_eq_sub_two_mul_smul_of_downOp_eq_zero {n m : ℕ} {w : Space (Fin n) m}
    (hw : downOp m w = 0) :
    wedgeOp m w = ((n : ℝ) - 2 * (m : ℝ)) • w := by
  have h := wedgeOp_iterUpOp_of_downOp_eq_zero (α := Fin n) m hw
  rw [iterUpOp_self, LinearMap.id_apply, Fintype.card_fin] at h
  rw [h]; congr 1; ring

/-- Every ballot-admissible subset `S : Finset (Fin n)` with `#S = m` gives a vector
`chiVecAux n m S hcard` in the kernel of `downOp m`. -/
theorem downOp_chiVecAux_eq_zero {n m : ℕ} {S : Finset (Fin n)} (hcard : #S = m)
    (hS : IsBallotSet S) : downOp m (chiVecAux n m S hcard) = 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => have := S.card_le_univ; simp [hcard] at this
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      by_cases hlast : Fin.last n ∈ S
      · obtain ⟨hT, h2m⟩ := (isBallotSet_of_last_mem_iff hlast).mp hS
        have hcardT : #(eraseLast S) = m := by have := card_eraseLast_of_last_mem hlast; omega
        have h2m' : 2 * (m : ℝ) + 1 ≤ (n : ℝ) := by rw [hcardT] at h2m; exact_mod_cast h2m
        have hne : (n : ℝ) - 2 * (m : ℝ) ≠ 0 := by linarith
        set w := chiVecAux n m (eraseLast S) hcardT
        have hw : downOp m w = 0 := ih hcardT hT
        rw [chiVecAux_succ_of_last_mem hcard hlast, map_add, map_smul, downOp_embedLastZero,
          ← wedgeOp_apply, wedgeOp_eq_sub_two_mul_smul_of_downOp_eq_zero hw, map_smul,
          downOp_embedLastOne_of_downOp_eq_zero hw, smul_smul, neg_mul, inv_mul_cancel₀ hne,
          neg_one_smul, neg_add_cancel]
      · rw [chiVecAux_succ_of_last_notMem hcard hlast, downOp_embedLastZero,
          ih _ ((isBallotSet_of_last_notMem_iff hlast).mp hS), map_zero]

/-- For every ballot-admissible subset `S : Finset (Fin n)`, `chiVec S` lies in the nullspace of
`downOp #S`: $P^{\downarrow}_{n, |S|} \chi_{n, S} = 0$. -/
theorem downOp_chiVec_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) :
    downOp #S (chiVec S) = 0 := downOp_chiVecAux_eq_zero rfl hS

/-- For every `S ∈ ballotSubsets n k`, `downOp #S (chiVec S) = 0`. -/
theorem downOp_chiVec_eq_zero_of_mem_ballotSubsets {n k : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ ballotSubsets n k) : downOp #S (chiVec S) = 0 :=
  downOp_chiVec_eq_zero (mem_ballotSubsets.mp hS).2

/-- Distinct ballot-admissible subsets `S₁ ≠ S₂` of equal cardinality `m` have orthogonal
Srinivasan–Filmus harmonic vectors `chiVecAux n m S₁ hcard₁` and `chiVecAux n m S₂ hcard₂`. -/
theorem inner_chiVecAux_eq_zero {n m : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard₁ : #S₁ = m) (hcard₂ : #S₂ = m)
    (hS₁ : IsBallotSet S₁) (hS₂ : IsBallotSet S₂) (hne : S₁ ≠ S₂) :
    ⟪chiVecAux n m S₁ hcard₁, chiVecAux n m S₂ hcard₂⟫ = 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact absurd ((card_eq_zero.mp hcard₁).trans (card_eq_zero.mp hcard₂).symm) hne
    | succ m => have := S₁.card_le_univ; simp [hcard₁] at this
  | succ n ih =>
    cases m with
    | zero => exact absurd ((card_eq_zero.mp hcard₁).trans (card_eq_zero.mp hcard₂).symm) hne
    | succ m =>
      by_cases h₁ : Fin.last n ∈ S₁ <;> by_cases h₂ : Fin.last n ∈ S₂
      · have hne' : eraseLast S₁ ≠ eraseLast S₂ := fun heq ↦ hne <| by
          rw [eq_insert_last_liftFinset_eraseLast_of_last_mem h₁,
            eq_insert_last_liftFinset_eraseLast_of_last_mem h₂, heq]
        have hT₁ := ((isBallotSet_of_last_mem_iff h₁).mp hS₁).1
        have hT₂ := ((isBallotSet_of_last_mem_iff h₂).mp hS₂).1
        have hc₁ : #(eraseLast S₁) = m := by have := card_eraseLast_of_last_mem h₁; omega
        have hc₂ : #(eraseLast S₂) = m := by have := card_eraseLast_of_last_mem h₂; omega
        set w₁ := chiVecAux n m (eraseLast S₁) hc₁
        set w₂ := chiVecAux n m (eraseLast S₂) hc₂
        have horth : ⟪w₁, w₂⟫ = 0 := ih hc₁ hc₂ hT₁ hT₂ hne'
        have hw₂ : downOp m w₂ = 0 := downOp_chiVecAux_eq_zero hc₂ hT₂
        have hup : ⟪upOp m w₁, upOp m w₂⟫ = 0 := by
          rw [inner_upOp_eq_inner_wedgeOp, wedgeOp_eq_sub_two_mul_smul_of_downOp_eq_zero hw₂,
            inner_smul_right, horth, mul_zero]
        rw [chiVecAux_succ_of_last_mem hcard₁ h₁, chiVecAux_succ_of_last_mem hcard₂ h₂,
          inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_embedLastZero_embedLastZero,
          inner_embedLastZero_embedLastOne, inner_embedLastOne_embedLastZero,
          inner_embedLastOne_embedLastOne, hup, horth]; simp
      · have hc₁ : #(eraseLast S₁) = m := by have := card_eraseLast_of_last_mem h₁; omega
        have hc₂ : #(eraseLast S₂) = m + 1 := (card_eraseLast_of_last_notMem h₂).trans hcard₂
        have hu₂ : downOp (m + 1) (chiVecAux n (m + 1) (eraseLast S₂) hc₂) = 0 :=
          downOp_chiVecAux_eq_zero hc₂ ((isBallotSet_of_last_notMem_iff h₂).mp hS₂)
        rw [chiVecAux_succ_of_last_mem hcard₁ h₁, chiVecAux_succ_of_last_notMem hcard₂ h₂,
          inner_add_left, inner_smul_left, inner_embedLastZero_embedLastZero,
          inner_embedLastOne_embedLastZero, inner_upOp_eq_inner_downOp, hu₂, inner_zero_right]; simp
      · have hc₁ : #(eraseLast S₁) = m + 1 := (card_eraseLast_of_last_notMem h₁).trans hcard₁
        have hc₂ : #(eraseLast S₂) = m := by have := card_eraseLast_of_last_mem h₂; omega
        have hu₁ : downOp (m + 1) (chiVecAux n (m + 1) (eraseLast S₁) hc₁) = 0 :=
          downOp_chiVecAux_eq_zero hc₁ ((isBallotSet_of_last_notMem_iff h₁).mp hS₁)
        rw [chiVecAux_succ_of_last_notMem hcard₁ h₁, chiVecAux_succ_of_last_mem hcard₂ h₂,
          inner_add_right, inner_smul_right, inner_embedLastZero_embedLastZero,
          inner_embedLastZero_embedLastOne, ← inner_downOp_eq_inner_upOp, hu₁, inner_zero_left]
        simp
      · have hne' : eraseLast S₁ ≠ eraseLast S₂ := fun heq ↦ hne <| by
          rw [eq_liftFinset_eraseLast_of_last_notMem h₁,
            eq_liftFinset_eraseLast_of_last_notMem h₂, heq]
        rw [chiVecAux_succ_of_last_notMem hcard₁ h₁, chiVecAux_succ_of_last_notMem hcard₂ h₂,
          inner_embedLastZero_embedLastZero]
        exact ih _ _ ((isBallotSet_of_last_notMem_iff h₁).mp hS₁)
          ((isBallotSet_of_last_notMem_iff h₂).mp hS₂) hne'

/-- Pairwise orthogonality of Srinivasan–Filmus harmonic vectors for distinct ballot-admissible
subsets `S₁ ≠ S₂` of equal cardinality `#S₁ = #S₂`. -/
theorem inner_chiVec_eq_zero {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hS₁ : IsBallotSet S₁) (hS₂ : IsBallotSet S₂) (hcard : #S₁ = #S₂) (hne : S₁ ≠ S₂) :
    ⟪chiVec S₁, chiVecAux n #S₁ S₂ hcard.symm⟫ = 0 :=
  inner_chiVecAux_eq_zero rfl hcard.symm hS₁ hS₂ hne

/-- Pairwise orthogonality of Srinivasan–Filmus harmonic vectors for distinct subsets
`S₁, S₂ ∈ ballotSubsets n k` of equal cardinality `#S₁ = #S₂`. -/
theorem inner_chiVec_eq_zero_of_mem_ballotSubsets {n k : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hS₁ : S₁ ∈ ballotSubsets n k) (hS₂ : S₂ ∈ ballotSubsets n k)
    (hcard : #S₁ = #S₂) (hne : S₁ ≠ S₂) :
    ⟪chiVec S₁, chiVecAux n #S₁ S₂ hcard.symm⟫ = 0 :=
  inner_chiVec_eq_zero (mem_ballotSubsets.mp hS₁).2 (mem_ballotSubsets.mp hS₂).2 hcard hne

/-! ### 3. Exact Squared $\ell_2$ Norms -/

private lemma norm_chiVecAux_zero_sq (n : ℕ) {S : Finset (Fin n)} (hcard : #S = 0) :
    ‖chiVecAux n 0 S hcard‖ ^ 2 = ballotNormSq S := by
  obtain rfl : S = ∅ := card_eq_zero.mp hcard
  rw [← real_inner_self_eq_norm_sq, inner_space_eq, chiVecAux_zero, ballotNormSq_empty]; simp

/-- Exact squared $\ell_2$ norm of `chiVecAux n m S hcard` for any ballot-admissible subset `S`:
`‖chiVecAux n m S hcard‖ ^ 2 = ballotNormSq S`. -/
theorem norm_chiVecAux_sq {n m : ℕ} {S : Finset (Fin n)} (hcard : #S = m)
    (hS : IsBallotSet S) : ‖chiVecAux n m S hcard‖ ^ 2 = ballotNormSq S := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact norm_chiVecAux_zero_sq 0 hcard
    | succ m => have := S.card_le_univ; simp [hcard] at this
  | succ n ih =>
    cases m with
    | zero => exact norm_chiVecAux_zero_sq (n + 1) hcard
    | succ m =>
      by_cases hlast : Fin.last n ∈ S
      · obtain ⟨hT, h2m⟩ := (isBallotSet_of_last_mem_iff hlast).mp hS
        have hcardT : #(eraseLast S) = m := by have := card_eraseLast_of_last_mem hlast; omega
        have h2m' : 2 * (m : ℝ) + 1 ≤ (n : ℝ) := by rw [hcardT] at h2m; exact_mod_cast h2m
        have hne : (n : ℝ) - 2 * (m : ℝ) ≠ 0 := by linarith
        set w := chiVecAux n m (eraseLast S) hcardT
        have hw : downOp m w = 0 := downOp_chiVecAux_eq_zero hcardT hT
        have hup : ⟪upOp m w, upOp m w⟫ = ((n : ℝ) - 2 * (m : ℝ)) * ‖w‖ ^ 2 := by
          rw [inner_upOp_eq_inner_wedgeOp, wedgeOp_eq_sub_two_mul_smul_of_downOp_eq_zero hw,
            inner_smul_right, real_inner_self_eq_norm_sq]
        rw [← real_inner_self_eq_norm_sq, chiVecAux_succ_of_last_mem hcard hlast,
          inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_embedLastZero_embedLastZero,
          inner_embedLastZero_embedLastOne, inner_embedLastOne_embedLastZero,
          inner_embedLastOne_embedLastOne, conj_trivial, hup, real_inner_self_eq_norm_sq,
          ih hcardT hT, ballotNormSq_of_last_mem hlast, hcardT]
        simp only [mul_zero, add_zero, zero_add]; field_simp [hne]; ring
      · rw [chiVecAux_succ_of_last_notMem hcard hlast, norm_embedLastZero,
          ih _ ((isBallotSet_of_last_notMem_iff hlast).mp hS), ballotNormSq_of_last_notMem hlast]

/-- Exact squared $\ell_2$ norm of `chiVec S` for a ballot-admissible subset `S`:
$\|\chi_{n, S}\|_2^2 = \prod_{i=1}^{|S|} \frac{s_i - 2i + 2}{s_i - 2i + 1}$. -/
theorem norm_chiVec_sq {n : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) :
    ‖chiVec S‖ ^ 2 = ballotNormSq S := norm_chiVecAux_sq rfl hS

/-- Strict positivity of `‖chiVec S‖` for every ballot-admissible subset `S`. -/
theorem norm_chiVec_pos {n : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) : 0 < ‖chiVec S‖ := by
  have hsq : 0 < ‖chiVec S‖ ^ 2 := by rw [norm_chiVec_sq hS]; exact ballotNormSq_pos hS
  exact lt_of_not_ge fun hle ↦ by
    have hz : ‖chiVec S‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hz] at hsq; norm_num at hsq

/-- For every ballot-admissible subset `S`, `chiVec S ≠ 0`. -/
theorem chiVec_ne_zero {n : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) : chiVec S ≠ 0 :=
  norm_pos_iff.mp (norm_chiVec_pos hS)

/-- Conditional squared-norm formula for `iterUpOp #S k (chiVec S)` across all `#S ≤ k` for a
ballot-admissible subset `S`. -/
theorem norm_iterUpOp_chiVec_sq_ite {n k : ℕ} {S : Finset (Fin n)}
    (hS : IsBallotSet S) (hSk : #S ≤ k) :
    ‖iterUpOp #S k (chiVec S)‖ ^ 2 =
      (if k ≤ n - #S then
        (((n - 2 * #S).factorial * (k - #S).factorial : ℝ) / ((n - k - #S).factorial : ℝ))
      else 0) * ballotNormSq S := by
  have h2S : 2 * #S ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_fin] using two_mul_card_le_of_isBallotSet hS
  rw [norm_iterUpOp_sq_of_downOp_eq_zero hSk h2S (downOp_chiVec_eq_zero hS), Fintype.card_fin,
    norm_chiVec_sq hS]

/-- Exact squared $\ell_2$ norm of the lifted vector $P^{\uparrow}_{n, |S|, k} \chi_{n, S}$ for
ballot-admissible `S` with `#S ≤ k ≤ n - #S`:
$\|P^{\uparrow}_{n, |S|, k} \chi_{n, S}\|_2^2 =
\frac{(n - 2|S|)!\,(k - |S|)!}{(n - k - |S|)!}\,\mathrm{ballotNormSq}\,S$. -/
theorem norm_iterUpOp_chiVec_sq {n k : ℕ} {S : Finset (Fin n)}
    (hS : IsBallotSet S) (hSk : #S ≤ k) (hknS : k ≤ n - #S) :
    ‖iterUpOp #S k (chiVec S)‖ ^ 2 =
      (((n - 2 * #S).factorial * (k - #S).factorial : ℝ) /
        ((n - k - #S).factorial : ℝ)) * ballotNormSq S := by
  simp only [norm_iterUpOp_chiVec_sq_ite hS hSk, hknS, ↓reduceIte]

/-- Squared $\ell_2$ norm of $P^{\uparrow}_{n, |S|, k} \chi_{n, S}$ for `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`. -/
theorem norm_iterUpOp_chiVec_sq_of_mem_ballotSubsets {n k : ℕ} (hkn : k ≤ n)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n - k))) :
    ‖iterUpOp #S k (chiVec S)‖ ^ 2 =
      (((n - 2 * #S).factorial * (k - #S).factorial : ℝ) /
        ((n - k - #S).factorial : ℝ)) * ballotNormSq S := by
  obtain ⟨hcard, hbal⟩ := mem_ballotSubsets.mp hS
  exact norm_iterUpOp_chiVec_sq hbal (hcard.trans (min_le_left _ _)) (by omega)

/-- Strict positivity of `‖iterUpOp #S k (chiVec S)‖` when `IsBallotSet S`, `#S ≤ k ≤ n - #S`. -/
theorem norm_iterUpOp_chiVec_pos {n k : ℕ} {S : Finset (Fin n)}
    (hS : IsBallotSet S) (hSk : #S ≤ k) (hknS : k ≤ n - #S) :
    0 < ‖iterUpOp #S k (chiVec S)‖ := by
  have h2S : 2 * #S ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_fin] using two_mul_card_le_of_isBallotSet hS
  exact norm_iterUpOp_pos hSk (by simpa [Fintype.card_fin] using hknS) h2S
    (downOp_chiVec_eq_zero hS) (chiVec_ne_zero hS)

/-- Strict positivity of `‖iterUpOp #S k (chiVec S)‖` for `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`. -/
theorem norm_iterUpOp_chiVec_pos_of_mem_ballotSubsets {n k : ℕ} (hkn : k ≤ n)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n - k))) :
    0 < ‖iterUpOp #S k (chiVec S)‖ := by
  obtain ⟨hcard, hbal⟩ := mem_ballotSubsets.mp hS
  exact norm_iterUpOp_chiVec_pos hbal (hcard.trans (min_le_left _ _)) (by omega)

/-! ### 4. Complete Orthogonal and Orthonormal Eigenvector Basis of the Slice -/

/-- Unnormalized Srinivasan–Filmus basis vector $P^{\uparrow}_{n, |S|, k} \chi_{n, S}$ in
`Space (Fin n) k`. -/
noncomputable def unnormSliceBasisVec (n k : ℕ) (S : Finset (Fin n)) : Space (Fin n) k :=
  iterUpOp #S k (chiVec S)

/-- Definitional unfolding of `unnormSliceBasisVec`. -/
theorem unnormSliceBasisVec_def (n k : ℕ) (S : Finset (Fin n)) :
    unnormSliceBasisVec n k S = iterUpOp #S k (chiVec S) := by rfl

/-- Last-coordinate expression for `unnormSliceBasisVec (n + 1) k (liftFinset S)`. -/
theorem unnormSliceBasisVec_liftFinset (n k : ℕ) (S : Finset (Fin n)) :
    unnormSliceBasisVec (n + 1) k (liftFinset S) = iterUpOp #S k (embedLastZero (chiVec S)) := by
  rw [unnormSliceBasisVec_def, ← iterUpOp_chiVecAux (liftFinset S) (card_liftFinset S),
    chiVecAux_liftFinset S rfl, ← chiVec_def]

@[simp] theorem projLastZero_unnormSliceBasisVec_liftFinset (n k : ℕ) (S : Finset (Fin n)) :
    projLastZero (unnormSliceBasisVec (n + 1) k (liftFinset S)) = unnormSliceBasisVec n k S := by
  rw [unnormSliceBasisVec_liftFinset, projLastZero_iterUpOp_embedLastZero, unnormSliceBasisVec_def]

@[simp] theorem projLastOne_unnormSliceBasisVec_succ_liftFinset (n k : ℕ) (S : Finset (Fin n)) :
    projLastOne (unnormSliceBasisVec (n + 1) (k + 1) (liftFinset S)) =
      ((k + 1 - #S : ℕ) : ℝ) • unnormSliceBasisVec n k S := by
  rw [unnormSliceBasisVec_liftFinset, projLastOne_iterUpOp_succ_embedLastZero,
    unnormSliceBasisVec_def]

/-- Last-coordinate expression for
`unnormSliceBasisVec (n + 1) k (insert (Fin.last n) (liftFinset S))`. -/
theorem unnormSliceBasisVec_insert_last_liftFinset (n k : ℕ) (S : Finset (Fin n)) :
    unnormSliceBasisVec (n + 1) k (insert (Fin.last n) (liftFinset S)) =
      iterUpOp (#S + 1) k
        ((-(((n : ℝ) - 2 * (#S : ℝ))⁻¹)) • embedLastZero (upOp #S (chiVec S)) +
          embedLastOne (chiVec S)) := by
  have hcard : #(insert (Fin.last n) (liftFinset S)) = #S + 1 := by
    rw [card_insert_of_notMem (last_notMem_liftFinset S), card_liftFinset]
  rw [unnormSliceBasisVec_def, ← iterUpOp_chiVecAux _ hcard,
    chiVecAux_insert_last_liftFinset S rfl, ← chiVec_def]

/-- Squared $\ell_2$ norm of `unnormSliceBasisVec n k S` for `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`. -/
theorem norm_unnormSliceBasisVec_sq {n k : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)}
    (hS : S ∈ ballotSubsets n (min k (n - k))) :
    ‖unnormSliceBasisVec n k S‖ ^ 2 =
      (((n - 2 * #S).factorial * (k - #S).factorial : ℝ) /
        ((n - k - #S).factorial : ℝ)) * ballotNormSq S :=
  norm_iterUpOp_chiVec_sq_of_mem_ballotSubsets hkn hS

/-- Strict positivity of `‖unnormSliceBasisVec n k S‖` for `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`. -/
theorem norm_unnormSliceBasisVec_pos {n k : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)}
    (hS : S ∈ ballotSubsets n (min k (n - k))) : 0 < ‖unnormSliceBasisVec n k S‖ :=
  norm_iterUpOp_chiVec_pos_of_mem_ballotSubsets hkn hS

/-- Every `S ∈ ballotSubsets n (min k (n - k))` with `k ≤ n` defines a nonzero vector
`unnormSliceBasisVec n k S ≠ 0`. -/
theorem unnormSliceBasisVec_ne_zero {n k : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)}
    (hS : S ∈ ballotSubsets n (min k (n - k))) : unnormSliceBasisVec n k S ≠ 0 :=
  norm_pos_iff.mp (norm_unnormSliceBasisVec_pos hkn hS)

/-- Eigenvalue action of `veeOp k` on `unnormSliceBasisVec n k S` for ballot-admissible `S`. -/
theorem veeOp_unnormSliceBasisVec {n k : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) :
    veeOp k (unnormSliceBasisVec n k S) =
      (((n : ℝ) - k - #S + 1) * ((k : ℝ) - #S)) • unnormSliceBasisVec n k S := by
  simpa [unnormSliceBasisVec_def, Fintype.card_fin] using
    veeOp_iterUpOp_of_downOp_eq_zero (α := Fin n) k (downOp_chiVec_eq_zero hS)

/-- Eigenvalue action of `wedgeOp k` on `unnormSliceBasisVec n k S` for ballot-admissible `S`. -/
theorem wedgeOp_unnormSliceBasisVec {n k : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) :
    wedgeOp k (unnormSliceBasisVec n k S) =
      (((n : ℝ) - k - #S) * ((k : ℝ) - #S + 1)) • unnormSliceBasisVec n k S := by
  simpa [unnormSliceBasisVec_def, Fintype.card_fin] using
    wedgeOp_iterUpOp_of_downOp_eq_zero (α := Fin n) k (downOp_chiVec_eq_zero hS)

/-- Eigenvalue action of the Johnson graph adjacency operator `johnsonAdjOp k` on
`unnormSliceBasisVec n k S` for every ballot-admissible subset `S`. -/
theorem johnsonAdjOp_unnormSliceBasisVec {n k : ℕ} (S : Finset (Fin n)) (hS : IsBallotSet S) :
    johnsonAdjOp k (unnormSliceBasisVec n k S) =
      (((n : ℝ) - k - #S + 1) * ((k : ℝ) - #S) - k) • unnormSliceBasisVec n k S := by
  simpa [unnormSliceBasisVec_def, Fintype.card_fin] using
    johnsonAdjOp_iterUpOp_of_downOp_eq_zero (α := Fin n) k (downOp_chiVec_eq_zero hS)

/-- Any two distinct ballot-admissible subsets `S₁ ≠ S₂` determine orthogonal lifted vectors
`unnormSliceBasisVec n k S₁` and `unnormSliceBasisVec n k S₂` at every slice level `k`. -/
theorem inner_unnormSliceBasisVec_eq_zero {n k : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hS₁ : IsBallotSet S₁) (hS₂ : IsBallotSet S₂) (hne : S₁ ≠ S₂) :
    ⟪unnormSliceBasisVec n k S₁, unnormSliceBasisVec n k S₂⟫ = 0 := by
  rw [unnormSliceBasisVec_def, unnormSliceBasisVec_def]
  by_cases hcard : #S₁ = #S₂
  · rw [← iterUpOp_chiVecAux S₂ hcard.symm, chiVec_def]
    exact inner_iterUpOp_eq_zero k (inner_chiVecAux_eq_zero rfl hcard.symm hS₁ hS₂ hne)
      (downOp_chiVecAux_eq_zero rfl hS₁)
  · have h2₁ := two_mul_card_le_of_isBallotSet hS₁
    have h2₂ := two_mul_card_le_of_isBallotSet hS₂
    exact inner_iterUpOp_eq_zero_of_ne k hcard (by simp [Fintype.card_fin]; omega)
      (downOp_chiVec_eq_zero hS₁) (downOp_chiVec_eq_zero hS₂)

/-- Pairwise orthogonality of `unnormSliceBasisVec n k` across `ballotSubsets n (min k (n - k))`. -/
theorem pairwise_orthogonal_unnormSliceBasisVec {n k : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hS₁ : S₁ ∈ ballotSubsets n (min k (n - k)))
    (hS₂ : S₂ ∈ ballotSubsets n (min k (n - k))) (hne : S₁ ≠ S₂) :
    ⟪unnormSliceBasisVec n k S₁, unnormSliceBasisVec n k S₂⟫ = 0 :=
  inner_unnormSliceBasisVec_eq_zero (mem_ballotSubsets.mp hS₁).2 (mem_ballotSubsets.mp hS₂).2 hne

/-- Normalized Srinivasan–Filmus basis vector
$\|P^{\uparrow}_{n, |S|, k} \chi_{n, S}\|_2^{-1} P^{\uparrow}_{n, |S|, k} \chi_{n, S}$ in
`Space (Fin n) k`. -/
noncomputable def sliceBasisVec (n k : ℕ) (S : Finset (Fin n)) : Space (Fin n) k :=
  (‖unnormSliceBasisVec n k S‖⁻¹) • unnormSliceBasisVec n k S

/-- Definitional unfolding of `sliceBasisVec`. -/
theorem sliceBasisVec_def (n k : ℕ) (S : Finset (Fin n)) :
    sliceBasisVec n k S = (‖unnormSliceBasisVec n k S‖⁻¹) • unnormSliceBasisVec n k S := by rfl

/-- Unit-norm property of `sliceBasisVec n k S` for `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`. -/
theorem norm_sliceBasisVec {n k : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)}
    (hS : S ∈ ballotSubsets n (min k (n - k))) : ‖sliceBasisVec n k S‖ = 1 := by
  have hpos := norm_unnormSliceBasisVec_pos hkn hS
  rw [sliceBasisVec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Non-vanishing of `sliceBasisVec n k S` for `k ≤ n` and
`S ∈ ballotSubsets n (min k (n - k))`. -/
theorem sliceBasisVec_ne_zero {n k : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)}
    (hS : S ∈ ballotSubsets n (min k (n - k))) : sliceBasisVec n k S ≠ 0 := by
  intro h0; have h1 := norm_sliceBasisVec hkn hS; rw [h0, norm_zero] at h1; norm_num at h1

/-- Eigenvalue action of `veeOp k` on `sliceBasisVec n k S` for ballot-admissible `S`. -/
theorem veeOp_sliceBasisVec {n k : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) :
    veeOp k (sliceBasisVec n k S) =
      (((n : ℝ) - k - #S + 1) * ((k : ℝ) - #S)) • sliceBasisVec n k S := by
  rw [sliceBasisVec_def, map_smul, veeOp_unnormSliceBasisVec hS, smul_comm]

/-- Eigenvalue action of `wedgeOp k` on `sliceBasisVec n k S` for ballot-admissible `S`. -/
theorem wedgeOp_sliceBasisVec {n k : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) :
    wedgeOp k (sliceBasisVec n k S) =
      (((n : ℝ) - k - #S) * ((k : ℝ) - #S + 1)) • sliceBasisVec n k S := by
  rw [sliceBasisVec_def, map_smul, wedgeOp_unnormSliceBasisVec hS, smul_comm]

/-- Eigenvalue action of `johnsonAdjOp k` on `sliceBasisVec n k S` for ballot-admissible `S`. -/
theorem johnsonAdjOp_sliceBasisVec {n k : ℕ} (S : Finset (Fin n)) (hS : IsBallotSet S) :
    johnsonAdjOp k (sliceBasisVec n k S) =
      (((n : ℝ) - k - #S + 1) * ((k : ℝ) - #S) - k) • sliceBasisVec n k S := by
  rw [sliceBasisVec_def, map_smul, johnsonAdjOp_unnormSliceBasisVec S hS, smul_comm]

/-- Pairwise orthogonality of `sliceBasisVec n k` for distinct ballot-admissible subsets. -/
theorem inner_sliceBasisVec_eq_zero {n k : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hS₁ : IsBallotSet S₁) (hS₂ : IsBallotSet S₂) (hne : S₁ ≠ S₂) :
    ⟪sliceBasisVec n k S₁, sliceBasisVec n k S₂⟫ = 0 := by
  rw [sliceBasisVec_def, sliceBasisVec_def, inner_smul_left, inner_smul_right,
    inner_unnormSliceBasisVec_eq_zero hS₁ hS₂ hne]; simp

/-- Orthonormality of the normalized Srinivasan–Filmus family `sliceBasisVec n k` indexed by
`ballotSubsets n (min k (n - k))` for `k ≤ n`. -/
theorem orthonormal_sliceBasisVec {n k : ℕ} (hkn : k ≤ n) :
    Orthonormal ℝ (fun S : {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))} ↦
      sliceBasisVec n k S.1) :=
  ⟨fun S ↦ norm_sliceBasisVec hkn S.2, fun S₁ S₂ hne ↦
    inner_sliceBasisVec_eq_zero (mem_ballotSubsets.mp S₁.2).2
      (mem_ballotSubsets.mp S₂.2).2 (Subtype.coe_ne_coe.mpr hne)⟩

/-- Linear independence of the unnormalized Srinivasan–Filmus family `unnormSliceBasisVec n k`
indexed by `ballotSubsets n (min k (n - k))` for `k ≤ n`. -/
theorem linearIndependent_unnormSliceBasisVec {n k : ℕ} (hkn : k ≤ n) :
    LinearIndependent ℝ (fun S : {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))} ↦
      unnormSliceBasisVec n k S.1) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun S ↦ unnormSliceBasisVec_ne_zero hkn S.2)
    (fun S₁ S₂ hne ↦ pairwise_orthogonal_unnormSliceBasisVec S₁.2 S₂.2 (Subtype.coe_ne_coe.mpr hne))

/-- Dimension match between `ballotSubsets n (min k (n - k))` and `Space (Fin n) k` for `k ≤ n`. -/
theorem card_ballotSubsets_min_eq_finrank {n k : ℕ} (hkn : k ≤ n) :
    Fintype.card {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))} =
      Module.finrank ℝ (Space (Fin n) k) := by
  rw [Fintype.card_coe, card_ballotSubsets_min hkn, finrank_euclideanSpace, card_slice,
    Fintype.card_fin]

/-- Complete `Module.Basis` of `Space (Fin n) k` formed by the unnormalized eigenvectors
`unnormSliceBasisVec n k S` indexed by `ballotSubsets n (min k (n - k))` for `k ≤ n`. -/
noncomputable def unnormSliceBasis {n k : ℕ} (hkn : k ≤ n) :
    Module.Basis {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))} ℝ (Space (Fin n) k) :=
  basisOfLinearIndependentOfCardEqFinrank' _
    (linearIndependent_unnormSliceBasisVec hkn) (card_ballotSubsets_min_eq_finrank hkn)

@[simp] theorem unnormSliceBasis_apply {n k : ℕ} (hkn : k ≤ n)
    (S : {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))}) :
    unnormSliceBasis hkn S = unnormSliceBasisVec n k S.1 := by simp [unnormSliceBasis]

/-- Complete `OrthonormalBasis` of `Space (Fin n) k` formed by the normalized Srinivasan–Filmus
eigenvectors `sliceBasisVec n k S` indexed by `ballotSubsets n (min k (n - k))` for `k ≤ n`. -/
noncomputable def sliceOrthonormalBasis {n k : ℕ} (hkn : k ≤ n) :
    OrthonormalBasis {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))} ℝ
      (Space (Fin n) k) :=
  (basisOfLinearIndependentOfCardEqFinrank' _
    (orthonormal_sliceBasisVec hkn).linearIndependent
    (card_ballotSubsets_min_eq_finrank hkn)).toOrthonormalBasis
    (by simpa using orthonormal_sliceBasisVec hkn)

@[simp] theorem sliceOrthonormalBasis_apply {n k : ℕ} (hkn : k ≤ n)
    (S : {S : Finset (Fin n) // S ∈ ballotSubsets n (min k (n - k))}) :
    sliceOrthonormalBasis hkn S = sliceBasisVec n k S.1 := by simp [sliceOrthonormalBasis]

end Papers.arxiv_2111_03213
