module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Máté Matolcsi, Mihály Weiner, "A rigidity
   property of complete systems of mutually unbiased bases", arXiv:2112.00090 (v1),
   https://arxiv.org/abs/2112.00090, DOI: https://doi.org/10.1142/S1230161221500128. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00090.TraceInequality
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Gram Matrices, Orthogonality Edge Bounds, and the Traceless Projection

Formalizes the Gram-matrix and Hilbert–Schmidt (Frobenius) projection estimates for a family of
`n = d(d + 1)` unit vectors `b : Fin n → ℂ^d` whose pairwise inner-product squared moduli lie in
`{0, 1 / d}`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2112_00090.injective_of_unit_of_inner_sq_eq`: distinctness of unit vectors in
  `ℂ^d` (`2 ≤ d`) with inner-product squared moduli in `{0, 1 / d}`.
- `Papers.arxiv_2112_00090.rank_gram_le`: rank bound `(Matrix.gram ℂ b).rank ≤ d` for the
  canonical Mathlib Gram matrix `Matrix.gram ℂ b`.
- `Papers.arxiv_2112_00090.orthogonalityEdgeCount_le_of_sq`,
  `Papers.arxiv_2112_00090.orthogonalityEdgeCount_le`: the upper bound
  `|E(G)| ≤ (d + 1) * choose d 2` on the orthogonality graph.
- `Papers.arxiv_2112_00090.tracelessRankOneMatrix`: the traceless Hermitian operator
  `X_v = |v⟩⟨v| - (1/d) I` built from `Matrix.vecMulVec v.ofLp (star v.ofLp)`, together with the
  Frobenius inner-product identity `frobenius_inner_tracelessRankOneMatrix`.
- `Papers.arxiv_2112_00090.hsGramMatrix`: the Frobenius Gram matrix `K̃ = Matrix.gram ℂ (X ∘ b)`,
  its Hermiticity, positive semidefiniteness, and rank bound `rk(K̃) ≤ d^2 - 1`.
- `Papers.arxiv_2112_00090.orthogonalityEdgeCount_eq_and_hsGramMatrix_proj_of_sq`,
  `Papers.arxiv_2112_00090.orthogonalityEdgeCount_eq_and_hsGramMatrix_proj`: exact edge count
  `|E(G)| = (d + 1) * choose d 2` and proof that `K̃` is an orthogonal projection
  (`IsStarProjection`) of rank `d^2 - 1`.

## Source correspondence

- `main.tex` (`arXiv:2112.00090v1`):
  - Section 2: `rank_gram_le`,
    `orthogonalityEdgeCount_le_of_sq`, `orthogonalityEdgeCount_le`.
  - Section 2: `tracelessRankOneMatrix`,
    `frobenius_inner_tracelessRankOneMatrix`, `hsGramMatrix`.
  - Section 2 (unlabelled Lemma after  and `\eqref{in2}`):
    `orthogonalityEdgeCount_eq_and_hsGramMatrix_proj_of_sq`,
    `orthogonalityEdgeCount_eq_and_hsGramMatrix_proj`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2112_00090

/-- For `2 ≤ d`, unit vectors in `ℂ^d` whose distinct-index inner-product squared moduli lie in
`{0, 1 / d}` are pairwise distinct. -/
theorem injective_of_unit_of_inner_sq_eq {d n : ℕ} (hd : 2 ≤ d)
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹) :
    Function.Injective b := by
  intro j k hjk
  by_contra hne
  have h1 : ‖inner ℂ (b j) (b k)‖ ^ 2 = 1 := by
    rw [hjk, inner_self_eq_norm_sq_to_K, hb k]
    simp
  rcases hpair j k hne with h0 | hd_inv
  · linarith
  · have hd_gt : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hinv_lt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd_gt
    linarith

/-- The rank of the Gram matrix `Matrix.gram ℂ b` of vectors in `ℂ^d` is at most `d`. -/
theorem rank_gram_le {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    (Matrix.gram ℂ b).rank ≤ d := by
  have hfac := Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin d) ℂ) b
  dsimp at hfac
  set B : Matrix (Fin d) (Fin n) ℂ :=
    Matrix.of fun i j ↦ (EuclideanSpace.basisFun (Fin d) ℂ).repr (b j) i
  rw [hfac, Matrix.rank]
  have hrange : LinearMap.range (Bᴴ * B).mulVecLin ≤ LinearMap.range Bᴴ.mulVecLin := by
    intro y ⟨x, hx⟩
    refine ⟨B *ᵥ x, ?_⟩
    rw [← hx, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  calc
    Module.finrank ℂ (LinearMap.range (Bᴴ * B).mulVecLin)
      ≤ Module.finrank ℂ (LinearMap.range Bᴴ.mulVecLin) := Submodule.finrank_mono hrange
    _ ≤ Module.finrank ℂ (Fin d → ℂ) := LinearMap.finrank_range_le Bᴴ.mulVecLin
    _ = d := by simp

private lemma trace_gram_of_unit {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d))
    (hb : ∀ j, ‖b j‖ = 1) :
    (Matrix.trace (Matrix.gram ℂ b)).re = n := by
  simp only [Matrix.trace, Matrix.diag, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
  simp [hb]

private lemma trace_gram_mul_self {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    (Matrix.trace (Matrix.gram ℂ b * Matrix.gram ℂ b)).re =
      ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (b j) (b k)‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.gram_apply]
  have hterm : ∀ j k : Fin n,
      (inner ℂ (b j) (b k) * inner ℂ (b k) (b j)).re = ‖inner ℂ (b j) (b k)‖ ^ 2 := by
    intro j k
    rw [← inner_conj_symm (b k) (b j), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simp only [Complex.re_sum, hterm]

private lemma sum_double_orthogonalityGraph {d n : ℕ}
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (f : Fin n → Fin n → ℝ)
    (cDiag cAdj cUnb : ℝ)
    (hdiag : ∀ j, f j j = cDiag)
    (hadj : ∀ j k, (orthogonalityGraph b).Adj j k → f j k = cAdj)
    (hunb : ∀ j k, j ≠ k → ¬ (orthogonalityGraph b).Adj j k → f j k = cUnb) :
    ∑ j : Fin n, ∑ k : Fin n, f j k =
      (n : ℝ) * cDiag + 2 * (orthogonalityEdgeCount b : ℝ) * cAdj +
        ((n : ℝ) * (n : ℝ) - (n : ℝ) - 2 * (orthogonalityEdgeCount b : ℝ)) * cUnb := by
  classical
  let G := orthogonalityGraph b
  have hpt : ∀ j k : Fin n, f j k =
      (if j = k then cDiag else 0) +
      (if G.Adj j k then cAdj else 0) +
      (if j ≠ k ∧ ¬ G.Adj j k then cUnb else 0) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp [hdiag]
    · by_cases ha : G.Adj j k
      · simp [hjk, ha, hadj j k ha]
      · simp [hjk, ha, hunb j k hjk ha]
  simp_rw [hpt, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin n, ∑ k : Fin n, (if j = k then cDiag else 0) = (n : ℝ) * cDiag := by
    simp
  have s2_one : ∑ j : Fin n, ∑ k : Fin n, (if G.Adj j k then (1 : ℝ) else 0) =
      2 * (orthogonalityEdgeCount b : ℝ) := by
    have hrow : ∀ j : Fin n,
        ∑ k : Fin n, (if G.Adj j k then (1 : ℝ) else 0) = (G.degree j : ℝ) := by
      intro j
      rw [← G.card_neighborFinset_eq_degree]
      simp [SimpleGraph.neighborFinset]
    simp_rw [hrow, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [← orthogonalityEdgeCount_eq_card_edgeFinset b]
    push_cast
    ring
  have s2 : ∑ j : Fin n, ∑ k : Fin n, (if G.Adj j k then cAdj else 0) =
      2 * (orthogonalityEdgeCount b : ℝ) * cAdj := by
    have hscale : ∀ j k : Fin n,
        (if G.Adj j k then cAdj else 0) = (if G.Adj j k then (1 : ℝ) else 0) * cAdj := by
      intro j k
      split_ifs <;> simp
    simp_rw [hscale, ← Finset.sum_mul, s2_one]
  have s3 : ∑ j : Fin n, ∑ k : Fin n, (if j ≠ k ∧ ¬ G.Adj j k then cUnb else 0) =
      ((n : ℝ) * (n : ℝ) - (n : ℝ) - 2 * (orthogonalityEdgeCount b : ℝ)) * cUnb := by
    have hpt3 : ∀ j k : Fin n, (if j ≠ k ∧ ¬ G.Adj j k then cUnb else 0) =
        cUnb - (if j = k then cUnb else 0) - (if G.Adj j k then cUnb else 0) := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        simp
      · by_cases ha : G.Adj j k <;> simp [hjk, ha]
    simp_rw [hpt3, Finset.sum_sub_distrib]
    have sall : ∑ _j : Fin n, ∑ _k : Fin n, cUnb = (n : ℝ) * (n : ℝ) * cUnb := by
      simp [mul_assoc]
    have sdiag3 : ∑ j : Fin n, ∑ k : Fin n, (if j = k then cUnb else 0) = (n : ℝ) * cUnb := by
      simp
    have sadj3 : ∑ j : Fin n, ∑ k : Fin n, (if G.Adj j k then cUnb else 0) =
        2 * (orthogonalityEdgeCount b : ℝ) * cUnb := by
      have hscale : ∀ j k : Fin n,
          (if G.Adj j k then cUnb else 0) = (if G.Adj j k then (1 : ℝ) else 0) * cUnb := by
        intro j k
        split_ifs <;> simp
      simp_rw [hscale, ← Finset.sum_mul, s2_one]
    rw [sall, sdiag3, sadj3]
    ring
  rw [s1, s2, s3]

private lemma two_mul_choose_two_eq (d : ℕ) :
    2 * ((d + 1) * Nat.choose d 2) = (d + 1) * (d * (d - 1)) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
  calc
    2 * ((d + 1) * (d * (d - 1) / 2))
      = (d + 1) * (2 * (d * (d - 1) / 2)) := by ring
    _ = (d + 1) * (d * (d - 1)) := by rw [Nat.mul_div_cancel' heven]

/-- **Upper bound on orthogonality edges** (squared inner-product form): for `n = d(d + 1)` unit
vectors in `ℂ^d` (`0 < d`) whose distinct-index inner-product squared moduli lie in `{0, 1 / d}`,
the orthogonality graph has at most `(d + 1) * choose d 2` edges. -/
theorem orthogonalityEdgeCount_le_of_sq {d n : ℕ} (hd : 0 < d) (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹) :
    orthogonalityEdgeCount b ≤ (d + 1) * Nat.choose d 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hineq := trace_re_sq_le_rank_mul_trace_mul_self (Matrix.isHermitian_gram ℂ b)
  rw [trace_gram_of_unit b hb, trace_gram_mul_self b] at hineq
  have hsum : ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (b j) (b k)‖ ^ 2 =
      (n : ℝ) + ((n : ℝ) * (n : ℝ) - (n : ℝ) - 2 * (orthogonalityEdgeCount b : ℝ)) *
        (d : ℝ)⁻¹ := by
    rw [sum_double_orthogonalityGraph b (fun j k ↦ ‖inner ℂ (b j) (b k)‖ ^ 2)
      1 0 (d : ℝ)⁻¹]
    · ring
    · intro j
      rw [inner_self_eq_norm_sq_to_K, hb j]
      simp
    · intro j k hadj
      rw [orthogonalityGraph_adj] at hadj
      rw [hadj.2, norm_zero, sq, mul_zero]
    · intro j k hjk hnot
      rw [orthogonalityGraph_adj] at hnot
      have hne0 : inner ℂ (b j) (b k) ≠ 0 := fun hz ↦ hnot ⟨hjk, hz⟩
      rcases hpair j k hjk with h0 | hinv
      · exfalso
        exact hne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      · exact hinv
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (b j) (b k)‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hrk : ((Matrix.gram ℂ b).rank : ℝ) ≤ d := by exact_mod_cast rank_gram_le b
  have hstep : (n : ℝ) ^ 2 ≤
      (d : ℝ) * ((n : ℝ) +
        ((n : ℝ) * (n : ℝ) - (n : ℝ) - 2 * (orthogonalityEdgeCount b : ℝ)) * (d : ℝ)⁻¹) := by
    calc
      (n : ℝ) ^ 2
        ≤ ((Matrix.gram ℂ b).rank : ℝ) * ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (b j) (b k)‖ ^ 2 :=
          hineq
      _ ≤ (d : ℝ) * ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (b j) (b k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hrk hsum_nonneg
      _ = (d : ℝ) * ((n : ℝ) +
            ((n : ℝ) * (n : ℝ) - (n : ℝ) - 2 * (orthogonalityEdgeCount b : ℝ)) * (d : ℝ)⁻¹) := by
          rw [hsum]
  have hclear : (d : ℝ) * ((n : ℝ) +
      ((n : ℝ) * (n : ℝ) - (n : ℝ) - 2 * (orthogonalityEdgeCount b : ℝ)) * (d : ℝ)⁻¹) =
      (d : ℝ) * (n : ℝ) + (n : ℝ) * (n : ℝ) - (n : ℝ) - 2 * (orthogonalityEdgeCount b : ℝ) := by
    rw [mul_add, mul_comm _ ((d : ℝ)⁻¹), ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
    ring
  rw [hclear] at hstep
  subst hn
  push_cast at hstep
  have hboundR : 2 * (orthogonalityEdgeCount b : ℝ) ≤
      ((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) - 1)) := by
    linarith
  have hd1 : 1 ≤ d := hd
  have hboundN : 2 * orthogonalityEdgeCount b ≤ (d + 1) * (d * (d - 1)) := by
    have hcast : ((2 * orthogonalityEdgeCount b : ℕ) : ℝ) ≤
        (((d + 1) * (d * (d - 1)) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hd1]
      exact hboundR
    exact_mod_cast hcast
  rw [← two_mul_choose_two_eq d] at hboundN
  exact Nat.le_of_mul_le_mul_left hboundN (by omega)

/-- **Upper bound on orthogonality edges**: for `n = d(d + 1)` unit vectors in `ℂ^d` (`0 < d`)
such that any two distinct vectors are either orthogonal (`|⟪b_j, b_k⟫| = 0`) or unbiased
(`|⟪b_j, b_k⟫| = 1 / √d`), the orthogonality graph has at most `(d + 1) * choose d 2` edges. -/
theorem orthogonalityEdgeCount_le {d n : ℕ} (hd : 0 < d) (hn : n = d * (d + 1))
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ = 0 ∨ ‖inner ℂ (b j) (b k)‖ = 1 / Real.sqrt d) :
    orthogonalityEdgeCount b ≤ (d + 1) * Nat.choose d 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine orthogonalityEdgeCount_le_of_sq hd hn b hb fun j k hjk ↦ ?_
  rcases hpair j k hjk with h0 | hunb
  · left; simp [h0]
  · right; rw [hunb, one_div, inv_pow, Real.sq_sqrt hd_pos.le]

/-- For a unit vector `v ∈ ℂ^d`, the rank-one outer product `Matrix.vecMulVec v.ofLp (star v.ofLp)`
is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_vecMulVec_self {d : ℕ} {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) :
    IsStarProjection (Matrix.vecMulVec v.ofLp (star v.ofLp)) := by
  refine ⟨?_, ?_⟩
  · change Matrix.vecMulVec v.ofLp (star v.ofLp) * Matrix.vecMulVec v.ofLp (star v.ofLp) =
      Matrix.vecMulVec v.ofLp (star v.ofLp)
    ext r c
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hinner : ∑ k : Fin d, v k * star (v k) = inner ℂ v v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rfl
    calc
      ∑ k : Fin d, (v r * star (v k)) * (v k * star (v c))
        = v r * (∑ k : Fin d, v k * star (v k)) * star (v c) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = v r * inner ℂ v v * star (v c) := by rw [hinner]
      _ = v r * star (v c) := by
            rw [inner_self_eq_norm_sq_to_K, hv]
            simp
  · change (Matrix.vecMulVec v.ofLp (star v.ofLp))ᴴ = Matrix.vecMulVec v.ofLp (star v.ofLp)
    rw [Matrix.conjTranspose_vecMulVec, star_star]

/-- For a unit vector `v ∈ ℂ^d`, `Tr(|v⟩⟨v|) = 1`. -/
theorem trace_vecMulVec_self {d : ℕ} {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) :
    Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)) = 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  have hinner : ∑ i : Fin d, v i * star (v i) = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rfl
  rw [hinner, inner_self_eq_norm_sq_to_K, hv]
  simp

/-- For any two vectors `u, v ∈ ℂ^d`, `Tr(|u⟩⟨u| * |v⟩⟨v|) = |⟪u, v⟫|^2`. -/
theorem trace_vecMulVec_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    Matrix.trace (Matrix.vecMulVec u.ofLp (star u.ofLp) *
      Matrix.vecMulVec v.ofLp (star v.ofLp)) = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have h1 : ∑ r : Fin d, u r * star (v r) = inner ℂ v u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rfl
  have h2 : ∑ k : Fin d, v k * star (u k) = inner ℂ u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rfl
  calc
    ∑ r : Fin d, ∑ k : Fin d, (u r * star (u k)) * (v k * star (v r))
      = (∑ r : Fin d, u r * star (v r)) * (∑ k : Fin d, v k * star (u k)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = inner ℂ v u * inner ℂ u v := by rw [h1, h2]
    _ = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
          rw [← inner_conj_symm v u, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The traceless Hermitian operator `X_v = |v⟩⟨v| - (1/d) I` on `ℂ^d`. -/
noncomputable def tracelessRankOneMatrix {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec v.ofLp (star v.ofLp) - ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)

theorem tracelessRankOneMatrix_def {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    tracelessRankOneMatrix v =
      Matrix.vecMulVec v.ofLp (star v.ofLp) - ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rfl

@[simp]
theorem tracelessRankOneMatrix_apply {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (r c : Fin d) :
    tracelessRankOneMatrix v r c =
      v r * star (v c) - if r = c then (d : ℂ)⁻¹ else 0 := by
  simp [tracelessRankOneMatrix_def, Matrix.vecMulVec_apply, Matrix.one_apply]

/-- `tracelessRankOneMatrix v` is Hermitian. -/
theorem tracelessRankOneMatrix_isHermitian {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    (tracelessRankOneMatrix v).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, tracelessRankOneMatrix_apply,
    star_sub, star_mul, star_star]
  congr 1
  split_ifs with hcr hrc hrc
  · subst hcr; simp
  · exact False.elim (hrc hcr.symm)
  · exact False.elim (hcr hrc.symm)
  · simp

/-- For `0 < d` and a unit vector `v ∈ ℂ^d`, `Tr(X_v) = 0`. -/
theorem trace_tracelessRankOneMatrix {d : ℕ} (hd : 0 < d) {v : EuclideanSpace ℂ (Fin d)}
    (hv : ‖v‖ = 1) :
    Matrix.trace (tracelessRankOneMatrix v) = 0 := by
  rw [tracelessRankOneMatrix_def, Matrix.trace_sub, trace_vecMulVec_self hv, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [inv_mul_cancel₀ hd0, sub_self]

/-- **Hilbert–Schmidt inner product identity** (`eq:<X_jX_k>`): for unit vectors `u, v ∈ ℂ^d`
(`0 < d`), `Tr(X_u^* X_v) = |⟪u, v⟫|^2 - 1 / d`. -/
theorem trace_conjTranspose_mul_tracelessRankOneMatrix {d : ℕ} (hd : 0 < d)
    {u v : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Matrix.trace ((tracelessRankOneMatrix u)ᴴ * tracelessRankOneMatrix v) =
      ((‖inner ℂ u v‖ ^ 2 - (d : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [(tracelessRankOneMatrix_isHermitian u).eq, tracelessRankOneMatrix_def,
    tracelessRankOneMatrix_def]
  have hexp :
      (Matrix.vecMulVec u.ofLp (star u.ofLp) -
          ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
        (Matrix.vecMulVec v.ofLp (star v.ofLp) -
          ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.vecMulVec u.ofLp (star u.ofLp) * Matrix.vecMulVec v.ofLp (star v.ofLp) -
        ((d : ℂ)⁻¹) • Matrix.vecMulVec u.ofLp (star u.ofLp) -
        ((d : ℂ)⁻¹) • Matrix.vecMulVec v.ofLp (star v.ofLp) +
        (((d : ℂ)⁻¹) * ((d : ℂ)⁻¹)) • 1 := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, trace_vecMulVec_mul u v,
    Matrix.trace_smul, trace_vecMulVec_self hu, Matrix.trace_smul, trace_vecMulVec_self hv,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hinv : (d : ℂ)⁻¹ * (d : ℂ) = 1 := inv_mul_cancel₀ hd0
  simp only [smul_eq_mul]
  push_cast
  rw [mul_assoc, hinv, mul_one]
  ring

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius inner product identity** (`eq:<X_jX_k>`): for unit vectors `u, v ∈ ℂ^d` (`0 < d`),
the Frobenius inner product `⟪X_u, X_v⟫` equals `|⟪u, v⟫|^2 - 1 / d`. -/
theorem frobenius_inner_tracelessRankOneMatrix {d : ℕ} (hd : 0 < d)
    {u v : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℂ (tracelessRankOneMatrix u) (tracelessRankOneMatrix v) =
      ((‖inner ℂ u v‖ ^ 2 - (d : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  exact trace_conjTranspose_mul_tracelessRankOneMatrix hd hu hv

/-- The Hilbert–Schmidt (Frobenius) Gram matrix `K̃_{j,k} = ⟪X_j, X_k⟫_HS` of size `n × n`. -/
noncomputable def hsGramMatrix {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin n) (Fin n) ℂ :=
  open scoped Matrix.Norms.Frobenius in
  Matrix.gram ℂ (fun j ↦ tracelessRankOneMatrix (b j))

theorem hsGramMatrix_def {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    hsGramMatrix b =
      (open scoped Matrix.Norms.Frobenius in
      Matrix.gram ℂ (fun j ↦ tracelessRankOneMatrix (b j))) := by
  rfl

@[simp]
theorem hsGramMatrix_apply {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) (j k : Fin n) :
    hsGramMatrix b j k =
      Matrix.trace ((tracelessRankOneMatrix (b j))ᴴ * tracelessRankOneMatrix (b k)) := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsGramMatrix_def, Matrix.gram_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- For unit vectors `b : Fin n → ℂ^d` (`0 < d`), `K̃_{j,k} = |⟪b j, b k⟫|^2 - 1 / d`. -/
theorem hsGramMatrix_apply_of_unit {d n : ℕ} (hd : 0 < d)
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1) (j k : Fin n) :
    hsGramMatrix b j k = ((‖inner ℂ (b j) (b k)‖ ^ 2 - (d : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [hsGramMatrix_apply, trace_conjTranspose_mul_tracelessRankOneMatrix hd (hb j) (hb k)]

/-- The Hilbert–Schmidt Gram matrix `hsGramMatrix b` is Hermitian. -/
theorem hsGramMatrix_isHermitian {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    (hsGramMatrix b).IsHermitian := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsGramMatrix_def]
  exact Matrix.isHermitian_gram ℂ (fun j ↦ tracelessRankOneMatrix (b j))

open scoped ComplexOrder in
/-- The Hilbert–Schmidt Gram matrix `hsGramMatrix b` is positive semidefinite. -/
theorem hsGramMatrix_posSemidef {d n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin d)) :
    (hsGramMatrix b).PosSemidef := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsGramMatrix_def]
  exact Matrix.posSemidef_gram ℂ (fun j ↦ tracelessRankOneMatrix (b j))

/-- Because every `X_j` lies in the `(d^2 - 1)`-dimensional subspace of traceless `d × d`
complex matrices, `rk(K̃) ≤ d^2 - 1`. -/
theorem rank_hsGramMatrix_le {d n : ℕ} (hd : 0 < d) (b : Fin n → EuclideanSpace ℂ (Fin d))
    (hb : ∀ j, ‖b j‖ = 1) :
    (hsGramMatrix b).rank ≤ d ^ 2 - 1 := by
  let trMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ := Matrix.traceLinearMap (Fin d) ℂ ℂ
  have hsurj : LinearMap.range trMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ c, ?_⟩
    simp [trMap]
  have hker_dim : Module.finrank ℂ (LinearMap.ker trMap) = d ^ 2 - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker trMap
    have hrange1 : Module.finrank ℂ (LinearMap.range trMap) = 1 := by
      rw [hsurj, finrank_top, Module.finrank_self]
    have hdom : Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) = d ^ 2 := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, sq]
    omega
  let T : (Fin n → ℂ) →ₗ[ℂ] LinearMap.ker trMap :=
    { toFun := fun v ↦
        ∑ j : Fin n, v j • ⟨tracelessRankOneMatrix (b j), trace_tracelessRankOneMatrix hd (hb j)⟩
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hker_le : LinearMap.ker T ≤ LinearMap.ker (hsGramMatrix b).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hmat0 : (∑ k : Fin n, v k • tracelessRankOneMatrix (b k)) = 0 := by
      have hcoe := congr_arg Subtype.val hv
      simpa [T] using hcoe
    ext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hsGramMatrix_apply,
      Pi.zero_apply]
    have hsum_tr :
        ∑ k : Fin n, Matrix.trace ((tracelessRankOneMatrix (b j))ᴴ * tracelessRankOneMatrix (b k)) *
          v k =
        Matrix.trace ((tracelessRankOneMatrix (b j))ᴴ *
          ∑ k : Fin n, v k • tracelessRankOneMatrix (b k)) := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rw [hsum_tr, hmat0, Matrix.mul_zero, Matrix.trace_zero]
  have hrk1 := LinearMap.finrank_range_add_finrank_ker (hsGramMatrix b).mulVecLin
  have hrk2 := LinearMap.finrank_range_add_finrank_ker T
  have hker_mono := Submodule.finrank_mono hker_le
  have hrange_le : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (LinearMap.ker trMap) :=
    Submodule.finrank_le (LinearMap.range T)
  rw [Matrix.rank]
  omega

private lemma trace_hsGramMatrix_of_unit {d n : ℕ} (hd : 0 < d)
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1) :
    (Matrix.trace (hsGramMatrix b)).re = (n : ℝ) * (1 - (d : ℝ)⁻¹) := by
  simp only [Matrix.trace, Matrix.diag, hsGramMatrix_apply_of_unit hd b hb, Complex.re_sum,
    Complex.ofReal_re]
  have hdiag : ∀ j : Fin n, ‖inner ℂ (b j) (b j)‖ ^ 2 - (d : ℝ)⁻¹ = 1 - (d : ℝ)⁻¹ := by
    intro j
    rw [inner_self_eq_norm_sq_to_K, hb j]
    simp
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma trace_hsGramMatrix_mul_self {d n : ℕ} (hd : 0 < d)
    (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹) :
    (Matrix.trace (hsGramMatrix b * hsGramMatrix b)).re =
      (n : ℝ) * (1 - (d : ℝ)⁻¹) ^ 2 +
        2 * (orthogonalityEdgeCount b : ℝ) * ((d : ℝ)⁻¹) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsGramMatrix_apply_of_unit hd b hb]
  have hsymm : ∀ j k : Fin n,
      (((‖inner ℂ (b j) (b k)‖ ^ 2 - (d : ℝ)⁻¹ : ℝ) : ℂ) *
        ((‖inner ℂ (b k) (b j)‖ ^ 2 - (d : ℝ)⁻¹ : ℝ) : ℂ)).re =
      (‖inner ℂ (b j) (b k)‖ ^ 2 - (d : ℝ)⁻¹) ^ 2 := by
    intro j k
    rw [← inner_conj_symm (b j) (b k), Complex.norm_conj]
    norm_cast
    ring
  simp only [Complex.re_sum, hsymm]
  rw [sum_double_orthogonalityGraph b
    (fun j k ↦ (‖inner ℂ (b j) (b k)‖ ^ 2 - (d : ℝ)⁻¹) ^ 2)
    ((1 - (d : ℝ)⁻¹) ^ 2) (((d : ℝ)⁻¹) ^ 2) 0]
  · ring
  · intro j
    rw [inner_self_eq_norm_sq_to_K, hb j]
    simp
  · intro j k hadj
    rw [orthogonalityGraph_adj] at hadj
    rw [hadj.2, norm_zero]
    ring
  · intro j k hjk hnot
    rw [orthogonalityGraph_adj] at hnot
    have hne0 : inner ℂ (b j) (b k) ≠ 0 := fun hz ↦ hnot ⟨hjk, hz⟩
    rcases hpair j k hjk with h0 | hinv
    · exfalso
      exact hne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · rw [hinv, sub_self, sq, mul_zero]

private lemma trace_re_eq_rank_of_isStarProjection {m : Type*} [Fintype m]
    {P : Matrix m m ℂ} (hP : IsStarProjection P) :
    (Matrix.trace P).re = P.rank := by
  classical
  have hH : P.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hP.isSelfAdjoint
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ)
  set D : Matrix m m ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have h1 : (U * D * star U) * (U * D * star U) = U * D * star U := by
    simpa only [← hspec] using hP.isIdempotentElem.eq
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hmul : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
    calc
      (U * D * star U) * (U * D * star U)
        = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul] at h1
  have h2 := congr_arg (fun M ↦ star U * M * U) h1
  have hD2 : D * D = D := by
    calc
      D * D = (star U * U) * (D * D) * (star U * U) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = star U * (U * (D * D) * star U) * U := by simp only [Matrix.mul_assoc]
      _ = star U * (U * D * star U) * U := by rw [h2]
      _ = (star U * U) * D * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have heig01 : ∀ i : m, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have hcell := congr_arg (fun M ↦ M i i) hD2
    dsimp [D] at hcell
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply] at hcell
    have hr : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i :=
      Complex.ofReal_injective (by push_cast; exact hcell)
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  simp only [Complex.re_sum]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases heig01 i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Exact edge count and Hilbert–Schmidt projection characterization** (squared form):
for `n = d(d + 1)` unit vectors in `ℂ^d` (`0 < d`) whose distinct-index inner-product squared moduli
lie in `{0, 1 / d}`, the orthogonality graph has `(d + 1) * choose d 2` edges and `hsGramMatrix b`
is an orthogonal projection (`IsStarProjection`) of rank `d^2 - 1`. -/
theorem orthogonalityEdgeCount_eq_and_hsGramMatrix_proj_of_sq {d n : ℕ} (hd : 0 < d)
    (hn : n = d * (d + 1)) (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ ^ 2 = 0 ∨ ‖inner ℂ (b j) (b k)‖ ^ 2 = (d : ℝ)⁻¹) :
    orthogonalityEdgeCount b = (d + 1) * Nat.choose d 2 ∧
      IsStarProjection (hsGramMatrix b) ∧
      (hsGramMatrix b).rank = d ^ 2 - 1 := by
  have hupper := orthogonalityEdgeCount_le_of_sq hd hn b hb hpair
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · obtain rfl : d = 1 := hd1.symm
    have hedge : orthogonalityEdgeCount b = 0 := by
      simpa using hupper
    have hmat0 : hsGramMatrix b = 0 := by
      classical
      have hedge0 : #(orthogonalityGraph b).edgeFinset = 0 := by
        rw [← orthogonalityEdgeCount_eq_card_edgeFinset b, hedge]
      have hbot : orthogonalityGraph b = ⊥ :=
        SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hedge0)
      ext j k
      rw [hsGramMatrix_apply_of_unit Nat.one_pos b hb j k, Matrix.zero_apply]
      by_cases hjk : j = k
      · subst hjk
        rw [inner_self_eq_norm_sq_to_K, hb j]
        simp
      · have hnot : ¬ (orthogonalityGraph b).Adj j k := by
          rw [hbot]
          simp
        rw [orthogonalityGraph_adj] at hnot
        have hne0 : inner ℂ (b j) (b k) ≠ 0 := fun hz ↦ hnot ⟨hjk, hz⟩
        rcases hpair j k hjk with h0 | h1
        · exfalso
          exact hne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        · rw [h1]
          simp
    refine ⟨by simp [hedge], ?_, ?_⟩
    · rw [hmat0]
      exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩
    · rw [hmat0, Matrix.rank_zero]
      norm_num
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd1_sq : 1 ≤ d ^ 2 := by nlinarith
    have hd2_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hd2_sub_pos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    have hnR : (n : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
      rw [hn]
      push_cast
      ring
    have hspec_ineq := trace_re_sq_le_rank_mul_trace_mul_self (hsGramMatrix_isHermitian b)
    rw [trace_hsGramMatrix_of_unit hd b hb, trace_hsGramMatrix_mul_self hd b hb hpair] at hspec_ineq
    set S : ℝ := (n : ℝ) * (1 - (d : ℝ)⁻¹) ^ 2 +
      2 * (orthogonalityEdgeCount b : ℝ) * ((d : ℝ)⁻¹) ^ 2
    have hS_pos : 0 < S := by
      have hn_pos : (0 : ℝ) < n := by
        rw [hn]
        positivity
      have h1d_pos : 0 < 1 - (d : ℝ)⁻¹ := by
        have hinv_lt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have h2_nonneg : 0 ≤ 2 * (orthogonalityEdgeCount b : ℝ) * ((d : ℝ)⁻¹) ^ 2 := by positivity
      have h1_pos : 0 < (n : ℝ) * (1 - (d : ℝ)⁻¹) ^ 2 := mul_pos hn_pos (sq_pos_of_pos h1d_pos)
      linarith
    have hrk_le : ((hsGramMatrix b).rank : ℝ) ≤ ((d ^ 2 - 1 : ℕ) : ℝ) := by
      exact_mod_cast rank_hsGramMatrix_le hd b hb
    have hcast_d2 : (((d ^ 2 - 1 : ℕ) : ℝ)) = (d : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub hd1_sq]
      push_cast
      ring
    have hstep : ((n : ℝ) * (1 - (d : ℝ)⁻¹)) ^ 2 ≤ ((d : ℝ) ^ 2 - 1) * S := by
      calc
        ((n : ℝ) * (1 - (d : ℝ)⁻¹)) ^ 2
          ≤ ((hsGramMatrix b).rank : ℝ) * S := hspec_ineq
        _ ≤ ((d ^ 2 - 1 : ℕ) : ℝ) * S := mul_le_mul_of_nonneg_right hrk_le hS_pos.le
        _ = ((d : ℝ) ^ 2 - 1) * S := by rw [hcast_d2]
    have hmul_d2 :
        ((n : ℝ) * (1 - (d : ℝ)⁻¹)) ^ 2 * (d : ℝ) ^ 2 ≤
          ((d : ℝ) ^ 2 - 1) * S * (d : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
    have hlhs_eq : ((n : ℝ) * (1 - (d : ℝ)⁻¹)) ^ 2 * (d : ℝ) ^ 2 =
        ((d : ℝ) ^ 2 - 1) * (((d : ℝ) ^ 2 - 1) * (d : ℝ) ^ 2) := by
      rw [hnR]
      field_simp
      ring
    have hrhs_eq : ((d : ℝ) ^ 2 - 1) * S * (d : ℝ) ^ 2 =
        ((d : ℝ) ^ 2 - 1) *
          ((d : ℝ) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) - 1) + 2 * (orthogonalityEdgeCount b : ℝ)) := by
      dsimp [S]
      rw [hnR]
      field_simp
      ring
    rw [hlhs_eq, hrhs_eq] at hmul_d2
    have hcancel := le_of_mul_le_mul_left hmul_d2 hd2_sub_pos
    have hlowerR : (d : ℝ) * ((d : ℝ) ^ 2 - 1) ≤ 2 * (orthogonalityEdgeCount b : ℝ) := by
      linarith
    have hlowerN : (d + 1) * (d * (d - 1)) ≤ 2 * orthogonalityEdgeCount b := by
      have hcast : (((d + 1) * (d * (d - 1)) : ℕ) : ℝ) ≤
          ((2 * orthogonalityEdgeCount b : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
        linarith
      exact_mod_cast hcast
    rw [← two_mul_choose_two_eq d] at hlowerN
    have hlower : (d + 1) * Nat.choose d 2 ≤ orthogonalityEdgeCount b :=
      Nat.le_of_mul_le_mul_left hlowerN (by omega)
    have hedge : orthogonalityEdgeCount b = (d + 1) * Nat.choose d 2 := le_antisymm hupper hlower
    have htwoE : (2 * (orthogonalityEdgeCount b : ℝ)) = (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by
      have h2 : 2 * orthogonalityEdgeCount b = (d + 1) * (d * (d - 1)) := by
        rw [hedge, two_mul_choose_two_eq]
      have hcast : ((2 * orthogonalityEdgeCount b : ℕ) : ℝ) =
          (((d + 1) * (d * (d - 1)) : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hcast
      linarith
    have heq_main : ((n : ℝ) * (1 - (d : ℝ)⁻¹)) ^ 2 = ((d : ℝ) ^ 2 - 1) * S := by
      have h1 : ((n : ℝ) * (1 - (d : ℝ)⁻¹)) ^ 2 * (d : ℝ) ^ 2 =
          ((d : ℝ) ^ 2 - 1) * S * (d : ℝ) ^ 2 := by
        rw [hlhs_eq, hrhs_eq, htwoE]
        ring
      exact mul_right_cancel₀ (pow_ne_zero 2 hd_pos.ne') h1
    have hrk_real : ((hsGramMatrix b).rank : ℝ) = (d : ℝ) ^ 2 - 1 := by
      have hle1 : ((hsGramMatrix b).rank : ℝ) * S ≤ ((d : ℝ) ^ 2 - 1) * S :=
        mul_le_mul_of_nonneg_right (by rw [← hcast_d2]; exact hrk_le) hS_pos.le
      have hge1 : ((d : ℝ) ^ 2 - 1) * S ≤ ((hsGramMatrix b).rank : ℝ) * S := by
        rw [← heq_main]
        exact hspec_ineq
      exact mul_right_cancel₀ hS_pos.ne' (le_antisymm hle1 hge1)
    have hrk : (hsGramMatrix b).rank = d ^ 2 - 1 := by
      have hcast : ((hsGramMatrix b).rank : ℝ) = ((d ^ 2 - 1 : ℕ) : ℝ) := by
        rw [hrk_real, hcast_d2]
      exact_mod_cast hcast
    have heq_spec :
        (Matrix.trace (hsGramMatrix b)).re ^ 2 =
          ((hsGramMatrix b).rank : ℝ) *
            (Matrix.trace (hsGramMatrix b * hsGramMatrix b)).re := by
      rw [trace_hsGramMatrix_of_unit hd b hb, trace_hsGramMatrix_mul_self hd b hb hpair, hrk_real]
      exact heq_main
    obtain ⟨c, P, hP, hKP⟩ :=
      (trace_re_sq_eq_rank_mul_trace_mul_self_iff (hsGramMatrix_isHermitian b)).mp heq_spec
    have hc_ne0 : c ≠ 0 := by
      rintro rfl
      have hzero : hsGramMatrix b = 0 := by simp [hKP]
      rw [hzero, Matrix.rank_zero] at hrk
      have hsq4 : 4 ≤ d ^ 2 := by nlinarith
      omega
    have hrk_P : P.rank = d ^ 2 - 1 := by
      have hrange : LinearMap.range (hsGramMatrix b).mulVecLin = LinearMap.range P.mulVecLin := by
        ext y
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, hKP, Matrix.smul_mulVec]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨(c : ℂ) • x, by rw [Matrix.mulVec_smul]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨((c : ℂ)⁻¹) • x, by
            rw [Matrix.mulVec_smul, smul_smul,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_ne0), one_smul]⟩
      rw [Matrix.rank] at hrk ⊢
      rw [hrange] at hrk
      exact hrk
    have htr_P : (Matrix.trace P).re = (d : ℝ) ^ 2 - 1 := by
      rw [trace_re_eq_rank_of_isStarProjection hP, hrk_P, hcast_d2]
    have htr_K : (Matrix.trace (hsGramMatrix b)).re = (d : ℝ) ^ 2 - 1 := by
      rw [trace_hsGramMatrix_of_unit hd b hb, hnR]
      field_simp
      ring
    have hc1 : c = 1 := by
      have htr_eq : (Matrix.trace (hsGramMatrix b)).re = c * (Matrix.trace P).re := by
        rw [hKP, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [htr_K, htr_P] at htr_eq
      exact mul_right_cancel₀ hd2_sub_pos.ne' (by linarith)
    have hK_eq_P : hsGramMatrix b = P := by
      rw [hKP, hc1, Complex.ofReal_one, one_smul]
    exact ⟨hedge, hK_eq_P ▸ hP, hrk⟩

/-- **Exact edge count and Hilbert–Schmidt projection characterization**: for `n = d(d + 1)` unit
vectors in `ℂ^d` (`0 < d`) whose distinct pairs are orthogonal or unbiased, the orthogonality
graph has `(d + 1) * choose d 2` edges and `hsGramMatrix b` is an orthogonal projection
(`IsStarProjection`) of rank `d^2 - 1`. -/
theorem orthogonalityEdgeCount_eq_and_hsGramMatrix_proj {d n : ℕ} (hd : 0 < d)
    (hn : n = d * (d + 1)) (b : Fin n → EuclideanSpace ℂ (Fin d)) (hb : ∀ j, ‖b j‖ = 1)
    (hpair : ∀ j k, j ≠ k →
      ‖inner ℂ (b j) (b k)‖ = 0 ∨ ‖inner ℂ (b j) (b k)‖ = 1 / Real.sqrt d) :
    orthogonalityEdgeCount b = (d + 1) * Nat.choose d 2 ∧
      IsStarProjection (hsGramMatrix b) ∧
      (hsGramMatrix b).rank = d ^ 2 - 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine orthogonalityEdgeCount_eq_and_hsGramMatrix_proj_of_sq hd hn b hb fun j k hjk ↦ ?_
  rcases hpair j k hjk with h0 | hunb
  · left; simp [h0]
  · right; rw [hunb, one_div, inv_pow, Real.sq_sqrt hd_pos.le]

end Papers.arxiv_2112_00090
