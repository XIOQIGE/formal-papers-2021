module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2106_02796.DiagReduction

import PaperLib.Analysis.Matrix.BhatiaDavis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Optimality and Poincaré–Abel Lower Bound (`thm:diagisoptimal`, Part 1)

This module formalizes the ordered spectral diagonalization of `K`, the Poincaré separation and
Abel summation lower bound (`opti.tex:200-270`), and the first assertion of Theorem 1
(`thm:diagisoptimal`):

1. **Ordered eigenbasis (`sortedEigenvalues`, `sortedEigenMatrix`)**: reindexes `hK.eigenvalues₀`
   and `hK.eigenvectorUnitary` to `Fin d` so that columns correspond to the antitone eigenvalue list
   `sortedEigenvalues hK` (`σ_0² ≥ ... ≥ σ_{d-1}²`). Setting `W = U * diagonal s` yields a
   diagonal encoder matching `diagMmseObj` whose nonzero columns are eigenvectors of `K`.
2. **Normalized latent directions (`unitNormB`)**: for any encoder `W` with diagonal
   `Wᵀ K W = diagonal y`, the normalized columns of `K^{1/2} W` form an orthonormal system on
   `{j | 0 < y j}` expressing `mmseObj K noiseVar W` via Rayleigh quotients `q_i ⬝ᵥ K *ᵥ q_i`.
3. **Abel summation & Poincaré separation lower bound**: combining
   `Matrix.Interlaces.conjTranspose_mul_mul` with `abel_sum_le` yields
   `diagMmseObj σSq noiseVar s ≤ mmseObj K noiseVar W` for every diagonal-Gram encoder `W`, hence
   for any rate-feasible `W` via Schur-Horn (`DiagReduction`), proving the existence of an optimal
   encoder of the form `W* = U * diagonal s*` whenever an optimal encoder exists.
-/

@[expose] public section

namespace Papers.arxiv_2106_02796

open Finset Matrix TauCeti
open scoped Matrix

section OrderedSpectralBasis

/-- Equivalence aligning `Fin d` with the column ordering used by `hK.eigenvalues₀`. -/
noncomputable def sortedEigenPerm (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

/-- Nonincreasing eigenvalues of a real symmetric matrix `K : Matrix (Fin d) (Fin d) ℝ`,
indexed by `Fin d`. -/
noncomputable def sortedEigenvalues {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) : Fin d → ℝ :=
  fun i ↦ hK.eigenvalues₀ (finCongr (Fintype.card_fin d).symm i)

theorem sortedEigenvalues_antitone {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) : Antitone (sortedEigenvalues hK) := fun _ _ hij ↦
  hK.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)

private lemma eigenvalues_sortedEigenPerm {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) (i : Fin d) :
    hK.eigenvalues (sortedEigenPerm d i) = sortedEigenvalues hK i := by
  simp [Matrix.IsHermitian.eigenvalues, sortedEigenPerm, sortedEigenvalues]

theorem sortedEigenvalues_nonneg {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (i : Fin d) : 0 ≤ sortedEigenvalues hK.isHermitian i := by
  rw [← eigenvalues_sortedEigenPerm hK.isHermitian i]
  exact hK.eigenvalues_nonneg _

theorem sortedEigenvalues_pos {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) (i : Fin d) : 0 < sortedEigenvalues hK.isHermitian i := by
  rw [← eigenvalues_sortedEigenPerm hK.isHermitian i]
  exact hK.eigenvalues_pos _

/-- Permutation-aligned orthogonal eigenvector matrix `U` of a real symmetric matrix `K`, whose
`j`-th column is the unit eigenvector corresponding to `sortedEigenvalues hK j`. -/
noncomputable def sortedEigenMatrix {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) : Matrix (Fin d) (Fin d) ℝ :=
  (hK.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).submatrix id (sortedEigenPerm d)

theorem sortedEigenMatrix_transpose_mul {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) :
    (sortedEigenMatrix hK)ᵀ * sortedEigenMatrix hK = 1 := by
  let e := sortedEigenPerm d
  let V : Matrix (Fin d) (Fin d) ℝ := hK.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    have hU := Matrix.mem_unitaryGroup_iff'.mp hK.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  ext i j
  have hent := congrFun (congrFun hVtV (e i)) (e j)
  simpa [sortedEigenMatrix, V, e, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, e.apply_eq_iff_eq] using hent

theorem sortedEigenMatrix_mul_transpose {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) :
    sortedEigenMatrix hK * (sortedEigenMatrix hK)ᵀ = 1 := by
  let e := sortedEigenPerm d
  let V : Matrix (Fin d) (Fin d) ℝ := hK.eigenvectorUnitary
  have hVVt : V * Vᵀ = 1 := by
    have hU := Matrix.mem_unitaryGroup_iff.mp hK.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  ext i j
  have hent := congrFun (congrFun hVVt i) j
  have hsum : ∑ k : Fin d, V i (e k) * V j (e k) = ∑ r : Fin d, V i r * V j r :=
    e.sum_comp (fun r ↦ V i r * V j r)
  simpa only [sortedEigenMatrix, V, e, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, hsum] using hent

theorem sortedEigenMatrix_transpose_mul_K_mul {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) :
    (sortedEigenMatrix hK)ᵀ * K * sortedEigenMatrix hK = diagonal (sortedEigenvalues hK) := by
  let e := sortedEigenPerm d
  let V : Matrix (Fin d) (Fin d) ℝ := hK.eigenvectorUnitary
  have hdiag : Vᵀ * K * V = diagonal hK.eigenvalues := by
    have hc := hK.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hc
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.comp_id] using hc
  ext i j
  have hent := congrFun (congrFun hdiag (e i)) (e j)
  have hL :
      ((sortedEigenMatrix hK)ᵀ * K * sortedEigenMatrix hK) i j = (Vᵀ * K * V) (e i) (e j) := by
    simp only [sortedEigenMatrix, V, e, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq]
  rw [hL, hent]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal_apply_eq, eigenvalues_sortedEigenPerm hK i, e]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (e.injective.ne hij)]

theorem K_eq_sortedEigenMatrix_mul_diagonal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) :
    K = sortedEigenMatrix hK * diagonal (sortedEigenvalues hK) * (sortedEigenMatrix hK)ᵀ := by
  set U := sortedEigenMatrix hK
  have h1 : U * Uᵀ = 1 := sortedEigenMatrix_mul_transpose hK
  calc K = (U * Uᵀ) * K * (U * Uᵀ) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᵀ * K * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (sortedEigenvalues hK) * Uᵀ := by
        rw [sortedEigenMatrix_transpose_mul_K_mul hK]

theorem sortedEigenMatrix_mulVec_col {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) (j : Fin d) :
    K *ᵥ (fun i ↦ sortedEigenMatrix hK i j) =
      (sortedEigenvalues hK j) • (fun i ↦ sortedEigenMatrix hK i j) := by
  let e := sortedEigenPerm d
  have hcol : (fun i ↦ sortedEigenMatrix hK i j) = ⇑(hK.eigenvectorBasis (e j)) := by
    ext i
    simp [sortedEigenMatrix, e, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [hcol, hK.mulVec_eigenvectorBasis (e j), eigenvalues_sortedEigenPerm hK j]

/-- Diagonal-eigenbasis encoder `W = sortedEigenMatrix hK * diagonal s` achieves diagonal Gram
matrix, matching latent variances `s_i^2 * σ_i^2`, exact `diagMmseObj`, and eigenvector-aligned
nonzero columns. -/
theorem diagEncoder_properties {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) (s : Fin d → ℝ) :
    let U := sortedEigenMatrix hK.isHermitian
    let σSq := sortedEigenvalues hK.isHermitian
    let W := U * diagonal s
    Wᵀ * K * W = diagonal (fun i ↦ s i ^ 2 * σSq i) ∧
      latentVariances K W = (fun i ↦ s i ^ 2 * σSq i) ∧
      mmseObj K noiseVar W = diagMmseObj σSq noiseVar s ∧
      NonzeroColsAreEigenvectors K W := by
  set U := sortedEigenMatrix hK.isHermitian
  set σSq := sortedEigenvalues hK.isHermitian
  set W := U * diagonal s
  have hUtU : Uᵀ * U = 1 := sortedEigenMatrix_transpose_mul hK.isHermitian
  have hUtKU : Uᵀ * K * U = diagonal σSq :=
    sortedEigenMatrix_transpose_mul_K_mul hK.isHermitian
  have hgram : Wᵀ * K * W = diagonal (fun i ↦ s i ^ 2 * σSq i) := by
    calc Wᵀ * K * W
        = (diagonal s)ᵀ * (Uᵀ * K * U) * diagonal s := by
          dsimp only [W]
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = diagonal s * diagonal σSq * diagonal s := by rw [Matrix.diagonal_transpose, hUtKU]
      _ = diagonal (fun i ↦ s i ^ 2 * σSq i) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; ext i; ring
  have hlat : latentVariances K W = fun i ↦ s i ^ 2 * σSq i := by
    ext i; rw [latentVariances_def, hgram, Matrix.diagonal_apply_eq]
  have hmmse : mmseObj K noiseVar W = diagMmseObj σSq noiseVar s := by
    have hσSq : ∀ i, 0 ≤ σSq i := sortedEigenvalues_nonneg hK
    have hdiag_eq := mmseObj_diagonal_eq hσSq hσ s
    have htrK : K.trace = (diagonal σSq).trace := by
      conv_lhs => rw [K_eq_sortedEigenMatrix_mul_diagonal hK.isHermitian]
      rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
    have hquad :
        (K * W * (Wᵀ * K * W + noiseVar • 1)⁻¹ * Wᵀ * K).trace =
          (diagonal σSq * diagonal s *
            ((diagonal s)ᵀ * diagonal σSq * diagonal s + noiseVar • 1)⁻¹ *
            (diagonal s)ᵀ * diagonal σSq).trace := by
      set A := (diagonal s)ᵀ * diagonal σSq * diagonal s +
        noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ)
      have hWKW : Wᵀ * K * W + noiseVar • 1 = A := by
        rw [hgram]
        dsimp only [A]
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        congr 1; congr 1; ext i; ring
      have hK_fac : K * W = U * (diagonal σSq * diagonal s) := by
        dsimp only [W]
        conv_lhs => rw [K_eq_sortedEigenMatrix_mul_diagonal hK.isHermitian]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
      have hWK_fac : Wᵀ * K = ((diagonal s)ᵀ * diagonal σSq) * Uᵀ := by
        dsimp only [W]
        conv_lhs => rw [K_eq_sortedEigenMatrix_mul_diagonal hK.isHermitian]
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
      rw [hWKW, hK_fac, Matrix.mul_assoc (U * (diagonal σSq * diagonal s) * A⁻¹) Wᵀ K, hWK_fac]
      have hrew : U * (diagonal σSq * diagonal s) * A⁻¹ * ((diagonal s)ᵀ * diagonal σSq * Uᵀ) =
          U * (diagonal σSq * diagonal s * A⁻¹ * (diagonal s)ᵀ * diagonal σSq) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hrew, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
    rw [mmseObj_def, htrK, hquad, ← mmseObj_def, hdiag_eq]
  have heig : NonzeroColsAreEigenvectors K W := by
    intro j hj
    refine ⟨σSq j, ?_⟩
    have hcol : (fun i ↦ W i j) = s j • (fun i ↦ U i j) := by
      ext i; simp [W, Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hcol, Matrix.mulVec_smul, sortedEigenMatrix_mulVec_col hK.isHermitian j, smul_comm]
  exact ⟨hgram, hlat, hmmse, heig⟩

end OrderedSpectralBasis

section AbelAndPoincare

/-- Exact Abel summation identity on `Fin (n + 1)`:
`∑ i, m i * c i = m (last) * ∑ i, c i + ∑ r < n, (m r - m (r+1)) * ∑ j ≤ r, c j`. -/
theorem abel_sum_eq_succ (n : ℕ) (m c : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), m i * c i =
      m (Fin.last n) * (∑ i : Fin (n + 1), c i) +
        ∑ r : Fin n, (m r.castSucc - m r.succ) *
          (∑ j : Fin (r.1 + 1), c ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩) := by
  induction n with
  | zero => simp
  | succ k ih =>
    set m' : Fin (k + 1) → ℝ := fun i ↦ m i.castSucc - m (Fin.last (k + 1))
    set c' : Fin (k + 1) → ℝ := fun i ↦ c i.castSucc
    have hid := ih m' c'
    have hsplit : ∑ i : Fin (k + 2), m i * c i =
        (∑ i : Fin (k + 1), m' i * c' i) +
          m (Fin.last (k + 1)) * (∑ i : Fin (k + 2), c i) := by
      rw [Fin.sum_univ_castSucc (f := fun i : Fin (k + 2) ↦ m i * c i),
        Fin.sum_univ_castSucc (f := c), mul_add, Finset.mul_sum]
      simp only [m', c', sub_mul, Finset.sum_sub_distrib]
      ring
    have hsum_cast : ∑ i : Fin (k + 1), c' i =
        ∑ j : Fin (k + 1), c ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := rfl
    have hdiff_eq : ∀ r : Fin k, m' r.castSucc - m' r.succ =
        m r.castSucc.castSucc - m r.castSucc.succ := fun r ↦ by
      have hsucc : r.succ.castSucc = r.castSucc.succ := Fin.ext rfl
      simp only [m', hsucc]
      ring
    have hlast_diff : m' (Fin.last k) =
        m (Fin.last k).castSucc - m (Fin.last k).succ := by
      have h2 : Fin.last (k + 1) = (Fin.last k).succ := Fin.ext rfl
      simp only [m', h2]
    rw [hsplit, hid, hsum_cast, hlast_diff]
    have hsum_r : ∑ r : Fin (k + 1), (m r.castSucc - m r.succ) *
          (∑ j : Fin (r.1 + 1), c ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩) =
        (∑ r : Fin k, (m' r.castSucc - m' r.succ) *
          (∑ j : Fin (r.1 + 1), c' ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩)) +
          (m (Fin.last k).castSucc - m (Fin.last k).succ) *
            (∑ j : Fin (k + 1), c ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
      rw [Fin.sum_univ_castSucc (f := fun r : Fin (k + 1) ↦
        (m r.castSucc - m r.succ) *
          (∑ j : Fin (r.1 + 1), c ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩))]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hdiff_eq r]
        rfl
    rw [hsum_r]
    ring

/-- **Abel summation inequality**: if `m : Fin k → ℝ` is antitone and nonnegative and all prefix
sums `∑ j < r, a j ≤ ∑ j < r, b j` (`r ≤ k`), then `∑ i, m i * a i ≤ ∑ i, m i * b i`. -/
theorem abel_sum_le {k : ℕ} {m a b : Fin k → ℝ} (hm_anti : Antitone m) (hm_nn : ∀ i, 0 ≤ m i)
    (hpref : ∀ r : ℕ, ∀ hr : r ≤ k,
      ∑ j : Fin r, a ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ ≤
        ∑ j : Fin r, b ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) :
    ∑ i : Fin k, m i * a i ≤ ∑ i : Fin k, m i * b i := by
  cases k with
  | zero => simp
  | succ n =>
    have hid := abel_sum_eq_succ n m (fun i ↦ b i - a i)
    have hmain : 0 ≤ m (Fin.last n) * (∑ i : Fin (n + 1), (b i - a i)) := by
      refine mul_nonneg (hm_nn _) ?_
      have hp := hpref (n + 1) le_rfl
      rw [Finset.sum_sub_distrib]
      linarith
    have hrem : 0 ≤ ∑ r : Fin n, (m r.castSucc - m r.succ) *
        (∑ j : Fin (r.1 + 1),
          (b ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩ -
            a ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩)) := by
      refine Finset.sum_nonneg fun r _ ↦ mul_nonneg ?_ ?_
      · exact sub_nonneg.mpr (hm_anti r.castSucc_le_succ)
      · have hp := hpref (r.1 + 1) (Nat.le_succ_of_le r.isLt)
        rw [Finset.sum_sub_distrib]
        linarith
    have hdiff : 0 ≤ ∑ i : Fin (n + 1), m i * (b i - a i) := by
      rw [hid]; exact add_nonneg hmain hrem
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith

/-- **Abel summation equality characterization**: if `m : Fin k → ℝ` is strictly decreasing and
strictly positive (`StrictAnti m`, `∀ i, 0 < m i`), all prefix sums satisfy
`∑ j < r, a j ≤ ∑ j < r, b j`, and `∑ i, m i * a i = ∑ i, m i * b i`, then `a i = b i` for
every `i : Fin k`. -/
theorem abel_sum_eq_implies_eq {k : ℕ} {m a b : Fin k → ℝ} (hm_santi : StrictAnti m)
    (hm_pos : ∀ i, 0 < m i)
    (hpref : ∀ r : ℕ, ∀ hr : r ≤ k,
      ∑ j : Fin r, a ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ ≤
        ∑ j : Fin r, b ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩)
    (heq : ∑ i : Fin k, m i * a i = ∑ i : Fin k, m i * b i) :
    ∀ i : Fin k, a i = b i := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    have hsum0 : ∑ i : Fin (n + 1), m i * (b i - a i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
    have hid := abel_sum_eq_succ n m (fun i ↦ b i - a i)
    rw [hsum0] at hid
    have hmain_nn : 0 ≤ m (Fin.last n) * (∑ i : Fin (n + 1), (b i - a i)) := by
      refine mul_nonneg (hm_pos _).le ?_
      have hp := hpref (n + 1) le_rfl
      rw [Finset.sum_sub_distrib]
      linarith
    have hterm_nn : ∀ r : Fin n, 0 ≤ (m r.castSucc - m r.succ) *
        (∑ j : Fin (r.1 + 1),
          (b ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩ -
            a ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩)) := fun r ↦ by
      refine mul_nonneg (sub_nonneg.mpr (hm_santi.antitone r.castSucc_le_succ)) ?_
      have hp := hpref (r.1 + 1) (Nat.le_succ_of_le r.isLt)
      rw [Finset.sum_sub_distrib]
      linarith
    have hrem_nn : 0 ≤ ∑ r : Fin n, (m r.castSucc - m r.succ) *
        (∑ j : Fin (r.1 + 1),
          (b ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩ -
            a ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩)) :=
      Finset.sum_nonneg fun r _ ↦ hterm_nn r
    have hmain0 : m (Fin.last n) * (∑ i : Fin (n + 1), (b i - a i)) = 0 := by linarith
    have hrem0 : ∑ r : Fin n, (m r.castSucc - m r.succ) *
        (∑ j : Fin (r.1 + 1),
          (b ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩ -
            a ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ r.isLt)⟩)) = 0 := by linarith
    have hpref_zero : ∀ r : ℕ, ∀ hr : r ≤ n + 1,
        ∑ j : Fin r, (b ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ -
          a ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) = 0 := by
      intro r hr
      rcases eq_or_lt_of_le hr with rfl | hr_lt
      · simp only [Fin.eta]
        exact (mul_eq_zero.mp hmain0).resolve_left (hm_pos _).ne'
      · cases r with
        | zero => simp
        | succ r' =>
          have hr'n : r' < n := Nat.lt_of_succ_lt_succ hr_lt
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hterm_nn s).mp hrem0
            ⟨r', hr'n⟩ (Finset.mem_univ _)
          have hdm : 0 < m (⟨r', hr'n⟩ : Fin n).castSucc -
              m (⟨r', hr'n⟩ : Fin n).succ :=
            sub_pos.mpr (hm_santi (Fin.lt_def.mpr (Nat.lt_succ_self _)))
          exact (mul_eq_zero.mp hterm0).resolve_left hdm.ne'
    intro i
    have hi1 := hpref_zero (i.1 + 1) i.isLt
    have hi0 := hpref_zero i.1 (Nat.le_of_lt i.isLt)
    rw [Fin.sum_univ_castSucc] at hi1
    have hcast :
        (∑ x : Fin i.1,
          (b ⟨(x.castSucc : Fin (i.1 + 1)).1, Nat.lt_of_lt_of_le x.castSucc.2 i.isLt⟩ -
            a ⟨(x.castSucc : Fin (i.1 + 1)).1, Nat.lt_of_lt_of_le x.castSucc.2 i.isLt⟩)) = 0 :=
      hi0
    rw [hcast, zero_add] at hi1
    have hdiff : b i - a i = 0 := by
      simpa only [Fin.val_last, Fin.eta] using hi1
    linarith

/-- Sum of `m` largest eigenvalues of `K` equals `∑ i : Fin m, sortedEigenvalues hK ⟨i.1, _⟩`,
and any `m`-orthonormal frame `Q : Matrix (Fin d) (Fin m) ℝ` (`Qᵀ * Q = 1`) satisfies Poincaré's
trace inequality
`∑ j : Fin m, q_j ⬝ᵥ K *ᵥ q_j ≤ ∑ j : Fin m, sortedEigenvalues hK ⟨j.1, _⟩`. -/
theorem poincare_prefix_trace_le {d m : ℕ} (hm : m ≤ d) {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) :
    ∑ j : Fin m, (fun i ↦ Q i j) ⬝ᵥ (K *ᵥ fun i ↦ Q i j) ≤
      ∑ j : Fin m, sortedEigenvalues hK ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
  have hint := Matrix.Interlaces.conjTranspose_mul_mul hK (U := Q) (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ)
  have hQ_herm : (Qᵀ * K * Q).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul Q hK
  have htr_lhs : ∑ j : Fin m, (fun i ↦ Q i j) ⬝ᵥ (K *ᵥ fun i ↦ Q i j) = (Qᵀ * K * Q).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have htr_eig : (Qᵀ * K * Q).trace =
      ∑ j : Fin (Fintype.card (Fin m)), hQ_herm.eigenvaluesInc j := by
    simpa [RCLike.re_to_real] using hQ_herm.sum_eigenvaluesInc_eq_re_trace.symm
  have hle_eig : ∑ j : Fin (Fintype.card (Fin m)), hQ_herm.eigenvaluesInc j ≤
      ∑ j : Fin (Fintype.card (Fin m)),
        hK.eigenvaluesInc ⟨j.1 + (Fintype.card (Fin d) - Fintype.card (Fin m)), by
          have := j.2; have := hint.card_le; omega⟩ :=
    Finset.sum_le_sum fun j _ ↦ hint.eigenvaluesInc_le j
  have hrhs_eq : ∑ j : Fin (Fintype.card (Fin m)),
        hK.eigenvaluesInc ⟨j.1 + (Fintype.card (Fin d) - Fintype.card (Fin m)), by
          have := j.2; have := hint.card_le; omega⟩ =
      ∑ j : Fin m, sortedEigenvalues hK ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
    have hreidx : ∑ j : Fin (Fintype.card (Fin m)),
          hK.eigenvaluesInc ⟨j.1 + (Fintype.card (Fin d) - Fintype.card (Fin m)), by
            have := j.2; have := hint.card_le; omega⟩ =
        ∑ j : Fin m, sortedEigenvalues hK ⟨m - 1 - j.1, by omega⟩ := by
      refine Fintype.sum_equiv (finCongr (Fintype.card_fin m)) _ _ fun j ↦ ?_
      rw [Matrix.IsHermitian.eigenvaluesInc_def, sortedEigenvalues]
      congr 1
      ext
      simp only [Fin.val_rev, Fintype.card_fin, finCongr_apply, Fin.val_cast]
      omega
    rw [hreidx]
    refine Finset.sum_bij (fun j _ ↦ Fin.rev j) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      fun j _ ↦ ?_
    · intro a _ b _ hab; exact Fin.rev_injective hab
    · intro b _; exact ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩
    · congr 1; ext; simp only [Fin.val_rev]; omega
  calc ∑ j : Fin m, (fun i ↦ Q i j) ⬝ᵥ (K *ᵥ fun i ↦ Q i j)
      = (Qᵀ * K * Q).trace := htr_lhs
    _ = ∑ j : Fin (Fintype.card (Fin m)), hQ_herm.eigenvaluesInc j := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using htr_eig
    _ ≤ ∑ j : Fin (Fintype.card (Fin m)),
          hK.eigenvaluesInc ⟨j.1 + (Fintype.card (Fin d) - Fintype.card (Fin m)), by
            have := j.2; have := hint.card_le; omega⟩ := hle_eig
    _ = ∑ j : Fin m, sortedEigenvalues hK ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := hrhs_eq

end AbelAndPoincare

section NormalizedDirectionsAndLowerBound

/-- Normalized latent direction vector `p_j = y_j^{-1/2} (K^{1/2} W)_j` when `0 < y_j`, and `0`
otherwise. -/
noncomputable def unitNormB {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : Fin d → ℝ :=
  if 0 < latentVariances K W j then
    (Real.sqrt (latentVariances K W j))⁻¹ • fun i ↦ (Matrix.covSqrt K * W) i j
  else 0

/-- Definitional unfolding of `unitNormB`. -/
theorem unitNormB_def {d : ℕ} (K W : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    unitNormB K W j =
      if 0 < latentVariances K W j then
        (Real.sqrt (latentVariances K W j))⁻¹ • fun i ↦ (Matrix.covSqrt K * W) i j
      else 0 := rfl

/-- Evaluation of `unitNormB` when `0 < latentVariances K W j`. -/
theorem unitNormB_of_pos {d : ℕ} {K W : Matrix (Fin d) (Fin d) ℝ} {j : Fin d}
    (hj : 0 < latentVariances K W j) :
    unitNormB K W j =
      (Real.sqrt (latentVariances K W j))⁻¹ • fun i ↦ (Matrix.covSqrt K * W) i j := by
  simp [unitNormB, hj]

theorem unitNormB_orthonormal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {W : Matrix (Fin d) (Fin d) ℝ} (hgram : Wᵀ * K * W = diagonal (latentVariances K W))
    {i j : Fin d} (hi : 0 < latentVariances K W i) (hj : 0 < latentVariances K W j) :
    unitNormB K W i ⬝ᵥ unitNormB K W j = if i = j then 1 else 0 := by
  set S := Matrix.covSqrt K
  set B := S * W
  have hS_symm : Sᵀ = S := Matrix.isSymm_covSqrt K
  have hS2 : S * S = K := hK.covSqrt_mul_self
  have hBB : Bᵀ * B = diagonal (latentVariances K W) := by
    dsimp only [B]
    calc (S * W)ᵀ * (S * W) = Wᵀ * (Sᵀ * S) * W := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * K * W := by rw [hS_symm, hS2]
      _ = diagonal (latentVariances K W) := hgram
  have hbij : (fun r ↦ B r i) ⬝ᵥ (fun r ↦ B r j) = (Bᵀ * B) i j := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  have hbi : unitNormB K W i =
      (Real.sqrt (latentVariances K W i))⁻¹ • fun r ↦ B r i := by
    simp [unitNormB, B, S, hi]
  have hbj : unitNormB K W j =
      (Real.sqrt (latentVariances K W j))⁻¹ • fun r ↦ B r j := by
    simp [unitNormB, B, S, hj]
  rw [hbi, hbj, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hbij, hBB]
  by_cases heq : i = j
  · subst heq
    simp only [ite_true, Matrix.diagonal_apply_eq]
    have hsq : Real.sqrt (latentVariances K W i) * Real.sqrt (latentVariances K W i) =
        latentVariances K W i := Real.mul_self_sqrt hi.le
    have hne : Real.sqrt (latentVariances K W i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
    calc (Real.sqrt (latentVariances K W i))⁻¹ *
          ((Real.sqrt (latentVariances K W i))⁻¹ * latentVariances K W i)
        = (Real.sqrt (latentVariances K W i))⁻¹ *
          ((Real.sqrt (latentVariances K W i))⁻¹ *
            (Real.sqrt (latentVariances K W i) * Real.sqrt (latentVariances K W i))) := by
          rw [hsq]
      _ = 1 := by field_simp [hne]
  · simp [heq]

/-- Exact MMSE identity in terms of `y_j / (y_j + σ²)` and Rayleigh quotients
`unitNormB K W j ⬝ᵥ (K *ᵥ unitNormB K W j)` whenever `Wᵀ * K * W = diagonal (latentVariances K W)`.
-/
theorem mmseObj_eq_trace_sub_sum_unitNormB {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) {noiseVar : ℝ} (hσ : 0 < noiseVar)
    {W : Matrix (Fin d) (Fin d) ℝ} (hgram : Wᵀ * K * W = diagonal (latentVariances K W)) :
    mmseObj K noiseVar W = K.trace - ∑ j : Fin d,
      (latentVariances K W j / (latentVariances K W j + noiseVar)) *
        (unitNormB K W j ⬝ᵥ (K *ᵥ unitNormB K W j)) := by
  set y := latentVariances K W
  set S := Matrix.covSqrt K
  set B := S * W
  have hy : ∀ j, 0 ≤ y j := fun j ↦ latentVariances_nonneg hK W j
  have hS_symm : Sᵀ = S := Matrix.isSymm_covSqrt K
  have hS2 : S * S = K := hK.covSqrt_mul_self
  have hden : ∀ j, 0 < y j + noiseVar := fun j ↦ add_pos_of_nonneg_of_pos (hy j) hσ
  have hcap : Wᵀ * K * W + noiseVar • (1 : Matrix (Fin d) (Fin d) ℝ) =
      diagonal (fun j ↦ y j + noiseVar) := by
    rw [hgram, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1; ext j; simp
  have hinv : (diagonal (fun j ↦ y j + noiseVar))⁻¹ =
      diagonal (fun j ↦ (y j + noiseVar)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext j; exact mul_inv_cancel₀ (hden j).ne')
  have htr : (K * W * (Wᵀ * K * W + noiseVar • 1)⁻¹ * Wᵀ * K).trace =
      ∑ j : Fin d, (y j + noiseVar)⁻¹ * ((fun r ↦ B r j) ⬝ᵥ (K *ᵥ fun r ↦ B r j)) := by
    rw [hcap, hinv]
    have hKW : K * W = S * B := by dsimp only [B]; rw [← Matrix.mul_assoc, hS2]
    have hWK : Wᵀ * K = Bᵀ * S := by
      dsimp only [B]; rw [Matrix.transpose_mul, hS_symm, Matrix.mul_assoc, hS2]
    have hfac : K * W * diagonal (fun j ↦ (y j + noiseVar)⁻¹) * Wᵀ * K =
        S * (B * diagonal (fun j ↦ (y j + noiseVar)⁻¹) * Bᵀ) * S := by
      rw [Matrix.mul_assoc (K * W * _), hWK, hKW]
      simp only [Matrix.mul_assoc]
    have hcyc : (S * (B * diagonal (fun j ↦ (y j + noiseVar)⁻¹) * Bᵀ) * S).trace =
        ((Bᵀ * K * B) * diagonal (fun j ↦ (y j + noiseVar)⁻¹)).trace := by
      rw [Matrix.trace_mul_cycle]
      rw [show S * S * (B * diagonal (fun j ↦ (y j + noiseVar)⁻¹) * Bᵀ) =
          (K * B * diagonal (fun j ↦ (y j + noiseVar)⁻¹)) * Bᵀ by
        rw [hS2]; simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hfac, hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [mmseObj_def, htr]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < y j
  · have hpos_b : (fun r ↦ B r j) = Real.sqrt (y j) • unitNormB K W j := by
      ext r
      have hne : Real.sqrt (y j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
      simp [unitNormB, y, hj, B, S, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hne]
    rw [hpos_b, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hsq : Real.sqrt (y j) * Real.sqrt (y j) = y j := Real.mul_self_sqrt hj.le
    calc (y j + noiseVar)⁻¹ * (Real.sqrt (y j) * (Real.sqrt (y j) *
          (unitNormB K W j ⬝ᵥ K *ᵥ unitNormB K W j)))
        = (y j + noiseVar)⁻¹ * (Real.sqrt (y j) * Real.sqrt (y j)) *
          (unitNormB K W j ⬝ᵥ K *ᵥ unitNormB K W j) := by ring
      _ = (y j / (y j + noiseVar)) * (unitNormB K W j ⬝ᵥ K *ᵥ unitNormB K W j) := by
          rw [hsq, div_eq_mul_inv]; ring
  · have hj0 : y j = 0 := le_antisymm (not_lt.mp hj) (hy j)
    have hbb : ∑ r : Fin d, B r j ^ 2 = 0 := by
      have hBB : Bᵀ * B = diagonal y := by
        dsimp only [B]
        calc (S * W)ᵀ * (S * W) = Wᵀ * (Sᵀ * S) * W := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Wᵀ * K * W := by rw [hS_symm, hS2]
          _ = diagonal y := hgram
      have he := congrFun (congrFun hBB j) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, hj0, sq] using he
    have hb0 : (fun r ↦ B r j) = 0 := by
      ext r
      have hr2 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hbb r (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp hr2
    rw [hj0, hb0, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_div, zero_mul]

/-- Auxiliary cardinality characterization for nonnegative antitone tuples on `Fin d`. -/
theorem antitone_pos_iff_lt_card {d : ℕ} {f : Fin d → ℝ} (hf : Antitone f) :
    let k := (Finset.univ.filter fun i : Fin d ↦ 0 < f i).card
    ∀ i : Fin d, 0 < f i ↔ i.1 < k := by
  intro k
  set S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 < f i
  have hsub : S ⊆ Finset.univ.filter fun i : Fin d ↦ i.1 < k := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hIic : Finset.Iic i ⊆ S := fun j hj ↦ by
      simp only [Finset.mem_Iic, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hi (hf hj)
    have hcard := Finset.card_le_card hIic
    rw [Fin.card_Iic] at hcard
    exact Nat.lt_of_succ_le (by simpa [k] using hcard)
  have hcard_lt : (Finset.univ.filter fun i : Fin d ↦ i.1 < k).card = k := by
    have hle : k ≤ d := (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
    have himg : (Finset.univ.filter fun i : Fin d ↦ i.1 < k) =
        Finset.univ.map (Fin.castLEEmb hle) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  have heq : S = Finset.univ.filter fun i : Fin d ↦ i.1 < k :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt])
  intro i
  have hmem := Finset.ext_iff.mp heq i
  simpa [S] using hmem

private lemma sum_eq_prefix_of_tail_zero {d k : ℕ} (hk : k ≤ d) (f : Fin d → ℝ)
    (htail : ∀ i : Fin d, ¬ i.1 < k → f i = 0) :
    ∑ i : Fin d, f i = ∑ i : Fin k, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  have hfilt : ∑ i : Fin d, f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), f i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < k)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < k), f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ htail i (Finset.mem_filter.mp hi).2
    rw [h0, add_zero]
  rw [hfilt]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ fun _ _ ↦ rfl
  · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
  · intro b _
    refine ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩

/-- **Main diagonal-reduction lower bound**: if `K.PosDef`, `0 < noiseVar`,
`Wᵀ * K * W = diagonal (latentVariances K W)`, `y' := decSort (latentVariances K W)`, and
`s i := √(y' i / sortedEigenvalues hK.isHermitian i)`, then:
`diagMmseObj (sortedEigenvalues hK.isHermitian) noiseVar s ≤ mmseObj K noiseVar W`. -/
theorem diagMmseObj_le_mmseObj_of_gram_diag {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) {noiseVar : ℝ} (hσ : 0 < noiseVar)
    {W : Matrix (Fin d) (Fin d) ℝ} (hgram : Wᵀ * K * W = diagonal (latentVariances K W)) :
    let σSq := sortedEigenvalues hK.isHermitian
    let y' := decSort (latentVariances K W)
    let s := fun i : Fin d ↦ Real.sqrt (y' i / σSq i)
    diagMmseObj σSq noiseVar s ≤ mmseObj K noiseVar W := by
  dsimp only
  set σSq := sortedEigenvalues hK.isHermitian
  set y := latentVariances K W
  set τ : Equiv.Perm (Fin d) := Tuple.sortDesc y
  set y' : Fin d → ℝ := decSort y
  have hy'_eq : y' = y ∘ τ := decSort_eq_comp_sortDesc y
  have hy'_nn : ∀ i, 0 ≤ y' i := fun i ↦ by
    rw [hy'_eq]; exact latentVariances_nonneg hK.posSemidef W _
  have hσSq_pos : ∀ i, 0 < σSq i := sortedEigenvalues_pos hK
  set s := fun i : Fin d ↦ Real.sqrt (y' i / σSq i)
  have hs_sq : ∀ i, s i ^ 2 * σSq i = y' i := fun i ↦ by
    dsimp only [s]
    rw [Real.sq_sqrt (div_nonneg (hy'_nn i) (hσSq_pos i).le),
      div_mul_cancel₀ _ (hσSq_pos i).ne']
  have htrK : K.trace = ∑ i : Fin d, σSq i := by
    conv_lhs => rw [K_eq_sortedEigenMatrix_mul_diagonal hK.isHermitian]
    rw [Matrix.trace_mul_cycle, sortedEigenMatrix_transpose_mul hK.isHermitian, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hdiag_rew : diagMmseObj σSq noiseVar s =
      K.trace - ∑ i : Fin d, (y' i / (y' i + noiseVar)) * σSq i := by
    rw [diagMmseObj_def, htrK, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hs_sq i]
    have hden_pos : 0 < noiseVar + y' i := add_pos_of_pos_of_nonneg hσ (hy'_nn i)
    have hden : noiseVar + y' i ≠ 0 := hden_pos.ne'
    have hden' : y' i + noiseVar ≠ 0 := by linarith
    field_simp [hden, hden']
    ring
  have hmmse_rew : mmseObj K noiseVar W =
      K.trace - ∑ i : Fin d,
        (y' i / (y' i + noiseVar)) *
          (unitNormB K W (τ i) ⬝ᵥ (K *ᵥ unitNormB K W (τ i))) := by
    rw [mmseObj_eq_trace_sub_sum_unitNormB hK.posSemidef hσ hgram, hy'_eq]
    congr 1
    exact (Equiv.sum_comp τ (fun j ↦
      (y j / (y j + noiseVar)) * (unitNormB K W j ⬝ᵥ (K *ᵥ unitNormB K W j)))).symm
  set k := (Finset.univ.filter fun i : Fin d ↦ 0 < y' i).card
  have hk_le : k ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  have hk_iff : ∀ i : Fin d, 0 < y' i ↔ i.1 < k := antitone_pos_iff_lt_card (decSort_antitone y)
  have hy_tail : ∀ i : Fin d, ¬ i.1 < k → y' i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp ((hk_iff i).not.mpr hi)) (hy'_nn i)
  have hsum_k_b : ∑ i : Fin d, (y' i / (y' i + noiseVar)) * σSq i =
      ∑ i : Fin k, (y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ /
          (y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ + noiseVar)) *
        σSq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ :=
    sum_eq_prefix_of_tail_zero hk_le _ fun i hi ↦ by simp [hy_tail i hi]
  have hsum_k_a : ∑ i : Fin d, (y' i / (y' i + noiseVar)) *
        (unitNormB K W (τ i) ⬝ᵥ (K *ᵥ unitNormB K W (τ i))) =
      ∑ i : Fin k, (y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ /
          (y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ + noiseVar)) *
        (unitNormB K W (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩) ⬝ᵥ
          (K *ᵥ unitNormB K W (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩))) :=
    sum_eq_prefix_of_tail_zero hk_le _ fun i hi ↦ by simp [hy_tail i hi]
  let m_vec : Fin k → ℝ := fun i ↦
    y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ / (y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ + noiseVar)
  let a_vec : Fin k → ℝ := fun i ↦
    unitNormB K W (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩) ⬝ᵥ
      (K *ᵥ unitNormB K W (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩))
  let b_vec : Fin k → ℝ := fun i ↦ σSq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩
  have hm_anti : Antitone m_vec := fun i j hij ↦ by
    have hle : y' ⟨j.1, Nat.lt_of_lt_of_le j.2 hk_le⟩ ≤
        y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ := decSort_antitone y hij
    have hdi : 0 < y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ + noiseVar :=
      add_pos_of_nonneg_of_pos (hy'_nn _) hσ
    have hdj : 0 < y' ⟨j.1, Nat.lt_of_lt_of_le j.2 hk_le⟩ + noiseVar :=
      add_pos_of_nonneg_of_pos (hy'_nn _) hσ
    dsimp only [m_vec]
    rw [div_le_div_iff₀ hdj hdi]
    nlinarith
  have hm_nn : ∀ i, 0 ≤ m_vec i := fun i ↦
    div_nonneg (hy'_nn _) (add_pos_of_nonneg_of_pos (hy'_nn _) hσ).le
  have hpref : ∀ r : ℕ, ∀ hr : r ≤ k,
      ∑ j : Fin r, a_vec ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ ≤
        ∑ j : Fin r, b_vec ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := by
    intro r hr
    let Qr : Matrix (Fin d) (Fin r) ℝ :=
      Matrix.of fun p q ↦ unitNormB K W (τ ⟨q.1, Nat.lt_of_lt_of_le q.2 (hr.trans hk_le)⟩) p
    have hQr : Qrᵀ * Qr = 1 := by
      ext p q
      simp only [Qr, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      have hp : 0 < y (τ ⟨p.1, Nat.lt_of_lt_of_le p.2 (hr.trans hk_le)⟩) := by
        rw [← Function.comp_apply (f := y), ← hy'_eq, hk_iff]; exact p.2.trans_le hr
      have hq : 0 < y (τ ⟨q.1, Nat.lt_of_lt_of_le q.2 (hr.trans hk_le)⟩) := by
        rw [← Function.comp_apply (f := y), ← hy'_eq, hk_iff]; exact q.2.trans_le hr
      have hor := unitNormB_orthonormal hK.posSemidef hgram hp hq
      have hτ_eq :
          (τ ⟨p.1, Nat.lt_of_lt_of_le p.2 (hr.trans hk_le)⟩ =
            τ ⟨q.1, Nat.lt_of_lt_of_le q.2 (hr.trans hk_le)⟩) ↔ p = q := by
        constructor
        · intro h; exact Fin.ext (Fin.mk.inj (τ.injective h))
        · intro h; subst h; rfl
      simpa only [dotProduct, hτ_eq] using hor
    exact poincare_prefix_trace_le (hr.trans hk_le) hK.isHermitian hQr
  have habel := abel_sum_le hm_anti hm_nn hpref
  rw [hdiag_rew, hmmse_rew, hsum_k_b, hsum_k_a]
  linarith

/-- **Existence of an optimal diagonal-eigenbasis encoder**:
For positive-definite covariance `K`, `0 < noiseVar`, and Schur-concave rate function `ρ` on
`nonnegOrthant d`, any rate-feasible encoder `W` is dominated in MMSE by a feasible diagonal-basis
encoder `W* = sortedEigenMatrix hK.isHermitian * diagonal s*` whose nonzero columns are
eigenvectors of `K`. -/
theorem exists_diag_encoder_le_mmseObj {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : IsSchurConcaveOn (nonnegOrthant d) ρ) {R : ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsRateFeasible K ρ R W) :
    ∃ s : Fin d → ℝ,
      let Wstar := sortedEigenMatrix hK.isHermitian * diagonal s
      IsRateFeasible K ρ R Wstar ∧
        mmseObj K noiseVar Wstar ≤ mmseObj K noiseVar W ∧
        NonzeroColsAreEigenvectors K Wstar := by
  obtain ⟨hW'_feas, hW'_mmse, hW'_diag⟩ :=
    diag_replacement_feasible_and_mmse_eq hK.posSemidef hσ hρ hW
  set W' := W * gramOrthogonal hK.posSemidef W
  set σSq := sortedEigenvalues hK.isHermitian
  set y' := decSort (latentVariances K W')
  set s := fun i : Fin d ↦ Real.sqrt (y' i / σSq i)
  refine ⟨s, ?_⟩
  obtain ⟨_, hlat, hmmse, heig⟩ := diagEncoder_properties hK.posSemidef hσ s
  have hσSq_pos : ∀ i, 0 < σSq i := sortedEigenvalues_pos hK
  have hy'_nn : ∀ i, 0 ≤ y' i := by
    intro i
    dsimp only [y']
    rw [decSort_eq_comp_sortDesc]
    exact latentVariances_nonneg hK.posSemidef W' _
  have hlat_eq : latentVariances K (sortedEigenMatrix hK.isHermitian * diagonal s) = y' := by
    rw [hlat]
    ext i
    dsimp only [s]
    rw [Real.sq_sqrt (div_nonneg (hy'_nn i) (hσSq_pos i).le),
      div_mul_cancel₀ _ (hσSq_pos i).ne']
  have hfeas : IsRateFeasible K ρ R (sortedEigenMatrix hK.isHermitian * diagonal s) := by
    rw [isRateFeasible_def, hlat_eq]
    have hperm : ρ y' = ρ (latentVariances K W') := by
      have hpi := isSchurConcaveOn_iff.mp hρ
      have hv1 : latentVariances K W' ∈ nonnegOrthant d :=
        fun j ↦ latentVariances_nonneg hK.posSemidef W' j
      have hv2 : y' ∈ nonnegOrthant d := hy'_nn
      have hmaj1 : MajorizedBy y' (latentVariances K W') := by
        dsimp only [y']
        rw [decSort_eq_comp_sortDesc]
        exact (MajorizedBy.refl _).comp_perm_left (Tuple.sortDesc _)
      have hmaj2 : MajorizedBy (latentVariances K W') y' := by
        dsimp only [y']
        have hcomp : latentVariances K W' =
            (latentVariances K W' ∘ ⇑(Tuple.sortDesc (latentVariances K W'))) ∘
              ⇑(Tuple.sortDesc (latentVariances K W')).symm := by
          ext j; simp
        rw [decSort_eq_comp_sortDesc]
        nth_rw 1 [hcomp]
        exact (MajorizedBy.refl _).comp_perm_left _
      exact le_antisymm (hpi hv1 hv2 hmaj2) (hpi hv2 hv1 hmaj1)
    exact hperm.le.trans hW'_feas
  have hle := diagMmseObj_le_mmseObj_of_gram_diag hK hσ hW'_diag
  refine ⟨hfeas, ?_, heig⟩
  linarith

end NormalizedDirectionsAndLowerBound

end Papers.arxiv_2106_02796
