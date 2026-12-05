module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lyons, J. J. P. Veerman, "Linear Nearest
   Neighbor Flocks with All Distinct Agents", arXiv:2102.09020,
   https://arxiv.org/abs/2102.09020, DOI: https://doi.org/10.1140/epjb/s10051-021-00163-2.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linear Nearest-Neighbor Flock Lattice System and Characteristic Polynomial Factorization

Formalization of Sections 1 and 2 of R. Lyons and J. J. P. Veerman,
*Linear Nearest Neighbor Flocks with All Distinct Agents* (`arXiv:2102.09020v1`).

## Main declarations
- **Cyclic shifts & DFT**: `Papers.arxiv_2102_09020.cyclicBackwardShift`,
  `Papers.arxiv_2102_09020.cyclicForwardShift`,
  `Papers.arxiv_2102_09020.cyclicForwardShift_mul_cyclicBackwardShift`,
  `Papers.arxiv_2102_09020.cyclicBackwardShift_mul_cyclicForwardShift`,
  `Papers.arxiv_2102_09020.dftVec`,
  `Papers.arxiv_2102_09020.cyclicForwardShift_mulVec_dftVec`,
  `Papers.arxiv_2102_09020.cyclicBackwardShift_mulVec_dftVec`.
- **Lattice, Laplacian & ODE**: `Papers.arxiv_2102_09020.agentIndexEquiv`,
  `Papers.arxiv_2102_09020.forwardNeighbor`,
  `Papers.arxiv_2102_09020.backwardNeighbor`, `Papers.arxiv_2102_09020.blockLaplacian`,
  `Papers.arxiv_2102_09020.blockLaplacian_eq_kronecker`,
  `Papers.arxiv_2102_09020.blockLaplacian_fin_one`,
  `Papers.arxiv_2102_09020.sum_blockLaplacian_row_eq_zero`,
  `Papers.arxiv_2102_09020.isSymm_blockLaplacian`,
  `Papers.arxiv_2102_09020.weightDiag`, `Papers.arxiv_2102_09020.flockSystemMatrix`,
  `Papers.arxiv_2102_09020.hasDerivAt_flockSystem_iff`,
  `Papers.arxiv_2102_09020.flockSystem_secondOrder_eq_of_hasDerivAt`.
- **Pencil & Spectral**: `Papers.arxiv_2102_09020.psiZero`, `Papers.arxiv_2102_09020.psiPos`,
  `Papers.arxiv_2102_09020.psiNeg`,
  `Papers.arxiv_2102_09020.psiNeg_add_psiZero_add_psiPos`,
  `Papers.arxiv_2102_09020.reducedPencilPoly`,
  `Papers.arxiv_2102_09020.reducedPencilMatrix`, `Papers.arxiv_2102_09020.charPolyPhi`,
  `Papers.arxiv_2102_09020.flockEigenvector`,
  `Papers.arxiv_2102_09020.flockSystemMatrix_mulVec_flockEigenvector_eq_iff`,
  `Papers.arxiv_2102_09020.charpoly_flockSystemMatrix_eq_prod`,
  `Papers.arxiv_2102_09020.isRoot_charpoly_flockSystemMatrix_iff`,
  `Papers.arxiv_2102_09020.monic_charPolyPhi`,
  `Papers.arxiv_2102_09020.natDegree_charPolyPhi`.
- **Block-matrix entry witness**: `Papers.arxiv_2102_09020.literalLine219BlockLaplacian`,
  `Papers.arxiv_2102_09020.literalLine219BlockLaplacian_rowSum_ne_zero`,
  `Papers.arxiv_2102_09020.literalLine219BlockLaplacian_counterexample`.

## Source correspondence
`Symm-Lapl-distinct-Gs-Body.tex` (`arXiv:2102.09020v1`, lines 63–437):
`\label{intro!eq_equofmotion}`,
`\label{nnsystem!cor_eigs_poly}`.

## Formalization Notes
- `Symm-Lapl-distinct-Gs-Body.tex:219` (`arXiv:2102.09020v1`): the `(p - 1, 0)` block prints
  `-\rho_{\eta,-1}^{(p-1)} P_+` instead of `-\rho_{\eta,1}^{(p-1)} P_+`, breaking row-sum zero
  when `\rho_{\eta,1}^{(p-1)} ≠ \rho_{\eta,-1}^{(p-1)}`
  (`Papers.arxiv_2102_09020.literalLine219BlockLaplacian_rowSum_ne_zero`,
  `Papers.arxiv_2102_09020.literalLine219BlockLaplacian_counterexample`).
- `Symm-Lapl-distinct-Gs-Body.tex:353–354, 361, 435` (`arXiv:2102.09020v1`): minor typographical
  notes in the display formulas, which write `v_m ⊗ ε` for `ε ⊗ v_m`, `ε_2` for `ε_1` in the
  second component of `ε`, and `\phi = \frac{2\pi i}{q} m` with an extraneous `i` at line 435.
-/

@[expose] public section
open scoped Matrix Kronecker
namespace Papers.arxiv_2102_09020
open Matrix Polynomial

private lemma fin_val_add_one {n : ℕ} [NeZero n] (a : Fin n) :
    ((a + 1 : Fin n) : ℕ) = if (a : ℕ) + 1 < n then (a : ℕ) + 1 else 0 := by
  have hn := NeZero.pos n; have ha := a.isLt; rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rw [Fin.val_add, show ((1 : Fin n) : ℕ) = 1 from by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)]
    split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
      rw [show (a : ℕ) + 1 = n by omega, Nat.mod_self]]
private lemma fin_val_sub_one {n : ℕ} [NeZero n] (a : Fin n) :
    ((a - 1 : Fin n) : ℕ) = if (a : ℕ) = 0 then n - 1 else (a : ℕ) - 1 := by
  have hn := NeZero.pos n; have ha := a.isLt; rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rw [Fin.val_sub, show ((1 : Fin n) : ℕ) = 1 from by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)]
    split_ifs with h
    · rw [h, add_zero]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show n - 1 + (a : ℕ) = (a : ℕ) - 1 + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a ≠ a + 1 :=
  fun h ↦ by have := congrArg Fin.val h; rw [fin_val_add_one] at this; split_ifs at this <;> omega
private lemma fin_add_one_val_of_lt {n : ℕ} [NeZero n] {a : Fin n} (h : (a : ℕ) + 1 < n) :
    ((a + 1 : Fin n) : ℕ) = (a : ℕ) + 1 := by rw [fin_val_add_one]; simp [h]
private lemma fin_last_add_one {n : ℕ} [NeZero n] :
    (⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ + 1 : Fin n) = 0 := by
  have := NeZero.pos n; rw [Fin.ext_iff, fin_val_add_one]; simp [show ¬(n - 1 + 1 < n) by omega]
private lemma fin_add_one_ne_add_two {p : ℕ} [NeZero p] (hp : 3 ≤ p) (α : Fin p) :
    α ≠ α + 1 + 1 := fun h ↦ by
  have h1 := congrArg Fin.val h; rw [fin_val_add_one] at h1
  by_cases ha : (α : ℕ) + 1 < p
  · rw [fin_add_one_val_of_lt ha] at h1; split_ifs at h1 <;> omega
  · have : (α : ℕ) + 1 = p := by have := α.isLt; omega
    have h0 : ((α + 1 : Fin p) : ℕ) = 0 := by rw [fin_val_add_one]; simp [ha]
    rw [h0] at h1; split_ifs at h1 <;> omega
private lemma fin_last_ne_one {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    (⟨p - 1, by omega⟩ : Fin p) ≠ 1 := by
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < p)]; omega
private lemma twistedShift_apply_eq {n : ℕ} [NeZero n] {R : Type*} [Zero R] [One R]
    (ε : R) (i j : Fin n) :
    Matrix.twistedShift n ε i j = if i = j + 1 then (if (i : ℕ) = 0 then ε else 1) else 0 := by
  have hn := NeZero.pos n; have hi := i.isLt; have hj := j.isLt
  have heq : i = j + 1 ↔ ((i : ℕ) = (j : ℕ) + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n)) := by
    rw [Fin.ext_iff, fin_val_add_one]; split_ifs <;> constructor <;> intro <;> omega
  rw [Matrix.twistedShift_apply]; by_cases hij : i = j + 1
  · simp only [eq_true hij, ↓reduceIte]; rcases heq.mp hij with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2, hn.ne'.symm]
  · have hnot := not_or.mp (mt heq.mpr hij); simp only [eq_false hij, ↓reduceIte, hnot.1]
    split_ifs with h
    · exact absurd h.2 (fun h2 ↦ hnot.2 ⟨h.1, h2⟩)
    · rfl

/-! ### Section 1: Cyclic shift matrices and DFT eigenvectors -/
section CyclicShifts
/-- The `q × q` cyclic backward shift matrix `P_-` sending component `k` to `k - 1`. -/
def cyclicBackwardShift (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := Matrix.twistedShift q 1
theorem cyclicBackwardShift_def (q : ℕ) : cyclicBackwardShift q = Matrix.twistedShift q 1 := rfl
/-- The `q × q` cyclic forward shift matrix `P_+` sending component `k` to `k + 1`. -/
def cyclicForwardShift (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := (Matrix.twistedShift q 1)ᵀ
theorem cyclicForwardShift_def (q : ℕ) : cyclicForwardShift q = (Matrix.twistedShift q 1)ᵀ := rfl
@[simp, grind =] theorem cyclicBackwardShift_apply (q : ℕ) [NeZero q] (i j : Fin q) :
    cyclicBackwardShift q i j = if i = j + 1 then 1 else 0 := by
  rw [cyclicBackwardShift_def, twistedShift_apply_eq]; split_ifs <;> rfl
@[simp, grind =] theorem cyclicForwardShift_apply (q : ℕ) [NeZero q] (i j : Fin q) :
    cyclicForwardShift q i j = if j = i + 1 then 1 else 0 := by
  rw [cyclicForwardShift_def, Matrix.transpose_apply, ← cyclicBackwardShift_def,
    cyclicBackwardShift_apply]
@[simp] theorem transpose_cyclicBackwardShift (q : ℕ) :
    (cyclicBackwardShift q)ᵀ = cyclicForwardShift q := rfl
@[simp] theorem transpose_cyclicForwardShift (q : ℕ) :
    (cyclicForwardShift q)ᵀ = cyclicBackwardShift q := by
  rw [cyclicForwardShift_def, Matrix.transpose_transpose, cyclicBackwardShift_def]
/-- `P_+ * P_- = I_q` for `[NeZero q]`. -/
theorem cyclicForwardShift_mul_cyclicBackwardShift (q : ℕ) [NeZero q] :
    cyclicForwardShift q * cyclicBackwardShift q = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i + 1)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show i + 1 ≠ j + 1 from fun h ↦ hij (add_right_cancel h)]
  · intro k _ hk; simp [cyclicForwardShift_apply, hk]
  · intro h; exact absurd (Finset.mem_univ (i + 1)) h
/-- `P_- * P_+ = I_q` for `[NeZero q]`. -/
theorem cyclicBackwardShift_mul_cyclicForwardShift (q : ℕ) [NeZero q] :
    cyclicBackwardShift q * cyclicForwardShift q = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i - 1)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro k _ hk; simp [cyclicBackwardShift_apply, show i ≠ k + 1 from
      fun h ↦ hk (eq_sub_of_add_eq h.symm)]
  · intro h; exact absurd (Finset.mem_univ (i - 1)) h
/-- Multiplying a vector by `P_+` shifts entries forward cyclically: `(P_+ v)_k = v_{k + 1}`. -/
@[simp, grind =] theorem cyclicForwardShift_mulVec {R : Type*} [CommRing R] (f : ℝ →+* R)
    (q : ℕ) [NeZero q] (v : Fin q → R) (k : Fin q) :
    ((cyclicForwardShift q).map f *ᵥ v) k = v (k + 1) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (k + 1)]
  · simp [cyclicForwardShift_apply]
  · intro j _ hj; simp [cyclicForwardShift_apply, hj]
  · intro h; exact absurd (Finset.mem_univ (k + 1)) h
/-- Multiplying a vector by `P_-` shifts entries backward cyclically: `(P_- v)_k = v_{k - 1}`. -/
@[simp, grind =] theorem cyclicBackwardShift_mulVec {R : Type*} [CommRing R] (f : ℝ →+* R)
    (q : ℕ) [NeZero q] (v : Fin q → R) (k : Fin q) :
    ((cyclicBackwardShift q).map f *ᵥ v) k = v (k - 1) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (k - 1)]
  · simp [cyclicBackwardShift_apply]
  · intro j _ hj; simp [cyclicBackwardShift_apply, show k ≠ j + 1 from
      fun h ↦ hj (eq_sub_of_add_eq h.symm)]
  · intro h; exact absurd (Finset.mem_univ (k - 1)) h
/-- The `m`-th DFT eigenvector `v_m` in `ℂ^q`, with `k`-th entry `exp (2π i m k / q)`. -/
noncomputable def dftVec (q : ℕ) (m : Fin q) (k : Fin q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * m * k / q)
theorem dftVec_def (q : ℕ) (m k : Fin q) :
    dftVec q m k = Complex.exp (2 * Real.pi * Complex.I * m * k / q) := rfl
@[simp, grind =] theorem dftVec_apply (q : ℕ) (m k : Fin q) :
    dftVec q m k = Complex.exp (2 * Real.pi * Complex.I * m * k / q) := rfl
theorem dftVec_zero {q : ℕ} [NeZero q] (m : Fin q) : dftVec q m 0 = 1 := by simp
theorem dftVec_ne_zero (q : ℕ) (m k : Fin q) : dftVec q m k ≠ 0 := Complex.exp_ne_zero _
private lemma dftVec_add_one {q : ℕ} [NeZero q] (m k : Fin q) :
    dftVec q m (k + 1) = Complex.exp (Complex.I * (2 * Real.pi * m / q)) * dftVec q m k := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [dftVec_def, dftVec_def, ← Complex.exp_add]; by_cases hk : (k : ℕ) + 1 < q
  · rw [fin_add_one_val_of_lt hk]; push_cast; congr 1; ring
  · have hk1 : (k : ℕ) + 1 = q := by have := k.isLt; omega
    have hval : ((k + 1 : Fin q) : ℕ) = 0 := by rw [fin_val_add_one]; simp [hk]
    rw [hval, Nat.cast_zero, mul_zero, zero_div]; symm
    calc Complex.exp (Complex.I * (2 * Real.pi * m / q) + 2 * Real.pi * Complex.I * m * k / q)
      _ = Complex.exp (2 * Real.pi * Complex.I * m * ((k : ℂ) + 1) / q) := by congr 1; ring
      _ = Complex.exp (2 * Real.pi * Complex.I * m * q / q) := by
            rw [show (k : ℂ) + 1 = (q : ℂ) by exact_mod_cast hk1]
      _ = Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) := by congr 1; field_simp [hq]
      _ = Complex.exp 0 := by rw [Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_zero]
private lemma dftVec_sub_one {q : ℕ} [NeZero q] (m k : Fin q) :
    dftVec q m (k - 1) = Complex.exp (-Complex.I * (2 * Real.pi * m / q)) * dftVec q m k := by
  have h1 := dftVec_add_one m (k - 1); rw [sub_add_cancel] at h1
  have h2 := congrArg (Complex.exp (-Complex.I * (2 * Real.pi * m / q)) * ·) h1
  rw [← mul_assoc, ← Complex.exp_add,
    show -Complex.I * (2 * Real.pi * m / q) + Complex.I * (2 * Real.pi * m / q) = 0 by ring,
    Complex.exp_zero, one_mul] at h2; exact h2.symm
/-- `v_m` is an eigenvector of `P_+` with eigenvalue `exp (2π i m / q)`. -/
theorem cyclicForwardShift_mulVec_dftVec (q : ℕ) (m : Fin q) :
    (cyclicForwardShift q).map Complex.ofReal *ᵥ dftVec q m =
      Complex.exp (Complex.I * (2 * Real.pi * m / q)) • dftVec q m := by
  have : NeZero q := ⟨(Fin.pos m).ne'⟩; ext k
  exact (cyclicForwardShift_mulVec Complex.ofRealHom q (dftVec q m) k).trans (dftVec_add_one m k)
/-- `v_m` is an eigenvector of `P_-` with eigenvalue `exp (-2π i m / q)`. -/
theorem cyclicBackwardShift_mulVec_dftVec (q : ℕ) (m : Fin q) :
    (cyclicBackwardShift q).map Complex.ofReal *ᵥ dftVec q m =
      Complex.exp (-Complex.I * (2 * Real.pi * m / q)) • dftVec q m := by
  have : NeZero q := ⟨(Fin.pos m).ne'⟩; ext k
  exact (cyclicBackwardShift_mulVec Complex.ofRealHom q (dftVec q m) k).trans (dftVec_sub_one m k)
/-- `posDFTMatrix q` diagonalizes `P_+` to `diag(exp (2π i m / q))`. -/
theorem conjTranspose_posDFTMatrix_mul_cyclicForwardShift_mul_posDFTMatrix (q : ℕ) [NeZero q] :
    (Matrix.posDFTMatrix q)ᴴ * (cyclicForwardShift q).map Complex.ofReal * Matrix.posDFTMatrix q =
      diagonal (fun m : Fin q ↦ Complex.exp (Complex.I * (2 * Real.pi * m / q))) := by
  have hdiag := Matrix.twistedShift_diagonalization (N := q) (ε := 1) one_pos
  rw [← cyclicBackwardShift_def, Matrix.twistedScaleDiag_one, inv_one, Matrix.one_mul,
    Matrix.mul_one] at hdiag
  have h := congrArg (fun M ↦ Matrix.posDFTMatrix q * M * (Matrix.posDFTMatrix q)ᴴ) hdiag
  conv_rhs at h => rw [Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.one_mul]
  have hT := congrArg Matrix.transpose h
  have hFHT : ((Matrix.posDFTMatrix q)ᴴ)ᵀ = (Matrix.posDFTMatrix q)ᴴ := by
    rw [Matrix.conjTranspose_posDFTMatrix]; ext i j
    simp only [Matrix.transpose_apply, Matrix.dftMatrix_apply]; congr 2; ring
  have hST : ((cyclicBackwardShift q).map Complex.ofReal)ᵀ =
      (cyclicForwardShift q).map Complex.ofReal := by
    rw [← Matrix.transpose_map, transpose_cyclicBackwardShift]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_posDFTMatrix, hFHT, hST,
    Matrix.diagonal_transpose, ← Matrix.mul_assoc] at hT
  refine hT.trans ?_; congr 1; ext m; simp only [Real.one_rpow, Complex.ofReal_one, one_mul]
  congr 1; ring
/-- `posDFTMatrix q` diagonalizes `P_-` to `diag(exp (-2π i m / q))`. -/
theorem conjTranspose_posDFTMatrix_mul_cyclicBackwardShift_mul_posDFTMatrix (q : ℕ) [NeZero q] :
    (Matrix.posDFTMatrix q)ᴴ * (cyclicBackwardShift q).map Complex.ofReal * Matrix.posDFTMatrix q =
      diagonal (fun m : Fin q ↦ Complex.exp (-Complex.I * (2 * Real.pi * m / q))) := by
  have hH := congrArg Matrix.conjTranspose
    (conjTranspose_posDFTMatrix_mul_cyclicForwardShift_mul_posDFTMatrix q)
  have hSH : ((cyclicForwardShift q).map Complex.ofReal)ᴴ =
      (cyclicBackwardShift q).map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hSH, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc] at hH
  refine hH.trans ?_; congr 1; ext m
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_div₀, map_ofNat, Complex.conj_natCast]
end CyclicShifts

/-! ### Section 2: Agent indexing, block Laplacian, system matrix, and ODE equivalence -/
section LatticeIndexing
/-- Equivalence identifying `(α, k) : Fin p × Fin q` with its 1D lattice position `k * p + α`. -/
def agentIndexEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) :=
  ((Equiv.prodComm (Fin p) (Fin q)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm q p))
theorem agentIndexEquiv_def (p q : ℕ) :
    agentIndexEquiv p q = ((Equiv.prodComm (Fin p) (Fin q)).trans finProdFinEquiv).trans
      (finCongr (Nat.mul_comm q p)) := rfl
@[simp, grind =] theorem agentIndexEquiv_apply {p q : ℕ} (α : Fin p) (k : Fin q) :
    (agentIndexEquiv p q (α, k) : ℕ) = (k : ℕ) * p + (α : ℕ) := by simp [agentIndexEquiv_def]; ring
@[simp, grind =] theorem agentIndexEquiv_symm_apply {p q : ℕ} [NeZero p] (n : Fin (p * q)) :
    (agentIndexEquiv p q).symm n =
      (⟨(n : ℕ) % p, Nat.mod_lt _ (NeZero.pos p)⟩,
       ⟨(n : ℕ) / p, Nat.div_lt_of_lt_mul (by
          have hn : (n : ℕ) < p * q := n.isLt; nlinarith)⟩) := by
  apply (agentIndexEquiv p q).injective; rw [Equiv.apply_symm_apply, Fin.ext_iff,
    agentIndexEquiv_apply]; exact (Nat.div_add_mod' (n : ℕ) p).symm
section
variable {p q : ℕ} [NeZero p] [NeZero q]
/-- Forward nearest neighbor of `(α, k)` along the `pq`-agent cycle. -/
def forwardNeighbor (x : Fin p × Fin q) : Fin p × Fin q :=
  (agentIndexEquiv p q).symm (agentIndexEquiv p q x + 1)
theorem forwardNeighbor_def (x : Fin p × Fin q) :
    forwardNeighbor x = (agentIndexEquiv p q).symm (agentIndexEquiv p q x + 1) := rfl
/-- Backward nearest neighbor of `(α, k)` along the `pq`-agent cycle. -/
def backwardNeighbor (x : Fin p × Fin q) : Fin p × Fin q :=
  (agentIndexEquiv p q).symm (agentIndexEquiv p q x - 1)
theorem backwardNeighbor_def (x : Fin p × Fin q) :
    backwardNeighbor x = (agentIndexEquiv p q).symm (agentIndexEquiv p q x - 1) := rfl
@[simp, grind =] theorem agentIndexEquiv_forwardNeighbor (x : Fin p × Fin q) :
    agentIndexEquiv p q (forwardNeighbor x) = agentIndexEquiv p q x + 1 :=
  Equiv.apply_symm_apply _ _
@[simp, grind =] theorem agentIndexEquiv_backwardNeighbor (x : Fin p × Fin q) :
    agentIndexEquiv p q (backwardNeighbor x) = agentIndexEquiv p q x - 1 :=
  Equiv.apply_symm_apply _ _
@[simp] theorem forwardNeighbor_backwardNeighbor (x : Fin p × Fin q) :
    forwardNeighbor (backwardNeighbor x) = x := by apply (agentIndexEquiv p q).injective; simp
@[simp] theorem backwardNeighbor_forwardNeighbor (x : Fin p × Fin q) :
    backwardNeighbor (forwardNeighbor x) = x := by apply (agentIndexEquiv p q).injective; simp
theorem eq_forwardNeighbor_iff_backwardNeighbor_eq (x y : Fin p × Fin q) :
    y = forwardNeighbor x ↔ x = backwardNeighbor y :=
  ⟨fun h ↦ h ▸ (backwardNeighbor_forwardNeighbor x).symm,
   fun h ↦ h ▸ (forwardNeighbor_backwardNeighbor y).symm⟩
/-- Explicit `(α, k)` coordinates of `forwardNeighbor (α, k)`: increments `α` modulo `p` and
increments `k` modulo `q` precisely on wrap-around `α + 1 = p`. -/
@[simp, grind =] theorem forwardNeighbor_apply (α : Fin p) (k : Fin q) :
    forwardNeighbor (α, k) = (α + 1, if (α : ℕ) + 1 = p then k + 1 else k) := by
  apply (agentIndexEquiv p q).injective; rw [agentIndexEquiv_forwardNeighbor, Fin.ext_iff,
    fin_val_add_one, agentIndexEquiv_apply, agentIndexEquiv_apply]
  have hp := NeZero.pos p; have hα := α.isLt; have hk := k.isLt
  have hk_lt : ∀ m : ℕ, m < q → m * p + p ≤ p * q := fun m hm ↦ by
    have : (m + 1) * p ≤ q * p := Nat.mul_le_mul_right p hm; nlinarith [mul_comm q p]
  by_cases hαp : (α : ℕ) + 1 = p
  · have hα1 : ((α + 1 : Fin p) : ℕ) = 0 := by rw [fin_val_add_one]; simp [hαp]
    simp only [hαp, ↓reduceIte, hα1, add_zero]; by_cases hkq : (k : ℕ) + 1 = q
    · have hk1 : ((k + 1 : Fin q) : ℕ) = 0 := by rw [fin_val_add_one]; simp [hkq]
      simp [show (k : ℕ) * p + (α : ℕ) + 1 = p * q by nlinarith [mul_comm q p], hk1]
    · have htot : (k : ℕ) * p + (α : ℕ) + 1 < p * q := by
        have := hk_lt ((k : ℕ) + 1) (by omega); nlinarith
      simp only [ite_true, htot, fin_add_one_val_of_lt (by omega : (k : ℕ) + 1 < q)]
      rw [add_assoc, hαp]; ring
  · simp [hαp, show (k : ℕ) * p + (α : ℕ) + 1 < p * q by have := hk_lt k hk; omega,
      fin_add_one_val_of_lt (show (α : ℕ) + 1 < p by omega)]; ring
/-- Explicit `(α, k)` coordinates of `backwardNeighbor (α, k)`: decrements `α` modulo `p` and
decrements `k` modulo `q` precisely on wrap-around `α = 0`. -/
@[simp, grind =] theorem backwardNeighbor_apply (α : Fin p) (k : Fin q) :
    backwardNeighbor (α, k) = (α - 1, if (α : ℕ) = 0 then k - 1 else k) := by
  symm; rw [← eq_forwardNeighbor_iff_backwardNeighbor_eq, forwardNeighbor_apply, sub_add_cancel]
  have hα0 : (((α - 1 : Fin p) : ℕ) + 1 = p) ↔ (α : ℕ) = 0 := by
    have hp := NeZero.pos p; have hα := α.isLt; rw [fin_val_sub_one]
    split_ifs <;> constructor <;> intro <;> omega
  by_cases h0 : (α : ℕ) = 0 <;> simp [h0, hα0]
end
end LatticeIndexing

section BlockLaplacianTheory

/-- The `pq × pq` nearest-neighbor coupling Laplacian `L` indexed on `Fin p × Fin q`. -/
def blockLaplacian {p : ℕ} (q : ℕ) [NeZero p] [NeZero q] (ρPos ρNeg : Fin p → ℝ) :
    Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ :=
  Matrix.of fun x y ↦ -(if y = x then 1 else 0) -
    (if y = forwardNeighbor x then ρPos x.1 else 0) -
    (if y = backwardNeighbor x then ρNeg x.1 else 0)
theorem blockLaplacian_def {p : ℕ} (q : ℕ) [NeZero p] [NeZero q] (ρPos ρNeg : Fin p → ℝ) :
    blockLaplacian q ρPos ρNeg = Matrix.of fun x y ↦ -(if y = x then 1 else 0) -
      (if y = forwardNeighbor x then ρPos x.1 else 0) -
      (if y = backwardNeighbor x then ρNeg x.1 else 0) := rfl
@[simp, grind =] theorem blockLaplacian_apply {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) (x y : Fin p × Fin q) :
    blockLaplacian q ρPos ρNeg x y = -(if y = x then 1 else 0) -
      (if y = forwardNeighbor x then ρPos x.1 else 0) -
      (if y = backwardNeighbor x then ρNeg x.1 else 0) := rfl

/-- Action of `blockLaplacian` on a vector `u : Fin p × Fin q → R`. -/
theorem blockLaplacian_mulVec {p : ℕ} (q : ℕ) [NeZero p] [NeZero q] (ρPos ρNeg : Fin p → ℝ)
    {R : Type*} [CommRing R] (f : ℝ →+* R) (u : Fin p × Fin q → R) (x : Fin p × Fin q) :
    ((blockLaplacian q ρPos ρNeg).map f *ᵥ u) x =
      -(u x + f (ρPos x.1) * u (forwardNeighbor x) + f (ρNeg x.1) * u (backwardNeighbor x)) := by
  simp only [mulVec, dotProduct, Matrix.map_apply, blockLaplacian_apply, map_sub, map_neg,
    apply_ite f, map_one, map_zero, sub_mul, neg_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma blockLaplacian_fwd_entry {p q : ℕ} [NeZero p] [NeZero q] (ρPos : Fin p → ℝ)
    (α β : Fin p) (k l : Fin q) :
    (if (β, l) = forwardNeighbor (α, k) then ρPos α else 0) =
      ((diagonal ρPos * (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ)ᵀ) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℝ) +
        (diagonal ρPos * ((Matrix.twistedShift p (1 : ℝ))ᵀ -
          (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ)ᵀ)) ⊗ₖ
          cyclicForwardShift q) (α, k) (β, l) := by
  have hsd : ((Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ)ᵀ) α β =
      if β = α + 1 ∧ (α : ℕ) + 1 ≠ p then 1 else 0 := by
    simp only [Matrix.transpose_apply, Matrix.subdiagShift_apply]
    have hα := α.isLt; have hβ := β.isLt; by_cases hwrap : (α : ℕ) + 1 = p
    · simp [hwrap, show (β : ℕ) ≠ p by omega]
    · simp [hwrap, show (β : ℕ) = (α : ℕ) + 1 ↔ β = α + 1 by
        rw [Fin.ext_iff, fin_add_one_val_of_lt (by omega)]]
  have htw : ((Matrix.twistedShift p (1 : ℝ))ᵀ) α β = if β = α + 1 then 1 else 0 := by
    rw [Matrix.transpose_apply, twistedShift_apply_eq]; split_ifs <;> rfl
  simp only [forwardNeighbor_apply, Prod.mk.injEq, Matrix.add_apply, kroneckerMap_apply,
    diagonal_mul, Matrix.sub_apply, htw, hsd, Matrix.one_apply, cyclicForwardShift_apply]
  by_cases hwrap : (α : ℕ) + 1 = p <;> by_cases hβ : β = α + 1
  · by_cases hl : l = k + 1 <;> simp [hwrap, hβ, hl]
  · simp [hwrap, eq_false hβ]
  · by_cases hl : l = k
    · subst hl; simp [hwrap, hβ]
    · simp [hwrap, hβ, hl, Ne.symm hl]
  · simp [hwrap, eq_false hβ]
private lemma blockLaplacian_bwd_entry {p q : ℕ} [NeZero p] [NeZero q] (ρNeg : Fin p → ℝ)
    (α β : Fin p) (k l : Fin q) :
    (if (β, l) = backwardNeighbor (α, k) then ρNeg α else 0) =
      ((diagonal ρNeg * (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℝ) +
        (diagonal ρNeg * (Matrix.twistedShift p (1 : ℝ) -
          (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ))) ⊗ₖ
          cyclicBackwardShift q) (α, k) (β, l) := by
  have hsd : (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ) α β =
      if β = α - 1 ∧ (α : ℕ) ≠ 0 then 1 else 0 := by
    rw [Matrix.subdiagShift_apply]; have hp := NeZero.pos p; have hα := α.isLt
    by_cases h0 : (α : ℕ) = 0
    · simp [h0]
    · simp [h0, show (α : ℕ) = (β : ℕ) + 1 ↔ β = α - 1 by
        rw [← (eq_comm.trans eq_sub_iff_add_eq.symm : α = β + 1 ↔ β = α - 1), Fin.ext_iff,
          fin_val_add_one]; split_ifs <;> constructor <;> intro <;> omega]
  simp only [backwardNeighbor_apply, Prod.mk.injEq, Matrix.add_apply, kroneckerMap_apply,
    diagonal_mul, Matrix.sub_apply, twistedShift_apply_eq, hsd, Matrix.one_apply,
    cyclicBackwardShift_apply, show (α = β + 1) ↔ (β = α - 1) from
      eq_comm.trans eq_sub_iff_add_eq.symm]
  have hlk : (l = k - 1) ↔ (k = l + 1) := eq_sub_iff_add_eq.trans eq_comm
  by_cases hα0 : (α : ℕ) = 0 <;> by_cases hβ : β = α - 1
  · by_cases hl : l = k - 1 <;> [simp [hα0, eq_true hβ, eq_true hl, eq_true (hlk.mp hl)];
      simp [hα0, eq_true hβ, eq_false hl, eq_false (mt hlk.mpr hl)]]
  · simp [hα0, eq_false hβ]
  · by_cases hl : l = k
    · subst hl; simp [hα0, hβ]
    · simp [hα0, hβ, hl, Ne.symm hl]
  · simp [hα0, eq_false hβ]
/-- Kronecker decomposition of `blockLaplacian q ρPos ρNeg` valid uniformly for all `p, q ≥ 1`. -/
theorem blockLaplacian_eq_kronecker {p : ℕ} (q : ℕ) [NeZero p] [NeZero q] (ρPos ρNeg : Fin p → ℝ) :
    blockLaplacian q ρPos ρNeg =
      -(1 : Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ) -
        (diagonal ρPos * (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ)ᵀ) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℝ) -
        (diagonal ρPos * ((Matrix.twistedShift p (1 : ℝ))ᵀ -
          (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ)ᵀ)) ⊗ₖ cyclicForwardShift q -
        (diagonal ρNeg * (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℝ) -
        (diagonal ρNeg * (Matrix.twistedShift p (1 : ℝ) -
          (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℝ))) ⊗ₖ cyclicBackwardShift q := by
  ext ⟨α, k⟩ ⟨β, l⟩
  rw [blockLaplacian_apply, show (if (β, l) = (α, k) then (1 : ℝ) else 0) =
      (1 : Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ) (α, k) (β, l) by simp [Matrix.one_apply,
      eq_comm], blockLaplacian_fwd_entry, blockLaplacian_bwd_entry]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply]; ring
/-- When `p = 1`, `blockLaplacian` collapses to `-1 - ρPos 0 • (1 ⊗ₖ P_+) - ρNeg 0 • (1 ⊗ₖ P_-)`.
-/
theorem blockLaplacian_fin_one (q : ℕ) [NeZero q] (ρPos ρNeg : Fin 1 → ℝ) :
    blockLaplacian q ρPos ρNeg =
      -(1 : Matrix (Fin 1 × Fin q) (Fin 1 × Fin q) ℝ) -
        ρPos 0 • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ cyclicForwardShift q) -
        ρNeg 0 • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ cyclicBackwardShift q) := by
  rw [blockLaplacian_eq_kronecker,
    show (Matrix.subdiagShift 1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 from by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.subdiagShift_apply],
    show Matrix.twistedShift 1 (1 : ℝ) = 1 from by ext i j; fin_cases i; fin_cases j; simp,
    show diagonal ρPos = ρPos 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) from by
      ext i j; fin_cases i; fin_cases j; simp,
    show diagonal ρNeg = ρNeg 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) from by
      ext i j; fin_cases i; fin_cases j; simp]
  simp only [transpose_zero, transpose_one, sub_zero, smul_mul_assoc,
    Matrix.mul_zero, Matrix.smul_kronecker, Matrix.zero_kronecker, smul_zero, Matrix.mul_one,
    sub_zero]
/-- Diagonal `(α, α)` block of `blockLaplacian` when `2 ≤ p` is `-1`. -/
theorem blockLaplacian_block_diag {p : ℕ} [NeZero p] (hp : 2 ≤ p) (q : ℕ) [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) (α : Fin p) (k l : Fin q) :
    blockLaplacian q ρPos ρNeg (α, k) (α, l) = -(1 : Matrix (Fin q) (Fin q) ℝ) k l := by
  have hf := fin_add_one_ne_self hp α
  simp [blockLaplacian_apply, Matrix.one_apply, eq_comm, hf,
    show α ≠ α - 1 from fun h ↦ hf (eq_add_of_sub_eq h.symm)]
/-- For `p = 2`, the `(0, 1)` block of `blockLaplacian` is `-ρPos 0 • 1 - ρNeg 0 • P_-`. -/
theorem blockLaplacian_fin_two_zero_one (q : ℕ) [NeZero q] (ρPos ρNeg : Fin 2 → ℝ) (k l : Fin q) :
    blockLaplacian q ρPos ρNeg (0, k) (1, l) =
      (-ρPos 0 • (1 : Matrix (Fin q) (Fin q) ℝ) - ρNeg 0 • cyclicBackwardShift q) k l := by
  simp only [blockLaplacian_apply, forwardNeighbor_apply, backwardNeighbor_apply, Prod.mk.injEq,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, cyclicBackwardShift_apply, smul_eq_mul,
    eq_false (by decide : ¬((1 : Fin 2) = 0)), eq_true (by decide : (1 : Fin 2) = 0 + 1),
    eq_true (by decide : (1 : Fin 2) = 0 - 1), eq_false (by decide : ¬((0 : Fin 2).val + 1 = 2)),
    eq_true (by decide : (0 : Fin 2).val = 0), false_and, ↓reduceIte, true_and, eq_comm (a := l),
    sub_eq_iff_eq_add]; split_ifs <;> ring
/-- For `p = 2`, the `(1, 0)` block of `blockLaplacian` is `-ρNeg 1 • 1 - ρPos 1 • P_+`. -/
theorem blockLaplacian_fin_two_one_zero (q : ℕ) [NeZero q] (ρPos ρNeg : Fin 2 → ℝ) (k l : Fin q) :
    blockLaplacian q ρPos ρNeg (1, k) (0, l) =
      (-ρNeg 1 • (1 : Matrix (Fin q) (Fin q) ℝ) - ρPos 1 • cyclicForwardShift q) k l := by
  simp only [blockLaplacian_apply, forwardNeighbor_apply, backwardNeighbor_apply, Prod.mk.injEq,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, cyclicForwardShift_apply, smul_eq_mul,
    eq_false (by decide : ¬((0 : Fin 2) = 1)), eq_true (by decide : (0 : Fin 2) = 1 + 1),
    eq_true (by decide : (0 : Fin 2) = 1 - 1), eq_true (by decide : (1 : Fin 2).val + 1 = 2),
    eq_false (by decide : ¬((1 : Fin 2).val = 0)), false_and, ↓reduceIte, true_and,
    eq_comm (a := l)]; split_ifs <;> ring
/-- For `3 ≤ p`, superdiagonal `(α, α + 1)` block (`α + 1 < p`) is `-ρPos α • 1`. -/
theorem blockLaplacian_block_superdiag {p : ℕ} [NeZero p] (hp : 3 ≤ p) (q : ℕ) [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) {α : Fin p} (hα : (α : ℕ) + 1 < p) (k l : Fin q) :
    blockLaplacian q ρPos ρNeg (α, k) (α + 1, l) =
      (-ρPos α • (1 : Matrix (Fin q) (Fin q) ℝ)) k l := by
  have hne2 : α + 1 ≠ α - 1 := fun h ↦ (fin_add_one_ne_add_two hp α) (eq_add_of_sub_eq h.symm)
  simp [blockLaplacian_apply, eq_false hne2, hα.ne, show p ≠ 1 by omega, Matrix.one_apply,
    eq_comm]; split_ifs <;> ring
/-- For `3 ≤ p`, subdiagonal `(α + 1, α)` block (`α + 1 < p`) is `-ρNeg (α + 1) • 1`. -/
theorem blockLaplacian_block_subdiag {p : ℕ} [NeZero p] (hp : 3 ≤ p) (q : ℕ) [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) {α : Fin p} (hα : (α : ℕ) + 1 < p) (k l : Fin q) :
    blockLaplacian q ρPos ρNeg (α + 1, k) (α, l) =
      (-ρNeg (α + 1) • (1 : Matrix (Fin q) (Fin q) ℝ)) k l := by
  simp [blockLaplacian_apply, fin_add_one_ne_self (by omega) α, fin_add_one_ne_add_two hp α,
    fin_add_one_val_of_lt hα, Matrix.one_apply, eq_comm]; split_ifs <;> ring
/-- For `3 ≤ p`, top-right `(0, p - 1)` block of `blockLaplacian` is `-ρNeg 0 • P_-`. -/
theorem blockLaplacian_block_topRight {p : ℕ} [NeZero p] (hp : 3 ≤ p) (q : ℕ) [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) (k l : Fin q) :
    blockLaplacian q ρPos ρNeg (0, k) (⟨p - 1, by omega⟩, l) =
      (-ρNeg 0 • cyclicBackwardShift q) k l := by
  simp [blockLaplacian_apply, eq_false (by simp [Fin.ext_iff]; omega :
      (⟨p - 1, by omega⟩ : Fin p) ≠ 0), eq_false (fin_last_ne_one hp),
    show (0 - 1 : Fin p) = ⟨p - 1, by omega⟩ from by rw [Fin.ext_iff, fin_val_sub_one]; simp,
    show (1 : ℕ) ≠ p by omega, cyclicBackwardShift_apply, eq_sub_iff_add_eq.trans eq_comm]
  split_ifs <;> ring
/-- For `3 ≤ p`, bottom-left `(p - 1, 0)` block of `blockLaplacian` is `-ρPos (p - 1) • P_+`. -/
theorem blockLaplacian_block_botLeft {p : ℕ} [NeZero p] (hp : 3 ≤ p) (q : ℕ) [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) (k l : Fin q) :
    blockLaplacian q ρPos ρNeg (⟨p - 1, by omega⟩, k) (0, l) =
      (-ρPos ⟨p - 1, by omega⟩ • cyclicForwardShift q) k l := by
  have hne2 : (0 : Fin p) ≠ ⟨p - 1, by omega⟩ - 1 := fun h ↦ by
    have := congrArg Fin.val h; rw [fin_val_sub_one] at this; simp at this
    split_ifs at this <;> omega
  simp [blockLaplacian_apply, eq_false (by simp [Fin.ext_iff]; omega :
      (0 : Fin p) ≠ ⟨p - 1, by omega⟩), eq_false hne2, fin_last_add_one,
    show p - 1 + 1 = p by omega, cyclicForwardShift_apply, eq_comm]; split_ifs <;> ring
/-- Outside the diagonal, `(α, α + 1)`, and `(α, α - 1)` blocks, entries vanish. -/
theorem blockLaplacian_block_zero_of_ne {p : ℕ} [NeZero p] (q : ℕ) [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) {α β : Fin p} (h0 : β ≠ α) (hf : β ≠ α + 1) (hb : β ≠ α - 1)
    (k l : Fin q) : blockLaplacian q ρPos ρNeg (α, k) (β, l) = 0 := by
  simp [blockLaplacian_apply, h0, hf, hb]
/-- If `∀ α, ρNeg α + 1 + ρPos α = 0`, every row of `blockLaplacian` sums to `0`. -/
theorem sum_blockLaplacian_row_eq_zero {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    {ρPos ρNeg : Fin p → ℝ} (hsum : ∀ α, ρNeg α + 1 + ρPos α = 0) (x : Fin p × Fin q) :
    ∑ y : Fin p × Fin q, blockLaplacian q ρPos ρNeg x y = 0 := by
  simp only [blockLaplacian_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith [hsum x.1]
/-- If `ρPos α = -1/2` and `ρNeg α = -1/2` for all `α`, then `blockLaplacian` is symmetric. -/
theorem isSymm_blockLaplacian {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    {ρPos ρNeg : Fin p → ℝ} (h : ∀ α, ρPos α = -1 / 2 ∧ ρNeg α = -1 / 2) :
    (blockLaplacian q ρPos ρNeg).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, blockLaplacian_apply, (h x.1).1, (h x.1).2,
    (h y.1).1, (h y.1).2]
  conv_lhs => simp only [← (eq_comm : (y = x) ↔ (x = y)),
    ← eq_forwardNeighbor_iff_backwardNeighbor_eq x y,
    ← (eq_forwardNeighbor_iff_backwardNeighbor_eq y x).symm]
  ring
/-- Variant of `blockLaplacian` for `p = 3, q = 2` placing `-ρNeg 2 • P_+` instead of
`-ρPos 2 • P_+` in the `(2, 0)` block. -/
def literalLine219BlockLaplacian (ρPos ρNeg : Fin 3 → ℝ) :
    Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun x y ↦ if x.1 = 2 ∧ y.1 = 0 then -(ρNeg 2) * cyclicForwardShift 2 x.2 y.2
    else blockLaplacian 2 ρPos ρNeg x y
theorem literalLine219BlockLaplacian_def (ρPos ρNeg : Fin 3 → ℝ) :
    literalLine219BlockLaplacian ρPos ρNeg = Matrix.of fun x y ↦
      if x.1 = 2 ∧ y.1 = 0 then -(ρNeg 2) * cyclicForwardShift 2 x.2 y.2
      else blockLaplacian 2 ρPos ρNeg x y := rfl
@[simp, grind =] theorem literalLine219BlockLaplacian_apply (ρPos ρNeg : Fin 3 → ℝ)
    (x y : Fin 3 × Fin 2) : literalLine219BlockLaplacian ρPos ρNeg x y =
      if x.1 = 2 ∧ y.1 = 0 then -(ρNeg 2) * cyclicForwardShift 2 x.2 y.2
      else blockLaplacian 2 ρPos ρNeg x y := rfl
/-- Under `ρNeg α + 1 + ρPos α = 0`, whenever `ρPos 2 ≠ ρNeg 2`, the `(2, 0)`-modified matrix
`literalLine219BlockLaplacian ρPos ρNeg` has nonzero row sum in block row `2`. -/
theorem literalLine219BlockLaplacian_rowSum_ne_zero {ρPos ρNeg : Fin 3 → ℝ}
    (hsum : ∀ α : Fin 3, ρNeg α + 1 + ρPos α = 0) (hne : ρPos 2 ≠ ρNeg 2) (k : Fin 2) :
    ∑ y : Fin 3 × Fin 2, literalLine219BlockLaplacian ρPos ρNeg (2, k) y ≠ 0 := by
  have hsplit : ∀ y : Fin 3 × Fin 2, literalLine219BlockLaplacian ρPos ρNeg (2, k) y =
      blockLaplacian 2 ρPos ρNeg (2, k) y +
        (if y.1 = 0 then (ρPos 2 - ρNeg 2) * cyclicForwardShift 2 k y.2 else 0) := by
    intro ⟨β, l⟩; fin_cases β
    · have hbot := blockLaplacian_block_botLeft (p := 3) le_rfl 2 ρPos ρNeg k l
      simp only [show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, Matrix.smul_apply,
        smul_eq_mul] at hbot
      change literalLine219BlockLaplacian ρPos ρNeg (2, k) (0, l) =
        blockLaplacian 2 ρPos ρNeg (2, k) (0, l) +
          if (0 : Fin 3) = 0 then (ρPos 2 - ρNeg 2) * cyclicForwardShift 2 k l else 0
      simp only [literalLine219BlockLaplacian_apply, ↓reduceIte, and_self]
      rw [hbot]; simp; split_ifs <;> ring
    · simp
    · simp
  simp_rw [hsplit, Finset.sum_add_distrib, sum_blockLaplacian_row_eq_zero 2 hsum, zero_add,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · simp [Finset.sum_ite_eq', sub_ne_zero.mpr hne]
  · intro β _ hβ; simp [hβ]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin 3)) h
/-- Concrete `p = 3, q = 2` witness showing that `literalLine219BlockLaplacian` fails row-sum zero
in block row `2` even when every row satisfies `ρNeg α + 1 + ρPos α = 0`. -/
theorem literalLine219BlockLaplacian_counterexample :
    let ρPos : Fin 3 → ℝ := fun | 0 => -1 / 2 | 1 => -1 / 2 | 2 => -1 / 3
    let ρNeg : Fin 3 → ℝ := fun | 0 => -1 / 2 | 1 => -1 / 2 | 2 => -2 / 3
    (∀ α : Fin 3, ρNeg α + 1 + ρPos α = 0) ∧
      ∑ y : Fin 3 × Fin 2, literalLine219BlockLaplacian ρPos ρNeg (2, 0) y ≠ 0 := by
  dsimp only; let ρPos : Fin 3 → ℝ := fun | 0 => -1 / 2 | 1 => -1 / 2 | 2 => -1 / 3
  let ρNeg : Fin 3 → ℝ := fun | 0 => -1 / 2 | 1 => -1 / 2 | 2 => -2 / 3
  have hsum : ∀ α : Fin 3, ρNeg α + 1 + ρPos α = 0 := fun α ↦ by fin_cases α <;> norm_num
  exact ⟨hsum, literalLine219BlockLaplacian_rowSum_ne_zero hsum (by norm_num) 0⟩
/-- Diagonal weight matrix `G_η` scaling each row of type `α` by `g α`. -/
def weightDiag {p : ℕ} (q : ℕ) (g : Fin p → ℝ) : Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ :=
  diagonal fun x ↦ g x.1
theorem weightDiag_def {p : ℕ} (q : ℕ) (g : Fin p → ℝ) :
    weightDiag q g = diagonal fun x ↦ g x.1 := rfl
@[simp, grind =] theorem weightDiag_apply {p : ℕ} (q : ℕ) (g : Fin p → ℝ) (x y : Fin p × Fin q) :
    weightDiag q g x y = if x = y then g x.1 else 0 := rfl
theorem weightDiag_eq_diagonal_kronecker_one {p : ℕ} (q : ℕ) (g : Fin p → ℝ) :
    weightDiag q g = diagonal g ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ) := by
  ext ⟨α, k⟩ ⟨β, l⟩; simp only [weightDiag_apply, kroneckerMap_apply, diagonal_apply,
    Matrix.one_apply, Prod.mk.injEq]; by_cases hα : α = β <;> by_cases hk : k = l <;> simp [hα, hk]
@[simp] theorem weightDiag_mulVec {p : ℕ} (q : ℕ) (g : Fin p → ℝ) {R : Type*} [CommRing R]
    (f : ℝ →+* R) (u : Fin p × Fin q → R) (x : Fin p × Fin q) :
    ((weightDiag q g).map f *ᵥ u) x = f (g x.1) * u x := by
  rw [weightDiag_def, diagonal_map (map_zero _), mulVec_diagonal]
/-- The `2pq × 2pq` first-order linear flock system matrix `fromBlocks 0 1 (G_x L_x) (G_v L_v)`. -/
def flockSystemMatrix {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) :
    Matrix ((Fin p × Fin q) ⊕ (Fin p × Fin q)) ((Fin p × Fin q) ⊕ (Fin p × Fin q)) ℝ :=
  fromBlocks 0 1 (weightDiag q gx * blockLaplacian q ρxPos ρxNeg)
    (weightDiag q gv * blockLaplacian q ρvPos ρvNeg)
theorem flockSystemMatrix_def {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) :
    flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg =
      fromBlocks 0 1 (weightDiag q gx * blockLaplacian q ρxPos ρxNeg)
        (weightDiag q gv * blockLaplacian q ρvPos ρvNeg) := rfl
@[simp, grind =] theorem flockSystemMatrix_mulVec {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (z v : Fin p × Fin q → ℝ) :
    flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg *ᵥ Sum.elim z v =
      Sum.elim v (fun x ↦
        -gx x.1 * (z x + ρxPos x.1 * z (forwardNeighbor x) + ρxNeg x.1 * z (backwardNeighbor x)) -
          gv x.1 * (v x + ρvPos x.1 * v (forwardNeighbor x) +
            ρvNeg x.1 * v (backwardNeighbor x))) := by
  rw [flockSystemMatrix_def, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  congr 1; ext x
  have hid (M : Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ) : M.map (RingHom.id ℝ) = M := by ext; rfl
  have hx := blockLaplacian_mulVec q ρxPos ρxNeg (RingHom.id ℝ) z x
  have hv := blockLaplacian_mulVec q ρvPos ρvNeg (RingHom.id ℝ) v x
  have hgx := weightDiag_mulVec q gx (RingHom.id ℝ) (blockLaplacian q ρxPos ρxNeg *ᵥ z) x
  have hgv := weightDiag_mulVec q gv (RingHom.id ℝ) (blockLaplacian q ρvPos ρvNeg *ᵥ v) x
  simp only [Pi.add_apply, show (z ⊕ᵥ v) ∘ Sum.inl = z from rfl,
    show (z ⊕ᵥ v) ∘ Sum.inr = v from rfl, ← mulVec_mulVec]
  simp only [hid, RingHom.id_apply] at hx hv hgx hgv; rw [hgx, hgv, hx, hv]; ring
/-- Exact equivalence between a trajectory `(Z, V)` solving `(Z, V)' = flockSystemMatrix *ᵥ (Z, V)`
at time `t` and the componentwise nearest-neighbor coupled ODE system. -/
theorem hasDerivAt_flockSystem_iff {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) (Z V : ℝ → Fin p × Fin q → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Sum.elim (Z s) (V s))
        (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg *ᵥ Sum.elim (Z t) (V t)) t ↔
      ∀ x : Fin p × Fin q, HasDerivAt (fun s ↦ Z s x) (V t x) t ∧
        HasDerivAt (fun s ↦ V s x)
          (-gx x.1 * (Z t x + ρxPos x.1 * Z t (forwardNeighbor x) +
              ρxNeg x.1 * Z t (backwardNeighbor x)) -
            gv x.1 * (V t x + ρvPos x.1 * V t (forwardNeighbor x) +
              ρvNeg x.1 * V t (backwardNeighbor x))) t := by
  rw [hasDerivAt_pi, flockSystemMatrix_mulVec]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, forall_and]
/-- Second-order ODE identity for every solution `(Z, V)` of the first-order matrix system:
`d² z_x / dt² = -g_x (z_x + ρ_{x,1} z_{x+1} + ρ_{x,-1} z_{x-1}) - g_v (...)`. -/
theorem flockSystem_secondOrder_eq_of_hasDerivAt {p : ℕ} (q : ℕ) [NeZero p] [NeZero q]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ) {Z V : ℝ → Fin p × Fin q → ℝ} {t : ℝ}
    (h : ∀ s, HasDerivAt (fun u ↦ Sum.elim (Z u) (V u))
      (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg *ᵥ Sum.elim (Z s) (V s)) s)
    (x : Fin p × Fin q) :
    deriv (deriv (fun s ↦ Z s x)) t =
      -gx x.1 * (Z t x + ρxPos x.1 * Z t (forwardNeighbor x) +
          ρxNeg x.1 * Z t (backwardNeighbor x)) -
        gv x.1 * (deriv (fun s ↦ Z s x) t +
          ρvPos x.1 * deriv (fun s ↦ Z s (forwardNeighbor x)) t +
          ρvNeg x.1 * deriv (fun s ↦ Z s (backwardNeighbor x)) t) := by
  have hderiv (s : ℝ) (y : Fin p × Fin q) : deriv (fun u ↦ Z u y) s = V s y :=
    ((hasDerivAt_flockSystem_iff q gx gv ρxPos ρxNeg ρvPos ρvNeg Z V s).mp (h s) y).1.deriv
  have hV := ((hasDerivAt_flockSystem_iff q gx gv ρxPos ρxNeg ρvPos ρvNeg Z V t).mp (h t) x).2
  rw [show deriv (fun s ↦ Z s x) = fun s ↦ V s x from funext fun s ↦ hderiv s x,
    hV.deriv, hderiv, hderiv]
end BlockLaplacianTheory

/-! ### Section 3: Coupling polynomials, reduced pencil, Proposition 2.1, and Corollary 2.2 -/
section CouplingPolynomials
/-- Diagonal linear coupling polynomial `ψ_0^{(α)}(ν) = g_v^{(α)} ν + g_x^{(α)}`. -/
noncomputable def psiZero {p : ℕ} (gx gv : Fin p → ℝ) (α : Fin p) : ℂ[X] :=
  C (gv α : ℂ) * X + C (gx α : ℂ)
theorem psiZero_def {p : ℕ} (gx gv : Fin p → ℝ) (α : Fin p) :
    psiZero gx gv α = C (gv α : ℂ) * X + C (gx α : ℂ) := rfl
@[simp, grind =] theorem eval_psiZero {p : ℕ} (gx gv : Fin p → ℝ) (α : Fin p) (ν : ℂ) :
    (psiZero gx gv α).eval ν = (gv α : ℂ) * ν + (gx α : ℂ) := by simp [psiZero_def]
/-- Forward coupling polynomial
`ψ_1^{(α)}(ν) = g_v^{(α)} ρ_{v,1}^{(α)} ν + g_x^{(α)} ρ_{x,1}^{(α)}`. -/
noncomputable def psiPos {p : ℕ} (gx gv ρxPos ρvPos : Fin p → ℝ) (α : Fin p) : ℂ[X] :=
  C ((gv α * ρvPos α : ℝ) : ℂ) * X + C ((gx α * ρxPos α : ℝ) : ℂ)
theorem psiPos_def {p : ℕ} (gx gv ρxPos ρvPos : Fin p → ℝ) (α : Fin p) :
    psiPos gx gv ρxPos ρvPos α =
      C ((gv α * ρvPos α : ℝ) : ℂ) * X + C ((gx α * ρxPos α : ℝ) : ℂ) := rfl
@[simp, grind =] theorem eval_psiPos {p : ℕ} (gx gv ρxPos ρvPos : Fin p → ℝ) (α : Fin p)
    (ν : ℂ) : (psiPos gx gv ρxPos ρvPos α).eval ν =
      ((gv α * ρvPos α : ℝ) : ℂ) * ν + ((gx α * ρxPos α : ℝ) : ℂ) := by simp [psiPos_def]
/-- Backward coupling polynomial
`ψ_{-1}^{(α)}(ν) = g_v^{(α)} ρ_{v,-1}^{(α)} ν + g_x^{(α)} ρ_{x,-1}^{(α)}`. -/
noncomputable def psiNeg {p : ℕ} (gx gv ρxNeg ρvNeg : Fin p → ℝ) (α : Fin p) : ℂ[X] :=
  C ((gv α * ρvNeg α : ℝ) : ℂ) * X + C ((gx α * ρxNeg α : ℝ) : ℂ)
theorem psiNeg_def {p : ℕ} (gx gv ρxNeg ρvNeg : Fin p → ℝ) (α : Fin p) :
    psiNeg gx gv ρxNeg ρvNeg α =
      C ((gv α * ρvNeg α : ℝ) : ℂ) * X + C ((gx α * ρxNeg α : ℝ) : ℂ) := rfl
@[simp, grind =] theorem eval_psiNeg {p : ℕ} (gx gv ρxNeg ρvNeg : Fin p → ℝ) (α : Fin p)
    (ν : ℂ) : (psiNeg gx gv ρxNeg ρvNeg α).eval ν =
      ((gv α * ρvNeg α : ℝ) : ℂ) * ν + ((gx α * ρxNeg α : ℝ) : ℂ) := by simp [psiNeg_def]
/-- Zero-sum identity `ψ_{-1}^{(α)} + ψ_0^{(α)} + ψ_1^{(α)} = 0` under row-sum zero
couplings. -/
theorem psiNeg_add_psiZero_add_psiPos {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0) (α : Fin p) :
    psiNeg gx gv ρxNeg ρvNeg α + psiZero gx gv α + psiPos gx gv ρxPos ρvPos α = 0 := by
  rw [psiNeg_def, psiZero_def, psiPos_def]
  have hxc : C ((ρxNeg α + 1 + ρxPos α : ℝ) : ℂ) = 0 := by rw [hx α, Complex.ofReal_zero, map_zero]
  have hvc : C ((ρvNeg α + 1 + ρvPos α : ℝ) : ℂ) = 0 := by rw [hv α, Complex.ofReal_zero, map_zero]
  simp only [Complex.ofReal_add, Complex.ofReal_one, map_add, map_one, Complex.ofReal_mul,
    map_mul] at hxc hvc ⊢
  linear_combination (C (gx α : ℂ)) * hxc + (C (gv α : ℂ) * X) * hvc
end CouplingPolynomials

section PencilAndSpectral
variable {p : ℕ} (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
/-- The `p × p` polynomial matrix pencil `M_φ(X)` at Fourier phase `φ`. -/
noncomputable def reducedPencilPoly (φ : ℝ) : Matrix (Fin p) (Fin p) ℂ[X] :=
  diagonal (fun α ↦ X ^ 2 + psiZero gx gv α) +
    diagonal (fun α ↦ psiPos gx gv ρxPos ρvPos α) *
      (Matrix.twistedShift p (C (Complex.exp (Complex.I * φ))))ᵀ +
    diagonal (fun α ↦ psiNeg gx gv ρxNeg ρvNeg α) *
      Matrix.twistedShift p (C (Complex.exp (-Complex.I * φ)))
theorem reducedPencilPoly_def (φ : ℝ) :
    reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ =
      diagonal (fun α ↦ X ^ 2 + psiZero gx gv α) +
        diagonal (fun α ↦ psiPos gx gv ρxPos ρvPos α) *
          (Matrix.twistedShift p (C (Complex.exp (Complex.I * φ))))ᵀ +
        diagonal (fun α ↦ psiNeg gx gv ρxNeg ρvNeg α) *
          Matrix.twistedShift p (C (Complex.exp (-Complex.I * φ))) := rfl
/-- Evaluation of `reducedPencilPoly` at `ν : ℂ`, governing eigenvector nullity. -/
noncomputable def reducedPencilMatrix (φ : ℝ) (ν : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ).map (Polynomial.evalRingHom ν)
theorem reducedPencilMatrix_def (φ : ℝ) (ν : ℂ) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν =
      (reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ).map (Polynomial.evalRingHom ν) := rfl
@[simp, grind =] theorem reducedPencilMatrix_apply (φ : ℝ) (ν : ℂ) (α β : Fin p) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν α β =
      (reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α β).eval ν := rfl
private lemma reducedPencilMatrix_apply_eq [NeZero p] (φ : ℝ) (ν : ℂ) (α β : Fin p) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν α β =
      (if α = β then ν ^ 2 + (psiZero gx gv α).eval ν else 0) +
        (if β = α + 1 then (psiPos gx gv ρxPos ρvPos α).eval ν *
          (if (β : ℕ) = 0 then Complex.exp (Complex.I * φ) else 1) else 0) +
        (if α = β + 1 then (psiNeg gx gv ρxNeg ρvNeg α).eval ν *
          (if (α : ℕ) = 0 then Complex.exp (-Complex.I * φ) else 1) else 0) := by
  rw [reducedPencilMatrix_apply, reducedPencilPoly_def]
  simp only [Matrix.add_apply, diagonal_apply, diagonal_mul, Matrix.transpose_apply,
    twistedShift_apply_eq, Polynomial.eval_add, Polynomial.eval_mul]; split_ifs <;> simp
/-- When `p = 1`, `reducedPencilMatrix` has entry
`ν^2 + ψ_0(ν) + ψ_1(ν) e^{iφ} + ψ_{-1}(ν) e^{-iφ}`. -/
theorem reducedPencilMatrix_fin_one_apply (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin 1 → ℝ)
    (φ : ℝ) (ν : ℂ) : reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν 0 0 =
      ν ^ 2 + (psiZero gx gv 0).eval ν +
        (psiPos gx gv ρxPos ρvPos 0).eval ν * Complex.exp (Complex.I * φ) +
        (psiNeg gx gv ρxNeg ρvNeg 0).eval ν * Complex.exp (-Complex.I * φ) := by
  rw [reducedPencilMatrix_apply_eq]; simp
/-- For `p = 2`, the `(0, 0)` entry of `reducedPencilMatrix` is `ν^2 + ψ_0^{(0)}(ν)`. -/
theorem reducedPencilMatrix_fin_two_zero_zero (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin 2 → ℝ)
    (φ : ℝ) (ν : ℂ) : reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν 0 0 =
      ν ^ 2 + (psiZero gx gv 0).eval ν := by rw [reducedPencilMatrix_apply_eq]; simp
/-- For `p = 2`, `(0, 1)` entry of `reducedPencilMatrix` is
`ψ_1^{(0)}(ν) + ψ_{-1}^{(0)}(ν) e^{-iφ}`. -/
theorem reducedPencilMatrix_fin_two_zero_one (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin 2 → ℝ)
    (φ : ℝ) (ν : ℂ) : reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν 0 1 =
      (psiPos gx gv ρxPos ρvPos 0).eval ν +
        (psiNeg gx gv ρxNeg ρvNeg 0).eval ν * Complex.exp (-Complex.I * φ) := by
  rw [reducedPencilMatrix_apply_eq]
  simp only [eq_false (by decide : ¬((0 : Fin 2) = 1)), eq_true (by decide : (0 : Fin 2) = 1 + 1),
    eq_false (by decide : ¬((1 : Fin 2).val = 0)), eq_true (by decide : (0 : Fin 2).val = 0),
    ↓reduceIte, zero_add, mul_one]
/-- For `p = 2`, `(1, 0)` entry of `reducedPencilMatrix` is `ψ_{-1}^{(1)}(ν) + ψ_1^{(1)}(ν) e^{iφ}`.
-/
theorem reducedPencilMatrix_fin_two_one_zero (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin 2 → ℝ)
    (φ : ℝ) (ν : ℂ) : reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν 1 0 =
      (psiNeg gx gv ρxNeg ρvNeg 1).eval ν +
        (psiPos gx gv ρxPos ρvPos 1).eval ν * Complex.exp (Complex.I * φ) := by
  rw [reducedPencilMatrix_apply_eq]
  simp only [eq_false (by decide : ¬((1 : Fin 2) = 0)), eq_true (by decide : (0 : Fin 2) = 1 + 1),
    eq_true (by decide : (0 : Fin 2).val = 0), eq_false (by decide : ¬((1 : Fin 2).val = 0)),
    ↓reduceIte, zero_add, mul_one, add_comm]
/-- For `p = 2`, the `(1, 1)` entry of `reducedPencilMatrix` is `ν^2 + ψ_0^{(1)}(ν)`. -/
theorem reducedPencilMatrix_fin_two_one_one (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin 2 → ℝ)
    (φ : ℝ) (ν : ℂ) : reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν 1 1 =
      ν ^ 2 + (psiZero gx gv 1).eval ν := by rw [reducedPencilMatrix_apply_eq]; simp
/-- For `3 ≤ p`, diagonal entries of `reducedPencilMatrix` are `ν^2 + ψ_0^{(α)}(ν)`. -/
theorem reducedPencilMatrix_diag_of_three_le [NeZero p] (hp : 3 ≤ p) (φ : ℝ) (ν : ℂ) (α : Fin p) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν α α =
      ν ^ 2 + (psiZero gx gv α).eval ν := by
  rw [reducedPencilMatrix_apply_eq]; simp [eq_false (fin_add_one_ne_self (by omega) α)]
/-- For `3 ≤ p`, superdiagonal `(α, α + 1)` (`α + 1 < p`) entries are `ψ_1^{(α)}(ν)`. -/
theorem reducedPencilMatrix_superdiag_of_three_le [NeZero p] (hp : 3 ≤ p) (φ : ℝ) (ν : ℂ)
    {α : Fin p} (hα : (α : ℕ) + 1 < p) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν α (α + 1) =
      (psiPos gx gv ρxPos ρvPos α).eval ν := by
  rw [reducedPencilMatrix_apply_eq]; simp [eq_false (fin_add_one_ne_self (by omega) α),
    eq_false (fin_add_one_ne_add_two hp α), fin_add_one_val_of_lt hα]
/-- For `3 ≤ p`, subdiagonal `(α + 1, α)` (`α + 1 < p`) entries are `ψ_{-1}^{(α + 1)}(ν)`. -/
theorem reducedPencilMatrix_subdiag_of_three_le [NeZero p] (hp : 3 ≤ p) (φ : ℝ) (ν : ℂ)
    {α : Fin p} (hα : (α : ℕ) + 1 < p) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν (α + 1) α =
      (psiNeg gx gv ρxNeg ρvNeg (α + 1)).eval ν := by
  rw [reducedPencilMatrix_apply_eq]; simp [eq_false (fin_add_one_ne_self (by omega) α).symm,
    eq_false (fin_add_one_ne_add_two hp α), fin_add_one_val_of_lt hα]
/-- For `3 ≤ p`, top-right corner `(0, p - 1)` is `ψ_{-1}^{(0)}(ν) e^{-iφ}`. -/
theorem reducedPencilMatrix_topRight_of_three_le [NeZero p] (hp : 3 ≤ p) (φ : ℝ) (ν : ℂ) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν 0 ⟨p - 1, by omega⟩ =
      (psiNeg gx gv ρxNeg ρvNeg 0).eval ν * Complex.exp (-Complex.I * φ) := by
  rw [reducedPencilMatrix_apply_eq]
  simp [eq_false (by simp [Fin.ext_iff]; omega : (0 : Fin p) ≠ ⟨p - 1, by omega⟩),
    eq_false (fin_last_ne_one hp), eq_true (fin_last_add_one.symm)]
/-- For `3 ≤ p`, bottom-left corner `(p - 1, 0)` is `ψ_1^{(p - 1)}(ν) e^{iφ}`. -/
theorem reducedPencilMatrix_botLeft_of_three_le [NeZero p] (hp : 3 ≤ p) (φ : ℝ) (ν : ℂ) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν ⟨p - 1, by omega⟩ 0 =
      (psiPos gx gv ρxPos ρvPos ⟨p - 1, by omega⟩).eval ν * Complex.exp (Complex.I * φ) := by
  rw [reducedPencilMatrix_apply_eq]
  simp [eq_false (by simp [Fin.ext_iff]; omega : (⟨p - 1, by omega⟩ : Fin p) ≠ 0),
    eq_false (fin_last_ne_one hp), eq_true (fin_last_add_one.symm)]
/-- Outside the tridiagonal and cyclic corners, entries of `reducedPencilMatrix` vanish. -/
theorem reducedPencilMatrix_zero_of_ne [NeZero p] (φ : ℝ) (ν : ℂ) {α β : Fin p}
    (h0 : α ≠ β) (hf : β ≠ α + 1) (hb : α ≠ β + 1) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν α β = 0 := by
  rw [reducedPencilMatrix_apply_eq]; simp [eq_false h0, eq_false hf, eq_false hb]
/-- The mode-`φ` characteristic polynomial `P_φ(X) = det M_φ(X)`. -/
noncomputable def charPolyPhi (φ : ℝ) : ℂ[X] :=
  (reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ).det
theorem charPolyPhi_def (φ : ℝ) :
    charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ =
      (reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ).det := rfl
@[simp, grind =] theorem eval_charPolyPhi (φ : ℝ) (ν : ℂ) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval ν =
      (reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν).det := by
  rw [charPolyPhi_def, reducedPencilMatrix_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
theorem isRoot_charPolyPhi_iff_det_eq_zero (φ : ℝ) (ν : ℂ) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).IsRoot ν ↔
      (reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν).det = 0 := by
  rw [Polynomial.IsRoot.def, eval_charPolyPhi]
theorem isRoot_charPolyPhi_iff_exists_mulVec_eq_zero (φ : ℝ) (ν : ℂ) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).IsRoot ν ↔
      ∃ ε : Fin p → ℂ, ε ≠ 0 ∧ reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν *ᵥ ε = 0 := by
  rw [isRoot_charPolyPhi_iff_det_eq_zero, Matrix.exists_mulVec_eq_zero_iff]
/-- Block-ordered ansatz vector `u_ν(m, ε)` with upper `ε ⊗ v_m` and lower `ν (ε ⊗ v_m)`. -/
noncomputable def flockEigenvector {p : ℕ} (q : ℕ) (m : Fin q) (ε : Fin p → ℂ) (ν : ℂ) :
    (Fin p × Fin q) ⊕ (Fin p × Fin q) → ℂ :=
  Sum.elim (fun x ↦ ε x.1 * dftVec q m x.2) (fun x ↦ ν * (ε x.1 * dftVec q m x.2))
theorem flockEigenvector_def {p : ℕ} (q : ℕ) (m : Fin q) (ε : Fin p → ℂ) (ν : ℂ) :
    flockEigenvector q m ε ν =
      Sum.elim (fun x ↦ ε x.1 * dftVec q m x.2) (fun x ↦ ν * (ε x.1 * dftVec q m x.2)) := rfl
@[simp, grind =] theorem flockEigenvector_apply_inl {p : ℕ} (q : ℕ) (m : Fin q) (ε : Fin p → ℂ)
    (ν : ℂ) (x : Fin p × Fin q) :
    flockEigenvector q m ε ν (Sum.inl x) = ε x.1 * dftVec q m x.2 := rfl
@[simp, grind =] theorem flockEigenvector_apply_inr {p : ℕ} (q : ℕ) (m : Fin q) (ε : Fin p → ℂ)
    (ν : ℂ) (x : Fin p × Fin q) :
    flockEigenvector q m ε ν (Sum.inr x) = ν * (ε x.1 * dftVec q m x.2) := rfl
theorem flockEigenvector_ne_zero_iff {p q : ℕ} [NeZero q] (m : Fin q) (ε : Fin p → ℂ) (ν : ℂ) :
    flockEigenvector q m ε ν ≠ 0 ↔ ε ≠ 0 :=
  ⟨fun h hε ↦ h (by ext (x | x) <;> simp [hε]),
   fun h h0 ↦ h (by ext α; simpa using congrFun h0 (Sum.inl (α, 0)))⟩
private noncomputable def modeLaplacianMatrix {p : ℕ} (ρPos ρNeg : Fin p → ℝ) (φ : ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  -(1 : Matrix (Fin p) (Fin p) ℂ) -
    diagonal (fun α ↦ (ρPos α : ℂ)) * (Matrix.twistedShift p (Complex.exp (Complex.I * φ)))ᵀ -
    diagonal (fun α ↦ (ρNeg α : ℂ)) * Matrix.twistedShift p (Complex.exp (-Complex.I * φ))
private lemma modeLaplacianMatrix_mulVec {p : ℕ} [NeZero p] (ρPos ρNeg : Fin p → ℝ) (φ : ℝ)
    (ε : Fin p → ℂ) (α : Fin p) :
    (modeLaplacianMatrix ρPos ρNeg φ *ᵥ ε) α =
      -(ε α + (ρPos α : ℂ) * (if (α : ℕ) + 1 = p then Complex.exp (Complex.I * φ) else 1) *
          ε (α + 1) +
        (ρNeg α : ℂ) * (if (α : ℕ) = 0 then Complex.exp (-Complex.I * φ) else 1) * ε (α - 1)) := by
  rw [modeLaplacianMatrix, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.sub_apply, Pi.neg_apply]; rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  simp only [mulVec, dotProduct, Matrix.transpose_apply, twistedShift_apply_eq,
    show ∀ j : Fin p, (α = j + 1) ↔ (j = α - 1) from fun j ↦
      eq_comm.trans eq_sub_iff_add_eq.symm,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h0 : ((α + 1 : Fin p) : ℕ) = 0 ↔ (α : ℕ) + 1 = p := by
    have hα := α.isLt; by_cases hlt : (α : ℕ) + 1 < p
    · rw [fin_add_one_val_of_lt hlt]; constructor <;> intro <;> omega
    · rw [fin_val_add_one]; simp [show (α : ℕ) + 1 = p by omega]
  simp only [h0]; split_ifs <;> ring
private lemma blockLaplacian_mulVec_kron_dftVec {p q : ℕ} [NeZero p] [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) (m : Fin q) (ε : Fin p → ℂ) (x : Fin p × Fin q) :
    ((blockLaplacian q ρPos ρNeg).map Complex.ofReal *ᵥ (fun y ↦ ε y.1 * dftVec q m y.2)) x =
      (modeLaplacianMatrix ρPos ρNeg (2 * Real.pi * m / q) *ᵥ ε) x.1 * dftVec q m x.2 := by
  rcases x with ⟨α, k⟩
  have hmul := blockLaplacian_mulVec q ρPos ρNeg Complex.ofRealHom
    (fun y ↦ ε y.1 * dftVec q m y.2) (α, k)
  change ((blockLaplacian q ρPos ρNeg).map Complex.ofReal *ᵥ _) (α, k) = _ at hmul
  rw [hmul, forwardNeighbor_apply, backwardNeighbor_apply, modeLaplacianMatrix_mulVec,
    show dftVec q m (if (α : ℕ) + 1 = p then k + 1 else k) =
      (if (α : ℕ) + 1 = p then Complex.exp (Complex.I * (2 * Real.pi * m / q)) else 1) *
        dftVec q m k from by split_ifs <;> [exact dftVec_add_one m k; exact (one_mul _).symm],
    show dftVec q m (if (α : ℕ) = 0 then k - 1 else k) =
      (if (α : ℕ) = 0 then Complex.exp (-Complex.I * (2 * Real.pi * m / q)) else 1) *
        dftVec q m k from by split_ifs <;> [exact dftVec_sub_one m k; exact (one_mul _).symm],
    show (2 * (Real.pi : ℂ) * (m : ℂ) / (q : ℂ)) =
      Complex.ofReal (2 * Real.pi * (m : ℝ) / (q : ℝ)) from by push_cast; rfl]
  simp only [Complex.ofRealHom_eq_coe]; ring
private lemma reducedPencilMatrix_eq_modeLaplacian [NeZero p] (φ : ℝ) (ν : ℂ) :
    reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg φ ν =
      Matrix.scalar (Fin p) (ν ^ 2) -
        diagonal (fun α ↦ (gx α : ℂ)) * modeLaplacianMatrix ρxPos ρxNeg φ -
        ν • (diagonal (fun α ↦ (gv α : ℂ)) * modeLaplacianMatrix ρvPos ρvNeg φ) := by
  ext α β; rw [reducedPencilMatrix_apply_eq]
  simp only [modeLaplacianMatrix, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.scalar_apply, diagonal_apply, diagonal_mul, Matrix.one_apply,
    Matrix.transpose_apply, twistedShift_apply_eq, eval_psiZero, eval_psiPos, eval_psiNeg]
  split_ifs <;> simp <;> ring
/-- Eigenvector reduction: for `φ = 2π m / q`, `flockEigenvector q m ε ν` is a `ν`-eigenvector of
`(flockSystemMatrix ...).map Complex.ofReal` iff `reducedPencilMatrix ... φ ν *ᵥ ε = 0`. -/
theorem flockSystemMatrix_mulVec_flockEigenvector_eq_iff [NeZero p] {q : ℕ} [NeZero q]
    (m : Fin q) (ε : Fin p → ℂ) (ν : ℂ) :
    (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).map Complex.ofReal *ᵥ
        flockEigenvector q m ε ν = ν • flockEigenvector q m ε ν ↔
      reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg (2 * Real.pi * m / q) ν *ᵥ ε = 0 := by
  have hmap_mul (A B : Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ) :
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have hsys (x : Fin p × Fin q) :
      ((flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).map Complex.ofReal *ᵥ
          flockEigenvector q m ε ν) (Sum.inr x) =
        (ν ^ 2 * ε x.1 - (reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg
          (2 * Real.pi * m / q) ν *ᵥ ε) x.1) * dftVec q m x.2 := by
    rw [flockSystemMatrix_def, fromBlocks_map, fromBlocks_mulVec]
    simp only [Sum.elim_inr, hmap_mul, ← Matrix.mulVec_mulVec,
      show (flockEigenvector q m ε ν ∘ Sum.inl) = fun y ↦ ε y.1 * dftVec q m y.2 from rfl,
      show (flockEigenvector q m ε ν ∘ Sum.inr) = ν • fun y ↦ ε y.1 * dftVec q m y.2 from rfl,
      Matrix.mulVec_smul]
    have hGx := weightDiag_mulVec q gx Complex.ofRealHom
      ((blockLaplacian q ρxPos ρxNeg).map Complex.ofReal *ᵥ fun y ↦ ε y.1 * dftVec q m y.2) x
    have hGv := weightDiag_mulVec q gv Complex.ofRealHom
      ((blockLaplacian q ρvPos ρvNeg).map Complex.ofReal *ᵥ fun y ↦ ε y.1 * dftVec q m y.2) x
    change ((weightDiag q gx).map Complex.ofReal *ᵥ _) x = _ at hGx
    change ((weightDiag q gv).map Complex.ofReal *ᵥ _) x = _ at hGv
    rw [Pi.add_apply, hGx, Pi.smul_apply, smul_eq_mul, hGv,
      blockLaplacian_mulVec_kron_dftVec, blockLaplacian_mulVec_kron_dftVec,
      reducedPencilMatrix_eq_modeLaplacian]
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      Complex.ofRealHom_eq_coe]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext α; have h0 := congrFun h (Sum.inr (α, 0))
    rw [hsys, Pi.smul_apply, flockEigenvector_apply_inr, smul_eq_mul, dftVec_zero, mul_one,
      mul_one] at h0
    change (reducedPencilMatrix gx gv ρxPos ρxNeg ρvPos ρvNeg (2 * Real.pi * m / q) ν *ᵥ ε) α = 0
    linear_combination -h0
  · ext (x | x)
    · rw [flockSystemMatrix_def, fromBlocks_map, fromBlocks_mulVec]
      simp [Matrix.map_zero, Matrix.map_one]
    · rw [hsys, h, Pi.zero_apply, sub_zero, Pi.smul_apply, flockEigenvector_apply_inr, smul_eq_mul]
      ring

private lemma det_fromBlocks_zero_neg_one {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommRing R] (M D : Matrix m m R) :
    (fromBlocks (0 : Matrix m m R) (-1) M D).det = M.det := by
  let U : Matrix (m ⊕ m) (m ⊕ m) R := fromBlocks 1 (-1) 0 1
  let L : Matrix (m ⊕ m) (m ⊕ m) R := fromBlocks 1 0 1 1
  have hdet := congrArg Matrix.det (by
    simp only [U, L, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul, neg_zero, add_zero, zero_add, add_neg_cancel,
      neg_add_cancel] : (U * L * U) * fromBlocks 0 (-1) M D = fromBlocks (-M) (-D) 0 (-1))
  rw [det_mul, det_mul, det_mul, show U.det = 1 by rw [det_fromBlocks_zero₂₁, det_one, one_mul],
    show L.det = 1 by rw [det_fromBlocks_zero₁₂, det_one, one_mul], one_mul, one_mul, one_mul,
    det_fromBlocks_zero₂₁, det_neg, det_neg, det_one, mul_one, mul_right_comm, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hdet; exact hdet
private lemma charpoly_fromBlocks_zero_one (K₁ K₂ : Matrix (Fin p) (Fin p) ℂ) :
    (fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) 1 K₁ K₂).charpoly =
      (Matrix.scalar (Fin p) (X ^ 2) - Matrix.scalar (Fin p) X * K₂.map C - K₁.map C).det := by
  rw [Matrix.charpoly, charmatrix_fromBlocks, charmatrix_zero, Matrix.map_one _ (map_zero C)
    (map_one C)]
  let R : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ[X] :=
    fromBlocks 1 0 (Matrix.scalar (Fin p) X) 1
  have h21 : -K₁.map C + (Matrix.scalar (Fin p) X - K₂.map C) * Matrix.scalar (Fin p) X =
      Matrix.scalar (Fin p) (X ^ 2) - Matrix.scalar (Fin p) X * K₂.map C - K₁.map C := by
    ext i j : 1; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.scalar_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq, Matrix.map_apply]
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hdet := congrArg Matrix.det (by
    simp only [R, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.neg_mul, zero_add, add_neg_cancel, h21] :
    fromBlocks (Matrix.scalar (Fin p) X) (-1) (-K₁.map C) (Matrix.scalar (Fin p) X - K₂.map C) *
      R = fromBlocks 0 (-1)
        (Matrix.scalar (Fin p) (X ^ 2) - Matrix.scalar (Fin p) X * K₂.map C - K₁.map C)
        (Matrix.scalar (Fin p) X - K₂.map C))
  rw [det_mul, det_fromBlocks_zero₁₂, det_one, one_mul, mul_one,
    det_fromBlocks_zero_neg_one] at hdet; exact hdet
private lemma charpoly_blockDiagLeft {q : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (B : Fin q → Matrix J J ℂ) :
    (Matrix.blockDiagLeft B).charpoly = ∏ m : Fin q, (B m).charpoly := by
  have hre : (Matrix.blockDiagLeft B).reindex (Equiv.prodComm (Fin q) J)
      (Equiv.prodComm (Fin q) J) = Matrix.blockDiagonal B := by
    ext ⟨j, m⟩ ⟨j', m'⟩; simp [Matrix.blockDiagLeft_apply, Matrix.blockDiagonal_apply]
  rw [← charpoly_reindex (Equiv.prodComm (Fin q) J), hre, Matrix.charpoly,
    show (Matrix.blockDiagonal B).charmatrix = Matrix.blockDiagonal (fun m ↦ (B m).charmatrix)
      from by ext ⟨j, m⟩ ⟨j', m'⟩; by_cases hm : m = m'
              · subst hm; by_cases hj : j = j' <;> simp [Matrix.blockDiagonal_apply, hj]
              · simp [Matrix.blockDiagonal_apply, hm],
    Matrix.det_blockDiagonal]; rfl
private lemma subdiagShift_add_smul_sub (c : ℂ) :
    (Matrix.subdiagShift p : Matrix (Fin p) (Fin p) ℂ) +
      c • (Matrix.twistedShift p (1 : ℂ) - Matrix.subdiagShift p) = Matrix.twistedShift p c := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Matrix.subdiagShift_apply, Matrix.twistedShift_apply]; split_ifs <;> ring
private lemma conj_posDFTMatrix_blockLaplacian [NeZero p] (q : ℕ) [NeZero q]
    (ρPos ρNeg : Fin p → ℝ) :
    ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (Matrix.posDFTMatrix q)ᴴ) *
        (blockLaplacian q ρPos ρNeg).map Complex.ofReal *
        ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ Matrix.posDFTMatrix q) =
      (Matrix.blockDiagLeft (fun m : Fin q ↦
        modeLaplacianMatrix ρPos ρNeg (2 * Real.pi * m / q))).reindex
          (Equiv.prodComm (Fin q) (Fin p)) (Equiv.prodComm (Fin q) (Fin p)) := by
  have hUF : ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (Matrix.posDFTMatrix q)ᴴ) *
      ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ Matrix.posDFTMatrix q) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.posDFTMatrix_conjTranspose_mul_self,
      Matrix.one_kronecker_one]
  have hmap_k (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ) :
      (A ⊗ₖ B).map Complex.ofRealHom = A.map Complex.ofRealHom ⊗ₖ B.map Complex.ofRealHom := by
    ext; simp
  have hmap_d (f : Fin p → ℝ) :
      (diagonal f).map Complex.ofRealHom = diagonal (fun α ↦ (f α : ℂ)) := by
    ext i j; simp [diagonal_apply]; split_ifs <;> simp
  have hconj_kron (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ) :
      ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (Matrix.posDFTMatrix q)ᴴ) * (A ⊗ₖ B) *
          ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ Matrix.posDFTMatrix q) =
        A ⊗ₖ ((Matrix.posDFTMatrix q)ᴴ * B * Matrix.posDFTMatrix q) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [show (blockLaplacian q ρPos ρNeg).map Complex.ofReal =
    (blockLaplacian q ρPos ρNeg).map Complex.ofRealHom from rfl, blockLaplacian_eq_kronecker]
  simp only [Matrix.map_sub _ (map_sub Complex.ofRealHom),
    Matrix.map_neg _ (map_neg Complex.ofRealHom), Matrix.map_one _ (map_zero _) (map_one _),
    hmap_k, Matrix.map_mul (f := Complex.ofRealHom), Matrix.transpose_map, hmap_d,
    Matrix.map_subdiagShift, Matrix.map_twistedShift, map_one, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, hUF, hconj_kron,
    Matrix.posDFTMatrix_conjTranspose_mul_self]
  rw [show (cyclicForwardShift q).map Complex.ofRealHom =
      (cyclicForwardShift q).map Complex.ofReal from rfl,
    show (cyclicBackwardShift q).map Complex.ofRealHom =
      (cyclicBackwardShift q).map Complex.ofReal from rfl,
    conjTranspose_posDFTMatrix_mul_cyclicForwardShift_mul_posDFTMatrix,
    conjTranspose_posDFTMatrix_mul_cyclicBackwardShift_mul_posDFTMatrix]
  ext ⟨α, m⟩ ⟨β, n⟩
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, kroneckerMap_apply,
    diagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagLeft_apply,
    Prod.mk.injEq]
  have hpc (γ : Fin p) (r : Fin q) : (Equiv.prodComm (Fin q) (Fin p)).symm (γ, r) = (r, γ) := rfl
  rw [hpc α m, hpc β n]; dsimp only
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, mul_one]
    have hphi : (2 * (Real.pi : ℂ) * (m : ℂ) / (q : ℂ)) =
        Complex.ofReal (2 * Real.pi * (m : ℝ) / (q : ℝ)) := by push_cast; rfl
    rw [modeLaplacianMatrix, hphi,
      ← subdiagShift_add_smul_sub (Complex.exp (Complex.I * ↑(2 * Real.pi * (m : ℝ) / (q : ℝ)))),
      ← subdiagShift_add_smul_sub (Complex.exp (-Complex.I * ↑(2 * Real.pi * (m : ℝ) / (q : ℝ)))),
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, diagonal_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, and_true]; ring
  · simp [hmn]

/-- Characteristic polynomial factorization: over `ℂ`, the characteristic polynomial of
`flockSystemMatrix` factors as the product of `charPolyPhi` over all `q` DFT modes
`φ_m = 2π m / q`. -/
theorem charpoly_flockSystemMatrix_eq_prod [NeZero p] (q : ℕ) [NeZero q] :
    ((flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).map Complex.ofReal).charpoly =
      ∏ m : Fin q, charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg (2 * Real.pi * m / q) := by
  let U := (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ Matrix.posDFTMatrix q
  let Uh := (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (Matrix.posDFTMatrix q)ᴴ
  have hUF : Uh * U = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.posDFTMatrix_conjTranspose_mul_self,
      Matrix.one_kronecker_one]
  have hFU : U * Uh = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.posDFTMatrix_mul_conjTranspose_self,
      Matrix.one_kronecker_one]
  let W := fromBlocks U 0 0 U; let Wh := fromBlocks Uh 0 0 Uh
  have hconj :
      (Wh * (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).map Complex.ofReal * W).charpoly =
        ((flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).map Complex.ofReal).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      show W * Wh = 1 by simp [W, Wh, fromBlocks_multiply, hFU], Matrix.one_mul]
  rw [← hconj]
  have hcomm (g : Fin p → ℝ) :
      Uh * (weightDiag q g).map Complex.ofReal = (weightDiag q g).map Complex.ofReal * Uh := by
    rw [weightDiag_eq_diagonal_kronecker_one]
    have hmap : (diagonal g ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)).map Complex.ofReal =
        diagonal (fun α ↦ (g α : ℂ)) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) := by
      ext ⟨α, k⟩ ⟨β, l⟩; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [hmap]; simp only [Uh, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hmap_mul (A B : Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ) :
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have hmid :
      Wh * (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).map Complex.ofReal * W =
        fromBlocks 0 1
          ((weightDiag q gx).map Complex.ofReal *
            (Uh * (blockLaplacian q ρxPos ρxNeg).map Complex.ofReal * U))
          ((weightDiag q gv).map Complex.ofReal *
            (Uh * (blockLaplacian q ρvPos ρvNeg).map Complex.ofReal * U)) := by
    rw [flockSystemMatrix_def, fromBlocks_map,
      show (0 : Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ).map Complex.ofReal = 0 from by ext; simp,
      show (1 : Matrix (Fin p × Fin q) (Fin p × Fin q) ℝ).map Complex.ofReal = 1 from by
        ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp]
    simp only [W, Wh, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_one, hUF, hmap_mul]
    congr 1 <;> [rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm gx];
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm gv]] <;> simp only [Matrix.mul_assoc]
  rw [hmid, show Uh = (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (Matrix.posDFTMatrix q)ᴴ from rfl,
    show U = (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ Matrix.posDFTMatrix q from rfl,
    conj_posDFTMatrix_blockLaplacian q ρxPos ρxNeg,
    conj_posDFTMatrix_blockLaplacian q ρvPos ρvNeg]
  let eBlock : Fin q × (Fin p ⊕ Fin p) ≃ (Fin p × Fin q) ⊕ (Fin p × Fin q) :=
    { toFun := fun | (m, Sum.inl α) => Sum.inl (α, m) | (m, Sum.inr α) => Sum.inr (α, m)
      invFun := fun | Sum.inl (α, m) => (m, Sum.inl α) | Sum.inr (α, m) => (m, Sum.inr α)
      left_inv := fun ⟨_, a⟩ ↦ by cases a <;> rfl
      right_inv := fun a ↦ by rcases a with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  let B : Fin q → Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := fun m ↦
    fromBlocks 0 1
      (diagonal (fun α ↦ (gx α : ℂ)) * modeLaplacianMatrix ρxPos ρxNeg (2 * Real.pi * m / q))
      (diagonal (fun α ↦ (gv α : ℂ)) * modeLaplacianMatrix ρvPos ρvNeg (2 * Real.pi * m / q))
  have hrow (g : Fin p → ℝ) (M : Fin q → Matrix (Fin p) (Fin p) ℂ) (m n : Fin q) (α β : Fin p) :
      ((weightDiag q g).map Complex.ofReal * (Matrix.blockDiagLeft M).reindex
        (Equiv.prodComm (Fin q) (Fin p)) (Equiv.prodComm (Fin q) (Fin p))) (α, m) (β, n) =
      if m = n then (diagonal (fun γ ↦ (g γ : ℂ)) * M m) α β else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (α, m)]
    · by_cases hmn : m = n <;> simp [hmn, Matrix.blockDiagLeft_apply]
    · intro ⟨γ, k⟩ _ hne; simp [weightDiag_apply, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hre : (fromBlocks 0 1
      ((weightDiag q gx).map Complex.ofReal * (Matrix.blockDiagLeft (fun m : Fin q ↦
        modeLaplacianMatrix ρxPos ρxNeg (2 * Real.pi * m / q))).reindex
        (Equiv.prodComm (Fin q) (Fin p)) (Equiv.prodComm (Fin q) (Fin p)))
      ((weightDiag q gv).map Complex.ofReal * (Matrix.blockDiagLeft (fun m : Fin q ↦
        modeLaplacianMatrix ρvPos ρvNeg (2 * Real.pi * m / q))).reindex
        (Equiv.prodComm (Fin q) (Fin p)) (Equiv.prodComm (Fin q) (Fin p)))).reindex
      eBlock.symm eBlock.symm = Matrix.blockDiagLeft B := by
    ext ⟨m, a⟩ ⟨n, b⟩; rcases a with α | α <;> rcases b with β | β
    · simp [eBlock, B, Matrix.blockDiagLeft_apply]
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, eBlock,
        Matrix.fromBlocks_apply₁₂, Matrix.blockDiagLeft_apply, B, Matrix.one_apply]
      by_cases hmn : m = n <;> by_cases hαβ : α = β <;> simp [hmn, hαβ]
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        eBlock, Matrix.fromBlocks_apply₂₁, Matrix.blockDiagLeft_apply, B]; exact hrow _ _ m n α β
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Equiv.coe_fn_mk,
        eBlock, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagLeft_apply, B]; exact hrow _ _ m n α β
  rw [← charpoly_reindex eBlock.symm, hre, charpoly_blockDiagLeft]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  dsimp only [B]; rw [charpoly_fromBlocks_zero_one, charPolyPhi_def]; congr 1
  ext α β : 1; rw [reducedPencilPoly_def]
  simp only [modeLaplacianMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.scalar_apply, diagonal_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, psiZero_def, psiPos_def, psiNeg_def,
    twistedShift_apply_eq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp <;> ring

/-- Eigenvalue characterization: `ν : ℂ` is a root of the characteristic polynomial of
`flockSystemMatrix` if and only if `ν` is a root of `charPolyPhi` for some mode `m : Fin q`. -/
theorem isRoot_charpoly_flockSystemMatrix_iff [NeZero p] (q : ℕ) [NeZero q] (ν : ℂ) :
    Polynomial.aeval ν (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).charpoly = 0 ↔
      ∃ m : Fin q,
        (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg (2 * Real.pi * m / q)).IsRoot ν := by
  have haeval :
      Polynomial.aeval ν (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).charpoly =
        ((flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg).map
          Complex.ofReal).charpoly.eval ν := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      show algebraMap ℝ ℂ = Complex.ofRealHom from rfl,
      ← Matrix.charpoly_map (flockSystemMatrix q gx gv ρxPos ρxNeg ρvPos ρvNeg) Complex.ofRealHom]
    rfl
  rw [haeval, charpoly_flockSystemMatrix_eq_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [Polynomial.IsRoot.def]

private lemma degree_lin_le_one (a b : ℂ) : (C a * X + C b).degree ≤ (1 : WithBot ℕ) :=
  (Polynomial.degree_add_le _ _).trans (max_le
    ((Polynomial.degree_C_mul_X_le a).trans (by norm_num))
    (Polynomial.degree_C_le.trans (by norm_num)))
private lemma degree_mul_twistedShift_C_le [NeZero p] {q : ℂ[X]} (hq : q.degree ≤ (1 : WithBot ℕ))
    (c : ℂ) (i j : Fin p) : (q * Matrix.twistedShift p (C c) i j).degree ≤ (1 : WithBot ℕ) := by
  have ht : (Matrix.twistedShift p (C c) i j).degree ≤ 0 := by
    rw [twistedShift_apply_eq]; split_ifs <;> [exact Polynomial.degree_C_le; exact
      Polynomial.degree_one_le; simp]
  exact (Polynomial.degree_mul_le _ _).trans ((add_le_add hq ht).trans_eq (add_zero _))
private lemma degree_reducedPencilPoly_diag [NeZero p] (φ : ℝ) (α : Fin p) :
    (reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α α).Monic ∧
      (reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α α).natDegree = 2 := by
  rw [reducedPencilPoly_def]
  simp only [Matrix.add_apply, diagonal_apply_eq, diagonal_mul, Matrix.transpose_apply]
  let rem : ℂ[X] := psiZero gx gv α +
    psiPos gx gv ρxPos ρvPos α * Matrix.twistedShift p (C (Complex.exp (Complex.I * φ))) α α +
    psiNeg gx gv ρxNeg ρvNeg α * Matrix.twistedShift p (C (Complex.exp (-Complex.I * φ))) α α
  have hlt : rem.degree ≤ (1 : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans
      (max_le (degree_lin_le_one _ _) (degree_mul_twistedShift_C_le (degree_lin_le_one _ _) _ α α)))
      (degree_mul_twistedShift_C_le (degree_lin_le_one _ _) _ α α))
  rw [show X ^ 2 + psiZero gx gv α +
      psiPos gx gv ρxPos ρvPos α * Matrix.twistedShift p (C (Complex.exp (Complex.I * φ))) α α +
      psiNeg gx gv ρxNeg ρvNeg α * Matrix.twistedShift p (C (Complex.exp (-Complex.I * φ))) α α =
      X ^ 2 + rem by simp only [rem]; ring]
  refine ⟨Polynomial.monic_X_pow_add (lt_of_le_of_lt hlt (by norm_num)), ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt
    (by rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt hlt (by norm_num)),
    Polynomial.natDegree_X_pow]
private lemma degree_reducedPencilPoly_ne [NeZero p] (φ : ℝ) {α β : Fin p} (hne : α ≠ β) :
    (reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ α β).degree ≤ (1 : WithBot ℕ) := by
  rw [reducedPencilPoly_def]
  simp only [Matrix.add_apply, diagonal_apply_ne _ hne, zero_add, diagonal_mul,
    Matrix.transpose_apply]
  exact (Polynomial.degree_add_le _ _).trans (max_le
    (degree_mul_twistedShift_C_le (degree_lin_le_one _ _) _ β α)
    (degree_mul_twistedShift_C_le (degree_lin_le_one _ _) _ α β))
private lemma charPolyPhi_leading_decomp [NeZero p] (φ : ℝ) :
    ∃ (p₀ rem : ℂ[X]), charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ = p₀ + rem ∧
      p₀.Monic ∧ p₀.natDegree = 2 * p ∧ rem.degree < p₀.degree := by
  classical
  let M := reducedPencilPoly gx gv ρxPos ρxNeg ρvPos ρvNeg φ
  have hdiag := degree_reducedPencilPoly_diag gx gv ρxPos ρxNeg ρvPos ρvNeg φ
  let t : Equiv.Perm (Fin p) → ℂ[X] := fun σ ↦ (Equiv.Perm.sign σ : ℂ[X]) * ∏ α, M (σ α) α
  have ht1_m : (t 1).Monic := by
    simpa [t] using Polynomial.monic_prod_of_monic _ _ fun α _ ↦ (hdiag α).1
  have ht1_d : (t 1).natDegree = 2 * p := by
    simp only [t, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ ↦ (hdiag α).1]
    simp [fun α ↦ (hdiag α).2, mul_comm]
  refine ⟨t 1, ∑ σ ∈ Finset.univ.erase 1, t σ, ?_, ht1_m, ht1_d, ?_⟩
  · rw [charPolyPhi_def, Matrix.det_apply]; simp only [t, Units.smul_def, zsmul_eq_mul]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin p)))).symm
  · rw [Polynomial.degree_eq_natDegree ht1_m.ne_zero, ht1_d]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * p))).mpr fun σ hσ ↦ ?_)
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    obtain ⟨α₀, hα₀⟩ : ∃ α : Fin p, σ α ≠ α := by
      by_contra h; push Not at h; exact hσ1 (Equiv.ext h)
    have hsgn : (Equiv.Perm.sign σ : ℂ[X]).degree ≤ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    have hprod : (∏ α : Fin p, M (σ α) α).degree ≤ ((1 + 2 * (p - 1) : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀), Nat.cast_add]
      refine add_le_add (degree_reducedPencilPoly_ne gx gv ρxPos ρxNeg ρvPos ρvNeg φ hα₀) ?_
      refine (Finset.sum_le_sum fun α _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ α₀), Finset.card_fin,
          nsmul_eq_mul, mul_comm]; norm_cast :
        ∑ _α ∈ Finset.univ.erase α₀, (2 : WithBot ℕ) = ((2 * (p - 1) : ℕ) : WithBot ℕ))
      by_cases hα : σ α = α
      · rw [hα, Polynomial.degree_eq_natDegree (hdiag α).1.ne_zero, (hdiag α).2]; exact le_rfl
      · exact (degree_reducedPencilPoly_ne gx gv ρxPos ρxNeg ρvPos ρvNeg φ hα).trans (by norm_num)
    have hp := NeZero.pos p
    exact lt_of_le_of_lt
      ((Polynomial.degree_mul_le _ _).trans ((add_le_add hsgn hprod).trans_eq (zero_add _)))
      (WithBot.coe_lt_coe.mpr (by omega : 1 + 2 * (p - 1) < 2 * p))
/-- `charPolyPhi` is monic for every phase `φ`. -/
theorem monic_charPolyPhi [NeZero p] (φ : ℝ) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).Monic := by
  obtain ⟨p₀, rem, hsplit, hm, _, hlt⟩ :=
    charPolyPhi_leading_decomp gx gv ρxPos ρxNeg ρvPos ρvNeg φ
  rw [hsplit]; exact hm.add_of_left hlt
/-- `charPolyPhi` has exact degree `2 * p` for every phase `φ`. -/
theorem natDegree_charPolyPhi [NeZero p] (φ : ℝ) :
    (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).natDegree = 2 * p := by
  obtain ⟨p₀, rem, hsplit, _, hdeg, hlt⟩ :=
    charPolyPhi_leading_decomp gx gv ρxPos ρxNeg ρvPos ρvNeg φ
  rw [hsplit, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hdeg]
end PencilAndSpectral
end Papers.arxiv_2102_09020
