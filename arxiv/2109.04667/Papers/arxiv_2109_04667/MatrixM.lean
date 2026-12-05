module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing He, Jingwei Hu, and Zhennan Zhou, "A Structure Preserving Numerical Scheme for Fokker-Planck
Equations of Structured Neural Networks with Learning Rules", arXiv:2109.04667v2,
https://arxiv.org/abs/2109.04667v2 (also SIAM J. Sci. Comput., 2022,
https://doi.org/10.1137/21m1445600). Original paper copyright (c) 2021 the authors, licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/, provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Papers.arxiv_2109_04667.Grid

/-!
# Implicit $v$-Step Matrix $\boldsymbol{M}_j^{\overline{N}}$ and Positive 1D Kernel

Formalization of Section 2.3 (Definition 1, eqs. (2.14)–(2.17)) and Section 3.2 (Lemma 1,
eqs. (3.3)–(3.4)) of Qing He, Jingwei Hu, and Zhennan Zhou, *A Structure Preserving Numerical
Scheme for Fokker--Planck Equations of Structured Neural Networks with Learning Rules*
(`arXiv:2109.04667v2`, `update_2022Apr21.tex`):

1. **Matrix construction and flux equivalence**: decomposition `matrixM M r = tridiagSG M +
   fluxShiftMatrix r` of the $n_v \times n_v$ Scharfetter--Gummel + reset-flux-shift matrix,
   column-sum vanishing, Z-matrix and block-irreducibility properties, and exact equivalence with
   the implicit $v$-step `IsVSplitStep` (eqs. (2.16), (2.17), (3.5)).
2. **Positive one-dimensional kernel (Lemma 1)**: constructive backward recurrence `kernelVec M r`
   (eq. (3.4)), cumulative lower-triangular reduction `lowerTriOnes`, proof that
   $\ker \boldsymbol{M}$ is one-dimensional and spanned by a strictly positive vector (for all
   positive weights `M`, generalizing $\overline{N} \ge 0$), and classification via
   `PaperLib.LinearAlgebra.Matrix.MMatrix` as a block-irreducible singular almost non-singular
   M-matrix of rank $n_v - 1$.
3. **Formalized literal-stencil counterexamples**:
   - Branch-overwrite collision in Definition 1 (eq. (2.14)): `paperMatrixMLiteral`
     drops `-1` when $r = n_v - 2$ (colliding with $l = k + 1$) or $r = n_v - 1$ (colliding with
     $l = k = n_v$), making `paperMatrixMLiteral (sgNodeWeights g c 0 0) r` nonsingular with
     trivial kernel and refuting Lemma 1.
   - Bidiagonal preconditioner and index-swap discrepancy in the proof of Lemma 1
     (Section 3.2, eq. (3.4)): `paperBidiagL` fails to eliminate subdiagonal entries for
     $n_v \ge 3$ (repaired by `lowerTriOnes`), and eq. (3.4) swaps node/weight subscripts.

## Main declarations

- `Papers.arxiv_2109_04667.tridiagSG`, `Papers.arxiv_2109_04667.fluxShiftMatrix`,
  `Papers.arxiv_2109_04667.matrixM`, `Papers.arxiv_2109_04667.schemeMatrixM`,
  `Papers.arxiv_2109_04667.schemeMatrixMFull`
- `Papers.arxiv_2109_04667.matrixM_isZMatrix`, `Papers.arxiv_2109_04667.sum_matrixM_col_eq_zero`,
  `Papers.arxiv_2109_04667.matrixM_isBlockIrreducible`
- `Papers.arxiv_2109_04667.isVSplitStep_iff_matrixEq`,
  `Papers.arxiv_2109_04667.isVSIStep_iff_matrixEq`,
  `Papers.arxiv_2109_04667.isVFIStep_iff_matrixEq`
- `Papers.arxiv_2109_04667.lowerTriOnes`, `Papers.arxiv_2109_04667.kernelVec`,
  `Papers.arxiv_2109_04667.kernelVec_pos`, `Papers.arxiv_2109_04667.matrixM_mulVec_kernelVec`,
  `Papers.arxiv_2109_04667.matrixM_mulVec_eq_zero_iff`,
  `Papers.arxiv_2109_04667.exists_pos_matrixM_mulVec_eq_zero`,
  `Papers.arxiv_2109_04667.exists_pos_schemeMatrixM_mulVec_eq_zero`
- `Papers.arxiv_2109_04667.matrixM_isAlmostNonsingularMMatrix`,
  `Papers.arxiv_2109_04667.matrixM_isSingularMMatrix`,
  `Papers.arxiv_2109_04667.finrank_ker_matrixM`, `Papers.arxiv_2109_04667.rank_matrixM`
- `Papers.arxiv_2109_04667.paperMatrixMLiteral`, `Papers.arxiv_2109_04667.paperBidiagL`,
  `Papers.arxiv_2109_04667.erratum_matrixM_collision_refutes_kernel`,
  `Papers.arxiv_2109_04667.erratum_matrixM_last_collision_refutes_kernel`,
  `Papers.arxiv_2109_04667.erratum_bidiagL_nonvanishing_lower`,
  `Papers.arxiv_2109_04667.erratum_kernelVec_recurrence_index_swap`

## Source correspondence

From `arXiv:2109.04667v2` (`update_2022Apr21.tex`):
- Section 2.3, Definition 1, eqs. (2.14)–(2.17): `tridiagSG`, `fluxShiftMatrix`, `matrixM`,
  `schemeMatrixM`, `isVSplitStep_iff_matrixEq`, `isVSIStep_iff_matrixEq`,
  `isVFIStep_iff_matrixEq`.
- Section 3.2, Lemma 1, eqs. (3.3)–(3.4): `lowerTriOnes`, `kernelVec`,
  `exists_pos_matrixM_mulVec_eq_zero`, `exists_pos_schemeMatrixM_mulVec_eq_zero`,
  `finrank_ker_matrixM`, `rank_matrixM`.

## Formalization notes

Two statement and proof discrepancies in the source are formally exhibited with Lean
counterexamples:
1. Definition 1 (Section 2.3, eq. (2.14), `update_2022Apr21.tex:287-304`): the exclusive
   `\begin{cases}` branch `-1` at `(k = r+1, l = n_v)` collides with `l = k+1` when `r = n_v - 2`
   and with `l = k = n_v` when `r = n_v - 1`. Adding `fluxShiftMatrix r` to `tridiagSG M` resolves
   both collisions and matches `vFlux` (eq. (2.12)).
2. Proof of Lemma 1 (Section 3.2, eq. (3.4), `update_2022Apr21.tex:385-414`): the bidiagonal
   matrix `paperBidiagL` leaves nonzero subdiagonal entries in `L * M` for `n_v ≥ 3`, and
   eq. (3.4) reverses node/weight indices; replacing `L` with cumulative sums `lowerTriOnes`
   produces the repaired recurrence satisfied by `kernelVec`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04667

open Finset Matrix

/-! ### 1. Matrix $\boldsymbol{M}_j^{\overline{N}}$ Construction and Structural Properties -/

section MatrixDef

variable {nv : ℕ}

/-- Symmetric Scharfetter--Gummel tridiagonal $n_v \times n_v$ discretization matrix built from
positive node weights `M : Fin nv → ℝ`. -/
def tridiagSG (M : Fin nv → ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (if hlo : 0 < i.val then
          harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) / M i else 0) +
        (if hhi : i.val + 1 < nv then
          harmonicMean (M i) (M ⟨i.val + 1, hhi⟩) / M i else 0)
    else if j.val = i.val + 1 then
      -harmonicMean (M i) (M j) / M j
    else if i.val = j.val + 1 then
      -harmonicMean (M j) (M i) / M j
    else 0

/-- Definitional entry evaluation of `tridiagSG`. -/
theorem tridiagSG_apply (M : Fin nv → ℝ) (i j : Fin nv) :
    tridiagSG M i j =
      if i = j then
        (if hlo : 0 < i.val then
            harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) / M i else 0) +
          (if hhi : i.val + 1 < nv then
            harmonicMean (M i) (M ⟨i.val + 1, hhi⟩) / M i else 0)
      else if j.val = i.val + 1 then
        -harmonicMean (M i) (M j) / M j
      else if i.val = j.val + 1 then
        -harmonicMean (M j) (M i) / M j
      else 0 := rfl

/-- Superdiagonal entry of `tridiagSG` at `j.val = i.val + 1`. -/
theorem tridiagSG_apply_succ (M : Fin nv → ℝ) {i j : Fin nv}
    (hij : j.val = i.val + 1) :
    tridiagSG M i j = -harmonicMean (M i) (M j) / M j := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  rw [tridiagSG_apply, ite_eq_right hne, ite_eq_left hij]

/-- Subdiagonal entry of `tridiagSG` at `i.val = j.val + 1`. -/
theorem tridiagSG_apply_pred (M : Fin nv → ℝ) {i j : Fin nv}
    (hij : i.val = j.val + 1) :
    tridiagSG M i j = -harmonicMean (M j) (M i) / M j := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  have hns : j.val ≠ i.val + 1 := by omega
  rw [tridiagSG_apply, ite_eq_right hne, ite_eq_right hns, ite_eq_left hij]

/-- Rank-one flux-shift correction matrix placing `+1` at `(nv - 1, nv - 1)` and `-1` at
`(r, nv - 1)` (`0` identically when `r = nv - 1`). -/
def fluxShiftMatrix [NeZero nv] (r : Fin nv) : Matrix (Fin nv) (Fin nv) ℝ :=
  Matrix.of fun i j ↦
    if j = lastActiveIdx nv then
      (if i = lastActiveIdx nv then 1 else 0) - (if i = r then 1 else 0)
    else 0

/-- Definitional entry evaluation of `fluxShiftMatrix`. -/
theorem fluxShiftMatrix_apply [NeZero nv] (r i j : Fin nv) :
    fluxShiftMatrix r i j =
      if j = lastActiveIdx nv then
        (if i = lastActiveIdx nv then 1 else 0) - (if i = r then 1 else 0)
      else 0 := rfl

/-- Combined Scharfetter--Gummel + flux-shift matrix $\boldsymbol{M}$ formed by additive
superposition `tridiagSG M + fluxShiftMatrix r`. -/
def matrixM [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) : Matrix (Fin nv) (Fin nv) ℝ :=
  tridiagSG M + fluxShiftMatrix r

/-- Definitional unfolding of `matrixM`. -/
theorem matrixM_def [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) :
    matrixM M r = tridiagSG M + fluxShiftMatrix r := rfl

/-- Scheme matrix $\boldsymbol{M}_j^{\overline{N}}$ built from `sgNodeWeights`. -/
def schemeMatrixM [NeZero nv] {nw : ℕ} (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (nbar : ℝ) (j : Fin (nw + 1)) : Matrix (Fin nv) (Fin nv) ℝ :=
  matrixM (sgNodeWeights g c nbar j) r

/-- Definitional unfolding of `schemeMatrixM`. -/
theorem schemeMatrixM_def [NeZero nv] {nw : ℕ} (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (nbar : ℝ) (j : Fin (nw + 1)) :
    schemeMatrixM g c r nbar j = matrixM (sgNodeWeights g c nbar j) r := rfl

/-- Weight-coupled scheme matrix built from `sgNodeWeightsFull`. -/
def schemeMatrixMFull [NeZero nv] {nw : ℕ} (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (nbar : ℝ) (j : Fin (nw + 1)) : Matrix (Fin nv) (Fin nv) ℝ :=
  matrixM (sgNodeWeightsFull g c nbar j) r

/-- Definitional unfolding of `schemeMatrixMFull`. -/
theorem schemeMatrixMFull_def [NeZero nv] {nw : ℕ} (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (nbar : ℝ) (j : Fin (nw + 1)) :
    schemeMatrixMFull g c r nbar j = matrixM (sgNodeWeightsFull g c nbar j) r := rfl

/-- Off-diagonal nonpositivity (`Matrix.IsZMatrix`) of `tridiagSG M` when `M ≥ 0`. -/
theorem tridiagSG_isZMatrix {M : Fin nv → ℝ} (hM : ∀ i, 0 ≤ M i) :
    (tridiagSG M).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [tridiagSG_apply, ite_eq_right hij]
  split_ifs
  · rw [neg_div, neg_nonpos, harmonicMean_def]
    exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hM i)) (hM j))
      (add_nonneg (hM i) (hM j))) (hM j)
  · rw [neg_div, neg_nonpos, harmonicMean_def]
    exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hM j)) (hM i))
      (add_nonneg (hM j) (hM i))) (hM j)
  · exact le_rfl

/-- `fluxShiftMatrix r` is always a Z-matrix. -/
theorem fluxShiftMatrix_isZMatrix [NeZero nv] (r : Fin nv) :
    (fluxShiftMatrix r).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [fluxShiftMatrix_apply]
  split_ifs with hjl hil
  · subst hjl; exact absurd hil hij
  · subst hjl; exact absurd hil hij
  · norm_num
  · norm_num
  · exact le_rfl

/-- `matrixM M r` is a Z-matrix whenever `∀ i, 0 ≤ M i`. -/
theorem matrixM_isZMatrix [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 ≤ M i) (r : Fin nv) :
    (matrixM M r).IsZMatrix := by
  rw [matrixM_def]
  exact (tridiagSG_isZMatrix hM).add (fluxShiftMatrix_isZMatrix r)

/-- Diagonal entries of `matrixM M r` are nonnegative whenever `∀ i, 0 ≤ M i`. -/
theorem matrixM_diag_nonneg [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 ≤ M i) (r i : Fin nv) :
    0 ≤ matrixM M r i i := by
  rw [matrixM_def, Matrix.add_apply, tridiagSG_apply, ite_eq_left rfl, fluxShiftMatrix_apply]
  have h1 : 0 ≤ if hlo : 0 < i.val then
      harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) / M i else 0 := by
    split_ifs
    · rw [harmonicMean_def]
      exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hM _)) (hM i))
        (add_nonneg (hM _) (hM i))) (hM i)
    · exact le_rfl
  have h2 : 0 ≤ if hhi : i.val + 1 < nv then
      harmonicMean (M i) (M ⟨i.val + 1, hhi⟩) / M i else 0 := by
    split_ifs
    · rw [harmonicMean_def]
      exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hM i)) (hM _))
        (add_nonneg (hM i) (hM _))) (hM i)
    · exact le_rfl
  have h3 : 0 ≤ if i = lastActiveIdx nv then
      (if i = lastActiveIdx nv then (1 : ℝ) else 0) - (if i = r then 1 else 0) else 0 := by
    split_ifs <;> norm_num
  linarith

/-- Whenever `r.val + 2 < nv`, `matrixM M r` agrees entrywise with the non-colliding piecewise
tridiagonal and flux-shift stencil. -/
theorem matrixM_apply_of_lt [NeZero nv] (M : Fin nv → ℝ) {r : Fin nv}
    (hr : r.val + 2 < nv) (i j : Fin nv) :
    matrixM M r i j =
      if i = j then
        tridiagSG M i i + (if i = lastActiveIdx nv then 1 else 0)
      else if j.val = i.val + 1 then
        -harmonicMean (M i) (M j) / M j
      else if i.val = j.val + 1 then
        -harmonicMean (M j) (M i) / M j
      else if i = r ∧ j = lastActiveIdx nv then
        -1
      else 0 := by
  rw [matrixM_def, Matrix.add_apply, fluxShiftMatrix_apply]
  have hr_last : r ≠ lastActiveIdx nv := fun h ↦ by
    have := congrArg Fin.val h
    simp only [val_lastActiveIdx] at this
    omega
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hil : i = lastActiveIdx nv
    · have hir : i ≠ r := hil ▸ hr_last.symm
      rw [ite_eq_left hil, ite_eq_left hil, ite_eq_right hir, sub_zero]
    · rw [ite_eq_right hil, add_zero, ite_eq_right hil, add_zero]
  · rw [ite_eq_right hij]
    by_cases hsucc : j.val = i.val + 1
    · rw [tridiagSG_apply_succ M hsucc, ite_eq_left hsucc]
      by_cases hjlast : j = lastActiveIdx nv
      · have hir : i ≠ r := fun h ↦ by
          have hv : i.val = r.val := congrArg Fin.val h
          have hvj : j.val = nv - 1 := by simp [hjlast]
          omega
        have hil : i ≠ lastActiveIdx nv := by
          intro h; subst h; simp only [val_lastActiveIdx] at hsucc; omega
        rw [ite_eq_left hjlast, ite_eq_right hil, ite_eq_right hir, sub_self, add_zero]
      · rw [ite_eq_right hjlast, add_zero]
    · rw [ite_eq_right hsucc]
      by_cases hpred : i.val = j.val + 1
      · have hjlast : j ≠ lastActiveIdx nv := fun h ↦ by
          have hvj : j.val = nv - 1 := by simp [h]
          omega
        rw [tridiagSG_apply_pred M hpred, ite_eq_left hpred, ite_eq_right hjlast, add_zero]
      · rw [ite_eq_right hpred]
        have htri0 : tridiagSG M i j = 0 := by
          rw [tridiagSG_apply, ite_eq_right hij, ite_eq_right hsucc, ite_eq_right hpred]
        rw [htri0, zero_add]
        by_cases hir_j : i = r ∧ j = lastActiveIdx nv
        · have hil : i ≠ lastActiveIdx nv := hir_j.1 ▸ hr_last
          rw [ite_eq_left hir_j, ite_eq_left hir_j.2, ite_eq_right hil, ite_eq_left hir_j.1,
            zero_sub]
        · rw [ite_eq_right hir_j]
          by_cases hjlast : j = lastActiveIdx nv
          · have hir : i ≠ r := fun h ↦ hir_j ⟨h, hjlast⟩
            have hil : i ≠ lastActiveIdx nv := fun h ↦ hij (h.trans hjlast.symm)
            rw [ite_eq_left hjlast, ite_eq_right hil, ite_eq_right hir, sub_self]
          · rw [ite_eq_right hjlast]

end MatrixDef

/-! ### 2. Flux-Difference Factorization and Equivalence with `IsVSplitStep` -/

section FluxEquivalence

variable {nv nw : ℕ}

/-- Diffusive Scharfetter--Gummel interface flux `(M_{k-1/2}) (x_k / M_k - x_{k-1} / M_{k-1})`
indexed by `k ∈ Fin (nv + 1)`, vanishing at outer boundaries `k = 0` and `k = nv`. -/
def sgFlux (M x : Fin nv → ℝ) (k : Fin (nv + 1)) : ℝ :=
  if hk0 : k.val = 0 then 0
  else if hknv : k.val = nv then 0
  else
    let i : Fin nv := ⟨k.val - 1, by omega⟩
    let i1 : Fin nv := ⟨k.val, by omega⟩
    harmonicMean (M i) (M i1) * (x i1 / M i1 - x i / M i)

/-- Definitional unfolding of `sgFlux`. -/
theorem sgFlux_def (M x : Fin nv → ℝ) (k : Fin (nv + 1)) :
    sgFlux M x k =
      if hk0 : k.val = 0 then 0
      else if hknv : k.val = nv then 0
      else
        let i : Fin nv := ⟨k.val - 1, by omega⟩
        let i1 : Fin nv := ⟨k.val, by omega⟩
        harmonicMean (M i) (M i1) * (x i1 / M i1 - x i / M i) := rfl

@[simp, grind =]
theorem sgFlux_zero (M x : Fin nv → ℝ) : sgFlux M x 0 = 0 := by
  simp [sgFlux_def]

@[simp, grind =]
theorem sgFlux_last (M x : Fin nv → ℝ) : sgFlux M x (Fin.last nv) = 0 := by
  simp [sgFlux_def]

/-- Interior evaluation of `sgFlux` at interface `⟨k, _⟩` with `0 < k < nv`. -/
theorem sgFlux_interior (M x : Fin nv → ℝ) {k : ℕ} (hk0 : 0 < k) (hknv : k < nv) :
    sgFlux M x ⟨k, by omega⟩ =
      harmonicMean (M ⟨k - 1, by omega⟩) (M ⟨k, hknv⟩) *
        (x ⟨k, hknv⟩ / M ⟨k, hknv⟩ - x ⟨k - 1, by omega⟩ / M ⟨k - 1, by omega⟩) := by
  rw [sgFlux_def, dite_eq_right (fun h ↦ by simp only at h; omega),
    dite_eq_right (fun h ↦ by simp only at h; omega)]

/-- Flux-shift jump interface term `1_{r + 1 ≤ k < nv} · x_{nv - 1}` on `Fin (nv + 1)`. -/
def shiftFlux [NeZero nv] (r : Fin nv) (x : Fin nv → ℝ) (k : Fin (nv + 1)) : ℝ :=
  if r.val + 1 ≤ k.val ∧ k.val < nv then x (lastActiveIdx nv) else 0

/-- Definitional unfolding of `shiftFlux`. -/
theorem shiftFlux_def [NeZero nv] (r : Fin nv) (x : Fin nv → ℝ) (k : Fin (nv + 1)) :
    shiftFlux r x k =
      if r.val + 1 ≤ k.val ∧ k.val < nv then x (lastActiveIdx nv) else 0 := rfl

@[simp, grind =]
theorem shiftFlux_zero [NeZero nv] (r : Fin nv) (x : Fin nv → ℝ) : shiftFlux r x 0 = 0 := by
  simp [shiftFlux_def]

@[simp, grind =]
theorem shiftFlux_last [NeZero nv] (r : Fin nv) (x : Fin nv → ℝ) :
    shiftFlux r x (Fin.last nv) = 0 := by
  simp [shiftFlux_def]

/-- Exact row evaluation of `tridiagSG M *ᵥ x` as `sgFlux M x i.castSucc - sgFlux M x i.succ`. -/
theorem tridiagSG_mulVec_apply (M x : Fin nv → ℝ) (i : Fin nv) :
    (tridiagSG M *ᵥ x) i = sgFlux M x i.castSucc - sgFlux M x i.succ := by
  rw [Matrix.mulVec, dotProduct]
  have hterm (j : Fin nv) : tridiagSG M i j * x j =
      (if j = i then tridiagSG M i i * x i else 0) +
        (if h : j.val = i.val + 1 then (-harmonicMean (M i) (M j) / M j) * x j else 0) +
        (if h : i.val = j.val + 1 then (-harmonicMean (M j) (M i) / M j) * x j else 0) := by
    by_cases hij : i = j
    · subst hij
      have h1 : i.val ≠ i.val + 1 := by omega
      rw [ite_eq_left rfl, dite_eq_right h1, add_zero, add_zero]
    · by_cases hs : j.val = i.val + 1
      · have hp : i.val ≠ j.val + 1 := by omega
        rw [tridiagSG_apply_succ M hs, ite_eq_right (Ne.symm hij), dite_eq_left hs,
          dite_eq_right hp, zero_add, add_zero]
      · by_cases hp : i.val = j.val + 1
        · rw [tridiagSG_apply_pred M hp, ite_eq_right (Ne.symm hij), dite_eq_right hs,
            dite_eq_left hp, zero_add, zero_add]
        · rw [tridiagSG_apply, ite_eq_right hij, ite_eq_right hs, ite_eq_right hp,
            ite_eq_right (Ne.symm hij), dite_eq_right hs, dite_eq_right hp]
          norm_num
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsdiag :
      ∑ j : Fin nv, (if j = i then tridiagSG M i i * x i else 0) = tridiagSG M i i * x i := by
    simp
  have hssucc :
      ∑ j : Fin nv, (if h : j.val = i.val + 1 then (-harmonicMean (M i) (M j) / M j) * x j else 0) =
        if hhi : i.val + 1 < nv then
          (-harmonicMean (M i) (M ⟨i.val + 1, hhi⟩) / M ⟨i.val + 1, hhi⟩) * x ⟨i.val + 1, hhi⟩
        else 0 := by
    by_cases hhi : i.val + 1 < nv
    · rw [dite_eq_left hhi]
      refine (Finset.sum_eq_single ⟨i.val + 1, hhi⟩ ?_ ?_).trans ?_
      · intro b _ hb
        rw [dite_eq_right]
        intro hval
        exact hb (Fin.ext hval)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_left rfl]
    · rw [dite_eq_right hhi]
      exact Finset.sum_eq_zero fun b _ ↦ dite_eq_right (by omega)
  have hspred :
      ∑ j : Fin nv, (if h : i.val = j.val + 1 then (-harmonicMean (M j) (M i) / M j) * x j else 0) =
        if hlo : 0 < i.val then
          (-harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) / M ⟨i.val - 1, by omega⟩) *
            x ⟨i.val - 1, by omega⟩
        else 0 := by
    by_cases hlo : 0 < i.val
    · rw [dite_eq_left hlo]
      have hpr : i.val = (⟨i.val - 1, by omega⟩ : Fin nv).val + 1 := by simp; omega
      refine (Finset.sum_eq_single ⟨i.val - 1, by omega⟩ ?_ ?_).trans ?_
      · intro b _ hb
        rw [dite_eq_right]
        intro hval
        exact hb (Fin.ext (by omega))
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_left hpr]
    · rw [dite_eq_right hlo]
      exact Finset.sum_eq_zero fun b _ ↦ dite_eq_right (by omega)
  rw [hsdiag, hssucc, hspred, tridiagSG_apply, ite_eq_left rfl]
  have hleft :
      sgFlux M x i.castSucc =
        if hlo : 0 < i.val then
          harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) *
            (x i / M i - x ⟨i.val - 1, by omega⟩ / M ⟨i.val - 1, by omega⟩)
        else 0 := by
    by_cases hlo : 0 < i.val
    · rw [dite_eq_left hlo]
      have hcast : i.castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hcast, sgFlux_interior M x hlo (by omega)]
    · rw [dite_eq_right hlo]
      have hi0 : i.castSucc = 0 := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
      rw [hi0, sgFlux_zero]
  have hright :
      sgFlux M x i.succ =
        if hhi : i.val + 1 < nv then
          harmonicMean (M i) (M ⟨i.val + 1, hhi⟩) *
            (x ⟨i.val + 1, hhi⟩ / M ⟨i.val + 1, hhi⟩ - x i / M i)
        else 0 := by
    by_cases hhi : i.val + 1 < nv
    · rw [dite_eq_left hhi]
      have hsucc : i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
      rw [hsucc, sgFlux_interior M x (Nat.succ_pos _) hhi]
      rfl
    · rw [dite_eq_right hhi]
      have hilast : i.succ = Fin.last nv := Fin.ext (by simp; omega)
      rw [hilast, sgFlux_last]
  rw [hleft, hright]
  by_cases hlo : 0 < i.val <;> by_cases hhi : i.val + 1 < nv
  · rw [dite_eq_left hlo, dite_eq_left hhi, dite_eq_left hlo, dite_eq_left hhi,
      dite_eq_left hlo, dite_eq_left hhi]; ring
  · rw [dite_eq_left hlo, dite_eq_right hhi, dite_eq_left hlo, dite_eq_right hhi,
      dite_eq_left hlo, dite_eq_right hhi]; ring
  · rw [dite_eq_right hlo, dite_eq_left hhi, dite_eq_right hlo, dite_eq_left hhi,
      dite_eq_right hlo, dite_eq_left hhi]; ring
  · rw [dite_eq_right hlo, dite_eq_right hhi, dite_eq_right hlo, dite_eq_right hhi,
      dite_eq_right hlo, dite_eq_right hhi]; ring

/-- Exact row evaluation of `fluxShiftMatrix r *ᵥ x` as
`shiftFlux r x i.castSucc - shiftFlux r x i.succ`. -/
theorem fluxShiftMatrix_mulVec_apply [NeZero nv] (r : Fin nv) (x : Fin nv → ℝ) (i : Fin nv) :
    (fluxShiftMatrix r *ᵥ x) i = shiftFlux r x i.castSucc - shiftFlux r x i.succ := by
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ j : Fin nv, fluxShiftMatrix r i j * x j =
        ((if i = lastActiveIdx nv then 1 else 0) - (if i = r then 1 else 0)) *
          x (lastActiveIdx nv) := by
    refine (Finset.sum_eq_single (lastActiveIdx nv) ?_ ?_).trans ?_
    · intro b _ hb; simp [fluxShiftMatrix_apply, hb]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [fluxShiftMatrix_apply]
  rw [hsum, shiftFlux_def, shiftFlux_def]
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hil : i = lastActiveIdx nv <;> by_cases hir : i = r
  · have hival : i.val = nv - 1 := by rw [hil, val_lastActiveIdx]
    have h1 : ¬(r.val + 1 ≤ i.val ∧ i.val < nv) := by
      have hrval : r.val = i.val := congrArg Fin.val hir.symm; omega
    have h2 : ¬(r.val + 1 ≤ i.val + 1 ∧ i.val + 1 < nv) := by omega
    rw [ite_eq_left hil, ite_eq_left hir, ite_eq_right h1, ite_eq_right h2]
    ring
  · have hival : i.val = nv - 1 := by rw [hil, val_lastActiveIdx]
    have h1 : r.val + 1 ≤ i.val ∧ i.val < nv := by
      have : r.val ≠ i.val := fun h ↦ hir (Fin.ext h.symm); omega
    have h2 : ¬(r.val + 1 ≤ i.val + 1 ∧ i.val + 1 < nv) := by omega
    rw [ite_eq_left hil, ite_eq_right hir, ite_eq_left h1, ite_eq_right h2]
    ring
  · have hival : i.val ≠ nv - 1 := fun h ↦ hil (Fin.ext (by simp [val_lastActiveIdx, h]))
    have hrval : r.val = i.val := congrArg Fin.val hir.symm
    have h1 : ¬(r.val + 1 ≤ i.val ∧ i.val < nv) := by omega
    have h2 : r.val + 1 ≤ i.val + 1 ∧ i.val + 1 < nv := by omega
    rw [ite_eq_right hil, ite_eq_left hir, ite_eq_right h1, ite_eq_left h2]
    ring
  · have hival : i.val ≠ nv - 1 := fun h ↦ hil (Fin.ext (by simp [val_lastActiveIdx, h]))
    have hi_lt : i.val + 1 < nv := by omega
    by_cases hri : r.val < i.val
    · have h1 : r.val + 1 ≤ i.val ∧ i.val < nv := by omega
      have h2 : r.val + 1 ≤ i.val + 1 ∧ i.val + 1 < nv := by omega
      rw [ite_eq_right hil, ite_eq_right hir, ite_eq_left h1, ite_eq_left h2]
      ring
    · have hneq : i.val ≠ r.val := fun h ↦ hir (Fin.ext h)
      have h1 : ¬(r.val + 1 ≤ i.val ∧ i.val < nv) := by omega
      have h2 : ¬(r.val + 1 ≤ i.val + 1 ∧ i.val + 1 < nv) := by omega
      rw [ite_eq_right hil, ite_eq_right hir, ite_eq_right h1, ite_eq_right h2]
      ring

/-- Combined flux-difference representation
`(matrixM M r *ᵥ x) i = totalFlux i.castSucc - totalFlux i.succ`. -/
theorem matrixM_mulVec_apply [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) (x : Fin nv → ℝ)
    (i : Fin nv) :
    (matrixM M r *ᵥ x) i =
      (sgFlux M x i.castSucc + shiftFlux r x i.castSucc) -
        (sgFlux M x i.succ + shiftFlux r x i.succ) := by
  rw [matrixM_def, Matrix.add_mulVec, Pi.add_apply, tridiagSG_mulVec_apply,
    fluxShiftMatrix_mulVec_apply]
  ring

/-- Every column sum of `matrixM M r` vanishes identically. -/
theorem sum_matrixM_mulVec_eq_zero [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) (x : Fin nv → ℝ) :
    ∑ i : Fin nv, (matrixM M r *ᵥ x) i = 0 := by
  obtain ⟨m, hnv⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne nv)
  subst hnv
  simp_rw [matrixM_mulVec_apply]
  have h := sum_interface_diff_eq_zero (fun k : Fin (m + 2) ↦ sgFlux M x k + shiftFlux r x k)
    (by rw [sgFlux_zero, shiftFlux_zero, add_zero])
    (by rw [sgFlux_last, shiftFlux_last, add_zero])
  rw [Finset.sum_congr rfl fun i _ ↦ (neg_sub _ _).symm, Finset.sum_neg_distrib, neg_eq_zero]
  exact h

/-- Entrywise column sums of `matrixM M r` vanish for every column `j`. -/
theorem sum_matrixM_col_eq_zero [NeZero nv] (M : Fin nv → ℝ) (r j : Fin nv) :
    ∑ i : Fin nv, matrixM M r i j = 0 := by
  classical
  have h := sum_matrixM_mulVec_eq_zero M r (Pi.single j 1)
  simpa [Matrix.mulVec_single_one] using h

/-- Bridge between `vFlux` and `(a / g.dv) * (sgFlux + shiftFlux)` when `0 < g.dv`. -/
theorem vFlux_eq_sgFlux_add_shiftFlux [NeZero nv] (M : Fin nv → ℝ) (g : Grid nv nw)
    (hdv : 0 < g.dv) (a : ℝ) (r : Fin nv) (x : Fin nv → ℝ) (k : Fin (nv + 1)) :
    vFlux M g a r (a * x (lastActiveIdx nv) / g.dv) x k =
      (a / g.dv) * (sgFlux M x k + shiftFlux r x k) := by
  by_cases hk0 : k.val = 0
  · have hkz : k = 0 := Fin.ext hk0
    subst hkz
    simp
  · by_cases hknv : k.val = nv
    · have hkl : k = Fin.last nv := Fin.ext hknv
      subst hkl
      simp
    · have hk_lt : k.val < nv := by omega
      let i : ℕ := k.val - 1
      have hi_lt : i + 1 < nv := by simp only [i]; omega
      have hk_eq : (⟨i + 1, by omega⟩ : Fin (nv + 1)) = k := Fin.ext (by simp [i]; omega)
      rw [← hk_eq, vFlux_interior M g a r _ x hi_lt,
        sgFlux_interior M x (Nat.succ_pos i) hi_lt, shiftFlux_def]
      have hheav := heaviside_vHalf_sub_vPoint hdv ⟨i, by omega⟩ r
      have hsub_le : (r ≤ ⟨i, by omega⟩) ↔ r.val + 1 ≤ i + 1 := by
        simp only [Fin.le_def]
        omega
      rw [hheav, if_congr hsub_le rfl rfl]
      have hf0 : (⟨i.succ - 1, by omega⟩ : Fin nv) = ⟨i, by omega⟩ := Fin.ext (by simp)
      have hf1 : (⟨i.succ, hi_lt⟩ : Fin nv) = ⟨1 + i, by omega⟩ :=
        Fin.ext (by simp only; omega)
      by_cases hrk : r.val + 1 ≤ i + 1
      · have h1 : r.val + 1 ≤ (⟨i + 1, by omega⟩ : Fin (nv + 1)).val ∧
            (⟨i + 1, by omega⟩ : Fin (nv + 1)).val < nv := ⟨hrk, hi_lt⟩
        rw [ite_eq_left hrk, ite_eq_left h1, hf0, hf1]
        ring
      · have h1 : ¬(r.val + 1 ≤ (⟨i + 1, by omega⟩ : Fin (nv + 1)).val ∧
            (⟨i + 1, by omega⟩ : Fin (nv + 1)).val < nv) := by
          simp only; omega
        rw [ite_eq_right hrk, ite_eq_right h1, hf0, hf1]
        ring

/-- Rowwise identity linking `a • (matrixM M r *ᵥ pCol)` to the negative $v$-flux difference
with `N = a * pCol (lastActiveIdx nv) / g.dv`. -/
theorem smul_matrixM_mulVec_eq_vFlux_diff [NeZero nv] (M : Fin nv → ℝ) (g : Grid nv nw)
    (hdv : 0 < g.dv) (a : ℝ) (r : Fin nv) (pCol : Fin nv → ℝ) (i : Fin nv) :
    (a • (matrixM M r *ᵥ pCol)) i =
      -(g.dv *
        (vFlux M g a r (a * pCol (lastActiveIdx nv) / g.dv) pCol i.succ -
          vFlux M g a r (a * pCol (lastActiveIdx nv) / g.dv) pCol i.castSucc)) := by
  rw [Pi.smul_apply, smul_eq_mul, matrixM_mulVec_apply,
    vFlux_eq_sgFlux_add_shiftFlux M g hdv a r pCol i.succ,
    vFlux_eq_sgFlux_add_shiftFlux M g hdv a r pCol i.castSucc]
  have hdv0 : g.dv ≠ 0 := hdv.ne'
  field_simp [hdv0]
  ring

/-- Matrix equation equivalence for the implicit $v$-step: under $\Delta v > 0$, $\Delta t \ne 0$,
and $\varepsilon \ne 0$, `IsVSplitStep g c r M pStar pNext` holds iff the boundary condition
$p_{n_v, j}^{\mathrm{next}} = 0$ holds and each $w$-column satisfies
$(\varepsilon \boldsymbol{I} + \frac{a \Delta t}{(\Delta v)^2} \boldsymbol{M}_j)
\boldsymbol{p}_{:, j}^{\mathrm{next}} = \varepsilon \boldsymbol{p}_{:, j}^*$. -/
theorem isVSplitStep_iff_matrixEq [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} (heps : c.eps ≠ 0) (r : Fin nv) (M : Fin (nw + 1) → Fin nv → ℝ)
    (pStar pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsVSplitStep g c r M pStar pNext ↔
      (∀ j : Fin (nw + 1), pNext (Fin.last nv) j = 0) ∧
        ∀ j : Fin (nw + 1),
          (c.eps • (1 : Matrix (Fin nv) (Fin nv) ℝ) +
              (c.a * g.dt / g.dv ^ 2) • matrixM (M j) r) *ᵥ
              (fun i ↦ pNext i.castSucc j) =
            c.eps • (fun i ↦ pStar i.castSucc j) := by
  rw [isVSplitStep_iff]
  refine and_congr_right fun _ ↦ ?_
  have hdv0 : g.dv ≠ 0 := hdv.ne'
  constructor
  · intro h j
    ext i
    have hi := h i j
    simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hrow := smul_matrixM_mulVec_eq_vFlux_diff (M j) g hdv c.a r
      (fun i' ↦ pNext i'.castSucc j) i
    rw [Pi.smul_apply, smul_eq_mul] at hrow
    have hfr : firingRate g c pNext j = c.a * pNext (lastActiveIdx nv).castSucc j / g.dv :=
      firingRate_def g c pNext j
    rw [hfr] at hi
    have hmul :
        c.eps * (pNext i.castSucc j - pStar i.castSucc j) =
          g.dt *
            ((vFlux (M j) g c.a r
                  (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.succ -
                vFlux (M j) g c.a r
                  (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.castSucc) /
              g.dv) := by
      calc c.eps * (pNext i.castSucc j - pStar i.castSucc j)
          = (c.eps * g.dt) * ((pNext i.castSucc j - pStar i.castSucc j) / g.dt) := by
              field_simp [hdt]
        _ = (c.eps * g.dt) * ((1 / c.eps) *
              ((vFlux (M j) g c.a r
                    (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                    (fun i' ↦ pNext i'.castSucc j) i.succ -
                  vFlux (M j) g c.a r
                    (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                    (fun i' ↦ pNext i'.castSucc j) i.castSucc) /
                g.dv)) := by rw [hi]
        _ = g.dt *
              ((vFlux (M j) g c.a r
                    (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                    (fun i' ↦ pNext i'.castSucc j) i.succ -
                  vFlux (M j) g c.a r
                    (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                    (fun i' ↦ pNext i'.castSucc j) i.castSucc) /
                g.dv) := by field_simp [heps]
    calc c.eps * pNext i.castSucc j +
          (c.a * g.dt / g.dv ^ 2) * (matrixM (M j) r *ᵥ fun i' ↦ pNext i'.castSucc j) i
        = c.eps * pNext i.castSucc j +
            (g.dt / g.dv ^ 2) * (c.a * (matrixM (M j) r *ᵥ fun i' ↦ pNext i'.castSucc j) i) := by
          ring
      _ = c.eps * pNext i.castSucc j +
            (g.dt / g.dv ^ 2) *
              (-(g.dv * (vFlux (M j) g c.a r
                  (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.succ -
                vFlux (M j) g c.a r
                  (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.castSucc))) := by rw [hrow]
      _ = c.eps * pNext i.castSucc j -
            g.dt * ((vFlux (M j) g c.a r
                  (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.succ -
                vFlux (M j) g c.a r
                  (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.castSucc) /
              g.dv) := by field_simp [hdv0]; ring
      _ = c.eps * pStar i.castSucc j := by linarith
  · intro h i j
    have hj := congrFun (h j) i
    simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    have hrow := smul_matrixM_mulVec_eq_vFlux_diff (M j) g hdv c.a r
      (fun i' ↦ pNext i'.castSucc j) i
    rw [Pi.smul_apply, smul_eq_mul] at hrow
    rw [firingRate_def]
    have hmul :
        c.eps * (pNext i.castSucc j - pStar i.castSucc j) =
          g.dt *
            ((vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.succ -
                vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.castSucc) /
              g.dv) := by
      have h1 :
          c.eps * pNext i.castSucc j +
              (g.dt / g.dv ^ 2) * (c.a * (matrixM (M j) r *ᵥ fun i' ↦ pNext i'.castSucc j) i) =
            c.eps * pStar i.castSucc j := by
        linear_combination hj
      rw [hrow] at h1
      have h2 :
          c.eps * pNext i.castSucc j -
              g.dt * ((vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                    (fun i' ↦ pNext i'.castSucc j) i.succ -
                  vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                    (fun i' ↦ pNext i'.castSucc j) i.castSucc) /
                g.dv) =
            c.eps * pStar i.castSucc j := by
        calc _ = c.eps * pNext i.castSucc j +
                (g.dt / g.dv ^ 2) *
                  -(g.dv * (vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                      (fun i' ↦ pNext i'.castSucc j) i.succ -
                    vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                      (fun i' ↦ pNext i'.castSucc j) i.castSucc)) := by
              field_simp [hdv0]; ring
          _ = c.eps * pStar i.castSucc j := h1
      linarith
    calc (pNext i.castSucc j - pStar i.castSucc j) / g.dt
        = (c.eps * (pNext i.castSucc j - pStar i.castSucc j)) / (c.eps * g.dt) := by
          field_simp [heps]
      _ = (g.dt *
            ((vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.succ -
                vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.castSucc) /
              g.dv)) / (c.eps * g.dt) := by rw [hmul]
      _ = (1 / c.eps) *
            ((vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.succ -
                vFlux (M j) g c.a r (c.a * pNext (lastActiveIdx nv).castSucc j / g.dv)
                  (fun i' ↦ pNext i'.castSucc j) i.castSucc) /
              g.dv) := by field_simp [heps, hdt]

/-- Combined $v$-SI scheme matrix equivalence: under $\Delta v > 0$, $\Delta t \ne 0$,
$\varepsilon \ne 0$, and $p_{n_v, j} = 0$, `IsVSIStep g c r p pNext` holds iff $p^{\mathrm{next}}$
satisfies the boundary condition and the linear system with `wSplitUpdate g c p` and
$\boldsymbol{M}_j^{\overline{N}^m}$. -/
theorem isVSIStep_iff_matrixEq [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} (heps : c.eps ≠ 0) (r : Fin nv)
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0) :
    IsVSIStep g c r p pNext ↔
      (∀ j : Fin (nw + 1), pNext (Fin.last nv) j = 0) ∧
        ∀ j : Fin (nw + 1),
          (c.eps • (1 : Matrix (Fin nv) (Fin nv) ℝ) +
              (c.a * g.dt / g.dv ^ 2) • schemeMatrixM g c r (totalFiringRate g c p) j) *ᵥ
              (fun i ↦ pNext i.castSucc j) =
            c.eps • (fun i ↦ wSplitUpdate g c p i.castSucc j) := by
  rw [isVSIStep_iff, isSchemeStep_iff_exists_split hdt c r _ hbc]
  constructor
  · rintro ⟨pStar, hw, hv⟩
    have hpStar : ∀ i : Fin nv, ∀ j : Fin (nw + 1),
        pStar i.castSucc j = wSplitUpdate g c p i.castSucc j := fun i j ↦ by
      have h2 := hw.2 i j
      rw [wSplitUpdate_castSucc]
      have hsub : (pStar i.castSucc j - p i.castSucc j) / g.dt =
          -((schemeGodunovWFlux g c p i j.succ -
            schemeGodunovWFlux g c p i j.castSucc) / g.dw) := by
        linarith
      have heq : pStar i.castSucc j =
          p i.castSucc j + g.dt * ((pStar i.castSucc j - p i.castSucc j) / g.dt) := by
        field_simp [hdt]; ring
      rw [heq, hsub]
      ring
    obtain ⟨hbcNext, hmat⟩ := (isVSplitStep_iff_matrixEq hdv hdt heps r _ pStar pNext).mp hv
    refine ⟨hbcNext, fun j ↦ ?_⟩
    rw [schemeMatrixM_def, hmat j]
    ext i
    simp [hpStar i j]
  · intro hmat
    refine ⟨wSplitUpdate g c p, isWSplitStep_wSplitUpdate hdt c p, ?_⟩
    exact (isVSplitStep_iff_matrixEq hdv hdt heps r _ (wSplitUpdate g c p) pNext).mpr hmat

/-- Combined $v$-FI scheme matrix equivalence: under $\Delta v > 0$, $\Delta t \ne 0$,
$\varepsilon \ne 0$, and $p_{n_v, j} = 0$, `IsVFIStep g c r p pNext` holds iff $p^{\mathrm{next}}$
satisfies the boundary condition and the nonlinear system with `wSplitUpdate g c p` and
$\boldsymbol{M}_j^{\overline{N}^{m+1}}$. -/
theorem isVFIStep_iff_matrixEq [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : g.dt ≠ 0)
    {c : NnlifCoeffs} (heps : c.eps ≠ 0) (r : Fin nv)
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0) :
    IsVFIStep g c r p pNext ↔
      (∀ j : Fin (nw + 1), pNext (Fin.last nv) j = 0) ∧
        ∀ j : Fin (nw + 1),
          (c.eps • (1 : Matrix (Fin nv) (Fin nv) ℝ) +
              (c.a * g.dt / g.dv ^ 2) • schemeMatrixM g c r (totalFiringRate g c pNext) j) *ᵥ
              (fun i ↦ pNext i.castSucc j) =
            c.eps • (fun i ↦ wSplitUpdate g c p i.castSucc j) := by
  rw [isVFIStep_iff, isSchemeStep_iff_exists_split hdt c r _ hbc]
  constructor
  · rintro ⟨pStar, hw, hv⟩
    have hpStar : ∀ i : Fin nv, ∀ j : Fin (nw + 1),
        pStar i.castSucc j = wSplitUpdate g c p i.castSucc j := fun i j ↦ by
      have h2 := hw.2 i j
      rw [wSplitUpdate_castSucc]
      have hsub : (pStar i.castSucc j - p i.castSucc j) / g.dt =
          -((schemeGodunovWFlux g c p i j.succ -
            schemeGodunovWFlux g c p i j.castSucc) / g.dw) := by
        linarith
      have heq : pStar i.castSucc j =
          p i.castSucc j + g.dt * ((pStar i.castSucc j - p i.castSucc j) / g.dt) := by
        field_simp [hdt]; ring
      rw [heq, hsub]
      ring
    obtain ⟨hbcNext, hmat⟩ := (isVSplitStep_iff_matrixEq hdv hdt heps r _ pStar pNext).mp hv
    refine ⟨hbcNext, fun j ↦ ?_⟩
    rw [schemeMatrixM_def, hmat j]
    ext i
    simp [hpStar i j]
  · intro hmat
    refine ⟨wSplitUpdate g c p, isWSplitStep_wSplitUpdate hdt c p, ?_⟩
    exact (isVSplitStep_iff_matrixEq hdv hdt heps r _ (wSplitUpdate g c p) pNext).mpr hmat

end FluxEquivalence

/-! ### 3. Cumulative Lower-Triangular Reduction and Positive 1D Kernel (Lemma 1) -/

section Kernel

variable {nv nw : ℕ}

/-- Cumulative lower-triangular all-ones matrix `(L_cumul)_{k l} = 1` if `l ≤ k` else `0`. -/
def lowerTriOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ if l.val ≤ k.val then 1 else 0

/-- Definitional entry evaluation of `lowerTriOnes`. -/
theorem lowerTriOnes_apply (n : ℕ) (k l : Fin n) :
    lowerTriOnes n k l = if l.val ≤ k.val then 1 else 0 := rfl

/-- Explicit bidiagonal inverse `D` of `lowerTriOnes n`: `1` on diagonal, `-1` on first
subdiagonal, `0` elsewhere. -/
private def lowerTriDiff (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ if k.val = l.val then 1 else if k.val = l.val + 1 then -1 else 0

private lemma lowerTriDiff_apply (n : ℕ) (k l : Fin n) :
    lowerTriDiff n k l = if k.val = l.val then 1 else if k.val = l.val + 1 then -1 else 0 := rfl

private lemma lowerTriDiff_mul_lowerTriOnes (n : ℕ) :
    lowerTriDiff n * lowerTriOnes n = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl]
    refine (Finset.sum_eq_single k ?_ ?_).trans ?_
    · intro m _ hm
      have hneq : k.val ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
      by_cases hm1 : k.val = m.val + 1
      · have hnot : ¬(k.val ≤ m.val) := by omega
        rw [lowerTriOnes_apply, ite_eq_right hnot, mul_zero]
      · rw [lowerTriDiff_apply, ite_eq_right hneq, ite_eq_right hm1, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [lowerTriDiff_apply, ite_eq_left rfl, lowerTriOnes_apply, ite_eq_left (le_refl _),
        mul_one]
  · rw [ite_eq_right hkl]
    by_cases hk0 : k.val = 0
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hneq : k.val ≠ m.val ∨ ¬(l.val ≤ m.val) := by
        by_cases hkm : k.val = m.val
        · right; intro hlm; apply hkl; ext; omega
        · exact Or.inl hkm
      rcases hneq with hkm | hlm
      · have hm1 : k.val ≠ m.val + 1 := by omega
        rw [lowerTriDiff_apply, ite_eq_right hkm, ite_eq_right hm1, zero_mul]
      · rw [lowerTriOnes_apply, ite_eq_right hlm, mul_zero]
    · let kPrev : Fin n := ⟨k.val - 1, by omega⟩
      have hkPrev_succ : k.val = kPrev.val + 1 := by simp [kPrev]; omega
      have hsum : ∑ m : Fin n, lowerTriDiff n k m * lowerTriOnes n m l =
          lowerTriDiff n k k * lowerTriOnes n k l +
            lowerTriDiff n k kPrev * lowerTriOnes n kPrev l := by
        rw [← Finset.sum_add_sum_compl {k, kPrev}]
        have hcompl : ∑ m ∈ ({k, kPrev}ᶜ : Finset (Fin n)),
            lowerTriDiff n k m * lowerTriOnes n m l = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          have h1 : k.val ≠ m.val := fun h ↦ hm.1 (Fin.ext h.symm)
          have h2 : k.val ≠ m.val + 1 := fun h ↦ hm.2 (Fin.ext (by simp [kPrev]; omega))
          rw [lowerTriDiff_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
        have hk_ne_prev : k ≠ kPrev := fun h ↦ by
          have := congrArg Fin.val h; simp [kPrev] at this; omega
        rw [hcompl, add_zero, Finset.sum_pair hk_ne_prev]
      rw [hsum]
      have hk_ne_prev : k.val ≠ kPrev.val := by simp [kPrev]; omega
      have hkk : lowerTriDiff n k k = 1 := by rw [lowerTriDiff_apply, ite_eq_left rfl]
      have hkkp : lowerTriDiff n k kPrev = -1 := by
        rw [lowerTriDiff_apply, ite_eq_right hk_ne_prev, ite_eq_left hkPrev_succ]
      rw [hkk, hkkp, lowerTriOnes_apply, lowerTriOnes_apply]
      by_cases hlk : l.val ≤ k.val
      · have hlkPrev : l.val ≤ kPrev.val := by
          have hneq : l.val ≠ k.val := fun h ↦ hkl (Fin.ext h.symm)
          simp [kPrev]; omega
        rw [ite_eq_left hlk, ite_eq_left hlkPrev]
        norm_num
      · have hlkPrev : ¬(l.val ≤ kPrev.val) := by simp [kPrev]; omega
        rw [ite_eq_right hlk, ite_eq_right hlkPrev]
        norm_num

/-- `lowerTriOnes n` is invertible for every `n : ℕ`. -/
theorem isUnit_lowerTriOnes (n : ℕ) : IsUnit (lowerTriOnes n) := by
  have hdet : (lowerTriDiff n).det * (lowerTriOnes n).det = 1 := by
    rw [← Matrix.det_mul, lowerTriDiff_mul_lowerTriOnes, Matrix.det_one]
  have hne : (lowerTriOnes n).det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hne.isUnit

/-- Partial sum identity `(lowerTriOnes nv *ᵥ x) k = ∑ i with i ≤ k, x i`. -/
theorem lowerTriOnes_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    (lowerTriOnes n *ᵥ x) k = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k.val), x i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lowerTriOnes_apply]
  split_ifs <;> simp

/-- Exact formula for `(lowerTriOnes nv * matrixM M r) *ᵥ x`: row `k` equals
`-(sgFlux M x k.succ + shiftFlux r x k.succ)`. -/
theorem lowerTriOnes_mul_matrixM_mulVec [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv)
    (x : Fin nv → ℝ) (k : Fin nv) :
    ((lowerTriOnes nv * matrixM M r) *ᵥ x) k = -(sgFlux M x k.succ + shiftFlux r x k.succ) := by
  rw [← Matrix.mulVec_mulVec, lowerTriOnes_mulVec_apply]
  let f : Fin (nv + 1) → ℝ := fun m ↦ sgFlux M x m + shiftFlux r x m
  have hf0 : f 0 = 0 := by simp [f]
  have hrow (i : Fin nv) : (matrixM M r *ᵥ x) i = f i.castSucc - f i.succ :=
    matrixM_mulVec_apply M r x i
  have htelesc : ∀ m ≤ nv, ∀ hm : m < nv,
      ∑ i ∈ Finset.univ.filter (fun i : Fin nv ↦ i.val ≤ m), (matrixM M r *ᵥ x) i =
        -f ⟨m + 1, by omega⟩ := by
    intro m _ hm
    induction m with
    | zero =>
      have hfilt : Finset.univ.filter (fun i : Fin nv ↦ i.val ≤ 0) = {⟨0, hm⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton, hrow ⟨0, hm⟩]
      have hcz : (⟨0, hm⟩ : Fin nv).castSucc = 0 := Fin.ext rfl
      have hcs : (⟨0, hm⟩ : Fin nv).succ = ⟨1, by omega⟩ := Fin.ext rfl
      rw [hcz, hcs, hf0, zero_sub]
    | succ m ih =>
      have hm0 : m < nv := by omega
      have hpart : Finset.univ.filter (fun i : Fin nv ↦ i.val ≤ m + 1) =
          insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun i : Fin nv ↦ i.val ≤ m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨m + 1, hm⟩ : Fin nv) ∉
          Finset.univ.filter (fun i : Fin nv ↦ i.val ≤ m) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hpart, Finset.sum_insert hnot, ih (by omega) hm0, hrow ⟨m + 1, hm⟩]
      have hcz : (⟨m + 1, hm⟩ : Fin nv).castSucc = ⟨m + 1, by omega⟩ := Fin.ext rfl
      have hcs : (⟨m + 1, hm⟩ : Fin nv).succ = ⟨m + 2, by omega⟩ := Fin.ext rfl
      rw [hcz, hcs]
      ring
  have heq := htelesc k.val k.isLt.le k.isLt
  have hsucc_eq : (⟨k.val + 1, by omega⟩ : Fin (nv + 1)) = k.succ := Fin.ext rfl
  rw [hsucc_eq] at heq
  exact heq

/-- Backwards recursion helper computing the normalized kernel coordinate at distance `d` below
`nv - 1`. -/
def kernelVecRec [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) : ℕ → ℝ
  | 0 => 1
  | d + 1 =>
    if _ : d + 1 ≤ nv - 1 then
      let k : ℕ := nv - 1 - (d + 1)
      let ik : Fin nv := ⟨k, by omega⟩
      let ik1 : Fin nv := ⟨k + 1, by omega⟩
      (M ik / M ik1) * kernelVecRec M r d +
        (if r.val ≤ k then M ik / harmonicMean (M ik) (M ik1) else 0)
    else 1

/-- Constructive strictly positive right nullvector `q` of `matrixM M r` normalized by
`q (nv - 1) = 1`. -/
def kernelVec [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) (i : Fin nv) : ℝ :=
  kernelVecRec M r (nv - 1 - i.val)

/-- Definitional unfolding of `kernelVec`. -/
theorem kernelVec_def [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) (i : Fin nv) :
    kernelVec M r i = kernelVecRec M r (nv - 1 - i.val) := rfl

/-- Normalization `kernelVec M r (lastActiveIdx nv) = 1`. -/
@[simp, grind =]
theorem kernelVec_last [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) :
    kernelVec M r (lastActiveIdx nv) = 1 := by
  rw [kernelVec_def, val_lastActiveIdx, Nat.sub_self, kernelVecRec]

/-- Two-term backward recurrence satisfied by `kernelVec` for `k + 1 < nv`. -/
theorem kernelVec_succ [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) {k : ℕ} (hk : k + 1 < nv) :
    kernelVec M r ⟨k, by omega⟩ =
      (M ⟨k, by omega⟩ / M ⟨k + 1, hk⟩) * kernelVec M r ⟨k + 1, hk⟩ +
        (if r.val ≤ k then M ⟨k, by omega⟩ / harmonicMean (M ⟨k, by omega⟩) (M ⟨k + 1, hk⟩)
          else 0) := by
  rw [kernelVec_def, kernelVec_def]
  have hdist : nv - 1 - k = (nv - 1 - (k + 1)) + 1 := by omega
  have hle : nv - 1 - (k + 1) + 1 ≤ nv - 1 := by omega
  have hkeq : nv - 1 - (nv - 1 - (k + 1) + 1) = k := by omega
  rw [hdist, kernelVecRec, dite_eq_left hle]
  simp only [hkeq]

private lemma kernelVecRec_pos [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv) :
    ∀ d : ℕ, 0 < kernelVecRec M r d
  | 0 => by rw [kernelVecRec]; exact zero_lt_one
  | d + 1 => by
    rw [kernelVecRec]
    split_ifs with hd
    · have hih := kernelVecRec_pos hM r d
      have h1 : 0 < (M ⟨nv - 1 - (d + 1), by omega⟩ /
          M ⟨nv - 1 - (d + 1) + 1, by omega⟩) * kernelVecRec M r d :=
        mul_pos (div_pos (hM _) (hM _)) hih
      have h2 : 0 ≤ if r.val ≤ nv - 1 - (d + 1) then
          M ⟨nv - 1 - (d + 1), by omega⟩ /
            harmonicMean (M ⟨nv - 1 - (d + 1), by omega⟩) (M ⟨nv - 1 - (d + 1) + 1, by omega⟩)
        else 0 := by
        split_ifs
        · exact (div_pos (hM _) (harmonicMean_pos (hM _) (hM _))).le
        · exact le_rfl
      linarith
    · exact zero_lt_one

/-- Strict positivity of every entry of `kernelVec M r` when `∀ i, 0 < M i`. -/
theorem kernelVec_pos [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r i : Fin nv) :
    0 < kernelVec M r i := by
  rw [kernelVec_def]
  exact kernelVecRec_pos hM r (nv - 1 - i.val)

/-- `kernelVec M r` lies in the right kernel of `matrixM M r` whenever `∀ i, 0 < M i`. -/
theorem matrixM_mulVec_kernelVec [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv) :
    matrixM M r *ᵥ kernelVec M r = 0 := by
  have hmul : (lowerTriOnes nv * matrixM M r) *ᵥ kernelVec M r = 0 := by
    ext k
    rw [lowerTriOnes_mul_matrixM_mulVec, Pi.zero_apply, neg_eq_zero]
    by_cases hkl : k.val + 1 = nv
    · have hsucc : k.succ = Fin.last nv := Fin.ext (by simp [hkl])
      rw [hsucc, sgFlux_last, shiftFlux_last, add_zero]
    · have hk : k.val + 1 < nv := by omega
      let m : ℕ := k.val + 1
      have hsucc : k.succ = ⟨m, by omega⟩ := Fin.ext rfl
      have hm0 : 0 < m := Nat.succ_pos k.val
      have hmnv : m < nv := hk
      have hfin0 : (⟨m - 1, by omega⟩ : Fin nv) = k := Fin.ext (by simp [m])
      have hfin1 : (⟨m, hmnv⟩ : Fin nv) = ⟨k.val + 1, hk⟩ := Fin.ext rfl
      rw [hsucc, sgFlux_interior M (kernelVec M r) hm0 hmnv, shiftFlux_def, hfin0, hfin1]
      have hmval : (⟨m, by omega⟩ : Fin (nv + 1)).val = k.val + 1 := rfl
      rw [hmval]
      have hrec := kernelVec_succ M r hk
      have hk_eq : (⟨k.val, by omega⟩ : Fin nv) = k := Fin.ext rfl
      rw [hk_eq] at hrec
      rw [hrec]
      have hM0 : M k ≠ 0 := (hM k).ne'
      have hM1 : M ⟨k.val + 1, hk⟩ ≠ 0 := (hM ⟨k.val + 1, hk⟩).ne'
      have hhm0 : harmonicMean (M k) (M ⟨k.val + 1, hk⟩) ≠ 0 :=
        (harmonicMean_pos (hM k) (hM ⟨k.val + 1, hk⟩)).ne'
      by_cases hrk : r.val ≤ k.val
      · have hcond : r.val + 1 ≤ k.val + 1 ∧ k.val + 1 < nv := ⟨by omega, hk⟩
        rw [ite_eq_left hrk, ite_eq_left hcond, kernelVec_last]
        field_simp [hM0, hM1, hhm0]
        ring
      · have hcond : ¬(r.val + 1 ≤ k.val + 1 ∧ k.val + 1 < nv) := by omega
        rw [ite_eq_right hrk, ite_eq_right hcond, add_zero]
        field_simp [hM0, hM1]
        ring
  calc matrixM M r *ᵥ kernelVec M r
      = (lowerTriDiff nv * lowerTriOnes nv) *ᵥ (matrixM M r *ᵥ kernelVec M r) := by
          rw [lowerTriDiff_mul_lowerTriOnes, Matrix.one_mulVec]
    _ = lowerTriDiff nv *ᵥ ((lowerTriOnes nv * matrixM M r) *ᵥ kernelVec M r) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hmul, Matrix.mulVec_zero]

/-- Any vector `x` in the kernel of `matrixM M r` is a scalar multiple
`x (nv - 1) • kernelVec M r`. -/
theorem eq_smul_kernelVec_of_matrixM_mulVec_eq_zero [NeZero nv] {M : Fin nv → ℝ}
    (hM : ∀ i, 0 < M i) (r : Fin nv) {x : Fin nv → ℝ} (hx : matrixM M r *ᵥ x = 0) :
    x = x (lastActiveIdx nv) • kernelVec M r := by
  have hlower : ∀ k : Fin nv, sgFlux M x k.succ + shiftFlux r x k.succ = 0 := fun k ↦ by
    have hrow := congrFun (congrArg (lowerTriOnes nv *ᵥ ·) hx) k
    rw [Matrix.mulVec_mulVec, lowerTriOnes_mul_matrixM_mulVec, Matrix.mulVec_zero,
      Pi.zero_apply, neg_eq_zero] at hrow
    exact hrow
  have hrev : ∀ d : ℕ, d ≤ nv - 1 → ∀ i : Fin nv, i.val = nv - 1 - d →
      x i = x (lastActiveIdx nv) * kernelVec M r i := by
    intro d
    induction d with
    | zero =>
      intro _ i hi
      have hilast : i = lastActiveIdx nv := Fin.ext (by simp [val_lastActiveIdx]; omega)
      subst hilast
      rw [kernelVec_last, mul_one]
    | succ d ih =>
      intro hd i hi
      have hk : i.val + 1 < nv := by omega
      let m : ℕ := i.val + 1
      have hsucc_eq : i.succ = ⟨m, by omega⟩ := Fin.ext rfl
      have hloc := hlower i
      have hm0 : 0 < m := Nat.succ_pos i.val
      have hmnv : m < nv := hk
      have hfin0 : (⟨m - 1, by omega⟩ : Fin nv) = i := Fin.ext (by simp [m])
      have hfin1 : (⟨m, hmnv⟩ : Fin nv) = ⟨i.val + 1, hk⟩ := Fin.ext rfl
      rw [hsucc_eq, sgFlux_interior M x hm0 hmnv, shiftFlux_def, hfin0, hfin1] at hloc
      have hval_succ : (⟨m, by omega⟩ : Fin (nv + 1)).val = i.val + 1 := rfl
      rw [hval_succ] at hloc
      have hk1 : (⟨i.val + 1, hk⟩ : Fin nv).val = nv - 1 - d := by simp; omega
      have hih := ih (by omega) ⟨i.val + 1, hk⟩ hk1
      have hrec := kernelVec_succ M r hk
      have hieq : (⟨i.val, by omega⟩ : Fin nv) = i := Fin.ext rfl
      rw [hieq] at hrec
      rw [hrec]
      have hM0 : M i ≠ 0 := (hM i).ne'
      have hM1 : M ⟨i.val + 1, hk⟩ ≠ 0 := (hM ⟨i.val + 1, hk⟩).ne'
      have hhm0 : harmonicMean (M i) (M ⟨i.val + 1, hk⟩) ≠ 0 :=
        (harmonicMean_pos (hM i) (hM ⟨i.val + 1, hk⟩)).ne'
      by_cases hri : r.val ≤ i.val
      · have hcond : r.val + 1 ≤ i.val + 1 ∧ i.val + 1 < nv := ⟨by omega, hk⟩
        rw [ite_eq_left hcond] at hloc
        rw [ite_eq_left hri]
        have hx_i : x i = M i * (x ⟨i.val + 1, hk⟩ / M ⟨i.val + 1, hk⟩ +
            x (lastActiveIdx nv) / harmonicMean (M i) (M ⟨i.val + 1, hk⟩)) := by
          field_simp [hM0, hM1, hhm0] at hloc ⊢
          linarith
        rw [hx_i, hih]
        field_simp [hM0, hM1, hhm0]
      · have hcond : ¬(r.val + 1 ≤ i.val + 1 ∧ i.val + 1 < nv) := by omega
        rw [ite_eq_right hcond, add_zero] at hloc
        rw [ite_eq_right hri, add_zero]
        have hx_i : x i = (M i / M ⟨i.val + 1, hk⟩) * x ⟨i.val + 1, hk⟩ := by
          rcases mul_eq_zero.mp hloc with hzero | hdiff
          · exact absurd hzero hhm0
          · field_simp [hM0, hM1] at hdiff ⊢
            linarith
        rw [hx_i, hih]
        ring
  ext i
  exact hrev (nv - 1 - i.val) (Nat.sub_le _ _) i (by omega)

/-- Exact kernel characterization: `matrixM M r *ᵥ x = 0 ↔ ∃ c, x = c • kernelVec M r`. -/
theorem matrixM_mulVec_eq_zero_iff [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) (x : Fin nv → ℝ) :
    matrixM M r *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • kernelVec M r := by
  constructor
  · intro hx
    exact ⟨x (lastActiveIdx nv), eq_smul_kernelVec_of_matrixM_mulVec_eq_zero hM r hx⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, matrixM_mulVec_kernelVec hM r, smul_zero]

/-- **Positive one-dimensional right kernel**: for any strictly positive node weight vector `M`,
`matrixM M r` admits a strictly positive right eigenvector `q` for eigenvalue `0` which is unique
up to a positive scalar multiple. -/
theorem exists_pos_matrixM_mulVec_eq_zero [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) :
    ∃ q : Fin nv → ℝ, (∀ i, 0 < q i) ∧ matrixM M r *ᵥ q = 0 ∧
      ∀ q' : Fin nv → ℝ, (∀ i, 0 < q' i) → matrixM M r *ᵥ q' = 0 →
        ∃ c : ℝ, 0 < c ∧ q' = c • q := by
  refine ⟨kernelVec M r, kernelVec_pos hM r, matrixM_mulVec_kernelVec hM r, fun q' hq' hmq' ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (matrixM_mulVec_eq_zero_iff hM r q').mp hmq'
  refine ⟨c, ?_, rfl⟩
  have hpos := hq' (lastActiveIdx nv)
  rw [Pi.smul_apply, smul_eq_mul, kernelVec_last, mul_one] at hpos
  exact hpos

/-- For any grid `g`, coefficients `c`, reset index `r`, and real scalar `nbar`,
`schemeMatrixM g c r nbar j` admits a strictly positive right nullvector unique up to a positive
scalar multiple. -/
theorem exists_pos_schemeMatrixM_mulVec_eq_zero [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (r : Fin nv) (nbar : ℝ) (j : Fin (nw + 1)) :
    ∃ q : Fin nv → ℝ, (∀ i, 0 < q i) ∧ schemeMatrixM g c r nbar j *ᵥ q = 0 ∧
      ∀ q' : Fin nv → ℝ, (∀ i, 0 < q' i) → schemeMatrixM g c r nbar j *ᵥ q' = 0 →
        ∃ α : ℝ, 0 < α ∧ q' = α • q :=
  exists_pos_matrixM_mulVec_eq_zero (sgNodeWeights_pos g c nbar j) r

end Kernel

/-! ### 4. Block Irreducibility, M-Matrix Classification, and Rank via `PaperLib.MMatrix` -/

section MMatrixProperties

variable {nv : ℕ}

/-- `matrixM M r` is block-irreducible whenever `∀ i, 0 < M i`: every proper nonempty subset
`s ⊂ Fin nv` crosses either an upward or downward tridiagonal edge `(i, i+1)` / `(i+1, i)` where
`tridiagSG` is strictly negative and `fluxShiftMatrix` is nonpositive. -/
theorem matrixM_isBlockIrreducible [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) : (matrixM M r).IsBlockIrreducible := by
  classical
  refine ⟨⟨0⟩, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
  have hstep : ∃ k : ℕ, ∃ hk : k + 1 < nv,
      ((⟨k, by omega⟩ : Fin nv) ∈ s ↔ (⟨k + 1, hk⟩ : Fin nv) ∉ s) := by
    by_contra hnone
    push Not at hnone
    have hconst : ∀ k : ℕ, ∀ hk : k < nv, ((⟨k, hk⟩ : Fin nv) ∈ s ↔ (0 : Fin nv) ∈ s) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hloc := hnone k hk
        have hprev := ih (by omega)
        tauto
    by_cases h0 : (0 : Fin nv) ∈ s
    · apply hs_ne
      ext i
      simp only [Finset.mem_univ, iff_true]
      exact (hconst i.val i.isLt).mpr h0
    · obtain ⟨i, hi⟩ := hs
      exact h0 ((hconst i.val i.isLt).mp hi)
  obtain ⟨k, hk, hdiff⟩ := hstep
  let i0 : Fin nv := ⟨k, by omega⟩
  let i1 : Fin nv := ⟨k + 1, hk⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hshift_nonpos : ∀ a b : Fin nv, a ≠ b → fluxShiftMatrix r a b ≤ 0 :=
    fun a b hab ↦ (fluxShiftMatrix_isZMatrix r).offDiag_nonpos hab
  by_cases hi0 : i0 ∈ s
  · have hi1 : i1 ∉ s := hdiff.mp hi0
    have htridiag_neg : tridiagSG M i1 i0 < 0 := by
      rw [tridiagSG_apply_pred M (show i1.val = i0.val + 1 by simp [i0, i1]), neg_div,
        neg_lt_zero]
      exact div_pos (harmonicMean_pos (hM i0) (hM i1)) (hM i0)
    have hM_neg : matrixM M r i1 i0 < 0 := by
      rw [matrixM_def, Matrix.add_apply]
      linarith [hshift_nonpos i1 i0 hne.symm]
    exact hM_neg.ne (hzero i1 hi1 i0 hi0)
  · have hi1 : i1 ∈ s := by
      by_contra hnot
      exact hi0 (hdiff.mpr hnot)
    have htridiag_neg : tridiagSG M i0 i1 < 0 := by
      rw [tridiagSG_apply_succ M (show i1.val = i0.val + 1 by simp [i0, i1]), neg_div,
        neg_lt_zero]
      exact div_pos (harmonicMean_pos (hM i0) (hM i1)) (hM i1)
    have hM_neg : matrixM M r i0 i1 < 0 := by
      rw [matrixM_def, Matrix.add_apply]
      linarith [hshift_nonpos i0 i1 hne]
    exact hM_neg.ne (hzero i0 hi0 i1 hi1)

/-- `matrixM M r` is an almost non-singular M-matrix with zero determinant when `∀ i, 0 < M i`. -/
theorem matrixM_isAlmostNonsingularMMatrix [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) : (matrixM M r).IsAlmostNonsingularMMatrix := by
  have hZ : (matrixM M r).IsZMatrix := matrixM_isZMatrix (fun i ↦ (hM i).le) r
  exact ((hZ.isAlmostNonsingularMMatrix_and_det_eq_zero_iff).mpr
    ⟨matrixM_isBlockIrreducible hM r, kernelVec M r, kernelVec_pos hM r,
      matrixM_mulVec_kernelVec hM r⟩).1

/-- `matrixM M r` is a singular M-matrix when `∀ i, 0 < M i`. -/
theorem matrixM_isSingularMMatrix [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) : (matrixM M r).IsSingularMMatrix :=
  (matrixM_isZMatrix (fun i ↦ (hM i).le) r).isSingularMMatrix_of_exists_pos_mulVec_eq_zero
    ⟨kernelVec M r, kernelVec_pos hM r, matrixM_mulVec_kernelVec hM r⟩

/-- The kernel of `(matrixM M r).mulVecLin` has dimension `1` when `∀ i, 0 < M i`. -/
theorem finrank_ker_matrixM [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv) :
    Module.finrank ℝ (LinearMap.ker (matrixM M r).mulVecLin) = 1 :=
  (matrixM_isZMatrix (fun i ↦ (hM i).le) r)
    |>.finrank_ker_mulVecLin_of_isBlockIrreducible_of_mulVec_eq_zero
      (matrixM_isBlockIrreducible hM r) (kernelVec_pos hM r) (matrixM_mulVec_kernelVec hM r)

/-- The matrix rank of `matrixM M r` is `nv - 1` when `∀ i, 0 < M i`. -/
theorem rank_matrixM [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv) :
    (matrixM M r).rank = nv - 1 := by
  simpa [Fintype.card_fin] using
    (matrixM_isZMatrix (fun i ↦ (hM i).le) r)
      |>.rank_of_isBlockIrreducible_of_mulVec_eq_zero
        (matrixM_isBlockIrreducible hM r) (kernelVec_pos hM r) (matrixM_mulVec_kernelVec hM r)

end MMatrixProperties

/-! ### 5. Formalized Counterexamples for Literal-Stencil Discrepancies -/

section ErrataCounterexamples

variable {nv : ℕ}

/-- Exclusive piecewise matrix in which the tridiagonal branches `i.val = j.val + 1`,
`j.val = i.val + 1`, and `i = j` precede the flux-shift branch `(i = r, j = nv - 1) ↦ -1`.
When `r = nv - 2` or `r = nv - 1`, the `-1` branch is overwritten. -/
def paperMatrixMLiteral [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) :
    Matrix (Fin nv) (Fin nv) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val + 1 then
      -harmonicMean (M j) (M i) / M j
    else if j.val = i.val + 1 then
      -harmonicMean (M i) (M j) / M j
    else if hmid : i = j ∧ i.val ≠ 0 ∧ i.val + 1 < nv then
      (harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) +
        harmonicMean (M i) (M ⟨i.val + 1, hmid.2.2⟩)) / M i
    else if i = j ∧ i = lastActiveIdx nv then
      (if hlo : 0 < i.val then
        harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) / M i else 0) + 1
    else if i = j ∧ i.val = 0 then
      (if hhi : 1 < nv then
        harmonicMean (M i) (M ⟨1, hhi⟩) / M i else 0)
    else if i = r ∧ j = lastActiveIdx nv then
      -1
    else 0

/-- Definitional unfolding of `paperMatrixMLiteral`. -/
theorem paperMatrixMLiteral_def [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) :
    paperMatrixMLiteral M r =
      Matrix.of fun i j ↦
        if i.val = j.val + 1 then
          -harmonicMean (M j) (M i) / M j
        else if j.val = i.val + 1 then
          -harmonicMean (M i) (M j) / M j
        else if hmid : i = j ∧ i.val ≠ 0 ∧ i.val + 1 < nv then
          (harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) +
            harmonicMean (M i) (M ⟨i.val + 1, hmid.2.2⟩)) / M i
        else if i = j ∧ i = lastActiveIdx nv then
          (if hlo : 0 < i.val then
            harmonicMean (M ⟨i.val - 1, by omega⟩) (M i) / M i else 0) + 1
        else if i = j ∧ i.val = 0 then
          (if hhi : 1 < nv then
            harmonicMean (M i) (M ⟨1, hhi⟩) / M i else 0)
        else if i = r ∧ j = lastActiveIdx nv then
          -1
        else 0 := rfl

/-- Lower bidiagonal matrix with `1` on the main diagonal (`k = l`) and first subdiagonal
(`k = l + 1`) and `0` elsewhere. -/
def paperBidiagL (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ if k.val = l.val ∨ k.val = l.val + 1 then 1 else 0

/-- Definitional unfolding of `paperBidiagL`. -/
theorem paperBidiagL_def (n : ℕ) :
    paperBidiagL n = Matrix.of fun k l ↦ if k.val = l.val ∨ k.val = l.val + 1 then 1 else 0 := rfl

private lemma erratum_sum_rows_collision_eq {g : Grid 3 2} {c : NnlifCoeffs}
    (r : Fin 3) (hr : r = ⟨1, by decide⟩ ∨ r = ⟨2, by decide⟩) (q : Fin 3 → ℝ)
    (hq : paperMatrixMLiteral (sgNodeWeights g c 0 0) r *ᵥ q = 0) :
    q = 0 := by
  let M := sgNodeWeights g c 0 0
  have hM : ∀ i, 0 < M i := sgNodeWeights_pos g c 0 0
  have hr0 : (0 : Fin 3) ≠ r := by
    rcases hr with hr | hr <;> intro h <;> rw [hr] at h <;> simp at h
  have hrow0 := congrFun hq 0
  have hrow1 := congrFun hq 1
  have hrow2 := congrFun hq 2
  have h00 : paperMatrixMLiteral M r 0 0 = harmonicMean (M 0) (M 1) / M 0 := by
    simp [paperMatrixMLiteral_def, lastActiveIdx_def]
  have h01 : paperMatrixMLiteral M r 0 1 = -harmonicMean (M 0) (M 1) / M 1 := by
    simp [paperMatrixMLiteral_def]
  have h02 : paperMatrixMLiteral M r 0 2 = 0 := by
    simp [paperMatrixMLiteral_def, lastActiveIdx_def, hr0]
  have h10 : paperMatrixMLiteral M r 1 0 = -harmonicMean (M 0) (M 1) / M 0 := by
    simp [paperMatrixMLiteral_def]
  have h11 : paperMatrixMLiteral M r 1 1 =
      (harmonicMean (M 0) (M 1) + harmonicMean (M 1) (M 2)) / M 1 := by
    simp [paperMatrixMLiteral_def]
  have h12 : paperMatrixMLiteral M r 1 2 = -harmonicMean (M 1) (M 2) / M 2 := by
    simp [paperMatrixMLiteral_def]
  have h20 : paperMatrixMLiteral M r 2 0 = 0 := by
    simp [paperMatrixMLiteral_def, lastActiveIdx_def]
  have h21 : paperMatrixMLiteral M r 2 1 = -harmonicMean (M 1) (M 2) / M 1 := by
    simp [paperMatrixMLiteral_def]
  have h22 : paperMatrixMLiteral M r 2 2 = harmonicMean (M 1) (M 2) / M 2 + 1 := by
    simp [paperMatrixMLiteral_def, lastActiveIdx_def]
  have hsum : (paperMatrixMLiteral M r *ᵥ q) 0 + (paperMatrixMLiteral M r *ᵥ q) 1 +
      (paperMatrixMLiteral M r *ᵥ q) 2 = q 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  have hq2 : q 2 = 0 := by
    have hz : (paperMatrixMLiteral M r *ᵥ q) 0 = 0 := hrow0
    have ho : (paperMatrixMLiteral M r *ᵥ q) 1 = 0 := hrow1
    have ht : (paperMatrixMLiteral M r *ᵥ q) 2 = 0 := hrow2
    linarith [hsum, hz, ho, ht]
  have hrow2' : paperMatrixMLiteral M r 2 0 * q 0 + paperMatrixMLiteral M r 2 1 * q 1 +
      paperMatrixMLiteral M r 2 2 * q 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrow2
  rw [h20, h21, hq2, mul_zero, zero_mul, zero_add, add_zero] at hrow2'
  have hneg21 : -harmonicMean (M 1) (M 2) / M 1 ≠ 0 := by
    rw [neg_div, neg_ne_zero]
    exact (div_pos (harmonicMean_pos (hM 1) (hM 2)) (hM 1)).ne'
  have hq1 : q 1 = 0 := (mul_eq_zero.mp hrow2').resolve_left hneg21
  have hrow1' : paperMatrixMLiteral M r 1 0 * q 0 + paperMatrixMLiteral M r 1 1 * q 1 +
      paperMatrixMLiteral M r 1 2 * q 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrow1
  rw [h10, hq1, hq2, mul_zero, mul_zero, add_zero, add_zero] at hrow1'
  have hneg10 : -harmonicMean (M 0) (M 1) / M 0 ≠ 0 := by
    rw [neg_div, neg_ne_zero]
    exact (div_pos (harmonicMean_pos (hM 0) (hM 1)) (hM 0)).ne'
  have hq0 : q 0 = 0 := (mul_eq_zero.mp hrow1').resolve_left hneg10
  ext i
  fin_cases i
  · exact hq0
  · exact hq1
  · exact hq2

/-- On a uniform grid (`nv = 3, nw = 2, vMin = -2, vF = 4`, so `V_R = v_1 = 0` strictly satisfies
$V_{\min} < V_R < V_F$), the exclusive piecewise matrix `paperMatrixMLiteral` for
`sgNodeWeights g c 0 0` at `r = 1 = nv - 2` overwrites the `-1` flux-shift entry with the
superdiagonal and has trivial right kernel. -/
theorem erratum_matrixM_collision_refutes_kernel :
    let g : Grid 3 2 := ⟨-2, 4, -1, 1, 1 / 100⟩
    let c : NnlifCoeffs := ⟨1, 1 / 5, fun _ ↦ 0, fun _ ↦ 1, fun x ↦ x⟩
    let r : Fin 3 := ⟨1, by decide⟩
    g.vMin < g.vPoint r.castSucc ∧ g.vPoint r.castSucc < g.vF ∧
      (∀ q : Fin 3 → ℝ, paperMatrixMLiteral (sgNodeWeights g c 0 0) r *ᵥ q = 0 → q = 0) := by
  dsimp only
  refine ⟨?_, ?_, fun q hq ↦ erratum_sum_rows_collision_eq ⟨1, by decide⟩ (Or.inl rfl) q hq⟩
  · simp [Grid.vPoint_def, Grid.dv_def]; norm_num
  · simp [Grid.vPoint_def, Grid.dv_def]; norm_num

/-- On the uniform grid `g : Grid 3 2` with `r = 2 = nv - 1` (`V_R = v_2 = 2 < 4 = V_F`), the
reset position `(r, nv - 1)` in `paperMatrixMLiteral` collides with the last diagonal entry and
makes the right kernel trivial. -/
theorem erratum_matrixM_last_collision_refutes_kernel :
    let g : Grid 3 2 := ⟨-2, 4, -1, 1, 1 / 100⟩
    let c : NnlifCoeffs := ⟨1, 1 / 5, fun _ ↦ 0, fun _ ↦ 1, fun x ↦ x⟩
    let r : Fin 3 := ⟨2, by decide⟩
    g.vMin < g.vPoint r.castSucc ∧ g.vPoint r.castSucc < g.vF ∧
      (∀ q : Fin 3 → ℝ, paperMatrixMLiteral (sgNodeWeights g c 0 0) r *ᵥ q = 0 → q = 0) := by
  dsimp only
  refine ⟨?_, ?_, fun q hq ↦ erratum_sum_rows_collision_eq ⟨2, by decide⟩ (Or.inr rfl) q hq⟩
  · simp [Grid.vPoint_def, Grid.dv_def]; norm_num
  · simp [Grid.vPoint_def, Grid.dv_def]; norm_num

/-- Left-multiplying `matrixM M r` by the bidiagonal matrix `paperBidiagL` does not eliminate
lower-triangular entries for `nv ≥ 3`: entry `(2, 0)` of
`paperBidiagL 4 * matrixM (sgNodeWeights g c 0 0) r` equals `-harmonicMean (M 0) (M 1) / M 0 ≠ 0`
for `g : Grid 4 2`. -/
theorem erratum_bidiagL_nonvanishing_lower :
    let g : Grid 4 2 := ⟨-4, 4, -1, 1, 1 / 100⟩
    let c : NnlifCoeffs := ⟨1, 1 / 5, fun _ ↦ 0, fun _ ↦ 1, fun x ↦ x⟩
    let M := sgNodeWeights g c 0 0
    let r : Fin 4 := ⟨1, by decide⟩
    (paperBidiagL 4 * matrixM M r) ⟨2, by decide⟩ 0 = -harmonicMean (M 0) (M 1) / M 0 ∧
      (paperBidiagL 4 * matrixM M r) ⟨2, by decide⟩ 0 ≠ 0 := by
  dsimp only
  set M := sgNodeWeights ⟨-4, 4, -1, 1, 1 / 100⟩
    ⟨1, 1 / 5, fun _ ↦ 0, fun _ ↦ 1, fun x ↦ x⟩ 0 0
  set r : Fin 4 := ⟨1, by decide⟩
  have hM : ∀ i, 0 < M i := sgNodeWeights_pos _ _ 0 0
  have heq :
      (paperBidiagL 4 * matrixM M r) ⟨2, by decide⟩ 0 = -harmonicMean (M 0) (M 1) / M 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    have hl0 : paperBidiagL 4 ⟨2, by decide⟩ 0 = 0 := by simp [paperBidiagL_def]
    have hl1 : paperBidiagL 4 ⟨2, by decide⟩ 1 = 1 := by simp [paperBidiagL_def]
    have hl2 : paperBidiagL 4 ⟨2, by decide⟩ 2 = 1 := by simp [paperBidiagL_def]
    have hl3 : paperBidiagL 4 ⟨2, by decide⟩ 3 = 0 := by simp [paperBidiagL_def]
    have hm10 : matrixM M r 1 0 = -harmonicMean (M 0) (M 1) / M 0 := by
      rw [matrixM_def, Matrix.add_apply,
        tridiagSG_apply_pred M (by decide : (1 : Fin 4).val = 0 + 1), fluxShiftMatrix_apply]
      simp [lastActiveIdx_def]
    have hm20 : matrixM M r 2 0 = 0 := by
      rw [matrixM_def, Matrix.add_apply, tridiagSG_apply, fluxShiftMatrix_apply]
      simp [lastActiveIdx_def]
    rw [hl0, hl1, hl2, hl3, hm10, hm20]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, neg_div, neg_ne_zero]
  exact (div_pos (harmonicMean_pos (hM 0) (hM 1)) (hM 0)).ne'

/-- On `g : Grid 3 2` with `r = 1`, the $w$-index-shifted weight ratio
`sgWeight g c 0 0 0 / sgWeight g c 0 0 1` differs from the $v$-index-shifted recurrence factor
`sgWeight g c 0 0 0 / sgWeight g c 0 1 0` governing `kernelVec`. -/
theorem erratum_kernelVec_recurrence_index_swap :
    let g : Grid 3 2 := ⟨-2, 4, -1, 1, 1 / 100⟩
    let c : NnlifCoeffs := ⟨1, 1 / 5, fun _ ↦ 0, fun _ ↦ 1, fun x ↦ x⟩
    let r : Fin 3 := ⟨1, by decide⟩
    let q := kernelVec (sgNodeWeights g c 0 0) r
    (sgWeight g c 0 0 0 / sgWeight g c 0 0 1) * q 1 ≠ q 0 := by
  dsimp only
  set g : Grid 3 2 := ⟨-2, 4, -1, 1, 1 / 100⟩
  set c : NnlifCoeffs := ⟨1, 1 / 5, fun _ ↦ 0, fun _ ↦ 1, fun x ↦ x⟩
  set r : Fin 3 := ⟨1, by decide⟩
  set q := kernelVec (sgNodeWeights g c 0 0) r
  have hrec := kernelVec_succ (sgNodeWeights g c 0 0) r (k := 0) (by decide)
  have hrnot : ¬(r.val ≤ 0) := by simp [r]
  rw [ite_eq_right hrnot, add_zero] at hrec
  have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨0 + 1, by decide⟩ : Fin 3) = 1 := rfl
  have hc0 : (0 : Fin 3).castSucc = 0 := rfl
  have hc1 : (1 : Fin 3).castSucc = 1 := rfl
  have hq0 : q 0 = (sgWeight g c 0 0 0 / sgWeight g c 0 1 0) * q 1 := by
    simpa only [q, sgNodeWeights_def, h0, h1, hc0, hc1] using hrec
  rw [hq0]
  have hq1 : q 1 ≠ 0 := (kernelVec_pos (sgNodeWeights_pos g c 0 0) r 1).ne'
  have hM00 : sgWeight g c 0 0 0 ≠ 0 := (sgWeight_pos g c 0 0 0).ne'
  have hM01 : sgWeight g c 0 0 1 ≠ 0 := (sgWeight_pos g c 0 0 1).ne'
  have hM10 : sgWeight g c 0 1 0 ≠ 0 := (sgWeight_pos g c 0 1 0).ne'
  have hneq : sgWeight g c 0 0 1 ≠ sgWeight g c 0 1 0 := by
    rw [sgWeight_def, sgWeight_def]
    apply ne_of_lt
    rw [Real.exp_lt_exp]
    simp only [g, c, Grid.vPoint_def, Grid.dv_def]
    norm_num
  intro heq
  apply hneq
  have heq1 : sgWeight g c 0 0 0 / sgWeight g c 0 0 1 =
      sgWeight g c 0 0 0 / sgWeight g c 0 1 0 := mul_right_cancel₀ hq1 heq
  field_simp [hM00, hM01, hM10] at heq1
  exact heq1.symm

end ErrataCounterexamples

end Papers.arxiv_2109_04667
