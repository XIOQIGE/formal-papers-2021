module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc P. Truong, Erik Skau, Derek Desantis,
   Boian Alexandrov, "Boolean Matrix Factorization via Nonnegative Auxiliary Optimization",
   arXiv:2106.04708 (v1), https://arxiv.org/abs/2106.04708, DOI:
   https://doi.org/10.1109/ACCESS.2021.3107189. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04708.Defs

/-!
# BANMF Algorithm, Booleanization Grid Search, and Nonincreasing Convergence Property

This file formalizes Section 3.2 and Section 3.2.1 of Duc P. Truong, Erik Skau, Derek Desantis,
and Boian Alexandrov, *Boolean Matrix Factorization via Nonnegative Auxiliary Optimization*
(`arXiv:2106.04708v1`), verified under standard Lean axioms. It covers the BANMF multiplicative
updates and auxiliary matrix clamping projection, grid-search Booleanization, and the nonincreasing
property of the BANMF algorithm (including a complete proof of Lee–Seung NMF multiplicative update
monotonicity).

## Main declarations

- `Papers.arxiv_2106_04708.nmfUpdateW` and `Papers.arxiv_2106_04708.nmfUpdateH`: NMF
  multiplicative update operators for $W$ and $H$ (with strict denominator-positivity guards
  `nmfUpdateW_denom_pos`, `nmfUpdateH_denom_pos`).
- `Papers.arxiv_2106_04708.clampAuxiliaryEntry` and `Papers.arxiv_2106_04708.updateAuxiliaryY`:
  auxiliary matrix clamping projection onto $[1, k]$ over $\mathrm{support}(X)$.
- `Papers.arxiv_2106_04708.banmfInit`, `Papers.arxiv_2106_04708.banmfStep`, and
  `Papers.arxiv_2106_04708.banmfIter`: initialization $Y_0 = X$, one full cycle, and $t$-step
  iteration of the BANMF algorithm.
- `Papers.arxiv_2106_04708.naoObjective_nmfUpdateW_le`,
  `Papers.arxiv_2106_04708.naoObjective_nmfUpdateH_le`, and
  `Papers.arxiv_2106_04708.naoObjective_nmfUpdate_le`: Lee–Seung monotonicity showing
  $\|Y_{t-1} - W_t H_t\|_F \le \|Y_{t-1} - W_{t-1} H_{t-1}\|_F$.
- `Papers.arxiv_2106_04708.naoObjective_updateAuxiliaryY_le`: auxiliary projection decrease
  showing $\|Y_t - W_t H_t\|_F \le \|Y_{t-1} - W_t H_t\|_F$.
- `Papers.arxiv_2106_04708.naoObjective_banmfStep_le`,
  `Papers.arxiv_2106_04708.antitone_naoObjective_banmfIter`, and
  `Papers.arxiv_2106_04708.tendsto_naoObjective_banmfIter`: nonincreasing property of
  $\|Y - W H\|_F$ under BANMF updates and convergence of the objective sequence.
- `Papers.arxiv_2106_04708.linspaceGrid`, `Papers.arxiv_2106_04708.booleanizationGrid`, and
  `Papers.arxiv_2106_04708.IsGridBooleanizationOptimal`: grid-search Booleanization
  construction, Frobenius/$\ell_1$ Hamming optimality equivalence
  (`sq_bmfObjective_eq_sum_abs`, `isGridBooleanizationOptimal_iff_sum_abs`), and exact recovery.

## Source correspondence

- Algorithm 1 (`\label{alg:NMC}`, `main_text.tex:137-158`): `nmfUpdateW`, `nmfUpdateH`,
  `nmfUpdateW_denom_pos`, `nmfUpdateH_denom_pos`, `clampAuxiliaryEntry`, `updateAuxiliaryY`,
  `banmfInit`, `banmfStep`, `banmfIter`.
- Algorithm 2 (`\label{alg:booleanization}`, `main_text.tex:160-172`): `linspaceGrid`,
  `matrixMinEntry`, `matrixMaxEntry`, `booleanizationGrid`, `IsGridBooleanizationOptimal`,
  `exists_isGridBooleanizationOptimal`, `isExactBMFSolution_of_isGridBooleanizationOptimal`,
  `sq_bmfObjective_eq_sum_abs`, `isGridBooleanizationOptimal_iff_sum_abs`.
- Equation `\label{eqn:conv_mu}` (`main_text.tex:185-188`): `naoObjective_nmfUpdateW_le`,
  `naoObjective_nmfUpdateH_le`, `naoObjective_nmfUpdate_le`.
- Equation `\label{equn:conv_update}` (`main_text.tex:190-193`):
  `abs_updateAuxiliaryY_sub_mul_le`, `naoObjective_updateAuxiliaryY_le`.
- Theorem 3 (`\label{theorem:convegence of mc}`, `main_text.tex:178-195`):
  `naoObjective_banmfStep_le`, `antitone_naoObjective_banmfIter`,
  `tendsto_naoObjective_banmfIter`.
-/

public section

namespace Papers.arxiv_2106_04708

open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.Frobenius

variable {m n κ : Type*}

/-! ### Frobenius norm squared helpers -/

private theorem frobenius_norm_eq_sqrt_sum [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

private theorem frobenius_norm_le_iff_sum_sq_le [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    ‖A‖ ≤ ‖B‖ ↔ (∑ i : m, ∑ j : n, A i j ^ 2) ≤ ∑ i : m, ∑ j : n, B i j ^ 2 := by
  rw [frobenius_norm_eq_sqrt_sum, frobenius_norm_eq_sqrt_sum]
  exact Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-! ### NMF multiplicative updates and auxiliary clamping projection -/

/-- Entrywise NMF multiplicative update for the left factor $W$:
$W'_{ia} = W_{ia} \frac{(Y H^T)_{ia}}{(W H H^T)_{ia}}$. -/
noncomputable def nmfUpdateW [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Matrix m κ ℝ :=
  Matrix.of fun i a ↦ W i a * ((Y * Hᵀ) i a / (W * H * Hᵀ) i a)

theorem nmfUpdateW_def [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    nmfUpdateW Y W H = Matrix.of fun i a ↦ W i a * ((Y * Hᵀ) i a / (W * H * Hᵀ) i a) := by
  rfl

@[simp]
theorem nmfUpdateW_apply [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) (i : m) (a : κ) :
    nmfUpdateW Y W H i a = W i a * ((Y * Hᵀ) i a / (W * H * Hᵀ) i a) := by
  rfl

/-- Entrywise NMF multiplicative update for the right factor $H$:
$H'_{aj} = H_{aj} \frac{(W^T Y)_{aj}}{(W^T W H)_{aj}}$. -/
noncomputable def nmfUpdateH [Fintype m] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Matrix κ n ℝ :=
  Matrix.of fun a j ↦ H a j * ((Wᵀ * Y) a j / (Wᵀ * W * H) a j)

theorem nmfUpdateH_def [Fintype m] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    nmfUpdateH Y W H = Matrix.of fun a j ↦ H a j * ((Wᵀ * Y) a j / (Wᵀ * W * H) a j) := by
  rfl

@[simp]
theorem nmfUpdateH_apply [Fintype m] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) (a : κ) (j : n) :
    nmfUpdateH Y W H a j = H a j * ((Wᵀ * Y) a j / (Wᵀ * W * H) a j) := by
  rfl

/-- Transpose duality between `nmfUpdateW` and `nmfUpdateH`: updating $W$ for $(Y, W, H)$ is
transposed to updating $H$ for $(Y^T, H^T, W^T)$. -/
theorem transpose_nmfUpdateW [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    (nmfUpdateW Y W H)ᵀ = nmfUpdateH Yᵀ Hᵀ Wᵀ := by
  ext a i
  simp only [transpose_apply, nmfUpdateW_apply, nmfUpdateH_apply, transpose_transpose]
  have h1 : (H * Yᵀ) a i = (Y * Hᵀ) i a := by
    rw [← transpose_apply (Y * Hᵀ) a i, transpose_mul, transpose_transpose]
  have h2 : (H * Hᵀ * Wᵀ) a i = (W * H * Hᵀ) i a := by
    rw [← transpose_apply (W * H * Hᵀ) a i, transpose_mul, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  rw [h1, h2]

/-- The NMF multiplicative update for $H$ preserves entrywise nonnegativity. -/
theorem isEntrywiseNonneg_nmfUpdateH [Fintype m] [Fintype κ]
    {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hY : Y.IsEntrywiseNonneg) (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) :
    (nmfUpdateH Y W H).IsEntrywiseNonneg := by
  intro a j
  rw [nmfUpdateH_apply]
  have hnum : 0 ≤ (Wᵀ * Y) a j := (hW.transpose.mul hY) a j
  have hden : 0 ≤ (Wᵀ * W * H) a j := ((hW.transpose.mul hW).mul hH) a j
  exact mul_nonneg (hH a j) (div_nonneg hnum hden)

/-- The NMF multiplicative update for $W$ preserves entrywise nonnegativity. -/
theorem isEntrywiseNonneg_nmfUpdateW [Fintype n] [Fintype κ]
    {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hY : Y.IsEntrywiseNonneg) (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) :
    (nmfUpdateW Y W H).IsEntrywiseNonneg := by
  intro i a
  rw [← transpose_apply (nmfUpdateW Y W H) a i, transpose_nmfUpdateW]
  exact isEntrywiseNonneg_nmfUpdateH hY.transpose hH.transpose hW.transpose a i

/-- Division-denominator guard for `nmfUpdateH`: whenever `W` and `H` are entrywise nonnegative,
`H a j > 0`, and column `a` of `W` has a positive entry, the denominator `(Wᵀ * W * H) a j` is
strictly positive. -/
theorem nmfUpdateH_denom_pos [Fintype m] [Fintype κ]
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) {a : κ} {j : n}
    (hHaj : 0 < H a j) (hWa : ∃ i : m, 0 < W i a) :
    0 < (Wᵀ * W * H) a j := by
  obtain ⟨i₀, hWi₀⟩ := hWa
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hterm_nonneg : ∀ i : m, 0 ≤ Wᵀ a i * (W * H) i j :=
    fun i ↦ mul_nonneg (hW i a) ((hW.mul hH) i j)
  have hWH_ge : W i₀ a * H a j ≤ (W * H) i₀ j := by
    rw [Matrix.mul_apply]
    exact Finset.single_le_sum (fun c _ ↦ mul_nonneg (hW i₀ c) (hH c j)) (Finset.mem_univ a)
  have hpos : 0 < Wᵀ a i₀ * (W * H) i₀ j := by
    rw [transpose_apply]
    exact mul_pos hWi₀ (lt_of_lt_of_le (mul_pos hWi₀ hHaj) hWH_ge)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀))

/-- Division-denominator guard for `nmfUpdateW`: whenever `W` and `H` are entrywise nonnegative,
`W i a > 0`, and row `a` of `H` has a positive entry, the denominator `(W * H * Hᵀ) i a` is
strictly positive. -/
theorem nmfUpdateW_denom_pos [Fintype n] [Fintype κ]
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) {i : m} {a : κ}
    (hWia : 0 < W i a) (hHa : ∃ j : n, 0 < H a j) :
    0 < (W * H * Hᵀ) i a := by
  have hT : (W * H * Hᵀ) i a = (H * Hᵀ * Wᵀ) a i := by
    rw [← transpose_apply (W * H * Hᵀ) a i, transpose_mul, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  rw [hT, ← transpose_transpose H]
  exact nmfUpdateH_denom_pos hH.transpose hW.transpose hWia hHa

/-- Scalar clamping operator projecting $z \in \mathbb{R}$ onto the interval $[1, k]$, returning
`1` if $z < 1$, $z$ if $1 \le z \le k$, and $k$ if $z > k$. -/
noncomputable def clampAuxiliaryEntry (k z : ℝ) : ℝ :=
  if z < 1 then 1 else if z ≤ k then z else k

theorem clampAuxiliaryEntry_def (k z : ℝ) :
    clampAuxiliaryEntry k z = if z < 1 then 1 else if z ≤ k then z else k := by
  rfl

/-- Whenever $1 \le k$, `clampAuxiliaryEntry k z` lies in the interval $[1, k]$. -/
theorem one_le_and_le_clampAuxiliaryEntry {k : ℝ} (hk : 1 ≤ k) (z : ℝ) :
    1 ≤ clampAuxiliaryEntry k z ∧ clampAuxiliaryEntry k z ≤ k := by
  rw [clampAuxiliaryEntry_def]
  split_ifs with h1 h2
  · exact ⟨le_rfl, hk⟩
  · exact ⟨not_lt.mp h1, h2⟩
  · exact ⟨hk, le_rfl⟩

/-- `clampAuxiliaryEntry k z` minimizes $|y - z|$ over all $y \in [1, k]$. -/
private theorem abs_clampAuxiliaryEntry_sub_le {k y z : ℝ} (hy1 : 1 ≤ y) (hyk : y ≤ k) :
    |clampAuxiliaryEntry k z - z| ≤ |y - z| := by
  rw [clampAuxiliaryEntry_def]
  split_ifs with h1 h2
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp [sub_self, abs_nonneg]
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Auxiliary matrix update operator clamping $(W H)_{ij}$ onto $[1, |\kappa|]$ whenever
$X_{ij} = 1$ and leaving $Y_{ij}$ unchanged whenever $X_{ij} \ne 1$. -/
noncomputable def updateAuxiliaryY [Fintype κ]
    (X : Matrix m n ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦
    if X i j = 1 then clampAuxiliaryEntry (Fintype.card κ) ((W * H) i j) else Y i j

theorem updateAuxiliaryY_def [Fintype κ]
    (X : Matrix m n ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    updateAuxiliaryY X Y W H = Matrix.of fun i j ↦
      if X i j = 1 then clampAuxiliaryEntry (Fintype.card κ) ((W * H) i j) else Y i j := by
  rfl

theorem updateAuxiliaryY_apply [Fintype κ]
    (X : Matrix m n ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) (i : m) (j : n) :
    updateAuxiliaryY X Y W H i j =
      if X i j = 1 then clampAuxiliaryEntry (Fintype.card κ) ((W * H) i j) else Y i j := by
  rfl

/-- If $Y$ satisfies `IsAuxiliaryFeasible X (Fintype.card κ) Y`, then `updateAuxiliaryY X Y W H`
also satisfies `IsAuxiliaryFeasible X (Fintype.card κ) (updateAuxiliaryY X Y W H)`. -/
theorem isAuxiliaryFeasible_updateAuxiliaryY [Fintype κ]
    {X Y : Matrix m n ℝ} (W : Matrix m κ ℝ) (H : Matrix κ n ℝ)
    (hY : IsAuxiliaryFeasible X (Fintype.card κ) Y) :
    IsAuxiliaryFeasible X (Fintype.card κ) (updateAuxiliaryY X Y W H) := by
  rw [isAuxiliaryFeasible_def] at hY ⊢
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [updateAuxiliaryY_apply]
    simp only [hij, ↓reduceIte]
    have hk : (1 : ℝ) ≤ Fintype.card κ :=
      le_trans (hY.1 i j hij).1 (hY.1 i j hij).2
    exact one_le_and_le_clampAuxiliaryEntry hk ((W * H) i j)
  · intro i j hij
    have hne : X i j ≠ 1 := by linarith
    rw [updateAuxiliaryY_apply]
    simp only [hne, ↓reduceIte]
    exact hY.2 i j hij

/-- Any matrix $X$ satisfies `IsAuxiliaryFeasible X (Fintype.card κ) X` whenever the latent index
type $\kappa$ is nonempty ($|\kappa| \ge 1$). -/
theorem isAuxiliaryFeasible_self [Fintype κ] [Nonempty κ] (X : Matrix m n ℝ) :
    IsAuxiliaryFeasible X (Fintype.card κ) X := by
  rw [isAuxiliaryFeasible_def]
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [hij]
    have hpos : 1 ≤ Fintype.card κ := Fintype.card_pos
    exact ⟨le_rfl, by exact_mod_cast hpos⟩
  · intro i j hij
    exact hij

/-- BANMF initialization triple $(Y_0, W_0, H_0) = (X, W_0, H_0)$. -/
def banmfInit (X : Matrix m n ℝ) (W₀ : Matrix m κ ℝ) (H₀ : Matrix κ n ℝ) :
    Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ :=
  (X, W₀, H₀)

theorem banmfInit_def (X : Matrix m n ℝ) (W₀ : Matrix m κ ℝ) (H₀ : Matrix κ n ℝ) :
    banmfInit X W₀ H₀ = (X, W₀, H₀) := by
  rfl

/-- Starting from $Y_0 = X$ and entrywise nonnegative initial factors $(W_0, H_0)$ with nonempty
latent index $\kappa$, `banmfInit X W₀ H₀` is NAO-feasible (`IsNAOFeasible`). -/
theorem isNAOFeasible_banmfInit [Fintype κ] [Nonempty κ]
    (X : Matrix m n ℝ) {W₀ : Matrix m κ ℝ} {H₀ : Matrix κ n ℝ}
    (hW₀ : W₀.IsEntrywiseNonneg) (hH₀ : H₀.IsEntrywiseNonneg) :
    IsNAOFeasible X (banmfInit X W₀ H₀).1 (banmfInit X W₀ H₀).2.1 (banmfInit X W₀ H₀).2.2 := by
  rw [isNAOFeasible_def]
  exact ⟨isAuxiliaryFeasible_self X, hW₀, hH₀⟩

/-- One full alternating cycle of the BANMF update rules: update $W$ via `nmfUpdateW`, update $H$
via `nmfUpdateH` using the updated $W$, and update $Y$ via `updateAuxiliaryY` using the updated
factors. -/
noncomputable def banmfStep [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ)
    (state : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) :
    Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ :=
  let Y := state.1
  let W := state.2.1
  let H := state.2.2
  let W' := nmfUpdateW Y W H
  let H' := nmfUpdateH Y W' H
  let Y' := updateAuxiliaryY X Y W' H'
  (Y', W', H')

theorem banmfStep_def [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ)
    (state : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) :
    banmfStep X state =
      let Y := state.1
      let W := state.2.1
      let H := state.2.2
      let W' := nmfUpdateW Y W H
      let H' := nmfUpdateH Y W' H
      let Y' := updateAuxiliaryY X Y W' H'
      (Y', W', H') := by
  rfl

/-- The $t$-th iterate $(Y_t, W_t, H_t)$ of `banmfStep X` starting from an initial triple
`init = (Y_0, W_0, H_0)`. -/
noncomputable def banmfIter [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) (t : ℕ) :
    Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ :=
  (banmfStep X)^[t] init

theorem banmfIter_def [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) (t : ℕ) :
    banmfIter X init t = (banmfStep X)^[t] init := by
  rfl

@[simp]
theorem banmfIter_zero [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) :
    banmfIter X init 0 = init := by
  rfl

/-- Stepwise unfolding of `banmfIter` at `t + 1`. -/
theorem banmfIter_succ [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ) (t : ℕ) :
    banmfIter X init (t + 1) = banmfStep X (banmfIter X init t) :=
  Function.iterate_succ_apply' (banmfStep X) t init

/-- `banmfStep` preserves NAO feasibility (`IsNAOFeasible`). -/
theorem isNAOFeasible_banmfStep [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne)
    {state : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ}
    (hfeas : IsNAOFeasible X state.1 state.2.1 state.2.2) :
    IsNAOFeasible X (banmfStep X state).1 (banmfStep X state).2.1 (banmfStep X state).2.2 := by
  rcases state with ⟨Y, W, H⟩
  rw [isNAOFeasible_def] at hfeas ⊢
  rcases hfeas with ⟨hY, hW, hH⟩
  have hY_nn : Y.IsEntrywiseNonneg := isEntrywiseNonneg_of_isAuxiliaryFeasible hX hY
  have hW' : (nmfUpdateW Y W H).IsEntrywiseNonneg := isEntrywiseNonneg_nmfUpdateW hY_nn hW hH
  have hH' : (nmfUpdateH Y (nmfUpdateW Y W H) H).IsEntrywiseNonneg :=
    isEntrywiseNonneg_nmfUpdateH hY_nn hW' hH
  exact ⟨isAuxiliaryFeasible_updateAuxiliaryY _ _ hY, hW', hH'⟩

/-! ### Complete proof of Lee–Seung NMF multiplicative update monotonicity -/

/-- Weighted Cauchy–Schwarz / Jensen inequality for nonnegative weights $w_a \ge 0$:
$\left(\sum_a w_a r_a\right)^2 \le \left(\sum_a w_a\right)\left(\sum_a w_a r_a^2\right)$. -/
private theorem sq_sum_mul_le_sum_mul_sum_mul_sq [Fintype κ]
    (w r : κ → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a : κ, w a * r a) ^ 2 ≤ (∑ a : κ, w a) * ∑ a : κ, w a * r a ^ 2 := by
  have hnonneg : 0 ≤ ∑ a : κ, ∑ c : κ, w a * w c * (r a - r c) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg (mul_nonneg (hw a) (hw c)) (sq_nonneg _)
  have hA :
      (∑ a : κ, ∑ c : κ, w c * (w a * r a ^ 2)) =
        (∑ c : κ, w c) * ∑ a : κ, w a * r a ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
  have hB :
      (∑ a : κ, ∑ c : κ, w a * (w c * r c ^ 2)) =
        (∑ a : κ, w a) * ∑ c : κ, w c * r c ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
  have hC :
      (∑ a : κ, ∑ c : κ, (w a * r a) * (w c * r c)) = (∑ a : κ, w a * r a) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
  have h1 :
      (∑ a : κ, ∑ c : κ, w a * w c * (r a - r c) ^ 2) =
        ((∑ a : κ, ∑ c : κ, w c * (w a * r a ^ 2)) +
          ∑ a : κ, ∑ c : κ, w a * (w c * r c ^ 2)) -
          ((∑ a : κ, ∑ c : κ, (w a * r a) * (w c * r c)) +
            ∑ a : κ, ∑ c : κ, (w a * r a) * (w c * r c)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  linarith

/-- Coordinatewise Lee–Seung decrease lemma for a single factor entry $a \in \kappa$. -/
private theorem coord_leeSeung_nonpos [Fintype m] [Fintype κ]
    {v : m → ℝ} {W : Matrix m κ ℝ} {h : κ → ℝ}
    (hW : W.IsEntrywiseNonneg) (hh : ∀ a, 0 ≤ h a) (a : κ) :
    let u : m → ℝ := fun i ↦ ∑ c : κ, W i c * h c
    let b : ℝ := ∑ i : m, W i a * v i
    let d : ℝ := ∑ i : m, W i a * u i
    let r : ℝ := b / d
    h a * (d * r ^ 2 - d - 2 * b * r + 2 * b) ≤ 0 := by
  intro u b d r
  have hu : ∀ i, 0 ≤ u i := fun i ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (hW i c) (hh c)
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW i a) (hu i)
  by_cases hd0 : d = 0
  · have hr0 : r = 0 := by simp [r, hd0]
    by_cases hha0 : h a = 0
    · simp [hha0]
    · have hW0 : ∀ i : m, W i a = 0 := by
        intro i
        have hterm0 : W i a * u i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ mul_nonneg (hW i' a) (hu i')).mp hd0 i
            (Finset.mem_univ i)
        have hui_ge : W i a * h a ≤ u i :=
          Finset.single_le_sum (fun c _ ↦ mul_nonneg (hW i c) (hh c)) (Finset.mem_univ a)
        have hsq : W i a ^ 2 * h a ≤ 0 := by
          calc
            W i a ^ 2 * h a = W i a * (W i a * h a) := by ring
            _ ≤ W i a * u i := mul_le_mul_of_nonneg_left hui_ge (hW i a)
            _ = 0 := hterm0
        have hsq0 : W i a ^ 2 * h a = 0 :=
          le_antisymm hsq (mul_nonneg (sq_nonneg _) (hh a))
        rcases mul_eq_zero.mp hsq0 with hWsq | hh0
        · exact sq_eq_zero_iff.mp hWsq
        · exact False.elim (hha0 hh0)
      have hb0 : b = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hW0 i]
      simp [hd0, hr0, hb0]
  · have hdr : d * r = b := mul_div_cancel₀ b hd0
    have hident :
        h a * (d * r ^ 2 - d - 2 * b * r + 2 * b) = -(h a * d * (r - 1) ^ 2) := by
      calc
        h a * (d * r ^ 2 - d - 2 * b * r + 2 * b) =
            h a * (d * r ^ 2 - d - 2 * (d * r) * r + 2 * (d * r)) := by rw [hdr]
        _ = -(h a * d * (r - 1) ^ 2) := by ring
    rw [hident]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (hh a) hd) (sq_nonneg _))

/-- Columnwise Lee–Seung decrease lemma: for any vector $v \in \mathbb{R}^m$,
nonnegative matrix $W \in \mathbb{R}_+^{m \times \kappa}$, and nonnegative vector
$h \in \mathbb{R}_+^\kappa$, the multiplicative update
$h'_a = h_a \frac{(W^T v)_a}{(W^T W h)_a}$ decreases $\sum_i (v_i - (W h)_i)^2$. -/
private theorem sum_sq_sub_mul_nmfUpdateH_le [Fintype m] [Fintype κ]
    (Y : Matrix m n ℝ) {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) (j : n) :
    (∑ i : m, (Y i j - (W * nmfUpdateH Y W H) i j) ^ 2) ≤
      ∑ i : m, (Y i j - (W * H) i j) ^ 2 := by
  let v : m → ℝ := fun i ↦ Y i j
  let h : κ → ℝ := fun a ↦ H a j
  let u : m → ℝ := fun i ↦ ∑ c : κ, W i c * h c
  let b : κ → ℝ := fun a ↦ ∑ i : m, W i a * v i
  let d : κ → ℝ := fun a ↦ ∑ i : m, W i a * u i
  let r : κ → ℝ := fun a ↦ b a / d a
  let u' : m → ℝ := fun i ↦ ∑ a : κ, W i a * h a * r a
  have hh : ∀ a, 0 ≤ h a := fun a ↦ hH a j
  have hb_eq : ∀ a, (Wᵀ * Y) a j = b a := by
    intro a
    simp [b, v, Matrix.mul_apply]
  have hd_eq : ∀ a, (Wᵀ * W * H) a j = d a := by
    intro a
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u, h, Matrix.mul_apply]
  have hWH' : ∀ i, (W * nmfUpdateH Y W H) i j = u' i := by
    intro i
    dsimp [u']
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [nmfUpdateH_apply, hb_eq a, hd_eq a]
    ring
  have hquad_bound :
      (∑ i : m, u' i ^ 2) ≤ ∑ a : κ, h a * d a * r a ^ 2 := by
    calc
      (∑ i : m, u' i ^ 2) ≤
          ∑ i : m, u i * ∑ a : κ, W i a * h a * r a ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact sq_sum_mul_le_sum_mul_sum_mul_sq (fun a ↦ W i a * h a) r
          (fun a ↦ mul_nonneg (hW i a) (hh a))
      _ = ∑ a : κ, h a * d a * r a ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [d]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hu_sq : (∑ i : m, u i ^ 2) = ∑ a : κ, h a * d a := by
    calc
      (∑ i : m, u i ^ 2) = ∑ i : m, u i * ∑ a : κ, W i a * h a := by
        refine Finset.sum_congr rfl fun i _ ↦ sq (u i)
      _ = ∑ a : κ, h a * d a := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [d]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hvu' : (∑ i : m, v i * u' i) = ∑ a : κ, h a * b a * r a := by
    dsimp [u']
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [b]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hvu : (∑ i : m, v i * u i) = ∑ a : κ, h a * b a := by
    dsimp [u, b]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun i _ ↦ by ring
  have hLHS :
      (∑ i : m, (Y i j - (W * nmfUpdateH Y W H) i j) ^ 2) = ∑ i : m, (v i - u' i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hWH' i]
  have hRHS :
      (∑ i : m, (Y i j - (W * H) i j) ^ 2) = ∑ i : m, (v i - u i) ^ 2 :=
    rfl
  have hdiff :
      (∑ i : m, (v i - u' i) ^ 2) - (∑ i : m, (v i - u i) ^ 2) =
        ((∑ i : m, u' i ^ 2) - (∑ i : m, u i ^ 2) -
          ((∑ i : m, v i * u' i) + ∑ i : m, v i * u' i)) +
          ((∑ i : m, v i * u i) + ∑ i : m, v i * u i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_nonpos :
      (∑ a : κ, h a * (d a * r a ^ 2 - d a - 2 * b a * r a + 2 * b a)) ≤ 0 := by
    refine Finset.sum_nonpos fun a _ ↦ ?_
    exact coord_leeSeung_nonpos hW hh a
  have hsum_expand :
      ((∑ a : κ, h a * d a * r a ^ 2) - (∑ a : κ, h a * d a) -
          ((∑ a : κ, h a * b a * r a) + ∑ a : κ, h a * b a * r a)) +
          ((∑ a : κ, h a * b a) + ∑ a : κ, h a * b a) =
        ∑ a : κ, h a * (d a * r a ^ 2 - d a - 2 * b a * r a + 2 * b a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

/-- **Lee–Seung H-update monotonicity**: for any matrix $Y$ and entrywise nonnegative matrices
$W, H$, the NMF multiplicative update `nmfUpdateH Y W H` does not increase the Frobenius distance
$\|Y - W H\|_F$. -/
theorem naoObjective_nmfUpdateH_le [Fintype m] [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) :
    naoObjective Y W (nmfUpdateH Y W H) ≤ naoObjective Y W H := by
  rw [naoObjective_def, naoObjective_def, frobenius_norm_le_iff_sum_sq_le]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact sum_sq_sub_mul_nmfUpdateH_le Y hW hH j

/-- **Lee–Seung W-update monotonicity**: for any matrix $Y$ and entrywise nonnegative matrices
$W, H$, the NMF multiplicative update `nmfUpdateW Y W H` does not increase the Frobenius distance
$\|Y - W H\|_F$. -/
theorem naoObjective_nmfUpdateW_le [Fintype m] [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) :
    naoObjective Y (nmfUpdateW Y W H) H ≤ naoObjective Y W H := by
  have hT := naoObjective_nmfUpdateH_le Yᵀ hH.transpose hW.transpose
  rw [naoObjective_def, naoObjective_def, ← transpose_nmfUpdateW] at hT
  rw [naoObjective_def, naoObjective_def,
    ← Matrix.frobenius_norm_transpose (Y - nmfUpdateW Y W H * H),
    ← Matrix.frobenius_norm_transpose (Y - W * H),
    transpose_sub, transpose_sub, transpose_mul, transpose_mul]
  exact hT

/-- Combined Lee–Seung alternating factor update monotonicity: for any entrywise nonnegative
matrices $Y, W, H$, updating $W' = \mathrm{nmfUpdateW}\ Y\ W\ H$ and then
$H' = \mathrm{nmfUpdateH}\ Y\ W'\ H$ satisfies $\|Y - W' H'\|_F \le \|Y - W H\|_F$. -/
theorem naoObjective_nmfUpdate_le [Fintype m] [Fintype n] [Fintype κ]
    {Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hY : Y.IsEntrywiseNonneg) (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) :
    let W' := nmfUpdateW Y W H
    let H' := nmfUpdateH Y W' H
    naoObjective Y W' H' ≤ naoObjective Y W H := by
  intro W' H'
  have hW' : W'.IsEntrywiseNonneg := isEntrywiseNonneg_nmfUpdateW hY hW hH
  exact le_trans (naoObjective_nmfUpdateH_le Y hW' hH) (naoObjective_nmfUpdateW_le Y hW hH)

/-! ### Auxiliary matrix update decrease and BANMF objective monotonicity -/

/-- Entrywise error reduction under auxiliary clamping: for any matrix $Y$ satisfying
`IsAuxiliaryFeasible X (Fintype.card κ) Y`, updating $Y$ via `updateAuxiliaryY X Y W H` satisfies
$|(\mathrm{updateAuxiliaryY}\ X\ Y\ W\ H)_{ij} - (W H)_{ij}| \le |Y_{ij} - (W H)_{ij}|$. -/
theorem abs_updateAuxiliaryY_sub_mul_le [Fintype κ]
    {X Y : Matrix m n ℝ} (W : Matrix m κ ℝ) (H : Matrix κ n ℝ)
    (hY : IsAuxiliaryFeasible X (Fintype.card κ) Y) (i : m) (j : n) :
    |updateAuxiliaryY X Y W H i j - (W * H) i j| ≤ |Y i j - (W * H) i j| := by
  rw [isAuxiliaryFeasible_def] at hY
  rw [updateAuxiliaryY_apply]
  split_ifs with hij
  · obtain ⟨h1, hk⟩ := hY.1 i j hij
    exact abs_clampAuxiliaryEntry_sub_le h1 hk
  · exact le_rfl

/-- Frobenius-norm error reduction under auxiliary clamping: for any matrix $Y$ satisfying
`IsAuxiliaryFeasible X (Fintype.card κ) Y`, `updateAuxiliaryY X Y W H` does not increase
$\|Y - W H\|_F$. -/
theorem naoObjective_updateAuxiliaryY_le [Fintype m] [Fintype n] [Fintype κ]
    {X Y : Matrix m n ℝ} (W : Matrix m κ ℝ) (H : Matrix κ n ℝ)
    (hY : IsAuxiliaryFeasible X (Fintype.card κ) Y) :
    naoObjective (updateAuxiliaryY X Y W H) W H ≤ naoObjective Y W H := by
  rw [naoObjective_def, naoObjective_def, frobenius_norm_le_iff_sum_sq_le]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  change (updateAuxiliaryY X Y W H i j - (W * H) i j) ^ 2 ≤ (Y i j - (W * H) i j) ^ 2
  rw [← sq_abs, ← sq_abs (Y i j - (W * H) i j)]
  exact sq_le_sq.mpr (by
    simpa only [abs_abs] using abs_updateAuxiliaryY_sub_mul_le W H hY i j)

/-- One-step monotonicity of the BANMF algorithm: for any `{0, 1}`-matrix $X$ and NAO-feasible
state $(Y, W, H)$, a full cycle `banmfStep X (Y, W, H)` does not increase the objective
$\|Y - W H\|_F$. -/
theorem naoObjective_banmfStep_le [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne)
    {state : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ}
    (hfeas : IsNAOFeasible X state.1 state.2.1 state.2.2) :
    naoObjective (banmfStep X state).1 (banmfStep X state).2.1 (banmfStep X state).2.2 ≤
      naoObjective state.1 state.2.1 state.2.2 := by
  rcases state with ⟨Y, W, H⟩
  rw [isNAOFeasible_def] at hfeas
  rcases hfeas with ⟨hY, hW, hH⟩
  have hY_nn : Y.IsEntrywiseNonneg := isEntrywiseNonneg_of_isAuxiliaryFeasible hX hY
  exact le_trans
    (naoObjective_updateAuxiliaryY_le (nmfUpdateW Y W H)
      (nmfUpdateH Y (nmfUpdateW Y W H) H) hY)
    (naoObjective_nmfUpdate_le hY_nn hW hH)

/-- Every iterate of `banmfIter` starting from a feasible initial triple remains NAO-feasible. -/
theorem isNAOFeasible_banmfIter [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne)
    {init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ}
    (hinit : IsNAOFeasible X init.1 init.2.1 init.2.2) (t : ℕ) :
    IsNAOFeasible X (banmfIter X init t).1 (banmfIter X init t).2.1 (banmfIter X init t).2.2 := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    rw [banmfIter_succ]
    exact isNAOFeasible_banmfStep hX ih

/-- Trajectory monotonicity of the BANMF algorithm: for any `{0, 1}`-matrix $X$ and NAO-feasible
initial triple `init = (Y_0, W_0, H_0)`, the sequence of objective values
$t \mapsto \|Y_t - W_t H_t\|_F$ along `banmfIter` is antitone (nonincreasing). -/
theorem antitone_naoObjective_banmfIter [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne)
    {init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ}
    (hinit : IsNAOFeasible X init.1 init.2.1 init.2.2) :
    Antitone (fun t : ℕ ↦
      naoObjective (banmfIter X init t).1 (banmfIter X init t).2.1 (banmfIter X init t).2.2) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [banmfIter_succ]
  exact naoObjective_banmfStep_le hX (isNAOFeasible_banmfIter hX hinit t)

/-- Because the BANMF objective values $\|Y_t - W_t H_t\|_F$ along any NAO-feasible trajectory are
nonincreasing and bounded below by `0`, they converge to a nonnegative limit as $t \to \infty$. -/
theorem tendsto_naoObjective_banmfIter [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne)
    {init : Matrix m n ℝ × Matrix m κ ℝ × Matrix κ n ℝ}
    (hinit : IsNAOFeasible X init.1 init.2.1 init.2.2) :
    ∃ L ≥ 0, Tendsto (fun t : ℕ ↦
      naoObjective (banmfIter X init t).1 (banmfIter X init t).2.1 (banmfIter X init t).2.2)
      atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun t ↦
    naoObjective (banmfIter X init t).1 (banmfIter X init t).2.1 (banmfIter X init t).2.2
  have hant : Antitone f := antitone_naoObjective_banmfIter hX hinit
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨t, rfl⟩; exact naoObjective_nonneg _ _ _⟩
  refine ⟨⨅ t, f t, ?_, tendsto_atTop_ciInf hant hbdd⟩
  exact le_ciInf fun t ↦ naoObjective_nonneg _ _ _

/-! ### Grid-search Booleanization -/

/-- Uniformly spaced finite grid of `npoint` real numbers interpolating from `a` to `b`. -/
noncomputable def linspaceGrid (a b : ℝ) (npoint : ℕ) : Finset ℝ :=
  match npoint with
  | 0 => ∅
  | 1 => {a}
  | n + 2 =>
    (Finset.range (n + 2)).image fun idx : ℕ ↦
      a + ((idx : ℝ) / ((n + 1 : ℕ) : ℝ)) * (b - a)

@[simp]
theorem linspaceGrid_zero (a b : ℝ) : linspaceGrid a b 0 = ∅ := by
  rfl

@[simp]
theorem linspaceGrid_one (a b : ℝ) : linspaceGrid a b 1 = {a} := by
  rfl

theorem linspaceGrid_add_two (a b : ℝ) (n : ℕ) :
    linspaceGrid a b (n + 2) =
      (Finset.range (n + 2)).image fun idx : ℕ ↦
        a + ((idx : ℝ) / ((n + 1 : ℕ) : ℝ)) * (b - a) := by
  rfl

/-- The left endpoint `a` belongs to `linspaceGrid a b npoint` whenever `1 ≤ npoint`. -/
theorem left_mem_linspaceGrid {a b : ℝ} {npoint : ℕ} (hn : 1 ≤ npoint) :
    a ∈ linspaceGrid a b npoint := by
  rcases npoint with _ | n
  · omega
  · cases n with
    | zero => simp [linspaceGrid]
    | succ k =>
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      norm_num

/-- The right endpoint `b` belongs to `linspaceGrid a b npoint` whenever `2 ≤ npoint`. -/
theorem right_mem_linspaceGrid {a b : ℝ} {npoint : ℕ} (hn : 2 ≤ npoint) :
    b ∈ linspaceGrid a b npoint := by
  rcases npoint with _ | _ | k
  · omega
  · omega
  · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hne, one_mul, add_sub_cancel]

/-- Minimum entry $\min_{i,j} C_{ij}$ of a nonempty finite real matrix `C`. -/
noncomputable def matrixMinEntry [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun p : m × n ↦ C p.1 p.2

theorem matrixMinEntry_def [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) :
    matrixMinEntry C =
      (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
        (fun p : m × n ↦ C p.1 p.2) := by
  rfl

/-- Maximum entry $\max_{i,j} C_{ij}$ of a nonempty finite real matrix `C`. -/
noncomputable def matrixMaxEntry [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun p : m × n ↦ C p.1 p.2

theorem matrixMaxEntry_def [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) :
    matrixMaxEntry C =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        (fun p : m × n ↦ C p.1 p.2) := by
  rfl

/-- `matrixMinEntry C` bounds every entry `C i j` from below. -/
theorem matrixMinEntry_le [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) (i : m) (j : n) :
    matrixMinEntry C ≤ C i j := by
  rw [matrixMinEntry_def]
  exact Finset.inf'_le (fun p : m × n ↦ C p.1 p.2)
    ((@Finset.mem_product m n Finset.univ Finset.univ (i, j)).mpr
      ⟨Finset.mem_univ i, Finset.mem_univ j⟩)

/-- `matrixMaxEntry C` bounds every entry `C i j` from above. -/
theorem le_matrixMaxEntry [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) (i : m) (j : n) :
    C i j ≤ matrixMaxEntry C := by
  rw [matrixMaxEntry_def]
  exact Finset.le_sup' (fun p : m × n ↦ C p.1 p.2)
    ((@Finset.mem_product m n Finset.univ Finset.univ (i, j)).mpr
      ⟨Finset.mem_univ i, Finset.mem_univ j⟩)

/-- Every nonempty finite matrix attains `matrixMinEntry C` at some entry `(i, j)`. -/
theorem exists_apply_eq_matrixMinEntry [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) :
    ∃ i : m, ∃ j : n, C i j = matrixMinEntry C := by
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
      (fun p : m × n ↦ C p.1 p.2)
  exact ⟨p.1, p.2, hp.symm⟩

/-- Candidate threshold grid `linspaceGrid (matrixMinEntry C) (matrixMaxEntry C) npoint` spanning
the entry range of a nonempty finite matrix `C`. -/
noncomputable def booleanizationGrid [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) (npoint : ℕ) : Finset ℝ :=
  linspaceGrid (matrixMinEntry C) (matrixMaxEntry C) npoint

theorem booleanizationGrid_def [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) (npoint : ℕ) :
    booleanizationGrid C npoint =
      linspaceGrid (matrixMinEntry C) (matrixMaxEntry C) npoint := by
  rfl

/-- `booleanizationGrid C npoint` is nonempty whenever `1 ≤ npoint`. -/
theorem booleanizationGrid_nonempty [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (C : Matrix m n ℝ) {npoint : ℕ} (hn : 1 ≤ npoint) :
    (booleanizationGrid C npoint).Nonempty :=
  ⟨matrixMinEntry C, left_mem_linspaceGrid hn⟩

/-- If an entrywise nonnegative matrix `C` contains at least one zero entry, then `0` lies in
`booleanizationGrid C npoint` for every `npoint ≥ 1`. -/
theorem zero_mem_booleanizationGrid [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {C : Matrix m n ℝ} (hC : C.IsEntrywiseNonneg) {i₀ : m} {j₀ : n} (h0 : C i₀ j₀ = 0)
    {npoint : ℕ} (hn : 1 ≤ npoint) :
    (0 : ℝ) ∈ booleanizationGrid C npoint := by
  have hmin_le : matrixMinEntry C ≤ 0 := h0 ▸ matrixMinEntry_le C i₀ j₀
  obtain ⟨i₁, j₁, hmin_eq⟩ := exists_apply_eq_matrixMinEntry C
  have hmin_ge : 0 ≤ matrixMinEntry C := hmin_eq ▸ hC i₁ j₁
  have hmin0 : matrixMinEntry C = 0 := le_antisymm hmin_le hmin_ge
  rw [booleanizationGrid_def, hmin0]
  exact left_mem_linspaceGrid hn

/-- Grid-search Booleanization optimality predicate: given finite candidate threshold sets
$W_{\mathrm{point}}$ and $H_{\mathrm{point}}$, the threshold pair $(\delta_W, \delta_H)$ lies in
$W_{\mathrm{point}} \times H_{\mathrm{point}}$ and minimizes
$\|X - \hat{W}^{\delta_W} \otimes_B \hat{H}^{\delta_H}\|_F$ over all pairs in
$W_{\mathrm{point}} \times H_{\mathrm{point}}$. -/
def IsGridBooleanizationOptimal [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ)
    (Wpoint Hpoint : Finset ℝ) (δW δH : ℝ) : Prop :=
  δW ∈ Wpoint ∧ δH ∈ Hpoint ∧
    ∀ δW' ∈ Wpoint, ∀ δH' ∈ Hpoint,
      bmfObjective X (thresholdMatrix δW W) (thresholdMatrix δH H) ≤
        bmfObjective X (thresholdMatrix δW' W) (thresholdMatrix δH' H)

theorem isGridBooleanizationOptimal_def [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ)
    (Wpoint Hpoint : Finset ℝ) (δW δH : ℝ) :
    IsGridBooleanizationOptimal X W H Wpoint Hpoint δW δH ↔
      δW ∈ Wpoint ∧ δH ∈ Hpoint ∧
        ∀ δW' ∈ Wpoint, ∀ δH' ∈ Hpoint,
          bmfObjective X (thresholdMatrix δW W) (thresholdMatrix δH H) ≤
            bmfObjective X (thresholdMatrix δW' W) (thresholdMatrix δH' H) :=
  Iff.rfl

@[simp]
theorem isGridBooleanizationOptimal_iff [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    {Wpoint Hpoint : Finset ℝ} {δW δH : ℝ} :
    IsGridBooleanizationOptimal X W H Wpoint Hpoint δW δH ↔
      δW ∈ Wpoint ∧ δH ∈ Hpoint ∧
        ∀ δW' ∈ Wpoint, ∀ δH' ∈ Hpoint,
          bmfObjective X (thresholdMatrix δW W) (thresholdMatrix δH H) ≤
            bmfObjective X (thresholdMatrix δW' W) (thresholdMatrix δH' H) :=
  Iff.rfl

/-- Whenever the candidate threshold sets $W_{\mathrm{point}}$ and $H_{\mathrm{point}}$ are
nonempty, there exists an optimal threshold pair $(\delta_W, \delta_H)$ satisfying
`IsGridBooleanizationOptimal`. -/
theorem exists_isGridBooleanizationOptimal [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ)
    {Wpoint Hpoint : Finset ℝ} (hW : Wpoint.Nonempty) (hH : Hpoint.Nonempty) :
    ∃ δW δH : ℝ, IsGridBooleanizationOptimal X W H Wpoint Hpoint δW δH := by
  obtain ⟨p, hp_mem, hp_min⟩ :=
    Finset.exists_min_image (Wpoint ×ˢ Hpoint)
      (fun p : ℝ × ℝ ↦ bmfObjective X (thresholdMatrix p.1 W) (thresholdMatrix p.2 H))
      (hW.product hH)
  rcases Finset.mem_product.mp hp_mem with ⟨hp1, hp2⟩
  refine ⟨p.1, p.2, hp1, hp2, ?_⟩
  intro δW' hδW' δH' hδH'
  exact hp_min (δW', δH') (Finset.mem_product.mpr ⟨hδW', hδH'⟩)

/-- If $(Y, W, H)$ is an exact NAO solution for a `{0, 1}`-matrix $X$ and `0` belongs to both
candidate threshold grids $W_{\mathrm{point}}$ and $H_{\mathrm{point}}$, then any optimal grid
pair $(\delta_W, \delta_H)$ yields an exact BMF solution
$(\hat{W}^{\delta_W}, \hat{H}^{\delta_H})$. -/
theorem isExactBMFSolution_of_isGridBooleanizationOptimal [Fintype m] [Fintype n] [Fintype κ]
    {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    {Wpoint Hpoint : Finset ℝ} {δW δH : ℝ}
    (hX : X.IsZeroOne) (hNAO : IsExactNAOSolution X Y W H)
    (h0W : (0 : ℝ) ∈ Wpoint) (h0H : (0 : ℝ) ∈ Hpoint)
    (hopt : IsGridBooleanizationOptimal X W H Wpoint Hpoint δW δH) :
    IsExactBMFSolution X (thresholdMatrix δW W) (thresholdMatrix δH H) := by
  rw [isExactBMFSolution_iff_bmfObjective_eq_zero]
  refine ⟨?_, ?_⟩
  · rw [isBMFFeasible_iff]
    exact ⟨isZeroOne_thresholdMatrix δW W, isZeroOne_thresholdMatrix δH H⟩
  · have hexact0 : IsExactBMFSolution X (thresholdMatrix 0 W) (thresholdMatrix 0 H) :=
      isExactBMFSolution_thresholdMatrix_of_isExactNAOSolution hX hNAO
    have hobj0 : bmfObjective X (thresholdMatrix 0 W) (thresholdMatrix 0 H) = 0 :=
      ((isExactBMFSolution_iff_bmfObjective_eq_zero X _ _).mp hexact0).2
    have hle : bmfObjective X (thresholdMatrix δW W) (thresholdMatrix δH H) ≤ 0 := by
      rw [← hobj0]
      exact hopt.2.2 0 h0W 0 h0H
    exact le_antisymm hle (bmfObjective_nonneg X _ _)

/-- For any `{0, 1}`-matrix `X`, the squared Frobenius objective `bmfObjective X W H ^ 2` equals
the entrywise $\ell_1$ (Hamming) distance $\sum_{i,j} |X_{ij} - (W \otimes_B H)_{ij}|$. -/
theorem sq_bmfObjective_eq_sum_abs [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    bmfObjective X W H ^ 2 = ∑ i : m, ∑ j : n, |X i j - booleanMatrixMul W H i j| := by
  rw [bmfObjective_def, frobenius_norm_eq_sqrt_sum,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      sq_nonneg ((X - booleanMatrixMul W H) i j))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (X i j - booleanMatrixMul W H i j) ^ 2 = |X i j - booleanMatrixMul W H i j|
  rcases hX i j with hX0 | hX1 <;>
    rcases isZeroOne_booleanMatrixMul W H i j with hB0 | hB1 <;>
    simp [*]

/-- For a `{0, 1}`-matrix `X`, grid-search Booleanization optimality under `bmfObjective` is
equivalent to minimizing the entrywise $\ell_1$ (Hamming) error
$\sum_{i,j} |X_{ij} - (\hat{W}^{\delta_W} \otimes_B \hat{H}^{\delta_H})_{ij}|$. -/
theorem isGridBooleanizationOptimal_iff_sum_abs [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ)
    (Wpoint Hpoint : Finset ℝ) (δW δH : ℝ) :
    IsGridBooleanizationOptimal X W H Wpoint Hpoint δW δH ↔
      δW ∈ Wpoint ∧ δH ∈ Hpoint ∧
        ∀ δW' ∈ Wpoint, ∀ δH' ∈ Hpoint,
          (∑ i : m, ∑ j : n,
            |X i j - booleanMatrixMul (thresholdMatrix δW W) (thresholdMatrix δH H) i j|) ≤
            ∑ i : m, ∑ j : n,
              |X i j - booleanMatrixMul (thresholdMatrix δW' W) (thresholdMatrix δH' H) i j| := by
  rw [isGridBooleanizationOptimal_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun δW' _ ↦ forall₂_congr fun δH' _ ↦ ?_
  rw [← sq_bmfObjective_eq_sum_abs hX, ← sq_bmfObjective_eq_sum_abs hX,
    sq_le_sq₀ (bmfObjective_nonneg _ _ _) (bmfObjective_nonneg _ _ _)]

end Papers.arxiv_2106_04708
