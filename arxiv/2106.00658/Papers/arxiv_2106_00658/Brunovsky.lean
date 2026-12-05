module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schönlein, "Feedback equivalence
   and uniform ensemble reachability", arXiv:2106.00658, https://arxiv.org/abs/2106.00658, DOI:
   https://doi.org/10.1016/j.laa.2022.03.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00658.RestrictedFeedback

/-!
# Parameter-Dependent Brunovsky Canonical Form

Section 3's parameter-dependent Brunovsky canonical form reduction
(``, Theorem 1 ``, lines 486–698 of
`main.tex`, `arXiv:2106.00658`): dimension-cast Brunovsky pairs
`(brunovskyBlockA, brunovskyBlockB)`, proof that every continuous pair `(A, B)` with constant
Kronecker indices `κ` summing to `n` is restricted feedback equivalent to
`(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)`, specializations to planar Jordan arcs and
pointwise controllable families, and nontrivial witnesses including a `κ = ![2, 0]` witness, a
non-diagonal `κ = ![2, 1]` witness, and a jumping-index sharpness counterexample.

## Main declarations

* `brunovskyBlockA`, `brunovskyBlockB`, `brunovskyBlockA_def`, `brunovskyBlockA_apply`,
  `brunovskyBlockB_def`, `brunovskyBlockB_apply`, `kroneckerIndices_brunovskyBlock`,
  `hermiteIndices_brunovskyBlock`, `isControllable_brunovskyBlock`,
  `brunovskyBlockA_mulVec_single`, `brunovskyBlockB_col_of_pos`, `brunovskyBlockB_col_of_eq_zero`.
* `restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq`,
  `restrictedFeedbackEquiv_brunovskyBlock_of_isJordanArc`,
  `restrictedFeedbackEquiv_brunovskyBlock_of_isJordanArc_of_isControllable`,
  `restrictedFeedbackEquiv_brunovskyBlock_of_isControllable`,
  `restrictedFeedbackEquiv_brunovskyBlock_of_isControllable_of_eq`.
* `brunovsky_witness_Icc_mixed`, `brunovsky_witness_jordanArc_mixed`,
  `brunovsky_witness_Icc_nonDiag`, `not_restrictedFeedbackEquiv_brunovsky_of_jump`.

## Source correspondence

`main.tex` (`arXiv:2106.00658`, Section 3, lines 486–698):
`` (lines 493–697) ->
`restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq`,
`restrictedFeedbackEquiv_brunovskyBlock_of_isJordanArc`,
`restrictedFeedbackEquiv_brunovskyBlock_of_isControllable`.

## Formalization Notes

In the proof of `` in `main.tex`: line 571
prints `\gamma_{i(\kappa_1-(l+1))}` for `\gamma_{i(\kappa_i-(l+1))}`; lines 665–667 print
`-\tilde{\beta}_{i\cdot\cdot}` inside `F_i(\theta)` while line 674 subtracts `B_\kappa F(\theta)`
from `T(\theta)^{-1} A(\theta) T(\theta)` (consistency with `T^{-1} A T - B_\kappa F = A_\kappa`
requires `+\tilde{\beta}_{i\cdot\cdot}`); line 687 prints
`T(\theta) A(\theta) - A_\kappa T(\theta)^{-1} = B_\kappa F(\theta)` instead of
`T(\theta)^{-1} A(\theta) - A_\kappa T(\theta)^{-1} = B_\kappa F(\theta)`. The theorem statement at
line 494 is exact.
-/

@[expose] public section

namespace Papers.arxiv_2106_00658

open Matrix

/-! ### 1. Dimension-cast Brunovsky canonical form -/

section BrunovskyBlock

/-- Dimension-cast Brunovsky canonical state matrix `A_κ : Matrix (Fin n) (Fin n) 𝕜`, obtained by
reindexing `Matrix.brunovskyBlocksA κ` along `finCongr hsum`. -/
def brunovskyBlockA {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.reindex (finCongr hsum) (finCongr hsum) (brunovskyBlocksA κ)

/-- Definitional unfolding of `brunovskyBlockA`. -/
theorem brunovskyBlockA_def {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) :
    brunovskyBlockA (𝕜 := 𝕜) κ hsum =
      Matrix.reindex (finCongr hsum) (finCongr hsum) (brunovskyBlocksA κ) := rfl

/-- Block-coordinate evaluation of `brunovskyBlockA` at `blockFinEquiv κ hsum`. -/
theorem brunovskyBlockA_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) (p q : Σ j : Fin m, Fin (κ j)) :
    brunovskyBlockA (𝕜 := 𝕜) κ hsum (blockFinEquiv κ hsum p) (blockFinEquiv κ hsum q) =
      if p.1 = q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ) + 1 then 1 else 0 := by
  rw [brunovskyBlockA_def, Matrix.reindex_apply, Matrix.submatrix_apply, blockFinEquiv_def]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, brunovskyBlocksA_apply]

/-- Simp-normal-form coordinate evaluation of `brunovskyBlockA`. -/
@[simp, grind =]
theorem brunovskyBlockA_cast_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) (p q : Σ j : Fin m, Fin (κ j)) :
    brunovskyBlockA (𝕜 := 𝕜) κ hsum (Fin.cast hsum (finSigmaFinEquiv p))
        (Fin.cast hsum (finSigmaFinEquiv q)) =
      if p.1 = q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ) + 1 then 1 else 0 :=
  brunovskyBlockA_apply κ hsum p q

/-- Dimension-cast Brunovsky canonical input matrix `B_κ : Matrix (Fin n) (Fin m) 𝕜`, obtained by
reindexing `Matrix.brunovskyBlocksB κ` along `finCongr hsum` and `Equiv.refl (Fin m)`. -/
def brunovskyBlockB {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) : Matrix (Fin n) (Fin m) 𝕜 :=
  Matrix.reindex (finCongr hsum) (Equiv.refl (Fin m)) (brunovskyBlocksB κ)

/-- Definitional unfolding of `brunovskyBlockB`. -/
theorem brunovskyBlockB_def {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) :
    brunovskyBlockB (𝕜 := 𝕜) κ hsum =
      Matrix.reindex (finCongr hsum) (Equiv.refl (Fin m)) (brunovskyBlocksB κ) := rfl

/-- Block-coordinate evaluation of `brunovskyBlockB` at `blockFinEquiv κ hsum`. -/
theorem brunovskyBlockB_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) (p : Σ j : Fin m, Fin (κ j)) (j : Fin m) :
    brunovskyBlockB (𝕜 := 𝕜) κ hsum (blockFinEquiv κ hsum p) j =
      if p.1 = j ∧ (p.2 : ℕ) = 0 then 1 else 0 := by
  rw [brunovskyBlockB_def, Matrix.reindex_apply, Matrix.submatrix_apply, blockFinEquiv_def]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply,
    brunovskyBlocksB_apply]

/-- Simp-normal-form coordinate evaluation of `brunovskyBlockB`. -/
@[simp, grind =]
theorem brunovskyBlockB_cast_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) (p : Σ j : Fin m, Fin (κ j)) (j : Fin m) :
    brunovskyBlockB (𝕜 := 𝕜) κ hsum (Fin.cast hsum (finSigmaFinEquiv p)) j =
      if p.1 = j ∧ (p.2 : ℕ) = 0 then 1 else 0 :=
  brunovskyBlockB_apply κ hsum p j

private lemma brunovskyBlock_rfl {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {m : ℕ} (κ : Fin m → ℕ) :
    brunovskyBlockA (𝕜 := 𝕜) κ rfl = brunovskyBlocksA κ ∧
      brunovskyBlockB (𝕜 := 𝕜) κ rfl = brunovskyBlocksB κ :=
  ⟨by ext i j; rw [brunovskyBlockA_def, Matrix.reindex_apply, Matrix.submatrix_apply]; simp,
   by ext i j; rw [brunovskyBlockB_def, Matrix.reindex_apply, Matrix.submatrix_apply]; simp⟩

/-- The Kronecker indices of `(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)` equal `κ`. -/
theorem kroneckerIndices_brunovskyBlock {K : Type*} [Field K] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) :
    kroneckerIndices (brunovskyBlockA (𝕜 := K) κ hsum) (brunovskyBlockB (𝕜 := K) κ hsum) = κ := by
  subst hsum
  rw [(brunovskyBlock_rfl κ).1, (brunovskyBlock_rfl κ).2, kroneckerIndices_brunovskyBlocks]

/-- The Hermite indices of `(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)` equal `κ`. -/
theorem hermiteIndices_brunovskyBlock {K : Type*} [Field K] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) :
    hermiteIndices (brunovskyBlockA (𝕜 := K) κ hsum) (brunovskyBlockB (𝕜 := K) κ hsum) = κ := by
  subst hsum
  rw [(brunovskyBlock_rfl κ).1, (brunovskyBlock_rfl κ).2, hermiteIndices_brunovskyBlocks]

/-- Every dimension-cast Brunovsky pair `(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)` is
controllable over any field `K`. -/
theorem isControllable_brunovskyBlock {K : Type*} [Field K] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) :
    IsControllable (brunovskyBlockA (𝕜 := K) κ hsum) (brunovskyBlockB (𝕜 := K) κ hsum) := by
  subst hsum; rw [(brunovskyBlock_rfl κ).1, (brunovskyBlock_rfl κ).2]
  exact isControllable_brunovskyBlocks κ

private lemma block_ite_eq {R : Type*} [Zero R] [One R] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) (p : Σ j : Fin m, Fin (κ j)) {j : Fin m} {k : ℕ} (hk : k < κ j) :
    (if p.1 = j ∧ (p.2 : ℕ) = k then (1 : R) else 0) =
      (Pi.single (blockFinEquiv κ hsum ⟨j, ⟨k, hk⟩⟩) (1 : R) : Fin n → R)
        (blockFinEquiv κ hsum p) := by
  simp only [Pi.single_apply, (blockFinEquiv κ hsum).apply_eq_iff_eq]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; rcases h1 with ⟨rfl, hv⟩; exact h2 (Sigma.ext rfl (heq_of_eq (Fin.ext hv)))
  · exfalso; subst h3; exact h1 ⟨rfl, rfl⟩
  · rfl

/-- Column action of `brunovskyBlockA` on block standard basis vectors: shifts `(j, l)` to
`(j, l + 1)` when `l + 1 < κ j`, and vanishes at the end of block `j`. -/
theorem brunovskyBlockA_mulVec_single {R : Type*} [Semiring R] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) (j : Fin m) (l : Fin (κ j)) :
    brunovskyBlockA (𝕜 := R) κ hsum *ᵥ Pi.single (blockFinEquiv κ hsum ⟨j, l⟩) 1 =
      if hl : (l : ℕ) + 1 < κ j then
        Pi.single (blockFinEquiv κ hsum ⟨j, ⟨(l : ℕ) + 1, hl⟩⟩) 1
      else 0 := by
  ext i; obtain ⟨p, rfl⟩ := (blockFinEquiv κ hsum).surjective i
  rw [mulVec_single_one, col_apply, brunovskyBlockA_apply]
  by_cases hl : (l : ℕ) + 1 < κ j
  · simp only [hl, ↓reduceDIte]; exact block_ite_eq κ hsum p hl
  · simp only [hl, ↓reduceDIte, Pi.zero_apply]; split_ifs with h
    · exfalso; rcases h with ⟨hpj, hv⟩; cases p with
      | mk pj pl => dsimp only at hpj hv; subst hpj; have := pl.isLt; omega
    · rfl

/-- When `0 < κ j`, column `j` of `brunovskyBlockB κ hsum` is the first standard basis
vector of block `j`. -/
theorem brunovskyBlockB_col_of_pos {R : Type*} [Zero R] [One R] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) {j : Fin m} (hj : 0 < κ j) :
    (brunovskyBlockB (𝕜 := R) κ hsum).col j =
      Pi.single (blockFinEquiv κ hsum ⟨j, ⟨0, hj⟩⟩) 1 := by
  ext i; obtain ⟨p, rfl⟩ := (blockFinEquiv κ hsum).surjective i
  rw [col_apply, brunovskyBlockB_apply]; exact block_ite_eq κ hsum p hj

/-- When `κ j = 0`, column `j` of `brunovskyBlockB κ hsum` vanishes identically. -/
theorem brunovskyBlockB_col_of_eq_zero {R : Type*} [Zero R] [One R] {m n : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ j, κ j = n) {j : Fin m} (hj : κ j = 0) :
    (brunovskyBlockB (𝕜 := R) κ hsum).col j = 0 := by
  ext i; obtain ⟨p, rfl⟩ := (blockFinEquiv κ hsum).surjective i
  simp only [col_apply, brunovskyBlockB_apply, Pi.zero_apply]; split_ifs with h
  · exfalso; rcases h with ⟨hpj, _⟩; cases p with
    | mk pj pl => dsimp only at hpj; subst hpj; have := pl.isLt; omega
  · rfl

end BrunovskyBlock

/-! ### 2. Fixed-frame Kronecker coordinates and Theorem 1 -/

section FixedFrameConstruction

section PointwiseHelpers
variable {𝕜 : Type*} [Field 𝕜] {m n : ℕ}

private lemma col_mul_eq {l m₁ n₁ : ℕ} (M : Matrix (Fin l) (Fin m₁) 𝕜)
    (N : Matrix (Fin m₁) (Fin n₁) 𝕜) (j : Fin n₁) :
    (M * N).col j = ∑ μ : Fin m₁, N μ j • M.col μ := by
  ext r; simp [Matrix.mul_apply, mul_comm]

private noncomputable def kroneckerFrame (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  let e := blockFinEquiv κ hsum
  Matrix.of fun r c ↦ (A₀ ^ ((e.symm c).2 : ℕ) *ᵥ B₀.col (e.symm c).1) r

private lemma det_kroneckerFrame_ne_zero {A₀ : Matrix (Fin n) (Fin n) 𝕜}
    {B₀ : Matrix (Fin n) (Fin m) 𝕜} {κ : Fin m → ℕ} (hκ₀ : kroneckerIndices A₀ B₀ = κ)
    (hsum : ∑ j, κ j = n) : (kroneckerFrame A₀ B₀ κ hsum).det ≠ 0 := by
  subst hκ₀; rw [show kroneckerFrame A₀ B₀ (kroneckerIndices A₀ B₀) hsum =
    kroneckerBasisMatrix A₀ B₀ hsum from by rw [kroneckerBasisMatrix_def]; rfl]
  exact (isUnit_det_kroneckerBasisMatrix A₀ B₀ hsum).ne_zero

private lemma inv_kroneckerFrame_mulVec_apply_eq_zero {A₀ : Matrix (Fin n) (Fin n) 𝕜}
    {B₀ : Matrix (Fin n) (Fin m) 𝕜} {κ : Fin m → ℕ} (hκ₀ : kroneckerIndices A₀ B₀ = κ)
    (hsum : ∑ j, κ j = n) (i j : Fin m) (l : Fin (κ j))
    (hge : κ i < (l : ℕ) ∨ ((l : ℕ) = κ i ∧ i ≤ j)) :
    ((kroneckerFrame A₀ B₀ κ hsum)⁻¹ *ᵥ (A₀ ^ (κ i) *ᵥ B₀.col i))
      (blockFinEquiv κ hsum ⟨j, l⟩) = 0 := by
  subst hκ₀; rw [show kroneckerFrame A₀ B₀ (kroneckerIndices A₀ B₀) hsum =
    kroneckerBasisMatrix A₀ B₀ hsum from by rw [kroneckerBasisMatrix_def]; rfl]
  exact inv_kroneckerBasisMatrix_mulVec_apply_eq_zero A₀ B₀ hsum i j l hge

private noncomputable def kroneckerCoords (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) (i : Fin m) :
    Fin n → 𝕜 := (kroneckerFrame A₀ B₀ κ hsum)⁻¹ *ᵥ (A₀ ^ (κ i) *ᵥ B₀.col i)

private noncomputable def kroneckerAlpha (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) (j i : Fin m) : 𝕜 :=
  if h : κ i < κ j then kroneckerCoords A₀ B₀ κ hsum i (blockFinEquiv κ hsum ⟨j, ⟨κ i, h⟩⟩) else 0

private noncomputable def kroneckerU (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) :
    Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun j i ↦ if j = i then 1 else if j < i then -kroneckerAlpha A₀ B₀ κ hsum j i else 0

private lemma isUpperUnitriangular_kroneckerU (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) :
    (kroneckerU A₀ B₀ κ hsum).IsUpperUnitriangular := by
  rw [isUpperUnitriangular_def]; refine ⟨fun j i hij ↦ ?_, fun i ↦ by simp [kroneckerU]⟩
  change i < j at hij; simp [kroneckerU, hij.ne', hij.not_gt]

private lemma col_Btilde_eq {A₀ : Matrix (Fin n) (Fin n) 𝕜} {B₀ : Matrix (Fin n) (Fin m) 𝕜}
    {κ : Fin m → ℕ} (hκ₀ : kroneckerIndices A₀ B₀ = κ) (hsum : ∑ j, κ j = n) (i : Fin m) :
    (B₀ * kroneckerU A₀ B₀ κ hsum).col i =
      B₀.col i - ∑ j : Fin m, kroneckerAlpha A₀ B₀ κ hsum j i • B₀.col j := by
  have hα (j : Fin m) (hij : i ≤ j) : kroneckerAlpha A₀ B₀ κ hsum j i = 0 := by
    dsimp only [kroneckerAlpha]; split_ifs with h
    · exact inv_kroneckerFrame_mulVec_apply_eq_zero hκ₀ hsum i j ⟨κ i, h⟩ (Or.inr ⟨rfl, hij⟩)
    · rfl
  have hU (j : Fin m) : kroneckerU A₀ B₀ κ hsum j i =
      (if j = i then 1 else 0) - kroneckerAlpha A₀ B₀ κ hsum j i := by
    dsimp only [kroneckerU, Matrix.of_apply]; rcases lt_trichotomy j i with hji | rfl | hij
    · simp [hji.ne, hji]
    · simp [hα j le_rfl]
    · simp [hij.ne', hij.not_gt, hα j hij.le]
  ext r; simp only [col_apply, Matrix.mul_apply, hU, mul_sub, Finset.sum_sub_distrib, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact congrArg₂ (· - ·) (by simp [mul_ite]) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

private noncomputable def kroneckerBeta (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n)
    (i j : Fin m) (r : ℕ) : 𝕜 :=
  if h : r < κ i ∧ r < κ j then
    kroneckerCoords A₀ B₀ κ hsum i (blockFinEquiv κ hsum ⟨j, ⟨r, h.2⟩⟩) else 0

private noncomputable def kroneckerBetaTilde (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n)
    (i μ : Fin m) (r : ℕ) : 𝕜 :=
  ∑ j : Fin m, kroneckerBeta A₀ B₀ κ hsum i j r * (kroneckerU A₀ B₀ κ hsum)⁻¹ μ j

private noncomputable def kroneckerGamma (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n)
    (i : Fin m) (r : ℕ) : Fin n → 𝕜 :=
  ∑ j : Fin m, kroneckerBetaTilde A₀ B₀ κ hsum i j r • (B₀ * kroneckerU A₀ B₀ κ hsum).col j

private lemma pow_mulVec_col_split {A₀ : Matrix (Fin n) (Fin n) 𝕜}
    {B₀ : Matrix (Fin n) (Fin m) 𝕜} {κ : Fin m → ℕ}
    (hκ₀ : kroneckerIndices A₀ B₀ = κ) (hsum : ∑ j, κ j = n) (i j : Fin m) :
    (∑ l : Fin (κ j), kroneckerCoords A₀ B₀ κ hsum i (blockFinEquiv κ hsum ⟨j, l⟩) •
        (A₀ ^ (l : ℕ) *ᵥ B₀.col j)) =
      kroneckerAlpha A₀ B₀ κ hsum j i • (A₀ ^ (κ i) *ᵥ B₀.col j) +
        ∑ r ∈ Finset.range (κ i), kroneckerBeta A₀ B₀ κ hsum i j r • (A₀ ^ r *ᵥ B₀.col j) := by
  let g : ℕ → Fin n → 𝕜 := fun r ↦ if hr : r < κ j then
    kroneckerCoords A₀ B₀ κ hsum i (blockFinEquiv κ hsum ⟨j, ⟨r, hr⟩⟩) • (A₀ ^ r *ᵥ B₀.col j)
    else 0
  have hL : (∑ l : Fin (κ j), kroneckerCoords A₀ B₀ κ hsum i (blockFinEquiv κ hsum ⟨j, l⟩) •
      (A₀ ^ (l : ℕ) *ᵥ B₀.col j)) = ∑ r ∈ Finset.range (κ j), g r := by
    rw [← Fin.sum_univ_eq_sum_range g]; exact Finset.sum_congr rfl fun l _ ↦ by simp [g, l.isLt]
  have hg_lt (r : ℕ) (hr : r < κ i) : g r =
      kroneckerBeta A₀ B₀ κ hsum i j r • (A₀ ^ r *ᵥ B₀.col j) := by
    dsimp only [g, kroneckerBeta]; split_ifs with h1 h2 <;> simp_all
  have hg_gt (r : ℕ) (hr : κ i < r) : g r = 0 := by
    dsimp only [g, kroneckerCoords]; split_ifs with hrj
    · rw [inv_kroneckerFrame_mulVec_apply_eq_zero hκ₀ hsum i j ⟨r, hrj⟩ (Or.inl hr), zero_smul]
    · rfl
  rw [hL]; by_cases hjk : κ i < κ j
  · rw [← Finset.sum_subset (Finset.range_mono (by omega : κ i + 1 ≤ κ j)) fun r _ hnr ↦
        hg_gt r (by rw [Finset.mem_range, not_lt] at hnr; omega), Finset.sum_range_succ, add_comm]
    exact congrArg₂ (· + ·) (by simp [g, kroneckerAlpha, hjk])
      (Finset.sum_congr rfl fun r hr ↦ hg_lt r (Finset.mem_range.mp hr))
  · rw [show kroneckerAlpha A₀ B₀ κ hsum j i = 0 by simp [kroneckerAlpha, hjk],
      zero_smul, zero_add, ← Finset.sum_subset (Finset.range_mono (not_lt.mp hjk))
        fun r _ hnr ↦ by rw [Finset.mem_range, not_lt] at hnr; simp [kroneckerBeta, hnr]]
    exact Finset.sum_congr rfl fun r hr ↦
      hg_lt r (lt_of_lt_of_le (Finset.mem_range.mp hr) (not_lt.mp hjk))

private lemma pow_mulVec_col_Btilde {A₀ : Matrix (Fin n) (Fin n) 𝕜}
    {B₀ : Matrix (Fin n) (Fin m) 𝕜} {κ : Fin m → ℕ}
    (hκ₀ : kroneckerIndices A₀ B₀ = κ) (hsum : ∑ j, κ j = n) (i : Fin m) :
    A₀ ^ (κ i) *ᵥ (B₀ * kroneckerU A₀ B₀ κ hsum).col i =
      ∑ r ∈ Finset.range (κ i), A₀ ^ r *ᵥ kroneckerGamma A₀ B₀ κ hsum i r := by
  let K₀ := kroneckerFrame A₀ B₀ κ hsum; let e := blockFinEquiv κ hsum
  have hK₀ : IsUnit K₀.det := (det_kroneckerFrame_ne_zero hκ₀ hsum).isUnit
  have hexp : A₀ ^ (κ i) *ᵥ B₀.col i = ∑ j : Fin m, ∑ l : Fin (κ j),
      kroneckerCoords A₀ B₀ κ hsum i (e ⟨j, l⟩) • (A₀ ^ (l : ℕ) *ᵥ B₀.col j) := by
    rw [show A₀ ^ (κ i) *ᵥ B₀.col i = K₀ *ᵥ kroneckerCoords A₀ B₀ κ hsum i by
        dsimp only [kroneckerCoords]; rw [mulVec_mulVec, mul_nonsing_inv K₀ hK₀, one_mulVec],
      show K₀ *ᵥ kroneckerCoords A₀ B₀ κ hsum i = ∑ p : Fin n,
        kroneckerCoords A₀ B₀ κ hsum i p • K₀.col p by ext r; simp [Matrix.mulVec, dotProduct,
        mul_comm],
      ← Equiv.sum_comp e, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show K₀.col (e ⟨j, l⟩) = A₀ ^ (l : ℕ) *ᵥ B₀.col j by
      ext r; change (A₀ ^ ((e.symm (e ⟨j, l⟩)).2 : ℕ) *ᵥ B₀.col (e.symm (e ⟨j, l⟩)).1) r = _
      rw [e.symm_apply_apply]]
  rw [show (A₀ ^ (κ i) *ᵥ (B₀ * kroneckerU A₀ B₀ κ hsum).col i) = ∑ r ∈ Finset.range (κ i),
      A₀ ^ r *ᵥ (∑ j : Fin m, kroneckerBeta A₀ B₀ κ hsum i j r • B₀.col j) by
    rw [col_Btilde_eq hκ₀ hsum i, mulVec_sub, hexp]; dsimp only [e]
    simp_rw [pow_mulVec_col_split hκ₀ hsum i]
    rw [Finset.sum_add_distrib, show (∑ j : Fin m, kroneckerAlpha A₀ B₀ κ hsum j i •
        (A₀ ^ (κ i) *ᵥ B₀.col j)) = A₀ ^ (κ i) *ᵥ ∑ j : Fin m,
        kroneckerAlpha A₀ B₀ κ hsum j i • B₀.col j from by
      rw [mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mulVec_smul _ _ _).symm,
      add_sub_cancel_left, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mulVec_smul _ _ _).symm]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg ((A₀ ^ r) *ᵥ ·) ?_
  have hB_eq (j : Fin m) : B₀.col j = ∑ μ : Fin m,
      (kroneckerU A₀ B₀ κ hsum)⁻¹ μ j • (B₀ * kroneckerU A₀ B₀ κ hsum).col μ := by
    have hU := (isUpperUnitriangular_kroneckerU A₀ B₀ κ hsum).isUnit_det
    conv_lhs => rw [show B₀ = (B₀ * kroneckerU A₀ B₀ κ hsum) * (kroneckerU A₀ B₀ κ hsum)⁻¹
      from by rw [Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.mul_one]]
    rw [col_mul_eq]
  calc ∑ j : Fin m, kroneckerBeta A₀ B₀ κ hsum i j r • B₀.col j
      = ∑ j : Fin m, ∑ μ : Fin m, (kroneckerBeta A₀ B₀ κ hsum i j r *
          (kroneckerU A₀ B₀ κ hsum)⁻¹ μ j) • (B₀ * kroneckerU A₀ B₀ κ hsum).col μ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hB_eq j, Finset.smul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ smul_smul _ _ _
    _ = kroneckerGamma A₀ B₀ κ hsum i r := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ ↦ by rw [← Finset.sum_smul]; rfl

private noncomputable def kroneckerVec (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n)
    (i : Fin m) (l : ℕ) : Fin n → 𝕜 :=
  A₀ ^ l *ᵥ (B₀ * kroneckerU A₀ B₀ κ hsum).col i -
    ∑ μ ∈ Finset.range l, A₀ ^ (l - 1 - μ) *ᵥ kroneckerGamma A₀ B₀ κ hsum i (κ i - 1 - μ)

private lemma mulVec_kroneckerVec_succ (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) (i : Fin m) (l : ℕ) :
    A₀ *ᵥ kroneckerVec A₀ B₀ κ hsum i l =
      kroneckerVec A₀ B₀ κ hsum i (l + 1) + kroneckerGamma A₀ B₀ κ hsum i (κ i - 1 - l) := by
  dsimp only [kroneckerVec]
  rw [mulVec_sub, mulVec_mulVec, ← pow_succ', mulVec_sum, Finset.sum_range_succ,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec, show ∑ μ ∈ Finset.range l, A₀ *ᵥ
      (A₀ ^ (l - 1 - μ) *ᵥ kroneckerGamma A₀ B₀ κ hsum i (κ i - 1 - μ)) = ∑ μ ∈ Finset.range l,
      A₀ ^ (l - μ) *ᵥ kroneckerGamma A₀ B₀ κ hsum i (κ i - 1 - μ) from Finset.sum_congr rfl
      fun μ hμ ↦ by rw [mulVec_mulVec, ← pow_succ',
        show l - 1 - μ + 1 = l - μ by have := Finset.mem_range.mp hμ; omega],
    sub_add_eq_sub_sub, sub_add_cancel]

private lemma mulVec_kroneckerVec_pred {A₀ : Matrix (Fin n) (Fin n) 𝕜}
    {B₀ : Matrix (Fin n) (Fin m) 𝕜} {κ : Fin m → ℕ}
    (hκ₀ : kroneckerIndices A₀ B₀ = κ) (hsum : ∑ j, κ j = n)
    {i : Fin m} {l : ℕ} (hl : l + 1 = κ i) :
    A₀ *ᵥ kroneckerVec A₀ B₀ κ hsum i l = kroneckerGamma A₀ B₀ κ hsum i 0 := by
  rw [mulVec_kroneckerVec_succ, hl, show kroneckerVec A₀ B₀ κ hsum i (κ i) = 0 by
      dsimp only [kroneckerVec]
      rw [Finset.sum_range_reflect (fun r ↦ A₀ ^ r *ᵥ kroneckerGamma A₀ B₀ κ hsum i r) (κ i),
        pow_mulVec_col_Btilde hκ₀ hsum i, sub_self],
    zero_add, show κ i - 1 - l = 0 by omega]

private noncomputable def kroneckerT1 (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  let e := blockFinEquiv κ hsum
  Matrix.of fun r c ↦ kroneckerVec A₀ B₀ κ hsum (e.symm c).1 ((e.symm c).2 : ℕ) r

private lemma kroneckerT1_mulVec_single (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n)
    (p : Σ j : Fin m, Fin (κ j)) :
    kroneckerT1 A₀ B₀ κ hsum *ᵥ Pi.single (blockFinEquiv κ hsum p) 1 =
      kroneckerVec A₀ B₀ κ hsum p.1 (p.2 : ℕ) := by
  let e := blockFinEquiv κ hsum
  ext r; rw [mulVec_single_one, col_apply]
  change kroneckerVec A₀ B₀ κ hsum (e.symm (e p)).1 ((e.symm (e p)).2 : ℕ) r = _
  rw [e.symm_apply_apply]

private lemma det_kroneckerT1_ne_zero {A₀ : Matrix (Fin n) (Fin n) 𝕜}
    {B₀ : Matrix (Fin n) (Fin m) 𝕜} {κ : Fin m → ℕ}
    (hκ₀ : kroneckerIndices A₀ B₀ = κ) (hsum : ∑ j, κ j = n) :
    (kroneckerT1 A₀ B₀ κ hsum).det ≠ 0 := by
  let U := kroneckerU A₀ B₀ κ hsum
  let Btilde := B₀ * U
  let v : (Σ j : Fin m, Fin (κ j)) → (Fin n → 𝕜) :=
    fun p ↦ kroneckerVec A₀ B₀ κ hsum p.1 (p.2 : ℕ)
  let X : Submodule 𝕜 (Fin n → 𝕜) := Submodule.span 𝕜 (Set.range v)
  have hBtilde : ∀ j : Fin m, Btilde.col j ∈ X := fun j ↦ by
    by_cases hj : 0 < κ j
    · rw [show Btilde.col j = v ⟨j, ⟨0, hj⟩⟩ by simp [v, kroneckerVec, Btilde, U]]
      exact Submodule.subset_span ⟨⟨j, ⟨0, hj⟩⟩, rfl⟩
    · have h0 : Btilde.col j = 0 := by
        simpa [Nat.eq_zero_of_not_pos hj] using pow_mulVec_col_Btilde hκ₀ hsum j
      rw [h0]; exact Submodule.zero_mem _
  have hgamma (i r) : kroneckerGamma A₀ B₀ κ hsum i r ∈ X :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hBtilde j)
  have hB (j : Fin m) : B₀.col j ∈ X := by
    have hU := (isUpperUnitriangular_kroneckerU A₀ B₀ κ hsum).isUnit_det
    rw [show B₀ = Btilde * U⁻¹ from by
      dsimp only [Btilde]; rw [Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.mul_one], col_mul_eq]
    exact Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (hBtilde μ)
  have hAinv : Submodule.map A₀.mulVecLin X ≤ X := by
    rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨⟨i, l⟩, rfl⟩, rfl⟩
    change A₀ *ᵥ kroneckerVec A₀ B₀ κ hsum i (l : ℕ) ∈ X
    by_cases hl : (l : ℕ) + 1 < κ i
    · rw [mulVec_kroneckerVec_succ]
      exact add_mem (Submodule.subset_span ⟨⟨i, ⟨(l : ℕ) + 1, hl⟩⟩, rfl⟩) (hgamma i _)
    · rw [mulVec_kroneckerVec_pred hκ₀ hsum (by have := l.isLt; omega)]; exact hgamma i 0
  have hpowB (k : ℕ) (j : Fin m) : A₀ ^ k *ᵥ B₀.col j ∈ X := by
    induction k with
    | zero => simpa using hB j
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hAinv ⟨_, ih, rfl⟩
  have hreach : reachableSubmodule A₀ B₀ ≤ X := by
    rw [reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨w, rfl⟩
    rw [show (A₀ ^ k * B₀).mulVecLin w = ∑ j : Fin m, w j • (A₀ ^ k *ᵥ B₀.col j) by
      ext r; simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, col_apply]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hpowB k j)
  have hctrl : IsControllable A₀ B₀ := by
    rw [← sum_kroneckerIndices_eq_iff_isControllable, hκ₀, hsum]
  have hli : LinearIndependent 𝕜 v := linearIndependent_of_top_le_span_of_card_eq_finrank
    ((isControllable_iff.mp hctrl) ▸ hreach) (by
      rw [Fintype.card_sigma, Module.finrank_fin_fun]; simpa [Fintype.card_fin] using hsum)
  let e := blockFinEquiv κ hsum
  have hcomp : (kroneckerT1 A₀ B₀ κ hsum).col ∘ e = v := by
    ext p r; change kroneckerVec A₀ B₀ κ hsum (e.symm (e p)).1 ((e.symm (e p)).2 : ℕ) r = v p r
    rw [e.symm_apply_apply]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp
    ((linearIndependent_equiv e).mp (hcomp ▸ hli)))).ne_zero

private noncomputable def kroneckerFTilde (A₀ : Matrix (Fin n) (Fin n) 𝕜)
    (B₀ : Matrix (Fin n) (Fin m) 𝕜) (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  let e := blockFinEquiv κ hsum
  Matrix.of fun j c ↦
    kroneckerBetaTilde A₀ B₀ κ hsum (e.symm c).1 j (κ (e.symm c).1 - 1 - ((e.symm c).2 : ℕ))

private lemma fh_eqs_pointwise {A₀ : Matrix (Fin n) (Fin n) 𝕜}
    {B₀ : Matrix (Fin n) (Fin m) 𝕜} {κ : Fin m → ℕ}
    (hκ₀ : kroneckerIndices A₀ B₀ = κ) (hsum : ∑ j, κ j = n) :
    let T₁ := kroneckerT1 A₀ B₀ κ hsum
    let U := kroneckerU A₀ B₀ κ hsum
    let F := kroneckerFTilde A₀ B₀ κ hsum * T₁⁻¹
    (T₁⁻¹ * A₀ - brunovskyBlockA κ hsum * T₁⁻¹ = brunovskyBlockB κ hsum * F) ∧
      (T₁⁻¹ * B₀ = brunovskyBlockB κ hsum * U⁻¹) := by
  intro T₁ U F; let Btilde := B₀ * U; let Ftilde := kroneckerFTilde A₀ B₀ κ hsum
  let Aκ : Matrix (Fin n) (Fin n) 𝕜 := brunovskyBlockA κ hsum
  let Bκ : Matrix (Fin n) (Fin m) 𝕜 := brunovskyBlockB κ hsum
  let e := blockFinEquiv κ hsum
  have hT₁_unit : IsUnit T₁.det := (det_kroneckerT1_ne_zero hκ₀ hsum).isUnit
  have hU_unit : IsUnit U.det := (isUpperUnitriangular_kroneckerU A₀ B₀ κ hsum).isUnit_det
  have hT₁B : T₁ * Bκ = Btilde := by
    ext r j; rw [← col_apply (T₁ * Bκ) j r, ← col_apply Btilde j r, show (T₁ * Bκ).col j =
      T₁ *ᵥ Bκ.col j by ext s; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]]
    by_cases hj : 0 < κ j
    · rw [brunovskyBlockB_col_of_pos κ hsum hj, kroneckerT1_mulVec_single]
      simp [kroneckerVec, Btilde, U]
    · have hB0 : Btilde.col j = 0 := by
        simpa [Nat.eq_zero_of_not_pos hj] using pow_mulVec_col_Btilde hκ₀ hsum j
      rw [brunovskyBlockB_col_of_eq_zero κ hsum (Nat.eq_zero_of_not_pos hj), mulVec_zero, hB0]
  have hAT₁ : A₀ * T₁ - T₁ * Aκ = Btilde * Ftilde := by
    ext r c; obtain ⟨⟨i, l⟩, rfl⟩ := e.surjective c
    rw [← col_apply (A₀ * T₁ - T₁ * Aκ) (e ⟨i, l⟩) r, ← col_apply (Btilde * Ftilde) (e ⟨i, l⟩) r,
      ← mulVec_single_one (A₀ * T₁ - T₁ * Aκ), ← mulVec_single_one (Btilde * Ftilde)]
    refine congrFun ?_ r
    rw [show (Btilde * Ftilde) *ᵥ Pi.single (e ⟨i, l⟩) 1 =
        kroneckerGamma A₀ B₀ κ hsum i (κ i - 1 - (l : ℕ)) by
      rw [mulVec_single_one, col_mul_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change kroneckerBetaTilde A₀ B₀ κ hsum (e.symm (e ⟨i, l⟩)).1 j
        (κ (e.symm (e ⟨i, l⟩)).1 - 1 - ((e.symm (e ⟨i, l⟩)).2 : ℕ)) • Btilde.col j = _
      rw [e.symm_apply_apply]]
    simp only [sub_mulVec, ← mulVec_mulVec]
    rw [kroneckerT1_mulVec_single A₀ B₀ κ hsum ⟨i, l⟩, brunovskyBlockA_mulVec_single]
    by_cases hl : (l : ℕ) + 1 < κ i
    · simp only [hl, ↓reduceDIte]
      rw [kroneckerT1_mulVec_single, mulVec_kroneckerVec_succ, add_sub_cancel_left]
    · simp only [hl, ↓reduceDIte, mulVec_zero, sub_zero]
      rw [mulVec_kroneckerVec_pred hκ₀ hsum (by have := l.isLt; omega),
        show κ i - 1 - (l : ℕ) = 0 by omega]
  refine ⟨?_, ?_⟩
  · have hmul := congrArg (fun M ↦ T₁⁻¹ * M * T₁⁻¹) hAT₁
    rwa [show T₁⁻¹ * (A₀ * T₁ - T₁ * Aκ) * T₁⁻¹ = T₁⁻¹ * A₀ - Aκ * T₁⁻¹ by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv T₁ hT₁_unit,
          Matrix.mul_one]
        rw [← Matrix.mul_assoc T₁⁻¹ T₁, nonsing_inv_mul T₁ hT₁_unit, Matrix.one_mul],
      show T₁⁻¹ * (Btilde * Ftilde) * T₁⁻¹ = Bκ * F by
        rw [← hT₁B]; simp only [F, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc T₁⁻¹ T₁, nonsing_inv_mul T₁ hT₁_unit, Matrix.one_mul]] at hmul
  · rw [show B₀ = T₁ * Bκ * U⁻¹ by
        rw [hT₁B]; dsimp only [Btilde]; rw [Matrix.mul_assoc, mul_nonsing_inv U hU_unit,
          Matrix.mul_one],
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul T₁ hT₁_unit, Matrix.one_mul]

end PointwiseHelpers

section ContinuityHelpers
variable {P 𝕜 : Type*} [TopologicalSpace P] [Field 𝕜] [TopologicalSpace 𝕜]
  [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] {m n : ℕ}

private lemma continuous_kroneckerCoords {A : P → Matrix (Fin n) (Fin n) 𝕜}
    {B : P → Matrix (Fin n) (Fin m) 𝕜} (hA : Continuous A) (hB : Continuous B)
    {κ : Fin m → ℕ} (hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ) (hsum : ∑ j, κ j = n)
    (i : Fin m) : Continuous fun θ ↦ kroneckerCoords (A θ) (B θ) κ hsum i := by
  let e := blockFinEquiv κ hsum
  exact (continuous_solve_of_det_ne_zero (continuous_matrix fun r c ↦ (continuous_apply r).comp
      ((hA.pow ((e.symm c).2 : ℕ)).matrix_mulVec (continuous_pi fun s ↦
        (continuous_apply ((e.symm c).1)).comp ((continuous_apply s).comp hB))))
    ((hA.pow (κ i)).matrix_mulVec (continuous_pi fun s ↦
      (continuous_apply i).comp ((continuous_apply s).comp hB)))
    fun θ ↦ det_kroneckerFrame_ne_zero (hκ θ) hsum).1

private lemma continuous_kroneckerU {A : P → Matrix (Fin n) (Fin n) 𝕜}
    {B : P → Matrix (Fin n) (Fin m) 𝕜} (hA : Continuous A) (hB : Continuous B)
    {κ : Fin m → ℕ} (hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ) (hsum : ∑ j, κ j = n) :
    Continuous fun θ ↦ kroneckerU (A θ) (B θ) κ hsum := by
  refine continuous_matrix fun j i ↦ ?_; dsimp only [kroneckerU, Matrix.of_apply, kroneckerAlpha]
  split_ifs <;> try exact continuous_const
  exact ((continuous_apply _).comp (continuous_kroneckerCoords hA hB hκ hsum i)).neg

private lemma continuous_kroneckerBetaTilde {A : P → Matrix (Fin n) (Fin n) 𝕜}
    {B : P → Matrix (Fin n) (Fin m) 𝕜} (hA : Continuous A) (hB : Continuous B)
    {κ : Fin m → ℕ} (hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ) (hsum : ∑ j, κ j = n)
    (i μ : Fin m) (r : ℕ) : Continuous fun θ ↦ kroneckerBetaTilde (A θ) (B θ) κ hsum i μ r := by
  have hUinv : Continuous fun θ ↦ (kroneckerU (A θ) (B θ) κ hsum)⁻¹ :=
    continuous_inv_of_det_ne_zero (continuous_kroneckerU hA hB hκ hsum) fun θ ↦ by
      rw [(isUpperUnitriangular_kroneckerU (A θ) (B θ) κ hsum).det_eq_one]; exact one_ne_zero
  refine continuous_finsetSum Finset.univ fun j _ ↦ Continuous.mul ?_
    ((continuous_apply j).comp ((continuous_apply μ).comp hUinv))
  dsimp only [kroneckerBeta]; split_ifs
  · exact (continuous_apply _).comp (continuous_kroneckerCoords hA hB hκ hsum i)
  · exact continuous_const

private lemma continuous_kroneckerT1_and_FTilde {A : P → Matrix (Fin n) (Fin n) 𝕜}
    {B : P → Matrix (Fin n) (Fin m) 𝕜} (hA : Continuous A) (hB : Continuous B)
    {κ : Fin m → ℕ} (hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ) (hsum : ∑ j, κ j = n) :
    Continuous (fun θ ↦ kroneckerT1 (A θ) (B θ) κ hsum) ∧
      Continuous (fun θ ↦ kroneckerFTilde (A θ) (B θ) κ hsum) := by
  let e := blockFinEquiv κ hsum
  have hcol (j : Fin m) : Continuous fun θ ↦ (B θ * kroneckerU (A θ) (B θ) κ hsum).col j :=
    continuous_pi fun s ↦ (continuous_apply j).comp
      ((continuous_apply s).comp (hB.matrix_mul (continuous_kroneckerU hA hB hκ hsum)))
  have hvec (i : Fin m) (l : ℕ) : Continuous fun θ ↦ kroneckerVec (A θ) (B θ) κ hsum i l :=
    ((hA.pow l).matrix_mulVec (hcol i)).sub (continuous_finsetSum (Finset.range l) fun μ _ ↦
      (hA.pow (l - 1 - μ)).matrix_mulVec (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_kroneckerBetaTilde hA hB hκ hsum i j (κ i - 1 - μ)).smul (hcol j)))
  exact ⟨continuous_matrix fun r c ↦ (continuous_apply r).comp (hvec (e.symm c).1 (e.symm c).2),
    continuous_matrix fun j c ↦ continuous_kroneckerBetaTilde hA hB hκ hsum (e.symm c).1 j
      (κ (e.symm c).1 - 1 - ((e.symm c).2 : ℕ))⟩

end ContinuityHelpers

end FixedFrameConstruction

/-! ### 3. Main theorems (`thm:brunovsky-cont` and specializations) -/

section MainTheorems

/-- **Parameter-dependent Brunovsky canonical form.** If
`(A, B) ∈ C(P, Mₙ(𝕜)) × C(P, M_{n×m}(𝕜))` has constant Kronecker indices `κ` everywhere on `P`
satisfying `∑ i, κ i = n`, then `(A, B)` is restricted feedback equivalent on `P` to the constant
Brunovsky canonical pair `(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)`. -/
theorem restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq
    {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    (A : C(P, Matrix (Fin n) (Fin n) 𝕜)) (B : C(P, Matrix (Fin n) (Fin m) 𝕜))
    {κ : Fin m → ℕ} (hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ) (hsum : ∑ i, κ i = n) :
    RestrictedFeedbackEquiv A B
      (ContinuousMap.const P (brunovskyBlockA (𝕜 := 𝕜) κ hsum))
      (ContinuousMap.const P (brunovskyBlockB (𝕜 := 𝕜) κ hsum)) := by
  let T₁ := fun θ ↦ kroneckerT1 (A θ) (B θ) κ hsum
  obtain ⟨hT₁_cont, hFtilde_cont⟩ :=
    continuous_kroneckerT1_and_FTilde A.continuous B.continuous hκ hsum
  have hT₁_det : ∀ θ, (T₁ θ).det ≠ 0 := fun θ ↦ det_kroneckerT1_ne_zero (hκ θ) hsum
  have hT_cont : Continuous (fun θ ↦ (T₁ θ)⁻¹) := continuous_inv_of_det_ne_zero hT₁_cont hT₁_det
  have hU_tri : ∀ θ, (kroneckerU (A θ) (B θ) κ hsum).IsUpperUnitriangular :=
    fun θ ↦ isUpperUnitriangular_kroneckerU (A θ) (B θ) κ hsum
  exact (restrictedFeedbackEquiv_iff_eq A B _ _).mpr ⟨_, _, _, ⟨hT_cont,
    hFtilde_cont.matrix_mul hT_cont, continuous_inv_of_det_ne_zero
      (continuous_kroneckerU A.continuous B.continuous hκ hsum)
      fun θ ↦ by rw [(hU_tri θ).det_eq_one]; exact one_ne_zero,
    fun θ ↦ by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero (hT₁_det θ),
    fun θ ↦ (hU_tri θ).inv⟩,
    fun θ ↦ (fh_eqs_pointwise (hκ θ) hsum).1, fun θ ↦ (fh_eqs_pointwise (hκ θ) hsum).2⟩

/-- **Jordan-arc specialization of the parameter-dependent Brunovsky canonical form.** On a planar
Jordan arc `K ⊂ ℂ`, every continuous complex matrix pair `(A, B)` with constant Kronecker indices
`κ` summing to `n` is restricted feedback equivalent on `K` to
`(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)`, with compact-image witness `(T, F, S)`. -/
theorem restrictedFeedbackEquiv_brunovskyBlock_of_isJordanArc
    {K : Set ℂ} (hK : Complex.IsJordanArc K) {n m : ℕ}
    (A : C(K, Matrix (Fin n) (Fin n) ℂ)) (B : C(K, Matrix (Fin n) (Fin m) ℂ))
    {κ : Fin m → ℕ} (hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ) (hsum : ∑ i, κ i = n) :
    RestrictedFeedbackEquiv A B (ContinuousMap.const K (brunovskyBlockA (𝕜 := ℂ) κ hsum))
      (ContinuousMap.const K (brunovskyBlockB (𝕜 := ℂ) κ hsum)) ∧
      ∃ g : RestrictedFeedback K n m ℂ,
        g • (A, B) = (ContinuousMap.const K (brunovskyBlockA (𝕜 := ℂ) κ hsum),
          ContinuousMap.const K (brunovskyBlockB (𝕜 := ℂ) κ hsum)) ∧
        IsCompact (Set.range (RestrictedFeedback.toT g)) ∧
        IsCompact (Set.range (RestrictedFeedback.toF g)) ∧
        IsCompact (Set.range (RestrictedFeedback.toS g)) := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨g, hg⟩ := restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq A B hκ hsum
  exact ⟨⟨g, hg⟩, g, hg, isCompact_range (RestrictedFeedback.continuous_toT g),
    isCompact_range (RestrictedFeedback.continuous_toF g),
    isCompact_range (RestrictedFeedback.continuous_toS g)⟩

/-- **Pointwise controllable variant with fixed `κ`.** Over a nonempty parameter space `P`, if
`(A, B)` is pointwise controllable and has constant Kronecker indices `κ`, then `∑ i, κ i = n` and
`(A, B)` is restricted feedback equivalent to `(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)`.
-/
theorem restrictedFeedbackEquiv_brunovskyBlock_of_isControllable_of_eq
    {P : Type*} [TopologicalSpace P] (hP : Nonempty P) {n m : ℕ} {𝕜 : Type*}
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    (A : C(P, Matrix (Fin n) (Fin n) 𝕜)) (B : C(P, Matrix (Fin n) (Fin m) 𝕜))
    {κ : Fin m → ℕ} (hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ)
    (hctrl : ∀ θ, IsControllable (A θ) (B θ)) :
    ∃ hsum : ∑ i, κ i = n, RestrictedFeedbackEquiv A B
      (ContinuousMap.const P (brunovskyBlockA (𝕜 := 𝕜) κ hsum))
      (ContinuousMap.const P (brunovskyBlockB (𝕜 := 𝕜) κ hsum)) := by
  obtain ⟨θ₀⟩ := hP
  have hsum : ∑ i, κ i = n := by
    rw [← hκ θ₀]; exact (sum_kroneckerIndices_eq_iff_isControllable (A θ₀) (B θ₀)).mpr (hctrl θ₀)
  exact ⟨hsum, restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq A B hκ hsum⟩

/-- **Pointwise controllable Brunovsky form.** When `Nonempty P ∨ n = 0`, any pointwise controllable
continuous pair `(A, B)` with parameter-independent Kronecker indices admits `κ` with
`∑ i, κ i = n` such that `kroneckerIndices (A θ) (B θ) = κ` everywhere and `(A, B)` is restricted
feedback equivalent to `(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)`. -/
theorem restrictedFeedbackEquiv_brunovskyBlock_of_isControllable
    {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    (A : C(P, Matrix (Fin n) (Fin n) 𝕜)) (B : C(P, Matrix (Fin n) (Fin m) 𝕜))
    (hP : Nonempty P ∨ n = 0)
    (hconst : ∀ θ₁ θ₂, kroneckerIndices (A θ₁) (B θ₁) = kroneckerIndices (A θ₂) (B θ₂))
    (hctrl : ∀ θ, IsControllable (A θ) (B θ)) :
    ∃ (κ : Fin m → ℕ) (hsum : ∑ i, κ i = n),
      (∀ θ, kroneckerIndices (A θ) (B θ) = κ) ∧ RestrictedFeedbackEquiv A B
        (ContinuousMap.const P (brunovskyBlockA (𝕜 := 𝕜) κ hsum))
        (ContinuousMap.const P (brunovskyBlockB (𝕜 := 𝕜) κ hsum)) := by
  rcases hP with ⟨⟨θ₀⟩⟩ | rfl
  · exact ⟨_, (sum_kroneckerIndices_eq_iff_isControllable (A θ₀) (B θ₀)).mpr (hctrl θ₀),
      fun θ ↦ hconst θ θ₀, restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq A B
        (fun θ ↦ hconst θ θ₀) _⟩
  · have hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = fun _ ↦ 0 := fun θ ↦ by
      ext j; exact Nat.eq_zero_of_le_zero (kroneckerIndices_le (A θ) (B θ) j)
    exact ⟨_, by simp, hκ, restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq A B hκ _⟩

/-- **Jordan-arc pointwise controllable Brunovsky form.** On a planar Jordan arc `K ⊂ ℂ`
(automatically nonempty), any pointwise controllable continuous pair `(A, B)` with
parameter-independent Kronecker indices admits `κ` with `∑ i, κ i = n` such that
`kroneckerIndices (A θ) (B θ) = κ` everywhere and `(A, B)` is restricted feedback equivalent on `K`
to `(brunovskyBlockA κ hsum, brunovskyBlockB κ hsum)`. -/
theorem restrictedFeedbackEquiv_brunovskyBlock_of_isJordanArc_of_isControllable
    {K : Set ℂ} (hK : Complex.IsJordanArc K) {n m : ℕ}
    (A : C(K, Matrix (Fin n) (Fin n) ℂ)) (B : C(K, Matrix (Fin n) (Fin m) ℂ))
    (hconst : ∀ θ₁ θ₂, kroneckerIndices (A θ₁) (B θ₁) = kroneckerIndices (A θ₂) (B θ₂))
    (hctrl : ∀ θ, IsControllable (A θ) (B θ)) :
    ∃ (κ : Fin m → ℕ) (hsum : ∑ i, κ i = n),
      (∀ θ, kroneckerIndices (A θ) (B θ) = κ) ∧ RestrictedFeedbackEquiv A B
        (ContinuousMap.const K (brunovskyBlockA (𝕜 := ℂ) κ hsum))
        (ContinuousMap.const K (brunovskyBlockB (𝕜 := ℂ) κ hsum)) :=
  restrictedFeedbackEquiv_brunovskyBlock_of_isControllable A B
    (Or.inl hK.nonempty.to_subtype) hconst hctrl

end MainTheorems

/-! ### 4. Nontrivial witnesses and sharpness -/

section Witnesses

private lemma isKroneckerPivot_of_single {𝕜 : Type*} [Field 𝕜] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin m) 𝕜) {k : Fin n} {j : Fin m}
    (r : Fin n) (hvec : A ^ (k : ℕ) *ᵥ B.col j = Pi.single r 1)
    (hzero : ∀ q < toLex (k, j), (A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2) r = 0) :
    IsKroneckerPivot A B k j := by
  rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]; dsimp only [ofLex_toLex]; rw [hvec]
  intro hmem
  have h1 := (fun w hw ↦ Submodule.span_induction (by rintro _ ⟨q, hq, rfl⟩; exact hzero q hq) rfl
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ hx ↦ by simp [hx]) hw :
      ∀ w ∈ Submodule.span 𝕜 ((fun p : Lex (Fin n × Fin m) ↦
        A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) '' {q | q < toLex (k, j)}),
        (w : Fin n → 𝕜) r = 0) (Pi.single r 1) hmem
  simp at h1

private lemma kroneckerPivot_one_zero {𝕜 : Type*} [Field 𝕜] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin m) 𝕜) (hn : 1 < n) (hm : 0 < m)
    (hAB : A *ᵥ B.col ⟨0, hm⟩ = Pi.single ⟨1, hn⟩ 1) (hB : ∀ j, B ⟨1, hn⟩ j = 0) :
    IsKroneckerPivot A B ⟨1, hn⟩ ⟨0, hm⟩ :=
  isKroneckerPivot_of_single A B ⟨1, hn⟩ (by simpa using hAB) fun q hq ↦ by
    rw [Prod.Lex.lt_iff] at hq
    have hq1 : (ofLex q).1 = ⟨0, Nat.zero_lt_of_lt hn⟩ := Fin.ext <| hq.elim
      (fun h ↦ Nat.lt_one_iff.mp (Fin.lt_def.mp h))
      fun ⟨_, h⟩ ↦ absurd (Fin.lt_def.mp h) (Nat.not_lt_zero _)
    rw [hq1]; simp only [pow_zero, one_mulVec]; exact hB _

private lemma kroneckerIndices_fin_two_of_pivot {𝕜 : Type*} [Field 𝕜]
    {A : Matrix (Fin 2) (Fin 2) 𝕜} {B : Matrix (Fin 2) (Fin 2) 𝕜} :
    (2 ≤ kroneckerIndices A B 0 → kroneckerIndices A B = ![2, 0]) ∧
      (2 ≤ kroneckerIndices A B 1 → kroneckerIndices A B = ![0, 2]) := by
  have hsum_le : kroneckerIndices A B 0 + kroneckerIndices A B 1 ≤ 2 := by
    have h := sum_kroneckerIndices_eq_controllabilityRank A B; rw [Fin.sum_univ_two] at h
    have hle := controllabilityRank_le A B; rw [Fintype.card_fin] at hle; omega
  exact ⟨fun h ↦ by ext j; fin_cases j <;> simp <;> omega,
    fun h ↦ by ext j; fin_cases j <;> simp <;> omega⟩

private lemma kroneckerIndices_mixed_fin_two {𝕜 : Type*} [Field 𝕜] (t : 𝕜) :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if j = 1 then t else 0
    let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then t else 0
    kroneckerIndices A B = ![2, 0] := by
  intro A B
  exact kroneckerIndices_fin_two_of_pivot.1 <| (isKroneckerPivot_iff_val_lt A B 1 0).mp <|
    kroneckerPivot_one_zero A B (by omega) (by omega)
      (by ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct])
      fun j ↦ by fin_cases j <;> simp [B]

private lemma kroneckerIndices_nonDiag_fin_three {𝕜 : Type*} [Field 𝕜] (t : 𝕜) :
    let A : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of fun i j ↦
      if (i : ℕ) = (j : ℕ) + 1 then 1 else if (i : ℕ) ≤ 1 ∧ (j : ℕ) = 1 then t else 0
    let B : Matrix (Fin 3) (Fin 2) 𝕜 := Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then t
      else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 1 else 0
    kroneckerIndices A B = ![2, 1] := by
  intro A B
  have hpiv01 : IsKroneckerPivot A B 0 1 := by
    rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]
    dsimp only [ofLex_toLex, Fin.val_zero]; rw [pow_zero, one_mulVec]; intro hmem
    have h2 := (fun w hw ↦ Submodule.span_induction (by
      rintro _ ⟨q, hq, rfl⟩; rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
      have hq0 : q = toLex (0, 0) := ofLex.injective <| Prod.ext
        (Fin.ext <| hq.elim (fun h ↦ absurd h (Fin.not_lt_zero _)) fun ⟨h, _⟩ ↦ by simp [h])
        (Fin.ext <| hq.elim (fun h ↦ absurd h (Fin.not_lt_zero _))
          fun ⟨_, h⟩ ↦ Nat.lt_one_iff.mp (Fin.lt_def.mp h))
      rw [hq0]; dsimp only [ofLex_toLex, Fin.val_zero]; rw [pow_zero, one_mulVec]; simp [B])
      rfl (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ hx ↦ by simp [hx]) hw :
        ∀ w ∈ Submodule.span 𝕜 ((fun p : Lex (Fin 3 × Fin 2) ↦
          A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) '' {q | q < toLex (0, 1)}),
          (w : Fin 3 → 𝕜) 2 = 0) (B.col 1) hmem; simp [B] at h2
  have hk0 : 2 ≤ kroneckerIndices A B 0 := (isKroneckerPivot_iff_val_lt A B 1 0).mp <|
    kroneckerPivot_one_zero A B (by omega) (by omega) (by ext i; fin_cases i <;>
      simp [A, B, Matrix.mulVec, dotProduct]) fun j ↦ by fin_cases j <;> simp [B]
  have hk1 : 1 ≤ kroneckerIndices A B 1 := (isKroneckerPivot_iff_val_lt A B 0 1).mp hpiv01
  have hsum_le : kroneckerIndices A B 0 + kroneckerIndices A B 1 ≤ 3 := by
    have h := sum_kroneckerIndices_eq_controllabilityRank A B; rw [Fin.sum_univ_two] at h
    have hle := controllabilityRank_le A B; rw [Fintype.card_fin] at hle; omega
  ext j; fin_cases j <;> simp <;> omega

private lemma mixed_witness_build {P 𝕜 : Type*} [TopologicalSpace P] [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] (φ : C(P, 𝕜)) :
    let κ : Fin 2 → ℕ := ![2, 0]; let hsum : ∑ i, κ i = 2 := by norm_num [κ]
    ∃ (A B : C(P, Matrix (Fin 2) (Fin 2) 𝕜)),
      (∀ θ, A θ 0 1 = φ θ ∧ B θ 0 1 = φ θ) ∧ (∀ θ, kroneckerIndices (A θ) (B θ) = κ) ∧
      RestrictedFeedbackEquiv A B (ContinuousMap.const P (brunovskyBlockA (𝕜 := 𝕜) κ hsum))
        (ContinuousMap.const P (brunovskyBlockB (𝕜 := 𝕜) κ hsum)) := by
  intro κ hsum
  let A : C(P, Matrix (Fin 2) (Fin 2) 𝕜) :=
    ⟨fun θ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : 𝕜) else if j = 1 then φ θ else 0,
      continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;>
        first | exact continuous_const | exact φ.2⟩
  let B : C(P, Matrix (Fin 2) (Fin 2) 𝕜) :=
    ⟨fun θ ↦ Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (1 : 𝕜) else if i = 0 ∧ j = 1 then φ θ else 0,
      continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;>
        first | exact continuous_const | exact φ.2⟩
  have hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ := fun θ ↦ kroneckerIndices_mixed_fin_two (φ θ)
  exact ⟨A, B, fun θ ↦ ⟨rfl, rfl⟩, hκ,
    restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq A B hκ hsum⟩

/-- **Mixed `κ = ![2, 0]` witness on `Set.Icc (-1 : ℝ) 1`**: a genuinely parameter-varying
continuous pair `(A, B)` with `kroneckerIndices = ![2, 0]` (testing the `κ 1 = 0` branch) is
restricted feedback equivalent to `(brunovskyBlockA ![2, 0] _, brunovskyBlockB ![2, 0] _)`. -/
theorem brunovsky_witness_Icc_mixed :
    let P := Set.Icc (-1 : ℝ) 1; let κ : Fin 2 → ℕ := ![2, 0]
    let hsum : ∑ i, κ i = 2 := by norm_num [κ]
    ∃ (A B : C(P, Matrix (Fin 2) (Fin 2) ℝ)),
      (∀ θ, A θ 0 1 = (θ : ℝ) ∧ B θ 0 1 = (θ : ℝ)) ∧
      (∀ θ, kroneckerIndices (A θ) (B θ) = κ) ∧ RestrictedFeedbackEquiv A B
        (ContinuousMap.const P (brunovskyBlockA (𝕜 := ℝ) κ hsum))
        (ContinuousMap.const P (brunovskyBlockB (𝕜 := ℝ) κ hsum)) :=
  mixed_witness_build (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (-1 : ℝ) 1, ℝ))

/-- **Mixed `κ = ![2, 0]` witness on the planar Jordan arc `[0, 1] ⊂ ℂ`**: verifies
`Complex.IsJordanArc K` and restricted feedback equivalence to the `κ = ![2, 0]` Brunovsky
canonical form. -/
theorem brunovsky_witness_jordanArc_mixed :
    let K : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Set.Icc 0 1; let κ : Fin 2 → ℕ := ![2, 0]
    let hsum : ∑ i, κ i = 2 := by norm_num [κ]
    Complex.IsJordanArc K ∧ ∃ (A B : C(K, Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ θ, A θ 0 1 = (θ : ℂ) ∧ B θ 0 1 = (θ : ℂ)) ∧ (∀ θ, kroneckerIndices (A θ) (B θ) = κ) ∧
      RestrictedFeedbackEquiv A B (ContinuousMap.const K (brunovskyBlockA (𝕜 := ℂ) κ hsum))
        (ContinuousMap.const K (brunovskyBlockB (𝕜 := ℂ) κ hsum)) := by
  intro K κ hsum
  obtain ⟨A, B, hent, hκ, _⟩ :=
    mixed_witness_build (⟨Subtype.val, continuous_subtype_val⟩ : C(K, ℂ))
  exact ⟨Complex.isJordanArc_ofReal_Icc, A, B, hent, hκ,
    (restrictedFeedbackEquiv_brunovskyBlock_of_isJordanArc Complex.isJordanArc_ofReal_Icc
      A B hκ hsum).1⟩

/-- **Non-diagonal `κ = ![2, 1]` continuous witness on `Set.Icc (-1 : ℝ) 1`**: a parameter-varying
`3 × 3`, `2`-input pair `(A, B)` with constant Kronecker indices `![2, 1]` (not in Brunovsky form
and non-nilpotent for `θ ≠ 0`) is restricted feedback equivalent to the Brunovsky canonical pair
`(brunovskyBlockA ![2, 1] _, brunovskyBlockB ![2, 1] _)`. -/
theorem brunovsky_witness_Icc_nonDiag :
    let P := Set.Icc (-1 : ℝ) 1; let κ : Fin 2 → ℕ := ![2, 1]
    let hsum : ∑ i, κ i = 3 := by norm_num [κ]
    ∃ (A : C(P, Matrix (Fin 3) (Fin 3) ℝ)) (B : C(P, Matrix (Fin 3) (Fin 2) ℝ)),
      (∀ θ, A θ 0 1 = (θ : ℝ) ∧ A θ 1 1 = (θ : ℝ) ∧ B θ 0 1 = (θ : ℝ)) ∧
      (∀ θ, kroneckerIndices (A θ) (B θ) = κ) ∧ RestrictedFeedbackEquiv A B
        (ContinuousMap.const P (brunovskyBlockA (𝕜 := ℝ) κ hsum))
        (ContinuousMap.const P (brunovskyBlockB (𝕜 := ℝ) κ hsum)) := by
  intro P κ hsum
  let A : C(P, Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨fun θ ↦ Matrix.of fun i j ↦
        if (i : ℕ) = (j : ℕ) + 1 then 1 else if (i : ℕ) ≤ 1 ∧ (j : ℕ) = 1 then (θ : ℝ) else 0,
      continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;>
        first | exact continuous_const | exact continuous_subtype_val⟩
  let B : C(P, Matrix (Fin 3) (Fin 2) ℝ) :=
    ⟨fun θ ↦ Matrix.of fun i j ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then (θ : ℝ)
        else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 1 else 0,
      continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;>
        first | exact continuous_const | exact continuous_subtype_val⟩
  have hκ : ∀ θ, kroneckerIndices (A θ) (B θ) = κ :=
    fun θ ↦ kroneckerIndices_nonDiag_fin_three (θ : ℝ)
  exact ⟨A, B, fun θ ↦ ⟨by simp [A], by simp [A], by simp [B]⟩, hκ,
    restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq A B hκ hsum⟩

/-- **Sharpness non-example when Kronecker indices jump**: on `Set.Icc (-1 : ℝ) 1`, the pair
`A θ = [[0, 0], [1, 0]]`, `B θ = [[θ, 1], [0, 0]]` is controllable for every `θ`, yet its
Kronecker indices jump from `![0, 2]` at `θ = 0` to `![2, 0]` at `θ = 1`, so `(A, B)` is not
restricted feedback equivalent to any Brunovsky canonical pair `(brunovskyBlockA κ hsum,
brunovskyBlockB κ hsum)`. -/
theorem not_restrictedFeedbackEquiv_brunovsky_of_jump :
    let P := Set.Icc (-1 : ℝ) 1
    ∃ (A B : C(P, Matrix (Fin 2) (Fin 2) ℝ)), (∀ θ, IsControllable (A θ) (B θ)) ∧
      kroneckerIndices (A ⟨0, ⟨by norm_num, by norm_num⟩⟩)
        (B ⟨0, ⟨by norm_num, by norm_num⟩⟩) = ![0, 2] ∧
      kroneckerIndices (A ⟨1, ⟨by norm_num, by norm_num⟩⟩)
        (B ⟨1, ⟨by norm_num, by norm_num⟩⟩) = ![2, 0] ∧
      ∀ (κ : Fin 2 → ℕ) (hsum : ∑ i, κ i = 2), ¬ RestrictedFeedbackEquiv A B
        (ContinuousMap.const P (brunovskyBlockA (𝕜 := ℝ) κ hsum))
        (ContinuousMap.const P (brunovskyBlockB (𝕜 := ℝ) κ hsum)) := by
  intro P
  let A : C(P, Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨fun _ ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0, continuous_const⟩
  let B : C(P, Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨fun θ ↦ Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (θ : ℝ) else if i = 0 ∧ j = 1 then 1 else 0,
      continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp <;>
        first | exact continuous_const | exact continuous_subtype_val⟩
  let θ₀ : P := ⟨0, ⟨by norm_num, by norm_num⟩⟩; let θ₁ : P := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  have hκ_zero : kroneckerIndices (A θ₀) (B θ₀) = ![0, 2] :=
    kroneckerIndices_fin_two_of_pivot.2 <| (isKroneckerPivot_iff_val_lt (A θ₀) (B θ₀) 1 1).mp <|
      isKroneckerPivot_of_single (A θ₀) (B θ₀) 1
        (by ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct]) fun q hq ↦ by
        rw [Prod.Lex.lt_iff] at hq; rcases hq with h1 | ⟨h1, h2⟩
        · have hq1 : (ofLex q).1 = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h1))
          rw [hq1, Fin.val_zero, pow_zero, one_mulVec]
          generalize (ofLex q).2 = j; fin_cases j <;> simp [B, θ₀]
        · have hq2 : (ofLex q).2 = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h2))
          rw [h1, hq2]; simp [ofLex_toLex, A, B, θ₀, Matrix.mulVec, dotProduct]
  have hκ_one : kroneckerIndices (A θ₁) (B θ₁) = ![2, 0] :=
    kroneckerIndices_fin_two_of_pivot.1 <| (isKroneckerPivot_iff_val_lt (A θ₁) (B θ₁) 1 0).mp <|
      kroneckerPivot_one_zero (A θ₁) (B θ₁) (by omega) (by omega)
        (by ext i; fin_cases i <;> simp [A, B, θ₁, Matrix.mulVec, dotProduct])
        fun j ↦ by fin_cases j <;> simp [B]
  have hctrl : ∀ θ, IsControllable (A θ) (B θ) := fun θ ↦ by
    rw [isControllable_iff, eq_top_iff]; intro x _
    rw [show x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp]
    exact add_mem (Submodule.smul_mem _ _ <| (show B θ *ᵥ Pi.single 1 (1 : ℝ) = Pi.single 0 1 by
        ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]) ▸
      mulVec_mem_reachableSubmodule (A θ) (B θ) (Pi.single 1 1))
      (Submodule.smul_mem _ _ <| (show (A θ ^ 1 * B θ) *ᵥ Pi.single 1 (1 : ℝ) = Pi.single 1 1 by
        ext i; fin_cases i <;> simp [A, B, Matrix.mul_apply, Matrix.mulVec, dotProduct]) ▸
      pow_mul_mulVec_mem_reachableSubmodule (A θ) (B θ) 1 (Pi.single 1 1))
  refine ⟨A, B, hctrl, hκ_zero, hκ_one, fun κ hsum hequiv ↦ ?_⟩
  have h00 := congrFun (hκ_zero.symm.trans ((kroneckerIndices_eq_of_restrictedFeedbackEquiv
    hequiv θ₀).trans (kroneckerIndices_brunovskyBlock κ hsum) |>.trans
    ((kroneckerIndices_eq_of_restrictedFeedbackEquiv hequiv θ₁).trans
      (kroneckerIndices_brunovskyBlock κ hsum)).symm |>.trans hκ_one)) 0
  norm_num at h00

end Witnesses

end Papers.arxiv_2106_00658
