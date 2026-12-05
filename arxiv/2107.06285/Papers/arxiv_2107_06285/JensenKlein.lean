module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "T product
   Tensors Part I: Inequalities", arXiv:2107.06285 (arXiv:2107.06285v2),
   https://arxiv.org/abs/2107.06285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2107_06285.TraceAnalysis

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Jensen's T-Product Operator Inequality and Klein's T-Product Inequality

This module formalizes Sections 3.1 and 3.2 of Shih Yu Chang and Yimin Wei,
*T-product Tensors—Part I: Inequalities* (`arXiv:2107.06285v2`,
`T-Product_I_Inequalities_0810.tex`), under standard Lean axioms.

## Main declarations

- Block T-product tensors and Lemma 9 (diagonal pinching average):
  `blockTProd`, `blockConjTranspose`, `blockDiag`, `phaseTensor`, `diagUnitaryBlock`,
  `blockTProdPow`, `diagUnitaryBlockPow`, `diagUnitaryBlockInvPow`, `blockToTTensor`,
  `ttensorToBlock`, `block_diag_average_eq`, `blockToTTensor_diag_average_eq`.
- Theorem 1.3 (Jensen's T-product inequality): `isTHermitian_sum_conj_tprod`,
  `spectrum_sum_conj_tprod_subset`, `jensen_ttensor_inequality`,
  `jensen_ttensor_inequality_concave`.
- Theorem 1.4 (Klein's T-product inequality): `convexOn_klein_line`,
  `klein_ttensor_inequality_on`, `klein_ttensor_eq_iff_on`, `klein_ttensor_inequality`,
  `klein_ttensor_eq_iff`, `klein_ttensor_inequality_tpd`, `klein_ttensor_eq_iff_tpd`.

## Source correspondence

- Section 3.1 diagonal unitary block tensor and Lemma 9: `blockTProd`, `blockConjTranspose`,
  `blockDiag`, `phaseTensor`, `diagUnitaryBlock`, `diagUnitaryBlockPow`,
  `diagUnitaryBlockInvPow`, `blockToTTensor`, `ttensorToBlock`, `block_diag_average_eq`,
  `blockToTTensor_diag_average_eq`.
- Theorem 1.3 (Jensen's T-product inequality, Sections 1.2 and 3.1): `isTHermitian_sum_conj_tprod`,
  `spectrum_sum_conj_tprod_subset`, `jensen_ttensor_inequality`,
  `jensen_ttensor_inequality_concave`.
- Theorem 1.4 (Klein's T-product inequality, Sections 1.2 and 3.2): `convexOn_klein_line`,
  `klein_ttensor_inequality_on`, `klein_ttensor_eq_iff_on`, `klein_ttensor_inequality`,
  `klein_ttensor_eq_iff`, `klein_ttensor_inequality_tpd`, `klein_ttensor_eq_iff_tpd`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder Topology

namespace Papers.arxiv_2107_06285

/-! ### 1. Block T-Product Tensors and Lemma 3.1 (Diagonal Pinching Average) -/

/-- Block T-product multiplication `A ⊛ B` on `n × n` matrices of `TTensor m m p`. -/
def blockTProd {n m p : ℕ} (A B : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    Matrix (Fin n) (Fin n) (TTensor m m p) :=
  Matrix.of fun i j ↦ ∑ k : Fin n, tprod (A i k) (B k j)

/-- Definitional unfolding of `blockTProd`. -/
theorem blockTProd_def {n m p : ℕ} (A B : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockTProd A B = Matrix.of fun i j ↦ ∑ k : Fin n, tprod (A i k) (B k j) := by rfl
@[simp, grind =] theorem blockTProd_apply {n m p : ℕ}
    (A B : Matrix (Fin n) (Fin n) (TTensor m m p)) (i j : Fin n) :
    blockTProd A B i j = ∑ k : Fin n, tprod (A i k) (B k j) := by rfl

/-- Block conjugate transpose `(Aᴴ)_{i,j} = (A_{j,i})ᴴ` on block T-product tensors. -/
def blockConjTranspose {n m p : ℕ} (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    Matrix (Fin n) (Fin n) (TTensor m m p) :=
  Matrix.of fun i j ↦ (A j i).conjTranspose

/-- Definitional unfolding of `blockConjTranspose`. -/
theorem blockConjTranspose_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockConjTranspose A = Matrix.of fun i j ↦ (A j i).conjTranspose := by rfl
@[simp, grind =] theorem blockConjTranspose_apply {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) (TTensor m m p)) (i j : Fin n) :
    blockConjTranspose A i j = (A j i).conjTranspose := by rfl

/-- Block-diagonal matrix of T-product tensors `diag(d_0, ..., d_{n-1})`. -/
def blockDiag {n m p : ℕ} (d : Fin n → TTensor m m p) :
    Matrix (Fin n) (Fin n) (TTensor m m p) :=
  Matrix.of fun i j ↦ if i = j then d i else 0

/-- Definitional unfolding of `blockDiag`. -/
theorem blockDiag_def {n m p : ℕ} (d : Fin n → TTensor m m p) :
    blockDiag d = Matrix.of fun i j ↦ if i = j then d i else 0 := by rfl
@[simp, grind =] theorem blockDiag_apply {n m p : ℕ} (d : Fin n → TTensor m m p)
    (i j : Fin n) : blockDiag d i j = if i = j then d i else 0 := by rfl

/-- Scalar phase tensor `θ = exp(2πi / n) • I_{mmp}`. -/
noncomputable def phaseTensor (n m p : ℕ) : TTensor m m p :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) • idTensor m p
/-- Definitional unfolding of `phaseTensor`. -/
theorem phaseTensor_def (n m p : ℕ) :
    phaseTensor n m p = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) • idTensor m p := by rfl

/-- Diagonal unitary block tensor `D = diag(θ, θ², ..., θ^{n-1}, I_{mmp})`. -/
noncomputable def diagUnitaryBlock (n m p : ℕ) : Matrix (Fin n) (Fin n) (TTensor m m p) :=
  blockDiag fun i : Fin n ↦ phaseTensor n m p ^ ((i : ℕ) + 1)
/-- Definitional unfolding of `diagUnitaryBlock`. -/
theorem diagUnitaryBlock_def (n m p : ℕ) :
    diagUnitaryBlock n m p = blockDiag fun i : Fin n ↦ phaseTensor n m p ^ ((i : ℕ) + 1) := by rfl

/-- `k`-fold block T-product power of an `n × n` block T-product tensor. -/
def blockTProdPow {n m p : ℕ} (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    ℕ → Matrix (Fin n) (Fin n) (TTensor m m p)
  | 0 => blockDiag fun _ ↦ idTensor m p
  | k + 1 => blockTProd (blockTProdPow A k) A
@[simp] theorem blockTProdPow_zero {n m p : ℕ} (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockTProdPow A 0 = blockDiag fun _ ↦ idTensor m p := by rfl
@[simp] theorem blockTProdPow_succ {n m p : ℕ} (A : Matrix (Fin n) (Fin n) (TTensor m m p))
    (k : ℕ) : blockTProdPow A (k + 1) = blockTProd (blockTProdPow A k) A := by rfl

/-- `k`-th block T-product power `D^k` of the diagonal unitary block tensor. -/
noncomputable def diagUnitaryBlockPow (n m p k : ℕ) : Matrix (Fin n) (Fin n) (TTensor m m p) :=
  blockTProdPow (diagUnitaryBlock n m p) k
/-- Definitional unfolding of `diagUnitaryBlockPow`. -/
theorem diagUnitaryBlockPow_def (n m p k : ℕ) :
    diagUnitaryBlockPow n m p k = blockTProdPow (diagUnitaryBlock n m p) k := by rfl

/-- `k`-th inverse block T-product power `D^{-k} = (Dᴴ)^k` of the diagonal unitary block tensor. -/
noncomputable def diagUnitaryBlockInvPow (n m p k : ℕ) :
    Matrix (Fin n) (Fin n) (TTensor m m p) :=
  blockTProdPow (blockConjTranspose (diagUnitaryBlock n m p)) k
/-- Definitional unfolding of `diagUnitaryBlockInvPow`. -/
theorem diagUnitaryBlockInvPow_def (n m p k : ℕ) :
    diagUnitaryBlockInvPow n m p k =
      blockTProdPow (blockConjTranspose (diagUnitaryBlock n m p)) k := by rfl

/-- Canonical isomorphism from `n × n` block matrices of `TTensor m m p` to
`TTensor (n * m) (n * m) p` via `finProdFinEquiv`. -/
def blockToTTensor {n m p : ℕ} (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    TTensor (n * m) (n * m) p :=
  ⟨fun r s t ↦ A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1
    (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 t⟩
/-- Definitional unfolding of `blockToTTensor`. -/
theorem blockToTTensor_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockToTTensor A = ⟨fun r s t ↦ A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1
      (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 t⟩ := by rfl
@[simp, grind =] theorem blockToTTensor_apply {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) (TTensor m m p)) (r s : Fin (n * m)) (t : Fin p) :
    blockToTTensor A r s t = A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1
      (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 t := by rfl
/-- Evaluation of `blockToTTensor A` at product-encoded indices `finProdFinEquiv (i, a)`. -/
theorem blockToTTensor_apply_prod {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) (TTensor m m p)) (i j : Fin n) (a b : Fin m) (t : Fin p) :
    blockToTTensor A (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) t = A i j a b t := by
  simp only [blockToTTensor_apply, Equiv.symm_apply_apply]

/-- Inverse isomorphism extracting the `n × n` block matrix from `TTensor (n * m) (n * m) p`. -/
def ttensorToBlock {n m p : ℕ} (T : TTensor (n * m) (n * m) p) :
    Matrix (Fin n) (Fin n) (TTensor m m p) :=
  Matrix.of fun i j ↦ ⟨fun a b t ↦ T (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) t⟩
/-- Definitional unfolding of `ttensorToBlock`. -/
theorem ttensorToBlock_def {n m p : ℕ} (T : TTensor (n * m) (n * m) p) :
    ttensorToBlock T = Matrix.of fun i j ↦
      ⟨fun a b t ↦ T (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) t⟩ := by rfl
@[simp, grind =] theorem ttensorToBlock_apply {n m p : ℕ} (T : TTensor (n * m) (n * m) p)
    (i j : Fin n) (a b : Fin m) (t : Fin p) :
    ttensorToBlock T i j a b t = T (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) t := by rfl

@[simp] theorem blockToTTensor_ttensorToBlock {n m p : ℕ} (T : TTensor (n * m) (n * m) p) :
    blockToTTensor (ttensorToBlock T) = T :=
  TTensor.ext_apply fun _ _ _ ↦ by
    simp only [blockToTTensor_apply, ttensorToBlock_apply, Prod.mk.eta, Equiv.apply_symm_apply]
@[simp] theorem ttensorToBlock_blockToTTensor {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    ttensorToBlock (blockToTTensor A) = A := by
  apply Matrix.ext; intro i j
  exact TTensor.ext_apply fun a b t ↦ by simp only [ttensorToBlock_apply, blockToTTensor_apply_prod]
@[simp] theorem blockToTTensor_zero (n m p : ℕ) :
    blockToTTensor (0 : Matrix (Fin n) (Fin n) (TTensor m m p)) = 0 :=
  TTensor.ext_apply fun _ _ _ ↦ rfl
@[simp] theorem blockToTTensor_add {n m p : ℕ} (A B : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockToTTensor (A + B) = blockToTTensor A + blockToTTensor B :=
  TTensor.ext_apply fun _ _ _ ↦ rfl
@[simp] theorem blockToTTensor_sub {n m p : ℕ} (A B : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockToTTensor (A - B) = blockToTTensor A - blockToTTensor B :=
  TTensor.ext_apply fun _ _ _ ↦ rfl
@[simp] theorem blockToTTensor_smul_complex {n m p : ℕ} (c : ℂ)
    (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockToTTensor (c • A) = c • blockToTTensor A := TTensor.ext_apply fun _ _ _ ↦ rfl
@[simp] theorem blockToTTensor_smul_real {n m p : ℕ} (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockToTTensor (c • A) = c • blockToTTensor A := TTensor.ext_apply fun _ _ _ ↦ rfl
@[simp] theorem blockToTTensor_sum {ι : Type*} {n m p : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockToTTensor (∑ x ∈ s, f x) = ∑ x ∈ s, blockToTTensor (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `blockToTTensor` intertwines `blockTProd` with `tprod`. -/
@[simp] theorem blockToTTensor_blockTProd {n m p : ℕ}
    (A B : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockToTTensor (blockTProd A B) = tprod (blockToTTensor A) (blockToTTensor B) := by
  apply TTensor.ext_apply; intro r s t
  simp only [blockToTTensor_apply, blockTProd_apply, sum_apply, tprod_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.symm_apply_apply]

/-- `blockToTTensor` intertwines `blockConjTranspose` with `TTensor.conjTranspose`. -/
@[simp] theorem blockToTTensor_blockConjTranspose {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    blockToTTensor (blockConjTranspose A) = (blockToTTensor A).conjTranspose :=
  TTensor.ext_apply fun _ _ _ ↦ by
    simp only [blockToTTensor_apply, blockConjTranspose_apply, TTensor.conjTranspose_apply]

/-- `blockToTTensor` maps the block-diagonal identity to `idTensor (n * m) p`. -/
@[simp] theorem blockToTTensor_blockDiag_idTensor (n m p : ℕ) :
    blockToTTensor (blockDiag fun _ : Fin n ↦ idTensor m p) = idTensor (n * m) p := by
  apply TTensor.ext_apply; intro r s t
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective s
  simp only [blockToTTensor_apply_prod, blockDiag_apply, idTensor_apply]
  by_cases hij : i = j
  · subst hij; simp [idTensor_apply]
  · have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (j, b) :=
      fun h ↦ hij (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [hij, hne]

/-- Fourier slices of `blockToTTensor A` coincide blockwise with the Fourier slices of `A i j`. -/
theorem fourierSlice_blockToTTensor_prod {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) (TTensor m m p)) (l : Fin p) (i j : Fin n) (a b : Fin m) :
    fourierSlice (blockToTTensor A) l (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      fourierSlice (A i j) l a b := by
  simp only [fourierSlice_apply, blockToTTensor_apply_prod]

/-- Fourier slices of `blockToTTensor (blockDiag d)` are block-diagonal. -/
theorem fourierSlice_blockToTTensor_blockDiag {n m p : ℕ} (d : Fin n → TTensor m m p)
    (l : Fin p) (i j : Fin n) (a b : Fin m) :
    fourierSlice (blockToTTensor (blockDiag d)) l
        (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      if i = j then fourierSlice (d i) l a b else 0 := by
  rw [fourierSlice_blockToTTensor_prod, blockDiag_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, fourierSlice_zero, Matrix.zero_apply]

private noncomputable def phaseDiag (n m p : ℕ) (s : ℤ) :
    Matrix (Fin n) (Fin n) (TTensor m m p) :=
  blockDiag fun i : Fin n ↦
    Complex.exp (2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * (s : ℂ)) / (n : ℂ)) •
      idTensor m p

private lemma blockTProd_blockDiag {n m p : ℕ} (d₁ d₂ : Fin n → TTensor m m p) :
    blockTProd (blockDiag d₁) (blockDiag d₂) = blockDiag fun i ↦ tprod (d₁ i) (d₂ i) := by
  apply Matrix.ext; intro i j
  simp only [blockTProd_apply, blockDiag_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki; simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma blockConjTranspose_blockDiag {n m p : ℕ} (d : Fin n → TTensor m m p) :
    blockConjTranspose (blockDiag d) = blockDiag fun i ↦ (d i).conjTranspose := by
  apply Matrix.ext; intro i j
  simp only [blockConjTranspose_apply, blockDiag_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have h0 : (0 : TTensor m m p).conjTranspose = 0 := bcirc_injective (by simp)
    simp [hij, Ne.symm hij, h0]

private lemma phaseDiag_blockTProd (n m p : ℕ) (s₁ s₂ : ℤ) :
    blockTProd (phaseDiag n m p s₁) (phaseDiag n m p s₂) = phaseDiag n m p (s₁ + s₂) := by
  dsimp only [phaseDiag]; rw [blockTProd_blockDiag]
  congr 1; funext i
  rw [smul_tprod, tprod_smul, idTensor_tprod, smul_smul, ← Complex.exp_add]
  congr 1; congr 1; push_cast; ring

private lemma phaseDiag_conjTranspose (n m p : ℕ) (s : ℤ) :
    blockConjTranspose (phaseDiag n m p s) = phaseDiag n m p (-s) := by
  dsimp only [phaseDiag]; rw [blockConjTranspose_blockDiag]
  congr 1; funext i
  rw [← star_eq_conjTranspose, star_smul, star_eq_conjTranspose,
    (TTensor.isTHermitian_def _).mp (isTHermitian_idTensor m p)]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_add, map_one, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_natCast, map_intCast, Int.cast_neg]; ring

private lemma diagUnitaryBlock_eq_phaseDiag (n m p : ℕ) :
    diagUnitaryBlock n m p = phaseDiag n m p 1 := by
  rw [diagUnitaryBlock_def]; dsimp only [phaseDiag]; congr 1; funext i
  rw [phaseTensor_def, ← one_eq_idTensor, smul_pow, one_pow, ← Complex.exp_nat_mul]
  congr 1; congr 1; push_cast; ring

private lemma diagUnitaryBlockPow_eq_phaseDiag (n m p k : ℕ) :
    diagUnitaryBlockPow n m p k = phaseDiag n m p (k : ℤ) := by
  induction k with
  | zero =>
    rw [diagUnitaryBlockPow_def, blockTProdPow_zero]
    dsimp only [phaseDiag]; congr 1; funext i; simp
  | succ k ih =>
    rw [diagUnitaryBlockPow_def, blockTProdPow_succ, ← diagUnitaryBlockPow_def, ih,
      diagUnitaryBlock_eq_phaseDiag, phaseDiag_blockTProd, Nat.cast_succ]

private lemma diagUnitaryBlockInvPow_eq_phaseDiag (n m p k : ℕ) :
    diagUnitaryBlockInvPow n m p k = phaseDiag n m p (-(k : ℤ)) := by
  induction k with
  | zero =>
    rw [diagUnitaryBlockInvPow_def, blockTProdPow_zero]
    dsimp only [phaseDiag]; congr 1; funext i; simp
  | succ k ih =>
    rw [diagUnitaryBlockInvPow_def, blockTProdPow_succ, ← diagUnitaryBlockInvPow_def, ih,
      diagUnitaryBlock_eq_phaseDiag, phaseDiag_conjTranspose, phaseDiag_blockTProd]
    congr 1; push_cast; ring

private lemma isTUnitary_blockToTTensor_diagUnitaryBlockPow (n m p k : ℕ) :
    (blockToTTensor (diagUnitaryBlockPow n m p k)).IsTUnitary := by
  have h0 : phaseDiag n m p 0 = blockDiag fun _ ↦ idTensor m p := by
    dsimp only [phaseDiag]; congr 1; funext i; simp
  rw [TTensor.isTUnitary_def, diagUnitaryBlockPow_eq_phaseDiag, ← blockToTTensor_blockConjTranspose,
    phaseDiag_conjTranspose, ← blockToTTensor_blockTProd, ← blockToTTensor_blockTProd,
    phaseDiag_blockTProd, phaseDiag_blockTProd, neg_add_cancel, add_neg_cancel, h0,
    blockToTTensor_blockDiag_idTensor]
  exact ⟨rfl, rfl⟩

private lemma sum_roots_of_unity {n : ℕ} [NeZero n] (i j : Fin n) :
    (∑ k : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℂ) - (i : ℂ)) * (k : ℂ)) / (n : ℂ))) =
      if i = j then (n : ℂ) else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (i : ℂ)) / (n : ℂ))
    have hterm : ∀ k : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℂ) - (i : ℂ)) * (k : ℂ)) / (n : ℂ)) =
          w ^ (k : ℕ) := fun k ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range]
    have hw1 : w ≠ 1 := by
      intro hw; rcases Complex.exp_eq_one_iff.mp hw with ⟨q, hq⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : ((j : ℂ) - (i : ℂ)) = (q : ℂ) * (n : ℂ) := mul_left_cancel₀ h2pi <| by
        calc 2 * Real.pi * Complex.I * ((j : ℂ) - (i : ℂ))
            = (2 * Real.pi * Complex.I * ((j : ℂ) - (i : ℂ)) / (n : ℂ)) * (n : ℂ) := by
                field_simp [hn]
          _ = ((q : ℂ) * (2 * Real.pi * Complex.I)) * (n : ℂ) := by rw [hq]
          _ = 2 * Real.pi * Complex.I * ((q : ℂ) * (n : ℂ)) := by ring
      have hint : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = q * (n : ℤ) := by exact_mod_cast hdiv
      have hq0 : q = 0 := by nlinarith [i.isLt, j.isLt]
      subst hq0; exact hij (Fin.ext (by omega))
    rw [geom_sum_eq hw1 n]
    have hwn : w ^ n = 1 := by
      dsimp only [w]; rw [← Complex.exp_nat_mul,
        show (n : ℂ) * (2 * Real.pi * Complex.I * ((j : ℂ) - (i : ℂ)) / (n : ℂ)) =
            (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hn]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [hwn]

/-- Averaging unitary conjugations by `diagUnitaryBlockPow n m p k` extracts the block diagonal
of any block T-product tensor `C`. -/
theorem block_diag_average_eq {n m p : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) (TTensor m m p)) :
    (n : ℂ)⁻¹ • ∑ k : Fin n,
        blockTProd (blockTProd (diagUnitaryBlockInvPow n m p k) C)
          (diagUnitaryBlockPow n m p k) =
      blockDiag fun i ↦ C i i := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply Matrix.ext; intro i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, blockDiag_apply]
  have hterm : ∀ k : Fin n,
      blockTProd (blockTProd (diagUnitaryBlockInvPow n m p k) C)
          (diagUnitaryBlockPow n m p k) i j =
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℂ) - (i : ℂ)) * (k : ℂ)) / (n : ℂ)) •
          C i j := fun k ↦ by
    rw [diagUnitaryBlockInvPow_eq_phaseDiag, diagUnitaryBlockPow_eq_phaseDiag]
    dsimp only [phaseDiag]
    rw [blockTProd_apply, Finset.sum_eq_single j]
    · rw [blockTProd_apply, Finset.sum_eq_single i]
      · simp only [blockDiag_apply, ↓reduceIte, smul_tprod, idTensor_tprod, tprod_smul,
          tprod_idTensor, smul_smul, ← Complex.exp_add]
        congr 1; congr 1; push_cast; ring
      · intro r _ hri; simp [blockDiag_apply, hri.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro s _ hsj; simp [blockDiag_apply, hsj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hterm, ← Finset.sum_smul, sum_roots_of_unity, smul_smul]
  by_cases hij : i = j
  · subst hij; simp [hn]
  · simp [hij]

/-- Tensor-level diagonal pinching average via `blockToTTensor`. -/
theorem blockToTTensor_diag_average_eq {n m p : ℕ} [NeZero n]
    (Y : TTensor (n * m) (n * m) p) :
    (n : ℝ)⁻¹ • ∑ k : Fin n,
        tprod (tprod (blockToTTensor (diagUnitaryBlockInvPow n m p k)) Y)
          (blockToTTensor (diagUnitaryBlockPow n m p k)) =
      blockToTTensor (blockDiag fun i ↦ ttensorToBlock Y i i) := by
  have h := congrArg blockToTTensor (block_diag_average_eq (ttensorToBlock Y))
  simp only [blockToTTensor_smul_complex, blockToTTensor_sum, blockToTTensor_blockTProd,
    blockToTTensor_ttensorToBlock] at h
  rwa [show (n : ℂ)⁻¹ • ∑ k : Fin n,
      tprod (tprod (blockToTTensor (diagUnitaryBlockInvPow n m p k)) Y)
        (blockToTTensor (diagUnitaryBlockPow n m p k)) =
      (n : ℝ)⁻¹ • ∑ k : Fin n,
        tprod (tprod (blockToTTensor (diagUnitaryBlockInvPow n m p k)) Y)
          (blockToTTensor (diagUnitaryBlockPow n m p k)) from
    TTensor.ext_apply fun _ _ _ ↦ by simp] at h

/-! ### 2. Theorem 1.3: Jensen's T-Product Operator Inequality -/

private lemma isTHermitian_smul_real {m p : ℕ} {A : TTensor m m p} (hA : A.IsTHermitian)
    (r : ℝ) : (r • A).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_smul_real, Matrix.IsHermitian,
    Matrix.conjTranspose_smul, star_trivial, ((TTensor.isTHermitian_iff_bcirc A).mp hA).eq]

private lemma isTHermitian_add {m p : ℕ} {A B : TTensor m m p}
    (hA : A.IsTHermitian) (hB : B.IsTHermitian) : (A + B).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_add]
  exact ((TTensor.isTHermitian_iff_bcirc A).mp hA).add ((TTensor.isTHermitian_iff_bcirc B).mp hB)

private lemma isTHermitian_conj_tprod {m k p : ℕ} {X : TTensor m m p} (hX : X.IsTHermitian)
    (C : TTensor m k p) : (tprod (tprod C.conjTranspose X) C).IsTHermitian := by
  rw [TTensor.isTHermitian_def, TTensor.conjTranspose_tprod, TTensor.conjTranspose_tprod,
    TTensor.conjTranspose_conjTranspose, (TTensor.isTHermitian_def X).mp hX, tprod_assoc]

private lemma toEuclideanLin_eigenvectorBasis_jk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis j) = (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  ext r; simpa [Matrix.toEuclideanLin] using congrFun (hA.mulVec_eigenvectorBasis j) r

private lemma re_inner_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : EuclideanSpace ℂ ι) :
    RCLike.re ⟪v, M.toEuclideanLin v⟫_ℂ =
      ∑ j : ι, ‖⟪hM.eigenvectorBasis j, v⟫_ℂ‖ ^ 2 * hM.eigenvalues j := by
  let u := hM.eigenvectorBasis
  have hMv : M.toEuclideanLin v = ∑ j : ι, (⟪u j, v⟫_ℂ * (hM.eigenvalues j : ℂ)) • u j := by
    conv_lhs => rw [← u.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, toEuclideanLin_eigenvectorBasis_jk hM j, smul_smul]
  rw [hMv, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, ← inner_conj_symm v (u j)]
  have hsq : star ⟪u j, v⟫_ℂ * ⟪u j, v⟫_ℂ = ((‖⟪u j, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, RCLike.mul_conj]; simp
  calc
    RCLike.re (⟪u j, v⟫_ℂ * (hM.eigenvalues j : ℂ) * star ⟪u j, v⟫_ℂ)
      = RCLike.re ((star ⟪u j, v⟫_ℂ * ⟪u j, v⟫_ℂ) * (hM.eigenvalues j : ℂ)) := by ring_nf
    _ = RCLike.re (((‖⟪u j, v⟫_ℂ‖ ^ 2 * hM.eigenvalues j : ℝ) : ℂ)) := by
          rw [hsq, Complex.ofReal_mul]
    _ = ‖⟪u j, v⟫_ℂ‖ ^ 2 * hM.eigenvalues j := Complex.ofReal_re _

private lemma re_inner_mem_of_spectrum_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} (hI : Convex ℝ I) {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (hMI : spectrum ℝ M ⊆ I) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    RCLike.re ⟪v, M.toEuclideanLin v⟫_ℂ ∈ I := by
  rw [re_inner_eq_sum_eigenvalues hM v]
  simpa only [smul_eq_mul] using hI.sum_mem (fun j _ ↦ sq_nonneg _)
    (by simpa [hv] using hM.eigenvectorBasis.sum_sq_norm_inner_right v)
    fun j _ ↦ hMI (hM.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self j)

private lemma isTHermitian_blockToTTensor_blockDiag {n m p : ℕ} (X : Fin n → TTensor m m p)
    (hX : ∀ i, (X i).IsTHermitian) : (blockToTTensor (blockDiag X)).IsTHermitian := by
  rw [TTensor.isTHermitian_def, ← blockToTTensor_blockConjTranspose, blockConjTranspose_blockDiag]
  congr 1; apply Matrix.ext; intro i j; simp only [blockDiag_apply]
  by_cases hij : i = j
  · subst hij; simp [(TTensor.isTHermitian_def _).mp (hX i)]
  · simp [hij]

private lemma spectrum_bcirc_blockToTTensor_blockDiag_subset {n m p : ℕ}
    {I : Set ℝ} (X : Fin n → TTensor m m p) (hX : ∀ i, (X i).IsTHermitian)
    (hXI : ∀ i, spectrum ℝ (bcirc (X i)) ⊆ I) :
    spectrum ℝ (bcirc (blockToTTensor (blockDiag X))) ⊆ I := by
  have hbH := (TTensor.isTHermitian_iff_bcirc _).mp (isTHermitian_blockToTTensor_blockDiag X hX)
  intro μ hμ; rw [hbH.spectrum_real_eq_range_eigenvalues] at hμ; rcases hμ with ⟨idx, rfl⟩
  let z := (hbH.eigenvectorBasis idx).ofLp
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hn := hbH.eigenvectorBasis.norm_eq_one idx
    rw [show hbH.eigenvectorBasis idx = 0 from by ext r; exact congrFun h0 r, norm_zero] at hn
    norm_num at hn
  rcases Function.ne_iff.mp hz0 with ⟨⟨t₀, r₀⟩, hzne⟩
  let i₀ := (finProdFinEquiv.symm r₀).1
  let w : Fin p × Fin m → ℂ := fun ta ↦ z (ta.1, finProdFinEquiv (i₀, ta.2))
  have hw0 : w ≠ 0 := fun h0 ↦ hzne <| by
    have h := congrFun h0 (t₀, (finProdFinEquiv.symm r₀).2)
    dsimp only [w, i₀] at h
    rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h
  have hwe : bcirc (X i₀) *ᵥ w = ((hbH.eigenvalues idx : ℂ)) • w := by
    ext ⟨t, a⟩
    have h1 := congrFun (hbH.mulVec_eigenvectorBasis idx) (t, finProdFinEquiv (i₀, a))
    simp only [Matrix.mulVec, dotProduct, bcirc_apply, Fintype.sum_prod_type,
      Pi.smul_apply, smul_eq_mul, Complex.real_smul] at h1 ⊢
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i₀]
    · simp only [blockToTTensor_apply_prod, blockDiag_apply, ↓reduceIte, w, z]
    · intro j _ hji
      exact Finset.sum_eq_zero fun b _ ↦ by
        simp only [blockToTTensor_apply_prod, blockDiag_apply, hji.symm, ↓reduceIte, zero_apply,
          zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  refine hXI i₀ ((spectrum.mem_iff (a := bcirc (X i₀))).mpr ?_)
  rintro ⟨u, hu⟩; apply hw0
  have h0 : u.val *ᵥ w = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hwe]
    ext ta; simp [Complex.real_smul]
  simpa [Matrix.mulVec_mulVec, u.inv_val] using congrArg (u.inv *ᵥ ·) h0

private lemma spectrum_combo_subset {m p : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {A B : TTensor m m p} (hA : A.IsTHermitian) (hB : B.IsTHermitian)
    (hAI : spectrum ℝ (bcirc A) ⊆ I) (hBI : spectrum ℝ (bcirc B) ⊆ I)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    spectrum ℝ (bcirc (t • A + (1 - t) • B)) ⊆ I := by
  have hbA := (TTensor.isTHermitian_iff_bcirc A).mp hA
  have hbB := (TTensor.isTHermitian_iff_bcirc B).mp hB
  have hbE := (TTensor.isTHermitian_iff_bcirc _).mp
    (isTHermitian_add (isTHermitian_smul_real hA t) (isTHermitian_smul_real hB (1 - t)))
  intro x hx; rw [hbE.spectrum_real_eq_range_eigenvalues] at hx; rcases hx with ⟨j, rfl⟩
  let v := hbE.eigenvectorBasis j
  have hv : ‖v‖ = 1 := hbE.eigenvectorBasis.norm_eq_one j
  have hre : hbE.eigenvalues j = t • RCLike.re ⟪v, (bcirc A).toEuclideanLin v⟫_ℂ +
      (1 - t) • RCLike.re ⟪v, (bcirc B).toEuclideanLin v⟫_ℂ := by
    have h1 : RCLike.re ⟪v, (bcirc (t • A + (1 - t) • B)).toEuclideanLin v⟫_ℂ =
        hbE.eigenvalues j := by
      rw [toEuclideanLin_eigenvectorBasis_jk hbE j, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hv]; simp
    have hlin : (bcirc (t • A + (1 - t) • B)).toEuclideanLin v =
        (t : ℂ) • (bcirc A).toEuclideanLin v + ((1 - t : ℝ) : ℂ) • (bcirc B).toEuclideanLin v := by
      ext ri; simp [Matrix.toEuclideanLin, bcirc_add, bcirc_smul_real, Matrix.smul_mulVec,
        Complex.real_smul]
    rw [← h1, hlin, inner_add_right, inner_smul_right, inner_smul_right, map_add]
    simp [smul_eq_mul]
  rw [hre]
  exact hI (re_inner_mem_of_spectrum_subset hI hbA hAI hv)
    (re_inner_mem_of_spectrum_subset hI hbB hBI hv) ht0 (sub_nonneg.mpr ht1) (by ring)

private lemma cfcTensor_sum_convex_le {ι : Type*} {m p : ℕ} [NeZero p]
    {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} (hf : IsTTensorConvexOn I f)
    (s : Finset ι) (w : ι → ℝ) (A : ι → TTensor m m p)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hH : ∀ i ∈ s, (A i).IsTHermitian) (hAI : ∀ i ∈ s, spectrum ℝ (bcirc (A i)) ⊆ I) :
    (∑ i ∈ s, w i • A i).IsTHermitian ∧ spectrum ℝ (bcirc (∑ i ∈ s, w i • A i)) ⊆ I ∧
      (∑ i ∈ s, w i • A i).cfcTensor f ≤ ∑ i ∈ s, w i • (A i).cfcTensor f := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw1; simp only [Finset.sum_insert ha]
    by_cases hs : ∑ i ∈ s, w i = 0
    · have hwa : w a = 1 := by linarith
      have hw0 : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)).mp hs
      have hsumA : ∑ i ∈ s, w i • A i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_smul]
      have hsumF : ∑ i ∈ s, w i • (A i).cfcTensor f = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_smul]
      rw [hwa, one_smul, one_smul, hsumA, hsumF, add_zero, add_zero]
      exact ⟨hH a (Finset.mem_insert_self a s), hAI a (Finset.mem_insert_self a s), le_refl _⟩
    · have hs_pos : 0 < ∑ i ∈ s, w i :=
        lt_of_le_of_ne
          (Finset.sum_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)) (Ne.symm hs)
      set r := ∑ i ∈ s, w i; let w' : ι → ℝ := fun i ↦ r⁻¹ * w i
      obtain ⟨hBs_H, hBs_I, hBs_le⟩ := ih w'
        (fun i hi ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hw i (Finset.mem_insert_of_mem hi)))
        (by dsimp only [w']; rw [← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne'])
        (fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hAI i (Finset.mem_insert_of_mem hi))
      set B := ∑ i ∈ s, w' i • A i
      have hr_eq : 1 - w a = r := by linarith
      have hwa0 : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
      have hwa1 : w a ≤ 1 := by linarith
      have hB_eq : ∑ i ∈ s, w i • A i = (1 - w a) • B := by
        rw [hr_eq]; dsimp only [B, w']; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      have hBf_eq : ∑ i ∈ s, w i • (A i).cfcTensor f =
          (1 - w a) • ∑ i ∈ s, w' i • (A i).cfcTensor f := by
        rw [hr_eq]; dsimp only [w']; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      rw [hB_eq, hBf_eq]
      have hstep1 := (isTTensorConvexOn_def I f).mp hf m p (A a) B
        (hH a (Finset.mem_insert_self a s)) hBs_H (hAI a (Finset.mem_insert_self a s)) hBs_I
        (w a) hwa0 hwa1
      have hstep2 : (1 - w a) • B.cfcTensor f ≤
          (1 - w a) • ∑ i ∈ s, w' i • (A i).cfcTensor f := by
        rw [le_iff_bcirc_le, bcirc_smul_real, bcirc_smul_real, Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp (le_iff_bcirc_le.mp hBs_le)).smul (sub_nonneg.mpr hwa1)
      exact ⟨isTHermitian_add (isTHermitian_smul_real (hH a (Finset.mem_insert_self a s)) (w a))
          (isTHermitian_smul_real hBs_H (1 - w a)),
        spectrum_combo_subset hI (hH a (Finset.mem_insert_self a s)) hBs_H
          (hAI a (Finset.mem_insert_self a s)) hBs_I hwa0 hwa1,
        hstep1.trans (add_le_add_right hstep2 _)⟩

private lemma exists_unitary_block_col {n m : ℕ} [NeZero n]
    (V : Fin n → Matrix (Fin m) (Fin m) ℂ) (hV : ∑ i : Fin n, (V i)ᴴ * V i = 1) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ∃ U : Matrix (Fin (n * m)) (Fin (n * m)) ℂ,
      U ∈ Matrix.unitaryGroup (Fin (n * m)) ℂ ∧
      ∀ (i : Fin n) (a b : Fin m),
        U (finProdFinEquiv (i, a)) (finProdFinEquiv (last, b)) = V i a b := by
  classical
  intro last
  let v : Fin m → EuclideanSpace ℂ (Fin (n * m)) := fun b ↦
    WithLp.toLp 2 fun r ↦ V (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 b
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro b₁ b₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [dotProduct, Pi.star_apply, v]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have h := congrFun (congrFun hV b₁) b₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] at h
    simpa only [Equiv.symm_apply_apply] using h
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin (n * m))) := Submodule.span ℂ (Set.range v)
  have hfin_orth : Module.finrank ℂ Wᗮ = (n - 1) * m := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin, finrank_span_eq_card hv_ortho.linearIndependent,
      Fintype.card_fin] at hadd
    have hmul : (n - 1) * m + m = n * m := by
      calc (n - 1) * m + m = (n - 1 + 1) * m := by ring
        _ = n * m := by rw [Nat.sub_add_cancel (NeZero.pos n)]
    omega
  let b_orth := stdOrthonormalBasis ℂ Wᗮ
  have hcard : Fintype.card ({j : Fin n // j ≠ last} × Fin m) =
      Fintype.card (Fin (Module.finrank ℂ Wᗮ)) := by
    rw [Fintype.card_fin, hfin_orth, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let e_rest := Fintype.equivOfCardEq hcard
  let u : Fin (n * m) → EuclideanSpace ℂ (Fin (n * m)) := fun s ↦
    if h : (finProdFinEquiv.symm s).1 = last then v (finProdFinEquiv.symm s).2
    else (b_orth (e_rest (⟨(finProdFinEquiv.symm s).1, h⟩, (finProdFinEquiv.symm s).2)) : _)
  have hu_ortho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro s₁ s₂
    by_cases h1 : (finProdFinEquiv.symm s₁).1 = last <;>
      by_cases h2 : (finProdFinEquiv.symm s₂).1 = last <;>
      simp only [u, h1, h2, ↓reduceDIte]
    · rw [orthonormal_iff_ite.mp hv_ortho]
      have hiff : (finProdFinEquiv.symm s₁).2 = (finProdFinEquiv.symm s₂).2 ↔ s₁ = s₂ :=
        ⟨fun hb ↦ finProdFinEquiv.symm.injective (Prod.ext (h1.trans h2.symm) hb),
         fun hs ↦ by rw [hs]⟩
      simp only [hiff]
    · have hs : s₁ ≠ s₂ := fun h ↦ h2 (h ▸ h1)
      simp only [hs, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self _)) (b_orth _).property
    · have hs : s₁ ≠ s₂ := fun h ↦ h1 (h ▸ h2)
      simp only [hs, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self _)) (b_orth _).property
    · change ⟪b_orth (e_rest (⟨_, h1⟩, _)), b_orth (e_rest (⟨_, h2⟩, _))⟫_ℂ = _
      rw [orthonormal_iff_ite.mp b_orth.orthonormal]
      have hiff : ((⟨(finProdFinEquiv.symm s₁).1, h1⟩ : {j : Fin n // j ≠ last}),
            (finProdFinEquiv.symm s₁).2) =
          ((⟨(finProdFinEquiv.symm s₂).1, h2⟩ : {j : Fin n // j ≠ last}),
            (finProdFinEquiv.symm s₂).2) ↔ s₁ = s₂ :=
        ⟨fun h ↦ finProdFinEquiv.symm.injective
          (Prod.ext (congrArg (fun p : {j : Fin n // j ≠ last} × Fin m ↦ p.1.val) h)
            (congrArg (fun p : {j : Fin n // j ≠ last} × Fin m ↦ p.2) h)),
         fun h ↦ by subst h; rfl⟩
      simp only [Equiv.apply_eq_iff_eq, hiff]
  let U : Matrix (Fin (n * m)) (Fin (n * m)) ℂ := Matrix.of fun r s ↦ u s r
  refine ⟨U, Matrix.mem_unitaryGroup_iff'.mpr ?_, fun i a b ↦ ?_⟩
  · ext s₁ s₂
    have horth := orthonormal_iff_ite.mp hu_ortho s₁ s₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Matrix.one_apply] using horth
  · simp only [U, Matrix.of_apply, u, Equiv.symm_apply_apply, ↓reduceDIte, v]

private lemma exists_tunitary_last_block_col {n m p : ℕ} [NeZero n] [NeZero p]
    (C : Fin n → TTensor m m p)
    (hC : ∑ i : Fin n, tprod (C i).conjTranspose (C i) = idTensor m p) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ∃ U : TTensor (n * m) (n * m) p,
      U.IsTUnitary ∧ ∀ i : Fin n, ttensorToBlock U i last = C i := by
  classical
  intro last
  have hslice : ∀ l : Fin p,
      ∃ Ul : Matrix (Fin (n * m)) (Fin (n * m)) ℂ,
        Ul ∈ Matrix.unitaryGroup (Fin (n * m)) ℂ ∧
        ∀ (i : Fin n) (a b : Fin m),
          Ul (finProdFinEquiv (i, a)) (finProdFinEquiv (last, b)) = fourierSlice (C i) l a b := by
    intro l
    have hCl : ∑ i : Fin n, (fourierSlice (C i) l)ᴴ * fourierSlice (C i) l = 1 := by
      have h := congrArg (fun T ↦ fourierSlice T l) hC
      rw [fourierSlice_idTensor] at h
      have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → TTensor m m p),
          fourierSlice (∑ i ∈ s, g i) l = ∑ i ∈ s, fourierSlice (g i) l := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, fourierSlice_add, ih]
      rw [hsum] at h; simpa [fourierSlice_tprod, fourierSlice_conjTranspose] using h
    exact exists_unitary_block_col (fun i ↦ fourierSlice (C i) l) hCl
  choose Ul hUl hUcol using hslice
  refine ⟨ofFourierSlice Ul, (isTUnitary_iff_fourierSlice _).mpr fun l ↦ by simpa using hUl l,
    fun i ↦ fourierSlice_injective ?_⟩
  ext l a b
  have h1 := fourierSlice_blockToTTensor_prod (ttensorToBlock (ofFourierSlice Ul)) l i last a b
  rw [blockToTTensor_ttensorToBlock, fourierSlice_ofFourierSlice] at h1
  rw [← h1, hUcol l i a b]

private lemma spectrum_unitary_conj {m p : ℕ} {X U : TTensor m m p} (hU : U.IsTUnitary) :
    spectrum ℝ (bcirc (tprod (tprod U.conjTranspose X) U)) = spectrum ℝ (bcirc X) := by
  have ⟨hU1, hU2⟩ := (TTensor.isTUnitary_iff_bcirc U).mp hU
  have hu1 : IsUnit (bcirc U) := ⟨⟨bcirc U, (bcirc U)ᴴ, hU2, hU1⟩, rfl⟩
  have hu2 : IsUnit (bcirc U)ᴴ := ⟨⟨(bcirc U)ᴴ, bcirc U, hU1, hU2⟩, rfl⟩
  ext x
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, bcirc_tprod, bcirc_conjTranspose]
  have heq : x • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) -
      (bcirc U)ᴴ * bcirc X * bcirc U = (bcirc U)ᴴ * (x • 1 - bcirc X) * bcirc U := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU1]
  rw [heq]
  constructor <;> intro h hu
  · exact h ((hu2.mul hu).mul hu1)
  · apply h
    have hback : bcirc U * ((bcirc U)ᴴ * (x • 1 - bcirc X) * bcirc U) * (bcirc U)ᴴ =
        x • 1 - bcirc X := by
      calc _ = (bcirc U * (bcirc U)ᴴ) * (x • 1 - bcirc X) * (bcirc U * (bcirc U)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = x • 1 - bcirc X := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rw [← hback]; exact (hu1.mul hu).mul hu2

private lemma cfcTensor_unitary_conj {m p : ℕ} [NeZero p] {X U : TTensor m m p}
    (hX : X.IsTHermitian) (hU : U.IsTUnitary) (f : ℝ → ℝ) :
    (tprod (tprod U.conjTranspose X) U).cfcTensor f =
      tprod (tprod U.conjTranspose (X.cfcTensor f)) U := by
  have hY : (tprod (tprod U.conjTranspose X) U).IsTHermitian := isTHermitian_conj_tprod hX U
  have ⟨hU1, hU2⟩ := (TTensor.isTUnitary_iff_bcirc U).mp hU
  have hinter : bcirc X * bcirc U = bcirc U * bcirc (tprod (tprod U.conjTranspose X) U) := by
    rw [bcirc_tprod, bcirc_tprod, bcirc_conjTranspose]
    calc bcirc X * bcirc U
        = (bcirc U * (bcirc U)ᴴ) * bcirc X * bcirc U := by rw [hU2, Matrix.one_mul]
      _ = bcirc U * ((bcirc U)ᴴ * bcirc X * bcirc U) := by simp only [Matrix.mul_assoc]
  have hcfc := ((TTensor.isTHermitian_iff_bcirc X).mp hX).cfc_mul_eq_mul_cfc
    ((TTensor.isTHermitian_iff_bcirc _).mp hY) hinter f
  apply bcirc_injective
  calc
    bcirc ((tprod (tprod U.conjTranspose X) U).cfcTensor f)
      = ((bcirc U)ᴴ * bcirc U) * cfc f (bcirc (tprod (tprod U.conjTranspose X) U)) := by
          rw [bcirc_cfcTensor f hY, hU1, Matrix.one_mul]
    _ = (bcirc U)ᴴ * (bcirc U * cfc f (bcirc (tprod (tprod U.conjTranspose X) U))) := by
          rw [Matrix.mul_assoc]
    _ = (bcirc U)ᴴ * cfc f (bcirc X) * bcirc U := by rw [← hcfc, Matrix.mul_assoc]
    _ = bcirc (tprod (tprod U.conjTranspose (X.cfcTensor f)) U) := by
          rw [bcirc_tprod, bcirc_tprod, bcirc_conjTranspose, bcirc_cfcTensor f hX]

private lemma cfcTensor_blockToTTensor_blockDiag {n m p : ℕ} [NeZero p]
    (X : Fin n → TTensor m m p) (hX : ∀ i, (X i).IsTHermitian) (f : ℝ → ℝ) :
    (blockToTTensor (blockDiag X)).cfcTensor f =
      blockToTTensor (blockDiag fun i ↦ (X i).cfcTensor f) := by
  have hH := isTHermitian_blockToTTensor_blockDiag X hX
  apply bcirc_injective; ext ⟨t₁, r⟩ ⟨t₂, s⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [bcirc_cfcTensor f hH]
  let E : Matrix (Fin p × Fin (n * m)) (Fin p × Fin m) ℂ :=
    Matrix.of fun pr tc ↦ if pr = (tc.1, finProdFinEquiv (j, tc.2)) then 1 else 0
  have hinter : bcirc (blockToTTensor (blockDiag X)) * E = E * bcirc (X j) := by
    ext ⟨u, v⟩ ⟨w, c⟩
    obtain ⟨⟨k, d⟩, rfl⟩ := finProdFinEquiv.surjective v
    simp only [Matrix.mul_apply, E, Matrix.of_apply]
    rw [Finset.sum_eq_single (w, finProdFinEquiv (j, c))]
    · simp only [↓reduceIte, mul_one, bcirc_apply, blockToTTensor_apply_prod, blockDiag_apply]
      by_cases hkj : k = j
      · subst hkj
        rw [Finset.sum_eq_single (u, d)]
        · simp
        · rintro ⟨s', e⟩ _ hne
          have hne' : (u, finProdFinEquiv (k, d)) ≠ (s', finProdFinEquiv (k, e)) := fun h ↦
            hne (Prod.ext (congrArg Prod.fst h).symm
              (congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.snd h))).symm)
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hkj, ↓reduceIte, zero_apply]
        exact (Finset.sum_eq_zero fun x _ ↦ by
          have hne : (u, finProdFinEquiv (k, d)) ≠ (x.1, finProdFinEquiv (j, x.2)) :=
            fun h ↦ hkj (congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.snd h)))
          simp [hne]).symm
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcfc := congrFun (congrFun (((TTensor.isTHermitian_iff_bcirc _).mp hH).cfc_mul_eq_mul_cfc
    ((TTensor.isTHermitian_iff_bcirc _).mp (hX j)) hinter f) (t₁, finProdFinEquiv (i, a))) (t₂, b)
  simp only [Matrix.mul_apply, E, Matrix.of_apply] at hcfc
  rw [Finset.sum_eq_single (t₂, finProdFinEquiv (j, b))] at hcfc
  · simp only [↓reduceIte, mul_one] at hcfc
    rw [hcfc, bcirc_apply, blockToTTensor_apply_prod, blockDiag_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (t₁, a)]
      · simp only [↓reduceIte, one_mul, ← bcirc_cfcTensor f (hX i), bcirc_apply]
      · rintro ⟨s', e⟩ _ hne
        have hne' : (t₁, finProdFinEquiv (i, a)) ≠ (s', finProdFinEquiv (i, e)) := fun h ↦
          hne (Prod.ext (congrArg Prod.fst h).symm
            (congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.snd h))).symm)
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hij, ↓reduceIte, zero_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hne : (t₁, finProdFinEquiv (i, a)) ≠ (x.1, finProdFinEquiv (j, x.2)) :=
          fun h ↦ hij (congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.snd h)))
        simp [hne]
  · intro x _ hx; simp [hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma le_diag_block_of_le {n m p : ℕ} {A B : TTensor (n * m) (n * m) p}
    (hAB : A ≤ B) (i₀ : Fin n) : ttensorToBlock A i₀ i₀ ≤ ttensorToBlock B i₀ i₀ := by
  rw [le_iff_bcirc_le, Matrix.le_iff, ← bcirc_sub] at hAB ⊢
  have heq : bcirc (ttensorToBlock B i₀ i₀ - ttensorToBlock A i₀ i₀) =
      (bcirc (B - A)).submatrix (fun ta : Fin p × Fin m ↦ (ta.1, finProdFinEquiv (i₀, ta.2)))
        (fun ta : Fin p × Fin m ↦ (ta.1, finProdFinEquiv (i₀, ta.2))) := by
    ext ⟨t₁, a⟩ ⟨t₂, b⟩; simp [bcirc_apply, ttensorToBlock_apply]
  rw [heq]
  exact hAB.submatrix fun ta : Fin p × Fin m ↦ (ta.1, finProdFinEquiv (i₀, ta.2))

private lemma ttensorToBlock_conj_blockDiag_last {n m p : ℕ}
    (U : TTensor (n * m) (n * m) p) (X C : Fin n → TTensor m m p) (last : Fin n)
    (hUcol : ∀ i, ttensorToBlock U i last = C i) :
    ttensorToBlock (tprod (tprod U.conjTranspose (blockToTTensor (blockDiag X))) U) last last =
      ∑ i : Fin n, tprod (tprod (C i).conjTranspose (X i)) (C i) := by
  have heq : tprod (tprod U.conjTranspose (blockToTTensor (blockDiag X))) U =
      blockToTTensor (blockTProd (blockTProd (blockConjTranspose (ttensorToBlock U))
        (blockDiag X)) (ttensorToBlock U)) := by simp
  rw [heq, ttensorToBlock_blockToTTensor, blockTProd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockTProd_apply, Finset.sum_eq_single i]
  · simp [blockConjTranspose_apply, blockDiag_apply, hUcol]
  · intro r _ hri; simp [blockDiag_apply, hri]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Hermiticity of the congruence sum `∑ i, C_iᴴ ⋆ X_i ⋆ C_i` for Hermitian `X_i`. -/
theorem isTHermitian_sum_conj_tprod {n m p : ℕ} (X C : Fin n → TTensor m m p)
    (hX : ∀ i, (X i).IsTHermitian) :
    (∑ i : Fin n, tprod (tprod (C i).conjTranspose (X i)) (C i)).IsTHermitian := by
  classical
  have hsum : ∀ (s : Finset (Fin n)),
      (∑ i ∈ s, tprod (tprod (C i).conjTranspose (X i)) (C i)).IsTHermitian := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [TTensor.isTHermitian_iff_bcirc, Matrix.isHermitian_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact isTHermitian_add (isTHermitian_conj_tprod (hX a) (C a)) ih
  exact hsum Finset.univ

/-- Spectral containment of the congruence sum `∑ i, C_iᴴ ⋆ X_i ⋆ C_i` in a convex set `I` when
each Hermitian `X_i` has `bcirc` spectrum in `I` and `∑ i, C_iᴴ ⋆ C_i = I_{mmp}`. -/
theorem spectrum_sum_conj_tprod_subset {n m p : ℕ}
    {I : Set ℝ} (hI : Convex ℝ I) (X C : Fin n → TTensor m m p)
    (hX : ∀ i, (X i).IsTHermitian) (hXI : ∀ i, spectrum ℝ (bcirc (X i)) ⊆ I)
    (hC : ∑ i : Fin n, tprod (C i).conjTranspose (C i) = idTensor m p) :
    spectrum ℝ (bcirc (∑ i : Fin n, tprod (tprod (C i).conjTranspose (X i)) (C i))) ⊆ I := by
  let S := ∑ i : Fin n, tprod (tprod (C i).conjTranspose (X i)) (C i)
  have hbS := (TTensor.isTHermitian_iff_bcirc S).mp (isTHermitian_sum_conj_tprod X C hX)
  intro μ hμ; rw [hbS.spectrum_real_eq_range_eigenvalues] at hμ; rcases hμ with ⟨idx, rfl⟩
  let v := hbS.eigenvectorBasis idx
  have hv1 : ‖v‖ = 1 := hbS.eigenvectorBasis.norm_eq_one idx
  let vi : Fin n → EuclideanSpace ℂ (Fin p × Fin m) := fun i ↦ (bcirc (C i)).toEuclideanLin v
  have hnorm_sum : ∑ i : Fin n, ‖vi i‖ ^ 2 = 1 := by
    have h1 : ∀ i : Fin n,
        ⟪vi i, vi i⟫_ℂ = ⟪v, ((bcirc (C i))ᴴ * bcirc (C i)).toEuclideanLin v⟫_ℂ := fun i ↦ by
        have hcomp : ((bcirc (C i))ᴴ * bcirc (C i)).toEuclideanLin v =
            (bcirc (C i))ᴴ.toEuclideanLin (vi i) := by
          ext r; simp [vi, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
        rw [hcomp, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hsum : ∑ i : Fin n, ⟪vi i, vi i⟫_ℂ = ⟪v, v⟫_ℂ := by
      simp_rw [h1, ← inner_sum]
      have hmat : ∑ i : Fin n, (bcirc (C i))ᴴ * bcirc (C i) = 1 := by
        have := congrArg bcirc hC
        simpa [bcirc_sum, bcirc_tprod, bcirc_conjTranspose, bcirc_idTensor] using this
      have hlin : ∑ i : Fin n, ((bcirc (C i))ᴴ * bcirc (C i)).toEuclideanLin v = v := by
        ext r
        have := congrFun (congrArg (· *ᵥ v.ofLp) hmat) r
        simpa [Matrix.toEuclideanLin, Matrix.sum_mulVec] using this
      rw [hlin]
    have hre := congrArg RCLike.re hsum
    simp only [map_sum, ← norm_sq_eq_re_inner (𝕜 := ℂ), hv1, one_pow] at hre
    exact hre
  have hre_val : hbS.eigenvalues idx =
      ∑ ij : Fin n × (Fin p × Fin m),
        ‖⟪((TTensor.isTHermitian_iff_bcirc (X ij.1)).mp (hX ij.1)).eigenvectorBasis ij.2,
          vi ij.1⟫_ℂ‖ ^ 2 •
        ((TTensor.isTHermitian_iff_bcirc (X ij.1)).mp (hX ij.1)).eigenvalues ij.2 := by
    have hreS : hbS.eigenvalues idx = RCLike.re ⟪v, (bcirc S).toEuclideanLin v⟫_ℂ := by
      rw [toEuclideanLin_eigenvectorBasis_jk hbS idx, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hv1]; simp
    have hSlin : (bcirc S).toEuclideanLin v =
        ∑ i : Fin n, (bcirc (C i))ᴴ.toEuclideanLin ((bcirc (X i)).toEuclideanLin (vi i)) := by
      ext r; simp [S, vi, bcirc_sum, Matrix.toEuclideanLin, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hreS, hSlin, inner_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      re_inner_eq_sum_eigenvalues ((TTensor.isTHermitian_iff_bcirc (X i)).mp (hX i)) (vi i)]
    simp only [smul_eq_mul]
  rw [hre_val]
  refine hI.sum_mem (fun _ _ ↦ sq_nonneg _) ?_ fun ij _ ↦
    hXI ij.1 (((TTensor.isTHermitian_iff_bcirc (X ij.1)).mp
      (hX ij.1)).spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self ij.2)
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin p × Fin m,
        ‖⟪((TTensor.isTHermitian_iff_bcirc (X i)).mp (hX i)).eigenvectorBasis j, vi i⟫_ℂ‖ ^ 2 =
      ‖vi i‖ ^ 2 := fun i ↦
    ((TTensor.isTHermitian_iff_bcirc (X i)).mp (hX i)).eigenvectorBasis.sum_sq_norm_inner_right
      (vi i)
  simp_rw [hrow]
  exact hnorm_sum

/-- **Jensen's T-product operator inequality**:
if `I` is convex, `f` is T-product tensor convex on `I`, `X_i` are Hermitian with `bcirc`
spectrum in `I`, and `∑ i, C_iᴴ ⋆ C_i = I_{mmp}`, then
`(∑ i, C_iᴴ ⋆ X_i ⋆ C_i).cfcTensor f ≤ ∑ i, C_iᴴ ⋆ (X_i.cfcTensor f) ⋆ C_i`.
In finite dimensions continuity of `f` on `I` is not needed. -/
theorem jensen_ttensor_inequality {n m p : ℕ} [NeZero n] [NeZero p]
    {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} (hf : IsTTensorConvexOn I f)
    (X C : Fin n → TTensor m m p)
    (hX : ∀ i, (X i).IsTHermitian) (hXI : ∀ i, spectrum ℝ (bcirc (X i)) ⊆ I)
    (hC : ∑ i : Fin n, tprod (C i).conjTranspose (C i) = idTensor m p) :
    (∑ i : Fin n, tprod (tprod (C i).conjTranspose (X i)) (C i)).cfcTensor f ≤
      ∑ i : Fin n, tprod (tprod (C i).conjTranspose ((X i).cfcTensor f)) (C i) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  obtain ⟨U, hU, hUcol⟩ := exists_tunitary_last_block_col C hC
  let Xbar := blockToTTensor (blockDiag X)
  let Y := tprod (tprod U.conjTranspose Xbar) U
  have hXbar_H : Xbar.IsTHermitian := isTHermitian_blockToTTensor_blockDiag X hX
  have hY_H : Y.IsTHermitian := isTHermitian_conj_tprod hXbar_H U
  have hY_I : spectrum ℝ (bcirc Y) ⊆ I :=
    (spectrum_unitary_conj hU).trans_subset
      (spectrum_bcirc_blockToTTensor_blockDiag_subset X hX hXI)
  let D : Fin n → TTensor (n * m) (n * m) p :=
    fun k ↦ blockToTTensor (diagUnitaryBlockPow n m p k)
  let Z : Fin n → TTensor (n * m) (n * m) p :=
    fun k ↦ tprod (tprod (D k).conjTranspose Y) (D k)
  have hD_unit : ∀ k : Fin n, (D k).IsTUnitary :=
    fun k ↦ isTUnitary_blockToTTensor_diagUnitaryBlockPow n m p k
  have hD_inv : ∀ k : Fin n,
      blockToTTensor (diagUnitaryBlockInvPow n m p k) = (D k).conjTranspose :=
    fun k ↦ by
      rw [diagUnitaryBlockInvPow_eq_phaseDiag, ← phaseDiag_conjTranspose,
        ← diagUnitaryBlockPow_eq_phaseDiag, blockToTTensor_blockConjTranspose]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hconv := cfcTensor_sum_convex_le hI hf Finset.univ (fun _ : Fin n ↦ (n : ℝ)⁻¹) Z
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne'])
    (fun k _ ↦ isTHermitian_conj_tprod hY_H (D k))
    (fun k _ ↦ (spectrum_unitary_conj (hD_unit k)).trans_subset hY_I)
  have hle_big : ((n : ℝ)⁻¹ • ∑ k : Fin n, Z k).cfcTensor f ≤
      (n : ℝ)⁻¹ • ∑ k : Fin n, (Z k).cfcTensor f := by simpa only [Finset.smul_sum] using hconv.2.2
  have hYdiag_H : ∀ i : Fin n, (ttensorToBlock Y i i).IsTHermitian := fun i ↦ by
    rw [TTensor.isTHermitian_def]
    have h1 := congrFun (congrFun (congrArg ttensorToBlock
      ((TTensor.isTHermitian_def Y).mp hY_H)) i) i
    have h2 : ttensorToBlock Y.conjTranspose = blockConjTranspose (ttensorToBlock Y) := by
      conv_lhs => rw [← blockToTTensor_ttensorToBlock Y]
      rw [← blockToTTensor_blockConjTranspose, ttensorToBlock_blockToTTensor]
    rwa [h2, blockConjTranspose_apply] at h1
  have hlhs_eq : ((n : ℝ)⁻¹ • ∑ k : Fin n, Z k).cfcTensor f =
      blockToTTensor (blockDiag fun i ↦ (ttensorToBlock Y i i).cfcTensor f) := by
    rw [show (n : ℝ)⁻¹ • ∑ k : Fin n, Z k = blockToTTensor (blockDiag fun i ↦ ttensorToBlock Y i i)
      by simpa only [Z, hD_inv] using blockToTTensor_diag_average_eq Y,
      cfcTensor_blockToTTensor_blockDiag _ hYdiag_H f]
  have hrhs_eq : (n : ℝ)⁻¹ • ∑ k : Fin n, (Z k).cfcTensor f =
      blockToTTensor (blockDiag fun i ↦ ttensorToBlock (Y.cfcTensor f) i i) := by
    have hterm : ∀ k : Fin n, (Z k).cfcTensor f =
        tprod (tprod (blockToTTensor (diagUnitaryBlockInvPow n m p k)) (Y.cfcTensor f))
          (blockToTTensor (diagUnitaryBlockPow n m p k)) := fun k ↦ by
      rw [hD_inv k]; exact cfcTensor_unitary_conj hY_H (hD_unit k) f
    simp_rw [hterm]; exact blockToTTensor_diag_average_eq (Y.cfcTensor f)
  rw [hlhs_eq, hrhs_eq] at hle_big
  have hblock := le_diag_block_of_le hle_big last
  simp only [ttensorToBlock_blockToTTensor, blockDiag_apply, ↓reduceIte] at hblock
  have hYflast : ttensorToBlock (Y.cfcTensor f) last last =
      ∑ i : Fin n, tprod (tprod (C i).conjTranspose ((X i).cfcTensor f)) (C i) := by
    rw [cfcTensor_unitary_conj hXbar_H hU f, cfcTensor_blockToTTensor_blockDiag X hX f]
    exact ttensorToBlock_conj_blockDiag_last U (fun i ↦ (X i).cfcTensor f) C last hUcol
  rwa [ttensorToBlock_conj_blockDiag_last U X C last hUcol, hYflast] at hblock

/-- Concave counterpart of Jensen's T-product operator inequality: for `IsTTensorConcaveOn I f`,
`∑ i, C_iᴴ ⋆ (X_i.cfcTensor f) ⋆ C_i ≤ (∑ i, C_iᴴ ⋆ X_i ⋆ C_i).cfcTensor f`. -/
theorem jensen_ttensor_inequality_concave {n m p : ℕ} [NeZero n] [NeZero p]
    {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} (hf : IsTTensorConcaveOn I f)
    (X C : Fin n → TTensor m m p)
    (hX : ∀ i, (X i).IsTHermitian) (hXI : ∀ i, spectrum ℝ (bcirc (X i)) ⊆ I)
    (hC : ∑ i : Fin n, tprod (C i).conjTranspose (C i) = idTensor m p) :
    ∑ i : Fin n, tprod (tprod (C i).conjTranspose ((X i).cfcTensor f)) (C i) ≤
      (∑ i : Fin n, tprod (tprod (C i).conjTranspose (X i)) (C i)).cfcTensor f := by
  have hneg_cfc : ∀ {A : TTensor m m p}, A.IsTHermitian →
      A.cfcTensor (fun x ↦ -f x) = -(A.cfcTensor f) := fun {A} hA ↦ by
    have hbA := (TTensor.isTHermitian_iff_bcirc A).mp hA
    apply bcirc_injective
    rw [bcirc_cfcTensor _ hA, bcirc_neg, bcirc_cfcTensor f hA, hbA.cfc_eq, hbA.cfc_eq,
      Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Unitary.conjStarAlgAut_apply, ← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hle := jensen_ttensor_inequality hI ((isTTensorConcaveOn_def I f).mp hf) X C hX hXI hC
  rw [hneg_cfc (isTHermitian_sum_conj_tprod X C hX)] at hle
  have hrhs : ∑ i : Fin n, tprod (tprod (C i).conjTranspose ((X i).cfcTensor (fun x ↦ -f x)))
      (C i) = -(∑ i : Fin n, tprod (tprod (C i).conjTranspose ((X i).cfcTensor f)) (C i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hneg_cfc (hX i)]; apply bcirc_injective; simp
  rw [hrhs] at hle; exact neg_le_neg_iff.mp hle

/-! ### 3. Theorem 1.4: Klein's T-Product Inequality -/

/-- Convexity of the Klein line function `t ↦ Re Tr(f(D + t • (C - D)))`. -/
theorem convexOn_klein_line {m p : ℕ} [NeZero p] {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {C D : TTensor m m p} (hC : C.IsTHermitian) (hD : D.IsTHermitian) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ((D + t • (C - D)).cfcTensor f).trace.re) := by
  have hH : ∀ t : ℝ, (D + t • (C - D)).IsTHermitian := fun t ↦ by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_add, bcirc_smul_real, bcirc_sub]
    have hsub := ((TTensor.isTHermitian_iff_bcirc C).mp hC).sub
      ((TTensor.isTHermitian_iff_bcirc D).mp hD)
    refine ((TTensor.isTHermitian_iff_bcirc D).mp hD).add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hsub.eq]
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : D + (a • t₁ + b • t₂) • (C - D) =
      a • (D + t₁ • (C - D)) + b • (D + t₂ • (C - D)) := by
    have hD1 : a • D + b • D = D := by rw [← add_smul, hab, one_smul]
    simp only [smul_eq_mul, smul_add, add_smul, mul_smul]; rw [add_add_add_comm, hD1]
  change ((D + (a • t₁ + b • t₂) • (C - D)).cfcTensor f).trace.re ≤
    a • ((D + t₁ • (C - D)).cfcTensor f).trace.re + b • ((D + t₂ • (C - D)).cfcTensor f).trace.re
  rw [hcomb]
  exact (convexOn_re_trace_cfcTensor hf).2 (hH t₁) (hH t₂) ha hb hab

private lemma convex_sub_tangent_nonneg {I : Set ℝ} {f f' : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hf' : HasDerivAt f (f' y) y) : 0 ≤ f x - f y - (x - y) * f' y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · let g : ℝ → ℝ := fun t ↦ f (y + t * (x - y))
    have hg : HasDerivAt g ((x - y) * f' y) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ y + t * (x - y)) (0 + 1 * (x - y)) 0 :=
        (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).mul_const (x - y))
      rw [zero_add, one_mul] at hlin
      have hcomp := HasDerivAt.comp (0 : ℝ)
        (show HasDerivAt f (f' y) (y + (0 : ℝ) * (x - y)) by simpa using hf') hlin
      simpa only [g, Function.comp_def, mul_comm] using hcomp
    have htend : Filter.Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 ((x - y) * f' y)) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using hg.tendsto_slope_zero_right
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (g t - g 0) / t ≤ f x - f y := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hpt : y + t * (x - y) = (1 - t) • y + t • x := by simp [smul_eq_mul]; ring
      have hc := hf.2 hy hx (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      simp only [smul_eq_mul] at hc
      have hgt : g t ≤ (1 - t) * f y + t * f x := by dsimp only [g]; rwa [hpt]
      have hg0 : g 0 = f y := by simp [g]
      rw [hg0, div_le_iff₀ ht0]; linarith
    linarith [le_of_tendsto htend hle]

private lemma strictConvex_sub_tangent_pos {I : Set ℝ} {f f' : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y)
    (hf' : HasDerivAt f (f' y) y) : 0 < f x - f y - (x - y) * f' y := by
  let z : ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz : z ∈ I := hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hlt : f z < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
    simpa [z, smul_eq_mul] using hf.2 hx hy hxy (by norm_num) (by norm_num) (by norm_num)
  have hweak := convex_sub_tangent_nonneg hf.convexOn hz hy hf'
  have hzy : z - y = (1 / 2 : ℝ) * (x - y) := by simp [z, smul_eq_mul]; ring
  rw [hzy] at hweak; linarith

private lemma trace_eq_sum_inner_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    M.trace = ∑ j : ι, ⟪hB.eigenvectorBasis j, M.toEuclideanLin (hB.eigenvectorBasis j)⟫_ℂ := by
  let U : Matrix ι ι ℂ := hB.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have htr : M.trace = (Uᴴ * M * U).trace := by
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change ∑ s : ι, (∑ r : ι, star (U r j) * M r s) * U s j =
    ∑ r : ι, star ((hB.eigenvectorBasis j) r) * (∑ s : ι, M r s * (hB.eigenvectorBasis j) s)
  simp_rw [← hB.eigenvectorUnitary_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma toEuclideanLin_cfc_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (g : ℝ → ℝ) (j : ι) :
    (cfc g B).toEuclideanLin (hB.eigenvectorBasis j) =
      (g (hB.eigenvalues j) : ℂ) • hB.eigenvectorBasis j := by
  let U : Matrix ι ι ℂ := hB.eigenvectorUnitary
  ext r
  rw [hB.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change ((U * Matrix.diagonal (RCLike.ofReal ∘ g ∘ hB.eigenvalues) * star U) *ᵥ
    ⇑(hB.eigenvectorBasis j)) r = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hB.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single,
    Matrix.mulVec_single]
  simp [U, mul_comm]

private lemma matrix_klein_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (f f' : ℝ → ℝ) :
    (cfc f A - cfc f B - (A - B) * cfc f' B).trace.re =
      ∑ i : ι, ∑ j : ι, ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
        (f (hA.eigenvalues i) - f (hB.eigenvalues j) -
          (hA.eigenvalues i - hB.eigenvalues j) * f' (hB.eigenvalues j)) := by
  let u := hA.eigenvectorBasis; let v := hB.eigenvectorBasis
  let w : ι → ι → ℝ := fun i j ↦ ‖⟪u i, v j⟫_ℂ‖ ^ 2
  have hw_row : ∀ i : ι, ∑ j : ι, w i j = 1 := fun i ↦ by
    have h := v.sum_sq_norm_inner_right (u i)
    simp only [u.norm_eq_one i, one_pow] at h; simpa [w, norm_inner_symm] using h
  have hw_col : ∀ j : ι, ∑ i : ι, w i j = 1 := fun j ↦ by
    simpa [w, v.norm_eq_one j] using u.sum_sq_norm_inner_right (v j)
  have htrA : (cfc f A).trace.re = ∑ i : ι, ∑ j : ι, w i j * f (hA.eigenvalues i) := by
    rw [hA.trace_cfc f, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hw_row i, one_mul]; simp
  have htrB : (cfc f B).trace.re = ∑ i : ι, ∑ j : ι, w i j * f (hB.eigenvalues j) := by
    rw [hB.trace_cfc f, Complex.re_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hw_col j, one_mul]; simp
  have htrD : ((A - B) * cfc f' B).trace.re =
      ∑ i : ι, ∑ j : ι,
        w i j * ((hA.eigenvalues i - hB.eigenvalues j) * f' (hB.eigenvalues j)) := by
    rw [trace_eq_sum_inner_basis ((A - B) * cfc f' B) hB, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ((A - B) * cfc f' B).toEuclideanLin (v j) =
        (f' (hB.eigenvalues j) : ℂ) • (A.toEuclideanLin (v j) - (hB.eigenvalues j : ℂ) • v j) := by
      have hcomp : ((A - B) * cfc f' B).toEuclideanLin (v j) =
          (A - B).toEuclideanLin ((cfc f' B).toEuclideanLin (v j)) := by
        ext r; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      have hsub : (A - B).toEuclideanLin (v j) =
          A.toEuclideanLin (v j) - B.toEuclideanLin (v j) := by
        ext r; simp [Matrix.toEuclideanLin]
      rw [hcomp, toEuclideanLin_cfc_eigenvectorBasis hB f' j, map_smul, hsub,
        toEuclideanLin_eigenvectorBasis_jk hB j]
    rw [hmul, inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      v.norm_eq_one j]
    have hμ : hB.eigenvalues j = ∑ i : ι, w i j * hB.eigenvalues j := by
      rw [← Finset.sum_mul, hw_col j, one_mul]
    calc
      (((f' (hB.eigenvalues j) : ℂ) *
          (⟪v j, A.toEuclideanLin (v j)⟫_ℂ - (hB.eigenvalues j : ℂ) * ((1 : ℝ) : ℂ) ^ 2))).re
        = f' (hB.eigenvalues j) *
            (RCLike.re ⟪v j, A.toEuclideanLin (v j)⟫_ℂ - hB.eigenvalues j) := by
          simp [Complex.mul_re]
      _ = f' (hB.eigenvalues j) *
            ((∑ i : ι, w i j * hA.eigenvalues i) - ∑ i : ι, w i j * hB.eigenvalues j) := by
          rw [re_inner_eq_sum_eigenvalues hA (v j), ← hμ]
      _ = ∑ i : ι, w i j * ((hA.eigenvalues i - hB.eigenvalues j) * f' (hB.eigenvalues j)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re, htrA, htrB, htrD]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring

/-- **Klein's T-product inequality on a convex set `I`**: for Hermitian tensors `C, D` whose
`bcirc` spectra lie in `I` and convex differentiable `f` on `I`,
`0 ≤ Re Tr(f(C) - f(D) - (C - D) ⋆ f'(D))`. -/
theorem klein_ttensor_inequality_on {m p : ℕ} [NeZero p] {I : Set ℝ} {f f' : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) (hf' : ∀ x ∈ I, HasDerivAt f (f' x) x)
    {C D : TTensor m m p} (hC : C.IsTHermitian) (hD : D.IsTHermitian)
    (hCI : spectrum ℝ (bcirc C) ⊆ I) (hDI : spectrum ℝ (bcirc D) ⊆ I) :
    0 ≤ (C.cfcTensor f - D.cfcTensor f - tprod (C - D) (D.cfcTensor f')).trace.re := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hbD := (TTensor.isTHermitian_iff_bcirc D).mp hD
  rw [TTensor.trace_def, bcirc_sub, bcirc_sub, bcirc_tprod, bcirc_sub,
    bcirc_cfcTensor f hC, bcirc_cfcTensor f hD, bcirc_cfcTensor f' hD,
    matrix_klein_expansion hbC hbD f f']
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hiI := hCI (hbC.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i)
  have hjI := hDI (hbD.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self j)
  exact mul_nonneg (sq_nonneg _) (convex_sub_tangent_nonneg hf hiI hjI (hf' _ hjI))

/-- **Klein's T-product equality characterization on a convex set `I`**: under
`StrictConvexOn ℝ I f`, equality holds in Klein's inequality iff `C = D`. -/
theorem klein_ttensor_eq_iff_on {m p : ℕ} [NeZero p] {I : Set ℝ} {f f' : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) (hf' : ∀ x ∈ I, HasDerivAt f (f' x) x)
    {C D : TTensor m m p} (hC : C.IsTHermitian) (hD : D.IsTHermitian)
    (hCI : spectrum ℝ (bcirc C) ⊆ I) (hDI : spectrum ℝ (bcirc D) ⊆ I) :
    (C.cfcTensor f - D.cfcTensor f - tprod (C - D) (D.cfcTensor f')).trace.re = 0 ↔ C = D := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hbD := (TTensor.isTHermitian_iff_bcirc D).mp hD
  rw [TTensor.trace_def, bcirc_sub, bcirc_sub, bcirc_tprod, bcirc_sub,
    bcirc_cfcTensor f hC, bcirc_cfcTensor f hD, bcirc_cfcTensor f' hD,
    matrix_klein_expansion hbC hbD f f'] at heq
  have hterm_nn : ∀ i j : Fin p × Fin m,
      0 ≤ ‖⟪hbC.eigenvectorBasis i, hbD.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
        (f (hbC.eigenvalues i) - f (hbD.eigenvalues j) -
          (hbC.eigenvalues i - hbD.eigenvalues j) * f' (hbD.eigenvalues j)) := fun i j ↦ by
    have hiI := hCI (hbC.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i)
    have hjI := hDI (hbD.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self j)
    exact mul_nonneg (sq_nonneg _) (convex_sub_tangent_nonneg hf.convexOn hiI hjI (hf' _ hjI))
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn i j).mp heq
  have hlin : (bcirc C).toEuclideanLin = (bcirc D).toEuclideanLin := by
    refine hbD.eigenvectorBasis.toBasis.ext fun j ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    let u := hbC.eigenvectorBasis; let v := hbD.eigenvectorBasis
    have hv_exp : v j = ∑ i : Fin p × Fin m, ⟪u i, v j⟫_ℂ • u i := (u.sum_repr' (v j)).symm
    rw [toEuclideanLin_eigenvectorBasis_jk hbD j]
    conv_lhs => rw [hv_exp]
    conv_rhs => rw [hv_exp]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis_jk hbC i, smul_smul, smul_smul]
    by_cases hij : hbC.eigenvalues i = hbD.eigenvalues j
    · rw [hij, mul_comm]
    · have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn i k).mp
        (hi0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
      have hiI := hCI (hbC.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i)
      have hjI := hDI (hbD.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self j)
      have hpos := strictConvex_sub_tangent_pos hf hiI hjI hij (hf' _ hjI)
      have hinner0 : ⟪u i, v j⟫_ℂ = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_right hpos.ne'))
      simp [hinner0]
  exact bcirc_injective (Matrix.toEuclideanLin.injective hlin)

private lemma spectrum_subset_Ioi_of_isTPD {m p : ℕ} {C : TTensor m m p} (hC : C.IsTPD) :
    spectrum ℝ (bcirc C) ⊆ Set.Ioi 0 := by
  have hbC := (TTensor.isTPD_iff_bcirc C).mp hC
  rw [hbC.isHermitian.spectrum_real_eq_range_eigenvalues, Set.range_subset_iff]
  exact hbC.isHermitian.posDef_iff_eigenvalues_pos.mp hbC

/-- **Klein's T-product inequality (Hermitian case on `ℝ`)**: for all Hermitian `C, D` and
differentiable convex `f : ℝ → ℝ`, `0 ≤ Re Tr(f(C) - f(D) - (C - D) ⋆ f'(D))`. -/
theorem klein_ttensor_inequality {m p : ℕ} [NeZero p] {f f' : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf' : ∀ x, HasDerivAt f (f' x) x)
    {C D : TTensor m m p} (hC : C.IsTHermitian) (hD : D.IsTHermitian) :
    0 ≤ (C.cfcTensor f - D.cfcTensor f - tprod (C - D) (D.cfcTensor f')).trace.re :=
  klein_ttensor_inequality_on hf (fun x _ ↦ hf' x) hC hD (Set.subset_univ _) (Set.subset_univ _)

/-- **Klein's T-product equality case (Hermitian case on `ℝ`)**: for Hermitian `C, D` and
differentiable strictly convex `f : ℝ → ℝ`, equality holds in Klein's inequality iff `C = D`. -/
theorem klein_ttensor_eq_iff {m p : ℕ} [NeZero p] {f f' : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (hf' : ∀ x, HasDerivAt f (f' x) x)
    {C D : TTensor m m p} (hC : C.IsTHermitian) (hD : D.IsTHermitian) :
    (C.cfcTensor f - D.cfcTensor f - tprod (C - D) (D.cfcTensor f')).trace.re = 0 ↔ C = D :=
  klein_ttensor_eq_iff_on hf (fun x _ ↦ hf' x) hC hD (Set.subset_univ _) (Set.subset_univ _)

/-- **Klein's T-product inequality (TPD case on `(0, ∞)`)**: for all TPD `C, D` and
differentiable convex `f : (0, ∞) → ℝ`, `0 ≤ Re Tr(f(C) - f(D) - (C - D) ⋆ f'(D))`. -/
theorem klein_ttensor_inequality_tpd {m p : ℕ} [NeZero p] {f f' : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf' : ∀ x > 0, HasDerivAt f (f' x) x)
    {C D : TTensor m m p} (hC : C.IsTPD) (hD : D.IsTPD) :
    0 ≤ (C.cfcTensor f - D.cfcTensor f - tprod (C - D) (D.cfcTensor f')).trace.re :=
  klein_ttensor_inequality_on hf (fun x hx ↦ hf' x (Set.mem_Ioi.mp hx))
    hC.isTHermitian hD.isTHermitian (spectrum_subset_Ioi_of_isTPD hC)
    (spectrum_subset_Ioi_of_isTPD hD)

/-- **Klein's T-product equality case (TPD case on `(0, ∞)`)**: for TPD `C, D` and
differentiable strictly convex `f : (0, ∞) → ℝ`, equality holds in Klein's inequality iff
`C = D`. -/
theorem klein_ttensor_eq_iff_tpd {m p : ℕ} [NeZero p] {f f' : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf' : ∀ x > 0, HasDerivAt f (f' x) x)
    {C D : TTensor m m p} (hC : C.IsTPD) (hD : D.IsTPD) :
    (C.cfcTensor f - D.cfcTensor f - tprod (C - D) (D.cfcTensor f')).trace.re = 0 ↔ C = D :=
  klein_ttensor_eq_iff_on hf (fun x hx ↦ hf' x (Set.mem_Ioi.mp hx))
    hC.isTHermitian hD.isTHermitian (spectrum_subset_Ioi_of_isTPD hC)
    (spectrum_subset_Ioi_of_isTPD hD)

end Papers.arxiv_2107_06285
