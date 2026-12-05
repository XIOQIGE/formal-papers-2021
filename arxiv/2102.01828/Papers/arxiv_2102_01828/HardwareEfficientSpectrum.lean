module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.PauliRotations

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix F.1: Spectral Analysis of the Hardware-Efficient Layer Transfer Matrix `LT`

Formalizes the algebraic and spectral foundation of Section 4.1 (`main.tex:480-505`) and
Appendix F.1 (`main.tex:924-964`):

1. Exact `9 × 9` HEA block transfer matrix `EM` (`eq:matrix_EM`, `main.tex:938-950`),
   `EM = (I ⊗ (2M)²) · (8 · ET)`, the exact 5-square contraction identity over `ℝ` and `ℂ`,
   and the exact 4-dimensional unit eigenspace `eq:eigen_EM` (`main.tex:951-957`).
2. `n`-qubit layer transfer operator `layerTransferLT` on `V_T^{⊗ n}` (`n ≥ 2`), the
   **Appendix F.1 Eigenvalue Theorem** (`main.tex:928-964`), and strict `ℓ²`-contraction (`r < 1`)
   on `E₁⊥ = {v₁₂^{⊗ n}, v₁₃^{⊗ n}}⊥`.

## Main definitions

* `matrixEM`: the `9 × 9` HEA block transfer matrix (`eq:matrix_EM`).
* `vecV1`, `tensorProd2`, `vecV12Pow`, `vecV13Pow`: canonical basis and invariant vectors.
* `nextIdx`, `applyEM`, `applyEMReal`, `applyEMChain`, `layerTransferLT`: `n`-qubit HEA layer
  transfer operator on `V_T^{⊗ n}`.

## Main results

* `matrixEM_eq_twoM_sq_mul_ET`, `norm_sq_sub_matrixEM_mulVec_norm_sq`,
  `complex_normSq_sub_matrixEM_mulVec_normSq`, `matrixEM_eigenspace_one`:
  exact structure and contraction of `EM`.
* `layerTransferLT_eigenvalue_theorem`: **Appendix F.1 Eigenvalue Theorem** (`main.tex:928-964`).
* `layerTransferLT_orth_contraction`: `E₁⊥`-invariance and strict `ℓ²`-contraction (`r < 1`)
  yielding exponential convergence `LT^d → P_{E₁}` (`main.tex:500`).
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-! ### Part 1: Block transfer matrix `EM` (`eq:matrix_EM`, `main.tex:938-950`) -/

/-- Exact `9 × 9` HEA block transfer matrix `EM` (`eq:matrix_EM`, `main.tex:938-950`), indexed by
`Fin 3 × Fin 3` (`(a₁, a₃)` row, `(b₁, b₂)` column). -/
@[expose] noncomputable def matrixEM : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c =>
    if r.1 ≠ c.1 then 0
    else match r.1, r.2, c.2 with
      | 0, 0, 0 => 3 / 4 | 0, 0, 1 => 1 / 4 | 0, 0, 2 => 1 / 4
      | 0, 1, 0 => 1 / 4 | 0, 1, 1 => 3 / 4 | 0, 1, 2 => -(1 / 4)
      | 0, 2, 0 => 1 / 4 | 0, 2, 1 => -(1 / 4) | 0, 2, 2 => 3 / 4
      | 1, 0, 0 => 1 / 4 | 1, 0, 1 => 3 / 4 | 1, 0, 2 => 0
      | 1, 1, 0 => 3 / 4 | 1, 1, 1 => 1 / 4 | 1, 1, 2 => 0
      | 1, 2, 0 => -(1 / 4) | 1, 2, 1 => 1 / 4 | 1, 2, 2 => 0
      | 2, 0, 0 => 1 / 4 | 2, 0, 1 => 0 | 2, 0, 2 => 3 / 4
      | 2, 1, 0 => -(1 / 4) | 2, 1, 1 => 0 | 2, 1, 2 => 1 / 4
      | 2, 2, 0 => 3 / 4 | 2, 2, 1 => 0 | 2, 2, 2 => 1 / 4

/-- Off-diagonal blocks of `matrixEM` (`r.1 ≠ c.1`) vanish. -/
theorem matrixEM_of_ne {r c : Fin 3 × Fin 3} (h : r.1 ≠ c.1) : matrixEM r c = 0 := by
  simp [matrixEM, h]

/-- Diagonal-block formula for `matrixEM (a, b) (a, c)`. -/
theorem matrixEM_diag (a b c : Fin 3) :
    matrixEM (a, b) (a, c) =
      match a, b, c with
      | 0, 0, 0 => 3 / 4 | 0, 0, 1 => 1 / 4 | 0, 0, 2 => 1 / 4
      | 0, 1, 0 => 1 / 4 | 0, 1, 1 => 3 / 4 | 0, 1, 2 => -(1 / 4)
      | 0, 2, 0 => 1 / 4 | 0, 2, 1 => -(1 / 4) | 0, 2, 2 => 3 / 4
      | 1, 0, 0 => 1 / 4 | 1, 0, 1 => 3 / 4 | 1, 0, 2 => 0
      | 1, 1, 0 => 3 / 4 | 1, 1, 1 => 1 / 4 | 1, 1, 2 => 0
      | 1, 2, 0 => -(1 / 4) | 1, 2, 1 => 1 / 4 | 1, 2, 2 => 0
      | 2, 0, 0 => 1 / 4 | 2, 0, 1 => 0 | 2, 0, 2 => 3 / 4
      | 2, 1, 0 => -(1 / 4) | 2, 1, 1 => 0 | 2, 1, 2 => 1 / 4
      | 2, 2, 0 => 3 / 4 | 2, 2, 1 => 0 | 2, 2, 2 => 1 / 4 := by
  simp [matrixEM]

/-- `EM = (I ⊗ (2M)²) · (8 · ET)` entry-by-entry (`main.tex:482, 938-950`). -/
theorem matrixEM_eq_twoM_sq_mul_ET (a₁ a₃ b₁ b₂ : Fin 3) :
    matrixEM (a₁, a₃) (b₁, b₂) =
      if a₁ = b₁ then ∑ c : Fin 3, (twoM * twoM) a₃ c * (8 * entanglerTensorET a₁ b₂ c)
      else 0 := by
  rw [twoM_mul_twoM]
  fin_cases a₁ <;> fin_cases a₃ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [matrixEM, entanglerTensorET_zero, entanglerTensorET_one, entanglerTensorET_two]

/-- Basis vector `v₁ = (1, 0, 0)` (`main.tex:956`). -/
@[expose] def vecV1 : Fin 3 → ℝ := ![1, 0, 0]

/-- Tensor product of two `Fin 3 → ℝ` vectors. -/
@[expose] def tensorProd2 (u v : Fin 3 → ℝ) : Fin 3 × Fin 3 → ℝ :=
  fun p => u p.1 * v p.2

/-- **Exact 5-square contraction identity for `EM` over `ℝ`**:
`‖x‖₂² - ‖EM x‖₂²` is an explicit sum of 5 nonnegative squares. -/
theorem norm_sq_sub_matrixEM_mulVec_norm_sq (x : Fin 3 × Fin 3 → ℝ) :
    (∑ p : Fin 3 × Fin 3, (x p) ^ 2) - (∑ p : Fin 3 × Fin 3, (matrixEM.mulVec x p) ^ 2) =
      (5 / 16 : ℝ) * (x (0, 0) - x (0, 1) - x (0, 2)) ^ 2 +
      (5 / 16 : ℝ) * (x (1, 0) - x (1, 1)) ^ 2 +
      (x (1, 2)) ^ 2 +
      (5 / 16 : ℝ) * (x (2, 0) - x (2, 2)) ^ 2 +
      (x (2, 1)) ^ 2 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.mulVec, dotProduct, matrixEM]
  norm_num
  ring

/-- **Exact 5-square contraction identity for `EM` over `ℂ`**. -/
theorem complex_normSq_sub_matrixEM_mulVec_normSq (z : Fin 3 × Fin 3 → ℂ) :
    (∑ p : Fin 3 × Fin 3, Complex.normSq (z p)) -
        (∑ p : Fin 3 × Fin 3, Complex.normSq ((matrixEM.map Complex.ofReal).mulVec z p)) =
      (5 / 16 : ℝ) * Complex.normSq (z (0, 0) - z (0, 1) - z (0, 2)) +
      (5 / 16 : ℝ) * Complex.normSq (z (1, 0) - z (1, 1)) +
      Complex.normSq (z (1, 2)) +
      (5 / 16 : ℝ) * Complex.normSq (z (2, 0) - z (2, 2)) +
      Complex.normSq (z (2, 1)) := by
  have hre : ∀ p : Fin 3 × Fin 3,
      ((matrixEM.map Complex.ofReal).mulVec z p).re = matrixEM.mulVec (fun q => (z q).re) p := by
    intro p
    simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  have him : ∀ p : Fin 3 × Fin 3,
      ((matrixEM.map Complex.ofReal).mulVec z p).im = matrixEM.mulVec (fun q => (z q).im) p := by
    intro p
    simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  have hnormSq : ∀ w : ℂ, Complex.normSq w = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.normSq_apply]; ring
  simp_rw [hnormSq, hre, him, Finset.sum_add_distrib]
  have hr := norm_sq_sub_matrixEM_mulVec_norm_sq (fun q => (z q).re)
  have hi := norm_sq_sub_matrixEM_mulVec_norm_sq (fun q => (z q).im)
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

private def IsEMFixed (z : Fin 3 × Fin 3 → ℂ) : Prop :=
  z (0, 0) = z (0, 1) + z (0, 2) ∧
  z (1, 0) = z (1, 1) ∧ z (1, 2) = 0 ∧
  z (2, 0) = z (2, 2) ∧ z (2, 1) = 0

private theorem complex_matrixEM_normSq_le (z : Fin 3 × Fin 3 → ℂ) :
    (∑ p : Fin 3 × Fin 3, Complex.normSq ((matrixEM.map Complex.ofReal).mulVec z p)) ≤
      ∑ p : Fin 3 × Fin 3, Complex.normSq (z p) := by
  have h := complex_normSq_sub_matrixEM_mulVec_normSq z
  have hn0 := Complex.normSq_nonneg (z (0, 0) - z (0, 1) - z (0, 2))
  have hn1 := Complex.normSq_nonneg (z (1, 0) - z (1, 1))
  have hn2 := Complex.normSq_nonneg (z (1, 2))
  have hn3 := Complex.normSq_nonneg (z (2, 0) - z (2, 2))
  have hn4 := Complex.normSq_nonneg (z (2, 1))
  linarith

private theorem complex_matrixEM_normSq_eq_iff (z : Fin 3 × Fin 3 → ℂ) :
    (∑ p : Fin 3 × Fin 3, Complex.normSq ((matrixEM.map Complex.ofReal).mulVec z p)) =
        (∑ p : Fin 3 × Fin 3, Complex.normSq (z p)) ↔
      IsEMFixed z := by
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, complex_normSq_sub_matrixEM_mulVec_normSq]
  constructor
  · intro h
    have hn0 := Complex.normSq_nonneg (z (0, 0) - z (0, 1) - z (0, 2))
    have hn1 := Complex.normSq_nonneg (z (1, 0) - z (1, 1))
    have hn2 := Complex.normSq_nonneg (z (1, 2))
    have hn3 := Complex.normSq_nonneg (z (2, 0) - z (2, 2))
    have hn4 := Complex.normSq_nonneg (z (2, 1))
    have h0 : Complex.normSq (z (0, 0) - z (0, 1) - z (0, 2)) = 0 := by linarith
    have h1 : Complex.normSq (z (1, 0) - z (1, 1)) = 0 := by linarith
    have h2 : Complex.normSq (z (1, 2)) = 0 := by linarith
    have h3 : Complex.normSq (z (2, 0) - z (2, 2)) = 0 := by linarith
    have h4 : Complex.normSq (z (2, 1)) = 0 := by linarith
    refine ⟨?_, ?_, Complex.normSq_eq_zero.mp h2, ?_, Complex.normSq_eq_zero.mp h4⟩
    · have := Complex.normSq_eq_zero.mp h0; linear_combination this
    · have := Complex.normSq_eq_zero.mp h1; linear_combination this
    · have := Complex.normSq_eq_zero.mp h3; linear_combination this
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have e0 : z (0, 0) - z (0, 1) - z (0, 2) = 0 := by linear_combination h0
    have e1 : z (1, 0) - z (1, 1) = 0 := by linear_combination h1
    have e3 : z (2, 0) - z (2, 2) = 0 := by linear_combination h3
    simp [e0, e1, h2, e3, h4]

private theorem complex_matrixEM_mulVec_eq_self_iff (z : Fin 3 × Fin 3 → ℂ) :
    (matrixEM.map Complex.ofReal).mulVec z = z ↔ IsEMFixed z := by
  constructor
  · intro h
    rw [← complex_matrixEM_normSq_eq_iff, h]
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.map_apply, matrixEM,
        Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_one, zero_mul, add_zero, zero_add, h0, h1, h2, h3, h4] <;>
      ring

/-- **Eigenspace of `EM` for eigenvalue `1` (`eq:eigen_EM`, `main.tex:951-957`)**:
`EM x = x` if and only if `x ∈ span{v₁ ⊗ v₁₂, v₁ ⊗ v₁₃, v₁₂ ⊗ v₁₂, v₁₃ ⊗ v₁₃}`. -/
theorem matrixEM_eigenspace_one (x : Fin 3 × Fin 3 → ℝ) :
    matrixEM.mulVec x = x ↔
      ∃ a b c d : ℝ,
        x = a • tensorProd2 vecV1 vecV12 + b • tensorProd2 vecV1 vecV13 +
          c • tensorProd2 vecV12 vecV12 + d • tensorProd2 vecV13 vecV13 := by
  constructor
  · intro hx
    have hxc : (matrixEM.map Complex.ofReal).mulVec (fun p => (x p : ℂ)) =
        fun p => (x p : ℂ) := by
      ext p
      have hp := congrFun hx p
      calc ((matrixEM.map Complex.ofReal).mulVec (fun q => (x q : ℂ)) p)
          = ((matrixEM.mulVec x p : ℝ) : ℂ) := by
            simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum]
        _ = (x p : ℂ) := by rw [hp]
    rcases (complex_matrixEM_mulVec_eq_self_iff _).mp hxc with ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4
    have r0 : x (0, 0) = x (0, 1) + x (0, 2) := by exact_mod_cast h0
    have r1 : x (1, 0) = x (1, 1) := by exact_mod_cast h1
    have r2 : x (1, 2) = 0 := by exact_mod_cast h2
    have r3 : x (2, 0) = x (2, 2) := by exact_mod_cast h3
    have r4 : x (2, 1) = 0 := by exact_mod_cast h4
    refine ⟨x (0, 1) - x (1, 0), x (0, 2) - x (2, 0), x (1, 0), x (2, 0), ?_⟩
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [tensorProd2, vecV1] <;>
      linarith
  · rintro ⟨a, b, c, d, rfl⟩
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        matrixEM, tensorProd2, vecV1] <;>
      ring

/-! ### Part 2: `layerTransferLT` on `V_T^{⊗ n}` & Appendix F.1 Eigenvalue Theorem -/

/-- Tensor power `v₁₂^{⊗ n}` in `V_T^{⊗ n}` (`main.tex:494, 962`). -/
def vecV12Pow (n : ℕ) : (Fin n → Fin 3) → ℂ :=
  fun s => ∏ i : Fin n, (vecV12 (s i) : ℂ)

/-- Application formula for `vecV12Pow`. -/
theorem vecV12Pow_apply (n : ℕ) (s : Fin n → Fin 3) :
    vecV12Pow n s = ∏ i : Fin n, (vecV12 (s i) : ℂ) := by
  unfold vecV12Pow; rfl

/-- Tensor power `v₁₃^{⊗ n}` in `V_T^{⊗ n}` (`main.tex:494, 962`). -/
def vecV13Pow (n : ℕ) : (Fin n → Fin 3) → ℂ :=
  fun s => ∏ i : Fin n, (vecV13 (s i) : ℂ)

/-- Application formula for `vecV13Pow`. -/
theorem vecV13Pow_apply (n : ℕ) (s : Fin n → Fin 3) :
    vecV13Pow n s = ∏ i : Fin n, (vecV13 (s i) : ℂ) := by
  unfold vecV13Pow; rfl

/-- Action of `EM` on wires `(a, b)` of `V_T^{⊗ n}` over `ℂ`. -/
noncomputable def applyEM {n : ℕ} (a b : Fin n) (v : (Fin n → Fin 3) → ℂ) :
    (Fin n → Fin 3) → ℂ :=
  fun s =>
    ∑ u : Fin 3, ∑ w : Fin 3,
      (matrixEM (s a, s b) (u, w) : ℂ) * v (Function.update (Function.update s a u) b w)

/-- Application formula for `applyEM`. -/
theorem applyEM_apply {n : ℕ} (a b : Fin n) (v : (Fin n → Fin 3) → ℂ) (s : Fin n → Fin 3) :
    applyEM a b v s =
      ∑ u : Fin 3, ∑ w : Fin 3,
        (matrixEM (s a, s b) (u, w) : ℂ) * v (Function.update (Function.update s a u) b w) := by
  unfold applyEM; rfl

/-- Real action of `EM` on wires `(a, b)` of `V_T^{⊗ n}` over `ℝ`. -/
noncomputable def applyEMReal {n : ℕ} (a b : Fin n) (v : (Fin n → Fin 3) → ℝ) :
    (Fin n → Fin 3) → ℝ :=
  fun s =>
    ∑ u : Fin 3, ∑ w : Fin 3,
      matrixEM (s a, s b) (u, w) * v (Function.update (Function.update s a u) b w)

/-- Application formula for `applyEMReal`. -/
theorem applyEMReal_apply {n : ℕ} (a b : Fin n) (v : (Fin n → Fin 3) → ℝ) (s : Fin n → Fin 3) :
    applyEMReal a b v s =
      ∑ u : Fin 3, ∑ w : Fin 3,
        matrixEM (s a, s b) (u, w) * v (Function.update (Function.update s a u) b w) := by
  unfold applyEMReal; rfl

private def splitTwoEquiv {n : ℕ} (a b : Fin n) (hne : a ≠ b) :
    (Fin n → Fin 3) ≃ ({i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3) × (Fin 3 × Fin 3) where
  toFun s := (fun i => s i.1, (s a, s b))
  invFun p i := if ha : i = a then p.2.1 else if hb : i = b then p.2.2 else p.1 ⟨i, ha, hb⟩
  left_inv s := by
    funext i
    by_cases ha : i = a
    · subst ha; simp
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  right_inv p := by
    rcases p with ⟨r, ⟨u, w⟩⟩
    apply Prod.ext
    · funext ⟨i, ha, hb⟩; simp [ha, hb]
    · simp [hne.symm]

private theorem applyEM_normSq_le_and_eq {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (v : (Fin n → Fin 3) → ℂ) :
    (∑ s : Fin n → Fin 3, Complex.normSq (applyEM a b v s)) ≤
      ∑ s : Fin n → Fin 3, Complex.normSq (v s) ∧
    ((∑ s : Fin n → Fin 3, Complex.normSq (applyEM a b v s)) =
      ∑ s : Fin n → Fin 3, Complex.normSq (v s) ↔
      ∀ s : Fin n → Fin 3,
        IsEMFixed (fun p => v (Function.update (Function.update s a p.1) b p.2))) := by
  let e := splitTwoEquiv a b hne
  have hslice : ∀ (r : {i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3) (p : Fin 3 × Fin 3),
      applyEM a b v (e.symm (r, p)) =
        (matrixEM.map Complex.ofReal).mulVec (fun q => v (e.symm (r, q))) p := by
    intro r p
    unfold applyEM
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply]
    have ha : e.symm (r, p) a = p.1 := by simp [e, splitTwoEquiv]
    have hb : e.symm (r, p) b = p.2 := by simp [e, splitTwoEquiv, hne.symm]
    rw [ha, hb]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    congr 2
    funext i
    by_cases hib : i = b
    · subst hib; simp [e, splitTwoEquiv, hne.symm]
    · by_cases hia : i = a
      · subst hia; simp [e, splitTwoEquiv, hib]
      · simp [e, splitTwoEquiv, hia, hib]
  have hsum_lhs : (∑ s : Fin n → Fin 3, Complex.normSq (applyEM a b v s)) =
      ∑ r : {i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3,
        ∑ p : Fin 3 × Fin 3,
          Complex.normSq ((matrixEM.map Complex.ofReal).mulVec (fun q => v (e.symm (r, q))) p) := by
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by rw [hslice]
  have hsum_rhs : (∑ s : Fin n → Fin 3, Complex.normSq (v s)) =
      ∑ r : {i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3,
        ∑ p : Fin 3 × Fin 3, Complex.normSq (v (e.symm (r, p))) := by
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  rw [hsum_lhs, hsum_rhs]
  have hle_r : ∀ r : {i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3,
      (∑ p : Fin 3 × Fin 3,
          Complex.normSq ((matrixEM.map Complex.ofReal).mulVec (fun q => v (e.symm (r, q))) p)) ≤
        ∑ p : Fin 3 × Fin 3, Complex.normSq (v (e.symm (r, p))) := fun r =>
    complex_matrixEM_normSq_le (fun q => v (e.symm (r, q)))
  refine ⟨Finset.sum_le_sum fun r _ => hle_r r, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le (fun r _ => hle_r r)]
  have hupd_eq : ∀ (s : Fin n → Fin 3) (q : Fin 3 × Fin 3),
      Function.update (Function.update s a q.1) b q.2 = e.symm ((e s).1, q) := by
    intro s q
    funext i
    by_cases hib : i = b
    · subst hib; simp [e, splitTwoEquiv, hne.symm]
    · by_cases hia : i = a
      · subst hia; simp [e, splitTwoEquiv, hib]
      · simp [e, splitTwoEquiv, hia, hib]
  constructor
  · intro h s
    have hr := (complex_matrixEM_normSq_eq_iff _).mp (h (e s).1 (Finset.mem_univ _))
    simpa [hupd_eq] using hr
  · intro h r _
    rw [complex_matrixEM_normSq_eq_iff]
    have hs := h (e.symm (r, (0, 0)))
    have her : (e (e.symm (r, (0, 0)))).1 = r := congrArg Prod.fst (e.apply_symm_apply _)
    simpa [hupd_eq, her] using hs

private theorem applyEM_eq_self_of_fixed {n : ℕ} (a b : Fin n)
    (v : (Fin n → Fin 3) → ℂ)
    (hfix : ∀ s : Fin n → Fin 3,
      IsEMFixed (fun p => v (Function.update (Function.update s a p.1) b p.2))) :
    applyEM a b v = v := by
  funext s
  have hmul := (complex_matrixEM_mulVec_eq_self_iff
    (fun p => v (Function.update (Function.update s a p.1) b p.2))).mpr (hfix s)
  have hp := congrFun hmul (s a, s b)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply] at hp
  have hself : Function.update (Function.update s a (s a)) b (s b) = s := by simp
  rw [hself] at hp
  exact hp

/-- Cyclic successor `(k + 1) mod n` for `n ≥ 2`. -/
@[expose] def nextIdx (n : ℕ) (hn : 2 ≤ n) (k : Fin n) : Fin n :=
  ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Value formula for `nextIdx`. -/
theorem nextIdx_val (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    (nextIdx n hn k).1 = (k.1 + 1) % n := rfl

/-- Cyclic successor is distinct from `k` for `n ≥ 2`. -/
theorem nextIdx_ne {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : k ≠ nextIdx n hn k := by
  intro h
  have hval : k.1 = (k.1 + 1) % n := congrArg Fin.val h
  by_cases hlt : k.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : k.1 + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval; omega

/-- Partial chain applying `EM` on edges `(0,1), …, (r-1, r%n)`. -/
noncomputable def applyEMChain (n : ℕ) (hn : 2 ≤ n) :
    (r : ℕ) → r ≤ n → ((Fin n → Fin 3) → ℂ) → ((Fin n → Fin 3) → ℂ)
  | 0, _, v => v
  | r + 1, hr, v =>
      let k : Fin n := ⟨r, by omega⟩
      applyEM k (nextIdx n hn k) (applyEMChain n hn r (by omega) v)

/-- Base case for `applyEMChain`. -/
theorem applyEMChain_zero (n : ℕ) (hn : 2 ≤ n) (v : (Fin n → Fin 3) → ℂ) :
    applyEMChain n hn 0 (Nat.zero_le n) v = v := by rfl

/-- Step case for `applyEMChain`. -/
theorem applyEMChain_succ (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r + 1 ≤ n)
    (v : (Fin n → Fin 3) → ℂ) :
    applyEMChain n hn (r + 1) hr v =
      applyEM ⟨r, by omega⟩ (nextIdx n hn ⟨r, by omega⟩)
        (applyEMChain n hn r (by omega) v) := by rfl

private theorem applyEMChain_add (n : ℕ) (hn : 2 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n) (u v : (Fin n → Fin 3) → ℂ),
      applyEMChain n hn r hr (u + v) = applyEMChain n hn r hr u + applyEMChain n hn r hr v
  | 0, _, _, _ => rfl
  | r + 1, hr, u, v => by
    simp only [applyEMChain, applyEMChain_add n hn r (by omega) u v]
    funext s
    simp only [applyEM, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem applyEMChain_smul (n : ℕ) (hn : 2 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n) (c : ℂ) (v : (Fin n → Fin 3) → ℂ),
      applyEMChain n hn r hr (c • v) = c • applyEMChain n hn r hr v
  | 0, _, _, _ => rfl
  | r + 1, hr, c, v => by
    simp only [applyEMChain, applyEMChain_smul n hn r (by omega) c v]
    funext s
    simp only [applyEM, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring

/-- The `n`-qubit HEA layer transfer operator `LT = EM_{n, 1} ⋯ EM_{2, 3} EM_{1, 2}` on
`V_T^{⊗ n}` (`main.tex:484, 959-963`). -/
noncomputable def layerTransferLT (n : ℕ) (hn : 2 ≤ n) :
    ((Fin n → Fin 3) → ℂ) →ₗ[ℂ] ((Fin n → Fin 3) → ℂ) where
  toFun := applyEMChain n hn n le_rfl
  map_add' := applyEMChain_add n hn n le_rfl
  map_smul' := applyEMChain_smul n hn n le_rfl

/-- Application formula for `layerTransferLT`. -/
theorem layerTransferLT_apply (n : ℕ) (hn : 2 ≤ n) (v : (Fin n → Fin 3) → ℂ) :
    layerTransferLT n hn v = applyEMChain n hn n le_rfl v := by rfl

private theorem applyEMChain_normSq_le (n : ℕ) (hn : 2 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n) (v : (Fin n → Fin 3) → ℂ),
      (∑ s : Fin n → Fin 3, Complex.normSq (applyEMChain n hn r hr v s)) ≤
        ∑ s : Fin n → Fin 3, Complex.normSq (v s)
  | 0, _, _ => le_rfl
  | r + 1, hr, v =>
    (applyEM_normSq_le_and_eq ⟨r, by omega⟩ (nextIdx n hn ⟨r, by omega⟩)
      (nextIdx_ne hn _) _).1.trans (applyEMChain_normSq_le n hn r (by omega) v)

private theorem applyEMChain_normSq_eq_iff (n : ℕ) (hn : 2 ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ n) (v : (Fin n → Fin 3) → ℂ),
      (∑ s : Fin n → Fin 3, Complex.normSq (applyEMChain n hn r hr v s)) =
          (∑ s : Fin n → Fin 3, Complex.normSq (v s)) ↔
        ∀ (k : Fin n), k.1 < r →
          ∀ s : Fin n → Fin 3,
            IsEMFixed (fun p => v (Function.update (Function.update s k p.1) (nextIdx n hn k) p.2))
  | 0, _, v => by simp [applyEMChain]
  | r + 1, hr, v => by
    let k : Fin n := ⟨r, by omega⟩
    let w := applyEMChain n hn r (by omega) v
    have h1 := (applyEM_normSq_le_and_eq k (nextIdx n hn k) (nextIdx_ne hn k) w).1
    have h2 := applyEMChain_normSq_le n hn r (by omega) v
    constructor
    · intro heq
      have heq' : (∑ s, Complex.normSq (applyEM k (nextIdx n hn k) w s)) =
          ∑ s, Complex.normSq (v s) := heq
      have hw_eq : (∑ s, Complex.normSq (w s)) = ∑ s, Complex.normSq (v s) :=
        le_antisymm h2 (by linarith)
      have hprev := (applyEMChain_normSq_eq_iff n hn r (by omega) v).mp hw_eq
      have hvw : w = v := by
        have hstep : ∀ (t : ℕ) (ht : t ≤ r), applyEMChain n hn t (by omega) v = v := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t ih =>
            simp only [applyEMChain, ih (by omega)]
            exact applyEM_eq_self_of_fixed ⟨t, by omega⟩ (nextIdx n hn ⟨t, by omega⟩)
              v (hprev ⟨t, by omega⟩ (show t < r by omega))
        exact hstep r le_rfl
      have hlast : (∑ s, Complex.normSq (applyEM k (nextIdx n hn k) v s)) =
          ∑ s, Complex.normSq (v s) := by
        rwa [hvw] at heq'
      have hfk := (applyEM_normSq_le_and_eq k (nextIdx n hn k) (nextIdx_ne hn k) v).2.mp hlast
      intro j hj
      by_cases hjr : j.1 < r
      · exact hprev j hjr
      · have hjeq : j = k := Fin.ext (by dsimp [k]; omega)
        subst hjeq; exact hfk
    · intro hall
      have hprev : ∀ j : Fin n, j.1 < r →
          ∀ s, IsEMFixed (fun p =>
            v (Function.update (Function.update s j p.1) (nextIdx n hn j) p.2)) :=
        fun j hj => hall j (by omega)
      have hvw : w = v := by
        have hstep : ∀ (t : ℕ) (ht : t ≤ r), applyEMChain n hn t (by omega) v = v := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t ih =>
            simp only [applyEMChain, ih (by omega)]
            exact applyEM_eq_self_of_fixed ⟨t, by omega⟩ (nextIdx n hn ⟨t, by omega⟩)
              v (hprev ⟨t, by omega⟩ (show t < r by omega))
        exact hstep r le_rfl
      change (∑ s, Complex.normSq (applyEM k (nextIdx n hn k) w s)) = _
      rw [hvw]
      exact (applyEM_normSq_le_and_eq k (nextIdx n hn k) (nextIdx_ne hn k) v).2.mpr
        (hall k (by simp [k]))

private theorem exists_cycle_edge {n : ℕ} (hn : 2 ≤ n) (P : Fin 3 → Prop)
    (s : Fin n → Fin 3) (hpos : ∃ i, P (s i)) (hneg : ∃ j, ¬ P (s j)) :
    ∃ k : Fin n, P (s k) ∧ ¬ P (s (nextIdx n hn k)) := by
  rcases hpos with ⟨i, hi⟩
  rcases hneg with ⟨j, hj⟩
  by_contra hno
  push Not at hno
  have hiter : ∀ t : ℕ, P (s ⟨(i.1 + t) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    induction t with
    | zero => simpa [Nat.mod_eq_of_lt i.2] using hi
    | succ t ih =>
      have hk := hno ⟨(i.1 + t) % n, Nat.mod_lt _ (by omega)⟩ ih
      have hmod : ((i.1 + t) % n + 1) % n = (i.1 + (t + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [nextIdx, hmod] using hk
  let d := (j.1 + n - i.1) % n
  have hd : (i.1 + d) % n = j.1 := by
    have h1 : (i.1 + (j.1 + n - i.1)) % n = j.1 := by
      have : i.1 + (j.1 + n - i.1) = j.1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact h1
  have hpj := hiter d
  have heq : (⟨(i.1 + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := Fin.ext hd
  rw [heq] at hpj
  exact hj hpj

private theorem cyclic_EMFixed_iff {n : ℕ} (hn : 2 ≤ n) (v : (Fin n → Fin 3) → ℂ) :
    (∀ (k : Fin n) (s : Fin n → Fin 3),
        IsEMFixed (fun p => v (Function.update (Function.update s k p.1) (nextIdx n hn k) p.2))) ↔
      ∃ c₁ c₂ : ℂ, v = c₁ • vecV12Pow n + c₂ • vecV13Pow n := by
  constructor
  · intro hfix
    have hstep10 : ∀ (k : Fin n) (s : Fin n → Fin 3), s k = 1 → s (nextIdx n hn k) = 0 →
        v s = v (Function.update s (nextIdx n hn k) 1) := by
      intro k s hsk hsn
      have hf := (hfix k s).2.1
      dsimp only at hf
      have h1 : Function.update (Function.update s k 1) (nextIdx n hn k) 0 = s := by
        funext i; by_cases hb : i = nextIdx n hn k
        · subst hb; simp [hsn]
        · by_cases ha : i = k
          · subst ha; simp [hb, hsk]
          · simp [ha, hb]
      have h2 : Function.update (Function.update s k 1) (nextIdx n hn k) 1 =
          Function.update s (nextIdx n hn k) 1 := by
        funext i; by_cases hb : i = nextIdx n hn k
        · subst hb; simp
        · by_cases ha : i = k
          · subst ha; simp [hb, hsk]
          · simp [ha, hb]
      rw [h1, h2] at hf; exact hf
    have hstep20 : ∀ (k : Fin n) (s : Fin n → Fin 3), s k = 2 → s (nextIdx n hn k) = 0 →
        v s = v (Function.update s (nextIdx n hn k) 2) := by
      intro k s hsk hsn
      have hf := (hfix k s).2.2.2.1
      dsimp only at hf
      have h1 : Function.update (Function.update s k 2) (nextIdx n hn k) 0 = s := by
        funext i; by_cases hb : i = nextIdx n hn k
        · subst hb; simp [hsn]
        · by_cases ha : i = k
          · subst ha; simp [hb, hsk]
          · simp [ha, hb]
      have h2 : Function.update (Function.update s k 2) (nextIdx n hn k) 2 =
          Function.update s (nextIdx n hn k) 2 := by
        funext i; by_cases hb : i = nextIdx n hn k
        · subst hb; simp
        · by_cases ha : i = k
          · subst ha; simp [hb, hsk]
          · simp [ha, hb]
      rw [h1, h2] at hf; exact hf
    have hkill12 : ∀ (k : Fin n) (s : Fin n → Fin 3), s k = 1 → s (nextIdx n hn k) = 2 →
        v s = 0 := by
      intro k s hsk hsn
      have hf := (hfix k s).2.2.1
      dsimp only at hf
      have h1 : Function.update (Function.update s k 1) (nextIdx n hn k) 2 = s := by
        funext i; by_cases hb : i = nextIdx n hn k
        · subst hb; simp [hsn]
        · by_cases ha : i = k
          · subst ha; simp [hb, hsk]
          · simp [ha, hb]
      rwa [h1] at hf
    have hclaimA : ∀ (m : ℕ) (s : Fin n → Fin 3),
        (Finset.univ.filter fun i : Fin n => s i = 0).card = m →
        (∃ i, s i = 1) → (∀ j, s j ≠ 2) → v s = v (fun _ => 1) := by
      intro m
      induction m with
      | zero =>
        intro s hm _ hno2
        have hs1 : s = fun _ => 1 := by
          funext i
          have hi0 : s i ≠ 0 := by
            intro h0
            have : i ∈ Finset.univ.filter fun j : Fin n => s j = 0 := by simp [h0]
            rw [Finset.card_eq_zero.mp hm] at this
            exact Finset.notMem_empty i this
          have hi2 := hno2 i
          generalize s i = a at hi0 hi2 ⊢; fin_cases a <;> simp at hi0 hi2 ⊢
        rw [hs1]
      | succ m ih =>
        intro s hm hhas1 hno2
        have hhas0 : ∃ j, s j = 0 := by
          have hne : (Finset.univ.filter fun i : Fin n => s i = 0).Nonempty :=
            Finset.card_pos.mp (by omega)
          rcases hne with ⟨j, hj⟩
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        rcases exists_cycle_edge hn (fun a => a = 1) s hhas1
          (let ⟨j, hj⟩ := hhas0; ⟨j, by rw [hj]; decide⟩) with ⟨k, hsk, hsn1⟩
        have hsn0 : s (nextIdx n hn k) = 0 := by
          have hsn2 := hno2 (nextIdx n hn k)
          generalize s (nextIdx n hn k) = a at hsn1 hsn2 ⊢
          fin_cases a <;> simp at hsn1 hsn2 ⊢
        rw [hstep10 k s hsk hsn0]
        let s' := Function.update s (nextIdx n hn k) 1
        have hcard : (Finset.univ.filter fun i : Fin n => s' i = 0).card = m := by
          have heq_set : Finset.univ.filter (fun i : Fin n => s' i = 0) =
              (Finset.univ.filter fun i : Fin n => s i = 0).erase (nextIdx n hn k) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s']
            by_cases hij : i = nextIdx n hn k
            · subst hij; simp
            · simp [hij]
          rw [heq_set, Finset.card_erase_of_mem (by simp [hsn0]), hm]; omega
        refine ih s' hcard ⟨nextIdx n hn k, by simp [s']⟩ fun j => ?_
        by_cases hj : j = nextIdx n hn k
        · subst hj; simp [s']
        · simpa [s', Function.update_of_ne hj] using hno2 j
    have hclaimB : ∀ (m : ℕ) (s : Fin n → Fin 3),
        (Finset.univ.filter fun i : Fin n => s i = 0).card = m →
        (∃ i, s i = 2) → (∀ j, s j ≠ 1) → v s = v (fun _ => 2) := by
      intro m
      induction m with
      | zero =>
        intro s hm _ hno1
        have hs2 : s = fun _ => 2 := by
          funext i
          have hi0 : s i ≠ 0 := by
            intro h0
            have : i ∈ Finset.univ.filter fun j : Fin n => s j = 0 := by simp [h0]
            rw [Finset.card_eq_zero.mp hm] at this
            exact Finset.notMem_empty i this
          have hi1 := hno1 i
          generalize s i = a at hi0 hi1 ⊢; fin_cases a <;> simp at hi0 hi1 ⊢
        rw [hs2]
      | succ m ih =>
        intro s hm hhas2 hno1
        have hhas0 : ∃ j, s j = 0 := by
          have hne : (Finset.univ.filter fun i : Fin n => s i = 0).Nonempty :=
            Finset.card_pos.mp (by omega)
          rcases hne with ⟨j, hj⟩
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        rcases exists_cycle_edge hn (fun a => a = 2) s hhas2
          (let ⟨j, hj⟩ := hhas0; ⟨j, by rw [hj]; decide⟩) with ⟨k, hsk, hsn2⟩
        have hsn0 : s (nextIdx n hn k) = 0 := by
          have hsn1 := hno1 (nextIdx n hn k)
          generalize s (nextIdx n hn k) = a at hsn1 hsn2 ⊢
          fin_cases a <;> simp at hsn1 hsn2 ⊢
        rw [hstep20 k s hsk hsn0]
        let s' := Function.update s (nextIdx n hn k) 2
        have hcard : (Finset.univ.filter fun i : Fin n => s' i = 0).card = m := by
          have heq_set : Finset.univ.filter (fun i : Fin n => s' i = 0) =
              (Finset.univ.filter fun i : Fin n => s i = 0).erase (nextIdx n hn k) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s']
            by_cases hij : i = nextIdx n hn k
            · subst hij; simp
            · simp [hij]
          rw [heq_set, Finset.card_erase_of_mem (by simp [hsn0]), hm]; omega
        refine ih s' hcard ⟨nextIdx n hn k, by simp [s']⟩ fun j => ?_
        by_cases hj : j = nextIdx n hn k
        · subst hj; simp [s']
        · simpa [s', Function.update_of_ne hj] using hno1 j
    have hclaimC : ∀ (m : ℕ) (s : Fin n → Fin 3),
        (Finset.univ.filter fun i : Fin n => s i = 0).card = m →
        (∃ i, s i = 1) → (∃ j, s j = 2) → v s = 0 := by
      intro m
      induction m with
      | zero =>
        intro s hm hhas1 hhas2
        rcases exists_cycle_edge hn (fun a => a = 1) s hhas1
          (let ⟨j, hj⟩ := hhas2; ⟨j, by rw [hj]; decide⟩) with ⟨k, hsk, hsn1⟩
        have hsn0 : s (nextIdx n hn k) ≠ 0 := by
          intro h0
          have : nextIdx n hn k ∈ Finset.univ.filter fun j : Fin n => s j = 0 := by simp [h0]
          rw [Finset.card_eq_zero.mp hm] at this
          exact Finset.notMem_empty _ this
        have hsn2 : s (nextIdx n hn k) = 2 := by
          generalize s (nextIdx n hn k) = a at hsn0 hsn1 ⊢
          fin_cases a <;> simp at hsn0 hsn1 ⊢
        exact hkill12 k s hsk hsn2
      | succ m ih =>
        intro s hm hhas1 hhas2
        have hhas0 : ∃ j, s j = 0 := by
          have hne : (Finset.univ.filter fun i : Fin n => s i = 0).Nonempty :=
            Finset.card_pos.mp (by omega)
          rcases hne with ⟨j, hj⟩
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
        rcases exists_cycle_edge hn (fun a => a ≠ 0) s
          (let ⟨i, hi⟩ := hhas1; ⟨i, by rw [hi]; decide⟩)
          (let ⟨j, hj⟩ := hhas0; ⟨j, by simp [hj]⟩) with ⟨k, hsk0, hsn0'⟩
        have hsn0 : s (nextIdx n hn k) = 0 := by simpa using hsn0'
        have hsk12 : s k = 1 ∨ s k = 2 := by
          generalize s k = a at hsk0 ⊢; fin_cases a <;> simp at hsk0 ⊢
        rcases hsk12 with hsk1 | hsk2
        · rw [hstep10 k s hsk1 hsn0]
          let s' := Function.update s (nextIdx n hn k) 1
          have hcard : (Finset.univ.filter fun i : Fin n => s' i = 0).card = m := by
            have heq_set : Finset.univ.filter (fun i : Fin n => s' i = 0) =
                (Finset.univ.filter fun i : Fin n => s i = 0).erase (nextIdx n hn k) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s']
              by_cases hij : i = nextIdx n hn k
              · subst hij; simp
              · simp [hij]
            rw [heq_set, Finset.card_erase_of_mem (by simp [hsn0]), hm]; omega
          rcases hhas2 with ⟨j, hj2⟩
          have hjne : j ≠ nextIdx n hn k := by
            intro h; subst h; rw [hsn0] at hj2; exact absurd hj2 (by decide)
          exact ih s' hcard ⟨nextIdx n hn k, by simp [s']⟩ ⟨j, by simp [s', hjne, hj2]⟩
        · rw [hstep20 k s hsk2 hsn0]
          let s' := Function.update s (nextIdx n hn k) 2
          have hcard : (Finset.univ.filter fun i : Fin n => s' i = 0).card = m := by
            have heq_set : Finset.univ.filter (fun i : Fin n => s' i = 0) =
                (Finset.univ.filter fun i : Fin n => s i = 0).erase (nextIdx n hn k) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, s']
              by_cases hij : i = nextIdx n hn k
              · subst hij; simp
              · simp [hij]
            rw [heq_set, Finset.card_erase_of_mem (by simp [hsn0]), hm]; omega
          rcases hhas1 with ⟨i, hi1⟩
          have hine : i ≠ nextIdx n hn k := by
            intro h; subst h; rw [hsn0] at hi1; exact absurd hi1 (by decide)
          exact ih s' hcard ⟨i, by simp [s', hine, hi1]⟩ ⟨nextIdx n hn k, by simp [s']⟩
    refine ⟨v (fun _ => 1), v (fun _ => 2), ?_⟩
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : ∃ i, s i = 1
    · by_cases h2 : ∃ j, s j = 2
      · rw [hclaimC _ s rfl h1 h2]
        rcases h1 with ⟨i, hi⟩; rcases h2 with ⟨j, hj⟩
        have hv12 : vecV12Pow n s = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
        have hv13 : vecV13Pow n s = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simp [hv12, hv13]
      · push Not at h2
        rw [hclaimA _ s rfl h1 h2]
        rcases h1 with ⟨i, hi⟩
        have hv12 : vecV12Pow n s = 1 := Finset.prod_eq_one fun j _ => by
          have hj := h2 j; generalize s j = a at hj ⊢; fin_cases a <;> simp at hj ⊢
        have hv13 : vecV13Pow n s = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simp [hv12, hv13]
    · push Not at h1
      by_cases h2 : ∃ j, s j = 2
      · rw [hclaimB _ s rfl h2 h1]
        rcases h2 with ⟨j, hj⟩
        have hv12 : vecV12Pow n s = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
        have hv13 : vecV13Pow n s = 1 := Finset.prod_eq_one fun i _ => by
          have hi := h1 i; generalize s i = a at hi ⊢; fin_cases a <;> simp at hi ⊢
        simp [hv12, hv13]
      · push Not at h2
        have hs0 : s = fun _ => 0 := by
          funext i
          have hi1 := h1 i; have hi2 := h2 i
          generalize s i = a at hi1 hi2 ⊢; fin_cases a <;> simp at hi1 hi2 ⊢
        subst hs0
        let z0 : Fin n := ⟨0, by omega⟩
        have hf0 := (hfix z0 (fun _ => 0)).1
        dsimp only at hf0
        have heq0 : Function.update (Function.update (fun _ : Fin n => (0 : Fin 3)) z0 0)
            (nextIdx n hn z0) 0 = fun _ => 0 := by
          funext i; by_cases hb : i = nextIdx n hn z0
          · subst hb; simp
          · by_cases ha : i = z0
            · subst ha; simp [hb]
            · simp [hb]
        have heq1 : Function.update (Function.update (fun _ : Fin n => (0 : Fin 3)) z0 0)
            (nextIdx n hn z0) 1 = Function.update (fun _ => 0) (nextIdx n hn z0) 1 := by
          funext i; by_cases hb : i = nextIdx n hn z0
          · subst hb; simp
          · by_cases ha : i = z0
            · subst ha; simp [hb]
            · simp [hb]
        have heq2 : Function.update (Function.update (fun _ : Fin n => (0 : Fin 3)) z0 0)
            (nextIdx n hn z0) 2 = Function.update (fun _ => 0) (nextIdx n hn z0) 2 := by
          funext i; by_cases hb : i = nextIdx n hn z0
          · subst hb; simp
          · by_cases ha : i = z0
            · subst ha; simp [hb]
            · simp [hb]
        rw [heq0, heq1, heq2] at hf0
        have ha1 : v (Function.update (fun _ => 0) (nextIdx n hn z0) 1) = v (fun _ => 1) := by
          refine hclaimA _ _ rfl ⟨nextIdx n hn z0, by simp⟩ fun j => ?_
          by_cases hj : j = nextIdx n hn z0
          · subst hj; simp
          · simp [hj]
        have hb2 : v (Function.update (fun _ => 0) (nextIdx n hn z0) 2) = v (fun _ => 2) := by
          refine hclaimB _ _ rfl ⟨nextIdx n hn z0, by simp⟩ fun j => ?_
          by_cases hj : j = nextIdx n hn z0
          · subst hj; simp
          · simp [hj]
        have hv12 : vecV12Pow n (fun _ => 0) = 1 :=
          Finset.prod_eq_one fun _ _ => by simp
        have hv13 : vecV13Pow n (fun _ => 0) = 1 :=
          Finset.prod_eq_one fun _ _ => by simp
        rw [hf0, ha1, hb2, hv12, hv13]; ring
  · rintro ⟨c₁, c₂, rfl⟩ k s
    have hprod_upd : ∀ (u : Fin 3 → ℝ) (p : Fin 3 × Fin 3),
        (∏ i : Fin n,
            (u (Function.update (Function.update s k p.1) (nextIdx n hn k) p.2 i) : ℂ)) =
          (u p.1 : ℂ) * (u p.2 : ℂ) *
            ∏ i ∈ (Finset.univ.erase k).erase (nextIdx n hn k), (u (s i) : ℂ) := by
      intro u p
      have hkne := nextIdx_ne hn k
      have hmem2 : nextIdx n hn k ∈ Finset.univ.erase k :=
        Finset.mem_erase.mpr ⟨hkne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) _ hmem2,
        Function.update_of_ne hkne, Function.update_self, Function.update_self, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hib : i ≠ nextIdx n hn k := (Finset.mem_erase.mp hi).1
      have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [Function.update_of_ne hib, Function.update_of_ne hik]
    simp only [IsEMFixed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecV12Pow, vecV13Pow]
    simp_rw [hprod_upd vecV12 (_, _), hprod_upd vecV13 (_, _)]
    simp only [vecV12_zero, vecV12_one, vecV12_two, vecV13_zero, vecV13_one, vecV13_two,
      Complex.ofReal_one, Complex.ofReal_zero]
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- `layerTransferLT n hn` is a contraction on `ℓ²(V_T^{⊗ n})`. -/
theorem layerTransferLT_normSq_le (n : ℕ) (hn : 2 ≤ n) (v : (Fin n → Fin 3) → ℂ) :
    (∑ s : Fin n → Fin 3, Complex.normSq (layerTransferLT n hn v s)) ≤
      ∑ s : Fin n → Fin 3, Complex.normSq (v s) :=
  applyEMChain_normSq_le n hn n le_rfl v

/-- Equality in the `ℓ²` contraction bound holds iff `v ∈ E₁ = span{v₁₂^{⊗ n}, v₁₃^{⊗ n}}`. -/
theorem layerTransferLT_normSq_eq_iff (n : ℕ) (hn : 2 ≤ n) (v : (Fin n → Fin 3) → ℂ) :
    (∑ s : Fin n → Fin 3, Complex.normSq (layerTransferLT n hn v s)) =
        (∑ s : Fin n → Fin 3, Complex.normSq (v s)) ↔
      ∃ c₁ c₂ : ℂ, v = c₁ • vecV12Pow n + c₂ • vecV13Pow n := by
  change (∑ s, Complex.normSq (applyEMChain n hn n le_rfl v s)) = _ ↔ _
  rw [applyEMChain_normSq_eq_iff n hn n le_rfl v]
  have hall : (∀ (k : Fin n), k.1 < n → ∀ s, IsEMFixed (fun p =>
        v (Function.update (Function.update s k p.1) (nextIdx n hn k) p.2))) ↔
      ∀ (k : Fin n) (s : Fin n → Fin 3), IsEMFixed (fun p =>
        v (Function.update (Function.update s k p.1) (nextIdx n hn k) p.2)) :=
    ⟨fun h k => h k k.2, fun h k _ => h k⟩
  rw [hall, cyclic_EMFixed_iff hn]

/-- Every vector in `E₁ = span{v₁₂^{⊗ n}, v₁₃^{⊗ n}}` is fixed by `layerTransferLT n hn`. -/
theorem layerTransferLT_fixed_of_mem_E1 (n : ℕ) (hn : 2 ≤ n) (c₁ c₂ : ℂ) :
    layerTransferLT n hn (c₁ • vecV12Pow n + c₂ • vecV13Pow n) =
      c₁ • vecV12Pow n + c₂ • vecV13Pow n := by
  have hfix := (cyclic_EMFixed_iff hn _).mpr ⟨c₁, c₂, rfl⟩
  have hstep : ∀ (r : ℕ) (hr : r ≤ n),
      applyEMChain n hn r hr (c₁ • vecV12Pow n + c₂ • vecV13Pow n) =
        c₁ • vecV12Pow n + c₂ • vecV13Pow n := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [applyEMChain, ih (by omega)]
      exact applyEM_eq_self_of_fixed ⟨r, by omega⟩ (nextIdx n hn ⟨r, by omega⟩)
        _ (hfix ⟨r, by omega⟩)
  exact hstep n le_rfl

/-- **Appendix F.1 Eigenvalue Theorem (`main.tex:928-964`)**:
for every `n ≥ 2`:
1. `vecV12Pow n` and `vecV13Pow n` are linearly independent eigenvectors of `layerTransferLT n hn`
   with eigenvalue `1`;
2. every eigenvalue `μ : ℂ` with nonzero eigenvector `v ≠ 0` satisfies `‖μ‖ ≤ 1`;
3. `‖μ‖ = 1` implies `μ = 1` and `v ∈ span{vecV12Pow n, vecV13Pow n}`. -/
theorem layerTransferLT_eigenvalue_theorem (n : ℕ) (hn : 2 ≤ n) :
    (layerTransferLT n hn (vecV12Pow n) = vecV12Pow n ∧
      layerTransferLT n hn (vecV13Pow n) = vecV13Pow n ∧
      ∀ c₁ c₂ : ℂ, c₁ • vecV12Pow n + c₂ • vecV13Pow n = 0 → c₁ = 0 ∧ c₂ = 0) ∧
    (∀ (μ : ℂ) (v : (Fin n → Fin 3) → ℂ), v ≠ 0 → layerTransferLT n hn v = μ • v →
      ‖μ‖ ≤ 1 ∧ (‖μ‖ = 1 → μ = 1 ∧ ∃ c₁ c₂ : ℂ, v = c₁ • vecV12Pow n + c₂ • vecV13Pow n)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using layerTransferLT_fixed_of_mem_E1 n hn 1 0
  · simpa using layerTransferLT_fixed_of_mem_E1 n hn 0 1
  · intro c₁ c₂ h
    have h1 := congrFun h (fun _ => 1)
    have h2 := congrFun h (fun _ => 2)
    have hv12_1 : vecV12Pow n (fun _ => 1) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp
    have hv13_1 : vecV13Pow n (fun _ => 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)
    have hv12_2 : vecV12Pow n (fun _ => 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)
    have hv13_2 : vecV13Pow n (fun _ => 2) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hv12_1, hv13_1, hv12_2, hv13_2, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  · intro μ v hv0 heig
    have hpos : 0 < ∑ s : Fin n → Fin 3, Complex.normSq (v s) := by
      rcases Function.ne_iff.mp hv0 with ⟨s₀, hs₀⟩
      have h0 : 0 < Complex.normSq (v s₀) := Complex.normSq_pos.mpr hs₀
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (fun s _ => Complex.normSq_nonneg (v s)) (Finset.mem_univ s₀))
    have hns : (∑ s : Fin n → Fin 3, Complex.normSq (layerTransferLT n hn v s)) =
        Complex.normSq μ * ∑ s : Fin n → Fin 3, Complex.normSq (v s) := by
      rw [heig, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by simp [Complex.normSq_mul]
    have hle : Complex.normSq μ ≤ 1 := by
      have h1 := layerTransferLT_normSq_le n hn v
      rw [hns] at h1
      nlinarith
    have hnorm_le : ‖μ‖ ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq] at hle
      nlinarith [norm_nonneg μ]
    refine ⟨hnorm_le, fun hnorm1 => ?_⟩
    have hns1 : Complex.normSq μ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm1]; norm_num
    have heq_ns : (∑ s, Complex.normSq (layerTransferLT n hn v s)) = ∑ s, Complex.normSq (v s) := by
      rw [hns, hns1, one_mul]
    rcases (layerTransferLT_normSq_eq_iff n hn v).mp heq_ns with ⟨c₁, c₂, rfl⟩
    have hfix := layerTransferLT_fixed_of_mem_E1 n hn c₁ c₂
    rw [heig] at hfix
    have hμ1 : μ = 1 := by
      rcases Function.ne_iff.mp hv0 with ⟨s₀, hs₀⟩
      have hs := congrFun hfix s₀
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      exact mul_right_cancel₀ hs₀ (by simpa using hs)
    exact ⟨hμ1, c₁, c₂, rfl⟩

/-- `E₁⊥` is `layerTransferLT`-invariant and `layerTransferLT` is a strict contraction (`∃ r < 1`)
on `E₁⊥`, yielding exponential convergence `LT^d → P_{E₁}` (`main.tex:500`). -/
theorem layerTransferLT_orth_contraction (n : ℕ) (hn : 2 ≤ n) :
    (∀ v : (Fin n → Fin 3) → ℂ,
        (∑ s, star (vecV12Pow n s) * v s = 0) ∧ (∑ s, star (vecV13Pow n s) * v s = 0) →
        (∑ s, star (vecV12Pow n s) * layerTransferLT n hn v s = 0) ∧
          (∑ s, star (vecV13Pow n s) * layerTransferLT n hn v s = 0)) ∧
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ v : (Fin n → Fin 3) → ℂ,
        (∑ s, star (vecV12Pow n s) * v s = 0) ∧ (∑ s, star (vecV13Pow n s) * v s = 0) →
        (∑ s, Complex.normSq (layerTransferLT n hn v s)) ≤
          r ^ 2 * ∑ s, Complex.normSq (v s) := by
  have hemT_v12 : ∀ q : Fin 3 × Fin 3,
      (∑ p : Fin 3 × Fin 3, tensorProd2 vecV12 vecV12 p * matrixEM p q) =
        tensorProd2 vecV12 vecV12 q := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, tensorProd2, matrixEM] <;>
      norm_num
  have hemT_v13 : ∀ q : Fin 3 × Fin 3,
      (∑ p : Fin 3 × Fin 3, tensorProd2 vecV13 vecV13 p * matrixEM p q) =
        tensorProd2 vecV13 vecV13 q := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, tensorProd2, matrixEM] <;>
      norm_num
  have hpres : ∀ (u : Fin 3 → ℝ),
      (∀ q : Fin 3 × Fin 3, (∑ p : Fin 3 × Fin 3, tensorProd2 u u p * matrixEM p q) =
        tensorProd2 u u q) →
      ∀ (a b : Fin n) (hne : a ≠ b) (v : (Fin n → Fin 3) → ℂ),
        (∑ s : Fin n → Fin 3, (∏ i : Fin n, (u (s i) : ℂ)) * applyEM a b v s) =
          ∑ s : Fin n → Fin 3, (∏ i : Fin n, (u (s i) : ℂ)) * v s := by
    intro u huT a b hne v
    let e := splitTwoEquiv a b hne
    have hfac : ∀ (r : {i : Fin n // i ≠ a ∧ i ≠ b} → Fin 3) (p : Fin 3 × Fin 3),
        (∏ i : Fin n, (u (e.symm (r, p) i) : ℂ)) =
          (tensorProd2 u u p : ℂ) * ∏ i : {i : Fin n // i ≠ a ∧ i ≠ b}, (u (r i) : ℂ) := by
      intro r p
      have hmem2 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _ hmem2]
      have ha : e.symm (r, p) a = p.1 := by simp [e, splitTwoEquiv]
      have hb : e.symm (r, p) b = p.2 := by simp [e, splitTwoEquiv, hne.symm]
      rw [ha, hb, ← mul_assoc]
      congr 1
      · simp [tensorProd2]
      · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
            (Finset.mem_erase.mp hi).1⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro ⟨i, hia, hib⟩ _
          exact ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ _⟩⟩, rfl⟩
        · intro i hi
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [e, splitTwoEquiv, hia, hib]
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type,
      ← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    set R : ℂ := ∏ i : {i : Fin n // i ≠ a ∧ i ≠ b}, (u (r i) : ℂ)
    have hslice : ∀ p : Fin 3 × Fin 3,
        applyEM a b v (e.symm (r, p)) =
          ∑ q : Fin 3 × Fin 3, (matrixEM p q : ℂ) * v (e.symm (r, q)) := by
      intro p
      unfold applyEM
      rw [Fintype.sum_prod_type]
      have ha : e.symm (r, p) a = p.1 := by simp [e, splitTwoEquiv]
      have hb : e.symm (r, p) b = p.2 := by simp [e, splitTwoEquiv, hne.symm]
      rw [ha, hb]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      congr 2; funext i
      by_cases hib : i = b
      · subst hib; simp [e, splitTwoEquiv, hne.symm]
      · by_cases hia : i = a
        · subst hia; simp [e, splitTwoEquiv, hib]
        · simp [e, splitTwoEquiv, hia, hib]
    simp_rw [hfac, hslice, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hqT : (∑ p : Fin 3 × Fin 3, (tensorProd2 u u p : ℂ) * (matrixEM p q : ℂ)) =
        (tensorProd2 u u q : ℂ) := by
      exact_mod_cast huT q
    calc (∑ p : Fin 3 × Fin 3,
            (tensorProd2 u u p : ℂ) * R * ((matrixEM p q : ℂ) * v (e.symm (r, q))))
        = (∑ p : Fin 3 × Fin 3, (tensorProd2 u u p : ℂ) * (matrixEM p q : ℂ)) *
            (R * v (e.symm (r, q))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
      _ = (tensorProd2 u u q : ℂ) * R * v (e.symm (r, q)) := by rw [hqT]; ring
  have hchain_pres : ∀ (u : Fin 3 → ℝ),
      (∀ q, (∑ p, tensorProd2 u u p * matrixEM p q) = tensorProd2 u u q) →
      ∀ (r : ℕ) (hr : r ≤ n) (v : (Fin n → Fin 3) → ℂ),
        (∑ s, (∏ i : Fin n, (u (s i) : ℂ)) * applyEMChain n hn r hr v s) =
          ∑ s, (∏ i : Fin n, (u (s i) : ℂ)) * v s := by
    intro u huT r hr v
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [applyEMChain]
      rw [hpres u huT ⟨r, by omega⟩ (nextIdx n hn ⟨r, by omega⟩) (nextIdx_ne hn _), ih (by omega)]
  have hstar_real : ∀ (u : Fin 3 → ℝ) (s : Fin n → Fin 3),
      star (∏ i : Fin n, (u (s i) : ℂ)) = ∏ i : Fin n, (u (s i) : ℂ) := fun u s => by
    rw [← Complex.ofReal_prod, Complex.star_def, Complex.conj_ofReal]
  have hinv : ∀ v : (Fin n → Fin 3) → ℂ,
      (∑ s, star (vecV12Pow n s) * v s = 0) ∧ (∑ s, star (vecV13Pow n s) * v s = 0) →
      (∑ s, star (vecV12Pow n s) * layerTransferLT n hn v s = 0) ∧
        (∑ s, star (vecV13Pow n s) * layerTransferLT n hn v s = 0) := by
    intro v ⟨h1, h2⟩
    constructor
    · simp_rw [vecV12Pow, hstar_real] at h1 ⊢
      exact (hchain_pres vecV12 hemT_v12 n le_rfl v).trans h1
    · simp_rw [vecV13Pow, hstar_real] at h2 ⊢
      exact (hchain_pres vecV13 hemT_v13 n le_rfl v).trans h2
  refine ⟨hinv, ?_⟩
  let S : Set ((Fin n → Fin 3) → ℂ) :=
    {v | (∑ s, Complex.normSq (v s) = 1) ∧
      (∑ s, star (vecV12Pow n s) * v s = 0) ∧ (∑ s, star (vecV13Pow n s) * v s = 0)}
  have hS_closed : IsClosed S := by
    have hc1 : Continuous fun v : (Fin n → Fin 3) → ℂ => ∑ s, Complex.normSq (v s) :=
      continuous_finsetSum _ fun s _ => Complex.continuous_normSq.comp (continuous_apply s)
    have hc2 : Continuous fun v : (Fin n → Fin 3) → ℂ => ∑ s, star (vecV12Pow n s) * v s :=
      continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply s)
    have hc3 : Continuous fun v : (Fin n → Fin 3) → ℂ => ∑ s, star (vecV13Pow n s) * v s :=
      continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply s)
    exact (isClosed_eq hc1 continuous_const).inter
      ((isClosed_eq hc2 continuous_const).inter (isClosed_eq hc3 continuous_const))
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1) := by
    intro v hv s _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : Complex.normSq (v s) ≤ 1 := by
      rw [← hv.1]
      exact Finset.single_le_sum (fun t _ => Complex.normSq_nonneg (v t)) (Finset.mem_univ s)
    rw [Complex.normSq_eq_norm_sq] at hle
    nlinarith [norm_nonneg (v s)]
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hS_closed hS_sub
  have hf_cont : Continuous fun v : (Fin n → Fin 3) → ℂ =>
      ∑ s, Complex.normSq (layerTransferLT n hn v s) := by
    have hchain_cont : ∀ (r : ℕ) (hr : r ≤ n) (s : Fin n → Fin 3),
        Continuous fun v : (Fin n → Fin 3) → ℂ => applyEMChain n hn r hr v s := by
      intro r hr
      induction r with
      | zero => intro s; exact continuous_apply s
      | succ r ih =>
        intro s
        simp only [applyEMChain, applyEM]
        exact continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun w _ =>
          continuous_const.mul (ih (by omega) _)
    exact continuous_finsetSum _ fun s _ =>
      Complex.continuous_normSq.comp (hchain_cont n le_rfl s)
  by_cases hneS : S.Nonempty
  · rcases hS_compact.exists_isMaxOn hneS hf_cont.continuousOn with ⟨v₀, hv₀S, hmax⟩
    have hlt1 : (∑ s, Complex.normSq (layerTransferLT n hn v₀ s)) < 1 := by
      have hle1 : (∑ s, Complex.normSq (layerTransferLT n hn v₀ s)) ≤ 1 := by
        rw [← hv₀S.1]; exact layerTransferLT_normSq_le n hn v₀
      refine lt_of_le_of_ne hle1 fun heq1 => ?_
      rw [← hv₀S.1] at heq1
      rcases (layerTransferLT_normSq_eq_iff n hn v₀).mp heq1 with ⟨c₁, c₂, hv₀eq⟩
      have h0 : ∑ s, Complex.normSq (v₀ s) = 0 := by
        have hdot : (∑ s, star (v₀ s) * v₀ s) = 0 := by
          calc (∑ s, star (v₀ s) * v₀ s)
              = star c₁ * (∑ s, star (vecV12Pow n s) * v₀ s) +
                  star c₂ * (∑ s, star (vecV13Pow n s) * v₀ s) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun s _ => ?_
                have hvs : v₀ s = c₁ * vecV12Pow n s + c₂ * vecV13Pow n s := by
                  simpa using congrFun hv₀eq s
                conv_lhs => arg 1; rw [hvs]
                simp only [star_add, star_mul']
                ring
            _ = 0 := by rw [hv₀S.2.1, hv₀S.2.2]; ring
        have hre := congrArg Complex.re hdot
        simp only [Complex.re_sum, Complex.zero_re] at hre
        have hterm : ∀ s, (star (v₀ s) * v₀ s).re = Complex.normSq (v₀ s) := fun s => by
          rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.normSq_apply]
          ring
        simp_rw [hterm] at hre; exact hre
      linarith [hv₀S.1]
    have hnn : 0 ≤ ∑ s, Complex.normSq (layerTransferLT n hn v₀ s) :=
      Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _
    refine ⟨Real.sqrt (∑ s, Complex.normSq (layerTransferLT n hn v₀ s)), Real.sqrt_nonneg _,
      by rw [Real.sqrt_lt' (by norm_num)]; linarith, ?_⟩
    intro v hvorth
    rw [Real.sq_sqrt hnn]
    set M := ∑ s, Complex.normSq (v s)
    by_cases hM : M = 0
    · have hv0 : v = 0 := by
        funext s
        have hle : Complex.normSq (v s) ≤ 0 := by
          rw [← hM]
          exact Finset.single_le_sum (fun t _ => Complex.normSq_nonneg (v t)) (Finset.mem_univ s)
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      subst hv0; simp [M]
    · have hMpos : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Ne.symm hM)
      let c : ℂ := ((Real.sqrt M)⁻¹ : ℝ)
      let u := c • v
      have huS : u ∈ S := by
        refine ⟨?_, ?_, ?_⟩
        · have hcn : Complex.normSq c = M⁻¹ := by
            simp only [c, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt hMpos.le]
          calc (∑ s, Complex.normSq (u s))
              = Complex.normSq c * M := by
                simp only [u, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum, M]
            _ = 1 := by rw [hcn, inv_mul_cancel₀ hMpos.ne']
        · calc (∑ s, star (vecV12Pow n s) * u s)
              = c * ∑ s, star (vecV12Pow n s) * v s := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
                  simp only [u, Pi.smul_apply, smul_eq_mul]; ring
            _ = 0 := by rw [hvorth.1, mul_zero]
        · calc (∑ s, star (vecV13Pow n s) * u s)
              = c * ∑ s, star (vecV13Pow n s) * v s := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
                  simp only [u, Pi.smul_apply, smul_eq_mul]; ring
            _ = 0 := by rw [hvorth.2, mul_zero]
      have hbound : (∑ s, Complex.normSq (layerTransferLT n hn u s)) ≤
          ∑ s, Complex.normSq (layerTransferLT n hn v₀ s) := hmax huS
      have hscale : (∑ s, Complex.normSq (layerTransferLT n hn u s)) =
          M⁻¹ * ∑ s, Complex.normSq (layerTransferLT n hn v s) := by
        have hcn : Complex.normSq c = M⁻¹ := by
          simp only [c, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt hMpos.le]
        simp only [u, map_smul, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
          ← Finset.mul_sum, hcn]
      rw [hscale] at hbound
      have := mul_le_mul_of_nonneg_left hbound hMpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at this
      linarith
  · refine ⟨0, le_rfl, zero_lt_one, fun v hvorth => ?_⟩
    set M := ∑ s, Complex.normSq (v s)
    by_cases hM : M = 0
    · have hv0 : v = 0 := by
        funext s
        have hle : Complex.normSq (v s) ≤ 0 := by
          rw [← hM]
          exact Finset.single_le_sum (fun t _ => Complex.normSq_nonneg (v t)) (Finset.mem_univ s)
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      subst hv0; simp [M]
    · exfalso
      have hMpos : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Ne.symm hM)
      let c : ℂ := ((Real.sqrt M)⁻¹ : ℝ)
      apply hneS
      refine ⟨c • v, ?_, ?_, ?_⟩
      · have hcn : Complex.normSq c = M⁻¹ := by
          simp only [c, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt hMpos.le]
        calc (∑ s, Complex.normSq ((c • v) s))
            = Complex.normSq c * M := by
              simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum, M]
          _ = 1 := by rw [hcn, inv_mul_cancel₀ hMpos.ne']
      · calc (∑ s, star (vecV12Pow n s) * (c • v) s)
            = c * ∑ s, star (vecV12Pow n s) * v s := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
                simp only [Pi.smul_apply, smul_eq_mul]; ring
          _ = 0 := by rw [hvorth.1, mul_zero]
      · calc (∑ s, star (vecV13Pow n s) * (c • v) s)
            = c * ∑ s, star (vecV13Pow n s) * v s := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
                simp only [Pi.smul_apply, smul_eq_mul]; ring
          _ = 0 := by rw [hvorth.2, mul_zero]

end Papers.arxiv_2102_01828
