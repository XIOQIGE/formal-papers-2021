module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß, "Local
   Convergence of Adaptive Gradient Descent Optimizers", arXiv:2102.09804 (v1),
   https://arxiv.org/abs/2102.09804. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Block Euclidean State Spaces, Vector Operators, and Hessian Hyperparameter Condition

Core Euclidean block state spaces `ℝ^{2n}` and `ℝ^{3n}`, coordinatewise vector operators,
Hessian matrix representation via `TauCeti.hessianOperator`, and the ADAM hyperparameter
eigenvalue inequality `SatisfiesAdamBound` from Bock and Weiß (`arXiv:2102.09804v1`). All results
in this module are proved under standard Lean axioms.

## Main declarations

- **Block state spaces & embeddings**: `TwoBlockSpace`, `twoBlock`, `twoBlockV`, `twoBlockW`,
  `twoBlockVCLM`, `twoBlockWCLM`, `twoBlockInVCLM`, `twoBlockInWCLM`, `twoBlockCLM`,
  `ThreeBlockSpace`, `threeBlock`, `block1`, `block2`, `block3`, `block1CLM`, `block2CLM`,
  `block3CLM`, `threeBlockIn1CLM`, `threeBlockIn2CLM`, `threeBlockIn3CLM`, `swapBlocks12`.
- **Coordinatewise operations**: `vecSq`, `vecMul`, `vecDiv`, `vecSqrtAddSq`, `vecSqrt`,
  `vecAddScalar`.
- **Hessian & hyperparameter bound**: `hessianMatrix`, `hessianMatrix_apply`, `toLin_hessianMatrix`,
  `hessianMatrix_mulVec`, `isHermitian_hessianMatrix`, `SatisfiesAdamBound`,
  `satisfiesAdamBound_iff_sup'`, `posDef_eigenvalues_pos_of_hessian`.

## Source correspondence

Formalized from `arXiv:2102.09804v1`
(`Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex`):
- Section II.A (``): block state vectors
  `x = (m, v, w) ∈ ℝ^{3n}`, `(v, w) ∈ ℝ^{2n}`, componentwise squaring/division/roots.
- ``: `hessianMatrix`, `SatisfiesAdamBound`,
  `satisfiesAdamBound_iff_sup'`.

## Formalization Notes

None in the declarations of this module.
-/

public section

open scoped Gradient Matrix

namespace Papers.arxiv_2102_09804

/-! ### Two-block and three-block Euclidean state spaces -/

/-- Two-block Euclidean state space `ℝ^{2n}` for optimizers tracking `(v, w)`. -/
abbrev TwoBlockSpace (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- Pack a pair `(v, w)` in `ℝ^n × ℝ^n` into `TwoBlockSpace n`. -/
noncomputable def twoBlock {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) : TwoBlockSpace n :=
  WithLp.toLp 2 (Sum.elim v.ofLp w.ofLp)

/-- First block projection `(v, w) ↦ v` on `TwoBlockSpace n`. -/
noncomputable def twoBlockV {n : ℕ} (x : TwoBlockSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inl i))

/-- Second block projection `(v, w) ↦ w` on `TwoBlockSpace n`. -/
noncomputable def twoBlockW {n : ℕ} (x : TwoBlockSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inr i))

section TwoBlockAPI

variable {n : ℕ}

theorem twoBlock_def (v w : EuclideanSpace ℝ (Fin n)) :
    twoBlock v w = WithLp.toLp 2 (Sum.elim v.ofLp w.ofLp) := by rfl

theorem twoBlockV_def (x : TwoBlockSpace n) :
    twoBlockV x = WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inl i)) := by rfl

theorem twoBlockW_def (x : TwoBlockSpace n) :
    twoBlockW x = WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inr i)) := by rfl

@[simp, grind =]
theorem twoBlock_inl (v w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    twoBlock v w (Sum.inl i) = v i := by rfl

@[simp, grind =]
theorem twoBlock_inr (v w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    twoBlock v w (Sum.inr i) = w i := by rfl

@[simp, grind =]
theorem twoBlockV_apply (x : TwoBlockSpace n) (i : Fin n) :
    twoBlockV x i = x (Sum.inl i) := by rfl

@[simp, grind =]
theorem twoBlockW_apply (x : TwoBlockSpace n) (i : Fin n) :
    twoBlockW x i = x (Sum.inr i) := by rfl

@[simp, grind =]
theorem twoBlockV_twoBlock (v w : EuclideanSpace ℝ (Fin n)) :
    twoBlockV (twoBlock v w) = v := by ext i; rfl

@[simp, grind =]
theorem twoBlockW_twoBlock (v w : EuclideanSpace ℝ (Fin n)) :
    twoBlockW (twoBlock v w) = w := by ext i; rfl

@[simp, grind =]
theorem twoBlock_eta (x : TwoBlockSpace n) :
    twoBlock (twoBlockV x) (twoBlockW x) = x := by
  ext (i | i) <;> rfl

/-- Extensionality for `TwoBlockSpace n` via its two block projections. -/
theorem twoBlock_ext {x y : TwoBlockSpace n}
    (hv : twoBlockV x = twoBlockV y) (hw : twoBlockW x = twoBlockW y) : x = y := by
  rw [← twoBlock_eta x, ← twoBlock_eta y, hv, hw]

@[simp, grind =]
theorem twoBlock_zero :
    twoBlock (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem twoBlockV_zero : twoBlockV (0 : TwoBlockSpace n) = 0 := by ext i; rfl

@[simp, grind =]
theorem twoBlockW_zero : twoBlockW (0 : TwoBlockSpace n) = 0 := by ext i; rfl

@[simp, grind =]
theorem twoBlock_add (v₁ w₁ v₂ w₂ : EuclideanSpace ℝ (Fin n)) :
    twoBlock v₁ w₁ + twoBlock v₂ w₂ = twoBlock (v₁ + v₂) (w₁ + w₂) := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem twoBlockV_add (x y : TwoBlockSpace n) :
    twoBlockV (x + y) = twoBlockV x + twoBlockV y := by ext i; rfl

@[simp, grind =]
theorem twoBlockW_add (x y : TwoBlockSpace n) :
    twoBlockW (x + y) = twoBlockW x + twoBlockW y := by ext i; rfl

@[simp, grind =]
theorem twoBlock_sub (v₁ w₁ v₂ w₂ : EuclideanSpace ℝ (Fin n)) :
    twoBlock v₁ w₁ - twoBlock v₂ w₂ = twoBlock (v₁ - v₂) (w₁ - w₂) := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem twoBlockV_sub (x y : TwoBlockSpace n) :
    twoBlockV (x - y) = twoBlockV x - twoBlockV y := by ext i; rfl

@[simp, grind =]
theorem twoBlockW_sub (x y : TwoBlockSpace n) :
    twoBlockW (x - y) = twoBlockW x - twoBlockW y := by ext i; rfl

@[simp, grind =]
theorem twoBlock_smul (c : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    c • twoBlock v w = twoBlock (c • v) (c • w) := by
  ext (i | i) <;> rfl

@[simp, grind =]
theorem twoBlockV_smul (c : ℝ) (x : TwoBlockSpace n) :
    twoBlockV (c • x) = c • twoBlockV x := by ext i; rfl

@[simp, grind =]
theorem twoBlockW_smul (c : ℝ) (x : TwoBlockSpace n) :
    twoBlockW (c • x) = c • twoBlockW x := by ext i; rfl

/-- Squared Euclidean norm on `TwoBlockSpace n` splits as the sum of block squared norms. -/
theorem norm_twoBlock_sq (v w : EuclideanSpace ℝ (Fin n)) :
    ‖twoBlock v w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, twoBlock_inl, twoBlock_inr]

/-- First block projection is nonexpansive in Euclidean norm. -/
theorem norm_twoBlockV_le (x : TwoBlockSpace n) : ‖twoBlockV x‖ ≤ ‖x‖ := by
  have hsq : ‖twoBlockV x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_twoBlock_sq (twoBlockV x) (twoBlockW x)
    rw [twoBlock_eta] at h
    linarith [sq_nonneg ‖twoBlockW x‖]
  nlinarith [norm_nonneg (twoBlockV x), norm_nonneg x]

/-- Second block projection is nonexpansive in Euclidean norm. -/
theorem norm_twoBlockW_le (x : TwoBlockSpace n) : ‖twoBlockW x‖ ≤ ‖x‖ := by
  have hsq : ‖twoBlockW x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_twoBlock_sq (twoBlockV x) (twoBlockW x)
    rw [twoBlock_eta] at h
    linarith [sq_nonneg ‖twoBlockV x‖]
  nlinarith [norm_nonneg (twoBlockW x), norm_nonneg x]

/-- Triangle upper bound on the Euclidean norm of `twoBlock v w`. -/
theorem norm_twoBlock_le (v w : EuclideanSpace ℝ (Fin n)) :
    ‖twoBlock v w‖ ≤ ‖v‖ + ‖w‖ := by
  have hsq : ‖twoBlock v w‖ ^ 2 ≤ (‖v‖ + ‖w‖) ^ 2 := by
    rw [norm_twoBlock_sq]
    nlinarith [norm_nonneg v, norm_nonneg w]
  nlinarith [norm_nonneg (twoBlock v w), norm_nonneg v, norm_nonneg w]

/-- First block projection on `TwoBlockSpace n` as a continuous linear map. -/
noncomputable def twoBlockVCLM (n : ℕ) :
    TwoBlockSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := twoBlockV
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

/-- Second block projection on `TwoBlockSpace n` as a continuous linear map. -/
noncomputable def twoBlockWCLM (n : ℕ) :
    TwoBlockSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := twoBlockW
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

/-- First block embedding `v ↦ twoBlock v 0` as a continuous linear map. -/
noncomputable def twoBlockInVCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] TwoBlockSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ twoBlock v 0
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }

/-- Second block embedding `w ↦ twoBlock 0 w` as a continuous linear map. -/
noncomputable def twoBlockInWCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] TwoBlockSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ twoBlock 0 w
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }

/-- Product packing `(v, w) ↦ twoBlock v w` as a continuous linear map. -/
noncomputable def twoBlockCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] TwoBlockSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ twoBlock p.1 p.2
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp }

@[simp, grind =]
theorem twoBlockVCLM_apply (x : TwoBlockSpace n) : twoBlockVCLM n x = twoBlockV x := by rfl

@[simp, grind =]
theorem twoBlockWCLM_apply (x : TwoBlockSpace n) : twoBlockWCLM n x = twoBlockW x := by rfl

@[simp, grind =]
theorem twoBlockInVCLM_apply (v : EuclideanSpace ℝ (Fin n)) :
    twoBlockInVCLM n v = twoBlock v 0 := by rfl

@[simp, grind =]
theorem twoBlockInWCLM_apply (w : EuclideanSpace ℝ (Fin n)) :
    twoBlockInWCLM n w = twoBlock 0 w := by rfl

@[simp, grind =]
theorem twoBlockCLM_apply (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    twoBlockCLM n p = twoBlock p.1 p.2 := by rfl

/-- Decomposition of `twoBlock` into the sum of its two continuous linear embeddings. -/
theorem twoBlock_eq_add_inCLM (v w : EuclideanSpace ℝ (Fin n)) :
    twoBlock v w = twoBlockInVCLM n v + twoBlockInWCLM n w := by
  simp

end TwoBlockAPI

/-- Three-block Euclidean state space `ℝ^{3n}` for optimizers tracking three `ℝ^n` blocks
(such as `(m, v, w)` for ADAM or `(v, m, w)` for AdaDelta and GAMS). -/
abbrev ThreeBlockSpace (n : ℕ) := EuclideanSpace ℝ ((Fin n ⊕ Fin n) ⊕ Fin n)

/-- Pack a triple `(a, b, c)` in `(ℝ^n)^3` into `ThreeBlockSpace n`. -/
noncomputable def threeBlock {n : ℕ} (a b c : EuclideanSpace ℝ (Fin n)) : ThreeBlockSpace n :=
  WithLp.toLp 2 (Sum.elim (Sum.elim a.ofLp b.ofLp) c.ofLp)

/-- First block projection `(a, b, c) ↦ a` on `ThreeBlockSpace n`. -/
noncomputable def block1 {n : ℕ} (x : ThreeBlockSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inl (Sum.inl i)))

/-- Second block projection `(a, b, c) ↦ b` on `ThreeBlockSpace n`. -/
noncomputable def block2 {n : ℕ} (x : ThreeBlockSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inl (Sum.inr i)))

/-- Third block projection `(a, b, c) ↦ c` on `ThreeBlockSpace n`. -/
noncomputable def block3 {n : ℕ} (x : ThreeBlockSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inr i))

/-- Swap the first two blocks of a state in `ThreeBlockSpace n`: `(a, b, c) ↦ (b, a, c)`. -/
noncomputable def swapBlocks12 {n : ℕ} (x : ThreeBlockSpace n) : ThreeBlockSpace n :=
  threeBlock (block2 x) (block1 x) (block3 x)

section ThreeBlockAPI

variable {n : ℕ}

theorem threeBlock_def (a b c : EuclideanSpace ℝ (Fin n)) :
    threeBlock a b c = WithLp.toLp 2 (Sum.elim (Sum.elim a.ofLp b.ofLp) c.ofLp) := by rfl

theorem block1_def (x : ThreeBlockSpace n) :
    block1 x = WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inl (Sum.inl i))) := by rfl

theorem block2_def (x : ThreeBlockSpace n) :
    block2 x = WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inl (Sum.inr i))) := by rfl

theorem block3_def (x : ThreeBlockSpace n) :
    block3 x = WithLp.toLp 2 (fun i ↦ x.ofLp (Sum.inr i)) := by rfl

theorem swapBlocks12_def (x : ThreeBlockSpace n) :
    swapBlocks12 x = threeBlock (block2 x) (block1 x) (block3 x) := by rfl

@[simp, grind =]
theorem threeBlock_inl_inl (a b c : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    threeBlock a b c (Sum.inl (Sum.inl i)) = a i := by rfl

@[simp, grind =]
theorem threeBlock_inl_inr (a b c : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    threeBlock a b c (Sum.inl (Sum.inr i)) = b i := by rfl

@[simp, grind =]
theorem threeBlock_inr (a b c : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    threeBlock a b c (Sum.inr i) = c i := by rfl

@[simp, grind =]
theorem block1_apply (x : ThreeBlockSpace n) (i : Fin n) :
    block1 x i = x (Sum.inl (Sum.inl i)) := by rfl

@[simp, grind =]
theorem block2_apply (x : ThreeBlockSpace n) (i : Fin n) :
    block2 x i = x (Sum.inl (Sum.inr i)) := by rfl

@[simp, grind =]
theorem block3_apply (x : ThreeBlockSpace n) (i : Fin n) :
    block3 x i = x (Sum.inr i) := by rfl

@[simp, grind =]
theorem block1_threeBlock (a b c : EuclideanSpace ℝ (Fin n)) :
    block1 (threeBlock a b c) = a := by ext i; rfl

@[simp, grind =]
theorem block2_threeBlock (a b c : EuclideanSpace ℝ (Fin n)) :
    block2 (threeBlock a b c) = b := by ext i; rfl

@[simp, grind =]
theorem block3_threeBlock (a b c : EuclideanSpace ℝ (Fin n)) :
    block3 (threeBlock a b c) = c := by ext i; rfl

@[simp, grind =]
theorem threeBlock_eta (x : ThreeBlockSpace n) :
    threeBlock (block1 x) (block2 x) (block3 x) = x := by
  ext ((i | i) | i) <;> rfl

/-- Extensionality for `ThreeBlockSpace n` via its three block projections. -/
theorem threeBlock_ext {x y : ThreeBlockSpace n}
    (h1 : block1 x = block1 y) (h2 : block2 x = block2 y) (h3 : block3 x = block3 y) :
    x = y := by
  rw [← threeBlock_eta x, ← threeBlock_eta y, h1, h2, h3]

@[simp, grind =]
theorem threeBlock_zero :
    threeBlock (0 : EuclideanSpace ℝ (Fin n)) 0 0 = 0 := by
  ext ((i | i) | i) <;> rfl

@[simp, grind =]
theorem block1_zero : block1 (0 : ThreeBlockSpace n) = 0 := by ext i; rfl

@[simp, grind =]
theorem block2_zero : block2 (0 : ThreeBlockSpace n) = 0 := by ext i; rfl

@[simp, grind =]
theorem block3_zero : block3 (0 : ThreeBlockSpace n) = 0 := by ext i; rfl

@[simp, grind =]
theorem threeBlock_add (a₁ b₁ c₁ a₂ b₂ c₂ : EuclideanSpace ℝ (Fin n)) :
    threeBlock a₁ b₁ c₁ + threeBlock a₂ b₂ c₂ = threeBlock (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext ((i | i) | i) <;> rfl

@[simp, grind =]
theorem block1_add (x y : ThreeBlockSpace n) :
    block1 (x + y) = block1 x + block1 y := by ext i; rfl

@[simp, grind =]
theorem block2_add (x y : ThreeBlockSpace n) :
    block2 (x + y) = block2 x + block2 y := by ext i; rfl

@[simp, grind =]
theorem block3_add (x y : ThreeBlockSpace n) :
    block3 (x + y) = block3 x + block3 y := by ext i; rfl

@[simp, grind =]
theorem threeBlock_sub (a₁ b₁ c₁ a₂ b₂ c₂ : EuclideanSpace ℝ (Fin n)) :
    threeBlock a₁ b₁ c₁ - threeBlock a₂ b₂ c₂ = threeBlock (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext ((i | i) | i) <;> rfl

@[simp, grind =]
theorem block1_sub (x y : ThreeBlockSpace n) :
    block1 (x - y) = block1 x - block1 y := by ext i; rfl

@[simp, grind =]
theorem block2_sub (x y : ThreeBlockSpace n) :
    block2 (x - y) = block2 x - block2 y := by ext i; rfl

@[simp, grind =]
theorem block3_sub (x y : ThreeBlockSpace n) :
    block3 (x - y) = block3 x - block3 y := by ext i; rfl

@[simp, grind =]
theorem threeBlock_smul (s : ℝ) (a b c : EuclideanSpace ℝ (Fin n)) :
    s • threeBlock a b c = threeBlock (s • a) (s • b) (s • c) := by
  ext ((i | i) | i) <;> rfl

@[simp, grind =]
theorem block1_smul (s : ℝ) (x : ThreeBlockSpace n) :
    block1 (s • x) = s • block1 x := by ext i; rfl

@[simp, grind =]
theorem block2_smul (s : ℝ) (x : ThreeBlockSpace n) :
    block2 (s • x) = s • block2 x := by ext i; rfl

@[simp, grind =]
theorem block3_smul (s : ℝ) (x : ThreeBlockSpace n) :
    block3 (s • x) = s • block3 x := by ext i; rfl

@[simp, grind =]
theorem block1_swapBlocks12 (x : ThreeBlockSpace n) : block1 (swapBlocks12 x) = block2 x := by rfl

@[simp, grind =]
theorem block2_swapBlocks12 (x : ThreeBlockSpace n) : block2 (swapBlocks12 x) = block1 x := by rfl

@[simp, grind =]
theorem block3_swapBlocks12 (x : ThreeBlockSpace n) : block3 (swapBlocks12 x) = block3 x := by rfl

@[simp, grind =]
theorem swapBlocks12_threeBlock (a b c : EuclideanSpace ℝ (Fin n)) :
    swapBlocks12 (threeBlock a b c) = threeBlock b a c := by rfl

@[simp, grind =]
theorem swapBlocks12_swapBlocks12 (x : ThreeBlockSpace n) :
    swapBlocks12 (swapBlocks12 x) = x := by
  exact threeBlock_ext rfl rfl rfl

/-- Squared Euclidean norm on `ThreeBlockSpace n` splits as the sum of block squared norms. -/
theorem norm_threeBlock_sq (a b c : EuclideanSpace ℝ (Fin n)) :
    ‖threeBlock a b c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, threeBlock_inl_inl,
    threeBlock_inl_inr, threeBlock_inr]

/-- First block projection on `ThreeBlockSpace n` is nonexpansive in Euclidean norm. -/
theorem norm_block1_le (x : ThreeBlockSpace n) : ‖block1 x‖ ≤ ‖x‖ := by
  have hsq : ‖block1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_threeBlock_sq (block1 x) (block2 x) (block3 x)
    rw [threeBlock_eta] at h
    linarith [sq_nonneg ‖block2 x‖, sq_nonneg ‖block3 x‖]
  nlinarith [norm_nonneg (block1 x), norm_nonneg x]

/-- Second block projection on `ThreeBlockSpace n` is nonexpansive in Euclidean norm. -/
theorem norm_block2_le (x : ThreeBlockSpace n) : ‖block2 x‖ ≤ ‖x‖ := by
  have hsq : ‖block2 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_threeBlock_sq (block1 x) (block2 x) (block3 x)
    rw [threeBlock_eta] at h
    linarith [sq_nonneg ‖block1 x‖, sq_nonneg ‖block3 x‖]
  nlinarith [norm_nonneg (block2 x), norm_nonneg x]

/-- Third block projection on `ThreeBlockSpace n` is nonexpansive in Euclidean norm. -/
theorem norm_block3_le (x : ThreeBlockSpace n) : ‖block3 x‖ ≤ ‖x‖ := by
  have hsq : ‖block3 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_threeBlock_sq (block1 x) (block2 x) (block3 x)
    rw [threeBlock_eta] at h
    linarith [sq_nonneg ‖block1 x‖, sq_nonneg ‖block2 x‖]
  nlinarith [norm_nonneg (block3 x), norm_nonneg x]

/-- Triangle upper bound on the Euclidean norm of `threeBlock a b c`. -/
theorem norm_threeBlock_le (a b c : EuclideanSpace ℝ (Fin n)) :
    ‖threeBlock a b c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have hsq : ‖threeBlock a b c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by
    rw [norm_threeBlock_sq]
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  nlinarith [norm_nonneg (threeBlock a b c), norm_nonneg a, norm_nonneg b, norm_nonneg c]

/-- Norm of a three-block vector supported only in the third block equals the norm of that
block. -/
@[simp, grind =]
theorem norm_threeBlock_zero_zero (c : EuclideanSpace ℝ (Fin n)) :
    ‖threeBlock (0 : EuclideanSpace ℝ (Fin n)) 0 c‖ = ‖c‖ := by
  have hsq : ‖threeBlock (0 : EuclideanSpace ℝ (Fin n)) 0 c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [norm_threeBlock_sq]; simp
  nlinarith [norm_nonneg (threeBlock (0 : EuclideanSpace ℝ (Fin n)) 0 c), norm_nonneg c]

/-- First block projection on `ThreeBlockSpace n` as a continuous linear map. -/
noncomputable def block1CLM (n : ℕ) :
    ThreeBlockSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := block1
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

/-- Second block projection on `ThreeBlockSpace n` as a continuous linear map. -/
noncomputable def block2CLM (n : ℕ) :
    ThreeBlockSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := block2
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

/-- Third block projection on `ThreeBlockSpace n` as a continuous linear map. -/
noncomputable def block3CLM (n : ℕ) :
    ThreeBlockSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := block3
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

/-- First block embedding `a ↦ threeBlock a 0 0` as a continuous linear map. -/
noncomputable def threeBlockIn1CLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ThreeBlockSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ threeBlock a 0 0
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }

/-- Second block embedding `b ↦ threeBlock 0 b 0` as a continuous linear map. -/
noncomputable def threeBlockIn2CLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ThreeBlockSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b ↦ threeBlock 0 b 0
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }

/-- Third block embedding `c ↦ threeBlock 0 0 c` as a continuous linear map. -/
noncomputable def threeBlockIn3CLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ThreeBlockSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ threeBlock 0 0 c
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }

@[simp, grind =]
theorem block1CLM_apply (x : ThreeBlockSpace n) : block1CLM n x = block1 x := by rfl

@[simp, grind =]
theorem block2CLM_apply (x : ThreeBlockSpace n) : block2CLM n x = block2 x := by rfl

@[simp, grind =]
theorem block3CLM_apply (x : ThreeBlockSpace n) : block3CLM n x = block3 x := by rfl

@[simp, grind =]
theorem threeBlockIn1CLM_apply (a : EuclideanSpace ℝ (Fin n)) :
    threeBlockIn1CLM n a = threeBlock a 0 0 := by rfl

@[simp, grind =]
theorem threeBlockIn2CLM_apply (b : EuclideanSpace ℝ (Fin n)) :
    threeBlockIn2CLM n b = threeBlock 0 b 0 := by rfl

@[simp, grind =]
theorem threeBlockIn3CLM_apply (c : EuclideanSpace ℝ (Fin n)) :
    threeBlockIn3CLM n c = threeBlock 0 0 c := by rfl

/-- Decomposition of `threeBlock` into the sum of its three continuous linear embeddings. -/
theorem threeBlock_eq_add_inCLM (a b c : EuclideanSpace ℝ (Fin n)) :
    threeBlock a b c = threeBlockIn1CLM n a + threeBlockIn2CLM n b + threeBlockIn3CLM n c := by
  simp

end ThreeBlockAPI

/-! ### Coordinatewise vector operations -/

/-- Componentwise squaring of a vector in `ℝ^n`. -/
noncomputable def vecSq {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (u i) ^ 2)

/-- Componentwise (Hadamard) product of two vectors in `ℝ^n`. -/
noncomputable def vecMul {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ u i * v i)

/-- Componentwise division of two vectors in `ℝ^n`. -/
noncomputable def vecDiv {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ u i / v i)

/-- Componentwise smoothed square root `i ↦ √(v i + ε ^ 2)`. -/
noncomputable def vecSqrtAddSq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt (v i + ε ^ 2))

/-- Componentwise square root `i ↦ √(v i)`. -/
noncomputable def vecSqrt {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt (v i))

/-- Componentwise addition of a scalar `c` to every coordinate of `v`. -/
noncomputable def vecAddScalar {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ v i + c)

section VecOpsAPI

variable {n : ℕ}

theorem vecSq_def (u : EuclideanSpace ℝ (Fin n)) :
    vecSq u = WithLp.toLp 2 (fun i ↦ (u i) ^ 2) := by rfl

theorem vecMul_def (u v : EuclideanSpace ℝ (Fin n)) :
    vecMul u v = WithLp.toLp 2 (fun i ↦ u i * v i) := by rfl

theorem vecDiv_def (u v : EuclideanSpace ℝ (Fin n)) :
    vecDiv u v = WithLp.toLp 2 (fun i ↦ u i / v i) := by rfl

theorem vecSqrtAddSq_def (v : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    vecSqrtAddSq v ε = WithLp.toLp 2 (fun i ↦ Real.sqrt (v i + ε ^ 2)) := by rfl

theorem vecSqrt_def (v : EuclideanSpace ℝ (Fin n)) :
    vecSqrt v = WithLp.toLp 2 (fun i ↦ Real.sqrt (v i)) := by rfl

theorem vecAddScalar_def (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    vecAddScalar v c = WithLp.toLp 2 (fun i ↦ v i + c) := by rfl

@[simp, grind =]
theorem vecSq_apply (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecSq u i = (u i) ^ 2 := by rfl

@[simp, grind =]
theorem vecMul_apply (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecMul u v i = u i * v i := by rfl

@[simp, grind =]
theorem vecDiv_apply (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecDiv u v i = u i / v i := by rfl

@[simp, grind =]
theorem vecSqrtAddSq_apply (v : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (i : Fin n) :
    vecSqrtAddSq v ε i = Real.sqrt (v i + ε ^ 2) := by rfl

@[simp, grind =]
theorem vecSqrt_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecSqrt v i = Real.sqrt (v i) := by rfl

@[simp, grind =]
theorem vecAddScalar_apply (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (i : Fin n) :
    vecAddScalar v c i = v i + c := by rfl

@[simp, grind =]
theorem vecSq_zero : vecSq (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp

@[simp, grind =]
theorem vecMul_zero (u : EuclideanSpace ℝ (Fin n)) : vecMul u 0 = 0 := by
  ext i; simp

@[simp, grind =]
theorem zero_vecMul (v : EuclideanSpace ℝ (Fin n)) : vecMul 0 v = 0 := by
  ext i; simp

@[simp, grind =]
theorem zero_vecDiv (v : EuclideanSpace ℝ (Fin n)) : vecDiv 0 v = 0 := by
  ext i; simp

@[simp, grind =]
theorem vecSqrt_zero : vecSqrt (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp

end VecOpsAPI

/-! ### Hessian matrix and hyperparameter eigenvalue condition -/

/-- Matrix representation of the Hessian operator `TauCeti.hessianOperator f w` in the standard
orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f w).toLinearMap

theorem hessianMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f w =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (TauCeti.hessianOperator f w).toLinearMap := by rfl

/-- Converting `hessianMatrix f w` back to a linear endomorphism on `EuclideanSpace ℝ (Fin n)`
recovers `TauCeti.hessianOperator f w`. -/
theorem toLin_hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (hessianMatrix f w) = (TauCeti.hessianOperator f w).toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, hessianMatrix_def]
  exact Matrix.toLin_toMatrix _ _ _

/-- Entrywise evaluation of `hessianMatrix f w` on standard basis vectors. -/
@[simp, grind =]
theorem hessianMatrix_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix f w i j = TauCeti.hessianOperator f w (EuclideanSpace.single j (1 : ℝ)) i := by
  rw [hessianMatrix_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- Coordinate action of `hessianMatrix f w` matches `TauCeti.hessianOperator f w`. -/
theorem hessianMatrix_mulVec {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hessianMatrix f w *ᵥ v.ofLp) i = TauCeti.hessianOperator f w v i := by
  have h := LinearMap.congr_fun (toLin_hessianMatrix f w) v
  have hi := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) h
  simpa [Matrix.toLpLin_apply] using hi

/-- The Hessian matrix of a `C²` function at `w` is real symmetric (`IsHermitian`). -/
theorem isHermitian_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w) :
    (hessianMatrix f w).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toLin_hessianMatrix]
  exact hf.isSelfAdjoint_hessianOperator.isSymmetric

/-- Eigenvalue hyperparameter inequality for ADAM stability: every eigenvalue `μ_i` of the
Hermitian matrix `H` satisfies `(α / ε) * μ_i * (1 - β₁) < 2 * β₁ + 2`. -/
def SatisfiesAdamBound {n : ℕ} (α ε β₁ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) : Prop :=
  ∀ i : Fin n, (α / ε) * hH.eigenvalues i * (1 - β₁) < 2 * β₁ + 2

theorem satisfiesAdamBound_def {n : ℕ} (α ε β₁ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) :
    SatisfiesAdamBound α ε β₁ H hH =
      ∀ i : Fin n, (α / ε) * hH.eigenvalues i * (1 - β₁) < 2 * β₁ + 2 := by rfl

@[simp, grind =]
theorem satisfiesAdamBound_iff {n : ℕ} (α ε β₁ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) :
    SatisfiesAdamBound α ε β₁ H hH ↔
      ∀ i : Fin n, (α / ε) * hH.eigenvalues i * (1 - β₁) < 2 * β₁ + 2 :=
  Iff.rfl

/-- In positive dimension `n ≠ 0` with `α > 0`, `ε > 0`, and `β₁ < 1`, `SatisfiesAdamBound` is
equivalent to the upper bound expressed in terms of the maximum eigenvalue `Finset.univ.sup'`. -/
theorem satisfiesAdamBound_iff_sup' {n : ℕ} [NeZero n] {α ε β₁ : ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hα : 0 < α) (hε : 0 < ε) (hβ₁ : β₁ < 1) :
    SatisfiesAdamBound α ε β₁ H hH ↔
      (α / ε) * (Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues) * (1 - β₁) <
        2 * β₁ + 2 := by
  have hc : 0 < (α / ε) * (1 - β₁) := mul_pos (div_pos hα hε) (sub_pos.mpr hβ₁)
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
    rw [hi]
    exact h i
  · intro h i
    have hle : hH.eigenvalues i ≤ Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues :=
      Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
    have hmul : (α / ε) * (1 - β₁) * hH.eigenvalues i ≤
        (α / ε) * (1 - β₁) * Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues :=
      mul_le_mul_of_nonneg_left hle hc.le
    linarith

/-- For a positive definite Hessian `H`, every eigenvalue is strictly positive alongside
`SatisfiesAdamBound`. -/
theorem posDef_eigenvalues_pos_of_hessian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f w).PosDef) (i : Fin n) :
    0 < hH.isHermitian.eigenvalues i :=
  hH.eigenvalues_pos i

end Papers.arxiv_2102_09804
