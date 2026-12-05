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

public import Papers.arxiv_2102_09804.AdamSystems

/-!
# Generic Adaptive Method Setup (GAMS) and Concrete Optimizers

The Generic Adaptive Method Setup (`gamsStep`), concrete autonomous dynamical systems for
gradient descent (`sgdStep`), RMSProp (`rmsPropStep`), AdaGrad (`adaGradStep`), and AdaDelta
(`adaDeltaStep`), critical-point fixed-point lemmas, and exact Table I specializations from Bock
and Weiß (`arXiv:2102.09804v1`). All results in this module are proved under standard Lean axioms.

## Main declarations

- **GAMS & Section IV optimizers**: `gamsStep`, `sgdStep`, `sgdStep_apply`, `rmsPropStep`,
  `adaGradStep`, `adaDeltaStep`, `critical_imp_fixedPt_sgdStep`, `critical_imp_fixedPt_rmsPropStep`,
  `critical_imp_fixedPt_adaGradStep`, `critical_imp_fixedPt_adaDeltaStep`, `gamsStep_sgd`,
  `gamsStep_rmsProp`, `gamsStep_adaGrad`, `gamsStep_adaDelta`, `gamsStep_adamAutonomous`.

## Source correspondence

Formalized from `arXiv:2102.09804v1`
(`Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex`):
- ``, ``: `gamsStep`, `sgdStep`, `rmsPropStep`,
  `adaGradStep`, `adaDeltaStep`, `gamsStep_sgd`, `gamsStep_rmsProp`, `gamsStep_adaGrad`,
  `gamsStep_adaDelta`, `gamsStep_adamAutonomous`.

## Formalization Notes

In `` of `arXiv:2102.09804v1`, the first-moment map `\varphi` omits the explicit
third argument `v_{t+1}` in pseudocode line 4 even though the AdaDelta row of
`` reads `v_{t+1}` in `\varphi`; here `gamsStep` passes `v'` as the
third argument `φ m w v'` so that all five rows of `` specialize
directly.
-/

public section

open scoped Gradient

namespace Papers.arxiv_2102_09804

/-! ### Generic Adaptive Method Setup (GAMS) and concrete Section IV optimizers -/

/-- Generic Adaptive Method Setup transition map on `(v, m, w) ∈ ℝ^{3n}`.
Given second-moment update `ψ(v, w)`, first-moment update `φ(m, w, v')` (which may depend on
the updated second moment `v' = ψ(v, w)` as in AdaDelta), and numerator map `d(m, w)`, computes
`v' = ψ v w`, `m' = φ m w v'`, and `w' = w - α • (d m w / √(v' + ε^2))`. -/
noncomputable def gamsStep {n : ℕ} (α ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ThreeBlockSpace n) : ThreeBlockSpace n :=
  let v' := ψ (block1 x) (block3 x)
  let m' := φ (block2 x) (block3 x) v'
  let w' := block3 x - α • vecDiv (d (block2 x) (block3 x)) (vecSqrtAddSq v' ε)
  threeBlock v' m' w'

/-- Full-batch gradient descent step `w ↦ w - α ∇f(w)`. -/
noncomputable def sgdStep {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  w - α • ∇ f w

/-- Autonomous RMSProp transition map on `(v, w) ∈ ℝ^{2n}`. -/
noncomputable def rmsPropStep {n : ℕ} (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : TwoBlockSpace n) : TwoBlockSpace n :=
  let v' := β • twoBlockV x + (1 - β) • vecSq (∇ f (twoBlockW x))
  let w' := twoBlockW x - α • vecDiv (∇ f (twoBlockW x)) (vecSqrtAddSq v' ε)
  twoBlock v' w'

/-- Autonomous AdaGrad transition map on `(v, w) ∈ ℝ^{2n}` with `v' = v + (∇f(w))^2`. -/
noncomputable def adaGradStep {n : ℕ} (α ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : TwoBlockSpace n) : TwoBlockSpace n :=
  let v' := twoBlockV x + vecSq (∇ f (twoBlockW x))
  let w' := twoBlockW x - α • vecDiv (∇ f (twoBlockW x)) (vecSqrtAddSq v' ε)
  twoBlock v' w'

/-- Autonomous AdaDelta transition map (with learning rate `α`) on `(v, m, w) ∈ ℝ^{3n}`. -/
noncomputable def adaDeltaStep {n : ℕ} (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ThreeBlockSpace n) : ThreeBlockSpace n :=
  let g := ∇ f (block3 x)
  let v' := β • block1 x + (1 - β) • vecSq g
  let m' := β • block2 x + (1 - β) • vecMul (vecSq g)
    (vecDiv (vecAddScalar (block2 x) (ε ^ 2)) (vecAddScalar v' (ε ^ 2)))
  let w' := block3 x - α • vecMul (vecDiv (vecSqrtAddSq (block2 x) ε) (vecSqrtAddSq v' ε)) g
  threeBlock v' m' w'

section GamsAPI

variable {n : ℕ}

theorem gamsStep_def (α ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ThreeBlockSpace n) :
    gamsStep α ε ψ φ d x =
      threeBlock (ψ (block1 x) (block3 x))
        (φ (block2 x) (block3 x) (ψ (block1 x) (block3 x)))
        (block3 x - α • vecDiv (d (block2 x) (block3 x))
          (vecSqrtAddSq (ψ (block1 x) (block3 x)) ε)) := by rfl

theorem sgdStep_def (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    sgdStep α f w = w - α • ∇ f w := by rfl

@[simp, grind =]
theorem sgdStep_apply (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sgdStep α f w i = w i - α * ∇ f w i := by rfl

theorem rmsPropStep_def (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : TwoBlockSpace n) :
    rmsPropStep α ε β f x =
      twoBlock (β • twoBlockV x + (1 - β) • vecSq (∇ f (twoBlockW x)))
        (twoBlockW x - α • vecDiv (∇ f (twoBlockW x))
          (vecSqrtAddSq (β • twoBlockV x + (1 - β) • vecSq (∇ f (twoBlockW x))) ε)) := by rfl

theorem adaGradStep_def (α ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : TwoBlockSpace n) :
    adaGradStep α ε f x =
      twoBlock (twoBlockV x + vecSq (∇ f (twoBlockW x)))
        (twoBlockW x - α • vecDiv (∇ f (twoBlockW x))
          (vecSqrtAddSq (twoBlockV x + vecSq (∇ f (twoBlockW x))) ε)) := by rfl

theorem adaDeltaStep_def (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ThreeBlockSpace n) :
    adaDeltaStep α ε β f x =
      threeBlock (β • block1 x + (1 - β) • vecSq (∇ f (block3 x)))
        (β • block2 x + (1 - β) • vecMul (vecSq (∇ f (block3 x)))
          (vecDiv (vecAddScalar (block2 x) (ε ^ 2))
            (vecAddScalar (β • block1 x + (1 - β) • vecSq (∇ f (block3 x))) (ε ^ 2))))
        (block3 x - α • vecMul
          (vecDiv (vecSqrtAddSq (block2 x) ε)
            (vecSqrtAddSq (β • block1 x + (1 - β) • vecSq (∇ f (block3 x))) ε))
          (∇ f (block3 x))) := by rfl

@[simp, grind =]
theorem block1_gamsStep (α ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ThreeBlockSpace n) :
    block1 (gamsStep α ε ψ φ d x) = ψ (block1 x) (block3 x) := by
  simp [gamsStep_def]

@[simp, grind =]
theorem block2_gamsStep (α ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ThreeBlockSpace n) :
    block2 (gamsStep α ε ψ φ d x) = φ (block2 x) (block3 x) (ψ (block1 x) (block3 x)) := by
  simp [gamsStep_def]

@[simp, grind =]
theorem block3_gamsStep (α ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ThreeBlockSpace n) :
    block3 (gamsStep α ε ψ φ d x) =
      block3 x - α • vecDiv (d (block2 x) (block3 x))
        (vecSqrtAddSq (ψ (block1 x) (block3 x)) ε) := by
  simp [gamsStep_def]

@[simp, grind =]
theorem twoBlockV_rmsPropStep (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : TwoBlockSpace n) :
    twoBlockV (rmsPropStep α ε β f x) =
      β • twoBlockV x + (1 - β) • vecSq (∇ f (twoBlockW x)) := by
  simp [rmsPropStep_def]

@[simp, grind =]
theorem twoBlockW_rmsPropStep (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : TwoBlockSpace n) :
    twoBlockW (rmsPropStep α ε β f x) =
      twoBlockW x - α • vecDiv (∇ f (twoBlockW x))
        (vecSqrtAddSq (β • twoBlockV x + (1 - β) • vecSq (∇ f (twoBlockW x))) ε) := by
  simp [rmsPropStep_def]

@[simp, grind =]
theorem twoBlockV_adaGradStep (α ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : TwoBlockSpace n) :
    twoBlockV (adaGradStep α ε f x) = twoBlockV x + vecSq (∇ f (twoBlockW x)) := by
  simp [adaGradStep_def]

@[simp, grind =]
theorem twoBlockW_adaGradStep (α ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : TwoBlockSpace n) :
    twoBlockW (adaGradStep α ε f x) =
      twoBlockW x - α • vecDiv (∇ f (twoBlockW x))
        (vecSqrtAddSq (twoBlockV x + vecSq (∇ f (twoBlockW x))) ε) := by
  simp [adaGradStep_def]

@[simp, grind =]
theorem block1_adaDeltaStep (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ThreeBlockSpace n) :
    block1 (adaDeltaStep α ε β f x) =
      β • block1 x + (1 - β) • vecSq (∇ f (block3 x)) := by
  simp [adaDeltaStep_def]

@[simp, grind =]
theorem block2_adaDeltaStep (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ThreeBlockSpace n) :
    block2 (adaDeltaStep α ε β f x) =
      β • block2 x + (1 - β) • vecMul (vecSq (∇ f (block3 x)))
        (vecDiv (vecAddScalar (block2 x) (ε ^ 2))
          (vecAddScalar (β • block1 x + (1 - β) • vecSq (∇ f (block3 x))) (ε ^ 2))) := by
  simp [adaDeltaStep_def]

@[simp, grind =]
theorem block3_adaDeltaStep (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ThreeBlockSpace n) :
    block3 (adaDeltaStep α ε β f x) =
      block3 x - α • vecMul
        (vecDiv (vecSqrtAddSq (block2 x) ε)
          (vecSqrtAddSq (β • block1 x + (1 - β) • vecSq (∇ f (block3 x))) ε))
        (∇ f (block3 x)) := by
  simp [adaDeltaStep_def]

/-- A critical point `w_star` is a fixed point of `sgdStep`. -/
theorem critical_imp_fixedPt_sgdStep (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {w_star : EuclideanSpace ℝ (Fin n)} (hcrit : ∇ f w_star = 0) :
    sgdStep α f w_star = w_star := by
  simp [sgdStep_def, hcrit]

/-- A critical point `w_star` yields a fixed point `(0, w_star)` of `rmsPropStep`. -/
theorem critical_imp_fixedPt_rmsPropStep (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {w_star : EuclideanSpace ℝ (Fin n)} (hcrit : ∇ f w_star = 0) :
    rmsPropStep α ε β f (twoBlock 0 w_star) = twoBlock 0 w_star := by
  apply twoBlock_ext <;> simp [hcrit]

/-- A critical point `w_star` yields a fixed point `(0, w_star)` of `adaGradStep`. -/
theorem critical_imp_fixedPt_adaGradStep (α ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {w_star : EuclideanSpace ℝ (Fin n)} (hcrit : ∇ f w_star = 0) :
    adaGradStep α ε f (twoBlock 0 w_star) = twoBlock 0 w_star := by
  apply twoBlock_ext <;> simp [hcrit]

/-- A critical point `w_star` yields a fixed point `(0, 0, w_star)` of `adaDeltaStep`. -/
theorem critical_imp_fixedPt_adaDeltaStep (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {w_star : EuclideanSpace ℝ (Fin n)} (hcrit : ∇ f w_star = 0) :
    adaDeltaStep α ε β f (threeBlock 0 0 w_star) = threeBlock 0 0 w_star := by
  apply threeBlock_ext <;> simp [hcrit]

/-- GAMS recovers full-batch gradient descent (`sgdStep`) on the weight block with constant
`ψ(v, w) = 1 - ε^2` and `φ(m, w, v') = d(m, w) = ∇f(w)`. -/
theorem gamsStep_sgd (α ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ThreeBlockSpace n) :
    block3 (gamsStep α ε
      (fun _ _ ↦ vecAddScalar 0 (1 - ε ^ 2))
      (fun _ w _ ↦ ∇ f w)
      (fun _ w ↦ ∇ f w) x) = sgdStep α f (block3 x) := by
  ext i
  simp [sub_add_cancel]

/-- GAMS recovers `rmsPropStep` on the `(v, w)` blocks with `ψ(v, w) = β v + (1 - β) (∇f(w))^2`
and `φ(m, w, v') = d(m, w) = ∇f(w)`. -/
theorem gamsStep_rmsProp (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ThreeBlockSpace n) :
    let y := gamsStep α ε
      (fun v w ↦ β • v + (1 - β) • vecSq (∇ f w))
      (fun _ w _ ↦ ∇ f w)
      (fun _ w ↦ ∇ f w) x
    twoBlock (block1 y) (block3 y) = rmsPropStep α ε β f (twoBlock (block1 x) (block3 x)) := by
  apply twoBlock_ext <;> simp

/-- GAMS recovers `adaGradStep` on the `(v, w)` blocks with `ψ(v, w) = v + (∇f(w))^2` and
`φ(m, w, v') = d(m, w) = ∇f(w)`. -/
theorem gamsStep_adaGrad (α ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ThreeBlockSpace n) :
    let y := gamsStep α ε
      (fun v w ↦ v + vecSq (∇ f w))
      (fun _ w _ ↦ ∇ f w)
      (fun _ w ↦ ∇ f w) x
    twoBlock (block1 y) (block3 y) = adaGradStep α ε f (twoBlock (block1 x) (block3 x)) := by
  apply twoBlock_ext <;> simp

/-- GAMS recovers `adaDeltaStep` identically on all three blocks `(v, m, w)`. -/
theorem gamsStep_adaDelta (α ε β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ThreeBlockSpace n) :
    gamsStep α ε
      (fun v w ↦ β • v + (1 - β) • vecSq (∇ f w))
      (fun m w v' ↦ β • m + (1 - β) • vecMul (vecSq (∇ f w))
        (vecDiv (vecAddScalar m (ε ^ 2)) (vecAddScalar v' (ε ^ 2))))
      (fun m w ↦ vecMul (∇ f w) (vecSqrtAddSq m ε)) x =
      adaDeltaStep α ε β f x := by
  apply threeBlock_ext
  · simp
  · simp
  · ext i
    simp only [block3_gamsStep, block3_adaDeltaStep, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vecDiv_apply, vecMul_apply, vecSqrtAddSq_apply]
    ring

/-- GAMS recovers `adamAutonomous` under the `(m, v) ↔ (v, m)` block swap `swapBlocks12`. -/
theorem gamsStep_adamAutonomous (α ε β₁ β₂ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ThreeBlockSpace n) :
    swapBlocks12 (gamsStep α ε
      (fun v w ↦ adamNextV β₂ f v w)
      (fun m w _ ↦ adamNextM β₁ f m w)
      (fun m w ↦ adamNextM β₁ f m w) (swapBlocks12 x)) =
      adamAutonomous α ε β₁ β₂ f x := by
  apply threeBlock_ext <;> simp

end GamsAPI

end Papers.arxiv_2102_09804
