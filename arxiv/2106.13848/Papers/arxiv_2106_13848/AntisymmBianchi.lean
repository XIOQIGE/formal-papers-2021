module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.InnerProduct
public import PaperLib.LinearAlgebra.Alternating.DoubleForm.Bianchi

import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Antisymmetrization and the Algebraic Bianchi Identity for Double Forms

Lean 4 formalization (under standard Lean axioms) of the algebraic Bianchi-identity equivalence
framework in Section 4.1 (*The Bianchi Identity for Double Forms*) of Brian Klatt, *A
Generalization of Thorpe's Inequality* (`main.tex`,
`arXiv:2106.13848v1`, lines 241–271), together with the `SymDoubleTwoForm.bianchiSubmodule`
bridge.

Over an arbitrary real vector space `V`, an algebraic `(p, q)`-double form
`T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q` evaluates on `u : Fin p → V` and
`w : Fin q → V` via `DifferentialGeometry.BiForm.pairingDual`. We define `tensorEval`,
`partialAntisymm`, `completeAntisymm`, `bianchiSum`, and `initAntisymm`, establish Lemma
`\ref{BianchiAlt}` (`\eqref{identity}`) and the reverse implication (`\eqref{Bianchi}` implies
`\eqref{alt}`), and connect `(2, 2)`-curvature structures on `Module.Dual ℝ V` to
`SymDoubleTwoForm.bianchiSubmodule ℝ V`.
-/

public section

open scoped TensorProduct
open exteriorPower
open PaperLib

namespace Papers.arxiv_2106_13848

section Evaluation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Evaluation of an algebraic `(p, q)`-double form `T` on `Module.Dual ℝ V` against tuples
`u : Fin p → V` and `w : Fin q → V` via `DifferentialGeometry.BiForm.pairingDual`. -/
noncomputable def tensorEval {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) : ℝ :=
  DifferentialGeometry.BiForm.pairingDual ℝ V V p q T (ιMulti ℝ p u ⊗ₜ[ℝ] ιMulti ℝ q w)

/-- Definitional unfolding of `tensorEval`. -/
theorem tensorEval_def {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) :
    tensorEval T u w =
      DifferentialGeometry.BiForm.pairingDual ℝ V V p q T
        (ιMulti ℝ p u ⊗ₜ[ℝ] ιMulti ℝ q w) := by rfl

/-- Evaluation of a pure tensor `φ ⊗ₜ[ℝ] ψ` via `tensorEval`. -/
@[simp, grind =]
theorem tensorEval_tmul {p q : ℕ} (φ : ⋀[ℝ]^p (Module.Dual ℝ V))
    (ψ : ⋀[ℝ]^q (Module.Dual ℝ V)) (u : Fin p → V) (w : Fin q → V) :
    tensorEval (φ ⊗ₜ[ℝ] ψ : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q) u w =
      exteriorPower.pairingDual ℝ V p φ (ιMulti ℝ p u) *
        exteriorPower.pairingDual ℝ V q ψ (ιMulti ℝ q w) := by
  rw [tensorEval_def, DifferentialGeometry.BiForm.pairingDual_tmul]

/-- Evaluation of a pure wedge tensor `ιMulti ℝ p f ⊗ₜ[ℝ] ιMulti ℝ q g` via determinants. -/
theorem tensorEval_ιMulti_tmul {p q : ℕ} (f : Fin p → Module.Dual ℝ V)
    (g : Fin q → Module.Dual ℝ V) (u : Fin p → V) (w : Fin q → V) :
    tensorEval
        (ιMulti ℝ p f ⊗ₜ[ℝ] ιMulti ℝ q g :
          DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q) u w =
      (Matrix.of fun i j ↦ f j (u i)).det * (Matrix.of fun i j ↦ g j (w i)).det := by
  rw [tensorEval_def]
  exact DifferentialGeometry.BiForm.pairingDual_ιMulti_tmul f g u w

/-- `tensorEval` vanishes on `0`. -/
@[simp]
theorem tensorEval_zero {p q : ℕ} (u : Fin p → V) (w : Fin q → V) :
    tensorEval (0 : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q) u w = 0 := by
  simp [tensorEval_def]

/-- Additivity of `tensorEval`. -/
@[simp]
theorem tensorEval_add {p q : ℕ}
    (T₁ T₂ : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) :
    tensorEval (T₁ + T₂) u w = tensorEval T₁ u w + tensorEval T₂ u w := by
  simp [tensorEval_def]

/-- Negation compatibility of `tensorEval`. -/
@[simp]
theorem tensorEval_neg {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) :
    tensorEval (-T) u w = -tensorEval T u w := by
  rw [← neg_one_smul ℝ T]; simp [tensorEval_def]

/-- Subtraction compatibility of `tensorEval`. -/
@[simp]
theorem tensorEval_sub {p q : ℕ}
    (T₁ T₂ : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) :
    tensorEval (T₁ - T₂) u w = tensorEval T₁ u w - tensorEval T₂ u w := by
  simp [tensorEval_def]

/-- Scalar linearity of `tensorEval`. -/
@[simp]
theorem tensorEval_smul {p q : ℕ} (c : ℝ)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) :
    tensorEval (c • T) u w = c * tensorEval T u w := by
  simp [tensorEval_def, smul_eq_mul]

/-- `tensorEval` commutes with finite sums of double forms. -/
theorem tensorEval_sum {p q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) :
    tensorEval (∑ i ∈ s, f i) u w = ∑ i ∈ s, tensorEval (f i) u w := by
  simp [tensorEval_def]

/-- `tensorEval` after degree transport `BiForm.ofEq` reindexes input tuples by `Fin.cast`. -/
theorem tensorEval_ofEq {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p₁ q₁)
    (u : Fin p₂ → V) (w : Fin q₂ → V) :
    tensorEval (DifferentialGeometry.BiForm.ofEq hp hq T) u w =
      tensorEval T (u ∘ Fin.cast hp) (w ∘ Fin.cast hq) := by
  subst hp hq; simp [tensorEval_def]

/-- Permuting the left tuple argument of `tensorEval` multiplies by the permutation sign. -/
theorem tensorEval_comp_perm_left {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) (π : Equiv.Perm (Fin p)) :
    tensorEval T (u ∘ π) w = (Equiv.Perm.sign π : ℝ) * tensorEval T u w := by
  rw [tensorEval_def, tensorEval_def, (ιMulti ℝ p).map_perm, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]

/-- Permuting the right tuple argument of `tensorEval` multiplies by the permutation sign. -/
theorem tensorEval_comp_perm_right {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) (w : Fin q → V) (ρ : Equiv.Perm (Fin q)) :
    tensorEval T u (w ∘ ρ) = (Equiv.Perm.sign ρ : ℝ) * tensorEval T u w := by
  rw [tensorEval_def, tensorEval_def, (ιMulti ℝ q).map_perm, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, TensorProduct.tmul_smul, map_smul, smul_eq_mul]

/-- `tensorEval` vanishes when two entries of its left tuple coincide. -/
theorem tensorEval_eq_zero_of_eq_left {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    {u : Fin p → V} (w : Fin q → V) {a b : Fin p} (hu : u a = u b) (hab : a ≠ b) :
    tensorEval T u w = 0 := by
  rw [tensorEval_def, (ιMulti ℝ p).map_eq_zero_of_eq u hu hab, TensorProduct.zero_tmul, map_zero]

/-- `tensorEval` vanishes when two entries of its right tuple coincide. -/
theorem tensorEval_eq_zero_of_eq_right {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (u : Fin p → V) {w : Fin q → V} {a b : Fin q} (hw : w a = w b) (hab : a ≠ b) :
    tensorEval T u w = 0 := by
  rw [tensorEval_def, (ιMulti ℝ q).map_eq_zero_of_eq w hw hab, TensorProduct.tmul_zero, map_zero]

/-- Transposing a double form swaps the two tuple arguments of `tensorEval`. -/
theorem tensorEval_transpose {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (w : Fin q → V) (u : Fin p → V) :
    tensorEval (DifferentialGeometry.DoubleForm.transpose ℝ (Module.Dual ℝ V) p q T) w u =
      tensorEval T u w := by
  induction T using TensorProduct.inductionOn with
  | tmul φ ψ =>
    rw [DifferentialGeometry.DoubleForm.transpose_tmul, tensorEval_tmul, tensorEval_tmul,
      mul_comm]
  | add T₁ T₂ h₁ h₂ => rw [LinearEquiv.map_add, tensorEval_add, tensorEval_add, h₁, h₂]

/-- A curvature structure evaluates symmetrically in its two `r`-tuple arguments. -/
theorem tensorEval_symm_of_isCurvatureStructure {r : ℕ}
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) r r} (hT : T.IsCurvatureStructure)
    (u w : Fin r → V) : tensorEval T u w = tensorEval T w u := by
  rw [DifferentialGeometry.DoubleForm.isCurvatureStructure_iff] at hT
  conv_lhs => rw [← hT]
  rw [tensorEval_transpose]

end Evaluation

section Antisymmetrizations

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Normalized antisymmetrization of a `(p, q + 1)`-double form over its first `p + 1` vector
arguments, leaving the remaining `q` arguments fixed. -/
noncomputable def partialAntisymm {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) : ℝ :=
  (((p + 1).factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin (p + 1)),
    (Equiv.Perm.sign σ : ℝ) *
      tensorEval T (fun a : Fin p ↦ i (σ a.castSucc)) (Fin.cons (i (σ (Fin.last p))) j)

/-- Definitional unfolding of `partialAntisymm`. -/
theorem partialAntisymm_def {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    partialAntisymm T i j = (((p + 1).factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin (p + 1)),
      (Equiv.Perm.sign σ : ℝ) *
        tensorEval T (fun a : Fin p ↦ i (σ a.castSucc))
          (Fin.cons (i (σ (Fin.last p))) j) := by rfl

/-- `partialAntisymm` vanishes on `0`. -/
@[simp]
theorem partialAntisymm_zero {p q : ℕ} (i : Fin (p + 1) → V) (j : Fin q → V) :
    partialAntisymm
      (0 : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1)) i j = 0 := by
  simp [partialAntisymm_def]

/-- Additivity of `partialAntisymm`. -/
@[simp]
theorem partialAntisymm_add {p q : ℕ}
    (T₁ T₂ : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    partialAntisymm (T₁ + T₂) i j = partialAntisymm T₁ i j + partialAntisymm T₂ i j := by
  simp only [partialAntisymm_def, tensorEval_add, mul_add, Finset.sum_add_distrib]

/-- Negation compatibility of `partialAntisymm`. -/
@[simp]
theorem partialAntisymm_neg {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    partialAntisymm (-T) i j = -partialAntisymm T i j := by
  simp [partialAntisymm_def]

/-- Scalar linearity of `partialAntisymm`. -/
@[simp]
theorem partialAntisymm_smul {p q : ℕ} (c : ℝ)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    partialAntisymm (c • T) i j = c * partialAntisymm T i j := by
  simp only [partialAntisymm_def, tensorEval_smul]
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]; ring

/-- Normalized complete antisymmetrization of a `(p, q)`-double form over all `p + q` vector
arguments. -/
noncomputable def completeAntisymm {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (v : Fin (p + q) → V) : ℝ :=
  (((p + q).factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin (p + q)),
    (Equiv.Perm.sign σ : ℝ) *
      tensorEval T (fun a : Fin p ↦ v (σ (Fin.castAdd q a)))
        (fun b : Fin q ↦ v (σ (Fin.natAdd p b)))

/-- Definitional unfolding of `completeAntisymm`. -/
theorem completeAntisymm_def {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (v : Fin (p + q) → V) :
    completeAntisymm T v = (((p + q).factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin (p + q)),
      (Equiv.Perm.sign σ : ℝ) *
        tensorEval T (fun a : Fin p ↦ v (σ (Fin.castAdd q a)))
          (fun b : Fin q ↦ v (σ (Fin.natAdd p b))) := by rfl

/-- `completeAntisymm` vanishes on `0`. -/
@[simp]
theorem completeAntisymm_zero {p q : ℕ} (v : Fin (p + q) → V) :
    completeAntisymm (0 : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q) v = 0 := by
  simp [completeAntisymm_def]

/-- Additivity of `completeAntisymm`. -/
@[simp]
theorem completeAntisymm_add {p q : ℕ}
    (T₁ T₂ : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (v : Fin (p + q) → V) :
    completeAntisymm (T₁ + T₂) v = completeAntisymm T₁ v + completeAntisymm T₂ v := by
  simp only [completeAntisymm_def, tensorEval_add, mul_add, Finset.sum_add_distrib]

/-- Negation compatibility of `completeAntisymm`. -/
@[simp]
theorem completeAntisymm_neg {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (v : Fin (p + q) → V) :
    completeAntisymm (-T) v = -completeAntisymm T v := by
  simp [completeAntisymm_def]

/-- Scalar linearity of `completeAntisymm`. -/
@[simp]
theorem completeAntisymm_smul {p q : ℕ} (c : ℝ)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q)
    (v : Fin (p + q) → V) :
    completeAntisymm (c • T) v = c * completeAntisymm T v := by
  simp only [completeAntisymm_def, tensorEval_smul]
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]; ring

/-- `completeAntisymm` after degree transport `BiForm.ofEq` reindexes the vector tuple. -/
theorem completeAntisymm_ofEq {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p₁ q₁) (v : Fin (p₂ + q₂) → V) :
    completeAntisymm (DifferentialGeometry.BiForm.ofEq hp hq T) v =
      completeAntisymm T (v ∘ Fin.cast (congrArg₂ (· + ·) hp hq)) := by
  subst hp hq; simp [completeAntisymm_def]

private lemma completeAntisymm_ιMulti_tmul {p q : ℕ} (f : Fin p → Module.Dual ℝ V)
    (g : Fin q → Module.Dual ℝ V) (v : Fin (p + q) → V) :
    completeAntisymm
        (ιMulti ℝ p f ⊗ₜ[ℝ] ιMulti ℝ q g :
          DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q) v =
      ((p.factorial * q.factorial : ℝ) / ((p + q).factorial : ℝ)) *
        exteriorPower.pairingDual ℝ V (p + q)
          (TensorProduct.lift (exteriorPower.wedge ℝ (Module.Dual ℝ V) p q)
            (ιMulti ℝ p f ⊗ₜ[ℝ] ιMulti ℝ q g))
          (ιMulti ℝ (p + q) v) := by
  rw [completeAntisymm_def, TensorProduct.lift.tmul, wedge_ιMulti, pairingDual_ιMulti_ιMulti]
  simp only [tensorEval_ιMulti_tmul, Matrix.det_apply, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, Matrix.of_apply]
  let extL : Equiv.Perm (Fin p) → Equiv.Perm (Fin (p + q)) :=
    fun π ↦ finSumFinEquiv.permCongr (Equiv.Perm.sumCongr π 1)
  let extR : Equiv.Perm (Fin q) → Equiv.Perm (Fin (p + q)) :=
    fun ρ ↦ finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 ρ)
  let val (σ : Equiv.Perm (Fin (p + q))) : ℝ :=
    (∏ a : Fin p, f a (v (σ (Fin.castAdd q a)))) *
      (∏ b : Fin q, g b (v (σ (Fin.natAdd p b))))
  have hterm (σ : Equiv.Perm (Fin (p + q))) (π : Equiv.Perm (Fin p))
      (ρ : Equiv.Perm (Fin q)) :
      (∏ a : Fin p, f a (v (σ (Fin.castAdd q (π a))))) *
          (∏ b : Fin q, g b (v (σ (Fin.natAdd p (ρ b))))) = val (σ * extL π * extR ρ) := by
    have hL (a : Fin p) : (σ * extL π * extR ρ) (Fin.castAdd q a) = σ (Fin.castAdd q (π a)) := by
      simp [extL, extR, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]
    have hR (b : Fin q) : (σ * extL π * extR ρ) (Fin.natAdd p b) = σ (Fin.natAdd p (ρ b)) := by
      simp [extL, extR, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]
    simp only [val, hL, hR]
  have hcollapseL (ρ : Equiv.Perm (Fin q)) :=
    TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul extL (fun _ ↦ by simp [extL])
      (fun τ ↦ val (τ * extR ρ))
  have hcollapseR :=
    TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul extR (fun _ ↦ by simp [extR]) val
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_fin] at hcollapseL hcollapseR
  have hsum_rew :
      ∑ σ : Equiv.Perm (Fin (p + q)), (Equiv.Perm.sign σ : ℝ) *
          ((∑ π : Equiv.Perm (Fin p), (Equiv.Perm.sign π : ℝ) *
              ∏ a : Fin p, f a (v (σ (Fin.castAdd q (π a))))) *
            ∑ ρ : Equiv.Perm (Fin q), (Equiv.Perm.sign ρ : ℝ) *
              ∏ b : Fin q, g b (v (σ (Fin.natAdd p (ρ b))))) =
        (p.factorial : ℝ) * (q.factorial : ℝ) *
          ∑ σ : Equiv.Perm (Fin (p + q)), (Equiv.Perm.sign σ : ℝ) * val σ := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin (p + q)), ∑ ρ : Equiv.Perm (Fin q), (Equiv.Perm.sign ρ : ℝ) *
            ((Equiv.Perm.sign σ : ℝ) * ∑ π : Equiv.Perm (Fin p),
              (Equiv.Perm.sign π : ℝ) * val (σ * extL π * extR ρ)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ ↦ by rw [← hterm σ π ρ]; ring
      _ = ∑ ρ : Equiv.Perm (Fin q), (Equiv.Perm.sign ρ : ℝ) * ((p.factorial : ℝ) *
            ∑ σ : Equiv.Perm (Fin (p + q)), (Equiv.Perm.sign σ : ℝ) * val (σ * extR ρ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ρ _ ↦ by rw [← Finset.mul_sum, hcollapseL ρ]
      _ = (p.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin (p + q)), (Equiv.Perm.sign σ : ℝ) *
            ∑ ρ : Equiv.Perm (Fin q), (Equiv.Perm.sign ρ : ℝ) * val (σ * extR ρ) := by
        simp_rw [mul_left_comm _ (p.factorial : ℝ), ← Finset.mul_sum]
        congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ by ring
      _ = (p.factorial : ℝ) * (q.factorial : ℝ) *
            ∑ σ : Equiv.Perm (Fin (p + q)), (Equiv.Perm.sign σ : ℝ) * val σ := by
        rw [hcollapseR]; ring
  have hdet (σ : Equiv.Perm (Fin (p + q))) :
      val σ = ∏ k : Fin (p + q), Fin.append f g k (v (σ k)) := by
    dsimp [val]; rw [Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]
  rw [hsum_rew]; simp_rw [hdet]; ring

/-- Complete antisymmetrization factors through `exteriorPower.wedge` on `Module.Dual ℝ V`,
scaled by `p! * q! / (p + q)!`. -/
theorem completeAntisymm_eq_pairingDual_wedge {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q) (v : Fin (p + q) → V) :
    completeAntisymm T v = ((p.factorial * q.factorial : ℝ) / ((p + q).factorial : ℝ)) *
      exteriorPower.pairingDual ℝ V (p + q)
        (TensorProduct.lift (exteriorPower.wedge ℝ (Module.Dual ℝ V) p q) T)
        (ιMulti ℝ (p + q) v) := by
  induction T using TensorProduct.inductionOn with
  | add T₁ T₂ h₁ h₂ =>
    rw [completeAntisymm_add, h₁, h₂, map_add, map_add, LinearMap.add_apply, mul_add]
  | tmul φ ψ =>
    have hφ : φ ∈ Submodule.span ℝ (Set.range (ιMulti ℝ p (M := Module.Dual ℝ V))) := by
      rw [ιMulti_span]; trivial
    have hψ : ψ ∈ Submodule.span ℝ (Set.range (ιMulti ℝ q (M := Module.Dual ℝ V))) := by
      rw [ιMulti_span]; trivial
    induction hφ using Submodule.span_induction with
    | zero => simp
    | add φ₁ φ₂ _ _ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, completeAntisymm_add, h₁, h₂, TensorProduct.lift.tmul,
        map_add, LinearMap.add_apply, mul_add]
    | smul c φ _ h =>
      simp only [← TensorProduct.smul_tmul', completeAntisymm_smul, h, TensorProduct.lift.tmul,
        map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    | mem φ hφ_mem =>
      obtain ⟨f, rfl⟩ := hφ_mem
      induction hψ using Submodule.span_induction with
      | zero => simp
      | add ψ₁ ψ₂ _ _ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, completeAntisymm_add, h₁, h₂,
          TensorProduct.lift.tmul, map_add, LinearMap.add_apply, mul_add]
      | smul c ψ _ h =>
        simp only [TensorProduct.tmul_smul, completeAntisymm_smul, h, TensorProduct.lift.tmul,
          map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      | mem ψ hψ_mem => obtain ⟨g, rfl⟩ := hψ_mem; exact completeAntisymm_ιMulti_tmul f g v

/-- Alternating Bianchi sum of a `(p, q + 1)`-double form `T` on `i : Fin (p + 1) → V` and
`j : Fin q → V`. -/
noncomputable def bianchiSum {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) : ℝ :=
  ∑ l : Fin (p + 1),
    (-1 : ℝ) ^ ((l : ℕ) + 1) * tensorEval T (i ∘ l.succAbove) (Fin.cons (i l) j)

/-- Definitional unfolding of `bianchiSum`. -/
theorem bianchiSum_def {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    bianchiSum T i j = ∑ l : Fin (p + 1),
      (-1 : ℝ) ^ ((l : ℕ) + 1) * tensorEval T (i ∘ l.succAbove) (Fin.cons (i l) j) := by rfl

/-- `bianchiSum` vanishes on `0`. -/
@[simp]
theorem bianchiSum_zero {p q : ℕ} (i : Fin (p + 1) → V) (j : Fin q → V) :
    bianchiSum (0 : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1)) i j = 0 := by
  simp [bianchiSum_def]

/-- Additivity of `bianchiSum`. -/
@[simp]
theorem bianchiSum_add {p q : ℕ}
    (T₁ T₂ : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    bianchiSum (T₁ + T₂) i j = bianchiSum T₁ i j + bianchiSum T₂ i j := by
  simp only [bianchiSum_def, tensorEval_add, mul_add, Finset.sum_add_distrib]

/-- Negation compatibility of `bianchiSum`. -/
@[simp]
theorem bianchiSum_neg {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    bianchiSum (-T) i j = -bianchiSum T i j := by
  simp [bianchiSum_def]

/-- Scalar linearity of `bianchiSum`. -/
@[simp]
theorem bianchiSum_smul {p q : ℕ} (c : ℝ)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    bianchiSum (c • T) i j = c * bianchiSum T i j := by
  simp only [bianchiSum_def, tensorEval_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Normalized antisymmetrization of an `(n, n)`-double form (`1 ≤ n`) over its first `2n - 1`
vector arguments, keeping the last vector argument `v ⟨2n - 1, _⟩` fixed. -/
noncomputable def initAntisymm {n : ℕ} (hn : 1 ≤ n)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) n n)
    (v : Fin (n + n) → V) : ℝ :=
  (((n + n - 1).factorial : ℝ)⁻¹) * ∑ τ : Equiv.Perm (Fin (n + n - 1)),
    (Equiv.Perm.sign τ : ℝ) *
      tensorEval T (fun a : Fin n ↦ v ⟨(τ ⟨a.1, by omega⟩).1, by omega⟩)
        (fun b : Fin n ↦
          if hb : b.1 + 1 < n then v ⟨(τ ⟨n + b.1, by omega⟩).1, by omega⟩
          else v ⟨n + n - 1, by omega⟩)

/-- Definitional unfolding of `initAntisymm`. -/
theorem initAntisymm_def {n : ℕ} (hn : 1 ≤ n)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) n n)
    (v : Fin (n + n) → V) :
    initAntisymm hn T v = (((n + n - 1).factorial : ℝ)⁻¹) * ∑ τ : Equiv.Perm (Fin (n + n - 1)),
      (Equiv.Perm.sign τ : ℝ) *
        tensorEval T (fun a : Fin n ↦ v ⟨(τ ⟨a.1, by omega⟩).1, by omega⟩)
          (fun b : Fin n ↦
            if hb : b.1 + 1 < n then v ⟨(τ ⟨n + b.1, by omega⟩).1, by omega⟩
            else v ⟨n + n - 1, by omega⟩) := by rfl

/-- Evaluation of `initAntisymm` on `Fin.snoc u x` separates the permuted prefix `u` from the
fixed last vector `x`. -/
theorem initAntisymm_snoc {n : ℕ} (hn : 1 ≤ n)
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) n n)
    (u : Fin (n + n - 1) → V) (x : V) :
    initAntisymm hn T (fun k ↦ Fin.snoc (α := fun _ ↦ V) u x (Fin.cast (by omega) k)) =
      (((n + n - 1).factorial : ℝ)⁻¹) * ∑ τ : Equiv.Perm (Fin (n + n - 1)),
        (Equiv.Perm.sign τ : ℝ) *
          tensorEval T (fun a : Fin n ↦ u (τ ⟨a.1, by omega⟩))
            (fun b : Fin n ↦
              if hb : b.1 + 1 < n then u (τ ⟨n + b.1, by omega⟩) else x) := by
  rw [initAntisymm_def]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ ↦ congrArg _ (congrArg₂ (tensorEval T) ?_ ?_))
  · ext a; simp [Fin.snoc, (τ ⟨a.1, by omega⟩).2]
  · ext b
    by_cases hb : b.1 + 1 < n
    · simp [hb, Fin.snoc, (τ ⟨n + b.1, by omega⟩).2]
    · simp [hb, Fin.snoc]

end Antisymmetrizations

section BianchiEquivalence

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For any `(p, q + 1)`-double form `T`, the partial antisymmetrization `partialAntisymm T i j`
equals `((-1) ^ (p + 1) / (p + 1)) * bianchiSum T i j`. -/
theorem partialAntisymm_eq_bianchiSum {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    partialAntisymm T i j = ((-1 : ℝ) ^ (p + 1) / (p + 1 : ℝ)) * bianchiSum T i j := by
  cases p with
  | zero =>
    rw [partialAntisymm_def, bianchiSum_def, Fin.sum_univ_one]
    have h1 : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ ↦ Subsingleton.elim _ _
    rw [Fintype.sum_eq_single 1 fun σ hσ ↦ (hσ (h1 σ)).elim]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, Equiv.Perm.sign_one, Units.val_one,
      Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq, Fin.last_zero, pow_one, Fin.val_zero,
      zero_add]
    rw [show (fun a : Fin 0 ↦ i a.castSucc) = i ∘ (0 : Fin 1).succAbove from
      Subsingleton.elim _ _]
    ring
  | succ n =>
    rw [partialAntisymm_def, bianchiSum_def]
    let e : Fin (n + 2) × Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 2)) :=
      Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight (finRotate (n + 2)))
    have he_last (l : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
        e (l, τ) (Fin.last (n + 1)) = l := by simp [e]
    have he_castSucc (l : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1)) :
        e (l, τ) a.castSucc = l.succAbove (τ a) := by
      have hrot : finRotate (n + 2) a.castSucc = a.succ := by
        rw [Fin.ext_iff, coe_finRotate_of_ne_last (Fin.castSucc_lt_last a).ne,
          Fin.val_castSucc, Fin.val_succ]
      simp [e, hrot]
    have he_sign (l : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
        (Equiv.Perm.sign (e (l, τ)) : ℝ) =
          (-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ ((l : ℕ) + 1) * (Equiv.Perm.sign τ : ℝ) := by
      have hsign : Equiv.Perm.sign (e (l, τ)) =
          ((-1 : ℤˣ) ^ (l : ℕ) * Equiv.Perm.sign τ) * (-1 : ℤˣ) ^ (n + 1) := by
        simp [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_decomposeFin'Symm, sign_finRotate]
      have hcast := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) hsign
      push_cast at hcast
      have hpow : (-1 : ℝ) ^ (l : ℕ) * (-1 : ℝ) ^ (n + 1) =
          (-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ ((l : ℕ) + 1) := by
        rw [← pow_add, ← pow_add, show n + 2 + ((l : ℕ) + 1) = (l : ℕ) + (n + 1) + 2 by omega]
        rw [pow_add (-1 : ℝ) ((l : ℕ) + (n + 1)) 2]
        simp
      rw [hcast, mul_right_comm, hpow]
    have hinner (l : Fin (n + 2)) :
        ∑ τ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign (e (l, τ)) : ℝ) *
            tensorEval T (fun a : Fin (n + 1) ↦ i (e (l, τ) a.castSucc))
              (Fin.cons (i (e (l, τ) (Fin.last (n + 1)))) j) =
          ((n + 1).factorial : ℝ) * ((-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ ((l : ℕ) + 1) *
            tensorEval T (i ∘ l.succAbove) (Fin.cons (i l) j)) := by
      have hterm (τ : Equiv.Perm (Fin (n + 1))) :
          (Equiv.Perm.sign (e (l, τ)) : ℝ) *
              tensorEval T (fun a : Fin (n + 1) ↦ i (e (l, τ) a.castSucc))
                (Fin.cons (i (e (l, τ) (Fin.last (n + 1)))) j) =
            (-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ ((l : ℕ) + 1) *
              tensorEval T (i ∘ l.succAbove) (Fin.cons (i l) j) := by
        have hfun : (fun a : Fin (n + 1) ↦ i (e (l, τ) a.castSucc)) = (i ∘ l.succAbove) ∘ τ :=
          funext fun a ↦ by simp [he_castSucc]
        rw [he_last, hfun, tensorEval_comp_perm_left, he_sign]
        have hsq : (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ) = 1 := by norm_cast; simp
        linear_combination (tensorEval T (i ∘ l.succAbove) (Fin.cons (i l) j) *
          (-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ ((l : ℕ) + 1)) * hsq
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    rw [← Fintype.sum_equiv e _ (fun σ ↦ (Equiv.Perm.sign σ : ℝ) *
      tensorEval T (fun a : Fin (n + 1) ↦ i (σ a.castSucc))
        (Fin.cons (i (σ (Fin.last (n + 1)))) j)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [hinner, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
    have hfac : (((n + 1).factorial : ℝ)) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast; field_simp [hfac]

/-- Pointwise equivalence between vanishing of `partialAntisymm T i j` and vanishing of
`bianchiSum T i j`. -/
theorem partialAntisymm_eq_zero_iff_bianchiSum_eq_zero {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (i : Fin (p + 1) → V) (j : Fin q → V) :
    partialAntisymm T i j = 0 ↔ bianchiSum T i j = 0 := by
  rw [partialAntisymm_eq_bianchiSum]
  have hne : ((-1 : ℝ) ^ (p + 1) / (p + 1 : ℝ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  exact mul_eq_zero_iff_left hne

/-- The Bianchi identity holds for all `(i, j)` iff partial antisymmetrization vanishes for all
`(i, j)`. -/
theorem bianchiSum_eq_zero_iff_partialAntisymm_eq_zero {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1)) :
    (∀ i j, bianchiSum T i j = 0) ↔ (∀ i j, partialAntisymm T i j = 0) :=
  ⟨fun h i j ↦ (partialAntisymm_eq_zero_iff_bianchiSum_eq_zero T i j).mpr (h i j),
    fun h i j ↦ (partialAntisymm_eq_zero_iff_bianchiSum_eq_zero T i j).mp (h i j)⟩

/-- Complete antisymmetrization of a `(p, q + 1)`-double form factors as an average of its partial
antisymmetrization over the first `p + 1` indices. -/
theorem completeAntisymm_eq_average_partialAntisymm {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (v : Fin (p + (q + 1)) → V) :
    completeAntisymm T v =
      (((p + (q + 1)).factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin (p + (q + 1))),
        (Equiv.Perm.sign σ : ℝ) *
          partialAntisymm T (fun k : Fin (p + 1) ↦ v (σ ⟨k.1, by omega⟩))
            (fun m : Fin q ↦ v (σ ⟨p + 1 + m.1, by omega⟩)) := by
  let e : Fin (p + 1) ⊕ Fin q ≃ Fin (p + (q + 1)) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let ext : Equiv.Perm (Fin (p + 1)) → Equiv.Perm (Fin (p + (q + 1))) :=
    fun τ ↦ e.permCongr (Equiv.Perm.sumCongr τ 1)
  let val (σ : Equiv.Perm (Fin (p + (q + 1)))) : ℝ :=
    tensorEval T (fun a : Fin p ↦ v (σ (Fin.castAdd (q + 1) a)))
      (fun b : Fin (q + 1) ↦ v (σ (Fin.natAdd p b)))
  have hstep (σ : Equiv.Perm (Fin (p + (q + 1)))) (τ : Equiv.Perm (Fin (p + 1))) :
      val (σ * ext τ) =
        tensorEval T (fun a : Fin p ↦ v (σ ⟨(τ a.castSucc).1, by omega⟩))
          (Fin.cons (v (σ ⟨(τ (Fin.last p)).1, by omega⟩))
            (fun m : Fin q ↦ v (σ ⟨p + 1 + m.1, by omega⟩))) := by
    have h1 : (fun a : Fin p ↦ v ((σ * ext τ) (Fin.castAdd (q + 1) a))) =
        fun a : Fin p ↦ v (σ ⟨(τ a.castSucc).1, by omega⟩) := by
      ext a
      have hex : ext τ (Fin.castAdd (q + 1) a) = ⟨(τ a.castSucc).1, by omega⟩ := by
        rw [show Fin.castAdd (q + 1) a = e (Sum.inl a.castSucc) from Fin.ext (by simp [e])]
        exact Fin.ext (by simp [ext, e])
      rw [Equiv.Perm.mul_apply, hex]
    have h2 : (fun b : Fin (q + 1) ↦ v ((σ * ext τ) (Fin.natAdd p b))) =
        Fin.cons (v (σ ⟨(τ (Fin.last p)).1, by omega⟩))
          (fun m : Fin q ↦ v (σ ⟨p + 1 + m.1, by omega⟩)) := by
      ext b
      cases b using Fin.cases with
      | zero =>
        rw [Equiv.Perm.mul_apply,
          show ext τ (Fin.natAdd p 0) = ⟨(τ (Fin.last p)).1, by omega⟩ from by
            rw [show Fin.natAdd p (0 : Fin (q + 1)) = e (Sum.inl (Fin.last p)) from
              Fin.ext (by simp [e])]
            exact Fin.ext (by simp [ext, e]), Fin.cons_zero]
      | succ m =>
        rw [Equiv.Perm.mul_apply,
          show ext τ (Fin.natAdd p m.succ) = ⟨p + 1 + m.1, by omega⟩ from by
            rw [show Fin.natAdd p m.succ = e (Sum.inr m) from Fin.ext (by simp [e]; omega)]
            exact Fin.ext (by simp [ext, e]), Fin.cons_succ]
    simp only [val, h1, h2]
  have hcollapse := TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul ext
    (fun _ ↦ by simp [ext]) val
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_fin] at hcollapse
  have hsum_partial :
      ∑ σ : Equiv.Perm (Fin (p + (q + 1))), (Equiv.Perm.sign σ : ℝ) *
          partialAntisymm T (fun k : Fin (p + 1) ↦ v (σ ⟨k.1, by omega⟩))
            (fun m : Fin q ↦ v (σ ⟨p + 1 + m.1, by omega⟩)) =
        ∑ σ : Equiv.Perm (Fin (p + (q + 1))), (Equiv.Perm.sign σ : ℝ) * val σ := by
    have hfac : ((p + 1).factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hfac
    rw [Finset.mul_sum, ← hcollapse]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [partialAntisymm_def]; simp_rw [← hstep σ]; field_simp [hfac]
  rw [completeAntisymm_def, hsum_partial]

/-- Vanishing of partial antisymmetrization implies vanishing of complete antisymmetrization. -/
theorem completeAntisymm_eq_zero_of_partialAntisymm_eq_zero {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (h : ∀ i j, partialAntisymm T i j = 0) (v : Fin (p + (q + 1)) → V) :
    completeAntisymm T v = 0 := by
  rw [completeAntisymm_eq_average_partialAntisymm]; simp [h]

/-- Vanishing of the Bianchi sum implies vanishing of complete antisymmetrization. -/
theorem completeAntisymm_eq_zero_of_bianchiSum_eq_zero {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p (q + 1))
    (h : ∀ i j, bianchiSum T i j = 0) (v : Fin (p + (q + 1)) → V) :
    completeAntisymm T v = 0 :=
  completeAntisymm_eq_zero_of_partialAntisymm_eq_zero T
    ((bianchiSum_eq_zero_iff_partialAntisymm_eq_zero T).mp h) v

end BianchiEquivalence

section SymDoubleTwoFormBridge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def doubleFormOfTensorEval {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) p q) :
    DoubleForm ℝ V p q :=
  let φ : ⋀[ℝ]^p V →ₗ[ℝ] (V [⋀^Fin q]→ₗ[ℝ] ℝ) :=
    { toFun := fun x ↦
        ((DifferentialGeometry.BiForm.pairingDual ℝ V V p q T).comp
          (TensorProduct.mk ℝ (⋀[ℝ]^p V) (⋀[ℝ]^q V) x)).compAlternatingMap (ιMulti ℝ q)
      map_add' := fun x₁ x₂ ↦ by ext w; simp
      map_smul' := fun c x ↦ by ext w; simp [smul_eq_mul] }
  φ.compAlternatingMap (ιMulti ℝ p)

/-- Symmetric double `2`-form on `V` induced by a `(2, 2)`-curvature structure `T` on
`Module.Dual ℝ V` via `tensorEval`. -/
noncomputable def symDoubleTwoFormOfCurvature
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure) : SymDoubleTwoForm ℝ V :=
  ⟨doubleFormOfTensorEval T, by
    rw [mem_symDoubleTwoForm_iff]
    exact fun u v ↦ tensorEval_symm_of_isCurvatureStructure hT u v⟩

/-- Definitional pointwise characterization of `symDoubleTwoFormOfCurvature`. -/
theorem symDoubleTwoFormOfCurvature_def
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure) (u v : Fin 2 → V) :
    (symDoubleTwoFormOfCurvature hT).1 u v = tensorEval T u v := by rfl

/-- Pointwise evaluation of `symDoubleTwoFormOfCurvature` agrees with `tensorEval`. -/
@[simp, grind =]
theorem symDoubleTwoFormOfCurvature_apply
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure) (u v : Fin 2 → V) :
    (symDoubleTwoFormOfCurvature hT).1 u v = tensorEval T u v :=
  symDoubleTwoFormOfCurvature_def hT u v

/-- Four-vector evaluation of `symDoubleTwoFormOfCurvature` agrees with `tensorEval`. -/
@[simp]
theorem eval4_symDoubleTwoFormOfCurvature
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure) (x y z w : V) :
    SymDoubleTwoForm.eval4 (symDoubleTwoFormOfCurvature hT) x y z w =
      tensorEval T ![x, y] ![z, w] := by
  rw [SymDoubleTwoForm.eval4_def, symDoubleTwoFormOfCurvature_apply]

private lemma bianchiSum_two_two_apply
    (T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2) (x y z w : V) :
    bianchiSum (DifferentialGeometry.BiForm.ofEq rfl (show 2 = 1 + 1 from rfl) T)
        ![x, y, z] ![w] =
      -(tensorEval T ![y, z] ![x, w] - tensorEval T ![x, z] ![y, w] +
          tensorEval T ![x, y] ![z, w]) := by
  rw [bianchiSum_def, Fin.sum_univ_three]
  have hs0 : ![x, y, z] ∘ (0 : Fin 3).succAbove = ![y, z] := by ext k; fin_cases k <;> rfl
  have hs1 : ![x, y, z] ∘ (1 : Fin 3).succAbove = ![x, z] := by ext k; fin_cases k <;> rfl
  have hs2 : ![x, y, z] ∘ (2 : Fin 3).succAbove = ![x, y] := by ext k; fin_cases k <;> rfl
  have hc0 : Fin.cons (![x, y, z] 0) ![w] = ![x, w] := by ext k; fin_cases k <;> rfl
  have hc1 : Fin.cons (![x, y, z] 1) ![w] = ![y, w] := by ext k; fin_cases k <;> rfl
  have hc2 : Fin.cons (![x, y, z] 2) ![w] = ![z, w] := by ext k; fin_cases k <;> rfl
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ, hs0, hs1, hs2,
    hc0, hc1, hc2, tensorEval_ofEq]
  change (-1 : ℝ) ^ 1 * tensorEval T ![y, z] ![x, w] +
      (-1 : ℝ) ^ 2 * tensorEval T ![x, z] ![y, w] +
      (-1 : ℝ) ^ 3 * tensorEval T ![x, y] ![z, w] = _
  norm_num; ring

private lemma eval4_bianchi_sum_eq_neg_bianchiSum
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure) (x y z w : V) :
    SymDoubleTwoForm.eval4 (symDoubleTwoFormOfCurvature hT) x y z w +
        SymDoubleTwoForm.eval4 (symDoubleTwoFormOfCurvature hT) x z w y +
        SymDoubleTwoForm.eval4 (symDoubleTwoFormOfCurvature hT) x w y z =
      -bianchiSum (DifferentialGeometry.BiForm.ofEq rfl (show 2 = 1 + 1 from rfl) T)
        ![x, y, z] ![w] := by
  rw [eval4_symDoubleTwoFormOfCurvature, eval4_symDoubleTwoFormOfCurvature,
    eval4_symDoubleTwoFormOfCurvature, bianchiSum_two_two_apply]
  have h1 : tensorEval T ![x, z] ![w, y] = -tensorEval T ![x, z] ![y, w] := by
    have hs : ![w, y] = ![y, w] ∘ Equiv.swap (0 : Fin 2) 1 := by ext k; fin_cases k <;> rfl
    rw [hs, tensorEval_comp_perm_right]; simp
  rw [h1, tensorEval_symm_of_isCurvatureStructure hT ![x, w] ![y, z]]
  ring

/-- A `(2, 2)`-curvature structure `T` induces an element of `SymDoubleTwoForm.bianchiSubmodule`
iff its Bianchi alternating sum `bianchiSum` vanishes identically. -/
theorem mem_bianchiSubmodule_iff_bianchiSum_eq_zero
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure) :
    symDoubleTwoFormOfCurvature hT ∈ SymDoubleTwoForm.bianchiSubmodule ℝ V ↔
      ∀ (i : Fin 3 → V) (j : Fin 1 → V),
        bianchiSum
          (DifferentialGeometry.BiForm.ofEq rfl (show 2 = 1 + 1 from rfl) T) i j = 0 := by
  rw [SymDoubleTwoForm.mem_bianchiSubmodule_iff_four]
  refine ⟨fun h i j ↦ ?_, fun h x y z w ↦ ?_⟩
  · have hi : i = ![i 0, i 1, i 2] := by ext k; fin_cases k <;> rfl
    have hj : j = ![j 0] := by ext k; fin_cases k; rfl
    have h4 := h (i 0) (i 1) (i 2) (j 0)
    rw [eval4_bianchi_sum_eq_neg_bianchiSum hT] at h4
    rw [hi, hj]; linarith
  · rw [eval4_bianchi_sum_eq_neg_bianchiSum hT, h ![x, y, z] ![w], neg_zero]

/-- If the induced symmetric double `2`-form of a `(2, 2)`-curvature structure `T` lies in
`SymDoubleTwoForm.bianchiSubmodule`, then its complete antisymmetrization vanishes. -/
theorem mem_bianchiSubmodule_implies_completeAntisymm_eq_zero
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure)
    (h : symDoubleTwoFormOfCurvature hT ∈ SymDoubleTwoForm.bianchiSubmodule ℝ V) :
    ∀ v : Fin (2 + 2) → V, completeAntisymm T v = 0 := by
  intro v
  have hb := (mem_bianchiSubmodule_iff_bianchiSum_eq_zero hT).mp h
  have hzero := completeAntisymm_eq_zero_of_bianchiSum_eq_zero
    (DifferentialGeometry.BiForm.ofEq rfl (show 2 = 1 + 1 from rfl) T) hb v
  rwa [completeAntisymm_ofEq] at hzero

end SymDoubleTwoFormBridge

end Papers.arxiv_2106_13848
