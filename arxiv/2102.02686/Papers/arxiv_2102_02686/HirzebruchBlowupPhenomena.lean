module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.HirzebruchBlowupWalls

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Wall-Crossing Phenomena and Counterexamples on `Bl₁(𝔽₁)`

This module formalizes under standard Lean axioms Sections 7.1.5–7.1.7 (`main.tex` lines
2363–2469) of Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`),
completing the analysis of the blow-up `Bl₁(𝔽₁)` of the Hirzebruch surface `𝔽₁` at a torus-fixed
point:

- **§7.1.5 (`\label{A wall can be of type one and type two}`)**:
  `W_{0,03} = Z_{01,02}` (`-a₂ + 2a₃ - 2a₄ = 0`) is simultaneously a type-one wall and a type-two
  wall (`isTypeOneWall_and_isTypeTwoWall_bl1F1W0_03`), splitting/merging `L_{03}, L_{04}, L_{034},
  L_{34}` while reversing the norm ordering between `L_{01}` and `L_{02}` (`bl1F1_W0_03_behavior`,
  `bl1F1_W0_03_sample_variations`), together with an explicit witness of the printed typo
  `-a₂ + 2a₃ - a₄ = 0` at `D⁰ = 450 D₂ + 775 D₃ + 550 D₄`
  (`bl1F1_printed_Z01_02_linear_factor_false_at_D0`).
- **§7.1.6 (`\label{Wall and semi-chamber decomposition is finer than SIT-equivalence classes}`
  and Claim 7.1 `\label{claim}`)**:
  distinct semi-chambers separated by `Z_{3,24}` (`(30, 92, 70)` vs `(30, 99, 70)`) and by the
  Region-1 component of `Z_{1,4}` (`(430, 960, 570)` vs `(430, 955, 570)`) induce equivalent
  Hesselink stratifications (`bl1F1_Z3_24_redundant`, `bl1F1_Z1_4_redundant`), whereas **Claim 7.1**
  (`bl1F1_claim_7_1`) proves impossibility in Region 2 and between Region 1 and Region 2.
- **§7.1.7 (`\label{Counter example to primitive relations}`)**:
  for the primitive collection `C = {ρ₀, ρ₃}`, the primitive relation is `(1, -1, 0, 1, 0)`
  (`primitiveRelation_bl1F1C03`), while the unique stratum-closure vector `λ_C` of Corollary 5.32
  equals `-Proj_{W_2} χ_D^*` (`rAmplePrimCollectionWorstCochar_bl1F1C03`), depends on `D` even up
  to scaling (`bl1F1C03_worstCochar_depends_on_divisor`), and never has `-λ_C` proportional to the
  primitive relation (`bl1F1C03_not_smul_primitiveRelation`).
-/

@[expose] public section

open AlgebraicGeometry Set Topology TauCeti TauCeti.Toric
open scoped Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Quadratic Form Helper and Mixed Type-One / Type-Two Wall `W_{0,03} = Z_{01,02}` (§7.1.5)
-/

section MixedWall

private lemma ite_pos_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_neg_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma bl1F1_neg_orthProj_eq_projVec' {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5)
    (a₂ a₃ a₄ : ℝ) :
    -orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄)) =
      bl1F1ProjVec Z a₂ a₃ a₄ :=
  bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ) a₂ a₃ a₄

private lemma bl1F1_mem_unstable_image {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5) :
    Z.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan :=
  (bl1F1_mem_unstableStateFinset_image_iff Z).mpr (mem_bl1F1UnstableList5_iff.mpr hZ)

private lemma bl1F1_mem_unstable_pair {a b : Fin 5}
    (h : ({a, b} : Finset (Fin 5)) ∈ f1UnstableList5) :
    ({bl1F1Ray a, bl1F1Ray b} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan := by
  simpa only [Finset.image_insert, Finset.image_singleton] using bl1F1_mem_unstable_image h

private def f1QuadCoeff (Z : Finset (Fin 5)) : Fin 6 → ℤ
  | 0 => ∑ k : Fin 5, (f1C60Z Z k 0) ^ 2
  | 1 => ∑ k : Fin 5, (f1C60Z Z k 1) ^ 2
  | 2 => ∑ k : Fin 5, (f1C60Z Z k 2) ^ 2
  | 3 => ∑ k : Fin 5, 2 * f1C60Z Z k 0 * f1C60Z Z k 1
  | 4 => ∑ k : Fin 5, 2 * f1C60Z Z k 0 * f1C60Z Z k 2
  | 5 => ∑ k : Fin 5, 2 * f1C60Z Z k 1 * f1C60Z Z k 2

private lemma norm_sq_bl1F1ProjVec_real {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5)
    (a₂ a₃ a₄ : ℝ) :
    3600 * ‖bl1F1ProjVec Z a₂ a₃ a₄‖ ^ 2 =
      (f1QuadCoeff Z 0 : ℝ) * a₂ ^ 2 + (f1QuadCoeff Z 1 : ℝ) * a₃ ^ 2 +
      (f1QuadCoeff Z 2 : ℝ) * a₄ ^ 2 + (f1QuadCoeff Z 3 : ℝ) * (a₂ * a₃) +
      (f1QuadCoeff Z 4 : ℝ) * (a₂ * a₄) + (f1QuadCoeff Z 5 : ℝ) * (a₃ * a₄) := by
  rw [oneParamEuclidean_norm_sq_eq_sum, bl1F1_sum_ray, Fin.sum_univ_five]
  simp only [bl1F1ProjVec_coord hZ, f1QuadCoeff, Fin.sum_univ_five]
  push_cast
  ring

private lemma bl1F1_wallQuadraticForm_of_mem {Z₁ Z₂ : Finset (Fin 5)}
    (hZ₁ : Z₁ ∈ f1UnstableList5) (hZ₂ : Z₂ ∈ f1UnstableList5) (a₂ a₃ a₄ : ℝ) :
    3600 * wallQuadraticForm bl1F1Fan (Z₁.image bl1F1Ray) (Z₂.image bl1F1Ray)
        (bl1F1Divisor a₂ a₃ a₄) =
      ((f1QuadCoeff Z₁ 0 - f1QuadCoeff Z₂ 0 : ℤ) : ℝ) * a₂ ^ 2 +
      ((f1QuadCoeff Z₁ 1 - f1QuadCoeff Z₂ 1 : ℤ) : ℝ) * a₃ ^ 2 +
      ((f1QuadCoeff Z₁ 2 - f1QuadCoeff Z₂ 2 : ℤ) : ℝ) * a₄ ^ 2 +
      ((f1QuadCoeff Z₁ 3 - f1QuadCoeff Z₂ 3 : ℤ) : ℝ) * (a₂ * a₃) +
      ((f1QuadCoeff Z₁ 4 - f1QuadCoeff Z₂ 4 : ℤ) : ℝ) * (a₂ * a₄) +
      ((f1QuadCoeff Z₁ 5 - f1QuadCoeff Z₂ 5 : ℤ) : ℝ) * (a₃ * a₄) := by
  rw [wallQuadraticForm_apply,
    ← norm_neg (orthProj (toricStateSubspace bl1F1Fan (Z₁.image bl1F1Ray)) _),
    ← norm_neg (orthProj (toricStateSubspace bl1F1Fan (Z₂.image bl1F1Ray)) _),
    bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ₁),
    bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ₂)]
  have h1 := norm_sq_bl1F1ProjVec_real hZ₁ a₂ a₃ a₄
  have h2 := norm_sq_bl1F1ProjVec_real hZ₂ a₂ a₃ a₄
  push_cast
  linear_combination h1 - h2

private def pVec3 (x₀ x₁ x₂ : ℤ) : Fin 3 → ℤ
  | 0 => x₀ | 1 => x₁ | 2 => x₂

private def pMat5 (r₀ r₁ r₂ r₃ r₄ : Fin 3 → ℤ) : Fin 5 → Fin 3 → ℤ
  | 0 => r₀ | 1 => r₁ | 2 => r₂ | 3 => r₃ | 4 => r₄

private def pC60 : Bool → Bool → Bool → Bool → Bool → Fin 5 → Fin 3 → ℤ
  | false, false, false, false, false => pMat5 (pVec3 (-15) (-20) (-5)) (pVec3 (-15) 0 15)
      (pVec3 (-45) 0 (-15)) (pVec3 0 (-40) 20) (pVec3 (-15) 20 (-25))
  | true, false, false, false, false => pMat5 (pVec3 0 0 0) (pVec3 (-24) (-12) 12)
      (pVec3 (-36) 12 (-12)) (pVec3 12 (-24) 24) (pVec3 (-12) 24 (-24))
  | false, true, false, false, false => pMat5 (pVec3 (-20) (-20) 0) (pVec3 0 0 0)
      (pVec3 (-40) 0 (-20)) (pVec3 0 (-40) 20) (pVec3 (-20) 20 (-20))
  | false, false, true, false, false => pMat5 (pVec3 0 (-20) 0) (pVec3 0 0 20)
      (pVec3 0 0 0) (pVec3 0 (-40) 20) (pVec3 0 20 (-20))
  | false, false, false, true, false => pMat5 (pVec3 (-15) 0 (-15)) (pVec3 (-15) 0 15)
      (pVec3 (-45) 0 (-15)) (pVec3 0 0 0) (pVec3 (-15) 0 (-15))
  | false, false, false, false, true => pMat5 (pVec3 (-12) (-24) 0) (pVec3 (-24) 12 0)
      (pVec3 (-36) (-12) 0) (pVec3 (-12) (-24) 0) (pVec3 0 0 0)
  | false, true, false, false, true => pMat5 (pVec3 (-20) (-20) 0) (pVec3 0 0 0)
      (pVec3 (-20) (-20) 0) (pVec3 (-20) (-20) 0) (pVec3 0 0 0)
  | true, true, false, false, false => pMat5 (pVec3 0 0 0) (pVec3 0 0 0)
      (pVec3 (-20) 20 (-20)) (pVec3 20 (-20) 20) (pVec3 (-20) 20 (-20))
  | false, true, true, false, false => pMat5 (pVec3 0 (-20) 10) (pVec3 0 0 0)
      (pVec3 0 0 0) (pVec3 0 (-40) 20) (pVec3 0 20 (-10))
  | false, true, false, true, false => pMat5 (pVec3 (-20) 0 (-10)) (pVec3 0 0 0)
      (pVec3 (-40) 0 (-20)) (pVec3 0 0 0) (pVec3 (-20) 0 (-10))
  | false, false, true, true, false => pMat5 (pVec3 0 0 (-10)) (pVec3 0 0 20)
      (pVec3 0 0 0) (pVec3 0 0 0) (pVec3 0 0 (-10))
  | true, false, false, true, false => pMat5 (pVec3 0 0 0) (pVec3 (-30) 0 0)
      (pVec3 (-30) 0 0) (pVec3 0 0 0) (pVec3 0 0 0)
  | true, false, false, false, true => pMat5 (pVec3 0 0 0) (pVec3 (-30) 0 0)
      (pVec3 (-30) 0 0) (pVec3 0 0 0) (pVec3 0 0 0)
  | false, false, false, true, true => pMat5 (pVec3 0 0 0) (pVec3 (-30) 0 0)
      (pVec3 (-30) 0 0) (pVec3 0 0 0) (pVec3 0 0 0)
  | true, false, false, true, true => pMat5 (pVec3 0 0 0) (pVec3 (-30) 0 0)
      (pVec3 (-30) 0 0) (pVec3 0 0 0) (pVec3 0 0 0)
  | false, false, true, false, true => pMat5 (pVec3 0 (-20) 0) (pVec3 0 20 0)
      (pVec3 0 0 0) (pVec3 0 (-20) 0) (pVec3 0 0 0)
  | true, false, true, false, false => pMat5 (pVec3 0 0 0) (pVec3 0 (-20) 20)
      (pVec3 0 0 0) (pVec3 0 (-20) 20) (pVec3 0 20 (-20))
  | _, _, _, _, _ => fun _ _ ↦ 0

private def pC60Z (Z : Finset (Fin 5)) (k : Fin 5) (j : Fin 3) : ℤ :=
  pC60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) k j

private lemma f1C60Z_eq_pC60Z (Z : Finset (Fin 5)) (k : Fin 5) (j : Fin 3) :
    f1C60Z Z k j = pC60Z Z k j := by
  revert Z k j; decide

private lemma bl1F1ProjVec_coord_p {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5)
    (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
      (pC60Z Z k 0 : ℝ) / 60 * a₂ + (pC60Z Z k 1 : ℝ) / 60 * a₃ +
        (pC60Z Z k 2 : ℝ) / 60 * a₄ := by
  rw [bl1F1ProjVec_coord hZ, f1C60Z_eq_pC60Z, f1C60Z_eq_pC60Z, f1C60Z_eq_pC60Z]

private def pUnstableList5 : Finset (Finset (Fin 5)) :=
  {∅, {1}, {2}, {1, 2}, {4}, {1, 4}, {2, 4}, {1, 2, 4}, {3}, {1, 3}, {2, 3}, {1, 2, 3},
    {0}, {0, 3}, {0, 4}, {3, 4}, {0, 3, 4}, {0, 2}, {0, 2, 4}, {0, 1}, {0, 1, 3}}

private lemma mem_pUnstableList5_of_mem {Z : Finset (Fin 5)} (h : Z ∈ f1UnstableList5) :
    Z ∈ pUnstableList5 :=
  (by decide : ∀ A, A ∈ f1UnstableList5 → A ∈ pUnstableList5) Z h

private lemma bl1F1_not_subspace_le {Z₁ Z₂ : Finset (Fin 5)} (hZ₁ : Z₁ ∈ f1UnstableList5)
    (k : Fin 5) (hk : k ∈ Z₂) (hne : f1Eval60 Z₁ 3 2 1 k ≠ 0) :
    ¬ toricStateSubspace bl1F1Fan (Z₁.image bl1F1Ray) ≤
        toricStateSubspace bl1F1Fan (Z₂.image bl1F1Ray) := by
  intro hle
  have hv : bl1F1ProjVec Z₁ (3 : ℤ) (2 : ℤ) (1 : ℤ) ∈
      toricStateSubspace bl1F1Fan (Z₁.image bl1F1Ray) := by
    rw [← bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ₁)]
    exact Submodule.neg_mem _ (orthProj_mem _ _)
  have h0 := mem_toricStateSubspace_iff.mp (hle hv) (bl1F1Ray k) (Finset.mem_image_of_mem _ hk)
  rw [bl1F1ProjVec_coord_int hZ₁ 3 2 1 k] at h0
  exact hne (Int.cast_injective (α := ℝ) (by rw [Int.cast_zero]; linarith))

/-- The type-one wall `W_{0,03} = {D ∈ Amp | Proj_{W_0} χ_D^* = Proj_{W_{03}} χ_D^*}` (§7.1.5). -/
noncomputable def bl1F1W0_03 : Set (PicardReal bl1F1Fan) :=
  toricProjEqualLocus bl1F1Fan (({0} : Finset (Fin 5)).image bl1F1Ray)
    (({0, 3} : Finset (Fin 5)).image bl1F1Ray)

/-- Positive open half-cone `W^+_{0,03}` (`-1/5*a₂ + 2/5*a₃ - 2/5*a₄ > 0`, `main.tex` line 2367).
-/
def bl1F1W0_03_pos : Set (PicardReal bl1F1Fan) :=
  {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
    a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ 0 < -1 / 5 * a₂ + 2 / 5 * a₃ - 2 / 5 * a₄}

/-- Negative open half-cone `W^-_{0,03}` (`-1/5*a₂ + 2/5*a₃ - 2/5*a₄ < 0`, `main.tex` line 2368).
-/
def bl1F1W0_03_neg : Set (PicardReal bl1F1Fan) :=
  {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
    a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ -1 / 5 * a₂ + 2 / 5 * a₃ - 2 / 5 * a₄ < 0}

/-- The type-two wall `Z_{01,02} = {D ∈ Amp | ‖Proj_{W_{01}} χ_D^*‖ = ‖Proj_{W_{02}} χ_D^*‖}`
(`main.tex` line 2383). -/
noncomputable def bl1F1Z01_02 : Set (PicardReal bl1F1Fan) :=
  toricProjNormEqualLocus bl1F1Fan (({0, 1} : Finset (Fin 5)).image bl1F1Ray)
    (({0, 2} : Finset (Fin 5)).image bl1F1Ray)

/-- Sample divisor `D^- = 45 D₂ + 65 D₃ + 55 D₄ ∈ W^-_{0,03}` (`main.tex` line 2375). -/
noncomputable def bl1F1DMinus : PicardReal bl1F1Fan := bl1F1Divisor 45 65 55

/-- Sample divisor `D^0 = 450 D₂ + 775 D₃ + 550 D₄ ∈ W_{0,03}` (`main.tex` line 2376). -/
noncomputable def bl1F1DZero : PicardReal bl1F1Fan := bl1F1Divisor 450 775 550

/-- Sample divisor `D^+ = 45 D₂ + 80 D₃ + 55 D₄ ∈ W^+_{0,03}` (`main.tex` line 2377). -/
noncomputable def bl1F1DPlus : PicardReal bl1F1Fan := bl1F1Divisor 45 80 55

/-- Quadratic form of `Z_{01,02}` (`main.tex` line 2383, with `{0,1}` vs `{0,2}`):
`‖Proj_{W_{01}} χ_D^*‖² - ‖Proj_{W_{02}} χ_D^*‖² = 1/3*a₂² - 2/3*a₂*a₃ + 2/3*a₂*a₄`, so
`wallQuadraticForm` on `({0,2}, {0,1})` is `-1/3*a₂² + 2/3*a₂*a₃ - 2/3*a₂*a₄`. -/
theorem bl1F1_wallQuadraticForm_02_01 (a₂ a₃ a₄ : ℝ) :
    wallQuadraticForm bl1F1Fan (({0, 2} : Finset (Fin 5)).image bl1F1Ray)
        (({0, 1} : Finset (Fin 5)).image bl1F1Ray) (bl1F1Divisor a₂ a₃ a₄) =
      -1 / 3 * a₂ ^ 2 + 2 / 3 * a₂ * a₃ - 2 / 3 * a₂ * a₄ := by
  have h := bl1F1_wallQuadraticForm_of_mem (Z₁ := {0, 2}) (Z₂ := {0, 1})
    (by decide) (by decide) a₂ a₃ a₄
  have hc1 : ∀ m : Fin 6, f1QuadCoeff {0, 2} m = ![0, 1200, 1200, 0, 0, -2400] m := by decide
  have hc2 : ∀ m : Fin 6, f1QuadCoeff {0, 1} m = ![1200, 1200, 1200, -2400, 2400, -2400] m := by
    decide
  simp only [hc1, hc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  push_cast at h
  linear_combination h / 3600

/-- Explicit coordinate equation `-a₂ + 2a₃ - 2a₄ = 0` for `W_{0,03}` in `ampleCone bl1F1Fan`. -/
theorem bl1F1W0_03_eq_set :
    bl1F1W0_03 = {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
      a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ -a₂ + 2 * a₃ - 2 * a₄ = 0} := by
  ext D
  rw [bl1F1W0_03, mem_toricProjEqualLocus_iff]
  constructor
  · rintro ⟨hamp, heq⟩
    obtain ⟨⟨a₂, a₃, a₄⟩, rfl⟩ := bl1F1Divisor_surjective D
    obtain ⟨h1, h2, h3⟩ := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hamp
    have hneg := congrArg (fun v : OneParamEuclidean bl1F1Fan ↦ (-v).1.ofLp (bl1F1Ray 3)) heq
    dsimp only at hneg
    rw [bl1F1_neg_orthProj_eq_projVec' (by decide), bl1F1_neg_orthProj_eq_projVec' (by decide),
      bl1F1ProjVec_coord_p (by decide), bl1F1ProjVec_coord_p (by decide)] at hneg
    norm_num [pC60Z, pC60, pMat5, pVec3] at hneg
    exact ⟨a₂, a₃, a₄, rfl, h1, h2, h3, by linarith⟩
  · rintro ⟨a₂, a₃, a₄, rfl, h1, h2, h3, heq⟩
    refine ⟨(bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mpr ⟨h1, h2, h3⟩, neg_inj.mp ?_⟩
    rw [bl1F1_neg_orthProj_eq_projVec' (by decide), bl1F1_neg_orthProj_eq_projVec' (by decide)]
    refine oneParamEuclidean_ext fun ρ ↦ ?_
    obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
    change (bl1F1ProjVec {0} a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
      (bl1F1ProjVec {0, 3} a₂ a₃ a₄).1.ofLp (bl1F1Ray k)
    rw [bl1F1ProjVec_coord_p (by decide), bl1F1ProjVec_coord_p (by decide)]
    fin_cases k <;> norm_num [pC60Z, pC60, pMat5, pVec3] <;> linarith

/-- Explicit coordinate equation `-a₂ + 2a₃ - 2a₄ = 0` for `Z_{01,02}` in `ampleCone bl1F1Fan`
(correcting `main.tex` line 2384). -/
theorem bl1F1Z01_02_eq_set :
    bl1F1Z01_02 = {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
      a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ -a₂ + 2 * a₃ - 2 * a₄ = 0} := by
  have hsymm : bl1F1Z01_02 = toricProjNormEqualLocus bl1F1Fan
      (({0, 2} : Finset (Fin 5)).image bl1F1Ray) (({0, 1} : Finset (Fin 5)).image bl1F1Ray) := by
    ext D; simp only [bl1F1Z01_02, mem_toricProjNormEqualLocus_iff]
    exact and_congr_right fun _ ↦ eq_comm
  rw [hsymm, toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone]
  ext D; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, hamp⟩
    obtain ⟨⟨a₂, a₃, a₄⟩, rfl⟩ := bl1F1Divisor_surjective D
    obtain ⟨h1, h2, h3⟩ := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hamp
    rw [bl1F1_wallQuadraticForm_02_01] at hq
    have ha₂ : 0 < a₂ := by linarith
    have hfac : (-1 / 3 * a₂) * (a₂ - 2 * a₃ + 2 * a₄) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha0 | hlin
    · linarith
    · exact ⟨a₂, a₃, a₄, rfl, h1, h2, h3, by linarith⟩
  · rintro ⟨a₂, a₃, a₄, rfl, h1, h2, h3, hlin⟩
    refine ⟨?_, (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mpr ⟨h1, h2, h3⟩⟩
    rw [bl1F1_wallQuadraticForm_02_01]
    have hfac : -1 / 3 * a₂ ^ 2 + 2 / 3 * a₂ * a₃ - 2 / 3 * a₂ * a₄ =
        (1 / 3 * a₂) * (-a₂ + 2 * a₃ - 2 * a₄) := by ring
    rw [hfac, hlin, mul_zero]

/-- **Section 7.1.5 (`main.tex` lines 2383–2384)**: `W_{0,03} = Z_{01,02}`. -/
theorem bl1F1W0_03_eq_Z01_02 : bl1F1W0_03 = bl1F1Z01_02 :=
  bl1F1W0_03_eq_set.trans bl1F1Z01_02_eq_set.symm

/-- **Source erratum witness (`main.tex` line 2384)**: at the paper's own wall divisor
`D⁰ = 450 D₂ + 775 D₃ + 550 D₄ ∈ Z_{01,02}`, the quadratic equation
`-1/3*a₂² + 2/3*a₂*a₃ - 2/3*a₂*a₄ = 0` holds and `-a₂ + 2a₃ - 2a₄ = 0` holds, whereas the printed
factor `-a₂ + 2a₃ - a₄ = 0` evaluates to `550 ≠ 0`. -/
theorem bl1F1_printed_Z01_02_linear_factor_false_at_D0 :
    bl1F1DZero ∈ bl1F1Z01_02 ∧
    (-1 / 3 * (450 : ℝ) ^ 2 + 2 / 3 * 450 * 775 - 2 / 3 * 450 * 550 = 0) ∧
    (-(450 : ℝ) + 2 * 775 - 2 * 550 = 0) ∧
    (-(450 : ℝ) + 2 * 775 - 550 ≠ 0) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [bl1F1Z01_02_eq_set]
  exact ⟨450, 775, 550, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `({0, 1}.image bl1F1Ray, {0, 2}.image bl1F1Ray)` is a valid type-two wall pair. -/
theorem isTypeTwoWallPair_bl1F1_01_02 :
    IsTypeTwoWallPair bl1F1Fan (({0, 1} : Finset (Fin 5)).image bl1F1Ray)
      (({0, 2} : Finset (Fin 5)).image bl1F1Ray) := by
  rw [isTypeTwoWallPair_iff]
  refine ⟨bl1F1_mem_unstable_image (by decide),
    bl1F1_mem_unstable_image (by decide),
    bl1F1_not_subspace_le (by decide) 2 (by decide) (by decide),
    bl1F1_not_subspace_le (by decide) 1 (by decide) (by decide),
    ⟨bl1F1DZero, bl1F1_printed_Z01_02_linear_factor_false_at_D0.1⟩, ?_⟩
  change bl1F1Z01_02 ⊂ ampleCone bl1F1Fan
  rw [bl1F1Z01_02_eq_set]
  refine ssubset_iff_subset_ne.mpr ⟨fun _ ⟨a₂, a₃, a₄, hD, h1, h2, h3, _⟩ ↦
      hD ▸ (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mpr ⟨h1, h2, h3⟩, fun heq ↦ ?_⟩
  have hm : bl1F1DMinus ∈ ampleCone bl1F1Fan :=
    (bl1F1_mem_ampleCone_iff 45 65 55).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  rw [← heq] at hm
  obtain ⟨a₂, a₃, a₄, hD, _, _, _, h0⟩ := hm
  have hinj := bl1F1Divisor_injective (a₁ := (45, 65, 55)) (a₂ := (a₂, a₃, a₄)) hD
  have e2 : (45 : ℝ) = a₂ := congrArg Prod.fst hinj
  have e3 : (65 : ℝ) = a₃ := congrArg (fun x ↦ x.2.1) hinj
  have e4 : (55 : ℝ) = a₄ := congrArg (fun x ↦ x.2.2) hinj
  linarith

/-- **Section 7.1.5 (`\label{A wall can be of type one and type two}`)**:
the wall `W_{0,03} = Z_{01,02}` is **both** a type-one wall and a type-two wall of `bl1F1Fan`. -/
theorem isTypeOneWall_and_isTypeTwoWall_bl1F1W0_03 :
    IsTypeOneWall bl1F1Fan bl1F1W0_03 ∧ IsTypeTwoWall bl1F1Fan bl1F1W0_03 := by
  have hp := isTypeTwoWallPair_iff.mp isTypeTwoWallPair_bl1F1_01_02
  refine ⟨?_, ?_⟩
  · rw [isTypeOneWall_def]
    have hins : insert (bl1F1Ray 3) (({0} : Finset (Fin 5)).image bl1F1Ray) =
        ({0, 3} : Finset (Fin 5)).image bl1F1Ray := by
      ext ν; simp [or_comm]
    refine ⟨⟨bl1F1DZero, bl1F1W0_03_eq_Z01_02.symm ▸
        bl1F1_printed_Z01_02_linear_factor_false_at_D0.1⟩,
      bl1F1W0_03_eq_Z01_02.symm ▸ hp.2.2.2.2.2,
      ({0} : Finset (Fin 5)).image bl1F1Ray, bl1F1Ray 3,
      bl1F1_mem_unstable_image (by decide),
      by simpa only [Finset.image_singleton] using bl1F1_mem_unstable_image (Z := {3}) (by decide),
      ?_, by rw [hins]; rfl⟩
    rw [finrank_toricStateSubspace_insert_add_one_iff]
    refine lt_of_le_of_ne (toricStateSubspace_antitone (Finset.subset_insert _ _)) fun heq ↦ ?_
    have hv : bl1F1ProjVec {0} (3 : ℤ) (2 : ℤ) (1 : ℤ) ∈
        toricStateSubspace bl1F1Fan
          (insert (bl1F1Ray 3) (({0} : Finset (Fin 5)).image bl1F1Ray)) := by
      rw [heq, ← bl1F1_neg_orthProj_eq_projVec' (by decide)]
      exact Submodule.neg_mem _ (orthProj_mem _ _)
    have h0 := mem_toricStateSubspace_iff.mp hv (bl1F1Ray 3) (Finset.mem_insert_self _ _)
    rw [bl1F1ProjVec_coord_int (by decide) 3 2 1 3] at h0
    have hne : f1Eval60 {0} 3 2 1 3 ≠ 0 := by decide
    exact hne (Int.cast_injective (α := ℝ) (by rw [Int.cast_zero]; linarith))
  · rw [bl1F1W0_03_eq_Z01_02, isTypeTwoWall_def]
    exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2, _, _, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, rfl⟩

private lemma bl1F1ProjVec_03_eq_34 (a₂ a₃ a₄ : ℝ) :
    bl1F1ProjVec {0, 3} a₂ a₃ a₄ = bl1F1ProjVec {3, 4} a₂ a₃ a₄ := by
  refine oneParamEuclidean_ext fun ρ ↦ ?_
  obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
  change (bl1F1ProjVec {0, 3} a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
    (bl1F1ProjVec {3, 4} a₂ a₃ a₄).1.ofLp (bl1F1Ray k)
  rw [bl1F1ProjVec_coord_p (by decide), bl1F1ProjVec_coord_p (by decide)]
  fin_cases k <;> norm_num [pC60Z, pC60, pMat5, pVec3]

private lemma bl1F1ProjVec_04_eq_34 (a₂ a₃ a₄ : ℝ) :
    bl1F1ProjVec {0, 4} a₂ a₃ a₄ = bl1F1ProjVec {3, 4} a₂ a₃ a₄ := by
  refine oneParamEuclidean_ext fun ρ ↦ ?_
  obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
  change (bl1F1ProjVec {0, 4} a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
    (bl1F1ProjVec {3, 4} a₂ a₃ a₄).1.ofLp (bl1F1Ray k)
  rw [bl1F1ProjVec_coord_p (by decide), bl1F1ProjVec_coord_p (by decide)]
  fin_cases k <;> norm_num [pC60Z, pC60, pMat5, pVec3]

/-- **Section 7.1.5 (`main.tex` lines 2370–2385)**: exact strata splitting/merging of
`L_{03}, L_{04}, L_{34}, L_{034}` and simultaneous norm reversal between `L_{01}` and `L_{02}`
across `W^-_{0,03}`, `W_{0,03}`, and `W^+_{0,03}`. -/
theorem bl1F1_W0_03_behavior {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (h03 : ({bl1F1Ray 0, bl1F1Ray 3} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan)
    (h04 : ({bl1F1Ray 0, bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan)
    (h34 : ({bl1F1Ray 3, bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan)
    (h034 : ({bl1F1Ray 0, bl1F1Ray 3, bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈
      unstableStateFinset bl1F1Fan) :
    (-1 / 5 * a₂ + 2 / 5 * a₃ - 2 / 5 * a₄ < 0 →
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h03 = bl1F1ProjVec {0} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h04 = bl1F1ProjVec {3, 4} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h34 = bl1F1ProjVec {3, 4} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h034 = bl1F1ProjVec {3, 4} a₂ a₃ a₄ ∧
      bl1F1ProjVec {0} a₂ a₃ a₄ ≠ bl1F1ProjVec {3, 4} a₂ a₃ a₄ ∧
      ‖bl1F1ProjVec {0, 2} a₂ a₃ a₄‖ < ‖bl1F1ProjVec {0, 1} a₂ a₃ a₄‖) ∧
    (-1 / 5 * a₂ + 2 / 5 * a₃ - 2 / 5 * a₄ = 0 →
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h03 = bl1F1ProjVec {0} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h04 = bl1F1ProjVec {0} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h34 = bl1F1ProjVec {0} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h034 = bl1F1ProjVec {0} a₂ a₃ a₄ ∧
      ‖bl1F1ProjVec {0, 2} a₂ a₃ a₄‖ = ‖bl1F1ProjVec {0, 1} a₂ a₃ a₄‖) ∧
    (0 < -1 / 5 * a₂ + 2 / 5 * a₃ - 2 / 5 * a₄ →
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h03 = bl1F1ProjVec {3, 4} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h04 = bl1F1ProjVec {0} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h34 = bl1F1ProjVec {3, 4} a₂ a₃ a₄ ∧
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD h034 = bl1F1ProjVec {3, 4} a₂ a₃ a₄ ∧
      bl1F1ProjVec {0} a₂ a₃ a₄ ≠ bl1F1ProjVec {3, 4} a₂ a₃ a₄ ∧
      ‖bl1F1ProjVec {0, 1} a₂ a₃ a₄‖ < ‖bl1F1ProjVec {0, 2} a₂ a₃ a₄‖) := by
  obtain ⟨ha1, ha2, ha3⟩ := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hD
  have ha₂_pos : 0 < a₂ := by linarith
  have hw03 := bl1F1_worstCochar_03 hD h03
  have hw04 := bl1F1_worstCochar_04 hD h04
  have hw34 := bl1F1_worstCochar_34_group hD (Or.inl rfl) h34
  have hw034 := bl1F1_worstCochar_34_group hD (Or.inr rfl) h034
  have hq := bl1F1_wallQuadraticForm_02_01 a₂ a₃ a₄
  rw [wallQuadraticForm_apply,
    ← norm_neg (orthProj (toricStateSubspace bl1F1Fan
      (({0, 2} : Finset (Fin 5)).image bl1F1Ray)) _),
    ← norm_neg (orthProj (toricStateSubspace bl1F1Fan
      (({0, 1} : Finset (Fin 5)).image bl1F1Ray)) _),
    bl1F1_neg_orthProj_eq_projVec' (by decide),
    bl1F1_neg_orthProj_eq_projVec' (by decide)] at hq
  have hne_of (hne0 : -1 / 5 * a₂ + 2 / 5 * a₃ - 2 / 5 * a₄ ≠ 0) :
      bl1F1ProjVec {0} a₂ a₃ a₄ ≠ bl1F1ProjVec {3, 4} a₂ a₃ a₄ := fun heq ↦ hne0 <| by
    have hc := congrArg (fun v : OneParamEuclidean bl1F1Fan ↦ v.1.ofLp (bl1F1Ray 3)) heq
    dsimp only at hc
    rw [bl1F1ProjVec_coord_p (by decide), bl1F1ProjVec_coord_p (by decide)] at hc
    norm_num [pC60Z, pC60, pMat5, pVec3] at hc
    linarith
  refine ⟨fun hneg ↦ ?_, fun hzero ↦ ?_, fun hpos ↦ ?_⟩
  · refine ⟨by rw [hw03, ite_pos_eq (by linarith)],
      by rw [hw04, ite_neg_eq (by linarith), bl1F1ProjVec_04_eq_34],
      hw34, hw034, hne_of hneg.ne, ?_⟩
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    nlinarith
  · have heq0 : bl1F1ProjVec {0} a₂ a₃ a₄ = bl1F1ProjVec {3, 4} a₂ a₃ a₄ := by
      refine oneParamEuclidean_ext fun ρ ↦ ?_
      obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
      change (bl1F1ProjVec {0} a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
        (bl1F1ProjVec {3, 4} a₂ a₃ a₄).1.ofLp (bl1F1Ray k)
      rw [bl1F1ProjVec_coord_p (by decide), bl1F1ProjVec_coord_p (by decide)]
      fin_cases k <;> norm_num [pC60Z, pC60, pMat5, pVec3] <;> linarith
    refine ⟨by rw [hw03, ite_pos_eq (by linarith)], by rw [hw04, ite_pos_eq (by linarith)],
      hw34.trans heq0.symm, hw034.trans heq0.symm, ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    nlinarith
  · refine ⟨by rw [hw03, ite_neg_eq (by linarith), bl1F1ProjVec_03_eq_34],
      by rw [hw04, ite_pos_eq (by linarith)], hw34, hw034, hne_of hpos.ne', ?_⟩
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    nlinarith

/-- Sample divisors `D^- = (45, 65, 55) ∈ W^-_{0,03}`, `D^0 = (450, 775, 550) ∈ W_{0,03}`, and
`D^+ = (45, 80, 55) ∈ W^+_{0,03}` undergo pairwise type-one variations (`HasTypeOneVariation`)
(`main.tex` lines 2374–2385, `strat_w_0,03_{-,,+}.png`). -/
theorem bl1F1_W0_03_sample_variations :
    let hDm : bl1F1DMinus ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff 45 65 55).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    let hD0 : bl1F1DZero ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff 450 775 550).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    let hDp : bl1F1DPlus ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff 45 80 55).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    bl1F1DMinus ∈ bl1F1W0_03_neg ∧
    bl1F1DZero ∈ bl1F1W0_03 ∧
    bl1F1DPlus ∈ bl1F1W0_03_pos ∧
    @Stratification.HasTypeOneVariation (bl1F1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ bl1F1Fan.Ray) _ _
      (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan bl1F1DMinus hDm)
      (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan bl1F1DZero hD0) ∧
    @Stratification.HasTypeOneVariation (bl1F1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ bl1F1Fan.Ray) _ _
      (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan bl1F1DPlus hDp)
      (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan bl1F1DZero hD0) ∧
    @Stratification.HasTypeOneVariation (bl1F1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ bl1F1Fan.Ray) _ _
      (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan bl1F1DMinus hDm)
      (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan bl1F1DPlus hDp) := by
  intro hDm hD0 hDp
  have h03 : ({bl1F1Ray 0, bl1F1Ray 3} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan :=
    bl1F1_mem_unstable_pair (by decide)
  have h04 : ({bl1F1Ray 0, bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan :=
    bl1F1_mem_unstable_pair (by decide)
  have h34 : ({bl1F1Ray 3, bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan :=
    bl1F1_mem_unstable_pair (by decide)
  have h034 : ({bl1F1Ray 0, bl1F1Ray 3, bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈
      unstableStateFinset bl1F1Fan := by
    simpa only [Finset.image_insert, Finset.image_singleton] using
      bl1F1_mem_unstable_image (Z := {0, 3, 4}) (by decide)
  have bm := (bl1F1_W0_03_behavior hDm h03 h04 h34 h034).1 (by norm_num)
  have b0 := (bl1F1_W0_03_behavior hD0 h03 h04 h34 h034).2.1 (by norm_num)
  have bp := (bl1F1_W0_03_behavior hDp h03 h04 h34 h034).2.2 (by norm_num)
  refine ⟨⟨45, 65, 55, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by rw [bl1F1W0_03_eq_Z01_02]; exact bl1F1_printed_Z01_02_linear_factor_false_at_D0.1,
    ⟨45, 80, 55, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    hasTypeOneVariation_of_stateWorstCochar_ne_eq isProjectiveToricFan_bl1F1Fan hDm hD0 h03 h34
      (fun h ↦ bm.2.2.2.2.1 (bm.1.symm.trans (h.trans bm.2.2.1)))
      (b0.1.trans b0.2.2.1.symm),
    hasTypeOneVariation_of_stateWorstCochar_ne_eq isProjectiveToricFan_bl1F1Fan hDp hD0 h04 h34
      (fun h ↦ bp.2.2.2.2.1 (bp.2.1.symm.trans (h.trans bp.2.2.1)))
      (b0.2.1.trans b0.2.2.1.symm),
    hasTypeOneVariation_of_stateWorstCochar_ne_eq isProjectiveToricFan_bl1F1Fan hDm hDp h03 h34
      (fun h ↦ bm.2.2.2.2.1 (bm.1.symm.trans (h.trans bm.2.2.1)))
      (bp.1.trans bp.2.2.1.symm)⟩

end MixedWall

/-! ### 2. Redundant Type-Two Walls `Z_{3,24}`, `Z_{1,4}`, and Claim 7.1 (§7.1.6) -/

section RedundantTypeTwoWalls

/-- **Section 7.1.6 (`main.tex` lines 2388–2395)**: any two ample divisors `D, D'` lying in
semi-chambers `S, S'` with opposite signs `Q(D) * Q(D') < 0` on a type-two wall pair `(Z₁, Z₂)`
belong to **distinct** semi-chambers (`S ≠ S'`). -/
theorem distinct_semiChamber_of_opposite_typeTwo_sign {N V : Type*} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}
    {S S' : Set (PicardReal Φ)} (hS : IsSemiChamber Φ S) (_hS' : IsSemiChamber Φ S')
    {D D' : PicardReal Φ} (hD : D ∈ S) (hD' : D' ∈ S')
    {Z₁ Z₂ : Finset Φ.Ray} (hpair : IsTypeTwoWallPair Φ Z₁ Z₂)
    (hopp : wallQuadraticForm Φ Z₁ Z₂ D * wallQuadraticForm Φ Z₁ Z₂ D' < 0) :
    S ≠ S' := by
  rintro rfl
  rcases hS.same_sign_typeTwo hpair hD hD' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

/-- Type-two wall `Z_{3,24} = {D ∈ Amp | ‖Proj_{W_3} χ_D^*‖ = ‖Proj_{W_{24}} χ_D^*‖}`
(`main.tex` line 2396). -/
noncomputable def bl1F1Z3_24 : Set (PicardReal bl1F1Fan) :=
  toricProjNormEqualLocus bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray)
    (({2, 4} : Finset (Fin 5)).image bl1F1Ray)

/-- Quadratic form of `Z_{3,24}` (`main.tex` line 2397):
`3/4*a₂² - 1/3*a₃² + 1/2*a₂*a₄ + 1/4*a₄²`. -/
theorem bl1F1_wallQuadraticForm_3_24 (a₂ a₃ a₄ : ℝ) :
    wallQuadraticForm bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray)
        (({2, 4} : Finset (Fin 5)).image bl1F1Ray) (bl1F1Divisor a₂ a₃ a₄) =
      3 / 4 * a₂ ^ 2 - 1 / 3 * a₃ ^ 2 + 1 / 2 * a₂ * a₄ + 1 / 4 * a₄ ^ 2 := by
  have h := bl1F1_wallQuadraticForm_of_mem (Z₁ := {3}) (Z₂ := {2, 4})
    (by decide) (by decide) a₂ a₃ a₄
  have hc1 : ∀ m : Fin 6, f1QuadCoeff {3} m = ![2700, 0, 900, 0, 1800, 0] m := by decide
  have hc2 : ∀ m : Fin 6, f1QuadCoeff {2, 4} m = ![0, 1200, 0, 0, 0, 0] m := by decide
  simp only [hc1, hc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  push_cast at h
  linear_combination h / 3600

/-- `({3}.image bl1F1Ray, {2, 4}.image bl1F1Ray)` is a valid type-two wall pair (`(2, 9, 8)` lies
on `Z_{3,24}`, `(30, 92, 70)` does not). -/
theorem isTypeTwoWallPair_bl1F1_3_24 :
    IsTypeTwoWallPair bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray)
      (({2, 4} : Finset (Fin 5)).image bl1F1Ray) := by
  rw [isTypeTwoWallPair_iff]
  refine ⟨bl1F1_mem_unstable_image (by decide),
    bl1F1_mem_unstable_image (by decide),
    bl1F1_not_subspace_le (by decide) 2 (by decide) (by decide),
    bl1F1_not_subspace_le (by decide) 3 (by decide) (by decide),
    ⟨bl1F1Divisor 2 9 8, ?_⟩,
    ssubset_iff_subset_ne.mpr ⟨toricProjNormEqualLocus_subset_ampleCone _ _ _, fun heq ↦ ?_⟩⟩
  · rw [toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone, Set.mem_inter_iff, Set.mem_ofPred_eq,
      bl1F1_wallQuadraticForm_3_24, bl1F1_mem_ampleCone_iff]
    norm_num
  · have hm : bl1F1Divisor 30 92 70 ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff 30 92 70).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    rw [← heq, toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone, Set.mem_inter_iff,
      Set.mem_ofPred_eq, bl1F1_wallQuadraticForm_3_24] at hm
    norm_num at hm

/-- `Z_{3,24}` is a type-two wall of `bl1F1Fan` (`main.tex` line 2396). -/
theorem isTypeTwoWall_bl1F1Z3_24 : IsTypeTwoWall bl1F1Fan bl1F1Z3_24 := by
  have hp := isTypeTwoWallPair_iff.mp isTypeTwoWallPair_bl1F1_3_24
  rw [isTypeTwoWall_def]
  exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2, _, _, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, rfl⟩

/-- No unstable state `S ∈ unstableStateFinset bl1F1Fan` ever chooses `-Proj_{W_{24}} χ_D^*` as its
worst cocharacter on `ampleCone bl1F1Fan` (`main.tex` line 2399). -/
theorem bl1F1_no_worstCochar_eq_proj_24 {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    {S : Finset bl1F1Fan.Ray} (hS : S ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS ≠
      bl1F1ProjVec {2, 4} a₂ a₃ a₄ := by
  obtain ⟨ha1, ha2, ha3⟩ := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hD
  have hne (Z : Finset (Fin 5))
      (hZ : Z ∈ ({∅, {0}, {1}, {2}, {3}, {4}, {1, 4}, {0, 1}, {1, 3}, {2, 3}, {0, 3}, {0, 4},
        {3, 4}, {0, 2}} : Finset (Finset (Fin 5)))) :
      bl1F1ProjVec Z a₂ a₃ a₄ ≠ bl1F1ProjVec {2, 4} a₂ a₃ a₄ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro heq
      have h1 := congrArg (fun v : OneParamEuclidean bl1F1Fan ↦ v.1.ofLp (bl1F1Ray 1)) heq
      have h4 := congrArg (fun v : OneParamEuclidean bl1F1Fan ↦ v.1.ofLp (bl1F1Ray 4)) heq
      dsimp only at h1 h4
      rw [bl1F1ProjVec_coord_p (by decide), bl1F1ProjVec_coord_p (by decide)] at h1 h4
      norm_num [pC60Z, pC60, pMat5, pVec3] at h1 h4
      linarith
  have hS₅ : S.image bl1F1RayEquiv.symm ∈ pUnstableList5 :=
    mem_pUnstableList5_of_mem
      (mem_bl1F1UnstableList5_iff.mp ((bl1F1_mem_unstableStateFinset_iff S).mp hS))
  generalize hS₅_eq : S.image bl1F1RayEquiv.symm = S₅ at hS₅
  have hS_eq : S = S₅.image bl1F1Ray := by rw [← hS₅_eq, image_ray_symm]
  simp only [pUnstableList5, Finset.mem_insert, Finset.mem_singleton] at hS₅
  rcases hS₅ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> subst hS_eq
  · simp only [Finset.image_empty] at hS ⊢
    rw [bl1F1_worstCochar_empty hD]; exact hne ∅ (by decide)
  · simp only [Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_1 hD]
    split_ifs <;> [exact hne ∅ (by decide); exact hne {1} (by decide)]
  · rw [bl1F1_worstCochar_2_group hD (Or.inl (Finset.image_singleton _ _))]
    exact hne {2} (by decide)
  · rw [bl1F1_worstCochar_2_group hD (Or.inr (Or.inl (by simp [Finset.image_insert])))]
    exact hne {2} (by decide)
  · simp only [Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_4 hD]
    split_ifs <;> [exact hne ∅ (by decide); exact hne {4} (by decide)]
  · simp only [Finset.image_insert, Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_14 hD]
    split_ifs <;> [exact hne {4} (by decide); exact hne {1, 4} (by decide)]
  · rw [bl1F1_worstCochar_2_group hD (Or.inr (Or.inr (Or.inl (by simp [Finset.image_insert]))))]
    exact hne {2} (by decide)
  · rw [bl1F1_worstCochar_2_group hD (Or.inr (Or.inr (Or.inr (by simp [Finset.image_insert]))))]
    exact hne {2} (by decide)
  · simp only [Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_3 hD]; exact hne {3} (by decide)
  · simp only [Finset.image_insert, Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_13 hD]
    split_ifs <;> [exact hne {3} (by decide); exact hne {1, 3} (by decide)]
  · rw [bl1F1_worstCochar_23_group hD (Or.inl (by simp [Finset.image_insert]))]
    exact hne {2, 3} (by decide)
  · rw [bl1F1_worstCochar_23_group hD (Or.inr (by simp [Finset.image_insert]))]
    exact hne {2, 3} (by decide)
  · simp only [Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_0 hD]; exact hne {0} (by decide)
  · simp only [Finset.image_insert, Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_03 hD]
    split_ifs <;> [exact hne {0} (by decide); exact hne {0, 3} (by decide)]
  · simp only [Finset.image_insert, Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_04 hD]
    split_ifs <;> [exact hne {0} (by decide); exact hne {0, 4} (by decide)]
  · rw [bl1F1_worstCochar_34_group hD (Or.inl (by simp [Finset.image_insert]))]
    exact hne {3, 4} (by decide)
  · rw [bl1F1_worstCochar_34_group hD (Or.inr (by simp [Finset.image_insert]))]
    exact hne {3, 4} (by decide)
  · rw [bl1F1_worstCochar_02_group hD (Or.inl (by simp [Finset.image_insert]))]
    exact hne {0, 2} (by decide)
  · rw [bl1F1_worstCochar_02_group hD (Or.inr (by simp [Finset.image_insert]))]
    exact hne {0, 2} (by decide)
  · rw [bl1F1_worstCochar_01_group hD (Or.inl (by simp [Finset.image_insert]))]
    exact hne {0, 1} (by decide)
  · rw [bl1F1_worstCochar_01_group hD (Or.inr (by simp [Finset.image_insert]))]
    exact hne {0, 1} (by decide)

private def f1ChamberReps : Fin 9 → Finset (Fin 5)
  | 0 => ∅
  | 1 => {0}
  | 2 => {2}
  | 3 => {3}
  | 4 => {4}
  | 5 => {0, 1}
  | 6 => {0, 2}
  | 7 => {2, 3}
  | 8 => {3, 4}

private def f1ChamberBucket (S : Finset (Fin 5)) : Fin 9 :=
  if S = ∅ ∨ S = {1} then 0
  else if S = {0} ∨ S = {0, 4} then 1
  else if S = {2} ∨ S = {1, 2} ∨ S = {2, 4} ∨ S = {1, 2, 4} then 2
  else if S = {3} ∨ S = {1, 3} then 3
  else if S = {4} ∨ S = {1, 4} then 4
  else if S = {0, 1} ∨ S = {0, 1, 3} then 5
  else if S = {0, 2} ∨ S = {0, 2, 4} then 6
  else if S = {2, 3} ∨ S = {1, 2, 3} then 7
  else 8

private lemma f1ChamberBucket_worstCochar {a₂ a₃ a₄ : ℤ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hs1 : 0 < -a₂ + a₄) (hs2 : -3 * a₂ + 4 * a₃ - 5 * a₄ < 0)
    (hs3 : 0 < -2 * a₂ + a₃) (hs4 : 0 < -a₂ + 2 * a₃ - 2 * a₄)
    (S : Finset (Fin 5)) (hS : S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
        (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec (f1ChamberReps (f1ChamberBucket S)) a₂ a₃ a₄ := by
  have hS₅ : S ∈ pUnstableList5 :=
    mem_pUnstableList5_of_mem
      (mem_bl1F1UnstableList5_iff.mp ((bl1F1_mem_unstableStateFinset_image_iff S).mp hS))
  have hr1 : (0 : ℝ) < -(a₂ : ℝ) + a₄ := by exact_mod_cast hs1
  have hr2 : -3 * (a₂ : ℝ) + 4 * a₃ - 5 * a₄ < 0 := by exact_mod_cast hs2
  have hr3 : (0 : ℝ) < -2 * (a₂ : ℝ) + a₃ := by exact_mod_cast hs3
  have hr4 : (0 : ℝ) < -(a₂ : ℝ) + 2 * a₃ - 2 * a₄ := by exact_mod_cast hs4
  simp only [pUnstableList5, Finset.mem_insert, Finset.mem_singleton] at hS₅
  rcases hS₅ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec ∅ _ _ _
    simpa only [Finset.image_empty] using bl1F1_worstCochar_empty hD _
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec ∅ _ _ _
    simp only [Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_1 hD, ite_pos_eq (by linarith)]
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {2} _ _ _
    exact bl1F1_worstCochar_2_group hD (Or.inl (Finset.image_singleton _ _)) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {2} _ _ _
    exact bl1F1_worstCochar_2_group hD (Or.inr (Or.inl (by simp [Finset.image_insert]))) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {4} _ _ _
    simp only [Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_4 hD, ite_neg_eq (by linarith)]
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {4} _ _ _
    simp only [Finset.image_insert, Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_14 hD, ite_pos_eq (by linarith)]
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {2} _ _ _
    exact bl1F1_worstCochar_2_group hD
      (Or.inr (Or.inr (Or.inl (by simp [Finset.image_insert])))) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {2} _ _ _
    exact bl1F1_worstCochar_2_group hD
      (Or.inr (Or.inr (Or.inr (by simp [Finset.image_insert])))) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {3} _ _ _
    simpa only [Finset.image_singleton] using bl1F1_worstCochar_3 hD _
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {3} _ _ _
    simp only [Finset.image_insert, Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_13 hD, ite_pos_eq (by linarith)]
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {2, 3} _ _ _
    exact bl1F1_worstCochar_23_group hD (Or.inl (by simp [Finset.image_insert])) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {2, 3} _ _ _
    exact bl1F1_worstCochar_23_group hD (Or.inr (by simp [Finset.image_insert])) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {0} _ _ _
    simpa only [Finset.image_singleton] using bl1F1_worstCochar_0 hD _
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {3, 4} _ _ _
    simp only [Finset.image_insert, Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_03 hD, ite_neg_eq (by linarith), bl1F1ProjVec_03_eq_34]
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {0} _ _ _
    simp only [Finset.image_insert, Finset.image_singleton] at hS ⊢
    rw [bl1F1_worstCochar_04 hD, ite_pos_eq (by linarith)]
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {3, 4} _ _ _
    exact bl1F1_worstCochar_34_group hD (Or.inl (by simp [Finset.image_insert])) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {3, 4} _ _ _
    exact bl1F1_worstCochar_34_group hD (Or.inr (by simp [Finset.image_insert])) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {0, 2} _ _ _
    exact bl1F1_worstCochar_02_group hD (Or.inl (by simp [Finset.image_insert])) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {0, 2} _ _ _
    exact bl1F1_worstCochar_02_group hD (Or.inr (by simp [Finset.image_insert])) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {0, 1} _ _ _
    exact bl1F1_worstCochar_01_group hD (Or.inl (by simp [Finset.image_insert])) hS
  · change rAmpleStateWorstCochar _ _ _ hD _ = bl1F1ProjVec {0, 1} _ _ _
    exact bl1F1_worstCochar_01_group hD (Or.inr (by simp [Finset.image_insert])) hS

/-- **Section 7.1.6 (`main.tex` lines 2396–2405, `redundant_type_II_wall.png`)**:
the ample divisors `D = 30 D₂ + 92 D₃ + 70 D₄` and `D' = 30 D₂ + 99 D₃ + 70 D₄` lie in
**distinct** semi-chambers on opposite sides of `Z_{3,24}`, yet induce **equivalent** Hesselink
stratifications (`AreRampleSITEquivalent`). -/
theorem bl1F1_Z3_24_redundant :
    let D := bl1F1Divisor (30 : ℤ) (92 : ℤ) (70 : ℤ)
    let D' := bl1F1Divisor (30 : ℤ) (99 : ℤ) (70 : ℤ)
    let hD : D ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    let hD' : D' ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    (∃ S S', IsSemiChamber bl1F1Fan S ∧ IsSemiChamber bl1F1Fan S' ∧
      D ∈ S ∧ D' ∈ S' ∧ S ≠ S') ∧
    wallQuadraticForm bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray)
        (({2, 4} : Finset (Fin 5)).image bl1F1Ray) D *
      wallQuadraticForm bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray)
        (({2, 4} : Finset (Fin 5)).image bl1F1Ray) D' < 0 ∧
    AreRampleSITEquivalent bl1F1Fan isProjectiveToricFan_bl1F1Fan hD hD' := by
  intro D D' hD hD'
  obtain ⟨S, hS, hDS⟩ := bl1F1_not_on_any_wall_int 30 92 70
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide) (by decide)
  obtain ⟨S', hS', hD'S'⟩ := bl1F1_not_on_any_wall_int 30 99 70
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide) (by decide)
  have hopp : wallQuadraticForm bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray)
        (({2, 4} : Finset (Fin 5)).image bl1F1Ray) D *
      wallQuadraticForm bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray)
        (({2, 4} : Finset (Fin 5)).image bl1F1Ray) D' < 0 := by
    dsimp only [D, D']
    rw [bl1F1_wallQuadraticForm_3_24, bl1F1_wallQuadraticForm_3_24]
    norm_num
  exact ⟨⟨S, S', hS, hS', hDS, hD'S',
      distinct_semiChamber_of_opposite_typeTwo_sign hS hS' hDS hD'S'
        isTypeTwoWallPair_bl1F1_3_24 hopp⟩,
    hopp,
    bl1F1_areRampleSITEquivalent_of_bucket hD hD' f1ChamberReps (by decide) f1ChamberBucket
      (by decide)
      (f1ChamberBucket_worstCochar hD (by decide) (by decide) (by decide) (by decide))
      (f1ChamberBucket_worstCochar hD' (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)⟩

/-- Type-two wall `Z_{1,4} = {D ∈ Amp | ‖Proj_{W_1} χ_D^*‖ = ‖Proj_{W_4} χ_D^*‖}`
(`main.tex` line 2407). -/
noncomputable def bl1F1Z1_4 : Set (PicardReal bl1F1Fan) :=
  toricProjNormEqualLocus bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
    (({4} : Finset (Fin 5)).image bl1F1Ray)

/-- Quadratic form of `Z_{1,4}` (`main.tex` line 2407, written `({4}, {1})`):
`‖Proj_{W_4} χ_D^*‖² - ‖Proj_{W_1} χ_D^*‖² =
  -1/15*a₂² + 2/5*a₂*a₃ - 4/15*a₃² - 2/3*a₂*a₄ + 2/3*a₃*a₄ - 1/3*a₄²`. -/
theorem bl1F1_wallQuadraticForm_4_1 (a₂ a₃ a₄ : ℝ) :
    wallQuadraticForm bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray)
        (({1} : Finset (Fin 5)).image bl1F1Ray) (bl1F1Divisor a₂ a₃ a₄) =
      -1 / 15 * a₂ ^ 2 + 2 / 5 * a₂ * a₃ - 4 / 15 * a₃ ^ 2 -
        2 / 3 * a₂ * a₄ + 2 / 3 * a₃ * a₄ - 1 / 3 * a₄ ^ 2 := by
  have h := bl1F1_wallQuadraticForm_of_mem (Z₁ := {4}) (Z₂ := {1})
    (by decide) (by decide) a₂ a₃ a₄
  have hc1 : ∀ m : Fin 6, f1QuadCoeff {4} m = ![2160, 1440, 0, 1440, 0, 0] m := by decide
  have hc2 : ∀ m : Fin 6, f1QuadCoeff {1} m = ![2400, 2400, 1200, 0, 2400, -2400] m := by decide
  simp only [hc1, hc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  push_cast at h
  linear_combination h / 3600

/-- Subspace sum `W_1 ⊔ W_4 = ⊤` in `OneParamEuclidean bl1F1Fan` (`main.tex` line 2407, where the
text prints `W_1 + W_2` in place of `W_1 + W_4`). -/
theorem bl1F1_W1_sup_W4_eq_top :
    toricStateSubspace bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray) ⊔
      toricStateSubspace bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  let c : ℝ := w.1.ofLp (bl1F1Ray 1) / (9 / 5 : ℝ)
  let w₄ : OneParamEuclidean bl1F1Fan := c • bl1F1ProjVec {4} (-4) 1 0
  let w₁ : OneParamEuclidean bl1F1Fan := w - w₄
  have hw₄_mem : w₄ ∈ toricStateSubspace bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray) := by
    dsimp only [w₄]
    rw [← bl1F1_neg_orthProj_eq_projVec' (by decide) (-4) 1 0]
    exact Submodule.smul_mem _ c (Submodule.neg_mem _ (orthProj_mem _ _))
  have hw₁_mem : w₁ ∈ toricStateSubspace bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray) := by
    rw [mem_toricStateSubspace_iff]
    intro ρ hρ; rw [Finset.image_singleton, Finset.mem_singleton] at hρ; subst hρ
    change w.1.ofLp (bl1F1Ray 1) - c * (bl1F1ProjVec {4} (-4) 1 0).1.ofLp (bl1F1Ray 1) = 0
    rw [bl1F1ProjVec_coord_p (by decide)]
    norm_num [pC60Z, pC60, pMat5, pVec3, c]
  rw [show w = w₁ + w₄ by simp [w₁]]
  exact Submodule.add_mem_sup hw₁_mem hw₄_mem

/-- `({1}.image bl1F1Ray, {4}.image bl1F1Ray)` is a valid type-two wall pair (witnessed at the
exact ample divisor `(√5 - 1, 3, 2)`). -/
theorem isTypeTwoWallPair_bl1F1_1_4 :
    IsTypeTwoWallPair bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
      (({4} : Finset (Fin 5)).image bl1F1Ray) := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsymm : toricProjNormEqualLocus bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
      (({4} : Finset (Fin 5)).image bl1F1Ray) =
      toricProjNormEqualLocus bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray)
        (({1} : Finset (Fin 5)).image bl1F1Ray) := by
    ext D; simp only [mem_toricProjNormEqualLocus_iff]
    exact and_congr_right fun _ ↦ eq_comm
  rw [isTypeTwoWallPair_iff]
  refine ⟨bl1F1_mem_unstable_image (by decide),
    bl1F1_mem_unstable_image (by decide),
    bl1F1_not_subspace_le (by decide) 4 (by decide) (by decide),
    bl1F1_not_subspace_le (by decide) 1 (by decide) (by decide),
    ⟨bl1F1Divisor (Real.sqrt 5 - 1) 3 2, ?_⟩,
    ssubset_iff_subset_ne.mpr ⟨toricProjNormEqualLocus_subset_ampleCone _ _ _, fun heq ↦ ?_⟩⟩
  · rw [hsymm, toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone, Set.mem_inter_iff,
      Set.mem_ofPred_eq, bl1F1_wallQuadraticForm_4_1, bl1F1_mem_ampleCone_iff]
    refine ⟨by linear_combination -1 / 15 * hs5_sq, by linarith, by norm_num, by norm_num⟩
  · have hm : bl1F1Divisor 430 960 570 ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff 430 960 570).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    rw [← heq, hsymm, toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone, Set.mem_inter_iff,
      Set.mem_ofPred_eq, bl1F1_wallQuadraticForm_4_1] at hm
    norm_num at hm

/-- `Z_{1,4}` is a type-two wall of `bl1F1Fan` (`main.tex` line 2407). -/
theorem isTypeTwoWall_bl1F1Z1_4 : IsTypeTwoWall bl1F1Fan bl1F1Z1_4 := by
  have hp := isTypeTwoWallPair_iff.mp isTypeTwoWallPair_bl1F1_1_4
  rw [isTypeTwoWall_def]
  exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2, _, _, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, rfl⟩

/-- **Region One** (`-a₂ + a₄ > 0` in `ampleCone bl1F1Fan`, `main.tex` line 2419). -/
def Bl1F1Region1 : Set (PicardReal bl1F1Fan) :=
  {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
    a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ 0 < -a₂ + a₄}

/-- **Region Two** (`-a₂ + a₄ < 0` and `-3a₂ + 4a₃ - 5a₄ < 0` in `ampleCone bl1F1Fan`, `main.tex`
line 2419). -/
def Bl1F1Region2 : Set (PicardReal bl1F1Fan) :=
  {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
    a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ -a₂ + a₄ < 0 ∧ -3 * a₂ + 4 * a₃ - 5 * a₄ < 0}

/-- **Section 7.1.6 (`main.tex` lines 2448–2455)**: in Region One, `D = 430 D₂ + 960 D₃ + 570 D₄`
and `D' = 430 D₂ + 955 D₃ + 570 D₄` lie off all walls (in distinct semi-chambers) on opposite sides
of `Z_{1,4}`, yet induce **equivalent** Hesselink stratifications (`AreRampleSITEquivalent`). -/
theorem bl1F1_Z1_4_redundant :
    let D := bl1F1Divisor (430 : ℤ) (960 : ℤ) (570 : ℤ)
    let D' := bl1F1Divisor (430 : ℤ) (955 : ℤ) (570 : ℤ)
    let hD : D ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    let hD' : D' ∈ ampleCone bl1F1Fan :=
      (bl1F1_mem_ampleCone_iff _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩
    D ∈ Bl1F1Region1 ∧ D' ∈ Bl1F1Region1 ∧
    (∃ S S', IsSemiChamber bl1F1Fan S ∧ IsSemiChamber bl1F1Fan S' ∧
      D ∈ S ∧ D' ∈ S' ∧ S ≠ S') ∧
    wallQuadraticForm bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
        (({4} : Finset (Fin 5)).image bl1F1Ray) D *
      wallQuadraticForm bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
        (({4} : Finset (Fin 5)).image bl1F1Ray) D' < 0 ∧
    AreRampleSITEquivalent bl1F1Fan isProjectiveToricFan_bl1F1Fan hD hD' := by
  intro D D' hD hD'
  obtain ⟨S, hS, hDS⟩ := bl1F1_not_on_any_wall_int 430 960 570
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide) (by decide)
  obtain ⟨S', hS', hD'S'⟩ := bl1F1_not_on_any_wall_int 430 955 570
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide) (by decide)
  have hq_neg (a₂ a₃ a₄ : ℝ) :
      wallQuadraticForm bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
          (({4} : Finset (Fin 5)).image bl1F1Ray) (bl1F1Divisor a₂ a₃ a₄) =
        -wallQuadraticForm bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray)
          (({1} : Finset (Fin 5)).image bl1F1Ray) (bl1F1Divisor a₂ a₃ a₄) := by
    simp only [wallQuadraticForm_apply]; ring
  have hopp : wallQuadraticForm bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
        (({4} : Finset (Fin 5)).image bl1F1Ray) D *
      wallQuadraticForm bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
        (({4} : Finset (Fin 5)).image bl1F1Ray) D' < 0 := by
    dsimp only [D, D']
    rw [hq_neg, hq_neg, bl1F1_wallQuadraticForm_4_1, bl1F1_wallQuadraticForm_4_1]
    norm_num
  exact ⟨⟨430, 960, 570, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨430, 955, 570, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨S, S', hS, hS', hDS, hD'S',
      distinct_semiChamber_of_opposite_typeTwo_sign hS hS' hDS hD'S'
        isTypeTwoWallPair_bl1F1_1_4 hopp⟩,
    hopp,
    bl1F1_areRampleSITEquivalent_of_bucket hD hD' f1ChamberReps (by decide) f1ChamberBucket
      (by decide)
      (f1ChamberBucket_worstCochar hD (by decide) (by decide) (by decide) (by decide))
      (f1ChamberBucket_worstCochar hD' (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)⟩

private lemma bl1F1_state_lt_iff_of_equiv {D D' : PicardReal bl1F1Fan}
    (hD : D ∈ ampleCone bl1F1Fan) (hD' : D' ∈ ampleCone bl1F1Fan)
    (heq : AreRampleSITEquivalent bl1F1Fan isProjectiveToricFan_bl1F1Fan hD hD')
    {S₁ S₂ : Finset bl1F1Fan.Ray} (hS₁ : S₁ ∈ unstableStateFinset bl1F1Fan)
    (hS₂ : S₂ ∈ unstableStateFinset bl1F1Fan) :
    ‖rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan D hD hS₁‖ <
        ‖rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan D hD hS₂‖ ↔
      ‖rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan D' hD' hS₁‖ <
        ‖rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan D' hD' hS₂‖ := by
  let _ : TopologicalSpace (bl1F1Fan.Ray → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ bl1F1Fan.Ray
  obtain ⟨Ψ, hΨ_str, hΨ_lt⟩ := areRampleSITEquivalent_iff.mp heq
  let v₁ : rAmpleFinset bl1F1Fan isProjectiveToricFan_bl1F1Fan D hD :=
    ⟨_, mem_rAmpleFinset_iff.mpr ⟨S₁, hS₁, rfl⟩⟩
  let v₂ : rAmpleFinset bl1F1Fan isProjectiveToricFan_bl1F1Fan D hD :=
    ⟨_, mem_rAmpleFinset_iff.mpr ⟨S₂, hS₂, rfl⟩⟩
  have himg (S : Finset bl1F1Fan.Ray) (hS : S ∈ unstableStateFinset bl1F1Fan) :
      let v : rAmpleFinset bl1F1Fan isProjectiveToricFan_bl1F1Fan D hD :=
        ⟨_, mem_rAmpleFinset_iff.mpr ⟨S, hS, rfl⟩⟩
      Ψ (some v) = some ⟨rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan D' hD' hS,
        mem_rAmpleFinset_iff.mpr ⟨S, hS, rfl⟩⟩ := by
    intro v
    have hx := stateIndicator_mem_coxIrrelevantLocus_iff.mpr hS
    have hx_in : stateIndicator S ∈
        (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan D hD).stratum
          (some v) := by
      rw [rAmpleHesselinkStratification_stratum_some, mem_rAmpleStratum_iff]
      exact ⟨hx, rAmpleWorstCochar_eq_rAmpleStateWorstCochar isProjectiveToricFan_bl1F1Fan hD hx
        hS (pointState_stateIndicator S)⟩
    rw [← Stratification.preservesStrata_iff.mp hΨ_str (some v)] at hx_in
    rcases hΨv : Ψ (some v) with _ | u
    · rw [hΨv, rAmpleHesselinkStratification_stratum_none] at hx_in; exact (hx_in hx).elim
    · rw [hΨv, rAmpleHesselinkStratification_stratum_some, mem_rAmpleStratum_iff] at hx_in
      obtain ⟨hx', hu_eq⟩ := hx_in
      rw [rAmpleWorstCochar_eq_rAmpleStateWorstCochar isProjectiveToricFan_bl1F1Fan hD' hx' hS
        (pointState_stateIndicator S)] at hu_eq
      exact congrArg some (Subtype.ext hu_eq.symm)
  have hord := hΨ_lt (some v₂) (some v₁)
  rw [himg S₁ hS₁, himg S₂ hS₂, rAmpleHesselinkStratification_lt_apply,
    rAmpleHesselinkStratification_lt_apply, rAmpleStrataLt_some_some,
    rAmpleStrataLt_some_some] at hord
  exact hord.symm

/-- **Claim 7.1 (`\label{claim}`, `main.tex` lines 2420–2447)**:
1. **Case (1) — Region Two**: no two ample divisors `D, D' ∈ Bl1F1Region2` on opposite sides of
   `Z_{1,4}` induce equivalent stratifications.
2. **Case (2) — Region One vs Region Two**: any `D ∈ Bl1F1Region1` and `D' ∈ Bl1F1Region2` undergo
   a **type-one variation** (`HasTypeOneVariation`), hence never induce equivalent stratifications.
3. **Region One existence**: there exist `D, D' ∈ Bl1F1Region1` off all walls and on opposite sides
   of `Z_{1,4}` that induce equivalent stratifications (`bl1F1_Z1_4_redundant`). -/
theorem bl1F1_claim_7_1 :
    (∀ {D D' : PicardReal bl1F1Fan} (hD : D ∈ ampleCone bl1F1Fan)
      (hD' : D' ∈ ampleCone bl1F1Fan),
      D ∈ Bl1F1Region2 → D' ∈ Bl1F1Region2 →
      wallQuadraticForm bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
          (({4} : Finset (Fin 5)).image bl1F1Ray) D *
        wallQuadraticForm bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)
          (({4} : Finset (Fin 5)).image bl1F1Ray) D' < 0 →
      ¬ AreRampleSITEquivalent bl1F1Fan isProjectiveToricFan_bl1F1Fan hD hD') ∧
    (∀ {D D' : PicardReal bl1F1Fan} (hD : D ∈ ampleCone bl1F1Fan)
      (hD' : D' ∈ ampleCone bl1F1Fan),
      D ∈ Bl1F1Region1 → D' ∈ Bl1F1Region2 →
      @Stratification.HasTypeOneVariation (bl1F1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ bl1F1Fan.Ray) _ _
        (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan D' hD')
        (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan D hD) ∧
      ¬ AreRampleSITEquivalent bl1F1Fan isProjectiveToricFan_bl1F1Fan hD hD') := by
  have hS_emp : (∅ : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan := by
    simpa only [Finset.image_empty] using bl1F1_mem_unstable_image (Z := ∅) (by decide)
  have hS1 : ({bl1F1Ray 1} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan := by
    simpa only [Finset.image_singleton] using bl1F1_mem_unstable_image (Z := {1}) (by decide)
  have hS4 : ({bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan := by
    simpa only [Finset.image_singleton] using bl1F1_mem_unstable_image (Z := {4}) (by decide)
  refine ⟨fun {D D'} hD hD' hR2 hR2' hopp heq ↦ ?_, fun {D D'} hD hD' hR1 hR2' ↦ ?_⟩
  · obtain ⟨a₂, a₃, a₄, rfl, _, _, _, ha1, ha4⟩ := hR2
    obtain ⟨b₂, b₃, b₄, rfl, _, _, _, hb1, hb4⟩ := hR2'
    have hiff := bl1F1_state_lt_iff_of_equiv hD hD' heq hS1 hS4
    rw [bl1F1_worstCochar_1 hD, ite_neg_eq (by linarith),
      bl1F1_worstCochar_4 hD, ite_neg_eq (by linarith),
      bl1F1_worstCochar_1 hD', ite_neg_eq (by linarith),
      bl1F1_worstCochar_4 hD', ite_neg_eq (by linarith)] at hiff
    rw [wallQuadraticForm_apply, wallQuadraticForm_apply,
      ← norm_neg (orthProj (toricStateSubspace bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray)) _),
      ← norm_neg (orthProj (toricStateSubspace bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray)) _),
      ← norm_neg (orthProj (toricStateSubspace bl1F1Fan (({1} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor b₂ b₃ b₄))),
      ← norm_neg (orthProj (toricStateSubspace bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor b₂ b₃ b₄))),
      bl1F1_neg_orthProj_eq_projVec' (by decide), bl1F1_neg_orthProj_eq_projVec' (by decide),
      bl1F1_neg_orthProj_eq_projVec' (by decide),
      bl1F1_neg_orthProj_eq_projVec' (by decide)] at hopp
    have hn1a := norm_nonneg (bl1F1ProjVec {1} a₂ a₃ a₄)
    have hn4a := norm_nonneg (bl1F1ProjVec {4} a₂ a₃ a₄)
    have hn1b := norm_nonneg (bl1F1ProjVec {1} b₂ b₃ b₄)
    have hn4b := norm_nonneg (bl1F1ProjVec {4} b₂ b₃ b₄)
    by_cases hlt : ‖bl1F1ProjVec {1} a₂ a₃ a₄‖ < ‖bl1F1ProjVec {4} a₂ a₃ a₄‖
    · have hlt' := hiff.mp hlt
      have hsq1 : ‖bl1F1ProjVec {1} a₂ a₃ a₄‖ ^ 2 < ‖bl1F1ProjVec {4} a₂ a₃ a₄‖ ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg hn1a, abs_of_nonneg hn4a])
      have hsq2 : ‖bl1F1ProjVec {1} b₂ b₃ b₄‖ ^ 2 < ‖bl1F1ProjVec {4} b₂ b₃ b₄‖ ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg hn1b, abs_of_nonneg hn4b])
      linarith [hopp, mul_pos_of_neg_of_neg (sub_neg.mpr hsq1) (sub_neg.mpr hsq2)]
    · have hge : ‖bl1F1ProjVec {4} a₂ a₃ a₄‖ ≤ ‖bl1F1ProjVec {1} a₂ a₃ a₄‖ := not_lt.mp hlt
      have hge' : ‖bl1F1ProjVec {4} b₂ b₃ b₄‖ ≤ ‖bl1F1ProjVec {1} b₂ b₃ b₄‖ :=
        not_lt.mp fun hlt' ↦ hlt (hiff.mpr hlt')
      have hsq1 : ‖bl1F1ProjVec {4} a₂ a₃ a₄‖ ^ 2 ≤ ‖bl1F1ProjVec {1} a₂ a₃ a₄‖ ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg hn4a, abs_of_nonneg hn1a])
      have hsq2 : ‖bl1F1ProjVec {4} b₂ b₃ b₄‖ ^ 2 ≤ ‖bl1F1ProjVec {1} b₂ b₃ b₄‖ ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg hn4b, abs_of_nonneg hn1b])
      linarith [hopp, mul_nonneg (sub_nonneg.mpr hsq1) (sub_nonneg.mpr hsq2)]
  · obtain ⟨a₂, a₃, a₄, rfl, _, _, _, ha1⟩ := hR1
    obtain ⟨b₂, b₃, b₄, rfl, _, _, _, hb1, _⟩ := hR2'
    have ht1 : @Stratification.HasTypeOneVariation (bl1F1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ bl1F1Fan.Ray) _ _
        (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor b₂ b₃ b₄) hD')
        (rAmpleHesselinkStratification bl1F1Fan isProjectiveToricFan_bl1F1Fan
          (bl1F1Divisor a₂ a₃ a₄) hD) := by
      refine hasTypeOneVariation_of_stateWorstCochar_ne_eq isProjectiveToricFan_bl1F1Fan hD' hD
        hS_emp hS1 ?_ ?_
      · rw [bl1F1_worstCochar_empty hD', bl1F1_worstCochar_1 hD', ite_neg_eq (by linarith)]
        intro heq
        have hc := congrArg (fun v : OneParamEuclidean bl1F1Fan ↦ v.1.ofLp (bl1F1Ray 1)) heq
        dsimp only at hc
        rw [bl1F1ProjVec_coord_p (by decide), bl1F1ProjVec_coord_p (by decide)] at hc
        norm_num [pC60Z, pC60, pMat5, pVec3] at hc
        linarith
      · rw [bl1F1_worstCochar_empty hD, bl1F1_worstCochar_1 hD, ite_pos_eq (by linarith)]
    refine ⟨ht1, fun heq ↦ ?_⟩
    let _ : TopologicalSpace (bl1F1Fan.Ray → ℂ) :=
      AlgebraicGeometry.affineZariskiTopology ℂ bl1F1Fan.Ray
    obtain ⟨Ψ, hΨ, -⟩ := (areRampleSITEquivalent_iff.mp heq).symm
    exact ht1 ⟨Ψ, hΨ⟩

end RedundantTypeTwoWalls

/-! ### 3. Primitive-Relation Counterexample on `C = {ρ₀, ρ₃}` (§7.1.7) -/

section PrimitiveRelationCounterexample

/-- The primitive collection `C = {ρ₀, ρ₃}` of `bl1F1Fan` (`main.tex` line 2462). -/
noncomputable def bl1F1C03 : Finset bl1F1Fan.Ray := {bl1F1Ray 0, bl1F1Ray 3}

/-- `bl1F1C03 = {ρ₀, ρ₃}` is a primitive collection of `bl1F1Fan`. -/
theorem isPrimitiveCollection_bl1F1C03 : bl1F1Fan.IsPrimitiveCollection bl1F1C03 := by
  obtain ⟨C, hC, hdisj⟩ := mem_unstableStateFinset_iff.mp
    (bl1F1_mem_unstable_image (Z := {1, 2, 4}) (by decide))
  have hsub : C ⊆ bl1F1C03 := fun ρ hρ ↦ by
    obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
    change bl1F1Ray k ∈ C at hρ
    have hnot : k ∉ ({1, 2, 4} : Finset (Fin 5)) := fun hk ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ hk) hρ
    change bl1F1Ray k ∈ bl1F1C03
    simp only [bl1F1C03, Finset.mem_insert, Finset.mem_singleton, bl1F1Ray_injective.eq_iff]
    fin_cases k <;> simp_all
  by_cases heq : C = bl1F1C03
  · exact heq ▸ hC
  · exfalso
    have hss : C ⊂ bl1F1C03 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
    have _ : Nonempty bl1F1Fan.Ray := ⟨bl1F1Ray 0⟩
    have hlt2 : C.card < 2 :=
      (Finset.card_lt_card hss).trans_le ((Finset.card_insert_le _ _).trans_eq (by simp))
    obtain ⟨ρ, hCρ⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : C.card ≤ 1)
    rcases Finset.subset_singleton_iff.mp hCρ with rfl | rfl
    · exact ((bl1F1Fan.isPrimitiveCollection_def ∅).mp hC).1
        ⟨(bl1F1Ray 0).toCone.1, (bl1F1Ray 0).toCone.2,
          fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · exact ((bl1F1Fan.isPrimitiveCollection_def {ρ}).mp hC).1
        ⟨ρ.toCone.1, ρ.toCone.2, fun _ h ↦ Finset.mem_singleton.mp h ▸ le_rfl⟩

/-- **Section 7.1.7 (`main.tex` lines 2462–2463)**: since `u_{ρ₀} + u_{ρ₃} = (1, 0) + (-1, 1) =
(0, 1) = u_{ρ₁}`, the primitive relation of `C = {ρ₀, ρ₃}` is `(1, -1, 0, 1, 0)`. -/
theorem primitiveRelation_bl1F1C03 (k : Fin 5) :
    primitiveRelation bl1F1Fan isComplete_bl1F1Fan isSimplicial_bl1F1Fan
      bl1F1C03 (bl1F1Ray k) = (![1, -1, 0, 1, 0] : Fin 5 → ℚ) k := by
  have h03_ne : bl1F1Ray 0 ≠ bl1F1Ray 3 := bl1F1Ray_injective.ne (by decide)
  have hsum_u : sumRayGenerators bl1F1Fan bl1F1C03 = bl1F1Fan.rayGenerator (bl1F1Ray 1) := by
    rw [bl1F1C03, sumRayGenerators_def, Finset.sum_pair h03_ne, bl1F1Fan_rayGenerator,
      bl1F1Fan_rayGenerator, bl1F1Fan_rayGenerator]
    ext j; fin_cases j <;> decide
  have hleast : leastConeOfPoint bl1F1Fan isComplete_bl1F1Fan
      (intCastVec (sumRayGenerators bl1F1Fan bl1F1C03)) = (bl1F1Ray 1).toCone := by
    rw [hsum_u]
    have hle := (leastConeOfPoint_le_iff bl1F1Fan isComplete_bl1F1Fan
      (intCastVec (bl1F1Fan.rayGenerator (bl1F1Ray 1))) (bl1F1Ray 1).toCone).mpr
      (bl1F1Fan.rayGenerator_mem_of_le le_rfl)
    refine le_antisymm hle ?_
    have hne_bot : (leastConeOfPoint bl1F1Fan isComplete_bl1F1Fan
        (intCastVec (bl1F1Fan.rayGenerator (bl1F1Ray 1)))).1 ≠ ⊥ := fun hbot ↦ by
      have hmem := mem_leastConeOfPoint bl1F1Fan isComplete_bl1F1Fan
        (intCastVec (bl1F1Fan.rayGenerator (bl1F1Ray 1)))
      rw [hbot, Submodule.mem_bot] at hmem
      have h1' := congrFun hmem 1
      have hr1 : bl1F1Rays 1 1 = 1 := by decide
      rw [bl1F1Fan_rayGenerator] at h1'; simp [intCastVec_apply, hr1] at h1'
    obtain ⟨ν, hν⟩ := bl1F1Fan.exists_ray_le_of_ne_bot _ hne_bot
    have hν_eq : ν = bl1F1Ray 1 := by
      have hm := (bl1F1Fan.mem_coneRayFinset _ _).mpr (hν.trans hle)
      rw [bl1F1Fan.coneRayFinset_toCone] at hm; exact Finset.mem_singleton.mp hm
    exact hν_eq ▸ hν
  have hb_eq : simplicialConeRatCoeff bl1F1Fan isComplete_bl1F1Fan isSimplicial_bl1F1Fan
      (sumRayGenerators bl1F1Fan bl1F1C03) =
      fun ν ↦ if ν = bl1F1Ray 1 then 1 else 0 := by
    classical
    refine (simplicialConeRatCoeff_unique bl1F1Fan isComplete_bl1F1Fan isSimplicial_bl1F1Fan
      (sumRayGenerators bl1F1Fan bl1F1C03)
      (fun ν hν ↦ by
        rw [hleast] at hν; simp [show ν ≠ bl1F1Ray 1 from fun h ↦ hν (h ▸ le_rfl)]) ?_).symm
    rw [hsum_u, Finset.sum_eq_single (bl1F1Ray 1)]
    · simp
    · intro ν _ hν; simp [hν]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [primitiveRelation_eq_indicator_sub, hb_eq]
  simp only [bl1F1C03, Finset.mem_insert, Finset.mem_singleton, bl1F1Ray_injective.eq_iff]
  fin_cases k <;> norm_num

/-- **Section 7.1.7 (`main.tex` lines 2463–2468)**: for every ample divisor
`D = a₂ D₂ + a₃ D₃ + a₄ D₄ ∈ ampleCone bl1F1Fan`, the unique Corollary 5.32 vector `λ_C` whose
stratum closure is `V(x₀, x₃)` equals `bl1F1ProjVec {2} a₂ a₃ a₄ = -Proj_{W_2} χ_D^*`, with
explicit coordinates `(-1/3*a₃, 1/3*a₄, 0, -2/3*a₃ + 1/3*a₄, 1/3*a₃ - 1/3*a₄)`. -/
theorem rAmplePrimCollectionWorstCochar_bl1F1C03 {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan) :
    rAmplePrimCollectionWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
        (bl1F1Divisor a₂ a₃ a₄) hD isPrimitiveCollection_bl1F1C03 =
      bl1F1ProjVec {2} a₂ a₃ a₄ ∧
    ∀ k : Fin 5, (bl1F1ProjVec {2} a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
      (![-1 / 3 * a₃, 1 / 3 * a₄, 0, -2 / 3 * a₃ + 1 / 3 * a₄, 1 / 3 * a₃ - 1 / 3 * a₄] :
        Fin 5 → ℝ) k := by
  classical
  let S₀ : Finset bl1F1Fan.Ray := {bl1F1Ray 1, bl1F1Ray 2, bl1F1Ray 4}
  have hS₀_eq : Finset.univ \ bl1F1C03 = S₀ := by
    ext ρ; obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
    change bl1F1Ray k ∈ Finset.univ \ bl1F1C03 ↔ bl1F1Ray k ∈ S₀
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, bl1F1C03, S₀, Finset.mem_insert,
      Finset.mem_singleton, bl1F1Ray_injective.eq_iff]
    fin_cases k <;> decide
  have hS₀ : S₀ ∈ unstableStateFinset bl1F1Fan :=
    hS₀_eq ▸ mem_unstableStateFinset_iff.mpr
      ⟨bl1F1C03, isPrimitiveCollection_bl1F1C03, Finset.sdiff_disjoint⟩
  have hwS₀ : rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
      (bl1F1Divisor a₂ a₃ a₄) hD hS₀ = bl1F1ProjVec {2} a₂ a₃ a₄ :=
    bl1F1_worstCochar_2_group hD (Or.inr (Or.inr (Or.inr rfl))) hS₀
  let v₂ := bl1F1ProjVec {2} a₂ a₃ a₄
  have hv₂_fin : v₂ ∈ rAmpleFinset bl1F1Fan isProjectiveToricFan_bl1F1Fan
      (bl1F1Divisor a₂ a₃ a₄) hD :=
    mem_rAmpleFinset_iff.mpr ⟨S₀, hS₀, hwS₀⟩
  have hsub_state : stateStratum S₀ ⊆ rAmpleStratum bl1F1Fan isProjectiveToricFan_bl1F1Fan
      (bl1F1Divisor a₂ a₃ a₄) hD v₂ := fun y hy ↦ by
    have hSy := mem_stateStratum_iff.mp hy
    have hyZ := mem_coxIrrelevantLocus_iff_pointState_mem.mpr (hSy ▸ hS₀)
    exact mem_rAmpleStratum_iff.mpr
      ⟨hyZ, (rAmpleWorstCochar_eq_rAmpleStateWorstCochar isProjectiveToricFan_bl1F1Fan hD hyZ
        hS₀ hSy).trans hwS₀⟩
  have hsub_prim : primitiveCollectionLocus bl1F1Fan bl1F1C03 ⊆
      @closure (bl1F1Fan.Ray → ℂ) (affineZariskiTopology ℂ bl1F1Fan.Ray)
        (rAmpleStratum bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD v₂) := by
    have hcl_sub := @closure_mono (bl1F1Fan.Ray → ℂ) (affineZariskiTopology ℂ bl1F1Fan.Ray) _ _
      hsub_state
    rw [closure_affineZariski_stateStratum S₀,
      show Finset.univ \ S₀ = bl1F1C03 by rw [← hS₀_eq]; ext ρ; simp,
      ← primitiveCollectionLocus_eq_coordZeroLocus] at hcl_sub
    exact hcl_sub
  obtain ⟨-, -, -, S', -, ⟨C', hC', hC'sub⟩, -, hcl_eq, -⟩ :=
    toric_quotient_strata isProjectiveToricFan_bl1F1Fan hD hv₂_fin
  have hsub_prim' : @closure (bl1F1Fan.Ray → ℂ) (affineZariskiTopology ℂ bl1F1Fan.Ray)
      (rAmpleStratum bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD v₂) ⊆
      primitiveCollectionLocus bl1F1Fan C' := by
    rw [hcl_eq, primitiveCollectionLocus_eq_coordZeroLocus]
    exact fun _ hx ↦ mem_coordZeroLocus_iff.mpr fun ρ hρ ↦
      mem_coordZeroLocus_iff.mp hx ρ (hC'sub hρ)
  have hCC' : bl1F1C03 = C' := by_contra fun hne ↦
    not_subset_primitiveCollectionLocus_of_ne isPrimitiveCollection_bl1F1C03 hC' hne
      (hsub_prim.trans hsub_prim')
  have hcl_v₂ : @closure (bl1F1Fan.Ray → ℂ) (affineZariskiTopology ℂ bl1F1Fan.Ray)
      (rAmpleStratum bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD v₂) =
      primitiveCollectionLocus bl1F1Fan bl1F1C03 :=
    Set.Subset.antisymm (hCC' ▸ hsub_prim') hsub_prim
  refine ⟨((closure_strata_primitive_collection isProjectiveToricFan_bl1F1Fan hD
      isPrimitiveCollection_bl1F1C03).unique
      ⟨hv₂_fin, hcl_v₂⟩
      ⟨rAmplePrimCollectionWorstCochar_mem_rAmpleFinset isProjectiveToricFan_bl1F1Fan hD
          isPrimitiveCollection_bl1F1C03,
        closure_rAmpleStratum_primCollectionWorstCochar isProjectiveToricFan_bl1F1Fan hD
          isPrimitiveCollection_bl1F1C03⟩).symm,
    fun k ↦ ?_⟩
  rw [bl1F1ProjVec_coord_p (by decide)]
  fin_cases k <;> norm_num [pC60Z, pC60, pMat5, pVec3]; ring

/-- **Section 7.1.7 (`main.tex` line 2468)**: for **every** ample divisor `D ∈ ampleCone bl1F1Fan`
and **every** real scalar `c : ℝ` (in particular every `c > 0`), `-λ_C` for `C = {ρ₀, ρ₃}` is
**not** equal to `c` times the primitive relation `(1, -1, 0, 1, 0)` of `C`. -/
theorem bl1F1C03_not_smul_primitiveRelation {D : PicardReal bl1F1Fan}
    (hD : D ∈ ampleCone bl1F1Fan) (c : ℝ) :
    ∃ ρ : bl1F1Fan.Ray,
      -(rAmplePrimCollectionWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan D hD
          isPrimitiveCollection_bl1F1C03).1.ofLp ρ ≠
        c * (primitiveRelation bl1F1Fan isComplete_bl1F1Fan isSimplicial_bl1F1Fan bl1F1C03 ρ : ℝ) :=
  by
  obtain ⟨⟨a₂, a₃, a₄⟩, rfl⟩ := bl1F1Divisor_surjective D
  obtain ⟨_, ha2, _⟩ := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hD
  obtain ⟨heq, hcoord⟩ := rAmplePrimCollectionWorstCochar_bl1F1C03 hD
  refine ⟨bl1F1Ray 4, ?_⟩
  rw [heq, hcoord 4, primitiveRelation_bl1F1C03 4]
  norm_num
  linarith

/-- **Section 7.1.7 (`main.tex` lines 2460–2468)**: the primitive-collection worst cocharacter
`λ_C` on the smooth projective toric surface `Bl₁(𝔽₁)` depends on the choice of ample divisor
`D ∈ ampleCone bl1F1Fan`, even up to arbitrary real scaling. -/
theorem bl1F1C03_worstCochar_depends_on_divisor :
    ∃ (D₁ D₂ : PicardReal bl1F1Fan) (hD₁ : D₁ ∈ ampleCone bl1F1Fan)
      (hD₂ : D₂ ∈ ampleCone bl1F1Fan),
      ∀ c : ℝ,
        rAmplePrimCollectionWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan D₁ hD₁
            isPrimitiveCollection_bl1F1C03 ≠
          c • rAmplePrimCollectionWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan D₂ hD₂
            isPrimitiveCollection_bl1F1C03 := by
  have hD₁ : bl1F1Divisor 2 2 1 ∈ ampleCone bl1F1Fan :=
    (bl1F1_mem_ampleCone_iff 2 2 1).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hD₂ : bl1F1Divisor 3 3 1 ∈ ampleCone bl1F1Fan :=
    (bl1F1_mem_ampleCone_iff 3 3 1).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  refine ⟨bl1F1Divisor 2 2 1, bl1F1Divisor 3 3 1, hD₁, hD₂, fun c heq ↦ ?_⟩
  obtain ⟨h1, hc1⟩ := rAmplePrimCollectionWorstCochar_bl1F1C03 hD₁
  obtain ⟨h2, hc2⟩ := rAmplePrimCollectionWorstCochar_bl1F1C03 hD₂
  rw [h1, h2] at heq
  have hk0 := congrArg (fun v : OneParamEuclidean bl1F1Fan ↦ v.1.ofLp (bl1F1Ray 0)) heq
  have hk1 := congrArg (fun v : OneParamEuclidean bl1F1Fan ↦ v.1.ofLp (bl1F1Ray 1)) heq
  change (bl1F1ProjVec {2} 2 2 1).1.ofLp (bl1F1Ray 0) =
    c * (bl1F1ProjVec {2} 3 3 1).1.ofLp (bl1F1Ray 0) at hk0
  change (bl1F1ProjVec {2} 2 2 1).1.ofLp (bl1F1Ray 1) =
    c * (bl1F1ProjVec {2} 3 3 1).1.ofLp (bl1F1Ray 1) at hk1
  rw [hc1 0, hc2 0] at hk0
  rw [hc1 1, hc2 1] at hk1
  norm_num at hk0 hk1
  linarith

end PrimitiveRelationCounterexample

end Papers.arxiv_2102_02686
