module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Sophie Stevens, "Attaining
   the Exponent 5/4 for the Sum-Product Problem in Finite Fields", arXiv:2103.08252,
   https://arxiv.org/abs/2103.08252, DOI: https://doi.org/10.1093/imrn/rnab338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Trilinear Multiplicative–Additive Energy Bound (`arxiv-2103.08252`, Lemma 6)

This module formalizes **Lemma 6 (``, the Koh–Mirzaei–Pham–Shen trilinear
`x * (y + z)` energy bound)** from Section 3.1 of Mohammadi and Stevens
(*Attaining the exponent `5/4` for the sum-product problem in finite fields*, `arXiv:2103.08252`):

1. **Trilinear multiplicative–additive energy (`trilinearMulAddEnergyFinset`,
   `trilinearMulAddEnergy`)**: for finite subsets `X, Y, Z` of a commutative ring `R`,
   counts 6-tuples `((x₁, y₁, z₁), (x₂, y₂, z₂)) ∈ (X ×ˢ Y ×ˢ Z)²` satisfying
   `x₁ * (y₁ + z₁) = x₂ * (y₂ + z₂)`, together with symmetry in `(Y, Z)`, monotonicity,
   diagonal and trivial cardinality bounds, and degenerate fourth-power growth at `X = {0}`.
2. **Affine 3D point–plane incidence reduction and Lemma 6
   (`exists_const_trilinearMulAddEnergy_le_charP`,
   `exists_const_trilinearMulAddEnergy_le_zmod`,
   `exists_const_trilinearMulAddEnergy_le_charZero`)**: for `X, Y, Z ⊆ F` with `0 ∉ X` over
   any field `F` of characteristic `p` (satisfying `#X * #Y * #Z ≤ C₀ * p ^ 2` when `p ≠ 0`, and
   with no cardinality restriction when `p = 0`), `trilinearMulAddEnergy X Y Z` is bounded by
   `C * ((#X * #Y * #Z) ^ (3 / 2) + max #X (min #Y #Z) * (#X * #Y * #Z))`.
   By embedding `(x₁, y₂, z₁) ↦ (x₁, y₂, x₁ * z₁)` as points and
   `(x₂, y₁, z₂) ↦ (-y₁, x₂, x₂ * z₂)` as planes in `Projectivization.affinePlaneIncidences`,
   the bound holds in **arbitrary** characteristic (including `p = 2` and `p = 0`) and allows
   `0 ∈ Y` and `0 ∈ Z`, while `not_exists_const_trilinearMulAddEnergy_le_without_zero_notMem`
   certifies that `0 ∉ X` cannot be omitted.
3. **Concrete non-vacuity witnesses (`witness_trilinearMulAddEnergy_zmod5`,
   `witness_trilinearMulAddEnergy_rat`)**: active witnesses on `ZMod 5` and `ℚ` with
   `0 ∈ Y` and strictly positive energy.

## Main declarations

- `trilinearMulAddEnergyFinset`, `trilinearMulAddEnergyFinset_def`,
  `mem_trilinearMulAddEnergyFinset`, `trilinearMulAddEnergyFinset_empty_left`,
  `trilinearMulAddEnergyFinset_empty_mid`, `trilinearMulAddEnergyFinset_empty_right`.
- `trilinearMulAddEnergy`, `trilinearMulAddEnergy_def`,
  `trilinearMulAddEnergy_empty_left`, `trilinearMulAddEnergy_empty_mid`,
  `trilinearMulAddEnergy_empty_right`, `trilinearMulAddEnergy_comm_yz`,
  `trilinearMulAddEnergy_mono`, `card_mul_le_trilinearMulAddEnergy`,
  `trilinearMulAddEnergy_pos`, `trilinearMulAddEnergy_le_sq_card_mul`,
  `trilinearMulAddEnergy_singleton_zero_left`,
  `trilinearMulAddEnergy_le_sq_mul_sq_mul`.
- `exists_const_trilinearMulAddEnergy_le_charP`,
  `exists_const_trilinearMulAddEnergy_le_zmod`,
  `exists_const_trilinearMulAddEnergy_le_charZero`: **Lemma 6** (``).
- `not_exists_const_trilinearMulAddEnergy_le_without_zero_notMem`: sharpness of
  `(0 : F) ∉ X`.
- `witness_trilinearMulAddEnergy_zmod5`, `witness_trilinearMulAddEnergy_rat`:
  non-vacuity witnesses on `ZMod 5` and `ℚ`.

## Source correspondence

- `main.tex`, Lemma 6 (``, lines 211–220):
  `trilinearMulAddEnergyFinset`, `trilinearMulAddEnergy`,
  `exists_const_trilinearMulAddEnergy_le_charP`,
  `exists_const_trilinearMulAddEnergy_le_zmod`,
  `exists_const_trilinearMulAddEnergy_le_charZero`.

## Formalization notes

None required for soundness. In `main.tex` Lemma 6 assumes `\mathrm{char}(\mathbb{F}) \neq 2` and
`X, Y, Z \subseteq \mathbb{F}^*`; the affine incidence pairing `(x₁, y₂, x₁ z₁)` against
`(-y₁, x₂, x₂ z₂)` avoids dividing by `2` or by elements of `Y` and `Z`, generalizing Lemma 6 to
arbitrary characteristic (including `p = 2` and `p = 0`) and arbitrary `Y, Z ⊆ F` assuming only
`0 ∉ X` (which is already implied by `X ⊆ F^*` and is sharp).
-/

@[expose] public section

namespace Papers.arxiv_2103_08252

open Finset Real

/-! ### 1. Trilinear `x * (y + z)` energy finset and basic combinatorics -/

section Defs

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Finset of 6-tuples `((x₁, y₁, z₁), (x₂, y₂, z₂)) ∈ (X ×ˢ Y ×ˢ Z) ×ˢ (X ×ˢ Y ×ˢ Z)`
satisfying `x₁ * (y₁ + z₁) = x₂ * (y₂ + z₂)`. -/
def trilinearMulAddEnergyFinset (X Y Z : Finset R) : Finset ((R × R × R) × (R × R × R)) :=
  ((X ×ˢ Y ×ˢ Z) ×ˢ (X ×ˢ Y ×ˢ Z)).filter fun t ↦
    t.1.1 * (t.1.2.1 + t.1.2.2) = t.2.1 * (t.2.2.1 + t.2.2.2)

/-- Unfolding identity for `Finset.trilinearMulAddEnergyFinset`. -/
lemma trilinearMulAddEnergyFinset_def (X Y Z : Finset R) :
    trilinearMulAddEnergyFinset X Y Z =
      ((X ×ˢ Y ×ˢ Z) ×ˢ (X ×ˢ Y ×ˢ Z)).filter fun t ↦
        t.1.1 * (t.1.2.1 + t.1.2.2) = t.2.1 * (t.2.2.1 + t.2.2.2) := rfl

/-- Membership characterization for `Finset.trilinearMulAddEnergyFinset`. -/
@[simp]
lemma mem_trilinearMulAddEnergyFinset {X Y Z : Finset R} {t : (R × R × R) × (R × R × R)} :
    t ∈ trilinearMulAddEnergyFinset X Y Z ↔
      (t.1.1 ∈ X ∧ t.1.2.1 ∈ Y ∧ t.1.2.2 ∈ Z) ∧
        (t.2.1 ∈ X ∧ t.2.2.1 ∈ Y ∧ t.2.2.2 ∈ Z) ∧
        t.1.1 * (t.1.2.1 + t.1.2.2) = t.2.1 * (t.2.2.1 + t.2.2.2) := by
  simp [trilinearMulAddEnergyFinset_def, and_assoc]

@[simp] lemma trilinearMulAddEnergyFinset_empty_left (Y Z : Finset R) :
    trilinearMulAddEnergyFinset ∅ Y Z = ∅ := by simp [trilinearMulAddEnergyFinset_def]

@[simp] lemma trilinearMulAddEnergyFinset_empty_mid (X Z : Finset R) :
    trilinearMulAddEnergyFinset X ∅ Z = ∅ := by simp [trilinearMulAddEnergyFinset_def]

@[simp] lemma trilinearMulAddEnergyFinset_empty_right (X Y : Finset R) :
    trilinearMulAddEnergyFinset X Y ∅ = ∅ := by simp [trilinearMulAddEnergyFinset_def]

/-- Number of solutions to `x₁ * (y₁ + z₁) = x₂ * (y₂ + z₂)` in `(X ×ˢ Y ×ˢ Z)²`. -/
def trilinearMulAddEnergy (X Y Z : Finset R) : ℕ := #(trilinearMulAddEnergyFinset X Y Z)

/-- Unfolding identity for `Finset.trilinearMulAddEnergy`. -/
lemma trilinearMulAddEnergy_def (X Y Z : Finset R) :
    trilinearMulAddEnergy X Y Z = #(trilinearMulAddEnergyFinset X Y Z) := rfl

@[simp] lemma trilinearMulAddEnergy_empty_left (Y Z : Finset R) :
    trilinearMulAddEnergy ∅ Y Z = 0 := by simp [trilinearMulAddEnergy_def]

@[simp] lemma trilinearMulAddEnergy_empty_mid (X Z : Finset R) :
    trilinearMulAddEnergy X ∅ Z = 0 := by simp [trilinearMulAddEnergy_def]

@[simp] lemma trilinearMulAddEnergy_empty_right (X Y : Finset R) :
    trilinearMulAddEnergy X Y ∅ = 0 := by simp [trilinearMulAddEnergy_def]

/-- Symmetry of `Finset.trilinearMulAddEnergy X Y Z` in `(Y, Z)`. -/
lemma trilinearMulAddEnergy_comm_yz (X Y Z : Finset R) :
    trilinearMulAddEnergy X Y Z = trilinearMulAddEnergy X Z Y := by
  rw [trilinearMulAddEnergy_def, trilinearMulAddEnergy_def]
  refine card_bij
    (fun t _ ↦ ((t.1.1, t.1.2.2, t.1.2.1), (t.2.1, t.2.2.2, t.2.2.1)))
    (fun ⟨⟨x₁, y₁, z₁⟩, ⟨x₂, y₂, z₂⟩⟩ ht ↦ ?_)
    (fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ _ ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ _ h ↦ ?_)
    (fun ⟨⟨x₁, z₁, y₁⟩, ⟨x₂, z₂, y₂⟩⟩ ht ↦ ?_)
  · rw [mem_trilinearMulAddEnergyFinset] at ht ⊢
    exact ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ⟨ht.2.1.1, ht.2.1.2.2, ht.2.1.2.1⟩, by
      simpa [add_comm] using ht.2.2⟩
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl
  · rw [mem_trilinearMulAddEnergyFinset] at ht
    exact ⟨((x₁, y₁, z₁), (x₂, y₂, z₂)), mem_trilinearMulAddEnergyFinset.mpr
      ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ⟨ht.2.1.1, ht.2.1.2.2, ht.2.1.2.1⟩, by
        simpa [add_comm] using ht.2.2⟩, rfl⟩

/-- Monotonicity of `Finset.trilinearMulAddEnergy` under subset inclusion in all three arguments. -/
@[gcongr]
lemma trilinearMulAddEnergy_mono {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Finset R}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) (hZ : Z₁ ⊆ Z₂) :
    trilinearMulAddEnergy X₁ Y₁ Z₁ ≤ trilinearMulAddEnergy X₂ Y₂ Z₂ := by
  rw [trilinearMulAddEnergy_def, trilinearMulAddEnergy_def,
    trilinearMulAddEnergyFinset_def, trilinearMulAddEnergyFinset_def]
  exact card_le_card (filter_subset_filter _
    (product_subset_product (product_subset_product hX (product_subset_product hY hZ))
      (product_subset_product hX (product_subset_product hY hZ))))

/-- Diagonal lower bound `#X * #Y * #Z ≤ trilinearMulAddEnergy X Y Z` from pairs `(u, u)` with
`u ∈ X ×ˢ Y ×ˢ Z`. -/
theorem card_mul_le_trilinearMulAddEnergy (X Y Z : Finset R) :
    #X * #Y * #Z ≤ trilinearMulAddEnergy X Y Z := by
  rw [trilinearMulAddEnergy_def,
    show #X * #Y * #Z = #(X ×ˢ Y ×ˢ Z) by rw [card_product, card_product, Nat.mul_assoc]]
  refine card_le_card_of_injOn (fun u : R × R × R ↦ (u, u))
    (fun ⟨x, y, z⟩ hu ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
  simp only [mem_coe, mem_product] at hu
  exact mem_coe.mpr (mem_trilinearMulAddEnergyFinset.mpr
    ⟨⟨hu.1, hu.2.1, hu.2.2⟩, ⟨hu.1, hu.2.1, hu.2.2⟩, rfl⟩)

/-- Strict positivity of `Finset.trilinearMulAddEnergy X Y Z` when `X`, `Y`, `Z` are nonempty. -/
theorem trilinearMulAddEnergy_pos {X Y Z : Finset R}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty) :
    0 < trilinearMulAddEnergy X Y Z :=
  (Nat.mul_pos (Nat.mul_pos hX.card_pos hY.card_pos) hZ.card_pos).trans_le
    (card_mul_le_trilinearMulAddEnergy X Y Z)

/-- Trivial ambient product upper bound `trilinearMulAddEnergy X Y Z ≤ (#X * #Y * #Z) ^ 2`. -/
theorem trilinearMulAddEnergy_le_sq_card_mul (X Y Z : Finset R) :
    trilinearMulAddEnergy X Y Z ≤ (#X * #Y * #Z) ^ 2 := by
  rw [trilinearMulAddEnergy_def, trilinearMulAddEnergyFinset_def]
  exact (card_filter_le _ _).trans_eq (by simp only [card_product, sq]; ring)

/-- At `X = {0}`, every pair in `({0} ×ˢ Y ×ˢ Z)²` satisfies `0 * (y₁ + z₁) = 0 * (y₂ + z₂)`, so
`trilinearMulAddEnergy {0} Y Z = (#Y * #Z) ^ 2`. -/
@[simp] lemma trilinearMulAddEnergy_singleton_zero_left (Y Z : Finset R) :
    trilinearMulAddEnergy {0} Y Z = (#Y * #Z) ^ 2 := by
  rw [trilinearMulAddEnergy_def, trilinearMulAddEnergyFinset_def, filter_true_of_mem]
  · simp only [card_product, card_singleton, one_mul, sq]
  · intro t ht; simp only [mem_product, mem_singleton] at ht; simp [ht.1.1, ht.2.1]

end Defs

/-! ### 2. Affine point–plane incidence reduction -/

section IncidenceReduction

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * √x = x ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · calc
      x * √x = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [rpow_one, sqrt_eq_rpow]
      _ = x ^ (3 / 2 : ℝ) := by rw [← rpow_add hpos]; norm_num

variable {F : Type*} [Field F] [DecidableEq F]

/-- Fiber upper bound when `(0 : F) ∉ X`: fixing `(x₁, x₂, y₁, y₂, z₂)` uniquely determines `z₁`
from `x₁ * (y₁ + z₁) = x₂ * (y₂ + z₂)`, giving
`trilinearMulAddEnergy X Y Z ≤ #X ^ 2 * #Y ^ 2 * #Z`. -/
theorem trilinearMulAddEnergy_le_sq_mul_sq_mul {X Y Z : Finset F} (hX0 : (0 : F) ∉ X) :
    trilinearMulAddEnergy X Y Z ≤ #X ^ 2 * #Y ^ 2 * #Z := by
  rw [trilinearMulAddEnergy_def]
  have hcard : #((X ×ˢ X) ×ˢ (Y ×ˢ Y) ×ˢ Z) = #X ^ 2 * #Y ^ 2 * #Z := by
    simp only [card_product, sq]; ring
  rw [← hcard]
  refine card_le_card_of_injOn
    (fun t ↦ ((t.1.1, t.2.1), ((t.1.2.1, t.2.2.1), t.2.2.2)))
    (fun t ht ↦ ?_)
    (fun ⟨⟨x₁, y₁, z₁⟩, ⟨x₂, y₂, z₂⟩⟩ h₁ ⟨⟨x₁', y₁', z₁'⟩, ⟨x₂', y₂', z₂'⟩⟩ h₂ heq ↦ ?_)
  · simp only [mem_coe, mem_trilinearMulAddEnergyFinset, mem_product] at ht ⊢
    exact ⟨⟨ht.1.1, ht.2.1.1⟩, ⟨⟨ht.1.2.1, ht.2.1.2.1⟩, ht.2.1.2.2⟩⟩
  · simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩
    simp only [mem_coe, mem_trilinearMulAddEnergyFinset] at h₁ h₂
    have hx₁ : x₁ ≠ 0 := fun h0 ↦ hX0 (h0 ▸ h₁.1.1)
    have hz : y₁ + z₁ = y₁ + z₁' := mul_left_cancel₀ hx₁ (h₁.2.2.trans h₂.2.2.symm)
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (add_left_cancel hz))) rfl

/-- Embedding `trilinearMulAddEnergy X Y Z` into 3D affine point–plane incidences when `0 ∉ X` via
`(x₁, y₂, z₁) ↦ (x₁, y₂, x₁ * z₁)` and `(x₂, y₁, z₂) ↦ (-y₁, x₂, x₂ * z₂)`. -/
private lemma trilinearMulAddEnergy_eq_affinePlaneIncidences {X Y Z : Finset F}
    (hX0 : (0 : F) ∉ X) :
    let P := (X ×ˢ Y ×ˢ Z).image fun u ↦ (u.1, u.2.1, u.1 * u.2.2)
    let Q := (X ×ˢ Y ×ˢ Z).image fun v ↦ (-v.2.1, v.1, v.1 * v.2.2)
    #P = #X * #Y * #Z ∧ #Q = #X * #Y * #Z ∧
      Projectivization.affineMaxCollinear P ≤ max #X (max #Y #Z) ∧
      trilinearMulAddEnergy X Y Z = Projectivization.affinePlaneIncidences P Q := by
  intro P Q
  let f : F × F × F → F × F × F := fun u ↦ (u.1, u.2.1, u.1 * u.2.2)
  let g : F × F × F → F × F × F := fun v ↦ (-v.2.1, v.1, v.1 * v.2.2)
  have hf_inj : Set.InjOn f ((X ×ˢ Y ×ˢ Z : Finset (F × F × F)) : Set (F × F × F)) := by
    rintro ⟨x₁, y₂, z₁⟩ h₁ ⟨x₁', y₂', z₁'⟩ _ heq
    simp only [f, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, hmul⟩
    have hx₁ : x₁ ≠ 0 := fun h0 ↦ hX0 (h0 ▸ (mem_product.mp (mem_coe.mp h₁)).1)
    exact Prod.ext rfl (Prod.ext rfl (mul_left_cancel₀ hx₁ hmul))
  have hg_inj : Set.InjOn g ((X ×ˢ Y ×ˢ Z : Finset (F × F × F)) : Set (F × F × F)) := by
    rintro ⟨x₂, y₁, z₂⟩ h₁ ⟨x₂', y₁', z₂'⟩ _ heq
    simp only [g, Prod.mk.injEq, neg_inj] at heq
    rcases heq with ⟨rfl, rfl, hmul⟩
    have hx₂ : x₂ ≠ 0 := fun h0 ↦ hX0 (h0 ▸ (mem_product.mp (mem_coe.mp h₁)).1)
    exact Prod.ext rfl (Prod.ext rfl (mul_left_cancel₀ hx₂ hmul))
  have hPcard : #P = #X * #Y * #Z := by
    dsimp only [P]; rw [card_image_of_injOn hf_inj, card_product, card_product, Nat.mul_assoc]
  have hQcard : #Q = #X * #Y * #Z := by
    dsimp only [Q]; rw [card_image_of_injOn hg_inj, card_product, card_product, Nat.mul_assoc]
  refine ⟨hPcard, hQcard, ?_, ?_⟩
  · rw [Projectivization.affineMaxCollinear_le_iff]
    intro K hKsub hKcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hKcol; obtain ⟨p₀, v, hv⟩ := hKcol
    by_cases hv1 : v.1 ≠ 0
    · refine (card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) fun p hp q hq hfst ↦ ?_).trans
        (le_max_left _ _)
      · obtain ⟨⟨x, _, _⟩, hu, rfl⟩ := mem_image.mp (hKsub hp); exact (mem_product.mp hu).1
      · obtain ⟨r₁, rfl⟩ := hv p hp; obtain ⟨r₂, rfl⟩ := hv q hq
        have hr : (r₁ - r₂) * v.1 = 0 := by simpa [vadd_eq_add, sub_mul] using sub_eq_zero.mpr hfst
        rw [sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hv1)]
    · push Not at hv1
      by_cases hv2 : v.2.1 ≠ 0
      · refine ((card_le_card_of_injOn (fun p ↦ p.2.1) (fun p hp ↦ ?_)
            fun p hp q hq hsnd ↦ ?_).trans (le_max_left #Y #Z)).trans (le_max_right _ _)
        · obtain ⟨⟨_, y, _⟩, hu, rfl⟩ := mem_image.mp (hKsub hp)
          exact (mem_product.mp (mem_product.mp hu).2).1
        · obtain ⟨r₁, rfl⟩ := hv p hp; obtain ⟨r₂, rfl⟩ := hv q hq
          have hr : (r₁ - r₂) * v.2.1 = 0 := by
            simpa [vadd_eq_add, sub_mul] using sub_eq_zero.mpr hsnd
          rw [sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hv2)]
      · push Not at hv2
        rcases K.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
        · simp
        · obtain ⟨⟨x₀, y₀, z₀⟩, hu₀, hfq₀⟩ := mem_image.mp (hKsub hq₀)
          have hx₀ne : x₀ ≠ 0 := fun h0 ↦ hX0 (h0 ▸ (mem_product.mp hu₀).1)
          obtain ⟨r₀, hr₀⟩ := hv q₀ hq₀
          have hp₀1 : p₀.1 = x₀ := by
            simpa [f, vadd_eq_add, hv1] using (congrArg Prod.fst (hfq₀.trans hr₀)).symm
          refine ((card_le_card_of_injOn (fun p ↦ p.2.2 / x₀) (fun p hp ↦ ?_)
              fun p hp q hq hdiv ↦ ?_).trans (le_max_right #Y #Z)).trans (le_max_right _ _)
          · obtain ⟨⟨x, _, z⟩, hu, hfp⟩ := mem_image.mp (hKsub hp)
            obtain ⟨r, hr⟩ := hv p hp
            have hx : x = x₀ := by
              simpa [f, vadd_eq_add, hv1, hp₀1] using congrArg Prod.fst (hfp.trans hr)
            have hp3 : p.2.2 = x₀ * z := by
              simpa [f, hx] using (congrArg (fun w ↦ w.2.2) hfp).symm
            simpa [hp3, mul_div_cancel_left₀ z hx₀ne] using (mem_product.mp (mem_product.mp hu).2).2
          · obtain ⟨r₁, rfl⟩ := hv p hp; obtain ⟨r₂, rfl⟩ := hv q hq
            have h1 : (r₁ • v +ᵥ p₀).1 = (r₂ • v +ᵥ p₀).1 := by simp [vadd_eq_add, hv1]
            have h2 : (r₁ • v +ᵥ p₀).2.1 = (r₂ • v +ᵥ p₀).2.1 := by simp [vadd_eq_add, hv2]
            exact Prod.ext h1 (Prod.ext h2 ((div_left_inj₀ hx₀ne).mp hdiv))
  · dsimp only [P, Q]
    rw [trilinearMulAddEnergy_def, Projectivization.affinePlaneIncidences_eq_card_filter]
    refine card_bij
      (fun t _ ↦ (f (t.1.1, t.2.2.1, t.1.2.2), g (t.2.1, t.1.2.1, t.2.2.2)))
      (fun ⟨⟨x₁, y₁, z₁⟩, ⟨x₂, y₂, z₂⟩⟩ ht ↦ ?_)
      (fun ⟨⟨x₁, y₁, z₁⟩, ⟨x₂, y₂, z₂⟩⟩ h₁ ⟨⟨x₁', y₁', z₁'⟩, ⟨x₂', y₂', z₂'⟩⟩ h₂ heq ↦ ?_)
      (fun ⟨p, q⟩ hpq ↦ ?_)
    · rcases mem_trilinearMulAddEnergyFinset.mp ht with ⟨⟨hx₁, hy₁, hz₁⟩, ⟨hx₂, hy₂, hz₂⟩, hmul⟩
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem f (mem_product.mpr ⟨hx₁, mem_product.mpr ⟨hy₂, hz₁⟩⟩),
         mem_image_of_mem g (mem_product.mpr ⟨hx₂, mem_product.mpr ⟨hy₁, hz₂⟩⟩)⟩, ?_⟩
      dsimp only [f, g]; linear_combination hmul
    · rcases mem_trilinearMulAddEnergyFinset.mp h₁ with ⟨⟨hx₁, hy₁, hz₁⟩, ⟨hx₂, hy₂, hz₂⟩, -⟩
      rcases mem_trilinearMulAddEnergyFinset.mp h₂ with ⟨⟨hx₁', hy₁', hz₁'⟩, ⟨hx₂', hy₂', hz₂'⟩, -⟩
      have hp := @hf_inj (x₁, y₂, z₁)
        (mem_coe.mpr (mem_product.mpr ⟨hx₁, mem_product.mpr ⟨hy₂, hz₁⟩⟩)) (x₁', y₂', z₁')
        (mem_coe.mpr (mem_product.mpr ⟨hx₁', mem_product.mpr ⟨hy₂', hz₁'⟩⟩)) (Prod.mk.inj heq).1
      have hq := @hg_inj (x₂, y₁, z₂)
        (mem_coe.mpr (mem_product.mpr ⟨hx₂, mem_product.mpr ⟨hy₁, hz₂⟩⟩)) (x₂', y₁', z₂')
        (mem_coe.mpr (mem_product.mpr ⟨hx₂', mem_product.mpr ⟨hy₁', hz₂'⟩⟩)) (Prod.mk.inj heq).2
      simp only [Prod.mk.injEq] at hp hq
      rcases hp with ⟨rfl, rfl, rfl⟩; rcases hq with ⟨rfl, rfl, rfl⟩; rfl
    · rcases mem_filter.mp hpq with ⟨hpq_mem, hinc⟩
      rcases mem_product.mp hpq_mem with ⟨hpP, hqQ⟩
      obtain ⟨⟨x₁, y₂, z₁⟩, hu, rfl⟩ := mem_image.mp hpP
      obtain ⟨⟨x₂, y₁, z₂⟩, hv, rfl⟩ := mem_image.mp hqQ
      rcases mem_product.mp hu with ⟨hx₁, hyz₁⟩; rcases mem_product.mp hyz₁ with ⟨hy₂, hz₁⟩
      rcases mem_product.mp hv with ⟨hx₂, hyz₂⟩; rcases mem_product.mp hyz₂ with ⟨hy₁, hz₂⟩
      refine ⟨((x₁, y₁, z₁), (x₂, y₂, z₂)), mem_trilinearMulAddEnergyFinset.mpr
        ⟨⟨hx₁, hy₁, hz₁⟩, ⟨hx₂, hy₂, hz₂⟩, ?_⟩, rfl⟩
      dsimp only [f, g] at hinc; linear_combination hinc

/-- Core conditional reduction under `#Y ≤ #Z` and an affine point–plane incidence bound on
equal-size sets `P, Q` of cardinality `#X * #Y * #Z`. -/
private lemma trilinearMulAddEnergy_le_of_ordered_of_planeBound {X Y Z : Finset F}
    (hX0 : (0 : F) ∉ X) (hYZ : #Y ≤ #Z) {K : ℝ} (hK : 1 ≤ K)
    (hplane : ∀ P Q : Finset (F × F × F), #P = #X * #Y * #Z → #Q = #X * #Y * #Z →
      (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
        K * ((#P : ℝ) * √(#P : ℝ) + (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ))) :
    (trilinearMulAddEnergy X Y Z : ℝ) ≤
      (2 * K) * (((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) ^ (3 / 2 : ℝ) +
        (max #X (min #Y #Z) : ℝ) * ((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ))) := by
  set N : ℝ := (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)
  have hN_nonneg : 0 ≤ N := by positivity
  by_cases hsmall : #X * #Y < #Z
  · have htriv : (trilinearMulAddEnergy X Y Z : ℝ) ≤ ((#X : ℝ) * (#Y : ℝ)) * N := by
      have h1 : (trilinearMulAddEnergy X Y Z : ℝ) ≤ (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 * (#Z : ℝ) := by
        exact_mod_cast trilinearMulAddEnergy_le_sq_mul_sq_mul hX0
      exact h1.trans_eq (by dsimp only [N]; ring)
    have hxy_le : (#X : ℝ) * (#Y : ℝ) ≤ √N := by
      have hltR : (#X : ℝ) * (#Y : ℝ) ≤ (#Z : ℝ) := by exact_mod_cast hsmall.le
      have hsq : ((#X : ℝ) * (#Y : ℝ)) ^ 2 ≤ N := by
        dsimp only [N]
        nlinarith [show 0 ≤ (#X : ℝ) * (#Y : ℝ) by positivity]
      simpa [sqrt_sq (by positivity : 0 ≤ (#X : ℝ) * (#Y : ℝ))] using sqrt_le_sqrt hsq
    have hmain : (trilinearMulAddEnergy X Y Z : ℝ) ≤ N ^ (3 / 2 : ℝ) := calc
      (trilinearMulAddEnergy X Y Z : ℝ) ≤ ((#X : ℝ) * (#Y : ℝ)) * N := htriv
      _ ≤ √N * N := mul_le_mul_of_nonneg_right hxy_le hN_nonneg
      _ = N ^ (3 / 2 : ℝ) := by rw [mul_comm, mul_sqrt_eq_rpow_three_halves hN_nonneg]
    nlinarith [show 0 ≤ (max #X (min #Y #Z) : ℝ) * N by positivity,
      show 0 ≤ N ^ (3 / 2 : ℝ) by positivity]
  · push Not at hsmall
    obtain ⟨hPcard, hQcard, hcoll, heq⟩ :=
      trilinearMulAddEnergy_eq_affinePlaneIncidences (Y := Y) (Z := Z) hX0
    have hinc := hplane _ _ hPcard hQcard
    have hPN : ((#((X ×ˢ Y ×ˢ Z).image fun u ↦ (u.1, u.2.1, u.1 * u.2.2)) : ℕ) : ℝ) = N := by
      rw [hPcard]; dsimp only [N]; push_cast; ring
    rw [← heq, hPN, mul_sqrt_eq_rpow_three_halves hN_nonneg] at hinc
    have hZ_le_sqrt : (#Z : ℝ) ≤ √N := by
      have hZR : (#Z : ℝ) ≤ (#X : ℝ) * (#Y : ℝ) := by exact_mod_cast hsmall
      have hsq : (#Z : ℝ) ^ 2 ≤ N := by dsimp only [N]; nlinarith [Nat.cast_nonneg (α := ℝ) #Z]
      simpa [sqrt_sq (Nat.cast_nonneg _)] using sqrt_le_sqrt hsq
    have hZN : (#Z : ℝ) * N ≤ N ^ (3 / 2 : ℝ) := calc
      (#Z : ℝ) * N ≤ √N * N := mul_le_mul_of_nonneg_right hZ_le_sqrt hN_nonneg
      _ = N ^ (3 / 2 : ℝ) := by rw [mul_comm, mul_sqrt_eq_rpow_three_halves hN_nonneg]
    have hcoll_le : (Projectivization.affineMaxCollinear
        ((X ×ˢ Y ×ˢ Z).image fun u ↦ (u.1, u.2.1, u.1 * u.2.2)) : ℝ) ≤ (#X : ℝ) + (#Z : ℝ) := by
      have h1 : Projectivization.affineMaxCollinear
          ((X ×ˢ Y ×ˢ Z).image fun u ↦ (u.1, u.2.1, u.1 * u.2.2)) ≤ #X + #Z :=
        hcoll.trans (max_le (Nat.le_add_right _ _)
          (max_le (hYZ.trans (Nat.le_add_left _ _)) (Nat.le_add_left _ _)))
      exact_mod_cast h1
    have hX_le_max : (#X : ℝ) ≤ (max #X (min #Y #Z) : ℝ) := by
      exact_mod_cast le_max_left #X (min #Y #Z)
    have hcollN :
        (Projectivization.affineMaxCollinear
          ((X ×ˢ Y ×ˢ Z).image fun u ↦ (u.1, u.2.1, u.1 * u.2.2)) : ℝ) * N ≤
          (max #X (min #Y #Z) : ℝ) * N + N ^ (3 / 2 : ℝ) := calc
      _ ≤ ((#X : ℝ) + (#Z : ℝ)) * N := mul_le_mul_of_nonneg_right hcoll_le hN_nonneg
      _ = (#X : ℝ) * N + (#Z : ℝ) * N := add_mul _ _ _
      _ ≤ (max #X (min #Y #Z) : ℝ) * N + N ^ (3 / 2 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hX_le_max hN_nonneg) hZN
    nlinarith [show 0 ≤ (max #X (min #Y #Z) : ℝ) * N by positivity,
      show 0 ≤ N ^ (3 / 2 : ℝ) by positivity]

/-- Symmetric wrapper removing `#Y ≤ #Z` via `trilinearMulAddEnergy_comm_yz`. -/
private lemma trilinearMulAddEnergy_le_of_planeBound {X Y Z : Finset F} (hX0 : (0 : F) ∉ X)
    {K : ℝ} (hK : 1 ≤ K)
    (hplane : ∀ (Y' Z' : Finset F), #Y' * #Z' = #Y * #Z →
      ∀ P Q : Finset (F × F × F), #P = #X * #Y' * #Z' → #Q = #X * #Y' * #Z' →
        (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
          K * ((#P : ℝ) * √(#P : ℝ) + (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ))) :
    (trilinearMulAddEnergy X Y Z : ℝ) ≤
      (2 * K) * (((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) ^ (3 / 2 : ℝ) +
        (max #X (min #Y #Z) : ℝ) * ((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ))) := by
  rcases le_total #Y #Z with hYZ | hZY
  · exact trilinearMulAddEnergy_le_of_ordered_of_planeBound hX0 hYZ hK (hplane Y Z rfl)
  · rw [trilinearMulAddEnergy_comm_yz]
    refine (trilinearMulAddEnergy_le_of_ordered_of_planeBound hX0 hZY hK
      (hplane Z Y (Nat.mul_comm #Z #Y))).trans_eq ?_
    have hmul : (#X : ℝ) * (#Z : ℝ) * (#Y : ℝ) = (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) := by ring
    rw [min_comm (#Z : ℝ) (#Y : ℝ), hmul]

end IncidenceReduction

/-! ### 3. Koh–Mirzaei–Pham–Shen trilinear `x * (y + z)` energy bound -/

section KMPS

/-- **Koh–Mirzaei–Pham–Shen trilinear energy bound in arbitrary characteristic**:
for every `C₀ ≥ 0`, there exists an absolute constant `C > 0` such that over any field `F` of
characteristic `p` (including `p = 2` and `p = 0`) and any `X, Y, Z : Finset F` satisfying
`(0 : F) ∉ X` and `(p ≠ 0 → (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) ≤ C₀ * (p : ℝ) ^ 2)`,
`trilinearMulAddEnergy X Y Z` is at most
`C * ((#X * #Y * #Z) ^ (3 / 2) + max #X (min #Y #Z) * (#X * #Y * #Z))`. -/
theorem exists_const_trilinearMulAddEnergy_le_charP.{u} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (X Y Z : Finset F),
        (0 : F) ∉ X →
        (p ≠ 0 → (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) ≤ C₀ * (p : ℝ) ^ 2) →
          (trilinearMulAddEnergy X Y Z : ℝ) ≤
            C * (((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) ^ (3 / 2 : ℝ) +
              (max #X (min #Y #Z) : ℝ) * ((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ))) := by
  obtain ⟨C_z, _, hCz⟩ := Projectivization.exists_const_affinePlaneIncidences_le_charZero.{u}
  obtain ⟨C_p, hUp⟩ := Projectivization.rudnevPointPlaneMegatheorem.{u}
  let K : ℝ := max 1 (max C_z (2 * Projectivization.rudnevPartitionConst C_p C₀))
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨2 * K, by positivity, fun F _ _ p _ X Y Z hX0 hp_cap ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    have : CharZero F := CharP.charP_to_charZero F
    refine trilinearMulAddEnergy_le_of_planeBound hX0 hK1 fun Y' Z' _ P Q hP hQ ↦ ?_
    have hPQ : #P ≤ #Q := by rw [hP, hQ]
    have h1 := hCz F P Q hPQ
    rw [show (#Q : ℝ) = (#P : ℝ) by rw [hP, hQ]] at h1
    have hCz_le : C_z ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hCz_le (by positivity))
  · have hRud := hUp.rudnevPointPlaneBound F p hp0
    refine trilinearMulAddEnergy_le_of_planeBound hX0 hK1 fun Y' Z' hYZ_eq P Q hP hQ ↦ ?_
    have hP_cap : (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2 := by
      have heqN : (#P : ℝ) = (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) := by
        rw [hP, Nat.mul_assoc, hYZ_eq]; push_cast; ring
      rw [heqN]
      exact hp_cap hp0
    have h1 := Projectivization.affinePlaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq
      hRud hC₀ hP_cap (Q := Q)
    have hQP_eq : (#Q : ℝ) = (#P : ℝ) := by rw [hP, hQ]
    rw [hQP_eq] at h1
    have h2 :
        Projectivization.rudnevPartitionConst C_p C₀ *
            ((#P : ℝ) * √(#P : ℝ) + (#P : ℝ) * √(#P : ℝ) +
              (Projectivization.affineMaxCollinear P : ℝ) * ((#P : ℝ) + (#P : ℝ))) =
          (2 * Projectivization.rudnevPartitionConst C_p C₀) *
            ((#P : ℝ) * √(#P : ℝ) + (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ)) := by
      ring
    rw [h2] at h1
    have hKp_le : 2 * Projectivization.rudnevPartitionConst C_p C₀ ≤ K :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hKp_le (by positivity))

/-- **Koh–Mirzaei–Pham–Shen trilinear energy bound over prime fields `ZMod p`** (`p` prime,
including `p = 2`): for every `C₀ ≥ 0`, there exists `C > 0` such that for every prime `p` and
`X, Y, Z : Finset (ZMod p)` with `(0 : ZMod p) ∉ X` and
`(#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, `trilinearMulAddEnergy X Y Z` is at most
`C * ((#X * #Y * #Z) ^ (3 / 2) + max #X (min #Y #Z) * (#X * #Y * #Z))`. -/
theorem exists_const_trilinearMulAddEnergy_le_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (X Y Z : Finset (ZMod p)),
        (0 : ZMod p) ∉ X →
        (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (trilinearMulAddEnergy X Y Z : ℝ) ≤
            C * (((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) ^ (3 / 2 : ℝ) +
              (max #X (min #Y #Z) : ℝ) * ((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_trilinearMulAddEnergy_le_charP.{0} hC₀
  exact ⟨C, hCpos, fun p _ X Y Z hX0 hcap ↦ hC (ZMod p) p X Y Z hX0 fun _ ↦ hcap⟩

/-- **Koh–Mirzaei–Pham–Shen trilinear energy bound in characteristic zero**, holding with no
cardinality cap for all `X, Y, Z : Finset F` satisfying `(0 : F) ∉ X`. -/
theorem exists_const_trilinearMulAddEnergy_le_charZero.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (X Y Z : Finset F),
        (0 : F) ∉ X →
          (trilinearMulAddEnergy X Y Z : ℝ) ≤
            C * (((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) ^ (3 / 2 : ℝ) +
              (max #X (min #Y #Z) : ℝ) * ((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_trilinearMulAddEnergy_le_charP.{u} (C₀ := 0) le_rfl
  refine ⟨C, hCpos, fun F _ _ _ X Y Z hX0 ↦ ?_⟩
  have : CharP F 0 := CharP.ofCharZero F
  exact hC F 0 X Y Z hX0 fun h ↦ (h rfl).elim

/-- Sharpness of `(0 : F) ∉ X`: over any characteristic-zero field `F`, dropping `(0 : F) ∉ X`
causes `trilinearMulAddEnergy {0} Y Y = #Y ^ 4` to grow quartically while the
Koh–Mirzaei–Pham–Shen right-hand side is `2 * C * #Y ^ 3`. -/
theorem not_exists_const_trilinearMulAddEnergy_le_without_zero_notMem (F : Type*) [Field F]
    [CharZero F] [DecidableEq F] :
    ¬ ∃ C : ℝ, ∀ X Y Z : Finset F,
      (trilinearMulAddEnergy X Y Z : ℝ) ≤
        C * (((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) ^ (3 / 2 : ℝ) +
          (max #X (min #Y #Z) : ℝ) * ((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ))) := by
  rintro ⟨C, hC⟩
  let m : ℕ := Nat.floor (max (2 * C) 0) + 1
  have hm_pos : 1 ≤ m := Nat.le_add_left 1 _
  have hm_gt : 2 * C < (m : ℝ) := (le_max_left (2 * C) 0).trans_lt <| by
    dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (max (2 * C) 0)
  let Y : Finset F := (range m).image Nat.cast
  have hY_card : #Y = m := by rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hbound := hC {0} Y Y
  have hm1 : ((1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_pos
  rw [trilinearMulAddEnergy_singleton_zero_left, card_singleton, hY_card, min_self,
    max_eq_right hm1, Nat.cast_one] at hbound
  have hrpow : ((1 : ℝ) * (m : ℝ) * (m : ℝ)) ^ (3 / 2 : ℝ) = (m : ℝ) ^ 3 := by
    rw [show (1 : ℝ) * (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring,
      ← mul_sqrt_eq_rpow_three_halves (sq_nonneg (m : ℝ)), sqrt_sq (Nat.cast_nonneg m)]
    ring
  have hlhs : (((m * m) ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 4 := by push_cast; ring
  rw [hrpow, hlhs] at hbound
  have hm3_pos : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by exact_mod_cast hm_pos) 3
  have hstrict : C * ((m : ℝ) ^ 3 + (m : ℝ) * ((1 : ℝ) * (m : ℝ) * (m : ℝ))) < (m : ℝ) ^ 4 :=
    calc
      C * ((m : ℝ) ^ 3 + (m : ℝ) * ((1 : ℝ) * (m : ℝ) * (m : ℝ)))
          = (2 * C) * (m : ℝ) ^ 3 := by ring
      _ < (m : ℝ) * (m : ℝ) ^ 3 := mul_lt_mul_of_pos_right hm_gt hm3_pos
      _ = (m : ℝ) ^ 4 := by ring
  linarith

end KMPS

/-! ### 4. Concrete non-vacuity witnesses on `ZMod 5` and `ℚ` -/

section Witnesses

/-- Concrete non-vacuity witness on `ZMod 5` certifying all hypotheses of
`exists_const_trilinearMulAddEnergy_le_zmod` (with `0 ∈ Y`) and strictly positive energy. -/
theorem witness_trilinearMulAddEnergy_zmod5 :
    let X : Finset (ZMod 5) := {1, 2}
    let Y : Finset (ZMod 5) := {0, 1}
    let Z : Finset (ZMod 5) := {1, 2}
    Nat.Prime 5 ∧ (0 : ZMod 5) ∉ X ∧
      (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) ≤ 1 * (5 : ℝ) ^ 2 ∧
      0 < trilinearMulAddEnergy X Y Z := by
  intro X Y Z
  have hX : #X = 2 := by decide
  have hY : #Y = 2 := by decide
  refine ⟨by decide, by decide, ?_, ?_⟩
  · change (#X : ℝ) * (#Y : ℝ) * (#X : ℝ) ≤ 1 * (5 : ℝ) ^ 2
    rw [hX, hY]; norm_num
  · rw [trilinearMulAddEnergy_def]
    exact card_pos.mpr ⟨((1, 0, 1), (1, 0, 1)),
      mem_trilinearMulAddEnergyFinset.mpr ⟨by decide, by decide, rfl⟩⟩

/-- Concrete characteristic-zero non-vacuity witness on `ℚ` certifying all hypotheses of
`exists_const_trilinearMulAddEnergy_le_charZero` (with `0 ∈ Y`) and strictly positive energy. -/
theorem witness_trilinearMulAddEnergy_rat :
    let X : Finset ℚ := {1, 2}
    let Y : Finset ℚ := {0, 1}
    let Z : Finset ℚ := {1, 2}
    (0 : ℚ) ∉ X ∧ 0 < trilinearMulAddEnergy X Y Z := by
  intro X Y Z
  refine ⟨by simp [X], ?_⟩
  rw [trilinearMulAddEnergy_def]
  exact card_pos.mpr ⟨((1, 0, 1), (1, 0, 1)),
    mem_trilinearMulAddEnergyFinset.mpr ⟨by simp [X, Y, Z], by simp [X, Y, Z], rfl⟩⟩

end Witnesses

end Papers.arxiv_2103_08252
