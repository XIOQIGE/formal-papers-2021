module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Francois, Hossein Nassajian
   Mojarrad, Duc Hiep Pham, Chun-Yen Shen, "On the two-parameter Erdős-Falconer distance
   problem over finite fields", arXiv:2101.10959v1, https://arxiv.org/abs/2101.10959v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10959.Defs

import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Positivity

/-!
# Birklbauer–Iosevich Two-Parameter Euclidean Distance Theorems and Characteristic-2 Sharpness

This module formalizes the two-parameter squared Euclidean distance results of Birklbauer and
Iosevich (2017) stated in Section 1 of `arXiv:2101.10959v1` (`main.tex` lines 86–98), together
with characteristic-`2` counterexamples showing that `ringChar F ≠ 2` is essential, and concrete
proper-subset joint witnesses over finite fields, proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_10959.birklbauer_iosevich_twoParamEuclidDistSet_eq_univ`: explicit
  two-parameter Euclidean distance surjectivity `Δ_{d, d}(E) = F × F` for `ringChar F ≠ 2`,
  `2 ≤ d`, and `16 |F|^{(3d + 1) / 2} ≤ |E|`.
- `Papers.arxiv_2101_10959.birklbauer_iosevich_card_twoParamEuclidDistSet_eq`,
  `Papers.arxiv_2101_10959.exists_const_birklbauer_iosevich_card_twoParamEuclidDistSet_eq`:
  cardinality form `|Δ_{d, d}(E)| = |F|^2` and existential-constant formulation.
- `Papers.arxiv_2101_10959.birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge`,
  `Papers.arxiv_2101_10959.exists_const_birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge`:
  planar `|F|^{10 / 3}` threshold giving `|Δ_{2, 2}(E)| ≥ c |F|^2` for `ringChar F ≠ 2`.
- `Papers.arxiv_2101_10959.not_birklbauer_iosevich_surjective_char_two`,
  `Papers.arxiv_2101_10959.not_birklbauer_iosevich_planar_char_two`: characteristic-`2`
  counterexamples over `GaloisField 2 k` where `(x₀ - y₀)^2 + (x₁ - y₁)^2` collapses to the
  additive homomorphism `(x₀ + x₁ - (y₀ + y₁))^2`.
- `Papers.arxiv_2101_10959.witness_birklbauer_iosevich_zmod5`,
  `Papers.arxiv_2101_10959.witness_birklbauer_iosevich_surjective`: concrete proper-subset
  joint non-vacuity witnesses for both main bounds.

## Source correspondence

- `main.tex` (`arXiv:2101.10959v1`):
  - Theorem 1.1 (`main.tex` lines 92–94):
    `Papers.arxiv_2101_10959.birklbauer_iosevich_twoParamEuclidDistSet_eq_univ`,
    `Papers.arxiv_2101_10959.birklbauer_iosevich_card_twoParamEuclidDistSet_eq`,
    `Papers.arxiv_2101_10959.exists_const_birklbauer_iosevich_card_twoParamEuclidDistSet_eq`.
  - Theorem 1.2 (`main.tex` lines 96–98):
    `Papers.arxiv_2101_10959.birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge`,
    `Papers.arxiv_2101_10959.exists_const_birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge`.

## Formalization notes

In `arXiv:2101.10959v1` (`main.tex` lines 92–98), Theorems 1.1 and 1.2 state the
Birklbauer–Iosevich Euclidean distance bounds over an arbitrary finite field `𝔽_q` without making
the odd-characteristic hypothesis `ringChar F ≠ 2` (and `d ≥ 2` in Theorem 1.1, carried from
line 86) explicit. In characteristic `2`, the planar squared Euclidean distance satisfies
`(x₀ - y₀)^2 + (x₁ - y₁)^2 = ((x₀ + x₁) - (y₀ + y₁))^2`, so restricting `x₀ + x₁` to a proper
`𝔽_2`-subspace `W ⊂ 𝔽_{2^k}` traps the distance set inside a small subgroup image; this is
verified in `not_birklbauer_iosevich_surjective_char_two` and
`not_birklbauer_iosevich_planar_char_two`. Adding `ringChar F ≠ 2` restores both theorems
(see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2101_10959

open FiniteFieldIncidence
open scoped BigOperators

/-! ### 1. Two-parameter Euclidean distance surjectivity in dimensions `d ≥ 2` -/

/-- Explicit Birklbauer–Iosevich two-parameter Euclidean distance surjectivity: over a finite
field `F` with `ringChar F ≠ 2` in dimension `d ≥ 2`, every subset `E ⊆ F^d × F^d` of size
`16 * |F| ^ ((3 * d + 1) / 2) ≤ |E|` realizes all distance pairs `twoParamEuclidDistSet E = univ`.
-/
theorem birklbauer_iosevich_twoParamEuclidDistSet_eq_univ
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {E : Finset ((Fin d → F) × (Fin d → F))}
    (hE : 16 * (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    twoParamEuclidDistSet E = Finset.univ := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set B : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hq_pos _
  have hE_prod : 16 * q ^ d * B ≤ (E.card : ℝ) := by
    have hexp : (3 * (d : ℝ) + 1) / 2 = (d : ℝ) + ((d : ℝ) + 1) / 2 := by ring
    have hsplit : q ^ ((3 * (d : ℝ) + 1) / 2) = q ^ d * B := by
      rw [hexp, Real.rpow_add hq_pos, Real.rpow_natCast]
    linarith
  set Y : Finset (Fin d → F) := heavySndSlices E (8 * B)
  set X : Finset (Fin d → F) := heavyFstSlices E (8 * B)
  have h8 : (16 / 2 : ℝ) * B = 8 * B := by ring
  have hY_ge : 8 * B ≤ (Y.card : ℝ) := by
    simpa [Y, h8] using card_heavySndSlices_ge (by norm_num : (0 : ℝ) ≤ 16) hB_pos.le hE_prod
  have hX_ge : 8 * B ≤ (X.card : ℝ) := by
    simpa [X, h8] using card_heavyFstSlices_ge (by norm_num : (0 : ℝ) ≤ 16) hB_pos.le hE_prod
  have hX_ne : X.Nonempty := Finset.card_pos.mp <| by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hX_ge; linarith
  have hYY_univ : euclidDistSet Y Y = Finset.univ :=
    iosevich_rudnev_euclidDistSet_eq_univ hchar hd (by linarith)
  have hB_sq : B * B = q ^ (d + 1) := by
    calc B * B = q ^ (((d : ℝ) + 1) / 2 + ((d : ℝ) + 1) / 2) := (Real.rpow_add hq_pos _ _).symm
      _ = q ^ ((d + 1 : ℕ) : ℝ) := by congr 1; push_cast; ring
      _ = q ^ (d + 1) := Real.rpow_natCast q (d + 1)
  refine Finset.eq_univ_iff_forall.mpr fun ⟨v, u⟩ ↦ ?_
  by_cases hv : v = 0
  · subst hv
    rcases hX_ne with ⟨x, hx⟩
    have hx_card : 4 * B < ((fstSlice E x).card : ℝ) := by
      linarith [mem_heavyFstSlices_iff.mp hx]
    have hslice_univ := iosevich_rudnev_euclidDistSet_eq_univ hchar hd hx_card
    refine singleton_prod_euclidDistSet_fstSlice_subset_twoParamEuclidDistSet
      (euclidDistSq_self x) ?_
    rw [hslice_univ, Finset.mem_product]
    exact ⟨Finset.mem_singleton_self 0, Finset.mem_univ u⟩
  · have hu_YY : u ∈ euclidDistSet Y Y := hYY_univ.symm ▸ Finset.mem_univ u
    rcases mem_euclidDistSet_iff.mp hu_YY with ⟨z, hz, t, ht, hzt⟩
    have hprod_gt :
        16 * q ^ (d + 1) < ((sndSlice E z).card : ℝ) * ((sndSlice E t).card : ℝ) := by
      have h64 := mul_lt_mul'' (mem_heavySndSlices_iff.mp hz) (mem_heavySndSlices_iff.mp ht)
        (by positivity) (by positivity)
      have h64_eq : (8 * B) * (8 * B) = 64 * q ^ (d + 1) := by
        calc (8 * B) * (8 * B) = 64 * (B * B) := by ring
          _ = 64 * q ^ (d + 1) := by rw [hB_sq]
      linarith [pow_pos hq_pos (d + 1)]
    exact euclidDistSet_sndSlice_prod_singleton_subset_twoParamEuclidDistSet hzt
      (Finset.mem_product.mpr ⟨mem_euclidDistSet_of_card_mul_card_gt hchar hd hv hprod_gt,
        Finset.mem_singleton_self u⟩)

/-- Cardinality form of the Birklbauer–Iosevich two-parameter distance surjectivity bound: over a
finite field `F` with `ringChar F ≠ 2` and `2 ≤ d`, if
`16 * |F| ^ ((3 * d + 1) / 2) ≤ |E|`, then `|twoParamEuclidDistSet E| = |F| ^ 2`. -/
theorem birklbauer_iosevich_card_twoParamEuclidDistSet_eq
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {E : Finset ((Fin d → F) × (Fin d → F))}
    (hE : 16 * (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (twoParamEuclidDistSet E).card = Fintype.card F ^ 2 := by
  rw [birklbauer_iosevich_twoParamEuclidDistSet_eq_univ hchar hd hE, Finset.card_univ,
    Fintype.card_prod, sq]

/-- Existential-constant formulation of the Birklbauer–Iosevich two-parameter Euclidean distance
surjectivity theorem: there exists `C > 0` such that for every finite field `F` with
`ringChar F ≠ 2`, every dimension `d ≥ 2`, and every `E ⊆ F^d × F^d` with
`C * |F| ^ ((3 * d + 1) / 2) ≤ |E|`, one has `|twoParamEuclidDistSet E| = |F| ^ 2`. -/
theorem exists_const_birklbauer_iosevich_card_twoParamEuclidDistSet_eq.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Fintype F],
      ringChar F ≠ 2 → ∀ {d : ℕ}, 2 ≤ d →
        ∀ (E : Finset ((Fin d → F) × (Fin d → F))),
          C * (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) ≤ (E.card : ℝ) →
          (twoParamEuclidDistSet E).card = Fintype.card F ^ 2 := by
  refine ⟨16, by norm_num, ?_⟩
  intro F _ _ hchar d hd E hE
  exact birklbauer_iosevich_card_twoParamEuclidDistSet_eq hchar hd hE

/-! ### 2. Planar `|F|^{10/3}` two-parameter Euclidean distance lower bound -/

/-- Explicit planar Birklbauer–Iosevich `|F|^{10/3}` lower bound: over a finite field `F` with
`ringChar F ≠ 2`, if `C > 0` and `C * |F| ^ (10 / 3) ≤ |E|` for `E ⊆ F^2 × F^2`, then
`((C ^ 2 / 4) ^ 2 / (64 * ((C ^ 2 / 4) ^ 2 + 1))) ^ 2 * |F| ^ 2 ≤ |twoParamEuclidDistSet E|`. -/
theorem birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {C : ℝ} (hC : 0 < C)
    {E : Finset ((Fin 2 → F) × (Fin 2 → F))}
    (hE : C * (Fintype.card F : ℝ) ^ (10 / 3 : ℝ) ≤ (E.card : ℝ)) :
    ((C ^ 2 / 4) ^ 2 / (64 * ((C ^ 2 / 4) ^ 2 + 1))) ^ 2 * (Fintype.card F : ℝ) ^ 2 ≤
      ((twoParamEuclidDistSet E).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set B : ℝ := q ^ (4 / 3 : ℝ)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hq_pos _
  have hE_prod : C * q ^ 2 * B ≤ (E.card : ℝ) := by
    have hexp : (10 / 3 : ℝ) = (2 : ℕ) + (4 / 3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hq_pos, Real.rpow_natCast, ← mul_assoc] at hE
    exact hE
  set Y : Finset (Fin 2 → F) := heavySndSlices E ((C / 2) * B)
  have hY_ge : (C / 2) * B ≤ (Y.card : ℝ) := card_heavySndSlices_ge hC.le hB_pos.le hE_prod
  set C₁ : ℝ := C ^ 2 / 4
  have hC₁_pos : 0 < C₁ := by positivity
  set α : ℝ := C₁ ^ 2 / (64 * (C₁ ^ 2 + 1))
  have hB_sq : ((C / 2) * B) * ((C / 2) * B) = C₁ * q ^ (8 / 3 : ℝ) := by
    have hBB : B * B = q ^ (8 / 3 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; norm_num
    calc ((C / 2) * B) * ((C / 2) * B) = C₁ * (B * B) := by dsimp only [C₁]; ring
      _ = C₁ * q ^ (8 / 3 : ℝ) := by rw [hBB]
  have hYY_dist : α * q ≤ ((euclidDistSet Y Y).card : ℝ) :=
    card_euclidDistSet_planar_ge hchar hC₁_pos <| by
      rw [← hB_sq]; exact mul_le_mul hY_ge hY_ge (by positivity) (Nat.cast_nonneg _)
  have hfiber := card_twoParamEuclidDistSet_ge_mul_of_sndSlice_bound
    (E := E) (Y := Y) (m := α * q) fun z hz t ht ↦
      card_euclidDistSet_planar_ge hchar hC₁_pos <| by
        rw [← hB_sq]
        exact mul_le_mul (mem_heavySndSlices_iff.mp hz).le (mem_heavySndSlices_iff.mp ht).le
          (by positivity) (Nat.cast_nonneg _)
  calc α ^ 2 * q ^ 2 = (α * q) * (α * q) := by ring
    _ ≤ (α * q) * ((euclidDistSet Y Y).card : ℝ) :=
        mul_le_mul_of_nonneg_left hYY_dist (by positivity)
    _ ≤ ((twoParamEuclidDistSet E).card : ℝ) := hfiber

/-- Existential-constant formulation of the planar Birklbauer–Iosevich `|F|^{10/3}` theorem: for
every `C > 0`, there exists `c > 0` such that for every finite field `F` with `ringChar F ≠ 2`
and every `E ⊆ F^2 × F^2` satisfying `C * |F| ^ (10 / 3) ≤ |E|`, one has
`c * |F| ^ 2 ≤ |twoParamEuclidDistSet E|`. -/
theorem exists_const_birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge.{u}
    {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type u} [Field F] [Fintype F],
      ringChar F ≠ 2 → ∀ (E : Finset ((Fin 2 → F) × (Fin 2 → F))),
        C * (Fintype.card F : ℝ) ^ (10 / 3 : ℝ) ≤ (E.card : ℝ) →
        c * (Fintype.card F : ℝ) ^ 2 ≤ ((twoParamEuclidDistSet E).card : ℝ) :=
  ⟨((C ^ 2 / 4) ^ 2 / (64 * ((C ^ 2 / 4) ^ 2 + 1))) ^ 2, by positivity,
    fun hchar _ hE ↦ birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge hchar hC hE⟩

/-! ### 3. Characteristic-2 counterexamples via additive collapse of planar distance -/

private def padZeroLeft (r s : ℕ) (g : Fin s → ZMod 2) : Fin (r + s) → ZMod 2 :=
  fun k ↦ if hk : r ≤ k.1 then g ⟨k.1 - r, by omega⟩ else 0

private lemma padZeroLeft_injective (r s : ℕ) : Function.Injective (padZeroLeft r s) := by
  intro g₁ g₂ h; ext i; simpa [padZeroLeft] using congr_fun h ⟨r + i.1, by omega⟩

private lemma padZeroLeft_sub (r s : ℕ) (g₁ g₂ : Fin s → ZMod 2) :
    padZeroLeft r s (g₁ - g₂) = padZeroLeft r s g₁ - padZeroLeft r s g₂ := by
  ext k; dsimp only [padZeroLeft, Pi.sub_apply]; split_ifs <;> simp

private lemma euclidDistSq_planar_char_two {F : Type*} [CommRing F] [CharP F 2]
    (x y : Fin 2 → F) :
    euclidDistSq x y = ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by
  have htwo : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  calc euclidDistSq x y
      = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by rw [euclidDistSq_apply, Fin.sum_univ_two]
    _ = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (2 : F) * ((x 0 - y 0) * (x 1 - y 1)) := by
        rw [htwo, zero_mul, add_zero]
    _ = ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by ring

private def diagSliceEmb {F : Type*} [Ring F] : F × F ↪ (Fin 2 → F) :=
  ⟨fun wy ↦ ![wy.1 - wy.2, wy.2], fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    obtain rfl : _ = _ := by simpa using congr_fun h 1
    exact Prod.ext (by simpa using congr_fun h 0) rfl⟩

private lemma card_euclidDistSet_diagSlice_le {F : Type*} [CommRing F] [Fintype F]
    [CharP F 2] {W : Finset F} (hW_sub : ∀ u ∈ W, ∀ v ∈ W, u - v ∈ W) :
    let A := (W ×ˢ (Finset.univ : Finset F)).map diagSliceEmb
    (euclidDistSet A A).card ≤ W.card := by
  classical
  intro A
  have hsum (wy : F × F) : diagSliceEmb wy 0 + diagSliceEmb wy 1 = wy.1 := by
    change (![wy.1 - wy.2, wy.2] : Fin 2 → F) 0 + (![wy.1 - wy.2, wy.2] : Fin 2 → F) 1 = wy.1
    simp
  have hsub : euclidDistSet A A ⊆ W.image (· ^ 2) := by
    intro t ht
    rcases mem_euclidDistSet_iff.mp ht with ⟨x, hx, y, hy, rfl⟩
    simp only [A, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true] at hx hy
    rcases hx with ⟨wy₁, hw₁, rfl⟩; rcases hy with ⟨wy₂, hw₂, rfl⟩
    rw [euclidDistSq_planar_char_two, hsum, hsum]
    exact Finset.mem_image_of_mem (· ^ 2) (hW_sub wy₁.1 hw₁ wy₂.1 hw₂)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma twoParamEuclidDistSet_product_subset {F : Type*} [Ring F] {d : ℕ}
    (A B : Finset (Fin d → F)) :
    twoParamEuclidDistSet (A ×ˢ B) ⊆ euclidDistSet A A ×ˢ euclidDistSet B B := by
  rintro ⟨v, u⟩ hvu
  rcases mem_twoParamEuclidDistSet_iff.mp hvu with ⟨p, hp, q, hq, rfl, rfl⟩
  rw [Finset.mem_product] at hp hq ⊢
  exact ⟨mem_euclidDistSet_iff.mpr ⟨p.1, hp.1, q.1, hq.1, rfl⟩,
    mem_euclidDistSet_iff.mpr ⟨p.2, hp.2, q.2, hq.2, rfl⟩⟩

private lemma exists_planar_set_of_finrank_eq {K : Type*} [Field K] [Fintype K] [CharP K 2]
    [Module (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {r s : ℕ}
    (hdim : Module.finrank (ZMod 2) K = r + s) (hcardK : Fintype.card K = 2 ^ (r + s)) :
    ∃ A : Finset (Fin 2 → K),
      A.card = 2 ^ s * 2 ^ (r + s) ∧ (euclidDistSet A A).card ≤ 2 ^ s := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) K hdim
  let emb : (Fin s → ZMod 2) ↪ K :=
    ⟨fun g ↦ b.equivFun.symm (padZeroLeft r s g),
      b.equivFun.symm.injective.comp (padZeroLeft_injective r s)⟩
  let W : Finset K := (Finset.univ : Finset (Fin s → ZMod 2)).map emb
  have hW_card : W.card = 2 ^ s := by simp [W, ZMod.card]
  have hW_sub : ∀ u ∈ W, ∀ v ∈ W, u - v ∈ W := by
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨g₁, _, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨g₂, _, rfl⟩
    refine Finset.mem_map.mpr ⟨g₁ - g₂, Finset.mem_univ _, ?_⟩
    simp only [emb, Function.Embedding.coeFn_mk, padZeroLeft_sub, map_sub]
  exact ⟨(W ×ˢ (Finset.univ : Finset K)).map diagSliceEmb, by simp [hW_card, hcardK],
    (card_euclidDistSet_diagSlice_le hW_sub).trans hW_card.le⟩

private lemma with_galoisField.{u} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) {P : Prop}
    (h : ∀ (K : Type u) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
      [FiniteDimensional (ZMod p) K],
        Module.finrank (ZMod p) K = n → Fintype.card K = p ^ n → P) : P := by
  let K : Type u := ULift.{u} (GaloisField p n)
  let instF : Fintype K := Fintype.ofFinite K
  have hcharK : CharP K p :=
    (ULift.ringEquiv (R := GaloisField p n)).toRingHom.charP ULift.ringEquiv.injective p
  let instAlg : Algebra (ZMod p) K :=
    RingHom.toAlgebra ((ULift.ringEquiv (R := GaloisField p n)).symm.toRingHom.comp
      (algebraMap (ZMod p) (GaloisField p n)))
  let _ : Module (ZMod p) K := instAlg.toModule
  let e : GaloisField p n ≃ₗ[ZMod p] K :=
    { (ULift.ringEquiv (R := GaloisField p n)).symm.toAddEquiv with
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        exact map_mul (ULift.ringEquiv (R := GaloisField p n)).symm
          (algebraMap (ZMod p) (GaloisField p n) r) x }
  have hfin : Module.finrank (ZMod p) K = n := by
    rw [← e.finrank_eq, GaloisField.finrank p hn]
  have hcard : @Fintype.card K instF = p ^ n := by
    rw [← @Nat.card_eq_fintype_card K instF, Nat.card_ulift]; exact GaloisField.card p n hn
  have _ : FiniteDimensional (ZMod p) K := e.finiteDimensional
  exact @h K _ instF hcharK instAlg _ hfin hcard

/-- Characteristic-`2` refutation of unconditional two-parameter Euclidean distance surjectivity:
no universal constant `C > 0` makes `C * |F| ^ ((3 * d + 1) / 2) ≤ |E|` imply
`|twoParamEuclidDistSet E| = |F| ^ 2` across all finite fields `F : Type u` without assuming
`ringChar F ≠ 2`. -/
theorem not_birklbauer_iosevich_surjective_char_two.{u} :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u) [Field F] [Fintype F] {d : ℕ}, 2 ≤ d →
      ∀ (E : Finset ((Fin d → F) × (Fin d → F))),
        C * (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) ≤ (E.card : ℝ) →
        (twoParamEuclidDistSet E).card = Fintype.card F ^ 2 := by
  rintro ⟨C, _hC_pos, hforall⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine with_galoisField.{u} 2 (n := 1 + (2 * m + 1)) (by omega)
    fun K _ _ _ _ _ hdim hcardK ↦ ?_
  rcases exists_planar_set_of_finrank_eq hdim hcardK with ⟨A, hA_card, hAA_le⟩
  let U : Finset (Fin 2 → K) := Finset.univ
  let E := A ×ˢ U
  have hE_card : E.card = 2 ^ m * (2 ^ (m + 1)) ^ 7 := by
    rw [Finset.card_product, hA_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      hcardK, ← pow_add, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    congr 1; omega
  have hq_rpow : (Fintype.card K : ℝ) ^ ((3 * (2 : ℝ) + 1) / 2) = ((2 : ℝ) ^ (m + 1)) ^ 7 := by
    have hq_sq : (Fintype.card K : ℝ) = ((2 : ℝ) ^ (m + 1)) ^ 2 := by
      rw [hcardK]; push_cast; rw [← pow_mul]; congr 1; omega
    rw [hq_sq, ← Real.rpow_natCast ((2 : ℝ) ^ (m + 1)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))]; norm_num
  have hE_ge : C * (Fintype.card K : ℝ) ^ ((3 * (2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
    have hC_le : C ≤ (2 : ℝ) ^ m := by
      linarith [show (m : ℝ) ≤ (2 : ℝ) ^ m from by exact_mod_cast m.lt_two_pow_self.le]
    rw [hq_rpow, hE_card]; push_cast; exact mul_le_mul_of_nonneg_right hC_le (by positivity)
  have hlt : (twoParamEuclidDistSet E).card < Fintype.card K ^ 2 :=
    calc (twoParamEuclidDistSet E).card
        ≤ (euclidDistSet A A).card * (euclidDistSet U U).card :=
          (Finset.card_le_card (twoParamEuclidDistSet_product_subset A U)).trans
            (Finset.card_product _ _).le
      _ ≤ 2 ^ (2 * m + 1) * Fintype.card K :=
          Nat.mul_le_mul hAA_le (Finset.card_le_univ (euclidDistSet U U))
      _ < Fintype.card K ^ 2 := by
          rw [sq, hcardK]
          exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by omega))
            (by positivity)
  exact hlt.ne (hforall K (le_refl 2) E hE_ge)

/-- Characteristic-`2` refutation of the unconditional planar `|F|^{10/3}` positive-proportion
bound: no universal constant `c > 0` makes `|F| ^ (10 / 3) ≤ |E|` imply
`c * |F| ^ 2 ≤ |twoParamEuclidDistSet E|` across all finite fields `F : Type u` without assuming
`ringChar F ≠ 2`. -/
theorem not_birklbauer_iosevich_planar_char_two.{u} :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] [Fintype F]
      (E : Finset ((Fin 2 → F) × (Fin 2 → F))),
        (Fintype.card F : ℝ) ^ (10 / 3 : ℝ) ≤ (E.card : ℝ) →
        c * (Fintype.card F : ℝ) ^ 2 ≤ ((twoParamEuclidDistSet E).card : ℝ) := by
  rintro ⟨c, hc_pos, hforall⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  set m : ℕ := k + 1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine with_galoisField.{u} 2 (n := m + 2 * m) (by omega) fun K _ _ _ _ _ hdim hcardK ↦ ?_
  rcases exists_planar_set_of_finrank_eq hdim hcardK with ⟨A, hA_card, hAA_le⟩
  let E := A ×ˢ A
  have hE_card : E.card = (2 ^ m) ^ 10 := by
    rw [Finset.card_product, hA_card, ← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
  have hq_rpow : (Fintype.card K : ℝ) ^ (10 / 3 : ℝ) = ((2 : ℝ) ^ m) ^ 10 := by
    have hq_cube : (Fintype.card K : ℝ) = ((2 : ℝ) ^ m) ^ 3 := by
      rw [hcardK]; push_cast; rw [← pow_mul]; congr 1; omega
    rw [hq_cube, ← Real.rpow_natCast ((2 : ℝ) ^ m) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]; norm_num
  have hbound := hforall K E (by rw [hq_rpow, hE_card]; push_cast; exact le_rfl)
  have hdist_le : (twoParamEuclidDistSet E).card ≤ (2 ^ m) ^ 4 :=
    calc (twoParamEuclidDistSet E).card
        ≤ (euclidDistSet A A).card * (euclidDistSet A A).card :=
          (Finset.card_le_card (twoParamEuclidDistSet_product_subset A A)).trans
            (Finset.card_product _ _).le
      _ ≤ 2 ^ (2 * m) * 2 ^ (2 * m) := Nat.mul_le_mul hAA_le hAA_le
      _ = (2 ^ m) ^ 4 := by rw [← pow_add, ← pow_mul]; congr 1; omega
  have hq_sq : (Fintype.card K : ℝ) ^ 2 = ((2 : ℝ) ^ m) ^ 6 := by
    rw [hcardK]; push_cast; rw [← pow_mul, ← pow_mul]; congr 1; omega
  have hc_le : c * ((2 : ℝ) ^ m) ^ 2 ≤ 1 := by
    have hdist_real : ((twoParamEuclidDistSet E).card : ℝ) ≤ ((2 : ℝ) ^ m) ^ 4 := by
      exact_mod_cast hdist_le
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m) ^ 4)
    calc ((2 : ℝ) ^ m) ^ 4 * (c * ((2 : ℝ) ^ m) ^ 2)
        = c * (Fintype.card K : ℝ) ^ 2 := by rw [hq_sq]; ring
      _ ≤ ((twoParamEuclidDistSet E).card : ℝ) := hbound
      _ ≤ ((2 : ℝ) ^ m) ^ 4 * 1 := by linarith
  have hk_pow : k < (2 ^ m) ^ 2 :=
    calc k < m := by omega
      _ < 2 ^ m := m.lt_two_pow_self
      _ ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      _ = (2 ^ m) ^ 2 := (sq _).symm
  have hm_gt : 1 / c < ((2 : ℝ) ^ m) ^ 2 := by
    linarith [show (k : ℝ) < ((2 : ℝ) ^ m) ^ 2 from by exact_mod_cast hk_pow]
  linarith [(div_lt_iff₀' hc_pos).mp hm_gt]

/-! ### 4. Concrete joint non-vacuity witnesses over finite fields -/

/-- Concrete proper-subset witness on `ZMod 5` (`ringChar (ZMod 5) ≠ 2`, `d = 2`) jointly
satisfying every hypothesis of `birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge` with
`C = 2`: removing the origin from `F^2` yields `A` of size `24` and `E = A ×ˢ A ⊂ univ` of size
`576 ≥ 2 * 5 ^ (10 / 3)`, with positive planar lower bound on `#(twoParamEuclidDistSet E)`. -/
theorem witness_birklbauer_iosevich_zmod5 :
    ringChar (ZMod 5) ≠ 2 ∧
      ∃ E : Finset ((Fin 2 → ZMod 5) × (Fin 2 → ZMod 5)),
        E ⊂ Finset.univ ∧
        2 * (Fintype.card (ZMod 5) : ℝ) ^ (10 / 3 : ℝ) ≤ (E.card : ℝ) ∧
        (1 : ℝ) / (64 * 2) ^ 2 * (Fintype.card (ZMod 5) : ℝ) ^ 2 ≤
          ((twoParamEuclidDistSet E).card : ℝ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let E : Finset ((Fin 2 → ZMod 5) × (Fin 2 → ZMod 5)) :=
    (Finset.univ.erase 0) ×ˢ (Finset.univ.erase 0)
  have hE_card : E.card = 576 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hssub : E ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ E, fun h ↦ by
      have hc := congrArg Finset.card h
      rw [hE_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        ZMod.card] at hc; norm_num at hc⟩
  have hthresh : 2 * (Fintype.card (ZMod 5) : ℝ) ^ (10 / 3 : ℝ) ≤ (E.card : ℝ) := by
    rw [ZMod.card, hE_card]; push_cast; by_contra hlt; push Not at hlt
    have hcube := pow_lt_pow_left₀ hlt (by positivity) (by omega : 3 ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast ((5 : ℝ) ^ (10 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 5)] at hcube; norm_num at hcube
  refine ⟨hchar, E, hssub, hthresh, ?_⟩
  convert birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge hchar
    (by norm_num : (0 : ℝ) < 2) hthresh using 2; norm_num

/-- Concrete proper-subset joint witness for `birklbauer_iosevich_twoParamEuclidDistSet_eq_univ`
over `ULift.{u} (GaloisField 3 6)` (`ringChar = 3 ≠ 2`, `|F| = 729`, `d = 2`): deleting `(0, 0)`
leaves a proper subset `E ⊂ univ` satisfying `16 * |F| ^ ((3 * 2 + 1) / 2) ≤ |E|` and
`twoParamEuclidDistSet E = univ`. -/
theorem witness_birklbauer_iosevich_surjective.{u} :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (E : Finset ((Fin 2 → F) × (Fin 2 → F))),
      ringChar F ≠ 2 ∧ E ⊂ Finset.univ ∧
        16 * (Fintype.card F : ℝ) ^ ((3 * (2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) ∧
        twoParamEuclidDistSet E = Finset.univ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine with_galoisField.{u} 3 (n := 6) (by omega) fun K _ _ _ _ _ _ hcardK ↦ ?_
  classical
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  let E : Finset ((Fin 2 → K) × (Fin 2 → K)) := Finset.univ.erase (0, 0)
  have hE_card : E.card = 27 ^ 8 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, hcardK]; norm_num
  have hthresh : 16 * (Fintype.card K : ℝ) ^ ((3 * (2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
    have hcardR : (Fintype.card K : ℝ) = (27 : ℝ) ^ 2 := by rw [hcardK]; norm_num
    rw [hcardR, hE_card, ← Real.rpow_natCast (27 : ℝ) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 27)]; norm_num
  exact ⟨K, inferInstance, inferInstance, E, hchar, Finset.erase_ssubset (Finset.mem_univ _),
    hthresh, birklbauer_iosevich_twoParamEuclidDistSet_eq_univ hchar (le_refl 2) hthresh⟩

end Papers.arxiv_2101_10959
