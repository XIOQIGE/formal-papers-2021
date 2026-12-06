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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2101_10959.Defs
import PaperLib.Combinatorics.FiniteFieldIncidence.PolynomialDistance
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Positivity

/-!
# Two-Parameter Weighted Degree-`s` Distances Over Finite Fields

This module formalizes the one-parameter and two-parameter weighted degree-`s` distance-set
bounds from `arXiv:2101.10959v1` under standard Lean axioms, together with characteristic-`p`
(`s = p`) Frobenius hyperplane counterexamples showing the necessity of `(s : F) ≠ 0` and a
concrete non-vacuity witness on `ZMod 5` at degree `s = 3` in dimension `d = 2`.

## Main declarations

- `Papers.arxiv_2101_10959.vinh_genDistSet_card_ge`,
  `Papers.arxiv_2101_10959.exists_const_vinh_genDistSet_card_ge`: explicit and asymptotic forms
  of Vinh's generalized polynomial distance-set lower bound when `2 ≤ s` and `(s : F) ≠ 0`.
- `Papers.arxiv_2101_10959.card_twoParamGenDistSet_ge`,
  `Papers.arxiv_2101_10959.exists_const_card_twoParamGenDistSet_ge`: explicit and asymptotic
  forms of the two-parameter weighted degree-`s` distance-set lower bound.
- `Papers.arxiv_2101_10959.frob_hyperplane_twoParamGenDistSet_card_le`,
  `Papers.arxiv_2101_10959.not_exists_const_vinh_without_char_coprime`,
  `Papers.arxiv_2101_10959.not_exists_const_twoParamGenDistSet_without_char_coprime`:
  characteristic-`p` (`s = p`) Frobenius hyperplane counterexamples refuting both asymptotic
  bounds when `(s : F) ≠ 0` is omitted.
- `Papers.arxiv_2101_10959.witness_twoParamGenDistSet_zmod5_cubic`: concrete joint witness on
  `ZMod 5` at `d = 2`, `s = 3`, `a = 1`.

## Source correspondence

- Lemma 2.1 (`main.tex` lines 120–122): `vinh_genDistSet_card_ge` and
  `exists_const_vinh_genDistSet_card_ge`.
- Theorem 1.3 and its coordinate-slice proof (`main.tex` lines 107–109 and 123–144):
  `card_twoParamGenDistSet_ge` and `exists_const_card_twoParamGenDistSet_ge` (generalized to all
  `d : ℕ`, with `(3 * d + 1) / 2 < 2 * d` in the intended regime `2 ≤ d`).

## Formalization notes

- In `arXiv:2101.10959v1` (`main.tex` lines 120–122 and 102–109), Lemma 2.1 and Theorem 1.3 are
  stated over an arbitrary finite field `𝔽_q` for every integer `s ≥ 2` without requiring
  `char(𝔽_q) ∤ s` (`(s : F) ≠ 0`). When `(s : F) = 0` (for example `s = p` in characteristic `p`),
  Frobenius additivity collapses `‖x - y‖_p` on the zero-sum hyperplane `H ⊆ F^3`, so
  `Δ^p(H, H) = {0}` and `|Δ_{3, 3}^p(H × F^3)| ≤ |F|` despite `|H| |H| = |F|^4` and
  `|H × F^3| = |F|^5` (`frob_hyperplane_twoParamGenDistSet_card_le`,
  `not_exists_const_vinh_without_char_coprime`,
  `not_exists_const_twoParamGenDistSet_without_char_coprime`). Adding `(s : F) ≠ 0` restores both
  results (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2101_10959

open FiniteFieldIncidence
open scoped BigOperators

/-! ### 1. Vinh's one-parameter degree-`s` distance-set bound -/

/-- Explicit-constant form of Vinh's weighted degree-`s` distance-set lower bound: over a finite
field `F` with `2 ≤ s`, `(s : F) ≠ 0`, and nonzero coordinate weights `a : Fin d → F`, if
`X, Y ⊆ F^d` satisfy `C * |F| ^ (d + 1) ≤ |X| * |Y|` with `0 < C`, then
`(C / (C + (s - 1) ^ (2 * d))) * |F| ≤ |Δ^s(X, Y)|`. -/
theorem vinh_genDistSet_card_ge
    {F : Type*} [Field F] [Fintype F] {d s : ℕ} (hs : 2 ≤ s) (hs_char : (s : F) ≠ 0)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {X Y : Finset (Fin d → F)} {C : ℝ} (hC : 0 < C)
    (hXY : C * (Fintype.card F : ℝ) ^ (d + 1) ≤ (X.card : ℝ) * (Y.card : ℝ)) :
    (C / (C + ((s - 1 : ℕ) : ℝ) ^ (2 * d))) * (Fintype.card F : ℝ) ≤
      ((genDistSet a s X Y).card : ℝ) :=
  vinh_card_genDistSet_ge hs hs_char ha hC hXY

/-- Asymptotic form of Vinh's weighted degree-`s` distance-set lower bound: for every dimension
`d`, degree `2 ≤ s`, and density constant `0 < C`, there exists `0 < c` depending only on
`(d, s, C)` such that `c * |F| ≤ |Δ^s(X, Y)|` across all finite fields `F` with `(s : F) ≠ 0`,
all nonzero weights `a`, and all `X, Y ⊆ F^d` with `C * |F| ^ (d + 1) ≤ |X| * |Y|`. -/
theorem exists_const_vinh_genDistSet_card_ge.{u}
    {d s : ℕ} (hs : 2 ≤ s) {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {F : Type u} [Field F] [Fintype F], (s : F) ≠ 0 →
        ∀ {a : Fin d → F}, (∀ i, a i ≠ 0) →
          ∀ (X Y : Finset (Fin d → F)),
            C * (Fintype.card F : ℝ) ^ (d + 1) ≤ (X.card : ℝ) * (Y.card : ℝ) →
            c * (Fintype.card F : ℝ) ≤ ((genDistSet a s X Y).card : ℝ) := by
  refine ⟨C / (C + ((s - 1 : ℕ) : ℝ) ^ (2 * d)), by positivity, ?_⟩
  intro F instField instFin hs_char a ha X Y hXY
  exact vinh_genDistSet_card_ge hs hs_char ha hC hXY

/-! ### 2. Two-parameter weighted degree-`s` distance-set theorem -/

/-- Explicit-constant form of the two-parameter weighted degree-`s` distance-set lower bound,
proved via heavy coordinate-slice averaging and fiberwise Cartesian decomposition: over a finite
field `F` with `2 ≤ s`, `(s : F) ≠ 0`, and nonzero weights `a : Fin d → F`, if `E ⊆ F^d × F^d`
satisfies `C * |F| ^ ((3 * d + 1) / 2) ≤ |E|` with `0 < C`, then
`((C ^ 2 / 4) / (C ^ 2 / 4 + (s - 1) ^ (2 * d))) ^ 2 * |F| ^ 2 ≤ |Δ_{d, d}^s(E)|`. -/
theorem card_twoParamGenDistSet_ge
    {F : Type*} [Field F] [Fintype F] {d s : ℕ} (hs : 2 ≤ s) (hs_char : (s : F) ≠ 0)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0)
    {E : Finset ((Fin d → F) × (Fin d → F))} {C : ℝ} (hC : 0 < C)
    (hE : C * (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    ((C ^ 2 / 4) / (C ^ 2 / 4 + ((s - 1 : ℕ) : ℝ) ^ (2 * d))) ^ 2 *
      (Fintype.card F : ℝ) ^ 2 ≤ ((twoParamGenDistSet a s E).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set B : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hB_nonneg : 0 ≤ B := Real.rpow_nonneg hq_pos.le _
  -- Step 1 (`main.tex` line 124): rewrite `q ^ ((3 d + 1) / 2) = q ^ d * q ^ ((d + 1) / 2)`.
  have hexp : (3 * (d : ℝ) + 1) / 2 = (d : ℝ) + ((d : ℝ) + 1) / 2 := by ring
  have hq_decomp : q ^ ((3 * (d : ℝ) + 1) / 2) = q ^ d * B := by
    rw [hexp, Real.rpow_add hq_pos, Real.rpow_natCast]
  have hE_split : C * q ^ d * B ≤ (E.card : ℝ) := by
    calc C * q ^ d * B = C * (q ^ d * B) := mul_assoc _ _ _
      _ = C * q ^ ((3 * (d : ℝ) + 1) / 2) := by rw [← hq_decomp]
      _ ≤ (E.card : ℝ) := hE
  -- Step 2 (`main.tex` lines 126–141): define `Y = {y ∈ F^d : |E_y| > (C / 2) B}` and lower-bound
  -- `|Y| ≥ (C / 2) B` via heavy/light slice averaging.
  set Y : Finset (Fin d → F) := heavySndSlices E ((C / 2) * B)
  have hY_ge : (C / 2) * B ≤ (Y.card : ℝ) :=
    card_heavySndSlices_ge hC.le hB_nonneg hE_split
  have hB_sq : B * B = q ^ (d + 1) := by
    dsimp only [B]
    rw [← Real.rpow_add hq_pos]
    have hsum : ((d : ℝ) + 1) / 2 + ((d : ℝ) + 1) / 2 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsum, Real.rpow_natCast]
  have hCB_sq : ((C / 2) * B) * ((C / 2) * B) = (C ^ 2 / 4) * q ^ (d + 1) := by
    calc ((C / 2) * B) * ((C / 2) * B) = (C ^ 2 / 4) * (B * B) := by ring
      _ = (C ^ 2 / 4) * q ^ (d + 1) := by rw [hB_sq]
  have hCB_nonneg : 0 ≤ (C / 2) * B := mul_nonneg (by positivity) hB_nonneg
  have hC2_pos : 0 < C ^ 2 / 4 := by positivity
  -- Step 3 (`main.tex` line 143): apply Vinh's bound both to `(Y, Y)` and to every heavy-fiber
  -- pair `(E_z, E_t)` for `z, t ∈ Y`, then combine disjoint fiber products over `u ∈ Δ^s(Y, Y)`.
  set c₁ : ℝ := (C ^ 2 / 4) / (C ^ 2 / 4 + ((s - 1 : ℕ) : ℝ) ^ (2 * d))
  have hc₁_nonneg : 0 ≤ c₁ := by positivity
  have hYY : (C ^ 2 / 4) * q ^ (d + 1) ≤ (Y.card : ℝ) * (Y.card : ℝ) := by
    rw [← hCB_sq]
    exact mul_le_mul hY_ge hY_ge hCB_nonneg (hCB_nonneg.trans hY_ge)
  have hΔYY : c₁ * q ≤ ((genDistSet a s Y Y).card : ℝ) :=
    vinh_genDistSet_card_ge hs hs_char ha hC2_pos hYY
  have hslice : ∀ z ∈ Y, ∀ t ∈ Y,
      c₁ * q ≤ ((genDistSet a s (sndSlice E z) (sndSlice E t)).card : ℝ) := by
    intro z hz t ht
    have hz_gt : (C / 2) * B < ((sndSlice E z).card : ℝ) := mem_heavySndSlices_iff.mp hz
    have ht_gt : (C / 2) * B < ((sndSlice E t).card : ℝ) := mem_heavySndSlices_iff.mp ht
    have hzt : (C ^ 2 / 4) * q ^ (d + 1) ≤
        ((sndSlice E z).card : ℝ) * ((sndSlice E t).card : ℝ) := by
      rw [← hCB_sq]
      exact mul_le_mul hz_gt.le ht_gt.le hCB_nonneg (hCB_nonneg.trans hz_gt.le)
    exact vinh_genDistSet_card_ge hs hs_char ha hC2_pos hzt
  calc c₁ ^ 2 * q ^ 2 = (c₁ * q) * (c₁ * q) := by ring
    _ ≤ (c₁ * q) * ((genDistSet a s Y Y).card : ℝ) :=
        mul_le_mul_of_nonneg_left hΔYY (mul_nonneg hc₁_nonneg hq_pos.le)
    _ ≤ ((twoParamGenDistSet a s E).card : ℝ) :=
        card_twoParamGenDistSet_ge_mul_of_sndSlice_bound hslice

/-- Asymptotic form of the two-parameter weighted degree-`s` distance-set lower bound: for every
dimension `d`, degree `2 ≤ s`, and density constant `0 < C`, there exists `0 < c` depending only
on `(d, s, C)` such that `c * |F| ^ 2 ≤ |Δ_{d, d}^s(E)|` across all finite fields `F` with
`(s : F) ≠ 0`, all nonzero weights `a : Fin d → F`, and all `E ⊆ F^d × F^d` satisfying
`C * |F| ^ ((3 * d + 1) / 2) ≤ |E|`. -/
theorem exists_const_card_twoParamGenDistSet_ge.{u}
    {d s : ℕ} (hs : 2 ≤ s) {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {F : Type u} [Field F] [Fintype F], (s : F) ≠ 0 →
        ∀ {a : Fin d → F}, (∀ i, a i ≠ 0) →
          ∀ (E : Finset ((Fin d → F) × (Fin d → F))),
            C * (Fintype.card F : ℝ) ^ ((3 * (d : ℝ) + 1) / 2) ≤ (E.card : ℝ) →
            c * (Fintype.card F : ℝ) ^ 2 ≤ ((twoParamGenDistSet a s E).card : ℝ) := by
  refine ⟨((C ^ 2 / 4) / (C ^ 2 / 4 + ((s - 1 : ℕ) : ℝ) ^ (2 * d))) ^ 2, by positivity, ?_⟩
  intro F instField instFin hs_char a ha E hE
  exact card_twoParamGenDistSet_ge hs hs_char ha hC hE

/-! ### 3. Characteristic-`p` (`s = p`) Frobenius hyperplane counterexamples -/

private noncomputable def zeroSumHyperplane3 (F : Type*) [AddCommMonoid F] [Fintype F] :
    Finset (Fin 3 → F) :=
  @Finset.filter (Fin 3 → F) (fun x ↦ ∑ i : Fin 3, x i = 0) (Classical.decPred _) Finset.univ

private theorem mem_zeroSumHyperplane3_iff {F : Type*} [AddCommMonoid F] [Fintype F]
    {x : Fin 3 → F} :
    x ∈ zeroSumHyperplane3 F ↔ ∑ i : Fin 3, x i = 0 := by
  simp [zeroSumHyperplane3]

/-- Over any finite field `F` of prime characteristic `p` (`2 ≤ p`), in dimension `d = 3` (`2 ≤ 3`)
with unit weights `a = 1`, the zero-sum hyperplane `H = {x ∈ F^3 : ∑ i, x_i = 0}` and product set
`E = H × F^3` satisfy:
1. `|H| = |F| ^ 2` (`|H| * |H| = |F| ^ (3 + 1)`), while `Δ^p(H, H) = {0}` has size `1`;
2. `|E| = |F| ^ ((3 * 3 + 1) / 2)` (`= |F| ^ 5`), while `Δ_{3, 3}^p(E) ⊆ {0} × F` has cardinality
   at most `|F|`. -/
theorem frob_hyperplane_twoParamGenDistSet_card_le
    {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [CharP F p] :
    ∃ (H : Finset (Fin 3 → F)) (E : Finset ((Fin 3 → F) × (Fin 3 → F))),
      (∀ x : Fin 3 → F, x ∈ H ↔ ∑ i : Fin 3, x i = 0) ∧
      E = H ×ˢ Finset.univ ∧
      H.card = Fintype.card F ^ 2 ∧
      (H.card : ℝ) * (H.card : ℝ) = (Fintype.card F : ℝ) ^ (3 + 1) ∧
      genDistSet (fun _ ↦ (1 : F)) p H H = {0} ∧
      (E.card : ℝ) = (Fintype.card F : ℝ) ^ ((3 * (3 : ℝ) + 1) / 2) ∧
      (twoParamGenDistSet (fun _ ↦ (1 : F)) p E).card ≤ Fintype.card F := by
  classical
  let H : Finset (Fin 3 → F) := zeroSumHyperplane3 F
  let E : Finset ((Fin 3 → F) × (Fin 3 → F)) := H ×ˢ Finset.univ
  let Φ : (Fin 2 → F) → (Fin 3 → F) := fun w ↦ Fin.cons (-∑ j : Fin 2, w j) w
  have hΦ_inj : Function.Injective Φ := fun w₁ w₂ h ↦ by
    simpa [Φ] using congrArg Fin.tail h
  have hH_eq : H = Finset.univ.image Φ := by
    ext x
    rw [mem_zeroSumHyperplane3_iff, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨Fin.tail x, ?_⟩, ?_⟩
    · have hx0 : x 0 = -∑ j : Fin 2, Fin.tail x j := by
        rw [Fin.sum_univ_succ] at hx
        exact eq_neg_of_add_eq_zero_left hx
      dsimp only [Φ]
      rw [← hx0, Fin.cons_self_tail]
    · rintro ⟨w, rfl⟩
      simp [Φ, Fin.sum_univ_succ]
  have hH_card : H.card = Fintype.card F ^ 2 := by
    rw [hH_eq, Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hH_prod : (H.card : ℝ) * (H.card : ℝ) = (Fintype.card F : ℝ) ^ (3 + 1) := by
    rw [hH_card]; push_cast; ring
  have hΔH : genDistSet (fun _ ↦ (1 : F)) p H H = {0} := by
    ext t
    rw [mem_genDistSet_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hx0 : ∑ i : Fin 3, x i = 0 := mem_zeroSumHyperplane3_iff.mp hx
      have hy0 : ∑ i : Fin 3, y i = 0 := mem_zeroSumHyperplane3_iff.mp hy
      rw [genDist_ones_char_apply p x y, hx0, hy0, sub_zero, zero_pow hp.out.ne_zero]
    · rintro rfl
      have h0 : (0 : Fin 3 → F) ∈ H := mem_zeroSumHyperplane3_iff.mpr (by simp)
      exact ⟨0, h0, 0, h0, genDist_self _ hp.out.one_lt.le 0⟩
  have hE_card : (E.card : ℝ) = (Fintype.card F : ℝ) ^ ((3 * (3 : ℝ) + 1) / 2) := by
    have hE_nat : E.card = Fintype.card F ^ 5 := by
      rw [Finset.card_product, hH_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      ring
    have hexp : (3 * (3 : ℝ) + 1) / 2 = ((5 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast hE_nat
  have hsub :
      twoParamGenDistSet (fun _ ↦ (1 : F)) p E ⊆ ({(0 : F)} : Finset F) ×ˢ Finset.univ := by
    intro uv huv
    rcases mem_twoParamGenDistSet_iff.mp huv with ⟨p₁, hp₁, p₂, hp₂, h₁, _⟩
    have hx₁ : ∑ i : Fin 3, p₁.1 i = 0 :=
      mem_zeroSumHyperplane3_iff.mp (Finset.mem_product.mp hp₁).1
    have hx₂ : ∑ i : Fin 3, p₂.1 i = 0 :=
      mem_zeroSumHyperplane3_iff.mp (Finset.mem_product.mp hp₂).1
    have huv1 : uv.1 = 0 := by
      rw [← h₁, genDist_ones_char_apply p p₁.1 p₂.1, hx₁, hx₂, sub_zero, zero_pow hp.out.ne_zero]
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr huv1, Finset.mem_univ _⟩
  have hΔE_le : (twoParamGenDistSet (fun _ ↦ (1 : F)) p E).card ≤ Fintype.card F := by
    calc (twoParamGenDistSet (fun _ ↦ (1 : F)) p E).card
        ≤ (({(0 : F)} : Finset F) ×ˢ (Finset.univ : Finset F)).card := Finset.card_le_card hsub
      _ = Fintype.card F := by simp
  exact ⟨H, E, fun _ ↦ mem_zeroSumHyperplane3_iff, rfl, hH_card, hH_prod, hΔH, hE_card, hΔE_le⟩

/-- For every prime `p` (`2 ≤ p`), omitting `(s : F) ≠ 0` at `s = p` in dimension `d = 3` with
density `C = 1` falsifies Vinh's asymptotic lower bound: no positive constant `c > 0` satisfies
`c * |F| ≤ |Δ^p(X, Y)|` across all finite fields `F : Type u` and nonzero weights `a`. -/
theorem not_exists_const_vinh_without_char_coprime.{u}
    {p : ℕ} [hp : Fact p.Prime] :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {F : Type u} [Field F] [Fintype F] {a : Fin 3 → F}, (∀ i, a i ≠ 0) →
        ∀ (X Y : Finset (Fin 3 → F)),
          (1 : ℝ) * (Fintype.card F : ℝ) ^ (3 + 1) ≤ (X.card : ℝ) * (Y.card : ℝ) →
          c * (Fintype.card F : ℝ) ≤ ((genDistSet a p X Y).card : ℝ) := by
  rintro ⟨c, hc_pos, hall⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt c⁻¹ hp1
  set k : ℕ := k₀ + 1
  have hk_ne : k ≠ 0 := Nat.succ_ne_zero k₀
  have hpk_gt : c⁻¹ < (p : ℝ) ^ k :=
    hk₀.trans_le (pow_le_pow_right₀ hp1.le (Nat.le_succ k₀))
  let F : Type u := ULift.{u} (GaloisField p k)
  let instFin : Fintype F := Fintype.ofFinite F
  have hcharG : CharP (GaloisField p k) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p k) p).mp inferInstance
  have instChar : CharP F p :=
    (ULift.ringEquiv (R := GaloisField p k)).toRingHom.charP ULift.ringEquiv.injective p
  have hcardF : @Fintype.card F instFin = p ^ k := by
    rw [← @Nat.card_eq_fintype_card F instFin, Nat.card_ulift]
    exact GaloisField.card p k hk_ne
  obtain ⟨H, _, _, _, _, hH_prod, hΔH, _, _⟩ :=
    @frob_hyperplane_twoParamGenDistSet_card_le p hp F inferInstance instFin instChar
  have hXY : (1 : ℝ) * (@Fintype.card F instFin : ℝ) ^ (3 + 1) ≤ (H.card : ℝ) * (H.card : ℝ) := by
    linarith [hH_prod]
  have hle := @hall F inferInstance instFin (fun _ ↦ (1 : F)) (fun _ ↦ one_ne_zero) H H hXY
  have hcard1 : ((genDistSet (fun _ ↦ (1 : F)) p H H).card : ℝ) = 1 := by
    classical
    rw [hΔH, Finset.card_singleton, Nat.cast_one]
  have hcpk_le : c * (p : ℝ) ^ k ≤ 1 := by
    rw [hcardF, Nat.cast_pow] at hle
    linarith [hle, hcard1]
  have hcpk_gt : 1 < c * (p : ℝ) ^ k := by
    have hm := mul_lt_mul_of_pos_left hpk_gt hc_pos
    rwa [mul_inv_cancel₀ hc_pos.ne'] at hm
  linarith

/-- For every prime `p` (`2 ≤ p`), omitting `(s : F) ≠ 0` at `s = p` in dimension `d = 3` (`2 ≤ 3`)
with density `C = 1` falsifies the two-parameter asymptotic lower bound: no positive constant
`c > 0` satisfies `c * |F| ^ 2 ≤ |Δ_{3, 3}^p(E)|` across all finite fields `F : Type u` and nonzero
weights `a`. -/
theorem not_exists_const_twoParamGenDistSet_without_char_coprime.{u}
    {p : ℕ} [hp : Fact p.Prime] :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {F : Type u} [Field F] [Fintype F] {a : Fin 3 → F}, (∀ i, a i ≠ 0) →
        ∀ (E : Finset ((Fin 3 → F) × (Fin 3 → F))),
          (1 : ℝ) * (Fintype.card F : ℝ) ^ ((3 * (3 : ℝ) + 1) / 2) ≤ (E.card : ℝ) →
          c * (Fintype.card F : ℝ) ^ 2 ≤ ((twoParamGenDistSet a p E).card : ℝ) := by
  rintro ⟨c, hc_pos, hall⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt c⁻¹ hp1
  set k : ℕ := k₀ + 1
  have hk_ne : k ≠ 0 := Nat.succ_ne_zero k₀
  have hpk_gt : c⁻¹ < (p : ℝ) ^ k :=
    hk₀.trans_le (pow_le_pow_right₀ hp1.le (Nat.le_succ k₀))
  let F : Type u := ULift.{u} (GaloisField p k)
  let instFin : Fintype F := Fintype.ofFinite F
  have hcharG : CharP (GaloisField p k) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p k) p).mp inferInstance
  have instChar : CharP F p :=
    (ULift.ringEquiv (R := GaloisField p k)).toRingHom.charP ULift.ringEquiv.injective p
  have hcardF : @Fintype.card F instFin = p ^ k := by
    rw [← @Nat.card_eq_fintype_card F instFin, Nat.card_ulift]
    exact GaloisField.card p k hk_ne
  obtain ⟨_, E, _, _, _, _, _, hE_card, hΔE_le⟩ :=
    @frob_hyperplane_twoParamGenDistSet_card_le p hp F inferInstance instFin instChar
  have hE_ge : (1 : ℝ) * (@Fintype.card F instFin : ℝ) ^ ((3 * (3 : ℝ) + 1) / 2) ≤
      (E.card : ℝ) := by
    linarith [hE_card]
  have hle := @hall F inferInstance instFin (fun _ ↦ (1 : F)) (fun _ ↦ one_ne_zero) E hE_ge
  have hΔE_real : ((twoParamGenDistSet (fun _ ↦ (1 : F)) p E).card : ℝ) ≤
      (@Fintype.card F instFin : ℝ) := by
    exact_mod_cast hΔE_le
  set q : ℝ := (@Fintype.card F instFin : ℝ)
  have hq_eq : q = (p : ℝ) ^ k := by
    dsimp only [q]
    rw [hcardF, Nat.cast_pow]
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hcq_gt : 1 < c * q := by
    rw [hq_eq]
    have hm := mul_lt_mul_of_pos_left hpk_gt hc_pos
    rwa [mul_inv_cancel₀ hc_pos.ne'] at hm
  have hcq2_gt : q < c * q ^ 2 := by
    calc q = 1 * q := (one_mul q).symm
      _ < (c * q) * q := mul_lt_mul_of_pos_right hcq_gt hq_pos
      _ = c * q ^ 2 := by ring
  linarith [hle, hΔE_real, hcq2_gt]

/-! ### 4. Concrete joint non-vacuity witness on `ZMod 5` (`d = 2`, `s = 3`) -/

/-- Concrete joint non-vacuity witness on `F = ZMod 5` in dimension `d = 2` (`2 ≤ d`) at cubic
degree `s = 3` (`2 ≤ s`, `(3 : ZMod 5) ≠ 0`) with unit weights `a = 1` and density `C = 2`: the
proper product subset `E = (F^2 \ {0}) × (F^2 \ {0})` of cardinality `576 < 625` satisfies
`2 * |ZMod 5| ^ ((3 * 2 + 1) / 2) ≤ |E|`, yields `(25 / 289 : ℝ) ≤ |Δ_{2, 2}^3(E)|` via
`card_twoParamGenDistSet_ge`, and spans all `25` distance pairs in `ZMod 5 × ZMod 5`. -/
theorem witness_twoParamGenDistSet_zmod5_cubic :
    ∃ E : Finset ((Fin 2 → ZMod 5) × (Fin 2 → ZMod 5)),
      E.card = 576 ∧
        E ⊂ Finset.univ ∧
        (2 : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ ((3 * (2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) ∧
        (25 / 289 : ℝ) ≤ ((twoParamGenDistSet (fun _ ↦ (1 : ZMod 5)) 3 E).card : ℝ) ∧
        (twoParamGenDistSet (fun _ ↦ (1 : ZMod 5)) 3 E).card = 25 := by
  let X : Finset (Fin 2 → ZMod 5) := Finset.univ.erase 0
  let E : Finset ((Fin 2 → ZMod 5) × (Fin 2 → ZMod 5)) := X ×ˢ X
  have hX_card : X.card = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    norm_num
  have hE_card : E.card = 576 := by
    rw [Finset.card_product, hX_card]
  have hE_ssub : E ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ E, fun heq ↦ ?_⟩
    have h625 : (Finset.univ : Finset ((Fin 2 → ZMod 5) × (Fin 2 → ZMod 5))).card = 625 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      norm_num
    rw [heq] at hE_card
    omega
  have hE_thresh :
      (2 : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ ((3 * (2 : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
    rw [ZMod.card, hE_card]
    have hexp : (3 * (2 : ℝ) + 1) / 2 = (3 : ℝ) + (1 / 2 : ℝ) := by norm_num
    have hrpow : ((5 : ℕ) : ℝ) ^ ((3 * (2 : ℝ) + 1) / 2) = 125 * Real.sqrt 5 := by
      rw [Nat.cast_ofNat, hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 5),
        show (5 : ℝ) ^ (3 : ℝ) = 125 by norm_num, ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt 5 ≤ 9 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hrpow]
    push_cast
    linarith
  have h3 : ((3 : ℕ) : ZMod 5) ≠ 0 := by decide
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have hbound := @card_twoParamGenDistSet_ge (ZMod 5) (@ZMod.instField 5 ⟨by decide⟩)
    inferInstance 2 3 (by decide) h3 (fun _ ↦ (1 : ZMod 5)) (fun _ ↦ h1)
    E (2 : ℝ) (by norm_num) hE_thresh
  have hbound' : (25 / 289 : ℝ) ≤ ((twoParamGenDistSet (fun _ ↦ (1 : ZMod 5)) 3 E).card : ℝ) := by
    rw [ZMod.card] at hbound; linarith
  have hfull : twoParamGenDistSet (fun _ ↦ (1 : ZMod 5)) 3 E = Finset.univ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_univ, iff_true, mem_twoParamGenDistSet_iff]
    have hpow9 : ∀ z : ZMod 5, (z ^ 3) ^ 3 = z := by decide
    have hmemX (z : ZMod 5) : ![z, (1 : ZMod 5)] ∈ X :=
      Finset.mem_erase.mpr ⟨fun h0 ↦ h1 (congrFun h0 1), Finset.mem_univ _⟩
    refine ⟨(![u ^ 3, 1], ![v ^ 3, 1]), Finset.mem_product.mpr ⟨hmemX _, hmemX _⟩,
      (![0, 1], ![0, 1]), Finset.mem_product.mpr ⟨hmemX _, hmemX _⟩, ?_, ?_⟩
    · simp [genDist_apply, Fin.sum_univ_two, hpow9 u]
    · simp [genDist_apply, Fin.sum_univ_two, hpow9 v]
  have hcard25 : (twoParamGenDistSet (fun _ ↦ (1 : ZMod 5)) 3 E).card = 25 := by
    rw [hfull, Finset.card_univ, Fintype.card_prod, ZMod.card]
  exact ⟨E, hE_card, hE_ssub, hE_thresh, hbound', hcard25⟩

end Papers.arxiv_2101_10959
