module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cizma, Nati Linial, "Irreducible
   nonmetrizable path systems in graphs", arXiv:2104.08770, https://arxiv.org/abs/2104.08770,
   DOI: https://doi.org/10.1002/jgt.22854. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.PerelmuterSum
public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Character Sums and Common Neighbors in Paley Graphs

This module formalizes the multiplicative character sum estimates and common-neighbor counts in
Paley graphs `FiniteField.paleyGraph (ZMod p) hp4` from Section 2 of Cizma and Linial
(`arXiv:2104.08770`):
- `quadraticChar_prod_sub_sum_abs_le` and `legendreSym_prod_sub_sum_abs_le`
  (``): Weil/Burgess multiplicative character sum bound over `ZMod p`,
  proved from `ZMod.norm_sum_mulChar_prod_sub_le` under standard Lean axioms.
- `quadraticChar_sub_mul_sub_sum`: exact pair sum evaluation
  `∑ i : ZMod p, quadraticChar (ZMod p) (a - i) * quadraticChar (ZMod p) (b - i) = -1` for
  distinct `a, b : ZMod p`.
- `commonNeighborsDiff`, `card_commonNeighborsDiff_sub_le_sharp`, and
  `card_commonNeighborsDiff_sub_le` (``): sharp bound
  `|#(commonNeighborsDiff hp4 x y z) - p / 8| ≤ (1 / 4) * √p + 9 / 8` and the paper bound
  `≤ 5 * √p + 1` for distinct vertices `x, y, z`.

## Main declarations

- `Papers.arxiv_2104_08770.quadraticChar_prod_sub_sum_abs_le`
- `Papers.arxiv_2104_08770.legendreSym_prod_sub_sum_abs_le_finset`
- `Papers.arxiv_2104_08770.legendreSym_prod_sub_sum_abs_le`
- `Papers.arxiv_2104_08770.quadraticChar_sub_mul_sub_sum`
- `Papers.arxiv_2104_08770.commonNeighborsDiff`
- `Papers.arxiv_2104_08770.commonNeighborsDiff_def`
- `Papers.arxiv_2104_08770.mem_commonNeighborsDiff_iff`
- `Papers.arxiv_2104_08770.card_commonNeighborsDiff_sub_le_sharp`
- `Papers.arxiv_2104_08770.card_commonNeighborsDiff_sub_le`

## Source correspondence

- `PaleySystems.tex`:
  - Section 2 (``): `quadraticChar_prod_sub_sum_abs_le`,
    `legendreSym_prod_sub_sum_abs_le_finset`, `legendreSym_prod_sub_sum_abs_le`.
  - Section 2 (``): `commonNeighborsDiff`,
    `card_commonNeighborsDiff_sub_le_sharp`, `card_commonNeighborsDiff_sub_le`.

## Formalization Notes

In the proof of `` in `PaleySystems.tex`, the expanded display omits
the overall factor `1/8` in front of the character sum; restoring it yields the sharper bound
`(1 / 4) * √p + 9 / 8` (and hence `5 * √p + 1` in the lemma statement).
-/

public section

namespace Papers.arxiv_2104_08770

open FiniteField
open scoped Finset

section BurgessBound

/-- Weil multiplicative character sum bound (``) for `quadraticChar` over
`ZMod p` with `p` an odd prime and nonempty finite subset `A ⊆ ZMod p`. -/
theorem quadraticChar_prod_sub_sum_abs_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    |∑ x : ZMod p, ∏ a ∈ A, (quadraticChar (ZMod p) (x - a) : ℝ)| ≤
      ((A.card : ℝ) - 1) * Real.sqrt p := by
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hp_rc : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).symm ▸ hp2
  have hχ : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hp_rc)
  have hbound := ZMod.norm_sum_mulChar_prod_sub_le hχ hA
  have hsum : (∑ x : ZMod p, χ (∏ a ∈ A, (x - a))) =
      ((∑ x : ZMod p, ∏ a ∈ A, (quadraticChar (ZMod p) (x - a) : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [χ]
  rwa [hsum, Complex.norm_real, Real.norm_eq_abs] at hbound

private lemma legendreSym_val_sub_val {p : ℕ} [Fact p.Prime] (x a : ZMod p) :
    legendreSym p ((x.val : ℤ) - (a.val : ℤ)) = quadraticChar (ZMod p) (x - a) := by
  change quadraticChar (ZMod p) (((x.val : ℤ) - (a.val : ℤ) : ℤ) : ZMod p) = _
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `Finset`-indexed Legendre symbol form of the Weil character sum bound. -/
theorem legendreSym_prod_sub_sum_abs_le_finset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    |∑ x : ZMod p, ∏ a ∈ A, (legendreSym p ((x.val : ℤ) - (a.val : ℤ)) : ℝ)| ≤
      ((A.card : ℝ) - 1) * Real.sqrt p := by
  have hcongr : (∑ x : ZMod p, ∏ a ∈ A, (legendreSym p ((x.val : ℤ) - (a.val : ℤ)) : ℝ)) =
      ∑ x : ZMod p, ∏ a ∈ A, (quadraticChar (ZMod p) (x - a) : ℝ) := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    rw [legendreSym_val_sub_val]
  rw [hcongr]
  exact quadraticChar_prod_sub_sum_abs_le hp2 hA

/-- Weil/Burgess character sum bound (``) in Legendre symbol form for
distinct elements `a : Fin k → ZMod p` with `k > 0`. -/
theorem legendreSym_prod_sub_sum_abs_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : 0 < k) {a : Fin k → ZMod p} (ha : Function.Injective a) :
    |∑ x : ZMod p, ∏ i : Fin k, (legendreSym p ((x.val : ℤ) - (a i).val) : ℝ)| ≤
      ((k : ℝ) - 1) * Real.sqrt p := by
  let A : Finset (ZMod p) := Finset.univ.image a
  have hA : A.Nonempty := ⟨a ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcard : A.card = k := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_fin]
  have hprod : ∀ x : ZMod p,
      (∏ i : Fin k, (legendreSym p ((x.val : ℤ) - (a i).val) : ℝ)) =
        ∏ b ∈ A, (legendreSym p ((x.val : ℤ) - (b.val : ℤ)) : ℝ) := fun x ↦
    (Finset.prod_image (s := (Finset.univ : Finset (Fin k)))
      (f := fun b : ZMod p ↦ (legendreSym p ((x.val : ℤ) - (b.val : ℤ)) : ℝ))
      (fun i _ j _ h ↦ ha h)).symm
  simpa only [Finset.sum_congr rfl fun x _ ↦ hprod x, hcard] using
    legendreSym_prod_sub_sum_abs_le_finset hp2 hA

end BurgessBound

section PairSum

/-- Exact pair sum identity for `quadraticChar (ZMod p)` at distinct shifts `a ≠ b`:
`∑ i : ZMod p, quadraticChar (ZMod p) (a - i) * quadraticChar (ZMod p) (b - i) = -1`. -/
theorem quadraticChar_sub_mul_sub_sum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a b : ZMod p} (hab : a ≠ b) :
    ∑ i : ZMod p, quadraticChar (ZMod p) (a - i) * quadraticChar (ZMod p) (b - i) = -1 := by
  have hp_rc : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).symm ▸ hp2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have ha0 : quadraticChar (ZMod p) (a - a) * quadraticChar (ZMod p) (b - a) = 0 := by
    simp
  rw [ha0, zero_add]
  have hrew :
      (∑ i ∈ Finset.univ.erase a,
          quadraticChar (ZMod p) (a - i) * quadraticChar (ZMod p) (b - i)) =
        ∑ i ∈ Finset.univ.erase a, quadraticChar (ZMod p) (1 + (a - b) * (i - a)⁻¹) := by
    refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
    have hi : i - a ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hi_mem)
    have halg : (a - i) * (b - i) = (i - a) ^ 2 * (1 + (a - b) * (i - a)⁻¹) := by
      calc
        (a - i) * (b - i) = (i - a) * (i - a) + (i - a) * (a - b) := by ring
        _ = (i - a) ^ 2 * 1 + (i - a) ^ 2 * ((a - b) * (i - a)⁻¹) := by
          congr 1
          · ring
          · have hcancel : (i - a) ^ 2 * ((a - b) * (i - a)⁻¹) = (i - a) * (a - b) := by
              rw [pow_two, mul_assoc, mul_left_comm (i - a) (a - b) (i - a)⁻¹,
                mul_inv_cancel₀ hi, mul_one]
            exact hcancel.symm
        _ = (i - a) ^ 2 * (1 + (a - b) * (i - a)⁻¹) := by ring
    rw [← map_mul, halg, map_mul, quadraticChar_sq_one' hi, one_mul]
  rw [hrew]
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hbij :
      (∑ i ∈ Finset.univ.erase a, quadraticChar (ZMod p) (1 + (a - b) * (i - a)⁻¹)) =
        ∑ t ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) t := by
    refine Finset.sum_bij (fun i _ ↦ 1 + (a - b) * (i - a)⁻¹) ?_ ?_ ?_ ?_
    · intro i hi_mem
      have hi : i - a ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hi_mem)
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro ht
      have h0 : (a - b) * (i - a)⁻¹ = 0 := by
        have hsub := congrArg (· - 1) ht
        simpa [add_sub_cancel_left] using hsub
      exact (mul_ne_zero hab' (inv_ne_zero hi)) h0
    · intro i _ j _ hij
      have hmul : (a - b) * (i - a)⁻¹ = (a - b) * (j - a)⁻¹ := by
        have hsub := congrArg (· - 1) hij
        simpa [add_sub_cancel_left] using hsub
      have hinv : (i - a)⁻¹ = (j - a)⁻¹ := mul_left_cancel₀ hab' hmul
      have hsub : i - a = j - a := inv_injective hinv
      exact sub_left_inj.mp hsub
    · intro t ht_mem
      have ht : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht_mem)
      refine ⟨a + (a - b) * (t - 1)⁻¹, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have h0 : (a - b) * (t - 1)⁻¹ = 0 := by
          have hsub := congrArg (· - a) heq
          simpa [add_sub_cancel_left] using hsub
        exact (mul_ne_zero hab' (inv_ne_zero ht)) h0
      · have heq : (a + (a - b) * (t - 1)⁻¹ - a) = (a - b) * (t - 1)⁻¹ := by ring
        rw [heq, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hab', one_mul]
        ring
    · intro _ _; rfl
  rw [hbij]
  have hsum := quadraticChar_sum_zero hp_rc
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ZMod p)),
    MulChar.map_one] at hsum
  linarith

end PairSum

section CommonNeighbors

/-- Computable `DecidableRel` instance for adjacency in `FiniteField.paleyGraph (ZMod p) hp4`
via `quadraticChar (ZMod p) (a - b) = 1`. -/
scoped instance instDecidableRelPaleyGraphZMod {p : ℕ} [Fact p.Prime]
    (hp4 : Fintype.card (ZMod p) % 4 = 1) :
    DecidableRel (paleyGraph (ZMod p) hp4).Adj := fun a b ↦
  decidable_of_iff (quadraticChar (ZMod p) (a - b) = 1)
    (paleyGraph_adj_iff_quadraticChar_eq_one hp4).symm

/-- The set of vertices in `FiniteField.paleyGraph (ZMod p) hp4` adjacent to both `x` and `y`
and not adjacent to `z`: `(Γ(x) ∩ Γ(y)) \ Γ(z)`. -/
@[expose]
def commonNeighborsDiff {p : ℕ} [Fact p.Prime]
    (hp4 : Fintype.card (ZMod p) % 4 = 1) (x y z : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter fun i ↦
    (paleyGraph (ZMod p) hp4).Adj x i ∧
    (paleyGraph (ZMod p) hp4).Adj y i ∧
    ¬ (paleyGraph (ZMod p) hp4).Adj z i

/-- Definitional equality for `commonNeighborsDiff`. -/
lemma commonNeighborsDiff_def {p : ℕ} [Fact p.Prime] (hp4 : Fintype.card (ZMod p) % 4 = 1)
    (x y z : ZMod p) :
    commonNeighborsDiff hp4 x y z =
      Finset.univ.filter fun i ↦
        (paleyGraph (ZMod p) hp4).Adj x i ∧
        (paleyGraph (ZMod p) hp4).Adj y i ∧
        ¬ (paleyGraph (ZMod p) hp4).Adj z i := rfl

/-- Membership characterization for `commonNeighborsDiff`. -/
@[simp, grind =]
lemma mem_commonNeighborsDiff_iff {p : ℕ} [Fact p.Prime] (hp4 : Fintype.card (ZMod p) % 4 = 1)
    {x y z i : ZMod p} :
    i ∈ commonNeighborsDiff hp4 x y z ↔
      (paleyGraph (ZMod p) hp4).Adj x i ∧
      (paleyGraph (ZMod p) hp4).Adj y i ∧
      ¬ (paleyGraph (ZMod p) hp4).Adj z i := by
  rw [commonNeighborsDiff_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

private lemma one_add_quadraticChar_bounds {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    0 ≤ 1 + (quadraticChar (ZMod p) a : ℝ) ∧ 1 + (quadraticChar (ZMod p) a : ℝ) ≤ 2 := by
  rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h <;> simp [h]; norm_num

private lemma one_sub_quadraticChar_bounds {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    0 ≤ 1 - (quadraticChar (ZMod p) a : ℝ) ∧ 1 - (quadraticChar (ZMod p) a : ℝ) ≤ 2 := by
  rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h <;> simp [h]; norm_num

private lemma quadraticChar_sum_sub_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    ∑ i : ZMod p, (quadraticChar (ZMod p) (a - i) : ℝ) = 0 := by
  have hp_rc : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).symm ▸ hp2
  have h1 : (∑ i : ZMod p, (quadraticChar (ZMod p) (a - i) : ℝ)) =
      ∑ t : ZMod p, (quadraticChar (ZMod p) t : ℝ) :=
    (Equiv.subLeft a).sum_comp fun t ↦ (quadraticChar (ZMod p) t : ℝ)
  rw [h1]
  exact_mod_cast quadraticChar_sum_zero hp_rc

/-- Sharp common-neighbors estimate in the Paley graph on `ZMod p` for distinct vertices
`x, y, z`: `|#(commonNeighborsDiff hp4 x y z) - p / 8| ≤ (1 / 4) * √p + 9 / 8`. -/
theorem card_commonNeighborsDiff_sub_le_sharp {p : ℕ} [Fact p.Prime]
    (hp4 : Fintype.card (ZMod p) % 4 = 1) {x y z : ZMod p}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    |(#(commonNeighborsDiff hp4 x y z) : ℝ) - (p : ℝ) / 8| ≤
      (1 / 4 : ℝ) * Real.sqrt p + 9 / 8 := by
  have hp_card : Fintype.card (ZMod p) = p := ZMod.card p
  have hp4_p : p % 4 = 1 := hp_card ▸ hp4
  have hp2 : p ≠ 2 := by omega
  let S := commonNeighborsDiff hp4 x y z
  let term : ZMod p → ℝ := fun i ↦
    (1 + (quadraticChar (ZMod p) (x - i) : ℝ)) *
    (1 + (quadraticChar (ZMod p) (y - i) : ℝ)) *
    (1 - (quadraticChar (ZMod p) (z - i) : ℝ))
  let err : ZMod p → ℝ := fun i ↦
    8 * (if i ∈ S then (1 : ℝ) else 0) - term i
  have herr_outside : ∀ i : ZMod p, i ∉ ({x, y, z} : Finset (ZMod p)) → err i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases hi with ⟨hix, hiy, hiz⟩
    have hxi : x - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hix)
    have hyi : y - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hiy)
    have hzi : z - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hiz)
    have hmem : i ∈ S ↔ quadraticChar (ZMod p) (x - i) = 1 ∧
        quadraticChar (ZMod p) (y - i) = 1 ∧ quadraticChar (ZMod p) (z - i) ≠ 1 := by
      simp only [S, mem_commonNeighborsDiff_iff,
        paleyGraph_adj_iff_quadraticChar_eq_one hp4]
    rcases quadraticChar_dichotomy hxi with hx1 | hx1 <;>
      rcases quadraticChar_dichotomy hyi with hy1 | hy1 <;>
      rcases quadraticChar_dichotomy hzi with hz1 | hz1 <;>
      · simp only [err, term, hmem, hx1, hy1, hz1]
        norm_num
  have herr_x : -4 ≤ err x ∧ err x ≤ 0 := by
    have hxS : x ∉ S := by
      simp [S, mem_commonNeighborsDiff_iff]
    have hterm : term x =
        (1 + (quadraticChar (ZMod p) (y - x) : ℝ)) *
        (1 - (quadraticChar (ZMod p) (z - x) : ℝ)) := by
      simp [term]
    have h1 := one_add_quadraticChar_bounds (y - x)
    have h2 := one_sub_quadraticChar_bounds (z - x)
    have hmul0 : 0 ≤ (1 + (quadraticChar (ZMod p) (y - x) : ℝ)) *
        (1 - (quadraticChar (ZMod p) (z - x) : ℝ)) := mul_nonneg h1.1 h2.1
    have hmul4 : (1 + (quadraticChar (ZMod p) (y - x) : ℝ)) *
        (1 - (quadraticChar (ZMod p) (z - x) : ℝ)) ≤ 4 := by nlinarith
    simp only [err, hxS, ↓reduceIte, mul_zero, zero_sub, hterm]
    constructor <;> linarith
  have herr_y : -4 ≤ err y ∧ err y ≤ 0 := by
    have hyS : y ∉ S := by
      simp [S, mem_commonNeighborsDiff_iff]
    have hterm : term y =
        (1 + (quadraticChar (ZMod p) (x - y) : ℝ)) *
        (1 - (quadraticChar (ZMod p) (z - y) : ℝ)) := by
      simp [term]
    have h1 := one_add_quadraticChar_bounds (x - y)
    have h2 := one_sub_quadraticChar_bounds (z - y)
    have hmul0 : 0 ≤ (1 + (quadraticChar (ZMod p) (x - y) : ℝ)) *
        (1 - (quadraticChar (ZMod p) (z - y) : ℝ)) := mul_nonneg h1.1 h2.1
    have hmul4 : (1 + (quadraticChar (ZMod p) (x - y) : ℝ)) *
        (1 - (quadraticChar (ZMod p) (z - y) : ℝ)) ≤ 4 := by nlinarith
    simp only [err, hyS, ↓reduceIte, mul_zero, zero_sub, hterm]
    constructor <;> linarith
  have herr_z : 0 ≤ err z ∧ err z ≤ 4 := by
    have hxz0 : x - z ≠ 0 := sub_ne_zero.mpr hxz
    have hyz0 : y - z ≠ 0 := sub_ne_zero.mpr hyz
    have hzz : quadraticChar (ZMod p) (z - z) = 0 := by simp
    have hmem : z ∈ S ↔
        quadraticChar (ZMod p) (x - z) = 1 ∧ quadraticChar (ZMod p) (y - z) = 1 := by
      simp only [S, mem_commonNeighborsDiff_iff,
        paleyGraph_adj_iff_quadraticChar_eq_one hp4, hzz]
      norm_num
    rcases quadraticChar_dichotomy hxz0 with hx1 | hx1 <;>
      rcases quadraticChar_dichotomy hyz0 with hy1 | hy1 <;>
      · simp only [err, term, hmem, hzz, hx1, hy1]
        norm_num
  have hsum_err_eq : (∑ i : ZMod p, err i) = err x + err y + err z := by
    have hsub : (∑ i : ZMod p, err i) = ∑ i ∈ ({x, y, z} : Finset (ZMod p)), err i := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      exact herr_outside i hi
    rw [hsub, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [hyz]
    · simp [hxz, hxy]
  have hsum_err_abs : |∑ i : ZMod p, err i| ≤ 8 := by
    rw [hsum_err_eq, abs_le]
    constructor <;> linarith
  have hsum_ind : (∑ i : ZMod p, 8 * (if i ∈ S then (1 : ℝ) else 0)) = 8 * (#S : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_err_split :
      (∑ i : ZMod p, err i) = 8 * (#S : ℝ) - ∑ i : ZMod p, term i := by
    simp only [err, Finset.sum_sub_distrib, hsum_ind]
  have h1 : (∑ _i : ZMod p, (1 : ℝ)) = (p : ℝ) := by
    simp [hp_card]
  have h2x := quadraticChar_sum_sub_eq_zero hp2 x
  have h2y := quadraticChar_sum_sub_eq_zero hp2 y
  have h2z := quadraticChar_sum_sub_eq_zero hp2 z
  have hxy_sum : (∑ i : ZMod p,
      (quadraticChar (ZMod p) (x - i) : ℝ) * (quadraticChar (ZMod p) (y - i) : ℝ)) = -1 := by
    exact_mod_cast quadraticChar_sub_mul_sub_sum hp2 hxy
  have hxz_sum : (∑ i : ZMod p,
      (quadraticChar (ZMod p) (x - i) : ℝ) * (quadraticChar (ZMod p) (z - i) : ℝ)) = -1 := by
    exact_mod_cast quadraticChar_sub_mul_sub_sum hp2 hxz
  have hyz_sum : (∑ i : ZMod p,
      (quadraticChar (ZMod p) (y - i) : ℝ) * (quadraticChar (ZMod p) (z - i) : ℝ)) = -1 := by
    exact_mod_cast quadraticChar_sub_mul_sub_sum hp2 hyz
  have hneg1 : quadraticChar (ZMod p) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  let T : ℝ := ∑ i : ZMod p,
    (quadraticChar (ZMod p) (x - i) : ℝ) *
    (quadraticChar (ZMod p) (y - i) : ℝ) *
    (quadraticChar (ZMod p) (z - i) : ℝ)
  have hT_eq : T = ∑ i : ZMod p,
      ∏ a ∈ ({x, y, z} : Finset (ZMod p)), (quadraticChar (ZMod p) (i - a) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_insert (by simp [hyz]),
      Finset.prod_singleton]
    have hmul_eq : (x - i) * (y - i) * (z - i) = (-1) * ((i - x) * (i - y) * (i - z)) := by ring
    have hchar : quadraticChar (ZMod p) (x - i) * quadraticChar (ZMod p) (y - i) *
          quadraticChar (ZMod p) (z - i) =
        quadraticChar (ZMod p) (i - x) * quadraticChar (ZMod p) (i - y) *
          quadraticChar (ZMod p) (i - z) := by
      rw [← map_mul, ← map_mul, hmul_eq, map_mul, hneg1, one_mul, map_mul, map_mul]
    have hcharR : ((quadraticChar (ZMod p) (x - i) * quadraticChar (ZMod p) (y - i) *
          quadraticChar (ZMod p) (z - i) : ℤ) : ℝ) =
        ((quadraticChar (ZMod p) (i - x) * quadraticChar (ZMod p) (i - y) *
          quadraticChar (ZMod p) (i - z) : ℤ) : ℝ) := by
      exact_mod_cast hchar
    push_cast at hcharR
    linarith
  have hT_abs : |T| ≤ 2 * Real.sqrt p := by
    rw [hT_eq]
    have hcard3 : ({x, y, z} : Finset (ZMod p)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hb := quadraticChar_prod_sub_sum_abs_le hp2 (Finset.insert_nonempty x {y, z})
    rw [hcard3] at hb
    norm_num at hb
    exact hb
  have hterm_expand : (∑ i : ZMod p, term i) = (p : ℝ) + 1 - T := by
    have hpt : ∀ i : ZMod p, term i =
        1 + (quadraticChar (ZMod p) (x - i) : ℝ) + (quadraticChar (ZMod p) (y - i) : ℝ) -
          (quadraticChar (ZMod p) (z - i) : ℝ) +
          ((quadraticChar (ZMod p) (x - i) : ℝ) * (quadraticChar (ZMod p) (y - i) : ℝ) -
            (quadraticChar (ZMod p) (x - i) : ℝ) * (quadraticChar (ZMod p) (z - i) : ℝ) -
            (quadraticChar (ZMod p) (y - i) : ℝ) * (quadraticChar (ZMod p) (z - i) : ℝ)) -
          (quadraticChar (ZMod p) (x - i) : ℝ) * (quadraticChar (ZMod p) (y - i) : ℝ) *
            (quadraticChar (ZMod p) (z - i) : ℝ) := fun i ↦ by
      simp only [term]; ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      h1, h2x, h2y, h2z, hxy_sum, hxz_sum, hyz_sum]
    dsimp only [T]
    ring
  have h8 : |8 * (#S : ℝ) - (p : ℝ)| ≤ 2 * Real.sqrt p + 9 := by
    have hdiff : 8 * (#S : ℝ) - (p : ℝ) = (∑ i : ZMod p, err i) + (1 - T) := by linarith
    rw [hdiff]
    calc
      |(∑ i : ZMod p, err i) + (1 - T)|
          ≤ |∑ i : ZMod p, err i| + |1 - T| := abs_add_le _ _
      _ ≤ |∑ i : ZMod p, err i| + (|(1 : ℝ)| + |T|) := by
        gcongr
        exact abs_sub _ _
      _ ≤ 8 + (1 + 2 * Real.sqrt p) := by
        norm_num
        linarith
      _ = 2 * Real.sqrt p + 9 := by ring
  have hdiv : |(#S : ℝ) - (p : ℝ) / 8| = |8 * (#S : ℝ) - (p : ℝ)| / 8 := by
    rw [show (#S : ℝ) - (p : ℝ) / 8 = (8 * (#S : ℝ) - (p : ℝ)) / 8 by ring, abs_div]
    norm_num
  rw [hdiv]
  linarith

/-- Paper bound for ``:
`|#(commonNeighborsDiff hp4 x y z) - p / 8| ≤ 5 * √p + 1`. -/
theorem card_commonNeighborsDiff_sub_le {p : ℕ} [Fact p.Prime]
    (hp4 : Fintype.card (ZMod p) % 4 = 1) {x y z : ZMod p}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    |(#(commonNeighborsDiff hp4 x y z) : ℝ) - (p : ℝ) / 8| ≤ 5 * Real.sqrt p + 1 := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hsqrt : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr h1
  exact (card_commonNeighborsDiff_sub_le_sharp hp4 hxy hxz hyz).trans (by linarith)

end CommonNeighbors

end Papers.arxiv_2104_08770
