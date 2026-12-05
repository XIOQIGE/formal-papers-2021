module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor,
Caitlin Owens, and Yewen Sun, "Distance in Latin Squares", arXiv:2107.06437,
https://arxiv.org/abs/2107.06437. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.FinEquiv

/-!
# Distance in Latin Squares: Core Definitions, Number-Theoretic Lemmas, and Witnesses

Foundational definitions, `Fin n` / `ZMod n` bridges, Section 1 number theory, shift-by-`k`,
circulant, back-circulant, pandiagonal, and `(a, b)`-Sudoku Latin squares, extremal inner
distances, and concrete `5 × 5` witnesses from Omar A. Garcia (Omar Aceval), Paige Beidelman,
Jieqi Di, James Hammer, Mitchel O'Connor, Caitlin Owens, and Yewen Sun, *Distance in Latin Squares*
(`arXiv:2107.06437`, `main.tex`, `lines 85–190`, `323–332`,
`399–455`).

## Main declarations

* `finToZMod`, `zmodToFin`, `gcd_dvd_of_mul_modEq`, `div_gcd_dvd_of_mul_modEq_zero`,
  `coprime_increment_bijective`, `image_coprime_increment`, `image_coprime_increment_Icc`,
  `gcd_mul_sub_div_two`, `HorizAdj`, `VertAdj`, `GridAdj`, `gridAdj_zero_zero_zero_one`,
  `gridAdj_filter_nonempty`: `Fin n ≃+ ZMod n`, Section 1 lemmas, and grid adjacency.
* `adjDist`, `adjDist_eq_valMinAbs`, `adjDist_eq_min_zmod`, `adjDist_eq_one_based`,
  `adjDist_eq_iff`, `adjDist_eq_half_iff`, `eq_of_adjDist_eq_half`, `adjDist_eq_half_sub_one_iff`,
  `adjDist_eq_or_eq_of_ge_odd`, `adjDist_eq_or_eq_of_ge_even`, `card_filter_adjDist_eq_le`,
  `card_filter_adjDist_eq_half_even`, `card_filter_adjDist_ge_half_sub_three_odd`,
  `card_filter_adjDist_ge_half_sub_two_even`: adjacent distance and neighbor-count bounds.
* `innerDist`, `innerDist_eq_inf'`, `le_innerDist_iff`, `innerDist_le_of_gridAdj`,
  `exists_gridAdj_innerDist_eq`, `one_le_innerDist`, `innerDist_transpose`, `shiftSymbols`,
  `negSymbols`, `innerDist_shiftSymbols`, `innerDist_negSymbols`, `maxInnerDist`,
  `bddAbove_innerDist`, `innerDist_le_maxInnerDist`, `le_maxInnerDist_of_exists`,
  `exists_latinSquare_innerDist_eq_maxInnerDist`, `IsShiftBy`, `IsCirculant`, `IsBackCirculant`,
  `shiftBySquare`, `isShiftBy_shiftBySquare`, `circulantSquare`, `backCirculantSquare`,
  `isCirculant_circulantSquare`, `isBackCirculant_backCirculantSquare`: `MiD(L_n)` & shift squares.
* `IsPandiagonal`, `isPandiagonal_iff`, `isPandiagonal_iff_injective`, `IsPandiagonal.transpose`,
  `pandiagMaxInnerDist`, `bddAbove_pandiagInnerDist`, `innerDist_le_pandiagMaxInnerDist`,
  `le_pandiagMaxInnerDist_of_exists`, `exists_pandiagonal_innerDist_eq_pandiagMaxInnerDist`,
  `bandIndex`, `stackIndex`, `IsSudoku`, `isSudoku_iff`, `isSudoku_iff_bijective_block`,
  `IsSudoku.transpose`, `exists_sudoku`, `sudokuMaxInnerDist`, `bddAbove_sudokuInnerDist`,
  `innerDist_le_sudokuMaxInnerDist`, `le_sudokuMaxInnerDist_of_exists`,
  `exists_sudoku_innerDist_eq_sudokuMaxInnerDist`: `MiD(P_n)` and `MiD(L_{a,b})`.
* `fig1Square`, `isBackCirculant_fig1Square`, `fig1Square_adjDist_eq_one`,
  `fig1Square_innerDist_eq_one`, `fig2Circulant`, `isCirculant_fig2Circulant`,
  `fig2Circulant_innerDist_eq_one`, `fig2Shift2`, `isShiftBy_fig2Shift2`,
  `fig2Shift2_innerDist_eq_one`, `fig2Shift3`, `isShiftBy_fig2Shift3`,
  `fig2Shift3_innerDist_eq_one`, `fig2_entry_one_zero`: Figure 1 and Figure 2 `5 × 5` witnesses.

## Source correspondence

`main.tex`: Section 1 (`lines 92–160`), Figure 1,
Figure 2, Theorems 1.1–1.3, Section 3 (`399–405`), Section 4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_06437

open LatinSquare

/-! ### `Fin n` and `ZMod n` Equivalence -/

section ZModBridge

/-- Canonical additive equivalence `Fin n ≃+ ZMod n` for nonzero `n`. -/
def finToZMod (n : ℕ) [NeZero n] : Fin n ≃+ ZMod n := (ZMod.finEquiv n).toAddEquiv
/-- Canonical additive equivalence `ZMod n ≃+ Fin n` for nonzero `n`. -/
def zmodToFin (n : ℕ) [NeZero n] : ZMod n ≃+ Fin n := (finToZMod n).symm
/-- Definitional unfolding of `LatinSquare.finToZMod`. -/
lemma finToZMod_def (n : ℕ) [NeZero n] : finToZMod n = (ZMod.finEquiv n).toAddEquiv := rfl
/-- Definitional unfolding of `LatinSquare.zmodToFin`. -/
lemma zmodToFin_def (n : ℕ) [NeZero n] : zmodToFin n = (finToZMod n).symm := rfl
/-- Evaluating `finToZMod n` at `x : Fin n` yields `((x : ℕ) : ZMod n)`. -/
lemma finToZMod_apply {n : ℕ} [NeZero n] (x : Fin n) : finToZMod n x = ((x : ℕ) : ZMod n) :=
  ZMod.finEquiv_apply x
/-- The `ZMod.val` of `finToZMod n x` equals `(x : ℕ)`. -/
@[simp, grind =] lemma finToZMod_val {n : ℕ} [NeZero n] (x : Fin n) :
    (finToZMod n x).val = (x : ℕ) := by rw [finToZMod_apply, ZMod.val_natCast_of_lt x.isLt]
/-- The `Fin.val` of `zmodToFin n z` equals `z.val`. -/
@[simp, grind =] lemma zmodToFin_apply_val {n : ℕ} [NeZero n] (z : ZMod n) :
    ((zmodToFin n z : Fin n) : ℕ) = z.val := ZMod.finEquiv_symm_apply_val z
/-- Applying `finToZMod n` after `zmodToFin n` is the identity on `ZMod n`. -/
@[simp] lemma finToZMod_zmodToFin {n : ℕ} [NeZero n] (z : ZMod n) :
    finToZMod n (zmodToFin n z) = z := (finToZMod n).apply_symm_apply z
/-- Applying `zmodToFin n` after `finToZMod n` is the identity on `Fin n`. -/
@[simp] lemma zmodToFin_finToZMod {n : ℕ} [NeZero n] (x : Fin n) :
    zmodToFin n (finToZMod n x) = x := (finToZMod n).symm_apply_apply x
/-- `finToZMod n` sends `1 : Fin n` to `1 : ZMod n`. -/
@[simp] lemma finToZMod_one {n : ℕ} [NeZero n] : finToZMod n 1 = 1 :=
  open Fin.CommRing in map_one (ZMod.finEquiv n)
/-- `zmodToFin n` sends `1 : ZMod n` to `1 : Fin n`. -/
@[simp] lemma zmodToFin_one {n : ℕ} [NeZero n] : zmodToFin n 1 = 1 := by
  apply (finToZMod n).injective; simp
open Fin.NatCast in
/-- `finToZMod n` sends `(k : Fin n)` to `(k : ZMod n)`. -/
@[simp] lemma finToZMod_natCast {n : ℕ} [NeZero n] (k : ℕ) :
    finToZMod n (k : Fin n) = (k : ZMod n) := by
  rw [finToZMod_apply, Fin.val_natCast, ZMod.natCast_mod]
open Fin.NatCast in
/-- `zmodToFin n` sends `(k : ZMod n)` to `(k : Fin n)`. -/
@[simp] lemma zmodToFin_natCast {n : ℕ} [NeZero n] (k : ℕ) :
    zmodToFin n (k : ZMod n) = (k : Fin n) := by
  apply (finToZMod n).injective; simp
/-- The `Fin.val` of `zmodToFin n (k : ZMod n)` for `k : ℤ` is `(k % n).toNat`. -/
lemma zmodToFin_intCast_val {n : ℕ} [NeZero n] (k : ℤ) :
    ((zmodToFin n (k : ZMod n) : Fin n) : ℕ) = (k % n).toNat := by
  rw [zmodToFin_apply_val, ← Int.ofNat_inj, ZMod.val_intCast]
  exact (Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr (NeZero.ne n)))).symm

end ZModBridge

/-! ### Section 1 Number-Theoretic Lemmas -/

section NumberTheory

/-- If `a * x ≡ b [ZMOD n]`, then `gcd(n, a)` divides `b`. -/
theorem gcd_dvd_of_mul_modEq {n : ℕ} {a b x : ℤ} (h : a * x ≡ b [ZMOD n]) :
    (Int.gcd (n : ℤ) a : ℤ) ∣ b := by
  rw [Int.modEq_iff_dvd] at h; rw [show b = a * x + (b - a * x) by ring]
  exact dvd_add ((Int.gcd_dvd_right (n : ℤ) a).mul_right x) ((Int.gcd_dvd_left (n : ℤ) a).trans h)

/-- If `0 < n` and `a * x ≡ 0 [ZMOD n]`, then `n / gcd(n, a)` divides `x`. -/
theorem div_gcd_dvd_of_mul_modEq_zero {n : ℕ} (hn : 0 < n) {a x : ℤ}
    (h : a * x ≡ 0 [ZMOD n]) : ((n / Int.gcd (n : ℤ) a : ℕ) : ℤ) ∣ x := by
  have h0 : a * x ≡ a * 0 [ZMOD n] := by rw [mul_zero]; exact h
  have hcan := Int.ModEq.cancel_left_div_gcd (Int.natCast_pos.mpr hn) h0
  rw [Int.modEq_zero_iff_dvd] at hcan; rw [Int.natCast_ediv]; exact hcan

/-- For `k` coprime to `n`, `m ↦ a + k * m (mod n)` is a bijection on `Fin n`. -/
theorem coprime_increment_bijective {n : ℕ} [NeZero n] (a k : ℤ) (hk : Nat.Coprime k.natAbs n) :
    Function.Bijective (fun m : Fin n ↦ zmodToFin n ((a + k * (m : ℕ) : ℤ) : ZMod n)) := by
  rw [← Finite.injective_iff_bijective]; intro m₁ m₂ hm
  have hmod := congrArg (finToZMod n) hm; simp only [finToZMod_zmodToFin] at hmod
  have hmul : k * ((m₁ : ℤ) - (m₂ : ℤ)) ≡ 0 [ZMOD n] := by
    rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [show (k : ZMod n) * ((m₁ : ZMod n) - (m₂ : ZMod n)) =
        ((a : ZMod n) + (k : ZMod n) * ((m₁ : ℕ) : ZMod n)) -
          ((a : ZMod n) + (k : ZMod n) * ((m₂ : ℕ) : ZMod n)) by ring,
      sub_eq_zero]; simpa using hmod
  have hdiv := div_gcd_dvd_of_mul_modEq_zero (NeZero.pos n) hmul
  have hgcd : Int.gcd (n : ℤ) k = 1 := by
    change Nat.gcd (n : ℤ).natAbs k.natAbs = 1; rw [Int.natAbs_natCast, Nat.gcd_comm]; exact hk
  rw [hgcd, Nat.div_one] at hdiv
  have hm₁ := m₁.isLt; have hm₂ := m₂.isLt
  have hlt : ((m₁ : ℤ) - m₂).natAbs < (n : ℤ).natAbs := by rw [Int.natAbs_natCast]; omega
  exact Fin.ext (by
    have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hlt); omega)
/-- The image of `Finset.univ` under `m ↦ a + k * m (mod n)` equals `Finset.univ`. -/
theorem image_coprime_increment {n : ℕ} [NeZero n] (a k : ℤ) (hk : Nat.Coprime k.natAbs n) :
    Finset.univ.image (fun m : Fin n ↦ zmodToFin n ((a + k * (m : ℕ) : ℤ) : ZMod n)) =
      Finset.univ :=
  Finset.image_univ_of_surjective (coprime_increment_bijective a k hk).surjective
/-- The 1-based image `{a + k * m (mod n) | 0 ≤ m ≤ n - 1}` in `{1, ..., n}` equals
`Finset.Icc 1 n`. -/
theorem image_coprime_increment_Icc {n : ℕ} (hn : 0 < n) (a k : ℤ) (hk : Nat.Coprime k.natAbs n) :
    (Finset.range n).image (fun m : ℕ ↦ (((a + k * (m : ℤ) - 1 : ℤ) % n).toNat + 1)) =
      Finset.Icc 1 n := by
  have : NeZero n := ⟨hn.ne'⟩; have hsurj := (coprime_increment_bijective (a - 1) k hk).surjective
  ext r; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]; constructor
  · rintro ⟨m, _, rfl⟩
    have hmod := Int.emod_lt_of_pos (a + k * (m : ℤ) - 1) (Int.natCast_pos.mpr hn); omega
  · rintro ⟨hr1, hrn⟩; obtain ⟨m, hm⟩ := hsurj ⟨r - 1, by omega⟩; refine ⟨m.val, m.isLt, ?_⟩
    have hval := congrArg Fin.val hm
    rw [zmodToFin_intCast_val,
      show a - 1 + k * (m.val : ℤ) = a + k * (m.val : ℤ) - 1 by ring] at hval
    dsimp only at hval; omega
/-- For any natural number `a` and odd natural number `b`, `gcd(a * b, (a * b - a) / 2) = a`. -/
theorem gcd_mul_sub_div_two {a b : ℕ} (hb : Odd b) : Nat.gcd (a * b) ((a * b - a) / 2) = a := by
  obtain ⟨k, rfl⟩ := hb
  rw [show (a * (2 * k + 1) - a) / 2 = a * k by
    rw [show a * (2 * k + 1) - a = 2 * (a * k) by rw [mul_add, mul_one, Nat.add_sub_cancel]; ring,
      Nat.mul_div_right _ two_pos], Nat.gcd_mul_left]
  have hcop : Nat.gcd (2 * k + 1) k = 1 := Nat.dvd_one.mp
    ((Nat.dvd_add_right ((Nat.gcd_dvd_right (2 * k + 1) k).mul_left 2)).mp (Nat.gcd_dvd_left _ _))
  rw [hcop, mul_one]

end NumberTheory

/-! ### Grid Adjacency on `Fin n × Fin n` -/

section GridAdjacency

/-- Horizontal grid adjacency of two cells in `Fin n × Fin n`. -/
def HorizAdj {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)
/-- Definitional unfolding of `LatinSquare.HorizAdj`. -/
lemma horizAdj_def {n : ℕ} (p q : Fin n × Fin n) :
    HorizAdj p q = (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) := rfl
/-- Characterization of `HorizAdj p q`. -/
@[simp, grind =] lemma horizAdj_iff {n : ℕ} (p q : Fin n × Fin n) :
    HorizAdj p q ↔ p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2) := Iff.rfl
/-- Decidability of horizontal grid adjacency. -/
instance instDecidableHorizAdj {n : ℕ} (p q : Fin n × Fin n) : Decidable (HorizAdj p q) :=
  inferInstanceAs (Decidable (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)))
/-- Horizontal adjacency is symmetric. -/
theorem HorizAdj.symm {n : ℕ} {p q : Fin n × Fin n} (h : HorizAdj p q) : HorizAdj q p :=
  ⟨h.1.symm, h.2.symm⟩
/-- Horizontally adjacent cells are distinct. -/
theorem HorizAdj.ne {n : ℕ} {p q : Fin n × Fin n} (h : HorizAdj p q) : p ≠ q :=
  fun heq ↦ by rcases h with ⟨_, h2 | h2⟩ <;> simp [heq] at h2
/-- Vertical grid adjacency of two cells in `Fin n × Fin n`. -/
def VertAdj {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1)
/-- Definitional unfolding of `LatinSquare.VertAdj`. -/
lemma vertAdj_def {n : ℕ} (p q : Fin n × Fin n) :
    VertAdj p q = (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1)) := rfl
/-- Characterization of `VertAdj p q`. -/
@[simp, grind =] lemma vertAdj_iff {n : ℕ} (p q : Fin n × Fin n) :
    VertAdj p q ↔ p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1) := Iff.rfl
/-- Decidability of vertical grid adjacency. -/
instance instDecidableVertAdj {n : ℕ} (p q : Fin n × Fin n) : Decidable (VertAdj p q) :=
  inferInstanceAs (Decidable (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1)))
/-- Vertical adjacency is symmetric. -/
theorem VertAdj.symm {n : ℕ} {p q : Fin n × Fin n} (h : VertAdj p q) : VertAdj q p :=
  ⟨h.1.symm, h.2.symm⟩
/-- Vertically adjacent cells are distinct. -/
theorem VertAdj.ne {n : ℕ} {p q : Fin n × Fin n} (h : VertAdj p q) : p ≠ q :=
  fun heq ↦ by rcases h with ⟨_, h1 | h1⟩ <;> simp [heq] at h1
/-- Orthogonal grid adjacency in `Fin n × Fin n` (horizontally or vertically adjacent). -/
def GridAdj {n : ℕ} (p q : Fin n × Fin n) : Prop := HorizAdj p q ∨ VertAdj p q
/-- Definitional unfolding of `LatinSquare.GridAdj`. -/
lemma gridAdj_def {n : ℕ} (p q : Fin n × Fin n) : GridAdj p q = (HorizAdj p q ∨ VertAdj p q) := rfl
/-- Characterization of `GridAdj p q`. -/
@[simp, grind =] lemma gridAdj_iff {n : ℕ} (p q : Fin n × Fin n) :
    GridAdj p q ↔ HorizAdj p q ∨ VertAdj p q := Iff.rfl
/-- Decidability of grid adjacency. -/
instance instDecidableGridAdj {n : ℕ} (p q : Fin n × Fin n) : Decidable (GridAdj p q) :=
  inferInstanceAs (Decidable (HorizAdj p q ∨ VertAdj p q))
/-- Grid adjacency is symmetric. -/
theorem GridAdj.symm {n : ℕ} {p q : Fin n × Fin n} (h : GridAdj p q) : GridAdj q p :=
  h.elim (fun hh ↦ Or.inl hh.symm) (fun hv ↦ Or.inr hv.symm)
/-- Grid-adjacent cells are distinct. -/
theorem GridAdj.ne {n : ℕ} {p q : Fin n × Fin n} (h : GridAdj p q) : p ≠ q :=
  h.elim HorizAdj.ne VertAdj.ne
/-- Swapping coordinates exchanges horizontal and vertical adjacency. -/
lemma horizAdj_swap {n : ℕ} (p q : Fin n × Fin n) :
    HorizAdj (p.2, p.1) (q.2, q.1) ↔ VertAdj p q := Iff.rfl
/-- Swapping coordinates exchanges vertical and horizontal adjacency. -/
lemma vertAdj_swap {n : ℕ} (p q : Fin n × Fin n) :
    VertAdj (p.2, p.1) (q.2, q.1) ↔ HorizAdj p q := Iff.rfl
/-- Swapping coordinates preserves grid adjacency. -/
lemma gridAdj_swap {n : ℕ} (p q : Fin n × Fin n) :
    GridAdj (p.2, p.1) (q.2, q.1) ↔ GridAdj p q := by
  simp only [gridAdj_iff, horizAdj_swap, vertAdj_swap, or_comm]
/-- For `2 ≤ n`, the cells `(0, 0)` and `(0, 1)` are grid-adjacent. -/
theorem gridAdj_zero_zero_zero_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    GridAdj ((0 : Fin n), (0 : Fin n)) (0, 1) :=
  Or.inl ⟨rfl, Or.inl (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])⟩

private lemma exists_gridAdj {n : ℕ} (hn : 2 ≤ n) : ∃ p q : Fin n × Fin n, GridAdj p q :=
  have : NeZero n := ⟨by omega⟩
  ⟨((0 : Fin n), (0 : Fin n)), (0, 1), gridAdj_zero_zero_zero_one hn⟩

end GridAdjacency

/-! ### Adjacent Distance on `Fin n` -/

section AdjDist

/-- Cyclic adjacent distance between symbols `u, v : Fin n`: `min (u - v).val (v - u).val`. -/
def adjDist {n : ℕ} (u v : Fin n) : ℕ := min (u - v).val (v - u).val
/-- Definitional unfolding of `LatinSquare.adjDist`. -/
lemma adjDist_def {n : ℕ} (u v : Fin n) : adjDist u v = min (u - v).val (v - u).val := rfl
/-- The adjacent distance from a symbol to itself is `0`. -/
@[simp] theorem adjDist_self {n : ℕ} (u : Fin n) : adjDist u u = 0 := by
  have : NeZero n := ⟨(Fin.pos u).ne'⟩; simp [adjDist]
/-- Adjacent distance is symmetric. -/
theorem adjDist_comm {n : ℕ} (u v : Fin n) : adjDist u v = adjDist v u := min_comm _ _
/-- Adjacent distance vanishes if and only if the two symbols are equal. -/
@[simp] theorem adjDist_eq_zero_iff {n : ℕ} (u v : Fin n) : adjDist u v = 0 ↔ u = v := by
  have : NeZero n := ⟨(Fin.pos u).ne'⟩; constructor
  · intro h; rw [adjDist] at h; rcases le_total (u - v).val (v - u).val with hle | hle
    · rw [min_eq_left hle] at h; exact eq_of_sub_eq_zero (Fin.ext (by simp [h]))
    · rw [min_eq_right hle] at h; exact (eq_of_sub_eq_zero (Fin.ext (by simp [h]))).symm
  · rintro rfl; exact adjDist_self u
/-- Bridge between `adjDist` on `Fin n` and `ZMod.valMinAbs` on `ZMod n`. -/
theorem adjDist_eq_valMinAbs {n : ℕ} [NeZero n] (u v : Fin n) :
    adjDist u v = (finToZMod n u - finToZMod n v).valMinAbs.natAbs := by
  have hd : (finToZMod n u - finToZMod n v).val = (u - v).val := by rw [← map_sub, finToZMod_val]
  have hn : (-(finToZMod n u - finToZMod n v)).val = (v - u).val := by
    rw [neg_sub, ← map_sub, finToZMod_val]
  rw [ZMod.valMinAbs_natAbs_eq_min, adjDist, hd, ← hn]
  by_cases h0 : finToZMod n u - finToZMod n v = 0
  · have huv := (finToZMod n).injective (sub_eq_zero.mp h0); subst huv; simp
  · have : NeZero (finToZMod n u - finToZMod n v) := ⟨h0⟩; rw [ZMod.val_neg_of_ne_zero, hd]
/-- Bridge between `adjDist` on `Fin n` and `min (x - y).val (y - x).val` in `ZMod n`. -/
theorem adjDist_eq_min_zmod {n : ℕ} [NeZero n] (u v : Fin n) :
    adjDist u v =
      min (finToZMod n u - finToZMod n v).val (finToZMod n v - finToZMod n u).val := by
  rw [adjDist, ← map_sub (finToZMod n) u v, finToZMod_val, ← map_sub (finToZMod n) v u,
    finToZMod_val]
/-- Bridge between `adjDist` and the 1-based `{1, ..., n}` modular difference formula. -/
theorem adjDist_eq_one_based {n : ℕ} (u v : Fin n) :
    adjDist u v = min ((((u : ℕ) + 1 : ℤ) - ((v : ℕ) + 1)) % n).toNat
      ((((v : ℕ) + 1 : ℤ) - ((u : ℕ) + 1)) % n).toNat := by
  have : NeZero n := ⟨(Fin.pos u).ne'⟩
  have hval : ∀ x y : Fin n, ((((x : ℕ) + 1 : ℤ) - ((y : ℕ) + 1)) % n).toNat = (x - y).val :=
    fun x y ↦ by
      rw [show ((x : ℕ) + 1 : ℤ) - ((y : ℕ) + 1) = (x : ℤ) - y by ring]
      have hz := ZMod.val_intCast (n := n) ((x : ℤ) - y)
      have hfin : (((x : ℤ) - y : ℤ) : ZMod n) = finToZMod n (x - y) := by
        rw [map_sub, finToZMod_apply, finToZMod_apply]; push_cast; rfl
      rw [hfin, finToZMod_val] at hz; omega
  rw [adjDist, hval u v, hval v u]
/-- Adjacent distance between two symbols of `Fin n` is at most `n / 2`. -/
theorem adjDist_le_half {n : ℕ} (u v : Fin n) : adjDist u v ≤ n / 2 := by
  have : NeZero n := ⟨(Fin.pos u).ne'⟩; rw [adjDist_eq_valMinAbs]; exact ZMod.natAbs_valMinAbs_le _
/-- Translating both symbols by a constant `c : Fin n` preserves `adjDist`. -/
@[simp] theorem adjDist_shift {n : ℕ} (u v c : Fin n) : adjDist (u + c) (v + c) = adjDist u v := by
  have : NeZero n := ⟨(Fin.pos u).ne'⟩; simp [adjDist, add_sub_add_right_eq_sub]
/-- Negating both symbols preserves `adjDist`. -/
@[simp] theorem adjDist_neg {n : ℕ} (u v : Fin n) : adjDist (-u) (-v) = adjDist u v := by
  have : NeZero n := ⟨(Fin.pos u).ne'⟩
  rw [adjDist, show -u - -v = v - u by rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg],
    show -v - -u = u - v by rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg], adjDist, min_comm]
/-- For `d ≤ n / 2`, `adjDist u v = d` iff `v = u + d` or `v = u - d` in `Fin n`. -/
theorem adjDist_eq_iff {n : ℕ} (u v : Fin n) {d : ℕ} (hd : d ≤ n / 2) :
    adjDist u v = d ↔
      v = u + ⟨d, Nat.lt_of_le_of_lt hd (Nat.div_lt_self (Fin.pos u) one_lt_two)⟩ ∨
        v = u - ⟨d, Nat.lt_of_le_of_lt hd (Nat.div_lt_self (Fin.pos u) one_lt_two)⟩ := by
  have hn := Fin.pos u; have : NeZero n := ⟨hn.ne'⟩
  let df : Fin n := ⟨d, Nat.lt_of_le_of_lt hd (Nat.div_lt_self hn one_lt_two)⟩
  have hd_zmod : ((d : ZMod n).valMinAbs).natAbs = d := by
    rw [ZMod.valMinAbs_natCast_of_le_half hd, Int.natAbs_natCast]
  rw [adjDist_eq_valMinAbs]; nth_rw 1 [← hd_zmod]
  rw [ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs, ← finToZMod_apply df]; constructor
  · rintro (h | h)
    · right; exact (finToZMod n).injective (by rw [map_sub, ← h]; ring)
    · left; exact (finToZMod n).injective (by rw [map_add, ← sub_neg_eq_add, ← h]; ring)
  · rintro (rfl | rfl)
    · right; rw [map_add]; ring
    · left; rw [map_sub]; ring
/-- For even `n`, `adjDist u v = n / 2` iff `v = u + ⟨n / 2, _⟩`. -/
theorem adjDist_eq_half_iff {n : ℕ} (hn : Even n) (u v : Fin n) :
    adjDist u v = n / 2 ↔ v = u + ⟨n / 2, Nat.div_lt_self (Fin.pos u) one_lt_two⟩ := by
  have : NeZero n := ⟨(Fin.pos u).ne'⟩; have hlt := Nat.div_lt_self (Fin.pos u) one_lt_two
  have hhalf : u - ⟨n / 2, hlt⟩ = u + ⟨n / 2, hlt⟩ := by
    obtain ⟨k, rfl⟩ := hn; rw [sub_eq_add_neg]; congr 1; apply Fin.ext
    rw [Fin.val_neg]; split_ifs with h0
    · rw [Fin.ext_iff, Fin.val_zero] at h0; change (k + k) / 2 = 0 at h0; omega
    · change k + k - (k + k) / 2 = (k + k) / 2; omega
  rw [adjDist_eq_iff u v le_rfl, hhalf, or_self]
/-- For even `n`, each symbol `u` has at most one symbol at distance `n / 2`. -/
theorem eq_of_adjDist_eq_half {n : ℕ} (hn : Even n) {u v w : Fin n}
    (hv : adjDist u v = n / 2) (hw : adjDist u w = n / 2) : v = w := by
  rw [adjDist_eq_half_iff hn] at hv hw; exact hv.trans hw.symm
/-- Characterization of `adjDist u v = (n - 1) / 2`. -/
theorem adjDist_eq_half_sub_one_iff {n : ℕ} (u v : Fin n) :
    adjDist u v = (n - 1) / 2 ↔
      v = u + ⟨(n - 1) / 2, by have := Fin.pos u; omega⟩ ∨
        v = u - ⟨(n - 1) / 2, by have := Fin.pos u; omega⟩ :=
  adjDist_eq_iff u v (by have := Fin.pos u; omega)
/-- For odd `n ≥ 3`, any distance `≥ (n - 3) / 2` equals `(n - 1) / 2` or `(n - 3) / 2`. -/
theorem adjDist_eq_or_eq_of_ge_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {u v : Fin n}
    (hge : (n - 3) / 2 ≤ adjDist u v) : adjDist u v = (n - 1) / 2 ∨ adjDist u v = (n - 3) / 2 :=
  by have := adjDist_le_half u v; obtain ⟨k, rfl⟩ := hn; omega
/-- For even `n ≥ 2`, any distance `≥ (n - 2) / 2` equals `n / 2` or `(n - 2) / 2`. -/
theorem adjDist_eq_or_eq_of_ge_even {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {u v : Fin n}
    (hge : (n - 2) / 2 ≤ adjDist u v) : adjDist u v = n / 2 ∨ adjDist u v = (n - 2) / 2 :=
  by have := adjDist_le_half u v; obtain ⟨k, rfl⟩ := hn; omega
/-- For any `d ≤ n / 2`, at most `2` symbols lie at adjacent distance `d` from `u`. -/
theorem card_filter_adjDist_eq_le {n : ℕ} (u : Fin n) {d : ℕ} (hd : d ≤ n / 2) :
    (Finset.univ.filter fun v : Fin n ↦ adjDist u v = d).card ≤ 2 := by
  have hlt := Nat.lt_of_le_of_lt hd (Nat.div_lt_self (Fin.pos u) one_lt_two)
  refine (Finset.card_le_card (s := Finset.univ.filter fun v : Fin n ↦ adjDist u v = d)
    (t := {u + ⟨d, hlt⟩, u - ⟨d, hlt⟩}) fun v hv ↦ ?_).trans Finset.card_le_two
  rw [Finset.mem_filter] at hv; rw [adjDist_eq_iff u v hd] at hv; simp [hv.2]
/-- For even `n`, exactly `1` symbol lies at adjacent distance `n / 2` from `u`. -/
theorem card_filter_adjDist_eq_half_even {n : ℕ} (hn : Even n) (u : Fin n) :
    (Finset.univ.filter fun v : Fin n ↦ adjDist u v = n / 2).card = 1 := by
  have hlt := Nat.div_lt_self (Fin.pos u) one_lt_two
  rw [show (Finset.univ.filter fun v : Fin n ↦ adjDist u v = n / 2) = {u + ⟨n / 2, hlt⟩} by
    ext v; simp [adjDist_eq_half_iff hn u v], Finset.card_singleton]
private lemma card_filter_adjDist_ge_le {n : ℕ} (u : Fin n) {d d₁ d₂ : ℕ}
    (hsplit : ∀ v : Fin n, d ≤ adjDist u v → adjDist u v = d₁ ∨ adjDist u v = d₂) :
    (Finset.univ.filter fun v : Fin n ↦ d ≤ adjDist u v).card ≤
      (Finset.univ.filter fun v : Fin n ↦ adjDist u v = d₁).card +
        (Finset.univ.filter fun v : Fin n ↦ adjDist u v = d₂).card := by
  refine (Finset.card_le_card fun v hv ↦ ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter] at hv
  simpa [Finset.mem_union, Finset.mem_filter] using hsplit v hv.2
/-- For odd `n ≥ 3`, at most `4` symbols lie at adjacent distance `≥ (n - 3) / 2` from `u`. -/
theorem card_filter_adjDist_ge_half_sub_three_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (u : Fin n) :
    (Finset.univ.filter fun v : Fin n ↦ (n - 3) / 2 ≤ adjDist u v).card ≤ 4 := by
  have h1 := card_filter_adjDist_eq_le u (d := (n - 1) / 2) (by omega)
  have h2 := card_filter_adjDist_eq_le u (d := (n - 3) / 2) (by omega)
  exact (card_filter_adjDist_ge_le u fun _ ↦ adjDist_eq_or_eq_of_ge_odd hn h3).trans (by omega)
/-- For even `n ≥ 2`, at most `3` symbols lie at adjacent distance `≥ (n - 2) / 2` from `u`. -/
theorem card_filter_adjDist_ge_half_sub_two_even {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) (u : Fin n) :
    (Finset.univ.filter fun v : Fin n ↦ (n - 2) / 2 ≤ adjDist u v).card ≤ 3 := by
  have h1 := card_filter_adjDist_eq_half_even hn u
  have h2' := card_filter_adjDist_eq_le u (d := (n - 2) / 2) (by omega)
  exact (card_filter_adjDist_ge_le u fun _ ↦ adjDist_eq_or_eq_of_ge_even hn h2).trans (by omega)

end AdjDist

/-! ### Inner Distance and Maximum Inner Distance -/

section InnerDist

/-- The inner distance of `L : LatinSquare (Fin n)` (infimum of `adjDist` over grid-adjacent
cells, `0` if `n ≤ 1`). -/
noncomputable def innerDist {n : ℕ} (L : LatinSquare (Fin n)) : ℕ :=
  sInf {d : ℕ | ∃ p q : Fin n × Fin n, GridAdj p q ∧ d = adjDist (L p.1 p.2) (L q.1 q.2)}
/-- Definitional unfolding of `LatinSquare.innerDist`. -/
lemma innerDist_def {n : ℕ} (L : LatinSquare (Fin n)) : innerDist L =
    sInf {d : ℕ | ∃ p q : Fin n × Fin n, GridAdj p q ∧ d = adjDist (L p.1 p.2) (L q.1 q.2)} := rfl

private lemma innerDist_set_nonempty {n : ℕ} (L : LatinSquare (Fin n)) (hn : 2 ≤ n) :
    {d : ℕ | ∃ p q : Fin n × Fin n, GridAdj p q ∧ d = adjDist (L p.1 p.2) (L q.1 q.2)}.Nonempty :=
  let ⟨p, q, hpq⟩ := exists_gridAdj hn; ⟨adjDist (L p.1 p.2) (L q.1 q.2), p, q, hpq, rfl⟩
/-- Nonemptiness witness for the `Finset` of grid-adjacent cell pairs when `2 ≤ n`. -/
lemma gridAdj_filter_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun pq : (Fin n × Fin n) × (Fin n × Fin n) ↦ GridAdj pq.1 pq.2).Nonempty :=
  let ⟨p, q, hpq⟩ := exists_gridAdj hn; ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩

/-- For `2 ≤ n`, `L.innerDist` equals `Finset.inf'` of `adjDist` over grid-adjacent pairs. -/
theorem innerDist_eq_inf' {n : ℕ} (L : LatinSquare (Fin n)) (hn : 2 ≤ n) :
    innerDist L =
      (Finset.univ.filter fun pq : (Fin n × Fin n) × (Fin n × Fin n) ↦ GridAdj pq.1 pq.2).inf'
        (gridAdj_filter_nonempty hn) (fun pq ↦ adjDist (L pq.1.1 pq.1.2) (L pq.2.1 pq.2.2)) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro pq hpq
    rw [Finset.mem_filter] at hpq; exact Nat.sInf_le ⟨pq.1, pq.2, hpq.2, rfl⟩
  · obtain ⟨p, q, hpq, hEq⟩ := Nat.sInf_mem (innerDist_set_nonempty L hn)
    rw [innerDist_def, hEq, Finset.inf'_le_iff]
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩, le_rfl⟩
/-- `L.innerDist` is at most the adjacent distance between any two grid-adjacent cells. -/
theorem innerDist_le_of_gridAdj {n : ℕ} (L : LatinSquare (Fin n)) {p q : Fin n × Fin n}
    (hpq : GridAdj p q) : innerDist L ≤ adjDist (L p.1 p.2) (L q.1 q.2) :=
  Nat.sInf_le ⟨p, q, hpq, rfl⟩
/-- For `2 ≤ n`, `d ≤ L.innerDist` iff every grid-adjacent pair has distance at least `d`. -/
theorem le_innerDist_iff {n : ℕ} (L : LatinSquare (Fin n)) (hn : 2 ≤ n) {d : ℕ} :
    d ≤ innerDist L ↔ ∀ p q : Fin n × Fin n, GridAdj p q → d ≤ adjDist (L p.1 p.2) (L q.1 q.2) :=
  ⟨fun hd p q hpq ↦ hd.trans (innerDist_le_of_gridAdj L hpq), fun h ↦ by
    obtain ⟨p, q, hpq, hEq⟩ := Nat.sInf_mem (innerDist_set_nonempty L hn)
    rw [innerDist_def, hEq]; exact h p q hpq⟩
/-- For `2 ≤ n`, some pair of grid-adjacent cells attains `L.innerDist`. -/
theorem exists_gridAdj_innerDist_eq {n : ℕ} (L : LatinSquare (Fin n)) (hn : 2 ≤ n) :
    ∃ p q : Fin n × Fin n, GridAdj p q ∧ innerDist L = adjDist (L p.1 p.2) (L q.1 q.2) :=
  Nat.sInf_mem (innerDist_set_nonempty L hn)
/-- Every Latin square of order `n ≥ 2` has inner distance at least `1`. -/
theorem one_le_innerDist {n : ℕ} (L : LatinSquare (Fin n)) (hn : 2 ≤ n) : 1 ≤ innerDist L := by
  rw [le_innerDist_iff L hn]; intro p q hpq
  have hne : L p.1 p.2 ≠ L q.1 q.2 := by
    rcases hpq with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
    · intro heq; have hc := L.row_injective p.1 (by simpa [hrow] using heq)
      rcases hcol with hcol | hcol <;> simp [hc] at hcol
    · intro heq; have hr := L.col_injective p.2 (by simpa [hcol] using heq)
      rcases hrow with hrow | hrow <;> simp [hr] at hrow
  exact Nat.pos_of_ne_zero (mt (adjDist_eq_zero_iff _ _).mp hne)
/-- The inner distance of any Latin square of order `n` is at most `n / 2`. -/
theorem innerDist_le_half {n : ℕ} (L : LatinSquare (Fin n)) : innerDist L ≤ n / 2 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨p, q, hpq⟩ := exists_gridAdj hn
    exact (innerDist_le_of_gridAdj L hpq).trans (adjDist_le_half _ _)
  · have hzero : innerDist L = 0 := by
      rw [innerDist_def, Nat.sInf_eq_zero]; right; ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p q hpq _; rcases hpq with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
    omega
/-- Transposing a Latin square preserves its inner distance. -/
@[simp] theorem innerDist_transpose {n : ℕ} (L : LatinSquare (Fin n)) :
    innerDist L.transpose = innerDist L := by
  simp only [innerDist_def]; congr 1; ext d; constructor
  · rintro ⟨p, q, hpq, rfl⟩; exact ⟨(p.2, p.1), (q.2, q.1), (gridAdj_swap p q).mpr hpq, by simp⟩
  · rintro ⟨p, q, hpq, rfl⟩; exact ⟨(p.2, p.1), (q.2, q.1), (gridAdj_swap p q).mpr hpq, by simp⟩
/-- Shift every symbol of `L : LatinSquare (Fin n)` by `c : Fin n`. -/
def shiftSymbols {n : ℕ} (L : LatinSquare (Fin n)) (c : Fin n) : LatinSquare (Fin n) :=
  L.isotopicMap (Equiv.refl _) (Equiv.refl _) ⟨(· + c), (· - c),
    fun x ↦ by have : NeZero n := ⟨(Fin.pos x).ne'⟩; exact add_sub_cancel_right x c,
    fun x ↦ by have : NeZero n := ⟨(Fin.pos x).ne'⟩; exact sub_add_cancel x c⟩
/-- Definitional unfolding of `LatinSquare.shiftSymbols`. -/
lemma shiftSymbols_def {n : ℕ} (L : LatinSquare (Fin n)) (c i j : Fin n) :
    shiftSymbols L c i j = L i j + c := rfl
/-- Evaluating `L.shiftSymbols c` at `(i, j)` returns `L i j + c`. -/
@[simp, grind =] lemma shiftSymbols_apply {n : ℕ} (L : LatinSquare (Fin n)) (c i j : Fin n) :
    shiftSymbols L c i j = L i j + c := rfl
/-- Shifting all symbols by a constant preserves inner distance. -/
@[simp] theorem innerDist_shiftSymbols {n : ℕ} (L : LatinSquare (Fin n)) (c : Fin n) :
    innerDist (shiftSymbols L c) = innerDist L := by
  simp only [innerDist_def, shiftSymbols_apply, adjDist_shift]
/-- Negate every symbol of `L : LatinSquare (Fin n)` modulo `n`. -/
def negSymbols {n : ℕ} (L : LatinSquare (Fin n)) : LatinSquare (Fin n) :=
  L.isotopicMap (Equiv.refl _) (Equiv.refl _) ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
/-- Definitional unfolding of `LatinSquare.negSymbols`. -/
lemma negSymbols_def {n : ℕ} (L : LatinSquare (Fin n)) (i j : Fin n) :
    negSymbols L i j = -L i j := rfl
/-- Evaluating `L.negSymbols` at `(i, j)` returns `-L i j`. -/
@[simp, grind =] lemma negSymbols_apply {n : ℕ} (L : LatinSquare (Fin n)) (i j : Fin n) :
    negSymbols L i j = -L i j := rfl
/-- Negating all symbols preserves inner distance. -/
@[simp] theorem innerDist_negSymbols {n : ℕ} (L : LatinSquare (Fin n)) :
    innerDist (negSymbols L) = innerDist L := by
  simp only [innerDist_def, negSymbols_apply, adjDist_neg]
/-- The maximum inner distance `MiD(L_n)` over all Latin squares of order `n`. -/
noncomputable def maxInnerDist (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ L : LatinSquare (Fin n), innerDist L = d}
/-- Definitional unfolding of `LatinSquare.maxInnerDist`. -/
lemma maxInnerDist_def (n : ℕ) :
    maxInnerDist n = sSup {d : ℕ | ∃ L : LatinSquare (Fin n), innerDist L = d} := rfl
/-- The set of inner distances of order-`n` Latin squares is bounded above by `n / 2`. -/
theorem bddAbove_innerDist (n : ℕ) :
    BddAbove {d : ℕ | ∃ L : LatinSquare (Fin n), innerDist L = d} :=
  ⟨n / 2, fun _ ⟨L, hL⟩ ↦ hL ▸ innerDist_le_half L⟩
/-- Every order-`n` Latin square has inner distance at most `maxInnerDist n`. -/
theorem innerDist_le_maxInnerDist {n : ℕ} (L : LatinSquare (Fin n)) :
    innerDist L ≤ maxInnerDist n := le_csSup (bddAbove_innerDist n) ⟨L, rfl⟩
/-- If some order-`n` Latin square has inner distance at least `d`, then `d ≤ maxInnerDist n`. -/
theorem le_maxInnerDist_of_exists {n d : ℕ} (h : ∃ L : LatinSquare (Fin n), d ≤ innerDist L) :
    d ≤ maxInnerDist n := let ⟨_, hL⟩ := h; hL.trans (innerDist_le_maxInnerDist _)
/-- For `n ≥ 2`, there exists an order-`n` Latin square achieving `maxInnerDist n`. -/
theorem exists_latinSquare_innerDist_eq_maxInnerDist (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : LatinSquare (Fin n), innerDist L = maxInnerDist n :=
  have : NeZero n := ⟨by omega⟩
  Nat.sSup_mem (s := {d : ℕ | ∃ L : LatinSquare (Fin n), innerDist L = d})
    ⟨innerDist (LatinSquare.add (Fin n)), ⟨LatinSquare.add (Fin n), rfl⟩⟩ (bddAbove_innerDist n)

end InnerDist

/-! ### Shift-by-`k`, Circulant, and Back-Circulant Latin Squares -/

section ShiftBy

/-- A Latin square `L` of order `n` is shift-by-`k` if shifting down `1` row and right `k`
columns (mod `n`) preserves entries. -/
def IsShiftBy {n : ℕ} [NeZero n] (L : LatinSquare (Fin n)) (k : ℤ) : Prop :=
  ∀ i j : Fin n, L (i + 1) (j + zmodToFin n (k : ZMod n)) = L i j
/-- Definitional unfolding of `LatinSquare.IsShiftBy`. -/
lemma isShiftBy_def {n : ℕ} [NeZero n] (L : LatinSquare (Fin n)) (k : ℤ) :
    IsShiftBy L k = (∀ i j : Fin n, L (i + 1) (j + zmodToFin n (k : ZMod n)) = L i j) := rfl
/-- Characterization of `L.IsShiftBy k`. -/
@[simp, grind =] lemma isShiftBy_iff {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)} {k : ℤ} :
    IsShiftBy L k ↔ ∀ i j : Fin n, L (i + 1) (j + zmodToFin n (k : ZMod n)) = L i j := Iff.rfl
/-- A Latin square `L` of order `n` is circulant if it is shift-by-`1`. -/
def IsCirculant {n : ℕ} [NeZero n] (L : LatinSquare (Fin n)) : Prop := IsShiftBy L 1
/-- Definitional unfolding of `LatinSquare.IsCirculant`. -/
lemma isCirculant_def {n : ℕ} [NeZero n] (L : LatinSquare (Fin n)) :
    IsCirculant L = IsShiftBy L 1 := rfl
/-- Characterization of `L.IsCirculant`. -/
@[simp, grind =] lemma isCirculant_iff {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)} :
    IsCirculant L ↔ ∀ i j : Fin n, L (i + 1) (j + 1) = L i j := by simp [IsCirculant, Int.cast_one]
/-- A Latin square `L` of order `n` is back-circulant if it is shift-by-`(-1)`. -/
def IsBackCirculant {n : ℕ} [NeZero n] (L : LatinSquare (Fin n)) : Prop := IsShiftBy L (-1)
/-- Definitional unfolding of `LatinSquare.IsBackCirculant`. -/
lemma isBackCirculant_def {n : ℕ} [NeZero n] (L : LatinSquare (Fin n)) :
    IsBackCirculant L = IsShiftBy L (-1) := rfl
/-- Characterization of `L.IsBackCirculant`. -/
@[simp, grind =] lemma isBackCirculant_iff {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)} :
    IsBackCirculant L ↔ ∀ i j : Fin n, L (i + 1) (j - 1) = L i j := by
  simp [IsBackCirculant, sub_eq_add_neg]

/-- Canonical shift-by-`k` Latin square of order `n` (`gcd(k, n) = 1`) with entry `j - i * k`. -/
def shiftBySquare (n : ℕ) [NeZero n] (k : ℤ) (hk : Nat.Coprime k.natAbs n) :
    LatinSquare (Fin n) where
  toFun i j := j - zmodToFin n (((i : ℕ) : ℤ) * k : ZMod n)
  row_bijective i := (Equiv.subRight _).bijective
  col_bijective j := by
    have hbij := coprime_increment_bijective (n := n) 0 (-k) (by simpa [Int.natAbs_neg] using hk)
    rw [show (fun i : Fin n ↦ j - zmodToFin n (((i : ℕ) : ℤ) * k : ZMod n)) =
        (fun x ↦ j + x) ∘ (fun i : Fin n ↦ zmodToFin n ((0 + (-k) * (i : ℕ) : ℤ) : ZMod n)) by
      funext i; dsimp; rw [sub_eq_add_neg, ← map_neg]
      exact congrArg (j + zmodToFin n ·) (by push_cast; ring)]
    exact (Equiv.addLeft j).bijective.comp hbij
/-- Definitional unfolding of `LatinSquare.shiftBySquare`. -/
lemma shiftBySquare_def (n : ℕ) [NeZero n] (k : ℤ) (hk : Nat.Coprime k.natAbs n) :
    shiftBySquare n k hk = ⟨fun i j ↦ j - zmodToFin n (((i : ℕ) : ℤ) * k : ZMod n),
      (shiftBySquare n k hk).row_bijective, (shiftBySquare n k hk).col_bijective⟩ := rfl
/-- Evaluating `shiftBySquare n k hk` at `(i, j)`. -/
@[simp, grind =] lemma shiftBySquare_apply (n : ℕ) [NeZero n] (k : ℤ)
    (hk : Nat.Coprime k.natAbs n) (i j : Fin n) :
    shiftBySquare n k hk i j = j - zmodToFin n (((i : ℕ) : ℤ) * k : ZMod n) := rfl
/-- `shiftBySquare n k hk` is shift-by-`k`. -/
theorem isShiftBy_shiftBySquare (n : ℕ) [NeZero n] (k : ℤ) (hk : Nat.Coprime k.natAbs n) :
    IsShiftBy (shiftBySquare n k hk) k := fun i j ↦ by
  simp only [shiftBySquare_apply]; apply (finToZMod n).injective
  simp only [map_sub, map_add, finToZMod_zmodToFin]
  have h1 : (((i + 1 : Fin n) : ℕ) : ZMod n) = (((i : ℕ) : ZMod n) + 1) := by
    rw [← finToZMod_apply, ← finToZMod_apply, map_add, finToZMod_one]
  push_cast; rw [h1]; ring
/-- Canonical circulant Latin square of order `n`, with `(i, j)`-entry `j - i`. -/
def circulantSquare (n : ℕ) [NeZero n] : LatinSquare (Fin n) := (LatinSquare.sub (Fin n)).transpose
/-- Definitional unfolding of `LatinSquare.circulantSquare`. -/
lemma circulantSquare_def (n : ℕ) [NeZero n] :
    circulantSquare n = (LatinSquare.sub (Fin n)).transpose := rfl
/-- Evaluating `circulantSquare n` at `(i, j)`. -/
@[simp, grind =] lemma circulantSquare_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    circulantSquare n i j = j - i := rfl
/-- `circulantSquare n` is circulant. -/
theorem isCirculant_circulantSquare (n : ℕ) [NeZero n] : IsCirculant (circulantSquare n) := by
  rw [isCirculant_iff]; intro i j; simp [add_sub_add_right_eq_sub]
/-- Canonical back-circulant Latin square of order `n`, with `(i, j)`-entry `i + j`. -/
def backCirculantSquare (n : ℕ) [NeZero n] : LatinSquare (Fin n) := LatinSquare.add (Fin n)
/-- Definitional unfolding of `LatinSquare.backCirculantSquare`. -/
lemma backCirculantSquare_def (n : ℕ) [NeZero n] :
    backCirculantSquare n = LatinSquare.add (Fin n) := rfl
/-- Evaluating `backCirculantSquare n` at `(i, j)`. -/
@[simp, grind =] lemma backCirculantSquare_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    backCirculantSquare n i j = i + j := rfl
/-- `backCirculantSquare n` is back-circulant. -/
theorem isBackCirculant_backCirculantSquare (n : ℕ) [NeZero n] :
    IsBackCirculant (backCirculantSquare n) := by
  rw [isBackCirculant_iff]; intro i j
  simp only [backCirculantSquare_apply, sub_eq_add_neg, add_assoc]
  rw [add_left_comm 1 j (-1), add_neg_cancel, add_zero]

end ShiftBy

/-! ### Pandiagonal Latin Squares and `MiD(P_n)` -/

section Pandiagonal

/-- A Latin square `L` of order `n` is pandiagonal if every forward diagonal `i - j = d` and
every back diagonal `i + j = d` contains every symbol exactly once. -/
def IsPandiagonal {n : ℕ} (L : LatinSquare (Fin n)) : Prop :=
  (∀ d : Fin n, Function.Bijective (fun p : {p : Fin n × Fin n // p.1 - p.2 = d} ↦ L p.1.1 p.1.2)) ∧
    ∀ d : Fin n, Function.Bijective (fun p : {p : Fin n × Fin n // p.1 + p.2 = d} ↦ L p.1.1 p.1.2)
/-- Definitional unfolding of `LatinSquare.IsPandiagonal`. -/
lemma isPandiagonal_def {n : ℕ} (L : LatinSquare (Fin n)) : IsPandiagonal L =
    ((∀ d : Fin n, Function.Bijective
        (fun p : {p : Fin n × Fin n // p.1 - p.2 = d} ↦ L p.1.1 p.1.2)) ∧
      ∀ d : Fin n, Function.Bijective
        (fun p : {p : Fin n × Fin n // p.1 + p.2 = d} ↦ L p.1.1 p.1.2)) := rfl

private def fwdDiagEquiv {n : ℕ} (d : Fin n) : Fin n ≃ {p : Fin n × Fin n // p.1 - p.2 = d} where
  toFun i := ⟨(i, i - d), by have : NeZero n := ⟨(Fin.pos i).ne'⟩; simp⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hp⟩; have : NeZero n := ⟨(Fin.pos i).ne'⟩; dsimp at *; subst hp; simp
private def backDiagEquiv {n : ℕ} (d : Fin n) : Fin n ≃ {p : Fin n × Fin n // p.1 + p.2 = d} where
  toFun i := ⟨(i, d - i), by have : NeZero n := ⟨(Fin.pos i).ne'⟩; simp⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hp⟩; have : NeZero n := ⟨(Fin.pos i).ne'⟩; dsimp at *; subst hp; simp
/-- Characterization of `L.IsPandiagonal` via `i - d` and `d - i`. -/
@[simp, grind =] lemma isPandiagonal_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    IsPandiagonal L ↔ (∀ d : Fin n, Function.Bijective (fun i : Fin n ↦ L i (i - d))) ∧
      ∀ d : Fin n, Function.Bijective (fun i : Fin n ↦ L i (d - i)) := by
  simp only [IsPandiagonal]; exact and_congr
    (forall_congr' fun d ↦ (Equiv.bijective_comp (fwdDiagEquiv d) _).symm)
    (forall_congr' fun d ↦ (Equiv.bijective_comp (backDiagEquiv d) _).symm)
/-- On `Fin n`, pandiagonality is equivalent to injectivity along every diagonal. -/
theorem isPandiagonal_iff_injective {n : ℕ} {L : LatinSquare (Fin n)} :
    IsPandiagonal L ↔ (∀ d : Fin n, Function.Injective (fun i : Fin n ↦ L i (i - d))) ∧
      ∀ d : Fin n, Function.Injective (fun i : Fin n ↦ L i (d - i)) := by
  simp only [isPandiagonal_iff, Finite.injective_iff_bijective]
/-- Transposition preserves pandiagonality. -/
theorem IsPandiagonal.transpose {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsPandiagonal L) :
    IsPandiagonal L.transpose := by
  rw [isPandiagonal_iff] at hL ⊢; refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · have : NeZero n := ⟨(Fin.pos d).ne'⟩
    rw [show (fun i : Fin n ↦ L.transpose i (i - d)) =
        (fun k ↦ L k (k - (-d))) ∘ (· - d) by ext i; simp [sub_neg_eq_add]]
    exact (hL.1 (-d)).comp (Equiv.subRight d).bijective
  · have : NeZero n := ⟨(Fin.pos d).ne'⟩
    rw [show (fun i : Fin n ↦ L.transpose i (d - i)) =
        (fun k ↦ L k (d - k)) ∘ (d - ·) by ext i; simp]
    exact (hL.2 d).comp (Equiv.subLeft d).bijective
/-- The maximum inner distance `MiD(P_n)` over all pandiagonal Latin squares of order `n`. -/
noncomputable def pandiagMaxInnerDist (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ L : LatinSquare (Fin n), IsPandiagonal L ∧ innerDist L = d}
/-- Definitional unfolding of `LatinSquare.pandiagMaxInnerDist`. -/
lemma pandiagMaxInnerDist_def (n : ℕ) : pandiagMaxInnerDist n =
    sSup {d : ℕ | ∃ L : LatinSquare (Fin n), IsPandiagonal L ∧ innerDist L = d} := rfl
/-- The set of inner distances of pandiagonal Latin squares of order `n` is bounded above. -/
theorem bddAbove_pandiagInnerDist (n : ℕ) :
    BddAbove {d : ℕ | ∃ L : LatinSquare (Fin n), IsPandiagonal L ∧ innerDist L = d} :=
  ⟨n / 2, fun _ ⟨L, _, hL⟩ ↦ hL ▸ innerDist_le_half L⟩
/-- Any pandiagonal Latin square has inner distance at most `pandiagMaxInnerDist n`. -/
theorem innerDist_le_pandiagMaxInnerDist {n : ℕ} {L : LatinSquare (Fin n)} (hL : IsPandiagonal L) :
    innerDist L ≤ pandiagMaxInnerDist n := le_csSup (bddAbove_pandiagInnerDist n) ⟨L, hL, rfl⟩
/-- If some pandiagonal square has inner distance `≥ d`, then `d ≤ pandiagMaxInnerDist n`. -/
theorem le_pandiagMaxInnerDist_of_exists {n d : ℕ}
    (h : ∃ L : LatinSquare (Fin n), IsPandiagonal L ∧ d ≤ innerDist L) :
    d ≤ pandiagMaxInnerDist n :=
  let ⟨_, hL, hd⟩ := h; hd.trans (innerDist_le_pandiagMaxInnerDist hL)
/-- If a pandiagonal square exists, some pandiagonal square attains `pandiagMaxInnerDist n`. -/
theorem exists_pandiagonal_innerDist_eq_pandiagMaxInnerDist {n : ℕ}
    (h : ∃ L : LatinSquare (Fin n), IsPandiagonal L) :
    ∃ L : LatinSquare (Fin n), IsPandiagonal L ∧ innerDist L = pandiagMaxInnerDist n :=
  let ⟨L, hL⟩ := h
  Nat.sSup_mem (s := {d : ℕ | ∃ L : LatinSquare (Fin n), IsPandiagonal L ∧ innerDist L = d})
    ⟨innerDist L, ⟨L, hL, rfl⟩⟩ (bddAbove_pandiagInnerDist n)

end Pandiagonal

/-! ### Bands, Stacks, Sudoku Latin Squares, and `MiD(L_{a,b})` -/

section Sudoku

/-- The `a`-row band index `⌊i / a⌋` of row `i : Fin n`. -/
def bandIndex (a : ℕ) {n : ℕ} (i : Fin n) : ℕ := i.val / a
/-- Definitional unfolding of `LatinSquare.bandIndex`. -/
lemma bandIndex_def (a : ℕ) {n : ℕ} (i : Fin n) : bandIndex a i = i.val / a := rfl
/-- Evaluating `bandIndex a i`. -/
@[simp, grind =] lemma bandIndex_apply (a : ℕ) {n : ℕ} (i : Fin n) :
    bandIndex a i = i.val / a := rfl
/-- The `b`-column stack index `⌊j / b⌋` of column `j : Fin n`. -/
def stackIndex (b : ℕ) {n : ℕ} (j : Fin n) : ℕ := j.val / b
/-- Definitional unfolding of `LatinSquare.stackIndex`. -/
lemma stackIndex_def (b : ℕ) {n : ℕ} (j : Fin n) : stackIndex b j = j.val / b := rfl
/-- Evaluating `stackIndex b j`. -/
@[simp, grind =] lemma stackIndex_apply (b : ℕ) {n : ℕ} (j : Fin n) :
    stackIndex b j = j.val / b := rfl

/-- A Latin square `L` of order `n` is `(a, b)`-Sudoku when `n = a * b` and `L` is injective on
every `a × b` block `(k, l)` (for `k < b` and `l < a`). -/
def IsSudoku {n : ℕ} (a b : ℕ) (L : LatinSquare (Fin n)) : Prop :=
  n = a * b ∧ ∀ k l : ℕ, k < b → l < a → Function.Injective
    (fun p : {p : Fin n × Fin n // bandIndex a p.1 = k ∧ stackIndex b p.2 = l} ↦ L p.1.1 p.1.2)
/-- Definitional unfolding of `LatinSquare.IsSudoku`. -/
lemma isSudoku_def {n : ℕ} (a b : ℕ) (L : LatinSquare (Fin n)) :
    IsSudoku a b L = (n = a * b ∧ ∀ k l : ℕ, k < b → l < a → Function.Injective
      (fun p : {p : Fin n × Fin n // bandIndex a p.1 = k ∧ stackIndex b p.2 = l} ↦
        L p.1.1 p.1.2)) := rfl
/-- Pointwise characterization of `L.IsSudoku a b`. -/
@[simp, grind =] lemma isSudoku_iff {n a b : ℕ} {L : LatinSquare (Fin n)} :
    IsSudoku a b L ↔ n = a * b ∧ ∀ i₁ j₁ i₂ j₂ : Fin n,
      bandIndex a i₁ = bandIndex a i₂ → stackIndex b j₁ = stackIndex b j₂ →
      L i₁ j₁ = L i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · rintro ⟨rfl, hblk⟩; refine ⟨rfl, fun i₁ j₁ i₂ j₂ hband hstack heq ↦ ?_⟩
    have hk : i₁.val / a < b := Nat.div_lt_of_lt_mul i₁.isLt
    have hl : j₁.val / b < a := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j₁.isLt (Nat.mul_comm a b))
    exact Prod.mk.inj (Subtype.ext_iff.mp (hblk (i₁.val / a) (j₁.val / b) hk hl
      (a₁ := ⟨(i₁, j₁), rfl, rfl⟩) (a₂ := ⟨(i₂, j₂), hband.symm, hstack.symm⟩) heq))
  · rintro ⟨rfl, hpt⟩; refine ⟨rfl, fun k l _ _ p₁ p₂ heq ↦ ?_⟩
    have hp := hpt p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2 (p₁.2.1.trans p₂.2.1.symm)
      (p₁.2.2.trans p₂.2.2.symm) heq
    exact Subtype.ext (Prod.ext hp.1 hp.2)

private lemma block_coord_lt {a b k r : ℕ} (hk : k < b) (hr : r < a) : k * a + r < a * b := by
  have h1 : k * a + r < (k + 1) * a := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hr _
  exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_right a hk).trans_eq (Nat.mul_comm b a))

private def blockEquiv {a b k l : ℕ} (hk : k < b) (hl : l < a) :
    {p : Fin (a * b) × Fin (a * b) // bandIndex a p.1 = k ∧ stackIndex b p.2 = l} ≃
      Fin a × Fin b where
  toFun p := (⟨p.1.1.val % a, Nat.mod_lt _ (Nat.zero_lt_of_lt hl)⟩,
    ⟨p.1.2.val % b, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩)
  invFun rc := ⟨(⟨k * a + rc.1.val, block_coord_lt hk rc.1.isLt⟩,
      ⟨l * b + rc.2.val, (Nat.mul_comm b a ▸ block_coord_lt hl rc.2.isLt)⟩),
    ⟨by simp [bandIndex, Nat.add_div_eq_of_add_mod_lt, Nat.mul_div_left _ (Nat.zero_lt_of_lt hl),
        Nat.mul_mod_left, Nat.mod_eq_of_lt rc.1.isLt, rc.1.isLt],
     by simp [stackIndex, Nat.add_div_eq_of_add_mod_lt, Nat.mul_div_left _ (Nat.zero_lt_of_lt hk),
        Nat.mul_mod_left, Nat.mod_eq_of_lt rc.2.isLt, rc.2.isLt]⟩⟩
  left_inv p := by
    obtain ⟨⟨i, j⟩, hi, hj⟩ := p; ext <;> dsimp only [bandIndex, stackIndex] at hi hj ⊢ <;>
      [rw [← hi]; rw [← hj]] <;> rw [mul_comm, Nat.div_add_mod]
  right_inv rc := by obtain ⟨r, c⟩ := rc; ext <;>
    simp [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt c.isLt]
/-- Equivalence between `L.IsSudoku a b` and bijectivity on every `a × b` block. -/
theorem isSudoku_iff_bijective_block {n a b : ℕ} {L : LatinSquare (Fin n)} :
    IsSudoku a b L ↔ n = a * b ∧ ∀ k l : ℕ, k < b → l < a → Function.Bijective
      (fun p : {p : Fin n × Fin n // bandIndex a p.1 = k ∧ stackIndex b p.2 = l} ↦
        L p.1.1 p.1.2) := by
  constructor
  · rintro ⟨rfl, hblk⟩; refine ⟨rfl, fun k l hk hl ↦
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hblk k l hk hl, ?_⟩⟩
    rw [Fintype.card_congr (blockEquiv hk hl), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
  · rintro ⟨hn, hbij⟩; exact ⟨hn, fun k l hk hl ↦ (hbij k l hk hl).injective⟩
/-- Transposing an `(a, b)`-Sudoku Latin square produces a `(b, a)`-Sudoku Latin square. -/
theorem IsSudoku.transpose {n a b : ℕ} {L : LatinSquare (Fin n)} (hL : IsSudoku a b L) :
    IsSudoku b a L.transpose := by
  rw [isSudoku_iff] at hL ⊢
  refine ⟨hL.1.trans (Nat.mul_comm a b), fun i₁ j₁ i₂ j₂ hband hstack heq ↦ ?_⟩
  have h := hL.2 j₁ i₁ j₂ i₂ hstack hband (by simpa using heq); exact ⟨h.2, h.1⟩
private lemma sudoku_pair_eq {a b r₁ r₂ u₁ u₂ : ℕ} (ha : 0 < a) (hb : 0 < b) (hr₁ : r₁ < a)
    (hr₂ : r₂ < a) (hu₁ : u₁ < b) (hu₂ : u₂ < b)
    (h : ((r₁ * b + u₁ : ℕ) : ZMod (a * b)) = ((r₂ * b + u₂ : ℕ) : ZMod (a * b))) :
    r₁ = r₂ ∧ u₁ = u₂ := by
  have : NeZero (a * b) := ⟨(mul_pos ha hb).ne'⟩
  have heq : r₁ * b + u₁ = r₂ * b + u₂ := by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (Nat.mul_comm b a ▸ block_coord_lt hr₁ hu₁),
      ZMod.val_natCast_of_lt (Nat.mul_comm b a ▸ block_coord_lt hr₂ hu₂)] at hv
  exact ⟨by simpa [mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt hu₁, Nat.div_eq_of_lt hu₂]
      using congrArg (· / b) heq,
    by simpa [mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt hu₁, Nat.mod_eq_of_lt hu₂]
      using congrArg (· % b) heq⟩
private lemma sudoku_zmod_row {a b : ℕ} (i : Fin (a * b)) :
    ((i.val * b + i.val / a : ℕ) : ZMod (a * b)) =
      (((i.val % a) * b + i.val / a : ℕ) : ZMod (a * b)) := by
  rw [show i.val * b + i.val / a = (i.val / a) * (a * b) + ((i.val % a) * b + i.val / a) by
    nth_rw 1 [← Nat.div_add_mod i.val a]; ring,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
private def sudokuWitness {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : LatinSquare (Fin (a * b)) :=
  have : NeZero (a * b) := ⟨(mul_pos ha hb).ne'⟩
  let f : Fin (a * b) → Fin (a * b) → Fin (a * b) :=
    fun i j ↦ zmodToFin (a * b) ((i.val * b + i.val / a + j.val : ℕ) : ZMod (a * b))
  { toFun := f
    row_bijective := fun i ↦ by
      rw [← Finite.injective_iff_bijective]; intro j₁ j₂ hj
      have hz := congrArg (finToZMod (a * b)) hj
      simp only [f, finToZMod_zmodToFin, Nat.cast_add] at hz
      have hv := congrArg ZMod.val (add_left_cancel hz)
      rwa [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt, ← Fin.ext_iff] at hv
    col_bijective := fun j ↦ by
      rw [← Finite.injective_iff_bijective]; intro i₁ i₂ hi
      have hz := congrArg (finToZMod (a * b)) hi; simp only [f, finToZMod_zmodToFin] at hz
      rw [Nat.cast_add (i₁.val * b + i₁.val / a), Nat.cast_add (i₂.val * b + i₂.val / a)] at hz
      have hcancel := add_right_cancel hz; rw [sudoku_zmod_row i₁, sudoku_zmod_row i₂] at hcancel
      have ⟨hr, hq⟩ := sudoku_pair_eq ha hb (Nat.mod_lt _ ha) (Nat.mod_lt _ ha)
        (Nat.div_lt_of_lt_mul i₁.isLt) (Nat.div_lt_of_lt_mul i₂.isLt) hcancel
      exact Fin.ext (by rw [← Nat.div_add_mod i₁.val a, ← Nat.div_add_mod i₂.val a, hq, hr]) }
/-- For all positive integers `a, b`, `(a, b)`-Sudoku Latin squares exist. -/
theorem exists_sudoku {n a b : ℕ} (hn : n = a * b) (ha : 0 < a) (hb : 0 < b) :
    ∃ L : LatinSquare (Fin n), IsSudoku a b L := by
  subst hn; have : NeZero (a * b) := ⟨(mul_pos ha hb).ne'⟩
  refine ⟨sudokuWitness ha hb, isSudoku_iff.mpr ⟨rfl, fun i₁ j₁ i₂ j₂ hband hstack heq ↦ ?_⟩⟩
  have hz := congrArg (finToZMod (a * b)) heq
  simp only [sudokuWitness, LatinSquare.mk_apply, finToZMod_zmodToFin] at hz
  dsimp only [bandIndex, stackIndex] at hband hstack
  have hrew : ∀ i j : Fin (a * b), ((i.val * b + i.val / a + j.val : ℕ) : ZMod (a * b)) =
      ((i.val / a + (j.val / b) * b : ℕ) : ZMod (a * b)) +
        (((i.val % a) * b + j.val % b : ℕ) : ZMod (a * b)) := fun i j ↦ by
    rw [Nat.cast_add (i.val * b + i.val / a), sudoku_zmod_row i]
    nth_rw 1 [← Nat.div_add_mod j.val b]; push_cast; ring
  rw [hrew i₁ j₁, hrew i₂ j₂, hband, hstack] at hz
  have ⟨hr, hc⟩ := sudoku_pair_eq ha hb (Nat.mod_lt _ ha) (Nat.mod_lt _ ha)
    (Nat.mod_lt _ hb) (Nat.mod_lt _ hb) (add_left_cancel hz)
  exact ⟨Fin.ext (by rw [← Nat.div_add_mod i₁.val a, ← Nat.div_add_mod i₂.val a, hband, hr]),
    Fin.ext (by rw [← Nat.div_add_mod j₁.val b, ← Nat.div_add_mod j₂.val b, hstack, hc])⟩
/-- The maximum inner distance `MiD(L_{a,b})` over all `(a, b)`-Sudoku Latin squares. -/
noncomputable def sudokuMaxInnerDist (a b : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ L : LatinSquare (Fin (a * b)), IsSudoku a b L ∧ innerDist L = d}
/-- Definitional unfolding of `LatinSquare.sudokuMaxInnerDist`. -/
lemma sudokuMaxInnerDist_def (a b : ℕ) : sudokuMaxInnerDist a b =
    sSup {d : ℕ | ∃ L : LatinSquare (Fin (a * b)), IsSudoku a b L ∧ innerDist L = d} := rfl
/-- The set of inner distances of `(a, b)`-Sudoku Latin squares is bounded above. -/
theorem bddAbove_sudokuInnerDist (a b : ℕ) :
    BddAbove {d : ℕ | ∃ L : LatinSquare (Fin (a * b)), IsSudoku a b L ∧ innerDist L = d} :=
  ⟨(a * b) / 2, fun _ ⟨L, _, hL⟩ ↦ hL ▸ innerDist_le_half L⟩
/-- Any `(a, b)`-Sudoku Latin square has inner distance at most `sudokuMaxInnerDist a b`. -/
theorem innerDist_le_sudokuMaxInnerDist {n a b : ℕ} {L : LatinSquare (Fin n)}
    (hL : IsSudoku a b L) : innerDist L ≤ sudokuMaxInnerDist a b := by
  have hn : n = a * b := hL.1; subst hn; exact le_csSup (bddAbove_sudokuInnerDist a b) ⟨L, hL, rfl⟩
/-- If some `(a, b)`-Sudoku square has inner distance `≥ d`, then `d ≤ sudokuMaxInnerDist a b`. -/
theorem le_sudokuMaxInnerDist_of_exists {n a b d : ℕ}
    (h : ∃ L : LatinSquare (Fin n), IsSudoku a b L ∧ d ≤ innerDist L) :
    d ≤ sudokuMaxInnerDist a b :=
  let ⟨_, hL, hd⟩ := h; hd.trans (innerDist_le_sudokuMaxInnerDist hL)
/-- For positive `a, b`, some `(a, b)`-Sudoku square achieves `sudokuMaxInnerDist a b`. -/
theorem exists_sudoku_innerDist_eq_sudokuMaxInnerDist {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ L : LatinSquare (Fin (a * b)), IsSudoku a b L ∧ innerDist L = sudokuMaxInnerDist a b :=
  let ⟨L, hL⟩ := exists_sudoku rfl ha hb
  Nat.sSup_mem (s := {d : ℕ | ∃ L : LatinSquare (Fin (a * b)), IsSudoku a b L ∧ innerDist L = d})
    ⟨innerDist L, ⟨L, hL, rfl⟩⟩ (bddAbove_sudokuInnerDist a b)

end Sudoku

/-! ### Figure 1 and Figure 2 Concrete `5 × 5` Witnesses -/

section Witnesses

private lemma innerDist_eq_one_of_zero_zero_one {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {L : LatinSquare (Fin n)} (h0 : L 0 0 = 0) (h1 : L 0 1 = 1) : innerDist L = 1 :=
  le_antisymm (calc innerDist L ≤ adjDist (L 0 0) (L 0 1) :=
      innerDist_le_of_gridAdj L (gridAdj_zero_zero_zero_one hn)
    _ = adjDist (0 : Fin n) 1 := by rw [h0, h1]
    _ = 1 := by
      rw [adjDist_eq_valMinAbs, map_zero, zero_sub, ZMod.natAbs_valMinAbs_neg, finToZMod_one]
      rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from Nat.cast_one.symm,
        ZMod.valMinAbs_natCast_of_le_half (by omega : 1 ≤ n / 2)]; rfl) (one_le_innerDist L hn)
private lemma fin_succ_eq_add_one {n : ℕ} [NeZero n] {a b : Fin n} (h : a.val + 1 = b.val) :
    b = a + 1 := Fin.ext (by
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [Fin.val_add, h1, h, Nat.mod_eq_of_lt b.isLt])
/-- Figure 1: the `5 × 5` back-circulant Latin square. -/
def fig1Square : LatinSquare (Fin 5) := backCirculantSquare 5
/-- Definitional unfolding of `LatinSquare.fig1Square`. -/
lemma fig1Square_def : fig1Square = backCirculantSquare 5 := rfl
/-- Evaluating `fig1Square` at `(i, j)`. -/
@[simp, grind =] lemma fig1Square_apply (i j : Fin 5) : fig1Square i j = i + j := rfl
/-- `fig1Square` is back-circulant. -/
theorem isBackCirculant_fig1Square : IsBackCirculant fig1Square :=
  isBackCirculant_backCirculantSquare 5
/-- Every pair of grid-adjacent cells in `fig1Square` has adjacent distance `1`. -/
theorem fig1Square_adjDist_eq_one {p q : Fin 5 × Fin 5} (hpq : GridAdj p q) :
    adjDist (fig1Square p.1 p.2) (fig1Square q.1 q.2) = 1 := by
  have hstep : ∀ x y : Fin 5, y = x + 1 → adjDist x y = 1 := fun x y hxy ↦ by
    subst hxy; calc adjDist x (x + 1) = adjDist (0 + x) (1 + x) := by rw [zero_add, add_comm 1 x]
      _ = adjDist (0 : Fin 5) 1 := adjDist_shift 0 1 x
      _ = 1 := by decide
  rcases hpq with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;>
    [skip; rw [adjDist_comm]; skip; rw [adjDist_comm]] <;> exact hstep _ _ (by
      simp only [fig1Square_apply]; first
      | rw [h1, fin_succ_eq_add_one h2, add_assoc]
      | rw [h2, fin_succ_eq_add_one h1, add_right_comm])
/-- `fig1Square` has inner distance `1`. -/
theorem fig1Square_innerDist_eq_one : innerDist fig1Square = 1 :=
  innerDist_eq_one_of_zero_zero_one (by omega) (by decide) (by decide)
/-- Figure 2 (left): the `5 × 5` circulant (shift-by-`1`) Latin square. -/
def fig2Circulant : LatinSquare (Fin 5) := circulantSquare 5
/-- Definitional unfolding of `LatinSquare.fig2Circulant`. -/
lemma fig2Circulant_def : fig2Circulant = circulantSquare 5 := rfl
/-- Evaluating `fig2Circulant` at `(i, j)`. -/
@[simp, grind =] lemma fig2Circulant_apply (i j : Fin 5) : fig2Circulant i j = j - i := rfl
/-- `fig2Circulant` is circulant. -/
theorem isCirculant_fig2Circulant : IsCirculant fig2Circulant := isCirculant_circulantSquare 5
/-- `fig2Circulant` has inner distance `1`. -/
theorem fig2Circulant_innerDist_eq_one : innerDist fig2Circulant = 1 :=
  innerDist_eq_one_of_zero_zero_one (by omega) (by decide) (by decide)
/-- Figure 2 (middle): the `5 × 5` shift-by-`2` Latin square. -/
def fig2Shift2 : LatinSquare (Fin 5) := shiftBySquare 5 2 (by decide)
/-- Definitional unfolding of `LatinSquare.fig2Shift2`. -/
lemma fig2Shift2_def : fig2Shift2 = shiftBySquare 5 2 (by decide) := rfl
/-- `fig2Shift2` is shift-by-`2`. -/
theorem isShiftBy_fig2Shift2 : IsShiftBy fig2Shift2 2 := isShiftBy_shiftBySquare 5 2 (by decide)
/-- `fig2Shift2` has inner distance `1`. -/
theorem fig2Shift2_innerDist_eq_one : innerDist fig2Shift2 = 1 :=
  innerDist_eq_one_of_zero_zero_one (by omega)
    (by rw [fig2Shift2_def, shiftBySquare_apply]; decide)
    (by rw [fig2Shift2_def, shiftBySquare_apply]; decide)
/-- Figure 2 (right): the `5 × 5` shift-by-`3` Latin square. -/
def fig2Shift3 : LatinSquare (Fin 5) := shiftBySquare 5 3 (by decide)
/-- Definitional unfolding of `LatinSquare.fig2Shift3`. -/
lemma fig2Shift3_def : fig2Shift3 = shiftBySquare 5 3 (by decide) := rfl
/-- `fig2Shift3` is shift-by-`3`. -/
theorem isShiftBy_fig2Shift3 : IsShiftBy fig2Shift3 3 := isShiftBy_shiftBySquare 5 3 (by decide)
/-- `fig2Shift3` has inner distance `1`. -/
theorem fig2Shift3_innerDist_eq_one : innerDist fig2Shift3 = 1 :=
  innerDist_eq_one_of_zero_zero_one (by omega)
    (by rw [fig2Shift3_def, shiftBySquare_apply]; decide)
    (by rw [fig2Shift3_def, shiftBySquare_apply]; decide)
/-- Verification of the `(2, 1)` entries (0-based `(1, 0)`) of Figure 2: `5, 4, 3` (`4, 3, 2`). -/
theorem fig2_entry_one_zero :
    fig2Circulant 1 0 = 4 ∧ fig2Shift2 1 0 = 3 ∧ fig2Shift3 1 0 = 2 := by
  refine ⟨by decide, ?_, ?_⟩ <;> [rw [fig2Shift2_def]; rw [fig2Shift3_def]] <;>
    rw [shiftBySquare_apply] <;> decide
end Witnesses
end Papers.arxiv_2107_06437
