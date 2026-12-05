module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Balaji, Andrew Lott, Alex Rice,
   "Schur's theorem in integer lattices", arXiv:2112.03127, https://arxiv.org/abs/2112.03127,
   DOI: https://doi.org/10.2140/involve.2022.15.857. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03127.MainTheorem
public import Papers.arxiv_2112_03127.ThreeColorsCert

/-!
# Three-Color Planar Exact Evaluation `S^*_2(3, 3) = 18`

This module formalizes the exact three-color planar modified Schur number `S^*_2(3, 3) = 18` from
Section 4 of Vishal Balaji, Andrew Lott, and Alex Rice, *Schur's Theorem in Integer Lattices*
(`SchurLatticeREVISED2.tex`):

1. **Three-color lower bound `S^*_2(3, 3) ≥ 18` via Figure 2 on `[17]^2`**: `fig2Rows` stores the
   17 packed 34-bit rows extracted from Figure 2 (`17by17counterexample.png`), and `fig2Coloring`
   decodes the palette index `((fig2Rows.getD (y - 1) 0) >>> (2 * (x - 1))) &&& 3` for
   `(x, y) ∈ [17]^2`. Bitwise row-mask verification proves
   `¬ HasMonoNondegenSchur 2 3 fig2Coloring`, yielding `18 ≤ maxModifiedSchurNumber 2 3 3`.
2. **Three-color upper bound `S^*_2(3, 3) ≤ 18` and exact evaluation `S^*_2(3, 3) = 18`**: palette
   symmetry reduces an arbitrary `3`-coloring of `[18]^2` to `Δ(1, 1) = 0` and `Δ(2, 1) ≠ 2`, from
   which soundness of `runThreeColorCert` together with `runThreeColorCert_valid` proves
   `hasMonoNondegenSchur_two_three_eighteen`, yielding `maxModifiedSchurNumber_two_three_three`.

## Main declarations

- `fig2Rows`, `fig2Rows_def`, `length_fig2Rows`, `fig2Coloring`, `fig2Coloring_def`,
  `fig2Coloring_apply`: explicit `3`-coloring of `[17]^2` from Figure 2.
- `not_hasMonoNondegenSchur_fig2Coloring`,
  `not_isLatticeSchurRamsey_two_two_three_three_seventeen`,
  `eighteen_le_maxModifiedSchurNumber_two_three_three`: avoidance of monochromatic
  `2`-nondegenerate Schur triples on `[17]^2` and lower bound `18 ≤ S^*_2(3, 3)`.
- `hasMonoNondegenSchur_two_three_eighteen`,
  `isLatticeSchurRamsey_two_two_three_three_eighteen`,
  `maxModifiedSchurNumber_two_three_three_le_eighteen`,
  `maxModifiedSchurNumber_two_three_three`: monochromatic forcing on `[18]^2` and exact value
  `S^*_2(3, 3) = 18`.

## Source correspondence

Corresponds to `SchurLatticeREVISED2.tex`:
- Section 4, computational evaluation `S^*_2(3, 3) = 18` (line 202) and Figure 2
  (`17by17counterexample.png`, lines 216–220): `fig2Rows`, `fig2Coloring`,
  `not_hasMonoNondegenSchur_fig2Coloring`,
  `not_isLatticeSchurRamsey_two_two_three_three_seventeen`,
  `eighteen_le_maxModifiedSchurNumber_two_three_three`,
  `hasMonoNondegenSchur_two_three_eighteen`,
  `isLatticeSchurRamsey_two_two_three_three_eighteen`,
  `maxModifiedSchurNumber_two_three_three_le_eighteen`,
  `maxModifiedSchurNumber_two_three_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03127

/-! ### 1. Three-Color Lower Bound `S^*_2(3, 3) ≥ 18` (`[17]^2` Counterexample) -/

section ThreeColorsLower

/-- Packed 34-bit row table for the explicit `3`-coloring of `[17]^2` free of nondegenerate Schur
triples: for `1 ≤ y ≤ 17` and `1 ≤ x ≤ 17`, bits `2 * (x - 1)` and `2 * (x - 1) + 1` of entry
`y - 1` encode the palette index in `{0, 1, 2}` at `(x, y)`. -/
def fig2Rows : List ℕ :=
  [
    0x1aa955540,
    0x22aa85550,
    0x2aaaa0554,
    0x228aa8154,
    0x1a82aa055,
    0x1aa2aa055,
    0x1aaaaa815,
    0x12a82aa05,
    0x10aa82a81,
    0x14aaa2aa4,
    0x142aa0aa9,
    0x150aaaaa9,
    0x1542aaaa9,
    0x1550aaa8a,
    0x05542aa82,
    0x01550aaa0,
    0x005551aa9
  ]

/-- Definitional unfolding of `fig2Rows`. -/
lemma fig2Rows_def :
    fig2Rows =
      [
        0x1aa955540,
        0x22aa85550,
        0x2aaaa0554,
        0x228aa8154,
        0x1a82aa055,
        0x1aa2aa055,
        0x1aaaaa815,
        0x12a82aa05,
        0x10aa82a81,
        0x14aaa2aa4,
        0x142aa0aa9,
        0x150aaaaa9,
        0x1542aaaa9,
        0x1550aaa8a,
        0x05542aa82,
        0x01550aaa0,
        0x005551aa9
      ] := by rfl

@[simp]
theorem length_fig2Rows : fig2Rows.length = 17 := by rfl

private def allLt17 (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => P k && allLt17 P k

private lemma allLt17_sound (P : ℕ → Bool) {n m : ℕ}
    (h : allLt17 P n = true) (hm : m < n) : P m = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allLt17, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private def checkFig2LtThree : Bool :=
  allLt17 (fun y ↦ allLt17 (fun x ↦ decide (((fig2Rows.getD y 0) >>> (2 * x)) &&& 3 < 3)) 17) 17

private lemma checkFig2LtThree_eq_true : checkFig2LtThree = true := rfl

/-- Every two-bit cell `(x, y)` (`x < 17`, `y < 17`) of `fig2Rows` has value strictly `< 3`. -/
theorem fig2Rows_entry_lt_three (x y : ℕ) (hx : x < 17) (hy : y < 17) :
    ((fig2Rows.getD y 0) >>> (2 * x)) &&& 3 < 3 := by
  have hy' := allLt17_sound _ checkFig2LtThree_eq_true hy
  exact decide_eq_true_eq.mp (allLt17_sound _ hy' hx)

/-- Explicit `3`-coloring of `[17]^2` decoded from `fig2Rows` via two-bit row shifts
`((fig2Rows.getD (y - 1) 0) >>> (2 * (x - 1))) &&& 3`. -/
def fig2Coloring (p : latticeBox 2 17) : Fin 3 :=
  ⟨((fig2Rows.getD ((p.1 1).toNat - 1) 0) >>> (2 * ((p.1 0).toNat - 1))) &&& 3,
    fig2Rows_entry_lt_three _ _
      (by have h := mem_latticeBox_iff.mp p.2 0; omega)
      (by have h := mem_latticeBox_iff.mp p.2 1; omega)⟩

/-- Definitional unfolding of `fig2Coloring`. -/
lemma fig2Coloring_def :
    fig2Coloring = fun p : latticeBox 2 17 ↦
      ⟨((fig2Rows.getD ((p.1 1).toNat - 1) 0) >>> (2 * ((p.1 0).toNat - 1))) &&& 3,
        fig2Rows_entry_lt_three _ _
          (by have h := mem_latticeBox_iff.mp p.2 0; omega)
          (by have h := mem_latticeBox_iff.mp p.2 1; omega)⟩ := by rfl

@[simp, grind =]
lemma fig2Coloring_apply (p : latticeBox 2 17) :
    (fig2Coloring p).val =
      ((fig2Rows.getD ((p.1 1).toNat - 1) 0) >>> (2 * ((p.1 0).toNat - 1))) &&& 3 := by rfl

private def fig2Mask0 : List ℕ :=
  [
    0x00007,
    0x08103,
    0x000c1,
    0x09061,
    0x01830,
    0x00830,
    0x00018,
    0x0860c,
    0x0c186,
    0x04081,
    0x060c0,
    0x03000,
    0x01800,
    0x00c04,
    0x10606,
    0x18303,
    0x1c080
  ]

private def fig2Mask1 : List ℕ :=
  [
    0x107f8,
    0x000fc,
    0x0003e,
    0x0001e,
    0x1000f,
    0x1000f,
    0x10007,
    0x10003,
    0x10001,
    0x18002,
    0x18001,
    0x1c001,
    0x1e001,
    0x1f000,
    0x0f800,
    0x07c00,
    0x03f41
  ]

private def fig2Mask2 : List ℕ :=
  [
    0x0f800,
    0x17e00,
    0x1ff00,
    0x16f80,
    0x0e7c0,
    0x0f7c0,
    0x0ffe0,
    0x079f0,
    0x03e78,
    0x03f7c,
    0x01f3e,
    0x00ffe,
    0x007fe,
    0x003fb,
    0x001f9,
    0x000fc,
    0x0003e
  ]

private def fig2ColorMask : ℕ → List ℕ
  | 0 => fig2Mask0
  | 1 => fig2Mask1
  | _ => fig2Mask2

private def allPosUpTo17 (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => P (k + 1) && allPosUpTo17 P k

private lemma allPosUpTo17_sound (P : ℕ → Bool) {n m : ℕ}
    (h : allPosUpTo17 P n = true) (hm1 : 1 ≤ m) (hm2 : m ≤ n) : P m = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allPosUpTo17, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hm2 with rfl | hlt
    · exact h.1
    · exact ih h.2 (Nat.lt_succ_iff.mp hlt)

private def stepRowX17 (y row x : ℕ) : Bool :=
  Nat.testBit ((fig2ColorMask ((row >>> (2 * (x - 1))) &&& 3)).getD (y - 1) 0) (x - 1)

private def stepRowY17 (y : ℕ) : Bool :=
  allPosUpTo17 (stepRowX17 y (fig2Rows.getD (y - 1) 0)) 17

private def checkAllRowMasks17 : Bool :=
  allPosUpTo17 stepRowY17 17

private lemma checkAllRowMasks17_eq_true : checkAllRowMasks17 = true := rfl

private lemma testBit_fig2ColorMask_of_row {x y c : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 17) (hy1 : 1 ≤ y) (hy2 : y ≤ 17)
    (hc : ((fig2Rows.getD (y - 1) 0) >>> (2 * (x - 1))) &&& 3 = c) :
    Nat.testBit ((fig2ColorMask c).getD (y - 1) 0) (x - 1) = true := by
  have hy := allPosUpTo17_sound stepRowY17 checkAllRowMasks17_eq_true hy1 hy2
  have hx := allPosUpTo17_sound (stepRowX17 y (fig2Rows.getD (y - 1) 0)) hy hx1 hx2
  dsimp only [stepRowX17] at hx
  rwa [hc] at hx

private def okHits17 (a1 a2 b2 hits : ℕ) : Bool :=
  hits == 0 || ((a1 * b2) % a2 == 0 && hits == 2 ^ ((a1 * b2) / a2 - 1))

private lemma not_okHits17_of_testBit {a1 a2 b1 b2 hits : ℕ}
    (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hdet : a1 * b2 ≠ a2 * b1)
    (hbit : Nat.testBit hits (b1 - 1) = true)
    (hok : okHits17 a1 a2 b2 hits = true) : False := by
  simp only [okHits17, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with rfl | ⟨hmod, rfl⟩
  · simp at hbit
  · rw [Nat.testBit_two_pow] at hbit
    simp only [decide_eq_true_eq] at hbit
    have hdiv := Nat.div_add_mod (a1 * b2) a2
    rw [hmod, add_zero] at hdiv
    have hprod_pos : 0 < a1 * b2 := Nat.mul_pos ha1 hb2
    set q : ℕ := (a1 * b2) / a2
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by
      rw [hq0, mul_zero] at hdiv
      exact hprod_pos.ne hdiv
    have hqb : q = b1 := by
      have hsucc := congrArg (· + 1) hbit
      rwa [Nat.sub_add_cancel hq_pos, Nat.sub_add_cancel hb1] at hsucc
    rw [hqb] at hdiv
    exact hdet hdiv.symm

private def stepB2_17 (m : List ℕ) (a1 a2 b2 : ℕ) : Bool :=
  okHits17 a1 a2 b2 (m.getD (b2 - 1) 0 &&& (m.getD (a2 + b2 - 1) 0 >>> a1))

private def stepA1_17 (m : List ℕ) (a2 a1 : ℕ) : Bool :=
  !(Nat.testBit (m.getD (a2 - 1) 0) (a1 - 1)) ||
    allPosUpTo17 (stepB2_17 m a1 a2) (17 - a2)

private def stepA2_17 (m : List ℕ) (a2 : ℕ) : Bool :=
  allPosUpTo17 (stepA1_17 m a2) 16

private def checkColor17 (c : ℕ) : Bool :=
  allPosUpTo17 (stepA2_17 (fig2ColorMask c)) 16

private lemma checkColor17_zero : checkColor17 0 = true := rfl
private lemma checkColor17_one : checkColor17 1 = true := rfl
private lemma checkColor17_two : checkColor17 2 = true := rfl

private lemma checkColor17_of_lt_three {c : ℕ} (hc : c < 3) : checkColor17 c = true := by
  match c, hc with
  | 0, _ => exact checkColor17_zero
  | 1, _ => exact checkColor17_one
  | 2, _ => exact checkColor17_two

/-- The `3`-coloring `fig2Coloring` on `[17]^2` admits no monochromatic `2`-nondegenerate Schur
triple. -/
theorem not_hasMonoNondegenSchur_fig2Coloring :
    ¬ HasMonoNondegenSchur 2 3 fig2Coloring := by
  rw [hasMonoNondegenSchur_iff]
  rintro ⟨x, hx, hnd, col, hcol⟩
  rw [isNondegenSchur_two_two_three_iff] at hnd
  obtain ⟨hsum, hdet⟩ := hnd
  have hsum0 : x 0 0 + x 1 0 = x 2 0 := congrFun hsum 0
  have hsum1 : x 0 1 + x 1 1 = x 2 1 := congrFun hsum 1
  have hx00 := mem_latticeBox_iff.mp (hx 0) 0
  have hx01 := mem_latticeBox_iff.mp (hx 0) 1
  have hx10 := mem_latticeBox_iff.mp (hx 1) 0
  have hx11 := mem_latticeBox_iff.mp (hx 1) 1
  have hx20 := mem_latticeBox_iff.mp (hx 2) 0
  have hx21 := mem_latticeBox_iff.mp (hx 2) 1
  let a1 : ℕ := (x 0 0).toNat
  let a2 : ℕ := (x 0 1).toNat
  let b1 : ℕ := (x 1 0).toNat
  let b2 : ℕ := (x 1 1).toNat
  let s1 : ℕ := (x 2 0).toNat
  let s2 : ℕ := (x 2 1).toNat
  have ha1 : 1 ≤ a1 ∧ a1 ≤ 16 := by dsimp [a1]; omega
  have ha2 : 1 ≤ a2 ∧ a2 ≤ 16 := by dsimp [a2]; omega
  have hb1 : 1 ≤ b1 ∧ b1 ≤ 17 := by dsimp [b1]; omega
  have hb2 : 1 ≤ b2 ∧ b2 ≤ 17 - a2 := by dsimp [b2, a2]; omega
  have hs1_eq : s1 = a1 + b1 := by dsimp [s1, a1, b1]; omega
  have hs2_eq : s2 = a2 + b2 := by dsimp [s2, a2, b2]; omega
  have hs1 : 1 ≤ s1 ∧ s1 ≤ 17 := by dsimp [s1]; omega
  have hs2 : 1 ≤ s2 ∧ s2 ≤ 17 := by dsimp [s2]; omega
  have hdet_nat : a1 * b2 ≠ a2 * b1 := by
    intro heq
    have hcast : ((a1 * b2 : ℕ) : ℤ) = ((a2 * b1 : ℕ) : ℤ) := congrArg Nat.cast heq
    push_cast at hcast
    have ha1z : (a1 : ℤ) = x 0 0 := by dsimp [a1]; omega
    have ha2z : (a2 : ℤ) = x 0 1 := by dsimp [a2]; omega
    have hb1z : (b1 : ℤ) = x 1 0 := by dsimp [b1]; omega
    have hb2z : (b2 : ℤ) = x 1 1 := by dsimp [b2]; omega
    rw [ha1z, hb2z, ha2z, hb1z] at hcast
    exact hdet hcast
  let m := fig2ColorMask col.val
  have hca : Nat.testBit (m.getD (a2 - 1) 0) (a1 - 1) = true :=
    testBit_fig2ColorMask_of_row ha1.1 (by omega) ha2.1 (by omega)
      (by simpa only [fig2Coloring_apply] using congrArg Fin.val (hcol 0))
  have hcb : Nat.testBit (m.getD (b2 - 1) 0) (b1 - 1) = true :=
    testBit_fig2ColorMask_of_row hb1.1 hb1.2 hb2.1 (by omega)
      (by simpa only [fig2Coloring_apply] using congrArg Fin.val (hcol 1))
  have hcs : Nat.testBit (m.getD (a2 + b2 - 1) 0) (a1 + b1 - 1) = true := by
    rw [← hs1_eq, ← hs2_eq]
    exact testBit_fig2ColorMask_of_row hs1.1 hs1.2 hs2.1 hs2.2
      (by simpa only [fig2Coloring_apply] using congrArg Fin.val (hcol 2))
  have ha2_step := allPosUpTo17_sound (stepA2_17 m) (checkColor17_of_lt_three col.isLt) ha2.1 ha2.2
  have ha1_step := allPosUpTo17_sound (stepA1_17 m a2) ha2_step ha1.1 ha1.2
  dsimp only [stepA1_17] at ha1_step
  rw [hca] at ha1_step
  simp only [Bool.not_true, Bool.false_or] at ha1_step
  have hok := allPosUpTo17_sound (stepB2_17 m a1 a2) ha1_step hb2.1 hb2.2
  dsimp only [stepB2_17] at hok
  have hbit_hits :
      Nat.testBit (m.getD (b2 - 1) 0 &&& (m.getD (a2 + b2 - 1) 0 >>> a1)) (b1 - 1) = true := by
    rw [Nat.testBit_and, hcb, Bool.true_and, Nat.testBit_shiftRight]
    have hidx : a1 + (b1 - 1) = a1 + b1 - 1 := by omega
    rw [hidx]
    exact hcs
  exact not_okHits17_of_testBit ha1.1 hb1.1 hb2.1 hdet_nat hbit_hits hok

/-- The planar box `[17]^2` does not force a monochromatic `2`-nondegenerate Schur triple under
`3`-colorings. -/
theorem not_isLatticeSchurRamsey_two_two_three_three_seventeen :
    ¬ IsLatticeSchurRamsey 2 2 3 3 17 := by
  rw [isLatticeSchurRamsey_iff]
  rintro ⟨_, h⟩
  exact not_hasMonoNondegenSchur_fig2Coloring (h fig2Coloring)

/-- Sharp three-color planar lower bound `18 ≤ S^*_2(3, 3)`. -/
theorem eighteen_le_maxModifiedSchurNumber_two_three_three :
    18 ≤ maxModifiedSchurNumber 2 3 3 :=
  Nat.succ_le_of_lt
    ((lt_maxModifiedSchurNumber_iff (by decide) (by decide)).mpr
      not_isLatticeSchurRamsey_two_two_three_three_seventeen)

end ThreeColorsLower

/-! ### 2. Three-Color Upper Bound `S^*_2(3, 3) ≤ 18` and Exact Evaluation `S^*_2(3, 3) = 18` -/

section ThreeColorsUpper

private def ptOfIdx18 (p : ℕ) (hp : p < 324) : latticeBox 2 18 :=
  ⟨![((p % 18 : ℕ) + 1 : ℤ), ((p / 18 : ℕ) + 1 : ℤ)],
    mem_latticeBox_iff.mpr fun m ↦ by fin_cases m <;> dsimp <;> omega⟩

private def IsConsistent18 (st : ℕ) (Δ : latticeBox 2 18 → Fin 3) : Prop :=
  ∀ (p : ℕ) (hp : p < 324) (c : Fin 3),
    Nat.testBit st (3 * p + c.val) = true → Δ (ptOfIdx18 p hp) ≠ c

private lemma testBit_eq_decide_div_mod (m n : ℕ) :
    Nat.testBit m n = decide ((m / 2 ^ n) % 2 = 1) := by
  have hz : (m >>> n).testBit 0 = m.testBit n := by
    rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [← hz, Nat.testBit_zero, Nat.shiftRight_eq_div_pow]

private lemma eq_of_forced_mask18 {st : ℕ} {Δ : latticeBox 2 18 → Fin 3}
    (hst : IsConsistent18 st Δ) {p : ℕ} (hp : p < 324) {c : ℕ} (hc : c < 3)
    (hmask : (st >>> (3 * p)) % 8 = 7 - (1 <<< c)) :
    Δ (ptOfIdx18 p hp) = ⟨c, hc⟩ := by
  have hbit : ∀ j : Fin 3, j.val ≠ c → Nat.testBit st (3 * p + j.val) = true := by
    intro j hjne
    rw [← Nat.testBit_shiftRight, testBit_eq_decide_div_mod, decide_eq_true_eq]
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc_cases with rfl | rfl | rfl
    · have h7 : 7 - (1 <<< 0) = 6 := rfl
      rw [h7] at hmask
      fin_cases j <;> dsimp only at hjne ⊢ <;> omega
    · have h7 : 7 - (1 <<< 1) = 5 := rfl
      rw [h7] at hmask
      fin_cases j <;> dsimp only at hjne ⊢ <;> omega
    · have h7 : 7 - (1 <<< 2) = 3 := rfl
      rw [h7] at hmask
      fin_cases j <;> dsimp only at hjne ⊢ <;> omega
  ext
  by_contra hne
  exact hst p hp (Δ (ptOfIdx18 p hp)) (hbit _ hne) rfl

private lemma testBit_setBitIfUnset_imp {st k m : ℕ}
    (hbit : Nat.testBit (setBitIfUnset st k) m = true) :
    m = k ∨ Nat.testBit st m = true := by
  rw [setBitIfUnset_def] at hbit
  split_ifs at hbit with hunset
  · simp only [beq_iff_eq, Nat.shiftRight_eq_div_pow] at hunset
    have hsh : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hsh] at hbit
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · right
      rw [testBit_eq_decide_div_mod, decide_eq_true_eq] at hbit ⊢
      have hm_pos : 0 < 2 ^ m := pos_iff_ne_zero.mpr (pow_ne_zero m (by decide))
      set d := k - m - 1
      have hk : k = m + 1 + d := by omega
      have hpow : 2 ^ k = 2 ^ m * (2 * 2 ^ d) := by
        rw [hk, pow_add, pow_succ]; ring
      rw [hpow, Nat.add_mul_div_left _ _ hm_pos] at hbit
      omega
    · exact Or.inl rfl
    · right
      rw [testBit_eq_decide_div_mod, decide_eq_true_eq] at hbit ⊢
      have hk_pos : 0 < 2 ^ k := pos_iff_ne_zero.mpr (pow_ne_zero k (by decide))
      set d := m - (k + 1)
      have hm : m = (k + 1) + d := by omega
      have hdiv1 : (st + 2 ^ k) / 2 ^ (k + 1) = st / 2 ^ (k + 1) := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_div_right st hk_pos]
        omega
      rw [hm, pow_add, ← Nat.div_div_eq_div_mul] at hbit ⊢
      rwa [hdiv1] at hbit
  · exact Or.inr hbit

private lemma isConsistent18_setBitIfUnset {st : ℕ} {Δ : latticeBox 2 18 → Fin 3}
    (hst : IsConsistent18 st Δ) {r : ℕ} (hr : r < 324) {c : ℕ} (hc : c < 3)
    (hforb : Δ (ptOfIdx18 r hr) ≠ ⟨c, hc⟩) :
    IsConsistent18 (setBitIfUnset st (3 * r + c)) Δ := by
  intro p hp j hbit
  rcases testBit_setBitIfUnset_imp hbit with heq | h1
  · have hjlt := j.isLt
    have hpr : p = r := by omega
    have hjc : j.val = c := by omega
    subst hpr
    have hj_eq : j = ⟨c, hc⟩ := Fin.ext hjc
    rw [hj_eq]
    exact hforb
  · exact hst p hp j h1

private lemma not_mono_triple18 {Δ : latticeBox 2 18 → Fin 3}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ)
    {p q r : ℕ} (hp : p < 324) (hq : q < 324) (hr : r < 324)
    (hsumx : (p % 18 + 1) + (q % 18 + 1) = r % 18 + 1)
    (hsumy : (p / 18 + 1) + (q / 18 + 1) = r / 18 + 1)
    (hdet : (p % 18 + 1) * (q / 18 + 1) ≠ (p / 18 + 1) * (q % 18 + 1))
    {c : Fin 3}
    (hcp : Δ (ptOfIdx18 p hp) = c)
    (hcq : Δ (ptOfIdx18 q hq) = c)
    (hcr : Δ (ptOfIdx18 r hr) = c) : False := by
  apply hno
  rw [hasMonoNondegenSchur_iff]
  let xp := ptOfIdx18 p hp
  let xq := ptOfIdx18 q hq
  let xr := ptOfIdx18 r hr
  let x : Fin 3 → Fin 2 → ℤ := ![xp.1, xq.1, xr.1]
  have hx : ∀ i : Fin 3, x i ∈ latticeBox 2 18 := by
    intro i; fin_cases i <;> dsimp [x]; exacts [xp.2, xq.2, xr.2]
  refine ⟨x, hx, ?_, c, fun i ↦ ?_⟩
  · rw [isNondegenSchur_two_two_three_iff]
    refine ⟨?_, ?_⟩
    · ext m; fin_cases m <;> simp [x, xp, xq, xr, ptOfIdx18] <;> omega
    · simp only [x, xp, xq, ptOfIdx18, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro heq
      exact hdet (by exact_mod_cast heq)
  · fin_cases i <;> dsimp [x]; exacts [hcp, hcq, hcr]

private lemma stepThreeColorOp_sound {Δ : latticeBox 2 18 → Fin 3}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ) {op : ℕ} {stack stack' : List ℕ}
    (hstep : stepThreeColorOp op stack = some stack')
    (hex : ∃ st ∈ stack, IsConsistent18 st Δ) :
    ∃ st' ∈ stack', IsConsistent18 st' Δ := by
  cases stack with
  | nil => simp at hstep
  | cons st rest =>
    rw [stepThreeColorOp_cons] at hstep
    dsimp only at hstep
    split at hstep
    · next htag0 =>
      split at hstep
      · next hbnd =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
        rcases hbnd with ⟨⟨⟨hp, hq⟩, hr⟩, hc⟩
        split at hstep
        · next htri =>
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at htri
          rcases htri with ⟨⟨hsumx, hsumy⟩, hdet⟩
          rcases hex with ⟨s, hs, hcons⟩
          rw [List.mem_cons] at hs
          rcases hs with rfl | hrest
          · split at hstep
            · next hspq =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hspq
              injection hstep with hst'
              subst hst'
              have hcp := eq_of_forced_mask18 hcons hp hc hspq.1
              have hcq := eq_of_forced_mask18 hcons hq hc hspq.2
              have hne : Δ (ptOfIdx18 ((op >>> 20) % 512) hr) ≠ ⟨(op >>> 29) % 4, hc⟩ :=
                fun hcr ↦ not_mono_triple18 hno hp hq hr hsumx hsumy hdet hcp hcq hcr
              exact ⟨_, List.mem_cons_self, isConsistent18_setBitIfUnset hcons hr hc hne⟩
            · split at hstep
              · next hspr =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hspr
                injection hstep with hst'
                subst hst'
                have hcp := eq_of_forced_mask18 hcons hp hc hspr.1
                have hcr := eq_of_forced_mask18 hcons hr hc hspr.2
                have hne : Δ (ptOfIdx18 ((op >>> 11) % 512) hq) ≠ ⟨(op >>> 29) % 4, hc⟩ :=
                  fun hcq ↦ not_mono_triple18 hno hp hq hr hsumx hsumy hdet hcp hcq hcr
                exact ⟨_, List.mem_cons_self, isConsistent18_setBitIfUnset hcons hq hc hne⟩
              · split at hstep
                · next hsqr =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hsqr
                  injection hstep with hst'
                  subst hst'
                  have hcq := eq_of_forced_mask18 hcons hq hc hsqr.1
                  have hcr := eq_of_forced_mask18 hcons hr hc hsqr.2
                  have hne : Δ (ptOfIdx18 ((op >>> 2) % 512) hp) ≠ ⟨(op >>> 29) % 4, hc⟩ :=
                    fun hcp ↦ not_mono_triple18 hno hp hq hr hsumx hsumy hdet hcp hcq hcr
                  exact ⟨_, List.mem_cons_self, isConsistent18_setBitIfUnset hcons hp hc hne⟩
                · simp at hstep
          · split at hstep
            · injection hstep with hst'; subst hst'
              exact ⟨s, List.mem_cons_of_mem _ hrest, hcons⟩
            · split at hstep
              · injection hstep with hst'; subst hst'
                exact ⟨s, List.mem_cons_of_mem _ hrest, hcons⟩
              · split at hstep
                · injection hstep with hst'; subst hst'
                  exact ⟨s, List.mem_cons_of_mem _ hrest, hcons⟩
                · simp at hstep
        · simp at hstep
      · simp at hstep
    · split at hstep
      · next htag1 =>
        split at hstep
        · next hcl =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcl
          rcases hcl with ⟨hp, hmask⟩
          injection hstep with hst'
          subst hst'
          rcases hex with ⟨s, hs, hcons⟩
          rw [List.mem_cons] at hs
          rcases hs with rfl | hrest
          · exfalso
            set p := (op >>> 2) % 512
            set j := Δ (ptOfIdx18 p hp)
            have hjlt := j.isLt
            have htb : Nat.testBit s (3 * p + j.val) = true := by
              rw [← Nat.testBit_shiftRight, testBit_eq_decide_div_mod, decide_eq_true_eq]
              have hj3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
              rcases hj3 with h0 | h1 | h2
              · rw [h0]; omega
              · rw [h1]; omega
              · rw [h2]; omega
            exact hcons p hp j htb rfl
          · exact ⟨s, hrest, hcons⟩
        · simp at hstep
      · split at hstep
        · next htag2 =>
          split at hstep
          · next hbnd =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
            rcases hbnd with ⟨hp, hc⟩
            injection hstep with hst'
            subst hst'
            rcases hex with ⟨s, hs, hcons⟩
            rw [List.mem_cons] at hs
            rcases hs with rfl | hrest
            · set p := (op >>> 2) % 512
              set c := (op >>> 11) % 4
              by_cases hval : Δ (ptOfIdx18 p hp) = ⟨c, hc⟩
              · have hc1 : (c + 1) % 3 < 3 := by omega
                have hc2 : (c + 2) % 3 < 3 := by omega
                have hne1 : Δ (ptOfIdx18 p hp) ≠ ⟨(c + 1) % 3, hc1⟩ := by
                  rw [hval]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
                have hne2 : Δ (ptOfIdx18 p hp) ≠ ⟨(c + 2) % 3, hc2⟩ := by
                  rw [hval]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
                exact ⟨_, List.mem_cons_self,
                  isConsistent18_setBitIfUnset
                    (isConsistent18_setBitIfUnset hcons hp hc1 hne1) hp hc2 hne2⟩
              · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                  isConsistent18_setBitIfUnset hcons hp hc hval⟩
            · exact ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hcons⟩
          · simp at hstep
        · simp at hstep

private lemma runThreeColorWord_sound {Δ : latticeBox 2 18 → Fin 3}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ) :
    ∀ (cnt w : ℕ) (stack stack' : List ℕ),
      runThreeColorWord cnt w stack = some stack' →
      (∃ st ∈ stack, IsConsistent18 st Δ) →
      ∃ st' ∈ stack', IsConsistent18 st' Δ
  | 0, _, stack, stack', hrun, hex => by
    simp only [runThreeColorWord_zero, Option.some.injEq] at hrun
    subst hrun; exact hex
  | k + 1, w, stack, stack', hrun, hex => by
    rw [runThreeColorWord_succ] at hrun
    cases hstep : stepThreeColorOp (w % (1 <<< 31)) stack with
    | none => rw [hstep] at hrun; simp at hrun
    | some mid =>
      rw [hstep] at hrun
      exact runThreeColorWord_sound hno k (w >>> 31) mid stack' hrun
        (stepThreeColorOp_sound hno hstep hex)

private lemma runThreeColorBlock_sound {Δ : latticeBox 2 18 → Fin 3}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ) :
    ∀ (blk : List (ℕ × ℕ)) (stack stack' : List ℕ),
      runThreeColorBlock blk stack = some stack' →
      (∃ st ∈ stack, IsConsistent18 st Δ) →
      ∃ st' ∈ stack', IsConsistent18 st' Δ
  | [], stack, stack', hrun, hex => by
    simp only [runThreeColorBlock_nil, Option.some.injEq] at hrun
    subst hrun; exact hex
  | (cnt, w) :: rest, stack, stack', hrun, hex => by
    rw [runThreeColorBlock_cons] at hrun
    cases hword : runThreeColorWord cnt w stack with
    | none => rw [hword] at hrun; simp at hrun
    | some mid =>
      rw [hword] at hrun
      exact runThreeColorBlock_sound hno rest mid stack' hrun
        (runThreeColorWord_sound hno cnt w stack mid hword hex)

private lemma runThreeColorBlocks_sound {Δ : latticeBox 2 18 → Fin 3}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ) :
    ∀ (blocks : List (List (ℕ × ℕ))) (stack stack' : List ℕ),
      runThreeColorBlocks blocks stack = some stack' →
      (∃ st ∈ stack, IsConsistent18 st Δ) →
      ∃ st' ∈ stack', IsConsistent18 st' Δ
  | [], stack, stack', hrun, hex => by
    simp only [runThreeColorBlocks_nil, Option.some.injEq] at hrun
    subst hrun; exact hex
  | blk :: rest, stack, stack', hrun, hex => by
    rw [runThreeColorBlocks_cons] at hrun
    cases hblk : runThreeColorBlock blk stack with
    | none => rw [hblk] at hrun; simp at hrun
    | some mid =>
      rw [hblk] at hrun
      exact runThreeColorBlocks_sound hno rest mid stack' hrun
        (runThreeColorBlock_sound hno blk stack mid hblk hex)

private lemma runThreeColorCert_sound {Δ : latticeBox 2 18 → Fin 3}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ)
    (blocks : List (List (ℕ × ℕ))) (stack : List ℕ)
    (hrun : runThreeColorCert blocks stack = true)
    (hex : ∃ st ∈ stack, IsConsistent18 st Δ) : False := by
  rw [runThreeColorCert_def] at hrun
  cases hblks : runThreeColorBlocks blocks stack with
  | none => rw [hblks] at hrun; simp at hrun
  | some st =>
    rw [hblks] at hrun
    simp only [List.isEmpty_iff] at hrun
    obtain ⟨s, hs, _⟩ := runThreeColorBlocks_sound hno blocks stack st hblks hex
    subst hrun; nomatch hs

private lemma hasMonoNondegenSchur_two_three_eighteen_of_norm
    {Δ : latticeBox 2 18 → Fin 3}
    (h11 : Δ (ptOfIdx18 0 (by decide)) = 0)
    (h21 : Δ (ptOfIdx18 1 (by decide)) ≠ 2) :
    HasMonoNondegenSchur 2 3 Δ := by
  by_contra hno
  have hinit : IsConsistent18 38 Δ := by
    intro p hp c hbit
    have : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
    rcases this with rfl | rfl | hp2
    · fin_cases c
      · exact absurd hbit (by decide)
      · intro h; exact absurd (h11.symm.trans h) (by decide)
      · intro h; exact absurd (h11.symm.trans h) (by decide)
    · fin_cases c
      · exact absurd hbit (by decide)
      · exact absurd hbit (by decide)
      · exact h21
    · have hge : 6 ≤ 3 * p + c.val := by omega
      have hlt : 38 < 2 ^ (3 * p + c.val) :=
        lt_of_lt_of_le (by decide : 38 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hge)
      rw [testBit_eq_decide_div_mod, Nat.div_eq_of_lt hlt] at hbit
      exact absurd hbit (by decide)
  exact runThreeColorCert_sound hno _ _ runThreeColorCert_valid
    ⟨_, List.mem_cons_self, hinit⟩

/-- Every `3`-coloring of `[18]^2` admits a monochromatic `2`-nondegenerate Schur triple. -/
theorem hasMonoNondegenSchur_two_three_eighteen (Δ : latticeBox 2 18 → Fin 3) :
    HasMonoNondegenSchur 2 3 Δ := by
  let p₀ := ptOfIdx18 0 (by decide)
  let p₁ := ptOfIdx18 1 (by decide)
  let e₁ : Fin 3 ≃ Fin 3 := Equiv.swap (Δ p₀) 0
  let Δ₁ : latticeBox 2 18 → Fin 3 := e₁ ∘ Δ
  have hΔ₁_0 : Δ₁ p₀ = 0 := Equiv.swap_apply_left (Δ p₀) 0
  let e₂ : Fin 3 ≃ Fin 3 := if Δ₁ p₁ = 2 then Equiv.swap 1 2 else Equiv.refl (Fin 3)
  let Δ₂ : latticeBox 2 18 → Fin 3 := e₂ ∘ Δ₁
  have hΔ₂_0 : Δ₂ p₀ = 0 := by
    dsimp only [Δ₂, Function.comp_apply, e₂]
    rw [hΔ₁_0]
    split_ifs <;> rfl
  have hΔ₂_1 : Δ₂ p₁ ≠ 2 := by
    dsimp only [Δ₂, Function.comp_apply, e₂]
    split_ifs with h2
    · rw [h2]; decide
    · exact h2
  rw [← hasMonoNondegenSchur_comp_equiv_iff e₁, ← hasMonoNondegenSchur_comp_equiv_iff e₂]
  exact hasMonoNondegenSchur_two_three_eighteen_of_norm hΔ₂_0 hΔ₂_1

/-- The planar box `[18]^2` forces a monochromatic `2`-nondegenerate Schur triple under every
`3`-coloring. -/
theorem isLatticeSchurRamsey_two_two_three_three_eighteen :
    IsLatticeSchurRamsey 2 2 3 3 18 :=
  isLatticeSchurRamsey_iff.mpr ⟨by decide, hasMonoNondegenSchur_two_three_eighteen⟩

/-- Sharp three-color planar upper bound `S^*_2(3, 3) ≤ 18`. -/
theorem maxModifiedSchurNumber_two_three_three_le_eighteen :
    maxModifiedSchurNumber 2 3 3 ≤ 18 :=
  (maxModifiedSchurNumber_le_iff (by decide) (by decide)).mpr
    isLatticeSchurRamsey_two_two_three_three_eighteen

/-- **Exact three-color planar modified Schur number**: `S^*_2(3, 3) = 18`. -/
theorem maxModifiedSchurNumber_two_three_three :
    maxModifiedSchurNumber 2 3 3 = 18 :=
  le_antisymm maxModifiedSchurNumber_two_three_three_le_eighteen
    eighteen_le_maxModifiedSchurNumber_two_three_three

end ThreeColorsUpper

end Papers.arxiv_2112_03127
