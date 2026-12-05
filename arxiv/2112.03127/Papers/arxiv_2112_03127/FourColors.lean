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

/-!
# Four-Color Planar Lower Bound `S^*_2(4, 3) ≥ 49`

This module formalizes the four-color planar lower bound `S^*_2(4, 3) ≥ 49` from Section 4 of
Vishal Balaji, Andrew Lott, and Alex Rice, *Schur's Theorem in Integer Lattices*
(`SchurLatticeREVISED2.tex`):

1. **Packed row representation of Figure 3 on `[48]^2`**: `fig3Rows` stores the 48 packed 96-bit
   rows extracted from Figure 3 (`48by48counterexample.png`), and `fig3Coloring` decodes the
   palette index `((fig3Rows.getD (y - 1) 0) >>> (2 * (x - 1))) &&& 3` for `(x, y) ∈ [48]^2`.
2. **Bitwise verification of nondegenerate Schur avoidance**:
   `not_hasMonoNondegenSchur_fig3Coloring` verifies that every monochromatic Schur triple
   `a + b = s` in `[48]^2` under `fig3Coloring` satisfies `a_1 b_2 = a_2 b_1`, yielding
   `¬ IsLatticeSchurRamsey 2 2 4 3 48` and `49 ≤ maxModifiedSchurNumber 2 4 3`.

## Main declarations

- `fig3Rows`, `fig3Rows_def`, `length_fig3Rows`, `fig3Coloring`, `fig3Coloring_def`,
  `fig3Coloring_apply`: explicit `4`-coloring of `[48]^2` from Figure 3.
- `not_hasMonoNondegenSchur_fig3Coloring`,
  `not_isLatticeSchurRamsey_two_two_four_three_fortyEight`,
  `fortyNine_le_maxModifiedSchurNumber_two_four_three`: avoidance of monochromatic
  `2`-nondegenerate Schur triples on `[48]^2` and lower bound `49 ≤ S^*_2(4, 3)`.

## Source correspondence

Corresponds to `SchurLatticeREVISED2.tex`:
- Section 4, computational bound `S^*_2(4, 3) ≥ 49` (line 202) and Figure 3
  (`48by48counterexample.png`, lines 222–226): `fig3Rows`, `fig3Coloring`,
  `not_hasMonoNondegenSchur_fig3Coloring`,
  `not_isLatticeSchurRamsey_two_two_four_three_fortyEight`,
  `fortyNine_le_maxModifiedSchurNumber_two_four_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03127

/-! ### 1. Four-Color Lower Bound `S^*_2(4, 3) ≥ 49` (`[48]^2` Counterexample) -/

section FourColors

/-- Packed 96-bit row table for the explicit `4`-coloring of `[48]^2` free of nondegenerate Schur
triples: for `1 ≤ y ≤ 48` and `1 ≤ x ≤ 48`, bits `2 * (x - 1)` and `2 * (x - 1) + 1` of entry
`y - 1` encode the palette index in `{0, 1, 2, 3}` at `(x, y)`. -/
def fig3Rows : List ℕ :=
  [0xd5557d553003eaafaab000ff, 0x55555f557c00faabeaa0000f,
   0x55d557d55f003eaaaaabc003, 0x557555f557c00faaaaaaf000,
   0xd55d557d55f003eaaaaabf00, 0x7557555f557c00faaaaaabc0,
   0x5d55d557d55f003eaafaaaf0, 0x5d557555f557c00faaaeaabc,
   0x5dd55d557555f003eaaaaaaf, 0x557557555d557c00faaaaaa8,
   0x555d55d557555f003faaaaaa, 0x55575575555557c003eaaeaa,
   0xd555d65d555555f000faabaa, 0xf55575575555555f003eaafa,
   0x7d557d0155555557c00faaaa, 0x57555f4555555555f003eaaa,
   0x55d557c55d5555557c00faaa, 0x557d55f5555555555f003eaa,
   0xd55f557d15d5555557c00faa, 0xf555d55f14bf557d55f003ea,
   0x3d555555c0a7d55f557c00fa, 0x0f555555f115f557d55f003e,
   0x03d5555555557d55f557c00f, 0x00f5555555554f555d55f003,
   0x003d5555555567d55d557c00, 0xc00f5555557445f557555f00,
   0xa003d555555d597d55d557c0, 0xac00f5555557d54f557555f0,
   0xab003f557555f547d55d557c, 0xaac003d555557d40f557555c,
   0xaaf000f557555f597d55d554, 0xaabf003d557557d95f557754,
   0xaaabc00f555555f517d555d4, 0xeaaaf003d55f557465f55555,
   0xfaaabc00f557d55f453d55dd, 0xbeaaaf003d557557555f5557,
   0x2aaaabc00f555d55f557d555, 0x2aaaaaf003d557557555f555,
   0x2aafaabc00f555d55f515d55, 0x3aaaeaaf003d557557555775,
   0x3eaabaabc00f555d55d11155, 0x0faaaeaaf003d55755775555,
   0x03eaaeaabc00f555d557e555, 0x00faabaaaf003d557555c555,
   0x003eaaeaabc00f555d557d55, 0xc00faaaaaaf003d557555495,
   0xf003eaaaaabc00f555d55714, 0xfc00faaaaaaf003f5a755591]

/-- Definitional unfolding of `fig3Rows`. -/
lemma fig3Rows_def :
    fig3Rows =
      [0xd5557d553003eaafaab000ff, 0x55555f557c00faabeaa0000f,
       0x55d557d55f003eaaaaabc003, 0x557555f557c00faaaaaaf000,
       0xd55d557d55f003eaaaaabf00, 0x7557555f557c00faaaaaabc0,
       0x5d55d557d55f003eaafaaaf0, 0x5d557555f557c00faaaeaabc,
       0x5dd55d557555f003eaaaaaaf, 0x557557555d557c00faaaaaa8,
       0x555d55d557555f003faaaaaa, 0x55575575555557c003eaaeaa,
       0xd555d65d555555f000faabaa, 0xf55575575555555f003eaafa,
       0x7d557d0155555557c00faaaa, 0x57555f4555555555f003eaaa,
       0x55d557c55d5555557c00faaa, 0x557d55f5555555555f003eaa,
       0xd55f557d15d5555557c00faa, 0xf555d55f14bf557d55f003ea,
       0x3d555555c0a7d55f557c00fa, 0x0f555555f115f557d55f003e,
       0x03d5555555557d55f557c00f, 0x00f5555555554f555d55f003,
       0x003d5555555567d55d557c00, 0xc00f5555557445f557555f00,
       0xa003d555555d597d55d557c0, 0xac00f5555557d54f557555f0,
       0xab003f557555f547d55d557c, 0xaac003d555557d40f557555c,
       0xaaf000f557555f597d55d554, 0xaabf003d557557d95f557754,
       0xaaabc00f555555f517d555d4, 0xeaaaf003d55f557465f55555,
       0xfaaabc00f557d55f453d55dd, 0xbeaaaf003d557557555f5557,
       0x2aaaabc00f555d55f557d555, 0x2aaaaaf003d557557555f555,
       0x2aafaabc00f555d55f515d55, 0x3aaaeaaf003d557557555775,
       0x3eaabaabc00f555d55d11155, 0x0faaaeaaf003d55755775555,
       0x03eaaeaabc00f555d557e555, 0x00faabaaaf003d557555c555,
       0x003eaaeaabc00f555d557d55, 0xc00faaaaaaf003d557555495,
       0xf003eaaaaabc00f555d55714, 0xfc00faaaaaaf003f5a755591] := by rfl

@[simp]
theorem length_fig3Rows : fig3Rows.length = 48 := by rfl

/-- Explicit `4`-coloring of `[48]^2` decoded from `fig3Rows` via two-bit row shifts
`((fig3Rows.getD (y - 1) 0) >>> (2 * (x - 1))) &&& 3`. -/
def fig3Coloring (p : latticeBox 2 48) : Fin 4 :=
  ⟨((fig3Rows.getD ((p.1 1).toNat - 1) 0) >>> (2 * ((p.1 0).toNat - 1))) &&& 3,
    Nat.and_lt_two_pow _ (n := 2) (by decide)⟩

/-- Definitional unfolding of `fig3Coloring`. -/
lemma fig3Coloring_def :
    fig3Coloring = fun p : latticeBox 2 48 ↦
      ⟨((fig3Rows.getD ((p.1 1).toNat - 1) 0) >>> (2 * ((p.1 0).toNat - 1))) &&& 3,
        Nat.and_lt_two_pow _ (n := 2) (by decide)⟩ := by rfl

@[simp, grind =]
lemma fig3Coloring_apply (p : latticeBox 2 48) :
    (fig3Coloring p).val =
      ((fig3Rows.getD ((p.1 1).toNat - 1) 0) >>> (2 * ((p.1 0).toNat - 1))) &&& 3 := by rfl

private def fig3Mask0 (y : ℕ) : ℕ :=
  cond (Nat.ble y 24)
    (cond (Nat.ble y 12)
      (cond (Nat.ble y 6)
        (cond (Nat.ble y 3)
          (cond (Nat.ble y 2)
            (cond (Nat.ble y 1) 0x0000be0003f0 0x00001f0003fc)
            (0x00000f80007e))
          (cond (Nat.ble y 5)
            (cond (Nat.ble y 4) 0x000007c0003f 0x000003e0000f)
            (0x000001f00007)))
        (cond (Nat.ble y 9)
          (cond (Nat.ble y 8)
            (cond (Nat.ble y 7) 0x000000f80003 0x0000007c0001)
            (0x0000003e0000))
          (cond (Nat.ble y 11)
            (cond (Nat.ble y 10) 0x0000001f0001 0x0000000f8000)
            (0x00000007e000))))
      (cond (Nat.ble y 18)
        (cond (Nat.ble y 15)
          (cond (Nat.ble y 14)
            (cond (Nat.ble y 13) 0x00000003f000 0x00000000f800)
            (0x000e00007c00))
          (cond (Nat.ble y 17)
            (cond (Nat.ble y 16) 0x000400003e00 0x000400001f00)
            (0x000000000f80)))
        (cond (Nat.ble y 21)
          (cond (Nat.ble y 20)
            (cond (Nat.ble y 19) 0x0000800007c0 0x0000900003e0)
            (0x8000700001f0))
          (cond (Nat.ble y 23)
            (cond (Nat.ble y 22) 0xc000280000f8 0xe0000000007c)
            (0xf0000040003e)))))
    (cond (Nat.ble y 36)
      (cond (Nat.ble y 30)
        (cond (Nat.ble y 27)
          (cond (Nat.ble y 26)
            (cond (Nat.ble y 25) 0xf8000000001f 0x7c000140000f)
            (0x3e0000000007))
          (cond (Nat.ble y 29)
            (cond (Nat.ble y 28) 0x1f0000040003 0x0f8000040001)
            (0x07e000070001)))
        (cond (Nat.ble y 33)
          (cond (Nat.ble y 32)
            (cond (Nat.ble y 31) 0x03f000000001 0x00f800000001)
            (0x007c00008001))
          (cond (Nat.ble y 35)
            (cond (Nat.ble y 34) 0x003e00010000 0x001f00004800)
            (0x000f80000000))))
      (cond (Nat.ble y 42)
        (cond (Nat.ble y 39)
          (cond (Nat.ble y 38)
            (cond (Nat.ble y 37) 0x8007c0000000 0x8003e0000000)
            (0x8001f0000200))
          (cond (Nat.ble y 41)
            (cond (Nat.ble y 40) 0x8000f8000000 0x80007c0002a0)
            (0xc0003e000000)))
        (cond (Nat.ble y 45)
          (cond (Nat.ble y 44)
            (cond (Nat.ble y 43) 0xe0001f000000 0xf0000f800040)
            (0xf80007c00000))
          (cond (Nat.ble y 47)
            (cond (Nat.ble y 46) 0x7c0003e00010 0x3e0001f00009)
            (0x1f0000f80002)))))

private def fig3Mask1 (y : ℕ) : ℕ :=
  cond (Nat.ble y 24)
    (cond (Nat.ble y 12)
      (cond (Nat.ble y 6)
        (cond (Nat.ble y 3)
          (cond (Nat.ble y 2)
            (cond (Nat.ble y 1) 0x7f9f00000000 0xffcf80000000)
            (0xf7e7c0000000))
          (cond (Nat.ble y 5)
            (cond (Nat.ble y 4) 0xfbf3e0000000 0x7df9f0000000)
            (0xbefcf8000000)))
        (cond (Nat.ble y 9)
          (cond (Nat.ble y 8)
            (cond (Nat.ble y 7) 0xdf7e7c000000 0xdfbf3e000000)
            (0xd7dfbf000000))
          (cond (Nat.ble y 11)
            (cond (Nat.ble y 10) 0xfbefdf800000 0xfdf7efc00000)
            (0xfefbffe00000))))
      (cond (Nat.ble y 18)
        (cond (Nat.ble y 15)
          (cond (Nat.ble y 14)
            (cond (Nat.ble y 13) 0x7f6dfff00000 0x3fbefffc0000)
            (0x9f91fffe0000))
          (cond (Nat.ble y 17)
            (cond (Nat.ble y 16) 0xefcbffff0000 0xf7e3dfff8000)
            (0xf9f3ffffc000)))
        (cond (Nat.ble y 21)
          (cond (Nat.ble y 20)
            (cond (Nat.ble y 19) 0x7cf977ffe000 0x3f7c60f9f000)
            (0x1fff027cf800))
          (cond (Nat.ble y 23)
            (cond (Nat.ble y 22) 0x0fff173e7c00 0x07ffff9f3e00)
            (0x03ffff8fdf00)))))
    (cond (Nat.ble y 36)
      (cond (Nat.ble y 30)
        (cond (Nat.ble y 27)
          (cond (Nat.ble y 26)
            (cond (Nat.ble y 25) 0x01ffffa7df80 0x00fffab3efc0)
            (0x007ffdd9f7e0))
          (cond (Nat.ble y 29)
            (cond (Nat.ble y 28) 0x003ffe78fbf0 0x000fbf3a7df8)
            (0x0007ff983efc)))
        (cond (Nat.ble y 33)
          (cond (Nat.ble y 32)
            (cond (Nat.ble y 31) 0x0003efcd9f7e 0x0001fbe5cfae)
            (0x0000fff367f6))
          (cond (Nat.ble y 35)
            (cond (Nat.ble y 34) 0x00007cfab3ff 0x00003e7cb1f5)
            (0x00001fbefcfe))))
      (cond (Nat.ble y 42)
        (cond (Nat.ble y 39)
          (cond (Nat.ble y 38)
            (cond (Nat.ble y 37) 0x00000fdf3e7f 0x000007efbf3f)
            (0x000003f7cddf))
          (cond (Nat.ble y 41)
            (cond (Nat.ble y 40) 0x000001fbefeb 0x000000fdf55f)
            (0x0000007efaff)))
        (cond (Nat.ble y 45)
          (cond (Nat.ble y 44)
            (cond (Nat.ble y 43) 0x0000003f7e3f 0x0000001fbf3f)
            (0x0000000fdf9f))
          (cond (Nat.ble y 47)
            (cond (Nat.ble y 46) 0x00000007efe7 0x00000003f7e6)
            (0x00000000cbf5)))))

private def fig3Mask2 (y : ℕ) : ℕ :=
  cond (Nat.ble y 24)
    (cond (Nat.ble y 12)
      (cond (Nat.ble y 6)
        (cond (Nat.ble y 3)
          (cond (Nat.ble y 2)
            (cond (Nat.ble y 1) 0x0000007cf800 0x0000003e7c00)
            (0x0000001ffe00))
          (cond (Nat.ble y 5)
            (cond (Nat.ble y 4) 0x0000000fff00 0x00000007ff80)
            (0x00000003ffe0)))
        (cond (Nat.ble y 9)
          (cond (Nat.ble y 8)
            (cond (Nat.ble y 7) 0x00000001f3f0 0x00000000fdf8)
            (0x000000007ffc))
          (cond (Nat.ble y 11)
            (cond (Nat.ble y 10) 0x000000003ffe 0x000000000fff)
            (0x0000000007df))))
      (cond (Nat.ble y 18)
        (cond (Nat.ble y 15)
          (cond (Nat.ble y 14)
            (cond (Nat.ble y 13) 0x0010000003ef 0x0000000001f3)
            (0x0000000000ff))
          (cond (Nat.ble y 17)
            (cond (Nat.ble y 16) 0x00000000007f 0x00000000003f)
            (0x00000000001f)))
        (cond (Nat.ble y 21)
          (cond (Nat.ble y 20)
            (cond (Nat.ble y 19) 0x00000000000f 0x000008000007)
            (0x00000c000003))
          (cond (Nat.ble y 23)
            (cond (Nat.ble y 22) 0x000000000001 0x000000000000)
            (0x000000000000)))))
    (cond (Nat.ble y 36)
      (cond (Nat.ble y 30)
        (cond (Nat.ble y 27)
          (cond (Nat.ble y 26)
            (cond (Nat.ble y 25) 0x000000400000 0x000000000000)
            (0xc00000200000))
          (cond (Nat.ble y 29)
            (cond (Nat.ble y 28) 0xc00000000000 0xe00000000000)
            (0xf00000000000)))
        (cond (Nat.ble y 33)
          (cond (Nat.ble y 32)
            (cond (Nat.ble y 31) 0xf00000020000 0xf80000020000)
            (0xfe0000000000))
          (cond (Nat.ble y 35)
            (cond (Nat.ble y 34) 0x7f0000004000 0x3f8000000000)
            (0x9fc000000000))))
      (cond (Nat.ble y 42)
        (cond (Nat.ble y 39)
          (cond (Nat.ble y 38)
            (cond (Nat.ble y 37) 0x7fe000000000 0x7ff000000000)
            (0x7cf800000000))
          (cond (Nat.ble y 41)
            (cond (Nat.ble y 40) 0x3f7c00000000 0x1fbe00000000)
            (0x0fdf00000000)))
        (cond (Nat.ble y 45)
          (cond (Nat.ble y 44)
            (cond (Nat.ble y 43) 0x07df80000040 0x03efc0000000)
            (0x01f7e0000000))
          (cond (Nat.ble y 47)
            (cond (Nat.ble y 46) 0x00fff0000008 0x007ff8000000)
            (0x003ffc003008)))))

private def fig3Mask3 (y : ℕ) : ℕ :=
  cond (Nat.ble y 24)
    (cond (Nat.ble y 12)
      (cond (Nat.ble y 6)
        (cond (Nat.ble y 3)
          (cond (Nat.ble y 2)
            (cond (Nat.ble y 1) 0x80604183040f 0x003060c18003)
            (0x081830600181))
          (cond (Nat.ble y 5)
            (cond (Nat.ble y 4) 0x040c183000c0 0x82060c180070)
            (0x4103060c0018)))
        (cond (Nat.ble y 9)
          (cond (Nat.ble y 8)
            (cond (Nat.ble y 7) 0x208183060c0c 0x2040c1830206)
            (0x282040c18003))
          (cond (Nat.ble y 11)
            (cond (Nat.ble y 10) 0x04102060c000 0x020810307000)
            (0x010400181820))))
      (cond (Nat.ble y 18)
        (cond (Nat.ble y 15)
          (cond (Nat.ble y 14)
            (cond (Nat.ble y 13) 0x8082000c0c10 0xc0410003060c)
            (0x606000018300))
          (cond (Nat.ble y 17)
            (cond (Nat.ble y 16) 0x10300000c180 0x0818200060c0)
            (0x060c00003060)))
        (cond (Nat.ble y 21)
          (cond (Nat.ble y 20)
            (cond (Nat.ble y 19) 0x830608001830 0xc08307060c18)
            (0x60008183060c))
          (cond (Nat.ble y 23)
            (cond (Nat.ble y 22) 0x3000c0c18306 0x18000060c183)
            (0x0c00003020c1)))))
    (cond (Nat.ble y 36)
      (cond (Nat.ble y 30)
        (cond (Nat.ble y 27)
          (cond (Nat.ble y 26)
            (cond (Nat.ble y 25) 0x060000182060 0x8300040c1030)
            (0x018002060818))
          (cond (Nat.ble y 29)
            (cond (Nat.ble y 28) 0x20c00183040c 0x107040c18206)
            (0x08180060c102)))
        (cond (Nat.ble y 33)
          (cond (Nat.ble y 32)
            (cond (Nat.ble y 31) 0x0c0c10306080 0x070604183050)
            (0x0183000c1808))
          (cond (Nat.ble y 35)
            (cond (Nat.ble y 34) 0x80c183040c00 0xc060c183060a)
            (0x603060410301))))
      (cond (Nat.ble y 42)
        (cond (Nat.ble y 39)
          (cond (Nat.ble y 38)
            (cond (Nat.ble y 37) 0x00183020c180 0x000c181040c0)
            (0x03060c083020))
          (cond (Nat.ble y 41)
            (cond (Nat.ble y 40) 0x408306041014 0x604183020800)
            (0x3020c1810500)))
        (cond (Nat.ble y 45)
          (cond (Nat.ble y 44)
            (cond (Nat.ble y 43) 0x182060c08180 0x0c1030604080)
            (0x060818302060))
          (cond (Nat.ble y 47)
            (cond (Nat.ble y 46) 0x83000c181000 0xc180060c0810)
            (0xe0c003070400)))))

private def fig3ColorMask : ℕ → ℕ → ℕ
  | 0 => fig3Mask0
  | 1 => fig3Mask1
  | 2 => fig3Mask2
  | _ => fig3Mask3

private def allPosUpTo (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => P (k + 1) && allPosUpTo P k

private lemma allPosUpTo_sound (P : ℕ → Bool) {n m : ℕ}
    (h : allPosUpTo P n = true) (hm1 : 1 ≤ m) (hm2 : m ≤ n) : P m = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allPosUpTo, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hm2 with rfl | hlt
    · exact h.1
    · exact ih h.2 (Nat.lt_succ_iff.mp hlt)

private def fastTestBit (m n : ℕ) : Bool :=
  decide ((m / 2 ^ n) % 2 = 1)

private lemma fastTestBit_eq_testBit (m n : ℕ) :
    fastTestBit m n = Nat.testBit m n := by
  have hz : (m >>> n).testBit 0 = m.testBit n := by
    rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [← hz, Nat.testBit_zero, Nat.shiftRight_eq_div_pow]
  rfl

private def stepRowX (y row x : ℕ) : Bool :=
  fastTestBit (fig3ColorMask ((row / 2 ^ (2 * (x - 1))) &&& 3) y) (x - 1)

private def stepRowY (y : ℕ) : Bool :=
  allPosUpTo (stepRowX y (fig3Rows.getD (y - 1) 0)) 48

private def checkAllRowMasks : Bool :=
  allPosUpTo stepRowY 48

private lemma checkAllRowMasks_eq_true : checkAllRowMasks = true := rfl

private lemma testBit_fig3ColorMask_of_row {x y c : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 48) (hy1 : 1 ≤ y) (hy2 : y ≤ 48)
    (hc : ((fig3Rows.getD (y - 1) 0) >>> (2 * (x - 1))) &&& 3 = c) :
    Nat.testBit (fig3ColorMask c y) (x - 1) = true := by
  have hy := allPosUpTo_sound stepRowY checkAllRowMasks_eq_true hy1 hy2
  have hx := allPosUpTo_sound (stepRowX y (fig3Rows.getD (y - 1) 0)) hy hx1 hx2
  dsimp only [stepRowX] at hx
  rw [fastTestBit_eq_testBit, ← Nat.shiftRight_eq_div_pow, hc] at hx
  exact hx

private def okHits (a1 a2 b2 hits : ℕ) : Bool :=
  hits == 0 || ((a1 * b2) % a2 == 0 && hits == 2 ^ ((a1 * b2) / a2 - 1))

private lemma not_okHits_of_testBit {a1 a2 b1 b2 hits : ℕ}
    (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hdet : a1 * b2 ≠ a2 * b1)
    (hbit : Nat.testBit hits (b1 - 1) = true)
    (hok : okHits a1 a2 b2 hits = true) : False := by
  simp only [okHits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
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

private def stepB2 (m : ℕ → ℕ) (a1 a2 b2 : ℕ) : Bool :=
  okHits a1 a2 b2 (m b2 &&& (m (a2 + b2) >>> a1))

private def stepA1 (m : ℕ → ℕ) (a2 a1 : ℕ) : Bool :=
  !(Nat.testBit (m a2) (a1 - 1)) || allPosUpTo (stepB2 m a1 a2) (48 - a2)

private def stepA2 (m : ℕ → ℕ) (a2 : ℕ) : Bool :=
  allPosUpTo (stepA1 m a2) 47

private def checkColor (c : ℕ) : Bool :=
  allPosUpTo (stepA2 (fig3ColorMask c)) 47

private lemma checkColor_zero : checkColor 0 = true := rfl
private lemma checkColor_one : checkColor 1 = true := rfl
private lemma checkColor_two : checkColor 2 = true := rfl
private lemma checkColor_three : checkColor 3 = true := rfl

private lemma checkColor_of_lt_four {c : ℕ} (hc : c < 4) : checkColor c = true := by
  match c, hc with
  | 0, _ => exact checkColor_zero
  | 1, _ => exact checkColor_one
  | 2, _ => exact checkColor_two
  | 3, _ => exact checkColor_three

/-- The `4`-coloring `fig3Coloring` on `[48]^2` admits no monochromatic `2`-nondegenerate Schur
triple. -/
theorem not_hasMonoNondegenSchur_fig3Coloring :
    ¬ HasMonoNondegenSchur 2 3 fig3Coloring := by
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
  have ha1 : 1 ≤ a1 ∧ a1 ≤ 47 := by dsimp [a1]; omega
  have ha2 : 1 ≤ a2 ∧ a2 ≤ 47 := by dsimp [a2]; omega
  have hb1 : 1 ≤ b1 ∧ b1 ≤ 48 := by dsimp [b1]; omega
  have hb2 : 1 ≤ b2 ∧ b2 ≤ 48 - a2 := by dsimp [b2, a2]; omega
  have hs1_eq : s1 = a1 + b1 := by dsimp [s1, a1, b1]; omega
  have hs2_eq : s2 = a2 + b2 := by dsimp [s2, a2, b2]; omega
  have hs1 : 1 ≤ s1 ∧ s1 ≤ 48 := by dsimp [s1]; omega
  have hs2 : 1 ≤ s2 ∧ s2 ≤ 48 := by dsimp [s2]; omega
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
  let m := fig3ColorMask col.val
  have hca : Nat.testBit (m a2) (a1 - 1) = true :=
    testBit_fig3ColorMask_of_row ha1.1 (by omega) ha2.1 (by omega)
      (by simpa only [fig3Coloring_apply] using congrArg Fin.val (hcol 0))
  have hcb : Nat.testBit (m b2) (b1 - 1) = true :=
    testBit_fig3ColorMask_of_row hb1.1 hb1.2 hb2.1 (by omega)
      (by simpa only [fig3Coloring_apply] using congrArg Fin.val (hcol 1))
  have hcs : Nat.testBit (m (a2 + b2)) (a1 + b1 - 1) = true := by
    rw [← hs1_eq, ← hs2_eq]
    exact testBit_fig3ColorMask_of_row hs1.1 hs1.2 hs2.1 hs2.2
      (by simpa only [fig3Coloring_apply] using congrArg Fin.val (hcol 2))
  have ha2_step := allPosUpTo_sound (stepA2 m) (checkColor_of_lt_four col.isLt) ha2.1 ha2.2
  have ha1_step := allPosUpTo_sound (stepA1 m a2) ha2_step ha1.1 ha1.2
  dsimp only [stepA1] at ha1_step
  rw [hca] at ha1_step
  simp only [Bool.not_true, Bool.false_or] at ha1_step
  have hok := allPosUpTo_sound (stepB2 m a1 a2) ha1_step hb2.1 hb2.2
  dsimp only [stepB2] at hok
  have hbit_hits : Nat.testBit (m b2 &&& (m (a2 + b2) >>> a1)) (b1 - 1) = true := by
    rw [Nat.testBit_and, hcb, Bool.true_and, Nat.testBit_shiftRight]
    have hidx : a1 + (b1 - 1) = a1 + b1 - 1 := by omega
    rw [hidx]
    exact hcs
  exact not_okHits_of_testBit ha1.1 hb1.1 hb2.1 hdet_nat hbit_hits hok

/-- The planar box `[48]^2` does not force a monochromatic `2`-nondegenerate Schur triple under
`4`-colorings. -/
theorem not_isLatticeSchurRamsey_two_two_four_three_fortyEight :
    ¬ IsLatticeSchurRamsey 2 2 4 3 48 := by
  rw [isLatticeSchurRamsey_iff]
  rintro ⟨_, h⟩
  exact not_hasMonoNondegenSchur_fig3Coloring (h fig3Coloring)

/-- **Four-color planar modified Schur lower bound**: `49 ≤ S^*_2(4, 3)`. -/
theorem fortyNine_le_maxModifiedSchurNumber_two_four_three :
    49 ≤ maxModifiedSchurNumber 2 4 3 :=
  Nat.succ_le_of_lt
    ((lt_maxModifiedSchurNumber_iff (by decide) (by decide)).mpr
      not_isLatticeSchurRamsey_two_two_four_three_fortyEight)

end FourColors

end Papers.arxiv_2112_03127
