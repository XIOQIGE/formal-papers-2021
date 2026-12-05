module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08943.UpperBounds

import Papers.arxiv_2110_08943.TransferAutomaton

/-!
# Exact `2`-Limited Broadcast Domination on Six-Row Tori and Cylinders

Exact $2$-limited broadcast domination numbers on the six-row torus $C_6 \mathbin{\square} C_n$
($n \ge 6$), together with the induced exact values and two-value bounds on the six-row cylinder
$P_m \mathbin{\square} C_6$ ($m \ge 3$) from `arXiv:2110.08943`
(`arXiv:2110.08943`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2110_08943`.

The six-row torus lower bound is established for all $n \ge 1$ via a `20`-subtrie binary
decision-trie potential and modulo-`4` slack-congruence certificate verified by
`TransferAutomaton.lean` and combined with the constructive upper bounds from `UpperBounds.lean`.

## Main declarations

- **$C_6 \mathbin{\square} C_n$ and $P_m \mathbin{\square} C_6$**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_bounds`,
`Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_of_mod_ne_zero`,
`Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_of_mod_eq_zero`.
- **Concrete evaluations**:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_six_boxProd_nineteen`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_six_boxProd_twenty`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943`,
``):
- ``, ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_six_boxProd_nineteen`,
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_cycleGraph_six_boxProd_twenty`.
- ``:
  `Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_bounds`,
`Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_of_mod_ne_zero`,
`Papers.arxiv_2110_08943.limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_of_mod_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 0. Shared Certificate Constructors and Six-Row Masks -/

private def lf (p1 p2 u2 u1 : Mask6) (phi lvl th : Nat) : StateTrie :=
  .leaf ⟨⟨p1, p2, u2, u1⟩, phi, lvl, th⟩

private def br (bit : Nat) (l r : StateTrie) : StateTrie := .branch bit l r

private def cycleAdjBool (m i j : Nat) : Bool :=
  Nat.blt i m && Nat.blt j m && (((i + 1) % m == j) || ((j + 1) % m == i))

private def m00 : Mask6 := ⟨false, false, false, false, false, false⟩
private def m01 : Mask6 := ⟨true, false, false, false, false, false⟩
private def m02 : Mask6 := ⟨false, true, false, false, false, false⟩
private def m03 : Mask6 := ⟨true, true, false, false, false, false⟩
private def m04 : Mask6 := ⟨false, false, true, false, false, false⟩
private def m05 : Mask6 := ⟨true, false, true, false, false, false⟩
private def m06 : Mask6 := ⟨false, true, true, false, false, false⟩
private def m07 : Mask6 := ⟨true, true, true, false, false, false⟩
private def m08 : Mask6 := ⟨false, false, false, true, false, false⟩
private def m09 : Mask6 := ⟨true, false, false, true, false, false⟩
private def m10 : Mask6 := ⟨false, true, false, true, false, false⟩
private def m11 : Mask6 := ⟨true, true, false, true, false, false⟩
private def m12 : Mask6 := ⟨false, false, true, true, false, false⟩
private def m13 : Mask6 := ⟨true, false, true, true, false, false⟩
private def m14 : Mask6 := ⟨false, true, true, true, false, false⟩
private def m15 : Mask6 := ⟨true, true, true, true, false, false⟩
private def m16 : Mask6 := ⟨false, false, false, false, true, false⟩
private def m17 : Mask6 := ⟨true, false, false, false, true, false⟩
private def m18 : Mask6 := ⟨false, true, false, false, true, false⟩
private def m19 : Mask6 := ⟨true, true, false, false, true, false⟩
private def m20 : Mask6 := ⟨false, false, true, false, true, false⟩
private def m21 : Mask6 := ⟨true, false, true, false, true, false⟩
private def m22 : Mask6 := ⟨false, true, true, false, true, false⟩
private def m23 : Mask6 := ⟨true, true, true, false, true, false⟩
private def m24 : Mask6 := ⟨false, false, false, true, true, false⟩
private def m25 : Mask6 := ⟨true, false, false, true, true, false⟩
private def m26 : Mask6 := ⟨false, true, false, true, true, false⟩
private def m27 : Mask6 := ⟨true, true, false, true, true, false⟩
private def m28 : Mask6 := ⟨false, false, true, true, true, false⟩
private def m29 : Mask6 := ⟨true, false, true, true, true, false⟩
private def m30 : Mask6 := ⟨false, true, true, true, true, false⟩
private def m31 : Mask6 := ⟨true, true, true, true, true, false⟩
private def m32 : Mask6 := ⟨false, false, false, false, false, true⟩
private def m33 : Mask6 := ⟨true, false, false, false, false, true⟩
private def m34 : Mask6 := ⟨false, true, false, false, false, true⟩
private def m35 : Mask6 := ⟨true, true, false, false, false, true⟩
private def m36 : Mask6 := ⟨false, false, true, false, false, true⟩
private def m37 : Mask6 := ⟨true, false, true, false, false, true⟩
private def m38 : Mask6 := ⟨false, true, true, false, false, true⟩
private def m39 : Mask6 := ⟨true, true, true, false, false, true⟩
private def m40 : Mask6 := ⟨false, false, false, true, false, true⟩
private def m41 : Mask6 := ⟨true, false, false, true, false, true⟩
private def m42 : Mask6 := ⟨false, true, false, true, false, true⟩
private def m43 : Mask6 := ⟨true, true, false, true, false, true⟩
private def m44 : Mask6 := ⟨false, false, true, true, false, true⟩
private def m45 : Mask6 := ⟨true, false, true, true, false, true⟩
private def m46 : Mask6 := ⟨false, true, true, true, false, true⟩
private def m47 : Mask6 := ⟨true, true, true, true, false, true⟩
private def m48 : Mask6 := ⟨false, false, false, false, true, true⟩
private def m49 : Mask6 := ⟨true, false, false, false, true, true⟩
private def m50 : Mask6 := ⟨false, true, false, false, true, true⟩
private def m51 : Mask6 := ⟨true, true, false, false, true, true⟩
private def m52 : Mask6 := ⟨false, false, true, false, true, true⟩
private def m53 : Mask6 := ⟨true, false, true, false, true, true⟩
private def m54 : Mask6 := ⟨false, true, true, false, true, true⟩
private def m55 : Mask6 := ⟨true, true, true, false, true, true⟩
private def m56 : Mask6 := ⟨false, false, false, true, true, true⟩
private def m57 : Mask6 := ⟨true, false, false, true, true, true⟩
private def m58 : Mask6 := ⟨false, true, false, true, true, true⟩
private def m59 : Mask6 := ⟨true, true, false, true, true, true⟩
private def m60 : Mask6 := ⟨false, false, true, true, true, true⟩
private def m61 : Mask6 := ⟨true, false, true, true, true, true⟩
private def m62 : Mask6 := ⟨false, true, true, true, true, true⟩
private def m63 : Mask6 := ⟨true, true, true, true, true, true⟩

/-! ### 1. Exact Values and Bounds for Six-Row Tori and Cylinders -/

private def c6Perms : List Perm6 :=
  [⟨0, 5, 4, 3, 2, 1⟩, ⟨2, 1, 0, 5, 4, 3⟩, ⟨2, 3, 4, 5, 0, 1⟩, ⟨4, 3, 2, 1, 0, 5⟩,
   ⟨4, 5, 0, 1, 2, 3⟩]

private def c6Moves : List ColMove :=
  [⟨m00, m00, m00, 0⟩, ⟨m49, m32, m00, 1⟩, ⟨m59, m49, m32, 2⟩, ⟨m56, m16, m00, 1⟩,
   ⟨m61, m56, m16, 2⟩, ⟨m63, m57, m48, 4⟩, ⟨m28, m08, m00, 1⟩, ⟨m63, m57, m32, 3⟩,
   ⟨m62, m28, m08, 2⟩, ⟨m63, m60, m08, 3⟩, ⟨m63, m61, m40, 4⟩, ⟨m63, m60, m24, 4⟩,
   ⟨m63, m61, m56, 6⟩, ⟨m14, m04, m00, 1⟩, ⟨m63, m36, m00, 2⟩, ⟨m63, m53, m32, 3⟩,
   ⟨m63, m60, m16, 3⟩, ⟨m63, m61, m48, 5⟩, ⟨m31, m14, m04, 2⟩, ⟨m63, m46, m04, 3⟩,
   ⟨m63, m63, m36, 4⟩, ⟨m63, m30, m04, 3⟩, ⟨m63, m62, m20, 4⟩, ⟨m63, m63, m52, 6⟩,
   ⟨m63, m30, m12, 4⟩, ⟨m63, m62, m12, 5⟩, ⟨m63, m63, m44, 6⟩, ⟨m63, m62, m28, 6⟩,
   ⟨m63, m63, m60, 8⟩, ⟨m07, m02, m00, 1⟩, ⟨m63, m51, m32, 3⟩, ⟨m63, m18, m00, 2⟩,
   ⟨m63, m58, m16, 3⟩, ⟨m63, m59, m48, 5⟩, ⟨m63, m30, m08, 3⟩, ⟨m63, m63, m40, 5⟩,
   ⟨m63, m62, m24, 5⟩, ⟨m63, m63, m56, 7⟩, ⟨m47, m07, m02, 2⟩, ⟨m63, m39, m02, 3⟩,
   ⟨m63, m55, m34, 4⟩, ⟨m63, m23, m02, 3⟩, ⟨m63, m63, m18, 4⟩, ⟨m63, m63, m50, 6⟩,
   ⟨m63, m15, m02, 3⟩, ⟨m63, m63, m34, 5⟩, ⟨m63, m31, m10, 4⟩, ⟨m63, m63, m10, 5⟩,
   ⟨m63, m63, m42, 6⟩, ⟨m63, m63, m26, 6⟩, ⟨m63, m63, m58, 8⟩, ⟨m63, m15, m06, 4⟩,
   ⟨m63, m47, m06, 5⟩, ⟨m63, m63, m38, 6⟩, ⟨m63, m31, m06, 5⟩, ⟨m63, m63, m22, 6⟩,
   ⟨m63, m63, m54, 8⟩, ⟨m63, m31, m14, 6⟩, ⟨m63, m63, m14, 7⟩, ⟨m63, m63, m46, 8⟩,
   ⟨m63, m63, m30, 8⟩, ⟨m63, m63, m62, 10⟩, ⟨m35, m01, m00, 1⟩, ⟨m63, m57, m16, 3⟩,
   ⟨m63, m09, m00, 2⟩, ⟨m63, m29, m08, 3⟩, ⟨m63, m61, m24, 5⟩, ⟨m63, m15, m04, 3⟩,
   ⟨m63, m63, m20, 5⟩, ⟨m63, m31, m12, 5⟩, ⟨m63, m63, m28, 7⟩, ⟨m55, m35, m01, 2⟩,
   ⟨m63, m51, m33, 4⟩, ⟨m63, m51, m01, 3⟩, ⟨m63, m59, m17, 4⟩, ⟨m63, m59, m49, 6⟩,
   ⟨m63, m43, m01, 3⟩, ⟨m63, m59, m33, 5⟩, ⟨m63, m63, m09, 4⟩, ⟨m63, m63, m41, 6⟩,
   ⟨m63, m63, m25, 6⟩, ⟨m63, m63, m57, 8⟩, ⟨m63, m39, m01, 3⟩, ⟨m63, m55, m33, 5⟩,
   ⟨m63, m63, m17, 5⟩, ⟨m63, m63, m49, 7⟩, ⟨m63, m47, m05, 4⟩, ⟨m63, m63, m37, 6⟩,
   ⟨m63, m63, m05, 5⟩, ⟨m63, m63, m21, 6⟩, ⟨m63, m63, m53, 8⟩, ⟨m63, m63, m13, 6⟩,
   ⟨m63, m63, m45, 8⟩, ⟨m63, m63, m29, 8⟩, ⟨m63, m63, m61, 10⟩, ⟨m63, m39, m03, 4⟩,
   ⟨m63, m55, m35, 6⟩, ⟨m63, m55, m03, 5⟩, ⟨m63, m63, m19, 6⟩, ⟨m63, m63, m51, 8⟩,
   ⟨m63, m47, m03, 5⟩, ⟨m63, m63, m35, 7⟩, ⟨m63, m63, m11, 6⟩, ⟨m63, m63, m43, 8⟩,
   ⟨m63, m63, m27, 8⟩, ⟨m63, m63, m59, 10⟩, ⟨m63, m47, m07, 6⟩, ⟨m63, m63, m39, 8⟩,
   ⟨m63, m63, m07, 7⟩, ⟨m63, m63, m23, 8⟩, ⟨m63, m63, m55, 10⟩, ⟨m63, m63, m15, 8⟩,
   ⟨m63, m63, m47, 10⟩, ⟨m63, m63, m31, 10⟩, ⟨m63, m63, m63, 12⟩]

private lemma c6_adj_ok : checkAdjMatch (cycleGraph 6) (cycleAdjBool 6) = true := by decide
private lemma c6_p0 : checkParetoCoversAllCols 6 (cycleAdjBool 6) c6Moves 0 = true := by decide
private lemma c6_p1 : checkParetoCoversAllCols 6 (cycleAdjBool 6) c6Moves 1 = true := by decide
private lemma c6_p2 : checkParetoCoversAllCols 6 (cycleAdjBool 6) c6Moves 2 = true := by decide
private def maskEq (x y : Mask6) : Bool :=
  Bool.beq x.b0 y.b0 && Bool.beq x.b1 y.b1 && Bool.beq x.b2 y.b2 &&
    Bool.beq x.b3 y.b3 && Bool.beq x.b4 y.b4 && Bool.beq x.b5 y.b5

private lemma maskEq_eq_beq (x y : Mask6) : maskEq x y = (x == y) := by
  have hb : ∀ a b : Bool, (a.beq b = true) ↔ a = b := by decide
  refine Bool.eq_iff_iff.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [maskEq, Bool.and_eq_true, hb] at h
    exact beq_iff_eq.mpr (Mask6.ext h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2)
  · obtain rfl := beq_iff_eq.mp h
    have hrefl : ∀ a : Bool, a.beq a = true := by decide
    simp [maskEq, hrefl]

private def permEq (g h : Perm6) : Bool :=
  Nat.beq g.p0 h.p0 && Nat.beq g.p1 h.p1 && Nat.beq g.p2 h.p2 &&
    Nat.beq g.p3 h.p3 && Nat.beq g.p4 h.p4 && Nat.beq g.p5 h.p5

private lemma permEq_eq_beq (g h : Perm6) : permEq g h = (g == h) := by
  refine Bool.eq_iff_iff.mpr ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · simp only [permEq, Bool.and_eq_true, Nat.beq_eq] at h1
    exact beq_iff_eq.mpr (Perm6.ext h1.1.1.1.1.1 h1.1.1.1.1.2 h1.1.1.1.2 h1.1.1.2 h1.1.2 h1.2)
  · obtain rfl := beq_iff_eq.mp h1
    simp [permEq]

private def colMoveEq (x y : ColMove) : Bool :=
  maskEq x.c0 y.c0 && maskEq x.c1 y.c1 && maskEq x.c2 y.c2 && Nat.beq x.cost y.cost

private lemma colMoveEq_eq_beq (x y : ColMove) : colMoveEq x y = (x == y) := by
  refine Bool.eq_iff_iff.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [colMoveEq, Bool.and_eq_true, maskEq_eq_beq, beq_iff_eq, Nat.beq_eq] at h
    exact beq_iff_eq.mpr (ColMove.ext h.1.1.1 h.1.1.2 h.1.2 h.2)
  · obtain rfl := beq_iff_eq.mp h
    simp [colMoveEq, maskEq_eq_beq]

private def fastCheckGroupAndMoves (m : Nat) (perms : List Perm6) (mvs : List ColMove) : Bool :=
  let gAll := Perm6.id :: perms
  perms.all (Perm6.checkValid m) &&
    gAll.all (fun g ↦ gAll.all fun h ↦ gAll.any (permEq · (g.comp h))) &&
    perms.all (fun g ↦ gAll.any fun h ↦
      permEq (g.comp h) Perm6.id && permEq (h.comp g) Perm6.id) &&
    perms.all (fun g ↦ mvs.all fun mv ↦ mvs.any (colMoveEq · (mv.perm g)))

private lemma fastCheckGroupAndMoves_eq (m : Nat) (perms : List Perm6) (mvs : List ColMove) :
    fastCheckGroupAndMoves m perms mvs = checkGroupAndMoves m perms mvs := by
  change fastCheckGroupAndMoves m perms mvs =
    (let gAll := Perm6.id :: perms
     perms.all (Perm6.checkValid m) &&
       gAll.all (fun g ↦ gAll.all fun h ↦ gAll.any (· == g.comp h)) &&
       perms.all (fun g ↦ gAll.any fun h ↦
         (g.comp h == Perm6.id) && (h.comp g == Perm6.id)) &&
       perms.all (fun g ↦ mvs.all fun mv ↦ mvs.any (· == mv.perm g)))
  simp only [fastCheckGroupAndMoves, permEq_eq_beq, colMoveEq_eq_beq]

private lemma c6_grp_fast : fastCheckGroupAndMoves 6 c6Perms c6Moves = true := by decide
private lemma c6_grp_ok : checkGroupAndMoves 6 c6Perms c6Moves = true := by
  rw [← fastCheckGroupAndMoves_eq]; exact c6_grp_fast

private def c6Sub0 : StateTrie :=
  br 3
    (br 2
      (br 5
        (br 22 (lf m00 m00 m00 m00 2 91 0) (lf m00 m00 m00 m16 2 179 0))
        (br 19
          (br 21 (lf m32 m00 m00 m00 3 97 0) (lf m32 m00 m00 m08 3 115 0))
          (lf m32 m00 m00 m10 3 31 0)))
      (br 13
        (br 15 (lf m36 m00 m00 m00 3 43 0) (lf m36 m00 m08 m00 3 140 0))
        (lf m36 m00 m10 m00 3 54 0)))
    (br 2
      (br 19
        (br 1 (lf m40 m00 m00 m00 3 122 0) (lf m42 m00 m00 m00 3 167 0))
        (br 14 (lf m40 m00 m00 m02 3 70 0) (lf m40 m00 m04 m02 3 82 0)))
      (br 12 (lf m44 m00 m00 m00 3 150 0) (lf m44 m00 m01 m00 4 84 0)))

private def c6Sub1 : StateTrie :=
  br 19
    (br 5
      (br 18
        (br 21 (lf m00 m00 m00 m20 2 171 0) (lf m00 m00 m00 m28 2 127 0))
        (lf m00 m00 m00 m21 2 166 0))
      (br 15
        (br 21 (lf m32 m00 m00 m04 3 69 0) (lf m32 m00 m00 m12 3 39 0))
        (lf m32 m00 m08 m12 3 30 0)))
    (br 14
      (br 13
        (br 15 (lf m32 m00 m00 m14 2 80 1) (lf m32 m00 m08 m14 2 188 0))
        (lf m32 m00 m10 m14 2 183 0))
      (br 13
        (br 15 (lf m32 m00 m04 m14 2 81 0) (lf m32 m00 m12 m14 2 137 0))
        (lf m32 m00 m14 m14 2 48 0)))

private def c6Sub2 : StateTrie :=
  br 20
    (br 22
      (br 19
        (br 21 (lf m00 m00 m00 m32 2 193 0) (lf m00 m00 m00 m40 2 189 0))
        (lf m00 m00 m00 m42 2 184 0))
      (br 19
        (br 21 (lf m00 m00 m00 m48 2 161 0) (lf m00 m00 m00 m56 2 155 0))
        (lf m00 m00 m00 m58 2 133 0)))
    (br 21
      (br 19
        (br 22 (lf m00 m00 m00 m36 2 175 0) (lf m00 m00 m00 m52 2 149 0))
        (lf m00 m00 m00 m54 2 28 0))
      (br 19
        (br 22 (lf m00 m00 m00 m44 2 141 0) (lf m00 m00 m00 m60 2 111 0))
        (lf m00 m00 m00 m62 2 102 0)))

private def c6Sub3 : StateTrie :=
  br 19
    (br 21
      (br 17
        (lf m00 m00 m00 m53 2 121 0)
        (br 20 (lf m00 m00 m32 m49 2 198 0) (lf m00 m00 m32 m53 2 67 0)))
      (br 15
        (br 17
          (lf m00 m00 m00 m61 2 96 0)
          (br 20 (lf m00 m00 m32 m57 2 201 0) (lf m00 m00 m32 m61 2 114 0)))
        (lf m00 m00 m40 m61 2 29 0)))
    (br 15
      (br 14
        (br 17
          (lf m00 m00 m00 m63 1 46 0)
          (br 20 (lf m00 m00 m32 m59 2 77 0) (lf m00 m00 m32 m63 1 192 0)))
        (lf m00 m00 m36 m63 1 174 0))
      (br 13
        (br 14 (lf m00 m00 m40 m63 1 187 0) (lf m00 m00 m44 m63 1 136 0))
        (lf m00 m00 m42 m63 1 182 0)))

private def c6Sub4 : StateTrie :=
  br 17
    (br 19
      (br 18
        (br 20 (lf m00 m00 m16 m56 2 208 0) (lf m00 m00 m16 m60 2 205 0))
        (lf m00 m00 m16 m61 2 68 0))
      (br 18
        (br 20 (lf m00 m00 m16 m58 2 76 0) (lf m00 m00 m16 m62 2 112 0))
        (lf m00 m00 m16 m63 1 178 0)))
    (br 15
      (br 19
        (br 20 (lf m00 m00 m48 m57 2 71 0) (lf m00 m00 m48 m61 2 36 0))
        (br 20 (lf m00 m00 m48 m59 2 32 0) (lf m00 m00 m48 m63 1 158 0)))
      (br 13
        (br 19 (lf m00 m00 m56 m61 1 47 0) (lf m00 m00 m56 m63 1 152 0))
        (lf m00 m00 m58 m63 1 130 0)))

private def c6Sub5 : StateTrie :=
  br 15
    (br 17
      (br 12
        (br 18 (lf m00 m00 m20 m62 2 40 0) (lf m00 m00 m20 m63 1 169 0))
        (lf m00 m00 m21 m63 1 164 0))
      (br 12
        (br 13 (lf m00 m00 m52 m63 1 144 0) (lf m00 m00 m54 m63 1 12 0))
        (lf m00 m00 m53 m63 1 118 0)))
    (br 12
      (br 17
        (br 18 (lf m00 m00 m28 m62 1 55 0) (lf m00 m00 m28 m63 1 124 0))
        (br 13 (lf m00 m00 m60 m63 1 108 0) (lf m00 m00 m62 m63 1 98 0)))
      (br 13 (lf m00 m00 m61 m63 1 92 0) (lf m00 m00 m63 m63 0 0 0)))

private def c6Sub6 : StateTrie :=
  br 20
    (br 2
      (br 12
        (br 19 (lf m32 m00 m16 m08 3 73 0) (lf m32 m00 m16 m10 3 34 0))
        (lf m32 m00 m17 m10 2 62 0))
      (br 12
        (br 13 (lf m36 m00 m16 m00 3 148 0) (lf m36 m00 m18 m00 3 20 0))
        (lf m36 m00 m17 m00 3 63 0)))
    (br 14
      (br 12
        (br 13
          (br 19 (lf m32 m00 m16 m12 3 37 0) (lf m32 m00 m16 m14 2 159 0))
          (lf m32 m00 m18 m14 2 138 0))
        (lf m32 m00 m17 m14 2 126 0))
      (br 12
        (br 13 (lf m32 m00 m20 m14 2 145 0) (lf m32 m00 m22 m14 2 13 0))
        (lf m32 m00 m21 m14 2 119 0)))

private def c6Sub7 : StateTrie :=
  br 12
    (br 13
      (br 19
        (br 2 (lf m32 m00 m24 m12 2 50 0) (lf m36 m00 m24 m00 3 59 0))
        (br 14 (lf m32 m00 m24 m14 2 153 0) (lf m32 m00 m28 m14 2 56 0)))
      (br 2
        (br 14 (lf m32 m00 m26 m14 2 131 0) (lf m32 m00 m30 m14 2 99 0))
        (lf m36 m00 m26 m00 3 101 0)))
    (br 13
      (br 2
        (br 14 (lf m32 m00 m25 m14 2 110 0) (lf m32 m00 m29 m14 2 93 0))
        (lf m36 m00 m25 m00 3 95 0))
      (br 2
        (br 14 (lf m32 m00 m27 m14 2 17 0) (lf m32 m00 m31 m14 1 1 0))
        (lf m36 m00 m27 m00 2 8 0)))

private def c6Sub8 : StateTrie :=
  br 5
    (br 14
      (br 19
        (br 20 (lf m16 m00 m00 m00 3 103 0) (lf m16 m00 m00 m04 3 113 0))
        (br 20 (lf m16 m00 m00 m02 3 78 0) (lf m16 m00 m00 m06 3 35 0)))
      (br 15 (lf m16 m00 m04 m06 3 41 0) (lf m16 m00 m12 m06 2 58 0)))
    (br 19
      (br 20 (lf m48 m00 m00 m00 3 116 0) (lf m48 m00 m00 m04 3 206 0))
      (br 13
        (br 14
          (br 20 (lf m48 m00 m00 m02 3 202 0) (lf m48 m00 m00 m06 3 74 0))
          (lf m48 m00 m04 m06 3 83 0))
        (lf m48 m00 m02 m06 3 87 0)))

private def c6Sub9 : StateTrie :=
  br 14
    (br 10
      (br 1
        (br 19 (lf m56 m00 m00 m00 3 128 0) (lf m56 m00 m00 m02 3 199 0))
        (lf m58 m00 m00 m00 3 172 0))
      (br 19
        (br 1 (lf m56 m16 m00 m00 3 80 2) (lf m58 m16 m00 m00 4 64 0))
        (br 13 (lf m56 m16 m00 m02 3 90 0) (lf m56 m16 m02 m02 3 75 0))))
    (br 12
      (br 1
        (br 13 (lf m56 m16 m04 m02 3 61 0) (lf m56 m16 m06 m02 3 16 0))
        (lf m58 m16 m04 m00 4 23 0))
      (br 1
        (br 13 (lf m56 m16 m05 m02 3 26 0) (lf m56 m16 m07 m02 2 4 0))
        (lf m58 m16 m05 m00 3 11 0)))

private def c6Sub10 : StateTrie :=
  br 19
    (br 15
      (br 17
        (lf m16 m00 m00 m05 3 42 0)
        (br 20 (lf m16 m00 m32 m01 3 72 0) (lf m16 m00 m32 m05 3 38 0)))
      (lf m16 m00 m40 m05 2 53 0))
    (br 13
      (br 15
        (br 17
          (lf m16 m00 m00 m07 2 80 3)
          (br 20 (lf m16 m00 m32 m03 3 33 0) (lf m16 m00 m32 m07 2 160 0)))
        (lf m16 m00 m40 m07 2 154 0))
      (br 15
        (br 17 (lf m16 m00 m02 m07 2 86 0) (lf m16 m00 m34 m07 2 139 0))
        (lf m16 m00 m42 m07 2 132 0)))

private def c6Sub11 : StateTrie :=
  br 13
    (br 12
      (br 15
        (br 17 (lf m16 m00 m04 m07 2 170 0) (lf m16 m00 m36 m07 2 146 0))
        (br 17 (lf m16 m00 m12 m07 2 125 0) (lf m16 m00 m44 m07 2 109 0)))
      (br 15
        (br 17 (lf m16 m00 m05 m07 2 165 0) (lf m16 m00 m37 m07 2 120 0))
        (lf m16 m00 m45 m07 2 25 0)))
    (br 12
      (br 15
        (br 17 (lf m16 m00 m06 m07 2 147 0) (lf m16 m00 m38 m07 2 15 0))
        (br 17 (lf m16 m00 m14 m07 2 49 0) (lf m16 m00 m46 m07 2 100 0)))
      (br 15
        (br 17 (lf m16 m00 m07 m07 2 57 0) (lf m16 m00 m39 m07 2 94 0))
        (lf m16 m00 m47 m07 1 3 0)))

private def c6Sub12 : StateTrie :=
  br 5
    (br 3
      (br 17
        (br 18 (lf m20 m00 m00 m00 3 134 0) (lf m20 m00 m00 m01 3 79 0))
        (lf m20 m00 m32 m01 3 88 0))
      (br 18 (lf m28 m00 m00 m00 3 156 0) (lf m28 m00 m00 m01 3 209 0)))
    (br 1
      (br 3
        (br 13 (lf m52 m00 m00 m00 3 142 0) (lf m52 m00 m02 m00 4 89 0))
        (lf m60 m00 m00 m00 3 162 0))
      (br 3 (lf m54 m00 m00 m00 3 176 0) (lf m62 m00 m00 m00 3 180 0)))

private def c6Sub13 : StateTrie :=
  br 1
    (br 12
      (br 13 (lf m60 m16 m00 m00 4 60 0) (lf m60 m16 m02 m00 4 22 0))
      (br 13 (lf m60 m16 m01 m00 4 27 0) (lf m60 m16 m03 m00 3 10 0)))
    (br 8
      (lf m62 m16 m00 m00 4 211 0)
      (br 12 (lf m62 m20 m00 m00 4 204 0) (lf m62 m20 m01 m00 4 45 0)))

private def c6Sub14 : StateTrie :=
  br 5
    (br 17
      (br 18 (lf m28 m08 m00 m00 3 80 0) (lf m28 m08 m00 m01 3 85 0))
      (br 13 (lf m28 m08 m32 m01 3 52 0) (lf m28 m08 m34 m01 3 18 0)))
    (br 1
      (br 10
        (br 13 (lf m60 m08 m00 m00 4 51 0) (lf m60 m08 m02 m00 4 19 0))
        (br 13 (lf m60 m24 m00 m00 4 196 0) (lf m60 m24 m02 m00 4 219 0)))
      (br 8
        (br 10 (lf m62 m08 m00 m00 4 212 0) (lf m62 m24 m00 m00 4 207 0))
        (lf m62 m28 m00 m00 4 210 0)))

private def c6Sub15 : StateTrie :=
  br 10
    (br 5
      (br 13
        (br 17 (lf m28 m08 m01 m01 3 65 0) (lf m28 m08 m33 m01 3 14 0))
        (lf m28 m08 m35 m01 2 2 0))
      (br 13 (lf m60 m08 m01 m00 4 24 0) (lf m60 m08 m03 m00 3 6 0)))
    (br 1
      (br 13 (lf m60 m24 m01 m00 4 220 0) (lf m60 m24 m03 m00 4 5 0))
      (br 8 (lf m62 m24 m01 m00 4 217 0) (lf m62 m28 m01 m00 4 218 0)))

private def c6Sub16 : StateTrie :=
  br 3
    (br 11
      (br 5 (lf m21 m00 m00 m00 3 185 0) (lf m53 m00 m00 m00 3 190 0))
      (br 13
        (br 15 (lf m53 m32 m00 m00 4 66 0) (lf m53 m32 m08 m00 4 21 0))
        (lf m53 m32 m10 m00 3 9 0)))
    (br 9
      (br 11 (lf m61 m00 m00 m00 3 194 0) (lf m61 m32 m00 m00 4 213 0))
      (br 13 (lf m61 m40 m00 m00 4 197 0) (lf m61 m40 m02 m00 4 7 0)))

private def c6Sub17 : StateTrie :=
  br 9
    (br 8
      (br 11 (lf m63 m00 m00 m00 3 104 0) (lf m63 m32 m00 m00 4 106 0))
      (lf m63 m36 m00 m00 4 44 0))
    (br 7
      (br 8 (lf m63 m40 m00 m00 4 123 0) (lf m63 m44 m00 m00 4 151 0))
      (lf m63 m42 m00 m00 4 168 0))

private def c6Sub18 : StateTrie :=
  br 1
    (br 9
      (br 11
        (lf m61 m16 m00 m00 4 214 0)
        (br 13 (lf m61 m48 m00 m00 4 203 0) (lf m61 m48 m02 m00 4 216 0)))
      (br 13 (lf m61 m56 m00 m00 4 200 0) (lf m61 m56 m02 m00 4 215 0)))
    (br 9
      (br 11 (lf m63 m16 m00 m00 4 107 0) (lf m63 m48 m00 m00 4 117 0))
      (br 7 (lf m63 m56 m00 m00 4 129 0) (lf m63 m58 m00 m00 4 173 0)))

private def c6Sub19 : StateTrie :=
  br 9
    (br 6
      (br 7
        (br 11 (lf m63 m20 m00 m00 4 135 0) (lf m63 m52 m00 m00 4 143 0))
        (lf m63 m54 m00 m00 4 177 0))
      (br 11 (lf m63 m21 m00 m00 4 186 0) (lf m63 m53 m00 m00 4 191 0)))
    (br 6
      (br 7
        (br 11 (lf m63 m28 m00 m00 4 157 0) (lf m63 m60 m00 m00 4 163 0))
        (lf m63 m62 m00 m00 4 181 0))
      (br 7 (lf m63 m61 m00 m00 4 195 0) (lf m63 m63 m00 m00 4 105 0)))

private def c6Trie : StateTrie :=
  .branch 4
    (.branch 16
      (.branch 23 (.branch 20 c6Sub0 c6Sub1) (.branch 18 c6Sub2 c6Sub3))
      (.branch 5 (.branch 14 c6Sub4 c6Sub5) (.branch 15 c6Sub6 c6Sub7)))
    (.branch 2
      (.branch 18 (.branch 3 c6Sub8 c6Sub9) (.branch 14 c6Sub10 c6Sub11))
      (.branch 0
        (.branch 9 (.branch 10 c6Sub12 c6Sub13) (.branch 12 c6Sub14 c6Sub15))
        (.branch 10 (.branch 1 c6Sub16 c6Sub17) (.branch 8 c6Sub18 c6Sub19))))

private def maskLe (x y : Mask6) : Bool :=
  if Bool.beq x.b0 y.b0 then
    if Bool.beq x.b1 y.b1 then
      if Bool.beq x.b2 y.b2 then
        if Bool.beq x.b3 y.b3 then
          if Bool.beq x.b4 y.b4 then (!x.b5 || y.b5)
          else (!x.b4 || y.b4)
        else (!x.b3 || y.b3)
      else (!x.b2 || y.b2)
    else (!x.b1 || y.b1)
  else (!x.b0 || y.b0)

private lemma maskLe_eq (x y : Mask6) : maskLe x y = x.le y := by
  have hb : ∀ a b : Bool, (a == b) = Bool.beq a b := by decide
  have hite : ∀ a b : Bool, (if a.beq b = true then true else (!a || b)) = (!a || b) := by decide
  change maskLe x y =
    if x.b0 == y.b0 then
      if x.b1 == y.b1 then
        if x.b2 == y.b2 then
          if x.b3 == y.b3 then
            if x.b4 == y.b4 then
              if x.b5 == y.b5 then true else (!x.b5 || y.b5)
            else (!x.b4 || y.b4)
          else (!x.b3 || y.b3)
        else (!x.b2 || y.b2)
      else (!x.b1 || y.b1)
    else (!x.b0 || y.b0)
  simp only [maskLe, hb, hite]

private def rawEq (s t : RawState) : Bool :=
  maskEq s.p1 t.p1 && maskEq s.p2 t.p2 && maskEq s.u2 t.u2 && maskEq s.u1 t.u1

private lemma rawEq_eq_beq (s t : RawState) : rawEq s t = (s == t) := by
  refine Bool.eq_iff_iff.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [rawEq, Bool.and_eq_true, maskEq_eq_beq, beq_iff_eq] at h
    exact beq_iff_eq.mpr (RawState.ext h.1.1.1 h.1.1.2 h.1.2 h.2)
  · obtain rfl := beq_iff_eq.mp h
    simp [rawEq, maskEq_eq_beq]

private def rawLe (s t : RawState) : Bool :=
  if maskEq s.p1 t.p1 then
    if maskEq s.p2 t.p2 then
      if maskEq s.u2 t.u2 then
        if maskEq s.u1 t.u1 then true else maskLe s.u1 t.u1
      else maskLe s.u2 t.u2
    else maskLe s.p2 t.p2
  else maskLe s.p1 t.p1

private lemma rawLe_eq (s t : RawState) : rawLe s t = s.le t := by
  change rawLe s t =
    if s.p1 == t.p1 then
      if s.p2 == t.p2 then
        if s.u2 == t.u2 then
          if s.u1 == t.u1 then true else s.u1.le t.u1
        else s.u2.le t.u2
      else s.p2.le t.p2
    else s.p1.le t.p1
  simp only [rawLe, maskEq_eq_beq, maskLe_eq]

private def fastCanonState (perms : List Perm6) (s : RawState) : RawState :=
  perms.foldl (fun acc g ↦ if rawLe acc (s.perm g) then acc else s.perm g) s

private lemma fastCanonState_eq (perms : List Perm6) (s : RawState) :
    fastCanonState perms s = canonState perms s := by
  change fastCanonState perms s =
    perms.foldl (fun acc g ↦ if acc.le (s.perm g) then acc else s.perm g) s
  simp only [fastCanonState, rawLe_eq]

private def fastCheckAutoTrans (m A B S_max p K : Nat) (perms : List Perm6) (mvs : List ColMove)
    (fullTrie : StateTrie) (u : AutoState) : Bool :=
  mvs.all fun mv ↦
    if !(u.raw.u2.andNot mv.c2).isZero then true
    else
      let nxt := fastCanonState perms (rawStep m u.raw mv)
      let v := fullTrie.lookup nxt
      rawEq v.raw nxt && Nat.ble (B + v.phi) (A * mv.cost + u.phi) &&
        (let sl := A * mv.cost + u.phi - (B + v.phi)
         if Nat.ble sl S_max then
           Nat.blt v.lvl u.lvl ||
             (Nat.beq v.lvl u.lvl && Nat.beq ((u.th + 1 + K * sl) % p) (v.th % p))
         else true)

private lemma fastCheckAutoTrans_eq (m A B S_max p K : Nat) (perms : List Perm6)
    (mvs : List ColMove) (fullTrie : StateTrie) :
    fastCheckAutoTrans m A B S_max p K perms mvs fullTrie =
      checkAutoTrans m A B S_max p K perms mvs fullTrie := by
  funext u
  have hn : ∀ a b : Nat, (a == b) = Nat.beq a b := fun _ _ ↦ rfl
  change fastCheckAutoTrans m A B S_max p K perms mvs fullTrie u =
    mvs.all fun mv ↦
      if !(u.raw.u2.andNot mv.c2).isZero then true
      else
        let nxt := canonState perms (rawStep m u.raw mv)
        let v := fullTrie.lookup nxt
        (v.raw == nxt) && Nat.ble (B + v.phi) (A * mv.cost + u.phi) &&
          (let sl := A * mv.cost + u.phi - (B + v.phi)
           if Nat.ble sl S_max then
             Nat.blt v.lvl u.lvl || ((v.lvl == u.lvl) && ((u.th + 1 + K * sl) % p == v.th % p))
           else true)
  simp only [fastCheckAutoTrans, fastCanonState_eq, rawEq_eq_beq, hn]

private abbrev fastCheck6 : AutoState → Bool :=
  fastCheckAutoTrans 6 1 1 0 4 0 c6Perms c6Moves c6Trie

private lemma c6_trans_0 : c6Sub0.all fastCheck6 = true := by decide
private lemma c6_trans_1 : c6Sub1.all fastCheck6 = true := by decide
private lemma c6_trans_2 : c6Sub2.all fastCheck6 = true := by decide
private lemma c6_trans_3 : c6Sub3.all fastCheck6 = true := by decide
private lemma c6_trans_4 : c6Sub4.all fastCheck6 = true := by decide
private lemma c6_trans_5 : c6Sub5.all fastCheck6 = true := by decide
private lemma c6_trans_6 : c6Sub6.all fastCheck6 = true := by decide
private lemma c6_trans_7 : c6Sub7.all fastCheck6 = true := by decide
private lemma c6_trans_8 : c6Sub8.all fastCheck6 = true := by decide
private lemma c6_trans_9 : c6Sub9.all fastCheck6 = true := by decide
private lemma c6_trans_10 : c6Sub10.all fastCheck6 = true := by decide
private lemma c6_trans_11 : c6Sub11.all fastCheck6 = true := by decide
private lemma c6_trans_12 : c6Sub12.all fastCheck6 = true := by decide
private lemma c6_trans_13 : c6Sub13.all fastCheck6 = true := by decide
private lemma c6_trans_14 : c6Sub14.all fastCheck6 = true := by decide
private lemma c6_trans_15 : c6Sub15.all fastCheck6 = true := by decide
private lemma c6_trans_16 : c6Sub16.all fastCheck6 = true := by decide
private lemma c6_trans_17 : c6Sub17.all fastCheck6 = true := by decide
private lemma c6_trans_18 : c6Sub18.all fastCheck6 = true := by decide
private lemma c6_trans_19 : c6Sub19.all fastCheck6 = true := by decide

private lemma c6_trans_ok :
    c6Trie.all (checkAutoTrans 6 1 1 0 4 0 c6Perms c6Moves c6Trie) = true := by
  rw [← fastCheckAutoTrans_eq]
  exact StateTrie.all_branch_of_eq_true
    (StateTrie.all_branch_of_eq_true
      (StateTrie.all_branch_of_eq_true
        (StateTrie.all_branch_of_eq_true c6_trans_0 c6_trans_1)
        (StateTrie.all_branch_of_eq_true c6_trans_2 c6_trans_3))
      (StateTrie.all_branch_of_eq_true
        (StateTrie.all_branch_of_eq_true c6_trans_4 c6_trans_5)
        (StateTrie.all_branch_of_eq_true c6_trans_6 c6_trans_7)))
    (StateTrie.all_branch_of_eq_true
      (StateTrie.all_branch_of_eq_true
        (StateTrie.all_branch_of_eq_true c6_trans_8 c6_trans_9)
        (StateTrie.all_branch_of_eq_true c6_trans_10 c6_trans_11))
      (StateTrie.all_branch_of_eq_true
        (StateTrie.all_branch_of_eq_true
          (StateTrie.all_branch_of_eq_true c6_trans_12 c6_trans_13)
          (StateTrie.all_branch_of_eq_true c6_trans_14 c6_trans_15))
        (StateTrie.all_branch_of_eq_true
          (StateTrie.all_branch_of_eq_true c6_trans_16 c6_trans_17)
          (StateTrie.all_branch_of_eq_true c6_trans_18 c6_trans_19))))
private lemma c6_root_ok : checkAutoRoot 6 c6Perms c6Trie = true := by decide

private lemma c6_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (n + if n % 4 = 0 then 0 else 1) ≤
      (cycleGraph 6 □ cycleGraph n).limitedBroadcastDomNum 2 := by
  obtain ⟨c, sl, hc, h1c, hmod⟩ :=
    exists_automaton_slack_congr (by decide) (by decide) hn (by decide) c6_adj_ok
      (forall_checkParetoCoversAllCols c6_p0 c6_p1 c6_p2) c6_grp_ok c6_root_ok c6_trans_ok
  split_ifs with h0
  · omega
  · by_contra hlt
    have h4 := hmod (by omega); simp only [Nat.zero_mul, Nat.add_zero] at h4
    exact h0 h4

/-- For every `6 ≤ n`, the `2`-limited broadcast domination number of
`cycleGraph 6 □ cycleGraph n` equals `n` when `n % 4 = 0` and `n + 1` otherwise. -/
theorem limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph {n : ℕ} (hn : 6 ≤ n) :
    (cycleGraph 6 □ cycleGraph n).limitedBroadcastDomNum 2 =
      n + if n % 4 = 0 then 0 else 1 :=
  le_antisymm (limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph_le hn)
    (c6_lower_bound (by omega))

/-- Lower and upper bounds on `(pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2`
for every `3 ≤ m`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_bounds {m : ℕ} (hm : 3 ≤ m) :
    (m + if m % 4 = 0 then 0 else 1) ≤
        (pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2 ∧
      (pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2 ≤ m + 1 :=
  ⟨(c6_lower_bound (by omega)).trans
      ((limitedBroadcastDomNum_boxProd_comm (cycleGraph 6) (cycleGraph m) 2).trans_le
        (limitedBroadcastDomNum_pathGraph_boxProd_le_cycleGraph_left m (cycleGraph 6) 2)),
    limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_le hm⟩

/-- Exact value `m + 1` of `(pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2` for `3 ≤ m`
when `m % 4 ≠ 0`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_of_mod_ne_zero {m : ℕ}
    (hm : 3 ≤ m) (hmod : m % 4 ≠ 0) :
    (pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2 = m + 1 := by
  obtain ⟨hlo, hhi⟩ := limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_bounds hm
  simp only [hmod, ↓reduceIte] at hlo
  omega

/-- Two-value characterization `m` or `m + 1` of
`(pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2` for `3 ≤ m` when `m % 4 = 0`. -/
theorem limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_of_mod_eq_zero {m : ℕ}
    (hm : 3 ≤ m) (hmod : m % 4 = 0) :
    (pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2 = m ∨
      (pathGraph m □ cycleGraph 6).limitedBroadcastDomNum 2 = m + 1 := by
  obtain ⟨hlo, hhi⟩ := limitedBroadcastDomNum_pathGraph_boxProd_cycleGraph_six_bounds hm
  simp only [hmod, ↓reduceIte, Nat.add_zero] at hlo
  omega

/-! ### 2. Concrete Intended-Domain Evaluations -/

/-- Exact evaluation $\gamma_{b,2}(C_6 \mathbin{\square} C_{19}) = 20$. -/
theorem limitedBroadcastDomNum_cycleGraph_six_boxProd_nineteen :
    (cycleGraph 6 □ cycleGraph 19).limitedBroadcastDomNum 2 = 20 := by
  rw [limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph (by decide)]; decide

/-- Exact evaluation $\gamma_{b,2}(C_6 \mathbin{\square} C_{20}) = 20$. -/
theorem limitedBroadcastDomNum_cycleGraph_six_boxProd_twenty :
    (cycleGraph 6 □ cycleGraph 20).limitedBroadcastDomNum 2 = 20 := by
  rw [limitedBroadcastDomNum_cycleGraph_six_boxProd_cycleGraph (by decide)]; decide

end Papers.arxiv_2110_08943
