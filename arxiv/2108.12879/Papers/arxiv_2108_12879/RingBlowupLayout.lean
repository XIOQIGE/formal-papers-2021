module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.GridLayout
public import Papers.arxiv_2108_12879.RingBlowupTable

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime

/-!
# Direction-Free Chimney Grid Layout for the Ring-Blowup Reduction (Lemma 9)

This module constructs the polynomial-time reduction `ringBlowupTable : UnweightedGraph →
SignedGraph` implementing **Lemma 9** (`lem: ringblow` in `per-hadw.tex`) via a direction-free
monotone integer-grid chimney layout in the closed lower half-plane `{(x, -d) | x, d : ℕ}`:

1. Each original edge `r ∈ {0, ..., m - 1}` with endpoints `u_r < v_r` is assigned two distinct
   leg columns `rbColL E r = 2 * m * u_r + m + r` and `rbColR E r = 2 * m * v_r + r` and a
   horizontal bar at depth `rbDBar m r = 100 * (m - r)`.
2. Whenever a leg `c` (of edge `r' = c % m`) crosses below a bar `f < r'` with
   `rbColL E f < c < rbColR E f`, an active chimney `(c, f)` routes both bar `f` (wires `0, 2`)
   and leg `c` (wires `1, 3`) up to the real axis `d = 0` and back down, stepping monotonically
   rightward (`+x`) inside strip `c`.
3. Every higher bar `g > f` with `rbColL E g < c ≤ rbColR E g` crosses all 4 wires of chimney
   `(c, f)` in two same-parity twin pairs `(w = 0, w = 2)` and `(w = 1, w = 3)`. Every edge `r`
   has an automatically even number of internal subdivision vertices, every vertical crossed edge
   has even path index, and every horizontal crossed edge has odd path index.
4. Consequently, `ringBlowupTable` is polynomial-time computable
   (`computableInPolyTime_ringBlowupTable`) and preserves `#PerfMatch` identically
   (`perfMatchSignedTable_ringBlowupTable`).
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Grid Coordinates, Waypoint Blocks, and `ringBlowupTable` -/

/-- Waypoint tag `((x, d), isLegTop)` representing planar point `(x, -d)` in the lower half-plane,
with `isLegTop = true` distinguishing leg chimney-top vertices `(v₂, v₄)` from bar chimney-top
vertices `(v₁, v₃)` at the same boundary coordinates on `d = 0`. -/
abbrev RBTag : Type := (ℕ × ℕ) × Bool

/-- Width of each column strip in the chimney grid layout. -/
@[expose]
def rbWidth (m : ℕ) : ℕ := 100 * (m + 1)

/-- Left leg column index of edge `r`. -/
@[expose]
def rbColL (E : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  2 * E.length * (E.getD r (0, 0)).1 + E.length + r

/-- Right leg column index of edge `r`. -/
@[expose]
def rbColR (E : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  2 * E.length * (E.getD r (0, 0)).2 + r

/-- Boolean predicate checking whether column `c` is an active leg of `c % E.length`. -/
@[expose]
def rbIsActiveLeg (E : List (ℕ × ℕ)) (c : ℕ) : Bool :=
  let m := E.length
  if m == 0 then false
  else
    let r := c % m
    c == rbColL E r || c == rbColR E r

/-- Initial x-coordinate of leg column `c`. -/
@[expose]
def rbXStart (m c : ℕ) : ℕ := c * rbWidth m + 10

/-- Base x-coordinate of chimney `(c, f)` inside strip `c`. -/
@[expose]
def rbXBase (m c f : ℕ) : ℕ := c * rbWidth m + 100 * (f + 1)

/-- Depth `-y` of horizontal bar `f` (`f < m`). -/
@[expose]
def rbDBar (m f : ℕ) : ℕ := 100 * (m - f)

/-- Depth `-y` of the leg starting track. -/
@[expose]
def rbDTrack (m : ℕ) : ℕ := 100 * (m + 1)

/-- Depth `-y` of the original graph vertices. -/
@[expose]
def rbDBot (m : ℕ) : ℕ := 100 * (m + 2)

/-- Ordered list of active chimney levels `f < r'` strictly below bar `r'` in column `c`. -/
@[expose]
def rbLegChimneys (E : List (ℕ × ℕ)) (c r' : ℕ) : List ℕ :=
  (List.range r').filter fun f ↦ decide (rbColL E f < c) && decide (c < rbColR E f)

/-- Final x-coordinate of leg `c` (edge `r'`) upon reaching depth `rbDBar m r'`. -/
@[expose]
def rbXEnd (E : List (ℕ × ℕ)) (c r' : ℕ) : ℕ :=
  let cs := rbLegChimneys E c r'
  if cs.isEmpty then rbXStart E.length c
  else rbXBase E.length c (cs.getD (cs.length - 1) 0) + 64

/-- Waypoint block of leg `c` traversing active chimney `(c, f)` from `xPrev`. Always has even
length `6 + 4 * (m - 1 - f)`. -/
@[expose]
def rbLegChimneyBlock (m c xPrev f : ℕ) : List RBTag :=
  let xb := rbXBase m c f
  let df := rbDBar m f
  [((xPrev, df + 20), false), ((xb + 16, df + 20), false)] ++
  ((List.range (m - 1 - f)).flatMap fun t ↦
    let dh := rbDBar m (f + 1 + t)
    [((xb + 16, dh + 4), false), ((xb + 16, dh - 4), false)]) ++
  [((xb + 8, 0), true), ((xb + 40, 0), true)] ++
  ((List.range (m - 1 - f)).flatMap fun t ↦
    let dh := rbDBar m (m - 1 - t)
    [((xb + 48, dh - 4), false), ((xb + 48, dh + 4), false)]) ++
  [((xb + 48, df - 20), false), ((xb + 64, df - 20), false)]

/-- Waypoints along leg `c` of edge `r'` going upward from `rbDTrack m` to `rbDBar m r'`. -/
@[expose]
def rbLegUpPts (E : List (ℕ × ℕ)) (c r' : ℕ) : List RBTag :=
  let m := E.length
  let cs := rbLegChimneys E c r'
  [((rbXStart m c, rbDTrack m), false)] ++
  ((List.range cs.length).flatMap fun i ↦
    let f := cs.getD i 0
    let xPrev :=
      if i == 0 then rbXStart m c
      else rbXBase m c (cs.getD (i - 1) 0) + 64
    rbLegChimneyBlock m c xPrev f) ++
  [((rbXEnd E c r', rbDBar m r'), false)]

/-- Eight horizontal crossing-port waypoints where bar `g` crosses the 4 wires of chimney `(c, f)`.
Always has length `8`. -/
@[expose]
def rbBarCrossBlock (m c f g : ℕ) : List RBTag :=
  let xb := rbXBase m c f
  let dg := rbDBar m g
  [((xb - 4, dg), false), ((xb + 4, dg), false),
   ((xb + 12, dg), false), ((xb + 20, dg), false),
   ((xb + 28, dg), false), ((xb + 36, dg), false),
   ((xb + 44, dg), false), ((xb + 52, dg), false)]

/-- Waypoint block where bar `g` detours up wire `0` and down wire `2` of active chimney `(c, g)`.
Always has even length `4 + 4 * (m - 1 - g)`. -/
@[expose]
def rbBarDetourBlock (m c g : ℕ) : List RBTag :=
  let xb := rbXBase m c g
  let dg := rbDBar m g
  [((xb, dg), false)] ++
  ((List.range (m - 1 - g)).flatMap fun t ↦
    let dh := rbDBar m (g + 1 + t)
    [((xb, dh + 4), false), ((xb, dh - 4), false)]) ++
  [((xb + 8, 0), false), ((xb + 40, 0), false)] ++
  ((List.range (m - 1 - g)).flatMap fun t ↦
    let dh := rbDBar m (m - 1 - t)
    [((xb + 32, dh - 4), false), ((xb + 32, dh + 4), false)]) ++
  [((xb + 32, dg), false)]

/-- Intermediate waypoints along horizontal bar `g` strictly between its left and right leg ends. -/
@[expose]
def rbBarMidPts (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) : List RBTag :=
  let m := E.length
  let cols := (List.range (2 * m * n)).filter fun c ↦
    decide (rbColL E g < c) && decide (c ≤ rbColR E g) && rbIsActiveLeg E c
  cols.flatMap fun c ↦
    let r' := c % m
    let cs := rbLegChimneys E c r'
    let crosses := (cs.filter fun f ↦ decide (f < g)).flatMap fun f ↦ rbBarCrossBlock m c f g
    let detour := if decide (c < rbColR E g) && decide (g < r') then rbBarDetourBlock m c g else []
    crosses ++ detour

/-- Complete ordered list of internal subdivision waypoints of edge `r` (left leg up, bar right,
right leg down). Always has even length. -/
@[expose]
def rbEdgeInternals (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) : List RBTag :=
  rbLegUpPts E (rbColL E r) r ++ rbBarMidPts n E r ++ (rbLegUpPts E (rbColR E r) r).reverse

/-- Flat concatenation of all internal subdivision waypoints across edges `0, ..., E.length - 1`. -/
@[expose]
def rbAllInternals (n : ℕ) (E : List (ℕ × ℕ)) : List RBTag :=
  (List.range E.length).flatMap (rbEdgeInternals n E)

/-- Starting vertex ID in `Fin (n + (rbAllInternals n E).length)` for edge `r`'s internal
vertices. -/
@[expose]
def rbEdgeOffset (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  n + ((List.range r).flatMap (rbEdgeInternals n E)).length

/-- Vertex ID of the `k`-th vertex along edge `r`'s subdivided path (`0 ≤ k ≤ len + 1`). -/
@[expose]
def rbPathVertId (n : ℕ) (E : List (ℕ × ℕ)) (r k : ℕ) : ℕ :=
  let len := (rbEdgeInternals n E r).length
  if k == 0 then (E.getD r (0, 0)).1
  else if k == len + 1 then (E.getD r (0, 0)).2
  else rbEdgeOffset n E r + (k - 1)

/-- Complete list of subdivided edges of all paths `r ∈ {0, ..., E.length - 1}`. -/
@[expose]
def rbSubEdges (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range E.length).flatMap fun r ↦
    let len := (rbEdgeInternals n E r).length
    (List.range (len + 1)).map fun k ↦
      (rbPathVertId n E r k, rbPathVertId n E r (k + 1))

/-- Lookup of the vertex ID of the non-top grid point `(x, d)` inside `allInt`. -/
@[expose]
def rbFindVert (n : ℕ) (allInt : List RBTag) (x d : ℕ) : ℕ :=
  n + ((List.range allInt.length).filter fun i ↦
    allInt.getD i ((0, 0), false) == ((x, d), false)).getD 0 0

/-- Ordered list of crossing triples `((c, f), g)` where bar `g` crosses all 4 wires of active
chimney `(c, f)`. -/
@[expose]
def rbCrossingTriples (n : ℕ) (E : List (ℕ × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  let m := E.length
  let activeCols := (List.range (2 * m * n)).filter (rbIsActiveLeg E)
  activeCols.flatMap fun c ↦
    let r' := c % m
    (rbLegChimneys E c r').flatMap fun f ↦
      ((List.range m).filter fun g ↦
        decide (f < g) && decide (rbColL E g < c) && decide (c ≤ rbColR E g)).map fun g ↦
        ((c, f), g)

/-- Four crossings (arranged in two twin pairs: `(w=0, w=2)` and `(w=1, w=3)`) produced by a single
crossing triple `((c, f), g)`. -/
@[expose]
def rbTripleCrossings (n m : ℕ) (allInt : List RBTag) (t : (ℕ × ℕ) × ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let c := t.1.1
  let f := t.1.2
  let g := t.2
  let x0 := rbXBase m c f
  let x1 := x0 + 16
  let x2 := x0 + 32
  let x3 := x0 + 48
  let dg := rbDBar m g
  let mkCr (xw : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
    ((rbFindVert n allInt xw (dg - 4), rbFindVert n allInt xw (dg + 4)),
     (rbFindVert n allInt (xw + 4) dg, rbFindVert n allInt (xw - 4) dg))
  [mkCr x0, mkCr x2, mkCr x1, mkCr x3]

/-- Complete list of crossings in twin-pair order. -/
@[expose]
def rbCrossings (n : ℕ) (E : List (ℕ × ℕ)) (allInt : List RBTag) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (rbCrossingTriples n E).flatMap (rbTripleCrossings n E.length allInt)

/-- **Ring-Blowup Reduction Map (Lemma 9)**: maps any unweighted graph table `A` to a `±1`-weighted
signed ring blowup `ringBlowupTable A` with identical `#PerfMatch` and no `-1` edges incident to
blowup vertices. -/
@[expose]
def ringBlowupTable (A : UnweightedGraph) : SignedGraph :=
  let E := edgeListRaw A
  if E.isEmpty then
    (List.range A.length).map fun _ ↦ (List.range A.length).map fun _ ↦ (0 : ℤ)
  else
    let n := A.length
    let allInt := rbAllInternals n E
    let subE := rbSubEdges n E
    let cr := rbCrossings n E allInt
    buildSignedTable (n + allInt.length) subE cr

section LayoutAPI

theorem rbWidth_eq (m : ℕ) : rbWidth m = 100 * (m + 1) := rfl

theorem rbColL_eq (E : List (ℕ × ℕ)) (r : ℕ) :
    rbColL E r = 2 * E.length * (E.getD r (0, 0)).1 + E.length + r := rfl

theorem rbColR_eq (E : List (ℕ × ℕ)) (r : ℕ) :
    rbColR E r = 2 * E.length * (E.getD r (0, 0)).2 + r := rfl

theorem rbIsActiveLeg_eq (E : List (ℕ × ℕ)) (c : ℕ) :
    rbIsActiveLeg E c =
      (let m := E.length
       if m == 0 then false
       else
         let r := c % m
         c == rbColL E r || c == rbColR E r) := rfl

theorem rbXStart_eq (m c : ℕ) : rbXStart m c = c * rbWidth m + 10 := rfl

theorem rbXBase_eq (m c f : ℕ) : rbXBase m c f = c * rbWidth m + 100 * (f + 1) := rfl

theorem rbDBar_eq (m f : ℕ) : rbDBar m f = 100 * (m - f) := rfl

theorem rbDTrack_eq (m : ℕ) : rbDTrack m = 100 * (m + 1) := rfl

theorem rbDBot_eq (m : ℕ) : rbDBot m = 100 * (m + 2) := rfl

theorem rbLegChimneys_eq (E : List (ℕ × ℕ)) (c r' : ℕ) :
    rbLegChimneys E c r' =
      (List.range r').filter fun f ↦ decide (rbColL E f < c) && decide (c < rbColR E f) := rfl

theorem rbXEnd_eq (E : List (ℕ × ℕ)) (c r' : ℕ) :
    rbXEnd E c r' =
      (let cs := rbLegChimneys E c r'
       if cs.isEmpty then rbXStart E.length c
       else rbXBase E.length c (cs.getD (cs.length - 1) 0) + 64) := rfl

theorem rbLegChimneyBlock_eq (m c xPrev f : ℕ) :
    rbLegChimneyBlock m c xPrev f =
      (let xb := rbXBase m c f
       let df := rbDBar m f
       [((xPrev, df + 20), false), ((xb + 16, df + 20), false)] ++
       ((List.range (m - 1 - f)).flatMap fun t ↦
         let dh := rbDBar m (f + 1 + t)
         [((xb + 16, dh + 4), false), ((xb + 16, dh - 4), false)]) ++
       [((xb + 8, 0), true), ((xb + 40, 0), true)] ++
       ((List.range (m - 1 - f)).flatMap fun t ↦
         let dh := rbDBar m (m - 1 - t)
         [((xb + 48, dh - 4), false), ((xb + 48, dh + 4), false)]) ++
       [((xb + 48, df - 20), false), ((xb + 64, df - 20), false)]) := rfl

theorem rbLegUpPts_eq (E : List (ℕ × ℕ)) (c r' : ℕ) :
    rbLegUpPts E c r' =
      (let m := E.length
       let cs := rbLegChimneys E c r'
       [((rbXStart m c, rbDTrack m), false)] ++
       ((List.range cs.length).flatMap fun i ↦
         let f := cs.getD i 0
         let xPrev :=
           if i == 0 then rbXStart m c
           else rbXBase m c (cs.getD (i - 1) 0) + 64
         rbLegChimneyBlock m c xPrev f) ++
       [((rbXEnd E c r', rbDBar m r'), false)]) := rfl

theorem rbBarCrossBlock_eq (m c f g : ℕ) :
    rbBarCrossBlock m c f g =
      (let xb := rbXBase m c f
       let dg := rbDBar m g
       [((xb - 4, dg), false), ((xb + 4, dg), false),
        ((xb + 12, dg), false), ((xb + 20, dg), false),
        ((xb + 28, dg), false), ((xb + 36, dg), false),
        ((xb + 44, dg), false), ((xb + 52, dg), false)]) := rfl

theorem rbBarDetourBlock_eq (m c g : ℕ) :
    rbBarDetourBlock m c g =
      (let xb := rbXBase m c g
       let dg := rbDBar m g
       [((xb, dg), false)] ++
       ((List.range (m - 1 - g)).flatMap fun t ↦
         let dh := rbDBar m (g + 1 + t)
         [((xb, dh + 4), false), ((xb, dh - 4), false)]) ++
       [((xb + 8, 0), false), ((xb + 40, 0), false)] ++
       ((List.range (m - 1 - g)).flatMap fun t ↦
         let dh := rbDBar m (m - 1 - t)
         [((xb + 32, dh - 4), false), ((xb + 32, dh + 4), false)]) ++
       [((xb + 32, dg), false)]) := rfl

theorem rbBarMidPts_eq (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) :
    rbBarMidPts n E g =
      (let m := E.length
       let cols := (List.range (2 * m * n)).filter fun c ↦
         decide (rbColL E g < c) && decide (c ≤ rbColR E g) && rbIsActiveLeg E c
       cols.flatMap fun c ↦
         let r' := c % m
         let cs := rbLegChimneys E c r'
         let crosses :=
           (cs.filter fun f ↦ decide (f < g)).flatMap fun f ↦ rbBarCrossBlock m c f g
         let detour :=
           if decide (c < rbColR E g) && decide (g < r') then rbBarDetourBlock m c g else []
         crosses ++ detour) := rfl

theorem rbEdgeInternals_eq (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) :
    rbEdgeInternals n E r =
      rbLegUpPts E (rbColL E r) r ++ rbBarMidPts n E r ++
        (rbLegUpPts E (rbColR E r) r).reverse := rfl

theorem rbAllInternals_eq (n : ℕ) (E : List (ℕ × ℕ)) :
    rbAllInternals n E = (List.range E.length).flatMap (rbEdgeInternals n E) := rfl

theorem rbEdgeOffset_eq (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) :
    rbEdgeOffset n E r = n + ((List.range r).flatMap (rbEdgeInternals n E)).length := rfl

theorem rbPathVertId_eq (n : ℕ) (E : List (ℕ × ℕ)) (r k : ℕ) :
    rbPathVertId n E r k =
      (let len := (rbEdgeInternals n E r).length
       if k == 0 then (E.getD r (0, 0)).1
       else if k == len + 1 then (E.getD r (0, 0)).2
       else rbEdgeOffset n E r + (k - 1)) := rfl

theorem rbSubEdges_eq (n : ℕ) (E : List (ℕ × ℕ)) :
    rbSubEdges n E =
      (List.range E.length).flatMap fun r ↦
        let len := (rbEdgeInternals n E r).length
        (List.range (len + 1)).map fun k ↦
          (rbPathVertId n E r k, rbPathVertId n E r (k + 1)) := rfl

theorem rbFindVert_eq (n : ℕ) (allInt : List RBTag) (x d : ℕ) :
    rbFindVert n allInt x d =
      n + ((List.range allInt.length).filter fun i ↦
        allInt.getD i ((0, 0), false) == ((x, d), false)).getD 0 0 := rfl

theorem rbCrossingTriples_eq (n : ℕ) (E : List (ℕ × ℕ)) :
    rbCrossingTriples n E =
      (let m := E.length
       let activeCols := (List.range (2 * m * n)).filter (rbIsActiveLeg E)
       activeCols.flatMap fun c ↦
         let r' := c % m
         (rbLegChimneys E c r').flatMap fun f ↦
           ((List.range m).filter fun g ↦
             decide (f < g) && decide (rbColL E g < c) && decide (c ≤ rbColR E g)).map fun g ↦
             ((c, f), g)) := rfl

theorem rbTripleCrossings_eq (n m : ℕ) (allInt : List RBTag) (t : (ℕ × ℕ) × ℕ) :
    rbTripleCrossings n m allInt t =
      (let c := t.1.1
       let f := t.1.2
       let g := t.2
       let x0 := rbXBase m c f
       let x1 := x0 + 16
       let x2 := x0 + 32
       let x3 := x0 + 48
       let dg := rbDBar m g
       let mkCr (xw : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
         ((rbFindVert n allInt xw (dg - 4), rbFindVert n allInt xw (dg + 4)),
          (rbFindVert n allInt (xw + 4) dg, rbFindVert n allInt (xw - 4) dg))
       [mkCr x0, mkCr x2, mkCr x1, mkCr x3]) := rfl

theorem rbCrossings_eq (n : ℕ) (E : List (ℕ × ℕ)) (allInt : List RBTag) :
    rbCrossings n E allInt =
      (rbCrossingTriples n E).flatMap (rbTripleCrossings n E.length allInt) := rfl

theorem ringBlowupTable_eq (A : UnweightedGraph) :
    ringBlowupTable A =
      (let E := edgeListRaw A
       if E.isEmpty then
         (List.range A.length).map fun _ ↦ (List.range A.length).map fun _ ↦ (0 : ℤ)
       else
         let n := A.length
         let allInt := rbAllInternals n E
         let subE := rbSubEdges n E
         let cr := rbCrossings n E allInt
         buildSignedTable (n + allInt.length) subE cr) := rfl

end LayoutAPI

/-! ### 2. Polynomial-Time Computability of `ringBlowupTable` -/

section PolyTimeLayout

private abbrev ArgNat4 : Type := ((ℕ × ℕ) × ℕ) × ℕ
private abbrev ArgNat3 : Type := (ℕ × ℕ) × ℕ
private abbrev ArgNE : Type := (ℕ × List (ℕ × ℕ)) × ℕ
private abbrev ArgFind : Type := ((ℕ × List RBTag) × ℕ) × ℕ
private abbrev ArgCr : Type := (ℕ × List (ℕ × ℕ)) × List RBTag
private abbrev ArgCr2 : Type := ArgCr × ((ℕ × ℕ) × ℕ)

private abbrev encEdgeList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encPair encUnary encUnary)

private abbrev encRBTag : RBTag ↪ List Bool :=
  encPair (encPair encUnary encUnary) encBool

private abbrev encRBTagList : List RBTag ↪ List Bool :=
  encList encRBTag

private theorem poly_iteBool {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {c : α → Bool} {yes no : α → β}
    (hc : ComputableInPolyTime c encA encBool)
    (hy : ComputableInPolyTime yes encA encB)
    (hn : ComputableInPolyTime no encA encB) :
    ComputableInPolyTime (fun a ↦ if c a = true then yes a else no a) encA encB :=
  ite_decide (by simpa [Bool.decide_eq_true] using hc) hy hn

private theorem poly_of_eq {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f e₁ e₂) (heq : ∀ x, f x = g x) :
    ComputableInPolyTime g e₁ e₂ := by
  rwa [← funext heq]

private theorem poly_rbColL :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ rbColL p.1 p.2)
      (encPair encEdgeList encUnary) encUnary := by
  unfold rbColL
  have hE : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.1)
      (encPair encEdgeList encUnary) encEdgeList := fst _ _
  have hr : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.2)
      (encPair encEdgeList encUnary) encUnary := snd _ _
  have hm : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.1.length)
      (encPair encEdgeList encUnary) encUnary := (length_list (encPair encUnary encUnary)).comp hE
  have hu : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ (p.1.getD p.2 (0, 0)).1)
      (encPair encEdgeList encUnary) encUnary :=
    (fst _ _).comp (listGetDWithInput hE hr (0, 0))
  exact unary_add' (unary_add' (unary_mul' (unary_mul' (const 2) hm) hu) hm) hr

private theorem poly_rbColR :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ rbColR p.1 p.2)
      (encPair encEdgeList encUnary) encUnary := by
  unfold rbColR
  have hE : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.1)
      (encPair encEdgeList encUnary) encEdgeList := fst _ _
  have hr : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.2)
      (encPair encEdgeList encUnary) encUnary := snd _ _
  have hm : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.1.length)
      (encPair encEdgeList encUnary) encUnary := (length_list (encPair encUnary encUnary)).comp hE
  have hv : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ (p.1.getD p.2 (0, 0)).2)
      (encPair encEdgeList encUnary) encUnary :=
    (snd _ _).comp (listGetDWithInput hE hr (0, 0))
  exact unary_add' (unary_mul' (unary_mul' (const 2) hm) hv) hr

private theorem poly_rbIsActiveLeg :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ rbIsActiveLeg p.1 p.2)
      (encPair encEdgeList encUnary) encBool := by
  unfold rbIsActiveLeg
  let enc := encPair encEdgeList encUnary
  have hE : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.1) enc encEdgeList := fst _ _
  have hc : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.2) enc encUnary := snd _ _
  have hm : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.1.length) enc encUnary :=
    (length_list (encPair encUnary encUnary)).comp hE
  have hmod : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ p.2 % p.1.length) enc encUnary :=
    unary_mod' hc hm
  have hcL : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ rbColL p.1 (p.2 % p.1.length))
      enc encUnary := poly_rbColL.comp (hE.prod hmod)
  have hcR : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ rbColR p.1 (p.2 % p.1.length))
      enc encUnary := poly_rbColR.comp (hE.prod hmod)
  exact poly_iteBool (unary_beq' hm (const 0)) (const false)
    (bool_or' (unary_beq' hc hcL) (unary_beq' hc hcR))

private theorem poly_rbLegChimneys :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ rbLegChimneys p.1.1 p.1.2 p.2)
      (encPair (encPair encEdgeList encUnary) encUnary) (encList encUnary) := by
  unfold rbLegChimneys
  refine filterWithInput (range.comp (snd _ _)) ?_
  let enc := encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary
  have hE : ComputableInPolyTime (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1) enc encEdgeList :=
    by fun_prop
  have hc : ComputableInPolyTime (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.2) enc encUnary :=
    by fun_prop
  have hf : ComputableInPolyTime (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.2) enc encUnary :=
    by fun_prop
  have hcL : ComputableInPolyTime (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ rbColL p.1.1.1 p.2)
      enc encUnary := poly_rbColL.comp (hE.prod hf)
  have hcR : ComputableInPolyTime (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ rbColR p.1.1.1 p.2)
      enc encUnary := poly_rbColR.comp (hE.prod hf)
  exact bool_and' (unary_lt' hcL hc) (unary_lt' hc hcR)

private theorem poly_rbXEnd :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ rbXEnd p.1.1 p.1.2 p.2)
      (encPair (encPair encEdgeList encUnary) encUnary) encUnary := by
  unfold rbXEnd rbXStart rbXBase rbWidth
  let enc := encPair (encPair encEdgeList encUnary) encUnary
  have hcs := poly_rbLegChimneys
  have hempty : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ (rbLegChimneys p.1.1 p.1.2 p.2).isEmpty) enc encBool :=
    (listIsEmpty (encA := encUnary) (encL := encList encUnary)).comp hcs
  have hlast : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦
        (rbLegChimneys p.1.1 p.1.2 p.2).getD ((rbLegChimneys p.1.1 p.1.2 p.2).length - 1) 0)
      enc encUnary :=
    listGetDWithInput hcs (unary_sub' ((length_list encUnary).comp hcs) (const 1)) 0
  have hyes : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2 * (100 * (p.1.1.length + 1)) + 10) enc encUnary := by
    fun_prop
  have hno : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦
        p.1.2 * (100 * (p.1.1.length + 1)) +
          100 * ((rbLegChimneys p.1.1 p.1.2 p.2).getD
            ((rbLegChimneys p.1.1 p.1.2 p.2).length - 1) 0 + 1) + 64) enc encUnary := by
    have h1 : ComputableInPolyTime
        (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2 * (100 * (p.1.1.length + 1))) enc encUnary := by
      fun_prop
    exact unary_add'
      (unary_add' h1 (unary_mul' (const 100) (unary_add' hlast (const 1)))) (const 64)
  exact poly_iteBool hempty hyes hno

private theorem poly_rbLegChimneyBlock :
    ComputableInPolyTime
      (fun p : ArgNat4 ↦ rbLegChimneyBlock p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTagList := by
  unfold rbLegChimneyBlock rbXBase rbWidth rbDBar
  have hp1 : ComputableInPolyTime (fun p : ArgNat4 ↦
      [((p.1.2, 100 * (p.1.1.1 - p.2) + 20), false),
       ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 16,
         100 * (p.1.1.1 - p.2) + 20), false)])
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTagList := by
    have ha : ComputableInPolyTime (fun p : ArgNat4 ↦ ((p.1.2, 100 * (p.1.1.1 - p.2) + 20), false))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    have hb : ComputableInPolyTime (fun p : ArgNat4 ↦
        ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 16,
          100 * (p.1.1.1 - p.2) + 20), false))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    exact cons' ha (cons' hb (const []))
  have hp2 : ComputableInPolyTime (fun p : ArgNat4 ↦
      (List.range (p.1.1.1 - 1 - p.2)).flatMap fun t ↦
        let dh := 100 * (p.1.1.1 - (p.2 + 1 + t))
        [((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 16, dh + 4), false),
         ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 16, dh - 4), false)])
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTagList := by
    refine flatMapWithInput (range.comp (by fun_prop)) ?_
    have ha : ComputableInPolyTime (fun q : ArgNat4 × ℕ ↦
        ((q.1.1.1.2 * (100 * (q.1.1.1.1 + 1)) + 100 * (q.1.2 + 1) + 16,
          100 * (q.1.1.1.1 - (q.1.2 + 1 + q.2)) + 4), false))
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encRBTag := by fun_prop
    have hb : ComputableInPolyTime (fun q : ArgNat4 × ℕ ↦
        ((q.1.1.1.2 * (100 * (q.1.1.1.1 + 1)) + 100 * (q.1.2 + 1) + 16,
          100 * (q.1.1.1.1 - (q.1.2 + 1 + q.2)) - 4), false))
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encRBTag := by fun_prop
    exact cons' ha (cons' hb (const []))
  have hp3 : ComputableInPolyTime (fun p : ArgNat4 ↦
      [((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 8, 0), true),
       ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 40, 0), true)])
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTagList := by
    have ha : ComputableInPolyTime (fun p : ArgNat4 ↦
        ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 8, 0), true))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    have hb : ComputableInPolyTime (fun p : ArgNat4 ↦
        ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 40, 0), true))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    exact cons' ha (cons' hb (const []))
  have hp4 : ComputableInPolyTime (fun p : ArgNat4 ↦
      (List.range (p.1.1.1 - 1 - p.2)).flatMap fun t ↦
        let dh := 100 * (p.1.1.1 - (p.1.1.1 - 1 - t))
        [((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 48, dh - 4), false),
         ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 48, dh + 4), false)])
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTagList := by
    refine flatMapWithInput (range.comp (by fun_prop)) ?_
    have ha : ComputableInPolyTime (fun q : ArgNat4 × ℕ ↦
        ((q.1.1.1.2 * (100 * (q.1.1.1.1 + 1)) + 100 * (q.1.2 + 1) + 48,
          100 * (q.1.1.1.1 - (q.1.1.1.1 - 1 - q.2)) - 4), false))
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encRBTag := by fun_prop
    have hb : ComputableInPolyTime (fun q : ArgNat4 × ℕ ↦
        ((q.1.1.1.2 * (100 * (q.1.1.1.1 + 1)) + 100 * (q.1.2 + 1) + 48,
          100 * (q.1.1.1.1 - (q.1.1.1.1 - 1 - q.2)) + 4), false))
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encRBTag := by fun_prop
    exact cons' ha (cons' hb (const []))
  have hp5 : ComputableInPolyTime (fun p : ArgNat4 ↦
      [((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 48,
         100 * (p.1.1.1 - p.2) - 20), false),
       ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 64,
         100 * (p.1.1.1 - p.2) - 20), false)])
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTagList := by
    have ha : ComputableInPolyTime (fun p : ArgNat4 ↦
        ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 48,
          100 * (p.1.1.1 - p.2) - 20), false))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    have hb : ComputableInPolyTime (fun p : ArgNat4 ↦
        ((p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.2 + 1) + 64,
          100 * (p.1.1.1 - p.2) - 20), false))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    exact cons' ha (cons' hb (const []))
  exact listAppend' (listAppend' (listAppend' (listAppend' hp1 hp2) hp3) hp4) hp5

private theorem poly_rbLegUpPts :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦ rbLegUpPts p.1.1 p.1.2 p.2)
      (encPair (encPair encEdgeList encUnary) encUnary) encRBTagList := by
  have hcs := poly_rbLegChimneys
  have hp1 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦
      [((rbXStart p.1.1.length p.1.2, rbDTrack p.1.1.length), false)])
      (encPair (encPair encEdgeList encUnary) encUnary) encRBTagList := by
    unfold rbXStart rbWidth rbDTrack
    have ha : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦
        ((p.1.2 * (100 * (p.1.1.length + 1)) + 10, 100 * (p.1.1.length + 1)), false))
        (encPair (encPair encEdgeList encUnary) encUnary) encRBTag := by fun_prop
    exact cons' ha (const [])
  have hp2 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦
      (List.range (rbLegChimneys p.1.1 p.1.2 p.2).length).flatMap fun i ↦
        let f := (rbLegChimneys p.1.1 p.1.2 p.2).getD i 0
        let xPrev :=
          if i == 0 then rbXStart p.1.1.length p.1.2
          else rbXBase p.1.1.length p.1.2 ((rbLegChimneys p.1.1 p.1.2 p.2).getD (i - 1) 0) + 64
        rbLegChimneyBlock p.1.1.length p.1.2 xPrev f)
      (encPair (encPair encEdgeList encUnary) encUnary) encRBTagList := by
    refine flatMapWithInput (range.comp ((length_list encUnary).comp hcs)) ?_
    have hcs2 : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        rbLegChimneys q.1.1.1 q.1.1.2 q.1.2)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary)
        (encList encUnary) := hcs.comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary) encUnary := snd _ _
    have hm : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.length)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary) encUnary :=
      (length_list (encPair encUnary encUnary)).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hc : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary) encUnary :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hf : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        (rbLegChimneys q.1.1.1 q.1.1.2 q.1.2).getD q.2 0)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary) encUnary :=
      listGetDWithInput hcs2 hi 0
    have hfPrev : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        (rbLegChimneys q.1.1.1 q.1.1.2 q.1.2).getD (q.2 - 1) 0)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary) encUnary :=
      listGetDWithInput hcs2 (unary_sub' hi (const 1)) 0
    have hxStart : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        rbXStart q.1.1.1.length q.1.1.2)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary) encUnary :=
      unary_add' (unary_mul' hc (unary_mul' (const 100) (unary_add' hm (const 1)))) (const 10)
    have hxBase : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        rbXBase q.1.1.1.length q.1.1.2
          ((rbLegChimneys q.1.1.1 q.1.1.2 q.1.2).getD (q.2 - 1) 0) + 64)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary) encUnary :=
      unary_add'
        (unary_add' (unary_mul' hc (unary_mul' (const 100) (unary_add' hm (const 1))))
          (unary_mul' (const 100) (unary_add' hfPrev (const 1)))) (const 64)
    have hxPrev : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        if q.2 == 0 then rbXStart q.1.1.1.length q.1.1.2
        else rbXBase q.1.1.1.length q.1.1.2
          ((rbLegChimneys q.1.1.1 q.1.1.2 q.1.2).getD (q.2 - 1) 0) + 64)
        (encPair (encPair (encPair encEdgeList encUnary) encUnary) encUnary) encUnary :=
      poly_iteBool (unary_beq' hi (const 0)) hxStart hxBase
    exact poly_of_eq (poly_rbLegChimneyBlock.comp (((hm.prod hc).prod hxPrev).prod hf)) fun q ↦ by
      simp only [Function.comp_apply]
  have hp3 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦
      [((rbXEnd p.1.1 p.1.2 p.2, rbDBar p.1.1.length p.2), false)])
      (encPair (encPair encEdgeList encUnary) encUnary) encRBTagList := by
    have hd : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ ↦
        rbDBar p.1.1.length p.2)
        (encPair (encPair encEdgeList encUnary) encUnary) encUnary := by
      unfold rbDBar; fun_prop
    exact cons' ((poly_rbXEnd.prod hd).prod (const false)) (const [])
  exact poly_of_eq (listAppend' (listAppend' hp1 hp2) hp3) fun p ↦ by rw [rbLegUpPts]

private theorem poly_rbBarCrossBlock :
    ComputableInPolyTime
      (fun p : ArgNat4 ↦ rbBarCrossBlock p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTagList := by
  unfold rbBarCrossBlock rbXBase rbWidth rbDBar
  have mkP : ∀ (dx : ℕ) (sub4 : Bool), ComputableInPolyTime (fun p : ArgNat4 ↦
      ((if sub4 then p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.1.2 + 1) - dx
        else p.1.1.2 * (100 * (p.1.1.1 + 1)) + 100 * (p.1.2 + 1) + dx,
        100 * (p.1.1.1 - p.2)), false))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := fun dx sub4 ↦ by
    cases sub4 <;> fun_prop
  have p0 := mkP 4 true
  have p1 := mkP 4 false
  have p2 := mkP 12 false
  have p3 := mkP 20 false
  have p4 := mkP 28 false
  have p5 := mkP 36 false
  have p6 := mkP 44 false
  have p7 := mkP 52 false
  simp only [↓reduceIte, Bool.false_eq_true] at p0 p1 p2 p3 p4 p5 p6 p7
  exact cons' p0 (cons' p1 (cons' p2 (cons' p3 (cons' p4 (cons' p5
    (cons' p6 (cons' p7 (const []))))))))

private theorem poly_rbBarDetourBlock :
    ComputableInPolyTime (fun p : ArgNat3 ↦ rbBarDetourBlock p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encRBTagList := by
  unfold rbBarDetourBlock rbXBase rbWidth rbDBar
  have hp1 : ComputableInPolyTime (fun p : ArgNat3 ↦
      [((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1), 100 * (p.1.1 - p.2)), false)])
      (encPair (encPair encUnary encUnary) encUnary) encRBTagList :=
    cons' (by fun_prop) (const [])
  have hp2 : ComputableInPolyTime (fun p : ArgNat3 ↦
      (List.range (p.1.1 - 1 - p.2)).flatMap fun t ↦
        let dh := 100 * (p.1.1 - (p.2 + 1 + t))
        [((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1), dh + 4), false),
         ((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1), dh - 4), false)])
      (encPair (encPair encUnary encUnary) encUnary) encRBTagList := by
    refine flatMapWithInput (range.comp (by fun_prop)) ?_
    have ha : ComputableInPolyTime (fun q : ArgNat3 × ℕ ↦
        ((q.1.1.2 * (100 * (q.1.1.1 + 1)) + 100 * (q.1.2 + 1),
          100 * (q.1.1.1 - (q.1.2 + 1 + q.2)) + 4), false))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    have hb : ComputableInPolyTime (fun q : ArgNat3 × ℕ ↦
        ((q.1.1.2 * (100 * (q.1.1.1 + 1)) + 100 * (q.1.2 + 1),
          100 * (q.1.1.1 - (q.1.2 + 1 + q.2)) - 4), false))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    exact cons' ha (cons' hb (const []))
  have hp3 : ComputableInPolyTime (fun p : ArgNat3 ↦
      [((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1) + 8, 0), false),
       ((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1) + 40, 0), false)])
      (encPair (encPair encUnary encUnary) encUnary) encRBTagList := by
    have ha : ComputableInPolyTime (fun p : ArgNat3 ↦
        ((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1) + 8, 0), false))
        (encPair (encPair encUnary encUnary) encUnary) encRBTag := by fun_prop
    have hb : ComputableInPolyTime (fun p : ArgNat3 ↦
        ((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1) + 40, 0), false))
        (encPair (encPair encUnary encUnary) encUnary) encRBTag := by fun_prop
    exact cons' ha (cons' hb (const []))
  have hp4 : ComputableInPolyTime (fun p : ArgNat3 ↦
      (List.range (p.1.1 - 1 - p.2)).flatMap fun t ↦
        let dh := 100 * (p.1.1 - (p.1.1 - 1 - t))
        [((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1) + 32, dh - 4), false),
         ((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1) + 32, dh + 4), false)])
      (encPair (encPair encUnary encUnary) encUnary) encRBTagList := by
    refine flatMapWithInput (range.comp (by fun_prop)) ?_
    have ha : ComputableInPolyTime (fun q : ArgNat3 × ℕ ↦
        ((q.1.1.2 * (100 * (q.1.1.1 + 1)) + 100 * (q.1.2 + 1) + 32,
          100 * (q.1.1.1 - (q.1.1.1 - 1 - q.2)) - 4), false))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    have hb : ComputableInPolyTime (fun q : ArgNat3 × ℕ ↦
        ((q.1.1.2 * (100 * (q.1.1.1 + 1)) + 100 * (q.1.2 + 1) + 32,
          100 * (q.1.1.1 - (q.1.1.1 - 1 - q.2)) + 4), false))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRBTag := by fun_prop
    exact cons' ha (cons' hb (const []))
  have hp5 : ComputableInPolyTime (fun p : ArgNat3 ↦
      [((p.1.2 * (100 * (p.1.1 + 1)) + 100 * (p.2 + 1) + 32, 100 * (p.1.1 - p.2)), false)])
      (encPair (encPair encUnary encUnary) encUnary) encRBTagList :=
    cons' (by fun_prop) (const [])
  exact listAppend' (listAppend' (listAppend' (listAppend' hp1 hp2) hp3) hp4) hp5

private theorem poly_rbBarMidPts :
    ComputableInPolyTime (fun p : ArgNE ↦ rbBarMidPts p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdgeList) encUnary) encRBTagList := by
  refine poly_of_eq ?_ fun p ↦ (rbBarMidPts.eq_def p.1.1 p.1.2 p.2).symm
  have hcols : ComputableInPolyTime (fun p : ArgNE ↦
      (List.range (2 * p.1.2.length * p.1.1)).filter fun c ↦
        decide (rbColL p.1.2 p.2 < c) && decide (c ≤ rbColR p.1.2 p.2) && rbIsActiveLeg p.1.2 c)
      (encPair (encPair encUnary encEdgeList) encUnary) (encList encUnary) := by
    have hE0 : ComputableInPolyTime (fun p : ArgNE ↦ p.1.2)
        (encPair (encPair encUnary encEdgeList) encUnary) encEdgeList :=
      (snd _ _).comp (fst _ _)
    have hn0 : ComputableInPolyTime (fun p : ArgNE ↦ p.1.1)
        (encPair (encPair encUnary encEdgeList) encUnary) encUnary :=
      (fst _ _).comp (fst _ _)
    have hm0 : ComputableInPolyTime (fun p : ArgNE ↦ p.1.2.length)
        (encPair (encPair encUnary encEdgeList) encUnary) encUnary :=
      (length_list (encPair encUnary encUnary)).comp hE0
    refine filterWithInput (range.comp (unary_mul' (unary_mul' (const 2) hm0) hn0)) ?_
    have hE : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ q.1.1.2)
        (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encEdgeList :=
      hE0.comp (fst _ _)
    have hg : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ q.1.2)
        (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
      (snd _ _).comp (fst _ _)
    have hc : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ q.2)
        (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary := snd _ _
    have hcL : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ rbColL q.1.1.2 q.1.2)
        (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
      poly_of_eq (poly_rbColL.comp (hE.prod hg)) fun q ↦ by simp only [Function.comp_apply]
    have hcR : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ rbColR q.1.1.2 q.1.2)
        (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
      poly_of_eq (poly_rbColR.comp (hE.prod hg)) fun q ↦ by simp only [Function.comp_apply]
    have hact : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ rbIsActiveLeg q.1.1.2 q.2)
        (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encBool :=
      poly_of_eq (poly_rbIsActiveLeg.comp (hE.prod hc)) fun q ↦ by simp only [Function.comp_apply]
    exact bool_and' (bool_and' (unary_lt' hcL hc) (unary_le' hc hcR)) hact
  refine flatMapWithInput hcols ?_
  have hE : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ q.1.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encEdgeList :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hm : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ q.1.1.2.length)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    (length_list (encPair encUnary encUnary)).comp hE
  have hg : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ q.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hc : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ q.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary := snd _ _
  have hr' : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ q.2 % q.1.1.2.length)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    unary_mod' hc hm
  have hcs : ComputableInPolyTime (fun q : ArgNE × ℕ ↦
      rbLegChimneys q.1.1.2 q.2 (q.2 % q.1.1.2.length))
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) (encList encUnary) :=
    poly_of_eq (poly_rbLegChimneys.comp ((hE.prod hc).prod hr'))
      fun q ↦ by simp only [Function.comp_apply]
  have hcrosses : ComputableInPolyTime (fun q : ArgNE × ℕ ↦
      ((rbLegChimneys q.1.1.2 q.2 (q.2 % q.1.1.2.length)).filter fun f ↦ decide (f < q.1.2)).flatMap
        fun f ↦ rbBarCrossBlock q.1.1.2.length q.2 f q.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encRBTagList := by
    refine flatMapWithInput (filterWithInput hcs (unary_lt' (snd _ _) (hg.comp (fst _ _)))) ?_
    exact poly_of_eq (poly_rbBarCrossBlock.comp
      ((((hm.comp (fst _ _)).prod (hc.comp (fst _ _))).prod (snd _ _)).prod (hg.comp (fst _ _))))
      fun s ↦ by simp only [Function.comp_apply]
  have hcR2 : ComputableInPolyTime (fun q : ArgNE × ℕ ↦ rbColR q.1.1.2 q.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    poly_of_eq (poly_rbColR.comp (hE.prod hg)) fun q ↦ by simp only [Function.comp_apply]
  have hdetour : ComputableInPolyTime (fun q : ArgNE × ℕ ↦
      if (decide (q.2 < rbColR q.1.1.2 q.1.2) && decide (q.1.2 < q.2 % q.1.1.2.length)) = true
      then rbBarDetourBlock q.1.1.2.length q.2 q.1.2 else [])
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encRBTagList :=
    poly_iteBool
      (bool_and' (unary_lt' hc hcR2) (unary_lt' hg hr'))
      (poly_of_eq (poly_rbBarDetourBlock.comp ((hm.prod hc).prod hg))
        fun q ↦ by simp only [Function.comp_apply])
      (const [])
  exact poly_of_eq (listAppend' hcrosses hdetour) fun q ↦ by dsimp only

private theorem poly_rbEdgeInternals :
    ComputableInPolyTime (fun p : ArgNE ↦ rbEdgeInternals p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdgeList) encUnary) encRBTagList := by
  have hE : ComputableInPolyTime (fun p : ArgNE ↦ p.1.2)
      (encPair (encPair encUnary encEdgeList) encUnary) encEdgeList :=
    (snd _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : ArgNE ↦ p.2)
      (encPair (encPair encUnary encEdgeList) encUnary) encUnary := snd _ _
  have hL : ComputableInPolyTime (fun p : ArgNE ↦ rbLegUpPts p.1.2 (rbColL p.1.2 p.2) p.2)
      (encPair (encPair encUnary encEdgeList) encUnary) encRBTagList :=
    poly_of_eq (poly_rbLegUpPts.comp ((hE.prod (poly_rbColL.comp (hE.prod hr))).prod hr))
      fun p ↦ by simp only [Function.comp_apply]
  have hR : ComputableInPolyTime (fun p : ArgNE ↦ (rbLegUpPts p.1.2 (rbColR p.1.2 p.2) p.2).reverse)
      (encPair (encPair encUnary encEdgeList) encUnary) encRBTagList :=
    poly_of_eq ((listReverse encRBTag).comp
      (poly_rbLegUpPts.comp ((hE.prod (poly_rbColR.comp (hE.prod hr))).prod hr)))
      fun p ↦ by simp only [Function.comp_apply]
  exact poly_of_eq (listAppend' (listAppend' hL poly_rbBarMidPts) hR)
    fun p ↦ by rw [rbEdgeInternals]

private theorem poly_rbAllInternals :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ rbAllInternals p.1 p.2)
      (encPair encUnary encEdgeList) encRBTagList :=
  poly_of_eq
    (flatMapWithInput (range.comp ((length_list (encPair encUnary encUnary)).comp (snd _ _)))
      poly_rbEdgeInternals)
    fun p ↦ by rw [rbAllInternals]; rfl

private theorem poly_rbEdgeOffset :
    ComputableInPolyTime (fun p : ArgNE ↦ rbEdgeOffset p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdgeList) encUnary) encUnary := by
  have hn : ComputableInPolyTime (fun p : ArgNE ↦ p.1.1)
      (encPair (encPair encUnary encEdgeList) encUnary) encUnary :=
    (fst _ _).comp (fst _ _)
  have hflat : ComputableInPolyTime
      (fun p : ArgNE ↦ (List.range p.2).flatMap (rbEdgeInternals p.1.1 p.1.2))
      (encPair (encPair encUnary encEdgeList) encUnary) encRBTagList :=
    flatMapWithInput (range.comp (snd _ _))
      (poly_of_eq (poly_rbEdgeInternals.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))
        fun q ↦ by simp only [Function.comp_apply])
  exact poly_of_eq (unary_add' hn ((length_list encRBTag).comp hflat))
    fun p ↦ by rw [rbEdgeOffset]; rfl

private theorem poly_rbSubEdges :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ rbSubEdges p.1 p.2)
      (encPair encUnary encEdgeList) encEdgeList := by
  unfold rbSubEdges rbPathVertId
  refine flatMapWithInput
    (range.comp ((length_list (encPair encUnary encUnary)).comp (snd _ _))) ?_
  have hlen : ComputableInPolyTime (fun q : ArgNE ↦ (rbEdgeInternals q.1.1 q.1.2 q.2).length)
      (encPair (encPair encUnary encEdgeList) encUnary) encUnary :=
    (length_list encRBTag).comp poly_rbEdgeInternals
  refine mapWithInput (range.comp (unary_add' hlen (const 1))) ?_
  have hlen3 : ComputableInPolyTime (fun s : ArgNE × ℕ ↦
      (rbEdgeInternals s.1.1.1 s.1.1.2 s.1.2).length)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    hlen.comp (fst _ _)
  have hoff3 : ComputableInPolyTime (fun s : ArgNE × ℕ ↦ rbEdgeOffset s.1.1.1 s.1.1.2 s.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    poly_rbEdgeOffset.comp (fst _ _)
  have hE3 : ComputableInPolyTime (fun s : ArgNE × ℕ ↦ s.1.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encEdgeList :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hr3 : ComputableInPolyTime (fun s : ArgNE × ℕ ↦ s.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hu3 : ComputableInPolyTime (fun s : ArgNE × ℕ ↦ (s.1.1.2.getD s.1.2 (0, 0)).1)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    (fst _ _).comp (listGetDWithInput hE3 hr3 (0, 0))
  have hv3 : ComputableInPolyTime (fun s : ArgNE × ℕ ↦ (s.1.1.2.getD s.1.2 (0, 0)).2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    (snd _ _).comp (listGetDWithInput hE3 hr3 (0, 0))
  have hk : ComputableInPolyTime (fun s : ArgNE × ℕ ↦ s.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary := snd _ _
  have mkVert : ∀ {f : ArgNE × ℕ → ℕ},
      ComputableInPolyTime f
        (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary →
      ComputableInPolyTime (fun s : ArgNE × ℕ ↦
        let len := (rbEdgeInternals s.1.1.1 s.1.1.2 s.1.2).length
        if f s == 0 then (s.1.1.2.getD s.1.2 (0, 0)).1
        else if f s == len + 1 then (s.1.1.2.getD s.1.2 (0, 0)).2
        else rbEdgeOffset s.1.1.1 s.1.1.2 s.1.2 + (f s - 1))
        (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    fun {f} hf ↦
      poly_iteBool (unary_beq' hf (const 0)) hu3
        (poly_iteBool (unary_beq' hf (unary_add' hlen3 (const 1))) hv3
          (unary_add' hoff3 (unary_sub' hf (const 1))))
  exact (mkVert hk).prod (mkVert (unary_add' hk (const 1)))

private theorem poly_rbFindVert :
    ComputableInPolyTime
      (fun p : ArgFind ↦ rbFindVert p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary) encUnary := by
  unfold rbFindVert
  have hn : ComputableInPolyTime (fun p : ArgFind ↦ p.1.1.1)
      (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary) encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hL0 : ComputableInPolyTime (fun p : ArgFind ↦ p.1.1.2)
      (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary) encRBTagList :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hfilt : ComputableInPolyTime (fun p : ArgFind ↦
      (List.range p.1.1.2.length).filter fun i ↦
        p.1.1.2.getD i ((0, 0), false) == ((p.1.2, p.2), false))
      (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary)
      (encList encUnary) := by
    refine filterWithInput (range.comp ((length_list encRBTag).comp hL0)) ?_
    have hL : ComputableInPolyTime (fun q : ArgFind × ℕ ↦ q.1.1.1.2)
        (encPair (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary) encUnary)
        encRBTagList := hL0.comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : ArgFind × ℕ ↦ q.2)
        (encPair (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary) encUnary)
        encUnary := snd _ _
    have hget : ComputableInPolyTime (fun q : ArgFind × ℕ ↦ q.1.1.1.2.getD q.2 ((0, 0), false))
        (encPair (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary) encUnary)
        encRBTag := listGetDWithInput hL hi ((0, 0), false)
    have hgx := (fst _ _).comp ((fst _ _).comp hget)
    have hgd := (snd _ _).comp ((fst _ _).comp hget)
    have hgb := (snd _ _).comp hget
    have hx : ComputableInPolyTime (fun q : ArgFind × ℕ ↦ q.1.1.2)
        (encPair (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary) encUnary)
        encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hd : ComputableInPolyTime (fun q : ArgFind × ℕ ↦ q.1.2)
        (encPair (encPair (encPair (encPair encUnary encRBTagList) encUnary) encUnary) encUnary)
        encUnary := (snd _ _).comp (fst _ _)
    have heq : ∀ (t : RBTag) (x d : ℕ),
        (t == ((x, d), false)) = (t.1.1 == x && t.1.2 == d && !t.2) := by
      rintro ⟨⟨a, b⟩, ⟨⟩ | ⟨⟩⟩ x d <;> simp [BEq.beq]
    simp only [heq]
    exact bool_and' (bool_and' (unary_beq' hgx hx) (unary_beq' hgd hd)) (bool_not.comp hgb)
  exact unary_add' hn (listGetDWithInput hfilt (const 0) 0)

private theorem poly_rbCrossingTriples :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ rbCrossingTriples p.1 p.2)
      (encPair encUnary encEdgeList) (encList (encPair (encPair encUnary encUnary) encUnary)) := by
  refine poly_of_eq ?_ fun p ↦ (rbCrossingTriples.eq_def p.1 p.2).symm
  have hn0 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ p.1)
      (encPair encUnary encEdgeList) encUnary := fst _ _
  have hE0 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ p.2)
      (encPair encUnary encEdgeList) encEdgeList := snd _ _
  have hm0 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ p.2.length)
      (encPair encUnary encEdgeList) encUnary :=
    (length_list (encPair encUnary encUnary)).comp hE0
  have hact : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦
      (List.range (2 * p.2.length * p.1)).filter (rbIsActiveLeg p.2))
      (encPair encUnary encEdgeList) (encList encUnary) :=
    filterWithInput (range.comp (unary_mul' (unary_mul' (const 2) hm0) hn0))
      (poly_rbIsActiveLeg.comp ((hE0.comp (fst _ _)).prod (snd _ _)))
  refine flatMapWithInput hact ?_
  have hE2 : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.2)
      (encPair (encPair encUnary encEdgeList) encUnary) encEdgeList :=
    hE0.comp (fst _ _)
  have hm2 : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.2.length)
      (encPair (encPair encUnary encEdgeList) encUnary) encUnary :=
    hm0.comp (fst _ _)
  have hc2 : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.2)
      (encPair (encPair encUnary encEdgeList) encUnary) encUnary := snd _ _
  have hcs : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦
      rbLegChimneys q.1.2 q.2 (q.2 % q.1.2.length))
      (encPair (encPair encUnary encEdgeList) encUnary) (encList encUnary) :=
    poly_of_eq (poly_rbLegChimneys.comp ((hE2.prod hc2).prod (unary_mod' hc2 hm2)))
      fun q ↦ by simp only [Function.comp_apply]
  refine flatMapWithInput hcs ?_
  have hE3 : ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ s.1.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encEdgeList :=
    hE2.comp (fst _ _)
  have hm3 : ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ s.1.1.2.length)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    hm2.comp (fst _ _)
  have hc3 : ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ s.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary :=
    hc2.comp (fst _ _)
  have hf3 : ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ s.2)
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary := snd _ _
  have hgList : ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦
      (List.range s.1.1.2.length).filter fun g ↦
        decide (s.2 < g) && decide (rbColL s.1.1.2 g < s.1.2) &&
        decide (s.1.2 ≤ rbColR s.1.1.2 g))
      (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary)
      (encList encUnary) := by
    refine filterWithInput (range.comp hm3) ?_
    have hE4 := hE3.comp (fst _ encUnary)
    have hc4 := hc3.comp (fst _ encUnary)
    have hf4 := hf3.comp (fst _ encUnary)
    have hg4 : ComputableInPolyTime (fun t : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ t.2)
        (encPair (encPair (encPair (encPair encUnary encEdgeList) encUnary) encUnary) encUnary)
        encUnary := snd _ _
    exact bool_and' (bool_and' (unary_lt' hf4 hg4)
      (unary_lt' (poly_rbColL.comp (hE4.prod hg4)) hc4))
      (unary_le' hc4 (poly_rbColR.comp (hE4.prod hg4)))
  refine mapWithInput hgList ?_
  exact ((hc3.comp (fst _ encUnary)).prod (hf3.comp (fst _ encUnary))).prod (snd _ _)

private theorem poly_rbCrossings :
    ComputableInPolyTime
      (fun p : ArgCr ↦ rbCrossings p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdgeList) encRBTagList)
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) := by
  refine poly_of_eq ?_ fun p ↦ (rbCrossings.eq_def p.1.1 p.1.2 p.2).symm
  refine flatMapWithInput (poly_rbCrossingTriples.comp (fst _ _)) ?_
  refine poly_of_eq ?_ fun q ↦
    (rbTripleCrossings.eq_def q.1.1.1 q.1.1.2.length q.1.2 q.2).symm
  unfold rbXBase rbWidth rbDBar
  have hn : ComputableInPolyTime (fun q : ArgCr2 ↦ q.1.1.1)
      (encPair (encPair (encPair encUnary encEdgeList) encRBTagList)
        (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hL : ComputableInPolyTime (fun q : ArgCr2 ↦ q.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encRBTagList)
        (encPair (encPair encUnary encUnary) encUnary)) encRBTagList :=
    (snd _ _).comp (fst _ _)
  have hbase := hn.prod hL
  have hm : ComputableInPolyTime (fun q : ArgCr2 ↦ q.1.1.2.length)
      (encPair (encPair (encPair encUnary encEdgeList) encRBTagList)
        (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    (length_list (encPair encUnary encUnary)).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hc : ComputableInPolyTime (fun q : ArgCr2 ↦ q.2.1.1)
      (encPair (encPair (encPair encUnary encEdgeList) encRBTagList)
        (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hf : ComputableInPolyTime (fun q : ArgCr2 ↦ q.2.1.2)
      (encPair (encPair (encPair encUnary encEdgeList) encRBTagList)
        (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hg : ComputableInPolyTime (fun q : ArgCr2 ↦ q.2.2)
      (encPair (encPair (encPair encUnary encEdgeList) encRBTagList)
        (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    (snd _ _).comp (snd _ _)
  have hdg := unary_mul' (const 100) (unary_sub' hm hg)
  have hx0 := unary_add'
    (unary_mul' hc (unary_mul' (const 100) (unary_add' hm (const 1))))
    (unary_mul' (const 100) (unary_add' hf (const 1)))
  have mkCr : ∀ (off : ℕ), ComputableInPolyTime (fun q : ArgCr2 ↦
      let xw := q.2.1.1 * (100 * (q.1.1.2.length + 1)) + 100 * (q.2.1.2 + 1) + off
      let dg := 100 * (q.1.1.2.length - q.2.2)
      ((rbFindVert q.1.1.1 q.1.2 xw (dg - 4), rbFindVert q.1.1.1 q.1.2 xw (dg + 4)),
       (rbFindVert q.1.1.1 q.1.2 (xw + 4) dg, rbFindVert q.1.1.1 q.1.2 (xw - 4) dg)))
      (encPair (encPair (encPair encUnary encEdgeList) encRBTagList)
        (encPair (encPair encUnary encUnary) encUnary))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) := fun off ↦ by
    have hxw := unary_add' hx0 (const off)
    have hv1 := poly_rbFindVert.comp ((hbase.prod hxw).prod (unary_sub' hdg (const 4)))
    have hv2 := poly_rbFindVert.comp ((hbase.prod hxw).prod (unary_add' hdg (const 4)))
    have hv3 := poly_rbFindVert.comp ((hbase.prod (unary_add' hxw (const 4))).prod hdg)
    have hv4 := poly_rbFindVert.comp ((hbase.prod (unary_sub' hxw (const 4))).prod hdg)
    exact poly_of_eq ((hv1.prod hv2).prod (hv3.prod hv4)) fun q ↦ by
      simp only [Function.comp_apply]
  have c0 := mkCr 0
  have c2 := mkCr 32
  have c1 := mkCr 16
  have c3 := mkCr 48
  simp only [add_zero] at c0
  exact cons' c0 (cons' c2 (cons' c1 (cons' c3 (const []))))

/-- `ringBlowupTable` is polynomial-time computable under the canonical graph encodings. -/
theorem computableInPolyTime_ringBlowupTable :
    ComputableInPolyTime ringBlowupTable encUnweightedGraph encSignedGraph := by
  have hE := computableInPolyTime_edgeListRaw
  have hn : ComputableInPolyTime (fun A : UnweightedGraph ↦ A.length)
      encUnweightedGraph encUnary :=
    length_list (encList encBool)
  have hnE : ComputableInPolyTime (fun A : UnweightedGraph ↦ (A.length, edgeListRaw A))
      encUnweightedGraph (encPair encUnary encEdgeList) := hn.prod hE
  have hempty : ComputableInPolyTime (fun A : UnweightedGraph ↦ (edgeListRaw A).isEmpty)
      encUnweightedGraph encBool :=
    (listIsEmpty (encA := encPair encUnary encUnary) (encL := encEdgeList)).comp hE
  have hzero : ComputableInPolyTime
      (fun A : UnweightedGraph ↦
        (List.range A.length).map fun _ ↦ (List.range A.length).map fun _ ↦ (0 : ℤ))
      encUnweightedGraph encSignedGraph := by
    refine mapWithInput (range.comp hn) ?_
    refine mapWithInput (range.comp (hn.comp (fst _ _))) (const (0 : ℤ))
  have hall : ComputableInPolyTime
      (fun A : UnweightedGraph ↦ rbAllInternals A.length (edgeListRaw A))
      encUnweightedGraph encRBTagList :=
    poly_of_eq (poly_rbAllInternals.comp hnE) fun A ↦ by simp only [Function.comp_apply]
  have hsub : ComputableInPolyTime
      (fun A : UnweightedGraph ↦ rbSubEdges A.length (edgeListRaw A))
      encUnweightedGraph encEdgeList :=
    poly_of_eq (poly_rbSubEdges.comp hnE) fun A ↦ by simp only [Function.comp_apply]
  have hcr : ComputableInPolyTime
      (fun A : UnweightedGraph ↦
        rbCrossings A.length (edgeListRaw A) (rbAllInternals A.length (edgeListRaw A)))
      encUnweightedGraph
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) :=
    poly_of_eq (poly_rbCrossings.comp (hnE.prod hall)) fun A ↦ by
      simp only [Function.comp_apply]
  have hV : ComputableInPolyTime
      (fun A : UnweightedGraph ↦ A.length + (rbAllInternals A.length (edgeListRaw A)).length)
      encUnweightedGraph encUnary :=
    unary_add' hn ((length_list encRBTag).comp hall)
  have hmain : ComputableInPolyTime
      (fun A : UnweightedGraph ↦
        buildSignedTable (A.length + (rbAllInternals A.length (edgeListRaw A)).length)
          (rbSubEdges A.length (edgeListRaw A))
          (rbCrossings A.length (edgeListRaw A) (rbAllInternals A.length (edgeListRaw A))))
      encUnweightedGraph encSignedGraph :=
    poly_of_eq (computableInPolyTime_buildSignedTable.comp ((hV.prod hsub).prod hcr))
      fun A ↦ by simp only [Function.comp_apply]
  exact poly_of_eq (poly_iteBool hempty hzero hmain) fun A ↦ by rw [ringBlowupTable]

end PolyTimeLayout

end Papers.arxiv_2108_12879
