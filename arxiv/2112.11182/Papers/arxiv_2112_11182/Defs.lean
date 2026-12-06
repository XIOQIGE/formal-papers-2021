module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Kellison, "A Machine-Checked Direct
   Proof of the Steiner-Lehmus Theorem", arXiv:2112.11182, https://arxiv.org/abs/2112.11182.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Defs

/-!
# Constructive Logic, Primitives, and Axioms for Euclidean Plane Geometry

This module formalizes Sections 2, 3, and 4 of Ariel Kellison,
*"A Machine-Checked Direct Proof of the Steiner-Lehmus Theorem"* (`arXiv:2112.11182`).

Every declaration in this module and the subsequent axiomatic geometry modules is proved
constructively without classical choice (`Classical.choice`) or excluded middle, matching the
constructive type-theoretic foundation of the source paper.

## Main definitions

* `Stable`, `DecidableProp`: stability (`¬¬P → P`) and decidability (`P ∨ ¬P`) of propositions
  (Definitions `def:stable`, `def:decidable`).
* `Segment`: ordered pairs of points (`Point × Point`, Section `sec:seg-and-apart`).
* `ConstructiveGeoSpace`: atomic strict length ordering `segGt` (`ab > cd`) and plane orientation
  `left` (`Left(a, bc)`).
* Derived constructive geometric relations (Section `sec:relations`):
  `ptApart` (`#`), `segApart`, `segGe` (`≥`), `ptSegApart`, `ptEquiv` (`≡`), `col`, `bet` (`B`),
  `sbet` (`SB`), `segCong` (`≅`), `out`, `angleCong` (`≅_a`), `angleSum`, `angleLt` (`<_a`),
  and `parallel` (`∥`).
* `ConstructiveEuclideanPlane`: Axioms U1–U13 and Construction Postulates C1–C5
  (Section `sec:axioms`).

## Main results

* `not_stable`: every negated proposition is stable (`thm:negstable`).
* `not_not_em`: double negation of excluded middle (`main.tex:109`).
* Stability lemmas for `segGe`, `ptEquiv`, `col`, `bet`, `segCong`, and `parallel`.
-/

public section

namespace Papers.arxiv_2112_11182

universe u

/-! ### Section 2: Constructive Proof, Stability, and Decidability -/

/-- A proposition `P` is stable if double negation elimination `¬¬P → P` holds
(`main.tex`, `def:stable`). -/
@[expose] def Stable (P : Prop) : Prop :=
  ¬¬P → P

/-- Every negative proposition is stable (`main.tex`, `thm:negstable`). -/
theorem not_stable (P : Prop) : Stable (¬P) :=
  fun h hp ↦ h (fun hn ↦ hn hp)

/-- The double negation of the law of excluded middle holds constructively
(`main.tex:109-111`). -/
theorem not_not_em (P : Prop) : ¬¬(P ∨ ¬P) :=
  fun h ↦ h (Or.inr (fun hp ↦ h (Or.inl hp)))

/-- A proposition `P` is decidable (in `Prop`) if `P ∨ ¬P` holds (`main.tex`, `def:decidable`). -/
@[expose] def DecidableProp (P : Prop) : Prop :=
  P ∨ ¬P

/-- `False` is stable. -/
theorem false_stable : Stable False :=
  fun h ↦ h id

/-- A double negation `¬¬P` is stable. -/
theorem not_not_stable (P : Prop) : Stable (¬¬P) :=
  not_stable (¬P)

/-- Conjunction of stable propositions is stable. -/
theorem Stable.and {P Q : Prop} (hP : Stable P) (hQ : Stable Q) : Stable (P ∧ Q) :=
  fun h ↦ ⟨hP (fun hn ↦ h (fun hpq ↦ hn hpq.1)), hQ (fun hn ↦ h (fun hpq ↦ hn hpq.2))⟩

/-- Implication into a stable proposition is stable. -/
theorem Stable.imp {P Q : Prop} (hQ : Stable Q) : Stable (P → Q) :=
  fun h hp ↦ hQ (fun hnq ↦ h (fun hpq ↦ hnq (hpq hp)))

/-- Constructive case distinction when proving a stable proposition (`main.tex:112`). -/
theorem Stable.by_cases {Q : Prop} (hQ : Stable Q) (P : Prop) (hpos : P → Q)
    (hneg : ¬P → Q) : Q :=
  hQ (fun hnq ↦ not_not_em P (fun h ↦ h.elim (fun hp ↦ hnq (hpos hp)) (fun hnp ↦ hnq (hneg hnp))))

/-- Eliminate a double negation `¬¬P` when proving a stable proposition `Q`. -/
theorem Stable.dne_elim {P Q : Prop} (hQ : Stable Q) (hP : ¬¬P) (f : P → Q) : Q :=
  hQ (fun hnq ↦ hP (fun hp ↦ hnq (f hp)))

/-- Eliminate `¬(¬P₁ ∧ ¬P₂)` when proving a stable proposition `Q`. -/
theorem Stable.not_and_not_elim {P₁ P₂ Q : Prop} (hQ : Stable Q)
    (h : ¬(¬P₁ ∧ ¬P₂)) (f₁ : P₁ → Q) (f₂ : P₂ → Q) : Q :=
  hQ (fun hnq ↦ h ⟨fun h1 ↦ hnq (f₁ h1), fun h2 ↦ hnq (f₂ h2)⟩)

/-- Constructive De Morgan helper: `¬(¬P ∧ ¬Q) → ¬¬(P ∨ Q)`. -/
theorem not_not_or_of_not_and_not {P Q : Prop} (h : ¬(¬P ∧ ¬Q)) : ¬¬(P ∨ Q) :=
  fun hn ↦ h ⟨fun hp ↦ hn (Or.inl hp), fun hq ↦ hn (Or.inr hq)⟩

/-! ### Section 3: Constructive Geometric Primitives and Relations -/

/-- A segment is a pair of points (`main.tex`, Section `sec:seg-and-apart`). -/
abbrev Segment (Point : Type u) : Type u :=
  Point × Point

/-- Primitive signature of constructive plane geometry: an atomic quaternary strict ordering
on segment lengths (`ab > cd`) and an atomic ternary plane orientation (`Left(a, bc)`)
(`main.tex`, Section `sec:relations`). -/
class ConstructiveGeoSpace (Point : Type u) where
  /-- Atomic quaternary strict greater-than relation set on segment lengths (`ab > cd`). -/
  segGtSet : Set (Point × Point × Point × Point)
  /-- Atomic ternary plane orientation relation set (`Left(a, bc)`). -/
  leftSet : Set (Point × Point × Point)

namespace ConstructiveGeoSpace

/-- Atomic quaternary strict greater-than relation on segment lengths (`ab > cd`). -/
@[expose] def segGt {Point : Type u} [ConstructiveGeoSpace Point]
    (a b c d : Point) : Prop :=
  (a, b, c, d) ∈ ConstructiveGeoSpace.segGtSet

/-- Atomic ternary plane orientation relation (`Left(a, bc)`). -/
@[expose] def left {Point : Type u} [ConstructiveGeoSpace Point]
    (a b c : Point) : Prop :=
  (a, b, c) ∈ ConstructiveGeoSpace.leftSet

end ConstructiveGeoSpace

section Relations

variable {Point : Type u} [ConstructiveGeoSpace Point]

/-- Segment-pair view of the atomic strict length ordering (`main.tex:132-138, 158`). -/
@[expose] def segGtPair (s₁ s₂ : Segment Point) : Prop :=
  ConstructiveGeoSpace.segGt s₁.1 s₁.2 s₂.1 s₂.2

/-- Segment-pair view of the atomic leftness relation (`main.tex:132-138, 171`). -/
@[expose] def leftSeg (a : Point) (s : Segment Point) : Prop :=
  ConstructiveGeoSpace.left a s.1 s.2

/-- Apartness of points: `a # b := ab > aa` (`main.tex`, `def:papart`). -/
@[expose] def ptApart (a b : Point) : Prop :=
  ConstructiveGeoSpace.segGt a b a a

/-- Apartness of segment lengths: `ab # cd := ab > cd ∨ cd > ab` (`main.tex`, `def:lenapart`). -/
@[expose] def segApart (a b c d : Point) : Prop :=
  ConstructiveGeoSpace.segGt a b c d ∨ ConstructiveGeoSpace.segGt c d a b

/-- Non-strict order of segment lengths: `ab ≥ cd := ¬ (cd > ab)`
(`main.tex`, `def: non-strict order`). -/
@[expose] def segGe (a b c d : Point) : Prop :=
  ¬ConstructiveGeoSpace.segGt c d a b

/-- Apartness of a point and a segment: `a # bc := Left(a, bc) ∨ Left(a, cb)`
(`main.tex`, `def:lsep`). -/
@[expose] def ptSegApart (a b c : Point) : Prop :=
  ConstructiveGeoSpace.left a b c ∨ ConstructiveGeoSpace.left a c b

/-- Equivalence on points: `a ≡ b := ¬ (a # b)` (`main.tex`, `def:eq`). -/
@[expose] def ptEquiv (a b : Point) : Prop :=
  ¬ptApart a b

/-- Collinearity: `Col(abc) := ¬ (a # bc)` (`main.tex`, `def:col`). -/
@[expose] def col (a b c : Point) : Prop :=
  ¬ptSegApart a b c

/-- Non-strict betweenness: `B(abc) := Col(abc) ∧ ac ≥ ab ∧ ac ≥ bc`
(`main.tex`, `def:bet`). -/
@[expose] def bet (a b c : Point) : Prop :=
  col a b c ∧ segGe a c a b ∧ segGe a c b c

/-- Strict betweenness: `SB(abc) := B(abc) ∧ a # b ∧ b # c` (`main.tex:203-204`). -/
@[expose] def sbet (a b c : Point) : Prop :=
  bet a b c ∧ ptApart a b ∧ ptApart b c

/-- Congruence of segments: `ab ≅ cd := ¬ (ab # cd)` (`main.tex`, `def:cong`). -/
@[expose] def segCong (a b c d : Point) : Prop :=
  ¬segApart a b c d

/-- Ray-sameness (`out`): `out(p, ab) := p # a ∧ p # b ∧ ¬ (¬ B(pab) ∧ ¬ B(pba))`
(`main.tex`, `def:out`). -/
@[expose] def out (p a b : Point) : Prop :=
  ptApart p a ∧ ptApart p b ∧ ¬(¬bet p a b ∧ ¬bet p b a)

/-- Congruence of angles (`main.tex`, `def:anglecong`). -/
@[expose] def angleCong (a b c x y z : Point) : Prop :=
  ptApart a b ∧ ptApart b c ∧ ptApart x y ∧ ptApart y z ∧
    ∃ a' c' x' z' : Point,
      bet b a a' ∧ bet b c c' ∧ bet y x x' ∧ bet y z z' ∧
      segCong b a' y x' ∧ segCong b c' y z' ∧ segCong a' c' x' z'

/-- Sum of two angles: `abc + xyz = def` (`main.tex`, `def:anglesum`). -/
@[expose] def angleSum (a b c x y z d e f : Point) : Prop :=
  ∃ p p' d' f' : Point,
    angleCong a b c d e p ∧ angleCong f e p x y z ∧
    bet e p' p ∧ out e d d' ∧ out e f f' ∧ sbet d' p' f'

/-- Strict angle inequality: `abc <_a xyz` (`main.tex`, `def:angleineq`). -/
@[expose] def angleLt (a b c x y z : Point) : Prop :=
  ¬out y x z ∧
    ∃ p p' x' z' : Point,
      angleCong a b c x y p ∧
      bet y p' p ∧ out y x x' ∧ out y z z' ∧
      ¬bet x y p ∧ bet x' p' z' ∧ ptApart p' z'

/-- Parallel segments: `ab ∥ cd` (`main.tex:270-274`). -/
@[expose] def parallel (a b c d : Point) : Prop :=
  ptApart a b ∧ ptApart c d ∧
    ¬∃ x y : Point,
      col x a b ∧ col y a b ∧
      ConstructiveGeoSpace.left x c d ∧ ConstructiveGeoSpace.left y d c

/-! #### Basic stability properties of negative geometric relations -/

/-- Non-strict segment order `ab ≥ cd` is stable. -/
theorem segGe_stable (a b c d : Point) : Stable (segGe a b c d) :=
  not_stable _

/-- Point equivalence `a ≡ b` is stable. -/
theorem ptEquiv_stable (a b : Point) : Stable (ptEquiv a b) :=
  not_stable _

/-- Collinearity `Col(abc)` is stable. -/
theorem col_stable (a b c : Point) : Stable (col a b c) :=
  not_stable _

/-- Non-strict betweenness `B(abc)` is stable. -/
theorem bet_stable (a b c : Point) : Stable (bet a b c) :=
  (col_stable a b c).and ((segGe_stable a c a b).and (segGe_stable a c b c))

/-- Segment congruence `ab ≅ cd` is stable. -/
theorem segCong_stable (a b c d : Point) : Stable (segCong a b c d) :=
  not_stable _

/-- Segment congruence `ab ≅ cd` is equivalent to mutual non-strict order. -/
theorem segCong_iff_ge (a b c d : Point) :
    segCong a b c d ↔ segGe a b c d ∧ segGe c d a b :=
  ⟨fun h ↦ ⟨fun hgt ↦ h (Or.inr hgt), fun hgt ↦ h (Or.inl hgt)⟩,
   fun ⟨h1, h2⟩ h ↦ h.elim h2 h1⟩

end Relations

/-! ### Section 4: Construction Postulates and Axioms -/

open ConstructiveGeoSpace in
/-- Constructive Euclidean plane geometry satisfying the universally quantified Axioms U1–U13
and Construction Postulates C1–C5 (`main.tex`, Section `sec:axioms`). -/
class ConstructiveEuclideanPlane (Point : Type u) extends ConstructiveGeoSpace Point where
  /-- Axiom U1 (`ax:genull`): every segment has length at least a null segment. -/
  axU1 : ∀ a b c : Point, segGe b c a a
  /-- Axiom U2 (`main.tex:289`): strict segment order implies non-strict order. -/
  axU2 : ∀ a b c d : Point, segGt a b c d → segGe a b c d
  /-- Axiom U3 (`ax:gt-to-sep`): `ba > ac → b # c`. -/
  axU3 : ∀ a b c : Point, segGt b a a c → ptApart b c
  /-- Axiom U4 (`ax:gt-trans`): `ab > cd → cd ≥ ef → ab > ef`. -/
  axU4 : ∀ a b c d e f : Point, segGt a b c d → segGe c d e f → segGt a b e f
  /-- Axiom U5 (`ax:ge-trans`): `ab ≥ cd → cd > ef → ab > ef`. -/
  axU5 : ∀ a b c d e f : Point, segGe a b c d → segGt c d e f → segGt a b e f
  /-- Axiom U6 (`ax:bet-to-gt`): `B(abc) → b # c → ac > ab`. -/
  axU6 : ∀ a b c : Point, bet a b c → ptApart b c → segGt a c a b
  /-- Axiom U7 (`ax:leftcycle`): cyclic symmetry of `Left`. -/
  axU7 : ∀ a b c : Point, left a b c → left b c a
  /-- Axiom U8 (`ax:lefttosep`): `Left(a, bc) → b # c`. -/
  axU8 : ∀ a b c : Point, left a b c → ptApart b c
  /-- Axiom U9 (`ax:last`): inner transitivity of betweenness. -/
  axU9 : ∀ a b c d : Point, bet a b d → bet b c d → bet a b c
  /-- Axiom U10 (`ax:5seg`): constructive Tarski Five-Segment axiom. -/
  axU10 : ∀ a b c d w x y z : Point,
    ptApart a b → bet a b c → bet w x y →
    segCong a b w x → segCong b c x y → segCong a d w z → segCong b d x z →
    segCong c d y z
  /-- Axiom U11 (`main.tex:331`): constructive Upper Dimension axiom. -/
  axU11 : ∀ a b c x y : Point,
    segCong a x a y → segCong b x b y → segCong c x c y → ptApart x y → col a b c
  /-- Axiom U12 (`ax:leftconvex`): convexity of the left half-plane. -/
  axU12 : ∀ a b x y z : Point, left x a b → left y a b → bet x z y → left z a b
  /-- Axiom U13 (`ax:colinearlsep`): collinearity preserves apartness from a line. -/
  axU13 : ∀ a b c y : Point, ptSegApart a b c → ptApart y b → col y a b → ptSegApart y b c
  /-- Axiom C1 (`ax:co-trans`): cotransitivity of point apartness. -/
  axC1 : ∀ a b c : Point, ptApart a b → ptApart a c ∨ ptApart b c
  /-- Axiom C2 (`ax:planesep`): plane separation. -/
  axC2 : ∀ a b u v : Point, left u a b → left v b a → ∃ x : Point, col a b x ∧ bet u x v
  /-- Axiom C3 (`ax:nontriv`): non-triviality (existence of two apart points). -/
  axC3 : ∃ a b : Point, ptApart a b
  /-- Axiom C4 (`ax:SC`): straightedge-compass intersection construction. -/
  axC4 : ∀ a b c d : Point, ptApart a b → bet c b d →
    ∃ u : Point, segCong c u c d ∧ bet a b u ∧ (ptApart b d → ptApart b u)
  /-- Axiom C5 (`ax:CC`): compass-compass circle intersection construction. -/
  axC5 : ∀ a b c d : Point, ptApart a c →
    (∃ p q : Point,
      segCong a b a p ∧ segGt c d c p ∧ segCong c d c q ∧ segGt a b a q) →
    ∃ u : Point, segCong a b a u ∧ segCong c d c u ∧ left u a c

end Papers.arxiv_2112_11182

end
