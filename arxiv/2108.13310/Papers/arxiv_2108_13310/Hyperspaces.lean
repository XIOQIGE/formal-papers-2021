module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Hyperspaces and Function Graphs
in Digital Topology", arXiv:2108.13310 (submitted 2021-08-30, updated 2023-02-06),
https://arxiv.org/abs/2108.13310. Original paper copyright (c) 2021 Laurence Boxer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.DigitalTopology.Hyperspace

/-!
# Digital-Image Hyperspaces, Connected Interval Hyperspaces, and Hyperspace Cardinalities

Formalization of Section 3 (Hyperspaces) and Section 4 (Cardinality) of Laurence Boxer,
*Hyperspaces and Function Graphs in Digital Topology* (`arXiv:2108.13310`, updated 2023-02-06,
`main.tex`, lines 375–457):

1. **Hyperspaces of digital images**: ergonomic projections `SimpleGraph.DigitalImage.hyperspace`
   for $(2^X, \kappa')$ and `SimpleGraph.DigitalImage.connectedHyperspace` for $K(X, \kappa')$ on
   a digital image $X \subseteq \mathbb{Z}^n$, together with adjacency and reflexive-adjacency
   characterizations.
2. **Connected hyperspace of a digital interval**: the closed upper-triangular integer lattice
   region `SimpleGraph.upperTriangularGrid` $\{(x, y) \in \mathbb{Z}^2 \mid a \le x \le y \le b\}$,
   its $c_2$-digital image `SimpleGraph.upperTriangularDigitalImage`, the subinterval constructor
   `SimpleGraph.intSubintervalFinset` / `SimpleGraph.intSubintervalConnected`, and the explicit
   $(c_1', c_2)$-graph isomorphism `SimpleGraph.connectedHyperspaceIntIntervalIso` (and digital
   isomorphism `SimpleGraph.isDigitalIso_connectedHyperspaceIntInterval`) sending
   $[m, k]_{\mathbb{Z}}$ to $(m, k)$.
3. **Hyperspace cardinalities**: $\#2^X = 2^{\#X} - 1$ for finite digital images
   (`SimpleGraph.card_hyperspace_digitalImage`, `SimpleGraph.natCard_hyperspace_digitalImage`),
   $\#K([1, n]_{\mathbb{Z}}, c_1') = \sum_{i=1}^n i = n(n + 1)/2$
   (`SimpleGraph.natCard_connectedSubset_intInterval`,
   `SimpleGraph.two_mul_natCard_connectedSubset_intInterval`,
   `SimpleGraph.card_connectedSubset_intInterval`,
   `SimpleGraph.natCard_connectedSubset_intInterval_of_le`), and the concrete comparison at $n = 4$
   (`SimpleGraph.natCard_connectedSubset_intInterval_four`, $10$ vs $2^4 - 1 = 15$).

## Main declarations

- `DigitalImage.hyperspace`, `DigitalImage.hyperspace_def`, `DigitalImage.hyperspace_adj`,
  `DigitalImage.hyperspace_adjOrEq_iff`.
- `DigitalImage.connectedHyperspace`, `DigitalImage.connectedHyperspace_def`,
  `DigitalImage.connectedHyperspace_adj`, `DigitalImage.connectedHyperspace_adjOrEq_iff`.
- `upperTriangularGrid`, `upperTriangularGrid_def`, `mem_upperTriangularGrid_iff`,
  `upperTriangularGrid_nonempty_iff`, `upperTriangularGrid_finite`, `upperTriangularDigitalImage`,
  `upperTriangularDigitalImage_def`, `upperTriangularDigitalImage_carrier`,
  `upperTriangularDigitalImage_adj`.
- `intSubintervalFinset`, `intSubintervalFinset_def`, `mem_intSubintervalFinset_iff`,
  `intSubintervalFinset_mem_connectedSubset`, `intSubintervalConnected`,
  `intSubintervalConnected_def`, `intSubintervalConnected_val`, `intIntervalCoordFinset`,
  `intIntervalCoordFinset_def`, `mem_intIntervalCoordFinset_iff`, `intIntervalMin`,
  `intIntervalMin_def`, `intIntervalMin_intSubintervalFinset`, `intIntervalMax`,
  `intIntervalMax_def`, `intIntervalMax_intSubintervalFinset`, `connectedHyperspaceIntIntervalIso`,
  `connectedHyperspaceIntIntervalIso_apply_zero`, `connectedHyperspaceIntIntervalIso_apply_one`,
  `connectedHyperspaceIntIntervalIso_intSubintervalConnected`,
  `connectedHyperspaceIntIntervalIso_symm_apply`, `isDigitalIso_connectedHyperspaceIntInterval`.
- `card_hyperspace_digitalImage`, `natCard_hyperspace_digitalImage`,
  `natCard_connectedSubset_intInterval`, `two_mul_natCard_connectedSubset_intInterval`,
  `card_connectedSubset_intInterval`, `natCard_connectedSubset_intInterval_of_le`,
  `natCard_connectedSubset_intInterval_four`.

## Source correspondence

- `main.tex`, Section 3 (`\label{hyperspaceSec}`, lines 375–429):
  - Definition 3.1 (`\label{hyperAdjDef}`, lines 386–416): `DigitalImage.hyperspace`,
    `DigitalImage.hyperspace_adj`, `DigitalImage.connectedHyperspace`,
    `DigitalImage.connectedHyperspace_adj`.
  - Example 3.2 (lines 417–428): `upperTriangularGrid`, `upperTriangularDigitalImage`,
    `intSubintervalFinset`, `intSubintervalConnected`, `connectedHyperspaceIntIntervalIso`,
    `isDigitalIso_connectedHyperspaceIntInterval`.
- `main.tex`, Section 4 (`\label{cardSec}`, lines 430–457):
  - Remark 4.1 (lines 432–438): `card_hyperspace_digitalImage`,
    `natCard_hyperspace_digitalImage`.
  - Example 4.2 (`\label{cardOfInterval}`, lines 443–456):
    `natCard_connectedSubset_intInterval`, `two_mul_natCard_connectedSubset_intInterval`,
    `card_connectedSubset_intInterval`, `natCard_connectedSubset_intInterval_of_le`,
    `natCard_connectedSubset_intInterval_four`.
-/

public section

namespace Papers.arxiv_2108_13310

open SimpleGraph

/-! ### 1. Digital-Image Hyperspaces `(2^X, κ')` and `K(X, κ')` -/

section DigitalImageHyperspace

/-- The full digital hyperspace `(2^X, κ')` of a digital image `X : DigitalImage n`, whose vertex
type is `NonemptyFinset X.carrier` equipped with `X.adj.hyperspaceGraph`. -/
@[expose] def DigitalImage.hyperspace {n : ℕ} (X : DigitalImage n) :
    SimpleGraph (NonemptyFinset X.carrier) :=
  X.adj.hyperspaceGraph

/-- Definitional unfolding of `Papers.arxiv_2108_13310.DigitalImage.hyperspace`. -/
theorem DigitalImage.hyperspace_def {n : ℕ} (X : DigitalImage n) :
    DigitalImage.hyperspace X = X.adj.hyperspaceGraph := rfl

@[simp, grind =] theorem DigitalImage.hyperspace_adj {n : ℕ} {X : DigitalImage n}
    {A B : NonemptyFinset X.carrier} :
    (DigitalImage.hyperspace X).Adj A B ↔ X.adj.hyperspaceAdj A B := Iff.rfl

/-- Characterization of reflexive adjacency `AdjOrEq` in `DigitalImage.hyperspace X`. -/
theorem DigitalImage.hyperspace_adjOrEq_iff {n : ℕ} {X : DigitalImage n}
    {A B : NonemptyFinset X.carrier} :
    (DigitalImage.hyperspace X).AdjOrEq A B ↔
      (∀ a ∈ A, ∃ b ∈ B, X.adj.AdjOrEq a b) ∧ (∀ b ∈ B, ∃ a ∈ A, X.adj.AdjOrEq b a) :=
  hyperspaceGraph_adjOrEq_iff

/-- The connected digital hyperspace `K(X, κ')` of a digital image `X : DigitalImage n`, formed
by inducing `DigitalImage.hyperspace X` on the connected nonempty finite subsets
`X.adj.connectedSubset`. -/
@[expose] def DigitalImage.connectedHyperspace {n : ℕ} (X : DigitalImage n) :
    SimpleGraph X.adj.connectedSubset :=
  X.adj.connectedHyperspace

/-- Definitional unfolding of `Papers.arxiv_2108_13310.DigitalImage.connectedHyperspace`. -/
theorem DigitalImage.connectedHyperspace_def {n : ℕ} (X : DigitalImage n) :
    DigitalImage.connectedHyperspace X = X.adj.connectedHyperspace := rfl

@[simp, grind =] theorem DigitalImage.connectedHyperspace_adj {n : ℕ} {X : DigitalImage n}
    {A B : X.adj.connectedSubset} :
    (DigitalImage.connectedHyperspace X).Adj A B ↔ X.adj.hyperspaceAdj A.1 B.1 := Iff.rfl

/-- Characterization of reflexive adjacency `AdjOrEq` in
`DigitalImage.connectedHyperspace X`. -/
theorem DigitalImage.connectedHyperspace_adjOrEq_iff {n : ℕ} {X : DigitalImage n}
    {A B : X.adj.connectedSubset} :
    (DigitalImage.connectedHyperspace X).AdjOrEq A B ↔
      (∀ a ∈ A.1, ∃ b ∈ B.1, X.adj.AdjOrEq a b) ∧
        (∀ b ∈ B.1, ∃ a ∈ A.1, X.adj.AdjOrEq b a) :=
  SimpleGraph.connectedHyperspace_adjOrEq_iff

end DigitalImageHyperspace

/-! ### 2. Connected Hyperspace of a 1D Integer Interval -/

section ConnectedHyperspaceIntInterval

/-- The closed upper-triangular integer lattice region
`{(x, y) ∈ ℤ² | a ≤ x ≤ y ≤ b}` modeled in `Fin 2 → ℤ`. -/
@[expose] def upperTriangularGrid (a b : ℤ) : Set (Fin 2 → ℤ) :=
  { p | a ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ b }

/-- Definitional unfolding of `SimpleGraph.upperTriangularGrid`. -/
theorem upperTriangularGrid_def (a b : ℤ) :
    upperTriangularGrid a b = { p | a ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ b } := rfl

@[simp, grind =] theorem mem_upperTriangularGrid_iff {a b : ℤ} {p : Fin 2 → ℤ} :
    p ∈ upperTriangularGrid a b ↔ a ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ b := Iff.rfl

/-- `SimpleGraph.upperTriangularGrid a b` is nonempty if and only if `a ≤ b`. -/
theorem upperTriangularGrid_nonempty_iff {a b : ℤ} :
    (upperTriangularGrid a b).Nonempty ↔ a ≤ b :=
  ⟨fun ⟨_, ha, h01, hb⟩ ↦ (ha.trans h01).trans hb,
    fun hab ↦ ⟨fun _ ↦ a, le_rfl, le_rfl, hab⟩⟩

/-- Every `SimpleGraph.upperTriangularGrid a b` is a finite subset of `Fin 2 → ℤ`. -/
theorem upperTriangularGrid_finite (a b : ℤ) : (upperTriangularGrid a b).Finite := by
  refine (Set.Finite.pi fun _ : Fin 2 ↦ Set.finite_Icc a b).subset ?_
  intro p hp i _
  obtain ⟨ha, h01, hb⟩ := mem_upperTriangularGrid_iff.mp hp
  fin_cases i
  · exact ⟨ha, h01.trans hb⟩
  · exact ⟨ha.trans h01, hb⟩

/-- The 2D digital image on `upperTriangularGrid a b` (`a ≤ b`) equipped with
$c_2$-adjacency. -/
@[expose] def upperTriangularDigitalImage (a b : ℤ) (hab : a ≤ b) : DigitalImage 2 :=
  cuDigitalImage 2 2 (by decide) (upperTriangularGrid a b)
    (upperTriangularGrid_nonempty_iff.mpr hab)

/-- Definitional unfolding of `SimpleGraph.upperTriangularDigitalImage`. -/
theorem upperTriangularDigitalImage_def (a b : ℤ) (hab : a ≤ b) :
    upperTriangularDigitalImage a b hab =
      cuDigitalImage 2 2 (by decide) (upperTriangularGrid a b)
        (upperTriangularGrid_nonempty_iff.mpr hab) := rfl

@[simp, grind =] theorem upperTriangularDigitalImage_carrier (a b : ℤ) (hab : a ≤ b) :
    (upperTriangularDigitalImage a b hab).carrier = upperTriangularGrid a b := rfl

@[simp, grind =] theorem upperTriangularDigitalImage_adj (a b : ℤ) (hab : a ≤ b) :
    (upperTriangularDigitalImage a b hab).adj =
      (Combinatorics.Grid.cuAdjGraph 2 2).induce (upperTriangularGrid a b) := rfl

private lemma intIntervalCarrier_ext {a b : ℤ} {hab : a ≤ b}
    {x y : (intIntervalDigitalImage a b hab).carrier} (h : x.1 0 = y.1 0) : x = y :=
  Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact h)

private lemma intInterval_adj_iff {a b : ℤ} {hab : a ≤ b}
    {x y : (intIntervalDigitalImage a b hab).carrier} :
    (intIntervalDigitalImage a b hab).adj.Adj x y ↔ |x.1 0 - y.1 0| = 1 := by
  change (Combinatorics.Grid.cuAdjGraph 1 1).Adj x.1 y.1 ↔ |x.1 0 - y.1 0| = 1
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
  constructor
  · rintro ⟨hne, _, hall⟩
    by_contra hn1
    exact hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact hall 0 hn1)
  · intro h1
    have hne : x.1 ≠ y.1 := fun hEq ↦ by simp [hEq] at h1
    refine ⟨hne, (Finset.card_le_univ _).trans (by simp), fun j hj ↦ ?_⟩
    rw [Fin.eq_zero j] at hj
    exact absurd h1 hj

private lemma intInterval_adjOrEq_iff {a b : ℤ} {hab : a ≤ b}
    {x y : (intIntervalDigitalImage a b hab).carrier} :
    (intIntervalDigitalImage a b hab).adj.AdjOrEq x y ↔ |x.1 0 - y.1 0| ≤ 1 := by
  rw [adjOrEq_iff, intInterval_adj_iff]
  constructor
  · rintro (h1 | rfl)
    · omega
    · simp
  · intro hle
    by_cases hEq : x.1 0 = y.1 0
    · exact Or.inr (intIntervalCarrier_ext hEq)
    · have h0 : 0 ≤ |x.1 0 - y.1 0| := abs_nonneg (x.1 0 - y.1 0)
      have hne0 : |x.1 0 - y.1 0| ≠ 0 := sub_ne_zero.mpr hEq |> abs_ne_zero.mpr
      exact Or.inl (by omega)

private lemma cuAdj_two_two_iff {u v : Fin 2 → ℤ} :
    Combinatorics.Grid.cuAdj 2 2 u v ↔
      u ≠ v ∧ |u 0 - v 0| ≤ 1 ∧ |u 1 - v 1| ≤ 1 := by
  rw [Combinatorics.Grid.cuAdj_iff]
  constructor
  · rintro ⟨hne, _, hall⟩
    refine ⟨hne, ?_, ?_⟩
    · by_cases h0 : |u 0 - v 0| = 1
      · omega
      · simp [hall 0 h0]
    · by_cases h1 : |u 1 - v 1| = 1
      · omega
      · simp [hall 1 h1]
  · rintro ⟨hne, h0, h1⟩
    refine ⟨hne, (Finset.card_le_univ _).trans (by simp), fun j hj ↦ ?_⟩
    fin_cases j
    · change |u 0 - v 0| ≠ 1 at hj
      change u 0 = v 0
      have hnn : 0 ≤ |u 0 - v 0| := abs_nonneg _
      exact sub_eq_zero.mp (abs_eq_zero.mp (by omega))
    · change |u 1 - v 1| ≠ 1 at hj
      change u 1 = v 1
      have hnn : 0 ≤ |u 1 - v 1| := abs_nonneg _
      exact sub_eq_zero.mp (abs_eq_zero.mp (by omega))

/-- The closed integer subinterval `[m, k]_ℤ` (`a ≤ m ≤ k ≤ b`) packaged as a `NonemptyFinset`
of `(intIntervalDigitalImage a b hab).carrier`. -/
@[expose] def intSubintervalFinset (a b : ℤ) (hab : a ≤ b) (m k : ℤ)
    (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    NonemptyFinset (intIntervalDigitalImage a b hab).carrier where
  val := (Finset.Icc m k).attach.map
    ⟨fun z ↦ ⟨fun _ ↦ z.1, by
        obtain ⟨hm, hk⟩ := Finset.mem_Icc.mp z.2
        exact Combinatorics.Grid.mem_intInterval.mpr ⟨hmk.1.trans hm, hk.trans hmk.2.2⟩⟩,
      fun z₁ z₂ h ↦ Subtype.ext (congrFun (congrArg Subtype.val h) 0)⟩
  nonempty := by
    have hm : m ∈ Finset.Icc m k := Finset.left_mem_Icc.mpr hmk.2.1
    exact ⟨⟨fun _ ↦ m, Combinatorics.Grid.mem_intInterval.mpr ⟨hmk.1, hmk.2.1.trans hmk.2.2⟩⟩,
      Finset.mem_map.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- Definitional unfolding of `SimpleGraph.intSubintervalFinset`. -/
theorem intSubintervalFinset_def (a b : ℤ) (hab : a ≤ b) (m k : ℤ)
    (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    (intSubintervalFinset a b hab m k hmk).val =
      (Finset.Icc m k).attach.map
        ⟨fun z ↦ ⟨fun _ ↦ z.1, by
            obtain ⟨hm, hk⟩ := Finset.mem_Icc.mp z.2
            exact Combinatorics.Grid.mem_intInterval.mpr ⟨hmk.1.trans hm, hk.trans hmk.2.2⟩⟩,
          fun z₁ z₂ h ↦ Subtype.ext (congrFun (congrArg Subtype.val h) 0)⟩ := rfl

@[simp, grind =] theorem mem_intSubintervalFinset_iff {a b : ℤ} {hab : a ≤ b} {m k : ℤ}
    {hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b} {x : (intIntervalDigitalImage a b hab).carrier} :
    x ∈ intSubintervalFinset a b hab m k hmk ↔ m ≤ x.1 0 ∧ x.1 0 ≤ k := by
  simp only [intSubintervalFinset, NonemptyFinset.mem_mk, Finset.mem_map, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_Icc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨x.1 0, hx, intIntervalCarrier_ext rfl⟩

/-- Every closed integer subinterval `intSubintervalFinset a b hab m k hmk` induces a connected
subgraph of `(intIntervalDigitalImage a b hab).adj`. -/
theorem intSubintervalFinset_mem_connectedSubset (a b : ℤ) (hab : a ≤ b) (m k : ℤ)
    (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    intSubintervalFinset a b hab m k hmk ∈
      (intIntervalDigitalImage a b hab).adj.connectedSubset := by
  rw [mem_connectedSubset_iff]
  let B := intSubintervalFinset a b hab m k hmk
  let e : (intIntervalDigitalImage m k hmk.2.1).adj ≃g
      (intIntervalDigitalImage a b hab).adj.induce B.toSet :=
    { toFun := fun u ↦
        ⟨⟨u.1, by
            obtain ⟨hm, hk⟩ := Combinatorics.Grid.mem_intInterval.mp u.2
            exact Combinatorics.Grid.mem_intInterval.mpr ⟨hmk.1.trans hm, hk.trans hmk.2.2⟩⟩,
          NonemptyFinset.mem_toSet.mpr (mem_intSubintervalFinset_iff.mpr
            (Combinatorics.Grid.mem_intInterval.mp u.2))⟩
      invFun := fun v ↦
        ⟨v.1.1, Combinatorics.Grid.mem_intInterval.mpr
          (mem_intSubintervalFinset_iff.mp (NonemptyFinset.mem_toSet.mp v.2))⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  exact e.connected_iff.mp (intIntervalDigitalImage_connected m k hmk.2.1)

/-- The closed integer subinterval `[m, k]_ℤ` (`a ≤ m ≤ k ≤ b`) as a vertex of
`(intIntervalDigitalImage a b hab).adj.connectedSubset`. -/
@[expose] def intSubintervalConnected (a b : ℤ) (hab : a ≤ b) (m k : ℤ)
    (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    (intIntervalDigitalImage a b hab).adj.connectedSubset :=
  ⟨intSubintervalFinset a b hab m k hmk,
    intSubintervalFinset_mem_connectedSubset a b hab m k hmk⟩

/-- Definitional unfolding of `SimpleGraph.intSubintervalConnected`. -/
theorem intSubintervalConnected_def (a b : ℤ) (hab : a ≤ b) (m k : ℤ)
    (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    intSubintervalConnected a b hab m k hmk =
      ⟨intSubintervalFinset a b hab m k hmk,
        intSubintervalFinset_mem_connectedSubset a b hab m k hmk⟩ := rfl

@[simp] theorem intSubintervalConnected_val (a b : ℤ) (hab : a ≤ b) (m k : ℤ)
    (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    (intSubintervalConnected a b hab m k hmk).1 = intSubintervalFinset a b hab m k hmk := rfl

/-- Coordinate `Finset ℤ` of a nonempty finite subset `A` of `(intIntervalDigitalImage a b hab)`. -/
@[expose] def intIntervalCoordFinset {a b : ℤ} {hab : a ≤ b}
    (A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier) : Finset ℤ :=
  A.val.map ⟨fun x ↦ x.1 0,
    fun _ _ h ↦ Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact h)⟩

/-- Definitional unfolding of `SimpleGraph.intIntervalCoordFinset`. -/
theorem intIntervalCoordFinset_def {a b : ℤ} {hab : a ≤ b}
    (A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier) :
    intIntervalCoordFinset A =
      A.val.map ⟨fun x ↦ x.1 0,
        fun _ _ h ↦ Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact h)⟩ := rfl

/-- The coordinate finset `intIntervalCoordFinset A` is nonempty. -/
theorem intIntervalCoordFinset_nonempty {a b : ℤ} {hab : a ≤ b}
    (A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier) :
    (intIntervalCoordFinset A).Nonempty :=
  A.nonempty.map

@[simp, grind =] theorem mem_intIntervalCoordFinset_iff {a b : ℤ} {hab : a ≤ b}
    {A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier} {z : ℤ} :
    z ∈ intIntervalCoordFinset A ↔ ∃ x ∈ A, x.1 0 = z := by
  simp only [intIntervalCoordFinset, Finset.mem_map, NonemptyFinset.mem_val]
  rfl

/-- Minimum integer coordinate of a nonempty finite subset of `[a, b]_ℤ`. -/
@[expose] def intIntervalMin {a b : ℤ} {hab : a ≤ b}
    (A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier) : ℤ :=
  (intIntervalCoordFinset A).min' (intIntervalCoordFinset_nonempty A)

/-- Definitional unfolding of `SimpleGraph.intIntervalMin`. -/
theorem intIntervalMin_def {a b : ℤ} {hab : a ≤ b}
    (A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier) :
    intIntervalMin A = (intIntervalCoordFinset A).min' (intIntervalCoordFinset_nonempty A) := rfl

/-- Maximum integer coordinate of a nonempty finite subset of `[a, b]_ℤ`. -/
@[expose] def intIntervalMax {a b : ℤ} {hab : a ≤ b}
    (A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier) : ℤ :=
  (intIntervalCoordFinset A).max' (intIntervalCoordFinset_nonempty A)

/-- Definitional unfolding of `SimpleGraph.intIntervalMax`. -/
theorem intIntervalMax_def {a b : ℤ} {hab : a ≤ b}
    (A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier) :
    intIntervalMax A = (intIntervalCoordFinset A).max' (intIntervalCoordFinset_nonempty A) := rfl

private lemma intIntervalMin_Max_bounds {a b : ℤ} {hab : a ≤ b}
    (A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier) :
    a ≤ intIntervalMin A ∧ intIntervalMin A ≤ intIntervalMax A ∧ intIntervalMax A ≤ b := by
  have hmin_mem : intIntervalMin A ∈ intIntervalCoordFinset A :=
    Finset.min'_mem _ (intIntervalCoordFinset_nonempty A)
  have hmax_mem : intIntervalMax A ∈ intIntervalCoordFinset A :=
    Finset.max'_mem _ (intIntervalCoordFinset_nonempty A)
  obtain ⟨xm, _, hxm⟩ := mem_intIntervalCoordFinset_iff.mp hmin_mem
  obtain ⟨xk, _, hxk⟩ := mem_intIntervalCoordFinset_iff.mp hmax_mem
  have ha : a ≤ intIntervalMin A := hxm ▸ (Combinatorics.Grid.mem_intInterval.mp xm.2).1
  have hb : intIntervalMax A ≤ b := hxk ▸ (Combinatorics.Grid.mem_intInterval.mp xk.2).2
  have hmk : intIntervalMin A ≤ intIntervalMax A := Finset.min'_le _ _ hmax_mem
  exact ⟨ha, hmk, hb⟩

private lemma walk_cannot_cross_missing_coord {a b : ℤ} {hab : a ≤ b}
    {A : NonemptyFinset (intIntervalDigitalImage a b hab).carrier} {z : ℤ}
    (hz : ∀ u ∈ A, u.1 0 ≠ z) {u v : A.toSet}
    (w : ((intIntervalDigitalImage a b hab).adj.induce A.toSet).Walk u v) :
    u.1.1 0 ≤ z → z ≤ v.1.1 0 → False := by
  induction w with
  | nil =>
    rename_i u₀
    intro hu hv
    exact hz u₀.1 (NonemptyFinset.mem_toSet.mp u₀.2) (by omega)
  | @cons u₀ u₁ v₀ hadj _ ih =>
    intro hu hv
    have hne : u₀.1.1 0 ≠ z := hz u₀.1 (NonemptyFinset.mem_toSet.mp u₀.2)
    have hstep : |u₀.1.1 0 - u₁.1.1 0| ≤ 1 := (intInterval_adj_iff.mp hadj).le
    rw [abs_le] at hstep
    exact ih (by omega) hv

private lemma eq_intSubintervalFinset_of_mem_connectedSubset {a b : ℤ} {hab : a ≤ b}
    (A : (intIntervalDigitalImage a b hab).adj.connectedSubset) :
    A.1 = intSubintervalFinset a b hab (intIntervalMin A.1) (intIntervalMax A.1)
      (intIntervalMin_Max_bounds A.1) := by
  ext x
  rw [mem_intSubintervalFinset_iff]
  constructor
  · intro hx
    have hx_mem : x.1 0 ∈ intIntervalCoordFinset A.1 :=
      mem_intIntervalCoordFinset_iff.mpr ⟨x, hx, rfl⟩
    exact ⟨Finset.min'_le _ _ hx_mem, Finset.le_max' _ _ hx_mem⟩
  · rintro ⟨hm, hk⟩
    by_contra hx_not
    have hz : ∀ u ∈ A.1, u.1 0 ≠ x.1 0 := fun u hu hEq ↦ hx_not (intIntervalCarrier_ext hEq ▸ hu)
    have hmin_mem : intIntervalMin A.1 ∈ intIntervalCoordFinset A.1 :=
      Finset.min'_mem _ (intIntervalCoordFinset_nonempty A.1)
    have hmax_mem : intIntervalMax A.1 ∈ intIntervalCoordFinset A.1 :=
      Finset.max'_mem _ (intIntervalCoordFinset_nonempty A.1)
    obtain ⟨xm, hxm_mem, hxm⟩ := mem_intIntervalCoordFinset_iff.mp hmin_mem
    obtain ⟨xk, hxk_mem, hxk⟩ := mem_intIntervalCoordFinset_iff.mp hmax_mem
    have hconn := mem_connectedSubset_iff.mp A.2
    obtain ⟨w⟩ := hconn ⟨xm, NonemptyFinset.mem_toSet.mpr hxm_mem⟩
      ⟨xk, NonemptyFinset.mem_toSet.mpr hxk_mem⟩
    exact walk_cannot_cross_missing_coord hz w
      (show xm.1 0 ≤ x.1 0 by omega) (show x.1 0 ≤ xk.1 0 by omega)

/-- The minimum coordinate of `[m, k]_ℤ` in `[a, b]_ℤ` equals `m`. -/
@[simp, grind =] theorem intIntervalMin_intSubintervalFinset {a b : ℤ} {hab : a ≤ b} {m k : ℤ}
    (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    intIntervalMin (intSubintervalFinset a b hab m k hmk) = m := by
  apply le_antisymm
  · apply Finset.min'_le
    rw [mem_intIntervalCoordFinset_iff]
    exact ⟨⟨fun _ ↦ m, Combinatorics.Grid.mem_intInterval.mpr ⟨hmk.1, hmk.2.1.trans hmk.2.2⟩⟩,
      mem_intSubintervalFinset_iff.mpr ⟨le_rfl, hmk.2.1⟩, rfl⟩
  · apply Finset.le_min'
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_intIntervalCoordFinset_iff.mp hz
    exact (mem_intSubintervalFinset_iff.mp hx).1

/-- The maximum coordinate of `[m, k]_ℤ` in `[a, b]_ℤ` equals `k`. -/
@[simp, grind =] theorem intIntervalMax_intSubintervalFinset {a b : ℤ} {hab : a ≤ b} {m k : ℤ}
    (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    intIntervalMax (intSubintervalFinset a b hab m k hmk) = k := by
  apply le_antisymm
  · apply Finset.max'_le
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_intIntervalCoordFinset_iff.mp hz
    exact (mem_intSubintervalFinset_iff.mp hx).2
  · apply Finset.le_max'
    rw [mem_intIntervalCoordFinset_iff]
    exact ⟨⟨fun _ ↦ k, Combinatorics.Grid.mem_intInterval.mpr ⟨hmk.1.trans hmk.2.1, hmk.2.2⟩⟩,
      mem_intSubintervalFinset_iff.mpr ⟨hmk.2.1, le_rfl⟩, rfl⟩

/-- Explicit graph isomorphism between the connected digital hyperspace `K([a, b]_ℤ, c₁')` and the
upper-triangular 2D digital image `({(x, y) ∈ ℤ² | a ≤ x ≤ y ≤ b}, c₂)`, sending each connected
subinterval `[m, k]_ℤ` to its endpoint pair `(m, k)`. -/
@[expose] def connectedHyperspaceIntIntervalIso (a b : ℤ) (hab : a ≤ b) :
    (intIntervalDigitalImage a b hab).adj.connectedHyperspace ≃g
      (upperTriangularDigitalImage a b hab).adj where
  toEquiv :=
    { toFun := fun A ↦
        ⟨fun i ↦ if i = 0 then intIntervalMin A.1 else intIntervalMax A.1, by
          obtain ⟨ha, hmk, hb⟩ := intIntervalMin_Max_bounds A.1
          exact mem_upperTriangularGrid_iff.mpr ⟨ha, hmk, hb⟩⟩
      invFun := fun p ↦
        intSubintervalConnected a b hab (p.1 0) (p.1 1) (mem_upperTriangularGrid_iff.mp p.2)
      left_inv := fun A ↦ Subtype.ext (by
        dsimp only [intSubintervalConnected]
        exact (eq_intSubintervalFinset_of_mem_connectedSubset A).symm)
      right_inv := fun p ↦ Subtype.ext (funext fun i ↦ by
        have hp := mem_upperTriangularGrid_iff.mp p.2
        fin_cases i
        · change intIntervalMin (intSubintervalFinset a b hab (p.1 0) (p.1 1) hp) = p.1 0
          exact intIntervalMin_intSubintervalFinset hp
        · change intIntervalMax (intSubintervalFinset a b hab (p.1 0) (p.1 1) hp) = p.1 1
          exact intIntervalMax_intSubintervalFinset hp) }
  map_rel_iff' {A₁ A₂} := by
    let eqv : (intIntervalDigitalImage a b hab).adj.connectedSubset ≃
        (upperTriangularDigitalImage a b hab).carrier :=
      { toFun := fun A ↦
          ⟨fun i ↦ if i = 0 then intIntervalMin A.1 else intIntervalMax A.1, by
            obtain ⟨ha, hmk, hb⟩ := intIntervalMin_Max_bounds A.1
            exact mem_upperTriangularGrid_iff.mpr ⟨ha, hmk, hb⟩⟩
        invFun := fun p ↦
          intSubintervalConnected a b hab (p.1 0) (p.1 1) (mem_upperTriangularGrid_iff.mp p.2)
        left_inv := fun A ↦ Subtype.ext (eq_intSubintervalFinset_of_mem_connectedSubset A).symm
        right_inv := fun p ↦ Subtype.ext (funext fun i ↦ by
          have hp := mem_upperTriangularGrid_iff.mp p.2
          fin_cases i
          · exact intIntervalMin_intSubintervalFinset hp
          · exact intIntervalMax_intSubintervalFinset hp) }
    change (Combinatorics.Grid.cuAdjGraph 2 2).Adj (eqv A₁).1 (eqv A₂).1 ↔
      (intIntervalDigitalImage a b hab).adj.connectedHyperspace.Adj A₁ A₂
    rw [Combinatorics.Grid.cuAdjGraph_adj, cuAdj_two_two_iff, connectedHyperspace_adj,
      hyperspaceGraph_adj, hyperspaceAdj_iff]
    have hne_iff : (eqv A₁).1 ≠ (eqv A₂).1 ↔ A₁.1 ≠ A₂.1 :=
      Subtype.val_injective.ne_iff.trans
        (eqv.injective.ne_iff.trans Subtype.val_injective.ne_iff.symm)
    have hA₁_eq := eq_intSubintervalFinset_of_mem_connectedSubset A₁
    have hA₂_eq := eq_intSubintervalFinset_of_mem_connectedSubset A₂
    obtain ⟨ha₁, hmk₁, hb₁⟩ := intIntervalMin_Max_bounds A₁.1
    obtain ⟨ha₂, hmk₂, hb₂⟩ := intIntervalMin_Max_bounds A₂.1
    have hmem₁ : ∀ x : (intIntervalDigitalImage a b hab).carrier,
        x ∈ A₁.1 ↔ intIntervalMin A₁.1 ≤ x.1 0 ∧ x.1 0 ≤ intIntervalMax A₁.1 := fun x ↦ by
      conv_lhs => rw [hA₁_eq]
      exact mem_intSubintervalFinset_iff
    have hmem₂ : ∀ x : (intIntervalDigitalImage a b hab).carrier,
        x ∈ A₂.1 ↔ intIntervalMin A₂.1 ≤ x.1 0 ∧ x.1 0 ≤ intIntervalMax A₂.1 := fun x ↦ by
      conv_lhs => rw [hA₂_eq]
      exact mem_intSubintervalFinset_iff
    have heqv0₁ : (eqv A₁).1 0 = intIntervalMin A₁.1 := rfl
    have heqv1₁ : (eqv A₁).1 1 = intIntervalMax A₁.1 := rfl
    have heqv0₂ : (eqv A₂).1 0 = intIntervalMin A₂.1 := rfl
    have heqv1₂ : (eqv A₂).1 1 = intIntervalMax A₂.1 := rfl
    rw [heqv0₁, heqv1₁, heqv0₂, heqv1₂]
    constructor
    · rintro ⟨hne, hm_diff, hk_diff⟩
      rw [abs_le] at hm_diff hk_diff
      refine ⟨hne_iff.mp hne, ?_, ?_⟩
      · intro x hx
        obtain ⟨hxm, hxk⟩ := (hmem₁ x).mp hx
        let z₂ : ℤ := min (max (x.1 0) (intIntervalMin A₂.1)) (intIntervalMax A₂.1)
        have hz₂_bounds : intIntervalMin A₂.1 ≤ z₂ ∧ z₂ ≤ intIntervalMax A₂.1 :=
          ⟨by omega, by omega⟩
        let y : (intIntervalDigitalImage a b hab).carrier :=
          ⟨fun _ ↦ z₂, Combinatorics.Grid.mem_intInterval.mpr ⟨by omega, by omega⟩⟩
        refine ⟨y, (hmem₂ y).mpr hz₂_bounds, intInterval_adjOrEq_iff.mpr ?_⟩
        rw [abs_le]
        change -1 ≤ x.1 0 - z₂ ∧ x.1 0 - z₂ ≤ 1
        omega
      · intro y hy
        obtain ⟨hym, hyk⟩ := (hmem₂ y).mp hy
        let z₁ : ℤ := min (max (y.1 0) (intIntervalMin A₁.1)) (intIntervalMax A₁.1)
        have hz₁_bounds : intIntervalMin A₁.1 ≤ z₁ ∧ z₁ ≤ intIntervalMax A₁.1 :=
          ⟨by omega, by omega⟩
        let x : (intIntervalDigitalImage a b hab).carrier :=
          ⟨fun _ ↦ z₁, Combinatorics.Grid.mem_intInterval.mpr ⟨by omega, by omega⟩⟩
        refine ⟨x, (hmem₁ x).mpr hz₁_bounds, intInterval_adjOrEq_iff.mpr ?_⟩
        rw [abs_le]
        change -1 ≤ y.1 0 - z₁ ∧ y.1 0 - z₁ ≤ 1
        omega
    · rintro ⟨hne, h12, h21⟩
      have hex₁ : ∀ z₁ : ℤ, intIntervalMin A₁.1 ≤ z₁ → z₁ ≤ intIntervalMax A₁.1 →
          ∃ z₂ : ℤ, intIntervalMin A₂.1 ≤ z₂ ∧ z₂ ≤ intIntervalMax A₂.1 ∧
            (-1 ≤ z₁ - z₂ ∧ z₁ - z₂ ≤ 1) := by
        intro z₁ hz₁m hz₁k
        let x : (intIntervalDigitalImage a b hab).carrier :=
          ⟨fun _ ↦ z₁, Combinatorics.Grid.mem_intInterval.mpr ⟨by omega, by omega⟩⟩
        obtain ⟨y, hy, hxy⟩ := h12 x ((hmem₁ x).mpr ⟨hz₁m, hz₁k⟩)
        exact ⟨y.1 0, ((hmem₂ y).mp hy).1, ((hmem₂ y).mp hy).2,
          abs_le.mp (intInterval_adjOrEq_iff.mp hxy)⟩
      have hex₂ : ∀ z₂ : ℤ, intIntervalMin A₂.1 ≤ z₂ → z₂ ≤ intIntervalMax A₂.1 →
          ∃ z₁ : ℤ, intIntervalMin A₁.1 ≤ z₁ ∧ z₁ ≤ intIntervalMax A₁.1 ∧
            (-1 ≤ z₂ - z₁ ∧ z₂ - z₁ ≤ 1) := by
        intro z₂ hz₂m hz₂k
        let y : (intIntervalDigitalImage a b hab).carrier :=
          ⟨fun _ ↦ z₂, Combinatorics.Grid.mem_intInterval.mpr ⟨by omega, by omega⟩⟩
        obtain ⟨x, hx, hyx⟩ := h21 y ((hmem₂ y).mpr ⟨hz₂m, hz₂k⟩)
        exact ⟨x.1 0, ((hmem₁ x).mp hx).1, ((hmem₁ x).mp hx).2,
          abs_le.mp (intInterval_adjOrEq_iff.mp hyx)⟩
      obtain ⟨u₁, hu₁m, _, hu₁d⟩ := hex₁ (intIntervalMin A₁.1) le_rfl hmk₁
      obtain ⟨u₂, hu₂m, _, hu₂d⟩ := hex₂ (intIntervalMin A₂.1) le_rfl hmk₂
      obtain ⟨v₁, _, hv₁k, hv₁d⟩ := hex₁ (intIntervalMax A₁.1) hmk₁ le_rfl
      obtain ⟨v₂, _, hv₂k, hv₂d⟩ := hex₂ (intIntervalMax A₂.1) hmk₂ le_rfl
      exact ⟨hne_iff.mpr hne, abs_le.mpr ⟨by omega, by omega⟩,
        abs_le.mpr ⟨by omega, by omega⟩⟩

/-- First coordinate of `SimpleGraph.connectedHyperspaceIntIntervalIso` evaluates to
`intIntervalMin`. -/
@[grind =] theorem connectedHyperspaceIntIntervalIso_apply_zero (a b : ℤ) (hab : a ≤ b)
    (A : (intIntervalDigitalImage a b hab).adj.connectedSubset) :
    (connectedHyperspaceIntIntervalIso a b hab A).1 0 = intIntervalMin A.1 := rfl

/-- Second coordinate of `SimpleGraph.connectedHyperspaceIntIntervalIso` evaluates to
`intIntervalMax`. -/
@[grind =] theorem connectedHyperspaceIntIntervalIso_apply_one (a b : ℤ) (hab : a ≤ b)
    (A : (intIntervalDigitalImage a b hab).adj.connectedSubset) :
    (connectedHyperspaceIntIntervalIso a b hab A).1 1 = intIntervalMax A.1 := rfl

/-- Forward evaluation of `SimpleGraph.connectedHyperspaceIntIntervalIso` on a closed subinterval
`[m, k]_ℤ`, mapping it to `(m, k)`. -/
theorem connectedHyperspaceIntIntervalIso_intSubintervalConnected (a b : ℤ) (hab : a ≤ b)
    (m k : ℤ) (hmk : a ≤ m ∧ m ≤ k ∧ k ≤ b) :
    ((connectedHyperspaceIntIntervalIso a b hab
        (intSubintervalConnected a b hab m k hmk)).1 0 = m) ∧
      ((connectedHyperspaceIntIntervalIso a b hab
        (intSubintervalConnected a b hab m k hmk)).1 1 = k) :=
  ⟨intIntervalMin_intSubintervalFinset hmk, intIntervalMax_intSubintervalFinset hmk⟩

/-- Inverse evaluation of `SimpleGraph.connectedHyperspaceIntIntervalIso`, sending `(m, k)` to the
closed integer subinterval `[m, k]_ℤ`. -/
@[grind =] theorem connectedHyperspaceIntIntervalIso_symm_apply (a b : ℤ) (hab : a ≤ b)
    (p : (upperTriangularDigitalImage a b hab).carrier) :
    (connectedHyperspaceIntIntervalIso a b hab).symm p =
      intSubintervalConnected a b hab (p.1 0) (p.1 1) (mem_upperTriangularGrid_iff.mp p.2) := rfl

/-- The endpoint map `connectedHyperspaceIntIntervalIso a b hab` is a `(c₁', c₂)`-digital
isomorphism between `(intIntervalDigitalImage a b hab).adj.connectedHyperspace` and
`(upperTriangularDigitalImage a b hab).adj`. -/
theorem isDigitalIso_connectedHyperspaceIntInterval (a b : ℤ) (hab : a ≤ b) :
    (intIntervalDigitalImage a b hab).adj.connectedHyperspace.IsDigitalIso
      (upperTriangularDigitalImage a b hab).adj
      (connectedHyperspaceIntIntervalIso a b hab) :=
  (connectedHyperspaceIntIntervalIso a b hab).isDigitalIso

end ConnectedHyperspaceIntInterval

/-! ### 3. Hyperspace Cardinalities -/

section HyperspaceCardinality

/-- For any finite digital image `X`, the vertex type `NonemptyFinset X.carrier` of its full
digital hyperspace `X.hyperspace` has cardinality `2 ^ Fintype.card X.carrier - 1`. -/
theorem card_hyperspace_digitalImage {d : ℕ} (X : DigitalImage d) [Fintype X.carrier] :
    Fintype.card (NonemptyFinset X.carrier) = 2 ^ Fintype.card X.carrier - 1 :=
  card_nonemptyFinset

/-- For any digital image `X` whose carrier `X.carrier` is finite, `Nat.card` of the vertex type
`NonemptyFinset X.carrier` of `X.hyperspace` equals `2 ^ X.carrier.ncard - 1`. -/
theorem natCard_hyperspace_digitalImage {d : ℕ} (X : DigitalImage d) (hfin : X.carrier.Finite) :
    Nat.card (NonemptyFinset X.carrier) = 2 ^ X.carrier.ncard - 1 := by
  let ft : Fintype X.carrier := hfin.fintype
  have hcard : Nat.card (NonemptyFinset X.carrier) =
      @Fintype.card (NonemptyFinset X.carrier) (@NonemptyFinset.instFintype X.carrier ft) :=
    @Nat.card_eq_fintype_card (NonemptyFinset X.carrier) (@NonemptyFinset.instFintype X.carrier ft)
  have hncard : X.carrier.ncard = @Fintype.card X.carrier ft := by
    rw [← Nat.card_coe_set_eq, @Nat.card_eq_fintype_card X.carrier ft]
  rw [hcard, hncard]
  exact @card_hyperspace_digitalImage d X ft

private lemma two_mul_sum_Icc_one (n : ℕ) :
    2 * (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = Insert.insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, Nat.mul_add, ih]
    ring

/-- Twice the cardinality of `K([1, n]_ℤ, c₁')` (`1 ≤ n`) equals `n * (n + 1)`. -/
theorem two_mul_natCard_connectedSubset_intInterval (n : ℕ) (hn : 1 ≤ n) :
    2 * Nat.card (intIntervalDigitalImage 1 (n : ℤ) (by omega)).adj.connectedSubset =
      n * (n + 1) := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 n).sigma fun i ↦ Finset.Icc 1 i
  let eqvGrid : S ≃ (upperTriangularDigitalImage 1 (n : ℤ) (by omega)).carrier :=
    { toFun := fun x ↦
        ⟨fun idx ↦ if idx = 0 then (x.1.2 : ℤ) else (x.1.1 : ℤ), by
          have hx := Finset.mem_sigma.mp x.2
          have hi := Finset.mem_Icc.mp hx.1
          have hj := Finset.mem_Icc.mp hx.2
          exact mem_upperTriangularGrid_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      invFun := fun p ↦
        ⟨⟨(p.1 1).toNat, (p.1 0).toNat⟩, by
          obtain ⟨h1, h01, hn'⟩ := mem_upperTriangularGrid_iff.mp p.2
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
          dsimp only
          omega⟩
      left_inv := fun x ↦ by
        cases x with | mk val prop =>
          cases val with | mk i j => rfl
      right_inv := fun p ↦ Subtype.ext (funext fun idx ↦ by
        obtain ⟨h1, h01, _⟩ := mem_upperTriangularGrid_iff.mp p.2
        fin_cases idx
        · change (((p.1 0).toNat : ℤ) = p.1 0)
          omega
        · change (((p.1 1).toNat : ℤ) = p.1 1)
          omega) }
  have hcardIso :
      Nat.card (intIntervalDigitalImage 1 (n : ℤ) (by omega)).adj.connectedSubset = S.card := by
    rw [Nat.card_congr ((connectedHyperspaceIntIntervalIso 1 (n : ℤ) (by omega)).toEquiv.trans
      eqvGrid.symm), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hScard : S.card = ∑ i ∈ Finset.Icc 1 n, i := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [Nat.card_Icc]
    omega
  rw [hcardIso, hScard, two_mul_sum_Icc_one]

/-- The connected digital hyperspace `K([1, n]_ℤ, c₁')` (`1 ≤ n`) has `n * (n + 1) / 2` vertices,
counted by grouping subintervals `[j, i]_ℤ` according to their maximum element `i ∈ [1, n]`. -/
theorem natCard_connectedSubset_intInterval (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (intIntervalDigitalImage 1 (n : ℤ) (by omega)).adj.connectedSubset =
      n * (n + 1) / 2 := by
  have h := two_mul_natCard_connectedSubset_intInterval n hn
  omega

/-- `Fintype.card` version of the cardinality formula `#K([1, n]_ℤ, c₁') = n * (n + 1) / 2` for
`1 ≤ n`. -/
theorem card_connectedSubset_intInterval (n : ℕ) (hn : 1 ≤ n)
    [Fintype (intIntervalDigitalImage 1 (n : ℤ) (by omega)).adj.connectedSubset] :
    Fintype.card (intIntervalDigitalImage 1 (n : ℤ) (by omega)).adj.connectedSubset =
      n * (n + 1) / 2 := by
  rw [← Nat.card_eq_fintype_card, natCard_connectedSubset_intInterval n hn]

/-- General interval specialization: for any integers `a ≤ b`, the connected digital hyperspace
`K([a, b]_ℤ, c₁')` has `N * (N + 1) / 2` vertices, where `N = (b - a + 1).toNat`. -/
theorem natCard_connectedSubset_intInterval_of_le (a b : ℤ) (hab : a ≤ b) :
    Nat.card (intIntervalDigitalImage a b hab).adj.connectedSubset =
      (b - a + 1).toNat * ((b - a + 1).toNat + 1) / 2 := by
  set N : ℕ := (b - a + 1).toNat
  have hN : 1 ≤ N := by omega
  have hlen : ((N : ℤ) - 1 + 1).toNat = N := by omega
  let ePath : (intIntervalDigitalImage a b hab).adj ≃g
      (intIntervalDigitalImage 1 (N : ℤ) (by omega)).adj :=
    (Combinatorics.Grid.intIntervalIsoPathGraph a b).trans
      ((hlen ▸ Combinatorics.Grid.intIntervalIsoPathGraph 1 (N : ℤ)).symm)
  rw [Nat.card_congr ePath.connectedHyperspace.toEquiv, natCard_connectedSubset_intInterval N hN]

/-- Concrete witness on `[1, 4]_ℤ`: the connected digital hyperspace `K([1, 4]_ℤ, c₁')` has `10`
vertices, strictly fewer than the `2^4 - 1 = 15` vertices of the full digital hyperspace
`2^{[1, 4]_ℤ}`. -/
theorem natCard_connectedSubset_intInterval_four :
    Nat.card (intIntervalDigitalImage 1 4 (by decide)).adj.connectedSubset = 10 ∧
      Nat.card (NonemptyFinset (intIntervalDigitalImage 1 4 (by decide)).carrier) = 15 ∧
      Nat.card (intIntervalDigitalImage 1 4 (by decide)).adj.connectedSubset <
        Nat.card (NonemptyFinset (intIntervalDigitalImage 1 4 (by decide)).carrier) := by
  have hK : Nat.card (intIntervalDigitalImage 1 4 (by decide)).adj.connectedSubset = 10 := by
    simpa using natCard_connectedSubset_intInterval 4 (by decide)
  have hXcard : (intIntervalDigitalImage 1 4 (by decide)).carrier.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card (Combinatorics.Grid.intInterval 1 4) = 4
    simpa using Nat.card_congr (Combinatorics.Grid.intIntervalIsoPathGraph 1 4).toEquiv
  have hFull :
      Nat.card (NonemptyFinset (intIntervalDigitalImage 1 4 (by decide)).carrier) = 15 := by
    rw [natCard_hyperspace_digitalImage (intIntervalDigitalImage 1 4 (by decide))
      (Combinatorics.Grid.intInterval_finite 1 4), hXcard]
    decide
  exact ⟨hK, hFull, by omega⟩

end HyperspaceCardinality

end Papers.arxiv_2108_13310
