module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Hyperspaces and Function Graphs
in Digital Topology", arXiv:2108.13310 (submitted 2021-08-30, updated 2023-02-06),
https://arxiv.org/abs/2108.13310. Original paper copyright (c) 2021 Laurence Boxer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import PaperLib.Combinatorics.DigitalTopology.Homotopy
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Pi

/-!
# Preliminaries for Digital Hyperspaces and Function Graphs

Formalization of Section 2 (`\label{prelimSec}`) of Laurence Boxer, *Hyperspaces and Function
Graphs in Digital Topology* (`arXiv:2108.13310`, updated 2023-02-06), specializing and
connecting the
digital-topology foundations on `SimpleGraph.DigitalImage` and intervals $[0, m]_{\mathbb{Z}}$:

1. **$c_u$-adjacency neighbor counts and digital neighborhoods**: translation invariance and
   finiteness of `neighborSet` in `Combinatorics.Grid.cuAdjGraph`, exact cardinalities `2`, `4`,
   `8`, `6`, `18`, and `26` on $\mathbb{Z}^1$, $\mathbb{Z}^2$, and $\mathbb{Z}^3$, path-based
   connectedness of subsets of a digital image, and the open digital neighborhood
   `SimpleGraph.DigitalImage.neighborSet` ($N(X, x, \kappa)$).
2. **Digital continuity, interval paths, and path concatenation**: equivalence between preservation
   of nonempty connected subsets and `SimpleGraph.IsDigitalContinuous`, Rosenfeld's adjacency
   characterization, closure under composition, the isomorphism between
   `SimpleGraph.intIntervalDigitalImage 0 m _` and `SimpleGraph.pathGraph (m + 1)`, equivalence
   between $(c_1, \kappa)$-continuous maps $[0, m]_{\mathbb{Z}} \to X$ and
   `SimpleGraph.DigitalPath`, piecewise concatenation `SimpleGraph.digitalImageIntervalConcat` on
   $[0, m + k]_{\mathbb{Z}}$, and associativity of path concatenation.
3. **Retractions, homotopies, strong homotopies, contractibility, deformation retractions, and
   isomorphisms**: interval-indexed characterizations on $X \times [0, m]_{\mathbb{Z}}$ for
   digital homotopies, strong digital homotopies, pointed variants, contractibility, homotopy
   equivalences, deformation retractions, and digital isomorphisms, together with a concrete
   non-vacuous witness on $[0, 2]_{\mathbb{Z}}$.

## Main declarations

- Neighbor counts & neighborhoods: `cuAdjGraph_adj_iff_sub`, `cuAdjGraph_neighborSet_finite`,
  `card_cuAdjGraph_neighborSet_eq_zero`, `card_cuAdjGraph_one_one_neighborSet`,
  `card_cuAdjGraph_two_one_neighborSet`, `card_cuAdjGraph_two_two_neighborSet`,
  `card_cuAdjGraph_three_one_neighborSet`, `card_cuAdjGraph_three_two_neighborSet`,
  `card_cuAdjGraph_three_three_neighborSet`, `DigitalImage.neighborSet`,
  `digitalImage_preconnected_induce_iff_exists_digitalPath`,
  `digitalImage_connected_induce_iff_exists_digitalPath`.
- Continuity & interval paths: `digitalImage_isDigitalContinuous_iff`,
  `digitalImage_isDigitalContinuous_iff_adjOrEq`, `digitalImage_isDigitalContinuous_comp`,
  `digitalImageIntervalZero`, `digitalImageIntervalLast`, `digitalImageIntIntervalIsoPathGraph`,
  `digitalImage_exists_interval_map_iff_exists_digitalPath`,
  `digitalImage_exists_interval_continuous_iff_exists_digitalPath`,
  `digitalImage_mem_range_digitalPath_iff`, `digitalImageIntervalConcat`,
  `digitalImage_isDigitalContinuous_intervalConcat`, `digitalImage_intervalConcat_assoc`,
  `digitalImage_digitalPath_concat_eq_intervalConcat`, `digitalImage_digitalPath_concat_assoc`.
- Retractions, homotopies & isomorphisms: `digitalImage_isDigitalRetraction_iff`,
  `digitalImage_isDigitalRetract_iff`, `digitalImage_isDigitalRetract_iff_exists_endo`,
  `digitalImage_nonempty_digitalHomotopy_iff_interval`,
  `digitalImage_digitalHomotopic_iff_interval`,
  `digitalImage_pointedDigitalHomotopic_iff_interval`,
  `digitalImage_nonempty_strongDigitalHomotopy_iff_interval`,
  `digitalImage_strongDigitalHomotopic_iff_interval`,
  `digitalImage_pointedStrongDigitalHomotopic_iff_interval`,
  `digitalImage_isDigitalContractible_iff`, `digitalImage_isStrongDigitalContractible_iff`,
  `digitalImage_isPointedDigitalContractible_iff`,
  `digitalImage_isPointedStrongDigitalContractible_iff`,
  `digitalImage_isDigitalHomotopyEquiv_iff`, `digitalImage_isStrongDigitalHomotopyEquiv_iff`,
  `digitalImage_isPointedDigitalHomotopyEquiv_iff`,
  `digitalImage_isPointedStrongDigitalHomotopyEquiv_iff`,
  `digitalImage_isDigitalDeformRetraction_iff`, `digitalImage_isStrongHtpyDeformRetraction_iff`,
  `digitalImage_isFixedDeformRetraction_iff`, `digitalImage_isStrongFixedDeformRetraction_iff`,
  `digitalImage_isDigitalIso_iff`, `digitalImage_isDigitalIso_iff_exists_iso`,
  `digitalImage_nonempty_iso_iff_exists_isDigitalIso`, `preliminaries_intInterval_witness`.

## Source correspondence

- `main.tex` (`\label{prelimSec}`, lines 130–374):
  - Subsection 2.1 (lines 140–198): `card_cuAdjGraph_one_one_neighborSet`,
    `card_cuAdjGraph_two_one_neighborSet`, `card_cuAdjGraph_two_two_neighborSet`,
    `card_cuAdjGraph_three_one_neighborSet`, `card_cuAdjGraph_three_two_neighborSet`,
    `card_cuAdjGraph_three_three_neighborSet`,
    `digitalImage_connected_induce_iff_exists_digitalPath`, `DigitalImage.neighborSet`.
  - Subsection 2.2 (`\label{continuous}`, `\label{continuityPreserveAdj}`,
    `\label{compoPreservesContin}`, `\label{pathRem}`, `\label{htpy-2nd-def}`, lines 200–374):
    `digitalImage_isDigitalContinuous_iff`, `digitalImage_isDigitalContinuous_iff_adjOrEq`,
    `digitalImage_isDigitalContinuous_comp`,
    `digitalImage_exists_interval_map_iff_exists_digitalPath`, `digitalImageIntervalConcat`,
    `digitalImage_intervalConcat_assoc`, `digitalImage_digitalPath_concat_assoc`,
    `digitalImage_isDigitalRetraction_iff`, `digitalImage_digitalHomotopic_iff_interval`,
    `digitalImage_strongDigitalHomotopic_iff_interval`,
    `digitalImage_isDigitalContractible_iff`, `digitalImage_isDigitalHomotopyEquiv_iff`,
    `digitalImage_isDigitalDeformRetraction_iff`, `digitalImage_isDigitalIso_iff_exists_iso`.
-/

public section

namespace Papers.arxiv_2108_13310

open SimpleGraph

/-! ### 1. $c_u$-Adjacency Neighbor Counts and Digital Neighborhoods -/

section CuAdjNeighborCounts

private def cuAdjOffsetFinset (d u : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ)).filter
    fun z ↦ (Combinatorics.Grid.cuAdjGraph d u).Adj 0 z

private lemma mem_cuAdjOffsetFinset_iff {d u : ℕ} {z : Fin d → ℤ} :
    z ∈ cuAdjOffsetFinset d u ↔ (Combinatorics.Grid.cuAdjGraph d u).Adj 0 z := by
  rw [cuAdjOffsetFinset, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, h⟩⟩
  obtain ⟨_, _, hall⟩ := Combinatorics.Grid.cuAdj_iff.mp (Combinatorics.Grid.cuAdjGraph_adj.mp h)
  by_cases hj : |(0 : Fin d → ℤ) j - z j| = 1
  · simp only [Pi.zero_apply, zero_sub, abs_neg] at hj
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hj with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · have hz0 : (0 : Fin d → ℤ) j = z j := hall j hj
    simp only [Pi.zero_apply] at hz0; simp [← hz0]

/-- Translation invariance of $c_u$-adjacency on $\mathbb{Z}^d$: `x` and `y` are $c_u$-adjacent if
and only if `0` and `y - x` are $c_u$-adjacent. -/
theorem cuAdjGraph_adj_iff_sub {d u : ℕ} {x y : Fin d → ℤ} :
    (Combinatorics.Grid.cuAdjGraph d u).Adj x y ↔
      (Combinatorics.Grid.cuAdjGraph d u).Adj 0 (y - x) := by
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdjGraph_adj,
    Combinatorics.Grid.cuAdj_iff, Combinatorics.Grid.cuAdj_iff]
  have hne : x ≠ y ↔ (0 : Fin d → ℤ) ≠ y - x :=
    ⟨fun h h0 ↦ h (sub_eq_zero.mp h0.symm).symm, fun h hxy ↦ h (by rw [hxy, sub_self])⟩
  have hdiff : ∀ i : Fin d, |(0 : Fin d → ℤ) i - (y - x) i| = |x i - y i| := fun i ↦ by
    simp only [Pi.zero_apply, Pi.sub_apply, zero_sub, neg_sub]
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ |(0 : Fin d → ℤ) i - (y - x) i| = 1) =
      Finset.univ.filter fun i : Fin d ↦ |x i - y i| = 1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiff]
  rw [hne, hfilt]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [hdiff j]
  exact imp_congr_right fun _ ↦ by simp only [Pi.zero_apply, Pi.sub_apply]; omega

private def cuAdjOffsetEquivNeighborSet (d u : ℕ) (x : Fin d → ℤ) :
    cuAdjOffsetFinset d u ≃ (Combinatorics.Grid.cuAdjGraph d u).neighborSet x where
  toFun z := ⟨x + z.1, by
    rw [mem_neighborSet, cuAdjGraph_adj_iff_sub, add_sub_cancel_left, ← mem_cuAdjOffsetFinset_iff]
    exact z.2⟩
  invFun y := ⟨y.1 - x, by rw [mem_cuAdjOffsetFinset_iff, ← cuAdjGraph_adj_iff_sub]; exact y.2⟩
  left_inv z := Subtype.ext (add_sub_cancel_left x z.1)
  right_inv y := Subtype.ext (add_sub_cancel x y.1)

/-- Every point `x : Fin d → ℤ` has finitely many $c_u$-neighbors in $\mathbb{Z}^d$. -/
theorem cuAdjGraph_neighborSet_finite (d u : ℕ) (x : Fin d → ℤ) :
    ((Combinatorics.Grid.cuAdjGraph d u).neighborSet x).Finite := by
  have hfin : Finite ((Combinatorics.Grid.cuAdjGraph d u).neighborSet x) :=
    Finite.of_equiv (cuAdjOffsetFinset d u) (cuAdjOffsetEquivNeighborSet d u x)
  exact Set.toFinite _

private lemma card_cuAdjGraph_neighborSet_eq_offsetCard (d u : ℕ) (x : Fin d → ℤ) :
    Nat.card ((Combinatorics.Grid.cuAdjGraph d u).neighborSet x) =
      (cuAdjOffsetFinset d u).card := by
  rw [Nat.card_congr (cuAdjOffsetEquivNeighborSet d u x).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The cardinality of the $c_u$-neighborhood in $\mathbb{Z}^d$ is independent of the center
point `x`. -/
theorem card_cuAdjGraph_neighborSet_eq_zero (d u : ℕ) (x : Fin d → ℤ) :
    Nat.card ((Combinatorics.Grid.cuAdjGraph d u).neighborSet x) =
      Nat.card ((Combinatorics.Grid.cuAdjGraph d u).neighborSet 0) := by
  rw [card_cuAdjGraph_neighborSet_eq_offsetCard, card_cuAdjGraph_neighborSet_eq_offsetCard]

/-- In $\mathbb{Z}^1$, $c_1$-adjacency is $2$-adjacency: every lattice point has `2` neighbors. -/
theorem card_cuAdjGraph_one_one_neighborSet (x : Fin 1 → ℤ) :
    Nat.card ((Combinatorics.Grid.cuAdjGraph 1 1).neighborSet x) = 2 := by
  rw [card_cuAdjGraph_neighborSet_eq_offsetCard]; decide

/-- In $\mathbb{Z}^2$, $c_1$-adjacency is $4$-adjacency: every lattice point has `4` neighbors. -/
theorem card_cuAdjGraph_two_one_neighborSet (x : Fin 2 → ℤ) :
    Nat.card ((Combinatorics.Grid.cuAdjGraph 2 1).neighborSet x) = 4 := by
  rw [card_cuAdjGraph_neighborSet_eq_offsetCard]; decide

/-- In $\mathbb{Z}^2$, $c_2$-adjacency is $8$-adjacency: every lattice point has `8` neighbors. -/
theorem card_cuAdjGraph_two_two_neighborSet (x : Fin 2 → ℤ) :
    Nat.card ((Combinatorics.Grid.cuAdjGraph 2 2).neighborSet x) = 8 := by
  rw [card_cuAdjGraph_neighborSet_eq_offsetCard]; decide

/-- In $\mathbb{Z}^3$, $c_1$-adjacency is $6$-adjacency: every lattice point has `6` neighbors. -/
theorem card_cuAdjGraph_three_one_neighborSet (x : Fin 3 → ℤ) :
    Nat.card ((Combinatorics.Grid.cuAdjGraph 3 1).neighborSet x) = 6 := by
  rw [card_cuAdjGraph_neighborSet_eq_offsetCard]; decide

/-- In $\mathbb{Z}^3$, $c_2$-adjacency is $18$-adjacency: every lattice point has `18` neighbors. -/
theorem card_cuAdjGraph_three_two_neighborSet (x : Fin 3 → ℤ) :
    Nat.card ((Combinatorics.Grid.cuAdjGraph 3 2).neighborSet x) = 18 := by
  rw [card_cuAdjGraph_neighborSet_eq_offsetCard]; decide

/-- In $\mathbb{Z}^3$, $c_3$-adjacency is $26$-adjacency: every lattice point has `26` neighbors. -/
theorem card_cuAdjGraph_three_three_neighborSet (x : Fin 3 → ℤ) :
    Nat.card ((Combinatorics.Grid.cuAdjGraph 3 3).neighborSet x) = 26 := by
  rw [card_cuAdjGraph_neighborSet_eq_offsetCard]; decide

end CuAdjNeighborCounts

section DigitalNeighborhood

variable {n : ℕ}

/-- The digital neighborhood $N(X, x, \kappa) = \{y \in X \mid x \leftrightarrow_\kappa y\}$ of a
point `x` in a digital image `X`. -/
@[expose] def DigitalImage.neighborSet (X : DigitalImage n) (x : X.carrier) : Set X.carrier :=
  X.adj.neighborSet x

/-- Definitional unfolding of `Papers.arxiv_2108_13310.DigitalImage.neighborSet`. -/
theorem DigitalImage.neighborSet_def (X : DigitalImage n) (x : X.carrier) :
    DigitalImage.neighborSet X x = X.adj.neighborSet x := rfl

@[simp, grind =] theorem DigitalImage.mem_neighborSet_iff {X : DigitalImage n}
    {x y : X.carrier} : y ∈ DigitalImage.neighborSet X x ↔ X.adj.Adj x y :=
  mem_neighborSet X.adj x y

/-- No point of a digital image belongs to its own open digital neighborhood $N(X, x, \kappa)$. -/
theorem DigitalImage.notMem_neighborSet_self (X : DigitalImage n) (x : X.carrier) :
    x ∉ DigitalImage.neighborSet X x := by
  rw [DigitalImage.mem_neighborSet_iff]; exact X.adj.loopless.irrefl x

/-- Symmetry of membership in `Papers.arxiv_2108_13310.DigitalImage.neighborSet`. -/
theorem DigitalImage.mem_neighborSet_comm {X : DigitalImage n} {x y : X.carrier} :
    y ∈ DigitalImage.neighborSet X x ↔ x ∈ DigitalImage.neighborSet X y := by
  rw [DigitalImage.mem_neighborSet_iff, DigitalImage.mem_neighborSet_iff]
  exact X.adj.adj_comm x y

/-- A subset `Y` of a digital image `X` induces a preconnected subgraph if and only if every pair
of points in `Y` is joined by a digital path in `X` whose vertices lie in `Y`. -/
theorem digitalImage_preconnected_induce_iff_exists_digitalPath {X : DigitalImage n}
    {Y : Set X.carrier} :
    (X.adj.induce Y).Preconnected ↔
      ∀ ⦃a : X.carrier⦄, a ∈ Y → ∀ ⦃b : X.carrier⦄, b ∈ Y →
        ∃ (m : ℕ) (p : DigitalPath X.adj m a b), ∀ i : Fin (m + 1), p i ∈ Y :=
  preconnected_induce_iff_exists_digitalPath

/-- A subset `Y` of a digital image `X` induces a connected subgraph if and only if `Y` is
nonempty and every pair of points in `Y` is joined by a digital path in `X` remaining inside `Y`. -/
theorem digitalImage_connected_induce_iff_exists_digitalPath {X : DigitalImage n}
    {Y : Set X.carrier} :
    (X.adj.induce Y).Connected ↔
      Y.Nonempty ∧ ∀ ⦃a : X.carrier⦄, a ∈ Y → ∀ ⦃b : X.carrier⦄, b ∈ Y →
        ∃ (m : ℕ) (p : DigitalPath X.adj m a b), ∀ i : Fin (m + 1), p i ∈ Y :=
  ⟨fun h ↦ let ⟨⟨y, hy⟩⟩ := h.nonempty
    ⟨⟨y, hy⟩, preconnected_induce_iff_exists_digitalPath.mp h.preconnected⟩,
    fun ⟨⟨y, hy⟩, hpath⟩ ↦
      { preconnected := preconnected_induce_iff_exists_digitalPath.mpr hpath
        nonempty := ⟨⟨y, hy⟩⟩ }⟩

end DigitalNeighborhood

/-! ### 2. Digital Continuity, Interval Paths, and Path Concatenation -/

section DigitalContinuity

/-- A function `f : X.carrier → Y.carrier` between digital images is digitally continuous if and
only if it maps every nonempty connected subset of `X` to a connected subset of `Y`. -/
theorem digitalImage_isDigitalContinuous_iff {n₁ n₂ : ℕ} {X : DigitalImage n₁}
    {Y : DigitalImage n₂} {f : X.carrier → Y.carrier} :
    X.adj.IsDigitalContinuous Y.adj f ↔
      ∀ A : Set X.carrier, (X.adj.induce A).Connected → (Y.adj.induce (f '' A)).Connected := by
  refine ⟨fun hf _ hA ↦ hf.connected_image hA, fun h ↦ ?_⟩
  rw [isDigitalContinuous_def]
  intro A hpre u v
  obtain ⟨a, ha, _⟩ := u.2
  exact (h A { preconnected := hpre, nonempty := ⟨⟨a, ha⟩⟩ }).preconnected u v

/-- A function `f : X.carrier → Y.carrier` between digital images is digitally continuous if and
only if adjacent points in `X` map to adjacent or equal points in `Y`. -/
theorem digitalImage_isDigitalContinuous_iff_adjOrEq {n₁ n₂ : ℕ} {X : DigitalImage n₁}
    {Y : DigitalImage n₂} {f : X.carrier → Y.carrier} :
    X.adj.IsDigitalContinuous Y.adj f ↔
      ∀ ⦃x x' : X.carrier⦄, X.adj.Adj x x' → Y.adj.AdjOrEq (f x) (f x') :=
  isDigitalContinuous_iff_adjOrEq

/-- Composition of digitally continuous functions between digital images is digitally continuous. -/
theorem digitalImage_isDigitalContinuous_comp {n₁ n₂ n₃ : ℕ} {X : DigitalImage n₁}
    {Y : DigitalImage n₂} {W : DigitalImage n₃} {f : X.carrier → Y.carrier}
    {g : Y.carrier → W.carrier} (hf : X.adj.IsDigitalContinuous Y.adj f)
    (hg : Y.adj.IsDigitalContinuous W.adj g) :
    X.adj.IsDigitalContinuous W.adj (g ∘ f) :=
  hg.comp hf

end DigitalContinuity

section IntervalPaths

@[grind =] theorem digitalImage_intIntervalDigitalImage_carrier (a b : ℤ) (hab : a ≤ b) :
    (intIntervalDigitalImage a b hab).carrier = Combinatorics.Grid.intInterval a b := rfl

@[grind =] theorem digitalImage_intIntervalDigitalImage_adj (a b : ℤ) (hab : a ≤ b) :
    (intIntervalDigitalImage a b hab).adj =
      (Combinatorics.Grid.cuAdjGraph 1 1).induce (Combinatorics.Grid.intInterval a b) := rfl

/-- Left endpoint `0` of the 1D digital interval $[0, m]_{\mathbb{Z}}$. -/
@[expose] def digitalImageIntervalZero (m : ℕ) :
    (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier :=
  ⟨0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, Int.natCast_nonneg m⟩⟩

/-- Definitional unfolding of `SimpleGraph.digitalImageIntervalZero`. -/
theorem digitalImageIntervalZero_def (m : ℕ) :
    digitalImageIntervalZero m =
      ⟨0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, Int.natCast_nonneg m⟩⟩ := rfl

@[simp, grind =] theorem digitalImageIntervalZero_coe_apply (m : ℕ) (j : Fin 1) :
    (digitalImageIntervalZero m).1 j = 0 := rfl

/-- Right endpoint `m` of the 1D digital interval $[0, m]_{\mathbb{Z}}$. -/
@[expose] def digitalImageIntervalLast (m : ℕ) :
    (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier :=
  ⟨fun _ ↦ (m : ℤ), Combinatorics.Grid.mem_intInterval.mpr ⟨Int.natCast_nonneg m, le_rfl⟩⟩

/-- Definitional unfolding of `SimpleGraph.digitalImageIntervalLast`. -/
theorem digitalImageIntervalLast_def (m : ℕ) :
    digitalImageIntervalLast m =
      ⟨fun _ ↦ (m : ℤ), Combinatorics.Grid.mem_intInterval.mpr ⟨Int.natCast_nonneg m, le_rfl⟩⟩ :=
  rfl

@[simp, grind =] theorem digitalImageIntervalLast_coe_apply (m : ℕ) (j : Fin 1) :
    (digitalImageIntervalLast m).1 j = (m : ℤ) := rfl

/-- Canonical graph isomorphism between the digital interval $[0, m]_{\mathbb{Z}}$ with
$c_1$-adjacency and `SimpleGraph.pathGraph (m + 1)`. -/
@[expose] def digitalImageIntIntervalIsoPathGraph (m : ℕ) :
    (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj ≃g pathGraph (m + 1) where
  toEquiv :=
    { toFun := fun t ↦ ⟨(t.1 0).toNat, by
        obtain ⟨_, hm⟩ := Combinatorics.Grid.mem_intInterval.mp t.2; omega⟩
      invFun := fun i ↦ ⟨fun _ ↦ (i.1 : ℤ),
        Combinatorics.Grid.mem_intInterval.mpr ⟨Int.natCast_nonneg i.1, by omega⟩⟩
      left_inv := fun t ↦ Subtype.ext (funext fun j ↦ by
        obtain ⟨h0, _⟩ := Combinatorics.Grid.mem_intInterval.mp t.2
        rw [Fin.eq_zero j]; dsimp only; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  map_rel_iff' {t₀ t₁} := by
    have hiso := (Combinatorics.Grid.intIntervalIsoPathGraph 0 (m : ℤ)).map_rel_iff
      (a := ⟨t₀.1, t₀.2⟩) (b := ⟨t₁.1, t₁.2⟩)
    rw [pathGraph_adj] at hiso ⊢
    change ((t₀.1 0).toNat + 1 = (t₁.1 0).toNat ∨ (t₁.1 0).toNat + 1 = (t₀.1 0).toNat) ↔
      ((Combinatorics.Grid.cuAdjGraph 1 1).induce
        (Combinatorics.Grid.intInterval 0 (m : ℤ))).Adj ⟨t₀.1, t₀.2⟩ ⟨t₁.1, t₁.2⟩
    simpa only [Combinatorics.Grid.intIntervalIsoPathGraph_apply, sub_zero] using hiso

@[simp, grind =] theorem digitalImageIntIntervalIsoPathGraph_apply (m : ℕ)
    (t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier) :
    (digitalImageIntIntervalIsoPathGraph m t).1 = (t.1 0).toNat := rfl

@[simp, grind =] theorem digitalImageIntIntervalIsoPathGraph_symm_apply (m : ℕ) (i : Fin (m + 1))
    (j : Fin 1) :
    ((digitalImageIntIntervalIsoPathGraph m).symm i).1 j = (i.1 : ℤ) := rfl

@[simp] theorem digitalImageIntIntervalIsoPathGraph_zero (m : ℕ) :
    digitalImageIntIntervalIsoPathGraph m (digitalImageIntervalZero m) = 0 :=
  Fin.ext rfl

@[simp] theorem digitalImageIntIntervalIsoPathGraph_last (m : ℕ) :
    digitalImageIntIntervalIsoPathGraph m (digitalImageIntervalLast m) = Fin.last m :=
  Fin.ext (by
    rw [digitalImageIntIntervalIsoPathGraph_apply, digitalImageIntervalLast_coe_apply,
      Fin.val_last, Int.toNat_natCast])

@[simp] theorem digitalImageIntIntervalIsoPathGraph_symm_zero (m : ℕ) :
    (digitalImageIntIntervalIsoPathGraph m).symm 0 = digitalImageIntervalZero m :=
  (digitalImageIntIntervalIsoPathGraph m).toEquiv.symm_apply_eq.mpr
    (digitalImageIntIntervalIsoPathGraph_zero m).symm

@[simp] theorem digitalImageIntIntervalIsoPathGraph_symm_last (m : ℕ) :
    (digitalImageIntIntervalIsoPathGraph m).symm (Fin.last m) = digitalImageIntervalLast m :=
  (digitalImageIntIntervalIsoPathGraph m).toEquiv.symm_apply_eq.mpr
    (digitalImageIntIntervalIsoPathGraph_last m).symm

private lemma iso_adjOrEq_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {x y : V} : H.AdjOrEq (e x) (e y) ↔ G.AdjOrEq x y := by
  rw [adjOrEq_iff, adjOrEq_iff, e.map_rel_iff, e.injective.eq_iff]

/-- A subset `P` of a digital image `X` is the range of a $(c_1, \kappa)$-continuous map
$[0, m]_{\mathbb{Z}} \to X$ sending `0` to `a` and `m` to `b` if and only if `P = Set.range p`
for some `p : DigitalPath X.adj m a b`. -/
theorem digitalImage_exists_interval_map_iff_exists_digitalPath {n : ℕ} {X : DigitalImage n}
    {m : ℕ} {a b : X.carrier} {P : Set X.carrier} :
    (∃ q : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier → X.carrier,
      (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.IsDigitalContinuous X.adj q ∧
        q (digitalImageIntervalZero m) = a ∧ q (digitalImageIntervalLast m) = b ∧
        Set.range q = P) ↔
      ∃ p : DigitalPath X.adj m a b, P = Set.range p := by
  let e := digitalImageIntIntervalIsoPathGraph m
  constructor
  · rintro ⟨q, hq, h0, hm, hrange⟩
    refine ⟨⟨fun i ↦ q (e.symm i), fun {i j} hij ↦ hq.adjOrEq (e.symm.map_rel_iff.mpr hij),
      by simpa [e] using h0, by simpa [e] using hm⟩, ?_⟩
    rw [← hrange]; ext y; simp only [DigitalPath.coe_mk, Set.mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨e t, by rw [e.symm_apply_apply]; exact ht⟩,
      fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩⟩
  · rintro ⟨p, rfl⟩
    refine ⟨fun t ↦ p (e t), isDigitalContinuous_iff_adjOrEq.mpr fun t₀ t₁ ht ↦
      p.map_adjOrEq (e.map_rel_iff.mpr ht), by simp [e], by simp [e], ?_⟩
    ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨e t, ht⟩,
      fun ⟨i, hi⟩ ↦ ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩⟩

/-- Unpointed interval-path characterization: `P` is the image of $[0, m]_{\mathbb{Z}}$ under a
$(c_1, \kappa)$-continuous map into `X` if and only if `P = Set.range p` for a digital path `p`
of step length `m` in `X`. -/
theorem digitalImage_exists_interval_continuous_iff_exists_digitalPath {n : ℕ}
    {X : DigitalImage n} {m : ℕ} {P : Set X.carrier} :
    (∃ q : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier → X.carrier,
      (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.IsDigitalContinuous X.adj q ∧
        Set.range q = P) ↔
      ∃ (a b : X.carrier) (p : DigitalPath X.adj m a b), P = Set.range p :=
  ⟨fun ⟨q, hq, hrange⟩ ↦ ⟨q (digitalImageIntervalZero m), q (digitalImageIntervalLast m),
    digitalImage_exists_interval_map_iff_exists_digitalPath.mp ⟨q, hq, rfl, rfl, hrange⟩⟩,
    fun ⟨_, _, p, hp⟩ ↦
      let ⟨q, hq, _, _, hrange⟩ := digitalImage_exists_interval_map_iff_exists_digitalPath.mpr
        ⟨p, hp⟩
      ⟨q, hq, hrange⟩⟩

/-- Membership in the range of a `SimpleGraph.DigitalPath` expressed over the integer interval
$[0, m]_{\mathbb{Z}}$. -/
theorem digitalImage_mem_range_digitalPath_iff {n : ℕ} {X : DigitalImage n} {m : ℕ}
    {a b x : X.carrier} (p : DigitalPath X.adj m a b) :
    x ∈ Set.range p ↔
      ∃ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
        p (digitalImageIntIntervalIsoPathGraph m t) = x := by
  rw [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨(digitalImageIntIntervalIsoPathGraph m).symm i, ?_⟩,
    fun ⟨t, ht⟩ ↦ ⟨digitalImageIntIntervalIsoPathGraph m t, ht⟩⟩
  rw [(digitalImageIntIntervalIsoPathGraph m).apply_symm_apply]; exact hi

/-- Piecewise concatenation $p_1 \cdot p_2 : [0, m_1 + m_2]_{\mathbb{Z}} \to \alpha$ of two
interval-indexed functions $p_1 : [0, m_1]_{\mathbb{Z}} \to \alpha$ and
$p_2 : [0, m_2]_{\mathbb{Z}} \to \alpha$. -/
@[expose] def digitalImageIntervalConcat {α : Type*} {m₁ m₂ : ℕ}
    (p₁ : (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).carrier → α)
    (p₂ : (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).carrier → α)
    (t : (intIntervalDigitalImage 0 ((m₁ + m₂ : ℕ) : ℤ)
      (Int.natCast_nonneg (m₁ + m₂))).carrier) : α :=
  if ht : t.1 0 ≤ (m₁ : ℤ) then
    p₁ ⟨t.1, Combinatorics.Grid.mem_intInterval.mpr
      ⟨(Combinatorics.Grid.mem_intInterval.mp t.2).1, ht⟩⟩
  else
    p₂ ⟨fun _ ↦ t.1 0 - (m₁ : ℤ), Combinatorics.Grid.mem_intInterval.mpr (by
      obtain ⟨_, hle⟩ := Combinatorics.Grid.mem_intInterval.mp t.2
      push Not at ht; exact ⟨by omega, by omega⟩)⟩

/-- Definitional unfolding of `SimpleGraph.digitalImageIntervalConcat`. -/
theorem digitalImageIntervalConcat_def {α : Type*} {m₁ m₂ : ℕ}
    (p₁ : (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).carrier → α)
    (p₂ : (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).carrier → α)
    (t : (intIntervalDigitalImage 0 ((m₁ + m₂ : ℕ) : ℤ)
      (Int.natCast_nonneg (m₁ + m₂))).carrier) :
    digitalImageIntervalConcat p₁ p₂ t =
      if ht : t.1 0 ≤ (m₁ : ℤ) then
        p₁ ⟨t.1, Combinatorics.Grid.mem_intInterval.mpr
          ⟨(Combinatorics.Grid.mem_intInterval.mp t.2).1, ht⟩⟩
      else
        p₂ ⟨fun _ ↦ t.1 0 - (m₁ : ℤ), Combinatorics.Grid.mem_intInterval.mpr (by
          obtain ⟨_, hle⟩ := Combinatorics.Grid.mem_intInterval.mp t.2
          push Not at ht; exact ⟨by omega, by omega⟩)⟩ := rfl

/-- For `t ≤ m₁`, `SimpleGraph.digitalImageIntervalConcat` agrees with `p₁`. -/
theorem digitalImageIntervalConcat_apply_le {α : Type*} {m₁ m₂ : ℕ}
    (p₁ : (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).carrier → α)
    (p₂ : (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).carrier → α)
    {t : (intIntervalDigitalImage 0 ((m₁ + m₂ : ℕ) : ℤ) (Int.natCast_nonneg (m₁ + m₂))).carrier}
    (ht : t.1 0 ≤ (m₁ : ℤ)) :
    digitalImageIntervalConcat p₁ p₂ t =
      p₁ ⟨t.1, Combinatorics.Grid.mem_intInterval.mpr
        ⟨(Combinatorics.Grid.mem_intInterval.mp t.2).1, ht⟩⟩ := by
  simp only [digitalImageIntervalConcat, ht, ↓reduceDIte]

private lemma digitalImageIntervalConcat_apply_gt {α : Type*} {m₁ m₂ : ℕ}
    (p₁ : (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).carrier → α)
    (p₂ : (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).carrier → α)
    {t : (intIntervalDigitalImage 0 ((m₁ + m₂ : ℕ) : ℤ) (Int.natCast_nonneg (m₁ + m₂))).carrier}
    (ht : ¬ t.1 0 ≤ (m₁ : ℤ)) :
    digitalImageIntervalConcat p₁ p₂ t =
      p₂ ⟨fun _ ↦ t.1 0 - (m₁ : ℤ), Combinatorics.Grid.mem_intInterval.mpr (by
        obtain ⟨_, hle⟩ := Combinatorics.Grid.mem_intInterval.mp t.2
        push Not at ht; exact ⟨by omega, by omega⟩)⟩ := by
  simp only [digitalImageIntervalConcat, ht, ↓reduceDIte]

/-- When $p_1(m_1) = p_2(0)$, `SimpleGraph.digitalImageIntervalConcat` agrees with
$t \mapsto p_2(t - m_1)$ for all $m_1 \le t \le m_1 + m_2$. -/
theorem digitalImageIntervalConcat_apply_ge {α : Type*} {m₁ m₂ : ℕ}
    {p₁ : (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).carrier → α}
    {p₂ : (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).carrier → α}
    (hjoin : p₁ (digitalImageIntervalLast m₁) = p₂ (digitalImageIntervalZero m₂))
    {t : (intIntervalDigitalImage 0 ((m₁ + m₂ : ℕ) : ℤ) (Int.natCast_nonneg (m₁ + m₂))).carrier}
    (ht : (m₁ : ℤ) ≤ t.1 0) :
    digitalImageIntervalConcat p₁ p₂ t =
      p₂ ⟨fun _ ↦ t.1 0 - (m₁ : ℤ), Combinatorics.Grid.mem_intInterval.mpr
        ⟨by omega, by have := (Combinatorics.Grid.mem_intInterval.mp t.2).2; omega⟩⟩ := by
  by_cases hle : t.1 0 ≤ (m₁ : ℤ)
  · rw [digitalImageIntervalConcat_apply_le p₁ p₂ hle]
    have htEq : t.1 0 = (m₁ : ℤ) := le_antisymm hle ht
    have hL : (⟨t.1, Combinatorics.Grid.mem_intInterval.mpr
        ⟨(Combinatorics.Grid.mem_intInterval.mp t.2).1, hle⟩⟩ :
        (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).carrier) =
        digitalImageIntervalLast m₁ :=
      Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j, htEq]; rfl)
    have hR : (⟨fun _ ↦ t.1 0 - (m₁ : ℤ), Combinatorics.Grid.mem_intInterval.mpr
        ⟨by omega, by have := (Combinatorics.Grid.mem_intInterval.mp t.2).2; omega⟩⟩ :
        (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).carrier) =
        digitalImageIntervalZero m₂ :=
      Subtype.ext (funext fun _ ↦ by simp [htEq])
    rw [hL, hR, hjoin]
  · exact digitalImageIntervalConcat_apply_gt p₁ p₂ hle

/-- Under `digitalImageIntIntervalIsoPathGraph`, `DigitalPath.concat` corresponds directly to
`digitalImageIntervalConcat`. -/
theorem digitalImage_digitalPath_concat_eq_intervalConcat {n : ℕ} {X : DigitalImage n}
    {m₁ m₂ : ℕ} {a b c : X.carrier} (p₁ : DigitalPath X.adj m₁ a b)
    (p₂ : DigitalPath X.adj m₂ b c)
    (t : (intIntervalDigitalImage 0 ((m₁ + m₂ : ℕ) : ℤ) (Int.natCast_nonneg (m₁ + m₂))).carrier) :
    (p₁.concat p₂) (digitalImageIntIntervalIsoPathGraph (m₁ + m₂) t) =
      digitalImageIntervalConcat
        (fun s ↦ p₁ (digitalImageIntIntervalIsoPathGraph m₁ s))
        (fun s ↦ p₂ (digitalImageIntIntervalIsoPathGraph m₂ s)) t := by
  obtain ⟨ht0, htm⟩ := Combinatorics.Grid.mem_intInterval.mp t.2
  by_cases hle : t.1 0 ≤ (m₁ : ℤ)
  · have hfin : (digitalImageIntIntervalIsoPathGraph (m₁ + m₂) t).1 ≤ m₁ := by
      rw [digitalImageIntIntervalIsoPathGraph_apply]; omega
    rw [p₁.concat_apply_le p₂ hfin, digitalImageIntervalConcat_apply_le _ _ hle]; rfl
  · push Not at hle
    have hfin : m₁ ≤ (digitalImageIntIntervalIsoPathGraph (m₁ + m₂) t).1 := by
      rw [digitalImageIntIntervalIsoPathGraph_apply]; omega
    have hjoin : p₁ (digitalImageIntIntervalIsoPathGraph m₁ (digitalImageIntervalLast m₁)) =
        p₂ (digitalImageIntIntervalIsoPathGraph m₂ (digitalImageIntervalZero m₂)) := by simp
    rw [p₁.concat_apply_ge p₂ hfin, digitalImageIntervalConcat_apply_ge hjoin hle.le]
    congr 1; apply Fin.ext
    simp only [digitalImageIntIntervalIsoPathGraph_apply]; omega

/-- Concatenation of $(c_1, \kappa)$-continuous interval paths $p_1 : [0, m_1]_{\mathbb{Z}} \to X$
and $p_2 : [0, m_2]_{\mathbb{Z}} \to X$ with $p_1(m_1) = p_2(0)$ is $(c_1, \kappa)$-continuous on
$[0, m_1 + m_2]_{\mathbb{Z}}$. -/
theorem digitalImage_isDigitalContinuous_intervalConcat {n : ℕ} {X : DigitalImage n}
    {m₁ m₂ : ℕ}
    {p₁ : (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).carrier → X.carrier}
    {p₂ : (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).carrier → X.carrier}
    (hp₁ : (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).adj.IsDigitalContinuous
      X.adj p₁)
    (hp₂ : (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).adj.IsDigitalContinuous
      X.adj p₂)
    (hjoin : p₁ (digitalImageIntervalLast m₁) = p₂ (digitalImageIntervalZero m₂)) :
    (intIntervalDigitalImage 0 ((m₁ + m₂ : ℕ) : ℤ)
      (Int.natCast_nonneg (m₁ + m₂))).adj.IsDigitalContinuous X.adj
      (digitalImageIntervalConcat p₁ p₂) := by
  let e₁ := digitalImageIntIntervalIsoPathGraph m₁
  let e₂ := digitalImageIntIntervalIsoPathGraph m₂
  let e₁₂ := digitalImageIntIntervalIsoPathGraph (m₁ + m₂)
  let q₁ : DigitalPath X.adj m₁ (p₁ (digitalImageIntervalZero m₁))
      (p₁ (digitalImageIntervalLast m₁)) :=
    ⟨fun i ↦ p₁ (e₁.symm i), fun hij ↦ hp₁.adjOrEq (e₁.symm.map_rel_iff.mpr hij),
      by simp [e₁], by simp [e₁]⟩
  let q₂ : DigitalPath X.adj m₂ (p₁ (digitalImageIntervalLast m₁))
      (p₂ (digitalImageIntervalLast m₂)) :=
    ⟨fun i ↦ p₂ (e₂.symm i), fun hij ↦ hp₂.adjOrEq (e₂.symm.map_rel_iff.mpr hij),
      by simp [e₂, hjoin], by simp [e₂]⟩
  have hEq : digitalImageIntervalConcat p₁ p₂ = fun t ↦ (q₁.concat q₂) (e₁₂ t) := by
    funext t
    change digitalImageIntervalConcat p₁ p₂ t =
      (q₁.concat q₂) (digitalImageIntIntervalIsoPathGraph (m₁ + m₂) t)
    rw [digitalImage_digitalPath_concat_eq_intervalConcat]
    congr 1
    · funext s; exact congrArg p₁ (e₁.symm_apply_apply s).symm
    · funext s; exact congrArg p₂ (e₂.symm_apply_apply s).symm
  rw [hEq, isDigitalContinuous_iff_adjOrEq]
  exact fun _ _ ht ↦ (q₁.concat q₂).map_adjOrEq (e₁₂.map_rel_iff.mpr ht)

/-- Associativity of interval-indexed path concatenation: `(p₁ · p₂) · p₃` and `p₁ · (p₂ · p₃)`
take identical values at every integer point in $[0, m_1 + m_2 + m_3]_{\mathbb{Z}}$. -/
theorem digitalImage_intervalConcat_assoc {α : Type*} {m₁ m₂ m₃ : ℕ}
    (p₁ : (intIntervalDigitalImage 0 (m₁ : ℤ) (Int.natCast_nonneg m₁)).carrier → α)
    (p₂ : (intIntervalDigitalImage 0 (m₂ : ℤ) (Int.natCast_nonneg m₂)).carrier → α)
    (p₃ : (intIntervalDigitalImage 0 (m₃ : ℤ) (Int.natCast_nonneg m₃)).carrier → α)
    (t : (intIntervalDigitalImage 0 ((m₁ + m₂ + m₃ : ℕ) : ℤ)
      (Int.natCast_nonneg (m₁ + m₂ + m₃))).carrier) :
    digitalImageIntervalConcat (digitalImageIntervalConcat p₁ p₂) p₃ t =
      digitalImageIntervalConcat p₁ (digitalImageIntervalConcat p₂ p₃)
        ⟨t.1, Combinatorics.Grid.mem_intInterval.mpr (by
          obtain ⟨h0, hle⟩ := Combinatorics.Grid.mem_intInterval.mp t.2
          exact ⟨h0, by push_cast at hle ⊢; omega⟩)⟩ := by
  let t' : (intIntervalDigitalImage 0 ((m₁ + (m₂ + m₃) : ℕ) : ℤ)
      (Int.natCast_nonneg (m₁ + (m₂ + m₃)))).carrier :=
    ⟨t.1, Combinatorics.Grid.mem_intInterval.mpr (by
      obtain ⟨h0, hle⟩ := Combinatorics.Grid.mem_intInterval.mp t.2
      exact ⟨h0, by push_cast at hle ⊢; omega⟩)⟩
  change digitalImageIntervalConcat (digitalImageIntervalConcat p₁ p₂) p₃ t =
    digitalImageIntervalConcat p₁ (digitalImageIntervalConcat p₂ p₃) t'
  by_cases ht₁ : t.1 0 ≤ (m₁ : ℤ)
  · have ht₁₂ : t.1 0 ≤ ((m₁ + m₂ : ℕ) : ℤ) := by push_cast; omega
    have ht'₁ : t'.1 0 ≤ (m₁ : ℤ) := ht₁
    rw [digitalImageIntervalConcat_apply_le _ p₃ ht₁₂,
      digitalImageIntervalConcat_apply_le p₁ p₂ ht₁,
      digitalImageIntervalConcat_apply_le p₁ _ ht'₁]
  · have ht'₁ : ¬ t'.1 0 ≤ (m₁ : ℤ) := ht₁
    rw [digitalImageIntervalConcat_apply_gt p₁ _ ht'₁]
    by_cases ht₁₂ : t.1 0 ≤ ((m₁ + m₂ : ℕ) : ℤ)
    · have hsub : t.1 0 - (m₁ : ℤ) ≤ (m₂ : ℤ) := by push_cast at ht₁₂; omega
      rw [digitalImageIntervalConcat_apply_le _ p₃ ht₁₂,
        digitalImageIntervalConcat_apply_gt p₁ p₂ ht₁,
        digitalImageIntervalConcat_apply_le p₂ p₃ hsub]
    · have hsub : ¬ t'.1 0 - (m₁ : ℤ) ≤ (m₂ : ℤ) := by
        change ¬ t.1 0 - (m₁ : ℤ) ≤ (m₂ : ℤ); push_cast at ht₁₂; omega
      rw [digitalImageIntervalConcat_apply_gt _ p₃ ht₁₂,
        digitalImageIntervalConcat_apply_gt p₂ p₃ hsub]
      congr 1; apply Subtype.ext; funext _; dsimp only [t']; push_cast; ring

/-- Associativity of digital path concatenation in a digital image `X`. -/
theorem digitalImage_digitalPath_concat_assoc {n : ℕ} {X : DigitalImage n} {m₁ m₂ m₃ : ℕ}
    {a b c d : X.carrier} (p₁ : DigitalPath X.adj m₁ a b) (p₂ : DigitalPath X.adj m₂ b c)
    (p₃ : DigitalPath X.adj m₃ c d) (i : Fin (m₁ + m₂ + m₃ + 1)) :
    ((p₁.concat p₂).concat p₃) i =
      (p₁.concat (p₂.concat p₃)) (i.cast (congrArg (· + 1) (add_assoc m₁ m₂ m₃))) :=
  p₁.concat_assoc p₂ p₃ i

end IntervalPaths

/-! ### 3. Retractions, Homotopies, Contractibility, Deformation Retractions, and Isomorphisms -/

section Retractions

variable {n : ℕ} {X : DigitalImage n} {Y : Set X.carrier}

/-- A digital map `r : DigitalMap X.adj (X.adj.induce Y)` on a digital image `X` is a retraction
onto `Y` if and only if its restriction to `Y` is the identity on `Y`. -/
theorem digitalImage_isDigitalRetraction_iff {r : DigitalMap X.adj (X.adj.induce Y)} :
    X.adj.IsDigitalRetraction Y r ↔ ∀ y : Y, r y = y :=
  isDigitalRetraction_iff

/-- A subset `Y` of a digital image `X` is a $\kappa$-retract of `X` if and only if there exists a
digitally continuous map `r : X.carrier → Y` fixing every point of `Y`. -/
theorem digitalImage_isDigitalRetract_iff :
    X.adj.IsDigitalRetract Y ↔
      ∃ r : X.carrier → Y, X.adj.IsDigitalContinuous (X.adj.induce Y) r ∧ ∀ y : Y, r y = y := by
  rw [isDigitalRetract_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, r.isDigitalContinuous, isDigitalRetraction_iff.mp hr⟩,
    fun ⟨r, hr, hfix⟩ ↦ ⟨⟨r, fun hab ↦ hr.adjOrEq hab⟩, isDigitalRetraction_iff.mpr hfix⟩⟩

/-- Endomorphism characterization of a $\kappa$-retract on a digital image `X`: `Y` is a retract of
`X` if and only if there exists a $\kappa$-continuous map `r : X.carrier → X.carrier` with range in
`Y` fixing every point of `Y`. -/
theorem digitalImage_isDigitalRetract_iff_exists_endo :
    X.adj.IsDigitalRetract Y ↔
      ∃ r : X.carrier → X.carrier,
        X.adj.IsDigitalContinuous X.adj r ∧ Set.range r ⊆ Y ∧ ∀ y ∈ Y, r y = y := by
  rw [isDigitalRetract_iff_exists_endo]
  exact ⟨fun ⟨r, hsub, hfix⟩ ↦ ⟨r, r.isDigitalContinuous, hsub, hfix⟩,
    fun ⟨r, hr, hsub, hfix⟩ ↦ ⟨⟨r, fun hab ↦ hr.adjOrEq hab⟩, hsub, hfix⟩⟩

end Retractions

section Homotopies

variable {n₁ n₂ : ℕ} {X : DigitalImage n₁} {Y : DigitalImage n₂}

private def digitalHomotopyToInterval {f g : DigitalMap X.adj Y.adj} {m : ℕ}
    (H : DigitalHomotopy X.adj Y.adj f g m)
    (p : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier) :
    Y.carrier :=
  H p.1 (digitalImageIntIntervalIsoPathGraph m p.2)

private lemma digitalHomotopyToInterval_props {f g : DigitalMap X.adj Y.adj} {m : ℕ}
    (H : DigitalHomotopy X.adj Y.adj f g m) :
    (∀ x : X.carrier, digitalHomotopyToInterval H (x, digitalImageIntervalZero m) = f x) ∧
    (∀ x : X.carrier, digitalHomotopyToInterval H (x, digitalImageIntervalLast m) = g x) ∧
    (∀ x : X.carrier,
      (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.IsDigitalContinuous
        Y.adj (fun t ↦ digitalHomotopyToInterval H (x, t))) ∧
    (∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
      X.adj.IsDigitalContinuous Y.adj (fun x ↦ digitalHomotopyToInterval H (x, t))) :=
  ⟨fun x ↦ by simp [digitalHomotopyToInterval],
    fun x ↦ by simp [digitalHomotopyToInterval],
    fun x ↦ isDigitalContinuous_iff_adjOrEq.mpr fun _ _ ht ↦
      H.adj_time x ((digitalImageIntIntervalIsoPathGraph m).map_rel_iff.mpr ht),
    fun t ↦ isDigitalContinuous_iff_adjOrEq.mpr fun _ _ hx ↦
      H.adj_space (digitalImageIntIntervalIsoPathGraph m t) hx⟩

private def digitalHomotopyOfInterval {f g : DigitalMap X.adj Y.adj} {m : ℕ} (hm : 0 < m)
    (F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
      Y.carrier)
    (h0 : ∀ x : X.carrier, F (x, digitalImageIntervalZero m) = f x)
    (hlast : ∀ x : X.carrier, F (x, digitalImageIntervalLast m) = g x)
    (htime : ∀ x : X.carrier,
      (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.IsDigitalContinuous
        Y.adj (fun t ↦ F (x, t)))
    (hspace : ∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
      X.adj.IsDigitalContinuous Y.adj (fun x ↦ F (x, t))) :
    DigitalHomotopy X.adj Y.adj f g m where
  pos := hm
  toFun x t := F (x, (digitalImageIntIntervalIsoPathGraph m).symm t)
  map_zero' x := by simpa using h0 x
  map_last' x := by simpa using hlast x
  adj_time' x {_ _} ht :=
    (htime x).adjOrEq ((digitalImageIntIntervalIsoPathGraph m).symm.map_rel_iff.mpr ht)
  adj_space' t {_ _} hx :=
    (hspace ((digitalImageIntIntervalIsoPathGraph m).symm t)).adjOrEq hx

private def strongDigitalHomotopyToInterval {f g : DigitalMap X.adj Y.adj} {m : ℕ}
    (H : StrongDigitalHomotopy X.adj Y.adj f g m)
    (p : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier) :
    Y.carrier :=
  H p.1 (digitalImageIntIntervalIsoPathGraph m p.2)

private lemma strongDigitalHomotopyToInterval_props {f g : DigitalMap X.adj Y.adj} {m : ℕ}
    (H : StrongDigitalHomotopy X.adj Y.adj f g m) :
    (∀ x : X.carrier, strongDigitalHomotopyToInterval H (x, digitalImageIntervalZero m) = f x) ∧
    (∀ x : X.carrier, strongDigitalHomotopyToInterval H (x, digitalImageIntervalLast m) = g x) ∧
    (∀ ⦃x y : X.carrier⦄
      ⦃t₀ t₁ : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier⦄,
      X.adj.AdjOrEq x y →
      (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.AdjOrEq t₀ t₁ →
      Y.adj.AdjOrEq (strongDigitalHomotopyToInterval H (x, t₀))
        (strongDigitalHomotopyToInterval H (y, t₁))) :=
  ⟨fun x ↦ by simp [strongDigitalHomotopyToInterval],
    fun x ↦ by simp [strongDigitalHomotopyToInterval],
    fun _ _ _ _ hx ht ↦
      H.adj_strong hx ((iso_adjOrEq_iff (digitalImageIntIntervalIsoPathGraph m)).mpr ht)⟩

private def strongDigitalHomotopyOfInterval {f g : DigitalMap X.adj Y.adj} {m : ℕ} (hm : 0 < m)
    (F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
      Y.carrier)
    (h0 : ∀ x : X.carrier, F (x, digitalImageIntervalZero m) = f x)
    (hlast : ∀ x : X.carrier, F (x, digitalImageIntervalLast m) = g x)
    (hstrong : ∀ ⦃x y : X.carrier⦄
      ⦃t₀ t₁ : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier⦄,
      X.adj.AdjOrEq x y →
      (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.AdjOrEq t₀ t₁ →
      Y.adj.AdjOrEq (F (x, t₀)) (F (y, t₁))) :
    StrongDigitalHomotopy X.adj Y.adj f g m where
  pos := hm
  toFun x t := F (x, (digitalImageIntIntervalIsoPathGraph m).symm t)
  map_zero' x := by simpa using h0 x
  map_last' x := by simpa using hlast x
  adj_strong' hx ht :=
    hstrong hx ((iso_adjOrEq_iff (digitalImageIntIntervalIsoPathGraph m).symm).mpr ht)

/-- A `DigitalHomotopy` of step length `m` between digital maps `f` and `g` on digital images `X`
and `Y` exists if and only if `0 < m` and there is a function
$F : X \times [0, m]_{\mathbb{Z}} \to Y$ starting at `f`, ending at `g`, $(c_1, \lambda)$-continuous
in time for each `x`, and $(\kappa, \lambda)$-continuous in space for each `t`. -/
theorem digitalImage_nonempty_digitalHomotopy_iff_interval {f g : DigitalMap X.adj Y.adj}
    {m : ℕ} :
    Nonempty (DigitalHomotopy X.adj Y.adj f g m) ↔
      0 < m ∧
        ∃ F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
            Y.carrier,
          (∀ x : X.carrier, F (x, digitalImageIntervalZero m) = f x) ∧
          (∀ x : X.carrier, F (x, digitalImageIntervalLast m) = g x) ∧
          (∀ x : X.carrier,
            (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.IsDigitalContinuous
              Y.adj (fun t ↦ F (x, t))) ∧
          (∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
            X.adj.IsDigitalContinuous Y.adj (fun x ↦ F (x, t))) :=
  ⟨fun ⟨H⟩ ↦ ⟨H.pos, digitalHomotopyToInterval H, digitalHomotopyToInterval_props H⟩,
    fun ⟨hm, F, h0, hlast, htime, hspace⟩ ↦
      ⟨digitalHomotopyOfInterval hm F h0 hlast htime hspace⟩⟩

/-- Two digital maps `f` and `g` between digital images `X` and `Y` are digitally
$(\kappa, \lambda)$-homotopic if and only if there exists a positive integer `m` and a digital
homotopy $F : X \times [0, m]_{\mathbb{Z}} \to Y$ between `f` and `g`. -/
theorem digitalImage_digitalHomotopic_iff_interval {f g : DigitalMap X.adj Y.adj} :
    DigitalHomotopic f g ↔
      ∃ m : ℕ, 0 < m ∧
        ∃ F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
            Y.carrier,
          (∀ x : X.carrier, F (x, digitalImageIntervalZero m) = f x) ∧
          (∀ x : X.carrier, F (x, digitalImageIntervalLast m) = g x) ∧
          (∀ x : X.carrier,
            (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.IsDigitalContinuous
              Y.adj (fun t ↦ F (x, t))) ∧
          (∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
            X.adj.IsDigitalContinuous Y.adj (fun x ↦ F (x, t))) := by
  rw [digitalHomotopic_iff]
  exact exists_congr fun _ ↦ digitalImage_nonempty_digitalHomotopy_iff_interval

/-- Interval-indexed characterization of pointed digital homotopy relative to basepoints
`x₀ ∈ X` and `y₀ ∈ Y`. -/
theorem digitalImage_pointedDigitalHomotopic_iff_interval {x₀ : X.carrier} {y₀ : Y.carrier}
    {f g : DigitalMap X.adj Y.adj} :
    PointedDigitalHomotopic x₀ y₀ f g ↔
      ∃ m : ℕ, 0 < m ∧
        ∃ F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
            Y.carrier,
          (∀ x : X.carrier, F (x, digitalImageIntervalZero m) = f x) ∧
          (∀ x : X.carrier, F (x, digitalImageIntervalLast m) = g x) ∧
          (∀ x : X.carrier,
            (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.IsDigitalContinuous
              Y.adj (fun t ↦ F (x, t))) ∧
          (∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
            X.adj.IsDigitalContinuous Y.adj (fun x ↦ F (x, t))) ∧
          (∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
            F (x₀, t) = y₀) := by
  rw [pointedDigitalHomotopic_iff]
  refine exists_congr fun m ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hp⟩
    obtain ⟨h0, hlast, htime, hspace⟩ := digitalHomotopyToInterval_props H
    exact ⟨H.pos, digitalHomotopyToInterval H, h0, hlast, htime, hspace,
      fun t ↦ DigitalHomotopy.isPointed_iff.mp hp (digitalImageIntIntervalIsoPathGraph m t)⟩
  · rintro ⟨hm, F, h0, hlast, htime, hspace, hfix⟩
    exact ⟨digitalHomotopyOfInterval hm F h0 hlast htime hspace,
      DigitalHomotopy.isPointed_iff.mpr fun t ↦
        hfix ((digitalImageIntIntervalIsoPathGraph m).symm t)⟩

/-- A `StrongDigitalHomotopy` of step length `m` between digital maps `f` and `g` on digital images
`X` and `Y` exists if and only if `0 < m` and there is a function
$F : X \times [0, m]_{\mathbb{Z}} \to Y$ starting at `f`, ending at `g`, and sending simultaneous
$(\kappa, c_1)$-adjacent-or-equal pairs to $\lambda$-adjacent-or-equal points in `Y`. -/
theorem digitalImage_nonempty_strongDigitalHomotopy_iff_interval {f g : DigitalMap X.adj Y.adj}
    {m : ℕ} :
    Nonempty (StrongDigitalHomotopy X.adj Y.adj f g m) ↔
      0 < m ∧
        ∃ F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
            Y.carrier,
          (∀ x : X.carrier, F (x, digitalImageIntervalZero m) = f x) ∧
          (∀ x : X.carrier, F (x, digitalImageIntervalLast m) = g x) ∧
          (∀ ⦃x y : X.carrier⦄
            ⦃t₀ t₁ : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier⦄,
            X.adj.AdjOrEq x y →
            (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.AdjOrEq t₀ t₁ →
            Y.adj.AdjOrEq (F (x, t₀)) (F (y, t₁))) :=
  ⟨fun ⟨H⟩ ↦ ⟨H.pos, strongDigitalHomotopyToInterval H, strongDigitalHomotopyToInterval_props H⟩,
    fun ⟨hm, F, h0, hlast, hstrong⟩ ↦ ⟨strongDigitalHomotopyOfInterval hm F h0 hlast hstrong⟩⟩

/-- Two digital maps `f` and `g` between digital images `X` and `Y` are strongly
$(\kappa, \lambda)$-homotopic if and only if there exists a positive integer `m` and a strong
homotopy $F : X \times [0, m]_{\mathbb{Z}} \to Y$ between `f` and `g`. -/
theorem digitalImage_strongDigitalHomotopic_iff_interval {f g : DigitalMap X.adj Y.adj} :
    StrongDigitalHomotopic f g ↔
      ∃ m : ℕ, 0 < m ∧
        ∃ F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
            Y.carrier,
          (∀ x : X.carrier, F (x, digitalImageIntervalZero m) = f x) ∧
          (∀ x : X.carrier, F (x, digitalImageIntervalLast m) = g x) ∧
          (∀ ⦃x y : X.carrier⦄
            ⦃t₀ t₁ : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier⦄,
            X.adj.AdjOrEq x y →
            (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.AdjOrEq t₀ t₁ →
            Y.adj.AdjOrEq (F (x, t₀)) (F (y, t₁))) := by
  rw [strongDigitalHomotopic_iff]
  exact exists_congr fun _ ↦ digitalImage_nonempty_strongDigitalHomotopy_iff_interval

/-- Interval-indexed characterization of pointed strong digital homotopy relative to basepoints
`x₀ ∈ X` and `y₀ ∈ Y`. -/
theorem digitalImage_pointedStrongDigitalHomotopic_iff_interval {x₀ : X.carrier} {y₀ : Y.carrier}
    {f g : DigitalMap X.adj Y.adj} :
    PointedStrongDigitalHomotopic x₀ y₀ f g ↔
      ∃ m : ℕ, 0 < m ∧
        ∃ F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
            Y.carrier,
          (∀ x : X.carrier, F (x, digitalImageIntervalZero m) = f x) ∧
          (∀ x : X.carrier, F (x, digitalImageIntervalLast m) = g x) ∧
          (∀ ⦃x y : X.carrier⦄
            ⦃t₀ t₁ : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier⦄,
            X.adj.AdjOrEq x y →
            (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.AdjOrEq t₀ t₁ →
            Y.adj.AdjOrEq (F (x, t₀)) (F (y, t₁))) ∧
          (∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
            F (x₀, t) = y₀) := by
  rw [pointedStrongDigitalHomotopic_iff]
  refine exists_congr fun m ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hp⟩
    obtain ⟨h0, hlast, hstrong⟩ := strongDigitalHomotopyToInterval_props H
    exact ⟨H.pos, strongDigitalHomotopyToInterval H, h0, hlast, hstrong,
      fun t ↦ StrongDigitalHomotopy.isPointed_iff.mp hp (digitalImageIntIntervalIsoPathGraph m t)⟩
  · rintro ⟨hm, F, h0, hlast, hstrong, hfix⟩
    exact ⟨strongDigitalHomotopyOfInterval hm F h0 hlast hstrong,
      StrongDigitalHomotopy.isPointed_iff.mpr fun t ↦
        hfix ((digitalImageIntIntervalIsoPathGraph m).symm t)⟩

/-- Two digital images `X` and `Y` are digitally homotopy equivalent if and only if there exist
digitally continuous maps $f : X \to Y$ and $g : Y \to X$ with $g \circ f \sim \mathrm{id}_X$ and
$f \circ g \sim \mathrm{id}_Y$. -/
theorem digitalImage_isDigitalHomotopyEquiv_iff :
    X.adj.IsDigitalHomotopyEquiv Y.adj ↔
      ∃ (f : DigitalMap X.adj Y.adj) (g : DigitalMap Y.adj X.adj),
        DigitalHomotopic (g.comp f) (DigitalMap.id X.adj) ∧
        DigitalHomotopic (f.comp g) (DigitalMap.id Y.adj) :=
  isDigitalHomotopyEquiv_iff

/-- Two digital images `X` and `Y` are strongly digitally homotopy equivalent if and only if there
exist digitally continuous maps $f : X \to Y$ and $g : Y \to X$ with $g \circ f$ strongly homotopic
to $\mathrm{id}_X$ and $f \circ g$ strongly homotopic to $\mathrm{id}_Y$. -/
theorem digitalImage_isStrongDigitalHomotopyEquiv_iff :
    X.adj.IsStrongDigitalHomotopyEquiv Y.adj ↔
      ∃ (f : DigitalMap X.adj Y.adj) (g : DigitalMap Y.adj X.adj),
        StrongDigitalHomotopic (g.comp f) (DigitalMap.id X.adj) ∧
        StrongDigitalHomotopic (f.comp g) (DigitalMap.id Y.adj) :=
  isStrongDigitalHomotopyEquiv_iff

/-- Pointed digital homotopy equivalence characterization for digital images `(X, x₀)` and
`(Y, y₀)`. -/
theorem digitalImage_isPointedDigitalHomotopyEquiv_iff {x₀ : X.carrier} {y₀ : Y.carrier} :
    X.adj.IsPointedDigitalHomotopyEquiv Y.adj x₀ y₀ ↔
      ∃ (f : DigitalMap X.adj Y.adj) (g : DigitalMap Y.adj X.adj),
        f x₀ = y₀ ∧ g y₀ = x₀ ∧
        PointedDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id X.adj) ∧
        PointedDigitalHomotopic y₀ y₀ (f.comp g) (DigitalMap.id Y.adj) :=
  isPointedDigitalHomotopyEquiv_iff

/-- Pointed strong digital homotopy equivalence characterization for digital images `(X, x₀)` and
`(Y, y₀)`. -/
theorem digitalImage_isPointedStrongDigitalHomotopyEquiv_iff {x₀ : X.carrier} {y₀ : Y.carrier} :
    X.adj.IsPointedStrongDigitalHomotopyEquiv Y.adj x₀ y₀ ↔
      ∃ (f : DigitalMap X.adj Y.adj) (g : DigitalMap Y.adj X.adj),
        f x₀ = y₀ ∧ g y₀ = x₀ ∧
        PointedStrongDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id X.adj) ∧
        PointedStrongDigitalHomotopic y₀ y₀ (f.comp g) (DigitalMap.id Y.adj) :=
  isPointedStrongDigitalHomotopyEquiv_iff

/-- A function `f : X.carrier → Y.carrier` between digital images is a digital isomorphism if and
only if it is a digitally continuous bijection whose two-sided inverse is digitally continuous. -/
theorem digitalImage_isDigitalIso_iff {f : X.carrier → Y.carrier} :
    X.adj.IsDigitalIso Y.adj f ↔
      Function.Bijective f ∧ X.adj.IsDigitalContinuous Y.adj f ∧
        ∀ g : Y.carrier → X.carrier, Function.LeftInverse g f → Function.RightInverse g f →
          Y.adj.IsDigitalContinuous X.adj g :=
  isDigitalIso_iff

/-- A function `f : X.carrier → Y.carrier` between digital images is a digital isomorphism if and
only if it is the underlying function of a graph isomorphism `X.adj ≃g Y.adj`. -/
theorem digitalImage_isDigitalIso_iff_exists_iso {f : X.carrier → Y.carrier} :
    X.adj.IsDigitalIso Y.adj f ↔ ∃ e : X.adj ≃g Y.adj, (e : X.carrier → Y.carrier) = f :=
  isDigitalIso_iff_exists_iso

/-- Two digital images `(X, κ)` and `(Y, λ)` are isomorphic if and only if there exists a digital
isomorphism `f : X.carrier → Y.carrier` between them. -/
theorem digitalImage_nonempty_iso_iff_exists_isDigitalIso :
    Nonempty (X.adj ≃g Y.adj) ↔ ∃ f : X.carrier → Y.carrier, X.adj.IsDigitalIso Y.adj f :=
  ⟨fun ⟨e⟩ ↦ ⟨e, e.isDigitalIso⟩,
    fun ⟨_, hf⟩ ↦ let ⟨e, _⟩ := isDigitalIso_iff_exists_iso.mp hf; ⟨e⟩⟩

end Homotopies

section ContractibilityAndDeformation

variable {n : ℕ} {X : DigitalImage n}

/-- A digital image `X` is $\kappa$-contractible if and only if its identity map is digitally
$(\kappa, \kappa)$-homotopic to a constant map on `X`. -/
theorem digitalImage_isDigitalContractible_iff :
    X.adj.IsDigitalContractible ↔
      ∃ c : X.carrier, DigitalHomotopic (DigitalMap.id X.adj) (DigitalMap.const X.adj X.adj c) :=
  isDigitalContractible_iff

/-- A digital image `X` is strongly $\kappa$-contractible if and only if its identity map is
strongly $(\kappa, \kappa)$-homotopic to a constant map on `X`. -/
theorem digitalImage_isStrongDigitalContractible_iff :
    X.adj.IsStrongDigitalContractible ↔
      ∃ c : X.carrier,
        StrongDigitalHomotopic (DigitalMap.id X.adj) (DigitalMap.const X.adj X.adj c) :=
  isStrongDigitalContractible_iff

/-- A digital image `X` is pointed $\kappa$-contractible at `x₀` if and only if there exists a
pointed $(\kappa, \kappa)$-homotopy holding `x₀` fixed between the identity map on `X` and some
constant map on `X` (whose value is forced to equal `x₀`). -/
theorem digitalImage_isPointedDigitalContractible_iff {x₀ : X.carrier} :
    X.adj.IsPointedDigitalContractible x₀ ↔
      ∃ c y₀ : X.carrier,
        PointedDigitalHomotopic x₀ y₀ (DigitalMap.id X.adj) (DigitalMap.const X.adj X.adj c) := by
  rw [isPointedDigitalContractible_iff]
  refine ⟨fun h ↦ ⟨x₀, x₀, h⟩, fun ⟨c, y₀, hp⟩ ↦ ?_⟩
  have hy : x₀ = y₀ := by simpa using hp.map_basepoint_fst
  have hc : c = y₀ := by simpa using hp.map_basepoint_snd
  subst hy; subst hc; exact hp

/-- A digital image `X` is pointed strongly $\kappa$-contractible at `x₀` if and only if there
exists a strong pointed $(\kappa, \kappa)$-homotopy holding `x₀` fixed between the identity map on
`X` and some constant map on `X` (whose value is forced to equal `x₀`). -/
theorem digitalImage_isPointedStrongDigitalContractible_iff {x₀ : X.carrier} :
    X.adj.IsPointedStrongDigitalContractible x₀ ↔
      ∃ c y₀ : X.carrier, PointedStrongDigitalHomotopic x₀ y₀
        (DigitalMap.id X.adj) (DigitalMap.const X.adj X.adj c) := by
  rw [isPointedStrongDigitalContractible_iff]
  refine ⟨fun h ↦ ⟨x₀, x₀, h⟩, fun ⟨c, y₀, hp⟩ ↦ ?_⟩
  have hy : x₀ = y₀ := by simpa using hp.map_basepoint_fst
  have hc : c = y₀ := by simpa using hp.map_basepoint_snd
  subst hy; subst hc; exact hp

/-- Digital deformation retraction characterization on a digital image `X` onto a subset `Y`. -/
theorem digitalImage_isDigitalDeformRetraction_iff {Y : Set X.carrier}
    {r : DigitalMap X.adj (X.adj.induce Y)} :
    X.adj.IsDigitalDeformRetraction Y r ↔
      X.adj.IsDigitalRetraction Y r ∧
        DigitalHomotopic ((DigitalMap.subtypeVal X.adj Y).comp r) (DigitalMap.id X.adj) := by
  rw [isDigitalDeformRetraction_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Strong-homotopy digital deformation retraction characterization on a digital image `X` onto a
subset `Y`. -/
theorem digitalImage_isStrongHtpyDeformRetraction_iff {Y : Set X.carrier}
    {r : DigitalMap X.adj (X.adj.induce Y)} :
    X.adj.IsStrongHtpyDeformRetraction Y r ↔
      X.adj.IsDigitalRetraction Y r ∧
        StrongDigitalHomotopic ((DigitalMap.subtypeVal X.adj Y).comp r) (DigitalMap.id X.adj) := by
  rw [isStrongHtpyDeformRetraction_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Fixed digital deformation retraction characterization on $X \times [0, m]_{\mathbb{Z}}$: `r` is
a deformation retraction of `X` onto `Y` holding every point of `Y` fixed throughout the
homotopy. -/
theorem digitalImage_isFixedDeformRetraction_iff {Y : Set X.carrier}
    {r : DigitalMap X.adj (X.adj.induce Y)} :
    X.adj.IsFixedDeformRetraction Y r ↔
      X.adj.IsDigitalRetraction Y r ∧
        ∃ m : ℕ, 0 < m ∧
          ∃ F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
              X.carrier,
            (∀ x : X.carrier, F (x, digitalImageIntervalZero m) = x) ∧
            (∀ x : X.carrier, F (x, digitalImageIntervalLast m) = (r x).1) ∧
            (∀ x : X.carrier,
              (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.IsDigitalContinuous
                X.adj (fun t ↦ F (x, t))) ∧
            (∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
              X.adj.IsDigitalContinuous X.adj (fun x ↦ F (x, t))) ∧
            (∀ y ∈ Y, ∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
              F (y, t) = y) := by
  rw [isFixedDeformRetraction_iff]
  refine and_congr_right fun _ ↦ exists_congr fun m ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hfix⟩
    obtain ⟨h0, hlast, htime, hspace⟩ := digitalHomotopyToInterval_props H
    exact ⟨H.pos, digitalHomotopyToInterval H, h0, hlast, htime, hspace,
      fun y hy t ↦ DigitalHomotopy.isPointed_iff.mp (hfix y hy)
        (digitalImageIntIntervalIsoPathGraph m t)⟩
  · rintro ⟨hm, F, h0, hlast, htime, hspace, hfix⟩
    exact ⟨digitalHomotopyOfInterval hm F h0 hlast htime hspace,
      fun y hy ↦ DigitalHomotopy.isPointed_iff.mpr fun t ↦
        hfix y hy ((digitalImageIntIntervalIsoPathGraph m).symm t)⟩

/-- Strong fixed digital deformation retraction characterization on $X \times [0, m]_{\mathbb{Z}}$:
`r` is a strong-homotopy deformation retraction of `X` onto `Y` holding every point of `Y` fixed
throughout the strong homotopy. -/
theorem digitalImage_isStrongFixedDeformRetraction_iff {Y : Set X.carrier}
    {r : DigitalMap X.adj (X.adj.induce Y)} :
    X.adj.IsStrongFixedDeformRetraction Y r ↔
      X.adj.IsDigitalRetraction Y r ∧
        ∃ m : ℕ, 0 < m ∧
          ∃ F : X.carrier × (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier →
              X.carrier,
            (∀ x : X.carrier, F (x, digitalImageIntervalZero m) = x) ∧
            (∀ x : X.carrier, F (x, digitalImageIntervalLast m) = (r x).1) ∧
            (∀ ⦃x y : X.carrier⦄
              ⦃t₀ t₁ : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier⦄,
              X.adj.AdjOrEq x y →
              (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).adj.AdjOrEq t₀ t₁ →
              X.adj.AdjOrEq (F (x, t₀)) (F (y, t₁))) ∧
            (∀ y ∈ Y, ∀ t : (intIntervalDigitalImage 0 (m : ℤ) (Int.natCast_nonneg m)).carrier,
              F (y, t) = y) := by
  rw [isStrongFixedDeformRetraction_iff]
  refine and_congr_right fun _ ↦ exists_congr fun m ↦ ⟨?_, ?_⟩
  · rintro ⟨H, hfix⟩
    obtain ⟨h0, hlast, hstrong⟩ := strongDigitalHomotopyToInterval_props H
    exact ⟨H.pos, strongDigitalHomotopyToInterval H, h0, hlast, hstrong,
      fun y hy t ↦ StrongDigitalHomotopy.isPointed_iff.mp (hfix y hy)
        (digitalImageIntIntervalIsoPathGraph m t)⟩
  · rintro ⟨hm, F, h0, hlast, hstrong, hfix⟩
    exact ⟨strongDigitalHomotopyOfInterval hm F h0 hlast hstrong,
      fun y hy ↦ StrongDigitalHomotopy.isPointed_iff.mpr fun t ↦
        hfix y hy ((digitalImageIntIntervalIsoPathGraph m).symm t)⟩

end ContractibilityAndDeformation

/-! ### 4. Concrete Digital-Image Witness -/

section Witness

/-- Non-vacuous digital-image witness on $[0, 2]_{\mathbb{Z}}$: the digital interval
`intIntervalDigitalImage 0 2 _` is pointed strongly contractible at `0`, and clamping
`x ↦ min x 1` defines a fixed and strong fixed digital deformation retraction onto the subinterval
$[0, 1]_{\mathbb{Z}}$, whose induced subgraph is isomorphic to `intIntervalDigitalImage 0 1 _`. -/
theorem preliminaries_intInterval_witness :
    let X := intIntervalDigitalImage 0 2 (by decide)
    let x₀ : X.carrier := digitalImageIntervalZero 2
    let Y : Set X.carrier := {x | x.1 ∈ Combinatorics.Grid.intInterval 0 1}
    X.adj.IsPointedStrongDigitalContractible x₀ ∧
      Nonempty (X.adj.induce Y ≃g (intIntervalDigitalImage 0 1 (by decide)).adj) ∧
      ∃ r : DigitalMap X.adj (X.adj.induce Y),
        (∀ x : X.carrier, (r x).1.1 0 = min (x.1 0) 1) ∧
        X.adj.IsFixedDeformRetraction Y r ∧
        X.adj.IsStrongFixedDeformRetraction Y r := by
  intro X x₀ Y
  let e : X.adj ≃g pathGraph 3 := digitalImageIntIntervalIsoPathGraph 2
  obtain ⟨hcon3, r3, hr3_val, _, hr3_strong⟩ := pathGraph_three_contractible_witness
  have hequiv : X.adj.IsPointedStrongDigitalHomotopyEquiv (pathGraph 3) x₀ 0 :=
    ⟨e.toDigitalMap, e.symm.toDigitalMap, digitalImageIntIntervalIsoPathGraph_zero 2,
      digitalImageIntIntervalIsoPathGraph_symm_zero 2,
      by rw [show e.symm.toDigitalMap.comp e.toDigitalMap = DigitalMap.id X.adj from
          DigitalMap.ext fun x ↦ e.symm_apply_apply x]
         exact PointedStrongDigitalHomotopic.refl rfl,
      by rw [show e.toDigitalMap.comp e.symm.toDigitalMap = DigitalMap.id (pathGraph 3) from
          DigitalMap.ext fun i ↦ e.apply_symm_apply i]
         exact PointedStrongDigitalHomotopic.refl rfl⟩
  have hconX : X.adj.IsPointedStrongDigitalContractible x₀ :=
    hequiv.isPointedStrongDigitalContractible_iff.mpr hcon3
  have hisoY : Nonempty (X.adj.induce Y ≃g (intIntervalDigitalImage 0 1 (by decide)).adj) :=
    ⟨{ toEquiv :=
        { toFun := fun y ↦ ⟨y.1.1, y.2⟩
          invFun := fun z ↦ ⟨⟨z.1, Combinatorics.Grid.mem_intInterval.mpr (by
            obtain ⟨h0, h1⟩ := Combinatorics.Grid.mem_intInterval.mp z.2
            exact ⟨h0, by omega⟩)⟩, z.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
       map_rel_iff' := Iff.rfl }⟩
  let eY : (pathGraph 3).induce {i : Fin 3 | i.1 ≤ 1} ≃g X.adj.induce Y :=
    { toEquiv :=
        { toFun := fun i ↦ ⟨e.symm i.1, Combinatorics.Grid.mem_intInterval.mpr (by
            have hi : i.1.1 ≤ 1 := i.2
            change 0 ≤ ((digitalImageIntIntervalIsoPathGraph 2).symm i.1).1 0 ∧
              ((digitalImageIntIntervalIsoPathGraph 2).symm i.1).1 0 ≤ 1
            rw [digitalImageIntIntervalIsoPathGraph_symm_apply]; omega)⟩
          invFun := fun y ↦ ⟨e y.1, by
            obtain ⟨_, hy1⟩ := Combinatorics.Grid.mem_intInterval.mp y.2
            change (digitalImageIntIntervalIsoPathGraph 2 y.1).1 ≤ 1
            rw [digitalImageIntIntervalIsoPathGraph_apply]; omega⟩
          left_inv := fun i ↦ Subtype.ext (e.apply_symm_apply i.1)
          right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }
      map_rel_iff' := fun {_ _} ↦ e.symm.map_rel_iff }
  let r : DigitalMap X.adj (X.adj.induce Y) := (eY.toDigitalMap.comp r3).comp e.toDigitalMap
  have hr_val : ∀ x : X.carrier, (r x).1.1 0 = min (x.1 0) 1 := fun x ↦ by
    obtain ⟨hx0, _⟩ := Combinatorics.Grid.mem_intInterval.mp x.2
    change ((digitalImageIntIntervalIsoPathGraph 2).symm (r3 (e x)).1).1 0 = min (x.1 0) 1
    rw [digitalImageIntIntervalIsoPathGraph_symm_apply, hr3_val (e x)]
    change ((min (digitalImageIntIntervalIsoPathGraph 2 x).1 1 : ℕ) : ℤ) = min (x.1 0) 1
    rw [digitalImageIntIntervalIsoPathGraph_apply]; omega
  obtain ⟨_, m, F3, hfix3⟩ := isStrongFixedDeformRetraction_iff.mp hr3_strong
  let FX : StrongDigitalHomotopy X.adj X.adj (DigitalMap.id X.adj)
      ((DigitalMap.subtypeVal X.adj Y).comp r) m :=
    { pos := F3.pos
      toFun := fun x t ↦ e.symm (F3 (e x) t)
      map_zero' := fun x ↦ by rw [F3.apply_zero, DigitalMap.id_apply]; exact e.symm_apply_apply x
      map_last' := fun x ↦ by rw [F3.apply_last]; rfl
      adj_strong' := fun hx ht ↦
        (iso_adjOrEq_iff e.symm).mpr (F3.adj_strong ((iso_adjOrEq_iff e).mpr hx) ht) }
  have hstrongX : X.adj.IsStrongFixedDeformRetraction Y r := by
    refine IsStrongFixedDeformRetraction.of_homotopy FX fun y hy ↦ ?_
    rw [StrongDigitalHomotopy.isPointed_iff]; intro t
    have hey : (e y).1 ≤ 1 := by
      obtain ⟨_, hy1⟩ := Combinatorics.Grid.mem_intInterval.mp hy
      change (digitalImageIntIntervalIsoPathGraph 2 y).1 ≤ 1
      rw [digitalImageIntIntervalIsoPathGraph_apply]; omega
    have hpt3 := (StrongDigitalHomotopy.isPointed_iff.mp (hfix3 (e y) hey)) t
    change e.symm (F3 (e y) t) = y
    rw [hpt3]; exact e.symm_apply_apply y
  exact ⟨hconX, hisoY, r, hr_val, hstrongX.isFixedDeformRetraction, hstrongX⟩

end Witness

end Papers.arxiv_2108_13310
