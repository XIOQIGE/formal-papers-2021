module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.Dismantlable

import Mathlib.Data.Fintype.Card

/-!
# Overlapping Lattices and Cover Labelings

This module formalizes Section 5 (Overlapping Lattices) of Colin Defant and Nathan Williams,
*Semidistrim Lattices* (`arXiv:2111.08122v1`), including the sets $J_L(x)$ and $M_L(x)$,
overlapping lattices (`IsOverlappingLattice`), edge labels $j_{xy}$ (`coverLabel`), downward and
upward label sets $\mathcal{D}_L(x)$ and $\mathcal{U}_L(x)$ (`downLabels`, `upLabels`), the proof
that compatibly dismantlable lattices are overlapping (Proposition 5.3), the interval label-set
relations (Corollaries 5.4 and 5.5), the join/meet reconstruction theorem
$x = \bigvee \mathcal{D}_L(x) = \bigwedge \kappa_L(\mathcal{U}_L(x))$ (Theorem 5.6), and the
meet/join label membership lemma (Lemma 5.7).

## Main declarations

- **Irreducible cones and finite joins/meets**: `lowerJoinIrreds`, `upperPairedJoinIrreds`,
  `joinOfIrredSet`, `meetOfPairedIrredSet`, `dualJoinIrredEquiv`.
- **Overlapping lattices and label sets**: `IsOverlappingLattice`, `coverLabel`, `downLabels`,
  `upLabels`, `sup_coverLabel_eq`, `inf_uniquePairing_coverLabel_eq`.
- **Compatibly dismantlable lattices are overlapping**:
  `IsCompatiblyDismantlable.isOverlappingLattice`, `coverLabel_eq_of_dismantling_cross`,
  `downLabels_dismantling_lower`, `upLabels_dismantling_lower`,
  `downLabels_dismantling_upper`, `upLabels_dismantling_upper`.
- **Element reconstruction and meet/join labels**: `sup_downLabels_eq`,
  `inf_uniquePairing_upLabels_eq`, `downLabels_injective`, `upLabels_injective`,
  `mem_upLabels_inf_uniquePairing`, `mem_downLabels_sup`.

## Source correspondence

- Definition 5.1: `IsOverlappingLattice`, `coverLabel`, `downLabels`,
  `upLabels`.
- Lemma 5.2: `sup_coverLabel_eq`, `inf_uniquePairing_coverLabel_eq`.
- Proposition 5.3: `IsCompatiblyDismantlable.isOverlappingLattice`.
- Corollary 5.4: `coverLabel_eq_of_dismantling_cross`.
- Corollary 5.5: `downLabels_dismantling_lower`,
  `upLabels_dismantling_lower`, `downLabels_dismantling_upper`, `upLabels_dismantling_upper`.
- Theorem 5.6: `sup_downLabels_eq`, `inf_uniquePairing_upLabels_eq`,
  `downLabels_injective`, `upLabels_injective`.
- Lemma 5.7: `mem_upLabels_inf_uniquePairing`,
  `mem_downLabels_sup`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2111_08122

/-! ### 1. Finite Poset Cover Helpers, Irreducible Cones, and Dual Transport -/

section Preliminaries

/-- In a finite partial order, if `x < y`, there exists `w` with `x ⋖ w` and `w ≤ y`. -/
theorem exists_covBy_le_of_lt {α : Type*} [PartialOrder α] [Finite α] {x y : α} (hxy : x < y) :
    ∃ w : α, x ⋖ w ∧ w ≤ y := by
  obtain ⟨w, hw_mem, hw_min⟩ := Set.Finite.exists_minimal
    (Set.toFinite {z : α | x < z ∧ z ≤ y}) ⟨y, hxy, le_rfl⟩
  refine ⟨w, ⟨hw_mem.1, fun c hxc hcw ↦ ?_⟩, hw_mem.2⟩
  exact hcw.not_ge (hw_min ⟨hxc, hcw.le.trans hw_mem.2⟩ hcw.le)

/-- In a finite partial order, if `x < y`, there exists `z` with `x ≤ z` and `z ⋖ y`. -/
theorem exists_le_covBy_of_lt {α : Type*} [PartialOrder α] [Finite α] {x y : α} (hxy : x < y) :
    ∃ z : α, x ≤ z ∧ z ⋖ y := by
  obtain ⟨z, hz_mem, hz_max⟩ := Set.Finite.exists_maximal
    (Set.toFinite {z : α | x ≤ z ∧ z < y}) ⟨x, le_rfl, hxy⟩
  refine ⟨z, hz_mem.1, hz_mem.2, fun c hzc hcy ↦ ?_⟩
  exact hzc.not_ge (hz_max ⟨hz_mem.1.trans hzc.le, hcy⟩ hzc.le)

/-- Along any interval `[a, b]` crossing a prime pair `(j₀, m₀)` (`a ≤ m₀`, `j₀ ≤ b`, `a ≤ b`),
there exists a cover step `u ⋖ v` with `a ≤ u ≤ m₀` and `j₀ ≤ v ≤ b`. -/
theorem exists_cross_covBy_of_isPrimePair {L : Type*} [Lattice L] [Finite L]
    {j₀ m₀ a b : L} (hp : Order.IsPrimePair j₀ m₀) (hab : a ≤ b) (ha : a ≤ m₀) (hb : j₀ ≤ b) :
    ∃ u v : L, a ≤ u ∧ u ≤ m₀ ∧ j₀ ≤ v ∧ v ≤ b ∧ u ⋖ v := by
  obtain ⟨u, hau, hu_mem, hu_max⟩ := Set.Finite.exists_le_maximal
    (Set.toFinite {z : L | z ≤ b ∧ z ≤ m₀}) ⟨hab, ha⟩
  have hub_lt : u < b := lt_of_le_of_ne hu_mem.1 fun h_eq ↦ hp.not_le (hb.trans (h_eq ▸ hu_mem.2))
  obtain ⟨v, huv_cov, hvb⟩ := exists_covBy_le_of_lt hub_lt
  have hv_not_m0 : ¬ v ≤ m₀ := fun hvm ↦
    huv_cov.lt.not_ge (hu_max ⟨hvb, hvm⟩ huv_cov.le)
  have hj0_v : j₀ ≤ v := by
    rcases hp v with ⟨hvm, _⟩ | ⟨_, hjv⟩
    · exact False.elim (hv_not_m0 hvm)
    · exact hjv
  exact ⟨u, v, hau, hu_mem.2, hj0_v, hvb, huv_cov⟩

/-- The lower join-irreducible set $J_L(x) = \{j \in \mathcal{J}_L : j \le x\}$. -/
def lowerJoinIrreds (L : Type*) [Lattice L] (x : L) : Set (JoinIrred L) :=
  {j : JoinIrred L | (j : L) ≤ x}

@[simp]
theorem mem_lowerJoinIrreds_iff {L : Type*} [Lattice L] {x : L} {j : JoinIrred L} :
    j ∈ lowerJoinIrreds L x ↔ (j : L) ≤ x := Iff.rfl

/-- The upper paired join-irreducible set $M_L(x) = \{j \in \mathcal{J}_L : x \le \kappa_L(j)\}$. -/
def upperPairedJoinIrreds {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (x : L) : Set (JoinIrred L) :=
  {j : JoinIrred L | x ≤ (uniquePairing hL j : L)}

@[simp]
theorem mem_upperPairedJoinIrreds_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {x : L} {j : JoinIrred L} :
    j ∈ upperPairedJoinIrreds hL x ↔ x ≤ (uniquePairing hL j : L) := Iff.rfl

/-- For every $x \in L$, $M_L(x)$ and $J_L(x)$ are disjoint. -/
theorem disjoint_upperPairedJoinIrreds_lowerJoinIrreds {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] (hL : IsUniquelyPairedLattice L) (x : L) :
    Disjoint (upperPairedJoinIrreds hL x) (lowerJoinIrreds L x) := by
  rw [Set.disjoint_left]
  intro j hjM hjJ
  exact (uniquePairing_isLatticePairing hL).not_le j (hjJ.trans hjM)

/-- Lattice join $\bigvee S$ of a subset $S \subseteq \mathcal{J}_L$ in a finite bounded lattice. -/
noncomputable def joinOfIrredSet {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (S : Set (JoinIrred L)) : L :=
  (Set.toFinite S).toFinset.sup Subtype.val

/-- Universal property of `joinOfIrredSet`: $\bigvee S \le z \iff \forall j \in S, j \le z$. -/
@[simp]
theorem joinOfIrredSet_le_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {S : Set (JoinIrred L)} {z : L} :
    joinOfIrredSet S ≤ z ↔ ∀ j ∈ S, (j : L) ≤ z := by
  rw [joinOfIrredSet, Finset.sup_le_iff]
  simp

theorem le_joinOfIrredSet {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {S : Set (JoinIrred L)} {j : JoinIrred L} (hj : j ∈ S) :
    (j : L) ≤ joinOfIrredSet S :=
  joinOfIrredSet_le_iff.mp le_rfl j hj

@[simp]
theorem joinOfIrredSet_empty {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] :
    joinOfIrredSet (∅ : Set (JoinIrred L)) = ⊥ :=
  le_antisymm (joinOfIrredSet_le_iff.mpr fun _ h ↦ False.elim h) bot_le

/-- Lattice meet $\bigwedge \kappa_L(S)$ of paired meet-irreducibles over $S \subseteq
\mathcal{J}_L$. -/
noncomputable def meetOfPairedIrredSet {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (S : Set (JoinIrred L)) : L :=
  (Set.toFinite S).toFinset.inf fun j ↦ (uniquePairing hL j : L)

/-- Universal property of `meetOfPairedIrredSet`:
$z \le \bigwedge \kappa_L(S) \iff \forall j \in S, z \le \kappa_L(j)$. -/
@[simp]
theorem le_meetOfPairedIrredSet_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {S : Set (JoinIrred L)} {z : L} :
    z ≤ meetOfPairedIrredSet hL S ↔ ∀ j ∈ S, z ≤ (uniquePairing hL j : L) := by
  rw [meetOfPairedIrredSet, Finset.le_inf_iff]
  simp

theorem meetOfPairedIrredSet_le {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {S : Set (JoinIrred L)} {j : JoinIrred L} (hj : j ∈ S) :
    meetOfPairedIrredSet hL S ≤ (uniquePairing hL j : L) :=
  le_meetOfPairedIrredSet_iff.mp le_rfl j hj

@[simp]
theorem meetOfPairedIrredSet_empty {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) :
    meetOfPairedIrredSet hL (∅ : Set (JoinIrred L)) = ⊤ :=
  le_antisymm le_top (le_meetOfPairedIrredSet_iff.mpr fun _ h ↦ False.elim h)

/-- Canonical bijection $\delta_L : \mathcal{J}_L \simeq \mathcal{J}_{L^{\mathrm{op}}}$ sending
$j \in \mathcal{J}_L$ to $\kappa_L(j)$ viewed as a join-irreducible of $L^{\mathrm{op}}$. -/
noncomputable def dualJoinIrredEquiv {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) : JoinIrred L ≃ JoinIrred Lᵒᵈ :=
  (uniquePairing hL).trans (joinIrredDualEquiv L).symm

@[simp]
theorem coe_dualJoinIrredEquiv {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j : JoinIrred L) :
    (dualJoinIrredEquiv hL j : Lᵒᵈ) = OrderDual.toDual (uniquePairing hL j : L) := by
  simp [dualJoinIrredEquiv]

@[simp]
theorem uniquePairing_dualJoinIrredEquiv {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j : JoinIrred L) :
    ((uniquePairing (isUniquelyPairedLattice_orderDual_iff.mpr hL)
      (dualJoinIrredEquiv hL j) : MeetIrred Lᵒᵈ) : Lᵒᵈ) = OrderDual.toDual (j : L) := by
  rw [uniquePairing_orderDual hL, coe_dualPairingEquiv]
  simp [dualJoinIrredEquiv]

/-- Under `dualJoinIrredEquiv`, directed edges of the Galois graph reverse direction. -/
theorem dualJoinIrredEquiv_galoisGraph_adj_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j₁ j₂ : JoinIrred L) :
    (galoisGraph (isUniquelyPairedLattice_orderDual_iff.mpr hL)).Adj
      (dualJoinIrredEquiv hL j₁) (dualJoinIrredEquiv hL j₂) ↔
      (galoisGraph hL).Adj j₂ j₁ := by
  rw [galoisGraph_adj, galoisGraph_adj, coe_dualJoinIrredEquiv, uniquePairing_dualJoinIrredEquiv,
    OrderDual.toDual_le_toDual, (dualJoinIrredEquiv hL).injective.ne_iff, ne_comm]

/-- Under `dualJoinIrredEquiv`, the undirected Galois graphs $\widetilde{G}_L$ and
$\widetilde{G}_{L^{\mathrm{op}}}$ are isomorphic. -/
theorem dualJoinIrredEquiv_galoisSimpleGraph_adj_iff {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] (hL : IsUniquelyPairedLattice L) (j₁ j₂ : JoinIrred L) :
    (galoisSimpleGraph (isUniquelyPairedLattice_orderDual_iff.mpr hL)).Adj
      (dualJoinIrredEquiv hL j₁) (dualJoinIrredEquiv hL j₂) ↔
      (galoisSimpleGraph hL).Adj j₁ j₂ := by
  rw [galoisSimpleGraph_adj, galoisSimpleGraph_adj, dualJoinIrredEquiv_galoisGraph_adj_iff,
    dualJoinIrredEquiv_galoisGraph_adj_iff, or_comm]

/-- Dual relationship between `joinOfIrredSet` on `Lᵒᵈ` and `meetOfPairedIrredSet` on `L`. -/
theorem joinOfIrredSet_orderDual_image {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (S : Set (JoinIrred L)) :
    joinOfIrredSet ((dualJoinIrredEquiv hL) '' S) =
      OrderDual.toDual (meetOfPairedIrredSet hL S) := by
  refine le_antisymm ?_ ?_
  · rw [joinOfIrredSet_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    rw [coe_dualJoinIrredEquiv, OrderDual.toDual_le_toDual]
    exact meetOfPairedIrredSet_le hj
  · change OrderDual.ofDual (joinOfIrredSet ((dualJoinIrredEquiv hL) '' S)) ≤
      meetOfPairedIrredSet hL S
    rw [le_meetOfPairedIrredSet_iff]
    intro j hj
    have hle := le_joinOfIrredSet (Set.mem_image_of_mem (dualJoinIrredEquiv hL) hj)
    rwa [coe_dualJoinIrredEquiv] at hle

end Preliminaries

/-! ### 2. Overlapping Lattices and Label Sets (Definition 5.1 and Lemma 5.2) -/

section OverlappingDef

/-- Definition 5.1 (`def:overlapping`): a uniquely paired lattice `L` is **overlapping** if for
every cover relation `x ⋖ y` in `L`, there exists a unique join-irreducible $j \in M_L(x) \cap
J_L(y)$, i.e., $x \le \kappa_L(j)$ and $j \le y$. -/
def IsOverlappingLattice {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) : Prop :=
  ∀ ⦃x y : L⦄, x ⋖ y → ∃! j : JoinIrred L, x ≤ (uniquePairing hL j : L) ∧ (j : L) ≤ y

/-- Unfolding lemma for `IsOverlappingLattice`. -/
theorem isOverlappingLattice_def {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) :
    IsOverlappingLattice hL ↔
      ∀ ⦃x y : L⦄, x ⋖ y → ∃! j : JoinIrred L, x ≤ (uniquePairing hL j : L) ∧ (j : L) ≤ y := by
  rfl

/-- Cardinality characterization matching $|M_L(x) \cap J_L(y)| = 1$ in Definition 5.1 verbatim. -/
theorem isOverlappingLattice_iff_card_inter {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) :
    IsOverlappingLattice hL ↔
      ∀ ⦃x y : L⦄, x ⋖ y →
        Nat.card ↥(upperPairedJoinIrreds hL x ∩ lowerJoinIrreds L y) = 1 := by
  constructor
  · intro hOver x y hxy
    obtain ⟨j, hj, huniq⟩ := hOver hxy
    have : Unique ↥(upperPairedJoinIrreds hL x ∩ lowerJoinIrreds L y) :=
      { default := ⟨j, hj⟩
        uniq := fun ⟨j', hj'⟩ ↦ Subtype.ext (huniq j' hj') }
    exact Nat.card_unique
  · intro hcard x y hxy
    have hc := hcard hxy
    let _ : Fintype ↥(upperPairedJoinIrreds hL x ∩ lowerJoinIrreds L y) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hc
    obtain ⟨⟨j, hj⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hc
    refine ⟨j, hj, fun j' hj' ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨j', hj'⟩)

/-- The unique cover label $j_{xy} \in M_L(x) \cap J_L(y)$ of a cover `x ⋖ y` in an overlapping
lattice. -/
noncomputable def coverLabel {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) {x y : L} (hxy : x ⋖ y) :
    JoinIrred L :=
  (hOver hxy).choose

theorem coverLabel_spec {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) {x y : L} (hxy : x ⋖ y) :
    x ≤ (uniquePairing hL (coverLabel hOver hxy) : L) ∧ (coverLabel hOver hxy : L) ≤ y :=
  (hOver hxy).choose_spec.1

theorem coverLabel_eq_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) {x y : L} (hxy : x ⋖ y)
    (j : JoinIrred L) :
    coverLabel hOver hxy = j ↔ x ≤ (uniquePairing hL j : L) ∧ (j : L) ≤ y :=
  ⟨fun h ↦ h ▸ coverLabel_spec hOver hxy,
    fun hj ↦ ((hOver hxy).choose_spec.2 j hj).symm⟩

/-- Lemma 5.2 (`prop:covers`, first identity): if `x ⋖ y` is labeled by $j_{xy}$, then
$x \vee j_{xy} = y$. -/
theorem sup_coverLabel_eq {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) {x y : L} (hxy : x ⋖ y) :
    x ⊔ (coverLabel hOver hxy : L) = y := by
  obtain ⟨hxm, hjy⟩ := coverLabel_spec hOver hxy
  have hle : x ⊔ (coverLabel hOver hxy : L) ≤ y := sup_le hxy.le hjy
  rcases hxy.eq_or_eq le_sup_left hle with h_eq | h_eq
  · exfalso
    have hjx : (coverLabel hOver hxy : L) ≤ x := le_sup_right.trans h_eq.le
    exact (uniquePairing_isLatticePairing hL).not_le _ (hjx.trans hxm)
  · exact h_eq

/-- Lemma 5.2 (`prop:covers`, second identity): if `x ⋖ y` is labeled by $j_{xy}$, then
$y \wedge \kappa_L(j_{xy}) = x$. -/
theorem inf_uniquePairing_coverLabel_eq {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) {x y : L} (hxy : x ⋖ y) :
    y ⊓ (uniquePairing hL (coverLabel hOver hxy) : L) = x := by
  obtain ⟨hxm, hjy⟩ := coverLabel_spec hOver hxy
  have hge : x ≤ y ⊓ (uniquePairing hL (coverLabel hOver hxy) : L) := le_inf hxy.le hxm
  rcases hxy.eq_or_eq hge inf_le_left with h_eq | h_eq
  · exact h_eq
  · exfalso
    have hym : y ≤ (uniquePairing hL (coverLabel hOver hxy) : L) := h_eq.symm.le.trans inf_le_right
    exact (uniquePairing_isLatticePairing hL).not_le _ (hjy.trans hym)

/-- Definition 5.1 (`def:overlapping`): the **downward label set**
$\mathcal{D}_L(x) = \{j_{yx} : y \lessdot x\}$. -/
def downLabels {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) :
    Set (JoinIrred L) :=
  {j : JoinIrred L | ∃ (y : L) (hyx : y ⋖ x), coverLabel hOver hyx = j}

/-- Definition 5.1 (`def:overlapping`): the **upward label set**
$\mathcal{U}_L(x) = \{j_{xy} : x \lessdot y\}$. -/
def upLabels {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) :
    Set (JoinIrred L) :=
  {j : JoinIrred L | ∃ (y : L) (hxy : x ⋖ y), coverLabel hOver hxy = j}

@[simp]
theorem mem_downLabels_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {hOver : IsOverlappingLattice hL} {x : L} {j : JoinIrred L} :
    j ∈ downLabels hOver x ↔
      ∃ y : L, y ⋖ x ∧ y ≤ (uniquePairing hL j : L) ∧ (j : L) ≤ x := by
  simp only [downLabels, Set.mem_ofPred]
  constructor
  · rintro ⟨y, hyx, rfl⟩
    exact ⟨y, hyx, (coverLabel_spec hOver hyx).1, (coverLabel_spec hOver hyx).2⟩
  · rintro ⟨y, hyx, hym, hjx⟩
    exact ⟨y, hyx, (coverLabel_eq_iff hOver hyx j).mpr ⟨hym, hjx⟩⟩

@[simp]
theorem mem_upLabels_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {hOver : IsOverlappingLattice hL} {x : L} {j : JoinIrred L} :
    j ∈ upLabels hOver x ↔
      ∃ y : L, x ⋖ y ∧ x ≤ (uniquePairing hL j : L) ∧ (j : L) ≤ y := by
  simp only [upLabels, Set.mem_ofPred]
  constructor
  · rintro ⟨y, hxy, rfl⟩
    exact ⟨y, hxy, (coverLabel_spec hOver hxy).1, (coverLabel_spec hOver hxy).2⟩
  · rintro ⟨y, hxy, hxm, hjy⟩
    exact ⟨y, hxy, (coverLabel_eq_iff hOver hxy j).mpr ⟨hxm, hjy⟩⟩

theorem coverLabel_mem_downLabels {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) {y x : L} (hyx : y ⋖ x) :
    coverLabel hOver hyx ∈ downLabels hOver x :=
  ⟨y, hyx, rfl⟩

theorem coverLabel_mem_upLabels {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) {x y : L} (hxy : x ⋖ y) :
    coverLabel hOver hxy ∈ upLabels hOver x :=
  ⟨y, hxy, rfl⟩

theorem downLabels_subset_lowerJoinIrreds {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) :
    downLabels hOver x ⊆ lowerJoinIrreds L x := by
  intro j hj
  obtain ⟨_, _, _, hjx⟩ := mem_downLabels_iff.mp hj
  exact hjx

theorem upLabels_subset_upperPairedJoinIrreds {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) :
    upLabels hOver x ⊆ upperPairedJoinIrreds hL x := by
  intro j hj
  obtain ⟨_, _, hxm, _⟩ := mem_upLabels_iff.mp hj
  exact hxm

theorem disjoint_downLabels_upLabels {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) :
    Disjoint (downLabels hOver x) (upLabels hOver x) :=
  (disjoint_upperPairedJoinIrreds_lowerJoinIrreds hL x).symm.mono
    (downLabels_subset_lowerJoinIrreds hOver x)
    (upLabels_subset_upperPairedJoinIrreds hOver x)

@[simp]
theorem downLabels_bot {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) :
    downLabels hOver (⊥ : L) = ∅ := by
  ext j
  simp only [mem_downLabels_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro y ⟨hy, _, _⟩
  exact not_lt_bot hy.lt

@[simp]
theorem upLabels_top {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) :
    upLabels hOver (⊤ : L) = ∅ := by
  ext j
  simp only [mem_upLabels_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro y ⟨hy, _, _⟩
  exact not_top_lt hy.lt

/-- Order isomorphisms preserve `IsOverlappingLattice`. -/
theorem IsOverlappingLattice.map_orderIso {L : Type u} {M : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M)
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) :
    IsOverlappingLattice (isUniquelyPairedLattice_of_orderIso e hL) := by
  intro x y hxy
  have hxy' : e.symm x ⋖ e.symm y := by
    refine ⟨e.symm.lt_iff_lt.mpr hxy.lt, fun z hxz hzy ↦ ?_⟩
    exact hxy.2 (by simpa using e.lt_iff_lt.mpr hxz) (by simpa using e.lt_iff_lt.mpr hzy)
  obtain ⟨j, hj, huniq⟩ := hOver hxy'
  refine ⟨joinIrredOrderIsoEquiv e j, ?_, fun j' hj' ↦ ?_⟩
  · dsimp only
    rw [uniquePairing_orderIso_apply e hL j, coe_joinIrredOrderIsoEquiv,
      ← e.symm_apply_le, ← e.le_symm_apply]
    exact hj
  · set j₀ := (joinIrredOrderIsoEquiv e).symm j'
    have hj₀_eq : joinIrredOrderIsoEquiv e j₀ = j' :=
      (joinIrredOrderIsoEquiv e).apply_symm_apply j'
    rw [← hj₀_eq, uniquePairing_orderIso_apply e hL j₀, coe_joinIrredOrderIsoEquiv,
      ← e.symm_apply_le, ← e.le_symm_apply] at hj'
    rw [← hj₀_eq, huniq j₀ hj']

theorem mem_downLabels_orderIso_iff {L : Type u} {M : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M)
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) (j : JoinIrred L) :
    joinIrredOrderIsoEquiv e j ∈ downLabels (hOver.map_orderIso e) (e x) ↔
      j ∈ downLabels hOver x := by
  have hpair := uniquePairing_orderIso_apply e hL j
  simp only [mem_downLabels_iff, coe_joinIrredOrderIsoEquiv, hpair]
  constructor
  · rintro ⟨yM, hyx, hym, hjx⟩
    refine ⟨e.symm yM, ⟨by simpa using e.symm.lt_iff_lt.mpr hyx.lt, fun z h1 h2 ↦
      hyx.2 (by simpa using e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩,
      e.symm_apply_le.mpr hym, e.le_iff_le.mp hjx⟩
  · rintro ⟨y, hyx, hym, hjx⟩
    refine ⟨e y, ⟨e.lt_iff_lt.mpr hyx.lt, fun z h1 h2 ↦
      hyx.2 (by simpa using e.symm.lt_iff_lt.mpr h1) (by simpa using e.symm.lt_iff_lt.mpr h2)⟩,
      e.le_iff_le.mpr hym, e.le_iff_le.mpr hjx⟩

theorem mem_upLabels_orderIso_iff {L : Type u} {M : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M)
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) (j : JoinIrred L) :
    joinIrredOrderIsoEquiv e j ∈ upLabels (hOver.map_orderIso e) (e x) ↔
      j ∈ upLabels hOver x := by
  have hpair := uniquePairing_orderIso_apply e hL j
  simp only [mem_upLabels_iff, coe_joinIrredOrderIsoEquiv, hpair]
  constructor
  · rintro ⟨yM, hxy, hxm, hjy⟩
    refine ⟨e.symm yM, ⟨by simpa using e.symm.lt_iff_lt.mpr hxy.lt, fun z h1 h2 ↦
      hxy.2 (e.lt_iff_lt.mpr h1) (by simpa using e.lt_iff_lt.mpr h2)⟩,
      e.le_iff_le.mp hxm, e.le_symm_apply.mpr hjy⟩
  · rintro ⟨y, hxy, hxm, hjy⟩
    refine ⟨e y, ⟨e.lt_iff_lt.mpr hxy.lt, fun z h1 h2 ↦
      hxy.2 (by simpa using e.symm.lt_iff_lt.mpr h1) (by simpa using e.symm.lt_iff_lt.mpr h2)⟩,
      e.le_iff_le.mpr hxm, e.le_iff_le.mpr hjy⟩

/-- Order duality preserves `IsOverlappingLattice`: $L^{\mathrm{op}}$ is overlapping whenever $L$
is overlapping. -/
theorem IsOverlappingLattice.orderDual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) :
    IsOverlappingLattice (isUniquelyPairedLattice_orderDual_iff.mpr hL) := by
  intro u v huv
  have hyx : OrderDual.ofDual v ⋖ OrderDual.ofDual u := toDual_covBy_toDual_iff.mp huv
  obtain ⟨j, ⟨hvm, hju⟩, huniq⟩ := hOver hyx
  refine ⟨dualJoinIrredEquiv hL j, ?_, fun jd hjd ↦ ?_⟩
  · dsimp only
    rw [uniquePairing_dualJoinIrredEquiv, coe_dualJoinIrredEquiv]
    exact ⟨hju, hvm⟩
  · set j' := (dualJoinIrredEquiv hL).symm jd
    have hjd_eq : dualJoinIrredEquiv hL j' = jd := (dualJoinIrredEquiv hL).apply_symm_apply jd
    rw [← hjd_eq, uniquePairing_dualJoinIrredEquiv, coe_dualJoinIrredEquiv] at hjd
    rw [← hjd_eq, huniq j' ⟨hjd.2, hjd.1⟩]

/-- Under `dualJoinIrredEquiv`, downward labels in $L^{\mathrm{op}}$ correspond to upward labels
in $L$. -/
theorem mem_downLabels_orderDual_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) (j : JoinIrred L) :
    dualJoinIrredEquiv hL j ∈ downLabels hOver.orderDual (OrderDual.toDual x) ↔
      j ∈ upLabels hOver x := by
  simp only [mem_downLabels_iff, mem_upLabels_iff, uniquePairing_dualJoinIrredEquiv,
    coe_dualJoinIrredEquiv]
  constructor
  · rintro ⟨yd, hyd, h1, h2⟩
    exact ⟨OrderDual.ofDual yd, toDual_covBy_toDual_iff.mp hyd, h2, h1⟩
  · rintro ⟨y, hxy, hxm, hjy⟩
    exact ⟨OrderDual.toDual y, toDual_covBy_toDual_iff.mpr hxy, hjy, hxm⟩

/-- Under `dualJoinIrredEquiv`, upward labels in $L^{\mathrm{op}}$ correspond to downward labels
in $L$. -/
theorem mem_upLabels_orderDual_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) (j : JoinIrred L) :
    dualJoinIrredEquiv hL j ∈ upLabels hOver.orderDual (OrderDual.toDual x) ↔
      j ∈ downLabels hOver x := by
  simp only [mem_upLabels_iff, mem_downLabels_iff, uniquePairing_dualJoinIrredEquiv,
    coe_dualJoinIrredEquiv]
  constructor
  · rintro ⟨yd, hyd, h1, h2⟩
    exact ⟨OrderDual.ofDual yd, toDual_covBy_toDual_iff.mp hyd, h2, h1⟩
  · rintro ⟨y, hyx, hym, hjx⟩
    exact ⟨OrderDual.toDual y, toDual_covBy_toDual_iff.mpr hyx, hjx, hym⟩

end OverlappingDef

/-! ### 3. Compatibly Dismantlable Lattices are Overlapping (Proposition 5.3 & Corollaries) -/

section DismantlableOverlapping

/-- Cross-interval cover uniqueness lemma used in Proposition 5.3 and Corollary 5.4: for any prime
pair `(j₀, m₀)` in a uniquely paired lattice `L`, if `x ⋖ y`, `x ≤ m₀`, and `j₀ ≤ y`, then
`⟨j₀, ...⟩` is the unique element of $M_L(x) \cap J_L(y)$. -/
theorem existsUnique_inter_of_isPrimePair_covBy {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] (hL : IsUniquelyPairedLattice L) {j₀ m₀ x y : L} (hp : Order.IsPrimePair j₀ m₀)
    (hxy : x ⋖ y) (hx : x ≤ m₀) (hy : j₀ ≤ y) :
    ∃! j : JoinIrred L, x ≤ (uniquePairing hL j : L) ∧ (j : L) ≤ y := by
  let j₀' : JoinIrred L := ⟨j₀, hp.supPrime.supIrred⟩
  have hκ := uniquePairing_isLatticePairing hL
  have hm₀ : (uniquePairing hL j₀' : L) = m₀ := hκ.apply_eq_of_isPrimePair hp
  refine ⟨j₀', ⟨hm₀.symm ▸ hx, hy⟩, fun j ⟨hxm, hjy⟩ ↦ ?_⟩
  by_contra hne
  have hsup : x ⊔ (j : L) = y := by
    rcases hxy.eq_or_eq le_sup_left (sup_le hxy.le hjy) with h_eq | h_eq
    · exfalso; exact hκ.not_le j ((le_sup_right.trans h_eq.le).trans hxm)
    · exact h_eq
  have hinf : y ⊓ (uniquePairing hL j : L) = x := by
    rcases hxy.eq_or_eq (le_inf hxy.le hxm) inf_le_left with h_eq | h_eq
    · exact h_eq
    · exfalso; exact hκ.not_le j (hjy.trans (h_eq.symm.le.trans inf_le_right))
  have hj_not_m0 : ¬ (j : L) ≤ m₀ := fun hjm ↦
    hp.not_le (hy.trans (hsup ▸ sup_le hx hjm))
  have hj0_not_m : ¬ j₀ ≤ (uniquePairing hL j : L) := fun hj0m ↦
    hp.not_le ((le_inf hy hj0m).trans (hinf.le.trans hx))
  have hadj1 : (galoisGraph hL).Adj j j₀' :=
    (galoisGraph_adj hL j j₀').mpr ⟨hm₀.symm ▸ hj_not_m0, hne⟩
  have hadj2 : (galoisGraph hL).Adj j₀' j :=
    (galoisGraph_adj hL j₀' j).mpr ⟨hj0_not_m, Ne.symm hne⟩
  exact not_galoisGraph_symm_of_supPrime (j := j₀') hL hp.supPrime j ⟨hadj2, hadj1⟩

/-- Proposition 5.3: every compatibly dismantlable lattice is overlapping. -/
theorem IsCompatiblyDismantlable.isOverlappingLattice {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (h : IsCompatiblyDismantlable L) :
    IsOverlappingLattice h.isUniquelyPairedLattice := by
  induction h with
  | subsingleton L =>
    intro x y hxy
    exact False.elim (hxy.lt.ne (Subsingleton.elim x y))
  | @dismantle L _ _ _ hL j₀ m₀ hp _ _ hU hD hαi hαb hαp hβi hβb hβp ihU ihD =>
    let hd : IsDismantlingPair hL j₀ m₀ := ⟨hp, hU, hD, hαi, hαb, hαp, hβi, hβb, hβp⟩
    intro x y hxy
    rcases hp x with ⟨hx_m0, _⟩ | ⟨_, hj0_x⟩
    · rcases hp y with ⟨hy_m0, _⟩ | ⟨_, hj0_y⟩
      · -- Both `x, y ∈ L₀ = [⊥, m₀]`
        let x₀ : Set.Iic m₀ := ⟨x, hx_m0⟩
        let y₀ : Set.Iic m₀ := ⟨y, hy_m0⟩
        have hxy₀ : x₀ ⋖ y₀ := iic_covBy_iff.mpr hxy
        obtain ⟨j₀_D, ⟨hx_mD, hj_yD⟩, huniqD⟩ := ihD hxy₀
        let j : JoinIrred L := (iicJoinIrredEquiv m₀ j₀_D).1
        have hpb := hd.uniquePairing_lower_apply j₀_D
        refine ⟨j, ?_, fun j' ⟨hxm', hjy'⟩ ↦ ?_⟩
        · dsimp only
          refine ⟨?_, ?_⟩
          · have h1 : x ≤ (((uniquePairing hD.isUniquelyPairedLattice j₀_D :
                MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : L) := hx_mD
            rw [hpb] at h1
            exact h1.trans inf_le_right
          · rw [coe_iicJoinIrredEquiv]
            exact hj_yD
        · have hj'_m0 : (j' : L) ≤ m₀ := hjy'.trans hy_m0
          let j'_D : JoinIrred (Set.Iic m₀) := (iicJoinIrredEquiv m₀).symm ⟨j', hj'_m0⟩
          have hj'_D_eq : (iicJoinIrredEquiv m₀ j'_D).1 = j' := by
            simp [j'_D]
          have hpb' := hd.uniquePairing_lower_apply j'_D
          have hx_mD' : x₀ ≤ (uniquePairing hD.isUniquelyPairedLattice j'_D : Set.Iic m₀) := by
            rw [← Subtype.coe_le_coe, hpb', hj'_D_eq]
            exact le_inf hx_m0 hxm'
          have hj'_yD : (j'_D : Set.Iic m₀) ≤ y₀ := by
            rw [← Subtype.coe_le_coe, coe_iicJoinIrredEquiv_symm]
            exact hjy'
          have heqD : j'_D = j₀_D := huniqD j'_D ⟨hx_mD', hj'_yD⟩
          rw [← hj'_D_eq, heqD]
      · -- Cross-interval cover: `x ≤ m₀` and `j₀ ≤ y`
        exact existsUnique_inter_of_isPrimePair_covBy hL hp hxy hx_m0 hj0_y
    · -- `j₀ ≤ x`, hence `j₀ ≤ y`, so both `x, y ∈ L⁰ = [j₀, ⊤]`
      have hj0_y : j₀ ≤ y := hj0_x.trans hxy.le
      let xU : Set.Ici j₀ := ⟨x, hj0_x⟩
      let yU : Set.Ici j₀ := ⟨y, hj0_y⟩
      have hxyU : xU ⋖ yU := ici_covBy_iff.mpr hxy
      obtain ⟨jU, ⟨hx_mU, hj_yU⟩, huniqU⟩ := ihU hxyU
      let j_src := (dismantlingUpperAlphaEquiv hd).symm jU
      have hjU_eq : dismantlingUpperAlphaEquiv hd j_src = jU :=
        (dismantlingUpperAlphaEquiv hd).apply_symm_apply jU
      refine ⟨j_src.1, ?_, fun j' ⟨hxm', hjy'⟩ ↦ ?_⟩
      · dsimp only
        refine ⟨?_, ?_⟩
        · have h1 : x ≤ (((uniquePairing hU.isUniquelyPairedLattice jU :
              MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) := hx_mU
          rw [← hjU_eq, hd.uniquePairing_upper_apply j_src] at h1
          exact h1
        · have h1 : j₀ ⊔ (j_src.1 : L) ≤ y := by
            rw [← coe_dismantlingUpperAlphaEquiv hd j_src, hjU_eq]
            exact hj_yU
          exact le_sup_right.trans h1
      · have hj0_m' : j₀ ≤ (uniquePairing hL j' : L) := hj0_x.trans hxm'
        let j'_U := dismantlingUpperAlphaEquiv hd ⟨j', hj0_m'⟩
        have hx_mU' : xU ≤ (uniquePairing hU.isUniquelyPairedLattice j'_U : Set.Ici j₀) := by
          rw [← Subtype.coe_le_coe, hd.uniquePairing_upper_apply ⟨j', hj0_m'⟩]
          exact hxm'
        have hj'_yU : (j'_U : Set.Ici j₀) ≤ yU := by
          rw [← Subtype.coe_le_coe, coe_dismantlingUpperAlphaEquiv]
          exact sup_le hj0_y hjy'
        have heqU : j'_U = jU := huniqU j'_U ⟨hx_mU', hj'_yU⟩
        have heq_src : (⟨j', hj0_m'⟩ : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)}) =
            j_src :=
          (dismantlingUpperAlphaEquiv hd).eq_symm_apply.mpr heqU
        exact congrArg Subtype.val heq_src

/-- Corollary 5.4 (`cor:down_labels`): in an overlapping lattice (in particular, any compatibly
dismantlable lattice with dismantling pair `(j₀, m₀)`), if `x ⋖ y`, `x ≤ m₀`, and `j₀ ≤ y`, then
the cover label $j_{xy}$ is $j_0$. -/
theorem coverLabel_eq_of_dismantling_cross {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) {j₀ m₀ x y : L}
    (hp : Order.IsPrimePair j₀ m₀) (hxy : x ⋖ y) (hx : x ≤ m₀) (hy : j₀ ≤ y) :
    coverLabel hOver hxy = ⟨j₀, hp.supPrime.supIrred⟩ := by
  let j₀' : JoinIrred L := ⟨j₀, hp.supPrime.supIrred⟩
  have hm₀ : (uniquePairing hL j₀' : L) = m₀ :=
    (uniquePairing_isLatticePairing hL).apply_eq_of_isPrimePair hp
  exact (coverLabel_eq_iff hOver hxy j₀').mpr ⟨hm₀.symm ▸ hx, hy⟩

/-- Corollary 5.5 (`cor:label_sets_in_intervals`, first identity $\mathcal{D}_{L_0}(x) =
\mathcal{D}_L(x)$ for $x \le m_0$): under `iicJoinIrredEquiv m₀`, $\mathcal{D}_{L_0}(x)$ maps
onto $\mathcal{D}_L(x)$. -/
theorem downLabels_dismantling_lower {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀)
    {x : L} (hx : x ≤ m₀) :
    let hOver := hd.isCompatiblyDismantlable.isOverlappingLattice
    let hOverD := hd.lowerDismantlable.isOverlappingLattice
    (fun j : JoinIrred (Set.Iic m₀) ↦ (iicJoinIrredEquiv m₀ j).1) ''
        downLabels hOverD ⟨x, hx⟩ =
      downLabels hOver x := by
  intro hOver hOverD
  ext j
  simp only [Set.mem_image, mem_downLabels_iff]
  constructor
  · rintro ⟨jD, ⟨yD, hyxD, hymD, hjxD⟩, rfl⟩
    refine ⟨yD.1, iic_covBy_iff.mp hyxD, ?_, ?_⟩
    · have hpb := hd.uniquePairing_lower_apply jD
      have h1 : (yD : L) ≤ (((uniquePairing hd.lowerDismantlable.isUniquelyPairedLattice jD :
          MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : L) := hymD
      rw [hpb] at h1
      exact h1.trans inf_le_right
    · rw [coe_iicJoinIrredEquiv]
      exact hjxD
  · rintro ⟨y, hyx, hym, hjx⟩
    have hj_m0 : (j : L) ≤ m₀ := hjx.trans hx
    let jD : JoinIrred (Set.Iic m₀) := (iicJoinIrredEquiv m₀).symm ⟨j, hj_m0⟩
    have hjD_eq : (iicJoinIrredEquiv m₀ jD).1 = j := by simp [jD]
    refine ⟨jD, ⟨⟨y, hyx.le.trans hx⟩, iic_covBy_iff.mpr hyx, ?_, ?_⟩, hjD_eq⟩
    · rw [← Subtype.coe_le_coe, hd.uniquePairing_lower_apply jD, hjD_eq]
      exact le_inf (hyx.le.trans hx) hym
    · rw [← Subtype.coe_le_coe, coe_iicJoinIrredEquiv_symm]
      exact hjx

/-- Corollary 5.5 (`cor:label_sets_in_intervals`, second identity $\mathcal{U}_{L_0}(x) =
\mathcal{U}_L(x) \setminus \{j_0\}$ for $x \le m_0$). -/
theorem upLabels_dismantling_lower {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀)
    {x : L} (hx : x ≤ m₀) :
    let hOver := hd.isCompatiblyDismantlable.isOverlappingLattice
    let hOverD := hd.lowerDismantlable.isOverlappingLattice
    let j₀' : JoinIrred L := ⟨j₀, hd.primePair.supPrime.supIrred⟩
    (fun j : JoinIrred (Set.Iic m₀) ↦ (iicJoinIrredEquiv m₀ j).1) ''
        upLabels hOverD ⟨x, hx⟩ =
      upLabels hOver x \ {j₀'} := by
  intro hOver hOverD j₀'
  ext j
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, mem_upLabels_iff]
  constructor
  · rintro ⟨jD, ⟨yD, hxyD, hxmD, hjyD⟩, rfl⟩
    refine ⟨⟨yD.1, iic_covBy_iff.mp hxyD, ?_, ?_⟩, fun h_eq ↦ ?_⟩
    · have hpb := hd.uniquePairing_lower_apply jD
      have h1 : x ≤ (((uniquePairing hd.lowerDismantlable.isUniquelyPairedLattice jD :
          MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : L) := hxmD
      rw [hpb] at h1
      exact h1.trans inf_le_right
    · rw [coe_iicJoinIrredEquiv]
      exact hjyD
    · have hj_m0 : ((iicJoinIrredEquiv m₀ jD).1 : L) ≤ m₀ := (iicJoinIrredEquiv m₀ jD).2
      rw [h_eq] at hj_m0
      exact hd.primePair.not_le hj_m0
  · rintro ⟨⟨y, hxy, hxm, hjy⟩, hne⟩
    rcases hd.primePair y with ⟨hy_m0, _⟩ | ⟨_, hj0_y⟩
    · have hj_m0 : (j : L) ≤ m₀ := hjy.trans hy_m0
      let jD : JoinIrred (Set.Iic m₀) := (iicJoinIrredEquiv m₀).symm ⟨j, hj_m0⟩
      have hjD_eq : (iicJoinIrredEquiv m₀ jD).1 = j := by simp [jD]
      refine ⟨jD, ⟨⟨y, hy_m0⟩, iic_covBy_iff.mpr hxy, ?_, ?_⟩, hjD_eq⟩
      · rw [← Subtype.coe_le_coe, hd.uniquePairing_lower_apply jD, hjD_eq]
        exact le_inf hx hxm
      · rw [← Subtype.coe_le_coe, coe_iicJoinIrredEquiv_symm]
        exact hjy
    · exfalso
      have huniq := existsUnique_inter_of_isPrimePair_covBy hL hd.primePair hxy hx hj0_y
      obtain ⟨j_u, _, huniq_u⟩ := huniq
      have h1 : j = j_u := huniq_u j ⟨hxm, hjy⟩
      have hm₀ : (uniquePairing hL j₀' : L) = m₀ :=
        (uniquePairing_isLatticePairing hL).apply_eq_of_isPrimePair hd.primePair
      have h2 : j₀' = j_u := huniq_u j₀' ⟨hm₀.symm ▸ hx, hj0_y⟩
      exact hne (h1.trans h2.symm)

/-- Corollary 5.5 (`cor:label_sets_in_intervals`, third assertion: for $j_0 \le x$, $\alpha$
induces a bijection from $\mathcal{D}_L(x) \setminus \{j_0\}$ onto $\mathcal{D}_{L^0}(x)$). -/
theorem downLabels_dismantling_upper {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀)
    {x : L} (hx : j₀ ≤ x) :
    let hOver := hd.isCompatiblyDismantlable.isOverlappingLattice
    let hOverU := hd.upperDismantlable.isOverlappingLattice
    let j₀' : JoinIrred L := ⟨j₀, hd.primePair.supPrime.supIrred⟩
    (∀ j ∈ downLabels hOver x \ {j₀'}, j₀ ≤ (uniquePairing hL j : L)) ∧
      (dismantlingUpperAlphaEquiv hd) ''
          {j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} |
            j.1 ∈ downLabels hOver x \ {j₀'}} =
        downLabels hOverU ⟨x, hx⟩ := by
  intro hOver hOverU j₀'
  have hdom : ∀ j ∈ downLabels hOver x \ {j₀'}, j₀ ≤ (uniquePairing hL j : L) := by
    intro j ⟨hj_mem, hj_ne⟩
    rw [mem_downLabels_iff] at hj_mem
    obtain ⟨y, hyx, hym, hjx⟩ := hj_mem
    rcases hd.primePair y with ⟨hy_m0, _⟩ | ⟨_, hj0_y⟩
    · exfalso
      obtain ⟨j_u, _, huniq_u⟩ :=
        existsUnique_inter_of_isPrimePair_covBy hL hd.primePair hyx hy_m0 hx
      have hm₀ : (uniquePairing hL j₀' : L) = m₀ :=
        (uniquePairing_isLatticePairing hL).apply_eq_of_isPrimePair hd.primePair
      exact hj_ne ((huniq_u j ⟨hym, hjx⟩).trans (huniq_u j₀' ⟨hm₀.symm ▸ hy_m0, hx⟩).symm)
    · exact hj0_y.trans hym
  refine ⟨hdom, ?_⟩
  ext jU
  simp only [Set.mem_image, Set.mem_ofPred, Set.mem_sdiff, Set.mem_singleton_iff,
    mem_downLabels_iff]
  constructor
  · rintro ⟨⟨j, hj0_m⟩, ⟨⟨y, hyx, hym, hjx⟩, hj_ne⟩, rfl⟩
    have hj0_y : j₀ ≤ y := by
      rcases hd.primePair y with ⟨hy_m0, _⟩ | ⟨_, hj0_y⟩
      · exfalso
        obtain ⟨j_u, _, huniq_u⟩ :=
          existsUnique_inter_of_isPrimePair_covBy hL hd.primePair hyx hy_m0 hx
        have hm₀ : (uniquePairing hL j₀' : L) = m₀ :=
          (uniquePairing_isLatticePairing hL).apply_eq_of_isPrimePair hd.primePair
        exact hj_ne ((huniq_u j ⟨hym, hjx⟩).trans (huniq_u j₀' ⟨hm₀.symm ▸ hy_m0, hx⟩).symm)
      · exact hj0_y
    refine ⟨⟨y, hj0_y⟩, ici_covBy_iff.mpr hyx, ?_, ?_⟩
    · rw [← Subtype.coe_le_coe, hd.uniquePairing_upper_apply ⟨j, hj0_m⟩]
      exact hym
    · rw [← Subtype.coe_le_coe, coe_dismantlingUpperAlphaEquiv]
      exact sup_le hx hjx
  · rintro ⟨yU, hyxU, hymU, hjxU⟩
    let j_src := (dismantlingUpperAlphaEquiv hd).symm jU
    have hjU_eq : dismantlingUpperAlphaEquiv hd j_src = jU :=
      (dismantlingUpperAlphaEquiv hd).apply_symm_apply jU
    refine ⟨j_src, ⟨⟨yU.1, ici_covBy_iff.mp hyxU, ?_, ?_⟩, ?_⟩, hjU_eq⟩
    · have h1 : (yU : L) ≤ (((uniquePairing hd.upperDismantlable.isUniquelyPairedLattice jU :
          MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) := hymU
      rw [← hjU_eq, hd.uniquePairing_upper_apply j_src] at h1
      exact h1
    · have h1 : j₀ ⊔ (j_src.1 : L) ≤ x := by
        rw [← coe_dismantlingUpperAlphaEquiv hd j_src, hjU_eq]
        exact hjxU
      exact le_sup_right.trans h1
    · intro h_eq
      have h := j_src.2
      rw [h_eq] at h
      exact (uniquePairing_isLatticePairing hL).not_le j₀' h

/-- Corollary 5.5 (`cor:label_sets_in_intervals`, fourth assertion: for $j_0 \le x$, $\alpha$
induces a bijection from $\mathcal{U}_L(x)$ onto $\mathcal{U}_{L^0}(x)$). -/
theorem upLabels_dismantling_upper {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀)
    {x : L} (hx : j₀ ≤ x) :
    let hOver := hd.isCompatiblyDismantlable.isOverlappingLattice
    let hOverU := hd.upperDismantlable.isOverlappingLattice
    (∀ j ∈ upLabels hOver x, j₀ ≤ (uniquePairing hL j : L)) ∧
      (dismantlingUpperAlphaEquiv hd) ''
          {j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} | j.1 ∈ upLabels hOver x} =
        upLabels hOverU ⟨x, hx⟩ := by
  intro hOver hOverU
  have hdom : ∀ j ∈ upLabels hOver x, j₀ ≤ (uniquePairing hL j : L) := by
    intro j hj_mem
    rw [mem_upLabels_iff] at hj_mem
    obtain ⟨_, _, hxm, _⟩ := hj_mem
    exact hx.trans hxm
  refine ⟨hdom, ?_⟩
  ext jU
  simp only [Set.mem_image, Set.mem_ofPred, mem_upLabels_iff]
  constructor
  · rintro ⟨⟨j, hj0_m⟩, ⟨y, hxy, hxm, hjy⟩, rfl⟩
    refine ⟨⟨y, hx.trans hxy.le⟩, ici_covBy_iff.mpr hxy, ?_, ?_⟩
    · rw [← Subtype.coe_le_coe, hd.uniquePairing_upper_apply ⟨j, hj0_m⟩]
      exact hxm
    · rw [← Subtype.coe_le_coe, coe_dismantlingUpperAlphaEquiv]
      exact sup_le (hx.trans hxy.le) hjy
  · rintro ⟨yU, hxyU, hxmU, hjyU⟩
    let j_src := (dismantlingUpperAlphaEquiv hd).symm jU
    have hjU_eq : dismantlingUpperAlphaEquiv hd j_src = jU :=
      (dismantlingUpperAlphaEquiv hd).apply_symm_apply jU
    refine ⟨j_src, ⟨yU.1, ici_covBy_iff.mp hxyU, ?_, ?_⟩, hjU_eq⟩
    · have h1 : x ≤ (((uniquePairing hd.upperDismantlable.isUniquelyPairedLattice jU :
          MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) := hxmU
      rw [← hjU_eq, hd.uniquePairing_upper_apply j_src] at h1
      exact h1
    · have h1 : j₀ ⊔ (j_src.1 : L) ≤ yU.1 := by
        rw [← coe_dismantlingUpperAlphaEquiv hd j_src, hjU_eq]
        exact hjyU
      exact le_sup_right.trans h1

end DismantlableOverlapping

/-! ### 4. Element Reconstruction and Meet/Join Label Membership (Theorem 5.6 & Lemma 5.7) -/

section LabelsAndMeets

/-- Theorem 5.6 (`thm:labels`, join identity $x = \bigvee \mathcal{D}_L(x)$, proved in full
generality for all overlapping lattices, hence in particular for all compatibly dismantlable
lattices). -/
theorem sup_downLabels_eq {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) :
    joinOfIrredSet (downLabels hOver x) = x := by
  have hle : joinOfIrredSet (downLabels hOver x) ≤ x :=
    joinOfIrredSet_le_iff.mpr fun j hj ↦ downLabels_subset_lowerJoinIrreds hOver x hj
  rcases eq_or_lt_of_le hle with h_eq | hlt
  · exact h_eq
  · exfalso
    obtain ⟨y, hj_le_y, hyx⟩ := exists_le_covBy_of_lt hlt
    have hj_mem : coverLabel hOver hyx ∈ downLabels hOver x := coverLabel_mem_downLabels hOver hyx
    have hj_le_y' : (coverLabel hOver hyx : L) ≤ y :=
      (le_joinOfIrredSet hj_mem).trans hj_le_y
    have hsup := sup_coverLabel_eq hOver hyx
    rw [sup_eq_left.mpr hj_le_y'] at hsup
    exact hyx.lt.ne hsup

/-- Theorem 5.6 (`thm:labels`, meet identity $x = \bigwedge \kappa_L(\mathcal{U}_L(x))$). -/
theorem inf_uniquePairing_upLabels_eq {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) (x : L) :
    meetOfPairedIrredSet hL (upLabels hOver x) = x := by
  have hd := sup_downLabels_eq hOver.orderDual (OrderDual.toDual x)
  have himg : downLabels hOver.orderDual (OrderDual.toDual x) =
      (dualJoinIrredEquiv hL) '' upLabels hOver x := by
    ext jd
    constructor
    · intro hjd
      refine ⟨(dualJoinIrredEquiv hL).symm jd, ?_, (dualJoinIrredEquiv hL).apply_symm_apply jd⟩
      rw [← mem_downLabels_orderDual_iff hOver x]
      simpa using hjd
    · rintro ⟨j, hj, rfl⟩
      exact (mem_downLabels_orderDual_iff hOver x j).mpr hj
  rw [himg, joinOfIrredSet_orderDual_image] at hd
  exact OrderDual.toDual.injective hd

/-- Theorem 5.6 (`thm:labels`, injectivity of $\mathcal{D}_L$): every element $x \in L$ is uniquely
determined by its downward label set $\mathcal{D}_L(x)$. -/
theorem downLabels_injective {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) :
    Function.Injective (downLabels hOver) := by
  intro x y hxy
  rw [← sup_downLabels_eq hOver x, ← sup_downLabels_eq hOver y, hxy]

/-- Theorem 5.6 (`thm:labels`, injectivity of $\mathcal{U}_L$): every element $x \in L$ is uniquely
determined by its upward label set $\mathcal{U}_L(x)$. -/
theorem upLabels_injective {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} (hOver : IsOverlappingLattice hL) :
    Function.Injective (upLabels hOver) := by
  intro x y hxy
  rw [← inf_uniquePairing_upLabels_eq hOver x, ← inf_uniquePairing_upLabels_eq hOver y, hxy]

/-- Lemma 5.7 (`lem:meets_are_labeled`, first claim): in a compatibly dismantlable lattice `L`, if
$j \in \mathcal{J}_L$ satisfies $j \le x$, then $j \in \mathcal{U}_L(x \wedge \kappa_L(j))$. -/
theorem mem_upLabels_inf_uniquePairing {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hCD : IsCompatiblyDismantlable L) {x : L} {j : JoinIrred L} (hjx : (j : L) ≤ x) :
    j ∈ upLabels hCD.isOverlappingLattice
      (x ⊓ (uniquePairing hCD.isUniquelyPairedLattice j : L)) := by
  induction hCD with
  | subsingleton L =>
    exact False.elim (j.2.ne_bot (Subsingleton.elim j.1 ⊥))
  | @dismantle L _ _ _ hL j₀ m₀ hp _ _ hU hD hαi hαb hαp hβi hβb hβp ihU ihD =>
    let hd : IsDismantlingPair hL j₀ m₀ := ⟨hp, hU, hD, hαi, hαb, hαp, hβi, hβb, hβp⟩
    set m := (uniquePairing hL j : L)
    rw [mem_upLabels_iff]
    change ∃ y : L, (x ⊓ m) ⋖ y ∧ x ⊓ m ≤ m ∧ (j : L) ≤ y
    rcases hp x with ⟨hx_m0, _⟩ | ⟨_, hj0_x⟩
    · -- Case `x ∈ L₀ = [⊥, m₀]`
      have hj_m0 : (j : L) ≤ m₀ := hjx.trans hx_m0
      let jD : JoinIrred (Set.Iic m₀) := (iicJoinIrredEquiv m₀).symm ⟨j, hj_m0⟩
      have hjD_eq : (iicJoinIrredEquiv m₀ jD).1 = j := by simp [jD]
      let xD : Set.Iic m₀ := ⟨x, hx_m0⟩
      have hjxD : (jD : Set.Iic m₀) ≤ xD := by
        rw [← Subtype.coe_le_coe, coe_iicJoinIrredEquiv_symm]
        exact hjx
      have hmemD := ihD hjxD
      rw [mem_upLabels_iff] at hmemD
      obtain ⟨yD, hcovD, _, hj_yD⟩ := hmemD
      have hinf_eq : ((xD ⊓ (uniquePairing hD.isUniquelyPairedLattice jD : Set.Iic m₀) :
          Set.Iic m₀) : L) = x ⊓ m := by
        change x ⊓ (((uniquePairing hD.isUniquelyPairedLattice jD :
            MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : L) = x ⊓ m
        rw [hd.uniquePairing_lower_apply jD, hjD_eq]
        calc x ⊓ (m₀ ⊓ m) = (x ⊓ m₀) ⊓ m := (inf_assoc _ _ _).symm
          _ = x ⊓ m := by rw [inf_eq_left.mpr hx_m0]
      refine ⟨yD.1, ?_, inf_le_right, ?_⟩
      · have hcovL := iic_covBy_iff.mp hcovD
        rwa [hinf_eq] at hcovL
      · have h1 : (((jD : Set.Iic m₀) : L)) ≤ yD.1 := hj_yD
        rwa [coe_iicJoinIrredEquiv_symm] at h1
    · -- Case `x ∈ L⁰ = [j₀, ⊤]`
      rcases hp m with ⟨hm_m0, _⟩ | ⟨_, hj0_m⟩
      · by_cases hm_eq : m = m₀
        · -- Subcase `m = m₀` (so `j = j₀'`)
          let j₀' : JoinIrred L := ⟨j₀, hp.supPrime.supIrred⟩
          have hm₀ : (uniquePairing hL j₀' : L) = m₀ :=
            (uniquePairing_isLatticePairing hL).apply_eq_of_isPrimePair hp
          have hj_eq : j = j₀' := (uniquePairing hL).injective (Subtype.ext (hm_eq.trans hm₀.symm))
          obtain ⟨u, v, hxm_u, hu_m0, hj0_v, hvx, huv_cov⟩ :=
            exists_cross_covBy_of_isPrimePair hp (inf_le_left : x ⊓ m ≤ x)
              (inf_le_right.trans hm_eq.le) hj0_x
          have hu_eq : u = x ⊓ m :=
            le_antisymm (le_inf (huv_cov.le.trans hvx) (hm_eq ▸ hu_m0)) hxm_u
          refine ⟨v, hu_eq ▸ huv_cov, inf_le_right, ?_⟩
          rw [hj_eq]
          exact hj0_v
        · -- Subcase `m < m₀`: `j₀ → j` in `G_L`, so `j ≤ m₀` by Proposition 3.7
          let j₀' : JoinIrred L := ⟨j₀, hp.supPrime.supIrred⟩
          have hm₀ : (uniquePairing hL j₀' : L) = m₀ :=
            (uniquePairing_isLatticePairing hL).apply_eq_of_isPrimePair hp
          have hne : j₀' ≠ j := fun h_eq ↦ hm_eq <|
            (congrArg Subtype.val (congrArg (uniquePairing hL) h_eq.symm)).trans hm₀
          have hj0_not_m : ¬ j₀ ≤ m := fun hj0m ↦ hp.not_le (hj0m.trans hm_m0)
          have hadj : (galoisGraph hL).Adj j₀' j :=
            (galoisGraph_adj hL j₀' j).mpr ⟨hj0_not_m, hne⟩
          have hj_m0 : (j : L) ≤ m₀ := by
            by_contra hnot
            have hadj_rev : (galoisGraph hL).Adj j j₀' :=
              (galoisGraph_adj hL j j₀').mpr ⟨hm₀.symm ▸ hnot, hne.symm⟩
            exact not_galoisGraph_symm_of_supPrime (j := j₀') hL hp.supPrime j ⟨hadj, hadj_rev⟩
          let jD : JoinIrred (Set.Iic m₀) := (iicJoinIrredEquiv m₀).symm ⟨j, hj_m0⟩
          have hjD_eq : (iicJoinIrredEquiv m₀ jD).1 = j := by simp [jD]
          let xD : Set.Iic m₀ := ⟨m₀ ⊓ x, Set.mem_Iic.mpr inf_le_left⟩
          have hjxD : (jD : Set.Iic m₀) ≤ xD := by
            rw [← Subtype.coe_le_coe, coe_iicJoinIrredEquiv_symm]
            exact le_inf hj_m0 hjx
          have hmemD := ihD hjxD
          rw [mem_upLabels_iff] at hmemD
          obtain ⟨yD, hcovD, _, hj_yD⟩ := hmemD
          have hinf_eq : ((xD ⊓ (uniquePairing hD.isUniquelyPairedLattice jD : Set.Iic m₀) :
              Set.Iic m₀) : L) = x ⊓ m := by
            change (m₀ ⊓ x) ⊓ (((uniquePairing hD.isUniquelyPairedLattice jD :
                MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : L) = x ⊓ m
            rw [hd.uniquePairing_lower_apply jD, hjD_eq]
            calc (m₀ ⊓ x) ⊓ (m₀ ⊓ m) = x ⊓ (m₀ ⊓ m) := by ac_rfl
              _ = x ⊓ m := by rw [inf_eq_right.mpr hm_m0]
          refine ⟨yD.1, ?_, inf_le_right, ?_⟩
          · have hcovL := iic_covBy_iff.mp hcovD
            rwa [hinf_eq] at hcovL
          · have h1 : (((jD : Set.Iic m₀) : L)) ≤ yD.1 := hj_yD
            rwa [coe_iicJoinIrredEquiv_symm] at h1
      · -- Subcase `j₀ ≤ m`: induct on `L⁰ = [j₀, ⊤]`
        let jU : JoinIrred (Set.Ici j₀) := dismantlingUpperAlphaEquiv hd ⟨j, hj0_m⟩
        let xU : Set.Ici j₀ := ⟨x, hj0_x⟩
        have hjxU : (jU : Set.Ici j₀) ≤ xU := by
          rw [← Subtype.coe_le_coe, coe_dismantlingUpperAlphaEquiv]
          exact sup_le hj0_x hjx
        have hmemU := ihU hjxU
        rw [mem_upLabels_iff] at hmemU
        obtain ⟨yU, hcovU, _, hj_yU⟩ := hmemU
        have hpb : (((uniquePairing hU.isUniquelyPairedLattice jU :
            MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) = m :=
          hd.uniquePairing_upper_apply ⟨j, hj0_m⟩
        have hinf_eq : ((xU ⊓ (uniquePairing hU.isUniquelyPairedLattice jU : Set.Ici j₀) :
            Set.Ici j₀) : L) = x ⊓ m := by
          change x ⊓ (((uniquePairing hU.isUniquelyPairedLattice jU :
              MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) = x ⊓ m
          rw [hpb]
        refine ⟨yU.1, ?_, inf_le_right, ?_⟩
        · have hcovL := ici_covBy_iff.mp hcovU
          rwa [hinf_eq] at hcovL
        · have h1 : j₀ ⊔ (j : L) ≤ yU.1 := by
            rw [← coe_dismantlingUpperAlphaEquiv hd ⟨j, hj0_m⟩]
            exact hj_yU
          exact le_sup_right.trans h1

/-- Lemma 5.7 (`lem:meets_are_labeled`, second claim): in a compatibly dismantlable lattice `L`, if
$j \in \mathcal{J}_L$ satisfies $x \le \kappa_L(j)$, then $j \in \mathcal{D}_L(x \vee j)$. -/
theorem mem_downLabels_sup {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hCD : IsCompatiblyDismantlable L) {x : L} {j : JoinIrred L}
    (hxm : x ≤ (uniquePairing hCD.isUniquelyPairedLattice j : L)) :
    j ∈ downLabels hCD.isOverlappingLattice (x ⊔ (j : L)) := by
  let hCDd := isCompatiblyDismantlable_orderDual hCD
  let hL := hCD.isUniquelyPairedLattice
  have hLd_eq : hCDd.isUniquelyPairedLattice = isUniquelyPairedLattice_orderDual_iff.mpr hL :=
    Subsingleton.elim _ _
  let jd : JoinIrred Lᵒᵈ := dualJoinIrredEquiv hL j
  have hjd_le : (jd : Lᵒᵈ) ≤ OrderDual.toDual x := by
    rw [coe_dualJoinIrredEquiv]
    exact hxm
  have hmem := mem_upLabels_inf_uniquePairing hCDd hjd_le
  rw [mem_upLabels_iff] at hmem
  obtain ⟨yd, hcovd, h1, h2⟩ := hmem
  have hpair_jd : ((uniquePairing hCDd.isUniquelyPairedLattice jd : MeetIrred Lᵒᵈ) : Lᵒᵈ) =
      OrderDual.toDual (j : L) := by
    rw [hLd_eq, uniquePairing_dualJoinIrredEquiv]
  rw [hpair_jd] at hcovd h1
  rw [coe_dualJoinIrredEquiv] at h2
  rw [mem_downLabels_iff]
  exact ⟨OrderDual.ofDual yd, toDual_covBy_toDual_iff.mp hcovd, h2, h1⟩

end LabelsAndMeets

end Papers.arxiv_2111_08122
