module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Grätzer, "Atom-generated planar
   lattices", arXiv:2104.13532, https://arxiv.org/abs/2104.13532. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_13532.SmallAGP
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Atoms.Finite

/-!
# Boundary Chains of Atom-Generated Planar Lattices

This module formalizes Section 3 and Theorem 1 of G. Grätzer, *Atom-generated planar lattices*,
`arXiv:2104.13532v1` (`atomgen.tex`), on top of
`Papers.arxiv_2104_13532.SmallAGP`, under standard Lean axioms:
1. **Atom index intervals (`\eqref{E:At}`, ``)**:
   `atomIndexSet`, order-connectedness `ordConnected_atomIndexSet`, monotonicity
   `atomIndexSet_mono`, and meet preservation `atomIndexSet_inf`.
2. **Upper and interval atom sublattices (`\eqref{E:Mk}`, ``, `\eqref{E:Mkk}`,
   ``)**:
   `upperAtomSet` / `upperAtomSublattice`, `intervalAtomSet` / `intervalAtomSet_eq_inter_reflect` /
   `intervalAtomSublattice`.
3. **Prefix atom ideals and lattice decomposition (`\eqref{E:Jk}`, ``)**:
   `prefixAtomJoin`, `prefixAtomIdeal`, and `prefixAtomIdeal_union_upperAtomSet_eq_univ`.
4. **Explicit left and right boundary chains (`\eqref{E:chain}`, ``)**:
   `leftBoundaryAtomElem`, `leftBoundaryAtomChain`, `isMaxChain_leftBoundaryAtomChain`,
   `leftBoundaryAtomChain_eq_leftBoundary`, `leftBoundaryAtomChain_spec`, and by horizontal
   reflection symmetry `rightBoundaryAtomElem`, `rightBoundaryAtomChain`,
   `antitone_rightBoundaryAtomElem`, `isMaxChain_rightBoundaryAtomChain`,
   `rightBoundaryAtomChain_eq_rightBoundary`, `rightBoundaryAtomChain_spec`.
5. **Boundary cardinality bounds (`` and Section 2 verification)**:
   `card_leftBoundary_le_card_atoms_succ`, `card_rightBoundary_le_card_atoms_succ`,
   `card_boundaries_le_card_atoms_succ`, and `card_boundaries_threeAtomModel_le_four`.

## Main declarations

- `Papers.arxiv_2104_13532.atomIndexSet`,
  `Papers.arxiv_2104_13532.ordConnected_atomIndexSet`,
  `Papers.arxiv_2104_13532.atomIndexSet_mono`, `Papers.arxiv_2104_13532.atomIndexSet_inf`.
- `Papers.arxiv_2104_13532.upperAtomSet`, `Papers.arxiv_2104_13532.upperAtomSublattice`,
  `Papers.arxiv_2104_13532.intervalAtomSet`,
  `Papers.arxiv_2104_13532.intervalAtomSet_eq_inter_reflect`,
  `Papers.arxiv_2104_13532.intervalAtomSublattice`.
- `Papers.arxiv_2104_13532.prefixAtomJoin`, `Papers.arxiv_2104_13532.prefixAtomIdeal`,
  `Papers.arxiv_2104_13532.prefixAtomIdeal_union_upperAtomSet_eq_univ`.
- `Papers.arxiv_2104_13532.leftBoundaryAtomElem`,
  `Papers.arxiv_2104_13532.leftBoundaryAtomChain`,
  `Papers.arxiv_2104_13532.isMaxChain_leftBoundaryAtomChain`,
  `Papers.arxiv_2104_13532.leftBoundaryAtomChain_eq_leftBoundary`,
  `Papers.arxiv_2104_13532.leftBoundaryAtomChain_spec`.
- `Papers.arxiv_2104_13532.rightBoundaryAtomElem`,
  `Papers.arxiv_2104_13532.rightBoundaryAtomChain`,
  `Papers.arxiv_2104_13532.antitone_rightBoundaryAtomElem`,
  `Papers.arxiv_2104_13532.isMaxChain_rightBoundaryAtomChain`,
  `Papers.arxiv_2104_13532.rightBoundaryAtomChain_eq_rightBoundary`,
  `Papers.arxiv_2104_13532.rightBoundaryAtomChain_spec`.
- `Papers.arxiv_2104_13532.card_leftBoundary_le_card_atoms_succ`,
  `Papers.arxiv_2104_13532.card_rightBoundary_le_card_atoms_succ`,
  `Papers.arxiv_2104_13532.card_boundaries_le_card_atoms_succ`,
  `Papers.arxiv_2104_13532.card_boundaries_threeAtomModel_le_four`.

## Source correspondence

Citing `arXiv:2104.13532v1` (`atomgen.tex`):
- `\eqref{E:At}`, ``, `\eqref{E:3}`, `\eqref{E:4}`:
  `atomIndexSet`, `ordConnected_atomIndexSet`, `atomIndexSet_mono`, `atomIndexSet_inf`.
- `\eqref{E:Mk}`, ``: `upperAtomSet`, `upperAtomSublattice`.
- `\eqref{E:Mkk}`, ``: `intervalAtomSet`, `intervalAtomSet_eq_inter_reflect`,
  `intervalAtomSublattice`.
- `\eqref{E:Jk}`, ``: `prefixAtomJoin`, `prefixAtomIdeal`,
  `prefixAtomIdeal_union_upperAtomSet_eq_univ`.
- `\eqref{E:chain}`, ``: `leftBoundaryAtomElem`, `leftBoundaryAtomChain`,
  `bot_lt_leftBoundaryAtomElem_zero`, `monotone_leftBoundaryAtomElem`,
  `leftBoundaryAtomElem_last_eq_top`, `isMaxChain_leftBoundaryAtomChain`,
  `leftBoundaryAtomChain_eq_leftBoundary`, `leftBoundaryAtomChain_spec`, `rightBoundaryAtomElem`,
  `rightBoundaryAtomChain`, `antitone_rightBoundaryAtomElem`, `isMaxChain_rightBoundaryAtomChain`,
  `rightBoundaryAtomChain_eq_rightBoundary`, `rightBoundaryAtomChain_spec`.
- `` & Section `` (`atomgen.tex:150–151`):
  `card_leftBoundary_le_card_atoms_succ`, `card_rightBoundary_le_card_atoms_succ`,
  `card_boundaries_le_card_atoms_succ`, `card_boundaries_threeAtomModel_le_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_13532

open PaperLib PaperLib.Order

/-! ### 1. Atom Index Intervals and Upper/Interval Atom Sublattices -/

section AtomSublattices

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]

/-- The index set `At(u) = {i : Fin (Nat.card (atoms L)) | atomEnum D i ≤ u}` of atoms below `u`. -/
noncomputable def atomIndexSet (D : PlanarOrderDiagram L) (u : L) :
    Set (Fin (Nat.card (atoms L))) := {i | atomEnum D i ≤ u}

/-- Definitional unfolding of `atomIndexSet`. -/
theorem atomIndexSet_def (D : PlanarOrderDiagram L) (u : L) :
    atomIndexSet D u = {i | atomEnum D i ≤ u} := by rfl

@[simp, grind =]
theorem mem_atomIndexSet_iff (D : PlanarOrderDiagram L) (u : L)
    {i : Fin (Nat.card (atoms L))} : i ∈ atomIndexSet D u ↔ atomEnum D i ≤ u := by rfl

@[simp]
theorem atomIndexSet_bot (D : PlanarOrderDiagram L) : atomIndexSet D ⊥ = ∅ :=
  Set.eq_empty_of_forall_notMem fun i hi ↦
    (isAtom_atomEnum D i).ne_bot (le_bot_iff.mp ((mem_atomIndexSet_iff D ⊥).mp hi))

@[simp]
theorem atomIndexSet_top (D : PlanarOrderDiagram L) : atomIndexSet D ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ (mem_atomIndexSet_iff D ⊤).mpr le_top

/-- **Atom-interval property**: `atomIndexSet D u` is order-connected (an interval) in
`Fin (Nat.card (atoms L))` for every `u : L`. -/
theorem ordConnected_atomIndexSet (D : PlanarOrderDiagram L) (u : L) :
    (atomIndexSet D u).OrdConnected := by
  refine ⟨fun i hi j hj k hk ↦ ?_⟩
  rcases hk.1.eq_or_lt with rfl | hik
  · exact hi
  · rcases hk.2.eq_or_lt with rfl | hkj
    · exact hj
    · rw [mem_atomIndexSet_iff] at hi hj ⊢
      exact (leftRight_inequality D ((leftOf_atomEnum_iff D).mpr hik)
        ((leftOf_atomEnum_iff D).mpr hkj)).le.trans (sup_le hi hj)

/-- Monotonicity of `atomIndexSet D` with respect to `≤` on `L`. -/
theorem atomIndexSet_mono (D : PlanarOrderDiagram L) {x y : L} (hxy : x ≤ y) :
    atomIndexSet D x ⊆ atomIndexSet D y :=
  fun _ hi ↦ (mem_atomIndexSet_iff D y).mpr (((mem_atomIndexSet_iff D x).mp hi).trans hxy)

/-- `atomIndexSet D` preserves binary meets: `At(u ⊓ v) = At(u) ∩ At(v)`. -/
@[simp]
theorem atomIndexSet_inf (D : PlanarOrderDiagram L) (u v : L) :
    atomIndexSet D (u ⊓ v) = atomIndexSet D u ∩ atomIndexSet D v :=
  Set.ext fun _ ↦ by simp only [mem_atomIndexSet_iff, Set.mem_inter_iff, le_inf_iff]

/-- The set `M_k = (⋃_{i ≥ k} ↑a_i) ∪ {⊥}` of `⊥` together with all elements above some atom of
index `≥ k`. -/
noncomputable def upperAtomSet (D : PlanarOrderDiagram L) (k : Fin (Nat.card (atoms L))) : Set L :=
  (⋃ i ≥ k, Set.Ici (atomEnum D i)) ∪ {⊥}

/-- Definitional unfolding of `upperAtomSet`. -/
theorem upperAtomSet_def (D : PlanarOrderDiagram L) (k : Fin (Nat.card (atoms L))) :
    upperAtomSet D k = (⋃ i ≥ k, Set.Ici (atomEnum D i)) ∪ {⊥} := by rfl

@[simp, grind =]
theorem mem_upperAtomSet_iff (D : PlanarOrderDiagram L) (k : Fin (Nat.card (atoms L))) {x : L} :
    x ∈ upperAtomSet D k ↔ (∃ i ≥ k, atomEnum D i ≤ x) ∨ x = ⊥ := by
  simp [upperAtomSet_def, or_comm]

/-- `upperAtomSet D k` is a sublattice of `L`. -/
noncomputable def upperAtomSublattice (D : PlanarOrderDiagram L)
    (k : Fin (Nat.card (atoms L))) : Sublattice L where
  carrier := upperAtomSet D k
  supClosed' x hx y hy := by
    rw [mem_upperAtomSet_iff] at hx hy ⊢
    rcases hx with ⟨i, hik, hix⟩ | rfl
    · exact Or.inl ⟨i, hik, hix.trans le_sup_left⟩
    · simpa using hy
  infClosed' x hx y hy := by
    rw [mem_upperAtomSet_iff] at hx hy ⊢
    by_contra hnot; push Not at hnot; obtain ⟨hno_i, hne_bot⟩ := hnot
    rcases hx with ⟨jx, hjx, hxj⟩ | rfl
    · rcases hy with ⟨jy, hjy, hyj⟩ | rfl
      · obtain ⟨a, ha, haxy⟩ := (eq_bot_or_exists_atom_le (x ⊓ y)).resolve_left hne_bot
        obtain ⟨i, rfl⟩ := exists_atomEnum_eq D ha
        have hik : i < k := lt_of_not_ge fun hge ↦ hno_i i hge haxy
        have hi_xy : i ∈ atomIndexSet D (x ⊓ y) := (mem_atomIndexSet_iff D _).mpr haxy
        have hkx : k ∈ atomIndexSet D x :=
          (ordConnected_atomIndexSet D x).out (atomIndexSet_mono D inf_le_left hi_xy)
            ((mem_atomIndexSet_iff D x).mpr hxj) ⟨hik.le, hjx⟩
        have hky : k ∈ atomIndexSet D y :=
          (ordConnected_atomIndexSet D y).out (atomIndexSet_mono D inf_le_right hi_xy)
            ((mem_atomIndexSet_iff D y).mpr hyj) ⟨hik.le, hjy⟩
        have hk_xy : k ∈ atomIndexSet D (x ⊓ y) := by rw [atomIndexSet_inf]; exact ⟨hkx, hky⟩
        exact hno_i k le_rfl ((mem_atomIndexSet_iff D _).mp hk_xy)
      · exact hne_bot (inf_bot_eq x)
    · exact hne_bot (bot_inf_eq y)

@[simp]
theorem coe_upperAtomSublattice (D : PlanarOrderDiagram L) (k : Fin (Nat.card (atoms L))) :
    (upperAtomSublattice D k : Set L) = upperAtomSet D k := by rfl

@[simp]
theorem mem_upperAtomSublattice_iff (D : PlanarOrderDiagram L) (k : Fin (Nat.card (atoms L)))
    {x : L} : x ∈ upperAtomSublattice D k ↔ x ∈ upperAtomSet D k := by rfl

/-- The interval atom set `M_{k, k'} = (⋃_{k ≤ i ≤ k'} ↑a_i) ∪ {⊥}`. -/
noncomputable def intervalAtomSet (D : PlanarOrderDiagram L)
    (k k' : Fin (Nat.card (atoms L))) : Set L :=
  (⋃ i ∈ Set.Icc k k', Set.Ici (atomEnum D i)) ∪ {⊥}

/-- Definitional unfolding of `intervalAtomSet`. -/
theorem intervalAtomSet_def (D : PlanarOrderDiagram L) (k k' : Fin (Nat.card (atoms L))) :
    intervalAtomSet D k k' = (⋃ i ∈ Set.Icc k k', Set.Ici (atomEnum D i)) ∪ {⊥} := by rfl

@[simp, grind =]
theorem mem_intervalAtomSet_iff (D : PlanarOrderDiagram L) (k k' : Fin (Nat.card (atoms L)))
    {x : L} :
    x ∈ intervalAtomSet D k k' ↔ (∃ i, (k ≤ i ∧ i ≤ k') ∧ atomEnum D i ≤ x) ∨ x = ⊥ := by
  simp only [intervalAtomSet_def, Set.mem_union, Set.mem_iUnion, Set.mem_Ici,
    Set.mem_singleton_iff]
  exact ⟨Or.imp_left fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, hx⟩, Or.imp_left fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, hx⟩⟩

/-- For `k ≤ k'`, `intervalAtomSet D k k'` equals
`upperAtomSet D k ∩ upperAtomSet D.reflect k'.rev`. -/
theorem intervalAtomSet_eq_inter_reflect (D : PlanarOrderDiagram L)
    {k k' : Fin (Nat.card (atoms L))} (hkk' : k ≤ k') :
    intervalAtomSet D k k' = upperAtomSet D k ∩ upperAtomSet D.reflect k'.rev := by
  ext x
  simp only [mem_intervalAtomSet_iff, Set.mem_inter_iff, mem_upperAtomSet_iff, atomEnum_reflect]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, ⟨hki, hik'⟩, hix⟩ | rfl)
    · exact ⟨Or.inl ⟨i, hki, hix⟩, Or.inl ⟨i.rev, Fin.rev_le_rev.mpr hik', by
        rw [Fin.rev_rev]; exact hix⟩⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
  · rintro ⟨hx₁, hx₂⟩
    rcases eq_or_ne x ⊥ with rfl | hne
    · exact Or.inr rfl
    · obtain ⟨i, hki, hix⟩ := hx₁.resolve_right hne
      obtain ⟨j', hkj', hj'x⟩ := hx₂.resolve_right hne
      have hj_le : j'.rev ≤ k' := Fin.rev_rev k' ▸ Fin.rev_le_rev.mpr hkj'
      rcases le_or_gt i k' with hik' | hk'i
      · exact Or.inl ⟨i, ⟨hki, hik'⟩, hix⟩
      · have hk'_mem : k' ∈ atomIndexSet D x :=
          (ordConnected_atomIndexSet D x).out ((mem_atomIndexSet_iff D x).mpr hj'x)
            ((mem_atomIndexSet_iff D x).mpr hix) ⟨hj_le, hk'i.le⟩
        exact Or.inl ⟨k', ⟨hkk', le_rfl⟩, (mem_atomIndexSet_iff D x).mp hk'_mem⟩

/-- For `k ≤ k'` (in particular `k < k'`), `intervalAtomSet D k k'` is a sublattice of `L`. -/
noncomputable def intervalAtomSublattice (D : PlanarOrderDiagram L)
    {k k' : Fin (Nat.card (atoms L))} (hkk' : k ≤ k') : Sublattice L :=
  (upperAtomSublattice D k ⊓ upperAtomSublattice D.reflect k'.rev).copy
    (intervalAtomSet D k k') (intervalAtomSet_eq_inter_reflect D hkk')

@[simp]
theorem coe_intervalAtomSublattice (D : PlanarOrderDiagram L) {k k' : Fin (Nat.card (atoms L))}
    (hkk' : k ≤ k') : (intervalAtomSublattice D hkk' : Set L) = intervalAtomSet D k k' := by rfl

end AtomSublattices

/-! ### 2. Prefix Atom Ideals and Decomposition -/

section PrefixIdeals

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]

/-- Prefix join `a_0 ⊔ ⋯ ⊔ a_{k-1}` of the first `k` atoms from left to right (`⊥` when `k = 0`). -/
noncomputable def prefixAtomJoin (D : PlanarOrderDiagram L) (k : ℕ) : L :=
  (Finset.univ.filter fun i : Fin (Nat.card (atoms L)) ↦ i.1 < k).sup (atomEnum D)

/-- Definitional unfolding of `prefixAtomJoin`. -/
theorem prefixAtomJoin_def (D : PlanarOrderDiagram L) (k : ℕ) :
    prefixAtomJoin D k =
      (Finset.univ.filter fun i : Fin (Nat.card (atoms L)) ↦ i.1 < k).sup (atomEnum D) := by rfl

@[simp]
theorem prefixAtomJoin_zero (D : PlanarOrderDiagram L) : prefixAtomJoin D 0 = ⊥ := by
  rw [prefixAtomJoin_def]
  exact le_bot_iff.mp
    (Finset.sup_le fun i hi ↦ absurd (Finset.mem_filter.mp hi).2 (Nat.not_lt_zero _))

theorem prefixAtomJoin_mono (D : PlanarOrderDiagram L) : Monotone (prefixAtomJoin D) := by
  intro a b hab; rw [prefixAtomJoin_def, prefixAtomJoin_def]
  refine Finset.sup_mono fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

theorem atomEnum_le_prefixAtomJoin (D : PlanarOrderDiagram L) {i : Fin (Nat.card (atoms L))}
    {k : ℕ} (hik : i.1 < k) : atomEnum D i ≤ prefixAtomJoin D k := by
  rw [prefixAtomJoin_def]
  exact Finset.le_sup (f := atomEnum D) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)

theorem prefixAtomJoin_card_eq_top (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) :
    prefixAtomJoin D (Nat.card (atoms L)) = ⊤ := by
  classical
  have heq : prefixAtomJoin D (Nat.card (atoms L)) =
      (Finset.univ.image (atomEnum D)).sup id := by
    rw [prefixAtomJoin_def, Finset.sup_image]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  rw [heq]
  refine sup_eq_top_of_atoms_subset hgen fun a ha ↦ ?_
  obtain ⟨i, rfl⟩ := exists_atomEnum_eq D (mem_atoms_iff.mp ha)
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Principal ideal `J_k = ↓(a_0 ⊔ ⋯ ⊔ a_{k-1})` generated by atoms strictly left of index `k`. -/
noncomputable def prefixAtomIdeal (D : PlanarOrderDiagram L)
    (k : Fin (Nat.card (atoms L))) : Set L := Set.Iic (prefixAtomJoin D k.1)

/-- Definitional unfolding of `prefixAtomIdeal`. -/
theorem prefixAtomIdeal_def (D : PlanarOrderDiagram L) (k : Fin (Nat.card (atoms L))) :
    prefixAtomIdeal D k = Set.Iic (prefixAtomJoin D k.1) := by rfl

@[simp, grind =]
theorem mem_prefixAtomIdeal_iff (D : PlanarOrderDiagram L) (k : Fin (Nat.card (atoms L)))
    {x : L} : x ∈ prefixAtomIdeal D k ↔ x ≤ prefixAtomJoin D k.1 := by rfl

/-- **Decomposition lemma (`L = J_k ∪ M_k`)**: in an atom-generated planar lattice, every element
belongs either to `prefixAtomIdeal D k` or to `upperAtomSet D k`. -/
theorem prefixAtomIdeal_union_upperAtomSet_eq_univ (D : PlanarOrderDiagram L)
    (hgen : IsAtomGenerated L) (k : Fin (Nat.card (atoms L))) :
    prefixAtomIdeal D k ∪ upperAtomSet D k = Set.univ := by
  let U : Set L := {x : L | ∃ i ≥ k, atomEnum D i ≤ x}
  have hSU : prefixAtomIdeal D k ∪ upperAtomSet D k = prefixAtomIdeal D k ∪ U := by
    ext x; simp only [Set.mem_union, mem_prefixAtomIdeal_iff, mem_upperAtomSet_iff, U,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.elim Or.inr (fun hx ↦ Or.inl (hx ▸ bot_le)),
      fun h ↦ h.elim Or.inl fun h' ↦ Or.inr (Or.inl h')⟩
  rw [hSU]
  let M : Sublattice L :=
    { carrier := prefixAtomIdeal D k ∪ U
      supClosed' := by
        rintro x (hx | ⟨i, hik, hix⟩) y (hy | ⟨j, hjk, hjy⟩)
        exacts [Or.inl (sup_le hx hy), Or.inr ⟨j, hjk, hjy.trans le_sup_right⟩,
          Or.inr ⟨i, hik, hix.trans le_sup_left⟩, Or.inr ⟨i, hik, hix.trans le_sup_left⟩]
      infClosed' := by
        rintro x (hx | hx) y (hy | hy)
        · exact Or.inl (inf_le_of_left_le hx)
        · exact Or.inl (inf_le_of_left_le hx)
        · exact Or.inl (inf_le_of_right_le hy)
        · have hxy : x ⊓ y ∈ upperAtomSublattice D k :=
            (upperAtomSublattice D k).inf_mem
              ((mem_upperAtomSet_iff D k).mpr (Or.inl hx))
              ((mem_upperAtomSet_iff D k).mpr (Or.inl hy))
          exact ((mem_upperAtomSet_iff D k).mp hxy).elim Or.inr fun hbot ↦ Or.inl (hbot ▸ bot_le) }
  have hM : M = ⊤ := (Order.sublatticeClosure_eq_top_iff.mp (isAtomGenerated_iff L |>.mp hgen)) M
    fun a ha ↦ by
      obtain ⟨i, rfl⟩ := exists_atomEnum_eq D (mem_atoms_iff.mp ha)
      exact (lt_or_ge i k).elim (fun hik ↦ Or.inl (atomEnum_le_prefixAtomJoin D hik))
        fun hki ↦ Or.inr ⟨i, hki, le_rfl⟩
  exact Set.eq_univ_of_forall fun x ↦ (hM ▸ Sublattice.mem_top x : x ∈ M)

end PrefixIdeals

/-! ### 3. Left and Right Boundary Atom Chains and Cardinality Bounds -/

section BoundaryChains

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]

/-- The `i`-th positive element `c_{l, i} = a_0 ⊔ a_i` (`c_{l, 0} = a_0`) of the left boundary. -/
noncomputable def leftBoundaryAtomElem (D : PlanarOrderDiagram L)
    (i : Fin (Nat.card (atoms L))) : L :=
  atomEnum D ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ⊔ atomEnum D i

/-- Definitional unfolding of `leftBoundaryAtomElem`. -/
theorem leftBoundaryAtomElem_def (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) :
    leftBoundaryAtomElem D i = atomEnum D ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ⊔ atomEnum D i := by rfl

@[simp]
theorem leftBoundaryAtomElem_zero (D : PlanarOrderDiagram L) (h0 : 0 < Nat.card (atoms L)) :
    leftBoundaryAtomElem D ⟨0, h0⟩ = atomEnum D ⟨0, h0⟩ := by
  rw [leftBoundaryAtomElem_def, sup_idem]

/-- By the left-right inequality, `a_0 ⊔ a_i` equals the full prefix join `a_0 ⊔ ⋯ ⊔ a_i`. -/
theorem leftBoundaryAtomElem_eq_prefixAtomJoin_succ (D : PlanarOrderDiagram L)
    (i : Fin (Nat.card (atoms L))) :
    leftBoundaryAtomElem D i = prefixAtomJoin D (i.1 + 1) := by
  rw [leftBoundaryAtomElem_def]
  let i0 : Fin (Nat.card (atoms L)) := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  refine le_antisymm (sup_le (atomEnum_le_prefixAtomJoin D (Nat.succ_pos i.1))
    (atomEnum_le_prefixAtomJoin D (Nat.lt_succ_self i.1))) ?_
  rw [prefixAtomJoin_def]; refine Finset.sup_le fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · exact (show j = i0 from Fin.ext hj0) ▸ le_sup_left
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjeq | hj_lt
    · exact (show j = i from Fin.ext hjeq) ▸ le_sup_right
    · exact (leftRight_inequality D ((leftOf_atomEnum_iff D).mpr (Fin.mk_lt_mk.mpr hj_pos))
        ((leftOf_atomEnum_iff D).mpr (Fin.mk_lt_mk.mpr hj_lt))).le

/-- Strict positivity `⊥ < c_{l, 0}` at the first atom index. -/
theorem bot_lt_leftBoundaryAtomElem_zero (D : PlanarOrderDiagram L)
    (h0 : 0 < Nat.card (atoms L)) : ⊥ < leftBoundaryAtomElem D ⟨0, h0⟩ := by
  rw [leftBoundaryAtomElem_zero]; exact (isAtom_atomEnum D ⟨0, h0⟩).bot_lt

/-- Monotonicity `c_{l, i} ≤ c_{l, j}` for `i ≤ j`. -/
theorem monotone_leftBoundaryAtomElem (D : PlanarOrderDiagram L) :
    Monotone (leftBoundaryAtomElem D) := fun _ _ hij ↦ by
  rw [leftBoundaryAtomElem_eq_prefixAtomJoin_succ, leftBoundaryAtomElem_eq_prefixAtomJoin_succ]
  exact prefixAtomJoin_mono D (Nat.add_le_add_right hij 1)

/-- In an atom-generated planar lattice, `c_{l, n-1} = a_0 ⊔ a_{n-1} = ⊤`. -/
theorem leftBoundaryAtomElem_last_eq_top (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) :
    leftBoundaryAtomElem D ⟨Nat.card (atoms L) - 1,
      have h2 := two_le_card_atoms_of_isAtomGenerated hgen; by omega⟩ = ⊤ := by
  have h2 := two_le_card_atoms_of_isAtomGenerated hgen
  rw [leftBoundaryAtomElem_eq_prefixAtomJoin_succ,
    show Nat.card (atoms L) - 1 + 1 = Nat.card (atoms L) by omega]
  exact prefixAtomJoin_card_eq_top D hgen

/-- The explicit chain `C = {⊥} ∪ {c_{l, 0}, …, c_{l, n-1}}` of left-boundary elements. -/
noncomputable def leftBoundaryAtomChain (D : PlanarOrderDiagram L) : Set L :=
  insert ⊥ (Set.range (leftBoundaryAtomElem D))

/-- Definitional unfolding of `leftBoundaryAtomChain`. -/
theorem leftBoundaryAtomChain_def (D : PlanarOrderDiagram L) :
    leftBoundaryAtomChain D = insert ⊥ (Set.range (leftBoundaryAtomElem D)) := by rfl

@[simp, grind =]
theorem mem_leftBoundaryAtomChain_iff (D : PlanarOrderDiagram L) {x : L} :
    x ∈ leftBoundaryAtomChain D ↔ x = ⊥ ∨ ∃ i, leftBoundaryAtomElem D i = x := by
  rw [leftBoundaryAtomChain_def, Set.mem_insert_iff]; rfl

/-- `leftBoundaryAtomChain D` is a chain in `L`. -/
theorem isChain_leftBoundaryAtomChain (D : PlanarOrderDiagram L) :
    IsChain (· ≤ ·) (leftBoundaryAtomChain D) := by
  rintro x hx y hy _; rw [mem_leftBoundaryAtomChain_iff] at hx hy
  rcases hx with rfl | ⟨i, rfl⟩
  · exact Or.inl bot_le
  · rcases hy with rfl | ⟨j, rfl⟩
    · exact Or.inr bot_le
    · exact (le_total i j).imp (fun h ↦ monotone_leftBoundaryAtomElem D h)
        (fun h ↦ monotone_leftBoundaryAtomElem D h)

/-- **Maximality of the left boundary atom chain**: in an atom-generated planar lattice,
`leftBoundaryAtomChain D` is a maximal chain of `L`. -/
theorem isMaxChain_leftBoundaryAtomChain (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) :
    IsMaxChain (· ≤ ·) (leftBoundaryAtomChain D) := by
  classical
  refine ⟨isChain_leftBoundaryAtomChain D, fun T hT hsub ↦ hsub.antisymm fun x hxT ↦ ?_⟩
  by_contra hxC
  have h2 := two_le_card_atoms_of_isAtomGenerated hgen
  let last : Fin (Nat.card (atoms L)) := ⟨Nat.card (atoms L) - 1, by omega⟩
  have hlast_top : leftBoundaryAtomElem D last = ⊤ := leftBoundaryAtomElem_last_eq_top D hgen
  have hx_ne_top : x ≠ ⊤ := fun h ↦ hxC (h ▸ hlast_top ▸
    (mem_leftBoundaryAtomChain_iff D).mpr (Or.inr ⟨last, rfl⟩))
  have hx_ne_bot : x ≠ ⊥ := fun h ↦ hxC (h ▸ (mem_leftBoundaryAtomChain_iff D).mpr (Or.inl rfl))
  let K : Finset (Fin (Nat.card (atoms L))) :=
    Finset.univ.filter fun k ↦ x < leftBoundaryAtomElem D k
  have hlast_mem : last ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ last,
    hlast_top ▸ lt_of_le_of_ne le_top hx_ne_top⟩
  let k : Fin (Nat.card (atoms L)) := K.min' ⟨last, hlast_mem⟩
  have hk_lt : x < leftBoundaryAtomElem D k :=
    (Finset.mem_filter.mp (Finset.min'_mem K ⟨last, hlast_mem⟩)).2
  have hk_gt : prefixAtomJoin D k.1 < x := by
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · rw [hk0, prefixAtomJoin_zero]; exact lt_of_le_of_ne bot_le hx_ne_bot.symm
    · let kp : Fin (Nat.card (atoms L)) := ⟨k.1 - 1, by omega⟩
      have hnot_lt : ¬ x < leftBoundaryAtomElem D kp := fun hlt ↦ by
        have hle : k ≤ kp := Finset.min'_le K kp (Finset.mem_filter.mpr
          ⟨Finset.mem_univ kp, hlt⟩)
        have hle_val : k.1 ≤ kp.1 := Fin.le_def.mp hle
        dsimp [kp] at hle_val; omega
      have hkp_memT : leftBoundaryAtomElem D kp ∈ T :=
        hsub ((mem_leftBoundaryAtomChain_iff D).mpr (Or.inr ⟨kp, rfl⟩))
      have hkp_le : leftBoundaryAtomElem D kp ≤ x :=
        (hT.total hxT hkp_memT).resolve_left fun hle ↦
          hnot_lt (lt_of_le_of_ne hle fun heq ↦ hxC (heq ▸
            (mem_leftBoundaryAtomChain_iff D).mpr (Or.inr ⟨kp, rfl⟩)))
      have heq_join : leftBoundaryAtomElem D kp = prefixAtomJoin D k.1 := by
        rw [leftBoundaryAtomElem_eq_prefixAtomJoin_succ]; congr 1; dsimp [kp]; omega
      exact lt_of_le_of_ne (heq_join ▸ hkp_le) fun heq ↦
        hxC (heq ▸ heq_join ▸ (mem_leftBoundaryAtomChain_iff D).mpr (Or.inr ⟨kp, rfl⟩))
  have huniv : x ∈ prefixAtomIdeal D k ∪ upperAtomSet D k := by
    rw [prefixAtomIdeal_union_upperAtomSet_eq_univ D hgen k]; trivial
  have hx_upper : x ∈ upperAtomSet D k :=
    huniv.resolve_left fun hle ↦ hk_gt.not_ge ((mem_prefixAtomIdeal_iff D k).mp hle)
  obtain ⟨j, hkj, hjx⟩ := ((mem_upperAtomSet_iff D k).mp hx_upper).resolve_right hx_ne_bot
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
  · have hk_zero : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_zero, leftBoundaryAtomElem_zero] at hk_lt
    exact hx_ne_bot ((isAtom_atomEnum D ⟨0, by omega⟩).lt_iff.mp hk_lt)
  · let i0 : Fin (Nat.card (atoms L)) := ⟨0, by omega⟩
    have h0_le : atomEnum D i0 ≤ x :=
      (atomEnum_le_prefixAtomJoin D (i := i0) hk_pos).trans hk_gt.le
    have hall : leftBoundaryAtomElem D k ≤ x := by
      rw [leftBoundaryAtomElem_eq_prefixAtomJoin_succ, prefixAtomJoin_def]
      refine Finset.sup_le fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hmj : m ≤ j := Fin.le_def.mpr (by have := Fin.le_def.mp hkj; omega)
      exact (mem_atomIndexSet_iff D x).mp <| (ordConnected_atomIndexSet D x).out
        ((mem_atomIndexSet_iff D x).mpr h0_le) ((mem_atomIndexSet_iff D x).mpr hjx)
        ⟨Fin.mk_le_mk.mpr (Nat.zero_le m.1), hmj⟩
    exact hk_lt.not_ge hall

/-- **Left boundary chain theorem**: in an atom-generated planar lattice, `leftBoundaryAtomChain D`
equals `Order.leftBoundary D`. -/
theorem leftBoundaryAtomChain_eq_leftBoundary (D : PlanarOrderDiagram L)
    (hgen : IsAtomGenerated L) : leftBoundaryAtomChain D = Order.leftBoundary D := by
  have hMax := isMaxChain_leftBoundaryAtomChain D hgen
  refine Order.eq_leftBoundary_of_subset_rightOfChain D hMax (isAtomGenerated_iff L |>.mp hgen)
    fun a ha ↦ ?_
  obtain ⟨m, rfl⟩ := exists_atomEnum_eq D (mem_atoms_iff.mp ha)
  let i0 : Fin (Nat.card (atoms L)) := ⟨0, Nat.zero_lt_of_lt m.isLt⟩
  have ha0_mem : atomEnum D i0 ∈ leftBoundaryAtomChain D :=
    (mem_leftBoundaryAtomChain_iff D).mpr
      (Or.inr ⟨i0, leftBoundaryAtomElem_zero D (Nat.zero_lt_of_lt m.isLt)⟩)
  rcases eq_or_lt_of_le (Fin.mk_le_mk.mpr (Nat.zero_le m.1) : i0 ≤ m) with h0m | h0m
  · exact (show i0 = m from h0m) ▸ RightOfChain.of_mem ha0_mem
  · exact (((leftOf_atomEnum_iff D).mpr h0m).rightOfChainStrict hMax ha0_mem).rightOfChain

/-- Combined specification of the left-boundary atom chain: `⊥ < c_{l, 0}`, `c_{l, ·}` is monotone,
`c_{l, n - 1} = ⊤`, and `leftBoundaryAtomChain D` is a maximal chain equal to
`Order.leftBoundary D`. -/
theorem leftBoundaryAtomChain_spec (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) :
    ⊥ < leftBoundaryAtomElem D ⟨0,
      have h2 := two_le_card_atoms_of_isAtomGenerated hgen; by omega⟩ ∧
      Monotone (leftBoundaryAtomElem D) ∧
      leftBoundaryAtomElem D ⟨Nat.card (atoms L) - 1,
        have h2 := two_le_card_atoms_of_isAtomGenerated hgen; by omega⟩ = ⊤ ∧
      IsMaxChain (· ≤ ·) (leftBoundaryAtomChain D) ∧
      leftBoundaryAtomChain D = Order.leftBoundary D :=
  ⟨bot_lt_leftBoundaryAtomElem_zero D
      (have h2 := two_le_card_atoms_of_isAtomGenerated hgen; by omega),
    monotone_leftBoundaryAtomElem D,
    leftBoundaryAtomElem_last_eq_top D hgen,
    isMaxChain_leftBoundaryAtomChain D hgen,
    leftBoundaryAtomChain_eq_leftBoundary D hgen⟩

/-- The `i`-th positive element `c_{r, i} = a_i ⊔ a_{n - 1}` (`c_{r, n - 1} = a_{n - 1}`) of the
right boundary. -/
noncomputable def rightBoundaryAtomElem (D : PlanarOrderDiagram L)
    (i : Fin (Nat.card (atoms L))) : L :=
  atomEnum D i ⊔
    atomEnum D ⟨Nat.card (atoms L) - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩

/-- Definitional unfolding of `rightBoundaryAtomElem`. -/
theorem rightBoundaryAtomElem_def (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) :
    rightBoundaryAtomElem D i =
      atomEnum D i ⊔ atomEnum D
        ⟨Nat.card (atoms L) - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ := by rfl

@[simp]
theorem leftBoundaryAtomElem_reflect (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) :
    leftBoundaryAtomElem D.reflect i = rightBoundaryAtomElem D i.rev := by
  rw [leftBoundaryAtomElem_def, rightBoundaryAtomElem_def, atomEnum_reflect, atomEnum_reflect,
    sup_comm]
  congr 2

@[simp]
theorem rightBoundaryAtomElem_reflect (D : PlanarOrderDiagram L) (i : Fin (Nat.card (atoms L))) :
    rightBoundaryAtomElem D.reflect i = leftBoundaryAtomElem D i.rev := by
  have h := leftBoundaryAtomElem_reflect D.reflect i.rev
  rw [D.reflect_reflect, Fin.rev_rev] at h
  exact h.symm

theorem rightBoundaryAtomElem_eq_reflect_rev (D : PlanarOrderDiagram L)
    (i : Fin (Nat.card (atoms L))) :
    rightBoundaryAtomElem D i = leftBoundaryAtomElem D.reflect i.rev := by
  rw [leftBoundaryAtomElem_reflect, Fin.rev_rev]

/-- At the rightmost atom index `n - 1`, `c_{r, n - 1} = a_{n - 1}`. -/
theorem rightBoundaryAtomElem_last (D : PlanarOrderDiagram L) (h0 : 0 < Nat.card (atoms L)) :
    rightBoundaryAtomElem D ⟨Nat.card (atoms L) - 1, Nat.sub_lt h0 Nat.one_pos⟩ =
      atomEnum D ⟨Nat.card (atoms L) - 1, Nat.sub_lt h0 Nat.one_pos⟩ := by
  rw [rightBoundaryAtomElem_def, sup_idem]

/-- Strict positivity `⊥ < c_{r, n - 1}` at the rightmost atom index. -/
theorem bot_lt_rightBoundaryAtomElem_last (D : PlanarOrderDiagram L)
    (h0 : 0 < Nat.card (atoms L)) :
    ⊥ < rightBoundaryAtomElem D ⟨Nat.card (atoms L) - 1, Nat.sub_lt h0 Nat.one_pos⟩ := by
  rw [rightBoundaryAtomElem_last D h0]; exact (isAtom_atomEnum D _).bot_lt

/-- Antitonicity `c_{r, j} ≤ c_{r, i}` for `i ≤ j` (so `c_{r, n - 1} ≤ ⋯ ≤ c_{r, 0}`). -/
theorem antitone_rightBoundaryAtomElem (D : PlanarOrderDiagram L) :
    Antitone (rightBoundaryAtomElem D) := fun i j hij ↦ by
  rw [rightBoundaryAtomElem_eq_reflect_rev, rightBoundaryAtomElem_eq_reflect_rev]
  exact monotone_leftBoundaryAtomElem D.reflect (Fin.rev_le_rev.mpr hij)

/-- In an atom-generated planar lattice, `c_{r, 0} = a_0 ⊔ a_{n - 1} = ⊤`. -/
theorem rightBoundaryAtomElem_zero_eq_top (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) :
    rightBoundaryAtomElem D ⟨0,
      have h2 := two_le_card_atoms_of_isAtomGenerated hgen; by omega⟩ = ⊤ := by
  have h2 := two_le_card_atoms_of_isAtomGenerated hgen
  rw [rightBoundaryAtomElem_eq_reflect_rev]
  convert leftBoundaryAtomElem_last_eq_top D.reflect hgen using 2
  ext; simp [Fin.rev]

/-- The explicit chain `C_r = {⊥} ∪ {c_{r, 0}, …, c_{r, n - 1}}` of right-boundary elements. -/
noncomputable def rightBoundaryAtomChain (D : PlanarOrderDiagram L) : Set L :=
  insert ⊥ (Set.range (rightBoundaryAtomElem D))

/-- Definitional unfolding of `rightBoundaryAtomChain`. -/
theorem rightBoundaryAtomChain_def (D : PlanarOrderDiagram L) :
    rightBoundaryAtomChain D = insert ⊥ (Set.range (rightBoundaryAtomElem D)) := by rfl

@[simp, grind =]
theorem mem_rightBoundaryAtomChain_iff (D : PlanarOrderDiagram L) {x : L} :
    x ∈ rightBoundaryAtomChain D ↔ x = ⊥ ∨ ∃ i, rightBoundaryAtomElem D i = x := by
  rw [rightBoundaryAtomChain_def, Set.mem_insert_iff]; rfl

@[simp]
theorem leftBoundaryAtomChain_reflect (D : PlanarOrderDiagram L) :
    leftBoundaryAtomChain D.reflect = rightBoundaryAtomChain D := by
  ext x
  simp only [mem_leftBoundaryAtomChain_iff, mem_rightBoundaryAtomChain_iff,
    leftBoundaryAtomElem_reflect]
  exact or_congr_right ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by rwa [Fin.rev_rev]⟩⟩

@[simp]
theorem rightBoundaryAtomChain_reflect (D : PlanarOrderDiagram L) :
    rightBoundaryAtomChain D.reflect = leftBoundaryAtomChain D := by
  rw [← leftBoundaryAtomChain_reflect, D.reflect_reflect]

/-- `rightBoundaryAtomChain D` is a chain in `L`. -/
theorem isChain_rightBoundaryAtomChain (D : PlanarOrderDiagram L) :
    IsChain (· ≤ ·) (rightBoundaryAtomChain D) := by
  rw [← leftBoundaryAtomChain_reflect]; exact isChain_leftBoundaryAtomChain D.reflect

/-- **Maximality of the right boundary atom chain**: in an atom-generated planar lattice,
`rightBoundaryAtomChain D` is a maximal chain of `L`. -/
theorem isMaxChain_rightBoundaryAtomChain (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) :
    IsMaxChain (· ≤ ·) (rightBoundaryAtomChain D) := by
  rw [← leftBoundaryAtomChain_reflect]; exact isMaxChain_leftBoundaryAtomChain D.reflect hgen

/-- **Right boundary chain theorem**: in an atom-generated planar lattice,
`rightBoundaryAtomChain D` equals `Order.rightBoundary D`. -/
theorem rightBoundaryAtomChain_eq_rightBoundary (D : PlanarOrderDiagram L)
    (hgen : IsAtomGenerated L) : rightBoundaryAtomChain D = Order.rightBoundary D := by
  rw [← leftBoundaryAtomChain_reflect, leftBoundaryAtomChain_eq_leftBoundary D.reflect hgen,
    Order.leftBoundary_reflect]

/-- Combined specification of the right-boundary atom chain: `⊥ < c_{r, n - 1}`, `c_{r, ·}` is
antitone, `c_{r, 0} = ⊤`, and `rightBoundaryAtomChain D` is a maximal chain equal to
`Order.rightBoundary D`. -/
theorem rightBoundaryAtomChain_spec (D : PlanarOrderDiagram L) (hgen : IsAtomGenerated L) :
    ⊥ < rightBoundaryAtomElem D ⟨Nat.card (atoms L) - 1,
      have h2 := two_le_card_atoms_of_isAtomGenerated hgen; by omega⟩ ∧
      Antitone (rightBoundaryAtomElem D) ∧
      rightBoundaryAtomElem D ⟨0,
        have h2 := two_le_card_atoms_of_isAtomGenerated hgen; by omega⟩ = ⊤ ∧
      IsMaxChain (· ≤ ·) (rightBoundaryAtomChain D) ∧
      rightBoundaryAtomChain D = Order.rightBoundary D :=
  ⟨bot_lt_rightBoundaryAtomElem_last D
      (have h2 := two_le_card_atoms_of_isAtomGenerated hgen; by omega),
    antitone_rightBoundaryAtomElem D,
    rightBoundaryAtomElem_zero_eq_top D hgen,
    isMaxChain_rightBoundaryAtomChain D hgen,
    rightBoundaryAtomChain_eq_rightBoundary D hgen⟩

/-- **Left-boundary cardinality bound**: in any atom-generated planar lattice `L` with `n` atoms,
`Order.leftBoundary D` has at most `n + 1` elements. -/
theorem card_leftBoundary_le_card_atoms_succ (D : PlanarOrderDiagram L)
    (hgen : IsAtomGenerated L) : Nat.card (Order.leftBoundary D) ≤ Nat.card (atoms L) + 1 := by
  classical
  rw [← leftBoundaryAtomChain_eq_leftBoundary D hgen, leftBoundaryAtomChain_def]
  let _ : Fintype L := Fintype.ofFinite L
  let s : Finset L := insert ⊥ (Finset.univ.image (leftBoundaryAtomElem D))
  have hs : (s : Set L) = insert ⊥ (Set.range (leftBoundaryAtomElem D)) := by
    ext z
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and, Set.mem_insert_iff]
    rfl
  calc Nat.card (insert ⊥ (Set.range (leftBoundaryAtomElem D)) : Set L)
      = s.card := by rw [← hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    _ ≤ (Finset.univ.image (leftBoundaryAtomElem D)).card + 1 := Finset.card_insert_le ⊥ _
    _ ≤ (Finset.univ : Finset (Fin (Nat.card (atoms L)))).card + 1 :=
      Nat.add_le_add_right Finset.card_image_le 1
    _ = Nat.card (atoms L) + 1 := by rw [Finset.card_univ, Fintype.card_fin]

/-- **Right-boundary cardinality bound**: in any atom-generated planar lattice `L` with `n` atoms,
`Order.rightBoundary D` has at most `n + 1` elements. -/
theorem card_rightBoundary_le_card_atoms_succ (D : PlanarOrderDiagram L)
    (hgen : IsAtomGenerated L) : Nat.card (Order.rightBoundary D) ≤ Nat.card (atoms L) + 1 := by
  rw [← Order.leftBoundary_reflect D]
  exact card_leftBoundary_le_card_atoms_succ D.reflect hgen

/-- **Combined boundary cardinality theorem**: in any atom-generated planar lattice `L` with `n`
atoms, both `Order.leftBoundary D` and `Order.rightBoundary D` have at most `n + 1` elements. -/
theorem card_boundaries_le_card_atoms_succ (D : PlanarOrderDiagram L)
    (hgen : IsAtomGenerated L) :
    Nat.card (Order.leftBoundary D) ≤ Nat.card (atoms L) + 1 ∧
      Nat.card (Order.rightBoundary D) ≤ Nat.card (atoms L) + 1 :=
  ⟨card_leftBoundary_le_card_atoms_succ D hgen, card_rightBoundary_le_card_atoms_succ D hgen⟩

/-- Concrete verification of the boundary cardinality bound across all four isomorphism classes
`ThreeAtomModel k` (`k : Fin 4`) of 3-atom AGP planar lattices: both boundaries have at most `4`
elements. -/
theorem card_boundaries_threeAtomModel_le_four (k : Fin 4)
    (D : PlanarOrderDiagram (ThreeAtomModel k)) :
    Nat.card (Order.leftBoundary D) ≤ 4 ∧ Nat.card (Order.rightBoundary D) ≤ 4 := by
  have h := card_boundaries_le_card_atoms_succ D (isAtomGenerated_threeAtomModel k)
  rwa [card_atoms_threeAtomModel k] at h

end BoundaryChains

end Papers.arxiv_2104_13532
end
