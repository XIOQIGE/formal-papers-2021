module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lifang Wang, Lijian An, "Finite groups
   which have maximal covers", arXiv:2103.10598, https://arxiv.org/abs/2103.10598. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Nilpotent.Supersolvable
public import PaperLib.GroupTheory.PowerGraph.MaximalCover
public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2103_10598.Preliminaries
public import Papers.arxiv_2103_10598.Properties
public import Papers.arxiv_2103_10598.ClassificationSmall
public import Papers.arxiv_2103_10598.ClassificationFive

import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Finite Groups Which Have Maximal Covers (`arXiv:2103.10598v1`)

This umbrella module re-exports the formalization of Lifang Wang and Lijian An,
*Finite groups which have maximal covers* (`arXiv:2103.10598v1`, 2021), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2103_10598.Preliminaries`: Section 2 preliminaries (Lemma 2.1 maximal-cyclic
  irredundant covers, Lemma 2.2 subgroup/quotient/core properties, Lemma 2.3 cover sizes for
  `C_p × C_{p^k}`, `D_{2n}`, and `Q_{2^n}`, Lemma 2.4 `λ(D₈ × C₂) = 12`, and Lemma 2.5
  metabelian power-commutator formulas).
- `Papers.arxiv_2103_10598.Properties`: Section 3 properties (Proposition 3.1 exponent-2/3
  formulas, Proposition 3.2 bound `o(g₁) ≤ |G| - λ(G) + 1`, Theorem 3.3 dihedral rigidity at
  equality, Proposition 3.4 prime-order subgroup bound, and the `o(g₁) = 5`, `λ = |G| - 5`
  obstruction).
- `Papers.arxiv_2103_10598.ClassificationSmall`: Section 4 classifications for `t ≤ 4`
  (`λ(G) = |G| - 1`, `|G| - 2`, `|G| - 3`, and `|G| - 4`).
- `Papers.arxiv_2103_10598.ClassificationFive`: Section 4 lemmas and classification for `t = 5`
  (`o(g₁) ∈ {3, 4, 6}`, case analyses, and `λ(G) = |G| - 5`).
- Solvability and supersolvability consequences (`Theorem=solvable` and Section 3 Remark): every
  finite group with `λ(G) = |G| - t` (`t ≤ 5`) is solvable, every finite group with
  `λ(G) = |G| - t` (`t ≤ 4`) is supersolvable, and `alternatingGroup (Fin 4)` witnesses
  `λ(A₄) = |A₄| - 5` with `¬ Group.IsSupersolvable (alternatingGroup (Fin 4))`.

## Main declarations

- `Papers.arxiv_2103_10598.isSolvable_of_maxIrredundantCoverSize_eq_sub`
  (``)
- `Papers.arxiv_2103_10598.isSupersolvable_of_maxIrredundantCoverSize_eq_sub` (Section 3 Remark)
- `Papers.arxiv_2103_10598.alternatingGroup_fin_four_sub_five_not_isSupersolvable` (Section 3
  Remark sharpness witness at `t = 5`)

## Source correspondence

- `main.tex` (`arXiv:2103.10598v1`):
  - Section 2: `Papers.arxiv_2103_10598.Preliminaries`.
  - Section 3: `Papers.arxiv_2103_10598.Properties` (``,
    ``, ``,
    ``), together with ``
    (`isSolvable_of_maxIrredundantCoverSize_eq_sub`) and Section 3 Remark
    (`isSupersolvable_of_maxIrredundantCoverSize_eq_sub`,
    `alternatingGroup_fin_four_sub_five_not_isSupersolvable`) in this module.
  - Section 4: `Papers.arxiv_2103_10598.ClassificationSmall` (``,
    ``, ``) and
    `Papers.arxiv_2103_10598.ClassificationFive` (``,
    ``, ``,
    ``, ``).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_10598

section SolvabilityAndSupersolvability

private lemma isSupersolvable_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [Group.IsSupersolvable H] (h : Nonempty (G ≃* H)) : Group.IsSupersolvable G := by
  obtain ⟨e⟩ := h
  exact (MulEquiv.isSupersolvable_iff e).mpr inferInstance

private lemma isSolvable_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [Group.IsSolvable H] (h : Nonempty (G ≃* H)) : Group.IsSolvable G := by
  obtain ⟨e⟩ := h
  exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

private lemma isSolvable_generalizedDihedral_zmod_three_prod :
    Group.IsSolvable (GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))) := by
  let N : Subgroup (GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))) :=
    GeneralizedDihedral.rotSubgroup
  have hN_solv : Group.IsSolvable N := by
    let e := GeneralizedDihedral.rotSubgroupMulEquiv
      (G := Multiplicative (ZMod 3 × ZMod 3))
    exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hQ_solv :
      Group.IsSolvable (GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3)) ⧸ N) := by
    have hcard : Nat.card (GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3)) ⧸ N) = 2 :=
      N.index_eq_card.symm.trans GeneralizedDihedral.index_rotSubgroup
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3)) ⧸ N) :=
      isCyclic_of_prime_card hcard
    infer_instance
  exact Group.isSolvable_of_subgroup_quotient N

private lemma isSupersolvable_dihedral (n : ℕ) : Group.IsSupersolvable (DihedralGroup n) :=
  Group.IsSupersolvable.of_isCyclic_of_index_eq_two (TauCeti.index_dihedralRotations n)

/-- **Supersolvability for `t ≤ 4`** (Section 3 Remark): every finite group `G` satisfying
`Group.maxIrredundantCoverSize G = Nat.card G - t` with `t ≤ 4` is supersolvable. -/
theorem isSupersolvable_of_maxIrredundantCoverSize_eq_sub {G : Type*} [Group G] [Finite G]
    {t : ℕ} (ht : t ≤ 4) (hlam : Group.maxIrredundantCoverSize G = Nat.card G - t) :
    Group.IsSupersolvable G := by
  by_cases hsub : Subsingleton G
  · infer_instance
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, Nat.sub_zero] at hlam
    exact (Group.maxIrredundantCoverSize_lt_natCard_of_nontrivial (G := G)).ne hlam
  interval_cases t
  · rcases maxIrredundantCoverSize_eq_sub_one_iff.mp hlam with ⟨n, -, ⟨e⟩⟩
    have : Group.IsSupersolvable (Multiplicative (Fin n → ZMod 2)) :=
      Group.IsSupersolvable.of_finite_of_isNilpotent
    exact isSupersolvable_of_mulEquiv (H := Multiplicative (Fin n → ZMod 2)) ⟨e⟩
  · rcases maxIrredundantCoverSize_eq_sub_two_iff.mp hlam with h | h
    · exact isSupersolvable_of_mulEquiv h
    · exact isSupersolvable_of_mulEquiv h
  · rcases maxIrredundantCoverSize_eq_sub_three_iff.mp hlam with h | h
    · exact isSupersolvable_of_mulEquiv h
    · have : Group.IsSupersolvable (DihedralGroup 4) := isSupersolvable_dihedral 4
      exact isSupersolvable_of_mulEquiv h
  · rcases maxIrredundantCoverSize_eq_sub_four_iff.mp hlam with h | h | h | h
    · exact isSupersolvable_of_mulEquiv h
    · have : Group.IsSupersolvable (DihedralGroup 5) := isSupersolvable_dihedral 5
      exact isSupersolvable_of_mulEquiv h
    · exact isSupersolvable_of_mulEquiv h
    · have : Group.IsSupersolvable (DihedralGroup 4) := isSupersolvable_dihedral 4
      exact isSupersolvable_of_mulEquiv h

/-- **Solvability for `t ≤ 5`** (``): every finite group `G` satisfying
`Group.maxIrredundantCoverSize G = Nat.card G - t` with `t ≤ 5` is solvable. -/
theorem isSolvable_of_maxIrredundantCoverSize_eq_sub {G : Type*} [Group G] [Finite G]
    {t : ℕ} (ht : t ≤ 5) (hlam : Group.maxIrredundantCoverSize G = Nat.card G - t) :
    Group.IsSolvable G := by
  by_cases ht4 : t ≤ 4
  · have : Group.IsSupersolvable G := isSupersolvable_of_maxIrredundantCoverSize_eq_sub ht4 hlam
    exact Group.IsPolycyclic.isSolvable
  · have ht5 : t = 5 := by omega
    rw [ht5] at hlam
    rcases maxIrredundantCoverSize_eq_sub_five_iff.mp hlam with h | h | h | h | h | h
    · exact isSolvable_of_mulEquiv h
    · exact isSolvable_of_mulEquiv h
    · have : Group.IsSupersolvable (QuaternionGroup 2) := inferInstance
      have : Group.IsSolvable (QuaternionGroup 2) := Group.IsPolycyclic.isSolvable
      exact isSolvable_of_mulEquiv h
    · have : Group.IsSupersolvable (DihedralGroup 6) := isSupersolvable_dihedral 6
      have : Group.IsSolvable (DihedralGroup 6) := Group.IsPolycyclic.isSolvable
      exact isSolvable_of_mulEquiv h
    · exact isSolvable_of_mulEquiv h
    · have : Group.IsSolvable (GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))) :=
        isSolvable_generalizedDihedral_zmod_three_prod
      exact isSolvable_of_mulEquiv h

/-- **Non-supersolvable sharpness witness at `t = 5`** (Section 3 Remark):
`alternatingGroup (Fin 4)` satisfies `λ(A₄) = |A₄| - 5` and is solvable, yet is not
supersolvable. -/
theorem alternatingGroup_fin_four_sub_five_not_isSupersolvable :
    Group.maxIrredundantCoverSize (alternatingGroup (Fin 4)) =
        Nat.card (alternatingGroup (Fin 4)) - 5 ∧
      Group.IsSolvable (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsSupersolvable (alternatingGroup (Fin 4)) := by
  have hlam : Group.maxIrredundantCoverSize (alternatingGroup (Fin 4)) =
      Nat.card (alternatingGroup (Fin 4)) - 5 :=
    maxIrredundantCoverSize_eq_sub_five_iff.mpr (Or.inr (Or.inl ⟨MulEquiv.refl _⟩))
  exact ⟨hlam, inferInstance, alternatingGroup.not_isSupersolvable_fin_four⟩

end SolvabilityAndSupersolvability

end Papers.arxiv_2103_10598
