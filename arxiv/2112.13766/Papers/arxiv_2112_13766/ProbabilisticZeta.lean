module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CrossCut
public import PaperLib.GroupTheory.Coset.Affine
public import PaperLib.Order.Lattice.AntichainBirkhoff
public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Order.MobiusInversion.ZetaPolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Probabilistic Zeta Function of a Finite Lattice and Coset Lattices

Formalization of Sections 1 and 3 of Besfort Shala, *"The Probabilistic Zeta Function of a Finite
Lattice"* (Rocky Mountain J. Math. 54 (5), 1511–1526, 2024; `arXiv:2112.13766`):

* join-irreducible decomposition in finite lattices (`sup_joinIrredsBelow`);
* generation probabilities `probGenUpTo` and complex probabilistic zeta function `probZeta` via
  Möbius inversion on `L \ {⊥}` (`probGenUpTo_top_eq_probZeta`), coatom Möbius value `-1`
  (`mu_top_of_isCoatom`), and order-isomorphism invariance (`OrderIso.probZeta_eq`);
* atomistic equivalence (`isAtomistic_iff_forall_supIrred_iff_isAtom`), showing agreement with
  Brown's atom-based definition on atomistic lattices;
* finite-group generation probability `groupProbGen` and Hall's Dirichlet series
  `groupProbZeta` (Eqs. (1) and (3));
* coset lattice `AffineMulCoset G`, its join-irreducibles and atomisticity
  (`supIrred_cosetLattice_iff`, `isAtomistic_cosetLattice`), coset counting
  (`card_cosetLattice_eq_one_add_sum_index`), and Brown's identity Eq. (5)
  (`probZeta_cosetLattice_succ`, `probGenUpTo_cosetLattice_succ`).

## Main declarations

- `joinIrreds`, `joinIrredsBelow`, `sup_joinIrredsBelow`
- `indexJoinIrreds`, `genUpToCount`, `probGenUpTo`, `probZeta`
- `mu_top_of_isCoatom`, `probGenUpTo_top_eq_probZeta`, `OrderIso.probZeta_eq`
- `isAtomistic_iff_forall_supIrred_iff_isAtom`
- `groupGenCount`, `groupProbGen`, `groupProbZeta`, `card_pow_eq_sum_groupGenCount`,
  `groupProbGen_eq_groupProbZeta`
- `singletonCoset`, `ofLeftCoset_sup_ofLeftCoset`, `supIrred_cosetLattice_iff`,
  `isAtomistic_cosetLattice`, `card_joinIrreds_cosetLattice`, `card_joinIrredsBelow_cosetLattice`,
  `indexJoinIrreds_cosetLattice`, `upperCosetOrderIsoSubgroup`, `mu_cosetLattice_top`,
  `sigmaQuotientEquivCoset`, `card_cosetLattice_eq_one_add_sum_index`,
  `sup_singletonCoset_eq_top_iff`, `probZeta_cosetLattice_succ`, `probGenUpTo_cosetLattice_succ`

## Source correspondence

- `paper.tex`:
  - Section 1, Eq. (1) (`paper.tex:93`): `card_pow_eq_sum_groupGenCount`
  - Section 1, Eq. (3) (`paper.tex:95`): `groupProbZeta`,
    `groupProbGen_eq_groupProbZeta`
  - Section 2 (`paper.tex:126`): `sup_joinIrredsBelow`
  - Section 3 (`paper.tex:140`, ): `genUpToCount`, `probGenUpTo`, `probZeta`,
    `probGenUpTo_top_eq_probZeta`, `mu_top_of_isCoatom`
  - Section 3 (`paper.tex:142`): `isAtomistic_iff_forall_supIrred_iff_isAtom`
  - Section 3 (`paper.tex:144`, ): `ofLeftCoset_sup_ofLeftCoset`,
    `supIrred_cosetLattice_iff`, `isAtomistic_cosetLattice`, `sup_singletonCoset_eq_top_iff`,
    `probZeta_cosetLattice_succ`, `probGenUpTo_cosetLattice_succ`

## Formalization Notes

None (in Section 3 combinatorial Eq. (4), `1 ≤ s` is stated explicitly since `0`-tuples join to
`⊥`, whereas Brown's Eq. (5) holds for all `s : ℕ` because `s + 1 ≥ 1`).
-/

namespace Papers.arxiv_2112_13766

open Finset
open scoped Pointwise

public section

/-! ### Join-Irreducibles and Decomposition in Finite Lattices -/

section JoinIrreducibles

/-- The finite set of join-irreducible elements `J(L)` of a finite lattice `L`. -/
noncomputable def joinIrreds (L : Type*) [Lattice L] [Fintype L] : Finset L := by
  classical exact Finset.univ.filter SupIrred

/-- Definitional unfolding of `joinIrreds`. -/
theorem joinIrreds_def (L : Type*) [Lattice L] [Fintype L] :
    @joinIrreds L _ _ = @Finset.filter L SupIrred (Classical.decPred _) Finset.univ := by
  classical rfl

/-- Membership characterization for `joinIrreds L`. -/
@[simp]
theorem mem_joinIrreds {L : Type*} [Lattice L] [Fintype L] {x : L} :
    x ∈ joinIrreds L ↔ SupIrred x := by
  classical simp [joinIrreds]

/-- The finite set `J_x = {j ∈ J(L) | j ≤ x}` of join-irreducibles below `x`. -/
noncomputable def joinIrredsBelow (L : Type*) [Lattice L] [Fintype L] (x : L) :
    Finset L := by
  classical exact (joinIrreds L).filter (· ≤ x)

/-- Definitional unfolding of `joinIrredsBelow`. -/
theorem joinIrredsBelow_def (L : Type*) [Lattice L] [Fintype L] (x : L) :
    joinIrredsBelow L x =
      @Finset.filter L (· ≤ x) (Classical.decPred _) (joinIrreds L) := by
  classical rfl

/-- Membership characterization for `joinIrredsBelow L x`. -/
@[simp]
theorem mem_joinIrredsBelow {L : Type*} [Lattice L] [Fintype L] {x j : L} :
    j ∈ joinIrredsBelow L x ↔ SupIrred j ∧ j ≤ x := by
  classical simp [joinIrredsBelow]

/-- At the top element `⊤`, `J_⊤ = J(L)`. -/
@[simp]
theorem joinIrredsBelow_top (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] :
    joinIrredsBelow L ⊤ = joinIrreds L := by
  ext j; simp

/-- At the bottom element `⊥`, `J_⊥ = ∅`. -/
@[simp]
theorem joinIrredsBelow_bot (L : Type*) [Lattice L] [OrderBot L] [Fintype L] :
    joinIrredsBelow L ⊥ = ∅ := by
  ext j; simp only [mem_joinIrredsBelow, le_bot_iff, Finset.notMem_empty, iff_false, not_and]
  intro hj hbot; exact hj.ne_bot hbot

/-- Every nonzero element `x` of a finite lattice is bounded below by an atom, hence by a
join-irreducible element (`J_x` is nonempty whenever `x ≠ ⊥`). -/
theorem joinIrredsBelow_nonempty {L : Type*} [Lattice L] [OrderBot L] [Fintype L] {x : L}
    (hx : x ≠ ⊥) : (joinIrredsBelow L x).Nonempty := by
  classical
  let _ : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
  have hS : (Finset.Ioc (⊥ : L) x).Nonempty := ⟨x, Finset.mem_Ioc.mpr ⟨hx.bot_lt, le_rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ :=
    (Finset.Ioc (⊥ : L) x).exists_min_image (fun y ↦ #(Finset.Icc (⊥ : L) y)) hS
  obtain ⟨ha_bot, ha_le⟩ := Finset.mem_Ioc.mp ha
  have ha_atom : IsAtom a := by
    refine ⟨ha_bot.ne', fun b hba ↦ ?_⟩
    by_contra hb_ne
    have hb_mem : b ∈ Finset.Ioc (⊥ : L) x :=
      Finset.mem_Ioc.mpr ⟨bot_lt_iff_ne_bot.mpr hb_ne, hba.le.trans ha_le⟩
    have hlt : #(Finset.Icc (⊥ : L) b) < #(Finset.Icc (⊥ : L) a) :=
      Finset.card_lt_card (Finset.Icc_ssubset_Icc_right bot_le le_rfl hba)
    exact (hmin b hb_mem).not_gt hlt
  exact ⟨a, mem_joinIrredsBelow.mpr ⟨ha_atom.supIrred, ha_le⟩⟩

/-- For every `x ≠ ⊥`, `#(joinIrredsBelow L x) > 0`. -/
theorem card_joinIrredsBelow_pos {L : Type*} [Lattice L] [OrderBot L] [Fintype L] {x : L}
    (hx : x ≠ ⊥) : 0 < #(joinIrredsBelow L x) :=
  (joinIrredsBelow_nonempty hx).card_pos

/-- In a nontrivial finite lattice, `#(joinIrreds L) > 0`. -/
theorem card_joinIrreds_pos (L : Type*) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] :
    0 < #(joinIrreds L) := by
  simpa using card_joinIrredsBelow_pos (L := L) (top_ne_bot (α := L))

/-- Every element `x` of a finite lattice equals the join of all join-irreducible elements `≤ x`
(Section 2, p. 4; Remark in Section 3). -/
theorem sup_joinIrredsBelow {L : Type*} [Lattice L] [OrderBot L] [Fintype L] (x : L) :
    (joinIrredsBelow L x).sup id = x := by
  classical
  let _ : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
  induction hn : #(Finset.Iic x) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = ⊥
    · subst hx; simp
    · by_cases hsup : SupIrred x
      · refine le_antisymm (Finset.sup_le fun j hj ↦ (mem_joinIrredsBelow.mp hj).2) ?_
        exact Finset.le_sup (f := id) (mem_joinIrredsBelow.mpr ⟨hsup, le_rfl⟩)
      · rw [supIrred_iff_ne_bot_and_forall, not_and_or, not_not] at hsup
        rcases hsup with rfl | hsplit
        · exact (hx rfl).elim
        · push Not at hsplit
          obtain ⟨a, b, hab, ha, hb⟩ := hsplit
          have ha_lt : a < x := (hab ▸ le_sup_left).lt_of_ne ha
          have hb_lt : b < x := (hab ▸ le_sup_right).lt_of_ne hb
          have ha_sub : Finset.Iic a ⊂ Finset.Iic x := by
            rw [Finset.ssubset_iff_of_subset (fun z hz ↦
              Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hz).trans ha_lt.le))]
            exact ⟨x, Finset.mem_Iic.mpr le_rfl, fun hxa ↦ ha_lt.not_ge (Finset.mem_Iic.mp hxa)⟩
          have hb_sub : Finset.Iic b ⊂ Finset.Iic x := by
            rw [Finset.ssubset_iff_of_subset (fun z hz ↦
              Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hz).trans hb_lt.le))]
            exact ⟨x, Finset.mem_Iic.mpr le_rfl, fun hxb ↦ hb_lt.not_ge (Finset.mem_Iic.mp hxb)⟩
          have ha_eq := ih #(Finset.Iic a) (hn ▸ Finset.card_lt_card ha_sub) a rfl
          have hb_eq := ih #(Finset.Iic b) (hn ▸ Finset.card_lt_card hb_sub) b rfl
          have ha_mono : joinIrredsBelow L a ⊆ joinIrredsBelow L x := fun j hj ↦
            mem_joinIrredsBelow.mpr ⟨(mem_joinIrredsBelow.mp hj).1,
              (mem_joinIrredsBelow.mp hj).2.trans ha_lt.le⟩
          have hb_mono : joinIrredsBelow L b ⊆ joinIrredsBelow L x := fun j hj ↦
            mem_joinIrredsBelow.mpr ⟨(mem_joinIrredsBelow.mp hj).1,
              (mem_joinIrredsBelow.mp hj).2.trans hb_lt.le⟩
          refine le_antisymm (Finset.sup_le fun j hj ↦ (mem_joinIrredsBelow.mp hj).2) ?_
          have hle_x : a ⊔ b ≤ (joinIrredsBelow L x).sup id := by
            refine sup_le ?_ ?_
            · calc a = (joinIrredsBelow L a).sup id := ha_eq.symm
                _ ≤ (joinIrredsBelow L x).sup id := Finset.sup_mono ha_mono
            · calc b = (joinIrredsBelow L b).sup id := hb_eq.symm
                _ ≤ (joinIrredsBelow L x).sup id := Finset.sup_mono hb_mono
          exact hab ▸ hle_x

end JoinIrreducibles

/-! ### Probabilistic Zeta Function of a Finite Lattice -/

section LatticeProbabilisticZeta

/-- The ratio `[J : J_x] := |J| / |J_x|` as a rational number (`0` only at `⊥`). -/
noncomputable def indexJoinIrreds (L : Type*) [Lattice L] [Fintype L] (x : L) :
    ℚ :=
  (#(joinIrreds L) : ℚ) / (#(joinIrredsBelow L x) : ℚ)

/-- Definitional unfolding of `indexJoinIrreds`. -/
theorem indexJoinIrreds_def (L : Type*) [Lattice L] [Fintype L] (x : L) :
    indexJoinIrreds L x = (#(joinIrreds L) : ℚ) / (#(joinIrredsBelow L x) : ℚ) := by
  rfl

@[simp]
theorem indexJoinIrreds_top (L : Type*) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] :
    indexJoinIrreds L ⊤ = 1 := by
  simp only [indexJoinIrreds_def, joinIrredsBelow_top]
  exact div_self (Nat.cast_ne_zero.mpr (card_joinIrreds_pos L).ne')

/-- Positivity of `[J : J_x]` for any nonzero element `x ≠ ⊥` of a nontrivial finite lattice. -/
theorem indexJoinIrreds_pos {L : Type*} [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L]
    {x : L} (hx : x ≠ ⊥) : 0 < indexJoinIrreds L x :=
  div_pos (Nat.cast_pos.mpr (card_joinIrreds_pos L))
    (Nat.cast_pos.mpr (card_joinIrredsBelow_pos hx))

/-- Number of `s`-tuples in `J_x^s` whose join equals `x`. -/
noncomputable def genUpToCount (L : Type*) [Lattice L] [OrderBot L] [Fintype L] (x : L) (s : ℕ) :
    ℕ := by
  classical
  exact #((Fintype.piFinset fun _ : Fin s ↦ joinIrredsBelow L x).filter fun f ↦
    Finset.univ.sup f = x)

/-- Definitional unfolding of `genUpToCount`. -/
theorem genUpToCount_def (L : Type*) [Lattice L] [OrderBot L] [Fintype L] (x : L) (s : ℕ) :
    genUpToCount L x s =
      @Finset.card (Fin s → L) (@Finset.filter (Fin s → L)
        (fun f ↦ Finset.univ.sup f = x) (Classical.decPred _)
        (Fintype.piFinset fun _ : Fin s ↦ joinIrredsBelow L x)) := by
  classical rfl

/-- Probability `P(L, x, s)` that a random `s`-tuple in `J_x^s` generates up to `x`. -/
noncomputable def probGenUpTo (L : Type*) [Lattice L] [OrderBot L] [Fintype L] (x : L) (s : ℕ) :
    ℚ :=
  (genUpToCount L x s : ℚ) / (#(joinIrredsBelow L x) : ℚ) ^ s

/-- Definitional unfolding of `probGenUpTo`. -/
theorem probGenUpTo_def (L : Type*) [Lattice L] [OrderBot L] [Fintype L] (x : L) (s : ℕ) :
    probGenUpTo L x s = (genUpToCount L x s : ℚ) / (#(joinIrredsBelow L x) : ℚ) ^ s := by
  rfl

/-- The probabilistic zeta function `P(L, s)` (Eq. (4)) on `ℂ`:
`P(L, s) = ∑_{x ∈ L \ {⊥}} μ(x, ⊤) / [J : J_x]^s`. -/
noncomputable def probZeta (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] (s : ℂ) : ℂ :=
  ∑ x ∈ Finset.univ.erase (⊥ : L),
    (IncidenceAlgebra.mu ℤ x ⊤ : ℂ) * (indexJoinIrreds L x : ℂ) ^ (-s)

/-- Definitional unfolding of `probZeta`. -/
theorem probZeta_def (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [LocallyFiniteOrder L] [DecidableEq L] (s : ℂ) :
    probZeta L s = ∑ x ∈ Finset.univ.erase (⊥ : L),
      (IncidenceAlgebra.mu ℤ x ⊤ : ℂ) * (indexJoinIrreds L x : ℂ) ^ (-s) := by
  rfl

/-- For any coatom `x` of `L`, `μ(x, ⊤) = -1` (Section 3, Remark after Eq. (4)). -/
theorem mu_top_of_isCoatom {L : Type*} [Lattice L] [OrderTop L] [LocallyFiniteOrder L]
    [DecidableEq L] {x : L} (hx : IsCoatom x) :
    IncidenceAlgebra.mu ℤ x (⊤ : L) = -1 :=
  IncidenceAlgebra.mu_of_covBy (covBy_top_iff.mpr hx)

/-- Partition identity `|J_x|^s = ∑_{⊥ < y ≤ x} P(L, y, s) |J_y|^s` for positive integers
`s ≥ 1` (Section 3, display before Eq. (4)). -/
theorem card_joinIrredsBelow_pow_eq_sum_genUpToCount {L : Type*} [Lattice L] [OrderBot L]
    [Fintype L] [LocallyFiniteOrder L] (x : L) {s : ℕ} (hs : 1 ≤ s) :
    (#(joinIrredsBelow L x)) ^ s = ∑ y ∈ Finset.Ioc (⊥ : L) x, genUpToCount L y s := by
  classical
  have hLHS : (#(joinIrredsBelow L x)) ^ s =
      #(Fintype.piFinset fun _ : Fin s ↦ joinIrredsBelow L x) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
  rw [hLHS]
  let π := Fintype.piFinset fun _ : Fin s ↦ joinIrredsBelow L x
  have hmaps : ∀ f ∈ π, Finset.univ.sup f ∈ Finset.Ioc (⊥ : L) x := by
    intro f hf
    have hmem : ∀ i : Fin s, f i ∈ joinIrredsBelow L x := Fintype.mem_piFinset.mp hf
    let i0 : Fin s := ⟨0, hs⟩
    have hj0 := mem_joinIrredsBelow.mp (hmem i0)
    have hbot : ⊥ < Finset.univ.sup f :=
      lt_of_lt_of_le hj0.1.ne_bot.bot_lt (Finset.le_sup (Finset.mem_univ i0))
    have hle : Finset.univ.sup f ≤ x :=
      Finset.sup_le fun i _ ↦ (mem_joinIrredsBelow.mp (hmem i)).2
    exact Finset.mem_Ioc.mpr ⟨hbot, hle⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_le : y ≤ x := (Finset.mem_Ioc.mp hy).2
  congr 1
  ext f
  simp only [Finset.mem_filter, π, Fintype.mem_piFinset, mem_joinIrredsBelow]
  refine ⟨fun ⟨hf, hsup⟩ ↦ ⟨fun i ↦ ?_, hsup⟩, fun ⟨hf, hsup⟩ ↦ ⟨fun i ↦ ?_, hsup⟩⟩
  · have hi := hf i
    exact ⟨hi.1, hsup ▸ Finset.le_sup (Finset.mem_univ i)⟩
  · exact ⟨(hf i).1, (hf i).2.trans hy_le⟩

/-- Combinatorial identity: for any positive integer `s ≥ 1`, `P(L, ⊤, s)` agrees with `probZeta`
evaluated at `(s : ℂ)` (Section 3, Eq. (4)). -/
theorem probGenUpTo_top_eq_probZeta (L : Type*) [Lattice L] [BoundedOrder L] [Nontrivial L]
    [Fintype L] [LocallyFiniteOrder L] [DecidableEq L] {s : ℕ} (hs : 1 ≤ s) :
    (probGenUpTo L ⊤ s : ℂ) = probZeta L (s : ℂ) := by
  classical
  let f : L → ℚ := fun y ↦ if y = ⊥ then 0 else (genUpToCount L y s : ℚ)
  let g : L → ℚ := fun x ↦ (#(joinIrredsBelow L x) : ℚ) ^ s
  have hg_bot : g (⊥ : L) = 0 := by
    simp only [g, joinIrredsBelow_bot, Finset.card_empty, Nat.cast_zero]
    exact zero_pow (Nat.ne_of_gt hs)
  have hgf : ∀ x : L, g x = ∑ y ∈ Finset.Iic x, f y := by
    intro x
    by_cases hx : x = ⊥
    · subst hx
      rw [hg_bot, Finset.Iic_bot, Finset.sum_singleton]
      simp [f]
    · have hIic : Finset.Iic x = insert (⊥ : L) (Finset.Ioc (⊥ : L) x) := by
        ext y
        simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Ioc]
        exact ⟨fun hy ↦ (eq_or_lt_of_le (bot_le : (⊥ : L) ≤ y)).imp
          Eq.symm (fun hlt ↦ ⟨hlt, hy⟩), fun hy ↦ hy.elim (fun h ↦ h ▸ bot_le) And.right⟩
      have hnot : (⊥ : L) ∉ Finset.Ioc (⊥ : L) x := by simp
      rw [hIic, Finset.sum_insert hnot]
      have hf_bot : f ⊥ = 0 := by simp [f]
      have hsum_eq : ∑ y ∈ Finset.Ioc (⊥ : L) x, f y =
          ∑ y ∈ Finset.Ioc (⊥ : L) x, (genUpToCount L y s : ℚ) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy_ne : y ≠ ⊥ := (Finset.mem_Ioc.mp hy).1.ne'
        simp [f, hy_ne]
      rw [hf_bot, zero_add, hsum_eq]
      simpa [g] using congrArg (Nat.cast (R := ℚ))
        (card_joinIrredsBelow_pow_eq_sum_genUpToCount x hs)
  have hinv := IncidenceAlgebra.moebius_inversion_bot_iff.mp hgf ⊤
  have htop_lhs : f ⊤ = (genUpToCount L ⊤ s : ℚ) := by simp [f, top_ne_bot]
  have hinv_top : (genUpToCount L ⊤ s : ℚ) =
      ∑ y ∈ Finset.univ.erase (⊥ : L),
        (IncidenceAlgebra.mu ℤ y ⊤ : ℚ) * (#(joinIrredsBelow L y) : ℚ) ^ s := by
    rw [← htop_lhs, hinv, Finset.Iic_top,
      ← Finset.add_sum_erase Finset.univ (fun y ↦ IncidenceAlgebra.mu ℤ y ⊤ • g y)
        (Finset.mem_univ (⊥ : L))]
    have hbot_term : IncidenceAlgebra.mu ℤ (⊥ : L) ⊤ • g ⊥ = 0 := by rw [hg_bot, smul_zero]
    rw [hbot_term, zero_add]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [zsmul_eq_mul]
  have hq : probGenUpTo L ⊤ s = ∑ y ∈ Finset.univ.erase (⊥ : L),
      (IncidenceAlgebra.mu ℤ y ⊤ : ℚ) * (indexJoinIrreds L y)⁻¹ ^ s := by
    rw [probGenUpTo_def, joinIrredsBelow_top, hinv_top, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_ne : y ≠ ⊥ := (Finset.mem_erase.mp hy).1
    have hJy_ne : (#(joinIrredsBelow L y) : ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_joinIrredsBelow_pos hy_ne)).ne'
    rw [indexJoinIrreds_def, inv_div, div_pow, mul_div_assoc]
  rw [hq, probZeta_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_inv]
  congr 1
  rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]

/-- An order isomorphism `L₁ ≃o L₂` preserves `joinIrreds` cardinality, `indexJoinIrreds`, and
the probabilistic zeta function `probZeta`. -/
theorem OrderIso.probZeta_eq {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Fintype L₁]
    [LocallyFiniteOrder L₁] [DecidableEq L₁] [Lattice L₂] [BoundedOrder L₂] [Fintype L₂]
    [LocallyFiniteOrder L₂] [DecidableEq L₂] (e : L₁ ≃o L₂) (s : ℂ) :
    probZeta L₁ s = probZeta L₂ s := by
  have hJ : #(joinIrreds L₁) = #(joinIrreds L₂) := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx; exact mem_joinIrreds.mpr (e.supIrred_iff.mpr (mem_joinIrreds.mp hx))
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro y hy
      exact ⟨e.symm y, mem_joinIrreds.mpr (e.symm.supIrred_iff.mpr (mem_joinIrreds.mp hy)),
        e.apply_symm_apply y⟩
  have hJx (x : L₁) : #(joinIrredsBelow L₁ x) = #(joinIrredsBelow L₂ (e x)) := by
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj_irr, hj_le⟩ := mem_joinIrredsBelow.mp hj
      exact mem_joinIrredsBelow.mpr ⟨e.supIrred_iff.mpr hj_irr, e.monotone hj_le⟩
    · intro j₁ _ j₂ _ h; exact e.injective h
    · intro y hy
      obtain ⟨hy_irr, hy_le⟩ := mem_joinIrredsBelow.mp hy
      exact ⟨e.symm y, mem_joinIrredsBelow.mpr
        ⟨e.symm.supIrred_iff.mpr hy_irr, e.symm_apply_le.mpr hy_le⟩, e.apply_symm_apply y⟩
  have hidx (x : L₁) : indexJoinIrreds L₂ (e x) = indexJoinIrreds L₁ x := by
    rw [indexJoinIrreds_def, indexJoinIrreds_def, hJ, hJx x]
  rw [probZeta_def, probZeta_def]
  refine Finset.sum_bij (fun x _ ↦ e x) ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_erase.mpr ⟨fun hbot ↦ (Finset.mem_erase.mp hx).1 ?_, Finset.mem_univ _⟩
    exact e.injective (hbot.trans e.map_bot.symm)
  · intro x₁ _ x₂ _ h; exact e.injective h
  · intro y hy
    refine ⟨e.symm y, Finset.mem_erase.mpr ⟨fun hbot ↦ (Finset.mem_erase.mp hy).1 ?_,
      Finset.mem_univ _⟩, e.apply_symm_apply y⟩
    exact e.symm.injective (hbot.trans e.symm.map_bot.symm)
  · intro x _
    have hmu : IncidenceAlgebra.mu ℤ (e x) (⊤ : L₂) = IncidenceAlgebra.mu ℤ x (⊤ : L₁) := by
      have hm := OrderIso.mu_map (𝕜 := ℤ) e x ⊤
      simpa [e.map_top] using hm
    rw [hmu, hidx x]

/-! ### Atomistic Equivalence (Comparison with Brown's Definition) -/

/-- A finite lattice `L` is atomistic (`IsAtomistic L`) if and only if its join-irreducible
elements are precisely its atoms (`∀ x : L, SupIrred x ↔ IsAtom x`), so `probZeta` agrees with
Brown's atom-based definition on atomistic lattices (Section 3, Remark on atomistic lattices). -/
theorem isAtomistic_iff_forall_supIrred_iff_isAtom (L : Type*) [Lattice L] [OrderBot L] [Finite L] :
    IsAtomistic L ↔ ∀ x : L, SupIrred x ↔ IsAtom x := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  refine ⟨fun hL x ↦ ⟨fun hx ↦ ?_, fun ha ↦ ha.supIrred⟩, fun h ↦ ?_⟩
  · have hx_ne : x ≠ ⊥ := hx.ne_bot
    obtain ⟨s, hs_lub, hs_atoms⟩ := hL.isLUB_atoms x
    have hne : s.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      subst hemp
      exact hx_ne (le_antisymm (hs_lub.2 fun _ h ↦ h.elim) bot_le)
    obtain ⟨b, hbs⟩ := hne
    have hfin : s.Finite := Set.toFinite s
    have hsup_lub : IsLUB s (hfin.toFinset.sup id) :=
      ⟨fun y hy ↦ Finset.le_sup (f := id) ((Set.Finite.mem_toFinset hfin).mpr hy),
        fun z hz ↦ Finset.sup_le fun y hy ↦ hz ((Set.Finite.mem_toFinset hfin).mp hy)⟩
    have hsup_eq : hfin.toFinset.sup id = x := (hs_lub.unique hsup_lub).symm
    have hle_ex : ∀ T : Finset L, T.Nonempty → T.sup id = x → ∃ c ∈ T, x ≤ c := by
      intro T hT hTx
      induction hT using Finset.Nonempty.cons_induction with
      | singleton d =>
        exact ⟨d, Finset.mem_singleton_self d, (Finset.sup_singleton.symm.trans hTx).ge⟩
      | cons d T hdT hTne ihT =>
        rw [Finset.sup_cons] at hTx
        rcases hx.2 hTx with hdx | hTx'
        · exact ⟨d, Finset.mem_cons_self d T, hdx.symm.le⟩
        · obtain ⟨c, hcT, hxc⟩ := ihT hTx'
          exact ⟨c, Finset.mem_cons_of_mem hcT, hxc⟩
    obtain ⟨c, hc, hxc⟩ :=
      hle_ex hfin.toFinset ⟨b, (Set.Finite.mem_toFinset hfin).mpr hbs⟩ hsup_eq
    have hc_atom := hs_atoms c ((Set.Finite.mem_toFinset hfin).mp hc)
    have hc_eq : x = c := le_antisymm hxc (hs_lub.1 ((Set.Finite.mem_toFinset hfin).mp hc))
    exact hc_eq ▸ hc_atom
  · refine ⟨fun x ↦ ?_⟩
    let S : Set L := (joinIrredsBelow L x : Set L)
    refine ⟨S, ⟨fun a ha ↦ (mem_joinIrredsBelow.mp ha).2, fun b hb ↦ ?_⟩,
      fun a ha ↦ (h a).mp (mem_joinIrredsBelow.mp ha).1⟩
    rw [← sup_joinIrredsBelow x]
    exact Finset.sup_le fun a ha ↦ hb ha

end LatticeProbabilisticZeta

/-! ### Finite Groups and Coset Lattices (Section 1 & Section 3 Eq. (5)) -/

section GroupAndCosetLattice

/-- Canonical `Finite` instance on `Subgroup G` for a finite group `G`. -/
scoped instance instFiniteSubgroup (G : Type*) [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

/-- Canonical `Fintype` instance on `Subgroup G` for a finite group `G`. -/
noncomputable scoped instance instFintypeSubgroup (G : Type*) [Group G] [Finite G] :
    Fintype (Subgroup G) := by
  classical exact Fintype.ofFinite (Subgroup G)

/-- Canonical `DecidableEq` on `Subgroup G`. -/
noncomputable scoped instance instDecidableEqSubgroup (G : Type*) [Group G] :
    DecidableEq (Subgroup G) :=
  Classical.decEq _

/-- Canonical `LocallyFiniteOrder` on `Subgroup G` for a finite group `G`. -/
noncomputable scoped instance instLocallyFiniteOrderSubgroup (G : Type*) [Group G] [Finite G] :
    LocallyFiniteOrder (Subgroup G) := by
  let _ : DecidableRel ((· ≤ ·) : Subgroup G → Subgroup G → Prop) := Classical.decRel _
  let _ : DecidableRel ((· < ·) : Subgroup G → Subgroup G → Prop) := Classical.decRel _
  exact Fintype.toLocallyFiniteOrder

/-- Number of `s`-tuples in `G^s` generating a given subgroup `H ≤ G`. -/
noncomputable def groupGenCount (G : Type*) [Group G] [Fintype G] (H : Subgroup G) (s : ℕ) : ℕ := by
  classical
  exact #((Finset.univ : Finset (Fin s → G)).filter fun f ↦ Subgroup.closure (Set.range f) = H)

/-- Definitional unfolding of `groupGenCount`. -/
theorem groupGenCount_def (G : Type*) [Group G] [Fintype G] (H : Subgroup G) (s : ℕ) :
    groupGenCount G H s =
      @Finset.card (Fin s → G) (@Finset.filter (Fin s → G)
        (fun f ↦ Subgroup.closure (Set.range f) = H) (Classical.decPred _) Finset.univ) := by
  classical rfl

/-- Probability `P(G, s)` that an `s`-tuple in `G^s` generates `G` (Section 1). -/
noncomputable def groupProbGen (G : Type*) [Group G] [Fintype G] (s : ℕ) : ℚ :=
  (groupGenCount G ⊤ s : ℚ) / (Fintype.card G : ℚ) ^ s

/-- Definitional unfolding of `groupProbGen`. -/
theorem groupProbGen_def (G : Type*) [Group G] [Fintype G] (s : ℕ) :
    groupProbGen G s = (groupGenCount G ⊤ s : ℚ) / (Fintype.card G : ℚ) ^ s := by
  rfl

/-- Hall's probabilistic Dirichlet series `P(G, s)` on `ℂ` (Eq. (3)):
`P(G, s) = ∑_{H ≤ G} μ(H, G) / [G : H]^s`. -/
noncomputable def groupProbZeta (G : Type*) [Group G] [Fintype G] (s : ℂ) : ℂ :=
  ∑ H : Subgroup G, (IncidenceAlgebra.mu ℤ H ⊤ : ℂ) * ((H.index : ℚ) : ℂ) ^ (-s)

/-- Definitional unfolding of `groupProbZeta`. -/
theorem groupProbZeta_def (G : Type*) [Group G] [Fintype G] (s : ℂ) :
    groupProbZeta G s =
      ∑ H : Subgroup G, (IncidenceAlgebra.mu ℤ H ⊤ : ℂ) * ((H.index : ℚ) : ℂ) ^ (-s) := by
  rfl

/-- Section 1 Eq. (1): `|H|^s = ∑_{K ≤ H} P(K, s) |K|^s` (in `ℕ` count form:
`|H|^s = ∑_{K ≤ H} groupGenCount G K s`). -/
theorem card_pow_eq_sum_groupGenCount (G : Type*) [Group G] [Fintype G] (H : Subgroup G)
    (s : ℕ) : (Nat.card H) ^ s = ∑ K ∈ Finset.Iic H, groupGenCount G K s := by
  classical
  let S : Finset (Fin s → G) := Finset.univ.filter fun f ↦ ∀ i, f i ∈ H
  have hS_card : #S = (Nat.card H) ^ s := by
    let _ : Fintype H := Fintype.ofFinite H
    have hbij : #S = Fintype.card (Fin s → H) := by
      refine Finset.card_bij (fun f hf i ↦ ⟨f i, (Finset.mem_filter.mp hf).2 i⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ _ f₂ _ h; ext i; exact congrArg Subtype.val (congrFun h i)
      · intro g _
        exact ⟨fun i ↦ (g i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (g i).2⟩, rfl⟩
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  rw [← hS_card]
  have hmaps : ∀ f ∈ S, Subgroup.closure (Set.range f) ∈ Finset.Iic H := by
    intro f hf
    rw [Finset.mem_Iic, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (Finset.mem_filter.mp hf).2 i
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKH : K ≤ H := Finset.mem_Iic.mp hK
  congr 1
  ext f
  simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hcl⟩ ↦ hcl, fun hcl ↦ ⟨fun i ↦ hKH (hcl ▸ Subgroup.subset_closure ⟨i, rfl⟩),
    hcl⟩⟩

/-- Section 1 Eq. (3): for every `s : ℕ`, `(groupProbGen G s : ℂ) = groupProbZeta G s`. -/
theorem groupProbGen_eq_groupProbZeta (G : Type*) [Group G] [Fintype G] (s : ℕ) :
    (groupProbGen G s : ℂ) = groupProbZeta G (s : ℂ) := by
  classical
  let f : Subgroup G → ℚ := fun K ↦ (groupGenCount G K s : ℚ)
  let g : Subgroup G → ℚ := fun H ↦ (Nat.card H : ℚ) ^ s
  have hgf : ∀ H : Subgroup G, g H = ∑ K ∈ Finset.Iic H, f K := by
    intro H
    simpa [g, f] using congrArg (Nat.cast (R := ℚ)) (card_pow_eq_sum_groupGenCount G H s)
  have hinv := IncidenceAlgebra.moebius_inversion_bot_iff.mp hgf ⊤
  have hq : groupProbGen G s = ∑ H : Subgroup G,
      (IncidenceAlgebra.mu ℤ H ⊤ : ℚ) * (H.index : ℚ)⁻¹ ^ s := by
    rw [groupProbGen_def, show (groupGenCount G ⊤ s : ℚ) = f ⊤ from rfl, hinv, Finset.sum_div,
      ← Finset.Iic_top]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    have hlag : (Nat.card H : ℚ) * (H.index : ℚ) = (Fintype.card G : ℚ) := by
      have hnat := Subgroup.card_mul_index H
      rw [Nat.card_eq_fintype_card (α := G)] at hnat
      exact_mod_cast hnat
    have hH_pos : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
    have hdiv : (Nat.card H : ℚ) / (Fintype.card G : ℚ) = (H.index : ℚ)⁻¹ := by
      rw [← hlag, div_mul_cancel_left₀ hH_pos.ne']
    rw [zsmul_eq_mul]
    dsimp only [g]
    rw [mul_div_assoc, ← div_pow, hdiv]
  rw [hq, groupProbZeta_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast]
  congr 1
  rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]

/-- Canonical `Finite` instance on `AffineMulCoset G` for a finite group `G`. -/
scoped instance instFiniteAffineMulCoset (G : Type*) [Group G] [Finite G] :
    Finite (AffineMulCoset G) :=
  Finite.of_injective (fun C : AffineMulCoset G ↦ (C : Set G)) SetLike.coe_injective

/-- Canonical `Fintype` instance on `AffineMulCoset G` for a finite group `G`. -/
noncomputable scoped instance instFintypeAffineMulCoset (G : Type*) [Group G] [Fintype G] :
    Fintype (AffineMulCoset G) := by
  classical exact Fintype.ofInjective (fun C : AffineMulCoset G ↦ (C : Set G)) SetLike.coe_injective

/-- Canonical `DecidableEq` on `AffineMulCoset G`. -/
noncomputable scoped instance instDecidableEqAffineMulCoset (G : Type*) [Group G] :
    DecidableEq (AffineMulCoset G) := Classical.decEq _

/-- Canonical `LocallyFiniteOrder` on `AffineMulCoset G` for a finite group `G`. -/
noncomputable scoped instance instLocallyFiniteOrderAffineMulCoset (G : Type*) [Group G]
    [Fintype G] : LocallyFiniteOrder (AffineMulCoset G) := by
  let _ : DecidableRel ((· ≤ ·) : AffineMulCoset G → AffineMulCoset G → Prop) := Classical.decRel _
  let _ : DecidableRel ((· < ·) : AffineMulCoset G → AffineMulCoset G → Prop) := Classical.decRel _
  exact Fintype.toLocallyFiniteOrder

/-- Characterization of nonempty elements of `AffineMulCoset G` as left cosets `g • H`. -/
theorem eq_bot_or_exists_ofLeftCoset {G : Type*} [Group G] (C : AffineMulCoset G) :
    C = ⊥ ∨ ∃ (g : G) (H : Subgroup G), C = AffineMulCoset.ofLeftCoset g H := by
  rcases Subgroup.isMulTernaryClosed_iff_eq_empty_or_isMulCoset.mp C.isMulTernaryClosed_coe with
    hemp | hcos
  · left; exact SetLike.coe_injective hemp
  · right
    obtain ⟨g, H, hC⟩ := Subgroup.isMulCoset_iff.mp hcos
    exact ⟨g, H, SetLike.coe_injective hC⟩

/-- Singleton coset `{g}` in `AffineMulCoset G`. -/
def singletonCoset {G : Type*} [Group G] (g : G) : AffineMulCoset G :=
  AffineMulCoset.ofLeftCoset g ⊥

/-- Definitional unfolding of `singletonCoset`. -/
theorem singletonCoset_def {G : Type*} [Group G] (g : G) :
    singletonCoset g = AffineMulCoset.ofLeftCoset g ⊥ := by
  rfl

@[simp]
theorem coe_singletonCoset {G : Type*} [Group G] (g : G) :
    (singletonCoset g : Set G) = {g} := by
  ext x; simp [singletonCoset_def]

@[simp]
theorem mem_singletonCoset {G : Type*} [Group G] {g x : G} :
    x ∈ singletonCoset g ↔ x = g := by
  change x ∈ (singletonCoset g : Set G) ↔ x = g
  rw [coe_singletonCoset, Set.mem_singleton_iff]

@[simp]
theorem singletonCoset_le_iff {G : Type*} [Group G] {g : G} {C : AffineMulCoset G} :
    singletonCoset g ≤ C ↔ g ∈ C := by
  change (singletonCoset g : Set G) ⊆ (C : Set G) ↔ g ∈ C
  rw [coe_singletonCoset, Set.singleton_subset_iff]
  rfl

/-- Singletons are atoms of `AffineMulCoset G`. -/
theorem isAtom_singletonCoset {G : Type*} [Group G] (g : G) : IsAtom (singletonCoset g) := by
  refine ⟨fun hbot ↦ ?_, fun C hC ↦ ?_⟩
  · have : g ∈ (⊥ : AffineMulCoset G) := hbot ▸ singletonCoset_le_iff.mp le_rfl
    exact AffineMulCoset.notMem_bot g this
  · by_contra hne
    have hnon : (C : Set G).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦
      hne (SetLike.coe_injective he)
    obtain ⟨x, hx⟩ := hnon
    have hsub : (C : Set G) ⊆ {g} := coe_singletonCoset g ▸ hC.le
    have hxg : x = g := Set.mem_singleton_iff.mp (hsub hx)
    have hle : singletonCoset g ≤ C := singletonCoset_le_iff.mpr (hxg ▸ hx)
    exact hC.not_ge hle

/-- Explicit join formula in `AffineMulCoset G` for nonempty left cosets (Section 3, p. 5):
`x₁H₁ ⊔ x₂H₂ = x₁ • ⟨x₁⁻¹ x₂, H₁, H₂⟩`. -/
theorem ofLeftCoset_sup_ofLeftCoset {G : Type*} [Group G] (x₁ x₂ : G) (H₁ H₂ : Subgroup G) :
    AffineMulCoset.ofLeftCoset x₁ H₁ ⊔ AffineMulCoset.ofLeftCoset x₂ H₂ =
      AffineMulCoset.ofLeftCoset x₁ (Subgroup.closure {x₁⁻¹ * x₂} ⊔ H₁ ⊔ H₂) := by
  let K : Subgroup G := Subgroup.closure {x₁⁻¹ * x₂} ⊔ H₁ ⊔ H₂
  have hle₁ : AffineMulCoset.ofLeftCoset x₁ H₁ ≤ AffineMulCoset.ofLeftCoset x₁ K := by
    intro z hz
    rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff] at hz ⊢
    exact Subgroup.mem_sup_left (Subgroup.mem_sup_right hz)
  have hle₂ : AffineMulCoset.ofLeftCoset x₂ H₂ ≤ AffineMulCoset.ofLeftCoset x₁ K := by
    intro z hz
    rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff] at hz ⊢
    have hx : x₁⁻¹ * x₂ ∈ K :=
      Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _)))
    have h2 : x₂⁻¹ * z ∈ K := Subgroup.mem_sup_right hz
    simpa [mul_assoc] using K.mul_mem hx h2
  refine le_antisymm (sup_le hle₁ hle₂) ?_
  intro z hz
  rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff] at hz
  have hmem : ∀ w ∈ K, x₁ * w ∈ (AffineMulCoset.ofLeftCoset x₁ H₁ ⊔
      AffineMulCoset.ofLeftCoset x₂ H₂ : AffineMulCoset G) := by
    let S : AffineMulCoset G :=
      AffineMulCoset.ofLeftCoset x₁ H₁ ⊔ AffineMulCoset.ofLeftCoset x₂ H₂
    have hx₁ : x₁ ∈ S :=
      (le_sup_left : AffineMulCoset.ofLeftCoset x₁ H₁ ≤ S) (by
        rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simp)
    have hx₂ : x₂ ∈ S :=
      (le_sup_right : AffineMulCoset.ofLeftCoset x₂ H₂ ≤ S) (by
        rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simp)
    let L : Subgroup G := S.isMulTernaryClosed_coe.rightDirectionSubgroup hx₁
    have hL_eq : ∀ w : G, w ∈ L ↔ x₁ * w ∈ S := fun w ↦
      S.isMulTernaryClosed_coe.mem_rightDirectionSubgroup_iff hx₁
    have hK_le : K ≤ L := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Subgroup.closure_le, Set.singleton_subset_iff]
        change x₁⁻¹ * x₂ ∈ L
        rw [hL_eq]; simpa using hx₂
      · intro h hh
        rw [hL_eq]
        refine (le_sup_left : AffineMulCoset.ofLeftCoset x₁ H₁ ≤ S) ?_
        rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]
        simpa using hh
      · intro h hh
        rw [hL_eq]
        have hx₂h : x₂ * h ∈ S :=
          (le_sup_right : AffineMulCoset.ofLeftCoset x₂ H₂ ≤ S) (by
            rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simpa using hh)
        have hmul : x₁ * x₂⁻¹ * (x₂ * h) ∈ S := S.mul_inv_mul_mem hx₁ hx₂ hx₂h
        simpa [mul_assoc] using hmul
    intro w hw
    exact (hL_eq w).mp (hK_le hw)
  simpa using hmem (x₁⁻¹ * z) hz

/-- In `AffineMulCoset G` for a finite group `G`, every join-irreducible element is a singleton
`{g}` and conversely, so `AffineMulCoset G` is atomistic (Section 3, p. 5). -/
theorem supIrred_cosetLattice_iff {G : Type*} [Group G] [Finite G] {C : AffineMulCoset G} :
    SupIrred C ↔ ∃ g : G, C = singletonCoset g := by
  classical
  refine ⟨fun hC ↦ ?_, ?_⟩
  · rcases eq_bot_or_exists_ofLeftCoset C with rfl | ⟨g, H, rfl⟩
    · exact (hC.ne_bot rfl).elim
    · by_cases hH : H = ⊥
      · subst hH; exact ⟨g, rfl⟩
      · exfalso
        let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
        let props : Finset (Subgroup G) := Finset.univ.filter (· < H)
        have hprops_ne : props.Nonempty :=
          ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.mpr hH⟩⟩
        obtain ⟨M, hM_mem, hM_max⟩ := props.exists_max_image (fun K ↦ Nat.card K) hprops_ne
        have hMH : M < H := (Finset.mem_filter.mp hM_mem).2
        obtain ⟨h, hhH, hhM⟩ := IsConcreteLE.exists_of_lt hMH
        let A := singletonCoset g
        let B := AffineMulCoset.ofLeftCoset (g * h) M
        have hAB : A ⊔ B = AffineMulCoset.ofLeftCoset g H := by
          dsimp [A, B]
          rw [singletonCoset_def, ofLeftCoset_sup_ofLeftCoset]
          congr 1
          have h1 : g⁻¹ * (g * h) = h := by simp
          rw [h1, sup_bot_eq]
          let L : Subgroup G := Subgroup.closure {h} ⊔ M
          have hL_le : L ≤ H := sup_le
            (by rw [Subgroup.closure_le, Set.singleton_subset_iff]; exact hhH) hMH.le
          have hML : M < L := lt_of_le_of_ne le_sup_right fun heq ↦ hhM <| by
            rw [heq]; exact Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton h))
          by_contra hne
          have hL_prop : L ∈ props := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_le.lt_of_ne hne⟩
          let _ : Fintype M := Fintype.ofFinite M
          let _ : Fintype L := Fintype.ofFinite L
          have hcard_lt : Nat.card M < Nat.card L := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            let φ : M → L := fun x ↦ ⟨x.1, hML.le x.2⟩
            have hφ_inj : Function.Injective φ := fun a b hab ↦
              Subtype.ext (congrArg (Subtype.val : L → G) hab)
            have hhL : h ∈ L :=
              Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton h))
            refine Fintype.card_lt_of_injective_of_notMem φ hφ_inj (b := ⟨h, hhL⟩) ?_
            rintro ⟨⟨x, hxM⟩, hx⟩
            have hxh : x = h := congrArg (Subtype.val : L → G) hx
            exact hhM (hxh ▸ hxM)
          exact (hM_max L hL_prop).not_gt hcard_lt
        rcases hC.2 hAB with hAC | hBC
        · have hmem_B : g * h ∈ AffineMulCoset.ofLeftCoset g H := by
            rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simpa using hhH
          have hmem_A : g * h ∈ (singletonCoset g : Set G) := by
            change g * h ∈ (A : Set G)
            rw [hAC]
            exact hmem_B
          rw [coe_singletonCoset] at hmem_A
          have h1 : g * h = g := Set.mem_singleton_iff.mp hmem_A
          have h_eq1 : h = 1 := by simpa using h1
          exact hhM (h_eq1 ▸ M.one_mem)
        · have hmem_A : g ∈ AffineMulCoset.ofLeftCoset g H := by
            rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simp
          have hmem_B : g ∈ B := hBC ▸ hmem_A
          rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff] at hmem_B
          have hinv : h⁻¹ ∈ M := by simpa [mul_assoc] using hmem_B
          exact hhM (by simpa using M.inv_mem hinv)
  · rintro ⟨g, rfl⟩; exact (isAtom_singletonCoset g).supIrred

/-- The coset lattice `AffineMulCoset G` of a finite group `G` is atomistic (Section 3, p. 5). -/
theorem isAtomistic_cosetLattice (G : Type*) [Group G] [Finite G] :
    IsAtomistic (AffineMulCoset G) :=
  (isAtomistic_iff_forall_supIrred_iff_isAtom (AffineMulCoset G)).mpr fun _ ↦
    ⟨fun hC ↦ let ⟨g, hg⟩ := supIrred_cosetLattice_iff.mp hC; hg ▸ isAtom_singletonCoset g,
      IsAtom.supIrred⟩

/-- Cardinality of `J(𝒞(G))` equals `|G|`. -/
theorem card_joinIrreds_cosetLattice (G : Type*) [Group G] [Fintype G] :
    #(joinIrreds (AffineMulCoset G)) = Fintype.card G := by
  classical
  symm
  refine Finset.card_bij (fun g _ ↦ singletonCoset g) ?_ ?_ ?_
  · intro g _; exact mem_joinIrreds.mpr (isAtom_singletonCoset g).supIrred
  · intro g₁ _ g₂ _ h
    have h1 : g₁ ∈ (singletonCoset g₂ : Set G) := h ▸ by rw [coe_singletonCoset]; rfl
    rw [coe_singletonCoset] at h1
    exact Set.mem_singleton_iff.mp h1
  · intro C hC
    obtain ⟨g, hg⟩ := supIrred_cosetLattice_iff.mp (mem_joinIrreds.mp hC)
    exact ⟨g, Finset.mem_univ g, hg.symm⟩

/-- Cardinality of `J_{gH}` in `AffineMulCoset G` equals `Nat.card H`. -/
theorem card_joinIrredsBelow_cosetLattice {G : Type*} [Group G] [Fintype G]
    (g : G) (H : Subgroup G) :
    #(joinIrredsBelow (AffineMulCoset G) (AffineMulCoset.ofLeftCoset g H)) = Nat.card H := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  symm
  rw [Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun h _ ↦ singletonCoset (g * h.1)) ?_ ?_ ?_
  · intro h _
    refine mem_joinIrredsBelow.mpr ⟨(isAtom_singletonCoset (g * h.1)).supIrred, ?_⟩
    rw [singletonCoset_le_iff, AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]
    simp
  · intro h₁ _ h₂ _ h
    have hmem : g * h₁.1 ∈ (singletonCoset (g * h₂.1) : Set G) :=
      h ▸ by rw [coe_singletonCoset]; rfl
    rw [coe_singletonCoset, Set.mem_singleton_iff] at hmem
    exact Subtype.ext (mul_left_cancel hmem)
  · intro C hC
    obtain ⟨hC_irr, hC_le⟩ := mem_joinIrredsBelow.mp hC
    obtain ⟨x, rfl⟩ := supIrred_cosetLattice_iff.mp hC_irr
    have hx : x ∈ AffineMulCoset.ofLeftCoset g H := singletonCoset_le_iff.mp hC_le
    rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff] at hx
    refine ⟨⟨g⁻¹ * x, hx⟩, Finset.mem_univ _, ?_⟩
    simp

/-- Join-irreducible ratio `[J(𝒞(G)) : J_{gH}]` equals the subgroup index `[G : H]`. -/
theorem indexJoinIrreds_cosetLattice {G : Type*} [Group G] [Fintype G]
    (g : G) (H : Subgroup G) :
    indexJoinIrreds (AffineMulCoset G) (AffineMulCoset.ofLeftCoset g H) = (H.index : ℚ) := by
  rw [indexJoinIrreds_def, card_joinIrreds_cosetLattice, card_joinIrredsBelow_cosetLattice]
  have hlag : (Nat.card H : ℚ) * (H.index : ℚ) = (Fintype.card G : ℚ) := by
    have hnat := Subgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card (α := G)] at hnat
    exact_mod_cast hnat
  have hH_pos : (Nat.card H : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne'
  rw [← hlag, mul_div_cancel_left₀ _ hH_pos]

/-- Order inclusion between left cosets based at the same element `g`. -/
@[simp]
theorem ofLeftCoset_le_ofLeftCoset_iff {G : Type*} [Group G] {g : G} {H₁ H₂ : Subgroup G} :
    AffineMulCoset.ofLeftCoset g H₁ ≤ AffineMulCoset.ofLeftCoset g H₂ ↔ H₁ ≤ H₂ := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx' : g * x ∈ AffineMulCoset.ofLeftCoset g H₂ := h (by
      rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simpa using hx)
    rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff] at hx'
    simpa using hx'
  · rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff] at hx ⊢
    exact h hx

/-- The left coset `g • ⊤` equals the top element `⊤` of `AffineMulCoset G`. -/
@[simp]
theorem ofLeftCoset_top {G : Type*} [Group G] (g : G) :
    AffineMulCoset.ofLeftCoset g (⊤ : Subgroup G) = ⊤ := by
  ext x; simp [AffineMulCoset.mem_ofLeftCoset]

/-- Order isomorphism between the upper interval `[gH, ⊤]` in `AffineMulCoset G` and the upper
interval `[H, ⊤]` in `Subgroup G`. -/
noncomputable def upperCosetOrderIsoSubgroup {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Set.Ici (AffineMulCoset.ofLeftCoset g H) ≃o Set.Ici H where
  toFun C :=
    let hg : g ∈ (C.1 : Set G) := C.2 (by
      rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simp)
    ⟨C.1.isMulTernaryClosed_coe.rightDirectionSubgroup hg, fun h hh ↦
      (C.1.isMulTernaryClosed_coe.mem_rightDirectionSubgroup_iff hg).mpr (C.2 (by
        rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simpa using hh))⟩
  invFun K := ⟨AffineMulCoset.ofLeftCoset g K.1, ofLeftCoset_le_ofLeftCoset_iff.mpr K.2⟩
  left_inv C := by
    refine Subtype.ext (SetLike.coe_injective ?_)
    have hg : g ∈ (C.1 : Set G) := C.2 (by
      rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simp)
    exact (C.1.isMulTernaryClosed_coe.eq_smul_rightDirectionSubgroup hg).symm
  right_inv K := by
    refine Subtype.ext (SetLike.coe_injective ?_)
    have hg : g ∈ ((AffineMulCoset.ofLeftCoset g K.1 : AffineMulCoset G) : Set G) := by
      rw [AffineMulCoset.coe_ofLeftCoset, mem_leftCoset_iff]; simp
    rw [Subgroup.IsMulTernaryClosed.coe_rightDirectionSubgroup _ hg,
      AffineMulCoset.coe_ofLeftCoset, inv_smul_smul]
  map_rel_iff' := by
    intro C₁ C₂
    have hg₁ : g ∈ (C₁.1 : Set G) := C₁.2 (by
      rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simp)
    have hg₂ : g ∈ (C₂.1 : Set G) := C₂.2 (by
      rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simp)
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmul : g⁻¹ * x ∈ C₁.1.isMulTernaryClosed_coe.rightDirectionSubgroup hg₁ := by
        rw [Subgroup.IsMulTernaryClosed.mem_rightDirectionSubgroup_iff]; simpa using hx
      have hmul2 : g⁻¹ * x ∈ C₂.1.isMulTernaryClosed_coe.rightDirectionSubgroup hg₂ := h hmul
      rw [Subgroup.IsMulTernaryClosed.mem_rightDirectionSubgroup_iff] at hmul2
      simpa using hmul2
    · change x ∈ C₂.1.isMulTernaryClosed_coe.rightDirectionSubgroup hg₂
      rw [Subgroup.IsMulTernaryClosed.mem_rightDirectionSubgroup_iff]
      have hmem1 : g * x ∈ C₁.1 := by
        have hx' : x ∈ C₁.1.isMulTernaryClosed_coe.rightDirectionSubgroup hg₁ := hx
        exact (C₁.1.isMulTernaryClosed_coe.mem_rightDirectionSubgroup_iff hg₁).mp hx'
      exact h hmem1

/-- Möbius value in `AffineMulCoset G` at a coset `gH` equals the subgroup lattice Möbius value
`μ(H, ⊤)`. -/
theorem mu_cosetLattice_top {G : Type*} [Group G] [Fintype G] (g : G) (H : Subgroup G) :
    IncidenceAlgebra.mu ℤ (AffineMulCoset.ofLeftCoset g H) (⊤ : AffineMulCoset G) =
      IncidenceAlgebra.mu ℤ H (⊤ : Subgroup G) := by
  classical
  let e := (upperCosetOrderIsoSubgroup g H).symm
  have hm := OrderIso.mu_map (𝕜 := ℤ) e ⟨H, (le_rfl : H ≤ H)⟩ ⟨⊤, (le_top : H ≤ ⊤)⟩
  have he_bot : e ⟨H, (le_rfl : H ≤ H)⟩ =
      ⟨AffineMulCoset.ofLeftCoset g H, (le_rfl : AffineMulCoset.ofLeftCoset g H ≤ _)⟩ := rfl
  have he_top : e ⟨⊤, (le_top : H ≤ ⊤)⟩ =
      ⟨⊤, (le_top : AffineMulCoset.ofLeftCoset g H ≤ ⊤)⟩ :=
    Subtype.ext (ofLeftCoset_top g)
  rw [he_bot, he_top] at hm
  rw [IncidenceAlgebra.mu_subtype_Ici, IncidenceAlgebra.mu_subtype_Ici] at hm
  exact hm

private lemma sigma_quotient_mk_eq {G : Type*} [Group G] {K H : Subgroup G} (hHK : K = H)
    {a g : G} (ha : g⁻¹ * a ∈ H) :
    (⟨K, (a : G ⧸ K)⟩ : Σ L : Subgroup G, G ⧸ L) = ⟨H, (g : G ⧸ H)⟩ := by
  subst hHK
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact QuotientGroup.eq.mpr (by simpa using K.inv_mem ha)

/-- Canonical bijection `(Σ H : Subgroup G, G ⧸ H) ≃ {C : AffineMulCoset G // C ≠ ⊥}` between
cosets grouped by direction subgroup and nonempty elements of `AffineMulCoset G`. -/
noncomputable def sigmaQuotientEquivCoset (G : Type*) [Group G] :
    (Σ H : Subgroup G, G ⧸ H) ≃ {C : AffineMulCoset G // C ≠ ⊥} where
  toFun p :=
    Quotient.liftOn p.2
      (fun g ↦ ⟨AffineMulCoset.ofLeftCoset g p.1, fun hbot ↦
        AffineMulCoset.notMem_bot g (hbot ▸ (by
          rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]; simp))⟩)
      (fun g₁ g₂ hr ↦ Subtype.ext (SetLike.coe_injective <| by
        rw [AffineMulCoset.coe_ofLeftCoset, AffineMulCoset.coe_ofLeftCoset,
          Subgroup.leftCoset_eq_leftCoset_iff]
        exact ⟨rfl, (QuotientGroup.leftRel_apply).mp hr⟩))
  invFun C := by
    classical
    have hne : (C.1 : Set G).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦
      C.2 (SetLike.coe_injective he)
    let g : G := hne.some
    have hg : g ∈ (C.1 : Set G) := hne.some_mem
    let H : Subgroup G := C.1.isMulTernaryClosed_coe.rightDirectionSubgroup hg
    exact ⟨H, (g : G ⧸ H)⟩
  left_inv := by
    rintro ⟨H, q⟩
    refine Quotient.inductionOn q fun g ↦ ?_
    dsimp only
    let C := AffineMulCoset.ofLeftCoset g H
    have hne : (C : Set G).Nonempty :=
      ⟨g, by rw [AffineMulCoset.coe_ofLeftCoset, mem_leftCoset_iff]; simp⟩
    let a : G := hne.some
    have ha : a ∈ (C : Set G) := hne.some_mem
    have ha_cos : g⁻¹ * a ∈ H := by
      simpa [C, AffineMulCoset.coe_ofLeftCoset, mem_leftCoset_iff] using ha
    have hHK : C.isMulTernaryClosed_coe.rightDirectionSubgroup ha = H := by
      have h1 := C.isMulTernaryClosed_coe.eq_smul_rightDirectionSubgroup ha
      have h2 : (C : Set G) = g • (H : Set G) := AffineMulCoset.coe_ofLeftCoset g H
      exact ((Subgroup.leftCoset_eq_leftCoset_iff).mp (h2.symm.trans h1)).1.symm
    exact sigma_quotient_mk_eq hHK ha_cos
  right_inv C := by
    refine Subtype.ext (SetLike.coe_injective ?_)
    dsimp only
    have hne : (C.1 : Set G).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦
      C.2 (SetLike.coe_injective he)
    exact (C.1.isMulTernaryClosed_coe.eq_smul_rightDirectionSubgroup hne.some_mem).symm

/-- Number of elements in the coset lattice `𝒞(G)` equals `1 + ∑_{H ≤ G} [G : H]`. -/
theorem card_cosetLattice_eq_one_add_sum_index (G : Type*) [Group G] [Fintype G] :
    Fintype.card (AffineMulCoset G) = 1 + ∑ H : Subgroup G, H.index := by
  classical
  have hopt : Fintype.card (AffineMulCoset G) =
      Fintype.card (Option {C : AffineMulCoset G // C ≠ ⊥}) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun C ↦ if h : C = ⊥ then none else some ⟨C, h⟩
        invFun := fun o ↦ match o with | none => ⊥ | some C => C.1
        left_inv := fun C ↦ by by_cases h : C = ⊥ <;> simp [h]
        right_inv := fun o ↦ by
          rcases o with _ | ⟨C, hC⟩
          · simp
          · simp [hC] }
  rw [hopt, Fintype.card_option, add_comm 1]
  congr 1
  rw [← Fintype.card_congr (sigmaQuotientEquivCoset G), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]

/-- Brown's combinatorial tuple correspondence (Section 3, p. 5): an `(s + 1)`-tuple
`(x₀, x₁, …, x_s)` of singletons generates `𝒞(G)` iff `(x₀⁻¹ x₁, …, x₀⁻¹ x_s)` generates `G`. -/
theorem sup_singletonCoset_eq_top_iff {G : Type*} [Group G] (s : ℕ) (f : Fin (s + 1) → G) :
    (Finset.univ.sup fun i ↦ singletonCoset (f i)) = ⊤ ↔
      Subgroup.closure (Set.range fun i : Fin s ↦ (f 0)⁻¹ * f i.succ) = ⊤ := by
  let S : AffineMulCoset G := Finset.univ.sup fun i ↦ singletonCoset (f i)
  have hf0 : f 0 ∈ (S : Set G) := by
    have hle : singletonCoset (f 0) ≤ S :=
      Finset.le_sup (f := fun i ↦ singletonCoset (f i)) (Finset.mem_univ 0)
    exact singletonCoset_le_iff.mp hle
  let H : Subgroup G := S.isMulTernaryClosed_coe.rightDirectionSubgroup hf0
  have hH_eq : H = Subgroup.closure (Set.range fun i : Fin s ↦ (f 0)⁻¹ * f i.succ) := by
    refine le_antisymm ?_ ?_
    · let K := Subgroup.closure (Set.range fun i : Fin s ↦ (f 0)⁻¹ * f i.succ)
      have hS_le : S ≤ AffineMulCoset.ofLeftCoset (f 0) K := by
        refine Finset.sup_le fun i _ ↦ ?_
        rw [singletonCoset_le_iff, AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp [K.one_mem]
        · exact Subgroup.subset_closure ⟨j, rfl⟩
      intro x hx
      change x ∈ H at hx
      rw [Subgroup.IsMulTernaryClosed.mem_rightDirectionSubgroup_iff] at hx
      have hmem := hS_le hx
      rw [AffineMulCoset.mem_ofLeftCoset, mem_leftCoset_iff] at hmem
      simpa using hmem
    · rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      change (f 0)⁻¹ * f j.succ ∈ H
      rw [Subgroup.IsMulTernaryClosed.mem_rightDirectionSubgroup_iff, mul_inv_cancel_left]
      exact singletonCoset_le_iff.mp
        (Finset.le_sup (f := fun i ↦ singletonCoset (f i)) (Finset.mem_univ j.succ))
  change S = ⊤ ↔ _
  rw [← hH_eq]
  refine ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · ext x
    simp only [Subgroup.mem_top, iff_true]
    rw [Subgroup.IsMulTernaryClosed.mem_rightDirectionSubgroup_iff]
    rw [htop]
    exact AffineMulCoset.mem_top _
  · ext x
    simp only [AffineMulCoset.mem_top, iff_true]
    have hx : (f 0)⁻¹ * x ∈ H := htop ▸ Subgroup.mem_top _
    rw [Subgroup.IsMulTernaryClosed.mem_rightDirectionSubgroup_iff, mul_inv_cancel_left] at hx
    exact hx

/-- **Brown's identity** (Section 3, Eq. (5)): `P(𝒞(G), s + 1) = P(G, s)` for all `s : ℂ`. -/
theorem probZeta_cosetLattice_succ (G : Type*) [Group G] [Fintype G] (s : ℂ) :
    probZeta (AffineMulCoset G) (s + 1) = groupProbZeta G s := by
  classical
  rw [probZeta_def, groupProbZeta_def]
  have hsum_erase :
      ∑ C ∈ Finset.univ.erase (⊥ : AffineMulCoset G),
          (IncidenceAlgebra.mu ℤ C ⊤ : ℂ) *
            (indexJoinIrreds (AffineMulCoset G) C : ℂ) ^ (-(s + 1)) =
        ∑ C : {C : AffineMulCoset G // C ≠ ⊥},
          (IncidenceAlgebra.mu ℤ C.1 ⊤ : ℂ) *
            (indexJoinIrreds (AffineMulCoset G) C.1 : ℂ) ^ (-(s + 1)) :=
    Finset.sum_subtype (Finset.univ.erase (⊥ : AffineMulCoset G))
      (p := fun C : AffineMulCoset G ↦ C ≠ ⊥)
      (fun C ↦ by simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true])
      (fun C ↦ (IncidenceAlgebra.mu ℤ C ⊤ : ℂ) *
        (indexJoinIrreds (AffineMulCoset G) C : ℂ) ^ (-(s + 1)))
  rw [hsum_erase]
  have hequiv := Fintype.sum_equiv (sigmaQuotientEquivCoset G)
    (fun p ↦ (IncidenceAlgebra.mu ℤ (sigmaQuotientEquivCoset G p).1 ⊤ : ℂ) *
      (indexJoinIrreds (AffineMulCoset G) (sigmaQuotientEquivCoset G p).1 : ℂ) ^ (-(s + 1)))
    (fun C ↦ (IncidenceAlgebra.mu ℤ C.1 ⊤ : ℂ) *
      (indexJoinIrreds (AffineMulCoset G) C.1 : ℂ) ^ (-(s + 1)))
    (fun _ ↦ rfl)
  rw [← hequiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hconst : ∀ q : G ⧸ H,
      (IncidenceAlgebra.mu ℤ (sigmaQuotientEquivCoset G ⟨H, q⟩).1 ⊤ : ℂ) *
        (indexJoinIrreds (AffineMulCoset G) (sigmaQuotientEquivCoset G ⟨H, q⟩).1 : ℂ) ^ (-(s + 1)) =
      (IncidenceAlgebra.mu ℤ H ⊤ : ℂ) * ((H.index : ℚ) : ℂ) ^ (-(s + 1)) := by
    intro q
    refine Quotient.inductionOn q fun g ↦ ?_
    change (IncidenceAlgebra.mu ℤ (AffineMulCoset.ofLeftCoset g H) ⊤ : ℂ) *
        (indexJoinIrreds (AffineMulCoset G) (AffineMulCoset.ofLeftCoset g H) : ℂ) ^ (-(s + 1)) =
      _
    rw [mu_cosetLattice_top, indexJoinIrreds_cosetLattice]
  rw [Finset.sum_congr rfl fun q _ ↦ hconst q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_idx : Fintype.card (G ⧸ H) = H.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  rw [hcard_idx]
  have hidx_ne : (H.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Subgroup.index_ne_zero : H.index ≠ 0)
  have hidx_cast : ((H.index : ℚ) : ℂ) = (H.index : ℂ) := by norm_cast
  rw [hidx_cast, ← mul_assoc, mul_comm (H.index : ℂ), mul_assoc]
  congr 1
  calc (H.index : ℂ) * (H.index : ℂ) ^ (-(s + 1))
      = (H.index : ℂ) ^ (1 : ℂ) * (H.index : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
    _ = (H.index : ℂ) ^ (1 + -(s + 1)) := (Complex.cpow_add _ _ hidx_ne).symm
    _ = (H.index : ℂ) ^ (-s) := by ring_nf

/-- **Brown's identity** (Section 3, Eq. (5)) for non-negative integers `s : ℕ`:
`P(𝒞(G), ⊤, s + 1) = P(G, s)`. -/
theorem probGenUpTo_cosetLattice_succ (G : Type*) [Group G] [Fintype G] (s : ℕ) :
    probGenUpTo (AffineMulCoset G) ⊤ (s + 1) = groupProbGen G s := by
  apply Rat.cast_injective (α := ℂ)
  rw [probGenUpTo_top_eq_probZeta (AffineMulCoset G) (Nat.succ_pos s)]
  push_cast
  rw [probZeta_cosetLattice_succ, groupProbGen_eq_groupProbZeta]

end GroupAndCosetLattice

end

end Papers.arxiv_2112_13766
