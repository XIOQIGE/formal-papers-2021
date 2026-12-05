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

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.Mobius
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2112_13766.ProbabilisticZeta

import PaperLib.Combinatorics.Enumerative.CrossCut
import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Examples: Subspace Lattices and Partition Lattices

This module formalizes Sections 4.2 and 4.3 of Besfort Shala, *"The Probabilistic Zeta Function of
a Finite Lattice"* (Rocky Mountain J. Math. 54 (5), 1511–1526, 2024; `arXiv:2112.13766`):

1. **Subspace lattice $\mathcal S(\mathbb F_q^n)$** (`Submodule F (Fin n → F)`):
   * characterization of atoms and join-irreducibles as $1$-dimensional subspaces, and atomisticity
     (`isAtom_submodule_iff_finrank_eq_one`, `supIrred_submodule_iff_isAtom`,
     `isAtomistic_submodule`);
   * join-irreducible counts `card_joinIrredsBelow_submodule` and `card_joinIrreds_submodule`;
   * Hall's Möbius formula `mu_submodule_top` proved via dual Weisner's theorem;
   * closed $q$-binomial expressions `subspaceProbZetaRatio`, `probZeta_submodule_eq_ratio`, and
     `probZeta_submodule`;
   * the $q \to 1$ Boolean specialization limit `tendsto_subspaceProbZetaRatio_one` and
     `tendsto_subspaceProbZetaRatio_one_eq`.
2. **Partition lattice $\Pi_n$** (`Finpartition (Finset.univ : Finset (Fin n))`):
   * characterization of atoms as pair partitions, join decomposition, and atomisticity
     (`isAtom_finpartition_iff`, `isAtomistic_finpartition`, `supIrred_finpartition_iff_isAtom`);
   * join-irreducible counts `card_joinIrreds_finpartition` and `card_joinIrredsBelow_finpartition`;
   * top Möbius formula `mu_top_finpartition_paper` and closed probabilistic zeta formulas
     `probZeta_finpartition` and `probZeta_finpartition_of_ne_zero`.

## Main declarations

- `subspaceProbZetaRatio`, `isAtom_submodule_iff_finrank_eq_one`, `supIrred_submodule_iff_isAtom`,
  `isAtomistic_submodule`, `card_joinIrredsBelow_submodule`, `card_joinIrreds_submodule`,
  `mu_submodule_top`, `probZeta_submodule_eq_ratio`, `probZeta_submodule`,
  `tendsto_subspaceProbZetaRatio_one`, `tendsto_subspaceProbZetaRatio_one_eq`
- `isAtom_finpartition_iff`, `isAtomistic_finpartition`, `supIrred_finpartition_iff_isAtom`,
  `finpartition_eq_sup_pairPartitions`, `card_joinIrreds_finpartition`,
  `card_joinIrredsBelow_finpartition`, `mu_top_finpartition_paper`, `probZeta_finpartition`,
  `probZeta_finpartition_of_ne_zero`

## Source correspondence

- `paper.tex`:
  - Section 4.2 (`paper.tex:173–178`), including Hall's Proposition (`paper.tex:177`):
    `isAtom_submodule_iff_finrank_eq_one`, `supIrred_submodule_iff_isAtom`,
    `isAtomistic_submodule`, `card_joinIrredsBelow_submodule`, `card_joinIrreds_submodule`,
    `mu_submodule_top`, `qBinom_eq_prod_div_prod`, `subspaceProbZetaRatio`,
    `probZeta_submodule_eq_sum_submodules`, `probZeta_submodule_eq_ratio`, `probZeta_submodule`
  - Section 4.2, Proposition (`paper.tex:181–187`):
    `tendsto_subspaceProbZetaRatio_one`, `tendsto_subspaceProbZetaRatio_one_eq`
  - Section 4.3 (`paper.tex:189–192`), including Proposition (`paper.tex:191`):
    `isAtom_finpartition_iff`, `isAtomistic_finpartition`, `supIrred_finpartition_iff_isAtom`,
    `finpartition_eq_sup_pairPartitions`, `card_joinIrreds_finpartition`,
    `card_joinIrredsBelow_finpartition`, `mu_top_finpartition_paper`, `probZeta_finpartition`,
    `probZeta_finpartition_of_ne_zero`

## Formalization Notes

None (in Section 4.3, `paper.tex:191`, the summation index is written `1 ≤ k ≤ n` under the
convention that the `k = n` term corresponding to `P = ⊥` vanishes since `|J_⊥| = 0`; in Lean,
`0 ^ (0 : ℂ) = 1`, so `probZeta_finpartition` sums over `Finset.Ico 1 n` unconditionally for all
`s : ℂ`, while `probZeta_finpartition_of_ne_zero` gives the literal `Finset.Icc 1 n` sum for
`s ≠ 0`).
-/

namespace Papers.arxiv_2112_13766

open Filter Finset
open scoped Topology

public section

/-! ### 1. Subspace Lattice of $\mathbb{F}_q^n$ (Section 4.2) -/

section SubmoduleInstances

/-- Scoped `Fintype` instance on `Submodule F V` for a finite-dimensional space over a finite
division ring, with priority lower than `SetLike.instFintype` to avoid typeclass diamonds when
`V` already carries `Fintype V`. -/
noncomputable scoped instance (priority := 50) instFintypeSubmodule (F V : Type*)
    [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Fintype (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  classical exact Fintype.ofFinite (Submodule F V)

/-- Scoped `DecidableEq` instance on `Submodule F V`. -/
noncomputable scoped instance instDecidableEqSubmodule (F V : Type*)
    [Semiring F] [AddCommMonoid V] [Module F V] :
    DecidableEq (Submodule F V) :=
  Classical.decEq _

/-- Scoped `LocallyFiniteOrder` instance on `Submodule F V` whenever `Submodule F V` is finite. -/
noncomputable scoped instance instLocallyFiniteOrderSubmodule (F V : Type*)
    [Semiring F] [AddCommMonoid V] [Module F V] [Fintype (Submodule F V)] :
    LocallyFiniteOrder (Submodule F V) := by
  let _ : DecidableRel ((· ≤ ·) : Submodule F V → Submodule F V → Prop) := Classical.decRel _
  let _ : DecidableRel ((· < ·) : Submodule F V → Submodule F V → Prop) := Classical.decRel _
  exact Fintype.toLocallyFiniteOrder

end SubmoduleInstances

section SubspaceAtoms

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A subspace `W : Submodule F V` is an atom of the subspace lattice if and only if
`Module.finrank F W = 1`. -/
theorem isAtom_submodule_iff_finrank_eq_one (W : Submodule F V) :
    IsAtom W ↔ Module.finrank F W = 1 := by
  refine ⟨fun hW ↦ ?_, fun hdim ↦ ?_⟩
  · have hne : W ≠ ⊥ := hW.1
    obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hne
    have hspan_ne : F ∙ v ≠ ⊥ := fun hbot ↦ hv0 (Submodule.span_singleton_eq_bot.mp hbot)
    have hspan_le : F ∙ v ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)
    have heq : F ∙ v = W := (hW.le_iff.mp hspan_le).resolve_left hspan_ne
    rw [← heq]
    exact finrank_span_singleton hv0
  · have : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F W)
    refine ⟨fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega, fun U hUW ↦ ?_⟩
    have : FiniteDimensional F U :=
      Module.Finite.of_injective (Submodule.inclusion hUW.le) (Submodule.inclusion_injective hUW.le)
    have hlt : Module.finrank F U < Module.finrank F W := Submodule.finrank_lt_finrank_of_lt hUW
    have hU0 : Module.finrank F U = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hU0

/-- In the subspace lattice `Submodule F V` over any division ring `F`, join-irreducible elements
are precisely the atoms (Section 4.2, `paper.tex:175`). -/
theorem supIrred_submodule_iff_isAtom (W : Submodule F V) :
    SupIrred W ↔ IsAtom W := by
  refine ⟨fun hW ↦ ?_, IsAtom.supIrred⟩
  have hne : W ≠ ⊥ := hW.ne_bot
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hne
  let A : Submodule F V := F ∙ v
  have hAW : A ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)
  by_cases hA_eq : A = W
  · rw [isAtom_submodule_iff_finrank_eq_one, ← hA_eq]
    exact finrank_span_singleton hv0
  · exfalso
    let A' : Submodule F W := A.comap W.subtype
    have hA'_ne_bot : A' ≠ ⊥ := by
      intro hbot
      have hvA' : (⟨v, hvW⟩ : W) ∈ A' := Submodule.mem_span_singleton_self v
      rw [hbot, Submodule.mem_bot] at hvA'
      exact hv0 (congrArg Subtype.val hvA')
    obtain ⟨B', hcompl⟩ := Submodule.exists_isCompl A'
    let B : Submodule F V := B'.map W.subtype
    have hAB : A ⊔ B = W := by
      have hA_map : A'.map W.subtype = A := by
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr hAW]
      rw [← hA_map, ← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_top,
        Submodule.range_subtype]
    rcases hW.2 hAB with hAW_eq | hBW_eq
    · exact hA_eq hAW_eq
    · have hB'_top : B' = ⊤ := by
        apply Submodule.map_injective_of_injective W.injective_subtype
        rw [Submodule.map_top, Submodule.range_subtype]
        exact hBW_eq
      have hA'_bot : A' = ⊥ := by
        have hinf := hcompl.inf_eq_bot
        rwa [hB'_top, inf_top_eq] at hinf
      exact hA'_ne_bot hA'_bot

/-- A subspace `W : Submodule F V` is join-irreducible if and only if `Module.finrank F W = 1`. -/
theorem supIrred_submodule_iff_finrank_eq_one (W : Submodule F V) :
    SupIrred W ↔ Module.finrank F W = 1 :=
  (supIrred_submodule_iff_isAtom W).trans (isAtom_submodule_iff_finrank_eq_one W)

/-- The subspace lattice `Submodule F V` is atomistic (Section 4.2, `paper.tex:175`). -/
theorem isAtomistic_submodule : IsAtomistic (Submodule F V) := by
  refine ⟨fun W ↦ ?_⟩
  let S : Set (Submodule F V) := {A : Submodule F V | IsAtom A ∧ A ≤ W}
  refine ⟨S, ⟨fun _ hA ↦ hA.2, fun U hU ↦ ?_⟩, fun _ hA ↦ hA.1⟩
  intro v hvW
  rcases eq_or_ne v 0 with rfl | hv0
  · exact U.zero_mem
  · have hspan_atom : IsAtom (F ∙ v) :=
      (isAtom_submodule_iff_finrank_eq_one (F ∙ v)).mpr (finrank_span_singleton hv0)
    have hspan_le : F ∙ v ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)
    exact hU ⟨hspan_atom, hspan_le⟩ (Submodule.mem_span_singleton_self v)

end SubspaceAtoms

section SubspaceCounting

/-- The number of join-irreducible subspaces `≤ W` equals the Gaussian binomial coefficient
`qBinom (Fintype.card F) (Module.finrank F W) 1` (Section 4.2, `paper.tex:177`). -/
theorem card_joinIrredsBelow_submodule {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype (Submodule F V)]
    (W : Submodule F V) :
    #(joinIrredsBelow (Submodule F V) W) = qBinom (Fintype.card F) (Module.finrank F W) 1 := by
  classical
  have hbij : #(joinIrredsBelow (Submodule F V) W) =
      Nat.card {U : Submodule F V // U ≤ W ∧ Module.finrank F U = 1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext U
    simp only [mem_joinIrredsBelow, supIrred_submodule_iff_finrank_eq_one,
      Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [hbij, Submodule.natCard_le_and_finrank_eq W 1, Nat.card_eq_fintype_card]

/-- Geometric-sum product identity for `joinIrredsBelow` in `Submodule F V`:
`#(joinIrredsBelow (Submodule F V) W) * (|F| - 1) = |F| ^ dim W - 1` (`paper.tex:177`). -/
theorem card_joinIrredsBelow_submodule_mul_sub_one {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype (Submodule F V)]
    (W : Submodule F V) :
    #(joinIrredsBelow (Submodule F V) W) * (Fintype.card F - 1) =
      Fintype.card F ^ Module.finrank F W - 1 := by
  rw [card_joinIrredsBelow_submodule, qBinom_one_right_mul_sub_one]

/-- The total number of join-irreducible elements in `Submodule F (Fin n → F)` equals
`qBinom (Fintype.card F) n 1` (Section 4.2, `paper.tex:175`). -/
theorem card_joinIrreds_submodule (F : Type*) [DivisionRing F] [Fintype F] (n : ℕ) :
    #(joinIrreds (Submodule F (Fin n → F))) = qBinom (Fintype.card F) n 1 := by
  rw [← joinIrredsBelow_top, card_joinIrredsBelow_submodule, finrank_top,
    Module.finrank_fin_fun]

/-- Geometric-sum product identity for `joinIrreds (Submodule F (Fin n → F))`:
`#(joinIrreds (Submodule F (Fin n → F))) * (|F| - 1) = |F| ^ n - 1` (`paper.tex:175`). -/
theorem card_joinIrreds_submodule_mul_sub_one (F : Type*) [DivisionRing F] [Fintype F] (n : ℕ) :
    #(joinIrreds (Submodule F (Fin n → F))) * (Fintype.card F - 1) = Fintype.card F ^ n - 1 := by
  rw [card_joinIrreds_submodule, qBinom_one_right_mul_sub_one]

/-- Exact formula for `[J : J_V]` in `Submodule F (Fin n → F)` (`paper.tex:175, 177`). -/
theorem indexJoinIrreds_submodule {F : Type*} [DivisionRing F] [Fintype F] {n : ℕ}
    (V : Submodule F (Fin n → F)) :
    indexJoinIrreds (Submodule F (Fin n → F)) V =
      ((Fintype.card F : ℚ) ^ n - 1) / ((Fintype.card F : ℚ) ^ Module.finrank F V - 1) := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hqm1_pos : (0 : ℚ) < (Fintype.card F : ℚ) - 1 := by
    have : (1 : ℚ) < Fintype.card F := by exact_mod_cast hq1
    linarith
  have hJ : (#(joinIrreds (Submodule F (Fin n → F))) : ℚ) * ((Fintype.card F : ℚ) - 1) =
      (Fintype.card F : ℚ) ^ n - 1 := by
    have hnat := card_joinIrreds_submodule_mul_sub_one F n
    have h1 : 1 ≤ Fintype.card F := hq1.le
    have hpow : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow n _ h1
    have hq : ((#(joinIrreds (Submodule F (Fin n → F))) * (Fintype.card F - 1) : ℕ) : ℚ) =
        ((Fintype.card F ^ n - 1 : ℕ) : ℚ) := congrArg Nat.cast hnat
    push_cast [h1, hpow] at hq
    exact hq
  have hJV : (#(joinIrredsBelow (Submodule F (Fin n → F)) V) : ℚ) *
      ((Fintype.card F : ℚ) - 1) = (Fintype.card F : ℚ) ^ Module.finrank F V - 1 := by
    have hnat := card_joinIrredsBelow_submodule_mul_sub_one V
    have h1 : 1 ≤ Fintype.card F := hq1.le
    have hpow : 1 ≤ Fintype.card F ^ Module.finrank F V := Nat.one_le_pow _ _ h1
    have hq : ((#(joinIrredsBelow (Submodule F (Fin n → F)) V) *
        (Fintype.card F - 1) : ℕ) : ℚ) =
        ((Fintype.card F ^ Module.finrank F V - 1 : ℕ) : ℚ) := congrArg Nat.cast hnat
    push_cast [h1, hpow] at hq
    exact hq
  have hJ_eq : (#(joinIrreds (Submodule F (Fin n → F))) : ℚ) =
      ((Fintype.card F : ℚ) ^ n - 1) / ((Fintype.card F : ℚ) - 1) :=
    eq_div_of_mul_eq hqm1_pos.ne' hJ
  have hJV_eq : (#(joinIrredsBelow (Submodule F (Fin n → F)) V) : ℚ) =
      ((Fintype.card F : ℚ) ^ Module.finrank F V - 1) / ((Fintype.card F : ℚ) - 1) :=
    eq_div_of_mul_eq hqm1_pos.ne' hJV
  rw [indexJoinIrreds_def, hJ_eq, hJV_eq, div_div_div_cancel_right₀ hqm1_pos.ne']

end SubspaceCounting

section HallMobius

private lemma mu_submodule_top_aux {F E : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] [Fintype E]
    (m : ℕ) :
    ∀ V : Submodule F E, Module.finrank F E - Module.finrank F V = m →
      IncidenceAlgebra.mu ℤ V (⊤ : Submodule F E) =
        (-1 : ℤ) ^ m * (Fintype.card F : ℤ) ^ (m.choose 2) := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V hm
    have hV_le : Module.finrank F V ≤ Module.finrank F E := Submodule.finrank_le V
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := by omega
      have hV_top : V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      subst hV_top
      simp
    · have hV_lt : V < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, finrank_top] at hm; omega
      have hcov : V ⋖ (⊤ : Submodule F E) := by
        refine ⟨hV_lt, fun X hVX hXT ↦ ?_⟩
        have h1 := Submodule.finrank_lt_finrank_of_lt hVX
        have h2 := Submodule.finrank_lt_finrank_of_lt hXT
        rw [finrank_top] at h2
        omega
      rw [mu_top_of_isCoatom (covBy_top_iff.mp hcov)]
      simp
    · obtain ⟨H, hdimH, hHV⟩ :=
        Submodule.exists_finrank_eq_add_and_inf_eq V V le_rfl (d := m - 1) (by omega)
      have hVH : V ≤ H := inf_eq_right.mp hHV
      have hdimH_eq : Module.finrank F H = Module.finrank F E - 1 := by omega
      have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, finrank_top] at hdimH_eq; omega
      have hweisner :=
        IncidenceAlgebra.sum_Icc_filter_inf_eq_mu_eq_zero (𝕜 := ℤ) (u := V) hH_lt
      let S : Finset (Submodule F E) := (Finset.Icc V ⊤).filter (fun X ↦ X ⊓ H = V)
      have hVS : V ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_top⟩,
        inf_eq_left.mpr hVH⟩
      change ∑ X ∈ S, IncidenceAlgebra.mu ℤ X (⊤ : Submodule F E) = 0 at hweisner
      rw [← Finset.add_sum_erase S (fun X ↦ IncidenceAlgebra.mu ℤ X (⊤ : Submodule F E)) hVS]
        at hweisner
      have hS_erase : S.erase V =
          Finset.univ.filter (fun X : Submodule F E ↦
            V ≤ X ∧ ¬ X ≤ H ∧ Module.finrank F X = Module.finrank F V + 1) := by
        ext X
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ,
          true_and, le_top, and_true]
        refine ⟨fun ⟨hXV, hVX, hXH⟩ ↦ ?_, fun ⟨hVX, hnotXH, hdimX⟩ ↦ ?_⟩
        · have hnotXH : ¬ X ≤ H := fun hle ↦ hXV (hXH.symm.trans (inf_eq_left.mpr hle)).symm
          have hH_lt_sup : H < X ⊔ H := lt_of_le_of_ne le_sup_right fun heq ↦
            hnotXH (le_sup_left.trans heq.symm.le)
          have hdim_sup : Module.finrank F ↥(X ⊔ H) = Module.finrank F E := by
            have h1 := Submodule.finrank_lt_finrank_of_lt hH_lt_sup
            have h2 := Submodule.finrank_le (X ⊔ H)
            omega
          have hdim_eq := Submodule.finrank_sup_add_finrank_inf_eq X H
          rw [hdim_sup, hXH, hdimH_eq] at hdim_eq
          exact ⟨hVX, hnotXH, by omega⟩
        · have hne : X ≠ V := fun heq ↦ by rw [heq] at hdimX; omega
          refine ⟨hne, hVX, ?_⟩
          have hV_inf : V ≤ X ⊓ H := le_inf hVX hVH
          have hinf_lt : X ⊓ H < X := lt_of_le_of_ne inf_le_left fun heq ↦
            hnotXH (heq ▸ inf_le_right)
          have hinf_dim_lt := Submodule.finrank_lt_finrank_of_lt hinf_lt
          have hinf_dim_le := Submodule.finrank_mono hV_inf
          have hinf_dim : Module.finrank F ↥(X ⊓ H) = Module.finrank F V := by omega
          exact (Submodule.eq_of_le_of_finrank_eq hV_inf hinf_dim.symm).symm
      have hterm : ∀ X ∈ S.erase V,
          IncidenceAlgebra.mu ℤ X (⊤ : Submodule F E) =
            (-1 : ℤ) ^ (m - 1) * (Fintype.card F : ℤ) ^ ((m - 1).choose 2) := by
        intro X hX
        rw [hS_erase, Finset.mem_filter] at hX
        have hm1 : Module.finrank F E - Module.finrank F X = m - 1 := by omega
        exact ih (m - 1) (by omega) X hm1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hweisner
      have hcard_erase : #(S.erase V) = Fintype.card F ^ (m - 1) := by
        let A := Finset.univ.filter (fun X : Submodule F E ↦
          V ≤ X ∧ X ≤ (⊤ : Submodule F E) ∧ Module.finrank F X = Module.finrank F V + 1)
        let B := Finset.univ.filter (fun X : Submodule F E ↦
          V ≤ X ∧ X ≤ H ∧ Module.finrank F X = Module.finrank F V + 1)
        have hBA : B ⊆ A := fun X hX ↦ by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
          exact ⟨hX.1, le_top, hX.2.2⟩
        have hsdiff : A \ B = S.erase V := by
          rw [hS_erase]
          ext X
          simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, le_top]
          tauto
        have hA : #A = qBinom (Fintype.card F) m 1 := by
          dsimp only [A]
          rw [Submodule.card_le_and_le_and_finrank_eq (le_top : V ≤ ⊤) 1, finrank_top, hm]
        have hB : #B = qBinom (Fintype.card F) (m - 1) 1 := by
          dsimp only [B]
          have hdim_sub : Module.finrank F H - Module.finrank F V = m - 1 := by omega
          rw [Submodule.card_le_and_le_and_finrank_eq hVH 1, hdim_sub]
        have hdiff_q : qBinom (Fintype.card F) m 1 - qBinom (Fintype.card F) (m - 1) 1 =
            Fintype.card F ^ (m - 1) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          rw [qBinom_one_right, qBinom_one_right]
          conv_lhs =>
            lhs
            rw [hm_eq, Finset.sum_range_succ]
          rw [Nat.add_sub_cancel_left]
        rw [← hsdiff, Finset.card_sdiff_of_subset hBA, hA, hB, hdiff_q]
      rw [hcard_erase] at hweisner
      have hmu_neg : IncidenceAlgebra.mu ℤ V (⊤ : Submodule F E) =
          -((Fintype.card F ^ (m - 1) : ℕ) : ℤ) *
            ((-1 : ℤ) ^ (m - 1) * (Fintype.card F : ℤ) ^ ((m - 1).choose 2)) := by
        linarith
      have hch : m.choose 2 = (m - 1) + (m - 1).choose 2 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      have hpow_neg1 : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m - 1) * (-1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, pow_succ]
      rw [hmu_neg, Nat.cast_pow, hch, pow_add, hpow_neg1]
      ring

/-- **Hall's Proposition** (`paper.tex:177`): for any subspace `V ≤ F^n`, the Möbius number
`μ(V, F^n)` in the subspace lattice equals `(-1)^(n - dim V) * |F|^((n - dim V).choose 2)`. -/
theorem mu_submodule_top {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (V : Submodule F (Fin n → F)) :
    IncidenceAlgebra.mu ℤ V (⊤ : Submodule F (Fin n → F)) =
      (-1 : ℤ) ^ (n - Module.finrank F V) *
        (Fintype.card F : ℤ) ^ ((n - Module.finrank F V).choose 2) := by
  simpa only [Module.finrank_fin_fun] using
    mu_submodule_top_aux (Module.finrank F (Fin n → F) - Module.finrank F V) V rfl

end HallMobius

section SubspaceProbZeta

/-- Explicit fraction formula for Gaussian $q$-binomial coefficients over any field $K$ when
$q^i \ne 1$ for $1 \le i \le k$ (`paper.tex:177`, Stanley Chap. 1 Sect. 7):
$\binom{n}{k}_q = \frac{\prod_{i=0}^{k-1}(1 - q^{n-i})}{\prod_{i=0}^{k-1}(1 - q^{i+1})}$. -/
theorem qBinom_eq_prod_div_prod {K : Type*} [Field K] (q : K) {n k : ℕ} (hk : k ≤ n)
    (hq : ∀ i ∈ Finset.Icc 1 k, q ^ i ≠ 1) :
    qBinom q n k =
      (∏ i ∈ Finset.range k, (1 - q ^ (n - i))) /
        (∏ i ∈ Finset.range k, (1 - q ^ (i + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hq_k : ∀ i ∈ Finset.Icc 1 k, q ^ i ≠ 1 := fun i hi ↦
      hq i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans
        (Nat.le_succ k)⟩)
    have ih_eq := ih hk_le hq_k
    have hstep := qBinom_mul_pow_sub_one_ring q n k
    have hne : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq (k + 1)
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩)))
    have hstep' : qBinom q n (k + 1) * (1 - q ^ (k + 1)) =
        qBinom q n k * (1 - q ^ (n - k)) := by
      calc qBinom q n (k + 1) * (1 - q ^ (k + 1))
          = -(qBinom q n (k + 1) * (q ^ (k + 1) - 1)) := by ring
        _ = -(qBinom q n k * (q ^ (n - k) - 1)) := congrArg Neg.neg hstep
        _ = qBinom q n k * (1 - q ^ (n - k)) := by ring
    have hprod_ne : ∏ i ∈ Finset.range k, (1 - q ^ (i + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        sub_ne_zero.mpr (Ne.symm (hq (i + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos i,
          by rw [Finset.mem_range] at hi; omega⟩)))
    rw [Finset.prod_range_succ, Finset.prod_range_succ, eq_div_iff (mul_ne_zero hprod_ne hne)]
    calc qBinom q n (k + 1) * ((∏ i ∈ Finset.range k, (1 - q ^ (i + 1))) * (1 - q ^ (k + 1)))
        = (qBinom q n (k + 1) * (1 - q ^ (k + 1))) * ∏ i ∈ Finset.range k, (1 - q ^ (i + 1)) :=
          by ring
      _ = (qBinom q n k * (1 - q ^ (n - k))) * ∏ i ∈ Finset.range k, (1 - q ^ (i + 1)) := by
          rw [hstep']
      _ = ((qBinom q n k * ∏ i ∈ Finset.range k, (1 - q ^ (i + 1))) * (1 - q ^ (n - k))) := by
          ring
      _ = (∏ i ∈ Finset.range k, (1 - q ^ (n - i))) * (1 - q ^ (n - k)) := by
          rw [ih_eq, div_mul_cancel₀ _ hprod_ne]

/-- Continuous rational-in-`q` expression for `P(S(F_q^n), s)` used to take the `q → 1` limit
(Section 4.2, `paper.tex:177, 181–187`):
`∑ k ∈ Icc 1 n, (-1)^(n - k) * qBinom q n k * q^((n - k).choose 2) * ((q^k - 1) / (q^n - 1))^s`. -/
noncomputable def subspaceProbZetaRatio (n : ℕ) (q : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n,
    (-1 : ℂ) ^ (n - k) * (qBinom q n k : ℂ) * (q : ℂ) ^ ((n - k).choose 2) *
      (((q ^ k - 1) / (q ^ n - 1) : ℝ) : ℂ) ^ s

/-- Definitional unfolding of `subspaceProbZetaRatio`. -/
theorem subspaceProbZetaRatio_def (n : ℕ) (q : ℝ) (s : ℂ) :
    subspaceProbZetaRatio n q s =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (n - k) * (qBinom q n k : ℂ) * (q : ℂ) ^ ((n - k).choose 2) *
          (((q ^ k - 1) / (q ^ n - 1) : ℝ) : ℂ) ^ s := by
  rfl

private lemma cpow_neg_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((b / a : ℝ) : ℂ) ^ (-s) = ((a / b : ℝ) : ℂ) ^ s := by
  have hdiv : ((b / a : ℝ) : ℂ) = (((a / b : ℝ) : ℂ))⁻¹ := by
    push_cast
    rw [inv_div]
  rw [hdiv, Complex.inv_cpow_ofReal_nonneg (div_nonneg ha.le hb.le), Complex.cpow_neg, inv_inv]

private lemma cpow_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = (b : ℂ) ^ (-s) * (a : ℂ) ^ s := by
  push_cast
  rw [Complex.div_cpow_ofReal_nonneg ha.le hb.le, div_eq_mul_inv, Complex.cpow_neg, mul_comm]

/-- First display of `paper.tex:177`: sum over nonzero subspaces `0 ≠ V ≤ F_q^n` for `1 ≤ n`. -/
theorem probZeta_submodule_eq_sum_submodules {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) (s : ℂ) :
    probZeta (Submodule F (Fin n → F)) s =
      ((Fintype.card F : ℂ) ^ n - 1) ^ (-s) *
        ∑ V ∈ (Finset.univ : Finset (Submodule F (Fin n → F))).erase ⊥,
          (-1 : ℂ) ^ (n - Module.finrank F V) *
            (Fintype.card F : ℂ) ^ ((n - Module.finrank F V).choose 2) *
            ((Fintype.card F : ℂ) ^ Module.finrank F V - 1) ^ s := by
  classical
  let q : ℕ := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by
    have : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ (by exact_mod_cast hq1) (by omega)
    linarith
  rw [probZeta_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  have hV_ne : V ≠ ⊥ := (Finset.mem_erase.mp hV).1
  have hdim_pos : 0 < Module.finrank F V :=
    Nat.pos_of_ne_zero fun h0 ↦ hV_ne (Submodule.finrank_eq_zero.mp h0)
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ Module.finrank F V - 1 := by
    have : (1 : ℝ) < (q : ℝ) ^ Module.finrank F V :=
      one_lt_pow₀ (by exact_mod_cast hq1) hdim_pos.ne'
    linarith
  have hidx : (indexJoinIrreds (Submodule F (Fin n → F)) V : ℂ) =
      (((q : ℝ) ^ n - 1) / ((q : ℝ) ^ Module.finrank F V - 1) : ℝ) := by
    rw [indexJoinIrreds_submodule V]
    push_cast
    rfl
  rw [mu_submodule_top V, hidx, cpow_neg_div_of_pos hqk_pos hqn_pos,
    cpow_div_of_pos hqk_pos hqn_pos]
  push_cast
  ring

/-- Closed ratio formula for `probZeta (Submodule F (Fin n → F)) s` (`paper.tex:177`), valid for
`1 ≤ n`. -/
theorem probZeta_submodule_eq_ratio {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) (s : ℂ) :
    probZeta (Submodule F (Fin n → F)) s =
      subspaceProbZetaRatio n (Fintype.card F : ℝ) s := by
  classical
  let q : ℕ := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by
    have : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ (by exact_mod_cast hq1) (by omega)
    linarith
  rw [probZeta_def, subspaceProbZetaRatio_def]
  have hmaps : ∀ V ∈ (Finset.univ : Finset (Submodule F (Fin n → F))).erase ⊥,
      Module.finrank F V ∈ Finset.Icc 1 n := by
    intro V hV
    have hV_ne : V ≠ ⊥ := (Finset.mem_erase.mp hV).1
    have h1 : 1 ≤ Module.finrank F V :=
      Nat.pos_of_ne_zero fun h0 ↦ hV_ne (Submodule.finrank_eq_zero.mp h0)
    have h2 : Module.finrank F V ≤ n := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le V
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k - 1 := by
    have : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ (by exact_mod_cast hq1) (by omega)
    linarith
  have hterm : ∀ V ∈ ((Finset.univ : Finset (Submodule F (Fin n → F))).erase ⊥).filter
      (fun V : Submodule F (Fin n → F) ↦ Module.finrank F V = k),
      (IncidenceAlgebra.mu ℤ V (⊤ : Submodule F (Fin n → F)) : ℂ) *
        (indexJoinIrreds (Submodule F (Fin n → F)) V : ℂ) ^ (-s) =
      (-1 : ℂ) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) *
        ((((q : ℝ) ^ k - 1) / ((q : ℝ) ^ n - 1) : ℝ) : ℂ) ^ s := by
    intro V hV
    rw [Finset.mem_filter] at hV
    have hdim : Module.finrank F V = k := hV.2
    have hidx : (indexJoinIrreds (Submodule F (Fin n → F)) V : ℂ) =
        (((q : ℝ) ^ n - 1) / ((q : ℝ) ^ k - 1) : ℝ) := by
      rw [indexJoinIrreds_submodule V, hdim]
      push_cast
      rfl
    rw [mu_submodule_top V, hdim, hidx, cpow_neg_div_of_pos hqk_pos hqn_pos]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : #(((Finset.univ : Finset (Submodule F (Fin n → F))).erase ⊥).filter
      (fun V : Submodule F (Fin n → F) ↦ Module.finrank F V = k)) = qBinom q n k := by
    have hfilt : ((Finset.univ : Finset (Submodule F (Fin n → F))).erase ⊥).filter
        (fun V : Submodule F (Fin n → F) ↦ Module.finrank F V = k) =
        Finset.univ.filter (fun V : Submodule F (Fin n → F) ↦ Module.finrank F V = k) := by
      ext V
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hbot ↦ ?_, h⟩⟩
      rw [hbot, finrank_bot] at h
      omega
    rw [hfilt, Submodule.card_finrank_eq, Module.finrank_fin_fun]
  have hqbinom_cast : ((qBinom q n k : ℕ) : ℂ) = qBinom ((q : ℝ) : ℂ) n k := by
    rw [Complex.ofReal_natCast]
    simpa using (Nat.castRingHom ℂ).map_qBinom q n k
  rw [hcard, hqbinom_cast]
  dsimp only [q]
  simp only [Complex.ofReal_natCast]
  ring

/-- Second display of `paper.tex:177`: factored `q`-binomial sum for `probZeta` on
`Submodule F (Fin n → F)` when `1 ≤ n`. -/
theorem probZeta_submodule {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) (s : ℂ) :
    probZeta (Submodule F (Fin n → F)) s =
      ((Fintype.card F : ℂ) ^ n - 1) ^ (-s) *
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (n - k) * qBinom (Fintype.card F : ℂ) n k *
            (Fintype.card F : ℂ) ^ ((n - k).choose 2) *
            ((Fintype.card F : ℂ) ^ k - 1) ^ s := by
  let q : ℕ := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by
    have : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ (by exact_mod_cast hq1) (by omega)
    linarith
  rw [probZeta_submodule_eq_ratio hn, subspaceProbZetaRatio_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k - 1 := by
    have : (1 : ℝ) < (q : ℝ) ^ k := one_lt_pow₀ (by exact_mod_cast hq1) (by omega)
    linarith
  rw [cpow_div_of_pos hqk_pos hqn_pos]
  push_cast
  ring

end SubspaceProbZeta

section BooleanLimit

private lemma supIrred_finset_iff {α : Type*} [DecidableEq α] {A : Finset α} :
    SupIrred A ↔ ∃ x : α, A = {x} := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA.ne_bot
    obtain ⟨x, hx⟩ := hne
    have hunion : ({x} : Finset α) ⊔ (A.erase x) = A := by
      ext y
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun hy ↦ hy.elim (fun h ↦ h ▸ hx) And.right,
        fun hy ↦ if hyx : y = x then Or.inl hyx else Or.inr ⟨hyx, hy⟩⟩
    rcases hA.2 hunion with hsing | herase
    · exact ⟨x, hsing.symm⟩
    · exfalso
      rw [← herase] at hx
      exact Finset.notMem_erase x A hx
  · rintro ⟨x, rfl⟩
    refine supIrred_iff_ne_bot_and_forall.mpr ⟨Finset.singleton_ne_empty x, fun {B C} hBC ↦ ?_⟩
    have hx : x ∈ B ⊔ C := hBC ▸ Finset.mem_singleton_self x
    change x ∈ B ∪ C at hx
    rw [Finset.mem_union] at hx
    rcases hx with hxB | hxC
    · left
      exact Finset.Subset.antisymm (hBC ▸ le_sup_left)
        (Finset.singleton_subset_iff.mpr hxB)
    · right
      exact Finset.Subset.antisymm (hBC ▸ le_sup_right)
        (Finset.singleton_subset_iff.mpr hxC)

private lemma card_joinIrreds_finset (n : ℕ) :
    #(joinIrreds (Finset (Fin n))) = n := by
  classical
  symm
  conv_lhs => rw [← Finset.card_fin n]
  refine Finset.card_bij (fun i _ ↦ ({i} : Finset (Fin n))) ?_ ?_ ?_
  · intro i _; exact mem_joinIrreds.mpr (supIrred_finset_iff.mpr ⟨i, rfl⟩)
  · intro i _ j _ h; exact Finset.singleton_injective h
  · intro A hA
    obtain ⟨i, rfl⟩ := supIrred_finset_iff.mp (mem_joinIrreds.mp hA)
    exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma card_joinIrredsBelow_finset {n : ℕ} (A : Finset (Fin n)) :
    #(joinIrredsBelow (Finset (Fin n)) A) = #A := by
  classical
  symm
  refine Finset.card_bij (fun i _ ↦ ({i} : Finset (Fin n))) ?_ ?_ ?_
  · intro i hi
    exact mem_joinIrredsBelow.mpr ⟨supIrred_finset_iff.mpr ⟨i, rfl⟩,
      Finset.singleton_subset_iff.mpr hi⟩
  · intro i _ j _ h; exact Finset.singleton_injective h
  · intro B hB
    obtain ⟨hB_irr, hB_le⟩ := mem_joinIrredsBelow.mp hB
    obtain ⟨i, rfl⟩ := supIrred_finset_iff.mp hB_irr
    exact ⟨i, Finset.singleton_subset_iff.mp hB_le, rfl⟩

private lemma probZeta_finset_eq {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    probZeta (Finset (Fin n)) s =
      ((-1 : ℂ) ^ n / (n : ℂ) ^ s) *
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * (k : ℂ) ^ s := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [probZeta_def]
  have hmaps : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))).erase ⊥,
      #A ∈ Finset.Icc 1 n := by
    intro A hA
    have hA_ne : A ≠ ⊥ := (Finset.mem_erase.mp hA).1
    have h1 : 1 ≤ #A := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA_ne)
    have h2 : #A ≤ n := by simpa using Finset.card_le_univ A
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hterm : ∀ A ∈ ((Finset.univ : Finset (Finset (Fin n))).erase ⊥).filter
      (fun A ↦ #A = k),
      (IncidenceAlgebra.mu ℤ A (⊤ : Finset (Fin n)) : ℂ) *
        (indexJoinIrreds (Finset (Fin n)) A : ℂ) ^ (-s) =
      (-1 : ℂ) ^ (n - k) * ((k : ℂ) ^ s / (n : ℂ) ^ s) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    have hcardA : #A = k := hA.2
    have hmu : IncidenceAlgebra.mu ℤ A (⊤ : Finset (Fin n)) = (-1 : ℤ) ^ (n - k) := by
      have hm := IncidenceAlgebra.mu_finset_of_subset (𝕜 := ℤ) (s := A) (t := Finset.univ)
        (Finset.subset_univ A)
      simpa only [Finset.top_eq_univ, Finset.card_univ, Fintype.card_fin, hcardA] using hm
    have hidx : (indexJoinIrreds (Finset (Fin n)) A : ℂ) = (((n : ℝ) / (k : ℝ) : ℝ) : ℂ) := by
      rw [indexJoinIrreds_def, card_joinIrreds_finset, card_joinIrredsBelow_finset, hcardA]
      push_cast
      rfl
    rw [hmu, hidx, cpow_neg_div_of_pos hk_pos hn_pos, cpow_div_of_pos hk_pos hn_pos]
    push_cast
    rw [Complex.cpow_neg, div_eq_mul_inv, mul_comm ((k : ℂ) ^ s)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_filt : #(((Finset.univ : Finset (Finset (Fin n))).erase ⊥).filter
      (fun A ↦ #A = k)) = n.choose k := by
    have heq : ((Finset.univ : Finset (Finset (Fin n))).erase ⊥).filter (fun A ↦ #A = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
        Finset.mem_powersetCard, Finset.subset_univ]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hbot ↦ by simp [hbot] at h; omega, h⟩⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsign : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
    calc (-1 : ℂ) ^ (n - k)
        = (-1 : ℂ) ^ (n - k) * ((-1 : ℂ) ^ 2) ^ k := by norm_num
      _ = (-1 : ℂ) ^ (n - k + k) * (-1 : ℂ) ^ k := by rw [← pow_mul, two_mul, pow_add]; ring
      _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by rw [Nat.sub_add_cancel hkn]
  rw [hcard_filt, hsign]
  ring

private lemma tendsto_finset_sum_aux {α ι β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {a : ι → β}
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Continuity of `q ↦ qBinom q n k` on `ℝ`, yielding `lim_{q → 1} qBinom q n k = n.choose k`
(Section 4.2, `paper.tex:186`). -/
theorem tendsto_qBinom_one (n k : ℕ) :
    Tendsto (fun q : ℝ ↦ qBinom q n k) (𝓝 1) (𝓝 (n.choose k : ℝ)) := by
  have hcont : ∀ m l : ℕ, Continuous (fun q : ℝ ↦ qBinom q m l) := by
    intro m
    induction m with
    | zero =>
      intro l
      cases l
      · simpa only [qBinom_zero_right] using continuous_const
      · simpa only [qBinom_zero_left_succ] using continuous_const
    | succ m ih =>
      intro l
      cases l
      · simpa only [qBinom_zero_right] using continuous_const
      · simp only [qBinom_succ_succ]
        exact ((continuous_pow _).mul (ih _)).add (ih _)
  have h1 := ((hcont n k).continuousAt (x := 1)).tendsto
  rwa [qBinom_one_eq_choose] at h1

private lemma ofReal_qBinom (q : ℝ) :
    ∀ n k : ℕ, ((qBinom q n k : ℝ) : ℂ) = qBinom (q : ℂ) n k
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | _ + 1, 0 => by simp
  | n + 1, k + 1 => by
    simp only [qBinom_succ_succ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      ofReal_qBinom q n]

/-- **Limit Proposition** (`paper.tex:181–187`): for `1 ≤ n` and `s : ℂ`,
`lim_{q → 1} P(S(F_q^n), s) = P(B_n, s)` along `nhdsWithin 1 {1}ᶜ`. -/
theorem tendsto_subspaceProbZetaRatio_one {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    Tendsto (fun q : ℝ ↦ subspaceProbZetaRatio n q s) (nhdsWithin 1 {1}ᶜ)
      (𝓝 (probZeta (Finset (Fin n)) s)) := by
  rw [probZeta_finset_eq hn]
  have hsum : Tendsto
      (fun q : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (n - k) * (qBinom q n k : ℂ) * (q : ℂ) ^ ((n - k).choose 2) *
          (((q ^ k - 1) / (q ^ n - 1) : ℝ) : ℂ) ^ s)
      (nhdsWithin 1 {1}ᶜ)
      (𝓝 (∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℂ) ^ n / (n : ℂ) ^ s) * ((-1 : ℂ) ^ k * (n.choose k : ℂ) * (k : ℂ) ^ s))) := by
    refine tendsto_finset_sum_aux _ fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hqbin : Tendsto (fun q : ℝ ↦ (qBinom q n k : ℂ)) (nhdsWithin 1 {1}ᶜ)
        (𝓝 (n.choose k : ℂ)) := by
      have h : Tendsto (fun q : ℝ ↦ ((qBinom q n k : ℝ) : ℂ)) (nhdsWithin 1 {1}ᶜ)
          (𝓝 (((n.choose k : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_qBinom_one n k)).mono_left nhdsWithin_le_nhds
      have heq : (fun q : ℝ ↦ ((qBinom q n k : ℝ) : ℂ)) = fun q : ℝ ↦ qBinom (q : ℂ) n k :=
        funext fun q ↦ ofReal_qBinom q n k
      rw [heq] at h
      simpa using h
    have hqpow : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ ((n - k).choose 2)) (nhdsWithin 1 {1}ᶜ)
        (𝓝 1) := by
      have h : ContinuousAt (fun q : ℝ ↦ (q : ℂ) ^ ((n - k).choose 2)) 1 :=
        (continuous_pow ((n - k).choose 2)).continuousAt.comp Complex.continuous_ofReal.continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    let g : ℝ → ℝ := fun q ↦ (∑ i ∈ Finset.range k, q ^ i) / (∑ i ∈ Finset.range n, q ^ i)
    have hg_num : Tendsto (fun q : ℝ ↦ ∑ i ∈ Finset.range k, q ^ i) (𝓝 1)
        (𝓝 (∑ i ∈ Finset.range k, (1 : ℝ) ^ i)) :=
      tendsto_finset_sum_aux _ fun i _ ↦ (continuous_pow i).continuousAt.tendsto
    have hg_den : Tendsto (fun q : ℝ ↦ ∑ i ∈ Finset.range n, q ^ i) (𝓝 1)
        (𝓝 (∑ i ∈ Finset.range n, (1 : ℝ) ^ i)) :=
      tendsto_finset_sum_aux _ fun i _ ↦ (continuous_pow i).continuousAt.tendsto
    have hden_ne : ∑ i ∈ Finset.range n, (1 : ℝ) ^ i ≠ 0 := by
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_ne_zero]
      omega
    have hg_tend : Tendsto g (𝓝 1) (𝓝 ((k : ℝ) / (n : ℝ))) := by
      have hdiv : Tendsto (fun q : ℝ ↦ (∑ i ∈ Finset.range k, q ^ i) /
          ∑ i ∈ Finset.range n, q ^ i) (𝓝 1)
          (𝓝 ((∑ i ∈ Finset.range k, (1 : ℝ) ^ i) / ∑ i ∈ Finset.range n, (1 : ℝ) ^ i)) :=
        hg_num.div hg_den hden_ne
      simpa [g] using hdiv
    have hslit : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.ofReal_re]
      exact div_pos hk_pos hn_pos
    have hcpow_tend : Tendsto (fun q : ℝ ↦ (((q ^ k - 1) / (q ^ n - 1) : ℝ) : ℂ) ^ s)
        (nhdsWithin 1 {1}ᶜ) (𝓝 (((k : ℝ) / (n : ℝ) : ℂ) ^ s)) := by
      have ht : Tendsto (fun q : ℝ ↦ ((g q : ℝ) : ℂ) ^ s) (nhdsWithin 1 {1}ᶜ)
          (𝓝 (((((k : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ s))) :=
        ((_root_.continuousAt_cpow_const hslit).tendsto.comp
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hg_tend)).mono_left
          nhdsWithin_le_nhds
      have ht' : Tendsto (fun q : ℝ ↦ ((g q : ℝ) : ℂ) ^ s) (nhdsWithin 1 {1}ᶜ)
          (𝓝 (((k : ℝ) / (n : ℝ) : ℂ) ^ s)) := by
        simpa using ht
      refine ht'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
      have hk_id : q ^ k - 1 = (q - 1) * ∑ i ∈ Finset.range k, q ^ i := by
        rw [mul_comm, geom_sum_mul]
      have hn_id : q ^ n - 1 = (q - 1) * ∑ i ∈ Finset.range n, q ^ i := by
        rw [mul_comm, geom_sum_mul]
      have hquot : g q = (q ^ k - 1) / (q ^ n - 1) := by
        dsimp only [g]
        rw [hk_id, hn_id, mul_div_mul_left _ _ hqm1]
      rw [hquot]
    have hprod := (((tendsto_const_nhds (x := (-1 : ℂ) ^ (n - k))).mul hqbin).mul hqpow).mul
      hcpow_tend
    have hlim_eq : (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) * 1 *
        (((k : ℝ) / (n : ℝ) : ℂ) ^ s) =
        ((-1 : ℂ) ^ n / (n : ℂ) ^ s) * ((-1 : ℂ) ^ k * (n.choose k : ℂ) * (k : ℂ) ^ s) := by
      have hsign : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
        calc (-1 : ℂ) ^ (n - k)
            = (-1 : ℂ) ^ (n - k) * ((-1 : ℂ) ^ 2) ^ k := by norm_num
          _ = (-1 : ℂ) ^ (n - k + k) * (-1 : ℂ) ^ k := by rw [← pow_mul, two_mul, pow_add]; ring
          _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by rw [Nat.sub_add_cancel hkn]
      have hdiv : (((k : ℝ) / (n : ℝ) : ℂ) ^ s) = (k : ℂ) ^ s / (n : ℂ) ^ s := by
        have := Complex.div_cpow_ofReal_nonneg hk_pos.le hn_pos.le s
        simpa using this
      rw [hsign, hdiv]
      ring
    rwa [hlim_eq] at hprod
  rw [Finset.mul_sum]
  simpa only [subspaceProbZetaRatio_def] using hsum

/-- Direct closed-form statement of the `q → 1` limit (`paper.tex:186`): for `1 ≤ n` and `s : ℂ`,
`subspaceProbZetaRatio n q s` tends to
`((-1)^n / n^s) * ∑ k ∈ Icc 1 n, (-1)^k * n.choose k * k^s` as `q → 1` along `{1}ᶜ`. -/
theorem tendsto_subspaceProbZetaRatio_one_eq {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    Tendsto (fun q : ℝ ↦ subspaceProbZetaRatio n q s) (nhdsWithin 1 {1}ᶜ)
      (𝓝 (((-1 : ℂ) ^ n / (n : ℂ) ^ s) *
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * (k : ℂ) ^ s)) := by
  simpa only [probZeta_finset_eq hn] using tendsto_subspaceProbZetaRatio_one hn s

end BooleanLimit

/-! ### 2. Partition Lattice $\Pi_n$ (Section 4.3) -/

section PartitionLatticeAtoms

/-- Two pair partitions of `s` with distinct endpoints agree if and only if their underlying pair
sets `{i, j}` and `{a, b}` coincide. -/
theorem pairPartition_eq_pairPartition_iff {α : Type*} [DecidableEq α] {s : Finset α}
    {i j a b : α} (hij : {i, j} ⊆ s) (hab : {a, b} ⊆ s) (hne₁ : i ≠ j) :
    Finpartition.pairPartition s i j hij = Finpartition.pairPartition s a b hab ↔
      ({i, j} : Finset α) = {a, b} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : ({i, j} : Finset α) ∈ (Finpartition.pairPartition s a b hab).parts := by
      rw [← h, Finpartition.mem_parts_pairPartition]
      exact Or.inl rfl
    exact Finpartition.eq_pair_of_mem_parts_pairPartition hmem
      (Finset.mem_insert_self i {j}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hne₁
  · refine le_antisymm ?_ ?_
    · rw [Finpartition.pairPartition_le_iff]
      refine ((Finpartition.pairPartition s a b hab).sameBlock_iff i j).mpr
        ⟨{a, b}, Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl), ?_, ?_⟩
      · rw [← h]; exact Finset.mem_insert_self i {j}
      · rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    · rw [Finpartition.pairPartition_le_iff]
      refine ((Finpartition.pairPartition s i j hij).sameBlock_iff a b).mpr
        ⟨{i, j}, Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl), ?_, ?_⟩
      · rw [h]; exact Finset.mem_insert_self a {b}
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)

/-- Characterization of atoms in `Finpartition (Finset.univ : Finset (Fin n))`: a partition `P`
is an atom if and only if it is `pairPartition Finset.univ i j _` for some `i ≠ j`
(Section 4.3, `paper.tex:191`). -/
theorem isAtom_finpartition_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsAtom P ↔ ∃ i j : Fin n, i ≠ j ∧
      P = Finpartition.pairPartition Finset.univ i j (Finset.subset_univ _) := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hnot : ¬ ∀ B ∈ P.parts, #B = 1 := by
      intro hall
      exact hP.1 (Finpartition.eq_bot_iff_forall_card_eq_one.mpr hall)
    push Not at hnot
    obtain ⟨B, hBP, hB_ne⟩ := hnot
    have hB_pos : 0 < #B := (P.nonempty_of_mem_parts hBP).card_pos
    have hB_ge2 : 1 < #B := by omega
    obtain ⟨i, hiB, j, hjB, hij⟩ := Finset.one_lt_card.mp hB_ge2
    have hsame : P.SameBlock i j := (P.sameBlock_iff i j).mpr ⟨B, hBP, hiB, hjB⟩
    let Q := Finpartition.pairPartition (Finset.univ : Finset (Fin n)) i j (Finset.subset_univ _)
    have hQ_ne : Q ≠ ⊥ := Finpartition.pairPartition_ne_bot hij
    have hQ_le : Q ≤ P := Finpartition.pairPartition_le_iff.mpr hsame
    have hQP : Q = P := (hP.le_iff.mp hQ_le).resolve_left hQ_ne
    exact ⟨i, j, hij, hQP.symm⟩
  · rintro ⟨i, j, hne, rfl⟩
    refine ⟨Finpartition.pairPartition_ne_bot hne, fun Q hQ ↦ ?_⟩
    by_contra hQ_ne
    have hnot_all : ¬ ∀ B ∈ Q.parts, #B = 1 := fun hall ↦
      hQ_ne (Finpartition.eq_bot_iff_forall_card_eq_one.mpr hall)
    push Not at hnot_all
    obtain ⟨B, hBQ, hB_ne⟩ := hnot_all
    have hB_pos : 0 < #B := (Q.nonempty_of_mem_parts hBQ).card_pos
    have hB_ge2 : 1 < #B := by omega
    obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp hB_ge2
    have hQ_same : Q.SameBlock x y := (Q.sameBlock_iff x y).mpr ⟨B, hBQ, hxB, hyB⟩
    have hP_same : (Finpartition.pairPartition Finset.univ i j (Finset.subset_univ _)).SameBlock
        x y :=
      hQ_same.mono hQ.le
    obtain ⟨C, hCP, hxC, hyC⟩ :=
      ((Finpartition.pairPartition Finset.univ i j (Finset.subset_univ _)).sameBlock_iff x y).mp
        hP_same
    have hC_eq : C = {i, j} :=
      Finpartition.eq_pair_of_mem_parts_pairPartition hCP hxC hyC hxy
    rw [hC_eq] at hxC hyC
    have hQ_ij : Q.SameBlock i j := by
      rcases Finset.mem_insert.mp hxC with rfl | hx_j <;>
        rcases Finset.mem_insert.mp hyC with rfl | hy_j
      · exact (hxy rfl).elim
      · rw [← Finset.mem_singleton.mp hy_j]; exact hQ_same
      · rw [← Finset.mem_singleton.mp hx_j]; exact hQ_same.symm
      · rw [Finset.mem_singleton.mp hx_j, Finset.mem_singleton.mp hy_j] at hxy
        exact (hxy rfl).elim
    exact hQ.not_ge (Finpartition.pairPartition_le_iff.mpr hQ_ij)

/-- The partition lattice `Finpartition (Finset.univ : Finset (Fin n))` is atomistic
(Section 4.3, `paper.tex:191`). -/
theorem isAtomistic_finpartition (n : ℕ) :
    IsAtomistic (Finpartition (Finset.univ : Finset (Fin n))) := by
  refine ⟨fun P ↦ ?_⟩
  let S : Set (Finpartition (Finset.univ : Finset (Fin n))) :=
    {A | IsAtom A ∧ A ≤ P}
  refine ⟨S, ⟨fun _ hA ↦ hA.2, fun R hR ↦ ?_⟩, fun _ hA ↦ hA.1⟩
  rw [Finpartition.le_iff_sameBlock]
  intro i _ j _ hij
  rcases eq_or_ne i j with rfl | hne
  · exact R.sameBlock_refl (Finset.mem_univ i)
  · let A := Finpartition.pairPartition (Finset.univ : Finset (Fin n)) i j (Finset.subset_univ _)
    have hA_atom : IsAtom A := (isAtom_finpartition_iff A).mpr ⟨i, j, hne, rfl⟩
    have hA_le : A ≤ P := Finpartition.pairPartition_le_iff.mpr hij
    have hA_le_R : A ≤ R := hR ⟨hA_atom, hA_le⟩
    exact Finpartition.pairPartition_le_iff.mp hA_le_R

/-- Join-irreducible elements of `Finpartition (Finset.univ : Finset (Fin n))` are precisely its
atoms (Section 4.3, `paper.tex:191`). -/
theorem supIrred_finpartition_iff_isAtom {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    SupIrred P ↔ IsAtom P :=
  (isAtomistic_iff_forall_supIrred_iff_isAtom
    (Finpartition (Finset.univ : Finset (Fin n)))).mp (isAtomistic_finpartition n) P

/-- Every partition `P : Finpartition (Finset.univ : Finset (Fin n))` is the supremum of all pair
partitions `pairPartition Finset.univ i j _` with `i ≠ j` and `P.SameBlock i j`. -/
theorem finpartition_eq_sup_pairPartitions {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    P = ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ P.SameBlock p.1 p.2)).sup
      (fun p ↦ Finpartition.pairPartition Finset.univ p.1 p.2 (Finset.subset_univ _)) := by
  refine le_antisymm ?_ ?_
  · rw [Finpartition.le_iff_sameBlock]
    intro i _ j _ hij
    rcases eq_or_ne i j with rfl | hne
    · exact Finpartition.sameBlock_refl _ (Finset.mem_univ i)
    · have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p ↦ p.1 ≠ p.2 ∧ P.SameBlock p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne, hij⟩
      exact Finpartition.pairPartition_le_iff.mp (Finset.le_sup (f := fun p : Fin n × Fin n ↦
        Finpartition.pairPartition Finset.univ p.1 p.2 (Finset.subset_univ _)) hmem)
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact Finpartition.pairPartition_le_iff.mpr hp.2.2

end PartitionLatticeAtoms

section PartitionLatticeCountingAndMobius

private lemma pair_min'_ne_max' {α : Type*} [LinearOrder α] {U : Finset α} (hU : #U = 2) :
    U.min' (Finset.card_pos.mp (by rw [hU]; omega)) ≠
      U.max' (Finset.card_pos.mp (by rw [hU]; omega)) := by
  intro heq
  have hsub : U ⊆ {U.min' (Finset.card_pos.mp (by rw [hU]; omega))} := fun x hx ↦ by
    rw [Finset.mem_singleton]
    exact le_antisymm ((Finset.le_max' U x hx).trans heq.symm.le) (Finset.min'_le U x hx)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_singleton, hU] at hle
  omega

private lemma eq_pair_min'_max' {α : Type*} [LinearOrder α] {U : Finset α} (hU : #U = 2) :
    U = {U.min' (Finset.card_pos.mp (by rw [hU]; omega)),
         U.max' (Finset.card_pos.mp (by rw [hU]; omega))} := by
  have hne := pair_min'_ne_max' hU
  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hne, hU])).symm
  exact Finset.insert_subset (Finset.min'_mem _ _)
    (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _))

private lemma card_pair_bij_aux {n : ℕ} (S : Finset (Finset (Fin n)))
    (hS : ∀ U ∈ S, #U = 2)
    (T : Finset (Finpartition (Finset.univ : Finset (Fin n))))
    (hmap : ∀ U (hU : U ∈ S),
      Finpartition.pairPartition Finset.univ (U.min' (Finset.card_pos.mp (by rw [hS U hU]; omega)))
        (U.max' (Finset.card_pos.mp (by rw [hS U hU]; omega))) (Finset.subset_univ _) ∈ T)
    (hsurj : ∀ P ∈ T, ∃ i j : Fin n, i ≠ j ∧ {i, j} ∈ S ∧
      P = Finpartition.pairPartition Finset.univ i j (Finset.subset_univ _)) :
    #T = #S := by
  symm
  refine Finset.card_bij
    (fun U hU ↦ Finpartition.pairPartition Finset.univ
      (U.min' (Finset.card_pos.mp (by rw [hS U hU]; omega)))
      (U.max' (Finset.card_pos.mp (by rw [hS U hU]; omega))) (Finset.subset_univ _))
    ?_ ?_ ?_
  · exact hmap
  · intro U₁ hU₁ U₂ hU₂ heq
    have hne1 := pair_min'_ne_max' (hS U₁ hU₁)
    have hpair := (pairPartition_eq_pairPartition_iff (Finset.subset_univ _) (Finset.subset_univ _)
      hne1).mp heq
    rw [eq_pair_min'_max' (hS U₁ hU₁), eq_pair_min'_max' (hS U₂ hU₂), hpair]
  · intro P hP
    obtain ⟨i, j, hij, hmem, rfl⟩ := hsurj P hP
    refine ⟨{i, j}, hmem, ?_⟩
    have hpair_card : #({i, j} : Finset (Fin n)) = 2 := Finset.card_pair hij
    have hne' := pair_min'_ne_max' hpair_card
    rw [pairPartition_eq_pairPartition_iff (Finset.subset_univ _) (Finset.subset_univ _) hne']
    exact (eq_pair_min'_max' hpair_card).symm

/-- The number of join-irreducible elements in `Finpartition (Finset.univ : Finset (Fin n))`
equals `n.choose 2` (Section 4.3, `paper.tex:191`). -/
theorem card_joinIrreds_finpartition (n : ℕ) :
    #(joinIrreds (Finpartition (Finset.univ : Finset (Fin n)))) = n.choose 2 := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hS : ∀ U ∈ S, #U = 2 := fun U hU ↦ (Finset.mem_powersetCard.mp hU).2
  have hcard : #(joinIrreds (Finpartition (Finset.univ : Finset (Fin n)))) = #S := by
    refine card_pair_bij_aux S hS _ (fun U hU ↦ ?_) (fun P hP ↦ ?_)
    · rw [mem_joinIrreds, supIrred_finpartition_iff_isAtom, isAtom_finpartition_iff]
      exact ⟨_, _, pair_min'_ne_max' (hS U hU), rfl⟩
    · rw [mem_joinIrreds, supIrred_finpartition_iff_isAtom, isAtom_finpartition_iff] at hP
      obtain ⟨i, j, hij, rfl⟩ := hP
      exact ⟨i, j, hij, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩,
        rfl⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The number of join-irreducible elements below `P` in
`Finpartition (Finset.univ : Finset (Fin n))` equals `∑ Q ∈ P.parts, (#Q).choose 2`
(Section 4.3, `paper.tex:191`). -/
theorem card_joinIrredsBelow_finpartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin n))) P) =
      ∑ Q ∈ P.parts, (#Q).choose 2 := by
  let S : Finset (Finset (Fin n)) := P.parts.biUnion (fun Q ↦ Q.powersetCard 2)
  have hS : ∀ U ∈ S, #U = 2 := by
    intro U hU
    obtain ⟨Q, _, hUQ⟩ := Finset.mem_biUnion.mp hU
    exact (Finset.mem_powersetCard.mp hUQ).2
  have hcard : #(joinIrredsBelow (Finpartition (Finset.univ : Finset (Fin n))) P) = #S := by
    refine card_pair_bij_aux S hS _ (fun U hU ↦ ?_) (fun A hA ↦ ?_)
    · rw [mem_joinIrredsBelow, supIrred_finpartition_iff_isAtom, isAtom_finpartition_iff,
        Finpartition.pairPartition_le_iff]
      obtain ⟨Q, hQP, hUQ⟩ := Finset.mem_biUnion.mp hU
      have hU_sub : U ⊆ Q := (Finset.mem_powersetCard.mp hUQ).1
      have hmin_mem : U.min' (Finset.card_pos.mp (by rw [hS U hU]; omega)) ∈ Q :=
        hU_sub (Finset.min'_mem _ _)
      have hmax_mem : U.max' (Finset.card_pos.mp (by rw [hS U hU]; omega)) ∈ Q :=
        hU_sub (Finset.max'_mem _ _)
      exact ⟨⟨_, _, pair_min'_ne_max' (hS U hU), rfl⟩,
        (P.sameBlock_iff _ _).mpr ⟨Q, hQP, hmin_mem, hmax_mem⟩⟩
    · rw [mem_joinIrredsBelow, supIrred_finpartition_iff_isAtom, isAtom_finpartition_iff] at hA
      obtain ⟨⟨i, j, hij, rfl⟩, hle⟩ := hA
      have hsame : P.SameBlock i j := Finpartition.pairPartition_le_iff.mp hle
      obtain ⟨Q, hQP, hiQ, hjQ⟩ := (P.sameBlock_iff i j).mp hsame
      have hsub : {i, j} ⊆ Q := Finset.insert_subset hiQ (Finset.singleton_subset_iff.mpr hjQ)
      exact ⟨i, j, hij, Finset.mem_biUnion.mpr
        ⟨Q, hQP, Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair hij⟩⟩, rfl⟩
  have hdisj : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint (fun Q ↦ Q.powersetCard 2) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    refine Finset.disjoint_left.mpr fun U hU₁ hU₂ ↦ ?_
    obtain ⟨hUQ₁, hcardU⟩ := Finset.mem_powersetCard.mp hU₁
    obtain ⟨hUQ₂, _⟩ := Finset.mem_powersetCard.mp hU₂
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcardU]; omega)
    exact Finset.disjoint_left.mp (P.disjoint hQ₁ hQ₂ hne) (hUQ₁ hx) (hUQ₂ hx)
  rw [hcard, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Finset.card_powersetCard]

/-- Möbius number `μ(P, ⊤)` in the partition lattice `Π_n` for `1 ≤ n` (`paper.tex:191`):
`μ(P, ⊤) = (-1)^(|P| - 1) * (|P| - 1)!`. -/
theorem mu_top_finpartition_paper {n : ℕ} (hn : 1 ≤ n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IncidenceAlgebra.mu ℤ P ⊤ =
      (-1 : ℤ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℤ) :=
  IncidenceAlgebra.mu_top_finpartition (𝕜 := ℤ)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ P

/-- Closed formula for the probabilistic zeta function of the partition lattice `Π_n`
(`paper.tex:191`), valid unconditionally for `2 ≤ n` and all `s : ℂ` (summing over `1 ≤ k < n`). -/
theorem probZeta_finpartition {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    probZeta (Finpartition (Finset.univ : Finset (Fin n))) s =
      ((n.choose 2 : ℂ) ^ (-s)) *
        ∑ k ∈ Finset.Ico 1 n,
          ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
              (fun P ↦ #P.parts = k),
            (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) *
              (∑ Q ∈ P.parts, ((#Q).choose 2 : ℂ)) ^ s := by
  have hn1 : 1 ≤ n := by omega
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hcho_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have : 0 < n.choose 2 := Nat.choose_pos hn
    exact_mod_cast this
  rw [probZeta_def]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).erase ⊥,
      #P.parts ∈ Finset.Ico 1 n := by
    intro P hP
    have hP_ne : P ≠ ⊥ := (Finset.mem_erase.mp hP).1
    have hbot_lt : (⊥ : Finpartition (Finset.univ : Finset (Fin n))) < P :=
      bot_lt_iff_ne_bot.mpr hP_ne
    have hlt_n : #P.parts < n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finpartition.bot_lt_iff_card_parts_lt.mp hbot_lt
    have h1_le : 1 ≤ #P.parts := (P.parts_nonempty huniv_ne.ne_empty).card_pos
    exact Finset.mem_Ico.mpr ⟨h1_le, hlt_n⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfilt : ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).erase ⊥).filter
      (fun P ↦ #P.parts = k) =
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
        (fun P ↦ #P.parts = k) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hbot ↦ ?_, h⟩⟩
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    rw [hbot, Finpartition.card_bot, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [Finset.mem_filter] at hP
  have hP_ne : P ≠ ⊥ := fun hbot ↦ by
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    rw [hbot, Finpartition.card_bot, Finset.card_univ, Fintype.card_fin] at hP
    omega
  have hP_card : #P.parts = k := hP.2
  have hbelow_pos : 0 < ∑ Q ∈ P.parts, (#Q).choose 2 := by
    rw [← card_joinIrredsBelow_finpartition]
    exact card_joinIrredsBelow_pos hP_ne
  have hbelow_rpos : (0 : ℝ) < ((∑ Q ∈ P.parts, (#Q).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hbelow_pos
  have hidx : (indexJoinIrreds (Finpartition (Finset.univ : Finset (Fin n))) P : ℂ) =
      (((n.choose 2 : ℝ) / ((∑ Q ∈ P.parts, (#Q).choose 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [indexJoinIrreds_def, card_joinIrreds_finpartition, card_joinIrredsBelow_finpartition]
    push_cast
    rfl
  rw [mu_top_finpartition_paper hn1 P, hP_card, hidx,
    cpow_neg_div_of_pos hbelow_rpos hcho_pos, cpow_div_of_pos hbelow_rpos hcho_pos]
  push_cast
  ring

/-- Literal `1 ≤ k ≤ n` form of the closed formula for `P(Π_n, s)` (`paper.tex:191`) when
`2 ≤ n` and `s ≠ 0` (the `k = n` term corresponds solely to `P = ⊥`, which contributes `0`). -/
theorem probZeta_finpartition_of_ne_zero {n : ℕ} (hn : 2 ≤ n) {s : ℂ} (hs : s ≠ 0) :
    probZeta (Finpartition (Finset.univ : Finset (Fin n))) s =
      ((n.choose 2 : ℂ) ^ (-s)) *
        ∑ k ∈ Finset.Icc 1 n,
          ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
              (fun P ↦ #P.parts = k),
            (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) *
              (∑ Q ∈ P.parts, ((#Q).choose 2 : ℂ)) ^ s := by
  have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : n ∉ Finset.Ico 1 n := by simp
  have htop_zero :
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
          (fun P ↦ #P.parts = n),
        (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
          (∑ Q ∈ P.parts, ((#Q).choose 2 : ℂ)) ^ s = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    rw [Finset.mem_filter] at hP
    have hP_bot : P = ⊥ := by
      by_contra hne
      have hlt : #P.parts < n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finpartition.bot_lt_iff_card_parts_lt.mp (bot_lt_iff_ne_bot.mpr hne)
      omega
    have hsum_zero : ∑ Q ∈ P.parts, ((#Q).choose 2 : ℂ) = 0 := by
      rw [hP_bot]
      refine Finset.sum_eq_zero fun Q hQ ↦ ?_
      obtain ⟨_, -, rfl⟩ := Finpartition.mem_bot_iff.mp hQ
      simp
    rw [hsum_zero, Complex.zero_cpow hs, mul_zero]
  rw [probZeta_finpartition hn s, hsplit, Finset.sum_insert hnot, htop_zero, zero_add]

end PartitionLatticeCountingAndMobius

section NonVacuityWitnesses

/-- Concrete witness evaluating `probZeta` on the $2$-dimensional subspace lattice
`Submodule (ZMod 2) (Fin 2 → ZMod 2)` at `s = 2` to `2 / 3`. -/
theorem probZeta_submodule_zmod_two_fin_two :
    probZeta (Submodule (ZMod 2) (Fin 2 → ZMod 2)) 2 = (2 / 3 : ℂ) := by
  rw [probZeta_submodule_eq_ratio (F := ZMod 2) (by decide : 1 ≤ 2), subspaceProbZetaRatio_def]
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcard]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hq1 : qBinom (((2 : ℕ) : ℝ) : ℂ) 2 1 = 3 := by
    rw [← ofReal_qBinom, qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hcpow2 : ∀ x : ℂ, x ^ (2 : ℂ) = x ^ (2 : ℕ) := fun x ↦ by simp
  rw [hIcc, Finset.sum_pair (by decide), qBinom_self, hq1]
  simp only [hcpow2]
  push_cast
  norm_num

/-- Concrete witness evaluating `probZeta` on `Finpartition (Finset.univ : Finset (Fin 2))` to `1`
for every `s : ℂ`. -/
theorem probZeta_finpartition_two (s : ℂ) :
    probZeta (Finpartition (Finset.univ : Finset (Fin 2))) s = 1 := by
  rw [probZeta_finpartition (by decide : 2 ≤ 2) s]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hfilt :
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))).filter
          (fun P ↦ #P.parts = 1) = {⊤} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact Finpartition.card_parts_eq_one_iff (Finset.univ_nonempty (α := Fin 2)).ne_empty
  have htop_parts : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {Finset.univ} :=
    Finpartition.parts_top (Finset.univ_nonempty (α := Fin 2)).ne_empty
  rw [hIco, Finset.sum_singleton, hfilt, Finset.sum_singleton, htop_parts, Finset.sum_singleton]
  simp

end NonVacuityWitnesses

end

end Papers.arxiv_2112_13766
