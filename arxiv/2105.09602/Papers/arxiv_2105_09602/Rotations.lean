module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09602.MaximalSequence

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Rotation Poset Construction in $O(mn)$ (Section 4.3, Theorem 18)

This module formalizes Section 4.3 of Hu and Garg (`arXiv:2105.09602`, `main.tex:299-321`):
rotations associated with minimal differences of the `P`-set ring of super-stable matchings,
exposure and elimination `M' = M ⊕ ρ`, the exact Type 1 and tie-aware Type 2 precedence graph
`(D(ℳ_G), E)` whose transitive closure equals the chain-precedence partial order `(D(ℳ_G), ≺)`,
and the $O(mn)$ construction algorithm (Theorem 18).

## Main definitions

* `SMTIInstance.rotMinus`, `SMTIInstance.rotPlus`: canonical removed and added matching-edge sets
  `(ρ⁻, ρ⁺)` uniquely determined by a minimal difference `D ∈ D(ℳ_G)`.
* `SMTIInstance.IsRotationExposed`: exposure of a rotation `D` to a super-stable matching `M`.
* `SMTIInstance.RotEdge1`, `SMTIInstance.RotEdge2`, `SMTIInstance.RotEdge`: Type 1 and tie-aware
  Type 2 precedence edges on `D(ℳ_G)`.
* `SMTIInstance.orderIsoLowerSetMinimalDiff`: order isomorphism between closed subsets of the
  rotation poset `(D(ℳ_G), ≺)` and `(SuperStableMatching I, ≤)`.
* `SMTIInstance.buildRotationPoset`, `SMTIInstance.buildRotationPosetCost`: the $O(mn)$ algorithm
  combining Algorithm 2 with the $O(m)$ edge-labeling pass to construct `(D(ℳ_G), E)`.

## Main results

* `SMTIInstance.transGen_rotEdge_iff_diffPrec`: the transitive closure of `RotEdge` (`E₁ ∪ E₂`)
  is exactly `RingOfSets.DiffPrec` (`≺`) on `D(ℳ_G)` (`main.tex:313`).
* `SMTIInstance.buildRotationPoset_spec`, `SMTIInstance.buildRotationPosetCost_le`,
  `SMTIInstance.buildRotationPosetCost_isBigO` (**Theorem 18**, `main.tex:316-321`): the rotation
  poset `(D(ℳ_G), ≺)` is constructed (via its exact generating DAG `(D(ℳ_G), E)`) in $O(mn)$ time.
-/

public section

namespace Papers.arxiv_2105_09602

namespace SMTIInstance

section Rotations

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Every minimal difference `D` of `I.pSetRing hne` is realized as `I.pSet M' \ I.pSet M` for
some strict-successor pair `M ≻ M'` of super-stable matchings. -/
theorem exists_strictSuccessor_of_minimalDiff {I : SMTIInstance A B}
    {hne : ∃ M, I.IsSuperStable M} (D : (I.pSetRing hne).MinimalDiff) :
    ∃ M M' : A ≃. B, I.IsStrictSuccessor M M' ∧ I.pSet M' \ I.pSet M = D.val := by
  obtain ⟨s, t, hcov, hval⟩ := (I.pSetRing hne).mem_minimalDifferences_iff.1 D.mem
  obtain ⟨M, hM, rfl⟩ := mem_pSetRing_sets.1 hcov.1
  obtain ⟨M', hM', rfl⟩ := mem_pSetRing_sets.1 hcov.2.1
  exact ⟨M, M', (isCover_pSetRing_iff_isStrictSuccessor hM hM').1 hcov, hval⟩

/-- Helper: every minimal difference `D` is `joinIrredDiff p` for some join-irreducible `p`. -/
private theorem exists_joinIrred_of_minimalDiff {I : SMTIInstance A B}
    {hne : ∃ M, I.IsSuperStable M} (D : (I.pSetRing hne).MinimalDiff) :
    ∃ p ∈ (I.pSetRing hne).joinIrreducibles, (I.pSetRing hne).joinIrredDiff p = D.val := by
  obtain ⟨s, t, hcov, hval⟩ := (I.pSetRing hne).mem_minimalDifferences_iff.1 D.mem
  obtain ⟨-, p, ⟨hpJ, hpt, hnps⟩, -⟩ :=
    ((I.pSetRing hne).isCover_iff_exists_unique_joinIrred hcov.1 hcov.2.1).1 hcov
  exact ⟨p, hpJ,
    ((I.pSetRing hne).sdiff_eq_joinIrredDiff_of_isCover hcov hpJ hpt hnps).symm.trans hval⟩

/-- Helper: for a strict-successor pair `M ≻ M'`, a man `m` changes partner iff some `(m, w)`
belongs to `I.pSet M' \ I.pSet M`. -/
private theorem moved_man_iff_mem_pSet_sdiff {I : SMTIInstance A B} {M M' : A ≃. B}
    (hcov : I.IsStrictSuccessor M M') (m : A) :
    M m ≠ M' m ↔ ∃ w : B, (m, w) ∈ I.pSet M' \ I.pSet M := by
  have hM := hcov.1
  have hM' := hcov.2.1
  have hdom := hcov.2.2.1.1
  have hsame := same_matchedMen_of_isSuperStable hM hM'
  constructor
  · intro hne
    cases hMm : M m with
    | none =>
      have hnot : m ∉ matchedMen M := by simp [hMm]
      rw [hsame] at hnot
      have hM'm : M' m = none := Option.not_isSome_iff_eq_none.1 (by simpa using hnot)
      exact False.elim (hne (hMm.trans hM'm.symm))
    | some w₁ =>
      cases hM'm : M' m with
      | none =>
        have hmem : m ∈ matchedMen M := by simp [hMm]
        rw [hsame] at hmem; simp [hM'm] at hmem
      | some w₂ =>
        have hle : I.manRank m w₁ ≤ I.manRank m w₂ := by
          have := hdom m; rwa [hMm, hM'm] at this
        have hne_w : w₁ ≠ w₂ := fun h => hne (by rw [hMm, hM'm, h])
        have hlt : I.manRank m w₁ < I.manRank m w₂ := Nat.lt_of_le_of_ne hle fun h =>
          hne_w (eq_of_manIndiff_isSuperStable hM hM' hMm hM'm h)
        refine ⟨w₂, Finset.mem_sdiff.2 ⟨mem_pSet.2 ⟨hM'.1 m w₂ hM'm, by rw [hM'm]; exact le_rfl⟩,
          fun hmem => ?_⟩⟩
        have hle' := (mem_pSet.1 hmem).2
        rw [hMm] at hle'
        exact Nat.not_lt_of_ge hle' hlt
  · rintro ⟨w, hw⟩ heq
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
    exact h2 (mem_pSet.2 ⟨(mem_pSet.1 h1).1, heq.symm ▸ (mem_pSet.1 h1).2⟩)

/-- **Uniqueness of rotation pairs**: any two strict-successor pairs `(M₁, M₁')` and `(M₂, M₂')`
realizing the same minimal difference `D = pSet M' \ pSet M` move the exact same men from the
exact same old partners to the exact same new partners. -/
theorem rotPairs_unique {I : SMTIInstance A B} {M₁ M₁' M₂ M₂' : A ≃. B}
    (h₁ : I.IsStrictSuccessor M₁ M₁') (h₂ : I.IsStrictSuccessor M₂ M₂')
    (heq : I.pSet M₁' \ I.pSet M₁ = I.pSet M₂' \ I.pSet M₂) (m : A) :
    (M₁ m ≠ M₁' m ↔ M₂ m ≠ M₂' m) ∧
    (M₁ m ≠ M₁' m → M₁ m = M₂ m ∧ M₁' m = M₂' m) := by
  have hiff : M₁ m ≠ M₁' m ↔ M₂ m ≠ M₂' m := by
    rw [moved_man_iff_mem_pSet_sdiff h₁, moved_man_iff_mem_pSet_sdiff h₂, heq]
  refine ⟨hiff, fun hne1 => ?_⟩
  have hne2 : M₂ m ≠ M₂' m := hiff.1 hne1
  have hmatch : ∀ {X X' : A ≃. B}, I.IsStrictSuccessor X X' → X m ≠ X' m →
      ∃ w₁ w₂, X m = some w₁ ∧ X' m = some w₂ ∧ I.ManPref m w₁ w₂ := by
    intro X X' hX hneX
    have hsame := same_matchedMen_of_isSuperStable hX.1 hX.2.1
    cases hXm : X m with
    | none =>
      have hnot : m ∉ matchedMen X := by simp [hXm]
      rw [hsame] at hnot
      exact False.elim (hneX (hXm.trans
        (Option.not_isSome_iff_eq_none.1 (by simpa using hnot)).symm))
    | some w₁ =>
      cases hX'm : X' m with
      | none =>
        have hmem : m ∈ matchedMen X := by simp [hXm]
        rw [hsame] at hmem; simp [hX'm] at hmem
      | some w₂ =>
        have hle : I.manRank m w₁ ≤ I.manRank m w₂ := by
          have := hX.2.2.1.1 m; rwa [hXm, hX'm] at this
        have hne_w : w₁ ≠ w₂ := fun h => hneX (by rw [hXm, hX'm, h])
        exact ⟨w₁, w₂, rfl, rfl, Nat.lt_of_le_of_ne hle fun h =>
          hne_w (eq_of_manIndiff_isSuperStable hX.1 hX.2.1 hXm hX'm h)⟩
  obtain ⟨w₁, w₁', hM₁m, hM₁'m, hlt1⟩ := hmatch h₁ hne1
  obtain ⟨w₂, w₂', hM₂m, hM₂'m, hlt2⟩ := hmatch h₂ hne2
  have hmem1' : (m, w₁') ∈ I.pSet M₁' \ I.pSet M₁ := Finset.mem_sdiff.2
    ⟨mem_pSet.2 ⟨h₁.2.1.1 m w₁' hM₁'m, by rw [hM₁'m]; exact le_rfl⟩,
     fun h => Nat.not_lt_of_ge (by have := (mem_pSet.1 h).2; rwa [hM₁m] at this) hlt1⟩
  have hmem2' : (m, w₂') ∈ I.pSet M₂' \ I.pSet M₂ := Finset.mem_sdiff.2
    ⟨mem_pSet.2 ⟨h₂.2.1.1 m w₂' hM₂'m, by rw [hM₂'m]; exact le_rfl⟩,
     fun h => Nat.not_lt_of_ge (by have := (mem_pSet.1 h).2; rwa [hM₂m] at this) hlt2⟩
  have hle12' : I.manRank m w₁' ≤ I.manRank m w₂' := by
    have := (mem_pSet.1 (Finset.mem_sdiff.1 (heq ▸ hmem1')).1).2
    rwa [hM₂'m] at this
  have hle21' : I.manRank m w₂' ≤ I.manRank m w₁' := by
    have := (mem_pSet.1 (Finset.mem_sdiff.1 (heq.symm ▸ hmem2')).1).2
    rwa [hM₁'m] at this
  have heq' : w₁' = w₂' :=
    eq_of_manIndiff_isSuperStable h₁.2.1 h₂.2.1 hM₁'m hM₂'m (le_antisymm hle12' hle21')
  have hle12 : I.manRank m w₁ ≤ I.manRank m w₂ := by
    by_contra hgt; push Not at hgt
    have hin : (m, w₁) ∈ I.pSet M₂' \ I.pSet M₂ := Finset.mem_sdiff.2
      ⟨mem_pSet.2 ⟨h₁.1.1 m w₁ hM₁m, by rw [hM₂'m, ← heq']; exact le_of_lt hlt1⟩,
       fun h => Nat.not_lt_of_ge (by have := (mem_pSet.1 h).2; rwa [hM₂m] at this) hgt⟩
    have hin1 : (m, w₁) ∈ I.pSet M₁' \ I.pSet M₁ := heq.symm ▸ hin
    exact (Finset.mem_sdiff.1 hin1).2 (mem_pSet.2 ⟨h₁.1.1 m w₁ hM₁m, by rw [hM₁m]; exact le_rfl⟩)
  have hle21 : I.manRank m w₂ ≤ I.manRank m w₁ := by
    by_contra hgt; push Not at hgt
    have hin : (m, w₂) ∈ I.pSet M₁' \ I.pSet M₁ := Finset.mem_sdiff.2
      ⟨mem_pSet.2 ⟨h₂.1.1 m w₂ hM₂m, by rw [hM₁'m, heq']; exact le_of_lt hlt2⟩,
       fun h => Nat.not_lt_of_ge (by have := (mem_pSet.1 h).2; rwa [hM₁m] at this) hgt⟩
    have hin2 : (m, w₂) ∈ I.pSet M₂' \ I.pSet M₂ := heq ▸ hin
    exact (Finset.mem_sdiff.1 hin2).2 (mem_pSet.2 ⟨h₂.1.1 m w₂ hM₂m, by rw [hM₂m]; exact le_rfl⟩)
  have heq_old : w₁ = w₂ :=
    eq_of_manIndiff_isSuperStable h₁.1 h₂.1 hM₁m hM₂m (le_antisymm hle12 hle21)
  rw [hM₁m, hM₂m, hM₁'m, hM₂'m, heq_old, heq']
  exact ⟨rfl, rfl⟩

/-- Canonical set of removed matching edges `ρ⁻` of the rotation corresponding to `D`. -/
noncomputable def rotMinus (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D : (I.pSetRing hne).MinimalDiff) : Finset (A × B) := by
  classical
  let h := exists_strictSuccessor_of_minimalDiff D
  let M := h.choose
  let M' := h.choose_spec.choose
  exact I.edgeFinset.filter fun e => M e.1 = some e.2 ∧ M' e.1 ≠ some e.2

/-- Canonical set of added matching edges `ρ⁺` of the rotation corresponding to `D`. -/
noncomputable def rotPlus (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D : (I.pSetRing hne).MinimalDiff) : Finset (A × B) := by
  classical
  let h := exists_strictSuccessor_of_minimalDiff D
  let M := h.choose
  let M' := h.choose_spec.choose
  exact I.edgeFinset.filter fun e => M' e.1 = some e.2 ∧ M e.1 ≠ some e.2

/-- Characterization of `rotMinus` via ANY realizing strict-successor pair `(M, M')`. -/
theorem mem_rotMinus_iff {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M}
    {D : (I.pSetRing hne).MinimalDiff} {M M' : A ≃. B}
    (hcov : I.IsStrictSuccessor M M') (hdiff : I.pSet M' \ I.pSet M = D.val)
    {m : A} {w : B} :
    (m, w) ∈ I.rotMinus hne D ↔ M m = some w ∧ M' m ≠ some w := by
  classical
  set h := exists_strictSuccessor_of_minimalDiff D
  set M₀ := h.choose
  set M₀' := h.choose_spec.choose
  have hspec := h.choose_spec.choose_spec
  obtain ⟨hiff, huniq⟩ := rotPairs_unique hspec.1 hcov (hspec.2.trans hdiff.symm) m
  simp only [rotMinus, Finset.mem_filter, I.mem_edgeFinset]
  constructor
  · rintro ⟨-, hM₀m, hM₀'m⟩
    have hne : M₀ m ≠ M₀' m := fun heq => hM₀'m (heq.symm.trans hM₀m)
    obtain ⟨h1, h2⟩ := huniq hne
    exact ⟨h1.symm.trans hM₀m, fun h => hM₀'m (h2.trans h)⟩
  · rintro ⟨hMm, hM'm⟩
    have hne : M m ≠ M' m := fun heq => hM'm (heq.symm.trans hMm)
    have hne₀ : M₀ m ≠ M₀' m := hiff.2 hne
    obtain ⟨h1, h2⟩ := huniq hne₀
    exact ⟨hcov.1.1 m w hMm, h1.trans hMm, fun h => hM'm (h2.symm.trans h)⟩

/-- Characterization of `rotPlus` via ANY realizing strict-successor pair `(M, M')`. -/
theorem mem_rotPlus_iff {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M}
    {D : (I.pSetRing hne).MinimalDiff} {M M' : A ≃. B}
    (hcov : I.IsStrictSuccessor M M') (hdiff : I.pSet M' \ I.pSet M = D.val)
    {m : A} {w : B} :
    (m, w) ∈ I.rotPlus hne D ↔ M' m = some w ∧ M m ≠ some w := by
  classical
  set h := exists_strictSuccessor_of_minimalDiff D
  set M₀ := h.choose
  set M₀' := h.choose_spec.choose
  have hspec := h.choose_spec.choose_spec
  obtain ⟨hiff, huniq⟩ := rotPairs_unique hspec.1 hcov (hspec.2.trans hdiff.symm) m
  simp only [rotPlus, Finset.mem_filter, I.mem_edgeFinset]
  constructor
  · rintro ⟨-, hM₀'m, hM₀m⟩
    have hne : M₀ m ≠ M₀' m := fun heq => hM₀m (heq.trans hM₀'m)
    obtain ⟨h1, h2⟩ := huniq hne
    exact ⟨h2.symm.trans hM₀'m, fun h => hM₀m (h1.trans h)⟩
  · rintro ⟨hM'm, hMm⟩
    have hne : M m ≠ M' m := fun heq => hMm (heq.trans hM'm)
    have hne₀ : M₀ m ≠ M₀' m := hiff.2 hne
    obtain ⟨h1, h2⟩ := huniq hne₀
    exact ⟨hcov.2.1.1 m w hM'm, h2.trans hM'm, fun h => hMm (h1.symm.trans h)⟩

/-- Every pair in `rotPlus D` lies in `D.val`. -/
theorem rotPlus_subset_val {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M}
    (D : (I.pSetRing hne).MinimalDiff) : I.rotPlus hne D ⊆ D.val := by
  obtain ⟨M, M', hcov, hdiff⟩ := exists_strictSuccessor_of_minimalDiff D
  intro ⟨m, w⟩ hmem
  obtain ⟨hM'm, hMm⟩ := (mem_rotPlus_iff hcov hdiff).1 hmem
  rw [← hdiff]
  refine Finset.mem_sdiff.2 ⟨mem_pSet.2 ⟨hcov.2.1.1 m w hM'm, by rw [hM'm]; exact le_rfl⟩,
    fun hMmem => ?_⟩
  have hle := (mem_pSet.1 hMmem).2
  cases hMm' : M m with
  | none =>
    have hsame := same_matchedMen_of_isSuperStable hcov.1 hcov.2.1
    have hmem' : m ∈ matchedMen M' := by simp [hM'm]
    rw [← hsame] at hmem'; simp [hMm'] at hmem'
  | some w₁ =>
    rw [hMm'] at hle
    have hdom := hcov.2.2.1.1 m
    rw [hMm', hM'm] at hdom
    have heq : w₁ = w := eq_of_manIndiff_isSuperStable hcov.1 hcov.2.1 hMm' hM'm
      (le_antisymm hdom hle)
    exact hMm (hMm'.trans (congrArg some heq))

/-- Exact characterization of `D.val`: `(m, w) ∈ D.val` iff `(m, w) ∈ E` and `D` moves `m` from
`w₁` down to `w₂` with `w₁ ≻_m w ⪰_m w₂`. -/
theorem mem_minimalDiff_val_iff {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M}
    (D : (I.pSetRing hne).MinimalDiff) {m : A} {w : B} :
    (m, w) ∈ D.val ↔ I.adj m w ∧ ∃ w₁ w₂,
      (m, w₁) ∈ I.rotMinus hne D ∧ (m, w₂) ∈ I.rotPlus hne D ∧
      I.ManPref m w₁ w ∧ I.ManWeakPref m w w₂ := by
  obtain ⟨M, M', hcov, hdiff⟩ := exists_strictSuccessor_of_minimalDiff D
  rw [← hdiff, Finset.mem_sdiff, mem_pSet, mem_pSet]
  constructor
  · rintro ⟨⟨hadj, hm'⟩, hnot⟩
    have hne : M m ≠ M' m := fun heq => hnot ⟨hadj, heq.symm ▸ hm'⟩
    have hsame := same_matchedMen_of_isSuperStable hcov.1 hcov.2.1
    cases hMm : M m with
    | none =>
      have hnotm : m ∉ matchedMen M := by simp [hMm]
      rw [hsame] at hnotm
      exact False.elim (hne (hMm.trans
        (Option.not_isSome_iff_eq_none.1 (by simpa using hnotm)).symm))
    | some w₁ =>
      cases hM'm : M' m with
      | none =>
        have hmem : m ∈ matchedMen M := by simp [hMm]
        rw [hsame] at hmem; simp [hM'm] at hmem
      | some w₂ =>
        rw [hM'm] at hm'
        have hlt : I.ManPref m w₁ w := by
          by_contra hle; exact hnot ⟨hadj, by rw [hMm]; exact Nat.le_of_not_lt hle⟩
        have hne12 : w₁ ≠ w₂ := fun h => hne (by rw [hMm, hM'm, h])
        exact ⟨hadj, w₁, w₂, (mem_rotMinus_iff hcov hdiff).2 ⟨hMm,
          fun h => hne12 (Option.some.inj (hM'm.symm.trans h)).symm⟩,
          (mem_rotPlus_iff hcov hdiff).2 ⟨hM'm,
            fun h => hne12 (Option.some.inj (hMm.symm.trans h))⟩,
          hlt, hm'⟩
  · rintro ⟨hadj, w₁, w₂, hm1, hm2, hlt, hle⟩
    obtain ⟨hMm, -⟩ := (mem_rotMinus_iff hcov hdiff).1 hm1
    obtain ⟨hM'm, -⟩ := (mem_rotPlus_iff hcov hdiff).1 hm2
    refine ⟨⟨hadj, by rw [hM'm]; exact hle⟩, fun h => ?_⟩
    have := h.2; rw [hMm] at this
    exact Nat.not_lt_of_ge this hlt

/-- Exposure of a rotation `D` to a super-stable matching `M` (`main.tex:302`): `D⁻ ⊆ M` and
eliminating `D` produces a super-stable strict successor `M' = M ⊕ D`. -/
@[expose] def IsRotationExposed (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D : (I.pSetRing hne).MinimalDiff) (M : A ≃. B) : Prop :=
  I.IsSuperStable M ∧
  (∀ e ∈ I.rotMinus hne D, M e.1 = some e.2) ∧
  ∃ M' : A ≃. B, I.IsStrictSuccessor M M' ∧ I.pSet M' \ I.pSet M = D.val

/-- Type 1 precedence edge `E₁` (`main.tex:308`): `D'` moves some man `m` down to `w` and `D`
moves `m` away from `w` (i.e., `(m, w) ∈ (D')⁺ ∩ D⁻`). -/
@[expose] def RotEdge1 (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D' D : (I.pSetRing hne).MinimalDiff) : Prop :=
  ∃ m w, (m, w) ∈ I.rotPlus hne D' ∧ (m, w) ∈ I.rotMinus hne D

/-- Woman `w` is moved strictly above `m` by rotation `D'` (`m₁ ⪯_w m ≺_w m₂`, where `D'` moves
`w` from `m₁` to `m₂`, tie-aware correction of `main.tex:304,311`). -/
@[expose] def MovesWomanAbove (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D' : (I.pSetRing hne).MinimalDiff) (w : B) (m : A) : Prop :=
  ∃ m₁ m₂, (m₁, w) ∈ I.rotMinus hne D' ∧ (m₂, w) ∈ I.rotPlus hne D' ∧
    I.WomanWeakPref w m m₁ ∧ I.WomanPref w m₂ m

/-- Type 2 precedence edge `E₂` (`main.tex:309`): `D' ≠ D` and some edge `(m, w) ∈ D \ D⁺`
(i.e. `D` moves `m` below `w` with `w ≠ w₂`) has `D'` moving `w` strictly above `m`. -/
@[expose] def RotEdge2 (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D' D : (I.pSetRing hne).MinimalDiff) : Prop :=
  D' ≠ D ∧ ∃ m w, (m, w) ∈ D.val ∧ (m, w) ∉ I.rotPlus hne D ∧ I.MovesWomanAbove hne D' w m

/-- Combined precedence graph edge relation `E = E₁ ∪ E₂` on `D(ℳ_G)`. -/
@[expose] def RotEdge (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D' D : (I.pSetRing hne).MinimalDiff) : Prop :=
  I.RotEdge1 hne D' D ∨ I.RotEdge2 hne D' D

/-- Helper: lifting a maximal chain in `I.pSetRing hne` to a list of super-stable matchings. -/
private theorem lift_maximalChain {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M}
    {l : List (Finset (A × B))} (hl : (I.pSetRing hne).IsMaximalChain l) :
    ∃ L : List (A ≃. B), L.map I.pSet = l ∧
      (∀ M ∈ L, I.IsSuperStable M) ∧
      (∀ i (hi : i + 1 < L.length), I.IsStrictSuccessor L[i] L[i + 1]) := by
  classical
  have hmem : ∀ s ∈ l, ∃ M, I.IsSuperStable M ∧ I.pSet M = s := fun s hs =>
    mem_pSetRing_sets.1 (hl.1.2.1 s hs)
  let L : List (A ≃. B) := l.attach.map fun ⟨s, hs⟩ => (hmem s hs).choose
  have hLmap : L.map I.pSet = l :=
    List.ext_getElem (by simp [L]) fun i hi _ => by
      simp only [L, List.getElem_map, List.getElem_attach]
      exact (hmem l[i] (List.getElem_mem ..)).choose_spec.2
  have hLst : ∀ M ∈ L, I.IsSuperStable M := by
    intro M hM
    obtain ⟨⟨s, hs⟩, -, rfl⟩ := List.mem_map.1 hM
    exact (hmem s hs).choose_spec.1
  have hLstep : ∀ i (hi : i + 1 < L.length), I.IsStrictSuccessor L[i] L[i + 1] := by
    intro i hi
    have hi' : i + 1 < l.length := by rw [← hLmap, List.length_map]; exact hi
    have hcov := hl.1.2.2 i hi'
    have h1 : l[i] = I.pSet L[i] := by simp [← hLmap]
    have h2 : l[i + 1] = I.pSet L[i + 1] := by simp [← hLmap]
    rw [h1, h2] at hcov
    exact (isCover_pSetRing_iff_isStrictSuccessor
      (hLst _ (List.getElem_mem ..)) (hLst _ (List.getElem_mem ..))).1 hcov
  exact ⟨L, hLmap, hLst, hLstep⟩

/-- Helper: every `D : MinimalDiff` appears at a unique position `idx` on any maximal chain `l`,
with `l[idx + 1] \ l[idx] = D.val`. -/
theorem idxOf_minimalDiff_spec {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M}
    {l : List (Finset (A × B))} (hl : (I.pSetRing hne).IsMaximalChain l)
    (D : (I.pSetRing hne).MinimalDiff) :
    let idx := (RingOfSets.chainDiffList l).idxOf D.val
    ∃ hi : idx + 1 < l.length, l[idx + 1] \ l[idx] = D.val := by
  classical
  obtain ⟨p, hpJ, hp_eq⟩ := exists_joinIrred_of_minimalDiff D
  have hlen_pos : 0 < l.length := List.length_pos_iff.2 hl.1.1
  have h0 : l[0]'hlen_pos = (I.pSetRing hne).botElem := by
    have hh := hl.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen_pos, Option.some.injEq] at hh
    exact hh
  have hlast : l[l.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = (I.pSetRing hne).topElem := by
    have hh := hl.2.2
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt hlen_pos Nat.one_pos), Option.some.injEq] at hh
    exact hh
  have hp_mem : p ∈ (I.pSetRing hne).sets :=
    (I.pSetRing hne).subset_of_mem_irreducibles ((I.pSetRing hne).mem_joinIrreducibles_iff.1 hpJ).1
  have hp_top : p ⊆ l[l.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) :=
    hlast.symm ▸ (I.pSetRing hne).subset_topElem hp_mem
  have hp_not_bot : ¬ p ⊆ l[0]'hlen_pos := fun hsub =>
    ((I.pSetRing hne).mem_joinIrreducibles_iff.1 hpJ).2
      (Finset.Subset.antisymm (h0 ▸ hsub) ((I.pSetRing hne).botElem_subset hp_mem))
  let S := (Finset.range l.length).filter fun k => ∃ hk : k < l.length, p ⊆ l[k]'hk
  have hS_ne : S.Nonempty := ⟨l.length - 1, Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.sub_lt hlen_pos Nat.one_pos),
      Nat.sub_lt hlen_pos Nat.one_pos, hp_top⟩⟩
  obtain ⟨k, hk_mem, hk_min⟩ : ∃ k ∈ S, ∀ j ∈ S, k ≤ j :=
    ⟨S.min' hS_ne, Finset.min'_mem S hS_ne, fun j hj => Finset.min'_le S j hj⟩
  obtain ⟨-, hk_lt, hpk⟩ := Finset.mem_filter.1 hk_mem
  have hk_pos : 0 < k := by
    by_contra h0k; have : k = 0 := by omega
    subst this; exact hp_not_bot hpk
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hpi_not : ¬ p ⊆ l[i]'(by omega) := fun hsub =>
    Nat.not_lt_of_ge (hk_min i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      by omega, hsub⟩)) (Nat.lt_succ_self i)
  have hcov := hl.1.2.2 i hk_lt
  have hmem_list : D.val ∈ RingOfSets.chainDiffList l :=
    RingOfSets.mem_chainDiffList_iff.2 ⟨i, hk_lt,
      ((I.pSetRing hne).sdiff_eq_joinIrredDiff_of_isCover hcov hpJ hpk hpi_not).trans hp_eq⟩
  have hlen := RingOfSets.length_chainDiffList l
  have hlt : (RingOfSets.chainDiffList l).idxOf D.val < (RingOfSets.chainDiffList l).length :=
    List.idxOf_lt_length_iff.2 hmem_list
  have hget := List.getElem_idxOf hlt
  have hi : (RingOfSets.chainDiffList l).idxOf D.val + 1 < l.length := by omega
  refine ⟨hi, ?_⟩
  rw [← RingOfSets.getElem_chainDiffList l _ hlt, hget]

/-- Soundness of `RotEdge`: every Type 1 or Type 2 edge `(D', D)` satisfies `DiffPrec D' D`. -/
theorem diffPrec_of_rotEdge {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M}
    {D' D : (I.pSetRing hne).MinimalDiff} (hedge : I.RotEdge hne D' D) :
    (I.pSetRing hne).DiffPrec D'.val D.val := by
  refine ⟨D'.mem, D.mem, fun l hl => ?_⟩
  obtain ⟨L, hLmap, hLst, hLstep⟩ := lift_maximalChain hl
  obtain ⟨hi', hdiff'⟩ := idxOf_minimalDiff_spec hl D'
  obtain ⟨hi, hdiff⟩ := idxOf_minimalDiff_spec hl D
  set i' := (RingOfSets.chainDiffList l).idxOf D'.val
  set i := (RingOfSets.chainDiffList l).idxOf D.val
  have hlenL : L.length = l.length := by rw [← hLmap, List.length_map]
  have hcov' : I.IsStrictSuccessor L[i'] L[i' + 1] := hLstep i' (by omega)
  have hcov : I.IsStrictSuccessor L[i] L[i + 1] := hLstep i (by omega)
  have hd' : I.pSet (L[i' + 1]'(by omega)) \ I.pSet (L[i']'(by omega)) = D'.val := by
    have h1 : l[i' + 1]'(by omega) = I.pSet (L[i' + 1]'(by omega)) := by simp [← hLmap]
    have h2 : l[i']'(by omega) = I.pSet (L[i']'(by omega)) := by simp [← hLmap]
    rw [← h1, ← h2]; exact hdiff'
  have hd : I.pSet (L[i + 1]'(by omega)) \ I.pSet (L[i]'(by omega)) = D.val := by
    have h1 : l[i + 1]'(by omega) = I.pSet (L[i + 1]'(by omega)) := by simp [← hLmap]
    have h2 : l[i]'(by omega) = I.pSet (L[i]'(by omega)) := by simp [← hLmap]
    rw [← h1, ← h2]; exact hdiff
  have hdom_mono : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < L.length),
      I.Dominates (L[a]'(by omega)) (L[b]'hb) := by
    intro a b hab hb
    have hsub := (I.pSetRing hne).saturatedChain_mono hl.1 hab (by omega)
    have h1 : l[a]'(by omega) = I.pSet (L[a]'(by omega)) := by simp [← hLmap]
    have h2 : l[b]'(by omega) = I.pSet (L[b]'hb) := by simp [← hLmap]
    rw [h1, h2] at hsub
    exact (pSet_subset_iff_dominates (hLst _ (List.getElem_mem ..))
      (hLst _ (List.getElem_mem ..))).1 hsub
  rcases hedge with ⟨m, w, hplus', hminus⟩ | ⟨hneD, m, w, hmwD, hnotP, m₁, m₂, hm1, hm2, hw_le,
    hw_lt⟩
  · obtain ⟨hL'1, hL'0⟩ := (mem_rotPlus_iff hcov' hd').1 hplus'
    obtain ⟨hL0, hL1⟩ := (mem_rotMinus_iff hcov hd).1 hminus
    by_contra hge; push Not at hge
    rcases Nat.eq_or_lt_of_le hge with heq | hlt
    · have : L[i] = L[i'] := by congr 1
      rw [← this] at hL'0
      exact hL'0 hL0
    · have hdom_step := hdom_mono (show i + 1 ≤ i' by omega) (by omega) m
      have hdom_next := hcov.2.2.1.1 m
      have hdom_prev := hcov'.2.2.1.1 m
      cases hLi1 : L[i + 1] m with
      | none =>
        have hsame := same_matchedMen_of_isSuperStable hcov.1 hcov.2.1
        have hmem : m ∈ matchedMen L[i] := by simp [hL0]
        rw [hsame] at hmem; simp [hLi1] at hmem
      | some wa =>
        cases hLi' : L[i'] m with
        | none =>
          have hsame := same_matchedMen_of_isSuperStable hcov'.1 hcov'.2.1
          have hmem : m ∈ matchedMen L[i' + 1] := by simp [hL'1]
          rw [← hsame] at hmem; simp [hLi'] at hmem
        | some wb =>
          rw [hL0, hLi1] at hdom_next
          rw [hLi1, hLi'] at hdom_step
          rw [hLi', hL'1] at hdom_prev
          have hne_a : w ≠ wa := fun h => hL1 (hLi1.trans (congrArg some h.symm))
          have hlt_a : I.manRank m w < I.manRank m wa := Nat.lt_of_le_of_ne hdom_next fun h =>
            hne_a (eq_of_manIndiff_isSuperStable hcov.1 hcov.2.1 hL0 hLi1 h)
          have : I.manRank m wa ≤ I.manRank m wb := hdom_step
          have : I.manRank m wb ≤ I.manRank m w := hdom_prev
          omega
  · by_contra hge; push Not at hge
    have hne_idx : i ≠ i' := fun heq => by
      have hval : D.val = D'.val := by rw [← hd, ← hd']; simp only [heq]
      exact hneD (RingOfSets.MinimalDiff.ext hval.symm)
    have hlt_idx : i + 1 ≤ i' := by omega
    obtain ⟨hL'0, -⟩ := (mem_rotMinus_iff hcov' hd').1 hm1
    have hmw_sdiff : (m, w) ∈ I.pSet L[i + 1] \ I.pSet L[i] := hd.symm ▸ hmwD
    obtain ⟨hadj, hm_pref⟩ := mem_pSet.1 (Finset.mem_sdiff.1 hmw_sdiff).1
    have hne_Lm : L[i + 1] m ≠ some w := by
      intro hmem
      have hMm : L[i] m ≠ some w := fun h0 =>
        (Finset.mem_sdiff.1 hmw_sdiff).2 (mem_pSet.2 ⟨hadj, by rw [h0]; exact le_rfl⟩)
      exact hnotP ((mem_rotPlus_iff hcov hd).2 ⟨hmem, hMm⟩)
    have hw_dom := womanOptWeakPref_of_dominates (hLst _ (List.getElem_mem ..))
      (hLst _ (List.getElem_mem ..)) (hdom_mono hlt_idx (by omega)) w
    have hL'0w : (L[i']).symm w = some m₁ := L[i'].eq_some_iff.2 hL'0
    rw [hL'0w] at hw_dom
    have hw_pref : I.WomanWeakPrefOpt w m (L[i + 1].symm w) := by
      cases hLw : L[i + 1].symm w with
      | none => trivial
      | some ma => rw [hLw] at hw_dom; exact le_trans hw_le hw_dom
    exact hcov.2.1.2 m w ⟨hadj, hne_Lm, hm_pref, hw_pref⟩

/-- Helper: given a maximal chain `L` and per-agent step indices `(manIdx, womanIdx)` satisfying
the `U`-prefix and `P`-set characterizations for a `RotEdge`-closed set `U`, the resulting
matching `M_U` is super-stable. -/
private theorem isSuperStable_of_rotClosed_idx {I : SMTIInstance A B}
    {hne : ∃ M, I.IsSuperStable M} {U : Finset ((I.pSetRing hne).MinimalDiff)}
    (hclosed : ∀ D' D, D ∈ U → I.RotEdge hne D' D → D' ∈ U)
    {L : List (A ≃. B)} (hLne : L ≠ []) {M₀ M_z : A ≃. B}
    (hM₀ : I.IsManOptimal M₀) (hM_z : I.IsWomanOptimal M_z)
    (hL0 : L[0]'(List.length_pos_iff.2 hLne) = M₀)
    (hLz : L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hLne) Nat.one_pos) = M_z)
    (hLst : ∀ M ∈ L, I.IsSuperStable M)
    (hLstep : ∀ (i : ℕ) (hi : i + 1 < L.length), I.IsStrictSuccessor L[i] L[i + 1])
    (hL_mono : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < L.length),
      I.Dominates (L[a]'(by omega)) (L[b]'hb))
    (diffAt : ∀ j : ℕ, j + 1 < L.length → (I.pSetRing hne).MinimalDiff)
    (hdiffAt_val : ∀ j (hj : j + 1 < L.length),
      (diffAt j hj).val = I.pSet (L[j + 1]'hj) \ I.pSet (L[j]'(by omega)))
    (hex_idx : ∀ D : (I.pSetRing hne).MinimalDiff,
      ∃ j : ℕ, ∃ hj : j + 1 < L.length, I.pSet (L[j + 1]'hj) \ I.pSet (L[j]'(by omega)) = D.val)
    {manIdx : A → ℕ} {womanIdx : B → ℕ}
    (hmanIdx_lt : ∀ m, manIdx m < L.length) (hwomanIdx_lt : ∀ w, womanIdx w < L.length)
    (hman_prefix : ∀ m j (hj : j + 1 < L.length), L[j] m ≠ L[j + 1] m →
      (diffAt j hj ∈ U ↔ j < manIdx m))
    (hwoman_prefix : ∀ w j (hj : j + 1 < L.length), L[j].symm w ≠ L[j + 1].symm w →
      (diffAt j hj ∈ U ↔ j < womanIdx w))
    {M_U : A ≃. B}
    (hMU_m : ∀ m, M_U m = (L[manIdx m]'(hmanIdx_lt m)) m)
    (hMU_w : ∀ w, M_U.symm w = (L[womanIdx w]'(hwomanIdx_lt w)).symm w)
    (hpSet_MU : I.pSet M_U = (I.pSetRing hne).botElem ∪ U.biUnion fun D => D.val) :
    I.IsSuperStable M_U := by
  classical
  have hMU_valid : I.IsValidMatching M_U := fun m w hmw => by
    rw [hMU_m m] at hmw
    exact (hLst _ (List.getElem_mem ..)).1 m w hmw
  refine ⟨hMU_valid, fun m w ⟨hadj, hne_mw, hm_pref, hw_pref⟩ => ?_⟩
  have hmw_MU : (m, w) ∈ I.pSet M_U := mem_pSet.2 ⟨hadj, hm_pref⟩
  rw [hpSet_MU, Finset.mem_union, Finset.mem_biUnion, ← pSet_manOptimal_eq_botElem hM₀] at hmw_MU
  rcases hmw_MU with hbot | ⟨D, hDU, hmwD⟩
  · -- Case A: `(m, w) ∈ I.pSet M₀`.
    have hw_imp0 := womanOptWeakPref_of_dominates (hLst _ (List.getElem_mem ..))
      (hLst _ (List.getElem_mem ..)) (hL_mono (Nat.zero_le (womanIdx w)) (hwomanIdx_lt w)) w
    rw [hL0] at hw_imp0
    rw [hMU_w w] at hw_pref
    by_cases hM₀m : M₀ m = some w
    · have hne0 : M₀ m ≠ (L[manIdx m]'(hmanIdx_lt m)) m :=
        fun h => hne_mw ((hMU_m m).trans (h.symm.trans hM₀m))
      let firstM := (Finset.range (manIdx m)).filter fun j =>
        ∃ hj : j + 1 < L.length, L[j] m ≠ L[j + 1] m
      have hfm_ne : firstM.Nonempty := by
        by_contra hempty
        have hconst : ∀ s (hs : s ≤ manIdx m),
            (L[0]'(List.length_pos_iff.2 hLne)) m =
            (L[s]'(by have := hmanIdx_lt m; omega)) m := by
          intro s hs
          induction s with
          | zero => rfl
          | succ s ihs =>
            have hnot : s ∉ firstM := fun hm => hempty ⟨s, hm⟩
            have hseq : (L[s]'(by have := hmanIdx_lt m; omega)) m =
                (L[s + 1]'(by have := hmanIdx_lt m; omega)) m := by
              by_contra hnes
              exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
                by have := hmanIdx_lt m; omega, hnes⟩)
            exact (ihs (by omega)).trans hseq
        exact hne0 (hL0 ▸ hconst (manIdx m) le_rfl)
      obtain ⟨j, hj_mem, hj_min⟩ : ∃ j ∈ firstM, ∀ t ∈ firstM, j ≤ t :=
        ⟨firstM.min' hfm_ne, Finset.min'_mem firstM hfm_ne, fun t ht => Finset.min'_le firstM t ht⟩
      obtain ⟨hj_lt, hj_len, hne_j⟩ := Finset.mem_filter.1 hj_mem
      have hj_lt' : j < manIdx m := Finset.mem_range.1 hj_lt
      have hEq0 : M₀ m = (L[j]'(by omega)) m := by
        rw [← hL0]
        have hconst : ∀ s (hs : s ≤ j),
            (L[0]'(List.length_pos_iff.2 hLne)) m = (L[s]'(by omega)) m := by
          intro s hs
          induction s with
          | zero => rfl
          | succ s ihs =>
            have hnot : s ∉ firstM := fun hm => Nat.not_lt_of_ge (hj_min s hm) (by omega)
            have hseq : (L[s]'(by omega)) m = (L[s + 1]'(by omega)) m := by
              by_contra hnes
              exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, hnes⟩)
            exact (ihs (by omega)).trans hseq
        exact hconst j le_rfl
      have hLjm : (L[j]'(by omega)) m = some w := hEq0.symm.trans hM₀m
      have hUj : diffAt j hj_len ∈ U := (hman_prefix m j hj_len hne_j).2 (Finset.mem_range.1 hj_lt)
      have hne_wj : L[j].symm w ≠ L[j + 1].symm w := fun heq =>
        hne_j (hLjm.trans (L[j + 1].eq_some_iff.1 (heq.symm.trans (L[j].eq_some_iff.2 hLjm))).symm)
      have hj_lt_w : j < womanIdx w := (hwoman_prefix w j hj_len hne_wj).1 hUj
      have hw_step := womanOptWeakPref_of_dominates (hLstep j hj_len).1 (hLstep j hj_len).2.1
        (hLstep j hj_len).2.2.1.1 w
      have hw_aft := womanOptWeakPref_of_dominates (hLst _ (List.getElem_mem ..))
        (hLst _ (List.getElem_mem ..))
        (hL_mono (show j + 1 ≤ womanIdx w by omega) (hwomanIdx_lt w)) w
      have hLjw : L[j].symm w = some m := L[j].eq_some_iff.2 hLjm
      cases hLj1w : L[j + 1].symm w with
      | none =>
        have hsame := same_matchedWomen_of_isSuperStable (hLstep j hj_len).1 (hLstep j hj_len).2.1
        have hmem : w ∈ matchedWomen L[j] := by simp [hLjw]
        rw [hsame] at hmem; simp [hLj1w] at hmem
      | some m₁ =>
        cases hLww : (L[womanIdx w]'(hwomanIdx_lt w)).symm w with
        | none => rw [hLj1w, hLww] at hw_aft; exact False.elim hw_aft
        | some mw =>
          rw [hLjw, hLj1w] at hw_step
          rw [hLj1w, hLww] at hw_aft
          rw [hLww] at hw_pref
          have hne_m1 : m₁ ≠ m := fun h => hne_wj (hLjw.trans (hLj1w.trans (congrArg some h)).symm)
          have hlt_1 : I.womanRank w m₁ < I.womanRank w m := Nat.lt_of_le_of_ne hw_step fun h =>
            hne_m1 (eq_of_womanIndiff_isSuperStable (hLstep j hj_len).2.1
              (hLstep j hj_len).1 hLj1w hLjw h)
          have : I.womanRank w mw ≤ I.womanRank w m₁ := hw_aft
          have : I.womanRank w m ≤ I.womanRank w mw := hw_pref
          omega
    · have hw0 : I.WomanWeakPrefOpt w m (M₀.symm w) := by
        cases hM₀w : M₀.symm w with
        | none => trivial
        | some m₀ =>
          rw [hM₀w] at hw_imp0
          cases hLww : (L[womanIdx w]'(hwomanIdx_lt w)).symm w with
          | none => rw [hLww] at hw_imp0; exact False.elim hw_imp0
          | some mw => rw [hLww] at hw_imp0 hw_pref; exact le_trans hw_pref hw_imp0
      exact hM₀.1.2 m w ⟨hadj, hM₀m, (mem_pSet.1 hbot).2, hw0⟩
  · -- Case B: `(m, w) ∈ D.val` for some `D ∈ U`.
    obtain ⟨j, hj_len, hdiff_j⟩ := hex_idx D
    have hD_eq : diffAt j hj_len = D :=
      RingOfSets.MinimalDiff.ext ((hdiffAt_val j hj_len).trans hdiff_j)
    have hmw_s : (m, w) ∈ I.pSet (L[j + 1]'hj_len) \ I.pSet (L[j]'(by omega)) :=
      hdiff_j.symm ▸ hmwD
    have hne_j : L[j] m ≠ L[j + 1] m :=
      (moved_man_iff_mem_pSet_sdiff (hLstep j hj_len) m).2 ⟨w, hmw_s⟩
    have hj_lt_m : j < manIdx m := (hman_prefix m j hj_len hne_j).1 (hD_eq.symm ▸ hDU)
    by_cases hplus : (m, w) ∈ I.rotPlus hne D
    · -- `(m, w) ∈ D⁺` and `M_U m ≠ some w`, so `m` moves again after `j` inside `U`.
      obtain ⟨hLj1m, -⟩ := (mem_rotPlus_iff (hLstep j hj_len) hdiff_j).1 hplus
      have hne_aft : L[j + 1] m ≠ (L[manIdx m]'(hmanIdx_lt m)) m := fun h =>
        hne_mw ((hMU_m m).trans (h.symm.trans hLj1m))
      let aftM := (Finset.range (manIdx m)).filter fun s =>
        j + 1 ≤ s ∧ ∃ hs : s + 1 < L.length, L[s] m ≠ L[s + 1] m
      have haft_ne : aftM.Nonempty := by
        by_contra hempty
        have hconst : ∀ s (h1 : j + 1 ≤ s) (h2 : s ≤ manIdx m),
            L[j + 1] m = (L[s]'(by have := hmanIdx_lt m; omega)) m := by
          intro s h1 h2
          induction s with
          | zero => omega
          | succ s ihs =>
            rcases Nat.eq_or_lt_of_le h1 with heq | hlt
            · simp only [heq]
            · have hnot : s ∉ aftM := fun hm => hempty ⟨s, hm⟩
              have hseq : (L[s]'(by have := hmanIdx_lt m; omega)) m =
                  (L[s + 1]'(by have := hmanIdx_lt m; omega)) m := by
                by_contra hnes
                exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega,
                  by have := hmanIdx_lt m; omega, hnes⟩)
              exact (ihs (by omega) (by omega)).trans hseq
        exact hne_aft (hconst (manIdx m) (by omega) le_rfl)
      obtain ⟨s, hs_mem, hs_min⟩ : ∃ s ∈ aftM, ∀ t ∈ aftM, s ≤ t :=
        ⟨aftM.min' haft_ne, Finset.min'_mem aftM haft_ne, fun t ht => Finset.min'_le aftM t ht⟩
      obtain ⟨hs_lt, hj1_le_s, hs_len, hnes⟩ := Finset.mem_filter.1 hs_mem
      have hs_lt' : s < manIdx m := Finset.mem_range.1 hs_lt
      have hEq_js : L[j + 1] m = (L[s]'(by omega)) m := by
        have hconst : ∀ t (h1 : j + 1 ≤ t) (h2 : t ≤ s), L[j + 1] m = (L[t]'(by omega)) m := by
          intro t h1 h2
          induction t with
          | zero => omega
          | succ t iht =>
            rcases Nat.eq_or_lt_of_le h1 with heq | hlt
            · simp only [heq]
            · have hnot : t ∉ aftM := fun hm => Nat.not_lt_of_ge (hs_min t hm) (by omega)
              have hseq : (L[t]'(by omega)) m = (L[t + 1]'(by omega)) m := by
                by_contra hnet
                exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega,
                  hnet⟩)
              exact (iht (by omega) (by omega)).trans hseq
        exact hconst s hj1_le_s le_rfl
      have hLsm : (L[s]'(by omega)) m = some w := hEq_js.symm.trans hLj1m
      have hUs : diffAt s hs_len ∈ U := (hman_prefix m s hs_len hnes).2 (Finset.mem_range.1 hs_lt)
      have hne_ws : L[s].symm w ≠ L[s + 1].symm w := fun heq =>
        hnes (hLsm.trans (L[s + 1].eq_some_iff.1 (heq.symm.trans (L[s].eq_some_iff.2 hLsm))).symm)
      have hs_lt_w : s < womanIdx w := (hwoman_prefix w s hs_len hne_ws).1 hUs
      have hw_step := womanOptWeakPref_of_dominates (hLstep s hs_len).1 (hLstep s hs_len).2.1
        (hLstep s hs_len).2.2.1.1 w
      have hw_aft := womanOptWeakPref_of_dominates (hLst _ (List.getElem_mem ..))
        (hLst _ (List.getElem_mem ..))
        (hL_mono (show s + 1 ≤ womanIdx w by omega) (hwomanIdx_lt w)) w
      have hLsw : L[s].symm w = some m := L[s].eq_some_iff.2 hLsm
      rw [hMU_w w] at hw_pref
      cases hLs1w : L[s + 1].symm w with
      | none =>
        have hsame := same_matchedWomen_of_isSuperStable (hLstep s hs_len).1 (hLstep s hs_len).2.1
        have hmem : w ∈ matchedWomen L[s] := by simp [hLsw]
        rw [hsame] at hmem; simp [hLs1w] at hmem
      | some m₁ =>
        cases hLww : (L[womanIdx w]'(hwomanIdx_lt w)).symm w with
        | none => rw [hLs1w, hLww] at hw_aft; exact False.elim hw_aft
        | some mw =>
          rw [hLsw, hLs1w] at hw_step; rw [hLs1w, hLww] at hw_aft; rw [hLww] at hw_pref
          have hne_m1 : m₁ ≠ m := fun h => hne_ws (hLsw.trans (hLs1w.trans (congrArg some h)).symm)
          have hlt_1 : I.womanRank w m₁ < I.womanRank w m := Nat.lt_of_le_of_ne hw_step fun h =>
            hne_m1 (eq_of_womanIndiff_isSuperStable (hLstep s hs_len).2.1
              (hLstep s hs_len).1 hLs1w hLsw h)
          have : I.womanRank w mw ≤ I.womanRank w m₁ := hw_aft
          have : I.womanRank w m ≤ I.womanRank w mw := hw_pref
          omega
    · -- `(m, w) ∈ D.val \ D⁺`: find the crossing rotation `D' ∉ U` moving `w` strictly above `m`!
      have hMz_not_w : M_z m ≠ some w := by
        intro hMzm
        have hdom_z := dominates_womanOptimal (hLstep j hj_len).2.1 hM_z m
        obtain ⟨-, w₁, w₂, hm1, hm2, -, hle_w2⟩ := (mem_minimalDiff_val_iff D).1 hmwD
        obtain ⟨hLj1m, hLjm⟩ := (mem_rotPlus_iff (hLstep j hj_len) hdiff_j).1 hm2
        rw [hLj1m, hMzm] at hdom_z
        have heq_w : w₂ = w := eq_of_manIndiff_isSuperStable (hLstep j hj_len).2.1 hM_z.1 hLj1m hMzm
          (le_antisymm hdom_z hle_w2)
        exact hplus (heq_w ▸ hm2)
      have hmw_z : I.ManWeakPrefOpt m w (M_z m) := by
        have hdom_z := dominates_womanOptimal (hLstep j hj_len).2.1 hM_z m
        have hok := (mem_pSet.1 (Finset.mem_sdiff.1 hmw_s).1).2
        cases hLj1 : L[j + 1] m <;> cases hMzm : M_z m <;>
          simp only [hLj1, hMzm, manWeakPrefOpt_none, manWeakPrefOpt_some,
            manOptWeakPref_none_right, manOptWeakPref_none_some,
            manOptWeakPref_some_some] at hok hdom_z ⊢
        exact le_trans hok hdom_z
      have hnot_wz : ¬ I.WomanWeakPrefOpt w m (M_z.symm w) := fun hwz =>
        hM_z.1.2 m w ⟨hadj, hMz_not_w, hmw_z, hwz⟩
      rw [hMU_w w] at hw_pref
      let wCross := (Finset.range (L.length - 1)).filter fun s =>
        womanIdx w ≤ s ∧ ∃ hs : s + 1 < L.length,
          I.WomanWeakPrefOpt w m ((L[s]'(by omega)).symm w) ∧
          ¬ I.WomanWeakPrefOpt w m ((L[s + 1]'hs).symm w)
      have hwCross_ne : wCross.Nonempty := by
        by_contra hempty
        have hall : ∀ k, womanIdx w ≤ k → (hk : k < L.length) →
            I.WomanWeakPrefOpt w m ((L[k]'hk).symm w) := by
          intro k h1 hk
          induction k with
          | zero => simpa [Nat.le_zero.1 h1] using hw_pref
          | succ k ihk =>
            rcases Nat.eq_or_lt_of_le h1 with heq | hlt
            · simpa [← heq] using hw_pref
            · by_contra hno
              exact hempty ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, hk,
                ihk (by omega) (by omega), hno⟩⟩
        exact hnot_wz (hLz ▸ hall (L.length - 1) (by have := hwomanIdx_lt w; omega)
          (Nat.sub_lt (List.length_pos_iff.2 hLne) Nat.one_pos))
      obtain ⟨s, hs_mem⟩ := hwCross_ne
      obtain ⟨_, hw_le_s, hs_len, hok_s, hno_s1⟩ := Finset.mem_filter.1 hs_mem
      have hne_ws : L[s].symm w ≠ L[s + 1].symm w := fun heq => hno_s1 (heq ▸ hok_s)
      have hnotU_s : diffAt s hs_len ∉ U := fun hU =>
        Nat.not_lt_of_ge hw_le_s ((hwoman_prefix w s hs_len hne_ws).1 hU)
      cases hLs1w : L[s + 1].symm w with
      | none => exact hno_s1 (by rw [hLs1w]; trivial)
      | some m₂ =>
        cases hLsw : L[s].symm w with
        | none =>
          have hsame := same_matchedWomen_of_isSuperStable (hLstep s hs_len).1 (hLstep s hs_len).2.1
          have hmem : w ∈ matchedWomen L[s + 1] := by simp [hLs1w]
          rw [← hsame] at hmem; simp [hLsw] at hmem
        | some m₁ =>
          rw [hLsw] at hok_s
          rw [hLs1w] at hno_s1
          have hm1_in : (m₁, w) ∈ I.rotMinus hne (diffAt s hs_len) :=
            (mem_rotMinus_iff (hLstep s hs_len) (hdiffAt_val s hs_len).symm).2
              ⟨L[s].eq_some_iff.1 hLsw, fun h => hne_ws (hLsw.trans (L[s +
                1].eq_some_iff.2 h).symm)⟩
          have hm2_in : (m₂, w) ∈ I.rotPlus hne (diffAt s hs_len) :=
            (mem_rotPlus_iff (hLstep s hs_len) (hdiffAt_val s hs_len).symm).2
              ⟨L[s + 1].eq_some_iff.1 hLs1w,
                fun h => hne_ws ((L[s].eq_some_iff.2 h).trans hLs1w.symm)⟩
          have hne_Ds : diffAt s hs_len ≠ D := fun heq => hnotU_s (heq.symm ▸ hDU)
          have hedge2 : I.RotEdge hne (diffAt s hs_len) D :=
            Or.inr ⟨hne_Ds, m, w, hmwD, hplus, m₁, m₂, hm1_in, hm2_in, hok_s,
              Nat.lt_of_not_ge hno_s1⟩
          exact hnotU_s (hclosed _ _ hDU hedge2)

/-- Helper: every `RotEdge`-closed finset `U` of minimal differences corresponds to a genuine
super-stable matching `M_U` with `I.pSet M_U = botElem ∪ U.biUnion (·.val)`. -/
theorem exists_superStable_of_rotEdge_closed {I : SMTIInstance A B}
    {hne : ∃ M, I.IsSuperStable M} (U : Finset ((I.pSetRing hne).MinimalDiff))
    (hclosed : ∀ D' D, D ∈ U → I.RotEdge hne D' D → D' ∈ U) :
    ∃ M : A ≃. B, I.IsSuperStable M ∧
      I.pSet M = (I.pSetRing hne).botElem ∪ U.biUnion fun D => D.val := by
  classical
  obtain ⟨L, hLalg, hLmax⟩ := I.computeMaximalSequence_isMaximalChain hne
  obtain ⟨hLne, ⟨M₀, hLhead, hM₀⟩, ⟨M_z, hLlast, hM_z⟩, hLst, hLstep⟩ :=
    (I.computeMaximalSequence_spec).1 L hLalg
  set l := L.map I.pSet
  have hlenL : L.length = l.length := by simp [l]
  have hL0 : L[0]'(List.length_pos_iff.2 hLne) = M₀ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_iff.2 hLne),
      Option.some.injEq] at hLhead
    exact hLhead
  have hLz : L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hLne) Nat.one_pos) = M_z := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem
      (Nat.sub_lt (List.length_pos_iff.2 hLne) Nat.one_pos), Option.some.injEq] at hLlast
    exact hLlast
  have hL_mono : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < L.length),
      I.Dominates (L[a]'(by omega)) (L[b]'hb) := by
    intro a b hab hb
    have hsub := (I.pSetRing hne).saturatedChain_mono hLmax.1 hab (by omega)
    have h1 : l[a]'(by omega) = I.pSet (L[a]'(by omega)) := by simp [l]
    have h2 : l[b]'(by omega) = I.pSet (L[b]'hb) := by simp [l]
    rw [h1, h2] at hsub
    exact (pSet_subset_iff_dominates (hLst _ (List.getElem_mem ..))
      (hLst _ (List.getElem_mem ..))).1 hsub
  -- Map each `D : MinimalDiff` to its unique index `idx D` on `L`.
  let idx : (I.pSetRing hne).MinimalDiff → ℕ := fun D => (RingOfSets.chainDiffList l).idxOf D.val
  have hidx_lt : ∀ D, idx D + 1 < L.length := fun D => by
    have h1 := (idxOf_minimalDiff_spec hLmax D).1
    change idx D + 1 < l.length at h1
    omega
  have hidx_diff : ∀ D, I.pSet (L[idx D + 1]'(hidx_lt D)) \
      I.pSet (L[idx D]'(by have := hidx_lt D; omega)) = D.val := fun D => by
    have h1 : l[idx D + 1]'(by have := hidx_lt D; omega) =
        I.pSet (L[idx D + 1]'(hidx_lt D)) := by simp [l]
    have h2 : l[idx D]'(by have := hidx_lt D; omega) =
        I.pSet (L[idx D]'(by have := hidx_lt D; omega)) := by simp [l]
    rw [← h1, ← h2]
    exact (idxOf_minimalDiff_spec hLmax D).2
  have hidx_inj : Function.Injective idx := fun D₁ D₂ heq => by
    apply RingOfSets.MinimalDiff.ext
    rw [← hidx_diff D₁, ← hidx_diff D₂]; simp only [heq]
  -- For any step `j + 1 < L.length`, recover the corresponding `MinimalDiff`.
  let diffAt : ∀ j : ℕ, j + 1 < L.length → (I.pSetRing hne).MinimalDiff := fun j hj =>
    ⟨I.pSet (L[j + 1]'hj) \ I.pSet (L[j]'(by omega)),
      (I.pSetRing hne).mem_minimalDifferences_iff.2 ⟨I.pSet (L[j]'(by omega)), I.pSet (L[j + 1]'hj),
        (isCover_pSetRing_iff_isStrictSuccessor (hLst _ (List.getElem_mem ..))
          (hLst _ (List.getElem_mem ..))).2 (hLstep j hj), rfl⟩⟩
  have hidx_diffAt : ∀ j (hj : j + 1 < L.length), idx (diffAt j hj) = j := by
    intro j hj
    have hnodup := (I.pSetRing hne).chainDiffList_nodup_of_saturatedChain hLmax.1
    have hlen_d := RingOfSets.length_chainDiffList l
    have hj' : j < (RingOfSets.chainDiffList l).length := by omega
    have hget : (RingOfSets.chainDiffList l)[j]'hj' = (diffAt j hj).val := by
      rw [RingOfSets.getElem_chainDiffList l j hj']
      simp [l, diffAt]
    dsimp only [idx]
    rw [← hget]
    exact List.Nodup.idxOf_getElem hnodup j hj'
  -- Step-order Type 1 closure for men and women along `L`:
  have hman_step_closed : ∀ m (j₁ j₂ : ℕ) (hj₁ : j₁ + 1 < L.length) (hj₂ : j₂ + 1 < L.length),
      j₁ < j₂ → L[j₁] m ≠ L[j₁ + 1] m → L[j₂] m ≠ L[j₂ + 1] m →
      diffAt j₂ hj₂ ∈ U → diffAt j₁ hj₁ ∈ U := by
    intro m j₁ j₂ hj₁ hj₂ hlt hne1 hne2 hU2
    -- Strong induction on `j₂ - j₁` finding the last step before `j₂` where `m` moved.
    suffices ∀ d (a b : ℕ) (ha : a + 1 < L.length) (hb : b + 1 < L.length),
        b - a = d → a < b → L[a] m ≠ L[a + 1] m → L[b] m ≠ L[b + 1] m →
        diffAt b hb ∈ U → diffAt a ha ∈ U by
      exact this (j₂ - j₁) j₁ j₂ hj₁ hj₂ rfl hlt hne1 hne2 hU2
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b ha hb hd hab hnea hneb hUb
      let prevs := (Finset.range b).filter fun t => a ≤ t ∧
        ∃ ht : t + 1 < L.length, L[t] m ≠ L[t + 1] m
      have hne_p : prevs.Nonempty :=
        ⟨a, Finset.mem_filter.2 ⟨Finset.mem_range.2 hab, le_rfl, ha, hnea⟩⟩
      let t := prevs.max' hne_p
      have ht_mem : t ∈ prevs := Finset.max'_mem prevs hne_p
      obtain ⟨ht_lt_b, ha_le_t, ht_len, hnet⟩ := Finset.mem_filter.1 ht_mem
      have ht_lt : t < b := Finset.mem_range.1 ht_lt_b
      have hconst : ∀ s, t + 1 ≤ s → (hs : s ≤ b) → L[t + 1] m = (L[s]'(by omega)) m := by
        intro s hts hsb
        induction s with
        | zero => omega
        | succ s ihs =>
          rcases Nat.eq_or_lt_of_le hts with heq | hlt'
          · simp only [heq]
          · have hprev := ihs (by omega) (by omega)
            have hnot : s ∉ prevs :=
              fun hm => Nat.not_lt_of_ge (Finset.le_max' prevs s hm) (by omega)
            have hs_eq : (L[s]'(by omega)) m = (L[s + 1]'(by omega)) m := by
              by_contra hne_s
              exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega,
                hne_s⟩)
            exact hprev.trans hs_eq
      have hEq_tb : L[t + 1] m = L[b] m := hconst b (by omega) le_rfl
      have hsame_b := same_matchedMen_of_isSuperStable (hLstep b hb).1 (hLstep b hb).2.1
      cases hLb : L[b] m with
      | none =>
        have hnot : m ∉ matchedMen L[b] := by simp [hLb]
        rw [hsame_b] at hnot
        exact False.elim (hneb (hLb.trans
          (Option.not_isSome_iff_eq_none.1 (by simpa using hnot)).symm))
      | some w =>
        have hLt1 : L[t + 1] m = some w := hEq_tb.trans hLb
        have hplus_t : (m, w) ∈ I.rotPlus hne (diffAt t ht_len) :=
          (mem_rotPlus_iff (hLstep t ht_len) rfl).2 ⟨hLt1, fun h => hnet (h.trans hLt1.symm)⟩
        have hminus_b : (m, w) ∈ I.rotMinus hne (diffAt b hb) :=
          (mem_rotMinus_iff (hLstep b hb) rfl).2 ⟨hLb, fun h => hneb (hLb.trans h.symm)⟩
        have hUt : diffAt t ht_len ∈ U := hclosed _ _ hUb (Or.inl ⟨m, w, hplus_t, hminus_b⟩)
        rcases Nat.eq_or_lt_of_le ha_le_t with hat | ha_lt_t
        · have heqD : diffAt a ha = diffAt t ht_len :=
            RingOfSets.MinimalDiff.ext (by simp only [hat])
          rw [heqD]; exact hUt
        · exact ih (t - a) (by omega) a t ha ht_len rfl ha_lt_t hnea hnet hUt
  have hwoman_step_closed : ∀ w (j₁ j₂ : ℕ) (hj₁ : j₁ + 1 < L.length) (hj₂ : j₂ + 1 < L.length),
      j₁ < j₂ → L[j₁].symm w ≠ L[j₁ + 1].symm w → L[j₂].symm w ≠ L[j₂ + 1].symm w →
      diffAt j₂ hj₂ ∈ U → diffAt j₁ hj₁ ∈ U := by
    intro w j₁ j₂ hj₁ hj₂ hlt hne1 hne2 hU2
    suffices ∀ d (a b : ℕ) (ha : a + 1 < L.length) (hb : b + 1 < L.length),
        b - a = d → a < b → L[a].symm w ≠ L[a + 1].symm w → L[b].symm w ≠ L[b + 1].symm w →
        diffAt b hb ∈ U → diffAt a ha ∈ U by
      exact this (j₂ - j₁) j₁ j₂ hj₁ hj₂ rfl hlt hne1 hne2 hU2
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b ha hb hd hab hnea hneb hUb
      let prevs := (Finset.range b).filter fun t =>
        a ≤ t ∧ ∃ ht : t + 1 < L.length, L[t].symm w ≠ L[t + 1].symm w
      have hne_p : prevs.Nonempty :=
        ⟨a, Finset.mem_filter.2 ⟨Finset.mem_range.2 hab, le_rfl, ha, hnea⟩⟩
      let t := prevs.max' hne_p
      have ht_mem : t ∈ prevs := Finset.max'_mem prevs hne_p
      obtain ⟨ht_lt_b, ha_le_t, ht_len, hnet⟩ := Finset.mem_filter.1 ht_mem
      have ht_lt : t < b := Finset.mem_range.1 ht_lt_b
      have hconst : ∀ s, t + 1 ≤ s → (hs : s ≤ b) → L[t + 1].symm w = (L[s]'(by omega)).symm w := by
        intro s hts hsb
        induction s with
        | zero => omega
        | succ s ihs =>
          rcases Nat.eq_or_lt_of_le hts with heq | hlt'
          · simp only [heq]
          · have hprev := ihs (by omega) (by omega)
            have hnot : s ∉ prevs :=
              fun hm => Nat.not_lt_of_ge (Finset.le_max' prevs s hm) (by omega)
            have hs_eq : (L[s]'(by omega)).symm w = (L[s + 1]'(by omega)).symm w := by
              by_contra hne_s
              exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega,
                hne_s⟩)
            exact hprev.trans hs_eq
      have hEq_tb : L[t + 1].symm w = L[b].symm w := hconst b (by omega) le_rfl
      have hsame_b := same_matchedWomen_of_isSuperStable (hLstep b hb).1 (hLstep b hb).2.1
      cases hLb : L[b].symm w with
      | none =>
        have hnot : w ∉ matchedWomen L[b] := by simp [hLb]
        rw [hsame_b] at hnot
        exact False.elim (hneb (hLb.trans
          (Option.not_isSome_iff_eq_none.1 (by simpa using hnot)).symm))
      | some m =>
        have hLt1 : L[t + 1].symm w = some m := hEq_tb.trans hLb
        have hplus_t : (m, w) ∈ I.rotPlus hne (diffAt t ht_len) :=
          (mem_rotPlus_iff (hLstep t ht_len) rfl).2 ⟨L[t + 1].eq_some_iff.1 hLt1,
            fun h => hnet ((L[t].eq_some_iff.2 h).trans hLt1.symm)⟩
        have hminus_b : (m, w) ∈ I.rotMinus hne (diffAt b hb) :=
          (mem_rotMinus_iff (hLstep b hb) rfl).2 ⟨L[b].eq_some_iff.1 hLb,
            fun h => hneb (hLb.trans (L[b + 1].eq_some_iff.2 h).symm)⟩
        have hUt : diffAt t ht_len ∈ U := hclosed _ _ hUb (Or.inl ⟨m, w, hplus_t, hminus_b⟩)
        rcases Nat.eq_or_lt_of_le ha_le_t with hat | ha_lt_t
        · have heqD : diffAt a ha = diffAt t ht_len :=
            RingOfSets.MinimalDiff.ext (by simp only [hat])
          rw [heqD]; exact hUt
        · exact ih (t - a) (by omega) a t ha ht_len rfl ha_lt_t hnea hnet hUt
  -- Define `manStep m` and `womanStep w`: the index in `{0, …, L.length - 1}` achieved by `U`.
  let manSteps (m : A) : Finset ℕ :=
    (Finset.range (L.length - 1)).filter fun j =>
      ∃ hj : j + 1 < L.length, L[j] m ≠ L[j + 1] m ∧ diffAt j hj ∈ U
  let womanSteps (w : B) : Finset ℕ :=
    (Finset.range (L.length - 1)).filter fun j =>
      ∃ hj : j + 1 < L.length, L[j].symm w ≠ L[j + 1].symm w ∧ diffAt j hj ∈ U
  let manIdx (m : A) : ℕ :=
    if h : (manSteps m).Nonempty then (manSteps m).max' h + 1 else 0
  let womanIdx (w : B) : ℕ :=
    if h : (womanSteps w).Nonempty then (womanSteps w).max' h + 1 else 0
  have hmanIdx_lt : ∀ m, manIdx m < L.length := by
    intro m; dsimp only [manIdx]; split_ifs with h
    · have hm := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.max'_mem _ h)).1
      omega
    · exact List.length_pos_iff.2 hLne
  have hwomanIdx_lt : ∀ w, womanIdx w < L.length := by
    intro w; dsimp only [womanIdx]; split_ifs with h
    · have hm := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.max'_mem _ h)).1
      omega
    · exact List.length_pos_iff.2 hLne
  -- Key prefix property: a step `j` moving `m` belongs to `U` iff `j < manIdx m`.
  have hman_prefix : ∀ m j (hj : j + 1 < L.length), L[j] m ≠ L[j + 1] m →
      (diffAt j hj ∈ U ↔ j < manIdx m) := by
    intro m j hj hne
    constructor
    · intro hU
      have hj_mem : j ∈ manSteps m :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj, hne, hU⟩
      have hne_s : (manSteps m).Nonempty := ⟨j, hj_mem⟩
      dsimp only [manIdx]; rw [dite_eq_left hne_s]
      exact Nat.lt_succ_of_le (Finset.le_max' _ j hj_mem)
    · intro hlt
      dsimp only [manIdx] at hlt; split_ifs at hlt with hne_s
      · set k := (manSteps m).max' hne_s
        obtain ⟨hk_len, hnek, hUk⟩ := (Finset.mem_filter.1 (Finset.max'_mem _ hne_s)).2
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hjk
        · exact hUk
        · exact hman_step_closed m j k hj hk_len hjk hne hnek hUk
      · omega
  have hwoman_prefix : ∀ w j (hj : j + 1 < L.length), L[j].symm w ≠ L[j + 1].symm w →
      (diffAt j hj ∈ U ↔ j < womanIdx w) := by
    intro w j hj hne
    constructor
    · intro hU
      have hj_mem : j ∈ womanSteps w :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj, hne, hU⟩
      have hne_s : (womanSteps w).Nonempty := ⟨j, hj_mem⟩
      dsimp only [womanIdx]; rw [dite_eq_left hne_s]
      exact Nat.lt_succ_of_le (Finset.le_max' _ j hj_mem)
    · intro hlt
      dsimp only [womanIdx] at hlt; split_ifs at hlt with hne_s
      · set k := (womanSteps w).max' hne_s
        obtain ⟨hk_len, hnek, hUk⟩ := (Finset.mem_filter.1 (Finset.max'_mem _ hne_s)).2
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hjk
        · exact hUk
        · exact hwoman_step_closed w j k hj hk_len hjk hne hnek hUk
      · omega
  -- Define `f m := L[manIdx m] m` and `g w := L[womanIdx w].symm w`, and prove `f m = some w ↔ g w
  -- = some m`.
  let f : A → Option B := fun m => (L[manIdx m]'(hmanIdx_lt m)) m
  let g : B → Option A := fun w => (L[womanIdx w]'(hwomanIdx_lt w)).symm w
  have hfg : ∀ m w, f m = some w ↔ g w = some m := by
    intro m w
    have hdir1 : f m = some w → g w = some m := by
      intro hf
      dsimp only [f] at hf
      have hmw_at : (L[manIdx m]'(hmanIdx_lt m)).symm w = some m :=
        (L[manIdx m]'(hmanIdx_lt m)).eq_some_iff.2 hf
      -- No step of `w` between `min` and `max` can lie on the wrong side of `U`!
      have hconst_w : ∀ a b (ha : a ≤ b) (hb : b < L.length),
          (∀ j (hj : j + 1 < L.length), a ≤ j → j < b → L[j].symm w = L[j + 1].symm w) →
          (L[a]'(by omega)).symm w = (L[b]'hb).symm w := by
        intro a b hab hb hstep
        induction b with
        | zero => have : a = 0 := Nat.le_zero.1 hab; subst this; rfl
        | succ b ihb =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · rfl
          · exact (ihb (by omega) (by omega) fun j hj h1 h2 => hstep j hj h1 (by omega)).trans
              (hstep b hb (by omega) (Nat.lt_succ_self b))
      -- Case split on `womanIdx w` vs `manIdx m`.
      by_cases hle : womanIdx w ≤ manIdx m
      · dsimp only [g]; rw [← hmw_at]
        refine hconst_w (womanIdx w) (manIdx m) hle (hmanIdx_lt m) fun j hj h1 h2 => ?_
        by_contra hne_w
        have hne_ms : (manSteps m).Nonempty := by
          dsimp only [manIdx] at h2; split_ifs at h2 with h <;> [exact h; omega]
        obtain ⟨k, hk_mem, hk_eq⟩ : ∃ k ∈ manSteps m, manIdx m = k + 1 :=
          ⟨(manSteps m).max' hne_ms, Finset.max'_mem _ hne_ms,
            by dsimp only [manIdx]; rw [dite_eq_left hne_ms]⟩
        obtain ⟨hk_len, hnek, hUk⟩ := (Finset.mem_filter.1 hk_mem).2
        have hLkw : (L[k + 1]'hk_len).symm w = some m := by simpa [hk_eq] using hmw_at
        have hne_wk : L[k].symm w ≠ L[k + 1].symm w := fun heq => by
          have := heq.trans hLkw
          exact hnek ((L[k].eq_some_iff.1 this).trans (L[k + 1].eq_some_iff.1 hLkw).symm)
        have hk_lt_w : k < womanIdx w := (hwoman_prefix w k hk_len hne_wk).1 hUk
        omega
      · push Not at hle
        -- `manIdx m < womanIdx w`, so `womanIdx w = k + 1` with `k ≥ manIdx m` and `diffAt k ∈ U`.
        have hne_ws : (womanSteps w).Nonempty := by
          dsimp only [womanIdx] at hle; split_ifs at hle with h <;> [exact h; omega]
        obtain ⟨k, hk_mem, hk_eq⟩ : ∃ k ∈ womanSteps w, womanIdx w = k + 1 :=
          ⟨(womanSteps w).max' hne_ws, Finset.max'_mem _ hne_ws,
            by dsimp only [womanIdx]; rw [dite_eq_left hne_ws]⟩
        obtain ⟨hk_len, hnek, hUk⟩ := (Finset.mem_filter.1 hk_mem).2
        -- Look at the FIRST step `s` with `manIdx m ≤ s ≤ k` where `w` changes partner!
        let aft := (Finset.range (k + 1)).filter fun s =>
          manIdx m ≤ s ∧ ∃ hs : s + 1 < L.length, L[s].symm w ≠ L[s + 1].symm w
        have haft_ne : aft.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
          by omega, hk_len, hnek⟩⟩
        obtain ⟨s, hs_mem, hs_min⟩ : ∃ s ∈ aft, ∀ j ∈ aft, s ≤ j :=
          ⟨aft.min' haft_ne, Finset.min'_mem aft haft_ne, fun j hj => Finset.min'_le aft j hj⟩
        obtain ⟨hs_lt, hm_le_s, hs_len, hnes⟩ := Finset.mem_filter.1 hs_mem
        have hs_le_k : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs_lt)
        have hEq_ms : (L[manIdx m]'(hmanIdx_lt m)).symm w = L[s].symm w :=
          hconst_w (manIdx m) s hm_le_s (by omega) fun j hj h1 h2 => by
            by_contra hnej
            have hmem : j ∈ aft := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1, hj, hnej⟩
            exact Nat.not_lt_of_ge (hs_min j hmem) h2
        have hLs_w : L[s].symm w = some m := hEq_ms.symm.trans hmw_at
        have hne_ms_s : L[s] m ≠ L[s + 1] m := fun heq => by
          have : L[s + 1] m = some w := heq.symm.trans (L[s].eq_some_iff.1 hLs_w)
          exact hnes (hLs_w.trans (L[s + 1].eq_some_iff.2 this).symm)
        have hUs : diffAt s hs_len ∈ U := (hwoman_prefix w s hs_len hnes).2 (by omega)
        have hs_lt_m : s < manIdx m := (hman_prefix m s hs_len hne_ms_s).1 hUs
        omega
    refine ⟨hdir1, fun hg => ?_⟩
    dsimp only [g] at hg
    have hwm_at : (L[womanIdx w]'(hwomanIdx_lt w)) m = some w :=
      (L[womanIdx w]'(hwomanIdx_lt w)).eq_some_iff.1 hg
    have hconst_m : ∀ a b (ha : a ≤ b) (hb : b < L.length),
        (∀ j (hj : j + 1 < L.length), a ≤ j → j < b → L[j] m = L[j + 1] m) →
        (L[a]'(by omega)) m = (L[b]'hb) m := by
      intro a b hab hb hstep
      induction b with
      | zero => have : a = 0 := Nat.le_zero.1 hab; subst this; rfl
      | succ b ihb =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · exact (ihb (by omega) (by omega) fun j hj h1 h2 => hstep j hj h1 (by omega)).trans
            (hstep b hb (by omega) (Nat.lt_succ_self b))
    by_cases hle : manIdx m ≤ womanIdx w
    · dsimp only [f]; rw [← hwm_at]
      refine hconst_m (manIdx m) (womanIdx w) hle (hwomanIdx_lt w) fun j hj h1 h2 => ?_
      by_contra hne_m
      have hne_ws : (womanSteps w).Nonempty := by
        dsimp only [womanIdx] at h2; split_ifs at h2 with h <;> [exact h; omega]
      obtain ⟨k, hk_mem, hk_eq⟩ : ∃ k ∈ womanSteps w, womanIdx w = k + 1 :=
        ⟨(womanSteps w).max' hne_ws, Finset.max'_mem _ hne_ws,
          by dsimp only [womanIdx]; rw [dite_eq_left hne_ws]⟩
      obtain ⟨hk_len, hnek, hUk⟩ := (Finset.mem_filter.1 hk_mem).2
      have hLkm : (L[k + 1]'hk_len) m = some w := by simpa [hk_eq] using hwm_at
      have hne_mk : L[k] m ≠ L[k + 1] m := fun heq => by
        have := heq.trans hLkm
        exact hnek ((L[k].eq_some_iff.2 this).trans (L[k + 1].eq_some_iff.2 hLkm).symm)
      have hk_lt_m : k < manIdx m := (hman_prefix m k hk_len hne_mk).1 hUk
      omega
    · push Not at hle
      have hne_ms : (manSteps m).Nonempty := by
        dsimp only [manIdx] at hle; split_ifs at hle with h <;> [exact h; omega]
      obtain ⟨k, hk_mem, hk_eq⟩ : ∃ k ∈ manSteps m, manIdx m = k + 1 :=
        ⟨(manSteps m).max' hne_ms, Finset.max'_mem _ hne_ms,
          by dsimp only [manIdx]; rw [dite_eq_left hne_ms]⟩
      obtain ⟨hk_len, hnek, hUk⟩ := (Finset.mem_filter.1 hk_mem).2
      let aft := (Finset.range (k + 1)).filter fun s =>
        womanIdx w ≤ s ∧ ∃ hs : s + 1 < L.length, L[s] m ≠ L[s + 1] m
      have haft_ne : aft.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        by omega, hk_len, hnek⟩⟩
      obtain ⟨s, hs_mem, hs_min⟩ : ∃ s ∈ aft, ∀ j ∈ aft, s ≤ j :=
        ⟨aft.min' haft_ne, Finset.min'_mem aft haft_ne, fun j hj => Finset.min'_le aft j hj⟩
      obtain ⟨hs_lt, hw_le_s, hs_len, hnes⟩ := Finset.mem_filter.1 hs_mem
      have hs_le_k : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs_lt)
      have hEq_ws : (L[womanIdx w]'(hwomanIdx_lt w)) m = L[s] m :=
        hconst_m (womanIdx w) s hw_le_s (by omega) fun j hj h1 h2 => by
          by_contra hnej
          have hmem : j ∈ aft := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1, hj, hnej⟩
          exact Nat.not_lt_of_ge (hs_min j hmem) h2
      have hLs_m : L[s] m = some w := hEq_ws.symm.trans hwm_at
      have hne_ws_s : L[s].symm w ≠ L[s + 1].symm w := fun heq => by
        have : L[s + 1].symm w = some m := heq.symm.trans (L[s].eq_some_iff.2 hLs_m)
        exact hnes (hLs_m.trans (L[s + 1].eq_some_iff.1 this).symm)
      have hUs : diffAt s hs_len ∈ U := (hman_prefix m s hs_len hnes).2 (by omega)
      have hs_lt_w : s < womanIdx w := (hwoman_prefix w s hs_len hne_ws_s).1 hUs
      omega
  have hf_inj : ∀ m₁ m₂ w, f m₁ = some w → f m₂ = some w → m₁ = m₂ := fun m₁ m₂ w h1 h2 =>
    Option.some.inj (((hfg m₁ w).1 h1).symm.trans ((hfg m₂ w).1 h2))
  let M_U : A ≃. B := pequivOfInjOn f hf_inj
  have hMU_m : ∀ m, M_U m = (L[manIdx m]'(hmanIdx_lt m)) m :=
    fun m => pequivOfInjOn_apply f hf_inj m
  have hMU_w : ∀ w, M_U.symm w = (L[womanIdx w]'(hwomanIdx_lt w)).symm w := by
    intro w
    change M_U.symm w = g w
    cases hgw : g w with
    | some m => exact M_U.eq_some_iff.2 ((hMU_m m).trans ((hfg m w).2 hgw))
    | none =>
      cases hMw : M_U.symm w with
      | none => rfl
      | some m =>
        have hfm : f m = some w := (hMU_m m).symm.trans (M_U.eq_some_iff.1 hMw)
        have := (hfg m w).1 hfm; rw [hgw] at this; cases this
  -- Compute `I.pSet M_U = botElem ∪ U.biUnion (·.val)`.
  have hpSet_MU : I.pSet M_U = (I.pSetRing hne).botElem ∪ U.biUnion fun D => D.val := by
    ext ⟨m, w⟩
    rw [mem_pSet, Finset.mem_union, Finset.mem_biUnion, ← pSet_manOptimal_eq_botElem hM₀, mem_pSet]
    rw [hMU_m m]
    constructor
    · rintro ⟨hadj, hm_pref⟩
      by_cases h0 : I.ManWeakPrefOpt m w (M₀ m)
      · exact Or.inl ⟨hadj, h0⟩
      · right
        -- `M₀ = L[0]` fails `ManWeakPrefOpt`, while `L[manIdx m]` satisfies it; find crossing step!
        let cross := (Finset.range (manIdx m)).filter fun j =>
          ∃ hj : j + 1 < L.length,
            ¬ I.ManWeakPrefOpt m w ((L[j]'(by omega)) m) ∧
            I.ManWeakPrefOpt m w ((L[j + 1]'hj) m)
        have hcross_ne : cross.Nonempty := by
          by_contra hempty
          have hall : ∀ k (hk : k ≤ manIdx m), ¬ I.ManWeakPrefOpt m w
              ((L[k]'(by have := hmanIdx_lt m; omega)) m) := by
            intro k hk
            induction k with
            | zero => simpa [hL0] using h0
            | succ k ihk =>
              intro hok
              have hprev := ihk (by omega)
              have hmem : k ∈ cross := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
                by have := hmanIdx_lt m; omega, hprev, hok⟩
              exact hempty ⟨k, hmem⟩
          exact hall (manIdx m) le_rfl hm_pref
        obtain ⟨j, hj_mem⟩ := hcross_ne
        obtain ⟨hj_lt, hj_len, hno_j, hok_j1⟩ := Finset.mem_filter.1 hj_mem
        have hne_j : L[j] m ≠ L[j + 1] m := fun heq => hno_j (heq.symm ▸ hok_j1)
        have hUj : diffAt j hj_len ∈ U :=
          (hman_prefix m j hj_len hne_j).2 (Finset.mem_range.1 hj_lt)
        refine ⟨diffAt j hj_len, hUj, Finset.mem_sdiff.2 ⟨mem_pSet.2 ⟨hadj, hok_j1⟩,
          fun h => hno_j (mem_pSet.1 h).2⟩⟩
    · rintro (⟨hadj, h0⟩ | ⟨D, hDU, hmwD⟩)
      · refine ⟨hadj, ?_⟩
        have hdom := hL_mono (Nat.zero_le (manIdx m)) (hmanIdx_lt m) m
        rw [hL0] at hdom
        cases hM₀m : M₀ m <;> cases hLm : (L[manIdx m]'(hmanIdx_lt m)) m <;>
          simp only [hM₀m, hLm, manWeakPrefOpt_none, manWeakPrefOpt_some,
            manOptWeakPref_none_right, manOptWeakPref_none_some,
            manOptWeakPref_some_some] at h0 hdom ⊢
        exact le_trans h0 hdom
      · set j := idx D
        have hj_len : j + 1 < L.length := hidx_lt D
        have hdiff_j : I.pSet (L[j + 1]'hj_len) \ I.pSet (L[j]'(by omega)) = D.val := hidx_diff D
        have hD_eq : diffAt j hj_len = D := RingOfSets.MinimalDiff.ext hdiff_j
        have hmw_s : (m, w) ∈ I.pSet (L[j + 1]'hj_len) \ I.pSet (L[j]'(by omega)) :=
          hdiff_j.symm ▸ hmwD
        have hne_j : L[j] m ≠ L[j + 1] m :=
          (moved_man_iff_mem_pSet_sdiff (hLstep j hj_len) m).2 ⟨w, hmw_s⟩
        have hj_lt_m : j < manIdx m := (hman_prefix m j hj_len hne_j).1 (hD_eq.symm ▸ hDU)
        obtain ⟨hadj, hok⟩ := mem_pSet.1 (Finset.mem_sdiff.1 hmw_s).1
        have hdom := hL_mono (show j + 1 ≤ manIdx m by omega) (hmanIdx_lt m) m
        refine ⟨hadj, ?_⟩
        cases hLj1 : L[j + 1] m <;> cases hLm : (L[manIdx m]'(hmanIdx_lt m)) m <;>
          simp only [hLj1, hLm, manWeakPrefOpt_none, manWeakPrefOpt_some,
            manOptWeakPref_none_right, manOptWeakPref_none_some,
            manOptWeakPref_some_some] at hok hdom ⊢
        exact le_trans hok hdom
  -- Prove `I.IsSuperStable M_U` via the decoupled index lemma.
  exact ⟨M_U, isSuperStable_of_rotClosed_idx hclosed hLne hM₀ hM_z hL0 hLz hLst hLstep
    hL_mono diffAt (fun _ _ => rfl) (fun D => ⟨idx D, hidx_lt D, hidx_diff D⟩)
    hmanIdx_lt hwomanIdx_lt hman_prefix hwoman_prefix hMU_m hMU_w hpSet_MU, hpSet_MU⟩

/-- **Section 4.3 Main Characterization (`main.tex:313`)**:
the transitive closure of the Type 1 and tie-aware Type 2 precedence graph `(D(ℳ_G), E)` is
identically the chain-precedence partial order `(D(ℳ_G), ≺)` (`RingOfSets.DiffPrec`). -/
theorem transGen_rotEdge_iff_diffPrec {I : SMTIInstance A B} {hne : ∃ M, I.IsSuperStable M}
    (D' D : (I.pSetRing hne).MinimalDiff) :
    Relation.TransGen (I.RotEdge hne) D' D ↔ (I.pSetRing hne).DiffPrec D'.val D.val := by
  classical
  constructor
  · intro h
    induction h with
    | single he => exact diffPrec_of_rotEdge he
    | tail _ he ih =>
      have h2 := diffPrec_of_rotEdge he
      exact ⟨ih.1, h2.2.1, fun l hl => lt_trans (ih.2.2 l hl) (h2.2.2 l hl)⟩
  · intro hprec
    by_contra hnot
    let allMD : Finset ((I.pSetRing hne).MinimalDiff) :=
      (I.pSetRing hne).minimalDifferences.attach.image fun x => ⟨x.1, x.2⟩
    have hmem_allMD : ∀ X : (I.pSetRing hne).MinimalDiff, X ∈ allMD := fun X =>
      Finset.mem_image.2 ⟨⟨X.val, X.mem⟩, Finset.mem_attach _ _, rfl⟩
    let U : Finset ((I.pSetRing hne).MinimalDiff) :=
      allMD.filter fun X => X = D ∨ Relation.TransGen (I.RotEdge hne) X D
    have hU_closed : ∀ X Y, Y ∈ U → I.RotEdge hne X Y → X ∈ U := by
      intro X Y hY hXY
      refine Finset.mem_filter.2 ⟨hmem_allMD X, Or.inr ?_⟩
      rcases (Finset.mem_filter.1 hY).2 with rfl | hYD
      · exact Relation.TransGen.single hXY
      · exact Relation.TransGen.head hXY hYD
    obtain ⟨M_U, hMU_st, hMU_pSet⟩ := exists_superStable_of_rotEdge_closed U hU_closed
    set F_U := I.pSet M_U
    have hFU_mem : F_U ∈ (I.pSetRing hne).sets := mem_pSetRing_sets.2 ⟨M_U, hMU_st, rfl⟩
    -- Build a maximal chain through `F_U`.
    obtain ⟨l₁, hl₁_sat, hl₁_h, hl₁_l⟩ := (I.pSetRing hne).exists_saturatedChain
      (I.pSetRing hne).botElem_mem hFU_mem ((I.pSetRing hne).botElem_subset hFU_mem)
    obtain ⟨l₂, hl₂_sat, hl₂_h, hl₂_l⟩ := (I.pSetRing hne).exists_saturatedChain
      hFU_mem (I.pSetRing hne).topElem_mem ((I.pSetRing hne).subset_topElem hFU_mem)
    -- `D.val ⊆ F_U` while `D'.val` is disjoint from `F_U`!
    have hD_sub : D.val ⊆ F_U := by
      rw [hMU_pSet]
      exact (Finset.subset_biUnion_of_mem _ (Finset.mem_filter.2 ⟨hmem_allMD D,
        Or.inl rfl⟩)).trans
        Finset.subset_union_right
    -- All minimal differences are pairwise disjoint and disjoint from `botElem`.
    obtain ⟨L₀, hL₀alg, hL₀max⟩ := I.computeMaximalSequence_isMaximalChain hne
    set l₀ := L₀.map I.pSet
    have hbot_disj : Disjoint D'.val (I.pSetRing hne).botElem := by
      obtain ⟨hi', hdiff'⟩ := idxOf_minimalDiff_spec hL₀max D'
      have h0 : l₀[0]'(by omega) = (I.pSetRing hne).botElem := by
        have hh := hL₀max.2.1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hh
        exact hh
      have hsub0 : (I.pSetRing hne).botElem ⊆
          l₀[(RingOfSets.chainDiffList l₀).idxOf D'.val]'(by omega) :=
        h0 ▸ (I.pSetRing hne).saturatedChain_mono hL₀max.1 (Nat.zero_le _) (by omega)
      refine Finset.disjoint_left.2 fun x hx hxb => ?_
      rw [← hdiff'] at hx
      exact (Finset.mem_sdiff.1 hx).2 (hsub0 hxb)
    have hdiff_disj : ∀ X : (I.pSetRing hne).MinimalDiff, X ≠ D' → Disjoint D'.val X.val := by
      intro X hneX
      obtain ⟨hi', hdiff'⟩ := idxOf_minimalDiff_spec hL₀max D'
      obtain ⟨hiX, hdiffX⟩ := idxOf_minimalDiff_spec hL₀max X
      set a := (RingOfSets.chainDiffList l₀).idxOf D'.val
      set b := (RingOfSets.chainDiffList l₀).idxOf X.val
      have hdiff'_a : l₀[a + 1]'(by omega) \ l₀[a]'(by omega) = D'.val := hdiff'
      have hdiffX_b : l₀[b + 1]'(by omega) \ l₀[b]'(by omega) = X.val := hdiffX
      have hab : a ≠ b := fun heq =>
        hneX (RingOfSets.MinimalDiff.ext (by rw [← hdiffX_b, ← hdiff'_a]; simp only [heq]))
      refine Finset.disjoint_left.2 fun x hx' hxX => ?_
      rw [← hdiff'_a] at hx'; rw [← hdiffX_b] at hxX
      rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
      · have hsub := (I.pSetRing hne).saturatedChain_mono hL₀max.1 (show a + 1 ≤
        b by omega) (by omega)
        exact (Finset.mem_sdiff.1 hxX).2 (hsub (Finset.mem_sdiff.1 hx').1)
      · have hsub := (I.pSetRing hne).saturatedChain_mono hL₀max.1 (show b + 1 ≤
        a by omega) (by omega)
        exact (Finset.mem_sdiff.1 hx').2 (hsub (Finset.mem_sdiff.1 hxX).1)
    have hD'_not_sub : ¬ D'.val ⊆ F_U := by
      intro hsub
      obtain ⟨p', hp'J, hp'eq⟩ := exists_joinIrred_of_minimalDiff D'
      obtain ⟨a, ha⟩ := (I.pSetRing hne).joinIrredDiff_nonempty hp'J
      have ha' : a ∈ D'.val := hp'eq ▸ ha
      have haFU : a ∈ F_U := hsub ha'
      rw [hMU_pSet, Finset.mem_union, Finset.mem_biUnion] at haFU
      rcases haFU with hbot | ⟨X, hXU, haX⟩
      · exact Finset.disjoint_left.1 hbot_disj ha' hbot
      · have hneX : X ≠ D' := fun heq => by
          subst heq
          rcases (Finset.mem_filter.1 hXU).2 with rfl | htr
          · exact Nat.lt_irrefl _ (hprec.2.2 l₀ hL₀max)
          · exact hnot htr
        exact Finset.disjoint_left.1 (hdiff_disj X hneX) ha' haX
    -- Using `diffPrec_joinIrredDiff_iff`: `p' ⊂ p`, yet `p ⊆ F_U` and `¬ p' ⊆ F_U` — contradiction!
    obtain ⟨p', hp'J, hp'eq⟩ := exists_joinIrred_of_minimalDiff D'
    obtain ⟨p, hpJ, hpeq⟩ := exists_joinIrred_of_minimalDiff D
    have hssub : p' ⊂ p := by
      rw [← (I.pSetRing hne).diffPrec_joinIrredDiff_iff hp'J hpJ, hp'eq, hpeq]
      exact hprec
    have hp_sub : p ⊆ F_U := by
      obtain ⟨a, ha⟩ := (I.pSetRing hne).joinIrredDiff_nonempty hpJ
      obtain ⟨hca, hmin⟩ := ((I.pSetRing hne).mem_joinIrredDiff_iff hpJ).1 ha
      rw [← hmin]
      exact (I.pSetRing hne).minContaining_subset hca hFU_mem (hD_sub (hpeq ▸ ha))
    have hp'_sub : p' ⊆ F_U := hssub.subset.trans hp_sub
    have hD'_sub_p' : D'.val ⊆ p' := fun x hx => by
      obtain ⟨hcx, hmin⟩ := ((I.pSetRing hne).mem_joinIrredDiff_iff hp'J).1 (hp'eq.symm ▸ hx)
      rw [← hmin]; exact (I.pSetRing hne).mem_minContaining x hcx
    exact hD'_not_sub (hD'_sub_p'.trans hp'_sub)

/-- Order-preserving 1-to-1 correspondence between closed subsets (lower sets) of the rotation
poset `(D(ℳ_G), ≺)` and `(SuperStableMatching I, ≤)` (combining Theorem 10 and Section 4.3). -/
noncomputable def orderIsoLowerSetMinimalDiff (I : SMTIInstance A B)
    (hne : ∃ M, I.IsSuperStable M) :
    LowerSet ((I.pSetRing hne).MinimalDiff) ≃o SuperStableMatching I :=
  (I.pSetRing hne).orderIsoLowerSetMinimalDifferences.trans (I.orderIsoPSetRing hne).symm

end Rotations

end SMTIInstance

end Papers.arxiv_2105_09602
