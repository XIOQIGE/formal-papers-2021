module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Eßmann, Tobias Nipkow, Simon
   Robillard, Ujkan Sulejmani, "Verified Approximation Algorithms", arXiv:2104.13851,
   https://arxiv.org/abs/2104.13851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13851.Hoare
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Section 4: Independent Set (`Δ`-Approximation and Runtime-Ratio Variant)

This module formalizes Section 4 (*Independent Set*) of *Verified Approximation Algorithms*
(`arXiv:2104.13851`, `main.tex:382-502`), verifying Wei's greedy `Δ`-approximation algorithm for
maximum independent sets on finite graphs without isolated vertices (`V = ⋃₀ E`), as well as the
runtime-ratio variant computing a per-instance guarantee `r` (`main.tex:476-491`).

## Main definitions

* `Papers.arxiv_2104_13851.IndependentSet.neighbors` : open neighborhood `{y | {x, y} ∈ E}`.
* `Papers.arxiv_2104_13851.IndependentSet.maxDegree` : maximum vertex degree `Δ` over `⋃₀ E`.
* `Papers.arxiv_2104_13851.IndependentSet.IsIndepSet` : independent set predicate `iv E S`.
* `Papers.arxiv_2104_13851.IndependentSet.InvIv` : functional-correctness invariant `inv_iv`.
* `Papers.arxiv_2104_13851.IndependentSet.InvPartition` : auxiliary-partition invariant
  `inv_partition`.
* `Papers.arxiv_2104_13851.IndependentSet.misProg`, `misRatioProg` : greedy independent-set
  `WHILE` programs.

## Main results

* `Papers.arxiv_2104_13851.IndependentSet.invPartition_step` : preservation of
  `∃ P, InvPartition E S X P` across one iteration (Lemma at `main.tex:444-447`).
* `Papers.arxiv_2104_13851.IndependentSet.approx_of_invPartition` : `Δ`-approximation bound at
  loop exit (Lemma at `main.tex:455-457`).
* `Papers.arxiv_2104_13851.IndependentSet.mis_hoare`, `mis_terminates`, `mis_total` : partial
  correctness (framed Hoare triple at `main.tex:402-408`), termination, and total correctness of
  Wei's algorithm.
* `Papers.arxiv_2104_13851.IndependentSet.misRatio_hoare`, `misRatio_terminates`,
  `misRatio_total` : verification of the runtime-ratio variant (`main.tex:476-491`).
-/

public section

namespace Papers.arxiv_2104_13851.IndependentSet

open Papers.arxiv_2104_13851.Hoare

universe u

/-- Open neighborhood of a vertex `x` in an edge-set graph `E`. -/
def neighbors {α : Type u} (E : Set (Set α)) (x : α) : Set α :=
  {y | ({x, y} : Set α) ∈ E}

/-- Maximum degree `Δ` of vertices in `⋃₀ E` (`0` when `⋃₀ E` is empty). -/
noncomputable def maxDegree {α : Type u} (E : Set (Set α)) : ℕ :=
  sSup ((fun v ↦ (neighbors E v).ncard) '' ⋃₀ E)

/-- An independent set of `E` is a subset `S ⊆ ⋃₀ E` containing no edge of `E`
(`iv E S` in `main.tex:388-389`). -/
def IsIndepSet {α : Type u} (E : Set (Set α)) (S : Set α) : Prop :=
  S ⊆ ⋃₀ E ∧ ∀ v₁ ∈ S, ∀ v₂ ∈ S, ({v₁, v₂} : Set α) ∉ E

/-- Functional-correctness loop invariant (`inv_iv S X` in `main.tex:415-417`). -/
def InvIv {α : Type u} (E : Set (Set α)) (S X : Set α) : Prop :=
  IsIndepSet E S ∧ X ⊆ ⋃₀ E ∧ (∀ v₁ ∈ ⋃₀ E \ X, ∀ v₂ ∈ S, ({v₁, v₂} : Set α) ∉ E) ∧ S ⊆ X

/-- Strengthened loop invariant with auxiliary covering family `P` (`inv_partition S X P` in
`main.tex:429-432`). -/
def InvPartition {α : Type u} (E : Set (Set α)) (S X : Set α) (P : Set (Set α)) : Prop :=
  InvIv E S X ∧ ⋃₀ P = X ∧ (∀ p ∈ P, ∃ s ∈ ⋃₀ E, p = {s} ∪ neighbors E s) ∧
    P.ncard = S.ncard ∧ P.Finite

private lemma finite_sUnion_of_ncard_two {α : Type u} {E : Set (Set α)}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2) : (⋃₀ E).Finite :=
  hE_fin.sUnion fun e he ↦ Set.finite_of_ncard_ne_zero (by rw [hE_card e he]; omega)

private lemma neighbors_subset_sUnion {α : Type u} {E : Set (Set α)} (x : α) :
    neighbors E x ⊆ ⋃₀ E := by
  intro y hy
  exact ⟨{x, y}, hy, Set.mem_insert_of_mem x rfl⟩

private lemma pair_self_not_mem {α : Type u} {E : Set (Set α)}
    (hE_card : ∀ e ∈ E, e.ncard = 2) (x : α) : ({x, x} : Set α) ∉ E := by
  intro h
  have hcard := hE_card {x, x} h
  have hpair : ({x, x} : Set α) = {x} := Set.pair_eq_singleton x
  rw [hpair, Set.ncard_singleton] at hcard
  omega

private lemma exists_neighbor_of_mem_sUnion {α : Type u} {E : Set (Set α)}
    (hE_card : ∀ e ∈ E, e.ncard = 2) {s : α} (hs : s ∈ ⋃₀ E) :
    (neighbors E s).Nonempty := by
  obtain ⟨e, heE, hse⟩ := hs
  have he_fin : e.Finite := Set.finite_of_ncard_ne_zero (by rw [hE_card e heE]; omega)
  have hdiff_card : (e \ {s}).ncard = 1 := by
    have hins : insert s (e \ {s}) = e :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hse)
    have hcard := congrArg Set.ncard hins
    rw [Set.ncard_insert_of_notMem (by simp) he_fin.sdiff, hE_card e heE] at hcard
    omega
  have hdiff_ne : (e \ {s}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨y, hye, hys⟩ := hdiff_ne
  have hy_ne : y ≠ s := Set.mem_singleton_iff.not.mp hys
  have he_eq : e = {s, y} := by
    have hsub : ({s, y} : Set α) ⊆ e := Set.pair_subset hse hye
    have hcard_eq : ({s, y} : Set α).ncard = e.ncard := by
      rw [Set.ncard_pair hy_ne.symm, hE_card e heE]
    exact (Set.eq_of_subset_of_ncard_le hsub hcard_eq.ge he_fin).symm
  exact ⟨y, by simpa [neighbors, he_eq] using heE⟩

private lemma invIv_step {α : Type u} {E : Set (Set α)} {S X : Set α} {x : α}
    (hE_card : ∀ e ∈ E, e.ncard = 2)
    (hinv : InvIv E S X) (hx : x ∈ ⋃₀ E \ X) :
    InvIv E (S ∪ {x}) (X ∪ neighbors E x ∪ {x}) := by
  obtain ⟨⟨hSV, hSind⟩, hXV, hcross, hSX⟩ := hinv
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Set.union_subset hSV (Set.singleton_subset_iff.mpr hx.1)
  · intro v₁ hv₁ v₂ hv₂
    rcases hv₁ with hv₁S | hv₁x <;> rcases hv₂ with hv₂S | hv₂x
    · exact hSind v₁ hv₁S v₂ hv₂S
    · rw [Set.mem_singleton_iff.mp hv₂x, Set.pair_comm]
      exact hcross x hx v₁ hv₁S
    · rw [Set.mem_singleton_iff.mp hv₁x]
      exact hcross x hx v₂ hv₂S
    · rw [Set.mem_singleton_iff.mp hv₁x, Set.mem_singleton_iff.mp hv₂x]
      exact pair_self_not_mem hE_card x
  · exact Set.union_subset (Set.union_subset hXV (neighbors_subset_sUnion x))
      (Set.singleton_subset_iff.mpr hx.1)
  · intro v₁ hv₁ v₂ hv₂
    have hv₁X : v₁ ∈ ⋃₀ E \ X := ⟨hv₁.1, fun h ↦ hv₁.2 (Or.inl (Or.inl h))⟩
    rcases hv₂ with hv₂S | rfl
    · exact hcross v₁ hv₁X v₂ hv₂S
    · intro hedge
      rw [Set.pair_comm] at hedge
      exact hv₁.2 (Or.inl (Or.inr hedge))
  · intro v hv
    rcases hv with hvS | rfl
    · exact Or.inl (Or.inl (hSX hvS))
    · exact Or.inr rfl

/-- Preservation of `∃ P, InvPartition E S X P` across one iteration of Wei's greedy algorithm
(Lemma at `main.tex:444-447`). -/
theorem invPartition_step {α : Type u} {E : Set (Set α)} {S X : Set α} {x : α}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2)
    (hinv : ∃ P, InvPartition E S X P) (hx : x ∈ ⋃₀ E \ X) :
    ∃ P', InvPartition E (S ∪ {x}) (X ∪ neighbors E x ∪ {x}) P' := by
  obtain ⟨P, hIv, hUP, hPmem, hPcard, hPfin⟩ := hinv
  have hV_fin : (⋃₀ E).Finite := finite_sUnion_of_ncard_two hE_fin hE_card
  have hS_fin : S.Finite := hV_fin.subset hIv.1.1
  let px : Set α := {x} ∪ neighbors E x
  refine ⟨insert px P, invIv_step hE_card hIv hx, ?_, ?_, ?_, hPfin.insert px⟩
  · rw [Set.sUnion_insert, hUP]
    ext y
    simp only [px, Set.mem_union, Set.mem_singleton_iff]
    tauto
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hpP
    · exact ⟨x, hx.1, rfl⟩
    · exact hPmem p hpP
  · have hpx_not_P : px ∉ P := by
      intro hmem
      have hxUP : x ∈ ⋃₀ P := Set.mem_sUnion.mpr ⟨px, hmem, Or.inl rfl⟩
      exact hx.2 (hUP ▸ hxUP)
    have hx_not_S : x ∉ S := fun h ↦ hx.2 (hIv.2.2.2 h)
    rw [Set.ncard_insert_of_notMem hpx_not_P hPfin, Set.union_singleton,
      Set.ncard_insert_of_notMem hx_not_S hS_fin, hPcard]

/-- `Δ`-approximation ratio at loop termination (`X = ⋃₀ E`): every independent set `S'` has
size at most `|S| * Δ` (Lemma at `main.tex:455-457`). -/
theorem approx_of_invPartition {α : Type u} {E : Set (Set α)} {S : Set α} {P : Set (Set α)}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2)
    (hinv : InvPartition E S (⋃₀ E) P) :
    ∀ S', IsIndepSet E S' → S'.ncard ≤ S.ncard * maxDegree E := by
  classical
  obtain ⟨_, hUP, hPmem, hPcard, hPfin⟩ := hinv
  have hV_fin : (⋃₀ E).Finite := finite_sUnion_of_ncard_two hE_fin hE_card
  have hdeg_bdd : BddAbove ((fun v ↦ (neighbors E v).ncard) '' ⋃₀ E) :=
    (hV_fin.image _).bddAbove
  have hdeg_le : ∀ v ∈ ⋃₀ E, (neighbors E v).ncard ≤ maxDegree E := fun v hv ↦
    le_csSup hdeg_bdd ⟨v, hv, rfl⟩
  intro S' hS'
  have hS'_sub : S' ⊆ ⋃ p ∈ P, (S' ∩ p) := by
    intro v hv
    have hvUP : v ∈ ⋃₀ P := hUP.symm ▸ hS'.1 hv
    obtain ⟨p, hpP, hvp⟩ := Set.mem_sUnion.mp hvUP
    exact Set.mem_biUnion hpP ⟨hv, hvp⟩
  have hS'_fin_pieces : ∀ p ∈ P, (S' ∩ p).Finite := fun p _ ↦
    (hV_fin.subset hS'.1).subset Set.inter_subset_left
  have hbi_fin : (⋃ p ∈ P, S' ∩ p).Finite := hPfin.biUnion hS'_fin_pieces
  have hpiece_le : ∀ p ∈ P, (S' ∩ p).ncard ≤ maxDegree E := by
    intro p hpP
    obtain ⟨s, hsV, rfl⟩ := hPmem p hpP
    by_cases hsS' : s ∈ S'
    · have hinter_eq : S' ∩ ({s} ∪ neighbors E s) = {s} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hyS', rfl | hyN⟩
          · rfl
          · exact (hS'.2 s hsS' y hyS' hyN).elim
        · rintro rfl
          exact ⟨hsS', Or.inl rfl⟩
      rw [hinter_eq, Set.ncard_singleton]
      have hne : (neighbors E s).Nonempty := exists_neighbor_of_mem_sUnion hE_card hsV
      have hfin : (neighbors E s).Finite := hV_fin.subset (neighbors_subset_sUnion s)
      have hpos : 1 ≤ (neighbors E s).ncard := (Set.ncard_pos hfin).mpr hne
      exact hpos.trans (hdeg_le s hsV)
    · have hinter_sub : S' ∩ ({s} ∪ neighbors E s) ⊆ neighbors E s := by
        rintro y ⟨hyS', rfl | hyN⟩
        · exact (hsS' hyS').elim
        · exact hyN
      have hfin : (neighbors E s).Finite := hV_fin.subset (neighbors_subset_sUnion s)
      exact (Set.ncard_le_ncard hinter_sub hfin).trans (hdeg_le s hsV)
  have hcard_le_sum : S'.ncard ≤ ∑ p ∈ hPfin.toFinset, (S' ∩ p).ncard := by
    calc S'.ncard
        ≤ (⋃ p ∈ P, S' ∩ p).ncard := Set.ncard_le_ncard hS'_sub hbi_fin
      _ = (⋃ p ∈ (hPfin.toFinset : Set (Set α)), S' ∩ p).ncard := by
            simp only [Set.Finite.coe_toFinset]
      _ ≤ ∑ p ∈ hPfin.toFinset, (S' ∩ p).ncard := by
            induction hPfin.toFinset using Finset.induction_on with
            | empty => simp
            | @insert a t hat ih =>
              rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hat]
              exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  calc S'.ncard
      ≤ ∑ p ∈ hPfin.toFinset, (S' ∩ p).ncard := hcard_le_sum
    _ ≤ ∑ _p ∈ hPfin.toFinset, maxDegree E :=
        Finset.sum_le_sum fun p hp ↦ hpiece_le p (hPfin.mem_toFinset.mp hp)
    _ = hPfin.toFinset.card * maxDegree E := by simp [Finset.sum_const]
    _ = P.ncard * maxDegree E := by rw [Set.ncard_eq_toFinset_card P hPfin]
    _ = S.ncard * maxDegree E := by rw [hPcard]

/-- Program state for Wei's greedy independent-set algorithm (`S`, `X`, and chosen vertex `x`). -/
@[ext]
structure MISState (α : Type u) where
  /-- Current independent set `S`. -/
  S : Set α
  /-- Covered vertices `X` (chosen vertices and their neighbors). -/
  X : Set α
  /-- Auxiliary vertex register `x` assigned in each iteration. -/
  x : α

/-- Wei's greedy independent-set `WHILE` program (`main.tex:403-407`). -/
noncomputable def misProg {α : Type u} (E : Set (Set α)) : Com (MISState α) :=
  .seq (.basic fun st ↦ { st with S := ∅, X := ∅ })
    (.while (fun st ↦ st.X ≠ ⋃₀ E)
      (.seq (.basic fun st ↦ { st with x := pickOr st.x (⋃₀ E \ st.X) })
        (.seq (.basic fun st ↦ { st with S := st.S ∪ {st.x} })
              (.basic fun st ↦ { st with X := st.X ∪ neighbors E st.x ∪ {st.x} }))))

/-- Partial correctness and `Δ`-approximation guarantee of Wei's greedy independent-set algorithm
(framed Hoare triple at `main.tex:402-408`). -/
theorem mis_hoare {α : Type u} {E : Set (Set α)}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2) :
    HoareTriple (fun _ ↦ True) (misProg E)
      (fun st ↦ IsIndepSet E st.S ∧
        ∀ S', IsIndepSet E S' → S'.ncard ≤ st.S.ncard * maxDegree E) := by
  refine hoare_seq (M := fun st ↦ ∃ P, InvPartition E st.S st.X P) ?_ ?_
  · refine hoare_basic_of fun _ _ ↦ ⟨∅, ⟨⟨Set.empty_subset _, fun _ h ↦ h.elim⟩,
      Set.empty_subset _, fun _ _ _ h ↦ h.elim, Set.Subset.rfl⟩,
      Set.sUnion_empty, fun _ h ↦ h.elim, by simp, Set.finite_empty⟩
  · refine hoare_conseq_right (hoare_while ?_) ?_
    · refine hoare_seq
        (M := fun st ↦
          ∃ P', InvPartition E (st.S ∪ {st.x}) (st.X ∪ neighbors E st.x ∪ {st.x}) P')
        ?_ ?_
      · refine hoare_basic_of fun st ⟨hinv, hne⟩ ↦ ?_
        obtain ⟨P, hIv, _⟩ := hinv
        have hdiff_ne : (⋃₀ E \ st.X).Nonempty := by
          by_contra h
          have hsub : ⋃₀ E ⊆ st.X := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)
          exact hne (Set.Subset.antisymm hIv.2.1 hsub)
        exact invPartition_step hE_fin hE_card ⟨P, hIv, by tauto⟩ (pickOr_mem hdiff_ne)
      · exact hoare_seq
          (M := fun st ↦ ∃ P', InvPartition E st.S (st.X ∪ neighbors E st.x ∪ {st.x}) P')
          (hoare_basic_of fun _ h ↦ h) (hoare_basic_of fun _ h ↦ h)
    · intro st ⟨⟨P, hinv⟩, hnotne⟩
      have hXV : st.X = ⋃₀ E := Classical.not_not.mp hnotne
      rw [hXV] at hinv
      exact ⟨hinv.1.1, approx_of_invPartition hE_fin hE_card hinv⟩

/-- Termination of Wei's greedy independent-set algorithm. -/
theorem mis_terminates {α : Type u} {E : Set (Set α)}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2) :
    Terminates (fun _ ↦ True) (misProg E) := by
  have hV_fin : (⋃₀ E).Finite := finite_sUnion_of_ncard_two hE_fin hE_card
  refine terminates_seq (M := fun st ↦ InvIv E st.S st.X) ?_ (terminates_basic _ _) ?_
  · exact hoare_basic_of fun _ _ ↦ ⟨⟨Set.empty_subset _, fun _ h ↦ h.elim⟩,
      Set.empty_subset _, fun _ _ _ h ↦ h.elim, Set.Subset.rfl⟩
  · refine terminates_while_nat (fun st ↦ (⋃₀ E \ st.X).ncard) ?_
    intro st hIv hne
    have hdiff_ne : (⋃₀ E \ st.X).Nonempty := by
      by_contra h
      exact hne (Set.Subset.antisymm hIv.2.1
        (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)))
    set x := pickOr st.x (⋃₀ E \ st.X)
    have hx : x ∈ ⋃₀ E \ st.X := pickOr_mem hdiff_ne
    let st1 : MISState α := { st with x := x }
    let st2 : MISState α := { st1 with S := st1.S ∪ {x} }
    let st3 : MISState α := { st2 with X := st2.X ∪ neighbors E x ∪ {x} }
    refine ⟨st3, .seq (.basic _ st) (.seq (.basic _ st1) (.basic _ st2)),
      invIv_step hE_card hIv hx, ?_⟩
    have hss : ⋃₀ E \ st3.X ⊂ ⋃₀ E \ st.X := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
      · intro v hv
        exact ⟨hv.1, fun h ↦ hv.2 (Or.inl (Or.inl h))⟩
      · have hx3 : x ∈ ⋃₀ E \ st3.X := heq ▸ hx
        exact hx3.2 (Or.inr rfl)
    exact Set.ncard_lt_ncard hss hV_fin.sdiff

/-- Total correctness of Wei's greedy independent-set algorithm. -/
theorem mis_total {α : Type u} {E : Set (Set α)}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2) :
    TotalTriple (fun _ ↦ True) (misProg E)
      (fun st ↦ IsIndepSet E st.S ∧
        ∀ S', IsIndepSet E S' → S'.ncard ≤ st.S.ncard * maxDegree E) :=
  totalTriple_of_hoare_terminates (mis_hoare hE_fin hE_card) (mis_terminates hE_fin hE_card)

/-! ### Runtime-Ratio Variant (`main.tex:476-491`) -/

/-- Program state for the runtime-ratio independent-set variant tracking the maximum number `r`
of vertices newly covered in any iteration (`main.tex:476-491`). -/
@[ext]
structure MISRatioState (α : Type u) where
  /-- Current independent set `S`. -/
  S : Set α
  /-- Covered vertices `X`. -/
  X : Set α
  /-- Chosen vertex register `x`. -/
  x : α
  /-- Running maximum number of newly covered vertices per iteration `r`. -/
  r : ℕ

/-- Loop invariant for the runtime-ratio variant (`main.tex:487`). -/
def InvRatio {α : Type u} (E : Set (Set α)) (S X : Set α) (r : ℕ) : Prop :=
  InvIv E S X ∧ X.ncard ≤ S.ncard * r

/-- Runtime-ratio variant of Wei's greedy independent-set algorithm (`main.tex:476-491`). -/
noncomputable def misRatioProg {α : Type u} (E : Set (Set α)) : Com (MISRatioState α) :=
  .seq (.basic fun st ↦ { st with S := ∅, X := ∅, r := 0 })
    (.while (fun st ↦ st.X ≠ ⋃₀ E)
      (.seq (.basic fun st ↦ { st with x := pickOr st.x (⋃₀ E \ st.X) })
        (.seq (.basic fun st ↦
            { st with r := max st.r (({st.x} ∪ neighbors E st.x) \ st.X).ncard })
          (.seq (.basic fun st ↦ { st with S := st.S ∪ {st.x} })
                (.basic fun st ↦ { st with X := st.X ∪ neighbors E st.x ∪ {st.x} })))))

/-- Preservation of `InvRatio` across one iteration of `misRatioProg`. -/
theorem invRatio_step {α : Type u} {E : Set (Set α)} {S X : Set α} {r : ℕ} {x : α}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2)
    (hinv : InvRatio E S X r) (hx : x ∈ ⋃₀ E \ X) :
    InvRatio E (S ∪ {x}) (X ∪ neighbors E x ∪ {x})
      (max r (({x} ∪ neighbors E x) \ X).ncard) := by
  obtain ⟨hIv, hX_le⟩ := hinv
  have hV_fin : (⋃₀ E).Finite := finite_sUnion_of_ncard_two hE_fin hE_card
  have hS_fin : S.Finite := hV_fin.subset hIv.1.1
  have hX_fin : X.Finite := hV_fin.subset hIv.2.1
  have hnew_fin : (({x} ∪ neighbors E x) \ X).Finite :=
    (hV_fin.subset (Set.union_subset (Set.singleton_subset_iff.mpr hx.1)
      (neighbors_subset_sUnion x))).sdiff
  refine ⟨invIv_step hE_card hIv hx, ?_⟩
  set r' := max r (({x} ∪ neighbors E x) \ X).ncard
  have hdecomp : X ∪ neighbors E x ∪ {x} = X ∪ (({x} ∪ neighbors E x) \ X) := by
    ext y
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  have hx_not_S : x ∉ S := fun h ↦ hx.2 (hIv.2.2.2 h)
  have hS_card : (S ∪ {x}).ncard = S.ncard + 1 := by
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hx_not_S hS_fin]
  have hr_le : r ≤ r' := le_max_left _ _
  have hnew_le : (({x} ∪ neighbors E x) \ X).ncard ≤ r' := le_max_right _ _
  calc (X ∪ neighbors E x ∪ {x}).ncard
      = (X ∪ (({x} ∪ neighbors E x) \ X)).ncard := by rw [hdecomp]
    _ ≤ X.ncard + (({x} ∪ neighbors E x) \ X).ncard := Set.ncard_union_le _ _
    _ ≤ S.ncard * r + r' := Nat.add_le_add hX_le hnew_le
    _ ≤ S.ncard * r' + r' := Nat.add_le_add_right (Nat.mul_le_mul_left _ hr_le) _
    _ = (S.ncard + 1) * r' := by linarith
    _ = (S ∪ {x}).ncard * r' := by rw [hS_card]

/-- Partial correctness of the runtime-ratio variant (`main.tex:482-488`): the returned set `S`
is independent and every independent set `S'` satisfies `|S'| ≤ |S| * r`. -/
theorem misRatio_hoare {α : Type u} {E : Set (Set α)}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2) :
    HoareTriple (fun _ ↦ True) (misRatioProg E)
      (fun st ↦ IsIndepSet E st.S ∧
        ∀ S', IsIndepSet E S' → S'.ncard ≤ st.S.ncard * st.r) := by
  have hV_fin : (⋃₀ E).Finite := finite_sUnion_of_ncard_two hE_fin hE_card
  refine hoare_seq (M := fun st ↦ InvRatio E st.S st.X st.r) ?_ ?_
  · refine hoare_basic_of fun _ _ ↦ ⟨⟨⟨Set.empty_subset _, fun _ h ↦ h.elim⟩,
      Set.empty_subset _, fun _ _ _ h ↦ h.elim, Set.Subset.rfl⟩, by simp⟩
  · refine hoare_conseq_right (hoare_while ?_) ?_
    · refine hoare_seq
        (M := fun st ↦
          InvRatio E (st.S ∪ {st.x}) (st.X ∪ neighbors E st.x ∪ {st.x})
            (max st.r (({st.x} ∪ neighbors E st.x) \ st.X).ncard)) ?_ ?_
      · refine hoare_basic_of fun st ⟨hinv, hne⟩ ↦ ?_
        have hdiff_ne : (⋃₀ E \ st.X).Nonempty := by
          by_contra h
          exact hne (Set.Subset.antisymm hinv.1.2.1
            (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)))
        exact invRatio_step hE_fin hE_card hinv (pickOr_mem hdiff_ne)
      · exact hoare_seq
          (M := fun st ↦
            InvRatio E (st.S ∪ {st.x}) (st.X ∪ neighbors E st.x ∪ {st.x}) st.r)
          (hoare_basic_of fun _ h ↦ h)
          (hoare_seq
            (M := fun st ↦ InvRatio E st.S (st.X ∪ neighbors E st.x ∪ {st.x}) st.r)
            (hoare_basic_of fun _ h ↦ h)
            (hoare_basic_of fun _ h ↦ h))
    · intro st ⟨⟨hIv, hX_le⟩, hnotne⟩
      have hXV : st.X = ⋃₀ E := Classical.not_not.mp hnotne
      refine ⟨hIv.1, fun S' hS' ↦ ?_⟩
      exact (Set.ncard_le_ncard hS'.1 hV_fin).trans (hXV ▸ hX_le)

/-- Termination of the runtime-ratio independent-set variant. -/
theorem misRatio_terminates {α : Type u} {E : Set (Set α)}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2) :
    Terminates (fun _ ↦ True) (misRatioProg E) := by
  have hV_fin : (⋃₀ E).Finite := finite_sUnion_of_ncard_two hE_fin hE_card
  refine terminates_seq (M := fun st ↦ InvIv E st.S st.X) ?_ (terminates_basic _ _) ?_
  · exact hoare_basic_of fun _ _ ↦ ⟨⟨Set.empty_subset _, fun _ h ↦ h.elim⟩,
      Set.empty_subset _, fun _ _ _ h ↦ h.elim, Set.Subset.rfl⟩
  · refine terminates_while_nat (fun st ↦ (⋃₀ E \ st.X).ncard) ?_
    intro st hIv hne
    have hdiff_ne : (⋃₀ E \ st.X).Nonempty := by
      by_contra h
      exact hne (Set.Subset.antisymm hIv.2.1
        (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)))
    set x := pickOr st.x (⋃₀ E \ st.X)
    have hx : x ∈ ⋃₀ E \ st.X := pickOr_mem hdiff_ne
    let st1 : MISRatioState α := { st with x := x }
    let st2 : MISRatioState α :=
      { st1 with r := max st1.r (({x} ∪ neighbors E x) \ st1.X).ncard }
    let st3 : MISRatioState α := { st2 with S := st2.S ∪ {x} }
    let st4 : MISRatioState α := { st3 with X := st3.X ∪ neighbors E x ∪ {x} }
    refine ⟨st4,
      .seq (.basic _ st) (.seq (.basic _ st1) (.seq (.basic _ st2) (.basic _ st3))),
      invIv_step hE_card hIv hx, ?_⟩
    have hss : ⋃₀ E \ st4.X ⊂ ⋃₀ E \ st.X := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
      · intro v hv
        exact ⟨hv.1, fun h ↦ hv.2 (Or.inl (Or.inl h))⟩
      · have hx4 : x ∈ ⋃₀ E \ st4.X := heq ▸ hx
        exact hx4.2 (Or.inr rfl)
    exact Set.ncard_lt_ncard hss hV_fin.sdiff

/-- Total correctness of the runtime-ratio independent-set variant. -/
theorem misRatio_total {α : Type u} {E : Set (Set α)}
    (hE_fin : E.Finite) (hE_card : ∀ e ∈ E, e.ncard = 2) :
    TotalTriple (fun _ ↦ True) (misRatioProg E)
      (fun st ↦ IsIndepSet E st.S ∧
        ∀ S', IsIndepSet E S' → S'.ncard ≤ st.S.ncard * st.r) :=
  totalTriple_of_hoare_terminates (misRatio_hoare hE_fin hE_card)
    (misRatio_terminates hE_fin hE_card)

/-- Non-degenerate intended-domain witness for `mis_total` on the 4-vertex path graph `P₄`
with maximum degree `Δ = 2`. -/
theorem mis_nonvacuous_witness :
    ∃ (E : Set (Set (Fin 4))) (st : MISState (Fin 4)),
      E.Finite ∧ (∀ e ∈ E, e.ncard = 2) ∧
      BigStep (misProg E) ⟨∅, ∅, 0⟩ st ∧
      IsIndepSet E st.S ∧
      ∀ S', IsIndepSet E S' → S'.ncard ≤ st.S.ncard * maxDegree E := by
  let E : Set (Set (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}}
  have hE_fin : E.Finite := Set.toFinite E
  have hE_card : ∀ e ∈ E, e.ncard = 2 := by
    intro e he
    rcases he with rfl | rfl | rfl
    · exact Set.ncard_pair (by decide)
    · exact Set.ncard_pair (by decide)
    · exact Set.ncard_pair (by decide)
  obtain ⟨st, hstep, his, happrox⟩ := (mis_total hE_fin hE_card).run (s := ⟨∅, ∅, 0⟩) trivial
  exact ⟨E, st, hE_fin, hE_card, hstep, his, happrox⟩

end Papers.arxiv_2104_13851.IndependentSet
