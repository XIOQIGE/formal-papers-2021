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
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith

/-!
# Section 3: Hypergraph Vertex Cover (`k`-Approximation)

This module formalizes Section 3 (*Vertex Cover*) of *Verified Approximation Algorithms*
(`arXiv:2104.13851`, `main.tex:196-254`), verifying the classic greedy `k`-approximation
algorithm for minimum vertex covers in rank-`k` hypergraphs.

## Main definitions

* `Papers.arxiv_2104_13851.VertexCover.IsVertexCover` : vertex cover predicate `vc E C`.
* `Papers.arxiv_2104_13851.VertexCover.IsMatching` : pairwise-disjoint edge set `matching M`.
* `Papers.arxiv_2104_13851.VertexCover.InvMatching` : matching invariant `inv_matching C F M`.
* `Papers.arxiv_2104_13851.VertexCover.Invar` : loop invariant `invar C F`.
* `Papers.arxiv_2104_13851.VertexCover.vcProg` : greedy vertex-cover `WHILE` program.

## Main results

* `Papers.arxiv_2104_13851.VertexCover.ncard_le_of_isMatching_isVertexCover` : matching lower
  bound `|M| ≤ |C|` (`main.tex:213`).
* `Papers.arxiv_2104_13851.VertexCover.invar_step` : preservation of `Invar` across one loop
  iteration (Lemma at `main.tex:247-250`).
* `Papers.arxiv_2104_13851.VertexCover.vc_hoare`, `vc_terminates`, `vc_total` : partial
  correctness (framed Hoare triple at `main.tex:225-231`), termination, and total correctness of
  the greedy `k`-approximation algorithm.
* `Papers.arxiv_2104_13851.VertexCover.weak_invar_not_preserved` : counterexample showing that
  omitting `F ⊆ E` from the invariant breaks preservation (`main.tex:252-253`).
-/

public section

namespace Papers.arxiv_2104_13851.VertexCover

open Papers.arxiv_2104_13851.Hoare

universe u

/-- A set of vertices `C` is a vertex cover for a hypergraph `E` if it intersects every edge
of `E` (`vc E C` in `main.tex:206-207`). -/
def IsVertexCover {α : Type u} (E : Set (Set α)) (C : Set α) : Prop :=
  ∀ e ∈ E, (e ∩ C).Nonempty

/-- A matching is a set of pairwise disjoint edges (`matching M` in `main.tex:210`). -/
def IsMatching {α : Type u} (M : Set (Set α)) : Prop :=
  M.PairwiseDisjoint id

/-- Key lower bound relating matchings and vertex covers (`main.tex:213`): every finite vertex
cover of `E` has cardinality at least that of any matching `M ⊆ E`. -/
theorem ncard_le_of_isMatching_isVertexCover {α : Type u} {E M : Set (Set α)} {C : Set α}
    (hC : C.Finite) (hM : IsMatching M) (hME : M ⊆ E) (hvc : IsVertexCover E C) :
    M.ncard ≤ C.ncard := by
  classical
  have hmem : ∀ e : M, (e.1 ∩ C).Nonempty := fun e ↦ hvc e.1 (hME e.2)
  let f : M → C := fun e ↦ ⟨(hmem e).choose, (hmem e).choose_spec.2⟩
  have hf : Function.Injective f := by
    intro e₁ e₂ hfeq
    by_contra hne
    have hdisj : Disjoint e₁.1 e₂.1 := hM e₁.2 e₂.2 (fun h ↦ hne (Subtype.ext h))
    have h1 : (hmem e₁).choose ∈ e₁.1 := (hmem e₁).choose_spec.1
    have h2 : (hmem e₂).choose ∈ e₂.1 := (hmem e₂).choose_spec.1
    have hval : (hmem e₁).choose = (hmem e₂).choose := congrArg Subtype.val hfeq
    exact Set.disjoint_left.mp hdisj h1 (hval ▸ h2)
  have : Finite C := hC.to_subtype
  have hcard : Nat.card M ≤ Nat.card C := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_coe_set_eq] using hcard

/-- Auxiliary matching invariant (`inv_matching C F M` in `main.tex:243-244`): `M` is a matching
in `E` whose size bounds `C` up to factor `k` and whose edges are disjoint from all remaining
uncovered edges `F`. -/
def InvMatching {α : Type u} (E : Set (Set α)) (k : ℕ) (C : Set α)
    (F M : Set (Set α)) : Prop :=
  IsMatching M ∧ M ⊆ E ∧ C.ncard ≤ k * M.ncard ∧ ∀ e ∈ M, ∀ f ∈ F, Disjoint e f

/-- Loop invariant for the greedy hypergraph vertex-cover algorithm (`invar C F` in
`main.tex:236-238`). -/
def Invar {α : Type u} (E : Set (Set α)) (k : ℕ) (C : Set α) (F : Set (Set α)) : Prop :=
  F ⊆ E ∧ IsVertexCover (E \ F) C ∧ C.Finite ∧ ∃ M, InvMatching E k C F M

/-- Preservation of `Invar` across one iteration of the greedy vertex-cover loop
(Lemma at `main.tex:247-250`). -/
theorem invar_step {α : Type u} {E : Set (Set α)} {k : ℕ} {C : Set α} {F : Set (Set α)}
    (hE_empty : ∅ ∉ E) (hE_fin : E.Finite)
    (hE_rank : ∀ e ∈ E, e.Finite ∧ e.ncard ≤ k)
    (hF_ne : F.Nonempty) (hinv : Invar E k C F) :
    Invar E k (C ∪ pickOr ∅ F)
      (F \ {e' ∈ F | (pickOr ∅ F ∩ e').Nonempty}) := by
  obtain ⟨hFE, hvc, hC_fin, M, hM_match, hME, hC_le, hM_disj⟩ := hinv
  set e := pickOr ∅ F
  have heF : e ∈ F := pickOr_mem hF_ne
  have heE : e ∈ E := hFE heF
  obtain ⟨he_fin, he_rank⟩ := hE_rank e heE
  have he_ne : e.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h ↦ hE_empty (h ▸ heE))
  set F' := F \ {e' ∈ F | (e ∩ e').Nonempty}
  refine ⟨fun x hx ↦ hFE hx.1, ?_, hC_fin.union he_fin, insert e M, ?_⟩
  · intro f hf
    by_cases hfF : f ∈ F
    · have hnot : f ∉ F' := hf.2
      have hinter : (e ∩ f).Nonempty := by
        by_contra h
        exact hnot ⟨hfF, fun h' ↦ h h'.2⟩
      obtain ⟨v, hve, hvf⟩ := hinter
      exact ⟨v, hvf, Or.inr hve⟩
    · obtain ⟨v, hvf, hvC⟩ := hvc f ⟨hf.1, hfF⟩
      exact ⟨v, hvf, Or.inl hvC⟩
  · have he_not_M : e ∉ M := by
      intro heM
      have hdisj : Disjoint e e := hM_disj e heM e heF
      obtain ⟨v, hv⟩ := he_ne
      exact Set.disjoint_left.mp hdisj hv hv
    have hM_fin : M.Finite := hE_fin.subset hME
    refine ⟨?_, Set.insert_subset heE hME, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxM <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyM
      · exact (hxy rfl).elim
      · exact (hM_disj y hyM e heF).symm
      · exact hM_disj x hxM e heF
      · exact hM_match hxM hyM hxy
    · calc (C ∪ e).ncard
          ≤ C.ncard + e.ncard := Set.ncard_union_le C e
        _ ≤ k * M.ncard + k := Nat.add_le_add hC_le he_rank
        _ = k * (M.ncard + 1) := by linarith
        _ = k * (insert e M).ncard := by rw [Set.ncard_insert_of_notMem he_not_M hM_fin]
    · intro m hm f hf'
      rcases Set.mem_insert_iff.mp hm with rfl | hmM
      · refine Set.disjoint_iff_inter_eq_empty.mpr ?_
        rw [Set.eq_empty_iff_forall_notMem]
        intro v hv
        exact hf'.2 ⟨hf'.1, ⟨v, hv⟩⟩
      · exact hM_disj m hmM f hf'.1

/-- Program state for the greedy vertex-cover algorithm (`C` and `F`). -/
@[ext]
structure VCState (α : Type u) where
  /-- Currently chosen vertex cover `C`. -/
  C : Set α
  /-- Remaining uncovered edges `F`. -/
  F : Set (Set α)

/-- Greedy hypergraph vertex-cover `WHILE` program (`main.tex:226-230`). -/
noncomputable def vcProg {α : Type u} (E : Set (Set α)) : Com (VCState α) :=
  .seq (.basic fun _ ↦ ⟨∅, E⟩)
    (.while (fun st ↦ st.F.Nonempty)
      (.seq (.basic fun st ↦ { st with C := st.C ∪ pickOr ∅ st.F })
            (.basic fun st ↦
              { st with F := st.F \ {e' ∈ st.F | (pickOr ∅ st.F ∩ e').Nonempty} })))

/-- Partial correctness and `k`-approximation guarantee of the greedy vertex-cover algorithm
(framed Hoare triple at `main.tex:225-231`). -/
theorem vc_hoare {α : Type u} {E : Set (Set α)} {k : ℕ}
    (hE_empty : ∅ ∉ E) (hE_fin : E.Finite)
    (hE_rank : ∀ e ∈ E, e.Finite ∧ e.ncard ≤ k) :
    HoareTriple (fun _ ↦ True) (vcProg E)
      (fun st ↦ IsVertexCover E st.C ∧
        ∀ C', C'.Finite ∧ IsVertexCover E C' → st.C.ncard ≤ k * C'.ncard) := by
  refine hoare_seq (M := fun st ↦ Invar E k st.C st.F) ?_ ?_
  · refine hoare_basic_of fun _ _ ↦ ⟨Set.Subset.rfl, ?_, Set.finite_empty, ∅, ?_⟩
    · intro e he
      exact (he.2 he.1).elim
    · refine ⟨Set.pairwiseDisjoint_empty, Set.empty_subset _, by simp, ?_⟩
      intro e he
      exact he.elim
  · refine hoare_conseq_right (hoare_while ?_) ?_
    · refine hoare_seq
        (M := fun st ↦
          Invar E k st.C (st.F \ {e' ∈ st.F | (pickOr ∅ st.F ∩ e').Nonempty}))
        ?_ (hoare_basic_of fun _ h ↦ h)
      exact hoare_basic_of fun st ⟨hinv, hne⟩ ↦ invar_step hE_empty hE_fin hE_rank hne hinv
    · intro st ⟨⟨_, hvc, _, M, hM_match, hME, hC_le, _⟩, hnotne⟩
      have hF_empty : st.F = ∅ := Set.not_nonempty_iff_eq_empty.mp hnotne
      have hvcE : IsVertexCover E st.C := by simpa [hF_empty] using hvc
      refine ⟨hvcE, ?_⟩
      intro C' ⟨hC'_fin, hvc'⟩
      have hMC' : M.ncard ≤ C'.ncard :=
        ncard_le_of_isMatching_isVertexCover hC'_fin hM_match hME hvc'
      exact hC_le.trans (Nat.mul_le_mul_left k hMC')

/-- Termination of the greedy vertex-cover algorithm under the rank-`k` hypergraph hypotheses. -/
theorem vc_terminates {α : Type u} {E : Set (Set α)} {k : ℕ}
    (hE_empty : ∅ ∉ E) (hE_fin : E.Finite)
    (hE_rank : ∀ e ∈ E, e.Finite ∧ e.ncard ≤ k) :
    Terminates (fun _ ↦ True) (vcProg E) := by
  refine terminates_seq (M := fun st ↦ Invar E k st.C st.F) ?_ (terminates_basic _ _) ?_
  · exact hoare_basic_of fun _ _ ↦
      ⟨Set.Subset.rfl, fun e he ↦ (he.2 he.1).elim, Set.finite_empty, ∅,
        Set.pairwiseDisjoint_empty, Set.empty_subset _, by simp, fun _ h ↦ h.elim⟩
  · refine terminates_while_nat (fun st ↦ st.F.ncard) ?_
    intro st hinv hne
    set e := pickOr ∅ st.F
    have heF : e ∈ st.F := pickOr_mem hne
    have heE : e ∈ E := hinv.1 heF
    have he_ne : e.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h ↦ hE_empty (h ▸ heE))
    set F' := st.F \ {e' ∈ st.F | (e ∩ e').Nonempty}
    refine ⟨⟨st.C ∪ e, F'⟩, ?_, invar_step hE_empty hE_fin hE_rank hne hinv, ?_⟩
    · exact .seq (.basic _ st) (.basic _ { st with C := st.C ∪ e })
    · have hss : F' ⊂ st.F := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ ?_⟩
        have heF' : e ∈ F' := heq ▸ heF
        exact heF'.2 ⟨heF, by simpa using he_ne⟩
      exact Set.ncard_lt_ncard hss (hE_fin.subset hinv.1)

/-- Total correctness of the greedy hypergraph vertex-cover algorithm. -/
theorem vc_total {α : Type u} {E : Set (Set α)} {k : ℕ}
    (hE_empty : ∅ ∉ E) (hE_fin : E.Finite)
    (hE_rank : ∀ e ∈ E, e.Finite ∧ e.ncard ≤ k) :
    TotalTriple (fun _ ↦ True) (vcProg E)
      (fun st ↦ IsVertexCover E st.C ∧
        ∀ C', C'.Finite ∧ IsVertexCover E C' → st.C.ncard ≤ k * C'.ncard) :=
  totalTriple_of_hoare_terminates (vc_hoare hE_empty hE_fin hE_rank)
    (vc_terminates hE_empty hE_fin hE_rank)

/-- Counterexample confirming the remark at `main.tex:252-253`: omitting `F ⊆ E` from the
invariant of Berghammer and Müller-Olm breaks invariant preservation. -/
theorem weak_invar_not_preserved :
    ∃ (E : Set (Set (Fin 3))) (k : ℕ) (C : Set (Fin 3)) (F : Set (Set (Fin 3))),
      ∅ ∉ E ∧ E.Finite ∧ (∀ e ∈ E, e.Finite ∧ e.ncard ≤ k) ∧
      F.Nonempty ∧
      (IsVertexCover (E \ F) C ∧ C.Finite ∧ ∃ M, InvMatching E k C F M) ∧
      ¬ (IsVertexCover (E \ (F \ {e' ∈ F | (pickOr ∅ F ∩ e').Nonempty})) (C ∪ pickOr ∅ F) ∧
         (C ∪ pickOr ∅ F).Finite ∧
         ∃ M, InvMatching E k (C ∪ pickOr ∅ F)
           (F \ {e' ∈ F | (pickOr ∅ F ∩ e').Nonempty}) M) := by
  let E : Set (Set (Fin 3)) := ∅
  let k : ℕ := 2
  let C : Set (Fin 3) := ∅
  let F : Set (Set (Fin 3)) := {{(0 : Fin 3)}}
  refine ⟨E, k, C, F, by simp [E], Set.finite_empty, fun _ h ↦ h.elim, ⟨{(0 : Fin 3)}, rfl⟩,
    ?_, ?_⟩
  · refine ⟨fun _ h ↦ h.1.elim, Set.finite_empty, ∅,
      Set.pairwiseDisjoint_empty, Set.Subset.rfl, by simp [C], fun _ h ↦ h.elim⟩
  · rintro ⟨_, _, M, _, hME, hC_le, _⟩
    have hpick : pickOr ∅ F = {(0 : Fin 3)} := by
      have hm := pickOr_mem (default := (∅ : Set (Fin 3))) (s := F) ⟨{(0 : Fin 3)}, rfl⟩
      exact Set.mem_singleton_iff.mp hm
    have hM_empty : M = ∅ := Set.subset_empty_iff.mp hME
    rw [hpick, hM_empty] at hC_le
    simp [C] at hC_le

/-- Non-degenerate intended-domain witness for `vc_total` on a 3-vertex, 2-edge rank-2
hypergraph. -/
theorem vc_nonvacuous_witness :
    ∃ (E : Set (Set (Fin 3))) (st : VCState (Fin 3)),
      ∅ ∉ E ∧ E.Finite ∧ (∀ e ∈ E, e.Finite ∧ e.ncard ≤ 2) ∧
      E.ncard = 2 ∧
      BigStep (vcProg E) ⟨∅, ∅⟩ st ∧
      IsVertexCover E st.C ∧
      ∀ C', C'.Finite ∧ IsVertexCover E C' → st.C.ncard ≤ 2 * C'.ncard := by
  let e₁ : Set (Fin 3) := {0, 1}
  let e₂ : Set (Fin 3) := {1, 2}
  let E : Set (Set (Fin 3)) := {e₁, e₂}
  have hE_empty : ∅ ∉ E := by
    intro h
    rcases h with h1 | h2
    · have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h1 ▸ Set.mem_insert 0 _
      exact this
    · have : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := h2 ▸ Set.mem_insert 1 _
      exact this
  have hE_fin : E.Finite := Set.toFinite E
  have hE_rank : ∀ e ∈ E, e.Finite ∧ e.ncard ≤ 2 := by
    intro e he
    refine ⟨Set.toFinite e, ?_⟩
    rcases he with rfl | rfl
    · exact (Set.ncard_insert_le 0 {1}).trans (by simp)
    · exact (Set.ncard_insert_le 1 {2}).trans (by simp)
  have hE_card : E.ncard = 2 := by
    have hne : e₁ ≠ e₂ := by
      intro h
      have h0 : (0 : Fin 3) ∈ e₂ := h ▸ Set.mem_insert 0 _
      rcases h0 with h01 | h02
      · exact absurd h01 (by decide)
      · exact absurd (Set.mem_singleton_iff.mp h02) (by decide)
    rw [Set.ncard_pair hne]
  obtain ⟨st, hstep, hvc, happrox⟩ := (vc_total hE_empty hE_fin hE_rank).run (s := ⟨∅, ∅⟩) trivial
  exact ⟨E, st, hE_empty, hE_fin, hE_rank, hE_card, hstep, hvc, happrox⟩

end Papers.arxiv_2104_13851.VertexCover
