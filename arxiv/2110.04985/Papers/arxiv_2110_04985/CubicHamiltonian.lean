module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe,
   "Constructing Families of Cospectral Regular Graphs", arXiv:2110.04985 (v1),
   https://arxiv.org/abs/2110.04985, DOI: https://doi.org/10.1017/s096354832000019x.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2110_04985.EdgeReplaceable
public import Papers.arxiv_2110_04985.VertexReplaceable

/-!
# Hamiltonicity Necessary Conditions for Cubic Compositions

Formalizes the Hamiltonicity necessary conditions from the Section 2 remark (L159) of
`CospecpaperCambridge_revised3.tex` (`arXiv:2110.04985v1`) for cubic vertex compositions
`vertexComp G H u v f` and edge compositions `edgeComp G H e₁ e₂ f`
(`vertexComp_isHamiltonian_imp`, `edgeComp_isHamiltonian_imp`), under standard Lean axioms.

## Main declarations

* `vertexComp_isHamiltonian_imp`:
  `(vertexComp G H u v f).IsHamiltonian → G.IsHamiltonian ∧ H.IsHamiltonian`.
* `edgeComp_isHamiltonian_imp`:
  `(edgeComp G H e₁ e₂ f).IsHamiltonian → G.IsHamiltonian ∧ H.IsHamiltonian`.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 2 Remark (L159).

## Formalization Notes

None for the Hamiltonicity necessary condition in Section 2, L159.
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph
open scoped List

section CubicHamiltonian

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

private lemma sym2_eq_of_mem_of_ne {V : Type*} {a b x₁ x₂ : V}
    (hx₁ : x₁ ∈ (s(a, b) : Set V)) (hx₂ : x₂ ∈ (s(a, b) : Set V)) (hne : x₁ ≠ x₂) :
    s(x₁, x₂) = s(a, b) := by
  rcases (by simpa using hx₁ : x₁ = a ∨ x₁ = b) with h1 | h1 <;>
    rcases (by simpa using hx₂ : x₂ = a ∨ x₂ = b) with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]
  · exact (hne (h1.trans h2.symm)).elim

private def isCrossSym2 {W₁ W₂ : Type*} : Sym2 (W₁ ⊕ W₂) → Bool :=
  Sym2.lift ⟨fun a b ↦ a.isLeft != b.isLeft, fun a b ↦ by cases a <;> cases b <;> rfl⟩

@[simp]
private lemma isCrossSym2_mk {W₁ W₂ : Type*} (a b : W₁ ⊕ W₂) :
    isCrossSym2 s(a, b) = (a.isLeft != b.isLeft) := rfl

private lemma even_countP_isCrossSym2_walk {W₁ W₂ : Type*} {J : SimpleGraph (W₁ ⊕ W₂)}
    {a b : W₁ ⊕ W₂} (w : J.Walk a b) :
    Even (w.edges.countP (fun e ↦ isCrossSym2 e)) ↔ a.isLeft = b.isLeft := by
  induction w with
  | nil => simp
  | @cons a c b _ _ ih =>
    rw [Walk.edges_cons, List.countP_cons]
    rcases a with _ | _ <;> rcases c with _ | _ <;> rcases b with _ | _ <;>
      simp_all [Nat.even_add_one]

private abbrev matchingJoinInlHom {W₁ W₂ : Type*} (G' : SimpleGraph W₁) (H' : SimpleGraph W₂)
    {S₁ : Set W₁} {S₂ : Set W₂} (φ : S₁ ≃ S₂) : G' →g G'.matchingJoin H' φ :=
  ⟨Sum.inl, fun {a b} h ↦ (matchingJoin_adj_inl_inl G' H' φ a b).mpr h⟩

private abbrev matchingJoinInrHom {W₁ W₂ : Type*} (G' : SimpleGraph W₁) (H' : SimpleGraph W₂)
    {S₁ : Set W₁} {S₂ : Set W₂} (φ : S₁ ≃ S₂) : H' →g G'.matchingJoin H' φ :=
  ⟨Sum.inr, fun {a b} h ↦ (matchingJoin_adj_inr_inr G' H' φ a b).mpr h⟩

private lemma walk_stays_left {W₁ W₂ : Type*} {G' : SimpleGraph W₁} {H' : SimpleGraph W₂}
    {S₁ : Set W₁} {S₂ : Set W₂} {φ : S₁ ≃ S₂} {a b : W₁ ⊕ W₂}
    (w : (G'.matchingJoin H' φ).Walk a b) (h0 : w.edges.countP (fun e ↦ isCrossSym2 e) = 0) :
    ∀ {x₁ x₂ : W₁} (ha : a = .inl x₁) (hb : b = .inl x₂),
      ∃ wG : G'.Walk x₁ x₂, w.copy ha hb = wG.map (matchingJoinInlHom G' H' φ) := by
  induction w with
  | nil =>
    intro x₁ x₂ ha hb; obtain rfl := Sum.inl.inj (ha.symm.trans hb); subst ha; exact ⟨.nil, rfl⟩
  | @cons u z v hadj w ih =>
    intro x₁ x₂ ha hb; subst ha; subst hb
    rcases z with x' | y'
    · rw [Walk.edges_cons, List.countP_cons] at h0
      obtain ⟨wG, hwG⟩ := ih (by simpa using h0) rfl rfl
      simp only [Walk.copy_rfl_rfl] at hwG ⊢
      exact ⟨.cons ((matchingJoin_adj_inl_inl ..).mp hadj) wG, by rw [hwG]; rfl⟩
    · rw [Walk.edges_cons, List.countP_cons] at h0; simp at h0

private lemma walk_stays_right {W₁ W₂ : Type*} {G' : SimpleGraph W₁} {H' : SimpleGraph W₂}
    {S₁ : Set W₁} {S₂ : Set W₂} {φ : S₁ ≃ S₂} {a b : W₁ ⊕ W₂}
    (w : (G'.matchingJoin H' φ).Walk a b) (h0 : w.edges.countP (fun e ↦ isCrossSym2 e) = 0) :
    ∀ {y₁ y₂ : W₂} (ha : a = .inr y₁) (hb : b = .inr y₂),
      ∃ wH : H'.Walk y₁ y₂, w.copy ha hb = wH.map (matchingJoinInrHom G' H' φ) := by
  induction w with
  | nil =>
    intro y₁ y₂ ha hb; obtain rfl := Sum.inr.inj (ha.symm.trans hb); subst ha; exact ⟨.nil, rfl⟩
  | @cons u z v hadj w ih =>
    intro y₁ y₂ ha hb; subst ha; subst hb
    rcases z with x' | y'
    · rw [Walk.edges_cons, List.countP_cons] at h0; simp at h0
    · rw [Walk.edges_cons, List.countP_cons] at h0
      obtain ⟨wH, hwH⟩ := ih (by simpa using h0) rfl rfl
      simp only [Walk.copy_rfl_rfl] at hwH ⊢
      exact ⟨.cons ((matchingJoin_adj_inr_inr ..).mp hadj) wH, by rw [hwH]; rfl⟩

private lemma exists_first_cross_left_to_right {W₁ W₂ : Type*} {J : SimpleGraph (W₁ ⊕ W₂)}
    {a z : W₁ ⊕ W₂} (w : J.Walk a z) :
    ∀ {x₀ : W₁} (ha : a = .inl x₀), (∃ y : W₂, Sum.inr y ∈ w.support) →
      ∃ (x₁ : W₁) (y₁ : W₂) (p : J.Walk (.inl x₀) (.inl x₁)) (hadj : J.Adj (.inl x₁) (.inr y₁))
        (q : J.Walk (.inr y₁) z), w.copy ha rfl = p.append (.cons hadj q) := by
  induction w with
  | nil => intro x₀ ha ⟨_, hy⟩; subst ha; simp at hy
  | @cons u c b h w ih =>
    intro x₀ ha ⟨y, hy⟩; subst ha
    rcases c with x' | y₁
    · rcases List.mem_cons.mp hy with h1 | hy'
      · cases h1
      · obtain ⟨x₁, y₁, p, hadj, q, hw⟩ := ih rfl ⟨y, hy'⟩
        exact ⟨x₁, y₁, .cons h p, hadj, q, by simpa using congrArg (Walk.cons h) hw⟩
    · exact ⟨x₀, y₁, .nil, h, w, rfl⟩

private lemma exists_first_cross_right_to_left {W₁ W₂ : Type*} {J : SimpleGraph (W₁ ⊕ W₂)}
    {a z : W₁ ⊕ W₂} (w : J.Walk a z) :
    ∀ {y₀ : W₂} (ha : a = .inr y₀), (∃ x : W₁, Sum.inl x ∈ w.support) →
      ∃ (y₂ : W₂) (x₂ : W₁) (p : J.Walk (.inr y₀) (.inr y₂)) (hadj : J.Adj (.inr y₂) (.inl x₂))
        (q : J.Walk (.inl x₂) z),
        w.copy ha rfl = p.append (.cons hadj q) ∧ p.edges.countP (fun e ↦ isCrossSym2 e) = 0 := by
  induction w with
  | nil => intro y₀ ha ⟨_, hx⟩; subst ha; simp at hx
  | @cons u c b h w ih =>
    intro y₀ ha ⟨x, hx⟩; subst ha
    rcases c with x₂ | y'
    · exact ⟨y₀, x₂, .nil, h, w, rfl, rfl⟩
    · rcases List.mem_cons.mp hx with h1 | hx'
      · cases h1
      · obtain ⟨y₂, x₂, p, hadj, q, hw, hp0⟩ := ih rfl ⟨x, hx'⟩
        refine ⟨y₂, x₂, .cons h p, hadj, q, by simpa using congrArg (Walk.cons h) hw, ?_⟩
        rw [Walk.edges_cons, List.countP_cons]; simpa using hp0

private lemma matchingJoin_decompose_hamiltonian {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂] [Nonempty W₁] [Nonempty W₂]
    {G' : SimpleGraph W₁} {H' : SimpleGraph W₂} {S₁ : Set W₁} {S₂ : Set W₂}
    (φ : S₁ ≃ S₂) [Fintype S₁] (hcardS : Fintype.card S₁ ≤ 3)
    (hHam : (G'.matchingJoin H' φ).IsHamiltonian) :
    ∃ (x₁ x₂ : W₁) (y₁ y₂ : W₂) (hx₁ : x₁ ∈ S₁) (hx₂ : x₂ ∈ S₁)
      (pG : G'.Walk x₂ x₁) (pH : H'.Walk y₁ y₂),
      (φ ⟨x₁, hx₁⟩).1 = y₁ ∧ (φ ⟨x₂, hx₂⟩).1 = y₂ ∧ x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
      pG.IsHamiltonian ∧ pH.IsHamiltonian := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty W₁›; obtain ⟨y₀⟩ := ‹Nonempty W₂›
  have hnt : Nontrivial (W₁ ⊕ W₂) := ⟨.inl x₀, .inr y₀, by simp⟩
  obtain ⟨c₀, hc₀⟩ := hHam.exists_isHamiltonianCycle (.inl x₀)
  obtain ⟨x₁, y₁, p₀, hxy₁, q₀, hc₀_eq⟩ :=
    exists_first_cross_left_to_right c₀ rfl ⟨y₀, hc₀.mem_support (.inr y₀)⟩
  simp only [Walk.copy_rfl_rfl] at hc₀_eq
  let c : (G'.matchingJoin H' φ).Walk (.inl x₁) (.inl x₁) := (Walk.cons hxy₁ q₀).append p₀
  have hc_edges_perm : c.edges ~ c₀.edges := by
    rw [hc₀_eq, Walk.edges_append]
    exact List.perm_append_comm.trans (by rw [← Walk.edges_append])
  have hc_nd : c.edges.Nodup := hc_edges_perm.nodup_iff.mpr hc₀.isCycle.isTrail.edges_nodup
  have hc_tail : c.support.tail ~ c₀.support.tail := by
    rw [hc₀_eq, Walk.tail_support_append, Walk.tail_support_append]; exact List.perm_append_comm
  have hc_cycle : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨hc_nd⟩, fun hnil ↦ ?_, hc_tail.nodup_iff.mpr hc₀.isCycle.support_nodup⟩
    have hlen : c.length = c₀.length := by
      rw [← Walk.length_edges, ← Walk.length_edges]; exact hc_edges_perm.length_eq
    have := hc₀.isCycle.three_le_length; rw [hnil] at hlen; change 0 = _ at hlen; omega
  have hc_ham : c.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc_cycle, by
      rw [← Walk.length_edges, hc_edges_perm.length_eq, Walk.length_edges, hc₀.length_eq]⟩
  let r₀ : (G'.matchingJoin H' φ).Walk (.inr y₁) (.inl x₁) := q₀.append p₀
  obtain ⟨y₂, x₂, w₁, hyx₂, w₂, hr₀_eq, hw₁_0⟩ :=
    exists_first_cross_right_to_left r₀ rfl ⟨x₁, r₀.end_mem_support⟩
  simp only [Walk.copy_rfl_rfl] at hr₀_eq
  have hle3 : c.edges.countP (fun e ↦ isCrossSym2 e) ≤ 3 := by
    let emb : S₁ → Sym2 (W₁ ⊕ W₂) := fun x ↦ s(.inl x.1, .inr (φ x).1)
    have hsub : (c.edges.filter fun e ↦ isCrossSym2 e).toFinset ⊆ Finset.univ.image emb := by
      intro e he; rw [List.mem_toFinset, List.mem_filter] at he
      have hm := c.edges_subset_edgeSet he.1
      induction e using Sym2.ind with | h a b =>
      have hadj := (G'.matchingJoin H' φ).mem_edgeSet.mp hm
      rcases a with x | y <;> rcases b with x' | y'
      · simp at he
      · rcases (matchingJoin_adj_inl_inr ..).mp hadj with ⟨hx, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
      · rcases (matchingJoin_adj_inr_inl ..).mp hadj with ⟨hx, rfl⟩
        rw [Sym2.eq_swap]; exact Finset.mem_image.mpr ⟨⟨x', hx⟩, Finset.mem_univ _, rfl⟩
      · simp at he
    calc c.edges.countP (fun e ↦ isCrossSym2 e)
        = (c.edges.filter fun e ↦ isCrossSym2 e).toFinset.card := by
            rw [List.toFinset_card_of_nodup (hc_nd.filter _), List.countP_eq_length_filter]
      _ ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
      _ ≤ Fintype.card S₁ := Finset.card_image_le.trans (by simp)
      _ ≤ 3 := hcardS
  have heven := (even_countP_isCrossSym2_walk c).mpr rfl
  have hexpand : c.edges.countP (fun e ↦ isCrossSym2 e) =
      2 + w₁.edges.countP (fun e ↦ isCrossSym2 e) + w₂.edges.countP (fun e ↦ isCrossSym2 e) := by
    change (Walk.cons hxy₁ r₀).edges.countP _ = _
    rw [hr₀_eq, Walk.edges_cons, List.countP_cons, Walk.edges_append, List.countP_append,
      Walk.edges_cons, List.countP_cons]; simp; omega
  have hw₂_0 : w₂.edges.countP (fun e ↦ isCrossSym2 e) = 0 := by
    rcases heven with ⟨k, hk⟩; omega
  obtain ⟨pH, hpH⟩ := walk_stays_right w₁ hw₁_0 rfl rfl
  obtain ⟨pG, hpG⟩ := walk_stays_left w₂ hw₂_0 rfl rfl
  simp only [Walk.copy_rfl_rfl] at hpH hpG; subst hpH; subst hpG
  have hr₀_ham : r₀.IsHamiltonian := by
    have ht := hc_ham.isHamiltonian_tail
    change (Walk.cons hxy₁ r₀).tail.IsHamiltonian at ht; simpa using ht
  have hnd := hr₀_ham.isPath.support_nodup
  rw [hr₀_eq, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
  have hpG_path : pG.IsPath := by
    rw [Walk.isPath_def]; exact (List.nodup_map_iff Sum.inl_injective).mp
      (Walk.support_map .. ▸ hnd.2.1)
  have hpH_path : pH.IsPath := by
    rw [Walk.isPath_def]; exact (List.nodup_map_iff Sum.inr_injective).mp
      (Walk.support_map .. ▸ hnd.1)
  have hpG_ham : pG.IsHamiltonian := hpG_path.isHamiltonian_of_mem fun u ↦ by
    have hm := hr₀_ham.mem_support (.inl u)
    rw [hr₀_eq, Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
      Walk.support_map, Walk.support_map] at hm
    rcases hm with hm | hm
    · rcases List.mem_map.mp hm with ⟨_, _, hv⟩; cases hv
    · rcases List.mem_map.mp hm with ⟨u', hu', hu⟩; exact Sum.inl.inj hu ▸ hu'
  have hpH_ham : pH.IsHamiltonian := hpH_path.isHamiltonian_of_mem fun v ↦ by
    have hm := hr₀_ham.mem_support (.inr v)
    rw [hr₀_eq, Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
      Walk.support_map, Walk.support_map] at hm
    rcases hm with hm | hm
    · rcases List.mem_map.mp hm with ⟨v', hv', hv⟩; exact Sum.inr.inj hv ▸ hv'
    · rcases List.mem_map.mp hm with ⟨_, _, hu⟩; cases hu
  obtain ⟨hx₁, hφ₁⟩ := (matchingJoin_adj_inl_inr ..).mp hxy₁
  obtain ⟨hx₂, hφ₂⟩ := (matchingJoin_adj_inr_inl ..).mp hyx₂
  have hx_ne : x₁ ≠ x₂ := fun hxeq ↦ by
    subst hxeq; have hy_eq : y₁ = y₂ := hφ₁.symm.trans hφ₂; subst hy_eq
    have hdup : (Walk.cons hxy₁ r₀).edges.Nodup := hc_nd
    rw [hr₀_eq, Walk.edges_cons, Walk.edges_append, Walk.edges_cons] at hdup
    exact (List.nodup_cons.mp hdup).1
      (by rw [Sym2.eq_swap]; exact List.mem_append_right _ List.mem_cons_self)
  exact ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, pG, pH, hφ₁, hφ₂, hx_ne,
    fun h ↦ hx_ne (Subtype.mk.inj (φ.injective (Subtype.ext (hφ₁.trans (h.trans hφ₂.symm))))),
    hpG_ham, hpH_ham⟩

private lemma hamiltonian_of_compl_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (u : V) {x₁ x₂ : ↥({u} : Set V)ᶜ}
    (hx₁ : G.Adj u x₁.1) (hx₂ : G.Adj u x₂.1) (hne : x₁ ≠ x₂)
    {p : (G.induce ({u} : Set V)ᶜ).Walk x₂ x₁} (hp : p.IsHamiltonian) : G.IsHamiltonian := by
  let q : G.Walk x₂.1 x₁.1 := p.map ⟨Subtype.val, fun {a b} h ↦ (induce_adj ..).mp h⟩
  let c : G.Walk u u := Walk.cons hx₂ (q.append (Walk.cons hx₁.symm .nil))
  have hu_not : u ∉ q.support := by
    rw [Walk.support_map, List.mem_map]; rintro ⟨z, _, hzu⟩; exact z.2 hzu
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_append]; exact ⟨hp.isPath.map Subtype.val_injective, .nil, by simp [hu_not]⟩
    · rw [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append]
      rintro (he | he)
      · exact hu_not (q.fst_mem_support_of_mem_edges he)
      · rcases Sym2.eq_iff.mp (List.mem_singleton.mp he) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact x₁.2 h1.symm
        · exact hne (Subtype.ext h2.symm)
  refine (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc, fun w ↦ ?_⟩
    |>.isHamiltonian)
  by_cases hwu : w = u
  · subst hwu; exact c.start_mem_support
  · exact List.mem_cons_of_mem _ (Walk.support_subset_support_append_left _ _
      (by rw [Walk.support_map, List.mem_map]; exact ⟨⟨w, hwu⟩, hp.mem_support ⟨w, hwu⟩, rfl⟩))

private lemma card_neighborSet_preimage_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (u : V)
    [Fintype ↥(Subtype.val ⁻¹' G.neighborSet u : Set ↥({u} : Set V)ᶜ)] :
    Fintype.card ↥(Subtype.val ⁻¹' G.neighborSet u : Set ↥({u} : Set V)ᶜ) ≤ 3 := by
  rw [Fintype.card_congr
    { toFun := fun a ↦ (⟨a.1.1, a.2⟩ : G.neighborSet u)
      invFun := fun b ↦ ⟨⟨b.1, (G.ne_of_adj ((G.mem_neighborSet u b.1).mp b.2)).symm⟩, b.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }, G.card_neighborSet_eq_degree, hG.degree_eq u]

private lemma card_sym2_set_le_two {V : Type*} (u₁ u₂ : V) [Fintype (s(u₁, u₂) : Set V)] :
    Fintype.card (s(u₁, u₂) : Set V) ≤ 2 := by
  classical
  have hsub : (Finset.univ.image (Subtype.val : (s(u₁, u₂) : Set V) → V)) ⊆ {u₁, u₂} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; simpa using a.2
  calc Fintype.card (s(u₁, u₂) : Set V)
      = (Finset.univ.image (Subtype.val : (s(u₁, u₂) : Set V) → V)).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    _ ≤ ({u₁, u₂} : Finset V).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_insert_le u₁ {u₂}

/-- **Hamiltonicity necessary condition for cubic vertex composition** (Remark L159): if `G` and
`H` are finite `3`-regular graphs and `(vertexComp G H u v f).IsHamiltonian`, then both `G` and
`H` are Hamiltonian. -/
theorem vertexComp_isHamiltonian_imp {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsRegularOfDegree 3) (hH : H.IsRegularOfDegree 3)
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v)
    (hHam : (vertexComp G H u v f).IsHamiltonian) :
    G.IsHamiltonian ∧ H.IsHamiltonian := by
  classical
  obtain ⟨w₁, hw₁⟩ := (G.degree_pos_iff_exists_adj u).mp (by rw [hG.degree_eq u]; decide)
  obtain ⟨w₂, hw₂⟩ := (H.degree_pos_iff_exists_adj v).mp (by rw [hH.degree_eq v]; decide)
  have _ : Nonempty ↥({u} : Set V₁)ᶜ := ⟨⟨w₁, hw₁.ne.symm⟩⟩
  have _ : Nonempty ↥({v} : Set V₂)ᶜ := ⟨⟨w₂, hw₂.ne.symm⟩⟩
  let φ := vertexCompJoinEquiv G H u v f
  have hHam' :
      ((G.induce ({u} : Set V₁)ᶜ).matchingJoin (H.induce ({v} : Set V₂)ᶜ) φ).IsHamiltonian :=
    vertexComp_eq_matchingJoin G H u v f ▸ hHam
  obtain ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, pG, pH, hφ₁, hφ₂, hx_ne, hy_ne, hpG, hpH⟩ :=
    matchingJoin_decompose_hamiltonian φ (card_neighborSet_preimage_le hG u) hHam'
  exact ⟨hamiltonian_of_compl_path u hx₁ hx₂ hx_ne hpG,
    hamiltonian_of_compl_path v (hφ₁ ▸ (φ ⟨x₁, hx₁⟩).2) (hφ₂ ▸ (φ ⟨x₂, hx₂⟩).2) hy_ne
      (pH.isHamiltonian_reverse.mpr hpH)⟩

private lemma hamiltonian_of_deleteEdge_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e : Sym2 V} {x₁ x₂ : V} (heq : s(x₁, x₂) = e) (hadj : G.Adj x₁ x₂)
    {p : (G.deleteEdges {e}).Walk x₂ x₁} (hp : p.IsHamiltonian) : G.IsHamiltonian := by
  let q : G.Walk x₂ x₁ := p.map (.ofLE (deleteEdges_le _))
  have hc : (Walk.cons hadj q).IsCycle := (Walk.cons_isCycle_iff q hadj).mpr
    ⟨hp.isPath.map Function.injective_id, fun hm ↦ by
      rcases List.mem_map.mp (Walk.edges_map .. ▸ hm) with ⟨e', he', heq'⟩
      have hmem := p.edges_subset_edgeSet he'
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
      exact hmem.2 ((by simpa using heq' : e' = s(x₁, x₂)).trans heq)⟩
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨hc, fun w ↦ List.mem_cons_of_mem _ (by simpa [q] using hp.mem_support w)⟩).isHamiltonian

/-- **Hamiltonicity necessary condition for cubic edge composition** (Remark L159): if
`e₁ ∈ G.edgeSet`, `e₂ ∈ H.edgeSet`, and `(edgeComp G H e₁ e₂ f).IsHamiltonian`, then both `G` and
`H` are Hamiltonian. -/
theorem edgeComp_isHamiltonian_imp {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂))
    (hHam : (edgeComp G H e₁ e₂ f).IsHamiltonian) :
    G.IsHamiltonian ∧ H.IsHamiltonian := by
  classical
  induction e₁ using Sym2.ind with | h u₁ u₂ =>
  induction e₂ using Sym2.ind with | h v₁ v₂ =>
  have _ : Nonempty V₁ := ⟨u₁⟩; have _ : Nonempty V₂ := ⟨v₁⟩
  have hHam' :
      ((G.deleteEdges {s(u₁, u₂)}).matchingJoin (H.deleteEdges {s(v₁, v₂)}) f).IsHamiltonian :=
    edgeComp_eq_matchingJoin G H s(u₁, u₂) s(v₁, v₂) f ▸ hHam
  obtain ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, pG, pH, hφ₁, hφ₂, hx_ne, hy_ne, hpG, hpH⟩ :=
    matchingJoin_decompose_hamiltonian f ((card_sym2_set_le_two u₁ u₂).trans (by decide)) hHam'
  have he₁_eq := sym2_eq_of_mem_of_ne hx₁ hx₂ hx_ne
  have he₂_eq := sym2_eq_of_mem_of_ne (hφ₁ ▸ (f ⟨x₁, hx₁⟩).2) (hφ₂ ▸ (f ⟨x₂, hx₂⟩).2) hy_ne
  exact ⟨hamiltonian_of_deleteEdge_path he₁_eq (G.mem_edgeSet.mp (he₁_eq.symm ▸ he₁)) hpG,
    hamiltonian_of_deleteEdge_path he₂_eq (H.mem_edgeSet.mp (he₂_eq.symm ▸ he₂))
      (pH.isHamiltonian_reverse.mpr hpH)⟩

end CubicHamiltonian

end Papers.arxiv_2110_04985
