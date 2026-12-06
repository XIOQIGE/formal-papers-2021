module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.Expressibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Raising and Closure of Simple Hypergraphs (Section 9: Lemmas 9.2 and 9.5)

This module formalizes the foundational Section 9 constructions for Hofman–Różycki
(`arXiv:2109.03025`):

- Transpositions (`swap`), single-vertex cutting (`cutOne`), and single-vertex enrichment
  (`enrichOne`), together with their subweight formulas.
- **Lemma 9.2 (`lem:simple sum is simple`)**: closure of `(m, a)`-simple hypergraphs under
  summation, scaling, zero, and arbitrary `ℤ`-linear combinations.
- **Lemma 9.5 (`lem:simple graph raising`)**: raising `(m, a)`-simple `k`-hypergraphs in
  `ℤ-Sums(Eq({G_α}))` to `(m + 1, a)`-simple `(k + 1)`-hypergraphs in `ℤ-Sums(Eq({G}))`.
-/

namespace Papers.arxiv_2109_03025

public section

namespace Hypergraph

variable {D : Type*} {k d : ℕ}

/-! ### Transposition action (`swap`) and single-vertex `cutOne` / `enrichOne` -/

/-- Swap two vertices `α, α' : D` in a `k`-hypergraph `G`. -/
@[expose] def swap [DecidableEq D] (G : Hypergraph D k d) (α α' : D) : Hypergraph D k d :=
  G.permAct (Equiv.swap α α')

@[simp] theorem swap_weight [DecidableEq D] (G : Hypergraph D k d) (α α' : D) (e : Finset D) :
    (G.swap α α').weight e = G.weight (e.map (Equiv.swap α α').toEmbedding) := rfl

theorem swap_mem_eqClass [DecidableEq D] {ℋ : Set (Hypergraph D k d)}
    {G : Hypergraph D k d} (hG : G ∈ eqClass ℋ) (α α' : D) :
    G.swap α α' ∈ eqClass ℋ :=
  permAct_mem_eqClass hG (Equiv.swap α α')

/-- Cut a single vertex `α` from a `(k + 1)`-hypergraph `G`, yielding a `k`-hypergraph `G_α`
whose edges are `e` (`α ∉ e`) with weight `μ_G(insert α e)` (Section 9). -/
@[expose] def cutOne [DecidableEq D] (G : Hypergraph D (k + 1) d) (α : D) : Hypergraph D k d where
  verts := G.verts.erase α
  weight e := if α ∉ e then G.weight (insert α e) else 0
  weight_eq_zero e he := by
    by_cases hα : α ∈ e
    · simp [hα]
    · simp only [hα, not_false_eq_true, ↓reduceIte]
      rcases he with hcard | hsub
      · apply G.weight_eq_zero_of_card_ne
        rw [Finset.card_insert_of_notMem hα]
        omega
      · apply G.weight_eq_zero_of_not_subset
        intro hsub'
        apply hsub
        intro x hx
        have hxV : x ∈ G.verts := hsub' (Finset.mem_insert_of_mem hx)
        have hxne : x ≠ α := fun h => hα (h ▸ hx)
        exact Finset.mem_erase.mpr ⟨hxne, hxV⟩

@[simp] theorem cutOne_verts [DecidableEq D] (G : Hypergraph D (k + 1) d) (α : D) :
    (G.cutOne α).verts = G.verts.erase α := rfl

@[simp] theorem cutOne_weight [DecidableEq D] (G : Hypergraph D (k + 1) d) (α : D) (e : Finset D) :
    (G.cutOne α).weight e = if α ∉ e then G.weight (insert α e) else 0 := rfl

theorem cutOne_subWeight [DecidableEq D] (G : Hypergraph D (k + 1) d) {α : D} {X : Finset D}
    (hα : α ∉ X) : (G.cutOne α).subWeight X = G.subWeight (insert α X) := by
  rw [subWeight_eq_sum_edges, subWeight_eq_sum_edges]
  refine Finset.sum_bij (fun e _ => insert α e) ?_ ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨hed, hXe⟩
    have hne : (G.cutOne α).weight e ≠ 0 := (mem_edges_iff_weight_ne_zero).mp hed
    have hαe : α ∉ e := by
      intro hmem; apply hne; simp [cutOne_weight, hmem]
    have hGne : G.weight (insert α e) ≠ 0 := by
      simpa [cutOne_weight, hαe] using hne
    exact Finset.mem_filter.mpr
      ⟨mem_edges_iff_weight_ne_zero.mpr hGne, Finset.insert_subset_insert α hXe⟩
  · intro e₁ he₁ e₂ he₂ heq
    have hne₁ : (G.cutOne α).weight e₁ ≠ 0 :=
      (mem_edges_iff_weight_ne_zero).mp (Finset.mem_filter.mp he₁).1
    have hne₂ : (G.cutOne α).weight e₂ ≠ 0 :=
      (mem_edges_iff_weight_ne_zero).mp (Finset.mem_filter.mp he₂).1
    have hα₁ : α ∉ e₁ := fun h => hne₁ (by simp [cutOne_weight, h])
    have hα₂ : α ∉ e₂ := fun h => hne₂ (by simp [cutOne_weight, h])
    have := congrArg (fun s => s.erase α) heq
    simpa [Finset.erase_insert hα₁, Finset.erase_insert hα₂] using this
  · intro e' he'
    rcases Finset.mem_filter.mp he' with ⟨hed', hins⟩
    have hαe' : α ∈ e' := hins (Finset.mem_insert_self α X)
    have hXe' : X ⊆ e'.erase α := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => hα (h ▸ hx), hins (Finset.mem_insert_of_mem hx)⟩
    have hne : (G.cutOne α).weight (e'.erase α) ≠ 0 := by
      rw [cutOne_weight, ite_eq_left (Finset.notMem_erase α e'), Finset.insert_erase hαe']
      exact mem_edges_iff_weight_ne_zero.mp hed'
    exact ⟨e'.erase α,
      Finset.mem_filter.mpr ⟨mem_edges_iff_weight_ne_zero.mpr hne, hXe'⟩,
      Finset.insert_erase hαe'⟩
  · intro e he
    have hne : (G.cutOne α).weight e ≠ 0 :=
      (mem_edges_iff_weight_ne_zero).mp (Finset.mem_filter.mp he).1
    have hαe : α ∉ e := fun h => hne (by simp [cutOne_weight, h])
    simp [cutOne_weight, hαe]

/-- Enrich a `k`-hypergraph `F` with a single vertex `α`, yielding a `(k + 1)`-hypergraph `F^α`
whose edges are `insert α e` (`e` an edge of `F`) with weight `μ_F(e)` (Section 9). -/
@[expose] def enrichOne [DecidableEq D] (F : Hypergraph D k d) (α : D) : Hypergraph D (k + 1) d
    where
  verts := insert α F.verts
  weight e := if α ∈ e then F.weight (e.erase α) else 0
  weight_eq_zero e he := by
    by_cases hα : α ∈ e
    · simp only [hα, ↓reduceIte]
      rcases he with hcard | hsub
      · apply F.weight_eq_zero_of_card_ne
        have hpos : 1 ≤ e.card := Finset.card_pos.mpr ⟨α, hα⟩
        rw [Finset.card_erase_of_mem hα]
        omega
      · apply F.weight_eq_zero_of_not_subset
        intro hsub'
        apply hsub
        intro x hx
        by_cases hxα : x = α
        · exact hxα ▸ Finset.mem_insert_self α F.verts
        · exact Finset.mem_insert_of_mem (hsub' (Finset.mem_erase.mpr ⟨hxα, hx⟩))
    · simp [hα]

@[simp] theorem enrichOne_verts [DecidableEq D] (F : Hypergraph D k d) (α : D) :
    (F.enrichOne α).verts = insert α F.verts := rfl

@[simp] theorem enrichOne_weight [DecidableEq D] (F : Hypergraph D k d) (α : D) (e : Finset D) :
    (F.enrichOne α).weight e = if α ∈ e then F.weight (e.erase α) else 0 := rfl

/-- Fundamental subWeight identity for `enrichOne`: if `α ∉ F.verts`, then
`(F.enrichOne α).subWeight X` equals `F.subWeight (X.erase α)` when `α ∈ X` and `F.subWeight X`
when `α ∉ X`. -/
theorem enrichOne_subWeight [DecidableEq D] {F : Hypergraph D k d} {α : D} (hα : α ∉ F.verts)
    (X : Finset D) :
    (F.enrichOne α).subWeight X = if α ∈ X then F.subWeight (X.erase α) else F.subWeight X := by
  have hbij : ∀ (Y : Finset D), α ∉ Y →
      (∀ e : Finset D, α ∈ e → (X ⊆ e ↔ Y ⊆ e.erase α)) →
      (F.enrichOne α).subWeight X = F.subWeight Y := by
    intro Y _ hiff
    rw [subWeight_eq_sum_edges, subWeight_eq_sum_edges]
    refine Finset.sum_bij (fun e _ => e.erase α) ?_ ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hed, hXe⟩
      have hne : (F.enrichOne α).weight e ≠ 0 := mem_edges_iff_weight_ne_zero.mp hed
      have hαe : α ∈ e := by
        by_contra hnot; apply hne; simp [enrichOne_weight, hnot]
      have hFne : F.weight (e.erase α) ≠ 0 := by simpa [enrichOne_weight, hαe] using hne
      exact Finset.mem_filter.mpr
        ⟨mem_edges_iff_weight_ne_zero.mpr hFne, (hiff e hαe).mp hXe⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hne₁ := mem_edges_iff_weight_ne_zero.mp (Finset.mem_filter.mp he₁).1
      have hne₂ := mem_edges_iff_weight_ne_zero.mp (Finset.mem_filter.mp he₂).1
      have hα₁ : α ∈ e₁ := by by_contra h; exact hne₁ (by simp [enrichOne_weight, h])
      have hα₂ : α ∈ e₂ := by by_contra h; exact hne₂ (by simp [enrichOne_weight, h])
      rw [← Finset.insert_erase hα₁, ← Finset.insert_erase hα₂, heq]
    · intro e' he'
      rcases Finset.mem_filter.mp he' with ⟨hed', hYe'⟩
      have hαe' : α ∉ e' := fun h => hα ((mem_edges_iff.mp hed').2.1 h)
      have hαins : α ∈ insert α e' := Finset.mem_insert_self α e'
      have her : (insert α e').erase α = e' := Finset.erase_insert hαe'
      have hne : (F.enrichOne α).weight (insert α e') ≠ 0 := by
        rw [enrichOne_weight, ite_eq_left hαins, her]
        exact mem_edges_iff_weight_ne_zero.mp hed'
      refine ⟨insert α e', Finset.mem_filter.mpr
        ⟨mem_edges_iff_weight_ne_zero.mpr hne,
          (hiff (insert α e') hαins).mpr (by rw [her]; exact hYe')⟩, her⟩
    · intro e he
      have hne := mem_edges_iff_weight_ne_zero.mp (Finset.mem_filter.mp he).1
      have hαe : α ∈ e := by by_contra h; exact hne (by simp [enrichOne_weight, h])
      simp [enrichOne_weight, hαe]
  split_ifs with hαX
  · refine hbij (X.erase α) (Finset.notMem_erase α X) fun e hαe => ?_
    constructor
    · exact fun h => Finset.erase_subset_erase α h
    · intro h x hx
      by_cases hxα : x = α
      · exact hxα ▸ hαe
      · exact Finset.erase_subset α e (h (Finset.mem_erase.mpr ⟨hxα, hx⟩))
  · refine hbij X hαX fun e _ => ?_
    constructor
    · intro h x hx
      exact Finset.mem_erase.mpr ⟨fun heq => hαX (heq ▸ hx), h hx⟩
    · exact fun h => h.trans (Finset.erase_subset α e)

/-- Subweight of the difference `F.enrichOne α - F.enrichOne α'` when `α, α' ∉ F.verts` and
`α ≠ α'`. -/
theorem enrichOne_sub_subWeight [DecidableEq D] {F : Hypergraph D k d} {α α' : D}
    (hα : α ∉ F.verts) (hα' : α' ∉ F.verts) (hne : α ≠ α') (X : Finset D) :
    (F.enrichOne α - F.enrichOne α').subWeight X =
      if α ∈ X then
        (if α' ∈ X then 0 else F.subWeight (X.erase α))
      else
        (if α' ∈ X then -F.subWeight (X.erase α') else 0) := by
  rw [subWeight_sub, enrichOne_subWeight hα X, enrichOne_subWeight hα' X]
  by_cases h1 : α ∈ X <;> by_cases h2 : α' ∈ X
  · have hnot1 : ¬ X.erase α ⊆ F.verts := fun h => hα' (h (Finset.mem_erase.mpr ⟨hne.symm, h2⟩))
    have hnot2 : ¬ X.erase α' ⊆ F.verts := fun h => hα (h (Finset.mem_erase.mpr ⟨hne, h1⟩))
    simp [h1, h2, subWeight_eq_zero_of_not_subset F hnot1,
      subWeight_eq_zero_of_not_subset F hnot2]
  · have hnot : ¬ X ⊆ F.verts := fun h => hα (h h1)
    simp [h1, h2, subWeight_eq_zero_of_not_subset F hnot]
  · have hnot : ¬ X ⊆ F.verts := fun h => hα' (h h2)
    simp [h1, h2, subWeight_eq_zero_of_not_subset F hnot]
  · simp [h1, h2]

/-! ### Lemma 9.2 (`lem:simple sum is simple`) and closure of simple weights -/

/-- Any `(m, a)`-simple hypergraph can be permuted to match any other `(m, a')`-simple witness
`(α', β', C')` of the same level `m ≤ k`. -/
theorem isSimple_align [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {S : Hypergraph D k d} (hS : IsSimple m a S)
    {α' β' : Fin m → D} {C' : Finset D}
    (hα' : Function.Injective α') (hβ' : Function.Injective β')
    (hAB' : Disjoint (Finset.univ.image α') (Finset.univ.image β'))
    (hAC' : Disjoint (Finset.univ.image α') C')
    (hBC' : Disjoint (Finset.univ.image β') C')
    (hC' : C'.card = if m = k then 0 else 2 * (k - m) - 1) :
    ∃ π : Equiv.Perm D, IsSimpleWitness m a (S.permAct π) α' β' C' := by
  rcases hS with ⟨_, α, β, C, hα, hβ, hAB, hAC, hBC, hverts, hC, htrans, hother, hlt⟩
  let A := Finset.univ.image α
  let B := Finset.univ.image β
  let A' := Finset.univ.image α'
  let B' := Finset.univ.image β'
  let eA1 : Fin m ≃ A := Equiv.ofBijective
    (fun i => ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hα (Subtype.mk.inj h), fun ⟨_, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let eA2 : Fin m ≃ A' := Equiv.ofBijective
    (fun i => ⟨α' i, Finset.mem_image_of_mem α' (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hα' (Subtype.mk.inj h), fun ⟨_, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let eA : A' ≃ A := eA2.symm.trans eA1
  have heA : ∀ i : Fin m, (eA ⟨α' i, Finset.mem_image_of_mem α' (Finset.mem_univ i)⟩).1 = α i := by
    intro i
    change (eA1 (eA2.symm (eA2 i))).1 = α i
    rw [Equiv.symm_apply_apply]; rfl
  let eB1 : Fin m ≃ B := Equiv.ofBijective
    (fun i => ⟨β i, Finset.mem_image_of_mem β (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hβ (Subtype.mk.inj h), fun ⟨_, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let eB2 : Fin m ≃ B' := Equiv.ofBijective
    (fun i => ⟨β' i, Finset.mem_image_of_mem β' (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hβ' (Subtype.mk.inj h), fun ⟨_, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let eB : B' ≃ B := eB2.symm.trans eB1
  have heB : ∀ i : Fin m, (eB ⟨β' i, Finset.mem_image_of_mem β' (Finset.mem_univ i)⟩).1 = β i := by
    intro i
    change (eB1 (eB2.symm (eB2 i))).1 = β i
    rw [Equiv.symm_apply_apply]; rfl
  have hCC' : Fintype.card C = Fintype.card C' := by
    simp only [Fintype.card_coe, hC, hC']
  let gC : C ≃ C' := Fintype.equivOfCardEq hCC'
  let f : ↥(A' ∪ B' ∪ C') ≃ ↥(A ∪ B ∪ C) :=
    { toFun := fun x =>
        if h1 : x.1 ∈ A' then
          ⟨(eA ⟨x.1, h1⟩).1, Finset.mem_union_left _ (Finset.mem_union_left _ (eA ⟨x.1, h1⟩).2)⟩
        else if h2 : x.1 ∈ B' then
          ⟨(eB ⟨x.1, h2⟩).1, Finset.mem_union_left _ (Finset.mem_union_right _ (eB ⟨x.1, h2⟩).2)⟩
        else
          have h3 : x.1 ∈ C' := by
            rcases Finset.mem_union.mp x.2 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1' | h2'
              · exact absurd h1' h1
              · exact absurd h2' h2
            · exact h3
          ⟨(gC.symm ⟨x.1, h3⟩).1, Finset.mem_union_right _ (gC.symm ⟨x.1, h3⟩).2⟩
      invFun := fun y =>
        if h1 : y.1 ∈ A then
          ⟨(eA.symm ⟨y.1, h1⟩).1,
            Finset.mem_union_left _ (Finset.mem_union_left _ (eA.symm ⟨y.1, h1⟩).2)⟩
        else if h2 : y.1 ∈ B then
          ⟨(eB.symm ⟨y.1, h2⟩).1,
            Finset.mem_union_left _ (Finset.mem_union_right _ (eB.symm ⟨y.1, h2⟩).2)⟩
        else
          have h3 : y.1 ∈ C := by
            rcases Finset.mem_union.mp y.2 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1' | h2'
              · exact absurd h1' h1
              · exact absurd h2' h2
            · exact h3
          ⟨(gC ⟨y.1, h3⟩).1, Finset.mem_union_right _ (gC ⟨y.1, h3⟩).2⟩
      left_inv := fun x => by
        by_cases h1 : x.1 ∈ A'
        · simp only [dite_eq_left h1, (eA ⟨x.1, h1⟩).2]
          ext; simp
        · by_cases h2 : x.1 ∈ B'
          · have hnotA : (eB ⟨x.1, h2⟩).1 ∉ A := Finset.disjoint_right.mp hAB (eB ⟨x.1, h2⟩).2
            simp only [dite_eq_right h1, dite_eq_left h2, dite_eq_right hnotA, (eB ⟨x.1, h2⟩).2]
            ext; simp
          · have h3 : x.1 ∈ C' := by
              rcases Finset.mem_union.mp x.2 with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1' | h2'
                · exact absurd h1' h1
                · exact absurd h2' h2
              · exact h3
            have hnotA : (gC.symm ⟨x.1, h3⟩).1 ∉ A :=
              Finset.disjoint_right.mp hAC (gC.symm ⟨x.1, h3⟩).2
            have hnotB : (gC.symm ⟨x.1, h3⟩).1 ∉ B :=
              Finset.disjoint_right.mp hBC (gC.symm ⟨x.1, h3⟩).2
            simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right hnotA,
              dite_eq_right hnotB]
            ext; simp
      right_inv := fun y => by
        by_cases h1 : y.1 ∈ A
        · simp only [dite_eq_left h1, (eA.symm ⟨y.1, h1⟩).2]
          ext; simp
        · by_cases h2 : y.1 ∈ B
          · have hnotA : (eB.symm ⟨y.1, h2⟩).1 ∉ A' :=
              Finset.disjoint_right.mp hAB' (eB.symm ⟨y.1, h2⟩).2
            simp only [dite_eq_right h1, dite_eq_left h2, dite_eq_right hnotA,
              (eB.symm ⟨y.1, h2⟩).2]
            ext; simp
          · have h3 : y.1 ∈ C := by
              rcases Finset.mem_union.mp y.2 with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1' | h2'
                · exact absurd h1' h1
                · exact absurd h2' h2
              · exact h3
            have hnotA : (gC ⟨y.1, h3⟩).1 ∉ A' := Finset.disjoint_right.mp hAC' (gC ⟨y.1, h3⟩).2
            have hnotB : (gC ⟨y.1, h3⟩).1 ∉ B' := Finset.disjoint_right.mp hBC' (gC ⟨y.1, h3⟩).2
            simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right hnotA,
              dite_eq_right hnotB]
            ext; simp }
  obtain ⟨π, hπ⟩ := exists_perm_extending_finset_equiv f
  have hπα : π.symm ∘ α = α' := by
    ext i
    simp only [Function.comp_apply]
    apply π.injective
    rw [Equiv.apply_symm_apply]
    have hA'i : α' i ∈ A' := Finset.mem_image_of_mem α' (Finset.mem_univ i)
    have hmem : α' i ∈ A' ∪ B' ∪ C' := Finset.mem_union_left _ (Finset.mem_union_left _ hA'i)
    rw [hπ (α' i) hmem]
    simp only [f, Equiv.coe_fn_mk, dite_eq_left hA'i]
    exact (heA i).symm
  have hπβ : π.symm ∘ β = β' := by
    ext i
    simp only [Function.comp_apply]
    apply π.injective
    rw [Equiv.apply_symm_apply]
    have hB'i : β' i ∈ B' := Finset.mem_image_of_mem β' (Finset.mem_univ i)
    have hnotA' : β' i ∉ A' := Finset.disjoint_right.mp hAB' hB'i
    have hmem : β' i ∈ A' ∪ B' ∪ C' := Finset.mem_union_left _ (Finset.mem_union_right _ hB'i)
    rw [hπ (β' i) hmem]
    simp only [f, Equiv.coe_fn_mk, dite_eq_right hnotA', dite_eq_left hB'i]
    exact (heB i).symm
  have hπC : C.map π.symm.toEmbedding = C' := by
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hxC' : (gC ⟨c, hc⟩).1 ∈ C' := (gC ⟨c, hc⟩).2
      have hnotA' : (gC ⟨c, hc⟩).1 ∉ A' := Finset.disjoint_right.mp hAC' hxC'
      have hnotB' : (gC ⟨c, hc⟩).1 ∉ B' := Finset.disjoint_right.mp hBC' hxC'
      have hmem : (gC ⟨c, hc⟩).1 ∈ A' ∪ B' ∪ C' := Finset.mem_union_right _ hxC'
      have hπg : π (gC ⟨c, hc⟩).1 = c := by
        rw [hπ _ hmem]
        simp only [f, Equiv.coe_fn_mk, dite_eq_right hnotA', dite_eq_right hnotB']
        simp
      have : π.symm c = (gC ⟨c, hc⟩).1 := by apply π.injective; simpa using hπg.symm
      rw [this]; exact hxC'
    · intro hxC'
      have hnotA' : x ∉ A' := Finset.disjoint_right.mp hAC' hxC'
      have hnotB' : x ∉ B' := Finset.disjoint_right.mp hBC' hxC'
      have hmem : x ∈ A' ∪ B' ∪ C' := Finset.mem_union_right _ hxC'
      refine ⟨(gC.symm ⟨x, hxC'⟩).1, (gC.symm ⟨x, hxC'⟩).2, ?_⟩
      apply π.injective
      rw [Equiv.apply_symm_apply, hπ x hmem]
      simp only [f, Equiv.coe_fn_mk, dite_eq_right hnotA', dite_eq_right hnotB']
  have hw' := isSimpleWitness_permAct π ⟨hα, hβ, hAB, hAC, hBC, hverts, hC, htrans, hother, hlt⟩
  rw [hπα, hπβ, hπC] at hw'
  exact ⟨π, hw'⟩

/-- **Lemma 9.2 (`lem:simple sum is simple`)**: If `S₁` is `(m, a₁)`-simple and `S₂` is
`(m, a₂)`-simple, then there exists an `(m, a₁ + a₂)`-simple `S` in `ℤ-Sums(Eq({S₁, S₂}))`.
In particular, if both `S₁, S₂ ∈ ℤ-Sums(Eq(ℋ))`, then `S ∈ ℤ-Sums(Eq(ℋ))`. -/
theorem lem_simple_sum_is_simple [DecidableEq D] {m : ℕ} {a₁ a₂ : Fin d → ℤ}
    {S₁ S₂ : Hypergraph D k d} (h₁ : IsSimple m a₁ S₁) (h₂ : IsSimple m a₂ S₂) :
    ∃ π : Equiv.Perm D, IsSimple m (a₁ + a₂) (S₁ + S₂.permAct π) := by
  rcases h₁ with ⟨hm, α, β, C, hα, hβ, hAB, hAC, hBC, hverts₁, hC, htrans₁, hother₁, hlt₁⟩
  obtain ⟨π, _, _, _, _, _, hverts₂, _, htrans₂, hother₂, hlt₂⟩ :=
    isSimple_align h₂ hα hβ hAB hAC hBC hC
  have hsum_verts : (S₁ + S₂.permAct π).verts = Finset.univ.image α ∪ Finset.univ.image β ∪ C := by
    rw [add_verts, hverts₁, hverts₂, Finset.union_idempotent]
  refine ⟨π, hm, α, β, C, hα, hβ, hAB, hAC, hBC, hsum_verts, hC, ?_, ?_, ?_⟩
  · intro c
    rw [subWeight_add, htrans₁ c, htrans₂ c]
    ext j; simp; ring
  · intro X hX hXc hnot
    have hX₁ : X ⊆ S₁.verts := by rw [hverts₁, ← hsum_verts]; exact hX
    have hX₂ : X ⊆ (S₂.permAct π).verts := by rw [hverts₂, ← hsum_verts]; exact hX
    rw [subWeight_add, hother₁ X hX₁ hXc hnot, hother₂ X hX₂ hXc hnot, add_zero]
  · intro X hX hXc
    have hX₁ : X ⊆ S₁.verts := by rw [hverts₁, ← hsum_verts]; exact hX
    have hX₂ : X ⊆ (S₂.permAct π).verts := by rw [hverts₂, ← hsum_verts]; exact hX
    rw [subWeight_add, hlt₁ X hX₁ hXc, hlt₂ X hX₂ hXc, add_zero]

/-- Scaling an `(m, a)`-simple hypergraph by `c : ℤ` gives an `(m, c • a)`-simple hypergraph. -/
theorem isSimple_smul [DecidableEq D] {m : ℕ} {a : Fin d → ℤ} {S : Hypergraph D k d}
    (c : ℤ) (hS : IsSimple m a S) : IsSimple m (c • a) (c • S) := by
  rcases hS with ⟨hm, α, β, C, hα, hβ, hAB, hAC, hBC, hverts, hC, htrans, hother, hlt⟩
  refine ⟨hm, α, β, C, hα, hβ, hAB, hAC, hBC, by simpa using hverts, hC, ?_, ?_, ?_⟩
  · intro ch
    rw [subWeight_smul, htrans ch]
    ext j; simp; ring
  · intro X hX hXc hnot
    rw [subWeight_smul, hother X (by simpa using hX) hXc hnot]
    ext j; simp
  · intro X hX hXc
    rw [subWeight_smul, hlt X (by simpa using hX) hXc]
    ext j; simp

/-- For every `m ≤ k`, there exists an `(m, 0)`-simple `k`-hypergraph with weight `0` (hence in
`ℤ-Sums(Eq(ℋ))` for any `ℋ`). -/
theorem exists_isSimple_zero [DecidableEq D] [Infinite D] {m : ℕ} (hm : m ≤ k) :
    ∃ S : Hypergraph D k d, IsSimple m 0 S ∧ S.weight = 0 := by
  let csz : ℕ := if m = k then 0 else 2 * (k - m) - 1
  obtain ⟨V, _, hVcard⟩ := exists_superset_card (∅ : Finset D) (2 * m + csz)
  have hVeq : V.card = 2 * m + csz := by simp [hVcard]
  let e : Fin (2 * m + csz) ≃ V := (Fintype.equivFinOfCardEq (by simp [hVeq])).symm
  let α : Fin m → D := fun i => (e ⟨i.1, by omega⟩).1
  let β : Fin m → D := fun i => (e ⟨m + i.1, by omega⟩).1
  let C : Finset D :=
    (Finset.univ.filter (fun j : Fin (2 * m + csz) => 2 * m ≤ j.1)).image (fun j => (e j).1)
  have hα : Function.Injective α := fun i j hij => by
    have := e.injective (Subtype.ext hij)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hβ : Function.Injective β := fun i j hij => by
    have := e.injective (Subtype.ext hij)
    have hval := congrArg Fin.val this
    simp only at hval
    exact Fin.ext (by omega)
  have hAB : Disjoint (Finset.univ.image α) (Finset.univ.image β) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, _, hj⟩
    have := congrArg Fin.val (e.injective (Subtype.ext hj))
    simp only at this
    omega
  have hAC : Disjoint (Finset.univ.image α) C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨j, hj, hjeq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := congrArg Fin.val (e.injective (Subtype.ext hjeq))
    simp only at this
    omega
  have hBC : Disjoint (Finset.univ.image β) C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_image.mp hxB with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨j, hj, hjeq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := congrArg Fin.val (e.injective (Subtype.ext hjeq))
    simp only at this
    omega
  have hCcard : C.card = csz := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h))]
    have hbij : (Finset.univ.filter (fun j : Fin (2 * m + csz) => 2 * m ≤ j.1)).card =
        (Finset.range csz).card := by
      refine Finset.card_bij (fun j _ => j.1 - 2 * m) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro a ha
        have ha' : a < csz := Finset.mem_range.mp ha
        exact ⟨⟨2 * m + a, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  let S : Hypergraph D k d :=
    { verts := Finset.univ.image α ∪ Finset.univ.image β ∪ C
      weight := 0
      weight_eq_zero := fun _ _ => rfl }
  have hSsub0 : ∀ X : Finset D, S.subWeight X = 0 := fun X => by
    simp [subWeight_eq, S]
  refine ⟨S, ⟨hm, α, β, C, hα, hβ, hAB, hAC, hBC, rfl, hCcard, ?_, ?_, ?_⟩, rfl⟩
  · intro c; simp [hSsub0]
  · intro X _ _ _; exact hSsub0 X
  · intro X _ _; exact hSsub0 X

/-- Closure under `ℤ`-linear combinations: if every generator `w ∈ W` admits an `(m, w)`-simple
hypergraph in `ℤ-Sums(Eq(ℋ))`, then every `g ∈ zSums W` admits an `(m, g)`-simple hypergraph in
`ℤ-Sums(Eq(ℋ))`. -/
theorem exists_isSimple_of_mem_zSums [DecidableEq D] [Infinite D] {m : ℕ}
    (hm : m ≤ k) {ℋ : Set (Hypergraph D k d)} {W : Set (Fin d → ℤ)}
    (hW : ∀ w ∈ W, ∃ S : Hypergraph D k d, IsSimple m w S ∧ InZSums (eqClass ℋ) S)
    {g : Fin d → ℤ} (hg : g ∈ zSums W) :
    ∃ S : Hypergraph D k d, IsSimple m g S ∧ InZSums (eqClass ℋ) S := by
  rw [mem_zSums_iff_exists_list] at hg
  rcases hg with ⟨l, hl, rfl⟩
  induction l with
  | nil =>
    obtain ⟨S, hSsimp, hSw⟩ := exists_isSimple_zero (D := D) (d := d) hm
    exact ⟨S, hSsimp, inZSums_of_weight_eq (zero_inZSums _) hSw.symm⟩
  | cons p ps ih =>
    obtain ⟨S₁, hS₁simp, hS₁in⟩ := hW p.2 (hl p (by simp))
    obtain ⟨S₂, hS₂simp, hS₂in⟩ := ih (fun q hq => hl q (by simp [hq]))
    have hS₁' : IsSimple m (p.1 • p.2) (p.1 • S₁) := isSimple_smul p.1 hS₁simp
    obtain ⟨π, hsum_simp⟩ := lem_simple_sum_is_simple hS₁' hS₂simp
    exact ⟨p.1 • S₁ + S₂.permAct π, hsum_simp,
      add_inZSums (smul_inZSums p.1 hS₁in) (permAct_inZSums hS₂in π)⟩

/-! ### Lemma 9.5 (`lem:simple graph raising`) -/

/-- Point 1 of **Lemma 9.5 (`lem:simple graph raising`)**: if `S` is an `(m, a)`-simple
`k`-hypergraph and `α, α' ∉ S.verts` with `α ≠ α'`, then `S.enrichOne α - S.enrichOne α'` is an
`(m + 1, a)`-simple `(k + 1)`-hypergraph. -/
theorem lem_simple_graph_raising_isSimple [DecidableEq D] {m : ℕ} {a : Fin d → ℤ}
    {S : Hypergraph D k d} (hS : IsSimple m a S) {α α' : D}
    (hα : α ∉ S.verts) (hα' : α' ∉ S.verts) (hne : α ≠ α') :
    IsSimple (m + 1) a (S.enrichOne α - S.enrichOne α') := by
  rcases hS with ⟨hm, αS, βS, C, hαS, hβS, hAB, hAC, hBC, hverts, hC, htrans, hother, hlt⟩
  let αT : Fin (m + 1) → D := Fin.cons α αS
  let βT : Fin (m + 1) → D := Fin.cons α' βS
  have hα_notA : α ∉ Finset.univ.image αS := fun h =>
    hα (hverts ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hα_notB : α ∉ Finset.univ.image βS := fun h =>
    hα (hverts ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hα_notC : α ∉ C := fun h => hα (hverts ▸ Finset.mem_union_right _ h)
  have hα'_notA : α' ∉ Finset.univ.image αS := fun h =>
    hα' (hverts ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hα'_notB : α' ∉ Finset.univ.image βS := fun h =>
    hα' (hverts ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hα'_notC : α' ∉ C := fun h => hα' (hverts ▸ Finset.mem_union_right _ h)
  have himgA : Finset.univ.image αT = insert α (Finset.univ.image αS) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  have himgB : Finset.univ.image βT = insert α' (Finset.univ.image βS) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  have hαT : Function.Injective αT := by
    intro i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · intro _; rfl
    · intro j' h; exfalso; exact hα_notA (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩)
    · intro i' h; exfalso; exact hα_notA (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩)
    · intro i' j' h; exact congrArg Fin.succ (hαS h)
  have hβT : Function.Injective βT := by
    intro i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · intro _; rfl
    · intro j' h; exfalso; exact hα'_notB (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩)
    · intro i' h; exfalso; exact hα'_notB (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩)
    · intro i' j' h; exact congrArg Fin.succ (hβS h)
  have hABT : Disjoint (Finset.univ.image αT) (Finset.univ.image βT) := by
    rw [himgA, himgB, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    exact ⟨by simp [hne, hα_notB], hα'_notA, hAB⟩
  have hACT : Disjoint (Finset.univ.image αT) C := by
    rw [himgA, Finset.disjoint_insert_left]; exact ⟨hα_notC, hAC⟩
  have hBCT : Disjoint (Finset.univ.image βT) C := by
    rw [himgB, Finset.disjoint_insert_left]; exact ⟨hα'_notC, hBC⟩
  have hvertsT : (S.enrichOne α - S.enrichOne α').verts =
      Finset.univ.image αT ∪ Finset.univ.image βT ∪ C := by
    rw [sub_verts, enrichOne_verts, enrichOne_verts, himgA, himgB, hverts]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hCT : C.card = if m + 1 = k + 1 then 0 else 2 * (k + 1 - (m + 1)) - 1 := by
    simpa [Nat.succ_eq_add_one] using hC
  have htr_eq : ∀ c : Fin (m + 1) → Bool,
      simpleTransversal αT βT c =
        insert (if c 0 then α' else α) (simpleTransversal αS βS (fun i => c i.succ)) := by
    intro c
    ext x
    simp only [simpleTransversal_eq, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ ?_ i
      · exact Or.inl (by simp [αT, βT])
      · intro j; exact Or.inr ⟨j, by simp [αT, βT]⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, by simp [αT, βT]⟩
      · exact ⟨j.succ, by simp [αT, βT]⟩
  have hcnt_eq : ∀ c : Fin (m + 1) → Bool,
      (Finset.univ.filter (fun i : Fin (m + 1) => c i = true)).card =
        (if c 0 = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin m => c i.succ = true)).card := by
    intro c
    have hsplit : (Finset.univ.filter (fun i : Fin (m + 1) => c i = true)) =
        (if c 0 = true then {0} else ∅) ∪
          (Finset.univ.filter (fun i : Fin m => c i.succ = true)).image Fin.succ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      refine Fin.cases ?_ ?_ i
      · cases c 0 <;> simp
      · intro j; cases c 0 <;> simp
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (Fin.succ_injective m)]
      cases c 0 <;> simp
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases Finset.mem_image.mp hi₂ with ⟨j, _, rfl⟩
      cases hc0 : c 0 <;> simp [hc0] at hi₁
  refine ⟨Nat.add_le_add_right hm 1, αT, βT, C, hαT, hβT, hABT, hACT, hBCT, hvertsT, hCT,
    ?_, ?_, ?_⟩
  · intro c
    let c' : Fin m → Bool := fun i => c i.succ
    have hTsub : simpleTransversal αS βS c' ⊆ S.verts := by
      rw [hverts]
      exact (simpleTransversal_subset αS βS c').trans Finset.subset_union_left
    have hαnotT : α ∉ simpleTransversal αS βS c' := fun h => hα (hTsub h)
    have hα'notT : α' ∉ simpleTransversal αS βS c' := fun h => hα' (hTsub h)
    have htr' : simpleTransversal αT βT c =
        insert (if c 0 then α' else α) (simpleTransversal αS βS c') := htr_eq c
    rw [htr', enrichOne_sub_subWeight hα hα' hne]
    cases hc0 : c 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, true_or, hne.symm, false_or,
        hα'notT, Finset.erase_insert hαnotT]
      rw [htrans c', hcnt_eq c]
      simp [hc0, c']
    · simp only [↓reduceIte, Finset.mem_insert, hne, false_or, hαnotT, true_or,
        Finset.erase_insert hα'notT]
      rw [htrans c', hcnt_eq c]
      simp only [hc0, ↓reduceIte, pow_add, pow_one, c']
      ext j; simp
  · intro X hX hXc hnot
    rw [enrichOne_sub_subWeight hα hα' hne]
    by_cases h1 : α ∈ X <;> by_cases h2 : α' ∈ X <;> simp only [h1, h2, ↓reduceIte]
    · have hsubS : X.erase α ⊆ S.verts := by
        intro x hx
        have hxne : x ≠ α := (Finset.mem_erase.mp hx).1
        have hxX : x ∈ X := (Finset.mem_erase.mp hx).2
        have hxne' : x ≠ α' := fun h => h2 (h ▸ hxX)
        have hxV := hX hxX
        simp only [sub_verts, enrichOne_verts, Finset.mem_union, Finset.mem_insert] at hxV
        rcases hxV with (rfl | hxS) | (rfl | hxS)
        · exact absurd rfl hxne
        · exact hxS
        · exact absurd rfl hxne'
        · exact hxS
      have hcard' : (X.erase α).card = m := by rw [Finset.card_erase_of_mem h1, hXc]; omega
      apply hother (X.erase α) hsubS hcard'
      intro c' heq
      apply hnot (Fin.cons false c')
      rw [htr_eq]
      simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ]
      rw [← heq, Finset.insert_erase h1]
    · have hsubS : X.erase α' ⊆ S.verts := by
        intro x hx
        have hxne' : x ≠ α' := (Finset.mem_erase.mp hx).1
        have hxX : x ∈ X := (Finset.mem_erase.mp hx).2
        have hxne : x ≠ α := fun h => h1 (h ▸ hxX)
        have hxV := hX hxX
        simp only [sub_verts, enrichOne_verts, Finset.mem_union, Finset.mem_insert] at hxV
        rcases hxV with (rfl | hxS) | (rfl | hxS)
        · exact absurd rfl hxne
        · exact hxS
        · exact absurd rfl hxne'
        · exact hxS
      have hcard' : (X.erase α').card = m := by rw [Finset.card_erase_of_mem h2, hXc]; omega
      have hz : S.subWeight (X.erase α') = 0 := by
        apply hother (X.erase α') hsubS hcard'
        intro c' heq
        apply hnot (Fin.cons true c')
        rw [htr_eq]
        simp only [Fin.cons_zero, ↓reduceIte, Fin.cons_succ]
        rw [← heq, Finset.insert_erase h2]
      simp [hz]
  · intro X _ hXc
    rw [enrichOne_sub_subWeight hα hα' hne]
    by_cases h1 : α ∈ X <;> by_cases h2 : α' ∈ X <;> simp only [h1, h2, ↓reduceIte]
    · have hpos : 0 < X.card := Finset.card_pos.mpr ⟨α, h1⟩
      by_cases hsubS : X.erase α ⊆ S.verts
      · apply hlt (X.erase α) hsubS
        rw [Finset.card_erase_of_mem h1]; omega
      · exact subWeight_eq_zero_of_not_subset S hsubS
    · have hpos : 0 < X.card := Finset.card_pos.mpr ⟨α', h2⟩
      by_cases hsubS : X.erase α' ⊆ S.verts
      · rw [hlt (X.erase α') hsubS (by rw [Finset.card_erase_of_mem h2]; omega), neg_zero]
      · rw [subWeight_eq_zero_of_not_subset S hsubS, neg_zero]

/-- Helper for Point 2 of Lemma 9.5: for a single summand `F` equivalent to `G.cutOne α` and
fresh `x, y ∉ F.verts` (`x ≠ y`), `F.enrichOne x - F.enrichOne y ∈ ℤ-Sums(Eq({G}))`. -/
private lemma enrichOne_sub_inZSums_of_isEquivalent [DecidableEq D] [Infinite D]
    {G : Hypergraph D (k + 1) d} {α : D} {F : Hypergraph D k d}
    (hF : F.IsEquivalent (G.cutOne α)) {x y : D}
    (hx : x ∉ F.verts) (hy : y ∉ F.verts) (hxy : x ≠ y) :
    InZSums (eqClass {G}) (F.enrichOne x - F.enrichOne y) := by
  obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset (insert α G.verts)
  have hβα : β ≠ α := fun h => hβ (h ▸ Finset.mem_insert_self α G.verts)
  have hβG : β ∉ G.verts := fun h => hβ (Finset.mem_insert_of_mem h)
  rcases hF with ⟨φ₀, hφ₀⟩
  let A₀ : Finset D := F.nonIsolated
  let B₀ : Finset D := (G.cutOne α).nonIsolated
  have hxA : x ∉ A₀ := fun h => hx (nonIsolated_subset_verts F h)
  have hyA : y ∉ A₀ := fun h => hy (nonIsolated_subset_verts F h)
  have hαB : α ∉ B₀ := fun h =>
    (Finset.mem_erase.mp (nonIsolated_subset_verts (G.cutOne α) h)).1 rfl
  have hβB : β ∉ B₀ := fun h =>
    hβG (Finset.mem_erase.mp (nonIsolated_subset_verts (G.cutOne α) h)).2
  let φ : ↥(insert x (insert y A₀)) ≃ ↥(insert α (insert β B₀)) :=
    { toFun := fun u =>
        if h1 : u.1 = x then ⟨α, Finset.mem_insert_self _ _⟩
        else if h2 : u.1 = y then ⟨β, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        else
          have h3 : u.1 ∈ A₀ := by
            rcases Finset.mem_insert.mp u.2 with h1' | hu
            · exact absurd h1' h1
            · rcases Finset.mem_insert.mp hu with h2' | h3
              · exact absurd h2' h2
              · exact h3
          ⟨(φ₀ ⟨u.1, h3⟩).1,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (φ₀ ⟨u.1, h3⟩).2)⟩
      invFun := fun v =>
        if h1 : v.1 = α then ⟨x, Finset.mem_insert_self _ _⟩
        else if h2 : v.1 = β then ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        else
          have h3 : v.1 ∈ B₀ := by
            rcases Finset.mem_insert.mp v.2 with h1' | hv
            · exact absurd h1' h1
            · rcases Finset.mem_insert.mp hv with h2' | h3
              · exact absurd h2' h2
              · exact h3
          ⟨(φ₀.symm ⟨v.1, h3⟩).1,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (φ₀.symm ⟨v.1, h3⟩).2)⟩
      left_inv := fun u => by
        by_cases h1 : u.1 = x
        · ext; simp only [dite_eq_left h1, ↓reduceDIte]; exact h1.symm
        · by_cases h2 : u.1 = y
          · ext
            simp only [dite_eq_right h1, dite_eq_left h2, dite_eq_right hβα, ↓reduceDIte]
            exact h2.symm
          · have h3 : u.1 ∈ A₀ := by
              rcases Finset.mem_insert.mp u.2 with h1' | hu
              · exact absurd h1' h1
              · rcases Finset.mem_insert.mp hu with h2' | h3
                · exact absurd h2' h2
                · exact h3
            have hneα : (φ₀ ⟨u.1, h3⟩).1 ≠ α := fun h => hαB (h ▸ (φ₀ ⟨u.1, h3⟩).2)
            have hneβ : (φ₀ ⟨u.1, h3⟩).1 ≠ β := fun h => hβB (h ▸ (φ₀ ⟨u.1, h3⟩).2)
            ext
            simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right hneα, dite_eq_right hneβ]
            exact congrArg Subtype.val (φ₀.symm_apply_apply ⟨u.1, h3⟩)
      right_inv := fun v => by
        by_cases h1 : v.1 = α
        · ext; simp only [dite_eq_left h1, ↓reduceDIte]; exact h1.symm
        · by_cases h2 : v.1 = β
          · ext
            simp only [dite_eq_right h1, dite_eq_left h2, dite_eq_right hxy.symm, ↓reduceDIte]
            exact h2.symm
          · have h3 : v.1 ∈ B₀ := by
              rcases Finset.mem_insert.mp v.2 with h1' | hv
              · exact absurd h1' h1
              · rcases Finset.mem_insert.mp hv with h2' | h3
                · exact absurd h2' h2
                · exact h3
            have hnex : (φ₀.symm ⟨v.1, h3⟩).1 ≠ x := fun h => hxA (h ▸ (φ₀.symm ⟨v.1, h3⟩).2)
            have hney : (φ₀.symm ⟨v.1, h3⟩).1 ≠ y := fun h => hyA (h ▸ (φ₀.symm ⟨v.1, h3⟩).2)
            ext
            simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right hnex, dite_eq_right hney]
            exact congrArg Subtype.val (φ₀.apply_symm_apply ⟨v.1, h3⟩) }
  obtain ⟨σ, hσ⟩ := exists_perm_extending_finset_equiv φ
  have hσx : σ x = α := by
    have := hσ x (Finset.mem_insert_self _ _)
    simpa [φ] using this
  have hσy : σ y = β := by
    have := hσ y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    simpa [φ, hxy.symm] using this
  have hσA : ∀ u (hu : u ∈ A₀), σ u = (φ₀ ⟨u, hu⟩).1 := by
    intro u hu
    have hux : u ≠ x := fun h => hxA (h ▸ hu)
    have huy : u ≠ y := fun h => hyA (h ▸ hu)
    have := hσ u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
    simpa [φ, hux, huy] using this
  have hσ_weight : ∀ e : Finset D, F.weight e = (G.cutOne α).weight (e.map σ.toEmbedding) := by
    intro e
    by_cases hsub : e ⊆ A₀
    · let embA : ↥e ↪ ↥F.stripIsolated.verts :=
        ⟨fun u => ⟨u.1, hsub u.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      let s : Finset ↥F.stripIsolated.verts := e.attach.map embA
      have hL : s.map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
        ext u
        simp only [s, embA, Finset.mem_map, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨⟨u', hu'⟩, rfl⟩, rfl⟩; exact hu'
        · intro hu; exact ⟨⟨u, hsub hu⟩, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
      have hR : s.map ⟨fun v => (φ₀ v).1, fun _ _ h => φ₀.injective (Subtype.ext h)⟩ =
          e.map σ.toEmbedding := by
        ext z
        rw [Finset.mem_map, Finset.mem_map]
        constructor
        · rintro ⟨v, hv, rfl⟩
          rcases Finset.mem_map.mp hv with ⟨⟨u, hu⟩, _, rfl⟩
          exact ⟨u, hu, hσA u (hsub hu)⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨⟨u, hsub hu⟩, Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩,
            (hσA u (hsub hu)).symm⟩
      have hspec := hφ₀ s
      change F.weight (s.map ⟨Subtype.val, Subtype.val_injective⟩) =
        (G.cutOne α).weight (s.map ⟨fun v => (φ₀ v).1,
          fun _ _ h => φ₀.injective (Subtype.ext h)⟩) at hspec
      rwa [hL, hR] at hspec
    · have hF0 : F.weight e = 0 := by
        by_contra hne; exact hsub (subset_nonIsolated_of_weight_ne_zero hne)
      have hG0 : (G.cutOne α).weight (e.map σ.toEmbedding) = 0 := by
        by_contra hne
        have hsubB : e.map σ.toEmbedding ⊆ B₀ := subset_nonIsolated_of_weight_ne_zero hne
        apply hsub
        intro u hu
        have hσuB : σ u ∈ B₀ := hsubB (Finset.mem_map_of_mem σ.toEmbedding hu)
        let v := φ₀.symm ⟨σ u, hσuB⟩
        have hσv : σ v.1 = σ u := by
          rw [hσA v.1 v.2]
          exact congrArg Subtype.val (φ₀.apply_symm_apply ⟨σ u, hσuB⟩)
        have hvu : v.1 = u := σ.injective hσv
        exact hvu ▸ v.2
      rw [hF0, hG0]
  have hweq : (G.permAct σ - (G.swap α β).permAct σ).weight =
      (F.enrichOne x - F.enrichOne y).weight := by
    ext e i
    simp only [sub_weight, permAct_weight, swap_weight, enrichOne_weight, Pi.sub_apply]
    let e' : Finset D := e.map σ.toEmbedding
    have hαe' : α ∈ e' ↔ x ∈ e := by
      simp only [e', Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨u, hu, hσu⟩; exact (σ.injective (hσu.trans hσx.symm)) ▸ hu
      · intro hx'; exact ⟨x, hx', hσx⟩
    have hβe' : β ∈ e' ↔ y ∈ e := by
      simp only [e', Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨u, hu, hσu⟩; exact (σ.injective (hσu.trans hσy.symm)) ▸ hu
      · intro hy'; exact ⟨y, hy', hσy⟩
    by_cases hxe : x ∈ e <;> by_cases hye : y ∈ e
    · have h1 : G.weight e' = 0 :=
        G.weight_eq_zero_of_not_subset fun h => hβG (h (hβe'.mpr hye))
      have h2 : G.weight (e'.map (Equiv.swap α β).toEmbedding) = 0 := by
        apply G.weight_eq_zero_of_not_subset
        intro h
        apply hβG (h ?_)
        exact Finset.mem_map.mpr ⟨α, hαe'.mpr hxe, Equiv.swap_apply_left α β⟩
      have h3 : F.weight (e.erase x) = 0 :=
        F.weight_eq_zero_of_not_subset fun h => hy (h (Finset.mem_erase.mpr ⟨hxy.symm, hye⟩))
      have h4 : F.weight (e.erase y) = 0 :=
        F.weight_eq_zero_of_not_subset fun h => hx (h (Finset.mem_erase.mpr ⟨hxy, hxe⟩))
      simp [e', hxe, hye, h1, h2, h3, h4]
    · have h2 : G.weight (e'.map (Equiv.swap α β).toEmbedding) = 0 := by
        apply G.weight_eq_zero_of_not_subset
        intro h
        apply hβG (h ?_)
        exact Finset.mem_map.mpr ⟨α, hαe'.mpr hxe, Equiv.swap_apply_left α β⟩
      have hαnot : α ∉ (e.erase x).map σ.toEmbedding := by
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_erase, not_exists, not_and]
        intro u hux hσu
        exact hux.1 (σ.injective (hσu.trans hσx.symm))
      have hins : insert α ((e.erase x).map σ.toEmbedding) = e' := by
        ext z
        simp only [e', Finset.mem_insert, Finset.mem_map, Equiv.toEmbedding_apply,
          Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨u, ⟨_, hu⟩, rfl⟩)
          · exact ⟨x, hxe, hσx⟩
          · exact ⟨u, hu, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          by_cases hux : u = x
          · exact Or.inl (by rw [hux, hσx])
          · exact Or.inr ⟨u, ⟨hux, hu⟩, rfl⟩
      have hF : F.weight (e.erase x) = G.weight e' := by
        rw [hσ_weight (e.erase x), cutOne_weight, ite_eq_left hαnot, hins]
      simp [e', hxe, hye, h2, hF]
    · have h1 : G.weight e' = 0 :=
        G.weight_eq_zero_of_not_subset fun h => hβG (h (hβe'.mpr hye))
      have hαnot : α ∉ (e.erase y).map σ.toEmbedding := by
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_erase, not_exists, not_and]
        intro u hu hσu
        exact hxe ((σ.injective (hσu.trans hσx.symm)) ▸ hu.2)
      have hswap_eq : e'.map (Equiv.swap α β).toEmbedding =
          insert α ((e.erase y).map σ.toEmbedding) := by
        ext z
        simp only [e', Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          by_cases huy : u = y
          · left; rw [huy, hσy, Equiv.swap_apply_right]
          · right
            have hneα : σ u ≠ α := fun h => hxe ((σ.injective (h.trans hσx.symm)) ▸ hu)
            have hneβ : σ u ≠ β := fun h => huy (σ.injective (h.trans hσy.symm))
            exact ⟨u, ⟨huy, hu⟩, (Equiv.swap_apply_of_ne_of_ne hneα hneβ).symm⟩
        · rintro (hz | ⟨u, ⟨huy, hu⟩, rfl⟩)
          · rw [hz]
            exact ⟨β, ⟨y, hye, hσy⟩, Equiv.swap_apply_right α β⟩
          · have hneα : σ u ≠ α := fun h => hxe ((σ.injective (h.trans hσx.symm)) ▸ hu)
            have hneβ : σ u ≠ β := fun h => huy (σ.injective (h.trans hσy.symm))
            exact ⟨σ u, ⟨u, hu, rfl⟩, Equiv.swap_apply_of_ne_of_ne hneα hneβ⟩
      have hF : F.weight (e.erase y) = G.weight (e'.map (Equiv.swap α β).toEmbedding) := by
        rw [hσ_weight (e.erase y), cutOne_weight, ite_eq_left hαnot, hswap_eq]
      simp [e', hxe, hye, h1, hF]
    · have hswap_eq : e'.map (Equiv.swap α β).toEmbedding = e' := by
        ext z
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hneα : w ≠ α := fun h => hxe (hαe'.mp (h ▸ hw))
          have hneβ : w ≠ β := fun h => hye (hβe'.mp (h ▸ hw))
          rwa [Equiv.swap_apply_of_ne_of_ne hneα hneβ]
        · intro hz
          have hneα : z ≠ α := fun h => hxe (hαe'.mp (h ▸ hz))
          have hneβ : z ≠ β := fun h => hye (hβe'.mp (h ▸ hz))
          exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hneα hneβ⟩
      simp [e', hxe, hye, hswap_eq]
  refine inZSums_of_weight_eq ?_ hweq
  refine sub_inZSums ?_ ?_
  · exact mem_inZSums (permAct_mem_eqClass (subset_eqClass {G} rfl) σ)
  · exact mem_inZSums (permAct_mem_eqClass (swap_mem_eqClass (subset_eqClass {G} rfl) α β) σ)

/-- Point 2 of **Lemma 9.5 (`lem:simple graph raising`)**: if `S ∈ ℤ-Sums(Eq({G.cutOne α}))`
and `u, v ∉ S.verts` with `u ≠ v`, then `S.enrichOne u - S.enrichOne v ∈ ℤ-Sums(Eq({G}))`. -/
theorem lem_simple_graph_raising_inZSums [DecidableEq D] [Infinite D]
    {G : Hypergraph D (k + 1) d} {α : D} {S : Hypergraph D k d}
    (hS : InZSums (eqClass {G.cutOne α}) S) {u v : D}
    (hu : u ∉ S.verts) (hv : v ∉ S.verts) (huv : u ≠ v) :
    InZSums (eqClass {G}) (S.enrichOne u - S.enrichOne v) := by
  rcases hS with ⟨l, hl, hsum⟩
  let B : Finset D :=
    insert u (insert v (S.verts ∪ l.foldr (fun p acc => p.2.verts ∪ acc) ∅))
  have hl_sub : ∀ p ∈ l, p.2.verts ⊆ B := by
    intro p hp z hz
    have hfold : ∀ m : List (ℤ × Hypergraph D k d), p ∈ m →
        z ∈ m.foldr (fun q acc => q.2.verts ∪ acc) ∅ := by
      intro m hm
      induction m with
      | nil => cases hm
      | cons a as ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact Or.inl hz
        · exact Or.inr (ih hmem)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (hfold l hp)))
  obtain ⟨x, hxB⟩ := Infinite.exists_notMem_finset B
  obtain ⟨y, hyB⟩ := Infinite.exists_notMem_finset (insert x B)
  have hxy : x ≠ y := fun h => hyB (h ▸ Finset.mem_insert_self x B)
  have hyB' : y ∉ B := fun h => hyB (Finset.mem_insert_of_mem h)
  have hxS : x ∉ S.verts := fun h =>
    hxB (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
  have hyS : y ∉ S.verts := fun h =>
    hyB' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
  have hxu : x ≠ u := fun h => hxB (h ▸ Finset.mem_insert_self _ _)
  have hxv : x ≠ v := fun h => hxB (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hyu : y ≠ u := fun h => hyB' (h ▸ Finset.mem_insert_self _ _)
  have hyv : y ≠ v := fun h => hyB' (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hxy_in : InZSums (eqClass {G}) (S.enrichOne x - S.enrichOne y) := by
    have hlist_in : InZSums (eqClass {G})
        (l.map (fun p : ℤ × Hypergraph D k d =>
          p.1 • (p.2.enrichOne x - p.2.enrichOne y))).sum := by
      have hterm : ∀ p ∈ l, InZSums (eqClass {G}) (p.1 • (p.2.enrichOne x - p.2.enrichOne y)) := by
        intro p hp
        apply smul_inZSums p.1
        rcases hl p hp with ⟨K, hK, hEq⟩
        rw [Set.mem_singleton_iff] at hK; subst hK
        exact enrichOne_sub_inZSums_of_isEquivalent hEq
          (fun h => hxB (hl_sub p hp h)) (fun h => hyB' (hl_sub p hp h)) hxy
      clear hsum hl hl_sub hxB hyB hyB' B
      revert hterm
      induction l with
      | nil => intro _; simpa using zero_inZSums _
      | cons a as ih =>
        intro hterm
        simp only [List.map_cons, List.sum_cons]
        exact add_inZSums (hterm a (by simp)) (ih (fun q hq => hterm q (by simp [hq])))
    have hweq : (l.map (fun p : ℤ × Hypergraph D k d =>
        p.1 • (p.2.enrichOne x - p.2.enrichOne y))).sum.weight =
        (S.enrichOne x - S.enrichOne y).weight := by
      have hlin : ∀ m : List (ℤ × Hypergraph D k d),
          (m.map (fun p : ℤ × Hypergraph D k d =>
            p.1 • (p.2.enrichOne x - p.2.enrichOne y))).sum.weight =
          ((m.map (fun p : ℤ × Hypergraph D k d => p.1 • p.2)).sum.enrichOne x -
           (m.map (fun p : ℤ × Hypergraph D k d => p.1 • p.2)).sum.enrichOne y).weight := by
        intro m
        induction m with
        | nil => ext e i; simp
        | cons a as ih =>
          ext e i
          have hih := congrFun (congrFun ih e) i
          simp only [List.map_cons, List.sum_cons, add_weight, sub_weight, smul_weight,
            enrichOne_weight, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hih ⊢
          by_cases hxe : x ∈ e <;> by_cases hye : y ∈ e <;>
            simp only [hxe, hye, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
              smul_eq_mul] at hih ⊢ <;> linarith
      rw [hlin l]
      ext e i
      simp only [sub_weight, enrichOne_weight, Pi.sub_apply]
      split_ifs <;>
        simp [congrFun (congrFun hsum (e.erase x)) i, congrFun (congrFun hsum (e.erase y)) i]
    exact inZSums_of_weight_eq hlist_in hweq
  let τ : Equiv.Perm D := Equiv.swap u x * Equiv.swap v y
  have hτu : τ u = x := by
    simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne huv hyu.symm, Equiv.swap_apply_left]
  have hτv : τ v = y := by
    simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hyu hxy.symm]
  have hτS : ∀ z ∈ S.verts, τ z = z := by
    intro z hz
    have hzu : z ≠ u := fun h => hu (h ▸ hz)
    have hzv : z ≠ v := fun h => hv (h ▸ hz)
    have hzx : z ≠ x := fun h => hxS (h ▸ hz)
    have hzy : z ≠ y := fun h => hyS (h ▸ hz)
    simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hzv hzy, Equiv.swap_apply_of_ne_of_ne hzu hzx]
  have hweq_τ : ((S.enrichOne x - S.enrichOne y).permAct τ).weight =
      (S.enrichOne u - S.enrichOne v).weight := by
    ext e i
    simp only [permAct_weight, sub_weight, enrichOne_weight, Pi.sub_apply]
    have hxe : x ∈ e.map τ.toEmbedding ↔ u ∈ e := by
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w, hw, hτw⟩; exact (τ.injective (hτw.trans hτu.symm)) ▸ hw
      · intro hu'; exact ⟨u, hu', hτu⟩
    have hye : y ∈ e.map τ.toEmbedding ↔ v ∈ e := by
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w, hw, hτw⟩; exact (τ.injective (hτw.trans hτv.symm)) ▸ hw
      · intro hv'; exact ⟨v, hv', hτv⟩
    have hSmap : ∀ s : Finset D, S.weight (s.map τ.toEmbedding) = S.weight s := by
      intro s
      by_cases hs : s ⊆ S.verts
      · have hfix : s.map τ.toEmbedding = s := by
          ext z
          simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨w, hw, rfl⟩; rwa [hτS w (hs hw)]
          · intro hz; exact ⟨z, hz, hτS z (hs hz)⟩
        rw [hfix]
      · have h1 : S.weight s = 0 := S.weight_eq_zero_of_not_subset hs
        have h2 : S.weight (s.map τ.toEmbedding) = 0 := by
          apply S.weight_eq_zero_of_not_subset
          intro hsub
          apply hs
          intro w hw
          have hτwS : τ w ∈ S.verts := hsub (Finset.mem_map_of_mem τ.toEmbedding hw)
          have hfix := hτS (τ w) hτwS
          have : τ w = w := τ.injective hfix
          exact this ▸ hτwS
        rw [h1, h2]
    have her_x : (e.map τ.toEmbedding).erase x = (e.erase u).map τ.toEmbedding := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hzx, ⟨w, hw, rfl⟩⟩
        exact ⟨w, ⟨fun h => hzx (h ▸ hτu), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hwu, hw⟩, rfl⟩
        exact ⟨fun h => hwu (τ.injective (h.trans hτu.symm)), ⟨w, hw, rfl⟩⟩
    have her_y : (e.map τ.toEmbedding).erase y = (e.erase v).map τ.toEmbedding := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hzy, ⟨w, hw, rfl⟩⟩
        exact ⟨w, ⟨fun h => hzy (h ▸ hτv), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hwv, hw⟩, rfl⟩
        exact ⟨fun h => hwv (τ.injective (h.trans hτv.symm)), ⟨w, hw, rfl⟩⟩
    rw [her_x, her_y, hSmap (e.erase u), hSmap (e.erase v)]
    simp only [hxe, hye]
  exact inZSums_of_weight_eq (permAct_inZSums hxy_in τ) hweq_τ

/-- Combined statement of **Lemma 9.5 (`lem:simple graph raising`)**. -/
theorem lem_simple_graph_raising [DecidableEq D] [Infinite D]
    {G : Hypergraph D (k + 1) d} {α : D} {m : ℕ} {a : Fin d → ℤ} {S : Hypergraph D k d}
    (hS_simp : IsSimple m a S) (hS_in : InZSums (eqClass {G.cutOne α}) S)
    {u v : D} (hu : u ∉ S.verts) (hv : v ∉ S.verts) (huv : u ≠ v) :
    IsSimple (m + 1) a (S.enrichOne u - S.enrichOne v) ∧
      InZSums (eqClass {G}) (S.enrichOne u - S.enrichOne v) :=
  ⟨lem_simple_graph_raising_isSimple hS_simp hu hv huv,
   lem_simple_graph_raising_inZSums hS_in hu hv huv⟩

end Hypergraph

end

end Papers.arxiv_2109_03025
