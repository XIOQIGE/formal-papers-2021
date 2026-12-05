module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05230.Defs

/-!
# Order Bound on the List Packing Number and the `C₄` Separation

This module formalizes Section 2 (`sec:order`) and the Section 1 `C₄` separation example from
`listpack.tex`:
- Lemma `lem:Kn`: list-packings of `K_n` under a colour-multiplicity bound;
- Complete graph list packing number `χ_ℓ⋆(K_n) = n`;
- Claims `clm:K_n^-Part1` and `clm:K_n^-Part3`: surplus bound and `i`-list selection for `K_n^-`;
- Theorem `thm:n`: `χ_ℓ⋆(G) ≤ n` for every `n`-vertex graph `G`, with equality iff `G = K_n`;
- The `C₄` separation example (`χ_ℓ(C₄) = 2 < 3 = χ_ℓ⋆(C₄)`).
-/

public section

namespace Papers.arxiv_2110_05230

open SimpleGraph Finset

section CompleteGraphLemma

variable {V : Type*}

private lemma hasProperListPacking_elim {G : SimpleGraph V} {L : V → Finset ℕ} {k : ℕ}
    (h : HasProperListPacking G L k) :
    ∃ c : Fin k → V → ℕ, (∀ i, G.IsListColoring L (c i)) ∧
      ∀ v, Function.Injective (fun i ↦ c i v) :=
  let ⟨c, hc⟩ := hasProperListPacking_iff.mp h; ⟨c, isProperListPacking_iff.mp hc⟩

private lemma hasProperListPacking_mk {G : SimpleGraph V} {L : V → Finset ℕ} {k : ℕ}
    (c : Fin k → V → ℕ) (h1 : ∀ i, G.IsListColoring L (c i))
    (h2 : ∀ v, Function.Injective (fun i ↦ c i v)) : HasProperListPacking G L k :=
  hasProperListPacking_iff.mpr ⟨c, isProperListPacking_iff.mpr ⟨h1, h2⟩⟩

private lemma sum_card_filter_eq {α β : Type*} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter (r a)).card = ∑ b ∈ t, (s.filter fun a ↦ r a b).card := by
  simp only [Finset.card_filter]; exact Finset.sum_comm

private lemma hall_of_regular {α β : Type*} [Fintype α] [DecidableEq β] {k : ℕ} (hk : 1 ≤ k)
    (F : α → Finset β) (hcard : ∀ a, (F a).card = k)
    (hmult : ∀ b, (Finset.univ.filter fun a ↦ b ∈ F a).card ≤ k) :
    ∃ f : α → β, Function.Injective f ∧ ∀ a, f a ∈ F a := by
  classical
  refine (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp fun S ↦ ?_
  have hsum : k * S.card ≤ k * (S.biUnion F).card := by
    calc k * S.card = ∑ a ∈ S, (F a).card := by simp [hcard, Finset.sum_const, Nat.mul_comm]
      _ = ∑ a ∈ S, ((S.biUnion F).filter fun b ↦ b ∈ F a).card :=
            Finset.sum_congr rfl fun a ha ↦ congrArg Finset.card (by
              ext b; simp only [Finset.mem_filter, Finset.mem_biUnion]
              exact ⟨fun hb ↦ ⟨⟨a, ha, hb⟩, hb⟩, And.right⟩)
      _ = ∑ b ∈ S.biUnion F, (S.filter fun a ↦ b ∈ F a).card :=
            sum_card_filter_eq S (S.biUnion F) fun a b ↦ b ∈ F a
      _ ≤ ∑ _b ∈ S.biUnion F, k := Finset.sum_le_sum fun b _ ↦
            (Finset.card_le_card fun a ha ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩).trans
              (hmult b)
      _ = k * (S.biUnion F).card := by simp [Finset.sum_const, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left hsum (by omega)

/-- Given a `k`-list-assignment `L` on `V` (`k ≥ 1`) where every colour appears in at most `k`
lists, there exists an injective `L`-colouring of `V` that uses every rich colour (colour
appearing in exactly `k` lists). -/
private lemma exists_injective_mem_covering_rich [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (L : V → Finset ℕ) (hcard : ∀ v, (L v).card = k)
    (hmult : ∀ c, (Finset.univ.filter fun v ↦ c ∈ L v).card ≤ k) :
    ∃ c : V → ℕ, Function.Injective c ∧ (∀ v, c v ∈ L v) ∧
      ∀ r, (Finset.univ.filter fun v ↦ r ∈ L v).card = k → ∃ v, c v = r := by
  classical
  obtain ⟨c₀, hc₀_inj, hc₀_mem⟩ := hall_of_regular hk L hcard hmult
  let R : Finset ℕ := (Finset.univ.biUnion L).filter fun r ↦
    (Finset.univ.filter fun v ↦ r ∈ L v).card = k
  have hR_mem : ∀ r, r ∈ R ↔ (Finset.univ.filter fun v ↦ r ∈ L v).card = k := fun r ↦ by
    simp only [R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro hr
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun v ↦ r ∈ L v).card)
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  let Vof : R → Finset V := fun r ↦ Finset.univ.filter fun v ↦ r.1 ∈ L v
  obtain ⟨f, hf_inj, hf_mem⟩ := hall_of_regular hk Vof (fun r ↦ (hR_mem r.1).mp r.2) fun v ↦ by
    have hsub : (Finset.univ.filter fun r : R ↦ v ∈ Vof r).image Subtype.val ⊆ L v := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2
    calc (Finset.univ.filter fun r : R ↦ v ∈ Vof r).card
        = ((Finset.univ.filter fun r : R ↦ v ∈ Vof r).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (L v).card := Finset.card_le_card hsub
      _ = k := hcard v
  have hstep : ∀ m : ℕ, ∀ c : V → ℕ, Function.Injective c → (∀ v, c v ∈ L v) →
      (Finset.univ.filter fun r : R ↦ c (f r) ≠ r.1).card ≤ m →
      ∃ c' : V → ℕ, Function.Injective c' ∧ (∀ v, c' v ∈ L v) ∧
        ∀ r : R, ∃ v, c' v = r.1 := by
    intro m
    induction m with
    | zero =>
      intro c hc_inj hc_mem hm
      refine ⟨c, hc_inj, hc_mem, fun r ↦ ⟨f r, by_contra fun hne ↦ ?_⟩⟩
      have : 0 < (Finset.univ.filter fun r : R ↦ c (f r) ≠ r.1).card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩⟩
      omega
    | succ m ih =>
      intro c hc_inj hc_mem hm
      by_cases hall : ∀ r : R, ∃ v, c v = r.1
      · exact ⟨c, hc_inj, hc_mem, hall⟩
      · push Not at hall
        obtain ⟨r₀, hr₀⟩ := hall
        let c₁ : V → ℕ := Function.update c (f r₀) r₀.1
        have hc₁_inj : Function.Injective c₁ := fun u v huv ↦ by
          by_cases hu : u = f r₀ <;> by_cases hv : v = f r₀
          · exact hu.trans hv.symm
          · simp only [c₁, Function.update_apply, hu, hv, ↓reduceIte] at huv
            exact absurd huv.symm (hr₀ v)
          · simp only [c₁, Function.update_apply, hu, hv, ↓reduceIte] at huv
            exact absurd huv (hr₀ u)
          · simp only [c₁, Function.update_apply, hu, hv, ↓reduceIte] at huv
            exact hc_inj huv
        have hc₁_mem : ∀ v, c₁ v ∈ L v := fun v ↦ by
          by_cases hv : v = f r₀
          · subst hv; simpa [c₁] using (Finset.mem_filter.mp (hf_mem r₀)).2
          · simp [c₁, hv, hc_mem v]
        have hsub : (Finset.univ.filter fun r : R ↦ c₁ (f r) ≠ r.1) ⊆
            (Finset.univ.filter fun r : R ↦ c (f r) ≠ r.1).erase r₀ := fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hne : r ≠ r₀ := fun heq ↦ hr (by subst heq; simp [c₁])
          have hfne : f r ≠ f r₀ := fun h ↦ hne (hf_inj h)
          exact Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by simpa [c₁, hfne] using hr⟩⟩
        have hr₀_in : r₀ ∈ Finset.univ.filter fun r : R ↦ c (f r) ≠ r.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀ (f r₀)⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hr₀_in] at h1
        exact ih c₁ hc₁_inj hc₁_mem (by omega)
  obtain ⟨c, hc_inj, hc_mem, hc_cov⟩ :=
    hstep (Fintype.card R) c₀ hc₀_inj hc₀_mem (Finset.card_le_univ _)
  exact ⟨c, hc_inj, hc_mem, fun r hr ↦ hc_cov ⟨r, (hR_mem r).mpr hr⟩⟩

private lemma lem_Kn_aux [Fintype V] : ∀ (k : ℕ) (L : V → Finset ℕ),
    (∀ v, (L v).card = k) →
    (∀ c, (Finset.univ.filter fun v ↦ c ∈ L v).card ≤ k) →
    HasProperListPacking (⊤ : SimpleGraph V) L k
  | 0, L, _, _ => hasProperListPacking_mk Fin.elim0 (fun i ↦ i.elim0) (fun _ i ↦ i.elim0)
  | k + 1, L, hcard, hmult => by
    classical
    obtain ⟨c₀, hc₀_inj, hc₀_mem, hc₀_rich⟩ :=
      exists_injective_mem_covering_rich (by omega) L hcard hmult
    let L' : V → Finset ℕ := fun v ↦ (L v).erase (c₀ v)
    have hcard' : ∀ v, (L' v).card = k := fun v ↦ by
      rw [Finset.card_erase_of_mem (hc₀_mem v), hcard v]; omega
    have hmult' : ∀ c, (Finset.univ.filter fun v ↦ c ∈ L' v).card ≤ k := fun c ↦ by
      have hsub : (Finset.univ.filter fun v ↦ c ∈ L' v) ⊆ Finset.univ.filter fun v ↦ c ∈ L v :=
        fun v hv ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).2⟩
      by_cases hrich : (Finset.univ.filter fun v ↦ c ∈ L v).card = k + 1
      · obtain ⟨v₀, hv₀⟩ := hc₀_rich c hrich
        have hsub' : (Finset.univ.filter fun v ↦ c ∈ L' v) ⊆
            (Finset.univ.filter fun v ↦ c ∈ L v).erase v₀ := fun v hv ↦
          Finset.mem_erase.mpr ⟨fun heq ↦
            (Finset.mem_erase.mp (Finset.mem_filter.mp hv).2).1 (heq ▸ hv₀.symm), hsub hv⟩
        have hv₀_in : v₀ ∈ Finset.univ.filter fun v ↦ c ∈ L v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀ ▸ hc₀_mem v₀⟩
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_erase_of_mem hv₀_in, hrich] at hle; omega
      · have := Finset.card_le_card hsub; have := hmult c; omega
    obtain ⟨c', hc'_col, hc'_inj⟩ := hasProperListPacking_elim (lem_Kn_aux k L' hcard' hmult')
    refine hasProperListPacking_mk (Fin.cons c₀ c') (fun i ↦ ?_) (fun v i j hij ↦ ?_)
    · refine Fin.cases ⟨hc₀_mem, fun _ _ huv hEq ↦ huv (hc₀_inj hEq)⟩ (fun j ↦ ?_) i
      exact ⟨fun v ↦ Finset.mem_of_mem_erase ((hc'_col j).1 v), (hc'_col j).2⟩
    · refine Fin.cases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i hij
      · exact Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ absurd hij.symm
          (Finset.mem_erase.mp ((hc'_col j').1 v)).1) j hij
      · exact Fin.cases (fun hij ↦ absurd hij (Finset.mem_erase.mp ((hc'_col i').1 v)).1)
          (fun j' hij ↦ congrArg Fin.succ (hc'_inj v hij)) j hij

/-- **Lemma `lem:Kn`** (`listpack.tex:553-577`): given `1 ≤ k ≤ n`, if `L` is a `k`-list-assignment
of `K_n` such that every colour belongs to at most `k` lists, then `K_n` admits a proper
`L`-packing of size `k`. -/
theorem lem_Kn [Fintype V] {k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ Fintype.card V)
    (L : V → Finset ℕ) (hcard : ∀ v, (L v).card = k)
    (hmult : ∀ c, (Finset.univ.filter fun v ↦ c ∈ L v).card ≤ k) :
    HasProperListPacking (⊤ : SimpleGraph V) L k :=
  lem_Kn_aux k L hcard hmult

/-- The complete graph on `n ≥ 1` vertices is `n`-list-packable. -/
theorem isListPackable_top [Fintype V] (hV : 1 ≤ Fintype.card V) :
    IsListPackable (⊤ : SimpleGraph V) (Fintype.card V) := by
  classical
  rw [isListPackable_iff]
  intro L hL
  exact lem_Kn hV le_rfl L hL fun _ ↦ Finset.card_le_univ _

/-- The list packing number of a nonempty finite complete graph equals its order. -/
theorem listPackingNumber_top [Fintype V] [Nonempty V] :
    listPackingNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  have hex : ∃ k : ℕ, 0 < k ∧ IsListPackable (⊤ : SimpleGraph V) k :=
    ⟨Fintype.card V, Fintype.card_pos, isListPackable_top Fintype.card_pos⟩
  refine le_antisymm (listPackingNumber_le_of_isListPackable Fintype.card_pos
    (isListPackable_top Fintype.card_pos)) ?_
  have hpos := listPackingNumber_pos_of_exists hex
  have hpack := isListPackable_iff.mp (isListPackable_listPackingNumber_of_exists hex)
  set k := listPackingNumber (⊤ : SimpleGraph V)
  obtain ⟨c, hc_col, _⟩ :=
    hasProperListPacking_elim (hpack (fun _ ↦ Finset.range k) (fun _ ↦ Finset.card_range k))
  have hinj : Function.Injective (c ⟨0, hpos⟩) := fun _ _ huv ↦
    by_contra fun hne ↦ (hc_col ⟨0, hpos⟩).2 hne huv
  have hsub : Finset.univ.image (c ⟨0, hpos⟩) ⊆ Finset.range k := fun _ ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨v, _, rfl⟩; exact (hc_col ⟨0, hpos⟩).1 v
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = (Finset.univ.image (c ⟨0, hpos⟩)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

end CompleteGraphLemma

section BipartiteAlternatingEngine

private def degL {α β : Type*} [DecidableEq α] (F : Finset (α × β)) (a : α) : ℕ :=
  (F.filter fun e ↦ e.1 = a).card

private def degR {α β : Type*} [DecidableEq β] (F : Finset (α × β)) (b : β) : ℕ :=
  (F.filter fun e ↦ e.2 = b).card

private lemma sum_degL_eq_card_filter {α β : Type*} [DecidableEq α]
    (F : Finset (α × β)) (S : Finset α) :
    ∑ a ∈ S, degL F a = (F.filter fun e ↦ e.1 ∈ S).card := by
  simp only [degL, Finset.card_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e.1 ∈ S <;> simp [h]

private lemma sum_degR_eq_card_filter {α β : Type*} [DecidableEq β]
    (F : Finset (α × β)) (T : Finset β) :
    ∑ b ∈ T, degR F b = (F.filter fun e ↦ e.2 ∈ T).card := by
  simp only [degR, Finset.card_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e.2 ∈ T <;> simp [h]

private lemma card_filter_sdiff_union {γ : Type*} [DecidableEq γ]
    {F M P : Finset γ} (hMF : M ⊆ F) (hFP : Disjoint F P) (p : γ → Prop) [DecidablePred p] :
    (((F \ M) ∪ P).filter p).card + (M.filter p).card =
      (F.filter p).card + (P.filter p).card := by
  have h1 : ((F \ M) ∪ P).filter p = (F.filter p \ M.filter p) ∪ P.filter p := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (F.filter p \ M.filter p) (P.filter p) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      Finset.disjoint_left.mp hFP (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        (Finset.mem_filter.mp h2).1
  rw [h1, Finset.card_union_of_disjoint hdisj]
  have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter p hMF); omega

private lemma card_filter_sdiff_add_inter {γ : Type*} [DecidableEq γ]
    (F G : Finset γ) (p : γ → Prop) [DecidablePred p] :
    ((F \ G).filter p).card + ((F ∩ G).filter p).card = (F.filter p).card := by
  have h1 : (F \ G).filter p = F.filter p \ (F ∩ G).filter p := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [h1]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter p Finset.inter_subset_left)

private lemma degL_image_of_inj {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    {f : ι → α} {g : ι → β} (hf : Function.Injective f) (a : α) [Decidable (∃ j, f j = a)] :
    degL (Finset.univ.image fun j ↦ (f j, g j)) a = if ∃ j, f j = a then 1 else 0 := by
  dsimp only [degL]; split_ifs with h
  · obtain ⟨j₀, rfl⟩ := h
    refine Finset.card_eq_one.mpr ⟨(f j₀, g j₀), ?_⟩
    ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨⟨j, hje⟩, hfa⟩ ↦ by subst hje; rw [hf hfa], fun he ↦ ⟨⟨j₀, he.symm⟩, he ▸ rfl⟩⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he hfa ↦ ?_)
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact h ⟨j, hfa⟩

private lemma degR_image_of_inj {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    {f : ι → α} {g : ι → β} (hg : Function.Injective g) (b : β) [Decidable (∃ j, g j = b)] :
    degR (Finset.univ.image fun j ↦ (f j, g j)) b = if ∃ j, g j = b then 1 else 0 := by
  dsimp only [degR]; split_ifs with h
  · obtain ⟨j₀, rfl⟩ := h
    refine Finset.card_eq_one.mpr ⟨(f j₀, g j₀), ?_⟩
    ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨⟨j, hje⟩, hgb⟩ ↦ by subst hje; rw [hg hgb], fun he ↦ ⟨⟨j₀, he.symm⟩, he ▸ rfl⟩⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he hgb ↦ ?_)
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact h ⟨j, hgb⟩

private lemma snoc_injective {α : Type*} {m : ℕ} {f : Fin (m + 1) → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ j, f j ≠ x) : Function.Injective (Fin.snoc f x) := by
  intro i₁ i₂
  refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
  · intro _; rfl
  · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hx j₂)
  · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hx j₁)
  · intro h; simp only [Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hf h)

/-- Alternating reachability from a set `S₀` of left vertices, stepping forward along `P`
and backward along `M`. -/
private def AltReachL {α β : Type*} (P M : Finset (α × β)) (S₀ : Finset α) :
    ℕ → α → Prop
  | 0, a => a ∈ S₀
  | k + 1, a => ∃ a' b, AltReachL P M S₀ k a' ∧ (a', b) ∈ P ∧ (a, b) ∈ M

private def AltReachR {α β : Type*} (P M : Finset (α × β)) (S₀ : Finset α)
    (k : ℕ) (b : β) : Prop :=
  ∃ a, AltReachL P M S₀ k a ∧ (a, b) ∈ P

private def IsSimpleAltPath {α β : Type*} (P M : Finset (α × β)) (S₀ : Finset α) (v : β)
    {m : ℕ} (cs : Fin (m + 1) → α) (vs : Fin (m + 1) → β) : Prop :=
  cs 0 ∈ S₀ ∧ vs (Fin.last m) = v ∧ Function.Injective cs ∧ Function.Injective vs ∧
    (∀ j : Fin (m + 1), (cs j, vs j) ∈ P) ∧ (∀ j : Fin m, (cs j.succ, vs j.castSucc) ∈ M)

private lemma exists_simpleAltPath_of_altReachR {α β : Type*}
    {P M : Finset (α × β)} {S₀ : Finset α} :
    ∀ k v, AltReachR P M S₀ k v →
      ∃ (m : ℕ) (cs : Fin (m + 1) → α) (vs : Fin (m + 1) → β),
        IsSimpleAltPath P M S₀ v cs vs
  | 0, v, ⟨a₀, ha₀, hP⟩ =>
    ⟨0, fun _ ↦ a₀, fun _ ↦ v, ha₀, rfl, fun _ _ _ ↦ Fin.ext (by omega),
      fun _ _ _ ↦ Fin.ext (by omega), fun _ ↦ hP, fun j ↦ j.elim0⟩
  | k + 1, v, ⟨c, ⟨a', v', ha', hP', hM⟩, hP⟩ => by
    classical
    obtain ⟨m, cs, vs, h0, hlast, hcs_inj, hvs_inj, hP_path, hM_path⟩ :=
      exists_simpleAltPath_of_altReachR k v' ⟨a', ha', hP'⟩
    by_cases hv : ∃ j : Fin (m + 1), vs j = v
    · obtain ⟨j, hj⟩ := hv
      refine ⟨j.1, fun i ↦ cs ⟨i.1, by omega⟩, fun i ↦ vs ⟨i.1, by omega⟩, h0,
        by simpa [Fin.last] using hj,
        fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (hcs_inj h)),
        fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (hvs_inj h)),
        fun i ↦ hP_path ⟨i.1, by omega⟩, fun i ↦ hM_path ⟨i.1, by omega⟩⟩
    · push Not at hv
      by_cases hc : ∃ j : Fin (m + 1), cs j = c
      · obtain ⟨j, hj⟩ := hc
        let vs' : Fin (j.1 + 1) → β := fun i ↦ if i.1 = j.1 then v else vs ⟨i.1, by omega⟩
        refine ⟨j.1, fun i ↦ cs ⟨i.1, by omega⟩, vs', h0, by simp [vs', Fin.last],
          fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (hcs_inj h)), ?_, ?_, ?_⟩
        · intro i₁ i₂ h; dsimp only [vs'] at h
          by_cases h1 : i₁.1 = j.1 <;> by_cases h2 : i₂.1 = j.1
          · exact Fin.ext (h1.trans h2.symm)
          · simp only [h1, h2, ↓reduceIte] at h; exact absurd h.symm (hv ⟨i₂.1, by omega⟩)
          · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (hv ⟨i₁.1, by omega⟩)
          · simp only [h1, h2, ↓reduceIte] at h
            exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (hvs_inj h))
        · intro i; dsimp only [vs']
          by_cases hi : i.1 = j.1
          · simp only [hi, ↓reduceIte]; simpa [hj] using hP
          · simp only [hi, ↓reduceIte]; exact hP_path ⟨i.1, by omega⟩
        · intro i
          have hlt : i.castSucc.1 ≠ j.1 := by simp only [Fin.val_castSucc]; omega
          simp only [vs', hlt, ↓reduceIte]; exact hM_path ⟨i.1, by omega⟩
      · push Not at hc
        refine ⟨m + 1, Fin.snoc cs c, Fin.snoc vs v, by simpa using h0, Fin.snoc_last _ _,
          snoc_injective hcs_inj hc, snoc_injective hvs_inj hv,
          Fin.lastCases (by simpa [Fin.snoc_last] using hP)
            (fun j ↦ by simpa [Fin.snoc_castSucc] using hP_path j),
          Fin.lastCases ?_ fun j ↦ ?_⟩
        · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast] using hM
        · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hM_path j

/-- Toggling a simple alternating path inside `F` (with `M ⊆ F` and `Disjoint F P`) increases
`F.card` by `1`, increments `degL` at `cs 0 ∈ S₀`, increments `degR` at `v`, and leaves all other
degrees unchanged. -/
private lemma toggle_simpleAltPath {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F P M : Finset (α × β)} {S₀ : Finset α} {v : β}
    {m : ℕ} {cs : Fin (m + 1) → α} {vs : Fin (m + 1) → β}
    (hMF : M ⊆ F) (hFP : Disjoint F P) (hpath : IsSimpleAltPath P M S₀ v cs vs) :
    ∃ F' : Finset (α × β), F' ⊆ F ∪ P ∧ F'.card = F.card + 1 ∧
      degL F' (cs 0) = degL F (cs 0) + 1 ∧ (∀ a, a ≠ cs 0 → degL F' a = degL F a) ∧
      degR F' v = degR F v + 1 ∧ (∀ b, b ≠ v → degR F' b = degR F b) := by
  classical
  obtain ⟨_, hlast, hcs_inj, hvs_inj, hP_path, hM_path⟩ := hpath
  let Pe : Finset (α × β) := Finset.univ.image fun j : Fin (m + 1) ↦ (cs j, vs j)
  let Me : Finset (α × β) := Finset.univ.image fun j : Fin m ↦ (cs j.succ, vs j.castSucc)
  have hPe_sub : Pe ⊆ P := fun _ he ↦ by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact hP_path j
  have hMe_M : Me ⊆ M := fun _ he ↦ by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact hM_path j
  have hMe_F : Me ⊆ F := hMe_M.trans hMF
  have hF_Pe : Disjoint F Pe := Finset.disjoint_of_subset_right hPe_sub hFP
  have hPe_card : Pe.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hcs_inj (congrArg Prod.fst h)),
      Finset.card_univ, Fintype.card_fin]
  have hMe_card : Me.card = m := by
    rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Fin.succ_injective _ (hcs_inj (congrArg Prod.fst h))),
      Finset.card_univ, Fintype.card_fin]
  have hdegL_Pe : ∀ a, degL Pe a = if ∃ j : Fin (m + 1), cs j = a then 1 else 0 :=
    fun a ↦ degL_image_of_inj hcs_inj a
  have hdegL_Me : ∀ a, degL Me a = if ∃ j : Fin m, cs j.succ = a then 1 else 0 :=
    fun a ↦ degL_image_of_inj (hcs_inj.comp (Fin.succ_injective m)) a
  have hdegR_Pe : ∀ b, degR Pe b = if ∃ j : Fin (m + 1), vs j = b then 1 else 0 :=
    fun b ↦ degR_image_of_inj hvs_inj b
  have hdegR_Me : ∀ b, degR Me b = if ∃ j : Fin m, vs j.castSucc = b then 1 else 0 :=
    fun b ↦ degR_image_of_inj (hvs_inj.comp (Fin.castSucc_injective m)) b
  refine ⟨(F \ Me) ∪ Pe,
    Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
      (hPe_sub.trans Finset.subset_union_right), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.sdiff_subset hF_Pe)]
    have := Finset.card_sdiff_add_card_eq_card hMe_F; omega
  · have hEq : degL ((F \ Me) ∪ Pe) (cs 0) + degL Me (cs 0) = degL F (cs 0) + degL Pe (cs 0) :=
      card_filter_sdiff_union hMe_F hF_Pe fun e ↦ e.1 = cs 0
    have hP0 : degL Pe (cs 0) = 1 := by
      rw [hdegL_Pe]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, rfl⟩ h
    have hM0 : degL Me (cs 0) = 0 := by
      rw [hdegL_Me]
      exact ite_eq_right_iff.mpr fun ⟨j, hj⟩ ↦ False.elim (Fin.succ_ne_zero j (hcs_inj hj))
    omega
  · intro a ha
    have hEq : degL ((F \ Me) ∪ Pe) a + degL Me a = degL F a + degL Pe a :=
      card_filter_sdiff_union hMe_F hF_Pe fun e ↦ e.1 = a
    have hiff : (∃ j : Fin (m + 1), cs j = a) ↔ (∃ j : Fin m, cs j.succ = a) :=
      ⟨fun ⟨j, hj⟩ ↦ Fin.cases (fun h ↦ absurd h.symm ha) (fun j' h ↦ ⟨j', h⟩) j hj,
       fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩⟩
    rw [hdegL_Pe, hdegL_Me] at hEq
    by_cases h : ∃ j : Fin m, cs j.succ = a <;> simp only [hiff, h, ↓reduceIte] at hEq <;> omega
  · have hEq : degR ((F \ Me) ∪ Pe) v + degR Me v = degR F v + degR Pe v :=
      card_filter_sdiff_union hMe_F hF_Pe fun e ↦ e.2 = v
    have hPv : degR Pe v = 1 := by
      rw [hdegR_Pe]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨Fin.last m, hlast⟩ h
    have hMv : degR Me v = 0 := by
      rw [hdegR_Me]
      exact ite_eq_right_iff.mpr fun ⟨j, hj⟩ ↦
        False.elim ((Fin.castSucc_lt_last j).ne (hvs_inj (hj.trans hlast.symm)))
    omega
  · intro b hb
    have hEq : degR ((F \ Me) ∪ Pe) b + degR Me b = degR F b + degR Pe b :=
      card_filter_sdiff_union hMe_F hF_Pe fun e ↦ e.2 = b
    have hiff : (∃ j : Fin (m + 1), vs j = b) ↔ (∃ j : Fin m, vs j.castSucc = b) :=
      ⟨fun ⟨j, hj⟩ ↦ Fin.lastCases (fun h ↦ absurd (h.symm.trans hlast) hb)
          (fun j' h ↦ ⟨j', h⟩) j hj,
       fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩⟩
    rw [hdegR_Pe, hdegR_Me] at hEq
    by_cases h : ∃ j : Fin m, vs j.castSucc = b <;> simp only [hiff, h, ↓reduceIte] at hEq <;> omega

/-- Bipartite supply-demand theorem: a subgraph `F ⊆ H` exists with `degL F c = s c` on `R` and
`degR F v ≤ b v` on `W` whenever every `S ⊆ R` satisfies
`∑ c ∈ S, s c ≤ ∑ v ∈ W, min (b v) |{c ∈ S | (c, v) ∈ H}|`. -/
private lemma bipartite_supply_demand {α β : Type*} [DecidableEq α] [DecidableEq β]
    {R : Finset α} {W : Finset β} {H : Finset (α × β)} (hH : H ⊆ R ×ˢ W)
    (s : α → ℕ) (b : β → ℕ)
    (hcond : ∀ S ⊆ R,
      ∑ c ∈ S, s c ≤ ∑ v ∈ W, min (b v) (H.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card) :
    ∃ F ⊆ H, (∀ c ∈ R, degL F c = s c) ∧ (∀ v ∈ W, degR F v ≤ b v) := by
  classical
  let Valid : Finset (Finset (α × β)) :=
    H.powerset.filter fun F ↦ (∀ c ∈ R, degL F c ≤ s c) ∧ (∀ v ∈ W, degR F v ≤ b v)
  have hne : Valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset H),
      ⟨fun _ _ ↦ by simp [degL], fun _ _ ↦ by simp [degR]⟩⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image Valid Finset.card hne
  obtain ⟨hFH, hFs, hFb⟩ : F ⊆ H ∧ (∀ c ∈ R, degL F c ≤ s c) ∧ (∀ v ∈ W, degR F v ≤ b v) :=
    let h := Finset.mem_filter.mp hF_mem; ⟨Finset.mem_powerset.mp h.1, h.2.1, h.2.2⟩
  refine ⟨F, hFH, fun c₀ hc₀ ↦ by_contra fun hne_s ↦ ?_, hFb⟩
  have hlt : degL F c₀ < s c₀ := lt_of_le_of_ne (hFs c₀ hc₀) hne_s
  have hno_aug : ∀ k v, AltReachR (H \ F) F {c₀} k v → b v ≤ degR F v := fun k v hreach ↦ by
    by_contra hltv; push Not at hltv
    obtain ⟨m, cs, vs, hpath⟩ := exists_simpleAltPath_of_altReachR k v hreach
    have hcs0 : cs 0 = c₀ := Finset.mem_singleton.mp hpath.1
    obtain ⟨F', hF'_sub, hF'_card, hdegL0, hdegL_ne, hdegRv, hdegR_ne⟩ :=
      toggle_simpleAltPath (Finset.Subset.refl F) Finset.disjoint_sdiff hpath
    have hF'_valid : F' ∈ Valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (hF'_sub.trans (Finset.union_subset hFH Finset.sdiff_subset)), fun c hc ↦ ?_, fun w hw ↦ ?_⟩
      · by_cases h : c = cs 0
        · subst h; rw [hdegL0, hcs0]; omega
        · rw [hdegL_ne c h]; exact hFs c hc
      · by_cases h : w = v
        · subst h; rw [hdegRv]; omega
        · rw [hdegR_ne w h]; exact hFb w hw
    have := hF_max F' hF'_valid; omega
  let S : Finset α := R.filter fun c ↦ ∃ k, AltReachL (H \ F) F {c₀} k c
  let T : Finset β := W.filter fun v ↦ ∃ k, AltReachR (H \ F) F {c₀} k v
  have hS_sub : S ⊆ R := Finset.filter_subset _ R
  have hc₀_S : c₀ ∈ S := Finset.mem_filter.mpr ⟨hc₀, ⟨0, Finset.mem_singleton_self c₀⟩⟩
  have hT_deg : ∀ v ∈ T, degR F v = b v := fun v hv ↦ by
    have h1 := hFb v (Finset.mem_filter.mp hv).1
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hv).2
    have h2 := hno_aug k v hk; omega
  have hFT : F.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ T) = F.filter (fun e ↦ e.2 ∈ T) := by
    ext ⟨c, v⟩; simp only [Finset.mem_filter]
    refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
    obtain ⟨k, a, ha, hP⟩ := (Finset.mem_filter.mp h3).2
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (hH (hFH h1))).1, ⟨k + 1, a, v, ha, hP, h1⟩⟩
  have hFnotT : F.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∉ T) = H.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∉ T) := by
    ext ⟨c, v⟩; simp only [Finset.mem_filter]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hFH h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by_contra fun hnotF ↦ ?_, h2, h3⟩⟩
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp h2).2
    exact h3 (Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (hH h1)).2, ⟨k, c, hk, Finset.mem_sdiff.mpr ⟨h1, hnotF⟩⟩⟩)
  have hsum_F : ∑ c ∈ S, degL F c =
      ∑ v ∈ T, b v + ∑ v ∈ W \ T, (H.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card := by
    rw [sum_degL_eq_card_filter]
    have hsplit : (F.filter fun e ↦ e.1 ∈ S).card =
        (F.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T).card +
          (F.filter fun e ↦ e.1 ∈ S ∧ e.2 ∉ T).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2)]
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [hsplit, hFT, hFnotT, ← sum_degR_eq_card_filter]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl hT_deg) ?_
    have hEq : ∑ v ∈ W \ T, (H.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card =
        ((H.filter fun e ↦ e.1 ∈ S).filter fun e ↦ e.2 ∈ W \ T).card := by
      rw [← sum_degR_eq_card_filter]
      exact Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card
        (by ext e; simp only [Finset.mem_filter]; tauto)
    rw [hEq]; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, (Finset.mem_product.mp (hH h1)).2, h3⟩,
      fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hge_min : ∑ c ∈ S, s c ≤ ∑ c ∈ S, degL F c :=
    calc ∑ c ∈ S, s c
        ≤ ∑ v ∈ W, min (b v) (H.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card := hcond S hS_sub
      _ = ∑ v ∈ T, min (b v) (H.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card +
            ∑ v ∈ W \ T, min (b v) (H.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card := by
            rw [← Finset.sum_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.filter_subset _ W)]
      _ ≤ ∑ v ∈ T, b v + ∑ v ∈ W \ T, (H.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card :=
            add_le_add (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)
              (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _)
      _ = ∑ c ∈ S, degL F c := hsum_F.symm
  have hlt_sum : ∑ c ∈ S, degL F c < ∑ c ∈ S, s c :=
    Finset.sum_lt_sum (fun c hc ↦ hFs c (hS_sub hc)) ⟨c₀, hc₀_S, hlt⟩
  omega

/-- Mendelsohn–Dulmage augmentation step: if `F, G ⊆ H` with `F.card < G.card`, there exists
`F' ⊆ F ∪ G` with `F'.card = F.card + 1` increasing left and right degrees by at most `1` and
never decreasing any degree, staying bounded by `max (deg F) (deg G)` everywhere. -/
private lemma augment_step_towards {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F G : Finset (α × β)} (hlt : F.card < G.card) :
    ∃ F' : Finset (α × β), F' ⊆ F ∪ G ∧ F'.card = F.card + 1 ∧
      (∀ a, degL F a ≤ degL F' a ∧ degL F' a ≤ max (degL F a) (degL G a)) ∧
      (∀ b, degR F b ≤ degR F' b ∧ degR F' b ≤ max (degR F b) (degR G b)) := by
  classical
  let P : Finset (α × β) := G \ F
  let M : Finset (α × β) := F \ G
  have hPM_card : M.card < P.card := by
    have := Finset.card_sdiff_add_card_inter F G
    have h2 := Finset.card_sdiff_add_card_inter G F
    rw [Finset.inter_comm] at h2; dsimp only [P, M]; omega
  let Aset : Finset α := (P ∪ M).image Prod.fst
  let Bset : Finset β := (P ∪ M).image Prod.snd
  let S₀ : Finset α := Aset.filter fun a ↦ degL M a < degL P a
  have hex : ∃ k v, AltReachR P M S₀ k v ∧ degR M v < degR P v := by
    by_contra hno; push Not at hno
    let S : Finset α := Aset.filter fun a ↦ ∃ k, AltReachL P M S₀ k a
    let T : Finset β := Bset.filter fun b ↦ ∃ k, AltReachR P M S₀ k b
    have h1 : ∑ a ∈ S, degL P a ≤ ∑ b ∈ T, degR P b := by
      rw [sum_degL_eq_card_filter, sum_degR_eq_card_filter]
      refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨heP, heS⟩ := Finset.mem_filter.mp he
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp heS).2
      exact Finset.mem_filter.mpr ⟨heP, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨e, Finset.mem_union_left M heP, rfl⟩, ⟨k, e.1, hk, heP⟩⟩⟩
    have h2 : ∑ b ∈ T, degR P b ≤ ∑ b ∈ T, degR M b :=
      Finset.sum_le_sum fun b hb ↦ let ⟨k, hk⟩ := (Finset.mem_filter.mp hb).2; hno k b hk
    have h3 : ∑ b ∈ T, degR M b ≤ ∑ a ∈ S, degL M a := by
      rw [sum_degR_eq_card_filter, sum_degL_eq_card_filter]
      refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨heM, heT⟩ := Finset.mem_filter.mp he
      obtain ⟨k, a', ha', hP'⟩ := (Finset.mem_filter.mp heT).2
      exact Finset.mem_filter.mpr ⟨heM, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨e, Finset.mem_union_right P heM, rfl⟩,
          ⟨k + 1, a', e.2, ha', hP', heM⟩⟩⟩
    have h4 : ∑ a ∈ Aset \ S, degL P a ≤ ∑ a ∈ Aset \ S, degL M a :=
      Finset.sum_le_sum fun a ha ↦ by
        obtain ⟨haA, haNotS⟩ := Finset.mem_sdiff.mp ha
        by_contra hltP; push Not at hltP
        exact haNotS (Finset.mem_filter.mpr ⟨haA, ⟨0, Finset.mem_filter.mpr ⟨haA, hltP⟩⟩⟩)
    have hS_sub : S ⊆ Aset := Finset.filter_subset _ Aset
    have hP_split : ∑ a ∈ S, degL P a + ∑ a ∈ Aset \ S, degL P a = P.card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub,
        sum_degL_eq_card_filter, Finset.filter_true_of_mem fun e he ↦
          Finset.mem_image.mpr ⟨e, Finset.mem_union_left M he, rfl⟩]
    have hM_split : ∑ a ∈ S, degL M a + ∑ a ∈ Aset \ S, degL M a = M.card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS_sub,
        sum_degL_eq_card_filter, Finset.filter_true_of_mem fun e he ↦
          Finset.mem_image.mpr ⟨e, Finset.mem_union_right P he, rfl⟩]
    omega
  obtain ⟨k, v, hreach, hv_lt⟩ := hex
  obtain ⟨m, cs, vs, hpath⟩ := exists_simpleAltPath_of_altReachR k v hreach
  have hcs0_lt : degL M (cs 0) < degL P (cs 0) := (Finset.mem_filter.mp hpath.1).2
  have hcs0_FG : degL F (cs 0) < degL G (cs 0) := by
    have h1 : degL M (cs 0) + degL (F ∩ G) (cs 0) = degL F (cs 0) :=
      card_filter_sdiff_add_inter F G fun e ↦ e.1 = cs 0
    have h2 : degL P (cs 0) + degL (G ∩ F) (cs 0) = degL G (cs 0) :=
      card_filter_sdiff_add_inter G F fun e ↦ e.1 = cs 0
    rw [Finset.inter_comm] at h2; omega
  have hv_FG : degR F v < degR G v := by
    have h1 : degR M v + degR (F ∩ G) v = degR F v :=
      card_filter_sdiff_add_inter F G fun e ↦ e.2 = v
    have h2 : degR P v + degR (G ∩ F) v = degR G v :=
      card_filter_sdiff_add_inter G F fun e ↦ e.2 = v
    rw [Finset.inter_comm] at h2; omega
  obtain ⟨F', hF'_sub, hF'_card, hdegL0, hdegL_ne, hdegRv, hdegR_ne⟩ :=
    toggle_simpleAltPath Finset.sdiff_subset Finset.disjoint_sdiff hpath
  refine ⟨F', hF'_sub.trans (Finset.union_subset Finset.subset_union_left
    (Finset.sdiff_subset.trans Finset.subset_union_right)), hF'_card, fun a ↦ ?_, fun b ↦ ?_⟩
  · by_cases h : a = cs 0
    · subst h; rw [hdegL0]; omega
    · rw [hdegL_ne a h]; omega
  · by_cases h : b = v
    · subst h; rw [hdegRv]; omega
    · rw [hdegR_ne b h]; omega

private lemma augment_to_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H G : Finset (α × β)} (hGH : G ⊆ H) :
    ∀ d (F : Finset (α × β)), F ⊆ H → F.card + d = G.card →
      ∃ E : Finset (α × β), E ⊆ H ∧ E.card = G.card ∧
        (∀ a, degL F a ≤ degL E a ∧ degL E a ≤ max (degL F a) (degL G a)) ∧
        (∀ b, degR F b ≤ degR E b ∧ degR E b ≤ max (degR F b) (degR G b))
  | 0, F, hFH, hcard =>
    ⟨F, hFH, by omega, fun _ ↦ ⟨le_rfl, le_max_left _ _⟩, fun _ ↦ ⟨le_rfl, le_max_left _ _⟩⟩
  | d + 1, F, hFH, hcard => by
    obtain ⟨F', hF'_sub, hF'_card, hF'L, hF'R⟩ :=
      augment_step_towards (F := F) (G := G) (by omega)
    have hF'H : F' ⊆ H := hF'_sub.trans (Finset.union_subset hFH hGH)
    obtain ⟨E, hEH, hEcard, hEL, hER⟩ := augment_to_card hGH d F' hF'H (by omega)
    exact ⟨E, hEH, hEcard,
      fun a ↦ ⟨(hF'L a).1.trans (hEL a).1, (hEL a).2.trans (max_le (hF'L a).2 (le_max_right _ _))⟩,
      fun b ↦ ⟨(hF'R b).1.trans (hER b).1, (hER b).2.trans (max_le (hF'R b).2 (le_max_right _ _))⟩⟩

end BipartiteAlternatingEngine

section AlmostCompleteGraph

variable {V : Type*}

private lemma card_filter_lt_of_not_common [Fintype V] (L : V → Finset ℕ) {c : ℕ}
    (hcU : c ∈ Finset.univ.biUnion L)
    (hcI : c ∉ (Finset.univ.biUnion L).filter fun c ↦ ∀ v, c ∈ L v) :
    (Finset.univ.filter fun v ↦ c ∈ L v).card < Fintype.card V := by
  have hnotall : ¬ ∀ v, c ∈ L v := fun hall ↦ hcI (Finset.mem_filter.mpr ⟨hcU, hall⟩)
  push Not at hnotall
  obtain ⟨v₀, hv₀⟩ := hnotall
  have hsub : (Finset.univ.filter fun v ↦ c ∈ L v) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
      have hv : v₀ ∈ Finset.univ.filter fun v ↦ c ∈ L v := h.symm ▸ Finset.mem_univ v₀
      exact hv₀ (Finset.mem_filter.mp hv).2⟩
  simpa using Finset.card_lt_card hsub

/-- **Claim `clm:K_n^-Part1`** (`listpack.tex:612-626`): if `L` is an `(n-1)`-list-assignment on
an `n`-element set `V` with `i` common colours `I`, then the sum of surpluses `α(c) - (n - i - 1)`
over rich non-common colours `R` is at most `i * (n - i - 1)`. -/
theorem clm_KnMinus_part1 [Fintype V] [Nonempty V] (L : V → Finset ℕ)
    (hcard : ∀ v, (L v).card = Fintype.card V - 1) :
    let n := Fintype.card V
    let I := (Finset.univ.biUnion L).filter fun c ↦ ∀ v, c ∈ L v
    let i := I.card
    let α : ℕ → ℕ := fun c ↦ (Finset.univ.filter fun v ↦ c ∈ L v).card
    let R := (Finset.univ.biUnion L \ I).filter fun c ↦ n - i - 1 < α c
    ∑ c ∈ R, (α c - (n - i - 1)) ≤ i * (n - i - 1) := by
  classical
  intro n I i α R
  have hI_sub : ∀ v : V, I ⊆ L v := fun v c hc ↦ (Finset.mem_filter.mp hc).2 v
  have hi_le : i ≤ n - 1 :=
    let ⟨v₀⟩ := ‹Nonempty V›; (Finset.card_le_card (hI_sub v₀)).trans (hcard v₀).le
  have hR_le : ∀ c ∈ R, α c - (n - i - 1) ≤ i := fun c hc ↦ by
    have hcs := Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1
    have : α c < n := card_filter_lt_of_not_common L hcs.1 hcs.2; omega
  by_cases hRcard : R.card ≤ n - i - 1
  · calc ∑ c ∈ R, (α c - (n - i - 1))
        ≤ ∑ _c ∈ R, i := Finset.sum_le_sum hR_le
      _ = R.card * i := by simp
      _ ≤ (n - i - 1) * i := Nat.mul_le_mul_right i hRcard
      _ = i * (n - i - 1) := Nat.mul_comm _ _
  · push Not at hRcard
    have htot : ∑ c ∈ Finset.univ.biUnion L \ I, α c = n * (n - i - 1) := by
      rw [sum_card_filter_eq (Finset.univ.biUnion L \ I) Finset.univ fun c v ↦ c ∈ L v]
      have h2 : ∀ v : V,
          ((Finset.univ.biUnion L \ I).filter fun c ↦ c ∈ L v) = L v \ I := fun v ↦ by
        ext c; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨⟨v, h1⟩, h2⟩, h1⟩⟩
      have h3 : ∀ v : V, (L v \ I).card = n - i - 1 := fun v ↦ by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hI_sub v), hcard v]; omega
      simp [h2, h3, n]
    have hsum_R_le : ∑ c ∈ R, α c ≤ n * (n - i - 1) :=
      htot ▸ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsum_add : (∑ c ∈ R, (α c - (n - i - 1))) + R.card * (n - i - 1) = ∑ c ∈ R, α c := by
      rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; omega
    have hmul : (n - i) * (n - i - 1) ≤ R.card * (n - i - 1) :=
      Nat.mul_le_mul_right (n - i - 1) (by omega)
    have hsplit : i * (n - i - 1) + (n - i) * (n - i - 1) = n * (n - i - 1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    omega

/-- Cyclic round-robin fill: given `W` with deficits `d v ≤ i` summing to `i * (i - 1)` and a
colour set `I` of size `i ≥ 1`, we can assign each `v ∈ W` a subset `J v ⊆ I` of size `d v` such
that every `c ∈ I` appears in exactly `i - 1` sets `J v`. -/
private lemma exists_cyclic_fill {W : Finset V} {I : Finset ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hI : I.card = i) (d : V → ℕ) (hd_le : ∀ v ∈ W, d v ≤ i)
    (hd_sum : ∑ v ∈ W, d v = i * (i - 1)) :
    ∃ J : V → Finset ℕ, (∀ v ∈ W, J v ⊆ I ∧ (J v).card = d v) ∧
      ∀ c ∈ I, (W.filter fun v ↦ c ∈ J v).card = i - 1 := by
  classical
  let m := W.card
  let eW : Fin m ≃ W := W.equivFin.symm
  let eI : Fin i ≃ I := (Equiv.cast (congrArg Fin hI)).symm.trans I.equivFin.symm
  let pref : ℕ → ℕ := fun r ↦ ∑ q ∈ (Finset.univ : Finset (Fin m)).filter (·.1 < r), d (eW q).1
  have hpref_succ : ∀ r : Fin m, pref (r.1 + 1) = pref r.1 + d (eW r).1 := fun r ↦ by
    dsimp only [pref]
    have hset : ((Finset.univ : Finset (Fin m)).filter (·.1 < r.1 + 1)) =
        insert r ((Finset.univ : Finset (Fin m)).filter (·.1 < r.1)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.sum_insert (by simp), Nat.add_comm]
  have hpref_m : pref m = i * (i - 1) := by
    dsimp only [pref]; rw [Finset.filter_true_of_mem fun q _ ↦ q.2]
    exact (Equiv.sum_comp eW fun v : W ↦ d v.1).trans ((Finset.sum_coe_sort W d).trans hd_sum)
  have hpref_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → pref r₁ ≤ pref r₂ := fun r₁ r₂ hle ↦
    Finset.sum_le_sum_of_subset fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; omega
  let block : Fin m → Finset ℕ := fun r ↦ Finset.Ico (pref r.1) (pref (r.1 + 1))
  have hblock_card : ∀ r : Fin m, (block r).card = d (eW r).1 := fun r ↦ by
    dsimp only [block]; rw [Nat.card_Ico, hpref_succ r]; omega
  have hblock_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) block := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨_, h1r⟩ := Finset.mem_Ico.mp hx₁; obtain ⟨h2l, _⟩ := Finset.mem_Ico.mp hx₂
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := hpref_mono (r₁.1 + 1) r₂.1 hlt; omega
    · have := hpref_mono (r₂.1 + 1) r₁.1 hlt; have := (Finset.mem_Ico.mp hx₁).1
      have := (Finset.mem_Ico.mp hx₂).2; omega
  have hblock_union_aux : ∀ k ≤ m,
      ((Finset.univ : Finset (Fin m)).filter (·.1 < k)).biUnion block = Finset.range (pref k) := by
    intro k hk; induction k with
    | zero => simp [pref]
    | succ k ih =>
      let r : Fin m := ⟨k, hk⟩
      have hset : ((Finset.univ : Finset (Fin m)).filter (·.1 < k + 1)) =
          insert r ((Finset.univ : Finset (Fin m)).filter (·.1 < k)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r]; omega
      rw [hset, Finset.biUnion_insert, ih (by omega)]
      have hle : pref k ≤ pref (k + 1) := hpref_mono k (k + 1) (Nat.le_succ k)
      ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range, block, r]; omega
  have hblock_union :
      (Finset.univ : Finset (Fin m)).biUnion block = Finset.range (i * (i - 1)) := by
    have h := hblock_union_aux m le_rfl
    rwa [Finset.filter_true_of_mem fun q _ ↦ q.2, hpref_m] at h
  have hmod_inj : ∀ r : Fin m, Set.InjOn (· % i) (block r) := fun r x hx y hy hmod ↦ by
    dsimp only at hmod
    obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx; obtain ⟨hy1, hy2⟩ := Finset.mem_Ico.mp hy
    rw [hpref_succ r] at hx2 hy2; have hd : d (eW r).1 ≤ i := hd_le _ (eW r).2
    rcases lt_trichotomy (x / i) (y / i) with hlt | heq | hgt
    · have : i * (x / i) + i ≤ i * (y / i) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left i hlt
      linarith [Nat.div_add_mod x i, Nat.div_add_mod y i]
    · rw [← Nat.div_add_mod x i, ← Nat.div_add_mod y i, heq, hmod]
    · have : i * (y / i) + i ≤ i * (x / i) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left i hgt
      linarith [Nat.div_add_mod x i, Nat.div_add_mod y i]
  let J : V → Finset ℕ := fun v ↦
    if hv : v ∈ W then
      (block (eW.symm ⟨v, hv⟩)).image fun x ↦ (eI ⟨x % i, Nat.mod_lt x (by omega)⟩ : ℕ)
    else ∅
  refine ⟨J, fun v hv ↦ ⟨fun c hcJ ↦ ?_, ?_⟩, fun c hc ↦ ?_⟩
  · simp only [J, hv, ↓reduceDIte, Finset.mem_image] at hcJ
    rcases hcJ with ⟨x, _, rfl⟩; exact (eI _).2
  · simp only [J, hv, ↓reduceDIte]
    rw [Finset.card_image_of_injOn (fun x hx y hy h ↦
        hmod_inj _ hx hy (congrArg Fin.val (eI.injective (Subtype.ext h)))),
      hblock_card, congrArg Subtype.val (eW.apply_symm_apply ⟨v, hv⟩)]
  · let q : Fin i := eI.symm ⟨c, hc⟩
    have hq_eq : (eI q : ℕ) = c := congrArg Subtype.val (eI.apply_symm_apply ⟨c, hc⟩)
    have hterm : ∀ r : Fin m, (if c ∈ J (eW r).1 then 1 else 0) =
        ((block r).filter fun x ↦ x % i = q.1).card := fun r ↦ by
      have hle1 : ((block r).filter fun x ↦ x % i = q.1).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy ↦
          hmod_inj r (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
            ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      have hiff : c ∈ J (eW r).1 ↔ ((block r).filter fun x ↦ x % i = q.1).Nonempty := by
        simp only [J, (eW r).2, ↓reduceDIte, Subtype.coe_eta, eW.symm_apply_apply,
          Finset.mem_image, Finset.Nonempty, Finset.mem_filter]
        refine ⟨fun ⟨x, hx, hxc⟩ ↦ ⟨x, hx, congrArg Fin.val (eI.injective
          (Subtype.ext (hxc.trans hq_eq.symm)))⟩, fun ⟨x, hx, hxm⟩ ↦ ⟨x, hx, ?_⟩⟩
        rw [show (⟨x % i, Nat.mod_lt x (by omega)⟩ : Fin i) = q from Fin.ext hxm, hq_eq]
      split_ifs with hmem
      · have := Finset.card_pos.mpr (hiff.mp hmem); omega
      · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
          fun h ↦ hmem (hiff.mpr h))).symm
    have hM_card : ((Finset.range (i * (i - 1))).filter fun x ↦ x % i = q.1).card = i - 1 := by
      have himg : ((Finset.range (i * (i - 1))).filter fun x ↦ x % i = q.1) =
          (Finset.range (i - 1)).image fun a ↦ a * i + q.1 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hxlt, hxmod⟩
          refine ⟨x / i, Nat.lt_of_mul_lt_mul_left
            (show i * (x / i) < i * (i - 1) by have := Nat.mul_div_le x i; omega), ?_⟩
          have := Nat.div_add_mod x i; rw [Nat.mul_comm, hxmod] at this; exact this
        · rintro ⟨a, ha, rfl⟩
          refine ⟨?_, by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2]⟩
          have h1 : (a + 1) * i ≤ (i - 1) * i := Nat.mul_le_mul_right i ha
          have h2 : a * i + i = (a + 1) * i := by ring
          have h3 : (i - 1) * i = i * (i - 1) := Nat.mul_comm _ _
          have h4 : q.1 < i := q.2; omega
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦
        Nat.eq_of_mul_eq_mul_right (show 0 < i by omega) (Nat.add_right_cancel h)),
        Finset.card_range]
    calc (W.filter fun v ↦ c ∈ J v).card
        = ∑ r : Fin m, if c ∈ J (eW r).1 then 1 else 0 := by
            rw [Finset.card_filter, ← Finset.sum_coe_sort W, ← Equiv.sum_comp eW]
      _ = ∑ r : Fin m, ((block r).filter fun x ↦ x % i = q.1).card :=
            Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = ((Finset.univ : Finset (Fin m)).biUnion fun r ↦
            (block r).filter fun x ↦ x % i = q.1).card :=
            (Finset.card_biUnion fun r₁ _ r₂ _ hne ↦
              Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                (hblock_disj (Finset.mem_coe.mpr (Finset.mem_univ _))
                  (Finset.mem_coe.mpr (Finset.mem_univ _)) hne)).symm
      _ = i - 1 := by rw [← Finset.filter_biUnion, hblock_union, hM_card]

/-- **Claim `clm:K_n^-Part3`** (`listpack.tex:630-673`): under `n ≥ 3`, `u₁ ≠ u₂`,
`L u₁ ≠ L u₂`, and `1 ≤ i` common colours `I`, there exists an `i`-list-assignment `L₁ ⊆ L`
such that `L₁ u₁ = L₁ u₂ = I`, every colour in `I` appears in `i + 1` lists, every colour not in
`I` appears in at most `i` lists, and every rich non-common colour `c ∈ R` appears in at least
`α(c) - (n - i - 1)` lists of `L₁`. -/
theorem clm_KnMinus_part3 [Fintype V] (hV : 3 ≤ Fintype.card V)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (L : V → Finset ℕ)
    (hcard : ∀ v, (L v).card = Fintype.card V - 1)
    (hLne : L u₁ ≠ L u₂)
    (hi1 : 1 ≤ ((Finset.univ.biUnion L).filter fun c ↦ ∀ v, c ∈ L v).card) :
    let n := Fintype.card V
    let I := (Finset.univ.biUnion L).filter fun c ↦ ∀ v, c ∈ L v
    let i := I.card
    let α : ℕ → ℕ := fun c ↦ (Finset.univ.filter fun v ↦ c ∈ L v).card
    let R := (Finset.univ.biUnion L \ I).filter fun c ↦ n - i - 1 < α c
    ∃ L₁ : V → Finset ℕ,
      (∀ v, L₁ v ⊆ L v ∧ (L₁ v).card = i) ∧
      L₁ u₁ = I ∧ L₁ u₂ = I ∧
      (∀ c ∈ I, (Finset.univ.filter fun v ↦ c ∈ L₁ v).card = i + 1) ∧
      (∀ c, c ∉ I → (Finset.univ.filter fun v ↦ c ∈ L₁ v).card ≤ i) ∧
      (∀ c ∈ R, α c - (n - i - 1) ≤ (Finset.univ.filter fun v ↦ c ∈ L₁ v).card) := by
  classical
  have : Nonempty V := ⟨u₁⟩
  intro n I i α R
  change 3 ≤ n at hV; change 1 ≤ i at hi1
  have hI_sub : ∀ v : V, I ⊆ L v := fun v c hc ↦ (Finset.mem_filter.mp hc).2 v
  have hL12_card : (L u₁ ∩ L u₂).card ≤ n - 2 := by
    have hssub : L u₁ ∩ L u₂ ⊂ L u₁ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h ↦ hLne
        (Finset.eq_of_subset_of_card_le (h ▸ Finset.inter_subset_right)
          (by rw [hcard u₁, hcard u₂]))⟩
    have hlt := Finset.card_lt_card hssub; rw [hcard u₁] at hlt; omega
  have hi_le : i ≤ n - 2 :=
    (Finset.card_le_card (Finset.subset_inter (hI_sub u₁) (hI_sub u₂))).trans hL12_card
  let W : Finset V := (Finset.univ.erase u₁).erase u₂
  have hW_card : W.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ]; omega
  let C : Finset ℕ := Finset.univ.biUnion L \ I
  let H : Finset (ℕ × V) := (C ×ˢ W).filter fun e ↦ e.1 ∈ L e.2
  have hH_sub : H ⊆ C ×ˢ W := Finset.filter_subset _ _
  -- Step A: construct `F_full ⊆ H` of size `i * (n - i - 1)` with all degrees `≤ i`.
  have hex_full : ∃ F_full ⊆ H, F_full.card = i * (n - i - 1) ∧
      (∀ c, degL F_full c ≤ i) ∧ (∀ v, degR F_full v ≤ i) := by
    by_cases hcase : n - i - 1 ≤ i
    · obtain ⟨A, hAW, hAcard⟩ := Finset.exists_subset_card_eq (show i ≤ W.card by omega)
      let F_full : Finset (ℕ × V) := H.filter fun e ↦ e.2 ∈ A
      have hdegA : ∀ v ∈ A, degR F_full v = n - i - 1 := fun v hv ↦ by
        have hset : (F_full.filter fun e ↦ e.2 = v) = (L v \ I).image fun c ↦ (c, v) := by
          ext ⟨c, w⟩
          simp only [F_full, H, C, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨⟨⟨_, hcI⟩, _⟩, hcL⟩, _⟩, rfl⟩; exact ⟨c, ⟨hcL, hcI⟩, rfl, rfl⟩
          · rintro ⟨_, ⟨hcL, hcI⟩, rfl, rfl⟩; exact ⟨⟨⟨⟨⟨⟨v, hcL⟩, hcI⟩, hAW hv⟩, hcL⟩, hv⟩, rfl⟩
        dsimp only [degR]
        rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          Finset.card_sdiff, Finset.inter_eq_left.mpr (hI_sub v), hcard v]; omega
      refine ⟨F_full, Finset.filter_subset _ H, ?_, fun c ↦ ?_, fun v ↦ ?_⟩
      · have hcard_eq : F_full.card = ∑ v ∈ A, degR F_full v := by
          rw [sum_degR_eq_card_filter]; congr 1
          exact (Finset.filter_true_of_mem fun e he ↦ (Finset.mem_filter.mp he).2).symm
        rw [hcard_eq, Finset.sum_congr rfl hdegA, Finset.sum_const, hAcard, smul_eq_mul]
      · have hsub : (F_full.filter fun e ↦ e.1 = c).image Prod.snd ⊆ A := fun _ hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        calc degL F_full c = ((F_full.filter fun e ↦ e.1 = c).image Prod.snd).card :=
              (Finset.card_image_of_injOn fun _ he₁ _ he₂ h2 ↦ Prod.ext
                ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) h2).symm
          _ ≤ A.card := Finset.card_le_card hsub
          _ = i := hAcard
      · by_cases hv : v ∈ A
        · rw [hdegA v hv]; exact hcase
        · have hempty : F_full.filter (fun e ↦ e.2 = v) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun _ he h2 ↦ hv (h2 ▸ (Finset.mem_filter.mp he).2)
          simp [degR, hempty]
    · push Not at hcase
      obtain ⟨A, hAW, hAcard⟩ := Finset.exists_subset_card_eq (show n - i - 1 ≤ W.card by omega)
      have hcardA : Fintype.card A = n - i - 1 := by rw [Fintype.card_coe, hAcard]
      let L' : A → Finset ℕ := fun v ↦ L v.1 \ I
      have hL'card : ∀ v : A, (L' v).card = n - i - 1 := fun v ↦ by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hI_sub v.1), hcard v.1]; omega
      obtain ⟨col, hcol_prop, hcol_inj⟩ := hasProperListPacking_elim
        (lem_Kn (V := A) (k := n - i - 1) (by omega) (by rw [hcardA]) L' hL'card fun _ ↦
          (Finset.card_le_univ _).trans hcardA.le)
      let φ : Fin i × A → ℕ × V := fun p ↦ (col ⟨p.1.1, by omega⟩ p.2, p.2.1)
      have hφ_inj : Function.Injective φ := fun p q hpq ↦ by
        have h2 : p.2 = q.2 := Subtype.ext (Prod.mk.inj hpq).2
        have h1 : col ⟨p.1.1, by omega⟩ p.2 = col ⟨q.1.1, by omega⟩ p.2 := by
          simpa [φ, h2] using (Prod.mk.inj hpq).1
        exact Prod.ext (Fin.ext (Fin.mk.inj (hcol_inj p.2 h1))) h2
      let F_full : Finset (ℕ × V) := (Finset.univ : Finset (Fin i × A)).image φ
      refine ⟨F_full, fun e he ↦ ?_, ?_, fun c ↦ ?_, fun v ↦ ?_⟩
      · rcases Finset.mem_image.mp he with ⟨⟨j, v⟩, _, rfl⟩
        obtain ⟨hcL, hcI⟩ := Finset.mem_sdiff.mp ((hcol_prop ⟨j.1, by omega⟩).1 v)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v.1, Finset.mem_univ _, hcL⟩, hcI⟩,
            hAW v.2⟩, hcL⟩
      · rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, hcardA]
      · have hflt : F_full.filter (fun e ↦ e.1 = c) =
            ((Finset.univ : Finset (Fin i × A)).filter fun p ↦ (φ p).1 = c).image φ := by
          ext e; simp only [F_full, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨p, rfl⟩, hc⟩; exact ⟨p, hc, rfl⟩
          · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, rfl⟩, hp⟩
        calc degL F_full c = ((Finset.univ : Finset (Fin i × A)).filter fun p ↦ (φ p).1 = c).card :=
              by dsimp only [degL]; rw [hflt, Finset.card_image_of_injective _ hφ_inj]
          _ = (((Finset.univ : Finset (Fin i × A)).filter
                fun p ↦ (φ p).1 = c).image Prod.fst).card :=
              (Finset.card_image_of_injOn fun p hp q hq h1 ↦ Prod.ext h1 (by_contra fun hne' ↦ by
                have hp' : col ⟨p.1.1, by omega⟩ p.2 = c := (Finset.mem_filter.mp hp).2
                have hq' : col ⟨q.1.1, by omega⟩ q.2 = c := (Finset.mem_filter.mp hq).2
                have hfin : (⟨p.1.1, by omega⟩ : Fin (n - i - 1)) = ⟨q.1.1, by omega⟩ :=
                  Fin.ext (by dsimp only; rw [h1])
                rw [← hfin] at hq'
                exact (hcol_prop ⟨p.1.1, by omega⟩).2 hne' (hp'.trans hq'.symm))).symm
          _ ≤ i := (Finset.card_le_univ _).trans_eq (Fintype.card_fin i)
      · have hflt : F_full.filter (fun e ↦ e.2 = v) =
            ((Finset.univ : Finset (Fin i × A)).filter fun p ↦ (φ p).2 = v).image φ := by
          ext e; simp only [F_full, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨p, rfl⟩, hv⟩; exact ⟨p, hv, rfl⟩
          · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, rfl⟩, hp⟩
        calc degR F_full v = ((Finset.univ : Finset (Fin i × A)).filter fun p ↦ (φ p).2 = v).card :=
              by dsimp only [degR]; rw [hflt, Finset.card_image_of_injective _ hφ_inj]
          _ = (((Finset.univ : Finset (Fin i × A)).filter
                fun p ↦ (φ p).2 = v).image Prod.fst).card :=
              (Finset.card_image_of_injOn fun _ hp _ hq h1 ↦ Prod.ext h1 (Subtype.ext
                ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))).symm
          _ ≤ i := (Finset.card_le_univ _).trans_eq (Fintype.card_fin i)
  -- Step B: construct `F₀ ⊆ H` with `degL F₀ c = s c` for `c ∈ R` and `degR F₀ v ≤ i` for `v ∈ W`.
  let s : ℕ → ℕ := fun c ↦ α c - (n - i - 1)
  have hpart1 : ∑ c ∈ R, s c ≤ i * (n - i - 1) := clm_KnMinus_part1 L hcard
  let HR : Finset (ℕ × V) := H.filter fun e ↦ e.1 ∈ R
  have hHR_sub : HR ⊆ R ×ˢ W := fun _ he ↦
    Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2,
      (Finset.mem_product.mp (hH_sub (Finset.mem_filter.mp he).1)).2⟩
  have hcond : ∀ S ⊆ R,
      ∑ c ∈ S, s c ≤ ∑ v ∈ W, min i (HR.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card := by
    intro S hSR
    let T : Finset V := W.filter fun v ↦ i ≤ (HR.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card
    have hsplit : ∑ v ∈ W, min i (HR.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card =
        i * T.card + ∑ v ∈ W \ T, (HR.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card := by
      have hW : W = T ∪ W \ T := (Finset.union_sdiff_of_subset (Finset.filter_subset _ W)).symm
      conv_lhs => rw [hW, Finset.sum_union Finset.disjoint_sdiff]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun v hv ↦ min_eq_right ?_)
      · rw [Finset.sum_congr rfl fun v hv ↦ min_eq_left (Finset.mem_filter.mp hv).2,
          Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      · have : ¬ (i ≤ (HR.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card) := fun h ↦
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩)
        omega
    rw [hsplit]
    by_cases hTbig : n - i - 1 ≤ T.card
    · calc ∑ c ∈ S, s c ≤ ∑ c ∈ R, s c := Finset.sum_le_sum_of_subset hSR
        _ ≤ i * (n - i - 1) := hpart1
        _ ≤ i * T.card := Nat.mul_le_mul_left i hTbig
        _ ≤ i * T.card + _ := Nat.le_add_right _ _
    · push Not at hTbig
      have hswap : ∑ v ∈ W \ T, (HR.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card =
          ∑ c ∈ S, ((W \ T).filter fun v ↦ c ∈ L v).card := by
        calc ∑ v ∈ W \ T, (HR.filter fun e ↦ e.1 ∈ S ∧ e.2 = v).card
            = ∑ v ∈ W \ T, (S.filter fun c ↦ c ∈ L v).card :=
                Finset.sum_congr rfl fun v hv ↦ by
                  have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
                  have hbij : (HR.filter fun e ↦ e.1 ∈ S ∧ e.2 = v) =
                      (S.filter fun c ↦ c ∈ L v).image fun c ↦ (c, v) := by
                    ext ⟨c, w⟩
                    simp only [HR, H, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
                      Prod.mk.injEq]
                    constructor
                    · rintro ⟨⟨⟨_, hcL⟩, _⟩, hcS, rfl⟩; exact ⟨c, ⟨hcS, hcL⟩, rfl, rfl⟩
                    · rintro ⟨_, ⟨hcS, hcL⟩, rfl, rfl⟩
                      exact ⟨⟨⟨⟨(Finset.mem_filter.mp (hSR hcS)).1, hvW⟩, hcL⟩, hSR hcS⟩, hcS, rfl⟩
                  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
          _ = ∑ c ∈ S, ((W \ T).filter fun v ↦ c ∈ L v).card :=
                sum_card_filter_eq (W \ T) S fun v c ↦ c ∈ L v
      rw [hswap]
      have hdecomp : ∀ c, α c = (W.filter fun v ↦ c ∈ L v).card +
          (if c ∈ L u₁ then 1 else 0) + (if c ∈ L u₂ then 1 else 0) := fun c ↦ by
        have h1 : (Finset.univ.filter fun v ↦ c ∈ L v) =
            (W.filter fun v ↦ c ∈ L v) ∪ (({u₁, u₂} : Finset V).filter fun v ↦ c ∈ L v) := by
          ext v; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hdisj : Disjoint (W.filter fun v ↦ c ∈ L v)
            (({u₁, u₂} : Finset V).filter fun v ↦ c ∈ L v) :=
          Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
            have h1' := (Finset.mem_filter.mp hv1).1
            have h2' := (Finset.mem_filter.mp hv2).1
            simp only [W, Finset.mem_erase, Finset.mem_univ, and_true] at h1'
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2'
            rcases h2' with rfl | rfl <;> tauto
        have hpair : (({u₁, u₂} : Finset V).filter fun v ↦ c ∈ L v).card =
            (if c ∈ L u₁ then 1 else 0) + (if c ∈ L u₂ then 1 else 0) := by
          rw [Finset.card_filter, Finset.sum_pair hne]
        dsimp only [α]
        rw [h1, Finset.card_union_of_disjoint hdisj, hpair, Nat.add_assoc]
      have hWT : ∀ c, (W.filter fun v ↦ c ∈ L v).card ≤
          ((W \ T).filter fun v ↦ c ∈ L v).card + T.card := fun c ↦
        (Finset.card_le_card fun v hv ↦ by
          obtain ⟨hvW, hcv⟩ := Finset.mem_filter.mp hv
          by_cases hvT : v ∈ T
          · exact Finset.mem_union_right _ hvT
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvW, hvT⟩, hcv⟩)).trans
          (Finset.card_union_le _ _)
      by_cases hTsmall : T.card + 2 ≤ n - i - 1
      · refine (Finset.sum_le_sum fun c _ ↦ ?_).trans (Nat.le_add_left _ _)
        have hd := hdecomp c; have hw := hWT c
        split_ifs at hd <;> dsimp only [s] <;> omega
      · have hterm : ∀ c ∈ S,
            s c ≤ ((W \ T).filter fun v ↦ c ∈ L v).card +
              if c ∈ L u₁ ∩ L u₂ then 1 else 0 := fun c _ ↦ by
          have hd := hdecomp c; have hw := hWT c
          by_cases h1 : c ∈ L u₁ <;> by_cases h2 : c ∈ L u₂ <;>
            simp [h1, h2, Finset.mem_inter] at hd ⊢ <;> dsimp only [s] <;> omega
        have hbad : (S.filter fun c ↦ c ∈ L u₁ ∩ L u₂).card ≤ T.card := by
          have hsub : (S.filter fun c ↦ c ∈ L u₁ ∩ L u₂) ⊆ (L u₁ ∩ L u₂) \ I := fun c hc ↦
            Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hc).2,
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hSR (Finset.mem_filter.mp hc).1)).1).2⟩
          calc (S.filter fun c ↦ c ∈ L u₁ ∩ L u₂).card
              ≤ ((L u₁ ∩ L u₂) \ I).card := Finset.card_le_card hsub
            _ = (L u₁ ∩ L u₂).card - i := by
                  rw [Finset.card_sdiff,
                    Finset.inter_eq_left.mpr (Finset.subset_inter (hI_sub u₁) (hI_sub u₂))]
            _ ≤ n - 2 - i := Nat.sub_le_sub_right hL12_card i
            _ = T.card := by omega
        calc ∑ c ∈ S, s c
            ≤ (∑ c ∈ S, ((W \ T).filter fun v ↦ c ∈ L v).card) +
                (S.filter fun c ↦ c ∈ L u₁ ∩ L u₂).card := by
                rw [Finset.card_filter, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
          _ ≤ (∑ c ∈ S, ((W \ T).filter fun v ↦ c ∈ L v).card) + i * T.card :=
                Nat.add_le_add_left (hbad.trans (Nat.le_mul_of_pos_left T.card (by omega))) _
          _ = i * T.card + ∑ c ∈ S, ((W \ T).filter fun v ↦ c ∈ L v).card := Nat.add_comm _ _
  obtain ⟨F₀, hF₀_HR, hF₀_degL, hF₀_degR⟩ := bipartite_supply_demand hHR_sub s (fun _ ↦ i) hcond
  have hF₀_H : F₀ ⊆ H := hF₀_HR.trans (Finset.filter_subset _ H)
  have hF₀_card : F₀.card = ∑ c ∈ R, s c := by
    have h1 := sum_degL_eq_card_filter F₀ R
    rw [Finset.filter_true_of_mem fun _ he ↦
      (Finset.mem_product.mp (hHR_sub (hF₀_HR he))).1] at h1
    rw [← h1]; exact Finset.sum_congr rfl hF₀_degL
  have hF₀_degL_all : ∀ c, degL F₀ c ≤ i := fun c ↦ by
    by_cases hc : c ∈ R
    · rw [hF₀_degL c hc]
      have hcs := Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1
      have : α c < n := card_filter_lt_of_not_common L hcs.1 hcs.2; dsimp only [s]; omega
    · have hempty : F₀.filter (fun e ↦ e.1 = c) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ he h1 ↦
          hc (h1 ▸ (Finset.mem_product.mp (hHR_sub (hF₀_HR he))).1)
      simp [degL, hempty]
  have hF₀_degR_all : ∀ v, degR F₀ v ≤ i := fun v ↦ by
    by_cases hv : v ∈ W
    · exact hF₀_degR v hv
    · have hempty : F₀.filter (fun e ↦ e.2 = v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ he h2 ↦
          hv (h2 ▸ (Finset.mem_product.mp (hHR_sub (hF₀_HR he))).2)
      simp [degR, hempty]
  -- Step C: augment `F₀` towards `F_full` to get `E ⊆ H` of size `i * (n - i - 1)`.
  obtain ⟨F_full, hFfull_H, hFfull_card, hFfull_L, hFfull_R⟩ := hex_full
  obtain ⟨E, hEH, hE_card, hE_L, hE_R⟩ :=
    augment_to_card hFfull_H (F_full.card - F₀.card) F₀ hF₀_H (by omega)
  -- Step D: fill remaining deficits on `W` from `I` via cyclic round-robin.
  let d : V → ℕ := fun v ↦ i - degR E v
  have hE_degR_le : ∀ v, degR E v ≤ i := fun v ↦
    (hE_R v).2.trans (max_le (hF₀_degR_all v) (hFfull_R v))
  have hE_degL_le : ∀ c, degL E c ≤ i := fun c ↦
    (hE_L c).2.trans (max_le (hF₀_degL_all c) (hFfull_L c))
  have hd_sum : ∑ v ∈ W, d v = i * (i - 1) := by
    have hsumR : ∑ v ∈ W, degR E v = E.card := by
      rw [sum_degR_eq_card_filter]; congr 1
      exact Finset.filter_true_of_mem fun _ he ↦ (Finset.mem_product.mp (hH_sub (hEH he))).2
    have hadd : (∑ v ∈ W, d v) + (∑ v ∈ W, degR E v) = ∑ _v ∈ W, i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hE_degR_le v)
    rw [hsumR, hE_card, hFfull_card, Finset.sum_const, hW_card, smul_eq_mul] at hadd
    have : (n - 2) * i = i * (i - 1) + i * (n - i - 1) := by
      rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
    omega
  obtain ⟨J, hJ_prop, hJ_cov⟩ :=
    exists_cyclic_fill (i := i) hi1 rfl d (fun _ _ ↦ Nat.sub_le i _) hd_sum
  let E_at : V → Finset ℕ := fun v ↦ (E.filter fun e ↦ e.2 = v).image Prod.fst
  have hEat_card : ∀ v, (E_at v).card = degR E v := fun v ↦
    Finset.card_image_of_injOn fun _ he₁ _ he₂ h1 ↦
      Prod.ext h1 ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
  have hEat_sub : ∀ v, E_at v ⊆ L v \ I := fun v c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
    obtain ⟨heE, rfl⟩ := Finset.mem_filter.mp he
    have heH := Finset.mem_filter.mp (hEH heE)
    exact Finset.mem_sdiff.mpr ⟨heH.2, (Finset.mem_sdiff.mp (Finset.mem_product.mp heH.1).1).2⟩
  let L₁ : V → Finset ℕ := fun v ↦ if v ∈ W then E_at v ∪ J v else I
  have hu₁_notW : u₁ ∉ W := by simp [W]
  have hu₂_notW : u₂ ∉ W := by simp [W]
  have hnotW_iff : ∀ v : V, v ∉ W ↔ v = u₁ ∨ v = u₂ := fun v ↦ by
    simp only [W, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not]; tauto
  have hdeg_notI : ∀ c, c ∉ I → (Finset.univ.filter fun v ↦ c ∈ L₁ v).card = degL E c :=
    fun c hcI ↦ by
      have hset : (E.filter fun e ↦ e.1 = c) =
          (Finset.univ.filter fun v ↦ c ∈ L₁ v).image fun v ↦ (c, v) := by
        ext ⟨c', v⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨heE, rfl⟩
          have hvW : v ∈ W := (Finset.mem_product.mp (hH_sub (hEH heE))).2
          refine ⟨v, ?_, rfl, rfl⟩
          simp only [L₁, hvW, ↓reduceIte, Finset.mem_union]
          exact Or.inl (Finset.mem_image.mpr ⟨(c', v), Finset.mem_filter.mpr ⟨heE, rfl⟩, rfl⟩)
        · rintro ⟨w, hwL₁, rfl, rfl⟩
          by_cases hw : w ∈ W
          · simp only [L₁, hw, ↓reduceIte, Finset.mem_union] at hwL₁
            rcases hwL₁ with hE' | hJ'
            · rcases Finset.mem_image.mp hE' with ⟨e, he, rfl⟩
              obtain ⟨heE, rfl⟩ := Finset.mem_filter.mp he; exact ⟨heE, rfl⟩
            · exact absurd ((hJ_prop w hw).1 hJ') hcI
          · simp only [L₁, hw, ↓reduceIte] at hwL₁; exact absurd hwL₁ hcI
      dsimp only [degL]
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  refine ⟨L₁, fun v ↦ ⟨?_, ?_⟩, by simp [L₁, hu₁_notW], by simp [L₁, hu₂_notW], ?_,
    fun c hcI ↦ (hdeg_notI c hcI).symm ▸ hE_degL_le c, fun c hcR ↦ ?_⟩
  · by_cases hv : v ∈ W
    · simp only [L₁, hv, ↓reduceIte]
      exact Finset.union_subset ((hEat_sub v).trans Finset.sdiff_subset)
        ((hJ_prop v hv).1.trans (hI_sub v))
    · simp only [L₁, hv, ↓reduceIte]; exact hI_sub v
  · by_cases hv : v ∈ W
    · simp only [L₁, hv, ↓reduceIte]
      have hdisj : Disjoint (E_at v) (J v) := Finset.disjoint_left.mpr fun _ hc1 hc2 ↦
        (Finset.mem_sdiff.mp (hEat_sub v hc1)).2 ((hJ_prop v hv).1 hc2)
      rw [Finset.card_union_of_disjoint hdisj, hEat_card v, (hJ_prop v hv).2]
      exact Nat.add_sub_of_le (hE_degR_le v)
    · simp only [L₁, hv, ↓reduceIte]; rfl
  · intro c hcI
    have hsplit : (Finset.univ.filter fun v ↦ c ∈ L₁ v) =
        (W.filter fun v ↦ c ∈ J v) ∪ {u₁, u₂} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hv : v ∈ W
      · have hne12 : ¬ (v = u₁ ∨ v = u₂) := (hnotW_iff v).not.mp (not_not.mpr hv)
        have hnotE : c ∉ E_at v := fun h ↦ (Finset.mem_sdiff.mp (hEat_sub v h)).2 hcI
        simp only [L₁, hv, ↓reduceIte, Finset.mem_union, hnotE, false_or, true_and]; tauto
      · have h12 := (hnotW_iff v).mp hv
        simp only [L₁, hv, ↓reduceIte, hcI, false_and, false_or]
        exact ⟨fun _ ↦ h12, fun _ ↦ trivial⟩
    have hdisj : Disjoint (W.filter fun v ↦ c ∈ J v) {u₁, u₂} :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
        have hvW := (Finset.mem_filter.mp hv1).1
        rcases Finset.mem_insert.mp hv2 with rfl | hv2'
        · exact hu₁_notW hvW
        · rw [Finset.mem_singleton.mp hv2'] at hvW; exact hu₂_notW hvW
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hJ_cov c hcI, Finset.card_pair hne]; omega
  · rw [hdeg_notI c (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcR).1).2]
    change s c ≤ degL E c; rw [← hF₀_degL c hcR]; exact (hE_L c).1

/-- Helper: given `L₁` with `L₁ u₁ = L₁ u₂` and an `L₁`-packing of `K_{V \ {u₂}}`, extend to a
proper `L₁`-packing of `K_n^- = ⊤.deleteEdges {s(u₁, u₂)}`. -/
private lemma hasProperListPacking_deleteEdge_of_eq [Fintype V] [DecidableEq V]
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1)
    {L : V → Finset ℕ} (hcard : ∀ v, (L v).card = k) (heq : L u₁ = L u₂)
    (hmult : ∀ c, ((Finset.univ.erase u₂).filter fun v ↦ c ∈ L v).card ≤ k) :
    HasProperListPacking ((⊤ : SimpleGraph V).deleteEdges {s(u₁, u₂)}) L k := by
  classical
  let V' := {v : V // v ≠ u₂}
  have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
    have : Fintype.card V' = (Finset.univ.erase u₂).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ v.1⟩⟩
          invFun := fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ u₂), Finset.card_univ]
  have hmult' : ∀ c, (Finset.univ.filter fun v : V' ↦ c ∈ L v.1).card ≤ k := fun c ↦ by
    have hEq : (Finset.univ.filter fun v : V' ↦ c ∈ L v.1).card =
        ((Finset.univ.erase u₂).filter fun v ↦ c ∈ L v).card :=
      Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ v.1⟩, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ let ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
          ⟨⟨v, (Finset.mem_erase.mp hv1).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩, rfl⟩)
    rw [hEq]; exact hmult c
  obtain ⟨c', hc'_col, hc'_inj⟩ := hasProperListPacking_elim
    (lem_Kn (V := V') hk1 (by omega) (fun v ↦ L v.1) (fun v ↦ hcard v.1) hmult')
  let proj : V → V' := fun v ↦ if h : v = u₂ then ⟨u₁, hne⟩ else ⟨v, h⟩
  refine hasProperListPacking_mk (fun j v ↦ c' j (proj v))
    (fun j ↦ ⟨fun v ↦ ?_, fun x y hxy ↦ ?_⟩) (fun v _ _ hij ↦ hc'_inj (proj v) hij)
  · by_cases hv : v = u₂
    · subst hv; simp only [proj, ↓reduceDIte]; rw [← heq]; exact (hc'_col j).1 ⟨u₁, hne⟩
    · simp only [proj, hv, ↓reduceDIte]; exact (hc'_col j).1 ⟨v, hv⟩
  · obtain ⟨hxy_top, hnot_del⟩ := SimpleGraph.deleteEdges_adj.mp hxy
    refine (hc'_col j).2 fun hpeq ↦ ?_
    by_cases hx : x = u₂ <;> by_cases hy : y = u₂
    · exact hxy_top (hx.trans hy.symm)
    · simp only [proj, hx, hy, ↓reduceDIte] at hpeq
      have h1 : u₁ = y := congrArg Subtype.val hpeq
      subst hx h1; exact hnot_del (Set.mem_singleton_iff.mpr Sym2.eq_swap)
    · simp only [proj, hx, hy, ↓reduceDIte] at hpeq
      have h1 : x = u₁ := congrArg Subtype.val hpeq
      subst hy h1; exact hnot_del (Set.mem_singleton_iff.mpr rfl)
    · simp only [proj, hx, hy, ↓reduceDIte] at hpeq
      exact hxy_top (congrArg Subtype.val hpeq)

/-- Removing any edge from `K_n` (`n ≥ 3`) yields an `(n - 1)`-list-packable graph. -/
theorem isListPackable_deleteEdge_top [Fintype V] (hV : 3 ≤ Fintype.card V)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    IsListPackable ((⊤ : SimpleGraph V).deleteEdges {s(u₁, u₂)}) (Fintype.card V - 1) := by
  classical
  have : Nonempty V := ⟨u₁⟩
  rw [isListPackable_iff]; intro L hL
  set n := Fintype.card V
  by_cases hLeq : L u₁ = L u₂
  · exact hasProperListPacking_deleteEdge_of_eq hne (by omega) le_rfl hL hLeq fun _ ↦
      (Finset.card_filter_le _ _).trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u₂), Finset.card_univ])
  · let I := (Finset.univ.biUnion L).filter fun c ↦ ∀ v, c ∈ L v
    by_cases hIempty : I.card = 0
    · have hmult : ∀ c, (Finset.univ.filter fun v ↦ c ∈ L v).card ≤ n - 1 := fun c ↦ by
        by_contra hgt; push Not at hgt
        have hall : ∀ v : V, c ∈ L v := fun v ↦ by
          have hfeq := Finset.eq_of_subset_of_card_le (Finset.subset_univ
            (Finset.univ.filter fun v ↦ c ∈ L v)) (by rw [Finset.card_univ]; omega)
          have hv : v ∈ Finset.univ.filter fun v ↦ c ∈ L v := hfeq.symm ▸ Finset.mem_univ v
          exact (Finset.mem_filter.mp hv).2
        have hpos : 0 < I.card := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_univ u₁, hall u₁⟩, hall⟩⟩
        omega
      exact (lem_Kn (by omega) (by omega) L hL hmult).mono_graph (SimpleGraph.deleteEdges_le _)
    · have hi1 : 1 ≤ I.card := by omega
      obtain ⟨L₁, hL₁_sub, hL₁u₁, hL₁u₂, hL₁_I, hL₁_notI, hL₁_R⟩ :=
        clm_KnMinus_part3 hV hne L hL hLeq hi1
      set i := I.card
      have hi_lt : i < n - 1 := by
        have hIsub1 : I ⊆ L u₁ := fun c hc ↦ (Finset.mem_filter.mp hc).2 u₁
        have hIsub2 : I ⊆ L u₂ := fun c hc ↦ (Finset.mem_filter.mp hc).2 u₂
        have hle : i ≤ n - 1 := (Finset.card_le_card hIsub1).trans (hL u₁).le
        by_contra hge
        have heq1 : I = L u₁ := Finset.eq_of_subset_of_card_le hIsub1 (by rw [hL u₁]; omega)
        have heq2 : I = L u₂ := Finset.eq_of_subset_of_card_le hIsub2 (by rw [hL u₂]; omega)
        exact hLeq (heq1.symm.trans heq2)
      -- Packing 1: `L₁`-packing of `K_n^-` of size `i`.
      have hmult₁ : ∀ c, ((Finset.univ.erase u₂).filter fun v ↦ c ∈ L₁ v).card ≤ i := fun c ↦ by
        by_cases hcI : c ∈ I
        · have hu₂_in : u₂ ∈ Finset.univ.filter fun v ↦ c ∈ L₁ v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, hL₁u₂.symm ▸ hcI⟩
          have hEq : ((Finset.univ.erase u₂).filter fun v ↦ c ∈ L₁ v) =
              (Finset.univ.filter fun v ↦ c ∈ L₁ v).erase u₂ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
          rw [hEq, Finset.card_erase_of_mem hu₂_in, hL₁_I c hcI]; omega
        · exact (Finset.card_le_card fun v hv ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans
            (hL₁_notI c hcI)
      obtain ⟨c₁, hc₁_col, hc₁_inj⟩ := hasProperListPacking_elim
        (hasProperListPacking_deleteEdge_of_eq hne hi1 (by omega)
          (fun v ↦ (hL₁_sub v).2) (hL₁u₁.trans hL₁u₂.symm) hmult₁)
      -- Packing 2: `(L \ L₁)`-packing of `K_n` (hence `K_n^-`) of size `n - i - 1`.
      let L₂ : V → Finset ℕ := fun v ↦ L v \ L₁ v
      have hL₂_card : ∀ v, (L₂ v).card = n - i - 1 := fun v ↦ by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hL₁_sub v).1, hL v, (hL₁_sub v).2]; omega
      have hmult₂ : ∀ c, (Finset.univ.filter fun v ↦ c ∈ L₂ v).card ≤ n - i - 1 := fun c ↦ by
        have hdecomp : (Finset.univ.filter fun v ↦ c ∈ L₂ v).card +
            (Finset.univ.filter fun v ↦ c ∈ L₁ v).card =
            (Finset.univ.filter fun v ↦ c ∈ L v).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).2 (Finset.mem_filter.mp h2).2)]
          congr 1; ext v
          simp only [L₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff]
          exact ⟨fun h ↦ h.elim And.left ((hL₁_sub v).1 ·),
            fun h ↦ by by_cases h1 : c ∈ L₁ v <;> tauto⟩
        by_cases hcI : c ∈ I
        · have htot : (Finset.univ.filter fun v ↦ c ∈ L v).card = n := by
            rw [Finset.filter_true_of_mem fun v _ ↦ (Finset.mem_filter.mp hcI).2 v,
              Finset.card_univ]
          have := hL₁_I c hcI; omega
        · by_cases hrich : n - i - 1 < (Finset.univ.filter fun v ↦ c ∈ L v).card
          · obtain ⟨v, hv⟩ := Finset.card_pos.mp
              (by omega : 0 < (Finset.univ.filter fun v ↦ c ∈ L v).card)
            have hcR : c ∈ (Finset.univ.biUnion L \ I).filter
                fun c ↦ n - i - 1 < (Finset.univ.filter fun v ↦ c ∈ L v).card :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩, hcI⟩,
                hrich⟩
            have h1 := hL₁_R c hcR; dsimp only at h1; omega
          · omega
      obtain ⟨c₂, hc₂_col, hc₂_inj⟩ := hasProperListPacking_elim
        ((lem_Kn (by omega) (by omega) L₂ hL₂_card hmult₂).mono_graph
          (SimpleGraph.deleteEdges_le _))
      -- Combine `c₁` and `c₂` into a proper `L`-packing of size `n - 1`.
      let c : Fin (n - 1) → V → ℕ := fun j v ↦
        if h : j.1 < i then c₁ ⟨j.1, h⟩ v else c₂ ⟨j.1 - i, by omega⟩ v
      refine hasProperListPacking_mk c (fun j ↦ ?_) (fun v j₁ j₂ hj ↦ ?_)
      · by_cases h : j.1 < i
        · simp only [c, h, ↓reduceDIte]
          exact ⟨fun v ↦ (hL₁_sub v).1 ((hc₁_col ⟨j.1, h⟩).1 v), (hc₁_col ⟨j.1, h⟩).2⟩
        · simp only [c, h, ↓reduceDIte]
          exact ⟨fun v ↦ (Finset.mem_sdiff.mp ((hc₂_col ⟨j.1 - i, by omega⟩).1 v)).1,
            (hc₂_col ⟨j.1 - i, by omega⟩).2⟩
      · by_cases h1 : j₁.1 < i <;> by_cases h2 : j₂.1 < i
        · simp only [c, h1, h2, ↓reduceDIte] at hj
          exact Fin.ext (Fin.mk.inj (hc₁_inj v hj))
        · simp only [c, h1, h2, ↓reduceDIte] at hj
          exact absurd (hj ▸ (hc₁_col ⟨j₁.1, h1⟩).1 v)
            (Finset.mem_sdiff.mp ((hc₂_col ⟨j₂.1 - i, by omega⟩).1 v)).2
        · simp only [c, h1, h2, ↓reduceDIte] at hj
          exact absurd (hj.symm ▸ (hc₁_col ⟨j₂.1, h2⟩).1 v)
            (Finset.mem_sdiff.mp ((hc₂_col ⟨j₁.1 - i, by omega⟩).1 v)).2
        · simp only [c, h1, h2, ↓reduceDIte] at hj
          have hval : j₁.1 - i = j₂.1 - i := congrArg Fin.val (hc₂_inj v hj)
          exact Fin.ext (by omega)

/-- **Theorem `thm:n` (upper bound)** (`listpack.tex:162-164`): `χ_ℓ⋆(G) ≤ n` for every graph `G`
on `n` vertices. -/
theorem thm_n_le [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    listPackingNumber G ≤ Fintype.card V := by
  have hex : ∃ k : ℕ, 0 < k ∧ IsListPackable (⊤ : SimpleGraph V) k :=
    ⟨Fintype.card V, Fintype.card_pos, isListPackable_top Fintype.card_pos⟩
  exact (listPackingNumber_mono_graph_of_exists le_top hex).trans listPackingNumber_top.le

/-- **Theorem `thm:n` (equality characterization)** (`listpack.tex:162-164`): for a nonempty finite
graph `G` on `n` vertices, `χ_ℓ⋆(G) = n` if and only if `G = K_n`. -/
theorem thm_n_eq_iff [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    listPackingNumber G = Fintype.card V ↔ G = ⊤ := by
  classical
  refine ⟨fun heq ↦ by_contra fun hne_top ↦ ?_, fun h ↦ h ▸ listPackingNumber_top⟩
  have hex_nonadj : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ := by
    by_contra hall; push Not at hall
    apply hne_top; ext u v; simp only [SimpleGraph.top_adj]; exact ⟨fun h ↦ h.ne, hall u v⟩
  obtain ⟨u₁, u₂, hne, hnotadj⟩ := hex_nonadj
  have hle_del : G ≤ (⊤ : SimpleGraph V).deleteEdges {s(u₁, u₂)} := fun _ _ hxy ↦
    SimpleGraph.deleteEdges_adj.mpr ⟨hxy.ne, fun hmem ↦ by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnotadj hxy
      · exact hnotadj hxy.symm⟩
  have hcard_ge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₁, u₂, hne⟩
  by_cases hcard3 : 3 ≤ Fintype.card V
  · have := listPackingNumber_le_of_isListPackable (by omega)
      ((isListPackable_deleteEdge_top hcard3 hne).mono_graph hle_del)
    omega
  · have hbot : G = ⊥ := by
      ext x y; simp only [SimpleGraph.bot_adj, iff_false]; intro hxy
      have hsub : ({u₁, u₂} : Finset V) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne]; omega)
      have hx : x ∈ ({u₁, u₂} : Finset V) := hsub.symm ▸ Finset.mem_univ x
      have hy : y ∈ ({u₁, u₂} : Finset V) := hsub.symm ▸ Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hxy
      · exact hnotadj hxy
      · exact hnotadj hxy.symm
      · exact G.loopless.irrefl _ hxy
    have hpack1 : IsListPackable G 1 := by
      subst hbot; rw [isListPackable_iff]; intro L hL
      choose f hf using fun v : V ↦ Finset.card_pos.mp (by rw [hL v]; omega)
      exact hasProperListPacking_mk (fun _ ↦ f) (fun _ ↦ ⟨hf, fun _ _ h ↦ h.elim⟩)
        (fun _ i j _ ↦ Subsingleton.elim i j)
    have := listPackingNumber_le_of_isListPackable Nat.one_pos hpack1; omega

end AlmostCompleteGraph

section CycleFourSeparation

/-- The `4`-cycle `cycleGraph 4` is not `2`-list-packable, witnessed by the cyclic lists
`{1, 2}, {1, 2}, {1, 3}, {2, 3}` (`listpack.tex:152-153`). -/
theorem not_isListPackable_two_cycleGraph_four : ¬ IsListPackable (cycleGraph 4) 2 := by
  intro hpack
  let L : Fin 4 → Finset ℕ := ![{1, 2}, {1, 2}, {1, 3}, {2, 3}]
  have hL : ∀ v : Fin 4, (L v).card = 2 := by decide
  obtain ⟨c, hc_col, hc_inj⟩ := hasProperListPacking_elim ((isListPackable_iff.mp hpack) L hL)
  have hmem0 : ∀ i : Fin 2, c i 0 = 1 ∨ c i 0 = 2 := fun i ↦ by simpa [L] using (hc_col i).1 0
  obtain ⟨i, hi0⟩ : ∃ i : Fin 2, c i 0 = 2 := by
    rcases hmem0 0 with h0 | h0
    · rcases hmem0 1 with h1 | h1
      · exact absurd (hc_inj 0 (h0.trans h1.symm)) (by decide)
      · exact ⟨1, h1⟩
    · exact ⟨0, h0⟩
  have hi1 : c i 1 = 1 := by
    have : c i 1 = 1 ∨ c i 1 = 2 := by simpa [L] using (hc_col i).1 1
    have : c i 0 ≠ c i 1 := (hc_col i).2 (by decide); omega
  have hi2 : c i 2 = 3 := by
    have : c i 2 = 1 ∨ c i 2 = 3 := by simpa [L] using (hc_col i).1 2
    have : c i 1 ≠ c i 2 := (hc_col i).2 (by decide); omega
  have hi3 : c i 3 = 2 := by
    have : c i 3 = 2 ∨ c i 3 = 3 := by simpa [L] using (hc_col i).1 3
    have : c i 2 ≠ c i 3 := (hc_col i).2 (by decide); omega
  exact (hc_col i).2 (by decide : (cycleGraph 4).Adj 3 0) (hi3.trans hi0.symm)

/-- The list packing number of the `4`-cycle equals `3` (`listpack.tex:152-153`). -/
theorem listPackingNumber_cycleGraph_four : listPackingNumber (cycleGraph 4) = 3 := by
  have hex : ∃ k : ℕ, 0 < k ∧ IsListPackable (cycleGraph 4) k :=
    ⟨4, by omega, (isListPackable_top (V := Fin 4) (by simp)).mono_graph le_top⟩
  have hle4 : listPackingNumber (cycleGraph 4) ≤ 4 := by simpa using thm_n_le (cycleGraph 4)
  have hne4 : listPackingNumber (cycleGraph 4) ≠ 4 := fun h ↦ by
    have htop : cycleGraph 4 = ⊤ := (thm_n_eq_iff (cycleGraph 4)).mp (by simpa using h)
    exact absurd (by rw [htop]; decide : (cycleGraph 4).Adj 0 2) (by decide)
  have hge2 : 2 ≤ listPackingNumber (cycleGraph 4) := by
    rw [← SimpleGraph.listChromaticNumber_cycleGraph_four]
    exact listChromaticNumber_le_listPackingNumber_of_exists hex
  have hne2 : listPackingNumber (cycleGraph 4) ≠ 2 := fun h ↦
    not_isListPackable_two_cycleGraph_four (h ▸ isListPackable_listPackingNumber_of_exists hex)
  omega

/-- Strict separation `χ_ℓ(C₄) < χ_ℓ⋆(C₄)` (`listpack.tex:152-153`). -/
theorem listChromaticNumber_lt_listPackingNumber_cycleGraph_four :
    (cycleGraph 4).listChromaticNumber < listPackingNumber (cycleGraph 4) := by
  rw [SimpleGraph.listChromaticNumber_cycleGraph_four, listPackingNumber_cycleGraph_four]; omega

/-- Consequence for Conjecture `conj:main` (`listpack.tex:153`): any universal constant `C` with
`χ_ℓ⋆(G) ≤ C · χ_ℓ(G)` for all finite graphs `G` must satisfy `3 / 2 ≤ C`. -/
theorem ratio_lower_bound_of_cycleGraph_four {C : ℝ}
    (hC : ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      (listPackingNumber G : ℝ) ≤ C * (G.listChromaticNumber : ℝ)) :
    (3 : ℝ) / 2 ≤ C := by
  have h := hC (Fin 4) (cycleGraph 4)
  rw [listPackingNumber_cycleGraph_four, SimpleGraph.listChromaticNumber_cycleGraph_four] at h
  norm_num at h; linarith

end CycleFourSeparation

end Papers.arxiv_2110_05230
