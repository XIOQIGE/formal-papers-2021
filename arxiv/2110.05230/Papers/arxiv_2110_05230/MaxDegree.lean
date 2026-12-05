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
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Maximum-Degree Bounds for List and Correspondence Packing

This module formalizes the maximum-degree bounds for correspondence (DP) packing and list
packing using standard Lean axioms via the Aharoni–Berger–Ziv recolouring argument:

- `χ_c⋆(G) ≤ 1 + Δ(G) + χ_c(G)` for every finite graph `G`.
- `χ_ℓ⋆(G) ≤ 1 + Δ(G) + χ_ℓ(G)` for every finite graph `G`.
-/

public section

namespace Papers.arxiv_2110_05230

open SimpleGraph Finset

section MaxDegree

variable {V : Type*}

/-- A partial `k`-fold correspondence packing of `C`: a partial proper `k`-colouring of
`C.graph` that is injective on every fiber. -/
private structure PartialDPPacking {G : SimpleGraph V} {k : ℕ} (C : G.DPCover (fun _ ↦ k)) where
  val : V → Fin k → Option (Fin k)
  proper : ∀ ⦃u v : V⦄ ⦃a b r : Fin k⦄,
    C.graph.Adj ⟨u, a⟩ ⟨v, b⟩ → val u a = some r → val v b ≠ some r
  fiber_inj : ∀ (v : V) ⦃a b r : Fin k⦄,
    val v a = some r → val v b = some r → a = b

/-- Core Aharoni–Berger–Ziv recolouring lemma: if every family of `m`-element fiber subsets of a
`k`-fold cover `C` (`k ≥ 1 + Δ(G) + m`) admits an independent transversal, then `C` admits a
full `k`-fold correspondence packing. -/
private lemma hasProperDPPacking_of_exists_transversal
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hk : 1 + G.maxDegree + m ≤ k) (C : G.DPCover (fun _ ↦ k))
    (htrans : ∀ S : V → Finset (Fin k), (∀ v : V, m ≤ (S v).card) →
      ∃ t : V → Fin k, (∀ v : V, t v ∈ S v) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ¬ C.graph.Adj ⟨u, t u⟩ ⟨v, t v⟩) :
    HasProperDPPacking C := by
  classical
  let weight : PartialDPPacking C → ℕ := fun α ↦
    ∑ v : V, #(Finset.univ.filter fun a : Fin k ↦ (α.val v a).isSome)
  have hweight_le : ∀ α : PartialDPPacking C, weight α ≤ Fintype.card V * k := by
    intro α
    calc weight α ≤ ∑ _v : V, k :=
          Finset.sum_le_sum fun v _ ↦ by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k))
              (fun a ↦ (α.val v a).isSome)
      _ = Fintype.card V * k := by simp
  let sizes : Finset ℕ :=
    (Finset.range (Fintype.card V * k + 1)).filter fun s ↦
      ∃ α : PartialDPPacking C, weight α = s
  have hsizes_ne : sizes.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
    refine ⟨{ val := fun _ _ ↦ none
              proper := fun _ _ _ _ _ _ h ↦ by cases h
              fiber_inj := fun _ _ _ _ h _ ↦ by cases h }, ?_⟩
    simp [weight]
  obtain ⟨α, hα_eq⟩ := (Finset.mem_filter.mp (sizes.max'_mem hsizes_ne)).2
  have hα_max : ∀ β : PartialDPPacking C, weight β ≤ weight α := by
    intro β
    rw [hα_eq]
    exact Finset.le_max' sizes (weight β)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hweight_le β)), ⟨β, rfl⟩⟩)
  by_cases hfull : ∀ (v : V) (a : Fin k), (α.val v a).isSome
  · let e : ∀ v : V, Equiv.Perm (Fin k) := fun v ↦
      Equiv.ofBijective (fun a ↦ (α.val v a).get (hfull v a))
        ((Finite.injective_iff_bijective).mp fun a b hEq ↦ by
          have ha : α.val v a = some ((α.val v a).get (hfull v a)) :=
            (Option.some_get (hfull v a)).symm
          have hb : α.val v b = some ((α.val v a).get (hfull v a)) := by
            rw [hEq]; exact (Option.some_get (hfull v b)).symm
          exact α.fiber_inj v ha hb)
    rw [hasProperDPPacking_iff]
    refine ⟨fun r v ↦ (e v).symm r, isProperDPPacking_iff.mpr ⟨?_, ?_⟩⟩
    · intro r u v _ hadj
      have hu : α.val u ((e u).symm r) = some r := by
        have hget : (α.val u ((e u).symm r)).get (hfull u ((e u).symm r)) = r :=
          (e u).apply_symm_apply r
        conv_rhs => rw [← hget]
        exact (Option.some_get (hfull u ((e u).symm r))).symm
      have hv : α.val v ((e v).symm r) = some r := by
        have hget : (α.val v ((e v).symm r)).get (hfull v ((e v).symm r)) = r :=
          (e v).apply_symm_apply r
        conv_rhs => rw [← hget]
        exact (Option.some_get (hfull v ((e v).symm r))).symm
      exact α.proper hadj hu hv
    · intro v r₁ r₂ hEq
      exact (e v).symm.injective hEq
  · push Not at hfull
    obtain ⟨v₁, a₁, hnone_isSome⟩ := hfull
    have hnone : α.val v₁ a₁ = none := Option.not_isSome_iff_eq_none.mp hnone_isSome
    let used : Finset (Fin k) :=
      (Finset.univ.erase a₁).biUnion fun a ↦ (α.val v₁ a).toFinset
    have hused_lt : used.card < k := by
      have hcard_le : used.card ≤ #(Finset.univ.erase a₁) := by
        calc used.card ≤ ∑ a ∈ Finset.univ.erase a₁, #(α.val v₁ a).toFinset :=
              Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ Finset.univ.erase a₁, 1 :=
              Finset.sum_le_sum fun a _ ↦ by
                cases α.val v₁ a <;> simp
          _ = #(Finset.univ.erase a₁) := by simp
      have her : #(Finset.univ.erase a₁) = k - 1 := by simp
      omega
    have hred_ex : ∃ red : Fin k, red ∉ used := by
      by_contra hall
      push Not at hall
      have huniv : Finset.univ ⊆ used := fun r _ ↦ hall r
      have hle := Finset.card_le_card huniv
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨red, hred_not_used⟩ := hred_ex
    have hno_red_v₁ : ∀ a : Fin k, α.val v₁ a ≠ some red := by
      intro a hEq
      by_cases ha : a = a₁
      · subst ha; rw [hnone] at hEq; cases hEq
      · apply hred_not_used
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, ?_⟩
        simp [hEq]
    let L' : V → Finset (Fin k) := fun v ↦
      if h : ∃ ar : Fin k, α.val v ar = some red then
        Finset.univ.filter fun a ↦
          ∀ (r : Fin k), α.val v a = some r →
            ∀ (u : V) (b : Fin k), C.graph.Adj ⟨v, h.choose⟩ ⟨u, b⟩ → α.val u b ≠ some r
      else
        Finset.univ
    have hL'_card : ∀ v : V, 1 + m ≤ (L' v).card := by
      intro v
      dsimp only [L']
      split_ifs with h
      · set ar := h.choose
        let bad : Finset (Fin k) := Finset.univ.filter fun a ↦
          ¬ (∀ (r : Fin k), α.val v a = some r →
            ∀ (u : V) (b : Fin k), C.graph.Adj ⟨v, ar⟩ ⟨u, b⟩ → α.val u b ≠ some r)
        have hbad_ex : ∀ a : bad, ∃ (r : Fin k) (u : V) (b : Fin k),
            α.val v a.1 = some r ∧ C.graph.Adj ⟨v, ar⟩ ⟨u, b⟩ ∧ α.val u b = some r := by
          intro ⟨a, ha⟩
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          push Not at ha
          rcases ha with ⟨r, hr, u, b, hadj, hub⟩
          exact ⟨r, u, b, hr, hadj, hub⟩
        choose rOf uOf bOf hrOf hAdjOf hubOf using hbad_ex
        have hu_mem : ∀ a : bad, uOf a ∈ G.neighborFinset v := by
          intro a
          rw [SimpleGraph.mem_neighborFinset]
          by_contra hnot
          exact C.not_adj_of_not_adj ar (bOf a) hnot (hAdjOf a)
        have hu_inj : Function.Injective uOf := by
          intro a b hEq
          have hGadj : G.Adj v (uOf a) :=
            (SimpleGraph.mem_neighborFinset G v (uOf a)).mp (hu_mem a)
          have hAdj_b : C.graph.Adj ⟨v, ar⟩ ⟨uOf a, bOf b⟩ := by
            rw [hEq]; exact hAdjOf b
          have hbEq : bOf a = bOf b :=
            C.adj_unique_right hGadj ar (bOf a) (bOf b) (hAdjOf a) hAdj_b
          have hrEq : some (rOf a) = some (rOf b) := by
            calc some (rOf a) = α.val (uOf a) (bOf a) := (hubOf a).symm
              _ = α.val (uOf b) (bOf b) := by rw [hEq, hbEq]
              _ = some (rOf b) := hubOf b
          have hr : rOf a = rOf b := Option.some.inj hrEq
          exact Subtype.ext (α.fiber_inj v (hrOf a) (hr ▸ hrOf b))
        have hbad_le : bad.card ≤ G.maxDegree := by
          have h1 : bad.card ≤ (G.neighborFinset v).card := by
            have hle := Fintype.card_le_of_injective
              (fun a : bad ↦ (⟨uOf a, hu_mem a⟩ : G.neighborFinset v))
              (fun a b h ↦ hu_inj (congrArg Subtype.val h))
            simpa only [Fintype.card_coe] using hle
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
          exact le_trans h1 (G.degree_le_maxDegree v)
        have hsum :
            #(Finset.univ.filter fun a ↦
              ∀ (r : Fin k), α.val v a = some r →
                ∀ (u : V) (b : Fin k), C.graph.Adj ⟨v, ar⟩ ⟨u, b⟩ → α.val u b ≠ some r) +
              bad.card = k := by
          simpa [bad] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin k)))
            (p := fun a ↦ ∀ (r : Fin k), α.val v a = some r →
              ∀ (u : V) (b : Fin k), C.graph.Adj ⟨v, ar⟩ ⟨u, b⟩ → α.val u b ≠ some r)
        omega
      · simp only [Finset.card_univ, Fintype.card_fin]
        omega
    let L'' : V → Finset (Fin k) := fun v ↦
      (L' v).filter fun a ↦ ¬ C.graph.Adj ⟨v₁, a₁⟩ ⟨v, a⟩
    have hL''_card : ∀ v : V, m ≤ (L'' v).card := by
      intro v
      let excl : Finset (Fin k) := (L' v).filter fun a ↦ C.graph.Adj ⟨v₁, a₁⟩ ⟨v, a⟩
      have hexcl_le : excl.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have haAdj := (Finset.mem_filter.mp ha).2
        have hbAdj := (Finset.mem_filter.mp hb).2
        have hGadj : G.Adj v₁ v := by
          by_contra hnot
          exact C.not_adj_of_not_adj a₁ a hnot haAdj
        exact C.adj_unique_right hGadj a₁ a b haAdj hbAdj
      have hsum : excl.card + (L'' v).card = (L' v).card := by
        simpa [excl, L''] using Finset.card_filter_add_card_filter_not
          (s := L' v) (p := fun a ↦ C.graph.Adj ⟨v₁, a₁⟩ ⟨v, a⟩)
      have hL' := hL'_card v
      omega
    obtain ⟨t'', ht''_mem, ht''_ind⟩ := htrans L'' hL''_card
    let t' : V → Fin k := fun v ↦ if v = v₁ then a₁ else t'' v
    have ht'_v₁ : t' v₁ = a₁ := by simp [t']
    have ht'_mem : ∀ v : V, t' v ∈ L' v := by
      intro v
      by_cases hv : v = v₁
      · subst v
        have hno : ¬ ∃ ar : Fin k, α.val v₁ ar = some red := by
          rintro ⟨ar, har⟩; exact hno_red_v₁ ar har
        simp [L', hno]
      · simp only [t', hv, ↓reduceIte]
        exact (Finset.mem_filter.mp (ht''_mem v)).1
    have ht'_ind : ∀ ⦃u v : V⦄, G.Adj u v → ¬ C.graph.Adj ⟨u, t' u⟩ ⟨v, t' v⟩ := by
      intro u v huv
      by_cases hu : u = v₁ <;> by_cases hv : v = v₁
      · subst u; subst v; exact False.elim (G.loopless.irrefl v₁ huv)
      · subst u
        simp only [t', ↓reduceIte, hv]
        exact (Finset.mem_filter.mp (ht''_mem v)).2
      · subst v
        simp only [t', ↓reduceIte, hu]
        intro hadj
        exact (Finset.mem_filter.mp (ht''_mem u)).2 hadj.symm
      · simp only [t', hu, hv, ↓reduceIte]
        exact ht''_ind huv
    let βval : V → Fin k → Option (Fin k) := fun v a ↦
      if a = t' v then some red
      else if α.val v a = some red then α.val v (t' v)
      else α.val v a
    have hβ_eq_swap : ∀ (v : V) (ar : Fin k), α.val v ar = some red →
        ∀ a : Fin k, βval v a = α.val v (Equiv.swap ar (t' v) a) := by
      intro v ar har a
      dsimp only [βval]
      by_cases ha : a = t' v
      · subst ha; simp [Equiv.swap_apply_right, har]
      · by_cases har_a : a = ar
        · subst har_a; simp [ha, har, Equiv.swap_apply_left]
        · have hne_red : α.val v a ≠ some red := fun h ↦
            har_a (α.fiber_inj v h har)
          simp [ha, hne_red, Equiv.swap_apply_of_ne_of_ne har_a ha]
    have hβ_fiber_inj : ∀ (v : V) ⦃a b r : Fin k⦄,
        βval v a = some r → βval v b = some r → a = b := by
      intro v a b r ha hb
      by_cases hex : ∃ ar : Fin k, α.val v ar = some red
      · obtain ⟨ar, har⟩ := hex
        rw [hβ_eq_swap v ar har a] at ha
        rw [hβ_eq_swap v ar har b] at hb
        exact (Equiv.swap ar (t' v)).injective (α.fiber_inj v ha hb)
      · push Not at hex
        dsimp only [βval] at ha hb
        simp only [hex, ↓reduceIte] at ha hb
        split_ifs at ha hb with hat hbt hbt
        · exact hat.trans hbt.symm
        · exact False.elim (hex b (hb.trans ha.symm))
        · exact False.elim (hex a (ha.trans hb.symm))
        · exact α.fiber_inj v ha hb
    have hβ_proper : ∀ ⦃u v : V⦄ ⦃a b r : Fin k⦄,
        C.graph.Adj ⟨u, a⟩ ⟨v, b⟩ → βval u a = some r → βval v b ≠ some r := by
      intro u v a b r hadj ha hb
      have hGadj : G.Adj u v := by
        by_contra hnot
        exact C.not_adj_of_not_adj a b hnot hadj
      by_cases hr : r = red
      · subst hr
        have ha_eq : a = t' u := by
          by_contra hne
          dsimp only [βval] at ha
          simp only [hne, ↓reduceIte] at ha
          split_ifs at ha with hred_u
          · exact hne (α.fiber_inj u hred_u ha)
          · exact hred_u ha
        have hb_eq : b = t' v := by
          by_contra hne
          dsimp only [βval] at hb
          simp only [hne, ↓reduceIte] at hb
          split_ifs at hb with hred_v
          · exact hne (α.fiber_inj v hred_v hb)
          · exact hred_v hb
        subst ha_eq; subst hb_eq
        exact ht'_ind hGadj hadj
      · have ha_ne : a ≠ t' u := by
          intro hEq; subst hEq; simp [βval] at ha; exact hr ha.symm
        have hb_ne : b ≠ t' v := by
          intro hEq; subst hEq; simp [βval] at hb; exact hr hb.symm
        dsimp only [βval] at ha hb
        simp only [ha_ne, hb_ne, ↓reduceIte] at ha hb
        by_cases hau : α.val u a = some red <;> by_cases hbv : α.val v b = some red
        · exact α.proper hadj hau hbv
        · simp only [hau, hbv, ↓reduceIte] at ha hb
          have hex : ∃ ar : Fin k, α.val u ar = some red := ⟨a, hau⟩
          have hmem := ht'_mem u
          simp only [L', hex, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hch : hex.choose = a := α.fiber_inj u hex.choose_spec hau
          rw [hch] at hmem
          exact hmem r ha v b hadj hb
        · simp only [hau, hbv, ↓reduceIte] at ha hb
          have hex : ∃ ar : Fin k, α.val v ar = some red := ⟨b, hbv⟩
          have hmem := ht'_mem v
          simp only [L', hex, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hch : hex.choose = b := α.fiber_inj v hex.choose_spec hbv
          rw [hch] at hmem
          exact hmem r hb u a hadj.symm ha
        · simp only [hau, hbv, ↓reduceIte] at ha hb
          exact α.proper hadj ha hb
    let β : PartialDPPacking C := ⟨βval, hβ_proper, hβ_fiber_inj⟩
    have hfiber_le : ∀ v : V,
        #(Finset.univ.filter fun a : Fin k ↦ (α.val v a).isSome) ≤
          #(Finset.univ.filter fun a : Fin k ↦ (β.val v a).isSome) := by
      intro v
      by_cases hex : ∃ ar : Fin k, α.val v ar = some red
      · obtain ⟨ar, har⟩ := hex
        let σ := Equiv.swap ar (t' v)
        have hEq :
            #(Finset.univ.filter fun a : Fin k ↦ (β.val v a).isSome) =
              #(Finset.univ.filter fun a : Fin k ↦ (α.val v a).isSome) := by
          refine Finset.card_bij (fun a _ ↦ σ a) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            simpa [β, hβ_eq_swap v ar har a, σ] using ha
          · intro a₁ _ a₂ _ h; exact σ.injective h
          · intro b hb
            refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            dsimp only [β]
            rw [hβ_eq_swap v ar har (σ.symm b)]
            simpa [σ] using hb
        omega
      · push Not at hex
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        dsimp only [β, βval]
        split_ifs with hat hred
        · simp
        · exact False.elim (hex a hred)
        · exact ha
    have hfiber_lt :
        #(Finset.univ.filter fun a : Fin k ↦ (α.val v₁ a).isSome) <
          #(Finset.univ.filter fun a : Fin k ↦ (β.val v₁ a).isSome) := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        dsimp only [β, βval]
        split_ifs with hat hred
        · simp
        · exact False.elim (hno_red_v₁ a hred)
        · exact ha
      · intro hEq
        have ha₁_in : a₁ ∈ Finset.univ.filter fun a : Fin k ↦ (β.val v₁ a).isSome := by
          simp [β, βval, ht'_v₁]
        rw [← hEq] at ha₁_in
        simp [hnone] at ha₁_in
    have hlt : weight α < weight β :=
      Finset.sum_lt_sum (fun v _ ↦ hfiber_le v) ⟨v₁, Finset.mem_univ v₁, hfiber_lt⟩
    exact absurd (hα_max β) (not_le.mpr hlt)

/-- Every finite graph `G` is `(1 + Δ(G) + χ_c(G))`-correspondence-packable. -/
theorem isDPPackable_one_add_maxDegree_add_dpChromaticNumber
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsDPPackable G (1 + G.maxDegree + G.dpChromaticNumber) := by
  classical
  rw [isDPPackable_iff]
  intro C
  apply hasProperDPPacking_of_exists_transversal le_rfl C
  intro S hS
  have hex : ∀ v : V, ∃ T : Finset (Fin (1 + G.maxDegree + G.dpChromaticNumber)),
      T ⊆ S v ∧ T.card = G.dpChromaticNumber :=
    fun v ↦ Finset.exists_subset_card_eq (hS v)
  choose T hTsub hTcard using hex
  let emb : ∀ v : V,
      Fin G.dpChromaticNumber ↪ Fin (1 + G.maxDegree + G.dpChromaticNumber) := fun v ↦
    ((Equiv.cast (congrArg Fin (hTcard v))).symm.trans (T v).equivFin.symm).toEmbedding.trans
      (Function.Embedding.subtype _)
  have hdp := SimpleGraph.isDPColorable_dpChromaticNumber G
  rw [SimpleGraph.isDPColorable_iff] at hdp
  obtain ⟨t₀, ht₀⟩ :=
    (SimpleGraph.DPCover.hasTransversal_iff).mp (hdp (C.embedFiber emb))
  refine ⟨fun v ↦ emb v (t₀ v), fun v ↦ ?_, fun u v huv hadj ↦ ?_⟩
  · exact hTsub v
      ((Equiv.cast (congrArg Fin (hTcard v))).symm.trans (T v).equivFin.symm (t₀ v)).2
  · exact ht₀ huv ((SimpleGraph.DPCover.embedFiber_graph_adj C emb).mpr hadj)

/-- Maximum-degree bound for correspondence packing: `χ_c⋆(G) ≤ 1 + Δ(G) + χ_c(G)`. -/
theorem thm_maxdegreecorr [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    dpPackingNumber G ≤ 1 + G.maxDegree + G.dpChromaticNumber :=
  dpPackingNumber_le_of_isDPPackable (by omega)
    (isDPPackable_one_add_maxDegree_add_dpChromaticNumber G)

/-- Every finite graph `G` is `(1 + Δ(G) + χ_ℓ(G))`-list-packable. -/
theorem isListPackable_one_add_maxDegree_add_listChromaticNumber
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsListPackable G (1 + G.maxDegree + G.listChromaticNumber) := by
  classical
  rw [isListPackable_iff]
  intro L hL
  set k := 1 + G.maxDegree + G.listChromaticNumber
  let e : ∀ v : V, Fin k ≃ L v := fun v ↦
    (Equiv.cast (congrArg Fin (hL v))).symm.trans (L v).equivFin.symm
  let C : G.DPCover (fun _ ↦ k) :=
    { graph :=
        { Adj := fun p q ↦ G.Adj p.1 q.1 ∧ (e p.1 p.2 : ℕ) = (e q.1 q.2 : ℕ)
          symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun p ⟨h1, _⟩ ↦ G.loopless.irrefl p.1 h1⟩ }
      not_adj_same_fiber := fun v _ _ ⟨h1, _⟩ ↦ G.loopless.irrefl v h1
      not_adj_of_not_adj := fun _ _ hnot ⟨h1, _⟩ ↦ hnot h1
      adj_unique_right := fun _ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
        (e _).injective (Subtype.ext (h1.symm.trans h2)) }
  have hpack : HasProperDPPacking C := by
    apply hasProperDPPacking_of_exists_transversal le_rfl C
    intro S hS
    let L' : V → Finset ℕ := fun v ↦ (S v).image fun a ↦ (e v a : ℕ)
    have hL'_card : ∀ v : V, G.listChromaticNumber ≤ (L' v).card := by
      intro v
      have hinj : Function.Injective (fun a : Fin k ↦ (e v a : ℕ)) :=
        fun a₁ a₂ h ↦ (e v).injective (Subtype.ext h)
      rw [Finset.card_image_of_injective _ hinj]
      exact hS v
    have hch := SimpleGraph.isChoosable_listChromaticNumber G
    rw [SimpleGraph.isChoosable_iff] at hch
    obtain ⟨f, hf_mem, hf_prop⟩ := (SimpleGraph.isListColorable_iff).mp (hch L' hL'_card)
    have hex : ∀ v : V, ∃ a ∈ S v, (e v a : ℕ) = f v := fun v ↦
      Finset.mem_image.mp (hf_mem v)
    choose t ht_mem ht_eq using hex
    refine ⟨t, ht_mem, fun u v huv ⟨_, heq⟩ ↦ ?_⟩
    exact hf_prop huv ((ht_eq u).symm.trans (heq.trans (ht_eq v)))
  obtain ⟨c, hc⟩ := hasProperDPPacking_iff.mp hpack
  obtain ⟨hc_ind, hc_inj⟩ := isProperDPPacking_iff.mp hc
  rw [hasProperListPacking_iff]
  refine ⟨fun i v ↦ (e v (c i v) : ℕ), isProperListPacking_iff.mpr
    ⟨fun i ↦ ⟨fun v ↦ (e v (c i v)).2, fun u v huv heq ↦ ?_⟩, fun v i j hij ↦ ?_⟩⟩
  · exact hc_ind i huv ⟨huv, heq⟩
  · exact hc_inj v ((e v).injective (Subtype.ext hij))

/-- Maximum-degree bound for list packing: `χ_ℓ⋆(G) ≤ 1 + Δ(G) + χ_ℓ(G)`. -/
theorem thm_maxdegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    listPackingNumber G ≤ 1 + G.maxDegree + G.listChromaticNumber :=
  listPackingNumber_le_of_isListPackable (by omega)
    (isListPackable_one_add_maxDegree_add_listChromaticNumber G)

end MaxDegree

end Papers.arxiv_2110_05230
