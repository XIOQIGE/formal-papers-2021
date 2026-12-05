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
public import Papers.arxiv_2110_05230.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Greedy List-Packing of Bipartite Graphs and Complete Bipartite Extremal Values

This module formalizes the greedy bipartite list-packing bound and its complete bipartite
consequence using standard Lean axioms:

- Every finite bipartite graph with part-wise maximum degrees `ΔA` and `ΔB` is `(ΔA + 1)`-list-
  packable and hence has list packing number at most `min ΔA ΔB + 1`, proved via sorted lists on
  one side and Hall's marriage theorem on the other.
- For every `b ≥ 2` and sufficiently large `a`, the complete bipartite graph `K_{a, b}` satisfies
  `χ_ℓ(K_{a, b}) = χ_ℓ⋆(K_{a, b}) = b + 1` and `χ_c⋆(K_{a, b}) = 2 * b`.
-/

public section

namespace Papers.arxiv_2110_05230

open SimpleGraph Finset

section BipartiteGreedy

variable {V : Type*}

/-- If `G` is a finite bipartite graph with bipartition `part : G.Coloring Bool` such that every
vertex in part `false` has degree at most `ΔA`, then `G` is `(ΔA + 1)`-list-packable. -/
theorem isListPackable_bip_succ_maxDeg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (part : G.Coloring Bool) {ΔA : ℕ} (hΔA : ∀ v : V, part v = false → G.degree v ≤ ΔA) :
    IsListPackable G (ΔA + 1) := by
  classical
  set k : ℕ := ΔA + 1
  rw [isListPackable_iff]
  intro L hL
  let cB : Fin k → V → ℕ := fun i b ↦ (L b).orderEmbOfFin (hL b) i
  have hcB_mem : ∀ (i : Fin k) (b : V), cB i b ∈ L b :=
    fun i b ↦ Finset.orderEmbOfFin_mem (L b) (hL b) i
  have hcB_strict : ∀ (b : V), StrictMono (fun i : Fin k ↦ cB i b) :=
    fun b ↦ ((L b).orderEmbOfFin (hL b)).strictMono
  have hcB_inj : ∀ (b : V), Function.Injective (fun i : Fin k ↦ cB i b) :=
    fun b ↦ ((L b).orderEmbOfFin (hL b)).injective
  have hext : ∀ (a : V), part a = false →
      ∃ cA : Fin k → ℕ,
        (∀ i : Fin k, cA i ∈ L a) ∧
        Function.Injective cA ∧
        ∀ (i : Fin k) (b : V), G.Adj a b → cB i b ≠ cA i := by
    intro a ha
    let I : L a → Finset (Fin k) := fun j ↦
      Finset.univ.filter fun i : Fin k ↦ ∀ b : V, G.Adj a b → cB i b ≠ j.1
    have hhall : ∀ J : Finset (L a), J.card ≤ (J.biUnion I).card := by
      intro J
      by_contra hlt
      push Not at hlt
      have hJ_ne : J.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
      have hJ_le_k : J.card ≤ k := by
        calc J.card ≤ Fintype.card (L a) := Finset.card_le_univ J
          _ = (L a).card := Fintype.card_coe (L a)
          _ = k := hL a
      let Z : Finset (Fin k) := Finset.univ \ J.biUnion I
      have hZ_card : Z.card = k - (J.biUnion I).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
      let zStar : Fin k := Z.max' hZ_ne
      let jStar : L a := J.max' hJ_ne
      have hzStar_mem : zStar ∈ Z := Finset.max'_mem Z hZ_ne
      have hjStar_mem : jStar ∈ J := Finset.max'_mem J hJ_ne
      have hZ_ex : ∀ z : Z, ∃ b : V, G.Adj a b ∧ cB z.1 b = jStar.1 := by
        intro ⟨z, hz⟩
        have hz_not : z ∉ I jStar := by
          intro hmem
          exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_biUnion.mpr ⟨jStar, hjStar_mem, hmem⟩)
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hz_not
        push Not at hz_not
        exact hz_not
      choose bZ hbZ_adj hbZ_eq using hZ_ex
      have hbZ_inj : Function.Injective bZ := by
        intro z₁ z₂ hEq
        have hcEq : cB z₁.1 (bZ z₁) = cB z₂.1 (bZ z₁) := by
          rw [hbZ_eq z₁, ← hbZ_eq z₂, hEq]
        exact Subtype.ext (hcB_inj (bZ z₁) hcEq)
      have hJ_ex : ∀ j : (J.erase jStar), ∃ b : V, G.Adj a b ∧ cB zStar b = j.1.1 := by
        intro ⟨j, hj⟩
        have hj_not : zStar ∉ I j := by
          intro hmem
          exact (Finset.mem_sdiff.mp hzStar_mem).2
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_of_mem_erase hj, hmem⟩)
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
        push Not at hj_not
        exact hj_not
      choose bJ hbJ_adj hbJ_eq using hJ_ex
      have hbJ_inj : Function.Injective bJ := by
        intro j₁ j₂ hEq
        have hcEq : j₁.1.1 = j₂.1.1 := by
          rw [← hbJ_eq j₁, hEq, hbJ_eq j₂]
        exact Subtype.ext (Subtype.ext hcEq)
      let S₁ : Finset V := Finset.univ.image bZ
      let S₂ : Finset V := Finset.univ.image bJ
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro b hb₁ hb₂
        rcases Finset.mem_image.mp hb₁ with ⟨z, _, rfl⟩
        rcases Finset.mem_image.mp hb₂ with ⟨j, _, hEq⟩
        have hlt_j : j.1.1 < jStar.1 := by
          have hj_le : j.1 ≤ jStar := Finset.le_max' J j.1 (Finset.mem_of_mem_erase j.2)
          have hj_ne : j.1 ≠ jStar := Finset.ne_of_mem_erase j.2
          exact lt_of_le_of_ne hj_le (fun h ↦ hj_ne (Subtype.ext h))
        have hlt_c : cB zStar (bZ z) < cB z.1 (bZ z) := by
          rw [hbZ_eq z, ← hEq, hbJ_eq j]
          exact hlt_j
        have hlt_z : zStar < z.1 := (hcB_strict (bZ z)).lt_iff_lt.mp hlt_c
        exact not_lt_of_ge (Finset.le_max' Z z.1 z.2) hlt_z
      have hsub : S₁ ∪ S₂ ⊆ G.neighborFinset a := by
        intro b hb
        rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_union.mp hb with hb₁ | hb₂
        · rcases Finset.mem_image.mp hb₁ with ⟨z, _, rfl⟩
          exact hbZ_adj z
        · rcases Finset.mem_image.mp hb₂ with ⟨j, _, rfl⟩
          exact hbJ_adj j
      have hS₁_card : S₁.card = Z.card := by
        rw [Finset.card_image_of_injective _ hbZ_inj, Finset.card_univ, Fintype.card_coe]
      have hS₂_card : S₂.card = J.card - 1 := by
        rw [Finset.card_image_of_injective _ hbJ_inj, Finset.card_univ, Fintype.card_coe,
          Finset.card_erase_of_mem hjStar_mem]
      have hdeg_ge : Z.card + (J.card - 1) ≤ G.degree a := by
        calc Z.card + (J.card - 1)
            = S₁.card + S₂.card := by rw [hS₁_card, hS₂_card]
          _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (G.neighborFinset a).card := Finset.card_le_card hsub
          _ = G.degree a := G.card_neighborFinset_eq_degree a
      have hdeg_le : G.degree a ≤ ΔA := hΔA a ha
      omega
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' I).mp hhall
    have hcard_eq : Fintype.card (L a) = Fintype.card (Fin k) := by
      rw [Fintype.card_coe, Fintype.card_fin, hL a]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    let e : L a ≃ Fin k := Equiv.ofBijective f hf_bij
    refine ⟨fun i ↦ (e.symm i).1, fun i ↦ (e.symm i).2,
      Subtype.val_injective.comp e.symm.injective, fun i b hab ↦ ?_⟩
    have hmem := hf_mem (e.symm i)
    have hfe : f (e.symm i) = i := e.apply_symm_apply i
    rw [hfe] at hmem
    exact (Finset.mem_filter.mp hmem).2 b hab
  choose cA hcA_mem hcA_inj hcA_adj using hext
  let c : Fin k → V → ℕ := fun i v ↦ if hv : part v = false then cA v hv i else cB i v
  rw [hasProperListPacking_iff]
  refine ⟨c, isProperListPacking_iff.mpr ⟨fun i ↦ ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, fun v ↦ ?_⟩⟩
  · dsimp only [c]
    split_ifs with hv
    · exact hcA_mem v hv i
    · exact hcB_mem i v
  · dsimp only [c]
    by_cases hu : part u = false <;> by_cases hv : part v = false
    · exact False.elim (part.valid huv (hu.trans hv.symm))
    · simp only [hu, hv, ↓reduceDIte]
      exact (hcA_adj u hu i v huv).symm
    · simp only [hu, hv, ↓reduceDIte]
      exact hcA_adj v hv i u huv.symm
    · have hu' : part u = true := by cases h : part u <;> simp_all
      have hv' : part v = true := by cases h : part v <;> simp_all
      exact False.elim (part.valid huv (hu'.trans hv'.symm))
  · intro i₁ i₂ hEq
    dsimp only [c] at hEq
    split_ifs at hEq with hv
    · exact hcA_inj v hv hEq
    · exact hcB_inj v hEq

/-- If `G` is a finite bipartite graph with bipartition `part : G.Coloring Bool` and part-wise
maximum degrees at most `ΔA` and `ΔB`, then `listPackingNumber G ≤ min ΔA ΔB + 1`. -/
theorem lem_bipgreedylist [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (part : G.Coloring Bool) {ΔA ΔB : ℕ}
    (hΔA : ∀ v : V, part v = false → G.degree v ≤ ΔA)
    (hΔB : ∀ v : V, part v = true → G.degree v ≤ ΔB) :
    listPackingNumber G ≤ min ΔA ΔB + 1 := by
  have hA : listPackingNumber G ≤ ΔA + 1 :=
    listPackingNumber_le_of_isListPackable (Nat.succ_pos ΔA)
      (isListPackable_bip_succ_maxDeg part hΔA)
  let partFlip : G.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun v ↦ !(part v)) (by
      intro u v huv hEq
      exact part.valid huv (by cases hu : part u <;> cases hv : part v <;> simp_all))
  have hB : listPackingNumber G ≤ ΔB + 1 :=
    listPackingNumber_le_of_isListPackable (Nat.succ_pos ΔB)
      (isListPackable_bip_succ_maxDeg partFlip (fun v hv ↦ by
        apply hΔB v
        dsimp only [partFlip, SimpleGraph.Coloring.mk] at hv
        cases h : part v <;> simp_all))
  omega

private lemma isDPPackable_of_embedding {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) {k : ℕ} (hG : IsDPPackable G k) : IsDPPackable H k := by
  rw [isDPPackable_iff] at hG ⊢
  intro C
  let C' : G.DPCover (fun _ ↦ k) :=
    { graph :=
        { Adj := fun p q ↦
            ∃ u v : V, f u = p.1 ∧ f v = q.1 ∧ C.graph.Adj ⟨u, p.2⟩ ⟨v, q.2⟩
          symm := ⟨by
            rintro p q ⟨u, v, hu, hv, hadj⟩
            exact ⟨v, u, hv, hu, hadj.symm⟩⟩
          loopless := ⟨by
            rintro p ⟨u, v, hu, hv, hadj⟩
            have huv : u = v := f.injective (hu.trans hv.symm)
            subst huv
            exact C.not_adj_same_fiber u p.2 p.2 hadj⟩ }
      not_adj_same_fiber := by
        rintro w i j ⟨u, v, hu, hv, hadj⟩
        have huv : u = v := f.injective (hu.trans hv.symm)
        subst huv
        exact C.not_adj_same_fiber u i j hadj
      not_adj_of_not_adj := by
        rintro w₁ w₂ i j hnot ⟨u, v, hu, hv, hadj⟩
        dsimp only at hu hv
        rw [← hu, ← hv] at hnot
        have hnotH : ¬ H.Adj u v := fun hH ↦ hnot (f.map_rel_iff.mpr hH)
        exact C.not_adj_of_not_adj i j hnotH hadj
      adj_unique_right := by
        rintro w₁ w₂ hGadj i j₁ j₂ ⟨u₁, v₁, hu₁, hv₁, h₁⟩ ⟨u₂, v₂, hu₂, hv₂, h₂⟩
        dsimp only at hu₁ hv₁ hu₂ hv₂
        have hu : u₁ = u₂ := f.injective (hu₁.trans hu₂.symm)
        have hv : v₁ = v₂ := f.injective (hv₁.trans hv₂.symm)
        subst hu; subst hv
        rw [← hu₁, ← hv₁] at hGadj
        have hHadj : H.Adj u₁ v₁ := f.map_rel_iff.mp hGadj
        exact C.adj_unique_right hHadj i j₁ j₂ h₁ h₂ }
  obtain ⟨c, hc⟩ := hasProperDPPacking_iff.mp (hG C')
  obtain ⟨hc_ind, hc_inj⟩ := isProperDPPacking_iff.mp hc
  rw [hasProperDPPacking_iff]
  refine ⟨fun i v ↦ c i (f v), isProperDPPacking_iff.mpr ⟨?_, fun v ↦ hc_inj (f v)⟩⟩
  intro i u v hHadj hCadj
  exact hc_ind i (f.map_rel_iff.mpr hHadj) ⟨u, v, rfl, rfl, hCadj⟩

private lemma dpPackingNumber_le_of_embedding {V W : Type*} {H : SimpleGraph V}
    {G : SimpleGraph W} (f : H ↪g G) (hex : ∃ k : ℕ, 0 < k ∧ IsDPPackable G k) :
    dpPackingNumber H ≤ dpPackingNumber G := by
  have hmem := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ IsDPPackable G k}) hex
  rw [dpPackingNumber_def, dpPackingNumber_def]
  exact Nat.sInf_le ⟨hmem.1, isDPPackable_of_embedding f hmem.2⟩

private lemma not_isChoosable_completeBipartiteGraph {a b : ℕ} (hb : 1 ≤ b) (ha : b ^ b ≤ a) :
    ¬ (completeBipartiteGraph (Fin a) (Fin b)).IsChoosable b := by
  classical
  set G := completeBipartiteGraph (Fin a) (Fin b)
  rw [SimpleGraph.isChoosable_iff]
  intro hchoose
  have hcard_fun : Fintype.card (Fin b → Fin b) ≤ a := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact ha
  let ι : (Fin b → Fin b) ↪ Fin a :=
    (Fintype.equivFin (Fin b → Fin b)).toEmbedding.trans (Fin.castLEEmb hcard_fun)
  let L_right : Fin b → Finset ℕ := fun r ↦
    (Finset.range b).image (fun t ↦ r.val * b + t)
  let L_tuple : (Fin b → Fin b) → Finset ℕ := fun f ↦
    Finset.univ.image (fun r : Fin b ↦ r.val * b + (f r).val)
  let L : Fin a ⊕ Fin b → Finset ℕ := fun v ↦
    match v with
    | Sum.inl x =>
        if h : ∃ f : Fin b → Fin b, ι f = x then L_tuple h.choose else Finset.range b
    | Sum.inr r => L_right r
  have hL_card : ∀ v : Fin a ⊕ Fin b, b ≤ (L v).card := by
    rintro (x | r)
    · dsimp only [L]
      split_ifs with h
      · have hinj : Function.Injective (fun r : Fin b ↦ r.val * b + (h.choose r).val) := by
          intro r₁ r₂ hEq
          have h1 := (h.choose r₁).isLt
          have h2 := (h.choose r₂).isLt
          have hval : r₁.val = r₂.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (r₁.val + 1) * b ≤ r₂.val * b := Nat.mul_le_mul_right b hlt
              nlinarith
            · have : (r₂.val + 1) * b ≤ r₁.val * b := Nat.mul_le_mul_right b hgt
              nlinarith
          exact Fin.ext hval
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.card_range]
    · have hinj : Function.Injective (fun t : ℕ ↦ r.val * b + t) :=
        fun _ _ h ↦ Nat.add_left_cancel h
      rw [show L (Sum.inr r) = (Finset.range b).image (fun t ↦ r.val * b + t) from rfl,
        Finset.card_image_of_injective _ hinj, Finset.card_range]
  obtain ⟨c, hc_mem, hc_adj⟩ := hchoose L hL_card
  let f : Fin b → Fin b := fun r ↦ ⟨c (Sum.inr r) % b, Nat.mod_lt _ (by omega)⟩
  have hf_eq : ∀ r : Fin b, c (Sum.inr r) = r.val * b + (f r).val := by
    intro r
    have hmem : c (Sum.inr r) ∈ L_right r := hc_mem (Sum.inr r)
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hEq⟩
    have ht_lt : t < b := Finset.mem_range.mp ht
    have hmod : c (Sum.inr r) % b = t := by
      rw [← hEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht_lt]
    dsimp only [f]
    rw [hmod, hEq]
  let x : Fin a := ι f
  have hLx : L (Sum.inl x) = L_tuple f := by
    dsimp only [L]
    split_ifs with h
    · rw [ι.injective h.choose_spec]
    · exact False.elim (h ⟨f, rfl⟩)
  have hx_mem : c (Sum.inl x) ∈ L_tuple f := hLx ▸ hc_mem (Sum.inl x)
  rcases Finset.mem_image.mp hx_mem with ⟨r, _, hEq⟩
  have hadj : G.Adj (Sum.inl x) (Sum.inr r) := by simp [G, completeBipartiteGraph]
  exact hc_adj hadj (by rw [← hEq, hf_eq r])

private lemma isDegenerate_completeBipartiteGraph_right (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).IsDegenerate b := by
  classical
  set G := completeBipartiteGraph (Fin a) (Fin b)
  apply SimpleGraph.IsSubgraphDegenerate.isDegenerate
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S _ hSne
  by_cases hex : ∃ x : Fin a, Sum.inl x ∈ S
  · obtain ⟨x, hx⟩ := hex
    refine ⟨Sum.inl x, hx, ?_⟩
    have hsub : {w ∈ S | G.Adj (Sum.inl x) w} ⊆
        (Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b) : Set (Fin a ⊕ Fin b)) := by
      rintro (x' | y) ⟨_, hadj⟩
      · simp [G, completeBipartiteGraph] at hadj
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
    calc ({w ∈ S | G.Adj (Sum.inl x) w} : Set (Fin a ⊕ Fin b)).ncard
        ≤ ((Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b) : Finset (Fin a ⊕ Fin b)) :
            Set (Fin a ⊕ Fin b)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b)).card := Set.ncard_coe_finset _
      _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
      _ = b := by simp
  · obtain ⟨v, hv⟩ := hSne
    refine ⟨v, hv, ?_⟩
    have hemp : {w ∈ S | G.Adj v w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw hadj
      cases v with
      | inl x => exact hex ⟨x, hv⟩
      | inr y =>
        cases w with
        | inl x => exact hex ⟨x, hw⟩
        | inr y' => simp [G, completeBipartiteGraph] at hadj
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le b

/-- For every `b ≥ 2` and every `a ≥ max (b ^ b) (((2 * b - 1).factorial) ^ (b - 1))`, the
complete bipartite graph `K_{a, b}` satisfies `χ_ℓ(K_{a, b}) = b + 1`, `χ_ℓ⋆(K_{a, b}) = b + 1`,
and `χ_c⋆(K_{a, b}) = 2 * b`. -/
theorem cor_bipartite {b : ℕ} (hb : 2 ≤ b) {a : ℕ}
    (ha : max (b ^ b) (((2 * b - 1).factorial) ^ (b - 1)) ≤ a) :
    let G := completeBipartiteGraph (Fin a) (Fin b)
    G.listChromaticNumber = b + 1 ∧
    listPackingNumber G = b + 1 ∧
    dpPackingNumber G = 2 * b := by
  classical
  set G := completeBipartiteGraph (Fin a) (Fin b)
  have ha_pow : b ^ b ≤ a := le_trans (le_max_left _ _) ha
  have ha_fac : ((2 * b - 1).factorial) ^ (b - 1) ≤ a := le_trans (le_max_right _ _) ha
  have hb_le_a : b ≤ a := le_trans (Nat.le_self_pow (by omega) b) ha_pow
  let part : G.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun v ↦ match v with | Sum.inl _ => false | Sum.inr _ => true) (by
      rintro (x₁ | y₁) (x₂ | y₂) hadj <;> simp [G, completeBipartiteGraph] at hadj ⊢)
  have hΔA : ∀ v : Fin a ⊕ Fin b, part v = false → G.degree v ≤ b := by
    rintro (x | y) hv
    · have hsub : G.neighborFinset (Sum.inl x) ⊆
          Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b) := by
        rintro (x' | y') hw
        · rw [SimpleGraph.mem_neighborFinset] at hw
          simp [G, completeBipartiteGraph] at hw
        · exact Finset.mem_image.mpr ⟨y', Finset.mem_univ _, rfl⟩
      calc G.degree (Sum.inl x)
          = (G.neighborFinset (Sum.inl x)).card := (G.card_neighborFinset_eq_degree _).symm
        _ ≤ (Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
        _ = b := by simp
    · exact Bool.noConfusion hv
  have hΔB : ∀ v : Fin a ⊕ Fin b, part v = true → G.degree v ≤ a := by
    rintro (x | y) hv
    · exact Bool.noConfusion hv
    · have hsub : G.neighborFinset (Sum.inr y) ⊆
          Finset.univ.image (Sum.inl : Fin a → Fin a ⊕ Fin b) := by
        rintro (x' | y') hw
        · exact Finset.mem_image.mpr ⟨x', Finset.mem_univ _, rfl⟩
        · rw [SimpleGraph.mem_neighborFinset] at hw
          simp [G, completeBipartiteGraph] at hw
      calc G.degree (Sum.inr y)
          = (G.neighborFinset (Sum.inr y)).card := (G.card_neighborFinset_eq_degree _).symm
        _ ≤ (Finset.univ.image (Sum.inl : Fin a → Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
        _ = a := by simp
  have hlp_pack : IsListPackable G (b + 1) := isListPackable_bip_succ_maxDeg part hΔA
  have hlp_le : listPackingNumber G ≤ b + 1 := by
    have h := lem_bipgreedylist part hΔA hΔB
    have hmin : min b a = b := min_eq_left hb_le_a
    omega
  have hlc_le_lp : G.listChromaticNumber ≤ listPackingNumber G :=
    listChromaticNumber_le_listPackingNumber_of_exists ⟨b + 1, Nat.succ_pos b, hlp_pack⟩
  have hlc_ge : b + 1 ≤ G.listChromaticNumber := by
    by_contra hlt
    push Not at hlt
    have hch : G.IsChoosable b := (SimpleGraph.listChromaticNumber_le_iff G b).mp (by omega)
    exact not_isChoosable_completeBipartiteGraph (by omega) ha_pow hch
  have hdp_pack : IsDPPackable G (2 * b) :=
    isDPPackable_two_mul_of_isDegenerate (isDegenerate_completeBipartiteGraph_right a b)
  have hdp_le : dpPackingNumber G ≤ 2 * b :=
    dpPackingNumber_le_of_isDPPackable (by omega) hdp_pack
  set B : ℕ := ((2 * b - 1).factorial) ^ (b - 1)
  let embFun : Fin b ⊕ Fin B → Fin a ⊕ Fin b := fun v ↦
    match v with
    | Sum.inl y => Sum.inr y
    | Sum.inr x => Sum.inl (Fin.castLE ha_fac x)
  let emb : completeBipartiteGraph (Fin b) (Fin B) ↪g G :=
    ⟨⟨embFun, by
        rintro (y₁ | x₁) (y₂ | x₂) hEq
        · exact congrArg Sum.inl (Sum.inr.inj hEq)
        · cases hEq
        · cases hEq
        · exact congrArg Sum.inr (Fin.castLE_injective ha_fac (Sum.inl.inj hEq))⟩,
      fun {u v} ↦ by
        change G.Adj (embFun u) (embFun v) ↔ _
        cases u <;> cases v <;> simp [G, embFun, completeBipartiteGraph]⟩
  have hdp_ge : 2 * b ≤ dpPackingNumber G := by
    have hH : dpPackingNumber (completeBipartiteGraph (Fin b) (Fin B)) = 2 * b :=
      (prop_degeneracyDP hb).2
    have hle := dpPackingNumber_le_of_embedding emb ⟨2 * b, by omega, hdp_pack⟩
    omega
  exact ⟨by omega, by omega, by omega⟩

end BipartiteGreedy

end Papers.arxiv_2110_05230
