module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Tommaso Traetta,
   "Vertex-regular $1$-factorizations in infinite graphs", arXiv:2106.09468 (v1),
   https://arxiv.org/abs/2106.09468. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09468.CompleteEquipartite

/-!
# Product Subfactorization Lemma for Cayley Graphs

This module proves the direct-product subfactorization lemma of Costa and Traetta
(`arXiv:2106.09468v1`): given a subgroup `K ≤ H` and an `H`-left-regular (or `H`-regular)
`1`-factorization `F'` of `mulCayley (K : Set H)ᶜ`, taking the disjoint union of left coset copies
across any group `G₁` produces a `(G₁ × H)`-left-regular (or `(G₁ × H)`-regular)
`1`-factorization of `mulCayley {p : G₁ × H | p.1 = 1 ∧ p.2 ∉ K}` containing `F'` as a
subfactorization along `Function.Embedding.sectR (1 : G₁) H`.

## Main declarations

* `exists_prod_leftRegular_subfactorization`: left-regular product subfactorization lemma.
* `exists_prod_vertexRegular_subfactorization`: general vertex-regular product subfactorization
  lemma.

## Source correspondence

Corresponds to Lemma 5.1 of `main.tex` (`arXiv:2106.09468v1`).
-/

public section

namespace Papers.arxiv_2106_09468

open SimpleGraph

private def prodSubgraph {G₁ H : Type*} (Γ : SimpleGraph H) : SimpleGraph (G₁ × H) where
  Adj p q := p.1 = q.1 ∧ Γ.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ Γ.loopless.irrefl _ h.2⟩

private lemma prodSubgraph_adj {G₁ H : Type*} {Γ : SimpleGraph H} {p q : G₁ × H} :
    (prodSubgraph (G₁ := G₁) Γ).Adj p q ↔ p.1 = q.1 ∧ Γ.Adj p.2 q.2 :=
  Iff.rfl

/-- Canonical induced subgraph embedding `h ↦ (1, h)` of `mulCayley (K : Set H)ᶜ` into
`mulCayley {p : G₁ × H | p.1 = 1 ∧ p.2 ∉ K}`. -/
def prodSectREmbedding (G₁ : Type*) [Group G₁] {H : Type*} [Group H] (K : Subgroup H) :
    mulCayley (K : Set H)ᶜ ↪g mulCayley {p : G₁ × H | p.1 = 1 ∧ p.2 ∉ K} where
  toEmbedding := Function.Embedding.sectR (1 : G₁) H
  map_rel_iff' {x y} := by
    have hS_conn : IsConnectionSet {p : G₁ × H | p.1 = 1 ∧ p.2 ∉ K} := by
      rw [isConnectionSet_iff]
      refine ⟨fun h ↦ h.2 K.one_mem, fun p ⟨hp1, hpK⟩ ↦ ⟨by simp [hp1], fun hinv ↦ hpK ?_⟩⟩
      simpa using K.inv_mem hinv
    rw [mulCayley_adj_iff_of_isConnectionSet hS_conn,
      mulCayley_adj_iff_of_isConnectionSet (isConnectionSet_subgroup_compl K)]
    change (1 : G₁)⁻¹ * 1 = 1 ∧ x⁻¹ * y ∉ K ↔ x⁻¹ * y ∈ (K : Set H)ᶜ
    simp

@[simp]
theorem prodSectREmbedding_apply (G₁ : Type*) [Group G₁] {H : Type*} [Group H]
    (K : Subgroup H) (h : H) :
    prodSectREmbedding G₁ K h = ((1 : G₁), h) := by
  rfl

@[simp]
theorem prodSectREmbedding_toEmbedding (G₁ : Type*) [Group G₁] {H : Type*} [Group H]
    (K : Subgroup H) :
    (prodSectREmbedding G₁ K).toEmbedding = Function.Embedding.sectR (1 : G₁) H := by
  rfl

private lemma prodLift_isKFactorization {G₁ : Type*} [Group G₁] {H : Type*} [Group H]
    (K : Subgroup H) {ι : Type*} {F' : ι → SimpleGraph H}
    (hF' : (mulCayley (K : Set H)ᶜ).IsKFactorization 1 F') :
    let S_H : Set (G₁ × H) := {p : G₁ × H | p.1 = 1 ∧ p.2 ∉ K}
    let F : ι → SimpleGraph (G₁ × H) := fun i ↦ prodSubgraph (F' i)
    IsConnectionSet S_H ∧
    (mulCayley S_H).IsKFactorization 1 F ∧
    IsSubfactorization F' F (prodSectREmbedding G₁ K) := by
  intro S_H F
  have hK_conn : IsConnectionSet (K : Set H)ᶜ := isConnectionSet_subgroup_compl K
  have hS_conn : IsConnectionSet S_H := by
    rw [isConnectionSet_iff]
    refine ⟨fun h ↦ h.2 K.one_mem, fun p ⟨hp1, hpK⟩ ↦ ⟨?_, fun hinv ↦ hpK ?_⟩⟩
    · simp [hp1]
    · simpa using K.inv_mem hinv
  have hF_le : ∀ i : ι, F i ≤ mulCayley S_H := by
    intro i p q hpq
    rw [prodSubgraph_adj] at hpq
    rw [mulCayley_adj_iff_of_isConnectionSet hS_conn]
    refine ⟨?_, ?_⟩
    · simp [hpq.1]
    · have hadj : (mulCayley (K : Set H)ᶜ).Adj p.2 q.2 := (hF'.isKFactor i).le hpq.2
      rw [mulCayley_adj_iff_of_isConnectionSet hK_conn] at hadj
      exact hadj
  refine ⟨hS_conn, ⟨fun i ↦ ⟨hF_le i, fun p ↦ ?_⟩, fun i j hij ↦ ?_, ?_⟩, fun i j ↦ ?_⟩
  · have hns : (F i).neighborSet p = (fun w : H ↦ (p.1, w)) '' (F' i).neighborSet p.2 := by
      ext q
      simp only [mem_neighborSet, F, prodSubgraph_adj, Set.mem_image]
      constructor
      · intro ⟨hpq, hadj⟩
        refine ⟨q.2, hadj, ?_⟩
        ext <;> simp [hpq]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨rfl, hw⟩
    have hinj : Function.Injective (fun w : H ↦ (p.1, w)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [hns, hinj.encard_image]
    exact (hF'.isKFactor i).encard_neighborSet p.2
  · dsimp only
    rw [disjoint_iff]
    ext p q
    simp only [inf_adj, bot_adj, iff_false, F, prodSubgraph_adj]
    rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    have hdisj : Disjoint (F' i) (F' j) := hF'.pairwise_disjoint hij
    rw [disjoint_iff] at hdisj
    have hbot : ((F' i) ⊓ (F' j)).Adj p.2 q.2 := ⟨h1, h2⟩
    rw [hdisj, bot_adj] at hbot
    exact hbot
  · apply le_antisymm
    · exact iSup_le hF_le
    · intro p q hpq
      rw [mulCayley_adj_iff_of_isConnectionSet hS_conn] at hpq
      have hp1 : p.1 = q.1 := inv_mul_eq_one.mp hpq.1
      have hadj : (mulCayley (K : Set H)ᶜ).Adj p.2 q.2 := by
        rw [mulCayley_adj_iff_of_isConnectionSet hK_conn]
        exact hpq.2
      rw [← hF'.iSup_eq, iSup_adj] at hadj
      obtain ⟨i, hi⟩ := hadj
      rw [iSup_adj]
      exact ⟨i, hp1, hi⟩
  · by_cases hij : i = j
    · subst hij
      left
      intro p q hpq
      rw [map_adj] at hpq
      obtain ⟨u, v, huv, rfl, rfl⟩ := hpq
      exact ⟨rfl, huv⟩
    · right
      rw [disjoint_iff]
      ext p q
      simp only [inf_adj, bot_adj, iff_false, map_adj, F, prodSubgraph_adj]
      rintro ⟨⟨u, v, huv, rfl, rfl⟩, ⟨-, h2⟩⟩
      have hdisj : Disjoint (F' i) (F' j) := hF'.pairwise_disjoint hij
      rw [disjoint_iff] at hdisj
      have hbot : ((F' i) ⊓ (F' j)).Adj u v := ⟨huv, h2⟩
      rw [hdisj, bot_adj] at hbot
      exact hbot

/-- Given an `H`-left-regular `1`-factorization `F'` of `mulCayley (K : Set H)ᶜ` and a group `G₁`,
copying each factor across the `G₁`-fibers yields a `(G₁ × H)`-left-regular `1`-factorization of
`mulCayley {p | p.1 = 1 ∧ p.2 ∉ K}` containing `F'` as a subfactorization via
`prodSectREmbedding G₁ K`. -/
theorem exists_prod_leftRegular_subfactorization {G₁ : Type*} [Group G₁] {H : Type*} [Group H]
    (K : Subgroup H) {ι : Type*} {F' : ι → SimpleGraph H}
    (hF' : (mulCayley (K : Set H)ᶜ).IsKFactorization 1 F')
    (hreg' : IsLeftRegularFamily H F') :
    let S_H : Set (G₁ × H) := {p : G₁ × H | p.1 = 1 ∧ p.2 ∉ K}
    ∃ F : ι → SimpleGraph (G₁ × H),
      IsConnectionSet S_H ∧
      (mulCayley S_H).IsKFactorization 1 F ∧
      IsLeftRegularFamily (G₁ × H) F ∧
      IsSubfactorization F' F (prodSectREmbedding G₁ K) := by
  intro S_H
  obtain ⟨hS_conn, hF_kfac, hF_sub⟩ := prodLift_isKFactorization (G₁ := G₁) K hF'
  let F : ι → SimpleGraph (G₁ × H) := fun i ↦ prodSubgraph (F' i)
  refine ⟨F, hS_conn, hF_kfac, ?_, hF_sub⟩
  rw [isLeftRegularFamily_iff]
  rintro ⟨g₁, h⟩ i
  obtain ⟨j, hj⟩ := (isLeftRegularFamily_iff.mp hreg') h i
  refine ⟨j, ?_⟩
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [map_adj, F, prodSubgraph_adj]
  constructor
  · rintro ⟨ha, hb⟩
    have hm : ((F' i).map (MulAction.toPerm h).toEmbedding).Adj b₁ b₂ := by
      rw [← hj]
      exact hb
    rw [map_adj] at hm
    obtain ⟨y₁, y₂, hy, hsnd1, hsnd2⟩ := hm
    refine ⟨(g₁⁻¹ * a₁, y₁), (g₁⁻¹ * a₂, y₂), ⟨?_, hy⟩, ?_, ?_⟩
    · dsimp at ha ⊢
      rw [ha]
    · ext
      · change g₁ * (g₁⁻¹ * a₁) = a₁
        simp
      · exact hsnd1
    · ext
      · change g₁ * (g₁⁻¹ * a₂) = a₂
        simp
      · exact hsnd2
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, ⟨hx, hy⟩, h1, h2⟩
    have hfst1 : g₁ * x₁ = a₁ := congrArg Prod.fst h1
    have hfst2 : g₁ * x₂ = a₂ := congrArg Prod.fst h2
    have hsnd1 : h * y₁ = b₁ := congrArg Prod.snd h1
    have hsnd2 : h * y₂ = b₂ := congrArg Prod.snd h2
    refine ⟨?_, ?_⟩
    · dsimp at hx ⊢
      rw [← hfst1, ← hfst2, hx]
    · have hm : ((F' i).map (MulAction.toPerm h).toEmbedding).Adj b₁ b₂ := by
        rw [map_adj]
        exact ⟨y₁, y₂, hy, hsnd1, hsnd2⟩
      rwa [← hj] at hm

/-- For any `H`-regular `1`-factorization `F'` of `mulCayley (K : Set H)ᶜ` and any group `G₁`,
there exists a `(G₁ × H)`-regular `1`-factorization of `mulCayley {p | p.1 = 1 ∧ p.2 ∉ K}`
containing `F'` as a subfactorization via `prodSectREmbedding G₁ K`. -/
theorem exists_prod_vertexRegular_subfactorization {G₁ : Type*} [Group G₁] {H : Type*} [Group H]
    (K : Subgroup H) {ι : Type*} {F' : ι → SimpleGraph H}
    (hF' : (mulCayley (K : Set H)ᶜ).IsKFactorization 1 F')
    (hreg' : IsVertexRegularFamily H F') :
    let S_H : Set (G₁ × H) := {p : G₁ × H | p.1 = 1 ∧ p.2 ∉ K}
    ∃ F : ι → SimpleGraph (G₁ × H),
      IsConnectionSet S_H ∧
      (mulCayley S_H).IsKFactorization 1 F ∧
      IsVertexRegularFamily (G₁ × H) F ∧
      IsSubfactorization F' F (prodSectREmbedding G₁ K) := by
  intro S_H
  obtain ⟨hS_conn, hF_kfac, hF_sub⟩ := prodLift_isKFactorization (G₁ := G₁) K hF'
  let F : ι → SimpleGraph (G₁ × H) := fun i ↦ prodSubgraph (F' i)
  obtain ⟨T, hTF, ⟨_, hTsharp⟩, ⟨isoT⟩⟩ := hreg'
  let ψ : G₁ × H →* Equiv.Perm (G₁ × H) :=
    { toFun := fun (g₁, h) ↦
        { toFun := fun p ↦ (g₁ * p.1, (isoT.symm h).1 p.2)
          invFun := fun p ↦ (g₁⁻¹ * p.1, (isoT.symm h)⁻¹.1 p.2)
          left_inv := fun ⟨a, b⟩ ↦ by simp [Equiv.Perm.inv_def]
          right_inv := fun ⟨a, b⟩ ↦ by simp [Equiv.Perm.inv_def] }
      map_one' := by
        ext ⟨a, b⟩ <;> simp
      map_mul' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ by
        ext ⟨a, b⟩
        · simp [mul_assoc]
        · simp [Equiv.Perm.mul_apply] }
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ heq
    have hf1 : g₁ * (1 : G₁) = g₂ * 1 :=
      congrArg Prod.fst (DFunLike.congr_fun heq (1, 1))
    have hsnd : (isoT.symm h₁).1 (1 : H) = (isoT.symm h₂).1 1 :=
      congrArg Prod.snd (DFunLike.congr_fun heq (1, 1))
    obtain ⟨_, _, huniq⟩ := hTsharp 1 ((isoT.symm h₂).1 1)
    have ht_eq : isoT.symm h₁ = isoT.symm h₂ :=
      (huniq (isoT.symm h₁) hsnd).trans (huniq _ rfl).symm
    ext
    · simpa using hf1
    · exact isoT.symm.injective ht_eq
  refine ⟨F, hS_conn, hF_kfac, ⟨ψ.range, ?_, ⟨⟨(1, 1)⟩, ?_⟩,
      ⟨(MonoidHom.ofInjective (f := ψ) hψ_inj).symm⟩⟩, hF_sub⟩
  · rw [subgroup_le_factorizationAutGroup_iff]
    rintro _ ⟨⟨g₁, h⟩, rfl⟩ i
    obtain ⟨j, hj⟩ := (subgroup_le_factorizationAutGroup_iff T F').mp hTF _ (isoT.symm h).2 i
    refine ⟨j, ?_⟩
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [map_adj, F, prodSubgraph_adj]
    constructor
    · rintro ⟨ha, hb⟩
      have hm : ((F' i).map (isoT.symm h).1.toEmbedding).Adj b₁ b₂ := by
        rw [← hj]
        exact hb
      rw [map_adj] at hm
      obtain ⟨y₁, y₂, hy, hsnd1, hsnd2⟩ := hm
      refine ⟨(g₁⁻¹ * a₁, y₁), (g₁⁻¹ * a₂, y₂), ⟨by dsimp at ha ⊢; rw [ha], hy⟩, ?_, ?_⟩
      · ext
        · change g₁ * (g₁⁻¹ * a₁) = a₁
          simp
        · exact hsnd1
      · ext
        · change g₁ * (g₁⁻¹ * a₂) = a₂
          simp
        · exact hsnd2
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, ⟨hx, hy⟩, h1, h2⟩
      refine ⟨?_, ?_⟩
      · have hfst1 : g₁ * x₁ = a₁ := congrArg Prod.fst h1
        have hfst2 : g₁ * x₂ = a₂ := congrArg Prod.fst h2
        dsimp at hx ⊢
        rw [← hfst1, ← hfst2, hx]
      · have hsnd1 : (isoT.symm h).1 y₁ = b₁ := congrArg Prod.snd h1
        have hsnd2 : (isoT.symm h).1 y₂ = b₂ := congrArg Prod.snd h2
        have hm : ((F' i).map (isoT.symm h).1.toEmbedding).Adj b₁ b₂ := by
          rw [map_adj]
          exact ⟨y₁, y₂, hy, hsnd1, hsnd2⟩
        rwa [← hj] at hm
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    obtain ⟨t, ht, huniq⟩ := hTsharp b₁ b₂
    refine ⟨⟨ψ (a₂ * a₁⁻¹, isoT t), ⟨(a₂ * a₁⁻¹, isoT t), rfl⟩⟩, ?_, ?_⟩
    · ext
      · change (a₂ * a₁⁻¹) * a₁ = a₂
        simp
      · change (isoT.symm (isoT t)).1 b₁ = b₂
        simpa using ht
    · rintro ⟨_, ⟨⟨g₁, h⟩, rfl⟩⟩ heq
      apply Subtype.ext
      have hfst : g₁ * a₁ = a₂ := congrArg Prod.fst heq
      have hsnd : (isoT.symm h).1 b₁ = b₂ := congrArg Prod.snd heq
      have hg_eq : g₁ = a₂ * a₁⁻¹ := eq_mul_inv_of_mul_eq hfst
      have ht_eq : isoT.symm h = t := huniq (isoT.symm h) hsnd
      have hh_eq : h = isoT t := by simpa using congrArg isoT ht_eq
      subst hg_eq
      subst hh_eq
      rfl

end Papers.arxiv_2106_09468
