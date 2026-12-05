module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.GraphFamilies

/-!
# Preliminary Lemmas on Paths, Cycles, Pendant Vertices, Induced Subgraphs, and Girth

This module formalizes the preliminary rank, nullity, reduction, and shortest-cycle lemmas from
Section 2 of Yong Lu and Qi Wu, *"The rank of a signed graph in terms of girth"*
(`arXiv:2109.02830v1`), under standard Lean axioms.

## Main declarations
* `lemma_2_8`, `signedRank_induce_le`, `signedNullity_le_induce_compl_singleton_add_one`,
  `IsMultiple.signedRank_induce_compl_eq`, `ReducesTo.signedRank_eq`, `exists_isReducedSubgraph`.
* `lemma_2_3`, `lemma_2_3_isPendant`, `signedNullity_induce_compl_pair_of_pendant`,
  `signedNullity_eq_add_of_disconnect`, `signedRank_eq_add_of_disconnect`.
* `lemma_2_1_pathGraph`, `lemma_2_1`, `lemma_2_2_a_cycleGraph`, `lemma_2_2_b_cycleGraph`,
  `lemma_2_2_a`, `lemma_2_2_b`, `lemma_2_2`, `shortest_cycle_isCycleGraph`,
  `shortest_cycle_induce_isCycleGraph`, `lemma_2_7`, `lemma_2_7_ncard`.

## Source correspondence
* Section 1 (lines 82–96) and Section 2, Lemmas 2.1, 2.2, 2.3, 2.7, 2.8 (lines 124–197) of
  `The_rank_of_a_signed_graph_in_terms_of_girth.tex`, `arXiv:2109.02830v1`.
-/

public section
namespace Papers.arxiv_2109_02830
open SimpleGraph

/-! ### 1. Induced Subgraphs, Rank Monotonicity, and Multiple-Vertex Reduction -/
section InducedAndReduction
private lemma signedRank_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (e : G₁ ≃g G₂)
    (hσ : ∀ ⦃u v : V⦄, G₁.Adj u v → σ₂ s(e u, e v) = σ₁ s(u, v)) :
    signedRank G₁ σ₁ = signedRank G₂ σ₂ :=
  IsSwitchingEquiv.signedRank_eq <| by
    rw [isSwitchingEquiv_def]; exact ⟨e, fun _ ↦ 1, fun _ _ huv ↦ by simp [hσ huv]⟩
/-- Rank monotonicity for induced signed subgraphs: $r(G[S], \sigma) \le r(G, \sigma)$. -/
theorem lemma_2_8 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (S : Set V)
    [Fintype S] : signedRank (G.induce S) (induceSign σ S) ≤ signedRank G σ := by
  rw [signedRank_def, signedRank_def, signedAdjMatrix_induce]
  exact (signedAdjMatrix G σ).rank_submatrix_le Subtype.val Subtype.val
/-- Descriptive alias for induced signed subgraph rank monotonicity. -/
theorem signedRank_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (S : Set V) [Fintype S] : signedRank (G.induce S) (induceSign σ S) ≤ signedRank G σ :=
  lemma_2_8 G σ S
/-- Deleting a single vertex decreases signed nullity by at most one. -/
theorem signedNullity_le_induce_compl_singleton_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (v : V) [Fintype ({v}ᶜ : Set V)] : signedNullity G σ ≤
      signedNullity (G.induce ({v}ᶜ : Set V)) (induceSign σ ({v}ᶜ : Set V)) + 1 := by
  classical
  have hcard : 1 + Fintype.card ({v}ᶜ : Set V) = Fintype.card V := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl ({v} : Set V))
  have hrk := lemma_2_8 G σ ({v}ᶜ : Set V); have hrn₁ := signedRank_add_signedNullity G σ
  have hrn₂ := signedRank_add_signedNullity
    (G.induce ({v}ᶜ : Set V)) (induceSign σ ({v}ᶜ : Set V)); omega
private lemma span_row_submatrix_compl_eq {V W : Type*} (M : Matrix V W ℝ) (x y : V) (hxy : x ≠ y)
    (c : ℝ) (h : ∀ z, M x z = c * M y z) :
    Submodule.span ℝ (Set.range (M.submatrix (Subtype.val : ({x}ᶜ : Set V) → V) id).row) =
      Submodule.span ℝ (Set.range M.row) := by
  have hyx : y ∈ ({x}ᶜ : Set V) := by simp [hxy.symm]
  refine le_antisymm (Submodule.span_mono fun _ ⟨w, hw⟩ ↦ ⟨w.1, hw⟩) (Submodule.span_le.mpr ?_)
  rintro _ ⟨z, rfl⟩; by_cases hzx : z = x
  · subst z
    rw [show M.row x = c • (M.submatrix (Subtype.val : ({x}ᶜ : Set V) → V) id).row ⟨y, hyx⟩
      from funext h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨y, hyx⟩, rfl⟩)
  · exact Submodule.subset_span ⟨⟨z, by simp [hzx]⟩, rfl⟩
/-- Deleting a multiple vertex preserves signed rank: $r(G - x, \sigma) = r(G, \sigma)$. -/
theorem IsMultiple.signedRank_induce_compl_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Sym2 V → ℤˣ} {x y : V} (h : IsMultiple G σ x y) [Fintype ({x}ᶜ : Set V)] :
    signedRank (G.induce ({x}ᶜ : Set V)) (induceSign σ ({x}ᶜ : Set V)) = signedRank G σ := by
  rw [isMultiple_def] at h; rcases h with ⟨hxy, hN, k, hk⟩
  have hrow (z : V) : signedAdjMatrix G σ x z = ((k : ℤ) : ℝ) * signedAdjMatrix G σ y z := by
    have hadj : G.Adj x z ↔ G.Adj y z := by simpa using Set.ext_iff.mp hN z
    by_cases hxz : G.Adj x z
    · rw [signedAdjMatrix_apply_of_adj hxz, signedAdjMatrix_apply_of_adj (hadj.mp hxz), hk z hxz]
      push_cast; rfl
    · simp [hxz, mt hadj.mpr hxz]
  let A := signedAdjMatrix G σ; let B : Matrix ({x}ᶜ : Set V) V ℝ := A.submatrix Subtype.val id
  let C : Matrix ({x}ᶜ : Set V) ({x}ᶜ : Set V) ℝ := B.submatrix id Subtype.val
  have hsc : Submodule.span ℝ (Set.range C.col) = Submodule.span ℝ (Set.range B.col) :=
    span_row_submatrix_compl_eq B.transpose x y hxy ((k : ℤ) : ℝ) fun w ↦ by
      change signedAdjMatrix G σ w.1 x = ((k : ℤ) : ℝ) * signedAdjMatrix G σ w.1 y
      rw [(isSymm_signedAdjMatrix G σ).apply x w.1, (isSymm_signedAdjMatrix G σ).apply y w.1]
      exact hrow w.1
  rw [signedRank_def, signedRank_def, signedAdjMatrix_induce]; change C.rank = A.rank
  rw [Matrix.rank_eq_finrank_span_cols C, hsc, ← Matrix.rank_eq_finrank_span_cols B,
    Matrix.rank_eq_finrank_span_row B, span_row_submatrix_compl_eq A x y hxy _ hrow,
    ← Matrix.rank_eq_finrank_span_row A]

/-- Successively deleting multiple vertices preserves signed rank. -/
theorem ReducesTo.signedRank_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {σ : Sym2 V → ℤˣ}
    {S : Set V} (h : ReducesTo G σ S) [Fintype S] :
    signedRank (G.induce S) (induceSign σ S) = signedRank G σ := by
  suffices ∀ {U : Set V}, ReducesTo G σ U → ∀ [Fintype U],
      signedRank (G.induce U) (induceSign σ U) = signedRank G σ from this h
  intro U hU; induction hU with
  | refl =>
    intro _; exact signedRank_eq_of_iso { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
      (fun _ _ _ ↦ by rw [induceSign_mk]; rfl)
  | @step T _ x y hxy ih =>
    intro _; classical
    let _ : Fintype T := Fintype.ofFinite T; let _ : Fintype ({x}ᶜ : Set T) := Fintype.ofFinite _
    let hiso : G.induce (T \ {x.1}) ≃g (G.induce T).induce ({x}ᶜ : Set T) :=
      { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun hx ↦ z.2.2 (congrArg Subtype.val hx)⟩
        invFun := fun z ↦ ⟨z.1.1, ⟨z.1.2, fun hx ↦ z.2 (Subtype.ext hx)⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    rw [signedRank_eq_of_iso hiso (σ₂ := induceSign (induceSign σ T) ({x}ᶜ : Set T))
      (fun _ _ _ ↦ by rw [induceSign_mk, induceSign_mk, induceSign_mk]; rfl),
      hxy.signedRank_induce_compl_eq, ih]
private lemma exists_isReducedSubgraph_aux {V : Type*} [Finite V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) : ∀ (n : ℕ) {S : Set V}, S.ncard ≤ n → ReducesTo G σ S →
      ∃ T : Set V, IsReducedSubgraph G σ T
  | 0, S, hn, hS => ⟨S, by
      rw [isReducedSubgraph_def]; refine ⟨hS, ?_⟩; rw [isMultipleFree_def]; intro x
      have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨x.1, x.2⟩; omega⟩
  | n + 1, S, hn, hS => by
    by_cases hmf : IsMultipleFree (G.induce S) (induceSign σ S)
    · exact ⟨S, by rw [isReducedSubgraph_def]; exact ⟨hS, hmf⟩⟩
    · rw [isMultipleFree_def] at hmf; push Not at hmf; rcases hmf with ⟨x, y, hxy⟩
      have hcard := Set.ncard_sdiff_singleton_add_one x.2 (Set.toFinite S)
      exact exists_isReducedSubgraph_aux G σ n (by omega) (ReducesTo.step hS hxy)

/-- Every finite signed graph admits a reduced induced subgraph. -/
theorem exists_isReducedSubgraph {V : Type*} [Finite V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    ∃ S : Set V, IsReducedSubgraph G σ S :=
  exists_isReducedSubgraph_aux G σ (Set.univ : Set V).ncard le_rfl ReducesTo.refl
end InducedAndReduction

/-! ### 2. Pendant Vertex Deletion and Disconnected Partition Additivity -/
section PendantAndDisconnect
private noncomputable def equivPairSet {V : Type*} {u v : V} (hne : u ≠ v) {S : Set V}
    (hS : ∀ z, z ∈ S ↔ z ≠ u ∧ z ≠ v) : Fin 2 ⊕ S ≃ V := by
  classical
  exact {
    toFun := fun | Sum.inl 0 => u | Sum.inl 1 => v | Sum.inr w => w.1
    invFun := fun x ↦ if hxu : x = u then Sum.inl 0
      else if hxv : x = v then Sum.inl 1 else Sum.inr ⟨x, (hS x).mpr ⟨hxu, hxv⟩⟩
    left_inv := fun
      | Sum.inl i => by fin_cases i <;> simp [hne.symm]
      | Sum.inr w => by rcases (hS w.1).mp w.2 with ⟨h1, h2⟩; simp [h1, h2]
    right_inv := fun x ↦ by
      rcases eq_or_ne x u with rfl | hxu
      · simp
      · rcases eq_or_ne x v with rfl | hxv <;> simp [*, hne.symm] }
private noncomputable def pendantKerEquivAux {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) {u v : V} (hu : ∀ w : V, G.Adj u w ↔ w = v) {S : Set V} [Fintype S]
    (hS : ∀ z, z ∈ S ↔ z ≠ u ∧ z ≠ v) : LinearMap.ker (signedAdjLin G σ) ≃ₗ[ℝ]
      LinearMap.ker (signedAdjLin (G.induce S) (induceSign σ S)) := by
  have huv : G.Adj u v := (hu v).mpr rfl; have hne : u ≠ v := huv.ne
  have hsum (f : V → ℝ) : f u + f v + (∑ w : S, f w.1) = ∑ x : V, f x := by
    rw [← (equivPairSet hne hS).sum_comp f, Fintype.sum_sum_type, Fin.sum_univ_two]; rfl
  let ε : ℝ := ((σ s(u, v) : ℤ) : ℝ)
  have hε_sq : ε * ε = 1 := by obtain h | h := Int.units_eq_one_or (σ s(u, v)) <;> simp [ε, h]
  have hε_ne : ε ≠ 0 := fun h0 ↦ by simp [h0] at hε_sq
  have hAu (w : S) : signedAdjMatrix G σ u w.1 = 0 :=
    signedAdjMatrix_apply_of_not_adj (mt (hu w.1).mp ((hS w.1).mp w.2).2)
  have hlin_u (x : V → ℝ) : signedAdjLin G σ x u = ε * x v := by
    rw [signedAdjLin_apply, ← hsum, signedAdjMatrix_diag, zero_mul, zero_add,
      signedAdjMatrix_apply_of_adj huv,
      Finset.sum_eq_zero fun w _ ↦ by rw [hAu w, zero_mul], add_zero]
  have hlin_v (x : V → ℝ) :
      signedAdjLin G σ x v = ε * x u + ∑ w : S, signedAdjMatrix G σ v w.1 * x w.1 := by
    rw [signedAdjLin_apply, ← hsum, (isSymm_signedAdjMatrix G σ).apply u v,
      signedAdjMatrix_apply_of_adj huv, signedAdjMatrix_diag, zero_mul, add_zero]
  have hlin_w (x : V → ℝ) (w : S) : signedAdjLin G σ x w.1 = signedAdjMatrix G σ w.1 v * x v +
      signedAdjLin (G.induce S) (induceSign σ S) (fun w' ↦ x w'.1) w := by
    rw [signedAdjLin_apply, ← hsum, (isSymm_signedAdjMatrix G σ).apply u w.1, hAu w, zero_mul,
      zero_add, signedAdjLin_apply]; simp [signedAdjMatrix_induce]
  have hxv0 (x : LinearMap.ker (signedAdjLin G σ)) : x.1 v = 0 :=
    (mul_eq_zero.mp (hlin_u x.1 ▸ congrFun x.2 u)).resolve_left hε_ne
  let res : LinearMap.ker (signedAdjLin G σ) →ₗ[ℝ]
      LinearMap.ker (signedAdjLin (G.induce S) (induceSign σ S)) :=
    { toFun := fun x ↦ ⟨fun w ↦ x.1 w.1, funext fun w ↦ by
        have hxw := congrFun x.2 w.1; rwa [hlin_w x.1 w, hxv0 x, mul_zero, zero_add] at hxw⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective res ⟨?_, fun y ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have hr (w : S) : x.1 w.1 = 0 := congrFun (congrArg Subtype.val hx) w
    have hxu : x.1 u = 0 := by
      have hxv := congrFun x.2 v
      rw [hlin_v x.1, Finset.sum_eq_zero fun w _ ↦ by rw [hr w, mul_zero], add_zero] at hxv
      exact (mul_eq_zero.mp hxv).resolve_left hε_ne
    ext z; rcases eq_or_ne z u with rfl | hzu
    · exact hxu
    · rcases eq_or_ne z v with rfl | hzv
      · exact hxv0 x
      · exact hr ⟨z, (hS z).mpr ⟨hzu, hzv⟩⟩
  · classical
    let t : ℝ := ∑ w : S, signedAdjMatrix G σ v w.1 * y.1 w
    let g (z : V) : ℝ :=
      if hzu : z = u then -ε * t else if hzv : z = v then 0 else y.1 ⟨z, (hS z).mpr ⟨hzu, hzv⟩⟩
    have hgr : (fun w : S ↦ g w.1) = y.1 := funext fun w ↦ by
      rcases (hS w.1).mp w.2 with ⟨h1, h2⟩; simp [g, h1, h2]
    have hgu : g u = -ε * t := by simp [g]
    have hgv : g v = 0 := by simp [g, hne.symm]
    refine ⟨⟨g, funext fun z ↦ ?_⟩, Subtype.ext hgr⟩; rw [Pi.zero_apply]; by_cases hzu : z = u
    · rw [hzu, hlin_u g, hgv, mul_zero]
    · by_cases hzv : z = v
      · rw [hzv, hlin_v g, hgu, Finset.sum_congr rfl fun w _ ↦ by rw [congrFun hgr w]]
        linear_combination -t * hε_sq
      · let w₀ : S := ⟨z, (hS z).mpr ⟨hzu, hzv⟩⟩; change signedAdjLin G σ g w₀.1 = 0
        rw [hlin_w g w₀, hgv, mul_zero, zero_add, hgr]; exact congrFun y.2 w₀

/-- Deleting a pendant vertex `u` and its unique neighbor `v` preserves signed nullity. -/
theorem signedNullity_induce_compl_pair_of_pendant {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) {u v : V} (hu : ∀ w : V, G.Adj u w ↔ w = v) [Fintype ({u, v}ᶜ : Set V)] :
    signedNullity G σ =
      signedNullity (G.induce ({u, v}ᶜ : Set V)) (induceSign σ ({u, v}ᶜ : Set V)) := by
  rw [signedNullity_def, signedNullity_def]
  exact (pendantKerEquivAux G σ hu (S := ({u, v}ᶜ : Set V)) fun z ↦ by simp [not_or]).finrank_eq

/-- Deleting a pendant vertex `u` and its unique neighbor `v` decreases signed rank by two. -/
theorem lemma_2_3 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) {u v : V}
    (hu : ∀ w : V, G.Adj u w ↔ w = v) [Fintype ({u, v}ᶜ : Set V)] : signedRank G σ =
      signedRank (G.induce ({u, v}ᶜ : Set V)) (induceSign σ ({u, v}ᶜ : Set V)) + 2 := by
  have hcard : 2 + Fintype.card ({u, v}ᶜ : Set V) = Fintype.card V := by
    simpa [Fintype.card_sum] using Fintype.card_congr
      (equivPairSet ((hu v).mpr rfl).ne (S := ({u, v}ᶜ : Set V)) fun z ↦ by simp [not_or])
  have hnull := signedNullity_induce_compl_pair_of_pendant G σ hu
  have hrn₁ := signedRank_add_signedNullity G σ
  have hrn₂ := signedRank_add_signedNullity
    (G.induce ({u, v}ᶜ : Set V)) (induceSign σ ({u, v}ᶜ : Set V)); omega

/-- Pendant-predicate form of neighbor-pair deletion for `G.IsPendant u` and `G.Adj u v`. -/
theorem lemma_2_3_isPendant {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Sym2 V → ℤˣ) {u v : V} (hu : G.IsPendant u) (huv : G.Adj u v)
    [Fintype ({u, v}ᶜ : Set V)] : signedRank G σ =
      signedRank (G.induce ({u, v}ᶜ : Set V)) (induceSign σ ({u, v}ᶜ : Set V)) + 2 :=
  lemma_2_3 G σ fun w ↦ by
    rw [← G.mem_neighborFinset, hu.neighborFinset_eq_singleton huv, Finset.mem_singleton]
private lemma signedAdjLin_induce_eq_of_disconnect {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (T : Set V) [Fintype T] (hT : ∀ a ∈ T, ∀ b ∉ T, ¬ G.Adj a b)
    (x : V → ℝ) (a : T) : signedAdjLin G σ x a.1 =
      signedAdjLin (G.induce T) (induceSign σ T) (fun t ↦ x t.1) a := by
  classical
  let _ : Fintype (Tᶜ : Set V) := Fintype.ofFinite _
  have hsum : (∑ t : T, signedAdjMatrix G σ a.1 t.1 * x t.1) +
      (∑ b : (Tᶜ : Set V), signedAdjMatrix G σ a.1 b.1 * x b.1) =
      ∑ z : V, signedAdjMatrix G σ a.1 z * x z := by
    rw [← (Equiv.Set.sumCompl T).sum_comp (fun z ↦ signedAdjMatrix G σ a.1 z * x z),
      Fintype.sum_sum_type]; rfl
  have h0 : (∑ b : (Tᶜ : Set V), signedAdjMatrix G σ a.1 b.1 * x b.1) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      rw [signedAdjMatrix_apply_of_not_adj (hT a.1 a.2 b.1 b.2), zero_mul]
  rw [signedAdjLin_apply, ← hsum, h0, add_zero, signedAdjLin_apply]; simp [signedAdjMatrix_induce]
private noncomputable def kerRestrict {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : Sym2 V → ℤˣ) {T : Set V} [Fintype T] (hT : ∀ a ∈ T, ∀ b ∉ T, ¬ G.Adj a b) :
    LinearMap.ker (signedAdjLin G σ) →ₗ[ℝ]
      LinearMap.ker (signedAdjLin (G.induce T) (induceSign σ T)) where
  toFun x := ⟨fun a ↦ x.1 a.1, funext fun a ↦ by
    rw [← signedAdjLin_induce_eq_of_disconnect G σ T hT x.1 a]; exact congrFun x.2 a.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Additivity of signed nullity across a vertex subset `S` with no edges to `Sᶜ`. -/
theorem signedNullity_eq_add_of_disconnect {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    (hdisc : ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b) : signedNullity G σ =
      signedNullity (G.induce S) (induceSign σ S) +
        signedNullity (G.induce (Sᶜ : Set V)) (induceSign σ (Sᶜ : Set V)) := by
  classical
  have hdisc' : ∀ a ∈ (Sᶜ : Set V), ∀ b ∉ (Sᶜ : Set V), ¬ G.Adj a b :=
    fun a ha b hb hc ↦ hdisc b (not_not.mp hb) a ha hc.symm
  let res := (kerRestrict σ hdisc).prod (kerRestrict σ hdisc')
  have hbij : Function.Bijective res := by
    refine ⟨?_, fun p ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      rcases Prod.ext_iff.mp hx with ⟨h₁, h₂⟩; ext z; by_cases hz : z ∈ S
      · exact congrFun (congrArg Subtype.val h₁) ⟨z, hz⟩
      · exact congrFun (congrArg Subtype.val h₂) ⟨z, hz⟩
    · let g (z : V) : ℝ := if hz : z ∈ S then p.1.1 ⟨z, hz⟩ else p.2.1 ⟨z, hz⟩
      have hgS : (fun a : S ↦ g a.1) = p.1.1 := funext fun a ↦ by simp [g, a.2]
      have hgSc : (fun b : (Sᶜ : Set V) ↦ g b.1) = p.2.1 := funext fun b ↦ by
        have hb : b.1 ∉ S := b.2; simp [g, hb]
      refine ⟨⟨g, funext fun z ↦ ?_⟩, Prod.ext (Subtype.ext hgS) (Subtype.ext hgSc)⟩
      by_cases hz : z ∈ S
      · rw [signedAdjLin_induce_eq_of_disconnect G σ S hdisc g ⟨z, hz⟩, hgS]
        exact congrFun p.1.2 ⟨z, hz⟩
      · rw [signedAdjLin_induce_eq_of_disconnect G σ (Sᶜ : Set V) hdisc' g ⟨z, hz⟩, hgSc]
        exact congrFun p.2.2 ⟨z, hz⟩
  rw [signedNullity_def, signedNullity_def, signedNullity_def,
    (LinearEquiv.ofBijective res hbij).finrank_eq, Module.finrank_prod]

/-- Additivity of signed rank across a vertex subset `S` with no edges to `Sᶜ`. -/
theorem signedRank_eq_add_of_disconnect {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    (hdisc : ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b) : signedRank G σ =
      signedRank (G.induce S) (induceSign σ S) +
        signedRank (G.induce (Sᶜ : Set V)) (induceSign σ (Sᶜ : Set V)) := by
  classical
  have hcard : Fintype.card S + Fintype.card (Sᶜ : Set V) = Fintype.card V := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl S)
  have hnull := signedNullity_eq_add_of_disconnect G σ S hdisc
  have hrn := signedRank_add_signedNullity G σ
  have hrn₁ := signedRank_add_signedNullity (G.induce S) (induceSign σ S)
  have hrn₂ := signedRank_add_signedNullity
    (G.induce (Sᶜ : Set V)) (induceSign σ (Sᶜ : Set V)); omega
end PendantAndDisconnect

/-! ### 3. Rank of a Signed Path -/
section SignedPath
private lemma two_le_of_mem_compl_zero_one {m : ℕ}
    (w : ({(0 : Fin (m + 2)), (1 : Fin (m + 2))}ᶜ : Set (Fin (m + 2)))) : 2 ≤ w.1.1 := by
  have h0 : w.1.1 ≠ 0 := fun h ↦ w.2 (by simp [Fin.ext_iff, h])
  have h1 : w.1.1 ≠ 1 := fun h ↦ w.2 (by simp [Fin.ext_iff, h]); omega
private def pathGraphInduceTailIso (m : ℕ) :
    (pathGraph (m + 2)).induce ({(0 : Fin (m + 2)), (1 : Fin (m + 2))}ᶜ : Set (Fin (m + 2))) ≃g
      pathGraph m where
  toFun w := ⟨w.1.1 - 2, by have := two_le_of_mem_compl_zero_one w; omega⟩
  invFun i := ⟨⟨i.1 + 2, by omega⟩, by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
    change ¬ (i.1 + 2 = 0 ∨ i.1 + 2 = 1); omega⟩
  left_inv w := by have := two_le_of_mem_compl_zero_one w; ext; dsimp only; omega
  right_inv i := by ext; dsimp only; omega
  map_rel_iff' {a b} := by
    have := two_le_of_mem_compl_zero_one a; have := two_le_of_mem_compl_zero_one b
    change (pathGraph m).Adj ⟨a.1.1 - 2, _⟩ ⟨b.1.1 - 2, _⟩ ↔ (pathGraph (m + 2)).Adj a.1 b.1
    rw [pathGraph_adj, pathGraph_adj]; dsimp only; omega
private lemma signedRank_pathGraph_all : ∀ (n : ℕ) (σ : Sym2 (Fin n) → ℤˣ),
    signedRank (pathGraph n) σ = if Odd n then n - 1 else n
  | 0, σ => by have h := signedRank_le_card (pathGraph 0) σ; simp at h ⊢; omega
  | 1, σ => by
    have hzero : signedAdjMatrix (pathGraph 1) σ = 0 := by
      ext i j; fin_cases i; fin_cases j; exact signedAdjMatrix_diag _ _ _
    rw [signedRank_def, hzero, Matrix.rank_zero]; simp
  | m + 2, σ => by
    classical
    let S : Set (Fin (m + 2)) := {(0 : Fin (m + 2)), (1 : Fin (m + 2))}ᶜ
    have hu : ∀ w : Fin (m + 2), (pathGraph (m + 2)).Adj 0 w ↔ w = 1 := fun w ↦ by
      rw [pathGraph_adj, Fin.ext_iff]; change 0 + 1 = w.1 ∨ w.1 + 1 = 0 ↔ w.1 = 1; omega
    let e := pathGraphInduceTailIso m
    let σ' : Sym2 (Fin m) → ℤˣ := fun ed ↦ induceSign σ S (ed.map e.symm)
    have hiso : signedRank ((pathGraph (m + 2)).induce S) (induceSign σ S) =
        signedRank (pathGraph m) σ' := signedRank_eq_of_iso e fun a b _ ↦ by
      change induceSign σ S (Sym2.map e.symm (Sym2.map e s(a, b))) = _; rw [Sym2.map_map]; simp
    rw [lemma_2_3 (pathGraph (m + 2)) σ hu, hiso, signedRank_pathGraph_all m σ']
    have hpar : Odd (m + 2) ↔ Odd m := by simp [parity_simps]
    by_cases hod : Odd m
    · have hod' : Odd (m + 2) := hpar.mpr hod
      rcases hod with ⟨k, rfl⟩; simp only [hod', ite_true, show Odd (2 * k + 1) from ⟨k, rfl⟩]
      omega
    · simp [hod, show ¬ Odd (m + 2) from mt hpar.mp hod]

/-- Rank of any signed path on `SimpleGraph.pathGraph n` ($n \ge 1$). -/
theorem lemma_2_1_pathGraph (n : ℕ) (hn : 1 ≤ n) (σ : Sym2 (Fin n) → ℤˣ) :
    signedRank (SimpleGraph.pathGraph n) σ = if Odd n then n - 1 else n := by
  cases n with | zero => omega | succ m => exact signedRank_pathGraph_all (m + 1) σ

/-- Isomorphism-invariant signed path rank formula for any $G \cong P_n$. -/
theorem lemma_2_1 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hP : IsPathGraph G) :
    signedRank G σ = if Odd (Fintype.card V) then Fintype.card V - 1 else Fintype.card V := by
  rw [isPathGraph_def] at hP; rcases hP with ⟨hn, ⟨e⟩⟩
  let σ' : Sym2 (Fin (Fintype.card V)) → ℤˣ := fun ed ↦ σ (ed.map e.symm)
  rw [signedRank_eq_of_iso e (σ₂ := σ') fun a b _ ↦ by
    change σ (Sym2.map e.symm (Sym2.map e s(a, b))) = σ s(a, b); rw [Sym2.map_map]; simp,
    lemma_2_1_pathGraph (Fintype.card V) hn σ']
end SignedPath

/-! ### 4. Rank of a Signed Cycle -/
section SignedCycle
private lemma cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      (u.1 + 1 = v.1 ∨ u.1 = 0 ∧ v.1 = n - 1) ∨ (v.1 + 1 = u.1 ∨ v.1 = 0 ∧ u.1 = n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  change (cycleGraph ((m + 1) + 2)).Adj u v ↔ _
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  have hstep (a b : Fin (m + 3)) : a = b + 1 ↔ b.1 + 1 = a.1 ∨ (a.1 = 0 ∧ b.1 = m + 2) := by
    rw [Fin.ext_iff, Fin.val_add]; change a.1 = (b.1 + 1) % (m + 3) ↔ _
    by_cases hb : b.1 < m + 2
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show b.1 = m + 2 by omega, Nat.mod_self]; omega
  rw [hstep u v, hstep v u, show m + 3 - 1 = m + 2 by omega]; tauto
private def cycleCanonSign (m : ℕ) (s : ℤˣ) : Sym2 (Fin (m + 3)) → ℤˣ :=
  fun e ↦ if e = s(0, Fin.last (m + 2)) then s else 1
private lemma cycleCanonSign_wrap (m : ℕ) (s : ℤˣ) :
    cycleCanonSign m s s(0, Fin.last (m + 2)) = s := by simp [cycleCanonSign]
private lemma cycleCanonSign_step (m : ℕ) (s : ℤˣ) {a b : Fin (m + 3)}
    (h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) : cycleCanonSign m s s(a, b) = 1 := by
  refine ite_eq_right_iff.mpr fun heq ↦ ?_; have ha := a.2; have hb := b.2
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at h1 h2 <;> omega
private def cyclePathProd {m : ℕ} (σ : Sym2 (Fin (m + 3)) → ℤˣ) : ∀ k : ℕ, k < m + 3 → ℤˣ
  | 0, _ => 1
  | k + 1, hk => cyclePathProd σ k (by omega) * σ s(⟨k, by omega⟩, ⟨k + 1, hk⟩)
private lemma exists_switching_cycleCanonSign (m : ℕ) (σ : Sym2 (Fin (m + 3)) → ℤˣ) :
    ∃ s : ℤˣ, IsSwitchingEquiv (cycleGraph (m + 3)) σ
      (cycleGraph (m + 3)) (cycleCanonSign m s) := by
  let χ : Fin (m + 3) → ℤˣ := fun u ↦ cyclePathProd σ u.1 u.2
  let s : ℤˣ := χ 0 * σ s(0, Fin.last (m + 2)) * χ (Fin.last (m + 2))
  have hu_sq (z : ℤˣ) : z * z = 1 := by obtain h | h := Int.units_eq_one_or z <;> simp [h]
  have hdir (u v : Fin (m + 3)) (h : u.1 + 1 = v.1 ∨ u.1 = 0 ∧ v.1 = m + 2) :
      cycleCanonSign m s s(u, v) = χ u * σ s(u, v) * χ v := by
    rcases u with ⟨u_val, hu_lt⟩; rcases v with ⟨v_val, hv_lt⟩; rcases h with rfl | ⟨rfl, rfl⟩
    · rw [cycleCanonSign_step m s (Or.inl rfl)]
      change (1 : ℤˣ) = cyclePathProd σ u_val hu_lt * σ s(⟨u_val, hu_lt⟩, ⟨u_val + 1, hv_lt⟩) *
        (cyclePathProd σ u_val hu_lt * σ s(⟨u_val, hu_lt⟩, ⟨u_val + 1, hv_lt⟩)); rw [hu_sq]
    · exact cycleCanonSign_wrap m s
  refine ⟨s, ?_⟩; rw [isSwitchingEquiv_def]; refine ⟨Iso.refl, χ, fun u v huv ↦ ?_⟩
  change cycleCanonSign m s s(u, v) = χ u * σ s(u, v) * χ v
  rw [cycleGraph_adj_iff_nat (by omega), show m + 3 - 1 = m + 2 by omega] at huv
  rcases huv with h | h
  · exact hdir u v h
  · rw [Sym2.eq_swap (a := u), hdir v u h, Sym2.eq_swap]; ac_rfl
private lemma isSignedBalanced_cycleCanonSign_iff (m : ℕ) (s : ℤˣ) :
    IsSignedBalanced (cycleGraph (m + 3)) (cycleCanonSign m s) ↔ s = 1 := by
  rw [isSignedBalanced_iff_exists_coloring]
  refine ⟨?_, fun h ↦ h ▸ ⟨fun _ ↦ 1, fun _ _ _ ↦ by simp [cycleCanonSign]⟩⟩; rintro ⟨ψ, hψ⟩
  have hconst : ∀ k : ℕ, (hk : k < m + 3) → ψ ⟨k, hk⟩ = ψ 0 := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih =>
      intro hk
      have hstep := hψ ((cycleGraph_adj_iff_nat (by omega) ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr
        (Or.inl (Or.inl rfl)))
      rw [cycleCanonSign_step m s (Or.inl rfl)] at hstep
      have heq : ψ ⟨k + 1, hk⟩ = ψ ⟨k, by omega⟩ := by
        obtain h1 | h1 := Int.units_eq_one_or (ψ ⟨k, by omega⟩) <;>
          obtain h2 | h2 := Int.units_eq_one_or (ψ ⟨k + 1, hk⟩) <;>
          (revert hstep; rw [h1, h2]; decide)
      rw [heq, ih (by omega)]
  have hwrap := hψ ((cycleGraph_adj_iff_nat (by omega) 0 (Fin.last (m + 2))).mpr
    (Or.inl (Or.inr ⟨rfl, rfl⟩)))
  rw [cycleCanonSign_wrap m s, show ψ (Fin.last (m + 2)) = ψ 0 from hconst (m + 2) (by omega)]
    at hwrap
  obtain h1 | h1 := Int.units_eq_one_or (ψ 0) <;> simpa [h1] using hwrap
private lemma signedAdjLin_eq_of_two_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : Sym2 V → ℤˣ) {u a b : V} (hab : a ≠ b) (hN : ∀ v, G.Adj u v ↔ v = a ∨ v = b)
    (x : V → ℝ) :
    signedAdjLin G σ x u = ((σ s(u, a) : ℤ) : ℝ) * x a + ((σ s(u, b) : ℤ) : ℝ) * x b := by
  classical
  have hsub : ({a, b} : Finset V).sum (fun v ↦ signedAdjMatrix G σ u v * x v) =
      ∑ v : V, signedAdjMatrix G σ u v * x v :=
    Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
      rw [signedAdjMatrix_apply_of_not_adj (by rw [hN]; simpa using hv), zero_mul]
  rw [signedAdjLin_apply, ← hsub, Finset.sum_pair hab,
    signedAdjMatrix_apply_of_adj ((hN a).mpr (Or.inl rfl)),
    signedAdjMatrix_apply_of_adj ((hN b).mpr (Or.inr rfl))]
private lemma cycleCanonSign_adjLin_cases (m : ℕ) (s : ℤˣ) (x : Fin (m + 3) → ℝ) :
    (signedAdjLin (cycleGraph (m + 3)) (cycleCanonSign m s) x 0 =
      ((s : ℤ) : ℝ) * x (Fin.last (m + 2)) + x 1) ∧
    (signedAdjLin (cycleGraph (m + 3)) (cycleCanonSign m s) x (Fin.last (m + 2)) =
      x ⟨m + 1, by omega⟩ + ((s : ℤ) : ℝ) * x 0) ∧
    (∀ j : ℕ, (hj : j + 2 < m + 3) →
      signedAdjLin (cycleGraph (m + 3)) (cycleCanonSign m s) x ⟨j + 1, by omega⟩ =
        x ⟨j, by omega⟩ + x ⟨j + 2, hj⟩) := by
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · rw [signedAdjLin_eq_of_two_neighbors (cycleCanonSign m s) (u := 0)
      (a := Fin.last (m + 2)) (b := 1) (by simp [Fin.ext_iff]) (fun ⟨v, hv⟩ ↦ by
        rw [cycleGraph_adj_iff_nat (by omega), Fin.ext_iff, Fin.ext_iff]
        change (0 + 1 = v ∨ 0 = 0 ∧ v = m + 3 - 1) ∨ (v + 1 = 0 ∨ v = 0 ∧ 0 = m + 3 - 1) ↔
          v = m + 2 ∨ v = 1; omega),
      cycleCanonSign_wrap, cycleCanonSign_step m s
        (Or.inl (rfl : (0 : Fin (m + 3)).1 + 1 = (1 : Fin (m + 3)).1))]; simp
  · rw [signedAdjLin_eq_of_two_neighbors (cycleCanonSign m s) (a := ⟨m + 1, by omega⟩) (b := 0)
      (by simp [Fin.ext_iff]) (fun v ↦ by
        rw [cycleGraph_adj_iff_nat (by omega), Fin.ext_iff, Fin.ext_iff]
        have := v.2; simp only [Fin.val_last, Fin.val_zero]; omega),
      cycleCanonSign_step m s (Or.inr rfl), Sym2.eq_swap (a := Fin.last (m + 2)) (b := 0),
      cycleCanonSign_wrap]; simp
  · rw [signedAdjLin_eq_of_two_neighbors (cycleCanonSign m s) (a := ⟨j, by omega⟩)
      (b := ⟨j + 2, hj⟩) (by simp [Fin.ext_iff]) (fun v ↦ by
        rw [cycleGraph_adj_iff_nat (by omega), Fin.ext_iff, Fin.ext_iff]; dsimp only; omega),
      cycleCanonSign_step m s (Or.inr rfl), cycleCanonSign_step m s (Or.inl rfl)]; simp
private lemma cycle_ker_coords {m : ℕ} {s : ℤˣ} {x : Fin (m + 3) → ℝ}
    (hx : x ∈ LinearMap.ker (signedAdjLin (cycleGraph (m + 3)) (cycleCanonSign m s))) :
    (((s : ℤ) : ℝ) * x (Fin.last (m + 2)) + x 1 = 0) ∧
    (x ⟨m + 1, by omega⟩ + ((s : ℤ) : ℝ) * x 0 = 0) ∧
    (∀ k : ℕ, (hk : 2 * k < m + 3) → x ⟨2 * k, hk⟩ = (-1 : ℝ) ^ k * x 0) ∧
    (∀ k : ℕ, (hk : 2 * k + 1 < m + 3) → x ⟨2 * k + 1, hk⟩ = (-1 : ℝ) ^ k * x 1) := by
  rcases cycleCanonSign_adjLin_cases m s x with ⟨h0, hl, hj⟩
  have hstep (j : ℕ) (hjn : j + 2 < m + 3) : x ⟨j + 2, hjn⟩ = -x ⟨j, by omega⟩ := by
    have hxj : x ⟨j, by omega⟩ + x ⟨j + 2, hjn⟩ = 0 := by
      simpa [hj j hjn] using congrFun hx ⟨j + 1, by omega⟩
    linarith
  refine ⟨by simpa [h0] using congrFun hx 0,
    by simpa [hl] using congrFun hx (Fin.last (m + 2)), ?_, ?_⟩ <;>
    (intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      first
      | (rw [show (⟨2 * (k + 1), hk⟩ : Fin (m + 3)) = ⟨2 * k + 2, by omega⟩ by ext; dsimp; omega,
          hstep (2 * k) (by omega), ih (by omega), pow_succ]; ring)
      | (rw [show (⟨2 * (k + 1) + 1, hk⟩ : Fin (m + 3)) = ⟨(2 * k + 1) + 2, by omega⟩ by
          ext; dsimp; omega, hstep (2 * k + 1) (by omega), ih (by omega), pow_succ]; ring))
private noncomputable def cycleKerEval (m : ℕ) (s : ℤˣ) :
    LinearMap.ker (signedAdjLin (cycleGraph (m + 3)) (cycleCanonSign m s)) →ₗ[ℝ] (ℝ × ℝ) :=
  { toFun := fun x ↦ (x.1 0, x.1 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma cycleKerEval_injective (m : ℕ) (s : ℤˣ) :
    Function.Injective (cycleKerEval m s) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  rcases cycle_ker_coords x.2 with ⟨_, _, heven, hodd⟩
  ext u; change x.1 u = 0; rcases Nat.even_or_odd' u.1 with ⟨k, hk | hk⟩
  · rw [show u = ⟨2 * k, by omega⟩ from Fin.ext hk, heven k (by omega),
      show x.1 0 = 0 from congrArg Prod.fst hx, mul_zero]
  · rw [show u = ⟨2 * k + 1, by omega⟩ from Fin.ext hk, hodd k (by omega),
      show x.1 1 = 0 from congrArg Prod.snd hx, mul_zero]
private lemma signedRank_cycleCanonSign_nonsingular (m : ℕ) (s : ℤˣ)
    (hcond : ∀ d : ℕ, m + 3 = 2 * d → (-1 : ℝ) ^ (d - 1) + ((s : ℤ) : ℝ) ≠ 0) :
    signedRank (cycleGraph (m + 3)) (cycleCanonSign m s) = m + 3 := by
  let sr : ℝ := ((s : ℤ) : ℝ)
  have hs_sq : sr * sr = 1 := by obtain h | h := Int.units_eq_one_or s <;> simp [sr, h]
  have hs_ne : sr ≠ 0 := fun h0 ↦ by simp [h0] at hs_sq
  have hker : LinearMap.ker (signedAdjLin (cycleGraph (m + 3)) (cycleCanonSign m s)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    rcases cycle_ker_coords hx with ⟨eq0, eql, heven, hodd⟩
    change sr * x (Fin.last (m + 2)) + x 1 = 0 at eq0
    change x ⟨m + 1, by omega⟩ + sr * x 0 = 0 at eql
    have hx01 : x 0 = 0 ∧ x 1 = 0 := by
      rcases Nat.even_or_odd' (m + 3) with ⟨d, hd | hd⟩
      · have hnz : (-1 : ℝ) ^ (d - 1) + sr ≠ 0 := hcond d hd
        rw [show Fin.last (m + 2) = ⟨2 * (d - 1) + 1, by omega⟩ by ext; dsimp; omega,
          hodd (d - 1) (by omega)] at eq0
        rw [show (⟨m + 1, by omega⟩ : Fin (m + 3)) = ⟨2 * (d - 1), by omega⟩ by ext; dsimp; omega,
          heven (d - 1) (by omega)] at eql
        have hx0 : x 0 = 0 := (mul_eq_zero.mp (by linear_combination eql :
          ((-1 : ℝ) ^ (d - 1) + sr) * x 0 = 0)).resolve_left hnz
        have hx1_mul : (sr * ((-1 : ℝ) ^ (d - 1) + sr)) * x 1 = 0 := by
          linear_combination eq0 + x 1 * hs_sq
        exact ⟨hx0, (mul_eq_zero.mp hx1_mul).resolve_left (mul_ne_zero hs_ne hnz)⟩
      · rw [show Fin.last (m + 2) = ⟨2 * d, by omega⟩ by ext; dsimp; omega,
          heven d (by omega), show d = (d - 1) + 1 by omega, pow_succ] at eq0
        rw [show (⟨m + 1, by omega⟩ : Fin (m + 3)) = ⟨2 * (d - 1) + 1, by omega⟩ by
          ext; dsimp; omega, hodd (d - 1) (by omega)] at eql
        have hpm : ((-1 : ℝ) ^ (d - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hx0_mul : (2 * sr) * x 0 = 0 := by
          linear_combination eql - (-1 : ℝ) ^ (d - 1) * eq0 - sr * x 0 * hpm
        have hx0 := (mul_eq_zero.mp hx0_mul).resolve_left (mul_ne_zero two_ne_zero hs_ne)
        exact ⟨hx0, by rw [show x 1 = sr * (-1 : ℝ) ^ (d - 1) * x 0 by linear_combination eq0,
          hx0, mul_zero]⟩
    exact congrArg Subtype.val (cycleKerEval_injective m s
      (Prod.ext hx01.1 hx01.2 : cycleKerEval m s ⟨x, hx⟩ = cycleKerEval m s 0))
  have hrn := signedRank_add_signedNullity (cycleGraph (m + 3)) (cycleCanonSign m s)
  rw [signedNullity_def, hker, finrank_bot, add_zero, Fintype.card_fin] at hrn; exact hrn
private lemma signedRank_cycleCanonSign_singular {m d : ℕ} (hm : m + 3 = 2 * d) (s : ℤˣ)
    (hzero : (-1 : ℝ) ^ (d - 1) + ((s : ℤ) : ℝ) = 0) :
    signedRank (cycleGraph (m + 3)) (cycleCanonSign m s) = m + 1 := by
  let sr : ℝ := ((s : ℤ) : ℝ)
  have hs_sq : sr * sr = 1 := by obtain h | h := Int.units_eq_one_or s <;> simp [sr, h]
  have hsurj : Function.Surjective (cycleKerEval m s) := fun p ↦ by
    let bv (u : Fin (m + 3)) : ℝ := (-1 : ℝ) ^ (u.1 / 2) * (if u.1 % 2 = 0 then p.1 else p.2)
    refine ⟨⟨bv, ?_⟩, by ext <;> simp [cycleKerEval, bv]⟩
    rcases cycleCanonSign_adjLin_cases m s bv with ⟨h0, hl, hj⟩; ext u; by_cases hu0 : u.1 = 0
    · rw [show u = 0 from Fin.ext hu0, h0, Pi.zero_apply]
      simp only [bv, show (Fin.last (m + 2)).val / 2 = d - 1 by simp; omega,
        show (Fin.last (m + 2)).val % 2 = 1 by simp; omega,
        show (1 : Fin (m + 3)).val = 1 from rfl, show (1 : ℕ) % 2 = 0 ↔ False by decide,
        show (1 : ℕ) / 2 = 0 by decide, ite_false, pow_zero, one_mul]
      change sr * ((-1 : ℝ) ^ (d - 1) * p.2) + p.2 = 0
      linear_combination sr * p.2 * hzero - p.2 * hs_sq
    · by_cases hul : u.1 = m + 2
      · rw [show u = Fin.last (m + 2) from Fin.ext hul, hl, Pi.zero_apply]
        simp only [bv, show (m + 1) / 2 = d - 1 by omega, show (m + 1) % 2 = 0 by omega,
          ite_true, Fin.val_zero, Nat.zero_div, Nat.zero_mod, pow_zero, one_mul]
        linear_combination p.1 * hzero
      · rw [show u = ⟨(u.1 - 1) + 1, by omega⟩ by ext; dsimp; omega,
          hj (u.1 - 1) (by have := u.2; omega), Pi.zero_apply]
        simp only [bv, show ((u.1 - 1) + 2) / 2 = (u.1 - 1) / 2 + 1 by omega,
          show ((u.1 - 1) + 2) % 2 = (u.1 - 1) % 2 by omega, pow_succ]; ring
  have hrn := signedRank_add_signedNullity (cycleGraph (m + 3)) (cycleCanonSign m s)
  rw [signedNullity_def,
    (LinearEquiv.ofBijective (cycleKerEval m s) ⟨cycleKerEval_injective m s, hsurj⟩).finrank_eq,
    Module.finrank_prod, Module.finrank_self, Fintype.card_fin] at hrn; omega

/-- Rank of a balanced signed cycle on `SimpleGraph.cycleGraph n` ($n \ge 3$). -/
theorem lemma_2_2_a_cycleGraph {n : ℕ} (hn : 3 ≤ n) (σ : Sym2 (Fin n) → ℤˣ)
    (hbal : IsSignedBalanced (SimpleGraph.cycleGraph n) σ) :
    signedRank (SimpleGraph.cycleGraph n) σ = if n % 4 = 0 then n - 2 else n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rcases exists_switching_cycleCanonSign m σ with ⟨s, hsw⟩
  have hs := (isSignedBalanced_cycleCanonSign_iff m s).mp (hsw.isSignedBalanced_iff.mp hbal)
  subst hs; rw [hsw.signedRank_eq]; by_cases hmod : (m + 3) % 4 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hmod).elim]
    have hod : Odd (2 * ((m + 3) / 4) - 1) := ⟨(m + 3) / 4 - 1, by omega⟩
    exact signedRank_cycleCanonSign_singular (d := 2 * ((m + 3) / 4)) (by omega) 1
      (by rw [hod.neg_one_pow]; norm_num)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmod h).elim]
    refine signedRank_cycleCanonSign_nonsingular m 1 fun d hd ↦ ?_
    rw [(Nat.even_iff.mpr (by omega : (d - 1) % 2 = 0)).neg_one_pow]; norm_num

/-- Rank of an unbalanced signed cycle on `SimpleGraph.cycleGraph n` ($n \ge 3$). -/
theorem lemma_2_2_b_cycleGraph {n : ℕ} (hn : 3 ≤ n) (σ : Sym2 (Fin n) → ℤˣ)
    (hunbal : ¬ IsSignedBalanced (SimpleGraph.cycleGraph n) σ) :
    signedRank (SimpleGraph.cycleGraph n) σ = if n % 4 = 2 then n - 2 else n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rcases exists_switching_cycleCanonSign m σ with ⟨s, hsw⟩
  have hs : s = -1 := (Int.units_eq_one_or s).resolve_left fun h1 ↦
    hunbal (hsw.isSignedBalanced_iff.mpr ((isSignedBalanced_cycleCanonSign_iff m s).mpr h1))
  subst hs; rw [hsw.signedRank_eq]; by_cases hmod : (m + 3) % 4 = 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hmod).elim]
    have hev : Even (2 * ((m + 3) / 4) + 1 - 1) := ⟨(m + 3) / 4, by omega⟩
    exact signedRank_cycleCanonSign_singular (d := 2 * ((m + 3) / 4) + 1) (by omega) (-1)
      (by rw [hev.neg_one_pow]; norm_num)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmod h).elim]
    refine signedRank_cycleCanonSign_nonsingular m (-1) fun d hd ↦ ?_
    rw [(Nat.odd_iff.mpr (by omega : (d - 1) % 2 = 1)).neg_one_pow]; norm_num

private lemma exists_cycleGraph_switching {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : Sym2 V → ℤˣ) (hC : IsCycleGraph G) :
    ∃ (_ : 3 ≤ Fintype.card V) (σ' : Sym2 (Fin (Fintype.card V)) → ℤˣ),
      IsSwitchingEquiv G σ (cycleGraph (Fintype.card V)) σ' := by
  rw [isCycleGraph_def] at hC; rcases hC with ⟨hn, ⟨e⟩⟩
  refine ⟨hn, fun ed ↦ σ (ed.map e.symm), by rw [isSwitchingEquiv_def]; exact ⟨e, fun _ ↦ 1,
    fun u v _ ↦ by change σ (Sym2.map e.symm (Sym2.map e s(u, v))) = _; rw [Sym2.map_map]; simp⟩⟩

/-- Isomorphism-invariant rank formula for a balanced signed cycle $G \cong C_n$. -/
theorem lemma_2_2_a {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hC : IsCycleGraph G) (hbal : IsSignedBalanced G σ) :
    signedRank G σ = if Fintype.card V % 4 = 0 then Fintype.card V - 2 else Fintype.card V := by
  rcases exists_cycleGraph_switching σ hC with ⟨hn, σ', hsw⟩
  rw [hsw.signedRank_eq]; exact lemma_2_2_a_cycleGraph hn σ' (hsw.isSignedBalanced_iff.mp hbal)

/-- Isomorphism-invariant rank formula for an unbalanced signed cycle $G \cong C_n$. -/
theorem lemma_2_2_b {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hC : IsCycleGraph G) (hunbal : ¬ IsSignedBalanced G σ) :
    signedRank G σ = if Fintype.card V % 4 = 2 then Fintype.card V - 2 else Fintype.card V := by
  rcases exists_cycleGraph_switching σ hC with ⟨hn, σ', hsw⟩; rw [hsw.signedRank_eq]
  exact lemma_2_2_b_cycleGraph hn σ' fun hb ↦ hunbal (hsw.isSignedBalanced_iff.mpr hb)

/-- **Lemma 2.2** (`\label{le:2.2}`, lines 128–134): bundled rank characterization for a signed
cycle $(C_n, \sigma)$ in both the balanced and unbalanced cases. -/
theorem lemma_2_2 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hC : IsCycleGraph G) :
    (IsSignedBalanced G σ →
      signedRank G σ = if Fintype.card V % 4 = 0 then Fintype.card V - 2 else Fintype.card V) ∧
    (¬ IsSignedBalanced G σ →
      signedRank G σ = if Fintype.card V % 4 = 2 then Fintype.card V - 2 else Fintype.card V) :=
  ⟨lemma_2_2_a G σ hC, lemma_2_2_b G σ hC⟩
end SignedCycle

/-! ### 5. Shortest Cycles and External Neighbors -/
section ShortestCycle
private lemma mem_edges_of_length_eq_one {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.length = 1) : s(u, v) ∈ p.edges := by
  rcases p with _ | ⟨_, _ | _⟩ <;> [simp at h; simp; (simp only [Walk.length_cons] at h; omega)]
private lemma mem_edges_of_adj_mem_shortest_cycle {V : Type*} {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = G.girth) {x y : V} (hx : x ∈ c.support)
    (hy : y ∈ c.support) (hadj : G.Adj x y) : s(x, y) ∈ c.edges := by
  classical
  have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  have hy' : y ∈ (c.rotate x hx).support := (c.mem_support_rotate_iff x hx).mpr hy
  let p₁ : G.Walk x y := (c.rotate x hx).takeUntil y hy'
  let p₂ : G.Walk y x := (c.rotate x hx).dropUntil y hy'
  have happ : p₁.append p₂ = c.rotate x hx := (c.rotate x hx).take_spec hy'
  have hp₁_nnil : ¬ p₁.Nil := Walk.not_nil_of_ne hadj.ne
  have hp₂ : p₂.IsPath := (happ ▸ hc').isPath_of_append_right hp₁_nnil
  by_cases hmem : s(x, y) ∈ p₂.edges
  · exact (c.rotate_edges x hx).perm.mem_iff.mp
      ((c.rotate x hx).edges_dropUntil_subset_edges hy' hmem)
  · have hgirth := ((Walk.cons_isCycle_iff p₂ hadj).mpr ⟨hp₂, hmem⟩).girth_le_length
    have hl := congrArg Walk.length happ; rw [Walk.length_append, Walk.length_rotate, hlen] at hl
    have hp₁_pos := Nat.one_le_iff_ne_zero.mpr (Walk.length_eq_zero_iff.not.mpr hp₁_nnil)
    have hp₁_len : p₁.length = 1 := by rw [Walk.length_cons] at hgirth; omega
    exact (c.rotate_edges x hx).perm.mem_iff.mp
      ((c.rotate x hx).edges_takeUntil_subset_edges hy' (mem_edges_of_length_eq_one hp₁_len))

/-- Any shortest cycle $C$ of length $g = \mathrm{girth}(G)$ is chordless (`G[V(C)] ≃g C_g`). -/
theorem shortest_cycle_isCycleGraph {V : Type*} {G : SimpleGraph V} (hAcyc : ¬ G.IsAcyclic)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = G.girth) :
    Nonempty (G.induce {v : V | v ∈ c.support} ≃g SimpleGraph.cycleGraph G.girth) := by
  have hg : 3 ≤ G.girth := three_le_girth hAcyc
  let f (i : Fin G.girth) : {v : V | v ∈ c.support} := ⟨c.getVert i.1, c.getVert_mem_support i.1⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hi : i.1 ≤ c.length - 1 := by have := i.2; omega
    have hj : j.1 ≤ c.length - 1 := by have := j.2; omega
    exact Fin.ext (hc.getVert_injOn' hi hj (congrArg Subtype.val hij))
  have hf_surj : Function.Surjective f := fun ⟨v, hv⟩ ↦ by
    rcases Walk.mem_support_iff_exists_getVert.mp hv with ⟨k, hkv, hk⟩
    by_cases hlt : k < G.girth
    · exact ⟨⟨k, hlt⟩, Subtype.ext hkv⟩
    · have hv0 : c.getVert 0 = v := by
        rw [← hkv, show k = c.length by omega, Walk.getVert_length, Walk.getVert_zero]
      exact ⟨⟨0, by omega⟩, Subtype.ext hv0⟩
  have hadj_dir (i j : Fin G.girth) (h : i.1 + 1 = j.1 ∨ i.1 = 0 ∧ j.1 = G.girth - 1) :
      G.Adj (f i).1 (f j).1 := by
    rcases h with h1 | ⟨hi0, hjn⟩
    · dsimp only [f]; rw [← h1]; have := j.2; exact c.adj_getVert_succ (by omega)
    · dsimp only [f]; rw [hi0, hjn, Walk.getVert_zero, ← hlen]
      have hsucc := c.adj_getVert_succ (i := c.length - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at hsucc; exact hsucc.symm
  refine ⟨({
    toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    map_rel_iff' := fun {i j} ↦ by
      change G.Adj (f i).1 (f j).1 ↔ (cycleGraph G.girth).Adj i j
      refine ⟨fun hadj ↦ ?_, fun hij ↦ ?_⟩
      · have hmem := mem_edges_of_adj_mem_shortest_cycle hc hlen (f i).2 (f j).2 hadj
        rw [Walk.edges, List.mem_map] at hmem; rcases hmem with ⟨d, hd, hdeq⟩
        rcases List.mem_iff_getElem.mp hd with ⟨k, hk, rfl⟩
        rw [Walk.darts_getElem_eq_getVert k hk] at hdeq
        have hk_lt : k < G.girth := by rwa [Walk.length_darts, hlen] at hk
        let k₁ : Fin G.girth := ⟨k, hk_lt⟩
        let k₂ : Fin G.girth := if hk1 : k + 1 < G.girth then ⟨k + 1, hk1⟩ else ⟨0, by omega⟩
        have hk₂_vert : (f k₂).1 = c.getVert (k + 1) := by
          dsimp only [f, k₂]; split_ifs with hk1 <;>
            [rfl; rw [show k + 1 = c.length by omega, Walk.getVert_length, Walk.getVert_zero]]
        have hk_adj : (cycleGraph G.girth).Adj k₁ k₂ := by
          rw [cycleGraph_adj_iff_nat hg]; dsimp only [k₁, k₂]; split_ifs with hk1 <;>
            [exact Or.inl (Or.inl rfl); exact Or.inr (Or.inr ⟨rfl, by omega⟩)]
        change s(c.getVert k, c.getVert (k + 1)) = s((f i).1, (f j).1) at hdeq
        rw [← hk₂_vert] at hdeq; change s((f k₁).1, (f k₂).1) = s((f i).1, (f j).1) at hdeq
        rcases Sym2.eq_iff.mp hdeq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [← hf_inj (Subtype.ext h1), ← hf_inj (Subtype.ext h2)]
        exacts [hk_adj, hk_adj.symm]
      · rw [cycleGraph_adj_iff_nat hg] at hij; rcases hij with h | h
        exacts [hadj_dir i j h, (hadj_dir j i h).symm]
  } : cycleGraph G.girth ≃g G.induce {v : V | v ∈ c.support}).symm⟩

/-- Induced-cycle predicate and cardinality for a shortest cycle (`c.length = G.girth`). -/
theorem shortest_cycle_induce_isCycleGraph {V : Type*} {G : SimpleGraph V}
    (hAcyc : ¬ G.IsAcyclic) {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hlen : c.length = G.girth) [Fintype {v : V | v ∈ c.support}] :
    IsCycleGraph (G.induce {v : V | v ∈ c.support}) ∧
      Fintype.card {v : V | v ∈ c.support} = G.girth := by
  rcases shortest_cycle_isCycleGraph hAcyc hc hlen with ⟨e⟩
  have hcard : Fintype.card {v : V | v ∈ c.support} = G.girth := by
    simpa using Fintype.card_congr e.toEquiv
  exact ⟨by rw [isCycleGraph_def, hcard]; exact ⟨three_le_girth hAcyc, ⟨e⟩⟩, hcard⟩
private lemma girth_le_length_add_two_of_avoid {V : Type*} {G : SimpleGraph V}
    {x y u : V} {p : G.Walk x y} (hp : p.IsPath) (hxy : x ≠ y) (hu : u ∉ p.support)
    (hux : G.Adj u x) (huy : G.Adj u y) : G.girth ≤ p.length + 2 := by
  let q : G.Walk x u := p.concat huy.symm
  have hq_edge : s(u, x) ∉ q.edges := by
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (hmem | heq)
    · exact hu (p.fst_mem_support_of_mem_edges hmem)
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hxy'⟩
      exacts [hu p.start_mem_support, hxy hxy']
  have hle := ((Walk.cons_isCycle_iff q hux).mpr ⟨hp.concat hu huy.symm, hq_edge⟩).girth_le_length
  rwa [Walk.length_cons, Walk.length_concat] at hle

/-- If $u \notin V(C)$ has two distinct neighbors on a shortest cycle $C$, then
$\mathrm{girth}(G) \in \{3, 4\}$. -/
theorem lemma_2_7 {V : Type*} {G : SimpleGraph V} (hAcyc : ¬ G.IsAcyclic)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = G.girth)
    {u : V} (hu : u ∉ c.support) {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support)
    (hxy : x ≠ y) (hux : G.Adj u x) (huy : G.Adj u y) : G.girth = 3 ∨ G.girth = 4 := by
  classical
  have hg := three_le_girth hAcyc; have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  have hy' : y ∈ (c.rotate x hx).support := (c.mem_support_rotate_iff x hx).mpr hy
  have hu' : u ∉ (c.rotate x hx).support := fun h ↦ hu ((c.mem_support_rotate_iff x hx).mp h)
  let p₁ : G.Walk x y := (c.rotate x hx).takeUntil y hy'
  let p₂ : G.Walk y x := (c.rotate x hx).dropUntil y hy'
  have happ : p₁.append p₂ = c.rotate x hx := (c.rotate x hx).take_spec hy'
  have hp₁ : p₁.IsPath := hc'.isPath_takeUntil hy'
  have hp₂ : p₂.IsPath := (happ ▸ hc').isPath_of_append_right (Walk.not_nil_of_ne hxy)
  have hb₁ := girth_le_length_add_two_of_avoid hp₁ hxy
    (fun h ↦ hu' ((c.rotate x hx).support_takeUntil_subset_support hy' h)) hux huy
  have hb₂ := girth_le_length_add_two_of_avoid hp₂.reverse hxy
    (by rw [Walk.support_reverse, List.mem_reverse]
        exact fun h ↦ hu' ((c.rotate x hx).support_dropUntil_subset_support hy' h)) hux huy
  rw [Walk.length_reverse] at hb₂
  have hl := congrArg Walk.length happ; rw [Walk.length_append, Walk.length_rotate, hlen] at hl
  omega

/-- Cardinality form of the external-neighbor girth bound (`|N_C(u)| ≥ 2`). -/
theorem lemma_2_7_ncard {V : Type*} {G : SimpleGraph V} (hAcyc : ¬ G.IsAcyclic)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = G.girth) {u : V}
    (hu : u ∉ c.support) (hN : 2 ≤ ({w : V | w ∈ c.support ∧ G.Adj u w}).ncard) :
    G.girth = 3 ∨ G.girth = 4 := by
  rcases (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hN).1 with
    ⟨x, ⟨hx, hux⟩, y, ⟨hy, huy⟩, hxy⟩
  exact lemma_2_7 hAcyc hc hlen hu hx hy hxy hux huy
end ShortestCycle
end Papers.arxiv_2109_02830
