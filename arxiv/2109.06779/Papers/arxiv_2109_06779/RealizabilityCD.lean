module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ulrickson, "Autonomous Domination",
   arXiv:2109.06779 (v1), https://arxiv.org/abs/2109.06779. Original paper copyright (c) 2021
   Peter Ulrickson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2109_06779.ComputationalMethods

/-!
# Realizability Families $\mathcal{C}_{m,n}$ and $\mathcal{D}_{m,n}$

Defines the Section 7 graph families $\mathcal{C}_{m,n}$ and $\mathcal{D}_{m,n}$ from
Peter Ulrickson, "Autonomous Domination" (`arXiv:2109.06779v1`), computes their domination,
eternal domination, and autonomous domination numbers under standard Lean axioms, and records
boundary witnesses showing sharpness of the parameter positivity hypotheses.

## Main declarations

- **Family $\mathcal{C}_{m,n}$**:
  `Papers.arxiv_2109_06779.GraphCVertex`,
  `Papers.arxiv_2109_06779.graphCVertexEquiv`,
  `Papers.arxiv_2109_06779.card_graphCVertex`,
  `Papers.arxiv_2109_06779.graphC`,
  `Papers.arxiv_2109_06779.graphC_adj`,
  `Papers.arxiv_2109_06779.dominationNumber_graphC`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_graphC`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphC`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_graphC_two_zero`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphC_two_zero`.
- **Family $\mathcal{D}_{m,n}$**:
  `Papers.arxiv_2109_06779.GraphDVertex`,
  `Papers.arxiv_2109_06779.graphDVertexEquiv`,
  `Papers.arxiv_2109_06779.card_graphDVertex`,
  `Papers.arxiv_2109_06779.graphD`,
  `Papers.arxiv_2109_06779.graphD_adj`,
  `Papers.arxiv_2109_06779.dominationNumber_graphD`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_graphD`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphD`,
  `Papers.arxiv_2109_06779.dominationNumber_graphD_zero_one`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphD_zero_two`,
  `Papers.arxiv_2109_06779.dominationNumber_graphD_one_zero`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_graphD_one_zero`.

## Source correspondence

Formalizes the definitions and parameter propositions for $\mathcal{C}_{m,n}$ and
$\mathcal{D}_{m,n}$ in Section 7 of `autonomousDomination.tex`
(`arXiv:2109.06779v1`):
- $\mathcal{C}_{m,n}$ (`autonomousDomination.tex:567-599`): `graphC`, `dominationNumber_graphC`,
  `eternalDominationNumber_graphC`, `autonomousDominationNumber_graphC`.
- $\mathcal{D}_{m,n}$ (`autonomousDomination.tex:601-631`): `graphD`, `dominationNumber_graphD`,
  `eternalDominationNumber_graphD`, `autonomousDominationNumber_graphD`.

## Formalization Notes

None for the statements formalized in this module under positive index parameters
($m \ge 2, n \ge 1$ for $\mathcal{C}_{m,n}$ and $m \ge 1, n \ge 1$ for $\mathcal{D}_{m,n}$).
In the proof for $\mathcal{C}_{m,n}$ (`autonomousDomination.tex:595`), the intermediate witness
set implicitly assumes $k \ge n + 1$, whereas $m + 1 \le k \le n$ also occurs; the formalization
avoids this case split by swapping leaves out directly. Boundary witnesses for $n = 0$
($\mathcal{C}_{2,0}$ and $\mathcal{D}_{1,0}$) and $m = 0$ ($\mathcal{D}_{0,1}$ and
$\mathcal{D}_{0,2}$) document the positivity hypotheses.
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph

/-! ### 0. Shared Guard-Step Helpers -/

section Helpers

private lemma adjDom_step {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (haut : IsAutonomousDominatingSet G (S : Set V)) {u v : V} (hu : u ∈ S) (hv : v ∉ S)
    (hadj : G.Adj u v)
    (hdom : G.IsDominatingSet ((insert v (S.erase u) : Finset V) : Set V)) :
    IsAutonomousDominatingSet G ((insert v (S.erase u) : Finset V) : Set V) :=
  haut.of_reflTransGen (Relation.ReflTransGen.single
    ((G.adjacentDominatingSets_iff _ _).mpr ⟨haut.isDominatingSet, hdom,
      (G.adjacentSets_coe_iff S (insert v (S.erase u))).mpr ⟨u, hu, v, hv, hadj, rfl⟩⟩))

private lemma card_insert_erase {V : Type*} [DecidableEq V] {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∉ S) : (insert v (S.erase u)).card = S.card := by
  rw [Finset.card_insert_of_notMem (fun hm ↦ hv (Finset.mem_of_mem_erase hm)),
    Finset.card_erase_of_mem hu]
  exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨u, hu⟩)

private lemma isDominatingSet_insert_erase {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) {u v : V} (hadjuv : G.Adj u v)
    (hcover : ∀ w : V, w ∉ insert v (S.erase u) → G.Adj w u →
      ∃ y ∈ insert v (S.erase u), G.Adj w y) :
    G.IsDominatingSet ((insert v (S.erase u) : Finset V) : Set V) := by
  refine (G.isDominatingSet_iff _).mpr fun w hw ↦ ?_
  have hw' : w ∉ insert v (S.erase u) := Finset.mem_coe.not.mp hw
  by_cases hwu : w = u
  · subst hwu; exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hadjuv⟩
  · have hwS : w ∉ (S : Set V) := fun hm ↦
      hw' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, Finset.mem_coe.mp hm⟩))
    obtain ⟨z, hzS, hadj⟩ := (G.isDominatingSet_iff (S : Set V)).mp hS w hwS
    by_cases hzu : z = u
    · subst hzu
      obtain ⟨y, hy, hadjy⟩ := hcover w hw' hadj
      exact ⟨y, Finset.mem_coe.mpr hy, hadjy⟩
    · exact ⟨z, Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, Finset.mem_coe.mp hzS⟩)), hadj⟩

end Helpers

/-! ### 1. Family $\mathcal{C}_{m,n}$ -/

section FamilyC

/-- Vertices of $\mathcal{C}_{m,n}$: two universal hub vertices `a i` (`i : Fin 2`), `m` pendant
vertices `b j` (`j : Fin m`), and `n` clique vertices `c k` (`k : Fin n`). -/
inductive GraphCVertex (m n : ℕ) : Type
  | a (i : Fin 2)
  | b (j : Fin m)
  | c (k : Fin n)
  deriving DecidableEq

/-- Equivalence between `GraphCVertex m n` and `Fin 2 ⊕ Fin m ⊕ Fin n`. -/
def graphCVertexEquiv (m n : ℕ) :
    GraphCVertex m n ≃ Fin 2 ⊕ Fin m ⊕ Fin n where
  toFun
    | .a i => .inl i
    | .b j => .inr (.inl j)
    | .c k => .inr (.inr k)
  invFun
    | .inl i => .a i
    | .inr (.inl j) => .b j
    | .inr (.inr k) => .c k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | j | k <;> rfl

/-- Finite type instance for `GraphCVertex m n`. -/
instance instFintypeGraphCVertex (m n : ℕ) : Fintype (GraphCVertex m n) :=
  Fintype.ofEquiv _ (graphCVertexEquiv m n).symm

/-- Cardinality of the vertex set of $\mathcal{C}_{m,n}$. -/
theorem card_graphCVertex (m n : ℕ) : Fintype.card (GraphCVertex m n) = 2 + m + n := by
  rw [Fintype.card_congr (graphCVertexEquiv m n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The graph $\mathcal{C}_{m,n}$ from Section 7 of `arXiv:2109.06779v1`. -/
def graphC (m n : ℕ) : SimpleGraph (GraphCVertex m n) where
  Adj u v := match u, v with
    | .a i, .a i' => i ≠ i'
    | .a _, _ => True
    | _, .a _ => True
    | .c k, .c k' => k ≠ k'
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> first | exact h rfl | exact h⟩

/-- Adjacency characterization for `graphC m n`. -/
@[simp, grind =]
theorem graphC_adj (m n : ℕ) (u v : GraphCVertex m n) :
    (graphC m n).Adj u v ↔ match u, v with
      | .a i, .a i' => i ≠ i'
      | .a _, _ => True
      | _, .a _ => True
      | .c k, .c k' => k ≠ k'
      | _, _ => False := by
  rfl

private lemma graphC_adj_a_left {m n : ℕ} {i : Fin 2} {v : GraphCVertex m n} (hne : .a i ≠ v) :
    (graphC m n).Adj (.a i) v := by
  cases v with
  | a i' => simp only [graphC_adj]; exact fun h ↦ hne (congrArg _ h)
  | b _ => simp
  | c _ => simp

private lemma graphC_adj_a_right {m n : ℕ} {u : GraphCVertex m n} {i : Fin 2} (hne : u ≠ .a i) :
    (graphC m n).Adj u (.a i) :=
  (graphC_adj_a_left hne.symm).symm

private lemma isDominatingSet_graphC_of_mem_a {m n : ℕ} {S : Set (GraphCVertex m n)}
    {i : Fin 2} (hi : .a i ∈ S) : (graphC m n).IsDominatingSet S :=
  ((graphC m n).isDominatingSet_iff S).mpr fun _ hv ↦
    ⟨.a i, hi, graphC_adj_a_right fun h ↦ hv (h ▸ hi)⟩

/-- Every $\mathcal{C}_{m,n}$ has domination number `1` (witnessed by `a 0`). -/
theorem dominationNumber_graphC (m n : ℕ) : (graphC m n).dominationNumber = 1 := by
  have : Nonempty (GraphCVertex m n) := ⟨.a 0⟩
  refine le_antisymm ?_ (graphC m n).one_le_dominationNumber_of_nonempty
  have hdom : (graphC m n).IsDominatingSet (({.a 0} : Finset (GraphCVertex m n)) : Set _) :=
    isDominatingSet_graphC_of_mem_a (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
  exact ((graphC m n).dominationNumber_le_of_isDominatingSet hdom).trans_eq
    (Finset.card_singleton _)

/-- For all `m : ℕ` and `1 ≤ n`, $\gamma_\infty(\mathcal{C}_{m,n}) = m + 1$. -/
theorem eternalDominationNumber_graphC (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (graphC m n).eternalDominationNumber = m + 1 := by
  refine le_antisymm ?_ ?_
  · by_cases hm : m = 0
    · subst hm
      refine ((graphC 0 n).eternalDominationNumber_le_of_clique_cover (ι := Fin 1)
        (C := fun _ ↦ Set.univ) (Set.iUnion_const _) fun _ u _ v _ huv ↦ ?_).trans_eq
        (Fintype.card_fin 1)
      rcases u with i | j | k <;> rcases v with i' | j' | k'
      · exact graphC_adj_a_left huv
      · exact Fin.elim0 j'
      · exact graphC_adj_a_left huv
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · exact graphC_adj_a_right huv
      · exact Fin.elim0 j'
      · simp only [graphC_adj]; exact fun h ↦ huv (h ▸ rfl)
    · let C : Option (Fin m) → Set (GraphCVertex m n)
        | none => Set.range GraphCVertex.c
        | some j => if j.val = 0 then Set.range GraphCVertex.a ∪ {.b j} else {.b j}
      have hcov : (⋃ x : Option (Fin m), C x) = Set.univ := by
        ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases v with i | j | k
        · exact ⟨some ⟨0, Nat.pos_of_ne_zero hm⟩, by simp [C]⟩
        · by_cases hj : j.val = 0
          · exact ⟨some j, by simp [C, hj]⟩
          · exact ⟨some j, by simp [C, hj]⟩
        · exact ⟨none, by simp [C]⟩
      have hclique : ∀ x : Option (Fin m), (graphC m n).IsClique (C x) := by
        rintro (_ | j) u hu v hv huv
        · obtain ⟨k, rfl⟩ := hu; obtain ⟨k', rfl⟩ := hv
          simp only [graphC_adj]; exact fun h ↦ huv (h ▸ rfl)
        · simp only [C] at hu hv
          by_cases hj : j.val = 0
          · simp only [hj, ↓reduceIte, Set.mem_union, Set.mem_range,
              Set.mem_singleton_iff] at hu hv
            rcases hu with ⟨i, rfl⟩ | rfl
            · exact graphC_adj_a_left huv
            · rcases hv with ⟨i, rfl⟩ | rfl
              · exact graphC_adj_a_right huv
              · exact absurd rfl huv
          · simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hu hv
            exact absurd (hu.trans hv.symm) huv
      exact ((graphC m n).eternalDominationNumber_le_of_clique_cover hcov hclique).trans_eq
        (by rw [Fintype.card_option, Fintype.card_fin])
  · let k₀ : Fin n := ⟨0, hn⟩
    let I : Finset (GraphCVertex m n) := insert (.c k₀) (Finset.univ.image .b)
    have hcard : I.card = m + 1 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
        Finset.card_univ, Fintype.card_fin]
    have hI : (graphC m n).IsIndepSet (I : Set (GraphCVertex m n)) := by
      intro u hu v hv huv
      simp only [I, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hu hv
      rcases hu with rfl | ⟨j, rfl⟩ <;> rcases hv with rfl | ⟨j', rfl⟩ <;>
        first | exact absurd rfl huv | simp
    exact hcard ▸ hI.card_le_eternalDominationNumber

private lemma graphC_secure_of_one_a {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 ≤ m + n)
    {S : Finset (GraphCVertex m n)} (hSc : S.card = m + n) {i₀ i₁ : Fin 2}
    (hne : i₀ ≠ i₁) (hi₀ : .a i₀ ∈ S) (hi₁ : .a i₁ ∉ S) {v : GraphCVertex m n} (hvS : v ∉ S) :
    ∃ u ∈ S, (graphC m n).Adj u v ∧
      (graphC m n).IsDominatingSet ((insert v (S.erase u) : Finset _) : Set _) := by
  have ha_ne : (.a i₀ : GraphCVertex m n) ≠ .a i₁ := fun h ↦ hne (by injection h)
  let BC : Finset (GraphCVertex m n) := Finset.univ \ {.a i₀, .a i₁}
  have hBC_card : BC.card = m + n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_graphCVertex, Finset.card_pair ha_ne]
    omega
  have hv0 : v ≠ .a i₀ := fun h ↦ hvS (h ▸ hi₀)
  by_cases hv1 : v = .a i₁
  · have hne_er : (S.erase (.a i₀)).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi₀, hSc]; omega)
    obtain ⟨u, hu⟩ := hne_er
    obtain ⟨hu0, huS⟩ := Finset.mem_erase.mp hu
    refine ⟨u, huS, hv1 ▸ graphC_adj_a_right fun h ↦ hi₁ (h ▸ huS), ?_⟩
    exact isDominatingSet_graphC_of_mem_a
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu0.symm, hi₀⟩)))
  · refine ⟨.a i₀, hi₀, graphC_adj_a_left hv0.symm, ?_⟩
    have hsub : S.erase (.a i₀) ⊆ BC \ {v} := fun x hx ↦ by
      obtain ⟨hx0, hxS⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxa ↦ ?_⟩,
        fun hxv ↦ hvS (Finset.mem_singleton.mp hxv ▸ hxS)⟩
      rcases Finset.mem_insert.mp hxa with rfl | hxa1
      · exact hx0 rfl
      · exact hi₁ (Finset.mem_singleton.mp hxa1 ▸ hxS)
    have hvBC : v ∈ BC := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
      rcases Finset.mem_insert.mp h with rfl | h1
      · exact hv0 rfl
      · exact hv1 (Finset.mem_singleton.mp h1)⟩
    have heq_sub : S.erase (.a i₀) = BC \ {v} := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvBC), hBC_card,
        Finset.card_singleton, Finset.card_erase_of_mem hi₀, hSc])
    have heq_BC : insert v (S.erase (.a i₀)) = BC := by
      rw [heq_sub, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hvBC]
    rw [heq_BC]
    refine ((graphC m n).isDominatingSet_iff _).mpr fun x hx ↦ ?_
    have hb0 : (.b ⟨0, hm⟩ : GraphCVertex m n) ∈ BC := by simp [BC]
    refine ⟨.b ⟨0, hm⟩, Finset.mem_coe.mpr hb0, ?_⟩
    by_cases hx0 : x = .a i₀
    · subst hx0; exact graphC_adj_a_left (by simp)
    · by_cases hx1 : x = .a i₁
      · subst hx1; exact graphC_adj_a_left (by simp)
      · exact absurd (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact hx0 rfl
          · exact hx1 (Finset.mem_singleton.mp h1)⟩)) hx

private lemma autonomousDominationNumber_graphC_le {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 ≤ m + n) :
    autonomousDominationNumber (graphC m n) ≤ m + n := by
  refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    (by rw [dominationNumber_graphC]; omega) fun S hSc _ ↦ ?_
  refine ((graphC m n).isGuardSecureDominatingSet_coe_iff S).mpr fun v hvS ↦ ?_
  by_cases ha0 : .a 0 ∈ S <;> by_cases ha1 : .a 1 ∈ S
  · refine ⟨.a 0, ha0, graphC_adj_a_left fun h ↦ hvS (h ▸ ha0), ?_⟩
    exact isDominatingSet_graphC_of_mem_a
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, ha1⟩)))
  · exact graphC_secure_of_one_a hm hmn hSc (by decide : (0 : Fin 2) ≠ 1) ha0 ha1 hvS
  · exact graphC_secure_of_one_a hm hmn hSc (by decide : (1 : Fin 2) ≠ 0) ha1 ha0 hvS
  · let BC : Finset (GraphCVertex m n) := Finset.univ \ {.a 0, .a 1}
    have hBC_card : BC.card = m + n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_graphCVertex, Finset.card_pair (by simp)]
      omega
    have hsub : S ⊆ BC := fun x hxS ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
      rcases Finset.mem_insert.mp h with rfl | h1
      · exact ha0 hxS
      · exact ha1 (Finset.mem_singleton.mp h1 ▸ hxS)⟩
    have hSeq : S = BC := Finset.eq_of_subset_of_card_le hsub (by rw [hBC_card, hSc])
    have hv_a : v = .a 0 ∨ v = .a 1 := by
      by_contra hno; push Not at hno
      exact hvS (hSeq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
        rcases Finset.mem_insert.mp h with rfl | h1
        · exact hno.1 rfl
        · exact hno.2 (Finset.mem_singleton.mp h1)⟩)
    have hb0 : (.b ⟨0, hm⟩ : GraphCVertex m n) ∈ S := hSeq ▸ by simp [BC]
    rcases hv_a with rfl | rfl
    · exact ⟨.b ⟨0, hm⟩, hb0, graphC_adj_a_right (by simp),
        isDominatingSet_graphC_of_mem_a (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))⟩
    · exact ⟨.b ⟨0, hm⟩, hb0, graphC_adj_a_right (by simp),
        isDominatingSet_graphC_of_mem_a (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))⟩

private lemma bad_graphC_not_autonomous {m n : ℕ} {T : Finset (GraphCVertex m n)}
    (haut : IsAutonomousDominatingSet (graphC m n) (T : Set (GraphCVertex m n)))
    (ha1 : .a 1 ∉ T) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) (hb1 : .b j₁ ∉ T) (hb2 : .b j₂ ∉ T) :
    False := by
  obtain ⟨u, huT, hadj, hdom⟩ :=
    ((graphC m n).isGuardSecureDominatingSet_coe_iff T).mp haut.isSecureDominatingSet (.b j₁) hb1
  have hua : u = .a 0 := by
    rcases u with i | j | k
    · fin_cases i
      · rfl
      · exact absurd huT ha1
    · simp at hadj
    · simp at hadj
  subst hua
  let T' : Finset (GraphCVertex m n) := insert (.b j₁) (T.erase (.a 0))
  have hb2' : (.b j₂ : GraphCVertex m n) ∉ T' := fun hm ↦ by
    rcases Finset.mem_insert.mp hm with h | h
    · exact hj (GraphCVertex.b.inj h).symm
    · exact hb2 (Finset.mem_of_mem_erase h)
  obtain ⟨w, hwT', hadjw⟩ := ((graphC m n).isDominatingSet_iff (T' : Set _)).mp hdom (.b j₂)
    (Finset.mem_coe.not.mpr hb2')
  rcases Finset.mem_insert.mp hwT' with rfl | hw
  · simp at hadjw
  · obtain ⟨hw0, hwT⟩ := Finset.mem_erase.mp hw
    rcases w with i | j | k
    · fin_cases i
      · exact hw0 rfl
      · exact ha1 hwT
    · simp at hadjw
    · simp at hadjw

private lemma graphC_bad_of_a0_a1 {m n : ℕ} (hm : 2 ≤ m) :
    ∀ c : ℕ, ∀ T : Finset (GraphCVertex m n),
      (Finset.univ.filter fun j : Fin m ↦ .b j ∈ T).card = c →
      IsAutonomousDominatingSet (graphC m n) (T : Set (GraphCVertex m n)) →
      .a 0 ∈ T → .a 1 ∈ T → T.card < m + n → False := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro T hc haut ha0 ha1 hTc
    have ha01 : (.a 0 : GraphCVertex m n) ≠ .a 1 := by simp
    let missB : Finset (Fin m) := Finset.univ.filter fun j ↦ .b j ∉ T
    by_cases h2 : 2 ≤ missB.card
    · obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp h2
      have hb1 : .b j₁ ∉ T := (Finset.mem_filter.mp hj₁).2
      have hb2 : .b j₂ ∉ T := (Finset.mem_filter.mp hj₂).2
      let forb : Finset (GraphCVertex m n) := insert (.b j₁) (insert (.b j₂) T)
      have hforb_lt : forb.card < (Finset.univ : Finset (GraphCVertex m n)).card := by
        rw [Finset.card_univ, card_graphCVertex]
        have h1 : forb.card ≤ T.card + 2 := (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ (Finset.card_insert_le _ _))
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; omega :
          0 < (Finset.univ \ forb).card)
      have hwforb : w ∉ forb := (Finset.mem_sdiff.mp hw).2
      have hw1 : w ≠ .b j₁ := fun h ↦ hwforb (h ▸ Finset.mem_insert_self _ _)
      have hw2 : w ≠ .b j₂ :=
        fun h ↦ hwforb (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
      have hwT : w ∉ T :=
        fun h ↦ hwforb (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      let T' : Finset (GraphCVertex m n) := insert w (T.erase (.a 1))
      have haut' : IsAutonomousDominatingSet (graphC m n) (T' : Set _) :=
        adjDom_step haut ha1 hwT (graphC_adj_a_left fun h ↦ hwT (h ▸ ha1))
          (isDominatingSet_graphC_of_mem_a (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨ha01, ha0⟩))))
      exact bad_graphC_not_autonomous haut'
        (fun hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hwT (h ▸ ha1))
          fun h ↦ (Finset.mem_erase.mp h).1 rfl)
        hjne
        (fun hm ↦ (Finset.mem_insert.mp hm).elim hw1.symm fun h ↦ hb1 (Finset.mem_of_mem_erase h))
        (fun hm ↦ (Finset.mem_insert.mp hm).elim hw2.symm fun h ↦ hb2 (Finset.mem_of_mem_erase h))
    · have hmB1 : missB.card ≤ 1 := Nat.le_of_not_lt h2
      have hB_pos : ∃ j₀ : Fin m, .b j₀ ∈ T := by
        by_contra hno; push Not at hno
        have heq : missB = Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hno j
        rw [heq, Finset.card_univ, Fintype.card_fin] at hmB1
        omega
      obtain ⟨j₀, hj₀⟩ := hB_pos
      have hC_miss : ∃ k₀ : Fin n, .c k₀ ∉ T := by
        by_contra hno; push Not at hno
        have hsub : Finset.univ \ T ⊆ missB.image .b := fun x hx ↦ by
          have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
          rcases x with i | j | k
          · fin_cases i
            · exact absurd ha0 hxT
            · exact absurd ha1 hxT
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩, rfl⟩
          · exact absurd (hno k) hxT
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          card_graphCVertex] at hle
        omega
      obtain ⟨k₀, hk₀⟩ := hC_miss
      let T₁ : Finset (GraphCVertex m n) := insert (.c k₀) (T.erase (.a 1))
      have haut₁ : IsAutonomousDominatingSet (graphC m n) (T₁ : Set _) :=
        adjDom_step haut ha1 hk₀ (graphC_adj_a_left (by simp))
          (isDominatingSet_graphC_of_mem_a (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨ha01, ha0⟩))))
      have ha0₁ : .a 0 ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha01, ha0⟩)
      have ha1₁ : .a 1 ∉ T₁ := fun hm ↦ (Finset.mem_insert.mp hm).elim (by simp)
        fun h ↦ (Finset.mem_erase.mp h).1 rfl
      have hb0₁ : .b j₀ ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hj₀⟩)
      let T₂ : Finset (GraphCVertex m n) := insert (.a 1) (T₁.erase (.b j₀))
      have haut₂ : IsAutonomousDominatingSet (graphC m n) (T₂ : Set _) :=
        adjDom_step haut₁ hb0₁ ha1₁ (graphC_adj_a_right (by simp))
          (isDominatingSet_graphC_of_mem_a (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨by simp, ha0₁⟩))))
      have hTc₂ : T₂.card < m + n := by
        rw [card_insert_erase hb0₁ ha1₁, card_insert_erase ha1 hk₀]
        exact hTc
      let B_T : Finset (Fin m) := Finset.univ.filter fun j ↦ .b j ∈ T
      let B_T₂ : Finset (Fin m) := Finset.univ.filter fun j ↦ .b j ∈ T₂
      have hB_eq : B_T₂ = B_T.erase j₀ := by
        ext j
        simp only [B_T₂, B_T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T₂,
          T₁, Finset.mem_insert]
        constructor
        · rintro (h | ⟨hj0, h | ⟨hj1, hT⟩⟩)
          · exact absurd h (by simp)
          · exact absurd h (by simp)
          · exact ⟨fun h ↦ hj0 (by simp [h]), hT⟩
        · rintro ⟨hjne, hT⟩
          exact Or.inr ⟨fun h ↦ hjne (by injection h), Or.inr ⟨by simp, hT⟩⟩
      have hmem_BT : j₀ ∈ B_T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
      have hpos : 0 < B_T.card := Finset.card_pos.mpr ⟨j₀, hmem_BT⟩
      have hBTc : B_T.card = c := hc
      have hclt : B_T₂.card < c := by
        rw [hB_eq, Finset.card_erase_of_mem hmem_BT, hBTc]
        omega
      exact ih B_T₂.card hclt T₂ rfl haut₂
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, ha0₁⟩))
        (Finset.mem_insert_self _ _) hTc₂

/-- For `2 ≤ m` and `1 ≤ n`, $\gamma_{\mathrm{aut}}(\mathcal{C}_{m,n}) = m + n$. -/
theorem autonomousDominationNumber_graphC {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    autonomousDominationNumber (graphC m n) = m + n := by
  refine le_antisymm (autonomousDominationNumber_graphC_le (by omega) (by omega)) ?_
  rw [le_autonomousDominationNumber_iff]
  intro S hSc hS
  have hS_ge : m + 1 ≤ S.card := by
    have := (eternalDominationNumber_graphC m hn).symm.trans_le
      (eternalDominationNumber_le_autonomousDominationNumber (graphC m n))
    have := autonomousDominationNumber_le_of_isAutonomousDominatingSet hS
    omega
  have hS₀ : ∃ S₀ : Finset (GraphCVertex m n),
      IsAutonomousDominatingSet (graphC m n) (S₀ : Set (GraphCVertex m n)) ∧
        .a 0 ∈ S₀ ∧ S₀.card = S.card := by
    by_cases ha0 : .a 0 ∈ S
    · exact ⟨S, hS, ha0, rfl⟩
    · obtain ⟨u, huS, hadj⟩ := ((graphC m n).isDominatingSet_iff (S : Set _)).mp
        hS.isDominatingSet (.a 0) (Finset.mem_coe.not.mpr ha0)
      exact ⟨insert (.a 0) (S.erase u),
        adjDom_step hS (Finset.mem_coe.mp huS) ha0 hadj.symm
          (isDominatingSet_graphC_of_mem_a (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))),
        Finset.mem_insert_self _ _, card_insert_erase (Finset.mem_coe.mp huS) ha0⟩
  obtain ⟨S₀, haut₀, ha0₀, hSc₀⟩ := hS₀
  by_cases ha1₀ : .a 1 ∈ S₀
  · exact graphC_bad_of_a0_a1 hm _ S₀ rfl haut₀ ha0₀ ha1₀ (hSc₀ ▸ hSc)
  · let missB : Finset (Fin m) := Finset.univ.filter fun j ↦ .b j ∉ S₀
    by_cases h2 : 2 ≤ missB.card
    · obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp h2
      exact bad_graphC_not_autonomous haut₀ ha1₀ hjne
        (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
    · have hmB1 : missB.card ≤ 1 := Nat.le_of_not_lt h2
      have hB_pos : ∃ j₀ : Fin m, .b j₀ ∈ S₀ := by
        by_contra hno; push Not at hno
        have heq : missB = Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hno j
        rw [heq, Finset.card_univ, Fintype.card_fin] at hmB1
        omega
      obtain ⟨j₀, hj₀⟩ := hB_pos
      let T : Finset (GraphCVertex m n) := insert (.a 1) (S₀.erase (.b j₀))
      have hautT : IsAutonomousDominatingSet (graphC m n) (T : Set _) :=
        adjDom_step haut₀ hj₀ ha1₀ (graphC_adj_a_right (by simp))
          (isDominatingSet_graphC_of_mem_a (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨by simp, ha0₀⟩))))
      exact graphC_bad_of_a0_a1 hm _ T rfl hautT
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, ha0₀⟩))
        (Finset.mem_insert_self _ _) (by rw [card_insert_erase hj₀ ha1₀, hSc₀]; exact hSc)

/-- Boundary witness: for $m = 2, n = 0$, $\gamma_\infty(\mathcal{C}_{2,0}) = 2 \neq m + 1$,
showing `1 ≤ n` is required in `eternalDominationNumber_graphC`. -/
theorem eternalDominationNumber_graphC_two_zero :
    (graphC 2 0).eternalDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · exact (eternalDominationNumber_le_autonomousDominationNumber (graphC 2 0)).trans
      (autonomousDominationNumber_graphC_le (by omega) (by omega))
  · have hI : (graphC 2 0).IsIndepSet (({.b 0, .b 1} : Finset (GraphCVertex 2 0)) : Set _) := by
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl huv | simp
    simpa using hI.card_le_eternalDominationNumber

/-- Boundary witness: for $m = 2, n = 0$, $\gamma_{\mathrm{aut}}(\mathcal{C}_{2,0}) = 2$. -/
theorem autonomousDominationNumber_graphC_two_zero :
    autonomousDominationNumber (graphC 2 0) = 2 :=
  le_antisymm (autonomousDominationNumber_graphC_le (by omega) (by omega))
    (eternalDominationNumber_graphC_two_zero.symm.trans_le
      (eternalDominationNumber_le_autonomousDominationNumber (graphC 2 0)))

end FamilyC

/-! ### 2. Family $\mathcal{D}_{m,n}$ -/

section FamilyD

/-- Vertices of $\mathcal{D}_{m,n}$: hub vertices `a i` (`i : Fin 2`), paired clique-and-leaf
vertices `b1 i`, `b2 i` (`i : Fin m`), and clique vertices `c j` (`j : Fin n`). -/
inductive GraphDVertex (m n : ℕ) : Type
  | a (i : Fin 2)
  | b1 (i : Fin m)
  | b2 (i : Fin m)
  | c (j : Fin n)
  deriving DecidableEq

/-- Equivalence between `GraphDVertex m n` and `Fin 2 ⊕ Fin m ⊕ Fin m ⊕ Fin n`. -/
def graphDVertexEquiv (m n : ℕ) :
    GraphDVertex m n ≃ Fin 2 ⊕ Fin m ⊕ Fin m ⊕ Fin n where
  toFun
    | .a i => .inl i
    | .b1 i => .inr (.inl i)
    | .b2 i => .inr (.inr (.inl i))
    | .c j => .inr (.inr (.inr j))
  invFun
    | .inl i => .a i
    | .inr (.inl i) => .b1 i
    | .inr (.inr (.inl i)) => .b2 i
    | .inr (.inr (.inr j)) => .c j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | i | i | j <;> rfl

/-- Finite type instance for `GraphDVertex m n`. -/
instance instFintypeGraphDVertex (m n : ℕ) : Fintype (GraphDVertex m n) :=
  Fintype.ofEquiv _ (graphDVertexEquiv m n).symm

/-- Cardinality of the vertex set of $\mathcal{D}_{m,n}$. -/
theorem card_graphDVertex (m n : ℕ) : Fintype.card (GraphDVertex m n) = 2 + m + m + n := by
  rw [Fintype.card_congr (graphDVertexEquiv m n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The graph $\mathcal{D}_{m,n}$ from Section 7 of `arXiv:2109.06779v1`. -/
def graphD (m n : ℕ) : SimpleGraph (GraphDVertex m n) where
  Adj u v := match u, v with
    | .a i, .a i' => i ≠ i'
    | .a _, .b1 _ => True
    | .b1 _, .a _ => True
    | .b1 i, .b1 i' => i ≠ i'
    | .b1 i, .b2 i' => i = i'
    | .b2 i, .b1 i' => i = i'
    | .a i, .c _ => i = 1
    | .c _, .a i => i = 1
    | .c j, .c j' => j ≠ j'
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> first | exact h rfl | exact h⟩

/-- Adjacency characterization for `graphD m n`. -/
@[simp, grind =]
theorem graphD_adj (m n : ℕ) (u v : GraphDVertex m n) :
    (graphD m n).Adj u v ↔ match u, v with
      | .a i, .a i' => i ≠ i'
      | .a _, .b1 _ => True
      | .b1 _, .a _ => True
      | .b1 i, .b1 i' => i ≠ i'
      | .b1 i, .b2 i' => i = i'
      | .b2 i, .b1 i' => i = i'
      | .a i, .c _ => i = 1
      | .c _, .a i => i = 1
      | .c j, .c j' => j ≠ j'
      | _, _ => False := by
  rfl

private lemma graphD_mem_b_pair_of_isDominatingSet {m n : ℕ} {S : Finset (GraphDVertex m n)}
    (hS : (graphD m n).IsDominatingSet (S : Set _)) (i : Fin m) :
    .b1 i ∈ S ∨ .b2 i ∈ S := by
  by_cases hb2 : .b2 i ∈ S
  · exact Or.inr hb2
  · obtain ⟨u, huS, hadj⟩ :=
      ((graphD m n).isDominatingSet_iff (S : Set _)).mp hS (.b2 i) (Finset.mem_coe.not.mpr hb2)
    rcases u with k | k | k | j <;> simp only [graphD_adj] at hadj
    exact Or.inl (hadj ▸ Finset.mem_coe.mp huS)

private lemma graphD_mem_a1_or_c_of_isDominatingSet {m n : ℕ} (hn : 1 ≤ n)
    {S : Finset (GraphDVertex m n)} (hS : (graphD m n).IsDominatingSet (S : Set _)) :
    .a 1 ∈ S ∨ ∃ j : Fin n, .c j ∈ S := by
  by_cases hc0 : .c ⟨0, hn⟩ ∈ S
  · exact Or.inr ⟨⟨0, hn⟩, hc0⟩
  · obtain ⟨u, huS, hadj⟩ := ((graphD m n).isDominatingSet_iff (S : Set _)).mp hS (.c ⟨0, hn⟩)
      (Finset.mem_coe.not.mpr hc0)
    rcases u with k | k | k | j <;> simp only [graphD_adj] at hadj
    · exact Or.inl (hadj ▸ Finset.mem_coe.mp huS)
    · exact Or.inr ⟨j, Finset.mem_coe.mp huS⟩

/-- For `1 ≤ m` and `1 ≤ n`, $\gamma(\mathcal{D}_{m,n}) = m + 1$. -/
theorem dominationNumber_graphD {m n : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n) :
    (graphD m n).dominationNumber = m + 1 := by
  refine le_antisymm ?_ ?_
  · let S₀ : Finset (GraphDVertex m n) := insert (.a 1) (Finset.univ.image .b1)
    have hdom : (graphD m n).IsDominatingSet (S₀ : Set _) := by
      refine ((graphD m n).isDominatingSet_iff _).mpr fun v hv ↦ ?_
      rcases v with i | i | i | j
      · fin_cases i
        · exact ⟨.a 1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by simp⟩
        · exact absurd (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hv
      · exact absurd (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) hv
      · exact ⟨.b1 i, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), by simp⟩
      · exact ⟨.a 1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by simp⟩
    have hcard : S₀.card = m + 1 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
        Finset.card_univ, Fintype.card_fin]
    exact ((graphD m n).dominationNumber_le_of_isDominatingSet hdom).trans_eq hcard
  · obtain ⟨D, hD, hDc⟩ := (graphD m n).exists_isDominatingSet_card_eq_dominationNumber
    let f : GraphDVertex m n → Option (Fin m) := fun
      | .b1 i => some i
      | .b2 i => some i
      | .a _ => none
      | .c _ => none
    have hsub : (Finset.univ : Finset (Option (Fin m))) ⊆ D.image f := fun x _ ↦ by
      rcases x with _ | i
      · rcases graphD_mem_a1_or_c_of_isDominatingSet hn hD with ha1 | ⟨j, hj⟩
        · exact Finset.mem_image.mpr ⟨.a 1, ha1, rfl⟩
        · exact Finset.mem_image.mpr ⟨.c j, hj, rfl⟩
      · rcases graphD_mem_b_pair_of_isDominatingSet hD i with hb1 | hb2
        · exact Finset.mem_image.mpr ⟨.b1 i, hb1, rfl⟩
        · exact Finset.mem_image.mpr ⟨.b2 i, hb2, rfl⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin, hDc] at hle
    exact hle

/-- For `1 ≤ m` and `1 ≤ n`, $\gamma_\infty(\mathcal{D}_{m,n}) = m + 2$. -/
theorem eternalDominationNumber_graphD {m n : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n) :
    (graphD m n).eternalDominationNumber = m + 2 := by
  refine le_antisymm ?_ ?_
  · let C : Fin m ⊕ Bool → Set (GraphDVertex m n)
      | .inl i => {.b1 i, .b2 i}
      | .inr false => {.a 0, .a 1}
      | .inr true => Set.range GraphDVertex.c
    have hcov : (⋃ x, C x) = Set.univ := by
      ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases v with i | i | i | j
      · fin_cases i
        · exact ⟨.inr false, by simp [C]⟩
        · exact ⟨.inr false, by simp [C]⟩
      · exact ⟨.inl i, by simp [C]⟩
      · exact ⟨.inl i, by simp [C]⟩
      · exact ⟨.inr true, ⟨j, rfl⟩⟩
    have hclique : ∀ x, (graphD m n).IsClique (C x) := by
      rintro (i | ⟨_ | _⟩) u hu v hv huv
      · simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact absurd rfl huv | simp
      · simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact absurd rfl huv | simp
      · obtain ⟨j, rfl⟩ := hu; obtain ⟨j', rfl⟩ := hv
        simp only [graphD_adj]; exact fun h ↦ huv (h ▸ rfl)
    exact ((graphD m n).eternalDominationNumber_le_of_clique_cover hcov hclique).trans_eq
      (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool])
  · let I : Finset (GraphDVertex m n) := insert (.a 0) (insert (.c ⟨0, hn⟩) (Finset.univ.image .b2))
    have hcard : I.card = m + 2 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
        Finset.card_univ, Fintype.card_fin]
    have hI : (graphD m n).IsIndepSet (I : Set _) := by
      intro u hu v hv huv
      simp only [I, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hu hv
      rcases hu with rfl | rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | rfl | ⟨i', rfl⟩ <;>
        first | exact absurd rfl huv | simp
    exact hcard ▸ hI.card_le_eternalDominationNumber

private lemma graphD_clique_a_b1_adj {m n : ℕ} {x y : GraphDVertex m n} (hne : x ≠ y)
    (hx : x = .a 0 ∨ x = .a 1 ∨ ∃ k : Fin m, x = .b1 k)
    (hy : y = .a 0 ∨ y = .a 1 ∨ ∃ k : Fin m, y = .b1 k) :
    (graphD m n).Adj x y := by
  rcases hx with rfl | rfl | ⟨k, rfl⟩ <;> rcases hy with rfl | rfl | ⟨k', rfl⟩ <;>
    simp only [graphD_adj]
  all_goals exact fun h ↦ hne (h ▸ rfl)

private lemma autonomousDominationNumber_graphD_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    autonomousDominationNumber (graphD m n) ≤ m + n + 1 := by
  refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    (by rw [dominationNumber_graphD hm hn]; omega) fun S hSc hSdom ↦ ?_
  refine ((graphD m n).isGuardSecureDominatingSet_coe_iff S).mpr fun v hvS ↦ ?_
  rcases v with i | i | i | r
  · fin_cases i
    · by_cases hcase1 : .a 1 ∈ S ∧ ∃ j : Fin n, .c j ∈ S
      · obtain ⟨ha1, j, hjS⟩ := hcase1
        refine ⟨.a 1, ha1, by simp,
          isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
        rcases w with k | k | k | r
        · fin_cases k
          · exact absurd (Finset.mem_insert_self _ _) hw
          · simp at hadj
        · exact ⟨.a 0, Finset.mem_insert_self _ _, by simp⟩
        · simp at hadj
        · have hne : GraphDVertex.c r ≠ .c j := fun h ↦
            hw (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, h ▸ hjS⟩))
          exact ⟨.c j, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hjS⟩),
            by simp only [graphD_adj, ne_eq]; exact fun h ↦ hne (congrArg _ h)⟩
      · by_cases hcase2 : ∃ i : Fin m, .b1 i ∈ S ∧ .b2 i ∈ S
        · obtain ⟨i, hb1, hb2⟩ := hcase2
          refine ⟨.b1 i, hb1, by simp,
            isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
          rcases w with k | k | k | r
          · fin_cases k
            · exact absurd (Finset.mem_insert_self _ _) hw
            · exact ⟨.a 0, Finset.mem_insert_self _ _, by simp⟩
          · exact ⟨.a 0, Finset.mem_insert_self _ _, by simp⟩
          · simp only [graphD_adj] at hadj
            exact absurd (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨by simp, hadj ▸ hb2⟩)) hw
          · simp at hadj
        · push Not at hcase2
          let g : GraphDVertex m n → Fin m ⊕ Fin n := fun
            | .a _ => .inr ⟨0, hn⟩
            | .b1 i => .inl i
            | .b2 i => .inl i
            | .c j => .inr j
          have hinj : Set.InjOn g (S : Set _) := fun x hx y hy heq ↦ by
            have hxS := Finset.mem_coe.mp hx
            have hyS := Finset.mem_coe.mp hy
            rcases x with xi | xi | xi | xj <;> rcases y with yi | yi | yi | yj <;>
              simp only [g, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at heq
            · fin_cases xi <;> fin_cases yi <;> first
                | rfl | exact absurd hxS hvS | exact absurd hyS hvS
            · fin_cases xi
              · exact absurd hxS hvS
              · exact absurd ⟨hxS, yj, hyS⟩ hcase1
            · subst heq; rfl
            · subst heq; exact absurd hyS (hcase2 xi hxS)
            · subst heq; exact absurd hxS (hcase2 xi hyS)
            · subst heq; rfl
            · fin_cases yi
              · exact absurd hyS hvS
              · exact absurd ⟨hyS, xj, hxS⟩ hcase1
            · subst heq; rfl
          have hle := (Finset.card_image_of_injOn hinj).symm.trans_le
            (Finset.card_le_univ (S.image g))
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hSc] at hle
          exact False.elim (by omega)
    · obtain ⟨j, hjS⟩ | ha1 := (graphD_mem_a1_or_c_of_isDominatingSet hn hSdom).symm
      · refine ⟨.c j, hjS, by simp,
          isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
        rcases w with k | k | k | r <;> simp only [graphD_adj] at hadj
        · fin_cases k
          · simp at hadj
          · exact absurd (Finset.mem_insert_self _ _) hw
        · exact ⟨.a 1, Finset.mem_insert_self _ _, by simp⟩
      · exact absurd ha1 hvS
  · rcases graphD_mem_b_pair_of_isDominatingSet hSdom i with hb1 | hb2
    · exact absurd hb1 hvS
    · refine ⟨.b2 i, hb2, by simp,
        isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
      rcases w with k | k | k | r <;> simp only [graphD_adj] at hadj
      exact absurd (hadj ▸ Finset.mem_insert_self _ _) hw
  · rcases graphD_mem_b_pair_of_isDominatingSet hSdom i with hb1 | hb2
    · have hex : ∃ z₀ ∈ S, z₀ ≠ .b1 i ∧
          (z₀ = .a 0 ∨ z₀ = .a 1 ∨ ∃ k : Fin m, z₀ = .b1 k) := by
        by_contra hno; push Not at hno
        let R : Finset (GraphDVertex m n) :=
          insert (.b1 i) ((Finset.univ.image .b2).erase (.b2 i) ∪ Finset.univ.image .c)
        have hsub : S ⊆ R := fun x hxS ↦ by
          rcases x with k | k | k | j
          · fin_cases k
            · exact absurd rfl (hno (.a 0) hxS (by simp)).1
            · exact absurd rfl (hno (.a 1) hxS (by simp)).2.1
          · by_cases hki : k = i
            · subst hki; exact Finset.mem_insert_self _ _
            · exact absurd rfl ((hno (.b1 k) hxS (fun h ↦ hki (by injection h))).2.2 k)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr
              ⟨fun h ↦ hvS (h ▸ hxS), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        have hRcard : R.card ≤ m + n := by
          have hb2_mem : (.b2 i : GraphDVertex m n) ∈ Finset.univ.image .b2 :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hdisj : Disjoint
              ((Finset.univ.image (GraphDVertex.b2 : Fin m → GraphDVertex m n)).erase (.b2 i))
              (Finset.univ.image (GraphDVertex.c : Fin n → GraphDVertex m n)) := by
            refine Finset.disjoint_left.mpr fun _ hx hy ↦ ?_
            obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
            obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy
            exact absurd (hk.trans hj.symm) (by simp)
          have h1 : (Finset.univ.image GraphDVertex.b2 : Finset (GraphDVertex m n)).card = m := by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
              Finset.card_univ, Fintype.card_fin]
          have h2 : (Finset.univ.image GraphDVertex.c : Finset (GraphDVertex m n)).card = n := by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
              Finset.card_univ, Fintype.card_fin]
          have hU :
              (((Finset.univ.image (GraphDVertex.b2 : Fin m → GraphDVertex m n)).erase (.b2 i)) ∪
                Finset.univ.image (GraphDVertex.c : Fin n → GraphDVertex m n)).card =
              m - 1 + n := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hb2_mem, h1, h2]
          exact (Finset.card_insert_le _ _).trans (by rw [hU]; omega)
        have hle := (Finset.card_le_card hsub).trans hRcard
        omega
      obtain ⟨z₀, hz₀S, hz₀ne, hz₀mem⟩ := hex
      refine ⟨.b1 i, hb1, by simp,
        isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
      have hz₀S' : z₀ ∈ insert (.b2 i) (S.erase (.b1 i)) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz₀ne, hz₀S⟩)
      have hwz₀ : w ≠ z₀ := fun h ↦ hw (h ▸ hz₀S')
      refine ⟨z₀, hz₀S', graphD_clique_a_b1_adj hwz₀ ?_ hz₀mem⟩
      rcases w with k | k | k | r
      · fin_cases k
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨k, rfl⟩)
      · simp only [graphD_adj] at hadj
        exact absurd (hadj ▸ Finset.mem_insert_self _ _) hw
      · simp at hadj
    · exact absurd hb2 hvS
  · by_cases hexC : ∃ j : Fin n, .c j ∈ S
    · obtain ⟨j, hjS⟩ := hexC
      have hjr : j ≠ r := fun h ↦ hvS (h ▸ hjS)
      refine ⟨.c j, hjS, by simp [hjr],
        isDominatingSet_insert_erase hSdom (by simp [hjr]) fun w hw hadj ↦ ?_⟩
      rcases w with k | k | k | s <;> simp only [graphD_adj] at hadj
      · subst hadj; exact ⟨.c r, Finset.mem_insert_self _ _, by simp⟩
      · have hne : GraphDVertex.c s ≠ .c r := fun h ↦ hw (h ▸ Finset.mem_insert_self _ _)
        exact ⟨.c r, Finset.mem_insert_self _ _,
          by simp only [graphD_adj, ne_eq]; exact fun h ↦ hne (congrArg _ h)⟩
    · push Not at hexC
      obtain ha1 | ⟨j, hj⟩ := graphD_mem_a1_or_c_of_isDominatingSet hn hSdom
      · have hex : ∃ z₀ ∈ S, z₀ = .a 0 ∨ ∃ i : Fin m, z₀ = .b1 i := by
          by_contra hno; push Not at hno
          let R : Finset (GraphDVertex m n) := insert (.a 1) (Finset.univ.image .b2)
          have hsub : S ⊆ R := fun x hxS ↦ by
            rcases x with k | k | k | j
            · fin_cases k
              · exact absurd rfl (hno (.a 0) hxS).1
              · exact Finset.mem_insert_self _ _
            · exact absurd rfl ((hno (.b1 k) hxS).2 k)
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · exact absurd hxS (hexC j)
          have hRcard : R.card ≤ 1 + m := (Finset.card_insert_le _ _).trans (by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
              Finset.card_univ, Fintype.card_fin]; omega)
          have hle := (Finset.card_le_card hsub).trans hRcard
          omega
        obtain ⟨z₀, hz₀S, hz₀mem⟩ := hex
        have hz₀ne : z₀ ≠ .a 1 := by rcases hz₀mem with rfl | ⟨k, rfl⟩ <;> simp
        refine ⟨.a 1, ha1, by simp,
          isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
        have hz₀S' : z₀ ∈ insert (.c r) (S.erase (.a 1)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz₀ne, hz₀S⟩)
        have hwz₀ : w ≠ z₀ := fun h ↦ hw (h ▸ hz₀S')
        rcases w with k | k | k | s <;> simp only [graphD_adj] at hadj
        · fin_cases k
          · exact ⟨z₀, hz₀S', graphD_clique_a_b1_adj hwz₀ (Or.inl rfl)
              (hz₀mem.elim Or.inl fun h ↦ Or.inr (Or.inr h))⟩
          · exact absurd rfl hadj
        · exact ⟨z₀, hz₀S', graphD_clique_a_b1_adj hwz₀ (Or.inr (Or.inr ⟨k, rfl⟩))
            (hz₀mem.elim Or.inl fun h ↦ Or.inr (Or.inr h))⟩
        · have hne : GraphDVertex.c s ≠ .c r := fun h ↦ hw (h ▸ Finset.mem_insert_self _ _)
          exact ⟨.c r, Finset.mem_insert_self _ _,
            by simp only [graphD_adj, ne_eq]; exact fun h ↦ hne (congrArg _ h)⟩
      · exact absurd hj (hexC j)

/-- For `1 ≤ m` and `1 ≤ n`, $\gamma_{\mathrm{aut}}(\mathcal{D}_{m,n}) = m + n + 1$. -/
theorem autonomousDominationNumber_graphD {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    autonomousDominationNumber (graphD m n) = m + n + 1 := by
  refine le_antisymm (autonomousDominationNumber_graphD_le hm hn) ?_
  rw [le_autonomousDominationNumber_iff]
  intro S hSc hS
  have hS_ge : m + 2 ≤ S.card := by
    have := (eternalDominationNumber_graphD hm hn).symm.trans_le
      (eternalDominationNumber_le_autonomousDominationNumber (graphD m n))
    have := autonomousDominationNumber_le_of_isAutonomousDominatingSet hS
    omega
  let I : Finset (GraphDVertex m n) := insert (.a 0) (insert (.c ⟨0, hn⟩) (Finset.univ.image .b2))
  have hI_indep : (graphD m n).IsIndepSet (I : Set _) := by
    intro u hu v hv huv
    simp only [I, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hu hv
    rcases hu with rfl | rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | rfl | ⟨i', rfl⟩ <;>
      first | exact absurd rfl huv | simp
  have hI_dom : (graphD m n).IsDominatingSet (I : Set _) := by
    refine ((graphD m n).isDominatingSet_iff _).mpr fun v hv ↦ ?_
    rcases v with i | i | i | j
    · fin_cases i
      · exact absurd (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hv
      · exact ⟨.a 0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by simp⟩
    · exact ⟨.b2 i, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), by simp⟩
    · exact absurd (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))) hv
    · have hj0 : j ≠ ⟨0, hn⟩ := fun h ↦ hv (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _)))
      exact ⟨.c ⟨0, hn⟩, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)), by simp [hj0]⟩
  have hcompl : ((graphD m n).induce (I : Set _)ᶜ).Preconnected := by
    let U : Set (GraphDVertex m n) := (I : Set _)ᶜ
    let H := (graphD m n).induce U
    have ha1U : (.a 1 : GraphDVertex m n) ∈ U := by simp [U, I]
    have hreach : ∀ x : U, H.Reachable ⟨.a 1, ha1U⟩ x := fun ⟨x, hx⟩ ↦ by
      have hxI : x ∉ I := fun hm ↦ hx (Finset.mem_coe.mpr hm)
      rcases x with i | i | i | j
      · fin_cases i
        · exact absurd (Finset.mem_insert_self _ _) hxI
        · exact Reachable.refl _
      · exact Adj.reachable (show (graphD m n).Adj (.a 1) (.b1 i) by simp)
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) hxI
      · exact Adj.reachable (show (graphD m n).Adj (.a 1) (.c j) by simp)
    exact fun u v ↦ (hreach u).symm.trans (hreach v)
  let k : ℕ := S.card - m - 1
  have hk_le : k ≤ n := by omega
  let embC : Fin k ↪ GraphDVertex m n :=
    ⟨fun x ↦ .c (Fin.castLE hk_le x), fun _ _ h ↦ by
      injection h with h'; exact Fin.castLE_injective hk_le h'⟩
  let C_pref : Finset (GraphDVertex m n) := Finset.univ.map embC
  let T : Finset (GraphDVertex m n) := insert (.a 0) (Finset.univ.image .b2 ∪ C_pref)
  have hIT : I ⊆ T := fun x hx ↦ by
    simp only [I, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hTcard : T.card = S.card := by
    have hdisj : Disjoint (Finset.univ.image GraphDVertex.b2 : Finset (GraphDVertex m n))
        C_pref := Finset.disjoint_left.mpr fun _ hx hy ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, h⟩ := Finset.mem_map.mp hy
      simp [embC] at h
    have ha0_not : (.a 0 : GraphDVertex m n) ∉ Finset.univ.image .b2 ∪ C_pref := by
      simp [C_pref, embC]
    rw [Finset.card_insert_of_notMem ha0_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
      Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  have hautT : IsAutonomousDominatingSet (graphD m n) (T : Set _) :=
    hS.of_reflTransGen (hS.reflTransGen_of_superset_isIndepSet hI_indep hI_dom hcompl hIT
      hTcard.symm)
  let i₀ : Fin m := ⟨0, hm⟩
  let j_last : Fin n := ⟨n - 1, by omega⟩
  have hb2_mem : .b2 i₀ ∈ T := hIT (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hb1_not : .b1 i₀ ∉ T := by simp [T, C_pref, embC]
  have ha0_mem : .a 0 ∈ T := Finset.mem_insert_self _ _
  have ha1_not : .a 1 ∉ T := by simp [T, C_pref, embC]
  have hclast_not : .c j_last ∉ T := by
    simp only [T, C_pref, embC, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_map, not_or, not_exists]
    refine ⟨by simp, fun i h ↦ by simp at h, fun x h ↦ ?_⟩
    injection h with hx
    have hval : x.val = n - 1 := congrArg Fin.val hx
    have : x.val < k := x.isLt
    omega
  let T₁ : Finset (GraphDVertex m n) := insert (.b1 i₀) (T.erase (.b2 i₀))
  have hdom₁ : (graphD m n).IsDominatingSet (T₁ : Set _) :=
    isDominatingSet_insert_erase hautT.isDominatingSet (by simp) fun w hw hadj ↦ by
      rcases w with a | b | b | c <;> simp only [graphD_adj] at hadj
      exact absurd (hadj ▸ Finset.mem_insert_self _ _) hw
  have haut₁ : IsAutonomousDominatingSet (graphD m n) (T₁ : Set _) :=
    adjDom_step hautT hb2_mem hb1_not (by simp) hdom₁
  have ha0₁ : .a 0 ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, ha0_mem⟩)
  have ha1₁ : .a 1 ∉ T₁ := fun hm ↦ (Finset.mem_insert.mp hm).elim (by simp)
    fun h ↦ ha1_not (Finset.mem_of_mem_erase h)
  let T₂ : Finset (GraphDVertex m n) := insert (.a 1) (T₁.erase (.a 0))
  have hdom₂ : (graphD m n).IsDominatingSet (T₂ : Set _) :=
    isDominatingSet_insert_erase hdom₁ (by simp) fun w hw hadj ↦ by
      rcases w with k' | k' | k' | r <;> simp only [graphD_adj] at hadj
      · fin_cases k'
        · exact absurd rfl hadj
        · exact absurd (Finset.mem_insert_self _ _) hw
      · exact ⟨.a 1, Finset.mem_insert_self _ _, by simp⟩
      · simp at hadj
  have haut₂ : IsAutonomousDominatingSet (graphD m n) (T₂ : Set _) :=
    adjDom_step haut₁ ha0₁ ha1₁ (by simp) hdom₂
  have ha1₂ : .a 1 ∈ T₂ := Finset.mem_insert_self _ _
  have hclast₂ : .c j_last ∉ T₂ := fun hm ↦ (Finset.mem_insert.mp hm).elim (by simp)
    fun h ↦ ((Finset.mem_erase.mp h).2 |> fun h1 ↦ (Finset.mem_insert.mp h1).elim (by simp)
      fun h2 ↦ hclast_not (Finset.mem_of_mem_erase h2))
  have hb1₂ : .b1 i₀ ∈ T₂ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨by simp, Finset.mem_insert_self _ _⟩)
  let T₃ : Finset (GraphDVertex m n) := insert (.c j_last) (T₂.erase (.a 1))
  have hdom₃ : (graphD m n).IsDominatingSet (T₃ : Set _) :=
    isDominatingSet_insert_erase hdom₂ (by simp) fun w hw hadj ↦ by
      have hb1₃ : .b1 i₀ ∈ T₃ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hb1₂⟩)
      rcases w with k' | k' | k' | s <;> simp only [graphD_adj] at hadj
      · fin_cases k'
        · exact ⟨.b1 i₀, hb1₃, by simp⟩
        · exact absurd rfl hadj
      · have hne : GraphDVertex.b1 k' ≠ .b1 i₀ := fun h ↦ hw (h ▸ hb1₃)
        exact ⟨.b1 i₀, hb1₃, by simp only [graphD_adj, ne_eq]; exact fun h ↦ hne (congrArg _ h)⟩
      · have hne : GraphDVertex.c s ≠ .c j_last :=
          fun h ↦ hw (h ▸ Finset.mem_insert_self _ _)
        exact ⟨.c j_last, Finset.mem_insert_self _ _,
          by simp only [graphD_adj, ne_eq]; exact fun h ↦ hne (congrArg _ h)⟩
  have haut₃ : IsAutonomousDominatingSet (graphD m n) (T₃ : Set _) :=
    adjDom_step haut₂ ha1₂ hclast₂ (by simp) hdom₃
  have hb2_not₃ : .b2 i₀ ∉ T₃ := fun hm ↦ (Finset.mem_insert.mp hm).elim (by simp)
    fun h ↦ (Finset.mem_erase.mp h).2 |> fun h1 ↦ (Finset.mem_insert.mp h1).elim (by simp)
      fun h2 ↦ (Finset.mem_erase.mp h2).2 |> fun h3 ↦ (Finset.mem_insert.mp h3).elim (by simp)
        fun h4 ↦ (Finset.mem_erase.mp h4).1 rfl
  obtain ⟨u, _, hadju, hdom₄⟩ := ((graphD m n).isGuardSecureDominatingSet_coe_iff T₃).mp
    haut₃.isSecureDominatingSet (.b2 i₀) hb2_not₃
  have hub1 : u = .b1 i₀ := by
    rcases u with k' | k' | k' | s <;> simp only [graphD_adj] at hadju
    exact congrArg _ hadju
  subst hub1
  let T₄ : Finset (GraphDVertex m n) := insert (.b2 i₀) (T₃.erase (.b1 i₀))
  have ha0_not₄ : (.a 0 : GraphDVertex m n) ∉ T₄ := fun hm ↦
    (Finset.mem_insert.mp hm).elim (by simp) fun h ↦ (Finset.mem_erase.mp h).2 |>
      fun h1 ↦ (Finset.mem_insert.mp h1).elim (by simp) fun h2 ↦ (Finset.mem_erase.mp h2).2 |>
        fun h3 ↦ (Finset.mem_insert.mp h3).elim (by simp) fun h4 ↦ (Finset.mem_erase.mp h4).1 rfl
  obtain ⟨w, hwT₄, hadjw⟩ := ((graphD m n).isDominatingSet_iff (T₄ : Set _)).mp hdom₄ (.a 0)
    (Finset.mem_coe.not.mpr ha0_not₄)
  rcases Finset.mem_insert.mp hwT₄ with rfl | hw
  · simp at hadjw
  · obtain ⟨hwb1, hwT₃⟩ := Finset.mem_erase.mp hw
    rcases w with k' | k' | k' | s <;> simp only [graphD_adj] at hadjw
    · fin_cases k'
      · exact absurd rfl hadjw
      · exact (Finset.mem_erase.mp (Finset.mem_insert.mp hwT₃ |>.resolve_left (by simp))).1 rfl
    · rcases Finset.mem_insert.mp hwT₃ with h | h
      · simp at h
      · rcases Finset.mem_insert.mp (Finset.mem_erase.mp h).2 with h1 | h1
        · simp at h1
        · rcases Finset.mem_insert.mp (Finset.mem_erase.mp h1).2 with h2 | h2
          · exact hwb1 h2
          · exact absurd (Finset.mem_of_mem_erase h2) (by
              simp only [T, C_pref, embC, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_univ, true_and, Finset.mem_map, not_or, not_exists]
              exact ⟨by simp, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩)
    · simp at hadjw

/-- Boundary witness: $\gamma(\mathcal{D}_{0,1}) = 1$. -/
theorem dominationNumber_graphD_zero_one : (graphD 0 1).dominationNumber = 1 := by
  have : Nonempty (GraphDVertex 0 1) := ⟨.a 1⟩
  refine le_antisymm ?_ (graphD 0 1).one_le_dominationNumber_of_nonempty
  have hdom : (graphD 0 1).IsDominatingSet (({.a 1} : Finset (GraphDVertex 0 1)) : Set _) := by
    refine ((graphD 0 1).isDominatingSet_iff _).mpr fun v hv ↦ ?_
    rcases v with i | i | i | j
    · fin_cases i
      · exact ⟨.a 1, Finset.mem_coe.mpr (Finset.mem_singleton_self _), by simp⟩
      · exact absurd (Finset.mem_coe.mpr (Finset.mem_singleton_self _)) hv
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact ⟨.a 1, Finset.mem_coe.mpr (Finset.mem_singleton_self _), by simp⟩
  exact ((graphD 0 1).dominationNumber_le_of_isDominatingSet hdom).trans_eq
    (Finset.card_singleton _)

/-- Boundary witness: for $m = 0, n = 2$, $\gamma_{\mathrm{aut}}(\mathcal{D}_{0,2}) = 2 \neq
m + n + 1$, showing `1 ≤ m` is required in `autonomousDominationNumber_graphD`. -/
theorem autonomousDominationNumber_graphD_zero_two :
    autonomousDominationNumber (graphD 0 2) = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom2 : (graphD 0 2).dominationNumber ≤ 2 := by
      have hdom : (graphD 0 2).IsDominatingSet
          (({.a 0, .c 0} : Finset (GraphDVertex 0 2)) : Set _) := by
        refine ((graphD 0 2).isDominatingSet_iff _).mpr fun v hv ↦ ?_
        rcases v with i | i | i | j
        · fin_cases i
          · exact absurd (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hv
          · exact ⟨.a 0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by simp⟩
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · fin_cases j
          · exact absurd (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _))) hv
          · exact ⟨.c 0, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _)), by simp⟩
      exact ((graphD 0 2).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
    refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet hdom2 fun S hSc hSdom ↦ ?_
    have ha01 : .a 0 ∈ S ∨ .a 1 ∈ S := by
      by_cases ha0 : .a 0 ∈ S
      · exact Or.inl ha0
      · obtain ⟨u, huS, hadj⟩ := ((graphD 0 2).isDominatingSet_iff (S : Set _)).mp hSdom (.a 0)
          (Finset.mem_coe.not.mpr ha0)
        rcases u with k | k | k | j
        · simp only [graphD_adj] at hadj
          fin_cases k
          · exact absurd rfl hadj
          · exact Or.inr (Finset.mem_coe.mp huS)
        · exact Fin.elim0 k
        · exact Fin.elim0 k
        · simp at hadj
    refine ((graphD 0 2).isGuardSecureDominatingSet_coe_iff S).mpr fun v hvS ↦ ?_
    rcases v with i | i | i | j
    · fin_cases i
      · have ha1 : .a 1 ∈ S := ha01.elim (fun h ↦ absurd h hvS) id
        refine ⟨.a 1, ha1, by simp,
          isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha1, hSc]; omega)
        obtain ⟨hz₀1, hz₀S⟩ := Finset.mem_erase.mp hz₀
        rcases w with k | k | k | r
        · simp only [graphD_adj] at hadj
          fin_cases k
          · exact absurd (Finset.mem_insert_self _ _) hw
          · exact absurd rfl hadj
        · exact Fin.elim0 k
        · exact Fin.elim0 k
        · rcases z₀ with m' | m' | m' | s
          · fin_cases m'
            · exact absurd hz₀S hvS
            · exact absurd rfl hz₀1
          · exact Fin.elim0 m'
          · exact Fin.elim0 m'
          · have hne : GraphDVertex.c r ≠ .c s :=
              fun h ↦ hw (Finset.mem_insert_of_mem (h ▸ hz₀))
            exact ⟨.c s, Finset.mem_insert_of_mem hz₀,
              by simp only [graphD_adj, ne_eq]; exact fun h ↦ hne (congrArg _ h)⟩
      · have ha0 : .a 0 ∈ S := ha01.elim id (fun h ↦ absurd h hvS)
        refine ⟨.a 0, ha0, by simp,
          isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
        rcases w with k | k | k | r
        · simp only [graphD_adj] at hadj
          fin_cases k
          · exact absurd rfl hadj
          · exact absurd (Finset.mem_insert_self _ _) hw
        · exact Fin.elim0 k
        · exact Fin.elim0 k
        · simp at hadj
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · by_cases hexC : ∃ s : Fin 2, .c s ∈ S
      · obtain ⟨s, hsS⟩ := hexC
        have hsj : s ≠ j := fun h ↦ hvS (h ▸ hsS)
        refine ⟨.c s, hsS, by simp [hsj],
          isDominatingSet_insert_erase hSdom (by simp [hsj]) fun w hw hadj ↦ ?_⟩
        rcases w with k | k | k | r
        · simp only [graphD_adj] at hadj
          fin_cases k
          · simp at hadj
          · exact ⟨.c j, Finset.mem_insert_self _ _, by simp⟩
        · exact Fin.elim0 k
        · exact Fin.elim0 k
        · have hne : GraphDVertex.c r ≠ .c j := fun h ↦ hw (h ▸ Finset.mem_insert_self _ _)
          exact ⟨.c j, Finset.mem_insert_self _ _,
            by simp only [graphD_adj, ne_eq]; exact fun h ↦ hne (congrArg _ h)⟩
      · push Not at hexC
        have ha01_both : .a 0 ∈ S ∧ .a 1 ∈ S := by
          have ha0 : .a 0 ∈ S := by
            by_contra ha0'
            have hsub : S ⊆ {.a 1} := fun x hxS ↦ by
              rcases x with k | k | k | s
              · fin_cases k
                · exact absurd hxS ha0'
                · exact Finset.mem_singleton_self _
              · exact Fin.elim0 k
              · exact Fin.elim0 k
              · exact absurd hxS (hexC s)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_singleton, hSc] at hle; omega
          have ha1 : .a 1 ∈ S := by
            by_contra ha1'
            have hsub : S ⊆ {.a 0} := fun x hxS ↦ by
              rcases x with k | k | k | s
              · fin_cases k
                · exact Finset.mem_singleton_self _
                · exact absurd hxS ha1'
              · exact Fin.elim0 k
              · exact Fin.elim0 k
              · exact absurd hxS (hexC s)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_singleton, hSc] at hle; omega
          exact ⟨ha0, ha1⟩
        refine ⟨.a 1, ha01_both.2, by simp,
          isDominatingSet_insert_erase hSdom (by simp) fun w hw hadj ↦ ?_⟩
        have ha0' : .a 0 ∈ insert (.c j) (S.erase (.a 1)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, ha01_both.1⟩)
        rcases w with k | k | k | r
        · simp only [graphD_adj] at hadj
          fin_cases k
          · exact absurd ha0' hw
          · exact absurd rfl hadj
        · exact Fin.elim0 k
        · exact Fin.elim0 k
        · have hne : GraphDVertex.c r ≠ .c j := fun h ↦ hw (h ▸ Finset.mem_insert_self _ _)
          exact ⟨.c j, Finset.mem_insert_self _ _,
            by simp only [graphD_adj, ne_eq]; exact fun h ↦ hne (congrArg _ h)⟩
  · have hI : (graphD 0 2).IsIndepSet (({.a 0, .c 0} : Finset (GraphDVertex 0 2)) : Set _) := by
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl huv | simp
    simpa using card_le_autonomousDominationNumber_of_isIndepSet hI

/-- Boundary witness: for $m = 1, n = 0$, $\gamma(\mathcal{D}_{1,0}) = 1 \neq m + 1$,
showing `1 ≤ n` is required in `dominationNumber_graphD`. -/
theorem dominationNumber_graphD_one_zero : (graphD 1 0).dominationNumber = 1 := by
  have : Nonempty (GraphDVertex 1 0) := ⟨.b1 0⟩
  refine le_antisymm ?_ (graphD 1 0).one_le_dominationNumber_of_nonempty
  have hdom : (graphD 1 0).IsDominatingSet (({.b1 0} : Finset (GraphDVertex 1 0)) : Set _) := by
    refine ((graphD 1 0).isDominatingSet_iff _).mpr fun v hv ↦ ?_
    rcases v with i | i | i | j
    · exact ⟨.b1 0, Finset.mem_coe.mpr (Finset.mem_singleton_self _), by simp⟩
    · fin_cases i; exact absurd (Finset.mem_coe.mpr (Finset.mem_singleton_self _)) hv
    · fin_cases i; exact ⟨.b1 0, Finset.mem_coe.mpr (Finset.mem_singleton_self _), by simp⟩
    · exact Fin.elim0 j
  exact ((graphD 1 0).dominationNumber_le_of_isDominatingSet hdom).trans_eq
    (Finset.card_singleton _)

/-- Boundary witness: for $m = 1, n = 0$, $\gamma_\infty(\mathcal{D}_{1,0}) = 2 \neq m + 2$,
showing `1 ≤ n` is required in `eternalDominationNumber_graphD`. -/
theorem eternalDominationNumber_graphD_one_zero :
    (graphD 1 0).eternalDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · let C : Bool → Set (GraphDVertex 1 0)
      | false => {.a 0, .a 1}
      | true => {.b1 0, .b2 0}
    have hcov : (⋃ b, C b) = Set.univ := by
      ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases v with i | i | i | j
      · fin_cases i
        · exact ⟨false, by simp [C]⟩
        · exact ⟨false, by simp [C]⟩
      · fin_cases i; exact ⟨true, by simp [C]⟩
      · fin_cases i; exact ⟨true, by simp [C]⟩
      · exact Fin.elim0 j
    have hclique : ∀ b, (graphD 1 0).IsClique (C b) := by
      rintro (_ | _) u hu v hv huv <;>
        simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv <;>
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl huv | simp
    exact ((graphD 1 0).eternalDominationNumber_le_of_clique_cover hcov hclique).trans_eq
      Fintype.card_bool
  · have hI : (graphD 1 0).IsIndepSet (({.a 0, .b2 0} : Finset (GraphDVertex 1 0)) : Set _) := by
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact absurd rfl huv | simp
    simpa using hI.card_le_eternalDominationNumber

end FamilyD

end Papers.arxiv_2109_06779
