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
# Section 7 Realizability Families: $\mathcal{A}_n$, $\mathcal{B}_{m,n}$, and $\mathcal{B}^0_n$

Formalizes the first two parameter-realization graph families from Section 7
(`autonomousDomination.tex:474-565`) of Peter Ulrickson, "Autonomous Domination"
(`arXiv:2109.06779v1`), under standard Lean axioms, together with exact witnesses for the source
discrepancies in both families and the repaired $m = 0$ family `graphBZero n`.

## Main declarations

- **Family $\mathcal{A}_n$** (`autonomousDomination.tex:474-509`): `GraphAVertex`, `graphA`,
  `graphA_adj`, `dominationNumber_graphA`, `eternalDominationNumber_graphA`,
  `autonomousDominationNumber_graphA`, `autonomousDominationNumber_graphA_two`,
  `autonomousDominationNumber_graphA_two_ne`.
- **Literal $\mathcal{B}_{m,n}$ and $\mathcal{B}^{\mathrm{ext}}_{m,n}$**
  (`autonomousDomination.tex:511-565`): `GraphBVertex`, `graphB`, `graphB_adj`,
  `dominationNumber_graphB_zero_zero`, `autonomousDominationNumber_graphB_zero_zero`,
  `autonomousDominationNumber_graphB_zero_zero_ne`, `graphBExtended`, `graphBExtended_adj`,
  `autonomousDominationNumber_graphBExtended_one_zero`,
  `autonomousDominationNumber_graphBExtended_one_zero_ne`.
- **Repaired $m = 0$ family $\mathcal{B}^0_n$**: `GraphBZeroVertex`, `graphBZero`,
  `graphBZero_adj`, `graphBZeroIso`, `dominationNumber_graphBZero`,
  `eternalDominationNumber_graphBZero`, `autonomousDominationNumber_graphBZero`.

## Formalization Notes

1. For $\mathcal{A}_n$ (`autonomousDomination.tex:474-509`), the proposition asserts
   $\gamma_{\mathrm{aut}}(\mathcal{A}_n) = n + 1$ for $n \ge 2$, omitting $g = n + 1$ in the
   lower bound. Actually $\gamma_{\mathrm{aut}}(\mathcal{A}_n) = n + 2$ for all $1 \le n$
   (`autonomousDominationNumber_graphA`), witnessed at $n = 2$ by
   `autonomousDominationNumber_graphA_two_ne` ($\gamma_{\mathrm{aut}}(\mathcal{A}_2) = 4 \ne 3$).
2. For $\mathcal{B}_{m,n}$ (`autonomousDomination.tex:511-565`), the literal definition omits
   `(a i, b i)` for $n + 1 \le i \le 2n + 3$, giving
   `autonomousDominationNumber_graphB_zero_zero_ne` ($2 \ne 3$). Extending `(a i, b i)` to all
   `i` (`graphBExtended`) still fails for $m \ge 1$ since guards accumulate on the `c`-spikes
   (`autonomousDominationNumber_graphBExtended_one_zero_ne`, $5 \ne 4$). Only the $m = 0$ extended
   family `graphBZero n` (isomorphic to `graphBExtended 0 n`) satisfies
   $\gamma = \gamma_\infty = 2$ and $\gamma_{\mathrm{aut}} = n + 3$
   (`autonomousDominationNumber_graphBZero`).
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph Function

private lemma reflTransGen_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S A B : Finset V}
    (hSA : Relation.ReflTransGen G.AdjacentDominatingSets (S : Set V) (A : Set V))
    {u v : V} (hdomA : G.IsDominatingSet (A : Set V)) (hdomB : G.IsDominatingSet (B : Set V))
    (hu : u ∈ A) (hv : v ∉ A) (hadj : G.Adj u v) (heq : B = insert v (A.erase u)) :
    Relation.ReflTransGen G.AdjacentDominatingSets (S : Set V) (B : Set V) :=
  hSA.tail ((G.adjacentDominatingSets_iff _ _).mpr
    ⟨hdomA, hdomB, (G.adjacentSets_coe_iff A B).mpr ⟨u, hu, v, hv, hadj, heq⟩⟩)

private lemma mem_coe_insert_self {V : Type*} [DecidableEq V] (v u : V) (S : Finset V) :
    v ∈ ((insert v (S.erase u) : Finset V) : Set V) :=
  Finset.mem_coe.mpr (Finset.mem_insert_self _ _)

private lemma mem_coe_insert_erase {V : Type*} [DecidableEq V] {v x u : V} {S : Finset V}
    (hx : x ∈ S) (hne : x ≠ u) : x ∈ ((insert v (S.erase u) : Finset V) : Set V) :=
  Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hx⟩))

/-! ### 1. Family $\mathcal{A}_n$ -/

section GraphA

/-- Vertex type of the graph $\mathcal{A}_n$ (`graphA n`), consisting of $2n+1$ lower vertices
`a i`, $2n$ upper vertices `b j`, and a universal apex `c`. -/
inductive GraphAVertex (n : ℕ) : Type
  /-- Lower clique vertex $a_i$ ($0$-indexed: $0 \le i \le 2n$). -/
  | a (i : Fin (2 * n + 1))
  /-- Upper clique vertex $b_j$ ($0$-indexed: $0 \le j < 2n$). -/
  | b (j : Fin (2 * n))
  /-- Universal apex vertex $c$. -/
  | c
  deriving DecidableEq

/-- Finite type instance for `GraphAVertex n`. -/
instance instFintypeGraphAVertex (n : ℕ) : Fintype (GraphAVertex n) :=
  let e : GraphAVertex n ≃ (Fin (2 * n + 1) ⊕ Fin (2 * n)) ⊕ Unit :=
    { toFun := fun | .a i => .inl (.inl i) | .b j => .inl (.inr j) | .c => .inr ()
      invFun := fun | .inl (.inl i) => .a i | .inl (.inr j) => .b j | .inr () => .c
      left_inv := fun | .a _ => rfl | .b _ => rfl | .c => rfl
      right_inv := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr () => rfl }
  Fintype.ofEquiv _ e.symm

/-- Nonempty instance for `GraphAVertex n`. -/
instance instNonemptyGraphAVertex (n : ℕ) : Nonempty (GraphAVertex n) := ⟨.c⟩

/-- The graph $\mathcal{A}_n$ on $4n + 2$ vertices (`autonomousDomination.tex:474-485`): cliques
on `a` and `b`, universal vertex `c`, matching edges `(a i, b i)`, and cross edges `(a i, b j)`
for `i < n` and `i + j + 1 < 2n`. -/
def graphA (n : ℕ) : SimpleGraph (GraphAVertex n) where
  Adj u v := match u, v with
    | .a i, .a j => i ≠ j
    | .b i, .b j => i ≠ j
    | .a i, .b j => i.val = j.val ∨ (i.val < n ∧ i.val + j.val + 1 < 2 * n)
    | .b j, .a i => i.val = j.val ∨ (i.val < n ∧ i.val + j.val + 1 < 2 * n)
    | .c, .a _ | .a _, .c | .c, .b _ | .b _, .c => True
    | .c, .c => False
  symm := ⟨fun u v h ↦ match u, v with
    | .a _, .a _ | .b _, .b _ => h.symm
    | .a _, .b _ | .b _, .a _ | .c, .a _ | .a _, .c | .c, .b _ | .b _, .c | .c, .c => h⟩
  loopless := ⟨fun u h ↦ match u with | .a _ | .b _ => h rfl | .c => h⟩

/-- Adjacency characterization for `graphA n`. -/
@[simp, grind =]
theorem graphA_adj (n : ℕ) (u v : GraphAVertex n) :
    (graphA n).Adj u v ↔ match u, v with
      | .a i, .a j => i ≠ j
      | .b i, .b j => i ≠ j
      | .a i, .b j => i.val = j.val ∨ (i.val < n ∧ i.val + j.val + 1 < 2 * n)
      | .b j, .a i => i.val = j.val ∨ (i.val < n ∧ i.val + j.val + 1 < 2 * n)
      | .c, .a _ | .a _, .c | .c, .b _ | .b _, .c => True
      | .c, .c => False :=
  Iff.rfl

private lemma isDominatingSet_graphA_of_c_mem {n : ℕ} {S : Set (GraphAVertex n)}
    (hc : GraphAVertex.c ∈ S) : (graphA n).IsDominatingSet S :=
  ((graphA n).isDominatingSet_iff S).mpr fun x hx ↦
    ⟨.c, hc, by cases x with | c => exact absurd hc hx | _ => simp⟩

private lemma isDominatingSet_graphA_of_a_and_b {n : ℕ} {S : Set (GraphAVertex n)}
    {i : Fin (2 * n + 1)} {j : Fin (2 * n)}
    (ha : GraphAVertex.a i ∈ S) (hb : GraphAVertex.b j ∈ S) :
    (graphA n).IsDominatingSet S :=
  ((graphA n).isDominatingSet_iff S).mpr fun x hx ↦ by
    cases x with
    | a i' => exact ⟨.a i, ha, by rw [graphA_adj]; exact fun h ↦ hx (h ▸ ha)⟩
    | b j' => exact ⟨.b j, hb, by rw [graphA_adj]; exact fun h ↦ hx (h ▸ hb)⟩
    | c => exact ⟨.a i, ha, by simp⟩

/-- Every $\mathcal{A}_n$ has domination number `1` via the universal apex `c`. -/
theorem dominationNumber_graphA (n : ℕ) : (graphA n).dominationNumber = 1 :=
  le_antisymm
    (((graphA n).dominationNumber_le_of_isDominatingSet
      (S := ({GraphAVertex.c} : Finset (GraphAVertex n)))
      (isDominatingSet_graphA_of_c_mem (by simp))).trans_eq (Finset.card_singleton _))
    ((graphA n).one_le_dominationNumber_of_nonempty)

/-- For `1 ≤ n`, $\mathcal{A}_n$ has eternal domination number `2`. -/
theorem eternalDominationNumber_graphA {n : ℕ} (hn : 1 ≤ n) :
    (graphA n).eternalDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · let C : Bool → Set (GraphAVertex n) := fun b ↦
      if b then {x | x = .c ∨ ∃ i, x = .a i} else {x | ∃ j, x = .b j}
    have hcov : (⋃ b, C b) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      cases x with
      | a i => exact Set.mem_iUnion.mpr ⟨true, Or.inr ⟨i, rfl⟩⟩
      | b j => exact Set.mem_iUnion.mpr ⟨false, ⟨j, rfl⟩⟩
      | c => exact Set.mem_iUnion.mpr ⟨true, Or.inl rfl⟩
    have hclique : ∀ b, (graphA n).IsClique (C b) := fun b u hu v hv hne ↦ by
      cases b
      · obtain ⟨j₁, rfl⟩ := hu; obtain ⟨j₂, rfl⟩ := hv
        simpa using fun h ↦ hne (congrArg GraphAVertex.b h)
      · rcases hu with rfl | ⟨i₁, rfl⟩ <;> rcases hv with rfl | ⟨i₂, rfl⟩ <;>
          first
          | exact absurd rfl hne
          | (simp; done)
          | simpa using fun h ↦ hne (congrArg GraphAVertex.a h)
    exact ((graphA n).eternalDominationNumber_le_of_clique_cover hcov hclique).trans_eq
      Fintype.card_bool
  · let aMax : GraphAVertex n := .a ⟨2 * n, by omega⟩
    let bZero : GraphAVertex n := .b ⟨0, by omega⟩
    have hI : (graphA n).IsIndepSet (({aMax, bZero} : Finset _) : Set _) :=
      fun u hu v hv hne' hadj ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact hne' rfl | (simp only [aMax, bZero, graphA_adj] at hadj; omega)
    simpa [Finset.card_pair (by simp [aMax, bZero] : aMax ≠ bZero)] using
      hI.card_le_eternalDominationNumber

private lemma graphA_isSecureDominatingSet_of_card {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (GraphAVertex n)} (hSc : S.card = n + 2)
    (hdom : (graphA n).IsDominatingSet (S : Set _)) :
    (graphA n).IsGuardSecureDominatingSet (S : Set _) := by
  classical
  refine ((graphA n).isGuardSecureDominatingSet_coe_iff S).mpr fun v hvS ↦ ?_
  by_cases hc : GraphAVertex.c ∈ S
  · by_cases ha : ∃ i, GraphAVertex.a i ∈ S
    · obtain ⟨i, hi⟩ := ha
      cases v with
      | c => exact absurd hc hvS
      | a k => exact ⟨.a i, hi, by rw [graphA_adj]; exact fun h ↦ hvS (h ▸ hi),
          isDominatingSet_graphA_of_c_mem (mem_coe_insert_erase hc (by simp))⟩
      | b m =>
        by_cases hb : ∃ j, GraphAVertex.b j ∈ S
        · obtain ⟨j, hj⟩ := hb
          exact ⟨.b j, hj, by rw [graphA_adj]; exact fun h ↦ hvS (h ▸ hj),
            isDominatingSet_graphA_of_c_mem (mem_coe_insert_erase hc (by simp))⟩
        · push Not at hb
          exact ⟨.c, hc, by simp, isDominatingSet_graphA_of_a_and_b (i := i) (j := m)
            (mem_coe_insert_erase hi (by simp)) (mem_coe_insert_self _ _ _)⟩
    · push Not at ha
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hc, hSc]; omega : 0 < (S.erase .c).card)
      obtain ⟨hwc, hwS⟩ := Finset.mem_erase.mp hw
      have hwb : ∃ j, w = .b j := match w with
        | .a i => absurd hwS (ha i) | .b j => ⟨j, rfl⟩ | .c => absurd rfl hwc
      obtain ⟨j, rfl⟩ := hwb
      cases v with
      | c => exact absurd hc hvS
      | b m => exact ⟨.b j, hwS, by rw [graphA_adj]; exact fun h ↦ hvS (h ▸ hwS),
          isDominatingSet_graphA_of_c_mem (mem_coe_insert_erase hc (by simp))⟩
      | a k => exact ⟨.c, hc, by simp, isDominatingSet_graphA_of_a_and_b (i := k) (j := j)
          (mem_coe_insert_self _ _ _) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw))⟩
  · by_cases hb : ∃ j, GraphAVertex.b j ∈ S
    · obtain ⟨j, hj⟩ := hb
      have ha : ∃ i, GraphAVertex.a i ∈ S := by
        by_contra hno; push Not at hno
        let aMaxIdx : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
        obtain ⟨u, huS, hadj⟩ := ((graphA n).isDominatingSet_iff _).mp hdom (.a aMaxIdx)
          (Finset.mem_coe.not.mpr (hno aMaxIdx))
        cases u with
        | a i => exact absurd (Finset.mem_coe.mp huS) (hno i)
        | b l => simp only [aMaxIdx, graphA_adj] at hadj; omega
        | c => exact hc (Finset.mem_coe.mp huS)
      obtain ⟨i, hi⟩ := ha
      cases v with
      | c => exact ⟨.a i, hi, by simp,
          isDominatingSet_graphA_of_c_mem (mem_coe_insert_self _ _ _)⟩
      | a k => exact ⟨.a i, hi, by rw [graphA_adj]; exact fun h ↦ hvS (h ▸ hi),
          isDominatingSet_graphA_of_a_and_b (i := k) (j := j)
            (mem_coe_insert_self _ _ _) (mem_coe_insert_erase hj (by simp))⟩
      | b m => exact ⟨.b j, hj, by rw [graphA_adj]; exact fun h ↦ hvS (h ▸ hj),
          isDominatingSet_graphA_of_a_and_b (i := i) (j := m)
            (mem_coe_insert_erase hi (by simp)) (mem_coe_insert_self _ _ _)⟩
    · push Not at hb
      let A : Finset (Fin (2 * n + 1)) := Finset.univ.filter fun i ↦ GraphAVertex.a i ∈ S
      have hSA : S = A.image GraphAVertex.a := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
        cases x with
        | a i => exact ⟨fun hx ↦ ⟨i, hx, rfl⟩, fun ⟨_, hi', h⟩ ↦ (GraphAVertex.a.inj h) ▸ hi'⟩
        | b j => exact ⟨fun hx ↦ absurd hx (hb j), fun ⟨_, _, h⟩ ↦ by cases h⟩
        | c => exact ⟨fun hx ↦ absurd hx hc, fun ⟨_, _, h⟩ ↦ by cases h⟩
      have hAc : A.card = n + 2 := by
        rw [hSA, Finset.card_image_of_injective _ fun _ _ h ↦ GraphAVertex.a.inj h] at hSc
        exact hSc
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      let imin := A.min' hAne
      have himinS : GraphAVertex.a imin ∈ S := (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2
      have himin_lt : imin.val < n := by
        let b0 : Fin (2 * n) := ⟨0, by omega⟩
        obtain ⟨u, huS, hadj⟩ := ((graphA n).isDominatingSet_iff _).mp hdom (.b b0)
          (Finset.mem_coe.not.mpr (hb b0))
        cases u with
        | c => exact absurd (Finset.mem_coe.mp huS) hc
        | b l => exact absurd (Finset.mem_coe.mp huS) (hb l)
        | a i₀ =>
          have hle := Finset.min'_le A i₀
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp huS⟩)
          simp only [b0, graphA_adj] at hadj; exact lt_of_le_of_lt hle (by omega : i₀.val < n)
      have hcov_tail : ∀ j : Fin (2 * n), 2 * n ≤ imin.val + j.val + 1 →
          GraphAVertex.a ⟨j.val, by omega⟩ ∈ S := fun j hj ↦ by
        obtain ⟨u, huS, hadj⟩ := ((graphA n).isDominatingSet_iff _).mp hdom (.b j)
          (Finset.mem_coe.not.mpr (hb j))
        cases u with
        | c => exact absurd (Finset.mem_coe.mp huS) hc
        | b l => exact absurd (Finset.mem_coe.mp huS) (hb l)
        | a i₁ =>
          have hle : imin.val ≤ i₁.val := Finset.min'_le A i₁
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp huS⟩)
          simp only [graphA_adj] at hadj
          exact (Fin.ext (by omega : i₁.val = j.val) : i₁ = ⟨j.val, by omega⟩) ▸
            Finset.mem_coe.mp huS
      let K : Finset (Fin (2 * n + 1)) := insert imin (Finset.univ.filter fun i ↦
        i.val < 2 * n ∧ 2 * n ≤ imin.val + i.val + 1)
      have hK_card : K.card ≤ n + 1 := by
        let J : Finset ℕ := Finset.Ico (2 * n - 1 - imin.val) (2 * n)
        have hsub : (Finset.univ.filter fun i : Fin (2 * n + 1) ↦
            i.val < 2 * n ∧ 2 * n ≤ imin.val + i.val + 1).image Fin.val ⊆ J := fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hi).2; omega,
            (Finset.mem_filter.mp hi).2.1⟩
        have hfc := (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
          (Finset.card_le_card hsub)
        have hJc : J.card = imin.val + 1 := by simp only [J, Nat.card_Ico]; omega
        exact (Finset.card_insert_le _ _).trans (by omega)
      obtain ⟨r, hr⟩ := Finset.card_pos.mp
        (by have := Finset.card_le_card_sdiff_add_card (s := A) (t := K)
            omega : 0 < (A \ K).card)
      obtain ⟨hrA, hrK⟩ := Finset.mem_sdiff.mp hr
      have hrS : GraphAVertex.a r ∈ S := (Finset.mem_filter.mp hrA).2
      have hr_ne_min : r ≠ imin := fun h ↦ hrK (h ▸ Finset.mem_insert_self _ _)
      have hnotK : ∀ i : Fin (2 * n + 1), i.val < 2 * n → 2 * n ≤ imin.val + i.val + 1 →
          i ≠ r := fun i hlt hge heq ↦ hrK (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hlt, heq ▸ hge⟩))
      cases v with
      | c => exact ⟨.a r, hrS, by simp,
          isDominatingSet_graphA_of_c_mem (mem_coe_insert_self _ _ _)⟩
      | a k =>
        refine ⟨.a r, hrS, by rw [graphA_adj]; exact fun h ↦ hvS (h ▸ hrS),
          ((graphA n).isDominatingSet_iff _).mpr fun x hx ↦ ?_⟩
        have himin_er := mem_coe_insert_erase (v := GraphAVertex.a k) (u := .a r) himinS
          (fun h ↦ hr_ne_min (GraphAVertex.a.inj h).symm)
        cases x with
        | c => exact ⟨.a imin, himin_er, by simp⟩
        | a m => exact ⟨.a imin, himin_er, by rw [graphA_adj]; exact fun h ↦ hx (h ▸ himin_er)⟩
        | b j =>
          by_cases hlt : imin.val + j.val + 1 < 2 * n
          · exact ⟨.a imin, himin_er, by simp [himin_lt, hlt]⟩
          · push Not at hlt
            exact ⟨.a ⟨j.val, by omega⟩, mem_coe_insert_erase (hcov_tail j hlt)
              (by simp [hnotK ⟨j.val, by omega⟩ j.isLt hlt]), by simp⟩
      | b m =>
        obtain ⟨u, huS, hadj⟩ := ((graphA n).isDominatingSet_iff _).mp hdom (.b m)
          (Finset.mem_coe.not.mpr hvS)
        obtain ⟨w, hw⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem (Finset.mem_coe.mp huS), hSc]; omega :
            0 < (S.erase u).card)
        have hwa : ∃ i', w = .a i' := match w with
          | .a i' => ⟨i', rfl⟩
          | .b l => absurd (Finset.mem_erase.mp hw).2 (hb l)
          | .c => absurd (Finset.mem_erase.mp hw).2 hc
        obtain ⟨i', rfl⟩ := hwa
        exact ⟨u, Finset.mem_coe.mp huS, hadj.symm, isDominatingSet_graphA_of_a_and_b
          (i := i') (j := m) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw))
          (mem_coe_insert_self _ _ _)⟩

private lemma graphA_reach_no_b_of_c_mem {n : ℕ} (hn : 1 ≤ n) {A : Finset (GraphAVertex n)}
    (hc : GraphAVertex.c ∈ A) (hAc : A.card ≤ n + 1) :
    ∃ B : Finset (GraphAVertex n),
      Relation.ReflTransGen (graphA n).AdjacentDominatingSets (A : Set _) (B : Set _) ∧
        GraphAVertex.c ∈ B ∧ (∀ j, GraphAVertex.b j ∉ B) ∧ B.card = A.card := by
  by_cases hb : ∃ j, GraphAVertex.b j ∈ A
  · obtain ⟨j, hjA⟩ := hb
    have ha_ex : ∃ i : Fin (2 * n + 1), GraphAVertex.a i ∉ A := by
      by_contra hno; push Not at hno
      have hcard := Finset.card_le_card (s := Finset.univ.image (GraphAVertex.a (n := n)))
        (t := A) fun x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hno i
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ GraphAVertex.a.inj h, Finset.card_univ,
        Fintype.card_fin] at hcard; omega
    obtain ⟨i, hiA⟩ := ha_ex
    let A' : Finset (GraphAVertex n) := insert (.a i) (A.erase .c)
    let A'' : Finset (GraphAVertex n) := insert .c (A'.erase (.b j))
    have hjA' : GraphAVertex.b j ∈ A' :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hjA⟩)
    have hcA' : GraphAVertex.c ∉ A' := fun hm ↦ (Finset.mem_insert.mp hm).elim
      (by simp) fun hm' ↦ (Finset.mem_erase.mp hm').1 rfl
    have h1 := reflTransGen_step Relation.ReflTransGen.refl
      (isDominatingSet_graphA_of_c_mem (Finset.mem_coe.mpr hc))
      (isDominatingSet_graphA_of_a_and_b (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr hjA')) hc hiA (by simp) rfl
    have h2 := reflTransGen_step h1
      (isDominatingSet_graphA_of_a_and_b (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr hjA'))
      (isDominatingSet_graphA_of_c_mem (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
      hjA' hcA' (by simp) rfl
    have hA'c : A'.card = A.card := by
      have := Finset.card_pos.mpr ⟨GraphAVertex.c, hc⟩
      rw [Finset.card_insert_of_notMem (fun hm ↦ hiA (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem hc]; omega
    have hA''c : A''.card = A.card := by
      have := Finset.card_pos.mpr ⟨GraphAVertex.c, hc⟩
      rw [Finset.card_insert_of_notMem (fun hm ↦ hcA' (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem hjA', hA'c]; omega
    have hfilt : (Finset.univ.filter fun l : Fin (2 * n) ↦ l ≠ j ∧ GraphAVertex.b l ∈ A).card <
        (Finset.univ.filter fun l : Fin (2 * n) ↦ GraphAVertex.b l ∈ A).card := by
      have heq : (Finset.univ.filter fun l : Fin (2 * n) ↦ l ≠ j ∧ GraphAVertex.b l ∈ A) =
          (Finset.univ.filter fun l : Fin (2 * n) ↦ GraphAVertex.b l ∈ A).erase j := by
        ext l; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      rw [heq]; exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩)
    obtain ⟨B, hrelB, hcB, hnoB, hBc⟩ :=
      graphA_reach_no_b_of_c_mem hn (Finset.mem_insert_self _ _) (hA''c.symm ▸ hAc)
    exact ⟨B, h2.trans hrelB, hcB, hnoB, hBc.trans hA''c⟩
  · push Not at hb; exact ⟨A, Relation.ReflTransGen.refl, hc, hb, rfl⟩
termination_by (Finset.univ.filter fun l : Fin (2 * n) ↦ GraphAVertex.b l ∈ A).card
decreasing_by simp_wf; exact hfilt

private lemma graphA_reach_eq_of_c_mem_no_b {n : ℕ} {A B : Finset (GraphAVertex n)}
    (hcA : GraphAVertex.c ∈ A) (hnoA : ∀ j, GraphAVertex.b j ∉ A)
    (hcB : GraphAVertex.c ∈ B) (hnoB : ∀ j, GraphAVertex.b j ∉ B) (hcard : A.card = B.card) :
    Relation.ReflTransGen (graphA n).AdjacentDominatingSets (A : Set _) (B : Set _) := by
  by_cases heq : A = B
  · subst heq; exact Relation.ReflTransGen.refl
  · have hne1 : (A \ B).Nonempty := by_contra fun h ↦ heq (Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h)) hcard.ge)
    have hne2 : (B \ A).Nonempty := by_contra fun h ↦ heq (Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h)) hcard.le).symm
    obtain ⟨u, hu⟩ := hne1; obtain ⟨v, hv⟩ := hne2
    obtain ⟨huA, huB⟩ := Finset.mem_sdiff.mp hu; obtain ⟨hvB, hvA⟩ := Finset.mem_sdiff.mp hv
    have hua : ∃ i, u = .a i := match u with
      | .a i => ⟨i, rfl⟩ | .b j => absurd huA (hnoA j) | .c => absurd hcB huB
    have hva : ∃ k, v = .a k := match v with
      | .a k => ⟨k, rfl⟩ | .b j => absurd hvB (hnoB j) | .c => absurd hcA hvA
    obtain ⟨i, rfl⟩ := hua; obtain ⟨k, rfl⟩ := hva
    have hik : i ≠ k := fun h ↦ hvA (h ▸ huA)
    let A' : Finset (GraphAVertex n) := insert (.a k) (A.erase (.a i))
    have hcA' : GraphAVertex.c ∈ A' :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hcA⟩)
    have h1 := reflTransGen_step Relation.ReflTransGen.refl
      (isDominatingSet_graphA_of_c_mem (Finset.mem_coe.mpr hcA))
      (isDominatingSet_graphA_of_c_mem (Finset.mem_coe.mpr hcA')) huA hvA (by simp [hik]) rfl
    have hnoA' : ∀ j, GraphAVertex.b j ∉ A' := fun j hm ↦
      (Finset.mem_insert.mp hm).elim (by simp) fun hm' ↦ hnoA j (Finset.mem_of_mem_erase hm')
    have hA'c : A'.card = B.card := by
      have := hcard ▸ Finset.card_pos.mpr ⟨GraphAVertex.a i, huA⟩
      rw [Finset.card_insert_of_notMem (fun hm ↦ hvA (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem huA, hcard]; omega
    have hsdiff : (A' \ B).card < (A \ B).card := by
      have heq' : A' \ B = (A \ B).erase (.a i) := by
        ext x; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨h1, hxB⟩ ↦ h1.elim (fun h ↦ absurd (h ▸ hvB) hxB) fun ⟨hne, hxA⟩ ↦
          ⟨hne, hxA, hxB⟩, fun ⟨hne, hxA, hxB⟩ ↦ ⟨Or.inr ⟨hne, hxA⟩, hxB⟩⟩
      rw [heq']; exact Finset.card_erase_lt_of_mem hu
    exact h1.trans (graphA_reach_eq_of_c_mem_no_b hcA' hnoA' hcB hnoB hA'c)
termination_by (A \ B).card

/-- For `1 ≤ n`, $\mathcal{A}_n$ has autonomous domination number `n + 2` (correcting the
`n + 1` claim in `autonomousDomination.tex:501`). -/
theorem autonomousDominationNumber_graphA {n : ℕ} (hn : 1 ≤ n) :
    autonomousDominationNumber (graphA n) = n + 2 := by
  refine le_antisymm ?_ ?_
  · exact autonomousDominationNumber_le_of_forall_isSecureDominatingSet
      ((dominationNumber_graphA n).le.trans (by omega))
      (fun S hSc hdom ↦ graphA_isSecureDominatingSet_of_card hn hSc hdom)
  · rw [le_autonomousDominationNumber_iff]
    intro S hSc hS
    have h2 : 2 ≤ S.card := (eternalDominationNumber_graphA hn) ▸
      (graphA n).eternalDominationNumber_le_of_isSetEternalDominatingSet
        hS.isSetEternalDominatingSet
    let t := S.card - 2
    have htn : t < n := by omega
    have hS_eq : S.card = t + 2 := by omega
    have hex0 : ∃ S₀ : Finset (GraphAVertex n),
        Relation.ReflTransGen (graphA n).AdjacentDominatingSets (S : Set _) (S₀ : Set _) ∧
          GraphAVertex.c ∈ S₀ ∧ S₀.card = S.card := by
      by_cases hc : GraphAVertex.c ∈ S
      · exact ⟨S, Relation.ReflTransGen.refl, hc, rfl⟩
      · obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let S₀ : Finset (GraphAVertex n) := insert .c (S.erase u)
        have hadj : (graphA n).Adj u .c := by
          cases u with | c => exact absurd huS hc | _ => simp
        refine ⟨S₀, reflTransGen_step Relation.ReflTransGen.refl hS.isDominatingSet
          (isDominatingSet_graphA_of_c_mem (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
          huS hc hadj rfl, Finset.mem_insert_self _ _, ?_⟩
        rw [Finset.card_insert_of_notMem (fun hm ↦ hc (Finset.mem_of_mem_erase hm)),
          Finset.card_erase_of_mem huS]; omega
    obtain ⟨S₀, hrel₀, hcS₀, hS₀c⟩ := hex0
    obtain ⟨B, hrelB, hcB, hnoB, hBc⟩ := graphA_reach_no_b_of_c_mem hn hcS₀ (by omega)
    let T_idx : Finset (Fin (2 * n + 1)) :=
      Finset.univ.filter fun j ↦ 2 * n - 1 - t ≤ j.val ∧ j.val < 2 * n
    let S₁ : Finset (GraphAVertex n) := insert .c (T_idx.image GraphAVertex.a)
    have hcS₁ : GraphAVertex.c ∈ S₁ := Finset.mem_insert_self _ _
    have hnoS₁ : ∀ j, GraphAVertex.b j ∉ S₁ := fun j hm ↦ by
      rcases Finset.mem_insert.mp hm with heq | hm'
      · cases heq
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hm'; cases heq
    have hT_card : T_idx.card = t + 1 := by
      have him : T_idx.image Fin.val = Finset.Ico (2 * n - 1 - t) (2 * n) := by
        ext x; simp only [T_idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]; omega
    have hS₁c : S₁.card = t + 2 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ fun _ _ h ↦ GraphAVertex.a.inj h, hT_card]
    have hrel₁ := graphA_reach_eq_of_c_mem_no_b hcB hnoB hcS₁ hnoS₁ (by omega)
    let atIdx : Fin (2 * n + 1) := ⟨t, by omega⟩
    have hat_not : GraphAVertex.a atIdx ∉ S₁ := by
      simp only [S₁, T_idx, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, GraphAVertex.a.injEq, false_or, not_exists, not_and]
      intro j hj heq; subst heq; simp only [atIdx] at hj; omega
    let S₂ : Finset (GraphAVertex n) := insert (.a atIdx) (S₁.erase .c)
    have hdomS₂ : (graphA n).IsDominatingSet (S₂ : Set _) := by
      refine ((graphA n).isDominatingSet_iff _).mpr fun x hx ↦ ?_
      have hatS₂ : GraphAVertex.a atIdx ∈ S₂ := Finset.mem_insert_self _ _
      cases x with
      | c => exact ⟨.a atIdx, Finset.mem_coe.mpr hatS₂, by simp⟩
      | a m => exact ⟨.a atIdx, Finset.mem_coe.mpr hatS₂,
          by rw [graphA_adj]; exact fun h ↦ hx (h ▸ Finset.mem_coe.mpr hatS₂)⟩
      | b j =>
        by_cases hlt : t + j.val + 1 < 2 * n
        · exact ⟨.a atIdx, Finset.mem_coe.mpr hatS₂, by simp [atIdx, htn, hlt]⟩
        · push Not at hlt
          let aj : Fin (2 * n + 1) := ⟨j.val, by omega⟩
          have hajS₁ : GraphAVertex.a aj ∈ S₁ := Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨aj, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp only [aj]; omega, j.isLt⟩, rfl⟩)
          exact ⟨.a aj, mem_coe_insert_erase hajS₁ (by simp), by simp [aj]⟩
    have hrel₂ := reflTransGen_step (hrel₀.trans hrelB |>.trans hrel₁)
      (isDominatingSet_graphA_of_c_mem (Finset.mem_coe.mpr hcS₁))
      hdomS₂ hcS₁ hat_not (by simp) rfl
    have hsec := (hS.of_reflTransGen hrel₂).isSecureDominatingSet
    let aMax : GraphAVertex n := .a ⟨2 * n, by omega⟩
    have haMax_not : aMax ∉ S₂ := by
      simp only [S₂, S₁, T_idx, Finset.mem_insert, Finset.mem_erase, ne_eq, GraphAVertex.a.injEq,
        reduceCtorEq, not_false_eq_true, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, false_or, true_and, not_or, not_exists, not_and, aMax]
      exact ⟨Fin.ext_iff.not.mpr (by dsimp only [atIdx]; omega), fun j hj heq ↦ by
        have := congrArg Fin.val heq; dsimp only at this; omega⟩
    obtain ⟨u, huS₂, _, hdomS₃⟩ := ((graphA n).isGuardSecureDominatingSet_coe_iff S₂).mp hsec
      aMax haMax_not
    let S₃ : Finset (GraphAVertex n) := insert aMax (S₂.erase u)
    have hmem_er : ∀ {x : GraphAVertex n}, x ∈ S₃ → x = aMax ∨ x = .a atIdx ∨
        ∃ j : Fin (2 * n + 1), x = .a j ∧ 2 * n - 1 - t ≤ j.val ∧ j.val < 2 * n := fun hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp (Finset.mem_erase.mp hx').2 with rfl | hx''
        · exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_insert.mp (Finset.mem_erase.mp hx'').2 with rfl | hx'''
          · exact absurd rfl (Finset.mem_erase.mp hx'').1
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'''
            exact Or.inr (Or.inr ⟨j, rfl, (Finset.mem_filter.mp hj).2⟩)
    rcases Finset.mem_insert.mp huS₂ with rfl | hu'
    · let b0 : GraphAVertex n := .b ⟨0, by omega⟩
      have hb0_not : b0 ∉ S₃ := fun hm ↦ by
        rcases hmem_er hm with h | h | ⟨j, h, _⟩ <;> simp [aMax, b0] at h
      obtain ⟨w, hwS₃, hadjw⟩ := ((graphA n).isDominatingSet_iff _).mp hdomS₃
        b0 (Finset.mem_coe.not.mpr hb0_not)
      rcases hmem_er (Finset.mem_coe.mp hwS₃) with rfl | rfl | ⟨j, rfl, hjlo, _⟩ <;>
        try (simp only [aMax, b0, graphA_adj] at hadjw; omega)
      exact absurd rfl (Finset.mem_erase.mp (Finset.mem_insert.mp (Finset.mem_coe.mp hwS₃)
        |>.resolve_left (by simp [aMax, atIdx]; omega))).1
    · have huS₁ := (Finset.mem_erase.mp hu').2
      rcases Finset.mem_insert.mp huS₁ with rfl | hu''
      · exact absurd rfl (Finset.mem_erase.mp hu').1
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu''
        obtain ⟨hjlo, hjhi⟩ := (Finset.mem_filter.mp hj).2
        let bj : GraphAVertex n := .b ⟨j.val, hjhi⟩
        have hbj_not : bj ∉ S₃ := fun hm ↦ by
          rcases hmem_er hm with h | h | ⟨j', h, _⟩ <;> simp [aMax, bj] at h
        obtain ⟨w, hwS₃, hadjw⟩ := ((graphA n).isDominatingSet_iff _).mp hdomS₃
          bj (Finset.mem_coe.not.mpr hbj_not)
        rcases hmem_er (Finset.mem_coe.mp hwS₃) with rfl | rfl | ⟨j', rfl, hj'lo, _⟩ <;>
          try (simp only [aMax, atIdx, bj, graphA_adj] at hadjw; omega)
        have hj'_ne : j' ≠ j := fun h ↦ by
          subst h
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hwS₃) with heq | hm'
          · simp only [aMax, GraphAVertex.a.injEq] at heq
            have := congrArg Fin.val heq; dsimp only at this; omega
          · exact (Finset.mem_erase.mp hm').1 rfl
        simp only [bj, graphA_adj] at hadjw
        rcases hadjw with heq | ⟨hj'lt, _⟩
        · exact hj'_ne (Fin.ext heq)
        · omega

/-- At $n = 2$, $\mathcal{A}_2$ has autonomous domination number `4`. -/
theorem autonomousDominationNumber_graphA_two :
    autonomousDominationNumber (graphA 2) = 4 :=
  autonomousDominationNumber_graphA (n := 2) (by omega)

/-- Erratum witness for $\mathcal{A}_2$: `autonomousDominationNumber (graphA 2) ≠ 2 + 1`. -/
theorem autonomousDominationNumber_graphA_two_ne :
    autonomousDominationNumber (graphA 2) ≠ 2 + 1 := by
  rw [autonomousDominationNumber_graphA_two]; omega

end GraphA

/-! ### 2. Families $\mathcal{B}_{m,n}$, $\mathcal{B}^{\mathrm{ext}}_{m,n}$, and $\mathcal{B}^0_n$
-/

section GraphB

/-- Vertex type of the graph $\mathcal{B}_{m,n}$ (`graphB m n`) and its extended variant
`graphBExtended m n`, with $2n+3$ vertices `a i`, $2n+4$ vertices `b j`, and $m$ degree-$2$ paths
`c1 k -- c2 k` attached to `b n`. -/
inductive GraphBVertex (m n : ℕ) : Type
  /-- Lower clique vertex $a_i$ ($0$-indexed: $0 \le i \le 2n+2$). -/
  | a (i : Fin (2 * n + 3))
  /-- Upper clique vertex $b_j$ ($0$-indexed: $0 \le j \le 2n+3$). -/
  | b (j : Fin (2 * n + 4))
  /-- First spike vertex $c^1_k$ ($0$-indexed: $0 \le k < m$). -/
  | c1 (k : Fin m)
  /-- Second spike vertex $c^2_k$ ($0$-indexed: $0 \le k < m$). -/
  | c2 (k : Fin m)
  deriving DecidableEq

/-- Finite type instance for `GraphBVertex m n`. -/
instance instFintypeGraphBVertex (m n : ℕ) : Fintype (GraphBVertex m n) :=
  Fintype.ofEquiv ((Fin (2 * n + 3) ⊕ Fin (2 * n + 4)) ⊕ (Fin m ⊕ Fin m))
    { toFun := fun
        | .inl (.inl i) => .a i | .inl (.inr j) => .b j
        | .inr (.inl k) => .c1 k | .inr (.inr k) => .c2 k
      invFun := fun
        | .a i => .inl (.inl i) | .b j => .inl (.inr j)
        | .c1 k => .inr (.inl k) | .c2 k => .inr (.inr k)
      left_inv := fun
        | .inl (.inl _) => rfl | .inl (.inr _) => rfl
        | .inr (.inl _) => rfl | .inr (.inr _) => rfl
      right_inv := fun | .a _ => rfl | .b _ => rfl | .c1 _ => rfl | .c2 _ => rfl }

/-- Nonempty instance for `GraphBVertex m n`. -/
instance instNonemptyGraphBVertex (m n : ℕ) : Nonempty (GraphBVertex m n) := ⟨.a ⟨0, by omega⟩⟩

private def mkGraphB (full : Bool) (m n : ℕ) : SimpleGraph (GraphBVertex m n) where
  Adj u v := match u, v with
    | .a i, .a j => i ≠ j
    | .b i, .b j => i ≠ j
    | .a i, .b j => (i.val = j.val ∧ (full = true ∨ i.val < n)) ∨
        (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
    | .b j, .a i => (i.val = j.val ∧ (full = true ∨ i.val < n)) ∨
        (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
    | .b j, .c1 _ | .c1 _, .b j => j.val = n
    | .c1 k, .c2 k' | .c2 k', .c1 k => k = k'
    | _, _ => False
  symm := ⟨fun u v h ↦ match u, v with
    | .a _, .a _ | .b _, .b _ => h.symm
    | .a _, .b _ | .b _, .a _ | .b _, .c1 _ | .c1 _, .b _ | .c1 _, .c2 _ | .c2 _, .c1 _
    | .a _, .c1 _ | .c1 _, .a _ | .a _, .c2 _ | .c2 _, .a _ | .b _, .c2 _ | .c2 _, .b _
    | .c1 _, .c1 _ | .c2 _, .c2 _ => h⟩
  loopless := ⟨fun u h ↦ match u with | .a _ | .b _ => h rfl | .c1 _ | .c2 _ => h⟩

/-- Literal graph $\mathcal{B}_{m,n}$ (`autonomousDomination.tex:511-524`), in which matching
edges `(a i, b i)` are only included for `i < n`. -/
def graphB (m n : ℕ) : SimpleGraph (GraphBVertex m n) := mkGraphB false m n

/-- Adjacency characterization for `graphB m n`. -/
@[simp, grind =]
theorem graphB_adj (m n : ℕ) (u v : GraphBVertex m n) :
    (graphB m n).Adj u v ↔ match u, v with
      | .a i, .a j => i ≠ j
      | .b i, .b j => i ≠ j
      | .a i, .b j => (i.val = j.val ∧ i.val < n) ∨ (i.val = 0 ∧ j.val = 1) ∨
          (i.val = 1 ∧ j.val = 0) ∨
          (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
      | .b j, .a i => (i.val = j.val ∧ i.val < n) ∨ (i.val = 0 ∧ j.val = 1) ∨
          (i.val = 1 ∧ j.val = 0) ∨
          (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
      | .b j, .c1 _ | .c1 _, .b j => j.val = n
      | .c1 k, .c2 k' | .c2 k', .c1 k => k = k'
      | _, _ => False := by
  cases u <;> cases v <;> simp [graphB, mkGraphB]

private lemma isDominatingSet_graphB_zero_zero_of_a_and_b {S : Set (GraphBVertex 0 0)}
    {i : Fin 3} {j : Fin 4} (ha : GraphBVertex.a i ∈ S) (hb : GraphBVertex.b j ∈ S) :
    (graphB 0 0).IsDominatingSet S :=
  ((graphB 0 0).isDominatingSet_iff S).mpr fun x hx ↦ match x with
    | .a i' => ⟨.a i, ha, by rw [graphB_adj]; exact fun h ↦ hx (h ▸ ha)⟩
    | .b j' => ⟨.b j, hb, by rw [graphB_adj]; exact fun h ↦ hx (h ▸ hb)⟩
    | .c1 k | .c2 k => k.elim0

/-- The literal graph $\mathcal{B}_{0,0}$ has domination number `2`. -/
theorem dominationNumber_graphB_zero_zero : (graphB 0 0).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · exact ((graphB 0 0).dominationNumber_le_of_isDominatingSet
      (S := ({GraphBVertex.a 0, GraphBVertex.b 0} : Finset (GraphBVertex 0 0)))
      (isDominatingSet_graphB_zero_zero_of_a_and_b (i := 0) (j := 0) (by simp)
        (by simp))).trans_eq (Finset.card_pair (by simp))
  · obtain ⟨S, hS, hcard⟩ := (graphB 0 0).exists_isDominatingSet_card_eq_dominationNumber
    by_contra hlt
    rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1) with ⟨v, hsub⟩
    have hv := ((graphB 0 0).isDominatingSet_iff _).mp (hS.mono (Finset.coe_subset.mpr hsub))
    cases v with
    | a i =>
      obtain ⟨u, hu, hadj⟩ := hv (.b 3) (by simp)
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
      fin_cases i <;> simp at hadj
    | b j =>
      obtain ⟨u, hu, hadj⟩ := hv (if j = 1 then .a 1 else .a 0) (by split_ifs <;> simp)
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
      fin_cases j <;> simp at hadj
    | c1 k | c2 k => exact k.elim0

/-- Erratum witness for literal $\mathcal{B}_{0,0}$:
`autonomousDominationNumber (graphB 0 0) = 2`. -/
theorem autonomousDominationNumber_graphB_zero_zero :
    autonomousDominationNumber (graphB 0 0) = 2 := by
  refine le_antisymm ?_ (dominationNumber_graphB_zero_zero.symm.trans_le
    (dominationNumber_le_autonomousDominationNumber (graphB 0 0)))
  refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    dominationNumber_graphB_zero_zero.le fun S hSc hdom ↦ ?_
  have hex_b : ∃ j, GraphBVertex.b j ∈ S := by
    by_contra hno; push Not at hno
    obtain ⟨u, huS, hadj⟩ := ((graphB 0 0).isDominatingSet_iff _).mp hdom (.b 3)
      (Finset.mem_coe.not.mpr (hno 3))
    cases u with
    | a i => fin_cases i <;> simp at hadj
    | b j => exact hno j (Finset.mem_coe.mp huS)
    | c1 k | c2 k => exact k.elim0
  have hex_a : ∃ i, GraphBVertex.a i ∈ S := by
    by_contra hno; push Not at hno
    have hmem : ∀ (i : Fin 3) (j : Fin 4),
        (∀ l : Fin 4, (graphB 0 0).Adj (.a i) (.b l) → l = j) → GraphBVertex.b j ∈ S :=
      fun i j huniq ↦ by
        obtain ⟨u, huS, hadj⟩ := ((graphB 0 0).isDominatingSet_iff _).mp hdom (.a i)
          (Finset.mem_coe.not.mpr (hno i))
        cases u with
        | a i' => exact absurd (Finset.mem_coe.mp huS) (hno i')
        | b l => exact huniq l hadj ▸ Finset.mem_coe.mp huS
        | c1 k | c2 k => exact k.elim0
    have hb1 := hmem 0 1 (fun l ↦ by fin_cases l <;> simp)
    have hb0 := hmem 1 0 (fun l ↦ by fin_cases l <;> simp)
    have hb2 := hmem 2 2 (fun l ↦ by fin_cases l <;> simp)
    have hcard3 : ({GraphBVertex.b 0, GraphBVertex.b 1, GraphBVertex.b 2} :
        Finset (GraphBVertex 0 0)).card ≤ S.card := Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({GraphBVertex.b 0, .b 1, .b 2} : Finset (GraphBVertex 0 0)).card = 3 := by decide
    omega
  obtain ⟨i, hi⟩ := hex_a; obtain ⟨j, hj⟩ := hex_b
  refine ((graphB 0 0).isGuardSecureDominatingSet_coe_iff S).mpr fun v hvS ↦ ?_
  cases v with
  | a i' => exact ⟨.a i, hi, by rw [graphB_adj]; exact fun h ↦ hvS (h ▸ hi),
      isDominatingSet_graphB_zero_zero_of_a_and_b (mem_coe_insert_self _ _ _)
        (mem_coe_insert_erase hj (by simp))⟩
  | b j' => exact ⟨.b j, hj, by rw [graphB_adj]; exact fun h ↦ hvS (h ▸ hj),
      isDominatingSet_graphB_zero_zero_of_a_and_b (mem_coe_insert_erase hi (by simp))
        (mem_coe_insert_self _ _ _)⟩
  | c1 k | c2 k => exact k.elim0

/-- Literal $\mathcal{B}_{0,0}$ contradicts the source claim
$\gamma_{\mathrm{aut}}(\mathcal{B}_{m,n}) = m + n + 3$. -/
theorem autonomousDominationNumber_graphB_zero_zero_ne :
    autonomousDominationNumber (graphB 0 0) ≠ 0 + 0 + 3 := by
  rw [autonomousDominationNumber_graphB_zero_zero]; omega

/-- Extended graph $\mathcal{B}^{\mathrm{ext}}_{m,n}$, adding `(a i, b i)` for all
`0 ≤ i < 2n + 3` (`autonomousDomination.tex:549`). -/
def graphBExtended (m n : ℕ) : SimpleGraph (GraphBVertex m n) := mkGraphB true m n

/-- Adjacency characterization for `graphBExtended m n`. -/
@[simp, grind =]
theorem graphBExtended_adj (m n : ℕ) (u v : GraphBVertex m n) :
    (graphBExtended m n).Adj u v ↔ match u, v with
      | .a i, .a j => i ≠ j
      | .b i, .b j => i ≠ j
      | .a i, .b j => i.val = j.val ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
      | .b j, .a i => i.val = j.val ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
      | .b j, .c1 _ | .c1 _, .b j => j.val = n
      | .c1 k, .c2 k' | .c2 k', .c1 k => k = k'
      | _, _ => False := by
  cases u <;> cases v <;> simp [graphBExtended, mkGraphB]

private lemma isDominatingSet_graphBExtended_one_zero_of_a_b_c {S : Set (GraphBVertex 1 0)}
    {i : Fin 3} {j : Fin 4} (ha : GraphBVertex.a i ∈ S) (hb : GraphBVertex.b j ∈ S)
    (hc : GraphBVertex.c1 0 ∈ S ∨ GraphBVertex.c2 0 ∈ S) :
    (graphBExtended 1 0).IsDominatingSet S :=
  ((graphBExtended 1 0).isDominatingSet_iff S).mpr fun x hx ↦ match x with
    | .a i' => ⟨.a i, ha, by rw [graphBExtended_adj]; exact fun h ↦ hx (h ▸ ha)⟩
    | .b j' => ⟨.b j, hb, by rw [graphBExtended_adj]; exact fun h ↦ hx (h ▸ hb)⟩
    | .c1 0 => hc.elim (fun h ↦ absurd h hx) fun h ↦ ⟨.c2 0, h, by simp⟩
    | .c2 0 => hc.elim (fun h ↦ ⟨.c1 0, h, by simp⟩) fun h ↦ absurd h hx

private lemma isDominatingSet_graphBExtended_b01_b2_c {S : Set (GraphBVertex 1 0)}
    (hb01 : GraphBVertex.b 0 ∈ S ∨ GraphBVertex.b 1 ∈ S) (hb2 : GraphBVertex.b 2 ∈ S)
    (hc : GraphBVertex.c1 0 ∈ S ∨ GraphBVertex.c2 0 ∈ S) :
    (graphBExtended 1 0).IsDominatingSet S :=
  ((graphBExtended 1 0).isDominatingSet_iff S).mpr fun x hx ↦ match x with
    | .a i => by
      fin_cases i
      · exact hb01.elim (fun h ↦ ⟨.b 0, h, by simp⟩) (fun h ↦ ⟨.b 1, h, by simp⟩)
      · exact hb01.elim (fun h ↦ ⟨.b 0, h, by simp⟩) (fun h ↦ ⟨.b 1, h, by simp⟩)
      · exact ⟨.b 2, hb2, by simp⟩
    | .b j => ⟨.b 2, hb2, by rw [graphBExtended_adj]; exact fun h ↦ hx (h ▸ hb2)⟩
    | .c1 0 => hc.elim (fun h ↦ absurd h hx) fun h ↦ ⟨.c2 0, h, by simp⟩
    | .c2 0 => hc.elim (fun h ↦ ⟨.c1 0, h, by simp⟩) fun h ↦ absurd h hx

private lemma graphBExtended_one_zero_not_sec_of_b01_b2 {b₀ : Fin 2}
    {T C : Finset (GraphBVertex 1 0)}
    (hT : T = insert (.b ⟨b₀.val, by omega⟩) (insert (.b 2) C))
    (hC_sub : ∀ w ∈ C, w = .c1 0 ∨ w = .c2 0)
    (haut : IsAutonomousDominatingSet (graphBExtended 1 0) (T : Set (GraphBVertex 1 0))) :
    False := by
  subst hT
  let b0V : GraphBVertex 1 0 := .b ⟨b₀.val, by omega⟩
  let S : Finset (GraphBVertex 1 0) := insert b0V (insert (.b 2) C)
  have hSmem : ∀ w ∈ S, w = b0V ∨ w = .b 2 ∨ w = .c1 0 ∨ w = .c2 0 := fun w hw ↦
    (Finset.mem_insert.mp hw).imp id fun hw' ↦
      (Finset.mem_insert.mp hw').imp id fun hw'' ↦ hC_sub _ hw''
  have hb3 : GraphBVertex.b 3 ∉ S := fun hm ↦ by
    rcases hSmem _ hm with h | h | h | h
    · dsimp only [b0V] at h; fin_cases b₀ <;> cases h
    all_goals cases h
  have ha_not : ∀ (k : Fin 3) (u : GraphBVertex 1 0),
      GraphBVertex.a k ∉ insert (.b 3) (S.erase u) := fun k u hm ↦ by
    rcases Finset.mem_insert.mp hm with h | hm'
    · cases h
    · rcases hSmem _ (Finset.mem_erase.mp hm').2 with h | h | h | h
      · dsimp only [b0V] at h; cases h
      all_goals cases h
  obtain ⟨u, huS, hadj, hdom⟩ := ((graphBExtended 1 0).isGuardSecureDominatingSet_coe_iff S).mp
    haut.isSecureDominatingSet (.b 3) hb3
  rcases Finset.mem_insert.mp huS with rfl | hu'
  · obtain ⟨w, hw, hadjw⟩ := ((graphBExtended 1 0).isDominatingSet_iff _).mp hdom (.a 0)
      (Finset.mem_coe.not.mpr (ha_not 0 b0V))
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw'
    · simp at hadjw
    · obtain ⟨hne, hwS⟩ := Finset.mem_erase.mp hw'
      rcases hSmem w hwS with rfl | rfl | rfl | rfl
      · exact hne rfl
      all_goals simp at hadjw
  · rcases Finset.mem_insert.mp hu' with rfl | huC
    · obtain ⟨w, hw, hadjw⟩ := ((graphBExtended 1 0).isDominatingSet_iff _).mp hdom (.a 2)
        (Finset.mem_coe.not.mpr (ha_not 2 (.b 2)))
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw'
      · simp at hadjw
      · obtain ⟨hne, hwS⟩ := Finset.mem_erase.mp hw'
        rcases hSmem w hwS with rfl | rfl | rfl | rfl
        · fin_cases b₀ <;> simp [b0V] at hadjw
        · exact hne rfl
        all_goals simp at hadjw
    · rcases hC_sub u huC with rfl | rfl <;> simp at hadj

private lemma graphBExtended_one_zero_step {S T : Finset (GraphBVertex 1 0)}
    (haut : IsAutonomousDominatingSet (graphBExtended 1 0) (S : Set _)) {u v : GraphBVertex 1 0}
    (hu : u ∈ S) (hv : v ∉ S) (hadj : (graphBExtended 1 0).Adj u v)
    (hdomT : (graphBExtended 1 0).IsDominatingSet (T : Set _)) (heq : T = insert v (S.erase u)) :
    IsAutonomousDominatingSet (graphBExtended 1 0) (T : Set _) :=
  haut.of_reflTransGen (reflTransGen_step Relation.ReflTransGen.refl haut.isDominatingSet hdomT
    hu hv hadj heq)

private lemma graphBExtended_one_zero_not_sec_b1 :
    IsAutonomousDominatingSet (graphBExtended 1 0)
      (({.a 2, .b 0, .b 1, .c2 0} : Finset (GraphBVertex 1 0)) : Set _) → False := fun h ↦ by
  have h1 := graphBExtended_one_zero_step (T := {.b 0, .b 1, .b 2, .c2 0}) h
    (u := .a 2) (v := .b 2) (by simp) (by simp) (by simp)
    (isDominatingSet_graphBExtended_b01_b2_c (Or.inl (by simp)) (by simp) (Or.inr (by simp)))
    (by decide)
  have h2 := graphBExtended_one_zero_step (T := {.b 1, .b 2, .c1 0, .c2 0}) h1
    (u := .b 0) (v := .c1 0) (by simp) (by simp) (by simp)
    (isDominatingSet_graphBExtended_b01_b2_c (Or.inr (by simp)) (by simp) (Or.inl (by simp)))
    (by decide)
  exact graphBExtended_one_zero_not_sec_of_b01_b2 (b₀ := 1) (C := {.c1 0, .c2 0})
    (by decide) (fun w hw ↦ by simpa using hw) h2

/-- Even with `(a i, b i)` extended to all `i`, the $m \ge 1$ spike family fails the source
claim: at `(m, n) = (1, 0)`, `autonomousDominationNumber (graphBExtended 1 0) = 5 ≠ 4`. -/
theorem autonomousDominationNumber_graphBExtended_one_zero :
    autonomousDominationNumber (graphBExtended 1 0) = 5 := by
  refine le_antisymm ?_ ?_
  · refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet
      (((graphBExtended 1 0).dominationNumber_le_of_isDominatingSet
        (S := ({.a 2, .b 0, .c2 0} : Finset (GraphBVertex 1 0)))
        (isDominatingSet_graphBExtended_one_zero_of_a_b_c (i := 2) (j := 0) (by simp) (by simp)
          (Or.inr (by simp)))).trans (by decide)) fun S hSc hdom ↦ ?_
    have h_c_mem : GraphBVertex.c1 0 ∈ S ∨ GraphBVertex.c2 0 ∈ S := by
      by_cases hc2 : GraphBVertex.c2 0 ∈ S
      · exact Or.inr hc2
      · obtain ⟨u, huS, hadj⟩ := ((graphBExtended 1 0).isDominatingSet_iff _).mp hdom (.c2 0)
          (Finset.mem_coe.not.mpr hc2)
        cases u with
        | a _ | b _ => simp at hadj
        | c1 k => fin_cases k; exact Or.inl (Finset.mem_coe.mp huS)
        | c2 k => exact absurd (Finset.mem_coe.mp huS) (by fin_cases k; exact hc2)
    have hc_keep : ∀ (v : GraphBVertex 1 0) {u : GraphBVertex 1 0}, u ≠ .c1 0 → u ≠ .c2 0 →
        GraphBVertex.c1 0 ∈
            ((insert v (S.erase u) : Finset (GraphBVertex 1 0)) : Set (GraphBVertex 1 0)) ∨
          GraphBVertex.c2 0 ∈
            ((insert v (S.erase u) : Finset (GraphBVertex 1 0)) : Set (GraphBVertex 1 0)) :=
      fun v {u} h1 h2 ↦ by
        rcases h_c_mem with h | h
        · exact Or.inl (mem_coe_insert_erase h h1.symm)
        · exact Or.inr (mem_coe_insert_erase h h2.symm)
    by_cases ha : ∃ i, GraphBVertex.a i ∈ S
    · obtain ⟨i, hi⟩ := ha
      by_cases hb : ∃ j, GraphBVertex.b j ∈ S
      · obtain ⟨j, hj⟩ := hb
        refine ((graphBExtended 1 0).isGuardSecureDominatingSet_coe_iff S).mpr fun v hvS ↦ ?_
        rcases v with i' | j' | k | k
        · exact ⟨.a i, hi, by rw [graphBExtended_adj]; exact fun h ↦ hvS (h ▸ hi),
            isDominatingSet_graphBExtended_one_zero_of_a_b_c (mem_coe_insert_self _ _ _)
              (mem_coe_insert_erase hj (by simp)) (hc_keep (.a i') (by simp) (by simp))⟩
        · exact ⟨.b j, hj, by rw [graphBExtended_adj]; exact fun h ↦ hvS (h ▸ hj),
            isDominatingSet_graphBExtended_one_zero_of_a_b_c (mem_coe_insert_erase hi (by simp))
              (mem_coe_insert_self _ _ _) (hc_keep (.b j') (by simp) (by simp))⟩
        · fin_cases k; exact ⟨.c2 0, h_c_mem.resolve_left hvS, by simp,
            isDominatingSet_graphBExtended_one_zero_of_a_b_c (mem_coe_insert_erase hi (by simp))
              (mem_coe_insert_erase hj (by simp)) (Or.inl (mem_coe_insert_self _ _ _))⟩
        · fin_cases k; exact ⟨.c1 0, h_c_mem.resolve_right hvS, by simp,
            isDominatingSet_graphBExtended_one_zero_of_a_b_c (mem_coe_insert_erase hi (by simp))
              (mem_coe_insert_erase hj (by simp)) (Or.inr (mem_coe_insert_self _ _ _))⟩
      · push Not at hb
        obtain ⟨u, huS, hadj⟩ := ((graphBExtended 1 0).isDominatingSet_iff _).mp hdom (.b 3)
          (Finset.mem_coe.not.mpr (hb 3))
        cases u with
        | a i' => fin_cases i' <;> simp at hadj
        | b j => exact absurd (Finset.mem_coe.mp huS) (hb j)
        | c1 k | c2 k => simp at hadj
    · push Not at ha
      let U : Finset (GraphBVertex 1 0) := {.b 0, .b 1, .b 2, .b 3, .c1 0, .c2 0}
      have hSU : S ⊆ U := fun x hx ↦ by
        cases x with
        | a i => exact absurd hx (ha i)
        | b j => fin_cases j <;> simp [U]
        | c1 k | c2 k => fin_cases k; simp [U]
      have hU_card : U.card = 6 := by decide
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by rw [Finset.card_sdiff_of_subset hSU, hSc, hU_card]; omega : 0 < (U \ S).card)
      obtain ⟨hyU, hyS⟩ := Finset.mem_sdiff.mp hy
      have hS_eq : S = U.erase y := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hyS (h ▸ hx), hSU hx⟩)
        (by rw [Finset.card_erase_of_mem hyU, hU_card, hSc])
      have hU_mem : ∀ z ∈ U, z ≠ y → z ∈ S := fun z hz hzy ↦
        hS_eq ▸ Finset.mem_erase.mpr ⟨hzy, hz⟩
      have hb2S : GraphBVertex.b 2 ∈ S := by
        obtain ⟨u, huS, hadj⟩ := ((graphBExtended 1 0).isDominatingSet_iff _).mp hdom (.a 2)
          (Finset.mem_coe.not.mpr (ha 2))
        cases u with
        | a i => exact absurd (Finset.mem_coe.mp huS) (ha i)
        | b j =>
          have : j = 2 := by fin_cases j <;> simp at hadj ⊢
          exact this ▸ Finset.mem_coe.mp huS
        | c1 k | c2 k => simp at hadj
      have hy_ne_b2 : y ≠ .b 2 := fun h ↦ hyS (h ▸ hb2S)
      have hb01S : GraphBVertex.b 0 ∈ S ∨ GraphBVertex.b 1 ∈ S := by
        by_cases h0 : y = .b 0
        · exact Or.inr (hU_mem (.b 1) (by simp [U]) (by simp [h0]))
        · exact Or.inl (hU_mem (.b 0) (by simp [U]) (Ne.symm h0))
      refine ((graphBExtended 1 0).isGuardSecureDominatingSet_coe_iff S).mpr fun v hvS ↦ ?_
      rcases v with k | l | c | c
      · have h01_cover : ∀ {k₀ : Fin 3}, k₀ = 0 ∨ k₀ = 1 → ∃ u ∈ S,
            (graphBExtended 1 0).Adj u (.a k₀) ∧ (graphBExtended 1 0).IsDominatingSet
              ((insert (GraphBVertex.a k₀) (S.erase u) : Finset (GraphBVertex 1 0)) :
                Set (GraphBVertex 1 0)) := fun {k₀} hk₀ ↦ by
          obtain ⟨j, hjS⟩ : ∃ j : Fin 2, GraphBVertex.b ⟨j.val, by omega⟩ ∈ S :=
            hb01S.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
          have hjne : (GraphBVertex.b 2 : GraphBVertex 1 0) ≠ .b ⟨j.val, by omega⟩ := by
            fin_cases j <;> simp
          refine ⟨.b ⟨j.val, by omega⟩, hjS, ?_, ?_⟩
          · rcases hk₀ with rfl | rfl <;> fin_cases j <;> simp
          · exact isDominatingSet_graphBExtended_one_zero_of_a_b_c (mem_coe_insert_self _ _ _)
              (mem_coe_insert_erase hb2S hjne) (hc_keep (.a k₀) (by simp) (by simp))
        fin_cases k
        · exact h01_cover (Or.inl rfl)
        · exact h01_cover (Or.inr rfl)
        · obtain ⟨j, hj_new⟩ : ∃ j : Fin 2, GraphBVertex.b ⟨j.val, by omega⟩ ∈
              ((insert (GraphBVertex.a 2) (S.erase (GraphBVertex.b 2)) :
                Finset (GraphBVertex 1 0)) : Set (GraphBVertex 1 0)) :=
            (hb01S.imp (fun h ↦ mem_coe_insert_erase h (by simp))
              (fun h ↦ mem_coe_insert_erase h (by simp))).elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
          exact ⟨.b 2, hb2S, by simp, isDominatingSet_graphBExtended_one_zero_of_a_b_c
            (mem_coe_insert_self _ _ _) hj_new (hc_keep (.a 2) (by simp) (by simp))⟩
      · have hly : GraphBVertex.b l = y := by
          by_contra hne; exact hvS (hU_mem (.b l) (by fin_cases l <;> simp [U]) hne)
        subst hly
        have hc1S : GraphBVertex.c1 0 ∈ S := hU_mem (.c1 0) (by simp [U]) (by simp)
        have hc1' : ∀ u, u ≠ .c1 0 → GraphBVertex.c1 0 ∈
            ((insert (GraphBVertex.b l) (S.erase u) : Finset (GraphBVertex 1 0)) :
              Set (GraphBVertex 1 0)) :=
          fun _ hu ↦ mem_coe_insert_erase hc1S hu.symm
        fin_cases l
        · exact ⟨.b 3, hU_mem (.b 3) (by simp [U]) (by simp), by simp,
            isDominatingSet_graphBExtended_b01_b2_c (Or.inl (mem_coe_insert_self _ _ _))
              (mem_coe_insert_erase hb2S (by simp)) (Or.inl (hc1' (.b 3) (by simp)))⟩
        · exact ⟨.b 3, hU_mem (.b 3) (by simp [U]) (by simp), by simp,
            isDominatingSet_graphBExtended_b01_b2_c (Or.inr (mem_coe_insert_self _ _ _))
              (mem_coe_insert_erase hb2S (by simp)) (Or.inl (hc1' (.b 3) (by simp)))⟩
        · exact absurd rfl hy_ne_b2
        · exact ⟨.b 0, hU_mem (.b 0) (by simp [U]) (by simp), by simp,
            isDominatingSet_graphBExtended_b01_b2_c
              (Or.inr (mem_coe_insert_erase (hU_mem (.b 1) (by simp [U]) (by simp)) (by simp)))
              (mem_coe_insert_erase hb2S (by simp)) (Or.inl (hc1' (.b 0) (by simp)))⟩
      · fin_cases c
        exact ⟨.c2 0, h_c_mem.resolve_left hvS, by simp, isDominatingSet_graphBExtended_b01_b2_c
          (hb01S.imp (fun h ↦ mem_coe_insert_erase h (by simp))
            (fun h ↦ mem_coe_insert_erase h (by simp)))
          (mem_coe_insert_erase hb2S (by simp)) (Or.inl (mem_coe_insert_self _ _ _))⟩
      · fin_cases c
        exact ⟨.c1 0, h_c_mem.resolve_right hvS, by simp, isDominatingSet_graphBExtended_b01_b2_c
          (hb01S.imp (fun h ↦ mem_coe_insert_erase h (by simp))
            (fun h ↦ mem_coe_insert_erase h (by simp)))
          (mem_coe_insert_erase hb2S (by simp)) (Or.inr (mem_coe_insert_self _ _ _))⟩
  · rw [le_autonomousDominationNumber_iff]
    intro S hSc hS
    let I : Finset (GraphBVertex 1 0) := {.a 2, .b 0, .c2 0}
    have hI_indep : (graphBExtended 1 0).IsIndepSet (I : Set _) := fun u hu v hv hne hadj ↦ by
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp at hne hadj
    obtain ⟨S', hrel, hIS', hS'c⟩ := hS.exists_reflTransGen_superset_of_isIndepSet hI_indep
    have hS' := hS.of_reflTransGen hrel
    have hIcard : I.card = 3 := by decide
    have h3le : 3 ≤ S'.card := hIcard ▸ Finset.card_le_card hIS'
    rcases (by omega : S'.card = 3 ∨ S'.card = 4) with hc3 | hc4
    · have hS'eq : S' = I := (Finset.eq_of_subset_of_card_le hIS' (by omega)).symm
      subst hS'eq
      have h1 := graphBExtended_one_zero_step (T := {.b 0, .b 2, .c2 0}) hS'
        (u := .a 2) (v := .b 2) (by simp [I]) (by simp [I]) (by simp)
        (isDominatingSet_graphBExtended_b01_b2_c (Or.inl (by simp)) (by simp) (Or.inr (by simp)))
        (by dsimp only [I]; decide)
      exact graphBExtended_one_zero_not_sec_of_b01_b2 (b₀ := 0) (C := {.c2 0})
        (by decide) (fun w hw ↦ Or.inr (by simpa using hw)) h1
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (by rw [Finset.card_sdiff_of_subset hIS', hc4, hIcard]; omega : 0 < (S' \ I).card)
      obtain ⟨hxS', hxI⟩ := Finset.mem_sdiff.mp hx
      have hS'eq : S' = insert x I := (Finset.eq_of_subset_of_card_le
        (fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hxS') (hIS' ·))
        (by rw [Finset.card_insert_of_notMem hxI, hIcard, hc4])).symm
      subst hS'eq
      have hstep_b1 : ∀ {x₀ : GraphBVertex 1 0},
          (x₀ = .a 0 ∨ x₀ = .a 1 ∨ x₀ = .b 2 ∨ x₀ = .b 3) →
          IsAutonomousDominatingSet (graphBExtended 1 0) ((insert x₀ I : Finset _) : Set _) →
          False := by
        intro x₀ hx₀ hX₀
        have hadj₀ : (graphBExtended 1 0).Adj x₀ (.b 1) := by
          rcases hx₀ with rfl | rfl | rfl | rfl <;> simp
        have hx₀I : x₀ ∉ I := by rcases hx₀ with rfl | rfl | rfl | rfl <;> simp [I]
        have hb1_not : GraphBVertex.b 1 ∉ insert x₀ I := by
          rcases hx₀ with rfl | rfl | rfl | rfl <;> simp [I]
        exact graphBExtended_one_zero_not_sec_b1 (graphBExtended_one_zero_step
          (T := {.a 2, .b 0, .b 1, .c2 0}) hX₀ (u := x₀) (v := .b 1)
          (Finset.mem_insert_self _ _) hb1_not hadj₀
          (isDominatingSet_graphBExtended_one_zero_of_a_b_c (i := 2) (j := 0)
            (by simp) (by simp) (Or.inr (by simp)))
          (by rw [Finset.erase_insert hx₀I]; dsimp only [I]; decide))
      rcases x with i | j | k | k
      · fin_cases i
        · exact hstep_b1 (Or.inl rfl) hS'
        · exact hstep_b1 (Or.inr (Or.inl rfl)) hS'
        · exact absurd (by simp [I] : GraphBVertex.a 2 ∈ I) hxI
      · fin_cases j
        · exact absurd (by simp [I] : GraphBVertex.b 0 ∈ I) hxI
        · change IsAutonomousDominatingSet (graphBExtended 1 0)
            ((insert (GraphBVertex.b 1) I : Finset _) : Set _) at hS'
          refine graphBExtended_one_zero_not_sec_b1 ?_
          rwa [show ({.a 2, .b 0, .b 1, .c2 0} : Finset (GraphBVertex 1 0)) = insert (.b 1) I by
            dsimp only [I]; decide]
        · exact hstep_b1 (Or.inr (Or.inr (Or.inl rfl))) hS'
        · exact hstep_b1 (Or.inr (Or.inr (Or.inr rfl))) hS'
      · fin_cases k
        change IsAutonomousDominatingSet (graphBExtended 1 0)
          ((insert (GraphBVertex.c1 0) I : Finset _) : Set _) at hS'
        have h1 := graphBExtended_one_zero_step (T := {.b 0, .b 2, .c1 0, .c2 0}) hS'
          (u := .a 2) (v := .b 2) (by simp [I]) (by simp [I]) (by simp)
          (isDominatingSet_graphBExtended_b01_b2_c (Or.inl (by simp)) (by simp)
            (Or.inl (by simp)))
          (by dsimp only [I]; decide)
        exact graphBExtended_one_zero_not_sec_of_b01_b2 (b₀ := 0) (C := {.c1 0, .c2 0})
          (by decide) (fun w hw ↦ by simpa using hw) h1
      · fin_cases k; exact absurd (by simp [I] : GraphBVertex.c2 0 ∈ I) hxI

/-- Erratum witness for $\mathcal{B}^{\mathrm{ext}}_{1,0}$:
`autonomousDominationNumber (graphBExtended 1 0) ≠ 1 + 0 + 3`. -/
theorem autonomousDominationNumber_graphBExtended_one_zero_ne :
    autonomousDominationNumber (graphBExtended 1 0) ≠ 1 + 0 + 3 := by
  rw [autonomousDominationNumber_graphBExtended_one_zero]; omega

/-- Vertex type of the repaired $m = 0$ family $\mathcal{B}^0_n$ (`graphBZero n`), consisting of
$2n + 3$ lower vertices `a i` and $2n + 4$ upper vertices `b j`. -/
inductive GraphBZeroVertex (n : ℕ) : Type
  /-- Lower clique vertex $a_i$ ($0$-indexed: $0 \le i \le 2n+2$). -/
  | a (i : Fin (2 * n + 3))
  /-- Upper clique vertex $b_j$ ($0$-indexed: $0 \le j \le 2n+3$). -/
  | b (j : Fin (2 * n + 4))
  deriving DecidableEq

/-- Finite type instance for `GraphBZeroVertex n`. -/
instance instFintypeGraphBZeroVertex (n : ℕ) : Fintype (GraphBZeroVertex n) :=
  let e : GraphBZeroVertex n ≃ Fin (2 * n + 3) ⊕ Fin (2 * n + 4) :=
    { toFun := fun | .a i => .inl i | .b j => .inr j
      invFun := fun | .inl i => .a i | .inr j => .b j
      left_inv := fun | .a _ => rfl | .b _ => rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  Fintype.ofEquiv _ e.symm

/-- Nonempty instance for `GraphBZeroVertex n`. -/
instance instNonemptyGraphBZeroVertex (n : ℕ) : Nonempty (GraphBZeroVertex n) :=
  ⟨.a ⟨0, by omega⟩⟩

/-- Repaired $m = 0$ family $\mathcal{B}^0_n$ with `(a i, b i)` for all `0 ≤ i < 2n + 3`. -/
def graphBZero (n : ℕ) : SimpleGraph (GraphBZeroVertex n) where
  Adj u v := match u, v with
    | .a i, .a j => i ≠ j
    | .b i, .b j => i ≠ j
    | .a i, .b j => i.val = j.val ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
    | .b j, .a i => i.val = j.val ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
  symm := ⟨fun u v h ↦ match u, v with
    | .a _, .a _ | .b _, .b _ => h.symm
    | .a _, .b _ | .b _, .a _ => h⟩
  loopless := ⟨fun u h ↦ match u with | .a _ | .b _ => h rfl⟩

/-- Adjacency characterization for `graphBZero n`. -/
@[simp, grind =]
theorem graphBZero_adj (n : ℕ) (u v : GraphBZeroVertex n) :
    (graphBZero n).Adj u v ↔ match u, v with
      | .a i, .a j => i ≠ j
      | .b i, .b j => i ≠ j
      | .a i, .b j => i.val = j.val ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n)
      | .b j, .a i => i.val = j.val ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (2 ≤ j.val ∧ j.val ≤ n + 2 ∧ 2 ≤ i.val ∧ (j.val - 2) + (i.val - 2) ≤ 2 * n) :=
  Iff.rfl

/-- `graphBZero n` is isomorphic to `graphBExtended 0 n`. -/
def graphBZeroIso (n : ℕ) : graphBZero n ≃g graphBExtended 0 n where
  toFun | .a i => .a i | .b j => .b j
  invFun | .a i => .a i | .b j => .b j | .c1 k | .c2 k => k.elim0
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x with | c1 k | c2 k => exact k.elim0 | _ => rfl
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

private lemma isDominatingSet_graphBZero_of_a_and_b {n : ℕ} {S : Set (GraphBZeroVertex n)}
    {i : Fin (2 * n + 3)} {j : Fin (2 * n + 4)}
    (ha : GraphBZeroVertex.a i ∈ S) (hb : GraphBZeroVertex.b j ∈ S) :
    (graphBZero n).IsDominatingSet S :=
  ((graphBZero n).isDominatingSet_iff S).mpr fun x hx ↦ by
    cases x with
    | a i' => exact ⟨.a i, ha, by rw [graphBZero_adj]; exact fun h ↦ hx (h ▸ ha)⟩
    | b j' => exact ⟨.b j, hb, by rw [graphBZero_adj]; exact fun h ↦ hx (h ▸ hb)⟩

/-- For all `n`, $\mathcal{B}^0_n$ has domination number `2`. -/
theorem dominationNumber_graphBZero (n : ℕ) : (graphBZero n).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · let i0 : Fin (2 * n + 3) := ⟨0, by omega⟩
    let j0 : Fin (2 * n + 4) := ⟨0, by omega⟩
    exact ((graphBZero n).dominationNumber_le_of_isDominatingSet
      (S := ({GraphBZeroVertex.a i0, GraphBZeroVertex.b j0} : Finset (GraphBZeroVertex n)))
      (isDominatingSet_graphBZero_of_a_and_b (i := i0) (j := j0) (by simp) (by simp))).trans_eq
      (Finset.card_pair (by simp))
  · obtain ⟨S, hS, hcard⟩ := (graphBZero n).exists_isDominatingSet_card_eq_dominationNumber
    by_contra hlt
    rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1) with ⟨v, hsub⟩
    have hv := ((graphBZero n).isDominatingSet_iff _).mp (hS.mono (Finset.coe_subset.mpr hsub))
    cases v with
    | a i =>
      obtain ⟨u, hu, hadj⟩ := hv (.b ⟨2 * n + 3, by omega⟩) (by simp)
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
      simp only [graphBZero_adj] at hadj; omega
    | b j =>
      obtain ⟨u, hu, hadj⟩ := hv
        (.a (if j.val ≤ 1 then ⟨2 * n + 2, by omega⟩ else ⟨0, by omega⟩)) (by simp)
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
      split_ifs at hadj <;> (simp only [graphBZero_adj] at hadj; omega)

/-- For all `n`, $\mathcal{B}^0_n$ has eternal domination number `2`. -/
theorem eternalDominationNumber_graphBZero (n : ℕ) :
    (graphBZero n).eternalDominationNumber = 2 := by
  refine le_antisymm ?_ ((dominationNumber_graphBZero n).symm.trans_le
    (graphBZero n).dominationNumber_le_eternalDominationNumber)
  let C : Bool → Set (GraphBZeroVertex n) := fun b ↦
    if b then {x | ∃ i, x = .a i} else {x | ∃ j, x = .b j}
  have hcov : (⋃ b, C b) = Set.univ := Set.eq_univ_of_forall fun x ↦ match x with
    | .a i => Set.mem_iUnion.mpr ⟨true, ⟨i, rfl⟩⟩
    | .b j => Set.mem_iUnion.mpr ⟨false, ⟨j, rfl⟩⟩
  have hclique : ∀ b, (graphBZero n).IsClique (C b) := fun b u hu v hv hne ↦ by
    cases b
    · obtain ⟨j₁, rfl⟩ := hu; obtain ⟨j₂, rfl⟩ := hv
      simpa using fun h ↦ hne (congrArg GraphBZeroVertex.b h)
    · obtain ⟨i₁, rfl⟩ := hu; obtain ⟨i₂, rfl⟩ := hv
      simpa using fun h ↦ hne (congrArg GraphBZeroVertex.a h)
  exact ((graphBZero n).eternalDominationNumber_le_of_clique_cover hcov hclique).trans_eq
    Fintype.card_bool

private lemma card_essential_graphBZero_le {n : ℕ} (j₀ i₀ : Fin (2 * n + 4))
    (hi₀_le : i₀.val ≤ n + 2) (f : ℕ → GraphBZeroVertex n) :
    (insert (.b j₀) (insert (.b i₀)
      ((Finset.Ico (2 * n + 5 - i₀.val) (2 * n + 3)).image f))).card ≤ n + 2 :=
  (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <| (Finset.card_insert_le _ _).trans <|
    Nat.succ_le_succ <| Finset.card_image_le.trans (by simp only [Nat.card_Ico]; omega)

private lemma graphBZero_isSecureDominatingSet_of_card {n : ℕ}
    {S : Finset (GraphBZeroVertex n)} (hSc : S.card = n + 3)
    (hdom : (graphBZero n).IsDominatingSet (S : Set _)) :
    (graphBZero n).IsGuardSecureDominatingSet (S : Set _) := by
  classical
  refine ((graphBZero n).isGuardSecureDominatingSet_coe_iff S).mpr fun v hvS ↦ ?_
  by_cases ha : ∃ i, GraphBZeroVertex.a i ∈ S
  · obtain ⟨i, hi⟩ := ha
    have hb : ∃ j, GraphBZeroVertex.b j ∈ S := by
      by_contra hno; push Not at hno
      let bMax : Fin (2 * n + 4) := ⟨2 * n + 3, by omega⟩
      obtain ⟨u, huS, hadj⟩ := ((graphBZero n).isDominatingSet_iff _).mp hdom
        (.b bMax) (Finset.mem_coe.not.mpr (hno bMax))
      cases u with
      | a _ => simp only [bMax, graphBZero_adj] at hadj; omega
      | b j => exact hno j (Finset.mem_coe.mp huS)
    obtain ⟨j, hj⟩ := hb
    cases v with
    | a k => exact ⟨.a i, hi, by rw [graphBZero_adj]; exact fun h ↦ hvS (h ▸ hi),
        isDominatingSet_graphBZero_of_a_and_b (mem_coe_insert_self _ _ _)
          (mem_coe_insert_erase hj (by simp))⟩
    | b l => exact ⟨.b j, hj, by rw [graphBZero_adj]; exact fun h ↦ hvS (h ▸ hj),
        isDominatingSet_graphBZero_of_a_and_b (mem_coe_insert_erase hi (by simp))
          (mem_coe_insert_self _ _ _)⟩
  · push Not at ha
    cases v with
    | a k =>
      obtain ⟨u, huS, hadj⟩ := ((graphBZero n).isDominatingSet_iff _).mp hdom (.a k)
        (Finset.mem_coe.not.mpr hvS)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem (Finset.mem_coe.mp huS), hSc]
            omega : 0 < (S.erase u).card)
      have hwb : ∃ j, w = .b j := match w with
        | .a i' => absurd (Finset.mem_erase.mp hw).2 (ha i') | .b j => ⟨j, rfl⟩
      obtain ⟨j, rfl⟩ := hwb
      exact ⟨u, Finset.mem_coe.mp huS, hadj.symm, isDominatingSet_graphBZero_of_a_and_b
        (mem_coe_insert_self _ _ _) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw))⟩
    | b l =>
      have hex₀ : ∃ j₀ : Fin (2 * n + 4), j₀.val ≤ 1 ∧ GraphBZeroVertex.b j₀ ∈ S := by
        obtain ⟨u, huS, hadj⟩ := ((graphBZero n).isDominatingSet_iff _).mp hdom
          (.a ⟨0, by omega⟩) (Finset.mem_coe.not.mpr (ha ⟨0, by omega⟩))
        cases u with
        | a i' => exact absurd (Finset.mem_coe.mp huS) (ha i')
        | b j₀ =>
          simp only [graphBZero_adj] at hadj; exact ⟨j₀, by omega, Finset.mem_coe.mp huS⟩
      obtain ⟨j₀, hj₀_le, hj₀S⟩ := hex₀
      let Bmid : Finset (Fin (2 * n + 4)) := Finset.univ.filter fun j ↦
        2 ≤ j.val ∧ j.val ≤ n + 2 ∧ GraphBZeroVertex.b j ∈ S
      have hBmid_ne : Bmid.Nonempty := by
        obtain ⟨u, huS, hadj⟩ := ((graphBZero n).isDominatingSet_iff _).mp hdom
          (.a ⟨n + 2, by omega⟩) (Finset.mem_coe.not.mpr (ha ⟨n + 2, by omega⟩))
        cases u with
        | a i' => exact absurd (Finset.mem_coe.mp huS) (ha i')
        | b j₁ =>
          simp only [graphBZero_adj] at hadj
          exact ⟨j₁, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by omega, by omega, Finset.mem_coe.mp huS⟩⟩
      let i₀ := Bmid.min' hBmid_ne
      obtain ⟨hi₀_ge, hi₀_le, hi₀S⟩ := (Finset.mem_filter.mp (Finset.min'_mem Bmid hBmid_ne)).2
      have hdom_a : ∀ k : ℕ, (hk : k < 2 * n + 3) →
          ∃ u ∈ S, (graphBZero n).Adj u (.a ⟨k, hk⟩) := fun k hk ↦ by
        obtain ⟨u, huS, hadj⟩ := ((graphBZero n).isDominatingSet_iff _).mp hdom (.a ⟨k, hk⟩)
          (Finset.mem_coe.not.mpr (ha ⟨k, hk⟩))
        exact ⟨u, Finset.mem_coe.mp huS, hadj.symm⟩
      let f : ℕ → GraphBZeroVertex n := fun k ↦
        if hk : k < 2 * n + 3 then Classical.choose (hdom_a k hk) else .b j₀
      have hf_spec : ∀ k ∈ Finset.Ico (2 * n + 5 - i₀.val) (2 * n + 3),
          ∀ hk : k < 2 * n + 3, f k ∈ S ∧ (graphBZero n).Adj (f k) (.a ⟨k, hk⟩) := by
        intro k _ hk; dsimp only [f]; split_ifs; exact Classical.choose_spec (hdom_a k hk)
      let E : Finset (GraphBZeroVertex n) := insert (.b j₀) (insert (.b i₀)
        ((Finset.Ico (2 * n + 5 - i₀.val) (2 * n + 3)).image f))
      have hES : E ⊆ S := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hj₀S
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact hi₀S
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx''
            exact (hf_spec k hk (Finset.mem_Ico.mp hk).2).1
      have hEc : E.card ≤ n + 2 := card_essential_graphBZero_le j₀ i₀ hi₀_le f
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by rw [Finset.card_sdiff_of_subset hES]; omega : 0 < (S \ E).card)
      obtain ⟨hwS, hwE⟩ := Finset.mem_sdiff.mp hw
      have hwb : ∃ jw, w = .b jw := match w with
        | .a i' => absurd hwS (ha i') | .b jw => ⟨jw, rfl⟩
      obtain ⟨jw, rfl⟩ := hwb
      refine ⟨.b jw, hwS, by rw [graphBZero_adj]; exact fun h ↦ hvS (h ▸ hwS),
        ((graphBZero n).isDominatingSet_iff _).mpr fun x hx ↦ ?_⟩
      have hsub : E ⊆ insert (.b l) (S.erase (.b jw)) := fun y hy ↦
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hwE (h ▸ hy), hES hy⟩)
      have hj₀_new := hsub (Finset.mem_insert_self _ _)
      have hi₀_new := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases x with
      | b j' => exact ⟨.b j₀, Finset.mem_coe.mpr hj₀_new,
          by rw [graphBZero_adj]; exact fun h ↦ hx (h ▸ Finset.mem_coe.mpr hj₀_new)⟩
      | a k =>
        by_cases hk2 : k.val < 2
        · exact ⟨.b j₀, Finset.mem_coe.mpr hj₀_new, by simp only [graphBZero_adj]; omega⟩
        · by_cases hkmid : k.val < 2 * n + 5 - i₀.val
          · exact ⟨.b i₀, Finset.mem_coe.mpr hi₀_new, by simp only [graphBZero_adj]; omega⟩
          · have hkIco : k.val ∈ Finset.Ico (2 * n + 5 - i₀.val) (2 * n + 3) :=
              Finset.mem_Ico.mpr ⟨by omega, k.isLt⟩
            exact ⟨f k.val, Finset.mem_coe.mpr (hsub (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k.val, hkIco, rfl⟩)))),
              (hf_spec k.val hkIco k.isLt).2.symm⟩

/-- For all `n`, $\mathcal{B}^0_n$ has autonomous domination number `n + 3`. -/
theorem autonomousDominationNumber_graphBZero (n : ℕ) :
    autonomousDominationNumber (graphBZero n) = n + 3 := by
  refine le_antisymm ?_ ?_
  · exact autonomousDominationNumber_le_of_forall_isSecureDominatingSet
      ((dominationNumber_graphBZero n).le.trans (by omega))
      (fun S hSc hdom ↦ graphBZero_isSecureDominatingSet_of_card hSc hdom)
  · rw [le_autonomousDominationNumber_iff]
    intro S hSc hS
    have h2 : 2 ≤ S.card := (eternalDominationNumber_graphBZero n) ▸
      (graphBZero n).eternalDominationNumber_le_of_isSetEternalDominatingSet
        hS.isSetEternalDominatingSet
    let t := S.card - 2
    have htn : t ≤ n := by omega
    have hS_eq : S.card = t + 2 := by omega
    let aLast : GraphBZeroVertex n := .a ⟨2 * n + 2, by omega⟩
    let bZero : GraphBZeroVertex n := .b ⟨0, by omega⟩
    let I : Finset (GraphBZeroVertex n) := {aLast, bZero}
    have hI_indep : (graphBZero n).IsIndepSet (I : Set _) := fun u hu v hv hne hadj ↦ by
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact hne rfl | (simp only [aLast, bZero, graphBZero_adj] at hadj; omega)
    have hI_dom : (graphBZero n).IsDominatingSet (I : Set _) :=
      isDominatingSet_graphBZero_of_a_and_b (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hcompl : ((graphBZero n).induce (I : Set _)ᶜ).Preconnected := by
      let H := (graphBZero n).induce (I : Set (GraphBZeroVertex n))ᶜ
      have hb1_not : GraphBZeroVertex.b ⟨1, by omega⟩ ∉ I := by
        simp [I, aLast, bZero]
      let b1 : ↥((I : Set (GraphBZeroVertex n))ᶜ) :=
        ⟨.b ⟨1, by omega⟩, Finset.mem_coe.not.mpr hb1_not⟩
      have hreach : ∀ x, H.Reachable b1 x := by
        rintro ⟨x, hx⟩
        have ha0_not : GraphBZeroVertex.a ⟨0, by omega⟩ ∉ I := by
          simp [I, aLast, bZero, Fin.ext_iff]
        have ha0_adj : H.Adj b1 ⟨.a ⟨0, by omega⟩, Finset.mem_coe.not.mpr ha0_not⟩ := by
          simp [H, b1]
        cases x with
        | b j =>
          by_cases hj1 : j = ⟨1, by omega⟩
          · subst hj1; exact Reachable.refl _
          · exact Adj.reachable (by rw [induce_adj, graphBZero_adj]; exact fun h ↦ hj1 h.symm)
        | a i =>
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0; exact Adj.reachable ha0_adj
          · exact ha0_adj.reachable.trans
              (Adj.reachable (by rw [induce_adj, graphBZero_adj]; exact fun h ↦ hi0 h.symm))
      exact fun u v ↦ (hreach u).symm.trans (hreach v)
    let T : Finset (GraphBZeroVertex n) := (Finset.univ.filter fun j : Fin (2 * n + 4) ↦
      2 * n + 3 - t ≤ j.val ∧ j.val < 2 * n + 3).image GraphBZeroVertex.b
    let S₁ : Finset (GraphBZeroVertex n) := I ∪ T
    have hT_card : T.card = t := by
      let F := Finset.univ.filter fun j : Fin (2 * n + 4) ↦
        2 * n + 3 - t ≤ j.val ∧ j.val < 2 * n + 3
      have him : F.image Fin.val = Finset.Ico (2 * n + 3 - t) (2 * n + 3) := by
        ext x; simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ GraphBZeroVertex.b.inj h,
        ← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]; omega
    have hdisj : Disjoint I T := Finset.disjoint_left.mpr fun x hxI hxT ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxT
      have := (Finset.mem_filter.mp hj).2
      simp only [I, aLast, bZero, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        GraphBZeroVertex.b.injEq, Fin.ext_iff, false_or] at hxI
      omega
    have hIS₁ : I ⊆ S₁ := Finset.subset_union_left
    have hS₁c : S.card = S₁.card := by
      rw [Finset.card_union_of_disjoint hdisj, hT_card,
        Finset.card_pair (by simp [aLast, bZero] : aLast ≠ bZero), hS_eq]; omega
    have hrel₁ := hS.reflTransGen_of_superset_isIndepSet hI_indep hI_dom hcompl hIS₁ hS₁c
    let atIdx : Fin (2 * n + 3) := ⟨2 * n + 2 - t, by omega⟩
    let bMid : Fin (2 * n + 4) := ⟨2 + t, by omega⟩
    let S₂ : Finset (GraphBZeroVertex n) := insert (.b bMid) (insert bZero T)
    have hdomS₁ : (graphBZero n).IsDominatingSet (S₁ : Set _) :=
      hI_dom.mono (Finset.coe_subset.mpr hIS₁)
    have hdomS₂ : (graphBZero n).IsDominatingSet (S₂ : Set _) := by
      refine ((graphBZero n).isDominatingSet_iff _).mpr fun x _ ↦ ?_
      have hb0_mem : bZero ∈ S₂ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hbMid_mem : GraphBZeroVertex.b bMid ∈ S₂ := Finset.mem_insert_self _ _
      cases x with
      | b j =>
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0; exact ⟨.b bMid, Finset.mem_coe.mpr hbMid_mem, by
            dsimp only [bMid]; rw [graphBZero_adj]; intro h
            have := congrArg Fin.val h; dsimp only at this; omega⟩
        · exact ⟨bZero, Finset.mem_coe.mpr hb0_mem,
            by dsimp only [bZero]; rw [graphBZero_adj]; exact hj0⟩
      | a i =>
        by_cases hi1 : i.val ≤ 1
        · exact ⟨bZero, Finset.mem_coe.mpr hb0_mem,
            by dsimp only [bZero]; rw [graphBZero_adj]; dsimp only; omega⟩
        · by_cases hi_le : i.val ≤ 2 * n + 2 - t
          · exact ⟨.b bMid, Finset.mem_coe.mpr hbMid_mem,
              by dsimp only [bMid]; rw [graphBZero_adj]; dsimp only; omega⟩
          · have hi_mem : GraphBZeroVertex.b ⟨i.val, by omega⟩ ∈ T :=
              Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp only; omega, i.isLt⟩, rfl⟩
            exact ⟨.b ⟨i.val, by omega⟩,
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi_mem)),
              by simp⟩
    have hrel₂ : Relation.ReflTransGen (graphBZero n).AdjacentDominatingSets
        (S₁ : Set _) (S₂ : Set _) := by
      have hS₁_ins : S₁ = insert aLast (insert bZero T) := by
        simp only [S₁, I, Finset.insert_union, Finset.singleton_union]
      have haLast_not : aLast ∉ insert bZero T := by simp [aLast, bZero, T]
      have hS₁_er : S₁.erase aLast = insert bZero T := by
        rw [hS₁_ins, Finset.erase_insert haLast_not]
      have hbMid_not_T : GraphBZeroVertex.b bMid ∉ T := fun hm ↦ by
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
        have := (Finset.mem_filter.mp hj).2
        have := congrArg Fin.val (GraphBZeroVertex.b.inj heq); dsimp only [bMid] at this; omega
      by_cases ht0 : t = 0
      · have hTe : T = ∅ := Finset.card_eq_zero.mp (hT_card.trans ht0)
        have hbMid_not : GraphBZeroVertex.b bMid ∉ S₁ := by
          simp [S₁, I, hTe, aLast, bZero, bMid, Fin.ext_iff]
        exact reflTransGen_step Relation.ReflTransGen.refl hdomS₁ hdomS₂
          (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hbMid_not
          (by dsimp only [aLast, bMid]; rw [graphBZero_adj]; dsimp only; omega) (by rw [hS₁_er])
      · let S₁' : Finset (GraphBZeroVertex n) := insert (.a atIdx) (S₁.erase aLast)
        have hdomS₁' : (graphBZero n).IsDominatingSet (S₁' : Set _) :=
          isDominatingSet_graphBZero_of_a_and_b (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hS₁_er ▸ Finset.mem_insert_self _ _)))
        have hat_not_er : GraphBZeroVertex.a atIdx ∉ insert bZero T := by simp [bZero, T]
        have hat_not : GraphBZeroVertex.a atIdx ∉ S₁ := by
          rw [hS₁_ins, Finset.mem_insert]; dsimp only [aLast, atIdx]
          exact not_or.mpr ⟨by simp only [GraphBZeroVertex.a.injEq, Fin.ext_iff]; omega,
            fun hm ↦ hat_not_er hm⟩
        have h1 := reflTransGen_step Relation.ReflTransGen.refl hdomS₁ hdomS₁'
          (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hat_not
          (by dsimp only [aLast, atIdx]; rw [graphBZero_adj]
              exact Fin.ext_iff.not.mpr (by dsimp only; omega)) rfl
        have hbMid_not : GraphBZeroVertex.b bMid ∉ S₁' := by
          simp only [S₁', hS₁_er, Finset.mem_insert, reduceCtorEq, false_or, not_or]
          exact ⟨by simp only [bMid, bZero, GraphBZeroVertex.b.injEq, Fin.ext_iff]; omega,
            hbMid_not_T⟩
        have hS₁'_er : S₁'.erase (.a atIdx) = insert bZero T := by
          simp only [S₁', hS₁_er, Finset.erase_insert hat_not_er]
        exact reflTransGen_step h1 hdomS₁' hdomS₂ (Finset.mem_insert_self _ _) hbMid_not
          (by dsimp only [atIdx, bMid]; rw [graphBZero_adj]; dsimp only; omega) (by rw [hS₁'_er])
    have hsec := (hS.of_reflTransGen (hrel₁.trans hrel₂)).isSecureDominatingSet
    let bLast : GraphBZeroVertex n := .b ⟨2 * n + 3, by omega⟩
    have hbLast_not : bLast ∉ S₂ := fun h ↦ by
      simp only [S₂, T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at h
      rcases h with h | h | ⟨j, hj, h⟩
      · have := congrArg Fin.val (GraphBZeroVertex.b.inj h)
        dsimp only [bLast, bMid] at this; omega
      · have := congrArg Fin.val (GraphBZeroVertex.b.inj h)
        dsimp only [bLast, bZero] at this; omega
      · have := hj.2
        have := congrArg Fin.val (GraphBZeroVertex.b.inj h); dsimp only [bLast] at this; omega
    obtain ⟨u, huS₂, _, hdomS₃⟩ := ((graphBZero n).isGuardSecureDominatingSet_coe_iff S₂).mp hsec
      bLast hbLast_not
    let S₃ : Finset (GraphBZeroVertex n) := insert bLast (S₂.erase u)
    have hmem_S₃ : ∀ {x : GraphBZeroVertex n}, x ∈ S₃ → x = bLast ∨ x = .b bMid ∨ x = bZero ∨
        ∃ j : Fin (2 * n + 4), x = .b j ∧ 2 * n + 3 - t ≤ j.val ∧ j.val < 2 * n + 3 := fun hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp (Finset.mem_erase.mp hx').2 with rfl | hx''
        · exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_insert.mp hx'' with rfl | hxT
          · exact Or.inr (Or.inr (Or.inl rfl))
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxT
            exact Or.inr (Or.inr (Or.inr ⟨j, rfl, (Finset.mem_filter.mp hj).2⟩))
    have hkill_a : ∀ (k : Fin (2 * n + 3)),
        (∀ x ∈ S₃, ¬ (graphBZero n).Adj (.a k) x) → False := fun k hno ↦ by
      have hk_not : GraphBZeroVertex.a k ∉ S₃ := fun hm ↦ by
        rcases hmem_S₃ hm with h | h | h | ⟨_, h, _⟩ <;> simp [bLast, bZero] at h
      obtain ⟨w, hwS₃, hadjw⟩ := ((graphBZero n).isDominatingSet_iff _).mp hdomS₃
        (.a k) (Finset.mem_coe.not.mpr hk_not)
      exact hno w (Finset.mem_coe.mp hwS₃) hadjw
    rcases Finset.mem_insert.mp huS₂ with rfl | hu'
    · refine hkill_a atIdx fun w hw hadjw ↦ ?_
      rcases hmem_S₃ hw with rfl | rfl | rfl | ⟨j, rfl, hjlo, _⟩ <;>
        try (simp only [bLast, bZero, atIdx, graphBZero_adj] at hadjw; omega)
      exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hw).resolve_left
        (by simp [bLast, bMid]; omega))).1 rfl
    · rcases Finset.mem_insert.mp hu' with rfl | huT
      · refine hkill_a ⟨0, by omega⟩ fun w hw hadjw ↦ ?_
        rcases hmem_S₃ hw with rfl | rfl | rfl | ⟨j, rfl, hjlo, _⟩ <;>
          try (simp only [bLast, bMid, graphBZero_adj] at hadjw; omega)
        exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hw).resolve_left
          (by simp [bLast, bZero]))).1 rfl
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huT
        obtain ⟨hjlo, hjhi⟩ := (Finset.mem_filter.mp hj).2
        refine hkill_a ⟨j.val, hjhi⟩ fun w hw hadjw ↦ ?_
        rcases hmem_S₃ hw with rfl | rfl | rfl | ⟨j', rfl, hj'lo, _⟩ <;>
          try (simp only [bLast, bMid, bZero, graphBZero_adj] at hadjw; omega)
        have hj'_ne : j' ≠ j := fun h ↦ by
          subst h
          rcases Finset.mem_insert.mp hw with heq | hm'
          · simp only [bLast, GraphBZeroVertex.b.injEq] at heq
            have := congrArg Fin.val heq; dsimp only at this; omega
          · exact (Finset.mem_erase.mp hm').1 rfl
        simp only [graphBZero_adj] at hadjw
        rcases hadjw with heq | _ | _ | ⟨_, hj'le, _⟩
        · exact hj'_ne (Fin.ext heq.symm)
        all_goals omega

end GraphB

end Papers.arxiv_2109_06779
