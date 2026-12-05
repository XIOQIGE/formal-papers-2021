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
# Section 7 Realizability Families $\mathcal{E}_{m,n}$ and $\mathcal{F}_{\ell,m,n}$

Defines the Section 7 realizability families $\mathcal{E}_{m,n}$ (`graphE m n`) and
$\mathcal{F}_{\ell,m,n}$ (`graphF ℓ m n`) from Peter Ulrickson, "Autonomous Domination"
(`arXiv:2109.06779v1`), computes their domination, eternal domination, and autonomous domination
numbers under sharp parameter hypotheses, and establishes boundary counterexamples where omitted
positivity hypotheses fail.

## Main declarations

- **Family $\mathcal{E}_{m,n}$**: `Papers.arxiv_2109_06779.GraphEVertex`,
  `Papers.arxiv_2109_06779.graphE`, `Papers.arxiv_2109_06779.dominationNumber_graphE`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_graphE`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphE`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_graphE_zero_one`.
- **Family $\mathcal{F}_{\ell,m,n}$**: `Papers.arxiv_2109_06779.GraphFVertex`,
  `Papers.arxiv_2109_06779.graphF`, `Papers.arxiv_2109_06779.dominationNumber_graphF`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_graphF`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphF`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphF_one_one_two`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphF_two_zero_two`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_graphF_two_one_zero`.

## Source correspondence

Formalizes Section 7 (`autonomousDomination.tex:633-701`) of
`autonomousDomination.tex` (`arXiv:2109.06779v1`):
- $\mathcal{E}_{m,n}$ (`autonomousDomination.tex:633-665`): `GraphEVertex`, `graphE`,
  `dominationNumber_graphE`, `eternalDominationNumber_graphE`,
  `autonomousDominationNumber_graphE`.
- $\mathcal{F}_{\ell,m,n}$ (`autonomousDomination.tex:667-701`): `GraphFVertex`, `graphF`,
  `dominationNumber_graphF`, `eternalDominationNumber_graphF`,
  `autonomousDominationNumber_graphF`.

## Formalization Notes

- For $\mathcal{E}_{m,n}$ (`autonomousDomination.tex:654-656`), the parameter values
  $(2, n + 3, m + n + 3)$ require $1 \le m$ for $\gamma_\infty(\mathcal{E}_{m,n}) = n + 3$ and
  $1 \le m, 1 \le n$ for $(\gamma, \gamma_{\mathrm{aut}}) = (2, m + n + 3)$; at $m = 0, n = 1$,
  $\gamma_\infty(\mathcal{E}_{0,1}) = 3 \ne 4$ (`eternalDominationNumber_graphE_zero_one`).
- For $\mathcal{F}_{\ell,m,n}$ (`autonomousDomination.tex:680-683`),
  $\gamma_{\mathrm{aut}}(\mathcal{F}_{\ell,m,n}) = \ell + m + n$ requires $2 \le \ell$,
  $1 \le m$, and $1 \le n$: at $\ell = 1, m = 1, n = 2$,
  $\gamma_{\mathrm{aut}}(\mathcal{F}_{1,1,2}) = 3 \ne 4$
  (`autonomousDominationNumber_graphF_one_one_two`); at $\ell = 2, m = 0, n = 2$,
  $\gamma_{\mathrm{aut}}(\mathcal{F}_{2,0,2}) = 3 \ne 4$
  (`autonomousDominationNumber_graphF_two_zero_two`); and at $\ell = 2, m = 1, n = 0$,
  $\gamma_\infty(\mathcal{F}_{2,1,0}) = 3 \ne 4$
  (`eternalDominationNumber_graphF_two_one_zero`).
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph

private lemma of_adjDom_step {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (haut : IsAutonomousDominatingSet G (A : Set V)) {u v : V}
    (hdomA : G.IsDominatingSet (A : Set V)) (hdomB : G.IsDominatingSet (B : Set V))
    (hu : u ∈ A) (hv : v ∉ A) (hadj : G.Adj u v) (heq : B = insert v (A.erase u)) :
    IsAutonomousDominatingSet G (B : Set V) :=
  haut.of_reflTransGen (Relation.ReflTransGen.single
    ((G.adjacentDominatingSets_iff _ _).mpr
      ⟨hdomA, hdomB, (G.adjacentSets_coe_iff A B).mpr ⟨u, hu, v, hv, hadj, heq⟩⟩))

private lemma isDominatingSet_insert_erase {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) {u v : V} (hadjuv : G.Adj u v)
    (hcover : ∀ w : V, w ∉ insert v (S.erase u) → G.Adj w u →
      ∃ y ∈ insert v (S.erase u), G.Adj w y) :
    G.IsDominatingSet ((insert v (S.erase u) : Finset V) : Set V) := by
  refine (G.isDominatingSet_iff _).mpr fun w hw ↦ ?_
  have hw' : w ∉ insert v (S.erase u) := Finset.mem_coe.not.mp hw
  by_cases hwu : w = u
  · subst hwu; exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hadjuv⟩
  · have hwS : w ∉ S := fun h ↦ hw' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, h⟩))
    obtain ⟨z, hzS, hwz⟩ := (G.isDominatingSet_iff _).mp hS w (Finset.mem_coe.not.mpr hwS)
    by_cases hzu : z = u
    · subst hzu; obtain ⟨y, hy, hwy⟩ := hcover w hw' hwz
      exact ⟨y, Finset.mem_coe.mpr hy, hwy⟩
    · exact ⟨z, Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, Finset.mem_coe.mp hzS⟩)), hwz⟩

private lemma isClique_singleton_set {V : Type*} (G : SimpleGraph V) (x : V) :
    G.IsClique ({x} : Set V) :=
  fun _ hu _ hv hne ↦ absurd (hu.trans hv.symm) hne

private lemma isIndepSet_triple_of {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y z : V}
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z) :
    G.IsIndepSet (({x, y, z} : Finset V) : Set V) := by
  intro u hu v hv hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact hxy
  · exact hxz
  · exact fun h ↦ hxy h.symm
  · exact absurd rfl hne
  · exact hyz
  · exact fun h ↦ hxz h.symm
  · exact fun h ↦ hyz h.symm
  · exact absurd rfl hne

/-! ### 1. Section 7 Family $\mathcal{E}_{m,n}$ -/

section GraphE

/-- Vertex type of the Section 7 graph $\mathcal{E}_{m,n}$: a clique $\{a_0, \dots, a_{m+2}\}$,
two vertices $\{b_0, b_1\}$ joined to $\{a_0, a_1\}$, and $n$ leaves $\{c_0, \dots, c_{n-1}\}$
joined to $a_{m+2}$. -/
inductive GraphEVertex (m n : ℕ) : Type
  | a (i : Fin (m + 3))
  | b (j : Fin 2)
  | c (k : Fin n)
  deriving DecidableEq

/-- Canonical equivalence between `GraphEVertex m n` and `Fin (m + 3) ⊕ Fin 2 ⊕ Fin n`. -/
def graphEVertexEquiv (m n : ℕ) : GraphEVertex m n ≃ Fin (m + 3) ⊕ Fin 2 ⊕ Fin n where
  toFun
    | .a i => .inl i
    | .b j => .inr (.inl j)
    | .c k => .inr (.inr k)
  invFun
    | .inl i => .a i
    | .inr (.inl j) => .b j
    | .inr (.inr k) => .c k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

instance instFintypeGraphEVertex (m n : ℕ) : Fintype (GraphEVertex m n) :=
  Fintype.ofEquiv (Fin (m + 3) ⊕ Fin 2 ⊕ Fin n) (graphEVertexEquiv m n).symm

instance instNonemptyGraphEVertex (m n : ℕ) : Nonempty (GraphEVertex m n) :=
  ⟨.a ⟨0, by omega⟩⟩

@[simp]
theorem card_graphEVertex (m n : ℕ) : Fintype.card (GraphEVertex m n) = m + n + 5 := by
  rw [Fintype.card_congr (graphEVertexEquiv m n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The Section 7 graph $\mathcal{E}_{m,n}$ on `GraphEVertex m n`. -/
def graphE (m n : ℕ) : SimpleGraph (GraphEVertex m n) where
  Adj u v := match u, v with
    | .a i, .a i' => i ≠ i'
    | .a i, .b _ => i.val < 2
    | .b _, .a i => i.val < 2
    | .a i, .c _ => i.val = m + 2
    | .c _, .a i => i.val = m + 2
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

/-- Adjacency characterization for `graphE m n`. -/
theorem graphE_adj {m n : ℕ} (u v : GraphEVertex m n) :
    (graphE m n).Adj u v ↔ match u, v with
      | .a i, .a i' => i ≠ i'
      | .a i, .b _ => i.val < 2
      | .b _, .a i => i.val < 2
      | .a i, .c _ => i.val = m + 2
      | .c _, .a i => i.val = m + 2
      | _, _ => False :=
  Iff.rfl

@[simp] theorem graphE_adj_a_a {m n : ℕ} (i i' : Fin (m + 3)) :
    (graphE m n).Adj (.a i) (.a i') ↔ i ≠ i' := Iff.rfl
@[simp] theorem graphE_adj_a_b {m n : ℕ} (i : Fin (m + 3)) (j : Fin 2) :
    (graphE m n).Adj (.a i) (.b j) ↔ i.val < 2 := Iff.rfl
@[simp] theorem graphE_adj_b_a {m n : ℕ} (j : Fin 2) (i : Fin (m + 3)) :
    (graphE m n).Adj (.b j) (.a i) ↔ i.val < 2 := Iff.rfl
@[simp] theorem graphE_adj_a_c {m n : ℕ} (i : Fin (m + 3)) (k : Fin n) :
    (graphE m n).Adj (.a i) (.c k) ↔ i.val = m + 2 := Iff.rfl
@[simp] theorem graphE_adj_c_a {m n : ℕ} (k : Fin n) (i : Fin (m + 3)) :
    (graphE m n).Adj (.c k) (.a i) ↔ i.val = m + 2 := Iff.rfl
@[simp] theorem graphE_adj_b_b {m n : ℕ} (j j' : Fin 2) :
    ¬ (graphE m n).Adj (.b j) (.b j') := id
@[simp] theorem graphE_adj_b_c {m n : ℕ} (j : Fin 2) (k : Fin n) :
    ¬ (graphE m n).Adj (.b j) (.c k) := id
@[simp] theorem graphE_adj_c_b {m n : ℕ} (k : Fin n) (j : Fin 2) :
    ¬ (graphE m n).Adj (.c k) (.b j) := id
@[simp] theorem graphE_adj_c_c {m n : ℕ} (k k' : Fin n) :
    ¬ (graphE m n).Adj (.c k) (.c k') := id

private lemma isDominatingSet_graphE_of {m n : ℕ} {S : Finset (GraphEVertex m n)}
    (ha : ∃ i₀ : Fin (m + 3), .a i₀ ∈ S)
    (hb : ∀ j : Fin 2, .b j ∈ S ∨ ∃ i : Fin (m + 3), i.val < 2 ∧ .a i ∈ S)
    (hc : ∀ k : Fin n, .c k ∈ S ∨ .a ⟨m + 2, by omega⟩ ∈ S) :
    (graphE m n).IsDominatingSet (S : Set (GraphEVertex m n)) := by
  refine ((graphE m n).isDominatingSet_iff (S : Set (GraphEVertex m n))).mpr fun x hx ↦ ?_
  have hx' : x ∉ S := fun h ↦ hx (Finset.mem_coe.mpr h)
  rcases x with i | j | k
  · obtain ⟨i₀, hi₀⟩ := ha
    exact ⟨.a i₀, Finset.mem_coe.mpr hi₀,
      (graphE_adj_a_a i i₀).mpr fun heq ↦ hx' (heq ▸ hi₀)⟩
  · rcases hb j with h | ⟨i, hi, hiS⟩
    · exact absurd h hx'
    · exact ⟨.a i, Finset.mem_coe.mpr hiS, (graphE_adj_b_a j i).mpr hi⟩
  · rcases hc k with h | h
    · exact absurd h hx'
    · exact ⟨.a ⟨m + 2, by omega⟩, Finset.mem_coe.mpr h, (graphE_adj_c_a k _).mpr rfl⟩

private lemma graphE_dom_c {m n : ℕ} {S : Finset (GraphEVertex m n)}
    (hdom : (graphE m n).IsDominatingSet (S : Set (GraphEVertex m n))) {k : Fin n}
    (hk : .c k ∉ S) : .a ⟨m + 2, by omega⟩ ∈ S := by
  obtain ⟨w, hwS, hadj⟩ := ((graphE m n).isDominatingSet_iff _).mp hdom (.c k)
    (fun h ↦ hk (Finset.mem_coe.mp h))
  rcases w with r | j | k'
  · obtain rfl : r = ⟨m + 2, by omega⟩ := Fin.ext ((graphE_adj_c_a k r).mp hadj)
    exact Finset.mem_coe.mp hwS
  · exact absurd hadj (graphE_adj_c_b k j)
  · exact absurd hadj (graphE_adj_c_c k k')

/-- For all `m : ℕ` and `1 ≤ n`, `(graphE m n).dominationNumber = 2`. -/
theorem dominationNumber_graphE (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (graphE m n).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · let D : Finset (GraphEVertex m n) := {.a ⟨0, by omega⟩, .a ⟨m + 2, by omega⟩}
    have hD : (graphE m n).IsDominatingSet (D : Set (GraphEVertex m n)) :=
      isDominatingSet_graphE_of ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _⟩
        (fun _ ↦ Or.inr ⟨⟨0, by omega⟩, by simp, Finset.mem_insert_self _ _⟩)
        (fun _ ↦ Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ((graphE m n).dominationNumber_le_of_isDominatingSet hD).trans Finset.card_le_two
  · obtain ⟨D, hD, hDc⟩ := (graphE m n).exists_isDominatingSet_card_eq_dominationNumber
    by_contra hlt
    rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : D.card ≤ 1) with ⟨x, hx⟩
    have hxb : x = .b 0 ∨ ∃ i : Fin (m + 3), i.val < 2 ∧ x = .a i := by
      by_cases hb0 : .b 0 ∈ D
      · exact Or.inl (Finset.mem_singleton.mp (hx hb0)).symm
      · obtain ⟨u, huD, hadj⟩ :=
          ((graphE m n).isDominatingSet_iff _).mp hD (.b 0) (fun h ↦ hb0 (Finset.mem_coe.mp h))
        obtain rfl : u = x := Finset.mem_singleton.mp (hx (Finset.mem_coe.mp huD))
        rcases u with i | j | k
        · exact Or.inr ⟨i, (graphE_adj_b_a 0 i).mp hadj, rfl⟩
        · exact absurd hadj (graphE_adj_b_b 0 j)
        · exact absurd hadj (graphE_adj_b_c 0 k)
    have hxc : x = .c ⟨0, hn⟩ ∨ x = .a ⟨m + 2, by omega⟩ := by
      by_cases hc0 : .c ⟨0, hn⟩ ∈ D
      · exact Or.inl (Finset.mem_singleton.mp (hx hc0)).symm
      · exact Or.inr (Finset.mem_singleton.mp (hx (graphE_dom_c hD hc0))).symm
    rcases hxb with rfl | ⟨i, hi, rfl⟩ <;> rcases hxc with hc' | hc'
    · cases hc'
    · cases hc'
    · cases hc'
    · have hv := congrArg (fun v : GraphEVertex m n ↦ match v with | .a r => r.val | _ => 0) hc'
      simp only at hv; omega

/-- For `1 ≤ m` and all `n : ℕ`, `(graphE m n).eternalDominationNumber = n + 3`. -/
theorem eternalDominationNumber_graphE {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (graphE m n).eternalDominationNumber = n + 3 := by
  refine le_antisymm ?_ ?_
  · let C : Fin 3 ⊕ Fin n → Set (GraphEVertex m n)
      | .inl 0 => Set.range GraphEVertex.a
      | .inl 1 => {.b 0}
      | .inl 2 => {.b 1}
      | .inr k => {.c k}
    have hcov : (⋃ s, C s) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rcases x with i | j | k
      · exact Set.mem_iUnion.mpr ⟨.inl 0, ⟨i, rfl⟩⟩
      · fin_cases j
        · exact Set.mem_iUnion.mpr ⟨.inl 1, rfl⟩
        · exact Set.mem_iUnion.mpr ⟨.inl 2, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨.inr k, rfl⟩
    have hclique : ∀ s, (graphE m n).IsClique (C s) := fun s ↦ by
      rcases s with i | k
      · fin_cases i
        · rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ hne
          exact (graphE_adj_a_a r r').mpr fun h ↦ hne (congrArg _ h)
        · exact isClique_singleton_set _ _
        · exact isClique_singleton_set _ _
      · exact isClique_singleton_set _ _
    have hle := (graphE m n).eternalDominationNumber_le_of_clique_cover hcov hclique
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle; omega
  · let I : Finset (GraphEVertex m n) :=
      {.b 0, .b 1, .a ⟨2, by omega⟩} ∪ Finset.univ.image GraphEVertex.c
    have hI_indep : (graphE m n).IsIndepSet (I : Set (GraphEVertex m n)) := by
      intro u hu v hv hne
      simp only [I, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
        Finset.coe_univ, Set.image_univ, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_range] at hu hv
      rcases hu with (rfl | rfl | rfl) | ⟨k, rfl⟩ <;>
        rcases hv with (rfl | rfl | rfl) | ⟨k', rfl⟩ <;>
        first | exact absurd rfl hne | (simp; done) | (simp; omega)
    have hdisj : Disjoint ({.b 0, .b 1, .a ⟨2, by omega⟩} : Finset (GraphEVertex m n))
        (Finset.univ.image GraphEVertex.c) := Finset.disjoint_left.mpr fun x hx hc ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> cases h
    have hIc : I.card = n + 3 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
      omega
    exact hIc ▸ hI_indep.card_le_eternalDominationNumber

/-- Boundary witness: at `m = 0, n = 1`, `(graphE 0 1).eternalDominationNumber = 3 ≠ 4`. -/
theorem eternalDominationNumber_graphE_zero_one :
    (graphE 0 1).eternalDominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · let C : Fin 3 → Set (GraphEVertex 0 1)
      | 0 => {.a 0, .b 0}
      | 1 => {.a 1, .b 1}
      | 2 => {.a 2, .c 0}
    have hcov : (⋃ s, C s) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rcases x with i | j | k
      · fin_cases i
        · exact Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩
        · exact Set.mem_iUnion.mpr ⟨1, Or.inl rfl⟩
        · exact Set.mem_iUnion.mpr ⟨2, Or.inl rfl⟩
      · fin_cases j
        · exact Set.mem_iUnion.mpr ⟨0, Or.inr rfl⟩
        · exact Set.mem_iUnion.mpr ⟨1, Or.inr rfl⟩
      · fin_cases k; exact Set.mem_iUnion.mpr ⟨2, Or.inr rfl⟩
    have hclique : ∀ s, (graphE 0 1).IsClique (C s) := fun s u hu v hv hne ↦ by
      fin_cases s <;> simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv <;>
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl hne | simp
    exact ((graphE 0 1).eternalDominationNumber_le_of_clique_cover hcov hclique).trans_eq
      (Fintype.card_fin 3)
  · let I : Finset (GraphEVertex 0 1) := {.b 0, .b 1, .c 0}
    have hI : (graphE 0 1).IsIndepSet (I : Set (GraphEVertex 0 1)) :=
      isIndepSet_triple_of (by simp) (by simp) (by simp)
    have hIc : I.card = 3 := by rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
    exact hIc ▸ hI.card_le_eternalDominationNumber

private lemma graphE_upper_secure {m n : ℕ} (hm : 1 ≤ m)
    {S : Finset (GraphEVertex m n)} (hdom : (graphE m n).IsDominatingSet (S : Set _))
    (hcard : S.card = m + n + 3)
    (hck : ∃ k₀ : Fin n, ∀ k : Fin n, k ≠ k₀ → .c k ∈ S) :
    (graphE m n).IsGuardSecureDominatingSet (S : Set (GraphEVertex m n)) := by
  refine ((graphE m n).isGuardSecureDominatingSet_coe_iff S).mpr fun v hv ↦ ?_
  have hcomp : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      card_graphEVertex, hcard]
    omega
  have hw_card : ((Finset.univ \ S).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩), hcomp]
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hw_card
  have hmem : ∀ x : GraphEVertex m n, x ≠ v → x ≠ w₀ → x ∈ S := fun x hxv hxw ↦ by
    by_contra hxS
    exact hxw (Finset.mem_singleton.mp (hw₀_eq ▸
      Finset.mem_erase.mpr ⟨hxv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩⟩))
  rcases v with i | j | k
  · by_cases hbw : ∃ j₀ : Fin 2, .b j₀ = w₀
    · obtain ⟨j₀, rfl⟩ := hbw
      let r : Fin (m + 3) := if i.val = 2 then ⟨3, by omega⟩ else ⟨2, by omega⟩
      have hri : r ≠ i := by
        intro heq; dsimp [r] at heq
        split_ifs at heq with h <;> simp [Fin.ext_iff] at heq <;> omega
      have hr2 : 2 ≤ r.val := by dsimp [r]; split_ifs <;> simp
      refine ⟨.a r, hmem (.a r) (by simp [hri]) (by simp), (graphE_adj_a_a r i).mpr hri,
        isDominatingSet_insert_erase hdom ((graphE_adj_a_a r i).mpr hri) fun w hw hadj ↦ ?_⟩
      rcases w with i' | j' | k'
      · exact ⟨.a i, Finset.mem_insert_self _ _,
          (graphE_adj_a_a i' i).mpr fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)⟩
      · exact absurd ((graphE_adj_b_a j' r).mp hadj) (by omega)
      · exact absurd (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by simp, hmem _ (by simp) (by simp)⟩)) hw
    · push Not at hbw
      have hex_r : ∃ r : Fin (m + 3),
          r.val < m + 2 ∧ (GraphEVertex.a r : GraphEVertex m n) ≠ .a i ∧
            GraphEVertex.a r ≠ w₀ := by
        by_contra hno; push Not at hno
        let T3 : Finset (GraphEVertex m n) :=
          {GraphEVertex.a ⟨0, by omega⟩, GraphEVertex.a ⟨1, by omega⟩,
            GraphEVertex.a ⟨2, by omega⟩}
        have hsub : T3 ⊆ {.a i, w₀} := fun x hx ↦ by
          simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact or_iff_not_imp_left.mpr (hno ⟨0, by omega⟩ (by simp))
          · exact or_iff_not_imp_left.mpr (hno ⟨1, by omega⟩ (by simp))
          · exact or_iff_not_imp_left.mpr (hno ⟨2, by omega⟩ (by simp; omega))
        have h3 : T3.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair] <;>
            simp [GraphEVertex.a.injEq, Fin.ext_iff]
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      obtain ⟨r, hrlt, hri_a, hrw⟩ := hex_r
      have hri : r ≠ i := fun h ↦ hri_a (congrArg _ h)
      refine ⟨.a r, hmem (.a r) hri_a hrw, (graphE_adj_a_a r i).mpr hri,
        isDominatingSet_insert_erase hdom ((graphE_adj_a_a r i).mpr hri) fun w hw hadj ↦ ?_⟩
      rcases w with i' | j' | k'
      · exact ⟨.a i, Finset.mem_insert_self _ _,
          (graphE_adj_a_a i' i).mpr fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)⟩
      · exact absurd (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by simp, hmem _ (by simp) (hbw j')⟩)) hw
      · exact absurd ((graphE_adj_c_a k' r).mp hadj) (by omega)
  · obtain ⟨i₀, hi₀S⟩ : ∃ i₀ : Fin 2, GraphEVertex.a ⟨i₀.val, by omega⟩ ∈ S := by
      by_contra hno; push Not at hno
      have h0 : GraphEVertex.a ⟨0, by omega⟩ = w₀ := by_contra fun h ↦ hno 0 (hmem _ (by simp) h)
      have h1 : GraphEVertex.a ⟨1, by omega⟩ = w₀ := by_contra fun h ↦ hno 1 (hmem _ (by simp) h)
      cases h0.trans h1.symm
    obtain ⟨i₂, hi₂_ge, hi₂_w⟩ :
        ∃ i₂ : Fin (m + 3), 2 ≤ i₂.val ∧ GraphEVertex.a i₂ ≠ w₀ := by
      by_cases h2 : GraphEVertex.a ⟨2, by omega⟩ = w₀
      · refine ⟨⟨3, by omega⟩, by simp, fun heq ↦ ?_⟩
        have h23 := h2.trans heq.symm; simp [GraphEVertex.a.injEq, Fin.ext_iff] at h23
      · exact ⟨⟨2, by omega⟩, by simp, h2⟩
    let u : GraphEVertex m n := .a ⟨i₀.val, by omega⟩
    have hi₂_mem : .a i₂ ∈ insert (.b j) (S.erase u) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨by simp [u, Fin.ext_iff]; omega, hmem _ (by simp) hi₂_w⟩)
    refine ⟨u, hi₀S, (graphE_adj_a_b _ j).mpr i₀.isLt,
      isDominatingSet_insert_erase hdom ((graphE_adj_a_b _ j).mpr i₀.isLt) fun w hw hadj ↦ ?_⟩
    rcases w with i' | j' | k'
    · exact ⟨.a i₂, hi₂_mem, (graphE_adj_a_a i' i₂).mpr fun heq ↦ hw (heq ▸ hi₂_mem)⟩
    · have hjj' : j' ≠ j := fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)
      have hw₀_eq' : .b j' = w₀ := by_contra fun hne ↦ hw (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨by simp [u], hmem _ (by simp [hjj']) hne⟩))
      refine ⟨.a ⟨(1 - i₀).val, Nat.lt_trans (1 - i₀).isLt (by omega)⟩,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨by fin_cases i₀ <;> simp [u],
            hmem _ (by simp) (by rw [← hw₀_eq']; simp)⟩),
        (graphE_adj_b_a j' _).mpr (1 - i₀).isLt⟩
    · exact absurd ((graphE_adj_c_a k' _).mp hadj) (by simp; omega)
  · obtain ⟨k₀, hk₀⟩ := hck
    obtain rfl : k = k₀ := by_contra fun hne ↦ hv (hk₀ k hne)
    obtain ⟨i₀, hi₀_lt, hi₀_w⟩ :
        ∃ i₀ : Fin (m + 3), i₀.val < 2 ∧ GraphEVertex.a i₀ ≠ w₀ := by
      by_cases h0 : GraphEVertex.a ⟨0, by omega⟩ = w₀
      · refine ⟨⟨1, by omega⟩, by simp, fun heq ↦ ?_⟩
        have h01 := h0.trans heq.symm; simp [GraphEVertex.a.injEq] at h01
      · exact ⟨⟨0, by omega⟩, by simp, h0⟩
    let u : GraphEVertex m n := .a ⟨m + 2, by omega⟩
    have hi₀_mem : .a i₀ ∈ insert (.c k) (S.erase u) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨by simp [u, Fin.ext_iff]; omega, hmem _ (by simp) hi₀_w⟩)
    refine ⟨u, graphE_dom_c hdom hv, (graphE_adj_a_c _ k).mpr rfl,
      isDominatingSet_insert_erase hdom ((graphE_adj_a_c _ k).mpr rfl) fun w hw hadj ↦ ?_⟩
    rcases w with i' | j' | k'
    · exact ⟨.a i₀, hi₀_mem, (graphE_adj_a_a i' i₀).mpr fun heq ↦ hw (heq ▸ hi₀_mem)⟩
    · exact absurd ((graphE_adj_b_a j' _).mp hadj) (by simp)
    · have hkk' : k' ≠ k := fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)
      exact absurd (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨by simp [u], hk₀ k' hkk'⟩)) hw

private lemma graphE_upper {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    autonomousDominationNumber (graphE m n) ≤ m + n + 3 := by
  let ℱ : Set (Set (GraphEVertex m n)) := {T | ∃ S : Finset (GraphEVertex m n),
    (S : Set (GraphEVertex m n)) = T ∧ (graphE m n).IsDominatingSet T ∧
      S.card = m + n + 3 ∧ ∃ k₀ : Fin n, ∀ k : Fin n, k ≠ k₀ → .c k ∈ S}
  let S₀ : Finset (GraphEVertex m n) := Finset.univ \ {.b 0, .b 1}
  have hS₀_card : S₀.card = m + n + 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_graphEVertex,
      Finset.card_pair (by simp)]
    omega
  have hS₀_dom : (graphE m n).IsDominatingSet (S₀ : Set (GraphEVertex m n)) :=
    isDominatingSet_graphE_of ⟨⟨0, by omega⟩, by simp [S₀]⟩
      (fun _ ↦ Or.inr ⟨⟨0, by omega⟩, by simp, by simp [S₀]⟩)
      (fun _ ↦ Or.inl (by simp [S₀]))
  have hS₀_ck : ∃ k₀ : Fin n, ∀ k : Fin n, k ≠ k₀ → .c k ∈ S₀ :=
    ⟨⟨0, hn⟩, fun _ _ ↦ by simp [S₀]⟩
  have hclosed : ∀ S : Finset (GraphEVertex m n), (graphE m n).IsDominatingSet (S : Set _) →
      S.card = m + n + 3 → (∃ k₀ : Fin n, ∀ k : Fin n, k ≠ k₀ → .c k ∈ S) →
      ∀ T', (graphE m n).AdjacentDominatingSets (S : Set _) T' → T' ∈ ℱ := by
    intro S hdom hSc hck T' hadj
    obtain ⟨A, rfl, hAc⟩ := exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets
      (Relation.ReflTransGen.single hadj)
    obtain ⟨u, _, v, hvS, hadjuv, hAeq⟩ :=
      ((graphE m n).adjacentSets_coe_iff S A).mp hadj.adjacentSets
    refine ⟨A, rfl, hadj.isDominatingSet_right, hAc.trans hSc, ?_⟩
    by_cases hall : ∀ k : Fin n, .c k ∈ S
    · by_cases huc : ∃ k₁ : Fin n, u = .c k₁
      · obtain ⟨k₁, rfl⟩ := huc
        exact ⟨k₁, fun k hk ↦ hAeq ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h ↦ hk (by cases h; rfl), hall k⟩)⟩
      · push Not at huc
        exact ⟨⟨0, hn⟩, fun k _ ↦ hAeq ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨(huc k).symm, hall k⟩)⟩
    · push Not at hall
      obtain ⟨k', hk'⟩ := hall
      obtain ⟨k₀, hk₀⟩ := hck
      obtain rfl : k' = k₀ := by_contra fun hne ↦ hk' (hk₀ k' hne)
      have hamS := graphE_dom_c hdom hk'
      refine ⟨k', fun k hk ↦ ?_⟩
      have hne_u : (.c k : GraphEVertex m n) ≠ u := by
        rintro rfl
        rcases v with r' | j' | k''
        · exact hvS ((show r' = ⟨m + 2, by omega⟩ from
            Fin.ext ((graphE_adj_c_a k r').mp hadjuv)) ▸ hamS)
        · exact absurd hadjuv (graphE_adj_c_b k j')
        · exact absurd hadjuv (graphE_adj_c_c k k'')
      exact hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_u, hk₀ k hk⟩)
  have hℱ : IsAutonomousDominatingFamily (graphE m n) ℱ := by
    refine (isAutonomousDominatingFamily_iff (graphE m n) ℱ).mpr
      ⟨⟨(S₀ : Set _), S₀, rfl, hS₀_dom, hS₀_card, hS₀_ck⟩, fun _ hT ↦ hT.choose_spec.2.1, ?_, ?_⟩
    · rintro _ ⟨S, rfl, hdom, hSc, hck⟩ v hv
      obtain ⟨_, hstep⟩ := ((graphE m n).isGuardSecureDominatingSet_iff (S : Set _)).mp
        (graphE_upper_secure hm hdom hSc hck)
      obtain ⟨T', hadj, hvT'⟩ := hstep v hv
      exact ⟨T', hclosed S hdom hSc hck T' hadj, hadj, hvT'⟩
    · rintro _ ⟨S, rfl, hdom, hSc, hck⟩ T' hadj
      exact hclosed S hdom hSc hck T' hadj
  exact (autonomousDominationNumber_le_of_isAutonomousDominatingSet
    ((isAutonomousDominatingSet_iff (graphE m n) _).mpr
      ⟨ℱ, hℱ, S₀, rfl, hS₀_dom, hS₀_card, hS₀_ck⟩)).trans_eq hS₀_card

private lemma graphE_lower {m n : ℕ} (hm : 1 ≤ m) :
    m + n + 3 ≤ autonomousDominationNumber (graphE m n) := by
  rw [le_autonomousDominationNumber_iff]
  intro S hSc hS
  let I : Finset (GraphEVertex m n) :=
    {.b 0, .b 1, .a ⟨2, by omega⟩} ∪ Finset.univ.image GraphEVertex.c
  have hI_indep : (graphE m n).IsIndepSet (I : Set (GraphEVertex m n)) := by
    intro u hu v hv hne
    simp only [I, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_range] at hu hv
    rcases hu with (rfl | rfl | rfl) | ⟨k, rfl⟩ <;>
      rcases hv with (rfl | rfl | rfl) | ⟨k', rfl⟩ <;>
      first | exact absurd rfl hne | (simp; done) | (simp; omega)
  have hI_dom : (graphE m n).IsDominatingSet (I : Set (GraphEVertex m n)) :=
    isDominatingSet_graphE_of ⟨⟨2, by omega⟩, by simp [I]⟩
      (fun j ↦ Or.inl (by fin_cases j <;> simp [I])) (fun _ ↦ Or.inl (by simp [I]))
  have hcompl : ((graphE m n).induce (I : Set (GraphEVertex m n))ᶜ).Preconnected := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : u ∉ I := fun h ↦ hu (Finset.mem_coe.mpr h)
    have hv' : v ∉ I := fun h ↦ hv (Finset.mem_coe.mpr h)
    rcases u with i | j | k
    · rcases v with i' | j' | k'
      · by_cases hii' : i = i'
        · subst hii'; exact Reachable.refl _
        · exact Adj.reachable (G := (graphE m n).induce _) (by simp [hii'])
      · fin_cases j' <;> exact absurd (by simp [I]) hv'
      · exact absurd (by simp [I]) hv'
    · fin_cases j <;> exact absurd (by simp [I]) hu'
    · exact absurd (by simp [I]) hu'
  have hdisjI : Disjoint ({.b 0, .b 1, .a ⟨2, by omega⟩} : Finset (GraphEVertex m n))
      (Finset.univ.image GraphEVertex.c) := Finset.disjoint_left.mpr fun x hx hc ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h <;> cases h
  have hIc : I.card = n + 3 := by
    rw [Finset.card_union_of_disjoint hdisjI,
      Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hle_S : n + 3 ≤ S.card :=
    hIc ▸ hI_indep.card_le_eternalDominationNumber.trans
      (eternalDominationNumber_le_autonomousDominationNumber (graphE m n)) |>.trans
      (autonomousDominationNumber_le_of_isAutonomousDominatingSet hS)
  let t : ℕ := S.card - (n + 3)
  have htm : t < m := by omega
  let A_t : Finset (GraphEVertex m n) :=
    (Finset.univ : Finset (Fin t)).image fun s ↦ .a ⟨s.1 + 3, by omega⟩
  have hdisjT : Disjoint I A_t := Finset.disjoint_left.mpr fun x hxI hxA ↦ by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hxA
    simp only [I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hxI
    rcases hxI with (h | h | h) | ⟨_, hk⟩
    · cases h
    · cases h
    · simp only [GraphEVertex.a.injEq, Fin.ext_iff] at h; omega
    · cases hk
  let T : Finset (GraphEVertex m n) := I ∪ A_t
  have hTc : T.card = S.card := by
    rw [Finset.card_union_of_disjoint hdisjT, hIc,
      Finset.card_image_of_injective _ (fun s₁ s₂ h ↦ by
        simp only [GraphEVertex.a.injEq, Fin.ext_iff] at h; exact Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hnot_T : ∀ r : Fin (m + 3), (r.val = 0 ∨ r.val = 1 ∨ r.val = m + 2) → .a r ∉ T := by
    intro r hr hmem
    rcases Finset.mem_union.mp hmem with hI | hA
    · simp only [I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hI
      rcases hI with (h | h | h) | ⟨_, hk⟩
      · cases h
      · cases h
      · simp only [GraphEVertex.a.injEq, Fin.ext_iff] at h; omega
      · cases hk
    · obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hA
      simp only [GraphEVertex.a.injEq, Fin.ext_iff] at hs; omega
  have hT_dom : (graphE m n).IsDominatingSet (T : Set (GraphEVertex m n)) :=
    hI_dom.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hT_aut := hS.of_reflTransGen
    (hS.reflTransGen_of_superset_isIndepSet hI_indep hI_dom hcompl Finset.subset_union_left
      hTc.symm)
  let T₁ : Finset (GraphEVertex m n) := insert (.a ⟨0, by omega⟩) (T.erase (.b 0))
  have hT₁_dom : (graphE m n).IsDominatingSet (T₁ : Set (GraphEVertex m n)) :=
    isDominatingSet_graphE_of ⟨⟨2, by omega⟩, by simp [T₁, T, I]⟩
      (fun _ ↦ Or.inr ⟨⟨0, by omega⟩, by simp, Finset.mem_insert_self _ _⟩)
      (fun _ ↦ Or.inl (by simp [T₁, T, I]))
  have hT₁_aut := of_adjDom_step hT_aut hT_dom hT₁_dom
    (Finset.mem_union_left _ (by simp [I])) (hnot_T _ (Or.inl rfl))
    ((graphE_adj_b_a 0 _).mpr (by simp)) rfl
  let T₂ : Finset (GraphEVertex m n) := insert (.a ⟨1, by omega⟩) (T₁.erase (.b 1))
  have hT₂_dom : (graphE m n).IsDominatingSet (T₂ : Set (GraphEVertex m n)) :=
    isDominatingSet_graphE_of ⟨⟨2, by omega⟩, by simp [T₂, T₁, T, I]⟩
      (fun _ ↦ Or.inr ⟨⟨0, by omega⟩, by simp, by simp [T₂, T₁]⟩)
      (fun _ ↦ Or.inl (by simp [T₂, T₁, T, I]))
  have ha1T₁ : .a ⟨1, by omega⟩ ∉ T₁ := fun h ↦ by
    simp only [T₁, Finset.mem_insert, Finset.mem_erase, GraphEVertex.a.injEq, Fin.ext_iff] at h
    rcases h with h0 | ⟨_, hT⟩
    · omega
    · exact hnot_T _ (Or.inr (Or.inl rfl)) hT
  have hT₂_aut := of_adjDom_step hT₁_aut hT₁_dom hT₂_dom (by simp [T₁, T, I]) ha1T₁
    ((graphE_adj_b_a 1 _).mpr (by simp)) rfl
  let T₃ : Finset (GraphEVertex m n) :=
    insert (.a ⟨m + 2, by omega⟩) (T₂.erase (.a ⟨1, by omega⟩))
  have hT₃_dom : (graphE m n).IsDominatingSet (T₃ : Set (GraphEVertex m n)) :=
    isDominatingSet_graphE_of ⟨⟨m + 2, by omega⟩, Finset.mem_insert_self _ _⟩
      (fun _ ↦ Or.inr ⟨⟨0, by omega⟩, by simp, by simp [T₃, T₂, T₁, Fin.ext_iff]⟩)
      (fun _ ↦ Or.inr (Finset.mem_insert_self _ _))
  have hamT₂ : .a ⟨m + 2, by omega⟩ ∉ T₂ := fun h ↦ by
    simp only [T₂, T₁, Finset.mem_insert, Finset.mem_erase, GraphEVertex.a.injEq,
      Fin.ext_iff] at h
    rcases h with h1 | ⟨_, h0 | ⟨_, hT⟩⟩
    · omega
    · omega
    · exact hnot_T _ (Or.inr (Or.inr rfl)) hT
  have hT₃_aut := of_adjDom_step hT₂_aut hT₂_dom hT₃_dom (Finset.mem_insert_self _ _) hamT₂
    ((graphE_adj_a_a _ _).mpr (by simp [Fin.ext_iff])) rfl
  have hb0T₃ : .b 0 ∉ T₃ := by simp [T₃, T₂, T₁]
  have hb1T₃ : .b 1 ∉ T₃ := by simp [T₃, T₂]
  have ha1T₃ : .a ⟨1, by omega⟩ ∉ T₃ := by simp [T₃, Fin.ext_iff]
  obtain ⟨u, huT₃, hadj, hdom'⟩ :=
    ((graphE m n).isGuardSecureDominatingSet_coe_iff T₃).mp
      hT₃_aut.isSecureDominatingSet (.b 0) hb0T₃
  have hu_eq : u = .a ⟨0, by omega⟩ := by
    rcases u with i | j | k
    · have hi2 := (graphE_adj_a_b i 0).mp hadj
      have hi1 : i ≠ ⟨1, by omega⟩ := fun h1 ↦ ha1T₃ (h1 ▸ huT₃)
      have hi1' : i.val ≠ 1 := fun h1 ↦ hi1 (Fin.ext h1)
      exact congrArg GraphEVertex.a (Fin.ext (show i.val = 0 by omega))
    · exact absurd hadj (graphE_adj_b_b j 0)
    · exact absurd hadj (graphE_adj_c_b k 0)
  subst hu_eq
  have hb1_not : .b 1 ∉ insert (.b 0) (T₃.erase (.a ⟨0, by omega⟩)) := by simp [hb1T₃]
  obtain ⟨w, hw, hadjw⟩ := ((graphE m n).isDominatingSet_iff _).mp hdom' (.b 1)
    (fun h ↦ hb1_not (Finset.mem_coe.mp h))
  rcases w with i | j | k
  · have hi2 := (graphE_adj_b_a 1 i).mp hadjw
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with h | h
    · cases h
    · obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp h
      have hi0 : i ≠ ⟨0, by omega⟩ := fun h0 ↦ hne0 (h0 ▸ rfl)
      have hi0' : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
      have hi1 : i ≠ ⟨1, by omega⟩ := fun h1 ↦ ha1T₃ (h1 ▸ hmem)
      have hi1' : i.val ≠ 1 := fun h1 ↦ hi1 (Fin.ext h1)
      omega
  · exact absurd hadjw (graphE_adj_b_b 1 j)
  · exact absurd hadjw (graphE_adj_b_c 1 k)

/-- For `1 ≤ m` and `1 ≤ n`, `autonomousDominationNumber (graphE m n) = m + n + 3`. -/
theorem autonomousDominationNumber_graphE {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    autonomousDominationNumber (graphE m n) = m + n + 3 :=
  le_antisymm (graphE_upper hm hn) (graphE_lower hm)

end GraphE

/-! ### 2. Section 7 Family $\mathcal{F}_{\ell,m,n}$ -/

section GraphF

/-- Vertex type of the Section 7 graph $\mathcal{F}_{\ell,m,n}$: $\ell$ leaves
$\{a_0, \dots, a_{\ell-1}\}$ matched to $\{c_0, \dots, c_{\ell-1}\}$, $m$ vertices
$\{b_0, \dots, b_{m-1}\}$ completely joined to $\{c_0, \dots, c_{\ell-1}\}$, and a clique
$\{c_0, \dots, c_{\ell+n-1}\}$. -/
inductive GraphFVertex (ℓ m n : ℕ) : Type
  | a (i : Fin ℓ)
  | b (j : Fin m)
  | c (k : Fin (ℓ + n))
  deriving DecidableEq

/-- Canonical equivalence between `GraphFVertex ℓ m n` and `Fin ℓ ⊕ Fin m ⊕ Fin (ℓ + n)`. -/
def graphFVertexEquiv (ℓ m n : ℕ) : GraphFVertex ℓ m n ≃ Fin ℓ ⊕ Fin m ⊕ Fin (ℓ + n) where
  toFun
    | .a i => .inl i
    | .b j => .inr (.inl j)
    | .c k => .inr (.inr k)
  invFun
    | .inl i => .a i
    | .inr (.inl j) => .b j
    | .inr (.inr k) => .c k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

instance instFintypeGraphFVertex (ℓ m n : ℕ) : Fintype (GraphFVertex ℓ m n) :=
  Fintype.ofEquiv (Fin ℓ ⊕ Fin m ⊕ Fin (ℓ + n)) (graphFVertexEquiv ℓ m n).symm

@[simp]
theorem card_graphFVertex (ℓ m n : ℕ) : Fintype.card (GraphFVertex ℓ m n) = 2 * ℓ + m + n := by
  rw [Fintype.card_congr (graphFVertexEquiv ℓ m n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The Section 7 graph $\mathcal{F}_{\ell,m,n}$ on `GraphFVertex ℓ m n`. -/
def graphF (ℓ m n : ℕ) : SimpleGraph (GraphFVertex ℓ m n) where
  Adj u v := match u, v with
    | .a i, .c k => i.val = k.val
    | .c k, .a i => i.val = k.val
    | .b _, .c k => k.val < ℓ
    | .c k, .b _ => k.val < ℓ
    | .c k, .c k' => k ≠ k'
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

/-- Adjacency characterization for `graphF ℓ m n`. -/
theorem graphF_adj {ℓ m n : ℕ} (u v : GraphFVertex ℓ m n) :
    (graphF ℓ m n).Adj u v ↔ match u, v with
      | .a i, .c k => i.val = k.val
      | .c k, .a i => i.val = k.val
      | .b _, .c k => k.val < ℓ
      | .c k, .b _ => k.val < ℓ
      | .c k, .c k' => k ≠ k'
      | _, _ => False :=
  Iff.rfl

@[simp] theorem graphF_adj_a_a {ℓ m n : ℕ} (i i' : Fin ℓ) :
    ¬ (graphF ℓ m n).Adj (.a i) (.a i') := id
@[simp] theorem graphF_adj_a_b {ℓ m n : ℕ} (i : Fin ℓ) (j : Fin m) :
    ¬ (graphF ℓ m n).Adj (.a i) (.b j) := id
@[simp] theorem graphF_adj_b_a {ℓ m n : ℕ} (j : Fin m) (i : Fin ℓ) :
    ¬ (graphF ℓ m n).Adj (.b j) (.a i) := id
@[simp] theorem graphF_adj_b_b {ℓ m n : ℕ} (j j' : Fin m) :
    ¬ (graphF ℓ m n).Adj (.b j) (.b j') := id
@[simp] theorem graphF_adj_a_c {ℓ m n : ℕ} (i : Fin ℓ) (k : Fin (ℓ + n)) :
    (graphF ℓ m n).Adj (.a i) (.c k) ↔ i.val = k.val := Iff.rfl
@[simp] theorem graphF_adj_c_a {ℓ m n : ℕ} (k : Fin (ℓ + n)) (i : Fin ℓ) :
    (graphF ℓ m n).Adj (.c k) (.a i) ↔ i.val = k.val := Iff.rfl
@[simp] theorem graphF_adj_b_c {ℓ m n : ℕ} (j : Fin m) (k : Fin (ℓ + n)) :
    (graphF ℓ m n).Adj (.b j) (.c k) ↔ k.val < ℓ := Iff.rfl
@[simp] theorem graphF_adj_c_b {ℓ m n : ℕ} (k : Fin (ℓ + n)) (j : Fin m) :
    (graphF ℓ m n).Adj (.c k) (.b j) ↔ k.val < ℓ := Iff.rfl
@[simp] theorem graphF_adj_c_c {ℓ m n : ℕ} (k k' : Fin (ℓ + n)) :
    (graphF ℓ m n).Adj (.c k) (.c k') ↔ k ≠ k' := Iff.rfl

/-- Decidable adjacency relation for `graphF ℓ m n`. -/
local instance instDecidableRelGraphFAdj {ℓ m n : ℕ} : DecidableRel (graphF ℓ m n).Adj
  | .a i, .c k => decidable_of_iff (i.val = k.val) (graphF_adj_a_c i k).symm
  | .c k, .a i => decidable_of_iff (i.val = k.val) (graphF_adj_c_a k i).symm
  | .b j, .c k => decidable_of_iff (k.val < ℓ) (graphF_adj_b_c j k).symm
  | .c k, .b j => decidable_of_iff (k.val < ℓ) (graphF_adj_c_b k j).symm
  | .c k, .c k' => decidable_of_iff (k ≠ k') (graphF_adj_c_c k k').symm
  | .a i, .a i' => isFalse (graphF_adj_a_a i i')
  | .a i, .b j => isFalse (graphF_adj_a_b i j)
  | .b j, .a i => isFalse (graphF_adj_b_a j i)
  | .b j, .b j' => isFalse (graphF_adj_b_b j j')

private lemma isDominatingSet_graphF_of {ℓ m n : ℕ} {S : Finset (GraphFVertex ℓ m n)}
    (ha : ∀ i : Fin ℓ, .a i ∈ S ∨ .c ⟨i.val, by omega⟩ ∈ S)
    (hb : (∀ j : Fin m, .b j ∈ S) ∨ ∃ k : Fin (ℓ + n), k.val < ℓ ∧ .c k ∈ S)
    (hc : ∃ k : Fin (ℓ + n), .c k ∈ S) :
    (graphF ℓ m n).IsDominatingSet (S : Set (GraphFVertex ℓ m n)) := by
  refine ((graphF ℓ m n).isDominatingSet_iff (S : Set (GraphFVertex ℓ m n))).mpr fun x hx ↦ ?_
  have hx' : x ∉ S := fun h ↦ hx (Finset.mem_coe.mpr h)
  rcases x with i | j | k
  · rcases ha i with h | h
    · exact absurd h hx'
    · exact ⟨.c ⟨i.val, by omega⟩, Finset.mem_coe.mpr h, (graphF_adj_a_c i _).mpr rfl⟩
  · rcases hb with h | ⟨k, hk, hkS⟩
    · exact absurd (h j) hx'
    · exact ⟨.c k, Finset.mem_coe.mpr hkS, (graphF_adj_b_c j k).mpr hk⟩
  · obtain ⟨k', hk'⟩ := hc
    exact ⟨.c k', Finset.mem_coe.mpr hk',
      (graphF_adj_c_c k k').mpr fun heq ↦ hx' (heq ▸ hk')⟩

private lemma graphF_dom_a {ℓ m n : ℕ} {S : Finset (GraphFVertex ℓ m n)}
    (hdom : (graphF ℓ m n).IsDominatingSet (S : Set (GraphFVertex ℓ m n))) (i : Fin ℓ) :
    .a i ∈ S ∨ .c ⟨i.val, by omega⟩ ∈ S := by
  by_cases hi : .a i ∈ S
  · exact Or.inl hi
  · obtain ⟨u, huS, hadj⟩ := ((graphF ℓ m n).isDominatingSet_iff _).mp hdom (.a i)
      (fun h ↦ hi (Finset.mem_coe.mp h))
    rcases u with i' | j' | k'
    · exact absurd hadj (graphF_adj_a_a i i')
    · exact absurd hadj (graphF_adj_a_b i j')
    · have hk : k' = ⟨i.val, by omega⟩ := Fin.ext ((graphF_adj_a_c i k').mp hadj).symm
      exact Or.inr (hk ▸ Finset.mem_coe.mp huS)

/-- For `1 ≤ ℓ` and all `m n : ℕ`, `(graphF ℓ m n).dominationNumber = ℓ`. -/
theorem dominationNumber_graphF {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m n : ℕ) :
    (graphF ℓ m n).dominationNumber = ℓ := by
  refine le_antisymm ?_ ?_
  · let D : Finset (GraphFVertex ℓ m n) := Finset.univ.image fun i : Fin ℓ ↦ .c ⟨i.val, by omega⟩
    have hD : (graphF ℓ m n).IsDominatingSet (D : Set (GraphFVertex ℓ m n)) :=
      isDominatingSet_graphF_of
        (fun i ↦ Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
        (Or.inr ⟨⟨0, by omega⟩, hℓ, Finset.mem_image.mpr ⟨⟨0, hℓ⟩, Finset.mem_univ _, rfl⟩⟩)
        ⟨⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, hℓ⟩, Finset.mem_univ _, rfl⟩⟩
    exact ((graphF ℓ m n).dominationNumber_le_of_isDominatingSet hD).trans
      (Finset.card_image_le.trans_eq (by simp))
  · obtain ⟨D, hD, hDc⟩ := (graphF ℓ m n).exists_isDominatingSet_card_eq_dominationNumber
    let f : Fin ℓ → GraphFVertex ℓ m n :=
      fun i ↦ if .a i ∈ D then .a i else .c ⟨i.val, by omega⟩
    have hf_mem : ∀ i : Fin ℓ, f i ∈ D := fun i ↦ by
      dsimp only [f]; split_ifs with hi
      · exact hi
      · exact (graphF_dom_a hD i).resolve_left hi
    have hf_inj : Function.Injective f := fun i i' h ↦ by
      dsimp only [f] at h
      by_cases hi : .a i ∈ D <;> by_cases hi' : .a i' ∈ D <;>
        simp only [hi, hi', ↓reduceIte] at h
      · exact GraphFVertex.a.inj h
      · cases h
      · cases h
      · exact Fin.ext (Fin.mk.inj (GraphFVertex.c.inj h))
    calc
      ℓ = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ D.card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem i
      _ = (graphF ℓ m n).dominationNumber := hDc

/-- For all `ℓ m : ℕ` and `1 ≤ n`, `(graphF ℓ m n).eternalDominationNumber = ℓ + m + 1`. -/
theorem eternalDominationNumber_graphF (ℓ m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (graphF ℓ m n).eternalDominationNumber = ℓ + m + 1 := by
  refine le_antisymm ?_ ?_
  · let C : Fin ℓ ⊕ Fin m ⊕ Unit → Set (GraphFVertex ℓ m n)
      | .inl i => {.a i}
      | .inr (.inl j) => {.b j}
      | .inr (.inr ()) => Set.range GraphFVertex.c
    have hcov : (⋃ s, C s) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rcases x with i | j | k
      · exact Set.mem_iUnion.mpr ⟨.inl i, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨.inr (.inl j), rfl⟩
      · exact Set.mem_iUnion.mpr ⟨.inr (.inr ()), ⟨k, rfl⟩⟩
    have hclique : ∀ s, (graphF ℓ m n).IsClique (C s) := fun s ↦ by
      rcases s with i | (j | ⟨⟩)
      · exact isClique_singleton_set _ _
      · exact isClique_singleton_set _ _
      · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
        exact (graphF_adj_c_c k k').mpr fun h ↦ hne (congrArg _ h)
    have hle := (graphF ℓ m n).eternalDominationNumber_le_of_clique_cover hcov hclique
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unique] at hle
    exact hle
  · let I : Finset (GraphFVertex ℓ m n) :=
      Finset.univ.image GraphFVertex.a ∪ Finset.univ.image GraphFVertex.b ∪ {.c ⟨ℓ, by omega⟩}
    have hI_indep : (graphF ℓ m n).IsIndepSet (I : Set (GraphFVertex ℓ m n)) := by
      intro u hu v hv hne
      simp only [I, Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hu hv
      rcases hu with (⟨i, rfl⟩ | ⟨j, rfl⟩) | rfl <;>
        rcases hv with (⟨i', rfl⟩ | ⟨j', rfl⟩) | rfl <;>
        first | exact absurd rfl hne | (simp; done) | (simp; omega)
    have hdisj1 : Disjoint (Finset.univ.image GraphFVertex.a : Finset (GraphFVertex ℓ m n))
        (Finset.univ.image GraphFVertex.b) := Finset.disjoint_left.mpr fun x ha hb ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_, _, hj⟩ := Finset.mem_image.mp hb; cases hj
    have hdisj2 : Disjoint (Finset.univ.image GraphFVertex.a ∪ Finset.univ.image GraphFVertex.b :
        Finset (GraphFVertex ℓ m n)) {.c ⟨ℓ, by omega⟩} := Finset.disjoint_right.mpr fun x hx ↦ by
      rw [Finset.mem_singleton] at hx; subst hx; simp
    have hIc : I.card = ℓ + m + 1 := by
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
        Finset.card_singleton]
    exact hIc ▸ hI_indep.card_le_eternalDominationNumber

private lemma graphF_card_decomp {ℓ m n : ℕ} (S : Finset (GraphFVertex ℓ m n)) :
    S.card =
      (Finset.univ.filter fun i : Fin ℓ ↦ .a i ∈ S).card +
      (Finset.univ.filter fun j : Fin m ↦ .b j ∈ S).card +
      (Finset.univ.filter fun i : Fin ℓ ↦ .c ⟨i.val, by omega⟩ ∈ S).card +
      (Finset.univ.filter fun r : Fin n ↦ .c ⟨ℓ + r.val, by omega⟩ ∈ S).card := by
  let SA : Finset (GraphFVertex ℓ m n) :=
    (Finset.univ.filter fun i : Fin ℓ ↦ .a i ∈ S).image GraphFVertex.a
  let SB : Finset (GraphFVertex ℓ m n) :=
    (Finset.univ.filter fun j : Fin m ↦ .b j ∈ S).image GraphFVertex.b
  let SC₁ : Finset (GraphFVertex ℓ m n) :=
    (Finset.univ.filter fun i : Fin ℓ ↦ .c ⟨i.val, by omega⟩ ∈ S).image
      fun i ↦ .c ⟨i.val, by omega⟩
  let SC₂ : Finset (GraphFVertex ℓ m n) :=
    (Finset.univ.filter fun r : Fin n ↦ .c ⟨ℓ + r.val, by omega⟩ ∈ S).image
      fun r ↦ .c ⟨ℓ + r.val, by omega⟩
  have heq : S = SA ∪ SB ∪ SC₁ ∪ SC₂ := by
    ext x; rcases x with i | j | k
    · simp [SA, SB, SC₁, SC₂]
    · simp [SA, SB, SC₁, SC₂]
    · by_cases hk : k.val < ℓ
      · have h1 : .c k ∈ SC₁ ↔ .c k ∈ S := by
          simp only [SC₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            GraphFVertex.c.injEq, Fin.ext_iff]
          exact ⟨fun ⟨i, hiS, hik⟩ ↦
              (congrArg GraphFVertex.c (show (⟨i.val, by omega⟩ : Fin (ℓ + n)) = k from
                Fin.ext hik)) ▸ hiS,
            fun hS ↦ ⟨⟨k.val, hk⟩, hS, rfl⟩⟩
        have h2 : .c k ∉ SC₂ := fun h ↦ by
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
          simp only [GraphFVertex.c.injEq, Fin.ext_iff] at hr; omega
        simp [SA, SB, h1, h2]
      · have h1 : .c k ∉ SC₁ := fun h ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
          simp only [GraphFVertex.c.injEq, Fin.ext_iff] at hi; omega
        have h2 : .c k ∈ SC₂ ↔ .c k ∈ S := by
          simp only [SC₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            GraphFVertex.c.injEq, Fin.ext_iff]
          exact ⟨fun ⟨r, hrS, hrk⟩ ↦
              (congrArg GraphFVertex.c (show (⟨ℓ + r.val, by omega⟩ : Fin (ℓ + n)) = k from
                Fin.ext hrk)) ▸ hrS,
            fun hS ↦ ⟨⟨k.val - ℓ, by omega⟩, (congrArg GraphFVertex.c
              (show (⟨ℓ + (k.val - ℓ), by omega⟩ : Fin (ℓ + n)) = k from
                Fin.ext (by simp; omega))) ▸ hS, by simp; omega⟩⟩
        simp [SA, SB, h1, h2]
  have hd1 : Disjoint SA SB := Finset.disjoint_left.mpr fun x ha hb ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hj⟩ := Finset.mem_image.mp hb; cases hj
  have hd2 : Disjoint (SA ∪ SB) SC₁ := Finset.disjoint_left.mpr fun x hab hc ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hc
    rcases Finset.mem_union.mp hab with ha | hb
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp ha; cases h
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hb; cases h
  have hd3 : Disjoint (SA ∪ SB ∪ SC₁) SC₂ := Finset.disjoint_left.mpr fun x habc hc2 ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc2
    rcases Finset.mem_union.mp habc with hab | hc1
    · rcases Finset.mem_union.mp hab with ha | hb
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp ha; cases h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hb; cases h
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc1
      simp only [GraphFVertex.c.injEq, Fin.ext_iff] at hi; omega
  conv_lhs => rw [heq]
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simp only [GraphFVertex.c.injEq, Fin.ext_iff] at h; exact Fin.ext h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by
      simp only [GraphFVertex.c.injEq, Fin.ext_iff] at h; exact Fin.ext (by omega))]

private lemma graphF_upper {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    autonomousDominationNumber (graphF ℓ m n) ≤ ℓ + m + n := by
  refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    ((dominationNumber_graphF hℓ m n).symm ▸ (by omega)) fun S hSc hdom ↦ ?_
  refine ((graphF ℓ m n).isGuardSecureDominatingSet_coe_iff S).mpr fun v hv ↦ ?_
  let A_S := Finset.univ.filter fun i : Fin ℓ ↦ .a i ∈ S
  let B_S := Finset.univ.filter fun j : Fin m ↦ .b j ∈ S
  let C₁_S := Finset.univ.filter fun i : Fin ℓ ↦ .c ⟨i.val, by omega⟩ ∈ S
  let C₂_S := Finset.univ.filter fun r : Fin n ↦ .c ⟨ℓ + r.val, by omega⟩ ∈ S
  have hsum : A_S.card + B_S.card + C₁_S.card + C₂_S.card = ℓ + m + n :=
    (graphF_card_decomp S).symm.trans hSc
  have hA_le : A_S.card ≤ ℓ := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ)
  have hB_le : B_S.card ≤ m := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
  have hC₁_le : C₁_S.card ≤ ℓ := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin ℓ)
  have hC₂_le : C₂_S.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have hpair := graphF_dom_a hdom
  have hAC₁_inter : ℓ + 1 ≤ A_S.card + C₁_S.card →
      ∃ i₁ : Fin ℓ, .a i₁ ∈ S ∧ .c ⟨i₁.val, by omega⟩ ∈ S := fun hlt ↦ by
    have hunion : (A_S ∪ C₁_S).card ≤ ℓ := (Finset.card_le_univ _).trans_eq (Fintype.card_fin ℓ)
    have hadd := Finset.card_union_add_card_inter A_S C₁_S
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < (A_S ∩ C₁_S).card)
    obtain ⟨hA, hC⟩ := Finset.mem_inter.mp hi₁
    exact ⟨i₁, (Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hC).2⟩
  have hC₁_ge2_bc : ∀ {i₁ : Fin ℓ} {v w : GraphFVertex ℓ m n},
      2 ≤ C₁_S.card → w ∉ insert v (S.erase (.c ⟨i₁.val, by omega⟩)) →
      (∀ i' : Fin ℓ, w ≠ .a i') →
      ∃ y ∈ insert v (S.erase (.c ⟨i₁.val, by omega⟩)), (graphF ℓ m n).Adj w y := by
    intro i₁ v w hge2 hw hnota
    obtain ⟨i₂, hi₂, hi₂ne⟩ := Finset.exists_mem_ne hge2 i₁
    let c₂ : GraphFVertex ℓ m n := .c ⟨i₂.val, by omega⟩
    have hc₂mem : c₂ ∈ insert v (S.erase (.c ⟨i₁.val, by omega⟩)) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨by simp [c₂, Fin.ext_iff, Fin.val_ne_of_ne hi₂ne], (Finset.mem_filter.mp hi₂).2⟩)
    refine ⟨c₂, hc₂mem, ?_⟩
    rcases w with i' | j' | k'
    · exact absurd rfl (hnota i')
    · exact (graphF_adj_b_c j' _).mpr i₂.isLt
    · exact (graphF_adj_c_c k' _).mpr fun heq ↦ hw (heq ▸ hc₂mem)
  by_cases hC₁_empty : C₁_S = ∅
  · have hC₁_none : ∀ i : Fin ℓ, .c ⟨i.val, by omega⟩ ∉ S := fun i hi ↦ by
      have : i ∈ C₁_S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hC₁_empty] at this; exact Finset.notMem_empty i this
    have hallA : ∀ i : Fin ℓ, .a i ∈ S := fun i ↦ (hpair i).resolve_right (hC₁_none i)
    have hallB : ∀ j : Fin m, .b j ∈ S := fun j ↦ by
      by_contra hbj
      obtain ⟨u, huS, hadj⟩ := ((graphF ℓ m n).isDominatingSet_iff _).mp hdom (.b j)
        (fun h ↦ hbj (Finset.mem_coe.mp h))
      rcases u with i' | j' | k'
      · exact absurd hadj (graphF_adj_b_a j i')
      · exact absurd hadj (graphF_adj_b_b j j')
      · exact hC₁_none ⟨k'.val, (graphF_adj_b_c j k').mp hadj⟩ (Finset.mem_coe.mp huS)
    have hC₁_card : C₁_S.card = 0 := Finset.card_eq_zero.mpr hC₁_empty
    have hA_card : A_S.card = ℓ := by
      have h : A_S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hallA i⟩
      rw [h, Finset.card_univ, Fintype.card_fin]
    have hB_card : B_S.card = m := by
      have h : B_S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hallB j⟩
      rw [h, Finset.card_univ, Fintype.card_fin]
    have hC₂_univ : C₂_S = Finset.univ :=
      Finset.eq_univ_of_card C₂_S (by rw [Fintype.card_fin]; omega)
    rcases v with i | j | k
    · exact absurd (hallA i) hv
    · exact absurd (hallB j) hv
    · have hklt : k.val < ℓ := by
        by_contra hge
        have hr : (⟨k.val - ℓ, by omega⟩ : Fin n) ∈ C₂_S :=
          hC₂_univ.symm ▸ Finset.mem_univ _
        have hS := (Finset.mem_filter.mp hr).2
        have hck : (⟨ℓ + (k.val - ℓ), by omega⟩ : Fin (ℓ + n)) = k :=
          Fin.ext (by simp; omega)
        exact hv ((congrArg GraphFVertex.c hck) ▸ hS)
      let i : Fin ℓ := ⟨k.val, hklt⟩
      refine ⟨.a i, hallA i, (graphF_adj_a_c i k).mpr rfl,
        isDominatingSet_insert_erase hdom ((graphF_adj_a_c i k).mpr rfl) fun w hw hadj ↦ ?_⟩
      rcases w with i' | j' | k'
      · exact absurd hadj (graphF_adj_a_a _ _)
      · exact absurd hadj (graphF_adj_b_a _ _)
      · have hk'k : k' = k := Fin.ext ((graphF_adj_c_a k' i).mp hadj).symm
        exact absurd (hk'k ▸ Finset.mem_insert_self _ _) hw
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC₁_empty
    rcases v with i | j | k
    · have hiS : .c ⟨i.val, by omega⟩ ∈ S := (hpair i).resolve_left hv
      let u : GraphFVertex ℓ m n := .c ⟨i.val, by omega⟩
      refine ⟨u, hiS, (graphF_adj_c_a _ i).mpr rfl,
        isDominatingSet_insert_erase hdom ((graphF_adj_c_a _ i).mpr rfl) fun w hw hadj ↦ ?_⟩
      by_cases hwa : ∃ i' : Fin ℓ, w = .a i'
      · obtain ⟨i', rfl⟩ := hwa
        have hii' : i' = i := Fin.ext ((graphF_adj_a_c i' _).mp hadj)
        exact absurd (hii' ▸ Finset.mem_insert_self _ _) hw
      · push Not at hwa
        by_cases hC₁_ge2 : 2 ≤ C₁_S.card
        · exact hC₁_ge2_bc hC₁_ge2 hw hwa
        · have hC₁_pos : 1 ≤ C₁_S.card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS⟩⟩
          have hA_le1 : A_S.card ≤ ℓ - 1 := by
            have hle := Finset.card_le_card (Finset.subset_erase.mpr
              ⟨Finset.subset_univ A_S, fun h ↦ hv (Finset.mem_filter.mp h).2⟩)
            rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin] at hle
          rcases w with i' | j' | k'
          · exact absurd rfl (hwa i')
          · have hB_univ : B_S = Finset.univ :=
              Finset.eq_univ_of_card B_S (by rw [Fintype.card_fin]; omega)
            have hj'B : j' ∈ B_S := hB_univ.symm ▸ Finset.mem_univ j'
            exact absurd (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨by simp [u], (Finset.mem_filter.mp hj'B).2⟩)) hw
          · have hC₂_univ : C₂_S = Finset.univ :=
              Finset.eq_univ_of_card C₂_S (by rw [Fintype.card_fin]; omega)
            have hrC₂ : (⟨0, hn⟩ : Fin n) ∈ C₂_S := hC₂_univ.symm ▸ Finset.mem_univ _
            let c₀ : GraphFVertex ℓ m n := .c ⟨ℓ + 0, by omega⟩
            have hc0mem : c₀ ∈ insert (.a i) (S.erase u) := Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr
                ⟨by simp [u, c₀, Fin.ext_iff]; omega, (Finset.mem_filter.mp hrC₂).2⟩)
            exact ⟨c₀, hc0mem, (graphF_adj_c_c k' _).mpr fun heq ↦ hw (heq ▸ hc0mem)⟩
    · have hm : 1 ≤ m := by have := j.isLt; omega
      have hj_not_B : j ∉ B_S := fun h ↦ hv (Finset.mem_filter.mp h).2
      have hB_le1 : B_S.card ≤ m - 1 := by
        have hle :=
          Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ B_S, hj_not_B⟩)
        rwa [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin] at hle
      obtain ⟨i₁, ha₁S, hc₁S⟩ := hAC₁_inter (by omega)
      let u : GraphFVertex ℓ m n := .c ⟨i₁.val, by omega⟩
      refine ⟨u, hc₁S, (graphF_adj_c_b _ j).mpr i₁.isLt,
        isDominatingSet_insert_erase hdom ((graphF_adj_c_b _ j).mpr i₁.isLt) fun w hw hadj ↦ ?_⟩
      by_cases hwa : ∃ i' : Fin ℓ, w = .a i'
      · obtain ⟨i', rfl⟩ := hwa
        have hii' : i' = i₁ := Fin.ext ((graphF_adj_a_c i' _).mp hadj)
        exact absurd (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by simp [u], hii' ▸ ha₁S⟩)) hw
      · push Not at hwa
        by_cases hC₁_ge2 : 2 ≤ C₁_S.card
        · exact hC₁_ge2_bc hC₁_ge2 hw hwa
        · have hC₁_pos : 1 ≤ C₁_S.card :=
            Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hc₁S⟩⟩
          rcases w with i' | j' | k'
          · exact absurd rfl (hwa i')
          · have hB_compl : insert j B_S = Finset.univ := Finset.eq_univ_of_card _
              (by rw [Finset.card_insert_of_notMem hj_not_B, Fintype.card_fin]; omega)
            have hjj' : j' ≠ j := fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)
            have hj'B : j' ∈ B_S :=
              (Finset.mem_insert.mp (hB_compl.symm ▸ Finset.mem_univ j')).resolve_left hjj'
            exact absurd (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨by simp [u], (Finset.mem_filter.mp hj'B).2⟩)) hw
          · have hC₂_univ : C₂_S = Finset.univ :=
              Finset.eq_univ_of_card C₂_S (by rw [Fintype.card_fin]; omega)
            have hrC₂ : (⟨0, hn⟩ : Fin n) ∈ C₂_S := hC₂_univ.symm ▸ Finset.mem_univ _
            let c₀ : GraphFVertex ℓ m n := .c ⟨ℓ + 0, by omega⟩
            have hc0mem : c₀ ∈ insert (.b j) (S.erase u) := Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr
                ⟨by simp [u, c₀, Fin.ext_iff]; omega, (Finset.mem_filter.mp hrC₂).2⟩)
            exact ⟨c₀, hc0mem, (graphF_adj_c_c k' _).mpr fun heq ↦ hw (heq ▸ hc0mem)⟩
    · by_cases hklt : k.val < ℓ
      · let i : Fin ℓ := ⟨k.val, hklt⟩
        have haS : .a i ∈ S :=
          (hpair i).resolve_right (fun h ↦ hv ((Fin.ext rfl : ⟨i.val, _⟩ = k) ▸ h))
        refine ⟨.a i, haS, (graphF_adj_a_c i k).mpr rfl,
          isDominatingSet_insert_erase hdom ((graphF_adj_a_c i k).mpr rfl) fun w hw hadj ↦ ?_⟩
        rcases w with i' | j' | k'
        · exact absurd hadj (graphF_adj_a_a _ _)
        · exact absurd hadj (graphF_adj_b_a _ _)
        · have hk'k : k' = k := Fin.ext ((graphF_adj_c_a k' i).mp hadj).symm
          exact absurd (hk'k ▸ Finset.mem_insert_self _ _) hw
      · by_cases hC₂_ne : C₂_S.Nonempty
        · obtain ⟨r₁, hr₁⟩ := hC₂_ne
          let u : GraphFVertex ℓ m n := .c ⟨ℓ + r₁.val, by omega⟩
          have huS : u ∈ S := (Finset.mem_filter.mp hr₁).2
          have huk : u ≠ .c k := fun heq ↦ hv (heq ▸ huS)
          refine ⟨u, huS, (graphF_adj_c_c _ k).mpr (fun heq ↦ huk (congrArg _ heq)),
            isDominatingSet_insert_erase hdom ((graphF_adj_c_c _ k).mpr
              (fun heq ↦ huk (congrArg _ heq))) fun w hw hadj ↦ ?_⟩
          rcases w with i' | j' | k'
          · have h := (graphF_adj_a_c i' _).mp hadj; simp at h; omega
          · have h := (graphF_adj_b_c j' _).mp hadj; simp at h
          · exact ⟨.c k, Finset.mem_insert_self _ _,
              (graphF_adj_c_c k' k).mpr fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hC₂_ne
          have hC₂_card : C₂_S.card = 0 := Finset.card_eq_zero.mpr hC₂_ne
          obtain ⟨i₁, ha₁S, hc₁S⟩ := hAC₁_inter (by omega)
          let u : GraphFVertex ℓ m n := .c ⟨i₁.val, by omega⟩
          have huk : u ≠ .c k := by simp [u, Fin.ext_iff]; omega
          refine ⟨u, hc₁S, (graphF_adj_c_c _ k).mpr (fun heq ↦ huk (congrArg _ heq)),
            isDominatingSet_insert_erase hdom ((graphF_adj_c_c _ k).mpr
              (fun heq ↦ huk (congrArg _ heq))) fun w hw hadj ↦ ?_⟩
          by_cases hwa : ∃ i' : Fin ℓ, w = .a i'
          · obtain ⟨i', rfl⟩ := hwa
            have hii' : i' = i₁ := Fin.ext ((graphF_adj_a_c i' _).mp hadj)
            exact absurd (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨by simp [u], hii' ▸ ha₁S⟩)) hw
          · push Not at hwa
            by_cases hC₁_ge2 : 2 ≤ C₁_S.card
            · exact hC₁_ge2_bc hC₁_ge2 hw hwa
            · have hC₁_pos : 1 ≤ C₁_S.card :=
                Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hc₁S⟩⟩
              rcases w with i' | j' | k'
              · exact absurd rfl (hwa i')
              · have hB_univ : B_S = Finset.univ :=
                  Finset.eq_univ_of_card B_S (by rw [Fintype.card_fin]; omega)
                have hj'B : j' ∈ B_S := hB_univ.symm ▸ Finset.mem_univ j'
                exact absurd (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨by simp [u], (Finset.mem_filter.mp hj'B).2⟩)) hw
              · exact ⟨.c k, Finset.mem_insert_self _ _,
                  (graphF_adj_c_c k' k).mpr fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)⟩

private lemma graphF_lower {ℓ m n : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ℓ + m + n ≤ autonomousDominationNumber (graphF ℓ m n) := by
  rw [le_autonomousDominationNumber_iff]
  intro S hSc hS
  let I : Finset (GraphFVertex ℓ m n) :=
    Finset.univ.image GraphFVertex.a ∪ Finset.univ.image GraphFVertex.b ∪ {.c ⟨ℓ, by omega⟩}
  have hI_indep : (graphF ℓ m n).IsIndepSet (I : Set (GraphFVertex ℓ m n)) := by
    intro u hu v hv hne
    simp only [I, Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hu hv
    rcases hu with (⟨i, rfl⟩ | ⟨j, rfl⟩) | rfl <;>
      rcases hv with (⟨i', rfl⟩ | ⟨j', rfl⟩) | rfl <;>
      first | exact absurd rfl hne | (simp; done) | (simp; omega)
  have hI_dom : (graphF ℓ m n).IsDominatingSet (I : Set (GraphFVertex ℓ m n)) :=
    isDominatingSet_graphF_of (fun _ ↦ Or.inl (by simp [I]))
      (Or.inl fun _ ↦ by simp [I]) ⟨⟨ℓ, by omega⟩, by simp [I]⟩
  have hcompl : ((graphF ℓ m n).induce (I : Set (GraphFVertex ℓ m n))ᶜ).Preconnected := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : u ∉ I := fun h ↦ hu (Finset.mem_coe.mpr h)
    have hv' : v ∉ I := fun h ↦ hv (Finset.mem_coe.mpr h)
    rcases u with i | j | k
    · exact absurd (by simp [I]) hu'
    · exact absurd (by simp [I]) hu'
    · rcases v with i' | j' | k'
      · exact absurd (by simp [I]) hv'
      · exact absurd (by simp [I]) hv'
      · by_cases hkk' : k = k'
        · subst hkk'; exact Reachable.refl _
        · exact Adj.reachable (G := (graphF ℓ m n).induce _) (by simp [hkk'])
  have hdisj1 : Disjoint (Finset.univ.image GraphFVertex.a : Finset (GraphFVertex ℓ m n))
      (Finset.univ.image GraphFVertex.b) := Finset.disjoint_left.mpr fun x ha hb ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hj⟩ := Finset.mem_image.mp hb; cases hj
  have hdisj2 : Disjoint (Finset.univ.image GraphFVertex.a ∪ Finset.univ.image GraphFVertex.b :
      Finset (GraphFVertex ℓ m n)) {.c ⟨ℓ, by omega⟩} := Finset.disjoint_right.mpr fun x hx ↦ by
    rw [Finset.mem_singleton] at hx; subst hx; simp
  have hIc : I.card = ℓ + m + 1 := by
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
      Finset.card_singleton]
  have hle_S : ℓ + m + 1 ≤ S.card :=
    hIc ▸ hI_indep.card_le_eternalDominationNumber.trans
      (eternalDominationNumber_le_autonomousDominationNumber (graphF ℓ m n)) |>.trans
      (autonomousDominationNumber_le_of_isAutonomousDominatingSet hS)
  have hn2 : 2 ≤ n := by omega
  let t : ℕ := S.card - (ℓ + m + 1)
  have ht_lt : t + 1 < n := by omega
  let C_range : Finset (GraphFVertex ℓ m n) :=
    (Finset.univ : Finset (Fin (t + 1))).image fun s ↦ .c ⟨ℓ + s.1, by omega⟩
  let M (r : ℕ) : Finset (GraphFVertex ℓ m n) :=
    ((Finset.univ.filter fun i : Fin ℓ ↦ i.val = 0 ∨ r ≤ i.val).image GraphFVertex.a) ∪
    ((Finset.univ.filter fun i : Fin ℓ ↦ 1 ≤ i.val ∧ i.val < r).image
      fun i ↦ .c ⟨i.val, by omega⟩) ∪
    (Finset.univ.image GraphFVertex.b) ∪ C_range
  have hMa : ∀ r i, .a i ∈ M r ↔ i.val = 0 ∨ r ≤ i.val := fun r i ↦ by simp [M, C_range]
  have hMb : ∀ r j, .b j ∈ M r := fun r j ↦ by simp [M]
  have hMc : ∀ r k, .c k ∈ M r ↔
      (1 ≤ k.val ∧ k.val < r ∧ k.val < ℓ) ∨ (ℓ ≤ k.val ∧ k.val ≤ ℓ + t) := fun r k ↦ by
    simp only [M, C_range, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (((⟨_, _, h⟩ | ⟨i, ⟨hi1, hi2⟩, h⟩) | ⟨_, h⟩) | ⟨s, h⟩)
      · cases h
      · simp only [GraphFVertex.c.injEq, Fin.ext_iff] at h
        exact Or.inl ⟨h ▸ hi1, h ▸ hi2, h ▸ i.isLt⟩
      · cases h
      · simp only [GraphFVertex.c.injEq, Fin.ext_iff] at h; exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨hk1, hkr, hkℓ⟩ | ⟨hkℓ, hkt⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨⟨k.val, hkℓ⟩, ⟨hk1, hkr⟩, rfl⟩))
      · exact Or.inr ⟨⟨k.val - ℓ, by omega⟩, by simp [Fin.ext_iff]; omega⟩
  have hM1_eq : M 1 = Finset.univ.image GraphFVertex.a ∪ Finset.univ.image GraphFVertex.b ∪
      C_range := by
    ext x; rcases x with i | j | k
    · simp [hMa]; omega
    · simp [hMb]
    · simp only [hMc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, C_range]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
        · omega
        · exact Or.inr ⟨⟨k.val - ℓ, by omega⟩, by simp [Fin.ext_iff]; omega⟩
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨s, h⟩)
        · cases h
        · cases h
        · simp only [GraphFVertex.c.injEq, Fin.ext_iff] at h; exact Or.inr ⟨by omega, by omega⟩
  have hIM1 : I ⊆ M 1 := fun x hx ↦ by
    rw [hM1_eq]; simp only [I, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩)
  have hdisj_C : Disjoint (Finset.univ.image GraphFVertex.a ∪ Finset.univ.image GraphFVertex.b :
      Finset (GraphFVertex ℓ m n)) C_range := Finset.disjoint_right.mpr fun x hx ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; simp
  have hM1_card : (M 1).card = S.card := by
    rw [hM1_eq, Finset.card_union_of_disjoint hdisj_C, Finset.card_union_of_disjoint hdisj1,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by
        simp only [GraphFVertex.c.injEq, Fin.ext_iff] at h; exact Fin.ext (by omega)),
      Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    omega
  have hM_dom :
      ∀ r : ℕ, 1 ≤ r → (graphF ℓ m n).IsDominatingSet (M r : Set (GraphFVertex ℓ m n)) :=
    fun r _ ↦ isDominatingSet_graphF_of
      (fun i ↦ by
        by_cases hi : i.val = 0 ∨ r ≤ i.val
        · exact Or.inl ((hMa r i).mpr hi)
        · exact Or.inr ((hMc r _).mpr (Or.inl ⟨by simp; omega, by simp; omega, by simp⟩)))
      (Or.inl (hMb r)) ⟨⟨ℓ, by omega⟩, (hMc r _).mpr (Or.inr ⟨by simp, by simp⟩)⟩
  have hM1_aut := hS.of_reflTransGen
    (hS.reflTransGen_of_superset_isIndepSet hI_indep hI_dom hcompl hIM1 hM1_card.symm)
  have hM_aut : ∀ r : ℕ, 1 ≤ r → r ≤ ℓ →
      IsAutonomousDominatingSet (graphF ℓ m n) (M r : Set (GraphFVertex ℓ m n)) := by
    intro r hr1 hrℓ
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; exact hM1_aut
      · have hr_ge1 : 1 ≤ r := by omega
        have haut_r := ih hr_ge1 (by omega)
        have har : .a ⟨r, by omega⟩ ∈ M r := (hMa r _).mpr (Or.inr (by simp))
        have hcr : .c ⟨r, by omega⟩ ∉ M r := by rw [hMc]; simp; omega
        have heq_step :
            M (r + 1) = insert (.c ⟨r, by omega⟩) ((M r).erase (.a ⟨r, by omega⟩)) := by
          ext x; rcases x with i | j | k
          · simp [hMa, Fin.ext_iff]; omega
          · simp [hMb]
          · simp [hMc, Fin.ext_iff]; omega
        exact of_adjDom_step haut_r (hM_dom r hr_ge1) (hM_dom (r + 1) (by omega))
          har hcr ((graphF_adj_a_c _ _).mpr rfl) heq_step
  have hMℓ_aut := hM_aut ℓ (by omega) le_rfl
  let M_mid := insert (.c ⟨0, by omega⟩) ((M ℓ).erase (.b ⟨0, hm⟩))
  have hb0Mℓ : .b ⟨0, hm⟩ ∈ M ℓ := hMb ℓ _
  have hc0Mℓ : .c ⟨0, by omega⟩ ∉ M ℓ := by rw [hMc]; simp; omega
  have hM_mid_dom : (graphF ℓ m n).IsDominatingSet (M_mid : Set (GraphFVertex ℓ m n)) := by
    refine isDominatingSet_graphF_of (fun i ↦ ?_)
      (Or.inr ⟨⟨0, by omega⟩, by simp; omega, Finset.mem_insert_self _ _⟩)
      ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _⟩
    rcases graphF_dom_a (hM_dom ℓ (by omega)) i with h | h
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, h⟩))
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, h⟩))
  have hM_mid_aut := of_adjDom_step hMℓ_aut (hM_dom ℓ (by omega)) hM_mid_dom
    hb0Mℓ hc0Mℓ ((graphF_adj_b_c _ _).mpr (by simp; omega)) rfl
  let S_fail := insert (.c ⟨ℓ + n - 1, by omega⟩) (M_mid.erase (.c ⟨0, by omega⟩))
  have hcf_not_mid : .c ⟨ℓ + n - 1, by omega⟩ ∉ M_mid := by
    simp only [M_mid, Finset.mem_insert, Finset.mem_erase, GraphFVertex.c.injEq, Fin.ext_iff, hMc]
    omega
  have hc1_fail : .c ⟨1, by omega⟩ ∈ S_fail :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp,
        (hMc ℓ _).mpr (Or.inl ⟨by simp, by simp; omega, by simp; omega⟩)⟩)⟩)
  have hS_fail_dom : (graphF ℓ m n).IsDominatingSet (S_fail : Set (GraphFVertex ℓ m n)) := by
    refine isDominatingSet_graphF_of (fun i ↦ ?_)
      (Or.inr ⟨⟨1, by omega⟩, by simp; omega, hc1_fail⟩) ⟨⟨1, by omega⟩, hc1_fail⟩
    by_cases hi0 : i.val = 0
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, (hMa ℓ i).mpr (Or.inl hi0)⟩)⟩))
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨by simp [Fin.ext_iff]; omega, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp,
          (hMc ℓ _).mpr (Or.inl ⟨by simp; omega, by simp, by simp⟩)⟩)⟩))
  have hS_fail_aut := of_adjDom_step hM_mid_aut hM_mid_dom hS_fail_dom
    (Finset.mem_insert_self _ _) hcf_not_mid
    ((graphF_adj_c_c _ _).mpr (by simp [Fin.ext_iff]; omega)) rfl
  have hb0_fail : .b ⟨0, hm⟩ ∉ S_fail := by simp [S_fail, M_mid]
  obtain ⟨u, huS, hadj, hdom'⟩ :=
    ((graphF ℓ m n).isGuardSecureDominatingSet_coe_iff S_fail).mp
      hS_fail_aut.isSecureDominatingSet (.b ⟨0, hm⟩) hb0_fail
  rcases u with i | j | k
  · exact absurd hadj (graphF_adj_a_b i _)
  · exact absurd hadj (graphF_adj_b_b _ _)
  · have hkℓ := (graphF_adj_c_b k ⟨0, hm⟩).mp hadj
    have hk0' : k ≠ ⟨0, by omega⟩ := fun h0 ↦ by
      rw [h0] at huS
      rcases Finset.mem_insert.mp huS with h | h
      · simp only [GraphFVertex.c.injEq, Fin.ext_iff] at h; omega
      · exact (Finset.notMem_erase _ _) h
    have hk0 : k.val ≠ 0 := fun h0 ↦ hk0' (Fin.ext h0)
    let i : Fin ℓ := ⟨k.val, hkℓ⟩
    have hai_not : .a i ∉ insert (.b ⟨0, hm⟩) (S_fail.erase (.c k)) := by
      simp only [S_fail, M_mid, Finset.mem_insert, Finset.mem_erase, hMa]
      rintro (h | ⟨_, h | ⟨_, h | ⟨_, h | h⟩⟩⟩)
      · cases h
      · cases h
      · cases h
      · simp [i] at h; omega
      · simp [i] at h; omega
    obtain ⟨w, hw, hadjw⟩ := ((graphF ℓ m n).isDominatingSet_iff _).mp hdom' (.a i)
      (fun h ↦ hai_not (Finset.mem_coe.mp h))
    rcases w with i' | j' | k'
    · exact absurd hadjw (graphF_adj_a_a i i')
    · exact absurd hadjw (graphF_adj_a_b i j')
    · have hk'k : k' = k := Fin.ext ((graphF_adj_a_c i k').mp hadjw).symm
      have hw' := Finset.mem_coe.mp hw
      rw [hk'k] at hw'
      simp only [Finset.mem_insert, Finset.mem_erase] at hw'
      rcases hw' with h | ⟨h, _⟩
      · cases h
      · exact h rfl

/-- For `2 ≤ ℓ`, `1 ≤ m`, and `1 ≤ n`, `autonomousDominationNumber (graphF ℓ m n) = ℓ + m + n`. -/
theorem autonomousDominationNumber_graphF {ℓ m n : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    autonomousDominationNumber (graphF ℓ m n) = ℓ + m + n :=
  le_antisymm (graphF_upper (by omega) hn) (graphF_lower hℓ hm hn)

/-- Boundary witness: at `ℓ = 1, m = 1, n = 2`,
`autonomousDominationNumber (graphF 1 1 2) = 3 ≠ 4`. -/
theorem autonomousDominationNumber_graphF_one_one_two :
    autonomousDominationNumber (graphF 1 1 2) = 3 := by
  refine le_antisymm ?_ ?_
  · let ℱ : Set (Set (GraphFVertex 1 1 2)) := {T | (graphF 1 1 2).IsDominatingSet T ∧
      ∃ S : Finset (GraphFVertex 1 1 2), (S : Set _) = T ∧ S.card = 3 ∧ (.a 0 ∈ S ∨ .b 0 ∈ S)}
    let S₀ : Finset (GraphFVertex 1 1 2) := {.a 0, .b 0, .c 0}
    have hS₀_card : S₀.card = 3 := by decide
    have hS₀_dom : (graphF 1 1 2).IsDominatingSet (S₀ : Set (GraphFVertex 1 1 2)) := by decide
    have hclosed_fin : ∀ S ∈ (Finset.univ : Finset (GraphFVertex 1 1 2)).powersetCard 3,
        (graphF 1 1 2).IsDominatingSet (S : Set _) → (.a 0 ∈ S ∨ .b 0 ∈ S) →
        ∀ u ∈ S, ∀ v ∉ S, (graphF 1 1 2).Adj u v →
        (graphF 1 1 2).IsDominatingSet ((insert v (S.erase u) : Finset _) : Set _) →
        .a 0 ∈ insert v (S.erase u) ∨ .b 0 ∈ insert v (S.erase u) := by decide
    have hsec_fin : ∀ S ∈ (Finset.univ : Finset (GraphFVertex 1 1 2)).powersetCard 3,
        (graphF 1 1 2).IsDominatingSet (S : Set _) → (.a 0 ∈ S ∨ .b 0 ∈ S) →
        (graphF 1 1 2).IsGuardSecureDominatingSet (S : Set _) := by decide
    have hclosed : ∀ S : Finset (GraphFVertex 1 1 2), (graphF 1 1 2).IsDominatingSet (S : Set _) →
        S.card = 3 → (.a 0 ∈ S ∨ .b 0 ∈ S) →
        ∀ T', (graphF 1 1 2).AdjacentDominatingSets (S : Set _) T' → T' ∈ ℱ := by
      intro S hdom hSc hab T' hadj
      obtain ⟨A, rfl, hAc⟩ := exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets
        (Relation.ReflTransGen.single hadj)
      obtain ⟨u, huS, v, hvS, hadjuv, hAeq⟩ :=
        ((graphF 1 1 2).adjacentSets_coe_iff S A).mp hadj.adjacentSets
      refine ⟨hadj.isDominatingSet_right, A, rfl, hAc.trans hSc, ?_⟩
      exact hAeq ▸ hclosed_fin S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩)
        hdom hab u huS v hvS hadjuv (hAeq ▸ hadj.isDominatingSet_right)
    have hℱ : IsAutonomousDominatingFamily (graphF 1 1 2) ℱ := by
      refine (isAutonomousDominatingFamily_iff (graphF 1 1 2) ℱ).mpr
        ⟨⟨(S₀ : Set _), hS₀_dom, S₀, rfl, hS₀_card, Or.inl (by simp [S₀])⟩,
          fun _ hT ↦ hT.1, ?_, ?_⟩
      · rintro _ ⟨hdom, S, rfl, hSc, hab⟩ v hv
        have hsec := hsec_fin S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩) hdom hab
        obtain ⟨_, hstep⟩ := ((graphF 1 1 2).isGuardSecureDominatingSet_iff (S : Set _)).mp hsec
        obtain ⟨T', hadj, hvT'⟩ := hstep v hv
        exact ⟨T', hclosed S hdom hSc hab T' hadj, hadj, hvT'⟩
      · rintro _ ⟨hdom, S, rfl, hSc, hab⟩ T' hadj
        exact hclosed S hdom hSc hab T' hadj
    exact (autonomousDominationNumber_le_of_isAutonomousDominatingSet
      ((isAutonomousDominatingSet_iff (graphF 1 1 2) _).mpr
        ⟨ℱ, hℱ, hS₀_dom, S₀, rfl, hS₀_card, Or.inl (by simp [S₀])⟩)).trans_eq hS₀_card
  · let I : Finset (GraphFVertex 1 1 2) := {.a 0, .b 0, .c 1}
    have hI : (graphF 1 1 2).IsIndepSet (I : Set (GraphFVertex 1 1 2)) :=
      isIndepSet_triple_of (by simp) (by simp) (by simp)
    have hIc : I.card = 3 := by decide
    exact hIc ▸ card_le_autonomousDominationNumber_of_isIndepSet hI

/-- Boundary witness: at `ℓ = 2, m = 0, n = 2`,
`autonomousDominationNumber (graphF 2 0 2) = 3 ≠ 4`. -/
theorem autonomousDominationNumber_graphF_two_zero_two :
    autonomousDominationNumber (graphF 2 0 2) = 3 := by
  refine le_antisymm ?_ ?_
  · refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet
      ((dominationNumber_graphF (by omega : 1 ≤ 2) 0 2).symm ▸ (by omega)) fun S hSc hdom ↦ ?_
    have hall : ∀ S ∈ (Finset.univ : Finset (GraphFVertex 2 0 2)).powersetCard 3,
        (graphF 2 0 2).IsDominatingSet (S : Set _) →
        (graphF 2 0 2).IsGuardSecureDominatingSet (S : Set _) := by decide
    exact hall S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩) hdom
  · let I : Finset (GraphFVertex 2 0 2) := {.a 0, .a 1, .c 2}
    have hI : (graphF 2 0 2).IsIndepSet (I : Set (GraphFVertex 2 0 2)) :=
      isIndepSet_triple_of (by simp) (by simp) (by simp)
    have hIc : I.card = 3 := by decide
    exact hIc ▸ card_le_autonomousDominationNumber_of_isIndepSet hI

/-- Boundary witness: at `ℓ = 2, m = 1, n = 0`,
`(graphF 2 1 0).eternalDominationNumber = 3 ≠ 4`. -/
theorem eternalDominationNumber_graphF_two_one_zero :
    (graphF 2 1 0).eternalDominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · let C : Fin 3 → Set (GraphFVertex 2 1 0)
      | 0 => {.a 0, .c 0}
      | 1 => {.a 1, .c 1}
      | 2 => {.b 0}
    have hcov : (⋃ s, C s) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rcases x with i | j | k
      · fin_cases i
        · exact Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩
        · exact Set.mem_iUnion.mpr ⟨1, Or.inl rfl⟩
      · fin_cases j; exact Set.mem_iUnion.mpr ⟨2, rfl⟩
      · fin_cases k
        · exact Set.mem_iUnion.mpr ⟨0, Or.inr rfl⟩
        · exact Set.mem_iUnion.mpr ⟨1, Or.inr rfl⟩
    have hclique : ∀ s, (graphF 2 1 0).IsClique (C s) := fun s u hu v hv hne ↦ by
      fin_cases s <;> simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv <;>
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl hne | simp
    exact ((graphF 2 1 0).eternalDominationNumber_le_of_clique_cover hcov hclique).trans_eq
      (Fintype.card_fin 3)
  · let I : Finset (GraphFVertex 2 1 0) := {.a 0, .a 1, .b 0}
    have hI : (graphF 2 1 0).IsIndepSet (I : Set (GraphFVertex 2 1 0)) :=
      isIndepSet_triple_of (by simp) (by simp) (by simp)
    have hIc : I.card = 3 := by decide
    exact hIc ▸ hI.card_le_eternalDominationNumber

end GraphF

end Papers.arxiv_2109_06779
