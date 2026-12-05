module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.BipartiteGirthEight

/-!
# Non-Existence of Small Triangle-Free Symmetric Configurations (`v ≤ 14` and `v = 16`)

Formalization in Lean under standard Lean axioms of the two small-order impossibility theorems
needed for the characterization of triangle-free symmetric configurations $v_3$ in Section 2 of
Erskine, Griggs, and Širáň, *"Fragments in symmetric configurations with block size 3"*
(`arXiv:2108.06795v1`, `arXiv:2108.06795`):

1. **Moore bound for cubic graphs of girth at least `8`** (`v ≤ 14` impossibility): every finite
   nonempty `3`-regular graph of extended girth at least `8` has at least `30` vertices, so every
   nonempty finite triangle-free symmetric configuration $v_3$ satisfies `15 ≤ v`.
2. **Non-existence of triangle-free symmetric configurations $16_3$** (`v = 16` / order-`32`
   impossibility): proved from first principles under standard Lean axioms via the unique
   non-secant anti-automorphism (`Far` polarity) of a hypothetical triangle-free $16_3$, its
   fixed-point-free `3`-regular `{C₃, C₄, C₆}`-free polarity graph on `16` points, Moore-bound
   existence of an embedded `5`-cycle, and double counting around the `5`-cycle.

## Main declarations

- `Papers.arxiv_2108_06795.twentyTwo_le_card_of_isRegularOfDegree_three_seven_le_egirth`:
  any finite nonempty `3`-regular simple graph of extended girth `≥ 7` has at least `22` vertices.
- `Papers.arxiv_2108_06795.thirty_le_card_of_isRegularOfDegree_three_eight_le_egirth`:
  any finite nonempty `3`-regular simple graph of extended girth `≥ 8` has at least `30` vertices.
- `Papers.arxiv_2108_06795.fifteen_le_card_points_of_hasNoTriangles`:
  any finite nonempty partial linear `3`-symmetric configuration with no triangles has at least
  `15` points (`15 ≤ v`).
- `Papers.arxiv_2108_06795.card_points_ne_sixteen_of_hasNoTriangles`:
  no finite partial linear `3`-symmetric configuration on `16` points is triangle-free (`v ≠ 16`).
- `Papers.arxiv_2108_06795.not_exists_cubic_bipartite_eight_le_egirth_card_32`:
  no finite `3`-regular bipartite graph of extended girth `≥ 8` has order `32`.

## Source correspondence

- `Fragments.tex` (`arXiv:2108.06795v1`), Section
  ``, first paragraph of the proof of ``:
  minimum order `30` of cubic graphs of girth `8` (ruling out $v \leq 14$) and non-existence of
  cubic bipartite graphs of order `32` and girth `8` (ruling out $v = 16$).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

/-! ### Part A: Moore bounds for cubic graphs of girth at least `7` and `8` -/

section MooreBounds

private lemma no_short_cycle_of_ne_paths {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hg : (k : ℕ∞) ≤ G.egirth) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : p.length + q.length < k) (hq_path : q.IsPath) : p = q := by
  by_contra hne
  obtain ⟨_, _, _, cyc, hcyc, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq_path hne
  have hge : k ≤ cyc.length :=
    Nat.cast_le.mp ((hg.trans hcyc.egirth_le_length : ((k : ℕ) : ℕ∞) ≤ (cyc.length : ℕ∞)))
  omega

private lemma card_erase_of_adj_three {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) {x y : V} (hxy : G.Adj x y) :
    ∀ [DecidableEq V], ((G.neighborFinset x).erase y).card = 2 := by
  intro _
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
    G.card_neighborFinset_eq_degree, hreg x]

private lemma false_of_paths_ne_len {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hg : (k : ℕ∞) ≤ G.egirth) {u z : V} {p₁ p₂ : G.Walk u z}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hlt : p₁.length + p₂.length < k)
    (hne : p₁.length ≠ p₂.length) : False :=
  hne (congrArg SimpleGraph.Walk.length (no_short_cycle_of_ne_paths hg hp₁ hlt hp₂))

/-- Every finite nonempty `3`-regular simple graph of extended girth at least `7` has at least
`22` vertices (`1 + 3 + 6 + 12 = 22`). -/
theorem twentyTwo_le_card_of_isRegularOfDegree_three_seven_le_egirth {V : Type*}
    {G : SimpleGraph V} [Fintype V] [G.LocallyFinite] [Nonempty V]
    (hreg : G.IsRegularOfDegree 3) (hg : 7 ≤ G.egirth) :
    22 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let S₀ : Finset V := {v₀}
  let S₁ : Finset V := G.neighborFinset v₀
  let F₁ : V → Finset V := fun x ↦ (G.neighborFinset x).erase v₀
  let S₂ : Finset V := S₁.biUnion F₁
  have hS₁_card : S₁.card = 3 := (G.card_neighborFinset_eq_degree v₀).trans (hreg v₀)
  have hF₁_disj : (S₁ : Set V).PairwiseDisjoint F₁ := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨hzv₀, hx₁z⟩ := Finset.mem_erase.mp hz₁
    obtain ⟨_, hx₂z⟩ := Finset.mem_erase.mp hz₂
    have hv₀x₁ : G.Adj v₀ x₁ := (G.mem_neighborFinset v₀ x₁).mp (Finset.mem_coe.mp hx₁)
    have hv₀x₂ : G.Adj v₀ x₂ := (G.mem_neighborFinset v₀ x₂).mp (Finset.mem_coe.mp hx₂)
    rw [G.mem_neighborFinset] at hx₁z hx₂z
    let p₁ : G.Walk v₀ z := .cons hv₀x₁ (.cons hx₁z .nil)
    let p₂ : G.Walk v₀ z := .cons hv₀x₂ (.cons hx₂z .nil)
    have hp₁ : p₁.IsPath := by
      simp [p₁, SimpleGraph.Walk.isPath_def, G.ne_of_adj hv₀x₁, G.ne_of_adj hx₁z, Ne.symm hzv₀]
    have hp₂ : p₂.IsPath := by
      simp [p₂, SimpleGraph.Walk.isPath_def, G.ne_of_adj hv₀x₂, G.ne_of_adj hx₂z, Ne.symm hzv₀]
    have heq := no_short_cycle_of_ne_paths (k := 7) hg hp₁ (by simp [p₁, p₂]) hp₂
    exact hne (congrArg SimpleGraph.Walk.snd heq)
  have hS₂_card : S₂.card = 6 := by
    change (S₁.biUnion F₁).card = 6
    rw [Finset.card_biUnion hF₁_disj,
      show ∑ x ∈ S₁, (F₁ x).card = ∑ _x ∈ S₁, 2 from Finset.sum_congr rfl fun x hx ↦
        card_erase_of_adj_three hreg ((G.mem_neighborFinset v₀ x).mp hx).symm,
      Finset.sum_const, hS₁_card, smul_eq_mul]
  have hex_parent : ∀ y ∈ S₂, ∃ x ∈ S₁, y ∈ F₁ x := fun y hy ↦ Finset.mem_biUnion.mp hy
  let par : V → V := fun y ↦ if hy : y ∈ S₂ then (hex_parent y hy).choose else v₀
  have hpar_spec : ∀ {y : V} (hy : y ∈ S₂), par y ∈ S₁ ∧ y ∈ F₁ (par y) := by
    intro y hy
    have hpar_eq : par y = (hex_parent y hy).choose := by simp [par, hy]
    rw [hpar_eq]
    exact (hex_parent y hy).choose_spec
  let F₂ : V → Finset V := fun y ↦ (G.neighborFinset y).erase (par y)
  let S₃ : Finset V := S₂.biUnion F₂
  have path_S₁ : ∀ {x : V}, x ∈ S₁ → ∃ p : G.Walk v₀ x, p.IsPath ∧ p.length = 1 := by
    intro x hx
    have hadj : G.Adj v₀ x := (G.mem_neighborFinset v₀ x).mp hx
    exact ⟨.cons hadj .nil, by simp [SimpleGraph.Walk.isPath_def, G.ne_of_adj hadj], rfl⟩
  have path_S₂ : ∀ {y : V}, y ∈ S₂ →
      ∃ p : G.Walk v₀ y, p.IsPath ∧ p.length = 2 ∧ p.getVert 1 = par y := by
    intro y hy
    obtain ⟨hxS₁, hyF₁⟩ := hpar_spec hy
    obtain ⟨hyv₀, hxy⟩ := Finset.mem_erase.mp hyF₁
    have hv₀x : G.Adj v₀ (par y) := (G.mem_neighborFinset v₀ (par y)).mp hxS₁
    rw [G.mem_neighborFinset] at hxy
    refine ⟨.cons hv₀x (.cons hxy .nil), ?_, rfl, rfl⟩
    simp [SimpleGraph.Walk.isPath_def, G.ne_of_adj hv₀x, G.ne_of_adj hxy, Ne.symm hyv₀]
  have path_S₃_step : ∀ {y : V} (hy : y ∈ S₂) {z : V} (hz : z ∈ F₂ y),
      ∃ p : G.Walk v₀ z, p.IsPath ∧ p.length = 3 ∧ p.getVert 2 = y := by
    intro y hy z hz
    obtain ⟨hxS₁, hyF₁⟩ := hpar_spec hy
    obtain ⟨hyv₀, hxy⟩ := Finset.mem_erase.mp hyF₁
    obtain ⟨hzpar, hyz⟩ := Finset.mem_erase.mp hz
    have hv₀x : G.Adj v₀ (par y) := (G.mem_neighborFinset v₀ (par y)).mp hxS₁
    rw [G.mem_neighborFinset] at hxy hyz
    have hzv₀ : z ≠ v₀ := by
      intro hzeq
      subst z
      let c₃ : G.Walk v₀ v₀ := .cons hv₀x (.cons hxy (.cons hyz .nil))
      have hc₃ : c₃.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simp [c₃, SimpleGraph.Walk.isPath_def, G.ne_of_adj hxy, hyv₀, (G.ne_of_adj hv₀x).symm],
         by simp [c₃]⟩
      exact absurd (Nat.cast_le.mp (hg.trans hc₃.egirth_le_length : (7 : ℕ∞) ≤ 3)) (by decide)
    refine ⟨.cons hv₀x (.cons hxy (.cons hyz .nil)), ?_, rfl, rfl⟩
    simp [SimpleGraph.Walk.isPath_def, G.ne_of_adj hv₀x, G.ne_of_adj hxy, G.ne_of_adj hyz,
      Ne.symm hyv₀, Ne.symm hzv₀, Ne.symm hzpar]
  have hF₂_disj : (S₂ : Set V).PairwiseDisjoint F₂ := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨p₁, hp₁, hl₁, hg₁⟩ := path_S₃_step hy₁ hz₁
    obtain ⟨p₂, hp₂, hl₂, hg₂⟩ := path_S₃_step hy₂ hz₂
    have heq := no_short_cycle_of_ne_paths (k := 7) hg hp₁ (by omega) hp₂
    exact hne (hg₁.symm.trans ((congrArg (fun w ↦ w.getVert 2) heq).trans hg₂))
  have hS₃_card : S₃.card = 12 := by
    change (S₂.biUnion F₂).card = 12
    rw [Finset.card_biUnion hF₂_disj,
      show ∑ y ∈ S₂, (F₂ y).card = ∑ _y ∈ S₂, 2 from Finset.sum_congr rfl fun y hy ↦ by
        have hadj := (G.mem_neighborFinset (par y) y).mp (Finset.mem_erase.mp (hpar_spec hy).2).2
        exact card_erase_of_adj_three hreg hadj.symm,
      Finset.sum_const, hS₂_card, smul_eq_mul]
  have hdisj01 : Disjoint S₀ S₁ :=
    Finset.disjoint_singleton_left.mpr (G.notMem_neighborFinset_self v₀)
  have hdisj02 : Disjoint S₀ S₂ := Finset.disjoint_singleton_left.mpr fun h ↦ by
    obtain ⟨p, hp, hl, _⟩ := path_S₂ h
    exact false_of_paths_ne_len hg SimpleGraph.Walk.IsPath.nil hp (by simp [hl]) (by simp [hl])
  have hdisj03 : Disjoint S₀ S₃ := Finset.disjoint_singleton_left.mpr fun h ↦ by
    obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, hp, hl, _⟩ := path_S₃_step hy hz
    exact false_of_paths_ne_len hg SimpleGraph.Walk.IsPath.nil hp (by simp [hl]) (by simp [hl])
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨p₁, hp₁, hl₁⟩ := path_S₁ hz₁; obtain ⟨p₂, hp₂, hl₂, _⟩ := path_S₂ hz₂
    exact false_of_paths_ne_len (k := 7) hg hp₁ hp₂ (by omega) (by omega)
  have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun z hz₁ hz₃ ↦ by
    obtain ⟨p₁, hp₁, hl₁⟩ := path_S₁ hz₁; obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz₃
    obtain ⟨p₂, hp₂, hl₂, _⟩ := path_S₃_step hy hz
    exact false_of_paths_ne_len (k := 7) hg hp₁ hp₂ (by omega) (by omega)
  have hdisj23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun z hz₂ hz₃ ↦ by
    obtain ⟨p₁, hp₁, hl₁, _⟩ := path_S₂ hz₂; obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz₃
    obtain ⟨p₂, hp₂, hl₂, _⟩ := path_S₃_step hy hz
    exact false_of_paths_ne_len (k := 7) hg hp₁ hp₂ (by omega) (by omega)
  have hcard_union : ((S₀ ∪ S₁) ∪ (S₂ ∪ S₃)).card = 22 := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj01,
      Finset.card_union_of_disjoint hdisj23, Finset.card_singleton, hS₁_card, hS₂_card, hS₃_card]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj02, hdisj03⟩,
       Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩⟩
  calc 22 = ((S₀ ∪ S₁) ∪ (S₂ ∪ S₃)).card := hcard_union.symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

private lemma half_tree_fifteen {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) (hg : 8 ≤ G.egirth)
    {u w : V} (huw : G.Adj u w) :
    ∃ S : Set V, S.ncard = 15 ∧ ∀ z ∈ S,
      ∃ p : G.Walk u z, p.IsPath ∧ p.length ≤ 3 ∧ s(u, w) ∉ p.edges := by
  classical
  let S₀ : Finset V := {u}
  let S₁ : Finset V := (G.neighborFinset u).erase w
  let F₁ : V → Finset V := fun x ↦ (G.neighborFinset x).erase u
  let S₂ : Finset V := S₁.biUnion F₁
  have hS₁_card : S₁.card = 2 := card_erase_of_adj_three hreg huw
  have hF₁_disj : (S₁ : Set V).PairwiseDisjoint F₁ := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    have hadj₁ : G.Adj u x₁ :=
      (G.mem_neighborFinset u x₁).mp (Finset.mem_erase.mp (Finset.mem_coe.mp hx₁)).2
    have hadj₂ : G.Adj u x₂ :=
      (G.mem_neighborFinset u x₂).mp (Finset.mem_erase.mp (Finset.mem_coe.mp hx₂)).2
    obtain ⟨hzu, hx₁z⟩ := Finset.mem_erase.mp hz₁
    obtain ⟨_, hx₂z⟩ := Finset.mem_erase.mp hz₂
    rw [G.mem_neighborFinset] at hx₁z hx₂z
    let p₁ : G.Walk u z := .cons hadj₁ (.cons hx₁z .nil)
    let p₂ : G.Walk u z := .cons hadj₂ (.cons hx₂z .nil)
    have hp₁ : p₁.IsPath := by
      simp [p₁, SimpleGraph.Walk.isPath_def, G.ne_of_adj hadj₁, G.ne_of_adj hx₁z, Ne.symm hzu]
    have hp₂ : p₂.IsPath := by
      simp [p₂, SimpleGraph.Walk.isPath_def, G.ne_of_adj hadj₂, G.ne_of_adj hx₂z, Ne.symm hzu]
    have heq := no_short_cycle_of_ne_paths (k := 8) hg hp₁ (by simp [p₁, p₂]) hp₂
    exact hne (congrArg SimpleGraph.Walk.snd heq)
  have hS₂_card : S₂.card = 4 := by
    change (S₁.biUnion F₁).card = 4
    rw [Finset.card_biUnion hF₁_disj,
      show ∑ x ∈ S₁, (F₁ x).card = ∑ _x ∈ S₁, 2 from Finset.sum_congr rfl fun x hx ↦
        card_erase_of_adj_three hreg
          ((G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hx).2).symm,
      Finset.sum_const, hS₁_card, smul_eq_mul]
  have hex_par : ∀ y ∈ S₂, ∃ x ∈ S₁, y ∈ F₁ x := fun y hy ↦ Finset.mem_biUnion.mp hy
  let par : V → V := fun y ↦ if hy : y ∈ S₂ then (hex_par y hy).choose else u
  have hpar_spec : ∀ {y : V} (hy : y ∈ S₂), par y ∈ S₁ ∧ y ∈ F₁ (par y) := by
    intro y hy
    have hpar_eq : par y = (hex_par y hy).choose := by simp [par, hy]
    rw [hpar_eq]
    exact (hex_par y hy).choose_spec
  let F₂ : V → Finset V := fun y ↦ (G.neighborFinset y).erase (par y)
  let S₃ : Finset V := S₂.biUnion F₂
  have not_edge_step : ∀ {a b : V}, (a ≠ u ∨ b ≠ w) → (a ≠ w ∨ b ≠ u) → s(u, w) ≠ s(a, b) := by
    intro a b h1 h2 heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · exact h2.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  have path_S₁ : ∀ {x : V}, x ∈ S₁ →
      ∃ p : G.Walk u x, p.IsPath ∧ p.length = 1 ∧ s(u, w) ∉ p.edges := by
    intro x hx
    obtain ⟨hxw, hadj⟩ := Finset.mem_erase.mp hx
    rw [G.mem_neighborFinset] at hadj
    refine ⟨.cons hadj .nil,
      by simp [SimpleGraph.Walk.isPath_def, G.ne_of_adj hadj], rfl, ?_⟩
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
    exact not_edge_step (Or.inr hxw) (Or.inl (G.ne_of_adj huw))
  have path_S₂ : ∀ {y : V}, y ∈ S₂ →
      ∃ p : G.Walk u y, p.IsPath ∧ p.length = 2 ∧ p.getVert 1 = par y ∧ s(u, w) ∉ p.edges := by
    intro y hy
    obtain ⟨hxS₁, hyF₁⟩ := hpar_spec hy
    obtain ⟨hxw, hux⟩ := Finset.mem_erase.mp hxS₁
    obtain ⟨hyu, hxy⟩ := Finset.mem_erase.mp hyF₁
    rw [G.mem_neighborFinset] at hux hxy
    refine ⟨.cons hux (.cons hxy .nil), ?_, rfl, rfl, ?_⟩
    · simp [SimpleGraph.Walk.isPath_def, G.ne_of_adj hux, G.ne_of_adj hxy, Ne.symm hyu]
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      exact ⟨not_edge_step (Or.inr hxw) (Or.inl (G.ne_of_adj huw)),
        not_edge_step (Or.inl (G.ne_of_adj hux).symm) (Or.inl hxw)⟩
  have path_S₃_step : ∀ {y : V} (hy : y ∈ S₂) {z : V} (hz : z ∈ F₂ y),
      ∃ p : G.Walk u z, p.IsPath ∧ p.length = 3 ∧ p.getVert 2 = y ∧ s(u, w) ∉ p.edges := by
    intro y hy z hz
    obtain ⟨hxS₁, hyF₁⟩ := hpar_spec hy
    obtain ⟨hxw, hux⟩ := Finset.mem_erase.mp hxS₁
    obtain ⟨hyu, hxy⟩ := Finset.mem_erase.mp hyF₁
    obtain ⟨hzpar, hyz⟩ := Finset.mem_erase.mp hz
    rw [G.mem_neighborFinset] at hux hxy hyz
    have hzu : z ≠ u := by
      intro hzeq
      subst z
      let c₃ : G.Walk u u := .cons hux (.cons hxy (.cons hyz .nil))
      have hc₃ : c₃.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simp [c₃, SimpleGraph.Walk.isPath_def, G.ne_of_adj hxy, hyu, (G.ne_of_adj hux).symm],
         by simp [c₃]⟩
      exact absurd (Nat.cast_le.mp (hg.trans hc₃.egirth_le_length : (8 : ℕ∞) ≤ 3)) (by decide)
    have hyw : y ≠ w := by
      intro hyeq
      subst y
      let c₃ : G.Walk u u := .cons hux (.cons hxy (.cons huw.symm .nil))
      have hc₃ : c₃.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simp [c₃, SimpleGraph.Walk.isPath_def, hxw, hyu, (G.ne_of_adj hux).symm],
         by simp [c₃]⟩
      exact absurd (Nat.cast_le.mp (hg.trans hc₃.egirth_le_length : (8 : ℕ∞) ≤ 3)) (by decide)
    refine ⟨.cons hux (.cons hxy (.cons hyz .nil)), ?_, rfl, rfl, ?_⟩
    · simp [SimpleGraph.Walk.isPath_def, G.ne_of_adj hux, G.ne_of_adj hxy, G.ne_of_adj hyz,
        Ne.symm hyu, Ne.symm hzu, Ne.symm hzpar]
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      exact ⟨not_edge_step (Or.inr hxw) (Or.inl (G.ne_of_adj huw)),
        not_edge_step (Or.inl (G.ne_of_adj hux).symm) (Or.inl hxw),
        not_edge_step (Or.inl hyu) (Or.inl hyw)⟩
  have hF₂_disj : (S₂ : Set V).PairwiseDisjoint F₂ := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨p₁, hp₁, hl₁, hg₁, _⟩ := path_S₃_step hy₁ hz₁
    obtain ⟨p₂, hp₂, hl₂, hg₂, _⟩ := path_S₃_step hy₂ hz₂
    have heq := no_short_cycle_of_ne_paths (k := 8) hg hp₁ (by omega) hp₂
    exact hne (hg₁.symm.trans ((congrArg (fun q ↦ q.getVert 2) heq).trans hg₂))
  have hS₃_card : S₃.card = 8 := by
    change (S₂.biUnion F₂).card = 8
    rw [Finset.card_biUnion hF₂_disj,
      show ∑ y ∈ S₂, (F₂ y).card = ∑ _y ∈ S₂, 2 from Finset.sum_congr rfl fun y hy ↦ by
        have hadj := (G.mem_neighborFinset (par y) y).mp (Finset.mem_erase.mp (hpar_spec hy).2).2
        exact card_erase_of_adj_three hreg hadj.symm,
      Finset.sum_const, hS₂_card, smul_eq_mul]
  have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_singleton_left.mpr fun h ↦
    G.notMem_neighborFinset_self u (Finset.mem_erase.mp h).2
  have hdisj02 : Disjoint S₀ S₂ := Finset.disjoint_singleton_left.mpr fun h ↦ by
    obtain ⟨p, hp, hl, _, _⟩ := path_S₂ h
    exact false_of_paths_ne_len hg SimpleGraph.Walk.IsPath.nil hp (by simp [hl]) (by simp [hl])
  have hdisj03 : Disjoint S₀ S₃ := Finset.disjoint_singleton_left.mpr fun h ↦ by
    obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp h; obtain ⟨p, hp, hl, _, _⟩ := path_S₃_step hy hz
    exact false_of_paths_ne_len hg SimpleGraph.Walk.IsPath.nil hp (by simp [hl]) (by simp [hl])
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨p₁, hp₁, hl₁, _⟩ := path_S₁ hz₁; obtain ⟨p₂, hp₂, hl₂, _, _⟩ := path_S₂ hz₂
    exact false_of_paths_ne_len (k := 8) hg hp₁ hp₂ (by omega) (by omega)
  have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun z hz₁ hz₃ ↦ by
    obtain ⟨p₁, hp₁, hl₁, _⟩ := path_S₁ hz₁; obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz₃
    obtain ⟨p₂, hp₂, hl₂, _, _⟩ := path_S₃_step hy hz
    exact false_of_paths_ne_len (k := 8) hg hp₁ hp₂ (by omega) (by omega)
  have hdisj23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun z hz₂ hz₃ ↦ by
    obtain ⟨p₁, hp₁, hl₁, _, _⟩ := path_S₂ hz₂; obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz₃
    obtain ⟨p₂, hp₂, hl₂, _, _⟩ := path_S₃_step hy hz
    exact false_of_paths_ne_len (k := 8) hg hp₁ hp₂ (by omega) (by omega)
  let U : Finset V := (S₀ ∪ S₁) ∪ (S₂ ∪ S₃)
  have hU_card : U.card = 15 := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj01,
      Finset.card_union_of_disjoint hdisj23, Finset.card_singleton, hS₁_card, hS₂_card, hS₃_card]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj02, hdisj03⟩,
       Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩⟩
  refine ⟨(U : Set V), (Set.ncard_coe_finset U).trans hU_card, fun z hz ↦ ?_⟩
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz01 | hz23
  · rcases Finset.mem_union.mp hz01 with hz0 | hz1
    · rw [Finset.mem_singleton.mp hz0]
      exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp, by simp⟩
    · obtain ⟨p, hp, hl, he⟩ := path_S₁ hz1
      exact ⟨p, hp, by omega, he⟩
  · rcases Finset.mem_union.mp hz23 with hz2 | hz3
    · obtain ⟨p, hp, hl, _, he⟩ := path_S₂ hz2
      exact ⟨p, hp, by omega, he⟩
    · obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz3
      obtain ⟨p, hp, hl, _, he⟩ := path_S₃_step hy hzy
      exact ⟨p, hp, by omega, he⟩

/-- Moore bound for cubic graphs of girth at least `8`: every finite nonempty `3`-regular simple
graph with `8 ≤ G.egirth` has at least `30` vertices (`2 * (1 + 2 + 4 + 8) = 30`). -/
theorem thirty_le_card_of_isRegularOfDegree_three_eight_le_egirth {V : Type*}
    {G : SimpleGraph V} [Fintype V] [G.LocallyFinite] [Nonempty V]
    (hreg : G.IsRegularOfDegree 3) (hg : 8 ≤ G.egirth) :
    30 ≤ Fintype.card V := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  have hcard_u : (G.neighborFinset u).card = 3 :=
    (G.card_neighborFinset_eq_degree u).trans (hreg u)
  obtain ⟨w, huw_mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp huw_mem
  obtain ⟨Su, hSu_card, hSu_path⟩ := half_tree_fifteen hreg hg huw
  obtain ⟨Sw, hSw_card, hSw_path⟩ := half_tree_fifteen hreg hg huw.symm
  have hdisj : Disjoint Su Sw := by
    rw [Set.disjoint_left]
    intro z hzu hzw
    obtain ⟨pu, _, hlu, heu⟩ := hSu_path z hzu
    obtain ⟨pw, _, hlw, hew⟩ := hSw_path z hzw
    let walkUW : G.Walk u w := pu.append pw.reverse
    let q : G.Walk u w := walkUW.toPath.1
    have hq_path : q.IsPath := walkUW.toPath.2
    have hq_len : q.length ≤ 6 := by
      have hle : q.length ≤ walkUW.length := walkUW.length_bypass_le_length
      have hwlen : walkUW.length = pu.length + pw.length := by simp [walkUW]
      omega
    have hq_not_edge : s(u, w) ∉ q.edges := by
      intro hmem
      have hsub := walkUW.edges_bypass_subset_edges hmem
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
        List.mem_append, List.mem_reverse] at hsub
      rcases hsub with h1 | h2
      · exact heu h1
      · rw [Sym2.eq_swap] at hew
        exact hew h2
    let edgeWalk : G.Walk u w := .cons huw .nil
    have hedge_path : edgeWalk.IsPath := by
      simp [edgeWalk, SimpleGraph.Walk.isPath_def, G.ne_of_adj huw]
    have hne : q ≠ edgeWalk := by
      intro heq
      apply hq_not_edge
      rw [heq]
      simp [edgeWalk]
    have heq := no_short_cycle_of_ne_paths (k := 8) hg hq_path
      (by simp [edgeWalk]; omega) hedge_path
    exact hne heq
  have hncard : (Su ∪ Sw).ncard = 30 := by
    rw [Set.ncard_union_eq hdisj, hSu_card, hSw_card]
  have hle : (Su ∪ Sw).ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
  rw [hncard, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  exact hle

/-- Every finite nonempty partial linear `3`-symmetric configuration with no triangles has at
least `15` points (`15 ≤ v`). -/
theorem fifteen_le_card_points_of_hasNoTriangles {P L : Type*} [Membership P L]
    [Fintype P] [Finite L] [Nonempty P] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] (hnt : Configuration.HasNoTriangles P L) :
    15 ≤ Fintype.card P := by
  classical
  cases nonempty_fintype L
  have _ : Nonempty (P ⊕ L) := ⟨Sum.inl (Classical.arbitrary P)⟩
  have hreg : (Configuration.leviGraph P L).IsRegularOfDegree 3 :=
    Configuration.isRegularOfDegree_leviGraph_iff.mpr inferInstance
  have hg8 : 8 ≤ (Configuration.leviGraph P L).egirth :=
    hasNoTriangles_iff_eight_le_egirth_leviGraph.mp hnt
  have h30 := thirty_le_card_of_isRegularOfDegree_three_eight_le_egirth hreg hg8
  have hcardL : Fintype.card L = Fintype.card P :=
    (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
      (P := P) (L := L) (k := 3) (by decide)).symm
  rw [Fintype.card_sum, hcardL] at h30
  omega

end MooreBounds

/-! ### Part B: Non-existence of triangle-free symmetric configurations $16_3$ (`v = 16`) -/

section OrderSixteenImpossibility

/-- A point `p` and a line `l` in an incidence structure are *far* (non-secant, at Levi distance
at least `5`) if no line through `p` intersects `l`. -/
private def Far {P L : Type*} [Membership P L] (p : P) (l : L) : Prop :=
  ∀ q : P, q ∈ l → ∀ m : L, p ∈ m → q ∉ m

private lemma not_mem_of_far {P L : Type*} [Membership P L] {p : P} {l : L}
    (h : Far p l) : p ∉ l := fun hpl ↦ h p hpl l hpl hpl

private lemma far_dual_iff {P L : Type*} [Membership P L] (p : P) (l : L) :
    Far (Configuration.Dual.toDual l) (Configuration.Dual.toDual p) ↔ Far p l :=
  ⟨fun h q hql m hpm hqm ↦ h (Configuration.Dual.toDual m) hpm (Configuration.Dual.toDual q) hql
    hqm,
   fun h m hpm q hql hqm ↦ h q hql m hpm hqm⟩

private lemma card_ptsOn {P L : Type*} [Membership P L] [Fintype P]
    [Configuration.IsSymmetricConfig P L 3] (l : L) :
    ∀ [∀ p : P, ∀ l' : L, Decidable (p ∈ l')],
      (Finset.univ.filter fun p : P ↦ p ∈ l).card = 3 := by
  intro _
  simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
    Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l

private lemma card_linesThrough {P L : Type*} [Membership P L] [Fintype L]
    [Configuration.IsSymmetricConfig P L 3] (p : P) :
    ∀ [∀ p' : P, ∀ l : L, Decidable (p' ∈ l)],
      (Finset.univ.filter fun l : L ↦ p ∈ l).card = 3 := by
  intro _
  simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
    Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p

/-- In any triangle-free `3`-symmetric configuration on `16` lines (with `Finite P`), for each
point `p` there are `15` lines meeting `perp(p)` and hence a unique line `l` with `Far p l`. -/
private lemma existsUnique_far_line_of_card_sixteen {P L : Type*} [Membership P L]
    [Finite P] [Fintype L] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3]
    (hnt : Configuration.HasNoTriangles P L) (hcardL : Fintype.card L = 16) (p : P) :
    ∃! l : L, Far p l := by
  classical
  cases nonempty_fintype P
  let Lp : Finset L := Finset.univ.filter (p ∈ ·)
  have hLp_card : Lp.card = 3 := card_linesThrough p
  obtain ⟨l_def, _⟩ := Finset.card_pos.mp (by omega : 0 < Lp.card)
  let ptsMinusP : L → Finset P := fun l ↦ (Finset.univ.filter (· ∈ l)).erase p
  have hpts_disj : (Lp : Set L).PairwiseDisjoint ptsMinusP := by
    intro l₁ hl₁ l₂ hl₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨hqp, hql₁⟩ := Finset.mem_erase.mp hq₁
    obtain ⟨_, hql₂⟩ := Finset.mem_erase.mp hq₂
    have hpl₁ : p ∈ l₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hl₁)).2
    have hpl₂ : p ∈ l₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hl₂)).2
    have hql₁' : q ∈ l₁ := (Finset.mem_filter.mp hql₁).2
    have hql₂' : q ∈ l₂ := (Finset.mem_filter.mp hql₂).2
    exact hne (Configuration.PartialLinear.eq_of_ne_point hqp hql₁' hpl₁ hql₂' hpl₂)
  let N₁ : Finset P := Lp.biUnion ptsMinusP
  have hN₁_card : N₁.card = 6 := by
    change (Lp.biUnion ptsMinusP).card = 6
    rw [Finset.card_biUnion hpts_disj,
      show ∑ l ∈ Lp, (ptsMinusP l).card = ∑ _l ∈ Lp, 2 from Finset.sum_congr rfl fun l hl ↦ by
        have hpl : p ∈ l := (Finset.mem_filter.mp hl).2
        change ((Finset.univ.filter (· ∈ l)).erase p).card = 2
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl⟩),
          card_ptsOn l],
      Finset.sum_const, hLp_card, smul_eq_mul]
  have hex_lpq : ∀ q ∈ N₁, ∃ l ∈ Lp, q ∈ ptsMinusP l := fun q hq ↦ Finset.mem_biUnion.mp hq
  let lpq : P → L := fun q ↦ if hq : q ∈ N₁ then (hex_lpq q hq).choose else l_def
  have hlpq_spec : ∀ {q : P} (hq : q ∈ N₁), p ∈ lpq q ∧ q ≠ p ∧ q ∈ lpq q := by
    intro q hq
    have hlpq_eq : lpq q = (hex_lpq q hq).choose := by simp [lpq, hq]
    have hs : lpq q ∈ Lp ∧ q ∈ ptsMinusP (lpq q) := hlpq_eq ▸ (hex_lpq q hq).choose_spec
    exact ⟨(Finset.mem_filter.mp hs.1).2, (Finset.mem_erase.mp hs.2).1,
      (Finset.mem_filter.mp (Finset.mem_erase.mp hs.2).2).2⟩
  let Mq : P → Finset L := fun q ↦ (Finset.univ.filter (q ∈ ·)).erase (lpq q)
  have hMq_card : ∀ {q : P}, q ∈ N₁ → (Mq q).card = 2 := by
    intro q hq
    obtain ⟨_, _, hql⟩ := hlpq_spec hq
    have hmem : lpq q ∈ Finset.univ.filter (q ∈ ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hql⟩
    exact (Finset.card_erase_of_mem hmem).trans (by rw [card_linesThrough q])
  have hMq_disj_Lp : ∀ {q : P}, q ∈ N₁ → Disjoint Lp (Mq q) := by
    intro q hq
    obtain ⟨hpl, hqp, hql⟩ := hlpq_spec hq
    rw [Finset.disjoint_left]
    intro m hmLp hmMq
    obtain ⟨hmlpq, hqm⟩ := Finset.mem_erase.mp hmMq
    exact hmlpq (Configuration.PartialLinear.eq_of_ne_point hqp
      (Finset.mem_filter.mp hqm).2 (Finset.mem_filter.mp hmLp).2 hql hpl)
  have hMq_disj : (N₁ : Set P).PairwiseDisjoint Mq := by
    intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨hpl₁, hq₁p, hq₁l₁⟩ := hlpq_spec hq₁
    obtain ⟨hpl₂, hq₂p, hq₂l₂⟩ := hlpq_spec hq₂
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm₁ hm₂
    obtain ⟨hml₁, hq₁m⟩ := Finset.mem_erase.mp hm₁
    obtain ⟨hml₂, hq₂m⟩ := Finset.mem_erase.mp hm₂
    have hq₁m' : q₁ ∈ m := (Finset.mem_filter.mp hq₁m).2
    have hq₂m' : q₂ ∈ m := (Finset.mem_filter.mp hq₂m).2
    have hl₁₂ : lpq q₁ ≠ lpq q₂ := by
      intro heq
      rw [← heq] at hq₂l₂
      exact hml₁ (Configuration.PartialLinear.eq_of_ne_point hne hq₁m' hq₂m' hq₁l₁ hq₂l₂)
    exact ((Configuration.hasNoTriangles_iff P L).mp hnt) p q₁ q₂ (lpq q₁) m (lpq q₂)
      hq₁p.symm hq₂p.symm hne (Ne.symm hml₁) hl₁₂ hml₂
      hpl₁ hq₁l₁ hq₁m' hq₂m' hq₂l₂ hpl₂
  let secantLines : Finset L := Lp ∪ N₁.biUnion Mq
  have hsec_card : secantLines.card = 15 := by
    dsimp [secantLines]
    have hdisj_union : Disjoint Lp (N₁.biUnion Mq) := by
      rw [Finset.disjoint_left]
      intro m hmLp hmB
      obtain ⟨q, hqN₁, hmq⟩ := Finset.mem_biUnion.mp hmB
      exact Finset.disjoint_left.mp (hMq_disj_Lp hqN₁) hmLp hmq
    rw [Finset.card_union_of_disjoint hdisj_union, hLp_card, Finset.card_biUnion hMq_disj,
      show ∑ q ∈ N₁, (Mq q).card = ∑ _q ∈ N₁, 2 from Finset.sum_congr rfl fun q hq ↦ hMq_card hq,
      Finset.sum_const, hN₁_card, smul_eq_mul]
  have hmem_sec : ∀ l : L, l ∈ secantLines ↔ ¬ Far p l := by
    intro l
    dsimp [secantLines, Far]
    push Not
    constructor
    · intro hl
      rcases Finset.mem_union.mp hl with hlLp | hlMq
      · have hpl : p ∈ l := (Finset.mem_filter.mp hlLp).2
        exact ⟨p, hpl, l, hpl, hpl⟩
      · obtain ⟨q, hqN₁, hlq⟩ := Finset.mem_biUnion.mp hlMq
        obtain ⟨hpl, _, hql⟩ := hlpq_spec hqN₁
        have hql' : q ∈ l := (Finset.mem_filter.mp (Finset.mem_erase.mp hlq).2).2
        exact ⟨q, hql', lpq q, hpl, hql⟩
    · rintro ⟨q, hql, m, hpm, hqm⟩
      by_cases hlp : p ∈ l
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlp⟩)
      · have hqp : q ≠ p := fun h ↦ hlp (h ▸ hql)
        have hqN₁ : q ∈ N₁ := Finset.mem_biUnion.mpr ⟨m,
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpm⟩,
          Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqm⟩⟩⟩
        obtain ⟨hplpq, _, hqlpq⟩ := hlpq_spec hqN₁
        have hne_lpq : l ≠ lpq q := fun h ↦ hlp (h ▸ hplpq)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqN₁,
          Finset.mem_erase.mpr ⟨hne_lpq, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hql⟩⟩⟩)
  let farSet : Finset L := Finset.univ \ secantLines
  have hfar_card : farSet.card = 1 := by
    dsimp [farSet]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardL, hsec_card]
  obtain ⟨l₀, hl₀_eq⟩ := Finset.card_eq_one.mp hfar_card
  have hmem_far : ∀ l : L, Far p l ↔ l = l₀ := by
    intro l
    have hiff : l ∈ farSet ↔ l = l₀ := by rw [hl₀_eq, Finset.mem_singleton]
    rw [← hiff]
    simp only [farSet, Finset.mem_sdiff, Finset.mem_univ, true_and, hmem_sec, not_not]
  exact ⟨l₀, (hmem_far l₀).mpr rfl, fun l hl ↦ (hmem_far l).mp hl⟩

/-- Dual statement: in any triangle-free `3`-symmetric configuration on `16` points and `16`
lines, for each line `l` there is a unique point `p` with `Far p l`. -/
private lemma existsUnique_far_point_of_card_sixteen {P L : Type*} [Membership P L]
    [Fintype P] [Finite L] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3]
    (hnt : Configuration.HasNoTriangles P L) (hcardP : Fintype.card P = 16) (l : L) :
    ∃! p : P, Far p l := by
  have hnt_dual : Configuration.HasNoTriangles (Configuration.Dual L) (Configuration.Dual P) := by
    rw [Configuration.hasNoTriangles_iff] at hnt ⊢
    intro l₁ l₂ l₃ p₁ p₂ p₃ hl₁₂ hl₁₃ hl₂₃ hp₁₂ hp₁₃ hp₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
    exact hnt (Configuration.Dual.ofDual p₁) (Configuration.Dual.ofDual p₃)
      (Configuration.Dual.ofDual p₂) (Configuration.Dual.ofDual l₁)
      (Configuration.Dual.ofDual l₃) (Configuration.Dual.ofDual l₂)
      (fun h ↦ hp₁₃ (Configuration.Dual.ofDual.injective h))
      (fun h ↦ hp₁₂ (Configuration.Dual.ofDual.injective h))
      (fun h ↦ hp₂₃ (Configuration.Dual.ofDual.injective h.symm))
      (fun h ↦ hl₁₃ (Configuration.Dual.ofDual.injective h))
      (fun h ↦ hl₁₂ (Configuration.Dual.ofDual.injective h))
      (fun h ↦ hl₂₃ (Configuration.Dual.ofDual.injective h.symm))
      h₁₁ h₁₃ h₃₃ h₃₂ h₂₂ h₂₁
  let _ : Fintype (Configuration.Dual P) := Fintype.ofEquiv P Configuration.Dual.toDual
  have hcard_dual : Fintype.card (Configuration.Dual P) = 16 :=
    (Fintype.card_congr Configuration.Dual.ofDual).trans hcardP
  obtain ⟨dp, hdp, huniq⟩ := existsUnique_far_line_of_card_sixteen
    (P := Configuration.Dual L) (L := Configuration.Dual P) hnt_dual hcard_dual
    (Configuration.Dual.toDual l)
  refine ⟨Configuration.Dual.ofDual dp, ?_, fun p hp ↦ ?_⟩
  · have hdp' : Far (Configuration.Dual.toDual l)
        (Configuration.Dual.toDual (Configuration.Dual.ofDual dp)) := by
      simpa using hdp
    exact (far_dual_iff (Configuration.Dual.ofDual dp) l).mp hdp'
  · have h1 := huniq (Configuration.Dual.toDual p) ((far_dual_iff p l).mpr hp)
    simpa using congrArg Configuration.Dual.ofDual h1

/-- Incidence reversal of the `Far` correspondence on a triangle-free $16_3$: if `Far p lp` and
`p ∈ l₀`, then there is a point `x ∈ lp` with `Far x l₀`. -/
private lemma exists_mem_far_of_incident {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3]
    (hnt : Configuration.HasNoTriangles P L) (hcardP : Fintype.card P = 16)
    (hcardL : Fintype.card L = 16) {p : P} {lp l₀ : L}
    (hfar_p : Far p lp) (hpl₀ : p ∈ l₀) :
    ∃ x : P, x ∈ lp ∧ Far x l₀ := by
  classical
  let Lp : Finset L := Finset.univ.filter (p ∈ ·)
  have hLp_card : Lp.card = 3 := card_linesThrough p
  let ptsMinusP : L → Finset P := fun l ↦ (Finset.univ.filter (· ∈ l)).erase p
  have hpts_disj : (Lp : Set L).PairwiseDisjoint ptsMinusP := by
    intro l₁ hl₁ l₂ hl₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨hqp, hql₁⟩ := Finset.mem_erase.mp hq₁
    obtain ⟨_, hql₂⟩ := Finset.mem_erase.mp hq₂
    exact hne (Configuration.PartialLinear.eq_of_ne_point hqp
      (Finset.mem_filter.mp hql₁).2 (Finset.mem_filter.mp (Finset.mem_coe.mp hl₁)).2
      (Finset.mem_filter.mp hql₂).2 (Finset.mem_filter.mp (Finset.mem_coe.mp hl₂)).2)
  let N₁ : Finset P := Lp.biUnion ptsMinusP
  have hN₁_card : N₁.card = 6 := by
    change (Lp.biUnion ptsMinusP).card = 6
    rw [Finset.card_biUnion hpts_disj,
      show ∑ l ∈ Lp, (ptsMinusP l).card = ∑ _l ∈ Lp, 2 from Finset.sum_congr rfl fun l hl ↦ by
        change ((Finset.univ.filter (· ∈ l)).erase p).card = 2
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          (Finset.mem_filter.mp hl).2⟩), card_ptsOn l],
      Finset.sum_const, hLp_card, smul_eq_mul]
  have hp_not_N₁ : p ∉ N₁ := by
    intro hpN
    obtain ⟨l, _, hpl⟩ := Finset.mem_biUnion.mp hpN
    exact (Finset.mem_erase.mp hpl).1 rfl
  let perpP : Finset P := insert p N₁
  have hperp_card : perpP.card = 7 := by
    dsimp [perpP]; rw [Finset.card_insert_of_notMem hp_not_N₁, hN₁_card]
  let Rp : Finset P := Finset.univ \ perpP
  have hRp_card : Rp.card = 9 := by
    dsimp [Rp]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardP, hperp_card]
  let ptsLp : Finset P := Finset.univ.filter (· ∈ lp)
  have hptsLp_card : ptsLp.card = 3 := card_ptsOn lp
  have hptsLp_sub_Rp : ptsLp ⊆ Rp := by
    intro x hx
    have hxlp : x ∈ lp := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, fun hxperp ↦ ?_⟩
    rcases Finset.mem_insert.mp hxperp with rfl | hxN₁
    · exact not_mem_of_far hfar_p hxlp
    · obtain ⟨m, hmLp, hxm⟩ := Finset.mem_biUnion.mp hxN₁
      exact hfar_p x hxlp m (Finset.mem_filter.mp hmLp).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hxm).2).2
  let U : Finset P := Rp \ ptsLp
  have hU_card : U.card = 6 := by
    dsimp [U]; rw [Finset.card_sdiff_of_subset hptsLp_sub_Rp, hRp_card, hptsLp_card]
  let Ma : L → P → Finset L := fun l a ↦ (Finset.univ.filter (a ∈ ·)).erase l
  let Ml : L → Finset L := fun l ↦ (ptsMinusP l).biUnion (Ma l)
  have hMa_disj : ∀ {l : L}, l ∈ Lp → (ptsMinusP l : Set P).PairwiseDisjoint (Ma l) := by
    intro l _ a₁ ha₁ a₂ ha₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm₁ hm₂
    obtain ⟨hml, ha₁m⟩ := Finset.mem_erase.mp hm₁
    obtain ⟨_, ha₂m⟩ := Finset.mem_erase.mp hm₂
    exact hml (Configuration.PartialLinear.eq_of_ne_point hne
      (Finset.mem_filter.mp ha₁m).2 (Finset.mem_filter.mp ha₂m).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp ha₁).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp ha₂).2).2)
  have hMl₀_card : (Ml l₀).card = 4 := by
    have hl₀Lp : l₀ ∈ Lp := Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hpl₀⟩
    dsimp [Ml]
    rw [Finset.card_biUnion (hMa_disj hl₀Lp),
      show ∑ a ∈ ptsMinusP l₀, (Ma l₀ a).card = ∑ _a ∈ ptsMinusP l₀, 2 from
        Finset.sum_congr rfl fun a ha ↦ by
          have hal₀ : a ∈ l₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          have hmem : l₀ ∈ Finset.univ.filter (a ∈ ·) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hal₀⟩
          exact (Finset.card_erase_of_mem hmem).trans (by rw [card_linesThrough a]),
      Finset.sum_const, smul_eq_mul]
    have hpts₀ : (ptsMinusP l₀).card = 2 := by
      have hmem : p ∈ Finset.univ.filter (· ∈ l₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl₀⟩
      exact (Finset.card_erase_of_mem hmem).trans (by rw [card_ptsOn l₀])
    rw [hpts₀]
  have hMl₀_inter_Rp : ∀ m ∈ Ml l₀, (Rp.filter (· ∈ m)).card = 2 := by
    intro m hm
    obtain ⟨a, ha, hm_a⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hap, hal₀⟩ := Finset.mem_erase.mp ha
    obtain ⟨hml₀, ham⟩ := Finset.mem_erase.mp hm_a
    have hal₀' : a ∈ l₀ := (Finset.mem_filter.mp hal₀).2
    have ham' : a ∈ m := (Finset.mem_filter.mp ham).2
    have ha_perp : a ∈ perpP := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hpl₀⟩, ha⟩)
    have hpm_not : p ∉ m := fun hpm ↦
      hml₀ (Configuration.PartialLinear.eq_of_ne_point hap ham' hpm hal₀' hpl₀)
    have huniq_perp : ∀ q ∈ perpP, q ∈ m → q = a := by
      intro q hq hqm
      rcases Finset.mem_insert.mp hq with rfl | hqN₁
      · exact absurd hqm hpm_not
      · obtain ⟨l', hl'Lp, hql'⟩ := Finset.mem_biUnion.mp hqN₁
        obtain ⟨hqp, hql'f⟩ := Finset.mem_erase.mp hql'
        have hpl' : p ∈ l' := (Finset.mem_filter.mp hl'Lp).2
        have hql'' : q ∈ l' := (Finset.mem_filter.mp hql'f).2
        by_cases hqa : q = a
        · exact hqa
        · have hl'₀ : l' ≠ l₀ := fun heq ↦ by
            rw [heq] at hql''
            exact hml₀ (Configuration.PartialLinear.eq_of_ne_point hqa hqm ham' hql'' hal₀')
          have hml' : m ≠ l' := fun heq ↦ hpm_not (heq ▸ hpl')
          exact False.elim (((Configuration.hasNoTriangles_iff P L).mp hnt) p a q l₀ m l'
            hap.symm hqp.symm (Ne.symm hqa) (Ne.symm hml₀) hl'₀.symm hml'
            hpl₀ hal₀' ham' hqm hql'' hpl')
    have hfilt_eq : Rp.filter (· ∈ m) = (Finset.univ.filter (· ∈ m)).erase a := by
      ext q
      simp only [Rp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_erase]
      exact ⟨fun ⟨hqn, hqm⟩ ↦ ⟨fun hqa ↦ hqn (hqa ▸ ha_perp), hqm⟩,
        fun ⟨hqa, hqm⟩ ↦ ⟨fun hqp ↦ hqa (huniq_perp q hqp hqm), hqm⟩⟩
    rw [hfilt_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ham'⟩),
      card_ptsOn m]
  have hU_has_Ml₀ : ∀ u ∈ U, 1 ≤ ((Ml l₀).filter (u ∈ ·)).card := by
    intro u hu
    obtain ⟨huRp, hunlp⟩ := Finset.mem_sdiff.mp hu
    have hunperp : u ∉ perpP := (Finset.mem_sdiff.mp huRp).2
    have hnot_lp : u ∉ lp := fun h ↦ hunlp (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    let Lu : Finset L := Finset.univ.filter (u ∈ ·)
    have hLu_card : Lu.card = 3 := card_linesThrough u
    have hLu_sub : Lu ⊆ Lp.biUnion Ml := by
      intro m hm
      have hum : u ∈ m := (Finset.mem_filter.mp hm).2
      have hnot_far : ¬ Far p m := by
        intro hfm
        obtain ⟨lp', _, huniq⟩ := existsUnique_far_line_of_card_sixteen hnt hcardL p
        have h1 : m = lp' := huniq m hfm
        have h2 : lp = lp' := huniq lp hfar_p
        exact hnot_lp ((h1.trans h2.symm) ▸ hum)
      dsimp [Far] at hnot_far
      push Not at hnot_far
      obtain ⟨q, hqm, l, hpl, hql⟩ := hnot_far
      have hpm_not : p ∉ m := by
        intro hpm
        have hup : u ≠ p := fun h ↦ hunperp (h ▸ Finset.mem_insert_self p N₁)
        exact hunperp (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpm⟩,
           Finset.mem_erase.mpr ⟨hup, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hum⟩⟩⟩))
      have hqp : q ≠ p := fun h ↦ hpm_not (h ▸ hqm)
      have hml : m ≠ l := fun h ↦ hpm_not (h ▸ hpl)
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩,
        Finset.mem_biUnion.mpr ⟨q,
          Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hql⟩⟩,
          Finset.mem_erase.mpr ⟨hml, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hqm⟩⟩⟩⟩
    have hLu_le_one : ∀ l ∈ Lp, ((Ml l).filter (u ∈ ·)).card ≤ 1 := by
      intro l hlLp
      rw [Finset.card_le_one_iff]
      intro m₁ m₂ hm₁ hm₂
      by_contra hne
      obtain ⟨hm₁M, hum₁⟩ := Finset.mem_filter.mp hm₁
      obtain ⟨hm₂M, hum₂⟩ := Finset.mem_filter.mp hm₂
      obtain ⟨a₁, ha₁, hm₁a₁⟩ := Finset.mem_biUnion.mp hm₁M
      obtain ⟨a₂, ha₂, hm₂a₂⟩ := Finset.mem_biUnion.mp hm₂M
      have ha₁l : a₁ ∈ l := (Finset.mem_filter.mp (Finset.mem_erase.mp ha₁).2).2
      have ha₂l : a₂ ∈ l := (Finset.mem_filter.mp (Finset.mem_erase.mp ha₂).2).2
      obtain ⟨hm₁l, ha₁m₁⟩ := Finset.mem_erase.mp hm₁a₁
      obtain ⟨hm₂l, ha₂m₂⟩ := Finset.mem_erase.mp hm₂a₂
      have ha₁m₁' : a₁ ∈ m₁ := (Finset.mem_filter.mp ha₁m₁).2
      have ha₂m₂' : a₂ ∈ m₂ := (Finset.mem_filter.mp ha₂m₂).2
      have hua₁ : u ≠ a₁ := fun h ↦ hunperp (h ▸ Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨l, hlLp, ha₁⟩))
      have hua₂ : u ≠ a₂ := fun h ↦ hunperp (h ▸ Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨l, hlLp, ha₂⟩))
      have ha₁₂ : a₁ ≠ a₂ := fun h ↦ by
        rw [← h] at ha₂m₂'
        exact hne (Configuration.PartialLinear.eq_of_ne_point hua₁ hum₁ ha₁m₁' hum₂ ha₂m₂')
      exact ((Configuration.hasNoTriangles_iff P L).mp hnt) u a₁ a₂ m₁ l m₂
        hua₁ hua₂ ha₁₂ hm₁l hne (Ne.symm hm₂l)
        hum₁ ha₁m₁' ha₁l ha₂l ha₂m₂' hum₂
    -- Since #Lu = 3, #Lp = 3, Lu ⊆ biUnion_{l ∈ Lp} (Ml l), and #(Lu ∩ Ml l) ≤ 1, we get ≥ 1!
    have hLu_sub_bi : Lu ⊆ Lp.biUnion (fun l ↦ (Ml l).filter (u ∈ ·)) := by
      intro m hm
      obtain ⟨l, hlLp, hmMl⟩ := Finset.mem_biUnion.mp (hLu_sub hm)
      exact Finset.mem_biUnion.mpr ⟨l, hlLp,
        Finset.mem_filter.mpr ⟨hmMl, (Finset.mem_filter.mp hm).2⟩⟩
    have hl₀Lp : l₀ ∈ Lp := Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hpl₀⟩
    by_contra h0
    have h0' : ((Ml l₀).filter (u ∈ ·)).card = 0 := by omega
    have hsum_le : ∑ l ∈ Lp, ((Ml l).filter (u ∈ ·)).card ≤ 2 := by
      rw [← Finset.add_sum_erase Lp _ hl₀Lp, h0', zero_add]
      calc ∑ l ∈ Lp.erase l₀, ((Ml l).filter (u ∈ ·)).card
          ≤ ∑ _l ∈ Lp.erase l₀, 1 :=
            Finset.sum_le_sum fun l hl ↦ hLu_le_one l (Finset.mem_of_mem_erase hl)
        _ = (Lp.erase l₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ = 2 := by rw [Finset.card_erase_of_mem hl₀Lp, hLp_card]
    have h3_le : 3 ≤ ∑ l ∈ Lp, ((Ml l).filter (u ∈ ·)).card := by
      calc 3 = Lu.card := hLu_card.symm
        _ ≤ (Lp.biUnion (fun l ↦ (Ml l).filter (u ∈ ·))).card := Finset.card_le_card hLu_sub_bi
        _ ≤ ∑ l ∈ Lp, ((Ml l).filter (u ∈ ·)).card := Finset.card_biUnion_le
    omega
  -- Double counting pairs (m, r) with m ∈ Ml l₀ and r ∈ Rp, r ∈ m
  have hsum_eq : ∑ r ∈ Rp, ((Ml l₀).filter (r ∈ ·)).card = 8 := by
    have hswap : ∑ r ∈ Rp, ((Ml l₀).filter (r ∈ ·)).card =
        ∑ m ∈ Ml l₀, (Rp.filter (· ∈ m)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl fun m hm ↦ hMl₀_inter_Rp m hm,
      Finset.sum_const, hMl₀_card, smul_eq_mul]
  have hsplit : Rp = U ∪ ptsLp := by
    dsimp [U]; exact (Finset.sdiff_union_of_subset hptsLp_sub_Rp).symm
  have hdisj_U : Disjoint U ptsLp := Finset.sdiff_disjoint
  rw [hsplit, Finset.sum_union hdisj_U] at hsum_eq
  have hU_ge_6 : 6 ≤ ∑ u ∈ U, ((Ml l₀).filter (u ∈ ·)).card := by
    calc 6 = ∑ _u ∈ U, 1 := by rw [Finset.sum_const, hU_card, smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ U, ((Ml l₀).filter (u ∈ ·)).card := Finset.sum_le_sum hU_has_Ml₀
  have hpts_le_2 : ∑ x ∈ ptsLp, ((Ml l₀).filter (x ∈ ·)).card ≤ 2 := by omega
  -- By pigeonhole, since #ptsLp = 3 and sum ≤ 2, some x ∈ ptsLp has count = 0
  have hex_zero : ∃ x ∈ ptsLp, ((Ml l₀).filter (x ∈ ·)).card = 0 := by
    by_contra hall_pos
    push Not at hall_pos
    have hge3 : 3 ≤ ∑ x ∈ ptsLp, ((Ml l₀).filter (x ∈ ·)).card := by
      calc 3 = ∑ _x ∈ ptsLp, 1 := by rw [Finset.sum_const, hptsLp_card, smul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ ptsLp, ((Ml l₀).filter (x ∈ ·)).card :=
          Finset.sum_le_sum fun x hx ↦ Nat.pos_of_ne_zero (hall_pos x hx)
    omega
  obtain ⟨x, hx_pts, hx_zero⟩ := hex_zero
  have hxlp : x ∈ lp := (Finset.mem_filter.mp hx_pts).2
  have hxRp : x ∈ Rp := hptsLp_sub_Rp hx_pts
  have hxnperp : x ∉ perpP := (Finset.mem_sdiff.mp hxRp).2
  refine ⟨x, hxlp, fun q hql₀ m hxm hqm ↦ ?_⟩
  by_cases hqp : q = p
  · subst q
    have hxp : x ≠ p := fun h ↦ hxnperp (h ▸ Finset.mem_insert_self p N₁)
    exact hxnperp (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hqm⟩,
       Finset.mem_erase.mpr ⟨hxp, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxm⟩⟩⟩))
  · have hml₀ : m ≠ l₀ := by
      rintro rfl
      have hxp : x ≠ p := fun h ↦ hxnperp (h ▸ Finset.mem_insert_self p N₁)
      exact hxnperp (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpl₀⟩,
         Finset.mem_erase.mpr ⟨hxp, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxm⟩⟩⟩))
    have hm_Ml₀ : m ∈ Ml l₀ := Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hql₀⟩⟩,
       Finset.mem_erase.mpr ⟨hml₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hqm⟩⟩⟩
    have hmem_filt : m ∈ (Ml l₀).filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hm_Ml₀, hxm⟩
    exact absurd (Finset.card_pos.mpr ⟨m, hmem_filt⟩) (by omega)

/-- Every simple cycle of length `n ≥ 3` in `G` yields an injective cyclic map `c : Fin n → V`
with `G.Adj (c i) (c (i + 1))` for all `i : Fin n`. -/
private lemma exists_embedded_cycle_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsCycle) {n : ℕ} [NeZero n] (hlen : w.length = n) :
    ∃ c : Fin n → V, Function.Injective c ∧ ∀ i : Fin n, G.Adj (c i) (c (i + 1)) := by
  have hn3 : 3 ≤ n := hlen ▸ hw.three_le_length
  have hmod1 : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun i ↦ w.getVert i.1, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact Fin.ext (hw.getVert_injOn' (by simp; omega) (by simp; omega) hij)
  · dsimp only
    by_cases hi : i.1 + 1 < n
    · have hval : (i + 1 : Fin n).1 = i.1 + 1 := by
        rw [Fin.val_add_eq_ite, hmod1]; simp; omega
      rw [hval]
      exact w.adj_getVert_succ (by omega)
    · have hi_eq : i.1 + 1 = n := by omega
      have hval : (i + 1 : Fin n).1 = 0 := by
        rw [Fin.val_add_eq_ite, hmod1]; simp; omega
      have hlen_u : w.getVert (i.1 + 1) = u := by rw [hi_eq, ← hlen, w.getVert_length]
      have hadj : G.Adj (w.getVert i.1) (w.getVert (i.1 + 1)) := w.adj_getVert_succ (by omega)
      rw [hval, w.getVert_zero]
      rwa [hlen_u] at hadj

private lemma fin5_sub_cases {i j : Fin 5} (hne : i ≠ j) :
    j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by
  revert hne i j; decide

private lemma fin5_ne_of_add {i : Fin 5} {a b : Fin 5} (hab : a ≠ b) : i + a ≠ i + b :=
  fun h ↦ hab (add_left_cancel h)

private lemma fin5_sub_one_eq_add_four (i : Fin 5) : i - 1 = i + 4 := by
  fin_cases i <;> decide

private lemma fin5_card_le_two_of_no_step_two (S : Finset (Fin 5))
    (hno : ∀ i : Fin 5, ¬ (i ∈ S ∧ i + 2 ∈ S)) : S.card ≤ 2 := by
  revert hno S; decide

private lemma fin5_pair_consec_of_card_two_no_step_two (S : Finset (Fin 5))
    (hcard : S.card = 2) (hno : ∀ i : Fin 5, ¬ (i ∈ S ∧ i + 2 ∈ S)) :
    ∃ i : Fin 5, S = {i, i + 1} := by
  revert hno hcard S; decide

/-- Build an embedded `6`-cycle contradiction from `6` pairwise distinct vertices and `6` edges. -/
private lemma false_of_six_verts {V : Type*} {G : SimpleGraph V}
    (hc6 : ∀ c : Fin 6 → V, Function.Injective c →
      (∀ i : Fin 6, G.Adj (c i) (c (i + 1))) → False)
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e34 : G.Adj v₃ v₄) (e45 : G.Adj v₄ v₅) (e50 : G.Adj v₅ v₀) : False := by
  refine hc6 ![v₀, v₁, v₂, v₃, v₄, v₅] (fun a b hab ↦ ?_) (fun t ↦ ?_)
  · fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact False.elim (h01 hab) | exact False.elim (h02 hab) | exact False.elim (h03 hab)
      | exact False.elim (h04 hab) | exact False.elim (h05 hab) | exact False.elim (h12 hab)
      | exact False.elim (h13 hab) | exact False.elim (h14 hab) | exact False.elim (h15 hab)
      | exact False.elim (h23 hab) | exact False.elim (h24 hab) | exact False.elim (h25 hab)
      | exact False.elim (h34 hab) | exact False.elim (h35 hab) | exact False.elim (h45 hab)
      | exact False.elim (h01 hab.symm) | exact False.elim (h02 hab.symm)
      | exact False.elim (h03 hab.symm) | exact False.elim (h04 hab.symm)
      | exact False.elim (h05 hab.symm) | exact False.elim (h12 hab.symm)
      | exact False.elim (h13 hab.symm) | exact False.elim (h14 hab.symm)
      | exact False.elim (h15 hab.symm) | exact False.elim (h23 hab.symm)
      | exact False.elim (h24 hab.symm) | exact False.elim (h25 hab.symm)
      | exact False.elim (h34 hab.symm) | exact False.elim (h35 hab.symm)
      | exact False.elim (h45 hab.symm)
  · fin_cases t <;> assumption

/-- No finite `3`-regular `{C₃, C₄, C₆}`-free simple graph has `16` vertices. -/
private lemma false_of_cubic_card_16_no_c3_c4_c6 {V : Type*} {G : SimpleGraph V}
    [Fintype V] [G.LocallyFinite] (hcard : Fintype.card V = 16)
    (hreg : G.IsRegularOfDegree 3)
    (hc3 : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj z x → False)
    (hc4 : ∀ w x y z : V, w ≠ y → x ≠ z →
      G.Adj w x → G.Adj x y → G.Adj y z → G.Adj z w → False)
    (hc6 : ∀ c : Fin 6 → V, Function.Injective c →
      (∀ i : Fin 6, G.Adj (c i) (c (i + 1))) → False) : False := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hex_c5 : ∃ c : Fin 5 → V, Function.Injective c ∧
      ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) := by
    by_contra hno5
    have hg7 : 7 ≤ G.egirth := by
      rw [SimpleGraph.le_egirth]
      intro u w hw
      have h3 : 3 ≤ w.length := hw.three_le_length
      by_contra hlt
      have hlt7 : w.length < 7 := Nat.cast_lt.mp (not_le.mp hlt)
      interval_cases hlen : w.length
      · obtain ⟨c, _, hc⟩ := exists_embedded_cycle_of_isCycle hw hlen
        exact hc3 (c 0) (c 1) (c 2) (hc 0) (hc 1) (hc 2)
      · obtain ⟨c, hinj, hc⟩ := exists_embedded_cycle_of_isCycle hw hlen
        exact hc4 (c 0) (c 1) (c 2) (c 3) (fun h ↦ absurd (hinj h) (by decide))
          (fun h ↦ absurd (hinj h) (by decide)) (hc 0) (hc 1) (hc 2) (hc 3)
      · exact hno5 (exists_embedded_cycle_of_isCycle hw hlen)
      · obtain ⟨c, hinj, hc⟩ := exists_embedded_cycle_of_isCycle hw hlen
        exact hc6 c hinj hc
    have h22 := twentyTwo_le_card_of_isRegularOfDegree_three_seven_le_egirth hreg hg7
    omega
  obtain ⟨c, hc_inj, hc_adj⟩ := hex_c5
  let C : Finset V := Finset.univ.image c
  have hC_card : C.card = 5 := (Finset.card_image_of_injective _ hc_inj).trans (by simp)
  have hc_mem : ∀ i : Fin 5, c i ∈ C := fun i ↦ Finset.mem_image_of_mem c (Finset.mem_univ i)
  have hc_adj_sub : ∀ i : Fin 5, G.Adj (c i) (c (i - 1)) := fun i ↦
    (congrArg c (sub_add_cancel i 1) ▸ hc_adj (i - 1)).symm
  have hc_step2 : ∀ i : Fin 5, G.Adj (c (i + 1)) (c (i + 2)) := fun i ↦ by
    have h : i + 2 = (i + 1) + 1 := by fin_cases i <;> decide
    exact h ▸ hc_adj (i + 1)
  have hc_adj_iff : ∀ i j : Fin 5, G.Adj (c i) (c j) ↔ j = i + 1 ∨ j = i - 1 := by
    intro i j
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hc_adj i) (fun h2 ↦ h2 ▸ hc_adj_sub i)⟩
    rcases fin5_sub_cases (fun h ↦ G.ne_of_adj hadj (congrArg c h)) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (hc3 (c i) (c (i + 1)) (c (i + 2)) (hc_adj i) (hc_step2 i) hadj.symm)
    · exact Or.inr (add_sub_cancel_right j 1).symm
    · exact False.elim (hc3 (c j) (c (j + 1)) (c (j + 2)) (hc_adj j) (hc_step2 j) hadj)
  have hex_di : ∀ i : Fin 5, ∃ d : V, ((G.neighborFinset (c i)).erase (c (i + 1))).erase
      (c (i - 1)) = {d} := by
    intro i
    apply Finset.card_eq_one.mp
    have hmem1 : c (i + 1) ∈ G.neighborFinset (c i) := (G.mem_neighborFinset _ _).mpr (hc_adj i)
    have hne12 : c (i - 1) ≠ c (i + 1) := fun h ↦ by
      have heq := hc_inj h; rw [fin5_sub_one_eq_add_four] at heq
      exact fin5_ne_of_add (i := i) (by decide : (4 : Fin 5) ≠ 1) heq
    have hmem2 : c (i - 1) ∈ (G.neighborFinset (c i)).erase (c (i + 1)) :=
      Finset.mem_erase.mpr ⟨hne12, (G.mem_neighborFinset _ _).mpr (hc_adj_sub i)⟩
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
      G.card_neighborFinset_eq_degree, hreg (c i)]
  let d : Fin 5 → V := fun i ↦ (hex_di i).choose
  have hd_spec : ∀ i : Fin 5, G.Adj (c i) (d i) ∧ d i ∉ C := by
    intro i
    have hsing : d i ∈ ((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i - 1)) := by
      rw [(hex_di i).choose_spec]; exact Finset.mem_singleton_self _
    obtain ⟨hne_sub, h1⟩ := Finset.mem_erase.mp hsing
    obtain ⟨hne_add, hnb⟩ := Finset.mem_erase.mp h1
    have hadj : G.Adj (c i) (d i) := (G.mem_neighborFinset _ _).mp hnb
    refine ⟨hadj, fun hmemC ↦ ?_⟩
    obtain ⟨j, _, hcj⟩ := Finset.mem_image.mp hmemC
    rcases (hc_adj_iff i j).mp (hcj ▸ hadj) with rfl | rfl
    · exact hne_add hcj.symm
    · exact hne_sub hcj.symm
  have hd_unique : ∀ (i : Fin 5) (v : V), v ∉ C → G.Adj (c i) v → v = d i := by
    intro i v hvC hadj
    have hmem : v ∈ ((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i - 1)) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hvC (h ▸ hc_mem _),
        Finset.mem_erase.mpr ⟨fun h ↦ hvC (h ▸ hc_mem _), (G.mem_neighborFinset _ _).mpr hadj⟩⟩
    rw [(hex_di i).choose_spec] at hmem
    exact Finset.mem_singleton.mp hmem
  have hd_inj : Function.Injective d := by
    intro i j hij
    by_contra hne
    have hstep1 : ∀ k : Fin 5, d k ≠ d (k + 1) := fun k hk ↦
      hc3 (c k) (c (k + 1)) (d k) (hc_adj k) (hk ▸ (hd_spec (k + 1)).1) (hd_spec k).1.symm
    have hstep2 : ∀ k : Fin 5, d k ≠ d (k + 2) := fun k hk ↦
      hc4 (c k) (c (k + 1)) (c (k + 2)) (d k)
        (fun h ↦ fin5_ne_of_add (i := k) (by decide : (0 : Fin 5) ≠ 2) (by simpa using hc_inj h))
        (fun h ↦ (hd_spec k).2 (h ▸ hc_mem _))
        (hc_adj k) (hc_step2 k) (hk ▸ (hd_spec (k + 2)).1) (hd_spec k).1.symm
    rcases fin5_sub_cases hne with rfl | rfl | rfl | rfl
    · exact hstep1 i hij
    · exact hstep2 i hij
    · exact hstep1 j hij.symm
    · exact hstep2 j hij.symm
  let D : Finset V := Finset.univ.image d
  have hD_card : D.card = 5 := (Finset.card_image_of_injective _ hd_inj).trans (by simp)
  have hd_mem : ∀ i : Fin 5, d i ∈ D := fun i ↦ Finset.mem_image_of_mem d (Finset.mem_univ i)
  have hCD_disj : Disjoint C D := Finset.disjoint_right.mpr fun v hvD ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvD; exact (hd_spec i).2
  have hD_indep : ∀ i j : Fin 5, ¬ G.Adj (d i) (d j) := by
    intro i j hadj
    have hno1 : ∀ k : Fin 5, ¬ G.Adj (d k) (d (k + 1)) := fun k hk ↦
      hc4 (c k) (c (k + 1)) (d (k + 1)) (d k)
        (fun h ↦ (hd_spec (k + 1)).2 (h ▸ hc_mem _)) (fun h ↦ (hd_spec k).2 (h ▸ hc_mem _))
        (hc_adj k) (hd_spec (k + 1)).1 hk.symm (hd_spec k).1.symm
    have hno2 : ∀ k : Fin 5, ¬ G.Adj (d k) (d (k + 2)) := fun k hk ↦ by
      have hc_ne : ∀ a b : Fin 5, a ≠ b → c (k + a) ≠ c (k + b) :=
        fun a b hab h ↦ fin5_ne_of_add hab (hc_inj h)
      have hcd_ne : ∀ a b : Fin 5, c a ≠ d b := fun a b h ↦ (hd_spec b).2 (h ▸ hc_mem a)
      exact false_of_six_verts hc6
        (hcd_ne k k).symm (hcd_ne (k + 4) k).symm (hcd_ne (k + 3) k).symm (hcd_ne (k + 2) k).symm
        (fun h ↦ fin5_ne_of_add (i := k) (by decide : (0 : Fin 5) ≠ 2) (by simpa using hd_inj h))
        (fun h ↦ hc_ne 0 4 (by decide) (by simpa using h))
        (fun h ↦ hc_ne 0 3 (by decide) (by simpa using h))
        (fun h ↦ hc_ne 0 2 (by decide) (by simpa using h)) (hcd_ne k (k + 2))
        (hc_ne 4 3 (by decide)) (hc_ne 4 2 (by decide)) (hcd_ne (k + 4) (k + 2))
        (hc_ne 3 2 (by decide)) (hcd_ne (k + 3) (k + 2)) (hcd_ne (k + 2) (k + 2))
        (hd_spec k).1.symm
        ((congrArg c (show (k + 4) + 1 = k by fin_cases k <;> decide) ▸ hc_adj (k + 4)).symm)
        ((congrArg c (show (k + 3) + 1 = k + 4 by fin_cases k <;> decide) ▸ hc_adj (k + 3)).symm)
        ((congrArg c (show (k + 2) + 1 = k + 3 by fin_cases k <;> decide) ▸ hc_adj (k + 2)).symm)
        (hd_spec (k + 2)).1 hk.symm
    rcases fin5_sub_cases (fun h ↦ G.ne_of_adj hadj (congrArg d h)) with rfl | rfl | rfl | rfl
    · exact hno1 i hadj
    · exact hno2 i hadj
    · exact hno1 j hadj.symm
    · exact hno2 j hadj.symm
  let W : Finset V := Finset.univ \ (C ∪ D)
  have hW_card : W.card = 6 := by
    dsimp [W]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_union_of_disjoint hCD_disj, hC_card, hD_card]
  have hnotC_of_W : ∀ w ∈ W, w ∉ C :=
    fun _ hw hC ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hC)
  have hnotD_of_W : ∀ w ∈ W, w ∉ D :=
    fun _ hw hD ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ hD)
  have hno_CW : ∀ w ∈ W, ∀ x ∈ C, ¬ G.Adj w x := by
    intro w hw x hx hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hnotD_of_W w hw (hd_unique i w (hnotC_of_W w hw) hadj.symm ▸ hd_mem i)
  have hd_degW : ∀ i : Fin 5, (W.filter (G.Adj (d i) ·)).card = 2 := by
    intro i
    have hfilt : W.filter (G.Adj (d i) ·) = (G.neighborFinset (d i)).erase (c i) := by
      ext v
      simp only [W, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_erase, G.mem_neighborFinset]
      refine ⟨fun ⟨hnCD, hadj⟩ ↦ ⟨fun hvc ↦ hnCD (Or.inl (hvc ▸ hc_mem i)), hadj⟩,
        fun ⟨hne, hadj⟩ ↦ ⟨?_, hadj⟩⟩
      rintro (hvC | hvD)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvC
        exact hne (congrArg c (hd_inj (hd_unique j (d i) (hd_spec i).2 hadj.symm))).symm
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvD
        exact hD_indep i j hadj
    rw [hfilt]
    exact card_erase_of_adj_three hreg (hd_spec i).1.symm
  have hcd_ne : ∀ a b : Fin 5, c a ≠ d b := fun a b h ↦ (hd_spec b).2 (h ▸ hc_mem a)
  have hno_w_step2 : ∀ w ∈ W, ∀ i : Fin 5, ¬ (G.Adj w (d i) ∧ G.Adj w (d (i + 2))) := by
    intro w hw i ⟨h1, h2⟩
    exact false_of_six_verts (v₀ := w) (v₁ := d i) (v₂ := c i) (v₃ := c (i + 1))
      (v₄ := c (i + 2)) (v₅ := d (i + 2)) hc6
      (fun h ↦ hnotD_of_W w hw (h ▸ hd_mem i))
      (fun h ↦ hnotC_of_W w hw (h ▸ hc_mem i))
      (fun h ↦ hnotC_of_W w hw (h ▸ hc_mem (i + 1)))
      (fun h ↦ hnotC_of_W w hw (h ▸ hc_mem (i + 2)))
      (fun h ↦ hnotD_of_W w hw (h ▸ hd_mem (i + 2)))
      (hcd_ne i i).symm (hcd_ne (i + 1) i).symm (hcd_ne (i + 2) i).symm
      (fun h ↦ fin5_ne_of_add (i := i) (by decide : (0 : Fin 5) ≠ 2) (by simpa using hd_inj h))
      (fun h ↦ fin5_ne_of_add (i := i) (by decide : (0 : Fin 5) ≠ 1) (by simpa using hc_inj h))
      (fun h ↦ fin5_ne_of_add (i := i) (by decide : (0 : Fin 5) ≠ 2) (by simpa using hc_inj h))
      (hcd_ne i (i + 2))
      (fin5_ne_of_add (i := i) (by decide : (1 : Fin 5) ≠ 2) ∘ fun h ↦ hc_inj h)
      (hcd_ne (i + 1) (i + 2)) (hcd_ne (i + 2) (i + 2))
      h1 (hd_spec i).1.symm (hc_adj i) (hc_step2 i) (hd_spec (i + 2)).1 h2.symm
  have hno_edge_W_step1 : ∀ u₁ ∈ W, ∀ u₂ ∈ W, u₁ ≠ u₂ → G.Adj u₁ u₂ →
      ∀ i : Fin 5, G.Adj u₁ (d i) → G.Adj u₂ (d (i + 1)) → False := by
    intro u₁ hu₁ u₂ hu₂ hne12 hu12 i h1 h2
    exact false_of_six_verts (v₀ := u₁) (v₁ := d i) (v₂ := c i) (v₃ := c (i + 1))
      (v₄ := d (i + 1)) (v₅ := u₂) hc6
      (fun h ↦ hnotD_of_W u₁ hu₁ (h ▸ hd_mem i))
      (fun h ↦ hnotC_of_W u₁ hu₁ (h ▸ hc_mem i))
      (fun h ↦ hnotC_of_W u₁ hu₁ (h ▸ hc_mem (i + 1)))
      (fun h ↦ hnotD_of_W u₁ hu₁ (h ▸ hd_mem (i + 1)))
      hne12 (hcd_ne i i).symm (hcd_ne (i + 1) i).symm
      (fun h ↦ fin5_ne_of_add (i := i) (by decide : (0 : Fin 5) ≠ 1) (by simpa using hd_inj h))
      (fun h ↦ hnotD_of_W u₂ hu₂ (h.symm ▸ hd_mem i))
      (fun h ↦ fin5_ne_of_add (i := i) (by decide : (0 : Fin 5) ≠ 1) (by simpa using hc_inj h))
      (hcd_ne i (i + 1)) (fun h ↦ hnotC_of_W u₂ hu₂ (h.symm ▸ hc_mem i))
      (hcd_ne (i + 1) (i + 1)) (fun h ↦ hnotC_of_W u₂ hu₂ (h.symm ▸ hc_mem (i + 1)))
      (fun h ↦ hnotD_of_W u₂ hu₂ (h.symm ▸ hd_mem (i + 1)))
      h1 (hd_spec i).1.symm (hc_adj i) (hd_spec (i + 1)).1 h2.symm hu12.symm
  let idxD : V → Finset (Fin 5) := fun w ↦ Finset.univ.filter (fun i ↦ G.Adj w (d i))
  have hmem_idxD : ∀ (w : V) (i : Fin 5), i ∈ idxD w ↔ G.Adj w (d i) := fun w i ↦ by
    simp [idxD]
  have hidxD_card_eq : ∀ w : V, (D.filter (G.Adj w ·)).card = (idxD w).card := by
    intro w
    have himg : D.filter (G.Adj w ·) = (idxD w).image d := by
      ext v
      simp only [D, idxD, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨i, hv⟩, hadj⟩ ↦ ⟨i, hv ▸ hadj, hv⟩, fun ⟨i, hadj, hv⟩ ↦ ⟨⟨i, hv⟩, hv ▸ hadj⟩⟩
    rw [himg, Finset.card_image_of_injective _ hd_inj]
  have hdegD_le_two : ∀ w ∈ W, (idxD w).card ≤ 2 := fun w hw ↦
    fin5_card_le_two_of_no_step_two (idxD w) fun i ⟨h1, h2⟩ ↦
      hno_w_step2 w hw i ⟨(hmem_idxD w i).mp h1, (hmem_idxD w (i + 2)).mp h2⟩
  have hsum_degD : ∑ w ∈ W, (idxD w).card = 10 := by
    have h1 : ∑ w ∈ W, (idxD w).card = ∑ w ∈ W, (D.filter (G.Adj w ·)).card :=
      Finset.sum_congr rfl fun w _ ↦ (hidxD_card_eq w).symm
    have h2 : ∑ w ∈ W, (D.filter (G.Adj w ·)).card = ∑ v ∈ D, (W.filter (G.Adj v ·)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by simp [G.adj_comm]
    rw [h1, h2, show D = Finset.univ.image d from rfl, Finset.sum_image (fun _ _ _ _ h ↦ hd_inj h),
      Finset.sum_congr rfl fun i _ ↦ hd_degW i, Finset.sum_const, smul_eq_mul]
    decide
  let W₂ : Finset V := W.filter (fun w ↦ (idxD w).card = 2)
  let W₁ : Finset V := W \ W₂
  have hW₂_indep : ∀ u₁ ∈ W₂, ∀ u₂ ∈ W₂, ¬ G.Adj u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hadj
    have hne : u₁ ≠ u₂ := G.ne_of_adj hadj
    obtain ⟨hu₁W, hc₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨hu₂W, hc₂⟩ := Finset.mem_filter.mp hu₂
    obtain ⟨i, hi_eq⟩ := fin5_pair_consec_of_card_two_no_step_two (idxD u₁) hc₁ fun k ⟨h1, h2⟩ ↦
      hno_w_step2 u₁ hu₁W k ⟨(hmem_idxD u₁ k).mp h1, (hmem_idxD u₁ (k + 2)).mp h2⟩
    obtain ⟨j, hj_eq⟩ := fin5_pair_consec_of_card_two_no_step_two (idxD u₂) hc₂ fun k ⟨h1, h2⟩ ↦
      hno_w_step2 u₂ hu₂W k ⟨(hmem_idxD u₂ k).mp h1, (hmem_idxD u₂ (k + 2)).mp h2⟩
    have hu₁_i : G.Adj u₁ (d i) := (hmem_idxD u₁ i).mp (by rw [hi_eq]; simp)
    have hu₁_i1 : G.Adj u₁ (d (i + 1)) := (hmem_idxD u₁ (i + 1)).mp (by rw [hi_eq]; simp)
    have hu₂_j : G.Adj u₂ (d j) := (hmem_idxD u₂ j).mp (by rw [hj_eq]; simp)
    have hu₂_j1 : G.Adj u₂ (d (j + 1)) := (hmem_idxD u₂ (j + 1)).mp (by rw [hj_eq]; simp)
    have hij_ne : j ≠ i := fun h ↦ hc3 u₁ u₂ (d i) hadj (h ▸ hu₂_j) hu₁_i.symm
    rcases fin5_sub_cases hij_ne.symm with rfl | rfl | heq | heq
    · exact hc3 u₁ u₂ (d (i + 1)) hadj hu₂_j hu₁_i1.symm
    · exact hno_edge_W_step1 u₁ hu₁W u₂ hu₂W hne hadj (i + 1) hu₁_i1
        (by rw [show i + 1 + 1 = i + 2 from by fin_cases i <;> decide]; exact hu₂_j)
    · exact hc3 u₁ u₂ (d (j + 1)) hadj hu₂_j1 (heq ▸ hu₁_i).symm
    · exact hno_edge_W_step1 u₂ hu₂W u₁ hu₁W hne.symm hadj.symm (j + 1) hu₂_j1
        (by rw [show j + 1 + 1 = i from by subst heq; fin_cases j <;> decide]; exact hu₁_i)
  have hdeg_split : ∀ w ∈ W, (idxD w).card + (W.filter (G.Adj w ·)).card = 3 := by
    intro w hw
    rw [← hidxD_card_eq w, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 ↦
      hnotD_of_W v (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1)]
    have hunion : D.filter (G.Adj w ·) ∪ W.filter (G.Adj w ·) = G.neighborFinset w := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
      refine ⟨fun h ↦ h.elim And.right And.right, fun hadj ↦ ?_⟩
      by_cases hvD : v ∈ D
      · exact Or.inl ⟨hvD, hadj⟩
      · refine Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvCD ↦ ?_⟩, hadj⟩
        exact (Finset.mem_union.mp hvCD).elim (fun hvC ↦ hno_CW w hw v hvC hadj) hvD
    rw [hunion, G.card_neighborFinset_eq_degree, hreg w]
  have hW₂_degW₁ : ∀ u ∈ W₂, (W₁.filter (G.Adj u ·)).card = 1 := by
    intro u hu
    obtain ⟨huW, hc₂⟩ := Finset.mem_filter.mp hu
    have hsub : W₁.filter (G.Adj u ·) = W.filter (G.Adj u ·) := by
      ext v
      simp only [W₁, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hvW, _⟩, hadj⟩ ↦ ⟨hvW, hadj⟩,
        fun ⟨hvW, hadj⟩ ↦ ⟨⟨hvW, fun hvW₂ ↦ hW₂_indep u hu v hvW₂ hadj⟩, hadj⟩⟩
    rw [hsub]; have := hdeg_split u huW; omega
  have hW_split : W = W₂ ∪ W₁ := (Finset.union_sdiff_of_subset (Finset.filter_subset _ W)).symm
  have hW_disj : Disjoint W₂ W₁ := Finset.sdiff_disjoint.symm
  have hW₁_degD_le_one : ∀ z ∈ W₁, (idxD z).card ≤ 1 := by
    intro z hz
    obtain ⟨hzW, hznW₂⟩ := Finset.mem_sdiff.mp hz
    have hle2 := hdegD_le_two z hzW
    have hne2 : (idxD z).card ≠ 2 := fun h2 ↦ hznW₂ (Finset.mem_filter.mpr ⟨hzW, h2⟩)
    omega
  have hsum_split : 10 = 2 * W₂.card + ∑ z ∈ W₁, (idxD z).card := by
    have hs := hsum_degD.symm
    rw [hW_split, Finset.sum_union hW_disj,
      show ∑ u ∈ W₂, (idxD u).card = ∑ _u ∈ W₂, 2 from
        Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2,
      Finset.sum_const, smul_eq_mul, mul_comm] at hs
    exact hs
  have hcards_sum : W₂.card + W₁.card = 6 := by
    have hc := hW_card
    rw [hW_split, Finset.card_union_of_disjoint hW_disj] at hc
    exact hc
  have hsum_W₁_le : ∑ z ∈ W₁, (idxD z).card ≤ W₁.card := by
    calc ∑ z ∈ W₁, (idxD z).card ≤ ∑ _z ∈ W₁, 1 := Finset.sum_le_sum hW₁_degD_le_one
      _ = W₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hedges_W₂W₁ : W₂.card = ∑ z ∈ W₁, (W₂.filter (G.Adj z ·)).card := by
    calc W₂.card = ∑ _u ∈ W₂, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ u ∈ W₂, (W₁.filter (G.Adj u ·)).card :=
          Finset.sum_congr rfl fun u hu ↦ (hW₂_degW₁ u hu).symm
      _ = ∑ z ∈ W₁, (W₂.filter (G.Adj z ·)).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]
  have hW₁_degW₂_le : ∀ z ∈ W₁, (W₂.filter (G.Adj z ·)).card + (idxD z).card ≤ 3 := by
    intro z hz
    have hzW : z ∈ W := (Finset.mem_sdiff.mp hz).1
    have hle : (W₂.filter (G.Adj z ·)).card ≤ (W.filter (G.Adj z ·)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ W))
    have := hdeg_split z hzW; omega
  have hW₂_eq_4 : W₂.card = 4 := by
    have hge4 : 4 ≤ W₂.card := by omega
    have hle6 : W₂.card ≤ 6 := by omega
    interval_cases hc2 : W₂.card
    · rfl
    · obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp (by omega : W₁.card = 1)
      have he := hedges_W₂W₁
      rw [hz₀_eq, Finset.sum_singleton] at he
      have := hW₁_degW₂_le z₀ (hz₀_eq ▸ Finset.mem_singleton_self z₀)
      omega
    · have hW₁_emp : W₁ = ∅ := Finset.card_eq_zero.mp (by omega : W₁.card = 0)
      have he := hedges_W₂W₁
      rw [hW₁_emp, Finset.sum_empty] at he
      omega
  obtain ⟨z₁, z₂, hz₁₂, hW₁_pair⟩ := Finset.card_eq_two.mp (by omega : W₁.card = 2)
  have hz₁_W₁ : z₁ ∈ W₁ := by rw [hW₁_pair]; simp
  have hz₂_W₁ : z₂ ∈ W₁ := by rw [hW₁_pair]; simp
  have hsum_pair_D : (idxD z₁).card + (idxD z₂).card = 2 := by
    have hs : ∑ z ∈ W₁, (idxD z).card = 2 := by omega
    rwa [hW₁_pair, Finset.sum_pair hz₁₂] at hs
  have hz₁_D_le1 := hW₁_degD_le_one z₁ hz₁_W₁
  have hz₂_D_le1 := hW₁_degD_le_one z₂ hz₂_W₁
  have hz₁_D_eq1 : (idxD z₁).card = 1 := by omega
  have hz₂_D_eq1 : (idxD z₂).card = 1 := by omega
  have hsum_pair_W₂ : (W₂.filter (G.Adj z₁ ·)).card + (W₂.filter (G.Adj z₂ ·)).card = 4 := by
    have he := hedges_W₂W₁
    rw [hW₂_eq_4, hW₁_pair, Finset.sum_pair hz₁₂] at he
    exact he.symm
  have hz₁_W₂_eq2 : (W₂.filter (G.Adj z₁ ·)).card = 2 := by
    have := hW₁_degW₂_le z₁ hz₁_W₁; have := hW₁_degW₂_le z₂ hz₂_W₁; omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hz₁_D_eq1
  have hz₁_di₀ : G.Adj z₁ (d i₀) := (hmem_idxD z₁ i₀).mp (by rw [hi₀_eq]; simp)
  obtain ⟨u₁, u₂, hu₁₂, hu_pair⟩ := Finset.card_eq_two.mp hz₁_W₂_eq2
  obtain ⟨hu₁_W₂, hz₁u₁⟩ := Finset.mem_filter.mp (by rw [hu_pair]; simp : u₁ ∈ _)
  obtain ⟨hu₂_W₂, hz₁u₂⟩ := Finset.mem_filter.mp (by rw [hu_pair]; simp : u₂ ∈ _)
  have hz₁W : z₁ ∈ W := (Finset.mem_sdiff.mp hz₁_W₁).1
  have hidxD_of_adj_z₁ : ∀ u ∈ W₂, G.Adj z₁ u → idxD u = {i₀ + 2, i₀ + 3} := by
    intro u huW₂ hzu
    obtain ⟨huW, hu_c2⟩ := Finset.mem_filter.mp huW₂
    have hzu_ne : z₁ ≠ u := G.ne_of_adj hzu
    have hsub : idxD u ⊆ {i₀ + 2, i₀ + 3} := by
      intro k hk
      have hudk : G.Adj u (d k) := (hmem_idxD u k).mp hk
      have hne0 : k ≠ i₀ := fun h ↦ hc3 z₁ u (d i₀) hzu (h ▸ hudk) hz₁_di₀.symm
      rcases fin5_sub_cases hne0.symm with rfl | rfl | heq | heq
      · exact False.elim (hno_edge_W_step1 z₁ hz₁W u huW hzu_ne hzu i₀ hz₁_di₀ hudk)
      · simp
      · exact False.elim (hno_edge_W_step1 u huW z₁ hz₁W hzu_ne.symm hzu.symm k hudk
          (heq ▸ hz₁_di₀))
      · rw [show k = i₀ + 3 from by subst heq; fin_cases k <;> decide]; simp
    have hcard_pair : ({i₀ + 2, i₀ + 3} : Finset (Fin 5)).card = 2 :=
      Finset.card_pair (fin5_ne_of_add (by decide))
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hidx₁ := hidxD_of_adj_z₁ u₁ hu₁_W₂ hz₁u₁
  have hidx₂ := hidxD_of_adj_z₁ u₂ hu₂_W₂ hz₁u₂
  exact hc4 u₁ (d (i₀ + 2)) u₂ (d (i₀ + 3)) hu₁₂
    (fun h ↦ fin5_ne_of_add (i := i₀) (by decide : (2 : Fin 5) ≠ 3) (hd_inj h))
    ((hmem_idxD u₁ (i₀ + 2)).mp (by rw [hidx₁]; simp))
    ((hmem_idxD u₂ (i₀ + 2)).mp (by rw [hidx₂]; simp)).symm
    ((hmem_idxD u₂ (i₀ + 3)).mp (by rw [hidx₂]; simp))
    ((hmem_idxD u₁ (i₀ + 3)).mp (by rw [hidx₁]; simp)).symm

/-- No finite partial linear `3`-symmetric configuration on `16` points is triangle-free
(`v ≠ 16`). -/
theorem card_points_ne_sixteen_of_hasNoTriangles {P L : Type*} [Membership P L]
    [Fintype P] [Finite L] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3]
    (hnt : Configuration.HasNoTriangles P L) : Fintype.card P ≠ 16 := by
  classical
  cases nonempty_fintype L
  intro hcardP
  have hcardL : Fintype.card L = 16 :=
    (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
      (P := P) (L := L) (k := 3) (by decide)).symm.trans hcardP
  let φ : P → L := fun p ↦ (existsUnique_far_line_of_card_sixteen hnt hcardL p).choose
  let ψ : L → P := fun l ↦ (existsUnique_far_point_of_card_sixteen hnt hcardP l).choose
  have hφ_far : ∀ p : P, Far p (φ p) :=
    fun p ↦ (existsUnique_far_line_of_card_sixteen hnt hcardL p).choose_spec.1
  have hφ_uniq : ∀ (p : P) (l : L), Far p l → l = φ p :=
    fun p l h ↦ (existsUnique_far_line_of_card_sixteen hnt hcardL p).choose_spec.2 l h
  have hψ_far : ∀ l : L, Far (ψ l) l :=
    fun l ↦ (existsUnique_far_point_of_card_sixteen hnt hcardP l).choose_spec.1
  have hψ_uniq : ∀ (l : L) (p : P), Far p l → p = ψ l :=
    fun l p h ↦ (existsUnique_far_point_of_card_sixteen hnt hcardP l).choose_spec.2 p h
  have hψφ : ∀ p : P, ψ (φ p) = p := fun p ↦ (hψ_uniq (φ p) p (hφ_far p)).symm
  have hφψ : ∀ l : L, φ (ψ l) = l := fun l ↦ (hφ_uniq (ψ l) l (hψ_far l)).symm
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hψφ
  have hψ_inj : Function.Injective ψ := Function.LeftInverse.injective hφψ
  have hmem_imp : ∀ (p : P) (l : L), p ∈ l → ψ l ∈ φ p := by
    intro p l hpl
    obtain ⟨x, hxφ, hxfar⟩ := exists_mem_far_of_incident hnt hcardP hcardL (hφ_far p) hpl
    exact (hψ_uniq l x hxfar) ▸ hxφ
  have hmem_iff : ∀ (p : P) (l : L), p ∈ l ↔ ψ l ∈ φ p := by
    intro p l
    refine ⟨hmem_imp p l, fun hψmem ↦ ?_⟩
    let Lp : Finset L := Finset.univ.filter (p ∈ ·)
    let ptsφ : Finset P := Finset.univ.filter (· ∈ φ p)
    have hsub : Lp.image ψ ⊆ ptsφ := fun x hx ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_imp p m (Finset.mem_filter.mp hm).2⟩
    have himg_eq : Lp.image ψ = ptsφ := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ hψ_inj, card_linesThrough p, card_ptsOn (φ p)])
    have hψ_in : ψ l ∈ Lp.image ψ := by
      rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψmem⟩
    obtain ⟨m, hm, hψeq⟩ := Finset.mem_image.mp hψ_in
    exact (hψ_inj hψeq) ▸ (Finset.mem_filter.mp hm).2
  have hsymm_φ : ∀ p q : P, p ∈ φ q ↔ q ∈ φ p := fun p q ↦ by rw [hmem_iff p (φ q), hψφ q]
  let Gφ : SimpleGraph P :=
    { Adj := fun p q ↦ p ∈ φ q
      symm := ⟨fun p q h ↦ (hsymm_φ p q).mp h⟩
      loopless := ⟨fun p h ↦ not_mem_of_far (hφ_far p) h⟩ }
  have hGφ_reg : Gφ.IsRegularOfDegree 3 := by
    intro p
    rw [← Gφ.card_neighborFinset_eq_degree]
    have hnb : Gφ.neighborFinset p = Finset.univ.filter (· ∈ φ p) := by
      ext q; simp [Gφ.mem_neighborFinset, Gφ, hsymm_φ p q]
    rw [hnb, card_ptsOn (φ p)]
  have hGφ_c3 : ∀ x y z : P, Gφ.Adj x y → Gφ.Adj y z → Gφ.Adj z x → False :=
    fun x y z hxy hyz hzx ↦ hφ_far z x ((hsymm_φ z x).mp hzx) (φ y) ((hsymm_φ y z).mp hyz) hxy
  have hGφ_c4 : ∀ w x y z : P, w ≠ y → x ≠ z →
      Gφ.Adj w x → Gφ.Adj x y → Gφ.Adj y z → Gφ.Adj z w → False :=
    fun w x y z hwy hxz hwx hxy hyz hzw ↦ hxz (hφ_inj
      (Configuration.PartialLinear.eq_of_ne_point hwy hwx ((hsymm_φ x y).mp hxy)
        ((hsymm_φ z w).mp hzw) hyz))
  have hGφ_c6 : ∀ c : Fin 6 → P, Function.Injective c →
      (∀ i : Fin 6, Gφ.Adj (c i) (c (i + 1))) → False := fun c hcinj hcadj ↦
    ((Configuration.hasNoTriangles_iff P L).mp hnt)
      (c 0) (c 2) (c 4) (φ (c 1)) (φ (c 3)) (φ (c 5))
      (fun h ↦ absurd (hcinj h) (by decide)) (fun h ↦ absurd (hcinj h) (by decide))
      (fun h ↦ absurd (hcinj h) (by decide)) (fun h ↦ absurd (hcinj (hφ_inj h)) (by decide))
      (fun h ↦ absurd (hcinj (hφ_inj h)) (by decide))
      (fun h ↦ absurd (hcinj (hφ_inj h)) (by decide))
      (hcadj 0) ((hsymm_φ (c 1) (c 2)).mp (hcadj 1)) (hcadj 2)
      ((hsymm_φ (c 3) (c 4)).mp (hcadj 3)) (hcadj 4) ((hsymm_φ (c 5) (c 0)).mp (hcadj 5))
  exact false_of_cubic_card_16_no_c3_c4_c6 hcardP hGφ_reg hGφ_c3 hGφ_c4 hGφ_c6

/-- No finite `3`-regular bipartite simple graph of extended girth at least `8` has `32`
vertices. -/
theorem not_exists_cubic_bipartite_eight_le_egirth_card_32 {V : Type*} {G : SimpleGraph V}
    [Fintype V] [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) (hg : 8 ≤ G.egirth) : Fintype.card V ≠ 32 := by
  classical
  intro hcard32
  let col := coloringBoolOfIsBipartite hbip
  have hg6 : 6 ≤ G.egirth := le_trans (by decide : (6 : ℕ∞) ≤ 8) hg
  have _ : Configuration.PartialLinear (BipPoint col) (BipLine col) :=
    partialLinear_of_six_le_egirth col hg6
  have _ : Configuration.IsSymmetricConfig (BipPoint col) (BipLine col) 3 :=
    isSymmetricConfig_of_isRegularOfDegree_three col hreg
  have hnt : Configuration.HasNoTriangles (BipPoint col) (BipLine col) :=
    (hasNoTriangles_iff_eight_le_egirth col hg6).mpr hg
  have hcardP : Fintype.card (BipPoint col) = 16 := fintypeCard_bipPoint hreg col hcard32
  exact card_points_ne_sixteen_of_hasNoTriangles hnt hcardP

end OrderSixteenImpossibility

end Papers.arxiv_2108_06795

end
