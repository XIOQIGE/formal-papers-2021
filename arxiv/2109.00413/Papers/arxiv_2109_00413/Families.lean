module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gemma Rosell-Tarragó, Albert Díaz-Guilera,
   "Quasi-symmetries in complex networks: a dynamical model approach", arXiv:2109.00413 (v1),
   https://arxiv.org/abs/2109.00413, DOI: https://doi.org/10.1093/comnet/cnab025. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00413.KuramotoPhases
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree

/-!
# Double-Edge Swaps and Regular / Symmetric Network Families

Formalizes Subsection 3.1 (Fig. 4) and Subsection 3.2.1 (`subsubsec:degree`) of Rosell-Tarragó &
Díaz-Guilera (arXiv:2109.00413v1):
- Degree-preserving double-edge swaps `doubleEdgeSwap G x y u v` deleting `{x, y}` and `{u, v}` and
  inserting `{x, u}` and `{y, v}`, together with the 7-vertex Fig. 4(a)–(b) network showing that
  double-edge swaps preserve all vertex degrees while breaking automorphism orbits (Section 3.1).
- Complete graphs `K_N`: transitive `Aut(K_N)` action (`completeGraph_sameOrbit`) and identically
  zero reduced steady-state phases (`completeGraph_reducedPhase_zero`, Section 3.2.1(1)).
- Circulant graphs `SimpleGraph.circulantGraph s` and cycle graphs `SimpleGraph.cycleGraph (n + 1)`:
  translation automorphisms, vertex transitivity, regularity, and delta-like zero reduced phases
  (Section 3.2.1(2)).
- Balanced trees `G(r, h)` (`balancedTreeConst r h hr`): vertex count
  `∑ k ∈ range (h + 1), r ^ k = (r ^ (h + 1) - 1) / (r - 1)`, exact orbit characterization
  `SameOrbit ↔ u.level = v.level` for `2 ≤ r`, orbit count `h + 1`, orbit sizes `r ^ k`, the
  same-level pair count identity
  `∑_{k=1}^h r^k (r^k - 1) / 2 = r (r^h - 1)(r^{h+1} - 1) / (2(r^2 - 1))`,
  the `h(h + 1) / 2 + 1` level-pair class count, the `r = 1` boundary case, and the concrete
  `(h = 3, r = 2)` and `(h = 3, r = 3)` witnesses (Section 3.2.1(3)).

## Main declarations

- `Papers.arxiv_2109_00413.doubleEdgeSwap`, `doubleEdgeSwap_degree_eq`,
  `fig4aGraph`, `fig4bGraph`, `fig4bGraph_degree_eq`, `fig4aGraph_sameOrbit_three_six`,
  `fig4bGraph_not_sameOrbit_three_six`
- `Papers.arxiv_2109_00413.completeGraph_autOfPerm`, `completeGraph_sameOrbit`,
  `completeGraph_reducedPhase_zero`, `completeGraph_phaseDiff_zero`
- `Papers.arxiv_2109_00413.circulantGraph_translateIso`, `circulantGraph_sameOrbit`,
  `circulantGraph_degree_eq`, `circulantGraph_reducedPhase_zero`, `cycleGraph_sameOrbit`,
  `cycleGraph_reducedPhase_zero`
- `Papers.arxiv_2109_00413.constBranching`, `balancedTreeConst`,
  `card_balancedTreeConst_eq_sum`, `card_balancedTreeConst_closed`,
  `balancedTreeConst_sameOrbit_iff`, `card_balancedTreeConst_orbitQuotient`,
  `card_balancedTreeConst_orbitOf`, `balancedTree_sameLevelPairs_closed`,
  `balancedTreeConst_boundary_r_one`, `balancedTreeConst_witness_three_two`,
  `balancedTreeConst_witness_three_three`

## Source correspondence

- `subsec:BuildingQuasi-symmetries` (Fig. 4(a)–(b)): `doubleEdgeSwap`, `doubleEdgeSwap_degree_eq`,
  `fig4aGraph`, `fig4bGraph`, `fig4bGraph_degree_eq`, `fig4aGraph_sameOrbit_three_six`,
  `fig4bGraph_not_sameOrbit_three_six`.
- `subsubsec:degree` (Regular Networks, items 1–3): `completeGraph_*`, `circulantGraph_*`,
  `cycleGraph_*`, `balancedTreeConst*`, `balancedTree_sameLevelPairs_closed`.

## Formalization Notes

- In Subsection 3.2.1(3), the orbit count formula `h + 1` and level-orbit identification require
  branching factor `2 ≤ r`; for `r = 1` and `h ≥ 1`, `G(1, h)` is the path graph `P_{h+1}` whose
  reflection symmetry identifies levels `k` and `h - k` (`balancedTreeConst_boundary_r_one`).
-/

public section

namespace Papers.arxiv_2109_00413

open Finset

section DoubleEdgeSwap

/-- Double-edge swap on a simple graph `G`: deletes edges `{x, y}` and `{u, v}` and inserts
edges `{x, u}` and `{y, v}` (Section 3.1, Fig. 4(b)). -/
def doubleEdgeSwap {V : Type*} (G : SimpleGraph V) (x y u v : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
      ((G.Adj a b ∧ s(a, b) ≠ s(x, y) ∧ s(a, b) ≠ s(u, v)) ∨
        s(a, b) = s(x, u) ∨ s(a, b) = s(y, v))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨hadj, h1, h2⟩ | hxu | hyv
    · exact Or.inl ⟨hadj.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
    · exact Or.inr (Or.inl (by rwa [Sym2.eq_swap]))
    · exact Or.inr (Or.inr (by rwa [Sym2.eq_swap]))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem doubleEdgeSwap_def {V : Type*} (G : SimpleGraph V) (x y u v : V) :
    doubleEdgeSwap G x y u v =
      { Adj := fun a b ↦
          a ≠ b ∧
            ((G.Adj a b ∧ s(a, b) ≠ s(x, y) ∧ s(a, b) ≠ s(u, v)) ∨
              s(a, b) = s(x, u) ∨ s(a, b) = s(y, v))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
          rcases h.2 with ⟨hadj, h1, h2⟩ | hxu | hyv
          · exact Or.inl ⟨hadj.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
          · exact Or.inr (Or.inl (by rwa [Sym2.eq_swap]))
          · exact Or.inr (Or.inr (by rwa [Sym2.eq_swap]))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp]
theorem doubleEdgeSwap_adj_iff {V : Type*} (G : SimpleGraph V) (x y u v a b : V) :
    (doubleEdgeSwap G x y u v).Adj a b ↔
      a ≠ b ∧
        ((G.Adj a b ∧ s(a, b) ≠ s(x, y) ∧ s(a, b) ≠ s(u, v)) ∨
          s(a, b) = s(x, u) ∨ s(a, b) = s(y, v)) :=
  Iff.rfl

instance instDecidableRelDoubleEdgeSwapAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y u v : V) :
    DecidableRel (doubleEdgeSwap G x y u v).Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧
    ((G.Adj a b ∧ s(a, b) ≠ s(x, y) ∧ s(a, b) ≠ s(u, v)) ∨
      s(a, b) = s(x, u) ∨ s(a, b) = s(y, v))))

private lemma neighborFinset_doubleEdgeSwap_fst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y u v : V}
    (hxy_ne : x ≠ y) (hxu_ne : x ≠ u) (hxv_ne : x ≠ v) (hyu_ne : y ≠ u) :
    (doubleEdgeSwap G x y u v).neighborFinset x = insert u ((G.neighborFinset x).erase y) := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, doubleEdgeSwap_adj_iff, Finset.mem_insert,
    Finset.mem_erase, ne_eq, Sym2.eq_iff, true_and]
  constructor
  · rintro ⟨hxz, (⟨hadj, h1, _⟩ | (rfl | ⟨hxu', _⟩) | (⟨hxy', _⟩ | ⟨hxv', _⟩))⟩
    · exact Or.inr ⟨fun hzy ↦ h1 (Or.inl hzy), hadj⟩
    · exact Or.inl rfl
    · exact False.elim (hxu_ne hxu')
    · exact False.elim (hxy_ne hxy')
    · exact False.elim (hxv_ne hxv')
  · rintro (rfl | ⟨hzy, hadj⟩)
    · exact ⟨hxu_ne, Or.inr (Or.inl (Or.inl rfl))⟩
    · refine ⟨hadj.ne, Or.inl ⟨hadj, ?_, ?_⟩⟩
      · rintro (rfl | ⟨hxy', _⟩)
        · exact hzy rfl
        · exact hxy_ne hxy'
      · rintro (⟨hxu', _⟩ | ⟨hxv', _⟩)
        · exact hxu_ne hxu'
        · exact hxv_ne hxv'

private lemma card_insert_erase_eq {V : Type*} [DecidableEq V] (S : Finset V) {a b : V}
    (ha : a ∈ S) (hb : b ∉ S) :
    (insert b (S.erase a)).card = S.card := by
  have hb_erase : b ∉ S.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hb_erase, Finset.card_erase_of_mem ha]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private lemma degree_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (w : V) :
    G₁.degree w = G₂.degree w := by
  rw [← G₁.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree]
  congr 1
  ext z
  simp [h]

/-- **Section 3.1**: a double-edge swap replacing disjoint edges `{x, y}` and `{u, v}` with
non-edges `{x, u}` and `{y, v}` preserves the degree of every vertex `w`. -/
theorem doubleEdgeSwap_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y u v : V}
    (hxy_ne : x ≠ y) (huv_ne : u ≠ v) (hxu_ne : x ≠ u) (hyv_ne : y ≠ v)
    (hxv_ne : x ≠ v) (hyu_ne : y ≠ u)
    (hxy : G.Adj x y) (huv : G.Adj u v) (hnxu : ¬ G.Adj x u) (hnyv : ¬ G.Adj y v)
    (w : V) :
    (doubleEdgeSwap G x y u v).degree w = G.degree w := by
  have hswap1 : doubleEdgeSwap G x y u v = doubleEdgeSwap G y x v u := by
    ext a b
    simp only [doubleEdgeSwap_adj_iff]
    rw [Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := u) (b := v)]
    tauto
  have hswap2 : doubleEdgeSwap G x y u v = doubleEdgeSwap G u v x y := by
    ext a b
    simp only [doubleEdgeSwap_adj_iff]
    rw [Sym2.eq_swap (a := x) (b := u), Sym2.eq_swap (a := y) (b := v)]
    tauto
  have hswap3 : doubleEdgeSwap G x y u v = doubleEdgeSwap G v u y x := by
    ext a b
    simp only [doubleEdgeSwap_adj_iff]
    rw [Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := u) (b := v),
      Sym2.eq_swap (a := x) (b := u), Sym2.eq_swap (a := y) (b := v)]
    tauto
  by_cases hwx : w = x
  · subst hwx
    rw [← (doubleEdgeSwap G w y u v).card_neighborFinset_eq_degree,
      ← G.card_neighborFinset_eq_degree,
      neighborFinset_doubleEdgeSwap_fst G hxy_ne hxu_ne hxv_ne hyu_ne]
    exact card_insert_erase_eq _ ((G.mem_neighborFinset _ _).mpr hxy)
      (fun h ↦ hnxu ((G.mem_neighborFinset _ _).mp h))
  · by_cases hwy : w = y
    · subst hwy
      rw [degree_congr hswap1 w, ← (doubleEdgeSwap G w x v u).card_neighborFinset_eq_degree,
        ← G.card_neighborFinset_eq_degree,
        neighborFinset_doubleEdgeSwap_fst G hxy_ne.symm hyv_ne hyu_ne hxv_ne]
      exact card_insert_erase_eq _ ((G.mem_neighborFinset _ _).mpr hxy.symm)
        (fun h ↦ hnyv ((G.mem_neighborFinset _ _).mp h))
    · by_cases hwu : w = u
      · subst hwu
        rw [degree_congr hswap2 w, ← (doubleEdgeSwap G w v x y).card_neighborFinset_eq_degree,
          ← G.card_neighborFinset_eq_degree,
          neighborFinset_doubleEdgeSwap_fst G huv_ne hxu_ne.symm hyu_ne.symm hxv_ne.symm]
        exact card_insert_erase_eq _ ((G.mem_neighborFinset _ _).mpr huv)
          (fun h ↦ hnxu (((G.mem_neighborFinset _ _).mp h).symm))
      · by_cases hwv : w = v
        · subst hwv
          rw [degree_congr hswap3 w, ← (doubleEdgeSwap G w u y x).card_neighborFinset_eq_degree,
            ← G.card_neighborFinset_eq_degree,
            neighborFinset_doubleEdgeSwap_fst G huv_ne.symm hyv_ne.symm hxv_ne.symm hyu_ne.symm]
          exact card_insert_erase_eq _ ((G.mem_neighborFinset _ _).mpr huv.symm)
            (fun h ↦ hnyv (((G.mem_neighborFinset _ _).mp h).symm))
        · rw [← (doubleEdgeSwap G x y u v).card_neighborFinset_eq_degree,
            ← G.card_neighborFinset_eq_degree]
          congr 1
          ext z
          simp only [SimpleGraph.mem_neighborFinset, doubleEdgeSwap_adj_iff, ne_eq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, (⟨hadj, _, _⟩ | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))⟩
            · exact hadj
            · exact False.elim (hwx h1)
            · exact False.elim (hwu h1)
            · exact False.elim (hwy h1)
            · exact False.elim (hwv h1)
          · intro hadj
            refine ⟨hadj.ne, Or.inl ⟨hadj, ?_, ?_⟩⟩
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hwx h1
              · exact hwy h1
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hwu h1
              · exact hwv h1

/-- The 7-vertex network from Fig. 4(a): a triangle `{0, 1, 2}` (`x = 2`) joined at `x` to a
5-cycle `2(x) — 3(v) — 4(u) — 5 — 6(y) — 2(x)`, possessing four automorphism orbits. -/
def fig4aGraph : SimpleGraph (Fin 7) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2)) ∨
    (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
    (a = 2 ∧ (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 6)) ∨
    (a = 3 ∧ (b = 2 ∨ b = 4)) ∨
    (a = 4 ∧ (b = 3 ∨ b = 5)) ∨
    (a = 5 ∧ (b = 4 ∨ b = 6)) ∨
    (a = 6 ∧ (b = 5 ∨ b = 2))
  symm := ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨fun a ↦ by fin_cases a <;> decide⟩

instance : DecidableRel fig4aGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable (
    (a = 0 ∧ (b = 1 ∨ b = 2)) ∨
    (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
    (a = 2 ∧ (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 6)) ∨
    (a = 3 ∧ (b = 2 ∨ b = 4)) ∨
    (a = 4 ∧ (b = 3 ∨ b = 5)) ∨
    (a = 5 ∧ (b = 4 ∨ b = 6)) ∨
    (a = 6 ∧ (b = 5 ∨ b = 2))))

/-- The double-edge swapped network from Fig. 4(b), obtained from `fig4aGraph` by swapping
`{(x, y), (u, v)} = {(2, 6), (4, 3)}` into `{(x, u), (y, v)} = {(2, 4), (6, 3)}`. -/
def fig4bGraph : SimpleGraph (Fin 7) :=
  doubleEdgeSwap fig4aGraph 2 6 4 3

theorem fig4bGraph_def : fig4bGraph = doubleEdgeSwap fig4aGraph 2 6 4 3 := by rfl

instance : DecidableRel fig4bGraph.Adj := fun a b ↦
  decidable_of_iff ((doubleEdgeSwap fig4aGraph 2 6 4 3).Adj a b) (by rw [fig4bGraph_def])

/-- In Fig. 4(b), every vertex retains its exact degree from Fig. 4(a). -/
theorem fig4bGraph_degree_eq (w : Fin 7) : fig4bGraph.degree w = fig4aGraph.degree w := by
  rw [degree_congr fig4bGraph_def w]
  exact doubleEdgeSwap_degree_eq fig4aGraph (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) w

private def fig4aFlipEquiv : Equiv.Perm (Fin 7) where
  toFun := ![1, 0, 2, 6, 5, 4, 3]
  invFun := ![1, 0, 2, 6, 5, 4, 3]
  left_inv := by decide
  right_inv := by decide

/-- In Fig. 4(a), vertices `3` (`v`) and `6` (`y`) are equivalent under reflection symmetry. -/
theorem fig4aGraph_sameOrbit_three_six : SameOrbit fig4aGraph 3 6 := by
  rw [sameOrbit_iff]
  refine ⟨⟨fig4aFlipEquiv, ?_⟩, rfl⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

/-- After the double-edge swap in Fig. 4(b), vertices `3` (`v`) and `6` (`y`) no longer lie in
the same automorphism orbit (`3` has a degree-4 neighbor `2`, while `6` does not). -/
theorem fig4bGraph_not_sameOrbit_three_six : ¬ SameOrbit fig4bGraph 3 6 := by
  rw [sameOrbit_iff]
  rintro ⟨σ, hσ⟩
  have hadj32 : fig4bGraph.Adj 3 2 := by decide
  have hadj6 : fig4bGraph.Adj 6 (σ 2) := by
    rw [← hσ]
    exact σ.map_adj_iff.mpr hadj32
  have hdeg2 : fig4bGraph.degree (σ 2) = 4 := by
    rw [σ.degree_eq 2]
    decide
  have h7 : ∀ k : Fin 7, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by decide
  have hcases : σ 2 = 3 ∨ σ 2 = 5 := by
    rcases h7 (σ 2) with h | h | h | h | h | h | h
    all_goals rw [h] at hadj6 ⊢
    · exact False.elim ((by decide : ¬ fig4bGraph.Adj 6 0) hadj6)
    · exact False.elim ((by decide : ¬ fig4bGraph.Adj 6 1) hadj6)
    · exact False.elim ((by decide : ¬ fig4bGraph.Adj 6 2) hadj6)
    · exact Or.inl rfl
    · exact False.elim ((by decide : ¬ fig4bGraph.Adj 6 4) hadj6)
    · exact Or.inr rfl
    · exact False.elim ((by decide : ¬ fig4bGraph.Adj 6 6) hadj6)
  rcases hcases with h3 | h5
  · rw [h3] at hdeg2; revert hdeg2; decide
  · rw [h5] at hdeg2; revert hdeg2; decide

end DoubleEdgeSwap

section CompleteGraphs

/-- Every permutation of `V` is a graph automorphism of the complete graph `⊤ : SimpleGraph V`. -/
def completeGraph_autOfPerm {V : Type*} (σ : Equiv.Perm V) :
    (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) where
  toEquiv := σ
  map_rel_iff' := σ.injective.ne_iff

/-- **Section 3.2.1(1)**: all vertices of a complete graph `⊤` lie in a single orbit. -/
theorem completeGraph_sameOrbit {V : Type*} (u v : V) :
    SameOrbit (⊤ : SimpleGraph V) u v := by
  classical
  exact (sameOrbit_iff _).mpr
    ⟨completeGraph_autOfPerm (Equiv.swap u v), Equiv.swap_apply_left u v⟩

/-- **Section 3.2.1(1)**: on any nonempty finite complete graph, all reduced steady-state phases
equal `0`. -/
theorem completeGraph_reducedPhase_zero {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] [Nonempty V] (α : ℝ) (r v : V) :
    reducedPhase (⊤ : SimpleGraph V) α r v = 0 := by
  rw [reducedPhase_eq_of_sameOrbit SimpleGraph.connected_top α r (completeGraph_sameOrbit v r),
    reducedPhase_ref]

/-- **Section 3.2.1(1)**: on any nonempty finite complete graph, all steady-state phase differences
`Δφ_{uv} = |φ_u - φ_v|` vanish. -/
theorem completeGraph_phaseDiff_zero {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] [Nonempty V] (α : ℝ) (r u v : V) :
    |reducedPhase (⊤ : SimpleGraph V) α r u - reducedPhase (⊤ : SimpleGraph V) α r v| = 0 := by
  rw [completeGraph_reducedPhase_zero α r u, completeGraph_reducedPhase_zero α r v, sub_self,
    abs_zero]

/-- Specialization of `completeGraph_sameOrbit` to `K_N` (`⊤ : SimpleGraph (Fin N)`). -/
theorem completeGraphFin_sameOrbit (N : ℕ) (u v : Fin N) :
    SameOrbit (⊤ : SimpleGraph (Fin N)) u v :=
  completeGraph_sameOrbit u v

/-- Specialization of `completeGraph_reducedPhase_zero` to `K_N` for `0 < N`. -/
theorem completeGraphFin_reducedPhase_zero {N : ℕ} (hN : 0 < N) (α : ℝ) (r v : Fin N) :
    reducedPhase (⊤ : SimpleGraph (Fin N)) α r v = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact completeGraph_reducedPhase_zero α r v

end CompleteGraphs

section CirculantGraphs

/-- Right-translation `x ↦ x + d` is a graph automorphism of `SimpleGraph.circulantGraph s` on
any additive group `V`. -/
def circulantGraph_translateIso {V : Type*} [AddGroup V] (s : Set V) (d : V) :
    SimpleGraph.circulantGraph s ≃g SimpleGraph.circulantGraph s where
  toEquiv := Equiv.addRight d
  map_rel_iff' := SimpleGraph.circulantGraph_adj_translate

/-- **Section 3.2.1(2)**: every circulant graph `SimpleGraph.circulantGraph s` is vertex-transitive.
-/
theorem circulantGraph_sameOrbit {V : Type*} [AddGroup V] (s : Set V) (u v : V) :
    SameOrbit (SimpleGraph.circulantGraph s) u v :=
  (sameOrbit_iff _).mpr ⟨circulantGraph_translateIso s (-u + v), add_neg_cancel_left u v⟩

/-- Every locally finite circulant graph is regular (all vertices have equal degree). -/
theorem circulantGraph_degree_eq {V : Type*} [AddGroup V] (s : Set V)
    [(SimpleGraph.circulantGraph s).LocallyFinite] (u v : V) :
    (SimpleGraph.circulantGraph s).degree u = (SimpleGraph.circulantGraph s).degree v :=
  degree_eq_of_sameOrbit _ (circulantGraph_sameOrbit s u v)

/-- **Section 3.2.1(2)**: on any finite connected circulant graph, the reduced steady-state phase
distribution is delta-like at `0` (`reducedPhase (circulantGraph s) α r v = 0` for all `v`). -/
theorem circulantGraph_reducedPhase_zero {V : Type*} [AddGroup V] [Fintype V] [DecidableEq V]
    (s : Set V) [DecidableRel (SimpleGraph.circulantGraph s).Adj]
    (hconn : (SimpleGraph.circulantGraph s).Connected) (α : ℝ) (r v : V) :
    reducedPhase (SimpleGraph.circulantGraph s) α r v = 0 := by
  rw [reducedPhase_eq_of_sameOrbit hconn α r (circulantGraph_sameOrbit s v r), reducedPhase_ref]

/-- **Section 3.2.1(2)**: on any finite connected circulant graph, all pairwise steady-state phase
differences `Δφ_{uv}` vanish. -/
theorem circulantGraph_phaseDiff_zero {V : Type*} [AddGroup V] [Fintype V] [DecidableEq V]
    (s : Set V) [DecidableRel (SimpleGraph.circulantGraph s).Adj]
    (hconn : (SimpleGraph.circulantGraph s).Connected) (α : ℝ) (r u v : V) :
    |reducedPhase (SimpleGraph.circulantGraph s) α r u -
      reducedPhase (SimpleGraph.circulantGraph s) α r v| = 0 := by
  rw [circulantGraph_reducedPhase_zero s hconn α r u,
    circulantGraph_reducedPhase_zero s hconn α r v, sub_self, abs_zero]

/-- **Section 3.2.1(2)**: every cycle graph `SimpleGraph.cycleGraph (n + 1)` is vertex-transitive,
obtained as the circulant graph `circulantGraph {1}` on `Fin (n + 1)`. -/
theorem cycleGraph_sameOrbit (n : ℕ) (u v : Fin (n + 1)) :
    SameOrbit (SimpleGraph.cycleGraph (n + 1)) u v := by
  rw [SimpleGraph.cycleGraph_eq_circulantGraph n]
  exact circulantGraph_sameOrbit {1} u v

/-- **Section 3.2.1(2)**: on every cycle graph `SimpleGraph.cycleGraph (n + 1)`, all reduced
steady-state phases equal `0`. -/
theorem cycleGraph_reducedPhase_zero (n : ℕ)
    [DecidableRel (SimpleGraph.cycleGraph (n + 1)).Adj] (α : ℝ) (r v : Fin (n + 1)) :
    reducedPhase (SimpleGraph.cycleGraph (n + 1)) α r v = 0 := by
  have hconn : (SimpleGraph.cycleGraph (n + 1)).Connected :=
    ⟨SimpleGraph.preconnected_cycleGraph⟩
  rw [reducedPhase_eq_of_sameOrbit hconn α r (cycleGraph_sameOrbit n v r), reducedPhase_ref]

end CirculantGraphs

section BalancedTrees

/-- Constant branching vector `(r, …, r)` of length `h` for `0 < r`. -/
def constBranching (r h : ℕ) (hr : 0 < r) : Fin h → ℕ+ :=
  fun _ ↦ ⟨r, hr⟩

theorem constBranching_def (r h : ℕ) (hr : 0 < r) :
    constBranching r h hr = fun _ ↦ ⟨r, hr⟩ := by
  rfl

@[simp]
theorem constBranching_apply (r h : ℕ) (hr : 0 < r) (i : Fin h) :
    constBranching r h hr i = ⟨r, hr⟩ := by
  rw [constBranching_def]

/-- Canonical balanced tree `G(r, h)` of height `h` and constant branching factor `r`
(Section 3.2.1(3)). -/
def balancedTreeConst (r h : ℕ) (hr : 0 < r) :
    SimpleGraph (SimpleGraph.BalancedTreeVertex h (constBranching r h hr)) :=
  SimpleGraph.balancedTree h (constBranching r h hr)

theorem balancedTreeConst_def (r h : ℕ) (hr : 0 < r) :
    balancedTreeConst r h hr = SimpleGraph.balancedTree h (constBranching r h hr) := by
  rfl

/-- At each level `k ≤ h`, `G(r, h)` has `r ^ k` vertices. -/
theorem levelCard_constBranching (r h : ℕ) (hr : 0 < r) {k : ℕ} (hk : k ≤ h) :
    SimpleGraph.levelCard h (constBranching r h hr) k = r ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [SimpleGraph.levelCard_succ_of_lt (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk),
      constBranching_apply, PNat.mk_coe, pow_succ]

/-- **Section 3.2.1(3)**: total vertex count of `G(r, h)` expressed as `∑ k ∈ range (h + 1), r ^ k`.
-/
theorem card_balancedTreeConst_eq_sum (r h : ℕ) (hr : 0 < r) :
    Fintype.card (SimpleGraph.BalancedTreeVertex h (constBranching r h hr)) =
      ∑ k ∈ Finset.range (h + 1), r ^ k := by
  rw [SimpleGraph.card_balancedTreeVertex_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact levelCard_constBranching r h hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- **Section 3.2.1(3)**: closed-form vertex count `(r - 1) * |V(G(r, h))| = r ^ (h + 1) - 1`. -/
theorem card_balancedTreeConst_closed (r h : ℕ) (hr : 0 < r) :
    (r - 1) * Fintype.card (SimpleGraph.BalancedTreeVertex h (constBranching r h hr)) =
      r ^ (h + 1) - 1 := by
  rw [card_balancedTreeConst_eq_sum]
  induction h with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ r ^ (m + 1) := Nat.one_le_pow _ _ hr
    have hmul : (r - 1) * r ^ (m + 1) = r ^ (m + 2) - r ^ (m + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    rw [hmul]
    have hle : r ^ (m + 1) ≤ r ^ (m + 2) := Nat.pow_le_pow_right hr (by omega)
    change (r ^ (m + 1) - 1) + (r ^ (m + 2) - r ^ (m + 1)) = r ^ (m + 2) - 1
    omega

private lemma div_lt_levelCard_local {l : ℕ} {c : Fin l → ℕ+} {k : ℕ} (hk : k < l)
    {n : ℕ} (hn : n < SimpleGraph.levelCard l c (k + 1)) :
    n / (c ⟨k, hk⟩ : ℕ) < SimpleGraph.levelCard l c k := by
  rw [SimpleGraph.levelCard_succ_of_lt hk] at hn
  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

private def levelSplitEquiv {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (hj : j < l) :
    Fin (SimpleGraph.levelCard l c (j + 1)) ≃
      Fin (SimpleGraph.levelCard l c j) × Fin (c ⟨j, hj⟩ : ℕ) where
  toFun m :=
    (⟨m.val / (c ⟨j, hj⟩ : ℕ), div_lt_levelCard_local hj m.isLt⟩,
      ⟨m.val % (c ⟨j, hj⟩ : ℕ), Nat.mod_lt _ (c ⟨j, hj⟩).pos⟩)
  invFun pq :=
    ⟨pq.1.val * (c ⟨j, hj⟩ : ℕ) + pq.2.val, by
      rw [SimpleGraph.levelCard_succ_of_lt hj]
      have h1 : pq.1.val + 1 ≤ SimpleGraph.levelCard l c j := pq.1.isLt
      have h2 :
          (pq.1.val + 1) * (c ⟨j, hj⟩ : ℕ) ≤ SimpleGraph.levelCard l c j * (c ⟨j, hj⟩ : ℕ) :=
        Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, one_mul] at h2
      have h3 := pq.2.isLt
      omega⟩
  left_inv m := Fin.ext (by
    dsimp only
    rw [mul_comm]
    exact Nat.div_add_mod m.val (c ⟨j, hj⟩ : ℕ))
  right_inv pq := Prod.ext
    (Fin.ext (by
      dsimp only
      rw [mul_comm pq.1.val, Nat.mul_add_div (c ⟨j, hj⟩).pos, Nat.div_eq_of_lt pq.2.isLt,
        add_zero]))
    (Fin.ext (by
      dsimp only
      rw [mul_comm pq.1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt pq.2.isLt]))

private def liftLevelPerm {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (hj : j < l)
    (π : Equiv.Perm (Fin (SimpleGraph.levelCard l c j)))
    (σ : Fin (SimpleGraph.levelCard l c j) → Equiv.Perm (Fin (c ⟨j, hj⟩ : ℕ))) :
    Equiv.Perm (Fin (SimpleGraph.levelCard l c (j + 1))) :=
  (levelSplitEquiv hj).trans
    (({ toFun := fun pq ↦ (π pq.1, σ pq.1 pq.2)
        invFun := fun pq ↦ (π.symm pq.1, (σ (π.symm pq.1)).symm pq.2)
        left_inv := fun pq ↦ by simp
        right_inv := fun pq ↦ by simp } :
      Equiv.Perm (Fin (SimpleGraph.levelCard l c j) × Fin (c ⟨j, hj⟩ : ℕ))).trans
      (levelSplitEquiv hj).symm)

private lemma liftLevelPerm_div {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (hj : j < l)
    (π : Equiv.Perm (Fin (SimpleGraph.levelCard l c j)))
    (σ : Fin (SimpleGraph.levelCard l c j) → Equiv.Perm (Fin (c ⟨j, hj⟩ : ℕ)))
    (m : Fin (SimpleGraph.levelCard l c (j + 1))) :
    (liftLevelPerm hj π σ m).val / (c ⟨j, hj⟩ : ℕ) =
      (π ⟨m.val / (c ⟨j, hj⟩ : ℕ), div_lt_levelCard_local hj m.isLt⟩).val := by
  have h1 :
      (levelSplitEquiv hj (liftLevelPerm hj π σ m)).1 =
        π (levelSplitEquiv hj m).1 := by
    simp [liftLevelPerm]
  exact congrArg Fin.val h1

private def ancestorIdx {l : ℕ} {c : Fin l → ℕ+} :
    ∀ (k m : ℕ) (_hk : k ≤ l) (_hm : m ≤ k),
      Fin (SimpleGraph.levelCard l c k) → Fin (SimpleGraph.levelCard l c m)
  | 0, 0, _, _, idx => idx
  | 0, _ + 1, _, hm, _ => False.elim (by omega)
  | k + 1, m, hk, hm, idx =>
    if hmk : m = k + 1 then
      hmk ▸ idx
    else
      ancestorIdx k m (Nat.le_of_succ_le hk) (by omega)
        ⟨idx.val / (c ⟨k, Nat.lt_of_succ_le hk⟩ : ℕ),
          div_lt_levelCard_local (Nat.lt_of_succ_le hk) idx.isLt⟩

private lemma ancestorIdx_self {l : ℕ} {c : Fin l → ℕ+} (k : ℕ) (hk : k ≤ l)
    (idx : Fin (SimpleGraph.levelCard l c k)) :
    ancestorIdx k k hk le_rfl idx = idx := by
  cases k with
  | zero => rfl
  | succ k' => simp [ancestorIdx]

private lemma ancestorIdx_step {l : ℕ} {c : Fin l → ℕ+} :
    ∀ (k m : ℕ) (hk : k ≤ l) (hm : m + 1 ≤ k) (idx : Fin (SimpleGraph.levelCard l c k)),
      ancestorIdx k m hk (by omega) idx =
        ⟨(ancestorIdx k (m + 1) hk hm idx).val / (c ⟨m, by omega⟩ : ℕ),
          div_lt_levelCard_local (by omega) (ancestorIdx k (m + 1) hk hm idx).isLt⟩
  | 0, _, _, hm, _ => False.elim (by omega)
  | k + 1, m, hk, hm, idx => by
    by_cases hmk : m = k
    · subst hmk
      simp only [ancestorIdx, dite_eq_right (by omega : m ≠ m + 1), ↓reduceDIte]
      exact ancestorIdx_self m (Nat.le_of_succ_le hk) _
    · have hne1 : m ≠ k + 1 := by omega
      have hne2 : m + 1 ≠ k + 1 := by omega
      simp only [ancestorIdx, dite_eq_right hne1, dite_eq_right hne2]
      exact ancestorIdx_step k m (Nat.le_of_succ_le hk) (by omega) _

private def alignedPermTower {l : ℕ} {c : Fin l → ℕ+} {k : ℕ} (hk : k ≤ l)
    (idxU idxV : Fin (SimpleGraph.levelCard l c k)) :
    ∀ (j : ℕ) (_hj : j ≤ l), Equiv.Perm (Fin (SimpleGraph.levelCard l c j))
  | 0, _ => Equiv.refl _
  | j + 1, hj =>
    let π := alignedPermTower hk idxU idxV j (Nat.le_of_succ_le hj)
    if hjk : j + 1 ≤ k then
      let a := ancestorIdx k (j + 1) hk hjk idxU
      let b := ancestorIdx k (j + 1) hk hjk idxV
      let p₀ := (levelSplitEquiv (Nat.lt_of_succ_le hj) a).1
      let qa := (levelSplitEquiv (Nat.lt_of_succ_le hj) a).2
      let qb := (levelSplitEquiv (Nat.lt_of_succ_le hj) b).2
      liftLevelPerm (Nat.lt_of_succ_le hj) π fun p ↦
        if p = p₀ then Equiv.swap qa qb else Equiv.refl _
    else
      liftLevelPerm (Nat.lt_of_succ_le hj) π fun _ ↦ Equiv.refl _

private lemma alignedPermTower_div {l : ℕ} {c : Fin l → ℕ+} {k : ℕ} (hk : k ≤ l)
    (idxU idxV : Fin (SimpleGraph.levelCard l c k)) {j : ℕ} (hj : j < l)
    (m : Fin (SimpleGraph.levelCard l c (j + 1))) :
    (alignedPermTower hk idxU idxV (j + 1) hj m).val / (c ⟨j, hj⟩ : ℕ) =
      (alignedPermTower hk idxU idxV j (Nat.le_of_lt hj)
        ⟨m.val / (c ⟨j, hj⟩ : ℕ), div_lt_levelCard_local hj m.isLt⟩).val := by
  simp only [alignedPermTower]
  split_ifs <;> exact liftLevelPerm_div hj _ _ m

private lemma alignedPermTower_ancestor {l : ℕ} {c : Fin l → ℕ+} {k : ℕ} (hk : k ≤ l)
    (idxU idxV : Fin (SimpleGraph.levelCard l c k)) :
    ∀ (j : ℕ) (hjk : j ≤ k),
      alignedPermTower hk idxU idxV j (hjk.trans hk) (ancestorIdx k j hk hjk idxU) =
        ancestorIdx k j hk hjk idxV
  | 0, _ => by
    apply Fin.ext
    simp only [alignedPermTower, Equiv.refl_apply]
    have h1 : (ancestorIdx k 0 hk (Nat.zero_le k) idxU).val < 1 := by
      simpa [SimpleGraph.levelCard_zero] using (ancestorIdx k 0 hk (Nat.zero_le k) idxU).isLt
    have h2 : (ancestorIdx k 0 hk (Nat.zero_le k) idxV).val < 1 := by
      simpa [SimpleGraph.levelCard_zero] using (ancestorIdx k 0 hk (Nat.zero_le k) idxV).isLt
    omega
  | j + 1, hjk => by
    have hj : j + 1 ≤ l := hjk.trans hk
    have hlt : j < l := Nat.lt_of_succ_le hj
    simp only [alignedPermTower, dite_eq_left hjk]
    set a := ancestorIdx k (j + 1) hk hjk idxU
    set b := ancestorIdx k (j + 1) hk hjk idxV
    have hanc_eq : (levelSplitEquiv hlt a).1 = ancestorIdx k j hk (by omega) idxU := by
      ext
      exact (congrArg Fin.val (ancestorIdx_step k j hk hjk idxU)).symm
    have hanc_eq_b : (levelSplitEquiv hlt b).1 = ancestorIdx k j hk (by omega) idxV := by
      ext
      exact (congrArg Fin.val (ancestorIdx_step k j hk hjk idxV)).symm
    have ih := alignedPermTower_ancestor hk idxU idxV j (by omega)
    have hπp :
        alignedPermTower hk idxU idxV j (Nat.le_of_succ_le hj) (levelSplitEquiv hlt a).1 =
          (levelSplitEquiv hlt b).1 := by
      rw [hanc_eq, hanc_eq_b]
      exact ih
    simp only [liftLevelPerm, Equiv.trans_apply, Equiv.coe_fn_mk, ↓reduceIte,
      Equiv.swap_apply_left, hπp]
    exact (levelSplitEquiv hlt).symm_apply_apply b

/-- In any canonical balanced tree `SimpleGraph.balancedTree l c`, any two vertices at the same
level lie in the same automorphism orbit. -/
theorem balancedTree_sameOrbit_of_level_eq {l : ℕ} {c : Fin l → ℕ+}
    {u v : SimpleGraph.BalancedTreeVertex l c} (hl : u.level = v.level) :
    SameOrbit (SimpleGraph.balancedTree l c) u v := by
  rcases u with ⟨ku, idxU⟩
  rcases v with ⟨kv, idxV⟩
  dsimp only at hl
  subst hl
  have hk : ku.val ≤ l := Nat.lt_succ_iff.mp ku.isLt
  let tower := alignedPermTower hk idxU idxV
  let Φ : SimpleGraph.balancedTree l c ≃g SimpleGraph.balancedTree l c :=
    { toFun := fun w ↦ ⟨w.level, tower w.level.val (Nat.lt_succ_iff.mp w.level.isLt) w.idx⟩
      invFun := fun w ↦
        ⟨w.level, (tower w.level.val (Nat.lt_succ_iff.mp w.level.isLt)).symm w.idx⟩
      left_inv := fun w ↦ by simp only [Equiv.symm_apply_apply]
      right_inv := fun w ↦ by simp only [Equiv.apply_symm_apply]
      map_rel_iff' := by
        intro a b
        have hstep : ∀ x y : SimpleGraph.BalancedTreeVertex l c,
            (∃ _ : y.level.val = x.level.val + 1,
              y.idx.val / (c ⟨x.level.val, by have := y.level.isLt; omega⟩ : ℕ) = x.idx.val) ↔
            (∃ _ : y.level.val = x.level.val + 1,
              (tower y.level.val (Nat.lt_succ_iff.mp y.level.isLt) y.idx).val /
                (c ⟨x.level.val, by have := y.level.isLt; omega⟩ : ℕ) =
                (tower x.level.val (Nat.lt_succ_iff.mp x.level.isLt) x.idx).val) := by
          intro x y
          have hconv : ∀ (m : ℕ) (hm : m ≤ l) (hmx : m = x.level.val + 1)
              (hxlt : x.level.val < l) (idx : Fin (SimpleGraph.levelCard l c m)),
              (tower m hm idx).val / (c ⟨x.level.val, hxlt⟩ : ℕ) =
                (tower (x.level.val + 1) (by omega)
                  ⟨idx.val, by rw [← hmx]; exact idx.isLt⟩).val /
                  (c ⟨x.level.val, hxlt⟩ : ℕ) := by
            intro m hm hmx hxlt idx
            subst hmx
            rfl
          constructor
          · rintro ⟨hxy, hdiv⟩
            refine ⟨hxy, ?_⟩
            have hxlt : x.level.val < l := by have := y.level.isLt; omega
            rw [hconv y.level.val (Nat.lt_succ_iff.mp y.level.isLt) hxy hxlt y.idx,
              alignedPermTower_div hk idxU idxV hxlt]
            exact congrArg
              (fun m ↦ (tower x.level.val (Nat.lt_succ_iff.mp x.level.isLt) m).val)
              (Fin.ext hdiv)
          · rintro ⟨hxy, hdiv⟩
            refine ⟨hxy, ?_⟩
            have hxlt : x.level.val < l := by have := y.level.isLt; omega
            rw [hconv y.level.val (Nat.lt_succ_iff.mp y.level.isLt) hxy hxlt y.idx,
              alignedPermTower_div hk idxU idxV hxlt] at hdiv
            have hinj := (tower x.level.val (Nat.lt_succ_iff.mp x.level.isLt)).injective
              (Fin.ext hdiv)
            exact congrArg Fin.val hinj
        simp only [Equiv.coe_fn_mk, SimpleGraph.balancedTree_adj_iff]
        exact ((hstep a b).or (hstep b a)).symm }
  rw [sameOrbit_iff]
  refine ⟨Φ, ?_⟩
  have halign := alignedPermTower_ancestor hk idxU idxV ku.val le_rfl
  rw [ancestorIdx_self, ancestorIdx_self] at halign
  exact SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨rfl, congrArg Fin.val halign⟩

instance instDecidableRelBalancedTreeConstAdj (r h : ℕ) (hr : 0 < r) :
    DecidableRel (balancedTreeConst r h hr).Adj := fun a b ↦
  decidable_of_iff ((SimpleGraph.balancedTree h (constBranching r h hr)).Adj a b)
    (by rw [balancedTreeConst_def])

/-- In `G(r, h)`, any two vertices at the same level lie in the same orbit (for all `0 < r`). -/
theorem balancedTreeConst_sameOrbit_of_level_eq {r h : ℕ} (hr : 0 < r)
    {u v : SimpleGraph.BalancedTreeVertex h (constBranching r h hr)} (hl : u.level = v.level) :
    SameOrbit (balancedTreeConst r h hr) u v := by
  rw [balancedTreeConst_def]
  exact balancedTree_sameOrbit_of_level_eq hl

/-- In `G(r, h)`, any two vertices at the same level have equal reduced steady-state phases. -/
theorem balancedTreeConst_reducedPhase_eq_of_level_eq {r h : ℕ} (hr : 0 < r) (α : ℝ)
    (root u v : SimpleGraph.BalancedTreeVertex h (constBranching r h hr)) (hl : u.level = v.level) :
    reducedPhase (balancedTreeConst r h hr) α root u =
      reducedPhase (balancedTreeConst r h hr) α root v := by
  have hconn : (balancedTreeConst r h hr).Connected := by
    rw [balancedTreeConst_def]
    exact (SimpleGraph.balancedTree_isTree h (constBranching r h hr)).connected
  exact reducedPhase_eq_of_sameOrbit hconn α root
    (balancedTreeConst_sameOrbit_of_level_eq hr hl)

/-- **Section 3.2.1(3)**: for branching factor `2 ≤ r`, two vertices of `G(r, h)` lie in the same
automorphism orbit if and only if they have the same level `u.level = v.level`. -/
theorem balancedTreeConst_sameOrbit_iff {r h : ℕ} (hr : 2 ≤ r)
    (u v : SimpleGraph.BalancedTreeVertex h (constBranching r h (by omega))) :
    SameOrbit (balancedTreeConst r h (by omega)) u v ↔ u.level = v.level := by
  refine ⟨?_, balancedTreeConst_sameOrbit_of_level_eq (by omega)⟩
  rw [balancedTreeConst_def, sameOrbit_iff]
  rintro ⟨σ, rfl⟩
  cases h with
  | zero =>
    apply Fin.ext
    have hu := u.level.isLt
    have hσ := (σ u).level.isLt
    omega
  | succ h' =>
    let G := SimpleGraph.balancedTree (h' + 1) (constBranching r (h' + 1) (by omega))
    let o := SimpleGraph.balancedTreeRoot (h' + 1) (constBranching r (h' + 1) (by omega))
    have hT : G.IsTree :=
      SimpleGraph.balancedTree_isTree (h' + 1) (constBranching r (h' + 1) (by omega))
    have hbal :=
      SimpleGraph.IsTree.isBalancedTree_balancedTree (h' + 1) (constBranching r (h' + 1) (by omega))
    obtain ⟨hdeg_o, hdeg_mid, hdeg_leaf⟩ :=
      (hT.isBalancedTree_iff_degree (by omega) (constBranching r (h' + 1) (by omega))).mp hbal
    have hfix : σ o = o := by
      by_contra hne
      have hlen_pos : 0 < G.vertexLength o (σ o) := by
        rcases Nat.eq_zero_or_pos (G.vertexLength o (σ o)) with hz | hp
        · exact False.elim (hne (hT.vertexLength_eq_zero_iff.mp hz))
        · exact hp
      have hlen_le : G.vertexLength o (σ o) ≤ h' + 1 := hbal.1 (σ o)
      have hdeg_σo : G.degree (σ o) = r := by rw [σ.degree_eq o]; exact hdeg_o
      rcases lt_or_eq_of_le hlen_le with hlt | heq
      · have hmid := hdeg_mid ⟨G.vertexLength o (σ o), hlt⟩ (σ o) hlen_pos rfl
        simp only [constBranching_apply, PNat.mk_coe] at hmid
        omega
      · have hleaf := hdeg_leaf (σ o) heq
        omega
    have hdist : G.dist (σ o) (σ u) = G.dist o u := σ.dist_eq o u
    rw [hfix, ← SimpleGraph.vertexLength_def, ← SimpleGraph.vertexLength_def,
      SimpleGraph.vertexLength_balancedTreeRoot,
      SimpleGraph.vertexLength_balancedTreeRoot] at hdist
    exact Fin.ext hdist.symm

/-- Equivalence between `Aut(G(r, h))`-orbits and levels `Fin (h + 1)` when `2 ≤ r`. -/
def balancedTreeConst_orbitQuotientEquiv {r h : ℕ} (hr : 2 ≤ r) :
    Quotient (orbitSetoid (balancedTreeConst r h (by omega))) ≃ Fin (h + 1) where
  toFun := Quotient.lift (fun u ↦ u.level) fun u v huv ↦
    (balancedTreeConst_sameOrbit_iff hr u v).mp ((orbitSetoid_rel _).mp huv)
  invFun k := Quotient.mk _
    ⟨k, ⟨0, SimpleGraph.levelCard_pos (Nat.lt_succ_iff.mp k.isLt)⟩⟩
  left_inv := Quotient.ind fun _ ↦
    Quotient.sound ((orbitSetoid_rel _).mpr ((balancedTreeConst_sameOrbit_iff hr _ _).mpr rfl))
  right_inv _ := rfl

/-- **Section 3.2.1(3)**: for `2 ≤ r`, `G(r, h)` has exactly `h + 1` automorphism orbits. -/
theorem card_balancedTreeConst_orbitQuotient {r h : ℕ} (hr : 2 ≤ r) :
    Nat.card (Quotient (orbitSetoid (balancedTreeConst r h (by omega)))) = h + 1 := by
  rw [Nat.card_congr (balancedTreeConst_orbitQuotientEquiv hr), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **Section 3.2.1(3)**: for `2 ≤ r`, the orbit of a vertex `u` in `G(r, h)` consists of all
vertices at level `u.level` and has cardinality `r ^ u.level.val`. -/
theorem card_balancedTreeConst_orbitOf {r h : ℕ} (hr : 2 ≤ r)
    (u : SimpleGraph.BalancedTreeVertex h (constBranching r h (by omega))) :
    Nat.card (orbitOf (balancedTreeConst r h (by omega)) u) = r ^ u.level.val := by
  let e : orbitOf (balancedTreeConst r h (by omega)) u ≃
      Fin (SimpleGraph.levelCard h (constBranching r h (by omega)) u.level.val) :=
    { toFun := fun v ↦
        have hl : v.1.level = u.level :=
          ((balancedTreeConst_sameOrbit_iff hr u v.1).mp ((mem_orbitOf_iff _).mp v.2)).symm
        Fin.cast (congrArg (SimpleGraph.levelCard h _) (congrArg Fin.val hl)) v.1.idx
      invFun := fun idx ↦
        ⟨⟨u.level, idx⟩,
          (mem_orbitOf_iff _).mpr ((balancedTreeConst_sameOrbit_iff hr u ⟨u.level, idx⟩).mpr rfl)⟩
      left_inv := fun v ↦ by
        rcases v with ⟨⟨lv, iv⟩, hv⟩
        have hl : lv = u.level :=
          ((balancedTreeConst_sameOrbit_iff hr u ⟨lv, iv⟩).mp ((mem_orbitOf_iff _).mp hv)).symm
        subst hl
        rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin,
    levelCard_constBranching r h (by omega) (Nat.lt_succ_iff.mp u.level.isLt)]

/-- The same-level pair sum over `0 ≤ k ≤ h` equals the sum over `1 ≤ k ≤ h` since the `k = 0`
term vanishes (`1 * (1 - 1) / 2 = 0`). -/
theorem balancedTree_sameLevelPairs_range_eq_Icc (r h : ℕ) :
    ∑ k ∈ Finset.range (h + 1), r ^ k * (r ^ k - 1) / 2 =
      ∑ k ∈ Finset.Icc 1 h, r ^ k * (r ^ k - 1) / 2 := by
  have hsplit : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · refine ⟨(2 * k + 1) * k, ?_⟩
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    ring

/-- **Section 3.2.1(3)**: exact closed-form identity for the number of unordered same-level vertex
pairs in `G(r, h)` (`2 ≤ r`):
`2 (r^2 - 1) ∑_{k=1}^h r^k (r^k - 1) / 2 = r (r^h - 1)(r^{h+1} - 1)`. -/
theorem balancedTree_sameLevelPairs_closed {r : ℕ} (hr : 2 ≤ r) (h : ℕ) :
    (2 * (r ^ 2 - 1)) * (∑ k ∈ Finset.Icc 1 h, r ^ k * (r ^ k - 1) / 2) =
      r * (r ^ h - 1) * (r ^ (h + 1) - 1) := by
  induction h with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    have hdvd := two_dvd_mul_pred (r ^ (m + 1))
    have hterm :
        (2 * (r ^ 2 - 1)) * (r ^ (m + 1) * (r ^ (m + 1) - 1) / 2) =
          (r ^ 2 - 1) * (r ^ (m + 1) * (r ^ (m + 1) - 1)) := by
      calc
        (2 * (r ^ 2 - 1)) * (r ^ (m + 1) * (r ^ (m + 1) - 1) / 2)
            = (r ^ 2 - 1) * (2 * (r ^ (m + 1) * (r ^ (m + 1) - 1) / 2)) := by ring
        _ = (r ^ 2 - 1) * (r ^ (m + 1) * (r ^ (m + 1) - 1)) := by
            rw [Nat.mul_div_cancel' hdvd]
    rw [hterm]
    have h1 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ r ^ m := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ r ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    have h4 : 1 ≤ r ^ (m + 2) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2, h3, h4]
    ring

/-- The number of distinct cross-level pairs `0 ≤ k₁ < k₂ ≤ h` is `h * (h + 1) / 2`, yielding
`h * (h + 1) / 2 + 1` level-pair classes when combined with the same-level class. -/
theorem card_distinctLevelPairs (h : ℕ) :
    ((Finset.univ : Finset (Fin (h + 1) × Fin (h + 1))).filter
      fun p ↦ p.1.val < p.2.val).card = h * (h + 1) / 2 := by
  induction h with
  | zero => decide
  | succ m ih =>
    have hsplit :
        ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter
          fun p ↦ p.1.val < p.2.val).card =
          ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
            fun p ↦ p.1.val < p.2.val).card + (m + 1) := by
      have hbi :
          ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter
            fun p ↦ p.1.val < p.2.val) =
            (((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
              fun p ↦ p.1.val < p.2.val).map
              ⟨fun p ↦ (p.1.castSucc, p.2.castSucc),
                fun _ _ h ↦ Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h))
                  (Fin.castSucc_inj.mp (congrArg Prod.snd h))⟩) ∪
            ((Finset.univ : Finset (Fin (m + 1))).map
              ⟨fun i ↦ (i.castSucc, Fin.last (m + 1)),
                fun _ _ h ↦ Fin.castSucc_inj.mp (congrArg Prod.fst h)⟩) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map]
        constructor
        · intro hab
          by_cases hb : b = Fin.last (m + 1)
          · subst hb
            exact Or.inr ⟨⟨a.val, by simp at hab; omega⟩, Prod.ext (Fin.ext rfl) rfl⟩
          · have hblt : b.val < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt)
              (fun h ↦ hb (Fin.ext h))
            exact Or.inl ⟨(⟨a.val, by omega⟩, ⟨b.val, hblt⟩), hab,
              Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        · rintro (⟨⟨a', b'⟩, hab, hmk⟩ | ⟨i, hmk⟩)
          · have ha' : a'.castSucc = a := congrArg Prod.fst hmk
            have hb' : b'.castSucc = b := congrArg Prod.snd hmk
            subst ha' hb'
            exact hab
          · have ha' : i.castSucc = a := congrArg Prod.fst hmk
            have hb' : Fin.last (m + 1) = b := congrArg Prod.snd hmk
            subst ha' hb'
            exact i.isLt
      have hdisj :
          Disjoint
            (((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
              fun p ↦ p.1.val < p.2.val).map
              ⟨fun p ↦ (p.1.castSucc, p.2.castSucc),
                fun _ _ h ↦ Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h))
                  (Fin.castSucc_inj.mp (congrArg Prod.snd h))⟩)
            ((Finset.univ : Finset (Fin (m + 1))).map
              ⟨fun i ↦ (i.castSucc, Fin.last (m + 1)),
                fun _ _ h ↦ Fin.castSucc_inj.mp (congrArg Prod.fst h)⟩) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨⟨_, b'⟩, _, h1'⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, h2'⟩
        have hb1 : b = b'.castSucc := (congrArg Prod.snd h1').symm
        have hb2 : b = Fin.last (m + 1) := (congrArg Prod.snd h2').symm
        have hlt := b'.isLt
        have hval := congrArg Fin.val (hb1.symm.trans hb2)
        simp at hval
        omega
      rw [hbi, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_fin]
    rw [hsplit, ih]
    have harith : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

private lemma balancedTreeConst_one_idx_zero (h : ℕ)
    (v : SimpleGraph.BalancedTreeVertex h (constBranching 1 h (by omega))) :
    v.idx.val = 0 := by
  have h1 : v.idx.val < 1 := by
    simpa [levelCard_constBranching 1 h (by omega) (Nat.lt_succ_iff.mp v.level.isLt)] using
      v.idx.isLt
  omega

/-- **Boundary condition for `r = 1`**: for `r = 1` and `h = 2`, `G(1, 2)` is the 3-vertex path
graph `P_3` whose reflection symmetry places level `0` and level `2` in the same orbit, giving
`2` orbits rather than `h + 1 = 3`. -/
theorem balancedTreeConst_boundary_r_one :
    SameOrbit (balancedTreeConst 1 2 (by decide)) ⟨0, ⟨0, by decide⟩⟩ ⟨2, ⟨0, by decide⟩⟩ ∧
      Nat.card (Quotient (orbitSetoid (balancedTreeConst 1 2 (by decide)))) = 2 := by
  let G := balancedTreeConst 1 2 (by decide)
  let V := SimpleGraph.BalancedTreeVertex 2 (constBranching 1 2 (by decide))
  let mkV (k : Fin 3) : V :=
    ⟨k, ⟨0, SimpleGraph.levelCard_pos (Nat.lt_succ_iff.mp k.isLt)⟩⟩
  let flip : V ≃ V :=
    { toFun := fun v ↦ mkV ⟨2 - v.level.val, by omega⟩
      invFun := fun v ↦ mkV ⟨2 - v.level.val, by omega⟩
      left_inv := fun v ↦ SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
        ⟨Fin.ext (by dsimp only [mkV]; omega), (balancedTreeConst_one_idx_zero 2 v).symm⟩
      right_inv := fun v ↦ SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
        ⟨Fin.ext (by dsimp only [mkV]; omega), (balancedTreeConst_one_idx_zero 2 v).symm⟩ }
  let hflip_iso : G ≃g G :=
    { toEquiv := flip
      map_rel_iff' := by
        intro a b
        have ha_idx := balancedTreeConst_one_idx_zero 2 a
        have hb_idx := balancedTreeConst_one_idx_zero 2 b
        have ha_lt := a.level.isLt
        have hb_lt := b.level.isLt
        simp only [G, balancedTreeConst_def, SimpleGraph.balancedTree_adj_iff,
          constBranching_apply, PNat.mk_coe, Nat.div_one, ha_idx, hb_idx]
        dsimp only [flip, mkV, Equiv.coe_fn_mk]
        simp only [exists_prop, and_true]
        omega }
  have horb : SameOrbit G ⟨0, ⟨0, by decide⟩⟩ ⟨2, ⟨0, by decide⟩⟩ :=
    (sameOrbit_iff G).mpr
      ⟨hflip_iso, SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
        ⟨rfl, by dsimp only [hflip_iso, flip, mkV]; rfl⟩⟩
  refine ⟨horb, ?_⟩
  let qEquiv : Quotient (orbitSetoid G) ≃ Fin 2 :=
    { toFun := Quotient.lift (fun v ↦ if v.level.val = 1 then (1 : Fin 2) else 0) fun a b hab ↦ by
        obtain ⟨σ, rfl⟩ := (sameOrbit_iff G).mp ((orbitSetoid_rel G).mp hab)
        have hdeg := σ.degree_eq a
        have hv_cases : ∀ w : V, w = ⟨0, ⟨0, by decide⟩⟩ ∨ w = ⟨1, ⟨0, by decide⟩⟩ ∨
            w = ⟨2, ⟨0, by decide⟩⟩ := fun w ↦ by
          have hw := balancedTreeConst_one_idx_zero 2 w
          have hlt := w.level.isLt
          rcases (by omega : w.level.val = 0 ∨ w.level.val = 1 ∨ w.level.val = 2) with h0 | h1 | h2
          · exact Or.inl (SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext h0, hw⟩)
          · exact Or.inr (Or.inl (SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext h1, hw⟩))
          · exact Or.inr (Or.inr (SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext h2, hw⟩))
        rcases hv_cases a with rfl | rfl | rfl
        · rcases hv_cases (σ ⟨0, ⟨0, by decide⟩⟩) with hσ | hσ | hσ <;>
            rw [hσ] <;> rw [hσ] at hdeg <;> revert hdeg <;> decide
        · rcases hv_cases (σ ⟨1, ⟨0, by decide⟩⟩) with hσ | hσ | hσ <;>
            rw [hσ] <;> rw [hσ] at hdeg <;> revert hdeg <;> decide
        · rcases hv_cases (σ ⟨2, ⟨0, by decide⟩⟩) with hσ | hσ | hσ <;>
            rw [hσ] <;> rw [hσ] at hdeg <;> revert hdeg <;> decide
      invFun k := if k = 0 then Quotient.mk _ ⟨0, ⟨0, by decide⟩⟩
        else Quotient.mk _ ⟨1, ⟨0, by decide⟩⟩
      left_inv := Quotient.ind fun v ↦ by
        have hv := balancedTreeConst_one_idx_zero 2 v
        have hlt := v.level.isLt
        rcases (by omega : v.level.val = 0 ∨ v.level.val = 1 ∨ v.level.val = 2) with h0 | h1 | h2
        · have heq : v = ⟨0, ⟨0, by decide⟩⟩ :=
            SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext h0, hv⟩
          subst heq; simp
        · have heq : v = ⟨1, ⟨0, by decide⟩⟩ :=
            SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext h1, hv⟩
          subst heq; simp
        · have heq : v = ⟨2, ⟨0, by decide⟩⟩ :=
            SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext h2, hv⟩
          subst heq
          exact Quotient.sound ((orbitSetoid_rel G).mpr horb)
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  rw [Nat.card_congr qEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Section 3.2.1(3) witness (`h = 3, r = 2`)**: `15` nodes, `4` orbits of sizes `1, 2, 4, 8`,
`35` same-level pairs, and `7` distinct level-pair difference classes. -/
theorem balancedTreeConst_witness_three_two :
    Fintype.card (SimpleGraph.BalancedTreeVertex 3 (constBranching 2 3 (by decide))) = 15 ∧
      Nat.card (Quotient (orbitSetoid (balancedTreeConst 2 3 (by decide)))) = 4 ∧
      (∑ k ∈ Finset.Icc 1 3, 2 ^ k * (2 ^ k - 1) / 2) = 35 ∧
      3 * (3 + 1) / 2 + 1 = 7 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [card_balancedTreeConst_eq_sum]; decide
  · exact card_balancedTreeConst_orbitQuotient (by decide)
  · decide

/-- **Section 3.2.1(3) witness (`h = 3, r = 3`)**: `40` nodes, `4` orbits of sizes `1, 3, 9, 27`,
`390` same-level pairs (`3 + 36 + 351`), and `7` distinct level-pair difference classes. -/
theorem balancedTreeConst_witness_three_three :
    Fintype.card (SimpleGraph.BalancedTreeVertex 3 (constBranching 3 3 (by decide))) = 40 ∧
      Nat.card (Quotient (orbitSetoid (balancedTreeConst 3 3 (by decide)))) = 4 ∧
      (∑ k ∈ Finset.Icc 1 3, 3 ^ k * (3 ^ k - 1) / 2) = 390 ∧
      3 * (3 + 1) / 2 + 1 = 7 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [card_balancedTreeConst_eq_sum]; decide
  · exact card_balancedTreeConst_orbitQuotient (by decide)
  · decide

end BalancedTrees

end Papers.arxiv_2109_00413
