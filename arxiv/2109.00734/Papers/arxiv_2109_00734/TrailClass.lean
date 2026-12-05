module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Osumi, "Ramsey Numbers of
   Trails", arXiv:2109.00734 (v1), https://arxiv.org/abs/2109.00734, DOI:
   https://doi.org/10.1587/transfun.2021DMP0003. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.ClassRamsey
public import PaperLib.Combinatorics.Ramsey.PathRamsey
public import PaperLib.Combinatorics.SimpleGraph.EulerianTrails

/-!
# Trail Graph Classes, Trail Ramsey Numbers, and Small Diagonal Values

Paper-specific formalization of the Eulerian `k`-vertex trail graph classes
`trailGraphClass k` ($\mathcal{T}_k$) and two-color trail Ramsey numbers
`trailRamseyNumber k l` ($R(\mathcal{T}_k, \mathcal{T}_\ell)$) from Sections 1 and 2 of
Masatoshi Osumi, *Ramsey Numbers of Trails*, `arXiv:2109.00734v1`, built on the canonical
`SimpleGraph.ClassContains`, `SimpleGraph.classRamseyNumber₂`, `SimpleGraph.IsTrailGraph`, and
`SimpleGraph.HasTrailOfVertices` APIs.

## Main declarations

- **Trail classes and trail Ramsey numbers**: `trailGraphClass`, `trailGraphClass_def`,
  `trailGraphClass_apply`, `trailRamseyNumber`, `trailRamseyNumber_def`.
- **Containment equivalence and path/cycle membership**: `isGraphClass_trailGraphClass`,
  `classContains_trailGraphClass_iff`, `classContains_trailGraphClass_mono`,
  `trailGraphClass_pathGraph`, `trailGraphClass_cycleGraph`.
- **Threshold, symmetry, monotonicity, and path upper bound**: `trailRamseyNumber_le_iff`,
  `trailRamseyNumber_le_iff_forall`, `hasTrailOfVertices_or_compl_of_trailRamseyNumber_le`,
  `lt_trailRamseyNumber_of_avoid`, `trailRamseyNumber_comm`, `trailRamseyNumber_mono`,
  `trailRamseyNumber_le_edgeRamseyNumber₂_pathGraph`, `trailRamseyNumber_le_add_div_two_sub_one`.
- **Boundary and exact small values**: `trailRamseyNumber_one_left`,
  `trailRamseyNumber_one_right`, `trailRamseyNumber_two_two`, `trailRamseyNumber_three_three`,
  `trailRamseyNumber_four_four`, `trailRamseyNumber_four_lt_pathRamsey_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.00734v1`, Sections 1–2):
- Lines 67–73, 133–137: `trailGraphClass`, `trailRamseyNumber`,
  `classContains_trailGraphClass_iff`, `trailGraphClass_pathGraph`, `trailGraphClass_cycleGraph`.
- Lines 171–183: `trailRamseyNumber_le_iff`, `trailRamseyNumber_le_iff_forall`,
  `hasTrailOfVertices_or_compl_of_trailRamseyNumber_le`, `lt_trailRamseyNumber_of_avoid`.
- Lines 196–225: `trailRamseyNumber_le_edgeRamseyNumber₂_pathGraph`,
  `trailRamseyNumber_two_two`, `trailRamseyNumber_three_three`, `trailRamseyNumber_four_four`,
  `trailRamseyNumber_four_lt_pathRamsey_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_00734

open SimpleGraph

/-! ### 1. Trail Graph Classes and Trail Ramsey Numbers -/

section TrailDefinitions

/-- The Eulerian `k`-vertex trail graph class $\mathcal{T}_k$ on `Type`-level vertex sets. -/
def trailGraphClass (k : ℕ) : GraphClass := fun ⦃_⦄ G ↦ IsTrailGraph k G

/-- Definitional unfolding of `trailGraphClass`. -/
lemma trailGraphClass_def (k : ℕ) :
    trailGraphClass k = fun ⦃_⦄ G ↦ IsTrailGraph k G := by rfl

/-- Membership characterization for `trailGraphClass`. -/
@[simp, grind =]
lemma trailGraphClass_apply (k : ℕ) {V : Type} (G : SimpleGraph V) :
    trailGraphClass k G ↔ IsTrailGraph k G := by rfl

/-- The two-color **trail Ramsey number** of `(k, l)`, defined as the class Ramsey number
`classRamseyNumber₂ (trailGraphClass k) (trailGraphClass l)`. -/
noncomputable def trailRamseyNumber (k l : ℕ) : ℕ :=
  classRamseyNumber₂ (trailGraphClass k) (trailGraphClass l)

/-- Definitional unfolding of `trailRamseyNumber`. -/
lemma trailRamseyNumber_def (k l : ℕ) :
    trailRamseyNumber k l = classRamseyNumber₂ (trailGraphClass k) (trailGraphClass l) := by rfl

/-- For every `k : ℕ`, `trailGraphClass k` is closed under graph isomorphism. -/
theorem isGraphClass_trailGraphClass (k : ℕ) : IsGraphClass (trailGraphClass k) := by
  rw [isGraphClass_def]
  intro V₁ V₂ G₁ G₂ e h
  exact (trailGraphClass_apply k G₂).mpr
    (e.isTrailGraph_iff.mp ((trailGraphClass_apply k G₁).mp h))

/-- A simple graph `G` (on an arbitrary universe-polymorphic vertex type) class-contains
`trailGraphClass k` if and only if `G.HasTrailOfVertices k`. -/
theorem classContains_trailGraphClass_iff {k : ℕ} {V : Type*} (G : SimpleGraph V) :
    ClassContains (trailGraphClass k) G ↔ G.HasTrailOfVertices k := by
  rw [classContains_iff]
  refine ⟨fun ⟨_, H, hH, hHG⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact hasTrailOfVertices_of_isTrailGraph_isContained
      ((trailGraphClass_apply k H).mp hH) hHG
  · obtain ⟨r, H, hH, hHG⟩ := h.exists_fin_isTrailGraph_isContained
    exact ⟨Fin r, H, (trailGraphClass_apply k H).mpr hH, hHG⟩

/-- Prefix monotonicity for class-containment of Eulerian trail classes: if `1 ≤ k ≤ m` and `G`
class-contains `trailGraphClass m`, then `G` class-contains `trailGraphClass k`. -/
theorem classContains_trailGraphClass_mono {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hm : ClassContains (trailGraphClass m) G) :
    ClassContains (trailGraphClass k) G := by
  rw [classContains_trailGraphClass_iff] at hm ⊢
  exact hm.mono_length hk hkm

/-- For every `k ≥ 1`, the path graph `pathGraph k` belongs to `trailGraphClass k`. -/
theorem trailGraphClass_pathGraph {k : ℕ} (hk : 1 ≤ k) : trailGraphClass k (pathGraph k) :=
  (trailGraphClass_apply k _).mpr (isTrailGraph_pathGraph hk)

/-- For every `m ≥ 3`, the cycle graph `cycleGraph m` belongs to `trailGraphClass (m + 1)`. -/
theorem trailGraphClass_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    trailGraphClass (m + 1) (cycleGraph m) :=
  (trailGraphClass_apply (m + 1) _).mpr (isTrailGraph_cycleGraph hm)

end TrailDefinitions

/-! ### 2. Trail Ramsey Thresholds, Monotonicity, and Path Upper Bound -/

section TrailRamseyThresholds

private lemma exists_finite_trailGraphClass {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), trailGraphClass k H :=
  ⟨Fin k, inferInstance, pathGraph k, trailGraphClass_pathGraph hk⟩

/-- Threshold arrow characterization of `trailRamseyNumber` for `1 ≤ k` and `1 ≤ l`. -/
theorem trailRamseyNumber_le_iff {k l N : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    trailRamseyNumber k l ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsClassRamsey₂ (trailGraphClass k) (trailGraphClass l) := by
  rw [trailRamseyNumber_def]
  exact classRamseyNumber₂_le_iff_of_finite
    (exists_finite_trailGraphClass hk) (exists_finite_trailGraphClass hl)

/-- Complement threshold characterization of `trailRamseyNumber` for `1 ≤ k` and `1 ≤ l`. -/
theorem trailRamseyNumber_le_iff_forall {k l N : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    trailRamseyNumber k l ≤ N ↔
      ∀ G : SimpleGraph (Fin N), G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices l := by
  rw [trailRamseyNumber_def,
    classRamseyNumber₂_le_iff_forall_of_finite
      (exists_finite_trailGraphClass hk) (exists_finite_trailGraphClass hl)]
  simp only [classContains_trailGraphClass_iff]

/-- Any finite graph `G` on `V` with `trailRamseyNumber k l ≤ Nat.card V` (`1 ≤ k`, `1 ≤ l`)
admits a `k`-vertex trail in `G` or an `l`-vertex trail in `Gᶜ`. -/
theorem hasTrailOfVertices_or_compl_of_trailRamseyNumber_le {k l : ℕ} {V : Type*} [Finite V]
    {G : SimpleGraph V} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hN : trailRamseyNumber k l ≤ Nat.card V) :
    G.HasTrailOfVertices k ∨ Gᶜ.HasTrailOfVertices l := by
  have h := classContains_or_compl_of_classRamseyNumber₂_le
    (exists_finite_trailGraphClass hk) (exists_finite_trailGraphClass hl) (G := G) hN
  simpa only [classContains_trailGraphClass_iff] using h

/-- Lower-bound principle for `trailRamseyNumber`: if `G` on a finite type `V` avoids `k`-vertex
trails and `Gᶜ` avoids `l`-vertex trails (`1 ≤ k`, `1 ≤ l`), then
`Nat.card V < trailRamseyNumber k l`. -/
theorem lt_trailRamseyNumber_of_avoid {k l : ℕ} {V : Type*} [Finite V] {G : SimpleGraph V}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hG₀ : ¬ G.HasTrailOfVertices k)
    (hG₁ : ¬ Gᶜ.HasTrailOfVertices l) : Nat.card V < trailRamseyNumber k l :=
  lt_classRamseyNumber₂_of_avoid (exists_finite_trailGraphClass hk)
    (exists_finite_trailGraphClass hl)
    ((classContains_trailGraphClass_iff G).not.mpr hG₀)
    ((classContains_trailGraphClass_iff Gᶜ).not.mpr hG₁)

/-- Symmetry of `trailRamseyNumber`. -/
theorem trailRamseyNumber_comm (k l : ℕ) : trailRamseyNumber k l = trailRamseyNumber l k :=
  classRamseyNumber₂_comm (trailGraphClass k) (trailGraphClass l)

/-- Monotonicity of `trailRamseyNumber`: if `1 ≤ k ≤ k'` and `1 ≤ l ≤ l'`, then
`trailRamseyNumber k l ≤ trailRamseyNumber k' l'`. -/
theorem trailRamseyNumber_mono {k k' l l' : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hkk' : k ≤ k') (hll' : l ≤ l') : trailRamseyNumber k l ≤ trailRamseyNumber k' l' := by
  rw [trailRamseyNumber_le_iff_forall hk hl]
  intro G
  rcases (trailRamseyNumber_le_iff_forall (hk.trans hkk') (hl.trans hll')).mp le_rfl G with
    hk' | hl'
  · exact Or.inl (hk'.mono_length hk hkk')
  · exact Or.inr (hl'.mono_length hl hll')

/-- Upper bound by path Ramsey numbers: for `1 ≤ k` and `1 ≤ l`,
`trailRamseyNumber k l ≤ edgeRamseyNumber₂ (pathGraph k) (pathGraph l)`. -/
theorem trailRamseyNumber_le_edgeRamseyNumber₂_pathGraph {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    trailRamseyNumber k l ≤ edgeRamseyNumber₂ (pathGraph k) (pathGraph l) :=
  classRamseyNumber₂_le_edgeRamseyNumber₂
    (trailGraphClass_pathGraph hk) (trailGraphClass_pathGraph hl)

/-- Gerencsér–Gyárfás upper bound for trail Ramsey numbers: for `2 ≤ k ≤ l`,
`trailRamseyNumber k l ≤ l + k / 2 - 1`. -/
theorem trailRamseyNumber_le_add_div_two_sub_one {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) :
    trailRamseyNumber k l ≤ l + k / 2 - 1 :=
  (trailRamseyNumber_le_edgeRamseyNumber₂_pathGraph (by omega) (by omega)).trans
    (edgeRamseyNumber₂_pathGraph_le hk hkl)

end TrailRamseyThresholds

/-! ### 3. Boundary and Small Exact Trail Ramsey Numbers (`k = 1, 2, 3, 4`) -/

section SmallTrailRamseyEvaluations

/-- Exact boundary value: for every `1 ≤ l`, `trailRamseyNumber 1 l = 1`. -/
theorem trailRamseyNumber_one_left {l : ℕ} (hl : 1 ≤ l) : trailRamseyNumber 1 l = 1 := by
  apply le_antisymm
  · exact (trailRamseyNumber_le_edgeRamseyNumber₂_pathGraph le_rfl hl).trans_eq
      (edgeRamseyNumber₂_pathGraph_one_left hl)
  · have h0 : ¬ (⊥ : SimpleGraph (Fin 0)).HasTrailOfVertices 1 := by
      rw [hasTrailOfVertices_iff]
      rintro ⟨u, -⟩
      exact Fin.elim0 u
    have h1 : ¬ (⊥ : SimpleGraph (Fin 0))ᶜ.HasTrailOfVertices l := by
      rw [hasTrailOfVertices_iff]
      rintro ⟨u, -⟩
      exact Fin.elim0 u
    have hlt := lt_trailRamseyNumber_of_avoid le_rfl hl h0 h1
    rw [Nat.card_fin] at hlt
    omega

/-- Exact boundary value: for every `1 ≤ k`, `trailRamseyNumber k 1 = 1`. -/
theorem trailRamseyNumber_one_right {k : ℕ} (hk : 1 ≤ k) : trailRamseyNumber k 1 = 1 := by
  rw [trailRamseyNumber_comm, trailRamseyNumber_one_left hk]

private lemma card_edgeFinset_fin_one (G : SimpleGraph (Fin 1)) [Fintype G.edgeSet] :
    G.edgeFinset.card = 0 := by
  have hempty : G.edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      refine iff_of_false (fun he ↦ ?_) (Set.notMem_empty _)
      exact G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim a b)
  rw [← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset, hempty, Set.ncard_empty]

private lemma card_edgeFinset_le_one_fin_two (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ 1 := by
  have hsub : G.edgeFinset ⊆ {s(0, 1)} := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      fin_cases a <;> fin_cases b
      · exact absurd rfl (G.ne_of_adj he)
      · exact Finset.mem_singleton_self _
      · exact Finset.mem_singleton.mpr Sym2.eq_swap
      · exact absurd rfl (G.ne_of_adj he)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

/-- Exact diagonal evaluation $R(\mathcal{T}_2, \mathcal{T}_2) = 2$. -/
theorem trailRamseyNumber_two_two : trailRamseyNumber 2 2 = 2 := by
  apply le_antisymm
  · exact (trailRamseyNumber_le_add_div_two_sub_one (by decide) le_rfl).trans (by decide)
  · have hbot : (⊥ : SimpleGraph (Fin 1)).edgeFinset.card < 2 - 1 := by
      rw [card_edgeFinset_fin_one]
      omega
    have hcompl : (⊥ : SimpleGraph (Fin 1))ᶜ.edgeFinset.card < 2 - 1 := by
      rw [card_edgeFinset_fin_one]
      omega
    have hlt := lt_trailRamseyNumber_of_avoid (by decide) (by decide)
      (not_hasTrailOfVertices_of_card_edgeFinset_lt hbot)
      (not_hasTrailOfVertices_of_card_edgeFinset_lt hcompl)
    rw [Nat.card_fin] at hlt
    omega

/-- Exact diagonal evaluation $R(\mathcal{T}_3, \mathcal{T}_3) = 3$. -/
theorem trailRamseyNumber_three_three : trailRamseyNumber 3 3 = 3 := by
  apply le_antisymm
  · exact (trailRamseyNumber_le_add_div_two_sub_one (by decide) le_rfl).trans (by decide)
  · have htop : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card < 3 - 1 :=
      lt_of_le_of_lt (card_edgeFinset_le_one_fin_two _) (by decide)
    have hcompl : (⊤ : SimpleGraph (Fin 2))ᶜ.edgeFinset.card < 3 - 1 :=
      lt_of_le_of_lt (card_edgeFinset_le_one_fin_two _) (by decide)
    have hlt := lt_trailRamseyNumber_of_avoid (by decide) (by decide)
      (not_hasTrailOfVertices_of_card_edgeFinset_lt htop)
      (not_hasTrailOfVertices_of_card_edgeFinset_lt hcompl)
    rw [Nat.card_fin] at hlt
    omega

private lemma card_edgeFinset_add_compl_fin_four (G : SimpleGraph (Fin 4))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = 6 := by
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heG heGc
    induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at heG heGc
      exact ((G.compl_adj a b).mp heGc).2 heG
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      by_cases hab : G.Adj a b
      · simp [hab, G.ne_of_adj hab]
      · simp [hab]
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hnbr : (⊤ : SimpleGraph (Fin 4)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have htop : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
    have hsum := (⊤ : SimpleGraph (Fin 4)).sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion, htop]

private lemma isActiveConnected_of_three_le_card_edgeFinset_fin_four
    {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj] (h3 : 3 ≤ G.edgeFinset.card) :
    G.IsActiveConnected := by
  by_contra hnot
  rw [isActiveConnected_iff] at hnot
  push Not at hnot
  obtain ⟨u, v, hu, hv, hnot_reach⟩ := hnot
  obtain ⟨u', huu'⟩ := exists_adj_iff_not_isIsolated.mpr hu
  obtain ⟨v', hvv'⟩ := exists_adj_iff_not_isIsolated.mpr hv
  have hu_ne : u ≠ u' := G.ne_of_adj huu'
  have hv_ne : v ≠ v' := G.ne_of_adj hvv'
  have h1 : u ≠ v := fun h ↦ hnot_reach (h ▸ Reachable.rfl)
  have h2 : u ≠ v' := fun h ↦ hnot_reach (h ▸ hvv'.symm.reachable)
  have h3' : u' ≠ v := fun h ↦ hnot_reach (h ▸ huu'.reachable)
  have h4 : u' ≠ v' := fun h ↦ hnot_reach (huu'.reachable.trans (h ▸ hvv'.symm.reachable))
  have hpair_card : ({u, u', v, v'} : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hu_ne, h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3', h4]),
      Finset.card_pair hv_ne]
  have huniv : ({u, u', v, v'} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hpair_card)
  have hsub : G.edgeFinset ⊆ {s(u, u'), s(v, v')} := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp he
      have hne : x ≠ y := G.ne_of_adj hxy
      have hx : x ∈ ({u, u', v, v'} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ x
      have hy : y ∈ ({u, u', v, v'} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact absurd hxy.reachable hnot_reach
      · exact absurd (hxy.reachable.trans hvv'.symm.reachable) hnot_reach
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl hne
      · exact absurd (huu'.reachable.trans hxy.reachable) hnot_reach
      · exact absurd (huu'.reachable.trans (hxy.reachable.trans hvv'.symm.reachable)) hnot_reach
      · exact absurd hxy.symm.reachable hnot_reach
      · exact absurd (huu'.reachable.trans hxy.symm.reachable) hnot_reach
      · exact absurd rfl hne
      · exact Or.inr rfl
      · exact absurd (hxy.symm.reachable.trans hvv'.symm.reachable) hnot_reach
      · exact absurd (huu'.reachable.trans (hxy.symm.reachable.trans hvv'.symm.reachable))
          hnot_reach
      · exact Or.inr Sym2.eq_swap
      · exact absurd rfl hne
  have hle : G.edgeFinset.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private lemma neighborFinset_eq_erase_of_degree_three_fin_four
    {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj] {x : Fin 4} (hdeg : H.degree x = 3) :
    H.neighborFinset x = Finset.univ.erase x := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · rw [mem_neighborFinset] at hy
    exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hy).symm, Finset.mem_univ y⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
      card_neighborFinset_eq_degree, hdeg]

private lemma hasTrailOfVertices_or_compl_of_three_le_card_edgeFinset_fin_four
    (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj] (h3 : 3 ≤ H.edgeFinset.card) :
    H.HasTrailOfVertices 4 ∨ Hᶜ.HasTrailOfVertices 4 := by
  have hact := isActiveConnected_of_three_le_card_edgeFinset_fin_four h3
  by_cases hodd : H.oddDegreeFinset.card ≤ 2
  · exact Or.inl (hasTrailOfVertices_of_isActiveConnected_of_card_odd_le_two
      ⟨0⟩ hact hodd (by decide) (by omega))
  · push Not at hodd
    have heven_odd : Even H.oddDegreeFinset.card := H.even_card_oddDegreeFinset
    have hle4 : H.oddDegreeFinset.card ≤ 4 := (Finset.card_le_univ _).trans_eq (by simp)
    have hodd4 : H.oddDegreeFinset.card = 4 := by
      obtain ⟨r, hr⟩ := heven_odd
      omega
    have hodd_univ : H.oddDegreeFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hodd4)
    have hall_odd : ∀ x : Fin 4, Odd (H.degree x) := fun x ↦
      (mem_oddDegreeFinset H x).mp (hodd_univ ▸ Finset.mem_univ x)
    have hall_deg : ∀ x : Fin 4, H.degree x = 1 ∨ H.degree x = 3 := fun x ↦ by
      have hlt : H.degree x < 4 := by simpa using H.degree_lt_card_verts x
      obtain ⟨r, hr⟩ := hall_odd x
      omega
    let S₃ : Finset (Fin 4) := Finset.univ.filter fun x ↦ H.degree x = 3
    have hsum_deg : ∑ x : Fin 4, H.degree x = 2 * H.edgeFinset.card :=
      H.sum_degrees_eq_twice_card_edges
    have hsum_S3 : ∑ x : Fin 4, H.degree x = 2 * S₃.card + 4 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin 4)) (fun x ↦ H.degree x = 3) (fun x ↦ H.degree x)
      have hs1 : ∑ x ∈ S₃, H.degree x = 3 * S₃.card := by
        rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2]
        simp [S₃, mul_comm]
      have hs2 : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 ↦ ¬ H.degree x = 3), H.degree x =
          (Finset.univ.filter (fun x : Fin 4 ↦ ¬ H.degree x = 3)).card := by
        have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin 4 ↦ ¬ H.degree x = 3),
            H.degree x = 1 := fun x hx ↦ (hall_deg x).resolve_right (Finset.mem_filter.mp hx).2
        rw [Finset.sum_congr rfl h1]
        simp
      have hdisj : Disjoint S₃ (Finset.univ.filter fun x : Fin 4 ↦ ¬ H.degree x = 3) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion :
          S₃ ∪ Finset.univ.filter (fun x : Fin 4 ↦ ¬ H.degree x = 3) = Finset.univ := by
        ext x
        simp [S₃, em]
      have hcard_split :
          S₃.card + (Finset.univ.filter (fun x : Fin 4 ↦ ¬ H.degree x = 3)).card = 4 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      change ∑ x ∈ S₃, H.degree x +
        ∑ x ∈ Finset.univ.filter (fun x : Fin 4 ↦ ¬ H.degree x = 3), H.degree x =
        ∑ x : Fin 4, H.degree x at hsplit
      omega
    have hedge_S3 : H.edgeFinset.card = S₃.card + 2 := by omega
    have hS3_le : S₃.card ≤ 4 := (Finset.card_le_univ _).trans_eq (by simp)
    rcases Nat.lt_or_ge S₃.card 2 with hlt2 | hge2
    · have hS3_1 : S₃.card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hS3_1
      have hu_deg : H.degree u = 3 := by
        have hu_mem : u ∈ S₃ := hu ▸ Finset.mem_singleton_self u
        exact (Finset.mem_filter.mp hu_mem).2
      have hnbr_u := neighborFinset_eq_erase_of_degree_three_fin_four hu_deg
      have hnot_adj : ∀ x ∈ Finset.univ.erase u, ∀ y ∈ Finset.univ.erase u, ¬ H.Adj x y := by
        intro x hx y hy hxy
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        have hx_not : x ∉ S₃ := by
          rw [hu, Finset.mem_singleton]
          exact hxu
        have hx_deg : H.degree x = 1 := (hall_deg x).resolve_right fun h3x ↦
          hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h3x⟩)
        have hux_adj : H.Adj u x := (mem_neighborFinset H u x).mp (hnbr_u ▸ hx)
        have hsub : {u, y} ⊆ H.neighborFinset x := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          exacts [hux_adj.symm, hxy]
        have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
        have h2 : 2 ≤ H.degree x := by
          rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hyu.symm]
          exact Finset.card_le_card hsub
        omega
      have herase_card : Fintype.card (Finset.univ.erase u : Finset (Fin 4)) = 3 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
      let e : Fin 3 ≃ (Finset.univ.erase u : Finset (Fin 4)) :=
        (Fintype.equivFinOfCardEq herase_card).symm
      have hc3 : cycleGraph 3 ⊑ Hᶜ := by
        refine ⟨⟨⟨fun i ↦ (e i).1, fun {i j} hij ↦ ?_⟩, Subtype.val_injective.comp e.injective⟩⟩
        have hne_ij : (e i).1 ≠ (e j).1 :=
          (Subtype.val_injective.comp e.injective).ne ((cycleGraph 3).ne_of_adj hij)
        exact ⟨hne_ij, hnot_adj _ (e i).2 _ (e j).2⟩
      exact Or.inr (hasTrailOfVertices_of_cycleGraph_isContained (by decide) hc3)
    · by_cases hS3_4 : S₃.card = 4
      · have hS3_univ : S₃ = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hS3_4)
        have hH_top : H = ⊤ := by
          ext x y
          refine ⟨fun h ↦ H.ne_of_adj h, fun hne ↦ ?_⟩
          have hx_mem : x ∈ S₃ := hS3_univ ▸ Finset.mem_univ x
          have hx_deg : H.degree x = 3 := (Finset.mem_filter.mp hx_mem).2
          have hmem : y ∈ H.neighborFinset x := by
            rw [neighborFinset_eq_erase_of_degree_three_fin_four hx_deg, Finset.mem_erase]
            exact ⟨hne.symm, Finset.mem_univ y⟩
          exact (mem_neighborFinset H x y).mp hmem
        rw [hH_top]
        exact Or.inl (hasTrailOfVertices_of_pathGraph_isContained (by decide)
          (Copy.ofLE (pathGraph 4) ⊤ le_top).isContained)
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S₃.card)
        have hlt_univ : S₃.card < (Finset.univ : Finset (Fin 4)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
        have ha_deg : H.degree a = 3 := (Finset.mem_filter.mp ha).2
        have hb_deg : H.degree b = 3 := (Finset.mem_filter.mp hb).2
        have hca : c ≠ a := fun h ↦ hc_not (h ▸ ha)
        have hcb : c ≠ b := fun h ↦ hc_not (h ▸ hb)
        have hac : H.Adj a c := (mem_neighborFinset H a c).mp
          ((neighborFinset_eq_erase_of_degree_three_fin_four ha_deg).symm ▸
            Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩)
        have hbc : H.Adj b c := (mem_neighborFinset H b c).mp
          ((neighborFinset_eq_erase_of_degree_three_fin_four hb_deg).symm ▸
            Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩)
        have hsub : {a, b} ⊆ H.neighborFinset c := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          exacts [hac.symm, hbc.symm]
        have h2 : 2 ≤ H.degree c := by
          rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hab]
          exact Finset.card_le_card hsub
        have hc_deg : H.degree c = 1 := (hall_deg c).resolve_right fun h3c ↦
          hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h3c⟩)
        omega

/-- Exact diagonal evaluation $R(\mathcal{T}_4, \mathcal{T}_4) = 4$. -/
theorem trailRamseyNumber_four_four : trailRamseyNumber 4 4 = 4 := by
  apply le_antisymm
  · rw [trailRamseyNumber_le_iff_forall (by decide) (by decide)]
    intro G
    classical
    have hsum := card_edgeFinset_add_compl_fin_four G
    rcases le_or_gt 3 G.edgeFinset.card with hG3 | hGlt
    · exact hasTrailOfVertices_or_compl_of_three_le_card_edgeFinset_fin_four G hG3
    · have hGc3 : 3 ≤ Gᶜ.edgeFinset.card := by omega
      rcases hasTrailOfVertices_or_compl_of_three_le_card_edgeFinset_fin_four Gᶜ hGc3 with
        hGc | hGcc
      · exact Or.inr hGc
      · rw [compl_compl] at hGcc
        exact Or.inl hGcc
  · have hp3 : (pathGraph 3).edgeFinset.card < 4 - 1 := by
      rw [(isTrailGraph_pathGraph (by decide)).card_edgeFinset]
      omega
    have hpc3 : (pathGraph 3)ᶜ.edgeFinset.card < 4 - 1 := by
      have hsub : (pathGraph 3)ᶜ.edgeFinset ⊆ {s(0, 2)} := by
        intro e he
        induction e using Sym2.ind with | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet, compl_adj, pathGraph_adj] at he
          fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      omega
    have hlt := lt_trailRamseyNumber_of_avoid (by decide) (by decide)
      (not_hasTrailOfVertices_of_card_edgeFinset_lt hp3)
      (not_hasTrailOfVertices_of_card_edgeFinset_lt hpc3)
    rw [Nat.card_fin] at hlt
    omega

/-- Strict separation from path Ramsey numbers at $k = 4$:
`trailRamseyNumber 4 4 < edgeRamseyNumber₂ (pathGraph 4) (pathGraph 4)`. -/
theorem trailRamseyNumber_four_lt_pathRamsey_four :
    trailRamseyNumber 4 4 < edgeRamseyNumber₂ (pathGraph 4) (pathGraph 4) := by
  rw [trailRamseyNumber_four_four, edgeRamseyNumber₂_pathGraph_four_four]
  decide

end SmallTrailRamseyEvaluations

end Papers.arxiv_2109_00734
