module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.Defs
public import Papers.arxiv_2109_03025.SimpleHypergraphs
import Papers.arxiv_2109_03025.Expressibility
import Papers.arxiv_2109_03025.Construction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The graph case `k = 2` (Section 4)

Formalization of the graph (`2`-hypergraph) development in Section 4 of arXiv:2109.03025:
* Claim 4.1 (`cl_zero_total_weight`): reducing to `Λ_∅(H) = 0`.
* Definition 4.3 (`edgeSimpleGraph`, `vertexSimpleGraph`, `edgeWeightGroup`, `vertexWeightGroup`,
  `edgeSimpleFamily`, `vertexSimpleFamily`) and their identification with `(2, a)`- and
  `(1, a)`-simple `2`-hypergraphs (`isSimple_edgeSimpleGraph`, `isSimple_vertexSimpleGraph`).
* Lemma 4.4 (`lem_SG`), together with the vertex-weight elimination claim (`cl_graph_one`).
* Lemma 4.5 (`lem_exists_edge`) via the four-term alternating sum `G - G₁ - G₂ + G₁₂`.
* Lemma 4.6 (`lem_exists_vertex`) via collapsing `G - G'` with edge-simple graphs.
* Lemma 4.7 (`lem_SGH`) and the specialized `k = 2` characterization (`thm_core_graph`).
-/

public section

namespace Papers.arxiv_2109_03025

open scoped BigOperators

namespace Hypergraph

variable {D : Type*} {d : ℕ}

private theorem sum_subWeight_singleton_eq_two_smul [DecidableEq D] (H : Hypergraph D 2 d) :
    ∑ x ∈ H.verts, H.subWeight {x} = (2 : ℤ) • H.subWeight ∅ := by
  have h := lem_weights_of_sums_proportional H (Finset.empty_subset _) rfl (Nat.zero_le 1)
    (by omega : 1 ≤ 2)
  have hfilt : (H.verts.powersetCard 1).filter (fun Y => ∅ ⊆ Y) = H.verts.powersetCard 1 := by
    ext Y; simp
  rw [hfilt] at h
  have hpow : H.verts.powersetCard 1 = H.verts.image (fun x => ({x} : Finset D)) := by
    ext Y
    simp only [Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨hYV, hYc⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hYc
      exact ⟨x, hYV (by simp), rfl⟩
    · rintro ⟨x, hxV, rfl⟩
      exact ⟨Finset.singleton_subset_iff.mpr hxV, Finset.card_singleton x⟩
  rw [hpow, Finset.sum_image (fun x _ y _ hxy => Finset.singleton_injective hxy)] at h
  simpa using h

private theorem eq_zero_of_two_smul_eq_zero {v : Fin d → ℤ} (h : (2 : ℤ) • v = 0) : v = 0 := by
  ext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
  omega

private theorem pair_ne_of_notMem [DecidableEq D] {a b c d_ : D} (h1 : a ≠ c) (h2 : a ≠ d_) :
    ({a, b} : Finset D) ≠ {c, d_} := by
  intro heq
  have : a ∈ ({c, d_} : Finset D) := heq ▸ by simp
  simp [h1, h2] at this

/-! ### Claim 4.1: zero total weight reduction -/

/-- **Claim 4.1 (`cl:zero_total_weight`)**: Assuming `H` is locally a `ℤ`-sum of `ℋ`, there exists
`H' ∈ ℤ-Sums(ℋ)` such that `(H - H').subWeight ∅ = 0`, `H - H'` is still locally a `ℤ`-sum of `ℋ`,
and `H ∈ ℤ-Sums(Eq(ℋ)) ↔ H - H' ∈ ℤ-Sums(Eq(ℋ))`. -/
theorem cl_zero_total_weight [DecidableEq D] {k : ℕ} (ℋ : Set (Hypergraph D k d))
    (H : Hypergraph D k d) (hloc : LocallyZSum ℋ H) :
    ∃ H' : Hypergraph D k d,
      InZSums ℋ H' ∧
      (H - H').subWeight ∅ = 0 ∧
      LocallyZSum ℋ (H - H') ∧
      (InZSums (eqClass ℋ) H ↔ InZSums (eqClass ℋ) (H - H')) := by
  have h0 := hloc ∅ (Finset.empty_subset _) (Nat.zero_le k)
  rw [mem_zSums_iff_exists_list] at h0
  rcases h0 with ⟨l, hl, hsum⟩
  have hpick : ∀ p ∈ l, ∃ G ∈ ℋ, G.subWeight ∅ = p.2 := by
    intro p hp
    rcases hl p hp with ⟨G, hG, X, _, hXc, hXw⟩
    have hXe : X = ∅ := Finset.card_eq_zero.mp (by simpa using hXc)
    exact ⟨G, hG, hXe ▸ hXw⟩
  choose f hfℋ hfw using hpick
  let H' : Hypergraph D k d :=
    (l.attach.map (fun p : {p // p ∈ l} => p.1.1 • f p.1 p.2)).sum
  have hH'in : InZSums ℋ H' := by
    refine ⟨l.attach.map (fun p : {p // p ∈ l} => (p.1.1, f p.1 p.2)), ?_, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
      exact hfℋ p.1 p.2
    · rw [List.map_map]; rfl
  have hH'0 : H'.subWeight ∅ = H.subWeight ∅ := by
    have hsub : ∀ m : List {p // p ∈ l},
        (m.map (fun p : {p // p ∈ l} => p.1.1 • f p.1 p.2)).sum.subWeight ∅ =
          (m.map (fun p : {p // p ∈ l} => p.1.1 • p.1.2)).sum := by
      intro m
      induction m with
      | nil => simp [subWeight_zero]
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, subWeight_add, subWeight_smul, hfw a.1 a.2, ih]
    rw [hsub l.attach]
    have hmap : l.attach.map (fun p : {p // p ∈ l} => p.1.1 • p.1.2) =
        l.map (fun p : ℤ × (Fin d → ℤ) => p.1 • p.2) := by
      conv_rhs => rw [← List.attach_map_val (l := l)]
    rw [hmap, hsum]
  have hH'eq : InZSums (eqClass ℋ) H' := inZSums_mono (subset_eqClass ℋ) hH'in
  refine ⟨H', hH'in, ?_, ?_, ?_⟩
  · rw [subWeight_sub, hH'0, sub_self]
  · intro X _ hXk
    have h1' : H.subWeight X ∈ zSums {w | ∃ G ∈ ℋ, ∃ X' ⊆ G.verts,
        X'.card = X.card ∧ G.subWeight X' = w} := by
      by_cases hXH : X ⊆ H.verts
      · exact hloc X hXH hXk
      · rw [subWeight_eq_zero_of_not_subset H hXH]
        exact zero_mem_zSums _
    have h2 : H'.subWeight X ∈ zSums {w | ∃ G ∈ ℋ, ∃ X' ⊆ G.verts,
        X'.card = X.card ∧ G.subWeight X' = w} := by
      by_cases hXH' : X ⊆ H'.verts
      · exact locallyZSum_of_inZSums hH'eq X hXH' hXk
      · rw [subWeight_eq_zero_of_not_subset H' hXH']
        exact zero_mem_zSums _
    rw [subWeight_sub]
    exact sub_mem_zSums h1' h2
  · constructor
    · intro hH
      exact sub_inZSums hH hH'eq
    · intro hsub
      have hadd := add_inZSums hsub hH'eq
      refine inZSums_of_weight_eq hadd ?_
      funext e; simp

/-! ### Definition 4.3: edge-simple and vertex-simple `2`-hypergraphs -/

/-- The `a`-edge simple graph `S₂(a)` on vertices `u, v, w, z` (Definition 4.3): for pairwise
distinct `u, v, w, z`, edges `{u, w}` and `{v, z}` have weight `+a` while `{u, v}` and `{w, z}`
have weight `-a`. -/
@[expose] def edgeSimpleGraph [DecidableEq D] (u v w z : D) (a : Fin d → ℤ) :
    Hypergraph D 2 d where
  verts := {u, v, w, z}
  weight e :=
    if e.card = 2 then
      (if e = {u, w} then a else 0) + (if e = {v, z} then a else 0) -
      (if e = {u, v} then a else 0) - (if e = {w, z} then a else 0)
    else 0
  weight_eq_zero e he := by
    rcases he with hc | hsub
    · simp [hc]
    · by_cases hc2 : e.card = 2
      · have hne1 : e ≠ {u, w} := fun h => hsub (by
          rw [h]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
        have hne2 : e ≠ {v, z} := fun h => hsub (by
          rw [h]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
        have hne3 : e ≠ {u, v} := fun h => hsub (by
          rw [h]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
        have hne4 : e ≠ {w, z} := fun h => hsub (by
          rw [h]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
        simp [hc2, hne1, hne2, hne3, hne4]
      · simp [hc2]

/-- The `a`-vertex simple graph `S₁(a)` on vertices `u, v, w` (Definition 4.3): for pairwise
distinct `u, v, w`, edge `{v, u}` has weight `+a` and edge `{u, w}` has weight `-a`. -/
@[expose] def vertexSimpleGraph [DecidableEq D] (u v w : D) (a : Fin d → ℤ) :
    Hypergraph D 2 d where
  verts := {u, v, w}
  weight e :=
    if e.card = 2 then
      (if e = {v, u} then a else 0) - (if e = {u, w} then a else 0)
    else 0
  weight_eq_zero e he := by
    rcases he with hc | hsub
    · simp [hc]
    · by_cases hc2 : e.card = 2
      · have hne1 : e ≠ {v, u} := fun h => hsub (by
          rw [h]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
        have hne2 : e ≠ {u, w} := fun h => hsub (by
          rw [h]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp)
        simp [hc2, hne1, hne2]
      · simp [hc2]

/-- Helper predicate for four pairwise distinct vertices. -/
@[expose] def PairwiseDistinct4 (u v w z : D) : Prop :=
  u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z

/-- Helper predicate for three pairwise distinct vertices. -/
@[expose] def PairwiseDistinct3 (u v w : D) : Prop :=
  u ≠ v ∧ u ≠ w ∧ v ≠ w

theorem edgeSimpleGraph_weight_eq [DecidableEq D] {u v w z : D}
    (h : PairwiseDistinct4 u v w z) (a : Fin d → ℤ) :
    (edgeSimpleGraph u v w z a).weight {u, w} = a ∧
    (edgeSimpleGraph u v w z a).weight {v, z} = a ∧
    (edgeSimpleGraph u v w z a).weight {u, v} = -a ∧
    (edgeSimpleGraph u v w z a).weight {w, z} = -a := by
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  have h1 : ({u, w} : Finset D).card = 2 := Finset.card_pair huw
  have h2 : ({v, z} : Finset D).card = 2 := Finset.card_pair hvz
  have h3 : ({u, v} : Finset D).card = 2 := Finset.card_pair huv
  have h4 : ({w, z} : Finset D).card = 2 := Finset.card_pair hwz
  have hne12 : ({u, w} : Finset D) ≠ {v, z} := pair_ne_of_notMem huv huz
  have hne13 : ({u, w} : Finset D) ≠ {u, v} := by
    rw [Finset.pair_comm u w]; exact pair_ne_of_notMem huw.symm hvw.symm
  have hne14 : ({u, w} : Finset D) ≠ {w, z} := pair_ne_of_notMem huw huz
  have hne23 : ({v, z} : Finset D) ≠ {u, v} := by
    rw [Finset.pair_comm v z]; exact pair_ne_of_notMem huz.symm hvz.symm
  have hne24 : ({v, z} : Finset D) ≠ {w, z} := pair_ne_of_notMem hvw hvz
  have hne34 : ({u, v} : Finset D) ≠ {w, z} := pair_ne_of_notMem huw huz
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [edgeSimpleGraph, h1, hne12, hne13, hne14]
  · simp [edgeSimpleGraph, h2, hne12.symm, hne23, hne24]
  · simp [edgeSimpleGraph, h3, hne13.symm, hne23.symm, hne34]
  · simp [edgeSimpleGraph, h4, hne14.symm, hne24.symm, hne34.symm]

theorem edgeSimpleGraph_subWeight_singleton [DecidableEq D] {u v w z : D}
    (h : PairwiseDistinct4 u v w z) (a : Fin d → ℤ) (x : D) :
    (edgeSimpleGraph u v w z a).subWeight {x} = 0 := by
  have hw := edgeSimpleGraph_weight_eq h a
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  rw [subWeight_eq]
  have hsupp : ∀ e ∈ (edgeSimpleGraph u v w z a).verts.powersetCard 2,
      (edgeSimpleGraph u v w z a).weight e ≠ 0 →
        e ∈ ({ {u, w}, {v, z}, {u, v}, {w, z} } : Finset (Finset D)) := by
    intro e _ hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    apply hne
    simp [edgeSimpleGraph, h1, h2, h3, h4]
  have hsum :
      ∑ e ∈ ({ {u, w}, {v, z}, {u, v}, {w, z} } : Finset (Finset D)).filter ({x} ⊆ ·),
          (edgeSimpleGraph u v w z a).weight e =
        ∑ e ∈ ((edgeSimpleGraph u v w z a).verts.powersetCard 2).filter ({x} ⊆ ·),
          (edgeSimpleGraph u v w z a).weight e := by
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he', hx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hx⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl <;>
          (intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
           rcases hy with rfl | rfl <;> simp [edgeSimpleGraph])
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl
        · exact Finset.card_pair huw
        · exact Finset.card_pair hvz
        · exact Finset.card_pair huv
        · exact Finset.card_pair hwz
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨hp, hx⟩
      by_contra hne
      exact h2 (Finset.mem_filter.mpr ⟨hsupp e hp hne, hx⟩)
  rw [← hsum]
  have hne12 : ({u, w} : Finset D) ≠ {v, z} := pair_ne_of_notMem huv huz
  have hne13 : ({u, w} : Finset D) ≠ {u, v} := by
    rw [Finset.pair_comm u w]; exact pair_ne_of_notMem huw.symm hvw.symm
  have hne14 : ({u, w} : Finset D) ≠ {w, z} := pair_ne_of_notMem huw huz
  have hne23 : ({v, z} : Finset D) ≠ {u, v} := by
    rw [Finset.pair_comm v z]; exact pair_ne_of_notMem huz.symm hvz.symm
  have hne24 : ({v, z} : Finset D) ≠ {w, z} := pair_ne_of_notMem hvw hvz
  have hne34 : ({u, v} : Finset D) ≠ {w, z} := pair_ne_of_notMem huw huz
  rw [Finset.sum_filter]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne12, hne13, hne14,
    hne23, hne24, hne34, or_self, not_false_eq_true, Finset.sum_singleton, hw.1, hw.2.1, hw.2.2.1,
    hw.2.2.2, Finset.singleton_subset_iff]
  by_cases hxu : x = u
  · subst hxu; simp [huv, huw, huz]
  · by_cases hxv : x = v
    · subst hxv; simp [huv.symm, hvw, hvz]
    · by_cases hxw : x = w
      · subst hxw; simp [huw.symm, hvw.symm, hwz]
      · by_cases hxz : x = z
        · subst hxz; simp [huz.symm, hvz.symm, hwz.symm]
        · simp [hxu, hxv, hxw, hxz]

theorem edgeSimpleGraph_subWeight_empty [DecidableEq D] {u v w z : D}
    (h : PairwiseDistinct4 u v w z) (a : Fin d → ℤ) :
    (edgeSimpleGraph u v w z a).subWeight ∅ = 0 := by
  have h2 := sum_subWeight_singleton_eq_two_smul (edgeSimpleGraph u v w z a)
  have hsum0 : ∑ x ∈ (edgeSimpleGraph u v w z a).verts,
      (edgeSimpleGraph u v w z a).subWeight {x} = 0 :=
    Finset.sum_eq_zero fun x _ => edgeSimpleGraph_subWeight_singleton h a x
  rw [hsum0] at h2
  exact eq_zero_of_two_smul_eq_zero h2.symm

/-- Every `edgeSimpleGraph u v w z a` with pairwise distinct vertices is `(2, a)`-simple
(Definition 7.2). -/
theorem isSimple_edgeSimpleGraph [DecidableEq D] {u v w z : D}
    (h : PairwiseDistinct4 u v w z) (a : Fin d → ℤ) :
    IsSimple 2 a (edgeSimpleGraph u v w z a) := by
  let α : Fin 2 → D := fun i => if i = 0 then u else w
  let β : Fin 2 → D := fun i => if i = 0 then z else v
  refine ⟨le_rfl, α, β, ∅, ?_⟩
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  have hα : Function.Injective α := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [α]
  have hβ : Function.Injective β := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [β]
  have hAB : Disjoint (Finset.univ.image α) (Finset.univ.image β) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
    fin_cases i <;> fin_cases j <;> simp_all [α, β]
  have hw := edgeSimpleGraph_weight_eq ⟨huv, huw, huz, hvw, hvz, hwz⟩ a
  refine ⟨hα, hβ, hAB, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _, ?_, by simp,
    ?_, ?_, ?_⟩
  · ext x
    simp only [edgeSimpleGraph, Finset.union_empty, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two, α, β]
    tauto
  · intro c
    have hcard : (simpleTransversal α β c).card = 2 :=
      simpleTransversal_card hα hβ hAB c
    rw [subWeight_of_card_eq _ hcard]
    cases hc0 : c 0 <;> cases hc1 : c 1
    · have hst : simpleTransversal α β c = {u, w} := by
        ext x; simp [simpleTransversal_eq, Fin.exists_fin_two, α, β, hc0, hc1]; tauto
      have hf : (Finset.univ.filter (fun i : Fin 2 => c i = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; fin_cases i <;> simp [hc0, hc1]
      rw [hst, hf, pow_zero, one_smul, hw.1]
    · have hst : simpleTransversal α β c = {u, v} := by
        ext x; simp [simpleTransversal_eq, Fin.exists_fin_two, α, β, hc0, hc1]; tauto
      have hf : (Finset.univ.filter (fun i : Fin 2 => c i = true)).card = 1 := by
        have : Finset.univ.filter (fun i : Fin 2 => c i = true) = {1} := by
          ext i; fin_cases i <;> simp [hc0, hc1]
        rw [this]; simp
      rw [hst, hf, pow_one, neg_one_zsmul, hw.2.2.1]
    · have hst : simpleTransversal α β c = {w, z} := by
        ext x; simp [simpleTransversal_eq, Fin.exists_fin_two, α, β, hc0, hc1]; tauto
      have hf : (Finset.univ.filter (fun i : Fin 2 => c i = true)).card = 1 := by
        have : Finset.univ.filter (fun i : Fin 2 => c i = true) = {0} := by
          ext i; fin_cases i <;> simp [hc0, hc1]
        rw [this]; simp
      rw [hst, hf, pow_one, neg_one_zsmul, hw.2.2.2]
    · have hst : simpleTransversal α β c = {v, z} := by
        ext x; simp [simpleTransversal_eq, Fin.exists_fin_two, α, β, hc0, hc1]; tauto
      have hf : (Finset.univ.filter (fun i : Fin 2 => c i = true)).card = 2 := by
        have : Finset.univ.filter (fun i : Fin 2 => c i = true) = Finset.univ := by
          ext i; fin_cases i <;> simp [hc0, hc1]
        rw [this]; simp
      rw [hst, hf]; norm_num; exact hw.2.1
  · intro X _ hXc hne
    rw [subWeight_of_card_eq _ hXc]
    have h1 : X ≠ {u, w} := by
      have := hne (fun _ => false)
      rwa [show simpleTransversal α β (fun _ => false) = {u, w} by
        ext x; simp [simpleTransversal_eq, Fin.exists_fin_two, α]; tauto] at this
    have h2 : X ≠ {v, z} := by
      have := hne (fun _ => true)
      rwa [show simpleTransversal α β (fun _ => true) = {v, z} by
        ext x; simp [simpleTransversal_eq, Fin.exists_fin_two, β]; tauto] at this
    have h3 : X ≠ {u, v} := by
      have := hne (fun i : Fin 2 => i == 1)
      rwa [show simpleTransversal α β (fun i : Fin 2 => i == 1) = {u, v} by
        ext x; simp [simpleTransversal_eq, Fin.exists_fin_two, α, β]; tauto] at this
    have h4 : X ≠ {w, z} := by
      have := hne (fun i : Fin 2 => i == 0)
      rwa [show simpleTransversal α β (fun i : Fin 2 => i == 0) = {w, z} by
        ext x; simp [simpleTransversal_eq, Fin.exists_fin_two, α, β]; tauto] at this
    simp [edgeSimpleGraph, hXc, h1, h2, h3, h4]
  · intro X _ hXlt
    interval_cases hc : X.card
    · have hXe : X = ∅ := Finset.card_eq_zero.mp hc
      subst hXe
      exact edgeSimpleGraph_subWeight_empty ⟨huv, huw, huz, hvw, hvz, hwz⟩ a
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      exact edgeSimpleGraph_subWeight_singleton ⟨huv, huw, huz, hvw, hvz, hwz⟩ a x

theorem vertexSimpleGraph_weight_eq [DecidableEq D] {u v w : D}
    (h : PairwiseDistinct3 u v w) (a : Fin d → ℤ) :
    (vertexSimpleGraph u v w a).weight {v, u} = a ∧
    (vertexSimpleGraph u v w a).weight {u, w} = -a := by
  rcases h with ⟨huv, huw, hvw⟩
  have h1 : ({v, u} : Finset D).card = 2 := Finset.card_pair huv.symm
  have h2 : ({u, w} : Finset D).card = 2 := Finset.card_pair huw
  have hne : ({v, u} : Finset D) ≠ {u, w} := pair_ne_of_notMem huv.symm hvw
  exact ⟨by simp [vertexSimpleGraph, h1, hne], by simp [vertexSimpleGraph, h2, hne.symm]⟩

theorem vertexSimpleGraph_subWeight_singleton [DecidableEq D] {u v w : D}
    (h : PairwiseDistinct3 u v w) (a : Fin d → ℤ) (x : D) :
    (vertexSimpleGraph u v w a).subWeight {x} =
      (if x = v then a else 0) + (if x = w then -a else 0) := by
  have hw := vertexSimpleGraph_weight_eq h a
  rcases h with ⟨huv, huw, hvw⟩
  rw [subWeight_eq]
  have hne : ({v, u} : Finset D) ≠ {u, w} := pair_ne_of_notMem huv.symm hvw
  have hsum :
      ∑ e ∈ ({ {v, u}, {u, w} } : Finset (Finset D)).filter ({x} ⊆ ·),
          (vertexSimpleGraph u v w a).weight e =
        ∑ e ∈ ((vertexSimpleGraph u v w a).verts.powersetCard 2).filter ({x} ⊆ ·),
          (vertexSimpleGraph u v w a).weight e := by
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he', hx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hx⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl <;>
          (intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
           rcases hy with rfl | rfl <;> simp [vertexSimpleGraph])
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl
        · exact Finset.card_pair huv.symm
        · exact Finset.card_pair huw
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨_, hx⟩
      have hne1 : e ≠ {v, u} := fun h => h2 (Finset.mem_filter.mpr ⟨by simp [h], hx⟩)
      have hne2 : e ≠ {u, w} := fun h => h2 (Finset.mem_filter.mpr ⟨by simp [h], hx⟩)
      simp [vertexSimpleGraph, hne1, hne2]
  rw [← hsum, Finset.sum_filter]
  simp only [Finset.sum_insert, Finset.mem_singleton, hne, not_false_eq_true,
    Finset.sum_singleton, hw.1, hw.2, Finset.singleton_subset_iff]
  by_cases hxu : x = u
  · subst hxu; simp [huv, huw]
  · by_cases hxv : x = v
    · subst hxv; simp [huv.symm, hvw]
    · by_cases hxw : x = w
      · subst hxw; simp [huw.symm, hvw.symm]
      · simp [hxu, hxv, hxw]

theorem vertexSimpleGraph_subWeight_empty [DecidableEq D] {u v w : D}
    (h : PairwiseDistinct3 u v w) (a : Fin d → ℤ) :
    (vertexSimpleGraph u v w a).subWeight ∅ = 0 := by
  have h2 := sum_subWeight_singleton_eq_two_smul (vertexSimpleGraph u v w a)
  have hsum : ∑ x ∈ (vertexSimpleGraph u v w a).verts,
      (vertexSimpleGraph u v w a).subWeight {x} = 0 := by
    have hverts : (vertexSimpleGraph u v w a).verts = {u, v, w} := rfl
    rw [hverts]
    rcases h with ⟨huv, huw, hvw⟩
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, huv, huw, hvw, or_self,
      not_false_eq_true, Finset.sum_singleton]
    have hs1 := vertexSimpleGraph_subWeight_singleton ⟨huv, huw, hvw⟩ a u
    have hs2 := vertexSimpleGraph_subWeight_singleton ⟨huv, huw, hvw⟩ a v
    have hs3 := vertexSimpleGraph_subWeight_singleton ⟨huv, huw, hvw⟩ a w
    simpa [huv, huw, hvw, huv.symm, huw.symm, hvw.symm] using
      congrArg₂ (· + ·) hs1 (congrArg₂ (· + ·) hs2 hs3)
  rw [hsum] at h2
  exact eq_zero_of_two_smul_eq_zero h2.symm

/-- Every `vertexSimpleGraph u v w a` with pairwise distinct vertices is `(1, a)`-simple
(Definition 7.2). -/
theorem isSimple_vertexSimpleGraph [DecidableEq D] {u v w : D}
    (h : PairwiseDistinct3 u v w) (a : Fin d → ℤ) :
    IsSimple 1 a (vertexSimpleGraph u v w a) := by
  let α : Fin 1 → D := fun _ => v
  let β : Fin 1 → D := fun _ => w
  refine ⟨by omega, α, β, {u}, ?_⟩
  rcases h with ⟨huv, huw, hvw⟩
  have hα : Function.Injective α := fun i j _ => Subsingleton.elim i j
  have hβ : Function.Injective β := fun i j _ => Subsingleton.elim i j
  have hAB : Disjoint (Finset.univ.image α) (Finset.univ.image β) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, hj⟩
    exact hvw hj.symm
  have hAC : Disjoint (Finset.univ.image α) {u} := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    exact huv (Finset.mem_singleton.mp hx2).symm
  have hBC : Disjoint (Finset.univ.image β) {u} := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    exact huw (Finset.mem_singleton.mp hx2).symm
  refine ⟨hα, hβ, hAB, hAC, hBC, ?_, by simp, ?_, ?_, ?_⟩
  · ext x
    simp only [vertexSimpleGraph, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_one, α, β]
    tauto
  · intro c
    cases hc0 : c 0
    · have hst : simpleTransversal α β c = {v} := by
        ext x; simp [simpleTransversal_eq, α, β, hc0]
      have hf : (Finset.univ.filter (fun i : Fin 1 => c i = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; fin_cases i; simp [hc0]
      rw [hst, hf, pow_zero, one_smul,
        vertexSimpleGraph_subWeight_singleton ⟨huv, huw, hvw⟩ a v]
      simp [hvw]
    · have hst : simpleTransversal α β c = {w} := by
        ext x; simp [simpleTransversal_eq, α, β, hc0]
      have hf : (Finset.univ.filter (fun i : Fin 1 => c i = true)).card = 1 := by
        have : Finset.univ.filter (fun i : Fin 1 => c i = true) = {0} := by
          ext i; fin_cases i; simp [hc0]
        rw [this]; simp
      rw [hst, hf, pow_one, neg_one_zsmul,
        vertexSimpleGraph_subWeight_singleton ⟨huv, huw, hvw⟩ a w]
      simp [hvw.symm]
  · intro X _ hXc hne
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hXc
    have hxv : x ≠ v := fun hx => by
      have := hne (fun _ => false)
      rw [hx] at this
      exact this (by ext y; simp [simpleTransversal_eq, α])
    have hxw : x ≠ w := fun hx => by
      have := hne (fun _ => true)
      rw [hx] at this
      exact this (by ext y; simp [simpleTransversal_eq, β])
    rw [vertexSimpleGraph_subWeight_singleton ⟨huv, huw, hvw⟩ a x]
    simp [hxv, hxw]
  · intro X _ hXlt
    have hXe : X = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hXe
    exact vertexSimpleGraph_subWeight_empty ⟨huv, huw, hvw⟩ a

/-- Edge weight group `W₂(H)` from Equation (4.2) of Section 4. -/
@[expose] def edgeWeightGroup [DecidableEq D] (H : Hypergraph D 2 d) : Set (Fin d → ℤ) :=
  zSums (levelWeights ({H} : Set (Hypergraph D 2 d)) 2)

/-- Vertex weight group `W₁(H)` from Equation (4.3) of Section 4. -/
@[expose] def vertexWeightGroup [DecidableEq D] (H : Hypergraph D 2 d) : Set (Fin d → ℤ) :=
  zSums (levelWeights ({H} : Set (Hypergraph D 2 d)) 1)

/-- The family `𝒮₂(H)` of `H`-edge-simple graphs (Definition 4.3). -/
@[expose] def edgeSimpleFamily [DecidableEq D] (H : Hypergraph D 2 d) : Set (Hypergraph D 2 d) :=
  {S | ∃ (u v w z : D) (a : Fin d → ℤ),
    PairwiseDistinct4 u v w z ∧ a ∈ edgeWeightGroup H ∧ S = edgeSimpleGraph u v w z a}

/-- The family `𝒮₁(H)` of `H`-vertex-simple graphs (Definition 4.3). -/
@[expose] def vertexSimpleFamily [DecidableEq D] (H : Hypergraph D 2 d) : Set (Hypergraph D 2 d) :=
  {S | ∃ (u v w : D) (a : Fin d → ℤ),
    PairwiseDistinct3 u v w ∧ a ∈ vertexWeightGroup H ∧ S = vertexSimpleGraph u v w a}

/-! ### Lemma 4.4 (`lem:SG`) and vertex-weight cancellation claim -/

/-- First Claim inside Lemma 4.4 (`cl:grapha_one`): if `Λ_∅(H) = 0`, there exists
`G ∈ ℤ-Sums(Eq(𝒮₁(H)))` such that `Λ_{x}(G + H) = 0` for every vertex `x ∈ D`. -/
theorem cl_graph_one [DecidableEq D] [Infinite D] (H : Hypergraph D 2 d)
    (h0 : H.subWeight ∅ = 0) :
    ∃ G : Hypergraph D 2 d,
      InZSums (eqClass (vertexSimpleFamily H)) G ∧
      ∀ x : D, (G + H).subWeight {x} = 0 := by
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset H.verts
  obtain ⟨α', hα'⟩ := Infinite.exists_notMem_finset (insert α H.verts)
  have hα'H : α' ∉ H.verts := fun h => hα' (Finset.mem_insert_of_mem h)
  have hαα' : α ≠ α' := fun h => hα' (h ▸ Finset.mem_insert_self α H.verts)
  let f : D → Hypergraph D 2 d := fun b => vertexSimpleGraph α α' b (H.subWeight {b})
  let G : Hypergraph D 2 d := (H.verts.toList.map f).sum
  have hGin : InZSums (eqClass (vertexSimpleFamily H)) G := by
    refine ⟨H.verts.toList.map (fun b => ((1 : ℤ), f b)), ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
      have hbV : b ∈ H.verts := Finset.mem_toList.mp hb
      have hdist : PairwiseDistinct3 α α' b :=
        ⟨hαα', fun h => hα (h ▸ hbV), fun h => hα'H (h ▸ hbV)⟩
      have hmemW : H.subWeight {b} ∈ vertexWeightGroup H :=
        mem_zSums_of_mem ⟨H, Set.mem_singleton H, {b}, Finset.singleton_subset_iff.mpr hbV,
          Finset.card_singleton b, rfl⟩
      exact subset_eqClass (vertexSimpleFamily H) ⟨α, α', b, H.subWeight {b}, hdist, hmemW, rfl⟩
    · simp only [G, List.map_map]
      have hfn : ((fun p : ℤ × Hypergraph D 2 d => p.1 • p.2) ∘ fun b => ((1 : ℤ), f b)) = f := by
        funext b; ext e i <;> simp
      rw [hfn]
  have hsum_subWeight : ∀ (l : List D) (x : D),
      (l.map f).sum.subWeight {x} = (l.map (fun b => (f b).subWeight {x})).sum := by
    intro l x
    induction l with
    | nil => simp [subWeight_zero]
    | cons a as ih => simp [subWeight_add, ih]
  refine ⟨G, hGin, fun x => ?_⟩
  rw [subWeight_add, hsum_subWeight]
  have hfin : (H.verts.toList.map (fun b => (f b).subWeight {x})).sum =
      ∑ b ∈ H.verts, (f b).subWeight {x} := by
    simp
  rw [hfin]
  have hf_val : ∀ b ∈ H.verts, (f b).subWeight {x} =
      (if x = α' then H.subWeight {b} else 0) + (if x = b then -H.subWeight {b} else 0) := by
    intro b hb
    have hdist : PairwiseDistinct3 α α' b :=
      ⟨hαα', fun h => hα (h ▸ hb), fun h => hα'H (h ▸ hb)⟩
    exact vertexSimpleGraph_subWeight_singleton hdist (H.subWeight {b}) x
  rw [Finset.sum_congr rfl hf_val, Finset.sum_add_distrib]
  by_cases hxH : x ∈ H.verts
  · have hxα' : x ≠ α' := fun h => hα'H (h ▸ hxH)
    simp only [hxα', ↓reduceIte, Finset.sum_const_zero, zero_add]
    have hite : ∑ b ∈ H.verts, (if x = b then -H.subWeight {b} else 0) = -H.subWeight {x} := by
      rw [Finset.sum_ite_eq H.verts x (fun b => -H.subWeight {b})]
      simp [hxH]
    rw [hite]; simp
  · have hsum2 : ∑ b ∈ H.verts, (if x = b then -H.subWeight {b} else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hxb : x ≠ b := fun h => hxH (h ▸ hb)
      simp [hxb]
    rw [hsum2, add_zero, subWeight_eq_zero_of_not_subset H (by simpa using hxH), add_zero]
    by_cases hxα' : x = α'
    · subst hxα'
      simp only [↓reduceIte]
      have h2 := sum_subWeight_singleton_eq_two_smul H
      rw [h0, zsmul_zero] at h2
      exact h2
    · simp [hxα']

theorem vertexWeightGroup_subset_edgeWeightGroup [DecidableEq D] (H : Hypergraph D 2 d) :
    vertexWeightGroup H ⊆ edgeWeightGroup H := by
  have hsub : levelWeights ({H} : Set (Hypergraph D 2 d)) 1 ⊆ edgeWeightGroup H := by
    rintro w ⟨G, hG, X, _, _, rfl⟩
    rw [Set.mem_singleton_iff] at hG
    rcases hG with rfl
    rw [subWeight_eq]
    refine sum_mem_zSums fun e he => ?_
    rcases Finset.mem_filter.mp he with ⟨hp, _⟩
    rcases Finset.mem_powersetCard.mp hp with ⟨heV, hec⟩
    rw [← subWeight_of_card_eq G hec]
    exact mem_zSums_of_mem ⟨G, Set.mem_singleton G, e, heV, hec, rfl⟩
  have := zSums_mono hsub
  rwa [edgeWeightGroup, zSums_zSums] at this

/-- **Lemma 4.4 (`lem:SG`)**: If a `2`-hypergraph `H` satisfies `Λ_∅(H) = 0`, then
`H ∈ ℤ-Sums(Eq(𝒮₁(H) ∪ 𝒮₂(H)))`. -/
theorem lem_SG [DecidableEq D] [Infinite D] (H : Hypergraph D 2 d)
    (h0 : H.subWeight ∅ = 0) :
    InZSums (eqClass (vertexSimpleFamily H ∪ edgeSimpleFamily H)) H := by
  let 𝒮 : Set (Hypergraph D 2 d) :=
    vertexSimpleFamily H ∪ edgeSimpleFamily H ∪
      {S | S.verts.card = 3 ∧ S.weight = 0}
  obtain ⟨u, v, w, z, h4⟩ : ∃ u v w z : D, PairwiseDistinct4 u v w z := by
    obtain ⟨u⟩ := Infinite.nonempty D
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({u} : Finset D)
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({u, v} : Finset D)
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({u, v, w} : Finset D)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hw hz
    exact ⟨u, v, w, z, ⟨Ne.symm hv, Ne.symm hw.1, Ne.symm hz.1, Ne.symm hw.2, Ne.symm hz.2.1,
      Ne.symm hz.2.2⟩⟩
  have h3 : PairwiseDistinct3 u v w := ⟨h4.1, h4.2.1, h4.2.2.2.1⟩
  have h0simple : ∀ S : Hypergraph D 2 d, S.verts.card = 3 → S.weight = 0 → IsSimple 0 0 S := by
    intro S hSc hSw
    refine ⟨Nat.zero_le 2, Fin.elim0, Fin.elim0, S.verts, ?_⟩
    refine ⟨fun i => i.elim0, fun i => i.elim0, by simp, by simp, by simp, by simp,
      by simp [hSc], ?_, ?_, ?_⟩
    · intro c; simp [subWeight_eq, hSw]
    · intro X _ _ _; simp [subWeight_eq, hSw]
    · intro X _ hlt; omega
  have hS0 : ∃ S₀ ∈ 𝒮, IsSimple 0 0 S₀ := by
    let S₀ : Hypergraph D 2 d :=
      { verts := {u, v, w}, weight := 0, weight_eq_zero := fun _ _ => rfl }
    have hcard : S₀.verts.card = 3 := by
      rcases h3 with ⟨huv, huw, hvw⟩
      simp [S₀, Finset.card_insert_of_notMem, huv, huw, hvw]
    exact ⟨S₀, Or.inr ⟨hcard, rfl⟩, h0simple S₀ hcard rfl⟩
  have hzero_list : ∀ {g : Fin d → ℤ}, g ∈ zSums ({0} : Set (Fin d → ℤ)) → g = 0 := by
    intro g hg
    rw [mem_zSums_iff_exists_list] at hg
    rcases hg with ⟨l, hl, rfl⟩
    induction l with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 : p.2 = 0 := hl p List.mem_cons_self
      rw [hp0, zsmul_zero, zero_add]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  have h𝒮H : IsSimpleFamilyFor 𝒮 {H} := by
    constructor
    · intro m hm g hg
      interval_cases m
      · have hlev0 : levelWeights 𝒮 0 ⊆ {0} := by
          rintro a ⟨S, hS, X, _, hXc, rfl⟩
          have hXe : X = ∅ := Finset.card_eq_zero.mp hXc
          subst hXe
          rcases hS with (hS1 | hS2) | ⟨_, hSw⟩
          · rcases hS1 with ⟨a', b', c', v', hdist, _, rfl⟩
            exact vertexSimpleGraph_subWeight_empty hdist v'
          · rcases hS2 with ⟨a', b', c', d', v', hdist, _, rfl⟩
            exact edgeSimpleGraph_subWeight_empty hdist v'
          · simp [subWeight_eq, hSw]
        have hg0 : g = 0 := hzero_list (zSums_mono hlev0 hg)
        subst hg0
        exact hS0
      · have hlev1 : levelWeights 𝒮 1 ⊆ vertexWeightGroup H := by
          rintro a ⟨S, hS, X, _, hXc, rfl⟩
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hXc
          rcases hS with (hS1 | hS2) | ⟨_, hSw⟩
          · rcases hS1 with ⟨a', b', c', v', hdist, hv'W, rfl⟩
            rw [vertexSimpleGraph_subWeight_singleton hdist v' x]
            split_ifs
            · exact add_mem_zSums hv'W (neg_mem_zSums hv'W)
            · rw [add_zero]; exact hv'W
            · rw [zero_add]; exact neg_mem_zSums hv'W
            · rw [add_zero]; exact zero_mem_zSums _
          · rcases hS2 with ⟨a', b', c', d', v', hdist, _, rfl⟩
            rw [edgeSimpleGraph_subWeight_singleton hdist v' x]
            exact zero_mem_zSums _
          · simp only [subWeight_eq, hSw, Pi.zero_apply, Finset.sum_const_zero]
            exact zero_mem_zSums _
        have hg1 : g ∈ vertexWeightGroup H := by
          have := zSums_mono hlev1 hg
          rwa [vertexWeightGroup, zSums_zSums] at this
        exact ⟨vertexSimpleGraph u v w g, Or.inl (Or.inl ⟨u, v, w, g, h3, hg1, rfl⟩),
          isSimple_vertexSimpleGraph h3 g⟩
      · have hlev2 : levelWeights 𝒮 2 ⊆ edgeWeightGroup H := by
          rintro a ⟨S, hS, X, _, hXc, rfl⟩
          rw [subWeight_of_card_eq S hXc]
          rcases hS with (hS1 | hS2) | ⟨_, hSw⟩
          · rcases hS1 with ⟨a', b', c', v', _, hv'W, rfl⟩
            have hv'E : v' ∈ edgeWeightGroup H := vertexWeightGroup_subset_edgeWeightGroup H hv'W
            simp only [vertexSimpleGraph, hXc, ↓reduceIte]
            split_ifs
            · exact sub_mem_zSums hv'E hv'E
            · rw [sub_zero]; exact hv'E
            · rw [zero_sub]; exact neg_mem_zSums hv'E
            · rw [sub_zero]; exact zero_mem_zSums _
          · rcases hS2 with ⟨a', b', c', d', v', _, hv'E, rfl⟩
            simp only [edgeSimpleGraph, hXc, ↓reduceIte]
            refine sub_mem_zSums (sub_mem_zSums (add_mem_zSums ?_ ?_) ?_) ?_ <;>
              (split_ifs; exact hv'E; exact zero_mem_zSums _)
          · simp only [hSw, Pi.zero_apply]; exact zero_mem_zSums _
        have hg2 : g ∈ edgeWeightGroup H := by
          have := zSums_mono hlev2 hg
          rwa [edgeWeightGroup, zSums_zSums] at this
        exact ⟨edgeSimpleGraph u v w z g, Or.inl (Or.inr ⟨u, v, w, z, g, h4, hg2, rfl⟩),
          isSimple_edgeSimpleGraph h4 g⟩
    · intro m hm g hg
      interval_cases m
      · have hlev0 : levelWeights ({H} : Set (Hypergraph D 2 d)) 0 ⊆ {0} := by
          rintro a ⟨G, hG, X, _, hXc, rfl⟩
          rw [Set.mem_singleton_iff] at hG; subst hG
          have hXe : X = ∅ := Finset.card_eq_zero.mp hXc
          subst hXe; exact h0
        have hg0 : g = 0 := hzero_list (zSums_mono hlev0 hg)
        subst hg0
        exact hS0
      · exact ⟨vertexSimpleGraph u v w g, Or.inl (Or.inl ⟨u, v, w, g, h3, hg, rfl⟩),
          isSimple_vertexSimpleGraph h3 g⟩
      · exact ⟨edgeSimpleGraph u v w z g, Or.inl (Or.inr ⟨u, v, w, z, g, h4, hg, rfl⟩),
          isSimple_edgeSimpleGraph h4 g⟩
  have hHin : InZSums (eqClass 𝒮) H := (th_expressibility_with_simple (by omega) h𝒮H).1
  refine lem_sumofupto (ℱ := 𝒮) ?_ hHin
  intro S hS
  rcases hS with hS12 | ⟨_, hSw⟩
  · exact mem_inZSums (subset_eqClass (vertexSimpleFamily H ∪ edgeSimpleFamily H) hS12)
  · exact inZSums_of_weight_eq (zero_inZSums _) hSw.symm

/-! ### Lemmas 4.5, 4.6, 4.7 and Theorem 3.4 specialized to graphs (`k = 2`) -/

private theorem edgeSimpleGraph_isEquivalent [DecidableEq D]
    {u v w z u' v' w' z' : D} (h1 : PairwiseDistinct4 u v w z)
    (h2 : PairwiseDistinct4 u' v' w' z') (a : Fin d → ℤ) :
    IsEquivalent (edgeSimpleGraph u v w z a) (edgeSimpleGraph u' v' w' z' a) := by
  have hbij : ∃ π : Equiv.Perm D, π u = u' ∧ π v = v' ∧ π w = w' ∧ π z = z' := by
    let S₁ : Finset D := {u, v, w, z}
    let S₂ : Finset D := {u', v', w', z'}
    let f : ↥S₁ ≃ ↥S₂ :=
      { toFun := fun ⟨x, _⟩ =>
          if x = u then ⟨u', by simp [S₂]⟩
          else if x = v then ⟨v', by simp [S₂]⟩
          else if x = w then ⟨w', by simp [S₂]⟩
          else ⟨z', by simp [S₂]⟩
        invFun := fun ⟨y, _⟩ =>
          if y = u' then ⟨u, by simp [S₁]⟩
          else if y = v' then ⟨v, by simp [S₁]⟩
          else if y = w' then ⟨w, by simp [S₁]⟩
          else ⟨z, by simp [S₁]⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases h1 with ⟨g1, g2, g3, g4, g5, g6⟩
          rcases h2 with ⟨k1, k2, k3, k4, k5, k6⟩
          simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · simp
          · simp [g1.symm, k1.symm]
          · simp [g2.symm, g4.symm, k2.symm, k4.symm]
          · simp [g3.symm, g5.symm, g6.symm, k3.symm, k5.symm, k6.symm]
        right_inv := fun ⟨y, hy⟩ => by
          rcases h1 with ⟨g1, g2, g3, g4, g5, g6⟩
          rcases h2 with ⟨k1, k2, k3, k4, k5, k6⟩
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · simp
          · simp [k1.symm, g1.symm]
          · simp [k2.symm, k4.symm, g2.symm, g4.symm]
          · simp [k3.symm, k5.symm, k6.symm, g3.symm, g5.symm, g6.symm] }
    obtain ⟨π, hπ⟩ := exists_perm_extending_finset_equiv f
    rcases h1 with ⟨g1, g2, g3, g4, g5, g6⟩
    refine ⟨π, ?_, ?_, ?_, ?_⟩
    · simpa [f] using hπ u (by simp [S₁])
    · simpa [f, g1.symm] using hπ v (by simp [S₁])
    · simpa [f, g2.symm, g4.symm] using hπ w (by simp [S₁])
    · simpa [f, g3.symm, g5.symm, g6.symm] using hπ z (by simp [S₁])
  obtain ⟨π, hπu, hπv, hπw, hπz⟩ := hbij
  rw [isEquivalent_iff_exists_perm]
  refine ⟨π, ?_⟩
  funext e
  change (edgeSimpleGraph u' v' w' z' a).weight (e.map π.toEmbedding) =
    (edgeSimpleGraph u v w z a).weight e
  have hmeq : ∀ x y : D, e.map π.toEmbedding = {π x, π y} ↔ e = {x, y} := by
    intro x y
    have h1' : ({x, y} : Finset D).map π.toEmbedding = {π x, π y} := by
      ext t; simp
    rw [← h1']
    exact ⟨fun h => Finset.map_injective _ h, fun h => by rw [h]⟩
  simp only [edgeSimpleGraph, Finset.card_map, ← hπu, ← hπv, ← hπw, ← hπz, hmeq]

private theorem vertexSimpleGraph_isEquivalent [DecidableEq D]
    {u v w u' v' w' : D} (h1 : PairwiseDistinct3 u v w)
    (h2 : PairwiseDistinct3 u' v' w') (a : Fin d → ℤ) :
    IsEquivalent (vertexSimpleGraph u v w a) (vertexSimpleGraph u' v' w' a) := by
  have hbij : ∃ π : Equiv.Perm D, π u = u' ∧ π v = v' ∧ π w = w' := by
    let S₁ : Finset D := {u, v, w}
    let S₂ : Finset D := {u', v', w'}
    let f : ↥S₁ ≃ ↥S₂ :=
      { toFun := fun ⟨x, _⟩ =>
          if x = u then ⟨u', by simp [S₂]⟩
          else if x = v then ⟨v', by simp [S₂]⟩
          else ⟨w', by simp [S₂]⟩
        invFun := fun ⟨y, _⟩ =>
          if y = u' then ⟨u, by simp [S₁]⟩
          else if y = v' then ⟨v, by simp [S₁]⟩
          else ⟨w, by simp [S₁]⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases h1 with ⟨g1, g2, g3⟩
          rcases h2 with ⟨k1, k2, k3⟩
          simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · simp
          · simp [g1.symm, k1.symm]
          · simp [g2.symm, g3.symm, k2.symm, k3.symm]
        right_inv := fun ⟨y, hy⟩ => by
          rcases h1 with ⟨g1, g2, g3⟩
          rcases h2 with ⟨k1, k2, k3⟩
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · simp
          · simp [k1.symm, g1.symm]
          · simp [k2.symm, k3.symm, g2.symm, g3.symm] }
    obtain ⟨π, hπ⟩ := exists_perm_extending_finset_equiv f
    rcases h1 with ⟨g1, g2, g3⟩
    refine ⟨π, ?_, ?_, ?_⟩
    · simpa [f] using hπ u (by simp [S₁])
    · simpa [f, g1.symm] using hπ v (by simp [S₁])
    · simpa [f, g2.symm, g3.symm] using hπ w (by simp [S₁])
  obtain ⟨π, hπu, hπv, hπw⟩ := hbij
  rw [isEquivalent_iff_exists_perm]
  refine ⟨π, ?_⟩
  funext e
  change (vertexSimpleGraph u' v' w' a).weight (e.map π.toEmbedding) =
    (vertexSimpleGraph u v w a).weight e
  have hmeq : ∀ x y : D, e.map π.toEmbedding = {π x, π y} ↔ e = {x, y} := by
    intro x y
    have h1' : ({x, y} : Finset D).map π.toEmbedding = {π x, π y} := by
      ext t; simp
    rw [← h1']
    exact ⟨fun h => Finset.map_injective _ h, fun h => by rw [h]⟩
  simp only [vertexSimpleGraph, Finset.card_map, ← hπu, ← hπv, ← hπw, hmeq]

/-- **Lemma 4.5 (`lem:exists_edge`)**: If `e = {u, v}` is an edge of a `2`-hypergraph `G` with
`G.weight {u, v} = a`, then for any four pairwise distinct vertices `u', v', w', z'`,
`edgeSimpleGraph u' v' w' z' a ∈ ℤ-Sums(Eq({G}))`. -/
theorem lem_exists_edge [DecidableEq D] [Infinite D] (G : Hypergraph D 2 d)
    {u v : D} (huv : u ≠ v) (hu : u ∈ G.verts) (hv : v ∈ G.verts)
    {u' v' w' z' : D} (h4 : PairwiseDistinct4 u' v' w' z') :
    InZSums (eqClass {G}) (edgeSimpleGraph u' v' w' z' (G.weight {u, v})) := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset G.verts
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert w G.verts)
  have hzG : z ∉ G.verts := fun h => hz (Finset.mem_insert_of_mem h)
  have hwz : w ≠ z := fun h => hz (h ▸ Finset.mem_insert_self w G.verts)
  have huw : u ≠ w := fun h => hw (h ▸ hu)
  have huz : u ≠ z := fun h => hzG (h ▸ hu)
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  have hvz : v ≠ z := fun h => hzG (h ▸ hv)
  let σ₁ : Equiv.Perm D := Equiv.swap u w
  let σ₂ : Equiv.Perm D := Equiv.swap v z
  let G₁ : Hypergraph D 2 d := G.permAct σ₁
  let G₂ : Hypergraph D 2 d := G.permAct σ₂
  let G₁₂ : Hypergraph D 2 d := G₁.permAct σ₂
  let K : Hypergraph D 2 d := G - G₁ - G₂ + G₁₂
  have hKin : InZSums (eqClass {G}) K := by
    have hG : InZSums (eqClass {G}) G := mem_inZSums (subset_eqClass {G} (Set.mem_singleton G))
    have hG₁ : InZSums (eqClass {G}) G₁ :=
      mem_inZSums ⟨G, Set.mem_singleton G, isEquivalent_permAct σ₁ G⟩
    have hG₂ : InZSums (eqClass {G}) G₂ :=
      mem_inZSums ⟨G, Set.mem_singleton G, isEquivalent_permAct σ₂ G⟩
    have hG₁₂ : InZSums (eqClass {G}) G₁₂ :=
      mem_inZSums ⟨G, Set.mem_singleton G,
        isEquivalent_trans (isEquivalent_permAct σ₂ G₁) (isEquivalent_permAct σ₁ G)⟩
    exact add_inZSums (sub_inZSums (sub_inZSums hG hG₁) hG₂) hG₁₂
  have hKeq : K.weight = (edgeSimpleGraph u z v w (G.weight {u, v})).weight := by
    funext e
    by_cases hc : e.card = 2
    · have hG1w : G₁.weight e = G.weight (e.map σ₁.toEmbedding) := rfl
      have hG2w : G₂.weight e = G.weight (e.map σ₂.toEmbedding) := rfl
      have hG12w : G₁₂.weight e = G.weight ((e.map σ₂.toEmbedding).map σ₁.toEmbedding) := rfl
      have hKw : K.weight e = G.weight e - G₁.weight e - G₂.weight e + G₁₂.weight e := by
        simp [K]
      have hmap_fix : ∀ (a b : D) (s : Finset D), a ∉ s → b ∉ s →
          s.map (Equiv.swap a b).toEmbedding = s := by
        intro a b s ha hb
        ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hya : y ≠ a := fun h => ha (by rwa [← h])
          have hyb : y ≠ b := fun h => hb (by rwa [← h])
          rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
        · intro hx
          have hxa : x ≠ a := fun h => ha (by rwa [← h])
          have hxb : x ≠ b := fun h => hb (by rwa [← h])
          exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
      by_cases huw_e : u ∉ e ∧ w ∉ e
      · have h1 : e.map σ₁.toEmbedding = e := hmap_fix u w e huw_e.1 huw_e.2
        have huw_e2 : u ∉ e.map σ₂.toEmbedding ∧ w ∉ e.map σ₂.toEmbedding := by
          constructor
          · intro hmem
            rcases Finset.mem_map.mp hmem with ⟨y, hy, hyEq⟩
            have hyEq' : σ₂ y = σ₂ u := by
              simpa [σ₂, Equiv.swap_apply_of_ne_of_ne huv huz] using hyEq
            exact huw_e.1 (σ₂.injective hyEq' ▸ hy)
          · intro hmem
            rcases Finset.mem_map.mp hmem with ⟨y, hy, hyEq⟩
            have hyEq' : σ₂ y = σ₂ w := by
              simpa [σ₂, Equiv.swap_apply_of_ne_of_ne hvw.symm hwz] using hyEq
            exact huw_e.2 (σ₂.injective hyEq' ▸ hy)
        have h2 : (e.map σ₂.toEmbedding).map σ₁.toEmbedding = e.map σ₂.toEmbedding :=
          hmap_fix u w _ huw_e2.1 huw_e2.2
        rw [hKw, hG1w, hG2w, hG12w, h1, h2]
        have hne1 : e ≠ {u, v} := fun h => huw_e.1 (h ▸ by simp)
        have hne2 : e ≠ {z, w} := fun h => huw_e.2 (h ▸ by simp)
        have hne3 : e ≠ {u, z} := fun h => huw_e.1 (h ▸ by simp)
        have hne4 : e ≠ {v, w} := fun h => huw_e.2 (h ▸ by simp)
        simp [edgeSimpleGraph, hc, hne1, hne2, hne3, hne4]
      · by_cases hvz_e : v ∉ e ∧ z ∉ e
        · have h1 : e.map σ₂.toEmbedding = e := hmap_fix v z e hvz_e.1 hvz_e.2
          rw [hKw, hG1w, hG2w, hG12w, h1]
          have hne1 : e ≠ {u, v} := fun h => hvz_e.1 (h ▸ by simp)
          have hne2 : e ≠ {z, w} := fun h => hvz_e.2 (h ▸ by simp)
          have hne3 : e ≠ {u, z} := fun h => hvz_e.2 (h ▸ by simp)
          have hne4 : e ≠ {v, w} := fun h => hvz_e.1 (h ▸ by simp)
          simp [edgeSimpleGraph, hc, hne1, hne2, hne3, hne4]
        · push Not at huw_e hvz_e
          have hcase : e = {u, v} ∨ e = {z, w} ∨ e = {u, z} ∨ e = {v, w} := by
            obtain ⟨x, hx⟩ : ∃ x ∈ e, x = u ∨ x = w := by
              by_cases hu' : u ∈ e
              · exact ⟨u, hu', Or.inl rfl⟩
              · exact ⟨w, huw_e hu', Or.inr rfl⟩
            obtain ⟨y, hy⟩ : ∃ y ∈ e, y = v ∨ y = z := by
              by_cases hv' : v ∈ e
              · exact ⟨v, hv', Or.inl rfl⟩
              · exact ⟨z, hvz_e hv', Or.inr rfl⟩
            have hxy : x ≠ y := by
              rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
              · exact huv
              · exact huz
              · exact hvw.symm
              · exact hwz
            have heq : e = {x, y} := by
              symm
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact hx.1
                · exact hy.1
              · rw [hc, Finset.card_pair hxy]
            rw [heq]
            rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (by rw [Finset.pair_comm])))
            · exact Or.inr (Or.inl (by rw [Finset.pair_comm]))
          have h4' : PairwiseDistinct4 u z v w := ⟨huz, huv, huw, hvz.symm, hwz.symm, hvw⟩
          have hew := edgeSimpleGraph_weight_eq h4' (G.weight {u, v})
          have hGzero : ∀ s : Finset D, (w ∈ s ∨ z ∈ s) → G.weight s = 0 := by
            intro s hs
            apply G.weight_eq_zero_of_not_subset
            intro hsub
            rcases hs with hw' | hz'
            · exact hw (hsub hw')
            · exact hzG (hsub hz')
          rcases hcase with rfl | rfl | rfl | rfl
          · rw [hew.1, hKw, hG1w, hG2w, hG12w]
            have hm1 : ({u, v} : Finset D).map σ₁.toEmbedding = {w, v} := by
              ext x; simp [σ₁, Equiv.swap_apply_of_ne_of_ne huv.symm hvw]
            have hm2 : ({u, v} : Finset D).map σ₂.toEmbedding = {u, z} := by
              ext x; simp [σ₂, Equiv.swap_apply_of_ne_of_ne huv huz]
            have hm12 : (({u, v} : Finset D).map σ₂.toEmbedding).map σ₁.toEmbedding = {w, z} := by
              rw [hm2]; ext x; simp [σ₁, Equiv.swap_apply_of_ne_of_ne huz.symm hwz.symm]
            rw [hm12, hm1, hm2, hGzero {w, v} (Or.inl (by simp)),
              hGzero {u, z} (Or.inr (by simp)), hGzero {w, z} (Or.inl (by simp))]
            simp
          · rw [hew.2.1, hKw, hG1w, hG2w, hG12w]
            have hm1 : ({z, w} : Finset D).map σ₁.toEmbedding = {z, u} := by
              ext x; simp [σ₁, Equiv.swap_apply_of_ne_of_ne huz.symm hwz.symm]
            have hm2 : ({z, w} : Finset D).map σ₂.toEmbedding = {v, w} := by
              ext x; simp [σ₂, Equiv.swap_apply_of_ne_of_ne hvw.symm hwz]
            have hm12 : (({z, w} : Finset D).map σ₂.toEmbedding).map σ₁.toEmbedding = {u, v} := by
              rw [hm2]; ext x
              simp [σ₁, Equiv.swap_apply_of_ne_of_ne huv.symm hvw]; tauto
            rw [hm12, hm1, hm2, hGzero {z, w} (Or.inl (by simp)),
              hGzero {z, u} (Or.inr (by simp)), hGzero {v, w} (Or.inl (by simp))]
            simp
          · rw [hew.2.2.1, hKw, hG1w, hG2w, hG12w]
            have hm1 : ({u, z} : Finset D).map σ₁.toEmbedding = {w, z} := by
              ext x; simp [σ₁, Equiv.swap_apply_of_ne_of_ne huz.symm hwz.symm]
            have hm2 : ({u, z} : Finset D).map σ₂.toEmbedding = {u, v} := by
              ext x; simp [σ₂, Equiv.swap_apply_of_ne_of_ne huv huz]
            have hm12 : (({u, z} : Finset D).map σ₂.toEmbedding).map σ₁.toEmbedding = {w, v} := by
              rw [hm2]; ext x; simp [σ₁, Equiv.swap_apply_of_ne_of_ne huv.symm hvw]
            rw [hm12, hm1, hm2, hGzero {u, z} (Or.inr (by simp)),
              hGzero {w, z} (Or.inl (by simp)), hGzero {w, v} (Or.inl (by simp))]
            simp
          · rw [hew.2.2.2, hKw, hG1w, hG2w, hG12w]
            have hm1 : ({v, w} : Finset D).map σ₁.toEmbedding = {u, v} := by
              ext x; simp [σ₁, Equiv.swap_apply_of_ne_of_ne huv.symm hvw]; tauto
            have hm2 : ({v, w} : Finset D).map σ₂.toEmbedding = {z, w} := by
              ext x; simp [σ₂, Equiv.swap_apply_of_ne_of_ne hvw.symm hwz]
            have hm12 : (({v, w} : Finset D).map σ₂.toEmbedding).map σ₁.toEmbedding = {z, u} := by
              rw [hm2]; ext x; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
                Equiv.toEmbedding_apply, σ₁]
              constructor
              · rintro ⟨y, hy | hy, rfl⟩
                · rw [hy]; left; exact Equiv.swap_apply_of_ne_of_ne huz.symm hwz.symm
                · rw [hy]; right; exact Equiv.swap_apply_right u w
              · rintro (hx | hx)
                · rw [hx]; exact ⟨z, Or.inl rfl, Equiv.swap_apply_of_ne_of_ne huz.symm hwz.symm⟩
                · rw [hx]; exact ⟨w, Or.inr rfl, Equiv.swap_apply_right u w⟩
            rw [hm12, hm1, hm2, hGzero {v, w} (Or.inl (by simp)),
              hGzero {z, w} (Or.inl (by simp)), hGzero {z, u} (Or.inr (by simp))]
            simp
    · rw [K.weight_eq_zero_of_card_ne hc,
        (edgeSimpleGraph u z v w (G.weight {u, v})).weight_eq_zero_of_card_ne hc]
  have hE1in : InZSums (eqClass {G}) (edgeSimpleGraph u z v w (G.weight {u, v})) :=
    inZSums_of_weight_eq hKin hKeq
  have h4a : PairwiseDistinct4 u z v w := ⟨huz, huv, huw, hvz.symm, hwz.symm, hvw⟩
  have heq_perm : IsEquivalent (edgeSimpleGraph u' v' w' z' (G.weight {u, v}))
      (edgeSimpleGraph u z v w (G.weight {u, v})) :=
    edgeSimpleGraph_isEquivalent h4 h4a (G.weight {u, v})
  have hmem : edgeSimpleGraph u' v' w' z' (G.weight {u, v}) ∈
      eqClass ({edgeSimpleGraph u z v w (G.weight {u, v})} : Set (Hypergraph D 2 d)) :=
    ⟨edgeSimpleGraph u z v w (G.weight {u, v}), Set.mem_singleton _, heq_perm⟩
  exact lem_sumofupto (ℱ := {edgeSimpleGraph u z v w (G.weight {u, v})})
    (fun _ h => by rw [Set.mem_singleton_iff] at h; subst h; exact hE1in)
    (mem_inZSums hmem)

/-- **Lemma 4.6 (`lem:exists_vertex`)**: If `u ∈ V(G)` is a vertex of a `2`-hypergraph `G` with
`Λ_{u}(G) = a`, then for any three pairwise distinct vertices `u', v', w'`,
`vertexSimpleGraph u' v' w' a ∈ ℤ-Sums(Eq({G}))`. -/
theorem lem_exists_vertex [DecidableEq D] [Infinite D] (G : Hypergraph D 2 d)
    {u : D} (hu : u ∈ G.verts) {u' v' w' : D} (h3 : PairwiseDistinct3 u' v' w') :
    InZSums (eqClass {G}) (vertexSimpleGraph u' v' w' (G.subWeight {u})) := by
  by_cases hemp : (G.verts.erase u) = ∅
  · have h0 : G.subWeight {u} = 0 := by
      rw [subWeight_eq]
      refine Finset.sum_eq_zero fun e he => ?_
      rcases Finset.mem_filter.mp he with ⟨hp, hu_e⟩
      rcases Finset.mem_powersetCard.mp hp with ⟨heV, hec⟩
      have hu_in : u ∈ e := Finset.singleton_subset_iff.mp hu_e
      have h1 : (e.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu_in, hec]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hxe : x ∈ e.erase u := hx ▸ Finset.mem_singleton_self x
      have hxV : x ∈ G.verts.erase u :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe).1, heV (Finset.mem_erase.mp hxe).2⟩
      rw [hemp] at hxV; exact absurd hxV (Finset.notMem_empty _)
    rw [h0]
    refine inZSums_of_weight_eq (zero_inZSums _) ?_
    funext e; simp [vertexSimpleGraph]
  · obtain ⟨w, hw_er⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hwG : w ∈ G.verts := (Finset.mem_erase.mp hw_er).2
    have hwu : w ≠ u := (Finset.mem_erase.mp hw_er).1
    obtain ⟨v, hvG⟩ := Infinite.exists_notMem_finset G.verts
    have hvu : v ≠ u := fun h => hvG (h ▸ hu)
    have hvw : v ≠ w := fun h => hvG (h ▸ hwG)
    let σ : Equiv.Perm D := Equiv.swap u v
    let G' : Hypergraph D 2 d := G.permAct σ
    let C : Finset D := (G.verts.erase u).erase w
    let E : D → Hypergraph D 2 d := fun c => edgeSimpleGraph u c w v (G.weight {u, c})
    let K : Hypergraph D 2 d := (G - G') + (C.toList.map E).sum
    have hKin : InZSums (eqClass {G}) K := by
      have hG : InZSums (eqClass {G}) G := mem_inZSums (subset_eqClass {G} (Set.mem_singleton G))
      have hG' : InZSums (eqClass {G}) G' :=
        mem_inZSums ⟨G, Set.mem_singleton G, isEquivalent_permAct σ G⟩
      have hEsum : ∀ l : List D, (∀ c ∈ l, c ∈ C) → InZSums (eqClass {G}) (l.map E).sum := by
        intro l hl
        induction l with
        | nil => exact zero_inZSums _
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hcC : c ∈ C := hl c List.mem_cons_self
          have hcw : c ≠ w := (Finset.mem_erase.mp hcC).1
          have hc_er : c ∈ G.verts.erase u := (Finset.mem_erase.mp hcC).2
          have hcu : c ≠ u := (Finset.mem_erase.mp hc_er).1
          have hcG : c ∈ G.verts := (Finset.mem_erase.mp hc_er).2
          have hcv : c ≠ v := fun h => hvG (h ▸ hcG)
          have h4c : PairwiseDistinct4 u c w v := ⟨hcu.symm, hwu.symm, hvu.symm, hcw, hcv, hvw.symm⟩
          exact add_inZSums (lem_exists_edge G hcu.symm hu hcG h4c)
            (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      exact add_inZSums (sub_inZSums hG hG') (hEsum C.toList (fun _ hx => Finset.mem_toList.mp hx))
    have hKeq : K.weight = (vertexSimpleGraph w u v (G.subWeight {u})).weight := by
      have hsum_w : ∀ (l : List D) (e : Finset D),
          (l.map E).sum.weight e = (l.map (fun c => (E c).weight e)).sum := by
        intro l e
        induction l with
        | nil => simp
        | cons a as ih => simp [ih]
      have hsub_u : G.subWeight {u} = ∑ c ∈ G.verts.erase u, G.weight {u, c} := by
        rw [subWeight_eq]
        symm
        refine Finset.sum_bij (fun c _ => ({u, c} : Finset D)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro c hc
          have hcu : c ≠ u := (Finset.mem_erase.mp hc).1
          have hcV : c ∈ G.verts := (Finset.mem_erase.mp hc).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,
            Finset.card_pair hcu.symm⟩, by simp⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hu
          · exact hcV
        · intro c₁ hc₁ c₂ _ heq
          have hc1u : c₁ ≠ u := (Finset.mem_erase.mp hc₁).1
          have : c₁ ∈ ({u, c₂} : Finset D) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_left hc1u
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨hp, hu_e⟩
          rcases Finset.mem_powersetCard.mp hp with ⟨heV, hec⟩
          have hu_in : u ∈ e := Finset.singleton_subset_iff.mp hu_e
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_in, hec])
          have hc_mem : c ∈ e.erase u := hc ▸ Finset.mem_singleton_self c
          refine ⟨c, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc_mem).1,
            heV (Finset.mem_erase.mp hc_mem).2⟩, ?_⟩
          rw [← Finset.insert_erase hu_in, hc]
      funext e
      by_cases hc : e.card = 2
      · have hKw : K.weight e =
            G.weight e - G.weight (e.map σ.toEmbedding) + ∑ c ∈ C, (E c).weight e := by
          change (G - G').weight e + (C.toList.map E).sum.weight e = _
          rw [sub_weight, hsum_w]
          have hfin : (C.toList.map (fun c => (E c).weight e)).sum =
              ∑ c ∈ C, (E c).weight e := by
            simp
          rw [hfin]; rfl
        rw [hKw]
        have hEw : ∀ c ∈ C, (E c).weight e =
            (if e = {u, w} then G.weight {u, c} else 0) +
            (if e = {c, v} then G.weight {u, c} else 0) -
            (if e = {u, c} then G.weight {u, c} else 0) -
            (if e = {w, v} then G.weight {u, c} else 0) := by
          intro c _
          simp [E, edgeSimpleGraph, hc]
        rw [Finset.sum_congr rfl hEw]
        have h3w : PairwiseDistinct3 w u v := ⟨hwu, hvw.symm, hvu.symm⟩
        have hvw_eq := vertexSimpleGraph_weight_eq h3w (G.subWeight {u})
        by_cases he_uw : e = {u, w}
        · subst he_uw
          have hm : ({u, w} : Finset D).map σ.toEmbedding = {v, w} := by
            ext x; simp [σ, Equiv.swap_apply_of_ne_of_ne hwu hvw.symm]
          have hGvw : G.weight {v, w} = 0 :=
            G.weight_eq_zero_of_not_subset (fun h => hvG (h (by simp)))
          rw [hm, hGvw, sub_zero, hvw_eq.1]
          have hterm : ∀ c ∈ C,
              ((if ({u, w} : Finset D) = {u, w} then G.weight {u, c} else 0) +
               (if ({u, w} : Finset D) = {c, v} then G.weight {u, c} else 0) -
               (if ({u, w} : Finset D) = {u, c} then G.weight {u, c} else 0) -
               (if ({u, w} : Finset D) = {w, v} then G.weight {u, c} else 0)) =
                G.weight {u, c} := by
            intro c hcC
            have hcw : c ≠ w := (Finset.mem_erase.mp hcC).1
            have h1 : ({u, w} : Finset D) ≠ {c, v} :=
              (by rw [Finset.pair_comm c v]; exact (pair_ne_of_notMem hvu hvw).symm)
            have h2 : ({u, w} : Finset D) ≠ {u, c} := by
              rw [Finset.pair_comm u w]; exact pair_ne_of_notMem hwu hcw.symm
            have h3' : ({u, w} : Finset D) ≠ {w, v} := by
              rw [Finset.pair_comm w v]; exact (pair_ne_of_notMem hvu hvw).symm
            simp [h1, h2, h3']
          rw [Finset.sum_congr rfl hterm, hsub_u, ← Finset.add_sum_erase _ _ hw_er]
        · by_cases he_wv : e = {w, v}
          · subst he_wv
            have hm : ({w, v} : Finset D).map σ.toEmbedding = {u, w} := by
              ext x; simp [σ, Equiv.swap_apply_of_ne_of_ne hwu hvw.symm]; tauto
            have hGwv : G.weight {w, v} = 0 :=
              G.weight_eq_zero_of_not_subset (fun h => hvG (h (by simp)))
            rw [hm, hGwv, zero_sub, hvw_eq.2]
            have hterm : ∀ c ∈ C,
                ((if ({w, v} : Finset D) = {u, w} then G.weight {u, c} else 0) +
                 (if ({w, v} : Finset D) = {c, v} then G.weight {u, c} else 0) -
                 (if ({w, v} : Finset D) = {u, c} then G.weight {u, c} else 0) -
                 (if ({w, v} : Finset D) = {w, v} then G.weight {u, c} else 0)) =
                  -G.weight {u, c} := by
              intro c hcC
              have hcw : c ≠ w := (Finset.mem_erase.mp hcC).1
              have hcG := (Finset.mem_erase.mp (Finset.mem_erase.mp hcC).2).2
              have hvc : v ≠ c := fun h => hvG (h ▸ hcG)
              have h1 : ({w, v} : Finset D) ≠ {u, w} := by
                rw [Finset.pair_comm w v]; exact pair_ne_of_notMem hvu hvw
              have h2 : ({w, v} : Finset D) ≠ {c, v} := pair_ne_of_notMem hcw.symm hvw.symm
              have h3' : ({w, v} : Finset D) ≠ {u, c} := by
                rw [Finset.pair_comm w v]; exact pair_ne_of_notMem hvu hvc
              simp [h1, h2, h3']
            rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hsub_u,
              ← Finset.add_sum_erase _ _ hw_er]
            abel
          · have hvs0 : (vertexSimpleGraph w u v (G.subWeight {u})).weight e = 0 := by
              simp [vertexSimpleGraph, hc, he_uw, he_wv]
            rw [hvs0]
            by_cases hu_e : u ∈ e
            · obtain ⟨c, hc_er⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_e, hc])
              have heq : e = {u, c} := by rw [← Finset.insert_erase hu_e, hc_er]
              have hcu : c ≠ u :=
                (Finset.mem_erase.mp (hc_er ▸ Finset.mem_singleton_self c)).1
              have hcw : c ≠ w := fun h => he_uw (by rw [heq, h])
              subst heq
              by_cases hcv : c = v
              · rcases hcv with rfl
                have hGuc : G.weight {u, c} = 0 :=
                  G.weight_eq_zero_of_not_subset (fun h => hvG (h (by simp)))
                have hm : ({u, c} : Finset D).map σ.toEmbedding = {u, c} := by
                  ext x; simp [σ]; tauto
                rw [hm, hGuc, sub_self, zero_add]
                refine Finset.sum_eq_zero fun y hyC => ?_
                have hyG := (Finset.mem_erase.mp (Finset.mem_erase.mp hyC).2).2
                have hyu := (Finset.mem_erase.mp (Finset.mem_erase.mp hyC).2).1
                have hyc : y ≠ c := fun h => hvG (h ▸ hyG)
                have hne1 : ({u, c} : Finset D) ≠ {y, c} := (pair_ne_of_notMem hyu hyc).symm
                have hne2 : ({u, c} : Finset D) ≠ {u, y} := by
                  rw [Finset.pair_comm u c]; exact pair_ne_of_notMem hvu hyc.symm
                simp [he_uw, he_wv, hne1, hne2]
              · have hm : ({u, c} : Finset D).map σ.toEmbedding = {v, c} := by
                  ext x; simp [σ, Equiv.swap_apply_of_ne_of_ne hcu hcv]
                have hGvc : G.weight {v, c} = 0 :=
                  G.weight_eq_zero_of_not_subset (fun h => hvG (h (by simp)))
                rw [hm, hGvc, sub_zero]
                have hterm : ∀ y ∈ C,
                    ((if ({u, c} : Finset D) = {u, w} then G.weight {u, y} else 0) +
                     (if ({u, c} : Finset D) = {y, v} then G.weight {u, y} else 0) -
                     (if ({u, c} : Finset D) = {u, y} then G.weight {u, y} else 0) -
                     (if ({u, c} : Finset D) = {w, v} then G.weight {u, y} else 0)) =
                      if y = c then -G.weight {u, c} else 0 := by
                  intro y _
                  have hne_yv : ({u, c} : Finset D) ≠ {y, v} := by
                    rw [Finset.pair_comm y v]; exact (pair_ne_of_notMem hvu (Ne.symm hcv)).symm
                  have hiff : ({u, c} : Finset D) = {u, y} ↔ y = c := by
                    constructor
                    · intro h
                      have : y ∈ ({u, c} : Finset D) := h ▸ by simp
                      simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with hyu | hyc
                      · exfalso
                        have hmem : c ∈ ({u, y} : Finset D) := h ▸ by simp
                        rw [hyu] at hmem
                        simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem
                        exact hcu hmem
                      · exact hyc
                    · rintro rfl; rfl
                  simp only [he_uw, he_wv, hne_yv, hiff, ↓reduceIte, add_zero, sub_zero, zero_sub]
                  split_ifs with hyc
                  · rw [hyc]
                  · simp
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
                by_cases hcC : c ∈ C
                · simp [hcC]
                · have hcG : c ∉ G.verts := fun h =>
                    hcC (Finset.mem_erase.mpr ⟨hcw, Finset.mem_erase.mpr ⟨hcu, h⟩⟩)
                  have hGuc : G.weight {u, c} = 0 :=
                    G.weight_eq_zero_of_not_subset (fun h => hcG (h (by simp)))
                  simp [hcC, hGuc]
            · by_cases hv_e : v ∈ e
              · obtain ⟨c, hc_er⟩ :=
                  Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv_e, hc])
                have heq : e = {c, v} := by
                  rw [← Finset.insert_erase hv_e, hc_er, Finset.pair_comm]
                have hcv : c ≠ v :=
                  (Finset.mem_erase.mp (hc_er ▸ Finset.mem_singleton_self c)).1
                have hcu : c ≠ u := fun h => hu_e (by rw [heq, h]; simp)
                have hcw : c ≠ w := fun h => he_wv (by rw [heq, h])
                subst heq
                have hm : ({c, v} : Finset D).map σ.toEmbedding = {u, c} := by
                  ext x; simp [σ, Equiv.swap_apply_of_ne_of_ne hcu hcv]; tauto
                have hGcv : G.weight {c, v} = 0 :=
                  G.weight_eq_zero_of_not_subset (fun h => hvG (h (by simp)))
                rw [hm, hGcv, zero_sub]
                have hterm : ∀ y ∈ C,
                    ((if ({c, v} : Finset D) = {u, w} then G.weight {u, y} else 0) +
                     (if ({c, v} : Finset D) = {y, v} then G.weight {u, y} else 0) -
                     (if ({c, v} : Finset D) = {u, y} then G.weight {u, y} else 0) -
                     (if ({c, v} : Finset D) = {w, v} then G.weight {u, y} else 0)) =
                      if y = c then G.weight {u, c} else 0 := by
                  intro y _
                  have hne_uy : ({c, v} : Finset D) ≠ {u, y} :=
                    (pair_ne_of_notMem hcu.symm hvu.symm).symm
                  have hiff : ({c, v} : Finset D) = {y, v} ↔ y = c := by
                    constructor
                    · intro h
                      have : y ∈ ({c, v} : Finset D) := h ▸ by simp
                      simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with hyc | hyv
                      · exact hyc
                      · exfalso
                        have hmem : c ∈ ({y, v} : Finset D) := h ▸ by simp
                        rw [hyv] at hmem
                        simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem
                        exact hcv hmem
                    · rintro rfl; rfl
                  simp only [he_uw, he_wv, hne_uy, hiff, ↓reduceIte, zero_add, sub_zero]
                  split_ifs with hyc
                  · rw [hyc]
                  · rfl
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
                by_cases hcC : c ∈ C
                · simp [hcC]
                · have hcG : c ∉ G.verts := fun h =>
                    hcC (Finset.mem_erase.mpr ⟨hcw, Finset.mem_erase.mpr ⟨hcu, h⟩⟩)
                  have hGuc : G.weight {u, c} = 0 :=
                    G.weight_eq_zero_of_not_subset (fun h => hcG (h (by simp)))
                  simp [hcC, hGuc]
              · have hm : e.map σ.toEmbedding = e := by
                  ext x
                  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
                  constructor
                  · rintro ⟨y, hy, rfl⟩
                    have hyu : y ≠ u := fun h => hu_e (by rwa [← h])
                    have hyv : y ≠ v := fun h => hv_e (by rwa [← h])
                    rwa [Equiv.swap_apply_of_ne_of_ne hyu hyv]
                  · intro hx
                    have hxu : x ≠ u := fun h => hu_e (by rwa [← h])
                    have hxv : x ≠ v := fun h => hv_e (by rwa [← h])
                    exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
                rw [hm, sub_self, zero_add]
                refine Finset.sum_eq_zero fun y _ => ?_
                have hne1 : e ≠ {y, v} := fun h => hv_e (h ▸ by simp)
                have hne2 : e ≠ {u, y} := fun h => hu_e (h ▸ by simp)
                simp [he_uw, he_wv, hne1, hne2]
      · rw [K.weight_eq_zero_of_card_ne hc,
          (vertexSimpleGraph w u v (G.subWeight {u})).weight_eq_zero_of_card_ne hc]
    have hV1in : InZSums (eqClass {G}) (vertexSimpleGraph w u v (G.subWeight {u})) :=
      inZSums_of_weight_eq hKin hKeq
    have h3a : PairwiseDistinct3 w u v := ⟨hwu, hvw.symm, hvu.symm⟩
    have heq_perm : IsEquivalent (vertexSimpleGraph u' v' w' (G.subWeight {u}))
        (vertexSimpleGraph w u v (G.subWeight {u})) :=
      vertexSimpleGraph_isEquivalent h3 h3a (G.subWeight {u})
    have hmem : vertexSimpleGraph u' v' w' (G.subWeight {u}) ∈
        eqClass ({vertexSimpleGraph w u v (G.subWeight {u})} : Set (Hypergraph D 2 d)) :=
      ⟨vertexSimpleGraph w u v (G.subWeight {u}), Set.mem_singleton _, heq_perm⟩
    exact lem_sumofupto (ℱ := {vertexSimpleGraph w u v (G.subWeight {u})})
      (fun _ h => by rw [Set.mem_singleton_iff] at h; subst h; exact hV1in)
      (mem_inZSums hmem)

/-- **Lemma 4.7 (`lem:SGH`)**: If `H` is locally a `ℤ`-sum of `ℋ`, then every `H`-vertex-simple
and `H`-edge-simple graph lies in `ℤ-Sums(Eq(ℋ))`. -/
theorem lem_SGH [DecidableEq D] [Infinite D] (ℋ : Set (Hypergraph D 2 d))
    (H : Hypergraph D 2 d) (hloc : LocallyZSum ℋ H) :
    (∀ S ∈ vertexSimpleFamily H, InZSums (eqClass ℋ) S) ∧
    (∀ S ∈ edgeSimpleFamily H, InZSums (eqClass ℋ) S) := by
  constructor
  · rintro S ⟨u, v, w, a, h3, haW, rfl⟩
    have hsub : levelWeights ({H} : Set (Hypergraph D 2 d)) 1 ⊆
        zSums (levelWeights ℋ 1) := by
      rintro b ⟨G, hG, X, hXG, hXc, rfl⟩
      rw [Set.mem_singleton_iff] at hG; subst hG
      have := hloc X hXG (by omega)
      simpa [levelWeights_eq, hXc] using this
    have haℋ : a ∈ zSums (levelWeights ℋ 1) := by
      have := zSums_mono hsub haW
      rwa [zSums_zSums] at this
    rw [mem_zSums_iff_exists_list] at haℋ
    rcases haℋ with ⟨l, hl, rfl⟩
    have hlin : ∀ m : List (ℤ × (Fin d → ℤ)),
        (∀ p ∈ m, p.2 ∈ levelWeights ℋ 1) →
        InZSums (eqClass ℋ) (vertexSimpleGraph u v w (m.map (fun p => p.1 • p.2)).sum) := by
      intro m hm
      induction m with
      | nil =>
        refine inZSums_of_weight_eq (zero_inZSums _) ?_
        funext e; simp [vertexSimpleGraph]
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases hm p List.mem_cons_self with ⟨G, hG, X, hXG, hXc, hXw⟩
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hXc
        have hbase : InZSums (eqClass ℋ) (vertexSimpleGraph u v w p.2) := by
          rw [← hXw]
          exact inZSums_mono (eqClass_mono (Set.singleton_subset_iff.mpr hG))
            (lem_exists_vertex G (Finset.singleton_subset_iff.mp hXG) h3)
        have hstep := add_inZSums (smul_inZSums p.1 hbase)
          (ih fun q hq => hm q (List.mem_cons_of_mem _ hq))
        refine inZSums_of_weight_eq hstep ?_
        funext e
        simp only [add_weight, smul_weight, vertexSimpleGraph]
        split_ifs <;>
          (ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
            smul_eq_mul]; ring)
    exact hlin l hl
  · rintro S ⟨u, v, w, z, a, h4, haW, rfl⟩
    have hsub : levelWeights ({H} : Set (Hypergraph D 2 d)) 2 ⊆
        zSums (levelWeights ℋ 2) := by
      rintro b ⟨G, hG, X, hXG, hXc, rfl⟩
      rw [Set.mem_singleton_iff] at hG; subst hG
      have := hloc X hXG (by omega)
      simpa [levelWeights_eq, hXc] using this
    have haℋ : a ∈ zSums (levelWeights ℋ 2) := by
      have := zSums_mono hsub haW
      rwa [zSums_zSums] at this
    rw [mem_zSums_iff_exists_list] at haℋ
    rcases haℋ with ⟨l, hl, rfl⟩
    have hlin : ∀ m : List (ℤ × (Fin d → ℤ)),
        (∀ p ∈ m, p.2 ∈ levelWeights ℋ 2) →
        InZSums (eqClass ℋ) (edgeSimpleGraph u v w z (m.map (fun p => p.1 • p.2)).sum) := by
      intro m hm
      induction m with
      | nil =>
        refine inZSums_of_weight_eq (zero_inZSums _) ?_
        funext e; simp [edgeSimpleGraph]
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases hm p List.mem_cons_self with ⟨G, hG, X, hXG, hXc, hXw⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hXc
        rw [subWeight_of_card_eq G (Finset.card_pair hxy)] at hXw
        have hxG : x ∈ G.verts := hXG (by simp)
        have hyG : y ∈ G.verts := hXG (by simp)
        have hbase : InZSums (eqClass ℋ) (edgeSimpleGraph u v w z p.2) := by
          rw [← hXw]
          exact inZSums_mono (eqClass_mono (Set.singleton_subset_iff.mpr hG))
            (lem_exists_edge G hxy hxG hyG h4)
        have hstep := add_inZSums (smul_inZSums p.1 hbase)
          (ih fun q hq => hm q (List.mem_cons_of_mem _ hq))
        refine inZSums_of_weight_eq hstep ?_
        funext e
        simp only [add_weight, smul_weight, edgeSimpleGraph]
        split_ifs <;>
          (ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
            smul_eq_mul]; ring)
    exact hlin l hl

/-- Section 4 specialization of Theorem 3.4 to graphs (`k = 2`), assembled directly from
Claim 4.1, Lemma 4.4 (`lem_SG`), Lemma 4.7 (`lem_SGH`), and Lemma 4.2 (`lem_sumofupto`). -/
theorem thm_core_graph [DecidableEq D] [Infinite D] (ℋ : Set (Hypergraph D 2 d))
    (H : Hypergraph D 2 d) :
    InZSums (eqClass ℋ) H ↔ LocallyZSum ℋ H := by
  constructor
  · exact locallyZSum_of_inZSums
  · intro hloc
    obtain ⟨H', _, h0, hloc', hiff⟩ := cl_zero_total_weight ℋ H hloc
    rw [hiff]
    have hSG := lem_SG (H - H') h0
    have hSGH := lem_SGH ℋ (H - H') hloc'
    exact lem_sumofupto (ℱ := vertexSimpleFamily (H - H') ∪ edgeSimpleFamily (H - H'))
      (fun S hS => hS.elim (hSGH.1 S) (hSGH.2 S)) hSG

end Hypergraph

end Papers.arxiv_2109_03025

end
