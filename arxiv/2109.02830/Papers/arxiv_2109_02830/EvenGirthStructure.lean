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

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2109_02830.CanonicalUnicyclic
public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.GraphFamilies
public import Papers.arxiv_2109_02830.LowerBound
public import Papers.arxiv_2109_02830.NullityBound
public import Papers.arxiv_2109_02830.PathCyclePendant
public import Papers.arxiv_2109_02830.SpecialGraphs

/-!
# Even-Girth Distance Decomposition and Structural Classification Helpers

Provides the shared structural analysis for connected signed graphs `(G, σ)` of even girth
`g ≥ 6` satisfying `signedRank G σ = g` (used by both Lemma 3.8 and Lemma 3.9 in
`MainTheorem.lean`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02830.cycleGraph_rotIso`: cyclic rotation automorphisms of `cycleGraph g`.
* `Papers.arxiv_2109_02830.even_girth_layers_and_u1_indep`: distance-layer structure and
  independence of $U_1$ outside a shortest even-length cycle $C$.
* `Papers.arxiv_2109_02830.canonical_of_u2_empty`: canonical unicyclic reconstruction when
  $U_2 = \emptyset$.
* `Papers.arxiv_2109_02830.cycleJoinedStar_of_center`, `u2_nontrivial_structure`:
  classification of the $|U_2| \ge 2$ case into `IsCycleJoinedToStar`.

## Source correspondence

* Section 3, Lemmas 3.8–3.9 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex`, lines
  341–397), `arXiv:2109.02830v1`.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Cycle Rotation, Shortest Paths on `cycleGraph`, and Switching Helpers -/

section CycleAndRankHelpers

private lemma signedRank_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (e : G₁ ≃g G₂)
    (hσ : ∀ ⦃u v : V⦄, G₁.Adj u v → σ₂ s(e u, e v) = σ₁ s(u, v)) :
    signedRank G₁ σ₁ = signedRank G₂ σ₂ :=
  IsSwitchingEquiv.signedRank_eq <| by
    rw [isSwitchingEquiv_def]
    exact ⟨e, fun _ ↦ 1, fun _ _ huv ↦ by simp [hσ huv]⟩

private lemma isCycleGraph_congr {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) : IsCycleGraph G₁ ↔ IsCycleGraph G₂ := by
  rw [isCycleGraph_def, isCycleGraph_def, Fintype.card_congr e.toEquiv]
  exact ⟨fun ⟨hn, ⟨e'⟩⟩ ↦ ⟨hn, ⟨e.symm.trans e'⟩⟩, fun ⟨hn, ⟨e'⟩⟩ ↦ ⟨hn, ⟨e.trans e'⟩⟩⟩

/-- Graph automorphism of `SimpleGraph.cycleGraph g` given by cyclic shift `a ↦ a + k`. -/
@[expose] def cycleGraph_rotIso {g : ℕ} [NeZero g] (k : Fin g) :
    SimpleGraph.cycleGraph g ≃g SimpleGraph.cycleGraph g where
  toEquiv := Equiv.addRight k
  map_rel_iff' := fun {a b} ↦ by
    change (SimpleGraph.cycleGraph g).Adj (a + k) (b + k) ↔ (SimpleGraph.cycleGraph g).Adj a b
    rcases Nat.lt_trichotomy g 2 with hg | rfl | hg
    · obtain rfl : g = 1 := by have := NeZero.pos g; omega
      have ha : a = b := Subsingleton.elim a b
      subst ha; simp
    · fin_cases a <;> fin_cases b <;> fin_cases k <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
      simp only [SimpleGraph.cycleGraph_adj]
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

@[simp]
theorem cycleGraph_rotIso_apply {g : ℕ} [NeZero g] (k a : Fin g) :
    cycleGraph_rotIso k a = a + k := rfl

@[simp]
theorem cycleGraph_rotIso_symm_apply {g : ℕ} [NeZero g] (k a : Fin g) :
    (cycleGraph_rotIso k).symm a = a - k :=
  (cycleGraph_rotIso k).symm_apply_eq.mpr (by simp [cycleGraph_rotIso_apply])

theorem trans_cycleGraph_rotIso_symm_apply {V : Type*} {G : SimpleGraph V} {g : ℕ} [NeZero g]
    (e : G ≃g SimpleGraph.cycleGraph g) (k a : Fin g) :
    (e.trans (cycleGraph_rotIso k)).symm a = e.symm (a - k) :=
  congrArg e.symm (cycleGraph_rotIso_symm_apply k a)

private def finMod (m t : ℕ) : Fin (m + 3) :=
  ⟨t % (m + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩

private lemma finMod_zero (m : ℕ) : finMod m 0 = 0 := by
  ext; simp [finMod]

private lemma finMod_succ {m k : ℕ} (hk : k + 1 < m + 3) :
    finMod m (k + 1) = finMod m k + 1 := by
  ext
  simp [finMod, Fin.val_add, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < m + 3)]

private lemma cycleGraph_stepPath {m : ℕ} (a : Fin (m + 3)) :
    ∀ (t : ℕ), t < m + 3 →
      ∃ p : (cycleGraph (m + 3)).Walk a (a + finMod m t),
        p.IsPath ∧ p.length = t ∧ ∀ v ∈ p.support, ∃ s ≤ t, v = a + finMod m s
  | 0, _ => ⟨Walk.nil.copy rfl (by simp [finMod_zero]), by simp, by simp, fun v hv ↦ by
      simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hv
      exact ⟨0, le_rfl, by simp [hv, finMod_zero]⟩⟩
  | k + 1, hk => by
    obtain ⟨p, hp, hplen, hsupp⟩ := cycleGraph_stepPath a k (by omega)
    have hadj : (cycleGraph (m + 3)).Adj (a + finMod m k) (a + finMod m (k + 1)) := by
      change (cycleGraph ((m + 1) + 2)).Adj _ _
      rw [cycleGraph_adj]; right
      rw [finMod_succ hk, ← add_assoc, add_sub_cancel_left]
    have hnot : a + finMod m (k + 1) ∉ p.support := by
      intro hmem
      rcases hsupp _ hmem with ⟨s, hs, heq⟩
      have hfe : finMod m (k + 1) = finMod m s := add_left_cancel heq
      have hval := congrArg Fin.val hfe
      simp only [finMod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : s < m + 3)] at hval
      omega
    refine ⟨p.concat hadj, hp.concat hnot hadj, by rw [Walk.length_concat, hplen], fun v hv ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | heq
    · rcases hsupp v hv with ⟨s, hs, rfl⟩
      exact ⟨s, by omega, rfl⟩
    · exact ⟨k + 1, le_rfl, heq⟩

theorem cycleGraph_sub_add_sub {m : ℕ} {i j : Fin (m + 3)} (hne : i ≠ j) :
    (j - i).1 + (i - j).1 = m + 3 ∧ 1 ≤ (j - i).1 ∧ 1 ≤ (i - j).1 := by
  have hadd : j - i + (i - j) = 0 := by rw [sub_add_sub_cancel, sub_self]
  have hv := congrArg Fin.val hadd
  rw [Fin.val_add, Fin.val_zero] at hv
  have hlt1 := (j - i).2; have hlt2 := (i - j).2
  have hp1 : 1 ≤ (j - i).1 := Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0)).symm
  have hp2 : 1 ≤ (i - j).1 := Nat.pos_of_ne_zero fun h0 ↦ hne (sub_eq_zero.mp (Fin.ext h0))
  by_cases hlt : (j - i).1 + (i - j).1 < m + 3
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem cycleGraph_two_paths {m : ℕ} {i j : Fin (m + 3)} :
    (∃ p₁ : (cycleGraph (m + 3)).Walk i j, p₁.IsPath ∧ p₁.length = (j - i).1) ∧
    (∃ p₂ : (cycleGraph (m + 3)).Walk j i, p₂.IsPath ∧ p₂.length = (i - j).1) := by
  obtain ⟨p₁, hp1, hl1, _⟩ := cycleGraph_stepPath i (j - i).1 (j - i).2
  obtain ⟨p₂, hp2, hl2, _⟩ := cycleGraph_stepPath j (i - j).1 (i - j).2
  have he1 : i + finMod m (j - i).1 = j := by
    rw [show finMod m (j - i).1 = j - i from
      Fin.ext (by simp [finMod, Nat.mod_eq_of_lt (j - i).2]), add_sub_cancel]
  have he2 : j + finMod m (i - j).1 = i := by
    rw [show finMod m (i - j).1 = i - j from
      Fin.ext (by simp [finMod, Nat.mod_eq_of_lt (i - j).2]), add_sub_cancel]
  exact ⟨⟨p₁.copy rfl he1, by simpa using hp1, by simp [hl1]⟩,
    ⟨p₂.copy rfl he2, by simpa using hp2, by simp [hl2]⟩⟩

theorem cycle_of_path_concat_three {V : Type*} {G : SimpleGraph V} {S : Set V}
    {w w₁ v v₁ : V} (hw : w ∈ S) (hw₁ : w₁ ∈ S) (hv : v ∉ S) (hv₁ : v₁ ∉ S) (hvv₁ : v ≠ v₁)
    (hvw : G.Adj v w) (hv₁w₁ : G.Adj v₁ w₁) (hvv₁_adj : G.Adj v v₁)
    {p : G.Walk w w₁} (hp : p.IsPath) (hpS : ∀ z ∈ p.support, z ∈ S) :
    G.girth ≤ p.length + 3 := by
  let q : G.Walk w v := (p.concat hv₁w₁.symm).concat hvv₁_adj.symm
  have hv₁p : v₁ ∉ p.support := fun hm ↦ hv₁ (hpS v₁ hm)
  have hvp : v ∉ (p.concat hv₁w₁.symm).support := fun hm ↦ by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | heq
    · exact hv (hpS v hm)
    · exact hvv₁ heq
  have hq : q.IsPath := (hp.concat hv₁p hv₁w₁.symm).concat hvp hvv₁_adj.symm
  have hedge : s(v, w) ∉ q.edges := by
    intro hm
    simp only [q, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hm
    rcases hm with (hm | he1) | he2
    · exact hv (hpS v (p.fst_mem_support_of_mem_edges hm))
    · rcases Sym2.eq_iff.mp he1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv (h1 ▸ hw₁)
      · exact hvv₁ h1
    · rcases Sym2.eq_iff.mp he2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hvv₁ h1
      · exact hv₁ (h2 ▸ hw)
  have hcyc : (Walk.cons hvw q).IsCycle := (Walk.cons_isCycle_iff q hvw).mpr ⟨hq, hedge⟩
  have hle := hcyc.girth_le_length
  simpa [q] using hle

theorem cycle_of_path_concat_four {V : Type*} {G : SimpleGraph V} {S : Set V}
    {z₁ z₂ y₁ y₂ x : V} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hy₁ : y₁ ∉ S) (hy₂ : y₂ ∉ S)
    (hx : x ∉ S) (hy₁₂ : y₁ ≠ y₂) (hx₁ : x ≠ y₁) (hx₂ : x ≠ y₂)
    (hz₁y₁ : G.Adj z₁ y₁) (hy₁x : G.Adj y₁ x) (hxy₂ : G.Adj x y₂) (hy₂z₂ : G.Adj y₂ z₂)
    {p : G.Walk z₂ z₁} (hp : p.IsPath) (hpS : ∀ z ∈ p.support, z ∈ S) :
    G.girth ≤ p.length + 4 := by
  let q₁ := p.concat hz₁y₁
  let q₂ := q₁.concat hy₁x
  let q₃ := q₂.concat hxy₂
  have hy₁p : y₁ ∉ p.support := fun hm ↦ hy₁ (hpS y₁ hm)
  have hxq1 : x ∉ q₁.support := fun hm ↦ by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | heq
    · exact hx (hpS x hm)
    · exact hx₁ heq
  have hy₂q2 : y₂ ∉ q₂.support := fun hm ↦ by
    simp only [q₂, q₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | heq) | heq
    · exact hy₂ (hpS y₂ hm)
    · exact hy₁₂ heq.symm
    · exact hx₂ heq.symm
  have hq3 : q₃.IsPath := ((hp.concat hy₁p hz₁y₁).concat hxq1 hy₁x).concat hy₂q2 hxy₂
  have hedge : s(y₂, z₂) ∉ q₃.edges := by
    intro hm
    simp only [q₃, q₂, q₁, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hm
    rcases hm with ((hm | he1) | he2) | he3
    · exact hy₂ (hpS y₂ (p.fst_mem_support_of_mem_edges hm))
    · rcases Sym2.eq_iff.mp he1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hy₂ (h1 ▸ hz₁)
      · exact hy₁₂ h1.symm
    · rcases Sym2.eq_iff.mp he2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hy₁₂ h1.symm
      · exact hx₂ h1.symm
    · rcases Sym2.eq_iff.mp he3 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hx₂ h1.symm
      · exact hx (h2 ▸ hz₂)
  have hcyc : (Walk.cons hy₂z₂ q₃).IsCycle := (Walk.cons_isCycle_iff q₃ hy₂z₂).mpr ⟨hq3, hedge⟩
  have hle := hcyc.girth_le_length
  simpa [q₃, q₂, q₁] using hle

private lemma min_walk_from_set_exists {V : Type*} {G : SimpleGraph V} (hConn : G.Connected)
    {S : Set V} (hS : S.Nonempty) (u : V) :
    ∃ (d : ℕ) (s : V), s ∈ S ∧ (∃ p : G.Walk s u, p.length = d) ∧
      ∀ (d' : ℕ) (s' : V), s' ∈ S → (∃ q : G.Walk s' u, q.length = d') → d ≤ d' := by
  let P : ℕ → Prop := fun d ↦ ∃ s ∈ S, ∃ p : G.Walk s u, p.length = d
  have hex : ∃ d, P d := by
    rcases hS with ⟨s₀, hs₀⟩
    obtain ⟨p⟩ := hConn s₀ u
    exact ⟨p.length, s₀, hs₀, p, rfl⟩
  classical
  let d₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨s, hs, p, hp⟩
  exact ⟨d₀, s, hs, ⟨p, hp⟩, fun d' s' hs' hq ↦ Nat.find_min' hex ⟨s', hs', hq⟩⟩

end CycleAndRankHelpers

/-! ### 2. Distance Layers, `U₁` Independence, Canonical Unicyclic, and Star Joins -/

section StructureCases

private lemma cycleGraph_six_antipodal_of_paths {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hGirth : G.girth = 6) {v v₁ w w₁ : V} (hw : w ∈ S) (hw₁ : w₁ ∈ S)
    (hv : v ∉ S) (hv₁ : v₁ ∉ S) (hvv₁ : v ≠ v₁) (hvw : G.Adj v w) (hv₁w₁ : G.Adj v₁ w₁)
    (hvv₁_adj : G.Adj v v₁) (eC : G.induce S ≃g cycleGraph 6) (hw0 : eC ⟨w, hw⟩ = 0) :
    eC ⟨w₁, hw₁⟩ = 3 := by
  let j := eC ⟨w₁, hw₁⟩
  have hj0 : j ≠ 0 := fun h ↦ by
    have heq := eC.injective (hw0.trans h.symm)
    have hne : w ≠ w₁ := fun hww₁ ↦ by
      subst hww₁
      have htri := cycle_of_path_concat_three hw hw hv hv₁ hvv₁ hvw hv₁w₁ hvv₁_adj
        (Walk.IsPath.nil : (Walk.nil : G.Walk w w).IsPath)
        fun z hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hw
      rw [Walk.length_nil, hGirth] at htri; omega
    exact hne (congrArg Subtype.val heq)
  by_contra hj3
  rcases cycleGraph_two_paths (m := 3) (i := 0) (j := j) with ⟨⟨p₁, hp1, hl1⟩, ⟨p₂, hp2, hl2⟩⟩
  have hsum := (cycleGraph_sub_add_sub hj0.symm).1
  have hlt2 : (j - 0).1 ≤ 2 ∨ (0 - j).1 ≤ 2 := by
    have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have : j.1 ≠ 3 := fun h ↦ hj3 (Fin.ext h)
    have hj_lt := j.2
    have hsub1 : (j - 0).1 = j.1 := by simp
    omega
  let valHom : G.induce S →g G := { toFun := Subtype.val, map_rel' := @fun _ _ h ↦ h }
  have h0 : (eC.symm 0).1 = w := by rw [← hw0, eC.symm_apply_apply]
  have hj' : (eC.symm j).1 = w₁ := by simp [j]
  rcases hlt2 with hle1 | hle2
  · let q : G.Walk w w₁ := ((p₁.map eC.symm.toHom).map valHom).copy h0 hj'
    have hqp : q.IsPath := (Walk.isPath_copy _ _ _).mpr
      ((hp1.map eC.symm.injective).map Subtype.val_injective)
    have hqS : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ by
      simp only [q, Walk.support_copy, Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨z', _, rfl⟩
      exact z'.2
    have hle := cycle_of_path_concat_three hw hw₁ hv hv₁ hvv₁ hvw hv₁w₁ hvv₁_adj hqp hqS
    have hql : q.length = (j - 0).1 := by
      simp only [q, Walk.length_copy, Walk.length_map, hl1]
    omega
  · let q : G.Walk w₁ w := ((p₂.map eC.symm.toHom).map valHom).copy hj' h0
    have hqp : q.IsPath := (Walk.isPath_copy _ _ _).mpr
      ((hp2.map eC.symm.injective).map Subtype.val_injective)
    have hqS : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ by
      simp only [q, Walk.support_copy, Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨z', _, rfl⟩
      exact z'.2
    have hle := cycle_of_path_concat_three hw₁ hw hv₁ hv hvv₁.symm hv₁w₁ hvw hvv₁_adj.symm
      hqp hqS
    have hql : q.length = (0 - j).1 := by
      simp only [q, Walk.length_copy, Walk.length_map, hl2]
    omega

private def theta444Idx6 : ThetaVert 4 4 4 → Option (Fin 6)
  | .inl 0 => some 0
  | .inl 1 => some 3
  | .inr (.inl 0) => some 1
  | .inr (.inl 1) => some 2
  | .inr (.inr (.inl 0)) => some 5
  | .inr (.inr (.inl 1)) => some 4
  | .inr (.inr (.inr _)) => none

private def theta444Idx6ToVert : Fin 6 → ThetaVert 4 4 4
  | 0 => .inl 0
  | 1 => .inr (.inl 0)
  | 2 => .inr (.inl 1)
  | 3 => .inl 1
  | 4 => .inr (.inr (.inl 1))
  | 5 => .inr (.inr (.inl 0))

private lemma theta444Idx6_adj_cycle (a b : ThetaVert 4 4 4) (i j : Fin 6)
    (ha : theta444Idx6 a = some i) (hb : theta444Idx6 b = some j) :
    (thetaGraph 4 4 4).Adj a b ↔ (cycleGraph 6).Adj i j := by
  rcases a with p | (p | p | p) <;> rcases b with q | (q | q | q) <;>
    fin_cases p <;> fin_cases q <;>
    simp only [theta444Idx6, Option.some.injEq, reduceCtorEq] at ha hb
  all_goals
    subst ha; subst hb
    rw [thetaGraph_adj]; dsimp only
    try rw [thetaStrandAdj_inl_inr]
    try rw [thetaStrandAdj_inr_inl]
    try rw [thetaStrandAdj_inr_inr]
    simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, zero_ne_one, one_ne_zero, ne_eq,
      Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceSub, zero_add, OfNat.one_ne_ofNat,
      OfNat.ofNat_ne_zero, not_false_eq_true, and_true, and_false, and_self, or_self,
      or_true, or_false, true_iff, false_iff]
    decide

private lemma theta444_adj_none0 (a : ThetaVert 4 4 4) (i : Fin 6)
    (ha : theta444Idx6 a = some i) :
    (thetaGraph 4 4 4).Adj a (.inr (.inr (.inr 0))) ↔ i = 0 := by
  rcases a with p | (p | p | p) <;> fin_cases p <;>
    simp only [theta444Idx6, Option.some.injEq, reduceCtorEq] at ha
  all_goals
    subst ha; rw [thetaGraph_adj]; dsimp only
    try rw [thetaStrandAdj_inl_inr]
    simp

private lemma theta444_adj_none1 (a : ThetaVert 4 4 4) (i : Fin 6)
    (ha : theta444Idx6 a = some i) :
    (thetaGraph 4 4 4).Adj a (.inr (.inr (.inr 1))) ↔ i = 3 := by
  rcases a with p | (p | p | p) <;> fin_cases p <;>
    simp only [theta444Idx6, Option.some.injEq, reduceCtorEq] at ha
  all_goals
    subst ha; rw [thetaGraph_adj]; dsimp only
    try rw [thetaStrandAdj_inl_inr]
    simp

private lemma theta444_adj_none_none (p q : Fin 2) :
    (thetaGraph 4 4 4).Adj (.inr (.inr (.inr p))) (.inr (.inr (.inr q))) ↔ p ≠ q := by
  rw [thetaGraph_adj]
  fin_cases p <;> fin_cases q <;> dsimp only <;> rw [thetaStrandAdj_inr_inr] <;> simp

private lemma induce_six_plus_two_theta444_contra {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hGirth : G.girth = 6) (hrk : signedRank G σ = 6) {S : Set V}
    {v v₁ w w₁ : V} (hw : w ∈ S) (hw₁ : w₁ ∈ S) (hv : v ∉ S) (hv₁ : v₁ ∉ S)
    (hvv₁ : v ≠ v₁) (hvw : G.Adj v w) (hv₁w₁ : G.Adj v₁ w₁) (hvv₁_adj : G.Adj v v₁)
    (hv_uniq : ∀ z ∈ S, G.Adj v z ↔ z = w) (hv₁_uniq : ∀ z ∈ S, G.Adj v₁ z ↔ z = w₁)
    (eC : G.induce S ≃g cycleGraph 6) (hw0 : eC ⟨w, hw⟩ = 0) : False := by
  classical
  have hw₁3 : eC ⟨w₁, hw₁⟩ = 3 :=
    cycleGraph_six_antipodal_of_paths hGirth hw hw₁ hv hv₁ hvv₁ hvw hv₁w₁ hvv₁_adj eC hw0
  let T : Set V := S ∪ {v, v₁}
  let _ : Fintype T := Fintype.ofFinite T
  let f : ThetaVert 4 4 4 → T
    | .inl 0 => ⟨(eC.symm 0).1, Or.inl (eC.symm 0).2⟩
    | .inl 1 => ⟨(eC.symm 3).1, Or.inl (eC.symm 3).2⟩
    | .inr (.inl 0) => ⟨(eC.symm 1).1, Or.inl (eC.symm 1).2⟩
    | .inr (.inl 1) => ⟨(eC.symm 2).1, Or.inl (eC.symm 2).2⟩
    | .inr (.inr (.inl 0)) => ⟨(eC.symm 5).1, Or.inl (eC.symm 5).2⟩
    | .inr (.inr (.inl 1)) => ⟨(eC.symm 4).1, Or.inl (eC.symm 4).2⟩
    | .inr (.inr (.inr 0)) => ⟨v, Or.inr (Or.inl rfl)⟩
    | .inr (.inr (.inr 1)) => ⟨v₁, Or.inr (Or.inr rfl)⟩
  let g : T → ThetaVert 4 4 4 := fun z ↦
    if hz : z.1 ∈ S then theta444Idx6ToVert (eC ⟨z.1, hz⟩)
    else if z.1 = v then .inr (.inr (.inr 0)) else .inr (.inr (.inr 1))
  have hfl : Function.LeftInverse g f := fun a ↦ by
    rcases a with i | (i | i | i) <;> fin_cases i <;>
      simp [f, g, theta444Idx6ToVert, (eC.symm _).2, hv, hv₁, hvv₁.symm]
  have hf_inv (k : Fin 6) : (f (theta444Idx6ToVert k)).1 = (eC.symm k).1 := by
    fin_cases k <;> rfl
  have hfr : Function.RightInverse g f := fun z ↦ by
    rcases z with ⟨z₀, hzS | rfl | rfl⟩
    · exact Subtype.ext (by simp only [g, hzS, ↓reduceDIte, hf_inv, eC.symm_apply_apply])
    · simp only [g, hv, ↓reduceDIte, ↓reduceIte]; rfl
    · simp only [g, hv₁, hvv₁.symm, ↓reduceDIte, ↓reduceIte]; rfl
  have hvw_sym : (eC.symm 0).1 = w := by rw [← hw0, eC.symm_apply_apply]
  have hv₁w₁_sym : (eC.symm 3).1 = w₁ := by rw [← hw₁3, eC.symm_apply_apply]
  have hf_val_idx : ∀ a : ThetaVert 4 4 4, ∀ i : Fin 6, theta444Idx6 a = some i →
      (f a).1 = (eC.symm i).1 := fun a i hi ↦ by
    rcases a with p | (p | p | p) <;> fin_cases p <;>
      simp only [theta444Idx6, Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;> rfl
  have hf_adj : ∀ a b : ThetaVert 4 4 4,
      (thetaGraph 4 4 4).Adj a b ↔ (G.induce T).Adj (f a) (f b) := by
    intro a b
    cases ha : theta444Idx6 a with
    | some i =>
      cases hb : theta444Idx6 b with
      | some j =>
        change (thetaGraph 4 4 4).Adj a b ↔ G.Adj (f a).1 (f b).1
        rw [theta444Idx6_adj_cycle a b i j ha hb, hf_val_idx a i ha, hf_val_idx b j hb]
        exact eC.symm.map_rel_iff.symm
      | none =>
        rcases b with q | (q | q | q)
        · fin_cases q <;> cases hb
        · fin_cases q <;> cases hb
        · fin_cases q <;> cases hb
        · change (thetaGraph 4 4 4).Adj a (.inr (.inr (.inr q))) ↔
            G.Adj (f a).1 (f (.inr (.inr (.inr q)))).1
          rw [hf_val_idx a i ha]
          fin_cases q
          · change (thetaGraph 4 4 4).Adj a (.inr (.inr (.inr 0))) ↔ G.Adj (eC.symm i).1 v
            rw [G.adj_comm, hv_uniq _ (eC.symm i).2, ← hvw_sym,
              show (eC.symm i).1 = (eC.symm 0).1 ↔ i = 0 from
                ⟨fun h ↦ eC.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩,
              theta444_adj_none0 a i ha]
          · change (thetaGraph 4 4 4).Adj a (.inr (.inr (.inr 1))) ↔ G.Adj (eC.symm i).1 v₁
            rw [G.adj_comm, hv₁_uniq _ (eC.symm i).2, ← hv₁w₁_sym,
              show (eC.symm i).1 = (eC.symm 3).1 ↔ i = 3 from
                ⟨fun h ↦ eC.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩,
              theta444_adj_none1 a i ha]
    | none =>
      rcases a with p | (p | p | p)
      · fin_cases p <;> cases ha
      · fin_cases p <;> cases ha
      · fin_cases p <;> cases ha
      · cases hb : theta444Idx6 b with
        | some j =>
          change (thetaGraph 4 4 4).Adj (.inr (.inr (.inr p))) b ↔
            G.Adj (f (.inr (.inr (.inr p)))).1 (f b).1
          rw [hf_val_idx b j hb]
          fin_cases p
          · change (thetaGraph 4 4 4).Adj (.inr (.inr (.inr 0))) b ↔ G.Adj v (eC.symm j).1
            rw [hv_uniq _ (eC.symm j).2, ← hvw_sym,
              show (eC.symm j).1 = (eC.symm 0).1 ↔ j = 0 from
                ⟨fun h ↦ eC.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩,
              (thetaGraph 4 4 4).adj_comm, theta444_adj_none0 b j hb]
          · change (thetaGraph 4 4 4).Adj (.inr (.inr (.inr 1))) b ↔ G.Adj v₁ (eC.symm j).1
            rw [hv₁_uniq _ (eC.symm j).2, ← hv₁w₁_sym,
              show (eC.symm j).1 = (eC.symm 3).1 ↔ j = 3 from
                ⟨fun h ↦ eC.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩,
              (thetaGraph 4 4 4).adj_comm, theta444_adj_none1 b j hb]
        | none =>
          rcases b with q | (q | q | q)
          · fin_cases q <;> cases hb
          · fin_cases q <;> cases hb
          · fin_cases q <;> cases hb
          · change (thetaGraph 4 4 4).Adj (.inr (.inr (.inr p))) (.inr (.inr (.inr q))) ↔
              G.Adj (f (.inr (.inr (.inr p)))).1 (f (.inr (.inr (.inr q)))).1
            rw [theta444_adj_none_none p q]
            fin_cases p <;> fin_cases q <;> simp [f, hvv₁_adj, hvv₁_adj.symm]
  let e : thetaGraph 4 4 4 ≃g G.induce T :=
    { toFun := f, invFun := g, left_inv := hfl, right_inv := hfr
      map_rel_iff' := fun {a b} ↦ (hf_adj a b).symm }
  let σ' : Sym2 (ThetaVert 4 4 4) → ℤˣ := fun ed ↦ induceSign σ T (ed.map e)
  have hiso : signedRank (thetaGraph 4 4 4) σ' = signedRank (G.induce T) (induceSign σ T) :=
    signedRank_eq_of_iso e fun _ _ _ ↦ rfl
  have hr4 := signedRank_thetaGraph_even (m := 2) (k := 2) (l := 2)
    (by decide) (by decide) (by decide) (by decide) σ'
  change signedRank (thetaGraph 4 4 4) σ' = 8 at hr4
  have hmono := lemma_2_8 G σ T
  omega

theorem even_girth_layers_and_u1_indep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hConn : G.Connected) (hAcyc : ¬ G.IsAcyclic) (hg6 : 6 ≤ G.girth)
    (hEv : Even G.girth) (hrk : signedRank G σ = G.girth) {a : V} {c : G.Walk a a}
    (hc : c.IsCycle) (hlen : c.length = G.girth) :
    let S : Set V := {v : V | v ∈ c.support}
    let U₁ : Set V := {u : V | u ∉ S ∧ ∃ w ∈ S, G.Adj u w}
    let U₂ : Set V := {u : V | u ∉ S ∧ ¬ ∃ w ∈ S, G.Adj u w}
    (∀ u ∈ U₁, ∃! w : V, w ∈ S ∧ G.Adj u w) ∧
    (∀ u ∈ U₂, ∃ y ∈ U₁, G.Adj u y) ∧
    (∀ v ∈ U₁, ∀ v₁ ∈ U₁, ¬ G.Adj v v₁) := by
  classical
  intro S U₁ U₂
  have hu1_uniq : ∀ u ∈ U₁, ∃! w : V, w ∈ S ∧ G.Adj u w := by
    intro u ⟨huS, w, hwS, huw⟩
    refine ⟨w, ⟨hwS, huw⟩, fun z ⟨hzS, huz⟩ ↦ ?_⟩
    by_contra hzw
    have hg34 := lemma_2_7 hAcyc hc hlen huS hzS hwS hzw huz huw
    omega
  refine ⟨hu1_uniq, fun u huU₂ ↦ ?_, fun v hvU₁ v₁ hv₁U₁ hadj ↦ ?_⟩
  · have hS_ne : S.Nonempty := ⟨a, c.start_mem_support⟩
    obtain ⟨d₀, s₀, hs₀S, ⟨p, hplen⟩, hmin⟩ := min_walk_from_set_exists hConn hS_ne u
    have hd1 : d₀ ≠ 0 := by
      intro hd0
      have hlen0 : p.length = 0 := hplen.trans hd0
      have heq : s₀ = u := Walk.eq_of_length_eq_zero hlen0
      exact huU₂.1 (heq ▸ hs₀S)
    have hd2 : d₀ ≠ 1 := by
      intro hd1'
      have hlen1 : p.length = 1 := hplen.trans hd1'
      have had : G.Adj s₀ u := p.adj_of_length_eq_one hlen1
      exact huU₂.2 ⟨s₀, hs₀S, had.symm⟩
    have hd_lt3 : d₀ < 3 := by
      by_contra hge3
      have hp3 : 3 ≤ p.length := by omega
      let u₀ := p.getVert 0
      let u₁ := p.getVert 1
      let u₂ := p.getVert 2
      let u₃ := p.getVert 3
      have hu₀_eq : u₀ = s₀ := p.getVert_zero
      have hu₀S : u₀ ∈ S := hu₀_eq ▸ hs₀S
      have h01 : G.Adj u₀ u₁ := p.adj_getVert_succ (by omega)
      have h12 : G.Adj u₁ u₂ := p.adj_getVert_succ (by omega)
      have h23 : G.Adj u₂ u₃ := p.adj_getVert_succ (by omega)
      have hdrop_min : ∀ k : ℕ, 1 ≤ k → k ≤ p.length → p.getVert k ∉ S := by
        intro k hk1 hkp hm
        have hd := hmin (p.length - k) (p.getVert k) hm ⟨p.drop k, by simp [Walk.drop_length]⟩
        omega
      have hu₁S : u₁ ∉ S := hdrop_min 1 (by omega) (by omega)
      have hu₂S : u₂ ∉ S := hdrop_min 2 (by omega) (by omega)
      have hu₃S : u₃ ∉ S := hdrop_min 3 (by omega) (by omega)
      have hnoS2 : ∀ w ∈ S, ¬ G.Adj u₂ w := fun w hwS had ↦ by
        let q := Walk.cons had.symm (p.drop 2 |>.copy rfl rfl)
        have hd := hmin q.length w hwS ⟨q, rfl⟩
        simp only [q, Walk.length_cons, Walk.length_copy, Walk.drop_length] at hd
        omega
      have hnoS3 : ∀ w ∈ S, ¬ G.Adj u₃ w := fun w hwS had ↦ by
        let q := Walk.cons had.symm (p.drop 3 |>.copy rfl rfl)
        have hd := hmin q.length w hwS ⟨q, rfl⟩
        simp only [q, Walk.length_cons, Walk.length_copy, Walk.drop_length] at hd
        omega
      have hnoU1_3 : ∀ y ∈ U₁, ¬ G.Adj u₃ y := fun y ⟨_, w, hwS, hyw⟩ had ↦ by
        let q := Walk.cons hyw.symm (Walk.cons had.symm (p.drop 3 |>.copy rfl rfl))
        have hd := hmin q.length w hwS ⟨q, rfl⟩
        simp only [q, Walk.length_cons, Walk.length_copy, Walk.drop_length] at hd
        omega
      have hu₁U₁ : u₁ ∈ U₁ := ⟨hu₁S, u₀, hu₀S, h01.symm⟩
      have h31 : ¬ G.Adj u₃ u₁ := hnoU1_3 u₁ hu₁U₁
      let T : Set V := S ∪ {u₁, u₂, u₃}
      let _ : Fintype T := Fintype.ofFinite T
      have hne12 : u₁ ≠ u₂ := h12.ne
      have hne23 : u₂ ≠ u₃ := h23.ne
      have hne13 : u₁ ≠ u₃ := fun h ↦ hnoS3 u₀ hu₀S (h ▸ h01.symm)
      let u₃T : T := ⟨u₃, Or.inr (Or.inr (Or.inr rfl))⟩
      let u₂T : T := ⟨u₂, Or.inr (Or.inr (Or.inl rfl))⟩
      have hu₃_uniq : ∀ w : T, (G.induce T).Adj u₃T w ↔ w = u₂T := fun w ↦ by
        rcases w with ⟨w₀, hw₀S | hw1 | hw2 | hw3⟩
        · exact iff_of_false (hnoS3 w₀ hw₀S) fun h ↦ by
            have heq : w₀ = u₂ := congrArg Subtype.val h
            exact hu₂S (heq ▸ hw₀S)
        · have heq : w₀ = u₁ := hw1
          subst heq
          exact iff_of_false h31 fun h ↦ hne12 (congrArg Subtype.val h)
        · have heq : w₀ = u₂ := hw2
          subst heq
          exact ⟨fun _ ↦ rfl, fun _ ↦ h23.symm⟩
        · have heq : w₀ = u₃ := hw3
          subst heq
          exact iff_of_false (G.loopless.irrefl u₃) fun h ↦ hne23 (congrArg Subtype.val h).symm
      let _ : Fintype ({u₃T, u₂T}ᶜ : Set T) := Fintype.ofFinite _
      have h23_red := lemma_2_3 (G.induce T) (induceSign σ T) hu₃_uniq
      let _ : Fintype ({v : V | v ∈ c.support ∨ v = u₁}) := Fintype.ofFinite _
      let eS1 : (G.induce T).induce ({u₃T, u₂T}ᶜ : Set T) ≃g
          G.induce {v : V | v ∈ c.support ∨ v = u₁} :=
        { toFun := fun z ↦ ⟨z.1.1, by
            rcases z.1.2 with hzS | h1 | h2 | h3
            · exact Or.inl hzS
            · exact Or.inr h1
            · exact False.elim (z.2 (Or.inr (Subtype.ext h2)))
            · exact False.elim (z.2 (Or.inl (Subtype.ext h3)))⟩
          invFun := fun z ↦ ⟨⟨z.1, by
            rcases z.2 with hzS | h1
            · exact Or.inl hzS
            · exact Or.inr (Or.inl h1)⟩, fun hm ↦ by
            rcases hm with h3 | h2
            · have heq : z.1 = u₃ := congrArg Subtype.val h3
              rcases z.2 with hzS | h1
              · exact hu₃S (heq ▸ hzS)
              · exact hne13 (h1.symm.trans heq)
            · have heq : z.1 = u₂ := congrArg Subtype.val h2
              rcases z.2 with hzS | h1
              · exact hu₂S (heq ▸ hzS)
              · exact hne12 (h1.symm.trans heq)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hisoS1 :
          signedRank ((G.induce T).induce ({u₃T, u₂T}ᶜ : Set T))
            (induceSign (induceSign σ T) ({u₃T, u₂T}ᶜ : Set T)) =
            signedRank (G.induce {v : V | v ∈ c.support ∨ v = u₁})
              (induceSign σ {v : V | v ∈ c.support ∨ v = u₁}) :=
        signedRank_eq_of_iso eS1 fun _ _ _ ↦ by
          simp only [induceSign_mk]
          rfl
      have hAdj1 : ∀ z ∈ c.support, G.Adj u₁ z ↔ z = u₀ := by
        obtain ⟨w, ⟨hwS, h1w⟩, hw_uniq⟩ := hu1_uniq u₁ hu₁U₁
        have hwu₀ : u₀ = w := hw_uniq u₀ ⟨hu₀S, h01.symm⟩
        intro z hz
        rw [hwu₀]
        exact ⟨fun had ↦ hw_uniq z ⟨hz, had⟩, fun heq ↦ heq ▸ h1w⟩
      have hrS1 := signedRank_cycle_union_single_neighbor σ hAcyc hc hlen hu₁S hu₀S hAdj1
      have hnotOdd : ¬ Odd G.girth := Nat.not_odd_iff_even.mpr hEv
      simp only [hnotOdd, ↓reduceIte] at hrS1
      have hmono := lemma_2_8 G σ T
      rw [h23_red, hisoS1, hrS1] at hmono
      omega
    have hd2_eq : d₀ = 2 := by omega
    have hlen2 : p.length = 2 := hplen.trans hd2_eq
    let y := p.getVert 1
    have hyS : y ∉ S := fun hm ↦ by
      have hd := hmin (p.length - 1) y hm ⟨p.drop 1, by simp [Walk.drop_length]⟩
      omega
    have h01 : G.Adj s₀ y := by simpa [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
    have h12 : G.Adj y u := by
      have h := p.adj_getVert_succ (i := 1) (by omega)
      simpa [Walk.getVert_length, ← hlen2] using h
    exact ⟨y, ⟨hyS, s₀, hs₀S, h01.symm⟩, h12.symm⟩
  · have hvv₁ : v ≠ v₁ := hadj.ne
    obtain ⟨w, ⟨hwS, hvw⟩, hwu⟩ := hu1_uniq v hvU₁
    obtain ⟨w₁, ⟨hw₁S, hv₁w₁⟩, hw₁u⟩ := hu1_uniq v₁ hv₁U₁
    have hww₁ : w ≠ w₁ := fun heq ↦ by
      subst heq
      have htri := cycle_of_path_concat_three hwS hwS hvU₁.1 hv₁U₁.1 hvv₁ hvw hv₁w₁ hadj
        (Walk.IsPath.nil : (Walk.nil : G.Walk w w).IsPath)
        fun z hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hwS
      rw [Walk.length_nil] at htri; omega
    have hc' : (c.rotate w hwS).IsCycle := hc.rotate hwS
    have hw₁' : w₁ ∈ (c.rotate w hwS).support := (c.mem_support_rotate_iff w hwS).mpr hw₁S
    let p₁ := (c.rotate w hwS).takeUntil w₁ hw₁'
    let p₂ := (c.rotate w hwS).dropUntil w₁ hw₁'
    have happ : p₁.append p₂ = c.rotate w hwS := (c.rotate w hwS).take_spec hw₁'
    have hp₁ : p₁.IsPath := hc'.isPath_takeUntil hw₁'
    have hp₂ : p₂.IsPath := (happ ▸ hc').isPath_of_append_right (Walk.not_nil_of_ne hww₁)
    have hb₁ := cycle_of_path_concat_three hwS hw₁S hvU₁.1 hv₁U₁.1 hvv₁ hvw hv₁w₁ hadj hp₁
      fun z hz ↦ (c.mem_support_rotate_iff w hwS).mp
        ((c.rotate w hwS).support_takeUntil_subset_support hw₁' hz)
    have hb₂ := cycle_of_path_concat_three hw₁S hwS hv₁U₁.1 hvU₁.1 hvv₁.symm hv₁w₁ hvw
      hadj.symm hp₂ fun z hz ↦ (c.mem_support_rotate_iff w hwS).mp
        ((c.rotate w hwS).support_dropUntil_subset_support hw₁' hz)
    have hl := congrArg Walk.length happ
    rw [Walk.length_append, Walk.length_rotate, hlen] at hl
    have hg6_eq : G.girth = 6 := by omega
    rcases shortest_cycle_isCycleGraph hAcyc hc hlen with ⟨eC0⟩
    rw [hg6_eq] at eC0
    let eC : G.induce S ≃g cycleGraph 6 := eC0.trans (cycleGraph_rotIso (-eC0 ⟨w, hwS⟩))
    have hw0 : eC ⟨w, hwS⟩ = 0 := by simp [eC, cycleGraph_rotIso_apply]
    exact induce_six_plus_two_theta444_contra G σ hg6_eq (hrk.trans hg6_eq) hwS hw₁S hvU₁.1
      hv₁U₁.1 hvv₁ hvw hv₁w₁ hadj (fun z hzS ↦ ⟨fun h ↦ hwu z ⟨hzS, h⟩, fun h ↦ h ▸ hvw⟩)
      (fun z hzS ↦ ⟨fun h ↦ hw₁u z ⟨hzS, h⟩, fun h ↦ h ▸ hv₁w₁⟩) eC hw0

end StructureCases

/-! ### 3. Canonical Unicyclic Reconstruction, Cycle-Star Joins, and `|U₂| ≥ 2` -/

section CanonicalAndStarJoin

/-- If every vertex outside the shortest cycle `C` has a unique neighbor on `C` and no two
vertices outside `C` are adjacent, then `G` is canonical unicyclic. -/
theorem canonical_of_u2_empty {V : Type*} [Finite V] {G : SimpleGraph V}
    (hAcyc : ¬ G.IsAcyclic) {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hlen : c.length = G.girth)
    (hu1_uniq : ∀ u : V, u ∉ {v : V | v ∈ c.support} →
      ∃! w : V, w ∈ {v : V | v ∈ c.support} ∧ G.Adj u w)
    (hu1_indep : ∀ u v : V, u ∉ {v : V | v ∈ c.support} → v ∉ {v : V | v ∈ c.support} →
      ¬ G.Adj u v) :
    IsCanonicalUnicyclic G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set V := {v : V | v ∈ c.support}
  have hg3 : 3 ≤ G.girth := three_le_girth hAcyc
  obtain ⟨eC⟩ := shortest_cycle_isCycleGraph hAcyc hc hlen
  let nbrC (u : V) (hu : u ∉ S) : S :=
    ⟨(hu1_uniq u hu).choose, (hu1_uniq u hu).choose_spec.1.1⟩
  have hnbrC (u : V) (hu : u ∉ S) (w : S) : G.Adj u w.1 ↔ w = nbrC u hu := by
    constructor
    · intro had
      exact Subtype.ext ((hu1_uniq u hu).choose_spec.2 w.1 ⟨w.2, had⟩)
    · rintro rfl
      exact (hu1_uniq u hu).choose_spec.1.2
  let fiber (i : Fin G.girth) : Finset V :=
    Finset.univ.filter fun u ↦ ∃ hu : u ∉ S, eC (nbrC u hu) = i
  let count (i : Fin G.girth) : ℕ := (fiber i).card
  have hsig : ∀ (i₁ i₂ : Fin G.girth) (h : i₁ = i₂) (x : fiber i₁) (y : fiber i₂),
      x.1 = y.1 →
      (⟨i₁, (fiber i₁).equivFin x⟩ : Σ w : Fin G.girth, Fin (count w)) =
        ⟨i₂, (fiber i₂).equivFin y⟩ := by
    rintro i₁ _ rfl x y hxy
    rw [Subtype.ext hxy]
  let eInv : (cycleGraph G.girth).attachPendants count ≃g G :=
    { toFun := fun
        | Sum.inl i => (eC.symm i).1
        | Sum.inr ⟨i, j⟩ => ((fiber i).equivFin.symm j).1
      invFun := fun v ↦
        if hv : v ∈ S then Sum.inl (eC ⟨v, hv⟩)
        else
          let i := eC (nbrC v hv)
          Sum.inr ⟨i, (fiber i).equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩⟩⟩
      left_inv := fun x ↦ by
        rcases x with i | ⟨i, j⟩
        · simp
        · let v := ((fiber i).equivFin.symm j).1
          have hv_mem : v ∈ fiber i := ((fiber i).equivFin.symm j).2
          obtain ⟨hv, heq⟩ := (Finset.mem_filter.mp hv_mem).2
          dsimp only [v] at hv heq ⊢
          simp only [hv, ↓reduceDIte]
          exact congrArg Sum.inr <|
            (hsig (eC (nbrC _ hv)) i heq _ ((fiber i).equivFin.symm j) rfl).trans
              (by simp)
      right_inv := fun v ↦ by
        by_cases hv : v ∈ S
        · simp [hv]
        · simp [hv]
      map_rel_iff' := fun {x y} ↦ by
        rcases x with a | ⟨i, j⟩ <;> rcases y with b | ⟨i', j'⟩
        · rw [attachPendants_adj_inl_inl]
          exact eC.symm.map_rel_iff
        · rw [attachPendants_adj_inl_inr]
          let v := ((fiber i').equivFin.symm j').1
          have hv_mem : v ∈ fiber i' := ((fiber i').equivFin.symm j').2
          obtain ⟨hv, heq⟩ := (Finset.mem_filter.mp hv_mem).2
          change G.Adj (eC.symm a).1 v ↔ a = i'
          rw [SimpleGraph.adj_comm, hnbrC v hv (eC.symm a)]
          constructor
          · intro ha
            rw [← heq, ← ha, eC.apply_symm_apply]
          · intro hai
            rw [hai, ← heq, eC.symm_apply_apply]
        · rw [attachPendants_adj_inr_inl]
          let v := ((fiber i).equivFin.symm j).1
          have hv_mem : v ∈ fiber i := ((fiber i).equivFin.symm j).2
          obtain ⟨hv, heq⟩ := (Finset.mem_filter.mp hv_mem).2
          change G.Adj v (eC.symm b).1 ↔ b = i
          rw [hnbrC v hv (eC.symm b)]
          constructor
          · intro hb
            rw [← heq, ← hb, eC.apply_symm_apply]
          · intro hbi
            rw [hbi, ← heq, eC.symm_apply_apply]
        · rw [attachPendants_adj_inr_inr]
          let u := ((fiber i).equivFin.symm j).1
          let v := ((fiber i').equivFin.symm j').1
          have hu_mem : u ∈ fiber i := ((fiber i).equivFin.symm j).2
          have hv_mem : v ∈ fiber i' := ((fiber i').equivFin.symm j').2
          obtain ⟨hu, _⟩ := (Finset.mem_filter.mp hu_mem).2
          obtain ⟨hv, _⟩ := (Finset.mem_filter.mp hv_mem).2
          exact iff_of_false (hu1_indep u v hu hv) not_false }
  rw [isCanonicalUnicyclic_def]
  exact ⟨G.girth, hg3, count, ⟨eInv.symm⟩⟩

/-- If `U₁ = {s₁}` with unique neighbor `w₀ ∈ S`, `U₂` is nonempty, and every `u ∈ U₂` has `s₁` as
its unique neighbor in `G`, then `(G, σ)` is `IsCycleJoinedToStar G σ G.girth bal`. -/
theorem cycleJoinedStar_of_center {V : Type*} [Finite V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hAcyc : ¬ G.IsAcyclic) {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hlen : c.length = G.girth) {s₁ w₀ : V} (hs₁S : s₁ ∉ {v : V | v ∈ c.support})
    (hw₀S : w₀ ∈ {v : V | v ∈ c.support})
    (hs₁_uniq : ∀ z ∈ {v : V | v ∈ c.support}, G.Adj s₁ z ↔ z = w₀)
    (hU1 : ∀ u : V, u ∉ {v : V | v ∈ c.support} →
      (∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w) → u = s₁)
    (hU2_ne : ∃ u : V, u ∉ {v : V | v ∈ c.support} ∧ ¬ ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w)
    (hU2_adj : ∀ u : V, u ∉ {v : V | v ∈ c.support} →
      (¬ ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w) → ∀ z : V, G.Adj u z ↔ z = s₁)
    (bal : Bool)
    (hbal : if bal then IsSignedBalanced (G.induce {v : V | v ∈ c.support})
        (induceSign σ {v : V | v ∈ c.support})
      else ¬ IsSignedBalanced (G.induce {v : V | v ∈ c.support})
        (induceSign σ {v : V | v ∈ c.support})) :
    IsCycleJoinedToStar G σ G.girth bal := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set V := {v : V | v ∈ c.support}
  have hg3 : 3 ≤ G.girth := three_le_girth hAcyc
  have : NeZero G.girth := ⟨by omega⟩
  obtain ⟨eC0⟩ := shortest_cycle_isCycleGraph hAcyc hc hlen
  let eC : G.induce S ≃g cycleGraph G.girth :=
    eC0.trans (cycleGraph_rotIso (-eC0 ⟨w₀, hw₀S⟩))
  have hw₀0 : eC ⟨w₀, hw₀S⟩ = 0 := by simp [eC]
  have hw₀_val : (eC.symm 0).1 = w₀ := by rw [← hw₀0, eC.symm_apply_apply]
  let U2Fin : Finset V := Finset.univ.filter fun u ↦ u ∉ S ∧ ¬ ∃ w ∈ S, G.Adj u w
  let k := U2Fin.card
  have hk1 : 1 ≤ k := Finset.card_pos.mpr <| by
    obtain ⟨u, huS, hno⟩ := hU2_ne
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS, hno⟩⟩
  have hs₁_notU2 : s₁ ∉ U2Fin := fun hm ↦
    (Finset.mem_filter.mp hm).2.2 ⟨w₀, hw₀S, (hs₁_uniq w₀ hw₀S).mpr rfl⟩
  have hs₁S' : s₁ ∉ S := hs₁S
  let eInv : cycleJoinedStarGraph G.girth k ≃g G :=
    { toFun := fun
        | Sum.inl i => (eC.symm i).1
        | Sum.inr (Sum.inl ()) => s₁
        | Sum.inr (Sum.inr j) => (U2Fin.equivFin.symm j).1
      invFun := fun v ↦
        if hv : v ∈ S then Sum.inl (eC ⟨v, hv⟩)
        else if hvs : v = s₁ then Sum.inr (Sum.inl ())
        else
          have hno : ¬ ∃ w ∈ S, G.Adj v w := fun hex ↦ hvs (hU1 v hv hex)
          Sum.inr (Sum.inr (U2Fin.equivFin ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hno⟩⟩))
      left_inv := fun x ↦ by
        rcases x with i | (⟨⟩ | j)
        · simp
        · dsimp only; simp only [hs₁S', ↓reduceDIte]
        · have hu_mem := (U2Fin.equivFin.symm j).2
          have huS : (U2Fin.equivFin.symm j).1 ∉ S := (Finset.mem_filter.mp hu_mem).2.1
          have hus : (U2Fin.equivFin.symm j).1 ≠ s₁ := fun heq ↦ hs₁_notU2 (heq ▸ hu_mem)
          dsimp only
          simp only [huS, hus, ↓reduceDIte]
          simp
      right_inv := fun v ↦ by
        by_cases hv : v ∈ S
        · simp [hv]
        · by_cases hvs : v = s₁
          · subst hvs; dsimp only; simp only [hv, ↓reduceDIte]
          · simp [hv, hvs]
      map_rel_iff' := fun {x y} ↦ by
        rcases x with a | (⟨⟩ | i) <;> rcases y with b | (⟨⟩ | j)
        · rw [cycleJoinedStarGraph_adj_inl_inl]
          exact eC.symm.map_rel_iff
        · rw [cycleJoinedStarGraph_adj_inl_center, SimpleGraph.adj_comm]
          change G.Adj s₁ (eC.symm a).1 ↔ a.1 = 0
          rw [hs₁_uniq _ (eC.symm a).2, ← hw₀_val]
          constructor
          · intro h
            have ha0 : a = 0 := eC.symm.injective (Subtype.ext h)
            simp [ha0]
          · intro ha0
            have ha0' : a = 0 := Fin.ext ha0
            rw [ha0']
        · rw [iff_false_intro (cycleJoinedStarGraph_adj_inl_leaf G.girth k a j), iff_false]
          let u := (U2Fin.equivFin.symm j).1
          have hu_mem : u ∈ U2Fin := (U2Fin.equivFin.symm j).2
          obtain ⟨huS, hno⟩ := (Finset.mem_filter.mp hu_mem).2
          intro had
          exact hno ⟨(eC.symm a).1, (eC.symm a).2, had.symm⟩
        · rw [cycleJoinedStarGraph_adj_center_inl]
          change G.Adj s₁ (eC.symm b).1 ↔ b.1 = 0
          rw [hs₁_uniq _ (eC.symm b).2, ← hw₀_val]
          constructor
          · intro h
            have hb0 : b = 0 := eC.symm.injective (Subtype.ext h)
            simp [hb0]
          · intro hb0
            have hb0' : b = 0 := Fin.ext hb0
            rw [hb0']
        · exact iff_of_false (G.loopless.irrefl s₁)
            ((cycleJoinedStarGraph G.girth k).loopless.irrefl _)
        · let u := (U2Fin.equivFin.symm j).1
          have hu_mem : u ∈ U2Fin := (U2Fin.equivFin.symm j).2
          obtain ⟨huS, hno⟩ := (Finset.mem_filter.mp hu_mem).2
          have hstar : (cycleJoinedStarGraph G.girth k).Adj (Sum.inr (Sum.inl ()))
              (Sum.inr (Sum.inr j)) := by
            simp [SimpleGraph.starGraph_adj]
          exact iff_of_true ((hU2_adj u huS hno s₁).mpr rfl).symm hstar
        · rw [iff_false_intro (cycleJoinedStarGraph_adj_leaf_inl G.girth k i b), iff_false]
          let u := (U2Fin.equivFin.symm i).1
          have hu_mem : u ∈ U2Fin := (U2Fin.equivFin.symm i).2
          obtain ⟨huS, hno⟩ := (Finset.mem_filter.mp hu_mem).2
          intro had
          exact hno ⟨(eC.symm b).1, (eC.symm b).2, had⟩
        · let u := (U2Fin.equivFin.symm i).1
          have hu_mem : u ∈ U2Fin := (U2Fin.equivFin.symm i).2
          obtain ⟨huS, hno⟩ := (Finset.mem_filter.mp hu_mem).2
          have hstar : (cycleJoinedStarGraph G.girth k).Adj (Sum.inr (Sum.inr i))
              (Sum.inr (Sum.inl ())) := by
            simp [SimpleGraph.starGraph_adj]
          exact iff_of_true ((hU2_adj u huS hno s₁).mpr rfl) hstar
        · let u := (U2Fin.equivFin.symm i).1
          let v := (U2Fin.equivFin.symm j).1
          have hu_mem : u ∈ U2Fin := (U2Fin.equivFin.symm i).2
          have hv_mem : v ∈ U2Fin := (U2Fin.equivFin.symm j).2
          obtain ⟨huS, hno⟩ := (Finset.mem_filter.mp hu_mem).2
          have hns : (cycleJoinedStarGraph G.girth k).Adj (Sum.inr (Sum.inr i))
              (Sum.inr (Sum.inr j)) ↔ False := by
            rw [cycleJoinedStarGraph_adj_inr_inr, starGraph_adj]
            simp
          rw [hns, iff_false]
          intro had
          have hvs : v = s₁ := (hU2_adj u huS hno v).mp had
          exact hs₁_notU2 (hvs ▸ hv_mem) }
  let e : G ≃g cycleJoinedStarGraph G.girth k := eInv.symm
  rw [isCycleJoinedToStar_def]
  refine ⟨hg3, k, hk1, e, ?_⟩
  let σC : Sym2 (Fin G.girth) → ℤˣ := fun ed ↦ σ (ed.map fun u ↦ e.symm (Sum.inl u))
  have hsw : IsSwitchingEquiv (cycleGraph G.girth) σC (G.induce S) (induceSign σ S) := by
    rw [isSwitchingEquiv_def]
    refine ⟨eC.symm, fun _ ↦ 1, fun u v huv ↦ ?_⟩
    simp only [induceSign_mk, one_mul, mul_one]
    rfl
  cases bal
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbal ⊢
    exact fun h ↦ hbal (hsw.isSignedBalanced_iff.mp h)
  · simp only [↓reduceIte] at hbal ⊢
    exact hsw.isSignedBalanced_iff.mpr hbal

private lemma cycle_five_of_path2 {V : Type*} {G : SimpleGraph V}
    {m₀ m₁ m₂ l₂ l₁ : V} (hm₀₁ : m₀ ≠ m₁) (hm₀₂ : m₀ ≠ m₂) (hm₀l₂ : m₀ ≠ l₂)
    (hm₀l₁ : m₀ ≠ l₁) (hm₁₂ : m₁ ≠ m₂) (hm₁l₂ : m₁ ≠ l₂) (hm₁l₁ : m₁ ≠ l₁)
    (hm₂l₂ : m₂ ≠ l₂) (hm₂l₁ : m₂ ≠ l₁) (hl₂l₁ : l₂ ≠ l₁)
    (h01 : G.Adj m₀ m₁) (h12 : G.Adj m₁ m₂) (h23 : G.Adj m₂ l₂)
    (h34 : G.Adj l₂ l₁) (h40 : G.Adj l₁ m₀) : G.girth ≤ 5 := by
  let c : G.Walk m₀ m₀ :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h40 Walk.nil))))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨{ edges_nodup := ?_ }, by simp [c], ?_⟩
    · simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true, Sym2.eq_iff]
      simp_all [Ne.symm]
    · simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
      simp_all [Ne.symm]
  simpa [c] using hc.girth_le_length

private lemma u2_same_u1_nbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hAcyc : ¬ G.IsAcyclic) (hg6 : 6 ≤ G.girth) (hrk : signedRank G σ = G.girth)
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = G.girth)
    [Fintype {v : V | v ∈ c.support}]
    (hrkS : signedRank (G.induce {v : V | v ∈ c.support})
      (induceSign σ {v : V | v ∈ c.support}) = G.girth - 2)
    (hu1_uniq : ∀ u ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∃! w : V, w ∈ {v : V | v ∈ c.support} ∧ G.Adj u w)
    (hu2_nbr : ∀ u ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ¬ ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∃ y ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w}, G.Adj u y)
    (hu1_indep : ∀ v ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∀ v₁ ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w}, ¬ G.Adj v v₁) :
    let S : Set V := {v : V | v ∈ c.support}
    let U₁ : Set V := {u : V | u ∉ S ∧ ∃ w ∈ S, G.Adj u w}
    let U₂ : Set V := {u : V | u ∉ S ∧ ¬ ∃ w ∈ S, G.Adj u w}
    ∀ m ∈ U₂, ∀ l ∈ U₂, ∀ y ∈ U₁, G.Adj m y ↔ G.Adj l y := by
  classical
  intro S U₁ U₂
  suffices himp : ∀ m ∈ U₂, ∀ l ∈ U₂, ∀ y ∈ U₁, m ≠ l → G.Adj m y → G.Adj l y from
    fun m hm l hl y hy ↦ by
      by_cases hml : m = l
      · rw [hml]
      · exact ⟨himp m hm l hl y hy hml, himp l hl m hm y hy (Ne.symm hml)⟩
  intro m₂ hm₂ l₂ hl₂ m₁ hm₁ hm₂l₂ hadj_m
  by_contra hnot_l
  obtain ⟨l₁, hl₁, hadj_l⟩ := hu2_nbr l₂ hl₂
  have hml1 : m₁ ≠ l₁ := fun h ↦ hnot_l (h ▸ hadj_l)
  have hm₁S : m₁ ∉ S := hm₁.1
  have hl₁S : l₁ ∉ S := hl₁.1
  have hm₂S : m₂ ∉ S := hm₂.1
  have hl₂S : l₂ ∉ S := hl₂.1
  have hm₂_notU1 : m₂ ∉ U₁ := fun h ↦ hm₂.2 h.2
  have hl₂_notU1 : l₂ ∉ U₁ := fun h ↦ hl₂.2 h.2
  have hm₁₂ : m₁ ≠ m₂ := fun h ↦ hm₂_notU1 (h ▸ hm₁)
  have hm₁l₂ : m₁ ≠ l₂ := fun h ↦ hl₂_notU1 (h ▸ hm₁)
  have hl₁m₂ : l₁ ≠ m₂ := fun h ↦ hm₂_notU1 (h ▸ hl₁)
  have hl₁₂ : l₁ ≠ l₂ := fun h ↦ hl₂_notU1 (h ▸ hl₁)
  let T : Set V := S ∪ {m₂, l₂, m₁, l₁}
  let _ : Fintype T := Fintype.ofFinite T
  by_cases hadj_22 : G.Adj m₂ l₂
  · have hno_m2l1 : ¬ G.Adj m₂ l₁ := fun had ↦ by
      have htri := cycle_of_path_concat_three (S := {m₂}) rfl rfl (by simp [hl₁m₂])
        (by simp [hm₂l₂.symm]) hl₁₂ had.symm hadj_22.symm hadj_l.symm
        (Walk.IsPath.nil : (Walk.nil : G.Walk m₂ m₂).IsPath) (by simp)
      rw [Walk.length_nil] at htri; omega
    obtain ⟨m₀, ⟨hm₀S, hm₁₀⟩, hm₀_uniq⟩ := hu1_uniq m₁ hm₁
    obtain ⟨l₀, ⟨hl₀S, hl₁₀⟩, hl₀_uniq⟩ := hu1_uniq l₁ hl₁
    have hm₀l₀ : m₀ ≠ l₀ := by
      intro heq; subst heq
      have hm₀m₁ : m₀ ≠ m₁ := fun h ↦ hm₁S (h ▸ hm₀S)
      have hm₀m₂ : m₀ ≠ m₂ := fun h ↦ hm₂S (h ▸ hm₀S)
      have hm₀l₂ : m₀ ≠ l₂ := fun h ↦ hl₂S (h ▸ hm₀S)
      have hm₀l₁ : m₀ ≠ l₁ := fun h ↦ hl₁S (h ▸ hm₀S)
      have h5 := cycle_five_of_path2 hm₀m₁ hm₀m₂ hm₀l₂ hm₀l₁ hm₁₂ hm₁l₂ hml1 hm₂l₂
        hl₁m₂.symm hl₁₂.symm hm₁₀.symm hadj_m.symm hadj_22 hadj_l hl₁₀
      omega
    let H := G.induce T
    have hH_conn : H.Connected := by
      obtain ⟨eC⟩ := shortest_cycle_isCycleGraph hAcyc hc hlen
      have hSC : (G.induce S).Connected := by
        rw [eC.connected_iff]
        obtain ⟨k, hk⟩ : ∃ k, G.girth = k + 1 := ⟨G.girth - 1, by omega⟩
        rw [hk]
        exact connected_cycleGraph_add_one
      have hreach_S : ∀ z ∈ S, ∀ hz : z ∈ T, H.Reachable ⟨m₀, Or.inl hm₀S⟩ ⟨z, hz⟩ := by
        intro z hzS hzT
        obtain ⟨p⟩ := hSC ⟨m₀, hm₀S⟩ ⟨z, hzS⟩
        let inc : G.induce S →g H :=
          { toFun := fun v ↦ ⟨v.1, Or.inl v.2⟩, map_rel' := @fun _ _ h ↦ h }
        exact ⟨p.map inc⟩
      have hm₀_m1 : H.Adj ⟨m₀, Or.inl hm₀S⟩ ⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ := hm₁₀.symm
      have hm1_m2 : H.Adj ⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ ⟨m₂, Or.inr (Or.inl rfl)⟩ :=
        hadj_m.symm
      have hm2_l2 : H.Adj ⟨m₂, Or.inr (Or.inl rfl)⟩ ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩ := hadj_22
      have hl2_l1 : H.Adj ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩
          ⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ := hadj_l
      have h0 : ∀ v : T, H.Reachable ⟨m₀, Or.inl hm₀S⟩ v := fun v ↦ by
        rcases v with ⟨z, hzS | rfl | rfl | rfl | rfl⟩
        · exact hreach_S z hzS _
        · exact (Adj.reachable hm₀_m1).trans (Adj.reachable hm1_m2)
        · exact ((Adj.reachable hm₀_m1).trans (Adj.reachable hm1_m2)).trans (Adj.reachable hm2_l2)
        · exact Adj.reachable hm₀_m1
        · exact (((Adj.reachable hm₀_m1).trans (Adj.reachable hm1_m2)).trans
            (Adj.reachable hm2_l2)).trans (Adj.reachable hl2_l1)
      exact { preconnected := fun u v ↦ (h0 u).symm.trans (h0 v), nonempty := ⟨⟨m₀, Or.inl hm₀S⟩⟩ }
    let eS4 : S ⊕ Fin 4 ≃ T :=
      { toFun := fun
          | Sum.inl z => ⟨z.1, Or.inl z.2⟩
          | Sum.inr 0 => ⟨m₂, Or.inr (Or.inl rfl)⟩
          | Sum.inr 1 => ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩
          | Sum.inr 2 => ⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          | Sum.inr 3 => ⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
        invFun := fun z ↦
          if hz : z.1 ∈ S then Sum.inl ⟨z.1, hz⟩
          else if z.1 = m₂ then Sum.inr 0
          else if z.1 = l₂ then Sum.inr 1
          else if z.1 = m₁ then Sum.inr 2
          else Sum.inr 3
        left_inv := fun x ↦ by
          rcases x with z | i
          · simp [z.2]
          · fin_cases i
            · simp [hm₂S]
            · simp [hl₂S, hm₂l₂.symm]
            · simp [hm₁S, hm₁₂, hm₁l₂]
            · simp [hl₁S, hl₁m₂, hl₁₂, hml1.symm]
        right_inv := fun z ↦ by
          rcases z with ⟨z₀, hzS | rfl | rfl | rfl | rfl⟩
          · simp [hzS]
          · simp [hm₂S]
          · simp [hl₂S, hm₂l₂.symm]
          · simp [hm₁S, hm₁₂, hm₁l₂]
          · simp [hl₁S, hl₁m₂, hl₁₂, hml1.symm] }
    obtain ⟨eC⟩ := shortest_cycle_isCycleGraph hAcyc hc hlen
    have hcardS : Fintype.card S = G.girth := by
      rw [Fintype.card_congr eC.toEquiv, Fintype.card_fin]
    have hcardT : Fintype.card T = G.girth + 4 := by
      rw [← Fintype.card_congr eS4, Fintype.card_sum, hcardS, Fintype.card_fin]
    have hdeg_S (z : S) : H.degree ⟨z.1, Or.inl z.2⟩ =
        2 + (if z.1 = m₀ then 1 else 0) + (if z.1 = l₀ then 1 else 0) := by
      have hcard_nf := Finset.card_filter_add_card_filter_not (fun w : T ↦ w.1 ∈ S)
        (s := H.neighborFinset ⟨z.1, Or.inl z.2⟩)
      rw [H.card_neighborFinset_eq_degree] at hcard_nf
      have hc1 : ((H.neighborFinset ⟨z.1, Or.inl z.2⟩).filter fun w : T ↦ w.1 ∈ S).card = 2 := by
        have hbij : ((H.neighborFinset ⟨z.1, Or.inl z.2⟩).filter fun w : T ↦ w.1 ∈ S).card =
            ((G.induce S).neighborFinset z).card := by
          refine Finset.card_bij (fun w hw ↦ ⟨w.1, (Finset.mem_filter.mp hw).2⟩)
            (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h))
            (fun w hw ↦ ⟨⟨w.1, Or.inl w.2⟩, Finset.mem_filter.mpr
              ⟨(H.mem_neighborFinset _ _).mpr (((G.induce S).mem_neighborFinset z w).mp hw),
                w.2⟩, rfl⟩)
          rw [SimpleGraph.mem_neighborFinset]
          exact (H.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw).1
        rw [hbij, (G.induce S).card_neighborFinset_eq_degree, ← eC.degree_eq z]
        suffices hdegC : ∀ {n : ℕ}, 3 ≤ n → ∀ v : Fin n, (cycleGraph n).degree v = 2 from
          hdegC (by omega) (eC z)
        intro n hn v
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        exact cycleGraph_degree_three_le
      let outSet : Finset T := Finset.univ.filter fun w : T ↦ w.1 ∉ S ∧ G.Adj z.1 w.1
      have hc2_eq :
          (H.neighborFinset ⟨z.1, Or.inl z.2⟩).filter (fun w : T ↦ ¬ w.1 ∈ S) = outSet := by
        ext w
        simp [H, outSet, SimpleGraph.mem_neighborFinset, and_comm]
      have hc2 : outSet.card = (if z.1 = m₀ then 1 else 0) + (if z.1 = l₀ then 1 else 0) := by
        have hsub' : outSet ⊆ {⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
            ⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩} := by
          intro w hw
          obtain ⟨hwS, had⟩ := (Finset.mem_filter.mp hw).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases w with ⟨w₀, hw₀S | hm2w | hl2w | hm1w | hl1w⟩
          · exact False.elim (hwS hw₀S)
          · exact False.elim (hm₂.2 ⟨z.1, z.2, hm2w ▸ had.symm⟩)
          · exact False.elim (hl₂.2 ⟨z.1, z.2, hl2w ▸ had.symm⟩)
          · exact Or.inl (Subtype.ext hm1w)
          · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hl1w))
        by_cases hzm : z.1 = m₀ <;> by_cases hzl : z.1 = l₀
        · exact False.elim (hm₀l₀ (hzm.symm.trans hzl))
        · subst hzm
          have heq : outSet = {⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩} := by
            ext w
            simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hwS, had⟩
              have hm := hsub' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, had⟩)
              rcases Finset.mem_insert.mp hm with h | h
              · exact h
              · rw [Finset.mem_singleton.mp h] at had
                exact False.elim (hzl (hl₀_uniq z.1 ⟨z.2, had.symm⟩))
            · rintro rfl; exact ⟨hm₁S, hm₁₀.symm⟩
          simp [heq, hzl]
        · subst hzl
          have heq : outSet = {⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩} := by
            ext w
            simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hwS, had⟩
              have hm := hsub' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, had⟩)
              rcases Finset.mem_insert.mp hm with h | h
              · rw [h] at had
                exact False.elim (hzm (hm₀_uniq z.1 ⟨z.2, had.symm⟩))
              · exact Finset.mem_singleton.mp h
            · rintro rfl; exact ⟨hl₁S, hl₁₀.symm⟩
          simp [heq, hzm]
        · have heq : outSet = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            obtain ⟨hwS, had⟩ := (Finset.mem_filter.mp hw).2
            have hm := hsub' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, had⟩)
            rcases Finset.mem_insert.mp hm with h | h
            · rw [h] at had; exact hzm (hm₀_uniq z.1 ⟨z.2, had.symm⟩)
            · rw [Finset.mem_singleton.mp h] at had; exact hzl (hl₀_uniq z.1 ⟨z.2, had.symm⟩)
          simp [heq, hzm, hzl]
      rw [hc1, hc2_eq, hc2] at hcard_nf
      omega
    have hdeg_m2 : H.degree ⟨m₂, Or.inr (Or.inl rfl)⟩ = 2 := by
      have hnf : H.neighborFinset ⟨m₂, Or.inr (Or.inl rfl)⟩ =
          {⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩} := by
        ext ⟨w, hw⟩
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hw with hwS | hw1 | hw2 | hw3 | hw4
        · exact iff_of_false (fun h ↦ hm₂.2 ⟨w, hwS, h⟩) (by
            rintro (h | h)
            · exact hm₁S (by have hv : w = m₁ := congrArg Subtype.val h; exact hv ▸ hwS)
            · exact hl₂S (by have hv : w = l₂ := congrArg Subtype.val h; exact hv ▸ hwS))
        · subst w; exact iff_of_false (G.loopless.irrefl m₂)
            (by rintro (h | h) <;> [exact hm₁₂ (congrArg Subtype.val h).symm;
              exact hm₂l₂ (congrArg Subtype.val h)])
        · subst w; exact iff_of_true hadj_22 (Or.inr rfl)
        · subst w; exact iff_of_true hadj_m (Or.inl rfl)
        · subst w; exact iff_of_false hno_m2l1
            (by rintro (h | h) <;> [exact hml1 (congrArg Subtype.val h).symm;
              exact hl₁₂ (congrArg Subtype.val h)])
      rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_pair]
      exact fun h ↦ hm₁l₂ (congrArg Subtype.val h)
    have hdeg_l2 : H.degree ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩ = 2 := by
      have hnf : H.neighborFinset ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩ =
          {⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩, ⟨m₂, Or.inr (Or.inl rfl)⟩} := by
        ext ⟨w, hw⟩
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hw with hwS | hw1 | hw2 | hw3 | hw4
        · exact iff_of_false (fun h ↦ hl₂.2 ⟨w, hwS, h⟩) (by
            rintro (h | h)
            · exact hl₁S (by have hv : w = l₁ := congrArg Subtype.val h; exact hv ▸ hwS)
            · exact hm₂S (by have hv : w = m₂ := congrArg Subtype.val h; exact hv ▸ hwS))
        · subst w; exact iff_of_true hadj_22.symm (Or.inr rfl)
        · subst w; exact iff_of_false (G.loopless.irrefl l₂)
            (by rintro (h | h) <;> [exact hl₁₂ (congrArg Subtype.val h).symm;
              exact hm₂l₂ (congrArg Subtype.val h).symm])
        · subst w; exact iff_of_false hnot_l
            (by rintro (h | h) <;> [exact hml1 (congrArg Subtype.val h);
              exact hm₁₂ (congrArg Subtype.val h)])
        · subst w; exact iff_of_true hadj_l (Or.inl rfl)
      rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_pair]
      exact fun h ↦ hl₁m₂ (congrArg Subtype.val h)
    have hdeg_m1 : H.degree ⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ = 2 := by
      have hnf : H.neighborFinset ⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ =
          {⟨m₀, Or.inl hm₀S⟩, ⟨m₂, Or.inr (Or.inl rfl)⟩} := by
        ext ⟨w, hw⟩
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hw with hwS | hw1 | hw2 | hw3 | hw4
        · constructor
          · intro had; exact Or.inl (Subtype.ext (hm₀_uniq w ⟨hwS, had⟩))
          · rintro (h | h)
            · have hv : w = m₀ := congrArg Subtype.val h; exact hv ▸ hm₁₀
            · exact absurd (by have hv : w = m₂ := congrArg Subtype.val h; exact hv ▸ hwS) hm₂S
        · subst w; exact iff_of_true hadj_m.symm (Or.inr rfl)
        · subst w; exact iff_of_false (fun h ↦ hnot_l h.symm)
            (by rintro (h | h) <;>
              [exact hl₂S (by have hv : l₂ = m₀ := congrArg Subtype.val h; exact hv ▸ hm₀S);
              exact hm₂l₂ (congrArg Subtype.val h).symm])
        · subst w; exact iff_of_false (G.loopless.irrefl m₁)
            (by rintro (h | h) <;>
              [exact hm₁S (by have hv : m₁ = m₀ := congrArg Subtype.val h; exact hv ▸ hm₀S);
              exact hm₁₂ (congrArg Subtype.val h)])
        · subst w; exact iff_of_false (hu1_indep m₁ hm₁ l₁ hl₁)
            (by rintro (h | h) <;>
              [exact hl₁S (by have hv : l₁ = m₀ := congrArg Subtype.val h; exact hv ▸ hm₀S);
              exact hl₁m₂ (congrArg Subtype.val h)])
      rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_pair]
      exact fun h ↦ hm₂S (by have hv : m₀ = m₂ := congrArg Subtype.val h; exact hv ▸ hm₀S)
    have hdeg_l1 : H.degree ⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ = 2 := by
      have hnf : H.neighborFinset ⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ =
          {⟨l₀, Or.inl hl₀S⟩, ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩} := by
        ext ⟨w, hw⟩
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hw with hwS | hw1 | hw2 | hw3 | hw4
        · constructor
          · intro had; exact Or.inl (Subtype.ext (hl₀_uniq w ⟨hwS, had⟩))
          · rintro (h | h)
            · have hv : w = l₀ := congrArg Subtype.val h; exact hv ▸ hl₁₀
            · exact absurd (by have hv : w = l₂ := congrArg Subtype.val h; exact hv ▸ hwS) hl₂S
        · subst w; exact iff_of_false (fun h ↦ hno_m2l1 h.symm)
            (by rintro (h | h) <;>
              [exact hm₂S (by have hv : m₂ = l₀ := congrArg Subtype.val h; exact hv ▸ hl₀S);
              exact hm₂l₂ (congrArg Subtype.val h)])
        · subst w; exact iff_of_true hadj_l.symm (Or.inr rfl)
        · subst w; exact iff_of_false (hu1_indep l₁ hl₁ m₁ hm₁)
            (by rintro (h | h) <;>
              [exact hm₁S (by have hv : m₁ = l₀ := congrArg Subtype.val h; exact hv ▸ hl₀S);
              exact hm₁l₂ (congrArg Subtype.val h)])
        · subst w; exact iff_of_false (G.loopless.irrefl l₁)
            (by rintro (h | h) <;>
              [exact hl₁S (by have hv : l₁ = l₀ := congrArg Subtype.val h; exact hv ▸ hl₀S);
              exact hl₁₂ (congrArg Subtype.val h)])
      rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_pair]
      exact fun h ↦ hl₂S (by have hv : l₀ = l₂ := congrArg Subtype.val h; exact hv ▸ hl₀S)
    have hpend : pendantCount H = 0 := by
      rw [pendantCount_eq_filter_isPendant, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨z, hz⟩ _
      rcases hz with hzS | hz1 | hz2 | hz3 | hz4
      · rw [SimpleGraph.isPendant_iff]
        have hd : H.degree ⟨z, Or.inl hzS⟩ =
            2 + (if z = m₀ then 1 else 0) + (if z = l₀ then 1 else 0) := by
          convert hdeg_S ⟨z, hzS⟩
        omega
      · subst z; rw [SimpleGraph.isPendant_iff]
        have hd : H.degree ⟨m₂, Or.inr (Or.inl rfl)⟩ = 2 := by convert hdeg_m2
        omega
      · subst z; rw [SimpleGraph.isPendant_iff]
        have hd : H.degree ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩ = 2 := by convert hdeg_l2
        omega
      · subst z; rw [SimpleGraph.isPendant_iff]
        have hd : H.degree ⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ = 2 := by convert hdeg_m1
        omega
      · subst z; rw [SimpleGraph.isPendant_iff]
        have hd : H.degree ⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ = 2 := by convert hdeg_l1
        omega
    have hsum_deg : ∑ v : T, H.degree v = 2 * G.girth + 10 := by
      rw [← eS4.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_four]
      have hSsum : ∑ z : S, H.degree (eS4 (Sum.inl z)) = 2 * G.girth + 2 := by
        have hs1 : ∑ z : S, (if z.1 = m₀ then 1 else 0) = 1 :=
          (Finset.sum_congr rfl fun z _ ↦ by simp [Subtype.ext_iff] :
            ∑ z : S, (if z.1 = m₀ then 1 else 0) =
              ∑ z : S, (if z = ⟨m₀, hm₀S⟩ then 1 else 0)).trans (by simp)
        have hs2 : ∑ z : S, (if z.1 = l₀ then 1 else 0) = 1 :=
          (Finset.sum_congr rfl fun z _ ↦ by simp [Subtype.ext_iff] :
            ∑ z : S, (if z.1 = l₀ then 1 else 0) =
              ∑ z : S, (if z = ⟨l₀, hl₀S⟩ then 1 else 0)).trans (by simp)
        calc ∑ z : S, H.degree (eS4 (Sum.inl z))
            = ∑ z : S, (2 + (if z.1 = m₀ then 1 else 0) + (if z.1 = l₀ then 1 else 0)) :=
              Finset.sum_congr rfl fun z _ ↦ hdeg_S z
          _ = (∑ _ : S, 2) + (∑ z : S, (if z.1 = m₀ then 1 else 0)) +
              (∑ z : S, (if z.1 = l₀ then 1 else 0)) := by
              simp only [Finset.sum_add_distrib]
          _ = 2 * G.girth + 2 := by
              rw [Finset.sum_const, Finset.card_univ, hcardS, smul_eq_mul, hs1, hs2]; ring
      change (∑ z : S, H.degree (eS4 (Sum.inl z))) +
        (H.degree ⟨m₂, Or.inr (Or.inl rfl)⟩ + H.degree ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩ +
          H.degree ⟨m₁, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ +
          H.degree ⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩) = 2 * G.girth + 10
      rw [hSsum, hdeg_m2, hdeg_l2, hdeg_m1, hdeg_l1]
    have hedges : Nat.card H.edgeSet = G.girth + 5 := by
      have hhs := H.sum_degrees_eq_twice_card_edges
      rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card] at hhs
      omega
    have hcyc : cyclomaticNum H = 2 := by
      let _ : Fintype H.edgeSet := Fintype.ofFinite _
      rw [cyclomaticNum_eq_cyclomaticNumber]
      have hcadd := hH_conn.cyclomaticNumber_add_card_verts
      rw [SimpleGraph.edgeFinset, Set.toFinset_card,
        Fintype.card_eq_nat_card (α := H.edgeSet), hcardT, hedges] at hcadd
      omega
    have hnull := signedNullity_le_three_of_bicyclic_no_pendants H (induceSign σ T)
      hH_conn (by omega) hpend hcyc
    have hrn := signedRank_add_signedNullity H (induceSign σ T)
    have hmono := lemma_2_8 G σ T
    dsimp only [H] at hnull hrn
    omega
  · let l₂T : T := ⟨l₂, Or.inr (Or.inr (Or.inl rfl))⟩
    let l₁T : T := ⟨l₁, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    have hl₂_uniq : ∀ w : T, (G.induce T).Adj l₂T w ↔ w = l₁T := fun w ↦ by
      rcases w with ⟨w₀, hw₀S | hw1 | hw2 | hw3 | hw4⟩
      · exact iff_of_false (fun h ↦ hl₂.2 ⟨w₀, hw₀S, h⟩) fun h ↦ by
          have heq : w₀ = l₁ := congrArg Subtype.val h
          exact hl₁S (heq ▸ hw₀S)
      · subst w₀; exact iff_of_false (fun h ↦ hadj_22 h.symm) fun h ↦
          hl₁m₂.symm (congrArg Subtype.val h)
      · subst w₀; exact iff_of_false (G.loopless.irrefl l₂) fun h ↦ hl₁₂ (congrArg (·.1) h).symm
      · subst w₀; exact iff_of_false hnot_l fun h ↦ hml1 (congrArg Subtype.val h)
      · subst w₀; exact ⟨fun _ ↦ rfl, fun _ ↦ hadj_l⟩
    let _ : Fintype ({l₂T, l₁T}ᶜ : Set T) := Fintype.ofFinite _
    have h23_l := lemma_2_3 (G.induce T) (induceSign σ T) hl₂_uniq
    let T' : Set V := S ∪ {m₂, m₁}
    let _ : Fintype T' := Fintype.ofFinite T'
    let eT' : ((G.induce T).induce ({l₂T, l₁T}ᶜ : Set T)) ≃g G.induce T' :=
      { toFun := fun z ↦ ⟨z.1.1, by
          rcases z.1.2 with hzS | hm2z | hl2z | hm1z | hl1z
          · exact Or.inl hzS
          · exact Or.inr (Or.inl hm2z)
          · exact False.elim (z.2 (Or.inl (Subtype.ext hl2z)))
          · exact Or.inr (Or.inr hm1z)
          · exact False.elim (z.2 (Or.inr (Subtype.ext hl1z)))⟩
        invFun := fun z ↦ ⟨⟨z.1, by
          rcases z.2 with hzS | hm2z | hm1z
          · exact Or.inl hzS
          · exact Or.inr (Or.inl hm2z)
          · exact Or.inr (Or.inr (Or.inr (Or.inl hm1z)))⟩, fun hmem ↦ by
          rcases hmem with h1 | h2
          · have heq : z.1 = l₂ := congrArg Subtype.val h1
            rcases z.2 with hzS | hm2z | hm1z
            · exact hl₂S (heq ▸ hzS)
            · exact hm₂l₂ (hm2z.symm.trans heq)
            · exact hm₁l₂ (hm1z.symm.trans heq)
          · have heq : z.1 = l₁ := congrArg Subtype.val h2
            rcases z.2 with hzS | hm2z | hm1z
            · exact hl₁S (heq ▸ hzS)
            · exact hl₁m₂ (heq.symm.trans hm2z)
            · exact hml1 (hm1z.symm.trans heq)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hisoT' : signedRank ((G.induce T).induce ({l₂T, l₁T}ᶜ : Set T))
        (induceSign (induceSign σ T) ({l₂T, l₁T}ᶜ : Set T)) =
        signedRank (G.induce T') (induceSign σ T') :=
      signedRank_eq_of_iso eT' fun _ _ _ ↦ by
        simp only [induceSign_mk]
        rfl
    let m₂T : T' := ⟨m₂, Or.inr (Or.inl rfl)⟩
    let m₁T : T' := ⟨m₁, Or.inr (Or.inr rfl)⟩
    have hm₂_uniq : ∀ w : T', (G.induce T').Adj m₂T w ↔ w = m₁T := fun w ↦ by
      rcases w with ⟨w₀, hw₀S | hw1 | hw2⟩
      · exact iff_of_false (fun h ↦ hm₂.2 ⟨w₀, hw₀S, h⟩) fun h ↦ by
          have heq : w₀ = m₁ := congrArg Subtype.val h
          exact hm₁S (heq ▸ hw₀S)
      · subst w₀; exact iff_of_false (G.loopless.irrefl m₂) fun h ↦ hm₁₂ (congrArg (·.1) h).symm
      · subst w₀; exact ⟨fun _ ↦ rfl, fun _ ↦ hadj_m⟩
    let _ : Fintype ({m₂T, m₁T}ᶜ : Set T') := Fintype.ofFinite _
    have h23_m := lemma_2_3 (G.induce T') (induceSign σ T') hm₂_uniq
    let eS : ((G.induce T').induce ({m₂T, m₁T}ᶜ : Set T')) ≃g G.induce S :=
      { toFun := fun z ↦ ⟨z.1.1, by
          rcases z.1.2 with hzS | hm2z | hm1z
          · exact hzS
          · exact False.elim (z.2 (Or.inl (Subtype.ext hm2z)))
          · exact False.elim (z.2 (Or.inr (Subtype.ext hm1z)))⟩
        invFun := fun z ↦ ⟨⟨z.1, Or.inl z.2⟩, fun hmem ↦ by
          rcases hmem with h1 | h2
          · have heq : z.1 = m₂ := congrArg Subtype.val h1
            exact hm₂S (heq ▸ z.2)
          · have heq : z.1 = m₁ := congrArg Subtype.val h2
            exact hm₁S (heq ▸ z.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hisoS : signedRank ((G.induce T').induce ({m₂T, m₁T}ᶜ : Set T'))
        (induceSign (induceSign σ T') ({m₂T, m₁T}ᶜ : Set T')) =
        signedRank (G.induce S) (induceSign σ S) :=
      signedRank_eq_of_iso eS fun _ _ _ ↦ by
        simp only [induceSign_mk]
        rfl
    have hmono := lemma_2_8 G σ T
    rw [h23_l, hisoT', h23_m, hisoS, hrkS] at hmono
    omega

/-- In the even-girth case (`6 ≤ g`, `r(G, σ) = g`, `r(G[C], σ) = g - 2`), if `|U₂| ≥ 2` then
`(G, σ)` is `IsCycleJoinedToStar G σ G.girth bal`. -/
theorem u2_nontrivial_structure {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hAcyc : ¬ G.IsAcyclic) (hg6 : 6 ≤ G.girth) (hEv : Even G.girth)
    (hrk : signedRank G σ = G.girth) {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hlen : c.length = G.girth)
    [Fintype {v : V | v ∈ c.support}]
    (hrkS : signedRank (G.induce {v : V | v ∈ c.support})
      (induceSign σ {v : V | v ∈ c.support}) = G.girth - 2)
    (hu1_uniq : ∀ u ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∃! w : V, w ∈ {v : V | v ∈ c.support} ∧ G.Adj u w)
    (hu2_nbr : ∀ u ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ¬ ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∃ y ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w}, G.Adj u y)
    (hu1_indep : ∀ v ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∀ v₁ ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w}, ¬ G.Adj v v₁)
    (hU2_nt : {u : V | u ∉ {v : V | v ∈ c.support} ∧
      ¬ ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w}.Nontrivial)
    (bal : Bool)
    (hbal : if bal then IsSignedBalanced (G.induce {v : V | v ∈ c.support})
        (induceSign σ {v : V | v ∈ c.support})
      else ¬ IsSignedBalanced (G.induce {v : V | v ∈ c.support})
        (induceSign σ {v : V | v ∈ c.support})) :
    IsCycleJoinedToStar G σ G.girth bal := by
  classical
  let S : Set V := {v : V | v ∈ c.support}
  let U₁ : Set V := {u : V | u ∉ S ∧ ∃ w ∈ S, G.Adj u w}
  let U₂ : Set V := {u : V | u ∉ S ∧ ¬ ∃ w ∈ S, G.Adj u w}
  have hsame := u2_same_u1_nbrs G σ hAcyc hg6 hrk hc hlen hrkS hu1_uniq hu2_nbr hu1_indep
  obtain ⟨m₀, hm₀, l₀, hl₀, hm₀l₀⟩ := hU2_nt
  obtain ⟨s₁, hs₁, hms⟩ := hu2_nbr m₀ hm₀
  have hAll_s1 : ∀ s ∈ U₂, G.Adj s s₁ := fun s hs ↦ (hsame m₀ hm₀ s hs s₁ hs₁).mp hms
  obtain ⟨w₀, ⟨hw₀S, hs₁w₀⟩, hs₁_uniq⟩ := hu1_uniq s₁ hs₁
  have hU1_eq : ∀ u : V, u ∉ S → (∃ w ∈ S, G.Adj u w) → u = s₁ := by
    intro o₁ ho₁S hex
    have ho₁ : o₁ ∈ U₁ := ⟨ho₁S, hex⟩
    by_contra hne
    have hno_m₀ : ¬ G.Adj m₀ o₁ := fun hm_adj ↦ by
      have hl_adj : G.Adj l₀ o₁ := (hsame m₀ hm₀ l₀ hl₀ o₁ ho₁).mp hm_adj
      have hl_s1 : G.Adj l₀ s₁ := hAll_s1 l₀ hl₀
      have hm₀l₀' : m₀ ≠ l₀ := hm₀l₀
      have hm₀s₁ : m₀ ≠ s₁ := hms.ne
      have hm₀o₁ : m₀ ≠ o₁ := hm_adj.ne
      have hl₀s₁ : l₀ ≠ s₁ := hl_s1.ne
      have hl₀o₁ : l₀ ≠ o₁ := hl_adj.ne
      have h4 := cycle_of_path_concat_four (S := ({s₁} : Set V)) rfl rfl
        (by simp [hm₀s₁]) (by simp [hl₀s₁]) (by simp [hne]) hm₀l₀' hm₀o₁.symm hl₀o₁.symm
        hms.symm hm_adj hl_adj.symm hl_s1 (Walk.IsPath.nil : (Walk.nil : G.Walk s₁ s₁).IsPath)
        (by simp)
      rw [Walk.length_nil] at h4; omega
    let T : Set V := S ∪ {m₀, s₁, o₁}
    let _ : Fintype T := Fintype.ofFinite T
    have hm₀S : m₀ ∉ S := hm₀.1
    have hs₁S : s₁ ∉ S := hs₁.1
    let m₀T : T := ⟨m₀, Or.inr (Or.inl rfl)⟩
    let s₁T : T := ⟨s₁, Or.inr (Or.inr (Or.inl rfl))⟩
    have hm₀_uniq : ∀ z : T, (G.induce T).Adj m₀T z ↔ z = s₁T := fun z ↦ by
      rcases z with ⟨z₀, hz₀S | hz1 | hz2 | hz3⟩
      · exact iff_of_false (fun h ↦ hm₀.2 ⟨z₀, hz₀S, h⟩) fun h ↦ by
          have heq : z₀ = s₁ := congrArg Subtype.val h
          exact hs₁S (heq ▸ hz₀S)
      · subst z₀
        exact iff_of_false (G.loopless.irrefl m₀) fun h ↦ hms.ne (congrArg Subtype.val h)
      · subst z₀
        exact ⟨fun _ ↦ rfl, fun _ ↦ hms⟩
      · subst z₀
        exact iff_of_false hno_m₀ fun h ↦ hne (congrArg Subtype.val h)
    let _ : Fintype ({m₀T, s₁T}ᶜ : Set T) := Fintype.ofFinite _
    have h23 := lemma_2_3 (G.induce T) (induceSign σ T) hm₀_uniq
    let _ : Fintype ({v : V | v ∈ c.support ∨ v = o₁}) := Fintype.ofFinite _
    let eS1 : ((G.induce T).induce ({m₀T, s₁T}ᶜ : Set T)) ≃g
        G.induce {v : V | v ∈ c.support ∨ v = o₁} :=
      { toFun := fun z ↦ ⟨z.1.1, by
          rcases z.1.2 with hzS | hm0z | hs1z | ho1z
          · exact Or.inl hzS
          · exact False.elim (z.2 (Or.inl (Subtype.ext hm0z)))
          · exact False.elim (z.2 (Or.inr (Subtype.ext hs1z)))
          · exact Or.inr ho1z⟩
        invFun := fun z ↦ ⟨⟨z.1, by
          rcases z.2 with hzS | ho1z
          · exact Or.inl hzS
          · exact Or.inr (Or.inr (Or.inr ho1z))⟩, fun hmem ↦ by
          rcases hmem with h1 | h2
          · have heq : z.1 = m₀ := congrArg Subtype.val h1
            rcases z.2 with hzS | ho1z
            · exact hm₀S (heq ▸ hzS)
            · exact hm₀.2 ((ho1z.symm.trans heq) ▸ ho₁.2)
          · have heq : z.1 = s₁ := congrArg Subtype.val h2
            rcases z.2 with hzS | ho1z
            · exact hs₁S (heq ▸ hzS)
            · exact hne (ho1z.symm.trans heq)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hisoS1 : signedRank ((G.induce T).induce ({m₀T, s₁T}ᶜ : Set T))
        (induceSign (induceSign σ T) ({m₀T, s₁T}ᶜ : Set T)) =
        signedRank (G.induce {v : V | v ∈ c.support ∨ v = o₁})
          (induceSign σ {v : V | v ∈ c.support ∨ v = o₁}) :=
      signedRank_eq_of_iso eS1 fun _ _ _ ↦ by
        simp only [induceSign_mk]
        rfl
    obtain ⟨w₁, ⟨hw₁S, ho₁w₁⟩, ho₁_uniq⟩ := hu1_uniq o₁ ho₁
    have hrS1 := signedRank_cycle_union_single_neighbor σ hAcyc hc hlen ho₁S hw₁S
      (fun z hz ↦ ⟨fun had ↦ ho₁_uniq z ⟨hz, had⟩, fun heq ↦ heq ▸ ho₁w₁⟩)
    have hnotOdd : ¬ Odd G.girth := Nat.not_odd_iff_even.mpr hEv
    simp only [hnotOdd, ↓reduceIte] at hrS1
    have hmono := lemma_2_8 G σ T
    rw [h23, hisoS1, hrS1] at hmono
    omega
  refine cycleJoinedStar_of_center G σ hAcyc hc hlen hs₁.1 hw₀S
    (fun z hz ↦ ⟨fun had ↦ hs₁_uniq z ⟨hz, had⟩, fun heq ↦ heq ▸ hs₁w₀⟩)
    hU1_eq ⟨m₀, hm₀⟩ (fun u huS hno z ↦ ⟨fun had ↦ ?_, fun heq ↦ heq ▸ hAll_s1 u ⟨huS, hno⟩⟩)
    bal hbal
  by_cases hzS : z ∈ S
  · exact False.elim (hno ⟨z, hzS, had⟩)
  · by_cases hex : ∃ w ∈ S, G.Adj z w
    · exact hU1_eq z hzS hex
    · have hzs1 : G.Adj z s₁ := hAll_s1 z ⟨hzS, hex⟩
      have hus1 : G.Adj u s₁ := hAll_s1 u ⟨huS, hno⟩
      have htri := cycle_of_path_concat_three (S := ({s₁} : Set V)) rfl rfl
        (by simp [hus1.ne]) (by simp [hzs1.ne]) had.ne hus1 hzs1 had
        (Walk.IsPath.nil : (Walk.nil : G.Walk s₁ s₁).IsPath) (by simp)
      rw [Walk.length_nil] at htri; omega

end CanonicalAndStarJoin

end Papers.arxiv_2109_02830

