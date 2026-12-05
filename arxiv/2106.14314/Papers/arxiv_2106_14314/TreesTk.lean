module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.TreesExteriorMajor

/-!
# The $\mathbb{T}_k$ Family of Trees (Section 5.1)

Formalizes Section 5.1 (``) of Tillquist, Frongillo, and Lladser
(`arXiv:2106.14314v1`): pruning steps (`tkPruneStep`, `tkDistPruneStep`), the recursive tree
family $\mathbb{T}_k$ (`IsInTkFamily`), connected induced subtree projections (`exists_gate_proj`),
and Lemma 5.1 (`truncatedMetricDim_tk_succ`, `truncatedMetricDim_of_isInTkFamily`, and
`truncatedMetricDim_of_isInTkFamily_distPrune`).

## Source correspondence
* `arxiv.tex` (`arXiv:2106.14314v1`), Section 5.1,
  ``.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

section PruningDefs
variable {V : Type*}

/-- Remaining vertex set after one pruning step removing all vertices uniquely resolved in
$k$-truncated distance by `R`. -/
def tkPruneStep (G : SimpleGraph V) (k : ℕ) (R : Finset V) : Set V :=
  {v : V | ∃ u : V, u ≠ v ∧ ∀ r ∈ R, truncatedDist G k v r = truncatedDist G k u r}

/-- Definitional expansion of `tkPruneStep`. -/
theorem tkPruneStep_def (G : SimpleGraph V) (k : ℕ) (R : Finset V) :
    tkPruneStep G k R =
      {v : V | ∃ u : V, u ≠ v ∧ ∀ r ∈ R, truncatedDist G k v r = truncatedDist G k u r} := by rfl

/-- Membership characterization for `tkPruneStep`. -/
@[simp] theorem mem_tkPruneStep_iff {G : SimpleGraph V} {k : ℕ} {R : Finset V} {v : V} :
    v ∈ tkPruneStep G k R ↔
      ∃ u : V, u ≠ v ∧ ∀ r ∈ R, truncatedDist G k v r = truncatedDist G k u r := by rfl

/-- Vertices at $k$-truncated distance `k + 1` from every vertex in `R`. -/
def tkDistPruneStep (G : SimpleGraph V) (k : ℕ) (R : Finset V) : Set V :=
  {v : V | ∀ r ∈ R, truncatedDist G k v r = k + 1}

/-- Definitional expansion of `tkDistPruneStep`. -/
theorem tkDistPruneStep_def (G : SimpleGraph V) (k : ℕ) (R : Finset V) :
    tkDistPruneStep G k R = {v : V | ∀ r ∈ R, truncatedDist G k v r = k + 1} := by rfl

/-- Membership characterization for `tkDistPruneStep`. -/
@[simp] theorem mem_tkDistPruneStep_iff {G : SimpleGraph V} {k : ℕ} {R : Finset V} {v : V} :
    v ∈ tkDistPruneStep G k R ↔ ∀ r ∈ R, truncatedDist G k v r = k + 1 := by rfl

/-- On a connected graph, no element of `R` belongs to `tkPruneStep G k R`. -/
theorem not_mem_tkPruneStep_of_mem {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ}
    {R : Finset V} {r : V} (hr : r ∈ R) : r ∉ tkPruneStep G k R := by
  rintro ⟨u, huv, heq⟩; have h0 := heq r hr
  rw [truncatedDist_self, eq_comm, truncatedDist_eq_zero_iff hconn] at h0; exact huv h0

/-- On any graph, no element of `R` belongs to `tkDistPruneStep G k R`. -/
theorem not_mem_tkDistPruneStep_of_mem {G : SimpleGraph V} {k : ℕ} {R : Finset V} {r : V}
    (hr : r ∈ R) : r ∉ tkDistPruneStep G k R := fun h ↦ by
  have := h r hr; rw [truncatedDist_self] at this; omega

/-- When every vertex is either uniquely resolved by `R` or in `tkDistPruneStep G k R`,
`tkPruneStep G k R ⊆ tkDistPruneStep G k R`. -/
theorem tkPruneStep_subset_tkDistPruneStep {G : SimpleGraph V} {k : ℕ} {R : Finset V}
    (h3 : ∀ v : V, (∀ u : V, u ≠ v → ∃ r ∈ R, truncatedDist G k v r ≠ truncatedDist G k u r) ∨
      (∀ r ∈ R, truncatedDist G k v r = k + 1)) :
    tkPruneStep G k R ⊆ tkDistPruneStep G k R := by
  intro v hv; rcases h3 v with huniq | hconst
  · obtain ⟨u, huv, heq⟩ := mem_tkPruneStep_iff.mp hv
    obtain ⟨r, hr, hne⟩ := huniq u huv; exact absurd (heq r hr) hne
  · exact mem_tkDistPruneStep_iff.mpr hconst

/-- When `tkDistPruneStep G k R` is nontrivial (`|tkDistPruneStep| ≥ 2`),
`tkDistPruneStep G k R ⊆ tkPruneStep G k R`. -/
theorem tkDistPruneStep_subset_tkPruneStep {G : SimpleGraph V} {k : ℕ} {R : Finset V}
    (hnt : (tkDistPruneStep G k R).Nontrivial) :
    tkDistPruneStep G k R ⊆ tkPruneStep G k R := by
  intro v hv; obtain ⟨u, hu, huv⟩ := hnt.exists_ne v
  exact mem_tkPruneStep_iff.mpr ⟨u, huv, fun r hr ↦ (hv r hr).trans (hu r hr).symm⟩

/-- Graph isomorphisms map `tkPruneStep G k R` onto `tkPruneStep H k (R.map e)`. -/
theorem image_tkPruneStep_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (R : Finset V) :
    ⇑e '' tkPruneStep G k R = tkPruneStep H k (R.map e.toEquiv.toEmbedding) := by
  ext y; simp only [Set.mem_image, mem_tkPruneStep_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, ⟨u, hux, heq⟩, rfl⟩
    refine ⟨e u, e.injective.ne hux, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (iso_truncatedDist_map e k x r).trans
      ((heq r hr).trans (iso_truncatedDist_map e k u r).symm)
  · rintro ⟨w, hwy, heq⟩
    refine ⟨e.symm y, ⟨e.symm w, e.symm.injective.ne hwy, fun r hr ↦ ?_⟩, e.apply_symm_apply y⟩
    have h1 : truncatedDist H k (e (e.symm y)) (e r) = truncatedDist H k (e (e.symm w)) (e r) := by
      simpa only [e.apply_symm_apply] using heq (e r) ⟨r, hr, rfl⟩
    rwa [iso_truncatedDist_map e, iso_truncatedDist_map e] at h1

end PruningDefs

section TkFamily
universe u

private noncomputable def isInTkFamilyAux (k : ℕ) :
    ℕ → ∀ {V : Type u} [Finite V], SimpleGraph V → Prop
  | 0, V, _, _ => IsEmpty V
  | n + 1, V, _, T =>
    IsEmpty V ∨
      T.IsTree ∧
      (∀ v : V, (T.neighborSet v).ncard ≠ 2) ∧
      (∀ R : Finset V, IsMinResolving T R →
        ∀ v : V, (∀ u : V, u ≠ v → ∃ r ∈ R, truncatedDist T k v r ≠ truncatedDist T k u r) ∨
          (∀ r ∈ R, truncatedDist T k v r = k + 1)) ∧
      (∀ R : Finset V, IsMinResolving T R →
        isInTkFamilyAux k n (T.induce (tkPruneStep T k R)))

private lemma card_subtype_lt_of_not_mem {V : Type*} [Finite V] {S : Set V} {r : V} (hr : r ∉ S) :
    Nat.card S < Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_subtype_lt hr

private lemma card_tkPruneStep_lt {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} {R : Finset V} (hR : IsMinResolving T R) :
    Nat.card (tkPruneStep T k R) < Nat.card V := by
  obtain ⟨r, hr⟩ := ((isMinResolving_def T R).mp hR).1
  exact card_subtype_lt_of_not_mem (not_mem_tkPruneStep_of_mem hT.connected (k := k) hr)

private lemma isInTkFamilyAux_mono_eq (k : ℕ) :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] (T : SimpleGraph V),
      Nat.card V ≤ n → (isInTkFamilyAux k n T ↔ isInTkFamilyAux k (Nat.card V) T) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hn; rcases eq_or_lt_of_le hn with heq | hlt; · rw [heq]
    rcases n with _ | n; · omega
    rcases Nat.eq_zero_or_pos (Nat.card V) with h0 | hpos
    · have he : IsEmpty V := not_nonempty_iff.mp fun _ ↦ (Nat.card_pos (α := V)).ne' h0
      rw [h0]; simp [isInTkFamilyAux, he]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'; rw [hm]
      by_cases hT : T.IsTree
      · simp only [isInTkFamilyAux]
        refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
          (forall₂_congr fun R hR ↦ ?_))))
        have := card_tkPruneStep_lt (k := k) hT hR
        exact (ih n (by omega) _ (by omega)).trans (ih m (by omega) _ (by omega)).symm
      · simp [isInTkFamilyAux, hT]

/-- Recursive definition of the family $\mathbb{T}_k$ from Section 5.1: either empty, or a
connected tree without degree-`2` vertices satisfying conditions `(3)` and `(4)`. -/
noncomputable def IsInTkFamily {V : Type u} [Finite V] (T : SimpleGraph V) (k : ℕ) : Prop :=
  isInTkFamilyAux k (Nat.card V) T

/-- Unfolding characterization of `IsInTkFamily`. -/
theorem isInTkFamily_iff {V : Type u} [Finite V] (T : SimpleGraph V) (k : ℕ) :
    IsInTkFamily T k ↔ IsEmpty V ∨ T.IsTree ∧
      (∀ v : V, (T.neighborSet v).ncard ≠ 2) ∧
      (∀ R : Finset V, IsMinResolving T R →
        ∀ v : V, (∀ u : V, u ≠ v → ∃ r ∈ R, truncatedDist T k v r ≠ truncatedDist T k u r) ∨
          (∀ r ∈ R, truncatedDist T k v r = k + 1)) ∧
      (∀ R : Finset V, IsMinResolving T R → IsInTkFamily (T.induce (tkPruneStep T k R)) k) := by
  rcases isEmpty_or_nonempty V with he | _
  · simp [IsInTkFamily, isInTkFamilyAux, he]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := V)).ne'
    simp only [IsInTkFamily, hm, isInTkFamilyAux]
    by_cases hT : T.IsTree
    · refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (forall₂_congr fun R hR ↦ ?_))))
      exact isInTkFamilyAux_mono_eq k m (T.induce (tkPruneStep T k R))
        (by have := card_tkPruneStep_lt (k := k) hT hR; omega)
    · simp [hT]

/-- Every empty graph belongs to `IsInTkFamily`. -/
theorem isInTkFamily_empty {V : Type u} [Finite V] [IsEmpty V] (T : SimpleGraph V) (k : ℕ) :
    IsInTkFamily T k := (isInTkFamily_iff T k).mpr (.inl inferInstance)

/-- Every 1-vertex graph belongs to `IsInTkFamily`. -/
theorem isInTkFamily_subsingleton {V : Type u} [Finite V] [Nonempty V] [Subsingleton V]
    (T : SimpleGraph V) (k : ℕ) : IsInTkFamily T k := by
  rw [isInTkFamily_iff]; right
  have hT : T.IsTree := ⟨⟨fun u v ↦ ⟨by rw [Subsingleton.elim u v]⟩⟩, fun _ p hp ↦ by
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons h _ => exact absurd (Subsingleton.elim _ _) h.ne⟩
  refine ⟨hT, fun v ↦ ?_, fun R _ v ↦ .inl fun u huv ↦ absurd (Subsingleton.elim u v) huv,
    fun R _ ↦ ?_⟩
  · have : T.neighborSet v = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hw.ne (Subsingleton.elim v w)
    rw [this, Set.ncard_empty]; omega
  · have : IsEmpty (tkPruneStep T k R) := ⟨fun ⟨_, u, huv, _⟩ ↦ huv (Subsingleton.elim _ _)⟩
    exact isInTkFamily_empty _ k

private def isoInduce {V : Type u} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} {S' : Set W} (hS : ⇑e '' S = S') :
    G.induce S ≃g H.induce S' where
  toFun x := ⟨e x.1, hS ▸ Set.mem_image_of_mem e x.2⟩
  invFun y := ⟨e.symm y.1, by
    rcases (hS.symm ▸ y.2 : y.1 ∈ ⇑e '' S) with ⟨x, hx, hxy⟩; rwa [← hxy, e.symm_apply_apply]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff

private lemma ncard_neighborSet_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) (a : A) : (GB.neighborSet (f a)).ncard = (GA.neighborSet a).ncard := by
  have h1 : f '' GA.neighborSet a = GB.neighborSet (f a) := Set.ext fun y ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ f.map_rel_iff.mpr hx,
      fun hy ↦ ⟨f.symm y, f.map_rel_iff.mp (by simpa using hy), f.apply_symm_apply y⟩⟩
  rw [← h1, Set.ncard_image_of_injective _ f.injective]

private lemma hc3_iso_imp {A : Type u} {B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) (k : ℕ)
    (hf : ∀ R' : Finset B, IsMinResolving GB R' → ∀ w : B,
      (∀ u' : B, u' ≠ w → ∃ r' ∈ R', truncatedDist GB k w r' ≠ truncatedDist GB k u' r') ∨
        (∀ r' ∈ R', truncatedDist GB k w r' = k + 1)) :
    ∀ R : Finset A, IsMinResolving GA R → ∀ v : A,
      (∀ u : A, u ≠ v → ∃ r ∈ R, truncatedDist GA k v r ≠ truncatedDist GA k u r) ∨
        (∀ r ∈ R, truncatedDist GA k v r = k + 1) := by
  intro R hR v
  rcases hf _ ((isMinResolving_iso_iff f R).mpr hR) (f v) with hu | hc
  · refine .inl fun u huv ↦ ?_
    obtain ⟨r', hr', hne⟩ := hu (f u) (f.injective.ne huv)
    rcases Finset.mem_map.mp hr' with ⟨r, hr, rfl⟩
    exact ⟨r, hr, by simpa [iso_truncatedDist_map f] using hne⟩
  · exact .inr fun r hr ↦ by
      simpa [iso_truncatedDist_map f] using hc (f r) (Finset.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Graph isomorphisms preserve `IsInTkFamily`. -/
theorem isInTkFamily_iso {V : Type u} {W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) : IsInTkFamily H k ↔ IsInTkFamily G k := by
  suffices h : ∀ n : ℕ, ∀ {V' : Type u} {W' : Type _} [Finite V'] [Finite W']
      (G' : SimpleGraph V') (H' : SimpleGraph W'), Nat.card V' = n → (G' ≃g H') →
      (IsInTkFamily H' k ↔ IsInTkFamily G' k) from h (Nat.card V) G H rfl e
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V' W' _ _ G' H' hcard e'
    rw [isInTkFamily_iff, isInTkFamily_iff]
    have hiso : IsEmpty W' ↔ IsEmpty V' := e'.toEquiv.isEmpty_congr.symm
    have htree : H'.IsTree ↔ G'.IsTree := e'.symm.isTree_iff
    have hdeg_iff : (∀ w : W', (H'.neighborSet w).ncard ≠ 2) ↔
        (∀ v : V', (G'.neighborSet v).ncard ≠ 2) :=
      ⟨fun hw v ↦ ncard_neighborSet_iso e' v ▸ hw (e' v),
        fun hv w ↦ ncard_neighborSet_iso e'.symm w ▸ hv (e'.symm w)⟩
    constructor
    · rintro (he | ⟨hT, hdeg, hc3, hc4⟩)
      · exact .inl (hiso.mp he)
      · have hTG := htree.mp hT
        refine .inr ⟨hTG, hdeg_iff.mp hdeg, hc3_iso_imp e' k hc3, fun R hR ↦ ?_⟩
        exact (ih _ (hcard ▸ card_tkPruneStep_lt hTG hR) _ _ rfl
          (isoInduce e' (image_tkPruneStep_iso e' k R))).mp
          (hc4 _ ((isMinResolving_iso_iff e' R).mpr hR))
    · rintro (he | ⟨hT, hdeg, hc3, hc4⟩)
      · exact .inl (hiso.mpr he)
      · refine .inr ⟨htree.mpr hT, hdeg_iff.mpr hdeg, hc3_iso_imp e'.symm k hc3, fun R' hR' ↦ ?_⟩
        have hR := (isMinResolving_iso_iff e'.symm R').mpr hR'
        exact (ih _ (hcard ▸ card_tkPruneStep_lt hT hR) _ _ rfl
          (isoInduce e'.symm (image_tkPruneStep_iso e'.symm k R')).symm).mpr (hc4 _ hR)

end TkFamily

section InduceSubtree
variable {V : Type*}

/-- Any connected induced subgraph of a tree is a tree. -/
theorem isTree_induce_of_connected {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hconn : (T.induce S).Connected) : (T.induce S).IsTree :=
  ⟨hconn, hT.isAcyclic.comap (Embedding.induce (G := T) S).toHom
    (Embedding.induce (G := T) S).injective⟩

/-- On a connected induced subtree `T.induce S`, the unique path between `x, y : S` in `T` stays
inside `S`. -/
theorem mem_of_mem_uniquePath_induce {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hconn : (T.induce S).Connected) {x y : S} {w : V}
    (hw : w ∈ (hT.uniquePath x.1 y.1).support) : w ∈ S := by
  have hTS := isTree_induce_of_connected hT hconn
  let q := (hTS.uniquePath x y).map (Embedding.induce (G := T) S).toHom
  have hq : q.IsPath := (hTS.uniquePath_isPath x y).map (Embedding.induce (G := T) S).injective
  have hsupp : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ by
    dsimp only [q] at hz
    rw [Walk.support_map, List.mem_map] at hz; rcases hz with ⟨a, _, rfl⟩; exact a.2
  exact hsupp w ((hT.uniquePath_eq_of_isPath hq).symm ▸ hw)

/-- On a connected induced subtree `T.induce S`, graph distance equals ambient tree distance. -/
theorem dist_induce_eq_of_connected {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hconn : (T.induce S).Connected) (x y : S) : (T.induce S).dist x y = T.dist x.1 y.1 := by
  have hTS := isTree_induce_of_connected hT hconn
  let q : T.Walk x.1 y.1 := (hTS.uniquePath x y).map (Embedding.induce (G := T) S).toHom
  have hq : q.IsPath := (hTS.uniquePath_isPath x y).map (Embedding.induce (G := T) S).injective
  have hq_eq : hT.uniquePath x.1 y.1 = q := (hT.uniquePath_eq_of_isPath hq).symm
  have hq_len : q.length = (hTS.uniquePath x y).length := Walk.length_map _ _
  rw [← hTS.uniquePath_length_eq_dist x y, ← hT.uniquePath_length_eq_dist x.1 y.1,
    hq_eq, hq_len]

/-- On a connected induced subtree `T.induce S`, `k`-truncated distance equals ambient
`k`-truncated distance. -/
theorem truncatedDist_induce_eq_of_connected {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hconn : (T.induce S).Connected) (k : ℕ) (x y : S) :
    truncatedDist (T.induce S) k x y = truncatedDist T k x.1 y.1 := by
  rw [truncatedDist_def, truncatedDist_def, dist_induce_eq_of_connected hT hconn x y]

/-- Gate projection onto a connected induced subtree `S`: every vertex `t` projects to a closest
vertex `π t ∈ S` such that `T.dist t y.1 = T.dist t (π t).1 + T.dist (π t).1 y.1` for all
`y : S`. -/
theorem exists_gate_proj [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hconn : (T.induce S).Connected) :
    ∃ π : V → S, (∀ x : S, π x.1 = x) ∧
      ∀ t : V, ∀ y : S, T.dist t y.1 = T.dist t (π t).1 + T.dist (π t).1 y.1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨s₀, hs₀⟩ := hconn.nonempty
  let Sfin : Finset V := Finset.univ.filter (· ∈ S)
  have hmem : ∀ {x}, x ∈ S → x ∈ Sfin := fun hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  let w : V → V := fun t ↦ (Finset.exists_min_image Sfin (T.dist t) ⟨s₀, hmem hs₀⟩).choose
  have hw_spec : ∀ t, w t ∈ Sfin ∧ ∀ x' ∈ Sfin, T.dist t (w t) ≤ T.dist t x' :=
    fun t ↦ (Finset.exists_min_image Sfin (T.dist t) ⟨s₀, hmem hs₀⟩).choose_spec
  refine ⟨fun t ↦ ⟨w t, (Finset.mem_filter.mp (hw_spec t).1).2⟩, fun x ↦ Subtype.ext ?_,
    fun t y ↦ ?_⟩
  · have hle : T.dist x.1 (w x.1) ≤ T.dist x.1 x.1 := (hw_spec x.1).2 x.1 (hmem x.2)
    rw [T.dist_self] at hle
    exact (hT.connected.dist_eq_zero_iff.mp (Nat.le_zero.mp hle)).symm
  · let z : S := ⟨w t, (Finset.mem_filter.mp (hw_spec t).1).2⟩
    change T.dist t y.1 = T.dist t z.1 + T.dist z.1 y.1
    by_cases hzy : z = y; · subst hzy; simp
    by_cases htz : t = z.1; · rw [htz, T.dist_self, zero_add]
    let inter : Finset V := Finset.univ.filter fun u ↦
      u ∈ (hT.uniquePath t z.1).support ∧ u ∈ (hT.uniquePath t y.1).support
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image inter (T.dist t)
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hT.uniquePath t z.1).start_mem_support, (hT.uniquePath t y.1).start_mem_support⟩⟩
    obtain ⟨hmz, hmy⟩ := (Finset.mem_filter.mp hm_mem).2
    have hdmz := hT.dist_add_dist_eq_of_mem_uniquePath_support hmz
    have hdmy := hT.dist_add_dist_eq_of_mem_uniquePath_support hmy
    have hm_eq_z : m = z.1 := by
      by_cases hmz_eq : m = z.1; · exact hmz_eq
      by_cases hmy_eq : m = y.1
      · have hle : T.dist t z.1 ≤ T.dist t y.1 := (hw_spec t).2 y.1 (hmem y.2)
        rw [← hmy_eq] at hle; have := hT.connected.pos_dist_of_ne hmz_eq; omega
      obtain ⟨c1, ⟨hmc1, hzc1⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
        (o := m) (u := m) (v := z.1)).mp ⟨hT.isAncestor_root m z.1, fun h ↦ hmz_eq h.symm⟩
      obtain ⟨c2, ⟨hmc2, hyc2⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
        (o := m) (u := m) (v := y.1)).mp ⟨hT.isAncestor_root m y.1, fun h ↦ hmy_eq h.symm⟩
      have hc12 : c1 ≠ c2 := fun heq ↦ by
        subst heq
        have hc1_tz : c1 ∈ (hT.uniquePath t z.1).support := by
          rw [← hT.uniquePath_append_of_mem_support hmz, Walk.mem_support_append_iff]
          exact .inr hzc1
        have hc1_ty : c1 ∈ (hT.uniquePath t y.1).support := by
          rw [← hT.uniquePath_append_of_mem_support hmy, Walk.mem_support_append_iff]
          exact .inr hyc2
        have hle := hm_max c1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1_tz, hc1_ty⟩)
        have := hT.dist_add_dist_eq_of_mem_uniquePath_support hc1_tz
        have hd_mc1 := hT.isAncestor_iff_dist_add_dist_eq.mp hzc1
        rw [dist_eq_one_iff_adj.mpr hmc1.adj] at hd_mc1; omega
      have hdm_zy : T.dist z.1 y.1 = T.dist z.1 m + T.dist m y.1 := by
        have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hzc1
        have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hyc2
        rw [dist_eq_one_iff_adj.mpr hmc1.adj] at h1; rw [dist_eq_one_iff_adj.mpr hmc2.adj] at h2
        have h3 := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hmc1.adj hmc2.adj hc12
          ((hT.bridgeReachSet_eq_sector hmc1.adj).symm ▸ hzc1)
          ((hT.bridgeReachSet_eq_sector hmc2.adj).symm ▸ hyc2)
        rw [T.dist_comm (u := z.1) (v := c1)] at h3; rw [T.dist_comm (u := z.1) (v := m)]; omega
      have hmS : m ∈ S := mem_of_mem_uniquePath_induce hT hconn
        (by rw [← hT.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq]; exact hdm_zy.symm)
      have hle : T.dist t z.1 ≤ T.dist t m := (hw_spec t).2 m (hmem hmS)
      have := hT.connected.pos_dist_of_ne hmz_eq; omega
    rw [← hm_eq_z]; exact hdmy.symm

end InduceSubtree

section OneStepLemma
variable {V : Type*}

/-- If `tkPruneStep G k R` is nonempty, it is nontrivial (`2 ≤ Nat.card`). -/
theorem nontrivial_tkPruneStep {G : SimpleGraph V} {k : ℕ} {R : Finset V}
    (hne : (tkPruneStep G k R).Nonempty) : (tkPruneStep G k R).Nontrivial := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨u, huv, heq⟩ := mem_tkPruneStep_iff.mp hv
  exact ⟨v, hv, u, mem_tkPruneStep_iff.mpr ⟨v, huv.symm, fun r hr ↦ (heq r hr).symm⟩, huv.symm⟩

/-- **One-step Lemma 5.1**: for $k \ge 1$, $T \in \mathbb{T}_k$, and any minimal non-truncated
resolving set $R$ of $T$, pruning `S := tkPruneStep T k R` leaves either the empty set (in which
case $\beta_k(T) = |R|$) or a tree on at least `2` vertices satisfying
$\beta_k(T) = |R| + \beta_k(T[S])$. -/
theorem truncatedMetricDim_tk_succ [Finite V] {T : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hTk : IsInTkFamily T k) {R : Finset V} (hR : IsMinResolving T R) :
    (tkPruneStep T k R = ∅ → truncatedMetricDim T k = R.card) ∧
    ((tkPruneStep T k R).Nonempty →
      2 ≤ Nat.card (tkPruneStep T k R) ∧
      truncatedMetricDim T k = R.card + truncatedMetricDim (T.induce (tkPruneStep T k R)) k) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hRne, _, hRcard⟩ := (isMinResolving_def T R).mp hR
  have hVne : Nonempty V := let ⟨r, _⟩ := hRne; ⟨r⟩
  rcases (isInTkFamily_iff T k).mp hTk with he | ⟨hT, hnodeg2, hc3, hc4⟩
  · exact False.elim (he.false hVne.some)
  refine ⟨fun hS ↦ le_antisymm (truncatedMetricDim_le_of_isTruncatedResolving ?_)
      (hRcard.trans_le (nonemptyMetricDim_le_truncatedMetricDim T k)), fun hS ↦ ?_⟩
  · rw [isTruncatedResolving_iff_exists_dist hT.connected]
    exact ⟨hRne, fun u v huv ↦ by_contra fun hn ↦ by
      push Not at hn
      have hu : u ∈ tkPruneStep T k R := mem_tkPruneStep_iff.mpr ⟨v, huv.symm, hn⟩
      rw [hS] at hu; exact hu⟩
  · let S := tkPruneStep T k R
    have hSnt : S.Nontrivial := nontrivial_tkPruneStep hS
    have hSne : Nonempty S := hS.to_subtype
    have : Nontrivial S := Set.nontrivial_coe_sort.mpr hSnt
    have : Fintype S := Fintype.ofFinite S
    have hS_card : 2 ≤ Nat.card S := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hV3 : 3 ≤ Fintype.card V := by
      have hlt := card_tkPruneStep_lt (k := k) hT hR
      dsimp only [S] at hS_card; simp only [Nat.card_eq_fintype_card] at hlt hS_card; omega
    have hTS : (T.induce S).IsTree :=
      ((isInTkFamily_iff (T.induce S) k).mp (hc4 R hR)).elim
        (fun heS ↦ False.elim (heS.false hSne.some)) fun h ↦ h.1
    have hSconn : (T.induce S).Connected := hTS.connected
    refine ⟨hS_card, le_antisymm ?_ ?_⟩
    · obtain ⟨R', hR'card, hR'res⟩ := exists_finset_card_eq_truncatedMetricDim (T.induce S) k
      have hdisj : Disjoint R (R'.image Subtype.val) :=
        Finset.disjoint_left.mpr fun x hxR hxR' ↦ by
          rcases Finset.mem_image.mp hxR' with ⟨y, _, rfl⟩
          exact not_mem_tkPruneStep_of_mem hT.connected hxR y.2
      have hW_card :
          (R ∪ R'.image Subtype.val).card = R.card + truncatedMetricDim (T.induce S) k := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Subtype.val_injective, hR'card]
      have hW_res : IsTruncatedResolving T k ((R ∪ R'.image Subtype.val : Finset V) : Set V) := by
        rw [isTruncatedResolving_iff_exists_dist hT.connected]
        refine ⟨hRne.mono (by simp), fun {u v} huv ↦ ?_⟩
        by_cases hu : u ∈ S
        · by_cases hv : v ∈ S
          · obtain ⟨r', hr', hne⟩ := ((isTruncatedResolving_iff_exists_dist hSconn k _).mp
              hR'res).2 (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (fun h ↦ huv (congrArg Subtype.val h))
            rw [truncatedDist_induce_eq_of_connected hT hSconn,
              truncatedDist_induce_eq_of_connected hT hSconn] at hne
            exact ⟨r'.1, Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hr')), hne⟩
          · by_contra hn; push Not at hn; exact hv (mem_tkPruneStep_iff.mpr
              ⟨u, huv, fun r hr ↦ (hn r (Finset.mem_coe.mpr (Finset.mem_union_left _ hr))).symm⟩)
        · by_contra hn; push Not at hn; exact hu (mem_tkPruneStep_iff.mpr
            ⟨v, huv.symm, fun r hr ↦ hn r (Finset.mem_coe.mpr (Finset.mem_union_left _ hr))⟩)
      exact (truncatedMetricDim_le_of_isTruncatedResolving hW_res).trans_eq hW_card
    · have hne_ext := nonempty_extMajorFinset_of_no_deg_two hT hnodeg2 hV3
      obtain ⟨f, hf, hR_eq⟩ := (minimal_resolving_eq_of_no_deg_two hT hnodeg2 hV3 R).mp hR
      let ext2 : Finset V := (extMajorFinset T).filter fun x ↦ 2 ≤ (assocLeaves T x).card
      let L2 : Finset V := ext2.biUnion (assocLeaves T)
      have hx3_of : ∀ x ∈ ext2, 3 ≤ (T.neighborSet x).ncard := fun x hx ↦
        ((isExteriorMajor_def T x).mp (mem_extMajorFinset_iff.mp (Finset.mem_filter.mp hx).1)).1
      have hS_sub : S ⊆ tkDistPruneStep T k R := tkPruneStep_subset_tkDistPruneStep (hc3 R hR)
      have hex_r0 : ∀ x ∈ ext2, ∃ r₀ ∈ R, r₀ ∈ assocLeaves T x := fun x hx ↦ by
        obtain ⟨hx_ext, hx2⟩ := Finset.mem_filter.mp hx
        obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem (hf x hx_ext)]; omega :
            0 < ((assocLeaves T x).erase (f x)).card)
        exact ⟨r₀, hR_eq ▸ Finset.mem_biUnion.mpr ⟨x, hx_ext, hr₀⟩, (Finset.mem_erase.mp hr₀).2⟩
      have h_x_not_S : ∀ x ∈ ext2, x ∉ S := fun x hx hxS ↦ by
        obtain ⟨r₀, hr₀_R, hr₀_mem⟩ := hex_r0 x hx
        have h1 : T.dist x r₀ = 1 := dist_eq_one_iff_adj.mpr
          ((mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2 (hx3_of x hx)).mp hr₀_mem).1
        have hk1 := hS_sub hxS r₀ hr₀_R; rw [truncatedDist_eq_succ_iff, h1] at hk1; omega
      have hL2_not_S : ∀ l ∈ L2, l ∉ S := fun l hl hlS ↦ by
        rcases Finset.mem_biUnion.mp hl with ⟨x, hx, hl_ax⟩
        obtain ⟨hadj, hl_leaf⟩ :=
          (mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2 (hx3_of x hx)).mp hl_ax
        obtain ⟨s', hs'⟩ := hSnt.exists_ne l; obtain ⟨p⟩ := hSconn ⟨l, hlS⟩ ⟨s', hs'.1⟩
        cases p with
        | nil => exact hs'.2 rfl
        | @cons _ w _ hlw _ =>
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (isLeaf_iff_ncard_neighborSet_eq_one.mp hl_leaf)
          have h1 : x = z := Set.mem_singleton_iff.mp (hz ▸ (mem_neighborSet T l x).mpr hadj.symm)
          have h2 : w.1 = z := Set.mem_singleton_iff.mp (hz ▸ (mem_neighborSet T l w.1).mpr hlw)
          exact h_x_not_S x hx ((h2.trans h1.symm) ▸ w.2)
      have hL2_dist : ∀ l ∈ L2, ∀ s ∈ S, truncatedDist T k s l = k + 1 := fun l hl s hs ↦ by
        rcases Finset.mem_biUnion.mp hl with ⟨x, hx, hl_ax⟩
        obtain ⟨r₀, hr₀_R, hr₀_mem⟩ := hex_r0 x hx
        obtain ⟨hadj_l, hl_leaf⟩ :=
          (mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2 (hx3_of x hx)).mp hl_ax
        obtain ⟨hadj_r, hr_leaf⟩ :=
          (mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2 (hx3_of x hx)).mp hr₀_mem
        have h1 := dist_eq_add_one_of_adj_isLeaf hT hadj_l hl_leaf (x := s)
          (fun h ↦ hL2_not_S l hl (h ▸ hs))
        have h2 := dist_eq_add_one_of_adj_isLeaf hT hadj_r hr_leaf (x := s)
          (fun h ↦ not_mem_tkPruneStep_of_mem hT.connected hr₀_R (h ▸ hs))
        have h3 := (truncatedDist_eq_succ_iff T k s r₀).mp (hS_sub hs r₀ hr₀_R)
        rw [truncatedDist_eq_succ_iff]; omega
      refine le_truncatedMetricDim_of_forall fun W hW ↦ ?_
      have hR_le : R.card ≤ (W ∩ L2).card := by
        have hdisj := pairwiseDisjoint_assocLeaves hT hne_ext
        have hdisj_W : Set.PairwiseDisjoint (ext2 : Set V) fun x ↦ W ∩ assocLeaves T x :=
          fun _ hx₁ _ hx₂ hne12 ↦
            (hdisj (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1 hne12).mono
              Finset.inter_subset_right Finset.inter_subset_right
        have hbi : ext2.biUnion (fun x ↦ W ∩ assocLeaves T x) = W ∩ L2 := by
          ext y; simp only [L2, Finset.mem_biUnion, Finset.mem_inter]; tauto
        have hsum_R : R.card = ∑ x ∈ ext2, ((assocLeaves T x).card - 1) := by
          rw [hR_eq, Finset.card_biUnion (fun _ hx₁ _ hx₂ hne12 ↦
            (hdisj hx₁ hx₂ hne12).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)),
            Finset.sum_congr rfl fun x hx ↦ Finset.card_erase_of_mem (hf x hx)]
          exact (Finset.sum_filter_of_ne (p := fun x ↦ 2 ≤ (assocLeaves T x).card)
            fun x _ hnot ↦ by omega).symm
        have hge_x : ∀ x ∈ ext2, (assocLeaves T x).card - 1 ≤ (W ∩ assocLeaves T x).card :=
          fun x hx ↦ by
            have hsub : (assocLeaves T x).filter (· ∉ W) =
                (T.neighborFinset x).filter fun l ↦ T.degree l = 1 ∧ l ∉ W := by
              ext l; rw [Finset.mem_filter, mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2
                (hx3_of x hx), Finset.mem_filter, mem_neighborFinset,
                ← SimpleGraph.isLeaf_iff_degree_eq_one, and_assoc]
            have hle1 := hsub ▸ card_adj_leaves_not_mem_le_one hT hW.isMetricGenerator x
            have hsp := Finset.card_filter_add_card_filter_not (s := assocLeaves T x) (p := (· ∈ W))
            have hi : (assocLeaves T x).filter (· ∈ W) = W ∩ assocLeaves T x := by
              ext y; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
            rw [hi] at hsp; omega
        exact (hsum_R.trans_le (Finset.sum_le_sum hge_x)).trans_eq
          ((Finset.card_biUnion hdisj_W).symm.trans (congrArg Finset.card hbi))
      have hS_le : truncatedMetricDim (T.induce S) k ≤ (W \ L2).card := by
        obtain ⟨π, _, hgate⟩ := exists_gate_proj hT hSconn
        have hpick : ∀ {u v : S}, u ≠ v →
            ∃ w ∈ W \ L2, truncatedDist T k u.1 w ≠ truncatedDist T k v.1 w := fun {u v} huv ↦ by
          obtain ⟨w, hwW, hne⟩ := ((isTruncatedResolving_iff_exists_dist hT.connected k _).mp
            hW).2 (fun h ↦ huv (Subtype.ext h))
          exact ⟨w, Finset.mem_sdiff.mpr ⟨hwW, fun hwL ↦
            hne ((hL2_dist w hwL u.1 u.2).trans (hL2_dist w hwL v.1 v.2).symm)⟩, hne⟩
        have hW'_res :
            IsTruncatedResolving (T.induce S) k (((W \ L2).image π : Finset S) : Set S) := by
          rw [isTruncatedResolving_iff_exists_dist hSconn]
          refine ⟨?_, fun {u v} huv ↦ ?_⟩
          · obtain ⟨s₁, hs₁, s₂, hs₂, hs12⟩ := hSnt; obtain ⟨w, hw, _⟩ :=
              hpick (u := ⟨s₁, hs₁⟩) (v := ⟨s₂, hs₂⟩) (fun h ↦ hs12 (congrArg Subtype.val h))
            exact ⟨π w, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)⟩
          · obtain ⟨w, hw, hne⟩ := hpick huv
            refine ⟨π w, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw), fun heq ↦ hne ?_⟩
            rw [truncatedDist_induce_eq_of_connected hT hSconn, truncatedDist_induce_eq_of_connected
              hT hSconn, truncatedDist_def, truncatedDist_def] at heq
            have hgate_rev : ∀ z : S, T.dist z.1 w = T.dist z.1 (π w).1 + T.dist w (π w).1 :=
              fun z ↦ by rw [T.dist_comm (u := z.1) (v := w), hgate w z,
                T.dist_comm (u := (π w).1) (v := z.1), Nat.add_comm]
            rw [truncatedDist_def, truncatedDist_def, hgate_rev u, hgate_rev v]; omega
        exact (truncatedMetricDim_le_of_isTruncatedResolving hW'_res).trans Finset.card_image_le
      have := Finset.card_inter_add_card_sdiff W L2
      change R.card + truncatedMetricDim (T.induce S) k ≤ W.card; omega

end OneStepLemma

section Lemma5_1
universe u

/-- Pruning sequence `(T₀, R₀), ..., (Tₙ, Rₙ)` under `tkPruneStep`, stopping when
`tkPruneStep Tₙ k Rₙ = ∅`. -/
inductive TkPruningSeq (k : ℕ) : ∀ {V : Type u}, SimpleGraph V → Type (u + 1)
  | stop {V : Type u} {T : SimpleGraph V} (R : Finset V) (hR : IsMinResolving T R)
      (hempty : tkPruneStep T k R = ∅) : TkPruningSeq k T
  | step {V : Type u} {T : SimpleGraph V} (R : Finset V) (hR : IsMinResolving T R)
      (hne : (tkPruneStep T k R).Nonempty)
      (next : TkPruningSeq k (T.induce (tkPruneStep T k R))) : TkPruningSeq k T

/-- Number of pruning steps `n` in a `TkPruningSeq`. -/
@[expose] def TkPruningSeq.seqLen {k : ℕ} : ∀ {V : Type u} {T : SimpleGraph V}, TkPruningSeq k T → ℕ
  | _, _, .stop _ _ _ => 0 | _, _, .step _ _ _ next => next.seqLen + 1

/-- Vertex count `|Tₙ|` of the final tree in a `TkPruningSeq`. -/
@[expose] noncomputable def TkPruningSeq.finalCard {k : ℕ} :
    ∀ {V : Type u} {T : SimpleGraph V}, TkPruningSeq k T → ℕ
  | V, _, .stop _ _ _ => Nat.card V | _, _, .step _ _ _ next => next.finalCard

/-- Sum `∑_{j=0}^{n-1} |R_j|` in a `TkPruningSeq`. -/
@[expose] def TkPruningSeq.sumBefore {k : ℕ} :
    ∀ {V : Type u} {T : SimpleGraph V}, TkPruningSeq k T → ℕ
  | _, _, .stop _ _ _ => 0 | _, _, .step R _ _ next => R.card + next.sumBefore

/-- Sum `∑_{j=0}^n |R_j|` in a `TkPruningSeq`. -/
@[expose] def TkPruningSeq.sumAll {k : ℕ} : ∀ {V : Type u} {T : SimpleGraph V}, TkPruningSeq k T → ℕ
  | _, _, .stop R _ _ => R.card | _, _, .step R _ _ next => R.card + next.sumAll

private lemma TkPruningSeq.two_le_finalCard {k : ℕ} :
    ∀ {V : Type u} {T : SimpleGraph V} [Finite V] (s : TkPruningSeq k T),
      2 ≤ Nat.card V → 2 ≤ s.finalCard
  | _, _, _, .stop _ _ _, h2 => h2
  | _, T, _, .step R _ hne next, _ => by
    have : Nontrivial _ := Set.nontrivial_coe_sort.mpr (nontrivial_tkPruneStep hne)
    have : Fintype (tkPruneStep T k R) := Fintype.ofFinite _
    exact next.two_le_finalCard (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)

/-- **Lemma 5.1 (``, literal `tkPruneStep` version)**: for $k \ge 1$ and
nonempty $T_0 \in \mathbb{T}_k$, every `TkPruningSeq k T_0` yields $\beta_k(T_0)$. -/
theorem truncatedMetricDim_of_isInTkFamily {k : ℕ} (hk : 1 ≤ k) :
    ∀ {V : Type u} {T : SimpleGraph V} [Finite V], IsInTkFamily T k →
      ∀ seq : TkPruningSeq k T, truncatedMetricDim T k =
        if 0 < seq.seqLen ∧ seq.finalCard = 1 then seq.sumBefore else seq.sumAll
  | _, T, _, hTk, .stop R hR hempty => by
    simp only [TkPruningSeq.seqLen, TkPruningSeq.sumAll, lt_self_iff_false, false_and, ↓reduceIte]
    exact (truncatedMetricDim_tk_succ hk hTk hR).1 hempty
  | _, T, _, hTk, .step R hR hne next => by
    have hstep := (truncatedMetricDim_tk_succ hk hTk hR).2 hne
    have hS_Tk := ((isInTkFamily_iff T k).mp hTk).elim
      (fun he ↦ False.elim (he.false ((isMinResolving_def T R).mp hR).1.some)) fun h ↦ h.2.2.2 R hR
    have ih := truncatedMetricDim_of_isInTkFamily hk hS_Tk next
    have hge2 : 2 ≤ next.finalCard := next.two_le_finalCard hstep.1
    simp only [TkPruningSeq.seqLen, TkPruningSeq.finalCard, TkPruningSeq.sumBefore,
      TkPruningSeq.sumAll] at ih ⊢
    by_cases h1 : next.finalCard = 1; · omega
    · simp_all

/-- Every nonempty tree in $\mathbb{T}_k$ admits a `TkPruningSeq`. -/
theorem exists_tkPruningSeq {k : ℕ} :
    ∀ {V : Type u} [Finite V] [Nonempty V] {T : SimpleGraph V},
      IsInTkFamily T k → Nonempty (TkPruningSeq k T) := by
  suffices h : ∀ n : ℕ, ∀ {V : Type u} [Finite V] [Nonempty V] {T : SimpleGraph V},
      Nat.card V = n → IsInTkFamily T k → Nonempty (TkPruningSeq k T) from
    fun {V} _ _ _ hTk ↦ h (Nat.card V) rfl hTk
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hneV T hcard hTk
    rcases (isInTkFamily_iff T k).mp hTk with he | ⟨hT, _, _, hc4⟩
    · exact False.elim (he.false hneV.some)
    obtain ⟨R, hRcard, hRne, hRgen⟩ := exists_finset_card_eq_nonemptyMetricDim T
    have hR : IsMinResolving T R := (isMinResolving_def T R).mpr ⟨hRne, hRgen, hRcard⟩
    by_cases hS : tkPruneStep T k R = ∅
    · exact ⟨.stop R hR hS⟩
    · have hSne := Set.nonempty_iff_ne_empty.mpr hS; have : Nonempty _ := hSne.to_subtype
      exact ⟨.step R hR hSne (ih _ (hcard ▸ card_tkPruneStep_lt hT hR) rfl (hc4 R hR)).some⟩

/-- Distance-threshold pruning sequence `(T₀, R₀), ..., (Tₙ, Rₙ)` under `tkDistPruneStep`,
stopping when `tkDistPruneStep Tₙ k Rₙ = ∅` or `|Tₙ| = 1`. -/
inductive TkDistPruningSeq (k : ℕ) : ∀ {V : Type u}, SimpleGraph V → Type (u + 1)
  | stop {V : Type u} {T : SimpleGraph V} (R : Finset V) (hR : IsMinResolving T R)
      (hterm : tkDistPruneStep T k R = ∅ ∨ Subsingleton V) : TkDistPruningSeq k T
  | step {V : Type u} {T : SimpleGraph V} (R : Finset V) (hR : IsMinResolving T R)
      (hne : (tkDistPruneStep T k R).Nonempty) (hnot1 : ¬ Subsingleton V)
      (next : TkDistPruningSeq k (T.induce (tkDistPruneStep T k R))) : TkDistPruningSeq k T

/-- Number of pruning steps `n` in a `TkDistPruningSeq`. -/
@[expose] def TkDistPruningSeq.distSeqLen {k : ℕ} :
    ∀ {V : Type u} {T : SimpleGraph V}, TkDistPruningSeq k T → ℕ
  | _, _, .stop _ _ _ => 0 | _, _, .step _ _ _ _ next => next.distSeqLen + 1

/-- Vertex count `|Tₙ|` of the final tree in a `TkDistPruningSeq`. -/
@[expose] noncomputable def TkDistPruningSeq.distFinalCard {k : ℕ} :
    ∀ {V : Type u} {T : SimpleGraph V}, TkDistPruningSeq k T → ℕ
  | V, _, .stop _ _ _ => Nat.card V | _, _, .step _ _ _ _ next => next.distFinalCard

/-- Sum `∑_{j=0}^{n-1} |R_j|` in a `TkDistPruningSeq`. -/
@[expose] def TkDistPruningSeq.distSumBefore {k : ℕ} :
    ∀ {V : Type u} {T : SimpleGraph V}, TkDistPruningSeq k T → ℕ
  | _, _, .stop _ _ _ => 0 | _, _, .step R _ _ _ next => R.card + next.distSumBefore

/-- Sum `∑_{j=0}^n |R_j|` in a `TkDistPruningSeq`. -/
@[expose] def TkDistPruningSeq.distSumAll {k : ℕ} :
    ∀ {V : Type u} {T : SimpleGraph V}, TkDistPruningSeq k T → ℕ
  | _, _, .stop R _ _ => R.card | _, _, .step R _ _ _ next => R.card + next.distSumAll

private lemma tkPruneStep_eq_empty_of_subsingleton_dist {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {R : Finset V}
    (hc3 : ∀ v : V, (∀ u : V, u ≠ v → ∃ r ∈ R, truncatedDist G k v r ≠ truncatedDist G k u r) ∨
      (∀ r ∈ R, truncatedDist G k v r = k + 1))
    (hsub : Subsingleton (tkDistPruneStep G k R)) : tkPruneStep G k R = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false, mem_tkPruneStep_iff, not_exists, not_and]
  intro u huv heq
  have hv := tkPruneStep_subset_tkDistPruneStep hc3 (mem_tkPruneStep_iff.mpr ⟨u, huv, heq⟩)
  exact huv (congrArg Subtype.val (hsub.elim ⟨u, mem_tkDistPruneStep_iff.mpr fun r hr ↦
    (heq r hr).symm.trans (hv r hr)⟩ ⟨v, hv⟩))

/-- **Lemma 5.1 (``, `tkDistPruneStep` version)**: for $k \ge 1$ and
nonempty $T_0 \in \mathbb{T}_k$, every `TkDistPruningSeq k T_0` yields $\beta_k(T_0)$. -/
theorem truncatedMetricDim_of_isInTkFamily_distPrune {k : ℕ} (hk : 1 ≤ k) :
    ∀ {V : Type u} {T : SimpleGraph V} [Finite V], IsInTkFamily T k →
      ∀ seq : TkDistPruningSeq k T, truncatedMetricDim T k =
        if 0 < seq.distSeqLen ∧ seq.distFinalCard = 1
        then seq.distSumBefore else seq.distSumAll
  | _, T, _, hTk, .stop R hR hterm => by
    rcases (isInTkFamily_iff T k).mp hTk with he | ⟨_, _, hc3, _⟩
    · exact False.elim (he.false ((isMinResolving_def T R).mp hR).1.some)
    have hsub : Subsingleton (tkDistPruneStep T k R) := hterm.elim (fun h0 ↦ h0 ▸ inferInstance)
      fun _ ↦ ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    simp only [TkDistPruningSeq.distSeqLen, TkDistPruningSeq.distSumAll, lt_self_iff_false,
      false_and, ↓reduceIte]
    exact (truncatedMetricDim_tk_succ hk hTk hR).1
      (tkPruneStep_eq_empty_of_subsingleton_dist (hc3 R hR) hsub)
  | _, T, _, hTk, .step R hR hne _ next => by
    rcases (isInTkFamily_iff T k).mp hTk with he | ⟨_, _, hc3, hc4⟩
    · exact False.elim (he.false ((isMinResolving_def T R).mp hR).1.some)
    by_cases hsub : Subsingleton (tkDistPruneStep T k R)
    · have hdim := (truncatedMetricDim_tk_succ hk hTk hR).1
        (tkPruneStep_eq_empty_of_subsingleton_dist (hc3 R hR) hsub)
      have : Nonempty _ := hne.to_subtype
      cases next with
      | stop _ _ _ => simp [TkDistPruningSeq.distSeqLen, TkDistPruningSeq.distFinalCard,
          TkDistPruningSeq.distSumBefore, Nat.card_unique, hdim]
      | step _ _ _ hnot1 _ => exact absurd hsub hnot1
    · have heqS : tkDistPruneStep T k R = tkPruneStep T k R := Set.Subset.antisymm
        (tkDistPruneStep_subset_tkPruneStep
          (Set.nontrivial_coe_sort.mp (not_subsingleton_iff_nontrivial.mp hsub)))
        (tkPruneStep_subset_tkDistPruneStep (hc3 R hR))
      have hstep := (truncatedMetricDim_tk_succ hk hTk hR).2 (heqS ▸ hne); rw [← heqS] at hstep
      have ih := truncatedMetricDim_of_isInTkFamily_distPrune hk (heqS ▸ hc4 R hR) next
      cases next with
      | stop _ _ _ =>
        have hne1 : Nat.card (tkDistPruneStep T k R) ≠ 1 := by omega
        simp_all [TkDistPruningSeq.distSeqLen, TkDistPruningSeq.distFinalCard,
          TkDistPruningSeq.distSumAll]
      | step _ _ _ _ next' =>
        by_cases hfc : next'.distFinalCard = 1 <;>
          simp_all [TkDistPruningSeq.distSeqLen, TkDistPruningSeq.distFinalCard,
            TkDistPruningSeq.distSumBefore, TkDistPruningSeq.distSumAll]

/-- Every nonempty tree in $\mathbb{T}_k$ admits a `TkDistPruningSeq`. -/
theorem exists_tkDistPruningSeq {k : ℕ} :
    ∀ {V : Type u} [Finite V] [Nonempty V] {T : SimpleGraph V},
      IsInTkFamily T k → Nonempty (TkDistPruningSeq k T) := by
  suffices h : ∀ n : ℕ, ∀ {V : Type u} [Finite V] [Nonempty V] {T : SimpleGraph V},
      Nat.card V = n → IsInTkFamily T k → Nonempty (TkDistPruningSeq k T) from
    fun {V} _ _ _ hTk ↦ h (Nat.card V) rfl hTk
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hneV T hcard hTk
    rcases (isInTkFamily_iff T k).mp hTk with he | ⟨_, _, hc3, hc4⟩
    · exact False.elim (he.false hneV.some)
    obtain ⟨R, hRcard, hRne, hRgen⟩ := exists_finset_card_eq_nonemptyMetricDim T
    have hR : IsMinResolving T R := (isMinResolving_def T R).mpr ⟨hRne, hRgen, hRcard⟩
    by_cases hterm : tkDistPruneStep T k R = ∅ ∨ Subsingleton V
    · exact ⟨.stop R hR hterm⟩
    · push Not at hterm; have hSne := hterm.1; have : Nonempty _ := hSne.to_subtype
      obtain ⟨r, hr⟩ := hRne
      have hlt : Nat.card (tkDistPruneStep T k R) < n :=
        hcard ▸ card_subtype_lt_of_not_mem (not_mem_tkDistPruneStep_of_mem (G := T) (k := k) hr)
      have hS_Tk : IsInTkFamily (T.induce (tkDistPruneStep T k R)) k := by
        by_cases hsub : Subsingleton (tkDistPruneStep T k R)
        · exact isInTkFamily_subsingleton _ k
        · exact (Set.Subset.antisymm (tkDistPruneStep_subset_tkPruneStep
              (Set.nontrivial_coe_sort.mp (not_subsingleton_iff_nontrivial.mp hsub)))
            (tkPruneStep_subset_tkDistPruneStep (hc3 R hR))) ▸ hc4 R hR
      obtain ⟨next⟩ := ih _ hlt rfl hS_Tk
      exact ⟨.step R hR hSne (not_subsingleton_iff_nontrivial.mpr hterm.2) next⟩

end Lemma5_1

end Papers.arxiv_2106_14314
