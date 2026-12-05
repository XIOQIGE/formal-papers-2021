module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Lyu, "A note on extremal digraphs
   containing at most $t$ walks of length $k$ with the same endpoints", arXiv:2106.00212,
   https://arxiv.org/abs/2106.00212, DOI: https://doi.org/10.1007/s00373-021-02449-9. Original
   paper copyright (c) 2022 Zhenhua Lyu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Core Walk-Family and Degree Definitions (`arXiv:2106.00212`)

This module establishes fixed-length directed walk multiplicities, `\mathscr{F}_{k,m}`-freeness,
the union-digraph family `\mathscr{F}_{k,m}`, Turán extremal numbers `ex(n, \mathscr{F}_{k,m})`
and extremal sets `EX(n, \mathscr{F}_{k,m})`, incident degrees, loop counts, and the directed
incident-degree handshaking identities for finite digraphs (allowing self-loops).

## Main declarations

- `walkOfLengthEquiv`: canonical equivalence between length-`k` `TauCeti.ArrowWalk`s and
  `(k + 1)`-tuples of adjacent vertices
- `IsWalkFamilyFree`, `walkCount`, `IsWalkUnionDigraph`, `isWalkFamilyFree_iff_no_injective_hom`:
  `\mathscr{F}_{k,m}`-freeness and its equivalence with forbidding injective homomorphisms from
  the union family `\mathscr{F}_{k,m}`
- `walkExtremalNumber`, `IsWalkExtremal`: Turán extremal size `ex(n, \mathscr{F}_{k,m})` and
  extremal set `EX(n, \mathscr{F}_{k,m})`
- `incidentDegree`, `loopCount`, `two_mul_arcCount_eq_sum_incidentDegree_add_loopCount`,
  `incidentDegree_eq_arcCount_sub_induce`: incident degree, loop count, and arc-deletion
  handshaking identities

## Source correspondence

- `main.tex`:
  - Section 1 (``, lines 68–76): `IsWalkFamilyFree`, `IsWalkUnionDigraph`,
    `walkExtremalNumber`, `IsWalkExtremal`
  - Section 2 (``, lines 123–132): `incidentDegree`, `loopCount`,
    `two_mul_arcCount_eq_sum_incidentDegree_add_loopCount`,
    `incidentDegree_eq_arcCount_sub_induce`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section FixedLengthWalks
variable {V : Type*}

/-- Canonical bijection between directed walks of length `k` from `u` to `v` in `D` and vertex
sequences `Fin (k + 1) → V` starting at `u`, ending at `v`, with consecutive vertices adjacent. -/
noncomputable def walkOfLengthEquiv (D : Digraph V) (k : ℕ) (u v : V) :
    {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} ≃
      {w : Fin (k + 1) → V //
        w 0 = u ∧ w (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (w i.castSucc) (w i.succ)} where
  toFun p :=
    have hlen : p.1.vertices.length = k + 1 :=
      (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p.1).trans (congrArg (· + 1) p.2)
    ⟨fun i ↦ p.1.vertices[i.val]'(by rw [hlen]; exact i.isLt),
      @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ u v p.1,
      by
        have hne : p.1.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ u v p.1
        have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ u v p.1 hne
        rw [List.getLast_eq_getElem] at hgl
        simpa [hlen] using hgl,
      fun i ↦ List.isChain_iff_getElem.mp (D.isChain_vertices p.1) i.val (by omega)⟩
  invFun w :=
    let l : List V := List.ofFn w.1
    have hlen : l.length = k + 1 := List.length_ofFn
    have hchain : l.IsChain D.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hik : i < k := by rw [hlen] at hi; omega
      dsimp only [l]
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact w.2.2.2 ⟨i, hik⟩
    have hhead : l.head? = some u := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      dsimp only [l]
      rw [List.getElem_ofFn]
      exact congrArg some w.2.1
    have hlast : l.getLast? = some v := by
      rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega : k < l.length)]
      dsimp only [l]
      rw [List.getElem_ofFn]
      exact congrArg some w.2.2.1
    let p : TauCeti.ArrowWalk D.AdjHom u v :=
      (D.arrowWalkEquiv u v).symm ⟨l, hchain, hhead, hlast⟩
    have hpv : p.vertices = l := D.vertices_arrowWalkEquiv_symm_apply _
    ⟨p, by
      have h : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
      rw [hpv, hlen] at h
      omega⟩
  left_inv p := by
    apply Subtype.ext
    apply TauCeti.ArrowWalk.vertices_injective
    rw [D.vertices_arrowWalkEquiv_symm_apply]
    have hlen : p.1.vertices.length = k + 1 :=
      (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p.1).trans (congrArg (· + 1) p.2)
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn]
  right_inv w := by
    ext i
    dsimp only
    simp_rw [D.vertices_arrowWalkEquiv_symm_apply, List.getElem_ofFn]

/-- Evaluation of `walkOfLengthEquiv D k u v` at index `i`. -/
@[simp] theorem walkOfLengthEquiv_apply_val (D : Digraph V) (k : ℕ) (u v : V)
    (p : {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}) (i : Fin (k + 1)) :
    (walkOfLengthEquiv D k u v p).1 i =
      p.1.vertices[i.val]'(Nat.lt_of_lt_of_eq i.isLt
        ((congrArg (· + 1) p.2).symm.trans
          (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p.1).symm)) := rfl

/-- The vertex list of `(walkOfLengthEquiv D k u v).symm w` is `List.ofFn w.1`. -/
@[simp] theorem vertices_walkOfLengthEquiv_symm (D : Digraph V) (k : ℕ) (u v : V)
    (w : {w : Fin (k + 1) → V //
      w 0 = u ∧ w (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (w i.castSucc) (w i.succ)}) :
    ((walkOfLengthEquiv D k u v).symm w).1.vertices = List.ofFn w.1 := by
  change ((D.arrowWalkEquiv u v).symm _).vertices = List.ofFn w.1
  exact D.vertices_arrowWalkEquiv_symm_apply _

/-- Evaluation of `((walkOfLengthEquiv D k u v).symm w).1.vertices` at index `i`. -/
theorem getElem_vertices_walkOfLengthEquiv_symm (D : Digraph V) (k : ℕ) (u v : V)
    (w : {w : Fin (k + 1) → V //
      w 0 = u ∧ w (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (w i.castSucc) (w i.succ)})
    (i : Fin (k + 1)) :
    ((walkOfLengthEquiv D k u v).symm w).1.vertices[i.val]'(by
      rw [vertices_walkOfLengthEquiv_symm, List.length_ofFn]; exact i.isLt) = w.1 i := by
  simp only [vertices_walkOfLengthEquiv_symm, List.getElem_ofFn, Fin.eta]

/-- On a finite vertex type, there are only finitely many length-`k` directed walks between `u`
and `v`. -/
scoped instance instFiniteWalkOfLength [Finite V] (D : Digraph V) (k : ℕ) (u v : V) :
    Finite {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} :=
  Finite.of_equiv _ (walkOfLengthEquiv D k u v).symm

/-- Number of distinct directed walks of length `k` from `u` to `v` in `D`. -/
noncomputable def walkCount (D : Digraph V) (k : ℕ) (u v : V) : ℕ :=
  Nat.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}

/-- Definitional unfolding of `walkCount`. -/
lemma walkCount_def (D : Digraph V) (k : ℕ) (u v : V) :
    walkCount D k u v = Nat.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} := rfl

/-- Digraph `D` is `\mathscr{F}_{k, m}`-free if no pair of vertices `(u, v)` admits `m` pairwise
distinct directed walks of length `k` from `u` to `v`. -/
def IsWalkFamilyFree (D : Digraph V) (k m : ℕ) : Prop :=
  ∀ u v : V, ∀ f : Fin m → {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k},
    ¬ Function.Injective f

/-- Definitional unfolding of `IsWalkFamilyFree`. -/
lemma isWalkFamilyFree_def (D : Digraph V) (k m : ℕ) :
    IsWalkFamilyFree D k m =
      ∀ u v : V, ∀ f : Fin m → {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k},
        ¬ Function.Injective f := rfl

/-- Characterization of `IsWalkFamilyFree` via bounded walk multiplicities. -/
@[grind =] theorem isWalkFamilyFree_iff_forall_not_injective {D : Digraph V} {k m : ℕ} :
    IsWalkFamilyFree D k m ↔
      ∀ u v : V, ∀ f : Fin m → {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k},
        ¬ Function.Injective f := .rfl

/-- Sequence characterization of `IsWalkFamilyFree` in terms of `(k + 1)`-tuples in `V`. -/
theorem isWalkFamilyFree_iff_not_exists_fin_seq {D : Digraph V} {k m : ℕ} :
    IsWalkFamilyFree D k m ↔
      ¬ ∃ (u v : V) (w : Fin m → Fin (k + 1) → V),
        Function.Injective w ∧
        (∀ j : Fin m, w j 0 = u ∧ w j (Fin.last k) = v ∧
          ∀ i : Fin k, D.Adj (w j i.castSucc) (w j i.succ)) := by
  constructor
  · rintro h ⟨u, v, w, hinj, hcond⟩
    let f : Fin m → {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} :=
      fun j ↦ (walkOfLengthEquiv D k u v).symm ⟨w j, hcond j⟩
    refine h u v f fun i j hij ↦ hinj ?_
    have hij' := congrArg (walkOfLengthEquiv D k u v) hij
    simp only [f, Equiv.apply_symm_apply] at hij'
    exact congrArg Subtype.val hij'
  · intro h u v f hinj
    refine h ⟨u, v, fun j ↦ (walkOfLengthEquiv D k u v (f j)).1, ?_, fun j ↦ ?_⟩
    · intro i j hij
      exact hinj ((walkOfLengthEquiv D k u v).injective (Subtype.ext hij))
    · exact (walkOfLengthEquiv D k u v (f j)).2

/-- On a finite vertex type, `IsWalkFamilyFree D k m` holds if and only if `walkCount D k u v < m`
for all `u, v : V`. -/
theorem isWalkFamilyFree_iff_walkCount_lt [Finite V] {D : Digraph V} {k m : ℕ} :
    IsWalkFamilyFree D k m ↔ ∀ u v : V, walkCount D k u v < m := by
  rw [isWalkFamilyFree_iff_forall_not_injective]
  refine forall₂_congr fun u v ↦ ?_
  cases nonempty_fintype {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}
  constructor
  · intro h
    by_contra hge
    have hle : Fintype.card (Fin m) ≤
        Fintype.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← walkCount_def]
      exact not_lt.mp hge
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact h f f.injective
  · intro hlt f hf
    have hle : m ≤ walkCount D k u v := by
      rw [walkCount_def, Nat.card_eq_fintype_card, ← Fintype.card_fin m]
      exact Fintype.card_le_of_injective f hf
    omega

/-- The empty digraph `⊥` is `\mathscr{F}_{k, m}`-free whenever `1 ≤ k` and `1 ≤ m`, or
`2 ≤ m`. -/
theorem isWalkFamilyFree_bot {k m : ℕ} (h : 2 ≤ m ∨ (1 ≤ k ∧ 1 ≤ m)) :
    IsWalkFamilyFree (⊥ : Digraph V) k m := by
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  rintro ⟨u, v, w, hinj, hcond⟩
  rcases h with hm | ⟨hk, hm⟩
  · have h0 : Fin.mk 0 (by omega : 0 < m) ≠ ⟨1, by omega⟩ := by simp
    have hneq := hinj.ne h0
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · apply hneq; ext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      exact (hcond ⟨0, by omega⟩).1.trans (hcond ⟨1, by omega⟩).1.symm
    · exact (hcond ⟨0, by omega⟩).2.2 ⟨0, hk⟩
  · exact (hcond ⟨0, hm⟩).2.2 ⟨0, hk⟩

/-- Monotonicity of `IsWalkFamilyFree`: passing to a spanning subdigraph preserves
`\mathscr{F}_{k, m}`-freeness. -/
theorem IsWalkFamilyFree.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {k m : ℕ}
    (h : IsWalkFamilyFree D₂ k m) : IsWalkFamilyFree D₁ k m := by
  rw [isWalkFamilyFree_iff_not_exists_fin_seq] at h ⊢
  rintro ⟨u, v, w, hinj, hcond⟩
  exact h ⟨u, v, w, hinj, fun j ↦ ⟨(hcond j).1, (hcond j).2.1, fun i ↦ hle ((hcond j).2.2 i)⟩⟩

/-- Induced subdigraphs inherit `\mathscr{F}_{k, m}`-freeness. -/
theorem IsWalkFamilyFree.induce {D : Digraph V} {k m : ℕ} (h : IsWalkFamilyFree D k m)
    (S : Set V) : IsWalkFamilyFree (D.induce S) k m := by
  rw [isWalkFamilyFree_iff_not_exists_fin_seq] at h ⊢
  rintro ⟨u, v, w, hinj, hcond⟩
  refine h ⟨u.1, v.1, fun j i ↦ (w j i).1, fun a b hab ↦ hinj (funext fun i ↦ Subtype.ext ?_),
    fun j ↦ ?_⟩
  · exact congrFun hab i
  · exact ⟨congrArg Subtype.val (hcond j).1, congrArg Subtype.val (hcond j).2.1,
      fun i ↦ induce_adj.mp ((hcond j).2.2 i)⟩

/-- Arc reversal preserves and reflects `\mathscr{F}_{k, m}`-freeness. -/
@[simp] theorem isWalkFamilyFree_reverse_iff {D : Digraph V} {k m : ℕ} :
    IsWalkFamilyFree D.reverse k m ↔ IsWalkFamilyFree D k m := by
  have hle : ∀ E : Digraph V, IsWalkFamilyFree E k m → IsWalkFamilyFree E.reverse k m := by
    intro E hE
    rw [isWalkFamilyFree_iff_not_exists_fin_seq] at hE ⊢
    rintro ⟨u, v, w, hinj, hcond⟩
    refine hE ⟨v, u, fun j i ↦ w j i.rev, fun a b hab ↦ hinj (funext fun i ↦ ?_), fun j ↦ ?_⟩
    · simpa using congrFun hab i.rev
    · refine ⟨by simpa using (hcond j).2.1, by simpa using (hcond j).1, fun i ↦ ?_⟩
      have hadj := (hcond j).2.2 (Fin.rev i)
      have h1 : i.rev.succ = i.castSucc.rev := by ext; simp; omega
      have h2 : i.rev.castSucc = i.succ.rev := by ext; simp
      rw [h1, h2, reverse_adj] at hadj
      exact hadj
  exact ⟨fun h ↦ by simpa [reverse_reverse] using hle D.reverse h, hle D⟩

/-- Injective digraph homomorphisms reflect `\mathscr{F}_{k, m}`-freeness. -/
theorem Hom.isWalkFamilyFree_of_injective {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Hom E) (hinj : Injective φ) {k m : ℕ} (hE : IsWalkFamilyFree E k m) :
    IsWalkFamilyFree D k m := by
  rw [isWalkFamilyFree_iff_not_exists_fin_seq] at hE ⊢
  rintro ⟨u, v, w, hwinj, hcond⟩
  refine hE ⟨φ u, φ v, fun j i ↦ φ (w j i), fun a b hab ↦ hwinj (funext fun i ↦ ?_), fun j ↦ ?_⟩
  · exact hinj (congrFun hab i)
  · exact ⟨congrArg φ (hcond j).1, congrArg φ (hcond j).2.1,
      fun i ↦ φ.map_rel ((hcond j).2.2 i)⟩

/-- Digraph isomorphisms preserve and reflect `\mathscr{F}_{k, m}`-freeness. -/
theorem Iso.isWalkFamilyFree_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {k m : ℕ} : IsWalkFamilyFree D k m ↔ IsWalkFamilyFree E k m :=
  ⟨fun h ↦ Hom.isWalkFamilyFree_of_injective φ.symm.toRelEmbedding.toRelHom φ.symm.injective h,
    fun h ↦ Hom.isWalkFamilyFree_of_injective φ.toRelEmbedding.toRelHom φ.injective h⟩

/-- Monotonicity of `IsWalkFamilyFree` in `m`: avoiding `m₁` walks implies avoiding `m₂ ≥ m₁`
walks. -/
theorem IsWalkFamilyFree.mono_count {D : Digraph V} {k m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (h : IsWalkFamilyFree D k m₁) : IsWalkFamilyFree D k m₂ := by
  rw [isWalkFamilyFree_iff_forall_not_injective] at h ⊢
  intro u v f hf
  exact h u v (fun i ↦ f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩) fun i j hij ↦
    Fin.ext (congrArg (@Fin.val m₂) (hf hij))

/-- A finite digraph `F` belongs to the family `\mathscr{F}_{k, m}` if `F` is the union of `m`
pairwise distinct directed walks of length `k` sharing the same endpoints `s, t`. -/
def IsWalkUnionDigraph {W : Type*} (F : Digraph W) (k m : ℕ) : Prop :=
  ∃ (s t : W) (p : Fin m → {q : TauCeti.ArrowWalk F.AdjHom s t // q.length = k}),
    Function.Injective p ∧
    (∀ w : W, ∃ i : Fin m, w ∈ (p i).1.vertices) ∧
    (∀ x y : W, F.Adj x y → ∃ (i : Fin m) (e : F.AdjHom x y), ⟨x, y, e⟩ ∈ (p i).1.arrows)

/-- Definitional unfolding of `IsWalkUnionDigraph`. -/
lemma isWalkUnionDigraph_def {W : Type*} (F : Digraph W) (k m : ℕ) :
    IsWalkUnionDigraph F k m =
      ∃ (s t : W) (p : Fin m → {q : TauCeti.ArrowWalk F.AdjHom s t // q.length = k}),
        Function.Injective p ∧
        (∀ w : W, ∃ i : Fin m, w ∈ (p i).1.vertices) ∧
        (∀ x y : W, F.Adj x y → ∃ (i : Fin m) (e : F.AdjHom x y), ⟨x, y, e⟩ ∈ (p i).1.arrows) :=
  rfl

private theorem exists_arrow_mem_iff_step {W : Type*} (F : Digraph W) {s t : W}
    (q : TauCeti.ArrowWalk F.AdjHom s t) (x y : W) :
    (∃ e : F.AdjHom x y, ⟨x, y, e⟩ ∈ TauCeti.ArrowWalk.arrows q) ↔
      ∃ i : ℕ, ∃ hi : i + 1 < (TauCeti.ArrowWalk.vertices q).length,
        (TauCeti.ArrowWalk.vertices q)[i]'(Nat.lt_of_succ_lt hi) = x ∧
        (TauCeti.ArrowWalk.vertices q)[i + 1]'hi = y := by
  induction q with
  | nil => simp
  | @cons y' z r e' ih =>
    have hrlen : (TauCeti.ArrowWalk.vertices r).length = TauCeti.ArrowWalk.length r + 1 :=
      @Quiver.Path.vertices_length W ⟨F.AdjHom⟩ s y' r
    have hverts : (TauCeti.ArrowWalk.cons r e').vertices =
        TauCeti.ArrowWalk.vertices r ++ [z] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    constructor
    · rintro ⟨e, he⟩
      rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
      rcases he with he_r | he_last
      · obtain ⟨i, hi, hx, hy⟩ := ih.mp ⟨e, he_r⟩
        have hi' : i + 1 < (TauCeti.ArrowWalk.cons r e').vertices.length := by
          rw [hverts, List.length_append]; omega
        refine ⟨i, hi', ?_, ?_⟩
        · simpa [hverts, List.getElem_append_left
            (by omega : i < (TauCeti.ArrowWalk.vertices r).length)] using hx
        · simpa [hverts, List.getElem_append_left hi] using hy
      · cases he_last
        have hlen' : (TauCeti.ArrowWalk.cons r e).vertices.length =
            TauCeti.ArrowWalk.length r + 2 := by
          rw [hverts, List.length_append, hrlen]; simp
        refine ⟨TauCeti.ArrowWalk.length r, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen'.symm,
          ?_, ?_⟩
        · simp only [hverts, List.getElem_append_left
            (by omega : TauCeti.ArrowWalk.length r < (TauCeti.ArrowWalk.vertices r).length)]
          have hgl := @Quiver.Path.vertices_getLast W ⟨F.AdjHom⟩ s x r
            (@Quiver.Path.vertices_ne_nil W ⟨F.AdjHom⟩ s x r)
          rw [List.getLast_eq_getElem] at hgl
          simpa [hrlen] using hgl
        · simp only [hverts]
          rw [List.getElem_append_right
            (by omega : (TauCeti.ArrowWalk.vertices r).length ≤ TauCeti.ArrowWalk.length r + 1)]
          simp [hrlen]
    · rintro ⟨i, hi, hx, hy⟩
      have hi_le : i + 1 ≤ TauCeti.ArrowWalk.length r + 1 := by
        simpa [hverts, hrlen] using hi
      rcases Nat.lt_or_eq_of_le hi_le with hlt | heq
      · have hx' : (TauCeti.ArrowWalk.vertices r)[i]'(by omega) = x := by
          simpa [hverts, List.getElem_append_left
            (by omega : i < (TauCeti.ArrowWalk.vertices r).length)] using hx
        have hy' : (TauCeti.ArrowWalk.vertices r)[i + 1]'(by omega) = y := by
          simpa [hverts, List.getElem_append_left
            (by omega : i + 1 < (TauCeti.ArrowWalk.vertices r).length)] using hy
        obtain ⟨e, he⟩ := ih.mpr ⟨i, by omega, hx', hy'⟩
        exact ⟨e, by rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]; exact .inl he⟩
      · have hi_eq : i = TauCeti.ArrowWalk.length r := by omega
        subst hi_eq
        have hx_eq : y' = x := by
          have h1 : (TauCeti.ArrowWalk.cons r e').vertices[TauCeti.ArrowWalk.length r]'(
              Nat.lt_of_succ_lt hi) = y' := by
            simp only [hverts, List.getElem_append_left
              (by omega : TauCeti.ArrowWalk.length r < (TauCeti.ArrowWalk.vertices r).length)]
            have hgl := @Quiver.Path.vertices_getLast W ⟨F.AdjHom⟩ s y' r
              (@Quiver.Path.vertices_ne_nil W ⟨F.AdjHom⟩ s y' r)
            rw [List.getLast_eq_getElem] at hgl
            simpa [hrlen] using hgl
          exact h1.symm.trans hx
        have hy_eq : z = y := by
          have h2 :
              (TauCeti.ArrowWalk.cons r e').vertices[TauCeti.ArrowWalk.length r + 1]'hi = z := by
            simp only [hverts]
            rw [List.getElem_append_right
              (by omega : (TauCeti.ArrowWalk.vertices r).length ≤ TauCeti.ArrowWalk.length r + 1)]
            simp [hrlen]
          exact h2.symm.trans hy
        subst hx_eq; subst hy_eq
        refine ⟨e', ?_⟩
        rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
        exact .inr rfl

/-- For `1 ≤ m`, `D` is `\mathscr{F}_{k, m}`-free if and only if `D` admits no injective digraph
homomorphism from any finite union digraph `F` satisfying `IsWalkUnionDigraph F k m`. -/
theorem isWalkFamilyFree_iff_no_injective_hom {D : Digraph V} {k m : ℕ} (hm : 1 ≤ m) :
    IsWalkFamilyFree D k m ↔
      ∀ {W : Type} [Fintype W] (F : Digraph W),
        IsWalkUnionDigraph F k m → ¬ ∃ φ : F.Hom D, Function.Injective φ := by
  classical
  constructor
  · intro hD W _ F hF ⟨φ, hφ⟩
    obtain ⟨s, t, p, hpinj, -, -⟩ := hF
    refine hD (φ s) (φ t) (fun i ↦ ⟨φ.mapArrowWalk (p i).1, by simp [(p i).2]⟩) fun i j hij ↦ ?_
    apply hpinj
    apply Subtype.ext
    apply TauCeti.ArrowWalk.vertices_injective
    have hv : (φ.mapArrowWalk (p i).1).vertices = (φ.mapArrowWalk (p j).1).vertices :=
      congrArg (TauCeti.ArrowWalk.vertices ∘ Subtype.val) hij
    rw [φ.vertices_mapArrowWalk, φ.vertices_mapArrowWalk] at hv
    exact (List.map_injective_iff.mpr hφ) hv
  · intro hno
    rw [isWalkFamilyFree_iff_forall_not_injective]
    intro u v f hfinj
    let S : Set V := {x : V | ∃ i : Fin m, x ∈ (f i).1.vertices}
    let A : Digraph S :=
      ⟨fun x y ↦ ∃ (i : Fin m) (e : D.AdjHom x.1 y.1), ⟨x.1, y.1, e⟩ ∈ (f i).1.arrows⟩
    have hSfin : S.Finite := by
      have hsub : S = ⋃ i : Fin m, {x : V | x ∈ (f i).1.vertices} := by
        ext x; simp [S]
      rw [hsub]
      exact Set.finite_iUnion fun i ↦ (f i).1.vertices.finite_toSet
    let finS : Fintype S := hSfin.fintype
    let n : ℕ := @Fintype.card S finS
    let e : Fin n ≃ S := (@Fintype.equivFin S finS).symm
    let F : Digraph (Fin n) := ⟨fun a b ↦ A.Adj (e a) (e b)⟩
    have hA_le : ∀ x y : S, A.Adj x y → D.Adj x.1 y.1 := fun _ _ ⟨_, exy, _⟩ ↦ exy.down
    let ι : F.Hom D := ⟨fun a ↦ (e a).1, fun hadj ↦ hA_le _ _ hadj⟩
    have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.injective
    refine hno F ?_ ⟨ι, hι_inj⟩
    have huS : u ∈ S := ⟨⟨0, hm⟩, @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ u v (f ⟨0, hm⟩).1⟩
    have hvS : v ∈ S := ⟨⟨0, hm⟩, @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ u v (f ⟨0, hm⟩).1⟩
    let s₀ : Fin n := e.symm ⟨u, huS⟩
    let t₀ : Fin n := e.symm ⟨v, hvS⟩
    let wSeq : Fin m → Fin (k + 1) → Fin n := fun j r ↦
      e.symm ⟨(walkOfLengthEquiv D k u v (f j)).1 r,
        ⟨j, by rw [walkOfLengthEquiv_apply_val]; exact List.getElem_mem _⟩⟩
    have hw_cond : ∀ j : Fin m, wSeq j 0 = s₀ ∧ wSeq j (Fin.last k) = t₀ ∧
        ∀ r : Fin k, F.Adj (wSeq j r.castSucc) (wSeq j r.succ) := by
      intro j
      refine ⟨?_, ?_, fun r ↦ ?_⟩
      · apply e.injective; apply Subtype.ext
        simp [wSeq, s₀]
      · apply e.injective; apply Subtype.ext
        simpa [wSeq, t₀] using (walkOfLengthEquiv D k u v (f j)).2.2.1
      · have hlen : (f j).1.vertices.length = k + 1 :=
          (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v (f j).1).trans (congrArg (· + 1) (f j).2)
        have hstep : D.Adj (e (wSeq j r.castSucc)).1 (e (wSeq j r.succ)).1 := by
          simpa [wSeq] using (walkOfLengthEquiv D k u v (f j)).2.2.2 r
        have hx1 : (f j).1.vertices[r.val]'(by omega) = (e (wSeq j r.castSucc)).1 := by
          simp [wSeq]
        have hx2 : (f j).1.vertices[r.val + 1]'(by omega) = (e (wSeq j r.succ)).1 := by
          simp [wSeq]
        obtain ⟨exy, hmem⟩ := (exists_arrow_mem_iff_step D (f j).1 _ _).mpr
          ⟨r.val, by omega, hx1, hx2⟩
        exact ⟨j, exy, hmem⟩
    let p : Fin m → {q : TauCeti.ArrowWalk F.AdjHom s₀ t₀ // q.length = k} :=
      fun j ↦ (walkOfLengthEquiv F k s₀ t₀).symm ⟨wSeq j, hw_cond j⟩
    refine ⟨s₀, t₀, p, ?_, fun a ↦ ?_, fun x y hxy ↦ ?_⟩
    · intro a b hab
      apply hfinj
      apply Subtype.ext
      apply TauCeti.ArrowWalk.vertices_injective
      have hwab : wSeq a = wSeq b := by
        have h := congrArg (fun z ↦ (walkOfLengthEquiv F k s₀ t₀ z).1) hab
        simpa [p] using h
      have hlenA : (f a).1.vertices.length = k + 1 :=
        (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v (f a).1).trans (congrArg (· + 1) (f a).2)
      have hlenB : (f b).1.vertices.length = k + 1 :=
        (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v (f b).1).trans (congrArg (· + 1) (f b).2)
      refine List.ext_getElem (hlenA.trans hlenB.symm) fun r hr₁ hr₂ ↦ ?_
      have hval := congrArg (fun z ↦ (e z).1) (congrFun hwab ⟨r, hlenA ▸ hr₁⟩)
      simpa [wSeq] using hval
    · obtain ⟨i, hi⟩ := (e a).2
      refine ⟨i, ?_⟩
      obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hi
      have hlen : (f i).1.vertices.length = k + 1 :=
        (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v (f i).1).trans (congrArg (· + 1) (f i).2)
      have ha_eq : wSeq i ⟨r, hlen ▸ hr_lt⟩ = a := by
        apply e.injective
        apply Subtype.ext
        simpa [wSeq] using hr_eq
      rw [← ha_eq]
      dsimp only [p]
      rw [vertices_walkOfLengthEquiv_symm]
      exact List.mem_ofFn.mpr ⟨⟨r, hlen ▸ hr_lt⟩, rfl⟩
    · obtain ⟨i, exy, hmem⟩ := hxy
      obtain ⟨r, hr_lt, hrx, hry⟩ := (exists_arrow_mem_iff_step D (f i).1 _ _).mp ⟨exy, hmem⟩
      have hlenD : (f i).1.vertices.length = k + 1 :=
        (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v (f i).1).trans (congrArg (· + 1) (f i).2)
      have hlenF : (p i).1.vertices.length = k + 1 := by simp [p]
      have hrxF : (p i).1.vertices[r]'(by omega) = x := by
        rw [show (p i).1.vertices[r]'(by omega) = wSeq i ⟨r, by omega⟩ from by
          simpa [p] using getElem_vertices_walkOfLengthEquiv_symm F k s₀ t₀ ⟨wSeq i, hw_cond i⟩
            ⟨r, by omega⟩]
        apply e.injective; apply Subtype.ext; simpa [wSeq] using hrx
      have hryF : (p i).1.vertices[r + 1]'(by omega) = y := by
        rw [show (p i).1.vertices[r + 1]'(by omega) = wSeq i ⟨r + 1, by omega⟩ from by
          simp [p]]
        apply e.injective; apply Subtype.ext; simpa [wSeq] using hry
      obtain ⟨eF, heF⟩ := (exists_arrow_mem_iff_step F (p i).1 x y).mpr
        ⟨r, by omega, hrxF, hryF⟩
      exact ⟨i, eF, heF⟩

end FixedLengthWalks

section ExtremalNumbers

/-- The Turán extremal arc number `ex(n, \mathscr{F}_{k, m})`: the maximum number of arcs in an
`\mathscr{F}_{k, m}`-free digraph on `n` vertices. -/
noncomputable def walkExtremalNumber (n k m : ℕ) : ℕ :=
  sSup {a : ℕ | ∃ D : Digraph (Fin n), IsWalkFamilyFree D k m ∧ D.arcCount = a}

/-- Definitional unfolding of `walkExtremalNumber`. -/
lemma walkExtremalNumber_def (n k m : ℕ) :
    walkExtremalNumber n k m =
      sSup {a : ℕ | ∃ D : Digraph (Fin n), IsWalkFamilyFree D k m ∧ D.arcCount = a} := rfl

private lemma bddAbove_walkExtremalSet (n k m : ℕ) :
    BddAbove {a : ℕ | ∃ D : Digraph (Fin n), IsWalkFamilyFree D k m ∧ D.arcCount = a} := by
  refine ⟨n * n, ?_⟩
  rintro a ⟨D, -, rfl⟩
  calc
    D.arcCount ≤ (⊤ : Digraph (Fin n)).arcCount := arcCount_mono le_top
    _ = n * n := by simp

/-- Every `\mathscr{F}_{k, m}`-free digraph on a finite vertex type `V` has at most
`walkExtremalNumber (Fintype.card V) k m` arcs. -/
theorem arcCount_le_walkExtremalNumber {V : Type*} [Fintype V] {D : Digraph V} {k m : ℕ}
    (hD : IsWalkFamilyFree D k m) :
    D.arcCount ≤ walkExtremalNumber (Fintype.card V) k m := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E : Digraph (Fin (Fintype.card V)) := ⟨fun a b ↦ D.Adj (e.symm a) (e.symm b)⟩
  let φ : D.Iso E := ⟨e, fun {u v} ↦ by simp [E]⟩
  have hE : IsWalkFamilyFree E k m := (Iso.isWalkFamilyFree_iff φ).mp hD
  rw [← φ.arcCount_eq, walkExtremalNumber_def]
  exact le_csSup (bddAbove_walkExtremalSet (Fintype.card V) k m) ⟨E, hE, rfl⟩

/-- Lower bound on `walkExtremalNumber (Fintype.card V) k m` from any `\mathscr{F}_{k, m}`-free
digraph `D` on `V`. -/
theorem walkExtremalNumber_ge_of_isWalkFamilyFree {V : Type*} [Fintype V] {D : Digraph V}
    {k m : ℕ} (hD : IsWalkFamilyFree D k m) :
    D.arcCount ≤ walkExtremalNumber (Fintype.card V) k m :=
  arcCount_le_walkExtremalNumber hD

/-- Whenever `2 ≤ m` or `1 ≤ k ∧ 1 ≤ m`, the extremal number `walkExtremalNumber n k m` is
attained by some `\mathscr{F}_{k, m}`-free digraph on `Fin n`. -/
theorem exists_isWalkFamilyFree_arcCount_eq_walkExtremalNumber (n : ℕ) {k m : ℕ}
    (hm : 2 ≤ m ∨ (1 ≤ k ∧ 1 ≤ m)) :
    ∃ D : Digraph (Fin n), IsWalkFamilyFree D k m ∧ D.arcCount = walkExtremalNumber n k m := by
  let S : Set ℕ := {a : ℕ | ∃ D : Digraph (Fin n), IsWalkFamilyFree D k m ∧ D.arcCount = a}
  have hne : S.Nonempty := ⟨0, ⊥, isWalkFamilyFree_bot hm, arcCount_bot⟩
  exact Nat.sSup_mem hne (bddAbove_walkExtremalSet n k m)

/-- A finite digraph `D` belongs to the extremal set `EX(|V|, \mathscr{F}_{k, m})` if `D` is
`\mathscr{F}_{k, m}`-free and achieves `D.arcCount = walkExtremalNumber (Fintype.card V) k m`. -/
def IsWalkExtremal {V : Type*} [Fintype V] (D : Digraph V) (k m : ℕ) : Prop :=
  IsWalkFamilyFree D k m ∧ D.arcCount = walkExtremalNumber (Fintype.card V) k m

/-- Definitional unfolding of `IsWalkExtremal`. -/
lemma isWalkExtremal_def {V : Type*} [Fintype V] (D : Digraph V) (k m : ℕ) :
    IsWalkExtremal D k m =
      (IsWalkFamilyFree D k m ∧ D.arcCount = walkExtremalNumber (Fintype.card V) k m) := rfl

/-- Characterization of `IsWalkExtremal`. -/
@[grind =] theorem isWalkExtremal_iff {V : Type*} [Fintype V] {D : Digraph V} {k m : ℕ} :
    IsWalkExtremal D k m ↔
      IsWalkFamilyFree D k m ∧ D.arcCount = walkExtremalNumber (Fintype.card V) k m := .rfl

/-- Characterization of `walkExtremalNumber n k m ≤ b` whenever `2 ≤ m` or `1 ≤ k ∧ 1 ≤ m`. -/
theorem walkExtremalNumber_le_iff {n k m b : ℕ} (hm : 2 ≤ m ∨ (1 ≤ k ∧ 1 ≤ m)) :
    walkExtremalNumber n k m ≤ b ↔
      ∀ D : Digraph (Fin n), IsWalkFamilyFree D k m → D.arcCount ≤ b := by
  refine ⟨fun h D hD ↦ ?_, fun h ↦ ?_⟩
  · have hle := arcCount_le_walkExtremalNumber hD
    rw [Fintype.card_fin] at hle
    exact hle.trans h
  · rw [walkExtremalNumber_def]
    refine csSup_le ⟨0, ⊥, isWalkFamilyFree_bot hm, arcCount_bot⟩ ?_
    rintro a ⟨D, hD, rfl⟩
    exact h D hD

/-- An `\mathscr{F}_{k, m}`-free digraph is extremal if its arc count is at least that of every
other `\mathscr{F}_{k, m}`-free digraph of the same order. -/
theorem isWalkExtremal_of_le {V : Type*} [Fintype V] {D : Digraph V} {k m : ℕ}
    (hm : 2 ≤ m ∨ (1 ≤ k ∧ 1 ≤ m)) (hD : IsWalkFamilyFree D k m)
    (hle : ∀ E : Digraph (Fin (Fintype.card V)), IsWalkFamilyFree E k m →
      E.arcCount ≤ D.arcCount) : IsWalkExtremal D k m :=
  ⟨hD, le_antisymm (arcCount_le_walkExtremalNumber hD)
    ((walkExtremalNumber_le_iff hm).mpr hle)⟩

/-- Digraph isomorphisms preserve and reflect `IsWalkExtremal`. -/
theorem Iso.isWalkExtremal_iff {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {k m : ℕ} :
    IsWalkExtremal D k m ↔ IsWalkExtremal E k m := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  exact and_congr (Iso.isWalkFamilyFree_iff φ) (by rw [φ.arcCount_eq, hcard])

end ExtremalNumbers

section IncidentDegrees
variable {V : Type*} [Fintype V]

/-- The number of arcs of `D` incident with `u`, counting a self-loop `(u, u)` once. -/
noncomputable def incidentDegree (D : Digraph V) (u : V) : ℕ := by
  classical
  exact if D.Adj u u then D.outDegree u + D.inDegree u - 1 else D.outDegree u + D.inDegree u

/-- Definitional unfolding of `incidentDegree`. -/
lemma incidentDegree_def (D : Digraph V) (u : V) :
    incidentDegree D u =
      by classical exact if D.Adj u u then D.outDegree u + D.inDegree u - 1
        else D.outDegree u + D.inDegree u := rfl

/-- The number of self-loops `(u, u)` in a finite digraph `D`. -/
noncomputable def loopCount (D : Digraph V) : ℕ := by
  classical exact #{u : V | D.Adj u u}

/-- Definitional `Set.ncard` characterization of `loopCount`. -/
lemma loopCount_def (D : Digraph V) : loopCount D = {u : V | D.Adj u u}.ncard := by
  classical
  rw [loopCount, ← Set.ncard_coe_finset]
  congr 1; ext; simp

private lemma card_incidentArcPairs_eq_incidentDegree (D : Digraph V) (u : V)
    [DecidableRel D.Adj] [DecidableEq V] :
    #{p : V × V | D.Adj p.1 p.2 ∧ (p.1 = u ∨ p.2 = u)} = incidentDegree D u := by
  let S₁ : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2 ∧ p.1 = u
  let S₂ : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2 ∧ p.2 = u
  have hU : (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ (p.1 = u ∨ p.2 = u)) = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hS₁ : #S₁ = D.outDegree u := by
    rw [outDegree_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by simp only [S₁, mem_filter, mem_univ, true_and] at hp ⊢; exact hp.2 ▸ hp.1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [S₁, mem_filter, mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h)
      (fun w hw ↦ ⟨(u, w), by simpa [S₁] using (mem_filter.mp hw).2, rfl⟩)
  have hS₂ : #S₂ = D.inDegree u := by
    rw [inDegree_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by simp only [S₂, mem_filter, mem_univ, true_and] at hp ⊢; exact hp.2 ▸ hp.1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [S₂, mem_filter, mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm))
      (fun v hv ↦ ⟨(v, u), by simpa [S₂] using (mem_filter.mp hv).2, rfl⟩)
  have hI : #(S₁ ∩ S₂) = if D.Adj u u then 1 else 0 := by
    by_cases hu : D.Adj u u
    · have heq : S₁ ∩ S₂ = {(u, u)} := by
        ext p
        simp only [S₁, S₂, mem_inter, mem_filter, mem_univ, true_and, mem_singleton, Prod.ext_iff]
        exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ h2 ▸ hu, h1⟩, ⟨h1 ▸ h2 ▸ hu, h2⟩⟩⟩
      simp [heq, hu]
    · have heq : S₁ ∩ S₂ = ∅ := by
        ext p
        simp only [S₁, S₂, mem_inter, mem_filter, mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨hadj, h1⟩, ⟨_, h2⟩⟩
        rw [h1, h2] at hadj
        exact hu hadj
      simp [heq, hu]
  have hcard := Finset.card_union_add_card_inter S₁ S₂
  rw [← hU, hS₁, hS₂, hI] at hcard
  rw [incidentDegree_def]
  classical
  by_cases hu : D.Adj u u
  · simp only [hu, ↓reduceIte] at hcard ⊢
    omega
  · simp only [hu, ↓reduceIte] at hcard ⊢
    omega

/-- Directed incident-degree handshaking identity:
`2 * a(D) = ∑ u, d(u) + l`. -/
theorem two_mul_arcCount_eq_sum_incidentDegree_add_loopCount (D : Digraph V) :
    2 * D.arcCount = (∑ u : V, incidentDegree D u) + loopCount D := by
  classical
  have hsum_out := D.sum_outDegree_eq_arcCount
  have hsum_in := D.sum_inDegree_eq_arcCount
  have hper : ∀ u : V, incidentDegree D u + (if D.Adj u u then 1 else 0) =
      D.outDegree u + D.inDegree u := by
    intro u
    rw [incidentDegree_def]
    by_cases hu : D.Adj u u
    · simp only [hu, ↓reduceIte]
      have h1 : 0 < D.outDegree u := outDegree_pos_iff.mpr ⟨u, hu⟩
      omega
    · simp only [hu, ↓reduceIte]
      omega
  have htot : (∑ u : V, incidentDegree D u) + ∑ u : V, (if D.Adj u u then 1 else 0) =
      ∑ u : V, (D.outDegree u + D.inDegree u) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ hper u
  have hloop : (∑ u : V, (if D.Adj u u then 1 else 0)) = loopCount D := by
    rw [loopCount, Finset.card_filter]
  rw [hloop, Finset.sum_add_distrib, hsum_out, hsum_in] at htot
  omega

/-- Deleting vertex `u` removes exactly `incidentDegree D u` arcs:
`d(u) + a(D[V \ {u}]) = a(D)`. -/
theorem incidentDegree_add_arcCount_induce_ne [DecidableEq V] (D : Digraph V) (u : V) :
    incidentDegree D u + (D.induce {x : V | x ≠ u}).arcCount = D.arcCount := by
  classical
  let S₁ : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2 ∧ (p.1 = u ∨ p.2 = u)
  let S₂ : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2 ∧ (p.1 ≠ u ∧ p.2 ≠ u)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by tauto
  have hU : (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2) = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hS₁ : #S₁ = incidentDegree D u := card_incidentArcPairs_eq_incidentDegree D u
  have hS₂ : #S₂ = (D.induce {x : V | x ≠ u}).arcCount := by
    rw [arcCount_eq_card_filter]
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1, (mem_filter.mp hp).2.2.1⟩, ⟨p.2, (mem_filter.mp hp).2.2.2⟩))
      (fun p hp ↦ by
        simp only [S₂, mem_filter, mem_univ, true_and] at hp
        simp only [mem_filter, mem_univ, true_and, induce_adj]
        exact hp.1)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
        (congrArg Subtype.val (congrArg Prod.snd h)))
      (fun q hq ↦ by
        simp only [mem_filter, mem_univ, true_and, induce_adj] at hq
        exact ⟨(q.1.1, q.2.1), mem_filter.mpr ⟨mem_univ _, hq, q.1.2, q.2.2⟩, rfl⟩)
  rw [D.arcCount_eq_card_filter, hU, Finset.card_union_of_disjoint hdisj, hS₁, hS₂]

/-- Vertex-deletion formula for incident degree:
`d(u) = a(D) - a(D[V \ {u}])`. -/
theorem incidentDegree_eq_arcCount_sub_induce [DecidableEq V] (D : Digraph V) (u : V) :
    incidentDegree D u = D.arcCount - (D.induce {x : V | x ≠ u}).arcCount := by
  have h := incidentDegree_add_arcCount_induce_ne D u
  omega

/-- Reversing all arcs preserves `incidentDegree D u`. -/
@[simp] theorem incidentDegree_reverse (D : Digraph V) (u : V) :
    incidentDegree D.reverse u = incidentDegree D u := by
  classical
  rw [incidentDegree_def, incidentDegree_def, reverse_adj, outDegree_reverse, inDegree_reverse,
    add_comm (D.inDegree u) (D.outDegree u)]

/-- Reversing all arcs preserves `loopCount D`. -/
@[simp] theorem loopCount_reverse (D : Digraph V) : loopCount D.reverse = loopCount D := by
  simp only [loopCount_def, reverse_adj]

/-- Digraph isomorphisms preserve `incidentDegree`. -/
theorem Iso.incidentDegree_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (u : V) : incidentDegree E (φ u) = incidentDegree D u := by
  classical
  rw [incidentDegree_def, incidentDegree_def, φ.map_rel_iff, φ.outDegree_eq, φ.inDegree_eq]

/-- Digraph isomorphisms preserve `loopCount`. -/
theorem Iso.loopCount_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : loopCount E = loopCount D := by
  rw [loopCount_def, loopCount_def, ← Set.ncard_image_of_injective _ φ.injective]
  congr 1; ext w
  refine ⟨fun hw ↦ ?_, fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu⟩
  obtain ⟨u, rfl⟩ := φ.surjective w
  exact ⟨u, φ.map_rel_iff.mp hw, rfl⟩

/-- Upper bound on `incidentDegree` when `u` has no self-loop and no 2-cycles incident to `u`. -/
theorem incidentDegree_le_sub_one_of_no_loop_no_twoCycle (D : Digraph V) {u : V}
    (hnoloop : ¬ D.Adj u u) (hno2 : ∀ v : V, v ≠ u → ¬ (D.Adj u v ∧ D.Adj v u)) :
    incidentDegree D u ≤ Fintype.card V - 1 := by
  classical
  rw [incidentDegree_def]
  simp only [hnoloop, ↓reduceIte, outDegree_eq_card_filter, inDegree_eq_card_filter]
  have hdisj : Disjoint (Finset.univ.filter fun w ↦ D.Adj u w)
      (Finset.univ.filter fun v ↦ D.Adj v u) := by
    refine Finset.disjoint_filter.mpr fun v _ huv hvu ↦ ?_
    rcases eq_or_ne v u with rfl | hne
    · exact hnoloop huv
    · exact hno2 v hne ⟨huv, hvu⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  have hsub : (Finset.univ.filter fun w ↦ D.Adj u w) ∪ (Finset.univ.filter fun v ↦ D.Adj v u) ⊆
      Finset.univ.erase u := by
    intro v hv
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq] at hv ⊢
    rcases hv with huv | hvu
    · exact ⟨fun h ↦ hnoloop (h ▸ huv), trivial⟩
    · exact ⟨fun h ↦ hnoloop (h ▸ hvu), trivial⟩
  calc
    #((Finset.univ.filter fun w ↦ D.Adj u w) ∪ (Finset.univ.filter fun v ↦ D.Adj v u))
        ≤ #(Finset.univ.erase u) := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := Finset.card_erase_of_mem (mem_univ u)

/-- In a digraph with `¬ D.Adj u u` and `incidentDegree D u ≥ Fintype.card V`, `u` participates in
at least one directed 2-cycle. -/
theorem exists_twoCycle_of_not_adj_self_of_card_le_incidentDegree (D : Digraph V) {u : V}
    (hnoloop : ¬ D.Adj u u) (hdeg : Fintype.card V ≤ incidentDegree D u) :
    ∃ v : V, v ≠ u ∧ D.Adj u v ∧ D.Adj v u := by
  by_contra hno
  push Not at hno
  have hle := incidentDegree_le_sub_one_of_no_loop_no_twoCycle D hnoloop fun v hne hboth ↦
    hno v hne hboth.1 hboth.2
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

end IncidentDegrees

end Papers.arxiv_2106_00212
