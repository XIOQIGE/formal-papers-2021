module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda, "On
   the difference between proximity and other distance parameters in triangle-free graphs and
   $C_4$-free graphs", arXiv:2106.02500 (v1), https://arxiv.org/abs/2106.02500. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2106_02500.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aouchiche–Hansen Bounds Relating Remoteness, Diameter, and Proximity

This module formalizes the tree-radius and geodesic-transmission lemmas together with the sharp
Aouchiche–Hansen upper bounds and equality characterizations for $\rho(G) - \pi(G)$ and
$\mathrm{diam}(G) - \pi(G)$ cited in Section 1 of Dankelmann and Mafunda, *On the difference
between proximity and other distance parameters in triangle-free graphs and $C_4$-free graphs*
(`arXiv:2106.02500v1`), under standard Lean axioms.

## Main declarations

* Shared tree and transmission lemmas: `graphRadius_tree_le_diam_add_one_div_two`,
  `graphRadius_le_of_le`, `transmission_median_ge_of_diam`, `transmission_pathGraph_mid`.
* Path-endpoint identification graphs: `pathEndpointIdentRel`, `pathEndpointIdentRel_def`,
  `pathEndpointIdentGraph`, `pathEndpointIdentGraph_adj`, `IsPathEndpointIdentification`,
  `isPathEndpointIdentification_def`, `isPathEndpointIdentification_iff`.
* Remoteness minus proximity: `remoteness_sub_proximity_le_aouchiche_hansen`,
  `remoteness_sub_proximity_eq_aouchiche_hansen_iff`.
* Diameter minus proximity: `diam_sub_proximity_le_aouchiche_hansen`,
  `diam_sub_proximity_eq_aouchiche_hansen_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.02500v1`), Section 1:
* `` (lines 122–133): `pathEndpointIdentRel`, `pathEndpointIdentGraph`,
  `IsPathEndpointIdentification`, `remoteness_sub_proximity_le_aouchiche_hansen`,
  `remoteness_sub_proximity_eq_aouchiche_hansen_iff`.
* `` (lines 135–144): `diam_sub_proximity_le_aouchiche_hansen`,
  `diam_sub_proximity_eq_aouchiche_hansen_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. Shared Geodesic and Tree-Radius Helpers -/

section Helpers

private lemma walk_getVert_injOn {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) :
    Set.InjOn p.getVert {i : ℕ | i ≤ p.length} := fun i hi j hj heq ↦ by
  have h := dist_getVert_natAbs_of_walk_length_eq_dist hp hi hj
  rw [heq, G.dist_self] at h; omega

private lemma isPath_of_isSubwalk {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {p : G.Walk u v} {q : G.Walk u' v'} (hp : p.IsPath) (hsub : q.IsSubwalk p) : q.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  exact (SimpleGraph.Walk.isSubwalk_iff_support_isInfix.mp hsub).sublist.nodup hp.support_nodup

private lemma length_add_one_le_card_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length + 1 ≤ Fintype.card V := by
  have := hp.support_nodup.length_le_card
  rw [p.length_support] at this; exact this

/-- Upper bound on the radius of a finite tree in terms of its diameter:
`graphRadius T ≤ (T.diam + 1) / 2`. -/
theorem graphRadius_tree_le_diam_add_one_div_two {V : Type*} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) : graphRadius T ≤ (T.diam + 1) / 2 := by
  classical
  have := Fintype.ofFinite V
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  obtain ⟨P, hPpath, hPlen⟩ := hT.connected.exists_path_of_dist a b
  have hPlen_diam : P.length = T.diam := hPlen.trans hab
  let dT : ℕ := T.diam
  let m : V := P.getVert (dT / 2)
  have hisPath_dist : ∀ {x y : V} (R : T.Walk x y), R.IsPath → R.length = T.dist x y := by
    intro x y R hR
    obtain ⟨R', hR', hR'len⟩ := hT.connected.exists_path_of_dist x y
    exact (congrArg SimpleGraph.Walk.length
      (congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x y).elim ⟨R, hR⟩ ⟨R', hR'⟩))).trans
      hR'len
  have hT_diam_ne_top : T.ediam ≠ ⊤ := hT.connected.ediam_ne_top
  refine graphRadius_le_of_forall_dist_le hT.connected (u := m) fun x ↦ ?_
  obtain ⟨Q, hQpath, hQlen⟩ := hT.connected.exists_path_of_dist x m
  let K : Finset ℕ := (Finset.range (Q.length + 1)).filter (fun k ↦ Q.getVert k ∈ P.support)
  have hKmem : Q.length ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by
      rw [Q.getVert_length]; exact P.getVert_mem_support (dT / 2)⟩
  let k₀ : ℕ := K.min' ⟨Q.length, hKmem⟩
  have hk₀_mem := Finset.min'_mem K ⟨Q.length, hKmem⟩
  have hk₀_le : k₀ ≤ Q.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
  have hk₀_min : ∀ j < k₀, Q.getVert j ∉ P.support := fun j hj hjp ↦ by
    have := Finset.min'_le K j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjp⟩)
    omega
  let z : V := Q.getVert k₀
  obtain ⟨i, hiz, hi_le⟩ :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (Finset.mem_filter.mp hk₀_mem).2
  let Q₀ : T.Walk x z := (Q.take k₀).copy rfl (by simp [z])
  have hQ₀_path : Q₀.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr
    (isPath_of_isSubwalk hQpath (SimpleGraph.Walk.isSubwalk_take Q k₀))
  have hQ₀_len : Q₀.length = k₀ := by
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, Nat.min_eq_left hk₀_le]
  have hQ₀_supp : ∀ w ∈ Q₀.support, w ∈ P.support → w = z := fun w hw hwp ↦ by
    have hw' : w ∈ (Q.take k₀).support := by simpa [Q₀] using hw
    obtain ⟨j, hjw, hj_len⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw'
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hk₀_le] at hj_len
    rcases eq_or_lt_of_le hj_len with rfl | hjlt
    · simpa [SimpleGraph.Walk.take_getVert, z] using hjw.symm
    · exfalso
      have hget : (Q.take k₀).getVert j = Q.getVert j := by
        rw [SimpleGraph.Walk.take_getVert]; simp [hjlt.le]
      rw [← hjw, hget] at hwp
      exact hk₀_min j hjlt hwp
  have hQ₀_dist : T.dist x z = k₀ := by
    have h := SimpleGraph.length_eq_dist_of_subwalk hQlen (SimpleGraph.Walk.isSubwalk_take Q k₀)
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hk₀_le] at h; exact h.symm
  have hconcat_le : ∀ {y : V} (P' : T.Walk z y),
      P'.IsPath → P'.support ⊆ P.support → k₀ + P'.length ≤ dT := fun {y} P' hP'path hP'sub ↦ by
    have happ : (Q₀.append P').IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.Nodup.append hQ₀_path.support_nodup hP'path.support_nodup.tail ?_
      intro w hwQ hwP
      have hwz : w = z := hQ₀_supp w hwQ (hP'sub (List.mem_of_mem_tail hwP))
      subst hwz
      have hnd := hP'path.support_nodup
      rw [← P'.cons_tail_support, List.nodup_cons] at hnd
      exact hnd.1 hwP
    have h1 := hisPath_dist (Q₀.append P') happ
    rw [SimpleGraph.Walk.length_append, hQ₀_len] at h1
    exact h1 ▸ T.dist_le_diam hT_diam_ne_top
  have hiz' : P.getVert i = z := hiz
  let P₁ : T.Walk z a := ((P.take i).reverse).copy (by simp [hiz']) rfl
  have hxa : k₀ + i ≤ dT := by
    have h := hconcat_le P₁
      (by rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_reverse_iff]
          exact isPath_of_isSubwalk hPpath (SimpleGraph.Walk.isSubwalk_take P i))
      (fun w hw ↦ by
        have hw' : w ∈ (P.take i).reverse.support := by simpa [P₁] using hw
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw'
        exact (SimpleGraph.Walk.isSubwalk_take P i).support_subset hw')
    rwa [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.take_length, Nat.min_eq_left hi_le] at h
  let P₂ : T.Walk z b := (P.drop i).copy (by simp [hiz']) rfl
  have hxb : k₀ + (dT - i) ≤ dT := by
    have h := hconcat_le P₂
      (by rw [SimpleGraph.Walk.isPath_copy]
          exact isPath_of_isSubwalk hPpath (SimpleGraph.Walk.isSubwalk_drop P i))
      (fun w hw ↦ by
        have hw' : w ∈ (P.drop i).support := by simpa [P₂] using hw
        exact (SimpleGraph.Walk.isSubwalk_drop P i).support_subset hw')
    rwa [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, hPlen_diam] at h
  have hzm : T.dist z m = Int.natAbs ((i : ℤ) - (dT / 2 : ℕ)) := by
    have h := dist_getVert_natAbs_of_walk_length_eq_dist (i := i) (j := dT / 2) hPlen hi_le
      (by rw [hPlen_diam]; exact Nat.div_le_self dT 2)
    simpa [dT, m, hiz'] using h
  have htri : T.dist m x ≤ T.dist x z + T.dist z m := by
    rw [T.dist_comm (u := m) (v := x)]; exact hT.connected.dist_triangle
  omega

/-- Monotonicity of `graphRadius` under connected spanning subgraphs. -/
theorem graphRadius_le_of_le {V : Type*} [Finite V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.Connected) : graphRadius G ≤ graphRadius T := by
  have hG : G.Connected := hT.mono hTG
  obtain ⟨m, _, hm⟩ := exists_mem_center_eccent_eq_graphRadius hT
  refine graphRadius_le_of_forall_dist_le hG (u := m) fun x ↦ ?_
  have h1 : (T.dist m x : ℕ∞) ≤ (graphRadius T : ℕ∞) := by
    rw [← hm, (hT m x).coe_dist_eq_edist]; exact T.edist_le_eccent
  exact ((hT m x).dist_anti hTG).trans (Nat.cast_le.mp h1)


end Helpers

/-! ### 2. Theorem 1.1: Remoteness minus Proximity (Aouchiche–Hansen) -/

section RemotenessSubProximityAH

/-- Symmetric relation on `Fin p ⊕ W` identifying the last path vertex `⟨p - 1, _⟩` with
`w₀ : W`. -/
def pathEndpointIdentRel (p : ℕ) (hp : 1 ≤ p) {W : Type*} (w₀ : W)
    (a b : Fin p ⊕ W) : Prop :=
  (a = .inl ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ ∧ b = .inr w₀) ∨
    (a = .inr w₀ ∧ b = .inl ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩)

/-- Definitional expansion of `pathEndpointIdentRel`. -/
theorem pathEndpointIdentRel_def (p : ℕ) (hp : 1 ≤ p) {W : Type*} (w₀ : W)
    (a b : Fin p ⊕ W) :
    pathEndpointIdentRel p hp w₀ a b =
      ((a = .inl ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ ∧ b = .inr w₀) ∨
        (a = .inr w₀ ∧ b = .inl ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩)) := rfl

/-- Graph obtained from a path $P_p$ (`1 ≤ p`) and a graph $H$ on $W$ by identifying the endpoint
`p - 1` of $P_p$ with `w₀ : W`. -/
def pathEndpointIdentGraph (p : ℕ) (hp : 1 ≤ p) {W : Type*} (H : SimpleGraph W) (w₀ : W) :
    SimpleGraph (Quot (pathEndpointIdentRel p hp w₀)) where
  Adj x y := x ≠ y ∧ ∃ a b : Fin p ⊕ W,
    Quot.mk (pathEndpointIdentRel p hp w₀) a = x ∧
      Quot.mk (pathEndpointIdentRel p hp w₀) b = y ∧
      (match a, b with
      | .inl i, .inl j => (SimpleGraph.pathGraph p).Adj i j
      | .inr u, .inr v => H.Adj u v
      | _, _ => False)
  symm := ⟨fun _ _ ⟨hne, a, b, ha, hb, hab⟩ ↦ ⟨hne.symm, b, a, hb, ha, by
    cases a <;> cases b <;> simp_all [SimpleGraph.adj_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `pathEndpointIdentGraph`. -/
@[simp, grind =] theorem pathEndpointIdentGraph_adj (p : ℕ) (hp : 1 ≤ p) {W : Type*}
    (H : SimpleGraph W) (w₀ : W) (x y : Quot (pathEndpointIdentRel p hp w₀)) :
    (pathEndpointIdentGraph p hp H w₀).Adj x y ↔
      x ≠ y ∧ ∃ a b : Fin p ⊕ W,
        Quot.mk (pathEndpointIdentRel p hp w₀) a = x ∧
          Quot.mk (pathEndpointIdentRel p hp w₀) b = y ∧
          (match a, b with
          | .inl i, .inl j => (SimpleGraph.pathGraph p).Adj i j
          | .inr u, .inr v => H.Adj u v
          | _, _ => False) := Iff.rfl

/-- Predicate asserting that `G` is obtained from a path $P_{\lceil n/2 \rceil}$ and a connected
graph $H$ on $\lfloor n/2 \rfloor + 1$ vertices by identifying an endpoint of the path with a
vertex of $H$. -/
def IsPathEndpointIdentification {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (h1 : 1 ≤ (n + 1) / 2) (H : SimpleGraph (Fin (n / 2 + 1))) (w₀ : Fin (n / 2 + 1)),
    H.Connected ∧ Nonempty (G ≃g pathEndpointIdentGraph ((n + 1) / 2) h1 H w₀)

/-- Definitional expansion of `IsPathEndpointIdentification`. -/
theorem isPathEndpointIdentification_def {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    IsPathEndpointIdentification G n =
      (∃ (h1 : 1 ≤ (n + 1) / 2) (H : SimpleGraph (Fin (n / 2 + 1))) (w₀ : Fin (n / 2 + 1)),
        H.Connected ∧ Nonempty (G ≃g pathEndpointIdentGraph ((n + 1) / 2) h1 H w₀)) := rfl

/-- Logical characterization of `IsPathEndpointIdentification`. -/
@[simp, grind =] theorem isPathEndpointIdentification_iff {V : Type*} (G : SimpleGraph V)
    (n : ℕ) :
    IsPathEndpointIdentification G n ↔
      ∃ (h1 : 1 ≤ (n + 1) / 2) (H : SimpleGraph (Fin (n / 2 + 1))) (w₀ : Fin (n / 2 + 1)),
        H.Connected ∧ Nonempty (G ≃g pathEndpointIdentGraph ((n + 1) / 2) h1 H w₀) := Iff.rfl

private lemma quot_mk_pathEndpointIdentRel_eq {p : ℕ} {hp : 1 ≤ p} {W : Type*} {w₀ : W}
    {a b : Fin p ⊕ W} :
    Quot.mk (pathEndpointIdentRel p hp w₀) a = Quot.mk (pathEndpointIdentRel p hp w₀) b ↔
      a = b ∨ pathEndpointIdentRel p hp w₀ a b := by
  constructor
  · intro h
    have heqv : Relation.EqvGen (pathEndpointIdentRel p hp w₀) a b := Quot.eq.mp h
    clear h
    induction heqv with
    | rel _ _ hr => exact Or.inr hr
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih2 with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [pathEndpointIdentRel]
  · rintro (rfl | hr) <;> [exact rfl; exact Quot.sound hr]

private def pathEndpointFlatGraph (p : ℕ) {W : Type*} (H : SimpleGraph W) (w₀ : W) :
    SimpleGraph (Fin (p - 1) ⊕ W) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inl i, .inr w => i.val + 1 = p - 1 ∧ w = w₀
    | .inr w, .inl i => w = w₀ ∧ i.val + 1 = p - 1
    | .inr u, .inr v => H.Adj u v
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp_all [or_comm, and_comm, SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    cases x with | inl _ => dsimp only at h; omega | inr u => exact H.loopless.irrefl u h⟩

private def pathEndpointFlatIso (p : ℕ) (hp : 1 ≤ p) {W : Type*} (H : SimpleGraph W)
    (w₀ : W) :
    pathEndpointFlatGraph p H w₀ ≃g pathEndpointIdentGraph p hp H w₀ where
  toFun x := match x with
    | .inl i => Quot.mk _ (.inl ⟨i.val, by omega⟩) | .inr w => Quot.mk _ (.inr w)
  invFun := Quot.lift (fun x ↦ match x with
    | .inl i => if h : i.val < p - 1 then .inl ⟨i.val, h⟩ else .inr w₀ | .inr w => .inr w)
    (fun a b hr ↦ by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  left_inv x := by cases x with | inl i => simp [i.isLt] | inr _ => rfl
  right_inv x := by
    induction x using Quot.ind with
    | _ a =>
      cases a with
      | inl i =>
        dsimp only; split_ifs with hi
        · rfl
        · have hi' : i = ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ := by
            apply Fin.ext; change i.val = p - 1; have := i.isLt; omega
          rw [hi']
          have hrel : pathEndpointIdentRel p hp w₀ (.inl ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩)
              (.inr w₀) := Or.inl ⟨rfl, rfl⟩
          exact (Quot.sound hrel).symm
      | inr _ => rfl
  map_rel_iff' {x y} := by
    let last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
    have hq_inl : ∀ {a} {i : Fin (p - 1)}, Quot.mk (pathEndpointIdentRel p hp w₀) a =
        Quot.mk (pathEndpointIdentRel p hp w₀) (.inl ⟨i.val, by omega⟩) →
        a = .inl ⟨i.val, by omega⟩ := fun {a} {i} h ↦ by
      rw [quot_mk_pathEndpointIdentRel_eq] at h
      rcases h with rfl | ⟨_, h2⟩ | ⟨_, h2⟩
      · rfl
      · simp at h2
      · exfalso; have hv := congrArg Fin.val (Sum.inl.inj h2); dsimp at hv; omega
    have hq_inr : ∀ {a} {w : W}, Quot.mk (pathEndpointIdentRel p hp w₀) a =
        Quot.mk (pathEndpointIdentRel p hp w₀) (.inr w) →
        a = .inr w ∨ (a = .inl last ∧ w = w₀) := fun {a} {w} h ↦ by
      rw [quot_mk_pathEndpointIdentRel_eq] at h
      rcases h with rfl | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, by cases h2; rfl⟩
      · simp at h2
    constructor
    · rintro ⟨hne, a, b, ha, hb, hab⟩
      cases x with
      | inl i =>
        obtain rfl := hq_inl ha
        cases y with
        | inl j =>
          obtain rfl := hq_inl hb; have hadj := SimpleGraph.pathGraph_adj.mp hab; exact hadj
        | inr w =>
          rcases hq_inr hb with rfl | ⟨rfl, rfl⟩
          · exact False.elim hab
          · have hadj := SimpleGraph.pathGraph_adj.mp hab
            dsimp [last] at hadj; exact ⟨by omega, rfl⟩
      | inr u =>
        cases y with
        | inl j =>
          obtain rfl := hq_inl hb
          rcases hq_inr ha with rfl | ⟨rfl, rfl⟩
          · exact False.elim hab
          · have hadj := SimpleGraph.pathGraph_adj.mp hab
            dsimp [last] at hadj; exact ⟨rfl, by omega⟩
        | inr v =>
          rcases hq_inr ha with rfl | ⟨rfl, rfl⟩ <;> rcases hq_inr hb with rfl | ⟨rfl, rfl⟩ <;>
            first | exact hab | exact False.elim hab | exact absurd rfl hne
    · intro h
      have hmk_ne : ∀ (i : Fin (p - 1)) (w : W),
          Quot.mk (pathEndpointIdentRel p hp w₀) (.inl ⟨i.val, by omega⟩) ≠
            Quot.mk (pathEndpointIdentRel p hp w₀) (.inr w) := fun i w hq ↦ by
        rcases hq_inr hq with h' | ⟨h', _⟩
        · exact Sum.inl_ne_inr h'
        · have hv := congrArg Fin.val (Sum.inl.inj h'); dsimp [last] at hv; omega
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          dsimp only [pathEndpointFlatGraph] at h
          refine ⟨fun hq ↦ ?_, .inl ⟨i.val, by omega⟩, .inl ⟨j.val, by omega⟩, rfl, rfl,
            SimpleGraph.pathGraph_adj.mpr h⟩
          have hv := congrArg Fin.val (Sum.inl.inj (hq_inl hq)); dsimp at hv; omega
        | inr w =>
          rcases h with ⟨hi, hw⟩; rw [hw]
          exact ⟨hmk_ne i w₀, .inl ⟨i.val, by omega⟩, .inl last, rfl,
            Quot.sound (Or.inl ⟨rfl, rfl⟩), SimpleGraph.pathGraph_adj.mpr (Or.inl hi)⟩
      | inr u =>
        cases y with
        | inl j =>
          rcases h with ⟨hu, hj⟩; rw [hu]
          exact ⟨(hmk_ne j w₀).symm, .inl last, .inl ⟨j.val, by omega⟩,
            Quot.sound (Or.inl ⟨rfl, rfl⟩), rfl, SimpleGraph.pathGraph_adj.mpr (Or.inr hj)⟩
        | inr v =>
          refine ⟨fun hq ↦ H.ne_of_adj h ?_, .inr u, .inr v, rfl, rfl, h⟩
          rcases hq_inr hq with h' | ⟨h', _⟩
          · exact Sum.inr.inj h'
          · exact absurd h' Sum.inr_ne_inl

private lemma walk_pathEndpointFlatGraph_inl_inr (p : ℕ) {W : Type*} (H : SimpleGraph W)
    (w₀ : W) :
    ∀ d k (hk : k < p - 1), p - 1 - k = d →
      ∃ q : (pathEndpointFlatGraph p H w₀).Walk (.inl ⟨k, hk⟩) (.inr w₀), q.length = d
  | 0, k, hk, hd => by omega
  | 1, k, hk, hd =>
    ⟨SimpleGraph.Walk.cons (show (pathEndpointFlatGraph p H w₀).Adj (.inl ⟨k, hk⟩) (.inr w₀) from
      ⟨by dsimp; omega, rfl⟩) .nil, by simp⟩
  | d + 2, k, hk, hd => by
    have hk1 : k + 1 < p - 1 := by omega
    obtain ⟨q, hq⟩ := walk_pathEndpointFlatGraph_inl_inr p H w₀ (d + 1) (k + 1) hk1 (by omega)
    exact ⟨SimpleGraph.Walk.cons
      (show (pathEndpointFlatGraph p H w₀).Adj (.inl ⟨k, hk⟩) (.inl ⟨k + 1, hk1⟩) from Or.inl rfl)
      q, by simp [hq]⟩

private lemma walk_pathEndpointFlatGraph_inl_inl (p : ℕ) {W : Type*} (H : SimpleGraph W)
    (w₀ : W) (i j : Fin (p - 1)) :
    ∃ q : (pathEndpointFlatGraph p H w₀).Walk (.inl i) (.inl j),
      q.length = Nat.dist i.val j.val := by
  have hle : ∀ (d : ℕ) (a b : Fin (p - 1)), a.val ≤ b.val → b.val - a.val = d →
      ∃ q : (pathEndpointFlatGraph p H w₀).Walk (.inl a) (.inl b), q.length = d := by
    intro d
    induction d with
    | zero => intro a b hab hsub; obtain rfl : a = b := Fin.ext (by omega); exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro a b hab hsub
      have ha1 : a.val + 1 < p - 1 := by omega
      obtain ⟨q, hq⟩ := ih ⟨a.val + 1, ha1⟩ b (by dsimp; omega) (by dsimp; omega)
      exact ⟨SimpleGraph.Walk.cons
        (show (pathEndpointFlatGraph p H w₀).Adj (.inl a) (.inl ⟨a.val + 1, ha1⟩) from Or.inl rfl)
        q, by simp [hq]⟩
  rcases le_total i.val j.val with hij | hji
  · obtain ⟨q, hq⟩ := hle (j.val - i.val) i j hij rfl; exact ⟨q, by rw [hq, Nat.dist]; omega⟩
  · obtain ⟨q, hq⟩ := hle (i.val - j.val) j i hji rfl
    exact ⟨q.reverse, by rw [SimpleGraph.Walk.length_reverse, hq, Nat.dist]; omega⟩

private lemma dist_pathEndpointFlatGraph_inl_lower (p : ℕ) {W : Type*} (H : SimpleGraph W)
    (w₀ : W) (i : Fin (p - 1)) (z : Fin (p - 1) ⊕ W)
    (q : (pathEndpointFlatGraph p H w₀).Walk (.inl i) z) :
    (match z with | .inl k => Nat.dist i.val k.val | .inr w => (p - 1 - i.val) + H.dist w₀ w) ≤
      q.length := by
  let pot : Fin (p - 1) ⊕ W → ℕ
    | .inl k => Nat.dist i.val k.val | .inr w => (p - 1 - i.val) + H.dist w₀ w
  have hstep : ∀ a b, (pathEndpointFlatGraph p H w₀).Adj a b → pot b ≤ pot a + 1 := fun a b hab ↦ by
    cases a with
    | inl a => cases b with
      | inl b =>
        dsimp [pot]; dsimp only [pathEndpointFlatGraph] at hab; rw [Nat.dist, Nat.dist]; omega
      | inr b => rcases hab with ⟨ha, rfl⟩; dsimp [pot]; rw [H.dist_self, add_zero, Nat.dist]; omega
    | inr a => cases b with
      | inl b => rcases hab with ⟨rfl, hb⟩; dsimp [pot]; rw [H.dist_self, add_zero, Nat.dist]; omega
      | inr b => have := hab.diff_dist_adj (u := w₀); dsimp [pot] at *; omega
  have hwalk : ∀ u z (q' : (pathEndpointFlatGraph p H w₀).Walk u z), pot z ≤ pot u + q'.length := by
    intro u z q'
    induction q' with
    | nil => omega
    | cons hadj _ ih => have := hstep _ _ hadj; simp only [SimpleGraph.Walk.length_cons]; omega
  have hpot0 : pot (.inl i) = 0 := by simp [pot, Nat.dist]
  have hres := hwalk (.inl i) z q
  rw [hpot0, zero_add] at hres
  cases z <;> simpa [pot] using hres

private lemma dist_pathEndpointFlatGraph_inl_inl (p : ℕ) {W : Type*} (H : SimpleGraph W)
    (w₀ : W) (i j : Fin (p - 1)) :
    (pathEndpointFlatGraph p H w₀).dist (.inl i) (.inl j) = Nat.dist i.val j.val := by
  obtain ⟨q, hq⟩ := walk_pathEndpointFlatGraph_inl_inl p H w₀ i j
  obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
  exact le_antisymm ((SimpleGraph.dist_le q).trans_eq hq)
    (hq' ▸ dist_pathEndpointFlatGraph_inl_lower p H w₀ i (.inl j) q')

private lemma dist_pathEndpointFlatGraph_inl_inr (p : ℕ) {W : Type*} {H : SimpleGraph W}
    (hH : H.Connected) (w₀ : W) (i : Fin (p - 1)) (w : W) :
    (pathEndpointFlatGraph p H w₀).dist (.inl i) (.inr w) = (p - 1 - i.val) + H.dist w₀ w := by
  let f : H →g pathEndpointFlatGraph p H w₀ := ⟨Sum.inr, fun h ↦ h⟩
  obtain ⟨q₁, hq₁⟩ := walk_pathEndpointFlatGraph_inl_inr p H w₀ (p - 1 - i.val) i.val i.isLt rfl
  obtain ⟨q₂, hq₂⟩ := hH.exists_walk_length_eq_dist w₀ w
  let q := q₁.append (q₂.map f)
  obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
  exact le_antisymm ((SimpleGraph.dist_le q).trans_eq (by simp [q, hq₁, hq₂]))
    (hq' ▸ dist_pathEndpointFlatGraph_inl_lower p H w₀ i (.inr w) q')

private lemma dist_pathEndpointFlatGraph_inr_inr (p : ℕ) {W : Type*} {H : SimpleGraph W}
    (hH : H.Connected) (w₀ u v : W) :
    (pathEndpointFlatGraph p H w₀).dist (.inr u) (.inr v) = H.dist u v := by
  let f : H →g pathEndpointFlatGraph p H w₀ := ⟨Sum.inr, fun h ↦ h⟩
  let pot : Fin (p - 1) ⊕ W → ℕ | .inl _ => H.dist u w₀ | .inr z => H.dist u z
  have hstep : ∀ a b, (pathEndpointFlatGraph p H w₀).Adj a b → pot b ≤ pot a + 1 := fun a b hab ↦ by
    cases a <;> cases b
    · dsimp [pot]; omega
    · rcases hab with ⟨_, rfl⟩; dsimp [pot]; omega
    · rcases hab with ⟨rfl, _⟩; dsimp [pot]; omega
    · have := hab.diff_dist_adj (u := u); dsimp [pot] at *; omega
  have hwalk : ∀ x z (q : (pathEndpointFlatGraph p H w₀).Walk x z), pot z ≤ pot x + q.length := by
    intro x z q
    induction q with
    | nil => omega
    | cons hadj _ ih => have := hstep _ _ hadj; simp only [SimpleGraph.Walk.length_cons]; omega
  have hup : (pathEndpointFlatGraph p H w₀).dist (.inr u) (.inr v) ≤ H.dist u v := by
    change (pathEndpointFlatGraph p H w₀).dist (f u) (f v) ≤ H.dist u v
    exact f.dist_le (hH u v)
  obtain ⟨q, hq⟩ := ((hH u v).map f).exists_walk_length_eq_dist
  have hres := hwalk (.inr u) (.inr v) q
  dsimp only [pot, f] at hres
  rw [H.dist_self, zero_add, hq] at hres
  exact le_antisymm hup hres

private lemma remoteness_sub_proximity_rhs_mul {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 1) *
        (if Odd n then ((n : ℝ) - 1) / 4 else ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4)) =
      (((n / 2) * ((n - 1) / 2) : ℕ) : ℝ) := by
  split_ifs with hodd
  · obtain ⟨k, rfl⟩ := hodd
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega]
    push_cast; ring
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    rw [show (k + k) / 2 = k by omega, show (k + k - 1) / 2 = k - 1 by omega,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    push_cast
    have hne' : (k : ℝ) + (k : ℝ) - 1 ≠ 0 := by linarith
    have heq1 : ((k : ℝ) + (k : ℝ) - 1) * (((k : ℝ) + (k : ℝ) - 1) / 4 -
        1 / (4 * ((k : ℝ) + (k : ℝ)) - 4)) =
        (((k : ℝ) + (k : ℝ) - 1) * ((k : ℝ) + (k : ℝ) - 1)) / 4 -
          ((k : ℝ) + (k : ℝ) - 1) / (4 * ((k : ℝ) + (k : ℝ) - 1)) := by ring
    have heq2 : ((k : ℝ) + (k : ℝ) - 1) / (4 * ((k : ℝ) + (k : ℝ) - 1)) = 1 / 4 := by
      rw [show (4 : ℝ) * ((k : ℝ) + (k : ℝ) - 1) = ((k : ℝ) + (k : ℝ) - 1) * 4 by ring,
        div_mul_cancel_left₀ hne' 4, one_div]
    rw [heq1, heq2]; ring

private lemma margin_median_geodesic_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) (hconn : G.Connected)
    (hcard : Fintype.card V = n) (v u : V)
    {P : G.Walk v u} (hPpath : P.IsPath) (hPlen : P.length = G.dist v u) :
    let d := G.dist v u
    let S : Finset V := (Finset.range (d + 1)).image P.getVert
    d ≤ n - 1 ∧ #S = d + 1 ∧
      (G.transmission v : ℤ) - G.transmission u =
        (totalDistOn G v Sᶜ : ℤ) - totalDistOn G u Sᶜ ∧
      (totalDistOn G v Sᶜ : ℤ) - totalDistOn G u Sᶜ ≤ (d : ℤ) * (#Sᶜ : ℤ) ∧
      #Sᶜ = n - 1 - d ∧
      d * (n - 1 - d) ≤ (n / 2) * ((n - 1) / 2) := by
  intro d S
  have hd_le : d ≤ n - 1 := by have := length_add_one_le_card_of_isPath hPpath; omega
  have hS_inj : Set.InjOn P.getVert (Finset.range (d + 1) : Set ℕ) := fun i hi j hj heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact walk_getVert_injOn hPlen (by dsimp only [d] at hi; rw [hPlen]; exact Nat.le_of_lt_succ hi)
      (by dsimp only [d] at hj; rw [hPlen]; exact Nat.le_of_lt_succ hj) heq
  have hS_card : #S = d + 1 := by rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have hsum_eq : totalDistOn G v S = totalDistOn G u S := by
    have hv : totalDistOn G v S = ∑ i ∈ Finset.range (d + 1), i := by
      rw [totalDistOn_def, Finset.sum_image hS_inj]
      exact Finset.sum_congr rfl fun i hi ↦
        dist_start_getVert_of_walk_length_eq_dist hPlen
          (by rw [Finset.mem_range] at hi; rw [hPlen]; omega)
    have hu : totalDistOn G u S = ∑ i ∈ Finset.range (d + 1), (d - i) := by
      rw [totalDistOn_def, Finset.sum_image hS_inj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have := dist_end_getVert_of_walk_length_eq_dist hPlen (by rw [hPlen]; omega : i ≤ P.length)
      rwa [hPlen] at this
    rw [hv, hu, ← Finset.sum_range_reflect (fun i ↦ i) (d + 1)]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; omega
  have hsplit_v := transmission_eq_totalDistOn_add_of_compl G v
    (X := S) (Y := Sᶜ) disjoint_compl_right (by simp)
  have hsplit_u := transmission_eq_totalDistOn_add_of_compl G u
    (X := S) (Y := Sᶜ) disjoint_compl_right (by simp)
  have hcompl_card : #Sᶜ = n - 1 - d := by rw [Finset.card_compl, hcard, hS_card]; omega
  have hcompl_le : (totalDistOn G v Sᶜ : ℤ) - totalDistOn G u Sᶜ ≤ (d : ℤ) * (#Sᶜ : ℤ) := by
    rw [totalDistOn_def, totalDistOn_def, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc ∑ w ∈ Sᶜ, ((G.dist v w : ℤ) - G.dist u w)
        ≤ ∑ _w ∈ Sᶜ, (d : ℤ) := Finset.sum_le_sum fun w _ ↦ by
          have := hconn.dist_triangle (u := v) (v := u) (w := w); dsimp only [d]; omega
      _ = (d : ℤ) * (#Sᶜ : ℤ) := by simp [mul_comm]
  have hprod : d * (n - 1 - d) ≤ (n / 2) * ((n - 1) / 2) := by
    dsimp only [d] at hd_le ⊢
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k) / 2 = k by omega, show (k + k - 1) / 2 = k - 1 by omega]
      have hrew : ((k + k - 1 - G.dist v u : ℕ) : ℤ) = 2 * k - 1 - G.dist v u := by
        zify [hd_le, show 1 ≤ k + k from by omega]; ring
      have hrew2 : ((k - 1 : ℕ) : ℤ) = k - 1 := by zify [show 1 ≤ k from by omega]
      zify; rw [hrew, hrew2]
      rcases le_or_gt (G.dist v u) k with hdk | hkd
      · rcases eq_or_lt_of_le hdk with rfl | hltk
        · ring_nf; exact le_rfl
        · nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - G.dist v u by omega)
            (show 0 ≤ (k : ℤ) - 1 - G.dist v u by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ (G.dist v u : ℤ) - k by omega)
          (show 0 ≤ (G.dist v u : ℤ) - (k - 1) by omega)]
    · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega]
      have hrew : ((2 * k + 1 - 1 - G.dist v u : ℕ) : ℤ) = 2 * k - G.dist v u := by
        rw [show 2 * k + 1 - 1 = 2 * k by omega]; zify [show G.dist v u ≤ 2 * k by omega]
      zify; rw [hrew]; nlinarith [sq_nonneg ((k : ℤ) - G.dist v u)]
  exact ⟨hd_le, hS_card, by omega, hcompl_le, hcompl_card, hprod⟩

/-- Upper bound for remoteness minus proximity on finite connected graphs of order $n \ge 3$
(Aouchiche–Hansen). -/
theorem remoteness_sub_proximity_le_aouchiche_hansen
    {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    (hconn : G.Connected) (hcard : Fintype.card V = n) :
    remoteness G - proximity G ≤
      if Odd n then ((n : ℝ) - 1) / 4 else ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hv⟩ := exists_avgDist_eq_remoteness G
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  rw [← hv, ← hu, avgDist_sub_avgDist, hcard]
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hden, mul_comm, remoteness_sub_proximity_rhs_mul hn]
  obtain ⟨P, hPpath, hPlen⟩ := hconn.exists_path_of_dist v u
  obtain ⟨_, _, htr, hle, hcc, hprod⟩ :=
    margin_median_geodesic_bound G hn hconn hcard v u hPpath hPlen
  have hfin : G.transmission v ≤ G.transmission u + (n / 2) * ((n - 1) / 2) := by
    have h1 : (G.dist v u : ℤ) * ↑((Finset.image P.getVert (Finset.range (G.dist v u + 1)))ᶜ.card) =
        ((G.dist v u * (n - 1 - G.dist v u) : ℕ) : ℤ) := by rw [hcc]; push_cast; rfl
    have h2 : ((G.dist v u * (n - 1 - G.dist v u) : ℕ) : ℤ) ≤ ((n / 2) * ((n - 1) / 2) : ℕ) := by
      exact_mod_cast hprod
    omega
  have hfin_r : (G.transmission v : ℝ) ≤
      (G.transmission u : ℝ) + (((n / 2) * ((n - 1) / 2) : ℕ) : ℝ) := by exact_mod_cast hfin
  linarith

/-- Equality characterization for `remoteness_sub_proximity_le_aouchiche_hansen`
(Aouchiche–Hansen). -/
theorem remoteness_sub_proximity_eq_aouchiche_hansen_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    (hconn : G.Connected) (hcard : Fintype.card V = n) :
    remoteness G - proximity G =
      (if Odd n then ((n : ℝ) - 1) / 4 else ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4)) ↔
      IsPathEndpointIdentification G n := by
  classical
  constructor
  · intro heq
    have : Nonempty V := hconn.nonempty
    obtain ⟨v, hv⟩ := exists_avgDist_eq_remoteness G
    obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have htr_eq : G.transmission v = G.transmission u + (n / 2) * ((n - 1) / 2) := by
      have h1 : avgDist G v - avgDist G u =
          if Odd n then ((n : ℝ) - 1) / 4 else ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4) := by
        rw [hv, hu, heq]
      rw [avgDist_sub_avgDist, hcard] at h1
      have h2 := congrArg (((n : ℝ) - 1) * ·) h1
      rw [mul_div_cancel₀ _ hden.ne', remoteness_sub_proximity_rhs_mul hn] at h2
      have h2' : (G.transmission v : ℝ) =
          (G.transmission u : ℝ) + (((n / 2) * ((n - 1) / 2) : ℕ) : ℝ) := by linarith
      exact_mod_cast h2'
    let d := G.dist v u
    obtain ⟨P, hPpath, hPlen⟩ := hconn.exists_path_of_dist v u
    have hPlen_d : P.length = d := hPlen
    let S : Finset V := (Finset.range (d + 1)).image P.getVert
    obtain ⟨hd_le, hS_card, htr, hcompl_le, hcompl_card, hprod_le⟩ :=
      margin_median_geodesic_bound G hn hconn hcard v u hPpath hPlen
    change (G.transmission v : ℤ) - G.transmission u =
        (totalDistOn G v Sᶜ : ℤ) - totalDistOn G u Sᶜ at htr
    change (totalDistOn G v Sᶜ : ℤ) - totalDistOn G u Sᶜ ≤ (d : ℤ) * (#Sᶜ : ℤ) at hcompl_le
    change #Sᶜ = n - 1 - d at hcompl_card
    change d * (n - 1 - d) ≤ (n / 2) * ((n - 1) / 2) at hprod_le
    have hcompl_eq : (totalDistOn G v Sᶜ : ℤ) - totalDistOn G u Sᶜ = (d : ℤ) * (#Sᶜ : ℤ) := by
      have h2 : (d : ℤ) * (#Sᶜ : ℤ) = ((d * (n - 1 - d) : ℕ) : ℤ) := by
        rw [hcompl_card]; push_cast; rfl
      have h3 : ((d * (n - 1 - d) : ℕ) : ℤ) ≤ ((n / 2) * ((n - 1) / 2) : ℕ) := by
        exact_mod_cast hprod_le
      omega
    have hprod_eq : d * (n - 1 - d) = (n / 2) * ((n - 1) / 2) := by
      have h2 : (d : ℤ) * (#Sᶜ : ℤ) = ((d * (n - 1 - d) : ℕ) : ℤ) := by
        rw [hcompl_card]; push_cast; rfl
      omega
    have hw_dist : ∀ w ∈ Sᶜ, G.dist v w = d + G.dist u w := by
      have hsum_sc : ∑ w ∈ Sᶜ, ((G.dist v w : ℤ) - G.dist u w) = ∑ _w ∈ Sᶜ, (d : ℤ) := by
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← totalDistOn_def,
          ← totalDistOn_def, hcompl_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hpoint := (Finset.sum_eq_sum_iff_of_le (s := Sᶜ)
        (f := fun w ↦ (G.dist v w : ℤ) - G.dist u w) (g := fun _ ↦ (d : ℤ))
        (fun w _ ↦ by have := hconn.dist_triangle (u := v) (v := u) (w := w); omega)).mp hsum_sc
      intro w hw; have := hpoint w hw; omega
    let p : ℕ := (n + 1) / 2
    have hp1 : 1 ≤ p := by omega
    let k₀ : ℕ := p - 1
    have hd_cases : d = k₀ ∨ (Even n ∧ d = p) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show (k + k) / 2 = k by omega, show (k + k - 1) / 2 = k - 1 by omega] at hprod_eq
        have hmul_eq : (d : ℤ) * ((k + k - 1 : ℕ) - d) = (k : ℤ) * (k - 1 : ℕ) := by
          exact_mod_cast hprod_eq
        zify [hd_le, show 1 ≤ k from by omega, show 1 ≤ k + k from by omega] at hmul_eq
        have hcases := sq_eq_one_iff.mp (by linarith : (2 * (d : ℤ) - (2 * k - 1)) ^ 2 = 1)
        have hk₀ : k₀ = k - 1 := by dsimp [k₀, p]; omega
        have hp' : p = k := by dsimp [p]; omega
        rcases (by omega : d = k - 1 ∨ d = k) with hdk | hdk
        · exact Or.inl (by omega)
        · exact Or.inr ⟨⟨k, rfl⟩, by omega⟩
      · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega] at hprod_eq
        have hmul_eq : (d : ℤ) * ((2 * k + 1 - 1 : ℕ) - d) = (k : ℤ) * k := by
          exact_mod_cast hprod_eq
        rw [show 2 * k + 1 - 1 = 2 * k by omega] at hmul_eq
        have hdk_le : d ≤ 2 * k := by omega
        zify [hdk_le] at hmul_eq
        have h0 := sq_eq_zero_iff.mp (by linarith : ((d : ℤ) - k) ^ 2 = 0)
        have hk₀ : k₀ = k := by dsimp [k₀, p]; omega
        exact Or.inl (by omega)
    have hk₀_le_d : k₀ ≤ d := by rcases hd_cases with h | ⟨_, h⟩ <;> omega
    let Hset : Set V :=
      {z : V | z ∉ S} ∪ {z : V | ∃ i : ℕ, k₀ ≤ i ∧ i ≤ d ∧ z = P.getVert i}
    have hPd_eq : P.getVert d = u := by rw [← hPlen_d, P.getVert_length]
    have hw₀_mem : P.getVert k₀ ∈ Hset := Or.inr ⟨k₀, le_rfl, hk₀_le_d, rfl⟩
    have hu_mem : u ∈ Hset := Or.inr ⟨d, hk₀_le_d, le_rfl, hPd_eq.symm⟩
    have hHset_disj_inl : ∀ (i : Fin (p - 1)), P.getVert i.val ∉ Hset := fun i hi ↦ by
      rcases hi with hiS | ⟨j, hj1, hj2, hEq⟩
      · exact hiS (Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr (by omega), rfl⟩)
      · have := walk_getVert_injOn hPlen (by omega : i.val ≤ P.length)
          (by omega : j ≤ P.length) hEq; omega
    have hnot_mem_Hset : ∀ z : V, ¬ (∃ i : Fin (p - 1), z = P.getVert i.val) → z ∈ Hset := by
      intro z hz
      by_cases hzS : z ∈ S
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzS
        rw [Finset.mem_range] at hi
        by_cases hik : i < k₀
        · exact False.elim (hz ⟨⟨i, hik⟩, rfl⟩)
        · exact Or.inr ⟨i, by omega, by omega, rfl⟩
      · exact Or.inl hzS
    let eVert : Fin (p - 1) ⊕ Hset ≃ V :=
      { toFun := fun x ↦ match x with | .inl i => P.getVert i.val | .inr y => y.1
        invFun := fun z ↦
          if h : ∃ i : Fin (p - 1), z = P.getVert i.val then .inl h.choose
          else .inr ⟨z, hnot_mem_Hset z h⟩
        left_inv := fun x ↦ by
          cases x with
          | inl i =>
            dsimp only; split_ifs with hex
            · exact congrArg Sum.inl (Fin.ext (walk_getVert_injOn hPlen
                (by omega : i.val ≤ P.length) (by omega : hex.choose.val ≤ P.length)
                hex.choose_spec).symm)
            · exact False.elim (hex ⟨i, rfl⟩)
          | inr y =>
            dsimp only; split_ifs with hex
            · obtain ⟨i, hi⟩ := hex; exact False.elim (hHset_disj_inl i (hi ▸ y.2))
            · exact congrArg Sum.inr (Subtype.ext rfl)
        right_inv := fun z ↦ by
          dsimp only; split_ifs with hex
          · exact hex.choose_spec.symm
          · rfl }
    have hcardH : Fintype.card Hset = n / 2 + 1 := by
      have htot := Fintype.card_congr eVert
      rw [Fintype.card_sum, Fintype.card_fin, hcard] at htot; omega
    let eH : Hset ≃ Fin (n / 2 + 1) := Fintype.equivFinOfCardEq hcardH
    let H : SimpleGraph (Fin (n / 2 + 1)) := (G.induce Hset).comap eH.symm
    have hG_ind_conn : (G.induce Hset).Connected := by
      refine SimpleGraph.connected_iff _ |>.mpr ⟨?_, ⟨⟨u, hu_mem⟩⟩⟩
      have hreach_u : ∀ x : Hset, (G.induce Hset).Reachable ⟨u, hu_mem⟩ x := by
        rintro ⟨z, hzH⟩
        rcases hzH with hzS | ⟨j, hj1, hj2, rfl⟩
        · have hz_sc : z ∈ Sᶜ := Finset.mem_compl.mpr hzS
          obtain ⟨Q, hQlen⟩ := hconn.exists_walk_length_eq_dist u z
          have hQ_supp : ∀ y ∈ Q.support, y ∈ Hset := fun y hy ↦ by
            by_cases hyS : y ∈ S
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyS
              rw [Finset.mem_range] at hj
              have hjd : j = d := by
                by_contra hne
                obtain ⟨Q₁, Q₂, hQapp⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hy
                have hlen_app : Q.length = Q₁.length + Q₂.length := by
                  rw [hQapp, SimpleGraph.Walk.length_append]
                have hd1 := dist_end_getVert_of_walk_length_eq_dist hPlen (by omega : j ≤ P.length)
                have hd2 :=
                  dist_start_getVert_of_walk_length_eq_dist hPlen (by omega : j ≤ P.length)
                have hQ1 : G.dist u (P.getVert j) ≤ Q₁.length := SimpleGraph.dist_le Q₁
                have hQ2 : G.dist (P.getVert j) z ≤ Q₂.length := SimpleGraph.dist_le Q₂
                have htri := hconn.dist_triangle (u := v) (v := P.getVert j) (w := z)
                have hzw := hw_dist z hz_sc
                have hQlen' : Q.length = G.dist u z := hQlen
                omega
              rw [hjd, hPd_eq]; exact hu_mem
            · exact Or.inl hyS
          exact (Q.induce Hset hQ_supp).reachable
        · rcases eq_or_lt_of_le hj2 with rfl | hjlt
          · have : (⟨P.getVert d, Or.inr ⟨d, hj1, le_rfl, rfl⟩⟩ : Hset) = ⟨u, hu_mem⟩ :=
              Subtype.ext hPd_eq
            rw [this]
          · have hstep : d = k₀ + 1 := by rcases hd_cases with h | ⟨_, h⟩ <;> omega
            have hadj : G.Adj u (P.getVert j) := by
              have ha := P.adj_getVert_succ (i := j) (by omega)
              have hu_eq : P.getVert (j + 1) = u := by
                have hjd : j + 1 = d := by omega
                rw [hjd, hPd_eq]
              exact (hu_eq ▸ ha).symm
            exact SimpleGraph.Adj.reachable hadj
      intro x y; exact (hreach_u x).symm.trans (hreach_u y)
    let isoH : H ≃g G.induce Hset := { toEquiv := eH.symm, map_rel_iff' := Iff.rfl }
    have hH_conn : H.Connected := (SimpleGraph.Iso.connected_iff isoH).mpr hG_ind_conn
    let w₀ : Fin (n / 2 + 1) := eH ⟨P.getVert k₀, hw₀_mem⟩
    have hadj_inl_H : ∀ (i : Fin (p - 1)) (z : V), z ∈ Hset →
        (G.Adj (P.getVert i.val) z ↔ i.val + 1 = p - 1 ∧ z = P.getVert k₀) := fun i z hz ↦ by
      constructor
      · intro hadj
        rcases hz with hzS | ⟨j, hj1, hj2, rfl⟩
        · exfalso
          have hvy : G.dist v z ≤ i.val + 1 := by
            have h1 := dist_start_getVert_of_walk_length_eq_dist hPlen (by omega : i.val ≤ P.length)
            have h2 := G.dist_eq_one_iff_adj.mpr hadj
            have htri := hconn.dist_triangle (u := v) (v := P.getVert i.val) (w := z); omega
          have huz : 1 ≤ G.dist u z := hconn.pos_dist_of_ne (by
            rintro rfl
            exact hzS (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self d), hPd_eq⟩))
          have hw := hw_dist z (Finset.mem_compl.mpr hzS); omega
        · have hdist := G.dist_eq_one_iff_adj.mpr hadj
          have hget := dist_getVert_of_walk_length_eq_dist hPlen
            (by omega : i.val ≤ j) (by omega : j ≤ P.length)
          exact ⟨by omega, congrArg P.getVert (by omega : j = k₀)⟩
      · rintro ⟨_, rfl⟩
        have heq_step : k₀ = i.val + 1 := by dsimp [k₀]; omega
        rw [heq_step]; exact P.adj_getVert_succ (by omega)
    let isoFlat : pathEndpointFlatGraph p H w₀ ≃g G :=
      { toEquiv := (Equiv.sumCongr (Equiv.refl (Fin (p - 1))) eH.symm).trans eVert
        map_rel_iff' := fun {x y} ↦ by
          have hsub : ∀ b : Fin (n / 2 + 1), b = w₀ ↔ (eH.symm b).1 = P.getVert k₀ := fun b ↦
            ⟨by rintro rfl; simp [w₀], fun h ↦ eH.symm_apply_eq.mp (Subtype.ext h)⟩
          cases x with
          | inl i => cases y with
            | inl j =>
              change G.Adj (P.getVert i.val) (P.getVert j.val) ↔
                (i.val + 1 = j.val ∨ j.val + 1 = i.val)
              rw [← G.dist_eq_one_iff_adj,
                dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)]; omega
            | inr b =>
              change G.Adj (P.getVert i.val) (eH.symm b).1 ↔ (i.val + 1 = p - 1 ∧ b = w₀)
              rw [hadj_inl_H i (eH.symm b).1 (eH.symm b).2, hsub b]
          | inr a => cases y with
            | inl j =>
              change G.Adj (eH.symm a).1 (P.getVert j.val) ↔ (a = w₀ ∧ j.val + 1 = p - 1)
              rw [G.adj_comm, hadj_inl_H j (eH.symm a).1 (eH.symm a).2, hsub a, and_comm]
            | inr b => rfl }
    exact ⟨hp1, H, w₀, hH_conn, ⟨isoFlat.symm.trans (pathEndpointFlatIso p hp1 H w₀)⟩⟩
  · rintro ⟨h1, H, w₀, hH, ⟨e⟩⟩
    let p : ℕ := (n + 1) / 2
    let G' := pathEndpointFlatGraph p H w₀
    let e' : G ≃g G' := e.trans (pathEndpointFlatIso p h1 H w₀).symm
    have hG'_conn : G'.Connected := e'.connected_iff.mp hconn
    have hcard' : Fintype.card (Fin (p - 1) ⊕ Fin (n / 2 + 1)) = n := by
      rw [← Fintype.card_congr e'.toEquiv, hcard]
    have hle := remoteness_sub_proximity_le_aouchiche_hansen G' hn hG'_conn hcard'
    have h2le : 2 ≤ p := by dsimp [p]; omega
    let v₀ : Fin (p - 1) ⊕ Fin (n / 2 + 1) := .inl ⟨0, by omega⟩
    let u₀ : Fin (p - 1) ⊕ Fin (n / 2 + 1) := .inr w₀
    have hinl_diff : (∑ j : Fin (p - 1), G'.dist u₀ (.inl j)) =
        (∑ j : Fin (p - 1), G'.dist v₀ (.inl j)) + (p - 1) := by
      have hv₀ : ∑ j : Fin (p - 1), G'.dist v₀ (.inl j) = ∑ j : Fin (p - 1), j.val :=
        Finset.sum_congr rfl fun j _ ↦ by
          change G'.dist (.inl ⟨0, by omega⟩) (.inl j) = j.val
          rw [dist_pathEndpointFlatGraph_inl_inl, Nat.dist]; simp
      have hu₀ : ∑ j : Fin (p - 1), G'.dist u₀ (.inl j) = ∑ j : Fin (p - 1), (p - 1 - j.val) :=
        Finset.sum_congr rfl fun j _ ↦ by
          change G'.dist (.inr w₀) (.inl j) = p - 1 - j.val
          rw [G'.dist_comm, dist_pathEndpointFlatGraph_inl_inr p hH]; simp
      rw [hu₀, hv₀, Fin.sum_univ_eq_sum_range (fun k ↦ p - 1 - k),
        Fin.sum_univ_eq_sum_range (fun k ↦ k),
        ← Finset.sum_range_reflect (fun k ↦ p - 1 - k) (p - 1)]
      have hcongr : ∑ x ∈ Finset.range (p - 1), (p - 1 - (p - 1 - 1 - x)) =
          ∑ x ∈ Finset.range (p - 1), (x + 1) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [Finset.mem_range] at hx; omega
      rw [hcongr, Finset.sum_add_distrib]; simp
    have hv₀_inr : ∑ w : Fin (n / 2 + 1), G'.dist v₀ (.inr w) =
        (n / 2 + 1) * (p - 1) + ∑ w : Fin (n / 2 + 1), H.dist w₀ w := by
      have hcongr : ∑ w : Fin (n / 2 + 1), G'.dist v₀ (.inr w) =
          ∑ w : Fin (n / 2 + 1), ((p - 1) + H.dist w₀ w) :=
        Finset.sum_congr rfl fun w _ ↦ by
          change G'.dist (.inl ⟨0, by omega⟩) (.inr w) = (p - 1) + H.dist w₀ w
          rw [dist_pathEndpointFlatGraph_inl_inr p hH]; simp
      rw [hcongr, Finset.sum_add_distrib]; simp [Finset.sum_const, smul_eq_mul]
    have hu₀_inr : ∑ w : Fin (n / 2 + 1), G'.dist u₀ (.inr w) =
        ∑ w : Fin (n / 2 + 1), H.dist w₀ w :=
      Finset.sum_congr rfl fun w _ ↦ dist_pathEndpointFlatGraph_inr_inr p hH w₀ w₀ w
    have hnat_prod : (p - 1) * (n / 2) = (n / 2) * ((n - 1) / 2) := by
      dsimp [p]
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show (k + k + 1) / 2 - 1 = k - 1 by omega, show (k + k) / 2 = k by omega,
          show (k + k - 1) / 2 = k - 1 by omega, mul_comm]
      · rw [show (2 * k + 1 + 1) / 2 - 1 = k by omega, show (2 * k + 1) / 2 = k by omega,
          show (2 * k + 1 - 1) / 2 = k by omega]
    have htr_diff : G'.transmission v₀ = G'.transmission u₀ + (n / 2) * ((n - 1) / 2) := by
      have hprod_mul : (n / 2 + 1) * (p - 1) = (n / 2) * (p - 1) + (p - 1) := by ring
      have htr_p : G'.transmission v₀ = G'.transmission u₀ + (n / 2) * (p - 1) := by
        rw [G'.transmission_def, Fintype.sum_sum_type, G'.transmission_def, Fintype.sum_sum_type,
          hinl_diff, hv₀_inr, hu₀_inr, hprod_mul]; omega
      rwa [mul_comm (n / 2) (p - 1), hnat_prod] at htr_p
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have havg_eq : avgDist G' v₀ - avgDist G' u₀ =
        if Odd n then ((n : ℝ) - 1) / 4 else ((n : ℝ) - 1) / 4 - 1 / (4 * (n : ℝ) - 4) := by
      rw [avgDist_sub_avgDist, hcard', htr_diff, Nat.cast_add]
      have htr_r : ((G'.transmission u₀ : ℝ) + ((n / 2 * ((n - 1) / 2) : ℕ) : ℝ)) -
          (G'.transmission u₀ : ℝ) = (((n / 2) * ((n - 1) / 2) : ℕ) : ℝ) := by ring
      rw [htr_r, ← remoteness_sub_proximity_rhs_mul hn, mul_div_cancel_left₀ _ hden.ne']
    rw [iso_remoteness_eq e', iso_proximity_eq e']
    exact le_antisymm hle
      (havg_eq ▸ sub_le_sub (avgDist_le_remoteness G' v₀) (proximity_le_avgDist G' u₀))

end RemotenessSubProximityAH

/-! ### 3. Theorem 1.2: Diameter minus Proximity (Aouchiche–Hansen) -/

section DiamSubProximityAH

private lemma sum_natAbs_sub_two_mul (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), Int.natAbs ((d : ℤ) - 2 * i) = 2 * ((d + 1) ^ 2 / 4) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | _ | d
    · simp
    · decide
    · have ih' := ih d (by omega)
      have hsplit : ∑ i ∈ Finset.range (d + 3), Int.natAbs ((↑(d + 2) : ℤ) - 2 * i) =
          (d + 2) + (∑ i ∈ Finset.range (d + 1), Int.natAbs ((d : ℤ) - 2 * i)) + (d + 2) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have h0 : Int.natAbs ((↑(d + 2) : ℤ) - 2 * 0) = d + 2 := by omega
        have hlast : Int.natAbs ((↑(d + 2) : ℤ) - 2 * ↑(d + 2)) = d + 2 := by omega
        have hmid : ∑ i ∈ Finset.range (d + 1), Int.natAbs ((↑(d + 2) : ℤ) - 2 * ↑(i + 1)) =
            ∑ i ∈ Finset.range (d + 1), Int.natAbs ((d : ℤ) - 2 * i) :=
          Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
        simp only [Nat.cast_zero, mul_zero, sub_zero] at h0 ⊢; rw [hmid, hlast]; omega
      have hdiv : (d + 3) ^ 2 / 4 = (d + 1) ^ 2 / 4 + (d + 2) := by
        have hsq : (d + 3) ^ 2 = (d + 1) ^ 2 + 4 * (d + 2) := by ring
        rw [hsq, Nat.add_mul_div_left _ _ (by decide)]
      rw [show d + 1 + 1 + 1 = d + 3 by omega, hsplit, ih', hdiv]; omega

private lemma nat_sq_div_four_le_pred_sq {n : ℕ} (hn : 3 ≤ n) : n ^ 2 / 4 ≤ (n - 1) ^ 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 2 ≤ k := by omega
    rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_right _ (by decide)]
    zify [show 1 ≤ k + k by omega]; nlinarith
  · rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]
    have hdiv : (4 * (k * (k + 1)) + 1) / 4 = k * (k + 1) := by omega
    rw [hdiv]; zify [show 1 ≤ 2 * k + 1 by omega]; nlinarith

/-- Lower bound on vertex transmission in a finite connected graph of order $n \ge 3$ in
terms of diameter. -/
theorem transmission_median_ge_of_diam {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hn : 3 ≤ n) (hconn : G.Connected) (hcard : Fintype.card V = n) (u : V) :
    (G.diam + 1) ^ 2 / 4 + (n - G.diam - 1) ≤ G.transmission u ∧ G.diam ≤ n - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  let d := G.diam
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨P, hPpath, hPlen⟩ := hconn.exists_path_of_dist x y
  have hPlen_d : P.length = d := hPlen.trans hxy
  have hd_le : d ≤ n - 1 := by have := length_add_one_le_card_of_isPath hPpath; omega
  let S : Finset V := (Finset.range (d + 1)).image P.getVert
  have hS_inj : Set.InjOn P.getVert (Finset.range (d + 1) : Set ℕ) := fun i hi j hj heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact walk_getVert_injOn hPlen (hPlen_d.symm ▸ Nat.le_of_lt_succ hi)
      (hPlen_d.symm ▸ Nat.le_of_lt_succ hj) heq
  have hS_card : #S = d + 1 := by rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      Int.natAbs ((d : ℤ) - 2 * i) ≤ G.dist u (P.getVert i) + G.dist u (P.getVert (d - i)) := by
    intro i hi; rw [Finset.mem_range] at hi
    have hget := dist_getVert_natAbs_of_walk_length_eq_dist hPlen
      (hPlen_d.symm ▸ Nat.le_of_lt_succ hi) (hPlen_d.symm ▸ Nat.sub_le d i)
    rw [hPlen_d] at hget
    have htri := hconn.dist_triangle (u := P.getVert i) (v := u) (w := P.getVert (d - i))
    rw [G.dist_comm (u := P.getVert i) (v := u)] at htri
    have habs : Int.natAbs ((d : ℤ) - 2 * i) = Int.natAbs ((i : ℤ) - ↑(d - i)) := by
      rw [← Int.natAbs_neg]; congr 1; omega
    omega
  have hrefl : ∑ i ∈ Finset.range (d + 1), (G.dist u (P.getVert i) + G.dist u (P.getVert (d - i))) =
      2 * totalDistOn G u S := by
    rw [totalDistOn_def, Finset.sum_image hS_inj, Finset.sum_add_distrib, two_mul]
    congr 1; rw [← Finset.sum_range_reflect (fun i ↦ G.dist u (P.getVert i)) (d + 1)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [show d + 1 - 1 - i = d - i by omega]
  have hsplit := transmission_eq_totalDistOn_add_of_compl G u
    (X := S) (Y := Sᶜ) disjoint_compl_right (by simp)
  by_cases huS : u ∈ S
  · have hS_le : (d + 1) ^ 2 / 4 ≤ totalDistOn G u S := by
      have hsum := Finset.sum_le_sum hterm; rw [sum_natAbs_sub_two_mul, hrefl] at hsum; omega
    have hcompl_le : n - d - 1 ≤ totalDistOn G u Sᶜ := by
      have hcard_sc : n - d - 1 ≤ #Sᶜ := by rw [Finset.card_compl, hcard, hS_card]; omega
      calc n - d - 1 ≤ ∑ _w ∈ Sᶜ, 1 := by simp [hcard_sc]
        _ ≤ ∑ w ∈ Sᶜ, G.dist u w := Finset.sum_le_sum fun w hw ↦
            hconn.pos_dist_of_ne (fun h ↦ Finset.mem_compl.mp hw (h ▸ huS))
    exact ⟨by dsimp only [d] at hS_le hcompl_le ⊢; omega, hd_le⟩
  · have hS_le : (d + 1) ^ 2 / 4 + 1 ≤ totalDistOn G u S := by
      have hmid_ne : ∀ k ≤ d, u ≠ P.getVert k := fun k hk heq ↦
        huS (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), heq.symm⟩)
      have hsum_extra : ∑ i ∈ Finset.range (d + 1), Int.natAbs ((d : ℤ) - 2 * i) + 2 ≤
          ∑ i ∈ Finset.range (d + 1), (G.dist u (P.getVert i) + G.dist u (P.getVert (d - i))) := by
        rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_mem : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
          have h1 := hconn.pos_dist_of_ne (hmid_ne m (by omega))
          have hmid_ex : Int.natAbs ((d : ℤ) - 2 * m) + 2 ≤
              G.dist u (P.getVert m) + G.dist u (P.getVert (d - m)) := by
            rw [show d - m = m by omega]
            have : Int.natAbs ((d : ℤ) - 2 * m) = 0 := by omega
            omega
          rw [← Finset.add_sum_erase _ _ hm_mem,
            ← Finset.add_sum_erase (Finset.range (d + 1)) _ hm_mem]
          have := Finset.sum_le_sum (s := (Finset.range (d + 1)).erase m)
            fun i hi ↦ hterm i (Finset.mem_of_mem_erase hi)
          omega
        · have hm1_mem : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
          have hm2_mem : m + 1 ∈ (Finset.range (d + 1)).erase m :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          have h1 := hconn.pos_dist_of_ne (hmid_ne m (by omega))
          have h2 := hconn.pos_dist_of_ne (hmid_ne (m + 1) (by omega))
          have hex1 : Int.natAbs ((d : ℤ) - 2 * m) + 1 ≤
              G.dist u (P.getVert m) + G.dist u (P.getVert (d - m)) := by
            rw [show d - m = m + 1 by omega]; have : Int.natAbs ((d : ℤ) - 2 * m) = 1 := by omega
            omega
          have hex2 : Int.natAbs ((d : ℤ) - 2 * ↑(m + 1)) + 1 ≤
              G.dist u (P.getVert (m + 1)) + G.dist u (P.getVert (d - (m + 1))) := by
            rw [show d - (m + 1) = m by omega]
            have : Int.natAbs ((d : ℤ) - 2 * ↑(m + 1)) = 1 := by omega
            omega
          rw [← Finset.add_sum_erase _ _ hm1_mem, ← Finset.add_sum_erase _ _ hm2_mem,
            ← Finset.add_sum_erase (Finset.range (d + 1)) _ hm1_mem,
            ← Finset.add_sum_erase ((Finset.range (d + 1)).erase m) _ hm2_mem]
          have := Finset.sum_le_sum (s := ((Finset.range (d + 1)).erase m).erase (m + 1))
            fun i hi ↦ hterm i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
          omega
      rw [sum_natAbs_sub_two_mul, hrefl] at hsum_extra; omega
    have hu_mem_compl : u ∈ Sᶜ := Finset.mem_compl.mpr huS
    have hcompl_card : n - d - 2 ≤ #(Sᶜ.erase u) := by
      rw [Finset.card_erase_of_mem hu_mem_compl, Finset.card_compl, hcard, hS_card]; omega
    have hcompl_le : n - d - 2 ≤ totalDistOn G u Sᶜ :=
      calc n - d - 2 ≤ ∑ _w ∈ Sᶜ.erase u, 1 := by simp [hcompl_card]
        _ ≤ ∑ w ∈ Sᶜ.erase u, G.dist u w := Finset.sum_le_sum fun w hw ↦
            hconn.pos_dist_of_ne (Finset.ne_of_mem_erase hw).symm
        _ ≤ ∑ w ∈ Sᶜ, G.dist u w := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    exact ⟨by dsimp only [d] at hS_le hcompl_le ⊢; omega, hd_le⟩

private lemma diam_sub_proximity_rhs_mul {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 1) *
        (if Odd n then (3 * (n : ℝ) - 5) / 4
         else (3 * (n : ℝ) - 5) / 4 - 1 / (4 * (n : ℝ) - 4)) =
      (((n - 1) ^ 2 - n ^ 2 / 4 : ℕ) : ℝ) := by
  rw [Nat.cast_sub (nat_sq_div_four_le_pred_sq hn)]
  split_ifs with hodd
  · obtain ⟨k, rfl⟩ := hodd
    have hdiv : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
      rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega
    rw [hdiv]; push_cast; ring
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_right _ (by decide), Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ k + k), Nat.cast_one]
    push_cast
    have heq1 : ((k : ℝ) + (k : ℝ) - 1) * ((3 * ((k : ℝ) + (k : ℝ)) - 5) / 4 -
        1 / (4 * ((k : ℝ) + (k : ℝ)) - 4)) =
        (((k : ℝ) + (k : ℝ) - 1) * (3 * ((k : ℝ) + (k : ℝ)) - 5)) / 4 -
          ((k : ℝ) + (k : ℝ) - 1) / (4 * ((k : ℝ) + (k : ℝ) - 1)) := by ring
    have heq2 : ((k : ℝ) + (k : ℝ) - 1) / (4 * ((k : ℝ) + (k : ℝ) - 1)) = 1 / 4 := by
      have hne' : (k : ℝ) + (k : ℝ) - 1 ≠ 0 := by linarith
      rw [show (4 : ℝ) * ((k : ℝ) + (k : ℝ) - 1) = ((k : ℝ) + (k : ℝ) - 1) * 4 by ring,
        div_mul_cancel_left₀ hne' 4, one_div]
    rw [heq1, heq2]; ring

private lemma diam_quad_mono {n d : ℕ} (hn : 3 ≤ n) (hd : d ≤ n - 1) :
    (n : ℤ) * d - ((d + 1) ^ 2 / 4 : ℕ) - n + 1 ≤ (n - 1 : ℤ) ^ 2 - (n ^ 2 / 4 : ℕ) ∧
      ((n : ℤ) * d - ((d + 1) ^ 2 / 4 : ℕ) - n + 1 = (n - 1 : ℤ) ^ 2 - (n ^ 2 / 4 : ℕ) →
        d = n - 1) := by
  have hlt : ∀ d' : ℕ, d' < n - 1 →
      (n : ℤ) * d' - ((d' + 1) ^ 2 / 4 : ℕ) - n + 1 < (n - 1 : ℤ) ^ 2 - (n ^ 2 / 4 : ℕ) := by
    intro d' hd'
    let q₁ : ℤ := ((d' + 1) ^ 2 / 4 : ℕ)
    let q₂ : ℤ := (n ^ 2 / 4 : ℕ)
    have hdiv1 : ((d' : ℤ) + 1) ^ 2 - 3 ≤ 4 * q₁ := by
      have := Nat.div_add_mod ((d' + 1) ^ 2) 4
      have := Nat.mod_lt ((d' + 1) ^ 2) (by decide : 0 < 4); dsimp only [q₁]; zify; omega
    have hdiv2 : 4 * q₂ ≤ (n : ℤ) ^ 2 := by
      have := Nat.div_mul_le_self (n ^ 2) 4; dsimp only [q₂]; zify; omega
    have hx : (1 : ℤ) ≤ (n : ℤ) - 1 - d' := by omega
    have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < ((n : ℤ) - 1 - d') * (2 * n + ((n : ℤ) - 1 - d')) - 3 := by nlinarith
    have hid : ((n : ℤ) - 1 - d') * (2 * n + ((n : ℤ) - 1 - d')) - 3 ≤
        4 * (((n - 1 : ℤ) ^ 2 - q₂) - ((n : ℤ) * d' - q₁ - n + 1)) := by nlinarith
    linarith
  rcases eq_or_lt_of_le hd with rfl | hlt_d
  · refine ⟨?_, fun _ ↦ rfl⟩
    rw [show n - 1 + 1 = n by omega, show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]
    exact le_of_eq (by ring)
  · have h := hlt d hlt_d; exact ⟨h.le, fun heq ↦ False.elim (ne_of_lt h heq)⟩

/-- Upper bound for diameter minus proximity on finite connected graphs of order $n \ge 3$
(Aouchiche–Hansen). -/
theorem diam_sub_proximity_le_aouchiche_hansen
    {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    (hconn : G.Connected) (hcard : Fintype.card V = n) :
    (G.diam : ℝ) - proximity G ≤
      if Odd n then (3 * (n : ℝ) - 5) / 4 else (3 * (n : ℝ) - 5) / 4 - 1 / (4 * (n : ℝ) - 4) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  rw [← hu, avgDist_def, hcard]
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrhs := diam_sub_proximity_rhs_mul hn
  rw [mul_comm ((n : ℝ) - 1)] at hrhs
  rw [← mul_div_cancel_right₀ (G.diam : ℝ) hden.ne', ← sub_div, div_le_iff₀ hden, hrhs]
  obtain ⟨htr, hd_le⟩ := transmission_median_ge_of_diam G hn hconn hcard u
  have hbound := (diam_quad_mono hn hd_le).1
  have htr' : (G.transmission u : ℤ) ≥ ((G.diam + 1) ^ 2 / 4 : ℕ) + n - G.diam - 1 := by
    zify [hd_le, show 1 ≤ n from by omega] at htr ⊢; omega
  have heq_cast : (((n - 1) ^ 2 - n ^ 2 / 4 : ℕ) : ℤ) =
      (n - 1 : ℤ) ^ 2 - ((n ^ 2 / 4 : ℕ) : ℤ) := by
    zify [nat_sq_div_four_le_pred_sq hn, show 1 ≤ n from by omega]
  exact_mod_cast (by linarith :
    (G.diam : ℤ) * ((n : ℤ) - 1) - G.transmission u ≤ (((n - 1) ^ 2 - n ^ 2 / 4 : ℕ) : ℤ))

/-- Transmission of the midpoint vertex `⟨n / 2, _⟩` in `SimpleGraph.pathGraph n` for
$n \ge 1$. -/
theorem transmission_pathGraph_mid {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).transmission ⟨n / 2, Nat.div_lt_self hn (by decide)⟩ = n ^ 2 / 4 := by
  let u : Fin n := ⟨n / 2, Nat.div_lt_self hn (by decide)⟩
  rw [SimpleGraph.transmission_def]
  have hsum : ∑ j : Fin n, (SimpleGraph.pathGraph n).dist u j =
      ∑ j ∈ Finset.range n, Nat.dist (n / 2) j := by
    have hd : ∀ j : Fin n, (SimpleGraph.pathGraph n).dist u j = Nat.dist (n / 2) j.val :=
      fun j ↦ SimpleGraph.dist_pathGraph_eq_natDist u j
    simp_rw [hd]; exact Fin.sum_univ_eq_sum_range (fun j ↦ Nat.dist (n / 2) j) n
  rw [hsum, ← Finset.sum_range_add_sum_Ico _ (Nat.div_le_self n 2)]
  have hleft : ∑ j ∈ Finset.range (n / 2), Nat.dist (n / 2) j =
      ∑ k ∈ Finset.range (n / 2), (k + 1) := by
    rw [← Finset.sum_range_reflect (fun j ↦ Nat.dist (n / 2) j) (n / 2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [Nat.dist]; omega
  have hright : ∑ j ∈ Finset.Ico (n / 2) n, Nat.dist (n / 2) j =
      ∑ k ∈ Finset.range (n - n / 2), k := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [Nat.dist]; omega
  rw [hleft, hright, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_range_id]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | k
    · simp
    · rw [show (k + 1 + (k + 1)) / 2 = k + 1 by omega,
        show k + 1 + (k + 1) - (k + 1) = k + 1 by omega,
        show (k + 1 + (k + 1)) ^ 2 = 4 * (k + 1) ^ 2 by ring, Nat.mul_div_right _ (by decide)]
      obtain ⟨m, hm⟩ := Nat.even_mul_pred_self (k + 1); simp only [Nat.add_sub_cancel] at hm
      have hm2 : (k + 1) * k = 2 * m := by rw [hm, two_mul]
      rw [show k + 1 - 1 = k by omega, hm2, Nat.mul_div_right _ (by decide)]
      have : 2 * m = (k + 1) * k := hm2.symm; nlinarith
  · rcases k with _ | k
    · simp
    · rw [show (2 * (k + 1) + 1) / 2 = k + 1 by omega,
        show 2 * (k + 1) + 1 - (k + 1) = k + 2 by omega]
      have hdiv : (2 * (k + 1) + 1) ^ 2 / 4 = (k + 1) * (k + 2) := by
        rw [show (2 * (k + 1) + 1) ^ 2 = 4 * ((k + 1) * (k + 2)) + 1 by ring]; omega
      rw [hdiv]
      obtain ⟨m₁, hm₁⟩ := Nat.even_mul_pred_self (k + 1)
      obtain ⟨m₂, hm₂⟩ := Nat.even_mul_succ_self (k + 1)
      simp only [Nat.add_sub_cancel] at hm₁
      have hm1' : (k + 1) * k = 2 * m₁ := by rw [hm₁, two_mul]
      have hm2' : (k + 2) * (k + 1) = 2 * m₂ := by
        rw [show (k + 2) * (k + 1) = (k + 1) * (k + 1 + 1) by ring, hm₂, two_mul]
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, hm1', hm2',
        Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]; nlinarith

/-- Equality characterization for `diam_sub_proximity_le_aouchiche_hansen`: equality holds if
and only if `G` is isomorphic to the path graph `SimpleGraph.pathGraph n`
(Aouchiche–Hansen). -/
theorem diam_sub_proximity_eq_aouchiche_hansen_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    (hconn : G.Connected) (hcard : Fintype.card V = n) :
    (G.diam : ℝ) - proximity G =
      (if Odd n then (3 * (n : ℝ) - 5) / 4
       else (3 * (n : ℝ) - 5) / 4 - 1 / (4 * (n : ℝ) - 4)) ↔
      Nonempty (G ≃g SimpleGraph.pathGraph n) := by
  have : Nonempty V := hconn.nonempty
  constructor
  · intro heq
    obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul : (G.diam : ℝ) * ((n : ℝ) - 1) - (G.transmission u : ℝ) =
        (((n - 1) ^ 2 - n ^ 2 / 4 : ℕ) : ℝ) := by
      have h1 : (G.diam : ℝ) - avgDist G u =
          if Odd n then (3 * (n : ℝ) - 5) / 4
          else (3 * (n : ℝ) - 5) / 4 - 1 / (4 * (n : ℝ) - 4) := by rw [hu, heq]
      rw [avgDist_def, hcard] at h1
      have h2 := congrArg (((n : ℝ) - 1) * ·) h1
      rw [mul_sub, mul_div_cancel₀ _ hden.ne', diam_sub_proximity_rhs_mul hn] at h2; linarith
    obtain ⟨htr, hd_le⟩ := transmission_median_ge_of_diam G hn hconn hcard u
    have hquad_eq : (n : ℤ) * G.diam - ((G.diam + 1) ^ 2 / 4 : ℕ) - n + 1 =
        (n - 1 : ℤ) ^ 2 - ((n ^ 2 / 4 : ℕ) : ℤ) := by
      have h1 : (G.diam : ℤ) * ((n : ℤ) - 1) - G.transmission u =
          (((n - 1) ^ 2 - n ^ 2 / 4 : ℕ) : ℤ) := by exact_mod_cast hmul
      have h2 : (((n - 1) ^ 2 - n ^ 2 / 4 : ℕ) : ℤ) =
          (n - 1 : ℤ) ^ 2 - ((n ^ 2 / 4 : ℕ) : ℤ) := by
        zify [nat_sq_div_four_le_pred_sq hn, show 1 ≤ n from by omega]
      have htr' : (G.transmission u : ℤ) ≥ ((G.diam + 1) ^ 2 / 4 : ℕ) + n - G.diam - 1 := by
        zify [hd_le, show 1 ≤ n from by omega] at htr ⊢; omega
      have := (diam_quad_mono hn hd_le).1; linarith
    have hd_eq : G.diam = n - 1 := (diam_quad_mono hn hd_le).2 hquad_eq
    obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
    obtain ⟨P, _, hPlen⟩ := hconn.exists_path_of_dist x y
    have hPlen' : P.length = n - 1 := hPlen.trans (hxy.trans hd_eq)
    have hdist_eq : ∀ i j : Fin n, G.dist (P.getVert i.val) (P.getVert j.val) =
        Int.natAbs ((i.val : ℤ) - j.val) := fun i j ↦
      dist_getVert_natAbs_of_walk_length_eq_dist hPlen (by omega) (by omega)
    have hinj : Function.Injective (fun i : Fin n ↦ P.getVert i.val) := fun i j hij ↦ by
      have h := hdist_eq i j
      dsimp only at hij; rw [hij, G.dist_self] at h; exact Fin.ext (by omega)
    let iso : SimpleGraph.pathGraph n ≃g G :=
      { toEquiv := Equiv.ofBijective (fun i : Fin n ↦ P.getVert i.val)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)
        map_rel_iff' := by
          intro i j
          change G.Adj (P.getVert i.val) (P.getVert j.val) ↔ (SimpleGraph.pathGraph n).Adj i j
          rw [← G.dist_eq_one_iff_adj, hdist_eq i j, SimpleGraph.pathGraph_adj]; omega }
    exact ⟨iso.symm⟩
  · rintro ⟨e⟩
    rw [← e.diam_eq, iso_proximity_eq e]
    have hconnP : (SimpleGraph.pathGraph n).Connected :=
      SimpleGraph.connected_pathGraph.mpr (by omega)
    have hle := diam_sub_proximity_le_aouchiche_hansen (SimpleGraph.pathGraph n) hn
      hconnP (Fintype.card_fin n)
    let u : Fin n := ⟨n / 2, by omega⟩
    have hdiam_eq : (SimpleGraph.pathGraph n).diam = n - 1 := by
      refine le_antisymm
        (ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_iff.mpr fun i j ↦ ?_)) ?_
      · rw [← (hconnP i j).coe_dist_eq_edist, SimpleGraph.dist_pathGraph_eq_natDist, Nat.cast_le,
          Nat.dist]; omega
      · have h0n : (SimpleGraph.pathGraph n).dist ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = n - 1 := by
          rw [SimpleGraph.dist_pathGraph_eq_natDist, Nat.dist]; simp
        exact h0n ▸ (SimpleGraph.pathGraph n).dist_le_diam hconnP.ediam_ne_top
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have havg_eq : ((SimpleGraph.pathGraph n).diam : ℝ) -
        avgDist (SimpleGraph.pathGraph n) u =
        if Odd n then (3 * (n : ℝ) - 5) / 4
        else (3 * (n : ℝ) - 5) / 4 - 1 / (4 * (n : ℝ) - 4) := by
      rw [avgDist_def, Fintype.card_fin, hdiam_eq, transmission_pathGraph_mid (by omega)]
      apply mul_left_cancel₀ hden.ne'
      rw [mul_sub, mul_div_cancel₀ _ hden.ne', diam_sub_proximity_rhs_mul hn,
        Nat.cast_sub (nat_sq_div_four_le_pred_sq hn), Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_one]; ring
    exact le_antisymm hle (havg_eq ▸ sub_le_sub_left (proximity_le_avgDist _ u) _)

end DiamSubProximityAH

end Papers.arxiv_2106_02500
