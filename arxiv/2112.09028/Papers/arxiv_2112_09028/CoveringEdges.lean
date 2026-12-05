module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Benincasa, William J. Torres
   Bobadilla, "Physical Representations for Scattering Amplitudes and the Wavefunction of the
   Universe", arXiv:2112.09028 (v2), https://arxiv.org/abs/2112.09028. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2112_09028.OrderCones
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Covering Edges, Graph Contraction, and Coordinate Splitting for Causal Pulling

This module provides the combinatorial graph-contraction and covering-edge infrastructure for
the recursive pulling triangulation of acyclic-orientation order cones $K_\rho$, together with
the volume-preserving coordinate-splitting equivalence `splitCoordEquiv`.

## Main declarations

- `canonicalCut`, `canonicalCut_props`: canonical source-closed physical cut `U*` of a finite
  connected simple graph with at least two sites.
- `IsCoveringEdge`, `crossingCoveringEdges`, `exists_crossingCoveringEdge_of_transGen`,
  `crossingCoveringEdges_nonempty`: transitive-reduction covering edges crossing `U*`.
- `contractProj`, `contractSimpleGraph`, `contractAcyclicOrientation`,
  `connected_contractSimpleGraph`, `lift_isSourceClosed`, `lift_induce_connected`: edge
  contraction along a covering edge preserving acyclicity and connectivity.
- `splitCoordEquiv`, `measurePreserving_splitCoordEquiv`: single-coordinate splitting
  isomorphism for the Laplace-integral pulling change of variables.

## Source correspondence

- `CP_CR.tex:2850-2864`, `eq:SgCR` (recursive covering-edge contraction on order cones)
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory

section CoveringEdgesAndContraction

/-- Canonical physical cut `U*` of a finite connected simple graph `H` with `2 ≤ |W|` and acyclic
orientation `ρ`, constructed as the complement of a connected component of `H \ {s}` for a source
`s` of `ρ.toDigraph`. -/
noncomputable def canonicalCut {W : Type*} [Fintype W] (H : SimpleGraph W)
    (ρ : H.AcyclicOrientation) (hcard : 2 ≤ Fintype.card W) : Set W := by
  classical
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let s := Classical.choose ρ.isAcyclic.exists_isSource
  have hex : ∃ w : W, w ≠ s := by
    by_contra h
    push Not at h
    have hle : Fintype.card W ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
    omega
  let w₀ := Classical.choose hex
  let hw₀ : w₀ ≠ s := Classical.choose_spec hex
  exact {w : W | ¬ ∃ hw : w ≠ s, (H.induce {z : W | z ≠ s}).Reachable ⟨w₀, hw₀⟩ ⟨w, hw⟩}

private theorem canonicalCut_walk_induce {W : Type*} {H : SimpleGraph W} {s : W}
    {U : Set W} (hsU : s ∈ U) (hstep : ∀ a b : W, H.Adj a b → a ≠ s → a ∈ U → b ∈ U)
    {a b : W} (q : H.Walk a b) (hb : b = s) (ha : a ∈ U) :
    (H.induce U).Reachable ⟨a, ha⟩ ⟨s, hsU⟩ := by
  induction q with
  | nil =>
    rw [show (⟨_, ha⟩ : U) = ⟨s, hsU⟩ from Subtype.ext hb]
  | @cons a c b hac q ih =>
    by_cases has : a = s
    · rw [show (⟨a, ha⟩ : U) = ⟨s, hsU⟩ from Subtype.ext has]
    · have hcU : c ∈ U := hstep a c hac has ha
      have hadjU : (H.induce U).Adj ⟨a, ha⟩ ⟨c, hcU⟩ := hac
      exact hadjU.reachable.trans (ih hb hcU)

theorem canonicalCut_props {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (ρ : H.AcyclicOrientation) (hcard : 2 ≤ Fintype.card W) :
    let U := canonicalCut H ρ hcard
    U.Nonempty ∧ U ≠ Set.univ ∧ IsSourceClosed ρ U ∧
      (H.induce U).Connected ∧ (H.induce (Set.univ \ U)).Connected := by
  classical
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  set s := Classical.choose ρ.isAcyclic.exists_isSource
  have hs : ρ.toDigraph.IsSource s := Classical.choose_spec ρ.isAcyclic.exists_isSource
  have hex : ∃ w : W, w ≠ s := by
    by_contra h
    push Not at h
    have hle : Fintype.card W ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
    omega
  set w₀ := Classical.choose hex
  have hw₀ : w₀ ≠ s := Classical.choose_spec hex
  let Hrem := H.induce {z : W | z ≠ s}
  set U : Set W := {w : W | ¬ ∃ hw : w ≠ s, Hrem.Reachable ⟨w₀, hw₀⟩ ⟨w, hw⟩}
  have hU_eq : canonicalCut H ρ hcard = U := rfl
  rw [hU_eq]
  have hsU : s ∈ U := fun ⟨h, _⟩ ↦ h rfl
  have hw₀U : w₀ ∉ U := fun h ↦ h ⟨hw₀, SimpleGraph.Reachable.rfl⟩
  refine ⟨⟨s, hsU⟩, fun htop ↦ hw₀U (htop ▸ Set.mem_univ w₀), ?_, ?_, ?_⟩
  · rw [isSourceClosed_iff]
    intro u v huv hvU
    by_contra huU
    rw [Set.mem_ofPred_eq, not_not] at huU
    obtain ⟨hu_ne, hru⟩ := huU
    have hv_ne : v ≠ s := fun hvs ↦ hs.not_adj u (hvs ▸ huv)
    have hadj : Hrem.Adj ⟨u, hu_ne⟩ ⟨v, hv_ne⟩ := ρ.adj_of_toDigraph_adj huv
    exact hvU ⟨hv_ne, hru.trans hadj.reachable⟩
  · have hstep : ∀ a b : W, H.Adj a b → a ≠ s → a ∈ U → b ∈ U := by
      intro a b hab has ha hb
      obtain ⟨hb_ne, hrb⟩ := hb
      have hadj : Hrem.Adj ⟨b, hb_ne⟩ ⟨a, has⟩ := hab.symm
      exact ha ⟨has, hrb.trans hadj.reachable⟩
    have hreach_s : ∀ x : U, (H.induce U).Reachable x ⟨s, hsU⟩ := fun ⟨x, hxU⟩ ↦
      (hconn x s).elim fun p ↦ canonicalCut_walk_induce hsU hstep p rfl hxU
    exact (SimpleGraph.connected_iff _).mpr
      ⟨fun a b ↦ (hreach_s a).trans (hreach_s b).symm, ⟨⟨s, hsU⟩⟩⟩
  · have hw₀C : w₀ ∈ Set.univ \ U := ⟨Set.mem_univ w₀, hw₀U⟩
    have hreach_w₀ : ∀ x : (Set.univ \ U : Set W),
        (H.induce (Set.univ \ U)).Reachable ⟨w₀, hw₀C⟩ x := by
      rintro ⟨x, _, hxU⟩
      rw [Set.mem_ofPred_eq, not_not] at hxU
      obtain ⟨hx_ne, hrx⟩ := hxU
      refine hrx.elim fun p ↦ ?_
      have hwalk : ∀ {a b : {z : W | z ≠ s}} (q : Hrem.Walk a b)
          (ha : Hrem.Reachable ⟨w₀, hw₀⟩ a),
          (H.induce (Set.univ \ U)).Reachable
            ⟨a.1, Set.mem_univ _, fun h ↦ h ⟨a.2, ha⟩⟩
            ⟨b.1, Set.mem_univ _, fun h ↦ h ⟨b.2, ha.trans ⟨q⟩⟩⟩ := by
        intro a b q
        induction q with
        | nil => intro _; exact .rfl
        | @cons a c b hac q ih =>
          intro ha
          have hc : Hrem.Reachable ⟨w₀, hw₀⟩ c := ha.trans hac.reachable
          have hadjC : (H.induce (Set.univ \ U)).Adj
              ⟨a.1, Set.mem_univ _, fun h ↦ h ⟨a.2, ha⟩⟩
              ⟨c.1, Set.mem_univ _, fun h ↦ h ⟨c.2, hc⟩⟩ := hac
          exact hadjC.reachable.trans (ih hc)
      exact hwalk p .rfl
    exact (SimpleGraph.connected_iff _).mpr
      ⟨fun a b ↦ (hreach_w₀ a).symm.trans (hreach_w₀ b), ⟨⟨w₀, hw₀C⟩⟩⟩

/-- A directed edge `u → v` of `ρ` is a *covering edge* if there is no directed path in `ρ` from
`u` to `v` of length at least `2`. -/
def IsCoveringEdge {W : Type*} {H : SimpleGraph W} (ρ : H.AcyclicOrientation) (u v : W) : Prop :=
  ρ.toDigraph.Adj u v ∧
    ¬ ∃ w : W, ρ.toDigraph.Adj u w ∧ Relation.TransGen ρ.toDigraph.Adj w v

@[simp]
theorem isCoveringEdge_iff {W : Type*} {H : SimpleGraph W} {ρ : H.AcyclicOrientation} {u v : W} :
    IsCoveringEdge ρ u v ↔
      ρ.toDigraph.Adj u v ∧
        ¬ ∃ w : W, ρ.toDigraph.Adj u w ∧ Relation.TransGen ρ.toDigraph.Adj w v :=
  Iff.rfl

theorem not_transGen_transGen_of_isCoveringEdge {W : Type*} {H : SimpleGraph W}
    {ρ : H.AcyclicOrientation} {u₀ v₀ w : W} (hcov : IsCoveringEdge ρ u₀ v₀)
    (huw : Relation.TransGen ρ.toDigraph.Adj u₀ w)
    (hwv : Relation.TransGen ρ.toDigraph.Adj w v₀) : False := by
  induction huw with
  | single h => exact (isCoveringEdge_iff.mp hcov).2 ⟨_, h, hwv⟩
  | tail _ hbw ih => exact ih (.head hbw hwv)

/-- The finite set of covering edges of `ρ` crossing from `U` to `W \ U`. -/
noncomputable def crossingCoveringEdges {W : Type*} [Fintype W] {H : SimpleGraph W}
    (ρ : H.AcyclicOrientation) (U : Set W) : Finset (W × W) := by
  classical
  exact Finset.univ.filter fun p ↦ p.1 ∈ U ∧ p.2 ∉ U ∧ IsCoveringEdge ρ p.1 p.2

@[simp]
theorem mem_crossingCoveringEdges_iff {W : Type*} [Fintype W] {H : SimpleGraph W}
    {ρ : H.AcyclicOrientation} {U : Set W} {p : W × W} :
    p ∈ crossingCoveringEdges ρ U ↔ p.1 ∈ U ∧ p.2 ∉ U ∧ IsCoveringEdge ρ p.1 p.2 := by
  classical
  simp [crossingCoveringEdges]

theorem exists_crossingCoveringEdge_of_transGen {W : Type*} [Fintype W] {H : SimpleGraph W}
    {ρ : H.AcyclicOrientation} {U : Set W} {x y : W}
    (hxy : Relation.TransGen ρ.toDigraph.Adj x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ p ∈ crossingCoveringEdges ρ U,
      Relation.ReflTransGen ρ.toDigraph.Adj x p.1 ∧
      Relation.ReflTransGen ρ.toDigraph.Adj p.2 y := by
  classical
  let mid (a b : W) : Finset W :=
    Finset.univ.filter fun z ↦
      Relation.TransGen ρ.toDigraph.Adj a z ∧ Relation.TransGen ρ.toDigraph.Adj z b
  suffices ∀ n : ℕ, ∀ a b : W, (mid a b).card = n →
      Relation.TransGen ρ.toDigraph.Adj a b → a ∈ U → b ∉ U →
      ∃ p ∈ crossingCoveringEdges ρ U,
        Relation.ReflTransGen ρ.toDigraph.Adj a p.1 ∧
        Relation.ReflTransGen ρ.toDigraph.Adj p.2 b from
    this (mid x y).card x y rfl hxy hx hy
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hcard hab ha hb
    by_cases hmid : ∃ z : W,
        Relation.TransGen ρ.toDigraph.Adj a z ∧ Relation.TransGen ρ.toDigraph.Adj z b
    · obtain ⟨z, haz, hzb⟩ := hmid
      by_cases hz : z ∈ U
      · have hlt : (mid z b).card < n := by
          rw [← hcard]
          refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨haz.trans hw.1, hw.2⟩
          · have hz_in : z ∈ mid a b := by simp [mid, haz, hzb]
            have hz_in' := hsub hz_in
            simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hz_in'
            exact ρ.isAcyclic z hz_in'.1
        obtain ⟨p, hp, hzp, hpb⟩ := ih (mid z b).card hlt z b rfl hzb hz hb
        exact ⟨p, hp, haz.to_reflTransGen.trans hzp, hpb⟩
      · have hlt : (mid a z).card < n := by
          rw [← hcard]
          refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨hw.1, hw.2.trans hzb⟩
          · have hz_in : z ∈ mid a b := by simp [mid, haz, hzb]
            have hz_in' := hsub hz_in
            simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hz_in'
            exact ρ.isAcyclic z hz_in'.2
        obtain ⟨p, hp, hap, hpz⟩ := ih (mid a z).card hlt a z rfl haz ha hz
        exact ⟨p, hp, hap, hpz.trans hzb.to_reflTransGen⟩
    · cases hab with
      | single hadj =>
        have hcov : IsCoveringEdge ρ a b :=
          ⟨hadj, fun ⟨w, haw, hwb⟩ ↦ hmid ⟨w, .single haw, hwb⟩⟩
        exact ⟨(a, b), mem_crossingCoveringEdges_iff.mpr ⟨ha, hb, hcov⟩, .refl, .refl⟩
      | tail hac hcb =>
        exact absurd ⟨_, hac, .single hcb⟩ hmid

theorem crossingCoveringEdges_nonempty {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) {ρ : H.AcyclicOrientation} {U : Set W}
    (hU : U.Nonempty) (hneU : U ≠ Set.univ) (hsc : IsSourceClosed ρ U) :
    (crossingCoveringEdges ρ U).Nonempty := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ : (Set.univ \ U).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun h ↦ hneU (Set.eq_univ_iff_forall.mpr fun w ↦ ?_)
    by_contra hw
    exact Set.eq_empty_iff_forall_notMem.mp h w ⟨Set.mem_univ w, hw⟩
  have hvU : v ∉ U := hv.2
  clear hv
  have hex_adj : ∃ x y : W, x ∈ U ∧ y ∉ U ∧ H.Adj x y := by
    refine (hconn u v).elim fun p ↦ ?_
    have hwalk : ∀ {a b : W} (q : H.Walk a b),
        a ∈ U → b ∉ U → ∃ x y : W, x ∈ U ∧ y ∉ U ∧ H.Adj x y := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a c _ hac q ih =>
        intro ha hb
        by_cases hc : c ∈ U
        · exact ih hc hb
        · exact ⟨a, c, ha, hc, hac⟩
    exact hwalk p hu hvU
  obtain ⟨x, y, hx, hy, hadj⟩ := hex_adj
  have hdir : ρ.toDigraph.Adj x y := by
    rw [isSourceClosed_iff] at hsc
    rcases ρ.adj_iff_or_rev.mp hadj with hxy | hyx
    · exact hxy
    · exact absurd (hsc hyx hx) hy
  obtain ⟨p, hp, _, _⟩ := exists_crossingCoveringEdge_of_transGen (.single hdir) hx hy
  exact ⟨p, hp⟩

/-- Contraction projection identifying `v₀` into `u₀` on `{w : W // w ≠ v₀}`. -/
noncomputable def contractProj {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀) (w : W) :
    {w : W // w ≠ v₀} := by
  classical
  exact if hw : w = v₀ then ⟨u₀, hne⟩ else ⟨w, hw⟩

@[simp]
theorem contractProj_u₀ {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀) :
    contractProj hne u₀ = ⟨u₀, hne⟩ := by
  classical
  simp [contractProj, hne]

@[simp]
theorem contractProj_v₀ {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀) :
    contractProj hne v₀ = ⟨u₀, hne⟩ := by
  classical
  simp [contractProj]

@[simp]
theorem contractProj_coe {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀)
    (a : {w : W // w ≠ v₀}) :
    contractProj hne a.1 = a := by
  classical
  simp [contractProj, a.2]

theorem contractProj_of_ne {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀)
    {w : W} (hw : w ≠ v₀) :
    contractProj hne w = ⟨w, hw⟩ := by
  classical
  simp [contractProj, hw]

theorem eq_or_u₀_v₀_of_contractProj_eq {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀)
    {x y : W} (h : contractProj hne x = contractProj hne y) :
    x = y ∨ (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀) := by
  classical
  by_cases hxv : x = v₀ <;> by_cases hyv : y = v₀
  · exact Or.inl (hxv.trans hyv.symm)
  · subst hxv
    simp only [contractProj, ↓reduceDIte, dite_eq_right hyv, Subtype.mk.injEq] at h
    exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
  · subst hyv
    simp only [contractProj, dite_eq_right hxv, ↓reduceDIte, Subtype.mk.injEq] at h
    exact Or.inr (Or.inl ⟨h, rfl⟩)
  · simp only [contractProj, dite_eq_right hxv, dite_eq_right hyv, Subtype.mk.injEq] at h
    exact Or.inl h

/-- Simple graph obtained by contracting an edge `(u₀, v₀)` of `H`. -/
def contractSimpleGraph {W : Type*} (H : SimpleGraph W) {u₀ v₀ : W} (hne : u₀ ≠ v₀) :
    SimpleGraph {w : W // w ≠ v₀} where
  Adj a b := a ≠ b ∧ ∃ x y : W, contractProj hne x = a ∧ contractProj hne y = b ∧ H.Adj x y
  symm := ⟨fun _ _ ⟨hab, x, y, hx, hy, hadj⟩ ↦ ⟨hab.symm, y, x, hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem contractSimpleGraph_adj {W : Type*} (H : SimpleGraph W) {u₀ v₀ : W} (hne : u₀ ≠ v₀)
    {a b : {w : W // w ≠ v₀}} :
    (contractSimpleGraph H hne).Adj a b ↔
      a ≠ b ∧ ∃ x y : W, contractProj hne x = a ∧ contractProj hne y = b ∧ H.Adj x y :=
  Iff.rfl

/-- Digraph obtained by contracting a covering edge `(u₀, v₀)` of `ρ`. -/
def contractDigraph {W : Type*} {H : SimpleGraph W} (ρ : H.AcyclicOrientation)
    {u₀ v₀ : W} (hne : u₀ ≠ v₀) : Digraph {w : W // w ≠ v₀} where
  Adj a b := a ≠ b ∧
    ∃ x y : W, contractProj hne x = a ∧ contractProj hne y = b ∧ ρ.toDigraph.Adj x y

@[simp]
theorem contractDigraph_adj {W : Type*} {H : SimpleGraph W} (ρ : H.AcyclicOrientation)
    {u₀ v₀ : W} (hne : u₀ ≠ v₀) {a b : {w : W // w ≠ v₀}} :
    (contractDigraph ρ hne).Adj a b ↔
      a ≠ b ∧ ∃ x y : W,
        contractProj hne x = a ∧ contractProj hne y = b ∧ ρ.toDigraph.Adj x y :=
  Iff.rfl

theorem isAcyclic_contractDigraph {W : Type*} {H : SimpleGraph W}
    {ρ : H.AcyclicOrientation} {u₀ v₀ : W} (hcov : IsCoveringEdge ρ u₀ v₀) :
    (contractDigraph ρ (ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1)).IsAcyclic := by
  have hcov_adj := (isCoveringEdge_iff.mp hcov).1
  set hne := ρ.ne_of_adj hcov_adj
  let D' := contractDigraph ρ hne
  let P (a b : {w : W // w ≠ v₀}) : Prop :=
    (∃ x y : W, contractProj hne x = a ∧ contractProj hne y = b ∧
      Relation.TransGen ρ.toDigraph.Adj x y ∧ ¬(x = u₀ ∧ y = v₀)) ∨
    (∃ x y : W, contractProj hne x = a ∧ contractProj hne y = b ∧ x ≠ u₀ ∧
      Relation.TransGen ρ.toDigraph.Adj x v₀ ∧ Relation.TransGen ρ.toDigraph.Adj u₀ y)
  have hP : ∀ {a b : {w : W // w ≠ v₀}}, Relation.TransGen D'.Adj a b → P a b := by
    intro a b hab
    induction hab with
    | single h =>
      obtain ⟨hab_ne, x, y, rfl, rfl, hxy⟩ := h
      refine Or.inl ⟨x, y, rfl, rfl, .single hxy, ?_⟩
      rintro ⟨hx_eq, hy_eq⟩
      rw [hx_eq, hy_eq, contractProj_u₀, contractProj_v₀] at hab_ne
      exact hab_ne rfl
    | @tail b c _ hbc ih =>
      obtain ⟨hbc_ne, x', z, hx'b, hzc, hx'z⟩ := hbc
      rcases ih with ⟨x, y, hxa, hyb, hxy, hnot⟩ | ⟨x, y, hxa, hyb, hxu₀, hxv₀, hu₀y⟩
      · rcases eq_or_u₀_v₀_of_contractProj_eq hne (hyb.trans hx'b.symm) with
          hy_eq | ⟨hy_eq, hx'_eq⟩ | ⟨hy_eq, hx'_eq⟩
        · refine Or.inl ⟨x, z, hxa, hzc, hxy.tail (hy_eq ▸ hx'z), ?_⟩
          rintro ⟨hx_eq, hz_eq⟩
          exact not_transGen_transGen_of_isCoveringEdge hcov
            (hx_eq ▸ hxy) (.single (hz_eq ▸ hy_eq ▸ hx'z))
        · refine Or.inl ⟨x, z, hxa, hzc, ((hy_eq ▸ hxy).tail hcov_adj).tail (hx'_eq ▸ hx'z), ?_⟩
          rintro ⟨_, hz_eq⟩
          have h1 : x' = v₀ := hx'_eq
          have h2 : z = v₀ := hz_eq
          rw [h1, h2] at hx'z
          exact ρ.ne_of_adj hx'z rfl
        · have hxu : x ≠ u₀ := fun h ↦ hnot ⟨h, hy_eq⟩
          exact Or.inr ⟨x, z, hxa, hzc, hxu, hy_eq ▸ hxy, .single (hx'_eq ▸ hx'z)⟩
      · rcases eq_or_u₀_v₀_of_contractProj_eq hne (hyb.trans hx'b.symm) with
          hy_eq | ⟨hy_eq, hx'_eq⟩ | ⟨hy_eq, hx'_eq⟩
        · exact Or.inr ⟨x, z, hxa, hzc, hxu₀, hxv₀, hu₀y.tail (hy_eq ▸ hx'z)⟩
        · exact absurd (hy_eq ▸ hu₀y) (ρ.isAcyclic u₀)
        · exact Or.inr ⟨x, z, hxa, hzc, hxu₀, hxv₀, .single (hx'_eq ▸ hx'z)⟩
  rw [Digraph.isAcyclic_iff]
  intro a haa
  rcases hP haa with ⟨x, y, hxa, hya, hxy, hnot⟩ | ⟨x, y, hxa, hya, hxu₀, hxv₀, hu₀y⟩
  · rcases eq_or_u₀_v₀_of_contractProj_eq hne (hxa.trans hya.symm) with
      hxy_eq | ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
    · exact ρ.isAcyclic x (hxy_eq ▸ hxy)
    · exact hnot ⟨hx_eq, hy_eq⟩
    · exact ρ.isAcyclic u₀ (.head hcov_adj (hx_eq ▸ hy_eq ▸ hxy))
  · rcases eq_or_u₀_v₀_of_contractProj_eq hne (hxa.trans hya.symm) with
      hxy_eq | ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩
    · exact not_transGen_transGen_of_isCoveringEdge hcov hu₀y (hxy_eq ▸ hxv₀)
    · exact hxu₀ hx_eq
    · exact ρ.isAcyclic v₀ (hx_eq ▸ hxv₀)

/-- Contracting a covering edge `(u₀, v₀)` of `ρ` induces a canonical acyclic orientation on
`contractSimpleGraph H hne`. -/
def contractAcyclicOrientation {W : Type*} {H : SimpleGraph W}
    (ρ : H.AcyclicOrientation) {u₀ v₀ : W} (hcov : IsCoveringEdge ρ u₀ v₀) :
    (contractSimpleGraph H (ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1)).AcyclicOrientation where
  toDigraph := contractDigraph ρ (ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1)
  isOrientationOf := by
    have hacyc := isAcyclic_contractDigraph hcov
    refine ⟨hacyc.isOriented, ?_⟩
    ext a b
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, contractDigraph,
      contractSimpleGraph]
    constructor
    · rintro ⟨hab, ⟨_, x, y, hx, hy, hxy⟩ | ⟨_, x, y, hx, hy, hxy⟩⟩
      · exact ⟨hab, x, y, hx, hy, ρ.adj_of_toDigraph_adj hxy⟩
      · exact ⟨hab, y, x, hy, hx, (ρ.adj_of_toDigraph_adj hxy).symm⟩
    · rintro ⟨hab, x, y, hx, hy, hxy⟩
      rcases ρ.adj_iff_or_rev.mp hxy with hdir | hrev
      · exact ⟨hab, Or.inl ⟨hab, x, y, hx, hy, hdir⟩⟩
      · exact ⟨hab, Or.inr ⟨hab.symm, y, x, hy, hx, hrev⟩⟩
  isAcyclic := isAcyclic_contractDigraph hcov

@[simp]
theorem contractAcyclicOrientation_adj {W : Type*} {H : SimpleGraph W}
    (ρ : H.AcyclicOrientation) {u₀ v₀ : W} (hcov : IsCoveringEdge ρ u₀ v₀)
    {a b : {w : W // w ≠ v₀}} :
    (contractAcyclicOrientation ρ hcov).toDigraph.Adj a b ↔
      a ≠ b ∧ ∃ x y : W,
        contractProj (ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1) x = a ∧
        contractProj (ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1) y = b ∧
        ρ.toDigraph.Adj x y :=
  Iff.rfl

theorem connected_contractSimpleGraph {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) {u₀ v₀ : W} (hne : u₀ ≠ v₀) :
    (contractSimpleGraph H hne).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u₀, hne⟩⟩⟩
  refine (hconn a.1 b.1).elim fun p ↦ ?_
  have hwalk : ∀ {x y : W} (q : H.Walk x y),
      (contractSimpleGraph H hne).Reachable (contractProj hne x) (contractProj hne y) := by
    intro x y q
    induction q with
    | nil => exact .rfl
    | @cons x z y hxz q ih =>
      by_cases heq : contractProj hne x = contractProj hne z
      · exact heq ▸ ih
      · have hadj : (contractSimpleGraph H hne).Adj (contractProj hne x) (contractProj hne z) :=
          ⟨heq, x, z, rfl, rfl, hxz⟩
        exact hadj.reachable.trans ih
  simpa only [contractProj_coe] using hwalk p

theorem lift_isSourceClosed {W : Type*} {H : SimpleGraph W}
    {ρ : H.AcyclicOrientation} {u₀ v₀ : W} (hcov : IsCoveringEdge ρ u₀ v₀)
    {U' : Set {w : W // w ≠ v₀}}
    (hsc : IsSourceClosed (contractAcyclicOrientation ρ hcov) U') :
    IsSourceClosed ρ (contractProj (ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1) ⁻¹' U') := by
  set hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
  rw [isSourceClosed_iff]
  rw [isSourceClosed_iff] at hsc
  intro x y hxy hy
  by_cases heq : contractProj hne x = contractProj hne y
  · rw [Set.mem_preimage, heq]
    exact hy
  · have hadj' : (contractAcyclicOrientation ρ hcov).toDigraph.Adj
        (contractProj hne x) (contractProj hne y) :=
      ⟨heq, x, y, rfl, rfl, hxy⟩
    exact hsc hadj' hy

theorem lift_induce_connected {W : Type*} {H : SimpleGraph W}
    {u₀ v₀ : W} (hadj₀ : H.Adj u₀ v₀)
    {U' : Set {w : W // w ≠ v₀}}
    (hconn' : ((contractSimpleGraph H hadj₀.ne).induce U').Connected) :
    (H.induce (contractProj hadj₀.ne ⁻¹' U')).Connected := by
  set hne := hadj₀.ne
  set U := contractProj hne ⁻¹' U'
  obtain ⟨⟨a₀, ha₀⟩⟩ := hconn'.nonempty
  have ha₀U : a₀.1 ∈ U := by simpa [U, contractProj_coe] using ha₀
  have hstep_proj : ∀ x : W, (hx : x ∈ U) →
      (H.induce U).Reachable ⟨x, hx⟩
        ⟨(contractProj hne x).1,
          by simp only [U, Set.mem_preimage, contractProj_coe]; exact hx⟩ := by
    intro x hx
    classical
    by_cases hxv : x = v₀
    · have hu₀U : u₀ ∈ U := by
        change contractProj hne u₀ ∈ U'
        have hx' : contractProj hne x ∈ U' := hx
        have heq : contractProj hne u₀ = contractProj hne x := by
          rw [contractProj_u₀, hxv, contractProj_v₀]
        rwa [heq]
      have hadjU : (H.induce U).Adj ⟨x, hx⟩ ⟨u₀, hu₀U⟩ := hxv ▸ hadj₀.symm
      have hsub :
          (⟨(contractProj hne x).1,
            by simp only [U, Set.mem_preimage, contractProj_coe]; exact hx⟩ : U) =
              ⟨u₀, hu₀U⟩ := by
        ext; simp [hxv, contractProj_v₀]
      rw [hsub]
      exact hadjU.reachable
    · have heq :
          (⟨(contractProj hne x).1,
            by simp only [U, Set.mem_preimage, contractProj_coe]; exact hx⟩ : U) =
              ⟨x, hx⟩ := by
        ext
        simp [contractProj, hxv]
      exact heq ▸ .rfl
  refine (SimpleGraph.connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨a₀.1, ha₀U⟩⟩⟩
  have hwalk : ∀ {a b : U'} (q : ((contractSimpleGraph H hne).induce U').Walk a b),
      (H.induce U).Reachable
        ⟨a.1.1, by simp [U, contractProj_coe]⟩
        ⟨b.1.1, by simp [U, contractProj_coe]⟩ := by
    intro a b q
    induction q with
    | nil => exact .rfl
    | @cons a c b hac q ih =>
      obtain ⟨_, x₁, y₁, hx₁, hy₁, hxy₁⟩ := hac
      have hx₁U : x₁ ∈ U := by
        change contractProj hne x₁ ∈ U'
        rw [hx₁]; exact a.2
      have hy₁U : y₁ ∈ U := by
        change contractProj hne y₁ ∈ U'
        rw [hy₁]; exact c.2
      have h1 : (H.induce U).Reachable
          ⟨a.1.1, by simp [U, contractProj_coe]⟩ ⟨x₁, hx₁U⟩ := by
        have h := hstep_proj x₁ hx₁U
        have heq :
            (⟨(contractProj hne x₁).1,
              by simp only [U, Set.mem_preimage, contractProj_coe]; exact hx₁U⟩ : U) =
                ⟨a.1.1, by simp [U, contractProj_coe]⟩ := by
          ext; simp [hx₁]
        exact (heq ▸ h).symm
      have h2 : (H.induce U).Reachable ⟨x₁, hx₁U⟩ ⟨y₁, hy₁U⟩ :=
        SimpleGraph.Adj.reachable hxy₁
      have h3 : (H.induce U).Reachable ⟨y₁, hy₁U⟩
          ⟨c.1.1, by simp [U, contractProj_coe]⟩ := by
        have h := hstep_proj y₁ hy₁U
        have heq :
            (⟨(contractProj hne y₁).1,
              by simp only [U, Set.mem_preimage, contractProj_coe]; exact hy₁U⟩ : U) =
                ⟨c.1.1, by simp [U, contractProj_coe]⟩ := by
          ext; simp [hy₁]
        exact heq ▸ h
      exact ((h1.trans h2).trans h3).trans ih
  have hx' : contractProj hne x ∈ U' := hx
  have hy' : contractProj hne y ∈ U' := hy
  refine (hconn' ⟨contractProj hne x, hx'⟩ ⟨contractProj hne y, hy'⟩).elim fun q ↦ ?_
  exact (hstep_proj x hx).trans ((hwalk q).trans (hstep_proj y hy).symm)

end CoveringEdgesAndContraction

section SplitCoordinates

private def splitComplEquiv {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀) :
    {i : {w : W // w ≠ u₀} // i ≠ ⟨v₀, Ne.symm hne⟩} ≃
      {a : {w : W // w ≠ v₀} // a ≠ ⟨u₀, hne⟩} where
  toFun p := ⟨⟨p.1.1, fun h ↦ p.2 (Subtype.ext h)⟩, fun h ↦ p.1.2 (congrArg Subtype.val h)⟩
  invFun q := ⟨⟨q.1.1, fun h ↦ q.2 (Subtype.ext h)⟩, fun h ↦ q.1.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splits `{w : W // w ≠ u₀} → ℝ` into the `v₀` coordinate and
`{a : {w // w ≠ v₀} // a ≠ ⟨u₀, hne⟩} → ℝ` while preserving Lebesgue measure. -/
noncomputable def splitCoordEquiv {W : Type*} [Fintype W] [DecidableEq W] {u₀ v₀ : W}
    (hne : u₀ ≠ v₀) :
    ({w : W // w ≠ u₀} → ℝ) ≃ᵐ ℝ × ({a : {w : W // w ≠ v₀} // a ≠ ⟨u₀, hne⟩} → ℝ) :=
  (Homeomorph.piSplitAt (⟨v₀, Ne.symm hne⟩ : {w : W // w ≠ u₀})
    (fun _ ↦ ℝ)).toMeasurableEquiv.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (splitComplEquiv hne)))

theorem measurePreserving_splitCoordEquiv {W : Type*} [Fintype W] [DecidableEq W]
    {u₀ v₀ : W} (hne : u₀ ≠ v₀) :
    MeasurePreserving (splitCoordEquiv hne) volume volume := by
  have mp1 : MeasurePreserving
      (Homeomorph.piSplitAt (⟨v₀, Ne.symm hne⟩ : {w : W // w ≠ u₀})
        (fun _ ↦ ℝ)).toMeasurableEquiv
      volume (volume.prod volume) := by
    rw [volume_pi, volume_pi]
    exact TauCeti.measurePreserving_piSplitAt (fun _ ↦ (volume : Measure ℝ))
      (⟨v₀, Ne.symm hne⟩ : {w : W // w ≠ u₀})
  have mp2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (splitComplEquiv hne)))
      (volume.prod volume) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_measurePreserving_piCongrLeft _ (splitComplEquiv hne))
  exact mp2.comp mp1

theorem splitCoordEquiv_symm_apply {W : Type*} [Fintype W] [DecidableEq W]
    {u₀ v₀ : W} (hne : u₀ ≠ v₀)
    (r : ℝ) (γ : {a : {w : W // w ≠ v₀} // a ≠ ⟨u₀, hne⟩} → ℝ) (i : {w : W // w ≠ u₀}) :
    (splitCoordEquiv hne).symm (r, γ) i =
      if hi : i.1 = v₀ then r
      else γ ⟨⟨i.1, hi⟩, fun h ↦ i.2 (congrArg Subtype.val h)⟩ := by
  unfold splitCoordEquiv
  rw [MeasurableEquiv.trans_symm]
  dsimp only [MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr]
  by_cases hi : i.1 = v₀
  · have hiv : i = ⟨v₀, Ne.symm hne⟩ := Subtype.ext hi
    subst hiv
    simp [Homeomorph.piSplitAt]
  · have hiv : i ≠ ⟨v₀, Ne.symm hne⟩ := fun h ↦ hi (congrArg Subtype.val h)
    simp [Homeomorph.piSplitAt, hi, hiv, MeasurableEquiv.piCongrLeft, splitComplEquiv]

end SplitCoordinates

end Papers.arxiv_2112_09028
