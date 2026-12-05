module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On the packing/covering
   conjecture of infinite matroids", arXiv:2103.14881, https://arxiv.org/abs/2103.14881, DOI:
   https://doi.org/10.1007/s11856-023-2595-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14881.OrientationApp

/-!
# Finite Converse, Counterexamples, and Two-Sided Orientation Problem (§7)

This module formalizes the remaining Section 7 results of Attila Joó's paper *"On the
Packing/Covering Conjecture of Infinite Matroids"* (`arXiv:2103.14881`,
`main.tex` lines 1129–1151): the finite loopless converse to
Theorem `\ref{t: indegree demand}`, sharpness witnesses, the one-way infinite path
counterexample, and the finite two-sided orientation theorem (Frank 1978).

All declarations depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `exists_not_exists_above_of_certificate_finite`, `not_exists_above_iff_exists_certificate_finite`:
  finite loopless converse and characterization.
- `exists_finite_certificate_and_above_of_loop`,
  `exists_finite_loopless_certificate_and_above_of_zero`: sharpness witnesses showing necessity of
  `[G.Loopless]` and `∀ v ∈ V', o v ≠ 0`.
- `oneWayPathGraph`, `oneWayPathGraph_simple`, `exists_certificate_and_above_infinite_path`:
  counterexample showing the converse fails on the one-way infinite path.
- `TwoSidedOrientationProblem`, `twoSidedOrientationProblem_def`,
  `twoSidedOrientationProblem_finite`: open two-sided orientation question for countable graphs and
  unconditional proof for finite multigraphs via `Graph.exists_orientation_indegree_mem_Icc_iff`.
-/

public section

open Set

namespace Papers.arxiv_2103_14881

universe u v

/-! ### Finite Converse, Sharpness Witnesses, and One-Way Path Counterexample -/

section FiniteConverseAndCounterexamples

/-- **Finite converse** (`main.tex` lines 1129–1132): on a finite loopless multigraph `G`, a
certificate `(V', D)` with `o v ≠ 0` for `v ∈ V'` implies there is no orientation above `o`. -/
theorem exists_not_exists_above_of_certificate_finite {V : Type u} {E : Type v}
    (G : Graph V E) [Finite G.vertexSet] [Finite G.edgeSet] [G.Loopless]
    {o : G.vertexSet → ℤ} {V' : Set G.vertexSet} {D : G.Orientation}
    (hne : ∀ v ∈ V', o v ≠ 0)
    (hbelow : ∀ v ∈ V', IsBelowAt o D v)
    (hstrict : ∃ v ∈ V', IsStrictlyBelowAt o D v)
    (hor : ∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V') :
    ¬ ∃ D₀ : G.Orientation, IsAbove o D₀ := by
  classical
  have := Fintype.ofFinite G.vertexSet
  have := Fintype.ofFinite G.edgeSet
  rintro ⟨D₀, hD₀⟩
  obtain ⟨v₀, hv₀, hstrict₀⟩ := hstrict
  let S : Finset G.vertexSet := V'.toFinset
  have hle : ∀ v ∈ S, D.indegree v ≤ D₀.indegree v := by
    intro v hv
    have hv' : v ∈ V' := mem_toFinset.mp hv
    have hloop0 : (G.internalEdges {v}).card = 0 := by
      rw [G.card_internalEdges_singleton, G.loopSet_eq_empty, Set.ncard_empty]
    have hcap :
        o v ≤ 0 → (-o v).toNat ≤ (G.incidentEdges {v}).card + (G.internalEdges {v}).card := by
      intro hp
      have hsub := hbelow v hv'
      rw [isBelowAt_def, isAboveAt_def] at hsub
      have hge := hsub.1 (by simp only [Pi.neg_apply]; omega)
      rw [encard_ingoingEdges_eq_indegree, Nat.cast_le] at hge
      have hsum := indegree_add_indegree_reverse D v
      simp only [Pi.neg_apply] at hge
      omega
    have hD_le := (isBelowAt_iff_indegree_le o D v hcap).mp (hbelow v hv')
    have hD₀_ge := (isAboveAt_iff_le_indegree o D₀ v).mp ((isAbove_def o D₀).mp hD₀ v)
    have hvne := hne v hv'
    rcases lt_or_gt_of_ne hvne with hneg | hpos
    · have h1 : o v ≤ 0 := hneg.le
      have h2 : ¬ (0 ≤ o v) := not_le_of_gt hneg
      simp only [h1, h2, hloop0, ↓reduceIte, add_zero] at hD_le hD₀_ge
      exact hD_le.trans hD₀_ge
    · have h1 : ¬ (o v ≤ 0) := not_le_of_gt hpos
      have h2 : 0 ≤ o v := hpos.le
      simp only [h1, h2, hloop0, ↓reduceIte, zero_add] at hD_le hD₀_ge
      exact hD_le.trans hD₀_ge
  have hlt : D.indegree v₀ < D₀.indegree v₀ := by
    have hD₀_ge := (isAboveAt_iff_le_indegree o D₀ v₀).mp ((isAbove_def o D₀).mp hD₀ v₀)
    have hsum := indegree_add_indegree_reverse D v₀
    have hloop0 : (G.internalEdges {v₀}).card = 0 := by
      rw [G.card_internalEdges_singleton, G.loopSet_eq_empty, Set.ncard_empty]
    rw [isStrictlyBelowAt_def, isStrictlyAboveAt_def] at hstrict₀
    rcases lt_or_gt_of_ne (hne v₀ hv₀) with hneg | hpos
    · have h1 : ¬ (0 ≤ o v₀) := not_le_of_gt hneg
      simp only [h1, ↓reduceIte] at hD₀_ge
      have hst := hstrict₀.1 (by simp only [Pi.neg_apply]; omega)
      rw [encard_ingoingEdges_eq_indegree, Nat.cast_lt] at hst
      simp only [Pi.neg_apply] at hst
      omega
    · have h1 : 0 ≤ o v₀ := hpos.le
      simp only [h1, ↓reduceIte] at hD₀_ge
      have hst := hstrict₀.2 (by simp only [Pi.neg_apply]; omega)
      rw [← (toFinite (nonIngoingEdges D.reverse v₀)).cast_ncard_eq, Nat.cast_lt,
        ncard_nonIngoingEdges_reverse_eq_indegree] at hst
      simp only [Pi.neg_apply, neg_neg] at hst
      omega
  have hsum_lt : ∑ v ∈ S, D.indegree v < ∑ v ∈ S, D₀.indegree v :=
    Finset.sum_lt_sum hle ⟨v₀, mem_toFinset.mpr hv₀, hlt⟩
  have hsum_D₀ : ∑ v ∈ S, D₀.indegree v ≤ (G.incidentEdges S).card :=
    D₀.sum_indegree_le_card_incidentEdges S
  have hsum_D : ∑ v ∈ S, D.indegree v = (G.incidentEdges S).card := by
    rw [D.sum_indegree_eq_card_filter S]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph.mem_incidentEdges, mem_toFinset,
      S]
    refine ⟨fun h ↦ ⟨D.head e, h, D.head_inc e⟩, fun ⟨x, hx, hinc⟩ ↦ ?_⟩
    rcases hinc.eq_or_eq_of_isLink (D.isLink e) with htail | hhead
    · exact hor e (Subtype.ext htail.symm ▸ hx)
    · exact Subtype.ext hhead.symm ▸ hx
  omega

/-- **Finite loopless characterization** (`main.tex` line 1131): on a finite loopless multigraph,
existence of an orientation above `o` fails iff there is a certificate `(V', D)` with `o ≠ 0` on
`V'`. -/
theorem not_exists_above_iff_exists_certificate_finite {V : Type u} {E : Type v}
    (G : Graph V E) [Finite G.vertexSet] [Finite G.edgeSet] [G.Loopless]
    (o : G.vertexSet → ℤ) :
    (¬ ∃ D : G.Orientation, IsAbove o D) ↔
      ∃ (V' : Set G.vertexSet) (D : G.Orientation),
        (∀ v ∈ V', o v ≠ 0) ∧
        (∀ v ∈ V', IsBelowAt o D v) ∧
        (∃ v ∈ V', IsStrictlyBelowAt o D v) ∧
        (∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V') := by
  refine ⟨fun hno ↦ ?_, fun ⟨V', D, hne, hb, hs, hor⟩ ↦
    exists_not_exists_above_of_certificate_finite G hne hb hs hor⟩
  refine exists_orientation_certificate_ne_zero_of_not_exists_above_aux G o ?_ hno
  intro M N _ _ hMN hcnt
  have : M.Finitary := ⟨fun I h ↦ h I Subset.rfl (Set.toFinite I)⟩
  have : N.Finitary := ⟨fun I h ↦ h I Subset.rfl (Set.toFinite I)⟩
  exact Matroid.HasIntersectionProperty.of_countable_finitary hMN hcnt

/-- **Finite counterexample for loops** (`main.tex:1129–1132`): on the finite one-loop bouquet
with `o ≡ 1` (satisfying the Section 7 standing bound `|o v| ≤ d(v)`), a certificate `(V', D)`
with `o v ≠ 0` on `V'` exists even though `D` is above `o`. -/
theorem exists_finite_certificate_and_above_of_loop :
    ∃ (V E : Type) (G : Graph V E) (_ : Finite G.vertexSet) (_ : Fintype G.edgeSet)
      (o : G.vertexSet → ℤ) (V' : Set G.vertexSet) (D : G.Orientation),
      (∀ v : G.vertexSet, (o v).natAbs ≤ (G.incidentEdges {v}).card) ∧
      (∀ v ∈ V', o v ≠ 0) ∧
      (∀ v ∈ V', IsBelowAt o D v) ∧
      (∃ v ∈ V', IsStrictlyBelowAt o D v) ∧
      (∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V') ∧
      (∃ D₀ : G.Orientation, IsAbove o D₀) := by
  classical
  let G : Graph Unit Unit := Graph.bouquet () ({()} : Set Unit)
  let o : G.vertexSet → ℤ := fun _ ↦ 1
  let D : G.Orientation := Graph.Orientation.ofEdgeEnds G
  have hv₀ : () ∈ G.vertexSet := by simp [G]
  let v₀ : G.vertexSet := ⟨(), hv₀⟩
  have he₀ : () ∈ G.edgeSet := by simp [G]
  have hbound : ∀ v : G.vertexSet, (o v).natAbs ≤ (G.incidentEdges {v}).card := fun v ↦ by
    have hmem : ⟨(), he₀⟩ ∈ G.incidentEdges {v} := by
      rw [Graph.mem_incidentEdges]
      refine ⟨v, Finset.mem_singleton_self v, ⟨(), ?_⟩⟩
      have hv1 : v.1 = () := rfl
      rw [hv1]
      simp [G]
    have hpos : 0 < (G.incidentEdges {v}).card := Finset.card_pos.mpr ⟨⟨(), he₀⟩, hmem⟩
    simpa [o] using hpos
  have hnon_empty : ∀ v : G.vertexSet, nonIngoingEdges D.reverse v = ∅ := fun v ↦ by
    ext e
    simp only [mem_nonIngoingEdges_iff, D.reverse_head, mem_empty_iff_false, iff_false, not_and,
      not_not]
    intro _
    exact Subtype.ext (by rfl : (D.tail e).1 = v.1)
  have hstrict : IsStrictlyBelowAt o D v₀ := by
    rw [isStrictlyBelowAt_def, isStrictlyAboveAt_def]
    refine ⟨fun h ↦ by simp [o] at h, fun _ ↦ ?_⟩
    rw [hnon_empty v₀, encard_empty]
    simp [o]
  refine ⟨Unit, Unit, G, inferInstance, inferInstance, o, Set.univ, D,
    hbound, fun _ _ ↦ by simp [o], fun v _ ↦ ?_, ⟨v₀, mem_univ v₀, hstrict⟩,
    fun _ _ ↦ mem_univ _, ⟨D, (isAbove_def o D).mpr fun v ↦ ?_⟩⟩
  · rw [isBelowAt_def, isAboveAt_def]
    refine ⟨fun h ↦ by simp [o] at h, fun _ ↦ ?_⟩
    rw [hnon_empty v, encard_empty]
    simp [o]
  · rw [isAboveAt_def]
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp [o] at h⟩
    have hmem : ⟨(), he₀⟩ ∈ ingoingEdges D v := by
      rw [mem_ingoingEdges_iff]
      exact Subtype.ext (by rfl : (D.head ⟨(), he₀⟩).1 = v.1)
    simpa [o] using one_le_encard_iff_nonempty.mpr ⟨⟨(), he₀⟩, hmem⟩

/-- **Finite simple counterexample for `o ≡ 0`** (`main.tex:1129–1132`): on a finite simple
1-edge graph `K₂` with `o ≡ 0` (satisfying the Section 7 standing bound `|o v| ≤ d(v)`), a
certificate `(V', D)` exists even though `D` is above `o`. -/
theorem exists_finite_loopless_certificate_and_above_of_zero :
    ∃ (V E : Type) (G : Graph V E) (_ : Finite G.vertexSet) (_ : Fintype G.edgeSet)
      (_ : G.Loopless) (o : G.vertexSet → ℤ) (V' : Set G.vertexSet) (D : G.Orientation),
      G.Simple ∧
      (∀ v : G.vertexSet, (o v).natAbs ≤ (G.incidentEdges {v}).card) ∧
      (∀ v ∈ V', IsBelowAt o D v) ∧
      (∃ v ∈ V', IsStrictlyBelowAt o D v) ∧
      (∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V') ∧
      (∃ D₀ : G.Orientation, IsAbove o D₀) := by
  classical
  let G : Graph Bool Unit := Graph.banana false true ({()} : Set Unit)
  have hll : G.Loopless := ⟨fun e x h ↦ by simp [G] at h⟩
  have hsimple : G.Simple := @Graph.Simple.mk _ _ G hll (fun _ _ _ _ _ _ ↦ rfl)
  let o : G.vertexSet → ℤ := fun _ ↦ 0
  have hbound : ∀ v : G.vertexSet, (o v).natAbs ≤ (G.incidentEdges {v}).card := fun _ ↦ by
    simp [o]
  have hv_false : false ∈ G.vertexSet := by simp [G]
  have hv_true : true ∈ G.vertexSet := by simp [G]
  let vF : G.vertexSet := ⟨false, hv_false⟩
  let vT : G.vertexSet := ⟨true, hv_true⟩
  have hincT : ∀ e : G.edgeSet, G.Inc e.1 vT.1 := fun e ↦ by
    simp [G, vT, Graph.banana_inc]
  let D : G.Orientation := Graph.Orientation.ofHead (fun _ ↦ vT) hincT
  have he₀ : () ∈ G.edgeSet := by simp [G]
  have htail₀ : D.tail ⟨(), he₀⟩ = vF := by
    have hlink : G.IsLink () false true := by simp [G]
    have hD : G.IsLink () (D.tail ⟨(), he₀⟩).1 true := by
      simpa [D, vT, Graph.Orientation.ofHead_head] using D.isLink ⟨(), he₀⟩
    exact Subtype.ext (hD.left_unique hlink)
  have hstrict : IsStrictlyBelowAt o D vF := by
    rw [isStrictlyBelowAt_def, isStrictlyAboveAt_def]
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp [o] at h⟩
    have hmem : ⟨(), he₀⟩ ∈ ingoingEdges D.reverse vF := by
      rw [mem_ingoingEdges_iff, D.reverse_head]
      exact htail₀
    have h1 : (1 : ℕ∞) ≤ (ingoingEdges D.reverse vF).encard :=
      one_le_encard_iff_nonempty.mpr ⟨⟨(), he₀⟩, hmem⟩
    simp only [Pi.neg_apply, neg_zero, Int.toNat_zero, Nat.cast_zero, o]
    exact lt_of_lt_of_le (by decide) h1
  refine ⟨Bool, Unit, G, inferInstance, inferInstance, hll, o, Set.univ, D,
    hsimple, hbound, fun v _ ↦ ?_, ⟨vF, mem_univ vF, hstrict⟩, fun _ _ ↦ mem_univ _,
    ⟨D, (isAbove_def o D).mpr fun v ↦ ?_⟩⟩
  · rw [isBelowAt_def, isAboveAt_def]
    exact ⟨fun _ ↦ by simp [o], fun h ↦ by simp [o] at h⟩
  · rw [isAboveAt_def]
    exact ⟨fun _ ↦ by simp [o], fun h ↦ by simp [o] at h⟩

/-- The one-way infinite path graph on `ℕ`, with edge `n : ℕ` joining `n` and `n + 1`. -/
@[expose] def oneWayPathGraph : Graph ℕ ℕ where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e)
  isLink_symm _ _ :=
    ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Membership in `oneWayPathGraph.vertexSet`. -/
@[simp]
theorem oneWayPathGraph_vertexSet : oneWayPathGraph.vertexSet = Set.univ := rfl

/-- Membership in `oneWayPathGraph.edgeSet`. -/
@[simp]
theorem oneWayPathGraph_edgeSet : oneWayPathGraph.edgeSet = Set.univ := rfl

/-- Incidence characterization for `oneWayPathGraph`. -/
@[simp]
theorem oneWayPathGraph_isLink (e x y : ℕ) :
    oneWayPathGraph.IsLink e x y ↔ (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e) := Iff.rfl

/-- `oneWayPathGraph` is a simple graph (loopless and no parallel edges). -/
theorem oneWayPathGraph_simple : oneWayPathGraph.Simple where
  not_isLoopAt e x h := by
    rw [← Graph.isLink_self_iff, oneWayPathGraph_isLink] at h
    rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> omega
  eq_of_isLink := by
    rintro e f x y h1 h2
    rw [oneWayPathGraph_isLink] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- **Infinite converse counterexample** (`main.tex` lines 1132–1136): on the one-way infinite
path with constant lower bound `o ≡ 1`, orienting every edge `n → n + 1` yields a certificate on
`V' = Set.univ`, while the reverse orientation `n + 1 → n` is above `o`. -/
theorem exists_certificate_and_above_infinite_path :
    let o : oneWayPathGraph.vertexSet → ℤ := fun _ ↦ 1
    (∃ (V' : Set oneWayPathGraph.vertexSet) (D : oneWayPathGraph.Orientation),
      (∀ v ∈ V', o v ≠ 0) ∧
      (∀ v ∈ V', IsBelowAt o D v) ∧
      (∃ v ∈ V', IsStrictlyBelowAt o D v) ∧
      (∀ e : oneWayPathGraph.edgeSet, D.tail e ∈ V' → D.head e ∈ V')) ∧
    (∃ D_above : oneWayPathGraph.Orientation, IsAbove o D_above) := by
  intro o
  have hinc_succ : ∀ e : oneWayPathGraph.edgeSet, oneWayPathGraph.Inc e.1 (e.1 + 1) :=
    fun e ↦ ⟨e.1, (oneWayPathGraph_isLink e.1 (e.1 + 1) e.1).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hinc_self : ∀ e : oneWayPathGraph.edgeSet, oneWayPathGraph.Inc e.1 e.1 :=
    fun e ↦ ⟨e.1 + 1, (oneWayPathGraph_isLink e.1 e.1 (e.1 + 1)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let D_right : oneWayPathGraph.Orientation :=
    Graph.Orientation.ofHead (fun e ↦ ⟨e.1 + 1, trivial⟩) hinc_succ
  let D_left : oneWayPathGraph.Orientation :=
    Graph.Orientation.ofHead (fun e ↦ ⟨e.1, trivial⟩) hinc_self
  let v₀ : oneWayPathGraph.vertexSet := ⟨0, trivial⟩
  have hstrict₀ : IsStrictlyBelowAt o D_right v₀ := by
    rw [isStrictlyBelowAt_def, isStrictlyAboveAt_def]
    refine ⟨fun h ↦ by simp only [Pi.neg_apply, o] at h; omega, fun _ ↦ ?_⟩
    have hemp : nonIngoingEdges D_right.reverse v₀ = ∅ := by
      ext e
      simp only [mem_nonIngoingEdges_iff, D_right.reverse_head, mem_empty_iff_false, iff_false,
        not_and, not_not]
      intro hinc
      have hhead : D_right.head e = ⟨e.1 + 1, trivial⟩ :=
        Graph.Orientation.ofHead_head _ hinc_succ e
      rcases hinc.eq_or_eq_of_isLink (D_right.isLink e) with htail | hhead'
      · exact Subtype.ext htail.symm
      · exfalso
        have : e.1 + 1 = 0 := by
          have := congrArg Subtype.val (hhead.symm.trans (Subtype.ext hhead'.symm))
          exact this
        omega
    rw [hemp, encard_empty]
    simp only [Pi.neg_apply, neg_neg, o]
    decide
  refine ⟨⟨Set.univ, D_right, fun _ _ ↦ by simp [o], fun v _ ↦ ?_, ⟨v₀, mem_univ v₀, hstrict₀⟩,
    fun _ _ ↦ mem_univ _⟩, ⟨D_left, (isAbove_def o D_left).mpr fun v ↦ ?_⟩⟩
  · rw [isBelowAt_def, isAboveAt_def]
    refine ⟨fun h ↦ by simp only [Pi.neg_apply, o] at h; omega, fun _ ↦ ?_⟩
    simp only [Pi.neg_apply, neg_neg]
    have hsub :
        nonIngoingEdges D_right.reverse v ⊆ {e : oneWayPathGraph.edgeSet | e.1 + 1 = v.1} := by
      intro e he
      have hhead : D_right.head e = ⟨e.1 + 1, trivial⟩ :=
        Graph.Orientation.ofHead_head _ hinc_succ e
      have he' := nonIngoingEdges_reverse_subset_ingoingEdges D_right v he
      rw [mem_ingoingEdges_iff, hhead] at he'
      exact congrArg Subtype.val he'
    have hsubsing : ({e : oneWayPathGraph.edgeSet | e.1 + 1 = v.1}).Subsingleton := by
      intro e₁ h1 e₂ h2
      dsimp only [mem_ofPred_eq] at h1 h2
      exact Subtype.ext (by omega)
    exact (encard_mono hsub).trans (Set.encard_le_one_iff_subsingleton.mpr hsubsing)
  · rw [isAboveAt_def]
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp [o] at h⟩
    have he : v.1 ∈ oneWayPathGraph.edgeSet := by simp
    have hmem : ⟨v.1, he⟩ ∈ ingoingEdges D_left v := by
      rw [mem_ingoingEdges_iff]
      exact Graph.Orientation.ofHead_head _ hinc_self ⟨v.1, he⟩
    have hle : (1 : ℕ∞) ≤ (ingoingEdges D_left v).encard :=
      one_le_encard_iff_nonempty.mpr ⟨⟨v.1, he⟩, hmem⟩
    simpa [o] using hle

end FiniteConverseAndCounterexamples

/-! ### Two-Sided Orientation Problem (`\begin{quest}`, Frank 1978) -/

section TwoSidedOrientation

/-- **Two-sided degree-constrained orientation problem** (`main.tex` lines 1142–1147): does every
countable multigraph with consistent bounds `(o, p)` admitting orientations `D_o` above `o` and
`D_p` below `p` admit a single orientation simultaneously above `o` and below `p`? -/
def TwoSidedOrientationProblem : Prop :=
  ∀ (V : Type u) (E : Type v) (G : Graph V E) [Countable G.edgeSet] (o p : G.vertexSet → ℤ),
    IsConsistentBounds o p →
      (∃ D_o : G.Orientation, IsAbove o D_o) →
      (∃ D_p : G.Orientation, IsBelow p D_p) →
      ∃ D : G.Orientation, IsAbove o D ∧ IsBelow p D

/-- Definitional unfolding of `TwoSidedOrientationProblem`. -/
theorem twoSidedOrientationProblem_def :
    TwoSidedOrientationProblem.{u, v} ↔
      ∀ (V : Type u) (E : Type v) (G : Graph V E) [Countable G.edgeSet] (o p : G.vertexSet → ℤ),
        IsConsistentBounds o p →
          (∃ D_o : G.Orientation, IsAbove o D_o) →
          (∃ D_p : G.Orientation, IsBelow p D_p) →
          ∃ D : G.Orientation, IsAbove o D ∧ IsBelow p D := Iff.rfl

/-- **Finite two-sided orientation theorem** (Frank 1978, `main.tex` lines 1149–1150): for any
finite multigraph `G` (loops and parallel edges allowed) and bounds `o, p : G.vertexSet → ℤ`,
consistency together with separate orientations above `o` and below `p` implies a single
orientation simultaneously above `o` and below `p`. -/
theorem twoSidedOrientationProblem_finite {V : Type u} {E : Type v} (G : Graph V E)
    [Finite G.vertexSet] [Finite G.edgeSet] (o p : G.vertexSet → ℤ)
    (hcons : IsConsistentBounds o p)
    (ho : ∃ D_o : G.Orientation, IsAbove o D_o)
    (hp : ∃ D_p : G.Orientation, IsBelow p D_p) :
    ∃ D : G.Orientation, IsAbove o D ∧ IsBelow p D := by
  classical
  have := Fintype.ofFinite G.vertexSet
  have := Fintype.ofFinite G.edgeSet
  obtain ⟨D_o, hD_o⟩ := ho
  obtain ⟨D_p, hD_p⟩ := hp
  have hcap : ∀ v : G.vertexSet,
      p v ≤ 0 → (-p v).toNat ≤ (G.incidentEdges {v}).card + (G.internalEdges {v}).card := by
    intro v hp0
    have hsub := (isBelow_def p D_p).mp hD_p v
    rw [isBelowAt_def, isAboveAt_def] at hsub
    have hge := hsub.1 (by simp only [Pi.neg_apply]; omega)
    rw [encard_ingoingEdges_eq_indegree, Nat.cast_le] at hge
    have hsum := indegree_add_indegree_reverse D_p v
    simp only [Pi.neg_apply] at hge
    omega
  let a : G.vertexSet → ℕ := fun v ↦
    if 0 ≤ o v then (o v).toNat else (G.incidentEdges {v}).card - (-o v).toNat
  let b : G.vertexSet → ℕ := fun v ↦
    if p v ≤ 0 then (G.incidentEdges {v}).card + (G.internalEdges {v}).card - (-p v).toNat
    else (G.internalEdges {v}).card + (p v).toNat
  have hab : a ≤ b := fun v ↦ by
    obtain ⟨D_v, hDv_o, hDv_p⟩ := (isConsistentBounds_def o p).mp hcons v
    have h1 := (isAboveAt_iff_le_indegree o D_v v).mp hDv_o
    have h2 := (isBelowAt_iff_indegree_le p D_v v (hcap v)).mp hDv_p
    exact h1.trans h2
  have ha_inc : ∀ S : Finset G.vertexSet, ∑ v ∈ S, a v ≤ (G.incidentEdges S).card := fun S ↦ by
    have hle : ∀ v ∈ S, a v ≤ D_o.indegree v :=
      fun v _ ↦ (isAboveAt_iff_le_indegree o D_o v).mp ((isAbove_def o D_o).mp hD_o v)
    exact (Finset.sum_le_sum hle).trans (D_o.sum_indegree_le_card_incidentEdges S)
  have hb_int : ∀ S : Finset G.vertexSet, (G.internalEdges S).card ≤ ∑ v ∈ S, b v := fun S ↦ by
    have hle : ∀ v ∈ S, D_p.indegree v ≤ b v :=
      fun v _ ↦ (isBelowAt_iff_indegree_le p D_p v (hcap v)).mp ((isBelow_def p D_p).mp hD_p v)
    exact (D_p.card_internalEdges_le_sum_indegree S).trans (Finset.sum_le_sum hle)
  obtain ⟨D, hD⟩ := (Graph.exists_orientation_indegree_mem_Icc_iff hab).mpr ⟨hb_int, ha_inc⟩
  refine ⟨D, (isAbove_def o D).mpr fun v ↦ ?_, (isBelow_def p D).mpr fun v ↦ ?_⟩
  · exact (isAboveAt_iff_le_indegree o D v).mpr (hD v).1
  · exact (isBelowAt_iff_indegree_le p D v (hcap v)).mpr (hD v).2

end TwoSidedOrientation

end Papers.arxiv_2103_14881
