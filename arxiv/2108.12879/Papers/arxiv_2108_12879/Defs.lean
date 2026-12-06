module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Matching
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Rat.Defs
public import PaperLib.Combinatorics.GraphMinor.CliqueSum
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for Hardness of Counting Perfect Matchings in $K_8$-Minor-Free Graphs

This module defines the core mathematical objects of Curticapean and Xia
("Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", `arXiv:2108.12879`):

* Weighted and unweighted perfect matching counts (`perfMatchWeighted`, `perfMatchWeightedInt`,
  `perfMatchCount`, Eq. `eq: perfmatch`) and the crossing sign factor `chi` (Eq. `eq: chi_ef`).
* Graph minor models (`SimpleGraph.IsMinorModel`, Def. `def:minor-model`), Hadwiger number
  (`SimpleGraph.hadwigerNum`), clique-sums (`IsCliqueSum`), and Fact `fact: clique-sum`
  (`fact_cliqueSum_hadwigerNum`).
* Outer-face plane graphs (`wheelExtend`, `IsOuterPlaneGraph`), vertex blowups (`BlowupVert`,
  `blowupGraph`), ring blowups (`IsRingBlowup`, Def. `def: planar-blowup`), and simple rings /
  simple ring blowups (`IsSimpleRing`, `IsSimpleRingBlowup`, Def. 12).
* Encoded graph families (`UnweightedGraph`, `RingBlowupGraph`, `K8MinorFreeGraph`,
  `ThreeRegularGraph`, `SignedGraph`, `SignedRingBlowupGraph`) for `#P`-hardness under
  `Cslib.Complexity.CountingTuringHard`.
-/

public section

namespace Papers.arxiv_2108_12879

universe u

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Weighted and Unweighted Perfect Matchings -/

section PerfectMatchings

variable {V W : Type*}

/-- The weighted sum of perfect matchings of a finite simple graph `G` with edge weights
`w : Sym2 V → R` (Eq. `eq: perfmatch` in `per-hadw.tex`). -/
@[expose]
noncomputable def perfMatchWeighted {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) : R := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ∑ M : {M : G.Subgraph // M.IsPerfectMatching}, ∏ e ∈ M.1.edgeSet.toFinset, w e

/-- Rational-weighted perfect matching sum (`#PerfMatch(G)` over `ℚ`). -/
noncomputable abbrev perfMatchWeightedRat [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℚ) : ℚ :=
  perfMatchWeighted G w

/-- Integer-weighted perfect matching sum (`#PerfMatch(G)` over `ℤ`). -/
noncomputable abbrev perfMatchWeightedInt [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℤ) : ℤ :=
  perfMatchWeighted G w

/-- Unweighted perfect matching count of a simple graph `G`. -/
@[expose]
noncomputable def perfMatchCount (G : SimpleGraph V) : ℕ :=
  Nat.card {M : G.Subgraph // M.IsPerfectMatching}

/-- The sign factor `χ_{e,f}(M)` (Eq. `eq: chi_ef`): `-1` if both `e` and `f` belong to the
perfect matching `M`, and `1` otherwise. -/
@[expose]
noncomputable def chi {R : Type*} [Ring R] {G : SimpleGraph V}
    (e f : Sym2 V) (M : G.Subgraph) : R := by
  classical
  exact if e ∈ M.edgeSet ∧ f ∈ M.edgeSet then -1 else 1

theorem chi_eq_neg_one_of_mem {R : Type*} [Ring R] {G : SimpleGraph V}
    {e f : Sym2 V} {M : G.Subgraph} (he : e ∈ M.edgeSet) (hf : f ∈ M.edgeSet) :
    chi (R := R) e f M = -1 := by
  classical
  simp [chi, he, hf]

theorem chi_eq_one_of_not_mem {R : Type*} [Ring R] {G : SimpleGraph V}
    {e f : Sym2 V} {M : G.Subgraph} (h : ¬ (e ∈ M.edgeSet ∧ f ∈ M.edgeSet)) :
    chi (R := R) e f M = 1 := by
  classical
  simp [chi, h]

theorem chi_mul_self {R : Type*} [Ring R] {G : SimpleGraph V}
    (e f : Sym2 V) (M : G.Subgraph) :
    chi (R := R) e f M * chi e f M = 1 := by
  classical
  simp only [chi]
  split_ifs <;> simp

theorem chi_comm {R : Type*} [Ring R] {G : SimpleGraph V}
    (e f : Sym2 V) (M : G.Subgraph) :
    chi (R := R) e f M = chi f e M := by
  classical
  simp only [chi, and_comm]

/-- For constant weight `1`, `perfMatchWeighted` equals the unweighted count `perfMatchCount`. -/
theorem perfMatchWeighted_one_eq_count {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) :
    perfMatchWeighted (R := R) G (fun _ ↦ 1) = (perfMatchCount G : R) := by
  unfold perfMatchWeighted perfMatchCount
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_eq_nat_card]

/-- Subgraph transport across a graph isomorphism preserves `IsPerfectMatching`. -/
@[expose]
def isoPerfectMatchingEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃ {M : H.Subgraph // M.IsPerfectMatching} where
  toFun M := ⟨M.1.map e.toHom, by
    rw [Subgraph.isPerfectMatching_iff]
    intro w
    obtain ⟨u, hu, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp M.2) (e.symm w)
    refine ⟨e u, ?_, ?_⟩
    · refine ⟨e.symm w, u, hu, e.apply_symm_apply w, rfl⟩
    · rintro y ⟨a, b, hab, haw, rfl⟩
      have ha : a = e.symm w := e.injective (haw.trans (e.apply_symm_apply w).symm)
      subst ha
      exact congrArg e (huniq b hab)⟩
  invFun M := ⟨M.1.map e.symm.toHom, by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp M.2) (e v)
    refine ⟨e.symm w, ?_, ?_⟩
    · refine ⟨e v, w, hw, e.symm_apply_apply v, rfl⟩
    · rintro y ⟨a, b, hab, hav, rfl⟩
      have ha : a = e v := e.symm.injective (hav.trans (e.symm_apply_apply v).symm)
      subst ha
      exact congrArg e.symm (huniq b hab)⟩
  left_inv M := by
    apply Subtype.ext
    ext u v
    · simp only [Subgraph.map_verts, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
        have : a = u := by simpa using h
        rwa [← this]
      · intro hu
        exact ⟨e u, ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩
    · simp only [Subgraph.map_adj]
      constructor
      · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, h1, h2⟩
        have ha : a = u := by simpa using h1
        have hb : b = v := by simpa using h2
        rwa [← ha, ← hb]
      · intro huv
        exact ⟨e u, e v, ⟨u, v, huv, rfl, rfl⟩, e.symm_apply_apply u, e.symm_apply_apply v⟩
  right_inv M := by
    apply Subtype.ext
    ext u v
    · simp only [Subgraph.map_verts, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
        have : a = u := by simpa using h
        rwa [← this]
      · intro hu
        exact ⟨e.symm u, ⟨u, hu, rfl⟩, e.apply_symm_apply u⟩
    · simp only [Subgraph.map_adj]
      constructor
      · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, h1, h2⟩
        have ha : a = u := by simpa using h1
        have hb : b = v := by simpa using h2
        rwa [← ha, ← hb]
      · intro huv
        exact ⟨e.symm u, e.symm v, ⟨u, v, huv, rfl, rfl⟩,
          e.apply_symm_apply u, e.apply_symm_apply v⟩

/-- Graph isomorphism preserves `perfMatchCount`. -/
theorem perfMatchCount_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    perfMatchCount G = perfMatchCount H :=
  Nat.card_congr (isoPerfectMatchingEquiv e)

/-- Graph isomorphism preserves `perfMatchWeighted` when weights correspond under `Sym2.map e`. -/
theorem perfMatchWeighted_iso {R : Type*} [CommRing R] [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {wG : Sym2 V → R} {wH : Sym2 W → R}
    (hw : ∀ u v, G.Adj u v → wH s(e u, e v) = wG s(u, v)) :
    perfMatchWeighted G wG = perfMatchWeighted H wH := by
  unfold perfMatchWeighted
  refine Finset.sum_equiv (isoPerfectMatchingEquiv e) (by simp) fun M _ ↦ ?_
  refine Finset.prod_nbij (Sym2.map e) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Set.mem_toFinset] at hx ⊢
    induction x using Sym2.ind with
    | _ u v =>
      exact ⟨u, v, hx, rfl, rfl⟩
  · intro x _ y _ hxy
    exact Sym2.map.injective e.injective hxy
  · intro y hy
    simp only [Finset.mem_coe, Set.mem_toFinset] at hy
    induction y using Sym2.ind with
    | _ x y =>
      rcases hy with ⟨a, b, hab, rfl, rfl⟩
      exact ⟨s(a, b), by simp only [Finset.mem_coe, Set.mem_toFinset]; exact hab, rfl⟩
  · intro x hx
    simp only [Set.mem_toFinset] at hx
    induction x using Sym2.ind with
    | _ u v =>
      exact (hw u v (M.1.adj_sub hx)).symm

/-- `perfMatchCount (bipartiteGraph A)` agrees with `BipartitePerfectMatchingCount`. -/
theorem perfMatchCount_bipartiteGraph (A : List (List Bool)) :
    perfMatchCount (bipartiteGraph A) = BipartitePerfectMatchingCount A := by
  unfold perfMatchCount BipartitePerfectMatchingCount
  rfl

end PerfectMatchings

/-! ### 2. Graph Minors, Hadwiger Number, and Clique-Sums (Fact 8) -/

section MinorsAndCliqueSums

variable {U V V₁ V₂ W : Type*}

/-- Canonical minor model (Definition `def:minor-model`), reusing `PaperLib`. -/
abbrev MinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  SimpleGraph.IsMinorModel H G B

/-- The Hadwiger number `η(G)` (Section 2.2): the largest `k` such that `K_k` is a minor of `G`. -/
@[expose]
noncomputable def hadwiger (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | IsMinor (completeGraph (Fin k)) G}

private lemma isMinor_completeGraph_le_card [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsMinor (completeGraph (Fin k)) G) : k ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h
  have hpick : ∀ i : Fin k, ∃ v : V, v ∈ B i := fun i ↦ hB.nonempty i
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact (hB.disjoint hne).le_bot ⟨hf i, hij ▸ hf j⟩
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hinj

private lemma bddAbove_cliqueMinor [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | IsMinor (completeGraph (Fin k)) G} :=
  ⟨Nat.card V, fun _ hk ↦ isMinor_completeGraph_le_card hk⟩

private lemma isMinor_completeGraph_mono {G : SimpleGraph V} {j k : ℕ} (hjk : j ≤ k)
    (hk : IsMinor (completeGraph (Fin k)) G) : IsMinor (completeGraph (Fin j)) G := by
  have hc : Copy (completeGraph (Fin j)) (completeGraph (Fin k)) :=
    ⟨⟨Fin.castLE hjk, fun hne ↦ Fin.castLE_injective hjk |>.ne hne⟩, Fin.castLE_injective hjk⟩
  exact hc.isMinor.trans hk

theorem isMinor_completeGraph_hadwiger [Finite V] (G : SimpleGraph V) :
    IsMinor (completeGraph (Fin (hadwiger G))) G := by
  have hne : ({k : ℕ | IsMinor (completeGraph (Fin k)) G}).Nonempty := by
    refine ⟨0, ⟨fun i ↦ i.elim0, ?_⟩⟩
    rw [isMinorModel_iff]
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  exact Nat.sSup_mem hne (bddAbove_cliqueMinor G)

theorem le_hadwiger_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ hadwiger G ↔ IsMinor (completeGraph (Fin k)) G := by
  constructor
  · intro hle
    exact isMinor_completeGraph_mono hle (isMinor_completeGraph_hadwiger G)
  · intro hmin
    exact le_csSup (bddAbove_cliqueMinor G) hmin

theorem hadwiger_le_card [Finite V] (G : SimpleGraph V) :
    hadwiger G ≤ Nat.card V :=
  isMinor_completeGraph_le_card (isMinor_completeGraph_hadwiger G)

theorem hadwiger_mono_isMinor [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) : hadwiger H ≤ hadwiger G :=
  le_hadwiger_iff.mpr ((isMinor_completeGraph_hadwiger H).trans h)

private lemma walk_induce_first_exit_local {V₀ V : Type*} {G₀ : SimpleGraph V₀} {G : SimpleGraph V}
    (e : G₀ ↪g G) {S T : Set V}
    (hbnd : ∀ ⦃c₁ c₂ : V⦄, c₁ ∈ Set.range e → c₂ ∉ Set.range e → G.Adj c₁ c₂ → c₁ ∈ S) :
    ∀ {x y : T}, (G.induce T).Walk x y → ∀ (u : V₀) (hu : e u = x.1), y.1 ∉ Set.range e →
      ∃ a : V₀, ∃ ha : a ∈ e ⁻¹' T, e a ∈ S ∧
        (G₀.induce (e ⁻¹' T)).Reachable ⟨u, Set.mem_preimage.mpr (hu.symm ▸ x.2)⟩ ⟨a, ha⟩ := by
  intro x y p
  induction p with
  | nil => intro u hu hnot; exact (hnot ⟨u, hu⟩).elim
  | @cons x z y hxz p' ih =>
    intro u hu hy
    by_cases hz : z.1 ∈ Set.range e
    · obtain ⟨w, hw⟩ := hz
      have hstep : (G₀.induce (e ⁻¹' T)).Adj ⟨u, Set.mem_preimage.mpr (hu.symm ▸ x.2)⟩
          ⟨w, Set.mem_preimage.mpr (hw.symm ▸ z.2)⟩ := by
        change G₀.Adj u w
        rw [← e.map_adj_iff, hu, hw]
        exact hxz
      obtain ⟨a, ha, haS, hreach⟩ := ih w hw hy
      exact ⟨a, ha, haS, hstep.reachable.trans hreach⟩
    · exact ⟨u, Set.mem_preimage.mpr (hu.symm ▸ x.2),
        hbnd ⟨u, rfl⟩ hz (hu.symm ▸ hxz), Reachable.refl _⟩

private lemma walk_induce_stay_local {V₀ V : Type*} {G₀ : SimpleGraph V₀} {G : SimpleGraph V}
    (e : G₀ ↪g G) {T : Set V} :
    ∀ {x y : T} (p : (G.induce T).Walk x y), (∀ z ∈ p.support, z.1 ∈ Set.range e) →
      ∀ (u v : V₀) (hu : e u = x.1) (hv : e v = y.1),
      (G₀.induce (e ⁻¹' T)).Reachable ⟨u, Set.mem_preimage.mpr (hu.symm ▸ x.2)⟩
        ⟨v, Set.mem_preimage.mpr (hv.symm ▸ y.2)⟩ := by
  intro x y p
  induction p with
  | nil =>
    intro _ u v hu hv
    have huv : u = v := e.injective (hu.trans hv.symm)
    subst huv; exact Reachable.refl _
  | @cons x z y hxz p' ih =>
    intro hall u v hu hv
    obtain ⟨w, hw⟩ := hall z (List.mem_cons_of_mem _ p'.start_mem_support)
    have hstep : (G₀.induce (e ⁻¹' T)).Adj ⟨u, Set.mem_preimage.mpr (hu.symm ▸ x.2)⟩
        ⟨w, Set.mem_preimage.mpr (hw.symm ▸ z.2)⟩ := by
      change G₀.Adj u w
      rw [← e.map_adj_iff, hu, hw]
      exact hxz
    exact hstep.reachable.trans (ih (fun t ht ↦ hall t (List.mem_cons_of_mem _ ht)) w v hw hv)

private lemma isMinorModel_preimage_clique_boundary {W V₀ V : Type*} {H : SimpleGraph W}
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} (e : G₀ ↪g G) {S : Set V} (hS : G.IsClique S)
    (hbnd : ∀ ⦃c₁ c₂ : V⦄, c₁ ∈ Set.range e → c₂ ∉ Set.range e → G.Adj c₁ c₂ → c₁ ∈ S)
    {B : W → Set V} (hB : IsMinorModel H G B) (hmeet : ∀ w : W, (B w ∩ Set.range e).Nonempty) :
    IsMinorModel H G₀ (fun w ↦ e ⁻¹' B w) := by
  have hhit : ∀ (w : W) (c : V), c ∈ B w → c ∉ Set.range e →
      ∃ a : V₀, a ∈ e ⁻¹' B w ∧ e a ∈ S := fun w c hc hc_not ↦ by
    obtain ⟨_, hwB, u₀, rfl⟩ := hmeet w
    obtain ⟨pInd⟩ := (hB.connected w).preconnected ⟨e u₀, hwB⟩ ⟨c, hc⟩
    obtain ⟨a, ha, haS, _⟩ := walk_induce_first_exit_local e hbnd pInd u₀ rfl hc_not
    exact ⟨a, ha, haS⟩
  rw [isMinorModel_iff]
  refine ⟨fun w ↦ by obtain ⟨_, hwB, u, rfl⟩ := hmeet w; exact ⟨u, hwB⟩, fun w ↦ ?_,
    fun w₁ w₂ hne ↦ Set.disjoint_iff.mpr fun _ ⟨h₁, h₂⟩ ↦ (hB.disjoint hne).le_bot ⟨h₁, h₂⟩, ?_⟩
  · obtain ⟨_, hw₀, u₀, rfl⟩ := hmeet w
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨u₀, hw₀⟩⟩ }
    obtain ⟨p⟩ := (hB.connected w).preconnected ⟨e u, hu⟩ ⟨e v, hv⟩
    classical
    by_cases hall : ∀ z ∈ p.support, z.1 ∈ Set.range e
    · exact walk_induce_stay_local e p hall u v rfl rfl
    · push Not at hall; obtain ⟨z, hz_mem, hz_not⟩ := hall
      obtain ⟨a, ha, haS, hra⟩ :=
        walk_induce_first_exit_local e hbnd (p.takeUntil z hz_mem) u rfl hz_not
      obtain ⟨b, hb, hbS, hrb⟩ :=
        walk_induce_first_exit_local e hbnd (p.dropUntil z hz_mem).reverse v rfl hz_not
      have hab : (G₀.induce (e ⁻¹' B w)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        if heq : a = b then heq ▸ Reachable.refl _
        else Adj.reachable (G := G₀.induce (e ⁻¹' B w))
          (e.map_adj_iff.mp (hS haS hbS (e.injective.ne heq)))
      exact hra.trans (hab.trans hrb.symm)
  · intro w₁ w₂ hadj
    obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := ((isMinorModel_iff _ _ _).mp hB).2.2.2 hadj
    by_cases h₁ : c₁ ∈ Set.range e <;> by_cases h₂ : c₂ ∈ Set.range e
    · obtain ⟨u, rfl⟩ := h₁; obtain ⟨v, rfl⟩ := h₂
      exact ⟨u, hc₁, v, hc₂, e.map_adj_iff.mp hc₁₂⟩
    · obtain ⟨u, rfl⟩ := h₁; obtain ⟨b, hb, hbS⟩ := hhit w₂ c₂ hc₂ h₂
      exact ⟨u, hc₁, b, hb, e.map_adj_iff.mp (hS (hbnd ⟨u, rfl⟩ h₂ hc₁₂) hbS
        fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨hc₁, h ▸ hb⟩)⟩
    · obtain ⟨v, rfl⟩ := h₂; obtain ⟨a, ha, haS⟩ := hhit w₁ c₁ hc₁ h₁
      exact ⟨a, ha, v, hc₂, e.map_adj_iff.mp (hS haS (hbnd ⟨v, rfl⟩ h₁ hc₁₂.symm)
        fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨ha, h.symm ▸ hc₂⟩)⟩
    · obtain ⟨a, ha, haS⟩ := hhit w₁ c₁ hc₁ h₁; obtain ⟨b, hb, hbS⟩ := hhit w₂ c₂ hc₂ h₂
      exact ⟨a, ha, b, hb, e.map_adj_iff.mp (hS haS hbS
        fun h ↦ (hB.disjoint hadj.ne).le_bot ⟨ha, h ▸ hb⟩)⟩

/-- `G` is a **clique-sum** `G₁ ⊕_S G₂` (Definition 7 in `per-hadw.tex`): `G` is obtained from
`SimpleGraph.cliqueSum g₁ g₂` by deleting some subset of edges with both endpoints in the shared
clique `hSumSep g₁ g₂`. -/
@[expose]
def IsCliqueSum {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    (G : SimpleGraph (Quotient (amalgSetoid g₁ g₂))) : Prop :=
  G ≤ cliqueSum g₁ g₂ ∧
    ∀ ⦃x y⦄, (cliqueSum g₁ g₂).Adj x y → ¬ (x ∈ hSumSep g₁ g₂ ∧ y ∈ hSumSep g₁ g₂) → G.Adj x y

/-- **Fact 8** (`fact: clique-sum` in `per-hadw.tex`): for any graphs `G₁, G₂` and any clique-sum
`G = G₁ ⊕_S G₂`, we have `η(G) ≤ max (η(G₁)) (η(G₂))`. -/
theorem fact_cliqueSum_hadwigerNum [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) G₁) (g₂ : Copy (completeGraph U) G₂)
    {G : SimpleGraph (Quotient (amalgSetoid g₁ g₂))}
    (hcs : IsCliqueSum g₁ g₂ G) :
    hadwiger G ≤ max (hadwiger G₁) (hadwiger G₂) := by
  have : Finite (Quotient (amalgSetoid g₁ g₂)) := inferInstance
  have hle : hadwiger G ≤ hadwiger (cliqueSum g₁ g₂) := by
    have hcopy : Copy G (cliqueSum g₁ g₂) := ⟨⟨id, fun h ↦ hcs.1 h⟩, Function.injective_id⟩
    exact hadwiger_mono_isMinor hcopy.isMinor
  refine hle.trans ?_
  set m := hadwiger (cliqueSum g₁ g₂)
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp (isMinor_completeGraph_hadwiger (cliqueSum g₁ g₂))
  let L := Set.range (cliqueSumInlEmbedding g₁ g₂)
  let R := Set.range (cliqueSumInrEmbedding g₁ g₂)
  have hbndL : ∀ ⦃c₁ c₂⦄, c₁ ∈ L → c₂ ∉ L → (cliqueSum g₁ g₂).Adj c₁ c₂ → c₁ ∈ hSumSep g₁ g₂ := by
    rintro _ c₂ ⟨x, rfl⟩ hc₂ hadj
    rcases exists_amalgInl_or_amalgInr c₂ with ⟨x', rfl⟩ | ⟨y, rfl⟩
    · exact (hc₂ ⟨x', by simp⟩).elim
    · rw [cliqueSumInlEmbedding_apply] at hadj ⊢
      exact amalgInl_mem_hSumSep_iff.mpr (by_contra fun hx ↦ not_hSum_adj_of_notMem_range hx
        (fun ⟨u, hu⟩ ↦ hc₂ ⟨g₁ u, by simp [← hu, amalgInl_apply_f₁_eq_amalgInr]⟩) hadj)
  have hbndR : ∀ ⦃c₁ c₂⦄, c₁ ∈ R → c₂ ∉ R → (cliqueSum g₁ g₂).Adj c₁ c₂ → c₁ ∈ hSumSep g₁ g₂ := by
    rintro _ c₂ ⟨y, rfl⟩ hc₂ hadj
    rcases exists_amalgInl_or_amalgInr c₂ with ⟨x, rfl⟩ | ⟨y', rfl⟩
    · rw [cliqueSumInrEmbedding_apply] at hadj ⊢
      exact amalgInr_mem_hSumSep_iff.mpr (by_contra fun hy ↦ not_hSum_adj_of_notMem_range
        (fun ⟨u, hu⟩ ↦ hc₂ ⟨g₂ u, by simp [← hu, ← amalgInl_apply_f₁_eq_amalgInr]⟩) hy hadj.symm)
    · exact (hc₂ ⟨y', by simp⟩).elim
  by_cases hL : ∀ w : Fin m, (B w ∩ L).Nonempty
  · exact le_trans (le_hadwiger_iff.mpr
      ⟨_, isMinorModel_preimage_clique_boundary (cliqueSumInlEmbedding g₁ g₂)
        (isClique_hSumSep_cliqueSum g₁ g₂) hbndL hB hL⟩) (le_max_left _ _)
  · push Not at hL
    obtain ⟨w₀, hw₀⟩ := hL
    have hR : ∀ w : Fin m, (B w ∩ R).Nonempty := by
      intro w
      by_cases hww : w = w₀
      · subst hww
        obtain ⟨c, hc⟩ := hB.nonempty w
        rcases exists_amalgInl_or_amalgInr c with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact (Set.not_nonempty_iff_eq_empty.mpr hw₀
            ⟨_, hc, x, cliqueSumInlEmbedding_apply g₁ g₂ x⟩).elim
        · exact ⟨_, hc, y, cliqueSumInrEmbedding_apply g₁ g₂ y⟩
      · obtain ⟨c₁, hc₁, c₂, hc₂, hadj⟩ := ((isMinorModel_iff _ _ _).mp hB).2.2.2 (Ne.symm hww)
        by_cases hc₂R : c₂ ∈ R
        · exact ⟨c₂, hc₂, hc₂R⟩
        · exfalso
          have hc₁_notL : c₁ ∉ L := fun h ↦ Set.not_nonempty_iff_eq_empty.mpr hw₀ ⟨c₁, hc₁, h⟩
          rcases exists_amalgInl_or_amalgInr c₁ with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · exact hc₁_notL ⟨x, cliqueSumInlEmbedding_apply g₁ g₂ x⟩
          · exact hc₁_notL (by
              have hsep := hbndR ⟨y, cliqueSumInrEmbedding_apply g₁ g₂ y⟩ hc₂R hadj
              obtain ⟨u, hu⟩ := amalgInr_mem_hSumSep_iff.mp hsep
              exact ⟨g₁ u, by
                rw [cliqueSumInlEmbedding_apply, amalgInl_apply_f₁_eq_amalgInr, hu]⟩)
    exact le_trans (le_hadwiger_iff.mpr
      ⟨_, isMinorModel_preimage_clique_boundary (cliqueSumInrEmbedding g₁ g₂)
        (isClique_hSumSep_cliqueSum g₁ g₂) hbndR hB hR⟩) (le_max_right _ _)

/-- Equivalent phrasing of `η(G) ≤ 7` as excluding $K_8$ as a minor. -/
theorem hadwigerNum_le_seven_iff_not_isMinor_K8 [Finite V] (G : SimpleGraph V) :
    hadwiger G ≤ 7 ↔ ¬ IsMinor (completeGraph (Fin 8)) G := by
  rw [← not_lt, Nat.lt_iff_add_one_le, le_hadwiger_iff]

end MinorsAndCliqueSums

/-! ### 3. Outer-Face Plane Graphs, Ring Blowups, and Simple Rings -/

section RingBlowups

variable {V : Type*}

/-- Consecutive adjacency along a cyclic list `B : List V`: `u` and `v` appear at adjacent cyclic
indices `i` and `(i + 1) % B.length` in `B`. -/
@[expose]
def CyclicAdjacent (B : List V) (u v : V) : Prop :=
  ∃ (i : Fin B.length),
    let j : Fin B.length := ⟨(i.1 + 1) % B.length, Nat.mod_lt _ (Fin.pos i)⟩
    (B[i] = u ∧ B[j] = v) ∨ (B[i] = v ∧ B[j] = u)

theorem cyclicAdjacent_symm {B : List V} {u v : V} (h : CyclicAdjacent B u v) :
    CyclicAdjacent B v u := by
  obtain ⟨i, h1 | h2⟩ := h
  · exact ⟨i, Or.inr h1⟩
  · exact ⟨i, Or.inl h2⟩

/-- The wheel-extended graph of `(G, B)` on `Option V`: keeps all edges of `G` on `some`, adds
cyclic outer-face edges along `B` (when `B.length ≥ 2`), and connects the outer apex `none` to
every vertex `some b` with `b ∈ B`. -/
@[expose]
def wheelExtend (G : SimpleGraph V) (B : List V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => v ∈ B
    | some u, none => u ∈ B
    | some u, some v => u ≠ v ∧ (G.Adj u v ∨ CyclicAdjacent B u v)
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inl h1.symm)
        (fun h2 ↦ Or.inr (cyclicAdjacent_symm h2))⟩⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact h.1 rfl⟩

@[simp]
theorem wheelExtend_adj_none_some (G : SimpleGraph V) (B : List V) (v : V) :
    (wheelExtend G B).Adj none (some v) ↔ v ∈ B :=
  Iff.rfl

@[simp]
theorem wheelExtend_adj_some_none (G : SimpleGraph V) (B : List V) (u : V) :
    (wheelExtend G B).Adj (some u) none ↔ u ∈ B :=
  Iff.rfl

@[simp]
theorem wheelExtend_adj_some_some (G : SimpleGraph V) (B : List V) (u v : V) :
    (wheelExtend G B).Adj (some u) (some v) ↔ u ≠ v ∧ (G.Adj u v ∨ CyclicAdjacent B u v) :=
  Iff.rfl

/-- A graph `G` with outer face cyclic vertex list `B` is an **outer-face plane graph** (a plane
graph with outer face `B`) if `B` has no duplicates and its wheel extension `wheelExtend G B` is
topologically planar. -/
@[expose]
def IsOuterPlaneGraph (G : SimpleGraph V) (B : List V) : Prop :=
  B.Nodup ∧ (wheelExtend G B).IsTopologicallyPlanar

/-- Vertex type of the outer-face blowup of a graph with outer face set `O`: each vertex `v` has
a first copy `Sum.inl v`, and each outer vertex `v ∈ O` also has a clone `Sum.inr ⟨v, hv⟩`. -/
abbrev BlowupVert (O : Set V) : Type _ :=
  V ⊕ {v : V // v ∈ O}

/-- Canonical projection from blowup vertices back to the reduct graph. -/
@[expose]
def blowupProj {O : Set V} : BlowupVert O → V
  | Sum.inl v => v
  | Sum.inr v => v.1

/-- Predicate identifying the blowup vertices (`v¹` and `v²` for `v ∈ O`). -/
@[expose]
def IsBlowupVert {O : Set V} (x : BlowupVert O) : Prop :=
  blowupProj x ∈ O

/-- The **blowup** of a graph `G` along an outer face vertex set `O` (Def. `def: planar-blowup`):
each `v ∈ O` is replaced by two adjacent clones `v¹, v²` having the same neighborhood as `v`. -/
@[expose]
def blowupGraph (G : SimpleGraph V) (O : Set V) : SimpleGraph (BlowupVert O) where
  Adj x y := x ≠ y ∧ (blowupProj x = blowupProj y ∨ G.Adj (blowupProj x) (blowupProj y))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem blowupGraph_adj (G : SimpleGraph V) (O : Set V) (x y : BlowupVert O) :
    (blowupGraph G O).Adj x y ↔
      x ≠ y ∧ (blowupProj x = blowupProj y ∨ G.Adj (blowupProj x) (blowupProj y)) :=
  Iff.rfl

theorem blowupProj_injective_of_notMem {O : Set V} {x y : BlowupVert O}
    (hx : blowupProj x ∉ O) (heq : blowupProj x = blowupProj y) : x = y := by
  cases x with
  | inl u =>
    cases y with
    | inl v => exact congrArg Sum.inl heq
    | inr v => exact (hx (heq ▸ v.2)).elim
  | inr u => exact (hx u.2).elim

/-- A **ring blowup** (Definition `def: planar-blowup`): any graph that embeds as a subgraph
(`SimpleGraph.Copy`) of the blowup of a finite outer-face plane graph `Q_hat`. -/
@[expose]
def IsRingBlowup {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (_ : Finite W) (Q_hat : SimpleGraph W) (B : List W),
    IsOuterPlaneGraph Q_hat B ∧
      Nonempty (G.Copy (blowupGraph Q_hat {w | w ∈ B}))

/-- A **simple ring** (Definition 12): an outer-face plane graph `Q_hat` with outer face `B`
such that the inner vertex set `W = V \ B` forms a clique of size at most `3`. -/
@[expose]
def IsSimpleRing (Q_hat : SimpleGraph V) (B : List V) : Prop :=
  IsOuterPlaneGraph Q_hat B ∧
    Q_hat.IsClique {v | v ∉ B} ∧
    Nat.card {v : V // v ∉ B} ≤ 3

/-- A **simple ring blowup** (Definition 12): any subgraph of the blowup of a simple ring. -/
@[expose]
def IsSimpleRingBlowup {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (_ : Finite W) (Q_hat : SimpleGraph W) (B : List W),
    IsSimpleRing Q_hat B ∧
      Nonempty (G.Copy (blowupGraph Q_hat {w | w ∈ B}))

theorem IsSimpleRingBlowup.isRingBlowup {V : Type u} {G : SimpleGraph V}
    (h : IsSimpleRingBlowup G) : IsRingBlowup G := by
  obtain ⟨W, hfin, Q_hat, B, hsr, hcopy⟩ := h
  exact ⟨W, hfin, Q_hat, B, hsr.1, hcopy⟩

theorem IsRingBlowup.of_copy {V W : Type u} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H.Copy G) (hG : IsRingBlowup G) : IsRingBlowup H := by
  obtain ⟨U, hfin, Q_hat, B, hplane, ⟨g⟩⟩ := hG
  exact ⟨U, hfin, Q_hat, B, hplane, ⟨g.comp f⟩⟩

theorem IsSimpleRingBlowup.of_copy {V W : Type u} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H.Copy G) (hG : IsSimpleRingBlowup G) : IsSimpleRingBlowup H := by
  obtain ⟨U, hfin, Q_hat, B, hsr, ⟨g⟩⟩ := hG
  exact ⟨U, hfin, Q_hat, B, hsr, ⟨g.comp f⟩⟩

end RingBlowups

/-! ### 4. Encoded Graph Classes for Counting Complexity -/

section ComplexityEncodings

/-- Dense adjacency-table representation of an unweighted simple graph on `Fin A.length`. -/
abbrev UnweightedGraph : Type := List (List Bool)

/-- Standard dense encoding of `UnweightedGraph` reusing `Cslib.Complexity.encBoolTable`. -/
abbrev encUnweightedGraph : UnweightedGraph ↪ List Bool := encBoolTable

/-- Symmetrized loopless `SimpleGraph` read from a Boolean table `A`. -/
@[expose]
def toSimpleGraph (A : UnweightedGraph) : SimpleGraph (Fin A.length) where
  Adj i j := i ≠ j ∧ ((A[i].getD j false = true) ∨ (A[j].getD i false = true))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance decidableRel_toSimpleGraph (A : UnweightedGraph) :
    DecidableRel (toSimpleGraph A).Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ ((A[i].getD j false = true) ∨ (A[j].getD i false = true))))

/-- Unweighted `#PerfMatch` on dense adjacency-table graphs. -/
@[expose]
noncomputable def perfMatchTable (A : UnweightedGraph) : ℕ :=
  perfMatchCount (toSimpleGraph A)

/-- Subtype of unweighted graphs that are ring blowups. -/
abbrev RingBlowupGraph : Type :=
  {A : UnweightedGraph // IsRingBlowup (toSimpleGraph A)}

/-- Canonical encoding of `RingBlowupGraph` via `encUnweightedGraph`. -/
@[expose]
def encRingBlowupGraph : RingBlowupGraph ↪ List Bool :=
  (Function.Embedding.subtype _).trans encUnweightedGraph

/-- Subtype of unweighted graphs excluding $K_8$ as a minor. -/
abbrev K8MinorFreeGraph : Type :=
  {A : UnweightedGraph // ¬ IsMinor (completeGraph (Fin 8)) (toSimpleGraph A)}

/-- Canonical encoding of `K8MinorFreeGraph` via `encUnweightedGraph`. -/
@[expose]
def encK8MinorFreeGraph : K8MinorFreeGraph ↪ List Bool :=
  (Function.Embedding.subtype _).trans encUnweightedGraph

/-- Subtype of unweighted `3`-regular graphs. -/
abbrev ThreeRegularGraph : Type :=
  {A : UnweightedGraph // ∀ v : Fin A.length, (toSimpleGraph A).degree v = 3}

/-- Canonical encoding of `ThreeRegularGraph` via `encUnweightedGraph`. -/
@[expose]
def encThreeRegularGraph : ThreeRegularGraph ↪ List Bool :=
  (Function.Embedding.subtype _).trans encUnweightedGraph

/-- Dense integer-weighted adjacency table (`±1` and `0` entries). -/
abbrev SignedGraph : Type := List (List ℤ)

/-- Standard encoding of `SignedGraph` reusing `Cslib.Complexity.encIntTable`. -/
abbrev encSignedGraph : SignedGraph ↪ List Bool := encIntTable

/-- Symmetric entry read from a signed graph table `A` (preferring upper triangle `min i j, max i j`
so edge weights are well-defined on `Sym2 (Fin A.length)`). -/
@[expose]
def signedEntry (A : SignedGraph) (i j : Fin A.length) : ℤ :=
  if i = j then 0
  else if i < j then A[i].getD j 0
  else A[j].getD i 0

/-- Edge weight function on `Sym2 (Fin A.length)` associated to a `SignedGraph`. -/
@[expose]
def signedWeight (A : SignedGraph) : Sym2 (Fin A.length) → ℤ :=
  Sym2.lift ⟨signedEntry A, fun i j ↦ by
    unfold signedEntry
    by_cases hij : i = j
    · subst hij; simp
    · rcases lt_or_gt_of_ne hij with h | h
      · simp [hij, Ne.symm hij, h, not_lt.mpr h.le]
      · simp [hij, Ne.symm hij, h, not_lt.mpr h.le]⟩

@[simp]
theorem signedWeight_mk (A : SignedGraph) (i j : Fin A.length) :
    signedWeight A s(i, j) = signedEntry A i j := by
  simp [signedWeight]

/-- Underlying unweighted simple graph of a `SignedGraph` (edges are nonzero entries). -/
@[expose]
def signedToSimpleGraph (A : SignedGraph) : SimpleGraph (Fin A.length) where
  Adj i j := i ≠ j ∧ signedEntry A i j ≠ 0
  symm := ⟨fun i j ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    have hsym : signedEntry A j i = signedEntry A i j := by
      rw [← signedWeight_mk, Sym2.eq_swap, signedWeight_mk]
    rwa [hsym]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Integer-weighted `#PerfMatch` on a `SignedGraph`. -/
@[expose]
noncomputable def perfMatchSignedTable (A : SignedGraph) : ℤ :=
  perfMatchWeightedInt (signedToSimpleGraph A) (signedWeight A)

/-- Predicate for the `±1`-weighted ring blowups produced by Lemma 9 (`lem: ringblow`):
all nonzero entries are `±1`, and there exists a reduct plane graph `Q_hat` with outer face `B`
and a subgraph embedding `f` into `blowupGraph Q_hat B` such that no edge of weight `-1` is
incident with a blowup vertex. -/
@[expose]
def IsSignedRingBlowup (A : SignedGraph) : Prop :=
  (∀ i j : Fin A.length, signedEntry A i j = 0 ∨ signedEntry A i j = 1 ∨
    signedEntry A i j = -1) ∧
  ∃ (W : Type) (_ : Finite W) (Q_hat : SimpleGraph W) (B : List W)
    (f : (signedToSimpleGraph A).Copy (blowupGraph Q_hat {w | w ∈ B})),
    IsOuterPlaneGraph Q_hat B ∧
      ∀ i j : Fin A.length, signedEntry A i j = -1 →
        ¬ IsBlowupVert (f i) ∧ ¬ IsBlowupVert (f j)

/-- Subtype of `±1`-weighted ring blowups with no `-1` edges incident to blowup vertices. -/
abbrev SignedRingBlowupGraph : Type :=
  {A : SignedGraph // IsSignedRingBlowup A}

/-- Canonical encoding of `SignedRingBlowupGraph` via `encSignedGraph`. -/
@[expose]
def encSignedRingBlowupGraph : SignedRingBlowupGraph ↪ List Bool :=
  (Function.Embedding.subtype _).trans encSignedGraph

end ComplexityEncodings

section CoreAPI

variable {V : Type*}

theorem perfMatchWeighted_eq {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) :
    perfMatchWeighted G w = by
      classical
      have : Fintype V := Fintype.ofFinite V
      exact ∑ M : {M : G.Subgraph // M.IsPerfectMatching}, ∏ e ∈ M.1.edgeSet.toFinset, w e := rfl

theorem perfMatchWeightedInt_eq [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℤ) :
    perfMatchWeightedInt G w = perfMatchWeighted G w := rfl

theorem perfMatchCount_eq (G : SimpleGraph V) :
    perfMatchCount G = Nat.card {M : G.Subgraph // M.IsPerfectMatching} := rfl

theorem chi_eq {R : Type*} [Ring R] {G : SimpleGraph V} (e f : Sym2 V) (M : G.Subgraph) :
    chi (R := R) e f M = by classical exact if e ∈ M.edgeSet ∧ f ∈ M.edgeSet then -1 else 1 := rfl

theorem isOuterPlaneGraph_iff (G : SimpleGraph V) (B : List V) :
    IsOuterPlaneGraph G B ↔ B.Nodup ∧ (wheelExtend G B).IsTopologicallyPlanar := Iff.rfl

theorem blowupProj_inl {O : Set V} (v : V) :
    blowupProj (Sum.inl v : BlowupVert O) = v := rfl

theorem blowupProj_inr {O : Set V} (v : O) :
    blowupProj (Sum.inr v : BlowupVert O) = v.1 := rfl

theorem isBlowupVert_iff {O : Set V} (x : BlowupVert O) :
    IsBlowupVert x ↔ blowupProj x ∈ O := Iff.rfl

theorem toSimpleGraph_adj (A : UnweightedGraph) (i j : Fin A.length) :
    (toSimpleGraph A).Adj i j ↔
      i ≠ j ∧ ((A[i].getD j false = true) ∨ (A[j].getD i false = true)) := Iff.rfl

theorem perfMatchTable_eq (A : UnweightedGraph) :
    perfMatchTable A = perfMatchCount (toSimpleGraph A) := rfl

theorem signedEntry_eq (A : SignedGraph) (i j : Fin A.length) :
    signedEntry A i j = if i = j then 0 else if i < j then A[i].getD j 0 else A[j].getD i 0 := rfl

theorem signedToSimpleGraph_adj (A : SignedGraph) (i j : Fin A.length) :
    (signedToSimpleGraph A).Adj i j ↔ i ≠ j ∧ signedEntry A i j ≠ 0 := Iff.rfl

theorem perfMatchSignedTable_eq (A : SignedGraph) :
    perfMatchSignedTable A = perfMatchWeightedInt (signedToSimpleGraph A) (signedWeight A) := rfl

end CoreAPI

end Papers.arxiv_2108_12879
