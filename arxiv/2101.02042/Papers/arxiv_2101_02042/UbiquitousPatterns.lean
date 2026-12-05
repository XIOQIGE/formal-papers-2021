module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Gabriella Szőke, "Topological full
   groups of line-like minimal group actions are amenable", arXiv:2101.02042,
   https://arxiv.org/abs/2101.02042. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02042.LineLikeGraph

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Ubiquitous Patterns, Continuity Points, and Baire Orbit QI Transfer

Formalization of Section 3.3 (Definition 3.12 and `le:upp`, Lemma 3.13) of Szőke, *"Topological
full groups of line-like minimal group actions are amenable"* (`arXiv:2101.02042v1`), under
standard Lean axioms:

- **Canonical cocycle word-length displacement**: `cocycleWordDisp` picks the minimal word-length
  supremum among locally constant orbit cocycles realizing `φ ∈ [[G ↷ Ω]]`.
- **Same local action (Definition 3.12)**: `SameActionOnNbhd` (pointed graph isomorphism on
  `D • q₁` and `D • q₂` matching piecewise action elements) and `SameLocalAction` (strengthened
  with a minimal-displacement locally constant cocycle matching `S^n`-neighborhoods of `q₁` and
  `q₂`).
- **Action continuity points and `le:upp`**: `IsActionContinuityPoint` (every stabilizer element
  fixes an open neighborhood of `p`), Baire category existence
  (`exists_isActionContinuityPoint`), and `ubiquitous_pattern_at_continuityPoint`.
- **Baire continuity-point orbit QI transfer (`exists_continuityPoint_orbit_qi_int`)**: every
  continuity point of a minimal compact Hausdorff action with some `ℤ`-QI orbit also has a
  `ℤ`-QI orbit with identical quasi-isometry constants.
-/

public section

noncomputable section

open Set Function Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2101_02042

/-! ### 1. Canonical Cocycle Word-Length Displacement and Definition 3.12 -/

section LocalPatternDefs

private lemma exists_cocycle_wordLength_bound {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [CompactSpace Ω] [MulAction G Ω] (S : Set G) (φ : MulAction.topologicalFullGroup G Ω) :
    ∃ d : ℕ, ∃ c : LocallyConstant Ω G,
      MulAction.IsOrbitCocycle c (φ : Ω ≃ₜ Ω) ∧ ∀ x : Ω, Group.wordLength S (c x) ≤ d := by
  classical
  obtain ⟨c, hc⟩ := MulAction.mem_topologicalFullGroup_iff.mp φ.2
  refine ⟨c.range_finite.toFinset.sup (Group.wordLength S), c, hc, fun x ↦ ?_⟩
  exact Finset.le_sup (c.range_finite.mem_toFinset.mpr (mem_range_self x))

/-- Minimal supremum word length with respect to `S` among locally constant orbit cocycles
realizing `φ ∈ [[G ↷ Ω]]`. -/
def cocycleWordDisp {G Ω : Type*} [Group G] [TopologicalSpace Ω] [CompactSpace Ω] [MulAction G Ω]
    (S : Set G) (φ : MulAction.topologicalFullGroup G Ω) : ℕ :=
  let _ := Classical.decPred fun d : ℕ ↦ ∃ c : LocallyConstant Ω G,
    MulAction.IsOrbitCocycle c (φ : Ω ≃ₜ Ω) ∧ ∀ x : Ω, Group.wordLength S (c x) ≤ d
  Nat.find (exists_cocycle_wordLength_bound S φ)

/-- Existence of a locally constant orbit cocycle realizing `φ` whose word length is everywhere
bounded by `cocycleWordDisp S φ`. -/
theorem exists_isOrbitCocycle_le_cocycleWordDisp {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [CompactSpace Ω] [MulAction G Ω] (S : Set G) (φ : MulAction.topologicalFullGroup G Ω) :
    ∃ c : LocallyConstant Ω G, MulAction.IsOrbitCocycle c (φ : Ω ≃ₜ Ω) ∧
      ∀ x : Ω, Group.wordLength S (c x) ≤ cocycleWordDisp S φ := by
  classical
  exact Nat.find_spec (exists_cocycle_wordLength_bound S φ)

/-- Every element `φ ∈ [[G ↷ Ω]]` has Schreier graph displacement bounded by
`cocycleWordDisp S φ` on every `G`-orbit. -/
theorem dist_epsOrbitHom_le_cocycleWordDisp {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [CompactSpace Ω] [MulAction G Ω] {S : Set G} (hGen : Subgroup.closure S = ⊤) (x₀ : Ω)
    (φ : MulAction.topologicalFullGroup G Ω) (y : MulAction.orbit G x₀) :
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) S).dist y
      ((epsOrbitHom x₀ φ : Equiv.Perm (MulAction.orbit G x₀)) y) ≤ cocycleWordDisp S φ := by
  obtain ⟨c, hc, hbd⟩ := exists_isOrbitCocycle_le_cocycleWordDisp S φ
  have heq : (epsOrbitHom x₀ φ : Equiv.Perm (MulAction.orbit G x₀)) y = c y.1 • y := by
    apply Subtype.ext
    rw [coe_epsOrbitHom_apply]
    exact (MulAction.isOrbitCocycle_iff.mp hc) y.1
  rw [heq]
  exact (dist_smul_le_wordLength hGen y (c y.1)).trans (hbd y.1)

/-- **Definition 3.12**: a piecewise `G`-map `φ` acts the same on the `D`-neighborhoods
of `q₁` and `q₂` when `d • q₁ ↦ d • q₂` induces a graph isomorphism between `D • q₁` and
`D • q₂` inside `SimpleGraph.leftSchreier G S` and for every `d ∈ D` some `g ∈ G` agrees with
`φ` on both `d • q₁` and `d • q₂`. -/
def SameActionOnNbhd {G Ω : Type*} [Group G] [MulAction G Ω] (S D : Set G)
    (φ : MulAction.piecewiseSubgroup G Ω) (q₁ q₂ : Ω) : Prop :=
  (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ • q₁ = d₂ • q₁ ↔ d₁ • q₂ = d₂ • q₂) ∧
  (∀ d₁ ∈ D, ∀ d₂ ∈ D,
    (SimpleGraph.leftSchreier G (X := Ω) S).Adj (d₁ • q₁) (d₂ • q₁) ↔
      (SimpleGraph.leftSchreier G (X := Ω) S).Adj (d₁ • q₂) (d₂ • q₂)) ∧
  ∀ d ∈ D, ∃ g : G,
    (φ : Equiv.Perm Ω) (d • q₁) = g • (d • q₁) ∧
    (φ : Equiv.Perm Ω) (d • q₂) = g • (d • q₂)

/-- Definitional unfolding of `SameActionOnNbhd`. -/
theorem sameActionOnNbhd_def {G Ω : Type*} [Group G] [MulAction G Ω] (S D : Set G)
    (φ : MulAction.piecewiseSubgroup G Ω) (q₁ q₂ : Ω) :
    SameActionOnNbhd S D φ q₁ q₂ =
      ((∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ • q₁ = d₂ • q₁ ↔ d₁ • q₂ = d₂ • q₂) ∧
      (∀ d₁ ∈ D, ∀ d₂ ∈ D,
        (SimpleGraph.leftSchreier G (X := Ω) S).Adj (d₁ • q₁) (d₂ • q₁) ↔
          (SimpleGraph.leftSchreier G (X := Ω) S).Adj (d₁ • q₂) (d₂ • q₂)) ∧
      ∀ d ∈ D, ∃ g : G,
        (φ : Equiv.Perm Ω) (d • q₁) = g • (d • q₁) ∧
        (φ : Equiv.Perm Ω) (d • q₂) = g • (d • q₂)) := by rfl

/-- Logical characterization of `SameActionOnNbhd`. -/
@[simp, grind =]
theorem sameActionOnNbhd_iff {G Ω : Type*} [Group G] [MulAction G Ω] {S D : Set G}
    {φ : MulAction.piecewiseSubgroup G Ω} {q₁ q₂ : Ω} :
    SameActionOnNbhd S D φ q₁ q₂ ↔
      (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ • q₁ = d₂ • q₁ ↔ d₁ • q₂ = d₂ • q₂) ∧
      (∀ d₁ ∈ D, ∀ d₂ ∈ D,
        (SimpleGraph.leftSchreier G (X := Ω) S).Adj (d₁ • q₁) (d₂ • q₁) ↔
          (SimpleGraph.leftSchreier G (X := Ω) S).Adj (d₁ • q₂) (d₂ • q₂)) ∧
      ∀ d ∈ D, ∃ g : G,
        (φ : Equiv.Perm Ω) (d • q₁) = g • (d • q₁) ∧
        (φ : Equiv.Perm Ω) (d • q₂) = g • (d • q₂) := by rfl

/-- Synchronized local action of a set `F ⊆ [[G ↷ Ω]]` on the `S^n`-neighborhoods of `q₁` and
`q₂`: `d • q₁ ↦ d • q₂` induces a Schreier ball isomorphism and every `φ ∈ F` admits a minimal
word-length cocycle taking identical values on `d • q₁` and `d • q₂` for `d ∈ symmUnit S ^ n`. -/
def SameLocalAction {G Ω : Type*} [Group G] [TopologicalSpace Ω] [CompactSpace Ω] [MulAction G Ω]
    (S : Finset G) (n : ℕ) (F : Set (MulAction.topologicalFullGroup G Ω)) (q₁ q₂ : Ω) : Prop :=
  let D : Set G := Group.symmUnit (S : Set G) ^ n
  (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ • q₁ = d₂ • q₁ ↔ d₁ • q₂ = d₂ • q₂) ∧
  (∀ d₁ ∈ D, ∀ d₂ ∈ D,
    (SimpleGraph.leftSchreier G (X := Ω) (S : Set G)).Adj (d₁ • q₁) (d₂ • q₁) ↔
      (SimpleGraph.leftSchreier G (X := Ω) (S : Set G)).Adj (d₁ • q₂) (d₂ • q₂)) ∧
  ∀ φ ∈ F, ∃ c : LocallyConstant Ω G,
    MulAction.IsOrbitCocycle c (φ : Ω ≃ₜ Ω) ∧
    (∀ x : Ω, Group.wordLength (S : Set G) (c x) ≤ cocycleWordDisp (S : Set G) φ) ∧
    ∀ d ∈ D, c (d • q₁) = c (d • q₂)

/-- Definitional unfolding of `SameLocalAction`. -/
theorem sameLocalAction_def {G Ω : Type*} [Group G] [TopologicalSpace Ω] [CompactSpace Ω]
    [MulAction G Ω] (S : Finset G) (n : ℕ)
    (F : Set (MulAction.topologicalFullGroup G Ω)) (q₁ q₂ : Ω) :
    SameLocalAction S n F q₁ q₂ =
      (let D : Set G := Group.symmUnit (S : Set G) ^ n
      (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ • q₁ = d₂ • q₁ ↔ d₁ • q₂ = d₂ • q₂) ∧
      (∀ d₁ ∈ D, ∀ d₂ ∈ D,
        (SimpleGraph.leftSchreier G (X := Ω) (S : Set G)).Adj (d₁ • q₁) (d₂ • q₁) ↔
          (SimpleGraph.leftSchreier G (X := Ω) (S : Set G)).Adj (d₁ • q₂) (d₂ • q₂)) ∧
      ∀ φ ∈ F, ∃ c : LocallyConstant Ω G,
        MulAction.IsOrbitCocycle c (φ : Ω ≃ₜ Ω) ∧
        (∀ x : Ω, Group.wordLength (S : Set G) (c x) ≤ cocycleWordDisp (S : Set G) φ) ∧
        ∀ d ∈ D, c (d • q₁) = c (d • q₂)) := by rfl

/-- `SameLocalAction` implies `SameActionOnNbhd` for every `φ ∈ F`. -/
theorem SameLocalAction.sameActionOnNbhd {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [CompactSpace Ω] [MulAction G Ω] {S : Finset G} {n : ℕ}
    {F : Set (MulAction.topologicalFullGroup G Ω)} {q₁ q₂ : Ω}
    (h : SameLocalAction S n F q₁ q₂) {φ : MulAction.topologicalFullGroup G Ω} (hφ : φ ∈ F) :
    SameActionOnNbhd (S : Set G) (Group.symmUnit (S : Set G) ^ n)
      (MulAction.topologicalFullGroupToPiecewiseHom φ) q₁ q₂ := by
  refine ⟨h.1, h.2.1, fun d hd ↦ ?_⟩
  obtain ⟨c, hc, _, hceq⟩ := h.2.2 φ hφ
  refine ⟨c (d • q₁), ?_, ?_⟩
  · rw [MulAction.coe_topologicalFullGroupToPiecewiseHom_apply]
    exact (MulAction.isOrbitCocycle_iff.mp hc) (d • q₁)
  · rw [MulAction.coe_topologicalFullGroupToPiecewiseHom_apply, hceq d hd]
    exact (MulAction.isOrbitCocycle_iff.mp hc) (d • q₂)

end LocalPatternDefs

/-! ### 2. Action Continuity Points and Repaired `le:upp` -/

section ContinuityPointsAndUpp

/-- A point `p : Ω` is an action continuity point for `G ↷ Ω` if every `g ∈ G` fixing `p`
fixes an entire open neighborhood of `p`. -/
def IsActionContinuityPoint (G Ω : Type*) [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    (p : Ω) : Prop :=
  ∀ g : G, g • p = p → p ∈ interior (MulAction.fixedBy Ω g)

/-- Definitional unfolding of `IsActionContinuityPoint`. -/
theorem isActionContinuityPoint_def (G Ω : Type*) [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    (p : Ω) :
    IsActionContinuityPoint G Ω p =
      ∀ g : G, g • p = p → p ∈ interior (MulAction.fixedBy Ω g) := by rfl

/-- Logical characterization of `IsActionContinuityPoint`. -/
@[simp, grind =]
theorem isActionContinuityPoint_iff {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    {p : Ω} :
    IsActionContinuityPoint G Ω p ↔ ∀ g : G, g • p = p → p ∈ interior (MulAction.fixedBy Ω g) := by
  rfl

private lemma countable_of_fg {G : Type*} [Group G] [Group.FG G] : Countable G := by
  classical
  obtain ⟨_, S, _, hGen⟩ := Group.fg_iff'.mp ‹Group.FG G›
  let f : List (↥S ⊕ ↥S) → G := fun l ↦
    (l.map (Sum.elim Subtype.val (fun x ↦ (x.1)⁻¹))).prod
  have hf : Function.Surjective f := fun g ↦ by
    have hg : g ∈ Subgroup.closure (S : Set G) := hGen ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction
      (p := fun x _ ↦ ∃ l : List (↥S ⊕ ↥S), f l = x)
      (fun s hs ↦ ⟨[Sum.inl ⟨s, hs⟩], by simp [f]⟩) ⟨[], by simp [f]⟩
      (fun _ _ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ ++ l₂, by simp [f, hl₁, hl₂]⟩)
      (fun x _ ⟨l, hl⟩ ↦ ?_) hg
    refine ⟨l.reverse.map Sum.swap, ?_⟩
    have hinv : ∀ u : List (↥S ⊕ ↥S),
        ((u.reverse.map Sum.swap).map (Sum.elim Subtype.val fun y ↦ (y.1)⁻¹)).prod =
          ((u.map (Sum.elim Subtype.val fun y ↦ (y.1)⁻¹)).prod)⁻¹ := fun u ↦ by
      induction u with
      | nil => simp
      | cons a t ih =>
        rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.map_append,
          List.map_cons, List.map_nil, List.prod_append, List.prod_singleton, List.map_cons,
          List.prod_cons, mul_inv_rev, ih]
        rcases a with s | s <;> simp
    exact (hinv l).trans (congrArg Inv.inv hl)
  exact hf.countable

/-- In a compact Hausdorff space `Ω` with a continuous action of a finitely generated group `G`,
the set of action continuity points is dense (comeager). -/
theorem dense_isActionContinuityPoint (G Ω : Type*) [Group G] [Group.FG G] [TopologicalSpace Ω]
    [CompactSpace Ω] [T2Space Ω] [MulAction G Ω] [ContinuousConstSMul G Ω] :
    Dense {p : Ω | IsActionContinuityPoint G Ω p} := by
  have _ : Countable G := countable_of_fg
  let U : G → Set Ω := fun g ↦ (MulAction.fixedBy Ω g)ᶜ ∪ interior (MulAction.fixedBy Ω g)
  have heq : {p : Ω | IsActionContinuityPoint G Ω p} = ⋂ g ∈ (Set.univ : Set G), U g := by
    ext p
    simp only [mem_ofPred_eq, isActionContinuityPoint_iff, mem_iInter, mem_univ, true_implies, U,
      mem_union, mem_compl_iff, MulAction.mem_fixedBy]
    exact ⟨fun h g ↦ by_cases (fun hg ↦ Or.inr (h g hg)) Or.inl,
      fun h g hg ↦ Or.elim (h g) (fun hne ↦ absurd hg hne) id⟩
  rw [heq]
  refine dense_biInter_of_isOpen (fun g _ ↦ ?_) (Set.to_countable _) fun g _ ↦ ?_
  · exact ((isClosed_eq (continuous_const_smul g) continuous_id).isOpen_compl).union
      isOpen_interior
  · rw [dense_iff_inter_open]
    intro W hWo ⟨x, hxW⟩
    by_cases hsub : W ⊆ MulAction.fixedBy Ω g
    · exact ⟨x, hxW, Or.inr (interior_maximal hsub hWo hxW)⟩
    · obtain ⟨y, hyW, hyNot⟩ := Set.not_subset.mp hsub
      exact ⟨y, hyW, Or.inl hyNot⟩

/-- Every nonempty compact Hausdorff space with a continuous action of a finitely generated group
`G` possesses at least one action continuity point. -/
theorem exists_isActionContinuityPoint (G Ω : Type*) [Group G] [Group.FG G] [TopologicalSpace Ω]
    [CompactSpace Ω] [T2Space Ω] [Nonempty Ω] [MulAction G Ω] [ContinuousConstSMul G Ω] :
    ∃ p : Ω, IsActionContinuityPoint G Ω p :=
  (dense_isActionContinuityPoint G Ω).nonempty

private lemma finite_symmUnit {G : Type*} [Group G] {S : Set G} (hFin : S.Finite) :
    (Group.symmUnit S).Finite := by
  rw [Group.symmUnit_def]
  exact ((hFin.union hFin.inv).union (finite_singleton 1))

private lemma finite_set_pow {G : Type*} [Group G] {A : Set G} (hA : A.Finite) (n : ℕ) :
    (A ^ n).Finite := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hA

private lemma open_nhd_stabilizer_match {G Ω : Type*} [Group G] [TopologicalSpace Ω] [T2Space Ω]
    [MulAction G Ω] [ContinuousConstSMul G Ω] {p : Ω} (hp : IsActionContinuityPoint G Ω p)
    {D : Set G} (hD : D.Finite) :
    ∃ V : Set Ω, IsOpen V ∧ p ∈ V ∧
      ∀ z ∈ V, ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ • z = d₂ • z ↔ d₁ • p = d₂ • p := by
  classical
  let P : Finset (G × G) := hD.toFinset ×ˢ hD.toFinset
  have hex : ∀ pair : G × G, ∃ W : Set Ω, IsOpen W ∧ p ∈ W ∧
      ∀ z ∈ W, (pair.1 • z = pair.2 • z ↔ pair.1 • p = pair.2 • p) := fun ⟨d₁, d₂⟩ ↦ by
    by_cases heq : d₁ • p = d₂ • p
    · have hfix : (d₂⁻¹ * d₁) • p = p := by rw [mul_smul, heq, inv_smul_smul]
      refine ⟨interior (MulAction.fixedBy Ω (d₂⁻¹ * d₁)), isOpen_interior, hp _ hfix, fun z hz ↦ ?_⟩
      have hfz : (d₂⁻¹ * d₁) • z = z := MulAction.mem_fixedBy.mp (interior_subset hz)
      have hdz : d₁ • z = d₂ • z := by
        calc
          d₁ • z = d₂ • ((d₂⁻¹ * d₁) • z) := by rw [← mul_smul, mul_inv_cancel_left]
          _ = d₂ • z := by rw [hfz]
      exact ⟨fun _ ↦ heq, fun _ ↦ hdz⟩
    · let W : Set Ω := {z : Ω | d₁ • z ≠ d₂ • z}
      have hWo : IsOpen W :=
        (isClosed_eq (continuous_const_smul d₁) (continuous_const_smul d₂)).isOpen_compl
      exact ⟨W, hWo, heq, fun z hz ↦ ⟨fun h ↦ absurd h hz, fun h ↦ absurd h heq⟩⟩
  choose W hWo hpW hW_iff using hex
  refine ⟨⋂ pair ∈ P, W pair, isOpen_biInter_finset fun pair _ ↦ hWo pair,
    mem_iInter₂.mpr fun pair _ ↦ hpW pair, fun z hz d₁ hd₁ d₂ hd₂ ↦ ?_⟩
  have hzP := mem_iInter₂.mp hz (d₁, d₂)
    (Finset.mem_product.mpr ⟨hD.mem_toFinset.mpr hd₁, hD.mem_toFinset.mpr hd₂⟩)
  exact hW_iff (d₁, d₂) z hzP

/-- **Repaired Lemma 3.13 (`le:upp`)**: for any action continuity point `p` of a minimal
continuous action `G ↷ Ω` on a compact Hausdorff space, finite generating set `S`, finite
subset `F ⊆ [[G ↷ Ω]]`, and radius `n`, every `y ∈ G • p` has a point `z ∈ B_r(y)` with the
same local action (`SameLocalAction S n F p z`). -/
theorem ubiquitous_pattern_at_continuityPoint {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [CompactSpace Ω] [T2Space Ω] [MulAction G Ω] [ContinuousConstSMul G Ω]
    [MulAction.IsMinimal G Ω] {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤)
    {p : Ω} (hp : IsActionContinuityPoint G Ω p)
    (F : Finset (MulAction.topologicalFullGroup G Ω)) (n : ℕ) :
    ∃ r : ℕ, ∀ y : MulAction.orbit G p,
      ∃ z ∈ (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall y r,
        SameLocalAction S n (F : Set (MulAction.topologicalFullGroup G Ω)) p z.1 := by
  classical
  let D : Set G := Group.symmUnit (S : Set G) ^ n
  let D1 : Set G := Group.symmUnit (S : Set G) ^ (n + 1)
  have hD_fin : D.Finite := finite_set_pow (finite_symmUnit S.finite_toSet) n
  have hD1_fin : D1.Finite := finite_set_pow (finite_symmUnit S.finite_toSet) (n + 1)
  obtain ⟨V₀, hV₀o, hpV₀, hV₀⟩ := open_nhd_stabilizer_match hp hD1_fin
  choose c hc_iso hc_bd using fun φ : MulAction.topologicalFullGroup G Ω ↦
    exists_isOrbitCocycle_le_cocycleWordDisp (S : Set G) φ
  let Wφ : MulAction.topologicalFullGroup G Ω → G → Set Ω := fun φ d ↦
    (fun z : Ω ↦ d • z) ⁻¹' ((c φ) ⁻¹' {(c φ) (d • p)})
  have hWφo : ∀ φ d, IsOpen (Wφ φ d) := fun φ d ↦
    ((c φ).isLocallyConstant.isOpen_fiber _).preimage (continuous_const_smul d)
  have hpWφ : ∀ φ d, p ∈ Wφ φ d := fun φ d ↦ rfl
  let V : Set Ω := V₀ ∩ ⋂ φ ∈ F, ⋂ d ∈ hD_fin.toFinset, Wφ φ d
  have hVo : IsOpen V := hV₀o.inter (isOpen_biInter_finset fun φ _ ↦
    isOpen_biInter_finset fun d _ ↦ hWφo φ d)
  have hpV : p ∈ V := ⟨hpV₀, mem_iInter₂.mpr fun φ _ ↦ mem_iInter₂.mpr fun d _ ↦ hpWφ φ d⟩
  obtain ⟨I, hI⟩ := (isCompact_univ (X := Ω)).exists_finite_cover_smul G hVo ⟨p, hpV⟩
  let r : ℕ := I.sup (Group.wordLength (S : Set G))
  refine ⟨r, fun y ↦ ?_⟩
  obtain ⟨g, hgI, hy_mem⟩ := mem_iUnion₂.mp (hI (mem_univ y.1))
  obtain ⟨z₁, hz₁V, hgz₁⟩ := mem_smul_set.mp hy_mem
  have hz_eq : g⁻¹ • y.1 = z₁ := by rw [← hgz₁, inv_smul_smul]
  let z : MulAction.orbit G p := g⁻¹ • y
  have hzV : z.1 ∈ V := by change g⁻¹ • y.1 ∈ V; rwa [hz_eq]
  have hdist :
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist y z ≤ r := by
    have h1 := dist_smul_le_wordLength hGen y g⁻¹
    rw [Group.wordLength_inv] at h1
    exact h1.trans (Finset.le_sup hgI)
  have hD_sub : D ⊆ D1 := Group.symmUnit_pow_mono (Nat.le_succ n)
  have hV_eq : ∀ d₁ ∈ D1, ∀ d₂ ∈ D1, d₁ • p = d₂ • p ↔ d₁ • z.1 = d₂ • z.1 := fun d₁ hd₁ d₂ hd₂ ↦
    (hV₀ z.1 hzV.1 d₁ hd₁ d₂ hd₂).symm
  have hz_ball :
      z ∈ (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall y r :=
    (mem_graphBall_iff_dist_le_of_connected (schreierOrbitConnected hGen p)).mpr hdist
  refine ⟨z, hz_ball, fun d₁ hd₁ d₂ hd₂ ↦ hV_eq d₁ (hD_sub hd₁) d₂ (hD_sub hd₂),
    fun d₁ hd₁ d₂ hd₂ ↦ ?_, fun φ hφ ↦ ⟨c φ, hc_iso φ, hc_bd φ, fun d hd ↦ ?_⟩⟩
  · simp only [SimpleGraph.leftSchreier_adj]
    refine and_congr (not_congr (hV_eq d₁ (hD_sub hd₁) d₂ (hD_sub hd₂)))
      (exists_congr fun s ↦ and_congr_right fun hs ↦ ?_)
    have hs1 : s ∈ Group.symmUnit (S : Set G) := Group.subset_symmUnit (S : Set G) hs
    have hsd₁ : s * d₁ ∈ D1 := by
      dsimp only [D1]; rw [pow_succ']; exact Set.mul_mem_mul hs1 hd₁
    have hsd₂ : s * d₂ ∈ D1 := by
      dsimp only [D1]; rw [pow_succ']; exact Set.mul_mem_mul hs1 hd₂
    rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
    exact or_congr (hV_eq d₂ (hD_sub hd₂) (s * d₁) hsd₁)
      (hV_eq d₁ (hD_sub hd₁) (s * d₂) hsd₂)
  · have hmem := mem_iInter₂.mp (mem_iInter₂.mp hzV.2 φ (Finset.mem_coe.mp hφ)) d
      (hD_fin.mem_toFinset.mpr hd)
    exact (mem_singleton_iff.mp hmem).symm

end ContinuityPointsAndUpp

/-! ### 3. Baire Continuity-Point Orbit QI Transfer (`exists_continuityPoint_orbit_qi_int`) -/

section BaireOrbitQITransfer

private lemma exists_mem_forall_of_antitone_finset' {α : Type*} (C : ℕ → Finset α)
    (hanti : ∀ m : ℕ, C (m + 1) ⊆ C m) (hne : ∀ m : ℕ, (C m).Nonempty) :
    ∃ x : α, ∀ m : ℕ, x ∈ C m := by
  classical
  have hanti_le : ∀ {m n : ℕ}, m ≤ n → C n ⊆ C m := fun hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hanti k).trans ih
  have hex : ∃ c : ℕ, ∃ M : ℕ, (C M).card = c := ⟨(C 0).card, 0, rfl⟩
  obtain ⟨M, hM⟩ := Nat.find_spec hex
  obtain ⟨x, hxM⟩ := hne M
  refine ⟨x, fun m ↦ ?_⟩
  rcases le_total m M with hm | hm
  · exact hanti_le hm hxM
  · have hcard : (C M).card ≤ (C m).card := hM ▸ Nat.find_min' hex ⟨m, rfl⟩
    rw [← Finset.eq_of_subset_of_card_le (hanti_le hm) hcard] at hxM
    exact hxM

private lemma dist_eq_of_stabilizer_match {G Ω : Type*} [Group G] [MulAction G Ω] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) {p z : Ω} (N : ℕ)
    (hmatch : ∀ d₁ ∈ Group.symmUnit S ^ (3 * N), ∀ d₂ ∈ Group.symmUnit S ^ (3 * N),
      d₁ • p = d₂ • p ↔ d₁ • z = d₂ • z)
    {d₁ d₂ : G} (hd₁ : d₁ ∈ Group.symmUnit S ^ N) (hd₂ : d₂ ∈ Group.symmUnit S ^ N) :
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) S).dist
        (d₁ • ⟨p, MulAction.mem_orbit_self p⟩) (d₂ • ⟨p, MulAction.mem_orbit_self p⟩) =
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G z) S).dist
        (d₁ • ⟨z, MulAction.mem_orbit_self z⟩) (d₂ • ⟨z, MulAction.mem_orbit_self z⟩) := by
  let Γp := SimpleGraph.leftSchreier G (X := MulAction.orbit G p) S
  let Γz := SimpleGraph.leftSchreier G (X := MulAction.orbit G z) S
  let p₀ : MulAction.orbit G p := ⟨p, MulAction.mem_orbit_self p⟩
  let z₀ : MulAction.orbit G z := ⟨z, MulAction.mem_orbit_self z⟩
  have hconnp : Γp.Connected := schreierOrbitConnected hGen p
  have hconnz : Γz.Connected := schreierOrbitConnected hGen z
  have hle_p : Γp.dist (d₁ • p₀) (d₂ • p₀) ≤ 2 * N := by
    calc
      Γp.dist (d₁ • p₀) (d₂ • p₀)
          ≤ Γp.dist (d₁ • p₀) p₀ + Γp.dist p₀ (d₂ • p₀) := hconnp.dist_triangle
      _ ≤ N + N := by
        rw [SimpleGraph.dist_comm (u := d₁ • p₀)]
        exact Nat.add_le_add
          ((dist_smul_le_wordLength hGen p₀ d₁).trans
            (Group.wordLength_le_of_mem_symmUnit_pow hd₁))
          ((dist_smul_le_wordLength hGen p₀ d₂).trans
            (Group.wordLength_le_of_mem_symmUnit_pow hd₂))
      _ = 2 * N := by omega
  have hle_z : Γz.dist (d₁ • z₀) (d₂ • z₀) ≤ 2 * N := by
    calc
      Γz.dist (d₁ • z₀) (d₂ • z₀)
          ≤ Γz.dist (d₁ • z₀) z₀ + Γz.dist z₀ (d₂ • z₀) := hconnz.dist_triangle
      _ ≤ N + N := by
        rw [SimpleGraph.dist_comm (u := d₁ • z₀)]
        exact Nat.add_le_add
          ((dist_smul_le_wordLength hGen z₀ d₁).trans
            (Group.wordLength_le_of_mem_symmUnit_pow hd₁))
          ((dist_smul_le_wordLength hGen z₀ d₂).trans
            (Group.wordLength_le_of_mem_symmUnit_pow hd₂))
      _ = 2 * N := by omega
  have hiff : ∀ k ≤ 2 * N,
      Γp.dist (d₁ • p₀) (d₂ • p₀) ≤ k ↔ Γz.dist (d₁ • z₀) (d₂ • z₀) ≤ k := fun k hk ↦ by
    rw [← mem_graphBall_iff_dist_le_of_connected hconnp,
      ← mem_graphBall_iff_dist_le_of_connected hconnz,
      graphBall_leftSchreier_eq_symmUnit_pow hGen k (d₁ • p₀),
      graphBall_leftSchreier_eq_symmUnit_pow hGen k (d₁ • z₀),
      mem_setSmulPoint_iff, mem_setSmulPoint_iff]
    refine exists_congr fun w ↦ and_congr_right fun hw ↦ ?_
    have hwd₁_mem : w * d₁ ∈ Group.symmUnit S ^ (k + N) := by
      rw [pow_add]; exact Set.mul_mem_mul hw hd₁
    have hwd₁ : w * d₁ ∈ Group.symmUnit S ^ (3 * N) :=
      Group.symmUnit_pow_mono (by omega) hwd₁_mem
    have hd₂3 : d₂ ∈ Group.symmUnit S ^ (3 * N) := Group.symmUnit_pow_mono (by omega) hd₂
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change w • d₁ • p = d₂ • p ↔ w • d₁ • z = d₂ • z
    rw [← mul_smul, ← mul_smul]
    exact hmatch (w * d₁) hwd₁ d₂ hd₂3
  exact le_antisymm ((hiff _ hle_z).mpr le_rfl) ((hiff _ hle_p).mp le_rfl)

private def ValidQIFn {V : Type*} (Γ : SimpleGraph V) (p₀ : V) (α β γ : ℝ) (N : ℕ)
    (g : Γ.graphBall p₀ N → ℤ) : Prop :=
  g ⟨p₀, SimpleGraph.self_mem_graphBall Γ p₀ N⟩ = 0 ∧
  (∀ u v : Γ.graphBall p₀ N,
    α⁻¹ * (Γ.dist u.1 v.1 : ℝ) - β ≤ |(g u : ℝ) - g v| ∧
      |(g u : ℝ) - g v| ≤ α * (Γ.dist u.1 v.1 : ℝ) + β) ∧
  ∀ k : ℤ, Nat.ceil (α * (|(k : ℝ)| + γ + β)) ≤ N → ∃ u : Γ.graphBall p₀ N,
    u.1 ∈ Γ.graphBall p₀ (Nat.ceil (α * (|(k : ℝ)| + γ + β))) ∧ |(g u : ℝ) - k| ≤ γ

private def restrictQIFn {V : Type*} {Γ : SimpleGraph V} {p₀ : V} {N M : ℕ} (hNM : N ≤ M)
    (g : Γ.graphBall p₀ M → ℤ) : Γ.graphBall p₀ N → ℤ :=
  fun u ↦ g ⟨u.1, SimpleGraph.graphBall_mono hNM u.2⟩

private lemma restrictQIFn_trans {V : Type*} {Γ : SimpleGraph V} {p₀ : V} {N K M : ℕ}
    (hNK : N ≤ K) (hKM : K ≤ M) (g : Γ.graphBall p₀ M → ℤ) :
    restrictQIFn hNK (restrictQIFn hKM g) = restrictQIFn (hNK.trans hKM) g := rfl

private lemma validQIFn_restrict {V : Type*} {Γ : SimpleGraph V} {p₀ : V} {α β γ : ℝ}
    {N M : ℕ} (hNM : N ≤ M) {g : Γ.graphBall p₀ M → ℤ} (hg : ValidQIFn Γ p₀ α β γ M g) :
    ValidQIFn Γ p₀ α β γ N (restrictQIFn hNM g) := by
  refine ⟨hg.1, fun u v ↦
    hg.2.1 ⟨u.1, SimpleGraph.graphBall_mono hNM u.2⟩ ⟨v.1, SimpleGraph.graphBall_mono hNM v.2⟩,
    fun k hk ↦ ?_⟩
  obtain ⟨u, hdu, hku⟩ := hg.2.2 k (hk.trans hNM)
  exact ⟨⟨u.1, SimpleGraph.graphBall_mono hk hdu⟩, hdu, hku⟩

private lemma finite_validQIFn {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite]
    (hconn : Γ.Connected) (p₀ : V) {α : ℝ} (β γ : ℝ) (hα : 1 ≤ α) (N : ℕ) :
    {g : Γ.graphBall p₀ N → ℤ | ValidQIFn Γ p₀ α β γ N g}.Finite := by
  classical
  have _ : Finite (Γ.graphBall p₀ N) := (SimpleGraph.finite_graphBall Γ p₀ N).to_subtype
  let B : ℤ := Int.ceil (α * N + β)
  have _ : Finite (Set.Icc (-B) B) := (Set.finite_Icc (-B) B).to_subtype
  have _ : Finite (Γ.graphBall p₀ N → Set.Icc (-B) B) := Pi.finite
  refine (Set.finite_range fun (φ : Γ.graphBall p₀ N → Set.Icc (-B) B) u ↦ (φ u).1).subset ?_
  intro g hg
  refine ⟨fun u ↦ ⟨g u, ?_⟩, rfl⟩
  have hbd := (hg.2.1 u ⟨p₀, SimpleGraph.self_mem_graphBall Γ p₀ N⟩).2
  rw [hg.1, Int.cast_zero, sub_zero] at hbd
  have hdu : (Γ.dist u.1 p₀ : ℝ) ≤ N := by
    rw [SimpleGraph.dist_comm]
    exact Nat.cast_le.mpr ((mem_graphBall_iff_dist_le_of_connected hconn).mp u.2)
  have hα0 : 0 ≤ α := le_trans zero_le_one hα
  have hB : |(g u : ℝ)| ≤ B := hbd.trans
    ((by nlinarith : α * Γ.dist u.1 p₀ + β ≤ α * N + β).trans (Int.le_ceil _))
  have hB' := abs_le.mp hB
  exact ⟨by exact_mod_cast hB'.1, by exact_mod_cast hB'.2⟩

private def ExtQIFn {V : Type*} (Γ : SimpleGraph V) (p₀ : V) (α β γ : ℝ) (N : ℕ)
    (g : Γ.graphBall p₀ N → ℤ) : Prop :=
  ValidQIFn Γ p₀ α β γ N g ∧
    ∀ M : ℕ, (hNM : N ≤ M) → ∃ δ, ValidQIFn Γ p₀ α β γ M δ ∧ restrictQIFn hNM δ = g

private lemma exists_extQIFn_zero {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite]
    (hconn : Γ.Connected) (p₀ : V) {α : ℝ} (β γ : ℝ) (hα : 1 ≤ α)
    (hvalid_ne : ∀ N : ℕ, ∃ g : Γ.graphBall p₀ N → ℤ, ValidQIFn Γ p₀ α β γ N g) :
    ∃ g : Γ.graphBall p₀ 0 → ℤ, ExtQIFn Γ p₀ α β γ 0 g := by
  classical
  let F0 := (finite_validQIFn hconn p₀ β γ hα 0).toFinset
  let C : ℕ → Finset (Γ.graphBall p₀ 0 → ℤ) := fun t ↦
    F0.filter fun g ↦ ∃ δ, ValidQIFn Γ p₀ α β γ t δ ∧ restrictQIFn (Nat.zero_le t) δ = g
  have hC_anti : ∀ t, C (t + 1) ⊆ C t := fun t g hg ↦ by
    simp only [C, Finset.mem_filter] at hg ⊢
    obtain ⟨δ, hδ_val, hδ_eq⟩ := hg.2
    exact ⟨hg.1, restrictQIFn (Nat.le_succ t) δ, validQIFn_restrict (Nat.le_succ t) hδ_val,
      by rw [restrictQIFn_trans]; exact hδ_eq⟩
  have hC_ne : ∀ t, (C t).Nonempty := fun t ↦ by
    obtain ⟨δ, hδ⟩ := hvalid_ne t
    refine ⟨restrictQIFn (Nat.zero_le t) δ, Finset.mem_filter.mpr ⟨?_, δ, hδ, rfl⟩⟩
    exact (finite_validQIFn hconn p₀ β γ hα 0).mem_toFinset.mpr
      (validQIFn_restrict (Nat.zero_le t) hδ)
  obtain ⟨g₀, hg₀⟩ := exists_mem_forall_of_antitone_finset' C hC_anti hC_ne
  have hg0_0 := Finset.mem_filter.mp (hg₀ 0)
  refine ⟨g₀, (finite_validQIFn hconn p₀ β γ hα 0).mem_toFinset.mp hg0_0.1, fun M _ ↦ ?_⟩
  exact (Finset.mem_filter.mp (hg₀ M)).2

private lemma exists_extQIFn_step {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite]
    (hconn : Γ.Connected) (p₀ : V) {α : ℝ} (β γ : ℝ) (hα : 1 ≤ α) (N : ℕ)
    (g : Γ.graphBall p₀ N → ℤ) (hg : ExtQIFn Γ p₀ α β γ N g) :
    ∃ δ : Γ.graphBall p₀ (N + 1) → ℤ,
      ExtQIFn Γ p₀ α β γ (N + 1) δ ∧ restrictQIFn (Nat.le_succ N) δ = g := by
  classical
  let F1 := (finite_validQIFn hconn p₀ β γ hα (N + 1)).toFinset
  let C : ℕ → Finset (Γ.graphBall p₀ (N + 1) → ℤ) := fun t ↦
    F1.filter fun δ ↦ restrictQIFn (Nat.le_succ N) δ = g ∧
      ∃ η, ValidQIFn Γ p₀ α β γ (N + 1 + t) η ∧
        restrictQIFn (Nat.le_add_right (N + 1) t) η = δ
  have hC_anti : ∀ t, C (t + 1) ⊆ C t := fun t δ hδ ↦ by
    simp only [C, Finset.mem_filter] at hδ ⊢
    obtain ⟨η, hη_val, hη_eq⟩ := hδ.2.2
    exact ⟨hδ.1, hδ.2.1, restrictQIFn (Nat.le_succ _) η,
      validQIFn_restrict (Nat.le_succ _) hη_val, by rw [restrictQIFn_trans]; exact hη_eq⟩
  have hC_ne : ∀ t, (C t).Nonempty := fun t ↦ by
    obtain ⟨η, hη, hη_res⟩ := hg.2 (N + 1 + t) (by omega)
    refine ⟨restrictQIFn (Nat.le_add_right (N + 1) t) η,
      Finset.mem_filter.mpr ⟨?_, ?_, η, hη, rfl⟩⟩
    · exact (finite_validQIFn hconn p₀ β γ hα (N + 1)).mem_toFinset.mpr
        (validQIFn_restrict _ hη)
    · rw [restrictQIFn_trans]; exact hη_res
  obtain ⟨δ, hδ_all⟩ := exists_mem_forall_of_antitone_finset' C hC_anti hC_ne
  have hδ0 := Finset.mem_filter.mp (hδ_all 0)
  refine ⟨δ, ⟨(finite_validQIFn hconn p₀ β γ hα (N + 1)).mem_toFinset.mp hδ0.1,
    fun M hNM ↦ ?_⟩, hδ0.2.1⟩
  have hδt := Finset.mem_filter.mp (hδ_all (M - (N + 1)))
  obtain ⟨η, hη, hη_res⟩ := hδt.2.2
  refine ⟨restrictQIFn (by omega) η, validQIFn_restrict (by omega) hη, ?_⟩
  rw [restrictQIFn_trans]; exact hη_res

private noncomputable def konigSeqQIFn {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite]
    (hconn : Γ.Connected) (p₀ : V) {α : ℝ} (β γ : ℝ) (hα : 1 ≤ α)
    (hvalid_ne : ∀ N : ℕ, ∃ g : Γ.graphBall p₀ N → ℤ, ValidQIFn Γ p₀ α β γ N g) :
    ∀ N : ℕ, {g : Γ.graphBall p₀ N → ℤ // ExtQIFn Γ p₀ α β γ N g}
  | 0 =>
    let h0 := exists_extQIFn_zero hconn p₀ β γ hα hvalid_ne
    ⟨h0.choose, h0.choose_spec⟩
  | N + 1 =>
    let prev := konigSeqQIFn hconn p₀ β γ hα hvalid_ne N
    let hs := exists_extQIFn_step hconn p₀ β γ hα N prev.1 prev.2
    ⟨hs.choose, hs.choose_spec.1⟩

private lemma konigSeqQIFn_compat {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite]
    (hconn : Γ.Connected) (p₀ : V) {α : ℝ} (β γ : ℝ) (hα : 1 ≤ α)
    (hvalid_ne : ∀ N : ℕ, ∃ g : Γ.graphBall p₀ N → ℤ, ValidQIFn Γ p₀ α β γ N g)
    {N M : ℕ} (hNM : N ≤ M) :
    restrictQIFn hNM (konigSeqQIFn hconn p₀ β γ hα hvalid_ne M).1 =
      (konigSeqQIFn hconn p₀ β γ hα hvalid_ne N).1 := by
  induction hNM with
  | refl => rfl
  | @step K hNK ih =>
    let prev := konigSeqQIFn hconn p₀ β γ hα hvalid_ne K
    have hstep : restrictQIFn (Nat.le_succ K)
        (konigSeqQIFn hconn p₀ β γ hα hvalid_ne (K + 1)).1 = prev.1 :=
      (exists_extQIFn_step hconn p₀ β γ hα K prev.1 prev.2).choose_spec.2
    rw [← restrictQIFn_trans hNK (Nat.le_succ K), hstep]
    exact ih

private lemma exists_intQuasiIsometry_of_forall_validQIFn {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) (p₀ : V) {α β γ : ℝ} (hα : 1 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hvalid_ne : ∀ N : ℕ, ∃ g : Γ.graphBall p₀ N → ℤ, ValidQIFn Γ p₀ α β γ N g) :
    ∃ f : V → ℤ, IntQuasiIsometry Γ α β γ f := by
  classical
  let seq := konigSeqQIFn hconn p₀ β γ hα hvalid_ne
  let f : V → ℤ := fun x ↦
    (seq (Γ.dist p₀ x)).1 ⟨x, (mem_graphBall_iff_dist_le_of_connected hconn).mpr le_rfl⟩
  refine ⟨f, ?_⟩
  rw [intQuasiIsometry_iff]
  refine ⟨hα, hβ, hγ, fun x y ↦ ?_, fun k ↦ ?_⟩
  · let M : ℕ := max (Γ.dist p₀ x) (Γ.dist p₀ y)
    have hfx : f x =
        (seq M).1 ⟨x, (mem_graphBall_iff_dist_le_of_connected hconn).mpr (le_max_left _ _)⟩ :=
      (congrFun (konigSeqQIFn_compat hconn p₀ β γ hα hvalid_ne (le_max_left _ _))
        ⟨x, (mem_graphBall_iff_dist_le_of_connected hconn).mpr le_rfl⟩).symm
    have hfy : f y =
        (seq M).1 ⟨y, (mem_graphBall_iff_dist_le_of_connected hconn).mpr (le_max_right _ _)⟩ :=
      (congrFun (konigSeqQIFn_compat hconn p₀ β γ hα hvalid_ne (le_max_right _ _))
        ⟨y, (mem_graphBall_iff_dist_le_of_connected hconn).mpr le_rfl⟩).symm
    rw [hfx, hfy]
    exact (seq M).2.1.2.1
      ⟨x, (mem_graphBall_iff_dist_le_of_connected hconn).mpr (le_max_left _ _)⟩
      ⟨y, (mem_graphBall_iff_dist_le_of_connected hconn).mpr (le_max_right _ _)⟩
  · let Rk : ℕ := Nat.ceil (α * (|(k : ℝ)| + γ + β))
    obtain ⟨u, hdu, hku⟩ := (seq Rk).2.1.2.2 k le_rfl
    have hdu_dist : Γ.dist p₀ u.1 ≤ Rk :=
      (mem_graphBall_iff_dist_le_of_connected hconn).mp hdu
    have hfu : f u.1 = (seq Rk).1 u :=
      (congrFun (konigSeqQIFn_compat hconn p₀ β γ hα hvalid_ne hdu_dist)
        ⟨u.1, (mem_graphBall_iff_dist_le_of_connected hconn).mpr le_rfl⟩).symm
    exact ⟨u.1, by rwa [hfu]⟩

/-- If a minimal continuous action `G ↷ Ω` on a Hausdorff space has an orbit `G • x₀` whose left
Schreier graph admits an `IntQuasiIsometry` to `ℤ`, then the orbit `G • p` of every action
continuity point `p` also admits an `IntQuasiIsometry` to `ℤ` with the exact same constants
`(α, β, γ)`. -/
theorem intQuasiIsometry_of_isActionContinuityPoint {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [T2Space Ω] [MulAction G Ω] [ContinuousConstSMul G Ω] [MulAction.IsMinimal G Ω]
    {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (x₀ : Ω) {α β γ : ℝ}
    {f₀ : MulAction.orbit G x₀ → ℤ}
    (hf₀ : IntQuasiIsometry
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) S) α β γ f₀)
    {p : Ω} (hp : IsActionContinuityPoint G Ω p) :
    ∃ f : MulAction.orbit G p → ℤ,
      IntQuasiIsometry (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) S) α β γ f := by
  classical
  let Γp := SimpleGraph.leftSchreier G (X := MulAction.orbit G p) S
  let Γ₀ := SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) S
  have hconnp : Γp.Connected := schreierOrbitConnected hGen p
  have _ : Γp.LocallyFinite := SimpleGraph.locallyFiniteLeftSchreier _ hFin
  let p₀ : MulAction.orbit G p := ⟨p, MulAction.mem_orbit_self p⟩
  refine exists_intQuasiIsometry_of_forall_validQIFn hconnp p₀
    hf₀.one_le hf₀.nonneg_beta hf₀.nonneg_gamma fun N ↦ ?_
  have hD3_fin := finite_set_pow (finite_symmUnit hFin) (3 * N)
  obtain ⟨V, hVo, hpV, hV⟩ := open_nhd_stabilizer_match hp hD3_fin
  obtain ⟨z₁, hz₁V, hz₁_orb⟩ :=
    (MulAction.dense_orbit G x₀).inter_open_nonempty V hVo ⟨p, hpV⟩
  let z₀ : MulAction.orbit G x₀ := ⟨z₁, hz₁_orb⟩
  have hmatch : ∀ d₁ ∈ Group.symmUnit S ^ (3 * N), ∀ d₂ ∈ Group.symmUnit S ^ (3 * N),
      d₁ • p = d₂ • p ↔ d₁ • z₁ = d₂ • z₁ := fun d₁ hd₁ d₂ hd₂ ↦
    (hV z₁ hz₁V d₁ hd₁ d₂ hd₂).symm
  have hz_orb : ∀ {d₁ d₂ : G}, d₁ ∈ Group.symmUnit S ^ N → d₂ ∈ Group.symmUnit S ^ N →
      (d₁ • p = d₂ • p ↔ d₁ • z₁ = d₂ • z₁) := fun {d₁ d₂} hd₁ hd₂ ↦
    hmatch d₁ (Group.symmUnit_pow_mono (m := N) (by omega) hd₁) d₂
      (Group.symmUnit_pow_mono (m := N) (by omega) hd₂)
  have hrep : ∀ u : Γp.graphBall p₀ N, ∃ d ∈ Group.symmUnit S ^ N, d • p₀ = u.1 := fun u ↦ by
    let v : MulAction.orbit G p := u.1
    have hv : v ∈ Γp.graphBall p₀ N := u.2
    rw [graphBall_leftSchreier_eq_symmUnit_pow hGen N p₀, mem_setSmulPoint_iff] at hv
    exact hv
  let rep : Γp.graphBall p₀ N → G := fun u ↦ (hrep u).choose
  have hrep_mem : ∀ u, rep u ∈ Group.symmUnit S ^ N := fun u ↦ (hrep u).choose_spec.1
  have hrep_eq : ∀ u, rep u • p₀ = u.1 := fun u ↦ (hrep u).choose_spec.2
  let hz_map : Γp.graphBall p₀ N → MulAction.orbit G x₀ := fun u ↦ rep u • z₀
  have hmap_p0 : hz_map ⟨p₀, SimpleGraph.self_mem_graphBall Γp p₀ N⟩ = z₀ := by
    apply Subtype.ext
    change rep ⟨p₀, SimpleGraph.self_mem_graphBall Γp p₀ N⟩ • z₁ = z₁
    have h1 : (1 : G) ∈ Group.symmUnit S ^ N :=
      Group.symmUnit_pow_mono (Nat.zero_le N) (by simp)
    have hp_eq : rep ⟨p₀, SimpleGraph.self_mem_graphBall Γp p₀ N⟩ • p = (1 : G) • p := by
      rw [one_smul]
      exact congrArg Subtype.val (hrep_eq ⟨p₀, SimpleGraph.self_mem_graphBall Γp p₀ N⟩)
    rw [(hz_orb (hrep_mem _) h1).mp hp_eq, one_smul]
  have hdist_eq :
      ∀ u v : Γp.graphBall p₀ N, Γp.dist u.1 v.1 = Γ₀.dist (hz_map u) (hz_map v) := by
    intro u v
    have hsub : ∀ {a b : G} (ha : a ∈ Group.symmUnit S ^ N) (hb : b ∈ Group.symmUnit S ^ N),
        (SimpleGraph.leftSchreier G (X := MulAction.orbit G z₁) S).dist
            (a • ⟨z₁, MulAction.mem_orbit_self z₁⟩)
            (b • ⟨z₁, MulAction.mem_orbit_self z₁⟩) =
          Γ₀.dist (a • z₀) (b • z₀) := fun {_ _} _ _ ↦ by
      have horb_eq : MulAction.orbit G z₁ = MulAction.orbit G x₀ :=
        MulAction.orbit_eq_iff.mpr hz₁_orb
      let eOrb : MulAction.orbit G z₁ ≃ MulAction.orbit G x₀ :=
        ⟨fun w ↦ ⟨w.1, (Set.ext_iff.mp horb_eq w.1).mp w.2⟩,
         fun w ↦ ⟨w.1, (Set.ext_iff.mp horb_eq w.1).mpr w.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      let eG : SimpleGraph.leftSchreier G (X := MulAction.orbit G z₁) S ≃g Γ₀ :=
        ⟨eOrb, fun {_ _} ↦ by
          simp only [Γ₀, SimpleGraph.leftSchreier_adj, ne_eq, Subtype.ext_iff, eOrb,
            Equiv.coe_fn_mk]
          rfl⟩
      exact (eG.dist_eq _ _).symm
    rw [← hrep_eq u, ← hrep_eq v]
    exact (dist_eq_of_stabilizer_match hGen N hmatch (hrep_mem u) (hrep_mem v)).trans
      (hsub (hrep_mem u) (hrep_mem v))
  refine ⟨fun u ↦ f₀ (hz_map u) - f₀ z₀, ?_, fun u v ↦ ?_, fun k hk ↦ ?_⟩
  · dsimp only; rw [hmap_p0, sub_self]
  · have heq : |((f₀ (hz_map u) - f₀ z₀ : ℤ) : ℝ) - (f₀ (hz_map v) - f₀ z₀ : ℤ)| =
        |(f₀ (hz_map u) : ℝ) - f₀ (hz_map v)| := by
      push_cast; ring_nf
    rw [heq, hdist_eq u v]
    exact ⟨hf₀.le_abs_sub (hz_map u) (hz_map v), hf₀.abs_sub_le (hz_map u) (hz_map v)⟩
  · obtain ⟨w, hw⟩ := hf₀.quasiDense (f₀ z₀ + k)
    have hα : 0 < α := lt_of_lt_of_le zero_lt_one hf₀.one_le
    have hdiff : |(f₀ z₀ : ℝ) - f₀ w| ≤ |(k : ℝ)| + γ := by
      have hw' : |(f₀ w : ℝ) - f₀ z₀ - (k : ℝ)| ≤ γ := by
        simpa [Int.cast_add, sub_sub] using hw
      calc
        |(f₀ z₀ : ℝ) - f₀ w| = |((f₀ w : ℝ) - f₀ z₀ - k) + k| := by
          rw [abs_sub_comm]; congr 1; ring
        _ ≤ |(f₀ w : ℝ) - f₀ z₀ - k| + |(k : ℝ)| := abs_add_le _ _
        _ ≤ γ + |(k : ℝ)| := add_le_add hw' le_rfl
        _ = |(k : ℝ)| + γ := add_comm _ _
    have hdw_r : (Γ₀.dist z₀ w : ℝ) ≤ α * (|(k : ℝ)| + γ + β) := by
      have h1 := (hf₀.le_abs_sub z₀ w).trans hdiff
      have h2 : α⁻¹ * (Γ₀.dist z₀ w : ℝ) ≤ |(k : ℝ)| + γ + β := by linarith
      calc
        (Γ₀.dist z₀ w : ℝ) = α * (α⁻¹ * (Γ₀.dist z₀ w : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
        _ ≤ α * (|(k : ℝ)| + γ + β) := mul_le_mul_of_nonneg_left h2 hα.le
    have hdw_le : Γ₀.dist z₀ w ≤ Nat.ceil (α * (|(k : ℝ)| + γ + β)) :=
      Nat.cast_le.mp (hdw_r.trans (Nat.le_ceil _))
    have hw_ball : w ∈ Γ₀.graphBall z₀ N :=
      (mem_graphBall_iff_dist_le_of_connected (schreierOrbitConnected hGen x₀)).mpr
        (hdw_le.trans hk)
    rw [graphBall_leftSchreier_eq_symmUnit_pow hGen N z₀, mem_setSmulPoint_iff] at hw_ball
    obtain ⟨d, hd, hdz⟩ := hw_ball
    let u : Γp.graphBall p₀ N := ⟨d • p₀, by
      rw [graphBall_leftSchreier_eq_symmUnit_pow hGen N p₀, mem_setSmulPoint_iff]
      exact ⟨d, hd, rfl⟩⟩
    have hu_eq : hz_map u = w := by
      apply Subtype.ext
      change rep u • z₁ = w.1
      have hp_eq : rep u • p = d • p := congrArg Subtype.val (hrep_eq u)
      rw [(hz_orb (hrep_mem u) hd).mp hp_eq]
      exact congrArg Subtype.val hdz
    have hdu : u.1 ∈ Γp.graphBall p₀ (Nat.ceil (α * (|(k : ℝ)| + γ + β))) := by
      rw [mem_graphBall_iff_dist_le_of_connected hconnp]
      have hdu_eq : Γp.dist p₀ u.1 = Γ₀.dist z₀ (hz_map u) := by
        simpa [hmap_p0] using hdist_eq ⟨p₀, SimpleGraph.self_mem_graphBall Γp p₀ N⟩ u
      rwa [hdu_eq, hu_eq]
    refine ⟨u, hdu, ?_⟩
    dsimp only
    rw [hu_eq]
    simpa [Int.cast_sub, Int.cast_add, sub_sub] using hw

/-- Combined Baire existence + QI transfer: for any minimal continuous action of a finitely
generated group `G` on a compact Hausdorff space `Ω` with a `ℤ`-QI orbit, there exists an action
continuity point `p` whose orbit Schreier graph also admits an `IntQuasiIsometry` to `ℤ` with
the exact same constants. -/
theorem exists_continuityPoint_orbit_qi_int {G Ω : Type*} [Group G] [Group.FG G]
    [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MulAction G Ω] [ContinuousConstSMul G Ω]
    [MulAction.IsMinimal G Ω] {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (x₀ : Ω) {α β γ : ℝ} {f₀ : MulAction.orbit G x₀ → ℤ}
    (hf₀ : IntQuasiIsometry (SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) S) α β γ f₀) :
    ∃ p : Ω, IsActionContinuityPoint G Ω p ∧ ∃ f : MulAction.orbit G p → ℤ,
      IntQuasiIsometry (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) S) α β γ f := by
  have _ : Nonempty Ω := ⟨x₀⟩
  obtain ⟨p, hp⟩ := exists_isActionContinuityPoint G Ω
  exact ⟨p, hp, intQuasiIsometry_of_isActionContinuityPoint hFin hGen x₀ hf₀ hp⟩

end BaireOrbitQITransfer

end Papers.arxiv_2101_02042

end

end
