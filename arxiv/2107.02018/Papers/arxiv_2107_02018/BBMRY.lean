module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Finn Stutzenstein, "Spanner
   Approximations in Practice", arXiv:2107.02018, https://arxiv.org/abs/2107.02018. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence
public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2107_02018.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `BBMRY` Directed Local Graphs, Antispanners, and Greedy Minimization

This module formalizes the mathematical claims for the Berman et al. (`BBMRY`) implementation
from Section 2 (`main.tex:149`) and Section 3 (`main.tex:189-195`) of Chimani and Stutzenstein,
*"Spanner Approximations in Practice"* (`arXiv:2107.02018`):

## Main definitions

* `dOut`, `dIn`: out-arborescence and in-arborescence shortest-path distances (`main.tex:191`).
* `localVertices`, `localArcs`: walk-based local graph `G^{s,t} = (V^{s,t}, E^{s,t})`
  (`main.tex:190-191, 195`), together with `IsThickArc`, `IsThinArc`.
* `Settles`, `IsAntispanner`, `IsMinimalAntispanner`: settling, antispanners, and minimal
  antispanners (`main.tex:149, 193-195`).
* `singleArc`, `greedyMinimizeList`: greedy single-arc removal minimization of an antispanner
  (`main.tex:195`).

## Main results

* `mem_localVertices_iff` (`main.tex:191`): `x ∈ V^{s,t}` iff `x` is reachable from `s`, reaches
  `t`, and `d_out(s, x) + d_in(t, x) ≤ α · d_G(s, t)`.
* `localArcs_adj_iff` (`main.tex:195`): `(u, v) ∈ E^{s,t}` iff `(u, v)` is an arc of `G` with
  `s →* u`, `v →* t`, and `d_out(s, u) + w(u, v) + d_in(t, v) ≤ α · d_G(s, t)`.
* `settles_iff_hits_minimalAntispanners` and `isDirectedMultSpanner_iff_hits_minimalAntispanners`
  (`main.tex:149`): a subdigraph `R ≤ D` settles `(s, t)` (resp. is a directed `α`-spanner) iff
  `R` intersects every minimal antispanner for `(s, t)` (resp. for every arc of `D`).
* `isAntispanner_localArcs_sdiff` (`main.tex:195`): for an unsettled arc `(s, t)`,
  `A = E^{s,t} \ R` is an antispanner disjoint from `R`.
* `isMinimalAntispanner_iff_forall_erase` and `isMinimalAntispanner_greedyMinimize`
  (`main.tex:195`): greedily removing arcs from an antispanner while keeping `(s, t)` unsettled
  terminates at a minimal antispanner.
* `exists_simplePath_vs_walk_localVertices_counterexample` and
  `exists_induced_vs_walkArc_localArcs_counterexample`: compiling witnesses clarifying the
  walk-vs-simple-path and walk-arc-vs-vertex-induced distinctions between `main.tex:190-191`
  and `main.tex:195` (documented in `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2107_02018

/-! ### In- and out-arborescence distances and local graphs (`main.tex:190-191, 195`) -/

section LocalGraph

variable {V : Type*}

/-- Out-arborescence distance `d_out(r, x) = d_D(r, x)` from root `r` to `x` (`main.tex:191`). -/
noncomputable def dOut (D : Digraph V) (w : V → V → ℝ) (r x : V) : ℝ :=
  digraphDist D w r x

/-- In-arborescence distance `d_in(r, x) = d_D(x, r)` from `x` to root `r` (`main.tex:191`). -/
noncomputable def dIn (D : Digraph V) (w : V → V → ℝ) (r x : V) : ℝ :=
  digraphDist D w x r

/-- Walk-based local vertex set `V^{s,t}` (`main.tex:190-191`): all vertices lying on some
directed `s`-`t` walk of total weight at most `α · d_D(s, t)`. -/
def localVertices (D : Digraph V) (w : V → V → ℝ) (α : ℝ) (s t : V) : Set V :=
  { x : V | ∃ p : TauCeti.ArrowWalk D.AdjHom s t,
      x ∈ p.vertices ∧ digraphWalkWeight w p ≤ α * digraphDist D w s t }

/-- Walk-based local arc set `E^{s,t}` (`main.tex:195`): all arcs `(u, v)` of `D` lying on some
directed `s`-`t` walk of total weight at most `α · d_D(s, t)`. -/
def localArcs (D : Digraph V) (w : V → V → ℝ) (α : ℝ) (s t : V) : Digraph V where
  Adj u v := ∃ (p : TauCeti.ArrowWalk D.AdjHom s t) (huv : D.Adj u v),
    (⟨u, v, PLift.up huv⟩ : Σ a b, D.AdjHom a b) ∈ p.arrows ∧
      digraphWalkWeight w p ≤ α * digraphDist D w s t

/-- `localArcs D w α s t` is a subdigraph of `D`. -/
theorem localArcs_le (D : Digraph V) (w : V → V → ℝ) (α : ℝ) (s t : V) :
    localArcs D w α s t ≤ D := by
  rintro u v ⟨_, huv, _, _⟩
  exact huv

/-- Direct walk witness criterion for `(localArcs D w α s t).Adj u v`. -/
theorem localArcs_adj_of_walk {D : Digraph V} {w : V → V → ℝ} {α : ℝ} {s t u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (huv : D.Adj u v)
    (he : (⟨u, v, PLift.up huv⟩ : Σ a b, D.AdjHom a b) ∈ p.arrows)
    (hwt : digraphWalkWeight w p ≤ α * digraphDist D w s t) :
    (localArcs D w α s t).Adj u v :=
  ⟨p, huv, he, hwt⟩

private lemma split_arrowWalk_at_vertex {D : Digraph V} (w : V → V → ℝ) {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) {x : V}, x ∈ p.vertices →
      ∃ (p₁ : TauCeti.ArrowWalk D.AdjHom s x) (p₂ : TauCeti.ArrowWalk D.AdjHom x t),
        digraphWalkWeight w p = digraphWalkWeight w p₁ + digraphWalkWeight w p₂ := by
  intro t p
  induction p with
  | nil =>
    intro x hx
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hx
    rcases hx with rfl
    exact ⟨TauCeti.ArrowWalk.nil x, TauCeti.ArrowWalk.nil x, by simp⟩
  | @cons b c q e ih =>
    intro x hx
    change x ∈ (TauCeti.ArrowWalk.cons q e).vertices at hx
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hxq | rfl
    · obtain ⟨q₁, q₂, hwt⟩ := ih hxq
      refine ⟨q₁, q₂.cons e, ?_⟩
      change digraphWalkWeight w (TauCeti.ArrowWalk.cons q e) =
        digraphWalkWeight w q₁ + digraphWalkWeight w (q₂.cons e)
      rw [digraphWalkWeight_cons, digraphWalkWeight_cons, hwt]
      ring
    · refine ⟨TauCeti.ArrowWalk.cons q e, TauCeti.ArrowWalk.nil x, ?_⟩
      simp

private lemma split_arrowWalk_at_arrow {D : Digraph V} (w : V → V → ℝ) {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) {u v : V} (e : D.AdjHom u v),
      (⟨u, v, e⟩ : Σ a b, D.AdjHom a b) ∈ p.arrows →
      ∃ (p₁ : TauCeti.ArrowWalk D.AdjHom s u) (p₂ : TauCeti.ArrowWalk D.AdjHom v t),
        digraphWalkWeight w p = digraphWalkWeight w p₁ + w u v + digraphWalkWeight w p₂ := by
  intro t p
  induction p with
  | nil =>
    intro u v e he
    rw [TauCeti.ArrowWalk.arrows_nil] at he
    simp at he
  | @cons b c q e₀ ih =>
    intro u v e he
    change (⟨u, v, e⟩ : Σ a b, D.AdjHom a b) ∈ (TauCeti.ArrowWalk.cons q e₀).arrows at he
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
    rcases he with heq | he_eq
    · obtain ⟨q₁, q₂, hwt⟩ := ih e heq
      refine ⟨q₁, q₂.cons e₀, ?_⟩
      change digraphWalkWeight w (TauCeti.ArrowWalk.cons q e₀) =
        digraphWalkWeight w q₁ + w u v + digraphWalkWeight w (q₂.cons e₀)
      rw [digraphWalkWeight_cons, digraphWalkWeight_cons, hwt]
      ring
    · cases he_eq
      refine ⟨q, TauCeti.ArrowWalk.nil c, ?_⟩
      change digraphWalkWeight w (TauCeti.ArrowWalk.cons q e₀) =
        digraphWalkWeight w q + w b c + digraphWalkWeight w (TauCeti.ArrowWalk.nil c)
      rw [digraphWalkWeight_cons, digraphWalkWeight_nil, add_zero]

/-- **Local-graph vertex equivalence (`main.tex:191`)**:
on a finite digraph with nonnegative arc weights, `x ∈ V^{s,t}` if and only if `x` is reachable
from `s`, reaches `t`, and `d_out(s, x) + d_in(t, x) ≤ α · d_D(s, t)`. -/
theorem mem_localVertices_iff [Finite V] {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t x : V} :
    x ∈ localVertices D w α s t ↔
      DigraphReachable D s x ∧ DigraphReachable D x t ∧
        dOut D w s x + dIn D w t x ≤ α * digraphDist D w s t := by
  constructor
  · rintro ⟨p, hx, hwt⟩
    obtain ⟨p₁, p₂, hsplit⟩ := split_arrowWalk_at_vertex w p hx
    refine ⟨digraphReachable_iff_nonempty_arrowWalk.mpr ⟨p₁⟩,
      digraphReachable_iff_nonempty_arrowWalk.mpr ⟨p₂⟩, ?_⟩
    unfold dOut dIn
    linarith [digraphDist_le hw p₁, digraphDist_le hw p₂]
  · rintro ⟨hr₁, hr₂, hle⟩
    obtain ⟨p₁, -, hp₁⟩ := exists_isPath_digraphWalkWeight_eq_digraphDist hw hr₁
    obtain ⟨p₂, -, hp₂⟩ := exists_isPath_digraphWalkWeight_eq_digraphDist hw hr₂
    refine ⟨p₁.comp p₂, ?_, ?_⟩
    · rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
      exact Or.inr (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ p₂)
    · rw [digraphWalkWeight_comp, hp₁, hp₂]
      exact hle

/-- **Local-graph arc equivalence (`main.tex:195`)**:
on a finite digraph with nonnegative arc weights, `(u, v) ∈ E^{s,t}` if and only if `(u, v)` is
an arc of `D` with `s →* u`, `v →* t`, and
`d_out(s, u) + w(u, v) + d_in(t, v) ≤ α · d_D(s, t)`. -/
theorem localArcs_adj_iff [Finite V] {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t u v : V} :
    (localArcs D w α s t).Adj u v ↔
      D.Adj u v ∧ DigraphReachable D s u ∧ DigraphReachable D v t ∧
        dOut D w s u + w u v + dIn D w t v ≤ α * digraphDist D w s t := by
  constructor
  · rintro ⟨p, huv, he, hwt⟩
    obtain ⟨p₁, p₂, hsplit⟩ := split_arrowWalk_at_arrow w p (PLift.up huv) he
    refine ⟨huv, digraphReachable_iff_nonempty_arrowWalk.mpr ⟨p₁⟩,
      digraphReachable_iff_nonempty_arrowWalk.mpr ⟨p₂⟩, ?_⟩
    unfold dOut dIn
    linarith [digraphDist_le hw p₁, digraphDist_le hw p₂]
  · rintro ⟨huv, hr₁, hr₂, hle⟩
    obtain ⟨p₁, -, hp₁⟩ := exists_isPath_digraphWalkWeight_eq_digraphDist hw hr₁
    obtain ⟨p₂, -, hp₂⟩ := exists_isPath_digraphWalkWeight_eq_digraphDist hw hr₂
    let p : TauCeti.ArrowWalk D.AdjHom s t := (p₁.cons (PLift.up huv)).comp p₂
    refine ⟨p, huv, ?_, ?_⟩
    · dsimp only [p]
      rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons]
      simp
    · dsimp only [p]
      rw [digraphWalkWeight_comp, digraphWalkWeight_cons, hp₁, hp₂]
      exact hle

/-- Every shortest-path out-arborescence `T_out` rooted at `s` and shortest-path in-arborescence
`T_in` rooted at `t` computes exact membership in `V^{s,t}` (`main.tex:191`). -/
theorem mem_localVertices_iff_of_arborescences [Finite V] {D T_out T_in : Digraph V}
    {w : V → V → ℝ} (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t x : V}
    (hOut : T_out ≤ D) (hOutA : T_out.IsOutArborescence s)
    (hOutDist : ∀ y : V, digraphDist T_out w s y = dOut D w s y)
    (hIn : T_in ≤ D) (hInA : T_in.IsInArborescence t)
    (hInDist : ∀ y : V, digraphDist T_in w y t = dIn D w t y) :
    x ∈ localVertices D w α s t ↔
      digraphDist T_out w s x + digraphDist T_in w x t ≤ α * digraphDist D w s t := by
  have hrOut : DigraphReachable D s x := by
    have hrT : Relation.ReflTransGen T_out.Adj s x := by
      have hrev := hOutA.reachable x
      exact Relation.ReflTransGen.head_induction_on hrev Relation.ReflTransGen.refl
        fun h _ ih ↦ Relation.ReflTransGen.tail ih h
    exact DigraphReachable.mono hOut (digraphReachable_iff_reflTransGen.mpr hrT)
  have hrIn : DigraphReachable D x t :=
    DigraphReachable.mono hIn (digraphReachable_iff_reflTransGen.mpr (hInA.reachable x))
  rw [mem_localVertices_iff hw, hOutDist x, hInDist x]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hrOut, hrIn, h⟩⟩

/-- An arc `(s, t)` of `D` is *thick* (`main.tex:190`) if `|V^{s,t}| ≥ n^{1/2}`. -/
def IsThickArc (D : Digraph V) [Fintype V] (w : V → V → ℝ) (α : ℝ) (s t : V) : Prop :=
  D.Adj s t ∧ Real.sqrt (Fintype.card V : ℝ) ≤ ((localVertices D w α s t).ncard : ℝ)

/-- An arc `(s, t)` of `D` is *thin* (`main.tex:190`) if `|V^{s,t}| < n^{1/2}`. -/
def IsThinArc (D : Digraph V) [Fintype V] (w : V → V → ℝ) (α : ℝ) (s t : V) : Prop :=
  D.Adj s t ∧ ((localVertices D w α s t).ncard : ℝ) < Real.sqrt (Fintype.card V : ℝ)

/-- Every arc of `D` is either thin or thick (and never both). -/
theorem isThinArc_or_isThickArc [Fintype V] {D : Digraph V} {w : V → V → ℝ} {α : ℝ}
    {s t : V} (hst : D.Adj s t) :
    (IsThinArc D w α s t ∨ IsThickArc D w α s t) ∧
      ¬ (IsThinArc D w α s t ∧ IsThickArc D w α s t) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ not_lt_of_ge h2.2 h1.2⟩
  rcases lt_or_ge ((localVertices D w α s t).ncard : ℝ) (Real.sqrt (Fintype.card V : ℝ)) with
    hlt | hge
  · exact Or.inl ⟨hst, hlt⟩
  · exact Or.inr ⟨hst, hge⟩

end LocalGraph

/-! ### Settling, antispanners, ILP duality, and greedy minimization (`main.tex:149, 193-195`) -/

section Antispanners

variable {V : Type*}

/-- A subdigraph `R ≤ D` *settles* `(s, t)` (`main.tex:193`) if `s` reaches `t` in `R` with
`d_R(s, t) ≤ α · d_D(s, t)`. -/
def Settles (D : Digraph V) (w : V → V → ℝ) (α : ℝ) (R : Digraph V) (s t : V) : Prop :=
  R ≤ D ∧ DigraphReachable R s t ∧ digraphDist R w s t ≤ α * digraphDist D w s t

/-- Characterization of `Settles`. -/
theorem settles_iff {D R : Digraph V} {w : V → V → ℝ} {α : ℝ} {s t : V} :
    Settles D w α R s t ↔
      R ≤ D ∧ DigraphReachable R s t ∧ digraphDist R w s t ≤ α * digraphDist D w s t :=
  Iff.rfl

/-- Monotonicity of settling under adding arcs inside `D`. -/
theorem Settles.mono_graph {D R₁ R₂ : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t : V}
    (h : Settles D w α R₁ s t) (h12 : R₁ ≤ R₂) (h2D : R₂ ≤ D) :
    Settles D w α R₂ s t :=
  ⟨h2D, h.2.1.mono h12,
    (digraphDist_anti h12 (fun _ _ hab ↦ hw (h2D hab)) h.2.1).trans h.2.2⟩

/-- An *antispanner* for `(s, t)` (`main.tex:149`) is a subdigraph `A ≤ D` whose removal leaves
`(s, t)` unsettled in `D \ A` (i.e., `D \ A` contains no `s`-`t` walk of weight
`≤ α · d_D(s, t)`). -/
def IsAntispanner (D : Digraph V) (w : V → V → ℝ) (α : ℝ) (s t : V) (A : Digraph V) : Prop :=
  A ≤ D ∧ ¬ Settles D w α (D \ A) s t

/-- Characterization of `IsAntispanner`. -/
theorem isAntispanner_iff {D A : Digraph V} {w : V → V → ℝ} {α : ℝ} {s t : V} :
    IsAntispanner D w α s t A ↔ A ≤ D ∧ ¬ Settles D w α (D \ A) s t :=
  Iff.rfl

/-- A *minimal antispanner* for `(s, t)` (`main.tex:149`) is an antispanner `A` with no proper
subdigraph `A' < A` that is also an antispanner. -/
def IsMinimalAntispanner (D : Digraph V) (w : V → V → ℝ) (α : ℝ) (s t : V)
    (A : Digraph V) : Prop :=
  IsAntispanner D w α s t A ∧ ∀ A' : Digraph V, A' < A → ¬ IsAntispanner D w α s t A'

/-- Upward closure of antispanners: adding more arcs of `D` to an antispanner preserves the
antispanner property. -/
theorem IsAntispanner.mono {D A B : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t : V}
    (hA : IsAntispanner D w α s t A) (hAB : A ≤ B) (hBD : B ≤ D) :
    IsAntispanner D w α s t B := by
  refine ⟨hBD, fun hset ↦ hA.2 ?_⟩
  have hle : D \ B ≤ D \ A := fun _ _ h ↦ ⟨h.1, fun hA' ↦ h.2 (hAB hA')⟩
  exact hset.mono_graph hw hle sdiff_le

/-- Every antispanner on a finite digraph contains a minimal antispanner. -/
theorem exists_minimalAntispanner_le [Finite V] {D A : Digraph V} {w : V → V → ℝ}
    {α : ℝ} {s t : V} (hA : IsAntispanner D w α s t A) :
    ∃ A' : Digraph V, A' ≤ A ∧ IsMinimalAntispanner D w α s t A' := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let S : Finset (Digraph V) :=
    Finset.univ.filter fun B ↦ B ≤ A ∧ IsAntispanner D w α s t B
  have hne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hA⟩⟩
  obtain ⟨A', hA'mem, hA'min⟩ := Finset.exists_min_image S digraphSpannerSize hne
  obtain ⟨hA'le, hA'anti⟩ := (Finset.mem_filter.mp hA'mem).2
  refine ⟨A', hA'le, hA'anti, fun B hBlt hBanti ↦ ?_⟩
  have hBmem : B ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBlt.le.trans hA'le, hBanti⟩
  have hsz_le : digraphSpannerSize A' ≤ digraphSpannerSize B := hA'min B hBmem
  have hlt : digraphSpannerSize B < digraphSpannerSize A' := digraphSpannerSize_lt_of_lt hBlt
  omega

/-- **Antispanner duality (`main.tex:149`)**: a subdigraph `R ≤ D` settles `(s, t)` if and only if
`R` intersects every antispanner for `(s, t)`. -/
theorem settles_iff_hits_antispanners {D R : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t : V} (hRD : R ≤ D) :
    Settles D w α R s t ↔ ∀ A : Digraph V, IsAntispanner D w α s t A → R ⊓ A ≠ ⊥ := by
  constructor
  · intro hset A hA hbot
    have hRle : R ≤ D \ A := fun u v huv ↦ ⟨hRD huv, fun hAuv ↦ by
      have hinf : (R ⊓ A).Adj u v := ⟨huv, hAuv⟩
      rw [hbot] at hinf
      exact hinf⟩
    exact hA.2 (hset.mono_graph hw hRle sdiff_le)
  · intro hhit
    by_contra hnot
    have hA : IsAntispanner D w α s t (D \ R) := by
      refine ⟨sdiff_le, ?_⟩
      have heq : D \ (D \ R) = R := by
        ext u v
        simp only [Digraph.sdiff_adj]
        constructor
        · rintro ⟨hD, hnot⟩
          by_contra hR
          exact hnot ⟨hD, hR⟩
        · intro hR
          exact ⟨hRD hR, fun h ↦ h.2 hR⟩
      rwa [heq]
    have hne := hhit (D \ R) hA
    exact hne inf_sdiff_self_right

/-- **Minimal-antispanner duality (`main.tex:149`)**: on a finite digraph, `R ≤ D` settles
`(s, t)` if and only if `R` intersects every minimal antispanner for `(s, t)`. -/
theorem settles_iff_hits_minimalAntispanners [Finite V] {D R : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t : V} (hRD : R ≤ D) :
    Settles D w α R s t ↔ ∀ A : Digraph V, IsMinimalAntispanner D w α s t A → R ⊓ A ≠ ⊥ := by
  rw [settles_iff_hits_antispanners hw hRD]
  constructor
  · intro h A hA
    exact h A hA.1
  · intro h A hA
    obtain ⟨A', hA'le, hA'min⟩ := exists_minimalAntispanner_le hA
    intro hbot
    apply h A' hA'min
    exact le_antisymm (le_trans (inf_le_inf_left R hA'le) hbot.le) bot_le

/-- **ILP feasibility characterization via minimal antispanners (`main.tex:149`)**:
on a finite digraph with nonnegative arc weights and `0 ≤ α`, `R ≤ D` is a directed
multiplicative `α`-spanner of `D` if and only if for every arc `(s, t)` of `D`, `R` uses at
least one arc of every minimal antispanner for `(s, t)`. -/
theorem isDirectedMultSpanner_iff_hits_minimalAntispanners [Finite V] {D R : Digraph V}
    {w : V → V → ℝ} (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} (hα : 0 ≤ α)
    (hRD : R ≤ D) :
    IsDirectedMultSpanner D w α R ↔
      ∀ s t : V, D.Adj s t → ∀ A : Digraph V, IsMinimalAntispanner D w α s t A → R ⊓ A ≠ ⊥ := by
  rw [isDirectedMultSpanner_iff_forall_adj hw hα]
  constructor
  · rintro ⟨_, hadj⟩ s t hst A hA
    have hset : Settles D w α R s t := by
      have hspan := (isDirectedMultSpanner_iff_forall_adj hw hα).mpr ⟨hRD, hadj⟩
      obtain ⟨hrR, hdR⟩ := (isDirectedMultSpanner_iff.mp hspan).2 s t (digraphReachable_of_adj hst)
      exact ⟨hRD, hrR, hdR⟩
    exact (settles_iff_hits_minimalAntispanners hw hRD).mp hset A hA
  · intro hhit
    refine ⟨hRD, fun s t hst ↦ ?_⟩
    have hset : Settles D w α R s t :=
      (settles_iff_hits_minimalAntispanners hw hRD).mpr (hhit s t hst)
    exact ⟨hset.2.1,
      hset.2.2.trans (mul_le_mul_of_nonneg_left (digraphDist_adj_le hw hst) hα)⟩

/-- **Local-graph antispanner construction (`main.tex:195`)**:
if `R ≤ D` does not settle `(s, t)`, then `A = E^{s,t} \ R` is an antispanner for `(s, t)`
disjoint from `R`. -/
theorem isAntispanner_localArcs_sdiff [Finite V] {D R : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t : V}
    (hRD : R ≤ D) (hnot : ¬ Settles D w α R s t) :
    IsAntispanner D w α s t (localArcs D w α s t \ R) ∧
      R ⊓ (localArcs D w α s t \ R) = ⊥ := by
  refine ⟨⟨sdiff_le.trans (localArcs_le D w α s t), fun hset ↦ hnot ?_⟩, ?_⟩
  · have hwA : ∀ ⦃a b : V⦄, (D \ (localArcs D w α s t \ R)).Adj a b → 0 ≤ w a b :=
      fun _ _ hab ↦ hw hab.1
    obtain ⟨p, -, hpwt⟩ := exists_isPath_digraphWalkWeight_eq_digraphDist hwA hset.2.1
    have hpD_wt : digraphWalkWeight (D := D) w (liftArrowWalk sdiff_le p) ≤
        α * digraphDist D w s t := by
      rw [digraphWalkWeight_liftArrowWalk, hpwt]
      exact hset.2.2
    have hsubR : ∀ {x y : V} (q : TauCeti.ArrowWalk (D \ (localArcs D w α s t \ R)).AdjHom x y),
        (∀ a ∈ (liftArrowWalk sdiff_le q).arrows,
          (localArcs D w α s t).Adj a.1 a.2.1) →
        ∃ qR : TauCeti.ArrowWalk R.AdjHom x y,
          digraphWalkWeight w qR = digraphWalkWeight w q := by
      intro x y q
      induction q with
      | nil =>
        intro _
        exact ⟨TauCeti.ArrowWalk.nil x, by rw [digraphWalkWeight_nil, digraphWalkWeight_nil]⟩
      | @cons b c q' e ih =>
        intro hloc
        have hloc_last : (localArcs D w α s t).Adj b c := by
          have hmem : (⟨b, c, PLift.up e.down.1⟩ : Σ a b, D.AdjHom a b) ∈
              (liftArrowWalk sdiff_le (TauCeti.ArrowWalk.cons q' e)).arrows := by
            rw [liftArrowWalk_cons, TauCeti.ArrowWalk.arrows_cons]
            simp
          exact hloc _ hmem
        have hbcR : R.Adj b c := by
          by_contra hnotR
          exact e.down.2 ⟨hloc_last, hnotR⟩
        obtain ⟨qR', hqR'⟩ := ih fun a ha ↦ hloc a <| by
          rw [liftArrowWalk_cons, TauCeti.ArrowWalk.arrows_cons, List.mem_append]
          exact Or.inl ha
        refine ⟨qR'.cons (PLift.up hbcR), ?_⟩
        change digraphWalkWeight w (qR'.cons (PLift.up hbcR)) =
          digraphWalkWeight w (TauCeti.ArrowWalk.cons q' e)
        rw [digraphWalkWeight_cons, digraphWalkWeight_cons, hqR']
    have hall_loc : ∀ a ∈ (liftArrowWalk sdiff_le p).arrows,
        (localArcs D w α s t).Adj a.1 a.2.1 := by
      rintro ⟨u, v, e⟩ he
      exact ⟨liftArrowWalk sdiff_le p, e.down, he, hpD_wt⟩
    obtain ⟨pR, hpRwt⟩ := hsubR p hall_loc
    refine ⟨hRD, digraphReachable_iff_nonempty_arrowWalk.mpr ⟨pR⟩, ?_⟩
    calc digraphDist R w s t
        ≤ digraphWalkWeight w pR := digraphDist_le (fun _ _ h ↦ hw (hRD h)) pR
      _ = digraphWalkWeight w p := hpRwt
      _ = digraphDist (D \ (localArcs D w α s t \ R)) w s t := hpwt
      _ ≤ α * digraphDist D w s t := hset.2.2
  · exact inf_sdiff_self_right

/-- The single-arc digraph containing only the directed arc `(u, v)`. -/
def singleArc (u v : V) : Digraph V where
  Adj a b := a = u ∧ b = v

/-- Adjacency characterization of `singleArc`. -/
theorem singleArc_adj {u v a b : V} : (singleArc u v).Adj a b ↔ a = u ∧ b = v :=
  Iff.rfl

/-- **Single-arc deletion criterion for minimal antispanners (`main.tex:195`)**:
an antispanner `A` is minimal if and only if removing any single arc `(u, v)` of `A` destroys
the antispanner property. -/
theorem isMinimalAntispanner_iff_forall_erase {D A : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t : V} :
    IsMinimalAntispanner D w α s t A ↔
      IsAntispanner D w α s t A ∧
        ∀ u v : V, A.Adj u v → ¬ IsAntispanner D w α s t (A \ singleArc u v) := by
  constructor
  · rintro ⟨hA, hmin⟩
    refine ⟨hA, fun u v huv ↦ hmin (A \ singleArc u v) ?_⟩
    refine lt_of_le_of_ne sdiff_le fun heq ↦ ?_
    have hmem : (A \ singleArc u v).Adj u v := heq.symm ▸ huv
    exact hmem.2 ⟨rfl, rfl⟩
  · rintro ⟨hA, herase⟩
    refine ⟨hA, fun A' hA'lt hA' ↦ ?_⟩
    have hne : A' ≠ A := hA'lt.ne
    have ⟨u, v, huvA, huvA'⟩ : ∃ u v : V, A.Adj u v ∧ ¬ A'.Adj u v := by
      by_contra hall
      push Not at hall
      apply hne
      exact le_antisymm hA'lt.le fun x y hxy ↦ hall x y hxy
    have hle : A' ≤ A \ singleArc u v := fun x y hxy ↦
      ⟨hA'lt.le hxy, fun ⟨hx, hy⟩ ↦ huvA' (hx ▸ hy ▸ hxy)⟩
    exact herase u v huvA (hA'.mono hw hle (sdiff_le.trans hA.1))

/-- Greedy antispanner minimization (`main.tex:195`): iteratively scans candidate arcs in `arcs`,
removing an arc `(u, v)` from `A` whenever `A \ {(u, v)}` remains an antispanner for `(s, t)`. -/
noncomputable def greedyMinimizeList (D : Digraph V) (w : V → V → ℝ) (α : ℝ) (s t : V) :
    List (V × V) → Digraph V → Digraph V
  | [], A => A
  | (u, v) :: rest, A =>
    let A₁ := @ite _ (IsAntispanner D w α s t (A \ singleArc u v))
      (Classical.propDecidable _) (A \ singleArc u v) A
    greedyMinimizeList D w α s t rest A₁

private lemma greedyMinimizeList_spec {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t : V} :
    ∀ (arcs : List (V × V)) (A : Digraph V),
      IsAntispanner D w α s t A →
      let A' := greedyMinimizeList D w α s t arcs A
      A' ≤ A ∧ IsAntispanner D w α s t A' ∧
        ∀ e ∈ arcs, A'.Adj e.1 e.2 → ¬ IsAntispanner D w α s t (A' \ singleArc e.1 e.2)
  | [], A, hA => ⟨le_rfl, hA, fun _ he ↦ by simp at he⟩
  | (u, v) :: rest, A, hA => by
    dsimp only [greedyMinimizeList]
    split_ifs with hdrop
    · obtain ⟨hle, hanti, hrest⟩ :=
        greedyMinimizeList_spec hw rest (A \ singleArc u v) hdrop
      refine ⟨hle.trans sdiff_le, hanti, fun e he hadj ↦ ?_⟩
      rw [List.mem_cons] at he
      rcases he with rfl | he'
      · exact absurd (hle hadj).2 (not_not.mpr ⟨rfl, rfl⟩)
      · exact hrest e he' hadj
    · obtain ⟨hle, hanti, hrest⟩ := greedyMinimizeList_spec hw rest A hA
      refine ⟨hle, hanti, fun e he hadj ↦ ?_⟩
      rw [List.mem_cons] at he
      rcases he with rfl | he'
      · intro hsub
        have hsub_le : greedyMinimizeList D w α s t rest A \ singleArc u v ≤ A \ singleArc u v :=
          fun a b h ↦ ⟨hle h.1, h.2⟩
        exact hdrop (hsub.mono hw hsub_le (sdiff_le.trans hA.1))
      · exact hrest e he' hadj

/-- **Correctness of greedy antispanner minimization (`main.tex:195`)**:
starting from any antispanner `A` and any list `arcs` containing all arcs of `A`, greedily
removing arcs while `(s, t)` remains unsettled produces a minimal antispanner `A' ≤ A`. -/
theorem isMinimalAntispanner_greedyMinimize {D A : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} {s t : V}
    (hA : IsAntispanner D w α s t A) {arcs : List (V × V)}
    (harcs : ∀ u v : V, A.Adj u v → (u, v) ∈ arcs) :
    let A' := greedyMinimizeList D w α s t arcs A
    A' ≤ A ∧ IsMinimalAntispanner D w α s t A' := by
  obtain ⟨hle, hanti, hcheck⟩ := greedyMinimizeList_spec hw arcs A hA
  refine ⟨hle, (isMinimalAntispanner_iff_forall_erase hw).mpr ⟨hanti, fun u v huv ↦ ?_⟩⟩
  exact hcheck (u, v) (harcs u v (hle huv)) huv

end Antispanners

/-! ### Formalization-note counterexamples (`main.tex:190-191, 195`) -/

section LocalGraphCounterexamples

/-- **Walk vs. simple-path counterexample for `V^{s,t}` (`main.tex:190-191`)**:
there exists a positive-weighted `4`-vertex digraph `D` (`0 → 1`, `1 → 2`, `1 → 3`, `3 → 1`,
unit weights) and stretch `α = 3` where `d_out(0, 3) + d_in(2, 3) = 4 ≤ 3 · d_D(0, 2) = 6`
(so `3 ∈ localVertices D w 3 0 2`), yet no *simple* directed path (`p.IsPath`) from `0` to `2`
contains vertex `3`. -/
theorem exists_simplePath_vs_walk_localVertices_counterexample :
    ∃ (D : Digraph (Fin 4)) (w : Fin 4 → Fin 4 → ℝ),
      (∀ a b, D.Adj a b → 0 < w a b) ∧
      (3 : Fin 4) ∈ localVertices D w 3 0 2 ∧
      ¬ ∃ p : TauCeti.ArrowWalk D.AdjHom 0 2, p.IsPath ∧ (3 : Fin 4) ∈ p.vertices := by
  let D : Digraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) }
  let w : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  have hw_pos : ∀ a b, D.Adj a b → 0 < w a b := fun _ _ _ ↦ by norm_num [w]
  have hw_nn : ∀ ⦃a b⦄, D.Adj a b → 0 ≤ w a b := fun _ _ _ ↦ zero_le_one
  have h01 : D.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : D.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h13 : D.Adj 1 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h31 : D.Adj 3 1 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hd02 : 2 ≤ digraphDist D w 0 2 := by
    have hreach : DigraphReachable D 0 2 :=
      (digraphReachable_of_adj h01).trans (digraphReachable_of_adj h12)
    obtain ⟨p, -, hp⟩ := exists_isPath_digraphWalkWeight_eq_digraphDist hw_nn hreach
    rw [← hp]
    cases p with
    | @cons b _ q e =>
      have hb : b = 1 := by
        rcases e.down with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h (by decide)
        · rfl
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      subst hb
      cases q with
      | @cons a _ q' e' =>
        rw [digraphWalkWeight_cons, digraphWalkWeight_cons]
        have hnn := digraphWalkWeight_nonneg hw_nn q'
        linarith [show w a 1 = 1 from rfl, show w 1 2 = 1 from rfl]
  have hwalk : (3 : Fin 4) ∈ localVertices D w 3 0 2 := by
    let p : TauCeti.ArrowWalk D.AdjHom 0 2 :=
      ((((TauCeti.ArrowWalk.nil 0).cons (PLift.up h01)).cons (PLift.up h13)).cons
        (PLift.up h31)).cons (PLift.up h12)
    refine ⟨p, ?_, ?_⟩
    · simp [p]
    · have hwt : digraphWalkWeight w p = 4 := by
        simp only [p, digraphWalkWeight_cons, digraphWalkWeight_nil, w]
        norm_num
      linarith
  refine ⟨D, w, hw_pos, hwalk, ?_⟩
  rintro ⟨p, hpath, h3mem⟩
  have hpre_post : ∀ {s t : Fin 4} (q : TauCeti.ArrowWalk D.AdjHom s t),
      s ≠ 3 → t ≠ 3 → (3 : Fin 4) ∈ q.vertices → 2 ≤ q.vertices.count 1 := by
    intro s t q hs ht h3
    induction q with
    | nil =>
      rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at h3
      exact absurd h3.symm hs
    | @cons b c q' e ih =>
      change (3 : Fin 4) ∈ (TauCeti.ArrowWalk.cons q' e).vertices at h3
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at h3
      rcases h3 with h3q' | h3c
      · by_cases hb3 : b = 3
        · subst hb3
          have hc1 : c = 1 := by
            rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · rfl
          subst hc1
          have h1q' : (1 : Fin 4) ∈ TauCeti.ArrowWalk.vertices q' := by
            cases q' with
            | nil => exact absurd rfl hs
            | @cons a _ q'' e'' =>
              have ha1 : a = 1 := by
                rcases e''.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
                · exact absurd h (by decide)
                · exact absurd h (by decide)
                · rfl
                · exact absurd h (by decide)
              subst ha1
              change (1 : Fin 4) ∈ (TauCeti.ArrowWalk.cons q'' e'').vertices
              exact TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows
                (TauCeti.ArrowWalk.cons q'' e'') (e := e'')
                (by rw [TauCeti.ArrowWalk.arrows_cons]; simp)
          change 2 ≤ (TauCeti.ArrowWalk.cons q' e).vertices.count 1
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.count_append,
            List.count_singleton_self]
          have hpos : 1 ≤ (TauCeti.ArrowWalk.vertices q').count 1 := List.count_pos_iff.mpr h1q'
          omega
        · have h2 := ih hb3 h3q'
          change 2 ≤ (TauCeti.ArrowWalk.cons q' e).vertices.count 1
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.count_append]
          omega
      · exact absurd h3c.symm ht
  have hcnt : 2 ≤ p.vertices.count 1 := hpre_post p (by decide) (by decide) h3mem
  have hle1 : p.vertices.count 1 ≤ 1 :=
    List.nodup_iff_count_le_one.mp (TauCeti.ArrowWalk.isPath_def p |>.mp hpath) 1
  omega

/-- **Vertex-induced vs. walk-arc counterexample for `E^{s,t}` (`main.tex:190, 195`)**:
there exists a positive-weighted `4`-vertex digraph `D` (`0 → 1`, `1 → 3`, `0 → 2`, `2 → 3` of
weight `1`, plus `1 → 2` of weight `10`) and stretch `α = 2` where both `1, 2 ∈ V^{0,3}` and
`D.Adj 1 2` (so `(1, 2)` lies in the vertex-induced subgraph on `V^{0,3}`), yet
`d_out(0, 1) + w(1, 2) + d_in(3, 2) = 12 > 2 · d_D(0, 3) = 4` (so `(1, 2) ∉ E^{0,3}`). -/
theorem exists_induced_vs_walkArc_localArcs_counterexample :
    ∃ (D : Digraph (Fin 4)) (w : Fin 4 → Fin 4 → ℝ),
      (∀ a b, D.Adj a b → 0 < w a b) ∧
      D.Adj 1 2 ∧
      (1 : Fin 4) ∈ localVertices D w 2 0 3 ∧
      (2 : Fin 4) ∈ localVertices D w 2 0 3 ∧
      ¬ (localArcs D w 2 0 3).Adj 1 2 := by
  let D : Digraph (Fin 4) :=
    { Adj := fun a b ↦
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
        (a = 1 ∧ b = 2) }
  let w : Fin 4 → Fin 4 → ℝ := fun a b ↦ if a = 1 ∧ b = 2 then 10 else 1
  have hw_pos : ∀ a b, D.Adj a b → 0 < w a b := fun a b _ ↦ by
    dsimp only [w]; split_ifs <;> norm_num
  have hw_nn : ∀ ⦃a b⦄, D.Adj a b → 0 ≤ w a b := fun a b h ↦ (hw_pos a b h).le
  have h01 : D.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h13 : D.Adj 1 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : D.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : D.Adj 2 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h12 : D.Adj 1 2 := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hd03_le : digraphDist D w 0 3 ≤ 2 := by
    let p : TauCeti.ArrowWalk D.AdjHom 0 3 :=
      ((TauCeti.ArrowWalk.nil 0).cons (PLift.up h01)).cons (PLift.up h13)
    refine (digraphDist_le hw_nn p).trans_eq ?_
    simp only [p, digraphWalkWeight_cons, digraphWalkWeight_nil, w]
    norm_num
  have hd03_ge : 2 ≤ digraphDist D w 0 3 := by
    have hreach : DigraphReachable D 0 3 :=
      (digraphReachable_of_adj h01).trans (digraphReachable_of_adj h13)
    obtain ⟨p, -, hp⟩ := exists_isPath_digraphWalkWeight_eq_digraphDist hw_nn hreach
    rw [← hp]
    cases p with
    | @cons b _ q e =>
      have hb : b = 1 ∨ b = 2 := by
        rcases e.down with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
        · exact absurd h (by decide)
        · exact Or.inl rfl
        · exact absurd h (by decide)
        · exact Or.inr rfl
        · exact absurd h (by decide)
      cases q with
      | nil =>
        rcases hb with h | h <;> exact absurd h (by decide)
      | @cons a _ q' e' =>
        rw [digraphWalkWeight_cons, digraphWalkWeight_cons]
        have hnn := digraphWalkWeight_nonneg hw_nn q'
        have hw1 : 1 ≤ w a b := by dsimp only [w]; split_ifs <;> norm_num
        have hw2 : 1 ≤ w b 3 := by dsimp only [w]; split_ifs <;> norm_num
        linarith
  have hd03_eq : digraphDist D w 0 3 = 2 := le_antisymm hd03_le hd03_ge
  refine ⟨D, w, hw_pos, h12, ?_, ?_, ?_⟩
  · let p : TauCeti.ArrowWalk D.AdjHom 0 3 :=
      ((TauCeti.ArrowWalk.nil 0).cons (PLift.up h01)).cons (PLift.up h13)
    refine ⟨p, ?_, ?_⟩
    · simp [p]
    · rw [hd03_eq]
      simp only [p, digraphWalkWeight_cons, digraphWalkWeight_nil, w]
      norm_num
  · let p : TauCeti.ArrowWalk D.AdjHom 0 3 :=
      ((TauCeti.ArrowWalk.nil 0).cons (PLift.up h02)).cons (PLift.up h23)
    refine ⟨p, ?_, ?_⟩
    · simp [p]
    · rw [hd03_eq]
      simp only [p, digraphWalkWeight_cons, digraphWalkWeight_nil, w]
      norm_num
  · intro hloc
    rw [localArcs_adj_iff hw_nn] at hloc
    have hnn1 : 0 ≤ dOut D w 0 1 := digraphDist_nonneg hw_nn 0 1
    have hnn2 : 0 ≤ dIn D w 3 2 := digraphDist_nonneg hw_nn 2 3
    have hw12 : w 1 2 = 10 := by simp [w]
    linarith [hloc.2.2.2]

end LocalGraphCounterexamples

end Papers.arxiv_2107_02018
