module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelly Guest, Andrew Johnson, Peter Johnson,
   William Jones, Yuki Takahashi, Zhichun (Joy) Zhang, "Graphs with prescribed radius, diameter,
   and center", arXiv:2111.00415 (v1), https://arxiv.org/abs/2111.00415. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Dist
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Central-Vertex Replacement, Concrete Base Families, and Disjoint Path Attachment

This module formalizes under standard Lean axioms the general central-vertex replacement
construction, the concrete single-center graph families for diameters $2r$ and $2r - 1$, and the
self-centered disjoint path attachment strategy from Sections 1, 2.3, and 2.4 of Guest, Johnson,
Johnson, Jones, Takahashi, and Zhang (`arXiv:2111.00415v1`).

## Main declarations

* Central-vertex replacement: `replaceVertexWith`, `replaceVertexWithInrEmb`,
  `connected_replaceVertexWith`, `dist_replaceVertexWith_inl_inl`, `dist_replaceVertexWith_inl_inr`,
  `replaceVertexWithCenterIso`, `prop_one_replaceVertexWith`,
  `replaceVertexWith_rad_one_counterexample`.
* Concrete single-center base families: `pathMidVertex`, `pathGraph_odd_center_spec`,
  `hedetniemiGraph`, `hedetniemiGraph_spec`, `fig2BaseGraph`, `card_fig2BaseGraph_two`,
  `fig2BaseGraph_spec`, `exists_fig2_center_iso`, `fig3BranchLen`, `fig3BaseGraph`,
  `card_fig3BaseGraph_two`, `fig3BaseGraph_spec`, `isEmpty_fig3BaseGraph_iso_pathGraph`,
  `exists_fig3_center_iso`, `isEmpty_fig3_replace_iso_hedetniemi`.
* Disjoint path attachment on self-centered graphs: `attachDisjointPaths`,
  `attachDisjointPathsOneIso`, `connected_attachDisjointPaths`, `dist_attachDisjointPaths_same`,
  `dist_attachDisjointPaths_of_ne`, `attachDisjointPathsCenterIso`, `prop_two_attachDisjointPaths`,
  `prop_two_attachDisjointPaths_of_pos`, `prop_two_counterexample_unit_two`,
  `cor_one_attachDisjointPaths`.

## Source correspondence

Corresponds to `GraphsPrescribed.tex` (`arXiv:2111.00415v1`):
* Section 1, Figure 1 (lines 98--112): `pathGraph_odd_center_spec`, `hedetniemiGraph`,
  `hedetniemiGraph_spec`.
* Section 2.3, Proposition 1 and line 130 remark (lines 126--133): `replaceVertexWith`,
  `prop_one_replaceVertexWith`, `replaceVertexWithCenterIso`,
  `replaceVertexWith_rad_one_counterexample`.
* Section 2.3, Figure 2 (lines 134--142): `fig2BaseGraph`, `card_fig2BaseGraph_two`,
  `fig2BaseGraph_spec`, `exists_fig2_center_iso`.
* Section 2.3, Figure 3 (lines 144--157): `fig3BranchLen`, `fig3BaseGraph`,
  `card_fig3BaseGraph_two`, `fig3BaseGraph_spec`, `isEmpty_fig3BaseGraph_iso_pathGraph`,
  `exists_fig3_center_iso`, `isEmpty_fig3_replace_iso_hedetniemi`.
* Section 2.4, Proposition 2 and Corollary 1 (lines 169--182): `attachDisjointPaths`,
  `attachDisjointPathsOneIso`, `prop_two_attachDisjointPaths`, `cor_one_attachDisjointPaths`,
  `prop_two_counterexample_unit_two`.

## Formalization Notes

In `arXiv:2111.00415v1`, Section 2.4, Proposition 2 (lines 173--175) states that if $H$ is
connected with $\mathrm{rad}(H) = \mathrm{diam}(H) = z$ and $G$ is formed by attaching
vertex-disjoint paths $P_t$ to the vertices of $H$, then $\mathrm{rad}(G) = z + t - 1$,
$\mathrm{diam}(G) = 2(t - 1) + z$, and $C(G) \cong H$; Corollary 1 (lines 179--181) specializes to
$t = r - z + 1$ for $r \ge z$ and $d = 2r - z$. When $H \cong K_1$, one has $z = 0$, and for
$t \ge 2$ the resulting graph is $P_t$; in particular, for $t = 2$ (and $r = 1, d = 2$ in
Corollary 1), $G \cong P_2$ has $\mathrm{diam}(G) = 1 \neq 2$ and $C(G) \cong P_2 \not\cong K_1$
(`prop_two_counterexample_unit_two`). Including `1 ≤ z ∨ t = 1` in `prop_two_attachDisjointPaths`
and `1 ≤ z ∨ r = z` in `cor_one_attachDisjointPaths` makes both statements exact across all finite
connected graphs.
-/

@[expose] public section

namespace Papers.arxiv_2111_00415

/-! ### Metric potential helpers -/

private theorem le_walk_length_of_adj_step {V : Type*} {G : SimpleGraph V} (f : V → ℕ) {b : V}
    (hb : f b = 0) (hstep : ∀ {u v : V}, G.Adj u v → f u ≤ f v + 1) :
    ∀ {a : V} (p : G.Walk a b), f a ≤ p.length
  | _, .nil => by simp [hb]
  | _, .cons hadj q => by
    rw [SimpleGraph.Walk.length_cons]
    exact (hstep hadj).trans (Nat.add_le_add_right (le_walk_length_of_adj_step f hb hstep q) 1)
private theorem le_dist_of_adj_step {V : Type*} {G : SimpleGraph V} (f : V → ℕ) {b : V}
    (hb : f b = 0) (hstep : ∀ {u v : V}, G.Adj u v → f u ≤ f v + 1)
    {a : V} (hr : G.Reachable a b) : f a ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact hp ▸ le_walk_length_of_adj_step f hb hstep p
private theorem dist_adj_step_le {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (hadj : G.Adj u v) (w : V) : G.dist u w ≤ G.dist v w + 1 := by
  have he : G.edist u w ≤ (G.dist v w + 1 : ℕ) := by
    calc G.edist u w ≤ G.edist u v + G.edist v w := SimpleGraph.edist_triangle
      _ = 1 + (G.dist v w : ℕ∞) := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj, (hG v w).coe_dist_eq_edist]
      _ = (G.dist v w + 1 : ℕ) := by push_cast; rw [add_comm]
  exact ENat.toNat_le_of_le_natCast he
private theorem natCard_one_lt_iff_nontrivial {V : Type*} [Finite V] :
    1 < Nat.card V ↔ Nontrivial V := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial
private theorem card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α :=
  Fintype.card_option (α := {x : α // x ≠ a}) ▸ Fintype.card_congr
    { toFun := fun o ↦ match o with | none => a | some x => x.1
      invFun := fun x ↦ if hx : x = a then none else some ⟨x, hx⟩
      left_inv := by
        rintro (_ | ⟨x, hx⟩)
        · simp
        · simp [hx]
      right_inv := fun x ↦ by by_cases hx : x = a <;> simp [hx] }
private def equivOfEqUniv {α : Type*} {s : Set α} (hs : s = Set.univ) : α ≃ s where
  toFun x := ⟨x, hs.symm ▸ Set.mem_univ x⟩
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Central-vertex replacement -/

/-- The simple graph obtained from `X` by replacing a distinguished vertex `h : V` with `H` on `W`,
retaining all edges away from `h`, all edges of `H`, and joining `H` to every `X`-neighbor of `h`.
-/
def replaceVertexWith {V W : Type*} (X : SimpleGraph V) (h : V) (H : SimpleGraph W) :
    SimpleGraph ({x : V // x ≠ h} ⊕ W) where
  Adj
    | .inl x, .inl y => X.Adj x.1 y.1
    | .inr u, .inr v => H.Adj u v
    | .inl x, .inr _ => X.Adj x.1 h
    | .inr _, .inl x => X.Adj h x.1
  symm := by exact ⟨fun a b hab ↦ by cases a <;> cases b <;> exact hab.symm⟩
  loopless := by
    refine ⟨fun a ha ↦ ?_⟩
    cases a with | inl x => exact X.loopless.irrefl x.1 ha | inr u => exact H.loopless.irrefl u ha
/-- Definitional unfolding of `replaceVertexWith`. -/
theorem replaceVertexWith_def {V W : Type*} (X : SimpleGraph V) (h : V) (H : SimpleGraph W) :
    replaceVertexWith X h H =
      { Adj := fun a b ↦ match a, b with
          | .inl x, .inl y => X.Adj x.1 y.1 | .inr u, .inr v => H.Adj u v
          | .inl x, .inr _ => X.Adj x.1 h | .inr _, .inl x => X.Adj h x.1
        symm := (replaceVertexWith X h H).symm
        loopless := (replaceVertexWith X h H).loopless } := rfl
/-- Two retained `X`-vertices are adjacent in `replaceVertexWith X h H` iff adjacent in `X`. -/
@[simp, grind =] theorem replaceVertexWith_adj_inl_inl {V W : Type*} {X : SimpleGraph V} {h : V}
    {H : SimpleGraph W} {x y : {x : V // x ≠ h}} :
    (replaceVertexWith X h H).Adj (.inl x) (.inl y) ↔ X.Adj x.1 y.1 := Iff.rfl
/-- Two replacement vertices in `W` are adjacent iff adjacent in `H`. -/
@[simp, grind =] theorem replaceVertexWith_adj_inr_inr {V W : Type*} {X : SimpleGraph V} {h : V}
    {H : SimpleGraph W} {u v : W} :
    (replaceVertexWith X h H).Adj (.inr u) (.inr v) ↔ H.Adj u v := Iff.rfl
/-- A retained vertex `x` and a replacement vertex `u` are adjacent iff `X.Adj x.1 h`. -/
@[simp, grind =] theorem replaceVertexWith_adj_inl_inr {V W : Type*} {X : SimpleGraph V} {h : V}
    {H : SimpleGraph W} {x : {x : V // x ≠ h}} {u : W} :
    (replaceVertexWith X h H).Adj (.inl x) (.inr u) ↔ X.Adj x.1 h := Iff.rfl
/-- A replacement vertex `u` and a retained vertex `x` are adjacent iff `X.Adj h x.1`. -/
@[simp, grind =] theorem replaceVertexWith_adj_inr_inl {V W : Type*} {X : SimpleGraph V} {h : V}
    {H : SimpleGraph W} {u : W} {x : {x : V // x ≠ h}} :
    (replaceVertexWith X h H).Adj (.inr u) (.inl x) ↔ X.Adj h x.1 := Iff.rfl
/-- Decidable adjacency for `replaceVertexWith X h H` from decidable adjacency on `X` and `H`. -/
instance instDecidableRelReplaceVertexWithAdj {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel H.Adj] :
    DecidableRel (replaceVertexWith X h H).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (X.Adj x.1 y.1))
  | .inr u, .inr v => inferInstanceAs (Decidable (H.Adj u v))
  | .inl x, .inr _ => inferInstanceAs (Decidable (X.Adj x.1 h))
  | .inr _, .inl x => inferInstanceAs (Decidable (X.Adj h x.1))
/-- Canonical induced-subgraph embedding of `H` into `replaceVertexWith X h H` via `Sum.inr`. -/
def replaceVertexWithInrEmb {V W : Type*} (X : SimpleGraph V) (h : V) (H : SimpleGraph W) :
    H ↪g replaceVertexWith X h H where
  toFun := Sum.inr
  inj' := by exact Sum.inr_injective
  map_rel_iff' := by exact Iff.rfl
/-- Evaluation of `replaceVertexWithInrEmb` on a vertex of `H`. -/
@[simp, grind =] theorem replaceVertexWithInrEmb_apply {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) (u : W) : replaceVertexWithInrEmb X h H u = .inr u := rfl

private noncomputable def replaceLiftHom {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) (w₀ : W) : X →g replaceVertexWith X h H where
  toFun v := by classical exact if hv : v = h then .inr w₀ else .inl ⟨v, hv⟩
  map_rel' {a b} hab := by
    classical split_ifs with ha hb hb
    · exact (X.ne_of_adj hab (ha.trans hb.symm)).elim
    · subst ha; exact hab
    · subst hb; exact hab
    · exact hab
private theorem replaceLiftHom_ne {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) (w₀ : W) (x : {x : V // x ≠ h}) :
    replaceLiftHom X h H w₀ x.1 = .inl x := by classical simp [replaceLiftHom, x.2]
private theorem replaceLiftHom_eq {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) (w₀ : W) : replaceLiftHom X h H w₀ h = .inr w₀ := by
  classical simp [replaceLiftHom]
private def replaceProj {V W : Type*} {h : V} : {x : V // x ≠ h} ⊕ W → V
  | .inl x => x.1 | .inr _ => h
private theorem edist_replaceProj_le {V W : Type*} {X : SimpleGraph V} {h : V}
    {H : SimpleGraph W} (a b : {x : V // x ≠ h} ⊕ W) :
    X.edist (replaceProj a) (replaceProj b) ≤ (replaceVertexWith X h H).edist a b := by
  refine le_iInf fun p ↦ ?_; induction p with
  | nil => simp
  | @cons u v _ hadj _ ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    have huv : X.edist (replaceProj u) (replaceProj v) ≤ 1 := by
      cases u <;> cases v
      · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl hadj)
      · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl hadj)
      · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl hadj)
      · simp [replaceProj]
    exact SimpleGraph.edist_triangle.trans (add_le_add huv ih)

/-- Extended distance between two retained `X`-vertices in `replaceVertexWith X h H`. -/
@[simp] theorem edist_replaceVertexWith_inl_inl {V W : Type*} [Nonempty W] (X : SimpleGraph V)
    (h : V) (H : SimpleGraph W) (x y : {x : V // x ≠ h}) :
    (replaceVertexWith X h H).edist (.inl x) (.inl y) = X.edist x.1 y.1 := by
  refine le_antisymm ?_ (edist_replaceProj_le (.inl x) (.inl y))
  have hle := (replaceLiftHom X h H (Classical.arbitrary W)).edist_le x.1 y.1
  rwa [replaceLiftHom_ne, replaceLiftHom_ne] at hle
/-- Natural-number distance between two retained `X`-vertices in `replaceVertexWith X h H`. -/
@[simp] theorem dist_replaceVertexWith_inl_inl {V W : Type*} [Nonempty W] (X : SimpleGraph V)
    (h : V) (H : SimpleGraph W) (x y : {x : V // x ≠ h}) :
    (replaceVertexWith X h H).dist (.inl x) (.inl y) = X.dist x.1 y.1 := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_replaceVertexWith_inl_inl]
/-- Extended distance from a retained vertex `.inl x` to any replacement vertex `.inr w`. -/
@[simp] theorem edist_replaceVertexWith_inl_inr {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) (x : {x : V // x ≠ h}) (w : W) :
    (replaceVertexWith X h H).edist (.inl x) (.inr w) = X.edist x.1 h := by
  refine le_antisymm ?_ (edist_replaceProj_le (.inl x) (.inr w))
  have hle := (replaceLiftHom X h H w).edist_le x.1 h
  rwa [replaceLiftHom_ne, replaceLiftHom_eq] at hle
/-- Extended distance from any replacement vertex `.inr w` to a retained vertex `.inl x`. -/
@[simp] theorem edist_replaceVertexWith_inr_inl {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) (w : W) (x : {x : V // x ≠ h}) :
    (replaceVertexWith X h H).edist (.inr w) (.inl x) = X.edist h x.1 := by
  rw [SimpleGraph.edist_comm, edist_replaceVertexWith_inl_inr, SimpleGraph.edist_comm]
/-- Natural-number distance from a retained vertex `.inl x` to any replacement vertex `.inr w`. -/
@[simp] theorem dist_replaceVertexWith_inl_inr {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) (x : {x : V // x ≠ h}) (w : W) :
    (replaceVertexWith X h H).dist (.inl x) (.inr w) = X.dist x.1 h := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_replaceVertexWith_inl_inr]
/-- Natural-number distance from any replacement vertex `.inr w` to a retained vertex `.inl x`. -/
@[simp] theorem dist_replaceVertexWith_inr_inl {V W : Type*} (X : SimpleGraph V) (h : V)
    (H : SimpleGraph W) (w : W) (x : {x : V // x ≠ h}) :
    (replaceVertexWith X h H).dist (.inr w) (.inl x) = X.dist h x.1 := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_replaceVertexWith_inr_inl]

private theorem exists_adj_ne_of_connected_nontrivial {V : Type*} [Nontrivial V]
    {X : SimpleGraph V} (hconn : X.Connected) (h : V) : ∃ x : {x : V // x ≠ h}, X.Adj h x.1 := by
  obtain ⟨v, hv⟩ := exists_ne h; obtain ⟨p, -⟩ := (hconn h v).exists_walk_length_eq_dist
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ y _ hadj _ => exact ⟨⟨y, (X.ne_of_adj hadj).symm⟩, hadj⟩

/-- Replacement vertices in `replaceVertexWith X h H` have `edist ≤ 2` when `X` is connected. -/
theorem edist_replaceVertexWith_inr_inr_le_two {V W : Type*} [Nontrivial V]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (H : SimpleGraph W) (w₁ w₂ : W) :
    (replaceVertexWith X h H).edist (.inr w₁) (.inr w₂) ≤ 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_adj_ne_of_connected_nontrivial hconn h
  have h1 : (replaceVertexWith X h H).Adj (.inr w₁) (.inl x₀) := hx₀
  have h2 : (replaceVertexWith X h H).Adj (.inl x₀) (.inr w₂) := hx₀.symm
  exact (SimpleGraph.edist_le (.cons h1 (.cons h2 .nil))).trans_eq (by simp)
/-- Connectivity of `replaceVertexWith X h H` for connected nontrivial `X` and nonempty `W`. -/
theorem connected_replaceVertexWith {V W : Type*} [Nontrivial V] [Nonempty W]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (H : SimpleGraph W) :
    (replaceVertexWith X h H).Connected := by
  let w₀ : W := Classical.arbitrary W
  have : Nonempty ({x : V // x ≠ h} ⊕ W) := ⟨.inr w₀⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨.inr w₀, fun a ↦ ?_⟩
  rw [← SimpleGraph.edist_ne_top_iff_reachable]
  cases a with
  | inl x => rw [edist_replaceVertexWith_inr_inl]; exact hconn.edist_ne_top h x.1
  | inr w =>
    exact ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤)
      (edist_replaceVertexWith_inr_inr_le_two hconn H w₀ w)
/-- Every retained vertex `.inl x` in `replaceVertexWith X h H` has eccentricity `X.eccent x.1`. -/
@[simp] theorem eccent_replaceVertexWith_inl {V W : Type*} [Nonempty W] (X : SimpleGraph V)
    (h : V) (H : SimpleGraph W) (x : {x : V // x ≠ h}) :
    (replaceVertexWith X h H).eccent (.inl x) = X.eccent x.1 := by
  let w₀ : W := Classical.arbitrary W
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) (iSup_le fun v ↦ ?_)
  · rintro (y | w)
    · rw [edist_replaceVertexWith_inl_inl]; exact X.edist_le_eccent
    · rw [edist_replaceVertexWith_inl_inr]; exact X.edist_le_eccent
  · by_cases hv : v = h
    · subst hv; exact edist_replaceVertexWith_inl_inr X v H x w₀ ▸
        (replaceVertexWith X v H).edist_le_eccent
    · exact edist_replaceVertexWith_inl_inl X h H x ⟨v, hv⟩ ▸
        (replaceVertexWith X h H).edist_le_eccent
/-- When `X` is connected and `2 ≤ X.eccent h`, every `.inr w` has eccentricity `X.eccent h`. -/
theorem eccent_replaceVertexWith_inr {V W : Type*} [Nontrivial V]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (hecc : (2 : ℕ∞) ≤ X.eccent h)
    (H : SimpleGraph W) (w : W) : (replaceVertexWith X h H).eccent (.inr w) = X.eccent h := by
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) (iSup_le fun v ↦ ?_)
  · rintro (y | w')
    · rw [edist_replaceVertexWith_inr_inl]; exact X.edist_le_eccent
    · exact (edist_replaceVertexWith_inr_inr_le_two hconn H w w').trans hecc
  · by_cases hv : v = h
    · subst hv; simp
    · exact edist_replaceVertexWith_inr_inl X h H w ⟨v, hv⟩ ▸
        (replaceVertexWith X h H).edist_le_eccent

private theorem two_le_eccent_of_rad {V : Type*} [Finite V] {X : SimpleGraph V}
    (hconn : X.Connected) (hrad : 1 < X.radius.toNat) (h : V) : (2 : ℕ∞) ≤ X.eccent h := by
  have h2 : (2 : ℕ∞) ≤ X.radius := by rw [← hconn.coe_toNat_radius]; exact Nat.cast_le.mpr hrad
  exact h2.trans X.radius_le_eccent

/-- Extended radius preservation `(replaceVertexWith X h H).radius = X.radius`. -/
theorem radius_replaceVertexWith {V W : Type*} [Finite V] [Nonempty W]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (hcard : 1 < Nat.card V)
    (hrad : 1 < X.radius.toNat) (H : SimpleGraph W) :
    (replaceVertexWith X h H).radius = X.radius := by
  have : Nontrivial V := natCard_one_lt_iff_nontrivial.mp hcard
  have hecc := two_le_eccent_of_rad hconn hrad h; let w₀ : W := Classical.arbitrary W
  refine le_antisymm (le_iInf fun v ↦ ?_) (le_iInf ?_)
  · by_cases hv : v = h
    · subst hv; exact eccent_replaceVertexWith_inr hconn hecc H w₀ ▸
        (replaceVertexWith X v H).radius_le_eccent
    · exact eccent_replaceVertexWith_inl X h H ⟨v, hv⟩ ▸ (replaceVertexWith X h H).radius_le_eccent
  · rintro (x | w)
    · rw [eccent_replaceVertexWith_inl]; exact X.radius_le_eccent
    · rw [eccent_replaceVertexWith_inr hconn hecc H w]; exact X.radius_le_eccent
/-- Radius preservation `(replaceVertexWith X h H).radius.toNat = X.radius.toNat`. -/
theorem toNat_radius_replaceVertexWith {V W : Type*} [Finite V] [Nonempty W]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (hcard : 1 < Nat.card V)
    (hrad : 1 < X.radius.toNat) (H : SimpleGraph W) :
    (replaceVertexWith X h H).radius.toNat = X.radius.toNat :=
  congrArg ENat.toNat (radius_replaceVertexWith hconn hcard hrad H)
/-- Diameter preservation `(replaceVertexWith X h H).diam = X.diam`. -/
theorem diam_replaceVertexWith {V W : Type*} [Finite V] [Nonempty W]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (hcard : 1 < Nat.card V)
    (hrad : 1 < X.radius.toNat) (H : SimpleGraph W) : (replaceVertexWith X h H).diam = X.diam := by
  have : Nontrivial V := natCard_one_lt_iff_nontrivial.mp hcard
  have hecc := two_le_eccent_of_rad hconn hrad h; let w₀ : W := Classical.arbitrary W
  suffices (replaceVertexWith X h H).ediam = X.ediam from congrArg ENat.toNat this
  refine le_antisymm (iSup_le ?_) (iSup_le fun v ↦ ?_)
  · rintro (x | w)
    · rw [eccent_replaceVertexWith_inl]; exact X.eccent_le_ediam
    · rw [eccent_replaceVertexWith_inr hconn hecc H w]; exact X.eccent_le_ediam
  · by_cases hv : v = h
    · subst hv; exact eccent_replaceVertexWith_inr hconn hecc H w₀ ▸
        (replaceVertexWith X v H).eccent_le_ediam
    · exact eccent_replaceVertexWith_inl X h H ⟨v, hv⟩ ▸ (replaceVertexWith X h H).eccent_le_ediam
/-- Center `(replaceVertexWith X h H).center = Set.range Sum.inr` when `X.center = {h}`. -/
theorem center_replaceVertexWith {V W : Type*} [Finite V] [Nonempty W]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (hcard : 1 < Nat.card V)
    (hrad : 1 < X.radius.toNat) (hcenter : X.center = {h}) (H : SimpleGraph W) :
    (replaceVertexWith X h H).center = Set.range Sum.inr := by
  have : Nontrivial V := natCard_one_lt_iff_nontrivial.mp hcard
  have hecc := two_le_eccent_of_rad hconn hrad h
  have hrad_eq := radius_replaceVertexWith (h := h) hconn hcard hrad H
  have hh_mem : h ∈ X.center := hcenter ▸ Set.mem_singleton h
  ext a; cases a with
  | inl x =>
    simp only [SimpleGraph.mem_center_iff, eccent_replaceVertexWith_inl, hrad_eq,
      Set.mem_range, reduceCtorEq, exists_false, iff_false]
    intro hx; have hx_mem : x.1 ∈ X.center := hx
    rw [hcenter, Set.mem_singleton_iff] at hx_mem; exact x.2 hx_mem
  | inr w =>
    simp only [SimpleGraph.mem_center_iff, eccent_replaceVertexWith_inr hconn hecc H w,
      hrad_eq, Set.mem_range, Sum.inr.injEq, exists_eq, iff_true]; exact hh_mem
/-- No retained vertex `.inl x` lies in `(replaceVertexWith X h H).center` when `X.center = {h}`. -/
theorem not_mem_center_replaceVertexWith_inl {V W : Type*} [Finite V] [Nonempty W]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (hcard : 1 < Nat.card V)
    (hrad : 1 < X.radius.toNat) (hcenter : X.center = {h}) (H : SimpleGraph W)
    (x : {x : V // x ≠ h}) : (.inl x) ∉ (replaceVertexWith X h H).center := by
  rw [center_replaceVertexWith hconn hcard hrad hcenter H]; rintro ⟨_, hc⟩; nomatch hc
/-- Isomorphism between the center induced subgraph of `replaceVertexWith X h H` and `H`. -/
def replaceVertexWithCenterIso {V W : Type*} [Finite V] [Nonempty W]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (hcard : 1 < Nat.card V)
    (hrad : 1 < X.radius.toNat) (hcenter : X.center = {h}) (H : SimpleGraph W) :
    (replaceVertexWith X h H).induce (replaceVertexWith X h H).center ≃g H where
  toFun
    | ⟨.inr u, _⟩ => u
    | ⟨.inl x, hx⟩ => (not_mem_center_replaceVertexWith_inl hconn hcard hrad hcenter H x hx).elim
  invFun u := ⟨.inr u, by rw [center_replaceVertexWith hconn hcard hrad hcenter H]; exact ⟨u, rfl⟩⟩
  left_inv := by
    rintro ⟨x | u, hp⟩
    · exact (not_mem_center_replaceVertexWith_inl hconn hcard hrad hcenter H x hp).elim
    · rfl
  right_inv := by intro _; rfl
  map_rel_iff' := by
    rintro ⟨x | u, hp⟩ ⟨y | v, hq⟩
    · exact (not_mem_center_replaceVertexWith_inl hconn hcard hrad hcenter H x hp).elim
    · exact (not_mem_center_replaceVertexWith_inl hconn hcard hrad hcenter H x hp).elim
    · exact (not_mem_center_replaceVertexWith_inl hconn hcard hrad hcenter H y hq).elim
    · rfl
/-- If `X` is a finite connected graph with `1 < Nat.card V`, `1 < X.radius.toNat`, and
`X.center = {h}`, then replacing `h` by a nonempty graph `H` preserves connectivity, radius, and
diameter while realizing `H` as the induced center. -/
theorem prop_one_replaceVertexWith {V W : Type*} [Finite V] [Nonempty W]
    {X : SimpleGraph V} {h : V} (hconn : X.Connected) (hcard : 1 < Nat.card V)
    (hrad : 1 < X.radius.toNat) (hcenter : X.center = {h}) (H : SimpleGraph W) :
    (replaceVertexWith X h H).Connected ∧
      (replaceVertexWith X h H).radius.toNat = X.radius.toNat ∧
      (replaceVertexWith X h H).diam = X.diam ∧
      Nonempty ((replaceVertexWith X h H).induce (replaceVertexWith X h H).center ≃g H) := by
  have : Nontrivial V := natCard_one_lt_iff_nontrivial.mp hcard
  exact ⟨connected_replaceVertexWith hconn H, toNat_radius_replaceVertexWith hconn hcard hrad H,
    diam_replaceVertexWith hconn hcard hrad H,
    ⟨replaceVertexWithCenterIso hconn hcard hrad hcenter H⟩⟩
/-- Necessity of `1 < X.radius.toNat`: for `X = pathGraph 3` (`radius.toNat = 1`, `center = {1}`)
and `H = ⊥` on `Fin 2`, `replaceVertexWith X 1 H` has `4`-vertex center not isomorphic to `H`. -/
theorem replaceVertexWith_rad_one_counterexample :
    (SimpleGraph.pathGraph 3).Connected ∧ (SimpleGraph.pathGraph 3).radius.toNat = 1 ∧
      (SimpleGraph.pathGraph 3).center = {(1 : Fin 3)} ∧
      (replaceVertexWith (SimpleGraph.pathGraph 3) (1 : Fin 3)
        (⊥ : SimpleGraph (Fin 2))).center = Set.univ ∧
      IsEmpty (((replaceVertexWith (SimpleGraph.pathGraph 3) (1 : Fin 3)
          (⊥ : SimpleGraph (Fin 2))).induce
        (replaceVertexWith (SimpleGraph.pathGraph 3) (1 : Fin 3)
          (⊥ : SimpleGraph (Fin 2))).center) ≃g (⊥ : SimpleGraph (Fin 2))) := by
  let H : SimpleGraph (Fin 2) := ⊥
  let G := replaceVertexWith (SimpleGraph.pathGraph 3) (1 : Fin 3) H
  have hconn := SimpleGraph.connected_pathGraph_add_one 2
  have hrad : (SimpleGraph.pathGraph 3).radius.toNat = 1 := by
    rw [SimpleGraph.toNat_radius_pathGraph (by omega)]
  have hcent : (SimpleGraph.pathGraph 3).center = {(1 : Fin 3)} := by
    ext i; rw [SimpleGraph.mem_center_iff, SimpleGraph.eccent_pathGraph,
      SimpleGraph.radius_pathGraph (by omega), Nat.cast_inj, Set.mem_singleton_iff]
    fin_cases i <;> decide
  have heccG : ∀ a : {x : Fin 3 // x ≠ 1} ⊕ Fin 2, G.eccent a = 2 := by
    rintro (⟨x, hx⟩ | w)
    · rw [eccent_replaceVertexWith_inl, SimpleGraph.eccent_pathGraph]
      fin_cases x
      · rfl
      · exact (hx rfl).elim
      · rfl
    · refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
      · rintro (⟨y, hy⟩ | w')
        · rw [edist_replaceVertexWith_inr_inl, SimpleGraph.edist_pathGraph]
          fin_cases y
          · decide +revert
          · exact (hy rfl).elim
          · decide +revert
        · exact edist_replaceVertexWith_inr_inr_le_two hconn H w w'
      · let w' : Fin 2 := 1 - w
        have hw' : w ≠ w' := by fin_cases w <;> decide
        have hnadj : ¬ G.Adj (.inr w) (.inr w') := by simp [G, H]
        have hpos := SimpleGraph.edist_pos_of_ne (G := G) (u := .inr w) (v := .inr w')
          (by simp [hw'])
        have h1 : (1 : ℕ∞) < G.edist (.inr w) (.inr w') :=
          lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos)
            (fun h ↦ hnadj (G.edist_eq_one_iff_adj.mp h.symm))
        exact (Order.add_one_le_of_lt h1).trans G.edist_le_eccent
  have hcentG : G.center = Set.univ :=
    G.center_eq_univ_iff_radius_eq_ediam.mpr (SimpleGraph.radius_eq_ediam_iff.mpr ⟨2, heccG⟩)
  refine ⟨hconn, hrad, hcent, hcentG, ⟨fun e ↦ ?_⟩⟩
  exact absurd (Fintype.card_congr ((equivOfEqUniv hcentG).trans e.toEquiv)) (by decide)

/-! ### Hedetniemi's odd-path construction (`d = 2 * r`) -/

/-- The unique midpoint vertex `⟨r, _⟩` of `SimpleGraph.pathGraph (2 * r + 1)`. -/
def pathMidVertex (r : ℕ) : Fin (2 * r + 1) := ⟨r, by omega⟩
/-- Value of `pathMidVertex r`. -/
@[simp, grind =] theorem pathMidVertex_val (r : ℕ) : (pathMidVertex r).val = r := rfl
/-- For `1 ≤ r`, `pathGraph (2 * r + 1)` is connected on `> 1` vertices with radius `r`, diameter
`2 * r`, and center `{pathMidVertex r}`. -/
theorem pathGraph_odd_center_spec {r : ℕ} (hr : 1 ≤ r) :
    (SimpleGraph.pathGraph (2 * r + 1)).Connected ∧ 1 < Nat.card (Fin (2 * r + 1)) ∧
      (SimpleGraph.pathGraph (2 * r + 1)).radius.toNat = r ∧
      (SimpleGraph.pathGraph (2 * r + 1)).diam = 2 * r ∧
      (SimpleGraph.pathGraph (2 * r + 1)).center = {pathMidVertex r} := by
  have hconn := SimpleGraph.connected_pathGraph_add_one (2 * r)
  have hcard : 1 < Nat.card (Fin (2 * r + 1)) := by rw [Nat.card_fin]; omega
  have hrad_enat : (SimpleGraph.pathGraph (2 * r + 1)).radius = r := by
    rw [SimpleGraph.radius_pathGraph (by omega)]; congr 1; omega
  have hediam : (SimpleGraph.pathGraph (2 * r + 1)).ediam = (2 * r : ℕ) := by
    refine le_antisymm (iSup_le fun i ↦ by rw [SimpleGraph.eccent_pathGraph, Nat.cast_le]; omega) ?_
    calc ((2 * r : ℕ) : ℕ∞) = (SimpleGraph.pathGraph (2 * r + 1)).eccent ⟨0, by omega⟩ := by
          rw [SimpleGraph.eccent_pathGraph]; simp
      _ ≤ (SimpleGraph.pathGraph (2 * r + 1)).ediam :=
          (SimpleGraph.pathGraph (2 * r + 1)).eccent_le_ediam
  have hcent : (SimpleGraph.pathGraph (2 * r + 1)).center = {pathMidVertex r} := by
    ext i; rw [SimpleGraph.mem_center_iff, SimpleGraph.eccent_pathGraph, hrad_enat, Nat.cast_inj,
      Set.mem_singleton_iff, Fin.ext_iff, pathMidVertex_val]; omega
  exact ⟨hconn, hcard, by rw [hrad_enat, ENat.toNat_natCast],
    by rw [SimpleGraph.diam, hediam, ENat.toNat_natCast], hcent⟩
/-- Hedetniemi's graph of radius `r`, diameter `2 * r`, and center `H`, formed by replacing the
midpoint of `pathGraph (2 * r + 1)` with `H`. -/
def hedetniemiGraph {W : Type*} (r : ℕ) (H : SimpleGraph W) :
    SimpleGraph ({x : Fin (2 * r + 1) // x ≠ pathMidVertex r} ⊕ W) :=
  replaceVertexWith (SimpleGraph.pathGraph (2 * r + 1)) (pathMidVertex r) H
/-- Definitional unfolding of `hedetniemiGraph`. -/
theorem hedetniemiGraph_def {W : Type*} (r : ℕ) (H : SimpleGraph W) :
    hedetniemiGraph r H =
      replaceVertexWith (SimpleGraph.pathGraph (2 * r + 1)) (pathMidVertex r) H := rfl
/-- For `2 ≤ r` and nonempty `H`, `hedetniemiGraph r H` is connected with radius `r`, diameter
`2 * r`, and induced center isomorphic to `H`. -/
theorem hedetniemiGraph_spec {W : Type*} [Nonempty W] {r : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph W) :
    (hedetniemiGraph r H).Connected ∧ (hedetniemiGraph r H).radius.toNat = r ∧
      (hedetniemiGraph r H).diam = 2 * r ∧
      Nonempty ((hedetniemiGraph r H).induce (hedetniemiGraph r H).center ≃g H) := by
  obtain ⟨hconn, hcard, hrad, hdiam, hcent⟩ := pathGraph_odd_center_spec (by omega : 1 ≤ r)
  obtain ⟨hcG, hrG, hdG, hiso⟩ := prop_one_replaceVertexWith hconn hcard (by omega) hcent H
  exact ⟨hcG, hrG.trans hrad, hdG.trans hdiam, hiso⟩

/-! ### Six-cycle-plus-pendant-paths family (`d = 2 * r - 1`) -/

/-- Single-center base graph of radius `r` and diameter `2 * r - 1` (`2 ≤ r`), with hub `.inl ()`
joined to even vertices `{0, 2, 4}` of `cycleGraph 6` and `pathGraph (r - 1)` on each cycle vertex.
-/
def fig2BaseGraph (r : ℕ) : SimpleGraph (Unit ⊕ Fin 6 × Fin (r - 1)) where
  Adj
    | .inl (), .inl () => False
    | .inl (), .inr (i, k) => i.val % 2 = 0 ∧ k.val = 0
    | .inr (i, k), .inl () => i.val % 2 = 0 ∧ k.val = 0
    | .inr (i₁, k₁), .inr (i₂, k₂) =>
        (k₁.val = 0 ∧ k₂.val = 0 ∧ (SimpleGraph.cycleGraph 6).Adj i₁ i₂) ∨
          (i₁ = i₂ ∧ (SimpleGraph.pathGraph (r - 1)).Adj k₁ k₂)
  symm := by
    refine ⟨fun a b hab ↦ ?_⟩; cases a with
    | inl _ => cases b <;> exact hab
    | inr _ => cases b with
      | inl _ => exact hab
      | inr _ =>
        rcases hab with ⟨h1, h2, hc⟩ | ⟨hi, hp⟩
        · exact .inl ⟨h2, h1, hc.symm⟩
        · exact .inr ⟨hi.symm, hp.symm⟩
  loopless := by
    refine ⟨fun a ha ↦ ?_⟩; cases a with
    | inl _ => exact ha
    | inr p =>
      rcases ha with ⟨_, _, hc⟩ | ⟨_, hp⟩
      · exact (SimpleGraph.cycleGraph 6).loopless.irrefl p.1 hc
      · exact (SimpleGraph.pathGraph (r - 1)).loopless.irrefl p.2 hp
/-- Definitional unfolding of `fig2BaseGraph`. -/
theorem fig2BaseGraph_def (r : ℕ) : fig2BaseGraph r =
    { Adj := fun a b ↦ match a, b with
        | .inl (), .inl () => False
        | .inl (), .inr (i, k) => i.val % 2 = 0 ∧ k.val = 0
        | .inr (i, k), .inl () => i.val % 2 = 0 ∧ k.val = 0
        | .inr (i₁, k₁), .inr (i₂, k₂) =>
            (k₁.val = 0 ∧ k₂.val = 0 ∧ (SimpleGraph.cycleGraph 6).Adj i₁ i₂) ∨
              (i₁ = i₂ ∧ (SimpleGraph.pathGraph (r - 1)).Adj k₁ k₂)
      symm := (fig2BaseGraph r).symm, loopless := (fig2BaseGraph r).loopless } := rfl
/-- The hub `.inl ()` is never adjacent to itself in `fig2BaseGraph r`. -/
theorem fig2BaseGraph_adj_inl_inl (r : ℕ) :
    ¬ (fig2BaseGraph r).Adj (.inl ()) (.inl ()) := id
/-- Adjacency between `.inl ()` and `.inr (i, k)` in `fig2BaseGraph r`. -/
@[simp, grind =] theorem fig2BaseGraph_adj_inl_inr (r : ℕ) (i : Fin 6) (k : Fin (r - 1)) :
    (fig2BaseGraph r).Adj (.inl ()) (.inr (i, k)) ↔ i.val % 2 = 0 ∧ k.val = 0 := Iff.rfl
/-- Adjacency between `.inr (i, k)` and `.inl ()` in `fig2BaseGraph r`. -/
@[simp, grind =] theorem fig2BaseGraph_adj_inr_inl (r : ℕ) (i : Fin 6) (k : Fin (r - 1)) :
    (fig2BaseGraph r).Adj (.inr (i, k)) (.inl ()) ↔ i.val % 2 = 0 ∧ k.val = 0 := Iff.rfl
/-- Adjacency between `.inr (i₁, k₁)` and `.inr (i₂, k₂)` in `fig2BaseGraph r`. -/
@[simp, grind =] theorem fig2BaseGraph_adj_inr_inr (r : ℕ) (i₁ i₂ : Fin 6) (k₁ k₂ : Fin (r - 1)) :
    (fig2BaseGraph r).Adj (.inr (i₁, k₁)) (.inr (i₂, k₂)) ↔
      (k₁.val = 0 ∧ k₂.val = 0 ∧ (SimpleGraph.cycleGraph 6).Adj i₁ i₂) ∨
        (i₁ = i₂ ∧ (SimpleGraph.pathGraph (r - 1)).Adj k₁ k₂) := Iff.rfl
/-- Decidable adjacency for `fig2BaseGraph r`. -/
instance instDecidableRelFig2BaseGraphAdj (r : ℕ) : DecidableRel (fig2BaseGraph r).Adj
  | .inl (), .inl () => isFalse id
  | .inl (), .inr (i, k) => inferInstanceAs (Decidable (i.val % 2 = 0 ∧ k.val = 0))
  | .inr (i, k), .inl () => inferInstanceAs (Decidable (i.val % 2 = 0 ∧ k.val = 0))
  | .inr (i₁, k₁), .inr (i₂, k₂) => inferInstanceAs (Decidable
      ((k₁.val = 0 ∧ k₂.val = 0 ∧ (SimpleGraph.cycleGraph 6).Adj i₁ i₂) ∨
        (i₁ = i₂ ∧ (SimpleGraph.pathGraph (r - 1)).Adj k₁ k₂)))
/-- At `r = 2`, the vertex type of `fig2BaseGraph 2` has cardinality `7`. -/
theorem card_fig2BaseGraph_two : Fintype.card (Unit ⊕ Fin 6 × Fin (2 - 1)) = 7 := by decide

private def fig2CoreGraph : SimpleGraph (Unit ⊕ Fin 6) where
  Adj
    | .inl (), .inl () => False
    | .inl (), .inr i => i.val % 2 = 0
    | .inr i, .inl () => i.val % 2 = 0
    | .inr i, .inr j => (SimpleGraph.cycleGraph 6).Adj i j
  symm := ⟨fun a b hab ↦ by
    cases a with
    | inl _ => cases b <;> exact hab
    | inr _ => cases b with | inl _ => exact hab | inr _ => exact hab.symm⟩
  loopless := ⟨fun a ha ↦ by
    cases a with
    | inl _ => exact ha
    | inr i => exact (SimpleGraph.cycleGraph 6).loopless.irrefl i ha⟩
private instance : DecidableRel fig2CoreGraph.Adj
  | .inl (), .inl () => isFalse id
  | .inl (), .inr i => inferInstanceAs (Decidable (i.val % 2 = 0))
  | .inr i, .inl () => inferInstanceAs (Decidable (i.val % 2 = 0))
  | .inr i, .inr j => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 6).Adj i j))
private def fig2CoreDist : Unit ⊕ Fin 6 → Unit ⊕ Fin 6 → ℕ
  | .inl (), .inl () => 0
  | .inl (), .inr j => if j.val % 2 = 0 then 1 else 2
  | .inr i, .inl () => if i.val % 2 = 0 then 1 else 2
  | .inr i, .inr j => min (j - i).val (i - j).val
private theorem fig2Core_diag : ∀ a : Unit ⊕ Fin 6, fig2CoreDist a a = 0 := by decide
private theorem fig2Core_step_le : ∀ a b c : Unit ⊕ Fin 6,
    fig2CoreGraph.Adj a b → fig2CoreDist a c ≤ fig2CoreDist b c + 1 := by decide
private theorem fig2Core_exists_step : ∀ a b : Unit ⊕ Fin 6, a ≠ b →
    ∃ c : Unit ⊕ Fin 6, fig2CoreGraph.Adj a c ∧ fig2CoreDist c b + 1 = fig2CoreDist a b := by
  decide
private theorem fig2Core_hub_le_two : ∀ j : Fin 6, fig2CoreDist (.inl ()) (.inr j) ≤ 2 := by decide
private theorem fig2Core_le_three : ∀ a b : Unit ⊕ Fin 6, fig2CoreDist a b ≤ 3 := by decide
private theorem fig2Core_antipode (i : Fin 6) :
    i + 3 ≠ i ∧ fig2CoreDist (.inr i) (.inr (i + 3)) = 3 := by revert i; decide
private theorem edist_fig2CoreGraph_le :
    ∀ (d : ℕ) (a b : Unit ⊕ Fin 6), fig2CoreDist a b = d → fig2CoreGraph.edist a b ≤ d
  | 0, a, b, hd => by
    have hab : a = b := by revert a b hd; decide
    subst hab; simp
  | d + 1, a, b, hd => by
    have hne : a ≠ b := fun h ↦ by subst h; rw [fig2Core_diag] at hd; omega
    obtain ⟨c, hac, hcb⟩ := fig2Core_exists_step a b hne
    have ih := edist_fig2CoreGraph_le d c b (by omega)
    calc fig2CoreGraph.edist a b
        ≤ fig2CoreGraph.edist a c + fig2CoreGraph.edist c b := SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hac).le ih
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
private def fig2CoreHom {r : ℕ} (hr : 2 ≤ r) : fig2CoreGraph →g fig2BaseGraph r where
  toFun | .inl () => .inl () | .inr i => .inr (i, ⟨0, by omega⟩)
  map_rel' {a b} hab := by
    cases a with
    | inl _ => cases b with | inl _ => exact hab | inr _ => exact ⟨hab, rfl⟩
    | inr _ => cases b with | inl _ => exact ⟨hab, rfl⟩ | inr _ => exact .inl ⟨rfl, rfl, hab⟩
private def fig2FiberHom (r : ℕ) (i : Fin 6) :
    SimpleGraph.pathGraph (r - 1) →g fig2BaseGraph r := ⟨fun k ↦ .inr (i, k), fun h ↦ .inr ⟨rfl, h⟩⟩
private def fig2Dist (r : ℕ) :
    (Unit ⊕ Fin 6 × Fin (r - 1)) → (Unit ⊕ Fin 6 × Fin (r - 1)) → ℕ
  | .inl (), .inl () => 0
  | .inl (), .inr (j, m) => fig2CoreDist (.inl ()) (.inr j) + m.val
  | .inr (i, k), .inl () => k.val + fig2CoreDist (.inr i) (.inl ())
  | .inr (i, k), .inr (j, m) =>
      if i = j then Nat.dist k.val m.val else k.val + fig2CoreDist (.inr i) (.inr j) + m.val
private theorem fig2Dist_diag {r : ℕ} (a : Unit ⊕ Fin 6 × Fin (r - 1)) : fig2Dist r a a = 0 := by
  rcases a with ⟨⟩ | ⟨i, k⟩ <;> simp [fig2Dist]
private theorem fig2Dist_inr_zero_left {r : ℕ} {i : Fin 6} {k : Fin (r - 1)} (hk : k.val = 0)
    (b : Unit ⊕ Fin 6 × Fin (r - 1)) : fig2Dist r (.inr (i, k)) b =
      match b with
      | .inl () => fig2CoreDist (.inr i) (.inl ())
      | .inr (j, m) => fig2CoreDist (.inr i) (.inr j) + m.val := by
  rcases b with ⟨⟩ | ⟨j, m⟩
  · simp [fig2Dist, hk]
  · simp only [fig2Dist, hk, zero_add]; split_ifs with hij
    · subst hij; rw [fig2Core_diag (.inr i), zero_add, Nat.dist_zero_left]
    · rfl
private theorem edist_fig2BaseGraph_le {r : ℕ} (hr : 2 ≤ r)
    (a b : Unit ⊕ Fin 6 × Fin (r - 1)) : (fig2BaseGraph r).edist a b ≤ fig2Dist r a b := by
  let z0 : Fin (r - 1) := ⟨0, by omega⟩
  have hcore : ∀ x y : Unit ⊕ Fin 6,
      (fig2BaseGraph r).edist (fig2CoreHom hr x) (fig2CoreHom hr y) ≤ fig2CoreDist x y :=
    fun x y ↦ ((fig2CoreHom hr).edist_le x y).trans (edist_fig2CoreGraph_le _ x y rfl)
  have hfib : ∀ (i : Fin 6) (k m : Fin (r - 1)),
      (fig2BaseGraph r).edist (.inr (i, k)) (.inr (i, m)) ≤ Nat.dist k.val m.val := fun i k m ↦ by
    have h1 := (fig2FiberHom r i).edist_le k m
    rwa [SimpleGraph.edist_pathGraph, ← SimpleGraph.dist_pathGraph,
      SimpleGraph.dist_pathGraph_eq_natDist] at h1
  rcases a with ⟨⟩ | ⟨i, k⟩ <;> rcases b with ⟨⟩ | ⟨j, m⟩
  · simp [fig2Dist]
  · simp only [fig2Dist, Nat.cast_add]
    refine SimpleGraph.edist_triangle.trans (add_le_add (hcore (.inl ()) (.inr j)) ?_)
    simpa [fig2CoreHom, z0, Nat.dist_zero_left] using hfib j z0 m
  · simp only [fig2Dist, Nat.cast_add]
    refine SimpleGraph.edist_triangle.trans (add_le_add ?_ (hcore (.inr i) (.inl ())))
    simpa [fig2CoreHom, z0, Nat.dist_zero_right] using hfib i k z0
  · simp only [fig2Dist]; split_ifs with hij
    · subst hij; exact hfib i k m
    · push_cast; refine (SimpleGraph.edist_triangle (v := .inr (j, z0))).trans (add_le_add ?_ ?_)
      · exact (SimpleGraph.edist_triangle (v := .inr (i, z0))).trans
          (add_le_add (by simpa [fig2CoreHom, z0, Nat.dist_zero_right] using hfib i k z0)
            (hcore (.inr i) (.inr j)))
      · simpa [fig2CoreHom, z0, Nat.dist_zero_left] using hfib j z0 m
private theorem dist_fig2BaseGraph_eq {r : ℕ} (hr : 2 ≤ r)
    (a b : Unit ⊕ Fin 6 × Fin (r - 1)) : (fig2BaseGraph r).dist a b = fig2Dist r a b := by
  have hed := edist_fig2BaseGraph_le hr a b
  have hreach := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
  refine le_antisymm (ENat.toNat_le_of_le_natCast hed) ?_
  refine le_dist_of_adj_step (fun x ↦ fig2Dist r x b) (fig2Dist_diag b) (fun {u v} hadj ↦ ?_) hreach
  rcases u with ⟨⟩ | ⟨i₁, k₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, k₂⟩
  · exact hadj.elim
  · obtain ⟨heven, hk₂⟩ := hadj; rw [fig2Dist_inr_zero_left hk₂ b]
    have hcore : fig2CoreGraph.Adj (.inl ()) (.inr i₂) := heven
    rcases b with ⟨⟩ | ⟨j, m⟩
    · exact fig2Core_step_le (.inl ()) (.inr i₂) (.inl ()) hcore
    · have h := fig2Core_step_le (.inl ()) (.inr i₂) (.inr j) hcore; simp only [fig2Dist]; omega
  · obtain ⟨heven, hk₁⟩ := hadj; rw [fig2Dist_inr_zero_left hk₁ b]
    have hcore : fig2CoreGraph.Adj (.inr i₁) (.inl ()) := heven
    rcases b with ⟨⟩ | ⟨j, m⟩
    · exact fig2Core_step_le (.inr i₁) (.inl ()) (.inl ()) hcore
    · have h := fig2Core_step_le (.inr i₁) (.inl ()) (.inr j) hcore; simp only [fig2Dist]; omega
  · rcases hadj with ⟨hk₁, hk₂, hc⟩ | ⟨rfl, hp⟩
    · rw [fig2Dist_inr_zero_left hk₁ b, fig2Dist_inr_zero_left hk₂ b]
      have hcore : fig2CoreGraph.Adj (.inr i₁) (.inr i₂) := hc
      rcases b with ⟨⟩ | ⟨j, m⟩
      · exact fig2Core_step_le (.inr i₁) (.inr i₂) (.inl ()) hcore
      · have h := fig2Core_step_le (.inr i₁) (.inr i₂) (.inr j) hcore; dsimp only; omega
    · have hstep := SimpleGraph.pathGraph_adj.mp hp; rcases b with ⟨⟩ | ⟨j, m⟩
      · simp only [fig2Dist]; omega
      · by_cases hij : i₁ = j
        · simp only [fig2Dist, hij, ↓reduceIte, Nat.dist]; omega
        · simp only [fig2Dist, hij, ↓reduceIte]; omega

/-- For `2 ≤ r`, `fig2BaseGraph r` is connected. -/
theorem connected_fig2BaseGraph {r : ℕ} (hr : 2 ≤ r) : (fig2BaseGraph r).Connected := by
  have : Nonempty (Unit ⊕ Fin 6 × Fin (r - 1)) := ⟨.inl ()⟩
  exact ⟨fun a b ↦ SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edist_fig2BaseGraph_le hr a b))⟩

private theorem eccent_fig2BaseGraph_inl {r : ℕ} (hr : 2 ≤ r) :
    (fig2BaseGraph r).eccent (.inl ()) = r := by
  have hconn := connected_fig2BaseGraph hr
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
  · rintro (⟨⟩ | ⟨j, m⟩)
    · simp
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig2BaseGraph_eq hr, Nat.cast_le]
      have hj := fig2Core_hub_le_two j; have hm := m.isLt; simp only [fig2Dist]; omega
  · let w : Unit ⊕ Fin 6 × Fin (r - 1) := .inr (1, ⟨r - 2, by omega⟩)
    calc (r : ℕ∞) = ((fig2BaseGraph r).dist (.inl ()) w : ℕ∞) := by
          rw [dist_fig2BaseGraph_eq hr, Nat.cast_inj]
          have h1 : fig2CoreDist (.inl ()) (.inr 1) = 2 := by decide
          simp only [w, fig2Dist, h1]; omega
      _ = (fig2BaseGraph r).edist (.inl ()) w := (hconn _ _).coe_dist_eq_edist
      _ ≤ (fig2BaseGraph r).eccent (.inl ()) := (fig2BaseGraph r).edist_le_eccent
private theorem eccent_fig2BaseGraph_inr_bounds {r : ℕ} (hr : 2 ≤ r)
    (i : Fin 6) (k : Fin (r - 1)) :
    ((r + 1 : ℕ) : ℕ∞) ≤ (fig2BaseGraph r).eccent (.inr (i, k)) ∧
      (fig2BaseGraph r).eccent (.inr (i, k)) ≤ ((2 * r - 1 : ℕ) : ℕ∞) := by
  have hconn := connected_fig2BaseGraph hr
  refine ⟨?_, SimpleGraph.eccent_le_iff _ _ |>.mpr ?_⟩
  · let w : Unit ⊕ Fin 6 × Fin (r - 1) := .inr (i + 3, ⟨r - 2, by omega⟩)
    obtain ⟨hne, h3⟩ := fig2Core_antipode i
    calc ((r + 1 : ℕ) : ℕ∞) ≤ ((fig2BaseGraph r).dist (.inr (i, k)) w : ℕ∞) := by
          rw [dist_fig2BaseGraph_eq hr, Nat.cast_le]
          simp only [w, fig2Dist, hne.symm, ↓reduceIte, h3]; omega
      _ = (fig2BaseGraph r).edist (.inr (i, k)) w := (hconn _ _).coe_dist_eq_edist
      _ ≤ (fig2BaseGraph r).eccent (.inr (i, k)) := (fig2BaseGraph r).edist_le_eccent
  · rintro (⟨⟩ | ⟨j, m⟩)
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig2BaseGraph_eq hr, Nat.cast_le]
      have hj := fig2Core_le_three (.inr i) (.inl ()); have hk := k.isLt
      simp only [fig2Dist]; omega
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig2BaseGraph_eq hr, Nat.cast_le]
      have hj := fig2Core_le_three (.inr i) (.inr j); have hk := k.isLt; have hm := m.isLt
      by_cases hij : i = j
      · simp only [fig2Dist, hij, ↓reduceIte, Nat.dist]; omega
      · simp only [fig2Dist, hij, ↓reduceIte]; omega
private theorem eccent_fig2BaseGraph_tip {r : ℕ} (hr : 2 ≤ r) :
    (fig2BaseGraph r).eccent (.inr (0, ⟨r - 2, by omega⟩)) = ((2 * r - 1 : ℕ) : ℕ∞) := by
  have hconn := connected_fig2BaseGraph hr
  refine le_antisymm (eccent_fig2BaseGraph_inr_bounds hr 0 ⟨r - 2, by omega⟩).2 ?_
  let u : Unit ⊕ Fin 6 × Fin (r - 1) := .inr (0, ⟨r - 2, by omega⟩)
  let v : Unit ⊕ Fin 6 × Fin (r - 1) := .inr (3, ⟨r - 2, by omega⟩)
  calc ((2 * r - 1 : ℕ) : ℕ∞) = ((fig2BaseGraph r).dist u v : ℕ∞) := by
        rw [dist_fig2BaseGraph_eq hr, Nat.cast_inj]
        have h3 : fig2CoreDist (.inr 0) (.inr 3) = 3 := by decide
        have hne : (0 : Fin 6) ≠ 3 := by decide
        simp only [u, v, fig2Dist, hne, ↓reduceIte, h3]; omega
    _ = (fig2BaseGraph r).edist u v := (hconn u v).coe_dist_eq_edist
    _ ≤ (fig2BaseGraph r).eccent u := (fig2BaseGraph r).edist_le_eccent

/-- For `2 ≤ r`, `fig2BaseGraph r` has `ℕ`-valued radius `r`. -/
theorem toNat_radius_fig2BaseGraph {r : ℕ} (hr : 2 ≤ r) : (fig2BaseGraph r).radius.toNat = r := by
  have hrad : (fig2BaseGraph r).radius = r := by
    refine le_antisymm
      ((fig2BaseGraph r).radius_le_eccent.trans_eq (eccent_fig2BaseGraph_inl hr)) (le_iInf ?_)
    rintro (⟨⟩ | ⟨i, k⟩)
    · exact (eccent_fig2BaseGraph_inl hr).ge
    · exact (Nat.cast_le.mpr (by omega : r ≤ r + 1)).trans
        (eccent_fig2BaseGraph_inr_bounds hr i k).1
  rw [hrad, ENat.toNat_natCast]
/-- For `2 ≤ r`, `fig2BaseGraph r` has diameter `2 * r - 1`. -/
theorem diam_fig2BaseGraph {r : ℕ} (hr : 2 ≤ r) : (fig2BaseGraph r).diam = 2 * r - 1 := by
  have hed : (fig2BaseGraph r).ediam = ((2 * r - 1 : ℕ) : ℕ∞) := by
    refine le_antisymm (iSup_le ?_)
      ((eccent_fig2BaseGraph_tip hr).symm ▸ (fig2BaseGraph r).eccent_le_ediam)
    rintro (⟨⟩ | ⟨i, k⟩)
    · rw [eccent_fig2BaseGraph_inl hr, Nat.cast_le]; omega
    · exact (eccent_fig2BaseGraph_inr_bounds hr i k).2
  rw [SimpleGraph.diam, hed, ENat.toNat_natCast]
/-- For `2 ≤ r`, `.inl ()` is the unique central vertex of `fig2BaseGraph r`. -/
theorem center_fig2BaseGraph {r : ℕ} (hr : 2 ≤ r) : (fig2BaseGraph r).center = {.inl ()} := by
  have hrad : (fig2BaseGraph r).radius = r := by
    rw [← (connected_fig2BaseGraph hr).coe_toNat_radius, toNat_radius_fig2BaseGraph hr]
  ext a; rcases a with ⟨⟩ | ⟨i, k⟩
  · simp [SimpleGraph.mem_center_iff, eccent_fig2BaseGraph_inl hr, hrad]
  · simp only [SimpleGraph.mem_center_iff, hrad, Set.mem_singleton_iff, reduceCtorEq, iff_false]
    intro heq; have hlb := (eccent_fig2BaseGraph_inr_bounds hr i k).1
    rw [heq, Nat.cast_le] at hlb; omega
/-- Complete metric specification of `fig2BaseGraph r` for `2 ≤ r`. -/
theorem fig2BaseGraph_spec {r : ℕ} (hr : 2 ≤ r) :
    (fig2BaseGraph r).Connected ∧ (fig2BaseGraph r).radius.toNat = r ∧
      (fig2BaseGraph r).diam = 2 * r - 1 ∧ (fig2BaseGraph r).center = {.inl ()} :=
  ⟨connected_fig2BaseGraph hr, toNat_radius_fig2BaseGraph hr,
    diam_fig2BaseGraph hr, center_fig2BaseGraph hr⟩
/-- For `2 ≤ r` and nonempty `H`, replacing `.inl ()` in `fig2BaseGraph r` with `H` yields a
connected graph of radius `r`, diameter `2 * r - 1`, and center isomorphic to `H`. -/
theorem exists_fig2_center_iso {W : Type*} [Nonempty W] {r : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph W) :
    (replaceVertexWith (fig2BaseGraph r) (.inl ()) H).Connected ∧
      (replaceVertexWith (fig2BaseGraph r) (.inl ()) H).radius.toNat = r ∧
      (replaceVertexWith (fig2BaseGraph r) (.inl ()) H).diam = 2 * r - 1 ∧
      Nonempty ((replaceVertexWith (fig2BaseGraph r) (.inl ()) H).induce
        (replaceVertexWith (fig2BaseGraph r) (.inl ()) H).center ≃g H) := by
  have hcard : 1 < Nat.card (Unit ⊕ Fin 6 × Fin (r - 1)) :=
    natCard_one_lt_iff_nontrivial.mpr ⟨.inl (), .inr (0, ⟨0, by omega⟩), by simp⟩
  obtain ⟨hconn, hrad, hdiam, hcent⟩ := fig2BaseGraph_spec hr
  obtain ⟨hcG, hrG, hdG, hiso⟩ := prop_one_replaceVertexWith hconn hcard (by omega) hcent H
  exact ⟨hcG, hrG.trans hrad, hdG.trans hdiam, hiso⟩

/-! ### Alternative non-path family (`d = 2 * r`) -/

/-- Length of the pendant path attached to cycle vertex `i : Fin 6` in `fig3BaseGraph r`:
`r` for even `i ∈ {0, 2, 4}` (joined to the hub) and `r - 1` for odd `i ∈ {1, 3, 5}`. -/
def fig3BranchLen (r : ℕ) (i : Fin 6) : ℕ := if i.val % 2 = 0 then r else r - 1

/-- Definitional unfolding of `fig3BranchLen`. -/
theorem fig3BranchLen_def :
    fig3BranchLen = fun r i ↦ if i.val % 2 = 0 then r else r - 1 := rfl

/-- Evaluation of `fig3BranchLen r i`. -/
@[simp, grind =] theorem fig3BranchLen_apply (r : ℕ) (i : Fin 6) :
    fig3BranchLen r i = if i.val % 2 = 0 then r else r - 1 := rfl

/-- Non-path single-center base graph of radius `r` and diameter `2 * r` (`2 ≤ r`), with hub
`.inl ()` joined to even vertices `{0, 2, 4}` of `cycleGraph 6`, paths `P_r` hanging off even
vertices, and paths `P_{r-1}` hanging off odd vertices `{1, 3, 5}`. -/
def fig3BaseGraph (r : ℕ) :
    SimpleGraph (Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i)) where
  Adj
    | .inl (), .inl () => False
    | .inl (), .inr ⟨i, k⟩ => i.val % 2 = 0 ∧ k.val = 0
    | .inr ⟨i, k⟩, .inl () => i.val % 2 = 0 ∧ k.val = 0
    | .inr ⟨i₁, k₁⟩, .inr ⟨i₂, k₂⟩ =>
        (k₁.val = 0 ∧ k₂.val = 0 ∧ (SimpleGraph.cycleGraph 6).Adj i₁ i₂) ∨
          (i₁ = i₂ ∧ Nat.dist k₁.val k₂.val = 1)
  symm := by
    refine ⟨fun a b hab ↦ ?_⟩; cases a with
    | inl _ => cases b <;> exact hab
    | inr p₁ => cases b with
      | inl _ => exact hab
      | inr p₂ =>
        rcases p₁ with ⟨i₁, k₁⟩; rcases p₂ with ⟨i₂, k₂⟩
        rcases hab with ⟨h1, h2, hc⟩ | ⟨hi, hd⟩
        · exact .inl ⟨h2, h1, hc.symm⟩
        · exact .inr ⟨hi.symm, Nat.dist_comm k₂.val k₁.val ▸ hd⟩
  loopless := by
    refine ⟨fun a ha ↦ ?_⟩; cases a with
    | inl _ => exact ha
    | inr p =>
      rcases p with ⟨i, k⟩
      rcases ha with ⟨_, _, hc⟩ | ⟨_, hd⟩
      · exact (SimpleGraph.cycleGraph 6).loopless.irrefl i hc
      · rw [Nat.dist_self] at hd; exact Nat.zero_ne_one hd
/-- Definitional unfolding of `fig3BaseGraph`. -/
theorem fig3BaseGraph_def (r : ℕ) : fig3BaseGraph r =
    { Adj := fun a b ↦ match a, b with
        | .inl (), .inl () => False
        | .inl (), .inr ⟨i, k⟩ => i.val % 2 = 0 ∧ k.val = 0
        | .inr ⟨i, k⟩, .inl () => i.val % 2 = 0 ∧ k.val = 0
        | .inr ⟨i₁, k₁⟩, .inr ⟨i₂, k₂⟩ =>
            (k₁.val = 0 ∧ k₂.val = 0 ∧ (SimpleGraph.cycleGraph 6).Adj i₁ i₂) ∨
              (i₁ = i₂ ∧ Nat.dist k₁.val k₂.val = 1)
      symm := (fig3BaseGraph r).symm, loopless := (fig3BaseGraph r).loopless } := rfl
/-- The hub `.inl ()` is never adjacent to itself in `fig3BaseGraph r`. -/
theorem fig3BaseGraph_adj_inl_inl (r : ℕ) :
    ¬ (fig3BaseGraph r).Adj (.inl ()) (.inl ()) := id
/-- Adjacency between `.inl ()` and `.inr p` in `fig3BaseGraph r`. -/
@[simp, grind =] theorem fig3BaseGraph_adj_inl_inr (r : ℕ)
    (p : Σ i : Fin 6, Fin (fig3BranchLen r i)) :
    (fig3BaseGraph r).Adj (.inl ()) (.inr p) ↔ p.1.val % 2 = 0 ∧ p.2.val = 0 := by
  rcases p with ⟨i, k⟩; rfl
/-- Adjacency between `.inr p` and `.inl ()` in `fig3BaseGraph r`. -/
@[simp, grind =] theorem fig3BaseGraph_adj_inr_inl (r : ℕ)
    (p : Σ i : Fin 6, Fin (fig3BranchLen r i)) :
    (fig3BaseGraph r).Adj (.inr p) (.inl ()) ↔ p.1.val % 2 = 0 ∧ p.2.val = 0 := by
  rcases p with ⟨i, k⟩; rfl
/-- Adjacency between `.inr p₁` and `.inr p₂` in `fig3BaseGraph r`. -/
@[simp, grind =] theorem fig3BaseGraph_adj_inr_inr (r : ℕ)
    (p₁ p₂ : Σ i : Fin 6, Fin (fig3BranchLen r i)) :
    (fig3BaseGraph r).Adj (.inr p₁) (.inr p₂) ↔
      (p₁.2.val = 0 ∧ p₂.2.val = 0 ∧ (SimpleGraph.cycleGraph 6).Adj p₁.1 p₂.1) ∨
        (p₁.1 = p₂.1 ∧ Nat.dist p₁.2.val p₂.2.val = 1) := by
  rcases p₁ with ⟨i₁, k₁⟩; rcases p₂ with ⟨i₂, k₂⟩; rfl
/-- Decidable adjacency for `fig3BaseGraph r`. -/
instance instDecidableRelFig3BaseGraphAdj (r : ℕ) : DecidableRel (fig3BaseGraph r).Adj
  | .inl (), .inl () => isFalse id
  | .inl (), .inr ⟨i, k⟩ => inferInstanceAs (Decidable (i.val % 2 = 0 ∧ k.val = 0))
  | .inr ⟨i, k⟩, .inl () => inferInstanceAs (Decidable (i.val % 2 = 0 ∧ k.val = 0))
  | .inr ⟨i₁, k₁⟩, .inr ⟨i₂, k₂⟩ => inferInstanceAs (Decidable
      ((k₁.val = 0 ∧ k₂.val = 0 ∧ (SimpleGraph.cycleGraph 6).Adj i₁ i₂) ∨
        (i₁ = i₂ ∧ Nat.dist k₁.val k₂.val = 1)))

private def fig3CoreHom {r : ℕ} (hr : 2 ≤ r) : fig2CoreGraph →g fig3BaseGraph r where
  toFun
    | .inl () => .inl ()
    | .inr i => .inr ⟨i, ⟨0, by simp only [fig3BranchLen_apply]; split_ifs <;> omega⟩⟩
  map_rel' {a b} hab := by
    cases a with
    | inl _ => cases b with | inl _ => exact hab | inr _ => exact ⟨hab, rfl⟩
    | inr _ => cases b with | inl _ => exact ⟨hab, rfl⟩ | inr _ => exact .inl ⟨rfl, rfl, hab⟩
private def fig3FiberHom (r : ℕ) (i : Fin 6) :
    SimpleGraph.pathGraph (fig3BranchLen r i) →g fig3BaseGraph r where
  toFun k := .inr ⟨i, k⟩
  map_rel' h := .inr ⟨rfl, by have hh := SimpleGraph.pathGraph_adj.mp h; dsimp [Nat.dist]; omega⟩
private def fig3Dist (r : ℕ) :
    (Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i)) →
      (Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i)) → ℕ
  | .inl (), .inl () => 0
  | .inl (), .inr ⟨j, m⟩ => fig2CoreDist (.inl ()) (.inr j) + m.val
  | .inr ⟨i, k⟩, .inl () => k.val + fig2CoreDist (.inr i) (.inl ())
  | .inr ⟨i, k⟩, .inr ⟨j, m⟩ =>
      if i = j then Nat.dist k.val m.val else k.val + fig2CoreDist (.inr i) (.inr j) + m.val
private theorem fig3Dist_diag {r : ℕ} (a : Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i)) :
    fig3Dist r a a = 0 := by rcases a with ⟨⟩ | ⟨i, k⟩ <;> simp [fig3Dist]
private theorem fig3Dist_inr_zero_left {r : ℕ} {i : Fin 6} {k : Fin (fig3BranchLen r i)}
    (hk : k.val = 0) (b : Unit ⊕ Σ j : Fin 6, Fin (fig3BranchLen r j)) :
    fig3Dist r (.inr ⟨i, k⟩) b =
      match b with
      | .inl () => fig2CoreDist (.inr i) (.inl ())
      | .inr ⟨j, m⟩ => fig2CoreDist (.inr i) (.inr j) + m.val := by
  rcases b with ⟨⟩ | ⟨j, m⟩
  · simp [fig3Dist, hk]
  · simp only [fig3Dist, hk, zero_add]; split_ifs with hij
    · subst hij; rw [fig2Core_diag (.inr i), zero_add, Nat.dist_zero_left]
    · rfl
private theorem edist_fig3BaseGraph_le {r : ℕ} (hr : 2 ≤ r)
    (a b : Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i)) :
    (fig3BaseGraph r).edist a b ≤ fig3Dist r a b := by
  let z0 : ∀ i : Fin 6, Fin (fig3BranchLen r i) :=
    fun i ↦ ⟨0, by simp only [fig3BranchLen_apply]; split_ifs <;> omega⟩
  have hcore : ∀ x y : Unit ⊕ Fin 6,
      (fig3BaseGraph r).edist (fig3CoreHom hr x) (fig3CoreHom hr y) ≤ fig2CoreDist x y :=
    fun x y ↦ ((fig3CoreHom hr).edist_le x y).trans (edist_fig2CoreGraph_le _ x y rfl)
  have hfib : ∀ (i : Fin 6) (k m : Fin (fig3BranchLen r i)),
      (fig3BaseGraph r).edist (.inr ⟨i, k⟩) (.inr ⟨i, m⟩) ≤ Nat.dist k.val m.val := fun i k m ↦ by
    have h1 := (fig3FiberHom r i).edist_le k m
    rwa [SimpleGraph.edist_pathGraph, ← SimpleGraph.dist_pathGraph,
      SimpleGraph.dist_pathGraph_eq_natDist] at h1
  have h0L : ∀ (j : Fin 6) (m : Fin (fig3BranchLen r j)),
      (fig3BaseGraph r).edist (fig3CoreHom hr (.inr j)) (.inr ⟨j, m⟩) ≤ m.val := fun j m ↦ by
    rw [show fig3CoreHom hr (.inr j) = .inr ⟨j, z0 j⟩ from rfl]
    simpa [z0, Nat.dist_zero_left] using hfib j (z0 j) m
  have h0R : ∀ (i : Fin 6) (k : Fin (fig3BranchLen r i)),
      (fig3BaseGraph r).edist (.inr ⟨i, k⟩) (fig3CoreHom hr (.inr i)) ≤ k.val := fun i k ↦ by
    rw [show fig3CoreHom hr (.inr i) = .inr ⟨i, z0 i⟩ from rfl]
    simpa [z0, Nat.dist_zero_right] using hfib i k (z0 i)
  rcases a with u | ⟨i, k⟩ <;> rcases b with v | ⟨j, m⟩
  · obtain rfl : u = () := rfl; obtain rfl : v = () := rfl
    rw [SimpleGraph.edist_self]; simp [fig3Dist]
  · obtain rfl : u = () := rfl; simp only [fig3Dist, Nat.cast_add]
    exact SimpleGraph.edist_triangle.trans (add_le_add (hcore (.inl ()) (.inr j)) (h0L j m))
  · obtain rfl : v = () := rfl; simp only [fig3Dist, Nat.cast_add]
    exact SimpleGraph.edist_triangle.trans (add_le_add (h0R i k) (hcore (.inr i) (.inl ())))
  · simp only [fig3Dist]; split_ifs with hij
    · subst hij; exact hfib i k m
    · push_cast; refine (SimpleGraph.edist_triangle (v := fig3CoreHom hr (.inr j))).trans
        (add_le_add ?_ (h0L j m))
      exact (SimpleGraph.edist_triangle (v := fig3CoreHom hr (.inr i))).trans
        (add_le_add (h0R i k) (hcore (.inr i) (.inr j)))
private theorem dist_fig3BaseGraph_eq {r : ℕ} (hr : 2 ≤ r)
    (a b : Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i)) :
    (fig3BaseGraph r).dist a b = fig3Dist r a b := by
  have hed := edist_fig3BaseGraph_le hr a b
  refine le_antisymm (ENat.toNat_le_of_le_natCast hed)
    (le_dist_of_adj_step (fun x ↦ fig3Dist r x b) (fig3Dist_diag b) (fun {u v} hadj ↦ ?_)
      (SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)))
  rcases u with ⟨⟩ | ⟨i₁, k₁⟩ <;> rcases v with ⟨⟩ | ⟨i₂, k₂⟩
  · exact hadj.elim
  · obtain ⟨heven, hk₂⟩ := hadj; rw [fig3Dist_inr_zero_left hk₂ b]
    have hcore : fig2CoreGraph.Adj (.inl ()) (.inr i₂) := heven
    rcases b with ⟨⟩ | ⟨j, m⟩
    · exact fig2Core_step_le (.inl ()) (.inr i₂) (.inl ()) hcore
    · have h := fig2Core_step_le (.inl ()) (.inr i₂) (.inr j) hcore; simp only [fig3Dist]; omega
  · obtain ⟨heven, hk₁⟩ := hadj; rw [fig3Dist_inr_zero_left hk₁ b]
    have hcore : fig2CoreGraph.Adj (.inr i₁) (.inl ()) := heven
    rcases b with ⟨⟩ | ⟨j, m⟩
    · exact fig2Core_step_le (.inr i₁) (.inl ()) (.inl ()) hcore
    · have h := fig2Core_step_le (.inr i₁) (.inl ()) (.inr j) hcore; simp only [fig3Dist]; omega
  · rcases hadj with ⟨hk₁, hk₂, hc⟩ | ⟨rfl, hstep⟩
    · rw [fig3Dist_inr_zero_left hk₁ b, fig3Dist_inr_zero_left hk₂ b]
      have hcore : fig2CoreGraph.Adj (.inr i₁) (.inr i₂) := hc
      rcases b with ⟨⟩ | ⟨j, m⟩
      · exact fig2Core_step_le (.inr i₁) (.inr i₂) (.inl ()) hcore
      · have h := fig2Core_step_le (.inr i₁) (.inr i₂) (.inr j) hcore; dsimp only; omega
    · rcases b with ⟨⟩ | ⟨j, m⟩
      · simp only [fig3Dist, Nat.dist] at hstep ⊢; omega
      · by_cases hij : i₁ = j <;>
          simp only [fig3Dist, hij, ↓reduceIte, Nat.dist] at hstep ⊢ <;> omega
/-- For `2 ≤ r`, `fig3BaseGraph r` is connected. -/
theorem connected_fig3BaseGraph {r : ℕ} (hr : 2 ≤ r) : (fig3BaseGraph r).Connected :=
  let _ : Nonempty (Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i)) := ⟨.inl ()⟩
  ⟨fun a b ↦ SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edist_fig3BaseGraph_le hr a b))⟩
private theorem fig2Core_even_dist_le_two :
    ∀ i j : Fin 6, i.val % 2 = 0 → j.val % 2 = 0 → fig2CoreDist (.inr i) (.inr j) ≤ 2 := by
  decide
private theorem fig2Core_hub_even :
    ∀ j : Fin 6, j.val % 2 = 0 → fig2CoreDist (.inl ()) (.inr j) = 1 := by decide
private theorem fig2Core_hub_odd :
    ∀ j : Fin 6, j.val % 2 ≠ 0 → fig2CoreDist (.inl ()) (.inr j) = 2 := by decide
private theorem fig2Core_antipode_parity :
    ∀ i : Fin 6, (i + 3).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by decide
private theorem eccent_fig3BaseGraph_inl {r : ℕ} (hr : 2 ≤ r) :
    (fig3BaseGraph r).eccent (.inl ()) = r := by
  have hconn := connected_fig3BaseGraph hr
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
  · rintro (u | ⟨j, m⟩)
    · obtain rfl : u = () := rfl; rw [SimpleGraph.edist_self]; exact zero_le
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig3BaseGraph_eq hr, Nat.cast_le]
      have hm := m.isLt; simp only [fig3Dist, fig3BranchLen_apply] at hm ⊢
      by_cases hj : j.val % 2 = 0
      · have hc := fig2Core_hub_even j hj; simp only [hj, ↓reduceIte] at hm; omega
      · have hc := fig2Core_hub_odd j hj; simp only [hj, ↓reduceIte] at hm; omega
  · let w : Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i) :=
      .inr ⟨0, ⟨r - 1, by simp [fig3BranchLen_apply]; omega⟩⟩
    calc (r : ℕ∞) = ((fig3BaseGraph r).dist (.inl ()) w : ℕ∞) := by
          rw [dist_fig3BaseGraph_eq hr, Nat.cast_inj]
          have h0 : fig2CoreDist (.inl ()) (.inr 0) = 1 := by decide
          simp only [w, fig3Dist, h0]; omega
      _ = (fig3BaseGraph r).edist (.inl ()) w := (hconn _ _).coe_dist_eq_edist
      _ ≤ (fig3BaseGraph r).eccent (.inl ()) := (fig3BaseGraph r).edist_le_eccent
private theorem eccent_fig3BaseGraph_inr_bounds {r : ℕ} (hr : 2 ≤ r)
    (i : Fin 6) (k : Fin (fig3BranchLen r i)) :
    ((r + 1 : ℕ) : ℕ∞) ≤ (fig3BaseGraph r).eccent (.inr ⟨i, k⟩) ∧
      (fig3BaseGraph r).eccent (.inr ⟨i, k⟩) ≤ ((2 * r : ℕ) : ℕ∞) := by
  have hconn := connected_fig3BaseGraph hr
  refine ⟨?_, SimpleGraph.eccent_le_iff _ _ |>.mpr ?_⟩
  · let w : Unit ⊕ Σ j : Fin 6, Fin (fig3BranchLen r j) :=
      .inr ⟨i + 3, ⟨fig3BranchLen r (i + 3) - 1, by
        simp only [fig3BranchLen_apply]; split_ifs <;> omega⟩⟩
    obtain ⟨hne, h3⟩ := fig2Core_antipode i
    have hi3 := fig2Core_antipode_parity i
    calc ((r + 1 : ℕ) : ℕ∞) ≤ ((fig3BaseGraph r).dist (.inr ⟨i, k⟩) w : ℕ∞) := by
          rw [dist_fig3BaseGraph_eq hr, Nat.cast_le]
          simp only [w, fig3Dist, hne.symm, ↓reduceIte, h3, fig3BranchLen_apply, hi3]
          by_cases hi : i.val % 2 = 0 <;> simp [hi] <;> omega
      _ = (fig3BaseGraph r).edist (.inr ⟨i, k⟩) w := (hconn _ _).coe_dist_eq_edist
      _ ≤ (fig3BaseGraph r).eccent (.inr ⟨i, k⟩) := (fig3BaseGraph r).edist_le_eccent
  · rintro (⟨⟩ | ⟨j, m⟩)
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig3BaseGraph_eq hr, Nat.cast_le]
      have hj := fig2Core_le_three (.inr i) (.inl ()); have hk := k.isLt
      simp only [fig3Dist, fig3BranchLen_apply] at hk ⊢; split_ifs at hk <;> omega
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig3BaseGraph_eq hr, Nat.cast_le]
      have hj := fig2Core_le_three (.inr i) (.inr j)
      have hk := k.isLt; have hm := m.isLt; simp only [fig3BranchLen_apply] at hk hm
      by_cases hij : i = j
      · subst hij; simp only [fig3Dist, ↓reduceIte, Nat.dist]; split_ifs at hk hm <;> omega
      · simp only [fig3Dist, hij, ↓reduceIte]
        by_cases hi : i.val % 2 = 0 <;> by_cases hj0 : j.val % 2 = 0
        · have he2 := fig2Core_even_dist_le_two i j hi hj0
          simp only [hi, hj0, ↓reduceIte] at hk hm; omega
        all_goals (simp only [hi, hj0, ↓reduceIte] at hk hm; omega)
private theorem eccent_fig3BaseGraph_tip {r : ℕ} (hr : 2 ≤ r) :
    (fig3BaseGraph r).eccent
      (.inr ⟨0, ⟨r - 1, by simp [fig3BranchLen_apply]; omega⟩⟩) = ((2 * r : ℕ) : ℕ∞) := by
  have hconn := connected_fig3BaseGraph hr
  let u : Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i) :=
    .inr ⟨0, ⟨r - 1, by simp [fig3BranchLen_apply]; omega⟩⟩
  let v : Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i) :=
    .inr ⟨3, ⟨r - 2, by simp [fig3BranchLen_apply]; omega⟩⟩
  refine le_antisymm (eccent_fig3BaseGraph_inr_bounds hr 0 _).2 ?_
  calc ((2 * r : ℕ) : ℕ∞) = ((fig3BaseGraph r).dist u v : ℕ∞) := by
        rw [dist_fig3BaseGraph_eq hr, Nat.cast_inj]
        have h3 : fig2CoreDist (.inr 0) (.inr 3) = 3 := by decide
        have hne : (0 : Fin 6) ≠ 3 := by decide
        simp only [u, v, fig3Dist, hne, ↓reduceIte, h3]; omega
    _ = (fig3BaseGraph r).edist u v := (hconn u v).coe_dist_eq_edist
    _ ≤ (fig3BaseGraph r).eccent u := (fig3BaseGraph r).edist_le_eccent
/-- At `r = 2`, `fig3BaseGraph 2` has `10` vertices. -/
theorem card_fig3BaseGraph_two :
    Fintype.card (Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen 2 i)) = 10 := by decide
/-- For `2 ≤ r`, `fig3BaseGraph r` has `ℕ`-valued radius `r`. -/
theorem toNat_radius_fig3BaseGraph {r : ℕ} (hr : 2 ≤ r) : (fig3BaseGraph r).radius.toNat = r := by
  have hrad : (fig3BaseGraph r).radius = r := by
    refine le_antisymm
      ((fig3BaseGraph r).radius_le_eccent.trans_eq (eccent_fig3BaseGraph_inl hr)) (le_iInf ?_)
    rintro (⟨⟩ | ⟨i, k⟩)
    · exact (eccent_fig3BaseGraph_inl hr).ge
    · exact (Nat.cast_le.mpr (by omega : r ≤ r + 1)).trans
        (eccent_fig3BaseGraph_inr_bounds hr i k).1
  rw [hrad, ENat.toNat_natCast]
/-- For `2 ≤ r`, `fig3BaseGraph r` has diameter `2 * r`. -/
theorem diam_fig3BaseGraph {r : ℕ} (hr : 2 ≤ r) : (fig3BaseGraph r).diam = 2 * r := by
  have hed : (fig3BaseGraph r).ediam = ((2 * r : ℕ) : ℕ∞) := by
    refine le_antisymm (iSup_le ?_)
      ((eccent_fig3BaseGraph_tip hr).symm ▸ (fig3BaseGraph r).eccent_le_ediam)
    rintro (⟨⟩ | ⟨i, k⟩)
    · rw [eccent_fig3BaseGraph_inl hr, Nat.cast_le]; omega
    · exact (eccent_fig3BaseGraph_inr_bounds hr i k).2
  rw [SimpleGraph.diam, hed, ENat.toNat_natCast]
/-- For `2 ≤ r`, `.inl ()` is the unique central vertex of `fig3BaseGraph r`. -/
theorem center_fig3BaseGraph {r : ℕ} (hr : 2 ≤ r) : (fig3BaseGraph r).center = {.inl ()} := by
  have hrad : (fig3BaseGraph r).radius = r := by
    rw [← (connected_fig3BaseGraph hr).coe_toNat_radius, toNat_radius_fig3BaseGraph hr]
  ext a; rcases a with u | ⟨i, k⟩
  · obtain rfl : u = () := rfl
    rw [SimpleGraph.mem_center_iff, eccent_fig3BaseGraph_inl hr, hrad, Set.mem_singleton_iff]
    exact iff_of_true rfl rfl
  · simp only [SimpleGraph.mem_center_iff, hrad, Set.mem_singleton_iff, reduceCtorEq, iff_false]
    intro heq; have hlb := (eccent_fig3BaseGraph_inr_bounds hr i k).1
    rw [heq, Nat.cast_le] at hlb; omega
/-- Complete metric specification of `fig3BaseGraph r` for `2 ≤ r`. -/
theorem fig3BaseGraph_spec {r : ℕ} (hr : 2 ≤ r) :
    (fig3BaseGraph r).Connected ∧ (fig3BaseGraph r).radius.toNat = r ∧
      (fig3BaseGraph r).diam = 2 * r ∧ (fig3BaseGraph r).center = {.inl ()} :=
  ⟨connected_fig3BaseGraph hr, toNat_radius_fig3BaseGraph hr,
    diam_fig3BaseGraph hr, center_fig3BaseGraph hr⟩
/-- For `2 ≤ r`, `fig3BaseGraph r` is not isomorphic to `pathGraph (2 * r + 1)`. -/
theorem isEmpty_fig3BaseGraph_iso_pathGraph {r : ℕ} (hr : 2 ≤ r) :
    IsEmpty (fig3BaseGraph r ≃g SimpleGraph.pathGraph (2 * r + 1)) := by
  refine ⟨fun e ↦ ?_⟩
  let z0 : ∀ i : Fin 6, Fin (fig3BranchLen r i) :=
    fun i ↦ ⟨0, by simp only [fig3BranchLen_apply]; split_ifs <;> omega⟩
  have hadj0 : (fig3BaseGraph r).Adj (.inl ()) (.inr ⟨0, z0 0⟩) := ⟨by decide, rfl⟩
  have hadj2 : (fig3BaseGraph r).Adj (.inl ()) (.inr ⟨2, z0 2⟩) := ⟨by decide, rfl⟩
  have hadj4 : (fig3BaseGraph r).Adj (.inl ()) (.inr ⟨4, z0 4⟩) := ⟨by decide, rfl⟩
  have ha0 := SimpleGraph.pathGraph_adj.mp (e.map_rel_iff.mpr hadj0)
  have ha2 := SimpleGraph.pathGraph_adj.mp (e.map_rel_iff.mpr hadj2)
  have ha4 := SimpleGraph.pathGraph_adj.mp (e.map_rel_iff.mpr hadj4)
  have hne : ∀ i₁ i₂ : Fin 6, i₁ ≠ i₂ →
      (e (.inr ⟨i₁, z0 i₁⟩)).val ≠ (e (.inr ⟨i₂, z0 i₂⟩)).val := fun i₁ i₂ hne ↦
    Fin.val_ne_of_ne (e.injective.ne fun h ↦ by
      injection h with h; exact hne (Sigma.mk.inj_iff.mp h).1)
  have := hne 0 2 (by decide); have := hne 0 4 (by decide); have := hne 2 4 (by decide); omega
/-- For `2 ≤ r` and nonempty `H`, replacing `.inl ()` in `fig3BaseGraph r` with `H` yields a
connected graph of radius `r`, diameter `2 * r`, and center isomorphic to `H`. -/
theorem exists_fig3_center_iso {W : Type*} [Nonempty W] {r : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph W) :
    (replaceVertexWith (fig3BaseGraph r) (.inl ()) H).Connected ∧
      (replaceVertexWith (fig3BaseGraph r) (.inl ()) H).radius.toNat = r ∧
      (replaceVertexWith (fig3BaseGraph r) (.inl ()) H).diam = 2 * r ∧
      Nonempty ((replaceVertexWith (fig3BaseGraph r) (.inl ()) H).induce
        (replaceVertexWith (fig3BaseGraph r) (.inl ()) H).center ≃g H) := by
  have hcard : 1 < Nat.card (Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i)) :=
    natCard_one_lt_iff_nontrivial.mpr ⟨.inl (),
      .inr ⟨0, ⟨0, by simp [fig3BranchLen_apply]; omega⟩⟩, by simp⟩
  obtain ⟨hconn, hrad, hdiam, hcent⟩ := fig3BaseGraph_spec hr
  obtain ⟨hcG, hrG, hdG, hiso⟩ := prop_one_replaceVertexWith hconn hcard (by omega) hcent H
  exact ⟨hcG, hrG.trans hrad, hdG.trans hdiam, hiso⟩
/-- For every `2 ≤ r` and finite `H`, the realization built from `fig3BaseGraph r` is
non-isomorphic to `hedetniemiGraph r H`. -/
theorem isEmpty_fig3_replace_iso_hedetniemi {W : Type*} [Finite W] {r : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph W) :
    IsEmpty (replaceVertexWith (fig3BaseGraph r) (.inl ()) H ≃g hedetniemiGraph r H) := by
  classical have := Fintype.ofFinite W; refine ⟨fun e ↦ ?_⟩
  have hcard := Fintype.card_congr e.toEquiv; simp only [Fintype.card_sum] at hcard
  have hc1 := card_subtype_ne (.inl () : Unit ⊕ Σ i : Fin 6, Fin (fig3BranchLen r i))
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fin.sum_univ_six] at hc1
  simp only [Fintype.card_fin] at hc1
  have h0 : fig3BranchLen r 0 = r := rfl; have h1 : fig3BranchLen r 1 = r - 1 := rfl
  have h2 : fig3BranchLen r 2 = r := rfl; have h3 : fig3BranchLen r 3 = r - 1 := rfl
  have h4 : fig3BranchLen r 4 = r := rfl; have h5 : fig3BranchLen r 5 = r - 1 := rfl
  have hc2 := card_subtype_ne (pathMidVertex r); rw [Fintype.card_fin] at hc2
  rw [h0, h1, h2, h3, h4, h5] at hc1; omega

/-! ### Disjoint path attachment on self-centered graphs -/

/-- The simple graph on `W × Fin t` formed by attaching vertex-disjoint copies of `pathGraph t` to
the vertices of `H`, identifying each `w : W` with `(w, 0)`. -/
def attachDisjointPaths {W : Type*} (H : SimpleGraph W) (t : ℕ) : SimpleGraph (W × Fin t) where
  Adj p q := (p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) ∨
    (p.1 = q.1 ∧ (SimpleGraph.pathGraph t).Adj p.2 q.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hp, hq, ha⟩ ↦ .inl ⟨hq, hp, ha.symm⟩)
    fun ⟨heq, ha⟩ ↦ .inr ⟨heq.symm, ha.symm⟩⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, _, ha⟩ ↦ H.loopless.irrefl p.1 ha)
    fun ⟨_, ha⟩ ↦ (SimpleGraph.pathGraph t).loopless.irrefl p.2 ha⟩
/-- Definitional unfolding of `attachDisjointPaths`. -/
theorem attachDisjointPaths_def {W : Type*} (H : SimpleGraph W) (t : ℕ) :
    attachDisjointPaths H t =
      { Adj := fun p q ↦ (p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) ∨
          (p.1 = q.1 ∧ (SimpleGraph.pathGraph t).Adj p.2 q.2)
        symm := (attachDisjointPaths H t).symm
        loopless := (attachDisjointPaths H t).loopless } := rfl
/-- Adjacency characterization of `attachDisjointPaths H t`. -/
@[simp, grind =] theorem attachDisjointPaths_adj {W : Type*} {H : SimpleGraph W} {t : ℕ}
    {p q : W × Fin t} : (attachDisjointPaths H t).Adj p q ↔
      (p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) ∨
        (p.1 = q.1 ∧ (SimpleGraph.pathGraph t).Adj p.2 q.2) := Iff.rfl
/-- Along level `0`, adjacency in `attachDisjointPaths H t` coincides with adjacency in `H`. -/
theorem attachDisjointPaths_adj_zero_zero {W : Type*} {H : SimpleGraph W} {t : ℕ}
    (ht : 1 ≤ t) {u v : W} :
    (attachDisjointPaths H t).Adj (u, ⟨0, ht⟩) (v, ⟨0, ht⟩) ↔ H.Adj u v := by
  simp only [attachDisjointPaths_adj, true_and]
  exact ⟨fun h ↦ h.elim id fun ⟨_, hp⟩ ↦ ((SimpleGraph.pathGraph t).loopless.irrefl _ hp).elim,
    Or.inl⟩
/-- Within a single fiber `{u} × Fin t`, adjacency coincides with `pathGraph t` adjacency. -/
theorem attachDisjointPaths_adj_same_fst {W : Type*} {H : SimpleGraph W} {t : ℕ}
    {u : W} {k m : Fin t} :
    (attachDisjointPaths H t).Adj (u, k) (u, m) ↔ (SimpleGraph.pathGraph t).Adj k m := by
  simp only [attachDisjointPaths_adj, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨_, _, hH⟩ ↦ (H.loopless.irrefl u hH).elim) id, Or.inr⟩
/-- Decidable adjacency for `attachDisjointPaths H t`. -/
instance instDecidableRelAttachDisjointPathsAdj {W : Type*} (H : SimpleGraph W) (t : ℕ)
    [DecidableEq W] [DecidableRel H.Adj] : DecidableRel (attachDisjointPaths H t).Adj := fun p q ↦
  inferInstanceAs (Decidable ((p.2.val = 0 ∧ q.2.val = 0 ∧ H.Adj p.1 q.1) ∨
    (p.1 = q.1 ∧ (SimpleGraph.pathGraph t).Adj p.2 q.2)))
/-- When `t = 1`, nothing is attached and `attachDisjointPaths H 1` is isomorphic to `H`. -/
def attachDisjointPathsOneIso {W : Type*} (H : SimpleGraph W) : attachDisjointPaths H 1 ≃g H where
  toFun := Prod.fst
  invFun u := (u, 0)
  left_inv := by intro p; exact Prod.ext rfl (Subsingleton.elim 0 p.2)
  right_inv := by intro _; rfl
  map_rel_iff' := by
    rintro ⟨u, k⟩ ⟨v, m⟩
    obtain rfl := Subsingleton.elim k 0; obtain rfl := Subsingleton.elim m 0
    exact (attachDisjointPaths_adj_zero_zero le_rfl).symm
/-- Evaluation of `attachDisjointPathsOneIso H` on `p`. -/
@[simp, grind =] theorem attachDisjointPathsOneIso_apply {W : Type*} (H : SimpleGraph W)
    (p : W × Fin 1) : attachDisjointPathsOneIso H p = p.1 := rfl
/-- Evaluation of `(attachDisjointPathsOneIso H).symm` on `u`. -/
@[simp, grind =] theorem attachDisjointPathsOneIso_symm_apply {W : Type*} (H : SimpleGraph W)
    (u : W) : (attachDisjointPathsOneIso H).symm u = (u, 0) := rfl
/-- Pulling back `attachDisjointPaths H t` along `w ↦ (w, ⟨0, ht⟩)` recovers `H`. -/
@[simp] theorem comap_attachDisjointPaths_zero {W : Type*} (H : SimpleGraph W) {t : ℕ}
    (ht : 1 ≤ t) : (attachDisjointPaths H t).comap (fun w : W ↦ (w, ⟨0, ht⟩)) = H := by
  ext u v; exact attachDisjointPaths_adj_zero_zero ht

private def attachBaseHom {W : Type*} (H : SimpleGraph W) {t : ℕ} (ht : 1 ≤ t) :
    H →g attachDisjointPaths H t := ⟨fun u ↦ (u, ⟨0, ht⟩), fun hab ↦ .inl ⟨rfl, rfl, hab⟩⟩
private def attachFiberHom {W : Type*} (H : SimpleGraph W) (t : ℕ) (u : W) :
    SimpleGraph.pathGraph t →g attachDisjointPaths H t :=
  ⟨fun k ↦ (u, k), fun hab ↦ .inr ⟨rfl, hab⟩⟩

/-- Shortest-path distance in `attachDisjointPaths H t` on the same attached path `{u} × Fin t`. -/
@[simp] theorem dist_attachDisjointPaths_same {W : Type*} (H : SimpleGraph W) {t : ℕ}
    (u : W) (k m : Fin t) :
    (attachDisjointPaths H t).dist (u, k) (u, m) = Nat.dist k.val m.val := by
  classical
  have hed : (attachDisjointPaths H t).edist (u, k) (u, m) ≤ Nat.dist k.val m.val := by
    have h1 := (attachFiberHom H t u).edist_le k m
    rwa [SimpleGraph.edist_pathGraph, ← SimpleGraph.dist_pathGraph,
      SimpleGraph.dist_pathGraph_eq_natDist] at h1
  have hr := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
  refine le_antisymm (ENat.toNat_le_of_le_natCast hed) ?_
  have hle := le_dist_of_adj_step
    (fun p : W × Fin t ↦ if p.1 = u then Nat.dist p.2.val m.val else p.2.val + m.val + 1)
    (by simp) (fun {p q} hadj ↦ ?_) hr
  · simpa using hle
  · rcases hadj with ⟨hp, hq, _⟩ | ⟨heq, hp⟩
    · simp only [hp, hq, zero_add]
      by_cases h1 : p.1 = u <;> by_cases h2 : q.1 = u <;>
        simp only [h1, h2, ↓reduceIte, Nat.dist_zero_left] <;> omega
    · have hstep := SimpleGraph.pathGraph_adj.mp hp; rw [heq]
      by_cases h1 : q.1 = u
      · simp only [h1, ↓reduceIte, Nat.dist]; omega
      · simp only [h1, ↓reduceIte]; omega
/-- Extended distance in `attachDisjointPaths H t` on the same attached path `{u} × Fin t`. -/
@[simp] theorem edist_attachDisjointPaths_same {W : Type*} (H : SimpleGraph W) {t : ℕ}
    (u : W) (k m : Fin t) :
    (attachDisjointPaths H t).edist (u, k) (u, m) = Nat.dist k.val m.val := by
  have hed : (attachDisjointPaths H t).edist (u, k) (u, m) ≤ Nat.dist k.val m.val := by
    have h1 := (attachFiberHom H t u).edist_le k m
    rwa [SimpleGraph.edist_pathGraph, ← SimpleGraph.dist_pathGraph,
      SimpleGraph.dist_pathGraph_eq_natDist] at h1
  have hr := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
  rw [← hr.coe_dist_eq_edist, dist_attachDisjointPaths_same]
private theorem edist_attachDisjointPaths_of_ne_le {W : Type*} {H : SimpleGraph W} {t : ℕ}
    (hH : H.Connected) (u v : W) (k m : Fin t) :
    (attachDisjointPaths H t).edist (u, k) (v, m) ≤ (k.val + H.dist u v + m.val : ℕ) := by
  have ht : 1 ≤ t := Nat.one_le_of_lt k.isLt
  let z0 : Fin t := ⟨0, ht⟩
  have h1 : (attachDisjointPaths H t).edist (u, k) (u, z0) ≤ k.val := by
    rw [edist_attachDisjointPaths_same]; simp [z0, Nat.dist_zero_right]
  have h2 : (attachDisjointPaths H t).edist (u, z0) (v, z0) ≤ H.dist u v :=
    ((attachBaseHom H ht).edist_le u v).trans_eq (hH u v).coe_dist_eq_edist.symm
  have h3 : (attachDisjointPaths H t).edist (v, z0) (v, m) ≤ m.val := by
    rw [edist_attachDisjointPaths_same]; simp [z0, Nat.dist_zero_left]
  push_cast
  exact SimpleGraph.edist_triangle.trans
    (add_le_add (SimpleGraph.edist_triangle.trans (add_le_add h1 h2)) h3)

/-- If `H` is connected and `1 ≤ t`, then `attachDisjointPaths H t` is connected. -/
theorem connected_attachDisjointPaths {W : Type*} {H : SimpleGraph W} {t : ℕ}
    (hH : H.Connected) (ht : 1 ≤ t) : (attachDisjointPaths H t).Connected := by
  have : Nonempty W := hH.nonempty
  have : Nonempty (W × Fin t) := ⟨(Classical.arbitrary W, ⟨0, ht⟩)⟩
  exact ⟨fun ⟨u, k⟩ ⟨v, m⟩ ↦ SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edist_attachDisjointPaths_of_ne_le hH u v k m))⟩
/-- For connected `H` and `u ≠ v`, `dist (u, k) (v, m) = k.val + H.dist u v + m.val`. -/
theorem dist_attachDisjointPaths_of_ne {W : Type*} {H : SimpleGraph W} {t : ℕ}
    (hH : H.Connected) {u v : W} (hne : u ≠ v) (k m : Fin t) :
    (attachDisjointPaths H t).dist (u, k) (v, m) = k.val + H.dist u v + m.val := by
  classical
  have hed := edist_attachDisjointPaths_of_ne_le hH u v k m
  have hr := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
  refine le_antisymm (ENat.toNat_le_of_le_natCast hed) ?_
  let f : W × Fin t → ℕ := fun p ↦
    if p.1 = v then Nat.dist p.2.val m.val else p.2.val + H.dist p.1 v + m.val
  have hfz : ∀ x : W, ∀ z : Fin t, z.val = 0 → f (x, z) = H.dist x v + m.val := fun x z hz ↦ by
    simp only [f, hz, zero_add]
    split_ifs with hx
    · subst hx; rw [SimpleGraph.dist_self, zero_add, Nat.dist_zero_left]
    · rfl
  have hle := le_dist_of_adj_step f (by simp [f]) (fun {p q} hadj ↦ ?_) hr
  · simpa [f, hne] using hle
  · obtain ⟨u₁, k₁⟩ := p; obtain ⟨u₂, k₂⟩ := q
    rcases hadj with ⟨hk₁, hk₂, hadjH⟩ | ⟨heq, hp⟩
    · dsimp only at hk₁ hk₂ hadjH
      rw [hfz u₁ k₁ hk₁, hfz u₂ k₂ hk₂]; have htri := dist_adj_step_le hH hadjH v; omega
    · dsimp only at heq hp; subst heq
      have hstep := SimpleGraph.pathGraph_adj.mp hp; dsimp only [f]
      by_cases h1 : u₁ = v
      · simp only [h1, ↓reduceIte, Nat.dist]; omega
      · simp only [h1, ↓reduceIte]; omega
/-- Extended shortest-path distance in `attachDisjointPaths H t` between distinct fibers `u ≠ v`. -/
theorem edist_attachDisjointPaths_of_ne {W : Type*} {H : SimpleGraph W} {t : ℕ}
    (hH : H.Connected) {u v : W} (hne : u ≠ v) (k m : Fin t) :
    (attachDisjointPaths H t).edist (u, k) (v, m) = (k.val + H.dist u v + m.val : ℕ) := by
  have ht : 1 ≤ t := Nat.one_le_of_lt k.isLt
  rw [← (connected_attachDisjointPaths hH ht (u, k) (v, m)).coe_dist_eq_edist,
    dist_attachDisjointPaths_of_ne hH hne]
/-- When `H` is finite, connected, and self-centered of common radius/diameter `z ≥ 1`, every
vertex `(u, k)` in `attachDisjointPaths H t` has eccentricity `k.val + z + (t - 1)`. -/
theorem eccent_attachDisjointPaths_of_pos {W : Type*} [Finite W] {H : SimpleGraph W} {z t : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z) (hz : 1 ≤ z)
    (u : W) (k : Fin t) :
    (attachDisjointPaths H t).eccent (u, k) = ((k.val + z + (t - 1) : ℕ) : ℕ∞) := by
  have ht : 1 ≤ t := Nat.one_le_of_lt k.isLt
  have hrad_enat : H.radius = z := by rw [← hrad, hH.coe_toNat_radius]
  have hediam_enat : H.ediam = z := by
    rw [← hdiam]; exact (SimpleGraph.natCast_diam_eq_ediam_iff.mpr hH.ediam_ne_top).symm
  have hecc_u : (H.eccent u).toNat = z := by
    have hle1 := H.radius_le_eccent (u := u); have hle2 := H.eccent_le_ediam (u := u)
    rw [hrad_enat] at hle1; rw [hediam_enat] at hle2
    rw [le_antisymm hle2 hle1, ENat.toNat_natCast]
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
  · rintro ⟨v, m⟩; rcases eq_or_ne u v with rfl | hne
    · rw [edist_attachDisjointPaths_same, Nat.cast_le]; have hm := m.isLt; simp only [Nat.dist]
      omega
    · rw [edist_attachDisjointPaths_of_ne hH hne, Nat.cast_le]
      have hd : H.dist u v ≤ z := hecc_u ▸ hH.dist_le_toNat_eccent u v; have hm := m.isLt; omega
  · obtain ⟨v₀, hv₀⟩ := hH.exists_dist_eq_toNat_eccent u; rw [hecc_u] at hv₀
    have hne : u ≠ v₀ := fun h ↦ by subst h; rw [SimpleGraph.dist_self] at hv₀; omega
    exact (edist_attachDisjointPaths_of_ne hH hne k ⟨t - 1, by omega⟩).trans
      (congrArg (fun x ↦ ((k.val + x + (t - 1) : ℕ) : ℕ∞)) hv₀) ▸
      (attachDisjointPaths H t).edist_le_eccent
/-- Radius formula `(attachDisjointPaths H t).radius.toNat = z + t - 1` under `1 ≤ z ∨ t = 1`. -/
theorem toNat_radius_attachDisjointPaths {W : Type*} [Finite W] {H : SimpleGraph W} {z t : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z)
    (ht : 1 ≤ t) (hz : 1 ≤ z ∨ t = 1) :
    (attachDisjointPaths H t).radius.toNat = z + t - 1 := by
  rcases hz with hz1 | rfl
  · have : Nonempty W := hH.nonempty
    let u₀ : W := Classical.arbitrary W
    have hr : (attachDisjointPaths H t).radius = ((z + t - 1 : ℕ) : ℕ∞) := by
      refine le_antisymm ?_ (le_iInf fun ⟨u, k⟩ ↦ ?_)
      · refine (attachDisjointPaths H t).radius_le_eccent (u := (u₀, ⟨0, ht⟩)) |>.trans_eq ?_
        rw [eccent_attachDisjointPaths_of_pos hH hrad hdiam hz1]; congr 1; dsimp only; omega
      · rw [eccent_attachDisjointPaths_of_pos hH hrad hdiam hz1, Nat.cast_le]; omega
    rw [hr, ENat.toNat_natCast]
  · rw [← (attachDisjointPathsOneIso H).toNat_radius_eq, hrad]; omega
/-- Diameter formula `(attachDisjointPaths H t).diam = 2 * (t - 1) + z` under `1 ≤ z ∨ t = 1`. -/
theorem diam_attachDisjointPaths {W : Type*} [Finite W] {H : SimpleGraph W} {z t : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z)
    (ht : 1 ≤ t) (hz : 1 ≤ z ∨ t = 1) :
    (attachDisjointPaths H t).diam = 2 * (t - 1) + z := by
  rcases hz with hz1 | rfl
  · have : Nonempty W := hH.nonempty
    let u₀ : W := Classical.arbitrary W
    have hd : (attachDisjointPaths H t).ediam = ((2 * (t - 1) + z : ℕ) : ℕ∞) := by
      refine le_antisymm (iSup_le fun ⟨u, k⟩ ↦ ?_) ?_
      · rw [eccent_attachDisjointPaths_of_pos hH hrad hdiam hz1, Nat.cast_le]
        have hk := k.isLt; omega
      · calc ((2 * (t - 1) + z : ℕ) : ℕ∞)
            = (attachDisjointPaths H t).eccent (u₀, ⟨t - 1, by omega⟩) := by
              rw [eccent_attachDisjointPaths_of_pos hH hrad hdiam hz1]; congr 1; dsimp only; omega
          _ ≤ (attachDisjointPaths H t).ediam := (attachDisjointPaths H t).eccent_le_ediam
    rw [SimpleGraph.diam, hd, ENat.toNat_natCast]
  · rw [← (attachDisjointPathsOneIso H).diam_eq, hdiam]; omega
/-- Center `(attachDisjointPaths H t).center = {p | p.2.val = 0}` under `1 ≤ z ∨ t = 1`. -/
theorem center_attachDisjointPaths {W : Type*} [Finite W] {H : SimpleGraph W} {z t : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z)
    (ht : 1 ≤ t) (hz : 1 ≤ z ∨ t = 1) :
    (attachDisjointPaths H t).center = {p : W × Fin t | p.2.val = 0} := by
  have hconnG := connected_attachDisjointPaths hH ht
  rcases hz with hz1 | rfl
  · have hradG : (attachDisjointPaths H t).radius = ((z + t - 1 : ℕ) : ℕ∞) := by
      rw [← hconnG.coe_toNat_radius, toNat_radius_attachDisjointPaths hH hrad hdiam ht (.inl hz1)]
    ext ⟨u, k⟩
    rw [SimpleGraph.mem_center_iff, eccent_attachDisjointPaths_of_pos hH hrad hdiam hz1,
      hradG, Nat.cast_inj, Set.mem_ofPred_eq]; dsimp only; omega
  · have : Nonempty W := hH.nonempty; have : Nonempty (W × Fin 1) := ⟨(Classical.arbitrary W, 0)⟩
    have hH_eq : H.radius = H.ediam := by
      rw [← hH.coe_toNat_radius, hrad, ← hdiam,
        SimpleGraph.natCast_diam_eq_ediam_iff.mpr hH.ediam_ne_top]
    have hG_eq : (attachDisjointPaths H 1).radius = (attachDisjointPaths H 1).ediam := by
      rw [← (attachDisjointPathsOneIso H).radius_eq, ← (attachDisjointPathsOneIso H).ediam_eq,
        hH_eq]
    rw [(attachDisjointPaths H 1).center_eq_univ_iff_radius_eq_ediam.mpr hG_eq]
    ext ⟨u, k⟩; simp [Fin.eq_zero k]
/-- Range characterization of `(attachDisjointPaths H t).center` via `w ↦ (w, ⟨0, ht⟩)`. -/
theorem center_attachDisjointPaths_eq_range {W : Type*} [Finite W] {H : SimpleGraph W} {z t : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z)
    (ht : 1 ≤ t) (hz : 1 ≤ z ∨ t = 1) :
    (attachDisjointPaths H t).center = Set.range (fun w : W ↦ (w, (⟨0, ht⟩ : Fin t))) := by
  rw [center_attachDisjointPaths hH hrad hdiam ht hz]
  ext ⟨u, k⟩; simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq, Fin.ext_iff]
  exact ⟨fun hk ↦ ⟨u, rfl, hk.symm⟩, fun ⟨_, _, hk⟩ ↦ hk.symm⟩
/-- Isomorphism between the center induced subgraph of `attachDisjointPaths H t` and `H`. -/
def attachDisjointPathsCenterIso {W : Type*} [Finite W] {H : SimpleGraph W} {z t : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z)
    (ht : 1 ≤ t) (hz : 1 ≤ z ∨ t = 1) :
    (attachDisjointPaths H t).induce (attachDisjointPaths H t).center ≃g H where
  toFun p := p.1.1
  invFun u := ⟨(u, ⟨0, ht⟩), by rw [center_attachDisjointPaths hH hrad hdiam ht hz]; rfl⟩
  left_inv := by
    rintro ⟨⟨u, k⟩, hp⟩
    rw [center_attachDisjointPaths hH hrad hdiam ht hz, Set.mem_ofPred_eq] at hp
    exact Subtype.ext (Prod.ext rfl (Fin.ext hp.symm))
  right_inv := by intro _; rfl
  map_rel_iff' := by
    rintro ⟨⟨u, k⟩, hp⟩ ⟨⟨v, m⟩, hq⟩
    rw [center_attachDisjointPaths hH hrad hdiam ht hz, Set.mem_ofPred_eq] at hp hq
    obtain rfl : k = ⟨0, ht⟩ := Fin.ext hp; obtain rfl : m = ⟨0, ht⟩ := Fin.ext hq
    exact (attachDisjointPaths_adj_zero_zero ht).symm
/-- Evaluation of `attachDisjointPathsCenterIso` on a central vertex. -/
@[simp, grind =] theorem attachDisjointPathsCenterIso_apply {W : Type*} [Finite W]
    {H : SimpleGraph W} {z t : ℕ} (hH : H.Connected) (hrad : H.radius.toNat = z)
    (hdiam : H.diam = z) (ht : 1 ≤ t) (hz : 1 ≤ z ∨ t = 1) (p : (attachDisjointPaths H t).center) :
    attachDisjointPathsCenterIso hH hrad hdiam ht hz p = p.1.1 := rfl
/-- Evaluation of `(attachDisjointPathsCenterIso ...).symm` on `u : W`. -/
@[simp, grind =] theorem attachDisjointPathsCenterIso_symm_apply {W : Type*} [Finite W]
    {H : SimpleGraph W} {z t : ℕ} (hH : H.Connected) (hrad : H.radius.toNat = z)
    (hdiam : H.diam = z) (ht : 1 ≤ t) (hz : 1 ≤ z ∨ t = 1) (u : W) :
    ((attachDisjointPathsCenterIso hH hrad hdiam ht hz).symm u).1 = (u, ⟨0, ht⟩) := rfl
/-- If `H` is a finite connected graph with `H.radius.toNat = z` and `H.diam = z`, `1 ≤ t`, and
`1 ≤ z ∨ t = 1`, then `G := attachDisjointPaths H t` is connected with `G.radius.toNat = z + t - 1`,
`G.diam = 2 * (t - 1) + z`, and induced center isomorphic to `H`. -/
theorem prop_two_attachDisjointPaths {W : Type*} [Finite W] {H : SimpleGraph W} {z t : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z)
    (ht : 1 ≤ t) (hz : 1 ≤ z ∨ t = 1) :
    (attachDisjointPaths H t).Connected ∧ (attachDisjointPaths H t).radius.toNat = z + t - 1 ∧
      (attachDisjointPaths H t).diam = 2 * (t - 1) + z ∧
      Nonempty ((attachDisjointPaths H t).induce (attachDisjointPaths H t).center ≃g H) :=
  ⟨connected_attachDisjointPaths hH ht, toNat_radius_attachDisjointPaths hH hrad hdiam ht hz,
    diam_attachDisjointPaths hH hrad hdiam ht hz,
    ⟨attachDisjointPathsCenterIso hH hrad hdiam ht hz⟩⟩
/-- Specialization of `prop_two_attachDisjointPaths` to `1 ≤ z`. -/
theorem prop_two_attachDisjointPaths_of_pos {W : Type*} [Finite W] {H : SimpleGraph W} {z t : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z) (ht : 1 ≤ t) (hz : 1 ≤ z) :
    (attachDisjointPaths H t).Connected ∧ (attachDisjointPaths H t).radius.toNat = z + t - 1 ∧
      (attachDisjointPaths H t).diam = 2 * (t - 1) + z ∧
      Nonempty ((attachDisjointPaths H t).induce (attachDisjointPaths H t).center ≃g H) :=
  prop_two_attachDisjointPaths hH hrad hdiam ht (.inl hz)
/-- Counterexample when `z = 0` and `t = 2`: on `H = (⊥ : SimpleGraph Unit)` ($K_1$), `H` is
connected with `H.radius.toNat = 0` and `H.diam = 0`, whereas `G := attachDisjointPaths H 2` ($P_2$)
is connected with `G.diam = 1 ≠ 2 * (2 - 1) + 0` and `2`-vertex center not isomorphic to `H`. -/
theorem prop_two_counterexample_unit_two :
    (⊥ : SimpleGraph Unit).Connected ∧ (⊥ : SimpleGraph Unit).radius.toNat = 0 ∧
      (⊥ : SimpleGraph Unit).diam = 0 ∧ (attachDisjointPaths (⊥ : SimpleGraph Unit) 2).Connected ∧
      (attachDisjointPaths (⊥ : SimpleGraph Unit) 2).diam = 1 ∧
      (attachDisjointPaths (⊥ : SimpleGraph Unit) 2).diam ≠ 2 * (2 - 1) + 0 ∧
      IsEmpty (((attachDisjointPaths (⊥ : SimpleGraph Unit) 2).induce
        (attachDisjointPaths (⊥ : SimpleGraph Unit) 2).center) ≃g (⊥ : SimpleGraph Unit)) := by
  let H : SimpleGraph Unit := ⊥; let G := attachDisjointPaths H 2
  have hH : H.Connected := ⟨fun u v ↦ by obtain rfl := Subsingleton.elim u v; exact .rfl⟩
  have hradH : H.radius.toNat = 0 := by
    rw [H.radius_eq_zero_iff.mpr ⟨inferInstance, inferInstance⟩, ENat.toNat_zero]
  have hconnG : G.Connected := connected_attachDisjointPaths hH (by omega)
  have heccG : ∀ p : Unit × Fin 2, G.eccent p = 1 := by
    rintro ⟨⟨⟩, k⟩; refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
    · rintro ⟨⟨⟩, m⟩; rw [edist_attachDisjointPaths_same]; fin_cases k <;> fin_cases m <;> decide
    · calc (1 : ℕ∞) = G.edist ((), k) ((), 1 - k) := by
            rw [edist_attachDisjointPaths_same]; fin_cases k <;> decide
        _ ≤ G.eccent ((), k) := G.edist_le_eccent
  have hedG : G.ediam = 1 :=
    le_antisymm (iSup_le fun p ↦ (heccG p).le) (heccG ((), 0) ▸ G.eccent_le_ediam)
  have hdiamG : G.diam = 1 := by rw [SimpleGraph.diam, hedG, ENat.toNat_one]
  have hcentG : G.center = Set.univ :=
    G.center_eq_univ_iff_radius_eq_ediam.mpr (SimpleGraph.radius_eq_ediam_iff.mpr ⟨1, heccG⟩)
  refine ⟨hH, hradH, SimpleGraph.diam_bot, hconnG, hdiamG, by rw [hdiamG]; decide, ⟨fun e ↦ ?_⟩⟩
  exact absurd (Fintype.card_congr ((equivOfEqUniv hcentG).trans e.toEquiv)) (by decide)
/-- If `H` is a finite connected graph with `H.radius.toNat = z` and `H.diam = z`, `z ≤ r`,
`d = 2 * r - z`, and `1 ≤ z ∨ r = z`, then `G := attachDisjointPaths H (r - z + 1)` is connected
with `G.radius.toNat = r`, `G.diam = d`, induced center isomorphic to `H`, pullback along
`w ↦ (w, 0)` equal to `H`, and center equal to `Set.range (w ↦ (w, 0))`. -/
theorem cor_one_attachDisjointPaths {W : Type*} [Finite W] {H : SimpleGraph W} {z r d : ℕ}
    (hH : H.Connected) (hrad : H.radius.toNat = z) (hdiam : H.diam = z)
    (hr : z ≤ r) (hd : d = 2 * r - z) (hz : 1 ≤ z ∨ r = z) :
    (attachDisjointPaths H (r - z + 1)).Connected ∧
      (attachDisjointPaths H (r - z + 1)).radius.toNat = r ∧
      (attachDisjointPaths H (r - z + 1)).diam = d ∧
      Nonempty ((attachDisjointPaths H (r - z + 1)).induce
        (attachDisjointPaths H (r - z + 1)).center ≃g H) ∧
      (attachDisjointPaths H (r - z + 1)).comap
        (fun w : W ↦ (w, ⟨0, Nat.succ_pos (r - z)⟩)) = H ∧
      (attachDisjointPaths H (r - z + 1)).center =
        Set.range (fun w : W ↦ (w, (⟨0, Nat.succ_pos (r - z)⟩ : Fin (r - z + 1)))) := by
  have ht : 1 ≤ r - z + 1 := Nat.succ_pos (r - z)
  have hz' : 1 ≤ z ∨ r - z + 1 = 1 := hz.imp_right fun _ ↦ by omega
  obtain ⟨hcG, hrG, hdG, hiso⟩ := prop_two_attachDisjointPaths hH hrad hdiam ht hz'
  exact ⟨hcG, by omega, by omega, hiso, comap_attachDisjointPaths_zero H ht,
    center_attachDisjointPaths_eq_range hH hrad hdiam ht hz'⟩

end Papers.arxiv_2111_00415
