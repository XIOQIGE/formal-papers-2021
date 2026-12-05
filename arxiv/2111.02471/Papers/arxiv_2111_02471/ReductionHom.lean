module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02471.GraphCollapse

import Papers.arxiv_2111_02471.ChineseRemainder

/-!
# Reduction Homomorphisms Between Generalized Integer Spline Modules

Formalizes coordinate restriction maps between generalized integer spline modules, surjectivity and
kernel theorems for star-clique replacement via the non-coprime Chinese Remainder Theorem, and
edge-collapse invariance of spline modules (Section 3 of Lauren L. Rose and Jeff Suzuki,
*Generalized Integer Splines on Arbitrary Graphs*, `arXiv:2111.02471`,
`journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.splineRestrict`,
  `Papers.arxiv_2111_02471.splineRestrict_apply`,
  `Papers.arxiv_2111_02471.splineRestrict_comp`,
  `Papers.arxiv_2111_02471.splineRestrict_id`,
  `Papers.arxiv_2111_02471.splineRestrict_bijective`,
  `Papers.arxiv_2111_02471.splineSubmoduleCongr`,
  `Papers.arxiv_2111_02471.splineSubmoduleCongr_apply`,
  `Papers.arxiv_2111_02471.splineSubmoduleCongr_symm_apply`: coordinate restriction `ℤ`-linear
  maps along vertex inclusions and linear equivalences between equal graphs with agreeing weights.
* `Papers.arxiv_2111_02471.starCliqueRestrict`,
  `Papers.arxiv_2111_02471.starCliqueRestrict_apply`,
  `Papers.arxiv_2111_02471.starCliqueRestrict_surjective`,
  `Papers.arxiv_2111_02471.starCliqueRestrict_surjective_of_finite`,
  `Papers.arxiv_2111_02471.mem_ker_starCliqueRestrict_iff`,
  `Papers.arxiv_2111_02471.ker_starCliqueRestrict_eq_flowUp`: star-clique restriction
  homomorphism, surjectivity via the non-coprime Chinese Remainder Theorem, and kernel
  characterizations.
* `Papers.arxiv_2111_02471.edgeCollapseAt_splineSubmodule_eq`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_splineSubmodule_eq`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesEquiv`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesEquiv_apply`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesEquiv_symm_apply`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesRestrict`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesRestrict_apply`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesRestrict_eq_equiv`: invariance of
  `splineSubmodule` under single-class and full parallel-edge collapse, bundled linear equivalence,
  and general restriction map.

## Source correspondence

Anchored strictly to the compiled text of `journal.tex`
(Section 3, lines 436–467):

* Theorem `\label{theorem:surjective}` (lines 436–454): `starCliqueRestrict`,
  `starCliqueRestrict_surjective`, `starCliqueRestrict_surjective_of_finite`,
  `mem_ker_starCliqueRestrict_iff`, `ker_starCliqueRestrict_eq_flowUp`.
* Theorem 3.7 (lines 456–463): `edgeCollapseAt_splineSubmodule_eq`,
  `collapseMultiEdges_splineSubmodule_eq`, `collapseMultiEdgesEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section CoordinateRestriction

variable {α β γ : Type*}

/-- Coordinate restriction `ℤ`-linear map from `splineSubmodule G A` to `splineSubmodule G' A'`
along a vertex inclusion `hV : V(G') ⊆ V(G)` that preserves the spline congruence equations. -/
@[expose]
def splineRestrict {G : Graph α β} {A : β → ℕ} {G' : Graph α γ} {A' : γ → ℕ}
    (hV : V(G') ⊆ V(G))
    (hwell : ∀ g ∈ splineSubmodule G A,
      (fun x : V(G') ↦ g ⟨x.1, hV x.2⟩) ∈ splineSubmodule G' A') :
    splineSubmodule G A →ₗ[ℤ] splineSubmodule G' A' where
  toFun g := ⟨fun x ↦ g.1 ⟨x.1, hV x.2⟩, hwell g.1 g.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem splineRestrict_apply {G : Graph α β} {A : β → ℕ} {G' : Graph α γ} {A' : γ → ℕ}
    (hV : V(G') ⊆ V(G))
    (hwell : ∀ g ∈ splineSubmodule G A,
      (fun x : V(G') ↦ g ⟨x.1, hV x.2⟩) ∈ splineSubmodule G' A')
    (g : splineSubmodule G A) (x : V(G')) :
    (splineRestrict hV hwell g).1 x = g.1 ⟨x.1, hV x.2⟩ :=
  rfl

/-- Composition of coordinate restriction linear maps along nested vertex inclusions. -/
theorem splineRestrict_comp {δ : Type*} {G₀ : Graph α β} {A₀ : β → ℕ}
    {G₁ : Graph α γ} {A₁ : γ → ℕ} {G₂ : Graph α δ} {A₂ : δ → ℕ}
    (hV₁ : V(G₁) ⊆ V(G₀))
    (hwell₁ : ∀ g ∈ splineSubmodule G₀ A₀,
      (fun x : V(G₁) ↦ g ⟨x.1, hV₁ x.2⟩) ∈ splineSubmodule G₁ A₁)
    (hV₂ : V(G₂) ⊆ V(G₁))
    (hwell₂ : ∀ g ∈ splineSubmodule G₁ A₁,
      (fun x : V(G₂) ↦ g ⟨x.1, hV₂ x.2⟩) ∈ splineSubmodule G₂ A₂) :
    (splineRestrict hV₂ hwell₂).comp (splineRestrict hV₁ hwell₁) =
      splineRestrict (hV₂.trans hV₁) fun g hg ↦ hwell₂ _ (hwell₁ g hg) := by
  ext g x
  rfl

@[simp]
theorem splineRestrict_id {G : Graph α β} {A : β → ℕ} (hV : V(G) ⊆ V(G))
    (hwell : ∀ g ∈ splineSubmodule G A,
      (fun x : V(G) ↦ g ⟨x.1, hV x.2⟩) ∈ splineSubmodule G A) :
    splineRestrict hV hwell = LinearMap.id := by
  ext g x
  rfl

/-- Coordinate restriction between graphs with equal vertex sets and mutually compatible spline
modules is bijective. -/
theorem splineRestrict_bijective {G : Graph α β} {A : β → ℕ} {G' : Graph α γ} {A' : γ → ℕ}
    (hV : V(G') ⊆ V(G))
    (hwell : ∀ g ∈ splineSubmodule G A,
      (fun x : V(G') ↦ g ⟨x.1, hV x.2⟩) ∈ splineSubmodule G' A')
    (hV' : V(G) ⊆ V(G'))
    (hwell' : ∀ g' ∈ splineSubmodule G' A',
      (fun x : V(G) ↦ g' ⟨x.1, hV' x.2⟩) ∈ splineSubmodule G A) :
    Function.Bijective (splineRestrict hV hwell) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨splineRestrict hV' hwell', ?_, ?_⟩
  · intro g
    have hcomp := DFunLike.congr_fun (splineRestrict_comp hV hwell hV' hwell') g
    simpa only [LinearMap.comp_apply, splineRestrict_id, LinearMap.id_apply] using hcomp
  · intro g'
    have hcomp := DFunLike.congr_fun (splineRestrict_comp hV' hwell' hV hwell) g'
    simpa only [LinearMap.comp_apply, splineRestrict_id, LinearMap.id_apply] using hcomp

/-- Canonical `ℤ`-linear equivalence between spline submodules of equal graphs whose edge weights
agree on all actual edges. -/
@[expose]
def splineSubmoduleCongr {G₁ G₂ : Graph α β} {A₁ A₂ : β → ℕ}
    (hG : G₁ = G₂) (hA : ∀ e ∈ E(G₁), A₁ e = A₂ e) :
    splineSubmodule G₁ A₁ ≃ₗ[ℤ] splineSubmodule G₂ A₂ where
  toFun g := ⟨fun x ↦ g.1 ⟨x.1, hG ▸ x.2⟩, fun e u v h ↦ by
    have h' : G₁.IsLink e u v := hG ▸ h
    rw [← hA e h'.edge_mem]
    exact g.2 h'⟩
  invFun g := ⟨fun x ↦ g.1 ⟨x.1, hG.symm ▸ x.2⟩, fun e u v h ↦ by
    have h' : G₂.IsLink e u v := hG.symm ▸ h
    rw [hA e h.edge_mem]
    exact g.2 h'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem splineSubmoduleCongr_apply {G₁ G₂ : Graph α β} {A₁ A₂ : β → ℕ}
    (hG : G₁ = G₂) (hA : ∀ e ∈ E(G₁), A₁ e = A₂ e)
    (g : splineSubmodule G₁ A₁) (x : V(G₂)) :
    (splineSubmoduleCongr hG hA g).1 x = g.1 ⟨x.1, hG ▸ x.2⟩ :=
  rfl

@[simp]
theorem splineSubmoduleCongr_symm_apply {G₁ G₂ : Graph α β} {A₁ A₂ : β → ℕ}
    (hG : G₁ = G₂) (hA : ∀ e ∈ E(G₁), A₁ e = A₂ e)
    (g : splineSubmodule G₂ A₂) (x : V(G₁)) :
    ((splineSubmoduleCongr hG hA).symm g).1 x = g.1 ⟨x.1, hG.symm ▸ x.2⟩ :=
  rfl

end CoordinateRestriction

section StarCliqueRestriction

variable {α β : Type*}

private theorem starCliqueRestrict_well (G : Graph α β) [G.Simple] (A : β → ℕ) (v : α) :
    ∀ g ∈ splineSubmodule G A,
      (fun x : V(starClique G v) ↦ g ⟨x.1, Set.sdiff_subset x.2⟩) ∈
        splineSubmodule (starClique G v) (starCliqueWeight G A v) := by
  intro g hg e x y h
  cases e with
  | inl e₀ =>
    rw [starClique_isLink_inl] at h
    rw [starCliqueWeight_inl]
    exact hg h.1
  | inr p =>
    rw [starClique_isLink_inr] at h
    obtain ⟨_, rfl, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, _, _⟩ := h
    rw [starCliqueWeight_inr_of_isLink A he₁ he₂]
    have h₁ : g ⟨v, he₁.left_mem⟩ ≡ g ⟨x, he₁.right_mem⟩ [ZMOD (Nat.gcd (A e₁) (A e₂) : ℤ)] :=
      (hg he₁).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
    have h₂ : g ⟨v, he₂.left_mem⟩ ≡ g ⟨y, he₂.right_mem⟩ [ZMOD (Nat.gcd (A e₁) (A e₂) : ℤ)] :=
      (hg he₂).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
    exact h₁.symm.trans h₂

/-- Coordinate restriction `ℤ`-linear map from `splineSubmodule G A` to the spline module of
`starClique G v` with weights `starCliqueWeight G A v` on a simple multigraph `G`. -/
noncomputable def starCliqueRestrict (G : Graph α β) [G.Simple] (A : β → ℕ) (v : α) :
    splineSubmodule G A →ₗ[ℤ] splineSubmodule (starClique G v) (starCliqueWeight G A v) :=
  splineRestrict Set.sdiff_subset (starCliqueRestrict_well G A v)

@[simp↓]
theorem starCliqueRestrict_apply (G : Graph α β) [G.Simple] (A : β → ℕ) (v : α)
    (g : splineSubmodule G A) (x : V(starClique G v)) :
    (starCliqueRestrict G A v g).1 x = g.1 ⟨x.1, Set.sdiff_subset x.2⟩ := by
  rfl

/-- Surjectivity of `starCliqueRestrict` whenever `v` has finitely many neighbors in `G`, proved
via the non-coprime Chinese Remainder Theorem. -/
theorem starCliqueRestrict_surjective (G : Graph α β) [G.Simple] (A : β → ℕ) (v : α)
    (hfin : {u : α | G.Adj v u}.Finite) :
    Function.Surjective (starCliqueRestrict G A v) := by
  classical
  intro g'
  let s : Finset α := hfin.toFinset
  let a : α → ℤ := fun u ↦ if hu : u ∈ V(starClique G v) then g'.1 ⟨u, hu⟩ else 0
  let m : α → ℕ := fun u ↦ incidentWeight G A v u
  have ha_eq : ∀ u (hu : u ∈ V(starClique G v)), a u = g'.1 ⟨u, hu⟩ := fun u hu ↦ by
    dsimp only [a]
    split_ifs
    rfl
  have hcompat : ∀ u ∈ s, ∀ w ∈ s, a u ≡ a w [ZMOD (Nat.gcd (m u) (m w) : ℤ)] := by
    intro u hu w hw
    have hadju : G.Adj v u := hfin.mem_toFinset.mp hu
    have hadjw : G.Adj v w := hfin.mem_toFinset.mp hw
    have huv : u ≠ v := fun h ↦ G.not_adj_self v (h ▸ hadju)
    have hwv : w ≠ v := fun h ↦ G.not_adj_self v (h ▸ hadjw)
    have hu_mem : u ∈ V(starClique G v) := ⟨hadju.right_mem, huv⟩
    have hw_mem : w ∈ V(starClique G v) := ⟨hadjw.right_mem, hwv⟩
    by_cases huw : u = w
    · rw [huw]
    · have hlink : (starClique G v).IsLink (Sum.inr s(u, w)) u w :=
        (starClique_isLink_inr G v s(u, w) u w).mpr ⟨huw, rfl, hadju, hadjw, huv, hwv⟩
      have hmod := g'.2 hlink
      rw [starCliqueWeight_inr] at hmod
      rw [ha_eq u hu_mem, ha_eq w hw_mem]
      exact hmod
  obtain ⟨c, hc⟩ := (exists_forall_modEq_finset_iff s a m).mpr hcompat
  let gFun : V(G) → ℤ := fun x ↦ if hx : x.1 = v then c else g'.1 ⟨x.1, x.2, hx⟩
  have hg_mem : gFun ∈ splineSubmodule G A := by
    rw [mem_splineSubmodule_iff]
    intro e x y h
    by_cases hx : x = v
    · subst x
      have hy : y ≠ v := h.ne.symm
      have hy_s : y ∈ s := hfin.mem_toFinset.mpr h.adj
      have hy_mem : y ∈ V(starClique G v) := ⟨h.right_mem, hy⟩
      have hcy := hc y hy_s
      rw [ha_eq y hy_mem, show m y = A e from incidentWeight_eq_of_isLink A h] at hcy
      dsimp only [gFun]
      split_ifs <;> first | exact hcy | contradiction
    · by_cases hy : y = v
      · subst y
        have hx_s : x ∈ s := hfin.mem_toFinset.mpr h.symm.adj
        have hx_mem : x ∈ V(starClique G v) := ⟨h.left_mem, hx⟩
        have hcx := hc x hx_s
        rw [ha_eq x hx_mem, show m x = A e from incidentWeight_eq_of_isLink A h.symm] at hcx
        dsimp only [gFun]
        split_ifs <;> first | exact hcx.symm | contradiction
      · have hlink : (starClique G v).IsLink (Sum.inl e) x y :=
          (starClique_isLink_inl G v e x y).mpr ⟨h, hx, hy⟩
        have hmod := g'.2 hlink
        rw [starCliqueWeight_inl] at hmod
        dsimp only [gFun]
        split_ifs
        exact hmod
  refine ⟨⟨gFun, hg_mem⟩, ?_⟩
  ext x
  rw [starCliqueRestrict_apply]
  dsimp only [gFun]
  split_ifs with h
  · exact absurd h x.2.2
  · rfl

/-- On a simple graph with finitely many actual vertices, `starCliqueRestrict` is surjective. -/
theorem starCliqueRestrict_surjective_of_finite (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (v : α) :
    Function.Surjective (starCliqueRestrict G A v) :=
  starCliqueRestrict_surjective G A v
    ((Set.finite_coe_iff.mp ‹Finite V(G)›).subset fun _ h ↦ h.right_mem)

/-- Coordinate characterization of the kernel of `starCliqueRestrict`: a spline lies in the kernel
if and only if it vanishes at every actual vertex distinct from `v`. -/
theorem mem_ker_starCliqueRestrict_iff (G : Graph α β) [G.Simple] (A : β → ℕ) (v : α)
    (g : splineSubmodule G A) :
    g ∈ LinearMap.ker (starCliqueRestrict G A v) ↔ ∀ x : V(G), x.1 ≠ v → g.1 x = 0 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, funext_iff]
  constructor
  · intro h x hx
    exact h ⟨x.1, x.2, hx⟩
  · intro h y
    exact h ⟨y.1, Set.sdiff_subset y.2⟩ y.2.2

/-- Relative to an ordering `v₀ : Fin (n + 1) ≃ V(G)` whose last vertex is `v`, the kernel of
`starCliqueRestrict G A v` is the union of the `n`-th and `(n + 1)`-st flow-up classes. -/
theorem ker_starCliqueRestrict_eq_flowUp (G : Graph α β) [G.Simple] (A : β → ℕ) {n : ℕ}
    (v₀ : Fin (n + 1) ≃ V(G)) {v : α} (hv : v = (v₀ (Fin.last n)).1) :
    (LinearMap.ker (starCliqueRestrict G A v) : Set (splineSubmodule G A)) =
      flowUpClass G A v₀ n ∪ flowUpClass G A v₀ (n + 1) := by
  ext g
  simp only [SetLike.mem_coe, mem_ker_starCliqueRestrict_iff, Set.mem_union]
  have hvanish :
      (∀ x : V(G), x.1 ≠ v → g.1 x = 0) ↔
        ∀ j : Fin (n + 1), (j : ℕ) < n → g.1 (v₀ j) = 0 := by
    constructor
    · intro h j hj
      refine h (v₀ j) fun hEq ↦ ?_
      have hj_eq : v₀ j = v₀ (Fin.last n) := Subtype.ext (hEq.trans hv)
      have hj_fin : j = Fin.last n := v₀.injective hj_eq
      have hval : (j : ℕ) = n := by simpa using congrArg Fin.val hj_fin
      omega
    · intro h x hx
      have hne : v₀.symm x ≠ Fin.last n := fun hEq ↦
        hx (by rw [hv, ← hEq, v₀.apply_symm_apply])
      have hlt : (v₀.symm x : ℕ) < n := by
        have hval_ne : (v₀.symm x : ℕ) ≠ n := fun hEq ↦
          hne (Fin.ext (by simpa using hEq))
        omega
      simpa using h (v₀.symm x) hlt
  rw [hvanish]
  constructor
  · intro h
    by_cases hlast : g.1 (v₀ (Fin.last n)) = 0
    · right
      rw [mem_flowUpClass_le_iff le_rfl]
      ext x
      rcases lt_or_eq_of_le (Fin.le_last (v₀.symm x)) with hlt | hEq
      · simpa using h (v₀.symm x) hlt
      · simpa [← hEq] using hlast
    · left
      rw [mem_flowUpClass_lt_iff (Nat.lt_succ_self n)]
      exact ⟨h, hlast⟩
  · rintro (h | h)
    · exact ((mem_flowUpClass_lt_iff (Nat.lt_succ_self n)).mp h).1
    · have hg0 : g = 0 := (mem_flowUpClass_le_iff le_rfl).mp h
      intro j _
      simp [hg0]

end StarCliqueRestriction

section EdgeCollapseInvariance

variable {α β : Type*}

/-- Collapsing a finite nonempty set of parallel edges `F` between `u` and `w` preserves the
`ℤ`-submodule of generalized integer splines. -/
theorem edgeCollapseAt_splineSubmodule_eq (G : Graph α β) (A : β → ℕ) (u w : α)
    (F : Finset β) (hF : F.Nonempty) (hlink : ∀ e ∈ F, G.IsLink e u w) :
    splineSubmodule (edgeCollapseAt G u w F hF hlink) (edgeCollapseWeight A F) =
      splineSubmodule G A := by
  ext g
  simp only [mem_splineSubmodule_iff]
  constructor
  · intro hg e x y h
    by_cases he : e ∈ F
    · have hnone : (edgeCollapseAt G u w F hF hlink).IsLink none x y := by
        rw [edgeCollapseAt_isLink_none]
        exact ((hlink e he).eq_and_eq_or_eq_and_eq h).imp
          (fun h' ↦ ⟨h'.1.symm, h'.2.symm⟩) (fun h' ↦ ⟨h'.2.symm, h'.1.symm⟩)
      have hmod := hg hnone
      rw [edgeCollapseWeight_none] at hmod
      exact hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm he))
    · have hsome : (edgeCollapseAt G u w F hF hlink).IsLink (some e) x y :=
        (edgeCollapseAt_isLink_some G u w F hF hlink e x y).mpr ⟨h, he⟩
      have hmod := hg hsome
      simpa [edgeCollapseWeight_some] using hmod
  · intro hg e x y h
    cases e with
    | some e₀ =>
      rw [edgeCollapseAt_isLink_some] at h
      rw [edgeCollapseWeight_some]
      exact hg h.1
    | none =>
      rw [edgeCollapseAt_isLink_none] at h
      rw [edgeCollapseWeight_none]
      refine (forall_modEq_finset_iff_modEq_lcm F _ _ A).mp fun e₀ he₀ ↦ ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hg (hlink e₀ he₀)
      · exact hg (hlink e₀ he₀).symm

private theorem collapseMultiEdgesRestrict_well (G : Graph α β) (A : β → ℕ) :
    ∀ g ∈ splineSubmodule G A,
      (fun x : V(collapseMultiEdges G) ↦ g ⟨x.1, x.2⟩) ∈
        splineSubmodule (collapseMultiEdges G) (collapseMultiEdgesWeight G A) := by
  classical
  intro g hg e x y h
  rw [collapseMultiEdges_isLink] at h
  obtain ⟨_, rfl, _⟩ := h
  by_cases hfin : (linkEdgeSet G x y).Finite
  · rw [collapseMultiEdgesWeight_mk G A hfin]
    refine (forall_modEq_finset_iff_modEq_lcm hfin.toFinset _ _ A).mp fun f hf ↦ ?_
    exact hg (hfin.mem_toFinset.mp hf)
  · rw [collapseMultiEdgesWeight_of_infinite G A hfin]
    exact Int.modEq_one

/-- Restriction `ℤ`-linear map from `splineSubmodule G A` to the spline module of its parallel-edge
simplification `collapseMultiEdges G`, defined without finiteness hypotheses. -/
noncomputable def collapseMultiEdgesRestrict (G : Graph α β) (A : β → ℕ) :
    splineSubmodule G A →ₗ[ℤ]
      splineSubmodule (collapseMultiEdges G) (collapseMultiEdgesWeight G A) :=
  splineRestrict Set.Subset.rfl (collapseMultiEdgesRestrict_well G A)

@[simp↓]
theorem collapseMultiEdgesRestrict_apply (G : Graph α β) (A : β → ℕ)
    (g : splineSubmodule G A) (x : V(collapseMultiEdges G)) :
    (collapseMultiEdgesRestrict G A g).1 x = g.1 x := by
  rfl

/-- Full parallel-edge collapse preserves `splineSubmodule` when `G` has finitely many actual
edges. -/
theorem collapseMultiEdges_splineSubmodule_eq (G : Graph α β) [Finite E(G)] (A : β → ℕ) :
    splineSubmodule (collapseMultiEdges G) (collapseMultiEdgesWeight G A) =
      splineSubmodule G A := by
  ext g
  constructor
  · intro hg e x y h
    by_cases hxy : x = y
    · subst hxy
      exact Int.ModEq.rfl
    · have hlink : (collapseMultiEdges G).IsLink s(x, y) x y :=
        (collapseMultiEdges_isLink G s(x, y) x y).mpr ⟨hxy, rfl, h.adj⟩
      have hmod := hg hlink
      have hfin : (linkEdgeSet G x y).Finite := finite_linkEdgeSet G x y
      rw [collapseMultiEdgesWeight_mk G A hfin] at hmod
      exact hmod.of_dvd (Int.natCast_dvd_natCast.mpr
        (Finset.dvd_lcm (hfin.mem_toFinset.mpr h)))
  · intro hg
    exact collapseMultiEdgesRestrict_well G A g hg

/-- Canonical `ℤ`-linear equivalence between `splineSubmodule G A` and the spline module of its
parallel-edge simplification `collapseMultiEdges G` when `G` has finitely many actual edges. -/
noncomputable def collapseMultiEdgesEquiv (G : Graph α β) [Finite E(G)] (A : β → ℕ) :
    splineSubmodule G A ≃ₗ[ℤ]
      splineSubmodule (collapseMultiEdges G) (collapseMultiEdgesWeight G A) :=
  LinearEquiv.ofEq _ _ (collapseMultiEdges_splineSubmodule_eq G A).symm

@[simp↓]
theorem collapseMultiEdgesEquiv_apply (G : Graph α β) [Finite E(G)] (A : β → ℕ)
    (g : splineSubmodule G A) (x : V(collapseMultiEdges G)) :
    (collapseMultiEdgesEquiv G A g).1 x = g.1 x := by
  rfl

@[simp↓]
theorem collapseMultiEdgesEquiv_symm_apply (G : Graph α β) [Finite E(G)] (A : β → ℕ)
    (g : splineSubmodule (collapseMultiEdges G) (collapseMultiEdgesWeight G A)) (x : V(G)) :
    ((collapseMultiEdgesEquiv G A).symm g).1 x = g.1 x := by
  rfl

/-- When `G` has finitely many actual edges, `collapseMultiEdgesRestrict` agrees with the linear
equivalence `collapseMultiEdgesEquiv`. -/
theorem collapseMultiEdgesRestrict_eq_equiv (G : Graph α β) [Finite E(G)] (A : β → ℕ) :
    collapseMultiEdgesRestrict G A = (collapseMultiEdgesEquiv G A).toLinearMap := by
  ext g x
  rfl

end EdgeCollapseInvariance

end Papers.arxiv_2111_02471

end
