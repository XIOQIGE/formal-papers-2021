module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanshu Kaul, Adam Rumpf, "A linear input
   dependence model for interdependent networks", arXiv:2102.05248 (arXiv:2102.05248v2),
   https://arxiv.org/abs/2102.05248, DOI: https://doi.org/10.1016/j.ejor.2022.01.020. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2102_05248.IncidenceRank

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Input Dependence Model (`BIDM`), LP Relaxation, and Concave Envelopes

Binary input dependence model (`BIDM`), continuous LP relaxation equivalence with `LIDM`,
piecewise-linear concave capacity envelopes, and the inverted capacity-ratio counterexample from
Hemanshu Kaul and Adam Rumpf, *A Linear Input Dependence Model for Interdependent Networks*,
`arXiv:2102.05248v2` (*EJOR* 302(2):781–797, 2022), formalized under standard Lean axioms.

## Main declarations

- `LidNetwork.indepArcs`, `LidNetwork.IsBidFeasible`, `LidNetwork.IsBidRelaxFeasible`,
  `LidNetwork.bidRelax_iff_lidFeasible`, `LidNetwork.lidOpt_le_bidOpt`,
  `LidNetwork.series_interdep_iff_le_finsetInf`.
- `concaveOn_finsetInf_affine`.
- `invertedRatioNetwork`, `invertedRatioFlow`, `invertedRatioNetwork_connected_indep`,
  `invertedRatioNetwork_bidFeasible_not_lidFeasible`.

## Source correspondence & errata

- `sec_formulation.tex` (`\label{sec:formulation}`, lines 16–20): `LidNetwork.IsBidFeasible`,
  `LidNetwork.IsBidRelaxFeasible`, `LidNetwork.bidRelax_iff_lidFeasible`,
  `LidNetwork.lidOpt_le_bidOpt`, `concaveOn_finsetInf_affine`,
  `LidNetwork.series_interdep_iff_le_finsetInf`.
- Erratum (`sec_formulation.tex`, line 18): the paper writes `\alpha_{ij}^{kl} = u_{ij} / u_{kl}`
  instead of `u_{kl} / u_{ij}` (`invertedRatioNetwork`,
  `invertedRatioNetwork_bidFeasible_not_lidFeasible`).
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

/-! ### 1. Binary Input Dependence Model (`BIDM`), LP Relaxation, and Concave Envelopes -/

namespace LidNetwork

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-- Finset of all independent arcs `{e : E | N.IsIndepArc e}` of `N`. -/
noncomputable def indepArcs (N : LidNetwork V E I) : Finset E := by
  classical exact Finset.univ.filter fun e ↦ N.IsIndepArc e
@[simp, grind =] theorem mem_indepArcs (N : LidNetwork V E I) (e : E) :
    e ∈ N.indepArcs ↔ N.IsIndepArc e := by classical simp [indepArcs]

/-- Primal feasibility of `(x, y)` for the binary input dependence model (`BIDM`). -/
def IsBidFeasible (N : LidNetwork V E I) (x : E → ℝ) (y : I → Bool) : Prop :=
  N.incMatrix *ᵥ x = N.supply ∧ (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
    (∀ t : I, (if y t then N.cap (N.parent t) else 0) ≤ (x (N.parent t) : WithTop ℝ)) ∧
    (∀ t : I, (x (N.child t) : WithTop ℝ) ≤ if y t then N.cap (N.child t) else 0)
theorem isBidFeasible_def (N : LidNetwork V E I) (x : E → ℝ) (y : I → Bool) :
    N.IsBidFeasible x y = (N.incMatrix *ᵥ x = N.supply ∧
      (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
      (∀ t : I, (if y t then N.cap (N.parent t) else 0) ≤ (x (N.parent t) : WithTop ℝ)) ∧
      (∀ t : I, (x (N.child t) : WithTop ℝ) ≤ if y t then N.cap (N.child t) else 0)) := by rfl
@[simp, grind =] theorem isBidFeasible_iff (N : LidNetwork V E I) (x : E → ℝ) (y : I → Bool) :
    N.IsBidFeasible x y ↔ N.incMatrix *ᵥ x = N.supply ∧
      (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
      (∀ t : I, (if y t then N.cap (N.parent t) else 0) ≤ (x (N.parent t) : WithTop ℝ)) ∧
      (∀ t : I, (x (N.child t) : WithTop ℝ) ≤ if y t then N.cap (N.child t) else 0) := by rfl

/-- Continuous LP relaxation of `BIDM` with relaxed linking variables `y : I → ℝ` in `[0, 1]`. -/
def IsBidRelaxFeasible (N : LidNetwork V E I) (x : E → ℝ) (y : I → ℝ) : Prop :=
  N.incMatrix *ᵥ x = N.supply ∧ (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
    (∀ t : I, 0 ≤ y t ∧ y t ≤ 1) ∧
    (∀ t : I, (if y t = 0 then (0 : WithTop ℝ)
      else if N.cap (N.parent t) = ⊤ then ⊤ else ↑(N.finCap (N.parent t) * y t)) ≤
        (x (N.parent t) : WithTop ℝ)) ∧
    (∀ t : I, (x (N.child t) : WithTop ℝ) ≤
      if y t = 0 then 0
      else if N.cap (N.child t) = ⊤ then ⊤ else ↑(N.finCap (N.child t) * y t))
theorem isBidRelaxFeasible_def (N : LidNetwork V E I) (x : E → ℝ) (y : I → ℝ) :
    N.IsBidRelaxFeasible x y = (N.incMatrix *ᵥ x = N.supply ∧
      (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧ (∀ t : I, 0 ≤ y t ∧ y t ≤ 1) ∧
      (∀ t : I, (if y t = 0 then (0 : WithTop ℝ)
        else if N.cap (N.parent t) = ⊤ then ⊤ else ↑(N.finCap (N.parent t) * y t)) ≤
          (x (N.parent t) : WithTop ℝ)) ∧
      (∀ t : I, (x (N.child t) : WithTop ℝ) ≤
        if y t = 0 then 0
        else if N.cap (N.child t) = ⊤ then ⊤ else ↑(N.finCap (N.child t) * y t))) := by rfl
@[simp, grind =] theorem isBidRelaxFeasible_iff (N : LidNetwork V E I) (x : E → ℝ) (y : I → ℝ) :
    N.IsBidRelaxFeasible x y ↔ N.incMatrix *ᵥ x = N.supply ∧
      (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧ (∀ t : I, 0 ≤ y t ∧ y t ≤ 1) ∧
      (∀ t : I, (if y t = 0 then (0 : WithTop ℝ)
        else if N.cap (N.parent t) = ⊤ then ⊤ else ↑(N.finCap (N.parent t) * y t)) ≤
          (x (N.parent t) : WithTop ℝ)) ∧
      (∀ t : I, (x (N.child t) : WithTop ℝ) ≤
        if y t = 0 then 0
        else if N.cap (N.child t) = ⊤ then ⊤ else ↑(N.finCap (N.child t) * y t)) := by rfl

/-- When `y t = true` in `BIDM`, `parent t` has finite capacity and is saturated. -/
theorem IsBidFeasible.parent_eq_finCap_of_true {N : LidNetwork V E I} {x : E → ℝ} {y : I → Bool}
    (h : N.IsBidFeasible x y) {t : I} (ht : y t = true) :
    N.cap (N.parent t) ≠ ⊤ ∧ x (N.parent t) = N.finCap (N.parent t) := by
  rcases h with ⟨_, hcap, hpar, _⟩; have hle := hpar t; simp only [ht, ↓reduceIte] at hle
  have hne : N.cap (N.parent t) ≠ ⊤ := fun htop ↦ by
    rw [htop, top_le_iff] at hle; exact WithTop.coe_ne_top hle
  have hge := (N.coe_le_cap_iff_of_ne_top hne _).mp (hcap (N.parent t)).2
  rw [← N.coe_finCap_of_ne_top hne, WithTop.coe_le_coe] at hle; exact ⟨hne, le_antisymm hge hle⟩

/-- When `y t = false` in `BIDM`, `child t` carries zero flow. -/
theorem IsBidFeasible.child_eq_zero_of_false {N : LidNetwork V E I} {x : E → ℝ} {y : I → Bool}
    (h : N.IsBidFeasible x y) {t : I} (ht : y t = false) : x (N.child t) = 0 := by
  rcases h with ⟨_, hcap, _, hch⟩; have hle := hch t
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hle
  exact le_antisymm (WithTop.coe_le_coe.mp hle) (hcap (N.child t)).1

/-- Every `BIDM`-feasible pair embeds into `IsBidRelaxFeasible`. -/
theorem IsBidFeasible.to_isBidRelaxFeasible {N : LidNetwork V E I} {x : E → ℝ} {y : I → Bool}
    (h : N.IsBidFeasible x y) :
    N.IsBidRelaxFeasible x (fun t ↦ if y t then 1 else 0) := by
  refine ⟨h.1, h.2.1, fun t ↦ by by_cases hyt : y t = true <;> simp [hyt], fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases hyt : y t = true
    · obtain ⟨hne, hsat⟩ := h.parent_eq_finCap_of_true hyt
      simp only [hyt, ↓reduceIte, one_ne_zero, hne, mul_one, hsat, le_rfl]
    · simp only [hyt, Bool.false_eq_true, ↓reduceIte, WithTop.coe_nonneg]
      exact (h.2.1 (N.parent t)).1
  · by_cases hyt : y t = true
    · have hle := h.2.2.2 t; simp only [hyt, ↓reduceIte] at hle
      by_cases hne : N.cap (N.child t) = ⊤
      · simp only [hyt, ↓reduceIte, one_ne_zero, hne, le_top]
      · simp only [hyt, ↓reduceIte, one_ne_zero, hne, mul_one, WithTop.coe_le_coe]
        exact (N.coe_le_cap_iff_of_ne_top hne _).mp hle
    · have hytf := Bool.eq_false_iff.mpr hyt
      simp only [hytf, Bool.false_eq_true, ↓reduceIte, h.child_eq_zero_of_false hytf,
        WithTop.coe_zero, le_rfl]

/-- Eliminating `y ∈ [0, 1]^I` from `IsBidRelaxFeasible` yields `IsLidFeasible` with slope
`alpha t = finCap (child t) / finCap (parent t)` and intercept `beta t = 0`. -/
theorem bidRelax_iff_lidFeasible (N : LidNetwork V E I)
    (hparent : ∀ t : I, 0 < N.finCap (N.parent t))
    (hchild : ∀ t : I, N.cap (N.child t) ≠ ⊤)
    (hα : ∀ t : I, N.alpha t = N.finCap (N.child t) / N.finCap (N.parent t))
    (hβ : ∀ t : I, N.beta t = 0) (x : E → ℝ) :
    (∃ y : I → ℝ, N.IsBidRelaxFeasible x y) ↔ N.IsLidFeasible x := by
  rw [N.isLidFeasible_iff]; constructor
  · rintro ⟨y, hflow, hcap, _, hpar, hch⟩; refine ⟨hflow, hcap, fun t ↦ ?_⟩
    have hpar_fin : N.finCap (N.parent t) * y t ≤ x (N.parent t) := by
      have hp := hpar t
      by_cases hy0 : y t = 0
      · rw [hy0, mul_zero]; exact (hcap (N.parent t)).1
      · have hpne := N.cap_ne_top_of_finCap_pos (hparent t)
        simp only [hy0, ↓reduceIte, hpne, WithTop.coe_le_coe] at hp
        exact hp
    have hch_fin : x (N.child t) ≤ N.finCap (N.child t) * y t := by
      have hc := hch t
      by_cases hy0 : y t = 0
      · simp only [hy0, ↓reduceIte] at hc
        rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hc
        rw [hy0, mul_zero]; exact hc
      · simp only [hy0, ↓reduceIte, hchild t, WithTop.coe_le_coe] at hc
        exact hc
    have hy : y t ≤ x (N.parent t) / N.finCap (N.parent t) :=
      (le_div_iff₀ (hparent t)).mpr (by linarith)
    calc x (N.child t) ≤ N.finCap (N.child t) * y t := hch_fin
      _ ≤ N.finCap (N.child t) * (x (N.parent t) / N.finCap (N.parent t)) :=
          mul_le_mul_of_nonneg_left hy (N.finCap_nonneg _)
      _ = N.alpha t * x (N.parent t) + N.beta t := by rw [hα t, hβ t]; ring
  · rintro ⟨hflow, hcap, hlink⟩
    refine ⟨fun t ↦ x (N.parent t) / N.finCap (N.parent t), hflow, hcap, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_⟩
    · have hp := hparent t
      have hle := (N.coe_le_cap_iff_of_ne_top (N.cap_ne_top_of_finCap_pos hp) _).mp
        (hcap (N.parent t)).2
      exact ⟨div_nonneg (hcap (N.parent t)).1 hp.le, (div_le_one hp).mpr hle⟩
    · by_cases hy0 : x (N.parent t) / N.finCap (N.parent t) = 0
      · simp only [hy0, ↓reduceIte, WithTop.coe_nonneg]; exact (hcap (N.parent t)).1
      · have hpne := N.cap_ne_top_of_finCap_pos (hparent t)
        simp only [hy0, ↓reduceIte, hpne, WithTop.coe_le_coe]
        exact le_of_eq (mul_div_cancel₀ _ (hparent t).ne')
    · have hl := hlink t; rw [hα t, hβ t, add_zero] at hl
      by_cases hy0 : x (N.parent t) / N.finCap (N.parent t) = 0
      · have hx0 : x (N.parent t) = 0 :=
          (div_eq_zero_iff.mp hy0).resolve_right (hparent t).ne'
        rw [hx0, mul_zero] at hl
        simp only [hy0, ↓reduceIte]; rw [← WithTop.coe_zero, WithTop.coe_le_coe]; exact hl
      · simp only [hy0, ↓reduceIte, hchild t, WithTop.coe_le_coe]
        exact hl.trans_eq (by ring)

/-- Every `BIDM`-feasible flow is `LIDM`-feasible when `alpha = u_{child} / u_{parent}`. -/
theorem IsBidFeasible.to_isLidFeasible {N : LidNetwork V E I} {x : E → ℝ} {y : I → Bool}
    (h : N.IsBidFeasible x y) (hparent : ∀ t : I, 0 < N.finCap (N.parent t))
    (hchild : ∀ t : I, N.cap (N.child t) ≠ ⊤)
    (hα : ∀ t : I, N.alpha t = N.finCap (N.child t) / N.finCap (N.parent t))
    (hβ : ∀ t : I, N.beta t = 0) : N.IsLidFeasible x :=
  (N.bidRelax_iff_lidFeasible hparent hchild hα hβ x).mp ⟨_, h.to_isBidRelaxFeasible⟩

/-- Any optimal `LIDM` relaxation flow bounds every feasible `BIDM` objective from below. -/
theorem lidOpt_le_bidOpt {N : LidNetwork V E I} {x_lid x_bid : E → ℝ} {y_bid : I → Bool}
    (hopt : ∀ x : E → ℝ, N.IsLidFeasible x → N.obj x_lid ≤ N.obj x)
    (hbid : N.IsBidFeasible x_bid y_bid) (hparent : ∀ t : I, 0 < N.finCap (N.parent t))
    (hchild : ∀ t : I, N.cap (N.child t) ≠ ⊤)
    (hα : ∀ t : I, N.alpha t = N.finCap (N.child t) / N.finCap (N.parent t))
    (hβ : ∀ t : I, N.beta t = 0) : N.obj x_lid ≤ N.obj x_bid :=
  hopt x_bid (hbid.to_isLidFeasible hparent hchild hα hβ)

/-- Series interdependencies with common parent flow `x_p` and child flow `x_c` match `inf'`. -/
theorem series_interdep_iff_le_finsetInf (N : LidNetwork V E I) {S : Finset I} (hS : S.Nonempty)
    {x : E → ℝ} {x_p x_c : ℝ} (hp : ∀ t ∈ S, x (N.parent t) = x_p)
    (hc : ∀ t ∈ S, x (N.child t) = x_c) :
    (∀ t ∈ S, x (N.child t) ≤ N.alpha t * x (N.parent t) + N.beta t) ↔
      x_c ≤ S.inf' hS (fun t ↦ N.alpha t * x_p + N.beta t) := by
  rw [Finset.le_inf'_iff]; exact forall₂_congr fun t ht ↦ by rw [hp t ht, hc t ht]

end LidNetwork

/-- Pointwise minimum of a nonempty finite family of affine functions is concave on `s`. -/
theorem concaveOn_finsetInf_affine {κ : Type*} {s : Set ℝ} (hs : Convex ℝ s) {S : Finset κ}
    (hS : S.Nonempty) (α β : κ → ℝ) :
    ConcaveOn ℝ s (fun x ↦ S.inf' hS fun k ↦ α k * x + β k) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ Finset.le_inf' hS _ fun k hk ↦ ?_⟩
  simp only [smul_eq_mul]
  calc a * S.inf' hS (fun j ↦ α j * x + β j) + b * S.inf' hS (fun j ↦ α j * y + β j)
      ≤ a * (α k * x + β k) + b * (α k * y + β k) :=
        add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk) ha)
          (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk) hb)
    _ = α k * (a * x + b * y) + β k := by linear_combination β k * hab

/-- Node flow-conservation evaluation at a single vertex `v` for `N.incMatrix *ᵥ x = N.supply`. -/
theorem flow_at {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
    {N : LidNetwork V E I} {x : E → ℝ} (h : N.incMatrix *ᵥ x = N.supply) (v : V) :
    ∑ e : E, N.incMatrix v e * x e = N.supply v := by
  simpa [Matrix.mulVec, dotProduct] using congrFun h v

/-- Connectivity of `N.arcSubgraph S` certified by reachability from a root vertex `v₀`. -/
theorem connected_arcSubgraph_of_reachable {V E I : Type*} [Fintype V] [Fintype E]
    [Fintype I] (N : LidNetwork V E I) {S : Finset E} (v₀ : V)
    (hreach : ∀ v : V, (N.arcSubgraph S).Reachable v₀ v) : (N.arcSubgraph S).Connected := by
  classical
  let G := N.arcSubgraph S
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  refine Graph.componentCount_eq_one_iff.mp ?_
  rw [Graph.componentCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨G.connectedComponentOf v₀ (Set.mem_univ v₀), fun C ↦ ?_⟩
  obtain ⟨v, rfl⟩ := N.connectedComponentOf_surjective S C
  exact ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr (hreach v)).symm

/-- Adjacency reachability between `src e` and `tgt e` for any arc `e ∈ S`. -/
theorem reachable_of_mem_arcSubgraph {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
    (N : LidNetwork V E I) {S : Finset E} {e : E} (he : e ∈ S) :
    (N.arcSubgraph S).Reachable (N.graph.src e) (N.graph.tgt e) :=
  ((N.graph.restrictGraph_isLink S e _ _).mpr ⟨he, .inl ⟨rfl, rfl⟩⟩).reachable

/-- Shared connectivity helper for the `4`-node, `5`-arc networks in this paper. -/
theorem connected_fourNode_indep (N : LidNetwork (Fin 4) (Fin 5) (Fin 1))
    (hsrc : N.graph.src = ![0, 0, 0, 1, 2]) (htgt : N.graph.tgt = ![1, 2, 3, 3, 3])
    (hp : N.parent 0 = 3) (hc : N.child 0 = 4) : (N.arcSubgraph N.indepArcs).Connected := by
  refine connected_arcSubgraph_of_reachable N 0 fun v ↦ ?_
  have hmem (e : Fin 5) (h : e ≠ 3 ∧ e ≠ 4) : e ∈ N.indepArcs := by
    rw [LidNetwork.mem_indepArcs, LidNetwork.isIndepArc_iff, LidNetwork.isInterdepArc_iff,
      LidNetwork.isParentArc_iff, LidNetwork.isChildArc_iff]; push Not
    exact ⟨fun t ↦ by rw [Fin.eq_zero t, hp]; exact h.1.symm,
      fun t ↦ by rw [Fin.eq_zero t, hc]; exact h.2.symm⟩
  have hr (e : Fin 5) (h : e ≠ 3 ∧ e ≠ 4) := reachable_of_mem_arcSubgraph N (hmem e h)
  fin_cases v
  · exact Graph.Reachable.refl (Set.mem_univ _)
  · simpa [hsrc, htgt] using hr 0 (by decide)
  · simpa [hsrc, htgt] using hr 1 (by decide)
  · simpa [hsrc, htgt] using hr 2 (by decide)

/-- Counterexample network with `u_{parent} = 2`, `u_{child} = 4`, and `alpha 0 = 1 / 2`. -/
noncomputable def invertedRatioNetwork : LidNetwork (Fin 4) (Fin 5) (Fin 1) :=
  { graph := { src := ![0, 0, 0, 1, 2], tgt := ![1, 2, 3, 3, 3] }
    supply := ![6, 0, 0, -6], sum_supply_eq_zero := by simp [Fin.sum_univ_four]
    cost := ![0, 0, 1, 0, 0], cap := ![(2 : ℝ), (4 : ℝ), (6 : ℝ), (2 : ℝ), (4 : ℝ)]
    cap_nonneg := fun e ↦ by fin_cases e <;> exact WithTop.coe_le_coe.mpr (by norm_num)
    parent := ![3], child := ![4], alpha := ![1 / 2], beta := ![0]
    parent_injective := fun i j _ ↦ Subsingleton.elim i j
    child_injective := fun i j _ ↦ Subsingleton.elim i j
    parent_ne_child := fun i j ↦ by fin_cases i; fin_cases j; decide
    bound_nonneg := fun t x hx _ ↦ by fin_cases t; simp; linarith }

/-- Flow saturating both `parent 0` (`x 3 = 2`) and `child 0` (`x 4 = 4`). -/
def invertedRatioFlow : Fin 5 → ℝ := ![2, 4, 0, 2, 4]

/-- The independent arcs of `invertedRatioNetwork` form a connected spanning subgraph. -/
theorem invertedRatioNetwork_connected_indep :
    (invertedRatioNetwork.arcSubgraph invertedRatioNetwork.indepArcs).Connected :=
  connected_fourNode_indep invertedRatioNetwork rfl rfl rfl rfl

/-- Under `alpha 0 = u_{parent} / u_{child} = 2 / 4`, `invertedRatioFlow` is `BIDM`-feasible with
`y 0 = true`, yet violates `LIDM` feasibility. -/
theorem invertedRatioNetwork_bidFeasible_not_lidFeasible :
    invertedRatioNetwork.alpha 0 =
        invertedRatioNetwork.finCap (invertedRatioNetwork.parent 0) /
          invertedRatioNetwork.finCap (invertedRatioNetwork.child 0) ∧
      invertedRatioNetwork.IsBidFeasible invertedRatioFlow (fun _ ↦ true) ∧
      ¬ invertedRatioNetwork.IsLidFeasible invertedRatioFlow := by
  refine ⟨by simp [invertedRatioNetwork]; norm_num, ?_, ?_⟩
  · rw [LidNetwork.isBidFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> simp [invertedRatioNetwork, invertedRatioFlow],
      fun t ↦ by fin_cases t; simp [invertedRatioNetwork, invertedRatioFlow],
      fun t ↦ by fin_cases t; simp [invertedRatioNetwork, invertedRatioFlow]⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      LidNetwork.incMatrix_apply, invertedRatioNetwork, invertedRatioFlow] <;> norm_num
  · rw [LidNetwork.isLidFeasible_iff]; rintro ⟨_, _, hlink⟩
    have h0 := hlink 0; simp [invertedRatioNetwork, invertedRatioFlow] at h0

end Papers.arxiv_2102_05248
