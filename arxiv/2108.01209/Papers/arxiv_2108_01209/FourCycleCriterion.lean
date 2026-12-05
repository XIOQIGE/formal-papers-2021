module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Vázquez-Ávila, "On ($1,C_4$)
   one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs",
   arXiv:2108.01209, https://arxiv.org/abs/2108.01209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01209.HortonStarters

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Alternating `4`-Cycle Criterion for Unions of `1`-Factors and Lemma 2.2

This module provides the shared `4`-cycle counting infrastructure for unions of two `1`-factors on
a finite vertex set, together with Lemma 2.2 of `arXiv:2108.01209v1` (*On
$(1,C_4)$ one-factorization and two orthogonal $(2,C_4)$ one-factorization of complete graphs* by
Adrián Vázquez-Ávila).

## Main declarations

* `Papers.arxiv_2108_01209.IsAltFourCycle`: predicate for a vertex lying on an alternating
  `4`-cycle of two `1`-factor involutions `(σ₁, σ₂)`.
* `Papers.arxiv_2108_01209.four_mul_copyCount_sup_cycleGraph_four`: exact identity
  `4 * (G₁ ⊔ G₂).copyCount (cycleGraph 4) = {v₀ | IsAltFourCycle σ₁ σ₂ v₀}.ncard`.
* `Papers.arxiv_2108_01209.copyCount_sup_cycleGraph_four_eq_zero_iff`,
  `Papers.arxiv_2108_01209.copyCount_sup_cycleGraph_four_eq_one_iff`,
  `Papers.arxiv_2108_01209.copyCount_sup_cycleGraph_four_eq_two_iff`: exact `0`, `1`, and `2`
  `C₄`-count criteria via `4`-element alternating orbits.
* `Papers.arxiv_2108_01209.hortonFactor_has_c4_at_infty_iff`: Lemma 2.2.

## Source correspondence

* Section 2, Lemma 2.2 — `hortonFactor_has_c4_at_infty_iff`.
-/

public section

namespace Papers.arxiv_2108_01209

open SimpleGraph

/-! ### 1. Exact `C₄`-Counting in the Union of Two `1`-Factors -/

section CycleFourCounting

/-- Canonical characterization of adjacency in `cycleGraph 4`. -/
theorem cycleGraph_four_adj_iff (a b : Fin 4) :
    (cycleGraph 4).Adj a b ↔ b = a + 1 ∨ b = a - 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- A vertex `v₀` lies on an alternating `4`-cycle of two `1`-factor involutions `(σ₁, σ₂)`
iff `σ₁ v₀ ≠ σ₂ v₀` (not a shared edge / `2`-cycle) and `σ₂ (σ₁ (σ₂ (σ₁ v₀))) = v₀`. -/
def IsAltFourCycle {V : Type*} (σ₁ σ₂ : V → V) (v₀ : V) : Prop :=
  σ₁ v₀ ≠ σ₂ v₀ ∧ σ₂ (σ₁ (σ₂ (σ₁ v₀))) = v₀

/-- Definitional expansion of `IsAltFourCycle`. -/
theorem isAltFourCycle_def {V : Type*} (σ₁ σ₂ : V → V) (v₀ : V) :
    IsAltFourCycle σ₁ σ₂ v₀ = (σ₁ v₀ ≠ σ₂ v₀ ∧ σ₂ (σ₁ (σ₂ (σ₁ v₀))) = v₀) := by
  rfl

/-- Logical characterization of `IsAltFourCycle`. -/
@[simp, grind =]
theorem isAltFourCycle_iff {V : Type*} {σ₁ σ₂ : V → V} {v₀ : V} :
    IsAltFourCycle σ₁ σ₂ v₀ ↔ σ₁ v₀ ≠ σ₂ v₀ ∧ σ₂ (σ₁ (σ₂ (σ₁ v₀))) = v₀ := by
  rfl

/-- Symmetry of `IsAltFourCycle` in the two `1`-factors `(a, b)`. -/
theorem IsAltFourCycle.symm {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b)
    {v₀ : V} (hv : IsAltFourCycle a b v₀) : IsAltFourCycle b a v₀ := by
  refine ⟨hv.1.symm, ?_⟩
  have hcyc := hv.2
  have hstep : b v₀ = a (b (a v₀)) := by
    calc b v₀ = b (b (a (b (a v₀)))) := by rw [hcyc]
      _ = a (b (a v₀)) := hb.1 _
  rw [hstep, ha.1, hb.1, ha.1]

/-- For two `1`-factors `σ₁` and `σ₂`, any copy of `cycleGraph 4` in `G₁ ⊔ G₂` alternates edges
between `σ₁` and `σ₂`. -/
theorem copy_cycleGraph_four_alt {V : Type*} {σ₁ σ₂ : V → V}
    (h₁ : (⊤ : SimpleGraph V).IsOneFactor σ₁)
    (h₂ : (⊤ : SimpleGraph V).IsOneFactor σ₂)
    (f : Copy (cycleGraph 4) (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph)) :
    (σ₁ (f 0) = f 1 ∧ σ₂ (f 1) = f 2 ∧ σ₁ (f 2) = f 3 ∧ σ₂ (f 3) = f 0) ∨
    (σ₂ (f 0) = f 1 ∧ σ₁ (f 1) = f 2 ∧ σ₂ (f 2) = f 3 ∧ σ₁ (f 3) = f 0) := by
  have hadj : ∀ i : Fin 4,
      h₁.toSimpleGraph.Adj (f i) (f (i + 1)) ∨ h₂.toSimpleGraph.Adj (f i) (f (i + 1)) := by
    intro i
    exact f.toHom.map_adj ((cycleGraph_four_adj_iff i (i + 1)).mpr (Or.inl rfl))
  have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have hne13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have hne20 : f 2 ≠ f 0 := f.injective.ne (by decide)
  have h0 := hadj 0
  have h1 := hadj 1
  have h2 := hadj 2
  have h3 := hadj 3
  change h₁.toSimpleGraph.Adj (f 0) (f 1) ∨ h₂.toSimpleGraph.Adj (f 0) (f 1) at h0
  change h₁.toSimpleGraph.Adj (f 1) (f 2) ∨ h₂.toSimpleGraph.Adj (f 1) (f 2) at h1
  change h₁.toSimpleGraph.Adj (f 2) (f 3) ∨ h₂.toSimpleGraph.Adj (f 2) (f 3) at h2
  change h₁.toSimpleGraph.Adj (f 3) (f 0) ∨ h₂.toSimpleGraph.Adj (f 3) (f 0) at h3
  rcases h0 with h01 | h01
  · left
    have hs01 : σ₁ (f 0) = f 1 := h01
    have hs12 : σ₂ (f 1) = f 2 := by
      rcases h1 with h12 | h12
      · exact False.elim (hne02 (by rw [← h₁.1 (f 0), hs01, h12]))
      · exact h12
    have hs23 : σ₁ (f 2) = f 3 := by
      rcases h2 with h23 | h23
      · exact h23
      · exact False.elim (hne13 (by rw [← h₂.1 (f 1), hs12, h23]))
    have hs30 : σ₂ (f 3) = f 0 := by
      rcases h3 with h30 | h30
      · exact False.elim (hne20 (by rw [← h₁.1 (f 2), hs23]; exact h30))
      · exact h30
    exact ⟨hs01, hs12, hs23, hs30⟩
  · right
    have hs01 : σ₂ (f 0) = f 1 := h01
    have hs12 : σ₁ (f 1) = f 2 := by
      rcases h1 with h12 | h12
      · exact h12
      · exact False.elim (hne02 (by rw [← h₂.1 (f 0), hs01, h12]))
    have hs23 : σ₂ (f 2) = f 3 := by
      rcases h2 with h23 | h23
      · exact False.elim (hne13 (by rw [← h₁.1 (f 1), hs12, h23]))
      · exact h23
    have hs30 : σ₁ (f 3) = f 0 := by
      rcases h3 with h30 | h30
      · exact h30
      · exact False.elim (hne20 (by rw [← h₂.1 (f 2), hs23]; exact h30))
    exact ⟨hs01, hs12, hs23, hs30⟩

/-- Construct a `Copy (cycleGraph 4) G` from an alternating `4`-cycle `IsAltFourCycle a b v₀`. -/
def mkAltFourCopy {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b)
    {G : SimpleGraph V} (ha_le : ha.toSimpleGraph ≤ G) (hb_le : hb.toSimpleGraph ≤ G)
    {v₀ : V} (hv : IsAltFourCycle a b v₀) : Copy (cycleGraph 4) G := by
  have hne02 : v₀ ≠ b (a v₀) := fun h ↦ by
    apply hv.1
    calc a v₀ = b (b (a v₀)) := (hb.1 _).symm
      _ = b v₀ := by rw [← h]
  have hne13 : a v₀ ≠ a (b (a v₀)) := fun h ↦ hne02 (by
    have := congrArg a h; rwa [ha.1, ha.1] at this)
  have hne01 : v₀ ≠ a v₀ := fun h ↦ (ha.2 v₀).ne h
  have hne12 : a v₀ ≠ b (a v₀) := fun h ↦ (hb.2 (a v₀)).ne h
  have hne23 : b (a v₀) ≠ a (b (a v₀)) := fun h ↦ (ha.2 (b (a v₀))).ne h
  have hne30 : a (b (a v₀)) ≠ v₀ := fun h ↦
    (hb.2 v₀).ne (by calc v₀ = b (a (b (a v₀))) := hv.2.symm
      _ = b v₀ := by rw [h])
  let fn : Fin 4 → V
    | 0 => v₀
    | 1 => a v₀
    | 2 => b (a v₀)
    | 3 => a (b (a v₀))
  have hinj : Function.Injective fn := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij <;>
      first | rfl | exact absurd hij hne01 | exact absurd hij hne02 |
        exact absurd hij hne30.symm | exact absurd hij hne01.symm |
        exact absurd hij hne12 | exact absurd hij hne13 | exact absurd hij hne02.symm |
        exact absurd hij hne12.symm | exact absurd hij hne23 | exact absurd hij hne30 |
        exact absurd hij hne13.symm | exact absurd hij hne23.symm
  refine ⟨⟨fn, ?_⟩, hinj⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [cycleGraph_four_adj_iff] at hij
  · exact absurd hij (by decide)
  · exact ha_le (by change a v₀ = a v₀; rfl)
  · exact absurd hij (by decide)
  · exact hb_le (by
      change b v₀ = a (b (a v₀))
      calc b v₀ = b (b (a (b (a v₀)))) := by rw [hv.2]
        _ = a (b (a v₀)) := hb.1 _)
  · exact ha_le (by change a (a v₀) = v₀; exact ha.1 v₀)
  · exact absurd hij (by decide)
  · exact hb_le (by change b (a v₀) = b (a v₀); rfl)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact hb_le (by change b (b (a v₀)) = a v₀; exact hb.1 (a v₀))
  · exact absurd hij (by decide)
  · exact ha_le (by change a (b (a v₀)) = a (b (a v₀)); rfl)
  · exact hb_le (by change b (a (b (a v₀))) = v₀; exact hv.2)
  · exact absurd hij (by decide)
  · exact ha_le (by change a (a (b (a v₀))) = b (a v₀); exact ha.1 (b (a v₀)))
  · exact absurd hij (by decide)

@[simp]
theorem mkAltFourCopy_zero {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b)
    {G : SimpleGraph V} (ha_le : ha.toSimpleGraph ≤ G) (hb_le : hb.toSimpleGraph ≤ G)
    {v₀ : V} (hv : IsAltFourCycle a b v₀) :
    mkAltFourCopy ha hb ha_le hb_le hv 0 = v₀ := by rfl

@[simp]
theorem mkAltFourCopy_one {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b)
    {G : SimpleGraph V} (ha_le : ha.toSimpleGraph ≤ G) (hb_le : hb.toSimpleGraph ≤ G)
    {v₀ : V} (hv : IsAltFourCycle a b v₀) :
    mkAltFourCopy ha hb ha_le hb_le hv 1 = a v₀ := by rfl

@[simp]
theorem mkAltFourCopy_two {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b)
    {G : SimpleGraph V} (ha_le : ha.toSimpleGraph ≤ G) (hb_le : hb.toSimpleGraph ≤ G)
    {v₀ : V} (hv : IsAltFourCycle a b v₀) :
    mkAltFourCopy ha hb ha_le hb_le hv 2 = b (a v₀) := by rfl

@[simp]
theorem mkAltFourCopy_three {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b)
    {G : SimpleGraph V} (ha_le : ha.toSimpleGraph ≤ G) (hb_le : hb.toSimpleGraph ≤ G)
    {v₀ : V} (hv : IsAltFourCycle a b v₀) :
    mkAltFourCopy ha hb ha_le hb_le hv 3 = a (b (a v₀)) := by rfl

/-- If a copy `C` of `cycleGraph 4` in `G₁ ⊔ G₂` visits `v`, then `IsAltFourCycle σ₁ σ₂ v`. -/
theorem isAltFourCycle_of_mem_range_copy {V : Type*} {σ₁ σ₂ : V → V}
    (h₁ : (⊤ : SimpleGraph V).IsOneFactor σ₁)
    (h₂ : (⊤ : SimpleGraph V).IsOneFactor σ₂)
    (C : Copy (cycleGraph 4) (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph))
    {v : V} (hv : v ∈ Set.range C) :
    IsAltFourCycle σ₁ σ₂ v := by
  rcases hv with ⟨k, rfl⟩
  let rot : (cycleGraph 4) →g (cycleGraph 4) :=
    { toFun := (· + k)
      map_rel' := by
        intro a b hab
        rw [cycleGraph_four_adj_iff] at hab ⊢
        revert hab
        fin_cases a <;> fin_cases b <;> fin_cases k <;> decide }
  let C' : Copy (cycleGraph 4) (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph) :=
    ⟨C.toHom.comp rot, C.injective.comp (fun _ _ hab ↦ add_right_cancel hab)⟩
  have h0 : C' 0 = C k := by change C (0 + k) = C k; rw [zero_add]
  rcases copy_cycleGraph_four_alt h₁ h₂ C' with ⟨h01, h12, h23, h30⟩ | ⟨h01, h12, h23, h30⟩
  · refine ⟨fun heq ↦ (C'.injective.ne (by decide : (1 : Fin 4) ≠ 3)) ?_, ?_⟩
    · calc C' 1 = σ₁ (C' 0) := h01.symm
        _ = σ₂ (C' 0) := by rw [h0, heq]
        _ = σ₂ (σ₂ (C' 3)) := by rw [h30]
        _ = C' 3 := h₂.1 _
    · rw [← h0, h01, h12, h23, h30]
  · have hv2 : IsAltFourCycle σ₂ σ₁ (C' 0) :=
      ⟨fun heq ↦ (C'.injective.ne (by decide : (1 : Fin 4) ≠ 3)) ?_,
        by rw [h01, h12, h23, h30]⟩
    · rw [h0] at hv2
      exact hv2.symm h₂ h₁
    · calc C' 1 = σ₂ (C' 0) := h01.symm
        _ = σ₁ (C' 0) := heq
        _ = σ₁ (σ₁ (C' 3)) := by rw [h30]
        _ = C' 3 := h₁.1 _

/-- In the union of two `1`-factors `(σ₁, σ₂)` on a finite vertex type `V`, the number
of unlabelled copies of `C₄` equals one-quarter of the number of vertices lying on alternating
`4`-cycles `IsAltFourCycle σ₁ σ₂ v₀`. -/
theorem four_mul_copyCount_sup_cycleGraph_four {V : Type*} [Fintype V]
    {σ₁ σ₂ : V → V} (h₁ : (⊤ : SimpleGraph V).IsOneFactor σ₁)
    (h₂ : (⊤ : SimpleGraph V).IsOneFactor σ₂) :
    4 * (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph).copyCount (cycleGraph 4) =
      {v₀ : V | IsAltFourCycle σ₁ σ₂ v₀}.ncard := by
  classical
  have hlab := labelledCopyCount_cycleGraph_eq (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph) (r := 4)
    (by decide)
  let S := {v₀ : V | IsAltFourCycle σ₁ σ₂ v₀}
  let φ : Copy (cycleGraph 4) (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph) → S × Bool := fun f ↦
    ⟨⟨f 0, isAltFourCycle_of_mem_range_copy h₁ h₂ f ⟨0, rfl⟩⟩,
      decide (σ₁ (f 0) = f 1)⟩
  let ψ : S × Bool → Copy (cycleGraph 4) (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph)
    | ⟨⟨v₀, hv⟩, true⟩ => mkAltFourCopy h₁ h₂ le_sup_left le_sup_right hv
    | ⟨⟨v₀, hv⟩, false⟩ => mkAltFourCopy h₂ h₁ le_sup_right le_sup_left (hv.symm h₁ h₂)
  have hbij : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ψ, ?_, ?_⟩
    · intro f
      rcases copy_cycleGraph_four_alt h₁ h₂ f with ⟨h01, h12, h23, h30⟩ | ⟨h01, h12, h23, h30⟩
      · have hd : decide (σ₁ (f 0) = f 1) = true := decide_eq_true h01
        ext i; dsimp [φ, ψ]; rw [hd]; fin_cases i <;> simp [h01, h12, h23]
      · have hne : σ₁ (f 0) ≠ f 1 := fun h ↦ by
          have h1 := f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
          apply h1
          calc f 1 = σ₁ (f 0) := h.symm
            _ = σ₁ (σ₁ (f 3)) := by rw [h30]
            _ = f 3 := h₁.1 _
        have hd : decide (σ₁ (f 0) = f 1) = false := decide_eq_false hne
        ext i; dsimp [φ, ψ]; rw [hd]; fin_cases i <;> simp [h01, h12, h23]
    · rintro ⟨⟨v₀, hv⟩, b⟩
      cases b
      · have hne : σ₁ v₀ ≠ σ₂ v₀ := hv.1
        ext
        · rfl
        · change decide (σ₁ v₀ = σ₂ v₀) = false; exact decide_eq_false hne
      · ext
        · rfl
        · change decide (σ₁ v₀ = σ₁ v₀) = true; exact decide_eq_true rfl
  have hcard : (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph).labelledCopyCount (cycleGraph 4) =
      2 * S.ncard := by
    rw [labelledCopyCount, Fintype.card_eq_nat_card, Nat.card_congr (Equiv.ofBijective φ hbij),
      Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm,
      Set.ncard_eq_toFinset_card', Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [hlab] at hcard
  change 2 * 4 * (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph).copyCount (cycleGraph 4) =
    2 * {v₀ : V | IsAltFourCycle σ₁ σ₂ v₀}.ncard at hcard
  omega

/-- Two `1`-factors `(σ₁, σ₂)` have `C₄`-free union iff no vertex lies on an alternating
`4`-cycle. -/
theorem copyCount_sup_cycleGraph_four_eq_zero_iff {V : Type*} [Fintype V]
    {σ₁ σ₂ : V → V} (h₁ : (⊤ : SimpleGraph V).IsOneFactor σ₁)
    (h₂ : (⊤ : SimpleGraph V).IsOneFactor σ₂) :
    (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph).copyCount (cycleGraph 4) = 0 ↔
      ∀ v₀ : V, ¬ IsAltFourCycle σ₁ σ₂ v₀ := by
  have h4 := four_mul_copyCount_sup_cycleGraph_four h₁ h₂
  have hzero : {v₀ : V | IsAltFourCycle σ₁ σ₂ v₀}.ncard = 0 ↔
      ∀ v₀ : V, ¬ IsAltFourCycle σ₁ σ₂ v₀ := by
    rw [Set.ncard_eq_zero (hs := Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rfl
  rw [← hzero]; omega

/-- Every vertex on an alternating `4`-cycle generates an `IsAltFourCycle` orbit of `4` distinct
vertices `{v₀, a v₀, b (a v₀), a (b (a v₀))}`. -/
theorem isAltFourCycle_orbit_mem {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b)
    {v₀ : V} (hv : IsAltFourCycle a b v₀) :
    IsAltFourCycle a b (a v₀) ∧ IsAltFourCycle a b (b (a v₀)) ∧
    IsAltFourCycle a b (a (b (a v₀))) ∧
    ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V).ncard = 4 := by
  have h1 : IsAltFourCycle a b (a v₀) := by
    refine ⟨?_, ?_⟩
    · rw [ha.1]; exact fun h ↦ hv.1 (by
        calc a v₀ = b (b (a v₀)) := (hb.1 _).symm
          _ = b v₀ := by rw [← h])
    · have hsymm := (hv.symm ha hb).2
      have hbab : b (a (b v₀)) = a v₀ := by
        calc b (a (b v₀)) = a (a (b (a (b v₀)))) := (ha.1 _).symm
          _ = a v₀ := by rw [hsymm]
      rw [ha.1, hbab]
  have h2 : IsAltFourCycle a b (b (a v₀)) := by
    refine ⟨?_, ?_⟩
    · rw [hb.1]; exact fun h ↦ h1.1 (by
        calc a (a v₀) = a (a (b (a v₀))) := by rw [h]
          _ = b (a v₀) := ha.1 _)
    · rw [hv.2]
  have h3 : IsAltFourCycle a b (a (b (a v₀))) := by
    refine ⟨?_, ?_⟩
    · rw [ha.1]; exact fun h ↦ h2.1 (by
        calc a (b (a v₀)) = b (b (a (b (a v₀)))) := (hb.1 _).symm
          _ = b (b (a v₀)) := by rw [← h])
    · calc b (a (b (a (a (b (a v₀)))))) = b (a (b (b (a v₀)))) := by rw [ha.1]
        _ = b (a (a v₀)) := by rw [hb.1]
        _ = b v₀ := by rw [ha.1]
        _ = b (b (a (b (a v₀)))) := by rw [hv.2]
        _ = a (b (a v₀)) := hb.1 _
  let f := mkAltFourCopy ha hb le_sup_left le_sup_right hv
  have hinj : Function.Injective f := f.injective
  have hc : ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V).ncard = 4 := by
    have heq : ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V) = Set.range f := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    rw [heq, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨h1, h2, h3, hc⟩

/-- Two vertices whose alternating `4`-cycle orbits intersect (`u ∈ orbit v₀`) have equal orbits. -/
theorem isAltFourCycle_orbit_eq_of_mem {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b)
    {v₀ u : V} (hv : IsAltFourCycle a b v₀)
    (hu : u ∈ ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V)) :
    ({u, a u, b (a u), a (b (a u))} : Set V) =
      ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V) := by
  have ha_closed : ∀ x ∈ ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V),
      a x ∈ ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V) := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · rw [ha.1]; exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [ha.1]; exact Or.inr (Or.inr (Or.inl rfl))
  have hb_closed : ∀ x ∈ ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V),
      b x ∈ ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V) := by
    have hbv₀ : b v₀ = a (b (a v₀)) := by
      calc b v₀ = b (b (a (b (a v₀)))) := by rw [hv.2]
        _ = a (b (a v₀)) := hb.1 _
    rintro x (rfl | rfl | rfl | rfl)
    · rw [hbv₀]; exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hb.1]; exact Or.inr (Or.inl rfl)
    · rw [hv.2]; exact Or.inl rfl
  have hsub : ({u, a u, b (a u), a (b (a u))} : Set V) ⊆
      ({v₀, a v₀, b (a v₀), a (b (a v₀))} : Set V) := by
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hu
    · exact ha_closed u hu
    · exact hb_closed (a u) (ha_closed u hu)
    · exact ha_closed (b (a u)) (hb_closed (a u) (ha_closed u hu))
  have h1 : IsAltFourCycle a b u := by
    obtain ⟨h1, h2, h3, _⟩ := isAltFourCycle_orbit_mem ha hb hv
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have horb1 := (isAltFourCycle_orbit_mem ha hb hv).2.2.2
  have horb2 := (isAltFourCycle_orbit_mem ha hb h1).2.2.2
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [horb1, horb2]) (Set.toFinite _)

/-- Two `1`-factors `(σ₁, σ₂)` have `copyCount C₄ = 1` iff there exists an alternating `4`-cycle
`v₀` whose `4`-element orbit `{v₀, σ₁ v₀, σ₂ (σ₁ v₀), σ₁ (σ₂ (σ₁ v₀))}` exhausts all solutions
to `IsAltFourCycle σ₁ σ₂`. -/
theorem copyCount_sup_cycleGraph_four_eq_one_iff {V : Type*} [Fintype V]
    {σ₁ σ₂ : V → V} (h₁ : (⊤ : SimpleGraph V).IsOneFactor σ₁)
    (h₂ : (⊤ : SimpleGraph V).IsOneFactor σ₂) :
    (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph).copyCount (cycleGraph 4) = 1 ↔
      ∃ v₀ : V, IsAltFourCycle σ₁ σ₂ v₀ ∧
        ∀ w : V, IsAltFourCycle σ₁ σ₂ w →
          w ∈ ({v₀, σ₁ v₀, σ₂ (σ₁ v₀), σ₁ (σ₂ (σ₁ v₀))} : Set V) := by
  classical
  have h4 := four_mul_copyCount_sup_cycleGraph_four h₁ h₂
  constructor
  · intro hc
    have hnc : {v₀ : V | IsAltFourCycle σ₁ σ₂ v₀}.ncard = 4 := by rw [hc] at h4; omega
    have hne : {v₀ : V | IsAltFourCycle σ₁ σ₂ v₀}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    rcases hne with ⟨v₀, hv₀⟩
    obtain ⟨h1, h2, h3, horb⟩ := isAltFourCycle_orbit_mem h₁ h₂ hv₀
    have hsub : ({v₀, σ₁ v₀, σ₂ (σ₁ v₀), σ₁ (σ₂ (σ₁ v₀))} : Set V) ⊆
        {w : V | IsAltFourCycle σ₁ σ₂ w} := by
      intro w hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hv₀
      · exact h1
      · exact h2
      · exact h3
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [horb, hnc]) (Set.toFinite _)
    refine ⟨v₀, hv₀, fun w hw ↦ ?_⟩
    rw [heq]; exact hw
  · rintro ⟨v₀, hv₀, huniq⟩
    obtain ⟨h1, h2, h3, horb⟩ := isAltFourCycle_orbit_mem h₁ h₂ hv₀
    have heq : {w : V | IsAltFourCycle σ₁ σ₂ w} =
        ({v₀, σ₁ v₀, σ₂ (σ₁ v₀), σ₁ (σ₂ (σ₁ v₀))} : Set V) := by
      ext w; constructor
      · exact huniq w
      · rintro (rfl | rfl | rfl | rfl)
        · exact hv₀
        · exact h1
        · exact h2
        · exact h3
    rw [heq, horb] at h4
    omega

/-- Two `1`-factors `(σ₁, σ₂)` have `copyCount C₄ = 2` iff there exist two alternating `4`-cycles
`v₁, v₂` in disjoint orbits whose union exhausts all solutions to `IsAltFourCycle σ₁ σ₂`. -/
theorem copyCount_sup_cycleGraph_four_eq_two_iff {V : Type*} [Fintype V]
    {σ₁ σ₂ : V → V} (h₁ : (⊤ : SimpleGraph V).IsOneFactor σ₁)
    (h₂ : (⊤ : SimpleGraph V).IsOneFactor σ₂) :
    (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph).copyCount (cycleGraph 4) = 2 ↔
      ∃ v₁ v₂ : V, IsAltFourCycle σ₁ σ₂ v₁ ∧ IsAltFourCycle σ₁ σ₂ v₂ ∧
        v₂ ∉ ({v₁, σ₁ v₁, σ₂ (σ₁ v₁), σ₁ (σ₂ (σ₁ v₁))} : Set V) ∧
        ∀ w : V, IsAltFourCycle σ₁ σ₂ w →
          w ∈ ({v₁, σ₁ v₁, σ₂ (σ₁ v₁), σ₁ (σ₂ (σ₁ v₁))} : Set V) ∨
          w ∈ ({v₂, σ₁ v₂, σ₂ (σ₁ v₂), σ₁ (σ₂ (σ₁ v₂))} : Set V) := by
  classical
  have h4 := four_mul_copyCount_sup_cycleGraph_four h₁ h₂
  constructor
  · intro hc
    have hnc : {v₀ : V | IsAltFourCycle σ₁ σ₂ v₀}.ncard = 8 := by rw [hc] at h4; omega
    obtain ⟨v₁, hv₁⟩ : {v₀ : V | IsAltFourCycle σ₁ σ₂ v₀}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    let O₁ : Set V := {v₁, σ₁ v₁, σ₂ (σ₁ v₁), σ₁ (σ₂ (σ₁ v₁))}
    obtain ⟨h11, h12, h13, horb1⟩ := isAltFourCycle_orbit_mem h₁ h₂ hv₁
    have hsub1 : O₁ ⊆ {w : V | IsAltFourCycle σ₁ σ₂ w} := by
      rintro w (rfl | rfl | rfl | rfl) <;> assumption
    have hdiff_ne : ({w : V | IsAltFourCycle σ₁ σ₂ w} \ O₁).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero ?_
      rw [Set.ncard_sdiff hsub1 (Set.toFinite _), hnc, horb1]; omega
    rcases hdiff_ne with ⟨v₂, hv₂, hv₂_not⟩
    let O₂ : Set V := {v₂, σ₁ v₂, σ₂ (σ₁ v₂), σ₁ (σ₂ (σ₁ v₂))}
    obtain ⟨h21, h22, h23, horb2⟩ := isAltFourCycle_orbit_mem h₁ h₂ hv₂
    have hsub2 : O₂ ⊆ {w : V | IsAltFourCycle σ₁ σ₂ w} := by
      rintro w (rfl | rfl | rfl | rfl) <;> assumption
    have hdisj : Disjoint O₁ O₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have heq1 := isAltFourCycle_orbit_eq_of_mem h₁ h₂ hv₁ hx1
      have heq2 := isAltFourCycle_orbit_eq_of_mem h₁ h₂ hv₂ hx2
      have hO : O₂ = O₁ := heq2.symm.trans heq1
      have hv2_in : v₂ ∈ O₂ := Or.inl rfl
      exact hv₂_not (hO ▸ hv2_in)
    have hcard_union : (O₁ ∪ O₂).ncard = 8 := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), horb1, horb2]
    have heq := Set.eq_of_subset_of_ncard_le (Set.union_subset hsub1 hsub2)
      (by rw [hcard_union, hnc]) (Set.toFinite _)
    refine ⟨v₁, v₂, hv₁, hv₂, hv₂_not, fun w hw ↦ ?_⟩
    have hw' : w ∈ O₁ ∪ O₂ := heq ▸ hw
    exact hw'
  · rintro ⟨v₁, v₂, hv₁, hv₂, hv₂_not, hcov⟩
    let O₁ : Set V := {v₁, σ₁ v₁, σ₂ (σ₁ v₁), σ₁ (σ₂ (σ₁ v₁))}
    let O₂ : Set V := {v₂, σ₁ v₂, σ₂ (σ₁ v₂), σ₁ (σ₂ (σ₁ v₂))}
    obtain ⟨h11, h12, h13, horb1⟩ := isAltFourCycle_orbit_mem h₁ h₂ hv₁
    obtain ⟨h21, h22, h23, horb2⟩ := isAltFourCycle_orbit_mem h₁ h₂ hv₂
    have hdisj : Disjoint O₁ O₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have heq1 := isAltFourCycle_orbit_eq_of_mem h₁ h₂ hv₁ hx1
      have heq2 := isAltFourCycle_orbit_eq_of_mem h₁ h₂ hv₂ hx2
      have hO : O₂ = O₁ := heq2.symm.trans heq1
      have hv2_in : v₂ ∈ O₂ := Or.inl rfl
      have hv2_in1 : v₂ ∈ O₁ := hO ▸ hv2_in
      exact hv₂_not hv2_in1
    have heq : {w : V | IsAltFourCycle σ₁ σ₂ w} = O₁ ∪ O₂ := by
      ext w; constructor
      · exact hcov w
      · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;> assumption
    rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), horb1, horb2] at h4
    omega

/-- Conjugation of `factorPartner` under translation `optionAddEquiv`:
`factorPartner (a + b) x = optionAddEquiv b (factorPartner a (optionAddEquiv (-b) x))`. -/
theorem factorPartner_add_eq_conj {Γ : Type*} [AddCommGroup Γ] {S : Set (Sym2 Γ)}
    (hS : IsGroupStarter S) (a b : Γ) (x : Option Γ) :
    hS.factorPartner (a + b) x =
      optionAddEquiv b (hS.factorPartner a (optionAddEquiv (-b) x)) := by
  rcases x with _ | y
  · rw [optionAddEquiv_none, IsGroupStarter.factorPartner_none, IsGroupStarter.factorPartner_none,
      optionAddEquiv_some]
  · rw [optionAddEquiv_some]
    by_cases hy : y = a + b
    · subst hy
      rw [IsGroupStarter.factorPartner_some_self, add_neg_cancel_right,
        IsGroupStarter.factorPartner_some_self, optionAddEquiv_none]
    · have hyb : y + -b ≠ a := fun h ↦ hy (by
        have := congrArg (· + b) h; simpa [add_assoc] using this)
      rw [IsGroupStarter.factorPartner_some_of_ne _ hy,
        IsGroupStarter.factorPartner_some_of_ne _ hyb, optionAddEquiv_some]
      congr 1
      have hsub : y - (a + b) = y + -b - a := by abel
      rw [hsub]; abel

/-- Translation `optionAddEquiv b` transports `IsAltFourCycle` between shifted starter factors
for any two (possibly distinct) group starters `S` and `T`. -/
theorem isAltFourCycle_optionAddEquiv_iff {Γ : Type*} [AddCommGroup Γ] {S T : Set (Sym2 Γ)}
    (hS : IsGroupStarter S) (hT : IsGroupStarter T) (g₁ g₂ b : Γ) (v : Option Γ) :
    IsAltFourCycle (hS.factorPartner (g₁ + b)) (hT.factorPartner (g₂ + b)) (optionAddEquiv b v) ↔
      IsAltFourCycle (hS.factorPartner g₁) (hT.factorPartner g₂) v := by
  have ha : ∀ x : Option Γ, optionAddEquiv (-b) (optionAddEquiv b x) = x := fun x ↦ by
    cases x with
    | none => rw [optionAddEquiv_none, optionAddEquiv_none]
    | some y => rw [optionAddEquiv_some, optionAddEquiv_some, add_neg_cancel_right]
  simp only [isAltFourCycle_iff, factorPartner_add_eq_conj hS, factorPartner_add_eq_conj hT, ha]
  rw [(optionAddEquiv b).injective.eq_iff, ne_eq, (optionAddEquiv b).injective.eq_iff]

end CycleFourCounting

/-! ### 2. Lemma 2.2: Horton `4`-Cycles through `∞` -/

section HortonInftyCycles

variable {F : Type*} [Field F] [Fintype F]

/-- When `|F| ≡ 3 (mod 4)`, `|F| ≠ 3`, `β ∈ NQR(F) \ {-1}`, and `i ∈ QR(F)`, the alternating
`4`-cycle condition `IsAltFourCycle (F₀) (Fᵢ)` at `none` (`∞`) holds iff `β ^ 2 - β + 1 = 0`. -/
theorem hortonFactor_isAltFourCycle_none_iff
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1)
    {i : F} (hi : i ∈ qrSet F) :
    let hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
    IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) none ↔ β ^ 2 - β + 1 = 0 := by
  classical
  intro hS
  have hi0 : i ≠ 0 := hi.1
  have hneg_i_nqr : -i ∈ nqrSet F := (neg_mem_nqrSet_iff hq4).mpr hi
  have hβ0 : β ≠ 0 := nqrSet_ne_zero hβ
  have h01 : hS.factorPartner 0 none = some 0 := IsGroupStarter.factorPartner_none hS 0
  have hi_ne0 : (0 : F) ≠ i := hi0.symm
  have h12 : hS.factorPartner i (some 0) = some (-i * β⁻¹ + i) := by
    rw [IsGroupStarter.factorPartner_some_of_ne hS hi_ne0, zero_sub,
      hortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 hneg_i_nqr]
  have hp_i : hS.partner i = i * β :=
    hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 hi
  have hp_i_inv : hS.partner (i * β) = i := by
    calc hS.partner (i * β) = hS.partner (hS.partner i) := by rw [hp_i]
      _ = i := hS.partner_involutive i
  have hne : hS.factorPartner 0 none ≠ hS.factorPartner i none := by
    rw [h01, IsGroupStarter.factorPartner_none, ne_eq, Option.some.injEq]
    exact hi0.symm
  rw [isAltFourCycle_iff]
  refine ⟨fun ⟨_, hcyc⟩ ↦ ?_, fun hcubic ↦ ⟨hne, ?_⟩⟩
  · have hstep1 : hS.factorPartner 0 (some (-i * β⁻¹ + i)) = some i := by
      have h1 := congrArg (hS.factorPartner i) hcyc
      rw [(hS.isOneFactor_factorPartner i).1] at h1
      rw [h01, h12] at h1
      simpa using h1
    have h0eq : -i * β⁻¹ + i ≠ 0 := by
      intro h0
      rw [h0, IsGroupStarter.factorPartner_some_self] at hstep1
      cases hstep1
    rw [IsGroupStarter.factorPartner_some_of_ne hS h0eq, sub_zero, Option.some.injEq, add_zero]
      at hstep1
    have heq2 : -i * β⁻¹ + i = i * β := by
      calc -i * β⁻¹ + i = hS.partner (hS.partner (-i * β⁻¹ + i)) := (hS.partner_involutive _).symm
        _ = hS.partner i := by rw [hstep1]
        _ = i * β := hp_i
    have hmul : (-i * β⁻¹ + i) * β = (i * β) * β := congrArg (· * β) heq2
    have hid : i * (β ^ 2 - β + 1) = 0 := by
      calc i * (β ^ 2 - β + 1) = (i * β) * β - i * β + i := by ring
        _ = (-i * β⁻¹ + i) * β - i * β + i := by rw [← hmul]
        _ = -i * (β⁻¹ * β) + i := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hβ0]; ring
    exact (mul_eq_zero.mp hid).resolve_left hi0
  · have hid : -i * β⁻¹ + i = i * β := by
      have hβ2 : β ^ 2 - β + 1 = 0 := hcubic
      calc -i * β⁻¹ + i = -i * β⁻¹ + i * (β * β⁻¹) := by rw [mul_inv_cancel₀ hβ0, mul_one]
        _ = i * (β - 1) * β⁻¹ := by ring
        _ = i * (β ^ 2) * β⁻¹ := by linear_combination -i * β⁻¹ * hβ2
        _ = i * β * (β * β⁻¹) := by ring
        _ = i * β := by rw [mul_inv_cancel₀ hβ0, mul_one]
    rw [h01, h12, hid]
    have hib_ne0 : i * β ≠ 0 := mul_ne_zero hi0 hβ0
    rw [IsGroupStarter.factorPartner_some_of_ne hS hib_ne0, sub_zero, add_zero, hp_i_inv,
      IsGroupStarter.factorPartner_some_self]

/-- **Lemma 2.2**: Let `|F| ≡ 3 (mod 4)` with `|F| ≠ 3`, and
`β ∈ NQR(F) \ {-1}`. Then the uniform `1`-factorization induced by `S_β` contains a `4`-cycle
with `∞` (`none`) as a vertex if and only if `β ^ 2 - β + 1 = 0`. -/
theorem hortonFactor_has_c4_at_infty_iff
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) :
    let hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
    (∃ (g h : F) (C : Copy (cycleGraph 4) (hS.factor g ⊔ hS.factor h)),
        g ≠ h ∧ (none : Option F) ∈ Set.range C) ↔
      β ^ 2 - β + 1 = 0 := by
  classical
  intro hS
  constructor
  · rintro ⟨g, h, C, hgh, hk⟩
    have hcyc : IsAltFourCycle (hS.factorPartner g) (hS.factorPartner h) none :=
      isAltFourCycle_of_mem_range_copy (hS.isOneFactor_factorPartner g)
        (hS.isOneFactor_factorPartner h) C hk
    have hcyc0 : IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner (h - g)) none := by
      have heq := isAltFourCycle_optionAddEquiv_iff hS hS 0 (h - g) g none
      rw [optionAddEquiv_none, zero_add, sub_add_cancel] at heq
      exact heq.mp hcyc
    have hd0 : h - g ≠ 0 := sub_ne_zero.mpr hgh.symm
    have hdmem : h - g ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hd0
    rcases hdmem with hdqr | hdnqr
    · exact (hortonFactor_isAltFourCycle_none_iff hq4 hq3 hβ hβ1 hdqr).mp hcyc0
    · have hndqr : g - h ∈ qrSet F :=
        (show g - h = -(h - g) by ring) ▸ (neg_mem_qrSet_iff hq4).mpr hdnqr
      have hcyc_rev := hcyc0.symm (hS.isOneFactor_factorPartner 0)
        (hS.isOneFactor_factorPartner (h - g))
      have hcyc_gh : IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner (g - h)) none := by
        have heq := isAltFourCycle_optionAddEquiv_iff hS hS 0 (g - h) (h - g) none
        rw [optionAddEquiv_none, zero_add, show g - h + (h - g) = 0 by ring] at heq
        exact heq.mp hcyc_rev
      exact (hortonFactor_isAltFourCycle_none_iff hq4 hq3 hβ hβ1 hndqr).mp hcyc_gh
  · intro hcubic
    have hcyc1 := (hortonFactor_isAltFourCycle_none_iff hq4 hq3 hβ hβ1 one_mem_qrSet).mpr hcubic
    refine ⟨0, 1, mkAltFourCopy (hS.isOneFactor_factorPartner 0) (hS.isOneFactor_factorPartner 1)
      le_sup_left le_sup_right hcyc1, zero_ne_one, 0, rfl⟩

end HortonInftyCycles

end Papers.arxiv_2108_01209
