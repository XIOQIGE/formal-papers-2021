module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Vanaret, "Interval constraint
   programming for globally solving catalog-based categorical optimization", arXiv:2104.03652
   (arXiv:2104.03652v5), https://arxiv.org/abs/2104.03652, DOI:
   https://doi.org/10.1007/s10898-023-01362-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_03652.Reformulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Binary Decision Variable Encodings and Epigraph Reformulation

Formalization of binary decision-variable encodings and epigraph reformulation
(`arXiv:2104.03652v5`):

1. **Binary & epigraph**: `IsBinaryFeasible`, `IsBinaryGlobalMin`, `IsEpigraphFeasible`,
   `IsEpigraphGlobalMin`, `exists_isBinaryGlobalMin_iff_isDiscreteGlobalMin`,
   `isEpigraphGlobalMin_iff_isGlobalMin`.
2. **Scenarios 1 & 2**: `scenario1BinaryDiscrete`, `scenario2BinaryDiscrete`,
   `scenario1Binary_isBinaryFeasible_iff`, `scenario2Binary_isBinaryFeasible_iff`,
   `scenario2Binary_isGlobalMin`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):
- Sec. 1.4 (`Vanaret.tex:197`), Sec. 4.2.2 fn. 2 (`Vanaret.tex:682`): binary & epigraph encodings.
- Sec. 4.2.2 (`Vanaret.tex:669-683`, Eq. 6): `scenario1BinaryDiscrete` and `scenario1Binary_*`.
- Sec. 4.3.2 (`Vanaret.tex:772-785`, Eq. 7): `scenario2BinaryDiscrete` and `scenario2Binary_*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

/-! ### Part 1: General binary decision variable encoding and epigraph reformulation -/

namespace DiscreteCatalogProblem
variable {ιₓ ιᵧ κ γ : Type*} (D : DiscreteCatalogProblem ιₓ ιᵧ κ γ)

/-- Binary decision-variable feasibility for `D`: `x ∈ D.boxX`, `y ∈ D.boxY`, constraints,
binary weights `b u ∈ {0, 1}` on `D.items` vanishing outside `D.items` with
`∑ u ∈ D.items, b u = 1`, and `y = ∑ u ∈ D.items, b u • D.propMap u`. -/
def IsBinaryFeasible (x : ιₓ → ℝ) (y : ιᵧ → ℝ) (b : γ → ℝ) : Prop :=
  x ∈ D.boxX ∧ y ∈ D.boxY ∧ (∀ k, D.cLo k ≤ D.constr x y k ∧ D.constr x y k ≤ D.cHi k) ∧
    (∀ u ∈ D.items, b u = 0 ∨ b u = 1) ∧ (∀ u ∉ D.items, b u = 0) ∧
    (∑ u ∈ D.items, b u = 1) ∧ (y = ∑ u ∈ D.items, b u • D.propMap u)
theorem isBinaryFeasible_def (x : ιₓ → ℝ) (y : ιᵧ → ℝ) (b : γ → ℝ) : D.IsBinaryFeasible x y b =
    (x ∈ D.boxX ∧ y ∈ D.boxY ∧ (∀ k, D.cLo k ≤ D.constr x y k ∧ D.constr x y k ≤ D.cHi k) ∧
      (∀ u ∈ D.items, b u = 0 ∨ b u = 1) ∧ (∀ u ∉ D.items, b u = 0) ∧
      (∑ u ∈ D.items, b u = 1) ∧ (y = ∑ u ∈ D.items, b u • D.propMap u)) := by rfl
@[simp, grind =] theorem isBinaryFeasible_iff {x : ιₓ → ℝ} {y : ιᵧ → ℝ} {b : γ → ℝ} :
    D.IsBinaryFeasible x y b ↔ x ∈ D.boxX ∧ y ∈ D.boxY ∧
      (∀ k, D.cLo k ≤ D.constr x y k ∧ D.constr x y k ≤ D.cHi k) ∧
      (∀ u ∈ D.items, b u = 0 ∨ b u = 1) ∧ (∀ u ∉ D.items, b u = 0) ∧
      (∑ u ∈ D.items, b u = 1) ∧ (y = ∑ u ∈ D.items, b u • D.propMap u) := Iff.rfl

/-- Global optimality in the binary decision-variable reformulation of `D`. -/
def IsBinaryGlobalMin (x : ιₓ → ℝ) (y : ιᵧ → ℝ) (b : γ → ℝ) : Prop :=
  D.IsBinaryFeasible x y b ∧ ∀ x' y' b', D.IsBinaryFeasible x' y' b' → D.obj x y ≤ D.obj x' y'
theorem isBinaryGlobalMin_def (x : ιₓ → ℝ) (y : ιᵧ → ℝ) (b : γ → ℝ) : D.IsBinaryGlobalMin x y b =
    (D.IsBinaryFeasible x y b ∧
      ∀ x' y' b', D.IsBinaryFeasible x' y' b' → D.obj x y ≤ D.obj x' y') := by rfl
@[simp, grind =] theorem isBinaryGlobalMin_iff {x : ιₓ → ℝ} {y : ιᵧ → ℝ} {b : γ → ℝ} :
    D.IsBinaryGlobalMin x y b ↔ D.IsBinaryFeasible x y b ∧
      ∀ x' y' b', D.IsBinaryFeasible x' y' b' → D.obj x y ≤ D.obj x' y' := Iff.rfl

private lemma exists_unique_eq_one_of_binary [DecidableEq γ] {s : Finset γ} {b : γ → ℝ}
    (hb01 : ∀ u ∈ s, b u = 0 ∨ b u = 1) (hsum : ∑ u ∈ s, b u = 1) :
    ∃ u₀ ∈ s, ∀ u ∈ s, b u = if u = u₀ then 1 else 0 := by
  have hex : ∃ u₀ ∈ s, b u₀ = 1 := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ u ∈ s, b u = 0 := fun u hu ↦ (hb01 u hu).elim id fun h1 ↦ absurd h1 (hnone u hu)
    rw [Finset.sum_eq_zero hzero] at hsum; exact zero_ne_one hsum
  obtain ⟨u₀, hu₀, hb₀⟩ := hex
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  split_ifs with h
  · exact h ▸ hb₀
  · by_contra hne
    have hbu : b u = 1 := (hb01 u hu).elim (fun h0 ↦ absurd h0 hne) id
    have hsub : ({u₀, u} : Finset γ) ⊆ s := fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hnonneg : ∀ v ∈ s, (0 : ℝ) ≤ b v :=
      fun v hv ↦ by rcases hb01 v hv with h0 | h1 <;> linarith
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ ↦ hnonneg v hv
    have hpair : ∑ v ∈ ({u₀, u} : Finset γ), b v = 2 := by
      rw [Finset.sum_pair (Ne.symm h), hb₀, hbu]; norm_num
    linarith

/-- Every binary feasible vector `b` equals `Pi.single u₀ 1` for a unique `u₀ ∈ D.items`. -/
theorem isBinaryFeasible_eq_piSingle [DecidableEq γ] {x : ιₓ → ℝ} {y : ιᵧ → ℝ} {b : γ → ℝ}
    (h : D.IsBinaryFeasible x y b) :
    ∃ u₀ ∈ D.items, b = Pi.single u₀ 1 ∧ D.IsDiscreteFeasible x u₀ ∧ D.propMap u₀ = y := by
  obtain ⟨hx, hy, hc, hb01, hbout, hsum, hcomb⟩ := h
  obtain ⟨u₀, hu₀, hchar⟩ := exists_unique_eq_one_of_binary hb01 hsum
  have hb_eq : b = Pi.single u₀ 1 := by
    ext u; by_cases hu : u ∈ D.items
    · rw [hchar u hu, Pi.single_apply]
    · by_cases heq : u = u₀
      · exact absurd (heq ▸ hu₀) hu
      · rw [hbout u hu, Pi.single_eq_of_ne heq]
  have hy_eq : D.propMap u₀ = y := by
    rw [hcomb]; symm
    refine (Finset.sum_eq_single_of_mem u₀ hu₀ fun u hu hne ↦ ?_).trans ?_
    · rw [hchar u hu, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), zero_smul]
    · rw [hb_eq, Pi.single_eq_same, one_smul]
  exact ⟨u₀, hu₀, hb_eq, D.isDiscreteFeasible_iff.2 ⟨hx, hy_eq.symm ▸ hy, hy_eq.symm ▸ hc, hu₀⟩,
    hy_eq⟩

/-- Characterization of binary feasibility at `b = Pi.single u₀ 1`. -/
theorem isBinaryFeasible_piSingle_iff [DecidableEq γ] {x : ιₓ → ℝ} {y : ιᵧ → ℝ} {u₀ : γ} :
    D.IsBinaryFeasible x y (Pi.single u₀ 1) ↔ D.IsDiscreteFeasible x u₀ ∧ D.propMap u₀ = y := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hy⟩ ↦ ?_⟩
  · obtain ⟨u₁, _, hsingle, hd, hy⟩ := D.isBinaryFeasible_eq_piSingle h
    have hu : u₀ = u₁ := by
      have hval := congr_fun hsingle u₀
      rw [Pi.single_eq_same, Pi.single_apply] at hval
      split_ifs at hval with heq
      · exact heq
      · exact absurd hval one_ne_zero
    exact hu ▸ ⟨hd, hy⟩
  · obtain ⟨hx, hpy, hc, hu₀⟩ := D.isDiscreteFeasible_iff.1 hd
    refine D.isBinaryFeasible_iff.2 ⟨hx, hy ▸ hpy, hy ▸ hc, fun u _ ↦ ?_, fun u hu ↦ ?_, ?_, ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> simp
    · by_cases heq : u = u₀
      · exact absurd (heq ▸ hu₀) hu
      · exact Pi.single_eq_of_ne heq 1
    · exact (Finset.sum_eq_single_of_mem u₀ hu₀ fun _ _ hne ↦
        Pi.single_eq_of_ne hne 1).trans (Pi.single_eq_same u₀ 1)
    · rw [← hy]; symm
      exact (Finset.sum_eq_single_of_mem u₀ hu₀ fun u _ hne ↦ by
        rw [Pi.single_eq_of_ne hne 1, zero_smul]).trans (by rw [Pi.single_eq_same, one_smul])

/-- Exact equivalence between existential binary feasibility and discrete catalog feasibility. -/
theorem exists_isBinaryFeasible_iff_isDiscreteFeasible {x : ιₓ → ℝ} {y : ιᵧ → ℝ} :
    (∃ b, D.IsBinaryFeasible x y b) ↔ ∃ u, D.IsDiscreteFeasible x u ∧ D.propMap u = y := by
  classical
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨u, hu, hy⟩ ↦ ⟨Pi.single u 1, ?_⟩⟩
  · obtain ⟨u₀, _, _, hd, hy⟩ := D.isBinaryFeasible_eq_piSingle hb; exact ⟨u₀, hd, hy⟩
  · exact D.isBinaryFeasible_piSingle_iff.2 ⟨hu, hy⟩

/-- Exact equivalence between existential binary feasibility and property-space feasibility. -/
theorem exists_isBinaryFeasible_iff_isFeasible {x : ιₓ → ℝ} {y : ιᵧ → ℝ} :
    (∃ b, D.IsBinaryFeasible x y b) ↔ D.toMixedProblem.IsFeasible x y :=
  D.exists_isBinaryFeasible_iff_isDiscreteFeasible.trans D.exists_isDiscreteFeasible_iff_isFeasible

/-- Characterization of binary global optimality at `b = Pi.single u₀ 1`. -/
theorem isBinaryGlobalMin_piSingle_iff [DecidableEq γ] {x : ιₓ → ℝ} {y : ιᵧ → ℝ} {u₀ : γ} :
    D.IsBinaryGlobalMin x y (Pi.single u₀ 1) ↔ D.IsDiscreteGlobalMin x u₀ ∧ D.propMap u₀ = y := by
  rw [isBinaryGlobalMin_iff, isBinaryFeasible_piSingle_iff, isDiscreteGlobalMin_iff]
  refine ⟨fun ⟨⟨hd, hy⟩, hmin⟩ ↦ ⟨⟨hd, fun x' u' hu' ↦ ?_⟩, hy⟩,
    fun ⟨⟨hd, hmin⟩, hy⟩ ↦ ⟨⟨hd, hy⟩, fun x' y' b' hb' ↦ ?_⟩⟩
  · have hb' := D.isBinaryFeasible_piSingle_iff.2 ⟨hu', rfl⟩
    simpa only [hy] using hmin x' (D.propMap u') (Pi.single u' 1) hb'
  · obtain ⟨u', _, _, hu', hy'⟩ := D.isBinaryFeasible_eq_piSingle hb'
    simpa only [hy, hy'] using hmin x' u' hu'

/-- Equivalence between existential binary global optimality and discrete global optimality. -/
theorem exists_isBinaryGlobalMin_iff_isDiscreteGlobalMin {x : ιₓ → ℝ} {y : ιᵧ → ℝ} :
    (∃ b, D.IsBinaryGlobalMin x y b) ↔ ∃ u, D.IsDiscreteGlobalMin x u ∧ D.propMap u = y := by
  classical
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨u, hu, hy⟩ ↦ ⟨Pi.single u 1, ?_⟩⟩
  · obtain ⟨u₀, _, hsingle, _, _⟩ := D.isBinaryFeasible_eq_piSingle hb.1
    rw [hsingle, D.isBinaryGlobalMin_piSingle_iff] at hb; exact ⟨u₀, hb⟩
  · exact D.isBinaryGlobalMin_piSingle_iff.2 ⟨hu, hy⟩

end DiscreteCatalogProblem

namespace MixedCategoricalProblem
variable {ιₓ ιᵧ κ : Type*} (P : MixedCategoricalProblem ιₓ ιᵧ κ)

/-- Epigraph feasibility `P.IsFeasible x y ∧ P.obj x y ≤ t` for auxiliary scalar `t : ℝ`. -/
def IsEpigraphFeasible (x : ιₓ → ℝ) (y : ιᵧ → ℝ) (t : ℝ) : Prop :=
  P.IsFeasible x y ∧ P.obj x y ≤ t
theorem isEpigraphFeasible_def (x : ιₓ → ℝ) (y : ιᵧ → ℝ) (t : ℝ) :
    P.IsEpigraphFeasible x y t = (P.IsFeasible x y ∧ P.obj x y ≤ t) := by rfl
@[simp, grind =] theorem isEpigraphFeasible_iff {x : ιₓ → ℝ} {y : ιᵧ → ℝ} {t : ℝ} :
    P.IsEpigraphFeasible x y t ↔ P.IsFeasible x y ∧ P.obj x y ≤ t := Iff.rfl

/-- Epigraph global optimality minimizing the auxiliary epigraph variable `t : ℝ`. -/
def IsEpigraphGlobalMin (x : ιₓ → ℝ) (y : ιᵧ → ℝ) (t : ℝ) : Prop :=
  P.IsEpigraphFeasible x y t ∧ ∀ x' y' t', P.IsEpigraphFeasible x' y' t' → t ≤ t'
theorem isEpigraphGlobalMin_def (x : ιₓ → ℝ) (y : ιᵧ → ℝ) (t : ℝ) :
    P.IsEpigraphGlobalMin x y t =
      (P.IsEpigraphFeasible x y t ∧ ∀ x' y' t', P.IsEpigraphFeasible x' y' t' → t ≤ t') := by rfl
@[simp, grind =] theorem isEpigraphGlobalMin_iff {x : ιₓ → ℝ} {y : ιᵧ → ℝ} {t : ℝ} :
    P.IsEpigraphGlobalMin x y t ↔
      P.IsEpigraphFeasible x y t ∧ ∀ x' y' t', P.IsEpigraphFeasible x' y' t' → t ≤ t' := Iff.rfl

/-- Equivalence between epigraph global optimality of `(x, y, t)` and global optimality of `(x, y)`
with `t = P.obj x y`. -/
theorem isEpigraphGlobalMin_iff_isGlobalMin {x : ιₓ → ℝ} {y : ιᵧ → ℝ} {t : ℝ} :
    P.IsEpigraphGlobalMin x y t ↔ P.IsGlobalMin x y ∧ t = P.obj x y := by
  rw [isEpigraphGlobalMin_iff, isEpigraphFeasible_iff, isGlobalMin_iff]
  refine ⟨fun ⟨⟨hfeas, hle⟩, hmin⟩ ↦ ?_, fun ⟨⟨hfeas, hmin⟩, ht⟩ ↦ ?_⟩
  · have hge : t ≤ P.obj x y := hmin x y (P.obj x y) ⟨hfeas, le_rfl⟩
    have hteq : t = P.obj x y := le_antisymm hge hle
    exact ⟨⟨hfeas, fun x' y' hf' ↦ hteq ▸ hmin x' y' (P.obj x' y') ⟨hf', le_rfl⟩⟩, hteq⟩
  · exact ⟨⟨hfeas, ht.ge⟩, fun x' y' t' ⟨hf', ht'⟩ ↦ ht ▸ (hmin x' y' hf').trans ht'⟩

end MixedCategoricalProblem

/-! ### Part 2: Scenario 1 and Scenario 2 binary models -/

private def boxX016 : NonemptyInterval (Fin 1 → ℝ) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
private def boxY020m1010 : NonemptyInterval (Fin 2 → ℝ) :=
  ⟨⟨fun j ↦ if j = 0 then 0 else -10, fun j ↦ if j = 0 then 20 else 10⟩,
    fun j ↦ by fin_cases j <;> norm_num⟩
private noncomputable def mkBinaryCatalogProb {γ : Type*} [Fintype γ] (pm : γ → Fin 2 → ℝ) :
    DiscreteCatalogProblem (Fin 1) (Fin 2) (Fin 1) γ :=
  { boxX := boxX016, boxY := boxY020m1010, obj := fun _ y ↦ (y 0) ^ 3,
    constr := fun x y _ ↦ 2 * y 0 - (x 0 - (y 1) ^ 2), cLo := fun _ ↦ 0, cHi := fun _ ↦ 0,
    items := Finset.univ, propMap := pm }

private lemma mkBinaryCatalogProb_isDiscreteFeasible_iff {γ : Type*} [Fintype γ]
    (pm : γ → Fin 2 → ℝ) {x : Fin 1 → ℝ} {u : γ} :
    (mkBinaryCatalogProb pm).IsDiscreteFeasible x u ↔
      (0 ≤ x 0 ∧ x 0 ≤ 16) ∧ (0 ≤ pm u 0 ∧ pm u 0 ≤ 20) ∧
        (-10 ≤ pm u 1 ∧ pm u 1 ≤ 10) ∧ x 0 = 2 * pm u 0 + (pm u 1) ^ 2 := by
  rw [DiscreteCatalogProblem.isDiscreteFeasible_iff]
  simp only [mkBinaryCatalogProb, boxX016, boxY020m1010, NonemptyInterval.mem_def, Pi.le_def,
    Finset.mem_univ, and_true]
  refine ⟨fun ⟨⟨hlx, hux⟩, ⟨hly, huy⟩, hc⟩ ↦ ?_,
    fun ⟨⟨hx0, hx16⟩, ⟨hy0, hy20⟩, ⟨hy1, hy10⟩, heq⟩ ↦ ?_⟩
  · exact ⟨⟨hlx 0, hux 0⟩, ⟨by simpa using hly 0, by simpa using huy 0⟩,
      ⟨by simpa using hly 1, by simpa using huy 1⟩, by linarith [(hc 0).1, (hc 0).2]⟩
  · exact ⟨⟨fun i ↦ by rw [Subsingleton.elim i 0]; exact hx0,
        fun i ↦ by rw [Subsingleton.elim i 0]; exact hx16⟩,
      ⟨fun j ↦ by fin_cases j <;> simp [hy0, hy1],
       fun j ↦ by fin_cases j <;> simp [hy20, hy10]⟩,
      fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Five-item property map for Scenario 1: `(4,-8),(3,2),(7,-3),(14,8),(19,-8)`. -/
def scenario1BinaryPropMap : Fin 5 → Fin 2 → ℝ
  | 0 => fun j ↦ if j = 0 then 4 else -8 | 1 => fun j ↦ if j = 0 then 3 else 2
  | 2 => fun j ↦ if j = 0 then 7 else -3 | 3 => fun j ↦ if j = 0 then 14 else 8
  | 4 => fun j ↦ if j = 0 then 19 else -8
theorem scenario1BinaryPropMap_def (u : Fin 5) (j : Fin 2) :
    scenario1BinaryPropMap u j = match u with
      | 0 => if j = 0 then 4 else -8 | 1 => if j = 0 then 3 else 2
      | 2 => if j = 0 then 7 else -3 | 3 => if j = 0 then 14 else 8
      | 4 => if j = 0 then 19 else -8 := by fin_cases u <;> rfl

/-- Discrete five-item catalog problem underlying the Scenario 1 binary model. -/
noncomputable def scenario1BinaryDiscrete :
    DiscreteCatalogProblem (Fin 1) (Fin 2) (Fin 1) (Fin 5) :=
  mkBinaryCatalogProb scenario1BinaryPropMap
theorem scenario1BinaryDiscrete_def : scenario1BinaryDiscrete =
    { boxX := ⟨⟨fun _ ↦ 0, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
      boxY := ⟨⟨fun j ↦ if j = 0 then 0 else -10, fun j ↦ if j = 0 then 20 else 10⟩,
        fun j ↦ by fin_cases j <;> norm_num⟩
      obj := fun _ y ↦ (y 0) ^ 3, constr := fun x y _ ↦ 2 * y 0 - (x 0 - (y 1) ^ 2)
      cLo := fun _ ↦ 0, cHi := fun _ ↦ 0, items := Finset.univ
      propMap := scenario1BinaryPropMap } := by rfl
@[simp] theorem scenario1BinaryDiscrete_obj (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario1BinaryDiscrete.obj x y = (y 0) ^ 3 := by rfl
@[simp] theorem scenario1BinaryDiscrete_constr (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) (k : Fin 1) :
    scenario1BinaryDiscrete.constr x y k = 2 * y 0 - (x 0 - (y 1) ^ 2) := by rfl
@[simp] theorem scenario1BinaryDiscrete_cLo (k : Fin 1) : scenario1BinaryDiscrete.cLo k = 0 := by
  rfl
@[simp] theorem scenario1BinaryDiscrete_cHi (k : Fin 1) : scenario1BinaryDiscrete.cHi k = 0 := by
  rfl
@[simp] theorem scenario1BinaryDiscrete_items : scenario1BinaryDiscrete.items = Finset.univ := by
  rfl
@[simp] theorem scenario1BinaryDiscrete_propMap :
    scenario1BinaryDiscrete.propMap = scenario1BinaryPropMap := by rfl
/-- Explicit coordinate linear combinations for the Scenario 1 binary variable model (Eq. 6). -/
theorem scenario1Binary_linear_eq (b : Fin 5 → ℝ) :
    (∑ u : Fin 5, b u • scenario1BinaryPropMap u) 0 =
        4 * b 0 + 3 * b 1 + 7 * b 2 + 14 * b 3 + 19 * b 4 ∧
      (∑ u : Fin 5, b u • scenario1BinaryPropMap u) 1 =
        -8 * b 0 + 2 * b 1 - 3 * b 2 + 8 * b 3 - 8 * b 4 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five,
    scenario1BinaryPropMap_def, eq_false (by decide : (1 : Fin 2) ≠ 0), ite_true, ite_false]
  exact ⟨by ring, by ring⟩

private lemma scenario1Binary_isDiscreteFeasible_iff {x : Fin 1 → ℝ} {u : Fin 5} :
    scenario1BinaryDiscrete.IsDiscreteFeasible x u ↔ x = (fun _ ↦ 10) ∧ u = 1 := by
  change (mkBinaryCatalogProb scenario1BinaryPropMap).IsDiscreteFeasible x u ↔ _
  rw [mkBinaryCatalogProb_isDiscreteFeasible_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · fin_cases u <;> simp [scenario1BinaryPropMap_def] at h <;> norm_num at h <;> try linarith
    exact ⟨funext fun i ↦ by rw [Subsingleton.elim i 0]; linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp [scenario1BinaryPropMap_def]; norm_num

/-- Unique binary feasibility of Scenario 1: `x = 10`, `y = (3, 2)`, `b = Pi.single 1 1`. -/
theorem scenario1Binary_isBinaryFeasible_iff {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} {b : Fin 5 → ℝ} :
    scenario1BinaryDiscrete.IsBinaryFeasible x y b ↔
      x = (fun _ ↦ 10) ∧ y = (fun j ↦ if j = 0 then 3 else 2) ∧ b = Pi.single 1 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u₀, _, hb, hd, hy⟩ := scenario1BinaryDiscrete.isBinaryFeasible_eq_piSingle h
    rcases scenario1Binary_isDiscreteFeasible_iff.1 hd with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_, hb⟩; rw [← hy]; ext j; fin_cases j <;> simp [scenario1BinaryPropMap_def]
  · rintro ⟨rfl, rfl, rfl⟩
    refine scenario1BinaryDiscrete.isBinaryFeasible_piSingle_iff.2
      ⟨scenario1Binary_isDiscreteFeasible_iff.2 ⟨rfl, rfl⟩, ?_⟩
    ext j; fin_cases j <;> simp [scenario1BinaryPropMap_def]

/-- Unique binary global optimality for Scenario 1 with optimal objective value `27`. -/
theorem scenario1Binary_isBinaryGlobalMin :
    (∀ x y b, scenario1BinaryDiscrete.IsBinaryGlobalMin x y b ↔
      x = (fun _ ↦ 10) ∧ y = (fun j ↦ if j = 0 then 3 else 2) ∧ b = Pi.single 1 1) ∧
    scenario1BinaryDiscrete.obj (fun _ ↦ 10) (fun j ↦ if j = 0 then 3 else 2) = 27 := by
  refine ⟨fun x y b ↦ ?_, by simp; norm_num⟩
  rw [DiscreteCatalogProblem.isBinaryGlobalMin_iff, scenario1Binary_isBinaryFeasible_iff]
  refine ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hx, hy, hb⟩ ↦ ⟨⟨hx, hy, hb⟩, fun x' y' b' h' ↦ ?_⟩⟩
  rcases scenario1Binary_isBinaryFeasible_iff.1 h' with ⟨rfl, rfl, rfl⟩; rw [hx, hy]

/-- Epigraph global optimality of `(10, (3, 2), 27)` for Scenario 1 (`Vanaret.tex:682` fn. 2). -/
theorem scenario1Binary_epigraphGlobalMin :
    scenario1BinaryDiscrete.toMixedProblem.IsEpigraphGlobalMin
      (fun _ ↦ 10) (fun j ↦ if j = 0 then 3 else 2) 27 := by
  rw [MixedCategoricalProblem.isEpigraphGlobalMin_iff_isGlobalMin]
  have hpm : scenario1BinaryDiscrete.propMap 1 = fun j ↦ if j = 0 then 3 else 2 := by
    ext j; fin_cases j <;> simp [scenario1BinaryPropMap_def]
  rw [← hpm]
  refine ⟨(scenario1BinaryDiscrete.isDiscreteGlobalMin_iff_isGlobalMin.1 ?_).2,
    by simp [scenario1BinaryPropMap_def]; norm_num⟩
  rw [DiscreteCatalogProblem.isDiscreteGlobalMin_iff]
  refine ⟨scenario1Binary_isDiscreteFeasible_iff.2 ⟨rfl, rfl⟩, fun x' u' h' ↦ ?_⟩
  rcases scenario1Binary_isDiscreteFeasible_iff.1 h' with ⟨rfl, rfl⟩; exact le_rfl

/-- Six-item property map for Scenario 2: `(4,-8),(3,2),(7,-3),(14,8),(19,-8),(1,-1)`. -/
def scenario2BinaryPropMap : Fin 6 → Fin 2 → ℝ
  | 0 => fun j ↦ if j = 0 then 4 else -8 | 1 => fun j ↦ if j = 0 then 3 else 2
  | 2 => fun j ↦ if j = 0 then 7 else -3 | 3 => fun j ↦ if j = 0 then 14 else 8
  | 4 => fun j ↦ if j = 0 then 19 else -8 | 5 => fun j ↦ if j = 0 then 1 else -1
theorem scenario2BinaryPropMap_def (u : Fin 6) (j : Fin 2) :
    scenario2BinaryPropMap u j = match u with
      | 0 => if j = 0 then 4 else -8 | 1 => if j = 0 then 3 else 2
      | 2 => if j = 0 then 7 else -3 | 3 => if j = 0 then 14 else 8
      | 4 => if j = 0 then 19 else -8 | 5 => if j = 0 then 1 else -1 := by fin_cases u <;> rfl

/-- Discrete six-item catalog problem underlying the Scenario 2 binary model. -/
noncomputable def scenario2BinaryDiscrete :
    DiscreteCatalogProblem (Fin 1) (Fin 2) (Fin 1) (Fin 6) :=
  mkBinaryCatalogProb scenario2BinaryPropMap
theorem scenario2BinaryDiscrete_def : scenario2BinaryDiscrete =
    { boxX := ⟨⟨fun _ ↦ 0, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
      boxY := ⟨⟨fun j ↦ if j = 0 then 0 else -10, fun j ↦ if j = 0 then 20 else 10⟩,
        fun j ↦ by fin_cases j <;> norm_num⟩
      obj := fun _ y ↦ (y 0) ^ 3, constr := fun x y _ ↦ 2 * y 0 - (x 0 - (y 1) ^ 2)
      cLo := fun _ ↦ 0, cHi := fun _ ↦ 0, items := Finset.univ
      propMap := scenario2BinaryPropMap } := by rfl
@[simp] theorem scenario2BinaryDiscrete_obj (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    scenario2BinaryDiscrete.obj x y = (y 0) ^ 3 := by rfl
@[simp] theorem scenario2BinaryDiscrete_constr (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) (k : Fin 1) :
    scenario2BinaryDiscrete.constr x y k = 2 * y 0 - (x 0 - (y 1) ^ 2) := by rfl
@[simp] theorem scenario2BinaryDiscrete_cLo (k : Fin 1) : scenario2BinaryDiscrete.cLo k = 0 := by
  rfl
@[simp] theorem scenario2BinaryDiscrete_cHi (k : Fin 1) : scenario2BinaryDiscrete.cHi k = 0 := by
  rfl
@[simp] theorem scenario2BinaryDiscrete_items : scenario2BinaryDiscrete.items = Finset.univ := by
  rfl
@[simp] theorem scenario2BinaryDiscrete_propMap :
    scenario2BinaryDiscrete.propMap = scenario2BinaryPropMap := by rfl
/-- Explicit coordinate linear combinations for the Scenario 2 binary variable model (Eq. 7). -/
theorem scenario2Binary_linear_eq (b : Fin 6 → ℝ) :
    (∑ u : Fin 6, b u • scenario2BinaryPropMap u) 0 =
        4 * b 0 + 3 * b 1 + 7 * b 2 + 14 * b 3 + 19 * b 4 + b 5 ∧
      (∑ u : Fin 6, b u • scenario2BinaryPropMap u) 1 =
        -8 * b 0 + 2 * b 1 - 3 * b 2 + 8 * b 3 - 8 * b 4 - b 5 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six,
    scenario2BinaryPropMap_def, eq_false (by decide : (1 : Fin 2) ≠ 0), ite_true, ite_false]
  exact ⟨by ring, by ring⟩

private lemma scenario2Binary_isDiscreteFeasible_iff {x : Fin 1 → ℝ} {u : Fin 6} :
    scenario2BinaryDiscrete.IsDiscreteFeasible x u ↔
      (x = (fun _ ↦ 10) ∧ u = 1) ∨ (x = (fun _ ↦ 3) ∧ u = 5) := by
  change (mkBinaryCatalogProb scenario2BinaryPropMap).IsDiscreteFeasible x u ↔ _
  rw [mkBinaryCatalogProb_isDiscreteFeasible_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · fin_cases u <;> simp [scenario2BinaryPropMap_def] at h <;> norm_num at h <;> try linarith
    · exact Or.inl ⟨funext fun i ↦ by rw [Subsingleton.elim i 0]; linarith, rfl⟩
    · exact Or.inr ⟨funext fun i ↦ by rw [Subsingleton.elim i 0]; linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> · simp [scenario2BinaryPropMap_def]; norm_num

/-- Two binary feasible points in Scenario 2: item 2 (`x = 10`, `27`) and item 6 (`x = 3`, `1`). -/
theorem scenario2Binary_isBinaryFeasible_iff {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} {b : Fin 6 → ℝ} :
    scenario2BinaryDiscrete.IsBinaryFeasible x y b ↔
      (x = (fun _ ↦ 10) ∧ y = (fun j ↦ if j = 0 then 3 else 2) ∧ b = Pi.single 1 1) ∨
      (x = (fun _ ↦ 3) ∧ y = (fun j ↦ if j = 0 then 1 else -1) ∧ b = Pi.single 5 1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u₀, _, hb, hd, hy⟩ := scenario2BinaryDiscrete.isBinaryFeasible_eq_piSingle h
    rcases scenario2Binary_isDiscreteFeasible_iff.1 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨rfl, ?_, hb⟩
      rw [← hy]; ext j; fin_cases j <;> simp [scenario2BinaryPropMap_def]
    · refine Or.inr ⟨rfl, ?_, hb⟩
      rw [← hy]; ext j; fin_cases j <;> simp [scenario2BinaryPropMap_def]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · refine scenario2BinaryDiscrete.isBinaryFeasible_piSingle_iff.2
        ⟨scenario2Binary_isDiscreteFeasible_iff.2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
      ext j; fin_cases j <;> simp [scenario2BinaryPropMap_def]
    · refine scenario2BinaryDiscrete.isBinaryFeasible_piSingle_iff.2
        ⟨scenario2Binary_isDiscreteFeasible_iff.2 (Or.inr ⟨rfl, rfl⟩), ?_⟩
      ext j; fin_cases j <;> simp [scenario2BinaryPropMap_def]

/-- Objective values at the two feasible solutions of Scenario 2 (`27` and `1`). -/
theorem scenario2Binary_feasible_objs :
    scenario2BinaryDiscrete.obj (fun _ ↦ 10) (fun j ↦ if j = 0 then 3 else 2) = 27 ∧
      scenario2BinaryDiscrete.obj (fun _ ↦ 3) (fun j ↦ if j = 0 then 1 else -1) = 1 := by
  simp; norm_num

/-- Unique binary global minimum in Scenario 2: item 6 (`b = Pi.single 5 1`, `x = 3`, obj `1`). -/
theorem scenario2Binary_isGlobalMin :
    (∀ x y b, scenario2BinaryDiscrete.IsBinaryGlobalMin x y b ↔
      x = (fun _ ↦ 3) ∧ y = (fun j ↦ if j = 0 then 1 else -1) ∧ b = Pi.single 5 1) ∧
    scenario2BinaryDiscrete.obj (fun _ ↦ 3) (fun j ↦ if j = 0 then 1 else -1) = 1 := by
  refine ⟨fun x y b ↦ ?_, by simp⟩
  rw [DiscreteCatalogProblem.isBinaryGlobalMin_iff, scenario2Binary_isBinaryFeasible_iff]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, fun ⟨hx, hy, hb⟩ ↦ ⟨Or.inr ⟨hx, hy, hb⟩, fun x' y' b' h' ↦ ?_⟩⟩
  · rcases hfeas with ⟨rfl, rfl, rfl⟩ | h2
    · have hle := hmin (fun _ ↦ 3) (fun j ↦ if j = 0 then 1 else -1) (Pi.single 5 1)
        (scenario2Binary_isBinaryFeasible_iff.2 (Or.inr ⟨rfl, rfl, rfl⟩))
      simp only [scenario2BinaryDiscrete_obj] at hle; norm_num at hle
    · exact h2
  · rw [hx, hy]
    rcases scenario2Binary_isBinaryFeasible_iff.1 h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · simp only [scenario2BinaryDiscrete_obj]; norm_num

end Papers.arxiv_2104_03652
