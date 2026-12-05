module
/- Source paper attribution (adapted work): "A simplified proof of the Johansson-Molloy
   Theorem using the Rosenfeld counting method" by Anders Martinsson (2021),
   https://arxiv.org/abs/2111.06214.
   Copyright (c) 2021 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2111_06214.JohanssonMolloy

/-!
# Concrete Producers, Chromatic Comparisons, and Joint Non-Vacuity Witnesses

This module provides:
1. The fundamental comparison `chromaticNumber_le_listChromaticNumber` (`χ(G) ≤ χ_ℓ(G)` from
   `main.tex:129-130`).
2. Unconditional concrete producers for `IsProperListColoring` and `IsChoosable`, together with
   exact chromatic and list-chromatic evaluations `χ(C₅) = χ_ℓ(C₅) = 3`, on the odd cycle
   `SimpleGraph.cycleGraph 5` (`C₅`: triangle-free, non-bipartite, `Δ = 2`).
3. Concrete degree and triangle-freeness verifications on the complete bipartite graphs
   `SimpleGraph.completeEquipartiteGraph 2 m` (`K_{m,m}`) and on the non-bipartite triangle-free
   family `cycleDisjointUnionBipartite m` (`C₅ ⊔ K_{m,m}`).
4. End-to-end joint non-vacuity witness theorems instantiating all hypotheses and conclusions of
   Claim 1.2 (`claim_counting_growth`), Theorem 1.1 (`johansson_molloy_colorable`), list-chromatic
   Johansson-Molloy (`johansson_molloy_isChoosable`), WHP available-color concentration
   (`johansson_molloy_whp_availableColors`), Remark 1 (`johansson_molloy_loglog_error`), and the
   uniform all-`Δ` bound (`johansson_molloy_explicit_all_delta`) simultaneously on concrete
   non-bipartite triangle-free graphs of exact maximum degree `Δ`.
-/

public section

namespace Papers.arxiv_2111_06214

open Finset SimpleGraph

universe u

/-! ### Concrete Witnesses on the `5`-Cycle `C₅ = cycleGraph 5` -/

/-- The `5`-cycle `C₅` is triangle-free (`CliqueFree 3`). -/
theorem cycleGraph_five_cliqueFree_three : (cycleGraph 5).CliqueFree 3 := by
  have hno : ∀ a b c : Fin 5,
      (cycleGraph 5).Adj a b → (cycleGraph 5).Adj a c → ¬ (cycleGraph 5).Adj b c := by
    decide
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  exact hno a b c hab hac hbc

/-- The `5`-cycle `C₅` is `2`-regular and therefore has maximum degree `2`. -/
theorem cycleGraph_five_maxDegree : (cycleGraph 5).maxDegree = 2 := by
  apply le_antisymm
  · exact maxDegree_le_of_forall_degree_le (cycleGraph 5) 2
      (fun v ↦ (cycleGraph_degree_three_le (n := 2) (v := v)).le)
  · have h0 : (cycleGraph 5).degree 0 = 2 :=
      cycleGraph_degree_three_le (n := 2) (v := 0)
    rw [← h0]
    exact degree_le_maxDegree (cycleGraph 5) 0

/-- The odd cycle `C₅` is not `2`-colorable (not bipartite). -/
theorem cycleGraph_five_not_colorable_two : ¬ (cycleGraph 5).Colorable 2 := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide : (cycleGraph 5).Adj 0 1)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : (cycleGraph 5).Adj 1 2)
  have h23 : c 2 ≠ c 3 := c.valid (by decide : (cycleGraph 5).Adj 2 3)
  have h34 : c 3 ≠ c 4 := c.valid (by decide : (cycleGraph 5).Adj 3 4)
  have h40 : c 4 ≠ c 0 := c.valid (by decide : (cycleGraph 5).Adj 4 0)
  rw [ne_eq, Fin.ext_iff] at h01 h12 h23 h34 h40
  have b0 := (c 0).isLt
  have b1 := (c 1).isLt
  have b2 := (c 2).isLt
  have b3 := (c 3).isLt
  have b4 := (c 4).isLt
  omega

/-- The odd cycle `C₅` is not `2`-choosable. -/
theorem not_isChoosable_cycleGraph_five_two : ¬ IsChoosable (cycleGraph 5) 2 :=
  fun h ↦ cycleGraph_five_not_colorable_two h.colorable

/-- Explicit proper `3`-coloring `(0, 1, 0, 1, 2)` of the `5`-cycle `C₅`. -/
def c5ExplicitColoring : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 2

/-- Concrete unconditional producer for `IsProperListColoring` on `cycleGraph 5`. -/
theorem isProperListColoring_c5ExplicitColoring :
    IsProperListColoring (cycleGraph 5) (fun _ ↦ (Finset.univ : Finset (Fin 3)))
      c5ExplicitColoring := by
  refine ⟨fun _ ↦ Finset.mem_univ _, ?_⟩
  decide

/-- Concrete unconditional producer for `IsChoosable` on `cycleGraph 5`: `C₅` is `3`-choosable. -/
theorem isChoosable_cycleGraph_five : IsChoosable (cycleGraph 5) 3 :=
  isChoosable_maxDegree_succ cycleGraph_five_maxDegree.le

/-- The chromatic number of `C₅` is `3`. -/
theorem chromaticNumber_cycleGraph_five : (cycleGraph 5).chromaticNumber = 3 := by
  have hcol3 : (cycleGraph 5).Colorable 3 := isChoosable_cycleGraph_five.colorable
  have hchar : (cycleGraph 5).chromaticNumber = (2 : ℕ) + 1 :=
    chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hcol3, cycleGraph_five_not_colorable_two⟩
  exact hchar

/-- The list chromatic number of `C₅` is `3`. -/
theorem listChromaticNumber_cycleGraph_five : listChromaticNumber (cycleGraph 5) = 3 := by
  apply le_antisymm
  · exact isChoosable_cycleGraph_five.listChromaticNumber_le
  · rw [← chromaticNumber_cycleGraph_five]
    exact chromaticNumber_le_listChromaticNumber (cycleGraph 5)

/-- Concrete instantiation of the Rosenfeld expectation identity (`main.tex:149`) on `C₅` at
vertex `0` with `3` colors, together with non-emptiness of `𝒞(C₅ - 0)`. -/
theorem expect_card_availableColors_cycleGraph_five :
    (properColorings (deleteVertex (cycleGraph 5) 0) 3).Nonempty ∧
      uniformExpect (properColorings (deleteVertex (cycleGraph 5) 0) 3)
          (fun c ↦ (#(availableColors (cycleGraph 5) c 0) : ℝ)) =
        (#(properColorings (cycleGraph 5) 3) : ℝ) /
          (#(properColorings (deleteVertex (cycleGraph 5) 0) 3) : ℝ) := by
  have hc3 : (deleteVertex (cycleGraph 5) 0).Coloring (Fin 3) :=
    Coloring.mk (fun x ↦ c5ExplicitColoring x.1) (fun {_ _} huv ↦
      isProperListColoring_c5ExplicitColoring.2 huv)
  have hne : (properColorings (deleteVertex (cycleGraph 5) 0) 3).Nonempty :=
    ⟨hc3, mem_properColorings _ _ _⟩
  have hrat := expect_card_availableColors_eq_ratio (cycleGraph 5) 0 3
  exact ⟨hne, hrat.1.trans hrat.2⟩

/-- Concrete ground witness for the uniform all-`Δ` Johansson-Molloy theorem on `C₅` (`Δ = 2`). -/
theorem johansson_molloy_explicit_cycleGraph_five :
    (cycleGraph 5).CliqueFree 3 ∧
      ¬ (cycleGraph 5).Colorable 2 ∧
      (cycleGraph 5).maxDegree = 2 ∧
      IsChoosable (cycleGraph 5) ⌈explicitJMConstant * (2 : ℝ) / Real.log (2 : ℝ)⌉₊ ∧
      listChromaticNumber (cycleGraph 5) ≤ ⌈explicitJMConstant * (2 : ℝ) / Real.log (2 : ℝ)⌉₊ ∧
      (cycleGraph 5).chromaticNumber ≤ ⌈explicitJMConstant * (2 : ℝ) / Real.log (2 : ℝ)⌉₊ := by
  have hjm := johansson_molloy_explicit_all_delta cycleGraph_five_cliqueFree_three
    (le_refl 2) cycleGraph_five_maxDegree.le
  exact ⟨cycleGraph_five_cliqueFree_three, cycleGraph_five_not_colorable_two,
    cycleGraph_five_maxDegree, hjm.1, hjm.2.1, hjm.2.2.2⟩

/-! ### Complete Bipartite Graphs `K_{m,m}` and Non-Bipartite Family `C₅ ⊔ K_{m,m}` -/

/-- Every complete bipartite graph `K_{m,m} = completeEquipartiteGraph 2 m` is triangle-free. -/
theorem completeEquipartiteGraph_two_cliqueFree_three (m : ℕ) :
    (completeEquipartiteGraph 2 m).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  rw [completeEquipartiteGraph_adj, ne_eq, Fin.ext_iff] at hab hac hbc
  have ha := a.1.isLt
  have hb := b.1.isLt
  have hc := c.1.isLt
  omega

/-- For `m > 0`, `K_{m,m} = completeEquipartiteGraph 2 m` is `m`-regular and has exact maximum
degree `m`. -/
theorem completeEquipartiteGraph_two_maxDegree {m : ℕ} (hm : 0 < m) :
    (completeEquipartiteGraph 2 m).maxDegree = m := by
  have hdeg : ∀ v : Fin 2 × Fin m, (completeEquipartiteGraph 2 m).degree v = m := by
    intro v
    rw [degree_completeEquipartiteGraph v]
    simp
  apply le_antisymm
  · exact maxDegree_le_of_forall_degree_le _ m (fun v ↦ (hdeg v).le)
  · let v₀ : Fin 2 × Fin m := (0, ⟨0, hm⟩)
    exact (hdeg v₀).symm.le.trans (degree_le_maxDegree (completeEquipartiteGraph 2 m) v₀)

/-- Concrete unconditional producer for `IsProperListColoring` on `K_{m,m}`. -/
theorem isProperListColoring_completeEquipartiteGraph_two (m : ℕ) :
    IsProperListColoring (completeEquipartiteGraph 2 m)
      (fun _ ↦ (Finset.univ : Finset (Fin 2))) Prod.fst :=
  ⟨fun _ ↦ Finset.mem_univ _, fun {_ _} huv ↦ huv⟩

/-- Disjoint sum of two triangle-free graphs is triangle-free. -/
theorem cliqueFree_three_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) : (G ⊕g H).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  cases a with
  | inl a' =>
    cases b with
    | inl b' =>
      cases c with
      | inl c' =>
        simp only [sum_adj_inl] at hab hac hbc
        exact hG {a', b', c'} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
      | inr c' => exact not_adj_sum_inl_inr a' c' hac
    | inr b' => exact not_adj_sum_inl_inr a' b' hab
  | inr a' =>
    cases b with
    | inl b' => exact not_adj_sum_inl_inr b' a' hab.symm
    | inr b' =>
      cases c with
      | inl c' => exact not_adj_sum_inl_inr c' a' hac.symm
      | inr c' =>
        simp only [sum_adj_inr] at hab hac hbc
        exact hH {a', b', c'} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- Concrete non-bipartite triangle-free graph `C₅ ⊔ K_{m,m}` on `Fin 5 ⊕ (Fin 2 × Fin m)`.
For every `m ≥ 2`, it is triangle-free, not `2`-colorable (contains `C₅`), and has exact maximum
degree `m`. -/
def cycleDisjointUnionBipartite (m : ℕ) : SimpleGraph (Fin 5 ⊕ (Fin 2 × Fin m)) where
  Adj x y := (cycleGraph 5 ⊕g completeEquipartiteGraph 2 m).Adj x y
  symm := (cycleGraph 5 ⊕g completeEquipartiteGraph 2 m).symm
  loopless := (cycleGraph 5 ⊕g completeEquipartiteGraph 2 m).loopless

lemma cycleDisjointUnionBipartite_eq_sum (m : ℕ) :
    cycleDisjointUnionBipartite m = cycleGraph 5 ⊕g completeEquipartiteGraph 2 m := by
  unfold cycleDisjointUnionBipartite
  rfl

/-- Decidable adjacency on `cycleDisjointUnionBipartite m`. -/
scoped instance instDecidableAdjCycleDisjointUnionBipartite (m : ℕ) :
    DecidableRel (cycleDisjointUnionBipartite m).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable ((cycleGraph 5).Adj u v))
  | Sum.inr u, Sum.inr v =>
      inferInstanceAs (Decidable ((completeEquipartiteGraph 2 m).Adj u v))
  | Sum.inl _, Sum.inr _ => isFalse (by simp [cycleDisjointUnionBipartite])
  | Sum.inr _, Sum.inl _ => isFalse (by simp [cycleDisjointUnionBipartite])

theorem cycleDisjointUnionBipartite_cliqueFree_three (m : ℕ) :
    (cycleDisjointUnionBipartite m).CliqueFree 3 := by
  rw [cycleDisjointUnionBipartite_eq_sum]
  exact cliqueFree_three_sum cycleGraph_five_cliqueFree_three
    (completeEquipartiteGraph_two_cliqueFree_three m)

theorem cycleDisjointUnionBipartite_not_colorable_two (m : ℕ) :
    ¬ (cycleDisjointUnionBipartite m).Colorable 2 := by
  rw [cycleDisjointUnionBipartite_eq_sum, colorable_sum]
  exact fun h ↦ cycleGraph_five_not_colorable_two h.1

theorem cycleDisjointUnionBipartite_degree_inl (m : ℕ) (u : Fin 5) :
    (cycleDisjointUnionBipartite m).degree (Sum.inl u) = 2 := by
  have hbij : #((cycleDisjointUnionBipartite m).neighborFinset (Sum.inl u)) =
      #((cycleGraph 5).neighborFinset u) := by
    refine Finset.card_bij (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_)
      (fun y hy ↦ ?_)
    · cases x with
      | inl v => exact v
      | inr w =>
        rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum] at hx
        exact False.elim (not_adj_sum_inl_inr u w hx)
    · cases x with
      | inl v =>
        rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum, sum_adj_inl] at hx
        exact (mem_neighborFinset _ _ _).mpr hx
      | inr w =>
        rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum] at hx
        exact False.elim (not_adj_sum_inl_inr u w hx)
    · cases x₁ with
      | inl v₁ =>
        cases x₂ with
        | inl v₂ => exact congrArg Sum.inl hEq
        | inr w₂ =>
          rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum] at hx₂
          exact False.elim (not_adj_sum_inl_inr u w₂ hx₂)
      | inr w₁ =>
        rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum] at hx₁
        exact False.elim (not_adj_sum_inl_inr u w₁ hx₁)
    · refine ⟨Sum.inl y, ?_, rfl⟩
      rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum, sum_adj_inl]
      exact (mem_neighborFinset _ _ _).mp hy
  rw [← card_neighborFinset_eq_degree, hbij, card_neighborFinset_eq_degree]
  exact cycleGraph_degree_three_le (n := 2) (v := u)

theorem cycleDisjointUnionBipartite_degree_inr (m : ℕ) (w : Fin 2 × Fin m) :
    (cycleDisjointUnionBipartite m).degree (Sum.inr w) = m := by
  have hbij : #((cycleDisjointUnionBipartite m).neighborFinset (Sum.inr w)) =
      #((completeEquipartiteGraph 2 m).neighborFinset w) := by
    refine Finset.card_bij (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_)
      (fun y hy ↦ ?_)
    · cases x with
      | inl v =>
        rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum] at hx
        exact False.elim (not_adj_sum_inl_inr v w hx.symm)
      | inr z => exact z
    · cases x with
      | inl v =>
        rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum] at hx
        exact False.elim (not_adj_sum_inl_inr v w hx.symm)
      | inr z =>
        rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum, sum_adj_inr] at hx
        exact (mem_neighborFinset _ _ _).mpr hx
    · cases x₁ with
      | inl v₁ =>
        rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum] at hx₁
        exact False.elim (not_adj_sum_inl_inr v₁ w hx₁.symm)
      | inr z₁ =>
        cases x₂ with
        | inl v₂ =>
          rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum] at hx₂
          exact False.elim (not_adj_sum_inl_inr v₂ w hx₂.symm)
        | inr z₂ => exact congrArg Sum.inr hEq
    · refine ⟨Sum.inr y, ?_, rfl⟩
      rw [mem_neighborFinset, cycleDisjointUnionBipartite_eq_sum, sum_adj_inr]
      exact (mem_neighborFinset _ _ _).mp hy
  rw [← card_neighborFinset_eq_degree, hbij, card_neighborFinset_eq_degree,
    degree_completeEquipartiteGraph w]
  simp

/-- For every `m ≥ 2`, `cycleDisjointUnionBipartite m` (`C₅ ⊔ K_{m,m}`) has exact maximum
degree `m`. -/
theorem cycleDisjointUnionBipartite_maxDegree {m : ℕ} (hm : 2 ≤ m) :
    (cycleDisjointUnionBipartite m).maxDegree = m := by
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro x
    cases x with
    | inl u =>
      rw [cycleDisjointUnionBipartite_degree_inl]
      exact hm
    | inr w =>
      rw [cycleDisjointUnionBipartite_degree_inr]
  · let w₀ : Fin 2 × Fin m := (0, ⟨0, by omega⟩)
    exact (cycleDisjointUnionBipartite_degree_inr m w₀).symm.le.trans
      (degree_le_maxDegree (cycleDisjointUnionBipartite m) (Sum.inr w₀))

/-! ### End-to-End Joint Non-Vacuity Witnesses for Main Theorems -/

/-- **End-to-End Joint Non-Vacuity Witness on `K_{m,m}`**: for every `ε > 0` and every
`Δ ≥ deltaZero ε`, the concrete complete bipartite graph `K_{Δ,Δ}` simultaneously satisfies
`CliqueFree 3`, exact `maxDegree = Δ ≥ 3`, Claim 1.2 (`claim_counting_growth`), Theorem 1.1
(`johansson_molloy_colorable`), list choosability (`johansson_molloy_isChoosable`), and WHP
available-color concentration (`johansson_molloy_whp_availableColors`). -/
theorem johansson_molloy_bipartite_joint_witness {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ_lo : deltaZero ε ≤ Δ) :
    let G := completeEquipartiteGraph 2 Δ
    G.CliqueFree 3 ∧
      G.maxDegree = Δ ∧
      3 ≤ Δ ∧
      (defaultGrowthFactor Δ) ^ Fintype.card (Fin 2 × Fin Δ) ≤
        (#(properColorings G (numColors ε Δ)) : ℝ) ∧
      (∀ v : Fin 2 × Fin Δ,
        defaultGrowthFactor Δ ≤
          (#(properColorings G (numColors ε Δ)) : ℝ) /
            (#(properColorings (deleteVertex G v) (numColors ε Δ)) : ℝ)) ∧
      IsChoosable G ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ ∧
      G.Colorable ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ ∧
      (∀ v : Fin 2 × Fin Δ,
        uniformProb (properColorings (deleteVertex G v) (numColors ε Δ))
            (fun c ↦ (#(availableColors G c v) : ℝ) ≤ (Real.log (Δ : ℝ)) ^ 3) ≤
          (4 / ε + 2) / Real.sqrt (Real.log (Δ : ℝ))) := by
  intro G
  have hΔ3 : 3 ≤ Δ := (three_le_deltaZero ε).trans hΔ_lo
  have hcf : G.CliqueFree 3 := completeEquipartiteGraph_two_cliqueFree_three Δ
  have hmax : G.maxDegree = Δ := completeEquipartiteGraph_two_maxDegree (by omega)
  have hclaim := claim_counting_growth hcf hε hΔ_lo hmax.le
  have hchoos := johansson_molloy_isChoosable hcf hε hΔ_lo hmax.le
  refine ⟨hcf, hmax, hΔ3, hclaim.1, hclaim.2, hchoos, hchoos.colorable, ?_⟩
  intro v
  exact johansson_molloy_whp_availableColors hcf v hε hΔ_lo hmax.le

/-- **End-to-End Non-Bipartite Joint Non-Vacuity Witness (`C₅ ⊔ K_{Δ,Δ}`)**: for every `ε > 0`
and every `Δ ≥ deltaZero ε`, the concrete graph `cycleDisjointUnionBipartite Δ` simultaneously
satisfies:
* `CliqueFree 3` (triangle-free),
* `¬ Colorable 2` (genuinely non-bipartite, `χ ≥ 3`),
* `maxDegree = Δ ≥ 3` (attains exact maximum degree `Δ`),
* Claim 1.2 (`claim_counting_growth`: exponential global count and per-vertex ratio `≥ (ln Δ)²`),
* list-chromatic Johansson-Molloy (`IsChoosable` with `⌈(1 + ε) * Δ / ln Δ⌉₊` colors),
* Theorem 1.1 (`Colorable` with `⌈(1 + ε) * Δ / ln Δ⌉₊` colors), and
* quantitative WHP available-color concentration (`johansson_molloy_whp_availableColors`). -/
theorem johansson_molloy_nonbipartite_joint_witness {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ_lo : deltaZero ε ≤ Δ) :
    let G := cycleDisjointUnionBipartite Δ
    G.CliqueFree 3 ∧
      ¬ G.Colorable 2 ∧
      G.maxDegree = Δ ∧
      3 ≤ Δ ∧
      (defaultGrowthFactor Δ) ^ Fintype.card (Fin 5 ⊕ (Fin 2 × Fin Δ)) ≤
        (#(properColorings G (numColors ε Δ)) : ℝ) ∧
      (∀ v : Fin 5 ⊕ (Fin 2 × Fin Δ),
        defaultGrowthFactor Δ ≤
          (#(properColorings G (numColors ε Δ)) : ℝ) /
            (#(properColorings (deleteVertex G v) (numColors ε Δ)) : ℝ)) ∧
      IsChoosable G ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ ∧
      G.Colorable ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ ∧
      (∀ v : Fin 5 ⊕ (Fin 2 × Fin Δ),
        uniformProb (properColorings (deleteVertex G v) (numColors ε Δ))
            (fun c ↦ (#(availableColors G c v) : ℝ) ≤ (Real.log (Δ : ℝ)) ^ 3) ≤
          (4 / ε + 2) / Real.sqrt (Real.log (Δ : ℝ))) := by
  intro G
  have hΔ3 : 3 ≤ Δ := (three_le_deltaZero ε).trans hΔ_lo
  have hcf : G.CliqueFree 3 := cycleDisjointUnionBipartite_cliqueFree_three Δ
  have hnot2 : ¬ G.Colorable 2 := cycleDisjointUnionBipartite_not_colorable_two Δ
  have hmax : G.maxDegree = Δ := cycleDisjointUnionBipartite_maxDegree (by omega)
  have hclaim := claim_counting_growth hcf hε hΔ_lo hmax.le
  have hchoos := johansson_molloy_isChoosable hcf hε hΔ_lo hmax.le
  refine ⟨hcf, hnot2, hmax, hΔ3, hclaim.1, hclaim.2, hchoos, hchoos.colorable, ?_⟩
  intro v
  exact johansson_molloy_whp_availableColors hcf v hε hΔ_lo hmax.le

/-- Concrete ground specialization of `johansson_molloy_nonbipartite_joint_witness` at `ε = 1`
and `Δ = deltaZero 1` (zero free parameters). -/
theorem johansson_molloy_ground_witness :
    let Δ := deltaZero 1
    let G := cycleDisjointUnionBipartite Δ
    G.CliqueFree 3 ∧
      ¬ G.Colorable 2 ∧
      G.maxDegree = Δ ∧
      IsChoosable G (numColors 1 Δ) ∧
      G.Colorable (numColors 1 Δ) ∧
      (defaultGrowthFactor Δ) ^ Fintype.card (Fin 5 ⊕ (Fin 2 × Fin Δ)) ≤
        (#(properColorings G (numColors 1 Δ)) : ℝ) := by
  intro Δ G
  obtain ⟨hcf, hnot2, hmax, _, hcnt, _, hchoos, hcol, _⟩ :=
    johansson_molloy_nonbipartite_joint_witness zero_lt_one (le_refl Δ)
  exact ⟨hcf, hnot2, hmax, hchoos, hcol, hcnt⟩

/-- Concrete ground non-vacuity witness for Remark 1 (`johansson_molloy_loglog_error`,
`main.tex:172`) on `cycleDisjointUnionBipartite deltaZeroLogLog`. -/
theorem johansson_molloy_loglog_ground_witness :
    let Δ := deltaZeroLogLog
    let G := cycleDisjointUnionBipartite Δ
    G.CliqueFree 3 ∧
      ¬ G.Colorable 2 ∧
      G.maxDegree = Δ ∧
      IsChoosable G (numColors (logLogEpsilon Δ) Δ) ∧
      G.Colorable (numColors (logLogEpsilon Δ) Δ) := by
  intro Δ G
  have hΔ2 : 2 ≤ Δ := by
    dsimp only [Δ]
    change 2 ≤ ⌈Real.exp (Real.exp 20)⌉₊
    have hgt : (2 : ℝ) ≤ Real.exp (Real.exp 20) := by
      linarith [Real.add_one_le_exp (20 : ℝ), Real.add_one_le_exp (Real.exp 20)]
    have hceil : (2 : ℝ) ≤ (⌈Real.exp (Real.exp 20)⌉₊ : ℝ) :=
      le_trans hgt (Nat.le_ceil _)
    exact_mod_cast hceil
  have hcf : G.CliqueFree 3 := cycleDisjointUnionBipartite_cliqueFree_three Δ
  have hnot2 : ¬ G.Colorable 2 := cycleDisjointUnionBipartite_not_colorable_two Δ
  have hmax : G.maxDegree = Δ := cycleDisjointUnionBipartite_maxDegree hΔ2
  have hll := johansson_molloy_loglog_error hcf (le_refl Δ) hmax.le
  exact ⟨hcf, hnot2, hmax, hll.1, hll.2⟩

end Papers.arxiv_2111_06214
