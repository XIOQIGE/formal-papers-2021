module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "Norm
   hypergraphs", arXiv:2101.00715, https://arxiv.org/abs/2101.00715. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2101_00715.GaloisSeparation

import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_00715.KollarRonyaiSzabo
import Papers.arxiv_2101_00715.TuranInterpolation

/-!
# Norm Hypergraphs and Asymptotic Turán Bounds under Factorial Thresholds

This module formalizes the norm-slice hypergraph construction and Section 2.1 extremal Turán
asymptotics from Cosmin Pohoata and Dmitriy Zakharov, *Norm hypergraphs* (`arXiv:2101.00715`),
proved in Lean under standard Lean axioms:

1. **Norm-slice `d`-partite hypergraphs over Galois field towers**:
   `normSliceEdges`, `normSliceEdges_def`, `mem_normSliceEdges_iff`, `normSliceHypergraph`,
   `normSliceHypergraph_def`, and `card_edges_normSliceHypergraph`.
2. **Multiplicative-unit pigeonhole lower bound**:
   `exists_units_card_normSliceHypergraph_ge`, selecting a unit `t ∈ Fpˣ` whose norm fiber
   contains at least `#ℱ / (|Fp| - 1)` hyperedges.
3. **`K^{(d)}_{s_1, …, s_d}`-freeness via Galois conjugates and Kollár–Rónyai–Szabó**:
   `not_embeds_completeMultipartite_normSliceHypergraph`, expanding the field norm over
   `Gal(Fq'/Fp)` (`Algebra.norm_eq_prod_automorphisms`), shifting by `Gal(Fq'/Fq)`, verifying
   columnwise distinctness via `IsPairwiseBasis` and `IsGaloisSeparated`, and applying
   `card_solutions_krs_rect_le_factorial`.
4. **Sharp `Θ`-asymptotics under `s_d ≥ ((d - 1) s_1 … s_{d - 1})! + 1`**:
   the prime-indexed construction `exists_normSlice_free_hypergraph_of_prime`, the two-sided
   asymptotic bound `singleTuranNumber_completeMultipartite_isTheta_of_factorial_bound`, and the
   concrete `3`-uniform witness `singleTuranNumber_tripartite_two_two_isTheta` (`d = 3`,
   `s = ![2, 2, 40321]`).

## Main declarations

- `Papers.arxiv_2101_00715.normSliceEdges`, `normSliceEdges_def`, `mem_normSliceEdges_iff`
- `Papers.arxiv_2101_00715.normSliceHypergraph`, `normSliceHypergraph_def`,
  `card_edges_normSliceHypergraph`
- `Papers.arxiv_2101_00715.exists_units_card_normSliceHypergraph_ge`
- `Papers.arxiv_2101_00715.not_embeds_completeMultipartite_normSliceHypergraph`
- `Papers.arxiv_2101_00715.exists_normSlice_free_hypergraph_of_prime`
- `Papers.arxiv_2101_00715.singleTuranNumber_completeMultipartite_isTheta_of_factorial_bound`
- `Papers.arxiv_2101_00715.singleTuranNumber_tripartite_two_two_isTheta`

## Source correspondence

- `main.tex`:
  - Section 2, Equation `(2)` (lines 112–116): `exists_normSlice_free_hypergraph_of_prime`,
    `singleTuranNumber_completeMultipartite_isTheta_of_factorial_bound`, and
    `singleTuranNumber_tripartite_two_two_isTheta`.
  - Section 2.1, Equation `(4)` (lines 181–187): `normSliceEdges`, `normSliceHypergraph`,
    and `exists_units_card_normSliceHypergraph_ge`.
  - Section 2.1, Equations `(5)`–`(8)` (lines 188–214):
    `not_embeds_completeMultipartite_normSliceHypergraph`.
-/

public section

open Finset Filter
open scoped Asymptotics

namespace Papers.arxiv_2101_00715

/-! ### 1. Norm-Slice Hypergraph Definitions and Basic API -/

/-- For a unit `t ∈ Fpˣ`, `normSliceEdges Fp α ℱ t` is the subset of tuples `x ∈ ℱ` satisfying
`Algebra.norm Fp (∑ j, x_j α_j) = t`. -/
noncomputable def normSliceEdges {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Field Fq] [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) (t : Fpˣ) : Finset (Fin d → Fq) :=
  let _ : DecidableEq Fp := Classical.typeDecidableEq Fp
  ℱ.filter fun x ↦
    Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (x j) * α j) = (t : Fp)

/-- Definitional unfolding of `normSliceEdges Fp α ℱ t`. -/
lemma normSliceEdges_def {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Field Fq] [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) (t : Fpˣ) :
    normSliceEdges Fp α ℱ t =
      let _ : DecidableEq Fp := Classical.typeDecidableEq Fp
      ℱ.filter fun x ↦
        Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (x j) * α j) = (t : Fp) := by
  rfl

/-- Membership characterization for `normSliceEdges Fp α ℱ t`. -/
@[simp, grind =]
lemma mem_normSliceEdges_iff {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Field Fq] [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    {α : Fin d → Fq'} {ℱ : Finset (Fin d → Fq)} {t : Fpˣ} {x : Fin d → Fq} :
    x ∈ normSliceEdges Fp α ℱ t ↔
      x ∈ ℱ ∧ Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (x j) * α j) = (t : Fp) := by
  rw [normSliceEdges_def]
  let _ : DecidableEq Fp := Classical.typeDecidableEq Fp
  exact Finset.mem_filter

/-- The `d`-partite `d`-uniform norm-slice hypergraph on `Σ _ : Fin d, Fq` determined by
`normSliceEdges Fp α ℱ t`. -/
noncomputable def normSliceHypergraph {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Field Fq] [DecidableEq Fq] [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) (t : Fpˣ) :
    TauCeti.UniformHypergraph d (Σ _ : Fin d, Fq) :=
  TauCeti.UniformHypergraph.partiteHypergraph (normSliceEdges Fp α ℱ t)

/-- Definitional unfolding of `normSliceHypergraph Fp α ℱ t`. -/
lemma normSliceHypergraph_def {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Field Fq] [DecidableEq Fq] [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) (t : Fpˣ) :
    normSliceHypergraph Fp α ℱ t =
      TauCeti.UniformHypergraph.partiteHypergraph (normSliceEdges Fp α ℱ t) := by
  rfl

/-- Edge count of `normSliceHypergraph Fp α ℱ t`. -/
@[simp, grind =]
lemma card_edges_normSliceHypergraph {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Field Fq] [DecidableEq Fq] [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) (t : Fpˣ) :
    #(normSliceHypergraph Fp α ℱ t).edges = #(normSliceEdges Fp α ℱ t) := by
  rw [normSliceHypergraph_def, TauCeti.UniformHypergraph.card_edges_partiteHypergraph]

/-! ### 2. Multiplicative-Unit Pigeonhole Bound -/

/-- Pigeonhole lower bound over `Fpˣ`: if every `x ∈ ℱ` has nonzero linear combination
`∑ j, x_j α_j ≠ 0`, then some unit `t ∈ Fpˣ` yields a norm-slice hypergraph satisfying
`#ℱ ≤ (|Fp| - 1) * #(normSliceHypergraph Fp α ℱ t).edges`. -/
theorem exists_units_card_normSliceHypergraph_ge {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [Field Fq] [DecidableEq Fq]
    [Field Fq'] [Finite Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq))
    (hne : ∀ x ∈ ℱ, ∑ j : Fin d, algebraMap Fq Fq' (x j) * α j ≠ 0) :
    ∃ t : Fpˣ, #ℱ ≤ (Fintype.card Fp - 1) * #(normSliceHypergraph Fp α ℱ t).edges := by
  classical
  have : Module.Finite Fp Fq' := Module.Finite.of_finite
  let f : {x // x ∈ ℱ} → Fpˣ := fun x ↦
    Units.mk0 (Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (x.1 j) * α j))
      (Algebra.norm_ne_zero_iff.mpr (hne x.1 x.2))
  have hfiber : ∀ u : Fpˣ,
      #(ℱ.attach.filter fun x ↦ f x = u) = #(normSliceEdges Fp α ℱ u) := fun u ↦ by
    refine Finset.card_nbij (fun x ↦ x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, mem_normSliceEdges_iff]
      exact ⟨x.2, congrArg Units.val hx.2⟩
    · intro x₁ _ x₂ _ h12
      exact Subtype.ext h12
    · intro y hy
      rw [Finset.mem_coe, mem_normSliceEdges_iff] at hy
      refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_attach _ _, Units.ext hy.2⟩
  have hsum : #ℱ = ∑ u : Fpˣ, #(normSliceEdges Fp α ℱ u) := by
    calc #ℱ = #ℱ.attach := (Finset.card_attach).symm
      _ = ∑ u ∈ (Finset.univ : Finset Fpˣ), #(ℱ.attach.filter fun x ↦ f x = u) :=
          Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
      _ = ∑ u : Fpˣ, #(normSliceEdges Fp α ℱ u) :=
          Finset.sum_congr rfl fun u _ ↦ hfiber u
  obtain ⟨t, -, ht_max⟩ := Finset.exists_max_image (Finset.univ : Finset Fpˣ)
    (fun u ↦ #(normSliceEdges Fp α ℱ u)) ⟨1, Finset.mem_univ 1⟩
  refine ⟨t, ?_⟩
  rw [card_edges_normSliceHypergraph, ← Fintype.card_units, hsum]
  calc ∑ u : Fpˣ, #(normSliceEdges Fp α ℱ u)
      ≤ ∑ _u : Fpˣ, #(normSliceEdges Fp α ℱ t) :=
        Finset.sum_le_sum fun u _ ↦ ht_max u (Finset.mem_univ u)
    _ = Fintype.card Fpˣ * #(normSliceEdges Fp α ℱ t) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### 3. `K^{(d)}_{s_1, …, s_d}`-Freeness of Norm-Slice Hypergraphs -/

private lemma sum_upd_mul_eq {d : ℕ} {Fq Fq' : Type*} [Field Fq] [Field Fq'] [Algebra Fq Fq']
    {α : Fin d → Fq'} {k : Fin d} (hαk : α k ≠ 0)
    (A : (j : {j : Fin d // j ≠ k}) → Finset Fq)
    (w : (j : {j : Fin d // j ≠ k}) → A j) (y y₀ : Fq) :
    (∑ j : Fin d,
        algebraMap Fq Fq' (if h : j = k then y else (w ⟨j, h⟩).1) * α j) =
      α k * (algebraMap Fq Fq' y +
        galoisLinearForm α k (fun j ↦ if h : j = k then y₀ else (w ⟨j, h⟩).1)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceDIte]
  rw [galoisLinearForm_def, mul_add, Finset.mul_sum, mul_comm (α k)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  simp only [hjk, ↓reduceDIte]
  rw [← mul_assoc, mul_div_cancel₀ (α j) hαk, mul_comm]

private lemma galoisLinearForm_upd_eq_sum {d : ℕ} {Fq Fq' : Type*} [Field Fq] [Field Fq']
    [Algebra Fq Fq'] (α : Fin d → Fq') (k : Fin d)
    (A : (j : {j : Fin d // j ≠ k}) → Finset Fq)
    (w : (j : {j : Fin d // j ≠ k}) → A j) (y₀ : Fq) :
    galoisLinearForm α k (fun j ↦ if h : j = k then y₀ else (w ⟨j, h⟩).1) =
      ∑ j : {j : Fin d // j ≠ k}, (w j).1 • (α j.1 / α k) := by
  rw [galoisLinearForm_def]
  have herase : Finset.univ.erase k = Finset.univ.filter (· ≠ k) := by
    ext j
    simp [Finset.mem_erase]
  rw [herase, Finset.sum_subtype (Finset.univ.filter (· ≠ k))
    (p := fun j : Fin d ↦ j ≠ k)
    (fun j ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [j.2, ↓reduceDIte, Algebra.smul_def, mul_comm]

/-- For `d ≥ 2`, if `α : Fin d → Fq'` is a pairwise `(d - 1)`-basis over `Fq` in a Galois tower
`Fp ⊂ Fq ⊂ Fq'`, `ℱ ⊆ Fq^d` is Galois-separated with respect to `α`, `s_1 … s_{d - 1} = [Fq : Fp]`,
and `s_d ≥ ((d - 1) [Fq : Fp])! + 1`, then `normSliceHypergraph Fp α ℱ t` contains no copy of
`completeMultipartite s`. -/
theorem not_embeds_completeMultipartite_normSliceHypergraph {d : ℕ} (hd : 2 ≤ d)
    (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Field Fq] [DecidableEq Fq] [Field Fq']
    [Algebra Fp Fq] [Algebra Fq Fq'] [Algebra Fp Fq']
    [IsScalarTower Fp Fq Fq'] [IsGalois Fp Fq'] [IsGalois Fq Fq']
    {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α)
    {ℱ : Finset (Fin d → Fq)} (hℱ : IsGaloisSeparated α ℱ) (t : Fpˣ)
    (s : Fin d → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hsd : ((d - 1) * (Module.finrank Fp Fq)).factorial + 1 ≤ s ⟨d - 1, by omega⟩)
    (hm : (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) = Module.finrank Fp Fq) :
    ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds
        (normSliceHypergraph Fp α ℱ t) := by
  let m : ℕ := Module.finrank Fp Fq
  let B : ℕ := ((d - 1) * m).factorial
  rw [normSliceHypergraph_def]
  refine not_embeds_completeMultipartite_partiteHypergraph_of_extension_bound hd
    (normSliceEdges Fp α ℱ t) s hs B (by dsimp only [B, m]; omega) ?_
  intro k A hprod _ Y hY
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  · classical
    have hm_pos : 0 < m := by
      have hprod_pos : 0 < ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ :=
        Finset.prod_pos fun i _ ↦ hs ⟨i.1, by omega⟩
      dsimp only [m]
      omega
    have : Module.Finite Fp Fq := Module.finite_of_finrank_pos hm_pos
    have : Module.Finite Fq Fq' := Module.Finite.of_basis (hα.div_basis hd k)
    have : Module.Finite Fp Fq' := Module.Finite.trans Fq Fq'
    have hfin_Fq_Fq' : Module.finrank Fq Fq' = d - 1 := by
      rw [Module.finrank_eq_card_basis (hα.div_basis hd k), Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
    have hfin_Fp_Fq' : Module.finrank Fp Fq' = (d - 1) * m := by
      have hmul := Module.finrank_mul_finrank Fp Fq Fq'
      rw [hfin_Fq_Fq'] at hmul
      dsimp only [m]
      linarith
    let W := (j : {j : Fin d // j ≠ k}) → A j
    let upd (w : W) (y : Fq) : Fin d → Fq :=
      fun j ↦ if h : j = k then y else (w ⟨j, h⟩).1
    have hupd_mem_slice : ∀ {y : Fq}, y ∈ Y → ∀ w : W, upd w y ∈ normSliceEdges Fp α ℱ t := by
      intro y hy w
      convert hY y hy (fun j ↦ (w j).1) (fun j ↦ (w j).2) using 1
      funext j
      by_cases h : j = k
      · subst h; rfl
      · simp [upd, h]
    have hw_mem_ℱ : ∀ w : W, upd w y₀ ∈ ℱ := fun w ↦
      (mem_normSliceEdges_iff Fp).mp (hupd_mem_slice hy₀ w) |>.1
    let ω (w : W) : Fq' := galoisLinearForm α k (upd w y₀)
    let ι := W × Gal(Fq'/Fq)
    let κ := Gal(Fq'/Fp)
    have hcard_W : Fintype.card W = m := by
      rw [Fintype.card_pi]
      calc (∏ j : {j : Fin d // j ≠ k}, Fintype.card (A j))
          = ∏ j : {j : Fin d // j ≠ k}, #(A j) := by simp
        _ = ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ := hprod
        _ = m := hm
    have hcard_gal_Fq : Fintype.card Gal(Fq'/Fq) = d - 1 := by
      rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank Fq Fq', hfin_Fq_Fq']
    have hcard_κ : Fintype.card κ = (d - 1) * m := by
      dsimp only [κ]
      rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank Fp Fq', hfin_Fp_Fq']
    have hle_card : Fintype.card κ ≤ Fintype.card ι := by
      dsimp only [ι]
      rw [Fintype.card_prod, hcard_W, hcard_gal_Fq, hcard_κ, mul_comm]
    have hαk : α k ≠ 0 := hα.ne_zero hd k
    have hNαk : Algebra.norm Fp (α k) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hαk
    let a : ι → κ → Fq' := fun p σ ↦ -σ (p.2 (ω p.1))
    let b_val : Fq' := algebraMap Fp Fq' ((t : Fp) / Algebra.norm Fp (α k))
    have ha : ∀ p p' : ι, ∀ σ : κ, p ≠ p' → a p σ ≠ a p' σ := by
      intro ⟨w, g⟩ ⟨w', g'⟩ σ hne heq
      have hgg' : g (ω w) = g' (ω w') := σ.injective (neg_inj.mp heq)
      by_cases hgeq : g = g'
      · subst hgeq
        have hω : ω w = ω w' := g.injective hgg'
        dsimp only [ω, upd] at hω
        rw [galoisLinearForm_upd_eq_sum α k A w y₀,
          galoisLinearForm_upd_eq_sum α k A w' y₀] at hω
        have hdiff : ∑ j : {j : Fin d // j ≠ k}, ((w j).1 - (w' j).1) • (α j.1 / α k) = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, hω, sub_self]
        have hj0 : ∀ j : {j : Fin d // j ≠ k}, (w j).1 - (w' j).1 = 0 :=
          Fintype.linearIndependent_iff.mp (hα.div_linearIndependent hd k) _ hdiff
        have hweq : w = w' := funext fun j ↦ Subtype.ext (sub_eq_zero.mp (hj0 j))
        exact hne (Prod.ext hweq rfl)
      · have h_aut_ne : g⁻¹ * g' ≠ 1 := by
          intro hmul1
          apply hgeq
          calc g = g * (g⁻¹ * g') := by rw [hmul1, mul_one]
            _ = (g * g⁻¹) * g' := (mul_assoc _ _ _).symm
            _ = g' := by rw [mul_inv_cancel, one_mul]
        have hbad : ω w = (g⁻¹ * g') (ω w') := by
          calc ω w = (g⁻¹ * g) (ω w) := by rw [inv_mul_cancel, AlgEquiv.one_apply]
            _ = g⁻¹ (g (ω w)) := rfl
            _ = g⁻¹ (g' (ω w')) := by rw [hgg']
            _ = (g⁻¹ * g') (ω w') := rfl
        exact (isGaloisSeparated_iff α ℱ).mp hℱ k (g⁻¹ * g') h_aut_ne
          (upd w y₀) (hw_mem_ℱ w) (upd w' y₀) (hw_mem_ℱ w') hbad
    let embY : Fq → (κ → Fq') := fun y σ ↦ σ (algebraMap Fq Fq' y)
    have hembY_inj : Function.Injective embY := by
      intro y₁ y₂ h12
      have h1 := congr_fun h12 (1 : κ)
      exact (algebraMap Fq Fq').injective h1
    let Z : Finset (κ → Fq') := Y.image embY
    have hZ : ∀ z ∈ Z, ∀ p : ι, (∏ σ : κ, (z σ - a p σ)) = b_val := by
      intro z hz ⟨w, g⟩
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hmem := (mem_normSliceEdges_iff Fp).mp (hupd_mem_slice hy w)
      have hnorm_mul :
          Algebra.norm Fp (α k) * Algebra.norm Fp (algebraMap Fq Fq' y + ω w) = (t : Fp) := by
        rw [← map_mul, ← sum_upd_mul_eq hαk A w y y₀]
        exact hmem.2
      have hnorm_div :
          Algebra.norm Fp (algebraMap Fq Fq' y + ω w) = (t : Fp) / Algebra.norm Fp (α k) := by
        rw [← hnorm_mul, mul_div_cancel_left₀ _ hNαk]
      let g_Fp : κ := g.restrictScalars Fp
      have hfactor : ∀ σ : κ,
          embY y σ - a (w, g) σ = (σ * g_Fp) (algebraMap Fq Fq' y + ω w) := fun σ ↦ by
        dsimp only [embY, a, g_Fp]
        rw [sub_neg_eq_add, AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply,
          map_add, g.commutes, map_add]
      calc (∏ σ : κ, (embY y σ - a (w, g) σ))
          = ∏ σ : κ, (σ * g_Fp) (algebraMap Fq Fq' y + ω w) :=
            Finset.prod_congr rfl fun σ _ ↦ hfactor σ
        _ = ∏ τ : κ, τ (algebraMap Fq Fq' y + ω w) :=
            Equiv.prod_comp (Equiv.mulRight g_Fp) (fun τ : κ ↦ τ (algebraMap Fq Fq' y + ω w))
        _ = algebraMap Fp Fq' (Algebra.norm Fp (algebraMap Fq Fq' y + ω w)) :=
            (Algebra.norm_eq_prod_automorphisms Fp (algebraMap Fq Fq' y + ω w)).symm
        _ = b_val := by rw [hnorm_div]
    calc #Y = #Z := (Finset.card_image_of_injective Y hembY_inj).symm
      _ ≤ (Fintype.card κ).factorial :=
          card_solutions_krs_rect_le_factorial hle_card a (fun _ ↦ b_val) ha Z hZ
      _ = B := by rw [hcard_κ]

/-! ### 4. Prime-Indexed Construction and Sharp `Θ`-Asymptotics -/

private lemma rpow_sub_inv_eq_pow_div {p m d : ℕ} (hp : 0 < p) (hm : 1 ≤ m) :
    (((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ))) = ((p : ℝ) ^ m) ^ d / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  have hroot : ((p : ℝ) ^ m) ^ (1 / (m : ℝ)) = (p : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_mul hp_pos.le,
      mul_one_div_cancel hm_ne, Real.rpow_one]
  rw [Real.rpow_sub hpm_pos, Real.rpow_natCast, hroot]

/-- Prime-indexed Section 2.1 construction: for every uniformity `d ≥ 2`, part sizes `s_i ≥ 2`
satisfying `s_d ≥ ((d - 1) s_1 … s_{d - 1})! + 1`, and prime `p`, there exist a pairwise
`(d - 1)`-basis `α`, a Galois-separated family `ℱ` over `BaseField p m`
(`m = ∏_{i < d - 1} s_i`), and a unit `t ∈ (ZMod p)ˣ` whose norm-slice hypergraph on `d * p ^ m`
vertices is `completeMultipartite s`-free and has at least
`(p ^ m) ^ (d - 1 / m) / (2 (d - 1) ^ d)` hyperedges. -/
theorem exists_normSlice_free_hypergraph_of_prime {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hsd : ((d - 1) * (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩)).factorial + 1 ≤
      s ⟨d - 1, by omega⟩)
    {p : ℕ} (hp : p.Prime) :
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero (d - 1) := ⟨by omega⟩
    let m : ℕ := ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩
    let _ : DecidableEq (BaseField p m) := Classical.typeDecidableEq (BaseField p m)
    ∃ (α : Fin d → ExtField p m d)
      (ℱ : Finset (Fin d → BaseField p m))
      (t : (ZMod p)ˣ),
      IsPairwiseBasis (BaseField p m) α ∧
      IsGaloisSeparated α ℱ ∧
      Nat.card (Σ _ : Fin d, BaseField p m) = d * p ^ m ∧
      ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds
          (normSliceHypergraph (ZMod p) α ℱ t) ∧
      (((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ))) /
          (2 * ((d - 1 : ℕ) : ℝ) ^ d) ≤
        (#(normSliceHypergraph (ZMod p) α ℱ t).edges : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (d - 1) := ⟨by omega⟩
  let m : ℕ := ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩
  let _ : DecidableEq (BaseField p m) := Classical.typeDecidableEq (BaseField p m)
  let _ : Fintype (BaseField p m) := Fintype.ofFinite (BaseField p m)
  have hm_pow : 2 ^ (d - 1) ≤ m := by
    calc 2 ^ (d - 1) = ∏ _i : Fin (d - 1), 2 := by simp
      _ ≤ ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ :=
          Finset.prod_le_prod fun i _ ↦ hs ⟨i.1, by omega⟩
  have hm1 : 1 ≤ m := le_trans Nat.one_le_two_pow hm_pow
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨α, hα⟩ := exists_isPairwiseBasis_extField p m d hm1 hd
  have hcard_Fq : Fintype.card (BaseField p m) = p ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p m hm_ne]
  have hthresh : 2 * d * (d - 2) ≤ Fintype.card (BaseField p m) := by
    rw [hcard_Fq]
    exact (two_mul_sub_two_le_pow_pred hd hp hm_pow).trans
      (Nat.pow_le_pow_right hp.pos (Nat.sub_le m 1))
  obtain ⟨ℱ, hℱ_sep, hℱ_ne, hℱ_card⟩ := exists_isGaloisSeparated_card_ge hd hα hthresh
  obtain ⟨t, ht_card⟩ :=
    exists_units_card_normSliceHypergraph_ge (ZMod p) α ℱ hℱ_ne
  have hfin_Fq : Module.finrank (ZMod p) (BaseField p m) = m := GaloisField.finrank p hm_ne
  have hfree : ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds
      (normSliceHypergraph (ZMod p) α ℱ t) :=
    not_embeds_completeMultipartite_normSliceHypergraph hd (ZMod p) hα hℱ_sep t s
      (fun i ↦ le_trans (by omega) (hs i))
      (by simpa [hfin_Fq, m] using hsd)
      hfin_Fq.symm
  have hcard_V : Nat.card (Σ _ : Fin d, BaseField p m) = d * p ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hcard_Fq]
  refine ⟨α, ℱ, t, hα, hℱ_sep, hcard_V, hfree, ?_⟩
  rw [TauCeti.UniformHypergraph.card_edges_partiteHypergraph, hcard_Fq] at hℱ_card
  rw [ZMod.card p] at ht_card
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ht_le_p : #ℱ ≤ p * #(normSliceHypergraph (ZMod p) α ℱ t).edges :=
    ht_card.trans (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
  have ht_real : (#ℱ : ℝ) ≤ (p : ℝ) * (#(normSliceHypergraph (ZMod p) α ℱ t).edges : ℝ) := by
    exact_mod_cast ht_le_p
  rw [rpow_sub_inv_eq_pow_div hp.pos hm1]
  have hdiv_le :
      (((p : ℝ) ^ m) ^ d / (p : ℝ)) / (2 * ((d - 1 : ℕ) : ℝ) ^ d) ≤ (#ℱ : ℝ) / (p : ℝ) := by
    have hcast_pow : ((p ^ m : ℕ) : ℝ) ^ d = ((p : ℝ) ^ m) ^ d := by push_cast; rfl
    rw [div_right_comm, ← hcast_pow]
    exact div_le_div_of_nonneg_right hℱ_card hp_pos.le
  exact hdiv_le.trans ((div_le_iff₀' hp_pos).mpr ht_real)

/-- Sharp `Θ`-asymptotics for `singleTuranNumber (completeMultipartite s)` under the Section 2
factorial threshold: for every `d ≥ 2` and `s : Fin d → ℕ` with `s_i ≥ 2` and
`s_d ≥ ((d - 1) s_1 … s_{d - 1})! + 1`,
`singleTuranNumber (completeMultipartite s) n = Θ(n ^ (d - 1 / (s_1 … s_{d - 1})))`. -/
theorem singleTuranNumber_completeMultipartite_isTheta_of_factorial_bound {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hsd : ((d - 1) * (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩)).factorial + 1 ≤
      s ⟨d - 1, by omega⟩) :
    (fun n : ℕ ↦
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite s) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ ((d : ℝ) - 1 / (∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ)))) := by
  have hs_pos : ∀ i, 0 < s i := fun i ↦ lt_of_lt_of_le (by omega) (hs i)
  have hUpper := singleTuranNumber_completeMultipartite_isBigO hd s hs_pos
  let m : ℕ := ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩
  have hm1 : 1 ≤ m := one_le_prod fun i _ ↦ le_trans (by omega) (hs ⟨i.1, by omega⟩)
  let c : ℝ := 1 / (2 * ((d - 1 : ℕ) : ℝ) ^ d)
  have hc : 0 < c := by
    dsimp only [c]
    have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hLower_m :
      (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) - 1 / (m : ℝ))) =O[Filter.atTop]
        (fun n : ℕ ↦
          (TauCeti.UniformHypergraph.singleTuranNumber
            (TauCeti.UniformHypergraph.completeMultipartite s) n : ℝ)) := by
    refine rpow_isBigO_singleTuranNumber_of_prime_family hd
      (TauCeti.UniformHypergraph.completeMultipartite s) hm1 (D := d) (by omega) hc (P₀ := 2) ?_
    intro p hp _
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero (d - 1) := ⟨by omega⟩
    let _ : DecidableEq (BaseField p m) := Classical.typeDecidableEq (BaseField p m)
    let V : Type := Σ _ : Fin d, BaseField p m
    let instFin : Fintype V := Fintype.ofFinite V
    obtain ⟨α, ℱ, t, -, -, hcard_V, hfree, hedges⟩ :=
      exists_normSlice_free_hypergraph_of_prime hd s hs hsd hp
    refine ⟨V, instFin, inferInstance, normSliceHypergraph (ZMod p) α ℱ t, ?_, hfree, ?_⟩
    · rw [@Fintype.card_eq_nat_card V instFin]
      exact hcard_V.le
    · dsimp only [c]
      rwa [one_div_mul_eq_div]
  have hm_cast : (m : ℝ) = ∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ) := by
    dsimp only [m]
    push_cast
    rfl
  rw [hm_cast] at hLower_m
  exact ⟨hUpper, hLower_m⟩

/-- Concrete `3`-uniform intended-domain witness (`d = 3`, `s = ![2, 2, 40321]`, where
`((3 - 1) * 2 * 2)! + 1 = 8! + 1 = 40321`):
`singleTuranNumber (completeMultipartite ![2, 2, 40321]) n = Θ(n ^ (11 / 4))`. -/
theorem singleTuranNumber_tripartite_two_two_isTheta :
    (fun n : ℕ ↦
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite ![2, 2, 40321]) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((11 : ℝ) / 4)) := by
  have hs : ∀ i : Fin 3, 2 ≤ (![2, 2, 40321] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i <;> decide
  have hsd :
      ((3 - 1) * (∏ i : Fin (3 - 1), (![2, 2, 40321] : Fin 3 → ℕ) ⟨i.1, by omega⟩)).factorial +
          1 ≤
        (![2, 2, 40321] : Fin 3 → ℕ) ⟨3 - 1, by omega⟩ := by
    decide
  have htheta :=
    singleTuranNumber_completeMultipartite_isTheta_of_factorial_bound (by omega : 2 ≤ 3)
      ![2, 2, 40321] hs hsd
  have hexp :
      ((3 : ℕ) : ℝ) - 1 / (∏ i : Fin (3 - 1), ((![2, 2, 40321] : Fin 3 → ℕ) ⟨i.1, by omega⟩ : ℝ)) =
        (11 : ℝ) / 4 := by
    rw [Fin.prod_univ_two]
    norm_num
  simpa only [hexp] using htheta

end Papers.arxiv_2101_00715

end
