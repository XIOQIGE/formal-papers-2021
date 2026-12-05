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

public import Papers.arxiv_2101_00715.GaloisSeparation
public import Papers.arxiv_2101_00715.KollarRonyaiSzabo
public import Papers.arxiv_2101_00715.TuranInterpolation
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projectivized Norm Hypergraphs and Extremal Turán Asymptotics

This module formalizes the projectivized norm hypergraph construction and main extremal Turán
theorems from Cosmin Pohoata and Dmitriy Zakharov, *Norm hypergraphs* (`arXiv:2101.00715`),
proved unconditionally in Lean under standard Lean axioms:

1. **Projectivized norm hypergraph and exact edge count** (`projNormEdges`, `projNormEdges_def`,
   `mem_projNormEdges_iff`, `projNormHypergraph`, `projNormHypergraph_def`,
   `card_edges_projNormHypergraph_eq_projNormEdges`, `card_edges_projNormHypergraph`).
2. **Projectivized `K^{(d)}_{s_1, …, s_d}`-freeness**
   (`not_embeds_completeMultipartite_projNormHypergraph`): for `d ≥ 2`, a pairwise
   `(d - 1)`-basis `α : Fin d → Fq'`, a Galois-separated edge family `ℱ`, and
   `s_{d - 1} ≥ ((d - 1) * [Fq : Fp])! + 1` with `∏_{i < d - 1} s_i - 1 = [Fq : Fp]`, the
   projectivized norm hypergraph contains no copy of `K^{(d)}_{s_1, …, s_d}`.
3. **Prime-family construction and Theorem 2** (`exists_projNorm_free_hypergraph_of_prime`,
   `exists_completeMultipartite_free_hypergraph_rpow_isBigO`).
4. **Abstract `Θ`-asymptotics and Theorem 1**
   (`singleTuranNumber_completeMultipartite_isTheta_of_proj_factorial_bound`,
   `exists_threshold_singleTuranNumber_completeMultipartite_isTheta`).
5. **Alon–Rónyai–Szabó `d = 2` recovery and intended-domain witnesses**
   (`singleTuranNumber_bipartite_isTheta_of_factorial_bound`,
   `singleTuranNumber_bipartite_three_three_isTheta`,
   `singleTuranNumber_tripartite_two_two_721_isTheta`).

## Main declarations

- `Papers.arxiv_2101_00715.projNormEdges`, `projNormEdges_def`, `mem_projNormEdges_iff`
- `Papers.arxiv_2101_00715.projNormHypergraph`, `projNormHypergraph_def`,
  `card_edges_projNormHypergraph_eq_projNormEdges`, `card_edges_projNormHypergraph`
- `Papers.arxiv_2101_00715.not_embeds_completeMultipartite_projNormHypergraph`
- `Papers.arxiv_2101_00715.exists_projNorm_free_hypergraph_of_prime`
- `Papers.arxiv_2101_00715.exists_completeMultipartite_free_hypergraph_rpow_isBigO`
- `Papers.arxiv_2101_00715.singleTuranNumber_completeMultipartite_isTheta_of_proj_factorial_bound`
- `Papers.arxiv_2101_00715.exists_threshold_singleTuranNumber_completeMultipartite_isTheta`
- `Papers.arxiv_2101_00715.singleTuranNumber_bipartite_isTheta_of_factorial_bound`
- `Papers.arxiv_2101_00715.singleTuranNumber_bipartite_three_three_isTheta`
- `Papers.arxiv_2101_00715.singleTuranNumber_tripartite_two_two_721_isTheta`

## Source correspondence

- `main.tex`:
  - Section 2.2, Equations `(9)`–`(12)` (lines 215–248): projectivized norm hypergraph `ℋ`
    (`projNormEdges`, `projNormHypergraph`), edge count (`card_edges_projNormHypergraph`), and
    `K^{(d)}_{s_1, …, s_d}`-freeness (`not_embeds_completeMultipartite_projNormHypergraph`).
  - Section 1, Theorem 2 (lines 101–104):
    `exists_completeMultipartite_free_hypergraph_rpow_isBigO`.
  - Abstract (lines 71–73), Section 1 Theorem 1 (lines 90–95), and lines 80 & 106:
    `singleTuranNumber_completeMultipartite_isTheta_of_proj_factorial_bound`,
    `exists_threshold_singleTuranNumber_completeMultipartite_isTheta`, and
    `singleTuranNumber_bipartite_isTheta_of_factorial_bound`.
-/

public section

open Finset Filter
open scoped Asymptotics

namespace Papers.arxiv_2101_00715

/-! ### 1. Projectivized Norm Hypergraph Definitions and Exact Edge Count -/

/-- The edge transversal set of the projectivized norm hypergraph over `Fp ⊆ Fq ⊆ Fq'`:
tuples `u : Fin d → Fq × Fpˣ` whose first coordinates form an edge of `ℱ` and whose linear
combination `∑ j, x_j α_j` has `Fq'/Fp`-norm equal to `∏ j, b_j`. -/
noncomputable def projNormEdges {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) : Finset (Fin d → Fq × Fpˣ) :=
  (Finset.univ : Finset (Fin d → Fq × Fpˣ)).filter fun u ↦
    (fun j ↦ (u j).1) ∈ ℱ ∧
      Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (u j).1 * α j) =
        ((∏ j : Fin d, (u j).2 : Fpˣ) : Fp)

/-- Definitional unfolding of `projNormEdges`. -/
lemma projNormEdges_def {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq'] (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) :
    projNormEdges Fp α ℱ =
      (Finset.univ : Finset (Fin d → Fq × Fpˣ)).filter fun u ↦
        (fun j ↦ (u j).1) ∈ ℱ ∧
          Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (u j).1 * α j) =
            ((∏ j : Fin d, (u j).2 : Fpˣ) : Fp) := by
  rfl

/-- Membership characterization for `projNormEdges`. -/
@[simp, grind =]
lemma mem_projNormEdges_iff {d : ℕ} {Fp Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq'] {α : Fin d → Fq'} {ℱ : Finset (Fin d → Fq)}
    {u : Fin d → Fq × Fpˣ} :
    u ∈ projNormEdges Fp α ℱ ↔
      (fun j ↦ (u j).1) ∈ ℱ ∧
        Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (u j).1 * α j) =
          ((∏ j : Fin d, (u j).2 : Fpˣ) : Fp) := by
  simp [projNormEdges_def]

/-- The projectivized `d`-uniform `d`-partite norm hypergraph on `Σ _ : Fin d, Fq × Fpˣ`
associated with `α : Fin d → Fq'` and `ℱ : Finset (Fin d → Fq)`. -/
noncomputable def projNormHypergraph {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq'] (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) :
    TauCeti.UniformHypergraph d (Σ _ : Fin d, Fq × Fpˣ) :=
  TauCeti.UniformHypergraph.partiteHypergraph (projNormEdges Fp α ℱ)

/-- Definitional unfolding of `projNormHypergraph`. -/
lemma projNormHypergraph_def {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq'] (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) :
    projNormHypergraph Fp α ℱ =
      TauCeti.UniformHypergraph.partiteHypergraph (projNormEdges Fp α ℱ) := by
  rfl

/-- The number of edges of `projNormHypergraph Fp α ℱ` equals `#(projNormEdges Fp α ℱ)`. -/
@[simp, grind =]
lemma card_edges_projNormHypergraph_eq_projNormEdges {d : ℕ} (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fq'] [Algebra Fq Fq'] [Algebra Fp Fq'] (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq)) :
    #(projNormHypergraph Fp α ℱ).edges = #(projNormEdges Fp α ℱ) := by
  rw [projNormHypergraph_def, TauCeti.UniformHypergraph.card_edges_partiteHypergraph]

/-- Exact edge count of `projNormHypergraph Fp α ℱ` for `d ≥ 1` whenever every edge `x ∈ ℱ` has
nonzero linear combination `∑ j, x_j α_j ≠ 0`: `|ℱ| * (|Fp| - 1) ^ (d - 1)`. -/
theorem card_edges_projNormHypergraph {d : ℕ} (hd : 1 ≤ d) (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fq'] [Finite Fq'] [Algebra Fq Fq'] [Algebra Fp Fq']
    (α : Fin d → Fq') (ℱ : Finset (Fin d → Fq))
    (hne : ∀ x ∈ ℱ, ∑ j : Fin d, algebraMap Fq Fq' (x j) * α j ≠ 0) :
    #(projNormHypergraph Fp α ℱ).edges = #ℱ * (Fintype.card Fp - 1) ^ (d - 1) := by
  classical
  have : Module.Finite Fp Fq' := Module.Finite.of_finite
  rw [card_edges_projNormHypergraph_eq_projNormEdges]
  let idxLast : Fin d := ⟨d - 1, by omega⟩
  let normOf (x : Fin d → Fq) : Fpˣ :=
    if hx : x ∈ ℱ then
      Units.mk0 (Algebra.norm Fp (∑ i : Fin d, algebraMap Fq Fq' (x i) * α i))
        (Algebra.norm_ne_zero_iff.mpr (hne x hx))
    else 1
  let toPair : (Fin d → Fq × Fpˣ) → (Fin d → Fq) × (Fin (d - 1) → Fpˣ) :=
    fun u ↦ (fun j ↦ (u j).1, fun r ↦ (u ⟨r.1, by omega⟩).2)
  let fromPair : (Fin d → Fq) × (Fin (d - 1) → Fpˣ) → (Fin d → Fq × Fpˣ) :=
    fun p j ↦
      if hj : j.1 < d - 1 then (p.1 j, p.2 ⟨j.1, hj⟩)
      else (p.1 j, (∏ r : Fin (d - 1), p.2 r)⁻¹ * normOf p.1)
  have hfst_from : ∀ p (j : Fin d), (fromPair p j).1 = p.1 j := fun p j ↦ by
    by_cases hj : j.1 < d - 1 <;> simp [fromPair, hj]
  have hsnd_last : ∀ p,
      (fromPair p idxLast).2 = (∏ r : Fin (d - 1), p.2 r)⁻¹ * normOf p.1 := fun p ↦ by
    have hnot : ¬ idxLast.1 < d - 1 := by simp [idxLast]
    simp [fromPair, hnot]
  have hprod_split : ∀ g : Fin d → Fpˣ,
      (∏ j : Fin d, g j) = (∏ r : Fin (d - 1), g ⟨r.1, by omega⟩) * g idxLast := fun g ↦ by
    let g' : Fin ((d - 1) + 1) → Fpˣ := fun j ↦ g ⟨j.1, by omega⟩
    have hg1 : (∏ j : Fin d, g j) = ∏ j : Fin ((d - 1) + 1), g' j :=
      Fintype.prod_equiv (finCongr (by omega)) g g' fun _ ↦ rfl
    rw [hg1, Fin.prod_univ_castSucc]
    simp [g', idxLast]
  have hbij : #(projNormEdges Fp α ℱ) =
      #(ℱ ×ˢ (Finset.univ : Finset (Fin (d - 1) → Fpˣ))) := by
    refine Finset.card_nbij' toPair fromPair ?_ ?_ ?_ ?_
    · exact fun u hu ↦ Finset.mem_product.mpr ⟨(mem_projNormEdges_iff.mp hu).1, Finset.mem_univ _⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hx, -⟩
      refine mem_projNormEdges_iff.mpr ⟨(funext (hfst_from p)).symm ▸ hx, ?_⟩
      simp_rw [hfst_from p]
      let f : Fin d → Fpˣ := fun j ↦ (fromPair p j).2
      have hfinit : (∏ r : Fin (d - 1), f ⟨r.1, by omega⟩) = ∏ r : Fin (d - 1), p.2 r :=
        Finset.prod_congr rfl fun r _ ↦ by simp [f, fromPair, r.2]
      have hunit : (∏ j : Fin d, f j) = normOf p.1 := by
        rw [hprod_split f, hfinit]
        change (∏ r : Fin (d - 1), p.2 r) * (fromPair p idxLast).2 = normOf p.1
        rw [hsnd_last p, mul_inv_cancel_left]
      have hval : ((∏ j : Fin d, f j : Fpˣ) : Fp) = (normOf p.1 : Fp) := congrArg Units.val hunit
      dsimp [normOf] at hval
      simp only [hx, ↓reduceDIte] at hval
      exact hval.symm
    · intro u hu
      rcases mem_projNormEdges_iff.mp hu with ⟨hx, hnorm⟩
      funext j
      by_cases hj : j.1 < d - 1
      · simp [toPair, fromPair, hj]
      · have hj_eq : j = idxLast := Fin.ext (by simp [idxLast]; omega)
        subst hj_eq
        refine Prod.ext (hfst_from (toPair u) idxLast) ?_
        have hnorm_unit : normOf (fun i : Fin d ↦ (u i).1) = ∏ i : Fin d, (u i).2 :=
          Units.val_inj.mp (by dsimp [normOf]; simp [hx, hnorm])
        rw [hsnd_last (toPair u), hnorm_unit, hprod_split (fun i ↦ (u i).2), inv_mul_cancel_left]
    · intro p _
      exact Prod.ext (funext (hfst_from p)) (funext fun r ↦ by simp [toPair, fromPair, r.2])
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_fin, Fintype.card_units]

/-! ### 2. `K^{(d)}_{s_1, …, s_d}`-Freeness of the Projectivized Norm Hypergraph -/

private lemma card_gal_eq_finrank_tower {d : ℕ} (hd : 2 ≤ d) {Fp Fq Fq' : Type*}
    [Field Fp] [Field Fq] [Finite Fq] [Field Fq'] [Algebra Fp Fq] [Algebra Fq Fq']
    [Algebra Fp Fq'] [IsScalarTower Fp Fq Fq'] [IsGalois Fp Fq'] [IsGalois Fq Fq']
    {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α) :
    Nat.card Gal(Fq'/Fp) = (d - 1) * Module.finrank Fp Fq ∧
      Nat.card Gal(Fq'/Fq) = d - 1 := by
  let b₀ := hα.div_basis hd ⟨0, by omega⟩
  have : Module.Finite Fq Fq' := Module.Finite.of_basis b₀
  have hfin_ext : Module.finrank Fq Fq' = d - 1 := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  have : Module.Finite Fp Fq := Module.Finite.of_finite
  have : Module.Finite Fp Fq' := Module.Finite.trans Fq Fq'
  have htower := Module.finrank_mul_finrank Fp Fq Fq'
  rw [IsGalois.card_aut_eq_finrank Fp Fq', IsGalois.card_aut_eq_finrank Fq Fq', ← htower,
    hfin_ext]
  exact ⟨mul_comm _ _, rfl⟩

private lemma two_le_prod_init {d : ℕ} (hd : 2 ≤ d) {s : Fin d → ℕ} (hs : ∀ i, 2 ≤ s i) :
    2 ≤ ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ := by
  have hi0 : 0 < d - 1 := by omega
  have h0 : 2 ≤ s ⟨0, by omega⟩ := hs ⟨0, by omega⟩
  have hmem : (⟨0, hi0⟩ : Fin (d - 1)) ∈ (Finset.univ : Finset (Fin (d - 1))) := Finset.mem_univ _
  exact h0.trans (Finset.single_le_prod
    (fun i _ ↦ le_trans (by omega : 1 ≤ 2) (hs ⟨i.1, by omega⟩)) hmem)

/-- **Section 2.2 `K^{(d)}_{s_1, …, s_d}`-freeness**: when `d ≥ 2`, `α : Fin d → Fq'` is a
pairwise `(d - 1)`-basis over `Fq`, `ℱ` is Galois-separated with respect to `α`,
`∏_{i < d - 1} s_i - 1 = [Fq : Fp]`, and `s_{d - 1} ≥ ((d - 1) * [Fq : Fp])! + 1`, the
projectivized norm hypergraph `projNormHypergraph Fp α ℱ` contains no copy of
`K^{(d)}_{s_1, …, s_d}`. -/
theorem not_embeds_completeMultipartite_projNormHypergraph {d : ℕ} (hd : 2 ≤ d)
    (Fp : Type*) {Fq Fq' : Type*}
    [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field Fq'] [Algebra Fp Fq] [Algebra Fq Fq'] [Algebra Fp Fq']
    [IsScalarTower Fp Fq Fq'] [IsGalois Fp Fq'] [IsGalois Fq Fq']
    {α : Fin d → Fq'} (hα : IsPairwiseBasis Fq α)
    {ℱ : Finset (Fin d → Fq)} (hℱ : IsGaloisSeparated α ℱ)
    (s : Fin d → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hsd : ((d - 1) * Module.finrank Fp Fq).factorial + 1 ≤ s ⟨d - 1, by omega⟩)
    (hm : (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) - 1 = Module.finrank Fp Fq) :
    ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds
        (projNormHypergraph Fp α ℱ) := by
  classical
  have : Module.Finite Fq Fq' := Module.Finite.of_basis (hα.div_basis hd ⟨0, by omega⟩)
  have : Module.Finite Fp Fq := Module.Finite.of_finite
  have : Module.Finite Fp Fq' := Module.Finite.trans Fq Fq'
  have : Finite Fq' := Module.finite_of_finite Fq
  obtain ⟨hgal_top, hgal_mid⟩ := card_gal_eq_finrank_tower (Fp := Fp) (Fq := Fq) hd hα
  have hcard_top : Fintype.card Gal(Fq'/Fp) = (d - 1) * Module.finrank Fp Fq := by
    rw [Fintype.card_eq_nat_card, hgal_top]
  have hcard_mid : Fintype.card Gal(Fq'/Fq) = d - 1 := by
    rw [Fintype.card_eq_nat_card, hgal_mid]
  let m : ℕ := ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩
  have hm_ge2 : 2 ≤ m := two_le_prod_init hd hs
  rw [projNormHypergraph_def]
  refine not_embeds_completeMultipartite_partiteHypergraph_of_extension_bound hd
    (projNormEdges Fp α ℱ) s (fun i ↦ by have := hs i; omega)
    ((d - 1) * Module.finrank Fp Fq).factorial (by omega) ?_
  intro k A hA_prod hA_pos Y hY
  by_cases hY_empty : Y = ∅
  · subst hY_empty; simp
  obtain ⟨yb₀, hyb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hY_empty
  let u₀ : (j : {j : Fin d // j ≠ k}) → Fq × Fpˣ := fun j ↦ (Finset.card_pos.mp (hA_pos j)).choose
  have hu₀_mem : ∀ j, u₀ j ∈ A j := fun j ↦ (Finset.card_pos.mp (hA_pos j)).choose_spec
  let patch (u : (j : {j : Fin d // j ≠ k}) → Fq × Fpˣ) (yb : Fq × Fpˣ) :
      Fin d → Fq × Fpˣ :=
    fun j ↦ if h : j = k then yb else u ⟨j, h⟩
  have hpatch_mem : ∀ (u : (j : {j : Fin d // j ≠ k}) → Fq × Fpˣ),
      (∀ j, u j ∈ A j) → ∀ {yb : Fq × Fpˣ}, yb ∈ Y → patch u yb ∈ projNormEdges Fp α ℱ := by
    intro u hu yb hyb
    have hmem := hY yb hyb u hu
    have hfun : (fun j : Fin d ↦
        if h : j = k then (h ▸ yb : (fun _ : Fin d ↦ Fq × Fpˣ) j) else u ⟨j, h⟩) = patch u yb :=
      funext fun j ↦ by
        by_cases h : j = k
        · subst h; simp [patch]
        · simp [patch, h]
    rwa [hfun] at hmem
  have hpatch_prod : ∀ (u : (j : {j : Fin d // j ≠ k}) → Fq × Fpˣ) (yb : Fq × Fpˣ),
      (∏ j : Fin d, (patch u yb j).2) = (∏ j : {j : Fin d // j ≠ k}, (u j).2) * yb.2 := by
    intro u yb
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ (patch u yb j).2) (Finset.mem_univ k),
      show (patch u yb k).2 = yb.2 by simp [patch], mul_comm]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase k)
      (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))]
    exact Fintype.prod_congr _ _ fun j ↦ by simp [patch, j.2]
  have hY_fst_inj : ∀ yb₁ ∈ Y, ∀ yb₂ ∈ Y, yb₁.1 = yb₂.1 → yb₁ = yb₂ := by
    intro yb₁ hyb₁ yb₂ hyb₂ hfst
    have hm₁ := mem_projNormEdges_iff.mp (hpatch_mem u₀ hu₀_mem hyb₁)
    have hm₂ := mem_projNormEdges_iff.mp (hpatch_mem u₀ hu₀_mem hyb₂)
    have hnorm_eq :
        Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (patch u₀ yb₁ j).1 * α j) =
          Algebra.norm Fp (∑ j : Fin d, algebraMap Fq Fq' (patch u₀ yb₂ j).1 * α j) := by
      congr 2; funext j
      by_cases h : j = k
      · subst h; simp [patch, hfst]
      · simp [patch, h]
    have hunit_eq : ∏ j : Fin d, (patch u₀ yb₁ j).2 = ∏ j : Fin d, (patch u₀ yb₂ j).2 :=
      Units.val_inj.mp (hm₁.2.symm.trans (hnorm_eq.trans hm₂.2))
    rw [hpatch_prod u₀ yb₁, hpatch_prod u₀ yb₂] at hunit_eq
    exact Prod.ext hfst (mul_left_cancel hunit_eq)
  have hA_fst_inj : ∀ (j : {j : Fin d // j ≠ k}) (a₁ a₂ : Fq × Fpˣ),
      a₁ ∈ A j → a₂ ∈ A j → a₁.1 = a₂.1 → a₁ = a₂ := by
    intro j a₁ a₂ ha₁ ha₂ hfst
    let u₁ : (i : {i : Fin d // i ≠ k}) → Fq × Fpˣ := fun i ↦ if i = j then a₁ else u₀ i
    let u₂ : (i : {i : Fin d // i ≠ k}) → Fq × Fpˣ := fun i ↦ if i = j then a₂ else u₀ i
    have hm₁ := mem_projNormEdges_iff.mp (hpatch_mem u₁
      (fun i ↦ by by_cases h : i = j <;> simp [u₁, h, ha₁, hu₀_mem]) hyb₀)
    have hm₂ := mem_projNormEdges_iff.mp (hpatch_mem u₂
      (fun i ↦ by by_cases h : i = j <;> simp [u₂, h, ha₂, hu₀_mem]) hyb₀)
    have hnorm_eq :
        Algebra.norm Fp (∑ i : Fin d, algebraMap Fq Fq' (patch u₁ yb₀ i).1 * α i) =
          Algebra.norm Fp (∑ i : Fin d, algebraMap Fq Fq' (patch u₂ yb₀ i).1 * α i) := by
      congr 2; funext i
      by_cases h : i = k
      · subst h; simp [patch]
      · by_cases hij : (⟨i, h⟩ : {i : Fin d // i ≠ k}) = j <;>
          simp [patch, h, u₁, u₂, hij, hfst]
    have hunit_eq : ∏ i : Fin d, (patch u₁ yb₀ i).2 = ∏ i : Fin d, (patch u₂ yb₀ i).2 :=
      Units.val_inj.mp (hm₁.2.symm.trans (hnorm_eq.trans hm₂.2))
    rw [hpatch_prod u₁ yb₀, hpatch_prod u₂ yb₀] at hunit_eq
    have hprod_eq := mul_right_cancel hunit_eq
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (u₁ i).2) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (u₂ i).2) (Finset.mem_univ j)] at hprod_eq
    have htail : (∏ i ∈ Finset.univ.erase j, (u₁ i).2) =
        ∏ i ∈ Finset.univ.erase j, (u₂ i).2 :=
      Finset.prod_congr rfl fun i hi ↦ by simp [u₁, u₂, (Finset.mem_erase.mp hi).1]
    rw [htail] at hprod_eq
    exact Prod.ext hfst (by simpa [u₁, u₂] using mul_right_cancel hprod_eq)
  let UType := (j : {j : Fin d // j ≠ k}) → {x : Fq × Fpˣ // x ∈ A j}
  let u₀T : UType := fun j ↦ ⟨u₀ j, hu₀_mem j⟩
  have hU_fst_inj : ∀ u₁ u₂ : UType, (fun j ↦ (u₁ j).1.1) = (fun j ↦ (u₂ j).1.1) → u₁ = u₂ :=
    fun u₁ u₂ hfst ↦ funext fun j ↦
      Subtype.ext (hA_fst_inj j (u₁ j).1 (u₂ j).1 (u₁ j).2 (u₂ j).2 (congr_fun hfst j))
  let ω (u : UType) : Fq' :=
    ∑ j : {j : Fin d // j ≠ k}, (α j.1 / α k) * algebraMap Fq Fq' (u j).1.1
  have hω_eq_form : ∀ (u : UType) (yb : Fq × Fpˣ),
      ω u = galoisLinearForm α k (fun i ↦ (patch (fun j ↦ (u j).1) yb i).1) := by
    intro u yb
    rw [galoisLinearForm_def, Finset.sum_subtype (Finset.univ.erase k)
      (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))]
    exact Fintype.sum_congr _ _ fun j ↦ by simp [patch, j.2]
  have hω_sep : ∀ (p₁ p₂ : UType × Gal(Fq'/Fq)),
      p₁.2 (ω p₁.1) = p₂.2 (ω p₂.1) → p₁ = p₂ := by
    rintro ⟨u₁, g₁⟩ ⟨u₂, g₂⟩ heq
    by_cases hg : g₁ = g₂
    · subst hg
      have hdiff : ∑ j : {j : Fin d // j ≠ k},
          ((u₁ j).1.1 - (u₂ j).1.1) • (α j.1 / α k) = 0 := by
        calc ∑ j : {j : Fin d // j ≠ k}, ((u₁ j).1.1 - (u₂ j).1.1) • (α j.1 / α k)
            = ∑ j : {j : Fin d // j ≠ k},
                ((α j.1 / α k) * algebraMap Fq Fq' (u₁ j).1.1 -
                  (α j.1 / α k) * algebraMap Fq Fq' (u₂ j).1.1) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, map_sub]; ring
          _ = ω u₁ - ω u₂ := by rw [Finset.sum_sub_distrib]
          _ = 0 := sub_eq_zero.mpr (g₁.injective heq)
      have hcoord := Fintype.linearIndependent_iff.mp (hα.div_linearIndependent hd k) _ hdiff
      exact Prod.ext (hU_fst_inj u₁ u₂ (funext fun j ↦ sub_eq_zero.mp (hcoord j))) rfl
    · have hmul_ne : g₁⁻¹ * g₂ ≠ 1 := fun h1 ↦ hg (by
        calc g₁ = g₁ * (g₁⁻¹ * g₂) := by rw [h1, mul_one]
          _ = g₂ := by group)
      have heq' : ω u₁ = (g₁⁻¹ * g₂) (ω u₂) := by
        calc ω u₁ = g₁⁻¹ (g₁ (ω u₁)) := by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; simp
          _ = (g₁⁻¹ * g₂) (ω u₂) := by rw [heq]; rfl
      have hm₁ := (mem_projNormEdges_iff.mp
        (hpatch_mem (fun j ↦ (u₁ j).1) (fun j ↦ (u₁ j).2) hyb₀)).1
      have hm₂ := (mem_projNormEdges_iff.mp
        (hpatch_mem (fun j ↦ (u₂ j).1) (fun j ↦ (u₂ j).2) hyb₀)).1
      rw [hω_eq_form u₁ yb₀, hω_eq_form u₂ yb₀] at heq'
      exact False.elim ((isGaloisSeparated_iff α ℱ).mp hℱ k (g₁⁻¹ * g₂) hmul_ne _ hm₁ _ hm₂ heq')
  have hnorm_factor : ∀ (u : UType) {yb : Fq × Fpˣ}, yb ∈ Y →
      Algebra.norm Fp (α k) * Algebra.norm Fp (ω u + algebraMap Fq Fq' yb.1) =
        ((∏ j : {j : Fin d // j ≠ k}, (u j).1.2) * yb.2 : Fpˣ) := by
    intro u yb hyb
    let uf : (j : {j : Fin d // j ≠ k}) → Fq × Fpˣ := fun j ↦ (u j).1
    have hmem := mem_projNormEdges_iff.mp (hpatch_mem uf (fun j ↦ (u j).2) hyb)
    have hαk : α k ≠ 0 := hα.ne_zero hd k
    have hlin : ∑ j : Fin d, algebraMap Fq Fq' (patch uf yb j).1 * α j =
        α k * (ω u + algebraMap Fq Fq' yb.1) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin d ↦ algebraMap Fq Fq' (patch uf yb j).1 * α j) (Finset.mem_univ k)]
      have hsum_ne :
          ∑ j ∈ Finset.univ.erase k, algebraMap Fq Fq' (patch uf yb j).1 * α j = α k * ω u := by
        rw [Finset.mul_sum, Finset.sum_subtype (Finset.univ.erase k)
          (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))]
        exact Fintype.sum_congr _ _ fun j ↦ by
          have hpj : (patch uf yb j.1).1 = (u j).1.1 := by simp [patch, j.2, uf]
          rw [hpj, ← mul_assoc, mul_div_cancel₀ _ hαk, mul_comm]
      rw [show algebraMap Fq Fq' (patch uf yb k).1 * α k = α k * algebraMap Fq Fq' yb.1 by
        simp [patch, mul_comm], hsum_ne]
      ring
    rw [← map_mul, ← hlin, hmem.2, hpatch_prod]
  have hsum_ne_zero : ∀ yb ∈ Y, algebraMap Fq Fq' yb.1 + ω u₀T ≠ 0 := fun yb hyb hzero ↦ by
    have hfac := hnorm_factor u₀T hyb
    rw [add_comm (ω u₀T) _, hzero, Algebra.norm_zero (R := Fp) (S := Fq'), mul_zero] at hfac
    exact Units.ne_zero _ hfac.symm
  let κ := Gal(Fq'/Fp)
  let ι := {p : UType × Gal(Fq'/Fq) // p ≠ (u₀T, 1)}
  have hcard_U : Fintype.card UType = m := by
    rw [Fintype.card_pi]; simpa [Fintype.card_coe, m] using hA_prod
  have hcard_ι : Fintype.card ι = (d - 1) * m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, hcard_U, hcard_mid, mul_comm,
      Fintype.card_unique]
  have hcard_le : Fintype.card κ ≤ Fintype.card ι := by
    rw [hcard_top, hcard_ι]
    have hle_mul : (d - 1) * Module.finrank Fp Fq + 1 ≤ (d - 1) * m := by
      have h1 := Nat.mul_le_mul_left (d - 1) (show Module.finrank Fp Fq + 1 ≤ m by omega)
      have hd1 : 1 ≤ d - 1 := by omega
      nlinarith
    omega
  let c (p : ι) (h : κ) : Fq' := h (p.1.2 (ω p.1.1)) - h (ω u₀T)
  have hc_ne : ∀ (p : ι) (h : κ), c p h ≠ 0 := fun p h hz ↦
    p.2 (hω_sep p.1 (u₀T, 1) (h.injective (sub_eq_zero.mp hz)))
  let a (p : ι) (h : κ) : Fq' := - (c p h)⁻¹
  have ha_col : ∀ p₁ p₂ : ι, ∀ h : κ, p₁ ≠ p₂ → a p₁ h ≠ a p₂ h := fun p₁ p₂ h hp heq ↦
    hp (Subtype.ext (hω_sep p₁.1 p₂.1
      (h.injective (sub_left_inj.mp (inv_injective (neg_inj.mp heq))))))
  let b (p : ι) : Fq' :=
    (∏ h : κ, (c p h)⁻¹) * algebraMap Fp Fq'
      ((((∏ j : {j : Fin d // j ≠ k}, (p.1.1 j).1.2) *
          (∏ j : {j : Fin d // j ≠ k}, (u₀T j).1.2)⁻¹ : Fpˣ) : Fp))
  let z (yb : Y) (h : κ) : Fq' := h ((algebraMap Fq Fq' yb.1.1 + ω u₀T)⁻¹)
  have hz_inj : Set.InjOn z (Y.attach : Finset Y) := fun yb₁ _ yb₂ _ hzeq ↦ by
    have h1 := congr_fun hzeq (1 : κ); simp only [z] at h1
    exact Subtype.ext (hY_fst_inj yb₁.1 yb₁.2 yb₂.1 yb₂.2
      ((algebraMap Fq Fq').injective (add_right_cancel (inv_injective h1))))
  have hprod_norm_shift : ∀ (u : UType) (g : Gal(Fq'/Fq)) {yb : Fq × Fpˣ}, yb ∈ Y →
      (∏ h : κ, (h (g (ω u)) + h (algebraMap Fq Fq' yb.1))) =
        algebraMap Fp Fq' (Algebra.norm Fp (α k))⁻¹ *
          algebraMap Fp Fq' (((∏ j : {j : Fin d // j ≠ k}, (u j).1.2) * yb.2 : Fpˣ) : Fp) := by
    intro u g yb hyb
    have hmap_norm_ne : algebraMap Fp Fq' (Algebra.norm Fp (α k)) ≠ 0 := by
      simpa using (algebraMap Fp Fq').injective.ne (Algebra.norm_ne_zero_iff.mpr (hα.ne_zero hd k))
    have hmap := congrArg (algebraMap Fp Fq') (hnorm_factor u hyb)
    rw [map_mul, Algebra.norm_eq_prod_automorphisms (K := Fp) (L := Fq'),
      Algebra.norm_eq_prod_automorphisms (K := Fp) (L := Fq')] at hmap
    let g' : κ := g.restrictScalars Fp
    have hg'_y : g' (algebraMap Fq Fq' yb.1) = algebraMap Fq Fq' yb.1 := by
      change (g.restrictScalars Fp) (algebraMap Fq Fq' yb.1) = algebraMap Fq Fq' yb.1
      rw [AlgEquiv.restrictScalars_apply Fp g, g.commutes]
    have hreindex : (∏ σ : κ, σ (ω u + algebraMap Fq Fq' yb.1)) =
        ∏ h : κ, (h (g (ω u)) + h (algebraMap Fq Fq' yb.1)) := by
      symm
      refine Fintype.prod_equiv (Equiv.mulRight g') _ _ fun h ↦ ?_
      change h (g (ω u)) + h (algebraMap Fq Fq' yb.1) = (h * g') (ω u + algebraMap Fq Fq' yb.1)
      rw [AlgEquiv.mul_apply, map_add, AlgEquiv.restrictScalars_apply Fp g, hg'_y, map_add]
    have hmap' : (∏ σ : κ, σ (α k)) * ∏ h : κ, (h (g (ω u)) + h (algebraMap Fq Fq' yb.1)) =
        algebraMap Fp Fq' (((∏ j : {j : Fin d // j ≠ k}, (u j).1.2) * yb.2 : Fpˣ) : Fp) := by
      rw [← hreindex]; exact hmap
    rw [map_inv₀]
    calc ∏ h : κ, (h (g (ω u)) + h (algebraMap Fq Fq' yb.1))
        = (algebraMap Fp Fq' (Algebra.norm Fp (α k)))⁻¹ *
            ((∏ σ : κ, σ (α k)) * ∏ h : κ, (h (g (ω u)) + h (algebraMap Fq Fq' yb.1))) := by
          rw [← Algebra.norm_eq_prod_automorphisms (K := Fp) (L := Fq'), ← mul_assoc,
            inv_mul_cancel₀ hmap_norm_ne, one_mul]
      _ = (algebraMap Fp Fq' (Algebra.norm Fp (α k)))⁻¹ *
            algebraMap Fp Fq' (((∏ j : {j : Fin d // j ≠ k}, (u j).1.2) * yb.2 : Fpˣ) : Fp) := by
          rw [hmap']
  have hz_sol : ∀ yb ∈ Y.attach, ∀ p : ι, (∏ h : κ, (z yb h - a p h)) = b p := by
    intro yb _ p
    have hyb : yb.1 ∈ Y := yb.2
    have hsum0 : algebraMap Fq Fq' yb.1.1 + ω u₀T ≠ 0 := hsum_ne_zero yb.1 hyb
    have h1 := hprod_norm_shift p.1.1 p.1.2 hyb
    have h0 := hprod_norm_shift u₀T (1 : Gal(Fq'/Fq)) hyb
    have hdiv :
        (∏ h : κ, (h (p.1.2 (ω p.1.1)) + h (algebraMap Fq Fq' yb.1.1))) /
          (∏ h : κ, (h (ω u₀T) + h (algebraMap Fq Fq' yb.1.1))) =
        algebraMap Fp Fq' ((((∏ j : {j : Fin d // j ≠ k}, (p.1.1 j).1.2) *
            (∏ j : {j : Fin d // j ≠ k}, (u₀T j).1.2)⁻¹ : Fpˣ) : Fp)) := by
      have h0' : (∏ h : κ, (h (ω u₀T) + h (algebraMap Fq Fq' yb.1.1))) =
          algebraMap Fp Fq' (Algebra.norm Fp (α k))⁻¹ * algebraMap Fp Fq'
            (((∏ j : {j : Fin d // j ≠ k}, (u₀T j).1.2) * yb.1.2 : Fpˣ) : Fp) := by
        simpa using h0
      have hinv_ne : algebraMap Fp Fq' (Algebra.norm Fp (α k))⁻¹ ≠ 0 := by
        rw [map_inv₀]; exact inv_ne_zero (by
          simpa using (algebraMap Fp Fq').injective.ne
            (Algebra.norm_ne_zero_iff.mpr (hα.ne_zero hd k)))
      rw [h1, h0', mul_div_mul_left _ _ hinv_ne, ← map_div₀]
      congr 1
      have hfp_yb : ((yb.1.2 : Fpˣ) : Fp) ≠ 0 := Units.ne_zero _
      have hfp_u0 : ((∏ j : {j : Fin d // j ≠ k}, (u₀T j).1.2 : Fpˣ) : Fp) ≠ 0 := Units.ne_zero _
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [hfp_yb, hfp_u0]
    have hprod_factor :
        (∏ h : κ, (h (p.1.2 (ω p.1.1)) + h (algebraMap Fq Fq' yb.1.1))) /
          (∏ h : κ, (h (ω u₀T) + h (algebraMap Fq Fq' yb.1.1))) =
        (∏ h : κ, c p h) * (∏ h : κ, (z yb h - a p h)) := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      refine Fintype.prod_congr _ _ fun h ↦ ?_
      have hden : h (ω u₀T) + h (algebraMap Fq Fq' yb.1.1) ≠ 0 := by
        rw [← map_add, add_comm]; exact (map_ne_zero_iff h h.injective).mpr hsum0
      have hz_eq : z yb h = (h (ω u₀T) + h (algebraMap Fq Fq' yb.1.1))⁻¹ := by
        simp [z, map_inv₀, map_add, add_comm]
      have hdiff_ne : h (p.1.2 (ω p.1.1)) - h (ω u₀T) ≠ 0 := hc_ne p h
      have hfac_id :
          (h (p.1.2 (ω p.1.1)) + h (algebraMap Fq Fq' yb.1.1)) /
            (h (ω u₀T) + h (algebraMap Fq Fq' yb.1.1)) =
          (h (p.1.2 (ω p.1.1)) - h (ω u₀T)) *
            ((h (ω u₀T) + h (algebraMap Fq Fq' yb.1.1))⁻¹ +
              (h (p.1.2 (ω p.1.1)) - h (ω u₀T))⁻¹) := by field_simp [hden, hdiff_ne]; ring
      change (h (p.1.2 (ω p.1.1)) + h (algebraMap Fq Fq' yb.1.1)) /
          (h (ω u₀T) + h (algebraMap Fq Fq' yb.1.1)) = c p h * (z yb h - -(c p h)⁻¹)
      rw [hz_eq, sub_neg_eq_add]; exact hfac_id
    have hprod_c_ne : (∏ h : κ, c p h) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦ hc_ne p h
    rw [hprod_factor] at hdiv
    calc ∏ h : κ, (z yb h - a p h)
        = (∏ h : κ, c p h)⁻¹ * ((∏ h : κ, c p h) * ∏ h : κ, (z yb h - a p h)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hprod_c_ne, one_mul]
      _ = (∏ h : κ, (c p h)⁻¹) * algebraMap Fp Fq'
            ((((∏ j : {j : Fin d // j ≠ k}, (p.1.1 j).1.2) *
                (∏ j : {j : Fin d // j ≠ k}, (u₀T j).1.2)⁻¹ : Fpˣ) : Fp)) := by
          rw [hdiv, Finset.prod_inv_distrib]
      _ = b p := rfl
  have hkrs := card_solutions_krs_rect_le_factorial hcard_le a b ha_col (Y.attach.image z)
    fun x hx p ↦ by rcases Finset.mem_image.mp hx with ⟨yb, hyb, rfl⟩; exact hz_sol yb hyb p
  rwa [Finset.card_image_of_injOn hz_inj, Finset.card_attach, hcard_top] at hkrs

/-! ### 3. Prime-Family Construction and Main Theorems -/

private lemma two_mul_sub_two_le_pow_pred_of_prod {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime)
    {s : Fin d → ℕ} (hs : ∀ i, 2 ≤ s i) :
    2 * d * (d - 2) ≤ p ^ ((∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) - 1) := by
  have hprod_ge : 2 ^ (d - 1) ≤ ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ := by
    calc 2 ^ (d - 1) = ∏ _i : Fin (d - 1), 2 := by simp
      _ ≤ ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ :=
        Finset.prod_le_prod fun i _ ↦ hs ⟨i.1, by omega⟩
  exact two_mul_sub_two_le_pow_pred hd hp hprod_ge

/-- Prime-family construction for the projectivized norm hypergraph (Section 2.2):
for every `d ≥ 2`, `s : Fin d → ℕ` with `∀ i, 2 ≤ s i`,
`((d - 1) * (∏_{i < d - 1} s_i - 1))! + 1 ≤ s_{d - 1}`, and prime `p`, there exists a
`K^{(d)}_{s_1, …, s_d}`-free `d`-uniform hypergraph on `≤ d * p ^ m` vertices
(`m = ∏_{i < d - 1} s_i`) with at least
`(p ^ m) ^ (d - 1 / m) / (2 ^ d * (d - 1) ^ d)` hyperedges. -/
theorem exists_projNorm_free_hypergraph_of_prime {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hsd : ((d - 1) * ((∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) - 1)).factorial + 1 ≤
      s ⟨d - 1, by omega⟩)
    {p : ℕ} (hp : p.Prime) :
    let m : ℕ := ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (H : TauCeti.UniformHypergraph d V),
      Fintype.card V ≤ d * p ^ m ∧
      ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds H ∧
      ((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ)) / ((2 : ℝ) ^ d * ((d - 1 : ℕ) : ℝ) ^ d) ≤
        (#H.edges : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (d - 1) := ⟨by omega⟩
  let m : ℕ := ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩
  have hm_ge2 : 2 ≤ m := two_le_prod_init hd hs
  have hm_sub_ne : m - 1 ≠ 0 := by omega
  let Fp := ZMod p
  let Fq := BaseField p (m - 1)
  let _ : Fintype Fq := Fintype.ofFinite Fq
  have hfinrank_Fq : Module.finrank Fp Fq = m - 1 := GaloisField.finrank p hm_sub_ne
  have hcard_Fq : Fintype.card Fq = p ^ (m - 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (m - 1) hm_sub_ne]
  obtain ⟨α, hα⟩ := exists_isPairwiseBasis_extField p (m - 1) d (by omega) hd
  obtain ⟨ℱ, hℱ_sep, hℱ_ne, hℱ_card⟩ := exists_isGaloisSeparated_card_ge hd hα
    (hcard_Fq ▸ two_mul_sub_two_le_pow_pred_of_prod hd hp hs)
  rw [TauCeti.UniformHypergraph.card_edges_partiteHypergraph] at hℱ_card
  let H := projNormHypergraph Fp α ℱ
  refine ⟨Σ _ : Fin d, Fq × Fpˣ, inferInstance, inferInstance, H, ?_, ?_, ?_⟩
  · have hcard_V : Fintype.card (Σ _ : Fin d, Fq × Fpˣ) = d * p ^ (m - 1) * (p - 1) := by
      rw [Fintype.card_sigma, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        Fintype.card_prod, hcard_Fq, ZMod.card_units]; ring
    have hmul_le : p ^ (m - 1) * (p - 1) ≤ p ^ m :=
      (Nat.mul_le_mul_left _ (Nat.sub_le p 1)).trans_eq
        (by rw [← pow_succ, show m - 1 + 1 = m by omega])
    calc Fintype.card (Σ _ : Fin d, Fq × Fpˣ)
        = d * (p ^ (m - 1) * (p - 1)) := by rw [hcard_V, mul_assoc]
      _ ≤ d * p ^ m := Nat.mul_le_mul_left d hmul_le
  · exact not_embeds_completeMultipartite_projNormHypergraph hd Fp hα hℱ_sep s hs
      (by rwa [hfinrank_Fq]) (by rw [hfinrank_Fq])
  · have hedges_exact : #H.edges = #ℱ * (p - 1) ^ (d - 1) := by
      simpa [H, Fp, ZMod.card] using card_edges_projNormHypergraph (by omega) Fp α ℱ hℱ_ne
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_half : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
      have hp2_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]; linarith
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hden_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) ^ d := by positivity
    have hℱ_real : ((p : ℝ) ^ (m - 1)) ^ d ≤ (2 * ((d - 1 : ℕ) : ℝ) ^ d) * (#ℱ : ℝ) := by
      have h1 := (div_le_iff₀ hden_pos).mp hℱ_card
      rwa [show (Fintype.card Fq : ℝ) = (p : ℝ) ^ (m - 1) by rw [hcard_Fq]; push_cast; rfl,
        mul_comm] at h1
    have hrpow_eq : ((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ)) =
        ((p : ℝ) ^ (m - 1)) ^ d * (p : ℝ) ^ (d - 1) := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      calc ((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ))
          = ((p : ℝ) ^ m) ^ (d : ℝ) / ((p : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
            Real.rpow_sub (by positivity) _ _
        _ = ((p : ℝ) ^ m) ^ d / (p : ℝ) := by
            rw [Real.rpow_natCast, ← Real.rpow_natCast_mul hp_pos.le m (1 / (m : ℝ)),
              mul_one_div_cancel hm_ne, Real.rpow_one]
        _ = ((p : ℝ) ^ (m - 1) * (p : ℝ)) ^ d / (p : ℝ) := by
            rw [← pow_succ, show m - 1 + 1 = m by omega]
        _ = ((p : ℝ) ^ (m - 1)) ^ d * ((p : ℝ) ^ d / (p : ℝ)) := by rw [mul_pow]; ring
        _ = ((p : ℝ) ^ (m - 1)) ^ d * (p : ℝ) ^ (d - 1) := by
            rw [show (p : ℝ) ^ d = (p : ℝ) ^ (d - 1) * (p : ℝ) by
              rw [← pow_succ, show d - 1 + 1 = d by omega], mul_div_cancel_right₀ _ hp_pos.ne']
    have hp_pow_le : (p : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * ((p - 1 : ℕ) : ℝ) ^ (d - 1) := by
      calc (p : ℝ) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * ((p : ℝ) / 2) ^ (d - 1) := by
            rw [← mul_pow]; ring_nf
        _ ≤ (2 : ℝ) ^ (d - 1) * ((p - 1 : ℕ) : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp_half _) (by positivity)
    have hedges_real : (#H.edges : ℝ) = (#ℱ : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (d - 1) := by
      rw [hedges_exact]; push_cast; rfl
    have hden_out_pos : (0 : ℝ) < (2 : ℝ) ^ d * ((d - 1 : ℕ) : ℝ) ^ d := by positivity
    rw [div_le_iff₀ hden_out_pos, hrpow_eq, hedges_real]
    calc ((p : ℝ) ^ (m - 1)) ^ d * (p : ℝ) ^ (d - 1)
        ≤ ((2 * ((d - 1 : ℕ) : ℝ) ^ d) * (#ℱ : ℝ)) *
            ((2 : ℝ) ^ (d - 1) * ((p - 1 : ℕ) : ℝ) ^ (d - 1)) :=
          mul_le_mul hℱ_real hp_pow_le (by positivity) (by positivity)
      _ = (#ℱ : ℝ) * ((p - 1 : ℕ) : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d * ((d - 1 : ℕ) : ℝ) ^ d) := by
          rw [show (2 : ℝ) ^ d = (2 : ℝ) * (2 : ℝ) ^ (d - 1) by
            rw [← pow_succ', show d - 1 + 1 = d by omega]]; ring

private lemma projNorm_prime_family {d : ℕ} (hd : 2 ≤ d) (s : Fin d → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hsd : ((d - 1) * ((∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) - 1)).factorial + 1 ≤
      s ⟨d - 1, by omega⟩) :
    let m := ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩
    let c : ℝ := 1 / ((2 : ℝ) ^ d * ((d - 1 : ℕ) : ℝ) ^ d)
    1 ≤ m ∧ 0 < c ∧ ∀ p : ℕ, p.Prime → 2 ≤ p →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : TauCeti.UniformHypergraph d V),
        Fintype.card V ≤ d * p ^ m ∧
        ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds H ∧
        c * ((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ)) ≤ (#H.edges : ℝ) := by
  have hm_pos : 1 ≤ ∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ := by
    have := two_le_prod_init hd hs; omega
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  refine ⟨hm_pos, by positivity, fun p hp _ ↦ ?_⟩
  obtain ⟨V, _, _, H, hV, hfree, hedges⟩ := exists_projNorm_free_hypergraph_of_prime hd s hs hsd hp
  exact ⟨V, inferInstance, inferInstance, H, hV, hfree, by simpa [div_eq_inv_mul] using hedges⟩

/-- **Theorem 2**: For all `d ≥ 2` and `s : Fin d → ℕ` with `∀ i, 2 ≤ s i` and
`s_{d - 1} ≥ ((d - 1) * (∏_{i < d - 1} s_i - 1))! + 1`, there exists a sequence of
`K^{(d)}_{s_1, …, s_d}`-free `d`-uniform hypergraphs `H N` on `N` vertices with
`N ^ (d - 1 / ∏_{i < d - 1} s_i) = O(#(H N).edges)` (equivalently
`#(H N).edges = Ω(N ^ (d - 1 / ∏_{i < d - 1} s_i))`). -/
theorem exists_completeMultipartite_free_hypergraph_rpow_isBigO {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hsd : ((d - 1) * ((∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) - 1)).factorial + 1 ≤
      s ⟨d - 1, by omega⟩) :
    ∃ H : (N : ℕ) → TauCeti.UniformHypergraph d (Fin N),
      (∀ N : ℕ, ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds (H N)) ∧
      (fun N : ℕ ↦
        (N : ℝ) ^ ((d : ℝ) - 1 / (∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ)))) =O[Filter.atTop]
        (fun N : ℕ ↦ (#(H N).edges : ℝ)) := by
  obtain ⟨hm_pos, hc_pos, hfam⟩ := projNorm_prime_family hd s hs hsd
  rw [← (show ((∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ : ℕ) : ℝ) =
      ∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ) by push_cast; rfl)]
  exact exists_free_hypergraph_family_rpow_isBigO_of_prime_family hd
    (TauCeti.UniformHypergraph.completeMultipartite s)
    (not_embeds_completeMultipartite_empty s (fun i ↦ by have := hs i; omega))
    hm_pos (by omega : 1 ≤ d) hc_pos (P₀ := 2) hfam

/-- **Abstract `Θ`-asymptotics (Abstract & Section 2.2)**:
For `d ≥ 2` and `s : Fin d → ℕ` satisfying `∀ i, 2 ≤ s i` and
`s_{d - 1} ≥ ((d - 1) * (∏_{i < d - 1} s_i - 1))! + 1`, the Turán number satisfies
`ex_d(n, K^{(d)}_{s_1, …, s_d}) = Θ(n ^ (d - 1 / ∏_{i < d - 1} s_i))`. -/
theorem singleTuranNumber_completeMultipartite_isTheta_of_proj_factorial_bound {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hsd : ((d - 1) * ((∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) - 1)).factorial + 1 ≤
      s ⟨d - 1, by omega⟩) :
    (fun n : ℕ ↦
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite s) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ ((d : ℝ) - 1 / (∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ)))) := by
  have hupper :=
    singleTuranNumber_completeMultipartite_isBigO hd s (fun i ↦ by have := hs i; omega)
  obtain ⟨hm_pos, hc_pos, hfam⟩ := projNorm_prime_family hd s hs hsd
  have hlower := rpow_isBigO_singleTuranNumber_of_prime_family hd
    (TauCeti.UniformHypergraph.completeMultipartite s)
    hm_pos (by omega : 1 ≤ d) hc_pos (P₀ := 2) hfam
  rw [show ((∏ i : Fin (d - 1), s ⟨i.1, by omega⟩ : ℕ) : ℝ) =
      ∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ) by push_cast; rfl] at hlower
  exact hupper.antisymm hlower

/-- **Theorem 1**: For all `d ≥ 2` and `s₁, …, s_{d - 1} ≥ 2`, there exists
`C > 0` depending only on `s₁, …, s_{d - 1}` (explicitly
`C = ((d - 1) * (∏_{i < d - 1} s_i - 1))! + 1`) such that for every `s : Fin d → ℕ` extending
`sInit` with `s_{d - 1} ≥ C`,
`ex_d(n, K^{(d)}_{s_1, …, s_d}) = Θ(n ^ (d - 1 / ∏_{i < d - 1} s_i))`. -/
theorem exists_threshold_singleTuranNumber_completeMultipartite_isTheta {d : ℕ} (hd : 2 ≤ d)
    (sInit : Fin (d - 1) → ℕ) (hsInit : ∀ i, 2 ≤ sInit i) :
    ∃ C : ℕ, 0 < C ∧ ∀ s : Fin d → ℕ,
      (∀ i : Fin (d - 1), s ⟨i.1, by omega⟩ = sInit i) →
      C ≤ s ⟨d - 1, by omega⟩ →
      (fun n : ℕ ↦
        (TauCeti.UniformHypergraph.singleTuranNumber
          (TauCeti.UniformHypergraph.completeMultipartite s) n : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦
          (n : ℝ) ^ ((d : ℝ) - 1 / (∏ i : Fin (d - 1), (sInit i : ℝ)))) := by
  let C : ℕ := ((d - 1) * ((∏ i : Fin (d - 1), sInit i) - 1)).factorial + 1
  refine ⟨C, Nat.succ_pos _, fun s hinit hlast ↦ ?_⟩
  have hprod_eq : (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) = ∏ i : Fin (d - 1), sInit i :=
    Finset.prod_congr rfl fun i _ ↦ hinit i
  have hprod_real :
      (∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ)) = ∏ i : Fin (d - 1), (sInit i : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hinit i]
  have hs : ∀ i : Fin d, 2 ≤ s i := fun i ↦ by
    by_cases hi : i.1 < d - 1
    · rw [show s i = sInit ⟨i.1, hi⟩ by simpa using hinit ⟨i.1, hi⟩]; exact hsInit ⟨i.1, hi⟩
    · have hi_eq : i = ⟨d - 1, by omega⟩ :=
        Fin.ext (by have := i.2; have := Nat.le_of_not_lt hi; change i.1 = d - 1; omega)
      rw [hi_eq]
      have hfac := Nat.factorial_pos ((d - 1) * ((∏ i : Fin (d - 1), sInit i) - 1))
      have hs_ge : C ≤ s ⟨d - 1, by omega⟩ := hlast
      dsimp [C] at hs_ge
      omega
  have hsd : ((d - 1) * ((∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) - 1)).factorial + 1 ≤
      s ⟨d - 1, by omega⟩ := by rwa [hprod_eq]
  simpa [hprod_real] using
    singleTuranNumber_completeMultipartite_isTheta_of_proj_factorial_bound hd s hs hsd

/-- **Alon–Rónyai–Szabó `d = 2` Zarankiewicz recovery (lines 80 & 106)**:
For `s₁ ≥ 2` and `s₂ ≥ (s₁ - 1)! + 1`,
`ex_2(n, K_{s₁, s₂}) = Θ(n ^ (2 - 1 / s₁))`. -/
theorem singleTuranNumber_bipartite_isTheta_of_factorial_bound {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁)
    (hs₂ : (s₁ - 1).factorial + 1 ≤ s₂) :
    (fun n : ℕ ↦
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite ![s₁, s₂]) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - 1 / (s₁ : ℝ))) := by
  let s : Fin 2 → ℕ := ![s₁, s₂]
  have hs : ∀ i : Fin 2, 2 ≤ s i := fun i ↦ by
    fin_cases i
    · exact hs₁
    · have hfac := Nat.factorial_pos (s₁ - 1); dsimp [s]; omega
  have hsd : ((2 - 1) * ((∏ i : Fin 1, s ⟨i.1, by omega⟩) - 1)).factorial + 1 ≤
      s ⟨2 - 1, by omega⟩ := by simpa [s, Fin.prod_univ_one] using hs₂
  simpa [s, Fin.prod_univ_one] using
    singleTuranNumber_completeMultipartite_isTheta_of_proj_factorial_bound (le_refl 2) s hs hsd

/-- **Intended-domain witness (`d = 2`, `K_{3, 3}`)**:
`ex_2(n, K_{3, 3}) = Θ(n ^ (5 / 3))`. -/
theorem singleTuranNumber_bipartite_three_three_isTheta :
    (fun n : ℕ ↦
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite ![3, 3]) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((5 : ℝ) / 3)) := by
  have h := singleTuranNumber_bipartite_isTheta_of_factorial_bound (s₁ := 3) (s₂ := 3)
    (by norm_num) (by decide)
  norm_num at h; exact h

/-- **Intended-domain witness (`d = 3`, `K^{(3)}_{2, 2, 721}`)**:
since `((3 - 1) * (2 * 2 - 1))! + 1 = 6! + 1 = 721`,
`ex_3(n, K^{(3)}_{2, 2, 721}) = Θ(n ^ (11 / 4))`. -/
theorem singleTuranNumber_tripartite_two_two_721_isTheta :
    (fun n : ℕ ↦
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite ![2, 2, 721]) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((11 : ℝ) / 4)) := by
  let s : Fin 3 → ℕ := ![2, 2, 721]
  have hs : ∀ i : Fin 3, 2 ≤ s i := fun i ↦ by fin_cases i <;> decide
  have hsd : ((3 - 1) * ((∏ i : Fin 2, s ⟨i.1, by omega⟩) - 1)).factorial + 1 ≤
      s ⟨3 - 1, by omega⟩ := by decide
  have h := singleTuranNumber_completeMultipartite_isTheta_of_proj_factorial_bound (d := 3)
    (by omega) s hs hsd
  have hprod : (∏ i : Fin 2, (s ⟨i.1, by omega⟩ : ℝ)) = 4 := by
    rw [Fin.prod_univ_two]; norm_num [s]
  rw [hprod] at h; norm_num [s] at h; exact h

end Papers.arxiv_2101_00715

end
