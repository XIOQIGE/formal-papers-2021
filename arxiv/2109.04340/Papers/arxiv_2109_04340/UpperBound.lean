module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Antoniadis, Ruben Hoeksma, Sándor
   Kisfaludi-Bak, Kevin Schewior, "Online Search for a Hyperplane in High-Dimensional Euclidean
   Space", arXiv:2109.04340, https://arxiv.org/abs/2109.04340. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2109_04340.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Papers.arxiv_2109_04340.Auxiliary
import Papers.arxiv_2109_04340.Equivalence
import Papers.arxiv_2109_04340.LowerBound

/-!
# Upper Bound via the Scaled Cross-Polytope (Section 4, Lemmas 5–6 & Theorem 2)

This module formalizes Section 4 (`lem:visibility`, `lem:hamiltonian`, and `thm:upper`) of
Antoniadis, Hoeksma, Kisfaludi-Bak, and Schewior, *"Online Search for a Hyperplane in
High-Dimensional Euclidean Space"* (`arXiv:2109.04340`), together with `d = 1` sharpness
counterexamples and the combined `Ω(d) ∩ O(d^{3/2})` hyperplane search bounds.

## Main definitions

- `Papers.arxiv_2109_04340.crossPolytopeVertex`, `crossPolytopeVertices`: the `2 * d` signed
  axis vertices `±√d · e_i` of the scaled cross-polytope `C̄^d`.

## Main results

- `Papers.arxiv_2109_04340.scaledCrossPolytope_eq_convexHull_vertices`,
  `isPolytope_scaledCrossPolytope`, `extremePoints_scaledCrossPolytope`: exact V-polytope and
  extreme-point characterization of `C̄^d`.
- `Papers.arxiv_2109_04340.polytopeGraph_scaledCrossPolytope_adj_iff`: for `d ≥ 2`, the
  `1`-skeleton `G(C̄^d)` is the cocktail party graph (two vertices are adjacent iff they lie on
  distinct coordinate axes).
- `Papers.arxiv_2109_04340.lem_visibility`: Lemma 5 (`lem:visibility`) — every `p ∈ S^{d-1}` is
  seen by some vertex of `C̄^d`.
- `Papers.arxiv_2109_04340.lem_hamiltonian`: Lemma 6 (`lem:hamiltonian`) — for `d ≥ 2`,
  `G(C̄^d)` is Hamiltonian (with `lem_hamiltonian_not_dim_one` showing it fails for `d = 1`).
- `Papers.arxiv_2109_04340.thm_upper`: Theorem 2 (`thm:upper`) — for `d ≥ 2`, there exists a
  closed curve inspecting `S^{d-1}` of exact arc length `(2 * d)^(3/2)` (with
  `thm_upper_counterexample_dim_one` showing every closed inspecting curve in `ℝ¹` has length
  `≥ 4 > 2^(3/2)`).
- `Papers.arxiv_2109_04340.hyperplaneSearch_lower_bound`, `hyperplaneSearch_upper_bound`:
  combined `Ω(d) ∩ O(d^{3/2})` competitive-ratio bounds for the `d`-Dimensional Hyperplane Search
  Problem.
-/

public section

namespace Papers.arxiv_2109_04340

open Set SimpleGraph
open scoped RealInnerProductSpace ENNReal

/-! ### Vertices and 1-Skeleton of the Scaled Cross-Polytope `C̄^d` -/

/-- The signed axis vertex `(±√d) · e_i` of the scaled cross-polytope `C̄^d`. -/
noncomputable def crossPolytopeVertex {d : ℕ} (i : Fin d) (b : Bool) :
    EuclideanSpace ℝ (Fin d) :=
  (if b then Real.sqrt d else -Real.sqrt d) • EuclideanSpace.single i 1

/-- The set of `2 * d` signed axis vertices `{±√d · e_i | i ∈ Fin d}` of `C̄^d`. -/
noncomputable def crossPolytopeVertices (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  range fun p : Fin d × Bool ↦ crossPolytopeVertex p.1 p.2

/-- Coordinate formula for `crossPolytopeVertex i b`. -/
theorem crossPolytopeVertex_apply {d : ℕ} (i j : Fin d) (b : Bool) :
    crossPolytopeVertex i b j = if j = i then (if b then Real.sqrt d else -Real.sqrt d) else 0 := by
  simp only [crossPolytopeVertex, PiLp.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- For `d ≥ 1`, distinct `(i, b) : Fin d × Bool` yield distinct vertices of `C̄^d`. -/
theorem crossPolytopeVertex_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (fun p : Fin d × Bool ↦ crossPolytopeVertex p.1 p.2) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ heq
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hcoord : crossPolytopeVertex i b i = crossPolytopeVertex j c i :=
    congrFun (congrArg WithLp.ofLp heq) i
  simp only [crossPolytopeVertex_apply, ↓reduceIte] at hcoord
  have hij : i = j := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hcoord
    cases b <;> simp at hcoord <;> linarith
  subst hij
  simp only [↓reduceIte] at hcoord
  have hbc : b = c := by
    cases b <;> cases c <;> simp at hcoord ⊢ <;> linarith
  exact Prod.ext rfl hbc

/-- Every vertex `crossPolytopeVertex i b` lies in `scaledCrossPolytope d`. -/
theorem crossPolytopeVertex_mem_scaledCrossPolytope {d : ℕ} (i : Fin d) (b : Bool) :
    crossPolytopeVertex i b ∈ scaledCrossPolytope d := by
  rw [mem_scaledCrossPolytope_iff]
  have hsum : ∑ j : Fin d, |crossPolytopeVertex i b j| = Real.sqrt d := by
    rw [Finset.sum_eq_single i]
    · simp only [crossPolytopeVertex_apply, ↓reduceIte]
      cases b <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    · intro j _ hji
      simp [crossPolytopeVertex_apply, hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  exact hsum.le

/-- For `d ≥ 1`, the scaled cross-polytope `C̄^d` equals the convex hull of its `2 * d` signed axis
vertices. -/
theorem scaledCrossPolytope_eq_convexHull_vertices {d : ℕ} (hd : 1 ≤ d) :
    scaledCrossPolytope d = convexHull ℝ (crossPolytopeVertices d) := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_scaledCrossPolytope_iff] at hx
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    let S : ℝ := ∑ i : Fin d, |x i|
    have hS_le : S ≤ Real.sqrt d := hx
    let i0 : Fin d := ⟨0, hd⟩
    let slack : ℝ := (Real.sqrt d - S) / (2 * Real.sqrt d)
    have hslack_nonneg : 0 ≤ slack := div_nonneg (sub_nonneg.mpr hS_le) (by positivity)
    let μ : Fin d × Bool → ℝ := fun p ↦
      (if p.2 then max (x p.1) 0 else max (-x p.1) 0) / Real.sqrt d +
        if p.1 = i0 then slack else 0
    have hμ_nonneg : ∀ p : Fin d × Bool, 0 ≤ μ p := fun ⟨i, b⟩ ↦ by
      have h1 : 0 ≤ (if b then max (x i) 0 else max (-x i) 0) / Real.sqrt d := by
        cases b <;> exact div_nonneg (le_max_right _ _) hsqrt_pos.le
      have h2 : 0 ≤ if i = i0 then slack else 0 := by
        split_ifs
        · exact hslack_nonneg
        · exact le_rfl
      linarith
    have hμ_sum : ∑ p : Fin d × Bool, μ p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      have hpair : ∀ i : Fin d, μ (i, true) + μ (i, false) =
          |x i| / Real.sqrt d + if i = i0 then 2 * slack else 0 := fun i ↦ by
        simp only [μ, ↓reduceIte, Bool.false_eq_true]
        have habs : max (x i) 0 + max (-x i) 0 = |x i| := by
          rcases le_total 0 (x i) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
        have hdiv : max (x i) 0 / Real.sqrt d + max (-x i) 0 / Real.sqrt d =
            |x i| / Real.sqrt d := by
          rw [← add_div, habs]
        split_ifs <;> linarith
      simp_rw [hpair]
      have hite : ∑ i : Fin d, (if i = i0 then 2 * slack else 0) = 2 * slack := by simp
      rw [Finset.sum_add_distrib, ← Finset.sum_div, hite]
      change S / Real.sqrt d + 2 * slack = 1
      simp only [slack]
      field_simp [hsqrt_pos.ne']
      ring
    have hcomb : ∑ p : Fin d × Bool, μ p • crossPolytopeVertex p.1 p.2 = x := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : Fin d,
          μ (i, true) * (crossPolytopeVertex i true).ofLp j +
            μ (i, false) * (crossPolytopeVertex i false).ofLp j =
          if j = i then (μ (i, true) - μ (i, false)) * Real.sqrt d else 0 := fun i ↦ by
        have h1 := crossPolytopeVertex_apply i j true
        have h2 := crossPolytopeVertex_apply i j false
        change μ (i, true) * crossPolytopeVertex i true j +
            μ (i, false) * crossPolytopeVertex i false j = _
        rw [h1, h2]
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, Bool.false_eq_true]; ring
        · simp [hji]
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Bool.false_eq_true, μ]
        have hdiff : max (x j) 0 - max (-x j) 0 = x j := by
          rcases le_total 0 (x j) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
        split_ifs <;>
          · field_simp [hsqrt_pos.ne']
            linarith
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [← hcomb]
    exact (convex_convexHull ℝ (crossPolytopeVertices d)).sum_mem
      (fun p _ ↦ hμ_nonneg p) hμ_sum fun p _ ↦
        subset_convexHull ℝ (crossPolytopeVertices d) ⟨p, rfl⟩
  · refine convexHull_min ?_ (convex_scaledCrossPolytope d)
    rintro _ ⟨⟨i, b⟩, rfl⟩
    exact crossPolytopeVertex_mem_scaledCrossPolytope i b

/-- The scaled cross-polytope `C̄^d` is a polytope (`Cslib.Polyhedra.IsPolytope`). -/
theorem isPolytope_scaledCrossPolytope (d : ℕ) :
    Cslib.Polyhedra.IsPolytope (scaledCrossPolytope d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heq : scaledCrossPolytope 0 = {(0 : EuclideanSpace ℝ (Fin 0))} := by
      ext x
      simp [mem_scaledCrossPolytope_iff, Subsingleton.elim x 0]
    rw [heq]
    exact Cslib.Polyhedra.isPolytope_singleton 0
  · rw [scaledCrossPolytope_eq_convexHull_vertices hd]
    exact Cslib.Polyhedra.isPolytope_convexHull (finite_range _)

/-- The extreme points of `C̄^d` form a finite type. -/
noncomputable instance instFintypeExtremePointsScaledCrossPolytope (d : ℕ) :
    Fintype ((scaledCrossPolytope d).extremePoints ℝ) :=
  (isPolytope_scaledCrossPolytope d).finite_extremePoints.fintype

/-- For `d ≥ 1`, the extreme points of `C̄^d` are precisely the `2 * d` vertices `±√d · e_i`. -/
theorem extremePoints_scaledCrossPolytope {d : ℕ} (hd : 1 ≤ d) :
    (scaledCrossPolytope d).extremePoints ℝ = crossPolytopeVertices d := by
  apply Subset.antisymm
  · rw [scaledCrossPolytope_eq_convexHull_vertices hd]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    refine ⟨crossPolytopeVertex_mem_scaledCrossPolytope i b, ?_⟩
    rintro x hx y hy ⟨a, c, ha, hc, hac, hcomb⟩
    rw [mem_scaledCrossPolytope_iff] at hx hy
    let s : ℝ := if b then 1 else -1
    have hs_abs : |s| = 1 := by cases b <;> simp [s]
    have hs_sq : s * s = 1 := by cases b <;> simp [s]
    have hle : ∀ z : EuclideanSpace ℝ (Fin d), ∑ k : Fin d, |z k| ≤ Real.sqrt d →
        s * z i ≤ Real.sqrt d := fun z hz ↦ by
      calc
        s * z i ≤ |s * z i| := le_abs_self _
        _ = |z i| := by rw [abs_mul, hs_abs, one_mul]
        _ ≤ ∑ k : Fin d, |z k| :=
              Finset.single_le_sum (f := fun k : Fin d ↦ |z k|) (fun k _ ↦ abs_nonneg _)
                (Finset.mem_univ i)
        _ ≤ Real.sqrt d := hz
    have hv_val : s * crossPolytopeVertex i b i = Real.sqrt d := by
      simp only [crossPolytopeVertex_apply, ↓reduceIte]
      cases b <;> simp [s]
    have hlin : a * (s * x i) + c * (s * y i) = Real.sqrt d := by
      have hcoord := congrFun (congrArg WithLp.ofLp hcomb) i
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul] at hcoord
      calc
        a * (s * x i) + c * (s * y i) = s * (a * x i + c * y i) := by ring
        _ = s * crossPolytopeVertex i b i := by rw [hcoord]
        _ = Real.sqrt d := hv_val
    have hxi_eq : s * x i = Real.sqrt d := by
      have hxle := hle x hx
      have hyle := hle y hy
      by_contra hne
      have hlt : s * x i < Real.sqrt d := lt_of_le_of_ne hxle hne
      have h1 : a * (s * x i) < a * Real.sqrt d := mul_lt_mul_of_pos_left hlt ha
      have h2 : c * (s * y i) ≤ c * Real.sqrt d := mul_le_mul_of_nonneg_left hyle hc.le
      have hsum : a * (s * x i) + c * (s * y i) < (a + c) * Real.sqrt d := by linarith
      rw [hac, one_mul] at hsum
      linarith
    have habs_xi : |x i| = Real.sqrt d := by
      have h1 : Real.sqrt d ≤ |x i| := by
        calc
          Real.sqrt d = s * x i := hxi_eq.symm
          _ ≤ |s * x i| := le_abs_self _
          _ = |x i| := by rw [abs_mul, hs_abs, one_mul]
      have h2 : |x i| ≤ Real.sqrt d :=
        (Finset.single_le_sum (f := fun k : Fin d ↦ |x k|) (fun k _ ↦ abs_nonneg _)
          (Finset.mem_univ i)).trans hx
      exact le_antisymm h2 h1
    have hrest : ∑ k ∈ Finset.univ.erase i, |x k| = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin d ↦ |x k|) (Finset.mem_univ i)
      have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase i, |x k| :=
        Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      linarith
    ext k
    rw [crossPolytopeVertex_apply]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      have hxk : x k = s * Real.sqrt d := by
        calc
          x k = (s * s) * x k := by rw [hs_sq, one_mul]
          _ = s * (s * x k) := by ring
          _ = s * Real.sqrt d := by rw [hxi_eq]
      rw [hxk]
      cases b <;> simp [s]
    · simp only [hki, ↓reduceIte]
      have hkmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
      have habs0 : |x k| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (x j))).mp hrest k hkmem
      exact abs_eq_zero.mp habs0

/-- Canonical equivalence between `Fin d × Bool` and the extreme points of `C̄^d` (for `d ≥ 1`). -/
noncomputable def crossPolytopeVertexEquiv {d : ℕ} (hd : 1 ≤ d) :
    Fin d × Bool ≃ (scaledCrossPolytope d).extremePoints ℝ :=
  Equiv.ofBijective
    (fun p ↦ ⟨crossPolytopeVertex p.1 p.2, by
      rw [extremePoints_scaledCrossPolytope hd]
      exact ⟨p, rfl⟩⟩)
    ⟨fun _ _ h ↦ crossPolytopeVertex_injective hd (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
      rw [extremePoints_scaledCrossPolytope hd] at hv
      rcases hv with ⟨p, rfl⟩
      exact ⟨p, rfl⟩⟩

/-- For `d ≥ 2`, two vertices of `C̄^d` are adjacent in the `1`-skeleton `G(C̄^d)` if and only if
they lie on distinct coordinate axes (the cocktail party graph characterization, `main.tex:225`). -/
theorem polytopeGraph_scaledCrossPolytope_adj_iff {d : ℕ} (hd : 2 ≤ d) (p q : Fin d × Bool) :
    (polytopeGraph (scaledCrossPolytope d)).Adj
      (crossPolytopeVertexEquiv (by omega) p) (crossPolytopeVertexEquiv (by omega) q) ↔
      p.1 ≠ q.1 := by
  have hd1 : 1 ≤ d := by omega
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  rw [polytopeGraph_adj_iff]
  change (crossPolytopeVertexEquiv hd1 (i, b) ≠ crossPolytopeVertexEquiv hd1 (j, c) ∧
      Cslib.Polyhedra.IsPolytopeFace (scaledCrossPolytope d)
        (segment ℝ (crossPolytopeVertex i b) (crossPolytopeVertex j c))) ↔ i ≠ j
  constructor
  · rintro ⟨hne, hface⟩ hij
    subst hij
    have hbc : b ≠ c := fun h ↦ hne (by subst h; rfl)
    -- `0` is the midpoint of `u = ±√d e_i` and `-u = ∓√d e_i`, so `0 ∈ segment ℝ u v`.
    have hneg : crossPolytopeVertex i c = -crossPolytopeVertex i b := by
      ext k
      simp only [crossPolytopeVertex_apply, PiLp.neg_apply]
      by_cases hki : k = i
      · subst hki
        cases b <;> cases c <;> simp at hbc ⊢
      · simp [hki]
    have hzero_seg : (0 : EuclideanSpace ℝ (Fin d)) ∈
        segment ℝ (crossPolytopeVertex i b) (crossPolytopeVertex i c) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hneg, smul_neg, add_neg_cancel]
    -- Choose another coordinate axis `k ≠ i` (exists since `d ≥ 2`).
    let k : Fin d := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hki : k ≠ i := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [k] at hval
      split_ifs at hval with hi0
      · simp at hval; omega
      · simp at hval; omega
    let w : EuclideanSpace ℝ (Fin d) := crossPolytopeVertex k true
    have hw_mem : w ∈ scaledCrossPolytope d := crossPolytopeVertex_mem_scaledCrossPolytope k true
    have hnw_mem : -w ∈ scaledCrossPolytope d := by
      rw [mem_scaledCrossPolytope_iff] at hw_mem ⊢
      simpa [PiLp.neg_apply, abs_neg] using hw_mem
    have hzero_open : (0 : EuclideanSpace ℝ (Fin d)) ∈ openSegment ℝ w (-w) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_neg, add_neg_cancel]⟩
    have hw_seg : w ∈ segment ℝ (crossPolytopeVertex i b) (crossPolytopeVertex i c) :=
      hface.isExtreme.left_mem_of_mem_openSegment hw_mem hnw_mem hzero_seg hzero_open
    rcases hw_seg with ⟨t1, t2, -, -, -, hw_eq⟩
    have hwk := congrFun (congrArg WithLp.ofLp hw_eq) k
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hwk
    have h1 : crossPolytopeVertex i b k = 0 := by simp [crossPolytopeVertex_apply, hki]
    have h2 : crossPolytopeVertex i c k = 0 := by simp [crossPolytopeVertex_apply, hki]
    have h3 : w k = Real.sqrt d := by simp [w, crossPolytopeVertex_apply]
    change t1 * crossPolytopeVertex i b k + t2 * crossPolytopeVertex i c k = w k at hwk
    rw [h1, h2, h3] at hwk
    linarith
  · intro hij
    refine ⟨fun h ↦ hij (congrArg Prod.fst ((crossPolytopeVertexEquiv hd1).injective h)), ?_⟩
    -- Define the exposing functional `L(z) = s1 * z i + s2 * z j`.
    let s1 : ℝ := if b then 1 else -1
    let s2 : ℝ := if c then 1 else -1
    have hs1_abs : |s1| = 1 := by cases b <;> simp [s1]
    have hs2_abs : |s2| = 1 := by cases c <;> simp [s2]
    have hs1_sq : s1 * s1 = 1 := by cases b <;> simp [s1]
    have hs2_sq : s2 * s2 = 1 := by cases c <;> simp [s2]
    let L : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ s1 * z i + s2 * z j
    have hL_le : ∀ z ∈ scaledCrossPolytope d, L z ≤ Real.sqrt d := fun z hz ↦ by
      rw [mem_scaledCrossPolytope_iff] at hz
      have hpair_sub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_ge : |z i| + |z j| ≤ ∑ k : Fin d, |z k| := by
        have := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun k _ _ ↦ abs_nonneg (z k)
        rwa [Finset.sum_pair hij] at this
      have h1 : s1 * z i ≤ |z i| := by
        calc
          s1 * z i ≤ |s1 * z i| := le_abs_self _
          _ = |z i| := by rw [abs_mul, hs1_abs, one_mul]
      have h2 : s2 * z j ≤ |z j| := by
        calc
          s2 * z j ≤ |s2 * z j| := le_abs_self _
          _ = |z j| := by rw [abs_mul, hs2_abs, one_mul]
      dsimp only [L]
      linarith
    have hL_u : L (crossPolytopeVertex i b) = Real.sqrt d := by
      simp only [L, crossPolytopeVertex_apply, ↓reduceIte, hij.symm]
      cases b <;> simp [s1]
    have hL_v : L (crossPolytopeVertex j c) = Real.sqrt d := by
      simp only [L, crossPolytopeVertex_apply, ↓reduceIte, hij]
      cases c <;> simp [s2]
    have hL_eq_iff : ∀ z ∈ scaledCrossPolytope d,
        L z = Real.sqrt d → z ∈ segment ℝ (crossPolytopeVertex i b) (crossPolytopeVertex j c) := by
      intro z hz hLz
      rw [mem_scaledCrossPolytope_iff] at hz
      have h1 : s1 * z i ≤ |z i| := by
        calc
          s1 * z i ≤ |s1 * z i| := le_abs_self _
          _ = |z i| := by rw [abs_mul, hs1_abs, one_mul]
      have h2 : s2 * z j ≤ |z j| := by
        calc
          s2 * z j ≤ |s2 * z j| := le_abs_self _
          _ = |z j| := by rw [abs_mul, hs2_abs, one_mul]
      have hsplit : ∑ k : Fin d, |z k| =
          (|z i| + |z j|) + ∑ k ∈ Finset.univ \ {i, j}, |z k| := by
        have h := Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset (Fin d)))
          (f := fun k : Fin d ↦ |z k|)
        rw [Finset.sum_pair hij] at h
        linarith
      have hrest_nn : 0 ≤ ∑ k ∈ Finset.univ \ {i, j}, |z k| :=
        Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      have hs1_eq : s1 * z i = |z i| := by dsimp only [L] at hLz; linarith
      have hs2_eq : s2 * z j = |z j| := by dsimp only [L] at hLz; linarith
      have hpair_eq : |z i| + |z j| = Real.sqrt d := by dsimp only [L] at hLz; linarith
      have hrest_zero : ∑ k ∈ Finset.univ \ {i, j}, |z k| = 0 := by linarith
      refine ⟨|z i| / Real.sqrt d, |z j| / Real.sqrt d,
        div_nonneg (abs_nonneg _) hsqrt_pos.le, div_nonneg (abs_nonneg _) hsqrt_pos.le, ?_, ?_⟩
      · rw [← add_div, hpair_eq, div_self hsqrt_pos.ne']
      · ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossPolytopeVertex_apply]
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, hij, mul_zero, add_zero]
          have hzi : z k = s1 * |z k| := by
            calc
              z k = (s1 * s1) * z k := by rw [hs1_sq, one_mul]
              _ = s1 * (s1 * z k) := by ring
              _ = s1 * |z k| := by rw [hs1_eq]
          calc
            |z k| / Real.sqrt d * (if b then Real.sqrt d else -Real.sqrt d)
                = s1 * |z k| := by
                  cases b <;> simp only [s1, ↓reduceIte, Bool.false_eq_true] <;>
                    field_simp [hsqrt_pos.ne']
            _ = z k := hzi.symm
        · by_cases hkj : k = j
          · subst hkj
            simp only [hki, ↓reduceIte, mul_zero, zero_add]
            have hzj : z k = s2 * |z k| := by
              calc
                z k = (s2 * s2) * z k := by rw [hs2_sq, one_mul]
                _ = s2 * (s2 * z k) := by ring
                _ = s2 * |z k| := by rw [hs2_eq]
            calc
              |z k| / Real.sqrt d * (if c then Real.sqrt d else -Real.sqrt d)
                  = s2 * |z k| := by
                    cases c <;> simp only [s2, ↓reduceIte, Bool.false_eq_true] <;>
                      field_simp [hsqrt_pos.ne']
              _ = z k := hzj.symm
          · simp only [hki, hkj, ↓reduceIte, mul_zero, add_zero]
            have hkmem : k ∈ Finset.univ \ {i, j} := by simp [hki, hkj]
            have habs0 : |z k| = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ abs_nonneg (z t))).mp hrest_zero k hkmem
            exact (abs_eq_zero.mp habs0).symm
    refine ⟨⟨(convex_scaledCrossPolytope d).segment_subset
        (crossPolytopeVertex_mem_scaledCrossPolytope i b)
        (crossPolytopeVertex_mem_scaledCrossPolytope j c), ?_⟩, convex_segment _ _⟩
    rintro x hx y hy z ⟨t1, t2, -, -, ht12, rfl⟩ ⟨a, r, ha, hr, har, hopen⟩
    have hLz : L (t1 • crossPolytopeVertex i b + t2 • crossPolytopeVertex j c) = Real.sqrt d := by
      simp only [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : s1 * (t1 * crossPolytopeVertex i b i + t2 * crossPolytopeVertex j c i) +
          s2 * (t1 * crossPolytopeVertex i b j + t2 * crossPolytopeVertex j c j) =
          t1 * L (crossPolytopeVertex i b) + t2 * L (crossPolytopeVertex j c) := by
        dsimp only [L]; ring
      rw [h1, hL_u, hL_v, ← add_mul, ht12, one_mul]
    have hLxy : a * L x + r * L y = Real.sqrt d := by
      have h1 : L (a • x + r • y) = a * L x + r * L y := by
        simp only [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [← h1, hopen, hLz]
    have hLx : L x = Real.sqrt d := by
      have hxle := hL_le x hx
      have hyle := hL_le y hy
      nlinarith
    exact hL_eq_iff x hx hLx

/-! ### Lemma 5 (`lem:visibility`) -/

/-- Lemma 5 (`lem:visibility`) of `arXiv:2109.04340`: every point `p ∈ S^{d-1}` is seen by some
vertex (extreme point) of the scaled cross-polytope `C̄^d`. -/
theorem lem_visibility {d : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ v ∈ (scaledCrossPolytope d).extremePoints ℝ, PointSees v p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim p 0, norm_zero] at hp
    norm_num at hp
  have hsphere_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ scaledCrossPolytope d := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    rw [mem_scaledCrossPolytope_iff]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin d ↦ |x i|) (fun _ ↦ (1 : ℝ))
    have hsq : ∑ i : Fin d, |x i| ^ 2 = 1 := by
      have hnorm_sq := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow] at hnorm_sq
      simpa [Real.norm_eq_abs] using hnorm_sq.symm
    have hones : ∑ _i : Fin d, (1 : ℝ) ^ 2 = (d : ℝ) := by simp
    simp only [mul_one, hsq, Real.sqrt_one, one_mul, hones] at hcs
    exact hcs
  rw [scaledCrossPolytope_eq_convexHull_vertices hd] at hsphere_sub
  have hinsp : InspectsSphere (crossPolytopeVertices d) :=
    (lem_aux_of_finite (finite_range _)).mp hsphere_sub
  obtain ⟨v, hv, hsee⟩ := setSees_iff.mp (hinsp.setSees hp)
  exact ⟨v, by rwa [extremePoints_scaledCrossPolytope hd], hsee⟩

/-! ### Lemma 6 (`lem:hamiltonian`) -/

/-- Explicit cyclic vertex ordering `k ↦ ±√d · e_{k mod d}` around `G(C̄^d)`. -/
private noncomputable def crossPolytopeCycleVert {d : ℕ} (hd : 2 ≤ d) (k : Fin (2 * d)) :
    (scaledCrossPolytope d).extremePoints ℝ :=
  crossPolytopeVertexEquiv (by omega) (⟨k.val % d, Nat.mod_lt _ (by omega)⟩, decide (k.val < d))

private lemma crossPolytopeCycleVert_bijective {d : ℕ} (hd : 2 ≤ d) :
    Function.Bijective (crossPolytopeCycleVert hd) := by
  have hd1 : 1 ≤ d := by omega
  let e1 : Fin (2 * d) ≃ Fin d × Bool :=
    { toFun := fun k ↦ (⟨k.val % d, Nat.mod_lt _ (by omega)⟩, decide (k.val < d))
      invFun := fun p ↦ if p.2 then ⟨p.1.val, by omega⟩ else ⟨p.1.val + d, by omega⟩
      left_inv := fun k ↦ by
        ext
        by_cases h : k.val < d
        · simp [h, Nat.mod_eq_of_lt h]
        · have hsub : k.val % d = k.val - d := by
            have hk : k.val = (k.val - d) + d := by omega
            conv_lhs => rw [hk, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hsub]
          omega
      right_inv := fun ⟨i, b⟩ ↦ by
        cases b
        · have hnot : ¬ (i.val + d < d) := by omega
          ext
          · simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · simp [hnot]
        · ext
          · simp [Nat.mod_eq_of_lt i.isLt]
          · simp [i.isLt] }
  have hcomp : crossPolytopeCycleVert hd = crossPolytopeVertexEquiv hd1 ∘ e1 := rfl
  rw [hcomp]
  exact (crossPolytopeVertexEquiv hd1).bijective.comp e1.bijective

private lemma crossPolytopeCycleVert_adj {d : ℕ} (hd : 2 ≤ d) {u v : Fin (2 * d)}
    (hadj : (cycleGraph (2 * d)).Adj u v) :
    (polytopeGraph (scaledCrossPolytope d)).Adj
      (crossPolytopeCycleVert hd u) (crossPolytopeCycleVert hd v) := by
  rw [crossPolytopeCycleVert, crossPolytopeCycleVert,
    polytopeGraph_scaledCrossPolytope_adj_iff hd]
  intro heq
  have hmod : u.val % d = v.val % d := congrArg Fin.val heq
  rw [cycleGraph_adj'] at hadj
  have haux : ∀ x y : Fin (2 * d), (x - y).val = 1 → x.val % d ≠ y.val % d := by
    intro x y hxy hEq
    have hsub : (x - y).val = (x.val + (2 * d - y.val)) % (2 * d) := by
      simp only [Fin.sub_def]
      congr 1
      omega
    rw [hsub] at hxy
    have hmod1 : (x.val + (2 * d - y.val)) % d = 1 := by
      have h1 : ((x.val + (2 * d - y.val)) % (2 * d)) % d = 1 % d := by rw [hxy]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d 2), Nat.mod_eq_of_lt (by omega : 1 < d)] at h1
      exact h1
    have hmod0 : (x.val + (2 * d - y.val)) % d = 0 := by
      have h1 : (x.val + (2 * d - y.val) + y.val) % d = x.val % d := by
        have heq' : x.val + (2 * d - y.val) + y.val = x.val + d * 2 := by omega
        rw [heq', Nat.add_mul_mod_self_left]
      rw [Nat.add_mod, hEq] at h1
      have hlt1 : (x.val + (2 * d - y.val)) % d < d := Nat.mod_lt _ (by omega)
      have hlt2 : y.val % d < d := Nat.mod_lt _ (by omega)
      by_cases hsum_lt : (x.val + (2 * d - y.val)) % d + y.val % d < d
      · rw [Nat.mod_eq_of_lt hsum_lt] at h1
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
    omega
  rcases hadj with h1 | h2
  · exact haux u v h1 hmod
  · exact haux v u h2 hmod.symm

/-- Lemma 6 (`lem:hamiltonian`) of `arXiv:2109.04340`: for every `d ≥ 2`, the `1`-skeleton
`G(C̄^d)` of the scaled cross-polytope is Hamiltonian. -/
theorem lem_hamiltonian {d : ℕ} (hd : 2 ≤ d) :
    (polytopeGraph (scaledCrossPolytope d)).IsHamiltonian := by
  let f : cycleGraph (2 * d) →g polytopeGraph (scaledCrossPolytope d) :=
    ⟨crossPolytopeCycleVert hd, fun h ↦ crossPolytopeCycleVert_adj hd h⟩
  have hcyc : (cycleGraph (2 * d)).IsHamiltonian := isHamiltonian_cycleGraph (by omega)
  have hcard : Fintype.card (Fin (2 * d)) ≠ 1 := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨a, p, hp⟩ := hcyc hcard
  exact (hp.map (f := f) (crossPolytopeCycleVert_bijective hd)).isHamiltonian

/-- Sharpness witness for Lemma 6 (`lem:hamiltonian`) at `d = 1`: `C̄¹ = [-1, 1]` has only `2`
vertices, so its `1`-skeleton graph `G(C̄¹)` is not Hamiltonian. -/
theorem lem_hamiltonian_not_dim_one :
    ¬ (polytopeGraph (scaledCrossPolytope 1)).IsHamiltonian := by
  apply not_isHamiltonian_of_card_eq_two
  have hcard : Fintype.card ((scaledCrossPolytope 1).extremePoints ℝ) =
      Fintype.card (Fin 1 × Bool) :=
    Fintype.card_congr (crossPolytopeVertexEquiv le_rfl).symm
  simpa using hcard

/-! ### Theorem 2 (`thm:upper`) and `d = 1` Counterexample -/

/-- Distance between two cross-polytope vertices on distinct coordinate axes equals `√(2 * d)`. -/
private lemma dist_crossPolytopeVertex_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) (b c : Bool) :
    dist (crossPolytopeVertex i b) (crossPolytopeVertex j c) = Real.sqrt (2 * (d : ℝ)) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  congr 1
  let g : Fin d → ℝ := fun k ↦ ‖(crossPolytopeVertex i b - crossPolytopeVertex j c) k‖ ^ 2
  have hsplit : ∑ k : Fin d, g k = g i + g j := by
    rw [← Finset.sum_pair hij (f := g)]
    refine (Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin d))) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [g, PiLp.sub_apply, crossPolytopeVertex_apply, hk.1, hk.2]
  change ∑ k : Fin d, g k = 2 * (d : ℝ)
  rw [hsplit]
  have hi_sq : g i = (d : ℝ) := by
    simp only [g, PiLp.sub_apply, crossPolytopeVertex_apply, ↓reduceIte, hij, sub_zero,
      Real.norm_eq_abs, sq_abs]
    cases b <;> simp [Real.sq_sqrt (Nat.cast_nonneg d)]
  have hj_sq : g j = (d : ℝ) := by
    simp only [g, PiLp.sub_apply, crossPolytopeVertex_apply, ↓reduceIte, hij.symm, zero_sub,
      Real.norm_eq_abs, sq_abs]
    cases c <;> simp [Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [hi_sq, hj_sq]
  ring

/-- Piecewise-linear closed curve traversing a cyclic vertex sequence `seq : Fin N → ℝ^d` at
uniform parameter spacing `1 / N` per edge. -/
private noncomputable def cyclicTour {d N : ℕ} (hN : 0 < N)
    (seq : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let s : ℝ := t * (N : ℝ)
  let k : ℕ := min (N - 1) (Nat.floor s)
  let u : ℝ := s - (k : ℝ)
  (1 - u) • seq ⟨k, by omega⟩ + u • seq ⟨(k + 1) % N, Nat.mod_lt _ hN⟩

private lemma cyclicTour_eq_on_edge {d N : ℕ} (hN : 0 < N)
    (seq : Fin N → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < N) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) :
    cyclicTour hN seq t =
      (((((k + 1 : ℕ) : ℝ) / (N : ℝ)) - t) /
          ((((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ))) • seq ⟨k, hk⟩ +
        ((t - (k : ℝ) / (N : ℝ)) /
          ((((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ))) •
          seq ⟨(k + 1) % N, Nat.mod_lt _ hN⟩ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdenom : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    push_cast; field_simp [hNpos.ne']; ring
  have hc1 : ((((k + 1 : ℕ) : ℝ) / (N : ℝ)) - t) / (1 / (N : ℝ)) = 1 - (t * (N : ℝ) - (k : ℝ)) := by
    push_cast; field_simp [hNpos.ne']; ring
  have hc2 : (t - (k : ℝ) / (N : ℝ)) / (1 / (N : ℝ)) = t * (N : ℝ) - (k : ℝ) := by
    field_simp [hNpos.ne']
  rw [hdenom, hc1, hc2]
  have hlo : (k : ℝ) ≤ t * (N : ℝ) := (div_le_iff₀ hNpos).mp ht.1
  have hhi : t * (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := (le_div_iff₀ hNpos).mp ht.2
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have hfl : Nat.floor (t * (N : ℝ)) = k := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo)]
      exact ⟨hlo, by push_cast at hlt; exact hlt⟩
    have hmin : min (N - 1) (Nat.floor (t * (N : ℝ))) = k := by rw [hfl]; omega
    dsimp only [cyclicTour]
    simp only [hmin]
  · have hfl : Nat.floor (t * (N : ℝ)) = k + 1 := by rw [heq, Nat.floor_natCast]
    by_cases hk1 : k + 1 < N
    · have hmin : min (N - 1) (Nat.floor (t * (N : ℝ))) = k + 1 := by rw [hfl]; omega
      have hmod : (k + 1) % N = k + 1 := Nat.mod_eq_of_lt hk1
      dsimp only [cyclicTour]
      simp only [hmin]
      have h1 : 1 - (t * (N : ℝ) - ((k + 1 : ℕ) : ℝ)) = 1 := by rw [heq]; ring
      have h2 : t * (N : ℝ) - ((k + 1 : ℕ) : ℝ) = 0 := by rw [heq]; ring
      have h3 : 1 - (t * (N : ℝ) - (k : ℝ)) = 0 := by rw [heq]; push_cast; ring
      have h4 : t * (N : ℝ) - (k : ℝ) = 1 := by rw [heq]; push_cast; ring
      rw [h1, h2, h3, h4, one_smul, zero_smul, zero_smul, one_smul, add_zero, zero_add]
      congr 1
      exact Fin.ext hmod.symm
    · have hmin : min (N - 1) (Nat.floor (t * (N : ℝ))) = k := by rw [hfl]; omega
      dsimp only [cyclicTour]
      simp only [hmin]

/-- Theorem 2 (`thm:upper`) of `arXiv:2109.04340`: for every `d ≥ 2`, there exists a closed
continuous curve `γ` in `ℝ^d` of exact arc length `(2 * d)^(3/2)` that inspects `S^{d-1}`. -/
theorem thm_upper {d : ℕ} (hd : 2 ≤ d) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
      InspectsSphere (γ '' Icc 0 1) ∧
      eVariationOn γ (Icc 0 1) = ENNReal.ofReal ((2 * (d : ℝ)) ^ ((3 : ℝ) / 2)) := by
  let N : ℕ := 2 * d
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let seq : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ (crossPolytopeCycleVert hd k : _)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := cyclicTour hN seq
  -- Continuity by gluing the `N` linear segments.
  have hcont_prefix : ∀ j : ℕ, j ≤ N → ContinuousOn γ (Icc 0 ((j : ℝ) / (N : ℝ))) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_div, Icc_self]
      exact continuousOn_singleton _ _
    | succ j ih =>
      have hjN : j < N := by omega
      have hunion : Icc (0 : ℝ) (((j + 1 : ℕ) : ℝ) / (N : ℝ)) =
          Icc 0 ((j : ℝ) / (N : ℝ)) ∪ Icc ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        refine (Icc_union_Icc_eq_Icc (div_nonneg (Nat.cast_nonneg j) hNpos.le) ?_).symm
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNpos.le
      rw [hunion]
      refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      refine ContinuousOn.congr ?_ fun t ht ↦ cyclicTour_eq_on_edge hN seq hjN ht
      fun_prop
  have hcont : ContinuousOn γ (Icc 0 1) := by
    have h := hcont_prefix N le_rfl
    rwa [div_self hNpos.ne'] at h
  -- Closedness `γ 0 = γ 1`.
  have hclosed : γ 0 = γ 1 := by
    have h0 := cyclicTour_eq_on_edge hN seq hN (t := 0)
      ⟨by simp, div_nonneg (by positivity) hNpos.le⟩
    have h1 := cyclicTour_eq_on_edge hN seq (k := N - 1) (by omega) (t := 1)
      ⟨(div_le_one hNpos).mpr (by exact_mod_cast Nat.sub_le N 1), by
        have hNeq : (((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ)) = 1 := by
          rw [Nat.sub_add_cancel hN, div_self hNpos.ne']
        exact hNeq.ge⟩
    have h0' : γ 0 = seq ⟨0, hN⟩ := by
      dsimp only [γ]
      rw [h0]
      have hpos1 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) / (N : ℝ) := div_pos (by norm_num) hNpos
      simp only [Nat.cast_zero, zero_div, sub_zero, zero_smul, add_zero, div_self hpos1.ne',
        one_smul]
    have h1' : γ 1 = seq ⟨0, hN⟩ := by
      dsimp only [γ]
      rw [h1]
      have hlt : ((N - 1 : ℕ) : ℝ) / (N : ℝ) < 1 :=
        (div_lt_one hNpos).mpr (by exact_mod_cast Nat.sub_lt hN zero_lt_one)
      have hne : (1 : ℝ) - ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      simp only [Nat.sub_add_cancel hN, div_self hNpos.ne', sub_self, zero_div, zero_smul,
        zero_add, div_self hne, one_smul, Nat.mod_self]
    exact h0'.trans h1'.symm
  -- Sphere inspection via Lemma 5 (`lem_visibility`).
  have hinsp : InspectsSphere (γ '' Icc 0 1) := by
    rw [inspectsSphere_iff]
    intro p hp
    obtain ⟨v, hv_ext, hsee⟩ := lem_visibility hp
    obtain ⟨k, hk⟩ := (crossPolytopeCycleVert_bijective hd).2 ⟨v, hv_ext⟩
    have hv_eq : seq k = v := congrArg Subtype.val hk
    have ht_mem : (k.val : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
        (div_le_one hNpos).mpr (by exact_mod_cast k.isLt.le)⟩
    have hγ_k : γ ((k.val : ℝ) / (N : ℝ)) = v := by
      dsimp only [γ]
      have hed := cyclicTour_eq_on_edge hN seq k.isLt (t := (k.val : ℝ) / (N : ℝ))
        ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hNpos.le⟩
      rw [hed]
      have hpos : 0 < (((k.val + 1 : ℕ) : ℝ) / (N : ℝ)) - (k.val : ℝ) / (N : ℝ) := by
        rw [← sub_div]
        exact div_pos (by push_cast; linarith) hNpos
      simp only [sub_self, zero_div, zero_smul, add_zero, div_self hpos.ne', one_smul]
      exact hv_eq
    exact setSees_iff.mpr ⟨v, ⟨(k.val : ℝ) / (N : ℝ), ht_mem, hγ_k⟩, hsee⟩
  -- Exact arc length `2 * d * √(2 * d) = (2 * d)^(3/2)`.
  have hlen : eVariationOn γ (Icc 0 1) = ENNReal.ofReal ((2 * (d : ℝ)) ^ ((3 : ℝ) / 2)) := by
    have hI_mono : Monotone (fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) := fun _ _ h ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hNpos.le
    have hsum := eVariationOn.sum' γ hI_mono (n := N)
    simp only [Nat.cast_zero, zero_div, div_self hNpos.ne'] at hsum
    rw [← hsum]
    have hedge : ∀ k ∈ Finset.range N,
        eVariationOn γ (Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) =
          ENNReal.ofReal (Real.sqrt (2 * (d : ℝ))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hlt : (k : ℝ) / (N : ℝ) < (((k + 1 : ℕ) : ℝ) / (N : ℝ)) :=
        div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hNpos
      rw [eVariationOn.eq_of_eqOn (fun t ht ↦ cyclicTour_eq_on_edge hN seq hk ht),
        eVariationOn_lineSegment _ _ hlt, edist_dist]
      congr 1
      have hne_axis : (⟨k % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ≠
          ⟨((k + 1) % N) % d, Nat.mod_lt _ (by omega)⟩ := by
        intro heq
        have hval : k % d = ((k + 1) % (2 * d)) % d := congrArg Fin.val heq
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)] at hval
        have hadd : (k + 1) % d = (k % d + 1) % d := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
        rw [hadd] at hval
        have hlt_d : k % d < d := Nat.mod_lt _ (by omega)
        by_cases hlast : k % d + 1 < d
        · rw [Nat.mod_eq_of_lt hlast] at hval; omega
        · have heq_d : k % d + 1 = d := by omega
          rw [heq_d, Nat.mod_self] at hval; omega
      exact dist_crossPolytopeVertex_of_ne hne_axis _ _
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    congr 1
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    have hNcast : (N : ℝ) = 2 * (d : ℝ) := by simp [N]
    rw [hNcast, Real.sqrt_eq_rpow]
    calc
      2 * (d : ℝ) * (2 * (d : ℝ)) ^ ((1 : ℝ) / 2)
          = (2 * (d : ℝ)) ^ (1 : ℝ) * (2 * (d : ℝ)) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = (2 * (d : ℝ)) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add h2d_pos _ _).symm
      _ = (2 * (d : ℝ)) ^ ((3 : ℝ) / 2) := by norm_num
  exact ⟨γ, hcont, hclosed, hinsp, hlen⟩

/-- In dimension `d = 1`, every closed curve inspecting `S⁰ = {-1, 1}` has arc length at least `4`.
-/
theorem four_le_length_of_closed_inspectsSphere_dim_one {γ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hclosed : γ 0 = γ 1) (hinsp : InspectsSphere (γ '' Icc 0 1)) :
    ENNReal.ofReal 4 ≤ eVariationOn γ (Icc 0 1) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0_sph : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simp [e0]
  have hneg_sph : -e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simp [e0]
  obtain ⟨_, ⟨t1, ht1, rfl⟩, hsee1⟩ := setSees_iff.mp (hinsp.setSees he0_sph)
  obtain ⟨_, ⟨t2, ht2, rfl⟩, hsee2⟩ := setSees_iff.mp (hinsp.setSees hneg_sph)
  rw [pointSees_iff_one_le_inner he0_sph] at hsee1
  rw [pointSees_iff_one_le_inner hneg_sph] at hsee2
  have h1 : 1 ≤ γ t1 0 := by simpa [e0, EuclideanSpace.inner_single_right] using hsee1
  have h2 : γ t2 0 ≤ -1 := by
    have : 1 ≤ -γ t2 0 := by
      simpa [e0, inner_neg_right, EuclideanSpace.inner_single_right] using hsee2
    linarith
  have hed12 : ENNReal.ofReal 2 ≤ edist (γ t1) (γ t2) := by
    rw [edist_dist, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    calc
      (2 : ℝ) ≤ |γ t1 0 - γ t2 0| := by rw [abs_of_nonneg (by linarith)]; linarith
      _ = ‖(γ t1 - γ t2) 0‖ := by simp [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖γ t1 - γ t2‖ := PiLp.norm_apply_le _ 0
  have htri : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      edist (γ u) (γ v) + edist (γ u) (γ v) ≤ eVariationOn γ (Icc 0 1) := by
    intro u v hu hv huv
    have ha := eVariationOn.Icc_add_Icc γ (s := univ) hu.1 huv (mem_univ _)
    have hb := eVariationOn.Icc_add_Icc γ (s := univ) (hu.1.trans huv) hv.2 (mem_univ _)
    simp only [univ_inter] at ha hb
    rw [← hb, ← ha]
    have h0u : edist (γ 0) (γ u) ≤ eVariationOn γ (Icc 0 u) :=
      eVariationOn.edist_le γ (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
    have huv' : edist (γ u) (γ v) ≤ eVariationOn γ (Icc u v) :=
      eVariationOn.edist_le γ (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    have hv1 : edist (γ v) (γ 1) ≤ eVariationOn γ (Icc v 1) :=
      eVariationOn.edist_le γ (left_mem_Icc.mpr hv.2) (right_mem_Icc.mpr hv.2)
    have hloop : edist (γ u) (γ v) ≤ edist (γ 0) (γ u) + edist (γ v) (γ 1) := by
      rw [← hclosed, edist_comm (γ 0) (γ u), edist_comm (γ v) (γ 0)]
      exact edist_triangle (γ u) (γ 0) (γ v)
    calc
      edist (γ u) (γ v) + edist (γ u) (γ v)
          ≤ (edist (γ 0) (γ u) + edist (γ v) (γ 1)) + edist (γ u) (γ v) :=
            add_le_add_left hloop _
      _ = edist (γ 0) (γ u) + edist (γ u) (γ v) + edist (γ v) (γ 1) := by ac_rfl
      _ ≤ eVariationOn γ (Icc 0 u) + eVariationOn γ (Icc u v) + eVariationOn γ (Icc v 1) :=
            add_le_add (add_le_add h0u huv') hv1
  have hsum4 : ENNReal.ofReal 4 = ENNReal.ofReal 2 + ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hsum4]
  rcases le_total t1 t2 with h12 | h21
  · exact (add_le_add hed12 hed12).trans (htri ht1 ht2 h12)
  · rw [edist_comm] at hed12
    exact (add_le_add hed12 hed12).trans (htri ht2 ht1 h21)

/-- Sharpness counterexample to Theorem 2 (`thm:upper`) at `d = 1`: no closed curve in `ℝ¹`
inspecting `S⁰` can have length at most `(2 * 1)^(3/2) = 2√2 < 4`. -/
theorem thm_upper_counterexample_dim_one :
    ¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 1),
        ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
        InspectsSphere (γ '' Icc 0 1) ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ((2 * (1 : ℝ)) ^ ((3 : ℝ) / 2)) := by
  rintro ⟨γ, -, hclosed, hinsp, hlen⟩
  have h4 := four_le_length_of_closed_inspectsSphere_dim_one hclosed hinsp
  have hle : ENNReal.ofReal 4 ≤ ENNReal.ofReal ((2 * (1 : ℝ)) ^ ((3 : ℝ) / 2)) := h4.trans hlen
  have hpos : 0 ≤ (2 * (1 : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
  have hreal : (4 : ℝ) ≤ (2 * (1 : ℝ)) ^ ((3 : ℝ) / 2) :=
    (ENNReal.ofReal_le_ofReal_iff hpos).mp hle
  have hval : (2 * (1 : ℝ)) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [mul_one, Real.sqrt_eq_rpow]
    calc
      (2 : ℝ) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_add two_pos _ _
      _ = 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
  rw [hval] at hreal
  have hsq : (4 : ℝ) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_sq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

/-! ### Combined `Ω(d) ∩ O(d^{3/2})` Hyperplane Search Bounds -/

/-- Lower bound for the `d`-Dimensional Hyperplane Search Problem (`d ≥ 1`): every `c`-competitive
strategy satisfies `2 * d ≤ c`. -/
theorem hyperplaneSearch_lower_bound {d : ℕ} (hd : 1 ≤ d)
    {ζ : ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ} (hcomp : IsHyperplaneCompetitive ζ c) :
    2 * (d : ℝ) ≤ c := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (2 * (d : ℝ) - c) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨γ, hcont, hinsp, hlen⟩ :=
    exists_inspecting_curve_of_competitive_strategy hε hcomp
  have hlow := thm_lower_unit_interval hcont hinsp
  have hle : ENNReal.ofReal (2 * (d : ℝ)) ≤ ENNReal.ofReal (c + ε) := hlow.trans hlen
  have hc0 : 0 ≤ c := by linarith [one_le_of_isHyperplaneCompetitive hd hcomp]
  have hreal : 2 * (d : ℝ) ≤ c + ε := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle
  simp only [ε] at hreal
  linarith

/-- Upper bound for the `d`-Dimensional Hyperplane Search Problem (`d ≥ 2`): there exists a
`(12 * (2 * d)^(3/2))`-competitive strategy. -/
theorem hyperplaneSearch_upper_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ ζ : ℝ → EuclideanSpace ℝ (Fin d),
      IsHyperplaneCompetitive ζ (12 * (2 * (d : ℝ)) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨γ, hcont, hclosed, hinsp, hlen⟩ := thm_upper hd
  have hℓ : 0 ≤ (2 * (d : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
  obtain ⟨ζ, hζ_cont, hζ_0, hζ_bound⟩ :=
    exists_competitive_strategy_of_inspecting_closed_curve hℓ hcont hclosed hinsp hlen.le
  exact ⟨ζ, isHyperplaneCompetitive_iff.mpr (isCompetitiveFor_iff.mpr
    ⟨hζ_cont, hζ_0, 3 * (2 * (d : ℝ)) ^ ((3 : ℝ) / 2), by positivity, hζ_bound⟩)⟩

/-- Intended-domain joint non-vacuity witness in dimension `d = 3`: the scaled octahedron `C̄³`
yields a closed inspecting curve of exact arc length `6^(3/2)`, a Hamiltonian `1`-skeleton, and a
`(12 * 6^(3/2))`-competitive hyperplane search strategy in `ℝ³`. -/
theorem witness_dim_three :
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
        InspectsSphere (γ '' Icc 0 1) ∧
        eVariationOn γ (Icc 0 1) = ENNReal.ofReal ((2 * (3 : ℝ)) ^ ((3 : ℝ) / 2))) ∧
    (polytopeGraph (scaledCrossPolytope 3)).IsHamiltonian ∧
    (∃ ζ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsHyperplaneCompetitive ζ (12 * (2 * (3 : ℝ)) ^ ((3 : ℝ) / 2))) ∧
    IsLeast {k : ℕ | CoveredByOpenHemispheres k 3} 4 :=
  ⟨thm_upper (by omega), lem_hamiltonian (by omega), hyperplaneSearch_upper_bound (by omega),
    lem_hemicover (by omega)⟩

end Papers.arxiv_2109_04340

end
