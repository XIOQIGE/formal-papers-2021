module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Compactness.Compact

/-!
# Basic geometry and dynamics of the Rauzy gasket

This module sets up the standard 2-simplex $\Delta \subset \mathbb{R}^3$, the three weak
projectivised linear maps $T_1, T_2, T_3 : \Delta \to \Delta$, finite word compositions
$T_{\underline{i}}$ and cylinder triangles $\Delta_{\underline{i}}$, the $S_3$ coordinate
symmetry, and the Rauzy gasket $\mathcal{G}$ as the nested intersection
$\bigcap_{n=0}^{\infty} \bigcup_{|\underline{i}|=n} \Delta_{\underline{i}}$ (the maximal
closed invariant subset of $\Delta$ for the iterated function system $\{T_1, T_2, T_3\}$).

## Main declarations

* `Papers.arxiv_2110_07264.stdSimplex3`: the standard 2-simplex in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2110_07264.rauzyMap`: the three weak projectivised linear maps $T_1, T_2, T_3$.
* `Papers.arxiv_2110_07264.wordMap` and `Papers.arxiv_2110_07264.wordSimplex`: finite word
  compositions $T_{\underline{i}}$ and cylinder triangles $\Delta_{\underline{i}}$.
* `Papers.arxiv_2110_07264.rauzyGasket`: the Rauzy gasket $\mathcal{G}$, defined as the maximal
  closed invariant subset of $\Delta$ under $\bigcup_{j} T_j(\cdot)$.

## Source correspondence

* Section 1 (`Rauzypaper-rev-6-rerev.tex`, lines 93–140): definition of $\Delta$, $T_1, T_2, T_3$,
  and the Rauzy gasket $\mathcal{G}$.
* Section 2 (`Rauzypaper-rev-6-rerev.tex`, lines 209–216): word compositions $T_{\underline{i}}$,
  cylinder sets $\Delta_{\underline{i}}$, and Lemma 2.3 showing each $\Delta_{\underline{i}}$ is a
  triangle.
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

open Set Finset

/-- Abbreviation for the 3-dimensional ambient Euclidean space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a vector in `Vec3` from a function `Fin 3 → ℝ`. -/
noncomputable def mkVec3 (f : Fin 3 → ℝ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm f

@[simp]
lemma mkVec3_apply (f : Fin 3 → ℝ) (i : Fin 3) : mkVec3 f i = f i := rfl

lemma mkVec3_ext {x y : Vec3} (h : ∀ i, x i = y i) : x = y :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).injective (funext h)

/-- The standard 2-simplex $\Delta = \{(x_0, x_1, x_2) \in \mathbb{R}^3 : x_i \ge 0,\,
\sum_i x_i = 1\}$ in `EuclideanSpace ℝ (Fin 3)`. -/
def stdSimplex3 : Set Vec3 :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma mem_stdSimplex3_iff {x : Vec3} :
    x ∈ stdSimplex3 ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- `stdSimplex3` is the image of `Convexity.StdSimplex ℝ (Fin 3)` under `mkVec3`. -/
theorem stdSimplex3_eq_range_weights :
    stdSimplex3 = Set.range fun s : Convexity.StdSimplex ℝ (Fin 3) ↦ mkVec3 ⇑s.weights := by
  ext x
  simp only [mem_stdSimplex3_iff, Set.mem_range]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, ?_⟩
  · refine ⟨⟨Finsupp.equivFunOnFinite.symm x, fun i ↦ h0 i, ?_⟩, mkVec3_ext fun i ↦ rfl⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact h1
  · rintro ⟨s, rfl⟩
    exact ⟨s.weights_nonneg, s.total_of_fintype⟩

lemma stdSimplex3_coord_le_one {x : Vec3} (hx : x ∈ stdSimplex3) (i : Fin 3) : x i ≤ 1 := by
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

lemma two_sub_coord_pos {x : Vec3} (hx : x ∈ stdSimplex3) (i : Fin 3) : 0 < 2 - x i := by
  linarith [stdSimplex3_coord_le_one hx i]

lemma one_le_two_sub_coord {x : Vec3} (hx : x ∈ stdSimplex3) (i : Fin 3) : 1 ≤ 2 - x i := by
  linarith [stdSimplex3_coord_le_one hx i]

lemma two_sub_coord_le_two {x : Vec3} (hx : x ∈ stdSimplex3) (i : Fin 3) : 2 - x i ≤ 2 := by
  linarith [hx.1 i]

/-- The $r$-th standard basis vertex $e_r \in \Delta \subset \mathbb{R}^3$ for
$r \in \mathrm{Fin}\;3$. -/
noncomputable def simplexVertex (r : Fin 3) : Vec3 :=
  mkVec3 (Pi.single r 1)

@[simp]
lemma simplexVertex_apply_self (r : Fin 3) : simplexVertex r r = 1 := by
  simp [simplexVertex]

@[simp]
lemma simplexVertex_apply_of_ne {r i : Fin 3} (h : i ≠ r) : simplexVertex r i = 0 := by
  simp [simplexVertex, Pi.single_eq_of_ne h]

lemma simplexVertex_mem_stdSimplex3 (r : Fin 3) : simplexVertex r ∈ stdSimplex3 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases h : i = r <;> simp [simplexVertex, h]
  · simp [simplexVertex]

/-- The three vertices of $\Delta$ are affinely independent in `Vec3`. -/
theorem simplexVertex_affineIndependent : AffineIndependent ℝ simplexVertex := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ simplexVertex (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hcoord :
      (∑ r : {r : Fin 3 // r ≠ 0}, g r • (simplexVertex r.1 -ᵥ simplexVertex 0)) i.1 = 0 := by
    rw [hg]; rfl
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply] at hcoord
  have hsum : ∑ r : {r : Fin 3 // r ≠ 0},
      g r * ((simplexVertex r.1).ofLp i.1 - (simplexVertex 0).ofLp i.1) =
      g i * ((simplexVertex i.1).ofLp i.1 - (simplexVertex 0).ofLp i.1) := by
    refine Finset.sum_eq_single i (fun r _ hr ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hir : i.1 ≠ r.1 := fun h ↦ hr (Subtype.ext h.symm)
    have h1 : (simplexVertex r.1).ofLp i.1 = 0 := simplexVertex_apply_of_ne hir
    have h2 : (simplexVertex 0).ofLp i.1 = 0 := simplexVertex_apply_of_ne i.2
    rw [h1, h2, sub_self, mul_zero]
  rw [hsum] at hcoord
  have h1 : (simplexVertex i.1).ofLp i.1 = 1 := simplexVertex_apply_self i.1
  have h2 : (simplexVertex 0).ofLp i.1 = 0 := simplexVertex_apply_of_ne i.2
  rw [h1, h2, sub_zero, mul_one] at hcoord
  exact hcoord

/-- `stdSimplex3` is the convex hull of its three standard basis vertices. -/
theorem stdSimplex3_eq_convexHull : stdSimplex3 = convexHull ℝ (Set.range simplexVertex) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 3, inferInstance, fun r ↦ x r, simplexVertex, fun r ↦ hx.1 r,
      hx.2, fun r ↦ Set.mem_range_self r, mkVec3_ext fun i ↦ ?_⟩
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [simplexVertex_apply_of_ne hri.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  · refine convexHull_min (Set.range_subset_iff.2 simplexVertex_mem_stdSimplex3) ?_
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- `stdSimplex3` is convex. -/
theorem convex_stdSimplex3 : Convex ℝ stdSimplex3 := by
  rw [stdSimplex3_eq_convexHull]
  exact convex_convexHull ℝ _

/-- `stdSimplex3` is compact. -/
theorem isCompact_stdSimplex3 : IsCompact stdSimplex3 := by
  rw [stdSimplex3_eq_convexHull]
  exact (Set.finite_range simplexVertex).isCompact_convexHull (𝕜 := ℝ)

/-- `stdSimplex3` is closed. -/
theorem isClosed_stdSimplex3 : IsClosed stdSimplex3 :=
  isCompact_stdSimplex3.isClosed

/-- `stdSimplex3` is nonempty. -/
theorem stdSimplex3_nonempty : stdSimplex3.Nonempty :=
  ⟨simplexVertex 0, simplexVertex_mem_stdSimplex3 0⟩

/-- The three weak projectivised linear maps $T_j : \mathbb{R}^3 \to \mathbb{R}^3$
($j \in \mathrm{Fin}\;3$): $(T_j(x))_j = \frac{1}{2 - x_j}$ and
$(T_j(x))_i = \frac{x_i}{2 - x_j}$ for $i \neq j$. -/
noncomputable def rauzyMap (j : Fin 3) (x : Vec3) : Vec3 :=
  mkVec3 fun i ↦ if i = j then (2 - x j)⁻¹ else x i * (2 - x j)⁻¹

@[simp]
lemma rauzyMap_apply_self (j : Fin 3) (x : Vec3) : rauzyMap j x j = (2 - x j)⁻¹ := by
  simp [rauzyMap]

@[simp]
lemma rauzyMap_apply_of_ne {j i : Fin 3} (h : i ≠ j) (x : Vec3) :
    rauzyMap j x i = x i * (2 - x j)⁻¹ := by
  simp [rauzyMap, h]

/-- Each map $T_j$ maps $\Delta$ into $\Delta$. -/
theorem rauzyMap_mem_stdSimplex3 (j : Fin 3) {x : Vec3} (hx : x ∈ stdSimplex3) :
    rauzyMap j x ∈ stdSimplex3 := by
  have hden : 0 < 2 - x j := two_sub_coord_pos hx j
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases h : i = j
    · subst h; simp [inv_nonneg.2 hden.le]
    · simp [h, mul_nonneg (hx.1 i) (inv_nonneg.2 hden.le)]
  · have hsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx.2
    rw [Fin.sum_univ_three]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, rauzyMap_apply_self,
        rauzyMap_apply_of_ne (by decide : (1 : Fin 3) ≠ 0),
        rauzyMap_apply_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      have h0 : 2 - x.ofLp 0 ≠ 0 := (two_sub_coord_pos hx 0).ne'
      field_simp [h0]
      linarith
    · simp only [Fin.mk_one, Fin.isValue, rauzyMap_apply_self,
        rauzyMap_apply_of_ne (by decide : (0 : Fin 3) ≠ 1),
        rauzyMap_apply_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      have h1 : 2 - x.ofLp 1 ≠ 0 := (two_sub_coord_pos hx 1).ne'
      field_simp [h1]
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, rauzyMap_apply_self,
        rauzyMap_apply_of_ne (by decide : (0 : Fin 3) ≠ 2),
        rauzyMap_apply_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      have h2 : 2 - x.ofLp 2 ≠ 0 := (two_sub_coord_pos hx 2).ne'
      field_simp [h2]
      linarith

/-- Each map $T_j$ is continuous on $\Delta$. -/
theorem continuousOn_rauzyMap (j : Fin 3) : ContinuousOn (rauzyMap j) stdSimplex3 := by
  have hcoord : ∀ i : Fin 3, ContinuousOn (fun x : Vec3 ↦ (rauzyMap j x).ofLp i) stdSimplex3 := by
    intro i
    have hxj : ContinuousOn (fun x : Vec3 ↦ x.ofLp j) stdSimplex3 :=
      (EuclideanSpace.proj j).continuous.continuousOn
    have hinv : ContinuousOn (fun x : Vec3 ↦ (2 - x.ofLp j)⁻¹) stdSimplex3 :=
      (continuousOn_const.sub hxj).inv₀ fun x hx ↦ (two_sub_coord_pos hx j).ne'
    by_cases hij : i = j
    · subst hij
      simpa [rauzyMap] using hinv
    · have hxi : ContinuousOn (fun x : Vec3 ↦ x.ofLp i) stdSimplex3 :=
        (EuclideanSpace.proj i).continuous.continuousOn
      have hmul : ContinuousOn (fun x : Vec3 ↦ x.ofLp i * (2 - x.ofLp j)⁻¹) stdSimplex3 :=
        hxi.mul hinv
      simpa [rauzyMap, hij] using hmul
  have hpi : ContinuousOn (fun x : Vec3 ↦ (fun i ↦ (rauzyMap j x).ofLp i)) stdSimplex3 :=
    continuousOn_pi.2 hcoord
  have hlin := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
  exact hlin.comp_continuousOn hpi

/-- Each map $T_j$ is injective on $\Delta$. -/
theorem rauzyMap_injOn (j : Fin 3) : Set.InjOn (rauzyMap j) stdSimplex3 := by
  intro x hx y hy hxy
  have hdenx : 2 - x j ≠ 0 := (two_sub_coord_pos hx j).ne'
  have hdeny : 2 - y j ≠ 0 := (two_sub_coord_pos hy j).ne'
  have hj : (2 - x j)⁻¹ = (2 - y j)⁻¹ := by
    simpa [rauzyMap_apply_self] using congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) hxy) j
  have hxj : x j = y j := by
    have hinv := inv_inj.1 hj
    linarith
  refine mkVec3_ext fun i ↦ ?_
  by_cases hij : i = j
  · exact hij ▸ hxj
  · have hi : x i * (2 - x j)⁻¹ = y i * (2 - y j)⁻¹ := by
      simpa [rauzyMap_apply_of_ne hij] using
        congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) hxy) i
    rw [hj] at hi
    exact mul_right_cancel₀ (inv_ne_zero hdeny) hi

/-- Projective convexity preservation: $T_j$ maps the convex hull of three points in $\Delta$ onto
the convex hull of their images under $T_j$. -/
theorem rauzyMap_image_convexHull (j : Fin 3) {p : Fin 3 → Vec3}
    (hp : ∀ r, p r ∈ stdSimplex3) :
    rauzyMap j '' convexHull ℝ (Set.range p) =
      convexHull ℝ (Set.range fun r ↦ rauzyMap j (p r)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_convexHull_iff_exists_fintype] at hx ⊢
    obtain ⟨ι, _, t, q, ht0, ht1, hq, rfl⟩ := hx
    have hq_mem : ∀ k, q k ∈ stdSimplex3 := fun k ↦ by
      obtain ⟨r, hr⟩ := hq k
      exact hr ▸ hp r
    set x := ∑ k, t k • q k
    have hx_mem : x ∈ stdSimplex3 :=
      convex_stdSimplex3.sum_mem (fun k _ ↦ ht0 k) ht1 (fun k _ ↦ hq_mem k)
    set D := 2 - x j
    have hD : 0 < D := two_sub_coord_pos hx_mem j
    have hD_eq : D = ∑ k, t k * (2 - q k j) := by
      have hx_j : x j = ∑ k, t k * q k j := by
        simp [x, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul]
      calc 2 - x j = 2 * (∑ k, t k) - ∑ k, t k * q k j := by rw [ht1, mul_one, hx_j]
        _ = ∑ k, t k * (2 - q k j) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    refine ⟨ι, inferInstance, fun k ↦ t k * (2 - q k j) / D, fun k ↦ rauzyMap j (q k),
      fun k ↦ div_nonneg (mul_nonneg (ht0 k) (two_sub_coord_pos (hq_mem k) j).le) hD.le, ?_,
      fun k ↦ by obtain ⟨r, hr⟩ := hq k; exact ⟨r, by simp [hr]⟩, ?_⟩
    · rw [← Finset.sum_div, ← hD_eq, div_self hD.ne']
    · refine mkVec3_ext fun i ↦ ?_
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [rauzyMap_apply_self]
        have hterm : ∀ k, t k * (2 - q k i) / D * (2 - q k i)⁻¹ = t k / D := by
          intro k
          have hqk : 2 - q k i ≠ 0 := (two_sub_coord_pos (hq_mem k) i).ne'
          field_simp [hD.ne', hqk]
        simp_rw [hterm]
        rw [← Finset.sum_div, ht1, one_div]
      · simp only [rauzyMap_apply_of_ne hij]
        have hterm : ∀ k, t k * (2 - q k j) / D * (q k i * (2 - q k j)⁻¹) = (t k * q k i) / D := by
          intro k
          have hqk : 2 - q k j ≠ 0 := (two_sub_coord_pos (hq_mem k) j).ne'
          field_simp [hD.ne', hqk]
        simp_rw [hterm]
        rw [← Finset.sum_div, div_eq_mul_inv]
        congr 1
        simp [x, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul]
  · intro y hy
    rw [mem_convexHull_iff_exists_fintype] at hy
    obtain ⟨ι, _, s, q', hs0, hs1, hq', rfl⟩ := hy
    choose r_idx hr_idx using hq'
    set Z := ∑ k, s k / (2 - p (r_idx k) j)
    have hZ : 0 < Z := by
      have hex : ∃ k ∈ Finset.univ, 0 < s k := by
        by_contra! hle
        have : ∑ k, s k ≤ 0 := Finset.sum_nonpos fun k _ ↦ hle k (Finset.mem_univ k)
        linarith
      obtain ⟨k₀, hk₀, hsk₀⟩ := hex
      refine Finset.sum_pos' (fun k _ ↦ div_nonneg (hs0 k) (two_sub_coord_pos (hp _) j).le)
        ⟨k₀, hk₀, div_pos hsk₀ (two_sub_coord_pos (hp _) j)⟩
    set t : ι → ℝ := fun k ↦ (s k / (2 - p (r_idx k) j)) / Z
    have ht0 : ∀ k, 0 ≤ t k := fun k ↦
      div_nonneg (div_nonneg (hs0 k) (two_sub_coord_pos (hp _) j).le) hZ.le
    have ht1 : ∑ k, t k = 1 := by
      rw [← Finset.sum_div, div_self hZ.ne']
    set x := ∑ k, t k • p (r_idx k)
    refine ⟨x, ?_, ?_⟩
    · rw [mem_convexHull_iff_exists_fintype]
      exact ⟨ι, inferInstance, t, fun k ↦ p (r_idx k), ht0, ht1,
        fun k ↦ Set.mem_range_self (r_idx k), rfl⟩
    · have hx_mem : x ∈ stdSimplex3 :=
        convex_stdSimplex3.sum_mem (fun k _ ↦ ht0 k) ht1 (fun k _ ↦ hp _)
      have hx_j : 2 - x j = Z⁻¹ := by
        have hsum_j : x j = ∑ k, t k * p (r_idx k) j := by
          simp [x, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul]
        have hcomp : 2 - x j = ∑ k, t k * (2 - p (r_idx k) j) := by
          calc 2 - x j = 2 * (∑ k, t k) - ∑ k, t k * p (r_idx k) j := by rw [ht1, mul_one, hsum_j]
            _ = ∑ k, t k * (2 - p (r_idx k) j) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hcomp]
        have hterm : ∀ k, t k * (2 - p (r_idx k) j) = s k / Z := by
          intro k
          have hpk : 2 - p (r_idx k) j ≠ 0 := (two_sub_coord_pos (hp _) j).ne'
          simp only [t]
          field_simp [hZ.ne', hpk]
        simp_rw [hterm]
        rw [← Finset.sum_div, hs1, one_div]
      refine mkVec3_ext fun i ↦ ?_
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [rauzyMap_apply_self, hx_j, inv_inv]
        have hterm : ∀ k, s k * q' k i = s k / (2 - p (r_idx k) i) := by
          intro k
          rw [← hr_idx k, rauzyMap_apply_self, div_eq_mul_inv]
        simp_rw [hterm]
        rfl
      · rw [rauzyMap_apply_of_ne hij, hx_j, inv_inv]
        have hterm : ∀ k, s k * q' k i = t k * p (r_idx k) i * Z := by
          intro k
          rw [← hr_idx k, rauzyMap_apply_of_ne hij]
          simp only [t]
          field_simp [hZ.ne']
        simp_rw [hterm]
        rw [← Finset.sum_mul]
        congr 1
        simp [x, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul]

/-- Finite word composition $T_{\underline{i}} = T_{i_0} \circ \cdots \circ T_{i_{n-1}}$ for a
word `w : Fin n → Fin 3`. -/
noncomputable def wordMap : {n : ℕ} → (Fin n → Fin 3) → Vec3 → Vec3
  | 0, _, x => x
  | _ + 1, w, x => rauzyMap (w 0) (wordMap (Fin.tail w) x)

@[simp]
lemma wordMap_zero (w : Fin 0 → Fin 3) (x : Vec3) : wordMap w x = x := rfl

@[simp]
lemma wordMap_cons (j : Fin 3) {n : ℕ} (w : Fin n → Fin 3) (x : Vec3) :
    wordMap (Fin.cons j w) x = rauzyMap j (wordMap w x) := by
  simp [wordMap]

lemma wordMap_succ {n : ℕ} (w : Fin (n + 1) → Fin 3) (x : Vec3) :
    wordMap w x = rauzyMap (w 0) (wordMap (Fin.tail w) x) := rfl

/-- Every word map $T_{\underline{i}}$ maps $\Delta$ into $\Delta$. -/
theorem wordMap_mem_stdSimplex3 {n : ℕ} (w : Fin n → Fin 3) {x : Vec3} (hx : x ∈ stdSimplex3) :
    wordMap w x ∈ stdSimplex3 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [wordMap_succ]
    exact rauzyMap_mem_stdSimplex3 (w 0) (ih (Fin.tail w))

/-- Every word map $T_{\underline{i}}$ is continuous on $\Delta$. -/
theorem continuousOn_wordMap {n : ℕ} (w : Fin n → Fin 3) :
    ContinuousOn (wordMap w) stdSimplex3 := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    rw [show wordMap w = rauzyMap (w 0) ∘ wordMap (Fin.tail w) by ext x; rfl]
    exact (continuousOn_rauzyMap (w 0)).comp (ih (Fin.tail w))
      (fun _ hx ↦ wordMap_mem_stdSimplex3 (Fin.tail w) hx)

/-- Every word map $T_{\underline{i}}$ is injective on $\Delta$. -/
theorem wordMap_injOn {n : ℕ} (w : Fin n → Fin 3) : Set.InjOn (wordMap w) stdSimplex3 := by
  induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    intro x hx y hy hxy
    rw [wordMap_succ, wordMap_succ] at hxy
    exact ih (Fin.tail w) hx hy
      (rauzyMap_injOn (w 0) (wordMap_mem_stdSimplex3 _ hx) (wordMap_mem_stdSimplex3 _ hy) hxy)

/-- The cylinder triangle $\Delta_{\underline{i}} = T_{\underline{i}}(\Delta)$ associated to a
word `w : Fin n → Fin 3`. -/
noncomputable def wordSimplex {n : ℕ} (w : Fin n → Fin 3) : Set Vec3 :=
  wordMap w '' stdSimplex3

@[simp]
lemma wordSimplex_zero (w : Fin 0 → Fin 3) : wordSimplex w = stdSimplex3 := by
  simp [wordSimplex, wordMap]

@[simp]
lemma wordSimplex_cons (j : Fin 3) {n : ℕ} (w : Fin n → Fin 3) :
    wordSimplex (Fin.cons j w) = rauzyMap j '' wordSimplex w := by
  simp [wordSimplex, image_image]

lemma wordSimplex_succ {n : ℕ} (w : Fin (n + 1) → Fin 3) :
    wordSimplex w = rauzyMap (w 0) '' wordSimplex (Fin.tail w) := by
  simp [wordSimplex, wordMap, image_image]

theorem wordSimplex_subset_stdSimplex3 {n : ℕ} (w : Fin n → Fin 3) :
    wordSimplex w ⊆ stdSimplex3 := by
  rintro _ ⟨x, hx, rfl⟩
  exact wordMap_mem_stdSimplex3 w hx

theorem wordSimplex_nonempty {n : ℕ} (w : Fin n → Fin 3) : (wordSimplex w).Nonempty :=
  stdSimplex3_nonempty.image (wordMap w)

theorem isCompact_wordSimplex {n : ℕ} (w : Fin n → Fin 3) : IsCompact (wordSimplex w) :=
  isCompact_stdSimplex3.image_of_continuousOn (continuousOn_wordMap w)

theorem isClosed_wordSimplex {n : ℕ} (w : Fin n → Fin 3) : IsClosed (wordSimplex w) :=
  (isCompact_wordSimplex w).isClosed

/-- **Lemma 2.3 (Triangle property)**: each cylinder image $\Delta_{\underline{i}}$ is the
convex hull of the three image vertices $T_{\underline{i}}(e_0), T_{\underline{i}}(e_1),
T_{\underline{i}}(e_2)$. -/
theorem wordSimplex_eq_convexHull {n : ℕ} (w : Fin n → Fin 3) :
    wordSimplex w = convexHull ℝ (Set.range fun r ↦ wordMap w (simplexVertex r)) := by
  induction n with
  | zero =>
    simpa [wordSimplex_zero] using stdSimplex3_eq_convexHull
  | succ n ih =>
    rw [wordSimplex_succ, ih (Fin.tail w), rauzyMap_image_convexHull (w 0)
      (fun r ↦ wordMap_mem_stdSimplex3 (Fin.tail w) (simplexVertex_mem_stdSimplex3 r))]
    rfl

/-- Each cylinder triangle $\Delta_{\underline{i}}$ is convex. -/
theorem convex_wordSimplex {n : ℕ} (w : Fin n → Fin 3) : Convex ℝ (wordSimplex w) := by
  rw [wordSimplex_eq_convexHull]
  exact convex_convexHull ℝ _

/-- Permuting coordinates of `Vec3` by a permutation $\sigma \in S_3$. -/
noncomputable def permVec (σ : Equiv.Perm (Fin 3)) (x : Vec3) : Vec3 :=
  mkVec3 fun i ↦ x (σ.symm i)

@[simp]
lemma permVec_apply (σ : Equiv.Perm (Fin 3)) (x : Vec3) (i : Fin 3) :
    permVec σ x i = x (σ.symm i) := rfl

lemma permVec_mem_stdSimplex3 (σ : Equiv.Perm (Fin 3)) {x : Vec3} (hx : x ∈ stdSimplex3) :
    permVec σ x ∈ stdSimplex3 := by
  refine ⟨fun i ↦ hx.1 (σ.symm i), ?_⟩
  rw [← hx.2]
  exact Equiv.sum_comp σ.symm (fun i ↦ x i)

/-- Coordinate permutation on $\mathbb{R}^3$ is an isometry. -/
theorem isometry_permVec (σ : Equiv.Perm (Fin 3)) : Isometry (permVec σ) := by
  rw [isometry_iff_dist_eq]
  intro x y
  simp only [EuclideanSpace.dist_eq, Real.dist_eq]
  congr 1
  exact Equiv.sum_comp σ.symm (fun i ↦ |x i - y i| ^ 2)

/-- $S_3$-equivariance of the Rauzy maps: $T_{\sigma(j)}(\sigma \cdot x) = \sigma \cdot T_j(x)$. -/
theorem rauzyMap_permVec (σ : Equiv.Perm (Fin 3)) (j : Fin 3) (x : Vec3) :
    rauzyMap (σ j) (permVec σ x) = permVec σ (rauzyMap j x) := by
  refine mkVec3_ext fun i ↦ ?_
  by_cases hij : i = σ j
  · subst hij
    simp [rauzyMap_apply_self]
  · have hsymm : σ.symm i ≠ j := fun h ↦ hij (by rw [← h, Equiv.apply_symm_apply])
    simp [rauzyMap_apply_of_ne hij, rauzyMap_apply_of_ne hsymm]

/-- $S_3$-equivariance of finite word compositions. -/
theorem wordMap_perm (σ : Equiv.Perm (Fin 3)) {n : ℕ} (w : Fin n → Fin 3) (x : Vec3) :
    wordMap (fun k ↦ σ (w k)) (permVec σ x) = permVec σ (wordMap w x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [wordMap_succ, wordMap_succ]
    have htail : Fin.tail (fun k ↦ σ (w k)) = fun k ↦ σ (Fin.tail w k) := rfl
    rw [htail, ih (Fin.tail w) x, rauzyMap_permVec]

/-- $S_3$-equivariance of cylinder triangles: $\Delta_{\sigma(\underline{i})} =
\sigma(\Delta_{\underline{i}})$. -/
theorem wordSimplex_perm (σ : Equiv.Perm (Fin 3)) {n : ℕ} (w : Fin n → Fin 3) :
    wordSimplex (fun k ↦ σ (w k)) = permVec σ '' wordSimplex w := by
  ext y
  simp only [wordSimplex, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨wordMap w (permVec σ.symm x),
      ⟨permVec σ.symm x, permVec_mem_stdSimplex3 σ.symm hx, rfl⟩, ?_⟩
    rw [← wordMap_perm]
    congr 1
    exact mkVec3_ext fun i ↦ by simp
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨permVec σ x, permVec_mem_stdSimplex3 σ hx, wordMap_perm σ w x⟩

/-- The union of all level-$n$ cylinder triangles $\bigcup_{|\underline{i}| = n}
\Delta_{\underline{i}}$. -/
noncomputable def levelUnion (n : ℕ) : Set Vec3 :=
  ⋃ w : Fin n → Fin 3, wordSimplex w

@[simp]
lemma levelUnion_zero : levelUnion 0 = stdSimplex3 := by
  simp only [levelUnion, wordSimplex_zero]
  exact iUnion_const stdSimplex3

lemma levelUnion_succ (n : ℕ) : levelUnion (n + 1) = ⋃ j : Fin 3, rauzyMap j '' levelUnion n := by
  ext x
  simp only [levelUnion, mem_iUnion, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hx⟩
    rw [wordSimplex_succ] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨w 0, y, ⟨Fin.tail w, hy⟩, rfl⟩
  · rintro ⟨j, y, ⟨w, hy⟩, rfl⟩
    exact ⟨Fin.cons j w, by rw [wordSimplex_cons]; exact ⟨y, hy, rfl⟩⟩

lemma levelUnion_subset_stdSimplex3 (n : ℕ) : levelUnion n ⊆ stdSimplex3 := by
  rw [levelUnion]
  exact iUnion_subset wordSimplex_subset_stdSimplex3

lemma levelUnion_antitone : Antitone levelUnion := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero =>
    rw [levelUnion_zero]
    exact levelUnion_subset_stdSimplex3 1
  | succ n ih =>
    rw [levelUnion_succ (n + 1), levelUnion_succ n]
    have hsub : ⋃ j : Fin 3, rauzyMap j '' levelUnion n ⊆ levelUnion n := by
      rw [← levelUnion_succ]
      exact ih
    exact iUnion_mono fun j ↦ Set.image_mono hsub

lemma isCompact_levelUnion (n : ℕ) : IsCompact (levelUnion n) :=
  isCompact_iUnion isCompact_wordSimplex

lemma isClosed_levelUnion (n : ℕ) : IsClosed (levelUnion n) :=
  (isCompact_levelUnion n).isClosed

lemma levelUnion_nonempty (n : ℕ) : (levelUnion n).Nonempty :=
  (wordSimplex_nonempty (fun _ : Fin n ↦ (0 : Fin 3))).mono
    (subset_iUnion (fun w : Fin n → Fin 3 ↦ wordSimplex w) _)

/-- The **Rauzy gasket** $\mathcal{G} = \bigcap_{n=0}^{\infty} \bigcup_{|\underline{i}|=n}
\Delta_{\underline{i}} \subset \Delta$. -/
noncomputable def rauzyGasket : Set Vec3 :=
  ⋂ n : ℕ, levelUnion n

theorem rauzyGasket_subset_stdSimplex3 : rauzyGasket ⊆ stdSimplex3 := by
  rw [← levelUnion_zero]
  exact iInter_subset levelUnion 0

theorem rauzyGasket_subset_levelUnion (n : ℕ) : rauzyGasket ⊆ levelUnion n :=
  iInter_subset levelUnion n

theorem isClosed_rauzyGasket : IsClosed rauzyGasket :=
  isClosed_iInter isClosed_levelUnion

theorem isCompact_rauzyGasket : IsCompact rauzyGasket :=
  isCompact_stdSimplex3.of_isClosed_subset isClosed_rauzyGasket rauzyGasket_subset_stdSimplex3

/-- The Rauzy gasket is nonempty. -/
theorem rauzyGasket_nonempty : rauzyGasket.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    levelUnion (fun n ↦ levelUnion_antitone (Nat.le_succ n))
    levelUnion_nonempty (isCompact_levelUnion 0) isClosed_levelUnion

/-- Self-similarity of the Rauzy gasket: $\mathcal{G} = \bigcup_{j=0}^2 T_j(\mathcal{G})$. -/
theorem rauzyGasket_invariant : rauzyGasket = ⋃ j : Fin 3, rauzyMap j '' rauzyGasket := by
  have h_image : ∀ j : Fin 3,
      rauzyMap j '' (⋂ n : ℕ, levelUnion n) = ⋂ n : ℕ, rauzyMap j '' levelUnion n := by
    intro j
    apply Set.Subset.antisymm
    · exact image_iInter_subset _ _
    · intro y hy
      rw [mem_iInter] at hy
      have hy0 : y ∈ rauzyMap j '' stdSimplex3 := by
        simpa [levelUnion_zero] using hy 0
      obtain ⟨x, hx0, rfl⟩ := hy0
      refine ⟨x, mem_iInter.2 fun n ↦ ?_, rfl⟩
      obtain ⟨x', hx'n, hxeq⟩ := hy n
      have h_eq : x' = x := rauzyMap_injOn j (levelUnion_subset_stdSimplex3 n hx'n) hx0 hxeq
      exact h_eq ▸ hx'n
  calc rauzyGasket = ⋂ n : ℕ, levelUnion (n + 1) := by
        apply Set.Subset.antisymm
        · exact subset_iInter fun n ↦ iInter_subset levelUnion (n + 1)
        · exact iInter_mono fun n ↦ (levelUnion_antitone (Nat.le_succ n) :
            levelUnion (n + 1) ⊆ levelUnion n)
    _ = ⋂ n : ℕ, ⋃ j : Fin 3, rauzyMap j '' levelUnion n := by
        simp_rw [levelUnion_succ]
    _ = ⋃ j : Fin 3, ⋂ n : ℕ, rauzyMap j '' levelUnion n := by
        apply Set.Subset.antisymm
        · intro x hx
          rw [mem_iInter] at hx
          have hfin : ∃ j : Fin 3, ∀ᶠ n in Filter.atTop, x ∈ rauzyMap j '' levelUnion n := by
            by_contra! hall
            have hbound : ∀ j : Fin 3, ∃ N : ℕ, ∀ n ≥ N, x ∉ rauzyMap j '' levelUnion n := by
              intro j
              obtain ⟨N, -, hN⟩ := Filter.frequently_atTop.1 (hall j) 0
              exact ⟨N, fun n hn hmem ↦ hN (Set.image_mono (levelUnion_antitone hn) hmem)⟩
            choose N hN using hbound
            let M := max (N 0) (max (N 1) (N 2))
            obtain ⟨j, hj⟩ := mem_iUnion.1 (hx M)
            fin_cases j
            · exact hN 0 M (le_max_left _ _) hj
            · exact hN 1 M ((le_max_left _ _).trans (le_max_right _ _)) hj
            · exact hN 2 M ((le_max_right _ _).trans (le_max_right _ _)) hj
          obtain ⟨j, hj⟩ := hfin
          rw [Filter.eventually_atTop] at hj
          obtain ⟨N, hN⟩ := hj
          refine mem_iUnion.2 ⟨j, mem_iInter.2 fun n ↦ ?_⟩
          rcases le_or_gt N n with hle | hlt
          · exact hN n hle
          · exact Set.image_mono (levelUnion_antitone hlt.le) (hN N le_rfl)
        · exact iUnion_subset fun j ↦ iInter_mono fun n ↦
            subset_iUnion (fun i ↦ rauzyMap i '' levelUnion n) j
    _ = ⋃ j : Fin 3, rauzyMap j '' rauzyGasket := by
        simp_rw [rauzyGasket, h_image]

/-- Any invariant subset $S \subseteq \Delta$ is contained in $\mathcal{G}$. -/
theorem subset_rauzyGasket_of_invariant {S : Set Vec3} (hS_sub : S ⊆ stdSimplex3)
    (hS_eq : S = ⋃ j : Fin 3, rauzyMap j '' S) : S ⊆ rauzyGasket := by
  refine subset_iInter fun n ↦ ?_
  induction n with
  | zero => simpa [levelUnion_zero] using hS_sub
  | succ n ih =>
    rw [hS_eq, levelUnion_succ]
    exact iUnion_mono fun j ↦ Set.image_mono ih

/-- Definitional unfolding lemma for `simplexVertex`. -/
lemma simplexVertex_def (r : Fin 3) : simplexVertex r = mkVec3 (Pi.single r 1) := by
  dsimp only [simplexVertex]

/-- Definitional unfolding lemma for `levelUnion`. -/
lemma levelUnion_def (n : ℕ) : levelUnion n = ⋃ w : Fin n → Fin 3, wordSimplex w := by
  dsimp only [levelUnion]

end Papers.arxiv_2110_07264
