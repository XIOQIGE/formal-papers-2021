module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "A Rauzy fractal unbounded
   in all directions of the plane", arXiv:2102.02497v2 (arXiv:2102.02497),
   https://arxiv.org/abs/2102.02497, DOI: https://doi.org/10.5802/crmath.162. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_02497.CAdic
public import Papers.arxiv_2102_02497.Desubstitution
public import Papers.arxiv_2102_02497.RauzyFractal

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Broken-Line Geometry, Remark 2 Analysis, and Main Unboundedness Theorems

This module establishes the broken-line hyperplane distance theorems, the sharp analysis of
Remark 2 (both repaired theorems and a genuine-carrier counterexample to the literal unguarded
statement), and all headline results (Theorems 1, 1', 1'', and 2') from Mélodie Andrieu, *"A Rauzy
fractal unbounded in all directions of the plane"* (`arXiv:2102.02497v2`,
`Arxiv_Rauzy_fractalv2.tex`, under standard Lean axioms, Sections
1, 2, and 4):

1. **Proposition 2 and arbitrary-dimension hyperplane unboundedness**:
   `exists_gt_infDist_hyperplane_of_forall_diff_diagSubmodule` (`2 ≤ d`) and `prop_geom` (`d = 3`,
   ``), proving that any right-infinite word whose abelianized factor differences
   cover `ℤ^d ∩ Δ₀` has broken-line vertices at arbitrarily large Euclidean distance from every
   affine hyperplane.
2. **Remark 2 repairs and counterexample**:
   - `prop_geom_of_plane_ne_direction`: for any plane `P ⊆ ℝ^3` (`finrank P = 2`) whose integer
     lattice `P ∩ ℤ^3` is not trapped between two parallel lines in `P`, Proposition 2 holds for
     every affine plane `Π` with `Π.direction ≠ P`.
   - `prop_geom_of_plane_pos_normal`: if `P` also admits a normal vector in `Pᗮ` with strictly
     positive coordinates, Proposition 2 holds for all affine planes `Π` (including `Π` parallel to
     `P`).
   - `remark2Plane`, `remark2Word`, `not_remark2_literal`: on `P = {x ∈ ℝ^3 | x₀ + x₁ - x₂ = 0}`,
     `P ∩ ℤ^3` is not trapped between two parallel lines and `remark2Word` (containing all three
     letters infinitely often) realizes every vector in `P ∩ ℤ^3` as an abelianized factor
     difference, yet its broken line stays within Euclidean distance `1 / √3 < 1` of `Π = P` for
     all prefixes `p_k`.
3. **Main theorems**:
   - `isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_of_forall_diff_diagPlane`: geometric
     deduction via planes spanned by `f_w` and a direction vector of `Δ₀`.
   - Theorem 1 (`exists_arnouxRauzyWord_rauzyFractal_unboundedInAllDirections`,
     `isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedArWord`,
     `exists_arnouxRauzyWord_rauzyFractalOn_unboundedInAllDirections`).
   - Theorem 1' (`exists_cAdicWord_rauzyFractal_unboundedInAllDirections`,
     `isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedCAdicWord`,
     `exists_cAdicWord_rauzyFractalOn_unboundedInAllDirections`).
   - Theorem 1'' (`exists_strictEpisturmianWord_brokenLine_infDist_unbounded`,
     `isStrictEpisturmianWord_unbalancedEpisturmianWord`).
   - Theorem 2' (`IsStrictEpisturmianWord.admitsLetterFrequencies`,
     `letterFreqVec_linearIndependent_of_isStrictEpisturmianWord`).

## Main declarations

- `exists_gt_infDist_hyperplane_of_forall_diff_diagSubmodule`, `prop_geom`.
- `prop_geom_of_plane_ne_direction`, `prop_geom_of_plane_pos_normal`,
  `remark2Plane`, `remark2Word`, `not_remark2_literal`.
- `isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_of_forall_diff_diagPlane`,
  `isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedArWord`,
  `exists_arnouxRauzyWord_rauzyFractal_unboundedInAllDirections`,
  `exists_arnouxRauzyWord_rauzyFractalOn_unboundedInAllDirections`.
- `isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedCAdicWord`,
  `exists_cAdicWord_rauzyFractal_unboundedInAllDirections`,
  `exists_cAdicWord_rauzyFractalOn_unboundedInAllDirections`.
- `isStrictEpisturmianWord_unbalancedEpisturmianWord`,
  `exists_strictEpisturmianWord_brokenLine_infDist_unbounded`.
- `IsStrictEpisturmianWord.admitsLetterFrequencies`,
  `letterFreqVec_linearIndependent_of_isStrictEpisturmianWord`.

## Source correspondence

Anchored to `Arxiv_Rauzy_fractalv2.tex`:
- Section 1 (``, ``, ``,
  lines 176–190, 206–208) & Section 2 (``, ``,
  ``, lines 221–233, 247–250):
  `exists_arnouxRauzyWord_rauzyFractal_unboundedInAllDirections`,
  `exists_cAdicWord_rauzyFractal_unboundedInAllDirections`,
  `exists_strictEpisturmianWord_brokenLine_infDist_unbounded`,
  `letterFreqVec_linearIndependent_of_isStrictEpisturmianWord`.
- Section 4 (``, Remark 2, ``, lines 391–414):
  `prop_geom`, `prop_geom_of_plane_ne_direction`, `prop_geom_of_plane_pos_normal`,
  `not_remark2_literal`,
  `isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_of_forall_diff_diagPlane`,
  `exists_arnouxRauzyWord_rauzyFractal_unboundedInAllDirections`.

## Formalization Notes

In `Arxiv_Rauzy_fractalv2.tex`, Section 4, Remark 2 (lines 404–406)
states without further restriction on `P` or `Π` that Proposition 2 remains valid when `Δ₀` is
replaced by any plane `P` whose intersection with `ℤ^3` is not trapped between two parallel lines.
When the target plane `Π` is parallel to `P` and `P` meets `ℝ_{≥ 0}^3 \ {0}` nontrivially (for
instance `P : x₀ + x₁ - x₂ = 0`), a word in `{0, 1, 2}^ℕ` can realize all of `ℤ^3 ∩ P` as
abelianized factor differences while its broken line remains at bounded distance `≤ 1 / √3` from
`Π = P` (`not_remark2_literal`). The statement holds for all target planes `Π` with
`Π.direction ≠ P` (`prop_geom_of_plane_ne_direction`) — which covers every plane `Π` used in the
proof of Theorem 1 — and holds for all target planes `Π` without exception when `P` admits a
strictly positive normal (`prop_geom_of_plane_pos_normal`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_02497

open scoped RealInnerProductSpace

/-! ### 1. Affine Hyperplane Unit Normals and Euclidean Distance Formula -/

section HyperplaneDistance

private lemma exists_unit_normal_and_infDist {d : ℕ} (hd : 2 ≤ d)
    (ℋ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hℋ : Module.finrank ℝ ℋ.direction = d - 1) :
    ∃ p₀ ∈ (ℋ : Set (EuclideanSpace ℝ (Fin d))),
      ∃ n : EuclideanSpace ℝ (Fin d),
        ‖n‖ = 1 ∧ ℋ.direction = (Submodule.span ℝ {n})ᗮ ∧
          ∀ x : EuclideanSpace ℝ (Fin d),
            Metric.infDist x (ℋ : Set (EuclideanSpace ℝ (Fin d))) = |⟪x - p₀, n⟫| := by
  obtain ⟨p₀, hp₀⟩ :=
    nonempty_of_finrank_direction_pos (by omega : 0 < Module.finrank ℝ ℋ.direction)
  have horth_dim : Module.finrank ℝ ℋ.directionᗮ = 1 := by
    have htot := Submodule.finrank_add_eq_of_isCompl ℋ.direction.isCompl_orthogonal
    rw [hℋ, finrank_euclideanSpace_fin] at htot
    omega
  have horth_ne : ℋ.directionᗮ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at horth_dim; omega
  obtain ⟨u, hu_orth, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let n : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  have hn_orth : n ∈ ℋ.directionᗮ := ℋ.directionᗮ.smul_mem _ hu_orth
  have hn_norm : ‖n‖ = 1 := by
    simp [n, norm_smul, inv_mul_cancel₀ hu_pos.ne']
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn_norm; norm_num at hn_norm
  have hspan_eq : Submodule.span ℝ {n} = ℋ.directionᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact hn_orth
    · rw [finrank_span_singleton hn0, horth_dim]
  have hdir_eq : ℋ.direction = (Submodule.span ℝ {n})ᗮ := by
    rw [hspan_eq, Submodule.orthogonal_orthogonal]
  refine ⟨p₀, hp₀, n, hn_norm, hdir_eq, fun x ↦ le_antisymm ?_ ?_⟩
  · let y : EuclideanSpace ℝ (Fin d) := x - ⟪x - p₀, n⟫ • n
    have hy_sub : y - p₀ ∈ ℋ.direction := by
      rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hrew : y - p₀ = (x - p₀) - ⟪x - p₀, n⟫ • n := by simp [y]; abel
      rw [hrew, inner_sub_left, inner_smul_left]
      simp [hn_norm]
    have hy_mem : y ∈ (ℋ : Set (EuclideanSpace ℝ (Fin d))) := by
      have hvadd : (y - p₀) +ᵥ p₀ = y := sub_add_cancel y p₀
      rw [← hvadd]
      exact AffineSubspace.vadd_mem_of_mem_direction hy_sub hp₀
    calc
      Metric.infDist x (ℋ : Set (EuclideanSpace ℝ (Fin d)))
        ≤ dist x y := Metric.infDist_le_dist_of_mem hy_mem
      _ = |⟪x - p₀, n⟫| := by
        rw [dist_eq_norm]
        have hsub : x - y = ⟪x - p₀, n⟫ • n := by simp [y]
        rw [hsub, norm_smul, Real.norm_eq_abs, hn_norm, mul_one]
  · rw [Metric.le_infDist ⟨p₀, hp₀⟩]
    intro z hz
    have hz_sub : z - p₀ ∈ ℋ.direction := AffineSubspace.vsub_mem_direction hz hp₀
    have hzn0 : ⟪z - p₀, n⟫ = 0 := by
      rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_left] at hz_sub
      exact hz_sub
    have hxzn : ⟪x - z, n⟫ = ⟪x - p₀, n⟫ := by
      have hsplit : x - z = (x - p₀) - (z - p₀) := by abel
      rw [hsplit, inner_sub_left, hzn0, sub_zero]
    calc
      |⟪x - p₀, n⟫| = |⟪x - z, n⟫| := by rw [hxzn]
      _ ≤ ‖x - z‖ * ‖n‖ := abs_real_inner_le_norm (x - z) n
      _ = dist x z := by rw [hn_norm, mul_one, dist_eq_norm]

private lemma factor_abs_inner_le_two_mul_of_prefix_bound {d : ℕ} {w : ℕ → Fin d}
    {n : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hpref : ∀ k : ℕ, |⟪abelianizeEuclidean (List.infPrefix w k), n⟫| ≤ M)
    {u : List (Fin d)} (hu : u ∈ InfiniteWord.oneSidedWordFactors w) :
    |⟪abelianizeEuclidean u, n⟫| ≤ 2 * M := by
  obtain ⟨m, hm⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hu
  have happ : List.infPrefix w (m + u.length) = List.infPrefix w m ++ u := by
    rw [List.infPrefix_add, ← infSlice_eq_list_infSlice, hm]
  have hab : abelianizeEuclidean u =
      abelianizeEuclidean (List.infPrefix w (m + u.length)) -
        abelianizeEuclidean (List.infPrefix w m) := by
    rw [happ, abelianizeEuclidean_append, add_sub_cancel_left]
  rw [hab, inner_sub_left]
  have h1 := hpref (m + u.length)
  have h2 := hpref m
  linarith [abs_sub ⟪abelianizeEuclidean (List.infPrefix w (m + u.length)), n⟫
    ⟪abelianizeEuclidean (List.infPrefix w m), n⟫]

end HyperplaneDistance

/-! ### 2. Proposition 2 (`prop:geom`) and Arbitrary-Dimension Generalization -/

section PropGeom

/-- Arbitrary-dimension generalization of Proposition 2 (`2 ≤ d`): if every integer vector in
`ℤ^d ∩ Δ₀` occurs as `abelianize u - abelianize v` for finite factors `u, v` of `w : ℕ → Fin d`,
then for every affine hyperplane `ℋ` in `EuclideanSpace ℝ (Fin d)` and every `D : ℝ`, some prefix
`p_k(w)` has Euclidean distance strictly greater than `D` from `ℋ`. -/
theorem exists_gt_infDist_hyperplane_of_forall_diff_diagSubmodule {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d}
    (hw : ∀ x : Fin d → ℤ, intVecEuclidean x ∈ diagSubmodule d →
      ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
        ∃ v ∈ InfiniteWord.oneSidedWordFactors w, abelianize u - abelianize v = x)
    (ℋ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hℋ : Module.finrank ℝ ℋ.direction = d - 1) (D : ℝ) :
    ∃ k : ℕ, D < Metric.infDist (abelianizeEuclidean (List.infPrefix w k))
      (ℋ : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨p₀, _, n, hn_norm, _, hdist⟩ := exists_unit_normal_and_infDist hd ℋ hℋ
  let M : ℝ := max D 0 + |⟪p₀, n⟫| + 1
  have hM_pos : 0 < M := by
    have := le_max_right D 0
    have := abs_nonneg ⟪p₀, n⟫
    dsimp only [M]; linarith
  suffices hex : ∃ k : ℕ, M < |⟪abelianizeEuclidean (List.infPrefix w k), n⟫| by
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_⟩
    rw [hdist, inner_sub_left]
    have habs := abs_sub_abs_le_abs_sub ⟪abelianizeEuclidean (List.infPrefix w k), n⟫ ⟪p₀, n⟫
    have hDle := le_max_left D 0
    dsimp only [M] at hk
    linarith
  by_cases hconst : ∀ i j : Fin d, n i = n j
  · let i₀ : Fin d := ⟨0, by omega⟩
    let c : ℝ := n i₀
    have hn_eq : ∀ i : Fin d, n i = c := fun i ↦ hconst i i₀
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hn0 : n = 0 := by ext i; simp [hn_eq i, hc0]
      rw [hn0, norm_zero] at hn_norm
      norm_num at hn_norm
    have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
    obtain ⟨k, hk⟩ := exists_nat_gt (M / |c|)
    refine ⟨k, ?_⟩
    have hinner : ⟪abelianizeEuclidean (List.infPrefix w k), n⟫ = (k : ℝ) * c := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      change ∑ i : Fin d, n i * abelianizeEuclidean (List.infPrefix w k) i = (k : ℝ) * c
      simp_rw [hn_eq, ← Finset.mul_sum, sum_abelianizeEuclidean, List.length_infPrefix]
      ring
    rw [hinner, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact (div_lt_iff₀ hc_pos).mp hk
  · push Not at hconst
    obtain ⟨i, j, hij_val⟩ := hconst
    set δ : ℝ := |n i - n j|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hij_val)
    by_contra! hle
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / δ)
    have hNδ : 4 * M < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
    let x : Fin d → ℤ := (N : ℤ) • (Pi.single i 1 - Pi.single j 1)
    have hx_diag : intVecEuclidean x ∈ diagSubmodule d := by
      rw [mem_diagSubmodule_iff]
      have hsi : ∑ r : Fin d, (Pi.single i (1 : ℤ) : Fin d → ℤ) r = 1 := by simp
      have hsj : ∑ r : Fin d, (Pi.single j (1 : ℤ) : Fin d → ℤ) r = 1 := by simp
      have hsum_int : ∑ r : Fin d, x r = 0 := by
        simp [x, Finset.sum_sub_distrib, ← Finset.mul_sum, hsi, hsj]
      have hcast := congrArg (Int.cast (R := ℝ)) hsum_int
      simpa using hcast
    obtain ⟨u, hu, v, hv, hab⟩ := hw x hx_diag
    have hab_euc : abelianizeEuclidean u - abelianizeEuclidean v = intVecEuclidean x := by
      rw [abelianizeEuclidean_def, abelianizeEuclidean_def, ← intVecEuclidean_sub, hab]
    have hx_inner : |⟪intVecEuclidean x, n⟫| = (N : ℝ) * δ := by
      have hval : ⟪intVecEuclidean x, n⟫ = (N : ℝ) * (n i - n j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, intVecEuclidean_apply]
        change ∑ r : Fin d, n r * (x r : ℝ) = (N : ℝ) * (n i - n j)
        have hterm : ∀ r : Fin d, n r * (x r : ℝ) =
            (N : ℝ) * (n r * ((Pi.single i (1 : ℤ) : Fin d → ℤ) r : ℝ) -
              n r * ((Pi.single j (1 : ℤ) : Fin d → ℤ) r : ℝ)) := fun r ↦ by
          simp [x]; ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hi_sum : ∑ r : Fin d, n r * ((Pi.single i (1 : ℤ) : Fin d → ℤ) r : ℝ) = n i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro r _ hri; simp [Pi.single_eq_of_ne hri]
          · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
        have hj_sum : ∑ r : Fin d, n r * ((Pi.single j (1 : ℤ) : Fin d → ℤ) r : ℝ) = n j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
          · intro hj_abs; exact absurd (Finset.mem_univ j) hj_abs
        rw [hi_sum, hj_sum]
      rw [hval, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have hu_le := factor_abs_inner_le_two_mul_of_prefix_bound hle hu
    have hv_le := factor_abs_inner_le_two_mul_of_prefix_bound hle hv
    have hdiff_le : |⟪intVecEuclidean x, n⟫| ≤ 4 * M := by
      rw [← hab_euc, inner_sub_left]
      linarith [abs_sub ⟪abelianizeEuclidean u, n⟫ ⟪abelianizeEuclidean v, n⟫]
    linarith

/-- Proposition 2 (``): if every integer vector in `ℤ^3 ∩ Δ₀` is realized as
`abelianize u - abelianize v` for finite factors `u, v` of `w : ℕ → Fin 3`, then for every affine
plane `H` in `EuclideanSpace ℝ (Fin 3)` and every `D : ℝ`, there exists `k : ℕ` such that the
Euclidean distance from `abelianizeEuclidean (List.infPrefix w k)` to `H` exceeds `D`. -/
theorem prop_geom (w : ℕ → Fin 3)
    (hw : ∀ x : Fin 3 → ℤ, intVecEuclidean x ∈ diagPlane →
      ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
        ∃ v ∈ InfiniteWord.oneSidedWordFactors w, abelianize u - abelianize v = x)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hH : Module.finrank ℝ H.direction = 2) (D : ℝ) :
    ∃ k : ℕ, D < Metric.infDist (abelianizeEuclidean (List.infPrefix w k))
      (H : Set (EuclideanSpace ℝ (Fin 3))) :=
  exists_gt_infDist_hyperplane_of_forall_diff_diagSubmodule (by decide) hw H hH D

end PropGeom

/-! ### 3. Remark 2: Sharp Repaired Theorems and Genuine-Carrier Counterexample -/

section Remark2

/-- First sharp repair of Remark 2: for any plane `P ⊆ ℝ^3` (`finrank P = 2`) whose integer lattice
`P ∩ ℤ^3` is not trapped between two parallel lines in `P`, and any word `w : ℕ → Fin 3` realizing
every `x ∈ ℤ^3` with `intVecEuclidean x ∈ P` as `abelianize u - abelianize v`, the conclusion of
Proposition 2 holds for every affine plane `H` not parallel to `P` (`H.direction ≠ P`). -/
theorem prop_geom_of_plane_ne_direction
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} (hP : Module.finrank ℝ P = 2)
    (hP_lat : IsNotTrappedBetweenParallelLines P
      ((P : Set (EuclideanSpace ℝ (Fin 3))) ∩ Set.range intVecEuclidean))
    {w : ℕ → Fin 3}
    (hw : ∀ x : Fin 3 → ℤ, intVecEuclidean x ∈ P →
      ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
        ∃ v ∈ InfiniteWord.oneSidedWordFactors w, abelianize u - abelianize v = x)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hH : Module.finrank ℝ H.direction = 2) (hH_ne : H.direction ≠ P) (D : ℝ) :
    ∃ k : ℕ, D < Metric.infDist (abelianizeEuclidean (List.infPrefix w k))
      (H : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨p₀, _, n, _, hdir_eq, hdist⟩ := exists_unit_normal_and_infDist (by decide) H hH
  let M : ℝ := max D 0 + |⟪p₀, n⟫| + 1
  suffices hex : ∃ k : ℕ, M < |⟪abelianizeEuclidean (List.infPrefix w k), n⟫| by
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_⟩
    rw [hdist, inner_sub_left]
    have habs := abs_sub_abs_le_abs_sub ⟪abelianizeEuclidean (List.infPrefix w k), n⟫ ⟪p₀, n⟫
    have hDle := le_max_left D 0
    dsimp only [M] at hk
    linarith
  let nP : EuclideanSpace ℝ (Fin 3) := P.starProjection n
  have hnP_mem : nP ∈ P := P.starProjection_apply_mem n
  have hnP_ne : nP ≠ 0 := by
    intro h0
    have hn_orthP : n ∈ Pᗮ := by
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := P) n
      simpa [nP, h0] using hsub
    have hP_le : P ≤ H.direction := by
      intro z hz
      rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (Submodule.mem_orthogonal P n).mp hn_orthP z hz
    exact hH_ne (Submodule.eq_of_le_of_finrank_eq hP_le (hP.trans hH.symm)).symm
  by_contra! hle
  obtain ⟨z, ⟨hzP, x, rfl⟩, hz_gt⟩ :=
    (isNotTrappedBetweenParallelLines_iff.mp hP_lat) nP hnP_mem hnP_ne (4 * M)
  have hinner_eq : ⟪intVecEuclidean x, nP⟫ = ⟪intVecEuclidean x, n⟫ := by
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := P) n
    have h0 : ⟪intVecEuclidean x, n - nP⟫ = 0 :=
      (Submodule.mem_orthogonal P (n - nP)).mp horth (intVecEuclidean x) hzP
    rw [inner_sub_right] at h0
    linarith
  rw [hinner_eq] at hz_gt
  obtain ⟨u, hu, v, hv, hab⟩ := hw x hzP
  have hab_euc : abelianizeEuclidean u - abelianizeEuclidean v = intVecEuclidean x := by
    rw [abelianizeEuclidean_def, abelianizeEuclidean_def, ← intVecEuclidean_sub, hab]
  have hu_le := factor_abs_inner_le_two_mul_of_prefix_bound hle hu
  have hv_le := factor_abs_inner_le_two_mul_of_prefix_bound hle hv
  have hdiff_le : |⟪intVecEuclidean x, n⟫| ≤ 4 * M := by
    rw [← hab_euc, inner_sub_left]
    linarith [abs_sub ⟪abelianizeEuclidean u, n⟫ ⟪abelianizeEuclidean v, n⟫]
  linarith

/-- Second sharp repair of Remark 2: if `P ⊆ ℝ^3` (`finrank P = 2`) has integer lattice `P ∩ ℤ^3`
not trapped between two parallel lines in `P` and admits a normal vector `m ∈ Pᗮ` with strictly
positive coordinates, then Proposition 2 holds for all affine planes `H` in `ℝ^3` without exception.
-/
theorem prop_geom_of_plane_pos_normal
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} (hP : Module.finrank ℝ P = 2)
    (hP_lat : IsNotTrappedBetweenParallelLines P
      ((P : Set (EuclideanSpace ℝ (Fin 3))) ∩ Set.range intVecEuclidean))
    {m : EuclideanSpace ℝ (Fin 3)} (hm_orth : m ∈ Pᗮ) (hm_pos : ∀ i : Fin 3, 0 < m i)
    {w : ℕ → Fin 3}
    (hw : ∀ x : Fin 3 → ℤ, intVecEuclidean x ∈ P →
      ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
        ∃ v ∈ InfiniteWord.oneSidedWordFactors w, abelianize u - abelianize v = x)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hH : Module.finrank ℝ H.direction = 2) (D : ℝ) :
    ∃ k : ℕ, D < Metric.infDist (abelianizeEuclidean (List.infPrefix w k))
      (H : Set (EuclideanSpace ℝ (Fin 3))) := by
  by_cases hne : H.direction ≠ P
  · exact prop_geom_of_plane_ne_direction hP hP_lat hw H hH hne D
  · push Not at hne
    obtain ⟨p₀, _, n, hn_norm, hdir_eq, hdist⟩ := exists_unit_normal_and_infDist (by decide) H hH
    have hn_orthP : n ∈ Pᗮ := by
      rw [← hne, hdir_eq, Submodule.orthogonal_orthogonal]
      exact Submodule.subset_span (Set.mem_singleton n)
    have hdim_orth : Module.finrank ℝ Pᗮ = 1 := by
      have htot := Submodule.finrank_add_eq_of_isCompl P.isCompl_orthogonal
      rw [hP, finrank_euclideanSpace_fin] at htot
      omega
    have hm_ne : m ≠ 0 := by
      intro h0
      have h00 := hm_pos 0
      rw [h0] at h00
      simp at h00
    have hspan_m : Submodule.span ℝ {m} = Pᗮ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem]; exact hm_orth
      · rw [finrank_span_singleton hm_ne, hdim_orth]
    rw [← hspan_m] at hn_orthP
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn_orthP
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hc
      rw [← hc, norm_zero] at hn_norm
      norm_num at hn_norm
    let μ : ℝ := min (m 0) (min (m 1) (m 2))
    have hμ_pos : 0 < μ := lt_min (hm_pos 0) (lt_min (hm_pos 1) (hm_pos 2))
    have hcm_pos : 0 < |c| * μ := mul_pos (abs_pos.mpr hc_ne) hμ_pos
    let M : ℝ := max D 0 + |⟪p₀, n⟫| + 1
    obtain ⟨k, hk⟩ := exists_nat_gt (M / (|c| * μ))
    refine ⟨k, ?_⟩
    have hk_prod : M < (k : ℝ) * (|c| * μ) := (div_lt_iff₀ hcm_pos).mp hk
    have hm_ge : ∀ i : Fin 3, μ ≤ m i := fun i ↦ by
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hinner_m : (k : ℝ) * μ ≤ ⟪abelianizeEuclidean (List.infPrefix w k), m⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      change (k : ℝ) * μ ≤ ∑ i : Fin 3, m i * abelianizeEuclidean (List.infPrefix w k) i
      calc
        (k : ℝ) * μ = (∑ i : Fin 3, abelianizeEuclidean (List.infPrefix w k) i) * μ := by
          rw [sum_abelianizeEuclidean, List.length_infPrefix]
        _ = ∑ i : Fin 3, μ * abelianizeEuclidean (List.infPrefix w k) i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ i : Fin 3, m i * abelianizeEuclidean (List.infPrefix w k) i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hm_ge i) (by simp [Nat.cast_nonneg])
    have hinner_n : (k : ℝ) * (|c| * μ) ≤ |⟪abelianizeEuclidean (List.infPrefix w k), n⟫| := by
      rw [← hc, inner_smul_right, abs_mul]
      have hpos_m : 0 ≤ ⟪abelianizeEuclidean (List.infPrefix w k), m⟫ :=
        (mul_nonneg (Nat.cast_nonneg k) hμ_pos.le).trans hinner_m
      rw [abs_of_nonneg hpos_m]
      calc
        (k : ℝ) * (|c| * μ) = |c| * ((k : ℝ) * μ) := by ring
        _ ≤ |c| * ⟪abelianizeEuclidean (List.infPrefix w k), m⟫ :=
          mul_le_mul_of_nonneg_left hinner_m (abs_nonneg c)
    rw [hdist, inner_sub_left]
    have habs := abs_sub_abs_le_abs_sub ⟪abelianizeEuclidean (List.infPrefix w k), n⟫ ⟪p₀, n⟫
    have hDle := le_max_left D 0
    dsimp only [M] at hk_prod
    linarith

/-- Plane `P = {x ∈ ℝ^3 | x₀ + x₁ - x₂ = 0}` used as the genuine-carrier counterexample to the
unguarded parallel-plane case of Remark 2. -/
noncomputable def remark2Plane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.ker
    (((EuclideanSpace.proj (0 : Fin 3) + EuclideanSpace.proj (1 : Fin 3) -
      EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).toLinearMap)

theorem remark2Plane_def :
    remark2Plane = LinearMap.ker
      (((EuclideanSpace.proj (0 : Fin 3) + EuclideanSpace.proj (1 : Fin 3) -
        EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).toLinearMap) := by
  rfl

theorem mem_remark2Plane_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ remark2Plane ↔ x 0 + x 1 - x 2 = 0 := by
  simp [remark2Plane_def]

/-- `remark2Plane` has dimension `2` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem finrank_remark2Plane : Module.finrank ℝ remark2Plane = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [e₀] at h
  have hcompl : IsCompl (Submodule.span ℝ {e₀}) remark2Plane := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]
      rintro x ⟨hspan, hker⟩
      rcases Submodule.mem_span_singleton.mp hspan with ⟨c, rfl⟩
      have hker' := mem_remark2Plane_iff.mp hker
      have hc0 : c = 0 := by simpa [e₀] using hker'
      simp [hc0]
    · rw [eq_top_iff]
      intro x _
      let c : ℝ := x 0 + x 1 - x 2
      have h1 : c • e₀ ∈ Submodule.span ℝ {e₀} := Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
      have h2 : x - c • e₀ ∈ remark2Plane := by
        rw [mem_remark2Plane_iff]
        simp [e₀, c]
        ring
      have hdecomp : x = c • e₀ + (x - c • e₀) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup h1 h2
  have htot := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [finrank_span_singleton he₀_ne, finrank_euclideanSpace_fin] at htot
  omega

/-- `remark2Plane` is distinct from `diagPlane`. -/
theorem remark2Plane_ne_diagPlane : remark2Plane ≠ diagPlane := by
  intro heq
  let v : EuclideanSpace ℝ (Fin 3) := intVecEuclidean ![1, 0, 1]
  have hv1 : v ∈ remark2Plane := by rw [mem_remark2Plane_iff]; norm_num [v]
  rw [heq, mem_diagPlane_iff] at hv1
  norm_num [v] at hv1

/-- The integer lattice `remark2Plane ∩ ℤ^3` is not trapped between any two parallel lines in
`remark2Plane`. -/
theorem isNotTrappedBetweenParallelLines_remark2Plane :
    IsNotTrappedBetweenParallelLines remark2Plane
      ((remark2Plane : Set (EuclideanSpace ℝ (Fin 3))) ∩ Set.range intVecEuclidean) := by
  rw [isNotTrappedBetweenParallelLines_iff]
  intro v hvP hv0 M
  let b₁ : EuclideanSpace ℝ (Fin 3) := intVecEuclidean ![1, 0, 1]
  let b₂ : EuclideanSpace ℝ (Fin 3) := intVecEuclidean ![0, 1, 1]
  have hb₁_mem : b₁ ∈ remark2Plane := by rw [mem_remark2Plane_iff]; norm_num [b₁]
  have hb₂_mem : b₂ ∈ remark2Plane := by rw [mem_remark2Plane_iff]; norm_num [b₂]
  have hv_decomp : v = v 0 • b₁ + v 1 • b₂ := by
    have hv_eq := mem_remark2Plane_iff.mp hvP
    ext i
    fin_cases i <;> simp [b₁, b₂]; linarith
  have hinner_ne : ⟪b₁, v⟫ ≠ 0 ∨ ⟪b₂, v⟫ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hv_self : ⟪v, v⟫ = 0 := by
      have hleft : ⟪v, v⟫ = ⟪v 0 • b₁ + v 1 • b₂, v⟫ := by rw [← hv_decomp]
      rw [hleft, inner_add_left, inner_smul_left, inner_smul_left, hboth.1, hboth.2]
      simp
    exact hv0 (inner_self_eq_zero.mp hv_self)
  rcases hinner_ne with h1 | h2
  · obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / |⟪b₁, v⟫|)
    have hsmul : intVecEuclidean ((N : ℤ) • ![1, 0, 1]) = (N : ℝ) • b₁ := by
      ext i; fin_cases i <;> simp [b₁]
    refine ⟨intVecEuclidean ((N : ℤ) • ![1, 0, 1]), ⟨?_, (N : ℤ) • ![1, 0, 1], rfl⟩, ?_⟩
    · rw [hsmul]
      exact remark2Plane.smul_mem (N : ℝ) hb₁_mem
    · rw [hsmul, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      have hgt := (div_lt_iff₀ (abs_pos.mpr h1)).mp hN
      linarith [le_max_left M 0]
  · obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / |⟪b₂, v⟫|)
    have hsmul : intVecEuclidean ((N : ℤ) • ![0, 1, 1]) = (N : ℝ) • b₂ := by
      ext i; fin_cases i <;> simp [b₂]
    refine ⟨intVecEuclidean ((N : ℤ) • ![0, 1, 1]), ⟨?_, (N : ℤ) • ![0, 1, 1], rfl⟩, ?_⟩
    · rw [hsmul]
      exact remark2Plane.smul_mem (N : ℝ) hb₂_mem
    · rw [hsmul, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      have hgt := (div_lt_iff₀ (abs_pos.mpr h2)).mp hN
      linarith [le_max_left M 0]

private def remark2BitBlock (k : ℕ) : List (Fin 2) :=
  List.replicate ((Nat.unpair k).1 + 1) 0 ++ List.replicate ((Nat.unpair k).2 + 1) 1

private def remark2CumBits : ℕ → List (Fin 2)
  | 0 => []
  | k + 1 => remark2CumBits k ++ remark2BitBlock k

private lemma remark2CumBits_prefix {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    remark2CumBits k₁ <+: remark2CumBits k₂ := by
  induction k₂, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k₂ _ ih => exact ih.trans (List.prefix_append _ _)

private lemma length_remark2CumBits_ge (k : ℕ) : 2 * k ≤ (remark2CumBits k).length := by
  induction k with
  | zero => simp [remark2CumBits]
  | succ k ih =>
    simp only [remark2CumBits, remark2BitBlock, List.length_append, List.length_replicate]
    omega

private def remark2BitSeq (m : ℕ) : Fin 2 :=
  (remark2CumBits (m + 1))[m]'(by have := length_remark2CumBits_ge (m + 1); omega)

private lemma infPrefix_remark2BitSeq_cum (k : ℕ) :
    List.infPrefix remark2BitSeq (remark2CumBits k).length = remark2CumBits k := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_infPrefix]
  change (remark2CumBits (i + 1))[i]'(by have := length_remark2CumBits_ge (i + 1); omega) =
    (remark2CumBits k)[i]'hi₂
  have hi_len₁ : i < (remark2CumBits (i + 1)).length := by
    have := length_remark2CumBits_ge (i + 1); omega
  rcases remark2CumBits_prefix (le_max_left (i + 1) k) with ⟨t₁, ht₁⟩
  rcases remark2CumBits_prefix (le_max_right (i + 1) k) with ⟨t₂, ht₂⟩
  have h1 := List.getElem_append_left (bs := t₁) hi_len₁ (h' := by rw [List.length_append]; omega)
  have h2 := List.getElem_append_left (bs := t₂) hi₂ (h' := by rw [List.length_append]; omega)
  simp only [ht₁] at h1
  simp only [ht₂] at h2
  exact h1.symm.trans h2

private def pairExpand (L : List (Fin 2)) : List (Fin 3) :=
  L.flatMap (fun b ↦ if b = 0 then [0, 2] else [1, 2])

private lemma pairExpand_append (L₁ L₂ : List (Fin 2)) :
    pairExpand (L₁ ++ L₂) = pairExpand L₁ ++ pairExpand L₂ :=
  List.flatMap_append

private lemma abelianize_pairExpand_replicate_zero (a : ℕ) :
    abelianize (pairExpand (List.replicate a 0)) = ![(a : ℤ), 0, (a : ℤ)] := by
  induction a with
  | zero => ext i; fin_cases i <;> simp [pairExpand]
  | succ a ih =>
    rw [List.replicate_succ, ← List.singleton_append, pairExpand_append, abelianize_append, ih]
    ext i
    fin_cases i <;> simp [pairExpand] <;> omega

private lemma abelianize_pairExpand_replicate_one (c : ℕ) :
    abelianize (pairExpand (List.replicate c 1)) = ![0, (c : ℤ), (c : ℤ)] := by
  induction c with
  | zero => ext i; fin_cases i <;> simp [pairExpand]
  | succ c ih =>
    rw [List.replicate_succ, ← List.singleton_append, pairExpand_append, abelianize_append, ih]
    ext i
    fin_cases i <;> simp [pairExpand] <;> omega

/-- Explicit right-infinite word over `Fin 3` concatenating `{[0, 2], [1, 2]}` blocks so that all
three letters occur infinitely often, every vector in `remark2Plane ∩ ℤ^3` is realized as an
abelianized factor difference, and every prefix remains at bounded distance from `remark2Plane`. -/
def remark2Word (n : ℕ) : Fin 3 :=
  if n % 2 = 0 then
    if remark2BitSeq (n / 2) = 0 then 0 else 1
  else 2

private lemma infPrefix_remark2Word_two_mul (m : ℕ) :
    List.infPrefix remark2Word (2 * m) = pairExpand (List.infPrefix remark2BitSeq m) := by
  induction m with
  | zero => simp [pairExpand]
  | succ m ih =>
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hstep, List.infPrefix_succ, List.infPrefix_succ, ih, List.infPrefix_succ,
      pairExpand_append, List.append_assoc]
    congr 1
    have heven : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    have hodd : (2 * m + 1) % 2 = 1 := by omega
    by_cases hb : remark2BitSeq m = 0 <;> simp [remark2Word, pairExpand, heven, hdiv, hodd, hb]

private lemma remark2Word_prefix_balance (k : ℕ) :
    0 ≤ abelianizeEuclidean (List.infPrefix remark2Word k) 0 +
        abelianizeEuclidean (List.infPrefix remark2Word k) 1 -
        abelianizeEuclidean (List.infPrefix remark2Word k) 2 ∧
      abelianizeEuclidean (List.infPrefix remark2Word k) 0 +
        abelianizeEuclidean (List.infPrefix remark2Word k) 1 -
        abelianizeEuclidean (List.infPrefix remark2Word k) 2 ≤ 1 := by
  have hpair : ∀ m : ℕ,
      abelianizeEuclidean (List.infPrefix remark2Word (2 * m)) 0 +
        abelianizeEuclidean (List.infPrefix remark2Word (2 * m)) 1 -
        abelianizeEuclidean (List.infPrefix remark2Word (2 * m)) 2 = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [abelianizeEuclidean_apply] at ih
      have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hstep, List.infPrefix_succ, List.infPrefix_succ, List.append_assoc,
        abelianizeEuclidean_append]
      have heven : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      have hodd : (2 * m + 1) % 2 = 1 := by omega
      by_cases hb : remark2BitSeq m = 0 <;>
        simp [remark2Word, heven, hdiv, hodd, hb] <;> linarith
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [hpair m]; exact ⟨le_rfl, zero_le_one⟩
  · rw [List.infPrefix_succ, abelianizeEuclidean_append]
    have heven : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    have h0 := hpair m
    simp only [abelianizeEuclidean_apply] at h0
    by_cases hb : remark2BitSeq m = 0 <;>
      simp [remark2Word, heven, hdiv, hb] <;> constructor <;> linarith

/-- Every letter `a : Fin 3` occurs infinitely often in `remark2Word`. -/
theorem infinite_occurrences_remark2Word (a : Fin 3) :
    Set.Infinite {n : ℕ | remark2Word n = a} := by
  have hlt : ∀ x y, x < y → (remark2CumBits x).length < (remark2CumBits y).length := by
    intro x y hxy
    induction y, Nat.succ_le_of_lt hxy using Nat.le_induction with
    | base =>
      simp only [remark2CumBits, remark2BitBlock, List.length_append, List.length_replicate]
      omega
    | succ y _ ih =>
      simp only [remark2CumBits, remark2BitBlock, List.length_append, List.length_replicate]
      omega
  fin_cases a
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ 2 * (remark2CumBits (Nat.pair k 0)).length) ?_ ?_
    · intro k₁ k₂ heq
      dsimp only at heq
      have hlen : (remark2CumBits (Nat.pair k₁ 0)).length =
          (remark2CumBits (Nat.pair k₂ 0)).length := by omega
      have hp : Nat.pair k₁ 0 = Nat.pair k₂ 0 := by
        rcases lt_trichotomy (Nat.pair k₁ 0) (Nat.pair k₂ 0) with h | h | h
        · exact absurd hlen (hlt _ _ h).ne
        · exact h
        · exact absurd hlen.symm (hlt _ _ h).ne
      have hu := congrArg Nat.unpair hp
      rw [Nat.unpair_pair, Nat.unpair_pair] at hu
      exact Prod.mk.inj hu |>.1
    · intro k
      set idx := Nat.pair k 0
      set m := (remark2CumBits idx).length
      have hblk_eq : remark2BitBlock idx =
          0 :: (List.replicate k 0 ++ List.replicate 1 1) := by
        simp [remark2BitBlock, idx, Nat.unpair_pair, List.replicate_succ]
      have hbit : remark2BitSeq m = 0 := by
        have hpref := infPrefix_remark2BitSeq_cum (idx + 1)
        have hm_lt : m < (remark2CumBits (idx + 1)).length := by
          simp [m, remark2CumBits, hblk_eq]
        have hget := congrArg (fun l : List (Fin 2) ↦ l[m]?) hpref
        have hlhs : (List.infPrefix remark2BitSeq (remark2CumBits (idx + 1)).length)[m]? =
            some (remark2BitSeq m) := by
          rw [List.getElem?_eq_getElem (by simp [hm_lt]), List.getElem_infPrefix]
        have hrhs : (remark2CumBits (idx + 1))[m]? = some 0 := by
          rw [List.getElem?_eq_getElem hm_lt]
          have hcum : remark2CumBits (idx + 1) =
              remark2CumBits idx ++ (0 :: (List.replicate k 0 ++ List.replicate 1 1)) := by
            rw [remark2CumBits, hblk_eq]
          simp only [hcum]
          rw [List.getElem_append_right (le_refl m)]
          simp [m]
        exact Option.some.inj (hlhs.symm.trans (hget.trans hrhs))
      change remark2Word (2 * m) = 0
      have heven : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [remark2Word, heven, hdiv, hbit]
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ 2 * ((remark2CumBits (Nat.pair 0 k)).length + 1)) ?_ ?_
    · intro k₁ k₂ heq
      dsimp only at heq
      have hlen : (remark2CumBits (Nat.pair 0 k₁)).length =
          (remark2CumBits (Nat.pair 0 k₂)).length := by omega
      have hp : Nat.pair 0 k₁ = Nat.pair 0 k₂ := by
        rcases lt_trichotomy (Nat.pair 0 k₁) (Nat.pair 0 k₂) with h | h | h
        · exact absurd hlen (hlt _ _ h).ne
        · exact h
        · exact absurd hlen.symm (hlt _ _ h).ne
      have hu := congrArg Nat.unpair hp
      rw [Nat.unpair_pair, Nat.unpair_pair] at hu
      exact Prod.mk.inj hu |>.2
    · intro k
      set idx := Nat.pair 0 k
      set m := (remark2CumBits idx).length + 1
      have hblk_eq : remark2BitBlock idx = 0 :: 1 :: List.replicate k 1 := by
        simp [remark2BitBlock, idx, Nat.unpair_pair, List.replicate_succ]
      have hbit : remark2BitSeq m = 1 := by
        have hpref := infPrefix_remark2BitSeq_cum (idx + 1)
        have hm_lt : m < (remark2CumBits (idx + 1)).length := by
          simp [m, remark2CumBits, hblk_eq]
        have hget := congrArg (fun l : List (Fin 2) ↦ l[m]?) hpref
        have hlhs : (List.infPrefix remark2BitSeq (remark2CumBits (idx + 1)).length)[m]? =
            some (remark2BitSeq m) := by
          rw [List.getElem?_eq_getElem (by simp [hm_lt]), List.getElem_infPrefix]
        have hrhs : (remark2CumBits (idx + 1))[m]? = some 1 := by
          rw [List.getElem?_eq_getElem hm_lt]
          have hcum : remark2CumBits (idx + 1) =
              remark2CumBits idx ++ (0 :: 1 :: List.replicate k 1) := by
            rw [remark2CumBits, hblk_eq]
          simp only [hcum]
          rw [List.getElem_append_right (by omega : (remark2CumBits idx).length ≤ m)]
          have hsub : m - (remark2CumBits idx).length = 1 := by omega
          simp [hsub]
        exact Option.some.inj (hlhs.symm.trans (hget.trans hrhs))
      change remark2Word (2 * m) = 1
      have heven : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [remark2Word, heven, hdiv, hbit]
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
      (fun k₁ k₂ h ↦ by dsimp only at h; omega) fun k ↦ ?_
    change remark2Word (2 * k + 1) = 2
    have hodd : (2 * k + 1) % 2 = 1 := by omega
    simp [remark2Word, hodd]

/-- Every integer vector `x : Fin 3 → ℤ` in `remark2Plane` occurs as `abelianize u - abelianize v`
for two finite factors `u, v` of `remark2Word`. -/
theorem exists_factors_abelianize_sub_eq_remark2Word (x : Fin 3 → ℤ)
    (hx : intVecEuclidean x ∈ remark2Plane) :
    ∃ u ∈ InfiniteWord.oneSidedWordFactors remark2Word,
      ∃ v ∈ InfiniteWord.oneSidedWordFactors remark2Word,
        abelianize u - abelianize v = x := by
  have hblock_fac : ∀ a c : ℕ,
      pairExpand (List.replicate (a + 1) 0 ++ List.replicate (c + 1) 1) ∈
        InfiniteWord.oneSidedWordFactors remark2Word := fun a c ↦ by
    let k := Nat.pair a c
    have hblk : remark2BitBlock k = List.replicate (a + 1) 0 ++ List.replicate (c + 1) 1 := by
      simp [remark2BitBlock, k, Nat.unpair_pair]
    have hinf_bit : remark2BitBlock k <:+: remark2CumBits (k + 1) :=
      ⟨remark2CumBits k, [], by simp [remark2CumBits]⟩
    rcases hinf_bit with ⟨s, t, hst⟩
    have hinf_exp : pairExpand (remark2BitBlock k) <:+:
        List.infPrefix remark2Word (2 * (remark2CumBits (k + 1)).length) := by
      rw [infPrefix_remark2Word_two_mul, infPrefix_remark2BitSeq_cum, ← hst, pairExpand_append,
        pairExpand_append]
      exact ⟨pairExpand s, pairExpand t, rfl⟩
    rw [← hblk]
    exact mem_oneSidedWordFactors_iff_exists_infix_infPrefix.mpr ⟨_, hinf_exp⟩
  have hx_eq : x 0 + x 1 - x 2 = 0 := by
    have h := mem_remark2Plane_iff.mp hx
    simp only [intVecEuclidean_apply] at h
    exact_mod_cast h
  let a₁ : ℕ := (x 0).toNat
  let a₂ : ℕ := (-x 0).toNat
  let c₁ : ℕ := (x 1).toNat
  let c₂ : ℕ := (-x 1).toNat
  let u := pairExpand (List.replicate (a₁ + 1) 0 ++ List.replicate (c₁ + 1) 1)
  let v := pairExpand (List.replicate (a₂ + 1) 0 ++ List.replicate (c₂ + 1) 1)
  refine ⟨u, hblock_fac a₁ c₁, v, hblock_fac a₂ c₂, ?_⟩
  have hab_u : abelianize u =
      ![((a₁ + 1 : ℕ) : ℤ), ((c₁ + 1 : ℕ) : ℤ), ((a₁ + 1 : ℕ) : ℤ) + ((c₁ + 1 : ℕ) : ℤ)] := by
    dsimp only [u]
    rw [pairExpand_append, abelianize_append, abelianize_pairExpand_replicate_zero,
      abelianize_pairExpand_replicate_one]
    ext i; fin_cases i <;> simp
  have hab_v : abelianize v =
      ![((a₂ + 1 : ℕ) : ℤ), ((c₂ + 1 : ℕ) : ℤ), ((a₂ + 1 : ℕ) : ℤ) + ((c₂ + 1 : ℕ) : ℤ)] := by
    dsimp only [v]
    rw [pairExpand_append, abelianize_append, abelianize_pairExpand_replicate_zero,
      abelianize_pairExpand_replicate_one]
    ext i; fin_cases i <;> simp
  rw [hab_u, hab_v]
  ext i
  fin_cases i
  · simp [a₁, a₂]
  · simp [c₁, c₂]
  · simp [a₁, a₂, c₁, c₂]; omega

/-- Every prefix of `remark2Word` lies at Euclidean distance at most `1` (indeed `≤ 1 / √3`) from
the affine plane `remark2Plane.toAffineSubspace`. -/
theorem infDist_remark2Word_le_one (k : ℕ) :
    Metric.infDist (abelianizeEuclidean (List.infPrefix remark2Word k))
      (remark2Plane.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 3))) ≤ 1 := by
  set p := abelianizeEuclidean (List.infPrefix remark2Word k)
  set c : ℝ := p 0 + p 1 - p 2
  obtain ⟨hc0, hc1⟩ := remark2Word_prefix_balance k
  let q : EuclideanSpace ℝ (Fin 3) := p - WithLp.toLp 2 ![c, 0, 0]
  have hq_mem : q ∈ (remark2Plane.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 3))) := by
    change q ∈ remark2Plane
    rw [mem_remark2Plane_iff]
    simp [q, c]
    ring
  calc
    Metric.infDist p (remark2Plane.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 3)))
      ≤ dist p q := Metric.infDist_le_dist_of_mem hq_mem
    _ = |c| := by
      rw [dist_eq_norm]
      have hsub : p - q = WithLp.toLp 2 ![c, 0, 0] := by simp [q]
      rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Real.sqrt_sq_eq_abs]
    _ ≤ 1 := abs_le.mpr ⟨by dsimp only [c]; linarith, hc1⟩

/-- Genuine-carrier counterexample to the literal unguarded statement of Remark 2: there exist a
2-dimensional plane `P ≠ diagPlane` whose integer lattice `P ∩ ℤ^3` is not trapped between any two
parallel lines in `P`, a word `w : ℕ → Fin 3` in which every letter occurs infinitely often and
every vector in `P ∩ ℤ^3` is realized as `abelianize u - abelianize v` for factors `u, v` of `w`,
an affine plane `H` in `ℝ^3`, and `D = 1 ≥ 0` such that no prefix `p_k(w)` exceeds distance `D`
from `H`. -/
theorem not_remark2_literal :
    ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (w : ℕ → Fin 3)
      (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (D : ℝ),
      Module.finrank ℝ P = 2 ∧
      P ≠ diagPlane ∧
      IsNotTrappedBetweenParallelLines P
        ((P : Set (EuclideanSpace ℝ (Fin 3))) ∩ Set.range intVecEuclidean) ∧
      (∀ a : Fin 3, Set.Infinite {n : ℕ | w n = a}) ∧
      (∀ x : Fin 3 → ℤ, intVecEuclidean x ∈ P →
        ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
          ∃ v ∈ InfiniteWord.oneSidedWordFactors w, abelianize u - abelianize v = x) ∧
      Module.finrank ℝ H.direction = 2 ∧
      0 ≤ D ∧
      ¬ ∃ k : ℕ, D < Metric.infDist (abelianizeEuclidean (List.infPrefix w k))
        (H : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨remark2Plane, remark2Word, remark2Plane.toAffineSubspace, 1, finrank_remark2Plane,
    remark2Plane_ne_diagPlane, isNotTrappedBetweenParallelLines_remark2Plane,
    infinite_occurrences_remark2Word, exists_factors_abelianize_sub_eq_remark2Word, ?_,
    zero_le_one, ?_⟩
  · rw [Submodule.toAffineSubspace_direction]
    exact finrank_remark2Plane
  · rintro ⟨k, hk⟩
    linarith [infDist_remark2Word_le_one k]

end Remark2

/-! ### 4. Headline Theorems: Theorems 1, 1', 1'', and 2' -/

section MainTheorems

/-- Geometric bridge of Section 4 (``, lines 412–414): if `w : ℕ → Fin 3` admits
letter frequencies and realizes every integer vector in `ℤ^3 ∩ Δ₀` as a difference of abelianized
factors, then applying `prop_geom` to planes spanned by `freqVecEuclidean w` and a vector of
`diagPlane` shows that `rauzyFractal w` is unbounded in all directions of `diagPlane`. -/
theorem isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_of_forall_diff_diagPlane
    {w : ℕ → Fin 3} (hw_freq : AdmitsLetterFrequencies w)
    (hw_diff : ∀ x : Fin 3 → ℤ, intVecEuclidean x ∈ diagPlane →
      ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
        ∃ v ∈ InfiniteWord.oneSidedWordFactors w, abelianize u - abelianize v = x) :
    IsUnboundedInAllDirectionsOfDiagPlane (rauzyFractal w) := by
  refine isUnboundedInAllDirectionsOfPlane_iff_forall_gt_abs_inner.mpr
    ⟨rauzyFractal_subset_diagPlane w, fun v hvΔ hv0 M ↦ ?_⟩
  let vΔ : diagPlane := ⟨v, hvΔ⟩
  have hvΔ0 : vΔ ≠ 0 := fun h0 ↦ hv0 (congrArg Subtype.val h0)
  let Lsub : Submodule ℝ diagPlane := (Submodule.span ℝ ({vΔ} : Set diagPlane))ᗮ
  have hfin_Lsub : Module.finrank ℝ Lsub = 1 := by
    have htot := Submodule.finrank_add_eq_of_isCompl
      (Submodule.span ℝ ({vΔ} : Set diagPlane)).isCompl_orthogonal
    rw [finrank_span_singleton hvΔ0, finrank_diagPlane] at htot
    dsimp only [Lsub]
    omega
  have hLsub_ne : Lsub ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfin_Lsub; omega
  obtain ⟨uΔ, hu_orth, huΔ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLsub_ne
  let u : EuclideanSpace ℝ (Fin 3) := uΔ
  have huΔ_mem : u ∈ diagPlane := uΔ.2
  have hu0 : u ≠ 0 := fun h0 ↦ huΔ0 (Subtype.ext h0)
  have huv_orth : ⟪u, v⟫ = 0 := by
    have h := (Submodule.mem_orthogonal_singleton_iff_inner_left (u := vΔ) (v := uΔ)).mp hu_orth
    exact h
  -- Plane `H` spanned by `f_w` and `u ∈ Δ₀`
  let P_u : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ {freqVecEuclidean w} ⊔ Submodule.span ℝ {u}
  have hf_ne : freqVecEuclidean w ≠ 0 := by
    intro h0
    have hsum := sum_freqVecEuclidean_eq_one hw_freq
    rw [h0] at hsum
    simp at hsum
  have hdisj : Disjoint (Submodule.span ℝ {freqVecEuclidean w}) (Submodule.span ℝ {u}) :=
    (isCompl_span_freqVecEuclidean_diagPlane hw_freq).disjoint.mono_right
      (by rw [Submodule.span_singleton_le_iff_mem]; exact huΔ_mem)
  have hfin_Pu : Module.finrank ℝ P_u = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {freqVecEuclidean w}) (Submodule.span ℝ {u})
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hf_ne,
      finrank_span_singleton hu0] at h
    exact h
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := P_u.toAffineSubspace
  have hH_dim : Module.finrank ℝ H.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction]
    exact hfin_Pu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨k, hk⟩ := prop_geom w hw_diff H hH_dim (max M 0 / ‖v‖)
  set xk := abelianizeEuclidean (List.infPrefix w k)
  set yk := obliqueProj w xk
  refine ⟨yk, obliqueProj_abelianizeEuclidean_infPrefix_mem_rauzyFractal w k, ?_⟩
  have hyk_mem : yk ∈ diagPlane := obliqueProj_mem_diagSubmodule w xk
  -- Orthogonal decomposition inside `diagPlane = ℝ ∙ u ⊕⊥ ℝ ∙ v`
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let ck : ℝ := ⟪yk, u⟫ / ‖u‖ ^ 2
  let dk : ℝ := ⟪yk, v⟫ / ‖v‖ ^ 2
  have hyk_eq : yk = ck • u + dk • v := by
    let wΔ : diagPlane := ⟨yk - (ck • u + dk • v),
      diagPlane.sub_mem hyk_mem (diagPlane.add_mem (diagPlane.smul_mem ck huΔ_mem)
        (diagPlane.smul_mem dk hvΔ))⟩
    have hw_orth_v : wΔ ∈ Lsub := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      change ⟪yk - (ck • u + dk • v), v⟫ = 0
      have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, huv_orth, hvv]
      simp [dk, div_mul_cancel₀ _ (pow_ne_zero 2 hv_pos.ne')]
    have hspan_u : Submodule.span ℝ ({uΔ} : Set diagPlane) = Lsub := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem]; exact hu_orth
      · rw [finrank_span_singleton huΔ0, hfin_Lsub]
    rw [← hspan_u] at hw_orth_v
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hw_orth_v
    have hval := congrArg (fun z : diagPlane ↦ ⟪(z : EuclideanSpace ℝ (Fin 3)), u⟫) ht
    dsimp only [wΔ] at hval
    have huu : ⟪(uΔ : EuclideanSpace ℝ (Fin 3)), u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    have huu' : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv_orth]
    simp only [Submodule.coe_smul_of_tower, inner_smul_left, inner_sub_left, inner_add_left,
      RCLike.conj_to_real, huu, huu', hvu, mul_zero, add_zero] at hval
    have hrhs0 : ⟪yk, u⟫ - ck * ‖u‖ ^ 2 = 0 := by
      dsimp only [ck]
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hu_pos.ne'), sub_self]
    rw [hrhs0] at hval
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp hval with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 hu_pos.ne')
    rw [ht0, zero_smul] at ht
    have hsub0 : yk - (ck • u + dk • v) = 0 := congrArg Subtype.val ht.symm
    exact sub_eq_zero.mp hsub0
  let pk : EuclideanSpace ℝ (Fin 3) := (∑ i : Fin 3, xk i) • freqVecEuclidean w + ck • u
  have hpk_mem : pk ∈ (H : Set (EuclideanSpace ℝ (Fin 3))) := by
    change pk ∈ P_u
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨ck, rfl⟩)
  have hxk_sub_pk : xk - pk = dk • v := by
    have hyk_def : yk = xk - (∑ i : Fin 3, xk i) • freqVecEuclidean w :=
      obliqueProj_apply_of_admitsLetterFrequencies hw_freq xk
    have h1 : xk = (∑ i : Fin 3, xk i) • freqVecEuclidean w + yk := by
      rw [hyk_def]; abel
    rw [h1, hyk_eq]
    dsimp only [pk]
    abel
  have hdist_le : Metric.infDist xk (H : Set (EuclideanSpace ℝ (Fin 3))) ≤ |⟪yk, v⟫| / ‖v‖ := by
    calc
      Metric.infDist xk (H : Set (EuclideanSpace ℝ (Fin 3)))
        ≤ dist xk pk := Metric.infDist_le_dist_of_mem hpk_mem
      _ = ‖dk • v‖ := by rw [dist_eq_norm, hxk_sub_pk]
      _ = |⟪yk, v⟫| / ‖v‖ := by
        dsimp only [dk]
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_norm]
        field_simp [hv_pos.ne']
  have hlt : max M 0 / ‖v‖ < |⟪yk, v⟫| / ‖v‖ := hk.trans_le hdist_le
  rw [div_lt_div_iff_of_pos_right hv_pos] at hlt
  exact (le_max_left M 0).trans_lt hlt

/-- Explicit witness for Theorem 1: the Rauzy fractal of `unbalancedArWord` is unbounded in all
directions of `diagPlane`. -/
theorem isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedArWord :
    IsUnboundedInAllDirectionsOfDiagPlane (rauzyFractal unbalancedArWord) :=
  isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_of_forall_diff_diagPlane
    isArnouxRauzyWord_unbalancedArWord.admitsLetterFrequencies
    fun x _ ↦ exists_factors_abelianize_sub_eq_unbalancedArWord x

/-- Theorem 1 (``, ``, ``): there exists an
Arnoux–Rauzy word whose Rauzy fractal is unbounded in all directions of the plane `Δ₀`. -/
theorem exists_arnouxRauzyWord_rauzyFractal_unboundedInAllDirections :
    ∃ w : ℕ → Fin 3, IsArnouxRauzyWord w ∧
      IsUnboundedInAllDirectionsOfDiagPlane (rauzyFractal w) :=
  ⟨unbalancedArWord, isArnouxRauzyWord_unbalancedArWord,
    isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedArWord⟩

/-- Plane-independent form of Theorem 1 (Section 3, line 330): there exists an Arnoux–Rauzy word
`w` such that for every plane `P` complementary to `ℝ ∙ freqVecEuclidean w`, the projected Rauzy
fractal `rauzyFractalOn P w` is unbounded in all directions of `P`. -/
theorem exists_arnouxRauzyWord_rauzyFractalOn_unboundedInAllDirections :
    ∃ w : ℕ → Fin 3, IsArnouxRauzyWord w ∧
      ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
        IsCompl (Submodule.span ℝ {freqVecEuclidean w}) P →
        IsUnboundedInAllDirectionsOfPlane P (rauzyFractalOn P w) :=
  ⟨unbalancedArWord, isArnouxRauzyWord_unbalancedArWord, fun _ hP ↦
    (isUnboundedInAllDirectionsOfPlane_rauzyFractalOn_iff
      isArnouxRauzyWord_unbalancedArWord.admitsLetterFrequencies hP).mpr
      isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedArWord⟩

/-- Explicit witness for Theorem 1': the Rauzy fractal of `unbalancedCAdicWord` is unbounded in
all directions of `diagPlane`. -/
theorem isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedCAdicWord :
    IsUnboundedInAllDirectionsOfDiagPlane (rauzyFractal unbalancedCAdicWord) :=
  isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_of_forall_diff_diagPlane
    admitsLetterFrequencies_unbalancedCAdicWord
    fun x _ ↦ exists_factors_abelianize_sub_eq_unbalancedCAdicWord x

/-- Theorem 1' (``, ``): there exists a C-adic word whose
Rauzy fractal is unbounded in all directions of the plane `Δ₀`. -/
theorem exists_cAdicWord_rauzyFractal_unboundedInAllDirections :
    ∃ w : ℕ → Fin 3, IsCAdicWord w ∧
      IsUnboundedInAllDirectionsOfDiagPlane (rauzyFractal w) :=
  ⟨unbalancedCAdicWord, isCAdicWord_unbalancedCAdicWord,
    isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedCAdicWord⟩

/-- Plane-independent form of Theorem 1': there exists a C-adic word `w` admitting letter
frequencies such that for every plane `P` complementary to `ℝ ∙ freqVecEuclidean w`,
`rauzyFractalOn P w` is unbounded in all directions of `P`. -/
theorem exists_cAdicWord_rauzyFractalOn_unboundedInAllDirections :
    ∃ w : ℕ → Fin 3, IsCAdicWord w ∧ AdmitsLetterFrequencies w ∧
      ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
        IsCompl (Submodule.span ℝ {freqVecEuclidean w}) P →
        IsUnboundedInAllDirectionsOfPlane P (rauzyFractalOn P w) :=
  ⟨unbalancedCAdicWord, isCAdicWord_unbalancedCAdicWord,
    admitsLetterFrequencies_unbalancedCAdicWord, fun _ hP ↦
      (isUnboundedInAllDirectionsOfPlane_rauzyFractalOn_iff
        admitsLetterFrequencies_unbalancedCAdicWord hP).mpr
        isUnboundedInAllDirectionsOfDiagPlane_rauzyFractal_unbalancedCAdicWord⟩

/-- For `3 ≤ d`, `unbalancedEpisturmianWord d hd` is a strict episturmian word. -/
theorem isStrictEpisturmianWord_unbalancedEpisturmianWord (d : ℕ) (hd : 3 ≤ d) :
    IsStrictEpisturmianWord (unbalancedEpisturmianWord d hd) :=
  (isStandardEpisturmianWord_unbalancedEpisturmianWord d hd).isStrictEpisturmianWord (by omega)

/-- Theorem 1'' (``, ``): for every `d ≥ 3`,
there exists a strict episturmian word `w` over `Fin d` such that for every affine hyperplane `ℋ`
in `EuclideanSpace ℝ (Fin d)`, the Euclidean distance from the broken line
`n ↦ abelianizeEuclidean (List.infPrefix w n)` to `ℋ` is unbounded. -/
theorem exists_strictEpisturmianWord_brokenLine_infDist_unbounded {d : ℕ} (hd : 3 ≤ d) :
    ∃ w : ℕ → Fin d, IsStrictEpisturmianWord w ∧
      ∀ ℋ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ ℋ.direction = d - 1 →
        ¬ Bornology.IsBounded (Set.range fun n : ℕ ↦
          Metric.infDist (abelianizeEuclidean (List.infPrefix w n))
            (ℋ : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨unbalancedEpisturmianWord d hd, isStrictEpisturmianWord_unbalancedEpisturmianWord d hd,
    fun ℋ hℋ hbdd ↦ ?_⟩
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨k, hk⟩ := exists_gt_infDist_hyperplane_of_forall_diff_diagSubmodule (by omega)
    (fun x _ ↦ exists_factors_abelianize_sub_eq_unbalancedEpisturmianWord d hd x) ℋ hℋ C
  have hle := hC _ ⟨k, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg] at hle
  linarith

/-- Every strict episturmian word over `Fin d` (`2 ≤ d`) admits letter frequencies. -/
theorem IsStrictEpisturmianWord.admitsLetterFrequencies {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsStrictEpisturmianWord w) :
    AdmitsLetterFrequencies w :=
  (hw.isEpisturmianArWord hd).admitsLetterFrequencies hd

/-- Theorem 2' (Section 1, lines 206–208; Section 2, lines 247–250): for every `d ≥ 2`, the vector
of letter frequencies of any strict episturmian word over `Fin d` has `ℚ`-linearly independent
entries. -/
theorem letterFreqVec_linearIndependent_of_isStrictEpisturmianWord {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsStrictEpisturmianWord w) :
    LinearIndependent ℚ (letterFreqVec w) :=
  (hw.isEpisturmianArWord hd).linearIndependent_letterFreqVec hd

/-- Non-vacuity witness for Theorem 2': for every `d ≥ 2`, `standardWordOfDirective
(cyclicArDirective d)` is a strict episturmian word whose letter frequency vector has `ℚ`-linearly
independent entries. -/
theorem isStrictEpisturmianWord_and_linearIndependent_cyclic {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    IsStrictEpisturmianWord (standardWordOfDirective (cyclicArDirective d)) ∧
      LinearIndependent ℚ (letterFreqVec (standardWordOfDirective (cyclicArDirective d))) := by
  have hw := (isStandardEpisturmianWord_cyclic hd).isStrictEpisturmianWord hd
  exact ⟨hw, letterFreqVec_linearIndependent_of_isStrictEpisturmianWord hd hw⟩

end MainTheorems

end Papers.arxiv_2102_02497
end
