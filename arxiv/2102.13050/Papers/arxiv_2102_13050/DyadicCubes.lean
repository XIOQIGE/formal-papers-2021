module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2102_13050.CubeCovering

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic Covering Bounds, Product Multiplicativity, and Dimension Bridges

Formalizes Section 2 of Machiel van Frankenhuijsen and Clayton Moore Williams, *The Fractal
Dimension of Product Sets* (arXiv:2102.13050v2): the two-sided dyadic covering bounds,
computation of the standard Minkowski dimension by dyadic cubes, exact Cartesian-product
multiplicativity for half-open dyadic covering numbers, asymptotic bridges relating
`dyadicLogRatio`, `cubeLogRatio`, and `minkowskiLogRatio`, and motivating sharpness illustrations
showing why `v2` uses half-open dyadic cubes and two-sided `2 ^ (-n)`–`2 ^ n` bounds.

## Main declarations

* `cubeCoverNumber_le_two_pow_mul_dyadicCoverNumber`,
  `dyadicCoverNumber_le_two_pow_mul_cubeCoverNumber`,
  `dyadicCoverNumber_two_pow_neg_bounds`,
  `dyadicCoverNumber_bounds_of_dyadicScale`,
  `dyadic_cubes_lemma_lower_counterexample`,
  `dyadic_cubes_lemma_upper_counterexample`
* `dyadicCoverNumber_euclideanProdSet`,
  `dyadicCoverNumber_two_pow_neg_euclideanProdSet`,
  `closedDyadicCoverNumber_prod_counterexample`
* `dyadicLogRatio`, `cubeLogRatio`,
  `tendsto_dyadicLogRatio_sub_minkowskiLogRatio`,
  `tendsto_dyadicLogRatio_sub_minkowskiLogRatio_of_isBounded`,
  `tendsto_cubeLogRatio_sub_minkowskiLogRatio`,
  `tendsto_cubeLogRatio_sub_minkowskiLogRatio_of_isBounded`,
  `upperMinkowskiDim_eq_limsup_dyadicLogRatio`,
  `lowerMinkowskiDim_eq_liminf_dyadicLogRatio`,
  `hasMinkowskiDim_iff_tendsto_dyadicLogRatio`,
  `hasMinkowskiDim_iff_tendsto_dyadicLogRatio_of_isBounded`,
  `upperMinkowskiDim_eq_limsup_cubeLogRatio`,
  `lowerMinkowskiDim_eq_liminf_cubeLogRatio`,
  `hasMinkowskiDim_iff_tendsto_cubeLogRatio`,
  `hasMinkowskiDim_iff_tendsto_cubeLogRatio_of_isBounded`,
  `tendsto_dyadicLogRatio_minkowskiDim`,
  `tendsto_dyadicLogRatio_minkowskiDim_of_scale`

## Source correspondence

* `main.tex` (arXiv:2102.13050v2):
  - Section 2 (`\label{dyadic cubes lemma}`, lines 227–237):
    `dyadicCoverNumber_two_pow_neg_bounds`, `dyadicCoverNumber_bounds_of_dyadicScale`,
    `cubeCoverNumber_le_two_pow_mul_dyadicCoverNumber`,
    `dyadicCoverNumber_le_two_pow_mul_cubeCoverNumber`; sharpness illustrations
    `dyadic_cubes_lemma_lower_counterexample`, `dyadic_cubes_lemma_upper_counterexample`
  - Section 2 (`\label{compute std mink by dyadic cubes lemma}`, lines 242–250):
    `tendsto_dyadicLogRatio_minkowskiDim`, `tendsto_dyadicLogRatio_minkowskiDim_of_scale`,
    `tendsto_dyadicLogRatio_sub_minkowskiLogRatio_of_isBounded`,
    `hasMinkowskiDim_iff_tendsto_dyadicLogRatio_of_isBounded`
  - Section 2 (`\label{lemma s atimesb}`, lines 254–260):
    `dyadicCoverNumber_euclideanProdSet`, `dyadicCoverNumber_two_pow_neg_euclideanProdSet`;
    sharpness illustration `closedDyadicCoverNumber_prod_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter Set
open scoped Topology

/-! ### Dyadic Covering Bounds and Sharpness Illustrations -/

section DyadicCoveringBounds

private lemma closedDyadicCube_eq_centeredCube {k : ℕ} (n : ℤ) (m : Fin k → ℤ) :
    closedDyadicCube n m =
      centeredCube (WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n))
        ((2 : ℝ) ^ (-n)) := by
  ext x
  simp only [mem_closedDyadicCube_iff, mem_centeredCube_iff, Set.mem_Icc, abs_le]
  refine forall_congr' fun i ↦ ?_
  change (m i : ℝ) * (2 : ℝ) ^ (-n) ≤ x i ∧ x i ≤ ((m i : ℝ) + 1) * (2 : ℝ) ^ (-n) ↔
    -((2 : ℝ) ^ (-n) / 2) ≤ x i - ((m i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n) ∧
      x i - ((m i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n) ≤ (2 : ℝ) ^ (-n) / 2
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- `cubeCoverNumber A (2 ^ (-dyadicScale ε)) ≤ closedDyadicCoverNumber A ε` for bounded `A`
and `ε : ℝ`. -/
theorem cubeCoverNumber_two_pow_neg_dyadicScale_le_closedDyadicCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (ε : ℝ) :
    cubeCoverNumber A ((2 : ℝ) ^ (-dyadicScale ε)) ≤ closedDyadicCoverNumber A ε := by
  classical
  obtain ⟨C, hcard, hcov⟩ :=
    exists_finset_closedDyadic_cover_card_eq_closedDyadicCoverNumber hA ε
  let center : (Fin k → ℤ) → EuclideanSpace ℝ (Fin k) :=
    fun m ↦ WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-dyadicScale ε)
  have hcube_cov : A ⊆ ⋃ c ∈ C.image center, centeredCube c ((2 : ℝ) ^ (-dyadicScale ε)) := by
    intro x hx
    obtain ⟨m, hmC, hxm⟩ := mem_iUnion₂.mp (hcov hx)
    refine mem_iUnion₂.mpr ⟨center m, Finset.mem_image_of_mem center hmC, ?_⟩
    rwa [← closedDyadicCube_eq_centeredCube]
  exact (cubeCoverNumber_le_of_cover hcube_cov).trans (Finset.card_image_le.trans_eq hcard)

/-- `cubeCoverNumber A (2 ^ (-dyadicScale ε)) ≤ dyadicCoverNumber A ε` for bounded `A` and
`ε : ℝ`. -/
theorem cubeCoverNumber_two_pow_neg_dyadicScale_le_dyadicCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (ε : ℝ) :
    cubeCoverNumber A ((2 : ℝ) ^ (-dyadicScale ε)) ≤ dyadicCoverNumber A ε :=
  (cubeCoverNumber_two_pow_neg_dyadicScale_le_closedDyadicCoverNumber hA ε).trans
    (closedDyadicCoverNumber_le_dyadicCoverNumber hA ε)

/-- Lower covering bound `cubeCoverNumber A ε ≤ 2 ^ k * closedDyadicCoverNumber A ε` for bounded
`A` and `0 < ε`. -/
theorem cubeCoverNumber_le_two_pow_mul_closedDyadicCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber A ε ≤ 2 ^ k * closedDyadicCoverNumber A ε := by
  have hspec := dyadicScale_spec hε
  have h1 : cubeCoverNumber A ((2 : ℝ) ^ (-dyadicScale ε) / ((2 : ℕ) : ℝ)) ≤
      2 ^ k * cubeCoverNumber A ((2 : ℝ) ^ (-dyadicScale ε)) :=
    cubeCoverNumber_div_le_pow_mul_cubeCoverNumber hA (by positivity) (m := 2) zero_lt_two
  have hhalf : (2 : ℝ) ^ (-dyadicScale ε) / ((2 : ℕ) : ℝ) =
      (2 : ℝ) ^ (-(dyadicScale ε + 1)) := by
    rw [Nat.cast_ofNat, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ two_ne_zero]
    ring_nf
  rw [hhalf] at h1
  have hanti : cubeCoverNumber A ε ≤ cubeCoverNumber A ((2 : ℝ) ^ (-(dyadicScale ε + 1))) :=
    cubeCoverNumber_anti hA (by positivity) hspec.1.le
  exact hanti.trans (h1.trans
    (Nat.mul_le_mul_left (2 ^ k)
      (cubeCoverNumber_two_pow_neg_dyadicScale_le_closedDyadicCoverNumber hA ε)))

/-- Lower covering bound `cubeCoverNumber A ε ≤ 2 ^ k * dyadicCoverNumber A ε` for bounded `A`
and `0 < ε`. -/
theorem cubeCoverNumber_le_two_pow_mul_dyadicCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber A ε ≤ 2 ^ k * dyadicCoverNumber A ε :=
  (cubeCoverNumber_le_two_pow_mul_closedDyadicCoverNumber hA hε).trans
    (Nat.mul_le_mul_left (2 ^ k) (closedDyadicCoverNumber_le_dyadicCoverNumber hA ε))

/-- Upper covering bound `dyadicCoverNumber A ε ≤ 2 ^ k * cubeCoverNumber A ε` for bounded `A`
and `0 < ε`. -/
theorem dyadicCoverNumber_le_two_pow_mul_cubeCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    dyadicCoverNumber A ε ≤ 2 ^ k * cubeCoverNumber A ε := by
  classical
  set n := dyadicScale ε
  have hle : ε ≤ (2 : ℝ) ^ (-n) := (dyadicScale_spec hε).2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2inv : (2 : ℝ) ^ (-n) = ((2 : ℝ) ^ n)⁻¹ := zpow_neg 2 n
  obtain ⟨C, hcard, hcov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA hε
  let base : EuclideanSpace ℝ (Fin k) → (Fin k → ℤ) := fun c i ↦ ⌊(c i - ε / 2) * (2 : ℝ) ^ n⌋
  let box : EuclideanSpace ℝ (Fin k) → Finset (Fin k → ℤ) :=
    fun c ↦ Fintype.piFinset fun i ↦ Finset.Icc (base c i) (base c i + 1)
  let D : Finset (Fin k → ℤ) := C.biUnion box
  have hD_cov : A ⊆ ⋃ q ∈ D, dyadicCube n q := by
    intro x hxA
    obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp (hcov hxA)
    refine mem_iUnion₂.mpr ⟨dyadicIndex n x, Finset.mem_biUnion.mpr ⟨c, hcC, ?_⟩,
      mem_dyadicCube_dyadicIndex n x⟩
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp (hxc i)
    have hmul_lo : (c i - ε / 2) * (2 : ℝ) ^ n ≤ x i * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (by linarith) h2pos.le
    have hmul_hi : x i * (2 : ℝ) ^ n ≤ (c i - ε / 2) * (2 : ℝ) ^ n + 1 := by
      have hε2 : ε * (2 : ℝ) ^ n ≤ 1 :=
        (mul_le_mul_of_nonneg_right hle h2pos.le).trans_eq
          (by rw [h2inv, inv_mul_cancel₀ h2pos.ne'])
      calc x i * (2 : ℝ) ^ n
        _ ≤ (c i + ε / 2) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) h2pos.le
        _ = (c i - ε / 2) * (2 : ℝ) ^ n + ε * (2 : ℝ) ^ n := by ring
        _ ≤ (c i - ε / 2) * (2 : ℝ) ^ n + 1 := add_le_add_right hε2 _
    refine ⟨Int.floor_mono hmul_lo, ?_⟩
    have hlt : (x i * (2 : ℝ) ^ n : ℝ) < (base c i : ℝ) + 2 := by
      have hfl := Int.lt_floor_add_one ((c i - ε / 2) * (2 : ℝ) ^ n)
      dsimp [base]
      linarith
    exact Int.floor_le_iff.mpr (by push_cast; linarith)
  have hbox_card : ∀ c : EuclideanSpace ℝ (Fin k), (box c).card = 2 ^ k := fun c ↦ by
    dsimp [box]
    rw [Fintype.card_piFinset]
    have hcard_i : ∀ a : ℤ, (Finset.Icc a (a + 1)).card = 2 := fun a ↦ by
      rw [Int.card_Icc]; omega
    simp [hcard_i]
  have hD_card : D.card ≤ 2 ^ k * C.card := calc
    D.card ≤ ∑ c ∈ C, (box c).card := Finset.card_biUnion_le
    _ = ∑ _c ∈ C, 2 ^ k := Finset.sum_congr rfl fun c _ ↦ hbox_card c
    _ = C.card * 2 ^ k := by simp
    _ = 2 ^ k * C.card := mul_comm _ _
  exact (dyadicCoverNumber_le_of_cover hD_cov).trans (hD_card.trans_eq (by rw [hcard]))

/-- Upper covering bound `closedDyadicCoverNumber A ε ≤ 2 ^ k * cubeCoverNumber A ε` for bounded
`A` and `0 < ε`. -/
theorem closedDyadicCoverNumber_le_two_pow_mul_cubeCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    closedDyadicCoverNumber A ε ≤ 2 ^ k * cubeCoverNumber A ε :=
  (closedDyadicCoverNumber_le_dyadicCoverNumber hA ε).trans
    (dyadicCoverNumber_le_two_pow_mul_cubeCoverNumber hA hε)

/-- Two-sided dyadic covering bounds at dyadic scale `2 ^ (-k)`:
`2 ^ (-d) * cubeCoverNumber A (2 ^ (-k)) ≤ dyadicCoverNumber A (2 ^ (-k)) ≤
2 ^ d * cubeCoverNumber A (2 ^ (-k))` for bounded `A ⊆ EuclideanSpace ℝ (Fin d)` and `k : ℤ`. -/
theorem dyadicCoverNumber_two_pow_neg_bounds {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) (k : ℤ) :
    (2 : ℝ) ^ (-(d : ℤ)) * (cubeCoverNumber A ((2 : ℝ) ^ (-k)) : ℝ) ≤
        (dyadicCoverNumber A ((2 : ℝ) ^ (-k)) : ℝ) ∧
      (dyadicCoverNumber A ((2 : ℝ) ^ (-k)) : ℝ) ≤
        (2 : ℝ) ^ d * (cubeCoverNumber A ((2 : ℝ) ^ (-k)) : ℝ) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
  refine ⟨?_, ?_⟩
  · have hlo : (cubeCoverNumber A ((2 : ℝ) ^ (-k)) : ℝ) ≤
        (2 : ℝ) ^ d * (dyadicCoverNumber A ((2 : ℝ) ^ (-k)) : ℝ) := by
      exact_mod_cast cubeCoverNumber_le_two_pow_mul_dyadicCoverNumber hA h2k
    have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(d : ℤ)))
    have hcancel : (2 : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ d *
        (dyadicCoverNumber A ((2 : ℝ) ^ (-k)) : ℝ)) =
        (dyadicCoverNumber A ((2 : ℝ) ^ (-k)) : ℝ) := by
      rw [← mul_assoc, ← zpow_natCast (2 : ℝ) d, ← zpow_add₀ two_ne_zero, neg_add_cancel,
        zpow_zero, one_mul]
    exact hmul.trans_eq hcancel
  · exact_mod_cast dyadicCoverNumber_le_two_pow_mul_cubeCoverNumber hA h2k

/-- General `dyadicScale` form of the two-sided dyadic covering bounds: for bounded
`A ⊆ EuclideanSpace ℝ (Fin d)` and `ε : ℝ`,
`2 ^ (-d) * cubeCoverNumber A (2 ^ (-dyadicScale ε)) ≤ dyadicCoverNumber A ε ≤
2 ^ d * cubeCoverNumber A (2 ^ (-dyadicScale ε))`. -/
theorem dyadicCoverNumber_bounds_of_dyadicScale {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) (ε : ℝ) :
    (2 : ℝ) ^ (-(d : ℤ)) * (cubeCoverNumber A ((2 : ℝ) ^ (-dyadicScale ε)) : ℝ) ≤
        (dyadicCoverNumber A ε : ℝ) ∧
      (dyadicCoverNumber A ε : ℝ) ≤
        (2 : ℝ) ^ d * (cubeCoverNumber A ((2 : ℝ) ^ (-dyadicScale ε)) : ℝ) := by
  have heq : dyadicCoverNumber A ((2 : ℝ) ^ (-dyadicScale ε)) = dyadicCoverNumber A ε := by
    simp only [dyadicCoverNumber_def, dyadicScale_two_pow_neg]
  simpa only [heq] using dyadicCoverNumber_two_pow_neg_bounds hA (dyadicScale ε)

/-- Motivating sharpness illustration for why the two-sided dyadic covering comparison includes
`2 ^ (-d)`–`2 ^ d` factors: without the ambient factor, the lower comparison
`cubeCoverNumber A ε ≤ dyadicCoverNumber A ε` fails for `k = 1`, `ε = 3 / 4`, and
`A = {x | x 0 ∈ [0, 7 / 8]}`, where both dyadic cover numbers equal `1` while
`cubeCoverNumber A (3 / 4) = 2`. -/
theorem dyadic_cubes_lemma_lower_counterexample :
    let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) (7 / 8)}
    Bornology.IsBounded A ∧ A.Nonempty ∧
      dyadicCoverNumber A (3 / 4) = 1 ∧
      closedDyadicCoverNumber A (3 / 4) = 1 ∧
      cubeCoverNumber A (3 / 4) = 2 := by
  intro A
  have hscale : dyadicScale (3 / 4 : ℝ) = 0 :=
    (dyadicScale_eq_iff (by norm_num : (0 : ℝ) < 3 / 4)).mpr (by norm_num)
  have hA_bdd : Bornology.IsBounded A := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1)))
      (r := 1)).subset fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    simp only [Fin.sum_univ_one, Real.norm_of_nonneg hx.1]
    nlinarith [hx.1, hx.2]
  have hA_ne : A.Nonempty := ⟨0, by simp [A]; norm_num⟩
  have hdy_cov : A ⊆ ⋃ q ∈ ({fun _ ↦ (0 : ℤ)} : Finset (Fin 1 → ℤ)),
      dyadicCube (dyadicScale (3 / 4 : ℝ)) q := fun x hx ↦ by
    refine mem_iUnion₂.mpr ⟨fun _ ↦ 0, Finset.mem_singleton_self _, fun i ↦ ?_⟩
    rw [Fin.eq_zero i, hscale]
    simpa using Set.Icc_subset_Ico_right (by norm_num : (7 / 8 : ℝ) < 1) hx
  have hdy_eq : dyadicCoverNumber A (3 / 4) = 1 :=
    le_antisymm ((dyadicCoverNumber_le_of_cover hdy_cov).trans_eq (Finset.card_singleton _))
      (dyadicCoverNumber_pos_of_nonempty hA_bdd hA_ne (3 / 4))
  have hcl_eq : closedDyadicCoverNumber A (3 / 4) = 1 :=
    le_antisymm
      ((closedDyadicCoverNumber_le_dyadicCoverNumber hA_bdd (3 / 4)).trans_eq hdy_eq)
      (closedDyadicCoverNumber_pos_of_nonempty hA_bdd hA_ne (3 / 4))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ A := by simp [A]; norm_num
  have h78_mem : (WithLp.toLp 2 fun _ : Fin 1 ↦ (7 / 8 : ℝ)) ∈ A := by simp [A]; norm_num
  have hcube_ge2 : 2 ≤ cubeCoverNumber A (3 / 4) := by
    refine le_csInf ?_ ?_
    · obtain ⟨C, hcard, hcov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA_bdd
        (by norm_num : (0 : ℝ) < 3 / 4)
      exact ⟨C.card, C, rfl, hcov⟩
    · rintro m ⟨C, rfl, hC⟩
      obtain ⟨c₀, hc₀C, hc₀⟩ := mem_iUnion₂.mp (hC h0_mem)
      obtain ⟨c₁, hc₁C, hc₁⟩ := mem_iUnion₂.mp (hC h78_mem)
      have hne : c₀ ≠ c₁ := by
        intro heq
        subst heq
        have h0' := abs_le.mp (hc₀ 0)
        have h1' := abs_le.mp (hc₁ 0)
        have hval : (WithLp.toLp 2 fun _ : Fin 1 ↦ (7 / 8 : ℝ)) 0 = 7 / 8 := rfl
        have hzero : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
        linarith
      exact Finset.one_lt_card.mpr ⟨c₀, hc₀C, c₁, hc₁C, hne⟩
  have hcube_le2 : cubeCoverNumber A (3 / 4) ≤ 2 := by
    let c₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 8 : ℝ)
    let c₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (5 / 8 : ℝ)
    have hcov : A ⊆ ⋃ c ∈ ({c₀, c₁} : Finset (EuclideanSpace ℝ (Fin 1))),
        centeredCube c (3 / 4) := fun x hx ↦ by
      by_cases hle : x 0 ≤ 3 / 4
      · refine mem_iUnion₂.mpr ⟨c₀, Finset.mem_insert_self _ _, fun i ↦ ?_⟩
        rw [Fin.eq_zero i]
        change |x 0 - 3 / 8| ≤ (3 / 4 : ℝ) / 2
        rw [abs_le]
        exact ⟨by linarith [hx.1], by linarith⟩
      · refine mem_iUnion₂.mpr ⟨c₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          fun i ↦ ?_⟩
        rw [Fin.eq_zero i]
        change |x 0 - 5 / 8| ≤ (3 / 4 : ℝ) / 2
        rw [abs_le]
        exact ⟨by linarith, by linarith [hx.2]⟩
    exact (cubeCoverNumber_le_of_cover hcov).trans (Finset.card_le_two)
  exact ⟨hA_bdd, hA_ne, hdy_eq, hcl_eq, le_antisymm hcube_le2 hcube_ge2⟩

private lemma int_eq_zero_of_mem_Icc_three_fourths {z : ℤ}
    (h : (z : ℝ) ≤ 3 / 4 ∧ 3 / 4 ≤ (z : ℝ) + 1) : z = 0 := by
  have h1 : (-1 : ℤ) < z := by exact_mod_cast (by linarith : (-1 : ℝ) < z)
  have h2 : z < (1 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < 1)
  omega

private lemma int_eq_one_of_mem_Icc_five_fourths {z : ℤ}
    (h : (z : ℝ) ≤ 5 / 4 ∧ 5 / 4 ≤ (z : ℝ) + 1) : z = 1 := by
  have h1 : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℝ) < z)
  have h2 : z < (2 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < 2)
  omega

/-- Motivating sharpness illustration for why the dyadic-cube upper bound uses the ambient
dimension factor `2 ^ k` rather than a scale-exponent factor `2 ^ n`: for `k = 2`, `ε = 1`
(`dyadicScale 1 = 0`), and the 4-point square `{(3/4, 3/4), (3/4, 5/4), (5/4, 3/4), (5/4, 5/4)}`,
`cubeCoverNumber A 1 = 1` whereas `dyadicCoverNumber A 1 = 4` and `closedDyadicCoverNumber A 1 = 4`.
-/
theorem dyadic_cubes_lemma_upper_counterexample :
    let p₀₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Matrix.vecCons (3 / 4) (Matrix.vecCons (3 / 4) Matrix.vecEmpty))
    let p₀₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Matrix.vecCons (3 / 4) (Matrix.vecCons (5 / 4) Matrix.vecEmpty))
    let p₁₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Matrix.vecCons (5 / 4) (Matrix.vecCons (3 / 4) Matrix.vecEmpty))
    let p₁₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Matrix.vecCons (5 / 4) (Matrix.vecCons (5 / 4) Matrix.vecEmpty))
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {p₀₀, p₀₁, p₁₀, p₁₁}
    Bornology.IsBounded A ∧ A.Nonempty ∧
      cubeCoverNumber A 1 = 1 ∧
      2 ^ (dyadicScale 1).toNat * cubeCoverNumber A 1 < dyadicCoverNumber A 1 ∧
      2 ^ (dyadicScale 1).toNat * cubeCoverNumber A 1 < closedDyadicCoverNumber A 1 := by
  intro p₀₀ p₀₁ p₁₀ p₁₁ A
  have hscale : dyadicScale (1 : ℝ) = 0 :=
    (dyadicScale_eq_iff zero_lt_one).mpr (by norm_num)
  have hA_fin : A.Finite := by simp [A]
  have hA_bdd : Bornology.IsBounded A := hA_fin.isBounded
  have hA_ne : A.Nonempty := ⟨p₀₀, by simp [A]⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hcube_cov : A ⊆ ⋃ x ∈ ({c} : Finset (EuclideanSpace ℝ (Fin 2))), centeredCube x 1 := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨c, Finset.mem_singleton_self _, fun i ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [p₀₀, p₀₁, p₁₀, p₁₁, c] <;> norm_num
  have hcube_eq : cubeCoverNumber A 1 = 1 :=
    le_antisymm ((cubeCoverNumber_le_of_cover hcube_cov).trans_eq (Finset.card_singleton _))
      (cubeCoverNumber_pos_of_nonempty hA_bdd hA_ne zero_lt_one)
  have hcl_ge4 : 4 ≤ closedDyadicCoverNumber A 1 := by
    refine le_csInf ?_ ?_
    · obtain ⟨C, hcard, hcov⟩ :=
        exists_finset_closedDyadic_cover_card_eq_closedDyadicCoverNumber hA_bdd 1
      exact ⟨C.card, C, rfl, hcov⟩
    · rintro m ⟨C, rfl, hC⟩
      obtain ⟨q₀₀, hq₀₀, hp₀₀⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₀₀ ∈ A))
      obtain ⟨q₀₁, hq₀₁, hp₀₁⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₀₁ ∈ A))
      obtain ⟨q₁₀, hq₁₀, hp₁₀⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₁₀ ∈ A))
      obtain ⟨q₁₁, hq₁₁, hp₁₁⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₁₁ ∈ A))
      rw [hscale] at hp₀₀ hp₀₁ hp₁₀ hp₁₁
      have h00_0 : q₀₀ 0 = 0 :=
        int_eq_zero_of_mem_Icc_three_fourths (by simpa [p₀₀] using hp₀₀ 0)
      have h00_1 : q₀₀ 1 = 0 :=
        int_eq_zero_of_mem_Icc_three_fourths (by simpa [p₀₀] using hp₀₀ 1)
      have h01_0 : q₀₁ 0 = 0 :=
        int_eq_zero_of_mem_Icc_three_fourths (by simpa [p₀₁] using hp₀₁ 0)
      have h01_1 : q₀₁ 1 = 1 :=
        int_eq_one_of_mem_Icc_five_fourths (by simpa [p₀₁] using hp₀₁ 1)
      have h10_0 : q₁₀ 0 = 1 :=
        int_eq_one_of_mem_Icc_five_fourths (by simpa [p₁₀] using hp₁₀ 0)
      have h10_1 : q₁₀ 1 = 0 :=
        int_eq_zero_of_mem_Icc_three_fourths (by simpa [p₁₀] using hp₁₀ 1)
      have h11_0 : q₁₁ 0 = 1 :=
        int_eq_one_of_mem_Icc_five_fourths (by simpa [p₁₁] using hp₁₁ 0)
      have h11_1 : q₁₁ 1 = 1 :=
        int_eq_one_of_mem_Icc_five_fourths (by simpa [p₁₁] using hp₁₁ 1)
      have hsub : ({q₀₀, q₀₁, q₁₀, q₁₁} : Finset (Fin 2 → ℤ)) ⊆ C := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hq₀₀
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hq₀₁
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hq₁₀
        rw [Finset.mem_singleton.mp hq]; exact hq₁₁
      have hne01 : q₀₀ ≠ q₀₁ := fun h ↦ by have := congrFun h 1; omega
      have hne02 : q₀₀ ≠ q₁₀ := fun h ↦ by have := congrFun h 0; omega
      have hne03 : q₀₀ ≠ q₁₁ := fun h ↦ by have := congrFun h 0; omega
      have hne12 : q₀₁ ≠ q₁₀ := fun h ↦ by have := congrFun h 0; omega
      have hne13 : q₀₁ ≠ q₁₁ := fun h ↦ by have := congrFun h 0; omega
      have hne23 : q₁₀ ≠ q₁₁ := fun h ↦ by have := congrFun h 1; omega
      have hcard4 : ({q₀₀, q₀₁, q₁₀, q₁₁} : Finset (Fin 2 → ℤ)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [*]
      exact hcard4 ▸ Finset.card_le_card hsub
  have hdy_ge4 : 4 ≤ dyadicCoverNumber A 1 :=
    hcl_ge4.trans (closedDyadicCoverNumber_le_dyadicCoverNumber hA_bdd 1)
  refine ⟨hA_bdd, hA_ne, hcube_eq, ?_, ?_⟩ <;>
    · rw [hscale, hcube_eq]; norm_num; linarith

end DyadicCoveringBounds

/-! ### Exact Product Identity for Half-Open Dyadic Cubes and Sharpness Illustration -/

section DyadicProduct

/-- Exact product multiplicativity `dyadicCoverNumber (euclideanProdSet A B) ε =
dyadicCoverNumber A ε * dyadicCoverNumber B ε` for all bounded `A ⊆ ℝᵐ`, `B ⊆ ℝⁿ`, and `ε : ℝ`.
-/
theorem dyadicCoverNumber_euclideanProdSet {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) (ε : ℝ) :
    dyadicCoverNumber (euclideanProdSet A B) ε =
      dyadicCoverNumber A ε * dyadicCoverNumber B ε := by
  set s := dyadicScale ε
  have hAB : Bornology.IsBounded (euclideanProdSet A B) := isBounded_euclideanProdSet hA hB
  rw [dyadicCoverNumber_eq_ncard_image_dyadicIndex hAB ε,
    dyadicCoverNumber_eq_ncard_image_dyadicIndex hA ε,
    dyadicCoverNumber_eq_ncard_image_dyadicIndex hB ε]
  let appendFin : (Fin m → ℤ) × (Fin n → ℤ) → (Fin (m + n) → ℤ) :=
    fun p ↦ Fin.append p.1 p.2
  have hinj : Function.Injective appendFin := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have ha : a₁ = a₂ := funext fun i ↦ by
      have hi := congrFun h (Fin.castAdd n i)
      simpa [appendFin, Fin.append_left] using hi
    have hb : b₁ = b₂ := funext fun j ↦ by
      have hj := congrFun h (Fin.natAdd m j)
      simpa [appendFin, Fin.append_right] using hj
    exact Prod.ext ha hb
  have himg_eq : dyadicIndex s '' euclideanProdSet A B =
      appendFin '' ((dyadicIndex s '' A) ×ˢ (dyadicIndex s '' B)) := by
    ext q
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, mem_euclideanProdSet_iff]
    constructor
    · rintro ⟨z, ⟨hzA, hzB⟩, rfl⟩
      refine ⟨dyadicIndex s (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd n i)),
        dyadicIndex s (WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd m j)),
        ⟨⟨_, hzA, rfl⟩, ⟨_, hzB, rfl⟩⟩, ?_⟩
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [appendFin, Fin.append_left]
      · simp [appendFin, Fin.append_right]
    · rintro ⟨q₁, q₂, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      refine ⟨euclideanProdEquiv m n (WithLp.toLp 2 (a, b)), ?_, ?_⟩
      · constructor
        · convert ha using 2
          ext i
          exact euclideanProdEquiv_apply_castAdd (WithLp.toLp 2 (a, b)) i
        · convert hb using 2
          ext j
          exact euclideanProdEquiv_apply_natAdd (WithLp.toLp 2 (a, b)) j
      · ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simp [appendFin, Fin.append_left, euclideanProdEquiv_apply_castAdd]
        · simp [appendFin, Fin.append_right, euclideanProdEquiv_apply_natAdd]
  rw [himg_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_prod]

/-- Specialization of Cartesian-product dyadic multiplicativity to exact dyadic scales `2 ^ (-k)`
for `k : ℤ`: `dyadicCoverNumber (euclideanProdSet A B) (2 ^ (-k)) =
dyadicCoverNumber A (2 ^ (-k)) * dyadicCoverNumber B (2 ^ (-k))`. -/
theorem dyadicCoverNumber_two_pow_neg_euclideanProdSet {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) (k : ℤ) :
    dyadicCoverNumber (euclideanProdSet A B) ((2 : ℝ) ^ (-k)) =
      dyadicCoverNumber A ((2 : ℝ) ^ (-k)) * dyadicCoverNumber B ((2 : ℝ) ^ (-k)) :=
  dyadicCoverNumber_euclideanProdSet hA hB ((2 : ℝ) ^ (-k))

private lemma mem_closedDyadicCube_zero_iff {k : ℕ} {q : Fin k → ℤ}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ closedDyadicCube 0 q ↔ ∀ i : Fin k, (q i : ℝ) ≤ x i ∧ x i ≤ (q i : ℝ) + 1 := by
  simp [mem_closedDyadicCube_iff]

private lemma not_mem_Icc_half_three_halves (z : ℤ) :
    ¬ ((z : ℝ) ≤ 1 / 2 ∧ 3 / 2 ≤ (z : ℝ) + 1) := by
  rintro ⟨h1, h2⟩
  have hlt : z < (1 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < 1)
  have hgt : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℝ) < z)
  omega

private lemma not_mem_Icc_zero_three_halves (z : ℤ) :
    ¬ ((z : ℝ) ≤ 0 ∧ 3 / 2 ≤ (z : ℝ) + 1) := by
  rintro ⟨h1, h2⟩
  have hle : z ≤ (0 : ℤ) := by exact_mod_cast h1
  have hgt : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℝ) < z)
  omega

/-- Motivating sharpness illustration showing why Cartesian-product dyadic multiplicativity uses
half-open dyadic cubes rather than closed dyadic cubes: for the 5-point set `A ⊆ ℝ³` forming the
5-cycle cube intersection graph at `ε = 1` (`dyadicScale 1 = 0`), `closedDyadicCoverNumber A 1 = 3`
while `closedDyadicCoverNumber (euclideanProdSet A A) 1 ≤ 8 < 9`. -/
theorem closedDyadicCoverNumber_prod_counterexample :
    let p₀ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (Matrix.vecCons (1 / 2) (Matrix.vecCons 1 (Matrix.vecCons 1 Matrix.vecEmpty)))
    let p₁ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (Matrix.vecCons 1 (Matrix.vecCons 0 (Matrix.vecCons 0 Matrix.vecEmpty)))
    let p₂ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (Matrix.vecCons (3 / 2) (Matrix.vecCons 0 (Matrix.vecCons 1 Matrix.vecEmpty)))
    let p₃ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2
        (Matrix.vecCons (3 / 2) (Matrix.vecCons 1 (Matrix.vecCons (3 / 2) Matrix.vecEmpty)))
    let p₄ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (Matrix.vecCons 1 (Matrix.vecCons (3 / 2) (Matrix.vecCons 1 Matrix.vecEmpty)))
    let A : Set (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁, p₂, p₃, p₄}
    Bornology.IsBounded A ∧ A.Nonempty ∧
      closedDyadicCoverNumber A 1 = 3 ∧
      closedDyadicCoverNumber (euclideanProdSet A A) 1 ≤ 8 ∧
      closedDyadicCoverNumber (euclideanProdSet A A) 1 <
        closedDyadicCoverNumber A 1 * closedDyadicCoverNumber A 1 := by
  intro p₀ p₁ p₂ p₃ p₄ A
  have hscale : dyadicScale (1 : ℝ) = 0 := (dyadicScale_eq_iff zero_lt_one).mpr (by norm_num)
  have hA_bdd : Bornology.IsBounded A := (by simp [A] : A.Finite).isBounded
  have hA_ne : A.Nonempty := ⟨p₀, by simp [A]⟩
  let q₀₁ : Fin 3 → ℤ := Matrix.vecCons 0 (Matrix.vecCons 0 (Matrix.vecCons 0 Matrix.vecEmpty))
  let q₁₂ : Fin 3 → ℤ := Matrix.vecCons 1 (Matrix.vecCons 0 (Matrix.vecCons 0 Matrix.vecEmpty))
  let q₂₃ : Fin 3 → ℤ := Matrix.vecCons 1 (Matrix.vecCons 0 (Matrix.vecCons 1 Matrix.vecEmpty))
  let q₃₄ : Fin 3 → ℤ := Matrix.vecCons 1 (Matrix.vecCons 1 (Matrix.vecCons 1 Matrix.vecEmpty))
  let q₄₀ : Fin 3 → ℤ := Matrix.vecCons 0 (Matrix.vecCons 1 (Matrix.vecCons 0 Matrix.vecEmpty))
  have hp₀_q₀₁ : p₀ ∈ closedDyadicCube 0 q₀₁ := fun i ↦ by fin_cases i <;> norm_num [p₀, q₀₁]
  have hp₁_q₀₁ : p₁ ∈ closedDyadicCube 0 q₀₁ := fun i ↦ by fin_cases i <;> norm_num [p₁, q₀₁]
  have hp₁_q₁₂ : p₁ ∈ closedDyadicCube 0 q₁₂ := fun i ↦ by fin_cases i <;> norm_num [p₁, q₁₂]
  have hp₂_q₁₂ : p₂ ∈ closedDyadicCube 0 q₁₂ := fun i ↦ by fin_cases i <;> norm_num [p₂, q₁₂]
  have hp₂_q₂₃ : p₂ ∈ closedDyadicCube 0 q₂₃ := fun i ↦ by fin_cases i <;> norm_num [p₂, q₂₃]
  have hp₃_q₂₃ : p₃ ∈ closedDyadicCube 0 q₂₃ := fun i ↦ by fin_cases i <;> norm_num [p₃, q₂₃]
  have hp₃_q₃₄ : p₃ ∈ closedDyadicCube 0 q₃₄ := fun i ↦ by fin_cases i <;> norm_num [p₃, q₃₄]
  have hp₄_q₃₄ : p₄ ∈ closedDyadicCube 0 q₃₄ := fun i ↦ by fin_cases i <;> norm_num [p₄, q₃₄]
  have hp₄_q₄₀ : p₄ ∈ closedDyadicCube 0 q₄₀ := fun i ↦ by fin_cases i <;> norm_num [p₄, q₄₀]
  have hp₀_q₄₀ : p₀ ∈ closedDyadicCube 0 q₄₀ := fun i ↦ by fin_cases i <;> norm_num [p₀, q₄₀]
  have hcl_le3 : closedDyadicCoverNumber A 1 ≤ 3 := by
    have hcov : A ⊆ ⋃ q ∈ ({q₀₁, q₂₃, q₄₀} : Finset (Fin 3 → ℤ)),
        closedDyadicCube (dyadicScale 1) q := by
      rw [hscale]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact mem_iUnion₂.mpr ⟨q₀₁, by simp, hp₀_q₀₁⟩
      · exact mem_iUnion₂.mpr ⟨q₀₁, by simp, hp₁_q₀₁⟩
      · exact mem_iUnion₂.mpr ⟨q₂₃, by simp, hp₂_q₂₃⟩
      · exact mem_iUnion₂.mpr ⟨q₂₃, by simp, hp₃_q₂₃⟩
      · exact mem_iUnion₂.mpr ⟨q₄₀, by simp, hp₄_q₄₀⟩
    exact (closedDyadicCoverNumber_le_of_cover hcov).trans Finset.card_le_three
  have hno_nonadj : ∀ q : Fin 3 → ℤ,
      ¬ (p₀ ∈ closedDyadicCube 0 q ∧ p₂ ∈ closedDyadicCube 0 q) ∧
      ¬ (p₀ ∈ closedDyadicCube 0 q ∧ p₃ ∈ closedDyadicCube 0 q) ∧
      ¬ (p₁ ∈ closedDyadicCube 0 q ∧ p₃ ∈ closedDyadicCube 0 q) ∧
      ¬ (p₁ ∈ closedDyadicCube 0 q ∧ p₄ ∈ closedDyadicCube 0 q) ∧
      ¬ (p₂ ∈ closedDyadicCube 0 q ∧ p₄ ∈ closedDyadicCube 0 q) := by
    intro q
    simp only [mem_closedDyadicCube_zero_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h0, h2⟩; have h00 := h0 0; have h20 := h2 0
      norm_num [p₀, p₂] at h00 h20; exact not_mem_Icc_half_three_halves (q 0) ⟨h00.1, h20.2⟩
    · rintro ⟨h0, h3⟩; have h00 := h0 0; have h30 := h3 0
      norm_num [p₀, p₃] at h00 h30; exact not_mem_Icc_half_three_halves (q 0) ⟨h00.1, h30.2⟩
    · rintro ⟨h1, h3⟩; have h12 := h1 2; have h32 := h3 2
      norm_num [p₁, p₃] at h12 h32
      exact not_mem_Icc_zero_three_halves (q 2) ⟨by exact_mod_cast h12.1, h32.2⟩
    · rintro ⟨h1, h4⟩; have h11 := h1 1; have h41 := h4 1
      norm_num [p₁, p₄] at h11 h41
      exact not_mem_Icc_zero_three_halves (q 1) ⟨by exact_mod_cast h11.1, h41.2⟩
    · rintro ⟨h2, h4⟩; have h21 := h2 1; have h41 := h4 1
      norm_num [p₂, p₄] at h21 h41
      exact not_mem_Icc_zero_three_halves (q 1) ⟨by exact_mod_cast h21.1, h41.2⟩
  have hcl_ge3 : 3 ≤ closedDyadicCoverNumber A 1 := by
    refine le_csInf ?_ ?_
    · obtain ⟨C, _, hcov⟩ :=
        exists_finset_closedDyadic_cover_card_eq_closedDyadicCoverNumber hA_bdd 1
      exact ⟨C.card, C, rfl, hcov⟩
    · rintro m ⟨C, rfl, hC⟩; rw [hscale] at hC; by_contra! hlt
      have hC_le2 : C.card ≤ 2 := by omega
      obtain ⟨q₀, hq₀, hp₀q⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₀ ∈ A))
      obtain ⟨q₁, hq₁, hp₁q⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₁ ∈ A))
      obtain ⟨q₂, hq₂, hp₂q⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₂ ∈ A))
      obtain ⟨q₃, hq₃, hp₃q⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₃ ∈ A))
      obtain ⟨q₄, hq₄, hp₄q⟩ := mem_iUnion₂.mp (hC (by simp [A] : p₄ ∈ A))
      have h02 : q₀ ≠ q₂ := fun h ↦ (hno_nonadj q₂).1 ⟨h ▸ hp₀q, hp₂q⟩
      have h03 : q₀ ≠ q₃ := fun h ↦ (hno_nonadj q₃).2.1 ⟨h ▸ hp₀q, hp₃q⟩
      have h13 : q₁ ≠ q₃ := fun h ↦ (hno_nonadj q₃).2.2.1 ⟨h ▸ hp₁q, hp₃q⟩
      have h14 : q₁ ≠ q₄ := fun h ↦ (hno_nonadj q₄).2.2.2.1 ⟨h ▸ hp₁q, hp₄q⟩
      have h24 : q₂ ≠ q₄ := fun h ↦ (hno_nonadj q₄).2.2.2.2 ⟨h ▸ hp₂q, hp₄q⟩
      have hsub1 : ({q₀, q₂} : Finset (Fin 3 → ℤ)) ⊆ C := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hq₀
        · rw [Finset.mem_singleton.mp hq]; exact hq₂
      have hcard2 : ({q₀, q₂} : Finset (Fin 3 → ℤ)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h02]), Finset.card_singleton]
      have hC_eq : {q₀, q₂} = C :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [hcard2]; exact hC_le2)
      rcases Finset.mem_insert.mp (hC_eq ▸ hq₃) with rfl | h3_2
      · exact h03 rfl
      · rw [Finset.mem_singleton] at h3_2; subst h3_2
        rcases Finset.mem_insert.mp (hC_eq ▸ hq₁) with rfl | h1_2
        · rcases Finset.mem_insert.mp (hC_eq ▸ hq₄) with rfl | h4_2
          · exact h14 rfl
          · exact h24 (Finset.mem_singleton.mp h4_2).symm
        · exact h13 (Finset.mem_singleton.mp h1_2)
  have hcl_eq3 : closedDyadicCoverNumber A 1 = 3 := le_antisymm hcl_le3 hcl_ge3
  have hprod_le8 : closedDyadicCoverNumber (euclideanProdSet A A) 1 ≤ 8 := by
    let app : (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin (3 + 3) → ℤ) := Fin.append
    let D : Finset (Fin (3 + 3) → ℤ) :=
      {app q₀₁ q₀₁, app q₀₁ q₁₂, app q₄₀ q₃₄, app q₁₂ q₃₄,
       app q₁₂ q₀₁, app q₂₃ q₂₃, app q₃₄ q₄₀, app q₃₄ q₁₂}
    have hmem_app : ∀ {x y : EuclideanSpace ℝ (Fin 3)} {qx qy : Fin 3 → ℤ},
        x ∈ closedDyadicCube 0 qx → y ∈ closedDyadicCube 0 qy →
        euclideanProdEquiv 3 3 (WithLp.toLp 2 (x, y)) ∈ closedDyadicCube 0 (app qx qy) := by
      intro x y qx qy hx hy
      refine fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have heq : euclideanProdEquiv 3 3 (WithLp.toLp 2 (x, y)) (Fin.castAdd 3 i) = x i :=
          euclideanProdEquiv_apply_castAdd (WithLp.toLp 2 (x, y)) i
        have hq : app qx qy (Fin.castAdd 3 i) = qx i := Fin.append_left qx qy i
        change (euclideanProdEquiv 3 3 (WithLp.toLp 2 (x, y))) (Fin.castAdd 3 i) ∈ _
        rw [heq, hq]; exact hx i
      · have heq : euclideanProdEquiv 3 3 (WithLp.toLp 2 (x, y)) (Fin.natAdd 3 j) = y j :=
          euclideanProdEquiv_apply_natAdd (WithLp.toLp 2 (x, y)) j
        have hq : app qx qy (Fin.natAdd 3 j) = qy j := Fin.append_right qx qy j
        change (euclideanProdEquiv 3 3 (WithLp.toLp 2 (x, y))) (Fin.natAdd 3 j) ∈ _
        rw [heq, hq]; exact hy j
    have hcov_pair : ∀ x ∈ A, ∀ y ∈ A,
        ∃ q ∈ D, euclideanProdEquiv 3 3 (WithLp.toLp 2 (x, y)) ∈ closedDyadicCube 0 q := by
      have h00 : app q₀₁ q₀₁ ∈ D := by simp [D]
      have h01 : app q₀₁ q₁₂ ∈ D := by simp [D]
      have h43 : app q₄₀ q₃₄ ∈ D := by simp [D]
      have h13 : app q₁₂ q₃₄ ∈ D := by simp [D]
      have h10 : app q₁₂ q₀₁ ∈ D := by simp [D]
      have h22 : app q₂₃ q₂₃ ∈ D := by simp [D]
      have h34 : app q₃₄ q₄₀ ∈ D := by simp [D]
      have h31 : app q₃₄ q₁₂ ∈ D := by simp [D]
      rintro x (rfl | rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨_, h00, hmem_app hp₀_q₀₁ hp₀_q₀₁⟩
      · exact ⟨_, h00, hmem_app hp₀_q₀₁ hp₁_q₀₁⟩
      · exact ⟨_, h01, hmem_app hp₀_q₀₁ hp₂_q₁₂⟩
      · exact ⟨_, h43, hmem_app hp₀_q₄₀ hp₃_q₃₄⟩
      · exact ⟨_, h43, hmem_app hp₀_q₄₀ hp₄_q₃₄⟩
      · exact ⟨_, h00, hmem_app hp₁_q₀₁ hp₀_q₀₁⟩
      · exact ⟨_, h00, hmem_app hp₁_q₀₁ hp₁_q₀₁⟩
      · exact ⟨_, h01, hmem_app hp₁_q₀₁ hp₂_q₁₂⟩
      · exact ⟨_, h13, hmem_app hp₁_q₁₂ hp₃_q₃₄⟩
      · exact ⟨_, h13, hmem_app hp₁_q₁₂ hp₄_q₃₄⟩
      · exact ⟨_, h10, hmem_app hp₂_q₁₂ hp₀_q₀₁⟩
      · exact ⟨_, h10, hmem_app hp₂_q₁₂ hp₁_q₀₁⟩
      · exact ⟨_, h22, hmem_app hp₂_q₂₃ hp₂_q₂₃⟩
      · exact ⟨_, h22, hmem_app hp₂_q₂₃ hp₃_q₂₃⟩
      · exact ⟨_, h13, hmem_app hp₂_q₁₂ hp₄_q₃₄⟩
      · exact ⟨_, h34, hmem_app hp₃_q₃₄ hp₀_q₄₀⟩
      · exact ⟨_, h31, hmem_app hp₃_q₃₄ hp₁_q₁₂⟩
      · exact ⟨_, h22, hmem_app hp₃_q₂₃ hp₂_q₂₃⟩
      · exact ⟨_, h22, hmem_app hp₃_q₂₃ hp₃_q₂₃⟩
      · exact ⟨_, h34, hmem_app hp₃_q₃₄ hp₄_q₄₀⟩
      · exact ⟨_, h34, hmem_app hp₄_q₃₄ hp₀_q₄₀⟩
      · exact ⟨_, h31, hmem_app hp₄_q₃₄ hp₁_q₁₂⟩
      · exact ⟨_, h31, hmem_app hp₄_q₃₄ hp₂_q₁₂⟩
      · exact ⟨_, h43, hmem_app hp₄_q₄₀ hp₃_q₃₄⟩
      · exact ⟨_, h34, hmem_app hp₄_q₃₄ hp₄_q₄₀⟩
    have hcov : euclideanProdSet A A ⊆ ⋃ q ∈ D, closedDyadicCube (dyadicScale 1) q := by
      rw [hscale]
      intro z hz
      rw [mem_euclideanProdSet_iff] at hz
      have hz_eq : z = euclideanProdEquiv 3 3 (WithLp.toLp 2
          (WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd 3 i),
           WithLp.toLp 2 fun j ↦ z.ofLp (Fin.natAdd 3 j))) :=
        ((euclideanProdEquiv 3 3).right_inv z).symm
      rw [hz_eq]
      obtain ⟨q, hqD, hzq⟩ := hcov_pair _ hz.1 _ hz.2
      exact mem_iUnion₂.mpr ⟨q, hqD, hzq⟩
    have hD_card : D.card ≤ 8 := by
      let xs : List (Fin (3 + 3) → ℤ) :=
        [app q₀₁ q₀₁, app q₀₁ q₁₂, app q₄₀ q₃₄, app q₁₂ q₃₄,
         app q₁₂ q₀₁, app q₂₃ q₂₃, app q₃₄ q₄₀, app q₃₄ q₁₂]
      have hD_eq : D = xs.toFinset := by
        simp [D, xs, List.toFinset_cons]
      rw [hD_eq]
      exact (List.toFinset_card_le xs).trans (by simp [xs])
    exact (closedDyadicCoverNumber_le_of_cover hcov).trans hD_card
  refine ⟨hA_bdd, hA_ne, hcl_eq3, hprod_le8, ?_⟩
  rw [hcl_eq3]; omega

end DyadicProduct

/-! ### Dimension Equivalence Bridges for Dyadic and Centered Cube Covers -/

section DimensionBridges

/-- Logarithmic dyadic covering ratio `Real.log (dyadicCoverNumber A ε) / Real.log (1 / ε)`. -/
noncomputable def dyadicLogRatio {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) : ℝ :=
  Real.log (dyadicCoverNumber A ε : ℝ) / Real.log (1 / ε)

/-- Definitional unfolding of `dyadicLogRatio`. -/
theorem dyadicLogRatio_def {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) :
    dyadicLogRatio A ε = Real.log (dyadicCoverNumber A ε : ℝ) / Real.log (1 / ε) :=
  rfl

/-- Logarithmic cube covering ratio `Real.log (cubeCoverNumber A ε) / Real.log (1 / ε)`. -/
noncomputable def cubeLogRatio {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) : ℝ :=
  Real.log (cubeCoverNumber A ε : ℝ) / Real.log (1 / ε)

/-- Definitional unfolding of `cubeLogRatio`. -/
theorem cubeLogRatio_def {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) :
    cubeLogRatio A ε = Real.log (cubeCoverNumber A ε : ℝ) / Real.log (1 / ε) :=
  rfl

private lemma tendsto_const_div_log_inv (C : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ C / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Filter.Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [one_div, Real.log_inv] using tendsto_const_nhds.div_atTop hneg

private lemma abs_log_div_le_of_mul_bounds {a b C ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 1 ≤ C)
    (h1 : a ≤ C * b) (h2 : b ≤ C * a) (hε0 : 0 < ε) (hε1 : ε < 1) :
    |Real.log a / Real.log (1 / ε) - Real.log b / Real.log (1 / ε)| ≤
      Real.log C / Real.log (1 / ε) := by
  have hlog_pos : 0 < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hε0 hε1)
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hsub1 : Real.log a - Real.log b ≤ Real.log C := by
    have hlog := Real.log_le_log ha h1
    rw [Real.log_mul hC_pos.ne' hb.ne'] at hlog
    linarith
  have hsub2 : Real.log b - Real.log a ≤ Real.log C := by
    have hlog := Real.log_le_log hb h2
    rw [Real.log_mul hC_pos.ne' ha.ne'] at hlog
    linarith
  rw [← sub_div, abs_div, abs_of_pos hlog_pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, hsub1⟩) hlog_pos.le

/-- Asymptotic equivalence `cubeLogRatio A ε - minkowskiLogRatio A ε → 0` as `ε → 0⁺` for
bounded nonempty `A`. -/
theorem tendsto_cubeLogRatio_sub_minkowskiLogRatio {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    Filter.Tendsto (fun ε ↦ cubeLogRatio A ε - minkowskiLogRatio A ε) (𝓝[>] 0) (𝓝 0) := by
  let C : ℝ := ((max (2 ^ k) ((k + 1) ^ k) : ℕ) : ℝ)
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact_mod_cast (Nat.one_le_pow k 2 zero_lt_two).trans (le_max_left (2 ^ k) ((k + 1) ^ k))
  refine squeeze_zero_norm' ?_ (tendsto_const_div_log_inv (Real.log C))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [cubeLogRatio_def, minkowskiLogRatio_def, Real.norm_eq_abs]
  have ha : 0 < (cubeCoverNumber A ε : ℝ) := by
    exact_mod_cast cubeCoverNumber_pos_of_nonempty hA hne hε.1
  have hb : 0 < (ballCoverNumber A ε : ℝ) := by
    exact_mod_cast ballCoverNumber_pos_of_nonempty
      (hasFiniteUpperBoxDim_of_isBounded_euclidean hA).totallyBounded hne hε.1
  have h1 : (cubeCoverNumber A ε : ℝ) ≤ C * (ballCoverNumber A ε : ℝ) := by
    have hnat : cubeCoverNumber A ε ≤ max (2 ^ k) ((k + 1) ^ k) * ballCoverNumber A ε :=
      (cubeCoverNumber_le_two_pow_mul_ballCoverNumber hA hε.1).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    dsimp [C]; exact_mod_cast hnat
  have h2 : (ballCoverNumber A ε : ℝ) ≤ C * (cubeCoverNumber A ε : ℝ) := by
    have hnat : ballCoverNumber A ε ≤ max (2 ^ k) ((k + 1) ^ k) * cubeCoverNumber A ε :=
      (ballCoverNumber_le_mul_cubeCoverNumber hA hε.1).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _))
    dsimp [C]; exact_mod_cast hnat
  exact abs_log_div_le_of_mul_bounds ha hb hC1 h1 h2 hε.1 hε.2

/-- Asymptotic equivalence `dyadicLogRatio A ε - minkowskiLogRatio A ε → 0` as `ε → 0⁺` for
bounded nonempty `A`. -/
theorem tendsto_dyadicLogRatio_sub_minkowskiLogRatio {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    Filter.Tendsto (fun ε ↦ dyadicLogRatio A ε - minkowskiLogRatio A ε) (𝓝[>] 0) (𝓝 0) := by
  have hdiff : Filter.Tendsto (fun ε ↦ dyadicLogRatio A ε - cubeLogRatio A ε) (𝓝[>] 0) (𝓝 0) := by
    let C : ℝ := ((2 ^ k : ℕ) : ℝ)
    have hC1 : 1 ≤ C := by dsimp [C]; exact_mod_cast Nat.one_le_pow k 2 zero_lt_two
    refine squeeze_zero_norm' ?_ (tendsto_const_div_log_inv (Real.log C))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [dyadicLogRatio_def, cubeLogRatio_def, Real.norm_eq_abs]
    have ha : 0 < (dyadicCoverNumber A ε : ℝ) := by
      exact_mod_cast dyadicCoverNumber_pos_of_nonempty hA hne ε
    have hb : 0 < (cubeCoverNumber A ε : ℝ) := by
      exact_mod_cast cubeCoverNumber_pos_of_nonempty hA hne hε.1
    have h1 : (dyadicCoverNumber A ε : ℝ) ≤ C * (cubeCoverNumber A ε : ℝ) := by
      dsimp [C]; exact_mod_cast dyadicCoverNumber_le_two_pow_mul_cubeCoverNumber hA hε.1
    have h2 : (cubeCoverNumber A ε : ℝ) ≤ C * (dyadicCoverNumber A ε : ℝ) := by
      dsimp [C]; exact_mod_cast cubeCoverNumber_le_two_pow_mul_dyadicCoverNumber hA hε.1
    exact abs_log_div_le_of_mul_bounds ha hb hC1 h1 h2 hε.1 hε.2
  simpa only [sub_add_sub_cancel, add_zero] using
    hdiff.add (tendsto_cubeLogRatio_sub_minkowskiLogRatio hA hne)

private lemma exists_bound_of_tendsto_sub_bounded {f g : ℝ → ℝ}
    (hdiff : Filter.Tendsto (fun ε ↦ f ε - g ε) (𝓝[>] 0) (𝓝 0))
    (hg_bdd : ∃ M : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ g ε ∧ g ε ≤ M) :
    (Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) f ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) f) ∧
    (Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) g ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) g) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ g ε ∧ g ε ≤ M :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) hM
  have hdiff_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |f ε - g ε| ≤ 1 := by
    filter_upwards [hdiff.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with ε hε
    simpa [Real.dist_eq] using hε.le
  have hf_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -1 ≤ f ε ∧ f ε ≤ M + 1 := by
    filter_upwards [hg_ev, hdiff_ev] with ε hge hde
    obtain ⟨h1, h2⟩ := abs_le.mp hde
    exact ⟨by linarith, by linarith⟩
  exact ⟨⟨Filter.isBoundedUnder_of_eventually_le (a := M + 1) (hf_ev.mono fun _ h ↦ h.2),
      Filter.isBoundedUnder_of_eventually_ge (a := -1) (hf_ev.mono fun _ h ↦ h.1)⟩,
    ⟨Filter.isBoundedUnder_of_eventually_le (a := M) (hg_ev.mono fun _ h ↦ h.2),
      Filter.isBoundedUnder_of_eventually_ge (a := 0) (hg_ev.mono fun _ h ↦ h.1)⟩⟩

private lemma limsup_eq_of_tendsto_sub {f g : ℝ → ℝ}
    (hdiff : Filter.Tendsto (fun ε ↦ f ε - g ε) (𝓝[>] 0) (𝓝 0))
    (hg_bdd : ∃ M : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ g ε ∧ g ε ≤ M) :
    Filter.limsup f (𝓝[>] 0) = Filter.limsup g (𝓝[>] 0) := by
  obtain ⟨⟨hf_le, hf_ge⟩, ⟨hg_le, hg_ge⟩⟩ := exists_bound_of_tendsto_sub_bounded hdiff hg_bdd
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    let δ : ℝ := (y - Filter.limsup g (𝓝[>] 0)) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
    have h1 := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hg_le
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε - g ε < δ := hdiff.eventually (Iio_mem_nhds hδ)
    refine Filter.limsup_le_of_le hf_ge.isCoboundedUnder_le ?_
    filter_upwards [h1, h2] with ε hε1 hε2; dsimp [δ] at hε1 hε2; linarith
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    let δ : ℝ := (y - Filter.limsup f (𝓝[>] 0)) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
    have h1 := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hf_le
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -δ < f ε - g ε :=
      hdiff.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ))
    refine Filter.limsup_le_of_le hg_ge.isCoboundedUnder_le ?_
    filter_upwards [h1, h2] with ε hε1 hε2; dsimp [δ] at hε1 hε2; linarith

private lemma liminf_eq_of_tendsto_sub {f g : ℝ → ℝ}
    (hdiff : Filter.Tendsto (fun ε ↦ f ε - g ε) (𝓝[>] 0) (𝓝 0))
    (hg_bdd : ∃ M : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ g ε ∧ g ε ≤ M) :
    Filter.liminf f (𝓝[>] 0) = Filter.liminf g (𝓝[>] 0) := by
  obtain ⟨⟨hf_le, hf_ge⟩, ⟨hg_le, hg_ge⟩⟩ := exists_bound_of_tendsto_sub_bounded hdiff hg_bdd
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    let δ : ℝ := (Filter.liminf f (𝓝[>] 0) - y) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
    have h1 := Filter.eventually_lt_of_lt_liminf (sub_lt_self _ hδ) hf_ge
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε - g ε < δ := hdiff.eventually (Iio_mem_nhds hδ)
    refine Filter.le_liminf_of_le hg_le.isCoboundedUnder_ge ?_
    filter_upwards [h1, h2] with ε hε1 hε2; dsimp [δ] at hε1 hε2; linarith
  · refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    let δ : ℝ := (Filter.liminf g (𝓝[>] 0) - y) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
    have h1 := Filter.eventually_lt_of_lt_liminf (sub_lt_self _ hδ) hg_ge
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -δ < f ε - g ε :=
      hdiff.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ))
    refine Filter.le_liminf_of_le hf_le.isCoboundedUnder_ge ?_
    filter_upwards [h1, h2] with ε hε1 hε2; dsimp [δ] at hε1 hε2; linarith

/-- Upper Minkowski dimension equals `Filter.limsup (dyadicLogRatio A) (𝓝[>] 0)` for bounded
nonempty `A`. -/
theorem upperMinkowskiDim_eq_limsup_dyadicLogRatio {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    upperMinkowskiDim A = Filter.limsup (dyadicLogRatio A) (𝓝[>] 0) :=
  (upperMinkowskiDim_def A).trans
    (limsup_eq_of_tendsto_sub (tendsto_dyadicLogRatio_sub_minkowskiLogRatio hA hne)
      (exists_bound_minkowskiLogRatio_euclidean hA)).symm

/-- Lower Minkowski dimension equals `Filter.liminf (dyadicLogRatio A) (𝓝[>] 0)` for bounded
nonempty `A`. -/
theorem lowerMinkowskiDim_eq_liminf_dyadicLogRatio {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    lowerMinkowskiDim A = Filter.liminf (dyadicLogRatio A) (𝓝[>] 0) :=
  (lowerMinkowskiDim_def A).trans
    (liminf_eq_of_tendsto_sub (tendsto_dyadicLogRatio_sub_minkowskiLogRatio hA hne)
      (exists_bound_minkowskiLogRatio_euclidean hA)).symm

/-- `HasMinkowskiDim A d` holds if and only if `dyadicLogRatio A ε → d` as `ε → 0⁺` for bounded
nonempty `A`. -/
theorem hasMinkowskiDim_iff_tendsto_dyadicLogRatio {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty)
    {d : ℝ} :
    HasMinkowskiDim A d ↔ Filter.Tendsto (dyadicLogRatio A) (𝓝[>] 0) (𝓝 d) := by
  rw [hasMinkowskiDim_iff]
  have hdiff := tendsto_dyadicLogRatio_sub_minkowskiLogRatio hA hne
  exact ⟨fun h ↦ by simpa only [sub_add_cancel, zero_add] using hdiff.add h,
    fun h ↦ by simpa only [sub_sub_cancel, sub_zero] using h.sub hdiff⟩

/-- Upper Minkowski dimension equals `Filter.limsup (cubeLogRatio A) (𝓝[>] 0)` for bounded
nonempty `A`. -/
theorem upperMinkowskiDim_eq_limsup_cubeLogRatio {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    upperMinkowskiDim A = Filter.limsup (cubeLogRatio A) (𝓝[>] 0) :=
  (upperMinkowskiDim_def A).trans
    (limsup_eq_of_tendsto_sub (tendsto_cubeLogRatio_sub_minkowskiLogRatio hA hne)
      (exists_bound_minkowskiLogRatio_euclidean hA)).symm

/-- Lower Minkowski dimension equals `Filter.liminf (cubeLogRatio A) (𝓝[>] 0)` for bounded
nonempty `A`. -/
theorem lowerMinkowskiDim_eq_liminf_cubeLogRatio {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    lowerMinkowskiDim A = Filter.liminf (cubeLogRatio A) (𝓝[>] 0) :=
  (lowerMinkowskiDim_def A).trans
    (liminf_eq_of_tendsto_sub (tendsto_cubeLogRatio_sub_minkowskiLogRatio hA hne)
      (exists_bound_minkowskiLogRatio_euclidean hA)).symm

/-- `HasMinkowskiDim A d` holds if and only if `cubeLogRatio A ε → d` as `ε → 0⁺` for bounded
nonempty `A`. -/
theorem hasMinkowskiDim_iff_tendsto_cubeLogRatio {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (hne : A.Nonempty)
    {d : ℝ} :
    HasMinkowskiDim A d ↔ Filter.Tendsto (cubeLogRatio A) (𝓝[>] 0) (𝓝 d) := by
  rw [hasMinkowskiDim_iff]
  have hdiff := tendsto_cubeLogRatio_sub_minkowskiLogRatio hA hne
  exact ⟨fun h ↦ by simpa only [sub_add_cancel, zero_add] using hdiff.add h,
    fun h ↦ by simpa only [sub_sub_cancel, sub_zero] using h.sub hdiff⟩

/-- Asymptotic equivalence `cubeLogRatio A ε - minkowskiLogRatio A ε → 0` as `ε → 0⁺` for
every bounded `A` (including `A = ∅`, where both ratios vanish identically). -/
theorem tendsto_cubeLogRatio_sub_minkowskiLogRatio_of_isBounded {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    Filter.Tendsto (fun ε ↦ cubeLogRatio A ε - minkowskiLogRatio A ε) (𝓝[>] 0) (𝓝 0) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have hzero : (fun ε ↦ cubeLogRatio (∅ : Set (EuclideanSpace ℝ (Fin k))) ε -
        minkowskiLogRatio (∅ : Set (EuclideanSpace ℝ (Fin k))) ε) = fun _ ↦ 0 := by
      ext ε; simp [cubeLogRatio_def, minkowskiLogRatio_def]
    rw [hzero]; exact tendsto_const_nhds
  · exact tendsto_cubeLogRatio_sub_minkowskiLogRatio hA hne

/-- Asymptotic equivalence `dyadicLogRatio A ε - minkowskiLogRatio A ε → 0` as `ε → 0⁺` for
every bounded `A` (including `A = ∅`, where both ratios vanish identically). -/
theorem tendsto_dyadicLogRatio_sub_minkowskiLogRatio_of_isBounded {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    Filter.Tendsto (fun ε ↦ dyadicLogRatio A ε - minkowskiLogRatio A ε) (𝓝[>] 0) (𝓝 0) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have hzero : (fun ε ↦ dyadicLogRatio (∅ : Set (EuclideanSpace ℝ (Fin k))) ε -
        minkowskiLogRatio (∅ : Set (EuclideanSpace ℝ (Fin k))) ε) = fun _ ↦ 0 := by
      ext ε; simp [dyadicLogRatio_def, minkowskiLogRatio_def]
    rw [hzero]; exact tendsto_const_nhds
  · exact tendsto_dyadicLogRatio_sub_minkowskiLogRatio hA hne

/-- `HasMinkowskiDim A d` holds if and only if `dyadicLogRatio A ε → d` as `ε → 0⁺` for every
bounded `A` (including `A = ∅`). -/
theorem hasMinkowskiDim_iff_tendsto_dyadicLogRatio_of_isBounded {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {d : ℝ} :
    HasMinkowskiDim A d ↔ Filter.Tendsto (dyadicLogRatio A) (𝓝[>] 0) (𝓝 d) := by
  rw [hasMinkowskiDim_iff]
  have hdiff := tendsto_dyadicLogRatio_sub_minkowskiLogRatio_of_isBounded hA
  exact ⟨fun h ↦ by simpa only [sub_add_cancel, zero_add] using hdiff.add h,
    fun h ↦ by simpa only [sub_sub_cancel, sub_zero] using h.sub hdiff⟩

/-- `HasMinkowskiDim A d` holds if and only if `cubeLogRatio A ε → d` as `ε → 0⁺` for every
bounded `A` (including `A = ∅`). -/
theorem hasMinkowskiDim_iff_tendsto_cubeLogRatio_of_isBounded {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {d : ℝ} :
    HasMinkowskiDim A d ↔ Filter.Tendsto (cubeLogRatio A) (𝓝[>] 0) (𝓝 d) := by
  rw [hasMinkowskiDim_iff]
  have hdiff := tendsto_cubeLogRatio_sub_minkowskiLogRatio_of_isBounded hA
  exact ⟨fun h ↦ by simpa only [sub_add_cancel, zero_add] using hdiff.add h,
    fun h ↦ by simpa only [sub_sub_cancel, sub_zero] using h.sub hdiff⟩

/-- Dyadic characterization of standard Minkowski dimension: for every bounded
`A ⊆ EuclideanSpace ℝ (Fin d)` whose standard Minkowski dimension exists,
`dyadicLogRatio A ε → minkowskiDim A` as `ε → 0⁺`. -/
theorem tendsto_dyadicLogRatio_minkowskiDim {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A)
    (hdim : ∃ s, HasMinkowskiDim A s) :
    Filter.Tendsto (dyadicLogRatio A) (𝓝[>] 0) (𝓝 (minkowskiDim A)) := by
  obtain ⟨s, hs⟩ := hdim
  rw [hs.minkowskiDim_eq]
  exact (hasMinkowskiDim_iff_tendsto_dyadicLogRatio_of_isBounded hA).mp hs

/-- General scale formulation of the dyadic characterization of standard Minkowski dimension: for
bounded `A ⊆ EuclideanSpace ℝ (Fin d)` admitting a standard Minkowski dimension and any scale
assignment `k : ℝ → ℤ` eventually satisfying `2 ^ (-(k ε + 1)) < ε ≤ 2 ^ (-k ε)` as `ε → 0⁺`
(note `dyadicScale` satisfies this by `dyadicScale_spec`), the dyadic logarithmic ratio at scale
`2 ^ (-k ε)` converges to `minkowskiDim A` as `ε → 0⁺`. -/
theorem tendsto_dyadicLogRatio_minkowskiDim_of_scale {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A)
    (hdim : ∃ s, HasMinkowskiDim A s) {k : ℝ → ℤ}
    (hk : ∀ᶠ ε in 𝓝[>] 0, (2 : ℝ) ^ (-(k ε + 1)) < ε ∧ ε ≤ (2 : ℝ) ^ (-k ε)) :
    Filter.Tendsto
      (fun ε ↦ Real.log (dyadicCoverNumber A ((2 : ℝ) ^ (-k ε)) : ℝ) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (minkowskiDim A)) := by
  refine (tendsto_dyadicLogRatio_minkowskiDim hA hdim).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hk] with ε (hε : 0 < ε) hkε
  have hkeq : dyadicScale ε = k ε := (dyadicScale_eq_iff hε).mpr hkε
  rw [dyadicLogRatio_def, dyadicCoverNumber_def, dyadicCoverNumber_def,
    dyadicScale_two_pow_neg, hkeq]

end DimensionBridges

end Papers.arxiv_2102_13050

end
