module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshan Bi, Zhen-Feng Cai, Kit Ian Kou,
   "Biquaternion Z Transform", arXiv:2108.02975, https://arxiv.org/abs/2108.02975. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_02975.SpecialFunctions

/-!
# Biquaternion Trigonometric Functions, Euler Formulas, and Z Transforms

This module formalizes Example 3.2 (Eqs. (34)–(38), lines 564–638) and Table 2 (rows 6–7,
lines 744–748) of Section 3 of Wenshan Bi, Zhen-Feng Cai, and Kit Ian Kou,
*Biquaternion Z Transform* (`arXiv:2108.02975v1`, `elsarticle-Z-0130.tex`) in Lean with standard
axioms, building on `Papers.arxiv_2108_02975.SpecialFunctions`.

## Main declarations

* `Papers.arxiv_2108_02975.biquatCos`, `Papers.arxiv_2108_02975.biquatSin`: Banach-algebra
  cosine and sine on `ℍ[ℂ]` defined by their power series, agreeing with `Complex.cos` and
  `Complex.sin` on `ℂ` (`biquatCos_coe_complex`, `biquatSin_coe_complex`).
* `Papers.arxiv_2108_02975.biquatCos_eq_half_add_biquatExp`,
  `Papers.arxiv_2108_02975.biquatSin_eq_neg_half_mul_sub_biquatExp`: Euler formulas for any
  biquaternion `q` and commuting imaginary square-root `u` (`u ^ 2 = -1`).
* `Papers.arxiv_2108_02975.biquatVecSq`,
  `Papers.arxiv_2108_02975.biquatExp_of_vecSq_eq`,
  `Papers.arxiv_2108_02975.biquatExp_of_vecSq_eq_zero`,
  `Papers.arxiv_2108_02975.biquatCos_mul_nat_of_vecSq_eq`,
  `Papers.arxiv_2108_02975.biquatSin_mul_nat_of_vecSq_eq`,
  `Papers.arxiv_2108_02975.biquatCos_mul_nat_of_vecSq_eq_zero`,
  `Papers.arxiv_2108_02975.biquatSin_mul_nat_of_vecSq_eq_zero`: Eqs. (34)–(36) decomposing
  `exp(q)`, `cos(q n)`, and `sin(q n)` in both the non-isotropic (`q₁² + q₂² + q₃² = ω² ≠ 0`)
  and isotropic/null (`q₁² + q₂² + q₃² = 0`) regimes.
* `Papers.arxiv_2108_02975.example3_2_cos_zTransform_of_vecSq_eq`,
  `Papers.arxiv_2108_02975.example3_2_sin_zTransform_of_vecSq_eq`,
  `Papers.arxiv_2108_02975.example3_2_cos_zTransform_complex`,
  `Papers.arxiv_2108_02975.example3_2_sin_zTransform_complex`,
  `Papers.arxiv_2108_02975.example3_2_cos_zTransform_coe_complex`,
  `Papers.arxiv_2108_02975.example3_2_sin_zTransform_coe_complex`: Z transforms of `cos(q n)` and
  `sin(q n)` (Eqs. (37)–(38) and Table 2 rows 6–7).
* `Papers.arxiv_2108_02975.example3_2_roc_counterexample`,
  `Papers.arxiv_2108_02975.example3_2_null_vector_non_classical` (in
  `Papers.arxiv_2108_02975.NullVectorTrig`): counterexamples documenting the one-sided ROC
  omission on line 635 and the non-zero null-vector linear growth on lines 599, 611, and 617 of
  `arXiv:2108.02975v1`.

## Source correspondence

* Section 3, Example 3.2 (Eqs. (34)–(38), lines 564–638, and Table 2 rows 6–7, lines 744–748):
  all declarations in this module.

## Formalization Notes

* Section 3, Example 3.2, line 635 in `arXiv:2108.02975v1`: the proof states only the one-sided
  condition `‖x‖ > ‖p‖` with `p = exp((q̲ / |q̲|) q)`, omitting the companion bound
  `‖x‖ > ‖exp(-(q̲ / |q̲|) q)‖`. For `q = i` (`ω = 1`) and `x = 1 : ℂ`,
  `‖exp(i · i)‖ = e⁻¹ < 1 = ‖x‖`, yet `‖exp(-i · i)‖ = e > 1` and `𝒳[cos(i n)](1)` diverges
  (`example3_2_roc_counterexample` in `Papers.arxiv_2108_02975.NullVectorTrig`).
* Section 3, Example 3.2, Eqs. (37)–(38) (lines 599, 611) and line 617 in `arXiv:2108.02975v1`:
  the second branch (`|q̲| = 0`) claims that `𝒳[cos(q n)](x)` reduces to the classical Z
  transform and omits the linear-in-`n` terms `-q̲ n sin(q₀ n)` and `+q̲ n cos(q₀ n)` from
  Eqs. (34)–(35). When `q̲ ≠ 0` with `q₁² + q₂² + q₃² = 0` (e.g., `q = i + I j`), `sin(q n) = n q`
  has Z transform `2 q` at `x = 2` rather than `0` (`example3_2_null_vector_non_classical` in
  `Papers.arxiv_2108_02975.NullVectorTrig`); the classical rational formulas hold when `q̲ = 0`
  (`example3_2_cos_zTransform_coe_complex`, `example3_2_sin_zTransform_coe_complex`).
-/

public section

open Filter Topology Finset
open scoped Quaternion

namespace Papers.arxiv_2108_02975

/-! ### 1. Power-Series Cosine and Sine on `ℍ[ℂ]` -/

/-- Banach-algebra cosine `cos(q) = ∑' k : ℕ, ((-1)^k / (2k)!) • q ^ (2k)` on `ℍ[ℂ]`. -/
noncomputable def biquatCos (q : ℍ[ℂ]) : ℍ[ℂ] :=
  ∑' k : ℕ, ((((-1 : ℂ) ^ k / ((2 * k).factorial : ℂ)) : ℂ)) • q ^ (2 * k)

/-- Banach-algebra sine `sin(q) = ∑' k : ℕ, ((-1)^k / (2k + 1)!) • q ^ (2k + 1)` on `ℍ[ℂ]`. -/
noncomputable def biquatSin (q : ℍ[ℂ]) : ℍ[ℂ] :=
  ∑' k : ℕ, ((((-1 : ℂ) ^ k / ((2 * k + 1).factorial : ℂ)) : ℂ)) • q ^ (2 * k + 1)

private theorem hasSum_biquatExp_series (a : ℍ[ℂ]) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ : ℂ) • a ^ n) (biquatExp a) := by
  have hs : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ : ℂ) • a ^ n := by
    simpa [inv_natCast_smul_eq ℂ ℚ] using (NormedSpace.expSeries_summable' a)
  rw [biquatExp_def]
  exact hs.hasSum

private theorem summable_norm_biquatExp_terms (q : ℍ[ℂ]) :
    Summable fun n : ℕ ↦ ‖((n.factorial : ℂ)⁻¹ : ℂ) • q ^ n‖ := by
  refine (Real.summable_pow_div_factorial ‖q‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le q n) (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem summable_biquatCos_terms (q : ℍ[ℂ]) :
    Summable fun k : ℕ ↦ ((((-1 : ℂ) ^ k / ((2 * k).factorial : ℂ)) : ℂ)) • q ^ (2 * k) := by
  have heven : Summable fun k : ℕ ↦ ‖(((2 * k).factorial : ℂ)⁻¹ : ℂ) • q ^ (2 * k)‖ :=
    (summable_norm_biquatExp_terms q).comp_injective fun _ _ h ↦ by omega
  refine Summable.of_norm (heven.congr fun k ↦ ?_)
  simp [norm_smul]

private theorem summable_biquatSin_terms (q : ℍ[ℂ]) :
    Summable fun k : ℕ ↦
      ((((-1 : ℂ) ^ k / ((2 * k + 1).factorial : ℂ)) : ℂ)) • q ^ (2 * k + 1) := by
  have hodd : Summable fun k : ℕ ↦ ‖(((2 * k + 1).factorial : ℂ)⁻¹ : ℂ) • q ^ (2 * k + 1)‖ :=
    (summable_norm_biquatExp_terms q).comp_injective fun _ _ h ↦ by omega
  refine Summable.of_norm (hodd.congr fun k ↦ ?_)
  simp [norm_smul]

@[simp] theorem biquatCos_zero : biquatCos 0 = 1 := by
  rw [biquatCos, tsum_eq_single 0]
  · simp
  · intro k hk
    have h2 : 2 * k ≠ 0 := by omega
    rw [zero_pow h2, smul_zero]

@[simp] theorem biquatSin_zero : biquatSin 0 = 0 := by
  rw [biquatSin]
  simp_rw [zero_pow (Nat.succ_ne_zero _), smul_zero]
  exact tsum_zero

/-- On complex scalars, `biquatCos (z : ℍ[ℂ])` coincides with `((Complex.cos z : ℂ) : ℍ[ℂ])`. -/
theorem biquatCos_coe_complex (z : ℂ) :
    biquatCos (z : ℍ[ℂ]) = ((Complex.cos z : ℂ) : ℍ[ℂ]) := by
  rw [biquatCos, Complex.cos_eq_tsum]
  have hterm (k : ℕ) :
      ((((-1 : ℂ) ^ k / ((2 * k).factorial : ℂ)) : ℂ)) • (z : ℍ[ℂ]) ^ (2 * k) =
        ((((-1 : ℂ) ^ k * z ^ (2 * k) / ((2 * k).factorial : ℂ)) : ℂ) : ℍ[ℂ]) := by
    rw [← Quaternion.coe_pow, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
      div_mul_eq_mul_div]
  simp_rw [hterm]
  exact ((hasSum_biquat_iff _ _).mpr ⟨by simp [(Complex.hasSum_cos z).summable.hasSum],
    by simp [hasSum_zero], by simp [hasSum_zero], by simp [hasSum_zero]⟩).tsum_eq

/-- On complex scalars, `biquatSin (z : ℍ[ℂ])` coincides with `((Complex.sin z : ℂ) : ℍ[ℂ])`. -/
theorem biquatSin_coe_complex (z : ℂ) :
    biquatSin (z : ℍ[ℂ]) = ((Complex.sin z : ℂ) : ℍ[ℂ]) := by
  rw [biquatSin, Complex.sin_eq_tsum]
  have hterm (k : ℕ) :
      ((((-1 : ℂ) ^ k / ((2 * k + 1).factorial : ℂ)) : ℂ)) • (z : ℍ[ℂ]) ^ (2 * k + 1) =
        ((((-1 : ℂ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) : ℂ) : ℍ[ℂ]) := by
    rw [← Quaternion.coe_pow, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
      div_mul_eq_mul_div]
  simp_rw [hterm]
  exact ((hasSum_biquat_iff _ _).mpr ⟨by simp [(Complex.hasSum_sin z).summable.hasSum],
    by simp [hasSum_zero], by simp [hasSum_zero], by simp [hasSum_zero]⟩).tsum_eq

/-! ### 2. Euler Formulas for Commuting Square Roots of `-1` -/

private theorem neg_pow_even_biquat (x : ℍ[ℂ]) (k : ℕ) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_add, ih, pow_two, pow_two, neg_mul_neg]

private theorem neg_pow_odd_biquat (x : ℍ[ℂ]) (k : ℕ) :
    (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  rw [pow_succ, neg_pow_even_biquat, mul_neg, ← pow_succ]

private theorem comm_mul_pow_even {u q : ℍ[ℂ]} (hcomm : Commute u q) (hu : u ^ 2 = -1) (k : ℕ) :
    (u * q) ^ (2 * k) = ((-1 : ℂ) ^ k) • q ^ (2 * k) := by
  rw [hcomm.mul_pow, pow_mul, hu, ← Quaternion.coe_one, ← Quaternion.coe_neg, ← Quaternion.coe_pow,
    Quaternion.coe_mul_eq_smul]

private theorem comm_mul_pow_odd {u q : ℍ[ℂ]} (hcomm : Commute u q) (hu : u ^ 2 = -1) (k : ℕ) :
    (u * q) ^ (2 * k + 1) = u * (((-1 : ℂ) ^ k) • q ^ (2 * k + 1)) := by
  rw [pow_succ, comm_mul_pow_even hcomm hu k, smul_mul_assoc, ← mul_assoc (q ^ (2 * k)),
    (hcomm.pow_right (2 * k)).symm.eq, mul_assoc u, ← pow_succ, mul_smul_comm]

/-- Euler cosine formula: if `Commute u q` and `u ^ 2 = -1`, then
`biquatCos q = (1 / 2) • (biquatExp (u * q) + biquatExp (-(u * q)))`. -/
theorem biquatCos_eq_half_add_biquatExp {u q : ℍ[ℂ]}
    (hcomm : Commute u q) (hu : u ^ 2 = -1) :
    biquatCos q = ((2 : ℂ)⁻¹) • (biquatExp (u * q) + biquatExp (-(u * q))) := by
  have hsum := ((hasSum_biquatExp_series (u * q)).add
    (hasSum_biquatExp_series (-(u * q)))).const_smul ((2 : ℂ)⁻¹)
  have hpair := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hsum
  have hfib :
      HasSum (fun k : ℕ ↦ ((((-1 : ℂ) ^ k / ((2 * k).factorial : ℂ)) : ℂ)) • q ^ (2 * k))
        (((2 : ℂ)⁻¹) • (biquatExp (u * q) + biquatExp (-(u * q)))) := by
    refine hpair.prod_fiberwise fun k : ℕ ↦ ?_
    have h2 :
        HasSum
          (fun j : Fin 2 ↦
            (((2 : ℂ)⁻¹) •
              (((((Nat.divModEquiv 2).symm (k, j)).factorial : ℂ)⁻¹ : ℂ) •
                  (u * q) ^ ((Nat.divModEquiv 2).symm (k, j)) +
                ((((Nat.divModEquiv 2).symm (k, j)).factorial : ℂ)⁻¹ : ℂ) •
                  (-(u * q)) ^ ((Nat.divModEquiv 2).symm (k, j)))))
          (∑ j : Fin 2,
            (((2 : ℂ)⁻¹) •
              (((((Nat.divModEquiv 2).symm (k, j)).factorial : ℂ)⁻¹ : ℂ) •
                  (u * q) ^ ((Nat.divModEquiv 2).symm (k, j)) +
                ((((Nat.divModEquiv 2).symm (k, j)).factorial : ℂ)⁻¹ : ℂ) •
                  (-(u * q)) ^ ((Nat.divModEquiv 2).symm (k, j))))) :=
      hasSum_fintype _
    rw [Fin.sum_univ_two] at h2
    simp only [Nat.divModEquiv_symm_apply, Fin.val_zero, Fin.val_one, mul_comm k 2, add_zero] at h2
    rw [neg_pow_even_biquat, neg_pow_odd_biquat, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, comm_mul_pow_even hcomm hu k,
      smul_smul, inv_mul_eq_div, smul_neg (((2 * k + 1).factorial : ℂ)⁻¹),
      add_neg_cancel, smul_zero, add_zero] at h2
    simpa only [Function.comp_def, Nat.divModEquiv_symm_apply, mul_comm k 2] using h2
  rw [biquatCos]
  exact hfib.tsum_eq

/-- Euler sine formula: if `Commute u q` and `u ^ 2 = -1`, then
`biquatSin q = - (1 / 2) u * (biquatExp (u * q) - biquatExp (-(u * q)))`. -/
theorem biquatSin_eq_neg_half_mul_sub_biquatExp {u q : ℍ[ℂ]}
    (hcomm : Commute u q) (hu : u ^ 2 = -1) :
    biquatSin q =
      ((-(2 : ℂ)⁻¹) • u) * (biquatExp (u * q) - biquatExp (-(u * q))) := by
  have hsum := (((hasSum_biquatExp_series (u * q)).sub
    (hasSum_biquatExp_series (-(u * q)))).mul_left u).const_smul (-(2 : ℂ)⁻¹)
  have hpair := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hsum
  have hfib :
      HasSum (fun k : ℕ ↦ ((((-1 : ℂ) ^ k / ((2 * k + 1).factorial : ℂ)) : ℂ)) • q ^ (2 * k + 1))
        ((-(2 : ℂ)⁻¹) • (u * (biquatExp (u * q) - biquatExp (-(u * q))))) := by
    refine hpair.prod_fiberwise fun k : ℕ ↦ ?_
    have h2 :
        HasSum
          (fun j : Fin 2 ↦
            ((-(2 : ℂ)⁻¹) •
              (u *
                (((((Nat.divModEquiv 2).symm (k, j)).factorial : ℂ)⁻¹ : ℂ) •
                    (u * q) ^ ((Nat.divModEquiv 2).symm (k, j)) -
                  ((((Nat.divModEquiv 2).symm (k, j)).factorial : ℂ)⁻¹ : ℂ) •
                    (-(u * q)) ^ ((Nat.divModEquiv 2).symm (k, j))))))
          (∑ j : Fin 2,
            ((-(2 : ℂ)⁻¹) •
              (u *
                (((((Nat.divModEquiv 2).symm (k, j)).factorial : ℂ)⁻¹ : ℂ) •
                    (u * q) ^ ((Nat.divModEquiv 2).symm (k, j)) -
                  ((((Nat.divModEquiv 2).symm (k, j)).factorial : ℂ)⁻¹ : ℂ) •
                    (-(u * q)) ^ ((Nat.divModEquiv 2).symm (k, j)))))) :=
      hasSum_fintype _
    rw [Fin.sum_univ_two] at h2
    simp only [Nat.divModEquiv_symm_apply, Fin.val_zero, Fin.val_one, mul_comm k 2, add_zero] at h2
    rw [neg_pow_even_biquat, neg_pow_odd_biquat, sub_self, mul_zero, smul_zero, zero_add,
      smul_neg (((2 * k + 1).factorial : ℂ)⁻¹),
      sub_neg_eq_add, ← two_smul ℂ, mul_smul_comm, smul_smul, neg_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), neg_one_smul,
      comm_mul_pow_odd hcomm hu k, mul_smul_comm, ← mul_assoc, ← sq, hu, neg_mul, one_mul,
      smul_neg, neg_neg, smul_smul, inv_mul_eq_div] at h2
    simpa only [Function.comp_def, Nat.divModEquiv_symm_apply, mul_comm k 2] using h2
  rw [biquatSin, smul_mul_assoc]
  exact hfib.tsum_eq

private theorem commute_biquatInv_right {a b : ℍ[ℂ]} (h : Commute a b) :
    Commute a (biquatInv b) := by
  by_cases hb : IsUnit b
  · have hmul : a * biquatInv b = biquatInv b * a := by
      calc
        a * biquatInv b = biquatInv b * (b * a) * biquatInv b := by
          rw [← mul_assoc, biquatInv_mul hb, one_mul]
        _ = biquatInv b * (a * b) * biquatInv b := by rw [h.eq]
        _ = biquatInv b * a * (b * biquatInv b) := by simp only [mul_assoc]
        _ = biquatInv b * a := by rw [mul_biquatInv hb, mul_one]
    exact hmul
  · have hinv0 : biquatInv b = 0 := by
      rw [biquatInv_def]
      exact Ring.inverse_non_unit b hb
    rw [hinv0]
    exact Commute.zero_right a

private theorem commute_biquatExp_left {a x : ℍ[ℂ]} (h : Commute a x) :
    Commute (biquatExp a) x := by
  have hpart :
      ∀ N : ℕ,
        (∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹ : ℂ) • a ^ n) * x =
          x * (∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹ : ℂ) • a ^ n) := by
    intro N
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, (h.pow_left n).eq]
  have ht := (hasSum_biquatExp_series a).tendsto_sum_nat
  exact tendsto_nhds_unique (ht.mul_const x) ((ht.const_mul x).congr fun N ↦ (hpart N).symm)

private theorem biquatZTransform_geom_comm {p x : ℍ[ℂ]}
    (hx : IsUnit x) (hcomm : Commute p x) (hroc : ‖p * biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ p ^ n) x ∧
      biquatZTransform (fun n : ℕ ↦ p ^ n) x = biquatInv (1 - p * biquatInv x) := by
  have hcomm_inv : Commute p (biquatInv x) := commute_biquatInv_right hcomm
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, (summable_geometric_biquat hroc).congr fun n ↦ ?_⟩, ?_⟩
  · rw [← hcomm_inv.mul_pow]
  · simp_rw [biquatZTransform_def, ← hcomm_inv.mul_pow]
    exact tsum_geometric_biquat hroc

/-! ### 3. Non-Isotropic and Null-Vector Decompositions (Eqs. (34)–(36)) -/

/-- Complex vector-part squared sum `|q̲|² = q₁² + q₂² + q₃² : ℂ` (used in Example 3.2). -/
def biquatVecSq (q : ℍ[ℂ]) : ℂ :=
  q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

theorem biquatVec_sq (q : ℍ[ℂ]) :
    biquatVec q ^ 2 = ((-(biquatVecSq q) : ℂ) : ℍ[ℂ]) := by
  ext <;> simp [sq, biquatVecSq] <;> ring

private theorem eq_re_add_biquatVec (q : ℍ[ℂ]) :
    q = (q.re : ℍ[ℂ]) + biquatVec q := by
  ext <;> simp

private theorem commute_biquatVec_self (q : ℍ[ℂ]) : Commute (biquatVec q) q := by
  nth_rw 2 [eq_re_add_biquatVec q]
  exact (commute_coe_complex q.re (biquatVec q)).symm.add_right (Commute.refl (biquatVec q))

/-- Normalized unit imaginary vector `u = ω⁻¹ • q̲` when `q₁² + q₂² + q₃² = ω²` (`ω ≠ 0`),
corresponding to `q̲ / |q̲|` in Example 3.2. -/
noncomputable def biquatUnitVec (ω : ℂ) (q : ℍ[ℂ]) : ℍ[ℂ] :=
  (ω⁻¹ : ℂ) • biquatVec q

theorem biquatUnitVec_sq {ω : ℂ} (hω : ω ≠ 0) {q : ℍ[ℂ]} (hq : biquatVecSq q = ω ^ 2) :
    biquatUnitVec ω q ^ 2 = -1 := by
  rw [biquatUnitVec, sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    ← sq (biquatVec q), ← sq, biquatVec_sq, hq, ← Quaternion.coe_mul_eq_smul,
    ← Quaternion.coe_mul, ← Quaternion.coe_one, ← Quaternion.coe_neg]
  congr 1
  field_simp [hω]

theorem commute_biquatUnitVec {ω : ℂ} {q : ℍ[ℂ]} :
    Commute (biquatUnitVec ω q) q :=
  (commute_biquatVec_self q).smul_left (ω⁻¹ : ℂ)

/-- Exponential of a pure imaginary unit `u * (ω : ℍ[ℂ])` (`u ^ 2 = -1`) satisfies
`exp(u ω) = cos ω + u sin ω`. -/
theorem biquatExp_unit_mul_complex {u : ℍ[ℂ]} (hu : u ^ 2 = -1) (ω : ℂ) :
    biquatExp (u * (ω : ℍ[ℂ])) =
      ((Complex.cos ω : ℂ) : ℍ[ℂ]) + u * ((Complex.sin ω : ℂ) : ℍ[ℂ]) := by
  have hcomm : Commute u (ω : ℍ[ℂ]) := (commute_coe_complex ω u).symm
  have hcos := biquatCos_eq_half_add_biquatExp hcomm hu
  have hsin := biquatSin_eq_neg_half_mul_sub_biquatExp hcomm hu
  rw [biquatCos_coe_complex] at hcos
  rw [biquatSin_coe_complex] at hsin
  have husin : u * ((Complex.sin ω : ℂ) : ℍ[ℂ]) =
      ((2 : ℂ)⁻¹) • (biquatExp (u * (ω : ℍ[ℂ])) - biquatExp (-(u * (ω : ℍ[ℂ])))) := by
    rw [hsin, ← mul_assoc, Algebra.mul_smul_comm, ← sq, hu, neg_smul, smul_neg, neg_neg,
      smul_mul_assoc, one_mul]
  rw [hcos, husin, ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

/-- Eq. (36) (`|q̲| ≠ 0` branch): when `q₁² + q₂² + q₃² = ω²` with `ω ≠ 0` and
`u = ω⁻¹ • q̲`, `exp(q) = exp(q₀) * (cos ω + u sin ω)`. -/
theorem biquatExp_of_vecSq_eq {ω : ℂ} (hω : ω ≠ 0) {q : ℍ[ℂ]} (hq : biquatVecSq q = ω ^ 2) :
    biquatExp q =
      ((Complex.exp q.re : ℂ) : ℍ[ℂ]) *
        (((Complex.cos ω : ℂ) : ℍ[ℂ]) + biquatUnitVec ω q * ((Complex.sin ω : ℂ) : ℍ[ℂ])) := by
  have hvec : biquatUnitVec ω q * (ω : ℍ[ℂ]) = biquatVec q := by
    rw [biquatUnitVec, Algebra.smul_mul_assoc, Quaternion.mul_coe_eq_smul, smul_smul,
      inv_mul_cancel₀ hω, one_smul]
  calc
    biquatExp q = biquatExp ((q.re : ℍ[ℂ]) + biquatVec q) := by
          congr 1; exact eq_re_add_biquatVec q
    _ = biquatExp (q.re : ℍ[ℂ]) * biquatExp (biquatVec q) :=
          biquatExp_add_of_commute (commute_coe_complex q.re (biquatVec q))
    _ = ((Complex.exp q.re : ℂ) : ℍ[ℂ]) *
          (((Complex.cos ω : ℂ) : ℍ[ℂ]) + biquatUnitVec ω q * ((Complex.sin ω : ℂ) : ℍ[ℂ])) := by
          rw [biquatExp_coe_complex, ← hvec, biquatExp_unit_mul_complex (biquatUnitVec_sq hω hq) ω]

/-- Eq. (36) (`|q̲| = 0` branch): when `q₁² + q₂² + q₃² = 0`, `exp(q) = exp(q₀) * (1 + q̲)`. -/
theorem biquatExp_of_vecSq_eq_zero {q : ℍ[ℂ]} (hq : biquatVecSq q = 0) :
    biquatExp q = ((Complex.exp q.re : ℂ) : ℍ[ℂ]) * (1 + biquatVec q) := by
  have hv2 : biquatVec q ^ 2 = 0 := by rw [biquatVec_sq, hq, neg_zero, Quaternion.coe_zero]
  have hexp_vec : biquatExp (biquatVec q) = 1 + biquatVec q := by
    rw [biquatExp_def (biquatVec q), tsum_eq_sum (s := {0, 1})]
    · simp
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hn2 : 2 ≤ n := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
      rw [add_comm 2 k, pow_add, hv2, mul_zero, smul_zero]
  calc
    biquatExp q = biquatExp ((q.re : ℍ[ℂ]) + biquatVec q) := by
          congr 1; exact eq_re_add_biquatVec q
    _ = biquatExp (q.re : ℍ[ℂ]) * biquatExp (biquatVec q) :=
          biquatExp_add_of_commute (commute_coe_complex q.re (biquatVec q))
    _ = ((Complex.exp q.re : ℂ) : ℍ[ℂ]) * (1 + biquatVec q) := by
          rw [biquatExp_coe_complex, hexp_vec]

/-- Eq. (34) (`|q̲| ≠ 0` branch): for `q₁² + q₂² + q₃² = ω²` (`ω ≠ 0`), `u = ω⁻¹ • q̲`, and
`n : ℕ`, `cos(q n) = (1 / 2) • (exp(u q) ^ n + exp(-u q) ^ n)`. -/
theorem biquatCos_mul_nat_of_vecSq_eq {ω : ℂ} (hω : ω ≠ 0) {q : ℍ[ℂ]}
    (hq : biquatVecSq q = ω ^ 2) (n : ℕ) :
    biquatCos ((n : ℍ[ℂ]) * q) =
      ((2 : ℂ)⁻¹) • (biquatExp (biquatUnitVec ω q * q) ^ n +
        biquatExp (-(biquatUnitVec ω q * q)) ^ n) := by
  have hu := biquatUnitVec_sq hω hq
  have hcomm_n : Commute (biquatUnitVec ω q) ((n : ℍ[ℂ]) * q) :=
    (Nat.cast_commute n (biquatUnitVec ω q)).symm.mul_right commute_biquatUnitVec
  rw [biquatCos_eq_half_add_biquatExp hcomm_n hu,
    show biquatUnitVec ω q * ((n : ℍ[ℂ]) * q) = n • (biquatUnitVec ω q * q) by
      rw [← mul_assoc, (Nat.cast_commute n (biquatUnitVec ω q)).symm.eq, mul_assoc, nsmul_eq_mul],
    show -(n • (biquatUnitVec ω q * q)) = n • (-(biquatUnitVec ω q * q)) by rw [smul_neg],
    biquatExp_nsmul, biquatExp_nsmul]

/-- Eq. (35) (`|q̲| ≠ 0` branch): for `q₁² + q₂² + q₃² = ω²` (`ω ≠ 0`), `u = ω⁻¹ • q̲`, and
`n : ℕ`, `sin(q n) = -(1 / 2) u * (exp(u q) ^ n - exp(-u q) ^ n)`. -/
theorem biquatSin_mul_nat_of_vecSq_eq {ω : ℂ} (hω : ω ≠ 0) {q : ℍ[ℂ]}
    (hq : biquatVecSq q = ω ^ 2) (n : ℕ) :
    biquatSin ((n : ℍ[ℂ]) * q) =
      ((-(2 : ℂ)⁻¹) • biquatUnitVec ω q) *
        (biquatExp (biquatUnitVec ω q * q) ^ n - biquatExp (-(biquatUnitVec ω q * q)) ^ n) := by
  have hu := biquatUnitVec_sq hω hq
  have hcomm_n : Commute (biquatUnitVec ω q) ((n : ℍ[ℂ]) * q) :=
    (Nat.cast_commute n (biquatUnitVec ω q)).symm.mul_right commute_biquatUnitVec
  rw [biquatSin_eq_neg_half_mul_sub_biquatExp hcomm_n hu,
    show biquatUnitVec ω q * ((n : ℍ[ℂ]) * q) = n • (biquatUnitVec ω q * q) by
      rw [← mul_assoc, (Nat.cast_commute n (biquatUnitVec ω q)).symm.eq, mul_assoc, nsmul_eq_mul],
    show -(n • (biquatUnitVec ω q * q)) = n • (-(biquatUnitVec ω q * q)) by rw [smul_neg],
    biquatExp_nsmul, biquatExp_nsmul]

private theorem pow_add_of_sq_zero {a b : ℍ[ℂ]} (hcomm : Commute a b) (hb : b ^ 2 = 0) :
    ∀ m : ℕ, (a + b) ^ m = a ^ m + (m : ℍ[ℂ]) * a ^ (m - 1) * b
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_add_of_sq_zero hcomm hb m]
    rcases m with _ | m
    · simp
    · have hb2 : b * b = 0 := by rwa [sq] at hb
      have h1 : ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m * b * a = ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ (m + 1) * b := by
        calc
          ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m * b * a
              = ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m * (b * a) := by simp only [mul_assoc]
          _ = ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m * (a * b) := by rw [hcomm.symm.eq]
          _ = ((m + 1 : ℕ) : ℍ[ℂ]) * (a ^ m * a) * b := by simp only [mul_assoc]
          _ = ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ (m + 1) * b := by rw [← pow_succ]
      have h2 : ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m * b * b = 0 := by
        rw [mul_assoc (((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m), hb2, mul_zero]
      calc
        (a ^ (m + 1) + ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m * b) * (a + b)
            = (a ^ (m + 1) * a + a ^ (m + 1) * b) +
                (((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m * b * a +
                  ((m + 1 : ℕ) : ℍ[ℂ]) * a ^ m * b * b) := by
              rw [add_mul, mul_add, mul_add]
        _ = a ^ (m + 2) + ((m + 2 : ℕ) : ℍ[ℂ]) * a ^ (m + 1) * b := by
              rw [← pow_succ, h1, h2, add_zero, add_assoc]
              nth_rw 1 [← one_mul (a ^ (m + 1))]
              rw [← add_mul, ← add_mul]
              congr 2
              push_cast
              noncomm_ring

private theorem biquatCos_add_of_sq_zero {a b : ℍ[ℂ]} (hcomm : Commute a b) (hb : b ^ 2 = 0) :
    biquatCos (a + b) = biquatCos a - biquatSin a * b := by
  have hsum_ab := summable_biquatCos_terms (a + b)
  have hsum_a := summable_biquatCos_terms a
  have hsplit_ab := hsum_ab.sum_add_tsum_nat_add 1
  have hsplit_a := hsum_a.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one,
    one_smul] at hsplit_ab hsplit_a
  rw [biquatCos, biquatCos, ← hsplit_ab, ← hsplit_a, add_sub_assoc]
  congr 1
  rw [biquatSin, ← ((summable_biquatSin_terms a).hasSum.mul_right b).tsum_eq]
  have hshift_ab :
      Summable fun k : ℕ ↦
        ((((-1 : ℂ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℂ)) : ℂ)) • (a + b) ^ (2 * (k + 1)) :=
    (_root_.summable_nat_add_iff
      (f := fun k : ℕ ↦ ((((-1 : ℂ) ^ k / ((2 * k).factorial : ℂ)) : ℂ)) • (a + b) ^ (2 * k))
      1).mpr hsum_ab
  have hshift_a :
      Summable fun k : ℕ ↦
        ((((-1 : ℂ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℂ)) : ℂ)) • a ^ (2 * (k + 1)) :=
    (_root_.summable_nat_add_iff
      (f := fun k : ℕ ↦ ((((-1 : ℂ) ^ k / ((2 * k).factorial : ℂ)) : ℂ)) • a ^ (2 * k)) 1).mpr
      hsum_a
  rw [← hshift_a.tsum_sub ((summable_biquatSin_terms a).mul_right b)]
  refine tsum_congr fun k ↦ ?_
  rw [pow_add_of_sq_zero hcomm hb (2 * (k + 1)), smul_add]
  have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h2k]
  have hcoeff :
      ((((-1 : ℂ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℂ)) : ℂ)) •
          (((2 * (k + 1) : ℕ) : ℍ[ℂ]) * a ^ (2 * k + 1) * b) =
        -(((((-1 : ℂ) ^ k / ((2 * k + 1).factorial : ℂ)) : ℂ)) • a ^ (2 * k + 1) * b) := by
    rw [← Quaternion.coe_natCast, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc (((2 * (k + 1) : ℕ) : ℂ)), smul_smul, ← smul_mul_assoc, ← neg_mul,
      ← neg_smul]
    congr 1
    have hfac : ((2 * (k + 1)).factorial : ℂ) =
        ((2 * (k + 1) : ℕ) : ℂ) * ((2 * k + 1).factorial : ℂ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((2 * (k + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac, pow_succ', neg_one_mul, neg_div]
    field_simp [hne]
  rw [hcoeff, ← sub_eq_add_neg]

private theorem biquatSin_add_of_sq_zero {a b : ℍ[ℂ]} (hcomm : Commute a b) (hb : b ^ 2 = 0) :
    biquatSin (a + b) = biquatSin a + biquatCos a * b := by
  rw [biquatSin, biquatSin, biquatCos, ← ((summable_biquatCos_terms a).hasSum.mul_right b).tsum_eq]
  rw [← (summable_biquatSin_terms a).tsum_add ((summable_biquatCos_terms a).mul_right b)]
  refine tsum_congr fun k ↦ ?_
  rw [pow_add_of_sq_zero hcomm hb (2 * k + 1), smul_add, Nat.add_sub_cancel]
  congr 1
  rw [← Quaternion.coe_natCast, Quaternion.coe_mul_eq_smul,
    smul_mul_assoc (((2 * k + 1 : ℕ) : ℂ)), smul_smul, ← smul_mul_assoc]
  congr 1
  have hfac : ((2 * k + 1).factorial : ℂ) =
      ((2 * k + 1 : ℕ) : ℂ) * ((2 * k).factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac]
  field_simp [hne]

/-- Eq. (34) (`|q̲| = 0` branch): when `q₁² + q₂² + q₃² = 0`,
`cos(q n) = cos(q₀ n) - (q̲ n) sin(q₀ n)`. -/
theorem biquatCos_mul_nat_of_vecSq_eq_zero {q : ℍ[ℂ]} (hq : biquatVecSq q = 0) (n : ℕ) :
    biquatCos ((n : ℍ[ℂ]) * q) =
      ((Complex.cos ((n : ℂ) * q.re) : ℂ) : ℍ[ℂ]) -
        ((n : ℍ[ℂ]) * biquatVec q) * ((Complex.sin ((n : ℂ) * q.re) : ℂ) : ℍ[ℂ]) := by
  have hv2 : ((n : ℍ[ℂ]) * biquatVec q) ^ 2 = 0 := by
    rw [(Nat.cast_commute n (biquatVec q)).mul_pow, biquatVec_sq, hq, neg_zero,
      Quaternion.coe_zero, mul_zero]
  have hsplit : (n : ℍ[ℂ]) * q = (((n : ℂ) * q.re : ℂ) : ℍ[ℂ]) + (n : ℍ[ℂ]) * biquatVec q := by
    nth_rw 1 [eq_re_add_biquatVec q]
    rw [mul_add, ← Quaternion.coe_natCast, ← Quaternion.coe_mul]
  rw [hsplit, biquatCos_add_of_sq_zero (commute_coe_complex _ _) hv2, biquatCos_coe_complex,
    biquatSin_coe_complex, (commute_coe_complex _ _).eq]

/-- Eq. (35) (`|q̲| = 0` branch): when `q₁² + q₂² + q₃² = 0`,
`sin(q n) = sin(q₀ n) + (q̲ n) cos(q₀ n)`. -/
theorem biquatSin_mul_nat_of_vecSq_eq_zero {q : ℍ[ℂ]} (hq : biquatVecSq q = 0) (n : ℕ) :
    biquatSin ((n : ℍ[ℂ]) * q) =
      ((Complex.sin ((n : ℂ) * q.re) : ℂ) : ℍ[ℂ]) +
        ((n : ℍ[ℂ]) * biquatVec q) * ((Complex.cos ((n : ℂ) * q.re) : ℂ) : ℍ[ℂ]) := by
  have hv2 : ((n : ℍ[ℂ]) * biquatVec q) ^ 2 = 0 := by
    rw [(Nat.cast_commute n (biquatVec q)).mul_pow, biquatVec_sq, hq, neg_zero,
      Quaternion.coe_zero, mul_zero]
  have hsplit : (n : ℍ[ℂ]) * q = (((n : ℂ) * q.re : ℂ) : ℍ[ℂ]) + (n : ℍ[ℂ]) * biquatVec q := by
    nth_rw 1 [eq_re_add_biquatVec q]
    rw [mul_add, ← Quaternion.coe_natCast, ← Quaternion.coe_mul]
  rw [hsplit, biquatSin_add_of_sq_zero (commute_coe_complex _ _) hv2, biquatSin_coe_complex,
    biquatCos_coe_complex, (commute_coe_complex _ _).eq]

/-! ### 4. Z Transforms of `cos(q n)` and `sin(q n)` (Eqs. (37)–(38) & Table 2 Rows 6–7) -/

/-- Eq. (37) / Table 2 Row 6 (`|q̲| ≠ 0` branch): when `q₁² + q₂² + q₃² = ω²` (`ω ≠ 0`),
`u = ω⁻¹ • q̲`, `IsUnit x`, `Commute q x`, `Commute u x`, and both `exp(± u q) * x⁻¹` have
norm `< 1`,
`𝒳[cos(q n)](x) = (1 / 2) • ((1 - exp(u q) x⁻¹)⁻¹ + (1 - exp(-u q) x⁻¹)⁻¹)`. -/
theorem example3_2_cos_zTransform_of_vecSq_eq {ω : ℂ} (hω : ω ≠ 0) {q x : ℍ[ℂ]}
    (hq : biquatVecSq q = ω ^ 2) (hx : IsUnit x) (hcomm : Commute q x)
    (hu_comm : Commute (biquatUnitVec ω q) x)
    (hroc_pos : ‖biquatExp (biquatUnitVec ω q * q) * biquatInv x‖ < 1)
    (hroc_neg : ‖biquatExp (-(biquatUnitVec ω q * q)) * biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q)) x ∧
      biquatZTransform (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q)) x =
        ((2 : ℂ)⁻¹) •
          (biquatInv (1 - biquatExp (biquatUnitVec ω q * q) * biquatInv x) +
            biquatInv (1 - biquatExp (-(biquatUnitVec ω q * q)) * biquatInv x)) := by
  let p₁ := biquatExp (biquatUnitVec ω q * q)
  let p₂ := biquatExp (-(biquatUnitVec ω q * q))
  have hp₁ : Commute p₁ x := commute_biquatExp_left (hu_comm.mul_left hcomm)
  have hp₂ : Commute p₂ x := commute_biquatExp_left (hu_comm.mul_left hcomm).neg_left
  obtain ⟨hc₁, hz₁⟩ := biquatZTransform_geom_comm hx hp₁ hroc_pos
  obtain ⟨hc₂, hz₂⟩ := biquatZTransform_geom_comm hx hp₂ hroc_neg
  have hfn :
      (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q)) =
        fun n : ℕ ↦ (((2 : ℂ)⁻¹ : ℂ) : ℍ[ℂ]) * (p₁ ^ n + p₂ ^ n) := by
    funext n
    rw [biquatCos_mul_nat_of_vecSq_eq hω hq n, Quaternion.coe_mul_eq_smul]
  rw [hfn]
  obtain ⟨hc, hz⟩ := biquatZTransform_mul_left (((2 : ℂ)⁻¹ : ℂ) : ℍ[ℂ])
    (biquatZTransform_add hc₁ hc₂).1
  refine ⟨hc, ?_⟩
  rw [hz, (biquatZTransform_add hc₁ hc₂).2, hz₁, hz₂, Quaternion.coe_mul_eq_smul]

/-- Complex-`x` specialization of Eq. (37) / Table 2 Row 6 (`|q̲| ≠ 0` branch): for `x : ℂ`
strictly outside the disks of both `exp(u q)` and `exp(-u q)`. -/
theorem example3_2_cos_zTransform_complex {ω : ℂ} (hω : ω ≠ 0) {q : ℍ[ℂ]}
    (hq : biquatVecSq q = ω ^ 2) {x : ℂ}
    (hx_pos : ‖biquatExp (biquatUnitVec ω q * q)‖ < ‖x‖)
    (hx_neg : ‖biquatExp (-(biquatUnitVec ω q * q))‖ < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q)) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q)) (x : ℍ[ℂ]) =
        ((2 : ℂ)⁻¹) •
          (biquatInv (1 - biquatExp (biquatUnitVec ω q * q) * biquatInv (x : ℍ[ℂ])) +
            biquatInv (1 - biquatExp (-(biquatUnitVec ω q * q)) * biquatInv (x : ℍ[ℂ]))) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hx_pos)
  have hu : IsUnit (x : ℍ[ℂ]) := by
    rw [Quaternion.isUnit_iff_normSq_ne_zero, Quaternion.normSq_coe]; exact pow_ne_zero 2 hx0
  have hroc1 : ‖biquatExp (biquatUnitVec ω q * q) * biquatInv (x : ℍ[ℂ])‖ < 1 := by
    rw [biquatInv_coe_complex, Quaternion.mul_coe_eq_smul, norm_smul, norm_inv,
      inv_mul_lt_iff₀ (norm_pos_iff.mpr hx0), mul_one]
    exact hx_pos
  have hroc2 : ‖biquatExp (-(biquatUnitVec ω q * q)) * biquatInv (x : ℍ[ℂ])‖ < 1 := by
    rw [biquatInv_coe_complex, Quaternion.mul_coe_eq_smul, norm_smul, norm_inv,
      inv_mul_lt_iff₀ (norm_pos_iff.mpr hx0), mul_one]
    exact hx_neg
  exact example3_2_cos_zTransform_of_vecSq_eq hω hq hu
    (commute_coe_complex x q).symm (commute_coe_complex x (biquatUnitVec ω q)).symm hroc1 hroc2

/-- Eq. (38) / Table 2 Row 7 (`|q̲| ≠ 0` branch): when `q₁² + q₂² + q₃² = ω²` (`ω ≠ 0`),
`u = ω⁻¹ • q̲`, `IsUnit x`, `Commute q x`, `Commute u x`, and both `exp(± u q) * x⁻¹` have
norm `< 1`,
`𝒳[sin(q n)](x) = - (1 / 2) u * ((1 - exp(u q) x⁻¹)⁻¹ - (1 - exp(-u q) x⁻¹)⁻¹)`. -/
theorem example3_2_sin_zTransform_of_vecSq_eq {ω : ℂ} (hω : ω ≠ 0) {q x : ℍ[ℂ]}
    (hq : biquatVecSq q = ω ^ 2) (hx : IsUnit x) (hcomm : Commute q x)
    (hu_comm : Commute (biquatUnitVec ω q) x)
    (hroc_pos : ‖biquatExp (biquatUnitVec ω q * q) * biquatInv x‖ < 1)
    (hroc_neg : ‖biquatExp (-(biquatUnitVec ω q * q)) * biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) x ∧
      biquatZTransform (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) x =
        ((-(2 : ℂ)⁻¹) • biquatUnitVec ω q) *
          (biquatInv (1 - biquatExp (biquatUnitVec ω q * q) * biquatInv x) -
            biquatInv (1 - biquatExp (-(biquatUnitVec ω q * q)) * biquatInv x)) := by
  let p₁ := biquatExp (biquatUnitVec ω q * q)
  let p₂ := biquatExp (-(biquatUnitVec ω q * q))
  have hp₁ : Commute p₁ x := commute_biquatExp_left (hu_comm.mul_left hcomm)
  have hp₂ : Commute p₂ x := commute_biquatExp_left (hu_comm.mul_left hcomm).neg_left
  obtain ⟨hc₁, hz₁⟩ := biquatZTransform_geom_comm hx hp₁ hroc_pos
  obtain ⟨hc₂, hz₂⟩ := biquatZTransform_geom_comm hx hp₂ hroc_neg
  have hfn :
      (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) =
        fun n : ℕ ↦ ((-(2 : ℂ)⁻¹) • biquatUnitVec ω q) * (p₁ ^ n - p₂ ^ n) := by
    funext n
    exact biquatSin_mul_nat_of_vecSq_eq hω hq n
  rw [hfn]
  obtain ⟨hc, hz⟩ := biquatZTransform_mul_left ((-(2 : ℂ)⁻¹) • biquatUnitVec ω q)
    (biquatZTransform_sub hc₁ hc₂).1
  refine ⟨hc, ?_⟩
  rw [hz, (biquatZTransform_sub hc₁ hc₂).2, hz₁, hz₂]

/-- Complex-`x` specialization of Eq. (38) / Table 2 Row 7 (`|q̲| ≠ 0` branch): for `x : ℂ`
strictly outside the disks of both `exp(u q)` and `exp(-u q)`. -/
theorem example3_2_sin_zTransform_complex {ω : ℂ} (hω : ω ≠ 0) {q : ℍ[ℂ]}
    (hq : biquatVecSq q = ω ^ 2) {x : ℂ}
    (hx_pos : ‖biquatExp (biquatUnitVec ω q * q)‖ < ‖x‖)
    (hx_neg : ‖biquatExp (-(biquatUnitVec ω q * q))‖ < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) (x : ℍ[ℂ]) =
        ((-(2 : ℂ)⁻¹) • biquatUnitVec ω q) *
          (biquatInv (1 - biquatExp (biquatUnitVec ω q * q) * biquatInv (x : ℍ[ℂ])) -
            biquatInv (1 - biquatExp (-(biquatUnitVec ω q * q)) * biquatInv (x : ℍ[ℂ]))) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hx_pos)
  have hu : IsUnit (x : ℍ[ℂ]) := by
    rw [Quaternion.isUnit_iff_normSq_ne_zero, Quaternion.normSq_coe]; exact pow_ne_zero 2 hx0
  have hroc1 : ‖biquatExp (biquatUnitVec ω q * q) * biquatInv (x : ℍ[ℂ])‖ < 1 := by
    rw [biquatInv_coe_complex, Quaternion.mul_coe_eq_smul, norm_smul, norm_inv,
      inv_mul_lt_iff₀ (norm_pos_iff.mpr hx0), mul_one]
    exact hx_pos
  have hroc2 : ‖biquatExp (-(biquatUnitVec ω q * q)) * biquatInv (x : ℍ[ℂ])‖ < 1 := by
    rw [biquatInv_coe_complex, Quaternion.mul_coe_eq_smul, norm_smul, norm_inv,
      inv_mul_lt_iff₀ (norm_pos_iff.mpr hx0), mul_one]
    exact hx_neg
  exact example3_2_sin_zTransform_of_vecSq_eq hω hq hu
    (commute_coe_complex x q).symm (commute_coe_complex x (biquatUnitVec ω q)).symm hroc1 hroc2

/-- Classical trigonometric Z transform (`q̲ = 0` specialization of Eq. (37)): for `q₀, x : ℂ`
with `‖Complex.exp (Complex.I * q₀)‖ < ‖x‖` and `‖Complex.exp (-(Complex.I * q₀))‖ < ‖x‖`,
`𝒳[cos(q₀ n)](x) = (x² - x cos q₀) / (x² - 2 x cos q₀ + 1)`. -/
theorem example3_2_cos_zTransform_coe_complex (q₀ : ℂ) {x : ℂ}
    (hx_pos : ‖Complex.exp (Complex.I * q₀)‖ < ‖x‖)
    (hx_neg : ‖Complex.exp (-(Complex.I * q₀))‖ < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * (q₀ : ℍ[ℂ]))) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * (q₀ : ℍ[ℂ]))) (x : ℍ[ℂ]) =
        ((((x ^ 2 - x * Complex.cos q₀) *
          (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ : ℂ)) : ℍ[ℂ]) := by
  let e₁ := Complex.exp (Complex.I * q₀)
  let e₂ := Complex.exp (-(Complex.I * q₀))
  obtain ⟨hc₁, hz₁⟩ := biquatZTransform_classical_geom e₁ hx_pos
  obtain ⟨hc₂, hz₂⟩ := biquatZTransform_classical_geom e₂ hx_neg
  have hfn :
      (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * (q₀ : ℍ[ℂ]))) =
        fun n : ℕ ↦ (((2 : ℂ)⁻¹ : ℂ) : ℍ[ℂ]) * (((e₁ ^ n : ℂ) : ℍ[ℂ]) + ((e₂ ^ n : ℂ) : ℍ[ℂ])) := by
    funext n
    rw [← Quaternion.coe_natCast, ← Quaternion.coe_mul, biquatCos_coe_complex,
      ← Quaternion.coe_add, ← Quaternion.coe_mul]
    congr 1
    rw [Complex.cos, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h1 : (n : ℂ) * q₀ * Complex.I = (n : ℂ) * (Complex.I * q₀) := by ring
    have h2 : -((n : ℂ) * q₀) * Complex.I = (n : ℂ) * (-(Complex.I * q₀)) := by ring
    rw [h1, h2]
    ring
  rw [hfn]
  obtain ⟨hc, hz⟩ := biquatZTransform_mul_left (((2 : ℂ)⁻¹ : ℂ) : ℍ[ℂ])
    (biquatZTransform_add hc₁ hc₂).1
  refine ⟨hc, ?_⟩
  rw [hz, (biquatZTransform_add hc₁ hc₂).2, hz₁, hz₂, ← Quaternion.coe_add, ← Quaternion.coe_mul]
  congr 1
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hx_pos)
  have hne1 : 1 - e₁ * x⁻¹ ≠ 0 := by
    intro h0
    have heq : e₁ * x⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖e₁‖ = ‖x‖ := by
      have := congrArg norm heq
      rw [norm_mul, norm_inv, norm_one, mul_inv_eq_one₀ (norm_ne_zero_iff.mpr hx0)] at this
      exact this
    linarith
  have hne2 : 1 - e₂ * x⁻¹ ≠ 0 := by
    intro h0
    have heq : e₂ * x⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖e₂‖ = ‖x‖ := by
      have := congrArg norm heq
      rw [norm_mul, norm_inv, norm_one, mul_inv_eq_one₀ (norm_ne_zero_iff.mpr hx0)] at this
      exact this
    linarith
  have he_sum : e₁ + e₂ = 2 * Complex.cos q₀ := by
    dsimp only [e₁, e₂]
    rw [Complex.cos]
    have h1 : q₀ * Complex.I = Complex.I * q₀ := mul_comm _ _
    have h2 : -q₀ * Complex.I = -(Complex.I * q₀) := by ring
    rw [h1, h2]
    ring
  have he_prod : e₁ * e₂ = 1 := by
    dsimp only [e₁, e₂]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsum_d : (1 - e₁ * x⁻¹) + (1 - e₂ * x⁻¹) = 2 * x⁻¹ * (x - Complex.cos q₀) := by
    calc
      (1 - e₁ * x⁻¹) + (1 - e₂ * x⁻¹) = 2 - (e₁ + e₂) * x⁻¹ := by ring
      _ = 2 - (2 * Complex.cos q₀) * x⁻¹ := by rw [he_sum]
      _ = 2 * (x * x⁻¹) - (2 * Complex.cos q₀) * x⁻¹ := by rw [mul_inv_cancel₀ hx0]; ring
      _ = 2 * x⁻¹ * (x - Complex.cos q₀) := by ring
  have hprod_d :
      (1 - e₁ * x⁻¹) * (1 - e₂ * x⁻¹) = x⁻¹ ^ 2 * (x ^ 2 - 2 * x * Complex.cos q₀ + 1) := by
    calc
      (1 - e₁ * x⁻¹) * (1 - e₂ * x⁻¹)
          = 1 - (e₁ + e₂) * x⁻¹ + (e₁ * e₂) * x⁻¹ ^ 2 := by ring
      _ = (x * x⁻¹) ^ 2 - (2 * Complex.cos q₀) * (x * x⁻¹) * x⁻¹ + 1 * x⁻¹ ^ 2 := by
            rw [he_sum, he_prod, mul_inv_cancel₀ hx0]; ring
      _ = x⁻¹ ^ 2 * (x ^ 2 - 2 * x * Complex.cos q₀ + 1) := by ring
  rw [inv_add_inv' hne1 hne2, hsum_d,
    show (1 - e₁ * x⁻¹)⁻¹ * (2 * x⁻¹ * (x - Complex.cos q₀)) * (1 - e₂ * x⁻¹)⁻¹ =
        (2 * x⁻¹ * (x - Complex.cos q₀)) * ((1 - e₁ * x⁻¹) * (1 - e₂ * x⁻¹))⁻¹ by
      rw [mul_inv_rev]; ring,
    hprod_d, mul_inv_rev, inv_pow, inv_inv]
  have hinv_x2 : x⁻¹ * x ^ 2 = x := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  calc
    2⁻¹ * (2 * x⁻¹ * (x - Complex.cos q₀) *
        ((x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ * x ^ 2))
        = (2⁻¹ * 2) * (x⁻¹ * x ^ 2) * (x - Complex.cos q₀) *
            (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ := by ring
    _ = 1 * x * (x - Complex.cos q₀) * (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ := by
          rw [inv_mul_cancel₀ two_ne_zero, hinv_x2]
    _ = (x ^ 2 - x * Complex.cos q₀) * (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ := by ring

/-- Classical trigonometric Z transform (`q̲ = 0` specialization of Eq. (38)): for `q₀, x : ℂ`
with `‖Complex.exp (Complex.I * q₀)‖ < ‖x‖` and `‖Complex.exp (-(Complex.I * q₀))‖ < ‖x‖`,
`𝒳[sin(q₀ n)](x) = (x sin q₀) / (x² - 2 x cos q₀ + 1)`. -/
theorem example3_2_sin_zTransform_coe_complex (q₀ : ℂ) {x : ℂ}
    (hx_pos : ‖Complex.exp (Complex.I * q₀)‖ < ‖x‖)
    (hx_neg : ‖Complex.exp (-(Complex.I * q₀))‖ < ‖x‖) :
    BiquatZConvergesAt (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * (q₀ : ℍ[ℂ]))) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * (q₀ : ℍ[ℂ]))) (x : ℍ[ℂ]) =
        ((((x * Complex.sin q₀) *
          (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ : ℂ)) : ℍ[ℂ]) := by
  let e₁ := Complex.exp (Complex.I * q₀)
  let e₂ := Complex.exp (-(Complex.I * q₀))
  obtain ⟨hc₁, hz₁⟩ := biquatZTransform_classical_geom e₁ hx_pos
  obtain ⟨hc₂, hz₂⟩ := biquatZTransform_classical_geom e₂ hx_neg
  have hfn :
      (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * (q₀ : ℍ[ℂ]))) =
        fun n : ℕ ↦ (((-(2 : ℂ)⁻¹ * Complex.I) : ℂ) : ℍ[ℂ]) *
          (((e₁ ^ n : ℂ) : ℍ[ℂ]) - ((e₂ ^ n : ℂ) : ℍ[ℂ])) := by
    funext n
    rw [← Quaternion.coe_natCast, ← Quaternion.coe_mul, biquatSin_coe_complex,
      ← Quaternion.coe_sub, ← Quaternion.coe_mul]
    congr 1
    rw [Complex.sin, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h1 : (n : ℂ) * q₀ * Complex.I = (n : ℂ) * (Complex.I * q₀) := by ring
    have h2 : -((n : ℂ) * q₀) * Complex.I = (n : ℂ) * (-(Complex.I * q₀)) := by ring
    rw [h1, h2, div_eq_mul_inv]
    ring
  rw [hfn]
  obtain ⟨hc, hz⟩ := biquatZTransform_mul_left (((-(2 : ℂ)⁻¹ * Complex.I) : ℂ) : ℍ[ℂ])
    (biquatZTransform_sub hc₁ hc₂).1
  refine ⟨hc, ?_⟩
  rw [hz, (biquatZTransform_sub hc₁ hc₂).2, hz₁, hz₂, ← Quaternion.coe_sub, ← Quaternion.coe_mul]
  congr 1
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hx_pos)
  have hne1 : 1 - e₁ * x⁻¹ ≠ 0 := by
    intro h0
    have heq : e₁ * x⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖e₁‖ = ‖x‖ := by
      have := congrArg norm heq
      rw [norm_mul, norm_inv, norm_one, mul_inv_eq_one₀ (norm_ne_zero_iff.mpr hx0)] at this
      exact this
    linarith
  have hne2 : 1 - e₂ * x⁻¹ ≠ 0 := by
    intro h0
    have heq : e₂ * x⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖e₂‖ = ‖x‖ := by
      have := congrArg norm heq
      rw [norm_mul, norm_inv, norm_one, mul_inv_eq_one₀ (norm_ne_zero_iff.mpr hx0)] at this
      exact this
    linarith
  have he_sum : e₁ + e₂ = 2 * Complex.cos q₀ := by
    dsimp only [e₁, e₂]
    rw [Complex.cos]
    have h1 : q₀ * Complex.I = Complex.I * q₀ := mul_comm _ _
    have h2 : -q₀ * Complex.I = -(Complex.I * q₀) := by ring
    rw [h1, h2]
    ring
  have he_diff : (e₁ - e₂) * Complex.I = -(2 * Complex.sin q₀) := by
    dsimp only [e₁, e₂]
    rw [Complex.sin]
    have h1 : q₀ * Complex.I = Complex.I * q₀ := mul_comm _ _
    have h2 : -q₀ * Complex.I = -(Complex.I * q₀) := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    ring
  have he_prod : e₁ * e₂ = 1 := by
    dsimp only [e₁, e₂]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hdiff_d : (1 - e₂ * x⁻¹) - (1 - e₁ * x⁻¹) = (e₁ - e₂) * x⁻¹ := by ring
  have hprod_d :
      (1 - e₁ * x⁻¹) * (1 - e₂ * x⁻¹) = x⁻¹ ^ 2 * (x ^ 2 - 2 * x * Complex.cos q₀ + 1) := by
    calc
      (1 - e₁ * x⁻¹) * (1 - e₂ * x⁻¹)
          = 1 - (e₁ + e₂) * x⁻¹ + (e₁ * e₂) * x⁻¹ ^ 2 := by ring
      _ = (x * x⁻¹) ^ 2 - (2 * Complex.cos q₀) * (x * x⁻¹) * x⁻¹ + 1 * x⁻¹ ^ 2 := by
            rw [he_sum, he_prod, mul_inv_cancel₀ hx0]; ring
      _ = x⁻¹ ^ 2 * (x ^ 2 - 2 * x * Complex.cos q₀ + 1) := by ring
  rw [inv_sub_inv' hne1 hne2, hdiff_d,
    show (1 - e₁ * x⁻¹)⁻¹ * ((e₁ - e₂) * x⁻¹) * (1 - e₂ * x⁻¹)⁻¹ =
        ((e₁ - e₂) * x⁻¹) * ((1 - e₁ * x⁻¹) * (1 - e₂ * x⁻¹))⁻¹ by
      rw [mul_inv_rev]; ring,
    hprod_d, mul_inv_rev, inv_pow, inv_inv]
  have hinv_x2 : x⁻¹ * x ^ 2 = x := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  calc
    (-2⁻¹ * Complex.I) * ((e₁ - e₂) * x⁻¹ *
        ((x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ * x ^ 2))
        = (-2⁻¹) * ((e₁ - e₂) * Complex.I) * (x⁻¹ * x ^ 2) *
            (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ := by ring
    _ = (-2⁻¹) * (-(2 * Complex.sin q₀)) * x *
          (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ := by
          rw [he_diff, hinv_x2]
    _ = (2⁻¹ * 2) * x * Complex.sin q₀ * (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ := by ring
    _ = (x * Complex.sin q₀) * (x ^ 2 - 2 * x * Complex.cos q₀ + 1)⁻¹ := by
          rw [inv_mul_cancel₀ two_ne_zero, one_mul]

end Papers.arxiv_2108_02975
