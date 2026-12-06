module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshan Bi, Zhen-Feng Cai, Kit Ian Kou,
   "Biquaternion Z Transform", arXiv:2108.02975, https://arxiv.org/abs/2108.02975. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_02975.TrigExponential

/-!
# Null-Vector Trigonometric Z Transforms and Example 3.2 Errata Counterexamples

This module completes Section 3, Example 3.2 (Eqs. (37)–(38), lines 599 and 611; Table 2 rows
6–7, lines 744–748) of Wenshan Bi, Zhen-Feng Cai, and Kit Ian Kou, *Biquaternion Z Transform*
(`arXiv:2108.02975v1`, `elsarticle-Z-0130.tex`) in the isotropic/null-vector regime
`|q̲| = 0` (`q₁² + q₂² + q₃² = 0`), and provides formal counterexamples for the two Example 3.2
errata in the source preprint.

## Main declarations

* `Papers.arxiv_2108_02975.example3_2_cos_zTransform_of_vecSq_eq_zero`: Eq. (37) / Table 2
  Row 6 (`|q̲| = 0` branch), proving `𝒳[cos(q n)](x) = (x² - x cos q) * (x² - 2 x cos q + 1)⁻¹`
  for every isotropic biquaternion `q` (`q₁² + q₂² + q₃² = 0`) and unit `x` commuting with `q` in
  the ROC `‖exp(± i q₀)‖ * ‖x⁻¹‖ < 1`.
* `Papers.arxiv_2108_02975.example3_2_sin_zTransform_of_vecSq_eq_zero`: Eq. (38) / Table 2
  Row 7 (`|q̲| = 0` branch), proving `𝒳[sin(q n)](x) = (x sin q) * (x² - 2 x cos q + 1)⁻¹`
  in the same isotropic regime.
* `Papers.arxiv_2108_02975.example3_2_roc_counterexample`: counterexample to the one-sided ROC
  condition `‖x‖ > ‖p‖` on line 635 of `arXiv:2108.02975v1`.
* `Papers.arxiv_2108_02975.example3_2_null_vector_non_classical`: counterexample to the claim on
  line 617 of `arXiv:2108.02975v1` that `|q̲| = 0` reduces to the classical complex Z transform.

## Source correspondence

* Section 3, Example 3.2, Eqs. (37)–(38) (lines 599, 611) and Table 2 rows 6–7 (lines 744–748):
  `example3_2_cos_zTransform_of_vecSq_eq_zero`, `example3_2_sin_zTransform_of_vecSq_eq_zero`.
* Section 3, Example 3.2, line 635 (`‖x‖ > ‖p‖`) and line 617 (`|q̲| = 0` classical claim):
  `example3_2_roc_counterexample`, `example3_2_null_vector_non_classical`.

## Formalization Notes

* Section 3, Example 3.2, line 635 in `arXiv:2108.02975v1`: the proof states only the one-sided
  condition `‖x‖ > ‖p‖` with `p = exp((q̲ / |q̲|) q)`, omitting the companion bound
  `‖x‖ > ‖exp(-(q̲ / |q̲|) q)‖`. For `q = i` (`ω = 1`) and `x = 1 : ℂ`,
  `‖exp(i · i)‖ = e⁻¹ < 1 = ‖x‖`, yet `‖exp(-i · i)‖ = e > 1` and `𝒳[cos(i n)](1)` diverges
  (`example3_2_roc_counterexample`).
* Section 3, Example 3.2, line 617 in `arXiv:2108.02975v1`: the proof asserts that `|q̲| = 0`
  reduces to the classical complex Z transform, which holds only when `q̲ = 0`; for the nonzero
  null vector `q = i + I j` (`q₀ = 0`, `q₁² + q₂² + q₃² = 0`), `sin(q n) = n q` is non-scalar
  with Z transform `2 q` at `x = 2` (`example3_2_null_vector_non_classical`).
-/

public section

open Filter Topology Finset
open scoped Quaternion

namespace Papers.arxiv_2108_02975

/-! ### 1. Power-Series Sums in the Null-Vector Regime (`q₁² + q₂² + q₃² = 0`) -/

private lemma eq_re_add_biquatVec' (q : ℍ[ℂ]) :
    q = (q.re : ℍ[ℂ]) + biquatVec q := by
  ext <;> simp

private lemma biquatVecSq_eq (q : ℍ[ℂ]) :
    biquatVecSq q = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  have h : ((-(biquatVecSq q) : ℂ) : ℍ[ℂ]) =
      ((-(q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) : ℂ) : ℍ[ℂ]) := by
    rw [← biquatVec_sq]
    ext <;> simp [sq] <;> ring
  exact neg_injective (Quaternion.coe_injective h)

private lemma commute_biquatInv_right' {a b : ℍ[ℂ]} (h : Commute a b) :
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

private lemma commute_biquatInv_left' {a b : ℍ[ℂ]} (h : Commute a b) :
    Commute (biquatInv a) b :=
  (commute_biquatInv_right' h.symm).symm

private lemma hasSum_biquatCos_vecSq_eq_zero {q x : ℍ[ℂ]}
    (hq : biquatVecSq q = 0) (hcomm : Commute q x)
    (hroc_pos : ‖Complex.exp (Complex.I * q.re)‖ * ‖biquatInv x‖ < 1)
    (hroc_neg : ‖Complex.exp (-(Complex.I * q.re))‖ * ‖biquatInv x‖ < 1) :
    let u := biquatInv x
    let v := biquatVec q
    let y₁ : ℍ[ℂ] := Complex.exp (Complex.I * q.re) • u
    let y₂ : ℍ[ℂ] := Complex.exp (-(Complex.I * q.re)) • u
    HasSum (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q) * u ^ n)
      (((2 : ℂ)⁻¹) • (biquatInv (1 - y₁) + biquatInv (1 - y₂)) -
        ((-(2 : ℂ)⁻¹ * Complex.I)) •
          ((y₁ * biquatInv (1 - y₁) ^ 2 - y₂ * biquatInv (1 - y₂) ^ 2) * v)) := by
  intro u v y₁ y₂
  have hu_comm : Commute q u := commute_biquatInv_right' hcomm
  have hv_comm : Commute v u := by
    have hv : v = q - (q.re : ℍ[ℂ]) :=
      eq_sub_of_add_eq' (eq_re_add_biquatVec' q).symm
    rw [hv]; exact hu_comm.sub_left (commute_coe_complex q.re u)
  have hy₁_norm : ‖y₁‖ < 1 := by dsimp only [y₁]; rw [norm_smul]; exact hroc_pos
  have hy₂_norm : ‖y₂‖ < 1 := by dsimp only [y₂]; rw [norm_smul]; exact hroc_neg
  have h1 := ((hasSum_geometric_biquat hy₁_norm).add
    (hasSum_geometric_biquat hy₂_norm)).const_smul ((2 : ℂ)⁻¹)
  have h2 := (((hasSum_nat_mul_pow hy₁_norm).sub
    (hasSum_nat_mul_pow hy₂_norm)).mul_right v).const_smul (-(2 : ℂ)⁻¹ * Complex.I)
  refine (h1.sub h2).congr_fun fun n ↦ ?_
  rw [biquatCos_mul_nat_of_vecSq_eq_zero hq n, sub_mul]
  congr 1
  · dsimp only [y₁, y₂]
    rw [Quaternion.coe_mul_eq_smul, smul_pow, smul_pow, ← add_smul, smul_smul]
    congr 1
    rw [Complex.cos, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h1' : (n : ℂ) * q.re * Complex.I = (n : ℂ) * (Complex.I * q.re) := by ring
    have h2' : -((n : ℂ) * q.re) * Complex.I = (n : ℂ) * (-(Complex.I * q.re)) := by ring
    rw [h1', h2', div_eq_mul_inv]; ring
  · rw [mul_assoc (n : ℍ[ℂ]) (biquatVec q), (commute_coe_complex _ (biquatVec q)).symm.eq,
      mul_assoc (n : ℍ[ℂ]) _ (u ^ n), mul_assoc _ (biquatVec q) (u ^ n),
      (hv_comm.pow_right n).eq, ← mul_assoc _ (u ^ n) (biquatVec q),
      ← mul_assoc (n : ℍ[ℂ]) _ (biquatVec q), ← smul_mul_assoc, smul_mul_assoc]
    have hsin_eq :
        ((Complex.sin ((n : ℂ) * q.re) : ℂ) : ℍ[ℂ]) =
          ((-(2 : ℂ)⁻¹ * Complex.I)) •
            (((Complex.exp (Complex.I * q.re) ^ n : ℂ) : ℍ[ℂ]) -
              ((Complex.exp (-(Complex.I * q.re)) ^ n : ℂ) : ℍ[ℂ])) := by
      rw [← Quaternion.coe_sub, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      congr 1
      rw [Complex.sin, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1' : (n : ℂ) * q.re * Complex.I = (n : ℂ) * (Complex.I * q.re) := by ring
      have h2' : -((n : ℂ) * q.re) * Complex.I = (n : ℂ) * (-(Complex.I * q.re)) := by ring
      rw [h1', h2', div_eq_mul_inv]; ring
    rw [hsin_eq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    congr 1
    dsimp only [y₁, y₂]
    rw [sub_mul, mul_sub, sub_mul, smul_pow, smul_pow, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul_eq_smul, sub_mul]

private lemma hasSum_biquatSin_vecSq_eq_zero {q x : ℍ[ℂ]}
    (hq : biquatVecSq q = 0) (hcomm : Commute q x)
    (hroc_pos : ‖Complex.exp (Complex.I * q.re)‖ * ‖biquatInv x‖ < 1)
    (hroc_neg : ‖Complex.exp (-(Complex.I * q.re))‖ * ‖biquatInv x‖ < 1) :
    let u := biquatInv x
    let v := biquatVec q
    let y₁ : ℍ[ℂ] := Complex.exp (Complex.I * q.re) • u
    let y₂ : ℍ[ℂ] := Complex.exp (-(Complex.I * q.re)) • u
    HasSum (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q) * u ^ n)
      (((-(2 : ℂ)⁻¹ * Complex.I)) • (biquatInv (1 - y₁) - biquatInv (1 - y₂)) +
        ((2 : ℂ)⁻¹) • ((y₁ * biquatInv (1 - y₁) ^ 2 + y₂ * biquatInv (1 - y₂) ^ 2) * v)) := by
  intro u v y₁ y₂
  have hu_comm : Commute q u := commute_biquatInv_right' hcomm
  have hv_comm : Commute v u := by
    have hv : v = q - (q.re : ℍ[ℂ]) :=
      eq_sub_of_add_eq' (eq_re_add_biquatVec' q).symm
    rw [hv]; exact hu_comm.sub_left (commute_coe_complex q.re u)
  have hy₁_norm : ‖y₁‖ < 1 := by dsimp only [y₁]; rw [norm_smul]; exact hroc_pos
  have hy₂_norm : ‖y₂‖ < 1 := by dsimp only [y₂]; rw [norm_smul]; exact hroc_neg
  have h1 := ((hasSum_geometric_biquat hy₁_norm).sub
    (hasSum_geometric_biquat hy₂_norm)).const_smul (-(2 : ℂ)⁻¹ * Complex.I)
  have h2 := (((hasSum_nat_mul_pow hy₁_norm).add
    (hasSum_nat_mul_pow hy₂_norm)).mul_right v).const_smul ((2 : ℂ)⁻¹)
  refine (h1.add h2).congr_fun fun n ↦ ?_
  rw [biquatSin_mul_nat_of_vecSq_eq_zero hq n, add_mul]
  congr 1
  · dsimp only [y₁, y₂]
    rw [Quaternion.coe_mul_eq_smul, smul_pow, smul_pow, ← sub_smul, smul_smul]
    congr 1
    rw [Complex.sin, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h1' : (n : ℂ) * q.re * Complex.I = (n : ℂ) * (Complex.I * q.re) := by ring
    have h2' : -((n : ℂ) * q.re) * Complex.I = (n : ℂ) * (-(Complex.I * q.re)) := by ring
    rw [h1', h2', div_eq_mul_inv]; ring
  · rw [mul_assoc (n : ℍ[ℂ]) (biquatVec q), (commute_coe_complex _ (biquatVec q)).symm.eq,
      mul_assoc (n : ℍ[ℂ]) _ (u ^ n), mul_assoc _ (biquatVec q) (u ^ n),
      (hv_comm.pow_right n).eq, ← mul_assoc _ (u ^ n) (biquatVec q),
      ← mul_assoc (n : ℍ[ℂ]) _ (biquatVec q), ← smul_mul_assoc, smul_mul_assoc]
    have hcos_eq :
        ((Complex.cos ((n : ℂ) * q.re) : ℂ) : ℍ[ℂ]) =
          ((2 : ℂ)⁻¹) •
            (((Complex.exp (Complex.I * q.re) ^ n : ℂ) : ℍ[ℂ]) +
              ((Complex.exp (-(Complex.I * q.re)) ^ n : ℂ) : ℍ[ℂ])) := by
      rw [← Quaternion.coe_add, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      congr 1
      rw [Complex.cos, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1' : (n : ℂ) * q.re * Complex.I = (n : ℂ) * (Complex.I * q.re) := by ring
      have h2' : -((n : ℂ) * q.re) * Complex.I = (n : ℂ) * (-(Complex.I * q.re)) := by ring
      rw [h1', h2']; ring
    rw [hcos_eq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    congr 1
    dsimp only [y₁, y₂]
    rw [add_mul, mul_add, add_mul, smul_pow, smul_pow, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul_eq_smul, add_mul]

/-! ### 2. Dual-Number Rational Identities for `x² - 2 x cos q + 1` -/

private lemma biquatCos_of_vecSq_eq_zero {q : ℍ[ℂ]} (hq : biquatVecSq q = 0) :
    biquatCos q =
      ((Complex.cos q.re : ℂ) : ℍ[ℂ]) - biquatVec q * ((Complex.sin q.re : ℂ) : ℍ[ℂ]) := by
  have h1q : q = ((1 : ℕ) : ℍ[ℂ]) * q := by rw [Nat.cast_one, one_mul]
  rw [h1q, biquatCos_mul_nat_of_vecSq_eq_zero hq 1]
  simp only [Nat.cast_one, one_mul]

private lemma biquatSin_of_vecSq_eq_zero {q : ℍ[ℂ]} (hq : biquatVecSq q = 0) :
    biquatSin q =
      ((Complex.sin q.re : ℂ) : ℍ[ℂ]) + biquatVec q * ((Complex.cos q.re : ℂ) : ℍ[ℂ]) := by
  have h1q : q = ((1 : ℕ) : ℍ[ℂ]) * q := by rw [Nat.cast_one, one_mul]
  rw [h1q, biquatSin_mul_nat_of_vecSq_eq_zero hq 1]
  simp only [Nat.cast_one, one_mul]

private lemma commute_biquatVec_of_commute {q x : ℍ[ℂ]} (hcomm : Commute q x) :
    Commute (biquatVec q) x := by
  have hv : biquatVec q = q - (q.re : ℍ[ℂ]) :=
    eq_sub_of_add_eq' (eq_re_add_biquatVec' q).symm
  rw [hv]
  exact hcomm.sub_left (commute_coe_complex q.re x)

private lemma exp_pos_add_exp_neg_eq_two_cos (z : ℂ) :
    Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z)) = 2 * Complex.cos z := by
  rw [Complex.cos]
  have h1' : z * Complex.I = Complex.I * z := mul_comm _ _
  have h2' : -z * Complex.I = -(Complex.I * z) := by ring
  rw [h1', h2']; ring

private lemma exp_pos_sub_exp_neg_mul_I (z : ℂ) :
    (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) * Complex.I =
      -(2 * Complex.sin z) := by
  rw [Complex.sin]
  have h1' : z * Complex.I = Complex.I * z := mul_comm _ _
  have h2' : -z * Complex.I = -(Complex.I * z) := by ring
  rw [h1', h2']; field_simp [Complex.I_ne_zero]; ring

private lemma quad_biquatCos_isUnit {q x : ℍ[ℂ]}
    (hq : biquatVecSq q = 0) (hx : IsUnit x) (hcomm : Commute q x)
    (hroc_pos : ‖Complex.exp (Complex.I * q.re)‖ * ‖biquatInv x‖ < 1)
    (hroc_neg : ‖Complex.exp (-(Complex.I * q.re))‖ * ‖biquatInv x‖ < 1) :
    IsUnit (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) := by
  set u := biquatInv x
  set v := biquatVec q
  set e₁ := Complex.exp (Complex.I * q.re)
  set e₂ := Complex.exp (-(Complex.I * q.re))
  set y₁ : ℍ[ℂ] := e₁ • u
  set y₂ : ℍ[ℂ] := e₂ • u
  set P := (1 - y₁) * (1 - y₂)
  set W := ((2 * Complex.sin q.re : ℂ) • u) * v
  have hy₁_norm : ‖y₁‖ < 1 := by simp only [y₁, norm_smul]; exact hroc_pos
  have hy₂_norm : ‖y₂‖ < 1 := by simp only [y₂, norm_smul]; exact hroc_neg
  have hP : IsUnit P :=
    (isUnit_one_sub_of_norm_lt_one hy₁_norm).mul (isUnit_one_sub_of_norm_lt_one hy₂_norm)
  have hxu : x * u = 1 := mul_biquatInv hx
  have hv_sq : v ^ 2 = 0 := by simp only [v]; rw [biquatVec_sq, hq, neg_zero, Quaternion.coe_zero]
  have hv_comm_u : Commute v u := commute_biquatVec_of_commute (commute_biquatInv_right' hcomm)
  have hPu : Commute P u :=
    (((Commute.one_left u).sub_left ((Commute.refl u).smul_left e₁)).mul_left
      ((Commute.one_left u).sub_left ((Commute.refl u).smul_left e₂)))
  have hPv : Commute P v :=
    (((Commute.one_left v).sub_left (hv_comm_u.symm.smul_left e₁)).mul_left
      ((Commute.one_left v).sub_left (hv_comm_u.symm.smul_left e₂)))
  have hPW : Commute P W :=
    (hPu.smul_right (2 * Complex.sin q.re : ℂ)).mul_right hPv
  have hW_sq : W ^ 2 = 0 := by
    have hW_comm : Commute ((2 * Complex.sin q.re : ℂ) • u) v :=
      hv_comm_u.symm.smul_left (2 * Complex.sin q.re : ℂ)
    simp only [W]
    rw [hW_comm.mul_pow, hv_sq, mul_zero]
  have hnil : IsUnit (1 + biquatInv P * W) := by
    have hcomm_pw : Commute (biquatInv P) W := commute_biquatInv_left' hPW
    refine ⟨⟨1 + biquatInv P * W, 1 - biquatInv P * W, ?_, ?_⟩, rfl⟩
    · calc
        (1 + biquatInv P * W) * (1 - biquatInv P * W)
            = 1 - (biquatInv P * W) ^ 2 := by noncomm_ring
        _ = 1 - biquatInv P ^ 2 * W ^ 2 := by rw [hcomm_pw.mul_pow]
        _ = 1 := by rw [hW_sq, mul_zero, sub_zero]
    · calc
        (1 - biquatInv P * W) * (1 + biquatInv P * W)
            = 1 - (biquatInv P * W) ^ 2 := by noncomm_ring
        _ = 1 - biquatInv P ^ 2 * W ^ 2 := by rw [hcomm_pw.mul_pow]
        _ = 1 := by rw [hW_sq, mul_zero, sub_zero]
  have he_sum : e₁ + e₂ = 2 * Complex.cos q.re := exp_pos_add_exp_neg_eq_two_cos q.re
  have he_prod : e₁ * e₂ = 1 := by
    simp only [e₁, e₂]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hP_exp : P = 1 - ((2 * Complex.cos q.re : ℂ) • u) + u ^ 2 := by
    calc
      (1 - e₁ • u) * (1 - e₂ • u)
          = 1 - (e₁ + e₂) • u + (e₁ * e₂) • u ^ 2 := by
            rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, add_smul, smul_mul_smul_comm, sq]
            noncomm_ring
      _ = 1 - ((2 * Complex.cos q.re : ℂ) • u) + u ^ 2 := by rw [he_sum, he_prod, one_smul]
  have h2 : (2 : ℍ[ℂ]) = ((2 : ℂ) : ℍ[ℂ]) := by norm_cast
  have hD_eq : x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1 = x ^ 2 * (P * (1 + biquatInv P * W)) := by
    rw [mul_add, mul_one, ← mul_assoc P, mul_biquatInv hP, one_mul, hP_exp,
      biquatCos_of_vecSq_eq_zero hq]
    change x ^ 2 - (2 : ℍ[ℂ]) * x * (((Complex.cos q.re : ℂ) : ℍ[ℂ]) -
        v * ((Complex.sin q.re : ℂ) : ℍ[ℂ])) + 1 =
      x ^ 2 * (1 - ((2 * Complex.cos q.re : ℂ) • u) + u ^ 2 +
        ((2 * Complex.sin q.re : ℂ) • u) * v)
    simp only [← Quaternion.coe_mul_eq_smul, Quaternion.coe_mul, h2]
    rw [mul_sub,
      mul_assoc ((2 : ℂ) : ℍ[ℂ]) x ((Complex.cos q.re : ℂ) : ℍ[ℂ]),
      (commute_coe_complex (Complex.cos q.re) x).symm.eq,
      ← mul_assoc ((2 : ℂ) : ℍ[ℂ]),
      ← (commute_coe_complex (Complex.sin q.re) v).eq,
      ← mul_assoc (((2 : ℂ) : ℍ[ℂ]) * x),
      mul_assoc ((2 : ℂ) : ℍ[ℂ]) x ((Complex.sin q.re : ℂ) : ℍ[ℂ]),
      (commute_coe_complex (Complex.sin q.re) x).symm.eq,
      ← mul_assoc ((2 : ℂ) : ℍ[ℂ]),
      mul_add, mul_add, mul_sub, mul_one, sq x, sq u]
    have t1 :
        x * x * (((2 : ℂ) : ℍ[ℂ]) * ((Complex.cos q.re : ℂ) : ℍ[ℂ]) * u) =
          ((2 : ℂ) : ℍ[ℂ]) * ((Complex.cos q.re : ℂ) : ℍ[ℂ]) * x := by
      calc
        x * x * (((2 : ℂ) : ℍ[ℂ]) * ((Complex.cos q.re : ℂ) : ℍ[ℂ]) * u)
            = ((2 : ℂ) : ℍ[ℂ]) * ((Complex.cos q.re : ℂ) : ℍ[ℂ]) * (x * (x * u)) := by
              rw [← mul_assoc (x * x),
                ← mul_assoc (x * x) ((2 : ℂ) : ℍ[ℂ]),
                (commute_coe_complex (2 : ℂ) (x * x)).symm.eq,
                mul_assoc ((2 : ℂ) : ℍ[ℂ]) (x * x),
                (commute_coe_complex (Complex.cos q.re) (x * x)).symm.eq,
                ← mul_assoc ((2 : ℂ) : ℍ[ℂ]),
                mul_assoc (((2 : ℂ) : ℍ[ℂ]) * ((Complex.cos q.re : ℂ) : ℍ[ℂ])),
                mul_assoc x x u]
        _ = ((2 : ℂ) : ℍ[ℂ]) * ((Complex.cos q.re : ℂ) : ℍ[ℂ]) * x := by rw [hxu, mul_one]
    have t2 : x * x * (u * u) = 1 := by
      calc
        x * x * (u * u) = x * (x * u * u) := by rw [mul_assoc x x (u * u), ← mul_assoc x u u]
        _ = 1 := by rw [hxu, one_mul, hxu]
    have t3 :
        x * x * (((2 : ℂ) : ℍ[ℂ]) * ((Complex.sin q.re : ℂ) : ℍ[ℂ]) * u * v) =
          ((2 : ℂ) : ℍ[ℂ]) * ((Complex.sin q.re : ℂ) : ℍ[ℂ]) * x * v := by
      calc
        x * x * (((2 : ℂ) : ℍ[ℂ]) * ((Complex.sin q.re : ℂ) : ℍ[ℂ]) * u * v)
            = ((2 : ℂ) : ℍ[ℂ]) * ((Complex.sin q.re : ℂ) : ℍ[ℂ]) * (x * (x * u)) * v := by
              rw [← mul_assoc (x * x), ← mul_assoc (x * x),
                ← mul_assoc (x * x) ((2 : ℂ) : ℍ[ℂ]),
                (commute_coe_complex (2 : ℂ) (x * x)).symm.eq,
                mul_assoc ((2 : ℂ) : ℍ[ℂ]) (x * x),
                (commute_coe_complex (Complex.sin q.re) (x * x)).symm.eq,
                ← mul_assoc ((2 : ℂ) : ℍ[ℂ]),
                mul_assoc (((2 : ℂ) : ℍ[ℂ]) * ((Complex.sin q.re : ℂ) : ℍ[ℂ])),
                mul_assoc x x u]
        _ = ((2 : ℂ) : ℍ[ℂ]) * ((Complex.sin q.re : ℂ) : ℍ[ℂ]) * x * v := by rw [hxu, mul_one]
    rw [t1, t2, t3]
    noncomm_ring
  rw [hD_eq]
  exact (hx.pow 2).mul (hP.mul hnil)

private lemma quad_biquatCos_factor {q x : ℍ[ℂ]} (hq : biquatVecSq q = 0) :
    x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1 =
      (x - ((Complex.exp (Complex.I * q.re) : ℂ) : ℍ[ℂ])) *
        (x - ((Complex.exp (-(Complex.I * q.re)) : ℂ) : ℍ[ℂ])) +
        ((2 * Complex.sin q.re : ℂ) : ℍ[ℂ]) * x * biquatVec q := by
  set e₁ := Complex.exp (Complex.I * q.re)
  set e₂ := Complex.exp (-(Complex.I * q.re))
  have he_sum : e₁ + e₂ = 2 * Complex.cos q.re := exp_pos_add_exp_neg_eq_two_cos q.re
  have he_prod : e₁ * e₂ = 1 := by
    simp only [e₁, e₂]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : (2 : ℍ[ℂ]) = ((2 : ℂ) : ℍ[ℂ]) := by norm_cast
  have hprod_x :
      (x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ])) =
        x ^ 2 - ((2 : ℂ) : ℍ[ℂ]) * x * ((Complex.cos q.re : ℂ) : ℍ[ℂ]) + 1 := by
    calc
      (x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))
          = x ^ 2 - (((e₁ + e₂ : ℂ) : ℍ[ℂ])) * x + (((e₁ * e₂ : ℂ) : ℍ[ℂ])) := by
            rw [Quaternion.coe_add, Quaternion.coe_mul, sub_mul, mul_sub, mul_sub, sq,
              (commute_coe_complex e₂ x).symm.eq]
            noncomm_ring
      _ = x ^ 2 - ((2 : ℂ) : ℍ[ℂ]) * x * ((Complex.cos q.re : ℂ) : ℍ[ℂ]) + 1 := by
            rw [he_sum, he_prod, Quaternion.coe_mul, Quaternion.coe_one,
              mul_assoc ((2 : ℂ) : ℍ[ℂ]) ((Complex.cos q.re : ℂ) : ℍ[ℂ]) x,
              (commute_coe_complex (Complex.cos q.re) x).eq,
              ← mul_assoc ((2 : ℂ) : ℍ[ℂ]) x ((Complex.cos q.re : ℂ) : ℍ[ℂ])]
  rw [biquatCos_of_vecSq_eq_zero hq, hprod_x, Quaternion.coe_mul, h2, mul_sub,
    ← (commute_coe_complex (Complex.sin q.re) (biquatVec q)).eq,
    ← mul_assoc (((2 : ℂ) : ℍ[ℂ]) * x),
    mul_assoc ((2 : ℂ) : ℍ[ℂ]) x ((Complex.sin q.re : ℂ) : ℍ[ℂ]),
    (commute_coe_complex (Complex.sin q.re) x).symm.eq,
    ← mul_assoc ((2 : ℂ) : ℍ[ℂ])]
  noncomm_ring

private lemma quad_biquatCos_z_pieces {x u y₁ y₂ z₁ z₂ : ℍ[ℂ]} {e₁ e₂ : ℂ}
    (hx : IsUnit x) (hu : u = biquatInv x)
    (hy₁ : y₁ = e₁ • u) (hy₂ : y₂ = e₂ • u)
    (hz₁ : z₁ = biquatInv (1 - y₁)) (hz₂ : z₂ = biquatInv (1 - y₂))
    (hroc_pos : ‖e₁‖ * ‖u‖ < 1) (hroc_neg : ‖e₂‖ * ‖u‖ < 1) :
    Commute z₁ x ∧ Commute z₂ x ∧
      z₁ * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))) =
        x * (x - ((e₂ : ℂ) : ℍ[ℂ])) ∧
      z₂ * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))) =
        x * (x - ((e₁ : ℂ) : ℍ[ℂ])) ∧
      (y₁ * z₁ ^ 2) * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))) =
        x * (((e₂ : ℂ) : ℍ[ℂ]) + (((e₁ - e₂ : ℂ) : ℍ[ℂ])) * z₁) ∧
      (y₂ * z₂ ^ 2) * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))) =
        x * (((e₁ : ℂ) : ℍ[ℂ]) - (((e₁ - e₂ : ℂ) : ℍ[ℂ])) * z₂) := by
  have hy₁_norm : ‖y₁‖ < 1 := by rw [hy₁, norm_smul]; exact hroc_pos
  have hy₂_norm : ‖y₂‖ < 1 := by rw [hy₂, norm_smul]; exact hroc_neg
  have hz₁_id : (1 - y₁) * z₁ = 1 := by
    rw [hz₁]; exact mul_biquatInv (isUnit_one_sub_of_norm_lt_one hy₁_norm)
  have hz₂_id : (1 - y₂) * z₂ = 1 := by
    rw [hz₂]; exact mul_biquatInv (isUnit_one_sub_of_norm_lt_one hy₂_norm)
  have hy₁_z₁ : y₁ * z₁ = z₁ - 1 := by
    have hsub : z₁ - y₁ * z₁ = 1 := by simpa [sub_mul] using hz₁_id
    calc
      y₁ * z₁ = (z₁ - y₁ * z₁) + y₁ * z₁ - 1 := by rw [hsub, add_sub_cancel_left]
      _ = z₁ - 1 := by rw [sub_add_cancel]
  have hy₂_z₂ : y₂ * z₂ = z₂ - 1 := by
    have hsub : z₂ - y₂ * z₂ = 1 := by simpa [sub_mul] using hz₂_id
    calc
      y₂ * z₂ = (z₂ - y₂ * z₂) + y₂ * z₂ - 1 := by rw [hsub, add_sub_cancel_left]
      _ = z₂ - 1 := by rw [sub_add_cancel]
  have hxu : x * u = 1 := by rw [hu]; exact mul_biquatInv hx
  have hux : Commute u x := by
    rw [hu]; exact (commute_biquatInv_right' (Commute.refl x)).symm
  have hz₁x : Commute z₁ x := by
    rw [hz₁, hy₁]; exact commute_biquatInv_left' ((Commute.one_left x).sub_left (hux.smul_left _))
  have hz₂x : Commute z₂ x := by
    rw [hz₂, hy₂]; exact commute_biquatInv_left' ((Commute.one_left x).sub_left (hux.smul_left _))
  have hx_mul_y₁ : x * y₁ = ((e₁ : ℂ) : ℍ[ℂ]) := by
    rw [hy₁, mul_smul_comm, hxu, ← Quaternion.coe_mul_eq_smul, mul_one]
  have hx_mul_y₂ : x * y₂ = ((e₂ : ℂ) : ℍ[ℂ]) := by
    rw [hy₂, mul_smul_comm, hxu, ← Quaternion.coe_mul_eq_smul, mul_one]
  have hx_z₁ : (x - ((e₁ : ℂ) : ℍ[ℂ])) * z₁ = x := by
    rw [← show x * (1 - y₁) = x - ((e₁ : ℂ) : ℍ[ℂ]) by rw [mul_sub, mul_one, hx_mul_y₁],
      mul_assoc, hz₁_id, mul_one]
  have hx_z₂ : (x - ((e₂ : ℂ) : ℍ[ℂ])) * z₂ = x := by
    rw [← show x * (1 - y₂) = x - ((e₂ : ℂ) : ℍ[ℂ]) by rw [mul_sub, mul_one, hx_mul_y₂],
      mul_assoc, hz₂_id, mul_one]
  have hc1_e1 : Commute z₁ (x - ((e₁ : ℂ) : ℍ[ℂ])) :=
    hz₁x.sub_right (commute_coe_complex e₁ z₁).symm
  have hc2_e1 : Commute z₂ (x - ((e₁ : ℂ) : ℍ[ℂ])) :=
    hz₂x.sub_right (commute_coe_complex e₁ z₂).symm
  have hc2_e2 : Commute z₂ (x - ((e₂ : ℂ) : ℍ[ℂ])) :=
    hz₂x.sub_right (commute_coe_complex e₂ z₂).symm
  have h1 :
      z₁ * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))) =
        x * (x - ((e₂ : ℂ) : ℍ[ℂ])) := by
    rw [← mul_assoc, hc1_e1.eq, hx_z₁]
  have h2 :
      z₂ * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))) =
        x * (x - ((e₁ : ℂ) : ℍ[ℂ])) := by
    rw [← mul_assoc, hc2_e1.eq, mul_assoc, hc2_e2.eq, hx_z₂,
      ((Commute.refl x).sub_left (commute_coe_complex e₁ x)).eq]
  have hz1_expand :
      z₁ * (x - ((e₂ : ℂ) : ℍ[ℂ])) = x + (((e₁ - e₂ : ℂ) : ℍ[ℂ])) * z₁ := by
    have hdiff :
        x - ((e₂ : ℂ) : ℍ[ℂ]) = (x - ((e₁ : ℂ) : ℍ[ℂ])) + (((e₁ - e₂ : ℂ) : ℍ[ℂ])) := by
      rw [Quaternion.coe_sub]; noncomm_ring
    rw [hdiff, mul_add, hc1_e1.eq, hx_z₁, (commute_coe_complex (e₁ - e₂) z₁).eq]
  have hz2_expand :
      z₂ * (x - ((e₁ : ℂ) : ℍ[ℂ])) = x - (((e₁ - e₂ : ℂ) : ℍ[ℂ])) * z₂ := by
    have hdiff :
        x - ((e₁ : ℂ) : ℍ[ℂ]) = (x - ((e₂ : ℂ) : ℍ[ℂ])) - (((e₁ - e₂ : ℂ) : ℍ[ℂ])) := by
      rw [Quaternion.coe_sub]; noncomm_ring
    rw [hdiff, mul_sub, hc2_e2.eq, hx_z₂, (commute_coe_complex (e₁ - e₂) z₂).eq]
  have h3 :
      (y₁ * z₁ ^ 2) * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))) =
        x * (((e₂ : ℂ) : ℍ[ℂ]) + (((e₁ - e₂ : ℂ) : ℍ[ℂ])) * z₁) := by
    calc
      (y₁ * z₁ ^ 2) * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ])))
          = (z₁ - 1) * (z₁ * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ])))) := by
            rw [sq z₁, ← mul_assoc y₁ z₁ z₁, hy₁_z₁, mul_assoc (z₁ - 1)]
      _ = (z₁ - 1) * (x * (x - ((e₂ : ℂ) : ℍ[ℂ]))) := by rw [h1]
      _ = x * (z₁ * (x - ((e₂ : ℂ) : ℍ[ℂ])) - (x - ((e₂ : ℂ) : ℍ[ℂ]))) := by
            rw [← mul_assoc (z₁ - 1), (hz₁x.sub_left (Commute.one_left x)).eq, mul_assoc x,
              sub_mul, one_mul]
      _ = x * (((e₂ : ℂ) : ℍ[ℂ]) + (((e₁ - e₂ : ℂ) : ℍ[ℂ])) * z₁) := by
            rw [hz1_expand, Quaternion.coe_sub]; congr 1; noncomm_ring
  have h4 :
      (y₂ * z₂ ^ 2) * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ]))) =
        x * (((e₁ : ℂ) : ℍ[ℂ]) - (((e₁ - e₂ : ℂ) : ℍ[ℂ])) * z₂) := by
    calc
      (y₂ * z₂ ^ 2) * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ])))
          = (z₂ - 1) * (z₂ * ((x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ])))) := by
            rw [sq z₂, ← mul_assoc y₂ z₂ z₂, hy₂_z₂, mul_assoc (z₂ - 1)]
      _ = (z₂ - 1) * (x * (x - ((e₁ : ℂ) : ℍ[ℂ]))) := by rw [h2]
      _ = x * (z₂ * (x - ((e₁ : ℂ) : ℍ[ℂ])) - (x - ((e₁ : ℂ) : ℍ[ℂ]))) := by
            rw [← mul_assoc (z₂ - 1), (hz₂x.sub_left (Commute.one_left x)).eq, mul_assoc x,
              sub_mul, one_mul]
      _ = x * (((e₁ : ℂ) : ℍ[ℂ]) - (((e₁ - e₂ : ℂ) : ℍ[ℂ])) * z₂) := by
            rw [hz2_expand, Quaternion.coe_sub]; congr 1; noncomm_ring
  exact ⟨hz₁x, hz₂x, h1, h2, h3, h4⟩

private lemma quad_cos_diff_alg {c₁ c₂ x z₁ z₂ : ℍ[ℂ]}
    (hc12x : Commute (c₁ - c₂) x) :
    x * (c₂ + (c₁ - c₂) * z₁) - x * (c₁ - (c₁ - c₂) * z₂) =
      (c₁ - c₂) * (x * (z₁ + z₂) - x) := by
  calc
    x * (c₂ + (c₁ - c₂) * z₁) - x * (c₁ - (c₁ - c₂) * z₂)
        = (x * (c₁ - c₂)) * (z₁ + z₂ - 1) := by noncomm_ring
    _ = ((c₁ - c₂) * x) * (z₁ + z₂ - 1) := by rw [hc12x.eq]
    _ = (c₁ - c₂) * (x * (z₁ + z₂) - x) := by noncomm_ring

private lemma quad_sin_sum_alg {c₁ c₂ x z₁ z₂ : ℍ[ℂ]}
    (hc12x : Commute (c₁ - c₂) x) :
    x * (c₂ + (c₁ - c₂) * z₁) + x * (c₁ - (c₁ - c₂) * z₂) =
      x * (c₁ + c₂) + (c₁ - c₂) * (x * (z₁ - z₂)) := by
  calc
    x * (c₂ + (c₁ - c₂) * z₁) + x * (c₁ - (c₁ - c₂) * z₂)
        = x * (c₁ + c₂) + (x * (c₁ - c₂)) * (z₁ - z₂) := by noncomm_ring
    _ = x * (c₁ + c₂) + (c₁ - c₂) * (x * (z₁ - z₂)) := by rw [hc12x.symm.eq, mul_assoc]

private lemma quad_cos_finish {x v z₁ z₂ c₁ c₂ cs sn : ℍ[ℂ]}
    (hc12x : Commute (c₁ - c₂) x) (hsnx : Commute sn x) (hsnv : Commute sn v)
    (hsum : ((2 : ℂ)⁻¹) • (c₁ + c₂) = cs)
    (hdiff : (-(2 : ℂ)⁻¹ * Complex.I) • (c₁ - c₂) = sn)
    (h2sn : ((2 : ℂ)⁻¹) • ((2 : ℍ[ℂ]) * sn) = sn) :
    ((2 : ℂ)⁻¹) • (x * (x - c₂) + x * (x - c₁)) -
      ((-(2 : ℂ)⁻¹ * Complex.I)) •
        ((x * (c₂ + (c₁ - c₂) * z₁) - x * (c₁ - (c₁ - c₂) * z₂)) * v) +
      ((2 : ℂ)⁻¹) • (((2 : ℍ[ℂ]) * sn * x * (z₁ + z₂)) * v) =
        x ^ 2 - x * (cs - v * sn) := by
  have hsc :
      ((2 : ℂ)⁻¹) • (x * (x - c₂) + x * (x - c₁)) = x ^ 2 - x * cs := by
    calc
      ((2 : ℂ)⁻¹) • (x * (x - c₂) + x * (x - c₁))
          = ((2 : ℂ)⁻¹) • ((2 : ℂ) • (x ^ 2) - x * (c₁ + c₂)) := by
            congr 1; rw [two_smul ℂ (x ^ 2), sq x]; noncomm_ring
      _ = x ^ 2 - x * cs := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
              ← mul_smul_comm, hsum]
  have h2snx :
      (2 : ℍ[ℂ]) * sn * x * (z₁ + z₂) * v = ((2 : ℍ[ℂ]) * sn) * (x * (z₁ + z₂) * v) := by
    noncomm_ring
  have hsub_add : ∀ a b c : ℍ[ℂ], a - b + c = a - (b - c) := fun a b c ↦ by abel
  rw [hsc, quad_cos_diff_alg hc12x, ← smul_mul_assoc, ← smul_mul_assoc, hdiff,
    h2snx, ← smul_mul_assoc, h2sn, hsub_add,
    mul_assoc sn (x * (z₁ + z₂) - x) v, ← mul_sub sn, ← sub_mul,
    sub_sub_cancel_left, neg_mul x v, mul_neg sn (x * v), sub_neg_eq_add,
    ← mul_assoc sn x v, hsnx.eq, mul_assoc x sn v, hsnv.eq, mul_sub]
  abel

private lemma quad_sin_finish {x v z₁ z₂ c₁ c₂ cs sn : ℍ[ℂ]}
    (hc12x : Commute (c₁ - c₂) x) (hsnx : Commute sn x) (hcsv : Commute cs v)
    (hsum : ((2 : ℂ)⁻¹) • (c₁ + c₂) = cs)
    (hdiff : (-(2 : ℂ)⁻¹ * Complex.I) • (c₁ - c₂) = sn)
    (hdiff2 :
      (-(2 : ℂ)⁻¹ * Complex.I) • ((2 : ℍ[ℂ]) * sn) = -(((2 : ℂ)⁻¹) • (c₁ - c₂))) :
    ((-(2 : ℂ)⁻¹ * Complex.I)) • (x * (x - c₂) - x * (x - c₁)) +
      ((2 : ℂ)⁻¹) •
        ((x * (c₂ + (c₁ - c₂) * z₁) + x * (c₁ - (c₁ - c₂) * z₂)) * v) +
      ((-(2 : ℂ)⁻¹ * Complex.I)) • (((2 : ℍ[ℂ]) * sn * x * (z₁ - z₂)) * v) =
        x * (sn + v * cs) := by
  have hsc :
      ((-(2 : ℂ)⁻¹ * Complex.I)) • (x * (x - c₂) - x * (x - c₁)) = x * sn := by
    calc
      ((-(2 : ℂ)⁻¹ * Complex.I)) • (x * (x - c₂) - x * (x - c₁))
          = ((-(2 : ℂ)⁻¹ * Complex.I)) • ((c₁ - c₂) * x) := by
            congr 1; rw [hc12x.eq]; noncomm_ring
      _ = x * sn := by
            rw [← smul_mul_assoc, hdiff, hsnx.eq]
  have h2snx :
      (2 : ℍ[ℂ]) * sn * x * (z₁ - z₂) * v = ((2 : ℍ[ℂ]) * sn) * (x * (z₁ - z₂) * v) := by
    noncomm_ring
  rw [hsc, quad_sin_sum_alg hc12x, h2snx, ← smul_mul_assoc, ← smul_mul_assoc, hdiff2,
    smul_add, add_mul, neg_mul, smul_mul_assoc, smul_mul_assoc,
    mul_assoc (c₁ - c₂) (x * (z₁ - z₂)) v, smul_mul_assoc,
    ← sub_eq_add_neg, ← add_assoc, add_sub_cancel_right, ← smul_mul_assoc, ← mul_smul_comm, hsum,
    mul_assoc x, hcsv.eq, mul_add]

private lemma quad_cos_step {x v y₁ y₂ z₁ z₂ D c₁ c₂ cs sn : ℍ[ℂ]}
    (hz₁x : Commute z₁ x) (hz₂x : Commute z₂ x)
    (hsnz₁ : Commute sn z₁) (hsnz₂ : Commute sn z₂)
    (hc₁v : Commute c₁ v) (hc₂v : Commute c₂ v)
    (hc12x : Commute (c₁ - c₂) x) (hsnx : Commute sn x) (hsnv : Commute sn v)
    (hv_comm_x : Commute v x) (hv_mul : v * v = 0)
    (hsum : ((2 : ℂ)⁻¹) • (c₁ + c₂) = cs)
    (hdiff : (-(2 : ℂ)⁻¹ * Complex.I) • (c₁ - c₂) = sn)
    (h2sn : ((2 : ℂ)⁻¹) • ((2 : ℍ[ℂ]) * sn) = sn)
    (hD : D = (x - c₁) * (x - c₂) + (2 : ℍ[ℂ]) * sn * x * v)
    (h1 : z₁ * ((x - c₁) * (x - c₂)) = x * (x - c₂))
    (h2 : z₂ * ((x - c₁) * (x - c₂)) = x * (x - c₁))
    (h3 : (y₁ * z₁ ^ 2) * ((x - c₁) * (x - c₂)) = x * (c₂ + (c₁ - c₂) * z₁))
    (h4 : (y₂ * z₂ ^ 2) * ((x - c₁) * (x - c₂)) = x * (c₁ - (c₁ - c₂) * z₂)) :
    (((2 : ℂ)⁻¹) • (z₁ + z₂) -
      ((-(2 : ℂ)⁻¹ * Complex.I)) • ((y₁ * z₁ ^ 2 - y₂ * z₂ ^ 2) * v)) * D =
        x ^ 2 - x * (cs - v * sn) := by
  have hc_v : Commute v ((2 : ℍ[ℂ]) * sn * x) :=
    ((Nat.commute_cast v 2).mul_right hsnv.symm).mul_right hv_comm_x
  have hv_comm_P : Commute v ((x - c₁) * (x - c₂)) :=
    (hv_comm_x.sub_right hc₁v.symm).mul_right (hv_comm_x.sub_right hc₂v.symm)
  have hc_sum : Commute (z₁ + z₂) ((2 : ℍ[ℂ]) * sn * x) :=
    ((Nat.commute_cast (z₁ + z₂) 2).mul_right (hsnz₁.symm.add_left hsnz₂.symm)).mul_right
      (hz₁x.add_left hz₂x)
  have h6 : ((y₁ * z₁ ^ 2 - y₂ * z₂ ^ 2) * v) * ((2 : ℍ[ℂ]) * sn * x * v) = 0 := by
    rw [← mul_assoc ((y₁ * z₁ ^ 2 - y₂ * z₂ ^ 2) * v) ((2 : ℍ[ℂ]) * sn * x) v,
      mul_assoc (y₁ * z₁ ^ 2 - y₂ * z₂ ^ 2) v ((2 : ℍ[ℂ]) * sn * x), hc_v.eq,
      ← mul_assoc (y₁ * z₁ ^ 2 - y₂ * z₂ ^ 2), mul_assoc, hv_mul, mul_zero]
  rw [hD, sub_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    add_mul z₁ z₂, h1, h2, ← mul_assoc (z₁ + z₂), hc_sum.eq,
    mul_assoc (y₁ * z₁ ^ 2 - y₂ * z₂ ^ 2) v ((x - c₁) * (x - c₂)), hv_comm_P.eq,
    ← mul_assoc (y₁ * z₁ ^ 2 - y₂ * z₂ ^ 2) ((x - c₁) * (x - c₂)) v,
    sub_mul (y₁ * z₁ ^ 2) (y₂ * z₂ ^ 2) ((x - c₁) * (x - c₂)),
    h3, h4, smul_mul_assoc, h6, smul_zero, add_zero, ← sub_add_eq_add_sub]
  exact quad_cos_finish hc12x hsnx hsnv hsum hdiff h2sn

private lemma quad_sin_step {x v y₁ y₂ z₁ z₂ D c₁ c₂ cs sn : ℍ[ℂ]}
    (hz₁x : Commute z₁ x) (hz₂x : Commute z₂ x)
    (hsnz₁ : Commute sn z₁) (hsnz₂ : Commute sn z₂)
    (hc₁v : Commute c₁ v) (hc₂v : Commute c₂ v)
    (hc12x : Commute (c₁ - c₂) x) (hsnx : Commute sn x)
    (hsnv : Commute sn v) (hcsv : Commute cs v)
    (hv_comm_x : Commute v x) (hv_mul : v * v = 0)
    (hsum : ((2 : ℂ)⁻¹) • (c₁ + c₂) = cs)
    (hdiff : (-(2 : ℂ)⁻¹ * Complex.I) • (c₁ - c₂) = sn)
    (hdiff2 :
      (-(2 : ℂ)⁻¹ * Complex.I) • ((2 : ℍ[ℂ]) * sn) = -(((2 : ℂ)⁻¹) • (c₁ - c₂)))
    (hD : D = (x - c₁) * (x - c₂) + (2 : ℍ[ℂ]) * sn * x * v)
    (h1 : z₁ * ((x - c₁) * (x - c₂)) = x * (x - c₂))
    (h2 : z₂ * ((x - c₁) * (x - c₂)) = x * (x - c₁))
    (h3 : (y₁ * z₁ ^ 2) * ((x - c₁) * (x - c₂)) = x * (c₂ + (c₁ - c₂) * z₁))
    (h4 : (y₂ * z₂ ^ 2) * ((x - c₁) * (x - c₂)) = x * (c₁ - (c₁ - c₂) * z₂)) :
    (((-(2 : ℂ)⁻¹ * Complex.I)) • (z₁ - z₂) +
      ((2 : ℂ)⁻¹) • ((y₁ * z₁ ^ 2 + y₂ * z₂ ^ 2) * v)) * D =
        x * (sn + v * cs) := by
  have hc_v : Commute v ((2 : ℍ[ℂ]) * sn * x) :=
    ((Nat.commute_cast v 2).mul_right hsnv.symm).mul_right hv_comm_x
  have hv_comm_P : Commute v ((x - c₁) * (x - c₂)) :=
    (hv_comm_x.sub_right hc₁v.symm).mul_right (hv_comm_x.sub_right hc₂v.symm)
  have hc_sub : Commute (z₁ - z₂) ((2 : ℍ[ℂ]) * sn * x) :=
    ((Nat.commute_cast (z₁ - z₂) 2).mul_right (hsnz₁.symm.sub_left hsnz₂.symm)).mul_right
      (hz₁x.sub_left hz₂x)
  have h6 : ((y₁ * z₁ ^ 2 + y₂ * z₂ ^ 2) * v) * ((2 : ℍ[ℂ]) * sn * x * v) = 0 := by
    rw [← mul_assoc ((y₁ * z₁ ^ 2 + y₂ * z₂ ^ 2) * v) ((2 : ℍ[ℂ]) * sn * x) v,
      mul_assoc (y₁ * z₁ ^ 2 + y₂ * z₂ ^ 2) v ((2 : ℍ[ℂ]) * sn * x), hc_v.eq,
      ← mul_assoc (y₁ * z₁ ^ 2 + y₂ * z₂ ^ 2), mul_assoc, hv_mul, mul_zero]
  rw [hD, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    sub_mul z₁ z₂, h1, h2, ← mul_assoc (z₁ - z₂), hc_sub.eq,
    mul_assoc (y₁ * z₁ ^ 2 + y₂ * z₂ ^ 2) v ((x - c₁) * (x - c₂)), hv_comm_P.eq,
    ← mul_assoc (y₁ * z₁ ^ 2 + y₂ * z₂ ^ 2) ((x - c₁) * (x - c₂)) v,
    add_mul (y₁ * z₁ ^ 2) (y₂ * z₂ ^ 2) ((x - c₁) * (x - c₂)),
    h3, h4, smul_mul_assoc, h6, smul_zero, add_zero, add_right_comm]
  exact quad_sin_finish hc12x hsnx hcsv hsum hdiff hdiff2

private lemma quad_biquatCos_mul_cos {q x u v y₁ y₂ z₁ z₂ D : ℍ[ℂ]} {e₁ e₂ s c : ℂ}
    (hq : biquatVecSq q = 0) (hx : IsUnit x) (hcomm : Commute q x)
    (hu : u = biquatInv x) (hv : v = biquatVec q)
    (he₁ : e₁ = Complex.exp (Complex.I * q.re))
    (he₂ : e₂ = Complex.exp (-(Complex.I * q.re)))
    (hs : s = Complex.sin q.re) (hc : c = Complex.cos q.re)
    (hy₁ : y₁ = e₁ • u) (hy₂ : y₂ = e₂ • u)
    (hz₁ : z₁ = biquatInv (1 - y₁)) (hz₂ : z₂ = biquatInv (1 - y₂))
    (hD : D = x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1)
    (hroc_pos : ‖e₁‖ * ‖u‖ < 1) (hroc_neg : ‖e₂‖ * ‖u‖ < 1) :
    (((2 : ℂ)⁻¹) • (z₁ + z₂) -
      ((-(2 : ℂ)⁻¹ * Complex.I)) • ((y₁ * z₁ ^ 2 - y₂ * z₂ ^ 2) * v)) * D =
        x ^ 2 - x * biquatCos q := by
  obtain ⟨hz₁x, hz₂x, h1, h2, h3, h4⟩ :=
    quad_biquatCos_z_pieces hx hu hy₁ hy₂ hz₁ hz₂ hroc_pos hroc_neg
  have hv_sq : v ^ 2 = 0 := by rw [hv, biquatVec_sq, hq, neg_zero, Quaternion.coe_zero]
  have hv_mul : v * v = 0 := by rwa [sq] at hv_sq
  have hv_comm_x : Commute v x := by rw [hv]; exact commute_biquatVec_of_commute hcomm
  have he_sum : e₁ + e₂ = 2 * c := by
    rw [he₁, he₂, hc]; exact exp_pos_add_exp_neg_eq_two_cos q.re
  have he_diff : (e₁ - e₂) * Complex.I = -(2 * s) := by
    rw [he₁, he₂, hs]; exact exp_pos_sub_exp_neg_mul_I q.re
  have htwo : (2 : ℍ[ℂ]) = ((2 : ℂ) : ℍ[ℂ]) := by norm_cast
  have h2s : ((2 * s : ℂ) : ℍ[ℂ]) = (2 : ℍ[ℂ]) * ((s : ℂ) : ℍ[ℂ]) := by
    rw [Quaternion.coe_mul, htwo]
  have h2sin : ((2 * Complex.sin q.re : ℂ) : ℍ[ℂ]) = (2 : ℍ[ℂ]) * ((s : ℂ) : ℍ[ℂ]) := by
    rw [← hs, h2s]
  have hD_fac :
      D = (x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ])) +
        (2 : ℍ[ℂ]) * ((s : ℂ) : ℍ[ℂ]) * x * v := by
    rw [hD, quad_biquatCos_factor hq, he₁, he₂, hv, h2sin]
  have hcos_q : biquatCos q = ((c : ℂ) : ℍ[ℂ]) - v * ((s : ℂ) : ℍ[ℂ]) := by
    rw [biquatCos_of_vecSq_eq_zero hq, ← hv, hs, hc]
  rw [hcos_q]
  rw [Quaternion.coe_sub] at h3 h4
  refine quad_cos_step hz₁x hz₂x
    (commute_coe_complex s z₁) (commute_coe_complex s z₂)
    (commute_coe_complex e₁ v) (commute_coe_complex e₂ v)
    ((commute_coe_complex e₁ x).sub_left (commute_coe_complex e₂ x))
    (commute_coe_complex s x) (commute_coe_complex s v) hv_comm_x hv_mul
    ?_ ?_ ?_ hD_fac h1 h2 h3 h4
  · rw [← Quaternion.coe_add, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
    congr 1; rw [he_sum]; ring
  · rw [← Quaternion.coe_sub, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
    congr 1
    calc
      (-2⁻¹ * Complex.I) * (e₁ - e₂) = (-2⁻¹) * ((e₁ - e₂) * Complex.I) := by ring
      _ = (-2⁻¹) * (-(2 * s)) := by rw [he_diff]
      _ = (2⁻¹ * 2) * s := by ring
      _ = s := by rw [inv_mul_cancel₀ two_ne_zero, one_mul]
  · rw [← h2s, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
    congr 1; ring

private lemma quad_biquatCos_mul_sin {q x u v y₁ y₂ z₁ z₂ D : ℍ[ℂ]} {e₁ e₂ s c : ℂ}
    (hq : biquatVecSq q = 0) (hx : IsUnit x) (hcomm : Commute q x)
    (hu : u = biquatInv x) (hv : v = biquatVec q)
    (he₁ : e₁ = Complex.exp (Complex.I * q.re))
    (he₂ : e₂ = Complex.exp (-(Complex.I * q.re)))
    (hs : s = Complex.sin q.re) (hc : c = Complex.cos q.re)
    (hy₁ : y₁ = e₁ • u) (hy₂ : y₂ = e₂ • u)
    (hz₁ : z₁ = biquatInv (1 - y₁)) (hz₂ : z₂ = biquatInv (1 - y₂))
    (hD : D = x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1)
    (hroc_pos : ‖e₁‖ * ‖u‖ < 1) (hroc_neg : ‖e₂‖ * ‖u‖ < 1) :
    (((-(2 : ℂ)⁻¹ * Complex.I)) • (z₁ - z₂) +
      ((2 : ℂ)⁻¹) • ((y₁ * z₁ ^ 2 + y₂ * z₂ ^ 2) * v)) * D =
        x * biquatSin q := by
  obtain ⟨hz₁x, hz₂x, h1, h2, h3, h4⟩ :=
    quad_biquatCos_z_pieces hx hu hy₁ hy₂ hz₁ hz₂ hroc_pos hroc_neg
  have hv_sq : v ^ 2 = 0 := by rw [hv, biquatVec_sq, hq, neg_zero, Quaternion.coe_zero]
  have hv_mul : v * v = 0 := by rwa [sq] at hv_sq
  have hv_comm_x : Commute v x := by rw [hv]; exact commute_biquatVec_of_commute hcomm
  have he_sum : e₁ + e₂ = 2 * c := by
    rw [he₁, he₂, hc]; exact exp_pos_add_exp_neg_eq_two_cos q.re
  have he_diff : (e₁ - e₂) * Complex.I = -(2 * s) := by
    rw [he₁, he₂, hs]; exact exp_pos_sub_exp_neg_mul_I q.re
  have htwo : (2 : ℍ[ℂ]) = ((2 : ℂ) : ℍ[ℂ]) := by norm_cast
  have h2s : ((2 * s : ℂ) : ℍ[ℂ]) = (2 : ℍ[ℂ]) * ((s : ℂ) : ℍ[ℂ]) := by
    rw [Quaternion.coe_mul, htwo]
  have h2sin : ((2 * Complex.sin q.re : ℂ) : ℍ[ℂ]) = (2 : ℍ[ℂ]) * ((s : ℂ) : ℍ[ℂ]) := by
    rw [← hs, h2s]
  have hD_fac :
      D = (x - ((e₁ : ℂ) : ℍ[ℂ])) * (x - ((e₂ : ℂ) : ℍ[ℂ])) +
        (2 : ℍ[ℂ]) * ((s : ℂ) : ℍ[ℂ]) * x * v := by
    rw [hD, quad_biquatCos_factor hq, he₁, he₂, hv, h2sin]
  have hsin_q : biquatSin q = ((s : ℂ) : ℍ[ℂ]) + v * ((c : ℂ) : ℍ[ℂ]) := by
    rw [biquatSin_of_vecSq_eq_zero hq, ← hv, hs, hc]
  rw [hsin_q]
  rw [Quaternion.coe_sub] at h3 h4
  refine quad_sin_step hz₁x hz₂x
    (commute_coe_complex s z₁) (commute_coe_complex s z₂)
    (commute_coe_complex e₁ v) (commute_coe_complex e₂ v)
    ((commute_coe_complex e₁ x).sub_left (commute_coe_complex e₂ x))
    (commute_coe_complex s x) (commute_coe_complex s v) (commute_coe_complex c v)
    hv_comm_x hv_mul ?_ ?_ ?_ hD_fac h1 h2 h3 h4
  · rw [← Quaternion.coe_add, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
    congr 1; rw [he_sum]; ring
  · rw [← Quaternion.coe_sub, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
    congr 1
    calc
      (-2⁻¹ * Complex.I) * (e₁ - e₂) = (-2⁻¹) * ((e₁ - e₂) * Complex.I) := by ring
      _ = (-2⁻¹) * (-(2 * s)) := by rw [he_diff]
      _ = (2⁻¹ * 2) * s := by ring
      _ = s := by rw [inv_mul_cancel₀ two_ne_zero, one_mul]
  · rw [← h2s, ← Quaternion.coe_sub, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Quaternion.coe_neg]
    congr 1
    calc
      (-2⁻¹ * Complex.I) * (2 * s) = 2⁻¹ * (-(2 * s)) * Complex.I := by ring
      _ = 2⁻¹ * ((e₁ - e₂) * Complex.I) * Complex.I := by rw [he_diff]
      _ = 2⁻¹ * (e₁ - e₂) * Complex.I ^ 2 := by ring
      _ = -(2⁻¹ * (e₁ - e₂)) := by rw [Complex.I_sq]; ring

/-! ### 3. Null-Vector Z Transforms of `cos(q n)` and `sin(q n)` -/

/-- Eq. (37) / Table 2 Row 6 (`|q̲| = 0` branch): when `q₁² + q₂² + q₃² = 0`, `IsUnit x`,
`Commute q x`, and `‖exp(± i q₀)‖ * ‖x⁻¹‖ < 1`,
`𝒳[cos(q n)](x) = (x² - x cos q) * (x² - 2 x cos q + 1)⁻¹`. -/
theorem example3_2_cos_zTransform_of_vecSq_eq_zero {q x : ℍ[ℂ]}
    (hq : biquatVecSq q = 0) (hx : IsUnit x) (hcomm : Commute q x)
    (hroc_pos : ‖Complex.exp (Complex.I * q.re)‖ * ‖biquatInv x‖ < 1)
    (hroc_neg : ‖Complex.exp (-(Complex.I * q.re))‖ * ‖biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q)) x ∧
      biquatZTransform (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q)) x =
        (x ^ 2 - x * biquatCos q) * biquatInv (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) := by
  have hs := hasSum_biquatCos_vecSq_eq_zero hq hcomm hroc_pos hroc_neg
  have hD := quad_biquatCos_isUnit hq hx hcomm hroc_pos hroc_neg
  have hmul := quad_biquatCos_mul_cos hq hx hcomm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hroc_pos hroc_neg
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, hs.summable⟩, ?_⟩
  rw [biquatZTransform_def, hs.tsum_eq]
  calc
    _ = _ * ((x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) *
          biquatInv (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1)) := by
        rw [mul_biquatInv hD, mul_one]
    _ = (_ * (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1)) *
          biquatInv (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) := by
        rw [← mul_assoc]
    _ = (x ^ 2 - x * biquatCos q) * biquatInv (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) := by
        rw [hmul]

/-- Eq. (38) / Table 2 Row 7 (`|q̲| = 0` branch): when `q₁² + q₂² + q₃² = 0`, `IsUnit x`,
`Commute q x`, and `‖exp(± i q₀)‖ * ‖x⁻¹‖ < 1`,
`𝒳[sin(q n)](x) = (x sin q) * (x² - 2 x cos q + 1)⁻¹`. -/
theorem example3_2_sin_zTransform_of_vecSq_eq_zero {q x : ℍ[ℂ]}
    (hq : biquatVecSq q = 0) (hx : IsUnit x) (hcomm : Commute q x)
    (hroc_pos : ‖Complex.exp (Complex.I * q.re)‖ * ‖biquatInv x‖ < 1)
    (hroc_neg : ‖Complex.exp (-(Complex.I * q.re))‖ * ‖biquatInv x‖ < 1) :
    BiquatZConvergesAt (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) x ∧
      biquatZTransform (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) x =
        (x * biquatSin q) * biquatInv (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) := by
  have hs := hasSum_biquatSin_vecSq_eq_zero hq hcomm hroc_pos hroc_neg
  have hD := quad_biquatCos_isUnit hq hx hcomm hroc_pos hroc_neg
  have hmul := quad_biquatCos_mul_sin hq hx hcomm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hroc_pos hroc_neg
  refine ⟨biquatZConvergesAt_iff.mpr ⟨hx, hs.summable⟩, ?_⟩
  rw [biquatZTransform_def, hs.tsum_eq]
  calc
    _ = _ * ((x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) *
          biquatInv (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1)) := by
        rw [mul_biquatInv hD, mul_one]
    _ = (_ * (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1)) *
          biquatInv (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) := by
        rw [← mul_assoc]
    _ = (x * biquatSin q) * biquatInv (x ^ 2 - (2 : ℍ[ℂ]) * x * biquatCos q + 1) := by
        rw [hmul]

/-! ### 4. Counterexamples for Example 3.2 Errata -/

/-- Counterexample to the one-sided ROC condition `‖x‖ > ‖p‖` on line 635 of `arXiv:2108.02975v1`:
for `q = biquatI` (`ω = 1`, `u = biquatI`) and `x = (1 : ℂ)`, `‖exp(u q)‖ = e⁻¹ < 1 = ‖x‖`, yet
`‖exp(-u q)‖ = e > 1` and `biquatCos(i n)` fails to converge at `x = 1`. -/
theorem example3_2_roc_counterexample :
    let q : ℍ[ℂ] := biquatI
    let u : ℍ[ℂ] := biquatI
    let x : ℂ := 1
    biquatVecSq q = 1 ^ 2 ∧
      u ^ 2 = -1 ∧
      Commute u q ∧
      ‖biquatExp (u * q)‖ < ‖x‖ ∧
      1 < ‖biquatExp (-(u * q))‖ ∧
      ¬ BiquatZConvergesAt (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * q)) (x : ℍ[ℂ]) := by
  dsimp only
  let q : ℍ[ℂ] := biquatI
  have hsq : biquatVecSq q = 1 ^ 2 := by rw [biquatVecSq_eq]; simp [q]
  have huq : biquatI * q = ((-1 : ℂ) : ℍ[ℂ]) := by ext <;> simp [q]
  have hpos : ‖biquatExp (biquatI * q)‖ < ‖(1 : ℂ)‖ := by
    rw [huq, biquatExp_coe_complex, norm_coe_complex, Complex.norm_exp, Complex.neg_re,
      Complex.one_re, norm_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hneg : 1 < ‖biquatExp (-(biquatI * q))‖ := by
    rw [huq, ← Quaternion.coe_neg, neg_neg, biquatExp_coe_complex, norm_coe_complex,
      Complex.norm_exp, Complex.one_re]
    exact Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨hsq, biquatI_sq, Commute.refl biquatI, hpos, hneg, ?_⟩
  intro hconv
  have hsum : Summable fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * biquatI) := by
    have hs := hconv.summable
    refine hs.congr fun n ↦ ?_
    rw [Quaternion.coe_one, biquatInv_one, one_pow, mul_one]
  have hlim : Tendsto (fun n : ℕ ↦ biquatCos ((n : ℍ[ℂ]) * biquatI)) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have hre_lim :
      Tendsto (fun n : ℕ ↦ (biquatCos ((n : ℍ[ℂ]) * biquatI)).re) atTop (nhds 0) := by
    simpa using ((tendsto_biquat_iff_coords _ _).mp hlim).1
  have hterm_ge (n : ℕ) : (1 : ℝ) ≤ ((biquatCos ((n : ℍ[ℂ]) * biquatI)).re).re := by
    have hcomm_n : Commute biquatI ((n : ℍ[ℂ]) * biquatI) :=
      (commute_coe_complex (n : ℂ) biquatI).symm.mul_right (Commute.refl biquatI)
    have hprod_n : biquatI * ((n : ℍ[ℂ]) * biquatI) = (((n : ℂ) * (-1 : ℂ) : ℂ) : ℍ[ℂ]) := by
      rw [← Quaternion.coe_natCast n, ← mul_assoc,
        (commute_coe_complex (n : ℂ) biquatI).symm.eq, mul_assoc,
        ← sq, biquatI_sq, ← Quaternion.coe_one, ← Quaternion.coe_neg, ← Quaternion.coe_mul]
    rw [biquatCos_eq_half_add_biquatExp hcomm_n biquatI_sq, hprod_n, ← Quaternion.coe_neg,
      biquatExp_coe_complex, biquatExp_coe_complex, ← Quaternion.coe_add,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, Quaternion.re_coe]
    rw [show (2 : ℂ)⁻¹ *
          (Complex.exp ((n : ℂ) * (-1 : ℂ)) + Complex.exp (-((n : ℂ) * (-1 : ℂ)))) =
        (((2 : ℝ)⁻¹ * (Real.exp (-(n : ℝ)) + Real.exp (n : ℝ)) : ℝ) : ℂ) by
      push_cast; rw [mul_neg_one, neg_neg], Complex.ofReal_re]
    have h1 : -(n : ℝ) + 1 ≤ Real.exp (-(n : ℝ)) := Real.add_one_le_exp _
    have h2 : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := Real.add_one_le_exp _
    linarith
  have hre_re_lim :
      Tendsto (fun n : ℕ ↦ ((biquatCos ((n : ℍ[ℂ]) * biquatI)).re).re) atTop (nhds 0) :=
    (Complex.continuous_re.tendsto 0).comp hre_lim
  have hge1 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto' (tendsto_const_nhds.sub hre_re_lim)
      (fun n ↦ sub_nonpos.mpr (hterm_ge n)) |> fun h ↦ by linarith
  norm_num at hge1

/-- Counterexample to the claim on line 617 of `arXiv:2108.02975v1` that `|q̲| = 0` reduces
to the classical complex Z transform: for the nonzero null vector
`q = biquatI + Complex.I • biquatJ` (`q₀ = 0`, `q₁² + q₂² + q₃² = 0`), `sin(q n) = n • q` is
non-scalar with Z transform `(2 : ℍ[ℂ]) * q` at `x = 2`, whereas `sin(q₀ n) = 0`. -/
theorem example3_2_null_vector_non_classical :
    let q : ℍ[ℂ] := biquatI + (Complex.I : ℂ) • biquatJ
    let x : ℂ := 2
    biquatVecSq q = 0 ∧
      q.re = 0 ∧
      biquatSin ((1 : ℍ[ℂ]) * q) ≠ biquatSin ((q.re : ℂ) : ℍ[ℂ]) ∧
      biquatZTransform (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) (x : ℍ[ℂ]) =
        (2 : ℍ[ℂ]) * q := by
  dsimp only
  let q : ℍ[ℂ] := biquatI + (Complex.I : ℂ) • biquatJ
  have hq_re : q.re = 0 := by simp [q]
  have hq_vec : biquatVec q = q := by
    ext <;> simp [q]
  have hsq : biquatVecSq q = 0 := by
    rw [biquatVecSq_eq]; simp [q, Complex.I_sq]
  have hsin_n (n : ℕ) : biquatSin ((n : ℍ[ℂ]) * q) = (n : ℍ[ℂ]) * q := by
    rw [biquatSin_mul_nat_of_vecSq_eq_zero hsq n, hq_re, mul_zero, Complex.sin_zero,
      Complex.cos_zero, Quaternion.coe_zero, Quaternion.coe_one, zero_add, mul_one, hq_vec]
  have hsin1 : biquatSin ((1 : ℍ[ℂ]) * q) = q := by
    have h1q : (1 : ℍ[ℂ]) * q = ((1 : ℕ) : ℍ[ℂ]) * q := by rw [Nat.cast_one]
    rw [h1q, hsin_n 1, Nat.cast_one, one_mul]
  have hsin0 : biquatSin ((q.re : ℂ) : ℍ[ℂ]) = 0 := by
    rw [hq_re, biquatSin_coe_complex, Complex.sin_zero, Quaternion.coe_zero]
  have hne : biquatSin ((1 : ℍ[ℂ]) * q) ≠ biquatSin ((q.re : ℂ) : ℍ[ℂ]) := by
    rw [hsin1, hsin0]
    intro h0
    have him := congrArg QuaternionAlgebra.imI h0
    simp [q] at him
  have hz :
      biquatZTransform (fun n : ℕ ↦ biquatSin ((n : ℍ[ℂ]) * q)) ((2 : ℂ) : ℍ[ℂ]) =
        (2 : ℍ[ℂ]) * q := by
    simp_rw [hsin_n]
    have hnat := example3_1_nat_complex (x := 2) (by rw [Complex.norm_ofNat]; norm_num)
    have hlin := biquatZTransform_mul_right (commute_coe_complex 2 q).symm hnat.1
    rw [hlin.2, hnat.2]
    have h2 : (((2 : ℂ) * ((2 : ℂ) - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ]) = (2 : ℍ[ℂ]) := by
      congr 1; norm_num
    rw [h2]
  exact ⟨hsq, hq_re, hne, hz⟩

end Papers.arxiv_2108_02975
