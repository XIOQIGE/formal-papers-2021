module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2102_00445.Sec3DiagElim

/-!
# Section 3: Diagonal Specializations, Perimeter OGF, and `DualNumber` Level Moment

Diagonal specializations $G(1; x, x, q, q)$, $G(1; x, x, 0, 0)$ (connected to `Combinatorics.ogf`
by `rowSemiPerim` and `polyominoPerimeter`), and $\left.\frac{d}{dq} G(1; x, x, q, q)\right|_{q=1}$
via `DualNumber ℚ` (`main.tex` lines 631–657), proved in Lean with standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid
open scoped PowerSeries Papers.arxiv_2102_00445

/-! ### 1. Closed-Form Diagonal $G(1; x, x, q_0, q_0)$ and Carlitz Perimeter OGF -/

/-- Universal diagonal formula (`main.tex` lines 631–643) for $G(1; x, x, q_0, q_0)$ in `R⟦X⟧`
over any commutative $\mathbb{Q}$-algebra `R` with invertible `2` and any parameter `q₀ : R`. -/
theorem sec3_G_diag_qq_alg {R : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)] (q₀ : R) :
    diagMap (sec3EvalPQAlg q₀ q₀) G_series =
      PowerSeries.X ^ 2 * sec3DiagA q₀ *
          PowerSeries.invOfUnit (sec3DiagP1 q₀ ^ 2 * sec3DiagP2 q₀ ^ 2) 1 -
        PowerSeries.X ^ 4 * sec3DiagB q₀ ^ 2 *
          PowerSeries.invOfUnit
            (sec3DiagP1 q₀ * sec3DiagP2 q₀ *
              PowerSeries.posSqrt (sec3DiagP1 q₀ * sec3DiagP2 q₀)) 1 := by
  let ev : Polynomial ℚ →ₐ[ℚ] R := Polynomial.aeval q₀
  have hcomp : ∀ S : BivSeries, PowerSeries.map ev.toRingHom
      (diagMap (sec3EvalPQAlg Polynomial.X Polynomial.X) S) =
      diagMap (sec3EvalPQAlg q₀ q₀) S := fun S ↦ by
    have hev : ev.toRingHom.comp (sec3EvalPQAlg Polynomial.X Polynomial.X) =
        sec3EvalPQAlg q₀ q₀ := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp [sec3EvalPQAlg_def, ev]) fun b ↦ ?_
      cases b <;> simp [sec3EvalPQAlg_def, ev]
    ext n; simp only [PowerSeries.coeff_map, coeff_diagMap, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ RingHom.congr_fun hev _
  have hC : PowerSeries.map ev.toRingHom (PowerSeries.C (Polynomial.X : Polynomial ℚ)) =
      PowerSeries.C q₀ := by simp [ev]
  have hP1m : PowerSeries.map ev.toRingHom (sec3DiagP1 (Polynomial.X : Polynomial ℚ)) =
      sec3DiagP1 q₀ := by
    rw [sec3DiagP1_def, sec3DiagP1_def]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X, hC]
  have hP2m : PowerSeries.map ev.toRingHom (sec3DiagP2 (Polynomial.X : Polynomial ℚ)) =
      sec3DiagP2 q₀ := by
    rw [sec3DiagP2_def, sec3DiagP2_def]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X, hC]
  have hAm : PowerSeries.map ev.toRingHom (sec3DiagA (Polynomial.X : Polynomial ℚ)) =
      sec3DiagA q₀ := by
    rw [sec3DiagA_def, sec3DiagA_def]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X, hC]
  have hBm : PowerSeries.map ev.toRingHom (sec3DiagB (Polynomial.X : Polynomial ℚ)) =
      sec3DiagB q₀ := by
    rw [sec3DiagB_def, sec3DiagB_def]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X, hC]
  have hP12c : PowerSeries.constantCoeff (sec3DiagP1 q₀ * sec3DiagP2 q₀) = 1 := by
    rw [map_mul, constantCoeff_sec3DiagP1, constantCoeff_sec3DiagP2, mul_one]
  have hcl := congrArg (PowerSeries.map ev.toRingHom) sec3_diag_G_univ_cleared
  simp only [map_sub, map_mul, map_pow, PowerSeries.map_X, hP1m, hP2m, hAm, hBm, hcomp,
    PowerSeries.map_posSqrt ev.toRingHom _] at hcl
  set P1 := sec3DiagP1 q₀; set P2 := sec3DiagP2 q₀; set s := PowerSeries.posSqrt (P1 * P2)
  have hcD : PowerSeries.constantCoeff (P1 ^ 2 * P2 ^ 2) = ((1 : Rˣ) : R) := by
    rw [Units.val_one, map_mul, map_pow, map_pow, constantCoeff_sec3DiagP1,
      constantCoeff_sec3DiagP2, one_pow, mul_one]
  have hcS : PowerSeries.constantCoeff (P1 * P2 * s) = ((1 : Rˣ) : R) := by
    rw [Units.val_one, map_mul, map_mul, constantCoeff_sec3DiagP1, constantCoeff_sec3DiagP2,
      PowerSeries.constantCoeff_posSqrt, mul_one, mul_one]
  have hinvD := PowerSeries.mul_invOfUnit (P1 ^ 2 * P2 ^ 2) 1 hcD
  have hinvS := PowerSeries.mul_invOfUnit (P1 * P2 * s) 1 hcS
  have hs2 : s ^ 2 = P1 * P2 := PowerSeries.posSqrt_sq hP12c
  have hGmul : P1 ^ 2 * P2 ^ 2 * (P1 * P2 * s) * diagMap (sec3EvalPQAlg q₀ q₀) G_series =
      P1 ^ 2 * P2 ^ 2 * (P1 * P2 * s) *
        (PowerSeries.X ^ 2 * sec3DiagA q₀ * PowerSeries.invOfUnit (P1 ^ 2 * P2 ^ 2) 1 -
          PowerSeries.X ^ 4 * sec3DiagB q₀ ^ 2 * PowerSeries.invOfUnit (P1 * P2 * s) 1) := by
    linear_combination (P1 * P2 * s) * hcl -
      (PowerSeries.X ^ 2 * sec3DiagA q₀ * (P1 * P2 * s)) * hinvD +
      (PowerSeries.X ^ 4 * sec3DiagB q₀ ^ 2 * P1 ^ 2 * P2 ^ 2) * hinvS -
      (PowerSeries.X ^ 4 * sec3DiagB q₀ ^ 2 * P1 * P2) * hs2
  have h1 : (P1 ^ 2 * P2 ^ 2 * (P1 * P2 * s)) *
      (PowerSeries.invOfUnit (P1 ^ 2 * P2 ^ 2) 1 * PowerSeries.invOfUnit (P1 * P2 * s) 1) = 1 := by
    linear_combination (P1 * P2 * s * PowerSeries.invOfUnit (P1 * P2 * s) 1) * hinvD + hinvS
  linear_combination (PowerSeries.invOfUnit (P1 ^ 2 * P2 ^ 2) 1 *
      PowerSeries.invOfUnit (P1 * P2 * s) 1) * hGmul -
    diagMap (sec3EvalPQAlg q₀ q₀) G_series * h1 +
    (PowerSeries.X ^ 2 * sec3DiagA q₀ * PowerSeries.invOfUnit (P1 ^ 2 * P2 ^ 2) 1 -
      PowerSeries.X ^ 4 * sec3DiagB q₀ ^ 2 * PowerSeries.invOfUnit (P1 * P2 * s) 1) * h1

/-- Diagonal generating function $G(1; X, X, q_0, q_0)$ in `ℚ⟦X⟧` (`main.tex` lines 631–643) for
every rational parameter $q_0 \in \mathbb{Q}$. -/
theorem sec3_G_diag_qq (q₀ : ℚ) :
    diagEval q₀ q₀ G_series =
      PowerSeries.X ^ 2 * sec3DiagA q₀ * (sec3DiagP1 q₀ ^ 2 * sec3DiagP2 q₀ ^ 2)⁻¹ -
        PowerSeries.X ^ 4 * sec3DiagB q₀ ^ 2 *
          (sec3DiagP1 q₀ * sec3DiagP2 q₀ *
            PowerSeries.posSqrt (sec3DiagP1 q₀ * sec3DiagP2 q₀))⁻¹ := by
  have heq : evalPQ q₀ q₀ = sec3EvalPQAlg q₀ q₀ := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp [evalPQ_def, sec3EvalPQAlg_def]) fun b ↦ ?_
    cases b <;> simp [evalPQ_def, sec3EvalPQAlg_def]
  have hinv : ∀ f : ℚ⟦X⟧, PowerSeries.constantCoeff f = 1 → PowerSeries.invOfUnit f 1 = f⁻¹ :=
    fun f hf ↦ by
      have h1 := PowerSeries.mul_invOfUnit f 1 (by simpa using hf)
      have h2 := PowerSeries.inv_mul_cancel f (by rw [hf]; exact one_ne_zero)
      linear_combination f⁻¹ * h1 - PowerSeries.invOfUnit f 1 * h2
  rw [diagEval_def, heq, sec3_G_diag_qq_alg q₀,
    hinv _ (by simp [constantCoeff_sec3DiagP1, constantCoeff_sec3DiagP2]),
    hinv _ (by simp [constantCoeff_sec3DiagP1, constantCoeff_sec3DiagP2])]

/-- Semi-perimeter OGF $G(1; X, X, 0, 0)$ of convex Carlitz polyominoes (`main.tex` line 645),
connected directly to `Combinatorics.ogf ℚ (fun ν : ConvexCarlitz ↦ rowSemiPerim ν.1)`. -/
theorem sec3_G_diag_00 :
    Combinatorics.ogf ℚ (fun ν : ConvexCarlitz ↦ rowSemiPerim ν.1) =
      PowerSeries.X ^ 2 * (PowerSeries.X ^ 8 - 3 * PowerSeries.X ^ 7 + 4 * PowerSeries.X ^ 5 +
          3 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 3 - 3 * PowerSeries.X + 1) *
          ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1) ^ 2 *
            (PowerSeries.X ^ 2 + PowerSeries.X + 1) ^ 2)⁻¹ -
        PowerSeries.X ^ 4 * (PowerSeries.X ^ 2 - PowerSeries.X - 1) ^ 2 *
          ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1) *
            (PowerSeries.X ^ 2 + PowerSeries.X + 1) *
            PowerSeries.posSqrt ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1) *
              (PowerSeries.X ^ 2 + PowerSeries.X + 1)))⁻¹ := by
  rw [← diagEval_zero_zero_G_series, sec3_G_diag_qq 0]
  have hP1 : sec3DiagP1 (0 : ℚ) = PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1 := by
    rw [sec3DiagP1_def, map_zero]; ring
  have hP2 : sec3DiagP2 (0 : ℚ) = PowerSeries.X ^ 2 + PowerSeries.X + 1 := by
    rw [sec3DiagP2_def, map_zero]; ring
  have hA : sec3DiagA (0 : ℚ) = PowerSeries.X ^ 8 - 3 * PowerSeries.X ^ 7 +
      4 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 3 -
      3 * PowerSeries.X + 1 := by rw [sec3DiagA_def, map_zero]; ring
  have hB : sec3DiagB (0 : ℚ) ^ 2 = (PowerSeries.X ^ 2 - PowerSeries.X - 1) ^ 2 := by
    rw [sec3DiagB_def, map_zero]; ring
  rw [hP1, hP2, hA, hB]

/-- Perimeter OGF $G(1; X^2, X^2, 0, 0)$ of convex Carlitz polyominoes (`main.tex` lines 646–647),
connected directly to `Combinatorics.ogf ℚ (fun ν : ConvexCarlitz ↦ polyominoPerimeter ν.1)`. -/
theorem sec3_G_perim_00 :
    Combinatorics.ogf ℚ (fun ν : ConvexCarlitz ↦ polyominoPerimeter ν.1) =
      PowerSeries.X ^ 4 * (PowerSeries.X ^ 16 - 3 * PowerSeries.X ^ 14 + 4 * PowerSeries.X ^ 10 +
          3 * PowerSeries.X ^ 8 + 4 * PowerSeries.X ^ 6 - 3 * PowerSeries.X ^ 2 + 1) *
          ((PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 2 + 1) ^ 2 *
            (PowerSeries.X ^ 4 + PowerSeries.X ^ 2 + 1) ^ 2)⁻¹ -
        PowerSeries.X ^ 8 * (PowerSeries.X ^ 4 - PowerSeries.X ^ 2 - 1) ^ 2 *
          ((PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 2 + 1) *
            (PowerSeries.X ^ 4 + PowerSeries.X ^ 2 + 1) *
            PowerSeries.posSqrt ((PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 2 + 1) *
              (PowerSeries.X ^ 4 + PowerSeries.X ^ 2 + 1)))⁻¹ := by
  have hc0 : ∀ f : ℚ⟦X⟧, PowerSeries.constantCoeff f = 1 →
      PowerSeries.constantCoeff (PowerSeries.expand 2 (by norm_num) f) = 1 := fun f hf ↦ by
    simpa [PowerSeries.constantCoeff_expand] using hf
  have hexp_inv : ∀ f : ℚ⟦X⟧, PowerSeries.constantCoeff f = 1 →
      PowerSeries.expand 2 (by norm_num) f⁻¹ = (PowerSeries.expand 2 (by norm_num) f)⁻¹ := by
    intro f hf
    have h1 := congrArg (PowerSeries.expand 2 (by norm_num))
      (PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero))
    rw [map_mul, map_one] at h1
    have h2 := PowerSeries.inv_mul_cancel (PowerSeries.expand 2 (by norm_num) f)
      (by rw [hc0 f hf]; exact one_ne_zero)
    linear_combination (PowerSeries.expand 2 (by norm_num) f)⁻¹ * h1 -
      PowerSeries.expand 2 (by norm_num) f⁻¹ * h2
  have hexp_sqrt : ∀ f : ℚ⟦X⟧, PowerSeries.constantCoeff f = 1 →
      PowerSeries.expand 2 (by norm_num) (PowerSeries.posSqrt f) =
        PowerSeries.posSqrt (PowerSeries.expand 2 (by norm_num) f) := fun f hf ↦
    PowerSeries.eq_posSqrt_of_sq_eq
      (by simp [PowerSeries.constantCoeff_expand])
      (by rw [← map_pow, PowerSeries.posSqrt_sq hf])
  have hc_d : PowerSeries.constantCoeff
      ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1 : ℚ⟦X⟧) ^ 2 *
        (PowerSeries.X ^ 2 + PowerSeries.X + 1) ^ 2) = 1 := by simp
  have hc_r : PowerSeries.constantCoeff
      ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1 : ℚ⟦X⟧) *
        (PowerSeries.X ^ 2 + PowerSeries.X + 1)) = 1 := by simp
  have hc_s : PowerSeries.constantCoeff
      ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1 : ℚ⟦X⟧) *
        (PowerSeries.X ^ 2 + PowerSeries.X + 1) *
        PowerSeries.posSqrt ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1) *
          (PowerSeries.X ^ 2 + PowerSeries.X + 1))) = 1 := by
    simp
  have h := congrArg (PowerSeries.expand 2 (by norm_num)) sec3_G_diag_00
  rw [← diagEval_zero_zero_G_series, expand_two_diagEval_zero_zero_G_series] at h
  simp only [map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, PowerSeries.expand_X,
    hexp_inv _ hc_d, hexp_inv _ hc_s, hexp_sqrt _ hc_r] at h
  have h1 : (PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ 2 * ((PowerSeries.X ^ 2) ^ 8 -
      3 * (PowerSeries.X ^ 2) ^ 7 + 4 * (PowerSeries.X ^ 2) ^ 5 + 3 * (PowerSeries.X ^ 2) ^ 4 +
      4 * (PowerSeries.X ^ 2) ^ 3 - 3 * PowerSeries.X ^ 2 + 1) =
      PowerSeries.X ^ 4 * (PowerSeries.X ^ 16 - 3 * PowerSeries.X ^ 14 + 4 * PowerSeries.X ^ 10 +
        3 * PowerSeries.X ^ 8 + 4 * PowerSeries.X ^ 6 - 3 * PowerSeries.X ^ 2 + 1) := by ring
  have h2 : ((PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ 2 - 3 * PowerSeries.X ^ 2 + 1) ^ 2 *
      ((PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 2 + 1) ^ 2 =
      (PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 2 + 1) ^ 2 *
        (PowerSeries.X ^ 4 + PowerSeries.X ^ 2 + 1) ^ 2 := by ring
  have h3 : (PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ 4 *
      ((PowerSeries.X ^ 2) ^ 2 - PowerSeries.X ^ 2 - 1) ^ 2 =
      PowerSeries.X ^ 8 * (PowerSeries.X ^ 4 - PowerSeries.X ^ 2 - 1) ^ 2 := by ring
  have h4 : ((PowerSeries.X ^ 2 : ℚ⟦X⟧) ^ 2 - 3 * PowerSeries.X ^ 2 + 1) *
      ((PowerSeries.X ^ 2) ^ 2 + PowerSeries.X ^ 2 + 1) =
      (PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 2 + 1) *
        (PowerSeries.X ^ 4 + PowerSeries.X ^ 2 + 1) := by ring
  rw [h, h1, h2, h3, h4]

/-! ### 2. `DualNumber` Total Level Moment $\left.\frac{d}{dq} G(1; x, x, q, q)\right|_{q=1}$ -/

private noncomputable def sec3DualFst : (DualNumber ℚ)⟦X⟧ →+* ℚ⟦X⟧ :=
  PowerSeries.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom

private noncomputable def sec3DualSnd (S : (DualNumber ℚ)⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ TrivSqZeroExt.snd (PowerSeries.coeff n S)

private lemma sec3DualSnd_add (A B : (DualNumber ℚ)⟦X⟧) :
    sec3DualSnd (A + B) = sec3DualSnd A + sec3DualSnd B := by ext n; simp [sec3DualSnd]

private lemma sec3DualSnd_sub (A B : (DualNumber ℚ)⟦X⟧) :
    sec3DualSnd (A - B) = sec3DualSnd A - sec3DualSnd B := by ext n; simp [sec3DualSnd]

private lemma sec3DualSnd_mul (A B : (DualNumber ℚ)⟦X⟧) :
    sec3DualSnd (A * B) =
      sec3DualFst A * sec3DualSnd B + sec3DualSnd A * sec3DualFst B := by
  ext n; simp only [sec3DualSnd, sec3DualFst, PowerSeries.coeff_mk, map_add,
    PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum, DualNumber.snd_mul, PowerSeries.coeff_map,
    Finset.sum_add_distrib]; rfl

private lemma sec3_dual_inv_spec {A D : (DualNumber ℚ)⟦X⟧} {a₀ a₁ : ℚ⟦X⟧}
    (hA : A = PowerSeries.map (algebraMap ℚ (DualNumber ℚ)) a₀ +
      PowerSeries.map (algebraMap ℚ (DualNumber ℚ)) a₁ * PowerSeries.C DualNumber.eps)
    (hAD : A * D = 1) :
    a₀ * sec3DualFst D = 1 ∧ a₀ * sec3DualSnd D + a₁ * sec3DualFst D = 0 := by
  have hin : ∀ f : ℚ⟦X⟧, sec3DualFst (PowerSeries.map (algebraMap ℚ (DualNumber ℚ)) f) = f ∧
      sec3DualSnd (PowerSeries.map (algebraMap ℚ (DualNumber ℚ)) f) = 0 := fun f ↦
    ⟨by ext n; simp [sec3DualFst, Algebra.algebraMap_eq_smul_one],
      by ext n; simp [sec3DualSnd, Algebra.algebraMap_eq_smul_one]⟩
  have hf1 : sec3DualFst A = a₀ := by
    rw [hA, map_add, map_mul, (hin a₀).1]; simp [sec3DualFst]
  have hs1 : sec3DualSnd A = a₁ := by
    have hse : sec3DualSnd (PowerSeries.C DualNumber.eps) = 1 := by
      ext n; simp [sec3DualSnd, PowerSeries.coeff_C, PowerSeries.coeff_one]; split_ifs <;> simp
    have hfe : sec3DualFst (PowerSeries.C DualNumber.eps) = 0 := by simp [sec3DualFst]
    rw [hA, sec3DualSnd_add, (hin a₀).2, zero_add, sec3DualSnd_mul, (hin a₁).1, (hin a₁).2, hse,
      hfe, mul_one, zero_mul, add_zero]
  have hf := congrArg sec3DualFst hAD; rw [map_mul, hf1, map_one] at hf
  have hs := congrArg sec3DualSnd hAD
  have hs_one : sec3DualSnd 1 = 0 := by
    ext n; simp [sec3DualSnd, PowerSeries.coeff_one]; split_ifs <;> simp
  rw [sec3DualSnd_mul, hf1, hs1, hs_one] at hs
  exact ⟨hf, hs⟩

private lemma one_add_eps_pow {R : Type*} [CommRing R] {e : R} (he : e ^ 2 = 0) :
    ∀ k : ℕ, (1 + e) ^ k = 1 + (k : R) * e
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, one_add_eps_pow he k, Nat.cast_add, Nat.cast_one]
    linear_combination (k : R) * he

/-- Invertibility of `2` in `DualNumber ℚ` for `PowerSeries.posSqrt`. -/
noncomputable local instance instInvertibleTwoDualRat : Invertible (2 : DualNumber ℚ) where
  invOf := algebraMap ℚ (DualNumber ℚ) (1 / 2)
  invOf_mul_self := by
    rw [show (2 : DualNumber ℚ) = algebraMap ℚ (DualNumber ℚ) 2 by simp [map_ofNat], ← map_mul,
      show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]
  mul_invOf_self := by
    rw [show (2 : DualNumber ℚ) = algebraMap ℚ (DualNumber ℚ) 2 by simp [map_ofNat], ← map_mul,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]

/-- Total level moment generating function $\left.\frac{d}{dq} G(1; x, x, q, q)\right|_{q=1}$
(`main.tex` lines 653–657), connected directly to `TrivSqZeroExt.snd` of `diagEvalDual G_series`. -/
theorem sec3_dual_level_moment_eq :
    PowerSeries.mk (fun n ↦ TrivSqZeroExt.snd (PowerSeries.coeff n (diagEvalDual G_series))) =
      2 * PowerSeries.X ^ 3 * (16 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 3 +
          10 * PowerSeries.X ^ 2 - 5 * PowerSeries.X + 1) * ((1 - 4 * PowerSeries.X) ^ 3)⁻¹ +
        4 * PowerSeries.X ^ 4 * (4 * PowerSeries.X ^ 2 - 1) *
          ((1 - 4 * PowerSeries.X) ^ 2 * PowerSeries.posSqrt (1 - 4 * PowerSeries.X))⁻¹ := by
  let X : ℚ⟦X⟧ := PowerSeries.X; let XD : (DualNumber ℚ)⟦X⟧ := PowerSeries.X
  let epsX : (DualNumber ℚ)⟦X⟧ := PowerSeries.C DualNumber.eps
  let iQ : ℚ⟦X⟧ →+* (DualNumber ℚ)⟦X⟧ := PowerSeries.map (algebraMap ℚ (DualNumber ℚ))
  have heps2 : epsX ^ 2 = 0 := by rw [sq, ← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hsnd_eps : sec3DualSnd epsX = 1 := by
    ext n; simp [sec3DualSnd, epsX, PowerSeries.coeff_C, PowerSeries.coeff_one]
    split_ifs <;> simp
  have hin : ∀ f : ℚ⟦X⟧, sec3DualFst (iQ f) = f ∧ sec3DualSnd (iQ f) = 0 := fun f ↦
    ⟨by ext n; simp [sec3DualFst, iQ, Algebra.algebraMap_eq_smul_one],
      by ext n; simp [sec3DualSnd, iQ, Algebra.algebraMap_eq_smul_one]⟩
  have hsnd_poly : ∀ a b : ℚ⟦X⟧, sec3DualSnd (iQ a + iQ b * epsX) = b := fun a b ↦ by
    have hfe : sec3DualFst epsX = 0 := by simp [sec3DualFst, epsX]
    rw [sec3DualSnd_add, (hin a).2, zero_add, sec3DualSnd_mul, (hin b).1, (hin b).2, hsnd_eps,
      hfe, mul_one, zero_mul, add_zero]
  have hfst_poly : ∀ a b : ℚ⟦X⟧, sec3DualFst (iQ a + iQ b * epsX) = a := fun a b ↦ by
    have hfe : sec3DualFst epsX = 0 := by simp [sec3DualFst, epsX]
    rw [map_add, map_mul, (hin a).1, hfe, mul_zero, add_zero]
  have hevDual : evalPQDual = sec3EvalPQAlg (1 + DualNumber.eps) (1 + DualNumber.eps) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp [evalPQDual_def, sec3EvalPQAlg_def]) fun b ↦ ?_
    cases b <;> simp [evalPQDual_def, sec3EvalPQAlg_def]
  have hG := sec3_G_diag_qq_alg (1 + DualNumber.eps : DualNumber ℚ)
  rw [← hevDual, ← diagEvalDual_def] at hG
  let qD : DualNumber ℚ := 1 + DualNumber.eps
  let P1 := sec3DiagP1 qD; let P2 := sec3DiagP2 qD; let sD := PowerSeries.posSqrt (P1 * P2)
  let D1 := PowerSeries.invOfUnit (P1 ^ 2 * P2 ^ 2) 1
  let D2 := PowerSeries.invOfUnit (P1 * P2 * sD) 1
  have hqC : PowerSeries.C qD = 1 + epsX := by simp [qD, epsX]
  have hiX : iQ X = XD := PowerSeries.map_X _
  have hiQ_sq : ∀ a b : ℚ⟦X⟧,
      (iQ a + iQ b * epsX) ^ 2 = iQ (a ^ 2) + iQ (2 * a * b) * epsX := fun a b ↦ by
    rw [add_sq, map_pow, mul_pow, ← map_pow, map_mul, map_mul, map_ofNat]
    linear_combination iQ b ^ 2 * heps2
  have hSD : P1 * P2 = iQ (1 - 4 * X) + iQ (-2 * X * (2 - 4 * X)) * epsX := by
    dsimp only [P1, P2]; rw [sec3DiagP1_def, sec3DiagP2_def, hqC, one_add_eps_pow heps2 2]
    simp only [iQ, map_sub, map_mul, map_neg, map_one, map_ofNat, hiX]
    linear_combination (4 * XD ^ 2) * heps2
  have hSD2 : P1 ^ 2 * P2 ^ 2 =
      iQ ((1 - 4 * X) ^ 2) + iQ (-4 * X * (1 - 4 * X) * (2 - 4 * X)) * epsX := by
    rw [show P1 ^ 2 * P2 ^ 2 = (P1 * P2) ^ 2 by ring, hSD, hiQ_sq]
    rw [show 2 * (1 - 4 * X) * (-2 * X * (2 - 4 * X)) = -4 * X * (1 - 4 * X) * (2 - 4 * X) by
      ring]
  have heps_ge2 : ∀ k : ℕ, epsX ^ (k + 2) = 0 := fun k ↦ by
    rw [pow_add, mul_comm, heps2, zero_mul]
  have hAD : XD ^ 2 * sec3DiagA qD =
      iQ (X ^ 2 * (1 - 6 * X + 11 * X ^ 2 - 4 * X ^ 3)) +
        iQ (X ^ 2 * (-6 * X + 30 * X ^ 2 - 44 * X ^ 3 + 8 * X ^ 4)) * epsX := by
    rw [sec3DiagA_def, hqC]
    simp_rw [show 1 + epsX - 1 = epsX by ring]
    have hpow := one_add_eps_pow heps2
    rw [hpow 2, hpow 3, hpow 4, hpow 5]
    simp only [iQ, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat, hiX]
    rw [← sub_eq_zero]; ring_nf
    simp only [show epsX ^ 2 = 0 from heps2,
      show epsX ^ 3 = 0 from heps_ge2 1, show epsX ^ 4 = 0 from heps_ge2 2,
      show epsX ^ 5 = 0 from heps_ge2 3, show epsX ^ 6 = 0 from heps_ge2 4,
      show epsX ^ 7 = 0 from heps_ge2 5, show epsX ^ 8 = 0 from heps_ge2 6,
      mul_zero, zero_mul, add_zero, sub_zero]
    ring
  have hBD : XD ^ 4 * sec3DiagB qD ^ 2 = iQ (4 * X ^ 4) + iQ (4 * X ^ 4 * (1 - 2 * X)) * epsX := by
    rw [sec3DiagB_def, hqC]
    have hpow := one_add_eps_pow heps2
    rw [hpow 2, hpow 3]
    simp only [iQ, map_sub, map_mul, map_pow, map_one, map_ofNat, hiX]
    rw [← sub_eq_zero]; ring_nf
    simp only [show epsX ^ 2 = 0 from heps2, mul_zero, zero_mul, add_zero, sub_zero]
    ring
  let s0 : ℚ⟦X⟧ := PowerSeries.posSqrt (1 - 4 * X)
  have hs0_sq : s0 ^ 2 = 1 - 4 * X := PowerSeries.posSqrt_sq (by simp [X])
  have hP12c : PowerSeries.constantCoeff (P1 * P2) = 1 := by
    rw [map_mul, constantCoeff_sec3DiagP1, constantCoeff_sec3DiagP2, mul_one]
  have hfst_sD : sec3DualFst sD = s0 := by
    have h1 := PowerSeries.map_posSqrt (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom (P1 * P2)
    change sec3DualFst sD = PowerSeries.posSqrt (sec3DualFst (P1 * P2)) at h1
    rw [h1, hSD, hfst_poly]
  have hsnd_sD : 2 * s0 * sec3DualSnd sD = -2 * X * (2 - 4 * X) := by
    have h := congrArg sec3DualSnd (PowerSeries.posSqrt_sq hP12c)
    rw [sq] at h
    change sec3DualSnd (sD * sD) = sec3DualSnd (P1 * P2) at h
    rw [sec3DualSnd_mul, hfst_sD, hSD, hsnd_poly] at h; linear_combination h
  have hD1_mul := PowerSeries.mul_invOfUnit (P1 ^ 2 * P2 ^ 2) 1
    (by simp [P1, P2, constantCoeff_sec3DiagP1, constantCoeff_sec3DiagP2])
  obtain ⟨hfst_D1, hsnd_D1⟩ := sec3_dual_inv_spec hSD2 hD1_mul
  have hrat : sec3DualSnd (XD ^ 2 * sec3DiagA qD * D1) =
      2 * X ^ 3 * (16 * X ^ 4 - 12 * X ^ 3 + 10 * X ^ 2 - 5 * X + 1) * ((1 - 4 * X) ^ 3)⁻¹ := by
    have hinv3 := PowerSeries.mul_inv_cancel ((1 - 4 * X) ^ 3) (by simp [X])
    have hmul : (1 - 4 * X) ^ 3 * sec3DualSnd (XD ^ 2 * sec3DiagA qD * D1) =
        2 * X ^ 3 * (16 * X ^ 4 - 12 * X ^ 3 + 10 * X ^ 2 - 5 * X + 1) := by
      rw [sec3DualSnd_mul, hAD, hfst_poly, hsnd_poly]
      linear_combination (X ^ 2 * (1 - 6 * X + 11 * X ^ 2 - 4 * X ^ 3) * (1 - 4 * X)) * hsnd_D1 +
        (X ^ 2 * (1 - 6 * X + 11 * X ^ 2 - 4 * X ^ 3) * 4 * X * (2 - 4 * X) +
          X ^ 2 * (-6 * X + 30 * X ^ 2 - 44 * X ^ 3 + 8 * X ^ 4) * (1 - 4 * X)) * hfst_D1
    linear_combination ((1 - 4 * X) ^ 3)⁻¹ * hmul - sec3DualSnd (XD ^ 2 * sec3DiagA qD * D1) * hinv3
  let s1 : ℚ⟦X⟧ := sec3DualSnd sD
  have hsD_form : sD = iQ s0 + iQ s1 * epsX := by
    have hfn : ∀ n : ℕ, (PowerSeries.coeff n sD).fst = PowerSeries.coeff n s0 := fun n ↦ by
      rw [← hfst_sD]; rfl
    ext n
    · simp only [map_add, iQ, epsX, mul_comm (PowerSeries.map _ s1) _,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_map, Algebra.algebraMap_eq_smul_one,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one, smul_eq_mul,
        mul_one, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, add_zero, hfn]
    · simp only [map_add, iQ, epsX, s1, sec3DualSnd, mul_comm (PowerSeries.map _ _) _,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
        Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
        TrivSqZeroExt.snd_one, zero_add, TrivSqZeroExt.snd_mul, DualNumber.fst_eps,
        DualNumber.snd_eps, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one, smul_eq_mul, mul_one,
        op_smul_eq_smul, mul_zero]
  have hSDs : P1 * P2 * sD = iQ ((1 - 4 * X) * s0) +
      iQ ((1 - 4 * X) * sec3DualSnd sD - 2 * X * (2 - 4 * X) * s0) * epsX := by
    change P1 * P2 * sD = iQ ((1 - 4 * X) * s0) +
      iQ ((1 - 4 * X) * s1 - 2 * X * (2 - 4 * X) * s0) * epsX
    rw [hSD, hsD_form, show (iQ (1 - 4 * X) + iQ (-2 * X * (2 - 4 * X)) * epsX) *
        (iQ s0 + iQ s1 * epsX) =
      iQ ((1 - 4 * X) * s0) + iQ ((1 - 4 * X) * s1 + (-2 * X * (2 - 4 * X)) * s0) * epsX +
        iQ (-2 * X * (2 - 4 * X) * s1) * epsX ^ 2 by
      simp only [map_add, map_mul]; ring]
    rw [heps2, mul_zero, add_zero]
    congr 2; ring
  have hD2_mul := PowerSeries.mul_invOfUnit (P1 * P2 * sD) 1
    (by simp [P1, P2, sD, constantCoeff_sec3DiagP1, constantCoeff_sec3DiagP2,
      PowerSeries.constantCoeff_posSqrt])
  obtain ⟨hfst_D2, hsnd_D2_raw⟩ := sec3_dual_inv_spec hSDs hD2_mul
  have hsnd_D2 : (1 - 4 * X) * s0 * sec3DualSnd D2 -
      3 * X * (2 - 4 * X) * s0 * sec3DualFst D2 = 0 := by
    have h2s : (2 * s0 : ℚ⟦X⟧) ≠ 0 := fun h0 ↦ by
      have hc := congrArg PowerSeries.constantCoeff h0
      rw [map_mul, map_ofNat, PowerSeries.constantCoeff_posSqrt, mul_one] at hc
      norm_num at hc
    refine mul_left_cancel₀ h2s ?_; rw [mul_zero]
    linear_combination 2 * s0 * hsnd_D2_raw - (1 - 4 * X) * sec3DualFst D2 * hsnd_sD -
      2 * X * (2 - 4 * X) * sec3DualFst D2 * hs0_sq
  have hrad : -sec3DualSnd (XD ^ 4 * sec3DiagB qD ^ 2 * D2) =
      4 * X ^ 4 * (4 * X ^ 2 - 1) * ((1 - 4 * X) ^ 2 * s0)⁻¹ := by
    have hinvR := PowerSeries.mul_inv_cancel ((1 - 4 * X) ^ 2 * s0) (by
      rw [map_mul, map_pow, map_sub, map_one, map_mul, map_ofNat, PowerSeries.constantCoeff_X,
        PowerSeries.constantCoeff_posSqrt]
      norm_num)
    have hmul : (1 - 4 * X) ^ 2 * s0 * (-sec3DualSnd (XD ^ 4 * sec3DiagB qD ^ 2 * D2)) =
        4 * X ^ 4 * (4 * X ^ 2 - 1) := by
      rw [sec3DualSnd_mul, hBD, hfst_poly, hsnd_poly]
      linear_combination (-4 * X ^ 4 * (1 - 4 * X)) * hsnd_D2 -
        (12 * X ^ 5 * (2 - 4 * X) + 4 * X ^ 4 * (1 - 2 * X) * (1 - 4 * X)) * hfst_D2
    linear_combination ((1 - 4 * X) ^ 2 * s0)⁻¹ * hmul +
      sec3DualSnd (XD ^ 4 * sec3DiagB qD ^ 2 * D2) * hinvR
  change sec3DualSnd (diagEvalDual G_series) = _
  rw [hG, sec3DualSnd_sub, sub_eq_add_neg, hrat, hrad]

end Papers.arxiv_2102_00445
