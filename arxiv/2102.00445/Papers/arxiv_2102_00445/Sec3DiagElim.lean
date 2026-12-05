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

public import Papers.arxiv_2102_00445.Sec3FullKernel

/-!
# Section 3: Diagonal Kernel Elimination for $G^t(1; x, x, q, q)$ and $G(1; x, x, q, q)$

Universal polynomial-coefficient diagonal specializations (`Polynomial ℚ` parameter $q$) for
$G^t(1; x, x, q, q)$ and the cleared-denominator diagonal identity for $G(1; x, x, q, q)$
(`main.tex` lines 631–643), proved in Lean with standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid
open scoped PowerSeries Papers.arxiv_2102_00445

/-- Invertibility of `2` in `Polynomial ℚ` for `PowerSeries.posSqrt`. -/
noncomputable scoped instance instInvertibleTwoPolyRat : Invertible (2 : Polynomial ℚ) where
  invOf := Polynomial.C (1 / 2 : ℚ)
  invOf_mul_self := by
    rw [show (2 : Polynomial ℚ) = Polynomial.C 2 by simp [map_ofNat], ← map_mul,
      show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]
  mul_invOf_self := by
    rw [show (2 : Polynomial ℚ) = Polynomial.C 2 by simp [map_ofNat], ← map_mul,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]

/-! ### 1. Diagonal Specialization Polynomials and $w$-Weighted Diagonal Map -/

/-- Ring homomorphism `CoeffPQ →+* R` evaluating $p \mapsto p_0, q \mapsto q_0$ in any commutative
$\mathbb{Q}$-algebra `R`. -/
noncomputable def sec3EvalPQAlg {R : Type*} [CommRing R] [Algebra ℚ R] (p₀ q₀ : R) :
    CoeffPQ →+* R :=
  (MvPolynomial.aeval fun b : Bool ↦ if b then q₀ else p₀).toRingHom

lemma sec3EvalPQAlg_def {R : Type*} [CommRing R] [Algebra ℚ R] (p₀ q₀ : R) :
    sec3EvalPQAlg p₀ q₀ = (MvPolynomial.aeval fun b : Bool ↦ if b then q₀ else p₀).toRingHom := by
  unfold sec3EvalPQAlg; rfl

@[simp] lemma sec3EvalPQAlg_pVar {R : Type*} [CommRing R] [Algebra ℚ R] (p₀ q₀ : R) :
    sec3EvalPQAlg p₀ q₀ pVar = p₀ := by rw [sec3EvalPQAlg_def, pVar_def]; simp

@[simp] lemma sec3EvalPQAlg_qVar {R : Type*} [CommRing R] [Algebra ℚ R] (p₀ q₀ : R) :
    sec3EvalPQAlg p₀ q₀ qVar = q₀ := by rw [sec3EvalPQAlg_def, qVar_def]; simp

/-- First quadratic denominator factor $P_1(x, q) = q^2 x^2 - q^2 x - 2 q x^2 + x^2 - 3 x + 1$ of
$G(1; x, x, q, q)$ (`main.tex` line 633). -/
noncomputable def sec3DiagP1 {R : Type*} [CommRing R] (q₀ : R) : R⟦X⟧ :=
  PowerSeries.C q₀ ^ 2 * PowerSeries.X ^ 2 - PowerSeries.C q₀ ^ 2 * PowerSeries.X -
    2 * PowerSeries.C q₀ * PowerSeries.X ^ 2 + PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1

lemma sec3DiagP1_def {R : Type*} [CommRing R] (q₀ : R) :
    sec3DiagP1 q₀ = PowerSeries.C q₀ ^ 2 * PowerSeries.X ^ 2 -
      PowerSeries.C q₀ ^ 2 * PowerSeries.X - 2 * PowerSeries.C q₀ * PowerSeries.X ^ 2 +
      PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1 := by unfold sec3DiagP1; rfl

/-- Second quadratic denominator factor $P_2(x, q) = q^2 x^2 - q^2 x - 2 q x^2 + x^2 + x + 1$ of
$G(1; x, x, q, q)$ (`main.tex` line 633). -/
noncomputable def sec3DiagP2 {R : Type*} [CommRing R] (q₀ : R) : R⟦X⟧ :=
  PowerSeries.C q₀ ^ 2 * PowerSeries.X ^ 2 - PowerSeries.C q₀ ^ 2 * PowerSeries.X -
    2 * PowerSeries.C q₀ * PowerSeries.X ^ 2 + PowerSeries.X ^ 2 + PowerSeries.X + 1

lemma sec3DiagP2_def {R : Type*} [CommRing R] (q₀ : R) :
    sec3DiagP2 q₀ = PowerSeries.C q₀ ^ 2 * PowerSeries.X ^ 2 -
      PowerSeries.C q₀ ^ 2 * PowerSeries.X - 2 * PowerSeries.C q₀ * PowerSeries.X ^ 2 +
      PowerSeries.X ^ 2 + PowerSeries.X + 1 := by unfold sec3DiagP2; rfl

/-- Radical numerator factor $B(x, q)$ of $G(1; x, x, q, q)$ (`main.tex` line 634). -/
noncomputable def sec3DiagB {R : Type*} [CommRing R] (q₀ : R) : R⟦X⟧ :=
  PowerSeries.C q₀ ^ 3 * PowerSeries.X ^ 2 - PowerSeries.C q₀ ^ 3 * PowerSeries.X -
    3 * PowerSeries.C q₀ ^ 2 * PowerSeries.X ^ 2 + PowerSeries.C q₀ ^ 2 * PowerSeries.X +
    3 * PowerSeries.C q₀ * PowerSeries.X ^ 2 - PowerSeries.C q₀ * PowerSeries.X -
    PowerSeries.X ^ 2 + PowerSeries.C q₀ + PowerSeries.X + 1

lemma sec3DiagB_def {R : Type*} [CommRing R] (q₀ : R) :
    sec3DiagB q₀ = PowerSeries.C q₀ ^ 3 * PowerSeries.X ^ 2 -
      PowerSeries.C q₀ ^ 3 * PowerSeries.X - 3 * PowerSeries.C q₀ ^ 2 * PowerSeries.X ^ 2 +
      PowerSeries.C q₀ ^ 2 * PowerSeries.X + 3 * PowerSeries.C q₀ * PowerSeries.X ^ 2 -
      PowerSeries.C q₀ * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.C q₀ +
      PowerSeries.X + 1 := by unfold sec3DiagB; rfl

/-- Rational numerator polynomial $A(x, q)$ of $G(1; x, x, q, q)$ (`main.tex` lines 640–642). -/
noncomputable def sec3DiagA {R : Type*} [CommRing R] (q₀ : R) : R⟦X⟧ :=
  1 - 3 * (PowerSeries.C q₀ ^ 2 + 1) * PowerSeries.X +
    PowerSeries.C q₀ * (3 * PowerSeries.C q₀ ^ 3 + 10 * PowerSeries.C q₀ - 2) *
      PowerSeries.X ^ 2 -
    (PowerSeries.C q₀ ^ 2 + 1) *
      (PowerSeries.C q₀ ^ 4 + 11 * PowerSeries.C q₀ ^ 2 - 6 * PowerSeries.C q₀ - 4) *
      PowerSeries.X ^ 3 +
    (PowerSeries.C q₀ - 1) *
      (6 * PowerSeries.C q₀ ^ 5 + 17 * PowerSeries.C q₀ ^ 3 - 7 * PowerSeries.C q₀ ^ 2 -
        5 * PowerSeries.C q₀ - 3) * PowerSeries.X ^ 4 -
    (PowerSeries.C q₀ ^ 2 + 1) *
      (PowerSeries.C q₀ ^ 4 + 11 * PowerSeries.C q₀ ^ 2 - 6 * PowerSeries.C q₀ - 4) *
      (PowerSeries.C q₀ - 1) ^ 2 * PowerSeries.X ^ 5 +
    PowerSeries.C q₀ * (3 * PowerSeries.C q₀ ^ 3 + 10 * PowerSeries.C q₀ - 2) *
      (PowerSeries.C q₀ - 1) ^ 4 * PowerSeries.X ^ 6 -
    3 * (PowerSeries.C q₀ ^ 2 + 1) * (PowerSeries.C q₀ - 1) ^ 6 * PowerSeries.X ^ 7 +
    (PowerSeries.C q₀ - 1) ^ 8 * PowerSeries.X ^ 8

lemma sec3DiagA_def {R : Type*} [CommRing R] (q₀ : R) :
    sec3DiagA q₀ = 1 - 3 * (PowerSeries.C q₀ ^ 2 + 1) * PowerSeries.X +
      PowerSeries.C q₀ * (3 * PowerSeries.C q₀ ^ 3 + 10 * PowerSeries.C q₀ - 2) *
        PowerSeries.X ^ 2 -
      (PowerSeries.C q₀ ^ 2 + 1) *
        (PowerSeries.C q₀ ^ 4 + 11 * PowerSeries.C q₀ ^ 2 - 6 * PowerSeries.C q₀ - 4) *
        PowerSeries.X ^ 3 +
      (PowerSeries.C q₀ - 1) *
        (6 * PowerSeries.C q₀ ^ 5 + 17 * PowerSeries.C q₀ ^ 3 - 7 * PowerSeries.C q₀ ^ 2 -
          5 * PowerSeries.C q₀ - 3) * PowerSeries.X ^ 4 -
      (PowerSeries.C q₀ ^ 2 + 1) *
        (PowerSeries.C q₀ ^ 4 + 11 * PowerSeries.C q₀ ^ 2 - 6 * PowerSeries.C q₀ - 4) *
        (PowerSeries.C q₀ - 1) ^ 2 * PowerSeries.X ^ 5 +
      PowerSeries.C q₀ * (3 * PowerSeries.C q₀ ^ 3 + 10 * PowerSeries.C q₀ - 2) *
        (PowerSeries.C q₀ - 1) ^ 4 * PowerSeries.X ^ 6 -
      3 * (PowerSeries.C q₀ ^ 2 + 1) * (PowerSeries.C q₀ - 1) ^ 6 * PowerSeries.X ^ 7 +
      (PowerSeries.C q₀ - 1) ^ 8 * PowerSeries.X ^ 8 := by unfold sec3DiagA; rfl

lemma constantCoeff_sec3DiagP1 {R : Type*} [CommRing R] (q₀ : R) :
    PowerSeries.constantCoeff (sec3DiagP1 q₀) = 1 := by simp [sec3DiagP1_def]
lemma constantCoeff_sec3DiagP2 {R : Type*} [CommRing R] (q₀ : R) :
    PowerSeries.constantCoeff (sec3DiagP2 q₀) = 1 := by simp [sec3DiagP2_def]

private noncomputable def sec3Expand2Y : CoeffPQ⟦X⟧ →+* CoeffPQ⟦X⟧ :=
  (PowerSeries.expand 2 (by norm_num) : CoeffPQ⟦X⟧ →ₐ[CoeffPQ] CoeffPQ⟦X⟧).toRingHom

private noncomputable def sec3DiagWMap {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    BivSeries →+* R⟦X⟧ :=
  (diagMap φ).comp (PowerSeries.map sec3Expand2Y)

private lemma coeff_sec3DiagWMap {R : Type*} [CommRing R] (φ : CoeffPQ →+* R)
    (S : BivSeries) (n : ℕ) :
    PowerSeries.coeff n (sec3DiagWMap φ S) =
      ∑ m ∈ Finset.range (n + 1), if 2 ∣ (n - m) then φ (bivCoeff m ((n - m) / 2) S) else 0 := by
  change PowerSeries.coeff n (diagMap φ (PowerSeries.map sec3Expand2Y S)) = _
  rw [coeff_diagMap]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [bivCoeff_def, PowerSeries.coeff_map]
  change φ (PowerSeries.coeff (n - m) (PowerSeries.expand 2 (by norm_num) _)) = _
  rw [PowerSeries.coeff_expand]; split_ifs
  · rw [← bivCoeff_def]
  · rw [map_zero]

private lemma sec3DiagWMap_xSer {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    sec3DiagWMap φ xSer = PowerSeries.X := by
  change diagMap φ (PowerSeries.map sec3Expand2Y xSer) = PowerSeries.X
  rw [xSer_def, PowerSeries.map_X, ← xSer_def, diagMap_xSer]

private lemma sec3DiagWMap_ySer {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    sec3DiagWMap φ ySer = PowerSeries.X ^ 2 := by
  change diagMap φ (PowerSeries.map sec3Expand2Y ySer) = PowerSeries.X ^ 2
  rw [ySer_def, PowerSeries.map_C]
  have he : sec3Expand2Y (PowerSeries.X : CoeffPQ⟦X⟧) = PowerSeries.X ^ 2 :=
    PowerSeries.expand_X _ _
  rw [he, map_pow, ← ySer_def, map_pow, diagMap_ySer]

private lemma sec3DiagWMap_pSer {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    sec3DiagWMap φ pSer = PowerSeries.C (φ pVar) := by
  change diagMap φ (PowerSeries.map sec3Expand2Y pSer) = _
  rw [pSer_def, PowerSeries.map_C]
  have he : sec3Expand2Y (PowerSeries.C pVar : CoeffPQ⟦X⟧) = PowerSeries.C pVar :=
    PowerSeries.expand_C _ _ _
  rw [he, ← pSer_def, diagMap_pSer]

private lemma sec3DiagWMap_qSer {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    sec3DiagWMap φ qSer = PowerSeries.C (φ qVar) := by
  change diagMap φ (PowerSeries.map sec3Expand2Y qSer) = _
  rw [qSer_def, PowerSeries.map_C]
  have he : sec3Expand2Y (PowerSeries.C qVar : CoeffPQ⟦X⟧) = PowerSeries.C qVar :=
    PowerSeries.expand_C _ _ _
  rw [he, ← qSer_def, diagMap_qSer]

private lemma sec3DiagWMap_expandX2 {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) (S : BivSeries) :
    sec3DiagWMap φ (expandX2 S) = PowerSeries.expand 2 (by norm_num) (diagMap φ S) := by
  ext n; rw [coeff_sec3DiagWMap, PowerSeries.coeff_expand]
  split_ifs with hn
  · obtain ⟨r, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left r (by omega), coeff_diagMap, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ m / 2)
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega)
      (fun m₁ h₁ m₂ h₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂
        obtain ⟨_, t₁, ht₁⟩ := h₁; obtain ⟨_, t₂, ht₂⟩ := h₂; omega)
      (fun m hm ↦ ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by rw [Finset.mem_range] at hm; omega), ⟨r - m, by rw [Finset.mem_range] at hm; omega⟩⟩,
        by omega⟩)
      (fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        obtain ⟨_, t, ht⟩ := hm; have hm2 : m = 2 * (m / 2) := by omega
        conv_lhs => rw [hm2]
        rw [bivCoeff_expandX2_mul, show (2 * r - 2 * (m / 2)) / 2 = r - m / 2 by omega])
  · refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    split_ifs with hb
    · rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
      · exfalso; obtain ⟨b, hb'⟩ := hb; exact hn ⟨a + b, by omega⟩
      · rw [bivCoeff_expandX2_odd, map_zero]
    · rfl

private lemma sec3DiagWMap_bivSwapPQ {R : Type*} [CommRing R] (φ : CoeffPQ →+* R)
    (hpq : φ pVar = φ qVar) (S : BivSeries) :
    sec3DiagWMap φ (bivSwapPQ S) = sec3DiagWMap φ S := by
  have hcomp : φ.comp swapPQ.toRingHom = φ := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun b ↦ ?_
    · rw [RingHom.comp_apply, MvPolynomial.C_eq_algebraMap, ← MvPolynomial.C_eq_algebraMap]
      exact congrArg φ (AlgEquiv.commutes swapPQ r)
    · cases b
      · change φ (swapPQ pVar) = φ pVar; rw [swapPQ_pVar, hpq]
      · change φ (swapPQ qVar) = φ qVar; rw [swapPQ_qVar, hpq]
  ext n; rw [coeff_sec3DiagWMap, coeff_sec3DiagWMap]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs
  · rw [bivCoeff_bivSwapPQ]; exact RingHom.congr_fun hcomp _
  · rfl

/-! ### 2. Diagonal Equation for $G^t(1; x, x, q, q)$ and Branch Elimination for
$G(1; x, x, q, q)$ -/

private lemma quad_mul {R : Type*} [CommRing R] {S s : R} (hs : s ^ 2 = S) (a₁ b₁ a₂ b₂ : R) :
    (a₁ + b₁ * s) * (a₂ + b₂ * s) = (a₁ * a₂ + b₁ * b₂ * S) + (a₁ * b₂ + b₁ * a₂) * s := by
  linear_combination b₁ * b₂ * hs

private lemma sec3_Gt1_diag_poly_id {R : Type*} [CommRing R] {q X s : R}
    (hs2 : s ^ 2 = (q ^ 2 * X ^ 2 - q ^ 2 * X - 2 * q * X ^ 2 + X ^ 2 - 3 * X + 1) *
      (q ^ 2 * X ^ 2 - q ^ 2 * X - 2 * q * X ^ 2 + X ^ 2 + X + 1)) :
    let P1 := q ^ 2 * X ^ 2 - q ^ 2 * X - 2 * q * X ^ 2 + X ^ 2 - 3 * X + 1
    let P2 := q ^ 2 * X ^ 2 - q ^ 2 * X - 2 * q * X ^ 2 + X ^ 2 + X + 1
    let B := q ^ 3 * X ^ 2 - q ^ 3 * X - 3 * q ^ 2 * X ^ 2 + q ^ 2 * X + 3 * q * X ^ 2 -
      q * X - X ^ 2 + q + X + 1
    let M0 := -(q - 1) * X ^ 2 * (1 - 2 * (q ^ 2 + 1) * X +
      (q ^ 4 + 4 * q ^ 2 - 4 * q - 1) * X ^ 2 - 2 * (q ^ 2 + 1) * (q - 1) ^ 2 * X ^ 3 +
      (q - 1) ^ 4 * X ^ 4)
    let D2 := 2 * (1 + q * (1 - q) * X)
    let Xu := 1 + X - q ^ 2 * X - X ^ 2 * (1 - q) ^ 2 - s
    let Hu2 := Xu + q * (D2 - Xu)
    let Ku2 := (1 - q ^ 2 * X) * (D2 - Xu) ^ 2 - 2 * q * X * Xu * (D2 - Xu) - X * Xu ^ 2
    2 * P1 * P2 * ((Xu - X * D2) * Ku2 + Hu2 * Xu * (Xu - X * D2) * X) =
      Hu2 * Ku2 * (M0 + X ^ 2 * B * s) := by
  intro P1 P2 B M0 D2 Xu Hu2 Ku2
  let Bt := 1 + X - q ^ 2 * X - X ^ 2 * (1 - q) ^ 2; let E := D2 - Bt
  have hKu : Ku2 = ((1 - q ^ 2 * X) * E ^ 2 - 2 * q * X * Bt * E - X * Bt ^ 2 +
      (1 - (1 - q) ^ 2 * X) * (P1 * P2)) +
      (2 * (1 - q ^ 2 * X) * E - 2 * q * X * (Bt - E) + 2 * X * Bt) * s := by
    dsimp only [Ku2, Xu, E]; linear_combination (1 - (1 - q) ^ 2 * X) * hs2
  have hHu : Hu2 = (Bt + q * E) + (q - 1) * s := by dsimp only [Hu2, Xu, E]; ring
  have hXD : Xu - X * D2 = (Bt - X * D2) + (-1) * s := by dsimp only [Xu]; ring
  have hXu_form : Xu = Bt + (-1) * s := by dsimp only [Xu]; ring
  rw [hKu, hHu, hXD]; conv_lhs => rw [hXu_form]
  rw [quad_mul hs2 (Bt + q * E) (q - 1) Bt (-1), quad_mul hs2, quad_mul hs2, quad_mul hs2,
    quad_mul hs2]
  dsimp only [E, Bt, D2, M0, B, P1, P2]; ring

private lemma sec3_diag_Gt1_lem2_alg {R : Type*} [CommRing R]
    {q X At Bt s u dInv Gt1 : R} (hXu : 2 * At * (X * u) = Bt - s) (hinv : dInv *
      ((1 - q ^ 2 * X) * (1 - X * u) ^ 2 - X * (X * u) * (2 * q) * (1 - X * u) -
        X * (X * u) ^ 2) = 1)
    (hlem : (X * u + q * (1 - X * u)) * Gt1 = X * (u - 1) + (X * u + q * (1 - X * u)) *
      (X * X ^ 2 * u * (u - 1) * dInv)) :
    let D2 := 2 * At; let Xu := Bt - s; let Hu2 := Xu + q * (D2 - Xu)
    let Ku2 := (1 - q ^ 2 * X) * (D2 - Xu) ^ 2 - 2 * q * X * Xu * (D2 - Xu) - X * Xu ^ 2
    Hu2 * Ku2 * Gt1 = (Xu - X * D2) * Ku2 + Hu2 * Xu * (Xu - X * D2) * X := by
  intro D2 Xu Hu2 Ku2
  set K0 := (1 - q ^ 2 * X) * (1 - X * u) ^ 2 - X * (X * u) * (2 * q) * (1 - X * u) -
    X * (X * u) ^ 2
  have hKu : Ku2 = D2 ^ 2 * K0 := by dsimp only [Ku2, D2, Xu, K0]; rw [← hXu]; ring
  have hHu : Hu2 = D2 * (X * u + q * (1 - X * u)) := by
    dsimp only [Hu2, D2, Xu]; rw [← hXu]; ring
  have hXum : Xu - X * D2 = D2 * (X * (u - 1)) := by dsimp only [D2, Xu]; rw [← hXu]; ring
  have hXu' : Xu = D2 * (X * u) := by dsimp only [D2, Xu]; rw [← hXu]
  rw [hKu, hHu, hXum]
  calc D2 * (X * u + q * (1 - X * u)) * (D2 ^ 2 * K0) * Gt1
      = D2 ^ 3 * K0 * ((X * u + q * (1 - X * u)) * Gt1) := by ring
    _ = D2 ^ 3 * K0 * (X * (u - 1) + (X * u + q * (1 - X * u)) *
          (X * X ^ 2 * u * (u - 1) * dInv)) := by rw [hlem]
    _ = D2 * (X * (u - 1)) * (D2 ^ 2 * K0) +
          D2 * (X * u + q * (1 - X * u)) * (D2 * (X * u)) * (D2 * (X * (u - 1))) * X *
            (dInv * K0) := by ring
    _ = D2 * (X * (u - 1)) * (D2 ^ 2 * K0) +
          D2 * (X * u + q * (1 - X * u)) * Xu * (D2 * (X * (u - 1))) * X := by
        rw [hinv, mul_one, ← hXu']

private lemma sec3_diag_Gt1_univ :
    let q : Polynomial ℚ := Polynomial.X
    let P1 := sec3DiagP1 q; let P2 := sec3DiagP2 q; let s := PowerSeries.posSqrt (P1 * P2)
    let qC : (Polynomial ℚ)⟦X⟧ := PowerSeries.C q; let X : (Polynomial ℚ)⟦X⟧ := PowerSeries.X
    let M0 := -(qC - 1) * X ^ 2 * (1 - 2 * (qC ^ 2 + 1) * X +
      (qC ^ 4 + 4 * qC ^ 2 - 4 * qC - 1) * X ^ 2 - 2 * (qC ^ 2 + 1) * (qC - 1) ^ 2 * X ^ 3 +
      (qC - 1) ^ 4 * X ^ 4)
    2 * P1 * P2 * diagMap (sec3EvalPQAlg q q) G_t_series = M0 + X ^ 2 * sec3DiagB q * s := by
  intro q P1 P2 s qC X M0
  let φ : CoeffPQ →+* Polynomial ℚ := sec3EvalPQAlg q q
  let φX : BivSeries →+* (Polynomial ℚ)⟦X⟧ := diagMap φ
  have hP12c : PowerSeries.constantCoeff (P1 * P2) = 1 := by
    rw [map_mul, constantCoeff_sec3DiagP1, constantCoeff_sec3DiagP2, mul_one]
  have hs2 : s ^ 2 = P1 * P2 := PowerSeries.posSqrt_sq hP12c
  let At : (Polynomial ℚ)⟦X⟧ := 1 + qC * (1 - qC) * X
  let Bt : (Polynomial ℚ)⟦X⟧ := 1 + X - qC ^ 2 * X - X ^ 2 * (1 - qC) ^ 2
  have hAt : φX sec3TopQuadA = At := by
    dsimp only [φX, φ, At, X, qC]; rw [sec3TopQuadA_def]
    simp only [map_add, map_sub, map_mul, map_one, diagMap_xSer, diagMap_pSer, diagMap_qSer,
      sec3EvalPQAlg_pVar, sec3EvalPQAlg_qVar]
  have hBt : φX sec3TopQuadB = Bt := by
    dsimp only [φX, φ, Bt, X, qC]; rw [sec3TopQuadB_def]
    simp only [map_add, map_sub, map_mul, map_one, diagMap_xSer, diagMap_ySer, diagMap_pSer,
      diagMap_qSer, sec3EvalPQAlg_pVar, sec3EvalPQAlg_qVar]; ring
  have hCt : φX sec3TopQuadC = At := by
    dsimp only [φX, φ, At, X, qC]; rw [sec3TopQuadC_def]
    simp only [map_add, map_sub, map_mul, map_one, diagMap_xSer, diagMap_pSer, diagMap_qSer,
      sec3EvalPQAlg_pVar, sec3EvalPQAlg_qVar]
  have hradX : φX sec3TopRad = s := by
    refine PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_diagMap]
      simp [sec3_bivCoeff_zero_zero, constantCoeff_sec3TopRad]
    · rw [← map_pow, sec3TopRad_sq, map_sub, map_pow, map_mul, map_mul, map_mul, map_ofNat,
        diagMap_ySer, hAt, hBt, hCt]
      dsimp only [P1, P2, At, Bt, X, qC]; rw [sec3DiagP1_def, sec3DiagP2_def]; ring
  have hXu : 2 * At * (X * φX sec3UPrime) = Bt - s := by
    have hq := congrArg φX sec3UPrime_quad_formula
    change φX (2 * ySer * sec3TopQuadA * sec3UPrime) = φX (sec3TopQuadB - sec3TopRad) at hq
    rw [map_mul, map_mul, map_mul, map_ofNat, diagMap_ySer, hAt, map_sub, hBt, hradX] at hq
    dsimp only [X]; linear_combination hq
  have hden_inv : φX (Ring.inverse (sec3BotTopDenom sec3UPrime)) *
      φX (sec3BotTopDenom sec3UPrime) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ (isUnit_sec3BotTopDenom sec3UPrime), map_one]
  conv_lhs at hden_inv => arg 2; rw [sec3BotTopDenom_def]
  simp only [φX, φ, map_sub, map_add, map_mul, map_pow, map_neg, map_one, diagMap_xSer,
    diagMap_ySer, diagMap_pSer, diagMap_qSer, sec3EvalPQAlg_pVar,
    sec3EvalPQAlg_qVar] at hden_inv
  have hden_inv' : φX (Ring.inverse (sec3BotTopDenom sec3UPrime)) *
      ((1 - qC ^ 2 * X) * (1 - X * φX sec3UPrime) ^ 2 -
        X * (X * φX sec3UPrime) * (2 * qC) * (1 - X * φX sec3UPrime) -
        X * (X * φX sec3UPrime) ^ 2) = 1 := by
    dsimp only [φX, φ, X, qC] at hden_inv ⊢
    convert hden_inv using 2; ring
  have hlem := congrArg φX lem3_1_G_t_series
  have hden_eq : (1 - pSer * qSer * xSer) * (1 - ySer * sec3UPrime) ^ 2 -
      xSer * ySer * sec3UPrime * (pSer + qSer) * (1 - ySer * sec3UPrime) -
      xSer * ySer ^ 2 * sec3UPrime ^ 2 = sec3BotTopDenom sec3UPrime := by
    rw [sec3BotTopDenom_def]; ring
  rw [hden_eq] at hlem
  dsimp only [φX, φ] at hlem
  simp only [map_add, map_sub, map_mul, map_pow, map_one, diagMap_xSer, diagMap_ySer,
    diagMap_qSer, sec3EvalPQAlg_qVar] at hlem
  have hlem2 := sec3_diag_Gt1_lem2_alg hXu hden_inv' hlem
  let D2 := 2 * At; let Xu := Bt - s; let Hu2 := Xu + qC * (D2 - Xu)
  let Ku2 := (1 - qC ^ 2 * X) * (D2 - Xu) ^ 2 - 2 * qC * X * Xu * (D2 - Xu) - X * Xu ^ 2
  have hid := sec3_Gt1_diag_poly_id (q := qC) (X := X) (s := s)
    (by simpa only [P1, P2, sec3DiagP1_def, sec3DiagP2_def] using hs2)
  have hHKne : Hu2 * Ku2 ≠ 0 := fun hz ↦ by
    have hc := congrArg PowerSeries.constantCoeff hz
    have hsc : PowerSeries.constantCoeff s = 1 := PowerSeries.constantCoeff_posSqrt _
    simp only [Hu2, Ku2, Xu, D2, At, Bt, X, qC, map_mul, map_add, map_sub, map_pow, map_one,
      map_ofNat, hsc, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, map_zero] at hc
    have h8q : (8 : Polynomial ℚ) * q = 0 := by linear_combination hc
    have h8c := congrArg (fun f : Polynomial ℚ ↦ f.coeff 1) h8q; simp [q] at h8c
  refine mul_left_cancel₀ hHKne ?_
  calc Hu2 * Ku2 * (2 * P1 * P2 * φX G_t_series) =
        2 * P1 * P2 * (Hu2 * Ku2 * φX G_t_series) := by ring
    _ = 2 * P1 * P2 * ((Xu - X * D2) * Ku2 + Hu2 * Xu * (Xu - X * D2) * X) := by rw [hlem2]
    _ = Hu2 * Ku2 * (M0 + X ^ 2 * sec3DiagB q * s) := by
        simpa only [P1, P2, M0, Hu2, Ku2, Xu, D2, At, Bt, X, qC, sec3DiagP1_def, sec3DiagP2_def,
          sec3DiagB_def] using hid

private lemma sec3_branch_elim_id {R : Type*} [CommRing R] {q W u Gbt Gt Gt1 Tp3 : R}
    (hTp3 : Tp3 = W ^ 4 * (1 + (1 - q) * W) ^ 2 * (-W) * Gbt -
      2 * W ^ 2 * (1 + (1 - q) * W) * ((1 - q * W) - W ^ 2 * (1 + (1 - q) * W)) * Gt)
    (hu : (1 - q * W) * u = 1 + (1 - q) * W)
    (hbt : ((1 - q ^ 2 * W ^ 2) * (1 - W ^ 2 * u) ^ 2 -
        W ^ 4 * u * (-W ^ 2 * u * (2 * q - 1) + 2 * q)) * Gbt = W ^ 4 * (1 - W ^ 2 * u))
    (ht : ((1 - q ^ 2 * W ^ 2) * (1 - u) * (1 - W ^ 2 * u) + q * W ^ 2 * (1 - W ^ 2 * u) -
        q * W ^ 4 * u * (1 - u) + W ^ 4 * u) * (1 - W ^ 2 * u) * Gt =
      W ^ 4 * (1 - u) * (1 - W ^ 2 * u) +
        (W ^ 6 * u ^ 2 + q * W ^ 4 * u * (1 - W ^ 2 * u)) * (1 - u) * Gbt +
        (W ^ 4 * u + q * W ^ 2 * (1 - W ^ 2 * u)) * (1 - W ^ 2 * u) * Gt1) :
    (1 - (q + 1) * W + (q - 1) * W ^ 2) ^ 2 *
        (1 - (q - 1) * W - (q - 1) * W ^ 2) ^ 2 * Tp3 =
      (1 - q * W) * ((1 - q * W) - W ^ 2 * (1 + (1 - q) * W)) *
        (-W ^ 9 * (1 + (1 - q) * W) ^ 2 -
          2 * W ^ 6 * (1 + (1 - q) * W) * (1 - (q + 1) * W + (q - 1) * W ^ 2) *
            (1 - (q - 1) * W - (q - 1) * W ^ 2) +
          2 * W ^ 3 * (1 + (1 - q) * W) * (1 - (q + 1) * W + (q - 1) * W ^ 2) *
            (1 - (q - 1) * W - (q - 1) * W ^ 2) *
            (W ^ 2 * (1 + (1 - q) * W) +
              q * ((1 - q * W) - W ^ 2 * (1 + (1 - q) * W))) * Gt1) := by
  set Du := 1 - q * W; set Nu := 1 + (1 - q) * W
  set Q1m := 1 - (q + 1) * W + (q - 1) * W ^ 2; set Q2m := 1 - (q - 1) * W - (q - 1) * W ^ 2
  set osu := Du - W ^ 2 * Nu; set Hn := W ^ 2 * Nu + q * osu
  have h1 : Q1m * Q2m * (1 - (1 + q ^ 2) * W ^ 2 + (q - 1) ^ 2 * W ^ 4) * Gbt =
      W ^ 4 * osu * Du := by
    have hb := congrArg (Du ^ 2 * ·) hbt
    have hL : Du ^ 2 * (((1 - q ^ 2 * W ^ 2) * (1 - W ^ 2 * u) ^ 2 -
          W ^ 4 * u * (-W ^ 2 * u * (2 * q - 1) + 2 * q)) * Gbt) =
        ((1 - q ^ 2 * W ^ 2) * (Du - W ^ 2 * (Du * u)) ^ 2 -
          W ^ 4 * (Du * u) * (-W ^ 2 * (Du * u) * (2 * q - 1) + 2 * q * Du)) * Gbt := by ring
    have hR : Du ^ 2 * (W ^ 4 * (1 - W ^ 2 * u)) = W ^ 4 * (Du - W ^ 2 * (Du * u)) * Du := by
      ring
    rw [hL, hR, show Du * u = Nu from hu] at hb
    rw [← hb]; dsimp only [Q1m, Q2m, osu, Du, Nu]; ring
  have h2 : (-W * Q1m * Q2m) * osu * Gt = W ^ 4 * (-W) * osu * Du +
      (W ^ 6 * Nu ^ 2 + q * W ^ 4 * Nu * osu) * (-W) * Gbt + W ^ 2 * Hn * osu * Du * Gt1 := by
    have ha := congrArg (Du ^ 3 * ·) ht
    have hL : Du ^ 3 * (((1 - q ^ 2 * W ^ 2) * (1 - u) * (1 - W ^ 2 * u) +
          q * W ^ 2 * (1 - W ^ 2 * u) - q * W ^ 4 * u * (1 - u) + W ^ 4 * u) *
          (1 - W ^ 2 * u) * Gt) =
        ((1 - q ^ 2 * W ^ 2) * (Du - Du * u) * (Du - W ^ 2 * (Du * u)) +
          q * W ^ 2 * Du * (Du - W ^ 2 * (Du * u)) - q * W ^ 4 * (Du * u) * (Du - Du * u) +
          W ^ 4 * Du * (Du * u)) * (Du - W ^ 2 * (Du * u)) * Gt := by ring
    have hR : Du ^ 3 * (W ^ 4 * (1 - u) * (1 - W ^ 2 * u) +
          (W ^ 6 * u ^ 2 + q * W ^ 4 * u * (1 - W ^ 2 * u)) * (1 - u) * Gbt +
          (W ^ 4 * u + q * W ^ 2 * (1 - W ^ 2 * u)) * (1 - W ^ 2 * u) * Gt1) =
        W ^ 4 * (Du - Du * u) * (Du - W ^ 2 * (Du * u)) * Du +
          (W ^ 6 * (Du * u) ^ 2 + q * W ^ 4 * (Du * u) * (Du - W ^ 2 * (Du * u))) *
            (Du - Du * u) * Gbt +
          W ^ 2 * (W ^ 2 * (Du * u) + q * (Du - W ^ 2 * (Du * u))) *
            (Du - W ^ 2 * (Du * u)) * Du * Gt1 := by ring
    rw [hL, hR, show Du * u = Nu from hu] at ha
    rw [show (-W * Q1m * Q2m) * osu * Gt = ((1 - q ^ 2 * W ^ 2) * (Du - Nu) * osu +
        q * W ^ 2 * Du * osu - q * W ^ 4 * Nu * (Du - Nu) + W ^ 4 * Du * Nu) * osu * Gt by
      dsimp only [Q1m, Q2m, osu, Du, Nu]; ring, ha]
    dsimp only [osu, Hn, Du, Nu]; ring
  change Q1m ^ 2 * Q2m ^ 2 * Tp3 = Du * osu * (-W ^ 9 * Nu ^ 2 -
    2 * W ^ 6 * Nu * Q1m * Q2m + 2 * W ^ 3 * Nu * Q1m * Q2m * Hn * Gt1)
  rw [hTp3]
  linear_combination 2 * W * Nu * Q1m * Q2m * h2 - W ^ 5 * Nu ^ 2 * h1

private lemma sec3_branch_elim_id_neg {R : Type*} [CommRing R] {q X u Gbt Gt Gt1 Tm3 : R}
    (hTm3 : Tm3 = (-X) ^ 4 * (1 - (1 - q) * X) ^ 2 * X * Gbt -
      2 * (-X) ^ 2 * (1 - (1 - q) * X) * ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) * Gt)
    (hu : (1 + q * X) * u = 1 - (1 - q) * X)
    (hbt : ((1 - q ^ 2 * (-X) ^ 2) * (1 - (-X) ^ 2 * u) ^ 2 -
        (-X) ^ 4 * u * (-(-X) ^ 2 * u * (2 * q - 1) + 2 * q)) * Gbt =
      (-X) ^ 4 * (1 - (-X) ^ 2 * u))
    (ht : ((1 - q ^ 2 * (-X) ^ 2) * (1 - u) * (1 - (-X) ^ 2 * u) +
        q * (-X) ^ 2 * (1 - (-X) ^ 2 * u) -
        q * (-X) ^ 4 * u * (1 - u) + (-X) ^ 4 * u) * (1 - (-X) ^ 2 * u) * Gt =
      (-X) ^ 4 * (1 - u) * (1 - (-X) ^ 2 * u) +
        ((-X) ^ 6 * u ^ 2 + q * (-X) ^ 4 * u * (1 - (-X) ^ 2 * u)) * (1 - u) * Gbt +
        ((-X) ^ 4 * u + q * (-X) ^ 2 * (1 - (-X) ^ 2 * u)) * (1 - (-X) ^ 2 * u) * Gt1) :
    (1 + (q + 1) * X + (q - 1) * X ^ 2) ^ 2 *
        (1 + (q - 1) * X - (q - 1) * X ^ 2) ^ 2 * Tm3 =
      (1 + q * X) * ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) *
        (-(-X) ^ 9 * (1 - (1 - q) * X) ^ 2 -
          2 * (-X) ^ 6 * (1 - (1 - q) * X) * (1 + (q + 1) * X + (q - 1) * X ^ 2) *
            (1 + (q - 1) * X - (q - 1) * X ^ 2) +
          2 * (-X) ^ 3 * (1 - (1 - q) * X) * (1 + (q + 1) * X + (q - 1) * X ^ 2) *
            (1 + (q - 1) * X - (q - 1) * X ^ 2) *
            ((-X) ^ 2 * (1 - (1 - q) * X) +
              q * ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X))) * Gt1) := by
  have hTm3' : Tm3 = (-X) ^ 4 * (1 + (1 - q) * (-X)) ^ 2 * (-(-X)) * Gbt -
      2 * (-X) ^ 2 * (1 + (1 - q) * (-X)) *
        ((1 - q * (-X)) - (-X) ^ 2 * (1 + (1 - q) * (-X))) * Gt := by
    rw [hTm3]; ring
  have h := sec3_branch_elim_id (W := -X) hTm3' (by linear_combination hu) hbt ht
  rw [show 1 - q * (-X) = 1 + q * X by ring,
    show 1 + (1 - q) * (-X) = 1 - (1 - q) * X by ring,
    show 1 + q * X - (-X) ^ 2 * (1 - (1 - q) * X) = 1 + q * X - X ^ 2 * (1 - (1 - q) * X) by
      ring,
    show 1 - (q + 1) * (-X) + (q - 1) * (-X) ^ 2 = 1 + (q + 1) * X + (q - 1) * X ^ 2 by ring,
    show 1 - (q - 1) * (-X) - (q - 1) * (-X) ^ 2 = 1 + (q - 1) * X - (q - 1) * X ^ 2 by ring] at h
  exact h

private lemma sec3_diag_mapW_alg {R : Type*} [CommRing R] {q X W u bt t gt : R}
    (hW2 : W ^ 2 = X ^ 2)
    (hbt : ((1 - q * q * X ^ 2) * (1 - X ^ 2 * u) ^ 2 -
        X ^ 2 * X ^ 2 * u * (-X ^ 2 * u * (q + q - 1) + q + q)) * bt =
      X ^ 2 * X ^ 2 * (1 - X ^ 2 * u))
    (ht : ((1 - q * q * X ^ 2) * (1 - u) * (1 - X ^ 2 * u) + q * X ^ 2 * (1 - X ^ 2 * u) -
        q * X ^ 2 * X ^ 2 * u * (1 - u) + X ^ 2 * X ^ 2 * u) * (1 - X ^ 2 * u) * t =
      X ^ 2 * X ^ 2 * (1 - u) * (1 - X ^ 2 * u) +
        (X ^ 2 * (X ^ 2) ^ 2 * u ^ 2 + q * X ^ 2 * X ^ 2 * u * (1 - X ^ 2 * u)) * (1 - u) * bt +
        (X ^ 2 * X ^ 2 * u + q * X ^ 2 * (1 - X ^ 2 * u)) * (1 - X ^ 2 * u) * gt) :
    ((1 - q ^ 2 * W ^ 2) * (1 - W ^ 2 * u) ^ 2 -
        W ^ 4 * u * (-W ^ 2 * u * (2 * q - 1) + 2 * q)) * bt = W ^ 4 * (1 - W ^ 2 * u) ∧
    ((1 - q ^ 2 * W ^ 2) * (1 - u) * (1 - W ^ 2 * u) + q * W ^ 2 * (1 - W ^ 2 * u) -
        q * W ^ 4 * u * (1 - u) + W ^ 4 * u) * (1 - W ^ 2 * u) * t =
      W ^ 4 * (1 - u) * (1 - W ^ 2 * u) +
        (W ^ 6 * u ^ 2 + q * W ^ 4 * u * (1 - W ^ 2 * u)) * (1 - u) * bt +
        (W ^ 4 * u + q * W ^ 2 * (1 - W ^ 2 * u)) * (1 - W ^ 2 * u) * gt := by
  have hW4 : W ^ 4 = X ^ 4 := by linear_combination (W ^ 2 + X ^ 2) * hW2
  have hW6 : W ^ 6 = X ^ 6 := by linear_combination (W ^ 4 + W ^ 2 * X ^ 2 + X ^ 4) * hW2
  rw [hW2, hW4, hW6]
  refine ⟨?_, ?_⟩
  · linear_combination hbt
  · linear_combination ht

private lemma sec3_thm3_2_diag_elim_alg {R : Type*} [CommRing R]
    {q X up um g1 gbtp gbtm gtp gtm gt1 Tp3 Tm3 : R}
    (hTp3 : Tp3 = X ^ 4 * (1 + (1 - q) * X) ^ 2 * (-X) * gbtp -
      2 * X ^ 2 * (1 + (1 - q) * X) * ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) * gtp)
    (hTm3 : Tm3 = (-X) ^ 4 * (1 - (1 - q) * X) ^ 2 * X * gbtm -
      2 * (-X) ^ 2 * (1 - (1 - q) * X) * ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) * gtm)
    (hup : (1 - q * X) * up = 1 + (1 - q) * X)
    (hum : (1 + q * X) * um = 1 - (1 - q) * X)
    (hthm : (up - um) * (1 - X ^ 2 * up) ^ 2 * (1 - X ^ 2 * um) ^ 2 * g1 =
      X ^ 2 * (X ^ 2 - 1) * (1 - up) * (1 - um) * (up - um) * (1 - X ^ 2 * up) *
          (1 - X ^ 2 * um) +
        X ^ 4 * (1 - up) * (1 - um) *
          (up ^ 2 * (1 - up) * (1 - X ^ 2 * um) ^ 2 * gbtp -
            um ^ 2 * (1 - um) * (1 - X ^ 2 * up) ^ 2 * gbtm) -
        X ^ 2 * up * (1 - up) * (1 - um) * (1 - X ^ 2 * up) * (1 - X ^ 2 * um) ^ 2 *
          ((1 - q * (1 - up)) * gtp + (1 - q * (1 - up)) * gtp) +
        X ^ 2 * um * (1 - up) * (1 - um) * (1 - X ^ 2 * up) ^ 2 * (1 - X ^ 2 * um) *
          ((1 - q * (1 - um)) * gtm + (1 - q * (1 - um)) * gtm) +
        X ^ 2 * (1 - up) * (1 - um) * (up - um) * (1 - X ^ 2 * up) * (1 - X ^ 2 * um) *
          (gt1 + gt1)) :
    2 * X * (1 - q * X) * (1 + q * X) *
        ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) ^ 2 *
        ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) ^ 2 * g1 =
      -2 * X ^ 5 * (X ^ 2 - 1) * (1 - q * X) * (1 + q * X) *
          ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) *
          ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) -
        X ^ 2 * (1 + q * X) * ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) ^ 2 * Tp3 +
        X ^ 2 * (1 - q * X) * ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) ^ 2 * Tm3 -
        4 * X ^ 5 * (1 - q * X) * (1 + q * X) *
          ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) *
          ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) * gt1 := by
  set DuP := 1 - q * X; set NuP := 1 + (1 - q) * X
  set DuM := 1 + q * X; set NuM := 1 - (1 - q) * X
  set osuP := DuP - X ^ 2 * NuP; set osuM := DuM - X ^ 2 * NuM
  set u1p := 1 - up; set u1m := 1 - um
  set yuP := 1 - X ^ 2 * up; set yuM := 1 - X ^ 2 * um
  have h1p : DuP * u1p = -X := by dsimp only [DuP, u1p]; linear_combination -hup
  have h1m : DuM * u1m = X := by dsimp only [DuM, u1m]; linear_combination -hum
  have hdiff : DuP * DuM * (up - um) = 2 * X := by
    dsimp only [DuP, DuM]; linear_combination DuM * hup - DuP * hum
  have hyP : DuP * yuP = osuP := by
    dsimp only [DuP, NuP, yuP, osuP]; linear_combination -X ^ 2 * hup
  have hyM : DuM * yuM = osuM := by
    dsimp only [DuM, NuM, yuM, osuM]; linear_combination -X ^ 2 * hum
  have hqp : DuP * (1 - q * u1p) = 1 := by dsimp only [DuP, u1p]; linear_combination q * hup
  have hqm : DuM * (1 - q * u1m) = 1 := by dsimp only [DuM, u1m]; linear_combination q * hum
  have hm := congrArg (DuP ^ 4 * DuM ^ 4 * ·) hthm
  have hL : DuP ^ 4 * DuM ^ 4 * ((up - um) * yuP ^ 2 * yuM ^ 2 * g1) =
      (DuP * DuM * (up - um)) * (DuP * yuP) ^ 2 * (DuM * yuM) ^ 2 * DuP * DuM * g1 := by ring
  have hR1 : DuP ^ 4 * DuM ^ 4 * (X ^ 2 * (X ^ 2 - 1) * u1p * u1m * (up - um) * yuP * yuM) =
      X ^ 2 * (X ^ 2 - 1) * (DuP * u1p) * (DuM * u1m) * (DuP * DuM * (up - um)) *
        (DuP * yuP) * (DuM * yuM) * DuP * DuM := by ring
  have hR2 : DuP ^ 4 * DuM ^ 4 * (X ^ 4 * u1p * u1m * (up ^ 2 * u1p * yuM ^ 2 * gbtp -
        um ^ 2 * u1m * yuP ^ 2 * gbtm)) =
      X ^ 4 * ((DuP * up) ^ 2 * (DuP * u1p) ^ 2 * (DuM * u1m) * (DuM * yuM) ^ 2 * DuM * gbtp -
        (DuM * um) ^ 2 * (DuM * u1m) ^ 2 * (DuP * u1p) * (DuP * yuP) ^ 2 * DuP * gbtm) := by ring
  have hR3 : DuP ^ 4 * DuM ^ 4 * (X ^ 2 * up * u1p * u1m * yuP * yuM ^ 2 *
        ((1 - q * u1p) * gtp + (1 - q * u1p) * gtp)) =
      2 * X ^ 2 * (DuP * up) * (DuP * u1p) * (DuM * u1m) * (DuP * yuP) * (DuM * yuM) ^ 2 *
        (DuP * (1 - q * u1p)) * DuM * gtp := by ring
  have hR4 : DuP ^ 4 * DuM ^ 4 * (X ^ 2 * um * u1p * u1m * yuP ^ 2 * yuM *
        ((1 - q * u1m) * gtm + (1 - q * u1m) * gtm)) =
      2 * X ^ 2 * (DuM * um) * (DuP * u1p) * (DuM * u1m) * (DuP * yuP) ^ 2 * (DuM * yuM) *
        (DuM * (1 - q * u1m)) * DuP * gtm := by ring
  have hR5 : DuP ^ 4 * DuM ^ 4 * (X ^ 2 * u1p * u1m * (up - um) * yuP * yuM * (gt1 + gt1)) =
      2 * X ^ 2 * (DuP * u1p) * (DuM * u1m) * (DuP * DuM * (up - um)) * (DuP * yuP) *
        (DuM * yuM) * DuP * DuM * gt1 := by ring
  have hR : DuP ^ 4 * DuM ^ 4 * (X ^ 2 * (X ^ 2 - 1) * u1p * u1m * (up - um) * yuP * yuM +
        X ^ 4 * u1p * u1m * (up ^ 2 * u1p * yuM ^ 2 * gbtp - um ^ 2 * u1m * yuP ^ 2 * gbtm) -
        X ^ 2 * up * u1p * u1m * yuP * yuM ^ 2 * ((1 - q * u1p) * gtp + (1 - q * u1p) * gtp) +
        X ^ 2 * um * u1p * u1m * yuP ^ 2 * yuM * ((1 - q * u1m) * gtm + (1 - q * u1m) * gtm) +
        X ^ 2 * u1p * u1m * (up - um) * yuP * yuM * (gt1 + gt1)) =
      -2 * X ^ 5 * (X ^ 2 - 1) * DuP * DuM * osuP * osuM - X ^ 2 * DuM * osuM ^ 2 * Tp3 +
        X ^ 2 * DuP * osuP ^ 2 * Tm3 - 4 * X ^ 5 * DuP * DuM * osuP * osuM * gt1 := by
    rw [mul_add, mul_add, mul_sub, mul_add, hR1, hR2, hR3, hR4, hR5,
      show DuP * up = NuP from hup, show DuM * um = NuM from hum, h1p, h1m, hdiff, hyP, hyM,
      hqp, hqm, hTp3, hTm3]
    dsimp only [DuP, NuP, DuM, NuM, osuP, osuM]; ring
  rw [hL, hR, hdiff, hyP, hyM] at hm
  change 2 * X * DuP * DuM * osuP ^ 2 * osuM ^ 2 * g1 = _
  rw [show 2 * X * DuP * DuM * osuP ^ 2 * osuM ^ 2 * g1 =
      2 * X * osuP ^ 2 * osuM ^ 2 * DuP * DuM * g1 by ring, hm]

private lemma sec3_diag_comb_s_id {R : Type*} [CommRing R] (q X : R) :
    let NuP := 1 + (1 - q) * X; let NuM := 1 - (1 - q) * X
    let osuP := (1 - q * X) - X ^ 2 * NuP; let osuM := (1 + q * X) - X ^ 2 * NuM
    let Q1m := 1 - (q + 1) * X + (q - 1) * X ^ 2; let Q1p := 1 + (q + 1) * X + (q - 1) * X ^ 2
    let Q2m := 1 - (q - 1) * X - (q - 1) * X ^ 2; let Q2p := 1 + (q - 1) * X - (q - 1) * X ^ 2
    let Bw := q ^ 3 * X ^ 4 - q ^ 3 * X ^ 2 - 3 * q ^ 2 * X ^ 4 + q ^ 2 * X ^ 2 +
      3 * q * X ^ 4 - q * X ^ 2 - X ^ 4 + q + X ^ 2 + 1
    osuM * NuP * Q1p * Q2p * (X ^ 2 * NuP + q * osuP) +
        osuP * NuM * Q1m * Q2m * (X ^ 2 * NuM + q * osuM) + 2 * (Q1m * Q1p) * (Q2m * Q2p) =
      2 * osuP * osuM * Bw := by
  intro NuP NuM osuP osuM Q1m Q1p Q2m Q2p Bw
  dsimp only [NuP, NuM, osuP, osuM, Q1m, Q1p, Q2m, Q2p, Bw]; ring

private lemma sec3_diag_comb_c_id {R : Type*} [CommRing R] (q X : R) :
    let NuP := 1 + (1 - q) * X; let NuM := 1 - (1 - q) * X
    let osuP := (1 - q * X) - X ^ 2 * NuP; let osuM := (1 + q * X) - X ^ 2 * NuM
    let Q1m := 1 - (q + 1) * X + (q - 1) * X ^ 2; let Q1p := 1 + (q + 1) * X + (q - 1) * X ^ 2
    let Q2m := 1 - (q - 1) * X - (q - 1) * X ^ 2; let Q2p := 1 + (q - 1) * X - (q - 1) * X ^ 2
    let P1w := Q1m * Q1p; let P2w := Q2m * Q2p
    let Bw := q ^ 3 * X ^ 4 - q ^ 3 * X ^ 2 - 3 * q ^ 2 * X ^ 4 + q ^ 2 * X ^ 2 +
      3 * q * X ^ 4 - q * X ^ 2 - X ^ 4 + q + X ^ 2 + 1
    let M0q := -(q - 1) * (1 - 2 * (q ^ 2 + 1) * X ^ 2 + (q ^ 4 + 4 * q ^ 2 - 4 * q - 1) * X ^ 4 -
      2 * (q ^ 2 + 1) * (q - 1) ^ 2 * X ^ 6 + (q - 1) ^ 4 * X ^ 8)
    let Aw := 1 - 3 * (q ^ 2 + 1) * X ^ 2 + q * (3 * q ^ 3 + 10 * q - 2) * X ^ 4 -
      (q ^ 2 + 1) * (q ^ 4 + 11 * q ^ 2 - 6 * q - 4) * X ^ 6 +
      (q - 1) * (6 * q ^ 5 + 17 * q ^ 3 - 7 * q ^ 2 - 5 * q - 3) * X ^ 8 -
      (q ^ 2 + 1) * (q ^ 4 + 11 * q ^ 2 - 6 * q - 4) * (q - 1) ^ 2 * X ^ 10 +
      q * (3 * q ^ 3 + 10 * q - 2) * (q - 1) ^ 4 * X ^ 12 -
      3 * (q ^ 2 + 1) * (q - 1) ^ 6 * X ^ 14 + (q - 1) ^ 8 * X ^ 16;
    -2 * (X ^ 2 - 1) * P1w ^ 2 * P2w ^ 2 +
        X ^ 6 * (osuM * NuP ^ 2 * Q1p ^ 2 * Q2p ^ 2 + osuP * NuM ^ 2 * Q1m ^ 2 * Q2m ^ 2) +
        2 * X ^ 3 * P1w * P2w * (osuM * NuP * Q1p * Q2p - osuP * NuM * Q1m * Q2m) =
      2 * osuP * osuM * (Aw + X ^ 4 * Bw * M0q) := by
  intro NuP NuM osuP osuM Q1m Q1p Q2m Q2p P1w P2w Bw M0q Aw
  dsimp only [NuP, NuM, osuP, osuM, Q1m, Q1p, Q2m, Q2p, P1w, P2w, Bw, M0q, Aw]; ring

private lemma sec3_diag_comb_assemble {R : Type*} [CommRing R]
    {X q DuP NuP DuM NuM osuP osuM Q1m Q1p Q2m Q2p P1w P2w Bw Aw M0q g1 gt1 s Tp3 Tm3 : R}
    (hP12 : P1w * P2w = Q1m * Q2m * Q1p * Q2p)
    (hgt' : 2 * P1w * P2w * gt1 = X ^ 4 * M0q + X ^ 4 * Bw * s)
    (hs_id : osuM * NuP * Q1p * Q2p * (X ^ 2 * NuP + q * osuP) +
        osuP * NuM * Q1m * Q2m * (X ^ 2 * NuM + q * osuM) + 2 * P1w * P2w =
      2 * osuP * osuM * Bw)
    (hc_id : -2 * (X ^ 2 - 1) * P1w ^ 2 * P2w ^ 2 +
        X ^ 6 * (osuM * NuP ^ 2 * Q1p ^ 2 * Q2p ^ 2 + osuP * NuM ^ 2 * Q1m ^ 2 * Q2m ^ 2) +
        2 * X ^ 3 * P1w * P2w * (osuM * NuP * Q1p * Q2p - osuP * NuM * Q1m * Q2m) =
      2 * osuP * osuM * (Aw + X ^ 4 * Bw * M0q))
    (hthm : 2 * X * DuP * DuM * osuP ^ 2 * osuM ^ 2 * g1 =
      -2 * X ^ 5 * (X ^ 2 - 1) * DuP * DuM * osuP * osuM - X ^ 2 * DuM * osuM ^ 2 * Tp3 +
        X ^ 2 * DuP * osuP ^ 2 * Tm3 - 4 * X ^ 5 * DuP * DuM * osuP * osuM * gt1)
    (hbp : Q1m ^ 2 * Q2m ^ 2 * Tp3 = DuP * osuP * (-X ^ 9 * NuP ^ 2 -
      2 * X ^ 6 * NuP * Q1m * Q2m + 2 * X ^ 3 * NuP * Q1m * Q2m * (X ^ 2 * NuP + q * osuP) * gt1))
    (hbm : Q1p ^ 2 * Q2p ^ 2 * Tm3 = DuM * osuM * (-(-X) ^ 9 * NuM ^ 2 -
      2 * (-X) ^ 6 * NuM * Q1p * Q2p +
      2 * (-X) ^ 3 * NuM * Q1p * Q2p * ((-X) ^ 2 * NuM + q * osuM) * gt1)) :
    4 * X * DuP * DuM * osuP ^ 2 * osuM ^ 2 * P1w * P2w * (P1w ^ 2 * P2w ^ 2 * g1) =
      4 * X * DuP * DuM * osuP ^ 2 * osuM ^ 2 * P1w * P2w * (X ^ 4 * Aw - X ^ 8 * Bw ^ 2 * s) := by
  have h12 : Q1p ^ 2 * Q2p ^ 2 * Q1m * Q2m = Q1p * Q2p * (P1w * P2w) := by
    linear_combination -Q1p * Q2p * hP12
  have h21 : Q1m ^ 2 * Q2m ^ 2 * Q1p * Q2p = Q1m * Q2m * (P1w * P2w) := by
    linear_combination -Q1m * Q2m * hP12
  have hP12_3 : P1w ^ 3 * P2w ^ 3 = P1w * P2w * (Q1m ^ 2 * Q2m ^ 2 * Q1p ^ 2 * Q2p ^ 2) := by
    linear_combination (P1w ^ 2 * P2w ^ 2 + P1w * P2w * Q1m * Q2m * Q1p * Q2p) * hP12
  have hTp : 2 * P1w ^ 3 * P2w ^ 3 * (-X ^ 2 * DuM * osuM ^ 2 * Tp3) =
      2 * X ^ 5 * DuP * DuM * osuP * osuM * P1w * P2w *
        ((X ^ 6 * osuM * NuP ^ 2 * Q1p ^ 2 * Q2p ^ 2 +
            2 * X ^ 3 * osuM * NuP * P1w * P2w * Q1p * Q2p) -
          (osuM * NuP * Q1p * Q2p * (X ^ 2 * NuP + q * osuP)) * (2 * P1w * P2w * gt1)) := by
    have hm := congrArg (-2 * X ^ 2 * DuM * osuM ^ 2 * P1w * P2w * Q1p ^ 2 * Q2p ^ 2 * ·) hbp
    have hL : -2 * X ^ 2 * DuM * osuM ^ 2 * P1w * P2w * Q1p ^ 2 * Q2p ^ 2 *
          (Q1m ^ 2 * Q2m ^ 2 * Tp3) =
        2 * P1w ^ 3 * P2w ^ 3 * (-X ^ 2 * DuM * osuM ^ 2 * Tp3) := by
      linear_combination (2 * X ^ 2 * DuM * osuM ^ 2 * Tp3) * hP12_3
    have hR : -2 * X ^ 2 * DuM * osuM ^ 2 * P1w * P2w * Q1p ^ 2 * Q2p ^ 2 *
          (DuP * osuP * (-X ^ 9 * NuP ^ 2 - 2 * X ^ 6 * NuP * Q1m * Q2m +
            2 * X ^ 3 * NuP * Q1m * Q2m * (X ^ 2 * NuP + q * osuP) * gt1)) =
        2 * X ^ 5 * DuP * DuM * osuP * osuM * P1w * P2w *
          ((X ^ 6 * osuM * NuP ^ 2 * Q1p ^ 2 * Q2p ^ 2 +
              2 * X ^ 3 * osuM * NuP * P1w * P2w * Q1p * Q2p) -
            (osuM * NuP * Q1p * Q2p * (X ^ 2 * NuP + q * osuP)) * (2 * P1w * P2w * gt1)) := by
      linear_combination (4 * X ^ 5 * DuP * DuM * osuP * osuM ^ 2 * NuP * P1w * P2w *
        (X ^ 3 - (X ^ 2 * NuP + q * osuP) * gt1)) * h12
    rw [← hL, ← hR, hm]
  have hTm : 2 * P1w ^ 3 * P2w ^ 3 * (X ^ 2 * DuP * osuP ^ 2 * Tm3) =
      2 * X ^ 5 * DuP * DuM * osuP * osuM * P1w * P2w *
        ((X ^ 6 * osuP * NuM ^ 2 * Q1m ^ 2 * Q2m ^ 2 -
            2 * X ^ 3 * osuP * NuM * P1w * P2w * Q1m * Q2m) -
          (osuP * NuM * Q1m * Q2m * (X ^ 2 * NuM + q * osuM)) * (2 * P1w * P2w * gt1)) := by
    have hm := congrArg (2 * X ^ 2 * DuP * osuP ^ 2 * P1w * P2w * Q1m ^ 2 * Q2m ^ 2 * ·) hbm
    have hL : 2 * X ^ 2 * DuP * osuP ^ 2 * P1w * P2w * Q1m ^ 2 * Q2m ^ 2 *
          (Q1p ^ 2 * Q2p ^ 2 * Tm3) =
        2 * P1w ^ 3 * P2w ^ 3 * (X ^ 2 * DuP * osuP ^ 2 * Tm3) := by
      linear_combination -(2 * X ^ 2 * DuP * osuP ^ 2 * Tm3) * hP12_3
    have hR : 2 * X ^ 2 * DuP * osuP ^ 2 * P1w * P2w * Q1m ^ 2 * Q2m ^ 2 *
          (DuM * osuM * (-(-X) ^ 9 * NuM ^ 2 - 2 * (-X) ^ 6 * NuM * Q1p * Q2p +
            2 * (-X) ^ 3 * NuM * Q1p * Q2p * ((-X) ^ 2 * NuM + q * osuM) * gt1)) =
        2 * X ^ 5 * DuP * DuM * osuP * osuM * P1w * P2w *
          ((X ^ 6 * osuP * NuM ^ 2 * Q1m ^ 2 * Q2m ^ 2 -
              2 * X ^ 3 * osuP * NuM * P1w * P2w * Q1m * Q2m) -
            (osuP * NuM * Q1m * Q2m * (X ^ 2 * NuM + q * osuM)) * (2 * P1w * P2w * gt1)) := by
      linear_combination (-4 * X ^ 5 * DuP * DuM * osuP ^ 2 * osuM * NuM * P1w * P2w *
        (X ^ 3 + (X ^ 2 * NuM + q * osuM) * gt1)) * h21
    rw [← hL, ← hR, hm]
  have h1 := congrArg (2 * P1w ^ 3 * P2w ^ 3 * ·) hthm
  have hL_eq : 2 * P1w ^ 3 * P2w ^ 3 * (2 * X * DuP * DuM * osuP ^ 2 * osuM ^ 2 * g1) =
      4 * X * DuP * DuM * osuP ^ 2 * osuM ^ 2 * P1w * P2w * (P1w ^ 2 * P2w ^ 2 * g1) := by ring
  have hR_split :
      2 * P1w ^ 3 * P2w ^ 3 * (-2 * X ^ 5 * (X ^ 2 - 1) * DuP * DuM * osuP * osuM -
        X ^ 2 * DuM * osuM ^ 2 * Tp3 + X ^ 2 * DuP * osuP ^ 2 * Tm3 -
        4 * X ^ 5 * DuP * DuM * osuP * osuM * gt1) =
      2 * P1w ^ 3 * P2w ^ 3 * (-2 * X ^ 5 * (X ^ 2 - 1) * DuP * DuM * osuP * osuM) +
        2 * P1w ^ 3 * P2w ^ 3 * (-X ^ 2 * DuM * osuM ^ 2 * Tp3) +
        2 * P1w ^ 3 * P2w ^ 3 * (X ^ 2 * DuP * osuP ^ 2 * Tm3) -
        2 * P1w ^ 3 * P2w ^ 3 * (4 * X ^ 5 * DuP * DuM * osuP * osuM * gt1) := by ring
  rw [hL_eq, hR_split, hTp, hTm] at h1
  have hR_col :
      2 * P1w ^ 3 * P2w ^ 3 * (-2 * X ^ 5 * (X ^ 2 - 1) * DuP * DuM * osuP * osuM) +
        2 * X ^ 5 * DuP * DuM * osuP * osuM * P1w * P2w *
          ((X ^ 6 * osuM * NuP ^ 2 * Q1p ^ 2 * Q2p ^ 2 +
              2 * X ^ 3 * osuM * NuP * P1w * P2w * Q1p * Q2p) -
            (osuM * NuP * Q1p * Q2p * (X ^ 2 * NuP + q * osuP)) * (2 * P1w * P2w * gt1)) +
        2 * X ^ 5 * DuP * DuM * osuP * osuM * P1w * P2w *
          ((X ^ 6 * osuP * NuM ^ 2 * Q1m ^ 2 * Q2m ^ 2 -
              2 * X ^ 3 * osuP * NuM * P1w * P2w * Q1m * Q2m) -
            (osuP * NuM * Q1m * Q2m * (X ^ 2 * NuM + q * osuM)) * (2 * P1w * P2w * gt1)) -
        2 * P1w ^ 3 * P2w ^ 3 * (4 * X ^ 5 * DuP * DuM * osuP * osuM * gt1) =
      2 * X ^ 5 * DuP * DuM * osuP * osuM * P1w * P2w *
        ((-2 * (X ^ 2 - 1) * P1w ^ 2 * P2w ^ 2 +
            X ^ 6 * (osuM * NuP ^ 2 * Q1p ^ 2 * Q2p ^ 2 + osuP * NuM ^ 2 * Q1m ^ 2 * Q2m ^ 2) +
            2 * X ^ 3 * P1w * P2w * (osuM * NuP * Q1p * Q2p - osuP * NuM * Q1m * Q2m)) -
          (osuM * NuP * Q1p * Q2p * (X ^ 2 * NuP + q * osuP) +
            osuP * NuM * Q1m * Q2m * (X ^ 2 * NuM + q * osuM) + 2 * P1w * P2w) *
              (2 * P1w * P2w * gt1)) := by ring
  rw [hR_col, hc_id, hs_id, hgt'] at h1
  rw [h1]; ring

private lemma sec3_diag_univ_poly_solve {R : Type*} [CommRing R]
    (q X g1 gt1 sw P1x P2x Bx Ax : R) {Tp3 Tm3 : R}
    (hP1x : P1x = q ^ 2 * (X ^ 2) ^ 2 - q ^ 2 * X ^ 2 - 2 * q * (X ^ 2) ^ 2 +
      (X ^ 2) ^ 2 - 3 * X ^ 2 + 1)
    (hP2x : P2x = q ^ 2 * (X ^ 2) ^ 2 - q ^ 2 * X ^ 2 - 2 * q * (X ^ 2) ^ 2 +
      (X ^ 2) ^ 2 + X ^ 2 + 1)
    (hBx : Bx = q ^ 3 * (X ^ 2) ^ 2 - q ^ 3 * X ^ 2 - 3 * q ^ 2 * (X ^ 2) ^ 2 +
      q ^ 2 * X ^ 2 + 3 * q * (X ^ 2) ^ 2 - q * X ^ 2 - (X ^ 2) ^ 2 + q + X ^ 2 + 1)
    (hAx : Ax = 1 - 3 * (q ^ 2 + 1) * X ^ 2 + q * (3 * q ^ 3 + 10 * q - 2) * (X ^ 2) ^ 2 -
      (q ^ 2 + 1) * (q ^ 4 + 11 * q ^ 2 - 6 * q - 4) * (X ^ 2) ^ 3 +
      (q - 1) * (6 * q ^ 5 + 17 * q ^ 3 - 7 * q ^ 2 - 5 * q - 3) * (X ^ 2) ^ 4 -
      (q ^ 2 + 1) * (q ^ 4 + 11 * q ^ 2 - 6 * q - 4) * (q - 1) ^ 2 * (X ^ 2) ^ 5 +
      q * (3 * q ^ 3 + 10 * q - 2) * (q - 1) ^ 4 * (X ^ 2) ^ 6 -
      3 * (q ^ 2 + 1) * (q - 1) ^ 6 * (X ^ 2) ^ 7 + (q - 1) ^ 8 * (X ^ 2) ^ 8)
    (hgt : 2 * P1x * P2x * gt1 =
      -(q - 1) * (X ^ 2) ^ 2 * (1 - 2 * (q ^ 2 + 1) * X ^ 2 +
          (q ^ 4 + 4 * q ^ 2 - 4 * q - 1) * (X ^ 2) ^ 2 -
          2 * (q ^ 2 + 1) * (q - 1) ^ 2 * (X ^ 2) ^ 3 + (q - 1) ^ 4 * (X ^ 2) ^ 4) +
        (X ^ 2) ^ 2 * Bx * sw)
    (hthm : 2 * X * (1 - q * X) * (1 + q * X) *
        ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) ^ 2 *
        ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) ^ 2 * g1 =
      -2 * X ^ 5 * (X ^ 2 - 1) * (1 - q * X) * (1 + q * X) *
          ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) *
          ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) -
        X ^ 2 * (1 + q * X) * ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) ^ 2 * Tp3 +
        X ^ 2 * (1 - q * X) * ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) ^ 2 * Tm3 -
        4 * X ^ 5 * (1 - q * X) * (1 + q * X) *
          ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) *
          ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) * gt1)
    (hbp : (1 - (q + 1) * X + (q - 1) * X ^ 2) ^ 2 *
        (1 - (q - 1) * X - (q - 1) * X ^ 2) ^ 2 * Tp3 =
      (1 - q * X) * ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) *
        (-X ^ 9 * (1 + (1 - q) * X) ^ 2 -
          2 * X ^ 6 * (1 + (1 - q) * X) * (1 - (q + 1) * X + (q - 1) * X ^ 2) *
            (1 - (q - 1) * X - (q - 1) * X ^ 2) +
          2 * X ^ 3 * (1 + (1 - q) * X) * (1 - (q + 1) * X + (q - 1) * X ^ 2) *
            (1 - (q - 1) * X - (q - 1) * X ^ 2) *
            (X ^ 2 * (1 + (1 - q) * X) +
              q * ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X))) * gt1))
    (hbm : (1 + (q + 1) * X + (q - 1) * X ^ 2) ^ 2 *
        (1 + (q - 1) * X - (q - 1) * X ^ 2) ^ 2 * Tm3 =
      (1 + q * X) * ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) *
        (-(-X) ^ 9 * (1 - (1 - q) * X) ^ 2 -
          2 * (-X) ^ 6 * (1 - (1 - q) * X) * (1 + (q + 1) * X + (q - 1) * X ^ 2) *
            (1 + (q - 1) * X - (q - 1) * X ^ 2) +
          2 * (-X) ^ 3 * (1 - (1 - q) * X) * (1 + (q + 1) * X + (q - 1) * X ^ 2) *
            (1 + (q - 1) * X - (q - 1) * X ^ 2) *
            ((-X) ^ 2 * (1 - (1 - q) * X) +
              q * ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X))) * gt1)) :
    4 * X * (1 - q * X) * (1 + q * X) *
        ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) ^ 2 *
        ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) ^ 2 * P1x * P2x *
        (P1x ^ 2 * P2x ^ 2 * g1) =
      4 * X * (1 - q * X) * (1 + q * X) *
        ((1 - q * X) - X ^ 2 * (1 + (1 - q) * X)) ^ 2 *
        ((1 + q * X) - X ^ 2 * (1 - (1 - q) * X)) ^ 2 * P1x * P2x *
        ((X ^ 2) ^ 2 * Ax - (X ^ 2) ^ 4 * Bx ^ 2 * sw) := by
  set Q1m := 1 - (q + 1) * X + (q - 1) * X ^ 2
  set Q1p := 1 + (q + 1) * X + (q - 1) * X ^ 2
  set Q2m := 1 - (q - 1) * X - (q - 1) * X ^ 2
  set Q2p := 1 + (q - 1) * X - (q - 1) * X ^ 2
  set P1w := Q1m * Q1p; set P2w := Q2m * Q2p
  set Bw := q ^ 3 * X ^ 4 - q ^ 3 * X ^ 2 - 3 * q ^ 2 * X ^ 4 + q ^ 2 * X ^ 2 +
    3 * q * X ^ 4 - q * X ^ 2 - X ^ 4 + q + X ^ 2 + 1
  set M0q := -(q - 1) * (1 - 2 * (q ^ 2 + 1) * X ^ 2 +
    (q ^ 4 + 4 * q ^ 2 - 4 * q - 1) * X ^ 4 -
    2 * (q ^ 2 + 1) * (q - 1) ^ 2 * X ^ 6 + (q - 1) ^ 4 * X ^ 8)
  set Aw := 1 - 3 * (q ^ 2 + 1) * X ^ 2 + q * (3 * q ^ 3 + 10 * q - 2) * X ^ 4 -
    (q ^ 2 + 1) * (q ^ 4 + 11 * q ^ 2 - 6 * q - 4) * X ^ 6 +
    (q - 1) * (6 * q ^ 5 + 17 * q ^ 3 - 7 * q ^ 2 - 5 * q - 3) * X ^ 8 -
    (q ^ 2 + 1) * (q ^ 4 + 11 * q ^ 2 - 6 * q - 4) * (q - 1) ^ 2 * X ^ 10 +
    q * (3 * q ^ 3 + 10 * q - 2) * (q - 1) ^ 4 * X ^ 12 -
    3 * (q ^ 2 + 1) * (q - 1) ^ 6 * X ^ 14 + (q - 1) ^ 8 * X ^ 16
  have hP1eq : P1x = P1w := by rw [hP1x]; dsimp only [P1w, Q1m, Q1p]; ring
  have hP2eq : P2x = P2w := by rw [hP2x]; dsimp only [P2w, Q2m, Q2p]; ring
  have hBeq : Bx = Bw := by rw [hBx]; dsimp only [Bw]; ring
  have hAeq : Ax = Aw := by rw [hAx]; dsimp only [Aw]; ring
  have hP12 : P1w * P2w = Q1m * Q2m * Q1p * Q2p := by ring
  have hs_id := sec3_diag_comb_s_id q X; dsimp only at hs_id
  rw [show 2 * (Q1m * Q1p) * (Q2m * Q2p) = 2 * P1w * P2w by ring] at hs_id
  have hc_id := sec3_diag_comb_c_id q X; dsimp only at hc_id
  have hM0eq : -(q - 1) * (X ^ 2) ^ 2 * (1 - 2 * (q ^ 2 + 1) * X ^ 2 +
      (q ^ 4 + 4 * q ^ 2 - 4 * q - 1) * (X ^ 2) ^ 2 -
      2 * (q ^ 2 + 1) * (q - 1) ^ 2 * (X ^ 2) ^ 3 + (q - 1) ^ 4 * (X ^ 2) ^ 4) =
      X ^ 4 * M0q := by dsimp only [M0q]; ring
  have hX4 : (X ^ 2) ^ 2 = X ^ 4 := by ring
  have hX8 : (X ^ 2) ^ 4 = X ^ 8 := by ring
  have hgt' : 2 * P1w * P2w * gt1 = X ^ 4 * M0q + X ^ 4 * Bw * sw := by
    rw [← hP1eq, ← hP2eq, ← hBeq, ← hM0eq, ← hX4]; exact hgt
  have hcomb := sec3_diag_comb_assemble hP12 hgt' hs_id hc_id hthm hbp hbm
  rw [hP1eq, hP2eq, hBeq, hAeq, hX4, hX8]
  exact hcomb

private lemma sec3_diag_elim_setup_core
    (qC X up um g1 gbtp gbtm gtp gtm gt1 : (Polynomial ℚ)⟦X⟧)
    (hupW : (1 - qC * X) * up = 1 + (1 - qC) * X)
    (humW : (1 + qC * X) * um = 1 - (1 - qC) * X)
    (hmwP1 : ((1 - qC ^ 2 * X ^ 2) * (1 - X ^ 2 * up) ^ 2 -
        X ^ 4 * up * (-X ^ 2 * up * (2 * qC - 1) + 2 * qC)) * gbtp = X ^ 4 * (1 - X ^ 2 * up))
    (hmwP2 : ((1 - qC ^ 2 * X ^ 2) * (1 - up) * (1 - X ^ 2 * up) +
        qC * X ^ 2 * (1 - X ^ 2 * up) -
        qC * X ^ 4 * up * (1 - up) + X ^ 4 * up) * (1 - X ^ 2 * up) * gtp =
      X ^ 4 * (1 - up) * (1 - X ^ 2 * up) +
        (X ^ 6 * up ^ 2 + qC * X ^ 4 * up * (1 - X ^ 2 * up)) * (1 - up) * gbtp +
        (X ^ 4 * up + qC * X ^ 2 * (1 - X ^ 2 * up)) * (1 - X ^ 2 * up) * gt1)
    (hmwM1 : ((1 - qC ^ 2 * (-X) ^ 2) * (1 - (-X) ^ 2 * um) ^ 2 -
        (-X) ^ 4 * um * (-(-X) ^ 2 * um * (2 * qC - 1) + 2 * qC)) * gbtm =
      (-X) ^ 4 * (1 - (-X) ^ 2 * um))
    (hmwM2 : ((1 - qC ^ 2 * (-X) ^ 2) * (1 - um) * (1 - (-X) ^ 2 * um) +
        qC * (-X) ^ 2 * (1 - (-X) ^ 2 * um) -
        qC * (-X) ^ 4 * um * (1 - um) + (-X) ^ 4 * um) * (1 - (-X) ^ 2 * um) * gtm =
      (-X) ^ 4 * (1 - um) * (1 - (-X) ^ 2 * um) +
        ((-X) ^ 6 * um ^ 2 + qC * (-X) ^ 4 * um * (1 - (-X) ^ 2 * um)) * (1 - um) * gbtm +
        ((-X) ^ 4 * um + qC * (-X) ^ 2 * (1 - (-X) ^ 2 * um)) * (1 - (-X) ^ 2 * um) * gt1)
    (hthm : (up - um) * (1 - X ^ 2 * up) ^ 2 * (1 - X ^ 2 * um) ^ 2 * g1 =
      X ^ 2 * (X ^ 2 - 1) * (1 - up) * (1 - um) * (up - um) * (1 - X ^ 2 * up) *
          (1 - X ^ 2 * um) +
        X ^ 4 * (1 - up) * (1 - um) *
          (up ^ 2 * (1 - up) * (1 - X ^ 2 * um) ^ 2 * gbtp -
            um ^ 2 * (1 - um) * (1 - X ^ 2 * up) ^ 2 * gbtm) -
        X ^ 2 * up * (1 - up) * (1 - um) * (1 - X ^ 2 * up) * (1 - X ^ 2 * um) ^ 2 *
          ((1 - qC * (1 - up)) * gtp + (1 - qC * (1 - up)) * gtp) +
        X ^ 2 * um * (1 - up) * (1 - um) * (1 - X ^ 2 * up) ^ 2 * (1 - X ^ 2 * um) *
          ((1 - qC * (1 - um)) * gtm + (1 - qC * (1 - um)) * gtm) +
        X ^ 2 * (1 - up) * (1 - um) * (up - um) * (1 - X ^ 2 * up) * (1 - X ^ 2 * um) *
          (gt1 + gt1)) :
    ∃ Tp3 Tm3 : (Polynomial ℚ)⟦X⟧,
      (2 * X * (1 - qC * X) * (1 + qC * X) *
          ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) ^ 2 *
          ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) ^ 2 * g1 =
        -2 * X ^ 5 * (X ^ 2 - 1) * (1 - qC * X) * (1 + qC * X) *
            ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) *
            ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) -
          X ^ 2 * (1 + qC * X) * ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) ^ 2 * Tp3 +
          X ^ 2 * (1 - qC * X) * ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) ^ 2 * Tm3 -
          4 * X ^ 5 * (1 - qC * X) * (1 + qC * X) *
            ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) *
            ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) * gt1) ∧
      ((1 - (qC + 1) * X + (qC - 1) * X ^ 2) ^ 2 *
          (1 - (qC - 1) * X - (qC - 1) * X ^ 2) ^ 2 * Tp3 =
        (1 - qC * X) * ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) *
          (-X ^ 9 * (1 + (1 - qC) * X) ^ 2 -
            2 * X ^ 6 * (1 + (1 - qC) * X) * (1 - (qC + 1) * X + (qC - 1) * X ^ 2) *
              (1 - (qC - 1) * X - (qC - 1) * X ^ 2) +
            2 * X ^ 3 * (1 + (1 - qC) * X) * (1 - (qC + 1) * X + (qC - 1) * X ^ 2) *
              (1 - (qC - 1) * X - (qC - 1) * X ^ 2) *
              (X ^ 2 * (1 + (1 - qC) * X) +
                qC * ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X))) * gt1)) ∧
      ((1 + (qC + 1) * X + (qC - 1) * X ^ 2) ^ 2 *
          (1 + (qC - 1) * X - (qC - 1) * X ^ 2) ^ 2 * Tm3 =
        (1 + qC * X) * ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) *
          (-(-X) ^ 9 * (1 - (1 - qC) * X) ^ 2 -
            2 * (-X) ^ 6 * (1 - (1 - qC) * X) * (1 + (qC + 1) * X + (qC - 1) * X ^ 2) *
              (1 + (qC - 1) * X - (qC - 1) * X ^ 2) +
            2 * (-X) ^ 3 * (1 - (1 - qC) * X) * (1 + (qC + 1) * X + (qC - 1) * X ^ 2) *
              (1 + (qC - 1) * X - (qC - 1) * X ^ 2) *
              ((-X) ^ 2 * (1 - (1 - qC) * X) +
                qC * ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X))) * gt1)) := by
  let Tp3 := X ^ 4 * (1 + (1 - qC) * X) ^ 2 * (-X) * gbtp -
    2 * X ^ 2 * (1 + (1 - qC) * X) * ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) * gtp
  let Tm3 := (-X) ^ 4 * (1 - (1 - qC) * X) ^ 2 * X * gbtm -
    2 * (-X) ^ 2 * (1 - (1 - qC) * X) * ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) * gtm
  exact ⟨Tp3, Tm3, sec3_thm3_2_diag_elim_alg rfl rfl hupW humW hthm,
    sec3_branch_elim_id rfl hupW hmwP1 hmwP2,
    sec3_branch_elim_id_neg rfl humW hmwM1 hmwM2⟩

private lemma sec3_diag_elim_setup {qC X g1 gt1 : (Polynomial ℚ)⟦X⟧}
    (hqC : qC = PowerSeries.C (Polynomial.X : Polynomial ℚ))
    (hX : X = PowerSeries.X)
    (hg1 : g1 = sec3DiagWMap (sec3EvalPQAlg Polynomial.X Polynomial.X) (expandX2 G_series))
    (hgt1 : gt1 = sec3DiagWMap (sec3EvalPQAlg Polynomial.X Polynomial.X) (expandX2 G_t_series)) :
    ∃ Tp3 Tm3 : (Polynomial ℚ)⟦X⟧,
      (2 * X * (1 - qC * X) * (1 + qC * X) *
          ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) ^ 2 *
          ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) ^ 2 * g1 =
        -2 * X ^ 5 * (X ^ 2 - 1) * (1 - qC * X) * (1 + qC * X) *
            ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) *
            ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) -
          X ^ 2 * (1 + qC * X) * ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) ^ 2 * Tp3 +
          X ^ 2 * (1 - qC * X) * ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) ^ 2 * Tm3 -
          4 * X ^ 5 * (1 - qC * X) * (1 + qC * X) *
            ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) *
            ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) * gt1) ∧
      ((1 - (qC + 1) * X + (qC - 1) * X ^ 2) ^ 2 *
          (1 - (qC - 1) * X - (qC - 1) * X ^ 2) ^ 2 * Tp3 =
        (1 - qC * X) * ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) *
          (-X ^ 9 * (1 + (1 - qC) * X) ^ 2 -
            2 * X ^ 6 * (1 + (1 - qC) * X) * (1 - (qC + 1) * X + (qC - 1) * X ^ 2) *
              (1 - (qC - 1) * X - (qC - 1) * X ^ 2) +
            2 * X ^ 3 * (1 + (1 - qC) * X) * (1 - (qC + 1) * X + (qC - 1) * X ^ 2) *
              (1 - (qC - 1) * X - (qC - 1) * X ^ 2) *
              (X ^ 2 * (1 + (1 - qC) * X) +
                qC * ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X))) * gt1)) ∧
      ((1 + (qC + 1) * X + (qC - 1) * X ^ 2) ^ 2 *
          (1 + (qC - 1) * X - (qC - 1) * X ^ 2) ^ 2 * Tm3 =
        (1 + qC * X) * ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) *
          (-(-X) ^ 9 * (1 - (1 - qC) * X) ^ 2 -
            2 * (-X) ^ 6 * (1 - (1 - qC) * X) * (1 + (qC + 1) * X + (qC - 1) * X ^ 2) *
              (1 + (qC - 1) * X - (qC - 1) * X ^ 2) +
            2 * (-X) ^ 3 * (1 - (1 - qC) * X) * (1 + (qC + 1) * X + (qC - 1) * X ^ 2) *
              (1 + (qC - 1) * X - (qC - 1) * X ^ 2) *
              ((-X) ^ 2 * (1 - (1 - qC) * X) +
                qC * ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X))) * gt1)) := by
  let q : Polynomial ℚ := Polynomial.X
  let φ : CoeffPQ →+* Polynomial ℚ := sec3EvalPQAlg q q
  let ψ : BivSeries →+* (Polynomial ℚ)⟦X⟧ := sec3DiagWMap φ
  have hψ_p : ψ pSer = qC := by
    rw [hqC]; change sec3DiagWMap φ pSer = _
    rw [sec3DiagWMap_pSer, sec3EvalPQAlg_pVar]
  have hψ_q : ψ qSer = qC := by
    rw [hqC]; change sec3DiagWMap φ qSer = _
    rw [sec3DiagWMap_qSer, sec3EvalPQAlg_qVar]
  have hψ_x : ψ xSer = X := by
    rw [hX]; change sec3DiagWMap φ xSer = _
    exact sec3DiagWMap_xSer φ
  have hψ_y : ψ ySer = X ^ 2 := by
    rw [hX]; change sec3DiagWMap φ ySer = _
    exact sec3DiagWMap_ySer φ
  have hg1_ψ : ψ (expandX2 G_series) = g1 := hg1.symm
  have hgt1_ψ : ψ (expandX2 G_t_series) = gt1 := hgt1.symm
  have hradW : ψ sec3FullRad = 1 := by
    refine (PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_).trans PowerSeries.posSqrt_one
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      change PowerSeries.coeff 0 (sec3DiagWMap φ sec3FullRad) = 1
      rw [coeff_sec3DiagWMap, sec3FullRad_def]
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.dvd_zero,
        ↓reduceIte, Nat.zero_div, sec3_bivCoeff_zero_zero,
        PowerSeries.constantCoeff_posSqrt, map_one]
    · have hsq : sec3FullRad ^ 2 =
          1 + (algebraMap ℚ BivSeries (1 / 4)) * (pSer - qSer) ^ 2 * xSer ^ 2 := by
        rw [sec3FullRad_def]; exact PowerSeries.posSqrt_sq constantCoeff_sec3FullRad_arg
      have hm := congrArg ψ hsq
      simp only [map_pow, map_add, map_mul, map_sub, map_one, hψ_p, hψ_q, sub_self] at hm
      simpa using hm
  have hupW : (1 - qC * X) * ψ sec3RootPlus = 1 + (1 - qC) * X := by
    have h1 := congrArg ψ one_sub_sec3Roots_mul.1
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
      hψ_p, hψ_q, hψ_x, hradW] at h1
    have h2ne : (2 * (1 + qC * X) : (Polynomial ℚ)⟦X⟧) ≠ 0 := fun hz ↦ by
      have hc := congrArg PowerSeries.constantCoeff hz
      rw [hqC, hX] at hc
      simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_X,
        mul_zero, add_zero, mul_one, map_zero] at hc
      have := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hc; simp at this
    exact mul_left_cancel₀ h2ne (by linear_combination -h1)
  have humW : (1 + qC * X) * ψ sec3RootMinus = 1 - (1 - qC) * X := by
    have h1 := congrArg ψ one_sub_sec3Roots_mul.2
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
      hψ_p, hψ_q, hψ_x, hradW] at h1
    have h2ne : (2 * (1 - qC * X) : (Polynomial ℚ)⟦X⟧) ≠ 0 := fun hz ↦ by
      have hc := congrArg PowerSeries.constantCoeff hz
      rw [hqC, hX] at hc
      simp only [map_mul, map_sub, map_one, map_ofNat, PowerSeries.constantCoeff_X,
        mul_zero, sub_zero, mul_one, map_zero] at hc
      have := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hc; simp at this
    exact mul_left_cancel₀ h2ne (by linear_combination -h1)
  have hmapW : ∀ {W : (Polynomial ℚ)⟦X⟧} {u : BivSeries},
      W ^ 2 = X ^ 2 →
      ((1 - qC ^ 2 * W ^ 2) * (1 - W ^ 2 * ψ u) ^ 2 -
          W ^ 4 * ψ u * (-W ^ 2 * ψ u * (2 * qC - 1) + 2 * qC)) *
        ψ (evalU (fun a ↦ expandX2 (G_bt_a a)) u) = W ^ 4 * (1 - W ^ 2 * ψ u) ∧
      ((1 - qC ^ 2 * W ^ 2) * (1 - ψ u) * (1 - W ^ 2 * ψ u) + qC * W ^ 2 * (1 - W ^ 2 * ψ u) -
          qC * W ^ 4 * ψ u * (1 - ψ u) + W ^ 4 * ψ u) * (1 - W ^ 2 * ψ u) *
        ψ (evalU (fun a ↦ expandX2 (G_t_a a)) u) =
      W ^ 4 * (1 - ψ u) * (1 - W ^ 2 * ψ u) +
        (W ^ 6 * ψ u ^ 2 + qC * W ^ 4 * ψ u * (1 - W ^ 2 * ψ u)) * (1 - ψ u) *
          ψ (evalU (fun a ↦ expandX2 (G_bt_a a)) u) +
        (W ^ 4 * ψ u + qC * W ^ 2 * (1 - W ^ 2 * ψ u)) * (1 - W ^ 2 * ψ u) * gt1 :=
    fun {W} {u} hW2 ↦ by
      have hbt := congrArg ψ (expandX2_G_bt_evalU_at u)
      have ht := congrArg ψ (expandX2_G_t_evalU_at u)
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, hψ_p, hψ_q, hψ_x,
        hψ_y, hgt1_ψ] at hbt ht
      exact sec3_diag_mapW_alg hW2 hbt ht
  have hmwP := hmapW (W := X) (u := sec3RootPlus) rfl
  have hmwM := hmapW (W := -X) (u := sec3RootMinus) (neg_sq X)
  have hGb1 : ψ (expandX2 G_b_series) = gt1 := by
    rw [← hgt1_ψ]
    change sec3DiagWMap φ (expandX2 G_b_series) = sec3DiagWMap φ (expandX2 G_t_series)
    rw [G_b_series_eq_swap_pq, expandX2_bivSwapPQ]
    exact sec3DiagWMap_bivSwapPQ φ (by simp [φ]) _
  have hGtSwapP : ψ (bivSwapPQ (evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootPlus)) =
      ψ (evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootPlus) :=
    sec3DiagWMap_bivSwapPQ φ (by simp [φ]) _
  have hGtSwapM : ψ (bivSwapPQ (evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootMinus)) =
      ψ (evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootMinus) :=
    sec3DiagWMap_bivSwapPQ φ (by simp [φ]) _
  have hthm := congrArg ψ thm3_2_G_series
  simp only [map_mul, map_add, map_sub, map_pow, map_one, hψ_p, hψ_q, hψ_y, hGb1,
    hGtSwapP, hGtSwapM, hg1_ψ, hgt1_ψ] at hthm
  rw [show (X ^ 2) ^ 2 = X ^ 4 by ring] at hthm
  exact sec3_diag_elim_setup_core qC X (ψ sec3RootPlus) (ψ sec3RootMinus) g1
    (ψ (evalU (fun a ↦ expandX2 (G_bt_a a)) sec3RootPlus))
    (ψ (evalU (fun a ↦ expandX2 (G_bt_a a)) sec3RootMinus))
    (ψ (evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootPlus))
    (ψ (evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootMinus))
    gt1 hupW humW hmwP.1 hmwP.2 hmwM.1 hmwM.2 hthm

/-- Universal cleared-denominator diagonal identity (`main.tex` lines 631–643) for
$G(1; x, x, q, q)$ over `Polynomial ℚ`. -/
theorem sec3_diag_G_univ_cleared :
    let q : Polynomial ℚ := Polynomial.X
    let P1 := sec3DiagP1 q; let P2 := sec3DiagP2 q; let s := PowerSeries.posSqrt (P1 * P2)
    P1 ^ 2 * P2 ^ 2 * diagMap (sec3EvalPQAlg q q) G_series =
      PowerSeries.X ^ 2 * sec3DiagA q - PowerSeries.X ^ 4 * sec3DiagB q ^ 2 * s := by
  intro q P1 P2 s
  let φ : CoeffPQ →+* Polynomial ℚ := sec3EvalPQAlg q q
  let ψ : BivSeries →+* (Polynomial ℚ)⟦X⟧ := sec3DiagWMap φ
  let X : (Polynomial ℚ)⟦X⟧ := PowerSeries.X; let qC : (Polynomial ℚ)⟦X⟧ := PowerSeries.C q
  let g1 := ψ (expandX2 G_series); let gt1 := ψ (expandX2 G_t_series)
  obtain ⟨Tp3, Tm3, hthm_clear, hbp, hbm⟩ :=
    sec3_diag_elim_setup (qC := qC) (X := X) (g1 := g1) (gt1 := gt1) rfl rfl rfl rfl
  let P1x := PowerSeries.expand 2 (by norm_num) P1
  let P2x := PowerSeries.expand 2 (by norm_num) P2
  let Bx := PowerSeries.expand 2 (by norm_num) (sec3DiagB q)
  let Ax := PowerSeries.expand 2 (by norm_num) (sec3DiagA q)
  have hP1x : P1x = qC ^ 2 * (X ^ 2) ^ 2 - qC ^ 2 * X ^ 2 - 2 * qC * (X ^ 2) ^ 2 +
      (X ^ 2) ^ 2 - 3 * X ^ 2 + 1 := by
    simp only [P1x, P1, sec3DiagP1_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_C, PowerSeries.expand_X, qC, X]
  have hP2x : P2x = qC ^ 2 * (X ^ 2) ^ 2 - qC ^ 2 * X ^ 2 - 2 * qC * (X ^ 2) ^ 2 +
      (X ^ 2) ^ 2 + X ^ 2 + 1 := by
    simp only [P2x, P2, sec3DiagP2_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_C, PowerSeries.expand_X, qC, X]
  have hBx : Bx = qC ^ 3 * (X ^ 2) ^ 2 - qC ^ 3 * X ^ 2 - 3 * qC ^ 2 * (X ^ 2) ^ 2 +
      qC ^ 2 * X ^ 2 + 3 * qC * (X ^ 2) ^ 2 - qC * X ^ 2 - (X ^ 2) ^ 2 + qC + X ^ 2 + 1 := by
    simp only [Bx, sec3DiagB_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_C, PowerSeries.expand_X, qC, X]
  have hAx : Ax = 1 - 3 * (qC ^ 2 + 1) * X ^ 2 + qC * (3 * qC ^ 3 + 10 * qC - 2) * (X ^ 2) ^ 2 -
      (qC ^ 2 + 1) * (qC ^ 4 + 11 * qC ^ 2 - 6 * qC - 4) * (X ^ 2) ^ 3 +
      (qC - 1) * (6 * qC ^ 5 + 17 * qC ^ 3 - 7 * qC ^ 2 - 5 * qC - 3) * (X ^ 2) ^ 4 -
      (qC ^ 2 + 1) * (qC ^ 4 + 11 * qC ^ 2 - 6 * qC - 4) * (qC - 1) ^ 2 * (X ^ 2) ^ 5 +
      qC * (3 * qC ^ 3 + 10 * qC - 2) * (qC - 1) ^ 4 * (X ^ 2) ^ 6 -
      3 * (qC ^ 2 + 1) * (qC - 1) ^ 6 * (X ^ 2) ^ 7 + (qC - 1) ^ 8 * (X ^ 2) ^ 8 := by
    simp only [Ax, sec3DiagA_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_C, PowerSeries.expand_X, qC, X]
  have hgt := congrArg (PowerSeries.expand 2 (by norm_num)) sec3_diag_Gt1_univ
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat,
    PowerSeries.expand_C, PowerSeries.expand_X] at hgt
  rw [show PowerSeries.expand 2 (by norm_num) (diagMap (sec3EvalPQAlg q q) G_t_series) = gt1 from
    (sec3DiagWMap_expandX2 φ G_t_series).symm] at hgt
  have hgt' : 2 * P1x * P2x * gt1 =
      -(qC - 1) * (X ^ 2) ^ 2 * (1 - 2 * (qC ^ 2 + 1) * X ^ 2 +
          (qC ^ 4 + 4 * qC ^ 2 - 4 * qC - 1) * (X ^ 2) ^ 2 -
          2 * (qC ^ 2 + 1) * (qC - 1) ^ 2 * (X ^ 2) ^ 3 + (qC - 1) ^ 4 * (X ^ 2) ^ 4) +
        (X ^ 2) ^ 2 * Bx * PowerSeries.expand 2 (by norm_num) s := by
    simpa only [P1x, P2x, Bx, gt1, φ, ψ, qC, X, q, s] using hgt
  have hcomb := sec3_diag_univ_poly_solve qC X g1 gt1 (PowerSeries.expand 2 (by norm_num) s)
    P1x P2x Bx Ax hP1x hP2x hBx hAx hgt' hthm_clear hbp hbm
  have hc1 : ∀ f : (Polynomial ℚ)⟦X⟧, PowerSeries.constantCoeff f = 1 → f ≠ 0 := fun f hf hz ↦ by
    rw [hz, map_zero] at hf; exact zero_ne_one hf
  have h4X : (4 * X : (Polynomial ℚ)⟦X⟧) ≠ 0 := fun hz ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) hz
    rw [mul_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      map_ofNat, map_zero] at h1
    have h40 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) h1; simp at h40
  have hP1c : PowerSeries.constantCoeff P1x = 1 := by
    dsimp only [P1x]; rw [PowerSeries.constantCoeff_expand]; exact constantCoeff_sec3DiagP1 q
  have hP2c : PowerSeries.constantCoeff P2x = 1 := by
    dsimp only [P2x]; rw [PowerSeries.constantCoeff_expand]; exact constantCoeff_sec3DiagP2 q
  have hfac_ne : 4 * X * (1 - qC * X) * (1 + qC * X) *
      ((1 - qC * X) - X ^ 2 * (1 + (1 - qC) * X)) ^ 2 *
      ((1 + qC * X) - X ^ 2 * (1 - (1 - qC) * X)) ^ 2 * P1x * P2x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4X
      (hc1 _ (by simp [X]))) (hc1 _ (by simp [X])))
      (pow_ne_zero 2 (hc1 _ (by simp [X]))))
      (pow_ne_zero 2 (hc1 _ (by simp [X]))))
      (hc1 _ hP1c)) (hc1 _ hP2c)
  have hexp_eq := mul_left_cancel₀ hfac_ne hcomb
  refine PowerSeries.expand_injective 2 (by norm_num) ?_
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X]
  rw [show PowerSeries.expand 2 (by norm_num) (diagMap (sec3EvalPQAlg q q) G_series) = g1 from
    (sec3DiagWMap_expandX2 φ G_series).symm]
  exact hexp_eq

end Papers.arxiv_2102_00445
