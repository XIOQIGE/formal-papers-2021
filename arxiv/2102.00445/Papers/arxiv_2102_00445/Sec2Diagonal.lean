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


public import Papers.arxiv_2102_00445.Sec2Generating

/-!
# Section 2 Diagonal Perimeter OGF and `DualNumber` Level Moment

Perimeter ordinary generating function `\eqref{rez1}` of column-convex Carlitz polyominoes and the
4-term algebraic decomposition of $\left.\frac{d}{dq} F(1; x, x, q, q)\right|_{q=1}$ via
`DualNumber ℚ`, proved in Lean with standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid Finset PowerSeries
open scoped PowerSeries


private lemma biquad_mul {R : Type*} [CommRing R] {M2 P2 rM rP : R}
    (hM : rM ^ 2 = M2) (hP : rP ^ 2 = P2) (a0 aM aP aMP b0 bM bP bMP : R) :
    (a0 + aM * rM + aP * rP + aMP * (rM * rP)) * (b0 + bM * rM + bP * rP + bMP * (rM * rP)) =
      (a0 * b0 + aM * bM * M2 + aP * bP * P2 + aMP * bMP * M2 * P2) +
      (a0 * bM + aM * b0 + aP * bMP * P2 + aMP * bP * P2) * rM +
      (a0 * bP + aP * b0 + aM * bMP * M2 + aMP * bM * M2) * rP +
      (a0 * bMP + aMP * b0 + aM * bP + aP * bM) * (rM * rP) := by
  linear_combination (aM * bM + aMP * bMP * P2 + (aM * bMP + aMP * bM) * rP) * hM +
    (aP * bP + aMP * bMP * rM ^ 2 + (aP * bMP + aMP * bP) * rM) * hP

private noncomputable def expand2Y : CoeffPQ⟦X⟧ →+* CoeffPQ⟦X⟧ :=
  (expand 2 (by norm_num) : CoeffPQ⟦X⟧ →ₐ[CoeffPQ] CoeffPQ⟦X⟧).toRingHom

private noncomputable def diagWMap {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    BivSeries →+* R⟦X⟧ := (diagMap φ).comp (PowerSeries.map expand2Y)

private lemma coeff_diagWMap {R : Type*} [CommRing R] (φ : CoeffPQ →+* R)
    (S : BivSeries) (n : ℕ) :
    coeff n (diagWMap φ S) =
      ∑ m ∈ range (n + 1), if 2 ∣ (n - m) then φ (bivCoeff m ((n - m) / 2) S) else 0 := by
  change coeff n (diagMap φ (PowerSeries.map expand2Y S)) = _; rw [coeff_diagMap]
  refine sum_congr rfl fun m _ ↦ ?_; rw [bivCoeff_def, coeff_map]
  change φ (coeff (n - m) (expand 2 (by norm_num) _)) = _; rw [coeff_expand]
  split_ifs <;> [rw [← bivCoeff_def]; rw [map_zero]]

private lemma diagWMap_vars {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    diagWMap φ xSer = X ∧ diagWMap φ ySer = X ^ 2 ∧ diagWMap φ qSer = C (φ qVar) := by
  refine ⟨?_, ?_, ?_⟩
  · change diagMap φ (PowerSeries.map expand2Y xSer) = X
    rw [xSer_def, map_X, ← xSer_def, diagMap_xSer]
  · change diagMap φ (PowerSeries.map expand2Y ySer) = X ^ 2
    rw [ySer_def, map_C, show expand2Y (X : CoeffPQ⟦X⟧) = X ^ 2 from expand_X _ _,
      map_pow, ← ySer_def, map_pow, diagMap_ySer]
  · change diagMap φ (PowerSeries.map expand2Y qSer) = _
    rw [qSer_def, map_C, show expand2Y (C qVar : CoeffPQ⟦X⟧) = C qVar from expand_C _ _ _,
      ← qSer_def, diagMap_qSer]

private lemma constantCoeff_diagWMap {R : Type*} [CommRing R] (φ : CoeffPQ →+* R)
    (S : BivSeries) :
    constantCoeff (diagWMap φ S) = φ (constantCoeff (constantCoeff S)) := by
  rw [← coeff_zero_eq_constantCoeff, coeff_diagWMap]; simp [bivCoeff_def]

private lemma bivCoeff_substPQQ_W2 (m k : ℕ) (S : BivSeries) :
    bivCoeff m k (substPQQ_W2 S) = if 2 ∣ m then eqPQ (bivCoeff (m / 2) k S) else 0 := by
  rw [substPQQ_W2_apply, bivCoeff_def, coeff_expand]
  split_ifs <;> [rw [coeff_map, coeff_map, ← bivCoeff_def]; rw [map_zero]]

private lemma diagWMap_substPQQ_W2 {R : Type*} [CommRing R] (φ : CoeffPQ →+* R)
    (hpq : φ pVar = φ qVar) (S : BivSeries) :
    diagWMap φ (substPQQ_W2 S) = expand 2 (by norm_num) (diagMap φ S) := by
  have hcomp : ∀ c : CoeffPQ, φ (eqPQ c) = φ c := fun c ↦ by
    have h1 : φ.comp eqPQ = φ := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp [eqPQ_def]) fun b ↦ ?_
      cases b <;> [change φ (eqPQ pVar) = φ pVar; change φ (eqPQ qVar) = φ qVar]
      · rw [eqPQ_pVar, hpq]
      · rw [eqPQ_qVar]
    exact RingHom.congr_fun h1 c
  ext n; rw [coeff_diagWMap, coeff_expand]; split_ifs with hn
  · obtain ⟨r, rfl⟩ := hn; rw [Nat.mul_div_cancel_left r (by omega), coeff_diagMap, ← sum_filter]
    refine sum_bij (fun m _ ↦ m / 2) (fun m hm ↦ ?_) (fun m₁ h₁ m₂ h₂ _ ↦ ?_)
      (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · simp only [mem_filter, mem_range] at hm ⊢; omega
    · simp only [mem_filter, mem_range] at h₁ h₂; obtain ⟨_, _, _⟩ := h₁; obtain ⟨_, _, _⟩ := h₂
      omega
    · rw [mem_range] at hm
      exact ⟨2 * m, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨r - m, by omega⟩⟩, by omega⟩
    · simp only [mem_filter, mem_range] at hm; obtain ⟨_, t, ht⟩ := hm
      have hm2 : 2 ∣ m := ⟨r - t, by omega⟩
      rw [bivCoeff_substPQQ_W2, ite_eq_left_iff.mpr fun hc ↦ absurd hm2 hc, hcomp,
        show (2 * r - m) / 2 = r - m / 2 by omega]
  · refine sum_eq_zero fun m hm ↦ ?_; rw [mem_range] at hm; split_ifs with hb
    · rw [bivCoeff_substPQQ_W2, ite_eq_right_iff.mpr fun ⟨s, hs⟩ ↦ absurd (by
        obtain ⟨t, ht⟩ := hb; exact ⟨s + t, by omega⟩) hn, map_zero]
    · rfl

/-- Negative-sign radical $\sqrt{4 X^4 + X^2 + 1 - 2 X (1 + 2 X^2)}$ in `ℚ⟦X⟧`. -/
noncomputable def sec2RadMinus : ℚ⟦X⟧ := posSqrt (4 * X ^ 4 + X ^ 2 + 1 - 2 * X * (1 + 2 * X ^ 2))
lemma sec2RadMinus_def :
    sec2RadMinus = posSqrt (4 * X ^ 4 + X ^ 2 + 1 - 2 * X * (1 + 2 * X ^ 2)) := by rfl

/-- Positive-sign radical $\sqrt{4 X^4 + X^2 + 1 + 2 X (1 + 2 X^2)}$ in `ℚ⟦X⟧`. -/
noncomputable def sec2RadPlus : ℚ⟦X⟧ := posSqrt (4 * X ^ 4 + X ^ 2 + 1 + 2 * X * (1 + 2 * X ^ 2))
lemma sec2RadPlus_def :
    sec2RadPlus = posSqrt (4 * X ^ 4 + X ^ 2 + 1 + 2 * X * (1 + 2 * X ^ 2)) := by rfl

/-- Product radical $\sqrt{(4 X^4 + X^2 + 1)^2 - 4 X^2 (1 + 2 X^2)^2}$ in `ℚ⟦X⟧`. -/
noncomputable def sec2RadProd : ℚ⟦X⟧ :=
  posSqrt ((4 * X ^ 4 + X ^ 2 + 1) ^ 2 - 4 * X ^ 2 * (1 + 2 * X ^ 2) ^ 2)
lemma sec2RadProd_def :
    sec2RadProd = posSqrt ((4 * X ^ 4 + X ^ 2 + 1) ^ 2 - 4 * X ^ 2 * (1 + 2 * X ^ 2) ^ 2) := by rfl

/-- Squaring identity for `sec2RadMinus`. -/
theorem sec2RadMinus_sq : sec2RadMinus ^ 2 = 4 * X ^ 4 + X ^ 2 + 1 - 2 * X * (1 + 2 * X ^ 2) :=
  sec2RadMinus_def ▸ posSqrt_sq (by simp)
/-- Squaring identity for `sec2RadPlus`. -/
theorem sec2RadPlus_sq : sec2RadPlus ^ 2 = 4 * X ^ 4 + X ^ 2 + 1 + 2 * X * (1 + 2 * X ^ 2) :=
  sec2RadPlus_def ▸ posSqrt_sq (by simp)

/-- Factorization `sec2RadProd = sec2RadMinus * sec2RadPlus`. -/
theorem sec2RadProd_eq_mul : sec2RadProd = sec2RadMinus * sec2RadPlus := by
  have hcP : constantCoeff sec2RadProd = 1 := sec2RadProd_def ▸ constantCoeff_posSqrt _
  have hcM : constantCoeff (sec2RadMinus * sec2RadPlus) = 1 := by
    rw [map_mul, sec2RadMinus_def, sec2RadPlus_def,
      constantCoeff_posSqrt _, constantCoeff_posSqrt _, mul_one]
  refine eq_of_sq_eq_of_constantCoeff (hcP.trans hcM.symm)
    (by rw [hcP, mul_one]; exact isUnit_of_invertible (2 : ℚ)) ?_ rfl
  rw [sec2RadProd_def, posSqrt_sq (by simp), mul_pow, sec2RadMinus_sq, sec2RadPlus_sq]; ring

private lemma four_ne_zero_ps : (4 : ℚ⟦X⟧) ≠ 0 := fun h ↦ by
  have := congrArg constantCoeff h; rw [map_ofNat, map_zero] at this; norm_num at this

private lemma rez1_biquad_poly_id {R : Type*} [CommRing R] {x rM rP : R}
    (hM : rM ^ 2 = 4 * x ^ 4 + x ^ 2 + 1 - 2 * x * (1 + 2 * x ^ 2))
    (hP : rP ^ 2 = 4 * x ^ 4 + x ^ 2 + 1 + 2 * x * (1 + 2 * x ^ 2)) :
    (((1 - x + 2 * x ^ 2 - rM) * (1 + x + 2 * x ^ 2 - rP) * (x ^ 2 - 2) +
        2 * x ^ 2 * ((1 - x + 2 * x ^ 2 - rM) + (1 + x + 2 * x ^ 2 - rP)) +
        4 * x ^ 2 - 8 * x ^ 4)) *
      ((1 - x ^ 2) * (20 * x ^ 6 - 45 * x ^ 4 + 42 * x ^ 2 - 21) +
        (1 - x) * (2 * x ^ 3 - 9 * x ^ 2 + 9) * (x + 1) ^ 2 * rM -
        (1 + x) * (2 * x ^ 3 + 9 * x ^ 2 - 9) * (x - 1) ^ 2 * rP +
        3 * (x ^ 2 - 1) ^ 2 * (rM * rP)) =
      4 * (8 * x ^ 6 - 27 * x ^ 4 + 36 * x ^ 2 - 18) *
        (((1 - x + 2 * x ^ 2 - rM) - 2 * x ^ 2) *
          ((1 + x + 2 * x ^ 2 - rP) - 2 * x ^ 2) * (x ^ 2 - 1)) := by
  have h1 : ((1 - x + 2 * x ^ 2 - rM) * (1 + x + 2 * x ^ 2 - rP) * (x ^ 2 - 2) +
      2 * x ^ 2 * ((1 - x + 2 * x ^ 2 - rM) + (1 + x + 2 * x ^ 2 - rP)) +
      4 * x ^ 2 - 8 * x ^ 4) =
      ((1 - x + 2 * x ^ 2) * (1 + x + 2 * x ^ 2) * (x ^ 2 - 2) + 8 * x ^ 2) +
      (-(1 + x + 2 * x ^ 2) * (x ^ 2 - 2) - 2 * x ^ 2) * rM +
      (-(1 - x + 2 * x ^ 2) * (x ^ 2 - 2) - 2 * x ^ 2) * rP + (x ^ 2 - 2) * (rM * rP) := by ring
  have h2 : (1 - x ^ 2) * (20 * x ^ 6 - 45 * x ^ 4 + 42 * x ^ 2 - 21) +
      (1 - x) * (2 * x ^ 3 - 9 * x ^ 2 + 9) * (x + 1) ^ 2 * rM -
      (1 + x) * (2 * x ^ 3 + 9 * x ^ 2 - 9) * (x - 1) ^ 2 * rP +
      3 * (x ^ 2 - 1) ^ 2 * (rM * rP) =
      (1 - x ^ 2) * (20 * x ^ 6 - 45 * x ^ 4 + 42 * x ^ 2 - 21) +
      ((1 - x) * (2 * x ^ 3 - 9 * x ^ 2 + 9) * (x + 1) ^ 2) * rM +
      (-((1 + x) * (2 * x ^ 3 + 9 * x ^ 2 - 9) * (x - 1) ^ 2)) * rP +
      (3 * (x ^ 2 - 1) ^ 2) * (rM * rP) := by ring
  rw [h1, h2, biquad_mul hM hP]; ring

/-- Perimeter ordinary generating function of column-convex Carlitz polyominoes (cleared form). -/
theorem rez1_carl_perim_ogf_cleared :
    4 * (8 * X ^ 6 - 27 * X ^ 4 + 36 * X ^ 2 - 18) *
      Combinatorics.ogf ℚ (fun ν : CCarlitz ↦ polyominoPerimeter ν.1) =
    (1 - X ^ 2) * (20 * X ^ 6 - 45 * X ^ 4 + 42 * X ^ 2 - 21) +
    (1 - X) * (2 * X ^ 3 - 9 * X ^ 2 + 9) * (X + 1) ^ 2 * sec2RadMinus -
    (1 + X) * (2 * X ^ 3 + 9 * X ^ 2 - 9) * (X - 1) ^ 2 * sec2RadPlus +
    3 * (X ^ 2 - 1) ^ 2 * sec2RadProd := by
  let ψ : BivSeries →+* ℚ⟦X⟧ := diagWMap (evalPQ 0 0)
  obtain ⟨hxψ, hyψ, h3⟩ := diagWMap_vars (evalPQ 0 0)
  have hqψ : ψ qSer = 0 := by
    rw [show ψ qSer = C (evalPQ 0 0 qVar) from h3, evalPQ_qVar, map_zero]
  have hF : ψ (substPQQ_W2 F_series) =
      Combinatorics.ogf ℚ (fun ν : CCarlitz ↦ polyominoPerimeter ν.1) := by
    rw [← expand_two_diagEval_zero_zero_F_series, diagEval_def]
    exact diagWMap_substPQQ_W2 (evalPQ 0 0) (by simp) F_series
  have hBp : ψ sec2QuadBPlus = (1 + X) * (1 - X + 2 * X ^ 2) := by
    simp only [sec2QuadBPlus_def, map_add, map_sub, map_mul, map_one, map_ofNat]
    rw [hxψ, hyψ, hqψ]; ring
  have hCp : ψ sec2QuadCPlus = 1 + X := by
    simp only [sec2QuadCPlus_def, map_sub, map_mul, map_one]; rw [hxψ, hqψ]; ring
  have hBm : ψ sec2QuadBMinus = (1 - X) * (1 + X + 2 * X ^ 2) := by
    simp only [sec2QuadBMinus_def, map_add, map_sub, map_mul, map_one, map_ofNat]
    rw [hxψ, hyψ, hqψ]; ring
  have hCm : ψ sec2QuadCMinus = 1 - X := by
    simp only [sec2QuadCMinus_def, map_add, map_sub, map_mul, map_one]; rw [hxψ, hqψ]; ring
  have hsqP : ψ sec2SqrtDiscPlus = (1 + X) * sec2RadMinus := by
    have hc1 : constantCoeff (ψ sec2SqrtDiscPlus) = 1 := by
      rw [constantCoeff_diagWMap, constantCoeff_sec2SqrtDiscPlus]; simp
    have hc2 : constantCoeff ((1 + X) * sec2RadMinus) = 1 := by
      rw [map_mul, sec2RadMinus_def, constantCoeff_posSqrt]; simp
    refine eq_of_sq_eq_of_constantCoeff (hc1.trans hc2.symm)
      (by rw [hc1, mul_one]; exact isUnit_of_invertible (2 : ℚ)) ?_ rfl
    rw [← map_pow, sec2SqrtDiscPlus_sq, map_sub, map_pow, map_mul, map_mul, map_ofNat, map_pow,
      hBp, hCp, hyψ, mul_pow, mul_pow, sec2RadMinus_sq]; ring
  have hsqM : ψ sec2SqrtDiscMinus = (1 - X) * sec2RadPlus := by
    have hc1 : constantCoeff (ψ sec2SqrtDiscMinus) = 1 := by
      rw [constantCoeff_diagWMap, constantCoeff_sec2SqrtDiscMinus]; simp
    have hc2 : constantCoeff ((1 - X) * sec2RadPlus) = 1 := by
      rw [map_mul, sec2RadPlus_def, constantCoeff_posSqrt]; simp
    refine eq_of_sq_eq_of_constantCoeff (hc1.trans hc2.symm)
      (by rw [hc1, mul_one]; exact isUnit_of_invertible (2 : ℚ)) ?_ rfl
    rw [← map_pow, sec2SqrtDiscMinus_sq, map_sub, map_pow, map_mul, map_mul, map_ofNat, map_pow,
      hBm, hCm, hyψ, mul_pow, mul_pow, sec2RadPlus_sq]; ring
  have h1pX : (1 + X : ℚ⟦X⟧) ≠ 0 := fun h ↦ by simpa using congrArg constantCoeff h
  have h1mX : (1 - X : ℚ⟦X⟧) ≠ 0 := fun h ↦ by simpa using congrArg constantCoeff h
  have huP : 2 * X ^ 2 * ψ sec2RootPlus = 1 - X + 2 * X ^ 2 - sec2RadMinus := by
    have hm := congrArg ψ two_mul_ySer_mul_cPlus_mul_sec2RootPlus
    simp only [map_mul, map_sub, map_ofNat] at hm; rw [hyψ, hCp, hBp, hsqP] at hm
    exact mul_left_cancel₀ h1pX (by linear_combination hm)
  have huM : 2 * X ^ 2 * ψ sec2RootMinus = 1 + X + 2 * X ^ 2 - sec2RadPlus := by
    have hm := congrArg ψ two_mul_ySer_mul_cMinus_mul_sec2RootMinus
    simp only [map_mul, map_sub, map_ofNat] at hm; rw [hyψ, hCm, hBm, hsqM] at hm
    exact mul_left_cancel₀ h1mX (by linear_combination hm)
  have hthm := congrArg ψ thm2_2_F_qq_cleared
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat] at hthm; rw [hyψ, hF] at hthm
  set Den := ψ sec2RootPlus * ψ sec2RootMinus * X ^ 2 * (X ^ 2 - 2) +
    (ψ sec2RootPlus + ψ sec2RootMinus) * X ^ 2 - 2 * X ^ 2 + 1
  have hDen4 : 4 * X ^ 2 * Den =
      (1 - X + 2 * X ^ 2 - sec2RadMinus) * (1 + X + 2 * X ^ 2 - sec2RadPlus) * (X ^ 2 - 2) +
      2 * X ^ 2 * ((1 - X + 2 * X ^ 2 - sec2RadMinus) + (1 + X + 2 * X ^ 2 - sec2RadPlus)) +
      4 * X ^ 2 - 8 * X ^ 4 := by
    dsimp only [Den]; linear_combination ((X ^ 2 - 2) * (2 * X ^ 2 * ψ sec2RootMinus) +
      2 * X ^ 2) * huP + ((X ^ 2 - 2) * (1 - X + 2 * X ^ 2 - sec2RadMinus) + 2 * X ^ 2) * huM
  have hNum4 : 4 * X ^ 2 * ((ψ sec2RootPlus - 1) * (ψ sec2RootMinus - 1) * X ^ 2 * (X ^ 2 - 1)) =
      ((1 - X + 2 * X ^ 2 - sec2RadMinus) - 2 * X ^ 2) *
      ((1 + X + 2 * X ^ 2 - sec2RadPlus) - 2 * X ^ 2) * (X ^ 2 - 1) := by
    linear_combination ((X ^ 2 - 1) * (2 * X ^ 2 * ψ sec2RootMinus - 2 * X ^ 2)) * huP +
      ((X ^ 2 - 1) * (1 - X + 2 * X ^ 2 - sec2RadMinus - 2 * X ^ 2)) * huM
  have hDen_ne : (4 * X ^ 2 * Den : ℚ⟦X⟧) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero four_ne_zero_ps (pow_ne_zero 2 X_ne_zero)) fun h0 ↦ ?_
    have hc := congrArg constantCoeff h0
    have hcP : constantCoeff (ψ sec2RootPlus) = 1 := by
      rw [constantCoeff_diagWMap, constantCoeff_sec2RootPlus]; simp
    have hcM : constantCoeff (ψ sec2RootMinus) = 1 := by
      rw [constantCoeff_diagWMap, constantCoeff_sec2RootMinus]; simp
    simp [Den, hcP, hcM] at hc
  rw [sec2RadProd_eq_mul]; refine mul_left_cancel₀ hDen_ne ?_
  have hid := rez1_biquad_poly_id sec2RadMinus_sq sec2RadPlus_sq; rw [← hDen4, ← hNum4] at hid
  set ogfC := Combinatorics.ogf ℚ (fun ν : CCarlitz ↦ polyominoPerimeter ν.1)
  have hthm' : (4 * X ^ 2 * Den) * ogfC =
      4 * X ^ 2 * ((ψ sec2RootPlus - 1) * (ψ sec2RootMinus - 1) * X ^ 2 * (X ^ 2 - 1)) := by
    dsimp only [Den]; rw [mul_assoc, hthm]
  linear_combination -hid + 4 * (8 * X ^ 6 - 27 * X ^ 4 + 36 * X ^ 2 - 18) * hthm'

/-- Perimeter ordinary generating function of column-convex Carlitz polyominoes
(inverted form). -/
theorem rez1_carl_perim_ogf :
    Combinatorics.ogf ℚ (fun ν : CCarlitz ↦ polyominoPerimeter ν.1) =
    (4 * (8 * X ^ 6 - 27 * X ^ 4 + 36 * X ^ 2 - 18))⁻¹ *
      ((1 - X ^ 2) * (20 * X ^ 6 - 45 * X ^ 4 + 42 * X ^ 2 - 21) +
      (1 - X) * (2 * X ^ 3 - 9 * X ^ 2 + 9) * (X + 1) ^ 2 * sec2RadMinus -
      (1 + X) * (2 * X ^ 3 + 9 * X ^ 2 - 9) * (X - 1) ^ 2 * sec2RadPlus +
      3 * (X ^ 2 - 1) ^ 2 * sec2RadProd) := by
  have hne : constantCoeff (4 * (8 * X ^ 6 - 27 * X ^ 4 + 36 * X ^ 2 - 18) : ℚ⟦X⟧) ≠ 0 := by
    simp [map_ofNat]
  calc Combinatorics.ogf ℚ (fun ν : CCarlitz ↦ polyominoPerimeter ν.1)
      = (4 * (8 * X ^ 6 - 27 * X ^ 4 + 36 * X ^ 2 - 18))⁻¹ *
          ((4 * (8 * X ^ 6 - 27 * X ^ 4 + 36 * X ^ 2 - 18)) *
            Combinatorics.ogf ℚ (fun ν : CCarlitz ↦ polyominoPerimeter ν.1)) := by
        rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hne, one_mul]
    _ = _ := by rw [rez1_carl_perim_ogf_cleared]

/-- Radical $\sqrt{1 - 2 X - X^2}$ in `ℚ⟦X⟧` governing the dominant singularity at $q=1$. -/
noncomputable def sec2MomSp : ℚ⟦X⟧ := posSqrt (1 - 2 * X - X ^ 2)
lemma sec2MomSp_def : sec2MomSp = posSqrt (1 - 2 * X - X ^ 2) := by rfl

/-- Conjugate radical $\sqrt{1 + 2 X - X^2}$ in `ℚ⟦X⟧`. -/
noncomputable def sec2MomSm : ℚ⟦X⟧ := posSqrt (1 + 2 * X - X ^ 2)
lemma sec2MomSm_def : sec2MomSm = posSqrt (1 + 2 * X - X ^ 2) := by rfl

/-- Auxiliary radical $\sqrt{1 - X^4}$ in `ℚ⟦X⟧`. -/
noncomputable def sec2MomU4 : ℚ⟦X⟧ := posSqrt (1 - X ^ 4)
lemma sec2MomU4_def : sec2MomU4 = posSqrt (1 - X ^ 4) := by rfl

/-- Denominator polynomial $18 - 38 X^2 + 23 X^4 - 2 X^6$ in `ℚ⟦X⟧`. -/
noncomputable def sec2MomD0 : ℚ⟦X⟧ := 18 - 38 * X ^ 2 + 23 * X ^ 4 - 2 * X ^ 6
lemma sec2MomD0_def : sec2MomD0 = 18 - 38 * X ^ 2 + 23 * X ^ 4 - 2 * X ^ 6 := by rfl

/-- Rational part polynomial in the 4-term total-level-moment decomposition. -/
noncomputable def sec2MomQc1 : ℚ⟦X⟧ :=
  -48 * X ^ 2 + 96 * X ^ 4 + 51 * X ^ 6 - 192 * X ^ 8 + 42 * X ^ 10 + 96 * X ^ 12 - 45 * X ^ 14
lemma sec2MomQc1_def : sec2MomQc1 = -48 * X ^ 2 + 96 * X ^ 4 + 51 * X ^ 6 - 192 * X ^ 8 +
    42 * X ^ 10 + 96 * X ^ 12 - 45 * X ^ 14 := by rfl

/-- Positive-branch algebraic numerator polynomial in the 4-term level-moment decomposition. -/
noncomputable def sec2MomQcp : ℚ⟦X⟧ :=
  72 * X - 72 * X ^ 2 - 352 * X ^ 3 + 208 * X ^ 4 + 784 * X ^ 5 - 107 * X ^ 6 - 957 * X ^ 7 -
    173 * X ^ 8 + 605 * X ^ 9 + 187 * X ^ 10 - 149 * X ^ 11 - 35 * X ^ 12 - 3 * X ^ 13 - 8 * X ^ 14
lemma sec2MomQcp_def : sec2MomQcp = 72 * X - 72 * X ^ 2 - 352 * X ^ 3 + 208 * X ^ 4 +
    784 * X ^ 5 - 107 * X ^ 6 - 957 * X ^ 7 - 173 * X ^ 8 + 605 * X ^ 9 + 187 * X ^ 10 -
    149 * X ^ 11 - 35 * X ^ 12 - 3 * X ^ 13 - 8 * X ^ 14 := by rfl

/-- Negative-branch algebraic numerator polynomial `rescale (-1) sec2MomQcp`. -/
noncomputable def sec2MomQcm : ℚ⟦X⟧ := rescale (-1 : ℚ) sec2MomQcp

/-- Cross-radical numerator polynomial in the 4-term total-level-moment decomposition. -/
noncomputable def sec2MomQcrm : ℚ⟦X⟧ :=
  48 * X ^ 2 - 240 * X ^ 4 + 579 * X ^ 6 - 681 * X ^ 8 + 345 * X ^ 10 - 51 * X ^ 12
lemma sec2MomQcrm_def : sec2MomQcrm = 48 * X ^ 2 - 240 * X ^ 4 + 579 * X ^ 6 - 681 * X ^ 8 +
    345 * X ^ 10 - 51 * X ^ 12 := by rfl

lemma sec2MomSp_sq : sec2MomSp ^ 2 = 1 - 2 * X - X ^ 2 := sec2MomSp_def ▸ posSqrt_sq (by simp)
lemma sec2MomSm_sq : sec2MomSm ^ 2 = 1 + 2 * X - X ^ 2 := sec2MomSm_def ▸ posSqrt_sq (by simp)
lemma sec2MomU4_sq : sec2MomU4 ^ 2 = 1 - X ^ 4 := sec2MomU4_def ▸ posSqrt_sq (by simp)

/-- The $\varepsilon$-coefficient series of `expand 2 (diagEvalDual F_series)` in `ℚ⟦X⟧`, whose
`2n`-th coefficient is $\sum_{\mathrm{semiPerim}(\nu) = n} (B(\nu) + U(\nu))$. -/
noncomputable def sec2DualLevelMoment : ℚ⟦X⟧ :=
  mk fun m ↦ TrivSqZeroExt.snd (coeff m (expand 2 (by norm_num) (diagEvalDual F_series)))
lemma sec2DualLevelMoment_def : sec2DualLevelMoment =
    mk fun m ↦ TrivSqZeroExt.snd (coeff m (expand 2 (by norm_num) (diagEvalDual F_series))) := by
  rfl
@[simp] lemma coeff_sec2DualLevelMoment (m : ℕ) : coeff m sec2DualLevelMoment =
    TrivSqZeroExt.snd (coeff m (expand 2 (by norm_num) (diagEvalDual F_series))) := coeff_mk m _

private noncomputable def dualFst : (DualNumber ℚ)⟦X⟧ →+* ℚ⟦X⟧ :=
  PowerSeries.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
private noncomputable def dualSnd (S : (DualNumber ℚ)⟦X⟧) : ℚ⟦X⟧ :=
  mk fun n ↦ TrivSqZeroExt.snd (coeff n S)
private lemma dualSnd_add (A B : (DualNumber ℚ)⟦X⟧) :
    dualSnd (A + B) = dualSnd A + dualSnd B := by ext n; simp [dualSnd]
private lemma dualSnd_sub (A B : (DualNumber ℚ)⟦X⟧) :
    dualSnd (A - B) = dualSnd A - dualSnd B := by ext n; simp [dualSnd]
private lemma dualSnd_mul (A B : (DualNumber ℚ)⟦X⟧) :
    dualSnd (A * B) = dualFst A * dualSnd B + dualSnd A * dualFst B := by
  ext n; simp only [dualSnd, dualFst, coeff_mk, map_add, coeff_mul, TrivSqZeroExt.snd_sum,
    DualNumber.snd_mul, coeff_map, sum_add_distrib]; rfl
private lemma dualSnd_C (d : DualNumber ℚ) : dualSnd (C d) = C (TrivSqZeroExt.snd d) := by
  ext n; simp only [dualSnd, coeff_mk, coeff_C]; split_ifs <;> simp
private lemma dualSnd_pow_two (A : (DualNumber ℚ)⟦X⟧) :
    dualSnd (A ^ 2) = 2 * dualFst A * dualSnd A := by rw [sq, dualSnd_mul]; ring
private lemma dualSnd_nat (c : ℕ) : dualSnd (c : (DualNumber ℚ)⟦X⟧) = 0 := by
  ext n; rw [dualSnd, coeff_mk, show (c : (DualNumber ℚ)⟦X⟧) = C (c : DualNumber ℚ) from rfl,
    coeff_C]; split_ifs <;> simp
private lemma dualSnd_X_pow (k : ℕ) : dualSnd ((X : (DualNumber ℚ)⟦X⟧) ^ k) = 0 := by
  ext n; simp only [dualSnd, coeff_mk, coeff_X_pow]; split_ifs <;> simp
private lemma dualSnd_nat_mul_X_pow (c k : ℕ) :
    dualSnd ((c : (DualNumber ℚ)⟦X⟧) * X ^ k) = 0 := by
  rw [dualSnd_mul, dualSnd_nat, dualSnd_X_pow, mul_zero, zero_mul, add_zero]
private lemma dualSnd_one : dualSnd (1 : (DualNumber ℚ)⟦X⟧) = 0 := by
  simpa using dualSnd_X_pow 0

lemma sec2MomQcm_eq_poly :
    sec2MomQcm = -72 * X - 72 * X ^ 2 + 352 * X ^ 3 + 208 * X ^ 4 - 784 * X ^ 5 - 107 * X ^ 6 +
      957 * X ^ 7 - 173 * X ^ 8 - 605 * X ^ 9 + 187 * X ^ 10 + 149 * X ^ 11 - 35 * X ^ 12 +
      3 * X ^ 13 - 8 * X ^ 14 := by
  have hX : rescale (-1 : ℚ) X = -X := by
    ext n; rw [coeff_rescale, map_neg, coeff_X]; split_ifs with h <;> simp [h]
  rw [sec2MomQcm, sec2MomQcp_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hX]; ring

private lemma f11_biquad_poly_id {R : Type*} [CommRing R] {x rP rM : R}
    (hP : rP ^ 2 = (1 - x ^ 4) * (1 - 2 * x - x ^ 2))
    (hM : rM ^ 2 = (1 - x ^ 4) * (1 + 2 * x - x ^ 2)) :
    (((1 - x + x ^ 2 + x ^ 3 - rP) * (1 + x + x ^ 2 - x ^ 3 - rM) * (x ^ 2 - 2) +
        2 * x ^ 2 * ((1 - x + x ^ 2 + x ^ 3 - rP) + (1 + x + x ^ 2 - x ^ 3 - rM)) +
        4 * x ^ 2 - 8 * x ^ 4)) *
      ((21 - 68 * x ^ 2 + 82 * x ^ 4 - 40 * x ^ 6 + 5 * x ^ 8) +
        (-9 - x + 18 * x ^ 2 - 9 * x ^ 4 + x ^ 5) * rP +
        (-9 + x + 18 * x ^ 2 - 9 * x ^ 4 - x ^ 5) * rM + (-3 + 3 * x ^ 2) * (rP * rM)) =
      4 * (18 - 38 * x ^ 2 + 23 * x ^ 4 - 2 * x ^ 6) *
        (((1 - x + x ^ 2 + x ^ 3 - rP) - 2 * x ^ 2) *
          ((1 + x + x ^ 2 - x ^ 3 - rM) - 2 * x ^ 2) * (x ^ 2 - 1)) := by
  have h1 : ((1 - x + x ^ 2 + x ^ 3 - rP) * (1 + x + x ^ 2 - x ^ 3 - rM) * (x ^ 2 - 2) +
      2 * x ^ 2 * ((1 - x + x ^ 2 + x ^ 3 - rP) + (1 + x + x ^ 2 - x ^ 3 - rM)) +
      4 * x ^ 2 - 8 * x ^ 4) =
      ((1 - x + x ^ 2 + x ^ 3) * (1 + x + x ^ 2 - x ^ 3) * (x ^ 2 - 2) +
        2 * x ^ 2 * (2 + 2 * x ^ 2) + 4 * x ^ 2 - 8 * x ^ 4) +
      (-(1 + x + x ^ 2 - x ^ 3) * (x ^ 2 - 2) - 2 * x ^ 2) * rP +
      (-(1 - x + x ^ 2 + x ^ 3) * (x ^ 2 - 2) - 2 * x ^ 2) * rM +
      (x ^ 2 - 2) * (rP * rM) := by ring
  rw [h1, biquad_mul hP hM]; ring

private lemma df11_biquad_poly_id {R : Type*} [CommRing R] {x rP rM : R}
    (hP : rP ^ 2 = (1 - x ^ 4) * (1 - 2 * x - x ^ 2))
    (hM : rM ^ 2 = (1 - x ^ 4) * (1 + 2 * x - x ^ 2)) :
    let Bp0 := 1 - x + x ^ 2 + x ^ 3; let Bm0 := 1 + x + x ^ 2 - x ^ 3
    let D0 := 18 - 38 * x ^ 2 + 23 * x ^ 4 - 2 * x ^ 6
    let Den0 := (Bp0 - rP) * (Bm0 - rM) * (x ^ 2 - 2) +
      2 * x ^ 2 * ((Bp0 - rP) + (Bm0 - rM)) + 4 * x ^ 2 - 8 * x ^ 4
    let dAp := -x * (1 + x ^ 2) * (rP * rM) - (-x * (1 + x ^ 2) * Bp0 + 4 * x ^ 3) * rM
    let dAm := x * (1 + x ^ 2) * (rP * rM) - (x * (1 + x ^ 2) * Bm0 - 4 * x ^ 3) * rP
    let dDen := (dAp * (Bm0 - rM) + (Bp0 - rP) * dAm) * (x ^ 2 - 2) +
      2 * x ^ 2 * ((x * (rP * rM) * (Bp0 - rP) + dAp) + (-x * (rP * rM) * (Bm0 - rM) + dAm))
    let dNum := ((dAp + 2 * x ^ 3 * (rP * rM)) * (Bm0 - 2 * x ^ 2 - rM) +
      (Bp0 - 2 * x ^ 2 - rP) * (dAm - 2 * x ^ 3 * (rP * rM))) * (x ^ 2 - 1)
    let F11_4D0 := (21 - 68 * x ^ 2 + 82 * x ^ 4 - 40 * x ^ 6 + 5 * x ^ 8) +
      (-9 - x + 18 * x ^ 2 - 9 * x ^ 4 + x ^ 5) * rP +
      (-9 + x + 18 * x ^ 2 - 9 * x ^ 4 - x ^ 5) * rM + (-3 + 3 * x ^ 2) * (rP * rM)
    let qc1 := -48 * x ^ 2 + 96 * x ^ 4 + 51 * x ^ 6 - 192 * x ^ 8 +
      42 * x ^ 10 + 96 * x ^ 12 - 45 * x ^ 14
    let qcp := 72 * x - 72 * x ^ 2 - 352 * x ^ 3 + 208 * x ^ 4 + 784 * x ^ 5 - 107 * x ^ 6 -
      957 * x ^ 7 - 173 * x ^ 8 + 605 * x ^ 9 + 187 * x ^ 10 - 149 * x ^ 11 - 35 * x ^ 12 -
      3 * x ^ 13 - 8 * x ^ 14
    let qcm := -72 * x - 72 * x ^ 2 + 352 * x ^ 3 + 208 * x ^ 4 - 784 * x ^ 5 - 107 * x ^ 6 +
      957 * x ^ 7 - 173 * x ^ 8 - 605 * x ^ 9 + 187 * x ^ 10 + 149 * x ^ 11 - 35 * x ^ 12 +
      3 * x ^ 13 - 8 * x ^ 14
    let qcrm := 48 * x ^ 2 - 240 * x ^ 4 + 579 * x ^ 6 - 681 * x ^ 8 + 345 * x ^ 10 - 51 * x ^ 12
    let dF_num := qcrm * (1 - x ^ 4) ^ 2 + (qcm * (1 - x ^ 4)) * rP +
      (qcp * (1 - x ^ 4)) * rM + qc1 * (rP * rM)
    Den0 * (4 * D0 * dF_num) + 2 * D0 ^ 2 * (1 + x ^ 2) * (dDen * F11_4D0) =
      2 * D0 ^ 2 * (1 + x ^ 2) * (4 * D0 * dNum) := by
  intro Bp0 Bm0 D0 Den0 dAp dAm dDen dNum F11_4D0 qc1 qcp qcm qcrm dF_num
  have hDen0 : Den0 =
      (Bp0 * Bm0 * (x ^ 2 - 2) + 2 * x ^ 2 * (Bp0 + Bm0) + 4 * x ^ 2 - 8 * x ^ 4) +
      (-Bm0 * (x ^ 2 - 2) - 2 * x ^ 2) * rP + (-Bp0 * (x ^ 2 - 2) - 2 * x ^ 2) * rM +
      (x ^ 2 - 2) * (rP * rM) := by dsimp only [Den0]; ring
  have hdDen : dDen =
      (4 * x ^ 2 - 14 * x ^ 4 + 14 * x ^ 6 + 4 * x ^ 8 - 16 * x ^ 10 + 10 * x ^ 12 - 2 * x ^ 14) +
      (-4 * x ^ 2 - 4 * x ^ 3 + 8 * x ^ 4 + 8 * x ^ 5 - 6 * x ^ 6 - 2 * x ^ 7 +
        4 * x ^ 8 - 4 * x ^ 9 - 2 * x ^ 10 + 2 * x ^ 11) * rP +
      (-4 * x ^ 2 + 4 * x ^ 3 + 8 * x ^ 4 - 8 * x ^ 5 - 6 * x ^ 6 + 2 * x ^ 7 +
        4 * x ^ 8 + 4 * x ^ 9 - 2 * x ^ 10 - 2 * x ^ 11) * rM +
      (4 * x ^ 2 - 6 * x ^ 4 + 2 * x ^ 8) * (rP * rM) := by
    dsimp only [dDen, dAp, dAm, Bp0, Bm0]
    linear_combination ((-2 * x - 2 * x ^ 2 + 5 * x ^ 3 + x ^ 4 - 4 * x ^ 5 + 2 * x ^ 6 +
        x ^ 7 - x ^ 8) + (2 * x - x ^ 3 - x ^ 5) * rM) * hP +
      ((2 * x - 2 * x ^ 2 - 5 * x ^ 3 + x ^ 4 + 4 * x ^ 5 + 2 * x ^ 6 - x ^ 7 - x ^ 8) +
        (-2 * x + x ^ 3 + x ^ 5) * rP) * hM
  have hdNum : dNum =
      (2 * x ^ 2 - 8 * x ^ 4 + 10 * x ^ 6 - 10 * x ^ 10 + 8 * x ^ 12 - 2 * x ^ 14) +
      (-2 * x ^ 2 - 2 * x ^ 3 + 6 * x ^ 4 + 6 * x ^ 5 - 6 * x ^ 6 - 6 * x ^ 7 +
        2 * x ^ 8 + 2 * x ^ 9) * rP +
      (-2 * x ^ 2 + 2 * x ^ 3 + 6 * x ^ 4 - 6 * x ^ 5 - 6 * x ^ 6 + 6 * x ^ 7 +
        2 * x ^ 8 - 2 * x ^ 9) * rM +
      (2 * x ^ 2 - 6 * x ^ 4 + 6 * x ^ 6 - 2 * x ^ 8) * (rP * rM) := by
    dsimp only [dNum, dAp, dAm, Bp0, Bm0]
    linear_combination ((-x - x ^ 2 + 3 * x ^ 3 + x ^ 4 - 3 * x ^ 5 + x ^ 6 + x ^ 7 - x ^ 8) +
        (x - 2 * x ^ 3 + x ^ 5) * rM) * hP +
      ((x - x ^ 2 - 3 * x ^ 3 + x ^ 4 + 3 * x ^ 5 + x ^ 6 - x ^ 7 - x ^ 8) +
        (-x + 2 * x ^ 3 - x ^ 5) * rP) * hM
  have h1 : Den0 * (4 * D0 * dF_num) = 4 * D0 * (Den0 * dF_num) := by ring
  rw [h1, hDen0, hdDen, hdNum]; dsimp only [dF_num, F11_4D0]
  rw [biquad_mul hP hM, biquad_mul hP hM]; dsimp only [Bp0, Bm0, D0, qc1, qcp, qcm, qcrm]; ring

private lemma dualFst_diagWMap_sec2Sqrt {S : BivSeries} {r : ℚ⟦X⟧}
    (hS_cc : constantCoeff S = 1 - X) (hr_cc : constantCoeff r = 1)
    (hSq : dualFst (diagWMap evalPQDual S) ^ 2 = r ^ 2) :
    dualFst (diagWMap evalPQDual S) = r := by
  have hc1 : constantCoeff (dualFst (diagWMap evalPQDual S)) = 1 := by
    rw [dualFst, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      constantCoeff_diagWMap, hS_cc]; simp
  refine eq_of_sq_eq_of_constantCoeff (hc1.trans hr_cc.symm)
    (by rw [hc1, mul_one]; exact isUnit_of_invertible (2 : ℚ)) hSq rfl

/-- Pole-free 4-term algebraic decomposition in $\mathbb{Q}\llbracket X \rrbracket$ of the
$\varepsilon$-part `sec2DualLevelMoment` of `expand 2 (diagEvalDual F_series)`. -/
theorem sec2_dual_level_moment_eq :
    sec2DualLevelMoment =
      (2 * sec2MomD0 ^ 2 * (1 + X ^ 2))⁻¹ *
        (sec2MomQc1 + sec2MomQcp * sec2MomU4 * sec2MomSp⁻¹ +
          sec2MomQcm * sec2MomU4 * sec2MomSm⁻¹ +
          sec2MomQcrm * (1 - X ^ 4) * (sec2MomSp * sec2MomSm)⁻¹) := by
  let ψ : BivSeries →+* (DualNumber ℚ)⟦X⟧ := diagWMap evalPQDual
  obtain ⟨hxψ, hyψ, h3⟩ := diagWMap_vars evalPQDual
  have hqψ : ψ qSer = 1 + C DualNumber.eps := by
    rw [show ψ qSer = C (evalPQDual qVar) from h3, evalPQDual_qVar, map_add, map_one]
  have hdF_eq : dualSnd (ψ (substPQQ_W2 F_series)) = sec2DualLevelMoment := by
    rw [show ψ (substPQQ_W2 F_series) = expand 2 (by norm_num) (diagEvalDual F_series) from
      diagEvalDual_def _ ▸ diagWMap_substPQQ_W2 evalPQDual (by simp) F_series,
      sec2DualLevelMoment_def]; rfl
  let epsX : (DualNumber ℚ)⟦X⟧ := C DualNumber.eps
  have heps2 : epsX * epsX = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hBp : ψ sec2QuadBPlus = (1 - X + X ^ 2 + X ^ 3) - epsX * X * (1 + X ^ 2) := by
    simp only [epsX, sec2QuadBPlus_def, map_add, map_sub, map_mul, map_one, map_ofNat]
    rw [hxψ, hyψ, hqψ]; ring
  have hBm : ψ sec2QuadBMinus = (1 + X + X ^ 2 - X ^ 3) + epsX * X * (1 + X ^ 2) := by
    simp only [epsX, sec2QuadBMinus_def, map_add, map_sub, map_mul, map_one, map_ofNat]
    rw [hxψ, hyψ, hqψ]; ring
  have hCp : ψ sec2QuadCPlus = 1 - epsX * X := by
    simp only [epsX, sec2QuadCPlus_def, map_sub, map_mul, map_one]; rw [hxψ, hqψ]; ring
  have hCm : ψ sec2QuadCMinus = 1 + epsX * X := by
    simp only [epsX, sec2QuadCMinus_def, map_add, map_sub, map_mul, map_one]; rw [hxψ, hqψ]; ring
  have hCpCm : ψ sec2QuadCPlus * ψ sec2QuadCMinus = 1 := by
    rw [hCp, hCm]; linear_combination -X ^ 2 * heps2
  have hfst_eps : dualFst epsX = 0 := by
    change PowerSeries.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom (C DualNumber.eps) = 0
    rw [map_C]; simp [DualNumber.fst_eps]
  have hsnd_eps : dualSnd epsX = 1 := by rw [dualSnd_C, DualNumber.snd_eps, map_one]
  have hfst_X : dualFst X = X := map_X _
  have hsnd_X : dualSnd (X : (DualNumber ℚ)⟦X⟧) = 0 := by simpa using dualSnd_X_pow 1
  let Bp0 : ℚ⟦X⟧ := 1 - X + X ^ 2 + X ^ 3; let Bm0 : ℚ⟦X⟧ := 1 + X + X ^ 2 - X ^ 3
  have hfst_Bp : dualFst (ψ sec2QuadBPlus) = Bp0 := by simp [Bp0, hBp, hfst_eps, hfst_X]
  have hfst_Bm : dualFst (ψ sec2QuadBMinus) = Bm0 := by simp [Bm0, hBm, hfst_eps, hfst_X]
  have hfst_Cp : dualFst (ψ sec2QuadCPlus) = 1 := by simp [hCp, hfst_eps, hfst_X]
  have hfst_Cm : dualFst (ψ sec2QuadCMinus) = 1 := by simp [hCm, hfst_eps, hfst_X]
  have hsnd_Bp : dualSnd (ψ sec2QuadBPlus) = -X * (1 + X ^ 2) := by
    rw [hBp]; simp only [dualSnd_add, dualSnd_sub, dualSnd_mul, dualSnd_one, dualSnd_X_pow, hsnd_X,
      hsnd_eps, hfst_eps, map_add, map_one, map_pow, hfst_X]; ring
  have hsnd_Bm : dualSnd (ψ sec2QuadBMinus) = X * (1 + X ^ 2) := by
    rw [hBm]; simp only [dualSnd_add, dualSnd_sub, dualSnd_mul, dualSnd_one, dualSnd_X_pow, hsnd_X,
      hsnd_eps, hfst_eps, map_add, map_one, map_pow, hfst_X]; ring
  have hsnd_Cp : dualSnd (ψ sec2QuadCPlus) = -X := by
    rw [hCp, dualSnd_sub, dualSnd_one, dualSnd_mul, hsnd_eps, hfst_eps, hsnd_X, hfst_X]; ring
  have hsnd_Cm : dualSnd (ψ sec2QuadCMinus) = X := by
    rw [hCm, dualSnd_add, dualSnd_one, dualSnd_mul, hsnd_eps, hfst_eps, hsnd_X, hfst_X]; ring
  set rP : ℚ⟦X⟧ := sec2MomU4 * sec2MomSp; set rM : ℚ⟦X⟧ := sec2MomU4 * sec2MomSm
  have hrP2 : rP ^ 2 = (1 - X ^ 4) * (1 - 2 * X - X ^ 2) := by
    dsimp only [rP]; rw [mul_pow, sec2MomU4_sq, sec2MomSp_sq]
  have hrM2 : rM ^ 2 = (1 - X ^ 4) * (1 + 2 * X - X ^ 2) := by
    dsimp only [rM]; rw [mul_pow, sec2MomU4_sq, sec2MomSm_sq]
  have hc_rP : constantCoeff rP = 1 := by
    dsimp only [rP]; rw [map_mul, sec2MomU4_def, sec2MomSp_def,
      constantCoeff_posSqrt _, constantCoeff_posSqrt _, mul_one]
  have hc_rM : constantCoeff rM = 1 := by
    dsimp only [rM]; rw [map_mul, sec2MomU4_def, sec2MomSm_def,
      constantCoeff_posSqrt _, constantCoeff_posSqrt _, mul_one]
  have hfst_sqP : dualFst (ψ sec2SqrtDiscPlus) = rP := by
    refine dualFst_diagWMap_sec2Sqrt constantCoeff_sec2SqrtDiscPlus hc_rP ?_
    rw [← map_pow, ← map_pow, sec2SqrtDiscPlus_sq, map_sub, map_pow, map_mul, map_mul, map_ofNat,
      map_pow, hyψ, map_sub, map_pow, map_mul, map_mul, map_ofNat, map_pow, map_pow,
      hfst_Bp, hfst_Cp, hfst_X, hrP2]; dsimp only [Bp0]; ring
  have hfst_sqM : dualFst (ψ sec2SqrtDiscMinus) = rM := by
    refine dualFst_diagWMap_sec2Sqrt constantCoeff_sec2SqrtDiscMinus hc_rM ?_
    rw [← map_pow, ← map_pow, sec2SqrtDiscMinus_sq, map_sub, map_pow, map_mul, map_mul, map_ofNat,
      map_pow, hyψ, map_sub, map_pow, map_mul, map_mul, map_ofNat, map_pow, map_pow,
      hfst_Bm, hfst_Cm, hfst_X, hrM2]; dsimp only [Bm0]; ring
  have htwo : (2 : ℚ⟦X⟧) ≠ 0 := fun h ↦ by
    have hc := congrArg constantCoeff h; rw [map_ofNat, map_zero] at hc; norm_num at hc
  have hsnd_sqP : rP * dualSnd (ψ sec2SqrtDiscPlus) = -X * (1 + X ^ 2) * Bp0 + 4 * X ^ 3 := by
    have hsq := congrArg (fun S ↦ dualSnd (ψ S)) sec2SqrtDiscPlus_sq
    simp only [map_pow, map_sub, map_mul, map_ofNat] at hsq
    rw [dualSnd_pow_two, hfst_sqP, dualSnd_sub, dualSnd_pow_two, hfst_Bp, hsnd_Bp,
      dualSnd_mul, dualSnd_pow_two, hfst_Cp, hsnd_Cp, hyψ,
      show dualSnd ((4 : (DualNumber ℚ)⟦X⟧) * X ^ 2) = 0 from dualSnd_nat_mul_X_pow 4 2,
      map_mul, map_ofNat, map_pow, hfst_X] at hsq
    exact mul_left_cancel₀ htwo (by linear_combination hsq)
  have hsnd_sqM : rM * dualSnd (ψ sec2SqrtDiscMinus) = X * (1 + X ^ 2) * Bm0 - 4 * X ^ 3 := by
    have hsq := congrArg (fun S ↦ dualSnd (ψ S)) sec2SqrtDiscMinus_sq
    simp only [map_pow, map_sub, map_mul, map_ofNat] at hsq
    rw [dualSnd_pow_two, hfst_sqM, dualSnd_sub, dualSnd_pow_two, hfst_Bm, hsnd_Bm,
      dualSnd_mul, dualSnd_pow_two, hfst_Cm, hsnd_Cm, hyψ,
      show dualSnd ((4 : (DualNumber ℚ)⟦X⟧) * X ^ 2) = 0 from dualSnd_nat_mul_X_pow 4 2,
      map_mul, map_ofNat, map_pow, hfst_X] at hsq
    exact mul_left_cancel₀ htwo (by linear_combination hsq)
  let ApD := ψ sec2QuadBPlus - ψ sec2SqrtDiscPlus
  let AmD := ψ sec2QuadBMinus - ψ sec2SqrtDiscMinus
  let DenD := ApD * AmD * (X ^ 2 - 2) +
    2 * X ^ 2 * (ψ sec2QuadCMinus * ApD + ψ sec2QuadCPlus * AmD) + 4 * X ^ 2 - 8 * X ^ 4
  let NumD := (ApD - 2 * X ^ 2 * ψ sec2QuadCPlus) *
    (AmD - 2 * X ^ 2 * ψ sec2QuadCMinus) * (X ^ 2 - 1)
  have hmainD : DenD * ψ (substPQQ_W2 F_series) = NumD := by
    have huP := congrArg ψ two_mul_ySer_mul_cPlus_mul_sec2RootPlus
    have huM := congrArg ψ two_mul_ySer_mul_cMinus_mul_sec2RootMinus
    have hthm := congrArg ψ thm2_2_F_qq_cleared
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat] at huP huM hthm
    rw [hyψ] at huP huM hthm
    have huP' : 2 * X ^ 2 * ψ sec2RootPlus = ψ sec2QuadCMinus * ApD := by
      dsimp only [ApD]
      linear_combination ψ sec2QuadCMinus * huP - 2 * X ^ 2 * ψ sec2RootPlus * hCpCm
    have huM' : 2 * X ^ 2 * ψ sec2RootMinus = ψ sec2QuadCPlus * AmD := by
      dsimp only [AmD]
      linear_combination ψ sec2QuadCPlus * huM - 2 * X ^ 2 * ψ sec2RootMinus * hCpCm
    have hDenEq : DenD = 4 * X ^ 2 * (ψ sec2RootPlus * ψ sec2RootMinus * X ^ 2 * (X ^ 2 - 2) +
        (ψ sec2RootPlus + ψ sec2RootMinus) * X ^ 2 - 2 * X ^ 2 + 1) := by
      dsimp only [DenD]
      linear_combination -(X ^ 2 - 2) * (ψ sec2QuadCPlus * AmD) * huP' -
        (X ^ 2 - 2) * (2 * X ^ 2 * ψ sec2RootPlus) * huM' -
        2 * X ^ 2 * huP' - 2 * X ^ 2 * huM' - (X ^ 2 - 2) * ApD * AmD * hCpCm
    have hNumEq : NumD =
        4 * X ^ 2 * ((ψ sec2RootPlus - 1) * (ψ sec2RootMinus - 1) * X ^ 2 * (X ^ 2 - 1)) := by
      dsimp only [NumD]
      linear_combination -(X ^ 2 - 1) * (ψ sec2QuadCPlus * AmD - 2 * X ^ 2) * huP' -
        (X ^ 2 - 1) * (2 * X ^ 2 * ψ sec2RootPlus - 2 * X ^ 2) * huM' -
        (X ^ 2 - 1) * (ApD * AmD - 4 * X ^ 4) * hCpCm
    rw [hDenEq, hNumEq, mul_assoc, hthm]
  have hfst_main := congrArg dualFst hmainD; rw [map_mul] at hfst_main
  have hsnd_main := congrArg dualSnd hmainD; rw [dualSnd_mul, hdF_eq] at hsnd_main
  set F11 := dualFst (ψ (substPQQ_W2 F_series))
  have hfst_Den : dualFst DenD =
      (Bp0 - rP) * (Bm0 - rM) * (X ^ 2 - 2) + 2 * X ^ 2 * ((Bp0 - rP) + (Bm0 - rM)) +
        4 * X ^ 2 - 8 * X ^ 4 := by
    simp only [DenD, ApD, AmD, map_add, map_sub, map_mul, map_pow, map_ofNat,
      hfst_Bp, hfst_Bm, hfst_Cp, hfst_Cm, hfst_sqP, hfst_sqM, hfst_X, one_mul]
  have hfst_Num : dualFst NumD =
      ((Bp0 - rP) - 2 * X ^ 2) * ((Bm0 - rM) - 2 * X ^ 2) * (X ^ 2 - 1) := by
    simp only [NumD, ApD, AmD, map_sub, map_mul, map_pow, map_one, map_ofNat,
      hfst_Bp, hfst_Bm, hfst_Cp, hfst_Cm, hfst_sqP, hfst_sqM, hfst_X, mul_one]
  have hDen0_ne : dualFst DenD ≠ 0 := by
    have hDen_fac : dualFst DenD = 4 * X ^ 2 *
        (dualFst (ψ sec2RootPlus) * dualFst (ψ sec2RootMinus) * X ^ 2 * (X ^ 2 - 2) +
          (dualFst (ψ sec2RootPlus) + dualFst (ψ sec2RootMinus)) * X ^ 2 - 2 * X ^ 2 + 1) := by
      have huP := congrArg (fun S ↦ dualFst (ψ S)) two_mul_ySer_mul_cPlus_mul_sec2RootPlus
      have huM := congrArg (fun S ↦ dualFst (ψ S)) two_mul_ySer_mul_cMinus_mul_sec2RootMinus
      simp only [map_mul, map_sub, map_ofNat, hfst_Bp, hfst_Bm, hfst_Cp, hfst_Cm, hfst_sqP,
        hfst_sqM, mul_one] at huP huM
      rw [hyψ, map_pow, hfst_X] at huP huM; rw [hfst_Den]
      linear_combination -(X ^ 2 - 2) * (2 * X ^ 2 * dualFst (ψ sec2RootMinus)) * huP -
        (X ^ 2 - 2) * (Bp0 - rP) * huM - 2 * X ^ 2 * huP - 2 * X ^ 2 * huM
    rw [hDen_fac]
    refine mul_ne_zero (mul_ne_zero four_ne_zero_ps (pow_ne_zero 2 X_ne_zero)) fun h0 ↦ ?_
    have hc := congrArg constantCoeff h0
    have hcP : constantCoeff (dualFst (ψ sec2RootPlus)) = 1 := by
      rw [dualFst, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
        constantCoeff_diagWMap, constantCoeff_sec2RootPlus]; simp
    have hcM : constantCoeff (dualFst (ψ sec2RootMinus)) = 1 := by
      rw [dualFst, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
        constantCoeff_diagWMap, constantCoeff_sec2RootMinus]; simp
    simp [hcP, hcM] at hc
  have hF11_eq : 4 * sec2MomD0 * F11 =
      (21 - 68 * X ^ 2 + 82 * X ^ 4 - 40 * X ^ 6 + 5 * X ^ 8) +
      (-9 - X + 18 * X ^ 2 - 9 * X ^ 4 + X ^ 5) * rP +
      (-9 + X + 18 * X ^ 2 - 9 * X ^ 4 - X ^ 5) * rM + (-3 + 3 * X ^ 2) * (rP * rM) := by
    refine mul_left_cancel₀ hDen0_ne ?_; have hid := f11_biquad_poly_id hrP2 hrM2
    rw [← hfst_Den, ← hfst_Num, ← sec2MomD0_def] at hid
    linear_combination -hid + 4 * sec2MomD0 * hfst_main
  have hrPM_dsqp : rP * rM * dualSnd (ψ sec2SqrtDiscPlus) =
      (-X * (1 + X ^ 2) * Bp0 + 4 * X ^ 3) * rM := by linear_combination rM * hsnd_sqP
  have hrPM_dsqm : rP * rM * dualSnd (ψ sec2SqrtDiscMinus) =
      (X * (1 + X ^ 2) * Bm0 - 4 * X ^ 3) * rP := by linear_combination rP * hsnd_sqM
  have hsnd_X2m2 : dualSnd ((X : (DualNumber ℚ)⟦X⟧) ^ 2 - 2) = 0 := by
    rw [dualSnd_sub, dualSnd_X_pow]
    change _ - dualSnd ((2 : ℕ) : (DualNumber ℚ)⟦X⟧) = 0
    rw [dualSnd_nat 2, sub_zero]
  have hsnd_X2m1 : dualSnd ((X : (DualNumber ℚ)⟦X⟧) ^ 2 - 1) = 0 := by
    rw [dualSnd_sub, dualSnd_X_pow 2, dualSnd_one, sub_zero]
  have hsnd_4X2m8X4 : dualSnd (4 * (X : (DualNumber ℚ)⟦X⟧) ^ 2 - 8 * X ^ 4) = 0 := by
    change dualSnd (((4 : ℕ) : (DualNumber ℚ)⟦X⟧) * X ^ 2 -
      ((8 : ℕ) : (DualNumber ℚ)⟦X⟧) * X ^ 4) = 0
    rw [dualSnd_sub, dualSnd_nat_mul_X_pow 4 2, dualSnd_nat_mul_X_pow 8 4, sub_zero]
  have hsnd_2X2 : dualSnd (2 * (X : (DualNumber ℚ)⟦X⟧) ^ 2) = 0 := by
    change dualSnd (((2 : ℕ) : (DualNumber ℚ)⟦X⟧) * X ^ 2) = 0
    exact dualSnd_nat_mul_X_pow 2 2
  have hfst_2X2 : dualFst (2 * (X : (DualNumber ℚ)⟦X⟧) ^ 2) = 2 * X ^ 2 := by
    simp [hfst_X, map_ofNat]
  have hfst_X2m2 : dualFst ((X : (DualNumber ℚ)⟦X⟧) ^ 2 - 2) = X ^ 2 - 2 := by
    simp [hfst_X, map_ofNat]
  have hfst_X2m1 : dualFst ((X : (DualNumber ℚ)⟦X⟧) ^ 2 - 1) = X ^ 2 - 1 := by simp [hfst_X]
  let dAp : ℚ⟦X⟧ := -X * (1 + X ^ 2) * (rP * rM) - (-X * (1 + X ^ 2) * Bp0 + 4 * X ^ 3) * rM
  let dAm : ℚ⟦X⟧ := X * (1 + X ^ 2) * (rP * rM) - (X * (1 + X ^ 2) * Bm0 - 4 * X ^ 3) * rP
  have hDen_s : rP * rM * dualSnd DenD =
      (dAp * (Bm0 - rM) + (Bp0 - rP) * dAm) * (X ^ 2 - 2) + 2 * X ^ 2 *
        ((X * (rP * rM) * (Bp0 - rP) + dAp) + (-X * (rP * rM) * (Bm0 - rM) + dAm)) := by
    have hD1 : dualSnd (ApD * AmD * (X ^ 2 - 2)) =
        ((dualSnd (ψ sec2QuadBPlus) - dualSnd (ψ sec2SqrtDiscPlus)) * (Bm0 - rM) +
          (Bp0 - rP) * (dualSnd (ψ sec2QuadBMinus) - dualSnd (ψ sec2SqrtDiscMinus))) *
        (X ^ 2 - 2) := by
      dsimp only [ApD, AmD]
      rw [dualSnd_mul, hsnd_X2m2, mul_zero, zero_add, hfst_X2m2, dualSnd_mul, dualSnd_sub,
        dualSnd_sub, map_sub, map_sub, hfst_Bp, hfst_Bm, hfst_sqP, hfst_sqM]; ring
    have hD2 : dualSnd (2 * X ^ 2 * (ψ sec2QuadCMinus * ApD + ψ sec2QuadCPlus * AmD)) =
        2 * X ^ 2 * (X * (Bp0 - rP) + (dualSnd (ψ sec2QuadBPlus) - dualSnd (ψ sec2SqrtDiscPlus)) +
          (-X * (Bm0 - rM) + (dualSnd (ψ sec2QuadBMinus) - dualSnd (ψ sec2SqrtDiscMinus)))) := by
      dsimp only [ApD, AmD]
      rw [dualSnd_mul, hsnd_2X2, zero_mul, add_zero, hfst_2X2, dualSnd_add, dualSnd_mul,
        dualSnd_mul, hsnd_Cm, hsnd_Cp, hfst_Cm, hfst_Cp, map_sub, map_sub, hfst_Bp, hfst_Bm,
        hfst_sqP, hfst_sqM, dualSnd_sub, dualSnd_sub]; ring
    have hDen_rw : DenD = ApD * AmD * (X ^ 2 - 2) +
        2 * X ^ 2 * (ψ sec2QuadCMinus * ApD + ψ sec2QuadCPlus * AmD) +
        (4 * X ^ 2 - 8 * X ^ 4) := by dsimp only [DenD]; ring
    have hsnd_Den : dualSnd DenD = dualSnd (ApD * AmD * (X ^ 2 - 2)) +
        dualSnd (2 * X ^ 2 * (ψ sec2QuadCMinus * ApD + ψ sec2QuadCPlus * AmD)) := by
      rw [hDen_rw, dualSnd_add, hsnd_4X2m8X4, add_zero, dualSnd_add]
    rw [hsnd_Den, hD1, hD2, hsnd_Bp, hsnd_Bm]; dsimp only [dAp, dAm]
    linear_combination -((Bm0 - rM) * (X ^ 2 - 2) + 2 * X ^ 2) * hrPM_dsqp -
      ((Bp0 - rP) * (X ^ 2 - 2) + 2 * X ^ 2) * hrPM_dsqm
  have hNum_s : rP * rM * dualSnd NumD =
      ((dAp + 2 * X ^ 3 * (rP * rM)) * (Bm0 - 2 * X ^ 2 - rM) +
        (Bp0 - 2 * X ^ 2 - rP) * (dAm - 2 * X ^ 3 * (rP * rM))) * (X ^ 2 - 1) := by
    have hsnd_Num : dualSnd NumD =
        (((dualSnd (ψ sec2QuadBPlus) - dualSnd (ψ sec2SqrtDiscPlus)) + 2 * X ^ 3) *
            (Bm0 - 2 * X ^ 2 - rM) +
          (Bp0 - 2 * X ^ 2 - rP) *
            ((dualSnd (ψ sec2QuadBMinus) - dualSnd (ψ sec2SqrtDiscMinus)) - 2 * X ^ 3)) *
          (X ^ 2 - 1) := by
      dsimp only [NumD, ApD, AmD]
      have hsnd_2X2C : ∀ S : (DualNumber ℚ)⟦X⟧,
          dualSnd (2 * (X : (DualNumber ℚ)⟦X⟧) ^ 2 * S) = 2 * X ^ 2 * dualSnd S := fun S ↦ by
        rw [dualSnd_mul, hsnd_2X2, zero_mul, add_zero, hfst_2X2]
      have hfst_2X2C : ∀ S : (DualNumber ℚ)⟦X⟧,
          dualFst (2 * (X : (DualNumber ℚ)⟦X⟧) ^ 2 * S) = 2 * X ^ 2 * dualFst S := fun S ↦ by
        rw [map_mul, hfst_2X2]
      rw [dualSnd_mul, hsnd_X2m1, mul_zero, zero_add, hfst_X2m1, dualSnd_mul, dualSnd_sub,
        dualSnd_sub, dualSnd_sub, dualSnd_sub, hsnd_2X2C, hsnd_2X2C, hsnd_Cp, hsnd_Cm,
        map_sub, map_sub, map_sub, map_sub, hfst_2X2C, hfst_2X2C, hfst_Cp, hfst_Cm,
        hfst_Bp, hfst_Bm, hfst_sqP, hfst_sqM]
      ring
    rw [hsnd_Num, hsnd_Bp, hsnd_Bm]; dsimp only [dAp, dAm]
    linear_combination -((Bm0 - 2 * X ^ 2 - rM) * (X ^ 2 - 1)) * hrPM_dsqp -
      ((Bp0 - 2 * X ^ 2 - rP) * (X ^ 2 - 1)) * hrPM_dsqm
  have hD0_c : constantCoeff sec2MomD0 = 18 := by rw [sec2MomD0_def]; simp [map_ofNat]
  have hK_c : constantCoeff (2 * sec2MomD0 ^ 2 * (1 + X ^ 2)) ≠ 0 := by simp [hD0_c, map_ofNat]
  have hSp_inv : sec2MomSp * sec2MomSp⁻¹ = 1 := PowerSeries.mul_inv_cancel _
    (by rw [sec2MomSp_def, constantCoeff_posSqrt _]; exact one_ne_zero)
  have hSm_inv : sec2MomSm * sec2MomSm⁻¹ = 1 := PowerSeries.mul_inv_cancel _
    (by rw [sec2MomSm_def, constantCoeff_posSqrt _]; exact one_ne_zero)
  have hSpSm_inv : sec2MomSp * sec2MomSm * (sec2MomSp * sec2MomSm)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [map_mul, sec2MomSp_def, sec2MomSm_def, constantCoeff_posSqrt _,
        constantCoeff_posSqrt _, mul_one]; exact one_ne_zero)
  have hRHS_clear : rP * rM * (2 * sec2MomD0 ^ 2 * (1 + X ^ 2)) *
      ((2 * sec2MomD0 ^ 2 * (1 + X ^ 2))⁻¹ *
        (sec2MomQc1 + sec2MomQcp * sec2MomU4 * sec2MomSp⁻¹ +
          sec2MomQcm * sec2MomU4 * sec2MomSm⁻¹ +
          sec2MomQcrm * (1 - X ^ 4) * (sec2MomSp * sec2MomSm)⁻¹)) =
      sec2MomQcrm * (1 - X ^ 4) ^ 2 + sec2MomQcm * (1 - X ^ 4) * rP +
        sec2MomQcp * (1 - X ^ 4) * rM + sec2MomQc1 * (rP * rM) := by
    rw [mul_assoc, ← mul_assoc (2 * sec2MomD0 ^ 2 * (1 + X ^ 2)),
      PowerSeries.mul_inv_cancel _ hK_c, one_mul]
    have hU4_2 : sec2MomU4 ^ 2 = 1 - X ^ 4 := sec2MomU4_sq; dsimp only [rP, rM]
    linear_combination sec2MomQcp * sec2MomU4 * sec2MomSm * sec2MomU4 ^ 2 * hSp_inv +
      sec2MomQcm * sec2MomU4 * sec2MomSp * sec2MomU4 ^ 2 * hSm_inv +
      sec2MomQcrm * (1 - X ^ 4) * sec2MomU4 ^ 2 * hSpSm_inv +
      (sec2MomQcp * sec2MomU4 * sec2MomSm + sec2MomQcm * sec2MomU4 * sec2MomSp +
        sec2MomQcrm * (1 - X ^ 4)) * hU4_2
  have hcancel_ne : dualFst DenD * (4 * sec2MomD0 * (rP * rM *
      (2 * sec2MomD0 ^ 2 * (1 + X ^ 2)))) ≠ 0 := by
    refine mul_ne_zero hDen0_ne (mul_ne_zero (mul_ne_zero four_ne_zero_ps ?_) (mul_ne_zero ?_ ?_))
    · intro h0; have := congrArg constantCoeff h0; rw [hD0_c, map_zero] at this; norm_num at this
    · intro h0; have := congrArg constantCoeff h0
      rw [map_mul, hc_rP, hc_rM, mul_one, map_zero] at this; exact one_ne_zero this
    · intro h0; exact hK_c (by rw [h0, map_zero])
  refine mul_left_cancel₀ hcancel_ne ?_
  have hid := df11_biquad_poly_id hrP2 hrM2; dsimp only at hid
  rw [← hfst_Den, ← sec2MomD0_def, ← hDen_s, ← hNum_s, ← hF11_eq,
    ← sec2MomQc1_def, ← sec2MomQcp_def, ← sec2MomQcm_eq_poly, ← sec2MomQcrm_def] at hid
  have h1 : dualFst DenD * (4 * sec2MomD0 * (rP * rM * (2 * sec2MomD0 ^ 2 * (1 + X ^ 2)))) *
      sec2DualLevelMoment =
      2 * sec2MomD0 ^ 2 * (1 + X ^ 2) * (4 * sec2MomD0 * (rP * rM * dualSnd NumD)) -
      2 * sec2MomD0 ^ 2 * (1 + X ^ 2) * (rP * rM * dualSnd DenD * (4 * sec2MomD0 * F11)) := by
    linear_combination 4 * sec2MomD0 * (rP * rM) * (2 * sec2MomD0 ^ 2 * (1 + X ^ 2)) * hsnd_main
  rw [h1, ← hid, mul_assoc (dualFst DenD), mul_assoc (4 * sec2MomD0), hRHS_clear]; ring

end Papers.arxiv_2102_00445
