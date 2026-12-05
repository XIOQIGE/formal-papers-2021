module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v3), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.PolarInnerProduct

/-!
# Quartic Oscillator with a Cubic Term and Sextic Anharmonic Oscillator

Formalizes Sections 5 and 6 (Eqs. (47)–(53) and (54)–(61)) of I. Marquette and C. Quesne,
*Algebraic construction of associated functions of nondiagonalizable models with anharmonic
oscillator complex interaction* (`arXiv:2111.01617v3`).

## Main declarations

- Section 5 (`cubicF`, `cubicWord`, `cubicPsi10`..`cubicPsi22`, `cubicState`): operators,
  commutators (`lie_hamiltonianOp_cubic_*`, `lie_bmOp_bpOp_cubic`), associated functions,
  Jordan chains, `P₂T` invariance, and biorthogonality.
- Section 6 (`sexticF`, `sexticWord`, `sexticPsi10`..`sexticPsi22`, `sexticState`): operators,
  commutators (`lie_hamiltonianOp_sextic_*`, `lie_bmOp_bpOp_sextic`), associated functions,
  Jordan chains, `P₂T` invariance, and biorthogonality.

## Source correspondence

- `main.tex`, Sections 5–6 (Eqs. (47)–(53), (54)–(61)).
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Shared ladder-word, Wirtinger, and `P₂T` engine -/

private noncomputable def ladderWord (a : ℂ) (F : Polynomial ℂ) (i j : ℕ) : SmoothPlane :=
  ((apOp a ^ i) * (bpOp a F ^ j)) (psiZero a F)
private lemma isPolyGaussian_ladderWord (a : ℂ) (F : Polynomial ℂ) (i j : ℕ) :
    IsPolyGaussian a F (ladderWord a F i j) := by
  rw [ladderWord, mul_apply_eq_comp]
  exact isPolyGaussian_apOp_pow i (isPolyGaussian_bpOp_pow j (isPolyGaussian_psiZero a F))
private lemma p2TOp_sub (f g : SmoothPlane) : p2TOp (f - g) = p2TOp f - p2TOp g := by ext z; simp
private lemma p2TOp_conj_real {c : ℂ} (hc : c.im = 0) : conj c = c :=
  Complex.conj_eq_iff_im.mpr hc
private lemma p2TOp_ladderWord {a : ℂ} (ha : a.im = 0) {F : Polynomial ℂ}
    (hF : ∀ k, (F.coeff k).im = 0) (i j : ℕ) :
    p2TOp (ladderWord a F i j) = ladderWord a F i j := by
  have hF' : ∀ k, ((Polynomial.derivative F).coeff k).im = 0 := fun k ↦ by
    rw [Polynomial.coeff_derivative]; simp [hF (k + 1)]
  have hap1 : ∀ g, p2TOp (apOp a g) = apOp a (p2TOp g) := fun g ↦ by
    simp only [apOp_apply, p2TOp_sub, dz_p2TOp, p2TOp_smul, p2TOp_mul, p2TOp_zBarCoord,
      p2TOp_conj_real ha]
  have hbp1 : ∀ g, p2TOp (bpOp a F g) = bpOp a F (p2TOp g) := fun g ↦ by
    simp only [bpOp_apply, p2TOp_sub, dzBar_p2TOp, p2TOp_smul, p2TOp_mul, p2TOp_zCoord,
      p2TOp_polyZBar hF', p2TOp_conj_real ha]
  have hbp : p2TOp ((bpOp a F ^ j) (psiZero a F)) = (bpOp a F ^ j) (psiZero a F) := by
    induction j with
    | zero => simpa [psiEig_zero] using p2TOp_psiEig ha hF (by simp : (1 : ℂ).im = 0) 0
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, hbp1, ih]
  rw [ladderWord, mul_apply_eq_comp]; induction i with
  | zero => simpa using hbp | succ k ih => rw [pow_succ', mul_apply_eq_comp, hap1, ih]
private lemma apOp_mulOp_polyZBar (a : ℂ) (Q : Polynomial ℂ) :
    apOp a * mulOp (polyZBar Q) = mulOp (polyZBar Q) * apOp a := by
  ext f z; simp only [mul_apply_eq_comp, apOp_apply, mulOp_apply, Derivation.leibniz, dz_polyZBar,
    smul_eq_mul, mul_zero, add_zero, SmoothPlane.coe_sub, SmoothPlane.coe_mul,
    SmoothPlane.coe_smul]; ring
private lemma bpOp_mul_polyZBar (a : ℂ) (F Q : Polynomial ℂ) (f : SmoothPlane) : bpOp a F
    (polyZBar Q * f) = polyZBar Q * bpOp a F f + polyZBar (Polynomial.derivative Q) * f := by
  ext z; simp only [bpOp_apply, Derivation.leibniz, dzBar_polyZBar, smul_eq_mul,
    SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_mul, SmoothPlane.coe_smul]; ring
private lemma zBarCoord_pow_mul_psiZero {a : ℂ} (ha : a ≠ 0) (F : Polynomial ℂ) (k : ℕ) :
    zBarCoord ^ k * psiZero a F = (-1 / (2 * a)) ^ k • ladderWord a F k 0 := by
  rw [ladderWord, pow_zero, mul_one, apOp_pow_psiZero a F k, smul_smul, ← mul_pow,
    show (-1 / (2 * a)) * (-2 * a) = 1 by field_simp [ha], one_pow, one_smul]
private lemma polyZBar_mul_psiZero {a : ℂ} (ha : a ≠ 0) (F Q : Polynomial ℂ) (N : ℕ)
    (hQ : Q.natDegree ≤ N) : polyZBar Q * psiZero a F =
      ∑ k ∈ Finset.range (N + 1), (Q.coeff k * (-1 / (2 * a)) ^ k) • ladderWord a F k 0 := by
  have hpoly : polyZBar Q = ∑ k ∈ Finset.range (N + 1), Q.coeff k • zBarCoord ^ k := by
    ext z; simp only [polyZBar_apply, Polynomial.eval_eq_sum_range]
    have hcoe : (∑ k ∈ Finset.range (N + 1), Q.coeff k • zBarCoord ^ k : SmoothPlane) z =
        ∑ k ∈ Finset.range (N + 1), Q.coeff k * conj z ^ k := by
      induction (Finset.range (N + 1)) using Finset.induction with
      | empty => simp | insert k s hk ih => simp [Finset.sum_insert hk, ih]
    rw [hcoe]
    have hsub :
        ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * conj z ^ i =
          ∑ k ∈ Finset.range (N + 1), Q.coeff k * conj z ^ k := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hQ)) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k), zero_mul]
    exact hsub
  rw [hpoly, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc, zBarCoord_pow_mul_psiZero ha F k, smul_smul]
private lemma bpOp_pow_ladderWord0 (a : ℂ) (F : Polynomial ℂ) (k j : ℕ) :
    (bpOp a F ^ j) (ladderWord a F k 0) = ladderWord a F k j := by
  rw [ladderWord, pow_zero, mul_one, ← mul_apply_eq_comp (bpOp a F ^ j) (apOp a ^ k),
    (((commute_apOp_bpOp a F).symm.pow_left j).pow_right k).eq, ladderWord]
private lemma apOp_pow_bpOp_pow_zBar_pow {a : ℂ} (ha : a ≠ 0) (F : Polynomial ℂ) (i j k : ℕ) :
    (apOp a ^ i) (apOp a ((bpOp a F ^ j) (zBarCoord ^ k * psiZero a F))) =
      (-1 / (2 * a)) ^ k • ladderWord a F (i + k + 1) j := by
  rw [zBarCoord_pow_mul_psiZero ha F k, map_smul, map_smul, map_smul, bpOp_pow_ladderWord0,
    ladderWord, ← mul_apply_eq_comp (apOp a), ← mul_apply_eq_comp (apOp a ^ i), ← mul_assoc,
    ← mul_assoc, ← pow_succ, ← pow_add, show i + 1 + k = i + k + 1 by omega, ← ladderWord]
private lemma hamiltonianOp_mul_apOp_pow (a : ℂ) (F : Polynomial ℂ) (i : ℕ) :
    hamiltonianOp a F * apOp a ^ i =
      apOp a ^ i * hamiltonianOp a F + (4 * a * (i : ℂ)) • apOp a ^ i := by
  induction i with | zero => simp | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, smul_mul_assoc, hamiltonianOp_mul_apOp]
    simp only [mul_add, mul_smul_comm, mul_one, ← mul_assoc, ← pow_succ]
    ext f z; simp only [LinearMap.add_apply, LinearMap.smul_apply, SmoothPlane.coe_add,
      SmoothPlane.coe_smul]; push_cast; ring
private lemma hamiltonianOp_bpOp_psiZero (a : ℂ) (F : Polynomial ℂ) :
    hamiltonianOp a F (bpOp a F (psiZero a F)) = (8 * a) • bpOp a F (psiZero a F) +
      (4 : ℂ) • apOp a (polyZBar (Polynomial.derivative F).derivative * psiZero a F) := by
  have hl := LinearMap.congr_fun (lie_hamiltonianOp_bpOp a F) (psiZero a F)
  have hc := LinearMap.congr_fun
    (apOp_mulOp_polyZBar a (Polynomial.derivative F).derivative) (psiZero a F)
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, mulOp_apply, hamiltonianOp_psiZero, map_smul] at hl hc
  rw [← hc] at hl; ext z; have hz := congrArg (fun f : SmoothPlane ↦ f z) hl
  simp only [SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul] at hz ⊢
  linear_combination hz
private lemma hamiltonianOp_bpOp_sq_psiZero (a : ℂ) (F : Polynomial ℂ) :
    hamiltonianOp a F ((bpOp a F ^ 2) (psiZero a F)) = (12 * a) • (bpOp a F ^ 2) (psiZero a F) +
      (8 : ℂ) • apOp a (bpOp a F (polyZBar (Polynomial.derivative F).derivative * psiZero a F)) -
      (4 : ℂ) • apOp a (polyZBar (Polynomial.derivative
        (Polynomial.derivative F).derivative) * psiZero a F) := by
  let F2 := (Polynomial.derivative F).derivative
  have hl := LinearMap.congr_fun (lie_hamiltonianOp_bpOp a F) (bpOp a F (psiZero a F))
  have hc1 := LinearMap.congr_fun (commute_apOp_bpOp a F).eq (polyZBar F2 * psiZero a F)
  have hc2 := LinearMap.congr_fun (apOp_mulOp_polyZBar a F2) (bpOp a F (psiZero a F))
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, mulOp_apply, hamiltonianOp_bpOp_psiZero] at hl hc1 hc2
  rw [map_add, map_smul, map_smul, ← hc1, ← hc2, eq_sub_iff_add_eq.mpr
    (bpOp_mul_polyZBar a F F2 (psiZero a F)).symm, map_sub,
    show bpOp a F (bpOp a F (psiZero a F)) = (bpOp a F ^ 2) (psiZero a F) from by
      rw [sq, mul_apply_eq_comp]] at hl
  ext z; have hz := congrArg (fun f : SmoothPlane ↦ f z) hl
  simp only [SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul] at hz ⊢
  linear_combination hz
private lemma hamiltonianOp_ladderWord_zero (a : ℂ) (F : Polynomial ℂ) (i : ℕ) :
    hamiltonianOp a F (ladderWord a F i 0) = (4 * a * ((i : ℂ) + 1)) • ladderWord a F i 0 := by
  rw [ladderWord, pow_zero, mul_one, ← mul_apply_eq_comp, hamiltonianOp_mul_apOp_pow]
  ext z; simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    hamiltonianOp_psiZero, map_smul, SmoothPlane.coe_add, SmoothPlane.coe_smul]; ring

/-! ### Unified `poly2346` potential and `bpPair2` pairing table -/

private noncomputable def poly2346 (b c3 c4 c6 : ℂ) : Polynomial ℂ :=
  C b * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c6 * X ^ 6
private lemma poly2346_eval_zero (b c3 c4 c6 : ℂ) : (poly2346 b c3 c4 c6).eval 0 = 0 := by
  simp [poly2346]
private lemma poly2346_deriv (b c3 c4 c6 : ℂ) : Polynomial.derivative (poly2346 b c3 c4 c6) =
    C (2 * b) * X + C (3 * c3) * X ^ 2 + C (4 * c4) * X ^ 3 + C (6 * c6) * X ^ 5 := by
  ext k; simp only [poly2346, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, Nat.cast_ofNat, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  split_ifs <;> first | omega | ring
private lemma poly2346_second_deriv (b c3 c4 c6 : ℂ) :
    Polynomial.derivative (Polynomial.derivative (poly2346 b c3 c4 c6)) =
      C (2 * b) + C (6 * c3) * X + C (12 * c4) * X ^ 2 + C (30 * c6) * X ^ 4 := by
  rw [poly2346_deriv]; ext k; simp only [derivative_add, derivative_mul, derivative_C, zero_mul,
    zero_add, derivative_X, mul_one, derivative_X_pow, Nat.cast_ofNat, coeff_add, coeff_C,
    coeff_C_mul, coeff_X_pow, coeff_X]; split_ifs <;> first | omega | ring
private lemma poly2346_coeff_im_zero {b c3 c4 c6 : ℂ} (hb : b.im = 0) (hc3 : c3.im = 0)
    (hc4 : c4.im = 0) (hc6 : c6.im = 0) (k : ℕ) : ((poly2346 b c3 c4 c6).coeff k).im = 0 := by
  simp only [poly2346, coeff_add, coeff_C_mul_X_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [hb, hc3, hc4, hc6]
private lemma poly2346_second_deriv_coeffs (b c3 c4 c6 : ℂ) :
    (Polynomial.derivative (poly2346 b c3 c4 c6)).derivative.coeff 0 = 2 * b ∧
      (Polynomial.derivative (poly2346 b c3 c4 c6)).derivative.coeff 1 = 6 * c3 ∧
      (Polynomial.derivative (poly2346 b c3 c4 c6)).derivative.coeff 2 = 12 * c4 := by
  rw [poly2346_second_deriv]
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
private lemma polyZBar_poly2346_F2 (b c3 c4 c6 : ℂ) :
    polyZBar (Polynomial.derivative (poly2346 b c3 c4 c6)).derivative =
      (2 * b) • (1 : SmoothPlane) + (6 * c3) • zBarCoord + (12 * c4) • zBarCoord ^ 2 +
        (30 * c6) • zBarCoord ^ 4 := by
  rw [poly2346_second_deriv]; ext z; simp only [polyZBar_apply, eval_add, eval_mul, eval_C,
    eval_pow, eval_X, SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_pow,
    SmoothPlane.coe_one, zBarCoord_apply]; ring
private lemma polyZBar_poly2346_F3 (b c3 c4 c6 : ℂ) :
    polyZBar (Polynomial.derivative (Polynomial.derivative (poly2346 b c3 c4 c6)).derivative) =
      (6 * c3) • (1 : SmoothPlane) + (24 * c4) • zBarCoord + (120 * c6) • zBarCoord ^ 3 := by
  rw [poly2346_second_deriv]; ext z; simp only [polyZBar_apply, derivative_add, derivative_C,
    zero_add, derivative_mul, zero_mul, derivative_X, mul_one, derivative_X_pow, Nat.cast_ofNat,
    eval_add, eval_mul, eval_C, eval_pow, eval_X, SmoothPlane.coe_add, SmoothPlane.coe_smul,
    SmoothPlane.coe_pow, SmoothPlane.coe_one, zBarCoord_apply]; ring
private lemma ap_sub_am_sq (a : ℂ) : (apOp a - amOp a) ^ 2 = (amOp a - apOp a) ^ 2 := by
  rw [show apOp a - amOp a = -(amOp a - apOp a) by abel, sq, neg_mul_neg, ← sq]
private lemma mulOp_polyZBar_poly2346_second_deriv {a : ℂ} (ha : a ≠ 0) (b c3 c4 c6 : ℂ) :
    mulOp (polyZBar (Polynomial.derivative (poly2346 b c3 c4 c6)).derivative) =
      (2 * b) • (1 : Module.End ℂ SmoothPlane) + (3 * c3 / a) • (amOp a - apOp a) +
        (3 * c4 / a ^ 2) • (apOp a - amOp a) ^ 2 +
        (15 * c6 / (8 * a ^ 4)) • (apOp a - amOp a) ^ 4 := by
  have hpow2 : mulOp (zBarCoord ^ 2) = (1 / (4 * a ^ 2)) • (apOp a - amOp a) ^ 2 := by
    rw [sq, mulOp_mul, mulOp_zBarCoord_eq ha, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← sq, ap_sub_am_sq]; congr 1; field_simp [ha]; ring
  have hpow4 : mulOp (zBarCoord ^ 4) = (1 / (16 * a ^ 4)) • (apOp a - amOp a) ^ 4 := by
    rw [show zBarCoord ^ 4 = zBarCoord ^ 2 * zBarCoord ^ 2 by ring, mulOp_mul, hpow2,
      smul_mul_assoc, mul_smul_comm, smul_smul, show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    congr 1; field_simp [ha]; ring
  rw [polyZBar_poly2346_F2, mulOp_add, mulOp_add, mulOp_add, mulOp_smul, mulOp_smul, mulOp_smul,
    mulOp_smul, mulOp_one, mulOp_zBarCoord_eq ha, hpow2, hpow4]
  ext f z; simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    SmoothPlane.coe_add, SmoothPlane.coe_smul]; field_simp [ha]; ring
private lemma hamiltonianOp_poly2346_j1 {a : ℂ} (ha : a ≠ 0) (b c3 c4 c6 : ℂ) (i : ℕ) :
    hamiltonianOp a (poly2346 b c3 c4 c6) (ladderWord a (poly2346 b c3 c4 c6) i 1) =
      (4 * a * ((i : ℂ) + 2)) • ladderWord a (poly2346 b c3 c4 c6) i 1 +
        (8 * b) • ladderWord a (poly2346 b c3 c4 c6) (i + 1) 0 -
        (12 * c3 / a) • ladderWord a (poly2346 b c3 c4 c6) (i + 2) 0 +
        (12 * c4 / a ^ 2) • ladderWord a (poly2346 b c3 c4 c6) (i + 3) 0 +
        (15 * c6 / (2 * a ^ 4)) • ladderWord a (poly2346 b c3 c4 c6) (i + 5) 0 := by
  set F := poly2346 b c3 c4 c6; have h := apOp_pow_bpOp_pow_zBar_pow ha F i 0
  have hF2 : polyZBar (Polynomial.derivative F).derivative = _ := polyZBar_poly2346_F2 b c3 c4 c6
  have hk0 := h 0; have hk1 := h 1; have hk2 := h 2; have hk4 := h 4
  simp only [pow_zero, one_apply_eq_self, one_mul, pow_one, add_zero, one_smul]
    at hk0 hk1 hk2 hk4
  rw [ladderWord, pow_one, mul_apply_eq_comp, ← mul_apply_eq_comp (hamiltonianOp a F),
    hamiltonianOp_mul_apOp_pow]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    hamiltonianOp_bpOp_psiZero, hF2, add_mul, smul_mul_assoc, one_mul, map_add, map_smul,
    hk0, hk1, hk2, hk4, show (apOp a ^ i) (bpOp a F (psiZero a F)) = ladderWord a F i 1 by
      rw [ladderWord, pow_one, mul_apply_eq_comp]]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha]; ring
private lemma hamiltonianOp_poly2346_j2 {a : ℂ} (ha : a ≠ 0) (b c3 c4 c6 : ℂ) (i : ℕ) :
    hamiltonianOp a (poly2346 b c3 c4 c6) (ladderWord a (poly2346 b c3 c4 c6) i 2) =
      (4 * a * ((i : ℂ) + 3)) • ladderWord a (poly2346 b c3 c4 c6) i 2 +
        (16 * b) • ladderWord a (poly2346 b c3 c4 c6) (i + 1) 1 -
        (24 * c3 / a) • ladderWord a (poly2346 b c3 c4 c6) (i + 2) 1 +
        (24 * c4 / a ^ 2) • ladderWord a (poly2346 b c3 c4 c6) (i + 3) 1 +
        (15 * c6 / a ^ 4) • ladderWord a (poly2346 b c3 c4 c6) (i + 5) 1 -
        (24 * c3) • ladderWord a (poly2346 b c3 c4 c6) (i + 1) 0 +
        (48 * c4 / a) • ladderWord a (poly2346 b c3 c4 c6) (i + 2) 0 +
        (60 * c6 / a ^ 3) • ladderWord a (poly2346 b c3 c4 c6) (i + 4) 0 := by
  set F := poly2346 b c3 c4 c6
  have hF2 : polyZBar (Polynomial.derivative F).derivative = _ := polyZBar_poly2346_F2 b c3 c4 c6
  have hF3 : polyZBar (Polynomial.derivative (Polynomial.derivative F).derivative) = _ :=
    polyZBar_poly2346_F3 b c3 c4 c6
  have h1 := apOp_pow_bpOp_pow_zBar_pow ha F i 1; have h0 := apOp_pow_bpOp_pow_zBar_pow ha F i 0
  have h10 := h1 0; have h11 := h1 1; have h12 := h1 2; have h14 := h1 4
  have h00 := h0 0; have h01 := h0 1; have h03 := h0 3
  simp only [pow_zero, one_apply_eq_self, one_mul, pow_one, add_zero, one_smul]
    at h10 h11 h12 h14 h00 h01 h03
  rw [ladderWord, mul_apply_eq_comp, ← mul_apply_eq_comp (hamiltonianOp a F),
    hamiltonianOp_mul_apOp_pow]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    hamiltonianOp_bpOp_sq_psiZero, hF2, hF3, add_mul, smul_mul_assoc, one_mul, map_sub, map_add,
    map_smul, h10, h11, h12, h14, h00, h01, h03,
    show (apOp a ^ i) ((bpOp a F ^ 2) (psiZero a F)) = ladderWord a F i 2 by
      rw [ladderWord, mul_apply_eq_comp]]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha]; ring
private noncomputable def bpPair2 (c0 c1 c2 : ℂ) (u v : ℕ) : ℂ := match u, v with
  | 0, 0 => 1 | 1, 1 => 2 * c0 | 1, 2 => -2 * c1 | 2, 1 => -2 * c1
  | 2, 2 => 8 * c0 ^ 2 + 4 * c2 | _, _ => 0
private lemma polarBilinear_ladder0_polyZBar {a : ℂ} (ha : 0 < a.re) (F Q : Polynomial ℂ)
    {j m k0 : ℕ} (hj : j ≤ 1) (hm : m ≤ 1) (hjm : m ≤ j) (hk0 : k0 = j - m) :
    polarBilinear (ladderWord a F 0 j) ((bpOp a F ^ m) (polyZBar Q * psiZero a F)) =
      Q.coeff k0 * (-1 / (2 * a)) ^ k0 * (2 * a) ^ k0 * (j.descFactorial k0 : ℂ) *
        polarBilinear ((bpOp a F ^ (j - k0)) (psiZero a F)) ((bpOp a F ^ m) (psiZero a F)) := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha
  let N := max Q.natDegree k0
  rw [polyZBar_mul_psiZero ha_ne F Q N (le_max_left _ _), map_sum, Finset.sum_congr rfl
    (fun k _ ↦ by rw [map_smul, bpOp_pow_ladderWord0]), polarBilinear_sum_right _ ha
    (isPolyGaussian_ladderWord a F 0 j) _ (fun k _ ↦ isPolyGaussian_smul _
    (isPolyGaussian_ladderWord a F k m)), Finset.sum_eq_single k0]
  · rw [polarBilinear_smul_right, ladderWord, ladderWord,
      polarBilinear_apOp_pow_bpOp_pow ha F 0 j k0 m]
    simp only [show k0 ≤ j by omega, Nat.zero_le, and_self, ↓reduceIte, zero_add,
      Nat.descFactorial_zero, Nat.cast_one, mul_one, Nat.sub_zero]; ring
  · intro k _ hk_ne; rw [polarBilinear_smul_right, ladderWord, ladderWord,
      polarBilinear_apOp_pow_bpOp_pow ha F 0 j k m]
    split_ifs with hkj
    · have h10 : polarBilinear (bpOp a F (psiZero a F)) (psiZero a F) = 0 := by
        simpa using polarBilinear_bpOp_pow_psiZero_zero ha F 0
      rcases (show (j = 1 ∧ k = 1 ∧ m = 1) ∨ (j = 1 ∧ k = 0 ∧ m = 0) by omega) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [Nat.sub_self, Nat.sub_zero, pow_zero, one_apply_eq_self, pow_one]
        rw [polarBilinear_symm, h10]; ring
      · simp only [Nat.sub_zero, pow_one, pow_zero, one_apply_eq_self, h10, mul_zero]
    · simp only [mul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega : k0 < N + 1)) h
private lemma polarBilinear_bpOp_pow_le2 {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    {u v : ℕ} (hu : u ≤ 2) (hv : v ≤ 2) :
    polarBilinear ((bpOp a F ^ u) (psiZero a F)) ((bpOp a F ^ v) (psiZero a F)) =
      bpPair2 ((Polynomial.derivative F).derivative.coeff 0)
        ((Polynomial.derivative F).derivative.coeff 1)
        ((Polynomial.derivative F).derivative.coeff 2) u v *
        ((Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) / (2 * a)) := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha
  let F2 := (Polynomial.derivative F).derivative
  let N0 : ℂ := (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) / (2 * a)
  have hpg0 := isPolyGaussian_psiZero a F; have hpg1 := isPolyGaussian_bpOp hpg0
  have h00 : polarBilinear (psiZero a F) (psiZero a F) = N0 := by
    have h := polarBilinear_psiEig_self ha F 1 0
    simp only [psiEig_zero, one_smul, ↓reduceIte, one_pow, mul_one] at h
    rw [h]; dsimp only [N0]; ring
  have hbm1 : bmOp a F (bpOp a F (psiZero a F)) = (-2 : ℂ) • (polyZBar F2 * psiZero a F) := by
    have h := LinearMap.congr_fun (lie_bmOp_bpOp a F) (psiZero a F)
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      mulOp_apply, bmOp_psiZero, map_zero, sub_zero] at h
    exact h
  have hp0 : ∀ Q : Polynomial ℂ, polarBilinear (psiZero a F) (polyZBar Q * psiZero a F) =
      Q.coeff 0 * N0 := fun Q ↦ by
    have h := polarBilinear_ladder0_polyZBar ha F Q (j := 0) (m := 0) (k0 := 0)
      (by omega) (by omega) (by omega) rfl
    simpa [ladderWord, h00] using h
  have hp1 : ∀ Q : Polynomial ℂ, polarBilinear (bpOp a F (psiZero a F))
      (polyZBar Q * psiZero a F) = -(Q.coeff 1) * N0 := fun Q ↦ by
    have h := polarBilinear_ladder0_polyZBar ha F Q (j := 1) (m := 0) (k0 := 1)
      (by omega) (by omega) (by omega) rfl
    simp only [ladderWord, pow_zero, one_mul, mul_one, pow_one, one_apply_eq_self,
      Nat.descFactorial_self, Nat.factorial_one, Nat.cast_one, Nat.sub_self, h00] at h
    rw [h]; field_simp [ha_ne]
  have hone : polarBilinear (bpOp a F (psiZero a F)) (bpOp a F (psiZero a F)) =
      2 * F2.coeff 0 * N0 := by
    rw [polarBilinear_bpOp_left ha hpg0 hpg1, hbm1, polarBilinear_smul_right, hp0]; ring
  have h12 : polarBilinear (bpOp a F (psiZero a F)) ((bpOp a F ^ 2) (psiZero a F)) =
      -2 * F2.coeff 1 * N0 := by
    rw [polarBilinear_symm, sq, mul_apply_eq_comp, polarBilinear_bpOp_left ha hpg1 hpg1, hbm1,
      polarBilinear_smul_right, hp1]; ring
  have htwo : polarBilinear ((bpOp a F ^ 2) (psiZero a F)) ((bpOp a F ^ 2) (psiZero a F)) =
      (8 * F2.coeff 0 ^ 2 + 4 * F2.coeff 2) * N0 := by
    have hp_bp : polarBilinear (bpOp a F (psiZero a F)) (bpOp a F (polyZBar F2 * psiZero a F)) =
        F2.coeff 0 * polarBilinear (bpOp a F (psiZero a F)) (bpOp a F (psiZero a F)) := by
      have h := polarBilinear_ladder0_polyZBar ha F F2 (j := 1) (m := 1) (k0 := 0)
        (by omega) (by omega) (by omega) rfl
      simpa [ladderWord] using h
    have hbm2 : bmOp a F ((bpOp a F ^ 2) (psiZero a F)) = (-4 : ℂ) • bpOp a F (polyZBar F2 *
        psiZero a F) + (2 : ℂ) • (polyZBar (Polynomial.derivative F2) * psiZero a F) := by
      have hl := LinearMap.congr_fun (lie_bmOp_bpOp a F) (bpOp a F (psiZero a F))
      simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        mulOp_apply, hbm1, map_smul] at hl
      have hm := bpOp_mul_polyZBar a F F2 (psiZero a F)
      ext z; simp only [sq, mul_apply_eq_comp]
      have hz := congrArg (fun f : SmoothPlane ↦ f z) hl
      have hmz := congrArg (fun f : SmoothPlane ↦ f z) hm
      simp only [SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul] at hz hmz ⊢
      change (bmOp a F ((bpOp a F) ((bpOp a F) (psiZero a F)))).toFun z =
        -4 * ((bpOp a F) (polyZBar F2 * psiZero a F)).toFun z +
          2 * (polyZBar (Polynomial.derivative F2) * psiZero a F).toFun z
      dsimp only [F2] at hz ⊢
      linear_combination hz + (2 : ℂ) * hmz
    have hpg_pz : ∀ Q : Polynomial ℂ, IsPolyGaussian a F (polyZBar Q * psiZero a F) := fun Q ↦ by
      rw [polyZBar_mul_psiZero ha_ne F Q Q.natDegree le_rfl]; exact isPolyGaussian_sum _ a F _
        fun k _ ↦ isPolyGaussian_smul _ (isPolyGaussian_ladderWord a F k 0)
    have hd2 : (Polynomial.derivative F2).coeff 1 = 2 * F2.coeff 2 := by
      rw [Polynomial.coeff_derivative]; push_cast; ring
    conv_lhs => arg 1; rw [sq, mul_apply_eq_comp]
    rw [polarBilinear_bpOp_left ha hpg1 (isPolyGaussian_bpOp_pow 2 hpg0), hbm2,
      polarBilinear_add_right ha hpg1 (isPolyGaussian_smul _ (isPolyGaussian_bpOp (hpg_pz F2)))
        (isPolyGaussian_smul _ (hpg_pz (Polynomial.derivative F2))),
      polarBilinear_smul_right, polarBilinear_smul_right, hp_bp, hp1, hone, hd2]; ring
  rcases u with _ | _ | _ | u <;> rcases v with _ | _ | _ | v <;> try omega
  · rw [pow_zero, one_apply_eq_self, h00]; dsimp only [bpPair2, N0]; field_simp [ha_ne]
  · rw [polarBilinear_symm]; simpa [bpPair2] using polarBilinear_bpOp_pow_psiZero_zero ha F 0
  · rw [polarBilinear_symm]; simpa [bpPair2] using polarBilinear_bpOp_pow_psiZero_zero ha F 1
  · simpa [bpPair2] using polarBilinear_bpOp_pow_psiZero_zero ha F 0
  · rw [pow_one, hone]; dsimp only [bpPair2, F2, N0]; field_simp [ha_ne]
  · rw [pow_one, h12]; dsimp only [bpPair2, F2, N0]; field_simp [ha_ne]
  · simpa [bpPair2] using polarBilinear_bpOp_pow_psiZero_zero ha F 1
  · rw [polarBilinear_symm, pow_one, h12]; dsimp only [bpPair2, F2, N0]; field_simp [ha_ne]
  · rw [htwo]; dsimp only [bpPair2, F2, N0]; field_simp [ha_ne]
private lemma polarBilinear_poly2346_bpOp {a : ℂ} (ha : 0 < a.re) (b c3 c4 c6 : ℂ) (u v : ℕ)
    (hu : u ≤ 2 := by omega) (hv : v ≤ 2 := by omega) :
    polarBilinear ((bpOp a (poly2346 b c3 c4 c6) ^ u) (psiZero a (poly2346 b c3 c4 c6)))
      ((bpOp a (poly2346 b c3 c4 c6) ^ v) (psiZero a (poly2346 b c3 c4 c6))) =
      bpPair2 (2 * b) (6 * c3) (12 * c4) u v * ((Real.pi : ℂ) / (2 * a)) := by
  have ⟨hc0, hc1, hc2⟩ := poly2346_second_deriv_coeffs b c3 c4 c6
  simpa [hc0, hc1, hc2, poly2346_eval_zero] using
    polarBilinear_bpOp_pow_le2 ha (poly2346 b c3 c4 c6) hu hv

/-! ### Word-list evaluation, pairing, and Jordan-chain biorthogonality -/

private noncomputable def evalWords (a : ℂ) (F : Polynomial ℂ) : List (ℂ × ℕ × ℕ) → SmoothPlane
  | [] => 0 | (c, i, j) :: xs => c • ladderWord a F i j + evalWords a F xs
private lemma isPolyGaussian_evalWords (a : ℂ) (F : Polynomial ℂ) (xs : List (ℂ × ℕ × ℕ)) :
    IsPolyGaussian a F (evalWords a F xs) := by
  induction xs with | nil => exact isPolyGaussian_zero a F | cons x xs ih =>
    rcases x with ⟨c, i, j⟩
    exact isPolyGaussian_add (isPolyGaussian_smul c (isPolyGaussian_ladderWord a F i j)) ih
private noncomputable def pairWordVal (a c0 c1 c2 : ℂ) (i j i' j' : ℕ) : ℂ :=
  if i' ≤ j ∧ i ≤ j' then (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) *
    (j'.descFactorial i : ℂ) * bpPair2 c0 c1 c2 (j - i') (j' - i) else 0
private noncomputable def pairWordList (a c0 c1 c2 c : ℂ) (i j : ℕ) : List (ℂ × ℕ × ℕ) → ℂ
  | [] => 0 | (d, i', j') :: ys =>
    c * d * pairWordVal a c0 c1 c2 i j i' j' + pairWordList a c0 c1 c2 c i j ys
private noncomputable def pairWordsList (a c0 c1 c2 : ℂ) :
    List (ℂ × ℕ × ℕ) → List (ℂ × ℕ × ℕ) → ℂ
  | [], _ => 0
  | (c, i, j) :: xs, ys => pairWordList a c0 c1 c2 c i j ys + pairWordsList a c0 c1 c2 xs ys
private lemma polarBilinear_evalWords {a c0 c1 c2 : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    (h0 : (Polynomial.derivative F).derivative.coeff 0 = c0)
    (h1 : (Polynomial.derivative F).derivative.coeff 1 = c1)
    (h2 : (Polynomial.derivative F).derivative.coeff 2 = c2)
    (xs ys : List (ℂ × ℕ × ℕ)) (hxs : ∀ x ∈ xs, x.2.2 ≤ 2) (hys : ∀ y ∈ ys, y.2.2 ≤ 2) :
    polarBilinear (evalWords a F xs) (evalWords a F ys) = pairWordsList a c0 c1 c2 xs ys *
      ((Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) / (2 * a)) := by
  have hpair : ∀ {i j i' j' : ℕ}, j ≤ 2 → j' ≤ 2 →
      polarBilinear (ladderWord a F i j) (ladderWord a F i' j') = pairWordVal a c0 c1 c2 i j i' j'
        * ((Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) / (2 * a)) := fun hj hj' ↦ by
    rw [ladderWord, ladderWord, polarBilinear_apOp_pow_bpOp_pow ha F _ _ _ _, pairWordVal]
    split_ifs <;> [rw [polarBilinear_bpOp_pow_le2 ha F (by omega) (by omega), h0, h1, h2]; simp]
    ring
  have hsingle : ∀ (c : ℂ) (i j : ℕ), j ≤ 2 →
      polarBilinear (c • ladderWord a F i j) (evalWords a F ys) = pairWordList a c0 c1 c2 c i j ys
        * ((Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) / (2 * a)) := fun c i j hj ↦ by
    induction ys with | nil => simp [evalWords, pairWordList] | cons y ys ih =>
      rcases y with ⟨d, i', j'⟩
      rw [evalWords, pairWordList, polarBilinear_add_right ha (isPolyGaussian_smul c
          (isPolyGaussian_ladderWord a F i j)) (isPolyGaussian_smul d (isPolyGaussian_ladderWord
          a F i' j')) (isPolyGaussian_evalWords a F ys), polarBilinear_smul_left,
        polarBilinear_smul_right, hpair hj (hys _ List.mem_cons_self),
        ih (fun z hz ↦ hys z (List.mem_cons_of_mem _ hz))]; ring
  induction xs with | nil => simp [evalWords, pairWordsList] | cons x xs ih =>
    rcases x with ⟨c, i, j⟩
    rw [evalWords, pairWordsList, polarBilinear_add_left ha (isPolyGaussian_smul c
        (isPolyGaussian_ladderWord a F i j)) (isPolyGaussian_evalWords a F xs)
        (isPolyGaussian_evalWords a F ys), hsingle c i j (hxs _ List.mem_cons_self),
      ih (fun z hz ↦ hxs z (List.mem_cons_of_mem _ hz))]; ring
private lemma pairWordsList_eq_zero_of (a c0 c1 c2 : ℂ) (xs ys : List (ℂ × ℕ × ℕ))
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, ¬ (y.2.1 ≤ x.2.2 ∧ x.2.1 ≤ y.2.2)) :
    pairWordsList a c0 c1 c2 xs ys = 0 := by
  induction xs with | nil => simp [pairWordsList] | cons x xs ih =>
    rcases x with ⟨c, i, j⟩
    have hrow : ∀ zs : List (ℂ × ℕ × ℕ),
        (∀ y ∈ zs, ¬ (y.2.1 ≤ j ∧ i ≤ y.2.2)) → pairWordList a c0 c1 c2 c i j zs = 0 := by
      intro zs hzs; induction zs with | nil => simp [pairWordList] | cons y zs ihz =>
        rcases y with ⟨d, i', j'⟩
        simp [pairWordList, pairWordVal, ite_eq_right_iff.mpr fun h ↦
          absurd h (hzs _ List.mem_cons_self), ihz (fun z hz ↦ hzs z (List.mem_cons_of_mem _ hz))]
    simp [pairWordsList, hrow ys (fun y hy ↦ hdisj _ List.mem_cons_self y hy),
      ih (fun z hz ↦ hdisj z (List.mem_cons_of_mem _ hz))]
private lemma polarBilinear_split_evalWords {a c0 c1 c2 : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    (h0 : (Polynomial.derivative F).derivative.coeff 0 = c0)
    (h1 : (Polynomial.derivative F).derivative.coeff 1 = c1)
    (h2 : (Polynomial.derivative F).derivative.coeff 2 = c2) (hF0 : F.eval 0 = 0)
    {x y : SmoothPlane} {s₁ s₂ : ℂ} (lo₁ hi₁ lo₂ hi₂ : List (ℂ × ℕ × ℕ))
    (hx : x = s₁ • (evalWords a F lo₁ + evalWords a F hi₁))
    (hy : y = s₂ • (evalWords a F lo₂ + evalWords a F hi₂))
    (hlo₁ : ∀ t ∈ lo₁, t.2.2 ≤ 2) (hhi₁ : ∀ t ∈ hi₁, t.2.2 ≤ 2 ∧ 3 ≤ t.2.1)
    (hlo₂ : ∀ t ∈ lo₂, t.2.2 ≤ 2) (hhi₂ : ∀ t ∈ hi₂, t.2.2 ≤ 2 ∧ 3 ≤ t.2.1) :
    polarBilinear x y = s₁ * s₂ *
      (pairWordsList a c0 c1 c2 lo₁ lo₂ * ((Real.pi : ℂ) / (2 * a))) := by
  have hL := fun L ↦ isPolyGaussian_evalWords a F L
  have hz : ∀ u v, (∀ t ∈ u, t.2.2 ≤ 2) → (∀ t ∈ v, t.2.2 ≤ 2) →
      (∀ p ∈ u, ∀ q ∈ v, ¬ (q.2.1 ≤ p.2.2 ∧ p.2.1 ≤ q.2.2)) →
      polarBilinear (evalWords a F u) (evalWords a F v) = 0 := fun u v hu hv hd ↦ by
    rw [polarBilinear_evalWords ha h0 h1 h2 u v hu hv,
      pairWordsList_eq_zero_of a c0 c1 c2 u v hd, zero_mul]
  rw [hx, hy, polarBilinear_smul_left, polarBilinear_smul_right,
    polarBilinear_add_left ha (hL lo₁) (hL hi₁) (isPolyGaussian_add (hL lo₂) (hL hi₂)),
    polarBilinear_add_right ha (hL lo₁) (hL lo₂) (hL hi₂),
    polarBilinear_add_right ha (hL hi₁) (hL lo₂) (hL hi₂),
    polarBilinear_evalWords ha h0 h1 h2 lo₁ lo₂ hlo₁ hlo₂,
    hz lo₁ hi₂ hlo₁ (fun t ht ↦ (hhi₂ t ht).1) (fun t ht u hu _ ↦ by
      have := hlo₁ t ht; have := (hhi₂ u hu).2; omega),
    hz hi₁ lo₂ (fun t ht ↦ (hhi₁ t ht).1) hlo₂ (fun t ht u hu _ ↦ by
      have := (hhi₁ t ht).2; have := hlo₂ u hu; omega),
    hz hi₁ hi₂ (fun t ht ↦ (hhi₁ t ht).1) (fun t ht ↦ (hhi₂ t ht).1) (fun t ht u hu _ ↦ by
      have := (hhi₁ t ht).2; have := (hhi₂ u hu).1; omega), hF0]
  simp only [mul_zero, Complex.exp_zero, mul_one, add_zero]; ring
private lemma jordanChain_biorthog_12 {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    (st : ℕ → ℕ → SmoothPlane) (hpg : ∀ n m, IsPolyGaussian a F (st n m))
    (h10_self : polarBilinear (st 1 0) (st 1 0) = 0)
    (h20_self : polarBilinear (st 2 0) (st 2 0) = 0)
    (h1_0 : hamiltonianOp a F (st 1 0) = energyLevel a 1 • st 1 0)
    (h1_1 : (hamiltonianOp a F - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane)) (st 1 1) =
      st 1 0) (h2_0 : hamiltonianOp a F (st 2 0) = energyLevel a 2 • st 2 0)
    (h2_1 : (hamiltonianOp a F - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane)) (st 2 1) =
      st 2 0) (h2_2 : (hamiltonianOp a F - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane))
      (st 2 2) = st 2 1) (p1011 : polarBilinear (st 1 0) (st 1 1) = 1)
    (p1111 : polarBilinear (st 1 1) (st 1 1) = 0) (p2022 : polarBilinear (st 2 0) (st 2 2) = 1)
    (p2122 : polarBilinear (st 2 1) (st 2 2) = 0) (p2222 : polarBilinear (st 2 2) (st 2 2) = 0)
    {n n' m m' : ℕ} (hn : n = 1 ∨ n = 2) (hn' : n' = 1 ∨ n' = 2) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarBilinear (st n m) (st n' m') = if n = n' ∧ m = n - m' then 1 else 0 := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha
  have h1s : ∀ k < 1, (hamiltonianOp a F - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane))
      (st 1 (k + 1)) = st 1 k := fun k hk ↦ by rcases k with _ | k <;> [exact h1_1; omega]
  have h2s : ∀ k < 2, (hamiltonianOp a F - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane))
      (st 2 (k + 1)) = st 2 k := fun k hk ↦ by
        rcases k with _ | _ | k <;> [exact h2_1; exact h2_2; omega]
  have h12 : energyLevel a 1 ≠ energyLevel a 2 := by
    simp only [energyLevel_def]; intro h; exact ha_ne (by linear_combination -h / 4)
  rcases hn with rfl | rfl <;> rcases hn' with rfl | rfl
  · rcases m with _ | _ | m <;> rcases m' with _ | _ | m' <;> first
      | omega | simpa using h10_self | simpa using p1011
      | (rw [polarBilinear_symm]; simpa using p1011) | simpa using p1111
  · simpa using polarBilinear_jordanChain_eq_zero_of_ne ha h12 (st 1) (st 2)
      (fun k _ ↦ hpg 1 k) (fun k _ ↦ hpg 2 k) h1_0 h1s h2_0 h2s m m' hm hm'
  · rw [polarBilinear_symm]; simpa using polarBilinear_jordanChain_eq_zero_of_ne ha h12 (st 1)
      (st 2) (fun k _ ↦ hpg 1 k) (fun k _ ↦ hpg 2 k) h1_0 h1s h2_0 h2s m' m hm' hm
  · have h01 : polarBilinear (st 2 0) (st 2 1) = 0 := by
      rw [← h2_2]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
      rw [polarBilinear_sub_right ha (hpg 2 0) (isPolyGaussian_hamiltonianOp (hpg 2 2))
          (isPolyGaussian_smul _ (hpg 2 2)), ← polarBilinear_hamiltonianOp_left ha
          (hpg 2 0) (hpg 2 2), h2_0, polarBilinear_smul_left, polarBilinear_smul_right, sub_self]
    have h11 : polarBilinear (st 2 1) (st 2 1) = 1 := by
      simpa [p2022] using (polarBilinear_jordanChain_shift ha (energyLevel a 2) (st 2) (st 2)
        (fun k _ ↦ hpg 2 k) (fun k _ ↦ hpg 2 k) h2s h2s (m := 0) (m' := 2) (r := 1)
        (by omega) (by omega) (by omega)).symm
    rcases m with _ | _ | _ | m <;> rcases m' with _ | _ | _ | m' <;> first
      | omega | simpa using h20_self | simpa using h01 | simpa using p2022
      | (rw [polarBilinear_symm]; simpa using h01) | simpa using h11 | simpa using p2122
      | (rw [polarBilinear_symm]; simpa using p2022)
      | (rw [polarBilinear_symm]; simpa using p2122) | simpa using p2222

/-! ### Unified `poly2346` Jordan-chain and biorthogonality engine -/

private noncomputable def polyList11Low (a b c3 : ℂ) : List (ℂ × ℕ × ℕ) :=
  [(b / a, 1, 0), (-1, 0, 1), (-(3 * c3 / a ^ 2), 2, 0)]
private noncomputable def polyList11High (a c4 c6 : ℂ) : List (ℂ × ℕ × ℕ) :=
  [(3 * c4 / (2 * a ^ 3), 3, 0), (15 * c6 / (32 * a ^ 5), 5, 0)]
private noncomputable def polyList21Low (a b c4 : ℂ) : List (ℂ × ℕ × ℕ) :=
  [((6 * c4 - 4 * b ^ 2) / (4 * a * b), 2, 0), (1, 1, 1)]
private noncomputable def polyList21High (a c3 c4 c6 : ℂ) : List (ℂ × ℕ × ℕ) :=
  [(3 * c3 / a ^ 2, 3, 0), (-(3 * c4 / (2 * a ^ 3)), 4, 0), (-(15 * c6 / (32 * a ^ 5)), 6, 0)]
private noncomputable def polyList22Low (a b c3 c4 : ℂ) : List (ℂ × ℕ × ℕ) :=
  [(-(3 * c3 / (8 * a * b)), 1, 0),
   (-((6 * c4 - 4 * b ^ 2) * (6 * c4 + 4 * b ^ 2) / (256 * a ^ 2 * b ^ 3)), 2, 0),
   (-((6 * c4 + 4 * b ^ 2) / (32 * a * b ^ 2)), 1, 1), (1 / (16 * b), 0, 2),
   (3 * c3 / (8 * a ^ 2 * b), 2, 1)]
private noncomputable def polyList22High (a b c3 c4 c6 : ℂ) : List (ℂ × ℕ × ℕ) :=
  [(-(3 * c3 * (6 * c4 + 4 * b ^ 2) / (32 * a ^ 3 * b ^ 2)), 3, 0),
   ((6 * c4 * (6 * c4 + 4 * b ^ 2) + 72 * b * c3 ^ 2 - 60 * b * c6) /
     (128 * a ^ 4 * b ^ 2), 4, 0),
   (-(6 * c4 / (32 * a ^ 3 * b)), 3, 1), (-(9 * c4 * c3 / (16 * a ^ 5 * b)), 5, 0),
   ((144 * b * c4 ^ 2 + 15 * c6 * (6 * c4 + 4 * b ^ 2)) / (1024 * a ^ 6 * b ^ 2), 6, 0),
   (-(15 * c6 / (256 * a ^ 5 * b)), 5, 1), (90 * c4 * c6 / (1024 * a ^ 8 * b), 8, 0),
   (225 * c6 ^ 2 / (16384 * a ^ 10 * b), 10, 0)]
private noncomputable def polyPsi11 (a b c3 c4 c6 c1 : ℂ) : SmoothPlane :=
  (c1 / (16 * a * b)) • (evalWords a (poly2346 b c3 c4 c6) (polyList11Low a b c3) +
    evalWords a (poly2346 b c3 c4 c6) (polyList11High a c4 c6))
private noncomputable def polyPsi21 (a b c3 c4 c6 c2 : ℂ) : SmoothPlane :=
  (c2 / (32 * a ^ 2 * b)) • (evalWords a (poly2346 b c3 c4 c6) (polyList21Low a b c4) +
    evalWords a (poly2346 b c3 c4 c6) (polyList21High a c3 c4 c6))
private noncomputable def polyPsi22 (a b c3 c4 c6 c2 : ℂ) : SmoothPlane :=
  (c2 / (32 * a ^ 2 * b)) • (evalWords a (poly2346 b c3 c4 c6) (polyList22Low a b c3 c4) +
    evalWords a (poly2346 b c3 c4 c6) (polyList22High a b c3 c4 c6))
private lemma isPolyGaussian_smul_evalWords (a : ℂ) (F : Polynomial ℂ) (s : ℂ)
    (xs ys : List (ℂ × ℕ × ℕ)) :
    IsPolyGaussian a F (s • (evalWords a F xs + evalWords a F ys)) :=
  isPolyGaussian_smul _ (isPolyGaussian_add
    (isPolyGaussian_evalWords _ _ _) (isPolyGaussian_evalWords _ _ _))
private lemma psiEig_one_eq_ladder {a : ℂ} (ha : a ≠ 0) (F : Polynomial ℂ) (c1 : ℂ) :
    psiEig a F c1 1 = (-c1 / (2 * a)) • ladderWord a F 1 0 := by
  rw [ladderWord, pow_zero, mul_one, apOp_pow_psiZero, pow_one, smul_smul]; ext z
  simp only [psiEig_apply, pow_one, SmoothPlane.coe_smul, SmoothPlane.coe_mul, zBarCoord_apply]
  field_simp [ha]
private lemma psiEig_two_eq_ladder {a : ℂ} (ha : a ≠ 0) (F : Polynomial ℂ) (c2 : ℂ) :
    psiEig a F c2 2 = (c2 / (4 * a ^ 2)) • ladderWord a F 2 0 := by
  rw [ladderWord, pow_zero, mul_one, apOp_pow_psiZero, smul_smul]; ext z
  simp only [psiEig_apply, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow,
    zBarCoord_apply]; field_simp [ha]; ring
private lemma jordan_polyPsi11 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c3 c4 c6 c1 : ℂ) :
    (hamiltonianOp a (poly2346 b c3 c4 c6) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane))
        (polyPsi11 a b c3 c4 c6 c1) = psiEig a (poly2346 b c3 c4 c6) c1 1 := by
  rw [psiEig_one_eq_ladder ha]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, polyPsi11,
    polyList11Low, polyList11High, evalWords, map_add, map_smul, add_zero,
    hamiltonianOp_ladderWord_zero, hamiltonianOp_poly2346_j1 ha, energyLevel_def]
  ext z; simp only [SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]
  field_simp [ha, hb]; ring
private lemma jordan_polyPsi21 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c3 c4 c6 c2 : ℂ) :
    (hamiltonianOp a (poly2346 b c3 c4 c6) - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane))
        (polyPsi21 a b c3 c4 c6 c2) = psiEig a (poly2346 b c3 c4 c6) c2 2 := by
  rw [psiEig_two_eq_ladder ha]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, polyPsi21,
    polyList21Low, polyList21High, evalWords, map_add, map_smul, add_zero,
    hamiltonianOp_ladderWord_zero, hamiltonianOp_poly2346_j1 ha, energyLevel_def]
  ext z; simp only [SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]
  field_simp [ha, hb]; ring
private lemma jordan_polyPsi22 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c3 c4 c6 c2 : ℂ)
    (h36 : c3 = 0 ∨ c6 = 0) :
    (hamiltonianOp a (poly2346 b c3 c4 c6) - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane))
        (polyPsi22 a b c3 c4 c6 c2) = polyPsi21 a b c3 c4 c6 c2 := by
  rcases h36 with rfl | rfl <;> (
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, polyPsi22,
      polyList22Low, polyList22High, polyPsi21, polyList21Low, polyList21High, evalWords, map_add,
      map_smul, add_zero, hamiltonianOp_ladderWord_zero, hamiltonianOp_poly2346_j1 ha,
      hamiltonianOp_poly2346_j2 ha, energyLevel_def]
    ext z; simp only [SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]
    field_simp [ha, hb]; ring)
private noncomputable def polyState (a b c3 c4 c6 c1 c2 : ℂ) (n m : ℕ) : SmoothPlane :=
  match n, m with
  | 1, 0 => psiEig a (poly2346 b c3 c4 c6) c1 1 | 1, 1 => polyPsi11 a b c3 c4 c6 c1
  | 2, 0 => psiEig a (poly2346 b c3 c4 c6) c2 2 | 2, 1 => polyPsi21 a b c3 c4 c6 c2
  | 2, 2 => polyPsi22 a b c3 c4 c6 c2 | _, _ => 0
private lemma polarBilinear_polyState_biorthog {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (c3 c4 c6 c1 c2 : ℂ) (h36 : c3 = 0 ∨ c6 = 0)
    (hc1 : c1 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = 16 * a * b)
    (hc2 : c2 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 2)
    {n n' m m' : ℕ} (hn : n = 1 ∨ n = 2) (hn' : n' = 1 ∨ n' = 2) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarBilinear (polyState a b c3 c4 c6 c1 c2 n m)
        (polyState a b c3 c4 c6 c1 c2 n' m') = if n = n' ∧ m = n - m' then 1 else 0 := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha
  let F := poly2346 b c3 c4 c6
  have ⟨hc0, hc1d, hc2d⟩ := poly2346_second_deriv_coeffs b c3 c4 c6
  have hF0 := poly2346_eval_zero b c3 c4 c6
  have hpg : ∀ n m, IsPolyGaussian a F (polyState a b c3 c4 c6 c1 c2 n m) := fun k l ↦ by
    rcases k with _ | _ | _ | k <;> rcases l with _ | _ | _ | l <;> first
      | exact isPolyGaussian_psiEig a F _ _ | exact isPolyGaussian_zero a F
      | exact isPolyGaussian_smul_evalWords _ _ _ _ _
  have hzero : ∀ (s₁ s₂ : ℂ) (lo₁ hi₁ lo₂ hi₂ : List (ℂ × ℕ × ℕ)),
      (∀ t ∈ lo₁, t.2.2 ≤ 2) → (∀ t ∈ hi₁, t.2.2 ≤ 2 ∧ 3 ≤ t.2.1) →
      (∀ t ∈ lo₂, t.2.2 ≤ 2) → (∀ t ∈ hi₂, t.2.2 ≤ 2 ∧ 3 ≤ t.2.1) →
      pairWordsList a (2 * b) (6 * c3) (12 * c4) lo₁ lo₂ = 0 →
      polarBilinear (s₁ • (evalWords a F lo₁ + evalWords a F hi₁))
        (s₂ • (evalWords a F lo₂ + evalWords a F hi₂)) = 0 := fun s₁ s₂ lo₁ hi₁ lo₂ hi₂
      h1 h2 h3 h4 hp ↦ by
    rw [polarBilinear_split_evalWords ha hc0 hc1d hc2d hF0 lo₁ hi₁ lo₂ hi₂ rfl rfl h1 h2 h3 h4,
      hp, zero_mul, mul_zero]
  have p1011 : polarBilinear (polyState a b c3 c4 c6 c1 c2 1 0)
      (polyState a b c3 c4 c6 c1 c2 1 1) = 1 := by
    simp only [polyState, polyPsi11]
    rw [polarBilinear_split_evalWords ha hc0 hc1d hc2d hF0 (s₁ := -c1 / (2 * a))
      (s₂ := c1 / (16 * a * b)) [(1, 1, 0)] [] (polyList11Low a b c3) (polyList11High a c4 c6)
      (by rw [psiEig_one_eq_ladder ha_ne]; simp [evalWords]) rfl (by simp) (by simp)
      (by simp [polyList11Low]) (by simp [polyList11High])]
    simp only [polyList11Low, pairWordsList, pairWordList, pairWordVal, bpPair2]
    norm_num [Nat.descFactorial_zero, Nat.descFactorial_self]
    rw [show -((-c1 / (2 * a)) * (c1 / (16 * a * b)) * (2 * a * ((Real.pi : ℂ) / (2 * a)))) =
        c1 ^ 2 * ((Real.pi : ℂ) / (2 * a)) / (16 * a * b) by field_simp [ha_ne, hb], hc1]
    field_simp [ha_ne, hb]
  have p1111 : polarBilinear (polyState a b c3 c4 c6 c1 c2 1 1)
      (polyState a b c3 c4 c6 c1 c2 1 1) = 0 := by
    simp only [polyState, polyPsi11]
    refine hzero _ _ _ _ _ _ (by simp [polyList11Low]) (by simp [polyList11High])
      (by simp [polyList11Low]) (by simp [polyList11High]) ?_
    simp only [polyList11Low, pairWordsList, pairWordList, pairWordVal, bpPair2]
    norm_num [Nat.descFactorial_zero, Nat.descFactorial_self]; field_simp [ha_ne]; ring
  have p2022 : polarBilinear (polyState a b c3 c4 c6 c1 c2 2 0)
      (polyState a b c3 c4 c6 c1 c2 2 2) = 1 := by
    simp only [polyState, polyPsi22]
    rw [polarBilinear_split_evalWords ha hc0 hc1d hc2d hF0 (s₁ := c2 / (4 * a ^ 2))
      (s₂ := c2 / (32 * a ^ 2 * b)) [(1, 2, 0)] [] (polyList22Low a b c3 c4)
      (polyList22High a b c3 c4 c6) (by rw [psiEig_two_eq_ladder ha_ne]; simp [evalWords])
      rfl (by simp) (by simp) (by simp [polyList22Low]) (by simp [polyList22High])]
    simp only [polyList22Low, pairWordsList, pairWordList, pairWordVal, bpPair2]
    norm_num [Nat.descFactorial_zero, Nat.descFactorial_self]
    rw [show (c2 / (4 * a ^ 2)) * (c2 / (32 * a ^ 2 * b)) * (b⁻¹ * (1 / 16) * ((2 * a) ^ 2 * 2) *
        ((Real.pi : ℂ) / (2 * a))) = c2 ^ 2 * ((Real.pi : ℂ) / (2 * a)) / (16 * a * b) ^ 2 by
        field_simp [ha_ne, hb]; ring, hc2]
    field_simp [ha_ne, hb]
  have p2122 : polarBilinear (polyState a b c3 c4 c6 c1 c2 2 1)
      (polyState a b c3 c4 c6 c1 c2 2 2) = 0 := by
    simp only [polyState, polyPsi21, polyPsi22]
    refine hzero _ _ _ _ _ _ (by simp [polyList21Low]) (by simp [polyList21High])
      (by simp [polyList22Low]) (by simp [polyList22High]) ?_
    simp only [polyList21Low, polyList22Low, pairWordsList, pairWordList, pairWordVal, bpPair2]
    norm_num [Nat.descFactorial_zero, Nat.descFactorial_one, Nat.descFactorial_self]
    field_simp [ha_ne, hb]; ring
  have p2222 : polarBilinear (polyState a b c3 c4 c6 c1 c2 2 2)
      (polyState a b c3 c4 c6 c1 c2 2 2) = 0 := by
    simp only [polyState, polyPsi22]
    refine hzero _ _ _ _ _ _ (by simp [polyList22Low]) (by simp [polyList22High])
      (by simp [polyList22Low]) (by simp [polyList22High]) ?_
    simp only [polyList22Low, pairWordsList, pairWordList, pairWordVal, bpPair2]
    norm_num [Nat.descFactorial_zero, Nat.descFactorial_one, Nat.descFactorial_self]
    field_simp [ha_ne, hb]; ring
  exact jordanChain_biorthog_12 ha F (polyState a b c3 c4 c6 c1 c2) hpg
    (polarBilinear_psiEig_self ha F c1 1) (polarBilinear_psiEig_self ha F c2 2)
    (hamiltonianOp_psiEig a F c1 1) (jordan_polyPsi11 ha_ne hb c3 c4 c6 c1)
    (hamiltonianOp_psiEig a F c2 2) (jordan_polyPsi21 ha_ne hb c3 c4 c6 c2)
    (jordan_polyPsi22 ha_ne hb c3 c4 c6 c2 h36) p1011 p1111 p2022 p2122 p2222 hn hn' hm hm'

/-! ### Part 1: Quartic anharmonic oscillator with a cubic term -/

/-- Potential `F(\bar z) = b \bar z² + (2ε/3) \bar z³ + (ω/2) \bar z⁴` for `cubicF`. -/
noncomputable def cubicF (b ε ω : ℂ) : Polynomial ℂ :=
  C b * X ^ 2 + C (2 * ε / 3) * X ^ 3 + C (ω / 2) * X ^ 4
lemma cubicF_def (b ε ω : ℂ) :
    cubicF b ε ω = C b * X ^ 2 + C (2 * ε / 3) * X ^ 3 + C (ω / 2) * X ^ 4 := by rfl
private lemma cubicF_eq_poly2346 (b ε ω : ℂ) :
    cubicF b ε ω = poly2346 b (2 * ε / 3) (ω / 2) 0 := by simp [cubicF, poly2346]
lemma cubicF_eval (b ε ω z : ℂ) :
    (cubicF b ε ω).eval z = b * z ^ 2 + 2 * ε / 3 * z ^ 3 + ω / 2 * z ^ 4 := by simp [cubicF]
@[simp] lemma cubicF_eval_zero (b ε ω : ℂ) : (cubicF b ε ω).eval 0 = 0 := by simp [cubicF_eval]
/-- First derivative `F'(\bar z) = 2b \bar z + 2ε \bar z² + 2ω \bar z³` of `cubicF`. -/
theorem cubicF_derivative (b ε ω : ℂ) : Polynomial.derivative (cubicF b ε ω) =
    C (2 * b) * X + C (2 * ε) * X ^ 2 + C (2 * ω) * X ^ 3 := by
  rw [cubicF_eq_poly2346, poly2346_deriv, show (3 : ℂ) * (2 * ε / 3) = 2 * ε by ring,
    show (4 : ℂ) * (ω / 2) = 2 * ω by ring]; simp
/-- Second derivative `F''(\bar z) = 2b + 4ε \bar z + 6ω \bar z²` of `cubicF`. -/
theorem cubicF_second_derivative (b ε ω : ℂ) :
    Polynomial.derivative (Polynomial.derivative (cubicF b ε ω)) =
      C (2 * b) + C (4 * ε) * X + C (6 * ω) * X ^ 2 := by
  rw [cubicF_eq_poly2346, poly2346_second_deriv, show (6 : ℂ) * (2 * ε / 3) = 4 * ε by ring,
    show (12 : ℂ) * (ω / 2) = 6 * ω by ring]; simp
lemma cubicF_coeff_im_zero {b ε ω : ℂ} (hb : b.im = 0) (hε : ε.im = 0) (hω : ω.im = 0) (k : ℕ) :
    ((cubicF b ε ω).coeff k).im = 0 := by
  rw [cubicF_eq_poly2346]; exact poly2346_coeff_im_zero hb (by simp [hε]) (by simp [hω]) (by simp) k
/-- Ground-state wavefunction `\Psi_0(z, \bar z)` for `cubicF`. -/
theorem psiZero_cubic_apply (a b ε ω z : ℂ) : psiZero a (cubicF b ε ω) z =
    Complex.exp (-(a * (z * conj z)) - b * conj z ^ 2 - 2 * ε / 3 * conj z ^ 3 -
      ω / 2 * conj z ^ 4) := by rw [psiZero_apply, cubicF_eval]; congr 1; ring
/-- Action of the cubic-quartic Hamiltonian `H` on `SmoothPlane`. -/
theorem hamiltonianOp_cubic_apply (a b ε ω : ℂ) (f : SmoothPlane) :
    hamiltonianOp a (cubicF b ε ω) f = (-4 : ℂ) • dz (dzBar f) +
      ((4 * a ^ 2) • (zCoord * zBarCoord) + (8 * a * b) • zBarCoord ^ 2 +
        (8 * a * ε) • zBarCoord ^ 3 + (8 * a * ω) • zBarCoord ^ 4) * f := by
  rw [hamiltonianOp_apply, cubicF_derivative]; ext z
  simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow,
    polyZBar_apply, eval_add, eval_mul, eval_C, eval_pow, eval_X, zCoord_apply, zBarCoord_apply]
  ring
/-- Action of the raising operator `B⁺` for `cubicF`. -/
theorem bpOp_cubic_apply (a b ε ω : ℂ) (f : SmoothPlane) :
    bpOp a (cubicF b ε ω) f = dzBar f - a • (zCoord * f) - ((2 : ℂ) • zBarCoord *
        (algebraMap ℂ SmoothPlane b + ε • zBarCoord + ω • zBarCoord ^ 2)) * f := by
  rw [bpOp_apply, cubicF_derivative]; ext z; simp [polyZBar_apply]; ring
/-- Action of the lowering operator `B⁻` for `cubicF`. -/
theorem bmOp_cubic_apply (a b ε ω : ℂ) (f : SmoothPlane) :
    bmOp a (cubicF b ε ω) f = dzBar f + a • (zCoord * f) + ((2 : ℂ) • zBarCoord *
        (algebraMap ℂ SmoothPlane b + ε • zBarCoord + ω • zBarCoord ^ 2)) * f := by
  rw [bmOp_apply, cubicF_derivative]; ext z; simp [polyZBar_apply]; ring
/-- Commutator `[H, B⁺]` in the cubic-quartic oscillator. -/
theorem lie_hamiltonianOp_cubic_bpOp {a : ℂ} (ha : a ≠ 0) (b ε ω : ℂ) :
    ⁅hamiltonianOp a (cubicF b ε ω), bpOp a (cubicF b ε ω)⁆ = (4 * a) • bpOp a (cubicF b ε ω) +
      (8 * b) • apOp a + (8 * ε / a) • ((amOp a - apOp a) * apOp a) +
      (6 * ω / a ^ 2) • ((amOp a - apOp a) ^ 2 * apOp a) := by
  rw [lie_hamiltonianOp_bpOp, cubicF_eq_poly2346, mulOp_polyZBar_poly2346_second_deriv ha,
    ap_sub_am_sq]
  simp only [mul_zero, zero_div, zero_smul, add_zero, add_mul, smul_mul_assoc, one_mul, smul_add,
    smul_smul]; ext f z; simp only [LinearMap.add_apply, LinearMap.smul_apply,
    SmoothPlane.coe_add, SmoothPlane.coe_smul]; field_simp [ha]; ring
/-- Commutator `[H, B⁻]` in the cubic-quartic oscillator. -/
theorem lie_hamiltonianOp_cubic_bmOp {a : ℂ} (ha : a ≠ 0) (b ε ω : ℂ) :
    ⁅hamiltonianOp a (cubicF b ε ω), bmOp a (cubicF b ε ω)⁆ = -(4 * a) • bmOp a (cubicF b ε ω) -
      (8 * b) • amOp a - (8 * ε / a) • ((amOp a - apOp a) * amOp a) -
      (6 * ω / a ^ 2) • ((amOp a - apOp a) ^ 2 * amOp a) := by
  rw [lie_hamiltonianOp_bmOp, cubicF_eq_poly2346, mulOp_polyZBar_poly2346_second_deriv ha,
    ap_sub_am_sq]
  simp only [mul_zero, zero_div, zero_smul, add_zero, add_mul, smul_mul_assoc, one_mul, smul_add,
    smul_smul]; ext f z; simp only [LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]
  field_simp [ha]; ring
/-- Commutator `[B⁻, B⁺]` in the cubic-quartic oscillator. -/
theorem lie_bmOp_bpOp_cubic {a : ℂ} (ha : a ≠ 0) (b ε ω : ℂ) :
    ⁅bmOp a (cubicF b ε ω), bpOp a (cubicF b ε ω)⁆ = -(4 * b) • (1 : Module.End ℂ SmoothPlane) -
      (4 * ε / a) • (amOp a - apOp a) - (3 * ω / a ^ 2) • (amOp a - apOp a) ^ 2 := by
  rw [lie_bmOp_bpOp, cubicF_eq_poly2346, mulOp_polyZBar_poly2346_second_deriv ha, ap_sub_am_sq]
  simp only [mul_zero, zero_div, zero_smul, add_zero, smul_add, smul_smul]; ext f z
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]; field_simp [ha]; ring
/-- Basis monomial `(A⁺)^i (B⁺)^j \Psi_0` for `cubicF`. -/
noncomputable def cubicWord (a b ε ω : ℂ) (i j : ℕ) : SmoothPlane :=
  ((apOp a ^ i) * (bpOp a (cubicF b ε ω) ^ j)) (psiZero a (cubicF b ε ω))
lemma cubicWord_def (a b ε ω : ℂ) (i j : ℕ) : cubicWord a b ε ω i j =
    ((apOp a ^ i) * (bpOp a (cubicF b ε ω) ^ j)) (psiZero a (cubicF b ε ω)) := by rfl
private lemma cubicWord_eq_ladderWord (a b ε ω : ℂ) (i j : ℕ) :
    cubicWord a b ε ω i j = ladderWord a (cubicF b ε ω) i j := by rfl
lemma isPolyGaussian_cubicWord (a b ε ω : ℂ) (i j : ℕ) :
    IsPolyGaussian a (cubicF b ε ω) (cubicWord a b ε ω i j) := isPolyGaussian_ladderWord _ _ i j
theorem p2TOp_cubicWord {a b ε ω : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hε : ε.im = 0)
    (hω : ω.im = 0) (i j : ℕ) : p2TOp (cubicWord a b ε ω i j) = cubicWord a b ε ω i j :=
  p2TOp_ladderWord ha (cubicF_coeff_im_zero hb hε hω) i j
/-- Action of `H` on `cubicWord a b ε ω i 0`. -/
theorem hamiltonianOp_cubicWord_j0 (a b ε ω : ℂ) (i : ℕ) : hamiltonianOp a (cubicF b ε ω)
    (cubicWord a b ε ω i 0) = (4 * a * ((i : ℂ) + 1)) • cubicWord a b ε ω i 0 :=
  hamiltonianOp_ladderWord_zero a (cubicF b ε ω) i
/-- Action of `H` on `cubicWord a b ε ω i 1`. -/
theorem hamiltonianOp_cubicWord_j1 {a : ℂ} (ha : a ≠ 0) (b ε ω : ℂ) (i : ℕ) :
    hamiltonianOp a (cubicF b ε ω) (cubicWord a b ε ω i 1) =
      (4 * a * ((i : ℂ) + 2)) • cubicWord a b ε ω i 1 + (8 * b) • cubicWord a b ε ω (i + 1) 0 -
        (8 * ε / a) • cubicWord a b ε ω (i + 2) 0 +
        (6 * ω / a ^ 2) • cubicWord a b ε ω (i + 3) 0 := by
  simp only [cubicWord_eq_ladderWord, cubicF_eq_poly2346, hamiltonianOp_poly2346_j1 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha]; ring
/-- Action of `H` on `cubicWord a b ε ω i 2`. -/
theorem hamiltonianOp_cubicWord_j2 {a : ℂ} (ha : a ≠ 0) (b ε ω : ℂ) (i : ℕ) :
    hamiltonianOp a (cubicF b ε ω) (cubicWord a b ε ω i 2) =
      (4 * a * ((i : ℂ) + 3)) • cubicWord a b ε ω i 2 + (16 * b) • cubicWord a b ε ω (i + 1) 1 -
        (16 * ε / a) • cubicWord a b ε ω (i + 2) 1 +
        (12 * ω / a ^ 2) • cubicWord a b ε ω (i + 3) 1 -
        (16 * ε) • cubicWord a b ε ω (i + 1) 0 + (24 * ω / a) • cubicWord a b ε ω (i + 2) 0 := by
  simp only [cubicWord_eq_ladderWord, cubicF_eq_poly2346, hamiltonianOp_poly2346_j2 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha]; ring
/-- Ground-state norm `polarBilinear \Psi_0 \Psi_0 = \pi / (2a)` for `cubicF`. -/
theorem polarBilinear_cubic_bpOp_zero_zero {a : ℂ} (ha : 0 < a.re) (b ε ω : ℂ) :
    polarBilinear (psiZero a (cubicF b ε ω)) (psiZero a (cubicF b ε ω)) =
      (Real.pi : ℂ) / (2 * a) := by
  rw [cubicF_eq_poly2346]; simpa [bpPair2] using polarBilinear_poly2346_bpOp ha b _ _ 0 0 0
theorem polarBilinear_cubic_bpOp_succ_zero {a : ℂ} (ha : 0 < a.re) (b ε ω : ℂ) (k : ℕ) :
    polarBilinear ((bpOp a (cubicF b ε ω) ^ (k + 1)) (psiZero a (cubicF b ε ω)))
      (psiZero a (cubicF b ε ω)) = 0 := polarBilinear_bpOp_pow_psiZero_zero ha (cubicF b ε ω) k
theorem polarBilinear_cubic_bpOp_zero_succ {a : ℂ} (ha : 0 < a.re) (b ε ω : ℂ) (k : ℕ) :
    polarBilinear (psiZero a (cubicF b ε ω)) ((bpOp a (cubicF b ε ω) ^ (k + 1))
      (psiZero a (cubicF b ε ω))) = 0 := by
  rw [polarBilinear_symm, polarBilinear_cubic_bpOp_succ_zero ha]
/-- Exact `(1, 1)` pairing `4b (\pi / (2a))` for `cubicF`. -/
theorem polarBilinear_cubic_bpOp_one_one {a : ℂ} (ha : 0 < a.re) (b ε ω : ℂ) :
    polarBilinear (bpOp a (cubicF b ε ω) (psiZero a (cubicF b ε ω)))
      (bpOp a (cubicF b ε ω) (psiZero a (cubicF b ε ω))) = 4 * b * ((Real.pi : ℂ) / (2 * a)) := by
  rw [cubicF_eq_poly2346]; have h := polarBilinear_poly2346_bpOp ha b (2 * ε / 3) (ω / 2) 0 1 1
  simp only [pow_one, bpPair2] at h; rw [h]; ring
/-- Exact `(1, 2)` pairing `-8\epsilon (\pi / (2a))` for `cubicF`. -/
theorem polarBilinear_cubic_bpOp_one_two {a : ℂ} (ha : 0 < a.re) (b ε ω : ℂ) :
    polarBilinear (bpOp a (cubicF b ε ω) (psiZero a (cubicF b ε ω)))
      ((bpOp a (cubicF b ε ω) ^ 2) (psiZero a (cubicF b ε ω))) =
      -8 * ε * ((Real.pi : ℂ) / (2 * a)) := by
  rw [cubicF_eq_poly2346]; have h := polarBilinear_poly2346_bpOp ha b (2 * ε / 3) (ω / 2) 0 1 2
  simp only [pow_one, bpPair2] at h; rw [h]; ring
theorem polarBilinear_cubic_bpOp_two_one {a : ℂ} (ha : 0 < a.re) (b ε ω : ℂ) :
    polarBilinear ((bpOp a (cubicF b ε ω) ^ 2) (psiZero a (cubicF b ε ω)))
      (bpOp a (cubicF b ε ω) (psiZero a (cubicF b ε ω))) =
      -8 * ε * ((Real.pi : ℂ) / (2 * a)) := by
  rw [polarBilinear_symm, polarBilinear_cubic_bpOp_one_two ha]
/-- Exact `(2, 2)` pairing `8(4b^2 + 3\omega) (\pi / (2a))` for `cubicF`. -/
theorem polarBilinear_cubic_bpOp_two_two {a : ℂ} (ha : 0 < a.re) (b ε ω : ℂ) :
    polarBilinear ((bpOp a (cubicF b ε ω) ^ 2) (psiZero a (cubicF b ε ω)))
      ((bpOp a (cubicF b ε ω) ^ 2) (psiZero a (cubicF b ε ω))) =
      8 * (4 * b ^ 2 + 3 * ω) * ((Real.pi : ℂ) / (2 * a)) := by
  rw [cubicF_eq_poly2346]; have h := polarBilinear_poly2346_bpOp ha b (2 * ε / 3) (ω / 2) 0 2 2
  simp only [bpPair2] at h; rw [h]; ring
/-- First excited eigenfunction `\Psi_{1,0}` of `cubicF`. -/
noncomputable def cubicPsi10 (a b ε ω c1 : ℂ) : SmoothPlane := psiEig a (cubicF b ε ω) c1 1
lemma cubicPsi10_def (a b ε ω c1 : ℂ) :
    cubicPsi10 a b ε ω c1 = psiEig a (cubicF b ε ω) c1 1 := by rfl
/-- First associated function `\Psi_{1,1}` of `cubicF`. -/
noncomputable def cubicPsi11 (a b ε ω c1 : ℂ) : SmoothPlane := (c1 / (16 * a * b)) •
  ((b / a) • cubicWord a b ε ω 1 0 - cubicWord a b ε ω 0 1 -
    (2 * ε / a ^ 2) • cubicWord a b ε ω 2 0 + (3 * ω / (4 * a ^ 3)) • cubicWord a b ε ω 3 0)
lemma cubicPsi11_def (a b ε ω c1 : ℂ) : cubicPsi11 a b ε ω c1 = (c1 / (16 * a * b)) •
    ((b / a) • cubicWord a b ε ω 1 0 - cubicWord a b ε ω 0 1 - (2 * ε / a ^ 2) •
      cubicWord a b ε ω 2 0 + (3 * ω / (4 * a ^ 3)) • cubicWord a b ε ω 3 0) := by rfl
/-- Second excited eigenfunction `\Psi_{2,0}` of `cubicF`. -/
noncomputable def cubicPsi20 (a b ε ω c2 : ℂ) : SmoothPlane := psiEig a (cubicF b ε ω) c2 2
lemma cubicPsi20_def (a b ε ω c2 : ℂ) :
    cubicPsi20 a b ε ω c2 = psiEig a (cubicF b ε ω) c2 2 := by rfl
/-- First associated function `\Psi_{2,1}` of `cubicF`. -/
noncomputable def cubicPsi21 (a b ε ω c2 : ℂ) : SmoothPlane := (c2 / (32 * a ^ 2 * b)) •
  (((3 * ω - 4 * b ^ 2) / (4 * a * b)) • cubicWord a b ε ω 2 0 + cubicWord a b ε ω 1 1 +
    (2 * ε / a ^ 2) • cubicWord a b ε ω 3 0 - (3 * ω / (4 * a ^ 3)) • cubicWord a b ε ω 4 0)
lemma cubicPsi21_def (a b ε ω c2 : ℂ) : cubicPsi21 a b ε ω c2 = (c2 / (32 * a ^ 2 * b)) •
    (((3 * ω - 4 * b ^ 2) / (4 * a * b)) • cubicWord a b ε ω 2 0 + cubicWord a b ε ω 1 1 +
      (2 * ε / a ^ 2) • cubicWord a b ε ω 3 0 -
      (3 * ω / (4 * a ^ 3)) • cubicWord a b ε ω 4 0) := by rfl
/-- Second associated function `\Psi_{2,2}` of `cubicF`. -/
noncomputable def cubicPsi22 (a b ε ω c2 : ℂ) : SmoothPlane := (c2 / (32 * a ^ 2 * b)) • (
  -(ε / (4 * a * b)) • cubicWord a b ε ω 1 0 - ((3 * ω - 4 * b ^ 2) * (3 * ω + 4 * b ^ 2) /
    (256 * a ^ 2 * b ^ 3)) • cubicWord a b ε ω 2 0 - ((3 * ω + 4 * b ^ 2) / (32 * a * b ^ 2)) •
    cubicWord a b ε ω 1 1 + (1 / (16 * b)) • cubicWord a b ε ω 0 2 - (ε * (3 * ω + 4 * b ^ 2) /
    (16 * a ^ 3 * b ^ 2)) • cubicWord a b ε ω 3 0 + (ε / (4 * a ^ 2 * b)) •
    cubicWord a b ε ω 2 1 + ((3 * ω * (3 * ω + 4 * b ^ 2) + 32 * b * ε ^ 2) /
    (128 * a ^ 4 * b ^ 2)) • cubicWord a b ε ω 4 0 - (3 * ω / (32 * a ^ 3 * b)) •
    cubicWord a b ε ω 3 1 - (3 * ω * ε / (16 * a ^ 5 * b)) • cubicWord a b ε ω 5 0 +
  (9 * ω ^ 2 / (256 * a ^ 6 * b)) • cubicWord a b ε ω 6 0)
lemma cubicPsi22_def (a b ε ω c2 : ℂ) : cubicPsi22 a b ε ω c2 = (c2 / (32 * a ^ 2 * b)) • (
  -(ε / (4 * a * b)) • cubicWord a b ε ω 1 0 - ((3 * ω - 4 * b ^ 2) * (3 * ω + 4 * b ^ 2) /
    (256 * a ^ 2 * b ^ 3)) • cubicWord a b ε ω 2 0 - ((3 * ω + 4 * b ^ 2) / (32 * a * b ^ 2)) •
    cubicWord a b ε ω 1 1 + (1 / (16 * b)) • cubicWord a b ε ω 0 2 - (ε * (3 * ω + 4 * b ^ 2) /
    (16 * a ^ 3 * b ^ 2)) • cubicWord a b ε ω 3 0 + (ε / (4 * a ^ 2 * b)) •
    cubicWord a b ε ω 2 1 + ((3 * ω * (3 * ω + 4 * b ^ 2) + 32 * b * ε ^ 2) /
    (128 * a ^ 4 * b ^ 2)) • cubicWord a b ε ω 4 0 - (3 * ω / (32 * a ^ 3 * b)) •
    cubicWord a b ε ω 3 1 - (3 * ω * ε / (16 * a ^ 5 * b)) • cubicWord a b ε ω 5 0 +
  (9 * ω ^ 2 / (256 * a ^ 6 * b)) • cubicWord a b ε ω 6 0) := by rfl
private lemma cubicPsi11_eq_poly (a b ε ω c1 : ℂ) :
    cubicPsi11 a b ε ω c1 = polyPsi11 a b (2 * ε / 3) (ω / 2) 0 c1 := by
  simp only [cubicPsi11, polyPsi11, polyList11Low, polyList11High, evalWords,
    cubicWord_eq_ladderWord, cubicF_eq_poly2346]; ext z; simp; ring
private lemma cubicPsi21_eq_poly (a b ε ω c2 : ℂ) :
    cubicPsi21 a b ε ω c2 = polyPsi21 a b (2 * ε / 3) (ω / 2) 0 c2 := by
  simp only [cubicPsi21, polyPsi21, polyList21Low, polyList21High, evalWords,
    cubicWord_eq_ladderWord, cubicF_eq_poly2346]; ext z; simp; ring
private lemma cubicPsi22_eq_poly {b : ℂ} (hb : b ≠ 0) (a ε ω c2 : ℂ) :
    cubicPsi22 a b ε ω c2 = polyPsi22 a b (2 * ε / 3) (ω / 2) 0 c2 := by
  have h6 : 9 * ω ^ 2 / (256 * a ^ 6 * b) =
      (144 * b * (ω / 2) ^ 2 + 15 * 0 * (6 * (ω / 2) + 4 * b ^ 2)) / (1024 * a ^ 6 * b ^ 2) := by
    field_simp [hb]; ring
  simp only [cubicPsi22, polyPsi22, polyList22Low, polyList22High, evalWords,
    cubicWord_eq_ladderWord, cubicF_eq_poly2346, h6]; ext z; simp; ring
lemma isPolyGaussian_cubicPsi10 (a b ε ω c1 : ℂ) :
    IsPolyGaussian a (cubicF b ε ω) (cubicPsi10 a b ε ω c1) := isPolyGaussian_psiEig _ _ _ _
lemma isPolyGaussian_cubicPsi11 (a b ε ω c1 : ℂ) :
    IsPolyGaussian a (cubicF b ε ω) (cubicPsi11 a b ε ω c1) := by
  rw [cubicPsi11_eq_poly, cubicF_eq_poly2346]; exact isPolyGaussian_smul_evalWords _ _ _ _ _
lemma isPolyGaussian_cubicPsi20 (a b ε ω c2 : ℂ) :
    IsPolyGaussian a (cubicF b ε ω) (cubicPsi20 a b ε ω c2) := isPolyGaussian_psiEig _ _ _ _
lemma isPolyGaussian_cubicPsi21 (a b ε ω c2 : ℂ) :
    IsPolyGaussian a (cubicF b ε ω) (cubicPsi21 a b ε ω c2) := by
  rw [cubicPsi21_eq_poly, cubicF_eq_poly2346]; exact isPolyGaussian_smul_evalWords _ _ _ _ _
lemma isPolyGaussian_cubicPsi22 (a b ε ω c2 : ℂ) :
    IsPolyGaussian a (cubicF b ε ω) (cubicPsi22 a b ε ω c2) := by
  simp only [cubicPsi22]; repeat first
    | apply isPolyGaussian_smul | apply isPolyGaussian_add
    | apply isPolyGaussian_sub | apply isPolyGaussian_cubicWord
theorem p2TOp_cubicPsi10 {a b ε ω c1 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hε : ε.im = 0)
    (hω : ω.im = 0) (hc1 : c1.im = 0) : p2TOp (cubicPsi10 a b ε ω c1) = cubicPsi10 a b ε ω c1 :=
  p2TOp_psiEig ha (cubicF_coeff_im_zero hb hε hω) hc1 1
theorem p2TOp_cubicPsi20 {a b ε ω c2 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hε : ε.im = 0)
    (hω : ω.im = 0) (hc2 : c2.im = 0) : p2TOp (cubicPsi20 a b ε ω c2) = cubicPsi20 a b ε ω c2 :=
  p2TOp_psiEig ha (cubicF_coeff_im_zero hb hε hω) hc2 2
theorem p2TOp_cubicPsi11 {a b ε ω c1 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hε : ε.im = 0)
    (hω : ω.im = 0) (hc1 : c1.im = 0) :
    p2TOp (cubicPsi11 a b ε ω c1) = cubicPsi11 a b ε ω c1 := by
  simp only [cubicPsi11, p2TOp_smul, p2TOp_add, p2TOp_sub, p2TOp_cubicWord ha hb hε hω]
  simp [p2TOp_conj_real, *]
theorem p2TOp_cubicPsi21 {a b ε ω c2 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hε : ε.im = 0)
    (hω : ω.im = 0) (hc2 : c2.im = 0) :
    p2TOp (cubicPsi21 a b ε ω c2) = cubicPsi21 a b ε ω c2 := by
  simp only [cubicPsi21, p2TOp_smul, p2TOp_add, p2TOp_sub, p2TOp_cubicWord ha hb hε hω]
  simp [p2TOp_conj_real, *]
theorem p2TOp_cubicPsi22 {a b ε ω c2 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hε : ε.im = 0)
    (hω : ω.im = 0) (hc2 : c2.im = 0) :
    p2TOp (cubicPsi22 a b ε ω c2) = cubicPsi22 a b ε ω c2 := by
  simp only [cubicPsi22, p2TOp_smul, p2TOp_add, p2TOp_sub, p2TOp_cubicWord ha hb hε hω]
  simp [p2TOp_conj_real, *]
/-- Eigenvalue equation `H \Psi_{1,0} = E_1 \Psi_{1,0}` for `cubicF`. -/
theorem hamiltonianOp_cubicPsi10 (a b ε ω c1 : ℂ) : hamiltonianOp a (cubicF b ε ω)
    (cubicPsi10 a b ε ω c1) = energyLevel a 1 • cubicPsi10 a b ε ω c1 :=
  hamiltonianOp_psiEig _ _ _ _
/-- Jordan-chain relation `(H - E_1) \Psi_{1,1} = \Psi_{1,0}` for `cubicF`. -/
theorem jordan_cubicPsi11 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ε ω c1 : ℂ) :
    (hamiltonianOp a (cubicF b ε ω) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane))
        (cubicPsi11 a b ε ω c1) = cubicPsi10 a b ε ω c1 := by
  rw [cubicPsi11_eq_poly, cubicPsi10, cubicF_eq_poly2346]; exact jordan_polyPsi11 ha hb _ _ 0 c1
/-- Eigenvalue equation `H \Psi_{2,0} = E_2 \Psi_{2,0}` for `cubicF`. -/
theorem hamiltonianOp_cubicPsi20 (a b ε ω c2 : ℂ) : hamiltonianOp a (cubicF b ε ω)
    (cubicPsi20 a b ε ω c2) = energyLevel a 2 • cubicPsi20 a b ε ω c2 :=
  hamiltonianOp_psiEig _ _ _ _
/-- Jordan-chain relation `(H - E_2) \Psi_{2,1} = \Psi_{2,0}` for `cubicF`. -/
theorem jordan_cubicPsi21 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ε ω c2 : ℂ) :
    (hamiltonianOp a (cubicF b ε ω) - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane))
        (cubicPsi21 a b ε ω c2) = cubicPsi20 a b ε ω c2 := by
  rw [cubicPsi21_eq_poly, cubicPsi20, cubicF_eq_poly2346]; exact jordan_polyPsi21 ha hb _ _ 0 c2
/-- Jordan-chain relation `(H - E_2) \Psi_{2,2} = \Psi_{2,1}` for `cubicF`. -/
theorem jordan_cubicPsi22 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ε ω c2 : ℂ) :
    (hamiltonianOp a (cubicF b ε ω) - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane))
        (cubicPsi22 a b ε ω c2) = cubicPsi21 a b ε ω c2 := by
  rw [cubicPsi22_eq_poly hb, cubicPsi21_eq_poly, cubicF_eq_poly2346]
  exact jordan_polyPsi22 ha hb _ _ 0 c2 (Or.inr rfl)
/-- Indexed extended basis state `\Psi_{n,m}` (`n ∈ {1, 2}`, `m ≤ n`) for `cubicF`. -/
noncomputable def cubicState (a b ε ω c1 c2 : ℂ) (n m : ℕ) : SmoothPlane := match n, m with
  | 1, 0 => cubicPsi10 a b ε ω c1 | 1, 1 => cubicPsi11 a b ε ω c1
  | 2, 0 => cubicPsi20 a b ε ω c2 | 2, 1 => cubicPsi21 a b ε ω c2
  | 2, 2 => cubicPsi22 a b ε ω c2 | _, _ => 0
lemma cubicState_def (a b ε ω c1 c2 : ℂ) (n m : ℕ) :
    cubicState a b ε ω c1 c2 n m = match n, m with
  | 1, 0 => cubicPsi10 a b ε ω c1 | 1, 1 => cubicPsi11 a b ε ω c1
  | 2, 0 => cubicPsi20 a b ε ω c2 | 2, 1 => cubicPsi21 a b ε ω c2
  | 2, 2 => cubicPsi22 a b ε ω c2 | _, _ => 0 := by rfl
@[simp] lemma cubicState_10 (a b ε ω c1 c2 : ℂ) :
    cubicState a b ε ω c1 c2 1 0 = cubicPsi10 a b ε ω c1 := by rfl
@[simp] lemma cubicState_11 (a b ε ω c1 c2 : ℂ) :
    cubicState a b ε ω c1 c2 1 1 = cubicPsi11 a b ε ω c1 := by rfl
@[simp] lemma cubicState_20 (a b ε ω c1 c2 : ℂ) :
    cubicState a b ε ω c1 c2 2 0 = cubicPsi20 a b ε ω c2 := by rfl
@[simp] lemma cubicState_21 (a b ε ω c1 c2 : ℂ) :
    cubicState a b ε ω c1 c2 2 1 = cubicPsi21 a b ε ω c2 := by rfl
@[simp] lemma cubicState_22 (a b ε ω c1 c2 : ℂ) :
    cubicState a b ε ω c1 c2 2 2 = cubicPsi22 a b ε ω c2 := by rfl
private lemma cubicState_eq_poly {b : ℂ} (hb : b ≠ 0) (a ε ω c1 c2 : ℂ) (n m : ℕ) :
    cubicState a b ε ω c1 c2 n m = polyState a b (2 * ε / 3) (ω / 2) 0 c1 c2 n m := by
  rcases n with _ | _ | _ | n <;> rcases m with _ | _ | _ | m <;>
    simp only [cubicState, polyState, cubicPsi10, cubicPsi20, cubicF_eq_poly2346,
      cubicPsi11_eq_poly, cubicPsi21_eq_poly, cubicPsi22_eq_poly hb]
lemma isPolyGaussian_cubicState (a b ε ω c1 c2 : ℂ) (n m : ℕ) :
    IsPolyGaussian a (cubicF b ε ω) (cubicState a b ε ω c1 c2 n m) := by
  rcases n with _ | _ | _ | n <;> rcases m with _ | _ | _ | m <;> first
    | exact isPolyGaussian_cubicPsi10 _ _ _ _ _ | exact isPolyGaussian_cubicPsi11 _ _ _ _ _
    | exact isPolyGaussian_cubicPsi20 _ _ _ _ _ | exact isPolyGaussian_cubicPsi21 _ _ _ _ _
    | exact isPolyGaussian_cubicPsi22 _ _ _ _ _ | exact isPolyGaussian_zero _ _
theorem p2TOp_cubicState {a b ε ω c1 c2 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hε : ε.im = 0)
    (hω : ω.im = 0) (hc1 : c1.im = 0) (hc2 : c2.im = 0) (n m : ℕ) :
    p2TOp (cubicState a b ε ω c1 c2 n m) = cubicState a b ε ω c1 c2 n m := by
  rcases n with _ | _ | _ | n <;> rcases m with _ | _ | _ | m <;> first
    | exact p2TOp_cubicPsi10 ha hb hε hω hc1 | exact p2TOp_cubicPsi11 ha hb hε hω hc1
    | exact p2TOp_cubicPsi20 ha hb hε hω hc2 | exact p2TOp_cubicPsi21 ha hb hε hω hc2
    | exact p2TOp_cubicPsi22 ha hb hε hω hc2 | (ext z; simp [cubicState])
/-- Full biorthogonality `polarBilinear \Psi_{n,m} \Psi_{n',m'} = \delta_{n,n'} \delta_{m,n-m'}`
for `n, n' ∈ {1, 2}` in the cubic-quartic anharmonic oscillator. -/
theorem polarBilinear_cubicState_biorthog {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ε ω c1 c2 : ℂ)
    (hc1 : c1 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = 16 * a * b)
    (hc2 : c2 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 2)
    {n n' m m' : ℕ} (hn : n = 1 ∨ n = 2) (hn' : n' = 1 ∨ n' = 2) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarBilinear (cubicState a b ε ω c1 c2 n m) (cubicState a b ε ω c1 c2 n' m') =
      if n = n' ∧ m = n - m' then 1 else 0 := by
  rw [cubicState_eq_poly hb, cubicState_eq_poly hb]
  exact polarBilinear_polyState_biorthog ha hb _ _ 0 c1 c2 (Or.inr rfl) hc1 hc2 hn hn' hm hm'
/-- Full `P₂T`-pairing biorthogonality for `n, n' ∈ {1, 2}` in `cubicF` with real parameters. -/
theorem polarPairing_cubicState_biorthog {a b : ℂ} (ha : 0 < a.re) (ha_im : a.im = 0)
    (hb : b ≠ 0) (hb_im : b.im = 0) {ε ω c1 c2 : ℂ} (hε : ε.im = 0) (hω : ω.im = 0)
    (hc1_im : c1.im = 0) (hc2_im : c2.im = 0)
    (hc1 : c1 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = 16 * a * b)
    (hc2 : c2 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 2)
    {n n' m m' : ℕ} (hn : n = 1 ∨ n = 2) (hn' : n' = 1 ∨ n' = 2) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarPairing (cubicState a b ε ω c1 c2 n m) (cubicState a b ε ω c1 c2 n' m') =
      if n = n' ∧ m = n - m' then 1 else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp
    (p2TOp_cubicState ha_im hb_im hε hω hc1_im hc2_im n m)]
  exact polarBilinear_cubicState_biorthog ha hb ε ω c1 c2 hc1 hc2 hn hn' hm hm'

/-! ### Part 2: Sextic anharmonic oscillator -/

/-- Potential `F(\bar z) = b \bar z² + (ω/2) \bar z⁴ + (ε/3) \bar z⁶` for `sexticF`. -/
noncomputable def sexticF (b ω ε : ℂ) : Polynomial ℂ :=
  C b * X ^ 2 + C (ω / 2) * X ^ 4 + C (ε / 3) * X ^ 6
lemma sexticF_def (b ω ε : ℂ) :
    sexticF b ω ε = C b * X ^ 2 + C (ω / 2) * X ^ 4 + C (ε / 3) * X ^ 6 := by rfl
private lemma sexticF_eq_poly2346 (b ω ε : ℂ) :
    sexticF b ω ε = poly2346 b 0 (ω / 2) (ε / 3) := by simp [sexticF, poly2346]
lemma sexticF_eval (b ω ε z : ℂ) :
    (sexticF b ω ε).eval z = b * z ^ 2 + ω / 2 * z ^ 4 + ε / 3 * z ^ 6 := by simp [sexticF]
@[simp] lemma sexticF_eval_zero (b ω ε : ℂ) : (sexticF b ω ε).eval 0 = 0 := by simp [sexticF_eval]
/-- First derivative `F'(\bar z) = 2b \bar z + 2ω \bar z³ + 2ε \bar z⁵` of `sexticF`. -/
theorem sexticF_derivative (b ω ε : ℂ) : Polynomial.derivative (sexticF b ω ε) =
    C (2 * b) * X + C (2 * ω) * X ^ 3 + C (2 * ε) * X ^ 5 := by
  rw [sexticF_eq_poly2346, poly2346_deriv, show (4 : ℂ) * (ω / 2) = 2 * ω by ring,
    show (6 : ℂ) * (ε / 3) = 2 * ε by ring]; simp
/-- Second derivative `F''(\bar z) = 2b + 6ω \bar z² + 10ε \bar z⁴` of `sexticF`. -/
theorem sexticF_second_derivative (b ω ε : ℂ) :
    Polynomial.derivative (Polynomial.derivative (sexticF b ω ε)) =
      C (2 * b) + C (6 * ω) * X ^ 2 + C (10 * ε) * X ^ 4 := by
  rw [sexticF_eq_poly2346, poly2346_second_deriv, show (12 : ℂ) * (ω / 2) = 6 * ω by ring,
    show (30 : ℂ) * (ε / 3) = 10 * ε by ring]; simp
lemma sexticF_coeff_im_zero {b ω ε : ℂ} (hb : b.im = 0) (hω : ω.im = 0) (hε : ε.im = 0) (k : ℕ) :
    ((sexticF b ω ε).coeff k).im = 0 := by
  rw [sexticF_eq_poly2346]
  exact poly2346_coeff_im_zero hb (by simp) (by simp [hω]) (by simp [hε]) k
/-- Ground-state wavefunction `\Psi_0(z, \bar z)` for `sexticF`. -/
theorem psiZero_sextic_apply (a b ω ε z : ℂ) : psiZero a (sexticF b ω ε) z =
    Complex.exp (-(a * (z * conj z)) - b * conj z ^ 2 - ω / 2 * conj z ^ 4 -
      ε / 3 * conj z ^ 6) := by rw [psiZero_apply, sexticF_eval]; congr 1; ring
/-- Action of the sextic Hamiltonian `H` on `SmoothPlane`. -/
theorem hamiltonianOp_sextic_apply (a b ω ε : ℂ) (f : SmoothPlane) :
    hamiltonianOp a (sexticF b ω ε) f = (-4 : ℂ) • dz (dzBar f) +
      ((4 * a ^ 2) • (zCoord * zBarCoord) + (8 * a * b) • zBarCoord ^ 2 +
        (8 * a * ω) • zBarCoord ^ 4 + (8 * a * ε) • zBarCoord ^ 6) * f := by
  rw [hamiltonianOp_apply, sexticF_derivative]; ext z
  simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow,
    polyZBar_apply, eval_add, eval_mul, eval_C, eval_pow, eval_X, zCoord_apply, zBarCoord_apply]
  ring
/-- Action of the raising operator `B⁺` for `sexticF`. -/
theorem bpOp_sextic_apply (a b ω ε : ℂ) (f : SmoothPlane) :
    bpOp a (sexticF b ω ε) f = dzBar f - a • (zCoord * f) - ((2 : ℂ) • zBarCoord *
        (algebraMap ℂ SmoothPlane b + ω • zBarCoord ^ 2 + ε • zBarCoord ^ 4)) * f := by
  rw [bpOp_apply, sexticF_derivative]; ext z; simp [polyZBar_apply]; ring
/-- Action of the lowering operator `B⁻` for `sexticF`. -/
theorem bmOp_sextic_apply (a b ω ε : ℂ) (f : SmoothPlane) :
    bmOp a (sexticF b ω ε) f = dzBar f + a • (zCoord * f) + ((2 : ℂ) • zBarCoord *
        (algebraMap ℂ SmoothPlane b + ω • zBarCoord ^ 2 + ε • zBarCoord ^ 4)) * f := by
  rw [bmOp_apply, sexticF_derivative]; ext z; simp [polyZBar_apply]; ring
/-- Commutator `[H, B⁺]` in the sextic anharmonic oscillator. -/
theorem lie_hamiltonianOp_sextic_bpOp {a : ℂ} (ha : a ≠ 0) (b ω ε : ℂ) :
    ⁅hamiltonianOp a (sexticF b ω ε), bpOp a (sexticF b ω ε)⁆ =
      (4 * a) • bpOp a (sexticF b ω ε) + (8 * b) • apOp a +
      (6 * ω / a ^ 2) • ((apOp a - amOp a) ^ 2 * apOp a) +
      (5 * ε / (2 * a ^ 4)) • ((apOp a - amOp a) ^ 4 * apOp a) := by
  rw [lie_hamiltonianOp_bpOp, sexticF_eq_poly2346, mulOp_polyZBar_poly2346_second_deriv ha]
  simp only [mul_zero, zero_div, zero_smul, add_zero, add_mul, smul_mul_assoc, one_mul, smul_add,
    smul_smul]; ext f z; simp only [LinearMap.add_apply, LinearMap.smul_apply,
    SmoothPlane.coe_add, SmoothPlane.coe_smul]; field_simp [ha]; ring
/-- Commutator `[H, B⁻]` in the sextic anharmonic oscillator. -/
theorem lie_hamiltonianOp_sextic_bmOp {a : ℂ} (ha : a ≠ 0) (b ω ε : ℂ) :
    ⁅hamiltonianOp a (sexticF b ω ε), bmOp a (sexticF b ω ε)⁆ =
      -(4 * a) • bmOp a (sexticF b ω ε) - (8 * b) • amOp a -
      (6 * ω / a ^ 2) • ((apOp a - amOp a) ^ 2 * amOp a) -
      (5 * ε / (2 * a ^ 4)) • ((apOp a - amOp a) ^ 4 * amOp a) := by
  rw [lie_hamiltonianOp_bmOp, sexticF_eq_poly2346, mulOp_polyZBar_poly2346_second_deriv ha]
  simp only [mul_zero, zero_div, zero_smul, add_zero, add_mul, smul_mul_assoc, one_mul, smul_add,
    smul_smul]; ext f z; simp only [LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]
  field_simp [ha]; ring
/-- Commutator `[B⁻, B⁺]` in the sextic anharmonic oscillator. -/
theorem lie_bmOp_bpOp_sextic {a : ℂ} (ha : a ≠ 0) (b ω ε : ℂ) :
    ⁅bmOp a (sexticF b ω ε), bpOp a (sexticF b ω ε)⁆ = -(4 * b) • (1 : Module.End ℂ SmoothPlane) -
      (3 * ω / a ^ 2) • (apOp a - amOp a) ^ 2 - (5 * ε / (4 * a ^ 4)) • (apOp a - amOp a) ^ 4 := by
  rw [lie_bmOp_bpOp, sexticF_eq_poly2346, mulOp_polyZBar_poly2346_second_deriv ha]
  simp only [mul_zero, zero_div, zero_smul, add_zero, smul_add, smul_smul]; ext f z
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul]; field_simp [ha]; ring
/-- Basis monomial `(A⁺)^i (B⁺)^j \Psi_0` for `sexticF`. -/
noncomputable def sexticWord (a b ω ε : ℂ) (i j : ℕ) : SmoothPlane :=
  ((apOp a ^ i) * (bpOp a (sexticF b ω ε) ^ j)) (psiZero a (sexticF b ω ε))
lemma sexticWord_def (a b ω ε : ℂ) (i j : ℕ) : sexticWord a b ω ε i j =
    ((apOp a ^ i) * (bpOp a (sexticF b ω ε) ^ j)) (psiZero a (sexticF b ω ε)) := by rfl
private lemma sexticWord_eq_ladderWord (a b ω ε : ℂ) (i j : ℕ) :
    sexticWord a b ω ε i j = ladderWord a (sexticF b ω ε) i j := by rfl
lemma isPolyGaussian_sexticWord (a b ω ε : ℂ) (i j : ℕ) :
    IsPolyGaussian a (sexticF b ω ε) (sexticWord a b ω ε i j) := isPolyGaussian_ladderWord _ _ i j
theorem p2TOp_sexticWord {a b ω ε : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hε : ε.im = 0) (i j : ℕ) : p2TOp (sexticWord a b ω ε i j) = sexticWord a b ω ε i j :=
  p2TOp_ladderWord ha (sexticF_coeff_im_zero hb hω hε) i j
/-- Action of `H` on `sexticWord a b ω ε i 0`. -/
theorem hamiltonianOp_sexticWord_j0 (a b ω ε : ℂ) (i : ℕ) : hamiltonianOp a (sexticF b ω ε)
    (sexticWord a b ω ε i 0) = (4 * a * ((i : ℂ) + 1)) • sexticWord a b ω ε i 0 :=
  hamiltonianOp_ladderWord_zero a (sexticF b ω ε) i
/-- Action of `H` on `sexticWord a b ω ε i 1`. -/
theorem hamiltonianOp_sexticWord_j1 {a : ℂ} (ha : a ≠ 0) (b ω ε : ℂ) (i : ℕ) :
    hamiltonianOp a (sexticF b ω ε) (sexticWord a b ω ε i 1) =
      (4 * a * ((i : ℂ) + 2)) • sexticWord a b ω ε i 1 + (8 * b) • sexticWord a b ω ε (i + 1) 0 +
        (6 * ω / a ^ 2) • sexticWord a b ω ε (i + 3) 0 +
        (5 * ε / (2 * a ^ 4)) • sexticWord a b ω ε (i + 5) 0 := by
  simp only [sexticWord_eq_ladderWord, sexticF_eq_poly2346, hamiltonianOp_poly2346_j1 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha]; ring
/-- Action of `H` on `sexticWord a b ω ε i 2`. -/
theorem hamiltonianOp_sexticWord_j2 {a : ℂ} (ha : a ≠ 0) (b ω ε : ℂ) (i : ℕ) :
    hamiltonianOp a (sexticF b ω ε) (sexticWord a b ω ε i 2) =
      (4 * a * ((i : ℂ) + 3)) • sexticWord a b ω ε i 2 + (16 * b) • sexticWord a b ω ε (i + 1) 1 +
        (12 * ω / a ^ 2) • sexticWord a b ω ε (i + 3) 1 +
        (5 * ε / a ^ 4) • sexticWord a b ω ε (i + 5) 1 +
        (24 * ω / a) • sexticWord a b ω ε (i + 2) 0 +
        (20 * ε / a ^ 3) • sexticWord a b ω ε (i + 4) 0 := by
  simp only [sexticWord_eq_ladderWord, sexticF_eq_poly2346, hamiltonianOp_poly2346_j2 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha]; ring
/-- Ground-state norm `polarBilinear \Psi_0 \Psi_0 = \pi / (2a)` for `sexticF`. -/
theorem polarBilinear_sextic_bpOp_zero_zero {a : ℂ} (ha : 0 < a.re) (b ω ε : ℂ) :
    polarBilinear (psiZero a (sexticF b ω ε)) (psiZero a (sexticF b ω ε)) =
      (Real.pi : ℂ) / (2 * a) := by
  rw [sexticF_eq_poly2346]; simpa [bpPair2] using polarBilinear_poly2346_bpOp ha b 0 _ _ 0 0
theorem polarBilinear_sextic_bpOp_succ_zero {a : ℂ} (ha : 0 < a.re) (b ω ε : ℂ) (k : ℕ) :
    polarBilinear ((bpOp a (sexticF b ω ε) ^ (k + 1)) (psiZero a (sexticF b ω ε)))
      (psiZero a (sexticF b ω ε)) = 0 := polarBilinear_bpOp_pow_psiZero_zero ha (sexticF b ω ε) k
theorem polarBilinear_sextic_bpOp_zero_succ {a : ℂ} (ha : 0 < a.re) (b ω ε : ℂ) (k : ℕ) :
    polarBilinear (psiZero a (sexticF b ω ε)) ((bpOp a (sexticF b ω ε) ^ (k + 1))
      (psiZero a (sexticF b ω ε))) = 0 := by
  rw [polarBilinear_symm, polarBilinear_sextic_bpOp_succ_zero ha]
/-- Exact `(1, 1)` pairing `4b (\pi / (2a))` for `sexticF`. -/
theorem polarBilinear_sextic_bpOp_one_one {a : ℂ} (ha : 0 < a.re) (b ω ε : ℂ) :
    polarBilinear (bpOp a (sexticF b ω ε) (psiZero a (sexticF b ω ε)))
      (bpOp a (sexticF b ω ε) (psiZero a (sexticF b ω ε))) =
      4 * b * ((Real.pi : ℂ) / (2 * a)) := by
  rw [sexticF_eq_poly2346]; have h := polarBilinear_poly2346_bpOp ha b 0 (ω / 2) (ε / 3) 1 1
  simp only [pow_one, bpPair2] at h; rw [h]; ring
/-- Vanishing of `(1, 2)` pairing `polarBilinear (B^+ \Psi_0) ((B^+)^2 \Psi_0)` for `sexticF`. -/
theorem polarBilinear_sextic_bpOp_one_two {a : ℂ} (ha : 0 < a.re) (b ω ε : ℂ) :
    polarBilinear (bpOp a (sexticF b ω ε) (psiZero a (sexticF b ω ε)))
      ((bpOp a (sexticF b ω ε) ^ 2) (psiZero a (sexticF b ω ε))) = 0 := by
  rw [sexticF_eq_poly2346]; have h := polarBilinear_poly2346_bpOp ha b 0 (ω / 2) (ε / 3) 1 2
  simp only [pow_one, bpPair2] at h; rw [h]; ring
theorem polarBilinear_sextic_bpOp_two_one {a : ℂ} (ha : 0 < a.re) (b ω ε : ℂ) :
    polarBilinear ((bpOp a (sexticF b ω ε) ^ 2) (psiZero a (sexticF b ω ε)))
      (bpOp a (sexticF b ω ε) (psiZero a (sexticF b ω ε))) = 0 := by
  rw [polarBilinear_symm, polarBilinear_sextic_bpOp_one_two ha]
/-- Exact `(2, 2)` pairing `8(4b^2 + 3\omega) (\pi / (2a))` for `sexticF`. -/
theorem polarBilinear_sextic_bpOp_two_two {a : ℂ} (ha : 0 < a.re) (b ω ε : ℂ) :
    polarBilinear ((bpOp a (sexticF b ω ε) ^ 2) (psiZero a (sexticF b ω ε)))
      ((bpOp a (sexticF b ω ε) ^ 2) (psiZero a (sexticF b ω ε))) =
      8 * (4 * b ^ 2 + 3 * ω) * ((Real.pi : ℂ) / (2 * a)) := by
  rw [sexticF_eq_poly2346]; have h := polarBilinear_poly2346_bpOp ha b 0 (ω / 2) (ε / 3) 2 2
  simp only [bpPair2] at h; rw [h]; ring
/-- First excited eigenfunction `\Psi_{1,0}` of `sexticF`. -/
noncomputable def sexticPsi10 (a b ω ε c1 : ℂ) : SmoothPlane := psiEig a (sexticF b ω ε) c1 1
lemma sexticPsi10_def (a b ω ε c1 : ℂ) :
    sexticPsi10 a b ω ε c1 = psiEig a (sexticF b ω ε) c1 1 := by rfl
/-- First associated function `\Psi_{1,1}` of `sexticF`. -/
noncomputable def sexticPsi11 (a b ω ε c1 : ℂ) : SmoothPlane := (c1 / (16 * a * b)) •
  ((b / a) • sexticWord a b ω ε 1 0 - sexticWord a b ω ε 0 1 +
    (3 * ω / (4 * a ^ 3)) • sexticWord a b ω ε 3 0 +
    (5 * ε / (32 * a ^ 5)) • sexticWord a b ω ε 5 0)
lemma sexticPsi11_def (a b ω ε c1 : ℂ) : sexticPsi11 a b ω ε c1 = (c1 / (16 * a * b)) •
    ((b / a) • sexticWord a b ω ε 1 0 - sexticWord a b ω ε 0 1 + (3 * ω / (4 * a ^ 3)) •
      sexticWord a b ω ε 3 0 + (5 * ε / (32 * a ^ 5)) • sexticWord a b ω ε 5 0) := by rfl
/-- Second excited eigenfunction `\Psi_{2,0}` of `sexticF`. -/
noncomputable def sexticPsi20 (a b ω ε c2 : ℂ) : SmoothPlane := psiEig a (sexticF b ω ε) c2 2
lemma sexticPsi20_def (a b ω ε c2 : ℂ) :
    sexticPsi20 a b ω ε c2 = psiEig a (sexticF b ω ε) c2 2 := by rfl
/-- First associated function `\Psi_{2,1}` of `sexticF`. -/
noncomputable def sexticPsi21 (a b ω ε c2 : ℂ) : SmoothPlane := (c2 / (32 * a ^ 2 * b)) •
  (((3 * ω - 4 * b ^ 2) / (4 * a * b)) • sexticWord a b ω ε 2 0 + sexticWord a b ω ε 1 1 -
    (3 * ω / (4 * a ^ 3)) • sexticWord a b ω ε 4 0 -
    (5 * ε / (32 * a ^ 5)) • sexticWord a b ω ε 6 0)
lemma sexticPsi21_def (a b ω ε c2 : ℂ) : sexticPsi21 a b ω ε c2 = (c2 / (32 * a ^ 2 * b)) •
    (((3 * ω - 4 * b ^ 2) / (4 * a * b)) • sexticWord a b ω ε 2 0 + sexticWord a b ω ε 1 1 -
      (3 * ω / (4 * a ^ 3)) • sexticWord a b ω ε 4 0 -
      (5 * ε / (32 * a ^ 5)) • sexticWord a b ω ε 6 0) := by rfl
/-- Second associated function `\Psi_{2,2}` of `sexticF`. -/
noncomputable def sexticPsi22 (a b ω ε c2 : ℂ) : SmoothPlane := (c2 / (32 * a ^ 2 * b)) • (
  -((3 * ω - 4 * b ^ 2) * (3 * ω + 4 * b ^ 2) / (256 * a ^ 2 * b ^ 3)) •
    sexticWord a b ω ε 2 0 - ((3 * ω + 4 * b ^ 2) / (32 * a * b ^ 2)) • sexticWord a b ω ε 1 1 +
  (1 / (16 * b)) • sexticWord a b ω ε 0 2 + ((3 * ω * (3 * ω + 4 * b ^ 2) - 20 * b * ε) /
    (128 * a ^ 4 * b ^ 2)) • sexticWord a b ω ε 4 0 - (3 * ω / (32 * a ^ 3 * b)) •
    sexticWord a b ω ε 3 1 + ((36 * b * ω ^ 2 + 5 * ε * (3 * ω + 4 * b ^ 2)) /
    (1024 * a ^ 6 * b ^ 2)) • sexticWord a b ω ε 6 0 - (5 * ε / (256 * a ^ 5 * b)) •
    sexticWord a b ω ε 5 1 + (15 * ω * ε / (1024 * a ^ 8 * b)) • sexticWord a b ω ε 8 0 +
  (25 * ε ^ 2 / (16384 * a ^ 10 * b)) • sexticWord a b ω ε 10 0)
lemma sexticPsi22_def (a b ω ε c2 : ℂ) : sexticPsi22 a b ω ε c2 = (c2 / (32 * a ^ 2 * b)) • (
  -((3 * ω - 4 * b ^ 2) * (3 * ω + 4 * b ^ 2) / (256 * a ^ 2 * b ^ 3)) •
    sexticWord a b ω ε 2 0 - ((3 * ω + 4 * b ^ 2) / (32 * a * b ^ 2)) • sexticWord a b ω ε 1 1 +
  (1 / (16 * b)) • sexticWord a b ω ε 0 2 + ((3 * ω * (3 * ω + 4 * b ^ 2) - 20 * b * ε) /
    (128 * a ^ 4 * b ^ 2)) • sexticWord a b ω ε 4 0 - (3 * ω / (32 * a ^ 3 * b)) •
    sexticWord a b ω ε 3 1 + ((36 * b * ω ^ 2 + 5 * ε * (3 * ω + 4 * b ^ 2)) /
    (1024 * a ^ 6 * b ^ 2)) • sexticWord a b ω ε 6 0 - (5 * ε / (256 * a ^ 5 * b)) •
    sexticWord a b ω ε 5 1 + (15 * ω * ε / (1024 * a ^ 8 * b)) • sexticWord a b ω ε 8 0 +
  (25 * ε ^ 2 / (16384 * a ^ 10 * b)) • sexticWord a b ω ε 10 0) := by rfl
private lemma sexticPsi11_eq_poly (a b ω ε c1 : ℂ) :
    sexticPsi11 a b ω ε c1 = polyPsi11 a b 0 (ω / 2) (ε / 3) c1 := by
  simp only [sexticPsi11, polyPsi11, polyList11Low, polyList11High, evalWords,
    sexticWord_eq_ladderWord, sexticF_eq_poly2346]; ext z; simp; ring
private lemma sexticPsi21_eq_poly (a b ω ε c2 : ℂ) :
    sexticPsi21 a b ω ε c2 = polyPsi21 a b 0 (ω / 2) (ε / 3) c2 := by
  simp only [sexticPsi21, polyPsi21, polyList21Low, polyList21High, evalWords,
    sexticWord_eq_ladderWord, sexticF_eq_poly2346]; ext z; simp; ring
private lemma sexticPsi22_eq_poly (a b ω ε c2 : ℂ) :
    sexticPsi22 a b ω ε c2 = polyPsi22 a b 0 (ω / 2) (ε / 3) c2 := by
  simp only [sexticPsi22, polyPsi22, polyList22Low, polyList22High, evalWords,
    sexticWord_eq_ladderWord, sexticF_eq_poly2346]; ext z; simp; ring
lemma isPolyGaussian_sexticPsi10 (a b ω ε c1 : ℂ) :
    IsPolyGaussian a (sexticF b ω ε) (sexticPsi10 a b ω ε c1) := isPolyGaussian_psiEig _ _ _ _
lemma isPolyGaussian_sexticPsi11 (a b ω ε c1 : ℂ) :
    IsPolyGaussian a (sexticF b ω ε) (sexticPsi11 a b ω ε c1) := by
  rw [sexticPsi11_eq_poly, sexticF_eq_poly2346]; exact isPolyGaussian_smul_evalWords _ _ _ _ _
lemma isPolyGaussian_sexticPsi20 (a b ω ε c2 : ℂ) :
    IsPolyGaussian a (sexticF b ω ε) (sexticPsi20 a b ω ε c2) := isPolyGaussian_psiEig _ _ _ _
lemma isPolyGaussian_sexticPsi21 (a b ω ε c2 : ℂ) :
    IsPolyGaussian a (sexticF b ω ε) (sexticPsi21 a b ω ε c2) := by
  rw [sexticPsi21_eq_poly, sexticF_eq_poly2346]; exact isPolyGaussian_smul_evalWords _ _ _ _ _
lemma isPolyGaussian_sexticPsi22 (a b ω ε c2 : ℂ) :
    IsPolyGaussian a (sexticF b ω ε) (sexticPsi22 a b ω ε c2) := by
  rw [sexticPsi22_eq_poly, sexticF_eq_poly2346]; exact isPolyGaussian_smul_evalWords _ _ _ _ _
theorem p2TOp_sexticPsi10 {a b ω ε c1 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hε : ε.im = 0) (hc1 : c1.im = 0) :
    p2TOp (sexticPsi10 a b ω ε c1) = sexticPsi10 a b ω ε c1 :=
  p2TOp_psiEig ha (sexticF_coeff_im_zero hb hω hε) hc1 1
theorem p2TOp_sexticPsi20 {a b ω ε c2 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hε : ε.im = 0) (hc2 : c2.im = 0) :
    p2TOp (sexticPsi20 a b ω ε c2) = sexticPsi20 a b ω ε c2 :=
  p2TOp_psiEig ha (sexticF_coeff_im_zero hb hω hε) hc2 2
theorem p2TOp_sexticPsi11 {a b ω ε c1 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hε : ε.im = 0) (hc1 : c1.im = 0) :
    p2TOp (sexticPsi11 a b ω ε c1) = sexticPsi11 a b ω ε c1 := by
  simp only [sexticPsi11, p2TOp_smul, p2TOp_add, p2TOp_sub, p2TOp_sexticWord ha hb hω hε]
  simp [p2TOp_conj_real, *]
theorem p2TOp_sexticPsi21 {a b ω ε c2 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hε : ε.im = 0) (hc2 : c2.im = 0) :
    p2TOp (sexticPsi21 a b ω ε c2) = sexticPsi21 a b ω ε c2 := by
  simp only [sexticPsi21, p2TOp_smul, p2TOp_add, p2TOp_sub, p2TOp_sexticWord ha hb hω hε]
  simp [p2TOp_conj_real, *]
theorem p2TOp_sexticPsi22 {a b ω ε c2 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hε : ε.im = 0) (hc2 : c2.im = 0) :
    p2TOp (sexticPsi22 a b ω ε c2) = sexticPsi22 a b ω ε c2 := by
  simp only [sexticPsi22, p2TOp_smul, p2TOp_add, p2TOp_sub, p2TOp_sexticWord ha hb hω hε]
  simp [p2TOp_conj_real, *]
/-- Eigenvalue equation `H \Psi_{1,0} = E_1 \Psi_{1,0}` for `sexticF`. -/
theorem hamiltonianOp_sexticPsi10 (a b ω ε c1 : ℂ) : hamiltonianOp a (sexticF b ω ε)
    (sexticPsi10 a b ω ε c1) = energyLevel a 1 • sexticPsi10 a b ω ε c1 :=
  hamiltonianOp_psiEig _ _ _ _
/-- Jordan-chain relation `(H - E_1) \Psi_{1,1} = \Psi_{1,0}` for `sexticF`. -/
theorem jordan_sexticPsi11 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω ε c1 : ℂ) :
    (hamiltonianOp a (sexticF b ω ε) - energyLevel a 1 • (1 : Module.End ℂ SmoothPlane))
        (sexticPsi11 a b ω ε c1) = sexticPsi10 a b ω ε c1 := by
  rw [sexticPsi11_eq_poly, sexticPsi10, sexticF_eq_poly2346]
  exact jordan_polyPsi11 ha hb 0 _ _ c1
/-- Eigenvalue equation `H \Psi_{2,0} = E_2 \Psi_{2,0}` for `sexticF`. -/
theorem hamiltonianOp_sexticPsi20 (a b ω ε c2 : ℂ) : hamiltonianOp a (sexticF b ω ε)
    (sexticPsi20 a b ω ε c2) = energyLevel a 2 • sexticPsi20 a b ω ε c2 :=
  hamiltonianOp_psiEig _ _ _ _
/-- Jordan-chain relation `(H - E_2) \Psi_{2,1} = \Psi_{2,0}` for `sexticF`. -/
theorem jordan_sexticPsi21 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω ε c2 : ℂ) :
    (hamiltonianOp a (sexticF b ω ε) - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane))
        (sexticPsi21 a b ω ε c2) = sexticPsi20 a b ω ε c2 := by
  rw [sexticPsi21_eq_poly, sexticPsi20, sexticF_eq_poly2346]
  exact jordan_polyPsi21 ha hb 0 _ _ c2
/-- Jordan-chain relation `(H - E_2) \Psi_{2,2} = \Psi_{2,1}` for `sexticF`. -/
theorem jordan_sexticPsi22 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω ε c2 : ℂ) :
    (hamiltonianOp a (sexticF b ω ε) - energyLevel a 2 • (1 : Module.End ℂ SmoothPlane))
        (sexticPsi22 a b ω ε c2) = sexticPsi21 a b ω ε c2 := by
  rw [sexticPsi22_eq_poly, sexticPsi21_eq_poly, sexticF_eq_poly2346]
  exact jordan_polyPsi22 ha hb 0 _ _ c2 (Or.inl rfl)
/-- Indexed extended basis state `\Psi_{n,m}` (`n ∈ {1, 2}`, `m ≤ n`) for `sexticF`. -/
noncomputable def sexticState (a b ω ε c1 c2 : ℂ) (n m : ℕ) : SmoothPlane := match n, m with
  | 1, 0 => sexticPsi10 a b ω ε c1 | 1, 1 => sexticPsi11 a b ω ε c1
  | 2, 0 => sexticPsi20 a b ω ε c2 | 2, 1 => sexticPsi21 a b ω ε c2
  | 2, 2 => sexticPsi22 a b ω ε c2 | _, _ => 0
lemma sexticState_def (a b ω ε c1 c2 : ℂ) (n m : ℕ) :
    sexticState a b ω ε c1 c2 n m = match n, m with
  | 1, 0 => sexticPsi10 a b ω ε c1 | 1, 1 => sexticPsi11 a b ω ε c1
  | 2, 0 => sexticPsi20 a b ω ε c2 | 2, 1 => sexticPsi21 a b ω ε c2
  | 2, 2 => sexticPsi22 a b ω ε c2 | _, _ => 0 := by rfl
@[simp] lemma sexticState_10 (a b ω ε c1 c2 : ℂ) :
    sexticState a b ω ε c1 c2 1 0 = sexticPsi10 a b ω ε c1 := by rfl
@[simp] lemma sexticState_11 (a b ω ε c1 c2 : ℂ) :
    sexticState a b ω ε c1 c2 1 1 = sexticPsi11 a b ω ε c1 := by rfl
@[simp] lemma sexticState_20 (a b ω ε c1 c2 : ℂ) :
    sexticState a b ω ε c1 c2 2 0 = sexticPsi20 a b ω ε c2 := by rfl
@[simp] lemma sexticState_21 (a b ω ε c1 c2 : ℂ) :
    sexticState a b ω ε c1 c2 2 1 = sexticPsi21 a b ω ε c2 := by rfl
@[simp] lemma sexticState_22 (a b ω ε c1 c2 : ℂ) :
    sexticState a b ω ε c1 c2 2 2 = sexticPsi22 a b ω ε c2 := by rfl
private lemma sexticState_eq_poly (a b ω ε c1 c2 : ℂ) (n m : ℕ) :
    sexticState a b ω ε c1 c2 n m = polyState a b 0 (ω / 2) (ε / 3) c1 c2 n m := by
  rcases n with _ | _ | _ | n <;> rcases m with _ | _ | _ | m <;>
    simp only [sexticState, polyState, sexticPsi10, sexticPsi20, sexticF_eq_poly2346,
      sexticPsi11_eq_poly, sexticPsi21_eq_poly, sexticPsi22_eq_poly]
lemma isPolyGaussian_sexticState (a b ω ε c1 c2 : ℂ) (n m : ℕ) :
    IsPolyGaussian a (sexticF b ω ε) (sexticState a b ω ε c1 c2 n m) := by
  rcases n with _ | _ | _ | n <;> rcases m with _ | _ | _ | m <;> first
    | exact isPolyGaussian_sexticPsi10 _ _ _ _ _ | exact isPolyGaussian_sexticPsi11 _ _ _ _ _
    | exact isPolyGaussian_sexticPsi20 _ _ _ _ _ | exact isPolyGaussian_sexticPsi21 _ _ _ _ _
    | exact isPolyGaussian_sexticPsi22 _ _ _ _ _ | exact isPolyGaussian_zero _ _
theorem p2TOp_sexticState {a b ω ε c1 c2 : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hε : ε.im = 0) (hc1 : c1.im = 0) (hc2 : c2.im = 0) (n m : ℕ) :
    p2TOp (sexticState a b ω ε c1 c2 n m) = sexticState a b ω ε c1 c2 n m := by
  rcases n with _ | _ | _ | n <;> rcases m with _ | _ | _ | m <;> first
    | exact p2TOp_sexticPsi10 ha hb hω hε hc1 | exact p2TOp_sexticPsi11 ha hb hω hε hc1
    | exact p2TOp_sexticPsi20 ha hb hω hε hc2 | exact p2TOp_sexticPsi21 ha hb hω hε hc2
    | exact p2TOp_sexticPsi22 ha hb hω hε hc2 | (ext z; simp [sexticState])
/-- Full biorthogonality `polarBilinear \Psi_{n,m} \Psi_{n',m'} = \delta_{n,n'} \delta_{m,n-m'}`
for `n, n' ∈ {1, 2}` in the sextic anharmonic oscillator. -/
theorem polarBilinear_sexticState_biorthog {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω ε c1 c2 : ℂ)
    (hc1 : c1 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = 16 * a * b)
    (hc2 : c2 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 2)
    {n n' m m' : ℕ} (hn : n = 1 ∨ n = 2) (hn' : n' = 1 ∨ n' = 2) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarBilinear (sexticState a b ω ε c1 c2 n m) (sexticState a b ω ε c1 c2 n' m') =
      if n = n' ∧ m = n - m' then 1 else 0 := by
  rw [sexticState_eq_poly, sexticState_eq_poly]
  exact polarBilinear_polyState_biorthog ha hb 0 _ _ c1 c2 (Or.inl rfl) hc1 hc2 hn hn' hm hm'
/-- Full `P₂T`-pairing biorthogonality for `n, n' ∈ {1, 2}` in `sexticF` with real parameters. -/
theorem polarPairing_sexticState_biorthog {a b : ℂ} (ha : 0 < a.re) (ha_im : a.im = 0)
    (hb : b ≠ 0) (hb_im : b.im = 0) {ω ε c1 c2 : ℂ} (hω : ω.im = 0) (hε : ε.im = 0)
    (hc1_im : c1.im = 0) (hc2_im : c2.im = 0)
    (hc1 : c1 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = 16 * a * b)
    (hc2 : c2 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 2)
    {n n' m m' : ℕ} (hn : n = 1 ∨ n = 2) (hn' : n' = 1 ∨ n' = 2) (hm : m ≤ n) (hm' : m' ≤ n') :
    polarPairing (sexticState a b ω ε c1 c2 n m) (sexticState a b ω ε c1 c2 n' m') =
      if n = n' ∧ m = n - m' then 1 else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp
    (p2TOp_sexticState ha_im hb_im hω hε hc1_im hc2_im n m)]
  exact polarBilinear_sexticState_biorthog ha hb ω ε c1 c2 hc1 hc2 hn hn' hm hm'

/-- Joint satisfiability (non-vacuity) of all real-parameter and normalization hypotheses for
the cubic-quartic and sextic models. -/
theorem cubic_and_sextic_real_normCoeffs_exists :
    ∃ a b ε ω c1 c2 : ℂ, 0 < a.re ∧ a.im = 0 ∧ b ≠ 0 ∧ b.im = 0 ∧ ε.im = 0 ∧ ω.im = 0 ∧
      c1.im = 0 ∧ c2.im = 0 ∧ c1 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = 16 * a * b ∧
      c2 ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs1 : ((Real.sqrt (32 / Real.pi) : ℝ) : ℂ) ^ 2 = (32 / Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity)
  have hs2 : ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) ^ 2 = (2 / Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity)
  refine ⟨1, 1, 1, 1, ((Real.sqrt (32 / Real.pi) : ℝ) : ℂ),
    ((16 * Real.sqrt (2 / Real.pi) : ℝ) : ℂ), by norm_num, by simp, one_ne_zero, by simp,
    by simp, by simp, by simp, by simp, ?_, ?_⟩
  · rw [hs1]; field_simp [hpi]; norm_num
  · push_cast; rw [mul_pow, hs2]; field_simp [hpi]

end Papers.arxiv_2111_01617
