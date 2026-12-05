module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Elia, "On the Fiber Characters of
   $\mathbb F^*_{p^m}$ and related Polynomial Algebras", arXiv:2102.07411,
   https://arxiv.org/abs/2102.07411. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07411.ExampleGF9
public import Papers.arxiv_2102_07411.ExampleGF16
public import Papers.arxiv_2102_07411.Subalgebra

/-!
# Cyclotomic Evaluation over $\mathbb Q(\zeta_3)$, Structure Constants, and Partition Counterexample

This module formalizes the cyclotomic root-of-unity evaluation method over $\mathbb Q(\zeta_3)$
for recovering the structure constants of $\mathbb F_9$ ($n = 2$), the explicit identification of
`fiberConstZero` and `fiberStructConst` on all worked examples over $\mathbb F_9$ and
$\mathbb F_{16}$, and an unordered-partition counterexample on $\mathbb F_9$ ($n = 2$) showing
that a $3$-dimensional quotient subalgebra with the exact same multiplication table as the quadratic
character fibers need not arise from any order-$2$ multiplicative character, all proved under
standard Lean axioms.

## Main declarations

- **Cyclotomic evaluation over $\mathbb Q(\zeta_3)$ and linear-system recovery**:
  `Papers.arxiv_2102_07411.aeval_one_one_gf9_case1_q1`,
  `Papers.arxiv_2102_07411.aeval_one_one_gf9_case1_q2`,
  `Papers.arxiv_2102_07411.aeval_one_zeta3_gf9_case1_q1`,
  `Papers.arxiv_2102_07411.aeval_one_zeta3_gf9_case1_q2`,
  `Papers.arxiv_2102_07411.aeval_one_primitiveRootUnity_three_gf9_case1_q1`,
  `Papers.arxiv_2102_07411.aeval_one_primitiveRootUnity_three_gf9_case1_q2`,
  `Papers.arxiv_2102_07411.gf9_case1_cyclotomic_system_q1_mul_q1`,
  `Papers.arxiv_2102_07411.gf9_case1_cyclotomic_system_q1_mul_q2`,
  `Papers.arxiv_2102_07411.gf9_case1_cyclotomic_system_q2_mul_q2`,
  `Papers.arxiv_2102_07411.gf9_case1_q1_mul_q1_coeffs_iff`,
  `Papers.arxiv_2102_07411.gf9_case1_q1_mul_q2_coeffs_iff`,
  `Papers.arxiv_2102_07411.gf9_case1_q2_mul_q2_coeffs_iff`,
  `Papers.arxiv_2102_07411.gf9_case1_cyclotomic_method_structConst`.
- **Worked example structure constants (`fiberConstZero` and `fiberStructConst`)**:
  `Papers.arxiv_2102_07411.gf9_case1_structConst`,
  `Papers.arxiv_2102_07411.gf9_case2_structConst_q1_q1`,
  `Papers.arxiv_2102_07411.gf9_case2_structConst_q1_q2`,
  `Papers.arxiv_2102_07411.gf9_case2_structConst_q1_q3`,
  `Papers.arxiv_2102_07411.gf9_case2_structConst_q1_q4`,
  `Papers.arxiv_2102_07411.gf9_case2_structConst_q2_q3`,
  `Papers.arxiv_2102_07411.gf9_case2_structConst_q2_q4`,
  `Papers.arxiv_2102_07411.gf9_case2_structConst_q3_q4`,
  `Papers.arxiv_2102_07411.gf16_structConst_q1_q1`,
  `Papers.arxiv_2102_07411.gf16_structConst_q1_q2`,
  `Papers.arxiv_2102_07411.gf16_structConst_q1_q3`,
  `Papers.arxiv_2102_07411.gf16_structConst_q2_q2`,
  `Papers.arxiv_2102_07411.gf16_structConst_q2_q3`,
  `Papers.arxiv_2102_07411.gf16_structConst_q3_q3`.
- **Unordered-partition converse counterexample on $\mathbb F_9$ ($n = 2$)**:
  `Papers.arxiv_2102_07411.gf9_case1_unordered_partition_converse_counterexample`.
-/

public section

namespace Papers.arxiv_2102_07411

open scoped Papers.arxiv_2102_07411

/-! ### Cyclotomic evaluation over $\mathbb Q(\zeta_3)$ and linear-system recovery -/

section CyclotomicExample

/-- Evaluation $q_1(1, 1) = 4$ in any commutative $\mathbb Q$-algebra `K` for $\mathbb F_9$ with
$n = 2$. -/
theorem aeval_one_one_gf9_case1_q1 (K : Type*) [CommRing K] [Algebra ℚ K] :
    MvPolynomial.aeval (![1, 1] : Fin 2 → K)
      (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 0) = 4 := by
  rw [gf9_case1_q1]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Evaluation $q_2(1, 1) = 4$ in any commutative $\mathbb Q$-algebra `K` for $\mathbb F_9$ with
$n = 2$. -/
theorem aeval_one_one_gf9_case1_q2 (K : Type*) [CommRing K] [Algebra ℚ K] :
    MvPolynomial.aeval (![1, 1] : Fin 2 → K)
      (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1) = 4 := by
  rw [gf9_case1_q2]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma one_add_zeta3_add_sq {K : Type*} [CommRing K] [IsDomain K] {ζ₃ : K}
    (hζ₃ : IsPrimitiveRoot ζ₃ 3) : 1 + ζ₃ + ζ₃ ^ 2 = 0 := by
  simpa [Finset.sum_range_succ] using hζ₃.geom_sum_eq_zero (by decide)

/-- Evaluation $q_1(1, \zeta_3) = 1$ at any primitive cube root of unity $\zeta_3$ in a commutative
$\mathbb Q$-algebra domain `K` for $\mathbb F_9$ with $n = 2$. -/
theorem aeval_one_zeta3_gf9_case1_q1 {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K] {ζ₃ : K}
    (hζ₃ : IsPrimitiveRoot ζ₃ 3) :
    MvPolynomial.aeval (![1, ζ₃] : Fin 2 → K)
      (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 0) = 1 := by
  have hsum := one_add_zeta3_add_sq hζ₃
  rw [gf9_case1_q1]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination hsum

/-- Evaluation $q_2(1, \zeta_3) = -2$ at any primitive cube root of unity $\zeta_3$ in a
commutative $\mathbb Q$-algebra domain `K` for $\mathbb F_9$ with $n = 2$. -/
theorem aeval_one_zeta3_gf9_case1_q2 {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K] {ζ₃ : K}
    (hζ₃ : IsPrimitiveRoot ζ₃ 3) :
    MvPolynomial.aeval (![1, ζ₃] : Fin 2 → K)
      (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1) = -2 := by
  have hsum := one_add_zeta3_add_sq hζ₃
  rw [gf9_case1_q2]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination 2 * hsum

/-- Concrete complex evaluation $q_1(1, e^{2\pi i / 3}) = 1$ using `primitiveRootUnity 3`. -/
theorem aeval_one_primitiveRootUnity_three_gf9_case1_q1 :
    MvPolynomial.aeval (![1, primitiveRootUnity 3] : Fin 2 → ℂ)
      (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 0) = 1 :=
  aeval_one_zeta3_gf9_case1_q1 (isPrimitiveRoot_primitiveRootUnity (by decide : 0 < 3))

/-- Concrete complex evaluation $q_2(1, e^{2\pi i / 3}) = -2$ using `primitiveRootUnity 3`. -/
theorem aeval_one_primitiveRootUnity_three_gf9_case1_q2 :
    MvPolynomial.aeval (![1, primitiveRootUnity 3] : Fin 2 → ℂ)
      (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1) = -2 :=
  aeval_one_zeta3_gf9_case1_q2 (isPrimitiveRoot_primitiveRootUnity (by decide : 0 < 3))

/-- Linear-system recovery of $(c_{111}, c_{112}) = (1, 2)$ on $\mathbb F_9$ ($n = 2$) from the
evaluations of $q_1^2$ at $(1, 1)$ and $(1, \zeta_3)$. -/
theorem gf9_case1_cyclotomic_system_q1_mul_q1 (c₁₁₁ c₁₁₂ : ℚ) :
    (4 + 4 * c₁₁₁ + 4 * c₁₁₂ = 16 ∧ 4 + c₁₁₁ - 2 * c₁₁₂ = 1) ↔ c₁₁₁ = 1 ∧ c₁₁₂ = 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Linear-system recovery of $(c_{121}, c_{122}) = (2, 2)$ on $\mathbb F_9$ ($n = 2$) from the
evaluations of $q_1 q_2$ at $(1, 1)$ and $(1, \zeta_3)$. -/
theorem gf9_case1_cyclotomic_system_q1_mul_q2 (c₁₂₁ c₁₂₂ : ℚ) :
    (0 + 4 * c₁₂₁ + 4 * c₁₂₂ = 16 ∧ 0 + c₁₂₁ - 2 * c₁₂₂ = -2) ↔ c₁₂₁ = 2 ∧ c₁₂₂ = 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Linear-system recovery of $(c_{221}, c_{222}) = (2, 1)$ on $\mathbb F_9$ ($n = 2$) from the
evaluations of $q_2^2$ at $(1, 1)$ and $(1, \zeta_3)$. -/
theorem gf9_case1_cyclotomic_system_q2_mul_q2 (c₂₂₁ c₂₂₂ : ℚ) :
    (4 + 4 * c₂₂₁ + 4 * c₂₂₂ = 16 ∧ 4 + c₂₂₁ - 2 * c₂₂₂ = 4) ↔ c₂₂₁ = 2 ∧ c₂₂₂ = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

private lemma pow_three_one_one : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℂ) i ^ 3 = 1 := by
  intro i; fin_cases i <;> simp

private lemma pow_three_one_zeta3 :
    ∀ i : Fin 2, (![1, primitiveRootUnity 3] : Fin 2 → ℂ) i ^ 3 = 1 := by
  intro i
  fin_cases i
  · simp
  · simp

private lemma eval_B_one_one :
    charPolyQuotientEval (![1, 1] : Fin 2 → ℂ) pow_three_one_one
      (fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1) = 4 ∧
    charPolyQuotientEval (![1, 1] : Fin 2 → ℂ) pow_three_one_one
      (fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 2) = 4 := by
  refine ⟨?_, ?_⟩
  · change charPolyQuotientEval _ _ (fiberBasisQuot _ _ _ _ _ (0 : Fin 2).succ) = 4
    rw [fiberBasisQuot_succ, charPolyQuotientEval_mk, aeval_one_one_gf9_case1_q1]
  · change charPolyQuotientEval _ _ (fiberBasisQuot _ _ _ _ _ (1 : Fin 2).succ) = 4
    rw [fiberBasisQuot_succ, charPolyQuotientEval_mk, aeval_one_one_gf9_case1_q2]

private lemma eval_B_one_zeta3 :
    charPolyQuotientEval (![1, primitiveRootUnity 3] : Fin 2 → ℂ) pow_three_one_zeta3
      (fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1) = 1 ∧
    charPolyQuotientEval (![1, primitiveRootUnity 3] : Fin 2 → ℂ) pow_three_one_zeta3
      (fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 2) = -2 := by
  refine ⟨?_, ?_⟩
  · change charPolyQuotientEval _ _ (fiberBasisQuot _ _ _ _ _ (0 : Fin 2).succ) = 1
    rw [fiberBasisQuot_succ, charPolyQuotientEval_mk,
      aeval_one_primitiveRootUnity_three_gf9_case1_q1]
  · change charPolyQuotientEval _ _ (fiberBasisQuot _ _ _ _ _ (1 : Fin 2).succ) = -2
    rw [fiberBasisQuot_succ, charPolyQuotientEval_mk,
      aeval_one_primitiveRootUnity_three_gf9_case1_q2]

private lemma eval_quot_eq_cyclotomic_pair {x : CharPolyQuotient 3 2} {v₀ v₁ c₀ c₁ c₂ : ℚ}
    (hv₀ : charPolyQuotientEval (![1, 1] : Fin 2 → ℂ) pow_three_one_one x = v₀)
    (hv₁ : charPolyQuotientEval (![1, primitiveRootUnity 3] : Fin 2 → ℂ)
      pow_three_one_zeta3 x = v₁)
    (hx : x = algebraMap ℚ (CharPolyQuotient 3 2) c₀ +
      c₁ • fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 1 +
      c₂ • fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two 2) :
    c₀ + 4 * c₁ + 4 * c₂ = v₀ ∧ c₀ + c₁ - 2 * c₂ = v₁ := by
  have h0 := congrArg (charPolyQuotientEval (![1, 1] : Fin 2 → ℂ) pow_three_one_one) hx
  have h1 := congrArg
    (charPolyQuotientEval (![1, primitiveRootUnity 3] : Fin 2 → ℂ) pow_three_one_zeta3) hx
  rw [hv₀, map_add, map_add, AlgHom.commutes, map_smul, map_smul,
    eval_B_one_one.1, eval_B_one_one.2] at h0
  rw [hv₁, map_add, map_add, AlgHom.commutes, map_smul, map_smul,
    eval_B_one_zeta3.1, eval_B_one_zeta3.2] at h1
  simp only [Algebra.smul_def, eq_ratCast] at h0 h1
  have h0c : ((c₀ + 4 * c₁ + 4 * c₂ : ℚ) : ℂ) = (v₀ : ℂ) := by push_cast; linear_combination -h0
  have h1c : ((c₀ + c₁ - 2 * c₂ : ℚ) : ℂ) = (v₁ : ℂ) := by push_cast; linear_combination -h1
  exact ⟨Rat.cast_injective h0c, Rat.cast_injective h1c⟩

/-- End-to-end quotient characterization of the structure constants $(c_{111}, c_{112}) = (1, 2)$
for $q_1^2$ in `CharPolyQuotient 3 2` proved via `charPolyQuotientEval` at $(1, 1)$ and
$(1, e^{2\pi i / 3})$. -/
theorem gf9_case1_q1_mul_q1_coeffs_iff (c₁₁₁ c₁₁₂ : ℚ) :
    let B := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two
    B 1 * B 1 = 4 + c₁₁₁ • B 1 + c₁₁₂ • B 2 ↔ c₁₁₁ = 1 ∧ c₁₁₂ = 2 := by
  intro B
  constructor
  · intro h
    have hv₀ : charPolyQuotientEval (![1, 1] : Fin 2 → ℂ) pow_three_one_one (B 1 * B 1) =
        (16 : ℚ) := by
      rw [map_mul, eval_B_one_one.1]; norm_num
    have hv₁ : charPolyQuotientEval (![1, primitiveRootUnity 3] : Fin 2 → ℂ)
        pow_three_one_zeta3 (B 1 * B 1) = (1 : ℚ) := by
      rw [map_mul, eval_B_one_zeta3.1]; norm_num
    have hsys := eval_quot_eq_cyclotomic_pair (c₀ := 4) hv₀ hv₁ (by simpa [map_ofNat] using h)
    exact (gf9_case1_cyclotomic_system_q1_mul_q1 c₁₁₁ c₁₁₂).mp hsys
  · rintro ⟨rfl, rfl⟩
    dsimp only [B]
    rw [one_smul, two_smul]
    linear_combination gf9_case1_q1_mul_q1

/-- End-to-end quotient characterization of the structure constants $(c_{121}, c_{122}) = (2, 2)$
for $q_1 q_2$ in `CharPolyQuotient 3 2` proved via `charPolyQuotientEval` at $(1, 1)$ and
$(1, e^{2\pi i / 3})$. -/
theorem gf9_case1_q1_mul_q2_coeffs_iff (c₁₂₁ c₁₂₂ : ℚ) :
    let B := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two
    B 1 * B 2 = 0 + c₁₂₁ • B 1 + c₁₂₂ • B 2 ↔ c₁₂₁ = 2 ∧ c₁₂₂ = 2 := by
  intro B
  constructor
  · intro h
    have hv₀ : charPolyQuotientEval (![1, 1] : Fin 2 → ℂ) pow_three_one_one (B 1 * B 2) =
        (16 : ℚ) := by
      rw [map_mul, eval_B_one_one.1, eval_B_one_one.2]; norm_num
    have hv₁ : charPolyQuotientEval (![1, primitiveRootUnity 3] : Fin 2 → ℂ)
        pow_three_one_zeta3 (B 1 * B 2) = (-2 : ℚ) := by
      rw [map_mul, eval_B_one_zeta3.1, eval_B_one_zeta3.2]; norm_num
    have hsys := eval_quot_eq_cyclotomic_pair (c₀ := 0) hv₀ hv₁ (by simpa [map_zero] using h)
    exact (gf9_case1_cyclotomic_system_q1_mul_q2 c₁₂₁ c₁₂₂).mp hsys
  · rintro ⟨rfl, rfl⟩
    dsimp only [B]
    rw [two_smul, two_smul]
    linear_combination gf9_case1_q1_mul_q2

/-- End-to-end quotient characterization of the structure constants $(c_{221}, c_{222}) = (2, 1)$
for $q_2^2$ in `CharPolyQuotient 3 2` proved via `charPolyQuotientEval` at $(1, 1)$ and
$(1, e^{2\pi i / 3})$. -/
theorem gf9_case1_q2_mul_q2_coeffs_iff (c₂₂₁ c₂₂₂ : ℚ) :
    let B := fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two
    B 2 * B 2 = 4 + c₂₂₁ • B 1 + c₂₂₂ • B 2 ↔ c₂₂₁ = 2 ∧ c₂₂₂ = 1 := by
  intro B
  constructor
  · intro h
    have hv₀ : charPolyQuotientEval (![1, 1] : Fin 2 → ℂ) pow_three_one_one (B 2 * B 2) =
        (16 : ℚ) := by
      rw [map_mul, eval_B_one_one.2]; norm_num
    have hv₁ : charPolyQuotientEval (![1, primitiveRootUnity 3] : Fin 2 → ℂ)
        pow_three_one_zeta3 (B 2 * B 2) = (4 : ℚ) := by
      rw [map_mul, eval_B_one_zeta3.2]; norm_num
    have hsys := eval_quot_eq_cyclotomic_pair (c₀ := 4) hv₀ hv₁ (by simpa [map_ofNat] using h)
    exact (gf9_case1_cyclotomic_system_q2_mul_q2 c₂₂₁ c₂₂₂).mp hsys
  · rintro ⟨rfl, rfl⟩
    dsimp only [B]
    rw [two_smul, one_smul]
    linear_combination gf9_case1_q2_mul_q2

private lemma gf9_case1_cyclotomic_eqs {ζ : CyclotomicField 3 ℚ}
    (hζ : IsPrimitiveRoot ζ 3) (i j : Fin 2) (v₀ v₁ : ℚ)
    (hv₀ : MvPolynomial.aeval (![1, 1] : Fin 2 → CyclotomicField 3 ℚ)
        (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two i) *
      MvPolynomial.aeval (![1, 1] : Fin 2 → CyclotomicField 3 ℚ)
        (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two j) =
      (v₀ : CyclotomicField 3 ℚ))
    (hv₁ : MvPolynomial.aeval (![1, ζ] : Fin 2 → CyclotomicField 3 ℚ)
        (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two i) *
      MvPolynomial.aeval (![1, ζ] : Fin 2 → CyclotomicField 3 ℚ)
        (fiberCharPoly 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two j) =
      (v₁ : CyclotomicField 3 ℚ)) :
    (fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_two i j : ℚ) +
        4 * (fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two i j 0 : ℚ) +
        4 * (fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two i j 1 : ℚ) = v₀ ∧
      (fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_two i j : ℚ) +
        (fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two i j 0 : ℚ) -
        2 * (fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two i j 1 : ℚ) = v₁ := by
  have hfun0 : (fun r : Fin 2 ↦ ζ ^ (![0, 0] : Fin 2 → ℕ) r) = ![1, 1] := by
    ext r; fin_cases r <;> simp
  have hfun1 : (fun r : Fin 2 ↦ ζ ^ (![0, 1] : Fin 2 → ℕ) r) = ![1, ζ] := by
    ext r; fin_cases r <;> simp
  have e0 := eval_cyclotomicField_powers_eq_zero 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two
    hζ ![0, 0] i j
  have e1 := eval_cyclotomicField_powers_eq_zero 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_two
    hζ ![0, 1] i j
  rw [hfun0, Fin.sum_univ_two, aeval_one_one_gf9_case1_q1 (CyclotomicField 3 ℚ),
    aeval_one_one_gf9_case1_q2 (CyclotomicField 3 ℚ), hv₀] at e0
  rw [hfun1, Fin.sum_univ_two, aeval_one_zeta3_gf9_case1_q1 hζ,
    aeval_one_zeta3_gf9_case1_q2 hζ, hv₁] at e1
  have hcast : Function.Injective (Rat.cast : ℚ → CyclotomicField 3 ℚ) := Rat.cast_injective
  refine ⟨hcast ?_, hcast ?_⟩
  · push_cast; linear_combination e0
  · push_cast; linear_combination e1

private lemma structConst_vec_two_eq {c : Fin 2 → ℤ} {a b : ℚ} {a' b' : ℤ}
    (h0 : (c 0 : ℚ) = a) (h1 : (c 1 : ℚ) = b)
    (ha : a = (a' : ℚ)) (hb : b = (b' : ℚ)) : c = ![a', b'] := by
  ext k
  fin_cases k
  · exact Int.cast_injective (h0.trans ha)
  · exact Int.cast_injective (h1.trans hb)

/-- Derivation of all structure constants `(1, 2)`, `(2, 2)`, and `(2, 1)` on $\mathbb F_9$
($n = 2$) directly via `eval_cyclotomicField_powers_eq_zero` over `CyclotomicField 3 ℚ`. -/
theorem gf9_case1_cyclotomic_method_structConst :
    fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two 0 0 = ![1, 2] ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two 0 1 = ![2, 2] ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two 1 1 = ![2, 1] := by
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension 3 ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton 3) (by decide)
  have hp3 : Odd 3 := by decide
  have hs_even : Even ((Nat.card GF9 - 1) / 2) := by rw [natCard_gf9]; decide
  have hc00 : (fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_two 0 0 : ℚ) = 4 := by
    rw [fiberConstZero_self_of_odd_prime_even_quot (p := 3) gf9Gen gf9Gen_zpowers gf9_dvd_two
      hp3 hs_even 0, natCard_gf9]
    norm_num
  have hc01 : (fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_two 0 1 : ℚ) = 0 := by
    rw [fiberConstZero_of_ne_of_odd_prime_even_quot (p := 3) gf9Gen gf9Gen_zpowers gf9_dvd_two
      hp3 hs_even (by decide), Int.cast_zero]
  have hc11 : (fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_two 1 1 : ℚ) = 4 := by
    rw [fiberConstZero_self_of_odd_prime_even_quot (p := 3) gf9Gen gf9Gen_zpowers gf9_dvd_two
      hp3 hs_even 1, natCard_gf9]
    norm_num
  obtain ⟨h00a, h00b⟩ := gf9_case1_cyclotomic_eqs hζ 0 0 16 1
    (by rw [aeval_one_one_gf9_case1_q1]; norm_num)
    (by rw [aeval_one_zeta3_gf9_case1_q1 hζ]; norm_num)
  obtain ⟨h01a, h01b⟩ := gf9_case1_cyclotomic_eqs hζ 0 1 16 (-2)
    (by rw [aeval_one_one_gf9_case1_q1, aeval_one_one_gf9_case1_q2]; norm_num)
    (by rw [aeval_one_zeta3_gf9_case1_q1 hζ, aeval_one_zeta3_gf9_case1_q2 hζ]; norm_num)
  obtain ⟨h11a, h11b⟩ := gf9_case1_cyclotomic_eqs hζ 1 1 16 4
    (by rw [aeval_one_one_gf9_case1_q2]; norm_num)
    (by rw [aeval_one_zeta3_gf9_case1_q2 hζ]; norm_num)
  rw [hc00] at h00a h00b
  rw [hc01] at h01a h01b
  rw [hc11] at h11a h11b
  obtain ⟨s00_0, s00_1⟩ := (gf9_case1_cyclotomic_system_q1_mul_q1 _ _).mp ⟨h00a, h00b⟩
  obtain ⟨s01_0, s01_1⟩ := (gf9_case1_cyclotomic_system_q1_mul_q2 _ _).mp ⟨h01a, h01b⟩
  obtain ⟨s11_0, s11_1⟩ := (gf9_case1_cyclotomic_system_q2_mul_q2 _ _).mp ⟨h11a, h11b⟩
  refine ⟨?_, ?_, ?_⟩
  · exact structConst_vec_two_eq s00_0 s00_1 (by norm_num) (by norm_num)
  · exact structConst_vec_two_eq s01_0 s01_1 (by norm_num) (by norm_num)
  · exact structConst_vec_two_eq s11_0 s11_1 (by norm_num) (by norm_num)

end CyclotomicExample

/-! ### Identification of `fiberConstZero` and `fiberStructConst` on $\mathbb F_9$ and
$\mathbb F_{16}$ -/

section WorkedExampleStructureConstants

private lemma structConst_eq_of_quot_two {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {hn : 2 ∣ Nat.card F - 1} (i j : Fin 2)
    (c₀ c₁ c₂ : ℤ)
    (h : fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      (c₀ : CharPolyQuotient p m) +
        (c₁ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 1 +
        (c₂ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 2) :
    fiberConstZero γ hγ hn i j = c₀ ∧ fiberStructConst γ hγ hn i j = ![c₁, c₂] := by
  have heq : fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      (c₀ : CharPolyQuotient p m) +
        ∑ k : Fin 2, (![c₁, c₂] k : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn k.succ := by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_assoc]
    exact h
  obtain ⟨h0, hk⟩ := eq_int_fiberConstZero_and_fiberStructConst_of_eq p γ hγ hm hn heq
  exact ⟨h0.symm, funext fun k ↦ (hk k).symm⟩

private lemma structConst_eq_of_quot_three {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {hn : 3 ∣ Nat.card F - 1} (i j : Fin 3)
    {i' j' : Fin 4} (c₀ c₁ c₂ c₃ : ℤ)
    (h : fiberBasisQuot p γ hγ hm hn i' * fiberBasisQuot p γ hγ hm hn j' =
      (c₀ : CharPolyQuotient p m) +
        (c₁ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 1 +
        (c₂ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 2 +
        (c₃ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 3)
    (hi : i.succ = i' := by rfl) (hj : j.succ = j' := by rfl) :
    fiberConstZero γ hγ hn i j = c₀ ∧ fiberStructConst γ hγ hn i j = ![c₁, c₂, c₃] := by
  have heq : fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      (c₀ : CharPolyQuotient p m) +
        ∑ k : Fin 3,
          (![c₁, c₂, c₃] k : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn k.succ := by
    rw [hi, hj, Fin.sum_univ_three, show (0 : Fin 3).succ = 1 from rfl,
      show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h
  obtain ⟨h0, hk⟩ := eq_int_fiberConstZero_and_fiberStructConst_of_eq p γ hγ hm hn heq
  exact ⟨h0.symm, funext fun k ↦ (hk k).symm⟩

private lemma structConst_eq_of_quot_four {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {hn : 4 ∣ Nat.card F - 1} (i j : Fin 4)
    {i' j' : Fin 5} (c₀ c₁ c₂ c₃ c₄ : ℤ)
    (h : fiberBasisQuot p γ hγ hm hn i' * fiberBasisQuot p γ hγ hm hn j' =
      (c₀ : CharPolyQuotient p m) +
        (c₁ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 1 +
        (c₂ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 2 +
        (c₃ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 3 +
        (c₄ : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn 4)
    (hi : i.succ = i' := by rfl) (hj : j.succ = j' := by rfl) :
    fiberConstZero γ hγ hn i j = c₀ ∧ fiberStructConst γ hγ hn i j = ![c₁, c₂, c₃, c₄] := by
  have heq : fiberBasisQuot p γ hγ hm hn i.succ * fiberBasisQuot p γ hγ hm hn j.succ =
      (c₀ : CharPolyQuotient p m) +
        ∑ k : Fin 4,
          (![c₁, c₂, c₃, c₄] k : CharPolyQuotient p m) * fiberBasisQuot p γ hγ hm hn k.succ := by
    rw [hi, hj, Fin.sum_univ_four, show (0 : Fin 4).succ = 1 from rfl,
      show (1 : Fin 4).succ = 2 from rfl, show (2 : Fin 4).succ = 3 from rfl,
      show (3 : Fin 4).succ = 4 from rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h
  obtain ⟨h0, hk⟩ := eq_int_fiberConstZero_and_fiberStructConst_of_eq p γ hγ hm hn heq
  exact ⟨h0.symm, funext fun k ↦ (hk k).symm⟩

/-- Complete identification of `fiberConstZero` and `fiberStructConst` on $\mathbb F_9$ for
$n = 2$ (`[4, 1, 2]`, `[0, 2, 2]`, and `[4, 2, 1]`). -/
theorem gf9_case1_structConst :
    (fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_two 0 0 = 4 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two 0 0 = ![1, 2]) ∧
    (fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_two 0 1 = 0 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two 0 1 = ![2, 2]) ∧
    (fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_two 1 1 = 4 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_two 1 1 = ![2, 1]) :=
  ⟨structConst_eq_of_quot_two gf9Gen gf9Gen_zpowers gf9_finrank 0 0 4 1 2
      (by simpa using gf9_case1_q1_mul_q1),
    structConst_eq_of_quot_two gf9Gen gf9Gen_zpowers gf9_finrank 0 1 0 2 2
      (by simpa using gf9_case1_q1_mul_q2),
    structConst_eq_of_quot_two gf9Gen gf9Gen_zpowers gf9_finrank 1 1 4 2 1
      (by simpa using gf9_case1_q2_mul_q2)⟩

/-- Structure constants `[2, 1, 0, 0, 0]` for $q_1^2$ on $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_structConst_q1_q1 :
    fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_four 0 0 = 2 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 0 0 = ![1, 0, 0, 0] :=
  structConst_eq_of_quot_four gf9Gen gf9Gen_zpowers gf9_finrank 0 0 2 1 0 0 0
    (i' := 1) (j' := 1) (by linear_combination gf9_case2_q1_mul_q1)

/-- Structure constants `[0, 0, 0, 1, 1]` for $q_1 q_2$ on $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_structConst_q1_q2 :
    fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_four 0 1 = 0 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 0 1 = ![0, 0, 1, 1] :=
  structConst_eq_of_quot_four gf9Gen gf9Gen_zpowers gf9_finrank 0 1 0 0 0 1 1
    (i' := 1) (j' := 2) (by linear_combination gf9_case2_q1_mul_q2)

/-- Structure constants `[0, 0, 1, 0, 1]` for $q_1 q_3$ on $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_structConst_q1_q3 :
    fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_four 0 2 = 0 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 0 2 = ![0, 1, 0, 1] :=
  structConst_eq_of_quot_four gf9Gen gf9Gen_zpowers gf9_finrank 0 2 0 0 1 0 1
    (i' := 1) (j' := 3) (by linear_combination gf9_case2_q1_mul_q3)

/-- Structure constants `[0, 0, 1, 1, 0]` for $q_1 q_4$ on $\mathbb F_9$ with $n = 4$. -/
theorem gf9_case2_structConst_q1_q4 :
    fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_four 0 3 = 0 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 0 3 = ![0, 1, 1, 0] :=
  structConst_eq_of_quot_four gf9Gen gf9Gen_zpowers gf9_finrank 0 3 0 0 1 1 0
    (i' := 1) (j' := 4) (by linear_combination gf9_case2_q1_mul_q4)

/-- On $\mathbb F_9$ with $n = 4$, the structure constants for $q_2 q_3$ (`(1, 2)`) equal
`(0, ![1, 0, 0, 1])`, rather than `![0, 1, 0, 1]`. -/
theorem gf9_case2_structConst_q2_q3 :
    fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_four 1 2 = 0 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 1 2 = ![1, 0, 0, 1] ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 1 2 ≠ ![0, 1, 0, 1] := by
  obtain ⟨h0, hc⟩ := structConst_eq_of_quot_four gf9Gen gf9Gen_zpowers gf9_finrank 1 2 0 1 0 0 1
    (i' := 2) (j' := 3) (by linear_combination gf9_case2_q2_mul_q3)
  exact ⟨h0, hc, fun hbad ↦ by simpa using congrFun (hc.symm.trans hbad) 0⟩

/-- On $\mathbb F_9$ with $n = 4$, the structure constants for $q_2 q_4$ (`(1, 3)`) equal
`(0, ![1, 0, 1, 0])`, rather than `![0, 1, 1, 0]`. -/
theorem gf9_case2_structConst_q2_q4 :
    fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_four 1 3 = 0 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 1 3 = ![1, 0, 1, 0] ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 1 3 ≠ ![0, 1, 1, 0] := by
  obtain ⟨h0, hc⟩ := structConst_eq_of_quot_four gf9Gen gf9Gen_zpowers gf9_finrank 1 3 0 1 0 1 0
    (i' := 2) (j' := 4) (by linear_combination gf9_case2_q2_mul_q4)
  exact ⟨h0, hc, fun hbad ↦ by simpa using congrFun (hc.symm.trans hbad) 0⟩

/-- On $\mathbb F_9$ with $n = 4$, the structure constants for $q_3 q_4$ (`(2, 3)`) equal
`(0, ![1, 1, 0, 0])`, rather than `![0, 1, 1, 0]`. -/
theorem gf9_case2_structConst_q3_q4 :
    fiberConstZero gf9Gen gf9Gen_zpowers gf9_dvd_four 2 3 = 0 ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 2 3 = ![1, 1, 0, 0] ∧
      fiberStructConst gf9Gen gf9Gen_zpowers gf9_dvd_four 2 3 ≠ ![0, 1, 1, 0] := by
  obtain ⟨h0, hc⟩ := structConst_eq_of_quot_four gf9Gen gf9Gen_zpowers gf9_finrank 2 3 0 1 1 0 0
    (i' := 3) (j' := 4) (by linear_combination gf9_case2_q3_mul_q4)
  exact ⟨h0, hc, fun hbad ↦ by simpa using congrFun (hc.symm.trans hbad) 0⟩

/-- Structure constants `[5, 0, 2, 2]` for $q_1^2$ on $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_structConst_q1_q1 :
    fiberConstZero gf16Gen gf16Gen_zpowers gf16_dvd_three 0 0 = 5 ∧
      fiberStructConst gf16Gen gf16Gen_zpowers gf16_dvd_three 0 0 = ![0, 2, 2] :=
  structConst_eq_of_quot_three gf16Gen gf16Gen_zpowers gf16_finrank 0 0 5 0 2 2
    (i' := 1) (j' := 1) (by linear_combination gf16_q1_mul_q1)

/-- Structure constants `[0, 2, 2, 1]` for $q_1 q_2$ on $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_structConst_q1_q2 :
    fiberConstZero gf16Gen gf16Gen_zpowers gf16_dvd_three 0 1 = 0 ∧
      fiberStructConst gf16Gen gf16Gen_zpowers gf16_dvd_three 0 1 = ![2, 2, 1] :=
  structConst_eq_of_quot_three gf16Gen gf16Gen_zpowers gf16_finrank 0 1 0 2 2 1
    (i' := 1) (j' := 2) (by linear_combination gf16_q1_mul_q2)

/-- Structure constants `[0, 2, 1, 2]` for $q_1 q_3$ on $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_structConst_q1_q3 :
    fiberConstZero gf16Gen gf16Gen_zpowers gf16_dvd_three 0 2 = 0 ∧
      fiberStructConst gf16Gen gf16Gen_zpowers gf16_dvd_three 0 2 = ![2, 1, 2] :=
  structConst_eq_of_quot_three gf16Gen gf16Gen_zpowers gf16_finrank 0 2 0 2 1 2
    (i' := 1) (j' := 3) (by linear_combination gf16_q1_mul_q3)

/-- Structure constants `[5, 2, 0, 2]` for $q_2^2$ on $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_structConst_q2_q2 :
    fiberConstZero gf16Gen gf16Gen_zpowers gf16_dvd_three 1 1 = 5 ∧
      fiberStructConst gf16Gen gf16Gen_zpowers gf16_dvd_three 1 1 = ![2, 0, 2] :=
  structConst_eq_of_quot_three gf16Gen gf16Gen_zpowers gf16_finrank 1 1 5 2 0 2
    (i' := 2) (j' := 2) (by linear_combination gf16_q2_mul_q2)

/-- Structure constants `[0, 1, 2, 2]` for $q_2 q_3$ on $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_structConst_q2_q3 :
    fiberConstZero gf16Gen gf16Gen_zpowers gf16_dvd_three 1 2 = 0 ∧
      fiberStructConst gf16Gen gf16Gen_zpowers gf16_dvd_three 1 2 = ![1, 2, 2] :=
  structConst_eq_of_quot_three gf16Gen gf16Gen_zpowers gf16_finrank 1 2 0 1 2 2
    (i' := 2) (j' := 3) (by linear_combination gf16_q2_mul_q3)

/-- Structure constants `[5, 2, 2, 0]` for $q_3^2$ on $\mathbb F_{16}$ with $n = 3$. -/
theorem gf16_structConst_q3_q3 :
    fiberConstZero gf16Gen gf16Gen_zpowers gf16_dvd_three 2 2 = 5 ∧
      fiberStructConst gf16Gen gf16Gen_zpowers gf16_dvd_three 2 2 = ![2, 2, 0] :=
  structConst_eq_of_quot_three gf16Gen gf16Gen_zpowers gf16_finrank 2 2 5 2 2 0
    (i' := 3) (j' := 3) (by linear_combination gf16_q3_mul_q3)

end WorkedExampleStructureConstants

/-! ### Unordered-partition converse counterexample on $\mathbb F_9$ ($n = 2$) -/

section UnorderedPartitionCounterexample

private lemma charPolyQuotientMk_sum_union_eq {U S T : Set GF9} (hU : U = S ∪ T)
    (hdisj : Disjoint S T) :
    charPolyQuotientMk 3 2
        (∑ β ∈ U.toFinite.toFinset, elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank β) =
      charPolyQuotientMk 3 2
          (∑ β ∈ S.toFinite.toFinset, elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank β) +
        charPolyQuotientMk 3 2
          (∑ β ∈ T.toFinite.toFinset, elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank β) := by
  classical
  subst hU
  have hfin_disj : Disjoint S.toFinite.toFinset T.toFinite.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    exact Set.disjoint_left.mp hdisj (by simpa using hxS) (by simpa using hxT)
  have hunion : (S ∪ T).toFinite.toFinset = S.toFinite.toFinset ∪ T.toFinite.toFinset := by
    ext x; simp
  rw [hunion, Finset.sum_union hfin_disj, map_add]

/-- Partitioning $\mathbb F_9^\times$ into $B_1 = \{1, 2, \alpha, 2\alpha\}$ and
$B_2 = \{1 + 2\alpha, 2 + \alpha, 2 + 2\alpha, 1 + \alpha\}$ yields two $4$-element sets whose
characteristic polynomials $p_1, p_2 \in \mathrm{CharPolyQuotient}\ 3\ 2$ are $\mathbb Q$-linearly
independent with $1$ and satisfy the exact order-$2$ fiber multiplication table (`[4, 1, 2]`,
`[0, 2, 2]`, `[4, 2, 1]`), yet neither $B_1$ nor $B_2$ is the kernel of any order-$2$
multiplicative character $\chi : \mathbb F_9 \to \mathbb C$. -/
theorem gf9_case1_unordered_partition_converse_counterexample :
    let B₁ : Set GF9 := {1, 2, gf9Root, 2 * gf9Root}
    let B₂ : Set GF9 := {1 + 2 * gf9Root, 2 + gf9Root, 2 + 2 * gf9Root, 1 + gf9Root}
    let p₁ : CharPolyQuotient 3 2 :=
      charPolyQuotientMk 3 2
        (∑ β ∈ B₁.toFinite.toFinset, elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank β)
    let p₂ : CharPolyQuotient 3 2 :=
      charPolyQuotientMk 3 2
        (∑ β ∈ B₂.toFinite.toFinset, elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank β)
    (Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = ({0} : Set GF9)ᶜ ∧ B₁.ncard = 4 ∧ B₂.ncard = 4) ∧
      LinearIndependent ℚ ![1, p₁, p₂] ∧
      (p₁ * p₁ = 4 + 1 * p₁ + 2 * p₂ ∧
        p₁ * p₂ = 0 + 2 * p₁ + 2 * p₂ ∧
        p₂ * p₂ = 4 + 2 * p₁ + 1 * p₂) ∧
      ¬ ∃ χ : MulChar GF9 ℂ, orderOf χ = 2 ∧
        ({β : GF9 | β ≠ 0 ∧ χ β = 1} = B₁ ∨ {β : GF9 | β ≠ 0 ∧ χ β = 1} = B₂) := by
  intro B₁ B₂ p₁ p₂
  let A : Fin 4 → Set GF9 := charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four
  let B' : Fin 5 → CharPolyQuotient 3 2 :=
    fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four
  have hB₁_eq : B₁ = A 0 ∪ A 1 := by
    dsimp only [B₁, A]
    rw [gf9_case2_charFiber_zero, gf9_case2_charFiber_one]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hB₂_eq : B₂ = A 2 ∪ A 3 := by
    dsimp only [B₂, A]
    rw [gf9_case2_charFiber_two, gf9_case2_charFiber_three]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hdisj_A : Pairwise (Function.onFun Disjoint A) :=
    pairwise_disjoint_charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four
  have hdisj : Disjoint B₁ B₂ := by
    rw [hB₁_eq, hB₂_eq]
    refine Disjoint.union_left (Disjoint.union_right (hdisj_A (by decide)) (hdisj_A (by decide)))
      (Disjoint.union_right (hdisj_A (by decide)) (hdisj_A (by decide)))
  have hunion : B₁ ∪ B₂ = ({0} : Set GF9)ᶜ := by
    rw [hB₁_eq, hB₂_eq, ← iUnion_charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false]
    tauto
  have hcard_A (k : Fin 4) : (A k).ncard = 2 := by
    rw [ncard_charFiber gf9Gen gf9Gen_zpowers gf9_dvd_four k, natCard_gf9]; decide
  have hcard₁ : B₁.ncard = 4 := by
    rw [hB₁_eq, Set.ncard_union_eq (hdisj_A (by decide)) (Set.toFinite _) (Set.toFinite _),
      hcard_A 0, hcard_A 1]
  have hcard₂ : B₂.ncard = 4 := by
    rw [hB₂_eq, Set.ncard_union_eq (hdisj_A (by decide)) (Set.toFinite _) (Set.toFinite _),
      hcard_A 2, hcard_A 3]
  have hsucc (k : Fin 4) :
      charPolyQuotientMk 3 2
          (∑ β ∈ (A k).toFinite.toFinset, elemMonomial 3 gf9Gen gf9Gen_zpowers gf9_finrank β) =
        B' k.succ := by
    dsimp only [B', A]
    rw [← fiberCharPoly_eq_sum_toFinset, fiberBasisQuot_succ]
  have hp₁ : p₁ = B' 1 + B' 2 := by
    dsimp only [p₁]
    rw [charPolyQuotientMk_sum_union_eq hB₁_eq (hdisj_A (by decide)), hsucc 0, hsucc 1]
    rfl
  have hp₂ : p₂ = B' 3 + B' 4 := by
    dsimp only [p₂]
    rw [charPolyQuotientMk_sum_union_eq hB₂_eq (hdisj_A (by decide)), hsucc 2, hsucc 3]
    rfl
  refine ⟨⟨hdisj, hunion, hcard₁, hcard₂⟩, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hB0 : (1 : CharPolyQuotient 3 2) = B' 0 := (fiberBasisQuot_zero 3 gf9Gen gf9Gen_zpowers
      gf9_finrank gf9_dvd_four).symm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hc
    rw [hB0, hp₁, hp₂, smul_add, smul_add] at hc
    let d : Fin 5 → ℚ := ![c 0, c 1, c 1, c 2, c 2]
    have hdsum : ∑ j : Fin 5, d j • B' j = 0 := by
      rw [Fin.sum_univ_five]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hc
    have hd := Fintype.linearIndependent_iff.mp
      (linearIndependent_fiberBasisQuot 3 gf9Gen gf9Gen_zpowers gf9_finrank gf9_dvd_four) d hdsum
    fin_cases i
    · exact hd 0
    · exact hd 1
    · exact hd 3
  · refine ⟨?_, ?_, ?_⟩
    · rw [hp₁, hp₂]
      have h11 : B' 1 * B' 1 = 2 + B' 1 := gf9_case2_q1_mul_q1
      have h12 : B' 1 * B' 2 = B' 3 + B' 4 := gf9_case2_q1_mul_q2
      have h22 : B' 2 * B' 2 = 2 + B' 2 := gf9_case2_q2_mul_q2
      linear_combination h11 + 2 * h12 + h22
    · rw [hp₁, hp₂]
      have h13 : B' 1 * B' 3 = B' 2 + B' 4 := gf9_case2_q1_mul_q3
      have h14 : B' 1 * B' 4 = B' 2 + B' 3 := gf9_case2_q1_mul_q4
      have h23 : B' 2 * B' 3 = B' 1 + B' 4 := gf9_case2_q2_mul_q3
      have h24 : B' 2 * B' 4 = B' 1 + B' 3 := gf9_case2_q2_mul_q4
      linear_combination h13 + h14 + h23 + h24
    · rw [hp₁, hp₂]
      have h33 : B' 3 * B' 3 = 2 + B' 3 := gf9_case2_q3_mul_q3
      have h34 : B' 3 * B' 4 = B' 1 + B' 2 := gf9_case2_q3_mul_q4
      have h44 : B' 4 * B' 4 = 2 + B' 4 := gf9_case2_q4_mul_q4
      linear_combination h33 + 2 * h34 + h44
  · rintro ⟨χ, _, hB₁ | hB₂⟩
    · have hmem_root : gf9Root ∈ {β : GF9 | β ≠ 0 ∧ χ β = 1} := by
        rw [hB₁]; simp [B₁]
      have hχ_sq : χ (1 + 2 * gf9Root) = 1 := by
        rw [← gf9Root_pow_two, map_pow, hmem_root.2, one_pow]
      have hne_sq : (1 + 2 * gf9Root : GF9) ≠ 0 := by
        rw [← gf9Root_pow_two]
        exact pow_ne_zero 2 gf9Root_ne_zero
      have hmem_B₁ : 1 + 2 * gf9Root ∈ B₁ := hB₁ ▸ ⟨hne_sq, hχ_sq⟩
      have hmem_B₂ : 1 + 2 * gf9Root ∈ B₂ := by simp [B₂]
      exact Set.disjoint_left.mp hdisj hmem_B₁ hmem_B₂
    · have hmem_sq : 1 + 2 * gf9Root ∈ {β : GF9 | β ≠ 0 ∧ χ β = 1} := by
        rw [hB₂]; simp [B₂]
      have hmem_cu : 2 + 2 * gf9Root ∈ {β : GF9 | β ≠ 0 ∧ χ β = 1} := by
        rw [hB₂]; simp [B₂]
      have hprod_eq : (1 + 2 * gf9Root) * (2 + 2 * gf9Root) = 2 * gf9Root := by
        rw [← gf9Root_pow_two, ← gf9Root_pow_three, ← pow_add, gf9Root_pow_five]
      have hχ_five : χ (2 * gf9Root) = 1 := by
        rw [← hprod_eq, map_mul, hmem_sq.2, hmem_cu.2, mul_one]
      have hne_five : (2 * gf9Root : GF9) ≠ 0 := by
        rw [← gf9Root_pow_five]
        exact pow_ne_zero 5 gf9Root_ne_zero
      have hmem_B₂ : 2 * gf9Root ∈ B₂ := hB₂ ▸ ⟨hne_five, hχ_five⟩
      have hmem_B₁ : 2 * gf9Root ∈ B₁ := by simp [B₁]
      exact Set.disjoint_left.mp hdisj hmem_B₁ hmem_B₂

end UnorderedPartitionCounterexample

end Papers.arxiv_2102_07411
