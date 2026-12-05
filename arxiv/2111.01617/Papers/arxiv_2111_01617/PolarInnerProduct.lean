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

public import Papers.arxiv_2111_01617.PolyGaussian

/-!
# Wirtinger Integration by Parts, Operator Transposes, and Jordan-Chain Reductions

This module completes Section 3.1 (and prepares Section 3.2 and Sections 4–6) of I. Marquette and
C. Quesne (`arXiv:2111.01617v3`) by proving algebraic Wirtinger integration by parts on all
polynomial-Gaussian products `P(z, \bar z) \Psi_0(z)^2`, establishing the exact transpose
relations for `A^\pm`, `B^\pm`, and `H` under `polarBilinear` and `polarPairing`, and proving the
universal ladder and Jordan-chain orthogonality reductions.

## Main declarations

- `Papers.arxiv_2111_01617.polarBilinear_apOp_left`,
  `Papers.arxiv_2111_01617.polarBilinear_amOp_left`,
  `Papers.arxiv_2111_01617.polarBilinear_bpOp_left`,
  `Papers.arxiv_2111_01617.polarBilinear_bmOp_left`: transpose identities
  `(A^\pm)^T = -A^\mp` and `(B^\pm)^T = -B^\mp` under `polarBilinear`.
- `Papers.arxiv_2111_01617.polarBilinear_hamiltonianOp_left`,
  `Papers.arxiv_2111_01617.polarPairing_hamiltonianOp_left`: symmetry of `H` under
  `polarBilinear` (when `0 < a.re`) and `P_2T`-Hermiticity under `polarPairing`.
- `Papers.arxiv_2111_01617.polarBilinear_apOp_pow_bpOp_pow`: exact ladder reduction removing
  all powers of `A^+` from `polarBilinear ((A^+)^i (B^+)^j \Psi_0) ((A^+)^{i'} (B^+)^{j'} \Psi_0)`.
- `Papers.arxiv_2111_01617.polarBilinear_jordanChain_eq_zero_of_ne`,
  `Papers.arxiv_2111_01617.polarBilinear_jordanChain_shift`: inter-level orthogonality and
  intra-level index-shift identity for Jordan chains of `H`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq:sp}`, `\label{eq:cond1}`,
  `\label{eq:cond2}`) and Section 3.2.
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Wirtinger integration by parts on polynomial-Gaussian products -/

private lemma polarMoment_dz_monomial {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ) (q p : ℕ) :
    (q : ℂ) * polarMoment a F (q - 1) p - (2 * a) * polarMoment a F q (p + 1) = 0 := by
  have ha_ne : a ≠ 0 := by
    intro h
    simp [h] at ha
  cases q with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, zero_sub, neg_eq_zero]
    rw [polarMoment_of_lt a F (by omega : 0 < p + 1), mul_zero]
  | succ q =>
    rw [Nat.add_sub_cancel]
    by_cases hpq : p ≤ q
    · have hpq' : p + 1 ≤ q + 1 := by omega
      simp only [polarMoment_def, hpq, hpq', ↓reduceIte, Nat.add_sub_add_right]
      rw [Nat.factorial_succ]
      push_cast
      field_simp [ha_ne]
      ring
    · have hnot : q + 1 < p + 1 := by omega
      rw [polarMoment_of_lt a F (by omega : q < p), polarMoment_of_lt a F hnot]
      ring

private lemma polarMoment_dzBar_monomial {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ) (q p : ℕ) :
    (p : ℂ) * polarMoment a F q (p - 1) - (2 * a) * polarMoment a F (q + 1) p -
      2 * ∑ r ∈ Finset.range ((Polynomial.derivative F).natDegree + 1),
        (Polynomial.derivative F).coeff r * polarMoment a F q (p + r) = 0 := by
  have ha_ne : a ≠ 0 := by
    intro h
    simp [h] at ha
  let F' := Polynomial.derivative F
  by_cases hgt : q + 1 < p
  · rw [polarMoment_of_lt a F (by omega : q < p - 1),
      polarMoment_of_lt a F hgt]
    have hsum : ∑ r ∈ Finset.range (F'.natDegree + 1),
        F'.coeff r * polarMoment a F q (p + r) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [polarMoment_of_lt a F (by omega : q < p + r), mul_zero]
    rw [hsum]
    ring
  · by_cases heq : p = q + 1
    · subst heq
      rw [Nat.add_sub_cancel, polarMoment_diag, polarMoment_diag]
      have hsum : ∑ r ∈ Finset.range (F'.natDegree + 1),
          F'.coeff r * polarMoment a F q (q + 1 + r) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [polarMoment_of_lt a F (by omega : q < q + 1 + r), mul_zero]
      rw [hsum, Nat.factorial_succ]
      push_cast
      field_simp [ha_ne]
      ring
    · have hpq : p ≤ q := by omega
      set k : ℕ := q - p
      have hk_eq : q + 1 - p = k + 1 := by omega
      have hp_term : (p : ℂ) * polarMoment a F q (p - 1) - (2 * a) * polarMoment a F (q + 1) p =
          -((k + 1 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) *
            ((Nat.factorial q : ℂ) / (2 * a) ^ (q + 1)) *
            (expTailPoly F (k + 1)).coeff (k + 1)) := by
        cases p with
        | zero =>
          simp only [CharP.cast_eq_zero, zero_mul, zero_sub, polarMoment_def, Nat.zero_le,
            ↓reduceIte, Nat.sub_zero]
          have hkq : q = k := by omega
          rw [← hkq, Nat.factorial_succ]
          push_cast
          field_simp [ha_ne]
          ring
        | succ p =>
          have hpq1 : p ≤ q := by omega
          have hpq2 : p + 1 ≤ q + 1 := by omega
          have hk1 : q - p = k + 1 := by omega
          have hk2 : q + 1 - (p + 1) = k + 1 := by omega
          simp only [polarMoment_def, hpq1, hpq2, ↓reduceIte, Nat.add_sub_cancel, hk1, hk2]
          rw [Nat.factorial_succ]
          push_cast
          have hsub_cast : (k : ℂ) + 1 = (q : ℂ) + 1 - ((p : ℂ) + 1) := by
            have h1 : k + 1 + (p + 1) = q + 1 := by omega
            have h2 := congrArg (Nat.cast (R := ℂ)) h1
            push_cast at h2
            linear_combination h2
          rw [hsub_cast]
          field_simp [ha_ne]
          ring
      have hsum_term :
          ∑ r ∈ Finset.range (F'.natDegree + 1), F'.coeff r * polarMoment a F q (p + r) =
            ((Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) *
              ((Nat.factorial q : ℂ) / (2 * a) ^ (q + 1))) *
              ∑ r ∈ Finset.range (k + 1), F'.coeff r * (expTailPoly F k).coeff (k - r) := by
        have hcongr (r : ℕ) :
            F'.coeff r * polarMoment a F q (p + r) =
              ((Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) *
                ((Nat.factorial q : ℂ) / (2 * a) ^ (q + 1))) *
                (if r ≤ k then F'.coeff r * (expTailPoly F k).coeff (k - r) else 0) := by
          by_cases hrk : r ≤ k
          · have hpr : p + r ≤ q := by omega
            have hsub : q - (p + r) = k - r := by omega
            simp only [hrk, ↓reduceIte, polarMoment_def, hpr, hsub,
              expTailPoly_coeff_stable F (le_refl (k - r)) (Nat.sub_le k r)]
            ring
          · simp only [hrk, ↓reduceIte]
            rw [polarMoment_of_lt a F (by omega : q < p + r), mul_zero, mul_zero]
        simp_rw [hcongr]
        rw [← Finset.mul_sum]
        congr 1
        have hL :
            ∑ r ∈ Finset.range (F'.natDegree + 1),
              (if r ≤ k then F'.coeff r * (expTailPoly F k).coeff (k - r) else 0) =
              ∑ r ∈ Finset.range (min (F'.natDegree + 1) (k + 1)),
                F'.coeff r * (expTailPoly F k).coeff (k - r) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr
            (by ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega)
            (fun _ _ ↦ rfl)
        have hR :
            ∑ r ∈ Finset.range (k + 1), F'.coeff r * (expTailPoly F k).coeff (k - r) =
              ∑ r ∈ Finset.range (min (F'.natDegree + 1) (k + 1)),
                F'.coeff r * (expTailPoly F k).coeff (k - r) := by
          refine (Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun r hr hnot ↦ ?_).symm
          rw [Finset.mem_range] at hr hnot
          have hgt_deg : F'.natDegree < r := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt_deg, zero_mul]
        rw [hL, hR]
      have hderiv_coeff :
          ((k + 1 : ℕ) : ℂ) * (expTailPoly F (k + 1)).coeff (k + 1) =
            (-2 : ℂ) * ∑ r ∈ Finset.range (k + 1),
              F'.coeff r * (expTailPoly F k).coeff (k - r) := by
        have h0 := congrArg (fun P : Polynomial ℂ ↦ P.coeff k) (derivative_expTailPoly F k)
        rw [Polynomial.coeff_derivative, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          Polynomial.coeff_mul] at h0
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
        simpa [F', mul_comm] using h0
      rw [hp_term, hsum_term]
      have hderiv_mul := congrArg (fun x : ℂ ↦
        ((Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) *
          ((Nat.factorial q : ℂ) / (2 * a) ^ (q + 1))) * x)
        hderiv_coeff
      linear_combination -hderiv_mul

private lemma dz_zCoord_pow (q : ℕ) : dz (zCoord ^ q) = (q : ℂ) • (zCoord ^ (q - 1)) := by
  induction q with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ q ih =>
    rw [pow_succ, Derivation.leibniz, dz_zCoord, ih]
    simp only [smul_eq_mul, mul_one]
    ext z
    cases q with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, SmoothPlane.coe_add, SmoothPlane.coe_mul,
        SmoothPlane.coe_smul, SmoothPlane.coe_pow, zCoord_apply, pow_succ]
      push_cast
      ring

private lemma dz_zBarCoord_pow (p : ℕ) : dz (zBarCoord ^ p) = 0 := by
  induction p with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ p ih =>
    rw [pow_succ, Derivation.leibniz, dz_zBarCoord, ih, smul_zero, zero_add, smul_zero]

private lemma dzBar_zCoord_pow (q : ℕ) : dzBar (zCoord ^ q) = 0 := by
  induction q with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ q ih =>
    rw [pow_succ, Derivation.leibniz, dzBar_zCoord, ih, smul_zero, zero_add, smul_zero]

private lemma dzBar_zBarCoord_pow (p : ℕ) :
    dzBar (zBarCoord ^ p) = (p : ℂ) • (zBarCoord ^ (p - 1)) := by
  induction p with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ p ih =>
    rw [pow_succ, Derivation.leibniz, dzBar_zBarCoord, ih]
    simp only [smul_eq_mul, mul_one]
    ext z
    cases p with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, SmoothPlane.coe_add, SmoothPlane.coe_mul,
        SmoothPlane.coe_smul, SmoothPlane.coe_pow, zBarCoord_apply, pow_succ]
      push_cast
      ring

private lemma polarIntegral_dz_evalBivar_psiZero_sq {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    (P : MvPolynomial (Fin 2) ℂ) :
    polarIntegral (dz (evalBivar P * (psiZero a F) ^ 2) : SmoothPlane) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    set q : ℕ := d 0
    set p : ℕ := d 1
    have hdz_pow : dz (zCoord ^ q * zBarCoord ^ p) =
        (q : ℂ) • (zCoord ^ (q - 1) * zBarCoord ^ p) := by
      rw [Derivation.leibniz, dz_zBarCoord_pow, smul_zero, zero_add, dz_zCoord_pow]
      ext z
      simp only [SmoothPlane.coe_mul, SmoothPlane.coe_smul, SmoothPlane.coe_pow, zCoord_apply,
        zBarCoord_apply, smul_eq_mul]
      ring
    have hdz_psi2 : dz ((psiZero a F) ^ 2) = -(2 * a) • (zBarCoord * (psiZero a F) ^ 2) := by
      rw [sq, Derivation.leibniz, dz_psiZero]
      ext z
      simp only [SmoothPlane.coe_add, SmoothPlane.coe_neg, SmoothPlane.coe_mul,
        SmoothPlane.coe_smul, zBarCoord_apply, smul_eq_mul]
      ring
    have hderiv : (dz (evalBivar (MvPolynomial.monomial d c) * (psiZero a F) ^ 2) : ℂ → ℂ) =
        fun z ↦ c * (((q : ℂ) * (z ^ (q - 1) * conj z ^ p * (psiZero a F z) ^ 2)) +
          (-(2 * a)) * (z ^ q * conj z ^ (p + 1) * (psiZero a F z) ^ 2)) := by
      ext z
      rw [evalBivar_monomial, smul_mul_assoc, Derivation.map_smul, Derivation.leibniz,
        hdz_pow, hdz_psi2]
      simp only [smul_eq_mul, SmoothPlane.coe_smul, SmoothPlane.coe_add, SmoothPlane.coe_mul,
        SmoothPlane.coe_pow, zCoord_apply, zBarCoord_apply, pow_succ]
      ring
    rw [hderiv, polarIntegral_smul c _,
      polarIntegral_add
        (isPolarIntegrable_smul _ (isPolarIntegrable_monomial_psiZero_sq ha F (q - 1) p))
        (isPolarIntegrable_smul _ (isPolarIntegrable_monomial_psiZero_sq ha F q (p + 1))),
      polarIntegral_smul _, polarIntegral_smul _,
      polarIntegral_monomial_psiZero_sq ha F (q - 1) p,
      polarIntegral_monomial_psiZero_sq ha F q (p + 1)]
    have hmom := polarMoment_dz_monomial ha F q p
    rw [show (q : ℂ) * polarMoment a F (q - 1) p + -(2 * a) * polarMoment a F q (p + 1) =
        (q : ℂ) * polarMoment a F (q - 1) p - (2 * a) * polarMoment a F q (p + 1) by ring,
      hmom, mul_zero]
  | add P Q hP hQ =>
    rw [evalBivar_add, add_mul, map_add]
    have hP_pg : IsPolyGaussian a F (evalBivar P * psiZero a F) :=
      (isPolyGaussian_iff a F _).mpr ⟨P, rfl⟩
    have hQ_pg : IsPolyGaussian a F (evalBivar Q * psiZero a F) :=
      (isPolyGaussian_iff a F _).mpr ⟨Q, rfl⟩
    have hP_nice : IsPolarIntegrable (dz (evalBivar P * (psiZero a F) ^ 2) : SmoothPlane) := by
      have heq : (dz (evalBivar P * (psiZero a F) ^ 2) : ℂ → ℂ) = fun z ↦
          (dz (evalBivar P * psiZero a F) * psiZero a F +
            evalBivar P * psiZero a F * dz (psiZero a F)) z := by
        ext z
        simp [sq, mul_assoc, Derivation.leibniz, smul_eq_mul]
        ring
      rw [heq]
      exact isPolarIntegrable_add
        (isPolarIntegrable_polyGaussian_mul ha (isPolyGaussian_dz hP_pg)
          (isPolyGaussian_psiZero a F))
        (isPolarIntegrable_polyGaussian_mul ha hP_pg
          (isPolyGaussian_dz (isPolyGaussian_psiZero a F)))
    have hQ_nice : IsPolarIntegrable (dz (evalBivar Q * (psiZero a F) ^ 2) : SmoothPlane) := by
      have heq : (dz (evalBivar Q * (psiZero a F) ^ 2) : ℂ → ℂ) = fun z ↦
          (dz (evalBivar Q * psiZero a F) * psiZero a F +
            evalBivar Q * psiZero a F * dz (psiZero a F)) z := by
        ext z
        simp [sq, mul_assoc, Derivation.leibniz, smul_eq_mul]
        ring
      rw [heq]
      exact isPolarIntegrable_add
        (isPolarIntegrable_polyGaussian_mul ha (isPolyGaussian_dz hQ_pg)
          (isPolyGaussian_psiZero a F))
        (isPolarIntegrable_polyGaussian_mul ha hQ_pg
          (isPolyGaussian_dz (isPolyGaussian_psiZero a F)))
    rw [SmoothPlane.coe_add_fun]
    exact (polarIntegral_add hP_nice hQ_nice).trans (by rw [hP, hQ, add_zero])

private lemma polarIntegral_dzBar_evalBivar_psiZero_sq {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    (P : MvPolynomial (Fin 2) ℂ) :
    polarIntegral (dzBar (evalBivar P * (psiZero a F) ^ 2) : SmoothPlane) = 0 := by
  let F' := Polynomial.derivative F
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    set q : ℕ := d 0
    set p : ℕ := d 1
    have hdzBar_pow : dzBar (zCoord ^ q * zBarCoord ^ p) =
        (p : ℂ) • (zCoord ^ q * zBarCoord ^ (p - 1)) := by
      rw [Derivation.leibniz, dzBar_zCoord_pow, smul_zero, add_zero, dzBar_zBarCoord_pow]
      ext z
      simp only [SmoothPlane.coe_mul, SmoothPlane.coe_smul, SmoothPlane.coe_pow, zCoord_apply,
        zBarCoord_apply, smul_eq_mul]
      ring
    have hdzBar_psi2 : dzBar ((psiZero a F) ^ 2) =
        (-(2 * a) • zCoord - (2 : ℂ) • polyZBar F') * (psiZero a F) ^ 2 := by
      rw [sq, Derivation.leibniz, dzBar_psiZero]
      ext z
      simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_neg,
        SmoothPlane.coe_mul, SmoothPlane.coe_smul, zCoord_apply, smul_eq_mul, F']
      ring
    have hpoly_sum (z : ℂ) :
        ∑ r ∈ Finset.range (F'.natDegree + 1),
          F'.coeff r * (z ^ q * conj z ^ (p + r) * (psiZero a F z) ^ 2) =
        z ^ q * conj z ^ p * (psiZero a F z) ^ 2 * polyZBar F' z := by
      rw [polyZBar_apply, Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add]
      ring
    have hderiv :
        (dzBar (evalBivar (MvPolynomial.monomial d c) * (psiZero a F) ^ 2) : ℂ → ℂ) =
        fun z ↦ c * (((p : ℂ) * (z ^ q * conj z ^ (p - 1) * (psiZero a F z) ^ 2) +
          (-(2 * a)) * (z ^ (q + 1) * conj z ^ p * (psiZero a F z) ^ 2)) +
          (-2 : ℂ) * ∑ r ∈ Finset.range (F'.natDegree + 1),
            F'.coeff r * (z ^ q * conj z ^ (p + r) * (psiZero a F z) ^ 2)) := by
      ext z
      rw [hpoly_sum z, evalBivar_monomial, smul_mul_assoc, Derivation.map_smul,
        Derivation.leibniz, hdzBar_pow, hdzBar_psi2]
      simp only [smul_eq_mul, SmoothPlane.coe_smul, SmoothPlane.coe_add, SmoothPlane.coe_sub,
        SmoothPlane.coe_mul, SmoothPlane.coe_pow, zCoord_apply, zBarCoord_apply, pow_succ]
      have hq : d 0 = q := rfl
      have hp : d 1 = p := rfl
      rw [hq, hp]
      ring
    have hsum_nice : ∀ s : Finset ℕ,
        IsPolarIntegrable (fun z ↦ ∑ r ∈ s,
          F'.coeff r * (z ^ q * conj z ^ (p + r) * (psiZero a F z) ^ 2)) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact isPolarIntegrable_zero
      | insert r s hr ih =>
        simp_rw [Finset.sum_insert hr]
        exact isPolarIntegrable_add
          (isPolarIntegrable_smul _ (isPolarIntegrable_monomial_psiZero_sq ha F q (p + r))) ih
    have hsum_int :
        polarIntegral (fun z ↦ ∑ r ∈ Finset.range (F'.natDegree + 1),
          F'.coeff r * (z ^ q * conj z ^ (p + r) * (psiZero a F z) ^ 2)) =
        ∑ r ∈ Finset.range (F'.natDegree + 1), F'.coeff r * polarMoment a F q (p + r) := by
      have hgen : ∀ s : Finset ℕ,
          polarIntegral (fun z ↦ ∑ r ∈ s,
            F'.coeff r * (z ^ q * conj z ^ (p + r) * (psiZero a F z) ^ 2)) =
          ∑ r ∈ s, F'.coeff r * polarMoment a F q (p + r) := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp [polarIntegral_def]
        | insert r s hr ih =>
          simp_rw [Finset.sum_insert hr]
          rw [polarIntegral_add
            (isPolarIntegrable_smul _ (isPolarIntegrable_monomial_psiZero_sq ha F q (p + r)))
            (hsum_nice s), polarIntegral_smul _,
            polarIntegral_monomial_psiZero_sq ha F q (p + r), ih]
      exact hgen (Finset.range (F'.natDegree + 1))
    rw [hderiv, polarIntegral_smul c _,
      polarIntegral_add
        (isPolarIntegrable_add
          (isPolarIntegrable_smul _ (isPolarIntegrable_monomial_psiZero_sq ha F q (p - 1)))
          (isPolarIntegrable_smul _ (isPolarIntegrable_monomial_psiZero_sq ha F (q + 1) p)))
        (isPolarIntegrable_smul (-2) (hsum_nice (Finset.range (F'.natDegree + 1)))),
      polarIntegral_add
        (isPolarIntegrable_smul _ (isPolarIntegrable_monomial_psiZero_sq ha F q (p - 1)))
        (isPolarIntegrable_smul _ (isPolarIntegrable_monomial_psiZero_sq ha F (q + 1) p)),
      polarIntegral_smul _, polarIntegral_smul _, polarIntegral_smul (-2),
      polarIntegral_monomial_psiZero_sq ha F q (p - 1),
      polarIntegral_monomial_psiZero_sq ha F (q + 1) p, hsum_int]
    have hmom := polarMoment_dzBar_monomial ha F q p
    rw [show (p : ℂ) * polarMoment a F q (p - 1) + -(2 * a) * polarMoment a F (q + 1) p +
        (-2 : ℂ) * ∑ r ∈ Finset.range (F'.natDegree + 1),
          F'.coeff r * polarMoment a F q (p + r) =
        (p : ℂ) * polarMoment a F q (p - 1) - (2 * a) * polarMoment a F (q + 1) p -
          2 * ∑ r ∈ Finset.range (F'.natDegree + 1),
            F'.coeff r * polarMoment a F q (p + r) by ring, hmom, mul_zero]
  | add P Q hP hQ =>
    rw [evalBivar_add, add_mul, map_add]
    have hP_pg : IsPolyGaussian a F (evalBivar P * psiZero a F) :=
      (isPolyGaussian_iff a F _).mpr ⟨P, rfl⟩
    have hQ_pg : IsPolyGaussian a F (evalBivar Q * psiZero a F) :=
      (isPolyGaussian_iff a F _).mpr ⟨Q, rfl⟩
    have hP_nice : IsPolarIntegrable (dzBar (evalBivar P * (psiZero a F) ^ 2) : SmoothPlane) := by
      have heq : (dzBar (evalBivar P * (psiZero a F) ^ 2) : ℂ → ℂ) = fun z ↦
          (dzBar (evalBivar P * psiZero a F) * psiZero a F +
            evalBivar P * psiZero a F * dzBar (psiZero a F)) z := by
        ext z
        simp [sq, mul_assoc, Derivation.leibniz, smul_eq_mul]
        ring
      rw [heq]
      exact isPolarIntegrable_add
        (isPolarIntegrable_polyGaussian_mul ha (isPolyGaussian_dzBar hP_pg)
          (isPolyGaussian_psiZero a F))
        (isPolarIntegrable_polyGaussian_mul ha hP_pg
          (isPolyGaussian_dzBar (isPolyGaussian_psiZero a F)))
    have hQ_nice : IsPolarIntegrable (dzBar (evalBivar Q * (psiZero a F) ^ 2) : SmoothPlane) := by
      have heq : (dzBar (evalBivar Q * (psiZero a F) ^ 2) : ℂ → ℂ) = fun z ↦
          (dzBar (evalBivar Q * psiZero a F) * psiZero a F +
            evalBivar Q * psiZero a F * dzBar (psiZero a F)) z := by
        ext z
        simp [sq, mul_assoc, Derivation.leibniz, smul_eq_mul]
        ring
      rw [heq]
      exact isPolarIntegrable_add
        (isPolarIntegrable_polyGaussian_mul ha (isPolyGaussian_dzBar hQ_pg)
          (isPolyGaussian_psiZero a F))
        (isPolarIntegrable_polyGaussian_mul ha hQ_pg
          (isPolyGaussian_dzBar (isPolyGaussian_psiZero a F)))
    rw [SmoothPlane.coe_add_fun]
    exact (polarIntegral_add hP_nice hQ_nice).trans (by rw [hP, hQ, add_zero])

private lemma polarIntegral_dz_polyGaussian {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarIntegral (dz (f * g) : SmoothPlane) = 0 := by
  rcases (isPolyGaussian_iff a F f).mp hf with ⟨P, rfl⟩
  rcases (isPolyGaussian_iff a F g).mp hg with ⟨Q, rfl⟩
  have hmul : (evalBivar P * psiZero a F) * (evalBivar Q * psiZero a F) =
      evalBivar (P * Q) * (psiZero a F) ^ 2 := by
    rw [evalBivar_mul, sq]
    ring
  rw [hmul]
  exact polarIntegral_dz_evalBivar_psiZero_sq ha F (P * Q)

private lemma polarIntegral_dzBar_polyGaussian {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarIntegral (dzBar (f * g) : SmoothPlane) = 0 := by
  rcases (isPolyGaussian_iff a F f).mp hf with ⟨P, rfl⟩
  rcases (isPolyGaussian_iff a F g).mp hg with ⟨Q, rfl⟩
  have hmul : (evalBivar P * psiZero a F) * (evalBivar Q * psiZero a F) =
      evalBivar (P * Q) * (psiZero a F) ^ 2 := by
    rw [evalBivar_mul, sq]
    ring
  rw [hmul]
  exact polarIntegral_dzBar_evalBivar_psiZero_sq ha F (P * Q)

/-! ### Operator transposes and `P₂T`-Hermiticity -/

/-- Under `polarBilinear`, `A⁺` transposes to `-A⁻`:
`polarBilinear (A⁺ f) g = -polarBilinear f (A⁻ g)`. -/
theorem polarBilinear_apOp_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarBilinear (apOp a f) g = -polarBilinear f (amOp a g) := by
  have hibp := polarIntegral_dz_polyGaussian ha hf hg
  have hleib : (dz (f * g) : ℂ → ℂ) = fun z ↦ apOp a f z * g z + f z * amOp a g z := by
    ext z
    simp [Derivation.leibniz, apOp_apply, amOp_apply, smul_eq_mul]
    ring
  rw [hleib, polarIntegral_add (isPolarIntegrable_polyGaussian_mul ha (isPolyGaussian_apOp hf) hg)
    (isPolarIntegrable_polyGaussian_mul ha hf (isPolyGaussian_amOp hg)),
    ← polarBilinear_def, ← polarBilinear_def] at hibp
  exact eq_neg_of_add_eq_zero_left hibp

/-- Under `polarBilinear`, `A⁻` transposes to `-A⁺`:
`polarBilinear (A⁻ f) g = -polarBilinear f (A⁺ g)`. -/
theorem polarBilinear_amOp_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarBilinear (amOp a f) g = -polarBilinear f (apOp a g) := by
  rw [polarBilinear_symm (amOp a f) g, polarBilinear_symm f (apOp a g)]
  exact neg_eq_iff_eq_neg.mp (polarBilinear_apOp_left ha hg hf).symm

/-- Under `polarBilinear`, `B⁺` transposes to `-B⁻`:
`polarBilinear (B⁺ f) g = -polarBilinear f (B⁻ g)`. -/
theorem polarBilinear_bpOp_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarBilinear (bpOp a F f) g = -polarBilinear f (bmOp a F g) := by
  have hibp := polarIntegral_dzBar_polyGaussian ha hf hg
  have hleib : (dzBar (f * g) : ℂ → ℂ) =
      fun z ↦ bpOp a F f z * g z + f z * bmOp a F g z := by
    ext z
    simp [Derivation.leibniz, bpOp_apply, bmOp_apply, smul_eq_mul]
    ring
  rw [hleib, polarIntegral_add (isPolarIntegrable_polyGaussian_mul ha (isPolyGaussian_bpOp hf) hg)
    (isPolarIntegrable_polyGaussian_mul ha hf (isPolyGaussian_bmOp hg)),
    ← polarBilinear_def, ← polarBilinear_def] at hibp
  exact eq_neg_of_add_eq_zero_left hibp

/-- Under `polarBilinear`, `B⁻` transposes to `-B⁺`:
`polarBilinear (B⁻ f) g = -polarBilinear f (B⁺ g)`. -/
theorem polarBilinear_bmOp_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarBilinear (bmOp a F f) g = -polarBilinear f (bpOp a F g) := by
  rw [polarBilinear_symm (bmOp a F f) g, polarBilinear_symm f (bpOp a F g)]
  exact neg_eq_iff_eq_neg.mp (polarBilinear_bpOp_left ha hg hf).symm

/-- Iterated transpose `(A⁺)^k` moving to `(-1)^k (A⁻)^k` under `polarBilinear`. -/
theorem polarBilinear_apOp_pow_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ} (k : ℕ)
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarBilinear ((apOp a ^ k) f) g = (-1 : ℂ) ^ k * polarBilinear f ((amOp a ^ k) g) := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      polarBilinear_apOp_left ha (isPolyGaussian_apOp_pow k hf) hg,
      ih hf (isPolyGaussian_amOp hg), pow_succ, ← mul_apply_eq_comp, ← pow_succ]
    ring

/-- Iterated transpose `(B⁺)^k` moving to `(-1)^k (B⁻)^k` under `polarBilinear`. -/
theorem polarBilinear_bpOp_pow_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ} (k : ℕ)
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarBilinear ((bpOp a F ^ k) f) g = (-1 : ℂ) ^ k * polarBilinear f ((bmOp a F ^ k) g) := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      polarBilinear_bpOp_left ha (isPolyGaussian_bpOp_pow k hf) hg,
      ih hf (isPolyGaussian_bmOp hg), pow_succ, ← mul_apply_eq_comp, ← pow_succ]
    ring

/-- Vanishing of `polarBilinear ((B⁺)^{k+1} \Psi_0) \Psi_0` for all `k`. -/
theorem polarBilinear_bpOp_pow_psiZero_zero {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ) (k : ℕ) :
    polarBilinear ((bpOp a F ^ (k + 1)) (psiZero a F)) (psiZero a F) = 0 := by
  rw [pow_succ', mul_apply_eq_comp,
    polarBilinear_bpOp_left ha (isPolyGaussian_bpOp_pow k (isPolyGaussian_psiZero a F))
      (isPolyGaussian_psiZero a F),
    bmOp_psiZero, polarBilinear_zero_right, neg_zero]

/-- `hamiltonianOp a F` is symmetric with respect to `polarBilinear` on polynomial-Gaussian
functions whenever `0 < a.re`. -/
theorem polarBilinear_hamiltonianOp_left {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {f g : SmoothPlane} (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarBilinear (hamiltonianOp a F f) g = polarBilinear f (hamiltonianOp a F g) := by
  rw [hamiltonianOp_eq_ladder_algebra]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]
  have h1 := isPolyGaussian_apOp (isPolyGaussian_bmOp hf)
  have h2 := isPolyGaussian_bpOp (isPolyGaussian_amOp hf)
  have h12 := isPolyGaussian_add h1 h2
  rw [polarBilinear_add_left ha (isPolyGaussian_smul (-2) h12) (isPolyGaussian_smul (4 * a) hf) hg,
    polarBilinear_smul_left (-2) _ g, polarBilinear_smul_left (4 * a) f g,
    polarBilinear_add_left ha h1 h2 hg,
    polarBilinear_apOp_left ha (isPolyGaussian_bmOp hf) hg,
    polarBilinear_bmOp_left ha hf (isPolyGaussian_amOp hg),
    polarBilinear_bpOp_left ha (isPolyGaussian_amOp hf) hg,
    polarBilinear_amOp_left ha hf (isPolyGaussian_bmOp hg)]
  have h1R := isPolyGaussian_apOp (isPolyGaussian_bmOp hg)
  have h2R := isPolyGaussian_bpOp (isPolyGaussian_amOp hg)
  have h12R := isPolyGaussian_add h1R h2R
  rw [polarBilinear_add_right ha hf (isPolyGaussian_smul (-2) h12R)
      (isPolyGaussian_smul (4 * a) hg),
    polarBilinear_smul_right (-2) f _,
    polarBilinear_smul_right (4 * a) f g,
    polarBilinear_add_right ha hf h1R h2R]
  ring

/-- `P₂T`-Hermiticity of `hamiltonianOp a F` under the iterated polar pairing `polarPairing`
on all polynomial-Gaussian functions when `a` and `F` are real and `0 < a.re`. -/
theorem polarPairing_hamiltonianOp_left {a : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    {F : Polynomial ℂ} (hF : ∀ k, (F.coeff k).im = 0) {f g : SmoothPlane}
    (hf : IsPolyGaussian a F f) (hg : IsPolyGaussian a F g) :
    polarPairing (hamiltonianOp a F f) g = polarPairing f (hamiltonianOp a F g) := by
  rw [polarPairing_def, polarPairing_def, p2TOp_hamiltonianOp ha_im hF,
    ← polarBilinear_def, ← polarBilinear_def]
  exact polarBilinear_hamiltonianOp_left ha_pos (isPolyGaussian_p2TOp ha_im hF hf) hg

/-! ### Exact `A⁺`-removal reduction and Jordan-chain orthogonality shifts -/

private lemma amOp_bpOp_pow_psiZero (a : ℂ) (F : Polynomial ℂ) (k m : ℕ) :
    (amOp a ^ k) ((bpOp a F ^ m) (psiZero a F)) =
      if k ≤ m then
        ((-2 * a) ^ k * (m.descFactorial k : ℂ)) • ((bpOp a F ^ (m - k)) (psiZero a F))
      else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ j : ℕ, amOp a ((bpOp a F ^ j) (psiZero a F)) =
        (-2 * a * (j : ℂ)) • ((bpOp a F ^ (j - 1)) (psiZero a F)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have hcomm : amOp a * bpOp a F = bpOp a F * amOp a - (2 * a) • 1 := by
          have h := lie_amOp_bpOp a F
          rw [Ring.lie_def] at h
          exact eq_sub_iff_add_eq.mpr (by
            calc amOp a * bpOp a F + (2 * a) • 1
                = amOp a * bpOp a F - -(2 * a) • 1 := by simp [sub_neg_eq_add]
              _ = amOp a * bpOp a F - (amOp a * bpOp a F - bpOp a F * amOp a) := by rw [← h]
              _ = bpOp a F * amOp a := by abel)
        rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp (amOp a) (bpOp a F), hcomm]
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
          ihj, map_smul, Nat.add_sub_cancel]
        cases j with
        | zero =>
          simp only [pow_zero, CharP.cast_eq_zero, mul_zero, zero_smul, zero_sub]
          ext z
          simp
        | succ j' =>
          rw [Nat.add_sub_cancel, ← mul_apply_eq_comp (bpOp a F) (bpOp a F ^ j'),
            ← pow_succ' (bpOp a F) j']
          ext z
          simp only [SmoothPlane.coe_sub, SmoothPlane.coe_smul]
          push_cast
          ring
    rw [pow_succ', mul_apply_eq_comp, ih m]
    by_cases hkm : k + 1 ≤ m
    · have hk : k ≤ m := Nat.le_of_succ_le hkm
      simp only [hkm, hk, ↓reduceIte, map_smul, hstep (m - k)]
      have hsub : m - k - 1 = m - (k + 1) := by omega
      rw [hsub, smul_smul]
      congr 1
      rw [Nat.descFactorial_succ, pow_succ]
      push_cast
      ring
    · simp only [hkm, ↓reduceIte]
      by_cases hk : k ≤ m
      · have hmk : m = k := by omega
        subst hmk
        simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_apply_eq_self, map_smul,
          amOp_psiZero, smul_zero]
      · simp only [hk, ↓reduceIte, map_zero]

/-- Exact algebraic reduction moving all powers of `A⁺` out of `polarBilinear`:
pairs `((A⁺)^i (B⁺)^j \Psi_0, (A⁺)^{i'} (B⁺)^{j'} \Psi_0)` vanish unless `i' ≤ j ∧ i ≤ j'`. -/
theorem polarBilinear_apOp_pow_bpOp_pow {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    (i j i' j' : ℕ) :
    polarBilinear (((apOp a ^ i) * (bpOp a F ^ j)) (psiZero a F))
      (((apOp a ^ i') * (bpOp a F ^ j')) (psiZero a F)) =
      if i' ≤ j ∧ i ≤ j' then
        (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
          polarBilinear ((bpOp a F ^ (j - i')) (psiZero a F))
            ((bpOp a F ^ (j' - i)) (psiZero a F))
      else 0 := by
  have move_right : ∀ k : ℕ, ∀ u v : SmoothPlane,
      IsPolyGaussian a F u → IsPolyGaussian a F v →
      polarBilinear u ((apOp a ^ k) v) = (-1 : ℂ) ^ k * polarBilinear ((amOp a ^ k) u) v := by
    intro k u v hu hv
    rw [polarBilinear_symm, polarBilinear_apOp_pow_left ha k hv hu, polarBilinear_symm]
  have comm_am_ap : ∀ k m : ℕ, amOp a ^ k * apOp a ^ m = apOp a ^ m * amOp a ^ k :=
    fun k m ↦ ((commute_amOp_apOp a).pow_left k).pow_right m
  have hb_j := isPolyGaussian_bpOp_pow (a := a) (F := F) j (isPolyGaussian_psiZero a F)
  have hb_j' := isPolyGaussian_bpOp_pow (a := a) (F := F) j' (isPolyGaussian_psiZero a F)
  have h_am_pg : IsPolyGaussian a F ((amOp a ^ i) ((bpOp a F ^ j') (psiZero a F))) := by
    rw [amOp_bpOp_pow_psiZero a F i j']
    split_ifs
    · exact isPolyGaussian_smul _ (isPolyGaussian_bpOp_pow _ (isPolyGaussian_psiZero a F))
    · exact isPolyGaussian_zero a F
  simp only [mul_apply_eq_comp]
  rw [polarBilinear_apOp_pow_left ha i hb_j (isPolyGaussian_apOp_pow i' hb_j'),
    ← mul_apply_eq_comp (amOp a ^ i) (apOp a ^ i'), comm_am_ap i i',
    mul_apply_eq_comp (apOp a ^ i') (amOp a ^ i),
    move_right i' _ _ hb_j h_am_pg, amOp_bpOp_pow_psiZero a F i' j, amOp_bpOp_pow_psiZero a F i j']
  by_cases hcond : i' ≤ j ∧ i ≤ j'
  · simp only [hcond, ↓reduceIte, polarBilinear_smul_left, polarBilinear_smul_right]
    have hpow (k : ℕ) : (-1 : ℂ) ^ k * (-2 * a) ^ k = (2 * a) ^ k := by
      rw [← mul_pow, show (-1 : ℂ) * (-2 * a) = 2 * a by ring]
    calc (-1 : ℂ) ^ i * ((-1 : ℂ) ^ i' * (((-2 * a) ^ i * (j'.descFactorial i : ℂ)) *
            (((-2 * a) ^ i' * (j.descFactorial i' : ℂ)) *
              polarBilinear ((bpOp a F ^ (j - i')) (psiZero a F))
                ((bpOp a F ^ (j' - i)) (psiZero a F)))))
        = ((-1 : ℂ) ^ i * (-2 * a) ^ i) * ((-1 : ℂ) ^ i' * (-2 * a) ^ i') *
            (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
            polarBilinear ((bpOp a F ^ (j - i')) (psiZero a F))
              ((bpOp a F ^ (j' - i)) (psiZero a F)) := by ring
      _ = (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
            polarBilinear ((bpOp a F ^ (j - i')) (psiZero a F))
              ((bpOp a F ^ (j' - i)) (psiZero a F)) := by
          rw [hpow i, hpow i', pow_add]
  · simp only [hcond, ↓reduceIte]
    rw [not_and_or] at hcond
    rcases hcond with hi' | hi
    · simp [hi']
    · simp [hi]

/-- Inter-level orthogonality for Jordan chains of `hamiltonianOp a F` when `E₁ ≠ E₂`. -/
theorem polarBilinear_jordanChain_eq_zero_of_ne {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ}
    {E₁ E₂ : ℂ} (hE : E₁ ≠ E₂) {n₁ n₂ : ℕ} (f g : ℕ → SmoothPlane)
    (hf_pg : ∀ m, m ≤ n₁ → IsPolyGaussian a F (f m))
    (hg_pg : ∀ m, m ≤ n₂ → IsPolyGaussian a F (g m))
    (hf0 : hamiltonianOp a F (f 0) = E₁ • f 0)
    (hf_step : ∀ m, m < n₁ →
      (hamiltonianOp a F - E₁ • (1 : Module.End ℂ SmoothPlane)) (f (m + 1)) = f m)
    (hg0 : hamiltonianOp a F (g 0) = E₂ • g 0)
    (hg_step : ∀ m, m < n₂ →
      (hamiltonianOp a F - E₂ • (1 : Module.End ℂ SmoothPlane)) (g (m + 1)) = g m) :
    ∀ m₁ m₂, m₁ ≤ n₁ → m₂ ≤ n₂ → polarBilinear (f m₁) (g m₂) = 0 := by
  have hstrong : ∀ s m₁ m₂ : ℕ, m₁ ≤ n₁ → m₂ ≤ n₂ → m₁ + m₂ = s →
      polarBilinear (f m₁) (g m₂) = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro m₁ m₂ hm₁ hm₂ hs
      have hsymm := polarBilinear_hamiltonianOp_left ha (hf_pg m₁ hm₁) (hg_pg m₂ hm₂)
      have hL : polarBilinear (hamiltonianOp a F (f m₁)) (g m₂) =
          E₁ * polarBilinear (f m₁) (g m₂) +
            if 0 < m₁ then polarBilinear (f (m₁ - 1)) (g m₂) else 0 := by
        cases m₁ with
        | zero =>
          simp only [lt_self_iff_false, ↓reduceIte, add_zero, hf0]
          exact polarBilinear_smul_left E₁ _ _
        | succ k =>
          have hstep := hf_step k (by omega)
          have hH : hamiltonianOp a F (f (k + 1)) = E₁ • f (k + 1) + f k := by
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hstep
            exact eq_add_of_sub_eq' hstep
          rw [hH, polarBilinear_add_left ha (isPolyGaussian_smul E₁ (hf_pg (k + 1) hm₁))
            (hf_pg k (by omega)) (hg_pg m₂ hm₂),
            polarBilinear_smul_left E₁ _ _]
          simp
      have hR : polarBilinear (f m₁) (hamiltonianOp a F (g m₂)) =
          E₂ * polarBilinear (f m₁) (g m₂) +
            if 0 < m₂ then polarBilinear (f m₁) (g (m₂ - 1)) else 0 := by
        cases m₂ with
        | zero =>
          simp only [lt_self_iff_false, ↓reduceIte, add_zero, hg0]
          exact polarBilinear_smul_right E₂ _ _
        | succ k =>
          have hstep := hg_step k (by omega)
          have hH : hamiltonianOp a F (g (k + 1)) = E₂ • g (k + 1) + g k := by
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hstep
            exact eq_add_of_sub_eq' hstep
          rw [hH, polarBilinear_add_right ha (hf_pg m₁ hm₁)
            (isPolyGaussian_smul E₂ (hg_pg (k + 1) hm₂)) (hg_pg k (by omega)),
            polarBilinear_smul_right E₂ _ _]
          simp
      have hprev1 : (if 0 < m₁ then polarBilinear (f (m₁ - 1)) (g m₂) else 0) = 0 := by
        split_ifs with h1
        · exact ih (m₁ - 1 + m₂) (by omega) (m₁ - 1) m₂ (by omega) hm₂ rfl
        · rfl
      have hprev2 : (if 0 < m₂ then polarBilinear (f m₁) (g (m₂ - 1)) else 0) = 0 := by
        split_ifs with h2
        · exact ih (m₁ + (m₂ - 1)) (by omega) m₁ (m₂ - 1) hm₁ (by omega) rfl
        · rfl
      rw [hL, hR, hprev1, hprev2, add_zero, add_zero] at hsymm
      have hmul : (E₁ - E₂) * polarBilinear (f m₁) (g m₂) = 0 := by linear_combination hsymm
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hE)
  intro m₁ m₂ hm₁ hm₂
  exact hstrong (m₁ + m₂) m₁ m₂ hm₁ hm₂ rfl

/-- Intra-level Jordan-chain index-shift identity for `hamiltonianOp a F`:
`polarBilinear (f m) (g m') = polarBilinear (f (m + r)) (g (m' - r))` whenever `r ≤ m'` and
`m + r ≤ n`. -/
theorem polarBilinear_jordanChain_shift {a : ℂ} (ha : 0 < a.re) {F : Polynomial ℂ} (E : ℂ)
    {n : ℕ} (f g : ℕ → SmoothPlane)
    (hf_pg : ∀ m, m ≤ n → IsPolyGaussian a F (f m))
    (hg_pg : ∀ m, m ≤ n → IsPolyGaussian a F (g m))
    (hf_step : ∀ m, m < n →
      (hamiltonianOp a F - E • (1 : Module.End ℂ SmoothPlane)) (f (m + 1)) = f m)
    (hg_step : ∀ m, m < n →
      (hamiltonianOp a F - E • (1 : Module.End ℂ SmoothPlane)) (g (m + 1)) = g m) :
    ∀ {m m' r : ℕ}, m' ≤ n → m + r ≤ n → r ≤ m' →
      polarBilinear (f m) (g m') = polarBilinear (f (m + r)) (g (m' - r)) := by
  intro m m' r hm' hmr hr
  induction r generalizing m m' with
  | zero => simp
  | succ r ih =>
    have hstep1 : polarBilinear (f m) (g m') = polarBilinear (f (m + 1)) (g (m' - 1)) := by
      have hm_lt : m < n := by omega
      have hm'_pos : 0 < m' := by omega
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm'_pos.ne'
      subst hk_eq
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have hf1 := hf_step m hm_lt
      have hg1 := hg_step k (by omega)
      have hH_f : f m = hamiltonianOp a F (f (m + 1)) - E • f (m + 1) := by
        simpa [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] using hf1.symm
      have hH_g : g k = hamiltonianOp a F (g (k + 1)) - E • g (k + 1) := by
        simpa [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] using hg1.symm
      have hf_m1 := hf_pg (m + 1) (by omega)
      have hg_k1 := hg_pg (k + 1) hm'
      rw [hH_f, polarBilinear_sub_left ha (isPolyGaussian_hamiltonianOp hf_m1)
        (isPolyGaussian_smul E hf_m1) hg_k1,
        polarBilinear_smul_left E _ _,
        polarBilinear_hamiltonianOp_left ha hf_m1 hg_k1,
        ← polarBilinear_smul_right E _ _,
        ← polarBilinear_sub_right ha hf_m1 (isPolyGaussian_hamiltonianOp hg_k1)
          (isPolyGaussian_smul E hg_k1),
        ← hH_g]
    rw [hstep1, ih (m := m + 1) (m' := m' - 1) (by omega) (by omega) (by omega)]
    have h1 : m + 1 + r = m + (r + 1) := by omega
    have h2 : m' - 1 - r = m' - (r + 1) := by omega
    rw [h1, h2]

end Papers.arxiv_2111_01617
