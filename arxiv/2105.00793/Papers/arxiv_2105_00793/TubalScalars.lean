module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Tubal Matrices",
   arXiv:2105.00793, https://arxiv.org/abs/2105.00793. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_00793.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tubal Scalar Module and Doubly Real-Preserving Transformations

Formalization of Sections 2.1 and 2.2 of Qi and Luo (`arXiv:2105.00793`):
real-preserving and doubly real-preserving transformations, the DFT tubal product formula,
commutativity/associativity/invertibility of the tubal scalar ring `𝕂_p(L)`, and tubal scalar
transpose and positive semi-definiteness.

## Main declarations

- `tubalMul_comm`, `tubalMul_assoc`, `tubalMul_add`, `add_tubalMul`: commutative ring laws
  for the tubal scalar product `⊙_L`.
- `unnormDftMatrix_isUnit`, `unnormDftMatrix_inv_apply`: invertibility and explicit inverse
  of the unnormalized DFT matrix `F`.
- `tubalMul_unnormDftMatrix_apply`, `unnormDftMatrix_isRealPreserving`: Proposition 2.1.
- `not_isRealPreserving_I_smul_one_fin_two`: non-real-preserving complex matrix example.
- `IsRealPreserving.mul_real_isUnit`,
  `exists_isRealPreserving_and_isUnit_not_isRealPreserving_mul`: repaired Proposition 2.2
  and counterexample for complex `P`.
- `example2_3_P_mem_orthogonalGroup`, `example2_3_not_isRealPreserving`: Example 2.3.
- `tubalOne_apply`, `tubalOne_unnormDftMatrix`, `isUnit_tubal_iff`, `tubalInv_apply`:
  Theorem 2.4 (`e2.5`, `e2.6`).
- `psi_unnormDftMatrix_apply`, `unnormDftMatrix_isDoublyRealPreserving`: Proposition 2.5.
- `IsDoublyRealPreserving.mul_real_isUnit`,
  `exists_isDoublyRealPreserving_and_isUnit_not_isDoublyRealPreserving_mul`: repaired Proposition
  2.6 (`p2.4a`) and counterexample for complex `P`.
- `tubalTranspose_involutive`, `tubalTranspose_tubalMul`: Proposition 2.7 (`p2.4`).
- `isSymmetricTubal_of_real`, `isSymmetricTubal_zero`, `isSymmetricTubal_add`,
  `isSymmetricTubal_smul`: symmetry under real `L` and subspace closure of `𝕊_p`.
- `phiMap_isRealVec_of_isSymmetricTubal`, `phiMap_isSymmetricTubal_of_real`,
  `phiMap_isSymmetricTubal_unnormDftMatrix`: Theorem 2.8.
- `isSymmetricTubal_transpose_mul_self`, `isPsdTubal_transpose_mul_self`: Theorem 2.9.

## Source correspondence

Corresponds to Sections 2.1–2.2 (`p2.1`, `p2.2`, `ex2.3`, `e2.5`, `e2.6`, `p2.3`, `p2.4a`,
`p2.4`, and the two theorems on `𝕊_p` and `aᵀ ⊙_L a`) of `main.tex`.

## Formalization notes

Propositions 2.2 and 2.4a state closure under right multiplication by an invertible
`p × p` complex matrix `P`; for non-real `P` (such as `L = I_2`, `P = i I_2`), the
real-preserving property can fail, while the closure holds for every real invertible
matrix `P`. See `## Formalization Notes` in `Papers/arxiv_2105_00793/README.md`.
-/

public section

namespace Papers.arxiv_2105_00793

open scoped ComplexOrder

/-! ### Basic Transform Inversion & Ring Identities -/

private lemma ofRealVec_injective {p : ℕ} : Function.Injective (ofRealVec (p := p)) := by
  intro a b h
  ext k
  have hk := congr_fun h k
  simpa using congr_arg Complex.re hk

private lemma mul_inv_of_isUnit {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L) :
    L * L⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hL)

private lemma inv_mul_of_isUnit {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L) :
    L⁻¹ * L = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL)

private lemma mulVec_ofRealVec_injective {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L) :
    Function.Injective (phiMap L) := by
  intro a b h
  apply ofRealVec_injective
  have h1 : L⁻¹.mulVec (L.mulVec (ofRealVec a)) = L⁻¹.mulVec (L.mulVec (ofRealVec b)) :=
    congr_arg L⁻¹.mulVec h
  simpa [phiMap_def, Matrix.mulVec_mulVec, inv_mul_of_isUnit hL] using h1

theorem phiInvComplex_phiMap {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L)
    (a : Fin p → ℝ) :
    phiInvComplex L (phiMap L a) = ofRealVec a := by
  rw [phiInvComplex_def, phiMap_def, Matrix.mulVec_mulVec, inv_mul_of_isUnit hL,
    Matrix.one_mulVec]

theorem phiMap_phiInvMap_of_isRealVec {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsUnit L)
    {c : Fin p → ℂ} (hc : IsRealVec (phiInvComplex L c)) :
    phiMap L (phiInvMap L c) = c := by
  rw [phiMap_def, phiInvMap_def, ofRealVec_reVec hc, phiInvComplex_def,
    Matrix.mulVec_mulVec, mul_inv_of_isUnit hL, Matrix.one_mulVec]

theorem phiMap_tubalMul {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a b : Fin p → ℝ) :
    phiMap L (tubalMul L a b) = hadamardVec (phiMap L a) (phiMap L b) :=
  phiMap_phiInvMap_of_isRealVec hL.1 (hL.2 a b)

theorem phiMap_add {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p → ℝ) :
    phiMap L (a + b) = phiMap L a + phiMap L b := by
  ext k
  simp only [phiMap_apply, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

theorem phiMap_smul {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (a : Fin p → ℝ) :
    phiMap L (r • a) = (r : ℂ) • phiMap L a := by
  ext k
  simp only [phiMap_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
theorem phiMap_zero {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) :
    phiMap L 0 = 0 := by
  ext k; simp

theorem tubalMul_comm {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a b : Fin p → ℝ) :
    tubalMul L a b = tubalMul L b a := by
  apply mulVec_ofRealVec_injective hL.1
  rw [phiMap_tubalMul hL, phiMap_tubalMul hL]
  ext k; simp [mul_comm]

theorem tubalMul_assoc {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a b c : Fin p → ℝ) :
    tubalMul L (tubalMul L a b) c = tubalMul L a (tubalMul L b c) := by
  apply mulVec_ofRealVec_injective hL.1
  simp only [phiMap_tubalMul hL]
  ext k; simp [mul_assoc]

theorem tubalMul_add {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a b c : Fin p → ℝ) :
    tubalMul L a (b + c) = tubalMul L a b + tubalMul L a c := by
  apply mulVec_ofRealVec_injective hL.1
  rw [phiMap_add, phiMap_tubalMul hL, phiMap_add, phiMap_tubalMul hL, phiMap_tubalMul hL]
  ext k; simp [mul_add]

theorem add_tubalMul {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a b c : Fin p → ℝ) :
    tubalMul L (a + b) c = tubalMul L a c + tubalMul L b c := by
  rw [tubalMul_comm hL, tubalMul_add hL, tubalMul_comm hL a c, tubalMul_comm hL b c]

@[simp]
theorem tubalMul_zero {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a : Fin p → ℝ) :
    tubalMul L a 0 = 0 := by
  apply mulVec_ofRealVec_injective hL.1
  rw [phiMap_tubalMul hL, phiMap_zero]
  ext k; simp

@[simp]
theorem zero_tubalMul {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a : Fin p → ℝ) :
    tubalMul L 0 a = 0 := by
  rw [tubalMul_comm hL, tubalMul_zero hL]

theorem tubalMul_smul {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (r : ℝ) (a b : Fin p → ℝ) :
    tubalMul L (r • a) b = r • tubalMul L a b := by
  apply mulVec_ofRealVec_injective hL.1
  rw [phiMap_tubalMul hL, phiMap_smul, phiMap_smul, phiMap_tubalMul hL]
  ext k; simp [mul_assoc]

/-! ### Unnormalized DFT Matrix and Proposition 2.1 -/

theorem unnormDftMatrix_eq_smul_dftMatrix (p : ℕ) :
    unnormDftMatrix p = (Real.sqrt p : ℂ) • Matrix.dftMatrix p := by
  ext i j
  by_cases hp : p = 0
  · subst hp; exact Fin.elim0 i
  · have hsqrt : (Real.sqrt p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)))
    simp [unnormDftMatrix, Matrix.dftMatrix_apply, mul_inv_cancel_left₀ hsqrt]

theorem unnormDftMatrix_isUnit (p : ℕ) [NeZero p] :
    IsUnit (unnormDftMatrix p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsqrt : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp)
  have hu := Matrix.dftMatrix_mem_unitaryGroup p
  rw [Matrix.mem_unitaryGroup_iff] at hu
  refine isUnit_iff_exists_inv.mpr ⟨((Real.sqrt p : ℂ)⁻¹) • star (Matrix.dftMatrix p), ?_⟩
  rw [unnormDftMatrix_eq_smul_dftMatrix, smul_mul_smul_comm, mul_inv_cancel₀ hsqrt, one_smul, hu]

theorem unnormDftMatrix_inv_eq (p : ℕ) [NeZero p] :
    (unnormDftMatrix p)⁻¹ = ((p : ℂ)⁻¹) • (unnormDftMatrix p).conjTranspose := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsqrt_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp_pos.le
  have hu := Matrix.dftMatrix_mem_unitaryGroup p
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  apply Matrix.inv_eq_left_inv
  rw [unnormDftMatrix_eq_smul_dftMatrix, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, smul_mul_smul_comm, smul_mul_assoc, ← Matrix.star_eq_conjTranspose,
    hu, smul_smul, mul_assoc, hsqrt_sq, inv_mul_cancel₀ hp0, one_smul]

theorem unnormDftMatrix_inv_apply (p : ℕ) [NeZero p] (k l : Fin p) :
    (unnormDftMatrix p)⁻¹ k l =
      ((p : ℂ)⁻¹) * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) := by
  rw [unnormDftMatrix_inv_eq]
  simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, unnormDftMatrix,
    Matrix.of_apply, Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    map_natCast, map_ofNat]
  ring

private lemma sum_exp_dft_eq (p : ℕ) [NeZero p] (m : ℤ) :
    (∑ l : Fin p, Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (m : ℂ) / (p : ℂ))) =
      if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
  have hterm : ∀ l : Fin p,
      Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (m : ℂ) / (p : ℂ)) = ζ ^ (l : ℕ) := by
    intro l
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hζp : ζ ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (p : ℂ) * (-2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
        (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp [hp0]
      push_cast
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-m)
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      have harg : -2 * Real.pi * Complex.I * ((p * q : ℤ) : ℂ) / (p : ℂ) =
          (-q : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hp0]
      dsimp only [ζ]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-q)
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hq' : (-2 * Real.pi * Complex.I * (m : ℂ)) =
          (q : ℂ) * (2 * Real.pi * Complex.I) * (p : ℂ) := by
        calc
          -2 * Real.pi * Complex.I * (m : ℂ) =
              (-2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) * (p : ℂ) := by
                rw [div_mul_cancel₀ _ hp0]
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) * (p : ℂ) := by rw [hq]
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : (m : ℂ) = ((p * (-q) : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2pi
        push_cast
        linear_combination -hq'
      have hm_int : m = (p : ℤ) * (-q) := by
        exact_mod_cast hm_eq
      exact hdiv ⟨-q, hm_int⟩
    have hgeom : (ζ - 1) * (∑ l : Fin p, ζ ^ (l : ℕ)) = ζ ^ p - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact mul_geom_sum ζ p
    rw [hζp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma tubalMulComplex_unnormDftMatrix_eq (p : ℕ) [NeZero p] (a b : Fin p → ℝ) (k : Fin p) :
    tubalMulComplex (unnormDftMatrix p) a b k =
      ∑ i : Fin p, ∑ j : Fin p,
        if (p : ℤ) ∣ ((i : ℤ) + (j : ℤ) - (k : ℤ)) then ((a i * b j : ℝ) : ℂ) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [tubalMulComplex_apply, unnormDftMatrix_inv_apply, phiMap_apply]
  simp only [unnormDftMatrix, Matrix.of_apply]
  have hrearr : (∑ l : Fin p, ((p : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) *
        ((∑ i : Fin p, Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)) *
          (a i : ℂ)) *
         (∑ j : Fin p, Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (j : ℂ) / (p : ℂ)) *
          (b j : ℂ)))) =
      ∑ i : Fin p, ∑ j : Fin p, ((a i * b j : ℝ) : ℂ) * (((p : ℂ)⁻¹) *
        ∑ l : Fin p, Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) *
          (((i : ℤ) + (j : ℤ) - (k : ℤ) : ℤ) : ℂ) / (p : ℂ))) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)) *
         Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (j : ℂ) / (p : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) *
          ((i : ℂ) + (j : ℂ) - (k : ℂ)) / (p : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    calc
      (p : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)) * (a i : ℂ) *
            (Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (j : ℂ) / (p : ℂ)) * (b j : ℂ)))
        = (a i : ℂ) * (b j : ℂ) * ((p : ℂ)⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) *
              (Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (j : ℂ) / (p : ℂ))))) := by
          ring
      _ = (a i : ℂ) * (b j : ℂ) * ((p : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) *
              ((i : ℂ) + (j : ℂ) - (k : ℂ)) / (p : ℂ))) := by rw [hexp]
  rw [hrearr]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_exp_dft_eq]
  split_ifs <;> simp [inv_mul_cancel₀ hp0]

/-- Proposition 2.1 (`p2.1`, `e2.4`): Explicit circular convolution formula for `a ⊙_F b`
under the unnormalized DFT matrix `F`, and proof that `F` is real-preserving. -/
theorem tubalMul_unnormDftMatrix_apply (p : ℕ) [NeZero p] (a b : Fin p → ℝ) (k : Fin p) :
    tubalMul (unnormDftMatrix p) a b k =
      ∑ i : Fin p, ∑ j : Fin p,
        if (p : ℤ) ∣ ((i : ℤ) + (j : ℤ) - (k : ℤ)) then a i * b j else 0 := by
  rw [tubalMul_apply, tubalMulComplex_unnormDftMatrix_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Proposition 2.1 (second conclusion): the unnormalized DFT matrix `F` is real-preserving. -/
theorem unnormDftMatrix_isRealPreserving (p : ℕ) [NeZero p] :
    IsRealPreserving (unnormDftMatrix p) := by
  refine ⟨unnormDftMatrix_isUnit p, fun a b k ↦ ?_⟩
  rw [tubalMulComplex_unnormDftMatrix_eq, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs <;> simp

/-! ### Non-Real-Preserving Examples and Proposition 2.2 (Repaired) -/

/-- The scalar multiple `i I_2 ∈ ℂ^{2 × 2}` is invertible but not real-preserving. -/
theorem not_isRealPreserving_I_smul_one_fin_two :
    ¬ IsRealPreserving (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rintro ⟨_, hreal⟩
  have hinv : (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 := hreal ![1, 1] ![1, 0] 0
  simp only [tubalMulComplex_apply, hinv, phiMap_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at h0
  norm_num at h0

private lemma map_ofReal_mul {p m n : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one {p : ℕ} :
    (1 : Matrix (Fin p) (Fin p) ℝ).map Complex.ofReal = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma isUnit_map_ofReal {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsUnit P) :
    IsUnit (P.map Complex.ofReal) := by
  rcases hP with ⟨u, rfl⟩
  refine ⟨⟨(u : Matrix (Fin p) (Fin p) ℝ).map Complex.ofReal,
    ((u⁻¹ : Units (Matrix (Fin p) (Fin p) ℝ)) : Matrix (Fin p) (Fin p) ℝ).map Complex.ofReal,
    ?_, ?_⟩, rfl⟩
  · rw [← map_ofReal_mul, Units.mul_inv, map_ofReal_one]
  · rw [← map_ofReal_mul, Units.inv_mul, map_ofReal_one]

private lemma inv_map_ofReal {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsUnit P) :
    (P.map Complex.ofReal)⁻¹ = P⁻¹.map Complex.ofReal := by
  apply Matrix.inv_eq_left_inv
  rw [← map_ofReal_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),
    map_ofReal_one]

/-- Repaired Proposition 2.2 (`p2.2`): the product `L P` of a `p × p` real-preserving matrix `L`
and any *real* invertible `p × p` matrix `P` is real-preserving. -/
theorem IsRealPreserving.mul_real_isUnit {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsUnit P) :
    IsRealPreserving (L * P.map Complex.ofReal) := by
  have hPc : IsUnit (P.map Complex.ofReal) := isUnit_map_ofReal hP
  refine ⟨hL.1.mul hPc, fun a b k ↦ ?_⟩
  have hinv : (L * P.map Complex.ofReal)⁻¹ = P⁻¹.map Complex.ofReal * L⁻¹ := by
    rw [Matrix.mul_inv_rev, inv_map_ofReal hP]
  have hphi : ∀ x : Fin p → ℝ,
      phiMap (L * P.map Complex.ofReal) x = phiMap L (P.mulVec x) := by
    intro x
    ext j
    simp only [phiMap_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct]
    push_cast
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hinner : tubalMulComplex (L * P.map Complex.ofReal) a b =
      (P⁻¹.map Complex.ofReal).mulVec (tubalMulComplex L (P.mulVec a) (P.mulVec b)) := by
    ext r
    simp only [tubalMulComplex_def, phiInvComplex_def, hphi, hinv, Matrix.mulVec_mulVec]
  rw [hinner]
  have hr := hL.2 (P.mulVec a) (P.mulVec b)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Complex.mul_im, hr j]
  simp

/-- Counterexample to the unguarded statement of Proposition 2.2 (`p2.2`) when `P` is allowed
to be a complex invertible matrix: `I_2` is real-preserving and `i I_2` is invertible in
`ℂ^{2 × 2}`, yet `I_2 * (i I_2)` is not real-preserving. -/
theorem exists_isRealPreserving_and_isUnit_not_isRealPreserving_mul :
    ∃ L P : Matrix (Fin 2) (Fin 2) ℂ,
      IsRealPreserving L ∧ IsUnit P ∧ ¬ IsRealPreserving (L * P) := by
  refine ⟨1, Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_, ?_, ?_⟩
  · refine ⟨isUnit_one, fun a b k ↦ ?_⟩
    simp [tubalMulComplex_apply, phiMap_apply, Matrix.one_apply]
  · rw [Matrix.isUnit_iff_isUnit_det]
    simp
  · simpa using not_isRealPreserving_I_smul_one_fin_two

/-- The `3 × 3` orthogonal matrix `P` in Example 2.3 (`ex2.3`). -/
noncomputable def example2_3_P : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0;
     Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0;
     0, 0, 1]

/-- `example2_3_P` belongs to the orthogonal group `O(3)`. -/
theorem example2_3_P_mem_orthogonalGroup :
    example2_3_P ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example2_3_P, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Example 2.3 (`ex2.3`): `P * F_3` is not real-preserving even though `P` is orthogonal and
`F_3` is real-preserving. -/
theorem example2_3_not_isRealPreserving :
    ¬ IsRealPreserving (example2_3_P.map Complex.ofReal * unnormDftMatrix 3) := by
  rintro ⟨_, hreal⟩
  have hP_symm : example2_3_P * example2_3_P = 1 := by
    have ho := example2_3_P_mem_orthogonalGroup
    rw [Matrix.mem_orthogonalGroup_iff] at ho
    have htr : example2_3_P.transpose = example2_3_P := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [example2_3_P]
    simpa [htr] using ho
  have hP_isUnit : IsUnit example2_3_P :=
    isUnit_iff_exists_inv.mpr ⟨example2_3_P, hP_symm⟩
  have hP_inv : example2_3_P⁻¹ = example2_3_P := Matrix.inv_eq_left_inv hP_symm
  have hinv : (example2_3_P.map Complex.ofReal * unnormDftMatrix 3)⁻¹ =
      (unnormDftMatrix 3)⁻¹ * example2_3_P.map Complex.ofReal := by
    rw [Matrix.mul_inv_rev, inv_map_ofReal hP_isUnit, hP_inv]
  have hω : Complex.exp (-2 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    have h1 : (-2 * Real.pi * Complex.I / 3 : ℂ) =
        (-((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, h23,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hω2 : Complex.exp (-4 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    have h1 : (-4 * Real.pi * Complex.I / 3 : ℂ) =
        (-2 * Real.pi * Complex.I / 3) + (-2 * Real.pi * Complex.I / 3) := by ring
    have hsq : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 = 3 / 4 := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, div_pow]
      have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      rw [h3]; norm_num
    calc
      Complex.exp (-4 * Real.pi * Complex.I / 3)
        = Complex.exp (-2 * Real.pi * Complex.I / 3) *
            Complex.exp (-2 * Real.pi * Complex.I / 3) := by rw [h1, Complex.exp_add]
      _ = 1 / 4 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I +
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by rw [hω]; ring
      _ = -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
          rw [Complex.I_sq, hsq]; ring
  have him := hreal ![1, 2, 3] ![3, 4, 5] 0
  rw [tubalMulComplex_apply, hinv] at him
  simp only [phiMap_apply, Fin.sum_univ_three, Matrix.mul_apply, Matrix.map_apply,
    example2_3_P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at him
  simp only [unnormDftMatrix_inv_apply] at him
  simp only [unnormDftMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_mul, zero_div,
    Complex.exp_zero, mul_one] at him
  have hexp12 : Complex.exp (-2 * Real.pi * Complex.I * 2 / 3) =
      Complex.exp (-4 * Real.pi * Complex.I / 3) := by congr 1; ring
  have hexp22 : Complex.exp (-2 * Real.pi * Complex.I * 2 * 2 / 3) =
      Complex.exp (-2 * Real.pi * Complex.I / 3) := by
    have harg : (-2 * Real.pi * Complex.I * 2 * 2 / 3 : ℂ) =
        (-2 * Real.pi * Complex.I / 3) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp12, hexp22, hω, hω2] at him
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at him
  simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_ofNat_im,
    Complex.neg_im] at him
  ring_nf at him
  have hsq2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  rw [hsq2] at him
  have hpos : 0 < Real.sqrt 2 * √3 * (5 / 4) + √3 * (1 / 2) := by
    positivity
  linarith

/-! ### Theorem 2.4: Unit Tubal Scalar and Invertibility in `𝕂_p(L)` -/

/-- Theorem 2.4 (`e2.5`): formula `e_L(k) = Re(∑_j L⁻¹_{kj})` for the unit tubal scalar. -/
theorem tubalOne_apply {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (k : Fin p) :
    tubalOne L k = (∑ j : Fin p, L⁻¹ k j).re := by
  simp [tubalOne, phiInvMap_apply]

/-- Theorem 2.4 (DFT specialization): for the unnormalized DFT matrix `F`, `e_F(0) = 1` and
`e_F(k) = 0` for `k ≠ 0`. -/
theorem tubalOne_unnormDftMatrix (p : ℕ) [NeZero p] (k : Fin p) :
    tubalOne (unnormDftMatrix p) k = if k = 0 then 1 else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [tubalOne_apply]
  have hsum : (∑ j : Fin p, (unnormDftMatrix p)⁻¹ k j) = if k = 0 then 1 else 0 := by
    simp only [unnormDftMatrix_inv_apply]
    rw [← Finset.mul_sum]
    have hrew : (∑ j : Fin p, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ))) =
        ∑ j : Fin p,
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((-k : ℤ) : ℂ) / (p : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; push_cast; ring
    rw [hrew, sum_exp_dft_eq]
    have hdiv_iff : (p : ℤ) ∣ (-k : ℤ) ↔ k = 0 := by
      rw [dvd_neg, Int.ofNat_dvd_left]
      constructor
      · intro h
        ext
        exact Nat.eq_zero_of_dvd_of_lt h k.2
      · rintro rfl; simp
    split_ifs with hk1 hk2 hk2
    · exact inv_mul_cancel₀ hp0
    · exact False.elim (hk2 (hdiv_iff.mp hk1))
    · exact False.elim (hk1 (hdiv_iff.mpr hk2))
    · simp
  rw [hsum]
  split_ifs <;> simp

/-- For any real-preserving matrix `L`, `L⁻¹ 1` is real, so `φ_L(e_L) = 1`. -/
theorem isRealVec_phiInvComplex_one {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsRealPreserving L) :
    IsRealVec (phiInvComplex L (fun _ ↦ 1)) := by
  set e : Fin p → ℂ := phiInvComplex L (fun _ ↦ 1)
  set a : Fin p → ℝ := reVec e
  set b : Fin p → ℝ := fun k ↦ (e k).im
  have he : e = ofRealVec a + Complex.I • ofRealVec b := by
    ext k
    apply Complex.ext <;> simp [a, b]
  have hLe : phiMap L a + Complex.I • phiMap L b = fun _ ↦ 1 := by
    have h1 : L.mulVec e = fun _ ↦ 1 := by
      dsimp only [e]
      rw [phiInvComplex_def, Matrix.mulVec_mulVec, mul_inv_of_isUnit hL.1, Matrix.one_mulVec]
    have h2 : L.mulVec e = phiMap L a + Complex.I • phiMap L b := by
      ext k
      simp only [he, phiMap_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
        ofRealVec_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      ring
    exact h2.symm.trans h1
  have hLb_sq : hadamardVec (phiMap L b) (phiMap L b) = 0 := by
    have hhad : hadamardVec (phiMap L a) (phiMap L b) +
        Complex.I • hadamardVec (phiMap L b) (phiMap L b) = phiMap L b := by
      ext k
      have hk := congr_fun hLe k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      calc
        phiMap L a k * phiMap L b k + Complex.I * (phiMap L b k * phiMap L b k)
          = (phiMap L a k + Complex.I * phiMap L b k) * phiMap L b k := by ring
        _ = 1 * phiMap L b k := by rw [hk]
        _ = phiMap L b k := one_mul _
    have hinv_eq : tubalMulComplex L a b + Complex.I • tubalMulComplex L b b = ofRealVec b := by
      have h3 : L⁻¹.mulVec (hadamardVec (phiMap L a) (phiMap L b) +
          Complex.I • hadamardVec (phiMap L b) (phiMap L b)) =
          tubalMulComplex L a b + Complex.I • tubalMulComplex L b b := by
        ext k
        simp only [tubalMulComplex_apply, hadamardVec_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
        ring
      rw [← h3, hhad]
      exact phiInvComplex_phiMap hL.1 b
    have hbb_zero : tubalMulComplex L b b = 0 := by
      ext k
      have him := congr_arg Complex.im (congr_fun hinv_eq k)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, ofRealVec_apply,
        Complex.ofReal_im] at him
      have him_ab : (tubalMulComplex L a b k).im = 0 := hL.2 a b k
      have him_bb : (tubalMulComplex L b b k).im = 0 := hL.2 b b k
      have hre0 : (tubalMulComplex L b b k).re = 0 := by linarith
      exact Complex.ext hre0 him_bb
    have h4 : L.mulVec (tubalMulComplex L b b) = hadamardVec (phiMap L b) (phiMap L b) := by
      rw [tubalMulComplex_def, phiInvComplex_def, Matrix.mulVec_mulVec, mul_inv_of_isUnit hL.1,
        Matrix.one_mulVec]
    rw [← h4, hbb_zero]
    ext k; simp
  have hb_zero : b = 0 := by
    apply mulVec_ofRealVec_injective hL.1
    ext k
    have hk := congr_fun hLb_sq k
    simp only [hadamardVec_apply, Pi.zero_apply, mul_self_eq_zero] at hk
    simpa using hk
  intro k
  exact congr_fun hb_zero k

@[simp]
theorem phiMap_tubalOne {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L) :
    phiMap L (tubalOne L) = fun _ ↦ 1 :=
  phiMap_phiInvMap_of_isRealVec hL.1 (isRealVec_phiInvComplex_one hL)

@[simp]
theorem tubalMul_tubalOne {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a : Fin p → ℝ) :
    tubalMul L a (tubalOne L) = a := by
  apply mulVec_ofRealVec_injective hL.1
  rw [phiMap_tubalMul hL, phiMap_tubalOne hL]
  ext k; simp

@[simp]
theorem tubalOne_tubalMul {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a : Fin p → ℝ) :
    tubalMul L (tubalOne L) a = a := by
  rw [tubalMul_comm hL, tubalMul_tubalOne hL]

/-- Theorem 2.4 (`e2.6`): `a ∈ 𝕂_p(L)` has a multiplicative inverse in `𝕂_p(L)` if and only if
`φ_L(a)(j) ≠ 0` for all `j : Fin p`, with explicit inverse formula. -/
theorem isUnit_tubal_iff {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    (a : Fin p → ℝ) :
    (∃ b : Fin p → ℝ, tubalMul L a b = tubalOne L) ↔ ∀ j : Fin p, phiMap L a j ≠ 0 := by
  constructor
  · rintro ⟨b, hb⟩ j hj
    have h1 := congr_fun (congr_arg (phiMap L) hb) j
    rw [phiMap_tubalMul hL, phiMap_tubalOne hL, hadamardVec_apply, hj, zero_mul] at h1
    exact zero_ne_one h1
  · intro hnz
    let c : Fin p → ℂ := fun j ↦ (phiMap L a j)⁻¹
    let e : Fin p → ℂ := phiInvComplex L c
    let u : Fin p → ℝ := reVec e
    let v : Fin p → ℝ := fun k ↦ (e k).im
    have he : e = ofRealVec u + Complex.I • ofRealVec v := by
      ext k; apply Complex.ext <;> simp [u, v]
    have hLe : phiMap L u + Complex.I • phiMap L v = c := by
      have h1 : L.mulVec e = c := by
        dsimp only [e]
        rw [phiInvComplex_def, Matrix.mulVec_mulVec, mul_inv_of_isUnit hL.1, Matrix.one_mulVec]
      have h2 : L.mulVec e = phiMap L u + Complex.I • phiMap L v := by
        ext k
        simp only [he, phiMap_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
          ofRealVec_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
        ring
      exact h2.symm.trans h1
    let w : Fin p → ℝ := tubalMul L a v
    have hLw : phiMap L w = hadamardVec (phiMap L a) (phiMap L v) := phiMap_tubalMul hL a v
    have hhad : hadamardVec (phiMap L w) (phiMap L u) +
        Complex.I • hadamardVec (phiMap L w) (phiMap L v) = phiMap L v := by
      ext j
      have hj := congr_fun hLe j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      have h1 : phiMap L a j * (phiMap L u j + Complex.I * phiMap L v j) = 1 := by
        rw [hj]
        exact mul_inv_cancel₀ (hnz j)
      have hwj : phiMap L w j = phiMap L a j * phiMap L v j := congr_fun hLw j
      rw [hadamardVec_apply, hadamardVec_apply, hwj]
      calc
        phiMap L a j * phiMap L v j * phiMap L u j +
            Complex.I * (phiMap L a j * phiMap L v j * phiMap L v j)
          = (phiMap L a j * (phiMap L u j + Complex.I * phiMap L v j)) * phiMap L v j := by ring
        _ = 1 * phiMap L v j := by rw [h1]
        _ = phiMap L v j := one_mul _
    have hinv_eq : tubalMulComplex L w u + Complex.I • tubalMulComplex L w v = ofRealVec v := by
      have h3 : L⁻¹.mulVec (hadamardVec (phiMap L w) (phiMap L u) +
          Complex.I • hadamardVec (phiMap L w) (phiMap L v)) =
          tubalMulComplex L w u + Complex.I • tubalMulComplex L w v := by
        ext k
        simp only [tubalMulComplex_apply, hadamardVec_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
        ring
      rw [← h3, hhad]
      exact phiInvComplex_phiMap hL.1 v
    have hwv_zero : tubalMulComplex L w v = 0 := by
      ext k
      have him := congr_arg Complex.im (congr_fun hinv_eq k)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, ofRealVec_apply,
        Complex.ofReal_im] at him
      have him_wu : (tubalMulComplex L w u k).im = 0 := hL.2 w u k
      have him_wv : (tubalMulComplex L w v k).im = 0 := hL.2 w v k
      have hre0 : (tubalMulComplex L w v k).re = 0 := by linarith
      exact Complex.ext hre0 him_wv
    have hLv_zero : phiMap L v = 0 := by
      have h4 : L.mulVec (tubalMulComplex L w v) = hadamardVec (phiMap L w) (phiMap L v) := by
        rw [tubalMulComplex_def, phiInvComplex_def, Matrix.mulVec_mulVec, mul_inv_of_isUnit hL.1,
          Matrix.one_mulVec]
      rw [hwv_zero] at h4
      ext j
      have hj := congr_fun h4 j
      have hwj : phiMap L w j = phiMap L a j * phiMap L v j := congr_fun hLw j
      simp only [Matrix.mulVec_zero, Pi.zero_apply, hadamardVec_apply, hwj] at hj
      have hj' : phiMap L a j * (phiMap L v j * phiMap L v j) = 0 := by
        linear_combination -hj
      rcases mul_eq_zero.mp hj' with ha0 | hv2
      · exact False.elim (hnz j ha0)
      · exact mul_self_eq_zero.mp hv2
    have hv_zero : v = 0 := mulVec_ofRealVec_injective hL.1 (hLv_zero.trans (phiMap_zero L).symm)
    refine ⟨u, ?_⟩
    apply mulVec_ofRealVec_injective hL.1
    rw [phiMap_tubalMul hL, phiMap_tubalOne hL]
    have hLu : phiMap L u = c := by
      have h1 := hLe
      rw [hv_zero, phiMap_zero, smul_zero, add_zero] at h1
      exact h1
    rw [hLu]
    ext j
    have hcj : c j = (phiMap L a j)⁻¹ := rfl
    rw [hadamardVec_apply, hcj]
    exact mul_inv_cancel₀ (hnz j)

/-- Theorem 2.4 (`e2.6`, explicit formula): when `φ_L(a)(j) ≠ 0` for all `j`, the inverse
element `b = φ_L⁻¹(j ↦ (φ_L(a)(j))⁻¹)` satisfies `a ⊙_L b = e_L` and has components
`b(k) = Re(∑_j L⁻¹_{kj} / ∑_i L_{ji} a(i))`. -/
theorem tubalInv_apply {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsRealPreserving L)
    {a : Fin p → ℝ} (hnz : ∀ j : Fin p, phiMap L a j ≠ 0) :
    let b : Fin p → ℝ := phiInvMap L fun j ↦ (phiMap L a j)⁻¹
    tubalMul L a b = tubalOne L ∧
      ∀ k : Fin p, b k = (∑ j : Fin p, L⁻¹ k j / ∑ i : Fin p, L j i * (a i : ℂ)).re := by
  intro b
  rcases (isUnit_tubal_iff hL a).mpr hnz with ⟨b', hb'⟩
  have hb_eq : b' = b := by
    apply mulVec_ofRealVec_injective hL.1
    have h1 := congr_arg (phiMap L) hb'
    rw [phiMap_tubalMul hL, phiMap_tubalOne hL] at h1
    have hphi_b' : phiMap L b' = fun j ↦ (phiMap L a j)⁻¹ := by
      ext j
      have hj := congr_fun h1 j
      simp only [hadamardVec_apply] at hj
      exact eq_inv_of_mul_eq_one_right hj
    have hreal : IsRealVec (phiInvComplex L fun j ↦ (phiMap L a j)⁻¹) := by
      rw [← hphi_b', phiInvComplex_phiMap hL.1]
      exact isRealVec_ofRealVec b'
    rw [hphi_b', phiMap_phiInvMap_of_isRealVec hL.1 hreal]
  refine ⟨hb_eq ▸ hb', fun k ↦ ?_⟩
  simp [b, phiInvMap_apply, phiMap_apply, div_eq_mul_inv]

/-! ### Section 2.2: Doubly Real-Preserving Transformations and Tubal Transpose -/

private lemma psiComplex_unnormDftMatrix_eq (p : ℕ) [NeZero p] (a : Fin p → ℝ) (k : Fin p) :
    psiComplex (unnormDftMatrix p) a k =
      ∑ i : Fin p,
        (if (p : ℤ) ∣ ((i : ℤ) + (k : ℤ)) then ((a i : ℝ) : ℂ) else 0) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [psiComplex_apply, unnormDftMatrix_inv_apply, phiMap_apply]
  simp only [unnormDftMatrix, Matrix.of_apply, star_sum, star_mul, Complex.star_def]
  have hrearr : (∑ l : Fin p, ((p : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) *
        ∑ i : Fin p, (starRingEnd ℂ) (a i : ℂ) *
          (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)))) =
      ∑ i : Fin p, (a i : ℂ) * (((p : ℂ)⁻¹) *
        ∑ l : Fin p, Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) *
          ((-( (i : ℤ) + (k : ℤ) ) : ℤ) : ℂ) / (p : ℂ))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast
    have hconj : (starRingEnd ℂ)
        (Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        map_natCast, map_ofNat]
      ring
    rw [hconj, Complex.conj_ofReal]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (-((i : ℂ) + (k : ℂ))) / (p : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    calc
      (p : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) *
          ((a i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)))
        = (a i : ℂ) * ((p : ℂ)⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (p : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (i : ℂ) / (p : ℂ)))) := by ring
      _ = (a i : ℂ) * ((p : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) *
              (-((i : ℂ) + (k : ℂ))) / (p : ℂ))) := by
          rw [hexp]
  rw [hrearr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sum_exp_dft_eq, dvd_neg]
  split_ifs <;> simp [inv_mul_cancel₀ hp0]

/-- Proposition 2.5 (`p2.3`): explicit formula for `ψ_F(a)` under the unnormalized DFT matrix
`F` and proof that `F` is doubly real-preserving. -/
theorem psi_unnormDftMatrix_apply (p : ℕ) [NeZero p] (a : Fin p → ℝ) (k : Fin p) :
    tubalTranspose (unnormDftMatrix p) a k =
      if hk : (k : ℕ) = 0 then a ⟨0, NeZero.pos p⟩
      else a ⟨p - k, Nat.sub_lt (NeZero.pos p) (Nat.pos_of_ne_zero hk)⟩ := by
  rw [tubalTranspose_apply, psiComplex_unnormDftMatrix_eq, Complex.re_sum]
  split_ifs with hk
  · have hk0 : k = ⟨0, NeZero.pos p⟩ := Fin.ext hk
    subst hk0
    rw [Finset.sum_eq_single ⟨0, NeZero.pos p⟩]
    · simp
    · intro i _ hi
      have hndiv : ¬ (p : ℤ) ∣ (i : ℤ) := by
        rw [Int.ofNat_dvd_left]
        intro hd
        exact hi (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd i.2))
      simp [hndiv]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · let i₀ : Fin p := ⟨p - k, Nat.sub_lt (NeZero.pos p) (Nat.pos_of_ne_zero hk)⟩
    have hi₀_val : (i₀ : ℕ) = p - (k : ℕ) := rfl
    rw [Finset.sum_eq_single i₀]
    · have hk_lt := k.2
      have hdiv : (p : ℤ) ∣ ((i₀ : ℤ) + (k : ℤ)) := by
        refine ⟨1, ?_⟩
        omega
      simp only [hdiv, ↓reduceIte, Complex.ofReal_re, i₀]
    · intro i _ hi
      have hndiv : ¬ (p : ℤ) ∣ ((i : ℤ) + (k : ℤ)) := by
        rw [← Nat.cast_add, Int.ofNat_dvd_left]
        intro hd
        have hi_lt := i.2
        have hk_lt := k.2
        rcases hd with ⟨q, hq⟩
        have hq_ne0 : q ≠ 0 := by
          intro hq0; subst hq0; omega
        have hq_lt2 : q < 2 := by
          by_contra hge
          have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega)
          omega
        have hq1 : q = 1 := by omega
        subst hq1
        exact hi (Fin.ext (by omega))
      simp [hndiv]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Proposition 2.5 (second conclusion): the unnormalized DFT matrix `F` is doubly
real-preserving. -/
theorem unnormDftMatrix_isDoublyRealPreserving (p : ℕ) [NeZero p] :
    IsDoublyRealPreserving (unnormDftMatrix p) := by
  refine ⟨unnormDftMatrix_isRealPreserving p, fun a k ↦ ?_⟩
  rw [psiComplex_unnormDftMatrix_eq, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs <;> simp

/-- Every real invertible matrix `P : Matrix (Fin p) (Fin p) ℝ` embeds as a doubly
real-preserving transformation. -/
theorem real_isUnit_isDoublyRealPreserving {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsUnit P) :
    IsDoublyRealPreserving (P.map Complex.ofReal) := by
  have hPc : IsUnit (P.map Complex.ofReal) := isUnit_map_ofReal hP
  have hinv : (P.map Complex.ofReal)⁻¹ = P⁻¹.map Complex.ofReal := inv_map_ofReal hP
  refine ⟨⟨hPc, fun a b k ↦ ?_⟩, fun a k ↦ ?_⟩
  · simp [tubalMulComplex_apply, hinv, phiMap_apply, Complex.im_sum]
  · simp [psiComplex_apply, hinv, phiMap_apply, Complex.im_sum]

/-- Repaired Proposition 2.6 (`p2.4a`): the product `L P` of a `p × p` doubly real-preserving
matrix `L` and any *real* invertible `p × p` matrix `P` is doubly real-preserving. -/
theorem IsDoublyRealPreserving.mul_real_isUnit {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsUnit P) :
    IsDoublyRealPreserving (L * P.map Complex.ofReal) := by
  refine ⟨hL.1.mul_real_isUnit hP, fun a k ↦ ?_⟩
  have hinv : (L * P.map Complex.ofReal)⁻¹ = P⁻¹.map Complex.ofReal * L⁻¹ := by
    rw [Matrix.mul_inv_rev, inv_map_ofReal hP]
  have hphi : phiMap (L * P.map Complex.ofReal) a = phiMap L (P.mulVec a) := by
    ext j
    simp only [phiMap_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct]
    push_cast
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hinner : psiComplex (L * P.map Complex.ofReal) a =
      (P⁻¹.map Complex.ofReal).mulVec (psiComplex L (P.mulVec a)) := by
    ext r
    simp only [psiComplex_def, phiInvComplex_def, hphi, hinv, Matrix.mulVec_mulVec]
  rw [hinner]
  have hr := hL.2 (P.mulVec a)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Complex.mul_im, hr j]
  simp

/-- Counterexample to the unguarded statement of Proposition 2.6 (`p2.4a`) when `P` is allowed
to be complex. -/
theorem exists_isDoublyRealPreserving_and_isUnit_not_isDoublyRealPreserving_mul :
    ∃ L P : Matrix (Fin 2) (Fin 2) ℂ,
      IsDoublyRealPreserving L ∧ IsUnit P ∧ ¬ IsDoublyRealPreserving (L * P) := by
  refine ⟨1, Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_, ?_, ?_⟩
  · refine ⟨⟨isUnit_one, fun a b k ↦ ?_⟩, fun a k ↦ ?_⟩
    · simp [tubalMulComplex_apply, phiMap_apply, Matrix.one_apply]
    · simp [psiComplex_apply, phiMap_apply, Matrix.one_apply]
  · rw [Matrix.isUnit_iff_isUnit_det]
    simp
  · intro hLP
    exact not_isRealPreserving_I_smul_one_fin_two (by simpa using hLP.1)

theorem phiMap_tubalTranspose {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (a : Fin p → ℝ) :
    phiMap L (tubalTranspose L a) = conjVec (phiMap L a) :=
  phiMap_phiInvMap_of_isRealVec hL.1.1 (hL.2 a)

/-- Proposition 2.7 (`p2.4`, part 1): `(aᵀ)ᵀ = a` for any doubly real-preserving `L`. -/
theorem tubalTranspose_involutive {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (a : Fin p → ℝ) :
    tubalTranspose L (tubalTranspose L a) = a := by
  apply mulVec_ofRealVec_injective hL.1.1
  rw [phiMap_tubalTranspose hL, phiMap_tubalTranspose hL]
  ext k; simp

/-- Proposition 2.7 (`p2.4`, part 2): `(a ⊙_L b)ᵀ = bᵀ ⊙_L aᵀ` for any doubly
real-preserving `L`. -/
theorem tubalTranspose_tubalMul {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (a b : Fin p → ℝ) :
    tubalTranspose L (tubalMul L a b) = tubalMul L (tubalTranspose L b) (tubalTranspose L a) := by
  apply mulVec_ofRealVec_injective hL.1.1
  rw [phiMap_tubalTranspose hL, phiMap_tubalMul hL.1, phiMap_tubalMul hL.1,
    phiMap_tubalTranspose hL, phiMap_tubalTranspose hL]
  ext k; simp [mul_comm]

theorem tubalTranspose_add {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (a b : Fin p → ℝ) :
    tubalTranspose L (a + b) = tubalTranspose L a + tubalTranspose L b := by
  apply mulVec_ofRealVec_injective hL.1.1
  rw [phiMap_add, phiMap_tubalTranspose hL, phiMap_tubalTranspose hL, phiMap_tubalTranspose hL,
    phiMap_add]
  ext k; simp

@[simp]
theorem tubalTranspose_zero {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) :
    tubalTranspose L 0 = 0 := by
  apply mulVec_ofRealVec_injective hL.1.1
  rw [phiMap_tubalTranspose hL, phiMap_zero]
  ext k; simp

/-- Theorem 2.8 (part 1): if `L` is doubly real-preserving and `a ∈ 𝕊_p`, then `φ_L(a)` is real. -/
theorem phiMap_isRealVec_of_isSymmetricTubal {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) {a : Fin p → ℝ} (ha : IsSymmetricTubal L a) :
    IsRealVec (phiMap L a) := by
  intro k
  have h1 := congr_fun (phiMap_tubalTranspose hL a) k
  rw [ha] at h1
  simp only [conjVec_apply, Complex.star_def] at h1
  have him := congr_arg Complex.im h1
  simp only [Complex.conj_im] at him
  linarith

/-- Theorem 2.8 (part 2a): when `L` is real, `φ_L` maps `𝕊_p` into `𝕊_p`. -/
theorem phiMap_isSymmetricTubal_of_real {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsUnit P) (a : Fin p → ℝ) :
    IsSymmetricTubal (P.map Complex.ofReal) (reVec (phiMap (P.map Complex.ofReal) a)) := by
  have hL := real_isUnit_isDoublyRealPreserving hP
  apply mulVec_ofRealVec_injective hL.1.1
  rw [phiMap_tubalTranspose hL]
  ext k
  simp [conjVec_apply, phiMap_apply, Complex.conj_ofReal]

/-- Theorem 2.8 (part 2b): when `L = F` is the unnormalized DFT matrix, `φ_F` maps `𝕊_p` into
real vectors in `𝕊_p`. -/
theorem phiMap_isSymmetricTubal_unnormDftMatrix (p : ℕ) [NeZero p] {a : Fin p → ℝ}
    (ha : IsSymmetricTubal (unnormDftMatrix p) a) :
    IsRealVec (phiMap (unnormDftMatrix p) a) ∧
      IsSymmetricTubal (unnormDftMatrix p) (reVec (phiMap (unnormDftMatrix p) a)) := by
  refine ⟨phiMap_isRealVec_of_isSymmetricTubal (unnormDftMatrix_isDoublyRealPreserving p) ha, ?_⟩
  ext k
  rw [psi_unnormDftMatrix_apply]
  split_ifs with hk
  · have hk0 : k = ⟨0, NeZero.pos p⟩ := Fin.ext hk
    rw [hk0]
  · simp only [reVec_apply, phiMap_apply, unnormDftMatrix, Matrix.of_apply]
    have hconj_eq : ∀ i : Fin p,
        ((Complex.exp (-2 * Real.pi * Complex.I *
          ((⟨p - k, Nat.sub_lt (NeZero.pos p) (Nat.pos_of_ne_zero hk)⟩ : Fin p) : ℂ) *
          (i : ℂ) / (p : ℂ)) * (a i : ℂ)).re) =
        ((Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (p : ℂ)) *
          (a i : ℂ)).re) := by
      intro i
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have hcast : ((⟨p - k, Nat.sub_lt (NeZero.pos p) (Nat.pos_of_ne_zero hk)⟩ : Fin p) : ℂ) =
          (p : ℂ) - (k : ℂ) := by
        simp [Nat.cast_sub (Nat.le_of_lt k.2)]
      rw [hcast]
      have harg : -2 * Real.pi * Complex.I * ((p : ℂ) - (k : ℂ)) * (i : ℂ) / (p : ℂ) =
          (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (p : ℂ)) +
          (-i : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hp0]
        ring
      have hstar_arg : (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (p : ℂ)) =
          (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (p : ℂ)) := by
        simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
          map_natCast, map_ofNat]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hstar_arg,
        Complex.exp_conj]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [Complex.re_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hconj_eq i

/-- Theorem 2.9: for any doubly real-preserving `L` and `a ∈ 𝕂_p`, `aᵀ ⊙_L a` is symmetric and
positive semi-definite. -/
theorem isPsdTubal_transpose_mul_self {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (a : Fin p → ℝ) :
    IsPsdTubal L (tubalMul L (tubalTranspose L a) a) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [IsSymmetricTubal, tubalTranspose_tubalMul hL, tubalTranspose_involutive hL]
  · rw [phiMap_tubalMul hL.1, hadamardVec_apply, phiMap_tubalTranspose hL, conjVec_apply]
    have hmul : star (phiMap L a k) * phiMap L a k = (Complex.normSq (phiMap L a k) : ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj _
    rw [hmul, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

theorem isSymmetricTubal_transpose_mul_self {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (a : Fin p → ℝ) :
    IsSymmetricTubal L (tubalMul L (tubalTranspose L a) a) :=
  (isPsdTubal_transpose_mul_self hL a).1

/-- When `L` is a real invertible matrix, every tubal scalar `a ∈ 𝕂_p` is symmetric (`a ∈ 𝕊_p`). -/
theorem isSymmetricTubal_of_real {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsUnit P)
    (a : Fin p → ℝ) :
    IsSymmetricTubal (P.map Complex.ofReal) a := by
  have hL := real_isUnit_isDoublyRealPreserving hP
  apply mulVec_ofRealVec_injective hL.1.1
  rw [phiMap_tubalTranspose hL]
  ext k
  simp [conjVec_apply, phiMap_apply, Complex.conj_ofReal]

/-- The zero tubal scalar is symmetric (`0 ∈ 𝕊_p`). -/
theorem isSymmetricTubal_zero {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) :
    IsSymmetricTubal L 0 :=
  tubalTranspose_zero hL

/-- The symmetric tubal scalars `𝕊_p` are closed under addition. -/
theorem isSymmetricTubal_add {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) {a b : Fin p → ℝ}
    (ha : IsSymmetricTubal L a) (hb : IsSymmetricTubal L b) :
    IsSymmetricTubal L (a + b) := by
  rw [IsSymmetricTubal, tubalTranspose_add hL, ha, hb]

/-- The symmetric tubal scalars `𝕊_p` are closed under real scalar multiplication. -/
theorem isSymmetricTubal_smul {p : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (r : ℝ) {a : Fin p → ℝ}
    (ha : IsSymmetricTubal L a) :
    IsSymmetricTubal L (r • a) := by
  apply mulVec_ofRealVec_injective hL.1.1
  rw [phiMap_tubalTranspose hL, phiMap_smul]
  have hphi : conjVec (phiMap L a) = phiMap L a := by
    rw [← phiMap_tubalTranspose hL, ha]
  ext k
  have hk := congr_fun hphi k
  simp only [conjVec_apply, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal] at hk ⊢
  rw [hk]

end Papers.arxiv_2105_00793
