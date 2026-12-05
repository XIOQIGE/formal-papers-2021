module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong, "A unified approach to
   higher order discrete and smooth isoperimetric inequalities", arXiv:2111.13352,
   https://arxiv.org/abs/2111.13352, DOI: https://doi.org/10.1112/mtk.12238. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel

/-!
# Discrete Fourier Calculus on Finite Complex Sequences

Formalization of the discrete Fourier calculus on finite complex sequences `Fin k → ℂ` from
Section 3 (`\label{sec background}`) of `arXiv:2111.13352v2` (*A unified approach to higher order
discrete and smooth isoperimetric inequalities*).

Working on `Fin k → ℂ` and bridging to `ZMod.dft` and `ZMod.cyclicTranslate` from
`PaperLib.Analysis.Fourier.CyclicPlancherel` via `ZMod.finEquiv`, this module establishes the
discrete Fourier expansion, cyclic difference and shift multiplier laws, summation by parts,
orthogonality of regular $k$-gon modes, and Parseval's identity for iterated cyclic differences.

## Main declarations

* `Papers.«arxiv-2111.13352».DiscreteFourier.omega`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.regularKgon`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.finInner`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.finL2Sq`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.cycDiff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.iterCycDiff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.cycShiftRight`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.fourierCoeff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.finToZMod`.
* `Papers.«arxiv-2111.13352».DiscreteFourier.fourier_expansion`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.cycDiff_regularKgon`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.cycShiftRight_regularKgon`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.finInner_regularKgon`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.fourierCoeff_regularKgon`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.fourierCoeff_regularKgon_nat`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.finL2Sq_regularKgon`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.finInner_cycShiftRight_iterCycDiff_two`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.finL2Sq_iterCycDiff_eq`.

## Source correspondence

* `main.tex` (`arXiv:2111.13352v2`, Section 3):
  - Regular $k$-gon modes $R_n$, cyclic shift $\tau$, inner product, and cyclic differences:
    `omega`, `regularKgon`, `finInner`, `finL2Sq`, `cycDiff`, `iterCycDiff`,
    `cycShiftRight`, `fourierCoeff`, `finToZMod`, `fourier_expansion`, `cycDiff_regularKgon`,
    `cycShiftRight_regularKgon`, `finInner_cycShiftRight_iterCycDiff_two`.
  - Parseval identity `(3.3)` (`\eqref{parseval}`): `finL2Sq_iterCycDiff_eq`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ZMod

namespace Papers.arxiv_2111_13352.DiscreteFourier

/-! ### Section 1: Discrete Roots of Unity, Inner Product, and Cyclic Operators -/

section BasicObjects

/-- Primitive `k`-th root-of-unity exponential factor `exp (2 * π * I * ν / k)`. -/
noncomputable def omega (k ν : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ν / k)

/-- Definitional unfolding of `omega`. -/
theorem omega_def (k : ℕ) :
    omega k = fun ν : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * ν / k) := rfl

@[simp, grind =]
theorem omega_apply (k ν : ℕ) : omega k ν = Complex.exp (2 * Real.pi * Complex.I * ν / k) := rfl

/-- Zero-frequency evaluation of `omega`. -/
theorem omega_zero (k : ℕ) : omega k 0 = 1 := by simp [omega_apply]

/-- Additivity of exponents in `omega`. -/
theorem omega_add (k a b : ℕ) : omega k (a + b) = omega k a * omega k b := by
  simp only [omega_apply, Nat.cast_add, mul_add, add_div, Complex.exp_add]

/-- Multiplication in the frequency argument corresponds to exponentiation of `omega`. -/
theorem omega_mul (k a b : ℕ) : omega k (a * b) = omega k a ^ b := by
  simp only [omega_apply, Nat.cast_mul, ← Complex.exp_nat_mul]; congr 1; ring

/-- Complex conjugation inverts `omega`. -/
theorem star_omega (k ν : ℕ) : star (omega k ν) = (omega k ν)⁻¹ := by
  rw [omega_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Every `omega k ν` lies on the unit circle. -/
theorem norm_omega (k ν : ℕ) : ‖omega k ν‖ = 1 := by
  rw [omega_apply, show (2 : ℂ) * Real.pi * Complex.I * ν / k =
    ((2 * Real.pi * ν / k : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Squared distance from `omega k ν` to `1` in terms of `sin (ν * π / k)`. -/
theorem norm_sq_omega_sub_one (k ν : ℕ) :
    ‖omega k ν - 1‖ ^ 2 = 4 * Real.sin (ν * Real.pi / k) ^ 2 := by
  rw [omega_apply, show (2 : ℂ) * Real.pi * Complex.I * ν / k =
    ((2 * (ν * Real.pi / k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set θ : ℝ := ν * Real.pi / k
  rw [show (Real.cos (2 * θ) : ℂ) + Real.sin (2 * θ) * Complex.I - 1 =
      ((Real.cos (2 * θ) - 1 : ℝ) : ℂ) + Real.sin (2 * θ) * Complex.I by push_cast; ring,
    Complex.sq_norm, Complex.normSq_add_mul_I]
  linarith [Real.sin_sq_add_cos_sq (2 * θ), Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]

/-- The `n`-th regular `k`-gon vector `R_n(j) = exp (2 * π * I * n * j / k)` on `Fin k`. -/
noncomputable def regularKgon (k n : ℕ) : Fin k → ℂ := fun j ↦ omega k (n * j.1)

/-- Definitional unfolding of `regularKgon`. -/
theorem regularKgon_def (k n : ℕ) : regularKgon k n = fun j : Fin k ↦ omega k (n * j.1) := rfl

@[simp, grind =]
theorem regularKgon_apply (k n : ℕ) (j : Fin k) : regularKgon k n j = omega k (n * j.1) := rfl

/-- Standard Hermitian inner product `∑ j : Fin k, z j * star (w j)` on `Fin k → ℂ`. -/
def finInner {k : ℕ} (z w : Fin k → ℂ) : ℂ := ∑ j : Fin k, z j * star (w j)

/-- Definitional unfolding of `finInner`. -/
theorem finInner_def {k : ℕ} :
    (finInner : (Fin k → ℂ) → (Fin k → ℂ) → ℂ) = fun z w ↦ ∑ j : Fin k, z j * star (w j) := rfl

@[simp, grind =]
theorem finInner_apply {k : ℕ} (z w : Fin k → ℂ) : finInner z w = ∑ j : Fin k, z j * star (w j) :=
  rfl

/-- Conjugate symmetry of `finInner`. -/
theorem finInner_conj_symm {k : ℕ} (z w : Fin k → ℂ) : star (finInner z w) = finInner w z := by
  simp only [finInner_apply, star_sum, star_mul, star_star]

/-- Left additivity of `finInner`. -/
theorem finInner_add_left {k : ℕ} (z₁ z₂ w : Fin k → ℂ) :
    finInner (z₁ + z₂) w = finInner z₁ w + finInner z₂ w := by
  simp [finInner_apply, add_mul, Finset.sum_add_distrib]

/-- Left homogeneity of `finInner`. -/
theorem finInner_smul_left {k : ℕ} (c : ℂ) (z w : Fin k → ℂ) :
    finInner (c • z) w = c * finInner z w := by simp [finInner_apply, Finset.mul_sum, mul_assoc]

/-- Right homogeneity of `finInner` (conjugate-linear). -/
theorem finInner_smul_right {k : ℕ} (c : ℂ) (z w : Fin k → ℂ) :
    finInner z (c • w) = star c * finInner z w := by
  simp only [finInner_apply, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Squared Euclidean norm `∑ j : Fin k, ‖z j‖ ^ 2` on `Fin k → ℂ`. -/
noncomputable def finL2Sq {k : ℕ} (z : Fin k → ℂ) : ℝ := ∑ j : Fin k, ‖z j‖ ^ 2

/-- Definitional unfolding of `finL2Sq`. -/
theorem finL2Sq_def {k : ℕ} : (finL2Sq : (Fin k → ℂ) → ℝ) = fun z ↦ ∑ j : Fin k, ‖z j‖ ^ 2 := rfl

@[simp, grind =]
theorem finL2Sq_apply {k : ℕ} (z : Fin k → ℂ) : finL2Sq z = ∑ j : Fin k, ‖z j‖ ^ 2 := rfl

/-- Nonnegativity of `finL2Sq`. -/
theorem finL2Sq_nonneg {k : ℕ} (z : Fin k → ℂ) : 0 ≤ finL2Sq z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero characterization for `finL2Sq`. -/
theorem finL2Sq_eq_zero_iff {k : ℕ} (z : Fin k → ℂ) : finL2Sq z = 0 ↔ z = 0 := by
  rw [finL2Sq_apply, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]; simp [funext_iff]

/-- Complex cast of `finL2Sq z` equals `finInner z z`. -/
theorem finL2Sq_eq_finInner {k : ℕ} (z : Fin k → ℂ) : (finL2Sq z : ℂ) = finInner z z := by
  simp only [finL2Sq_apply, finInner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Squared Euclidean norm of `regularKgon k ν` equals `k`. -/
theorem finL2Sq_regularKgon (k ν : ℕ) : finL2Sq (regularKgon k ν) = (k : ℝ) := by
  rw [finL2Sq_apply]
  simp_rw [regularKgon_apply, norm_omega, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Polarization identity for `finL2Sq (z + w)`. -/
theorem finL2Sq_add {k : ℕ} (z w : Fin k → ℂ) :
    finL2Sq (z + w) = finL2Sq z + finL2Sq w + 2 * (finInner z w).re := by
  apply Complex.ofReal_injective
  have h1 : (finL2Sq (z + w) : ℂ) = finInner (z + w) (z + w) := finL2Sq_eq_finInner _
  have h2 : finInner (z + w) (z + w) =
      finInner z z + finInner w w + (finInner z w + finInner w z) := by
    simp only [finInner_apply, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have h3 : finInner z w + finInner w z = ((2 * (finInner z w).re : ℝ) : ℂ) := by
    rw [← finInner_conj_symm z w, Complex.star_def, Complex.add_conj]
  rw [h1, h2, h3, ← finL2Sq_eq_finInner, ← finL2Sq_eq_finInner]; push_cast; ring

/-- Scaling identity for `finL2Sq`. -/
theorem finL2Sq_smul {k : ℕ} (c : ℂ) (z : Fin k → ℂ) : finL2Sq (c • z) = ‖c‖ ^ 2 * finL2Sq z := by
  simp only [finL2Sq_apply, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Forward cyclic difference operator `(cycDiff z) j = z (finRotate k j) - z j`. -/
def cycDiff {k : ℕ} (z : Fin k → ℂ) : Fin k → ℂ := fun j ↦ z (finRotate k j) - z j

/-- Definitional unfolding of `cycDiff`. -/
theorem cycDiff_def {k : ℕ} :
    (cycDiff : (Fin k → ℂ) → Fin k → ℂ) = fun z j ↦ z (finRotate k j) - z j := rfl

@[simp, grind =]
theorem cycDiff_apply {k : ℕ} (z : Fin k → ℂ) (j : Fin k) :
    cycDiff z j = z (finRotate k j) - z j := rfl

/-- Additivity of `cycDiff`. -/
theorem cycDiff_add {k : ℕ} (z w : Fin k → ℂ) : cycDiff (z + w) = cycDiff z + cycDiff w := by
  ext j; simp only [cycDiff_apply, Pi.add_apply]; ring

/-- Complex linearity of `cycDiff`. -/
theorem cycDiff_smul {k : ℕ} (c : ℂ) (z : Fin k → ℂ) : cycDiff (c • z) = c • cycDiff z := by
  ext j; simp only [cycDiff_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `j`-th iterated cyclic difference `iterCycDiff j z = cycDiff^[j] z`. -/
def iterCycDiff {k : ℕ} (j : ℕ) (z : Fin k → ℂ) : Fin k → ℂ := cycDiff^[j] z

/-- Definitional unfolding of `iterCycDiff`. -/
theorem iterCycDiff_def {k : ℕ} (j : ℕ) :
    (iterCycDiff j : (Fin k → ℂ) → Fin k → ℂ) = cycDiff^[j] := rfl

@[simp, grind =]
theorem iterCycDiff_apply {k : ℕ} (j : ℕ) (z : Fin k → ℂ) (i : Fin k) :
    iterCycDiff j z i = (cycDiff^[j] z) i := rfl

/-- Zeroth iterated cyclic difference is the identity. -/
@[simp, grind =]
theorem iterCycDiff_zero {k : ℕ} (z : Fin k → ℂ) : iterCycDiff 0 z = z := rfl

/-- Successor recurrence for `iterCycDiff`: `iterCycDiff (j + 1) z = cycDiff (iterCycDiff j z)`. -/
theorem iterCycDiff_succ {k : ℕ} (j : ℕ) (z : Fin k → ℂ) :
    iterCycDiff (j + 1) z = cycDiff (iterCycDiff j z) := Function.iterate_succ_apply' cycDiff j z

/-- Right cyclic shift `(cycShiftRight z) j = z ((finRotate k).symm j)`. -/
def cycShiftRight {k : ℕ} (z : Fin k → ℂ) : Fin k → ℂ := fun j ↦ z ((finRotate k).symm j)

/-- Definitional unfolding of `cycShiftRight`. -/
theorem cycShiftRight_def {k : ℕ} :
    (cycShiftRight : (Fin k → ℂ) → Fin k → ℂ) = fun z j ↦ z ((finRotate k).symm j) := rfl

@[simp, grind =]
theorem cycShiftRight_apply {k : ℕ} (z : Fin k → ℂ) (j : Fin k) :
    cycShiftRight z j = z ((finRotate k).symm j) := rfl

/-- Isometry of `cycShiftRight` under `finL2Sq`. -/
theorem finL2Sq_cycShiftRight {k : ℕ} (z : Fin k → ℂ) : finL2Sq (cycShiftRight z) = finL2Sq z :=
  Fintype.sum_equiv (finRotate k).symm _ _ fun _ ↦ rfl

/-- Summation by parts: `⟨τ z'', z⟩ = -‖z'‖²`. -/
theorem finInner_cycShiftRight_iterCycDiff_two {k : ℕ} (z : Fin k → ℂ) :
    finInner (cycShiftRight (iterCycDiff 2 z)) z = -(finL2Sq (cycDiff z) : ℂ) := by
  let w : Fin k → ℂ := cycDiff z
  have hshift :
      ∀ j : Fin k, cycShiftRight (iterCycDiff 2 z) j = w j - w ((finRotate k).symm j) := by
    intro j
    rw [cycShiftRight_apply, iterCycDiff_succ, iterCycDiff_succ, iterCycDiff_zero]
    change cycDiff w ((finRotate k).symm j) = _
    rw [cycDiff_apply, Equiv.apply_symm_apply]
  have hswap : ∑ j : Fin k, w ((finRotate k).symm j) * star (z j) =
      ∑ i : Fin k, w i * star (z (finRotate k i)) :=
    Fintype.sum_equiv (finRotate k).symm _ _ fun j ↦ by simp only [Equiv.apply_symm_apply]
  rw [finInner_apply, finL2Sq_eq_finInner, finInner_apply]
  simp_rw [hshift, sub_mul, Finset.sum_sub_distrib, hswap, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [w, cycDiff_apply, star_sub]; ring

/-- `ν`-th discrete Fourier coefficient `(1 / k) * ∑ j, z j * star (regularKgon k ν j)`. -/
noncomputable def fourierCoeff (k : ℕ) (z : Fin k → ℂ) (ν : Fin k) : ℂ :=
  (k : ℂ)⁻¹ * ∑ j : Fin k, z j * star (regularKgon k ν j)

/-- Definitional unfolding of `fourierCoeff`. -/
theorem fourierCoeff_def (k : ℕ) (z : Fin k → ℂ) : fourierCoeff k z =
      fun ν : Fin k ↦ (k : ℂ)⁻¹ * ∑ j : Fin k, z j * star (regularKgon k ν j) := rfl

@[simp, grind =]
theorem fourierCoeff_apply (k : ℕ) (z : Fin k → ℂ) (ν : Fin k) :
    fourierCoeff k z ν = (k : ℂ)⁻¹ * ∑ j : Fin k, z j * star (regularKgon k ν j) := rfl

/-- Additivity of `fourierCoeff`. -/
theorem fourierCoeff_add (k : ℕ) (z w : Fin k → ℂ) (ν : Fin k) :
    fourierCoeff k (z + w) ν = fourierCoeff k z ν + fourierCoeff k w ν := by
  simp only [fourierCoeff_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex homogeneity of `fourierCoeff`. -/
theorem fourierCoeff_smul (k : ℕ) (c : ℂ) (z : Fin k → ℂ) (ν : Fin k) :
    fourierCoeff k (c • z) ν = c * fourierCoeff k z ν := by
  simp only [fourierCoeff_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- Zero-frequency Fourier coefficient is the average `(k : ℂ)⁻¹ * ∑ j, z j`. -/
theorem fourierCoeff_zero_eq {k : ℕ} (hk : 1 ≤ k) (z : Fin k → ℂ) :
    fourierCoeff k z ⟨0, hk⟩ = (k : ℂ)⁻¹ * ∑ j : Fin k, z j := by simp [fourierCoeff_apply]

/-- Zero-sum vectors are characterized by vanishing zero-frequency Fourier coefficient. -/
theorem sum_eq_zero_iff_fourierCoeff_zero {k : ℕ} (hk : 1 ≤ k) (z : Fin k → ℂ) :
    ∑ j : Fin k, z j = 0 ↔ fourierCoeff k z ⟨0, hk⟩ = 0 := by
  have hk0 : (k : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [fourierCoeff_zero_eq hk z, mul_eq_zero, or_iff_right hk0]

end BasicObjects

/-! ### Section 2: Bridge to `ZMod.dft` (`CyclicPlancherel`) and Parseval Identities -/

section ZModBridge

/-- Transport of sequences `Fin k → ℂ` to `ZMod k → ℂ` via `(ZMod.finEquiv k).symm`. -/
def finToZMod {k : ℕ} [NeZero k] (z : Fin k → ℂ) : ZMod k → ℂ :=
  fun x ↦ z ((ZMod.finEquiv k).symm x)

/-- Definitional unfolding of `finToZMod`. -/
theorem finToZMod_def {k : ℕ} [NeZero k] (z : Fin k → ℂ) :
    finToZMod z = fun x : ZMod k ↦ z ((ZMod.finEquiv k).symm x) := rfl

@[simp, grind =]
theorem finToZMod_apply {k : ℕ} [NeZero k] (z : Fin k → ℂ) (x : ZMod k) :
    finToZMod z x = z ((ZMod.finEquiv k).symm x) := rfl

private lemma finEquiv_val {k : ℕ} [NeZero k] (j : Fin k) : (ZMod.finEquiv k j).val = j.1 := by
  cases k with | zero => exact absurd rfl (NeZero.ne 0) | succ m => rfl

/-- `omega k n` agrees with `ZMod.stdAddChar (n : ZMod k)` for `NeZero k`. -/
theorem omega_eq_stdAddChar (k : ℕ) [NeZero k] (n : ℕ) :
    omega k n = ZMod.stdAddChar (n : ZMod k) := by
  rw [omega_apply, ← Int.cast_natCast (R := ZMod k) n, ZMod.stdAddChar_coe]; push_cast; rfl

private lemma finEquiv_eq_natCast {k : ℕ} [NeZero k] (j : Fin k) :
    ZMod.finEquiv k j = (j.1 : ZMod k) := by
  rw [← ZMod.natCast_zmod_val (ZMod.finEquiv k j), finEquiv_val]

private lemma star_stdAddChar {k : ℕ} [NeZero k] (a : ZMod k) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

/-- `fourierCoeff` equals `(k : ℂ)⁻¹` times `ZMod.dft (finToZMod z)`. -/
theorem fourierCoeff_eq_dft {k : ℕ} [NeZero k] (z : Fin k → ℂ) (ν : Fin k) :
    fourierCoeff k z ν = (k : ℂ)⁻¹ * ZMod.dft (finToZMod z) (ZMod.finEquiv k ν) := by
  rw [fourierCoeff_apply, ZMod.dft_apply]
  congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv k).toEquiv
    (fun j : Fin k ↦ z j * star (regularKgon k ν j))
    (fun x : ZMod k ↦ ZMod.stdAddChar (-(x * ZMod.finEquiv k ν)) • finToZMod z x)
    fun j ↦ ?_
  change z j * star (regularKgon k ν j) =
    ZMod.stdAddChar (-(ZMod.finEquiv k j * ZMod.finEquiv k ν)) • finToZMod z (ZMod.finEquiv k j)
  rw [finToZMod_apply, RingEquiv.symm_apply_apply, smul_eq_mul, mul_comm, ← star_stdAddChar,
    finEquiv_eq_natCast j, finEquiv_eq_natCast ν, ← Nat.cast_mul, mul_comm j.1 ν.1,
    ← omega_eq_stdAddChar, regularKgon_apply]

/-- `ZMod.dft (finToZMod z)` expressed back in terms of `fourierCoeff`. -/
theorem dft_finToZMod_eq {k : ℕ} [NeZero k] (z : Fin k → ℂ) (ξ : ZMod k) :
    ZMod.dft (finToZMod z) ξ = (k : ℂ) * fourierCoeff k z ((ZMod.finEquiv k).symm ξ) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [fourierCoeff_eq_dft, RingEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]

/-- Cyclic difference on `Fin k → ℂ` corresponds to `ZMod.cyclicTranslate (-1) f - f`. -/
theorem finToZMod_cycDiff {k : ℕ} [NeZero k] (z : Fin k → ℂ) :
    finToZMod (cycDiff z) = ZMod.cyclicTranslate (-1) (finToZMod z) - finToZMod z := by
  ext x
  simp only [finToZMod_apply, cycDiff_apply, Pi.sub_apply, ZMod.cyclicTranslate_apply,
    sub_neg_eq_add]
  congr 2; apply (ZMod.finEquiv k).injective
  simp only [finRotate_apply, map_add, map_one, RingEquiv.apply_symm_apply]

/-- Right cyclic shift on `Fin k → ℂ` corresponds to `ZMod.cyclicTranslate 1`. -/
theorem finToZMod_cycShiftRight {k : ℕ} [NeZero k] (z : Fin k → ℂ) :
    finToZMod (cycShiftRight z) = ZMod.cyclicTranslate 1 (finToZMod z) := by
  ext x
  simp only [finToZMod_apply, cycShiftRight_apply, ZMod.cyclicTranslate_apply]
  congr 1; apply (ZMod.finEquiv k).injective
  simp only [finRotate_symm_apply, map_sub, map_one, RingEquiv.apply_symm_apply]

/-- Discrete Fourier expansion `z = ∑ ν, fourierCoeff k z ν • regularKgon k ν` for `1 ≤ k`. -/
theorem fourier_expansion {k : ℕ} (hk : 1 ≤ k) (z : Fin k → ℂ) :
    z = ∑ ν : Fin k, fourierCoeff k z ν • regularKgon k ν := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j
  have hinv := congr_fun (ZMod.dft.symm_apply_apply (finToZMod z)) (ZMod.finEquiv k j)
  rw [ZMod.invDFT_apply] at hinv
  have hlhs : z j = finToZMod z (ZMod.finEquiv k j) := by
    rw [finToZMod_apply, RingEquiv.symm_apply_apply]
  rw [hlhs, ← hinv, smul_eq_mul, Finset.mul_sum, Finset.sum_apply]
  refine (Fintype.sum_equiv (ZMod.finEquiv k).toEquiv _ _ fun ν ↦ ?_).symm
  change (fourierCoeff k z ν • regularKgon k ν.1) j =
    (k : ℂ)⁻¹ * (ZMod.stdAddChar (ZMod.finEquiv k ν * ZMod.finEquiv k j) •
      ZMod.dft (finToZMod z) (ZMod.finEquiv k ν))
  rw [dft_finToZMod_eq, RingEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    finEquiv_eq_natCast ν, finEquiv_eq_natCast j, ← Nat.cast_mul, ← omega_eq_stdAddChar,
    regularKgon_apply]
  calc fourierCoeff k z ν * omega k (ν.1 * j.1)
      = ((k : ℂ)⁻¹ * (k : ℂ)) * (fourierCoeff k z ν * omega k (ν.1 * j.1)) := by
        rw [inv_mul_cancel₀ hk0, one_mul]
    _ = (k : ℂ)⁻¹ * (omega k (ν.1 * j.1) * ((k : ℂ) * fourierCoeff k z ν)) := by ring

/-- Eigenvalue action of `cycDiff` on `regularKgon k n`. -/
theorem cycDiff_regularKgon (k n : ℕ) :
    cycDiff (regularKgon k n) = (omega k n - 1) • regularKgon k n := by
  ext j; have : NeZero k := j.neZero
  rw [cycDiff_apply, Pi.smul_apply, smul_eq_mul, regularKgon_apply, regularKgon_apply,
    finRotate_apply, omega_eq_stdAddChar, omega_eq_stdAddChar, omega_eq_stdAddChar]
  have hcast :
      ((n * (j + 1 : Fin k).1 : ℕ) : ZMod k) = (n : ZMod k) + ((n * j.1 : ℕ) : ZMod k) := by
    rw [Nat.cast_mul, Nat.cast_mul, ← finEquiv_eq_natCast (j + 1), map_add, map_one,
      finEquiv_eq_natCast j]; ring
  rw [hcast, AddChar.map_add_eq_mul]; ring

/-- Eigenvalue action of `cycShiftRight` on `regularKgon k n`. -/
theorem cycShiftRight_regularKgon (k n : ℕ) :
    cycShiftRight (regularKgon k n) = star (omega k n) • regularKgon k n := by
  ext j; have : NeZero k := j.neZero
  rw [cycShiftRight_apply, Pi.smul_apply, smul_eq_mul, regularKgon_apply, regularKgon_apply,
    finRotate_symm_apply, omega_eq_stdAddChar, omega_eq_stdAddChar, omega_eq_stdAddChar,
    star_stdAddChar]
  have hcast : ((n * (j - 1 : Fin k).1 : ℕ) : ZMod k) =
      -(n : ZMod k) + ((n * j.1 : ℕ) : ZMod k) := by
    rw [Nat.cast_mul, Nat.cast_mul, ← finEquiv_eq_natCast (j - 1), map_sub, map_one,
      finEquiv_eq_natCast j]; ring
  rw [hcast, AddChar.map_add_eq_mul]

/-- Iterated `cycDiff` action on `regularKgon k n`. -/
theorem iterCycDiff_regularKgon (j k n : ℕ) :
    iterCycDiff j (regularKgon k n) = (omega k n - 1) ^ j • regularKgon k n := by
  induction j with
  | zero => simp [iterCycDiff_zero]
  | succ j ih =>
    rw [iterCycDiff_succ, ih, cycDiff_smul, cycDiff_regularKgon, smul_smul, pow_succ', mul_comm]

/-- `finInner` expressed in Fourier space via `ZMod.sum_inner_dft_eq`. -/
theorem finInner_eq_fourier {k : ℕ} (hk : 1 ≤ k) (z w : Fin k → ℂ) :
    finInner z w = (k : ℂ) * ∑ ν : Fin k, fourierCoeff k z ν * star (fourierCoeff k w ν) := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp := ZMod.sum_inner_dft_eq (finToZMod w) (finToZMod z)
  have hL : ∑ ξ : ZMod k, ⟪ZMod.dft (finToZMod w) ξ, ZMod.dft (finToZMod z) ξ⟫_ℂ =
      (k : ℂ) ^ 2 * ∑ ν : Fin k, fourierCoeff k z ν * star (fourierCoeff k w ν) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (ZMod.finEquiv k).toEquiv _ _ fun ν ↦ ?_).symm
    change (k : ℂ) ^ 2 * (fourierCoeff k z ν * star (fourierCoeff k w ν)) =
      ⟪ZMod.dft (finToZMod w) (ZMod.finEquiv k ν), ZMod.dft (finToZMod z) (ZMod.finEquiv k ν)⟫_ℂ
    rw [dft_finToZMod_eq, dft_finToZMod_eq, RingEquiv.symm_apply_apply, RCLike.inner_apply,
      map_mul, map_natCast, starRingEnd_apply]
    ring
  have hR : (k : ℂ) * ∑ x : ZMod k, ⟪finToZMod w x, finToZMod z x⟫_ℂ = (k : ℂ) * finInner z w := by
    congr 1; rw [finInner_apply]
    refine (Fintype.sum_equiv (ZMod.finEquiv k).toEquiv _ _ fun j ↦ ?_).symm
    change z j * star (w j) = ⟪finToZMod w (ZMod.finEquiv k j), finToZMod z (ZMod.finEquiv k j)⟫_ℂ
    rw [finToZMod_apply, finToZMod_apply, RingEquiv.symm_apply_apply, RCLike.inner_apply,
      starRingEnd_apply]
  rw [hL, hR] at hp
  exact mul_left_cancel₀ hk0 (by linear_combination -hp)

/-- Parseval identity for `finL2Sq` via `ZMod.sum_norm_dft_sq_eq`. -/
theorem finL2Sq_eq_fourier {k : ℕ} (hk : 1 ≤ k) (z : Fin k → ℂ) :
    finL2Sq z = (k : ℝ) * ∑ ν : Fin k, ‖fourierCoeff k z ν‖ ^ 2 := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp := ZMod.sum_norm_dft_sq_eq (finToZMod z)
  have hL : ∑ ξ : ZMod k, ‖ZMod.dft (finToZMod z) ξ‖ ^ 2 =
      (k : ℝ) ^ 2 * ∑ ν : Fin k, ‖fourierCoeff k z ν‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (ZMod.finEquiv k).toEquiv _ _ fun ν ↦ ?_).symm
    change (k : ℝ) ^ 2 * ‖fourierCoeff k z ν‖ ^ 2 =
      ‖ZMod.dft (finToZMod z) (ZMod.finEquiv k ν)‖ ^ 2
    rw [dft_finToZMod_eq, RingEquiv.symm_apply_apply, norm_mul, mul_pow, Complex.norm_natCast]
  have hR : (k : ℝ) * ∑ x : ZMod k, ‖finToZMod z x‖ ^ 2 = (k : ℝ) * finL2Sq z := by
    congr 1; rw [finL2Sq_apply]
    refine (Fintype.sum_equiv (ZMod.finEquiv k).toEquiv _ _ fun j ↦ ?_).symm
    change ‖z j‖ ^ 2 = ‖finToZMod z (ZMod.finEquiv k j)‖ ^ 2
    rw [finToZMod_apply, RingEquiv.symm_apply_apply]
  rw [hL, hR, sq, mul_assoc] at hp
  exact mul_left_cancel₀ hk0 hp.symm

/-- Orthogonality of the regular `k`-gon basis under `finInner`. -/
theorem finInner_regularKgon {k : ℕ} (hk : 1 ≤ k) (ν μ : Fin k) :
    finInner (regularKgon k ν) (regularKgon k μ) = if ν = μ then (k : ℂ) else 0 := by
  have : NeZero k := ⟨by omega⟩
  rw [finInner_apply]
  have hsum : ∑ j : Fin k, regularKgon k ν j * star (regularKgon k μ j) =
      ∑ x : ZMod k, ZMod.stdAddChar ((ZMod.finEquiv k ν - ZMod.finEquiv k μ) * x) := by
    refine Fintype.sum_equiv (ZMod.finEquiv k).toEquiv _ _ fun j ↦ ?_
    change regularKgon k ν j * star (regularKgon k μ j) =
      ZMod.stdAddChar ((ZMod.finEquiv k ν - ZMod.finEquiv k μ) * ZMod.finEquiv k j)
    rw [regularKgon_apply, regularKgon_apply, omega_eq_stdAddChar, omega_eq_stdAddChar,
      star_stdAddChar, ← AddChar.map_add_eq_mul, Nat.cast_mul, Nat.cast_mul,
      ← finEquiv_eq_natCast j, ← finEquiv_eq_natCast ν, ← finEquiv_eq_natCast μ]
    congr 1; ring
  rw [hsum]
  by_cases h : ν = μ
  · subst h; simp
  · have hne : ZMod.finEquiv k ν - ZMod.finEquiv k μ ≠ 0 :=
      sub_ne_zero.mpr (mt (fun e ↦ (ZMod.finEquiv k).injective e) h)
    have hz := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar k hne)
    simp only [AddChar.mulShift_apply] at hz; simp [h, hz]

/-- Fourier coefficients of `regularKgon k ν` form the Kronecker delta on `Fin k`. -/
theorem fourierCoeff_regularKgon {k : ℕ} (hk : 1 ≤ k) (ν μ : Fin k) :
    fourierCoeff k (regularKgon k ν) μ = if ν = μ then 1 else 0 := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fourierCoeff_apply, ← finInner_apply, finInner_regularKgon hk ν μ]; split_ifs <;> simp [hk0]

/-- Natural-number index version of `fourierCoeff_regularKgon` for `n < k`. -/
theorem fourierCoeff_regularKgon_nat {k n : ℕ} (hn : n < k) (μ : Fin k) :
    fourierCoeff k (regularKgon k n) μ = if n = μ.1 then 1 else 0 := by
  simpa only [Fin.ext_iff] using fourierCoeff_regularKgon (by omega : 1 ≤ k) ⟨n, hn⟩ μ

/-- Fourier multiplier law for `cycDiff` via `ZMod.dft_cyclicTranslate`. -/
theorem fourierCoeff_cycDiff (k : ℕ) (z : Fin k → ℂ) (ν : Fin k) :
    fourierCoeff k (cycDiff z) ν = (omega k ν.1 - 1) * fourierCoeff k z ν := by
  have : NeZero k := ν.neZero
  rw [fourierCoeff_eq_dft, fourierCoeff_eq_dft, finToZMod_cycDiff, map_sub, Pi.sub_apply,
    ZMod.dft_cyclicTranslate, neg_mul, neg_neg, one_mul, smul_eq_mul, finEquiv_eq_natCast ν,
    ← omega_eq_stdAddChar]; ring

/-- Iterated Fourier multiplier law for `iterCycDiff`. -/
theorem fourierCoeff_iterCycDiff (j k : ℕ) (z : Fin k → ℂ) (ν : Fin k) :
    fourierCoeff k (iterCycDiff j z) ν = (omega k ν.1 - 1) ^ j * fourierCoeff k z ν := by
  induction j with
  | zero => simp [iterCycDiff_zero]
  | succ j ih => rw [iterCycDiff_succ, fourierCoeff_cycDiff, ih, pow_succ']; ring

/-- Fourier multiplier law for `cycShiftRight` via `ZMod.dft_cyclicTranslate`. -/
theorem fourierCoeff_cycShiftRight (k : ℕ) (z : Fin k → ℂ) (ν : Fin k) :
    fourierCoeff k (cycShiftRight z) ν = star (omega k ν.1) * fourierCoeff k z ν := by
  have : NeZero k := ν.neZero
  rw [fourierCoeff_eq_dft, fourierCoeff_eq_dft, finToZMod_cycShiftRight,
    ZMod.dft_cyclicTranslate, one_mul, smul_eq_mul, ← star_stdAddChar, finEquiv_eq_natCast ν,
    ← omega_eq_stdAddChar]; ring

/-- Parseval identity for `iterCycDiff`:
`‖z^{(j)}‖² = k * ∑ ν : Fin k, 4^j * sin(ν * π / k)^(2*j) * |ζ_ν|^2`. -/
theorem finL2Sq_iterCycDiff_eq {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (z : Fin k → ℂ) :
    finL2Sq (iterCycDiff j z) = (k : ℝ) * ∑ ν : Fin k,
        4 ^ j * Real.sin (ν * Real.pi / k) ^ (2 * j) * ‖fourierCoeff k z ν‖ ^ 2 := by
  rw [finL2Sq_eq_fourier hk]; congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [fourierCoeff_iterCycDiff, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
    norm_sq_omega_sub_one, mul_pow, ← pow_mul]

end ZModBridge

end Papers.arxiv_2111_13352.DiscreteFourier
