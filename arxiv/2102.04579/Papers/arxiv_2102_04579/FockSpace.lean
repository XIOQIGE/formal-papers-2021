module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Chabaud, Damian Markham, Adel Sohbi,
   "Quantum machine learning with adaptive linear optics", arXiv:2102.04579,
   https://arxiv.org/abs/2102.04579, DOI: https://doi.org/10.22331/q-2021-07-05-496. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2102_04579.Defs

import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multimode Fock Space, Creation Operators, and Photonic Unitary Homomorphism

This module formalizes the linear-optical Fock-space layer of Section 3.1 of
*Quantum machine learning with adaptive linear optics* (`arXiv:2102.04579`):
the `n`-photon `m`-mode Fock space, the Bargmann–Fock creation-operator evolution deriving
Eq. `transf` (`main.tex:288-342`) and photon-number conservation (`main.tex:333`), the photonic
unitary homomorphism `U ↦ Û`, Boson Sampling output distributions (`main.tex:367`), and
block-diagonal interferometer embeddings `1_j ⊕ W` (`main.tex:376`).

## Main definitions

- `FockSpace`: `EuclideanSpace ℂ (FockIndex m n)`, the `n`-photon `m`-mode Fock Hilbert space.
- `fockMatrix`: the photonic transition matrix `⟨s | Û | t⟩ = Per(U_{s, t}) / (√s! √t!)`.
- `creationEvolution`, `fockPoly`: Bargmann–Fock polynomial model of bosonic creation operators.
- `bosonProb`: Boson Sampling output probability `Pr_{m, n}[s | t] = |Per(U_{s, t})|^2 / (s! t!)`.
- `blockIdMatrix`: block-diagonal interferometer embedding `1_j ⊕ W`.

## Main results

- `coeff_creationEvolution_fockPoly`, `coeff_creationEvolution_fockPoly_of_sum_ne`:
  derivation of Eq. `transf` (`main.tex:340`) and photon-number conservation (`main.tex:333`).
- `fockMatrix_one`, `fockMatrix_mul`, `fockMatrix_conjTranspose`,
  `fockMatrix_mem_unitaryGroup`: `U ↦ Û` is a unitary `⋆`-representation.
- `bosonProb_eq`, `sum_bosonProb_eq_one`: Boson Sampling output distribution normalization.
- `blockIdMatrix_mem_unitaryGroup`, `fockMatrix_blockIdMatrix`: block-diagonal action on Fock
  states.
-/

public section

namespace Papers.arxiv_2102_04579

open scoped BigOperators Matrix

/-! ### Multimode Fock space and photonic homomorphism `U ↦ Û` -/

/-- The `n`-photon `m`-mode Fock Hilbert space `ℋ_{m, n}` with orthonormal basis `Φ_{m, n}`. -/
abbrev FockSpace (m n : ℕ) : Type :=
  EuclideanSpace ℂ (FockIndex m n)

/-- Photonic transition matrix `Û` on the `n`-photon `m`-mode Fock space (`main.tex:340`,
Eq. `transf`): `⟨s | Û | t⟩ = Per(U_{s, t}) / (√s! √t!)`. -/
noncomputable def fockMatrix {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    Matrix (FockIndex m n) (FockIndex m n) ℂ :=
  Matrix.of fun s t ↦
    (repeatSquare U s.1 t.1 s.sum_eq t.sum_eq).permanent /
      ((Real.sqrt (multiFact s.1) : ℂ) * (Real.sqrt (multiFact t.1) : ℂ))

/-- Entrywise formula for `fockMatrix`. -/
theorem fockMatrix_apply {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (s t : FockIndex m n) :
    fockMatrix U n s t =
      (repeatSquare U s.1 t.1 s.sum_eq t.sum_eq).permanent /
        ((Real.sqrt (multiFact s.1) : ℂ) * (Real.sqrt (multiFact t.1) : ℂ)) := by
  simp [fockMatrix]

/-- Normalized Bargmann–Fock monomial representing `|t⟩ = (√t!)⁻¹ ∏ (a_j†)^{t_j} |0⟩`
(`main.tex:289`). -/
noncomputable def fockPoly {m n : ℕ} (t : FockIndex m n) : MvPolynomial (Fin m) ℂ :=
  ((Real.sqrt (multiFact t.1) : ℂ)⁻¹) • ∏ j : Fin m, (MvPolynomial.X j) ^ (t.1 j)

/-- Linear evolution of bosonic creation operators `a_j† ↦ ∑_i U_{i, j} a_i†` (Aaronson–Arkhipov
covariant convention matching Eq. `transf`, `main.tex:340`). -/
noncomputable def creationEvolution {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  MvPolynomial.aeval fun j ↦ ∑ i : Fin m, MvPolynomial.C (U i j) * MvPolynomial.X i

/-- Product of `MvPolynomial.monomial`s over a finset. -/
private lemma prod_mvPolynomial_monomial {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (d : ι → σ →₀ ℕ) (c : ι → R) :
    ∏ x ∈ s, MvPolynomial.monomial (d x) (c x) =
      MvPolynomial.monomial (∑ x ∈ s, d x) (∏ x ∈ s, c x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [MvPolynomial.monomial_zero']
  · intro a s ha ih
    rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_insert ha,
      Finset.prod_insert ha]

/-- Helper: expanding `∏_j (∑_i U_{i, j} X_i)^{t_j}` as a sum over index maps `Fin n → Fin m`. -/
private lemma creationEvolution_prod_X_pow {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (t : FockIndex m n) :
    creationEvolution U (∏ j : Fin m, (MvPolynomial.X j) ^ (t.1 j)) =
      ∑ f : Fin n → Fin m,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i ↦ (Finset.univ.filter fun x ↦ f x = i).card)
          (∏ x : Fin n, U (f x) (repeatIdx t.1 (Fin.cast t.sum_eq.symm x))) := by
  classical
  let r : Fin n → Fin m := fun x ↦ repeatIdx t.1 (Fin.cast t.sum_eq.symm x)
  have hr : ∀ j, (Finset.univ.filter fun x ↦ r x = j).card = t.1 j :=
    card_filter_repeatIdx_cast_eq t.1 t.sum_eq
  have h1 : creationEvolution U (∏ j : Fin m, (MvPolynomial.X j) ^ (t.1 j)) =
      ∏ j : Fin m, (∑ i : Fin m, MvPolynomial.C (U i j) * MvPolynomial.X i) ^ (t.1 j) := by
    simp [creationEvolution, map_prod, map_pow]
  rw [h1]
  have h2 : ∏ j : Fin m, (∑ i : Fin m, MvPolynomial.C (U i j) * MvPolynomial.X i) ^ (t.1 j) =
      ∏ x : Fin n, ∑ i : Fin m, MvPolynomial.C (U i (r x)) * MvPolynomial.X i := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := r) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hconst : ∏ x ∈ Finset.univ.filter (fun x : Fin n ↦ r x = j),
        (∑ i : Fin m, MvPolynomial.C (U i (r x)) * MvPolynomial.X i) =
        ∏ _x ∈ Finset.univ.filter (fun x : Fin n ↦ r x = j),
          (∑ i : Fin m, MvPolynomial.C (U i j) * MvPolynomial.X i) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.prod_const, hr j]
  rw [h2, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hmon : ∀ x : Fin n, MvPolynomial.C (U (f x) (r x)) * MvPolynomial.X (f x) =
      MvPolynomial.monomial (Finsupp.single (f x) 1) (U (f x) (r x)) := fun x ↦ by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hmon, prod_mvPolynomial_monomial]
  refine congrArg (fun d ↦ MvPolynomial.monomial d _) ?_
  ext i
  rw [Finsupp.equivFunOnFinite_symm_eq_sum]
  change Finsupp.applyAddHom i (∑ x : Fin n, Finsupp.single (f x) 1) =
    Finsupp.applyAddHom i
      (∑ a : Fin m, Finsupp.single a (Finset.univ.filter fun x : Fin n ↦ f x = a).card)
  simp only [map_sum, Finsupp.applyAddHom_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_boole, Nat.cast_id]

/-- Photon-number conservation (`main.tex:333`): the Bargmann–Fock coefficient of `X^s` in
`Û |t⟩` vanishes whenever `∑ i, s i ≠ n`. -/
theorem coeff_creationEvolution_fockPoly_of_sum_ne {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (t : FockIndex m n) {s : Fin m → ℕ} (hs : ∑ i, s i ≠ n) :
    (creationEvolution U (fockPoly t)).coeff (Finsupp.equivFunOnFinite.symm s) = 0 := by
  classical
  unfold fockPoly
  rw [map_smul, creationEvolution_prod_X_pow, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_zero]
  · simp
  · intro f _
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso
      apply hs
      have hfun : (fun i ↦ (Finset.univ.filter fun x : Fin n ↦ f x = i).card) = s := by
        simpa using congrArg Finsupp.equivFunOnFinite heq
      rw [← hfun]
      have hpart := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m))) (g := f)
      simpa using hpart
    · rfl

/-- Derivation of Eq. `transf` (`main.tex:340`) from bosonic creation operators:
the normalized Bargmann–Fock coefficient of `|s⟩` in `Û |t⟩` equals `fockMatrix U n s t`. -/
theorem coeff_creationEvolution_fockPoly {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (s t : FockIndex m n) :
    (Real.sqrt (multiFact s.1) : ℂ) *
      (creationEvolution U (fockPoly t)).coeff (Finsupp.equivFunOnFinite.symm s.1) =
      fockMatrix U n s t := by
  classical
  unfold fockPoly
  rw [map_smul, creationEvolution_prod_X_pow, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, Equiv.apply_eq_iff_eq]
  rw [← Finset.sum_filter]
  let r : Fin n → Fin m := fun x ↦ repeatIdx t.1 (Fin.cast t.sum_eq.symm x)
  have hr : ∀ j, (Finset.univ.filter fun x ↦ r x = j).card = t.1 j :=
    card_filter_repeatIdx_cast_eq t.1 t.sum_eq
  have hfilt : (Finset.univ.filter fun f : Fin n → Fin m ↦
      (fun i ↦ (Finset.univ.filter fun x ↦ f x = i).card) = s.1) =
      (Finset.univ.filter fun f : Fin n → Fin m ↦
        ∀ i, (Finset.univ.filter fun x ↦ f x = i).card = s.1 i) := by
    ext f; simp [funext_iff]
  rw [hfilt]
  have hper := multiFact_mul_sum_fiber_eq_permanent Uᵀ r t.1 t.sum_eq hr s.1 s.sum_eq
  rw [permanent_repeatSquare_transpose] at hper
  have hsum : ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦
        ∀ i, (Finset.univ.filter fun x ↦ f x = i).card = s.1 i),
      ∏ x : Fin n, U (f x) (r x) =
      (repeatSquare U s.1 t.1 s.sum_eq t.sum_eq).permanent / (multiFact s.1 : ℂ) := by
    have hne : (multiFact s.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos s.1).ne'
    rw [eq_div_iff hne, mul_comm]
    simpa [Matrix.transpose_apply] using hper
  rw [hsum, fockMatrix_apply, smul_eq_mul]
  have hsq : (Real.sqrt (multiFact s.1) : ℂ) * (Real.sqrt (multiFact s.1) : ℂ) =
      (multiFact s.1 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs_ne : (Real.sqrt (multiFact s.1) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (multiFact s.1) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos s.1))
    exact_mod_cast this.ne'
  have ht_ne : (Real.sqrt (multiFact t.1) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (multiFact t.1) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos t.1))
    exact_mod_cast this.ne'
  rw [← hsq]
  field_simp [hs_ne, ht_ne]

/-- The identity interferometer acts as the identity matrix on `n`-photon Fock space. -/
theorem fockMatrix_one (m n : ℕ) :
    fockMatrix (1 : Matrix (Fin m) (Fin m) ℂ) n = 1 := by
  ext s t
  rw [fockMatrix_apply, permanent_repeatSquare_one]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, Matrix.one_apply_eq]
    have hsq : (Real.sqrt (multiFact s.1) : ℂ) * (Real.sqrt (multiFact s.1) : ℂ) =
        (multiFact s.1 : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hne : (multiFact s.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos s.1).ne'
    rw [hsq, div_self hne]
  · have hne : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
    simp [hst, hne]

/-- Photonic representation homomorphism (`main.tex:788`): `(U * V)̂ = Û * V̂`. -/
theorem fockMatrix_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    fockMatrix (U * V) n = fockMatrix U n * fockMatrix V n := by
  ext s t
  rw [fockMatrix_apply, permanent_repeatSquare_mul, Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [fockMatrix_apply, fockMatrix_apply]
  have hsq : (Real.sqrt (multiFact u.1) : ℂ) * (Real.sqrt (multiFact u.1) : ℂ) =
      (multiFact u.1 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs_ne : (Real.sqrt (multiFact s.1) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (multiFact s.1) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos s.1))
    exact_mod_cast this.ne'
  have ht_ne : (Real.sqrt (multiFact t.1) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (multiFact t.1) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos t.1))
    exact_mod_cast this.ne'
  have hu_ne : (Real.sqrt (multiFact u.1) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (multiFact u.1) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos u.1))
    exact_mod_cast this.ne'
  rw [← hsq]
  field_simp [hs_ne, ht_ne, hu_ne]

/-- Compatibility of `fockMatrix` with conjugate transpose: `(Uᴴ)̂ = (Û)ᴴ`. -/
theorem fockMatrix_conjTranspose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    fockMatrix Uᴴ n = (fockMatrix U n)ᴴ := by
  ext s t
  simp only [fockMatrix_apply, Matrix.conjTranspose_apply, ← star_permanent_repeatSquare]
  rw [star_div₀, star_mul']
  have hs : star (Real.sqrt (multiFact s.1) : ℂ) = (Real.sqrt (multiFact s.1) : ℂ) :=
    Complex.conj_ofReal _
  have ht : star (Real.sqrt (multiFact t.1) : ℂ) = (Real.sqrt (multiFact t.1) : ℂ) :=
    Complex.conj_ofReal _
  rw [hs, ht, mul_comm (Real.sqrt (multiFact t.1) : ℂ)]

/-- A unitary interferometer `U ∈ U(m)` induces a unitary operator `Û` on `FockSpace m n`. -/
theorem fockMatrix_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (n : ℕ) :
    fockMatrix U n ∈ Matrix.unitaryGroup (FockIndex m n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [← fockMatrix_conjTranspose, ← fockMatrix_mul, hU, fockMatrix_one]

/-- Boson Sampling output probability `Pr_{m, n}[s | t] = |⟨s | Û | t⟩|^2` (`main.tex:367`). -/
noncomputable def bosonProb {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (s t : FockIndex m n) : ℝ :=
  ‖fockMatrix U n s t‖ ^ 2

/-- Norm-squared formula for `bosonProb`. -/
theorem bosonProb_eq_norm_sq {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (s t : FockIndex m n) :
    bosonProb U s t = ‖fockMatrix U n s t‖ ^ 2 := by
  simp [bosonProb]

/-- Closed-form expression for `bosonProb` (`main.tex:367`, Eq. `proba`):
`Pr_{m, n}[s | t] = |Per(U_{s, t})|^2 / (s! * t!)`. -/
theorem bosonProb_eq {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (s t : FockIndex m n) :
    bosonProb U s t =
      ‖(repeatSquare U s.1 t.1 s.sum_eq t.sum_eq).permanent‖ ^ 2 /
        ((multiFact s.1 : ℝ) * (multiFact t.1 : ℝ)) := by
  unfold bosonProb
  rw [fockMatrix_apply, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Every Boson Sampling output probability is nonnegative. -/
theorem bosonProb_nonneg {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (s t : FockIndex m n) :
    0 ≤ bosonProb U s t :=
  sq_nonneg _

/-- Boson Sampling output probabilities for a unitary interferometer sum to `1`. -/
theorem sum_bosonProb_eq_one {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (t : FockIndex m n) :
    ∑ s : FockIndex m n, bosonProb U s t = 1 := by
  have hunit := Matrix.mem_unitaryGroup_iff'.mp (fockMatrix_mem_unitaryGroup hU n)
  rw [Matrix.star_eq_conjTranspose] at hunit
  have hdiag : ((fockMatrix U n)ᴴ * fockMatrix U n) t t = 1 := by
    rw [hunit, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hdiag
  have hre : ((∑ s : FockIndex m n, (fockMatrix U n)ᴴ t s * fockMatrix U n s t) : ℂ).re = 1 := by
    rw [hdiag]; simp
  rw [Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  unfold bosonProb
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-! ### Block-diagonal interferometers `1_j ⊕ W` -/

/-- Block-diagonal embedding `1_j ⊕ W : Matrix (Fin m) (Fin m) ℂ` acting as the identity on
the first `j` modes and as `W` on the remaining `m - j` modes (`main.tex:376`). -/
def blockIdMatrix {m j : ℕ} (hj : j ≤ m)
    (W : Matrix (Fin (m - j)) (Fin (m - j)) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  let e : Fin m ≃ Fin j ⊕ Fin (m - j) :=
    (finCongr (Nat.add_sub_of_le hj).symm).trans finSumFinEquiv.symm
  (Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W).submatrix e e

/-- Embedding the identity matrix gives the `m × m` identity matrix: `1_j ⊕ 1_{m-j} = 1_m`. -/
@[simp]
theorem blockIdMatrix_one {m j : ℕ} (hj : j ≤ m) :
    blockIdMatrix hj (1 : Matrix (Fin (m - j)) (Fin (m - j)) ℂ) = 1 := by
  let e : Fin m ≃ Fin j ⊕ Fin (m - j) :=
    (finCongr (Nat.add_sub_of_le hj).symm).trans finSumFinEquiv.symm
  ext a b
  change Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 1 (e a) (e b) =
    (1 : Matrix (Fin m) (Fin m) ℂ) a b
  rw [Matrix.fromBlocks_one]
  simp [Matrix.one_apply, e.injective.eq_iff]

/-- Top-left block of `blockIdMatrix hj W` is the `j × j` identity matrix. -/
theorem blockIdMatrix_castLE_castLE {m j : ℕ} (hj : j ≤ m)
    (W : Matrix (Fin (m - j)) (Fin (m - j)) ℂ) (a b : Fin j) :
    blockIdMatrix hj W (Fin.castLE hj a) (Fin.castLE hj b) =
      (1 : Matrix (Fin j) (Fin j) ℂ) a b := by
  unfold blockIdMatrix
  change Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W
    (finSumFinEquiv.symm (Fin.castAdd (m - j) a))
    (finSumFinEquiv.symm (Fin.castAdd (m - j) b)) = _
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left,
    finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
  rfl

/-- Top-right block of `blockIdMatrix hj W` vanishes. -/
theorem blockIdMatrix_castLE_natAdd {m j : ℕ} (hj : j ≤ m)
    (W : Matrix (Fin (m - j)) (Fin (m - j)) ℂ) (a : Fin j) (b : Fin (m - j)) :
    blockIdMatrix hj W (Fin.castLE hj a)
      (Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j b)) = 0 := by
  unfold blockIdMatrix
  change Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W
    (finSumFinEquiv.symm (Fin.castAdd (m - j) a))
    (finSumFinEquiv.symm (Fin.natAdd j b)) = 0
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right,
    finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
  rfl

/-- Bottom-left block of `blockIdMatrix hj W` vanishes. -/
theorem blockIdMatrix_natAdd_castLE {m j : ℕ} (hj : j ≤ m)
    (W : Matrix (Fin (m - j)) (Fin (m - j)) ℂ) (a : Fin (m - j)) (b : Fin j) :
    blockIdMatrix hj W (Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j a))
      (Fin.castLE hj b) = 0 := by
  unfold blockIdMatrix
  change Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W
    (finSumFinEquiv.symm (Fin.natAdd j a))
    (finSumFinEquiv.symm (Fin.castAdd (m - j) b)) = 0
  rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_left,
    finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
  rfl

/-- Bottom-right block of `blockIdMatrix hj W` equals `W`. -/
theorem blockIdMatrix_natAdd_natAdd {m j : ℕ} (hj : j ≤ m)
    (W : Matrix (Fin (m - j)) (Fin (m - j)) ℂ) (a b : Fin (m - j)) :
    blockIdMatrix hj W (Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j a))
      (Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j b)) = W a b := by
  unfold blockIdMatrix
  change Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W
    (finSumFinEquiv.symm (Fin.natAdd j a))
    (finSumFinEquiv.symm (Fin.natAdd j b)) = W a b
  rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_right,
    finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
  rfl

/-- Block-diagonal embedding of a unitary matrix is unitary. -/
theorem blockIdMatrix_mem_unitaryGroup {m j : ℕ} (hj : j ≤ m)
    {W : Matrix (Fin (m - j)) (Fin (m - j)) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin (m - j)) ℂ) :
    blockIdMatrix hj W ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hW ⊢
  let e : Fin m ≃ Fin j ⊕ Fin (m - j) :=
    (finCongr (Nat.add_sub_of_le hj).symm).trans finSumFinEquiv.symm
  have hblk : Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W *
      (Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W)ᴴ = 1 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [hW]
  ext a b
  change ((Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W).submatrix e e *
      ((Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W).submatrix e e)ᴴ) a b =
    (1 : Matrix (Fin m) (Fin m) ℂ) a b
  rw [Matrix.mul_apply]
  have hsum := Equiv.sum_comp e (fun z : Fin j ⊕ Fin (m - j) ↦
    Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W (e a) z *
      star (Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W (e b) z))
  have hlhs : ∑ x : Fin m,
      Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W (e a) (e x) *
      star (Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W (e b) (e x)) =
      (Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W *
        (Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W)ᴴ) (e a) (e b) := by
    rw [Matrix.mul_apply]
    simpa [Matrix.conjTranspose_apply] using hsum
  simpa [Matrix.submatrix_apply, Matrix.conjTranspose_apply, hblk, Matrix.one_apply,
    e.injective.eq_iff] using hlhs

/-- Equivalence splitting `Fin m` into the first `j` modes and the remaining `m - j` modes. -/
private def splitModeEquiv {m j : ℕ} (hj : j ≤ m) : Fin m ≃ Fin j ⊕ Fin (m - j) :=
  (finCongr (Nat.add_sub_of_le hj).symm).trans finSumFinEquiv.symm

/-- `splitModeEquiv` sends the first `j` modes to `Sum.inl`. -/
private lemma splitModeEquiv_castLE {m j : ℕ} (hj : j ≤ m) (a : Fin j) :
    splitModeEquiv hj (Fin.castLE hj a) = Sum.inl a := by
  simp only [splitModeEquiv, Equiv.trans_apply]
  change finSumFinEquiv.symm (Fin.castAdd (m - j) a) = Sum.inl a
  rw [← finSumFinEquiv_apply_left, finSumFinEquiv.symm_apply_apply]

/-- `splitModeEquiv` sends the last `m - j` modes to `Sum.inr`. -/
private lemma splitModeEquiv_natAdd {m j : ℕ} (hj : j ≤ m) (b : Fin (m - j)) :
    splitModeEquiv hj (Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j b)) = Sum.inr b := by
  simp only [splitModeEquiv, Equiv.trans_apply]
  change finSumFinEquiv.symm (Fin.natAdd j b) = Sum.inr b
  rw [← finSumFinEquiv_apply_right, finSumFinEquiv.symm_apply_apply]

/-- Splits `Fin n` into `r` indices in `Fin j` and `n - r` indices in `Fin (m - j)`. -/
private def splitRepeatMap {m j n r : ℕ} (hj : j ≤ m) (hr : r ≤ n)
    (p : FockIndex j r) (s : FockIndex (m - j) (n - r)) : Fin n → Fin m :=
  fun x ↦
    match splitModeEquiv hr x with
    | Sum.inl a => Fin.castLE hj (repeatIdx p.1 (Fin.cast p.sum_eq.symm a))
    | Sum.inr b => Fin.cast (Nat.add_sub_of_le hj)
        (Fin.natAdd j (repeatIdx s.1 (Fin.cast s.sum_eq.symm b)))

/-- Number of elements of `Fin n` mapped by `splitRepeatMap` into the first `j` modes equals `r`. -/
private lemma card_filter_splitRepeatMap_isLeft {m j n r : ℕ} (hj : j ≤ m) (hr : r ≤ n)
    (p : FockIndex j r) (s : FockIndex (m - j) (n - r)) :
    let e : Fin m ≃ Fin j ⊕ Fin (m - j) := splitModeEquiv hj
    (Finset.univ.filter fun x : Fin n ↦ (e (splitRepeatMap hj hr p s x)).isLeft).card = r := by
  intro e
  let φ : Fin n ≃ Fin r ⊕ Fin (n - r) := splitModeEquiv hr
  have hisLeft : ∀ x : Fin n, (e (splitRepeatMap hj hr p s x)).isLeft = (φ x).isLeft := fun x ↦ by
    unfold splitRepeatMap
    change (e (match φ x with | _ => _)).isLeft = (φ x).isLeft
    cases h : φ x with
    | inl a => simp [e, splitModeEquiv_castLE]
    | inr b => simp [e, splitModeEquiv_natAdd]
  simp_rw [hisLeft]
  symm
  trans (Finset.univ : Finset (Fin r)).card
  · simp
  · refine Finset.card_bij (fun (a : Fin r) _ ↦ φ.symm (Sum.inl a)) ?_ ?_ ?_
    · intro a _
      simp
    · intro a₁ _ a₂ _ h
      exact Sum.inl.inj (φ.symm.injective h)
    · intro x hx
      have hm := (Finset.mem_filter.mp hx).2
      cases h : φ x with
      | inl a =>
        exact ⟨a, Finset.mem_univ a, by rw [← h, φ.symm_apply_apply]⟩
      | inr b =>
        simp [h] at hm

/-- Fiber cardinality of `splitRepeatMap` equals `concatIndex hj p.1 s.1`. -/
private lemma card_filter_splitRepeatMap {m j n r : ℕ} (hj : j ≤ m) (hr : r ≤ n)
    (p : FockIndex j r) (s : FockIndex (m - j) (n - r)) (i : Fin m) :
    (Finset.univ.filter fun x : Fin n ↦ splitRepeatMap hj hr p s x = i).card =
      concatIndex hj p.1 s.1 i := by
  let e : Fin m ≃ Fin j ⊕ Fin (m - j) := splitModeEquiv hj
  let φ : Fin n ≃ Fin r ⊕ Fin (n - r) := splitModeEquiv hr
  have hcard_sum :
      (Finset.univ.filter fun x : Fin n ↦ splitRepeatMap hj hr p s x = i).card =
      (Finset.univ.filter fun z : Fin r ⊕ Fin (n - r) ↦
        (match z with
        | Sum.inl a => Fin.castLE hj (repeatIdx p.1 (Fin.cast p.sum_eq.symm a))
        | Sum.inr b => Fin.cast (Nat.add_sub_of_le hj)
            (Fin.natAdd j (repeatIdx s.1 (Fin.cast s.sum_eq.symm b)))) = i).card := by
    refine Finset.card_bij (fun x _ ↦ φ x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ h; exact φ.injective h
    · intro z hz
      refine ⟨φ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply z⟩
      simpa [splitRepeatMap, φ] using (Finset.mem_filter.mp hz).2
  rw [hcard_sum]
  cases hi : e i with
  | inl a =>
    have hi_eq : i = Fin.castLE hj a := e.injective (hi.trans (splitModeEquiv_castLE hj a).symm)
    subst hi_eq
    rw [concatIndex_castLE, ← card_filter_repeatIdx_cast_eq p.1 p.sum_eq a]
    symm
    refine Finset.card_bij (fun (u : Fin r) _ ↦ Sum.inl u) ?_ ?_ ?_
    · intro u hu
      have hu' : repeatIdx p.1 (Fin.cast p.sum_eq.symm u) = a := (Finset.mem_filter.mp hu).2
      simp [hu']
    · intro u₁ _ u₂ _ h; exact Sum.inl.inj h
    · intro z hz
      cases z with
      | inl u =>
        have h := congrArg e (Finset.mem_filter.mp hz).2
        rw [splitModeEquiv_castLE, splitModeEquiv_castLE] at h
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sum.inl.inj h⟩, rfl⟩
      | inr b =>
        exfalso
        have h := congrArg e (Finset.mem_filter.mp hz).2
        rw [splitModeEquiv_natAdd, splitModeEquiv_castLE] at h
        cases h
  | inr b =>
    have hi_eq : i = Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j b) :=
      e.injective (hi.trans (splitModeEquiv_natAdd hj b).symm)
    subst hi_eq
    rw [concatIndex_natAdd, ← card_filter_repeatIdx_cast_eq s.1 s.sum_eq b]
    symm
    refine Finset.card_bij (fun (v : Fin (n - r)) _ ↦ Sum.inr v) ?_ ?_ ?_
    · intro v hv
      have hv' : repeatIdx s.1 (Fin.cast s.sum_eq.symm v) = b := (Finset.mem_filter.mp hv).2
      simp [hv']
    · intro v₁ _ v₂ _ h; exact Sum.inr.inj h
    · intro z hz
      cases z with
      | inr v =>
        have h := congrArg e (Finset.mem_filter.mp hz).2
        rw [splitModeEquiv_natAdd, splitModeEquiv_natAdd] at h
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sum.inr.inj h⟩, rfl⟩
      | inl a =>
        exfalso
        have h := congrArg e (Finset.mem_filter.mp hz).2
        rw [splitModeEquiv_castLE, splitModeEquiv_natAdd] at h
        cases h

/-- Permanent of `repeatSquare (blockIdMatrix hj W)` splits across the first `j` modes and the
remaining `m - j` modes: it vanishes whenever `p₁ ≠ p₂`, and when `p₁ = p₂` it equals
`p₁! * Per(W_{s₁, s₂})`. -/
theorem permanent_repeatSquare_blockIdMatrix {m j n r₁ r₂ : ℕ} (hj : j ≤ m)
    (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    (W : Matrix (Fin (m - j)) (Fin (m - j)) ℂ)
    (p₁ : FockIndex j r₁) (s₁ : FockIndex (m - j) (n - r₁))
    (p₂ : FockIndex j r₂) (s₂ : FockIndex (m - j) (n - r₂)) :
    (repeatSquare (blockIdMatrix hj W)
      (concatIndex hj p₁.1 s₁.1) (concatIndex hj p₂.1 s₂.1)
      (mem_modeSpace.mp (concatIndex_mem_modeSpace hj hr₁ p₁.2 s₁.2))
      (mem_modeSpace.mp (concatIndex_mem_modeSpace hj hr₂ p₂.2 s₂.2))).permanent =
      if h : r₁ = r₂ ∧ p₁.1 = p₂.1 then
        (multiFact p₁.1 : ℂ) *
          (repeatSquare W s₁.1 s₂.1 s₁.sum_eq (h.1 ▸ s₂.sum_eq)).permanent
      else 0 := by
  classical
  let e : Fin m ≃ Fin j ⊕ Fin (m - j) := splitModeEquiv hj
  let f₁ := splitRepeatMap hj hr₁ p₁ s₁
  let f₂ := splitRepeatMap hj hr₂ p₂ s₂
  have hrep : (repeatSquare (blockIdMatrix hj W)
      (concatIndex hj p₁.1 s₁.1) (concatIndex hj p₂.1 s₂.1)
      (mem_modeSpace.mp (concatIndex_mem_modeSpace hj hr₁ p₁.2 s₁.2))
      (mem_modeSpace.mp (concatIndex_mem_modeSpace hj hr₂ p₂.2 s₂.2))).permanent =
      ((blockIdMatrix hj W).submatrix f₁ f₂).permanent :=
    (permanent_submatrix_eq_permanent_repeatSquare (blockIdMatrix hj W) f₁ f₂
      (concatIndex hj p₁.1 s₁.1) (concatIndex hj p₂.1 s₂.1) _ _
      (card_filter_splitRepeatMap hj hr₁ p₁ s₁)
      (card_filter_splitRepeatMap hj hr₂ p₂ s₂)).symm
  rw [hrep]
  by_cases hr : r₁ = r₂
  · subst hr
    let φ : Fin r₁ ⊕ Fin (n - r₁) ≃ Fin n := (splitModeEquiv hr₁).symm
    have hφ_symm : ∀ z, splitModeEquiv hr₁ (φ z) = z := fun z ↦
      (splitModeEquiv hr₁).apply_symm_apply z
    have hblk : ((blockIdMatrix hj W).submatrix f₁ f₂).submatrix φ φ =
        Matrix.fromBlocks
          (repeatSquare (1 : Matrix (Fin j) (Fin j) ℂ) p₁.1 p₂.1 p₁.sum_eq p₂.sum_eq)
          0 0
          (repeatSquare W s₁.1 s₂.1 s₁.sum_eq s₂.sum_eq) := by
      ext x y
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, repeatSquare_apply,
            f₁, f₂, splitRepeatMap, hφ_symm]
          exact blockIdMatrix_castLE_castLE hj W _ _
        | inr b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
            f₁, f₂, splitRepeatMap, hφ_symm]
          exact blockIdMatrix_castLE_natAdd hj W _ _
      | inr a =>
        cases y with
        | inl b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
            f₁, f₂, splitRepeatMap, hφ_symm]
          exact blockIdMatrix_natAdd_castLE hj W _ _
        | inr b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, repeatSquare_apply,
            f₁, f₂, splitRepeatMap, hφ_symm]
          exact blockIdMatrix_natAdd_natAdd hj W _ _
    rw [← Matrix.permanent_submatrix_equiv φ, hblk, Matrix.permanent_fromBlocks_zero,
      permanent_repeatSquare_one]
    by_cases hp : p₁.1 = p₂.1 <;> simp [hp]
  · simp only [hr, false_and, ↓reduceDIte]
    rw [Matrix.permanent]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hcard₁ := card_filter_splitRepeatMap_isLeft hj hr₁ p₁ s₁
    have hcard₂ := card_filter_splitRepeatMap_isLeft hj hr₂ p₂ s₂
    have hnotall : ¬ ∀ x : Fin n, (e (f₁ (σ x))).isLeft = (e (f₂ x)).isLeft := by
      intro hall
      apply hr
      rw [← hcard₁, ← hcard₂]
      refine Finset.card_bij (fun x _ ↦ σ.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← hall (σ.symm x), σ.apply_symm_apply, hx]
      · intro _ _ _ _ h; exact σ.symm.injective h
      · intro y hy
        refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [hall y, hy]
    push Not at hnotall
    obtain ⟨x, hx⟩ := hnotall
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    simp only [Matrix.submatrix_apply, blockIdMatrix]
    change Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℂ) 0 0 W
      (e (f₁ (σ x))) (e (f₂ x)) = 0
    cases h1 : e (f₁ (σ x)) <;> cases h2 : e (f₂ x) <;> simp_all

/-- Action of `fockMatrix (blockIdMatrix hj W) n`: preserves the first `j` modes and acts as
`fockMatrix W (n - r)` on the remaining `m - j` modes. -/
theorem fockMatrix_blockIdMatrix {m j n r₁ r₂ : ℕ} (hj : j ≤ m)
    (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    (W : Matrix (Fin (m - j)) (Fin (m - j)) ℂ)
    (p₁ : FockIndex j r₁) (s₁ : FockIndex (m - j) (n - r₁))
    (p₂ : FockIndex j r₂) (s₂ : FockIndex (m - j) (n - r₂)) :
    fockMatrix (blockIdMatrix hj W) n
      ⟨concatIndex hj p₁.1 s₁.1, concatIndex_mem_modeSpace hj hr₁ p₁.2 s₁.2⟩
      ⟨concatIndex hj p₂.1 s₂.1, concatIndex_mem_modeSpace hj hr₂ p₂.2 s₂.2⟩ =
      if h : r₁ = r₂ ∧ p₁.1 = p₂.1 then
        fockMatrix W (n - r₁) s₁ ⟨s₂.1, h.1 ▸ s₂.2⟩
      else 0 := by
  rw [fockMatrix_apply, permanent_repeatSquare_blockIdMatrix hj hr₁ hr₂ W p₁ s₁ p₂ s₂]
  split_ifs with h
  · obtain ⟨hr, hp⟩ := h
    subst hr
    have hp' : p₁ = p₂ := Subtype.ext hp
    subst hp'
    rw [fockMatrix_apply, multiFact_concatIndex, multiFact_concatIndex]
    have hmul : ∀ a b : ℕ, (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) =
        (Real.sqrt (a : ℝ) : ℂ) * (Real.sqrt (b : ℝ) : ℂ) := fun a b ↦ by
      norm_cast
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    rw [hmul, hmul]
    have hsq : (Real.sqrt (multiFact p₁.1) : ℂ) * (Real.sqrt (multiFact p₁.1) : ℂ) =
        (multiFact p₁.1 : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hp_ne : (Real.sqrt (multiFact p₁.1) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt (multiFact p₁.1) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos p₁.1))
      exact_mod_cast this.ne'
    have hs1_ne : (Real.sqrt (multiFact s₁.1) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt (multiFact s₁.1) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos s₁.1))
      exact_mod_cast this.ne'
    have hs2_ne : (Real.sqrt (multiFact s₂.1) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt (multiFact s₂.1) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFact_pos s₂.1))
      exact_mod_cast this.ne'
    rw [← hsq]
    field_simp [hp_ne, hs1_ne, hs2_ne]
  · simp

end Papers.arxiv_2102_04579

end
