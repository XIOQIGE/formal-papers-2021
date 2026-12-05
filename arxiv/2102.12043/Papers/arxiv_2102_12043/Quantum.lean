module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahan Claes, Wim van Dam, "Instance
   Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models
   at Infinite Size", arXiv:2102.12043, https://arxiv.org/abs/2102.12043, DOI:
   https://doi.org/10.22331/q-2021-09-15-542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12043.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Quantum Mechanics of Depth-1 QAOA on Mixed-Spin Models

This module establishes the finite-size quantum-mechanical identities from Sections 2 and 4.1–4.2
of `arXiv:2102.12043`:

- Diagonal representation and Hermiticity of `mixedSpinHamiltonian` and `scaledHamiltonian`.
- Exact matrix exponential of `mixerHamiltonian` via commuting Pauli-`X` operators, giving
  exact entrywise matrix elements `⟨z|e^{iβB}|z'⟩`, translation invariance (line 290), and
  the `Q_{ss'}` weight factorization (Eq. `eq:QDefinition`).
- Unitarity of `qaoaUnitary`, normalization `‖qaoaState‖ = 1`, and nonnegativity of the quantum
  measurement variance `⟨(H/n)^2⟩ - ⟨H/n⟩^2 ≥ 0` (Section 2 Eq. 3 & Section 3.1
  Eq. `eq:TotalVariance`).
- The triple-sum expansion of `⟨e^{iλ H / n}⟩` (Section 4.1, lines 282–288).
-/

public section

namespace Papers.arxiv_2102_12043

open scoped BigOperators
open Complex Matrix Cslib.BitString Cslib.Quantum

/-! ### Spin products and diagonal Hamiltonian representation -/

private lemma signVal_sum_bool {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    signVal (∑ i ∈ s, f i) = ∏ i ∈ s, signVal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signVal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hadd : ∀ b c : Bool, b + c = (b ^^ c) := fun _ _ ↦ rfl
    rw [hadd, signVal_xor, ih]

/-- `spinProd S z` equals `signVal (subsetIndicator S ⬝ᵥ z)`. -/
theorem spinProd_eq_signVal_dotProduct {n : ℕ} (S : Finset (Fin n)) (z : SpinConfig n) :
    spinProd S z = signVal (subsetIndicator S ⬝ᵥ z) := by
  rw [dotProduct, signVal_sum_bool, spinProd_eq_prod]
  have hsub : ∏ i ∈ S, signVal (subsetIndicator S i * z i) =
      ∏ i : Fin n, signVal (subsetIndicator S i * z i) := by
    apply Finset.prod_subset (Finset.subset_univ S)
    intro i _ hi
    simp only [subsetIndicator_apply, hi, decide_false]
    change signVal (false && z i) = 1
    simp [signVal]
  rw [← hsub]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [subsetIndicator_apply, hi, decide_true]
  change signVal (z i) = signVal (true && z i)
  simp

/-- Multiplying two spin configurations componentwise (XOR in `Bool`) multiplies `spinProd`. -/
theorem spinProd_add {n : ℕ} (S : Finset (Fin n)) (z z' : SpinConfig n) :
    spinProd S (z + z') = spinProd S z * spinProd S z' := by
  simp only [spinProd_eq_prod, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change signVal (z i ^^ z' i) = signVal (z i) * signVal (z' i)
  exact signVal_xor (z i) (z' i)

/-- Every spin product squares to `1`. -/
theorem spinProd_mul_self {n : ℕ} (S : Finset (Fin n)) (z : SpinConfig n) :
    spinProd S z * spinProd S z = 1 := by
  simp only [spinProd_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ signVal_mul_self (z i)

/-- Every spin product has absolute value `1`. -/
theorem abs_spinProd {n : ℕ} (S : Finset (Fin n)) (z : SpinConfig n) :
    |spinProd S z| = 1 := by
  simp only [spinProd_eq_prod, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ abs_signVal (z i)

/-- `mixedSpinHamiltonian` is diagonal in the `Z`-basis with eigenvalues `mixedSpinEnergy`. -/
theorem mixedSpinHamiltonian_eq_diagonal (n d : ℕ) (J : SpinSubset n d → ℝ) :
    mixedSpinHamiltonian n d J =
      Matrix.diagonal (fun z : SpinConfig n ↦ (mixedSpinEnergy n d J z : ℂ)) := by
  ext y z
  rw [mixedSpinHamiltonian_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliZPow_apply,
    Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz
    rw [mixedSpinEnergy_eq_sum]
    simp only [↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← spinProd_eq_signVal_dotProduct]
  · simp [hyz]

/-- `mixedSpinHamiltonian` is Hermitian. -/
theorem mixedSpinHamiltonian_isHermitian (n d : ℕ) (J : SpinSubset n d → ℝ) :
    (mixedSpinHamiltonian n d J).IsHermitian := by
  rw [mixedSpinHamiltonian_eq_diagonal]
  ext y z
  simp only [conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · have hzy : z ≠ y := Ne.symm hyz
    simp [hyz, hzy]

/-- `scaledHamiltonian` is diagonal with eigenvalues `mixedSpinEnergy / n`. -/
theorem scaledHamiltonian_eq_diagonal (n d : ℕ) (J : SpinSubset n d → ℝ) :
    scaledHamiltonian n d J =
      Matrix.diagonal (fun z : SpinConfig n ↦ ((mixedSpinEnergy n d J z / (n : ℝ) : ℝ) : ℂ)) := by
  rw [scaledHamiltonian_eq_smul, mixedSpinHamiltonian_eq_diagonal]
  ext y z
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  split_ifs with h
  · push_cast; ring
  · simp

/-- The `m`-th power of `scaledHamiltonian` is diagonal with eigenvalues `(H(z) / n)^m`. -/
theorem scaledHamiltonian_pow_eq_diagonal (n d : ℕ) (J : SpinSubset n d → ℝ) (m : ℕ) :
    (scaledHamiltonian n d J) ^ m =
      Matrix.diagonal
        (fun z : SpinConfig n ↦ (((mixedSpinEnergy n d J z / (n : ℝ)) ^ m : ℝ) : ℂ)) := by
  rw [scaledHamiltonian_eq_diagonal, Matrix.diagonal_pow]
  congr 1
  ext z
  push_cast
  rfl

/-- `e^{c H}` is diagonal with entries `exp(c * H(z))`. -/
theorem exp_smul_mixedSpinHamiltonian (n d : ℕ) (J : SpinSubset n d → ℝ) (c : ℂ) :
    NormedSpace.exp (c • mixedSpinHamiltonian n d J) =
      Matrix.diagonal (fun z : SpinConfig n ↦ Complex.exp (c * (mixedSpinEnergy n d J z : ℂ))) := by
  rw [mixedSpinHamiltonian_eq_diagonal]
  have hsmul : c • Matrix.diagonal (fun z : SpinConfig n ↦ (mixedSpinEnergy n d J z : ℂ)) =
      Matrix.diagonal (fun z : SpinConfig n ↦ c * (mixedSpinEnergy n d J z : ℂ)) := by
    ext y z
    simp [Matrix.diagonal_apply]
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  ext z
  rw [Pi.exp_def]
  exact congrFun Complex.exp_eq_exp_ℂ.symm _

/-- `e^{i λ H / n}` is diagonal with entries `exp(i λ H(z) / n)`. -/
theorem exp_I_mul_scaledHamiltonian (n d : ℕ) (J : SpinSubset n d → ℝ) (lam : ℝ) :
    NormedSpace.exp ((Complex.I * (lam : ℂ)) • scaledHamiltonian n d J) =
      Matrix.diagonal (fun z : SpinConfig n ↦
        Complex.exp (Complex.I * (lam : ℂ) * ((mixedSpinEnergy n d J z / (n : ℝ) : ℝ) : ℂ))) := by
  rw [scaledHamiltonian_eq_diagonal]
  have hsmul : (Complex.I * (lam : ℂ)) •
      Matrix.diagonal (fun z : SpinConfig n ↦ ((mixedSpinEnergy n d J z / (n : ℝ) : ℝ) : ℂ)) =
      Matrix.diagonal (fun z : SpinConfig n ↦
        Complex.I * (lam : ℂ) * ((mixedSpinEnergy n d J z / (n : ℝ) : ℝ) : ℂ)) := by
    ext y z
    simp [Matrix.diagonal_apply]
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  ext z
  rw [Pi.exp_def]
  exact congrFun Complex.exp_eq_exp_ℂ.symm _

/-! ### Exact matrix exponential of the mixing Hamiltonian `B` -/

/-- `mixerHamiltonian` is Hermitian. -/
theorem mixerHamiltonian_isHermitian (n : ℕ) : (mixerHamiltonian n).IsHermitian := by
  rw [mixerHamiltonian_eq_sum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ pauliXPow_isHermitian _

private lemma exp_I_smul_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A * A = 1) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • A) =
      (Complex.cos (t : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.I * Complex.sin (t : ℂ)) • A := by
  let Pp : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + A)
  let Pm : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) - A)
  have hPsum : Pp + Pm = 1 := by
    dsimp only [Pp, Pm]
    rw [← smul_add, show ((1 : Matrix ι ι ℂ) + A) + ((1 : Matrix ι ι ℂ) - A) =
      (2 : ℂ) • (1 : Matrix ι ι ℂ) by rw [two_smul]; abel, smul_smul]
    norm_num
  have hPdiff : Pp - Pm = A := by
    dsimp only [Pp, Pm]
    rw [← smul_sub, show ((1 : Matrix ι ι ℂ) + A) - ((1 : Matrix ι ι ℂ) - A) = (2 : ℂ) • A by
      rw [two_smul]; abel, smul_smul]
    norm_num
  have hPp2 : Pp * Pp = Pp := by
    dsimp only [Pp]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add, one_mul, mul_one,
      one_mul, hA, show (1 + A) + (A + 1) = (2 : ℂ) • (1 + A) by rw [two_smul]; abel, smul_smul]
    congr 1; ring
  have hPm2 : Pm * Pm = Pm := by
    dsimp only [Pm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub, one_mul, mul_one,
      one_mul, hA, show (1 - A) - (A - 1) = (2 : ℂ) • (1 - A) by rw [two_smul]; abel, smul_smul]
    congr 1; ring
  have hPpm : Pp * Pm = 0 := by
    dsimp only [Pp, Pm]
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hA]
    have : (1 - A) + (A - 1) = (0 : Matrix ι ι ℂ) := by abel
    rw [this, smul_zero, smul_zero]
  have hPmp : Pm * Pp = 0 := by
    dsimp only [Pp, Pm]
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hA]
    have : (1 + A) - (A + 1) = (0 : Matrix ι ι ℂ) := by abel
    rw [this, smul_zero, smul_zero]
  let φ : ℂ × ℂ →+* Matrix ι ι ℂ :=
    { toFun := fun p ↦ p.1 • Pp + p.2 • Pm
      map_one' := by simp [hPsum]
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          hPp2, hPm2, hPpm, hPmp, smul_zero, add_zero, zero_add, smul_smul]
        rw [mul_comm q.1 p.1, mul_comm q.2 p.2]
      map_zero' := by simp
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }
  have hcont : Continuous φ :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hmap_exp : ∀ x : ℂ × ℂ, NormedSpace.exp (φ x) = φ (NormedSpace.exp x) := by
    intro x
    rw [NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix ι ι ℂ)]
    have hhs : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℚ)⁻¹ : ℚ) • x ^ k) (NormedSpace.exp x) := by
      have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) x
      simpa using h
    have hhs_map : HasSum (fun k : ℕ ↦ φ (((Nat.factorial k : ℚ)⁻¹ : ℚ) • x ^ k))
        (φ (NormedSpace.exp x)) :=
      hhs.map φ.toAddMonoidHom hcont
    have hterm : ∀ k : ℕ,
        φ (((Nat.factorial k : ℚ)⁻¹ : ℚ) • x ^ k) = ((Nat.factorial k : ℚ)⁻¹ : ℚ) • (φ x) ^ k := by
      intro k
      rw [← φ.map_pow]
      set q : ℚ := (Nat.factorial k : ℚ)⁻¹
      set p : ℂ × ℂ := x ^ k
      change (q • p.1) • Pp + (q • p.2) • Pm = q • (p.1 • Pp + p.2 • Pm)
      rw [smul_add, smul_assoc, smul_assoc]
    simp_rw [hterm] at hhs_map
    exact hhs_map.tsum_eq
  have harg : φ (Complex.I * (t : ℂ), -(Complex.I * (t : ℂ))) = (Complex.I * (t : ℂ)) • A := by
    change (Complex.I * (t : ℂ)) • Pp + (-(Complex.I * (t : ℂ))) • Pm = (Complex.I * (t : ℂ)) • A
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, hPdiff]
  rw [← harg, hmap_exp]
  have hexp_prod : NormedSpace.exp (Complex.I * (t : ℂ), -(Complex.I * (t : ℂ))) =
      (Complex.exp (Complex.I * (t : ℂ)), Complex.exp (-(Complex.I * (t : ℂ)))) := by
    ext <;> simp [Prod.fst_exp, Prod.snd_exp, Complex.exp_eq_exp_ℂ]
  rw [hexp_prod]
  change Complex.exp (Complex.I * (t : ℂ)) • Pp + Complex.exp (-(Complex.I * (t : ℂ))) • Pm = _
  dsimp only [Pp, Pm]
  rw [smul_smul, smul_smul, smul_add, smul_sub, Complex.cos, Complex.sin]
  have h1 : Complex.exp (Complex.I * (t : ℂ)) * (2 : ℂ)⁻¹ +
      Complex.exp (-(Complex.I * (t : ℂ))) * (2 : ℂ)⁻¹ =
      (Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I)) / 2 := by
    rw [mul_comm Complex.I (t : ℂ), show -(↑t * Complex.I) = -↑t * Complex.I by ring]
    ring
  have h2 : Complex.exp (Complex.I * (t : ℂ)) * (2 : ℂ)⁻¹ -
      Complex.exp (-(Complex.I * (t : ℂ))) * (2 : ℂ)⁻¹ =
      Complex.I * ((Complex.exp (-(t : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * Complex.I)) * Complex.I / 2) := by
    rw [mul_comm Complex.I (t : ℂ), show -(↑t * Complex.I) = -↑t * Complex.I by ring]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((Complex.exp (-↑t * Complex.I) - Complex.exp (↑t * Complex.I)) / 2) *
      hI2.symm
  calc
    (Complex.exp (Complex.I * ↑t) * 2⁻¹) • (1 : Matrix ι ι ℂ) +
        (Complex.exp (Complex.I * ↑t) * 2⁻¹) • A +
      ((Complex.exp (-(Complex.I * ↑t)) * 2⁻¹) • (1 : Matrix ι ι ℂ) -
        (Complex.exp (-(Complex.I * ↑t)) * 2⁻¹) • A)
      = (Complex.exp (Complex.I * ↑t) * 2⁻¹ + Complex.exp (-(Complex.I * ↑t)) * 2⁻¹) •
          (1 : Matrix ι ι ℂ) +
        (Complex.exp (Complex.I * ↑t) * 2⁻¹ - Complex.exp (-(Complex.I * ↑t)) * 2⁻¹) • A := by
        rw [add_smul, sub_smul]; abel
    _ = ((Complex.exp (↑t * Complex.I) + Complex.exp (-↑t * Complex.I)) / 2) •
          (1 : Matrix ι ι ℂ) +
        (Complex.I * ((Complex.exp (-↑t * Complex.I) -
          Complex.exp (↑t * Complex.I)) * Complex.I / 2)) • A := by rw [h1, h2]

private lemma commute_pauliXPow_single {n : ℕ} (j k : Fin n) :
    Commute (pauliXPow (Pi.single j true)) (pauliXPow (Pi.single k true)) := by
  change pauliXPow (Pi.single j true) * pauliXPow (Pi.single k true) =
    pauliXPow (Pi.single k true) * pauliXPow (Pi.single j true)
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

private lemma commute_cos_sin_pauliX {n : ℕ} (t : ℝ) (j k : Fin n) :
    Commute
      ((Complex.cos (t : ℂ)) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
        (Complex.I * Complex.sin (t : ℂ)) • pauliXPow (Pi.single j true))
      ((Complex.cos (t : ℂ)) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
        (Complex.I * Complex.sin (t : ℂ)) • pauliXPow (Pi.single k true)) := by
  have hc : pauliXPow (Pi.single j true) * pauliXPow (Pi.single k true) =
      pauliXPow (Pi.single k true) * pauliXPow (Pi.single j true) := commute_pauliXPow_single j k
  change _ * _ = _ * _
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, hc]
  rw [mul_comm (Complex.I * Complex.sin (t : ℂ)) (Complex.cos (t : ℂ))]
  abel

private lemma pairwise_commute_cos_sin_pauliX {n : ℕ} (s : Finset (Fin n)) (t : ℝ) :
    (s : Set (Fin n)).Pairwise (Function.onFun Commute fun j ↦
      (Complex.cos (t : ℂ)) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
        (Complex.I * Complex.sin (t : ℂ)) • pauliXPow (Pi.single j true)) :=
  fun j _ k _ _ ↦ commute_cos_sin_pauliX t j k

private lemma noncommProd_exp_pauliX {n : ℕ} (s : Finset (Fin n)) (t : ℝ) :
    s.noncommProd
      (fun j ↦ (Complex.cos (t : ℂ)) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
        (Complex.I * Complex.sin (t : ℂ)) • pauliXPow (Pi.single j true))
      (pairwise_commute_cos_sin_pauliX s t) =
      ∑ T ∈ s.powerset,
        ((Complex.cos (t : ℂ)) ^ (s.card - T.card) *
          (Complex.I * Complex.sin (t : ℂ)) ^ T.card) • pauliXPow (subsetIndicator T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
      pow_zero, mul_one, one_smul]
    rw [← pauliXPow_zero]
    congr 1; ext i; simp [subsetIndicator_apply]; rfl
  | insert a s ha ih =>
    have hins := Finset.noncommProd_insert_of_notMem s a
      (fun j ↦ (Complex.cos (t : ℂ)) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
        (Complex.I * Complex.sin (t : ℂ)) • pauliXPow (Pi.single j true))
      (pairwise_commute_cos_sin_pauliX (insert a s) t) ha
    rw [hins, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hTsub : T ⊆ s := Finset.mem_powerset.mp hT
        have hTle : T.card ≤ s.card := Finset.card_le_card hTsub
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hTle, pow_succ',
          Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_assoc]
      · rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ hEq ↦ by
          have h1 : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
          have h2 : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
          exact Finset.erase_insert h1 ▸ Finset.erase_insert h2 ▸ congrArg (·.erase a) hEq)]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haT,
          Nat.succ_sub_succ, Matrix.smul_mul, Matrix.mul_smul, pauliXPow_mul, smul_smul]
        congr 1
        · rw [pow_succ']; ring
        · congr 1
          ext i
          simp only [Pi.add_apply, subsetIndicator_apply, Finset.mem_insert]
          by_cases hia : i = a
          · subst hia; simp [Pi.single_eq_same, haT]; rfl
          · simp only [Pi.single_eq_of_ne hia, hia, false_or, zero_add]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))

/-- Exact matrix elements of `e^{i t B}` in the `Z`-basis:
`⟨z | e^{i t B} | z'⟩ = ∏_{j=1}^n (if z_j = z'_j then cos t else i sin t)`. -/
theorem exp_I_mul_mixerHamiltonian_apply (n : ℕ) (t : ℝ) (z z' : SpinConfig n) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • mixerHamiltonian n) z z' =
      ∏ j : Fin n, if z j = z' j then Complex.cos (t : ℂ) else Complex.I * Complex.sin (t : ℂ) := by
  have hcomm_smul : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (Function.onFun Commute fun j ↦ (Complex.I * (t : ℂ)) • pauliXPow (Pi.single j true)) := by
    intro j _ k _ _
    change ((Complex.I * (t : ℂ)) • pauliXPow (Pi.single j true)) *
        ((Complex.I * (t : ℂ)) • pauliXPow (Pi.single k true)) =
      ((Complex.I * (t : ℂ)) • pauliXPow (Pi.single k true)) *
        ((Complex.I * (t : ℂ)) • pauliXPow (Pi.single j true))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      commute_pauliXPow_single j k]
  have hmat : NormedSpace.exp ((Complex.I * (t : ℂ)) • mixerHamiltonian n) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((Complex.cos (t : ℂ)) ^ (n - T.card) *
          (Complex.I * Complex.sin (t : ℂ)) ^ T.card) • pauliXPow (subsetIndicator T) := by
    rw [mixerHamiltonian_eq_sum, Finset.smul_sum, Matrix.exp_sum_of_commute _ _ hcomm_smul]
    have hcongr : (Finset.univ : Finset (Fin n)).noncommProd
        (fun j ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • pauliXPow (Pi.single j true)))
        (fun j _ k _ _ ↦ by
          change Commute
            (NormedSpace.exp ((Complex.I * (t : ℂ)) • pauliXPow (Pi.single j true)))
            (NormedSpace.exp ((Complex.I * (t : ℂ)) • pauliXPow (Pi.single k true)))
          rw [exp_I_smul_involution _ (pauliXPow_mul_self _) t,
            exp_I_smul_involution _ (pauliXPow_mul_self _) t]
          exact commute_cos_sin_pauliX t j k) =
        (Finset.univ : Finset (Fin n)).noncommProd
          (fun j ↦ (Complex.cos (t : ℂ)) • (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) +
            (Complex.I * Complex.sin (t : ℂ)) • pauliXPow (Pi.single j true))
          (pairwise_commute_cos_sin_pauliX Finset.univ t) :=
      Finset.noncommProd_congr rfl (fun j _ ↦
        exp_I_smul_involution (pauliXPow (Pi.single j true)) (pauliXPow_mul_self _) t) _
    rw [hcongr, noncommProd_exp_pauliX, Finset.card_univ, Fintype.card_fin]
  rw [hmat]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliXPow_apply]
  let D : Finset (Fin n) := Finset.univ.filter fun j ↦ z j ≠ z' j
  have huniq : ∀ T : Finset (Fin n), z' = z + subsetIndicator T ↔ T = D := by
    intro T
    constructor
    · intro h
      ext j
      have hj := congrFun h j
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        subsetIndicator_apply] at hj ⊢
      change z' j = (z j ^^ decide (j ∈ T)) at hj
      cases hzj : z j <;> cases hzj' : z' j <;> by_cases hmem : j ∈ T <;>
        simp [hzj, hzj', hmem] at hj ⊢
    · rintro rfl
      ext j
      simp only [D, Pi.add_apply, subsetIndicator_apply, Finset.mem_filter, Finset.mem_univ,
        true_and]
      change z' j = (z j ^^ decide (z j ≠ z' j))
      cases z j <;> cases z' j <;> rfl
  rw [Finset.sum_eq_single D]
  · have hDz : z' = z + subsetIndicator D := (huniq D).mpr rfl
    have hite : (if z' = z + subsetIndicator D then (1 : ℂ) else 0) = 1 := by simp [hDz]
    rw [hite, mul_one]
    have hsplit : ∏ j : Fin n,
        (if z j = z' j then Complex.cos (t : ℂ) else Complex.I * Complex.sin (t : ℂ)) =
        (∏ j ∈ Dᶜ, Complex.cos (t : ℂ)) * (∏ j ∈ D, Complex.I * Complex.sin (t : ℂ)) := by
      rw [← Finset.prod_compl_mul_prod D]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [D, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_not] at hj
        simp [hj]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
    rw [hsplit, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  · intro T _ hTD
    simp [(huniq T).not.mpr hTD]
  · intro hD
    exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ D)) hD

/-- Translation invariance of the mixer propagator (Section 4.1, line 290):
`⟨z | e^{i t B} | z'⟩ = ⟨z + z' | e^{i t B} | (+1)^n⟩`. -/
theorem exp_I_mul_mixerHamiltonian_shift (n : ℕ) (t : ℝ) (z z' : SpinConfig n) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • mixerHamiltonian n) z z' =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • mixerHamiltonian n) (z + z') 0 := by
  rw [exp_I_mul_mixerHamiltonian_apply, exp_I_mul_mixerHamiltonian_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hiff : (z j = z' j) ↔ ((z + z') j = (0 : SpinConfig n) j) := by
    change z j = z' j ↔ (z j ^^ z' j) = false
    cases z j <;> cases z' j <;> decide
  simp [hiff]

/-- Symmetry of the mixer propagator: `⟨z | e^{i t B} | z'⟩ = ⟨z' | e^{i t B} | z⟩`. -/
theorem exp_I_mul_mixerHamiltonian_symm (n : ℕ) (t : ℝ) (z z' : SpinConfig n) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • mixerHamiltonian n) z z' =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • mixerHamiltonian n) z' z := by
  rw [exp_I_mul_mixerHamiltonian_apply, exp_I_mul_mixerHamiltonian_apply]
  refine Finset.prod_congr rfl fun j _ ↦ by simp [eq_comm]

/-- Site-by-site factorization of the mixer weight product (Eq. `eq:QDefinition`, lines 325–332):
`⟨z|e^{iβB}|(+1)^n⟩ ⟨(+1)^n|e^{-iβB}|z'⟩ = ∏_{j=1}^n Q_{z_j, z'_j}`. -/
theorem mixer_weight_prod_eq (n : ℕ) (β : ℝ) (z z' : SpinConfig n) :
    NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
        NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z' =
      ∏ j : Fin n, qWeight β (z j, z' j) := by
  have hneg : (-Complex.I * (β : ℂ)) = Complex.I * ((-β : ℝ) : ℂ) := by push_cast; ring
  rw [hneg, exp_I_mul_mixerHamiltonian_apply, exp_I_mul_mixerHamiltonian_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (if z j = false then Complex.cos (β : ℂ) else Complex.I * Complex.sin (β : ℂ)) *
      (if false = z' j then Complex.cos ((-β : ℝ) : ℂ)
        else Complex.I * Complex.sin ((-β : ℝ) : ℂ)) =
      qWeight β (z j, z' j)
  rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  cases z j <;> cases z' j
  · simp [qWeight_false_false, Complex.ofReal_cos, sq]
  · simp only [↓reduceIte, Bool.false_eq_true, qWeight_false_true, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  · simp only [↓reduceIte, Bool.true_eq_false, qWeight_true_false, Complex.ofReal_cos,
      Complex.ofReal_sin]
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, qWeight_true_true,
      Complex.ofReal_sin]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(Complex.sin (β : ℂ) ^ 2) * hI2

/-! ### Unitarity, normalization, and QAOA expectation identities -/

/-- The uniform superposition `|Σ⟩` has unit norm. -/
theorem norm_uniformState (n : ℕ) : ‖uniformState n‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ‖uniformState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformState_ofLp, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (uniformState n)]

private lemma exp_neg_I_smul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A))ᴴ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • A) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq]
  congr 1
  have hstar : star (-Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) := by
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hstar]

/-- `e^{-i t A}` is unitary whenever `A` is Hermitian. -/
theorem exp_neg_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A))ᴴ *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) = 1
  rw [exp_neg_I_smul_conjTranspose hA t]
  have hcomm : Commute ((Complex.I * (t : ℂ)) • A) ((-Complex.I * (t : ℂ)) • A) := by
    change ((Complex.I * (t : ℂ)) • A) * ((-Complex.I * (t : ℂ)) • A) =
      ((-Complex.I * (t : ℂ)) • A) * ((Complex.I * (t : ℂ)) • A)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  have hadd := Matrix.exp_add_of_commute _ _ hcomm
  rw [← hadd, ← add_smul]
  have hzero : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
  rw [hzero, zero_smul, NormedSpace.exp_zero]

/-- Depth-1 QAOA evolution is unitary for any Hermitian Hamiltonian `H`. -/
theorem qaoaUnitary_mem_unitaryGroup (n : ℕ)
    {H : Matrix (SpinConfig n) (SpinConfig n) ℂ} (hH : H.IsHermitian) (β γ : ℝ) :
    qaoaUnitary n H β γ ∈ Matrix.unitaryGroup (SpinConfig n) ℂ := by
  rw [qaoaUnitary_eq_mul]
  exact Submonoid.mul_mem _ (exp_neg_I_smul_mem_unitaryGroup (mixerHamiltonian_isHermitian n) β)
    (exp_neg_I_smul_mem_unitaryGroup hH γ)

/-- Depth-1 QAOA state `|β; γ⟩` has unit norm for any Hermitian Hamiltonian `H`. -/
theorem norm_qaoaState (n : ℕ)
    {H : Matrix (SpinConfig n) (SpinConfig n) ℂ} (hH : H.IsHermitian) (β γ : ℝ) :
    ‖qaoaState n H β γ‖ = 1 := by
  have hU := qaoaUnitary_mem_unitaryGroup n hH β γ
  have hUstar : (qaoaUnitary n H β γ)ᴴ * qaoaUnitary n H β γ = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hsq : ((‖qaoaState n H β γ‖ ^ 2 : ℝ) : ℂ) = ((‖uniformState n‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ ψ : EuclideanSpace ℂ (SpinConfig n),
        inner ℂ ψ ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := fun ψ ↦ by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [← hinner, ← hinner, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, qaoaState_ofLp]
    rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hUstar, Matrix.vecMul_one, dotProduct_comm]
  have hsqR : ‖qaoaState n H β γ‖ ^ 2 = 1 := by
    rw [norm_uniformState, one_pow] at hsq
    exact_mod_cast hsq
  nlinarith [norm_nonneg (qaoaState n H β γ)]

/-- Expectation of any diagonal operator in state `ψ` is `∑_z |ψ_z|^2 f(z)`. -/
theorem qaoaExpect_diagonal {n : ℕ} (ψ : EuclideanSpace ℂ (SpinConfig n))
    (f : SpinConfig n → ℂ) :
    qaoaExpect ψ (Matrix.diagonal f) = ∑ z : SpinConfig n, ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) * f z := by
  rw [qaoaExpect_eq_inner, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hnorm : ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) = ψ.ofLp z * star (ψ.ofLp z) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hnorm]; ring

/-- For a real diagonal operator, `qaoaExpect` is purely real and equals `∑_z |ψ_z|^2 f(z)`. -/
theorem qaoaRealExpect_diagonal {n : ℕ} (ψ : EuclideanSpace ℂ (SpinConfig n))
    (f : SpinConfig n → ℝ) :
    qaoaRealExpect ψ (Matrix.diagonal (fun z ↦ (f z : ℂ))) =
      ∑ z : SpinConfig n, ‖ψ.ofLp z‖ ^ 2 * f z := by
  rw [qaoaRealExpect_eq_re, qaoaExpect_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- For a real diagonal operator, `qaoaExpect` equals the coercion of `qaoaRealExpect`. -/
theorem qaoaExpect_diagonal_ofReal {n : ℕ} (ψ : EuclideanSpace ℂ (SpinConfig n))
    (f : SpinConfig n → ℝ) :
    qaoaExpect ψ (Matrix.diagonal (fun z ↦ (f z : ℂ))) =
      (qaoaRealExpect ψ (Matrix.diagonal (fun z ↦ (f z : ℂ))) : ℂ) := by
  rw [qaoaExpect_diagonal, qaoaRealExpect_diagonal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ ↦ by push_cast; rfl

/-- Quantum measurement variance of any real diagonal observable is nonnegative in any unit state
(Section 2 Eq. 3 & Section 3.1 Eq. `eq:TotalVariance`). -/
theorem qaoa_quantum_variance_nonneg {n : ℕ} {ψ : EuclideanSpace ℂ (SpinConfig n)}
    (hψ : ‖ψ‖ = 1) (f : SpinConfig n → ℝ) :
    0 ≤ qaoaRealExpect ψ (Matrix.diagonal (fun z ↦ ((f z ^ 2 : ℝ) : ℂ))) -
      (qaoaRealExpect ψ (Matrix.diagonal (fun z ↦ (f z : ℂ)))) ^ 2 := by
  set μ := qaoaRealExpect ψ (Matrix.diagonal (fun z ↦ (f z : ℂ)))
  have hsum_prob : ∑ z : SpinConfig n, ‖ψ.ofLp z‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hid : qaoaRealExpect ψ (Matrix.diagonal (fun z ↦ ((f z ^ 2 : ℝ) : ℂ))) - μ ^ 2 =
      ∑ z : SpinConfig n, ‖ψ.ofLp z‖ ^ 2 * (f z - μ) ^ 2 := by
    have hμ : μ = ∑ z : SpinConfig n, ‖ψ.ofLp z‖ ^ 2 * f z := qaoaRealExpect_diagonal ψ f
    rw [qaoaRealExpect_diagonal]
    have hexp : ∑ z : SpinConfig n, ‖ψ.ofLp z‖ ^ 2 * (f z - μ) ^ 2 =
        (∑ z : SpinConfig n, ‖ψ.ofLp z‖ ^ 2 * f z ^ 2) -
          2 * μ * (∑ z : SpinConfig n, ‖ψ.ofLp z‖ ^ 2 * f z) +
          μ ^ 2 * (∑ z : SpinConfig n, ‖ψ.ofLp z‖ ^ 2) := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun z _ ↦ by ring
      · refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hexp, ← hμ, hsum_prob]
    ring
  rw [hid]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Conjugated operator formula `⟨β;γ | O | β;γ⟩ = ⟨Σ | e^{iγH} e^{iβB} O e^{-iβB} e^{-iγH} | Σ⟩`.
-/
theorem qaoaExpect_eq_conj (n d : ℕ) (J : SpinSubset n d → ℝ) (β γ : ℝ)
    (O : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    qaoaExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ) O =
      qaoaExpect (uniformState n)
        (NormedSpace.exp ((Complex.I * (γ : ℂ)) • mixedSpinHamiltonian n d J) *
          NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) *
          O *
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) *
          NormedSpace.exp ((-Complex.I * (γ : ℂ)) • mixedSpinHamiltonian n d J)) := by
  have hHstar := exp_neg_I_smul_conjTranspose (mixedSpinHamiltonian_isHermitian n d J) γ
  have hBstar := exp_neg_I_smul_conjTranspose (mixerHamiltonian_isHermitian n) β
  have hUstar : (qaoaUnitary n (mixedSpinHamiltonian n d J) β γ)ᴴ =
      NormedSpace.exp ((Complex.I * (γ : ℂ)) • mixedSpinHamiltonian n d J) *
        NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) := by
    rw [qaoaUnitary_eq_mul, Matrix.conjTranspose_mul, hHstar, hBstar]
  rw [qaoaExpect_eq_inner, qaoaExpect_eq_inner, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp, qaoaState_ofLp]
  rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hUstar, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [qaoaUnitary_eq_mul]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Triple-sum expansion of the moment-generating function `⟨e^{iλ H / n}⟩` after the bitstring
shift `z ↦ z + z''`, `z' ↦ z' + z''` (Section 4.1, lines 282–288). -/
theorem qaoaExpect_exp_eq_sum_triple (n d : ℕ) (J : SpinSubset n d → ℝ) (β γ lam : ℝ) :
    qaoaExpect (qaoaState n (mixedSpinHamiltonian n d J) β γ)
        (NormedSpace.exp ((Complex.I * (lam : ℂ)) • scaledHamiltonian n d J)) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        ∑ z : SpinConfig n, ∑ z' : SpinConfig n, ∑ z'' : SpinConfig n,
          Complex.exp (Complex.I * ∑ S : SpinSubset n d,
            (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S) *
              (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
          (NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n) z 0 *
            NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) 0 z') := by
  rw [qaoaExpect_eq_conj, exp_smul_mixedSpinHamiltonian, exp_smul_mixedSpinHamiltonian,
    exp_I_mul_scaledHamiltonian]
  set Epos := NormedSpace.exp ((Complex.I * (β : ℂ)) • mixerHamiltonian n)
  set Eneg := NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n)
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hsqrt : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * star ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h2pos]
    push_cast; rfl
  -- Expand `qaoaExpect (uniformState n) (D₁ * Epos * D₂ * Eneg * D₃)` into a triple sum
  have hexp1 : qaoaExpect (uniformState n)
      (Matrix.diagonal (fun z ↦ Complex.exp (Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J z : ℂ))) *
        Epos *
        Matrix.diagonal (fun z ↦
          Complex.exp (Complex.I * (lam : ℂ) * ((mixedSpinEnergy n d J z / (n : ℝ) : ℝ) : ℂ))) *
        Eneg *
        Matrix.diagonal (fun z ↦
          Complex.exp (-Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J z : ℂ)))) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        ∑ z'' : SpinConfig n, ∑ z : SpinConfig n, ∑ z' : SpinConfig n,
          Complex.exp (Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J z : ℂ) +
            (-Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J z' : ℂ)) +
            Complex.I * (lam : ℂ) * ((mixedSpinEnergy n d J z'' / (n : ℝ) : ℝ) : ℂ)) *
          (Epos z z'' * Eneg z'' z') := by
    rw [qaoaExpect_eq_inner, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
      Pi.star_apply, uniformState_ofLp, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hreord : ∀ (F : SpinConfig n → SpinConfig n → SpinConfig n → ℂ),
        ∑ z'' : SpinConfig n, ∑ z : SpinConfig n, ∑ z' : SpinConfig n, F z z' z'' =
        ∑ z : SpinConfig n, ∑ z' : SpinConfig n, ∑ z'' : SpinConfig n, F z z' z'' := by
      intro F
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
    rw [hreord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext z'
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z'' _ ↦ ?_
    rw [Complex.exp_add, Complex.exp_add]
    linear_combination (Epos z z'' * Eneg z'' z' *
      Complex.exp (Complex.I * ↑γ * ↑(mixedSpinEnergy n d J z)) *
      Complex.exp (-Complex.I * ↑γ * ↑(mixedSpinEnergy n d J z')) *
      Complex.exp (Complex.I * ↑lam * ↑(mixedSpinEnergy n d J z'' / ↑n))) * hsqrt
  rw [hexp1]
  congr 1
  -- Reindex `z ↦ z + z''` and `z' ↦ z' + z''` for each fixed `z''`
  have hshift : ∀ z'' : SpinConfig n,
      (∑ z : SpinConfig n, ∑ z' : SpinConfig n,
        Complex.exp (Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J z : ℂ) +
          (-Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J z' : ℂ)) +
          Complex.I * (lam : ℂ) * ((mixedSpinEnergy n d J z'' / (n : ℝ) : ℝ) : ℂ)) *
        (Epos z z'' * Eneg z'' z')) =
      (∑ z : SpinConfig n, ∑ z' : SpinConfig n,
        Complex.exp (Complex.I * ∑ S : SpinSubset n d,
          (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S) *
            (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
        (Epos z 0 * Eneg 0 z')) := by
    intro z''
    let e : SpinConfig n ≃ SpinConfig n :=
      { toFun := fun w ↦ w + z''
        invFun := fun w ↦ w + z''
        left_inv := fun w ↦ Cslib.BitString.add_cancel_right w z''
        right_inv := fun w ↦ Cslib.BitString.add_cancel_right w z'' }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    change Complex.exp (Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J (z + z'') : ℂ) +
        (-Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J (z' + z'') : ℂ)) +
        Complex.I * (lam : ℂ) * ((mixedSpinEnergy n d J z'' / (n : ℝ) : ℝ) : ℂ)) *
      (Epos (z + z'') z'' * Eneg z'' (z' + z'')) = _
    have hEpos : Epos (z + z'') z'' = Epos z 0 := by
      dsimp only [Epos]
      rw [exp_I_mul_mixerHamiltonian_shift, Cslib.BitString.add_cancel_right]
    have hEneg : Eneg z'' (z' + z'') = Eneg 0 z' := by
      have hneg : (-Complex.I * (β : ℂ)) = Complex.I * ((-β : ℝ) : ℂ) := by push_cast; ring
      dsimp only [Eneg]
      rw [hneg, exp_I_mul_mixerHamiltonian_shift,
        show z'' + (z' + z'') = z' by
          rw [add_comm z' z'', Cslib.BitString.add_cancel_left],
        exp_I_mul_mixerHamiltonian_symm]
    rw [hEpos, hEneg]
    congr 2
    simp only [mixedSpinEnergy_eq_sum, spinProd_add, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Finset.sum_div,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  calc
    ∑ z'' : SpinConfig n, ∑ z : SpinConfig n, ∑ z' : SpinConfig n,
        Complex.exp (Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J z : ℂ) +
          (-Complex.I * (γ : ℂ) * (mixedSpinEnergy n d J z' : ℂ)) +
          Complex.I * (lam : ℂ) * ((mixedSpinEnergy n d J z'' / (n : ℝ) : ℝ) : ℂ)) *
        (Epos z z'' * Eneg z'' z')
      = ∑ z'' : SpinConfig n, ∑ z : SpinConfig n, ∑ z' : SpinConfig n,
          Complex.exp (Complex.I * ∑ S : SpinSubset n d,
            (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S) *
              (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
          (Epos z 0 * Eneg 0 z') := Finset.sum_congr rfl fun z'' _ ↦ hshift z''
    _ = ∑ z : SpinConfig n, ∑ z' : SpinConfig n, ∑ z'' : SpinConfig n,
          Complex.exp (Complex.I * ∑ S : SpinSubset n d,
            (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * (spinProd S.1 z'' * J S) *
              (γ * (spinProd S.1 z - spinProd S.1 z') + lam / (n : ℝ)) : ℝ) : ℂ)) *
          (Epos z 0 * Eneg 0 z') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm

end Papers.arxiv_2102_12043
