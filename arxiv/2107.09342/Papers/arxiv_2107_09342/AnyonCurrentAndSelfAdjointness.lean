module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2107_09342.AnyonWavefunction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Anyon Probability Current Conservation and Self-Adjointness of Lorentz Generators

This module formalizes the two verification sections for the relativistic Jackiw-Nair anyon
wavefunction:

1. Explicit matrix elements of the discrete-series `so(2,1)` Lorentz generators `K^a`, their
   finite-support Hermiticity on sequence space, and the six exact infinite-series expectation
   identities establishing `⟨f, K^a f⟩ = ⟨K^a f, f⟩ = P^a λ / m` for `a = 0, 1, 2`.
2. The conserved probability three-current `j^a` of the Jackiw-Nair anyon, its exact single-mode
   evaluations `j^0 = 1 - λ` and `j^i = (1 - λ) p^i / E`, the exact two-mode momentum-space
   divergence cancellation, and spacetime current conservation `∂_t j^0 + ∂_x j^x + ∂_y j^y = 0`
   (equivalently `∂^0 j^0 - ∂^x j^x - ∂^y j^y = 0` in Minkowski metric `diag(1, -1, -1)`) for
   arbitrary finite superpositions of free anyon plane waves.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real

private theorem star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private theorem star_I_eq : star (I : ℂ) = -I := by
  rw [Complex.star_def, Complex.conj_I]

private theorem star_mul_self_eq_normSq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private theorem norm_add_sq_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]) (norm_add_le x y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem norm_sub_sq_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le x (-y)

private theorem sesqui_sum {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    star (∑ j : ι, f j) * (∑ k : ι, g k) = ∑ j : ι, ∑ k : ι, star (f j) * g k := by
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum ..

/-! ## Part A: Matrix Elements and Self-Adjointness of Lorentz Generators `K^a` -/

/-- Matrix element `K^0_{n, n'} = (λ + n) δ_{n, n'}` of the Cartan generator `K^0`. -/
def kZeroMat (lam : ℝ) (n n' : ℕ) : ℂ :=
  if n = n' then ((lam + n : ℝ) : ℂ) else 0

/-- Unapplied definitional equality for `kZeroMat`. -/
theorem kZeroMat_def :
    kZeroMat = fun (lam : ℝ) (n n' : ℕ) ↦ if n = n' then ((lam + n : ℝ) : ℂ) else 0 := by
  funext lam n n'; rw [kZeroMat]

/-- Evaluation formula for `kZeroMat`. -/
@[simp]
theorem kZeroMat_apply (lam : ℝ) (n n' : ℕ) :
    kZeroMat lam n n' = if n = n' then ((lam + n : ℝ) : ℂ) else 0 := by
  rw [kZeroMat]

/-- Matrix element `K^+_{n, n'} = √((2λ + n')(n' + 1)) δ_{n, n'+1}` of the raising generator
`K^+`. -/
def kPlusMat (lam : ℝ) (n n' : ℕ) : ℂ :=
  if n = n' + 1 then (√((2 * lam + n') * (n' + 1)) : ℂ) else 0

/-- Unapplied definitional equality for `kPlusMat`. -/
theorem kPlusMat_def :
    kPlusMat = fun (lam : ℝ) (n n' : ℕ) ↦
      if n = n' + 1 then (√((2 * lam + n') * (n' + 1)) : ℂ) else 0 := by
  funext lam n n'; rw [kPlusMat]

/-- Evaluation formula for `kPlusMat`. -/
@[simp]
theorem kPlusMat_apply (lam : ℝ) (n n' : ℕ) :
    kPlusMat lam n n' = if n = n' + 1 then (√((2 * lam + n') * (n' + 1)) : ℂ) else 0 := by
  rw [kPlusMat]

/-- Matrix element `K^-_{n, n'} = √((2λ + n)(n + 1)) δ_{n+1, n'}` of the lowering generator
`K^-`. -/
def kMinusMat (lam : ℝ) (n n' : ℕ) : ℂ :=
  if n + 1 = n' then (√((2 * lam + n) * (n + 1)) : ℂ) else 0

/-- Unapplied definitional equality for `kMinusMat`. -/
theorem kMinusMat_def :
    kMinusMat = fun (lam : ℝ) (n n' : ℕ) ↦
      if n + 1 = n' then (√((2 * lam + n) * (n + 1)) : ℂ) else 0 := by
  funext lam n n'; rw [kMinusMat]

/-- Evaluation formula for `kMinusMat`. -/
@[simp]
theorem kMinusMat_apply (lam : ℝ) (n n' : ℕ) :
    kMinusMat lam n n' = if n + 1 = n' then (√((2 * lam + n) * (n + 1)) : ℂ) else 0 := by
  rw [kMinusMat]

/-- Matrix element `K^x_{n, n'} = (K^+_{n, n'} + K^-_{n, n'}) / 2` of the generator `K^1`. -/
def kOneMat (lam : ℝ) (n n' : ℕ) : ℂ :=
  (1 / 2 : ℂ) * (kPlusMat lam n n' + kMinusMat lam n n')

/-- Unapplied definitional equality for `kOneMat`. -/
theorem kOneMat_def :
    kOneMat = fun (lam : ℝ) (n n' : ℕ) ↦ (1 / 2 : ℂ) * (kPlusMat lam n n' +
      kMinusMat lam n n') := by
  funext lam n n'; rw [kOneMat]

/-- Evaluation formula for `kOneMat`. -/
@[simp]
theorem kOneMat_apply (lam : ℝ) (n n' : ℕ) :
    kOneMat lam n n' = (1 / 2 : ℂ) * (kPlusMat lam n n' + kMinusMat lam n n') := by
  rw [kOneMat]

/-- Matrix element `K^y_{n, n'} = i (K^+_{n, n'} - K^-_{n, n'}) / 2` of the generator `K^2`. -/
def kTwoMat (lam : ℝ) (n n' : ℕ) : ℂ :=
  (I / 2 : ℂ) * (kPlusMat lam n n' - kMinusMat lam n n')

/-- Unapplied definitional equality for `kTwoMat`. -/
theorem kTwoMat_def :
    kTwoMat = fun (lam : ℝ) (n n' : ℕ) ↦ (I / 2 : ℂ) * (kPlusMat lam n n' -
      kMinusMat lam n n') := by
  funext lam n n'; rw [kTwoMat]

/-- Evaluation formula for `kTwoMat`. -/
@[simp]
theorem kTwoMat_apply (lam : ℝ) (n n' : ℕ) :
    kTwoMat lam n n' = (I / 2 : ℂ) * (kPlusMat lam n n' - kMinusMat lam n n') := by
  rw [kTwoMat]

/-- Finite-sum matrix representation of `kZeroOp`. -/
theorem kZeroOp_eq_sum_kZeroMat (lam : ℝ) (c : ℕ → ℂ) {n N : ℕ} (hn : n < N) :
    kZeroOp lam c n = ∑ n' ∈ Finset.range N, kZeroMat lam n n' * c n' := by
  simp only [kZeroOp_apply, kZeroMat_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_range, hn, ↓reduceIte]

/-- Finite-sum matrix representation of `kPlusOp`. -/
theorem kPlusOp_eq_sum_kPlusMat (lam : ℝ) (c : ℕ → ℂ) {n N : ℕ} (hn : n ≤ N) :
    kPlusOp lam c n = ∑ n' ∈ Finset.range N, kPlusMat lam n n' * c n' := by
  cases n with
  | zero =>
    simp only [kPlusOp_apply_zero, kPlusMat_apply]
    exact (Finset.sum_eq_zero fun n' _ ↦ by simp).symm
  | succ k =>
    have hk : k < N := Nat.lt_of_succ_le hn
    simp only [kPlusOp_apply_succ, kPlusMat_apply, Nat.succ_inj, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]

/-- Finite-sum matrix representation of `kMinusOp`. -/
theorem kMinusOp_eq_sum_kMinusMat (lam : ℝ) (c : ℕ → ℂ) {n N : ℕ} (hn : n + 1 < N) :
    kMinusOp lam c n = ∑ n' ∈ Finset.range N, kMinusMat lam n n' * c n' := by
  simp only [kMinusOp_apply, kMinusMat_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_range, hn, ↓reduceIte]

/-- Finite-sum matrix representation of `kOneOp`. -/
theorem kOneOp_eq_sum_kOneMat (lam : ℝ) (c : ℕ → ℂ) {n N : ℕ} (hn : n + 1 < N) :
    kOneOp lam c n = ∑ n' ∈ Finset.range N, kOneMat lam n n' * c n' := by
  rw [kOneOp_apply, kPlusOp_eq_sum_kPlusMat lam c (by omega : n ≤ N),
    kMinusOp_eq_sum_kMinusMat lam c hn]
  simp only [kOneMat_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n' _ ↦ by ring

/-- Finite-sum matrix representation of `kTwoOp`. -/
theorem kTwoOp_eq_sum_kTwoMat (lam : ℝ) (c : ℕ → ℂ) {n N : ℕ} (hn : n + 1 < N) :
    kTwoOp lam c n = ∑ n' ∈ Finset.range N, kTwoMat lam n n' * c n' := by
  rw [kTwoOp_apply, kPlusOp_eq_sum_kPlusMat lam c (by omega : n ≤ N),
    kMinusOp_eq_sum_kMinusMat lam c hn]
  simp only [kTwoMat_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n' _ ↦ by ring

/-- Sequence-space Hermiticity of `K^0` on finite truncations. -/
theorem sum_star_mul_kZeroOp_eq (lam : ℝ) (u v : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, star (u n) * kZeroOp lam v n =
      ∑ n ∈ Finset.range N, star (kZeroOp lam u n) * v n := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [kZeroOp_apply, star_mul', star_ofReal_eq]; ring

/-- Sequence-space adjoint relation `⟨u, K^+ v⟩ = ⟨K^- u, v⟩` for finitely supported `u`. -/
theorem sum_star_mul_kPlusOp_eq_kMinusOp (lam : ℝ) (u v : ℕ → ℂ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = 0) :
    ∑ n ∈ Finset.range N, star (u n) * kPlusOp lam v n =
      ∑ n ∈ Finset.range N, star (kMinusOp lam u n) * v n := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [kPlusOp_apply_zero, mul_zero, add_zero, kMinusOp_apply, hu (M + 1) le_rfl,
      star_zero, zero_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [kPlusOp_apply_succ, star_mul', star_ofReal_eq]; ring

/-- Sequence-space adjoint relation `⟨u, K^- v⟩ = ⟨K^+ u, v⟩` for finitely supported `v`. -/
theorem sum_star_mul_kMinusOp_eq_kPlusOp (lam : ℝ) (u v : ℕ → ℂ) {N : ℕ}
    (hv : ∀ n ≥ N, v n = 0) :
    ∑ n ∈ Finset.range N, star (u n) * kMinusOp lam v n =
      ∑ n ∈ Finset.range N, star (kPlusOp lam u n) * v n := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [kPlusOp_apply_zero, star_zero, zero_mul, add_zero, kMinusOp_apply,
      hv (M + 1) le_rfl, mul_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [kPlusOp_apply_succ, star_mul', star_ofReal_eq]; ring

/-- Sequence-space Hermiticity of `K^1` for finitely supported sequences `u` and `v`. -/
theorem sum_star_mul_kOneOp_eq (lam : ℝ) (u v : ℕ → ℂ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = 0) (hv : ∀ n ≥ N, v n = 0) :
    ∑ n ∈ Finset.range N, star (u n) * kOneOp lam v n =
      ∑ n ∈ Finset.range N, star (kOneOp lam u n) * v n := by
  have hp := sum_star_mul_kPlusOp_eq_kMinusOp lam u v hu
  have hm := sum_star_mul_kMinusOp_eq_kPlusOp lam u v hv
  have hL : ∑ n ∈ Finset.range N, star (u n) * kOneOp lam v n =
      (1 / 2 : ℂ) * ((∑ n ∈ Finset.range N, star (u n) * kPlusOp lam v n) +
        (∑ n ∈ Finset.range N, star (u n) * kMinusOp lam v n)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [kOneOp_apply]; ring
  have hR : ∑ n ∈ Finset.range N, star (kOneOp lam u n) * v n =
      (1 / 2 : ℂ) * ((∑ n ∈ Finset.range N, star (kPlusOp lam u n) * v n) +
        (∑ n ∈ Finset.range N, star (kMinusOp lam u n) * v n)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [kOneOp_apply, star_mul', star_add, star_div₀, star_one, star_ofNat]; ring
  rw [hL, hR, hp, hm, add_comm]

/-- Sequence-space Hermiticity of `K^2` for finitely supported sequences `u` and `v`. -/
theorem sum_star_mul_kTwoOp_eq (lam : ℝ) (u v : ℕ → ℂ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = 0) (hv : ∀ n ≥ N, v n = 0) :
    ∑ n ∈ Finset.range N, star (u n) * kTwoOp lam v n =
      ∑ n ∈ Finset.range N, star (kTwoOp lam u n) * v n := by
  have hp := sum_star_mul_kPlusOp_eq_kMinusOp lam u v hu
  have hm := sum_star_mul_kMinusOp_eq_kPlusOp lam u v hv
  have hL : ∑ n ∈ Finset.range N, star (u n) * kTwoOp lam v n =
      (I / 2 : ℂ) * ((∑ n ∈ Finset.range N, star (u n) * kPlusOp lam v n) -
        (∑ n ∈ Finset.range N, star (u n) * kMinusOp lam v n)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [kTwoOp_apply]; ring
  have hR : ∑ n ∈ Finset.range N, star (kTwoOp lam u n) * v n =
      (-I / 2 : ℂ) * ((∑ n ∈ Finset.range N, star (kPlusOp lam u n) * v n) -
        (∑ n ∈ Finset.range N, star (kMinusOp lam u n) * v n)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [kTwoOp_apply, star_mul', star_sub, star_div₀, star_I_eq, star_ofNat]; ring
  rw [hL, hR, hp, hm]; ring

private theorem spinOneVector_star_sum {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ∑ a : Fin 3, star (spinOneVector m px py a) * spinOneVector m px py a = 1 := by
  simp_rw [star_mul_self_eq_normSq]
  exact_mod_cast spinOneVector_normSq_sum hm px py

private theorem anyonWavefunction_inner_kVecOp_term {m : ℝ} (hm : 0 < m) (lam px py : ℝ)
    (b : Fin 3) (n : ℕ) :
    (∑ a : Fin 3, star (anyonWavefunction lam m px py n a) *
        kVecOp lam b (fun k ↦ anyonWavefunction lam m px py k a) n) =
      star (anyonScalarCoeff lam m px py n) * kVecOp lam b (anyonScalarCoeff lam m px py) n := by
  have hcol : ∀ a : Fin 3, (fun k ↦ anyonWavefunction lam m px py k a) =
      spinOneVector m px py a • anyonScalarCoeff lam m px py := fun a ↦ by
    funext k; rw [anyonWavefunction_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hsum :
      (∑ a : Fin 3, star (anyonWavefunction lam m px py n a) *
          kVecOp lam b (fun k ↦ anyonWavefunction lam m px py k a) n) =
        (∑ a : Fin 3, star (spinOneVector m px py a) * spinOneVector m px py a) *
          (star (anyonScalarCoeff lam m px py n) *
            kVecOp lam b (anyonScalarCoeff lam m px py) n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hcol a, map_smul, Pi.smul_apply, smul_eq_mul, anyonWavefunction_apply, star_mul']; ring
  rw [hsum, spinOneVector_star_sum hm, one_mul]

private theorem hasSum_anyonScalarCoeff_inner_kZeroOp {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        kZeroOp lam (anyonScalarCoeff lam m px py) n)
      ((energy2D m px py * lam / m : ℝ) : ℂ) := by
  have hR := ((hasSum_anyonScalarCoeff_normSq hlam hm px py).mul_left lam).add
    (hasSum_nat_mul_anyonScalarCoeff_normSq hlam hm px py)
  have hval : lam * 1 + lam * (energy2D m px py - m) / m = energy2D m px py * lam / m := by
    field_simp [hm.ne']; ring
  rw [hval] at hR
  have hC := Complex.ofRealCLM.hasSum hR
  have hfun : (fun n : ℕ ↦ ((lam * ‖anyonScalarCoeff lam m px py n‖ ^ 2 +
        (n : ℝ) * ‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℝ) : ℂ)) =
      fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        kZeroOp lam (anyonScalarCoeff lam m px py) n := by
    funext n
    rw [kZeroOp_apply]
    have hsq := star_mul_self_eq_normSq (anyonScalarCoeff lam m px py n)
    calc
      ((lam * ‖anyonScalarCoeff lam m px py n‖ ^ 2 +
          (n : ℝ) * ‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℝ) : ℂ)
          = ((lam + n : ℝ) : ℂ) * ((‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
      _ = star (anyonScalarCoeff lam m px py n) *
            (((lam + n : ℝ) : ℂ) * anyonScalarCoeff lam m px py n) := by rw [← hsq]; ring
  simpa only [Complex.ofRealCLM_apply, hfun] using hC

private theorem hasSum_anyonScalarCoeff_inner_kMinusOp {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        kMinusOp lam (anyonScalarCoeff lam m px py) n)
      (((px : ℂ) + I * (py : ℂ)) * ((lam / m : ℝ) : ℂ)) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hfn : (fun n : ℕ ↦ star (anyonScalarCoeff 0 m px py n) *
        kMinusOp 0 (anyonScalarCoeff 0 m px py) n) = 0 := by
      funext n
      simp only [kMinusOp_apply, anyonScalarCoeff_of_nonpos le_rfl, Nat.succ_ne_zero, ↓reduceIte,
        mul_zero, Pi.zero_apply]
    rw [hfn, zero_div, Complex.ofReal_zero, mul_zero]
    exact hasSum_zero
  · have hR := ((hasSum_anyonScalarCoeff_normSq hlam hm px py).mul_left (2 * lam)).add
      (hasSum_nat_mul_anyonScalarCoeff_normSq hlam hm px py)
    have hvalR : 2 * lam * 1 + lam * (energy2D m px py - m) / m =
        lam * (energy2D m px py + m) / m := by
      field_simp [hm.ne']; ring
    rw [hvalR] at hR
    set Z : ℂ := ((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)
    have hC := (Complex.ofRealCLM.hasSum hR).mul_left Z
    have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
      exact_mod_cast (energy2D_add_pos hm px py).ne'
    have hvalC : Z * ((lam * (energy2D m px py + m) / m : ℝ) : ℂ) =
        ((px : ℂ) + I * (py : ℂ)) * ((lam / m : ℝ) : ℂ) := by
      dsimp [Z]; push_cast; field_simp [hEadd, hm.ne']
    have hfun : (fun n : ℕ ↦ Z * ((2 * lam * ‖anyonScalarCoeff lam m px py n‖ ^ 2 +
          (n : ℝ) * ‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℝ) : ℂ)) =
        fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
          kMinusOp lam (anyonScalarCoeff lam m px py) n := by
      funext n
      rw [kMinusOp_apply, sqrt_mul_anyonScalarCoeff_succ_eq hlam_pos m px py n]
      have hsq := star_mul_self_eq_normSq (anyonScalarCoeff lam m px py n)
      calc
        Z * ((2 * lam * ‖anyonScalarCoeff lam m px py n‖ ^ 2 +
            (n : ℝ) * ‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℝ) : ℂ)
            = Z * ((2 * lam + n : ℝ) : ℂ) *
                ((‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = star (anyonScalarCoeff lam m px py n) *
              (((2 * lam + n : ℝ) : ℂ) * Z * anyonScalarCoeff lam m px py n) := by
              rw [← hsq]; ring
    simpa only [Complex.ofRealCLM_apply, hfun, hvalC] using hC

private theorem hasSum_anyonScalarCoeff_inner_kPlusOp {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        kPlusOp lam (anyonScalarCoeff lam m px py) n)
      (((px : ℂ) - I * (py : ℂ)) * ((lam / m : ℝ) : ℂ)) := by
  have hstar := Complex.conjCLE.toContinuousLinearMap.hasSum
    (hasSum_anyonScalarCoeff_inner_kMinusOp hlam hm px py)
  have hval : (Complex.conjCLE.toContinuousLinearMap)
      (((px : ℂ) + I * (py : ℂ)) * ((lam / m : ℝ) : ℂ)) =
      ((px : ℂ) - I * (py : ℂ)) * ((lam / m : ℝ) : ℂ) := by
    change star (((px : ℂ) + I * (py : ℂ)) * ((lam / m : ℝ) : ℂ)) = _
    simp only [star_mul', star_add, star_ofReal_eq, star_I_eq]; ring
  have hfun : (fun k : ℕ ↦ (Complex.conjCLE.toContinuousLinearMap)
        (star (anyonScalarCoeff lam m px py k) *
          kMinusOp lam (anyonScalarCoeff lam m px py) k)) =
      fun k : ℕ ↦ star (anyonScalarCoeff lam m px py (k + 1)) *
        kPlusOp lam (anyonScalarCoeff lam m px py) (k + 1) := by
    funext k
    change star (star (anyonScalarCoeff lam m px py k) *
      kMinusOp lam (anyonScalarCoeff lam m px py) k) = _
    simp only [kMinusOp_apply, kPlusOp_apply_succ, star_mul', star_star, star_ofReal_eq]; ring
  rw [hfun, hval] at hstar
  simpa using (hasSum_nat_add_iff (f := fun n : ℕ ↦
    star (anyonScalarCoeff lam m px py n) *
      kPlusOp lam (anyonScalarCoeff lam m px py) n) 1).mp hstar

private theorem hasSum_anyonScalarCoeff_inner_kOneOp {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        kOneOp lam (anyonScalarCoeff lam m px py) n)
      ((px * lam / m : ℝ) : ℂ) := by
  have hcomb := ((hasSum_anyonScalarCoeff_inner_kPlusOp hlam hm px py).add
    (hasSum_anyonScalarCoeff_inner_kMinusOp hlam hm px py)).mul_left (1 / 2 : ℂ)
  have hfun : (fun n : ℕ ↦ (1 / 2 : ℂ) *
        (star (anyonScalarCoeff lam m px py n) * kPlusOp lam (anyonScalarCoeff lam m px py) n +
          star (anyonScalarCoeff lam m px py n) * kMinusOp lam (anyonScalarCoeff lam m px py) n)) =
      fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        kOneOp lam (anyonScalarCoeff lam m px py) n := by
    funext n; rw [kOneOp_apply]; ring
  have hval : (1 / 2 : ℂ) * (((px : ℂ) - I * (py : ℂ)) * ((lam / m : ℝ) : ℂ) +
        ((px : ℂ) + I * (py : ℂ)) * ((lam / m : ℝ) : ℂ)) = ((px * lam / m : ℝ) : ℂ) := by
    push_cast; ring
  rwa [hfun, hval] at hcomb

private theorem hasSum_anyonScalarCoeff_inner_kTwoOp {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        kTwoOp lam (anyonScalarCoeff lam m px py) n)
      ((py * lam / m : ℝ) : ℂ) := by
  have hcomb := ((hasSum_anyonScalarCoeff_inner_kPlusOp hlam hm px py).sub
    (hasSum_anyonScalarCoeff_inner_kMinusOp hlam hm px py)).mul_left (I / 2 : ℂ)
  have hfun : (fun n : ℕ ↦ (I / 2 : ℂ) *
        (star (anyonScalarCoeff lam m px py n) * kPlusOp lam (anyonScalarCoeff lam m px py) n -
          star (anyonScalarCoeff lam m px py n) * kMinusOp lam (anyonScalarCoeff lam m px py) n)) =
      fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        kTwoOp lam (anyonScalarCoeff lam m px py) n := by
    funext n; rw [kTwoOp_apply]; ring
  have hval : (I / 2 : ℂ) * (((px : ℂ) - I * (py : ℂ)) * ((lam / m : ℝ) : ℂ) -
        ((px : ℂ) + I * (py : ℂ)) * ((lam / m : ℝ) : ℂ)) = ((py * lam / m : ℝ) : ℂ) := by
    push_cast; linear_combination -((py : ℂ) * ((lam : ℂ) / (m : ℂ))) * Complex.I_sq
  rwa [hfun, hval] at hcomb

/-- Exact expectation series `⟨f, K^0 f⟩ = E λ / m` for the Jackiw-Nair anyon wavefunction. -/
theorem hasSum_anyonWavefunction_inner_kZeroOp {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ ∑ a : Fin 3, star (anyonWavefunction lam m px py n a) *
        kZeroOp lam (fun k ↦ anyonWavefunction lam m px py k a) n)
      ((energy2D m px py * lam / m : ℝ) : ℂ) := by
  refine (hasSum_anyonScalarCoeff_inner_kZeroOp hlam hm px py).congr_fun fun n ↦ ?_
  simpa only [kVecOp_zero] using anyonWavefunction_inner_kVecOp_term hm lam px py 0 n

/-- Exact expectation series `⟨f, K^1 f⟩ = p_x λ / m` for the Jackiw-Nair anyon wavefunction. -/
theorem hasSum_anyonWavefunction_inner_kOneOp {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ ∑ a : Fin 3, star (anyonWavefunction lam m px py n a) *
        kOneOp lam (fun k ↦ anyonWavefunction lam m px py k a) n)
      ((px * lam / m : ℝ) : ℂ) := by
  refine (hasSum_anyonScalarCoeff_inner_kOneOp hlam hm px py).congr_fun fun n ↦ ?_
  simpa only [kVecOp_one] using anyonWavefunction_inner_kVecOp_term hm lam px py 1 n

/-- Exact expectation series `⟨f, K^2 f⟩ = p_y λ / m` for the Jackiw-Nair anyon wavefunction. -/
theorem hasSum_anyonWavefunction_inner_kTwoOp {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ ∑ a : Fin 3, star (anyonWavefunction lam m px py n a) *
        kTwoOp lam (fun k ↦ anyonWavefunction lam m px py k a) n)
      ((py * lam / m : ℝ) : ℂ) := by
  refine (hasSum_anyonScalarCoeff_inner_kTwoOp hlam hm px py).congr_fun fun n ↦ ?_
  simpa only [kVecOp_two] using anyonWavefunction_inner_kVecOp_term hm lam px py 2 n

private theorem hasSum_kOp_anyonWavefunction_inner_of_real {lam m : ℝ} (px py : ℝ)
    (op : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) (r : ℝ)
    (h : HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
        star (anyonWavefunction lam m px py n a) *
          op (fun k ↦ anyonWavefunction lam m px py k a) n) (r : ℂ)) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
        star (op (fun k ↦ anyonWavefunction lam m px py k a) n) *
          anyonWavefunction lam m px py n a) (r : ℂ) := by
  have hstar := Complex.conjCLE.toContinuousLinearMap.hasSum h
  have hfun : (fun n : ℕ ↦ (Complex.conjCLE.toContinuousLinearMap) (∑ a : Fin 3,
        star (anyonWavefunction lam m px py n a) *
          op (fun k ↦ anyonWavefunction lam m px py k a) n)) =
      fun n : ℕ ↦ ∑ a : Fin 3,
        star (op (fun k ↦ anyonWavefunction lam m px py k a) n) *
          anyonWavefunction lam m px py n a := by
    funext n
    change star (∑ a : Fin 3, _) = _
    simp only [star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hval : (Complex.conjCLE.toContinuousLinearMap) (r : ℂ) = (r : ℂ) := star_ofReal_eq r
  rwa [hfun, hval] at hstar

/-- Exact adjoint expectation series `⟨K^0 f, f⟩ = E λ / m` for the Jackiw-Nair anyon
wavefunction. -/
theorem hasSum_kZeroOp_anyonWavefunction_inner {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ ∑ a : Fin 3,
        star (kZeroOp lam (fun k ↦ anyonWavefunction lam m px py k a) n) *
          anyonWavefunction lam m px py n a)
      ((energy2D m px py * lam / m : ℝ) : ℂ) :=
  hasSum_kOp_anyonWavefunction_inner_of_real px py (kZeroOp lam) _
    (hasSum_anyonWavefunction_inner_kZeroOp hlam hm px py)

/-- Exact adjoint expectation series `⟨K^1 f, f⟩ = p_x λ / m` for the Jackiw-Nair anyon
wavefunction. -/
theorem hasSum_kOneOp_anyonWavefunction_inner {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ ∑ a : Fin 3,
        star (kOneOp lam (fun k ↦ anyonWavefunction lam m px py k a) n) *
          anyonWavefunction lam m px py n a)
      ((px * lam / m : ℝ) : ℂ) :=
  hasSum_kOp_anyonWavefunction_inner_of_real px py (kOneOp lam) _
    (hasSum_anyonWavefunction_inner_kOneOp hlam hm px py)

/-- Exact adjoint expectation series `⟨K^2 f, f⟩ = p_y λ / m` for the Jackiw-Nair anyon
wavefunction. -/
theorem hasSum_kTwoOp_anyonWavefunction_inner {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum
      (fun n : ℕ ↦ ∑ a : Fin 3,
        star (kTwoOp lam (fun k ↦ anyonWavefunction lam m px py k a) n) *
          anyonWavefunction lam m px py n a)
      ((py * lam / m : ℝ) : ℂ) :=
  hasSum_kOp_anyonWavefunction_inner_of_real px py (kTwoOp lam) _
    (hasSum_anyonWavefunction_inner_kTwoOp hlam hm px py)

/-- Self-adjointness identity `⟨f, K^b f⟩ = ⟨K^b f, f⟩` on `anyonWavefunction` for all
`b : Fin 3`. -/
theorem anyonWavefunction_kVecOp_selfAdjoint {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (b : Fin 3) :
    (∑' n : ℕ, ∑ a : Fin 3,
        star (anyonWavefunction lam m px py n a) *
          kVecOp lam b (fun k ↦ anyonWavefunction lam m px py k a) n) =
      ∑' n : ℕ, ∑ a : Fin 3,
        star (kVecOp lam b (fun k ↦ anyonWavefunction lam m px py k a) n) *
          anyonWavefunction lam m px py n a := by
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, kVecOp_zero]
    rw [(hasSum_anyonWavefunction_inner_kZeroOp hlam hm px py).tsum_eq,
      (hasSum_kZeroOp_anyonWavefunction_inner hlam hm px py).tsum_eq]
  · simp only [Fin.mk_one, Fin.isValue, kVecOp_one]
    rw [(hasSum_anyonWavefunction_inner_kOneOp hlam hm px py).tsum_eq,
      (hasSum_kOneOp_anyonWavefunction_inner hlam hm px py).tsum_eq]
  · simp only [Fin.reduceFinMk, kVecOp_two]
    rw [(hasSum_anyonWavefunction_inner_kTwoOp hlam hm px py).tsum_eq,
      (hasSum_kTwoOp_anyonWavefunction_inner hlam hm px py).tsum_eq]

/-! ## Part B: Anyon Probability Current and Spacetime Conservation -/

/-- Zeroth component (probability density) `j^0` of the Jackiw-Nair anyon sesquilinear current. -/
def anyonCurrentZero (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) : ℂ :=
  ∑' n : ℕ,
    (star (ψ₁ n 0) * ψ₂ n 0 + star (ψ₁ n 1) * ψ₂ n 1 + star (ψ₁ n 2) * ψ₂ n 2 -
      I * (star (ψ₁ n 2) * kZeroOp lam (fun k ↦ ψ₂ k 1) n -
        star (ψ₁ n 1) * kZeroOp lam (fun k ↦ ψ₂ k 2) n))

/-- Unapplied definitional equality for `anyonCurrentZero`. -/
theorem anyonCurrentZero_def :
    anyonCurrentZero = fun lam ψ₁ ψ₂ ↦
      ∑' n : ℕ,
        (star (ψ₁ n 0) * ψ₂ n 0 + star (ψ₁ n 1) * ψ₂ n 1 + star (ψ₁ n 2) * ψ₂ n 2 -
          I * (star (ψ₁ n 2) * kZeroOp lam (fun k ↦ ψ₂ k 1) n -
            star (ψ₁ n 1) * kZeroOp lam (fun k ↦ ψ₂ k 2) n)) := by
  funext lam ψ₁ ψ₂; rw [anyonCurrentZero]

/-- Evaluation formula for `anyonCurrentZero`. -/
@[simp]
theorem anyonCurrentZero_apply (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) :
    anyonCurrentZero lam ψ₁ ψ₂ =
      ∑' n : ℕ,
        (star (ψ₁ n 0) * ψ₂ n 0 + star (ψ₁ n 1) * ψ₂ n 1 + star (ψ₁ n 2) * ψ₂ n 2 -
          I * (star (ψ₁ n 2) * kZeroOp lam (fun k ↦ ψ₂ k 1) n -
            star (ψ₁ n 1) * kZeroOp lam (fun k ↦ ψ₂ k 2) n)) := by
  rw [anyonCurrentZero]

/-- First spatial component `j^x` of the Jackiw-Nair anyon sesquilinear current. -/
def anyonCurrentOne (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) : ℂ :=
  ∑' n : ℕ,
    (star (ψ₁ n 0) * ψ₂ n 1 + star (ψ₁ n 1) * ψ₂ n 0 -
      I * (star (ψ₁ n 2) * kOneOp lam (fun k ↦ ψ₂ k 1) n -
        star (ψ₁ n 1) * kOneOp lam (fun k ↦ ψ₂ k 2) n))

/-- Unapplied definitional equality for `anyonCurrentOne`. -/
theorem anyonCurrentOne_def :
    anyonCurrentOne = fun lam ψ₁ ψ₂ ↦
      ∑' n : ℕ,
        (star (ψ₁ n 0) * ψ₂ n 1 + star (ψ₁ n 1) * ψ₂ n 0 -
          I * (star (ψ₁ n 2) * kOneOp lam (fun k ↦ ψ₂ k 1) n -
            star (ψ₁ n 1) * kOneOp lam (fun k ↦ ψ₂ k 2) n)) := by
  funext lam ψ₁ ψ₂; rw [anyonCurrentOne]

/-- Evaluation formula for `anyonCurrentOne`. -/
@[simp]
theorem anyonCurrentOne_apply (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) :
    anyonCurrentOne lam ψ₁ ψ₂ =
      ∑' n : ℕ,
        (star (ψ₁ n 0) * ψ₂ n 1 + star (ψ₁ n 1) * ψ₂ n 0 -
          I * (star (ψ₁ n 2) * kOneOp lam (fun k ↦ ψ₂ k 1) n -
            star (ψ₁ n 1) * kOneOp lam (fun k ↦ ψ₂ k 2) n)) := by
  rw [anyonCurrentOne]

/-- Second spatial component `j^y` of the Jackiw-Nair anyon sesquilinear current. -/
def anyonCurrentTwo (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) : ℂ :=
  ∑' n : ℕ,
    (star (ψ₁ n 0) * ψ₂ n 2 + star (ψ₁ n 2) * ψ₂ n 0 -
      I * (star (ψ₁ n 2) * kTwoOp lam (fun k ↦ ψ₂ k 1) n -
        star (ψ₁ n 1) * kTwoOp lam (fun k ↦ ψ₂ k 2) n))

/-- Unapplied definitional equality for `anyonCurrentTwo`. -/
theorem anyonCurrentTwo_def :
    anyonCurrentTwo = fun lam ψ₁ ψ₂ ↦
      ∑' n : ℕ,
        (star (ψ₁ n 0) * ψ₂ n 2 + star (ψ₁ n 2) * ψ₂ n 0 -
          I * (star (ψ₁ n 2) * kTwoOp lam (fun k ↦ ψ₂ k 1) n -
            star (ψ₁ n 1) * kTwoOp lam (fun k ↦ ψ₂ k 2) n)) := by
  funext lam ψ₁ ψ₂; rw [anyonCurrentTwo]

/-- Evaluation formula for `anyonCurrentTwo`. -/
@[simp]
theorem anyonCurrentTwo_apply (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) :
    anyonCurrentTwo lam ψ₁ ψ₂ =
      ∑' n : ℕ,
        (star (ψ₁ n 0) * ψ₂ n 2 + star (ψ₁ n 2) * ψ₂ n 0 -
          I * (star (ψ₁ n 2) * kTwoOp lam (fun k ↦ ψ₂ k 1) n -
            star (ψ₁ n 1) * kTwoOp lam (fun k ↦ ψ₂ k 2) n)) := by
  rw [anyonCurrentTwo]

/-- Three-vector probability current `j^a = (j^0, j^x, j^y)` of the Jackiw-Nair anyon. -/
def anyonCurrent (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) (a : Fin 3) : ℂ :=
  match a with
  | 0 => anyonCurrentZero lam ψ₁ ψ₂
  | 1 => anyonCurrentOne lam ψ₁ ψ₂
  | 2 => anyonCurrentTwo lam ψ₁ ψ₂

/-- Zeroth component of `anyonCurrent`. -/
@[simp]
theorem anyonCurrent_zero (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) :
    anyonCurrent lam ψ₁ ψ₂ 0 = anyonCurrentZero lam ψ₁ ψ₂ := by
  rw [anyonCurrent]

/-- First spatial component of `anyonCurrent`. -/
@[simp]
theorem anyonCurrent_one (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) :
    anyonCurrent lam ψ₁ ψ₂ 1 = anyonCurrentOne lam ψ₁ ψ₂ := by
  rw [anyonCurrent]

/-- Second spatial component of `anyonCurrent`. -/
@[simp]
theorem anyonCurrent_two (lam : ℝ) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) :
    anyonCurrent lam ψ₁ ψ₂ 2 = anyonCurrentTwo lam ψ₁ ψ₂ := by
  rw [anyonCurrent]

/-- Unapplied definitional equality for `anyonCurrent`. -/
theorem anyonCurrent_def :
    anyonCurrent = fun lam ψ₁ ψ₂ a ↦
      match a with
      | 0 => anyonCurrentZero lam ψ₁ ψ₂
      | 1 => anyonCurrentOne lam ψ₁ ψ₂
      | 2 => anyonCurrentTwo lam ψ₁ ψ₂ := by
  funext lam ψ₁ ψ₂ a
  fin_cases a
  · exact anyonCurrent_zero lam ψ₁ ψ₂
  · exact anyonCurrent_one lam ψ₁ ψ₂
  · exact anyonCurrent_two lam ψ₁ ψ₂

private def spinOneCurr (a : Fin 3) (u v : Fin 3 → ℂ) : ℂ :=
  match a with
  | 0 => star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2
  | 1 => star (u 0) * v 1 + star (u 1) * v 0
  | 2 => star (u 0) * v 2 + star (u 2) * v 0

private def anyonCurrTerm (lam : ℝ) (a : Fin 3) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) (n : ℕ) : ℂ :=
  spinOneCurr a (ψ₁ n) (ψ₂ n) -
    I * (star (ψ₁ n 2) * kVecOp lam a (fun k ↦ ψ₂ k 1) n -
      star (ψ₁ n 1) * kVecOp lam a (fun k ↦ ψ₂ k 2) n)

private theorem anyonCurrent_eq_tsum_currTerm (lam : ℝ) (a : Fin 3) (ψ₁ ψ₂ : ℕ → Fin 3 → ℂ) :
    anyonCurrent lam ψ₁ ψ₂ a = ∑' n : ℕ, anyonCurrTerm lam a ψ₁ ψ₂ n := by
  fin_cases a <;> simp [anyonCurrTerm, spinOneCurr]

private theorem spinOneVector_singleMode_bilinears {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    (spinOneCurr 0 (spinOneVector m px py) (spinOneVector m px py) = 1) ∧
    (-I * (star (spinOneVector m px py 2) * spinOneVector m px py 1 -
      star (spinOneVector m px py 1) * spinOneVector m px py 2) =
      -((m / energy2D m px py : ℝ) : ℂ)) ∧
    (spinOneCurr 1 (spinOneVector m px py) (spinOneVector m px py) =
      ((px / energy2D m px py : ℝ) : ℂ)) ∧
    (spinOneCurr 2 (spinOneVector m px py) (spinOneVector m px py) =
      ((py / energy2D m px py : ℝ) : ℂ)) := by
  have h0 : spinOneCurr 0 (spinOneVector m px py) (spinOneVector m px py) = 1 := by
    simpa only [spinOneCurr, Fin.sum_univ_three] using spinOneVector_star_sum hm px py
  have hE0 : energy2D m px py ≠ 0 := (energy2D_pos hm px py).ne'
  have hEadd : energy2D m px py + m ≠ 0 := (energy2D_add_pos hm px py).ne'
  have hsq : px ^ 2 + py ^ 2 = energy2D m px py ^ 2 - m ^ 2 := by linarith [energy2D_sq m px py]
  have hE0C : (energy2D m px py : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE0
  have hEaddC : (energy2D m px py : ℂ) + m ≠ 0 := by exact_mod_cast hEadd
  have hrt2 : (√2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
  have hrt2_sq : (√2 : ℂ) ^ 2 = 2 := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [spinOneVector_apply_one hm, spinOneVector_apply_two hm]
    simp only [star_div₀, star_add, star_mul', star_ofReal_eq, star_I_eq]
    push_cast; field_simp [hE0C, hEaddC, hrt2]; rw [hrt2_sq]
    apply Complex.ext <;> simp [pow_two] <;> nlinarith [hsq]
  · rw [spinOneCurr, spinOneVector_apply_zero hm, spinOneVector_apply_one hm]
    simp only [star_div₀, star_add, star_mul', star_ofReal_eq, star_I_eq]
    push_cast; field_simp [hE0C, hEaddC, hrt2]; rw [hrt2_sq]
    apply Complex.ext
    · simp; linear_combination 2 * px * hsq
    · simp; ring
  · rw [spinOneCurr, spinOneVector_apply_zero hm, spinOneVector_apply_two hm]
    simp only [star_div₀, star_add, star_mul', star_ofReal_eq, star_I_eq]
    push_cast; field_simp [hE0C, hEaddC, hrt2]; rw [hrt2_sq]
    apply Complex.ext
    · simp; linear_combination 2 * py * hsq
    · simp; ring

private theorem summable_star_mul_of_normSq {u v : ℕ → ℂ}
    (hu : Summable fun n ↦ ‖u n‖ ^ 2) (hv : Summable fun n ↦ ‖v n‖ ^ 2) :
    Summable fun n ↦ star (u n) * v n := by
  refine Summable.of_norm_bounded (g := fun n ↦ (‖u n‖ ^ 2 + ‖v n‖ ^ 2) / 2)
    ((hu.add hv).div_const 2) fun n ↦ ?_
  rw [norm_mul, norm_star]; nlinarith [sq_nonneg (‖u n‖ - ‖v n‖)]

private theorem summable_kZeroOp_anyonScalarCoeff_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    Summable fun n : ℕ ↦ ‖kZeroOp lam (anyonScalarCoeff lam m px py) n‖ ^ 2 := by
  have hsum := (((hasSum_anyonScalarCoeff_normSq hlam hm px py).summable.mul_left (lam ^ 2)).add
    ((hasSum_nat_mul_anyonScalarCoeff_normSq hlam hm px py).summable.mul_left (2 * lam))).add
    (hasSum_nat_sq_mul_anyonScalarCoeff_normSq hlam hm px py).summable
  refine hsum.congr fun n ↦ ?_
  rw [kZeroOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

private theorem summable_kPlusOp_anyonScalarCoeff_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    Summable fun n : ℕ ↦ ‖kPlusOp lam (anyonScalarCoeff lam m px py) n‖ ^ 2 := by
  rw [← summable_nat_add_iff 1]
  have hsum := (((hasSum_anyonScalarCoeff_normSq hlam hm px py).summable.mul_left (2 * lam)).add
    ((hasSum_nat_mul_anyonScalarCoeff_normSq hlam hm px py).summable.mul_left (2 * lam + 1))).add
    (hasSum_nat_sq_mul_anyonScalarCoeff_normSq hlam hm px py).summable
  refine hsum.congr fun k ↦ ?_
  rw [kPlusOp_apply_succ, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  ring

private theorem summable_kMinusOp_anyonScalarCoeff_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    Summable fun n : ℕ ↦ ‖kMinusOp lam (anyonScalarCoeff lam m px py) n‖ ^ 2 := by
  have hdom : Summable fun n : ℕ ↦
      2 * lam * (((n + 1 : ℕ) : ℝ) * ‖anyonScalarCoeff lam m px py (n + 1)‖ ^ 2) +
        ((n + 1 : ℕ) : ℝ) ^ 2 * ‖anyonScalarCoeff lam m px py (n + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr
      (((hasSum_nat_mul_anyonScalarCoeff_normSq hlam hm px py).summable.mul_left (2 * lam)).add
        (hasSum_nat_sq_mul_anyonScalarCoeff_normSq hlam hm px py).summable)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hdom
  rw [kMinusOp_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  push_cast; nlinarith [sq_nonneg ‖anyonScalarCoeff lam m px py (n + 1)‖]

private theorem summable_kVecOp_anyonScalarCoeff_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (b : Fin 3) :
    Summable fun n : ℕ ↦ ‖kVecOp lam b (anyonScalarCoeff lam m px py) n‖ ^ 2 := by
  fin_cases b
  · simpa only [Fin.zero_eta, Fin.isValue, kVecOp_zero] using
      summable_kZeroOp_anyonScalarCoeff_normSq hlam hm px py
  · have hp := summable_kPlusOp_anyonScalarCoeff_normSq hlam hm px py
    have hmn := summable_kMinusOp_anyonScalarCoeff_normSq hlam hm px py
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hp.add hmn)
    simp only [Fin.mk_one, Fin.isValue, kVecOp_one, kOneOp_apply, norm_mul, mul_pow]
    have h12 : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [h12]
    nlinarith [norm_add_sq_le (kPlusOp lam (anyonScalarCoeff lam m px py) n)
      (kMinusOp lam (anyonScalarCoeff lam m px py) n),
      sq_nonneg ‖kPlusOp lam (anyonScalarCoeff lam m px py) n‖,
      sq_nonneg ‖kMinusOp lam (anyonScalarCoeff lam m px py) n‖]
  · have hp := summable_kPlusOp_anyonScalarCoeff_normSq hlam hm px py
    have hmn := summable_kMinusOp_anyonScalarCoeff_normSq hlam hm px py
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hp.add hmn)
    simp only [Fin.reduceFinMk, kVecOp_two, kTwoOp_apply, norm_mul, mul_pow]
    have hI2 : ‖(I / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hI2]
    nlinarith [norm_sub_sq_le (kPlusOp lam (anyonScalarCoeff lam m px py) n)
      (kMinusOp lam (anyonScalarCoeff lam m px py) n),
      sq_nonneg ‖kPlusOp lam (anyonScalarCoeff lam m px py) n‖,
      sq_nonneg ‖kMinusOp lam (anyonScalarCoeff lam m px py) n‖]

private theorem anyonCurrTerm_twoMode_eq (lam m px₁ py₁ px₂ py₂ : ℝ) (a : Fin 3) (n : ℕ) :
    anyonCurrTerm lam a (anyonWavefunction lam m px₁ py₁) (anyonWavefunction lam m px₂ py₂) n =
      spinOneCurr a (spinOneVector m px₁ py₁) (spinOneVector m px₂ py₂) *
          (star (anyonScalarCoeff lam m px₁ py₁ n) * anyonScalarCoeff lam m px₂ py₂ n) -
        (I * (star (spinOneVector m px₁ py₁ 2) * spinOneVector m px₂ py₂ 1 -
          star (spinOneVector m px₁ py₁ 1) * spinOneVector m px₂ py₂ 2)) *
          (star (anyonScalarCoeff lam m px₁ py₁ n) *
            kVecOp lam a (anyonScalarCoeff lam m px₂ py₂) n) := by
  have hcol : ∀ b : Fin 3, (fun k ↦ anyonWavefunction lam m px₂ py₂ k b) =
      spinOneVector m px₂ py₂ b • anyonScalarCoeff lam m px₂ py₂ := fun b ↦ by
    funext k; rw [anyonWavefunction_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [anyonCurrTerm, hcol 1, hcol 2, map_smul, map_smul]
  fin_cases a <;>
    simp only [spinOneCurr, anyonWavefunction_apply, Pi.smul_apply, smul_eq_mul, star_mul'] <;>
    ring

private theorem summable_anyonCurrTerm_twoMode {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px₁ py₁ px₂ py₂ : ℝ) (a : Fin 3) :
    Summable fun n : ℕ ↦
      anyonCurrTerm lam a (anyonWavefunction lam m px₁ py₁)
        (anyonWavefunction lam m px₂ py₂) n := by
  have hα := summable_star_mul_of_normSq (hasSum_anyonScalarCoeff_normSq hlam hm px₁ py₁).summable
    (hasSum_anyonScalarCoeff_normSq hlam hm px₂ py₂).summable
  have hβ := summable_star_mul_of_normSq (hasSum_anyonScalarCoeff_normSq hlam hm px₁ py₁).summable
    (summable_kVecOp_anyonScalarCoeff_normSq hlam hm px₂ py₂ a)
  exact ((hα.mul_left _).sub (hβ.mul_left _)).congr fun n ↦
    (anyonCurrTerm_twoMode_eq lam m px₁ py₁ px₂ py₂ a n).symm

private theorem anyonCurrent_twoMode_factor {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px₁ py₁ px₂ py₂ : ℝ) (a : Fin 3) :
    anyonCurrent lam (anyonWavefunction lam m px₁ py₁) (anyonWavefunction lam m px₂ py₂) a =
      spinOneCurr a (spinOneVector m px₁ py₁) (spinOneVector m px₂ py₂) *
          (∑' n : ℕ, star (anyonScalarCoeff lam m px₁ py₁ n) * anyonScalarCoeff lam m px₂ py₂ n) -
        I * (star (spinOneVector m px₁ py₁ 2) * spinOneVector m px₂ py₂ 1 -
          star (spinOneVector m px₁ py₁ 1) * spinOneVector m px₂ py₂ 2) *
          (∑' n : ℕ, star (anyonScalarCoeff lam m px₁ py₁ n) *
            kVecOp lam a (anyonScalarCoeff lam m px₂ py₂) n) := by
  have hα := summable_star_mul_of_normSq (hasSum_anyonScalarCoeff_normSq hlam hm px₁ py₁).summable
    (hasSum_anyonScalarCoeff_normSq hlam hm px₂ py₂).summable
  have hβ := summable_star_mul_of_normSq (hasSum_anyonScalarCoeff_normSq hlam hm px₁ py₁).summable
    (summable_kVecOp_anyonScalarCoeff_normSq hlam hm px₂ py₂ a)
  rw [anyonCurrent_eq_tsum_currTerm]
  simp_rw [anyonCurrTerm_twoMode_eq]
  rw [Summable.tsum_sub (hα.mul_left _) (hβ.mul_left _), tsum_mul_left, tsum_mul_left]

private theorem tsum_anyonScalarCoeff_star_mul_self {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    ∑' n : ℕ, star (anyonScalarCoeff lam m px py n) * anyonScalarCoeff lam m px py n = 1 := by
  have hfun : (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
        anyonScalarCoeff lam m px py n) =
      fun n : ℕ ↦ ((‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℝ) : ℂ) := by
    funext n; exact star_mul_self_eq_normSq _
  rw [hfun]
  exact (Complex.ofRealCLM.hasSum (hasSum_anyonScalarCoeff_normSq hlam hm px py)).tsum_eq

private theorem anyonCurrent_singleMode_eval {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (a : Fin 3) (s v : ℝ)
    (hs : spinOneCurr a (spinOneVector m px py) (spinOneVector m px py) = (s : ℂ))
    (hβ : ∑' n : ℕ, star (anyonScalarCoeff lam m px py n) *
        kVecOp lam a (anyonScalarCoeff lam m px py) n = (v : ℂ)) :
    anyonCurrent lam (anyonWavefunction lam m px py) (anyonWavefunction lam m px py) a =
      ((s - m / energy2D m px py * v : ℝ) : ℂ) := by
  obtain ⟨_, hF12, _, _⟩ := spinOneVector_singleMode_bilinears hm px py
  rw [anyonCurrent_twoMode_factor hlam hm px py px py a, hs, hβ,
    tsum_anyonScalarCoeff_star_mul_self hlam hm px py, mul_one]
  have hrew : (s : ℂ) - I * (star (spinOneVector m px py 2) * spinOneVector m px py 1 -
      star (spinOneVector m px py 1) * spinOneVector m px py 2) * (v : ℂ) =
      (s : ℂ) + (-I * (star (spinOneVector m px py 2) * spinOneVector m px py 1 -
        star (spinOneVector m px py 1) * spinOneVector m px py 2)) * (v : ℂ) := by ring
  rw [hrew, hF12]; push_cast; ring

/-- Single-mode probability density evaluation `j^0 = 1 - λ` for `0 ≤ λ`, `0 < m`. -/
theorem anyonCurrentZero_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    anyonCurrentZero lam (anyonWavefunction lam m px py) (anyonWavefunction lam m px py) =
      ((1 - lam : ℝ) : ℂ) := by
  obtain ⟨hF0, _, _, _⟩ := spinOneVector_singleMode_bilinears hm px py
  have hβ : ∑' n : ℕ, star (anyonScalarCoeff lam m px py n) *
      kVecOp lam 0 (anyonScalarCoeff lam m px py) n = ((energy2D m px py * lam / m : ℝ) : ℂ) := by
    simpa only [kVecOp_zero] using (hasSum_anyonScalarCoeff_inner_kZeroOp hlam hm px py).tsum_eq
  rw [← anyonCurrent_zero, anyonCurrent_singleMode_eval hlam hm px py 0 1 _ (by simpa using hF0) hβ]
  congr 1; field_simp [(energy2D_pos hm px py).ne', hm.ne']

/-- Single-mode spatial current evaluation `j^x = (1 - λ) p_x / E` for `0 ≤ λ`, `0 < m`. -/
theorem anyonCurrentOne_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    anyonCurrentOne lam (anyonWavefunction lam m px py) (anyonWavefunction lam m px py) =
      (((1 - lam) * px / energy2D m px py : ℝ) : ℂ) := by
  obtain ⟨_, _, hF01, _⟩ := spinOneVector_singleMode_bilinears hm px py
  have hβ : ∑' n : ℕ, star (anyonScalarCoeff lam m px py n) *
      kVecOp lam 1 (anyonScalarCoeff lam m px py) n = ((px * lam / m : ℝ) : ℂ) := by
    simpa only [kVecOp_one] using (hasSum_anyonScalarCoeff_inner_kOneOp hlam hm px py).tsum_eq
  rw [← anyonCurrent_one, anyonCurrent_singleMode_eval hlam hm px py 1 _ _ hF01 hβ]
  congr 1; field_simp [(energy2D_pos hm px py).ne', hm.ne']

/-- Single-mode spatial current evaluation `j^y = (1 - λ) p_y / E` for `0 ≤ λ`, `0 < m`. -/
theorem anyonCurrentTwo_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    anyonCurrentTwo lam (anyonWavefunction lam m px py) (anyonWavefunction lam m px py) =
      (((1 - lam) * py / energy2D m px py : ℝ) : ℂ) := by
  obtain ⟨_, _, _, hF02⟩ := spinOneVector_singleMode_bilinears hm px py
  have hβ : ∑' n : ℕ, star (anyonScalarCoeff lam m px py n) *
      kVecOp lam 2 (anyonScalarCoeff lam m px py) n = ((py * lam / m : ℝ) : ℂ) := by
    simpa only [kVecOp_two] using (hasSum_anyonScalarCoeff_inner_kTwoOp hlam hm px py).tsum_eq
  rw [← anyonCurrent_two, anyonCurrent_singleMode_eval hlam hm px py 2 _ _ hF02 hβ]
  congr 1; field_simp [(energy2D_pos hm px py).ne', hm.ne']

private theorem tsum_anyonScalarCoeff_twoMode_kVecOp_selfAdjoint {lam m : ℝ} (hlam : 0 ≤ lam)
    (hm : 0 < m) (px₁ py₁ px₂ py₂ : ℝ) (b : Fin 3) :
    (∑' n : ℕ, star (anyonScalarCoeff lam m px₁ py₁ n) *
        kVecOp lam b (anyonScalarCoeff lam m px₂ py₂) n) =
      ∑' n : ℕ, star (kVecOp lam b (anyonScalarCoeff lam m px₁ py₁) n) *
        anyonScalarCoeff lam m px₂ py₂ n := by
  set c₁ := anyonScalarCoeff lam m px₁ py₁
  set c₂ := anyonScalarCoeff lam m px₂ py₂
  have hc₁ := (hasSum_anyonScalarCoeff_normSq hlam hm px₁ py₁).summable
  have hc₂ := (hasSum_anyonScalarCoeff_normSq hlam hm px₂ py₂).summable
  have hkp₂ := summable_star_mul_of_normSq hc₁
    (summable_kPlusOp_anyonScalarCoeff_normSq hlam hm px₂ py₂)
  have hkm₂ := summable_star_mul_of_normSq hc₁
    (summable_kMinusOp_anyonScalarCoeff_normSq hlam hm px₂ py₂)
  have hkp₁ := summable_star_mul_of_normSq
    (summable_kPlusOp_anyonScalarCoeff_normSq hlam hm px₁ py₁) hc₂
  have hkm₁ := summable_star_mul_of_normSq
    (summable_kMinusOp_anyonScalarCoeff_normSq hlam hm px₁ py₁) hc₂
  have hplus : (∑' n : ℕ, star (c₁ n) * kPlusOp lam c₂ n) =
      ∑' n : ℕ, star (kMinusOp lam c₁ n) * c₂ n := by
    rw [hkp₂.tsum_eq_zero_add]
    simp only [kPlusOp_apply_zero, mul_zero, zero_add]
    refine tsum_congr fun k ↦ ?_
    simp only [kPlusOp_apply_succ, kMinusOp_apply, star_mul', star_ofReal_eq]; ring
  have hminus : (∑' n : ℕ, star (c₁ n) * kMinusOp lam c₂ n) =
      ∑' n : ℕ, star (kPlusOp lam c₁ n) * c₂ n := by
    symm; rw [hkp₁.tsum_eq_zero_add]
    simp only [kPlusOp_apply_zero, star_zero, zero_mul, zero_add]
    refine tsum_congr fun k ↦ ?_
    simp only [kPlusOp_apply_succ, kMinusOp_apply, star_mul', star_ofReal_eq]; ring
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, kVecOp_zero]
    exact tsum_congr fun n ↦ by simp only [kZeroOp_apply, star_mul', star_ofReal_eq]; ring
  · simp only [Fin.mk_one, Fin.isValue, kVecOp_one]
    have hL : (∑' n : ℕ, star (c₁ n) * kOneOp lam c₂ n) =
        (1 / 2 : ℂ) * ((∑' n : ℕ, star (c₁ n) * kPlusOp lam c₂ n) +
          (∑' n : ℕ, star (c₁ n) * kMinusOp lam c₂ n)) := by
      rw [← Summable.tsum_add hkp₂ hkm₂, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [kOneOp_apply]; ring
    have hR : (∑' n : ℕ, star (kOneOp lam c₁ n) * c₂ n) =
        (1 / 2 : ℂ) * ((∑' n : ℕ, star (kPlusOp lam c₁ n) * c₂ n) +
          (∑' n : ℕ, star (kMinusOp lam c₁ n) * c₂ n)) := by
      rw [← Summable.tsum_add hkp₁ hkm₁, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [kOneOp_apply, star_mul', star_add, star_div₀, star_one, star_ofNat]; ring
    rw [hL, hR, hplus, hminus, add_comm]
  · simp only [Fin.reduceFinMk, kVecOp_two]
    have hL : (∑' n : ℕ, star (c₁ n) * kTwoOp lam c₂ n) =
        (I / 2 : ℂ) * ((∑' n : ℕ, star (c₁ n) * kPlusOp lam c₂ n) -
          (∑' n : ℕ, star (c₁ n) * kMinusOp lam c₂ n)) := by
      rw [← Summable.tsum_sub hkp₂ hkm₂, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [kTwoOp_apply]; ring
    have hR : (∑' n : ℕ, star (kTwoOp lam c₁ n) * c₂ n) =
        (-I / 2 : ℂ) * ((∑' n : ℕ, star (kPlusOp lam c₁ n) * c₂ n) -
          (∑' n : ℕ, star (kMinusOp lam c₁ n) * c₂ n)) := by
      rw [← Summable.tsum_sub hkp₁ hkm₁, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [kTwoOp_apply, star_mul', star_sub, star_div₀, star_I_eq, star_ofNat]; ring
    rw [hL, hR, hplus, hminus]; ring

private theorem spinOneVector_twoMode_div_eq_zero {m : ℝ} (hm : 0 < m) (px₁ py₁ px₂ py₂ : ℝ) :
    let F₁ := spinOneVector m px₁ py₁
    let F₂ := spinOneVector m px₂ py₂
    ((energy2D m px₁ py₁ - energy2D m px₂ py₂ : ℝ) : ℂ) * spinOneCurr 0 F₁ F₂ -
      ((px₁ - px₂ : ℝ) : ℂ) * spinOneCurr 1 F₁ F₂ -
      ((py₁ - py₂ : ℝ) : ℂ) * spinOneCurr 2 F₁ F₂ = 0 := by
  dsimp only [spinOneCurr]
  set F₁ := spinOneVector m px₁ py₁
  set F₂ := spinOneVector m px₂ py₂
  have hrel : ∀ (px py : ℝ),
      (energy2D m px py : ℂ) * spinOneVector m px py 0 - (px : ℂ) * spinOneVector m px py 1 -
          (py : ℂ) * spinOneVector m px py 2 = 0 ∧
      (energy2D m px py : ℂ) * spinOneVector m px py 1 - (px : ℂ) * spinOneVector m px py 0 =
          -I * (m : ℂ) * spinOneVector m px py 2 ∧
      (energy2D m px py : ℂ) * spinOneVector m px py 2 - (py : ℂ) * spinOneVector m px py 0 =
          I * (m : ℂ) * spinOneVector m px py 1 := fun px py ↦ by
    refine ⟨spinOneVector_transverse hm px py, ?_, ?_⟩
    · have h := congrFun (spinOneJ_jackiwNair hm px py) 2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        spinOneJ_zero, spinOneJ_one, spinOneJ_two, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, sub_zero] at h
      linear_combination I * h + ((energy2D m px py : ℂ) * spinOneVector m px py 1 -
        (px : ℂ) * spinOneVector m px py 0) * Complex.I_sq
    · have h := congrFun (spinOneJ_jackiwNair hm px py) 1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        spinOneJ_zero, spinOneJ_one, spinOneJ_two, Matrix.cons_val_one, Matrix.cons_val_zero,
        mul_zero, sub_zero] at h
      linear_combination -I * h + ((energy2D m px py : ℂ) * spinOneVector m px py 2 -
        (py : ℂ) * spinOneVector m px py 0) * Complex.I_sq
  obtain ⟨ht₁, h12₁, h21₁⟩ := hrel px₁ py₁
  obtain ⟨ht₂, h12₂, h21₂⟩ := hrel px₂ py₂
  have ht₁' : (energy2D m px₁ py₁ : ℂ) * star (F₁ 0) - (px₁ : ℂ) * star (F₁ 1) -
      (py₁ : ℂ) * star (F₁ 2) = 0 := by
    have h := congrArg star ht₁
    simp only [star_sub, star_mul', star_zero, star_ofReal_eq] at h
    linear_combination h
  have h12₁' : (energy2D m px₁ py₁ : ℂ) * star (F₁ 1) - (px₁ : ℂ) * star (F₁ 0) =
      I * (m : ℂ) * star (F₁ 2) := by
    have h := congrArg star h12₁
    simp only [star_sub, star_mul', star_neg, star_ofReal_eq, star_I_eq] at h
    linear_combination h
  have h21₁' : (energy2D m px₁ py₁ : ℂ) * star (F₁ 2) - (py₁ : ℂ) * star (F₁ 0) =
      -I * (m : ℂ) * star (F₁ 1) := by
    have h := congrArg star h21₁
    simp only [star_sub, star_mul', star_ofReal_eq, star_I_eq] at h
    linear_combination h
  push_cast
  linear_combination F₂ 0 * ht₁' + F₂ 1 * h12₁' + F₂ 2 * h21₁' -
    star (F₁ 0) * ht₂ - star (F₁ 1) * h12₂ - star (F₁ 2) * h21₂

/-- Exact two-mode momentum-space current divergence cancellation for arbitrary momenta
`(px₁, py₁)` and `(px₂, py₂)` with `0 ≤ λ`, `0 < m`. -/
theorem anyonCurrent_twoMode_div_eq_zero {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px₁ py₁ px₂ py₂ : ℝ) :
    ((energy2D m px₁ py₁ - energy2D m px₂ py₂ : ℝ) : ℂ) *
        anyonCurrentZero lam (anyonWavefunction lam m px₁ py₁) (anyonWavefunction lam m px₂ py₂) -
      ((px₁ - px₂ : ℝ) : ℂ) *
        anyonCurrentOne lam (anyonWavefunction lam m px₁ py₁) (anyonWavefunction lam m px₂ py₂) -
      ((py₁ - py₂ : ℝ) : ℂ) *
        anyonCurrentTwo lam (anyonWavefunction lam m px₁ py₁) (anyonWavefunction lam m px₂ py₂) =
      0 := by
  rw [← anyonCurrent_zero, ← anyonCurrent_one, ← anyonCurrent_two,
    anyonCurrent_twoMode_factor hlam hm px₁ py₁ px₂ py₂ 0,
    anyonCurrent_twoMode_factor hlam hm px₁ py₁ px₂ py₂ 1,
    anyonCurrent_twoMode_factor hlam hm px₁ py₁ px₂ py₂ 2]
  set c₁ := anyonScalarCoeff lam m px₁ py₁
  set c₂ := anyonScalarCoeff lam m px₂ py₂
  set α := ∑' n : ℕ, star (c₁ n) * c₂ n
  set β : Fin 3 → ℂ := fun b ↦ ∑' n : ℕ, star (c₁ n) * kVecOp lam b c₂ n
  have hc₁ := (hasSum_anyonScalarCoeff_normSq hlam hm px₁ py₁).summable
  have hc₂ := (hasSum_anyonScalarCoeff_normSq hlam hm px₂ py₂).summable
  have hβs : ∀ b : Fin 3, Summable fun n : ℕ ↦ star (c₁ n) * kVecOp lam b c₂ n := fun b ↦
    summable_star_mul_of_normSq hc₁ (summable_kVecOp_anyonScalarCoeff_normSq hlam hm px₂ py₂ b)
  have hβs' : ∀ b : Fin 3, Summable fun n : ℕ ↦ star (kVecOp lam b c₁ n) * c₂ n := fun b ↦
    summable_star_mul_of_normSq (summable_kVecOp_anyonScalarCoeff_normSq hlam hm px₁ py₁ b) hc₂
  have hEq2 : (energy2D m px₂ py₂ : ℂ) * β 0 - (px₂ : ℂ) * β 1 - (py₂ : ℂ) * β 2 =
      ((lam * m : ℝ) : ℂ) * α := by
    have hsum : (energy2D m px₂ py₂ : ℂ) * β 0 - (px₂ : ℂ) * β 1 - (py₂ : ℂ) * β 2 =
        ∑' n : ℕ, star (c₁ n) * ((energy2D m px₂ py₂ : ℂ) * kZeroOp lam c₂ n -
          (px₂ : ℂ) * kOneOp lam c₂ n - (py₂ : ℂ) * kTwoOp lam c₂ n) := by
      dsimp only [β]
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_sub ((hβs 0).mul_left _) ((hβs 1).mul_left _),
        ← Summable.tsum_sub (((hβs 0).mul_left _).sub ((hβs 1).mul_left _)) ((hβs 2).mul_left _)]
      exact tsum_congr fun n ↦ by simp only [kVecOp_zero, kVecOp_one, kVecOp_two]; ring
    rw [hsum]
    have hterm : (fun n : ℕ ↦ star (c₁ n) * ((energy2D m px₂ py₂ : ℂ) * kZeroOp lam c₂ n -
          (px₂ : ℂ) * kOneOp lam c₂ n - (py₂ : ℂ) * kTwoOp lam c₂ n)) =
        fun n : ℕ ↦ ((lam * m : ℝ) : ℂ) * (star (c₁ n) * c₂ n) := by
      funext n; rw [pDotK_anyonScalarCoeff hlam hm px₂ py₂ n]; ring
    rw [hterm, tsum_mul_left]
  have hEq1 : (energy2D m px₁ py₁ : ℂ) * β 0 - (px₁ : ℂ) * β 1 - (py₁ : ℂ) * β 2 =
      ((lam * m : ℝ) : ℂ) * α := by
    have hsa := fun b : Fin 3 ↦
      tsum_anyonScalarCoeff_twoMode_kVecOp_selfAdjoint hlam hm px₁ py₁ px₂ py₂ b
    have hsum : (energy2D m px₁ py₁ : ℂ) * β 0 - (px₁ : ℂ) * β 1 - (py₁ : ℂ) * β 2 =
        ∑' n : ℕ, star ((energy2D m px₁ py₁ : ℂ) * kZeroOp lam c₁ n -
          (px₁ : ℂ) * kOneOp lam c₁ n - (py₁ : ℂ) * kTwoOp lam c₁ n) * c₂ n := by
      dsimp only [β]
      rw [hsa 0, hsa 1, hsa 2, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_sub ((hβs' 0).mul_left _) ((hβs' 1).mul_left _),
        ← Summable.tsum_sub (((hβs' 0).mul_left _).sub ((hβs' 1).mul_left _)) ((hβs' 2).mul_left _)]
      refine tsum_congr fun n ↦ ?_
      simp only [kVecOp_zero, kVecOp_one, kVecOp_two, star_sub, star_mul', star_ofReal_eq]; ring
    rw [hsum]
    have hterm : (fun n : ℕ ↦ star ((energy2D m px₁ py₁ : ℂ) * kZeroOp lam c₁ n -
          (px₁ : ℂ) * kOneOp lam c₁ n - (py₁ : ℂ) * kTwoOp lam c₁ n) * c₂ n) =
        fun n : ℕ ↦ ((lam * m : ℝ) : ℂ) * (star (c₁ n) * c₂ n) := by
      funext n; rw [pDotK_anyonScalarCoeff hlam hm px₁ py₁ n]
      simp only [star_mul', star_ofReal_eq]; ring
    rw [hterm, tsum_mul_left]
  have hβdiv : ((energy2D m px₁ py₁ - energy2D m px₂ py₂ : ℝ) : ℂ) * β 0 -
      ((px₁ - px₂ : ℝ) : ℂ) * β 1 - ((py₁ - py₂ : ℝ) : ℂ) * β 2 = 0 := by
    push_cast; linear_combination hEq1 - hEq2
  have hFdiv := spinOneVector_twoMode_div_eq_zero hm px₁ py₁ px₂ py₂
  linear_combination α * hFdiv -
    I * (star (spinOneVector m px₁ py₁ 2) * spinOneVector m px₂ py₂ 1 -
      star (spinOneVector m px₁ py₁ 1) * spinOneVector m px₂ py₂ 2) * hβdiv

/-- Spacetime plane-wave solution `f_n^{a+}(p) e^{-i (E t - p_x x - p_y y)}` of the free
Jackiw-Nair anyon equation. -/
def anyonPlaneWave (lam m px py t x y : ℝ) (n : ℕ) (a : Fin 3) : ℂ :=
  Complex.exp (-I * ((energy2D m px py : ℂ) * t - px * x - py * y)) *
    anyonWavefunction lam m px py n a

/-- Unapplied definitional equality for `anyonPlaneWave`. -/
theorem anyonPlaneWave_def :
    anyonPlaneWave = fun (lam m px py t x y : ℝ) (n : ℕ) (a : Fin 3) ↦
      Complex.exp (-I * ((energy2D m px py : ℂ) * t - px * x - py * y)) *
        anyonWavefunction lam m px py n a := by
  funext lam m px py t x y n a; rw [anyonPlaneWave]

/-- Evaluation formula for `anyonPlaneWave`. -/
@[simp]
theorem anyonPlaneWave_apply (lam m px py t x y : ℝ) (n : ℕ) (a : Fin 3) :
    anyonPlaneWave lam m px py t x y n a =
      Complex.exp (-I * ((energy2D m px py : ℂ) * t - px * x - py * y)) *
        anyonWavefunction lam m px py n a := by
  rw [anyonPlaneWave]

/-- Finite superposition (wavepacket) of free Jackiw-Nair anyon plane waves. -/
def anyonWavepacket {ι : Type*} [Fintype ι] (lam m : ℝ) (w : ι → ℂ) (px py : ι → ℝ)
    (t x y : ℝ) (n : ℕ) (a : Fin 3) : ℂ :=
  ∑ k : ι, w k * anyonPlaneWave lam m (px k) (py k) t x y n a

/-- Unapplied definitional equality for `anyonWavepacket`. -/
theorem anyonWavepacket_def {ι : Type*} [Fintype ι] :
    anyonWavepacket (ι := ι) = fun lam m w px py t x y n a ↦
      ∑ k : ι, w k * anyonPlaneWave lam m (px k) (py k) t x y n a := by
  funext lam m w px py t x y n a; rw [anyonWavepacket]

/-- Evaluation formula for `anyonWavepacket`. -/
@[simp]
theorem anyonWavepacket_apply {ι : Type*} [Fintype ι] (lam m : ℝ) (w : ι → ℂ) (px py : ι → ℝ)
    (t x y : ℝ) (n : ℕ) (a : Fin 3) :
    anyonWavepacket lam m w px py t x y n a =
      ∑ k : ι, w k * anyonPlaneWave lam m (px k) (py k) t x y n a := by
  rw [anyonWavepacket]

private theorem star_phase_mul_phase (m px₁ py₁ px₂ py₂ t x y : ℝ) :
    star (Complex.exp (-I * ((energy2D m px₁ py₁ : ℂ) * t - px₁ * x - py₁ * y))) *
        Complex.exp (-I * ((energy2D m px₂ py₂ : ℂ) * t - px₂ * x - py₂ * y)) =
      Complex.exp (I * (((energy2D m px₁ py₁ - energy2D m px₂ py₂ : ℝ) : ℂ) * t -
        ((px₁ - px₂ : ℝ) : ℂ) * x - ((py₁ - py₂ : ℝ) : ℂ) * y)) := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

private theorem anyonCurrent_wavepacket_expand {ι : Type*} [Fintype ι] {lam m : ℝ}
    (hlam : 0 ≤ lam) (hm : 0 < m) (w : ι → ℂ) (px py : ι → ℝ) (t x y : ℝ) (a : Fin 3) :
    anyonCurrent lam (anyonWavepacket lam m w px py t x y)
        (anyonWavepacket lam m w px py t x y) a =
      ∑ j : ι, ∑ k : ι, star (w j) * w k *
        Complex.exp (I * (((energy2D m (px j) (py j) - energy2D m (px k) (py k) : ℝ) : ℂ) * t -
          ((px j - px k : ℝ) : ℂ) * x - ((py j - py k : ℝ) : ℂ) * y)) *
        anyonCurrent lam (anyonWavefunction lam m (px j) (py j))
          (anyonWavefunction lam m (px k) (py k)) a := by
  set coeff : ι → ℂ := fun k ↦
    w k * Complex.exp (-I * ((energy2D m (px k) (py k) : ℂ) * t - px k * x - py k * y))
  set ψ : ι → ℕ → Fin 3 → ℂ := fun k ↦ anyonWavefunction lam m (px k) (py k)
  have hwp : ∀ n b, anyonWavepacket lam m w px py t x y n b = ∑ k : ι, coeff k * ψ k n b :=
    fun n b ↦ by
      rw [anyonWavepacket_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [anyonPlaneWave_apply]; ring
  have hkcol : ∀ (b : Fin 3) (n : ℕ),
      kVecOp lam a (fun r ↦ anyonWavepacket lam m w px py t x y r b) n =
        ∑ k : ι, coeff k * kVecOp lam a (fun r ↦ ψ k r b) n := fun b n ↦ by
    have heq : (fun r ↦ anyonWavepacket lam m w px py t x y r b) =
        ∑ k : ι, coeff k • (fun r ↦ ψ k r b) := by
      funext r; rw [hwp r b, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
    rw [heq, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hcoeff : ∀ j k : ι, star (coeff j) * coeff k =
      star (w j) * w k *
        Complex.exp (I * (((energy2D m (px j) (py j) - energy2D m (px k) (py k) : ℝ) : ℂ) * t -
          ((px j - px k : ℝ) : ℂ) * x - ((py j - py k : ℝ) : ℂ) * y)) := fun j k ↦ by
    dsimp only [coeff]; rw [star_mul', ← star_phase_mul_phase]; ring
  have hpt : ∀ n : ℕ,
      anyonCurrTerm lam a (anyonWavepacket lam m w px py t x y)
          (anyonWavepacket lam m w px py t x y) n =
        ∑ j : ι, ∑ k : ι, (star (coeff j) * coeff k) * anyonCurrTerm lam a (ψ j) (ψ k) n := by
    intro n
    rw [anyonCurrTerm, hkcol 1, hkcol 2]
    fin_cases a <;>
      simp only [anyonCurrTerm, spinOneCurr, hwp, sesqui_sum] <;>
      simp only [star_mul', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hS : ∀ j k : ι, Summable fun n : ℕ ↦
      (star (coeff j) * coeff k) * anyonCurrTerm lam a (ψ j) (ψ k) n := fun j k ↦
    (summable_anyonCurrTerm_twoMode hlam hm (px j) (py j) (px k) (py k) a).mul_left _
  rw [anyonCurrent_eq_tsum_currTerm]
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum (fun j _ ↦ summable_sum fun k _ ↦ hS j k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Summable.tsum_finsetSum (fun k _ ↦ hS j k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tsum_mul_left, hcoeff j k, anyonCurrent_eq_tsum_currTerm]

private theorem hasDerivAt_cexp_affine (a b : ℂ) (u : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ Complex.exp (a * (u' : ℂ) + b))
      (a * Complex.exp (a * (u : ℂ) + b)) u := by
  have h1 : HasDerivAt (fun u' : ℝ ↦ (u' : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun u' : ℝ ↦ a * (u' : ℂ) + b) a u := by
    simpa only [mul_one] using (h1.const_mul a).add_const b
  simpa only [mul_comm] using h2.cexp

private theorem hasDerivAt_cexp_congr {f : ℝ → ℂ} {a b : ℂ} {u : ℝ}
    (h : ∀ u' : ℝ, f u' = Complex.exp (a * (u' : ℂ) + b)) :
    HasDerivAt f (a * f u) u := by
  have hfn : f = fun u' : ℝ ↦ Complex.exp (a * (u' : ℂ) + b) := funext h
  rw [hfn]
  exact hasDerivAt_cexp_affine a b u

/-- Spacetime probability current conservation `∂_t j^0 + ∂_x j^x + ∂_y j^y = 0` (equivalently
`∂^0 j^0 - ∂^x j^x - ∂^y j^y = 0` in Minkowski metric `diag(1, -1, -1)`) for any finite
superposition of free Jackiw-Nair anyon plane waves (`0 ≤ λ`, `0 < m`). -/
theorem anyonWavepacket_current_conservation {ι : Type*} [Fintype ι] {lam m : ℝ}
    (hlam : 0 ≤ lam) (hm : 0 < m) (w : ι → ℂ) (px py : ι → ℝ) (t x y : ℝ) :
    deriv (fun t' ↦ anyonCurrentZero lam (anyonWavepacket lam m w px py t' x y)
        (anyonWavepacket lam m w px py t' x y)) t +
      deriv (fun x' ↦ anyonCurrentOne lam (anyonWavepacket lam m w px py t x' y)
        (anyonWavepacket lam m w px py t x' y)) x +
      deriv (fun y' ↦ anyonCurrentTwo lam (anyonWavepacket lam m w px py t x y')
        (anyonWavepacket lam m w px py t x y')) y = 0 := by
  set Φ : ι → ι → ℝ → ℝ → ℝ → ℂ := fun j k t' x' y' ↦
    Complex.exp (I * (((energy2D m (px j) (py j) - energy2D m (px k) (py k) : ℝ) : ℂ) * t' -
      ((px j - px k : ℝ) : ℂ) * x' - ((py j - py k : ℝ) : ℂ) * y'))
  have hdt : HasDerivAt
      (fun t' ↦ anyonCurrentZero lam (anyonWavepacket lam m w px py t' x y)
        (anyonWavepacket lam m w px py t' x y))
      (∑ j : ι, ∑ k : ι, star (w j) * w k *
        (I * ((energy2D m (px j) (py j) - energy2D m (px k) (py k) : ℝ) : ℂ) * Φ j k t x y) *
        anyonCurrentZero lam (anyonWavefunction lam m (px j) (py j))
          (anyonWavefunction lam m (px k) (py k))) t := by
    have heq : (fun t' ↦ anyonCurrentZero lam (anyonWavepacket lam m w px py t' x y)
          (anyonWavepacket lam m w px py t' x y)) =
        fun t' ↦ ∑ j : ι, ∑ k : ι, star (w j) * w k * Φ j k t' x y *
          anyonCurrentZero lam (anyonWavefunction lam m (px j) (py j))
            (anyonWavefunction lam m (px k) (py k)) :=
      funext fun t' ↦ by simpa only [anyonCurrent_zero] using
        anyonCurrent_wavepacket_expand hlam hm w px py t' x y 0
    rw [heq]
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have hexp : HasDerivAt (fun t' : ℝ ↦ Φ j k t' x y)
        (I * ((energy2D m (px j) (py j) - energy2D m (px k) (py k) : ℝ) : ℂ) * Φ j k t x y) t :=
      hasDerivAt_cexp_congr (b := -I * (((px j - px k : ℝ) : ℂ) * x + ((py j - py k : ℝ) : ℂ) * y))
        fun t' ↦ by dsimp only [Φ]; congr 1; ring
    exact (hexp.const_mul (star (w j) * w k)).mul_const _
  have hdx : HasDerivAt
      (fun x' ↦ anyonCurrentOne lam (anyonWavepacket lam m w px py t x' y)
        (anyonWavepacket lam m w px py t x' y))
      (∑ j : ι, ∑ k : ι, star (w j) * w k *
        (-I * ((px j - px k : ℝ) : ℂ) * Φ j k t x y) *
        anyonCurrentOne lam (anyonWavefunction lam m (px j) (py j))
          (anyonWavefunction lam m (px k) (py k))) x := by
    have heq : (fun x' ↦ anyonCurrentOne lam (anyonWavepacket lam m w px py t x' y)
          (anyonWavepacket lam m w px py t x' y)) =
        fun x' ↦ ∑ j : ι, ∑ k : ι, star (w j) * w k * Φ j k t x' y *
          anyonCurrentOne lam (anyonWavefunction lam m (px j) (py j))
            (anyonWavefunction lam m (px k) (py k)) :=
      funext fun x' ↦ by simpa only [anyonCurrent_one] using
        anyonCurrent_wavepacket_expand hlam hm w px py t x' y 1
    rw [heq]
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have hexp : HasDerivAt (fun x' : ℝ ↦ Φ j k t x' y)
        (-I * ((px j - px k : ℝ) : ℂ) * Φ j k t x y) x :=
      hasDerivAt_cexp_congr (b := I * (((energy2D m (px j) (py j) -
          energy2D m (px k) (py k) : ℝ) : ℂ) * t - ((py j - py k : ℝ) : ℂ) * y))
        fun x' ↦ by dsimp only [Φ]; congr 1; ring
    exact (hexp.const_mul (star (w j) * w k)).mul_const _
  have hdy : HasDerivAt
      (fun y' ↦ anyonCurrentTwo lam (anyonWavepacket lam m w px py t x y')
        (anyonWavepacket lam m w px py t x y'))
      (∑ j : ι, ∑ k : ι, star (w j) * w k *
        (-I * ((py j - py k : ℝ) : ℂ) * Φ j k t x y) *
        anyonCurrentTwo lam (anyonWavefunction lam m (px j) (py j))
          (anyonWavefunction lam m (px k) (py k))) y := by
    have heq : (fun y' ↦ anyonCurrentTwo lam (anyonWavepacket lam m w px py t x y')
          (anyonWavepacket lam m w px py t x y')) =
        fun y' ↦ ∑ j : ι, ∑ k : ι, star (w j) * w k * Φ j k t x y' *
          anyonCurrentTwo lam (anyonWavefunction lam m (px j) (py j))
            (anyonWavefunction lam m (px k) (py k)) :=
      funext fun y' ↦ by simpa only [anyonCurrent_two] using
        anyonCurrent_wavepacket_expand hlam hm w px py t x y' 2
    rw [heq]
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have hexp : HasDerivAt (fun y' : ℝ ↦ Φ j k t x y')
        (-I * ((py j - py k : ℝ) : ℂ) * Φ j k t x y) y :=
      hasDerivAt_cexp_congr (b := I * (((energy2D m (px j) (py j) -
          energy2D m (px k) (py k) : ℝ) : ℂ) * t - ((px j - px k : ℝ) : ℂ) * x))
        fun y' ↦ by dsimp only [Φ]; congr 1; ring
    exact (hexp.const_mul (star (w j) * w k)).mul_const _
  rw [hdt.deriv, hdx.deriv, hdy.deriv]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  have hdiv := anyonCurrent_twoMode_div_eq_zero hlam hm (px j) (py j) (px k) (py k)
  linear_combination star (w j) * w k * I * Φ j k t x y * hdiv

end Papers.arxiv_2107_09342

end

end
