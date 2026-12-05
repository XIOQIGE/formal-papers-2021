module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.Determinant
public import Mathlib.Analysis.Analytic.OfScalars
public import TauCeti.LinearAlgebra.CliffordAlgebra.Complexification

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Trigonometric and Hyperbolic Functions of 3D Clifford Multivectors

Formalizes Section 7 (`Relations`, Eqs. `(7.1)`–`\ref{tanhDef}`) of `arXiv:2104.01905`:
- `commute_ofScalarsSum_of_mem_eball`, `commute_ofScalarsSum`, `commute_ofScalarsSum_realClifford`:
  power-series commutativity at a shared multivector argument.
- `gaSinh`, `gaCosh`, `gaTanh`, `gaCosh_sq_sub_gaSinh_sq`, `gaSinh_two_mul`, `gaCosh_two_mul`,
  `gaSinh_commute_gaCosh`, `gaTanh_eq_comm`, `gaTanh_mul_gaCosh`: real hyperbolic GA functions.
- `gaSin`, `gaCos`, `gaTan`, `gaCos_sq_add_gaSin_sq`, `gaSin_two_mul`, `gaSin_two_mul_comm`,
  `gaCos_two_mul`, `gaSin_commute_gaCos`, `gaTan_eq_comm`, `gaTan_mul_gaCos`: real GA trig
  functions (`Cl(3, 0)`, `Cl(1, 2)`).
- `complexCliffordForm`, `complexCliffordBaseChangeIso`, `realToComplexClifford`,
  `pseudoscalarIC`, `gaSinhC`, `gaCoshC`, `gaSinC`, `gaCosC`, `gaCoshC_I_mul`, `gaSinhC_I_mul`,
  `gaSinC_eq_cl30_cl12`, `gaCosC_eq_cl30_cl12`, `gaSinC_eq_cl03_cl21`, `gaCosC_eq_cl03_cl21`:
  complexified GA functions, Eq. `(7.1)`, and Eq. `(7.2)` (repaired `(i I) / 2` prefactor).
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

open scoped Nat

/-! ### 1. Power-Series Commutativity at a Shared Argument (`Section 7`) -/

private lemma commute_partialSum_ofScalars {𝕜 E : Type*} [CommSemiring 𝕜] [Ring E] [Algebra 𝕜 E]
    (c d : ℕ → 𝕜) (A : E) (M N : ℕ) :
    Commute (∑ k ∈ Finset.range M, c k • A ^ k) (∑ l ∈ Finset.range N, d l • A ^ l) :=
  Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
    ((Commute.pow_pow_self A k l).smul_left (c k)).smul_right (d l)

/-- Convergent scalar power series evaluated inside their radii of convergence at `A` commute. -/
theorem commute_ofScalarsSum_of_mem_eball {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E] (c d : ℕ → 𝕜) {A : E}
    (hc : A ∈ Metric.eball (0 : E) (FormalMultilinearSeries.ofScalars E c).radius)
    (hd : A ∈ Metric.eball (0 : E) (FormalMultilinearSeries.ofScalars E d).radius) :
    Commute (FormalMultilinearSeries.ofScalarsSum c A)
      (FormalMultilinearSeries.ofScalarsSum d A) := by
  have hsc : Summable fun n : ℕ => c n • A ^ n := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq] using
      (FormalMultilinearSeries.ofScalars E c).summable hc
  have hsd : Summable fun n : ℕ => d n • A ^ n := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq] using
      (FormalMultilinearSeries.ofScalars E d).summable hd
  rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
  exact tendsto_nhds_unique (hsc.hasSum.tendsto_sum_nat.mul hsd.hasSum.tendsto_sum_nat)
    (Filter.Tendsto.congr (fun N => (commute_partialSum_ofScalars c d A N N).eq.symm)
      (hsd.hasSum.tendsto_sum_nat.mul hsc.hasSum.tendsto_sum_nat))

/-- Two scalar power series `ofScalarsSum c A` and `ofScalarsSum d A` commute (`Section 7`). -/
theorem commute_ofScalarsSum {𝕜 E : Type*} [Field 𝕜] [Ring E] [Algebra 𝕜 E] [TopologicalSpace E]
    [IsTopologicalRing E] [T2Space E] (c d : ℕ → 𝕜) (A : E) :
    Commute (FormalMultilinearSeries.ofScalarsSum c A)
      (FormalMultilinearSeries.ofScalarsSum d A) := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
  exact Commute.tsum_left _ fun m => Commute.tsum_right _ fun n =>
    ((Commute.pow_pow_self A m n).smul_left (c m)).smul_right (d n)

/-- Convergent scalar power series evaluated at the same real Clifford multivector `A` commute. -/
theorem commute_ofScalarsSum_realClifford {p q : ℕ} (c d : ℕ → ℝ)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (hc : A ∈ Metric.eball 0 (FormalMultilinearSeries.ofScalars
      (CliffordAlgebra (realCliffordForm p q)) c).radius)
    (hd : A ∈ Metric.eball 0 (FormalMultilinearSeries.ofScalars
      (CliffordAlgebra (realCliffordForm p q)) d).radius) :
    Commute (FormalMultilinearSeries.ofScalarsSum c A)
      (FormalMultilinearSeries.ofScalarsSum d A) := by
  have _ : CompleteSpace (CliffordAlgebra (realCliffordForm p q)) := FiniteDimensional.completeSpace
    ℝ _
  exact commute_ofScalarsSum_of_mem_eball c d hc hd

/-! ### 2. Taylor Coefficients and Generic Banach-Algebra Series Helpers -/

/-- Taylor series coefficients for `sinh`. -/
noncomputable def gaSinhCoeff (𝕜 : Type*) [Field 𝕜] (n : ℕ) : 𝕜 :=
  if n % 2 = 1 then (n !⁻¹ : 𝕜) else 0
theorem gaSinhCoeff_def (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    gaSinhCoeff 𝕜 n = if n % 2 = 1 then (n !⁻¹ : 𝕜) else 0 := by unfold gaSinhCoeff; rfl
/-- Taylor series coefficients for `cosh`. -/
noncomputable def gaCoshCoeff (𝕜 : Type*) [Field 𝕜] (n : ℕ) : 𝕜 :=
  if n % 2 = 0 then (n !⁻¹ : 𝕜) else 0
theorem gaCoshCoeff_def (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    gaCoshCoeff 𝕜 n = if n % 2 = 0 then (n !⁻¹ : 𝕜) else 0 := by unfold gaCoshCoeff; rfl
/-- Taylor series coefficients for `sin`. -/
noncomputable def gaSinCoeff (𝕜 : Type*) [Field 𝕜] (n : ℕ) : 𝕜 :=
  if n % 2 = 1 then (-1 : 𝕜) ^ (n / 2) * (n !⁻¹ : 𝕜) else 0
theorem gaSinCoeff_def (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    gaSinCoeff 𝕜 n = if n % 2 = 1 then (-1 : 𝕜) ^ (n / 2) * (n !⁻¹ : 𝕜) else 0 := by
  unfold gaSinCoeff; rfl
/-- Taylor series coefficients for `cos`. -/
noncomputable def gaCosCoeff (𝕜 : Type*) [Field 𝕜] (n : ℕ) : 𝕜 :=
  if n % 2 = 0 then (-1 : 𝕜) ^ (n / 2) * (n !⁻¹ : 𝕜) else 0
theorem gaCosCoeff_def (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    gaCosCoeff 𝕜 n = if n % 2 = 0 then (-1 : 𝕜) ^ (n / 2) * (n !⁻¹ : 𝕜) else 0 := by
  unfold gaCosCoeff; rfl

private lemma neg_pow_even {E : Type*} [Ring E] (x : E) (k : ℕ) :
    (-x) ^ (2 * k) = x ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
private lemma neg_pow_odd {E : Type*} [Ring E] (x : E) (k : ℕ) :
    (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by rw [pow_succ, neg_pow_even, mul_neg, ← pow_succ]
private lemma neg_one_pow_mul {𝕜 E : Type*} [CommRing 𝕜] [Ring E] [Algebra 𝕜 E] (k : ℕ)
    (x : E) : (-1 : E) ^ k * x = (-1 : 𝕜) ^ k • x := by
  rw [show (-1 : E) ^ k = algebraMap 𝕜 E ((-1 : 𝕜) ^ k) by simp, ← Algebra.smul_def]
private lemma commute_mul_inv_comm {R : Type*} [Monoid R] {x y yInv : R}
    (hc : Commute y x) (hl : yInv * x = 1) (hr : x * yInv = 1) : y * yInv = yInv * y := by
  calc y * yInv = (yInv * x) * (y * yInv) := by rw [hl, one_mul]
    _ = yInv * (y * x) * yInv := by simp only [mul_assoc, hc.eq]
    _ = yInv * y := by simp only [mul_assoc, hr, mul_one]
private lemma add_sq_add_sub_sq {R : Type*} [Ring R] [Module ℝ R] {a b : R}
    (hab : a * b = 1) (hba : b * a = 1) :
    (a + b) * (a + b) + (a - b) * (a - b) = (2 : ℝ) • (a * a + b * b) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, hab, hba, two_smul]; abel
private lemma sub_mul_add_eq {R : Type*} [Ring R] {a b : R} (hab : a * b = 1) (hba : b * a = 1) :
    (a - b) * (a + b) = a * a - b * b := by simp only [sub_mul, mul_add, hab, hba]; abel
private lemma exp_two_mul_real {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    NormedSpace.exp (2 * x) = NormedSpace.exp x * NormedSpace.exp x := by
  rw [two_mul, exp_add_of_commute_clifford (Commute.refl x)]
private lemma exp_neg_two_mul_real {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    NormedSpace.exp (-(2 * x)) = NormedSpace.exp (-x) * NormedSpace.exp (-x) := by
  rw [two_mul, neg_add, exp_add_of_commute_clifford (Commute.refl (-x))]
private lemma exp_hasSum (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [ContinuousSMul ℚ 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E] (x : E) :
    HasSum (fun n : ℕ => (n !⁻¹ : 𝕜) • x ^ n) (NormedSpace.exp x) :=
  NormedSpace.exp_series_hasSum_exp' x

private lemma half_smul_exp_sub_exp_neg {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [ContinuousSMul ℚ 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E] (A : E) :
    (1 / 2 : 𝕜) • (NormedSpace.exp A - NormedSpace.exp (-A)) =
      FormalMultilinearSeries.ofScalarsSum (gaSinhCoeff 𝕜) A := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  refine (((exp_hasSum 𝕜 A).sub (exp_hasSum 𝕜 (-A))).const_smul
    (1 / 2 : 𝕜)).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [gaSinhCoeff, show (2 * k) % 2 = 0 by omega]
  · simp only [gaSinhCoeff, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte, neg_pow_odd,
      smul_neg, sub_neg_eq_add, ← two_smul 𝕜, smul_smul]; congr 1; field_simp

private lemma half_smul_exp_add_exp_neg {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [ContinuousSMul ℚ 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E] (A : E) :
    (1 / 2 : 𝕜) • (NormedSpace.exp A + NormedSpace.exp (-A)) =
      FormalMultilinearSeries.ofScalarsSum (gaCoshCoeff 𝕜) A := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  refine (((exp_hasSum 𝕜 A).add (exp_hasSum 𝕜 (-A))).const_smul
    (1 / 2 : 𝕜)).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp only [gaCoshCoeff, show (2 * k) % 2 = 0 by omega, ↓reduceIte, neg_pow_even,
      ← two_smul 𝕜, smul_smul]; congr 1; field_simp
  · simp [gaCoshCoeff, show (2 * k + 1) % 2 = 1 by omega, neg_pow_odd]

private lemma sin_exp_eq_ofScalarsSum {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [ContinuousSMul ℚ 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E]
    {J A : E} (hcomm : Commute J A) (hJ : J * J = -1) :
    ((1 / 2 : 𝕜) • J) * (NormedSpace.exp (-(J * A)) - NormedSpace.exp (J * A)) =
      FormalMultilinearSeries.ofScalarsSum (gaSinCoeff 𝕜) A := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  refine (((exp_hasSum 𝕜 (-(J * A))).sub (exp_hasSum 𝕜 (J * A))).mul_left
    ((1 / 2 : 𝕜) • J)).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [gaSinCoeff, show (2 * k) % 2 = 0 by omega]
  · have hpowJ : J * J ^ (2 * k + 1) = (-1 : E) ^ (k + 1) := by
      rw [← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, sq, hJ]
    simp only [gaSinCoeff, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte]
    rw [show (2 * k + 1) / 2 = k by omega, neg_pow_odd, smul_neg, ← neg_add', ← smul_add,
      ← two_smul 𝕜, hcomm.mul_pow, smul_mul_assoc, mul_neg, mul_smul_comm, mul_smul_comm,
      ← mul_assoc, hpowJ, pow_succ, mul_neg_one, neg_mul]
    simp only [smul_neg, neg_neg, neg_one_pow_mul (𝕜 := 𝕜), smul_smul]
    congr 1; rw [smul_eq_mul]; field_simp

private lemma cos_exp_eq_ofScalarsSum {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [ContinuousSMul ℚ 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E]
    {J A : E} (hcomm : Commute J A) (hJ : J * J = -1) :
    (1 / 2 : 𝕜) • (NormedSpace.exp (-(J * A)) + NormedSpace.exp (J * A)) =
      FormalMultilinearSeries.ofScalarsSum (gaCosCoeff 𝕜) A := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  refine (((exp_hasSum 𝕜 (-(J * A))).add (exp_hasSum 𝕜 (J * A))).const_smul
    (1 / 2 : 𝕜)).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hpowJ : J ^ (2 * k) = (-1 : E) ^ k := by rw [pow_mul, sq, hJ]
    simp only [gaCosCoeff, show (2 * k) % 2 = 0 by omega, ↓reduceIte]
    rw [show (2 * k) / 2 = k by omega, neg_pow_even, hcomm.mul_pow, hpowJ,
      neg_one_pow_mul (𝕜 := 𝕜), ← two_smul 𝕜, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp
  · simp [gaCosCoeff, show (2 * k + 1) % 2 = 1 by omega, neg_pow_odd]

/-! ### 3. Real GA Hyperbolic Functions (`Eqs. (7.3)–(7.5)`) -/

/-- Geometric algebra hyperbolic sine `sinh A = (1 / 2) * (exp A - exp (-A))` (`Eq. (7.3)`). -/
noncomputable def gaSinh {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (NormedSpace.exp A - NormedSpace.exp (-A))
theorem gaSinh_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSinh A = (1 / 2 : ℝ) • (NormedSpace.exp A - NormedSpace.exp (-A)) := by unfold gaSinh; rfl
/-- Geometric algebra hyperbolic cosine `cosh A = (1 / 2) * (exp A + exp (-A))` (`Eq. (7.3)`). -/
noncomputable def gaCosh {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A))
theorem gaCosh_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh A = (1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A)) := by unfold gaCosh; rfl

theorem gaCosh_add_gaSinh {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh A + gaSinh A = NormedSpace.exp A := by
  rw [gaCosh_def, gaSinh_def, ← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
theorem gaCosh_sub_gaSinh {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh A - gaSinh A = NormedSpace.exp (-A) := by
  rw [gaCosh_def, gaSinh_def, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
theorem gaSinh_eq_ofScalarsSum {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSinh A = FormalMultilinearSeries.ofScalarsSum (gaSinhCoeff ℝ) A := by
  have _ : CompleteSpace (CliffordAlgebra (realCliffordForm p q)) := FiniteDimensional.completeSpace
    ℝ _
  rw [gaSinh_def]; exact half_smul_exp_sub_exp_neg A
theorem gaCosh_eq_ofScalarsSum {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh A = FormalMultilinearSeries.ofScalarsSum (gaCoshCoeff ℝ) A := by
  have _ : CompleteSpace (CliffordAlgebra (realCliffordForm p q)) := FiniteDimensional.completeSpace
    ℝ _
  rw [gaCosh_def]; exact half_smul_exp_add_exp_neg A
/-- `sinh A` and `cosh A` commute in any real Clifford algebra (`Section 7`). -/
theorem gaSinh_commute_gaCosh {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    Commute (gaSinh A) (gaCosh A) := by
  rw [gaSinh_eq_ofScalarsSum, gaCosh_eq_ofScalarsSum]; exact commute_ofScalarsSum _ _ A

/-- Fundamental hyperbolic identity `cosh^2 A - sinh^2 A = 1` (`Eq. (7.4)`). -/
theorem gaCosh_sq_sub_gaSinh_sq {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh A ^ 2 - gaSinh A ^ 2 = 1 := by
  have hcomm := (gaSinh_commute_gaCosh A).eq
  calc gaCosh A ^ 2 - gaSinh A ^ 2 = (gaCosh A + gaSinh A) * (gaCosh A - gaSinh A) := by
        simp only [sq, add_mul, mul_sub, hcomm]; abel
    _ = NormedSpace.exp A * NormedSpace.exp (-A) := by rw [gaCosh_add_gaSinh, gaCosh_sub_gaSinh]
    _ = 1 := exp_mul_exp_neg_clifford A

/-- Double-angle identity `sinh (2 * A) = 2 * sinh A * cosh A`. -/
theorem gaSinh_two_mul {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSinh (2 * A) = 2 * gaSinh A * gaCosh A := by
  rw [gaSinh_def, gaSinh_def, gaCosh_def, exp_two_mul_real, exp_neg_two_mul_real, mul_assoc,
    two_mul (_ * _), ← two_smul ℝ, smul_mul_smul_comm, smul_smul,
    show (2 : ℝ) * ((1 / 2) * (1 / 2)) = 1 / 2 by norm_num,
    sub_mul_add_eq (exp_mul_exp_neg_clifford A) (exp_neg_mul_exp_clifford A)]

/-- Double-angle identity `cosh (2 * A) = cosh^2 A + sinh^2 A`. -/
theorem gaCosh_two_mul {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh (2 * A) = gaCosh A ^ 2 + gaSinh A ^ 2 := by
  rw [gaCosh_def, gaCosh_def, gaSinh_def, exp_two_mul_real, exp_neg_two_mul_real, sq, sq,
    smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add,
    add_sq_add_sub_sq (exp_mul_exp_neg_clifford A) (exp_neg_mul_exp_clifford A), smul_smul]
  norm_num

/-- Geometric algebra hyperbolic tangent `tanh A = sinh A * (cosh A)⁻¹` (`Eq. (7.5)`). -/
noncomputable def gaTanh {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) := gaSinh A * mvInv (gaCosh A)
theorem gaTanh_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaTanh A = gaSinh A * mvInv (gaCosh A) := by unfold gaTanh; rfl
theorem gaTanh_eq_comm {p q : ℕ} (hpq : p + q = 3)
    {A : CliffordAlgebra (realCliffordForm p q)} (hdet : mvDetReal (gaCosh A) ≠ 0) :
    gaSinh A * mvInv (gaCosh A) = mvInv (gaCosh A) * gaSinh A :=
  commute_mul_inv_comm (gaSinh_commute_gaCosh A) (mvInv_mul p q hpq hdet) (mul_mvInv p q hpq hdet)
theorem gaTanh_mul_gaCosh {p q : ℕ} (hpq : p + q = 3)
    {A : CliffordAlgebra (realCliffordForm p q)} (hdet : mvDetReal (gaCosh A) ≠ 0) :
    gaTanh A * gaCosh A = gaSinh A := by
  rw [gaTanh_def, mul_assoc, mvInv_mul p q hpq hdet, mul_one]

/-! ### 4. Real GA Trigonometric Functions in `Cl(3, 0)` and `Cl(1, 2)` (`Eqs. (7.2), (7.4)`) -/

theorem pseudoscalarI_sq_neg_one {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) :
    pseudoscalarI p q hpq * pseudoscalarI p q hpq = -1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [pseudoscalarI_sq, sigWeight_30.1, sigWeight_30.2.1, sigWeight_30.2.2]; norm_num
  · rw [pseudoscalarI_sq, sigWeight_12.1, sigWeight_12.2.1, sigWeight_12.2.2]; norm_num
theorem pseudoscalarI_sq_one {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 0 ∧ q = 3) ∨ (p = 2 ∧ q = 1)) :
    pseudoscalarI p q hpq * pseudoscalarI p q hpq = 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [pseudoscalarI_sq, sigWeight_03.1, sigWeight_03.2.1, sigWeight_03.2.2]; norm_num
  · rw [pseudoscalarI_sq, sigWeight_21.1, sigWeight_21.2.1, sigWeight_21.2.2]; norm_num

/-- Real GA sine `sin A = (I / 2) * (exp (-I A) - exp (I A))` in `Cl(3, 0)`/`Cl(1, 2)`. -/
noncomputable def gaSin (p q : ℕ) (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  ((1 / 2 : ℝ) • pseudoscalarI p q hpq) *
    (NormedSpace.exp (-(pseudoscalarI p q hpq * A)) -
      NormedSpace.exp (pseudoscalarI p q hpq * A))
theorem gaSin_def (p q : ℕ) (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin p q hpq A = ((1 / 2 : ℝ) • pseudoscalarI p q hpq) *
      (NormedSpace.exp (-(pseudoscalarI p q hpq * A)) -
        NormedSpace.exp (pseudoscalarI p q hpq * A)) := by unfold gaSin; rfl
/-- Real GA cosine `cos A = (1 / 2) * (exp (-I A) + exp (I A))` in `Cl(3, 0)`/`Cl(1, 2)`. -/
noncomputable def gaCos (p q : ℕ) (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (NormedSpace.exp (-(pseudoscalarI p q hpq * A)) +
    NormedSpace.exp (pseudoscalarI p q hpq * A))
theorem gaCos_def (p q : ℕ) (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCos p q hpq A = (1 / 2 : ℝ) • (NormedSpace.exp (-(pseudoscalarI p q hpq * A)) +
      NormedSpace.exp (pseudoscalarI p q hpq * A)) := by unfold gaCos; rfl

theorem gaSin_eq_ofScalarsSum {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin p q hpq A = FormalMultilinearSeries.ofScalarsSum (gaSinCoeff ℝ) A := by
  have _ : CompleteSpace (CliffordAlgebra (realCliffordForm p q)) := FiniteDimensional.completeSpace
    ℝ _
  rw [gaSin_def]
  exact sin_exp_eq_ofScalarsSum (pseudoscalarI_commute p q hpq A) (pseudoscalarI_sq_neg_one hpq h)
theorem gaCos_eq_ofScalarsSum {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCos p q hpq A = FormalMultilinearSeries.ofScalarsSum (gaCosCoeff ℝ) A := by
  have _ : CompleteSpace (CliffordAlgebra (realCliffordForm p q)) := FiniteDimensional.completeSpace
    ℝ _
  rw [gaCos_def]
  exact cos_exp_eq_ofScalarsSum (pseudoscalarI_commute p q hpq A) (pseudoscalarI_sq_neg_one hpq h)

/-- `sin A` and `cos A` commute in any 3D real Clifford algebra (`Section 7`). -/
theorem gaSin_commute_gaCos {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) : Commute (gaSin p q hpq A) (gaCos p q hpq A) := by
  let I := pseudoscalarI p q hpq
  have h1 := (pseudoscalarI_commute p q hpq (-(I * A))).exp_right
  have h2 := (pseudoscalarI_commute p q hpq (I * A)).exp_right
  have h3 : Commute (NormedSpace.exp (-(I * A))) (NormedSpace.exp (I * A)) :=
    ((Commute.refl (I * A)).neg_left).exp
  rw [gaSin_def, gaCos_def]
  exact (((h1.add_right h2).smul_left (1 / 2 : ℝ)).mul_left
    (((Commute.refl _).add_right h3).sub_left (h3.symm.add_right (Commute.refl _)))).smul_right _

private lemma gaSin_sq_eq {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin p q hpq A ^ 2 = -(1 / 4 : ℝ) •
      ((NormedSpace.exp (-(pseudoscalarI p q hpq * A)) -
        NormedSpace.exp (pseudoscalarI p q hpq * A)) ^ 2) := by
  let I := pseudoscalarI p q hpq
  let d := NormedSpace.exp (-(I * A)) - NormedSpace.exp (I * A)
  have hcomm : Commute I d :=
    (pseudoscalarI_commute p q hpq _).sub_right (pseudoscalarI_commute p q hpq _)
  rw [gaSin_def, sq, sq]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [← mul_assoc d I d, ← hcomm.eq, mul_assoc, ← mul_assoc I I, pseudoscalarI_sq_neg_one hpq h,
    neg_one_mul, smul_neg, neg_smul]; norm_num [I, d]

/-- Pythagorean identity `cos^2 A + sin^2 A = 1` in `Cl(3, 0)` and `Cl(1, 2)` (`Eq. (7.4)`). -/
theorem gaCos_sq_add_gaSin_sq {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCos p q hpq A ^ 2 + gaSin p q hpq A ^ 2 = 1 := by
  set ep := NormedSpace.exp (pseudoscalarI p q hpq * A)
  set em := NormedSpace.exp (-(pseudoscalarI p q hpq * A))
  have hlr : ep * em = 1 := exp_mul_exp_neg_clifford _
  have hrl : em * ep = 1 := exp_neg_mul_exp_clifford _
  rw [gaCos_def, gaSin_sq_eq hpq h, sq, sq, smul_mul_smul_comm, neg_smul, ← sub_eq_add_neg,
    show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, ← smul_sub,
    show (em + ep) * (em + ep) - (em - ep) * (em - ep) = (4 : ℝ) • (1 : _) by
      simp only [add_mul, mul_add, sub_mul, mul_sub, hlr, hrl]; module, smul_smul]
  norm_num

/-- Double-angle identity `sin (2 * A) = 2 * sin A * cos A` (`Eq. (7.4)`). -/
theorem gaSin_two_mul {p q : ℕ} (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin p q hpq (2 * A) = 2 * gaSin p q hpq A * gaCos p q hpq A := by
  let I := pseudoscalarI p q hpq
  rw [gaSin_def, gaSin_def, gaCos_def, show I * (2 * A) = 2 * (I * A) by rw [two_mul, mul_add,
    ← two_mul], exp_two_mul_real, exp_neg_two_mul_real, mul_assoc, two_mul (_ * _), ← two_smul ℝ]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [show (2 : ℝ) * ((1 / 2) * (1 / 2)) = 1 / 2 by norm_num,
    sub_mul_add_eq (exp_neg_mul_exp_clifford (I * A)) (exp_mul_exp_neg_clifford (I * A))]

/-- Commuted double-angle identity `sin (2 * A) = 2 * cos A * sin A` (`Eq. (7.4)`). -/
theorem gaSin_two_mul_comm {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin p q hpq (2 * A) = 2 * gaCos p q hpq A * gaSin p q hpq A := by
  rw [gaSin_two_mul, mul_assoc, (gaSin_commute_gaCos hpq A).eq, ← mul_assoc]

/-- Double-angle identity `cos (2 * A) = cos^2 A - sin^2 A` (`Eq. (7.4)`). -/
theorem gaCos_two_mul {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCos p q hpq (2 * A) = gaCos p q hpq A ^ 2 - gaSin p q hpq A ^ 2 := by
  let I := pseudoscalarI p q hpq
  rw [gaCos_def, gaCos_def, gaSin_sq_eq hpq h, show I * (2 * A) = 2 * (I * A) by rw [two_mul,
    mul_add, ← two_mul], exp_two_mul_real, exp_neg_two_mul_real, sq, sq, smul_mul_smul_comm,
    neg_smul, sub_neg_eq_add, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, ← smul_add,
    add_sq_add_sub_sq (exp_neg_mul_exp_clifford (I * A)) (exp_mul_exp_neg_clifford (I * A)),
    smul_smul]
  norm_num

/-- Real geometric algebra tangent `tan A = sin A * (cos A)⁻¹` in `Cl(3, 0)` and `Cl(1, 2)`. -/
noncomputable def gaTan (p q : ℕ) (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  gaSin p q hpq A * mvInv (gaCos p q hpq A)
theorem gaTan_def (p q : ℕ) (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaTan p q hpq A = gaSin p q hpq A * mvInv (gaCos p q hpq A) := by unfold gaTan; rfl
theorem gaTan_eq_comm {p q : ℕ} (hpq : p + q = 3)
    {A : CliffordAlgebra (realCliffordForm p q)} (hdet : mvDetReal (gaCos p q hpq A) ≠ 0) :
    gaSin p q hpq A * mvInv (gaCos p q hpq A) = mvInv (gaCos p q hpq A) * gaSin p q hpq A :=
  commute_mul_inv_comm (gaSin_commute_gaCos hpq A) (mvInv_mul p q hpq hdet) (mul_mvInv p q hpq hdet)
theorem gaTan_mul_gaCos {p q : ℕ} (hpq : p + q = 3)
    {A : CliffordAlgebra (realCliffordForm p q)} (hdet : mvDetReal (gaCos p q hpq A) ≠ 0) :
    gaTan p q hpq A * gaCos p q hpq A = gaSin p q hpq A := by
  rw [gaTan_def, mul_assoc, mvInv_mul p q hpq hdet, mul_one]

/-! ### 5. Complexified Clifford Algebras and Complexified Identities (`Eqs. (7.1)–(7.2)`) -/

/-- Complexified quadratic form on `ℂ^(p + q)` extending `realCliffordForm p q`. -/
noncomputable def complexCliffordForm (p q : ℕ) : QuadraticForm ℂ (Fin (p + q) → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ fun i => (realCliffordWeight p q i : ℂ)
theorem complexCliffordForm_def (p q : ℕ) :
    complexCliffordForm p q =
      QuadraticMap.weightedSumSquares ℂ fun i => (realCliffordWeight p q i : ℂ) := by
  unfold complexCliffordForm; rfl

/-- Isometry equivalence `(realCliffordForm p q).baseChange ℂ ≃qᵢ complexCliffordForm p q`. -/
noncomputable def complexCliffordBaseChangeIso (p q : ℕ) :
    ((realCliffordForm p q).baseChange ℂ).IsometryEquiv (complexCliffordForm p q) where
  toLinearEquiv := TensorProduct.piScalarRight ℝ ℂ ℂ (Fin (p + q))
  map_app' x := by
    change complexCliffordForm p q (TensorProduct.piScalarRight ℝ ℂ ℂ (Fin (p + q)) x) =
      (realCliffordForm p q).baseChange ℂ x
    simpa only [realCliffordForm_def, complexCliffordForm_def, Complex.coe_algebraMap,
      QuadraticForm.baseChangeWeightedSumSquares_apply, TensorProduct.piScalarRight_apply] using
      (QuadraticForm.baseChangeWeightedSumSquares (A := ℂ) (realCliffordWeight p q)).map_app x

/-- Canonical `ℝ`-algebra embedding `Cl(p, q) →ₐ[ℝ] CliffordAlgebra (complexCliffordForm p q)`. -/
noncomputable def realToComplexClifford (p q : ℕ) :
    CliffordAlgebra (realCliffordForm p q) →ₐ[ℝ] CliffordAlgebra (complexCliffordForm p q) :=
  ((equivOfIsometry (complexCliffordBaseChangeIso p q)).toAlgHom.restrictScalars ℝ).comp
    (ofBaseChangeAux ℂ (realCliffordForm p q))

theorem realToComplexClifford_ι (p q : ℕ) (v : Fin (p + q) → ℝ) :
    realToComplexClifford p q (ι (realCliffordForm p q) v) =
      ι (complexCliffordForm p q) (fun i => (v i : ℂ)) := by
  change equivOfIsometry (complexCliffordBaseChangeIso p q)
      (ofBaseChangeAux ℂ (realCliffordForm p q) (ι (realCliffordForm p q) v)) = _
  rw [ofBaseChangeAux_ι, equivOfIsometry_apply, map_apply_ι]; congr 1
  change (TensorProduct.piScalarRight ℝ ℂ ℂ (Fin (p + q))) (1 ⊗ₜ[ℝ] v) = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]; ext i; simp
theorem realToComplexClifford_exp {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    realToComplexClifford p q (NormedSpace.exp A) =
      NormedSpace.exp (realToComplexClifford p q A) := by
  have _ : NormedAlgebra ℚ (CliffordAlgebra (complexCliffordForm p q)) := .restrictScalars ℚ ℝ _
  exact map_exp_algHom (realToComplexClifford p q) A

/-- Lifted pseudoscalar `I ∈ CliffordAlgebra (complexCliffordForm p q)` (`p + q = 3`). -/
noncomputable def pseudoscalarIC (p q : ℕ) (hpq : p + q = 3) :
    CliffordAlgebra (complexCliffordForm p q) :=
  realToComplexClifford p q (pseudoscalarI p q hpq)
theorem pseudoscalarIC_def (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarIC p q hpq = realToComplexClifford p q (pseudoscalarI p q hpq) := by
  unfold pseudoscalarIC; rfl
theorem pseudoscalarIC_sq_neg_one {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) :
    pseudoscalarIC p q hpq * pseudoscalarIC p q hpq = -1 := by
  rw [pseudoscalarIC_def, ← map_mul, pseudoscalarI_sq_neg_one hpq h, map_neg, map_one]
theorem pseudoscalarIC_sq_one {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 0 ∧ q = 3) ∨ (p = 2 ∧ q = 1)) :
    pseudoscalarIC p q hpq * pseudoscalarIC p q hpq = 1 := by
  rw [pseudoscalarIC_def, ← map_mul, pseudoscalarI_sq_one hpq h, map_one]
theorem I_smul_pseudoscalarIC_sq {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 0 ∧ q = 3) ∨ (p = 2 ∧ q = 1)) :
    (Complex.I • pseudoscalarIC p q hpq) * (Complex.I • pseudoscalarIC p q hpq) = -1 := by
  rw [smul_mul_smul_comm, Complex.I_mul_I, pseudoscalarIC_sq_one hpq h, neg_one_smul]

theorem pseudoscalarIC_commute {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (complexCliffordForm p q)) : Commute (pseudoscalarIC p q hpq) A := by
  induction A using CliffordAlgebra.induction with
  | algebraMap z => exact (Algebra.commutes z (pseudoscalarIC p q hpq)).symm
  | ι v =>
      rw [show v = ∑ i : Fin (p + q), v i • Pi.single i (1 : ℂ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum (ι (complexCliffordForm p q))]
      refine Commute.sum_right _ _ _ fun i _ => ?_; rw [map_smul]; refine Commute.smul_right ?_ _
      have hi : ι (complexCliffordForm p q) (Pi.single i (1 : ℂ)) =
          realToComplexClifford p q (ι (realCliffordForm p q) (Pi.single i (1 : ℝ))) := by
        rw [realToComplexClifford_ι]; congr 1; ext j; by_cases hji : j = i <;> simp [hji]
      rw [hi, pseudoscalarIC_def]
      exact (pseudoscalarI_commute p q hpq _).map (realToComplexClifford p q)
  | add x y hx hy => exact hx.add_right hy
  | mul x y hx hy => exact hx.mul_right hy

/-- Complexified GA hyperbolic sine `sinh A` (`Eq. (7.3)`). -/
noncomputable def gaSinhC {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    CliffordAlgebra (complexCliffordForm p q) :=
  (1 / 2 : ℂ) • (NormedSpace.exp A - NormedSpace.exp (-A))
theorem gaSinhC_def {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaSinhC A = (1 / 2 : ℂ) • (NormedSpace.exp A - NormedSpace.exp (-A)) := by
  unfold gaSinhC; rfl
/-- Complexified GA hyperbolic cosine `cosh A` (`Eq. (7.3)`). -/
noncomputable def gaCoshC {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    CliffordAlgebra (complexCliffordForm p q) :=
  (1 / 2 : ℂ) • (NormedSpace.exp A + NormedSpace.exp (-A))
theorem gaCoshC_def {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaCoshC A = (1 / 2 : ℂ) • (NormedSpace.exp A + NormedSpace.exp (-A)) := by
  unfold gaCoshC; rfl
/-- Complexified GA sine `sin A = (i / 2) * (exp (-i A) - exp (i A))` (`Section 7`). -/
noncomputable def gaSinC {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    CliffordAlgebra (complexCliffordForm p q) :=
  ((1 / 2 : ℂ) * Complex.I) •
    (NormedSpace.exp (-(Complex.I • A)) - NormedSpace.exp (Complex.I • A))
theorem gaSinC_def {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaSinC A = ((1 / 2 : ℂ) * Complex.I) •
      (NormedSpace.exp (-(Complex.I • A)) - NormedSpace.exp (Complex.I • A)) := by
  unfold gaSinC; rfl
/-- Complexified GA cosine `cos A = (1 / 2) * (exp (-i A) + exp (i A))` (`Section 7`). -/
noncomputable def gaCosC {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    CliffordAlgebra (complexCliffordForm p q) :=
  (1 / 2 : ℂ) • (NormedSpace.exp (-(Complex.I • A)) + NormedSpace.exp (Complex.I • A))
theorem gaCosC_def {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaCosC A =
      (1 / 2 : ℂ) • (NormedSpace.exp (-(Complex.I • A)) + NormedSpace.exp (Complex.I • A)) := by
  unfold gaCosC; rfl

theorem gaSinC_eq_ofScalarsSum {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaSinC A = FormalMultilinearSeries.ofScalarsSum (gaSinCoeff ℂ) A := by
  have _ : CompleteSpace (CliffordAlgebra (complexCliffordForm p q)) :=
    FiniteDimensional.completeSpace ℝ _
  have h := sin_exp_eq_ofScalarsSum (𝕜 := ℂ)
    (J := Complex.I • (1 : CliffordAlgebra (complexCliffordForm p q)))
    (Commute.smul_left (Commute.one_left A) Complex.I)
    (by rw [smul_mul_smul_comm, one_mul, Complex.I_mul_I, neg_one_smul])
  rw [gaSinC_def, mul_smul]; simpa only [smul_mul_assoc, one_mul] using h
theorem gaCosC_eq_ofScalarsSum {p q : ℕ} (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaCosC A = FormalMultilinearSeries.ofScalarsSum (gaCosCoeff ℂ) A := by
  have _ : CompleteSpace (CliffordAlgebra (complexCliffordForm p q)) :=
    FiniteDimensional.completeSpace ℝ _
  have h := cos_exp_eq_ofScalarsSum (𝕜 := ℂ)
    (J := Complex.I • (1 : CliffordAlgebra (complexCliffordForm p q)))
    (Commute.smul_left (Commute.one_left A) Complex.I)
    (by rw [smul_mul_smul_comm, one_mul, Complex.I_mul_I, neg_one_smul])
  simpa only [gaCosC_def, smul_mul_assoc, one_mul] using h

/-- Hyperbolic-trigonometric link `cosh (I A) = cos (i I A)` (`Eq. (7.1)`). -/
theorem gaCoshC_I_mul {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaCoshC (pseudoscalarIC p q hpq * A) = gaCosC (Complex.I • pseudoscalarIC p q hpq * A) := by
  rw [gaCoshC_def, gaCosC_def, smul_mul_assoc, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
/-- Hyperbolic-trigonometric link `sinh (I A) = -i sin (i I A)` (`Eq. (7.1)`). -/
theorem gaSinhC_I_mul {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaSinhC (pseudoscalarIC p q hpq * A) =
      (-Complex.I) • gaSinC (Complex.I • pseudoscalarIC p q hpq * A) := by
  rw [gaSinhC_def, gaSinC_def, smul_mul_assoc, smul_smul (Complex.I), Complex.I_mul_I,
    neg_one_smul, neg_neg, smul_smul]
  congr 1; rw [mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]

private lemma gaSinC_eq_of_commute_sq_neg_one {p q : ℕ}
    {J A : CliffordAlgebra (complexCliffordForm p q)} (hcomm : Commute J A) (hJ : J * J = -1) :
    gaSinC A = ((1 / 2 : ℂ) • J) * (NormedSpace.exp (-(J * A)) - NormedSpace.exp (J * A)) := by
  have _ : CompleteSpace (CliffordAlgebra (complexCliffordForm p q)) :=
    FiniteDimensional.completeSpace ℝ _
  rw [gaSinC_eq_ofScalarsSum]; exact (sin_exp_eq_ofScalarsSum hcomm hJ).symm
private lemma gaCosC_eq_of_commute_sq_neg_one {p q : ℕ}
    {J A : CliffordAlgebra (complexCliffordForm p q)} (hcomm : Commute J A) (hJ : J * J = -1) :
    gaCosC A = (1 / 2 : ℂ) • (NormedSpace.exp (-(J * A)) + NormedSpace.exp (J * A)) := by
  have _ : CompleteSpace (CliffordAlgebra (complexCliffordForm p q)) :=
    FiniteDimensional.completeSpace ℝ _
  rw [gaCosC_eq_ofScalarsSum]; exact (cos_exp_eq_ofScalarsSum hcomm hJ).symm

/-- Complexified `sin A` in `Cl(3, 0)` and `Cl(1, 2)` (`Eq. (7.2)`). -/
theorem gaSinC_eq_cl30_cl12 {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaSinC A = ((1 / 2 : ℂ) • pseudoscalarIC p q hpq) *
      (NormedSpace.exp (-(pseudoscalarIC p q hpq * A)) -
        NormedSpace.exp (pseudoscalarIC p q hpq * A)) :=
  gaSinC_eq_of_commute_sq_neg_one (pseudoscalarIC_commute hpq A) (pseudoscalarIC_sq_neg_one hpq h)
/-- Complexified `cos A` in `Cl(3, 0)` and `Cl(1, 2)` (`Eq. (7.2)`). -/
theorem gaCosC_eq_cl30_cl12 {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaCosC A = (1 / 2 : ℂ) •
      (NormedSpace.exp (-(pseudoscalarIC p q hpq * A)) +
        NormedSpace.exp (pseudoscalarIC p q hpq * A)) :=
  gaCosC_eq_of_commute_sq_neg_one (pseudoscalarIC_commute hpq A) (pseudoscalarIC_sq_neg_one hpq h)
/-- Repaired `Eq. (7.2)` for `sin A` in complexified `Cl(0, 3)` and `Cl(2, 1)`: the printed
prefactor `i / 2` in `expdim3D.tex` omits `I` and is corrected here to `(i I) / 2`. -/
theorem gaSinC_eq_cl03_cl21 {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 0 ∧ q = 3) ∨ (p = 2 ∧ q = 1)) (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaSinC A = ((1 / 2 : ℂ) • (Complex.I • pseudoscalarIC p q hpq)) *
      (NormedSpace.exp (-(Complex.I • pseudoscalarIC p q hpq * A)) -
        NormedSpace.exp (Complex.I • pseudoscalarIC p q hpq * A)) :=
  gaSinC_eq_of_commute_sq_neg_one ((pseudoscalarIC_commute hpq A).smul_left Complex.I)
    (I_smul_pseudoscalarIC_sq hpq h)
/-- Complexified `cos A` in `Cl(0, 3)` and `Cl(2, 1)` (`Eq. (7.2)`). -/
theorem gaCosC_eq_cl03_cl21 {p q : ℕ} (hpq : p + q = 3)
    (h : (p = 0 ∧ q = 3) ∨ (p = 2 ∧ q = 1)) (A : CliffordAlgebra (complexCliffordForm p q)) :
    gaCosC A = (1 / 2 : ℂ) •
      (NormedSpace.exp (-(Complex.I • pseudoscalarIC p q hpq * A)) +
        NormedSpace.exp (Complex.I • pseudoscalarIC p q hpq * A)) :=
  gaCosC_eq_of_commute_sq_neg_one ((pseudoscalarIC_commute hpq A).smul_left Complex.I)
    (I_smul_pseudoscalarIC_sq hpq h)

end Papers.arxiv_2104_01905
