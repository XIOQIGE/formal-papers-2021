module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahia Shabara, C. Emre Koksal, Eylem Ekici,
   "How Long to Estimate Sparse MIMO Channels", arXiv:2101.07287 (v1),
   https://arxiv.org/abs/2101.07287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07287.SystemModel
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kronecker-Structured MIMO Measurement Lower Bound

This module formalizes Section IV up to Section IV-A (`text/lowerBound.tex:1-242`) and Appendix A
(`text/RIP_KP.tex:1-92`) of Yahia Shabara, C. Emre Koksal, and Eylem Ekici,
*"How Long to Estimate Sparse MIMO Channels"*, `arXiv:2101.07287v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_07287.unstructured_rip_lower_bound_real`,
  `Papers.arxiv_2101_07287.unstructured_rip_lower_bound_complex`,
  `Papers.arxiv_2101_07287.unstructured_bound_log_split`: unstructured compressed-sensing
  measurement lower bounds on `(m_t * m_r) × (n_t * n_r)` matrices and the additive logarithm
  decomposition (``).
- `Papers.arxiv_2101_07287.ripFeasibleSet`,
  `Papers.arxiv_2101_07287.optMeasurementLength`,
  `Papers.arxiv_2101_07287.lemma_nonDecDelta`: the RIP feasible set `ℱ_δ`, the Optimum
  Measurement Length `μ_a(n, k, δ)` solving Problem P1, and its antitone dependence on `δ`
  (Lemma 3, ``).
- `Papers.arxiv_2101_07287.hasRIPWith_kronecker_comm`,
  `Papers.arxiv_2101_07287.ripConstant_kronecker_comm`,
  `Papers.arxiv_2101_07287.lemma_rip_kronecker`,
  `Papers.arxiv_2101_07287.lemma_rip_kronecker_of_unitCol`,
  `Papers.arxiv_2101_07287.exists_unnormalized_kronecker_ripConstant_lt_max`: Kronecker-factor
  RIP constant bound `max(δ_a, δ_b) ≤ δ_{A ⊗ B}` (Lemma 4, ``),
  its unit-column specialization, and a `1 × 1` counterexample when symmetric tightest RIP
  bounds are dropped.
- `Papers.arxiv_2101_07287.lt_spark_factors_of_kronecker_hasRIPWith`,
  `Papers.arxiv_2101_07287.exists_rescaled_factors_hasRIPWith_of_kronecker`: spark preservation
  and rescaled factor `k`-RIP extraction from `(A ⊗ₖ B).HasRIPWith k δ`.
- `Papers.arxiv_2101_07287.generalized_mimo_measurement_lower_bound`,
  `Papers.arxiv_2101_07287.generalized_mimo_measurement_lower_bound_of_isSymmetricRIP`,
  `Papers.arxiv_2101_07287.txBlockMatrix_conj_hasRIPWith_iff`: generalized product lower bound
  `μ_a(n_t, k, δ) * μ_a(n_r, k, δ) ≤ m_t * m_r` (``) and complex-conjugation
  invariance of `M_t`.
- `Papers.arxiv_2101_07287.optMeasurementLength_davenport_lower_bound`,
  `Papers.arxiv_2101_07287.half_log_div_le_log_div_twoMul`,
  `Papers.arxiv_2101_07287.thm_main_specific_explicit`,
  `Papers.arxiv_2101_07287.thm_main_specific`,
  `Papers.arxiv_2101_07287.thm_main_specific_omega`,
  `Papers.arxiv_2101_07287.exists_mimo_rip_witness_thm_main_specific`: finite-sample and
  asymptotic `Ω(k^2 log(n_t / k) log(n_r / k))` MIMO measurement lower bounds
  (Theorem 5, ``, ``) and a strictly compressive
  joint non-vacuity witness.

## Source correspondence

- `text/lowerBound.tex:1-19` (``): `unstructured_rip_lower_bound_real`,
  `unstructured_rip_lower_bound_complex`, `unstructured_bound_log_split`.
- `text/lowerBound.tex:62-96` (`P1`, ``): `ripFeasibleSet`,
  `ripFeasibleSet_subset_of_le`, `optMeasurementLength`,
  `exists_mem_ripFeasibleSet_optMeasurementLength`, `optMeasurementLength_le_of_hasRIPWith`,
  `optMeasurementLength_le_dim`, `optMeasurementLength_zero_order`, `lemma_nonDecDelta`.
- `text/lowerBound.tex:104-141` and `text/RIP_KP.tex:1-92` (``,
  ``, ``): `hasRIPWith_kronecker_comm`, `ripConstant_kronecker_comm`,
  `lemma_rip_kronecker`, `lemma_rip_kronecker_of_unitCol`,
  `exists_unnormalized_kronecker_ripConstant_lt_max`.
- `text/lowerBound.tex:143-197` (``):
  `lt_spark_factors_of_kronecker_hasRIPWith`,
  `exists_rescaled_factors_hasRIPWith_of_kronecker`,
  `generalized_mimo_measurement_lower_bound`,
  `generalized_mimo_measurement_lower_bound_of_isSymmetricRIP`,
  `txBlockMatrix_conj_hasRIPWith_iff`, `txBlockMatrix_conj_ripConstant`.
- `text/lowerBound.tex:203-242` (``, ``):
  `optMeasurementLength_davenport_lower_bound`, `half_log_div_le_log_div_twoMul`,
  `thm_main_specific_explicit`, `thm_main_specific`, `thm_main_specific_omega`,
  `exists_mimo_rip_witness_thm_main_specific`.

## Formalization Notes

- As documented in `SystemModel.lean` and `README.md#formalization-notes`,
  `text/lowerBound.tex:3-10` and `216-227`
  correctly invoke Davenport's volumetric RIP bound at sparsity order `2 * k` (repairing the
  order-`k` typo in `text/CS.tex:61-69`), which is reflected via `thm_davenport_bound_real` and
  `thm_davenport_bound_complex`.
-/

public section

namespace Papers.arxiv_2101_07287

open Asymptotics Filter Finset Matrix
open scoped Kronecker Matrix

/-! ### Unstructured Compressed-Sensing Measurement Bound -/

/-- Any real sensing matrix indexed by `(Fin m_t × Fin m_r) × (Fin n_t × Fin n_r)` satisfying
the Restricted Isometry Property of order `2 * k` with constant `δ ∈ (0, 1)` obeys the
unstructured volumetric lower bound `c_δ * (2 * k) * log((n_t * n_r) / (2 * k)) ≤ m_t * m_r`. -/
theorem unstructured_rip_lower_bound_real {m_t m_r n_t n_r k : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (G : Matrix (Fin m_t × Fin m_r) (Fin n_t × Fin n_r) ℝ)
    (hG : G.HasRIPWith (2 * k) δ) :
    Matrix.davenportConst δ * (2 * (k : ℝ)) *
      Real.log (((n_t * n_r : ℕ) : ℝ) / (2 * (k : ℝ))) ≤ ((m_t * m_r : ℕ) : ℝ) := by
  simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]
    using Matrix.davenport_twoMul_rip_lower_bound_real hδ.2 hG

/-- Any complex sensing matrix indexed by `(Fin m_t × Fin m_r) × (Fin n_t × Fin n_r)` satisfying
the Restricted Isometry Property of order `2 * k` with constant `δ ∈ (0, 1)` obeys the complex
unstructured volumetric lower bound `c_δ * k * log((n_t * n_r) / (2 * k)) ≤ m_t * m_r`. -/
theorem unstructured_rip_lower_bound_complex {m_t m_r n_t n_r k : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (G : Matrix (Fin m_t × Fin m_r) (Fin n_t × Fin n_r) ℂ)
    (hG : G.HasRIPWith (2 * k) δ) :
    Matrix.davenportConst δ * (k : ℝ) *
      Real.log (((n_t * n_r : ℕ) : ℝ) / (2 * (k : ℝ))) ≤ ((m_t * m_r : ℕ) : ℝ) := by
  simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
    Matrix.davenport_twoMul_rip_lower_bound_complex hδ.2 hG

/-- Algebraic decomposition of the unstructured compressed-sensing lower bound into the sum of
transmit and receive logarithmic terms: for `1 ≤ n_t`, `1 ≤ n_r`, and `1 ≤ k`,
`c_δ * (2 * k) * log((n_t * n_r) / (2 * k)) =
  2 * c_δ * k * (log(n_t / √(2 * k)) + log(n_r / √(2 * k)))`. -/
theorem unstructured_bound_log_split {n_t n_r k : ℕ}
    (hnt : 1 ≤ n_t) (hnr : 1 ≤ n_r) (hk : 1 ≤ k) (δ : ℝ) :
    Matrix.davenportConst δ * (2 * (k : ℝ)) *
      Real.log (((n_t * n_r : ℕ) : ℝ) / (2 * (k : ℝ))) =
    2 * Matrix.davenportConst δ * (k : ℝ) *
      (Real.log ((n_t : ℝ) / Real.sqrt (2 * (k : ℝ))) +
        Real.log ((n_r : ℝ) / Real.sqrt (2 * (k : ℝ)))) := by
  have hnt_pos : (0 : ℝ) < n_t := Nat.cast_pos.mpr hnt
  have hnr_pos : (0 : ℝ) < n_r := Nat.cast_pos.mpr hnr
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.mpr h2k_pos
  have ha : (n_t : ℝ) / Real.sqrt (2 * (k : ℝ)) ≠ 0 := (div_pos hnt_pos hsqrt_pos).ne'
  have hb : (n_r : ℝ) / Real.sqrt (2 * (k : ℝ)) ≠ 0 := (div_pos hnr_pos hsqrt_pos).ne'
  have hprod : ((n_t * n_r : ℕ) : ℝ) / (2 * (k : ℝ)) =
      ((n_t : ℝ) / Real.sqrt (2 * (k : ℝ))) * ((n_r : ℝ) / Real.sqrt (2 * (k : ℝ))) := by
    rw [Nat.cast_mul, div_mul_div_comm, Real.mul_self_sqrt h2k_pos.le]
  rw [hprod, Real.log_mul ha hb]
  ring

/-! ### Optimum Measurement Length and Monotonicity in the RIP Constant -/

/-- Feasible set `ℱ_δ` of complex `m_a × n` matrices satisfying the Restricted Isometry Property
of order `k` with constant `δ`. -/
def ripFeasibleSet (m_a n k : ℕ) (δ : ℝ) : Set (Matrix (Fin m_a) (Fin n) ℂ) :=
  { M | M.HasRIPWith k δ }

/-- Defining equation for `ripFeasibleSet`. -/
theorem ripFeasibleSet_def (m_a n k : ℕ) (δ : ℝ) :
    ripFeasibleSet m_a n k δ = { M | M.HasRIPWith k δ } := by
  rfl

@[simp, grind =]
theorem mem_ripFeasibleSet_iff {m_a n k : ℕ} {δ : ℝ} {M : Matrix (Fin m_a) (Fin n) ℂ} :
    M ∈ ripFeasibleSet m_a n k δ ↔ M.HasRIPWith k δ := by
  rfl

/-- Increasing the RIP tolerance from `δ₂` to `δ₁ ≥ δ₂` enlarges the feasible set `ℱ_δ`. -/
theorem ripFeasibleSet_subset_of_le {m_a n k : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₂ ≤ δ₁) :
    ripFeasibleSet m_a n k δ₂ ⊆ ripFeasibleSet m_a n k δ₁ :=
  fun _ hM ↦ Matrix.hasRIPWith_mono_const hδ hM

/-- Optimum Measurement Length `μ_a(n, k, δ)` for arbitrary complex sensing matrices: the minimum
number of rows `m_a : ℕ` for which `ripFeasibleSet m_a n k δ` is nonempty. -/
noncomputable def optMeasurementLength (n k : ℕ) (δ : ℝ) : ℕ :=
  sInf { m_a : ℕ | (ripFeasibleSet m_a n k δ).Nonempty }

/-- Defining equation for `optMeasurementLength`. -/
theorem optMeasurementLength_def (n k : ℕ) (δ : ℝ) :
    optMeasurementLength n k δ = sInf { m_a : ℕ | (ripFeasibleSet m_a n k δ).Nonempty } := by
  rfl

/-- For every `δ ≥ 0`, the Optimum Measurement Length `optMeasurementLength n k δ` is attained by
some feasible complex sensing matrix `M ∈ ripFeasibleSet (optMeasurementLength n k δ) n k δ`. -/
theorem exists_mem_ripFeasibleSet_optMeasurementLength {n k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (ripFeasibleSet (optMeasurementLength n k δ) n k δ).Nonempty := by
  rw [optMeasurementLength_def]
  exact Nat.sInf_mem (s := { m_a : ℕ | (ripFeasibleSet m_a n k δ).Nonempty })
    ⟨n, ⟨(1 : Matrix (Fin n) (Fin n) ℂ), Matrix.hasRIPWith_one hδ⟩⟩

/-- Every complex `m_a × n` matrix satisfying `HasRIPWith k δ` has row count at least
`optMeasurementLength n k δ`. -/
theorem optMeasurementLength_le_of_hasRIPWith {m_a n k : ℕ} {δ : ℝ}
    {M : Matrix (Fin m_a) (Fin n) ℂ} (hM : M.HasRIPWith k δ) :
    optMeasurementLength n k δ ≤ m_a := by
  rw [optMeasurementLength_def]
  exact Nat.sInf_le ⟨M, hM⟩

/-- The Optimum Measurement Length never exceeds the ambient vector dimension `n` when `δ ≥ 0`,
as witnessed by the `n × n` identity matrix. -/
theorem optMeasurementLength_le_dim {n k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    optMeasurementLength n k δ ≤ n :=
  optMeasurementLength_le_of_hasRIPWith
    (Matrix.hasRIPWith_one (𝕜 := ℂ) (n := Fin n) (k := k) hδ)

@[simp]
theorem optMeasurementLength_zero_order (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    optMeasurementLength n 0 δ = 0 :=
  Nat.eq_zero_of_le_zero (optMeasurementLength_le_of_hasRIPWith
    (Matrix.hasRIPWith_zero (0 : Matrix (Fin 0) (Fin n) ℂ) hδ))

/-- Monotonicity of Optimum Measurement Length in the RIP constant: for `0 ≤ δ₂ ≤ δ₁`,
`optMeasurementLength n k δ₁ ≤ optMeasurementLength n k δ₂`. -/
theorem lemma_nonDecDelta {n k : ℕ} {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂) (hδ : δ₂ ≤ δ₁) :
    optMeasurementLength n k δ₁ ≤ optMeasurementLength n k δ₂ := by
  obtain ⟨M, hM⟩ := exists_mem_ripFeasibleSet_optMeasurementLength (n := n) (k := k) hδ₂
  exact optMeasurementLength_le_of_hasRIPWith (ripFeasibleSet_subset_of_le hδ hM)

/-! ### Restricted Isometry Constants of Kronecker Products -/

/-- Single-block sparse embedding `x_c^{(b)} : n_a × n_b → 𝕜` placing `b : n_b → 𝕜` in block
`i₀ : n_a` and `0` in all other blocks. -/
private def firstBlockEmbed {𝕜 n_a n_b : Type*} [Zero 𝕜] [DecidableEq n_a]
    (i₀ : n_a) (b : n_b → 𝕜) : n_a × n_b → 𝕜 :=
  fun pq ↦ if pq.1 = i₀ then b pq.2 else 0

private lemma firstBlockEmbed_eq_single_mul {𝕜 n_a n_b : Type*} [MulZeroOneClass 𝕜]
    [DecidableEq n_a] (i₀ : n_a) (b : n_b → 𝕜) :
    firstBlockEmbed i₀ b = fun pq ↦ (Pi.single i₀ (1 : 𝕜) : n_a → 𝕜) pq.1 * b pq.2 := by
  ext ⟨p, q⟩
  by_cases hp : p = i₀ <;> simp [firstBlockEmbed, hp]

private lemma ncard_support_firstBlockEmbed {𝕜 n_a n_b : Type*} [Zero 𝕜] [DecidableEq n_a]
    (i₀ : n_a) (b : n_b → 𝕜) :
    (Function.support (firstBlockEmbed i₀ b)).ncard = (Function.support b).ncard := by
  have hsupp : Function.support (firstBlockEmbed i₀ b) =
      (fun j : n_b ↦ (i₀, j)) '' Function.support b := by
    ext ⟨p, q⟩
    simp only [Function.mem_support, firstBlockEmbed, Set.mem_image, Prod.mk.injEq]
    constructor
    · intro hne
      by_cases hp : p = i₀
      · subst hp
        exact ⟨q, by simpa using hne, rfl, rfl⟩
      · simp [hp] at hne
    · rintro ⟨j, hj, rfl, rfl⟩
      simpa using hj
  rw [hsupp, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]

private lemma sum_norm_sq_firstBlockEmbed {𝕜 n_a n_b : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype n_a] [Fintype n_b] [DecidableEq n_a] (i₀ : n_a) (b : n_b → 𝕜) :
    (∑ pq : n_a × n_b, ‖firstBlockEmbed i₀ b pq‖ ^ 2) = ∑ j : n_b, ‖b j‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
  · intro p _ hp
    simp [firstBlockEmbed, hp]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))
  · simp [firstBlockEmbed]

private lemma sum_norm_sq_kronecker_mulVec_firstBlockEmbed {𝕜 m_a n_a m_b n_b : Type*}
    [RCLike 𝕜] [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b] [DecidableEq n_a]
    (A : Matrix m_a n_a 𝕜) (B : Matrix m_b n_b 𝕜) (i₀ : n_a) (b : n_b → 𝕜) :
    (∑ rs : m_a × m_b, ‖((A ⊗ₖ B) *ᵥ firstBlockEmbed i₀ b) rs‖ ^ 2) =
      (∑ r : m_a, ‖A r i₀‖ ^ 2) * (∑ s : m_b, ‖(B *ᵥ b) s‖ ^ 2) := by
  have hmul : (A ⊗ₖ B) *ᵥ firstBlockEmbed i₀ b =
      fun rs : m_a × m_b ↦ A rs.1 i₀ * (B *ᵥ b) rs.2 := by
    rw [firstBlockEmbed_eq_single_mul, Matrix.kronecker_mulVec_mul]
    ext rs
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  rw [hmul, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [norm_mul, mul_pow]

/-- Permutation-matrix norm and sparsity invariance between `B ⊗ₖ A` and `A ⊗ₖ B` via
`Matrix.kroneckerComm`: writing `B ⊗ₖ A = P_ρ * (A ⊗ₖ B) * P_c`, the vector `P_c *ᵥ x_c` has the
same support size and Euclidean norm squared as `x_c`, and
`‖(B ⊗ₖ A) *ᵥ x_c‖_2^2 = ‖(A ⊗ₖ B) *ᵥ (P_c *ᵥ x_c)‖_2^2`. -/
private lemma kroneckerComm_norm_and_support {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    [DecidableEq n_a] [DecidableEq n_b]
    (A : Matrix m_a n_a 𝕜) (B : Matrix m_b n_b 𝕜) (x_c : n_b × n_a → 𝕜) :
    let P_c := Matrix.kroneckerComm 𝕜 n_a n_b
    (Function.support (P_c *ᵥ x_c)).ncard = (Function.support x_c).ncard ∧
    (∑ pq : n_a × n_b, ‖(P_c *ᵥ x_c) pq‖ ^ 2) = (∑ qp : n_b × n_a, ‖x_c qp‖ ^ 2) ∧
    (∑ sr : m_b × m_a, ‖((B ⊗ₖ A) *ᵥ x_c) sr‖ ^ 2) =
      (∑ rs : m_a × m_b, ‖((A ⊗ₖ B) *ᵥ (P_c *ᵥ x_c)) rs‖ ^ 2) := by
  intro P_c
  have hPc_vec : P_c *ᵥ x_c = x_c ∘ Equiv.prodComm n_a n_b :=
    Matrix.mulVec_kroneckerComm x_c
  refine ⟨?_, ?_, ?_⟩
  · rw [hPc_vec]
    have hsupp : Function.support (x_c ∘ Equiv.prodComm n_a n_b) =
        (Equiv.prodComm n_b n_a) '' Function.support x_c := by
      ext ⟨p, q⟩
      simp [Function.mem_support, Set.mem_image, Equiv.prodComm_apply, Prod.ext_iff, and_comm]
    rw [hsupp, Set.ncard_image_of_injective _ (Equiv.prodComm n_b n_a).injective]
  · rw [hPc_vec]
    exact Equiv.sum_comp (Equiv.prodComm n_a n_b) (fun qp ↦ ‖x_c qp‖ ^ 2)
  · classical
    have hBA : B ⊗ₖ A = Matrix.kroneckerComm 𝕜 m_b m_a * (A ⊗ₖ B) * P_c :=
      (Matrix.kroneckerComm_mul_kronecker_mul A B).symm
    have hmul : (B ⊗ₖ A) *ᵥ x_c =
        ((A ⊗ₖ B) *ᵥ (P_c *ᵥ x_c)) ∘ Equiv.prodComm m_b m_a := by
      rw [hBA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_kroneckerComm]
      rfl
    rw [hmul]
    exact Equiv.sum_comp (Equiv.prodComm m_b m_a)
      (fun rs ↦ ‖((A ⊗ₖ B) *ᵥ (P_c *ᵥ x_c)) rs‖ ^ 2)

private lemma hasRIPWith_kronecker_comm_imp {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (M₁ : Matrix m₁ n₁ 𝕜) (M₂ : Matrix m₂ n₂ 𝕜) {k : ℕ} {δ : ℝ}
    (hM : (M₁ ⊗ₖ M₂).HasRIPWith k δ) :
    (M₂ ⊗ₖ M₁).HasRIPWith k δ := by
  classical
  obtain ⟨hδ, hM'⟩ := Matrix.hasRIPWith_iff.mp hM
  refine Matrix.hasRIPWith_iff.mpr ⟨hδ, fun x_c hx_c ↦ ?_⟩
  obtain ⟨hsupp, hnorm_x, hnorm_y⟩ := kroneckerComm_norm_and_support M₁ M₂ x_c
  have hbounds := hM' (Matrix.kroneckerComm 𝕜 n₁ n₂ *ᵥ x_c) (hsupp.trans_le hx_c)
  rwa [hnorm_x, ← hnorm_y] at hbounds

/-- Swapping the Kronecker factors `A` and `B` preserves `HasRIPWith k δ`. -/
theorem hasRIPWith_kronecker_comm {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    (A : Matrix m_a n_a 𝕜) (B : Matrix m_b n_b 𝕜) (k : ℕ) (δ : ℝ) :
    (B ⊗ₖ A).HasRIPWith k δ ↔ (A ⊗ₖ B).HasRIPWith k δ :=
  ⟨hasRIPWith_kronecker_comm_imp B A, hasRIPWith_kronecker_comm_imp A B⟩

/-- Swapping the Kronecker factors `A` and `B` preserves the `k`-RIP constant `ripConst k`. -/
theorem ripConstant_kronecker_comm {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    (A : Matrix m_a n_a 𝕜) (B : Matrix m_b n_b 𝕜) (k : ℕ) :
    (B ⊗ₖ A).ripConst k = (A ⊗ₖ B).ripConst k := by
  have hset : { δ : ℝ | (B ⊗ₖ A).HasRIPWith k δ } =
      { δ : ℝ | (A ⊗ₖ B).HasRIPWith k δ } := by
    ext δ
    exact hasRIPWith_kronecker_comm A B k δ
  rw [Matrix.ripConst_def, Matrix.ripConst_def, hset]

/-- If `(A ⊗ₖ B).HasRIPWith k δ` with `δ < 1`, `1 ≤ k`, and `n_b` is nonempty, then every column
of `A` has strictly positive Euclidean norm squared. -/
private lemma sum_norm_sq_col_pos_of_kronecker_hasRIPWith {𝕜 m_a n_a m_b n_b : Type*}
    [RCLike 𝕜] [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b] [Nonempty n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} {δ : ℝ}
    (hk : 1 ≤ k) (hδ : δ < 1) (hAB : (A ⊗ₖ B).HasRIPWith k δ) (i₀ : n_a) :
    0 < ∑ r : m_a, ‖A r i₀‖ ^ 2 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty n_b›
  let b₀ : n_b → 𝕜 := Pi.single j₀ 1
  have hb₀_supp : (Function.support b₀).ncard ≤ k := by
    have hsub : Function.support b₀ ⊆ ({j₀} : Set n_b) := by
      intro j hj
      by_contra hj0
      exact hj (by simp [b₀, Pi.single_eq_of_ne hj0])
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton j₀)).trans
      (by simpa [Set.ncard_singleton] using hk)
  have hb₀_norm : (∑ j : n_b, ‖b₀ j‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp [b₀]
    · intro j _ hj
      simp [b₀, Pi.single_eq_of_ne hj]
    · intro hj₀
      exact False.elim (hj₀ (Finset.mem_univ j₀))
  have hxc_supp : (Function.support (firstBlockEmbed i₀ b₀)).ncard ≤ k := by
    rwa [ncard_support_firstBlockEmbed]
  have hlow := ((Matrix.hasRIPWith_iff.mp hAB).2 (firstBlockEmbed i₀ b₀) hxc_supp).1
  rw [sum_norm_sq_firstBlockEmbed, hb₀_norm, mul_one,
    sum_norm_sq_kronecker_mulVec_firstBlockEmbed] at hlow
  have hnonnegA : 0 ≤ ∑ r : m_a, ‖A r i₀‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnonnegB : 0 ≤ ∑ s : m_b, ‖(B *ᵥ b₀) s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_contra hnotpos
  have hzero : (∑ r : m_a, ‖A r i₀‖ ^ 2) = 0 := le_antisymm (not_lt.mp hnotpos) hnonnegA
  rw [hzero, zero_mul] at hlow
  linarith

/-- Lower optimality inequality `(B1)` in the Kronecker RIP constant proof: when `B` satisfies
`IsSymmetricRIP k` and `(A ⊗ₖ B).HasRIP k` with `1 ≤ k`, every column `i₀ : n_a` satisfies
`1 - (A ⊗ₖ B).ripConst k ≤ (∑ r, ‖A r i₀‖ ^ 2) * (1 - B.ripConst k)`. -/
private lemma kronecker_rip_ineq_B1 {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b] [Nonempty n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hB : B.IsSymmetricRIP k) (hAB : (A ⊗ₖ B).HasRIP k) (i₀ : n_a) :
    1 - (A ⊗ₖ B).ripConst k ≤ (∑ r : m_a, ‖A r i₀‖ ^ 2) * (1 - B.ripConst k) := by
  classical
  obtain ⟨δ₀, _, hAB₀⟩ := Matrix.hasRIP_iff.mp hAB
  have hAB_opt : (A ⊗ₖ B).HasRIPWith k ((A ⊗ₖ B).ripConst k) :=
    Matrix.hasRIPWith_ripConst ⟨δ₀, hAB₀⟩
  have hδc_lt : (A ⊗ₖ B).ripConst k < 1 := Matrix.ripConst_lt_one_of_hasRIP hAB
  have hα2_pos : 0 < ∑ r : m_a, ‖A r i₀‖ ^ 2 :=
    sum_norm_sq_col_pos_of_kronecker_hasRIPWith hk hδc_lt hAB_opt i₀
  have hB_low : ∀ b : n_b → 𝕜, (Function.support b).ncard ≤ k →
      ((1 - (A ⊗ₖ B).ripConst k) / (∑ r : m_a, ‖A r i₀‖ ^ 2)) * (∑ j : n_b, ‖b j‖ ^ 2) ≤
        ∑ s : m_b, ‖(B *ᵥ b) s‖ ^ 2 := by
    intro b hb
    have hxc := ((Matrix.hasRIPWith_iff.mp hAB_opt).2 (firstBlockEmbed i₀ b)
      ((ncard_support_firstBlockEmbed i₀ b).trans_le hb)).1
    rw [sum_norm_sq_firstBlockEmbed, sum_norm_sq_kronecker_mulVec_firstBlockEmbed] at hxc
    rw [div_mul_eq_mul_div, div_le_iff₀' hα2_pos]
    exact hxc
  have hopt := (Matrix.isSymmetricRIP_iff.mp hB).2.1
    ((1 - (A ⊗ₖ B).ripConst k) / (∑ r : m_a, ‖A r i₀‖ ^ 2)) hB_low
  rwa [div_le_iff₀' hα2_pos] at hopt

/-- Upper optimality inequality `(B2)` in the Kronecker RIP constant proof: when `B` satisfies
`IsSymmetricRIP k` and `(A ⊗ₖ B).HasRIP k` with `1 ≤ k`, every column `i₀ : n_a` satisfies
`(∑ r, ‖A r i₀‖ ^ 2) * (1 + B.ripConst k) ≤ 1 + (A ⊗ₖ B).ripConst k`. -/
private lemma kronecker_rip_ineq_B2 {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b] [Nonempty n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hB : B.IsSymmetricRIP k) (hAB : (A ⊗ₖ B).HasRIP k) (i₀ : n_a) :
    (∑ r : m_a, ‖A r i₀‖ ^ 2) * (1 + B.ripConst k) ≤ 1 + (A ⊗ₖ B).ripConst k := by
  classical
  obtain ⟨δ₀, _, hAB₀⟩ := Matrix.hasRIP_iff.mp hAB
  have hAB_opt : (A ⊗ₖ B).HasRIPWith k ((A ⊗ₖ B).ripConst k) :=
    Matrix.hasRIPWith_ripConst ⟨δ₀, hAB₀⟩
  have hδc_lt : (A ⊗ₖ B).ripConst k < 1 := Matrix.ripConst_lt_one_of_hasRIP hAB
  have hα2_pos : 0 < ∑ r : m_a, ‖A r i₀‖ ^ 2 :=
    sum_norm_sq_col_pos_of_kronecker_hasRIPWith hk hδc_lt hAB_opt i₀
  have hB_up : ∀ b : n_b → 𝕜, (Function.support b).ncard ≤ k →
      (∑ s : m_b, ‖(B *ᵥ b) s‖ ^ 2) ≤
        ((1 + (A ⊗ₖ B).ripConst k) / (∑ r : m_a, ‖A r i₀‖ ^ 2)) * (∑ j : n_b, ‖b j‖ ^ 2) := by
    intro b hb
    have hxc := ((Matrix.hasRIPWith_iff.mp hAB_opt).2 (firstBlockEmbed i₀ b)
      ((ncard_support_firstBlockEmbed i₀ b).trans_le hb)).2
    rw [sum_norm_sq_firstBlockEmbed, sum_norm_sq_kronecker_mulVec_firstBlockEmbed] at hxc
    rw [div_mul_eq_mul_div, le_div_iff₀' hα2_pos]
    exact hxc
  have hopt := (Matrix.isSymmetricRIP_iff.mp hB).2.2
    ((1 + (A ⊗ₖ B).ripConst k) / (∑ r : m_a, ‖A r i₀‖ ^ 2)) hB_up
  rwa [le_div_iff₀' hα2_pos] at hopt

private lemma ripConstant_right_le_of_isSymmetricRIP {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b] [Nonempty n_a] [Nonempty n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hB : B.IsSymmetricRIP k) (hAB : (A ⊗ₖ B).HasRIP k) :
    B.ripConst k ≤ (A ⊗ₖ B).ripConst k := by
  obtain ⟨i₀⟩ := ‹Nonempty n_a›
  have hB1 := kronecker_rip_ineq_B1 hk hB hAB i₀
  have hB2 := kronecker_rip_ineq_B2 hk hB hAB i₀
  have hδb_lt : B.ripConst k < 1 :=
    Matrix.ripConst_lt_one_of_hasRIP (Matrix.isSymmetricRIP_iff.mp hB).1
  have hδb_nonneg : 0 ≤ B.ripConst k := Matrix.ripConst_nonneg B k
  rcases le_total (∑ r : m_a, ‖A r i₀‖ ^ 2) 1 with hle | hge
  · have hmul : (∑ r : m_a, ‖A r i₀‖ ^ 2) * (1 - B.ripConst k) ≤ 1 - B.ripConst k := by
      nlinarith
    linarith
  · have hmul : 1 + B.ripConst k ≤ (∑ r : m_a, ‖A r i₀‖ ^ 2) * (1 + B.ripConst k) := by
      nlinarith
    linarith

/-- Kronecker-product Restricted Isometry Constant bound: for `1 ≤ k` and nonempty column index
types `n_a` and `n_b`, if `A` and `B` satisfy the symmetric Restricted Isometry Property of order
`k` and `A ⊗ₖ B` satisfies `HasRIP k`, then
`max (A.ripConst k) (B.ripConst k) ≤ (A ⊗ₖ B).ripConst k`. -/
theorem lemma_rip_kronecker {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    [Nonempty n_a] [Nonempty n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hA : A.IsSymmetricRIP k) (hB : B.IsSymmetricRIP k)
    (hAB : (A ⊗ₖ B).HasRIP k) :
    max (A.ripConst k) (B.ripConst k) ≤ (A ⊗ₖ B).ripConst k := by
  have hBA : (B ⊗ₖ A).HasRIP k := by
    obtain ⟨δ, hδ, hrip⟩ := Matrix.hasRIP_iff.mp hAB
    exact Matrix.hasRIP_iff.mpr ⟨δ, hδ, (hasRIPWith_kronecker_comm A B k δ).mpr hrip⟩
  have hB_le : B.ripConst k ≤ (A ⊗ₖ B).ripConst k :=
    ripConstant_right_le_of_isSymmetricRIP hk hB hAB
  have hA_le : A.ripConst k ≤ (A ⊗ₖ B).ripConst k := by
    rw [← ripConstant_kronecker_comm A B k]
    exact ripConstant_right_le_of_isSymmetricRIP hk hA hBA
  exact max_le hA_le hB_le

private lemma hasRIPWith_right_of_unitCol {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} {δ : ℝ} {i₀ : n_a}
    (hi₀ : (∑ r : m_a, ‖A r i₀‖ ^ 2) = 1) (hAB : (A ⊗ₖ B).HasRIPWith k δ) :
    B.HasRIPWith k δ := by
  classical
  obtain ⟨hδ, hAB'⟩ := Matrix.hasRIPWith_iff.mp hAB
  refine Matrix.hasRIPWith_iff.mpr ⟨hδ, fun b hb ↦ ?_⟩
  have hxc := hAB' (firstBlockEmbed i₀ b) ((ncard_support_firstBlockEmbed i₀ b).trans_le hb)
  rwa [sum_norm_sq_firstBlockEmbed, sum_norm_sq_kronecker_mulVec_firstBlockEmbed,
    hi₀, one_mul] at hxc

/-- Unit-column specialization of the Kronecker RIP bound: if `A` and `B` have unit-norm columns
on nonempty index sets `n_a` and `n_b` and `(A ⊗ₖ B).HasRIP k`, then both `A.HasRIP k` and
`B.HasRIP k` hold and `max (A.ripConst k) (B.ripConst k) ≤ (A ⊗ₖ B).ripConst k`. -/
theorem lemma_rip_kronecker_of_unitCol {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    [Nonempty n_a] [Nonempty n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ}
    (hA_col : ∀ i : n_a, ∑ r : m_a, ‖A r i‖ ^ 2 = 1)
    (hB_col : ∀ j : n_b, ∑ s : m_b, ‖B s j‖ ^ 2 = 1)
    (hAB : (A ⊗ₖ B).HasRIP k) :
    A.HasRIP k ∧ B.HasRIP k ∧
      max (A.ripConst k) (B.ripConst k) ≤ (A ⊗ₖ B).ripConst k := by
  obtain ⟨i₀⟩ := ‹Nonempty n_a›
  obtain ⟨j₀⟩ := ‹Nonempty n_b›
  obtain ⟨δ, hδ, hAB_δ⟩ := Matrix.hasRIP_iff.mp hAB
  have hBA_δ : (B ⊗ₖ A).HasRIPWith k δ := (hasRIPWith_kronecker_comm A B k δ).mpr hAB_δ
  have hB_rip : B.HasRIP k :=
    Matrix.hasRIP_iff.mpr ⟨δ, hδ, hasRIPWith_right_of_unitCol (hA_col i₀) hAB_δ⟩
  have hA_rip : A.HasRIP k :=
    Matrix.hasRIP_iff.mpr ⟨δ, hδ, hasRIPWith_right_of_unitCol (hB_col j₀) hBA_δ⟩
  have hAB_opt : (A ⊗ₖ B).HasRIPWith k ((A ⊗ₖ B).ripConst k) :=
    Matrix.hasRIPWith_ripConst ⟨δ, hAB_δ⟩
  have hBA_opt : (B ⊗ₖ A).HasRIPWith k ((A ⊗ₖ B).ripConst k) :=
    (hasRIPWith_kronecker_comm A B k ((A ⊗ₖ B).ripConst k)).mpr hAB_opt
  have hB_le : B.ripConst k ≤ (A ⊗ₖ B).ripConst k :=
    Matrix.ripConst_le_of_hasRIPWith (hasRIPWith_right_of_unitCol (hA_col i₀) hAB_opt)
  have hA_le : A.ripConst k ≤ (A ⊗ₖ B).ripConst k :=
    Matrix.ripConst_le_of_hasRIPWith (hasRIPWith_right_of_unitCol (hB_col j₀) hBA_opt)
  exact ⟨hA_rip, hB_rip, max_le hA_le hB_le⟩

/-- Concrete `1 × 1` witness demonstrating that if the symmetric tightest-bound condition
`IsSymmetricRIP` is omitted via reciprocal positive scalings, `A`, `B`, and `A ⊗ₖ B` can all
satisfy `HasRIP 1` while `(A ⊗ₖ B).ripConst 1 = 0 < max (A.ripConst 1) (B.ripConst 1)`. -/
theorem exists_unnormalized_kronecker_ripConstant_lt_max :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ),
      A.HasRIP 1 ∧ B.HasRIP 1 ∧ (A ⊗ₖ B).HasRIP 1 ∧
      (A ⊗ₖ B).ripConst 1 = 0 ∧
      (A ⊗ₖ B).ripConst 1 < max (A.ripConst 1) (B.ripConst 1) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (6 / 5 : ℝ)
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (5 / 6 : ℝ)
  have hAB_eq : A ⊗ₖ B = (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simp [A, B, Matrix.kroneckerMap_apply]
  have hA_half : A.HasRIPWith 1 (1 / 2) := by
    refine Matrix.hasRIPWith_iff.mpr ⟨by norm_num, fun x _ ↦ ?_⟩
    have hx : (∑ i : Fin 1, ‖(A *ᵥ x) i‖ ^ 2) = (36 / 25 : ℝ) * ∑ j : Fin 1, ‖x j‖ ^ 2 := by
      simp only [Fin.sum_univ_one, A, Matrix.mulVec, dotProduct, Matrix.of_apply,
        norm_mul, mul_pow]
      norm_num
    have hnonneg : 0 ≤ ∑ j : Fin 1, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hx]
    constructor <;> linarith
  have hB_half : B.HasRIPWith 1 (1 / 2) := by
    refine Matrix.hasRIPWith_iff.mpr ⟨by norm_num, fun x _ ↦ ?_⟩
    have hx : (∑ i : Fin 1, ‖(B *ᵥ x) i‖ ^ 2) = (25 / 36 : ℝ) * ∑ j : Fin 1, ‖x j‖ ^ 2 := by
      simp only [Fin.sum_univ_one, B, Matrix.mulVec, dotProduct, Matrix.of_apply,
        norm_mul, mul_pow]
      norm_num
    have hnonneg : 0 ≤ ∑ j : Fin 1, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hx]
    constructor <;> linarith
  have hA_pos : (11 / 25 : ℝ) ≤ A.ripConst 1 := by
    rw [Matrix.ripConst_def]
    refine le_csInf ⟨1 / 2, hA_half⟩ fun δ hδ ↦ ?_
    let e : Fin 1 → ℝ := fun _ ↦ 1
    have he_supp : (Function.support e).ncard ≤ 1 :=
      (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by simp)
    have hup := ((Matrix.hasRIPWith_iff.mp hδ).2 e he_supp).2
    have heA : (∑ i : Fin 1, ‖(A *ᵥ e) i‖ ^ 2) = 36 / 25 := by
      simp [A, e, Matrix.mulVec, dotProduct]
      norm_num
    have he0 : (∑ j : Fin 1, ‖e j‖ ^ 2) = 1 := by simp [e]
    rw [heA, he0, mul_one] at hup
    linarith
  have hAB_rip : (A ⊗ₖ B).HasRIP 1 := by
    rw [hAB_eq]
    exact Matrix.hasRIP_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      Matrix.hasRIPWith_one (by norm_num)⟩
  have hAB_const : (A ⊗ₖ B).ripConst 1 = 0 := by
    rw [hAB_eq, Matrix.ripConst_one]
  refine ⟨A, B, Matrix.hasRIP_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hA_half⟩,
    Matrix.hasRIP_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hB_half⟩,
    hAB_rip, hAB_const, ?_⟩
  rw [hAB_const]
  exact lt_of_lt_of_le (by norm_num) (hA_pos.trans (le_max_left _ _))

private lemma lt_spark_right_of_kronecker_hasRIPWith {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [Nonempty n₁]
    {M₁ : Matrix m₁ n₁ 𝕜} {M₂ : Matrix m₂ n₂ 𝕜} {k : ℕ} {δ : ℝ}
    (hδ : δ < 1) (hM : (M₁ ⊗ₖ M₂).HasRIPWith k δ) :
    (k : ℕ∞) < M₂.spark := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n₁›
  have hsparkM : (k : ℕ∞) < (M₁ ⊗ₖ M₂).spark := Matrix.lt_spark_of_hasRIPWith hδ hM
  refine (Matrix.lt_spark_iff_forall_mulVec_ne_zero M₂ k).mpr fun v hv hMv ↦ ?_
  have hmul0 : (M₁ ⊗ₖ M₂) *ᵥ firstBlockEmbed i₀ v = 0 := by
    rw [firstBlockEmbed_eq_single_mul, Matrix.kronecker_mulVec_mul]
    ext rs
    simp [hMv]
  have hxc0 : firstBlockEmbed i₀ v = 0 :=
    (Matrix.lt_spark_iff_forall_mulVec_ne_zero (M₁ ⊗ₖ M₂) k).mp hsparkM
      (firstBlockEmbed i₀ v) ((ncard_support_firstBlockEmbed i₀ v).trans_le hv) hmul0
  ext j
  have hj := congr_fun hxc0 (i₀, j)
  simpa [firstBlockEmbed] using hj

/-- If `A ⊗ₖ B` satisfies `HasRIPWith k δ` with `δ < 1` on nonempty column index sets `n_a` and
`n_b`, then neither `A` nor `B` admits `k` linearly dependent columns:
`(k : ℕ∞) < A.spark ∧ (k : ℕ∞) < B.spark`. -/
theorem lt_spark_factors_of_kronecker_hasRIPWith {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    [Nonempty n_a] [Nonempty n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} {δ : ℝ}
    (hδ : δ < 1) (hAB : (A ⊗ₖ B).HasRIPWith k δ) :
    (k : ℕ∞) < A.spark ∧ (k : ℕ∞) < B.spark :=
  ⟨lt_spark_right_of_kronecker_hasRIPWith hδ ((hasRIPWith_kronecker_comm A B k δ).mpr hAB),
    lt_spark_right_of_kronecker_hasRIPWith hδ hAB⟩

private lemma exists_rescaled_right_hasRIPWith_of_kronecker {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [Nonempty n₁] [Nonempty n₂]
    {M₁ : Matrix m₁ n₁ 𝕜} {M₂ : Matrix m₂ n₂ 𝕜} {k : ℕ} {δ : ℝ}
    (hk : 1 ≤ k) (hδ : δ < 1) (hM : (M₁ ⊗ₖ M₂).HasRIPWith k δ) :
    ∃ c : ℝ, 0 < c ∧ ((c : 𝕜) • M₂).HasRIPWith k δ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n₁›
  have hα2_pos : 0 < ∑ r : m₁, ‖M₁ r i₀‖ ^ 2 :=
    sum_norm_sq_col_pos_of_kronecker_hasRIPWith hk hδ hM i₀
  let c : ℝ := Real.sqrt (∑ r : m₁, ‖M₁ r i₀‖ ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hα2_pos
  obtain ⟨hδ0, hM'⟩ := Matrix.hasRIPWith_iff.mp hM
  refine ⟨c, hc_pos, Matrix.hasRIPWith_iff.mpr ⟨hδ0, fun b hb ↦ ?_⟩⟩
  have hxc := hM' (firstBlockEmbed i₀ b) ((ncard_support_firstBlockEmbed i₀ b).trans_le hb)
  rw [sum_norm_sq_firstBlockEmbed, sum_norm_sq_kronecker_mulVec_firstBlockEmbed] at hxc
  have hsmul_norm : (∑ s : m₂, ‖(((c : 𝕜) • M₂) *ᵥ b) s‖ ^ 2) =
      (∑ r : m₁, ‖M₁ r i₀‖ ^ 2) * (∑ s : m₂, ‖(M₂ *ᵥ b) s‖ ^ 2) := by
    have hc_sq : ‖(c : 𝕜)‖ ^ 2 = ∑ r : m₁, ‖M₁ r i₀‖ ^ 2 := by
      rw [RCLike.norm_ofReal, abs_of_pos hc_pos, Real.sq_sqrt hα2_pos.le]
    rw [← hc_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, norm_smul, mul_pow]
  rwa [hsmul_norm]

/-- If `A ⊗ₖ B` satisfies `HasRIPWith k δ` with `1 ≤ k` and `δ < 1` on nonempty column index sets,
then both `A` and `B` admit positive real scalar multiples satisfying `HasRIPWith k δ`. -/
theorem exists_rescaled_factors_hasRIPWith_of_kronecker {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    [Nonempty n_a] [Nonempty n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} {δ : ℝ}
    (hk : 1 ≤ k) (hδ : δ < 1) (hAB : (A ⊗ₖ B).HasRIPWith k δ) :
    (∃ c_a : ℝ, 0 < c_a ∧ ((c_a : 𝕜) • A).HasRIPWith k δ) ∧
    (∃ c_b : ℝ, 0 < c_b ∧ ((c_b : 𝕜) • B).HasRIPWith k δ) :=
  ⟨exists_rescaled_right_hasRIPWith_of_kronecker hk hδ
      ((hasRIPWith_kronecker_comm A B k δ).mpr hAB),
    exists_rescaled_right_hasRIPWith_of_kronecker hk hδ hAB⟩

/-! ### Generalized MIMO Measurement Lower Bound and SIMO/MISO Sub-Problem Remark -/

/-- Generalized Kronecker MIMO measurement lower bound: for `n_t, n_r ≥ 1` and `δ ∈ (0, 1)`, if
`mimoSensingMatrix F U_t W U_r` satisfies `HasRIPWith k δ`, then the total number of scalar
measurements `m_t * m_r` is bounded below by
`optMeasurementLength n_t k δ * optMeasurementLength n_r k δ`. -/
theorem generalized_mimo_measurement_lower_bound {n_t m_t n_r m_r k : ℕ}
    [NeZero n_t] [NeZero n_r] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ)
    (hrip : (mimoSensingMatrix F U_t W U_r).HasRIPWith k δ) :
    optMeasurementLength n_t k δ * optMeasurementLength n_r k δ ≤ m_t * m_r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hδ.1.le]
  · rw [mimoSensingMatrix_def] at hrip
    obtain ⟨⟨c_t, _, hMt_rip⟩, ⟨c_r, _, hMr_rip⟩⟩ :=
      exists_rescaled_factors_hasRIPWith_of_kronecker hk hδ.2 hrip
    let M_t' : Matrix (Fin m_t) (Fin n_t) ℂ := (c_t : ℂ) • txBlockMatrix F U_t
    let M_r' : Matrix (Fin m_r) (Fin n_r) ℂ := (c_r : ℂ) • rxBlockMatrix W U_r
    have hδt_le : M_t'.ripConst k ≤ δ :=
      Matrix.ripConst_le_of_hasRIPWith hMt_rip
    have hδr_le : M_r'.ripConst k ≤ δ :=
      Matrix.ripConst_le_of_hasRIPWith hMr_rip
    have hMt_opt : M_t'.HasRIPWith k (M_t'.ripConst k) :=
      Matrix.hasRIPWith_ripConst ⟨δ, hMt_rip⟩
    have hMr_opt : M_r'.HasRIPWith k (M_r'.ripConst k) :=
      Matrix.hasRIPWith_ripConst ⟨δ, hMr_rip⟩
    have hmt : optMeasurementLength n_t k δ ≤ m_t :=
      (lemma_nonDecDelta (Matrix.ripConst_nonneg M_t' k) hδt_le).trans
        (optMeasurementLength_le_of_hasRIPWith hMt_opt)
    have hmr : optMeasurementLength n_r k δ ≤ m_r :=
      (lemma_nonDecDelta (Matrix.ripConst_nonneg M_r' k) hδr_le).trans
        (optMeasurementLength_le_of_hasRIPWith hMr_opt)
    exact Nat.mul_le_mul hmt hmr

/-- Symmetric-factor companion to `generalized_mimo_measurement_lower_bound` routing directly
through `lemma_rip_kronecker` and `lemma_nonDecDelta` when `txBlockMatrix F U_t` and
`rxBlockMatrix W U_r` satisfy `IsSymmetricRIP k`. -/
theorem generalized_mimo_measurement_lower_bound_of_isSymmetricRIP {n_t m_t n_r m_r k : ℕ}
    [NeZero n_t] [NeZero n_r] {δ : ℝ} (hk : 1 ≤ k) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ)
    (hMt : (txBlockMatrix F U_t).IsSymmetricRIP k)
    (hMr : (rxBlockMatrix W U_r).IsSymmetricRIP k)
    (hrip : (mimoSensingMatrix F U_t W U_r).HasRIPWith k δ) :
    optMeasurementLength n_t k δ * optMeasurementLength n_r k δ ≤ m_t * m_r := by
  rw [mimoSensingMatrix_def] at hrip
  have hGv : (txBlockMatrix F U_t ⊗ₖ rxBlockMatrix W U_r).HasRIP k :=
    Matrix.hasRIP_iff.mpr ⟨δ, hδ, hrip⟩
  have hmax : max ((txBlockMatrix F U_t).ripConst k) ((rxBlockMatrix W U_r).ripConst k) ≤
      δ :=
    (lemma_rip_kronecker hk hMt hMr hGv).trans
      (Matrix.ripConst_le_of_hasRIPWith hrip)
  obtain ⟨δt₀, _, hMt₀⟩ := Matrix.hasRIP_iff.mp (Matrix.isSymmetricRIP_iff.mp hMt).1
  obtain ⟨δr₀, _, hMr₀⟩ := Matrix.hasRIP_iff.mp (Matrix.isSymmetricRIP_iff.mp hMr).1
  have hmt : optMeasurementLength n_t k δ ≤ m_t :=
    (lemma_nonDecDelta (Matrix.ripConst_nonneg _ k)
      ((le_max_left _ _).trans hmax)).trans
      (optMeasurementLength_le_of_hasRIPWith
        (Matrix.hasRIPWith_ripConst ⟨δt₀, hMt₀⟩))
  have hmr : optMeasurementLength n_r k δ ≤ m_r :=
    (lemma_nonDecDelta (Matrix.ripConst_nonneg _ k)
      ((le_max_right _ _).trans hmax)).trans
      (optMeasurementLength_le_of_hasRIPWith
        (Matrix.hasRIPWith_ripConst ⟨δr₀, hMr₀⟩))
  exact Nat.mul_le_mul hmt hmr

/-- Entrywise complex conjugation relating `txBlockMatrix F U_t = (Fᴴ U_t)*` to the MISO sensing
matrix `Fᴴ U_t` preserves `HasRIPWith k δ`. -/
theorem txBlockMatrix_conj_hasRIPWith_iff {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (k : ℕ) (δ : ℝ) :
    (txBlockMatrix F U_t).HasRIPWith k δ ↔ (Fᴴ * U_t).HasRIPWith k δ := by
  rw [txBlockMatrix_def, Matrix.hasRIPWith_map_star]

/-- Entrywise complex conjugation relating `txBlockMatrix F U_t = (Fᴴ U_t)*` to `Fᴴ U_t`
preserves the `k`-RIP constant `ripConst k`. -/
theorem txBlockMatrix_conj_ripConstant {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ) (k : ℕ) :
    (txBlockMatrix F U_t).ripConst k = (Fᴴ * U_t).ripConst k := by
  rw [txBlockMatrix_def, Matrix.ripConst_map_star]

/-! ### Explicit and Asymptotic Kronecker MIMO Measurement Lower Bounds -/

/-- Davenport volumetric lower bound on the Optimum Measurement Length at order `2 * k`: for
`δ ∈ (0, 1)`, `c_δ * k * log(n / (2 * k)) ≤ optMeasurementLength n (2 * k) δ`. -/
theorem optMeasurementLength_davenport_lower_bound {n k : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Matrix.davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * (k : ℝ))) ≤
      (optMeasurementLength n (2 * k) δ : ℝ) := by
  obtain ⟨X, hX⟩ := exists_mem_ripFeasibleSet_optMeasurementLength (n := n) (k := 2 * k) hδ.1.le
  exact (thm_davenport_bound_complex hδ X (mem_ripFeasibleSet_iff.mp hX)).2

/-- Logarithmic halving bound: whenever `1 ≤ k` and `4 * k ≤ n`,
`(1 / 2) * log(n / k) ≤ log(n / (2 * k))`. -/
theorem half_log_div_le_log_div_twoMul {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k ≤ n) :
    (1 / 2 : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ Real.log ((n : ℝ) / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_le : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx4 : (4 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hn_le
  have hx_pos : (0 : ℝ) < (n : ℝ) / (k : ℝ) := by linarith
  have hx2_eq : (n : ℝ) / (2 * (k : ℝ)) = ((n : ℝ) / (k : ℝ)) / 2 := by ring
  have hx2_pos : (0 : ℝ) < ((n : ℝ) / (k : ℝ)) / 2 := by linarith
  have hsq : (n : ℝ) / (k : ℝ) ≤ (((n : ℝ) / (k : ℝ)) / 2) * (((n : ℝ) / (k : ℝ)) / 2) := by
    nlinarith
  have hlog := Real.log_le_log hx_pos hsq
  rw [Real.log_mul hx2_pos.ne' hx2_pos.ne', ← hx2_eq] at hlog
  linarith

private lemma half_davenport_le_optMeasurementLength {n k : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hk : 1 ≤ k) (hn : 4 * k ≤ n) :
    (1 / 2 : ℝ) * Matrix.davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤
      (optMeasurementLength n (2 * k) δ : ℝ) := by
  have hc_pos : 0 < Matrix.davenportConst δ := Matrix.davenportConst_pos hδ.1.le hδ.2
  calc (1 / 2 : ℝ) * Matrix.davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
      = Matrix.davenportConst δ * (k : ℝ) * ((1 / 2 : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
        ring
    _ ≤ Matrix.davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (half_log_div_le_log_div_twoMul hk hn) (by positivity)
    _ ≤ (optMeasurementLength n (2 * k) δ : ℝ) :=
        optMeasurementLength_davenport_lower_bound hδ

/-- Finite-sample Kronecker MIMO measurement lower bound: for `δ ∈ (0, 1)`, `1 ≤ k`,
`4 * k ≤ n_t`, and `4 * k ≤ n_r`, if `mimoSensingMatrix F U_t W U_r` satisfies
`HasRIPWith (2 * k) δ`, then
`(1 / 4) * c_δ^2 * k^2 * log(n_t / k) * log(n_r / k) ≤ m_t * m_r`. -/
theorem thm_main_specific_explicit {n_t m_t n_r m_r k : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hk : 1 ≤ k) (hnt : 4 * k ≤ n_t) (hnr : 4 * k ≤ n_r)
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ)
    (hrip : (mimoSensingMatrix F U_t W U_r).HasRIPWith (2 * k) δ) :
    (1 / 4 : ℝ) * (Matrix.davenportConst δ) ^ 2 * (k : ℝ) ^ 2 *
      Real.log ((n_t : ℝ) / (k : ℝ)) * Real.log ((n_r : ℝ) / (k : ℝ)) ≤
        ((m_t * m_r : ℕ) : ℝ) := by
  have : NeZero n_t := ⟨by omega⟩
  have : NeZero n_r := ⟨by omega⟩
  have hgen : (optMeasurementLength n_t (2 * k) δ : ℝ) *
      (optMeasurementLength n_r (2 * k) δ : ℝ) ≤ ((m_t * m_r : ℕ) : ℝ) := by
    exact_mod_cast generalized_mimo_measurement_lower_bound hδ F U_t W U_r hrip
  have hc_pos : 0 < Matrix.davenportConst δ := Matrix.davenportConst_pos hδ.1.le hδ.2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog_r_nonneg : 0 ≤ Real.log ((n_r : ℝ) / (k : ℝ)) :=
    Real.log_nonneg ((one_le_div hk_pos).mpr (by exact_mod_cast (by omega : k ≤ n_r)))
  have hlt_t := half_davenport_le_optMeasurementLength hδ hk hnt
  have hlt_r := half_davenport_le_optMeasurementLength hδ hk hnr
  have hprod := mul_le_mul hlt_t hlt_r (by positivity) (Nat.cast_nonneg _)
  calc (1 / 4 : ℝ) * (Matrix.davenportConst δ) ^ 2 * (k : ℝ) ^ 2 *
        Real.log ((n_t : ℝ) / (k : ℝ)) * Real.log ((n_r : ℝ) / (k : ℝ))
      = ((1 / 2 : ℝ) * Matrix.davenportConst δ * (k : ℝ) * Real.log ((n_t : ℝ) / (k : ℝ))) *
          ((1 / 2 : ℝ) * Matrix.davenportConst δ * (k : ℝ) * Real.log ((n_r : ℝ) / (k : ℝ))) := by
        ring
    _ ≤ (optMeasurementLength n_t (2 * k) δ : ℝ) * (optMeasurementLength n_r (2 * k) δ : ℝ) :=
        hprod
    _ ≤ ((m_t * m_r : ℕ) : ℝ) := hgen

/-- Explicit Big-Omega asymptotic MIMO measurement lower bound: for fixed `δ ∈ (0, 1)` and
growing antenna-to-sparsity ratios `n_t / k → ∞` and `n_r / k → ∞`, if the DFT-basis MIMO sensing
matrix satisfies `HasRIPWith (2 * k i) δ` eventually, then there exists `c > 0` such that
`c * (k^2 * log(n_t / k) * log(n_r / k)) ≤ m_t * m_r` eventually. -/
theorem thm_main_specific_omega {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {n_t n_r m_t m_r k : ℕ → ℕ}
    (F : ∀ i, Matrix (Fin (n_t i)) (Fin (m_t i)) ℂ)
    (W : ∀ i, Matrix (Fin (n_r i)) (Fin (m_r i)) ℂ)
    (hk : ∀ᶠ i in Filter.atTop, 1 ≤ k i)
    (hnt : Filter.Tendsto (fun i ↦ (n_t i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop)
    (hnr : Filter.Tendsto (fun i ↦ (n_r i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop)
    (hrip : ∀ᶠ i in Filter.atTop,
      (mimoSensingMatrix (F i) (Matrix.dftMatrix (n_t i))
        (W i) (Matrix.dftMatrix (n_r i))).HasRIPWith (2 * k i) δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in Filter.atTop,
      c * ((k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
        Real.log ((n_r i : ℝ) / (k i : ℝ))) ≤ ((m_t i * m_r i : ℕ) : ℝ) := by
  have hc_pos : 0 < (1 / 4 : ℝ) * (Matrix.davenportConst δ) ^ 2 := by
    have := Matrix.davenportConst_pos hδ.1.le hδ.2
    positivity
  refine ⟨(1 / 4 : ℝ) * (Matrix.davenportConst δ) ^ 2, hc_pos, ?_⟩
  filter_upwards [hk, hnt.eventually_ge_atTop (4 : ℝ), hnr.eventually_ge_atTop (4 : ℝ), hrip]
    with i hki hnti hnri hripi
  have hki_pos : (0 : ℝ) < k i := Nat.cast_pos.mpr hki
  have hnt_nat : 4 * k i ≤ n_t i := by
    have h4 : (4 : ℝ) * (k i : ℝ) ≤ (n_t i : ℝ) := (le_div_iff₀ hki_pos).mp hnti
    exact_mod_cast h4
  have hnr_nat : 4 * k i ≤ n_r i := by
    have h4 : (4 : ℝ) * (k i : ℝ) ≤ (n_r i : ℝ) := (le_div_iff₀ hki_pos).mp hnri
    exact_mod_cast h4
  have hexp := thm_main_specific_explicit hδ hki hnt_nat hnr_nat
    (F i) (Matrix.dftMatrix (n_t i)) (W i) (Matrix.dftMatrix (n_r i)) hripi
  linarith

/-- Asymptotic Big-O formulation of the Kronecker MIMO measurement lower bound: under the
hypotheses of `thm_main_specific_omega`,
`(fun i ↦ k_i^2 * log(n_{t,i} / k_i) * log(n_{r,i} / k_i)) =O[atTop] (fun i ↦ m_{t,i} * m_{r,i})`.
-/
theorem thm_main_specific {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {n_t n_r m_t m_r k : ℕ → ℕ}
    (F : ∀ i, Matrix (Fin (n_t i)) (Fin (m_t i)) ℂ)
    (W : ∀ i, Matrix (Fin (n_r i)) (Fin (m_r i)) ℂ)
    (hk : ∀ᶠ i in Filter.atTop, 1 ≤ k i)
    (hnt : Filter.Tendsto (fun i ↦ (n_t i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop)
    (hnr : Filter.Tendsto (fun i ↦ (n_r i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop)
    (hrip : ∀ᶠ i in Filter.atTop,
      (mimoSensingMatrix (F i) (Matrix.dftMatrix (n_t i))
        (W i) (Matrix.dftMatrix (n_r i))).HasRIPWith (2 * k i) δ) :
    (fun i ↦ (k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
      Real.log ((n_r i : ℝ) / (k i : ℝ))) =O[Filter.atTop]
        (fun i ↦ ((m_t i * m_r i : ℕ) : ℝ)) := by
  obtain ⟨c, hc_pos, hev⟩ := thm_main_specific_omega hδ F W hk hnt hnr hrip
  refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
  filter_upwards [hev, hnt.eventually_ge_atTop (1 : ℝ), hnr.eventually_ge_atTop (1 : ℝ)]
    with i hi hnti hnri
  have hlog_t : 0 ≤ Real.log ((n_t i : ℝ) / (k i : ℝ)) := Real.log_nonneg hnti
  have hlog_r : 0 ≤ Real.log ((n_r i : ℝ) / (k i : ℝ)) := Real.log_nonneg hnri
  have hnonneg_lhs : 0 ≤ (k i : ℝ) ^ 2 * Real.log ((n_t i : ℝ) / (k i : ℝ)) *
      Real.log ((n_r i : ℝ) / (k i : ℝ)) := by positivity
  have hnonneg_rhs : 0 ≤ ((m_t i * m_r i : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs]
  exact (le_inv_mul_iff₀ hc_pos).mpr hi

private lemma hasRIPWith_kronecker {𝕜 m_a n_a m_b n_b : Type*} [RCLike 𝕜]
    [Fintype m_a] [Fintype n_a] [Fintype m_b] [Fintype n_b]
    {A : Matrix m_a n_a 𝕜} {B : Matrix m_b n_b 𝕜} {k : ℕ} {δ_a δ_b : ℝ}
    (hA : A.HasRIPWith k δ_a) (hB : B.HasRIPWith k δ_b) :
    (A ⊗ₖ B).HasRIPWith k (δ_a + δ_b + δ_a * δ_b) := by
  classical
  obtain ⟨hδa0, hA'⟩ := Matrix.hasRIPWith_iff.mp hA
  obtain ⟨hδb0, hB'⟩ := Matrix.hasRIPWith_iff.mp hB
  refine Matrix.hasRIPWith_iff.mpr ⟨by positivity, fun x hx ↦ ?_⟩
  let y : n_a × m_b → 𝕜 := fun ps ↦ (B *ᵥ fun q ↦ x (ps.1, q)) ps.2
  have hmul : ∀ (r : m_a) (s : m_b),
      ((A ⊗ₖ B) *ᵥ x) (r, s) = (A *ᵥ fun p ↦ y (p, s)) r := by
    intro r s
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, y]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hnorm_y : (∑ rs : m_a × m_b, ‖((A ⊗ₖ B) *ᵥ x) rs‖ ^ 2) =
      ∑ s : m_b, ∑ r : m_a, ‖(A *ᵥ fun p ↦ y (p, s)) r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hmul r s]
  have hy_row :
      (1 - δ_b) * (∑ pq : n_a × n_b, ‖x pq‖ ^ 2) ≤
        (∑ s : m_b, ∑ p : n_a, ‖y (p, s)‖ ^ 2) ∧
      (∑ s : m_b, ∑ p : n_a, ‖y (p, s)‖ ^ 2) ≤
        (1 + δ_b) * (∑ pq : n_a × n_b, ‖x pq‖ ^ 2) := by
    have hfiber : ∀ p : n_a,
        (1 - δ_b) * (∑ q : n_b, ‖x (p, q)‖ ^ 2) ≤
          (∑ s : m_b, ‖y (p, s)‖ ^ 2) ∧
        (∑ s : m_b, ‖y (p, s)‖ ^ 2) ≤
          (1 + δ_b) * (∑ q : n_b, ‖x (p, q)‖ ^ 2) := by
      intro p
      have hsupp_p : (Function.support (fun q : n_b ↦ x (p, q))).ncard ≤ k := by
        have himg : (fun q : n_b ↦ (p, q)) '' Function.support (fun q : n_b ↦ x (p, q)) ⊆
            Function.support x := by
          rintro _ ⟨q, hq, rfl⟩
          exact hq
        calc (Function.support (fun q : n_b ↦ x (p, q))).ncard
            = ((fun q : n_b ↦ (p, q)) ''
                Function.support (fun q : n_b ↦ x (p, q))).ncard :=
              (Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)).symm
          _ ≤ (Function.support x).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
          _ ≤ k := hx
      exact hB' (fun q ↦ x (p, q)) hsupp_p
    have hsum_y : (∑ s : m_b, ∑ p : n_a, ‖y (p, s)‖ ^ 2) =
        ∑ p : n_a, ∑ s : m_b, ‖y (p, s)‖ ^ 2 := Finset.sum_comm
    have hsum_x : (∑ pq : n_a × n_b, ‖x pq‖ ^ 2) =
        ∑ p : n_a, ∑ q : n_b, ‖x (p, q)‖ ^ 2 := Fintype.sum_prod_type _
    rw [hsum_y, hsum_x]
    constructor <;> rw [Finset.mul_sum]
    · exact Finset.sum_le_sum fun p _ ↦ (hfiber p).1
    · exact Finset.sum_le_sum fun p _ ↦ (hfiber p).2
  have hy_col :
      (1 - δ_a) * (∑ s : m_b, ∑ p : n_a, ‖y (p, s)‖ ^ 2) ≤
        (∑ rs : m_a × m_b, ‖((A ⊗ₖ B) *ᵥ x) rs‖ ^ 2) ∧
      (∑ rs : m_a × m_b, ‖((A ⊗ₖ B) *ᵥ x) rs‖ ^ 2) ≤
        (1 + δ_a) * (∑ s : m_b, ∑ p : n_a, ‖y (p, s)‖ ^ 2) := by
    have hfiber : ∀ s : m_b,
        (1 - δ_a) * (∑ p : n_a, ‖y (p, s)‖ ^ 2) ≤
          (∑ r : m_a, ‖(A *ᵥ fun p ↦ y (p, s)) r‖ ^ 2) ∧
        (∑ r : m_a, ‖(A *ᵥ fun p ↦ y (p, s)) r‖ ^ 2) ≤
          (1 + δ_a) * (∑ p : n_a, ‖y (p, s)‖ ^ 2) := by
      intro s
      have hsupp_s : (Function.support (fun p : n_a ↦ y (p, s))).ncard ≤ k := by
        have hsub : Function.support (fun p : n_a ↦ y (p, s)) ⊆
            Prod.fst '' Function.support x := by
          intro p hp
          by_contra hnot
          apply hp
          have hx0 : (fun q : n_b ↦ x (p, q)) = 0 := by
            ext q
            by_contra hxq
            exact hnot ⟨(p, q), hxq, rfl⟩
          simp [y, hx0]
        calc (Function.support (fun p : n_a ↦ y (p, s))).ncard
            ≤ (Prod.fst '' Function.support x).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (Function.support x).ncard := Set.ncard_image_le (Set.toFinite _)
          _ ≤ k := hx
      exact hA' (fun p ↦ y (p, s)) hsupp_s
    constructor <;> rw [hnorm_y, Finset.mul_sum]
    · exact Finset.sum_le_sum fun s _ ↦ (hfiber s).1
    · exact Finset.sum_le_sum fun s _ ↦ (hfiber s).2
  have hx_nonneg : 0 ≤ ∑ pq : n_a × n_b, ‖x pq‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAB_nonneg : 0 ≤ ∑ rs : m_a × m_b, ‖((A ⊗ₖ B) *ᵥ x) rs‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 1 δ_a with ha | ha
    · exact (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hx_nonneg).trans hAB_nonneg
    · rcases le_or_gt 1 δ_b with hb | hb
      · exact (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hx_nonneg).trans hAB_nonneg
      · have hlow1 : (1 - δ_a) * ((1 - δ_b) * ∑ pq : n_a × n_b, ‖x pq‖ ^ 2) ≤
            (1 - δ_a) * ∑ s : m_b, ∑ p : n_a, ‖y (p, s)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hy_row.1 (by linarith)
        have hlow2 : (1 - (δ_a + δ_b + δ_a * δ_b)) * ∑ pq : n_a × n_b, ‖x pq‖ ^ 2 ≤
            (1 - δ_a) * ((1 - δ_b) * ∑ pq : n_a × n_b, ‖x pq‖ ^ 2) := by
          nlinarith
        exact hlow2.trans (hlow1.trans hy_col.1)
  · have hup1 : (1 + δ_a) * ∑ s : m_b, ∑ p : n_a, ‖y (p, s)‖ ^ 2 ≤
        (1 + δ_a) * ((1 + δ_b) * ∑ pq : n_a × n_b, ‖x pq‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hy_row.2 (by linarith)
    have hup2 : (1 + δ_a) * ((1 + δ_b) * ∑ pq : n_a × n_b, ‖x pq‖ ^ 2) =
        (1 + (δ_a + δ_b + δ_a * δ_b)) * ∑ pq : n_a × n_b, ‖x pq‖ ^ 2 := by
      ring
    exact hy_col.2.trans (hup1.trans_eq hup2)

/-- Joint non-vacuity witness showing that all hypotheses of `thm_main_specific` and
`thm_main_specific_omega` hold simultaneously with strict compression `m_t i < n_t i` and
`m_r i < n_r i`: taking `k i = i + 1`, `m i = 400 * (i + 1) ^ 2`, `n i = m i + 1`, and
DFT-conjugated `Matrix.augmentedIdentityDesign` precoders/combiners gives `2 * k i`-RIP at
`δ = 1 / 2 ∈ (0, 1)` while `n_t i / k i → ∞` and `n_r i / k i → ∞`. -/
private noncomputable def augId (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 < m then (if i.1 = j.1 then 1 else 0) else 1 / Real.sqrt m

private lemma hasRIPWith_augId {m s : ℕ} (hm : 1 ≤ m) (hms : 100 * s ≤ m) :
    (augId m).HasRIPWith s (1 / 10) := by
  classical
  refine Matrix.hasRIPWith_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩
  let y : Fin m → ℝ := fun i ↦ x (Fin.castSucc i)
  let c : ℝ := x (Fin.last m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_sq : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hx_norm : (∑ j : Fin (m + 1), ‖x j‖ ^ 2) = (∑ i : Fin m, (y i) ^ 2) + c ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs, y, c]
  have hmul : ∀ i : Fin m, (augId m *ᵥ x) i = y i + c / Real.sqrt m := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, augId, Matrix.of_apply]
    have hfirst : (∑ j : Fin m, (if (Fin.castSucc j).1 < m then
        (if i.1 = (Fin.castSucc j).1 then (1 : ℝ) else 0) else 1 / Real.sqrt m) *
        x (Fin.castSucc j)) = y i := by
      have hterm : ∀ j : Fin m, (if (Fin.castSucc j).1 < m then
          (if i.1 = (Fin.castSucc j).1 then (1 : ℝ) else 0) else 1 / Real.sqrt m) *
          x (Fin.castSucc j) = if i = j then y j else 0 := fun j ↦ by
        simp only [Fin.val_castSucc, j.isLt, ↓reduceIte, Fin.ext_iff, y]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hlast : (if (Fin.last m).1 < m then
        (if i.1 = (Fin.last m).1 then (1 : ℝ) else 0) else 1 / Real.sqrt m) *
        x (Fin.last m) = c / Real.sqrt m := by
      simp [c]
      ring
    rw [hfirst, hlast]
  have hAx_norm : (∑ i : Fin m, ‖(augId m *ᵥ x) i‖ ^ 2) =
      ((∑ i : Fin m, (y i) ^ 2) + c ^ 2) + (2 * c / Real.sqrt m) * (∑ i : Fin m, y i) := by
    have hterm : ∀ i : Fin m, ‖(augId m *ᵥ x) i‖ ^ 2 =
        (y i) ^ 2 + (2 * c / Real.sqrt m) * y i + c ^ 2 / (m : ℝ) := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, hmul i, add_sq, div_pow, hsqrt_sq]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hm_pos.ne']
    ring
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ y i ≠ 0
  have hS_card : S.card ≤ s := by
    have hsupp_eq : (S : Set (Fin m)) = Function.support y := by
      ext i
      simp [S, Function.mem_support]
    have hsub : Fin.castSucc '' Function.support y ⊆ Function.support x := by
      rintro _ ⟨i, hi, rfl⟩
      exact hi
    calc S.card = (Function.support y).ncard := by rw [← hsupp_eq, Set.ncard_coe_finset]
      _ = (Fin.castSucc '' Function.support y).ncard :=
          (Set.ncard_image_of_injective _ (Fin.castSucc_injective m)).symm
      _ ≤ (Function.support x).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ s := hx
  have hsum_y_sq : (∑ i : Fin m, y i) ^ 2 ≤ (s : ℝ) * ∑ i : Fin m, (y i) ^ 2 := by
    have hfilt : ∑ i : Fin m, y i = ∑ i ∈ S, 1 * y i := by
      simp only [one_mul, S]
      exact (Finset.sum_filter_ne_zero (s := Finset.univ) (f := y)).symm
    rw [hfilt]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) y
    have h1 : (∑ _i ∈ S, (1 : ℝ) ^ 2) ≤ (s : ℝ) := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hS_card
    have h2 : (∑ i ∈ S, (y i) ^ 2) ≤ ∑ i : Fin m, (y i) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact hcs.trans
      (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have herr_sq : ((2 * c / Real.sqrt m) * (∑ i : Fin m, y i)) ^ 2 ≤
      ((1 / 10 : ℝ) * ((∑ i : Fin m, (y i) ^ 2) + c ^ 2)) ^ 2 := by
    have hs_le : (s : ℝ) ≤ (m : ℝ) / 100 := by
      have hcast : (100 : ℝ) * (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hms
      linarith
    have hsy_nonneg : 0 ≤ ∑ i : Fin m, (y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h4am : 4 * c ^ 2 * (∑ i : Fin m, (y i) ^ 2) ≤
        ((∑ i : Fin m, (y i) ^ 2) + c ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((∑ i : Fin m, (y i) ^ 2) - c ^ 2)]
    calc ((2 * c / Real.sqrt m) * (∑ i : Fin m, y i)) ^ 2
        = (4 * c ^ 2 / (m : ℝ)) * (∑ i : Fin m, y i) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, hsqrt_sq]; ring
      _ ≤ (4 * c ^ 2 / (m : ℝ)) * ((s : ℝ) * ∑ i : Fin m, (y i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_y_sq (by positivity)
      _ ≤ (4 * c ^ 2 / (m : ℝ)) * (((m : ℝ) / 100) * ∑ i : Fin m, (y i) ^ 2) := by
          gcongr
      _ = (1 / 100 : ℝ) * (4 * c ^ 2 * ∑ i : Fin m, (y i) ^ 2) := by
          field_simp [hm_pos.ne']
      _ ≤ (1 / 100 : ℝ) * ((∑ i : Fin m, (y i) ^ 2) + c ^ 2) ^ 2 := by gcongr
      _ = ((1 / 10 : ℝ) * ((∑ i : Fin m, (y i) ^ 2) + c ^ 2)) ^ 2 := by ring
  have herr : |((2 * c / Real.sqrt m) * (∑ i : Fin m, y i))| ≤
      (1 / 10 : ℝ) * ((∑ i : Fin m, (y i) ^ 2) + c ^ 2) :=
    abs_le.mpr (abs_le_of_sq_le_sq' herr_sq (by positivity))
  rw [hx_norm, hAx_norm]
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  constructor <;> linarith

theorem exists_mimo_rip_witness_thm_main_specific :
    ∃ (δ : ℝ) (n_t n_r m_t m_r k : ℕ → ℕ)
      (F : ∀ i, Matrix (Fin (n_t i)) (Fin (m_t i)) ℂ)
      (W : ∀ i, Matrix (Fin (n_r i)) (Fin (m_r i)) ℂ),
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ᶠ i in Filter.atTop, 1 ≤ k i) ∧
      (∀ᶠ i in Filter.atTop, m_t i < n_t i ∧ m_r i < n_r i) ∧
      Filter.Tendsto (fun i ↦ (n_t i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun i ↦ (n_r i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ᶠ i in Filter.atTop,
        (mimoSensingMatrix (F i) (Matrix.dftMatrix (n_t i))
          (W i) (Matrix.dftMatrix (n_r i))).HasRIPWith (2 * k i) δ) := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  let m : ℕ → ℕ := fun i ↦ 400 * (i + 1) ^ 2
  let n : ℕ → ℕ := fun i ↦ m i + 1
  let A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℝ := fun i ↦ augId (m i)
  let M : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℂ :=
    fun i ↦ (A i).map (algebraMap ℝ ℂ)
  let F : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℂ :=
    fun i ↦ Matrix.dftMatrix (n i) * (M i)ᴴ
  have htend : Filter.Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine Filter.eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
    have hki_pos : (0 : ℝ) < (k i : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have hmn : (m i : ℝ) / (k i : ℝ) ≤ (n i : ℝ) / (k i : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hki_pos.le
      exact_mod_cast Nat.le_succ (m i)
    have hki : ((i : ℝ) + 1) ≠ 0 := by positivity
    have hdiv : (m i : ℝ) / (k i : ℝ) = 400 * ((i : ℝ) + 1) := by
      simp only [m, k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      field_simp [hki]
    have hi_cast : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
    linarith
  refine ⟨1 / 2, n, n, m, m, k, F, F, ⟨by norm_num, by norm_num⟩,
    Filter.Eventually.of_forall (fun i ↦ Nat.succ_le_succ (Nat.zero_le i)),
    Filter.Eventually.of_forall (fun i ↦ ⟨Nat.lt_succ_self (m i), Nat.lt_succ_self (m i)⟩),
    htend, htend, Filter.Eventually.of_forall fun i ↦ ?_⟩
  have hne : NeZero (n i) := ⟨by dsimp [n, m]; omega⟩
  have hU : (Matrix.dftMatrix (n i))ᴴ * Matrix.dftMatrix (n i) = 1 :=
    Matrix.dftMatrix_conjTranspose_mul_self (n i)
  have hrx : rxBlockMatrix (F i) (Matrix.dftMatrix (n i)) = M i := by
    rw [rxBlockMatrix_def]
    dsimp [F]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  have htx : txBlockMatrix (F i) (Matrix.dftMatrix (n i)) = M i := by
    rw [txBlockMatrix_def]
    dsimp [F]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hU,
      Matrix.mul_one]
    ext r c
    simp [M]
  have hm1 : 1 ≤ m i := by
    have hsq : 1 ≤ (i + 1) ^ 2 := Nat.one_le_pow 2 (i + 1) (Nat.succ_pos i)
    dsimp [m]
    omega
  have hms : 100 * (2 * k i) ≤ m i := by
    have hsq : i + 1 ≤ (i + 1) ^ 2 := by nlinarith
    dsimp [m, k]
    omega
  have hA_rip : (A i).HasRIPWith (2 * k i) (1 / 10) := hasRIPWith_augId hm1 hms
  have hM_rip : (M i).HasRIPWith (2 * k i) (1 / 10) :=
    (Matrix.hasRIPWith_map_ofReal_iff (A i) (2 * k i) (1 / 10)).mpr hA_rip
  rw [mimoSensingMatrix_def, htx, hrx]
  exact Matrix.hasRIPWith_mono_const (by norm_num) (hasRIPWith_kronecker hM_rip hM_rip)

end Papers.arxiv_2101_07287
