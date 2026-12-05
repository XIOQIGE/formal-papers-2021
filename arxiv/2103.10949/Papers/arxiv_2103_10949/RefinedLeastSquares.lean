module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ofir Lindenbaum and Stefan Steinerberger, "Refined Least Squares for Support Recovery",
arXiv:2103.10949 (v1), https://arxiv.org/abs/2103.10949. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_10949.LeastSquaresGeometry
public import Mathlib.Basic.Real.Sign
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Refined Least Squares: Subsampling, Column Peeling, OMP Flip, and Algorithm 1

Formalizes subsampling, ensemble averaging, greedy column peeling, Orthogonal Matching Pursuit (OMP)
final step, and Algorithm 1 of Lindenbaum–Steinerberger (`arXiv:2103.10949v1`, §§2.1–2.2, 3):
- Row/column submatrices (`rowSubmatrix`, `rowSubvector`, `colSubmatrix`) and RAWLS/RLS subset
  schedules (`rawlsSubsetSize`, `IsRlsSubsetSize`, `exists_isRlsSubsetSize`).
- Subsampled & ensemble least-squares estimators (`subsampledLeastSquares`, `ensembleLeastSquares`).
- Column peeling (`peelResidual`), OMP single-spike recovery (`ompCorrelation*`), and printed-sign
  counterexample (`real_sign_max_ne_real_sign_argMax`).
- Faithful Algorithm 1 (`rlsMajorityVote`, `rlsPeelStep`, `rlsPeelRun`, `rlsRecoverSupport`),
  ensemble-majority, per-step, and OMP-margin recovery theorems, and `1 × 2` / `2 × 3` witnesses.
-/

public section

namespace Papers.arxiv_2103_10949

open Matrix

/-! ### Row-subsampled estimators, active column restriction, and ensemble averaging -/

section SubsamplingAndEnsemble

/-- Reduction `X_A` of `X : Matrix m n R` to rows indexed by `A : Finset m`. -/
def rowSubmatrix {m n R : Type*} (X : Matrix m n R) (A : Finset m) : Matrix A n R :=
  X.submatrix (Subtype.val : A → m) id

/-- Definitional unfolding of `rowSubmatrix`. -/
theorem rowSubmatrix_def {m n R : Type*} (X : Matrix m n R) (A : Finset m) :
    rowSubmatrix X A = X.submatrix (Subtype.val : A → m) id := by rfl

/-- Entrywise evaluation of `rowSubmatrix`. -/
@[simp, grind =]
theorem rowSubmatrix_apply {m n R : Type*} (X : Matrix m n R) (A : Finset m) (i : A) (j : n) :
    rowSubmatrix X A i j = X i.1 j := by rfl

/-- Restriction `y_A` of `y : m → R` to coordinates indexed by `A : Finset m`. -/
def rowSubvector {m R : Type*} (y : m → R) (A : Finset m) : A → R :=
  y ∘ (Subtype.val : A → m)

/-- Definitional unfolding of `rowSubvector`. -/
theorem rowSubvector_def {m R : Type*} (y : m → R) (A : Finset m) :
    rowSubvector y A = y ∘ (Subtype.val : A → m) := by rfl

/-- Coordinatewise evaluation of `rowSubvector`. -/
@[simp, grind =]
theorem rowSubvector_apply {m R : Type*} (y : m → R) (A : Finset m) (i : A) :
    rowSubvector y A i = y i.1 := by rfl

/-- Restricting `X *ᵥ θ` to rows `A` coincides with `rowSubmatrix X A *ᵥ θ`. -/
@[simp]
theorem rowSubvector_mulVec {m n R : Type*} [Fintype n] [Semiring R]
    (X : Matrix m n R) (θ : n → R) (A : Finset m) :
    rowSubvector (X *ᵥ θ) A = rowSubmatrix X A *ᵥ θ := by rfl

/-- Restricting `linearObservation X θ ω` to rows `A` yields
`linearObservation (rowSubmatrix X A) θ (rowSubvector ω A)`. -/
@[simp]
theorem rowSubvector_linearObservation {m n R : Type*} [Fintype n] [Semiring R]
    (X : Matrix m n R) (θ : n → R) (ω : m → R) (A : Finset m) :
    rowSubvector (linearObservation X θ ω) A =
      linearObservation (rowSubmatrix X A) θ (rowSubvector ω A) := by
  rw [linearObservation_def, linearObservation_def]; rfl

/-- Column submatrix restricting `X : Matrix m n R` to active columns `B : Finset n`. -/
def colSubmatrix {m n R : Type*} (X : Matrix m n R) (B : Finset n) : Matrix m B R :=
  X.submatrix id (Subtype.val : B → n)

/-- Definitional unfolding of `colSubmatrix`. -/
theorem colSubmatrix_def {m n R : Type*} (X : Matrix m n R) (B : Finset n) :
    colSubmatrix X B = X.submatrix id (Subtype.val : B → n) := by rfl

/-- Entrywise evaluation of `colSubmatrix`. -/
@[simp, grind =]
theorem colSubmatrix_apply {m n R : Type*} (X : Matrix m n R) (B : Finset n) (i : m) (j : B) :
    colSubmatrix X B i j = X i j.1 := by rfl

/-- RAWLS equation-subset cardinality `⌊(3 / 5) * min D N⌋`. -/
noncomputable def rawlsSubsetSize (N D : ℕ) : ℕ := Nat.floor ((3 / 5 : ℝ) * min D N)

/-- The RAWLS subset size `rawlsSubsetSize N D` never exceeds `min D N`. -/
theorem rawlsSubsetSize_le_min (N D : ℕ) : rawlsSubsetSize N D ≤ min D N := by
  refine Nat.floor_le_of_le ?_; push_cast
  linarith [show (0 : ℝ) ≤ min (D : ℝ) (N : ℝ) by positivity]

/-- Predicate asserting `n₀ ∈ [(17 / 20) * min D_k N, (9 / 10) * min D_k N]`. -/
def IsRlsSubsetSize (N D_k n₀ : ℕ) : Prop :=
  (17 / 20 : ℝ) * min D_k N ≤ n₀ ∧ (n₀ : ℝ) ≤ (9 / 10 : ℝ) * min D_k N

/-- Any RLS subset size `n₀` satisfying `IsRlsSubsetSize N D_k n₀` is at most `min D_k N`. -/
theorem IsRlsSubsetSize.le_min {N D_k n₀ : ℕ} (h : IsRlsSubsetSize N D_k n₀) :
    n₀ ≤ min D_k N := by
  rw [← @Nat.cast_le ℝ]
  have h2 : (n₀ : ℝ) ≤ (9 / 10 : ℝ) * min (D_k : ℝ) (N : ℝ) := by simpa using h.2
  push_cast; linarith [show (0 : ℝ) ≤ min (D_k : ℝ) (N : ℝ) by positivity]

/-- Whenever `20 ≤ min D_k N`, there exists an integer `n₀` with `IsRlsSubsetSize N D_k n₀`. -/
theorem exists_isRlsSubsetSize {N D_k : ℕ} (h : 20 ≤ min D_k N) :
    ∃ n₀, IsRlsSubsetSize N D_k n₀ := by
  refine ⟨Nat.floor ((9 / 10 : ℝ) * min D_k N), ?_, Nat.floor_le (by positivity)⟩
  have h20 : (20 : ℝ) ≤ min (D_k : ℝ) (N : ℝ) := by exact_mod_cast h
  have hlt := Nat.lt_floor_add_one ((9 / 10 : ℝ) * min (D_k : ℝ) (N : ℝ))
  push_cast; linarith

/-- Subsampled minimum-`ℓ²`-norm least-squares estimator `X_A^\dagger y_A` on rows `A`. -/
noncomputable def subsampledLeastSquares {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) (y : m → ℝ) (A : Finset m) : n → ℝ :=
  minNormLeastSquares (rowSubmatrix X A) (rowSubvector y A)

/-- Definitional unfolding of `subsampledLeastSquares`. -/
theorem subsampledLeastSquares_def {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) (y : m → ℝ) (A : Finset m) :
    subsampledLeastSquares X y A =
      minNormLeastSquares (rowSubmatrix X A) (rowSubvector y A) := by rfl

/-- Variational characterization of `subsampledLeastSquares X y A`. -/
theorem eq_subsampledLeastSquares_iff_isLeastSquares_minNorm {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) (y : m → ℝ) (A : Finset m) (θ : n → ℝ) :
    θ = subsampledLeastSquares X y A ↔
      (∀ θ', ‖WithLp.toLp 2 (rowSubmatrix X A *ᵥ θ - rowSubvector y A)‖ ≤
          ‖WithLp.toLp 2 (rowSubmatrix X A *ᵥ θ' - rowSubvector y A)‖) ∧
        ∀ θ', (∀ θ'', ‖WithLp.toLp 2 (rowSubmatrix X A *ᵥ θ' - rowSubvector y A)‖ ≤
            ‖WithLp.toLp 2 (rowSubmatrix X A *ᵥ θ'' - rowSubvector y A)‖) →
          ‖WithLp.toLp 2 θ‖ ≤ ‖WithLp.toLp 2 θ'‖ := by
  rw [subsampledLeastSquares_def, ← eq_minNormLeastSquares_iff_isLeastSquares_minNorm]

/-- Signal-cancellation identity on any equation subset `A`. -/
@[simp]
theorem subsampledLeastSquares_linearObservation_sub {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) (θ : n → ℝ) (ω : m → ℝ) (A : Finset m) :
    subsampledLeastSquares X (linearObservation X θ ω) A -
        subsampledLeastSquares X (X *ᵥ θ) A =
      (rowSubmatrix X A).pinv *ᵥ rowSubvector ω A := by
  rw [subsampledLeastSquares_def, subsampledLeastSquares_def, rowSubvector_linearObservation,
    rowSubvector_mulVec, minNormLeastSquares_linearObservation_sub]

/-- Ensemble-averaged subsampled least-squares estimator over a finite family `As`. -/
noncomputable def ensembleLeastSquares {m n r : Type*} [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (y : m → ℝ) (As : r → Finset m) : n → ℝ :=
  (Fintype.card r : ℝ)⁻¹ • ∑ i : r, subsampledLeastSquares X y (As i)

/-- Definitional unfolding of `ensembleLeastSquares`. -/
theorem ensembleLeastSquares_def {m n r : Type*} [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (y : m → ℝ) (As : r → Finset m) :
    ensembleLeastSquares X y As =
      (Fintype.card r : ℝ)⁻¹ • ∑ i : r, subsampledLeastSquares X y (As i) := by rfl

/-- Signal-cancellation decomposition for `ensembleLeastSquares`. -/
theorem ensembleLeastSquares_linearObservation_sub {m n r : Type*} [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (θ : n → ℝ) (ω : m → ℝ) (As : r → Finset m) :
    ensembleLeastSquares X (linearObservation X θ ω) As -
        ensembleLeastSquares X (X *ᵥ θ) As =
      (Fintype.card r : ℝ)⁻¹ •
        ∑ i : r, (rowSubmatrix X (As i)).pinv *ᵥ rowSubvector ω (As i) := by
  rw [ensembleLeastSquares_def, ensembleLeastSquares_def, ← smul_sub, ← Finset.sum_sub_distrib]
  simp only [subsampledLeastSquares_linearObservation_sub]

/-- Averaging a constant equation subset `fun _ ↦ A` recovers `subsampledLeastSquares X y A`. -/
@[simp]
theorem ensembleLeastSquares_const {m n r : Type*} [Fintype n] [Fintype r] [Nonempty r]
    (X : Matrix m n ℝ) (y : m → ℝ) (A : Finset m) :
    ensembleLeastSquares X y (fun _ : r ↦ A) = subsampledLeastSquares X y A := by
  have hne : (Fintype.card r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ensembleLeastSquares_def, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

end SubsamplingAndEnsemble

/-! ### Greedy column peeling and OMP flip -/

section PeelingAndOMP

/-- Greedy peeling residual `y - c • X^ℓ` subtracting `c` times column `ℓ` of `X` from `y`. -/
def peelResidual {m n R : Type*} [Ring R] (X : Matrix m n R) (y : m → R) (ℓ : n) (c : R) : m → R :=
  y - c • fun i ↦ X i ℓ

/-- Definitional unfolding of `peelResidual`. -/
theorem peelResidual_def {m n R : Type*} [Ring R]
    (X : Matrix m n R) (y : m → R) (ℓ : n) (c : R) :
    peelResidual X y ℓ c = y - c • fun i ↦ X i ℓ := by rfl

/-- Coordinatewise evaluation of `peelResidual`. -/
@[simp, grind =]
theorem peelResidual_apply {m n R : Type*} [Ring R]
    (X : Matrix m n R) (y : m → R) (ℓ : n) (c : R) (i : m) :
    peelResidual X y ℓ c i = y i - c * X i ℓ := by rfl

/-- Subtracting `θ ℓ` times column `ℓ` from `linearObservation X θ ω` yields
`linearObservation X (Function.update θ ℓ 0) ω`. -/
theorem peelResidual_linearObservation_eq {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (X : Matrix m n R) (θ : n → R) (ω : m → R) (ℓ : n) :
    peelResidual X (linearObservation X θ ω) ℓ (θ ℓ) =
      linearObservation X (Function.update θ ℓ 0) ω := by
  ext i
  simp only [peelResidual_apply, linearObservation_apply, mulVec, dotProduct]
  have h1 := (Finset.add_sum_erase (Finset.univ : Finset n) (fun j ↦ X i j * θ j)
    (Finset.mem_univ ℓ)).symm
  have h2 : ∑ j : n, X i j * Function.update θ ℓ 0 j = ∑ j ∈ Finset.univ.erase ℓ, X i j * θ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ), Function.update_self, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, h2, mul_comm (θ ℓ) (X i ℓ)]; ring

/-- Removing column `ℓ` from `X` and restricting `θ` to `{j : n // j ≠ ℓ}` agrees with
`X *ᵥ Function.update θ ℓ 0`. -/
theorem submatrix_ne_mulVec_eq_mulVec_update_zero {m n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] (X : Matrix m n R) (θ : n → R) (ℓ : n) :
    X.submatrix id (Subtype.val : {j : n // j ≠ ℓ} → n) *ᵥ (fun j ↦ θ j.1) =
      X *ᵥ Function.update θ ℓ 0 := by
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ), Function.update_self, mul_zero, zero_add]
  refine Finset.sum_bij (fun (j : {j : n // j ≠ ℓ}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by rw [Function.update_of_ne j.2])

/-- Orthogonal Matching Pursuit (OMP) correlation score `|⟨y, g_j⟩|`. -/
def ompCorrelation {m n : Type*} [Fintype m] (X : Matrix m n ℝ) (y : m → ℝ) (j : n) : ℝ :=
  |dotProduct y (fun i ↦ X i j)|

/-- Definitional unfolding of `ompCorrelation`. -/
theorem ompCorrelation_def {m n : Type*} [Fintype m] (X : Matrix m n ℝ) (y : m → ℝ) (j : n) :
    ompCorrelation X y j = |dotProduct y (fun i ↦ X i j)| := by rfl

/-- The OMP correlation with the zero observation vector vanishes. -/
@[simp]
theorem ompCorrelation_zero_right {m n : Type*} [Fintype m] (X : Matrix m n ℝ) (j : n) :
    ompCorrelation X 0 j = 0 := by rw [ompCorrelation_def, zero_dotProduct, abs_zero]

/-- The OMP correlation against any column of the zero matrix vanishes. -/
@[simp]
theorem ompCorrelation_zero_left {m n : Type*} [Fintype m] (y : m → ℝ) (j : n) :
    ompCorrelation (0 : Matrix m n ℝ) y j = 0 := by simp [ompCorrelation_def]

/-- Sign invariance of `ompCorrelation` in the observation vector `y`. -/
@[simp]
theorem ompCorrelation_neg {m n : Type*} [Fintype m] (X : Matrix m n ℝ) (y : m → ℝ) (j : n) :
    ompCorrelation X (-y) j = ompCorrelation X y j := by
  rw [ompCorrelation_def, ompCorrelation_def, neg_dotProduct, abs_neg]

/-- **OMP flip single-spike recovery under bounded noise.** -/
theorem ompCorrelation_lt_of_margin {m n : Type*} [Fintype m]
    (X : Matrix m n ℝ) (ω : m → ℝ) {j₀ : n} {s : ℝ} (hs : |s| = 1)
    (hmargin : ∀ j ≠ j₀,
      |dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j)| +
        |dotProduct ω (fun i ↦ X i j)| +
          |dotProduct ω (fun i ↦ X i j₀)| <
            dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j₀)) :
    ∀ j ≠ j₀,
      ompCorrelation X ((s • fun i ↦ X i j₀) + ω) j <
        ompCorrelation X ((s • fun i ↦ X i j₀) + ω) j₀ := by
  intro j hj
  let g : n → m → ℝ := fun k i ↦ X i k
  have hself : 0 ≤ dotProduct (g j₀) (g j₀) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (X i j₀)
  have hupper : ompCorrelation X (s • g j₀ + ω) j ≤
      |dotProduct (g j₀) (g j)| + |dotProduct ω (g j)| := by
    rw [ompCorrelation_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
    calc |s * dotProduct (g j₀) (g j) + dotProduct ω (g j)|
        ≤ |s * dotProduct (g j₀) (g j)| + |dotProduct ω (g j)| := abs_add_le _ _
      _ = |dotProduct (g j₀) (g j)| + |dotProduct ω (g j)| := by rw [abs_mul, hs, one_mul]
  have hlower : dotProduct (g j₀) (g j₀) ≤
      ompCorrelation X (s • g j₀ + ω) j₀ + |dotProduct ω (g j₀)| := by
    calc dotProduct (g j₀) (g j₀) = |s * dotProduct (g j₀) (g j₀)| := by
          rw [abs_mul, hs, one_mul, abs_of_nonneg hself]
      _ = |(s * dotProduct (g j₀) (g j₀) + dotProduct ω (g j₀)) + (-dotProduct ω (g j₀))| := by
        ring_nf
      _ ≤ |s * dotProduct (g j₀) (g j₀) + dotProduct ω (g j₀)| + |-dotProduct ω (g j₀)| :=
        abs_add_le _ _
      _ = ompCorrelation X (s • g j₀ + ω) j₀ + |dotProduct ω (g j₀)| := by
          rw [abs_neg, ompCorrelation_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith [hmargin j hj]

/-- **Noiseless OMP single-spike recovery.** -/
theorem ompCorrelation_smul_lt_of_incoherent {m n : Type*} [Fintype m]
    (X : Matrix m n ℝ) {j₀ : n} {s : ℝ} (hs : |s| = 1)
    (hinc : ∀ j ≠ j₀,
      |dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j)| <
        dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j₀)) :
    ∀ j ≠ j₀,
      ompCorrelation X (s • fun i ↦ X i j₀) j <
        ompCorrelation X (s • fun i ↦ X i j₀) j₀ :=
  fun j hj ↦ by
    simpa only [add_zero] using ompCorrelation_lt_of_margin X 0 hs
      (fun k hk ↦ by simpa only [zero_dotProduct, abs_zero, add_zero] using hinc k hk) j hj

end PeelingAndOMP

/-! ### Full `k`-step Refined Least Squares algorithm (Algorithm 1) -/

section AlgorithmOne

/-- Deterministic maximizer of `f : α → β` over `s : Finset α`, returning `fallback` if empty. -/
noncomputable def finsetArgMax {α β : Type*} [LinearOrder β]
    (s : Finset α) (f : α → β) (fallback : α) : α :=
  if h : s.Nonempty then Classical.choose (Finset.exists_max_image s f h) else fallback

/-- Whenever `s` is nonempty, `finsetArgMax s f fallback` belongs to `s`. -/
theorem finsetArgMax_mem {α β : Type*} [LinearOrder β]
    {s : Finset α} (hs : s.Nonempty) (f : α → β) (fallback : α) :
    finsetArgMax s f fallback ∈ s := by
  unfold finsetArgMax; split_ifs
  exact (Classical.choose_spec (Finset.exists_max_image s f hs)).1

/-- Every element `x ∈ s` has objective value at most `f (finsetArgMax s f fallback)`. -/
theorem le_finsetArgMax {α β : Type*} [LinearOrder β]
    {s : Finset α} {x : α} (hx : x ∈ s) (f : α → β) (fallback : α) :
    f x ≤ f (finsetArgMax s f fallback) := by
  have hs : s.Nonempty := ⟨x, hx⟩
  unfold finsetArgMax; split_ifs
  exact (Classical.choose_spec (Finset.exists_max_image s f hs)).2 x hx

/-- If `x₀ ∈ s` strictly maximizes `f` on `s`, then `finsetArgMax s f fallback = x₀`. -/
theorem finsetArgMax_eq_of_strict_max {α β : Type*} [LinearOrder β]
    {s : Finset α} {f : α → β} {x₀ : α} (hx₀ : x₀ ∈ s)
    (hmax : ∀ x ∈ s, x ≠ x₀ → f x < f x₀) (fallback : α) :
    finsetArgMax s f fallback = x₀ := by
  by_contra hne
  exact not_lt_of_ge (le_finsetArgMax hx₀ f fallback)
    (hmax _ (finsetArgMax_mem ⟨x₀, hx₀⟩ f fallback) hne)

/-- For a real ternary signal `θ`, `Real.sign v = θ j` whenever `j ∈ signalSupport θ` and
`0 < θ j * v`. -/
theorem real_sign_eq_of_isTernarySignal_of_mul_pos {n : Type*} [Fintype n] {θ : n → ℝ}
    (hθ : IsTernarySignal θ) {j : n} (hj : j ∈ signalSupport θ) {v : ℝ} (hv : 0 < θ j * v) :
    Real.sign v = θ j := by
  have hne : θ j ≠ 0 := mem_signalSupport_iff.mp hj
  rcases (isTernarySignal_iff.mp hθ) j with h | h | h
  · rw [h] at hv ⊢; exact Real.sign_of_neg (by linarith)
  · exact absurd h hne
  · rw [h] at hv ⊢; exact Real.sign_of_pos (by linarith)

/-- Printed-sign discrepancy counterexample: for `v = ![-1, 1 / 2]`, `ℓ = arg max_j |v j| = 0`
has `Real.sign (v ℓ) = -1`, whereas `Real.sign (max_j v_j) = 1 ≠ -1`. -/
theorem real_sign_max_ne_real_sign_argMax :
    let v : Fin 2 → ℝ := ![-1, 1 / 2]
    let ℓ := finsetArgMax Finset.univ (fun j ↦ |v j|) 0
    ℓ = 0 ∧ Real.sign (v ℓ) = -1 ∧
      Real.sign (Finset.univ.sup' Finset.univ_nonempty v) ≠ Real.sign (v ℓ) := by
  intro v ℓ
  have hℓ : ℓ = 0 := finsetArgMax_eq_of_strict_max (Finset.mem_univ 0) (fun j _ hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · simp [v]; norm_num) 0
  have hvℓ : Real.sign (v ℓ) = -1 := by rw [hℓ]; exact Real.sign_of_neg (by simp [v])
  have hsup : Finset.univ.sup' Finset.univ_nonempty v = 1 / 2 := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [v]; norm_num)
    (Finset.le_sup' v (Finset.mem_univ 1))
  refine ⟨hℓ, hvℓ, ?_⟩
  rw [hvℓ, hsup, Real.sign_of_pos (by norm_num)]; norm_num

/-- Majority-vote aggregation over `r` candidate selections `votes : r → n`. -/
noncomputable def rlsMajorityVote {n r : Type*} [Fintype r]
    (votes : r → n) (fallback : n) : n := by
  classical
  exact if IsEmpty r then fallback
    else finsetArgMax (insert fallback (Finset.univ.image votes))
      (fun j ↦ (Finset.univ.filter fun i ↦ votes i = j).card) fallback

private lemma rlsMajorityVote_eq_of_isEmpty {n r : Type*} [Fintype r]
    (he : IsEmpty r) (votes : r → n) (fallback : n) :
    rlsMajorityVote votes fallback = fallback := by
  classical
  unfold rlsMajorityVote; exact ite_eq_left he

private lemma rlsMajorityVote_eq_of_nonempty {n r : Type*} [DecidableEq n] [Fintype r]
    (hne : ¬ IsEmpty r) (votes : r → n) (fallback : n) :
    rlsMajorityVote votes fallback =
      finsetArgMax (insert fallback (Finset.univ.image votes))
        (fun j ↦ (Finset.univ.filter fun i ↦ votes i = j).card) fallback := by
  classical
  unfold rlsMajorityVote; rw [ite_eq_right hne]; congr!

/-- Every element `j : n` receives at most as many votes as `rlsMajorityVote votes fallback`. -/
theorem card_vote_le_rlsMajorityVote {n r : Type*} [DecidableEq n] [Fintype r]
    (votes : r → n) (fallback : n) (j : n) :
    (Finset.univ.filter fun i ↦ votes i = j).card ≤
      (Finset.univ.filter fun i ↦ votes i = rlsMajorityVote votes fallback).card := by
  classical
  by_cases hEmpty : IsEmpty r
  · rw [rlsMajorityVote_eq_of_isEmpty hEmpty]; simp
  · rw [rlsMajorityVote_eq_of_nonempty hEmpty]
    by_cases hj : j ∈ insert fallback (Finset.univ.image votes)
    · exact le_finsetArgMax hj (fun k ↦ (Finset.univ.filter fun i ↦ votes i = k).card) fallback
    · have hzero : (Finset.univ.filter fun i ↦ votes i = j).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun i _ hij ↦ hj (hij ▸ Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem votes (Finset.mem_univ i)))
      omega

/-- **Strict-majority vote recovery.** If `j₀` receives strictly more than half of `Fintype.card r`
votes, then `rlsMajorityVote votes fallback = j₀`. -/
theorem rlsMajorityVote_eq_of_strict_majority {n r : Type*} [DecidableEq n] [Fintype r]
    {votes : r → n} {j₀ : n}
    (hmaj : Fintype.card r < 2 * (Finset.univ.filter fun i ↦ votes i = j₀).card)
    (fallback : n) :
    rlsMajorityVote votes fallback = j₀ := by
  classical
  obtain ⟨i₀, hi₀⟩ :=
    Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i ↦ votes i = j₀).card)
  rw [Finset.mem_filter] at hi₀
  have hj₀_mem : j₀ ∈ insert fallback (Finset.univ.image votes) :=
    Finset.mem_insert_of_mem (hi₀.2 ▸ Finset.mem_image_of_mem votes (Finset.mem_univ i₀))
  rw [rlsMajorityVote_eq_of_nonempty (not_isEmpty_iff.mpr ⟨i₀⟩)]
  refine finsetArgMax_eq_of_strict_max (β := ℕ) hj₀_mem (fun j _ hj ↦ ?_) fallback
  let s₀ := Finset.univ.filter fun i ↦ votes i = j₀
  let s := Finset.univ.filter fun i ↦ votes i = j
  have hdisj : Disjoint s₀ s :=
    Finset.disjoint_filter.mpr fun i _ hi₀' hij ↦ hj (hij.symm.trans hi₀')
  have hunion : (s₀ ∪ s).card ≤ Fintype.card r :=
    Finset.card_univ (α := r) ▸ Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  dsimp only [s₀, s] at hunion ⊢
  omega

/-- One greedy peeling iteration of Algorithm 1 (Refined Least Squares): restricts `X` to active
columns `colSubmatrix X active`, computes ensemble estimates `ens r`, votes for `ℓ` by coordinate
magnitude argmax, votes for `c` by `Real.sign (ens r ⟨ℓ, hℓ⟩)`, and peels `ℓ`. -/
noncomputable def rlsPeelStep {m n : Type*} [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) (y : m → ℝ) (active : Finset n)
    (As : Fin R → Fin l → Finset m) (fallback : n) : n × (m → ℝ) × Finset n :=
  let ens : Fin R → active → ℝ := fun r ↦ ensembleLeastSquares (colSubmatrix X active) y (As r)
  let score : Fin R → n → ℝ := fun r j ↦ if hj : j ∈ active then |ens r ⟨j, hj⟩| else 0
  let votes : Fin R → n := fun r ↦ finsetArgMax active (score r) fallback
  let ℓ : n := rlsMajorityVote votes fallback
  let c : ℝ :=
    if hℓ : ℓ ∈ active then rlsMajorityVote (fun r ↦ Real.sign (ens r ⟨ℓ, hℓ⟩)) 0 else 0
  (ℓ, peelResidual X y ℓ c, active.erase ℓ)

/-- Definitional unfolding of `rlsPeelStep`. -/
theorem rlsPeelStep_def {m n : Type*} [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) (y : m → ℝ) (active : Finset n)
    (As : Fin R → Fin l → Finset m) (fallback : n) :
    rlsPeelStep X y active As fallback =
      let ens : Fin R → active → ℝ := fun r ↦ ensembleLeastSquares (colSubmatrix X active) y (As r)
      let score : Fin R → n → ℝ := fun r j ↦ if hj : j ∈ active then |ens r ⟨j, hj⟩| else 0
      let votes : Fin R → n := fun r ↦ finsetArgMax active (score r) fallback
      let ℓ : n := rlsMajorityVote votes fallback
      let c : ℝ :=
        if hℓ : ℓ ∈ active then rlsMajorityVote (fun r ↦ Real.sign (ens r ⟨ℓ, hℓ⟩)) 0 else 0
      (ℓ, peelResidual X y ℓ c, active.erase ℓ) := by rfl

/-- The updated active coordinate set returned by `rlsPeelStep` is `active.erase ℓ`. -/
@[simp]
theorem rlsPeelStep_snd_snd {m n : Type*} [DecidableEq n] {R l : ℕ} (X : Matrix m n ℝ)
    (y : m → ℝ) (active : Finset n) (As : Fin R → Fin l → Finset m) (fallback : n) :
    (rlsPeelStep X y active As fallback).2.2 =
      active.erase (rlsPeelStep X y active As fallback).1 := by rfl

/-- State `(selected, residual, active)` after `t` greedy peeling iterations of Algorithm 1. -/
noncomputable def rlsPeelRun {m n : Type*} [Fintype n] [DecidableEq n] {R l : ℕ}
    (X : Matrix m n ℝ) (y : m → ℝ) (As : ℕ → Fin R → Fin l → Finset m) (fallback : n) :
    ℕ → Finset n × (m → ℝ) × Finset n
  | 0 => (∅, y, Finset.univ)
  | t + 1 =>
      let st := rlsPeelRun X y As fallback t
      let step := rlsPeelStep X st.2.1 st.2.2 (As t) fallback
      (insert step.1 st.1, step.2.1, step.2.2)

/-- Zero-step unfolding of `rlsPeelRun`. -/
@[simp]
theorem rlsPeelRun_zero {m n : Type*} [Fintype n] [DecidableEq n] {R l : ℕ}
    (X : Matrix m n ℝ) (y : m → ℝ) (As : ℕ → Fin R → Fin l → Finset m) (fallback : n) :
    rlsPeelRun X y As fallback 0 = (∅, y, Finset.univ) := by rfl

/-- Successor-step unfolding of `rlsPeelRun`. -/
@[simp]
theorem rlsPeelRun_succ {m n : Type*} [Fintype n] [DecidableEq n] {R l : ℕ}
    (X : Matrix m n ℝ) (y : m → ℝ) (As : ℕ → Fin R → Fin l → Finset m) (fallback : n) (t : ℕ) :
    rlsPeelRun X y As fallback (t + 1) =
      let st := rlsPeelRun X y As fallback t
      let step := rlsPeelStep X st.2.1 st.2.2 (As t) fallback
      (insert step.1 st.1, step.2.1, step.2.2) := by rfl

/-- Full `k`-step Refined Least Squares (RLS) support-recovery algorithm (Algorithm 1). -/
noncomputable def rlsRecoverSupport {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) (y : m → ℝ) (k : ℕ)
    (As : ℕ → Fin R → Fin l → Finset m) (fallback : n) : Finset n :=
  if k = 0 then ∅
  else
    let st := rlsPeelRun X y As fallback (k - 1)
    if st.2.2.Nonempty then
      insert (finsetArgMax st.2.2 (fun j ↦ ompCorrelation X st.2.1 j) fallback) st.1
    else st.1

/-- Definitional unfolding of `rlsRecoverSupport`. -/
theorem rlsRecoverSupport_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) (y : m → ℝ) (k : ℕ)
    (As : ℕ → Fin R → Fin l → Finset m) (fallback : n) :
    rlsRecoverSupport X y k As fallback =
      if k = 0 then ∅
      else
        let st := rlsPeelRun X y As fallback (k - 1)
        if st.2.2.Nonempty then
          insert (finsetArgMax st.2.2 (fun j ↦ ompCorrelation X st.2.1 j) fallback) st.1
        else st.1 := by rfl

/-- When target sparsity `k = 0`, `rlsRecoverSupport` returns `∅`. -/
@[simp]
theorem rlsRecoverSupport_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) (y : m → ℝ)
    (As : ℕ → Fin R → Fin l → Finset m) (fallback : n) :
    rlsRecoverSupport X y 0 As fallback = ∅ := by simp [rlsRecoverSupport_def]

private lemma peelStep_spec_of_ensemble_majority {m n : Type*} [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) (θ : n → ℝ) (y : m → ℝ) (active : Finset n)
    (As : Fin R → Fin l → Finset m) (fallback : n)
    (hmaj_ex : ∃ ℓ₀, ∃ hℓ₀ : ℓ₀ ∈ active, ℓ₀ ∈ signalSupport θ ∧
      Fintype.card (Fin R) < 2 * (Finset.univ.filter fun r : Fin R ↦
        (∀ j (hj : j ∈ active), j ≠ ℓ₀ →
          |ensembleLeastSquares (colSubmatrix X active) y (As r) ⟨j, hj⟩| <
            |ensembleLeastSquares (colSubmatrix X active) y (As r) ⟨ℓ₀, hℓ₀⟩|) ∧
        0 < θ ℓ₀ *
          ensembleLeastSquares (colSubmatrix X active) y (As r) ⟨ℓ₀, hℓ₀⟩).card) :
    let ℓ := (rlsPeelStep X y active As fallback).1
    ∃ hℓ : ℓ ∈ active, ℓ ∈ signalSupport θ ∧
      Fintype.card (Fin R) < 2 * (Finset.univ.filter fun r : Fin R ↦
        0 < θ ℓ * ensembleLeastSquares (colSubmatrix X active) y (As r) ⟨ℓ, hℓ⟩).card := by
  obtain ⟨ℓ₀, hℓ₀_act, hℓ₀_supp, hmaj⟩ := hmaj_ex
  let ens : Fin R → active → ℝ := fun r ↦ ensembleLeastSquares (colSubmatrix X active) y (As r)
  let score : Fin R → n → ℝ := fun r j ↦ if hj : j ∈ active then |ens r ⟨j, hj⟩| else 0
  have hℓ_eq : (rlsPeelStep X y active As fallback).1 = ℓ₀ := by
    rw [rlsPeelStep_def]
    refine rlsMajorityVote_eq_of_strict_majority
      (lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (Finset.card_le_card fun r hr ↦ ?_))) fallback
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ r, finsetArgMax_eq_of_strict_max hℓ₀_act (fun j hj hj_ne ↦ ?_) _⟩
    dsimp only [score]; split_ifs; exact hr.2.1 j hj hj_ne
  rw [hℓ_eq]
  refine ⟨hℓ₀_act, hℓ₀_supp,
    lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (Finset.card_le_card fun r hr ↦ ?_))⟩
  rw [Finset.mem_filter] at hr ⊢
  exact ⟨Finset.mem_univ r, hr.2.2⟩

private theorem rlsPeelRun_invariant {m n : Type*} [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) {θ : n → ℝ} (hθ : IsTernarySignal θ)
    (ω : m → ℝ) (As : ℕ → Fin R → Fin l → Finset m) (fallback : n)
    {t : ℕ} (ht : t ≤ (signalSupport θ).card - 1)
    (hpeel : ∀ s < (signalSupport θ).card - 1,
      let st := rlsPeelRun X (linearObservation X θ ω) As fallback s
      let ℓ := (rlsPeelStep X st.2.1 st.2.2 (As s) fallback).1
      ∃ hℓ : ℓ ∈ st.2.2, ℓ ∈ signalSupport θ ∧
        Fintype.card (Fin R) < 2 * (Finset.univ.filter fun r : Fin R ↦
          0 < θ ℓ *
            ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As s r) ⟨ℓ, hℓ⟩).card) :
    let st := rlsPeelRun X (linearObservation X θ ω) As fallback t
    st.1 ⊆ signalSupport θ ∧ st.1.card = t ∧ st.2.2 = Finset.univ \ st.1 ∧
      st.2.1 = linearObservation X (fun j ↦ if j ∈ st.1 then 0 else θ j) ω := by
  induction t with
  | zero =>
    refine ⟨Finset.empty_subset _, rfl, Finset.sdiff_empty.symm, ?_⟩
    simp only [rlsPeelRun_zero, Finset.notMem_empty, ↓reduceIte]
  | succ t ih =>
    obtain ⟨hsub, hcard, hact, hy⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨hℓ_act, hℓ_supp, hsign_maj⟩ := hpeel t (Nat.lt_of_succ_le ht)
    let st := rlsPeelRun X (linearObservation X θ ω) As fallback t
    let step := rlsPeelStep X st.2.1 st.2.2 (As t) fallback
    have hℓ_not_st : step.1 ∉ st.1 :=
      (Finset.mem_sdiff.mp (Eq.mp (congrArg (step.1 ∈ ·) hact) hℓ_act)).2
    let θ_t : n → ℝ := fun j ↦ if j ∈ st.1 then 0 else θ j
    let ens : Fin R → st.2.2 → ℝ :=
      fun r ↦ ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r)
    have hsign_eq :
        rlsMajorityVote (fun r ↦ Real.sign (ens r ⟨step.1, hℓ_act⟩)) 0 = θ_t step.1 := by
      rw [show θ_t step.1 = θ step.1 from ite_eq_right hℓ_not_st]
      refine rlsMajorityVote_eq_of_strict_majority
        (lt_of_lt_of_le hsign_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card fun r hr ↦ ?_))) 0
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ r, real_sign_eq_of_isTernarySignal_of_mul_pos hθ hℓ_supp hr.2⟩
    refine ⟨Finset.insert_subset hℓ_supp hsub, ?_, ?_, ?_⟩
    · rw [rlsPeelRun_succ, Finset.card_insert_of_notMem hℓ_not_st, hcard]
    · rw [rlsPeelRun_succ]; dsimp only; rw [rlsPeelStep_snd_snd, hact]
      ext j
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
      tauto
    · rw [rlsPeelRun_succ]; dsimp only
      have hres :
          (rlsPeelStep X st.2.1 st.2.2 (As t) fallback).2.1 =
            peelResidual X (linearObservation X θ_t ω) step.1 (θ_t step.1) := by
        rw [rlsPeelStep_def]; dsimp only
        have hmem :
            rlsMajorityVote (fun r ↦ finsetArgMax st.2.2
              (fun j ↦ if hj : j ∈ st.2.2 then
                |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨j, hj⟩| else 0)
              fallback) fallback ∈ st.2.2 := hℓ_act
        rw [dite_eq_left hmem]
        change peelResidual X st.2.1 step.1
          (rlsMajorityVote (fun r ↦ Real.sign (ens r ⟨step.1, hℓ_act⟩)) 0) = _
        rw [hsign_eq, hy]
      rw [hres, peelResidual_linearObservation_eq]
      congr 1; ext j
      change Function.update θ_t step.1 0 j = if j ∈ insert step.1 st.1 then 0 else θ j
      by_cases hj : j = step.1 <;> simp [θ_t, hj]

/-- **Per-step support recovery theorem for Algorithm 1 (Refined Least Squares).** -/
theorem rlsRecoverSupport_eq_signalSupport_of_step_spec
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) {θ : n → ℝ} (hθ : IsTernarySignal θ)
    (ω : m → ℝ) (hk : 1 ≤ (signalSupport θ).card)
    (As : ℕ → Fin R → Fin l → Finset m) (fallback : n)
    (hpeel : ∀ t < (signalSupport θ).card - 1,
      let st := rlsPeelRun X (linearObservation X θ ω) As fallback t
      let ℓ := (rlsPeelStep X st.2.1 st.2.2 (As t) fallback).1
      ∃ hℓ : ℓ ∈ st.2.2, ℓ ∈ signalSupport θ ∧
        Fintype.card (Fin R) < 2 * (Finset.univ.filter fun r : Fin R ↦
          0 < θ ℓ *
            ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ, hℓ⟩).card)
    (homp :
      let st := rlsPeelRun X (linearObservation X θ ω) As fallback ((signalSupport θ).card - 1)
      ∀ j ∈ st.2.2, j ∉ signalSupport θ → ∀ j₀ ∈ st.2.2, j₀ ∈ signalSupport θ →
        ompCorrelation X st.2.1 j < ompCorrelation X st.2.1 j₀) :
    rlsRecoverSupport X (linearObservation X θ ω) (signalSupport θ).card As fallback =
      signalSupport θ := by
  let k := (signalSupport θ).card
  let st := rlsPeelRun X (linearObservation X θ ω) As fallback (k - 1)
  obtain ⟨hsub, hcard, hact, _⟩ := rlsPeelRun_invariant X hθ ω As fallback le_rfl hpeel
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard]; omega : (signalSupport θ \ st.1).card = 1)
  have hj₀_mem : j₀ ∈ signalSupport θ \ st.1 := hj₀_eq ▸ Finset.mem_singleton_self j₀
  have hj₀_supp : j₀ ∈ signalSupport θ := (Finset.mem_sdiff.mp hj₀_mem).1
  have hj₀_act : j₀ ∈ st.2.2 :=
    hact ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, (Finset.mem_sdiff.mp hj₀_mem).2⟩
  have hact_ne : st.2.2.Nonempty := ⟨j₀, hj₀_act⟩
  have hmax_omp :
      finsetArgMax st.2.2 (fun j ↦ ompCorrelation X st.2.1 j) fallback = j₀ := by
    refine finsetArgMax_eq_of_strict_max hj₀_act (fun j hj_act hj_ne ↦ ?_) fallback
    have hj_not_st : j ∉ st.1 := (Finset.mem_sdiff.mp (hact ▸ hj_act)).2
    exact homp j hj_act (fun hj_supp ↦
      hj_ne (Finset.mem_singleton.mp (hj₀_eq ▸ Finset.mem_sdiff.mpr ⟨hj_supp, hj_not_st⟩)))
      j₀ hj₀_act hj₀_supp
  rw [rlsRecoverSupport_def, ite_eq_right (by omega), ite_eq_left hact_ne]
  dsimp only [st] at hmax_omp
  rw [hmax_omp, ← Finset.singleton_union, ← hj₀_eq, Finset.sdiff_union_of_subset hsub]

/-- **Ensemble-majority support recovery theorem for Algorithm 1 (Refined Least Squares).**
Assumes that at each peeling iteration `t < (signalSupport θ).card - 1`, some active support
coordinate `ℓ₀ ∈ st.2.2 ∩ signalSupport θ` strictly dominates all other active coordinates in
magnitude with strict sign agreement `0 < θ ℓ₀ * ens r ⟨ℓ₀, hℓ₀⟩` across strictly more than half
of the `R` ensemble runs, together with `homp`. -/
theorem rlsRecoverSupport_eq_signalSupport_of_ensemble_majority
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) {θ : n → ℝ} (hθ : IsTernarySignal θ)
    (ω : m → ℝ) (hk : 1 ≤ (signalSupport θ).card)
    (As : ℕ → Fin R → Fin l → Finset m) (fallback : n)
    (hens : ∀ t < (signalSupport θ).card - 1,
      let st := rlsPeelRun X (linearObservation X θ ω) As fallback t
      ∃ ℓ₀, ∃ hℓ₀ : ℓ₀ ∈ st.2.2, ℓ₀ ∈ signalSupport θ ∧
        Fintype.card (Fin R) < 2 * (Finset.univ.filter fun r : Fin R ↦
          (∀ j (hj : j ∈ st.2.2), j ≠ ℓ₀ →
            |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨j, hj⟩| <
              |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩|) ∧
          0 < θ ℓ₀ *
            ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩).card)
    (homp :
      let st := rlsPeelRun X (linearObservation X θ ω) As fallback ((signalSupport θ).card - 1)
      ∀ j ∈ st.2.2, j ∉ signalSupport θ → ∀ j₀ ∈ st.2.2, j₀ ∈ signalSupport θ →
        ompCorrelation X st.2.1 j < ompCorrelation X st.2.1 j₀) :
    rlsRecoverSupport X (linearObservation X θ ω) (signalSupport θ).card As fallback =
      signalSupport θ :=
  rlsRecoverSupport_eq_signalSupport_of_step_spec X hθ ω hk As fallback
    (fun t ht ↦ peelStep_spec_of_ensemble_majority X θ _ _ (As t) fallback (hens t ht)) homp

private lemma homp_of_margin
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) {θ : n → ℝ} (hθ : IsTernarySignal θ)
    (ω : m → ℝ) (hk : 1 ≤ (signalSupport θ).card)
    (As : ℕ → Fin R → Fin l → Finset m) (fallback : n)
    (hpeel : ∀ t < (signalSupport θ).card - 1,
      let st := rlsPeelRun X (linearObservation X θ ω) As fallback t
      let ℓ := (rlsPeelStep X st.2.1 st.2.2 (As t) fallback).1
      ∃ hℓ : ℓ ∈ st.2.2, ℓ ∈ signalSupport θ ∧
        Fintype.card (Fin R) < 2 * (Finset.univ.filter fun r : Fin R ↦
          0 < θ ℓ *
            ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ, hℓ⟩).card)
    (hmargin : ∀ j₀ ∈ signalSupport θ, ∀ j ≠ j₀,
      |dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j)| +
        |dotProduct ω (fun i ↦ X i j)| +
          |dotProduct ω (fun i ↦ X i j₀)| <
            dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j₀)) :
    let st := rlsPeelRun X (linearObservation X θ ω) As fallback ((signalSupport θ).card - 1)
    ∀ j ∈ st.2.2, j ∉ signalSupport θ → ∀ j₀ ∈ st.2.2, j₀ ∈ signalSupport θ →
      ompCorrelation X st.2.1 j < ompCorrelation X st.2.1 j₀ := by
  let k := (signalSupport θ).card
  let st := rlsPeelRun X (linearObservation X θ ω) As fallback (k - 1)
  obtain ⟨hsub, hcard, hact, hy⟩ := rlsPeelRun_invariant X hθ ω As fallback le_rfl hpeel
  obtain ⟨j_star, hj_star_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard]; omega : (signalSupport θ \ st.1).card = 1)
  intro _ j _ hj_not_supp j₀ hj₀_act hj₀_supp
  change ompCorrelation X st.2.1 j < ompCorrelation X st.2.1 j₀
  have hj₀_not_st : j₀ ∉ st.1 := (Finset.mem_sdiff.mp (hact ▸ hj₀_act)).2
  have hj₀_rem : j₀ ∈ signalSupport θ \ st.1 := Finset.mem_sdiff.mpr ⟨hj₀_supp, hj₀_not_st⟩
  rw [hj_star_eq, Finset.mem_singleton] at hj₀_rem
  subst hj₀_rem
  have hθ_rem : (fun u ↦ if u ∈ st.1 then 0 else θ u) = Pi.single j₀ (θ j₀) := by
    ext u
    by_cases hu : u = j₀
    · subst hu; simp [hj₀_not_st]
    · rw [Pi.single_eq_of_ne hu]
      split_ifs with hu_st
      · rfl
      · by_contra hu_ne
        exact hu (Finset.mem_singleton.mp
          (hj_star_eq ▸ Finset.mem_sdiff.mpr ⟨mem_signalSupport_iff.mpr hu_ne, hu_st⟩))
  have hy_spike : st.2.1 = ((θ j₀) • fun i ↦ X i j₀) + ω := by
    rw [hy, hθ_rem, linearObservation_def]
    congr 1; ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [hy_spike]
  exact ompCorrelation_lt_of_margin X ω (hθ.abs_eq_one_of_mem_signalSupport hj₀_supp)
    (hmargin j₀ hj₀_supp) j (fun h ↦ hj_not_supp (h ▸ hj₀_supp))

/-- **End-to-end RLS + OMP margin corollary.** -/
theorem rlsRecoverSupport_eq_signalSupport_of_margin
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R l : ℕ} (X : Matrix m n ℝ) {θ : n → ℝ} (hθ : IsTernarySignal θ)
    (ω : m → ℝ) (hk : 1 ≤ (signalSupport θ).card)
    (As : ℕ → Fin R → Fin l → Finset m) (fallback : n)
    (hens : ∀ t < (signalSupport θ).card - 1,
      let st := rlsPeelRun X (linearObservation X θ ω) As fallback t
      ∃ ℓ₀, ∃ hℓ₀ : ℓ₀ ∈ st.2.2, ℓ₀ ∈ signalSupport θ ∧
        Fintype.card (Fin R) < 2 * (Finset.univ.filter fun r : Fin R ↦
          (∀ j (hj : j ∈ st.2.2), j ≠ ℓ₀ →
            |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨j, hj⟩| <
              |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩|) ∧
          0 < θ ℓ₀ *
            ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩).card)
    (hmargin : ∀ j₀ ∈ signalSupport θ, ∀ j ≠ j₀,
      |dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j)| +
        |dotProduct ω (fun i ↦ X i j)| +
          |dotProduct ω (fun i ↦ X i j₀)| <
            dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j₀)) :
    rlsRecoverSupport X (linearObservation X θ ω) (signalSupport θ).card As fallback =
      signalSupport θ := by
  have hpeel := fun t ht ↦ peelStep_spec_of_ensemble_majority X θ _ _ (As t) fallback (hens t ht)
  exact rlsRecoverSupport_eq_signalSupport_of_step_spec X hθ ω hk As fallback hpeel
    (homp_of_margin X hθ ω hk As fallback hpeel hmargin)

end AlgorithmOne

/-! ### Concrete underdetermined `1 × 2` and `2 × 3` multi-step benchmark witnesses -/

section BenchmarkWitness

private lemma subsampledLeastSquares_singleton {A B : Type*} [Fintype B]
    (M : Matrix A B ℝ) (v : A → ℝ) (i₀ : A) (hs : 0 < ∑ j : B, M i₀ j * M i₀ j) :
    subsampledLeastSquares M v {i₀} =
      fun j ↦ (v i₀ / ∑ k : B, M i₀ k * M i₀ k) * M i₀ j := by
  classical
  set s : ℝ := ∑ k : B, M i₀ k * M i₀ k
  let instU : Unique ({i₀} : Finset A) :=
    ⟨⟨⟨i₀, Finset.mem_singleton_self i₀⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx)⟩
  let M₀ := rowSubmatrix M {i₀}
  have hgram : ∀ a b : ({i₀} : Finset A), (M₀ * M₀ᵀ) a b = s := fun a b ↦ by
    simp [M₀, Matrix.mul_apply, Finset.mem_singleton.mp a.2, Finset.mem_singleton.mp b.2, s]
  have hpos : (M₀ * M₀ᵀ).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_mul_conjTranspose_self M₀, fun u hu ↦ ?_⟩
    have hu0 : u default ≠ 0 := fun h0 ↦ hu (funext fun a ↦ Unique.eq_default a ▸ h0)
    have hdot : dotProduct (star u) ((M₀ * M₀ᵀ) *ᵥ u) = s * (u default * u default) := by
      simp only [dotProduct, mulVec, hgram, Fintype.sum_unique, star_trivial]; ring
    rw [hdot]; exact mul_pos hs (mul_self_pos.mpr hu0)
  have hpinv := (minNormLeastSquares_of_posDef_mul_transpose hpos (rowSubvector v {i₀})).1
  have hmul_sol : (M₀ * M₀ᵀ) *ᵥ (fun _ : ({i₀} : Finset A) ↦ v i₀ / s) = rowSubvector v {i₀} := by
    ext a
    simp only [mulVec, dotProduct, hgram, Fintype.sum_unique, rowSubvector_apply,
      Finset.mem_singleton.mp a.2]
    exact mul_div_cancel₀ (v i₀) (ne_of_gt hs)
  have hunit : IsUnit (M₀ * M₀ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hinv_sol : (M₀ * M₀ᵀ)⁻¹ *ᵥ rowSubvector v {i₀} = fun _ ↦ v i₀ / s := by
    rw [← hmul_sol, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  rw [subsampledLeastSquares_def, minNormLeastSquares_def, hpinv, ← mulVec_mulVec, hinv_sol]
  ext j; simp [M₀, mulVec, dotProduct, mul_comm]

/-- Explicit `1 × 2` underdetermined real design matrix `[2, 1]` (`N = 1 < D = 2`). -/
def finOneTwoDesign : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 1]]

/-- Explicit `1`-sparse ternary signal `(1, 0) ∈ {-1, 0, 1}^2`. -/
def finTwoSpikeSignal : Fin 2 → ℝ := ![1, 0]

/-- Joint intended-domain verification on the underdetermined `1 × 2` system `finOneTwoDesign`. -/
theorem finOneTwoDesign_benchmark :
    let X := finOneTwoDesign
    let θ := finTwoSpikeSignal
    let y := linearObservation X θ 0
    IsTernarySignal θ ∧ signalSupport θ = {0} ∧ (X * Xᵀ).PosDef ∧
      X.pinv = Matrix.of ![![(2 : ℝ) / 5], ![1 / 5]] ∧
      minNormLeastSquares X y = ![(4 : ℝ) / 5, 2 / 5] ∧
      signalSupport (minNormLeastSquares X y) = Finset.univ ∧
      ensembleLeastSquares X y (fun _ : Fin 1 ↦ Finset.univ) = ![(4 : ℝ) / 5, 2 / 5] ∧
      ompCorrelation X y 1 < ompCorrelation X y 0 ∧ peelResidual X y 0 1 = 0 := by
  intro X θ y
  have htern : IsTernarySignal θ :=
    isTernarySignal_iff.mpr fun j ↦ by fin_cases j <;> simp [θ, finTwoSpikeSignal]
  have hsupp : signalSupport θ = {0} := by ext j; fin_cases j <;> simp [θ, finTwoSpikeSignal]
  have hpos : (X * Xᵀ).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_mul_conjTranspose_self X, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    have hval : dotProduct (star v) ((X * Xᵀ) *ᵥ v) = 5 * (v 0 * v 0) := by
      simp [X, finOneTwoDesign, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hval]; exact mul_pos (by norm_num) (mul_self_pos.mpr hv0)
  have hpinv : X.pinv = Matrix.of ![![(2 : ℝ) / 5], ![1 / 5]] := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
    · ext i j; fin_cases i; fin_cases j <;> simp [X, finOneTwoDesign, Matrix.mul_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, finOneTwoDesign, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · exact IsHermitian.ext fun i j ↦ by fin_cases i; fin_cases j; simp
    · exact IsHermitian.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [X, finOneTwoDesign, Matrix.mul_apply] <;> norm_num
  have hy : y = ![2] := by
    ext i; fin_cases i; simp [y, X, θ, finOneTwoDesign, finTwoSpikeSignal, linearObservation_def]
  have hls : minNormLeastSquares X y = ![(4 : ℝ) / 5, 2 / 5] := by
    rw [minNormLeastSquares_def, hpinv, hy]
    ext j; fin_cases j <;> simp [mulVec, dotProduct] <;> norm_num
  have hls_supp : signalSupport (minNormLeastSquares X y) = Finset.univ := by
    rw [hls]; ext j; fin_cases j <;> simp
  have hens : ensembleLeastSquares X y (fun _ : Fin 1 ↦ Finset.univ) = ![(4 : ℝ) / 5, 2 / 5] := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    have hs : 0 < ∑ j : Fin 2, X 0 j * X 0 j := by
      simp [X, finOneTwoDesign, Fin.sum_univ_two]; norm_num
    rw [ensembleLeastSquares_const, huniv, subsampledLeastSquares_singleton X y 0 hs, hy]
    ext j; fin_cases j <;> simp [X, finOneTwoDesign, Fin.sum_univ_two] <;> norm_num
  have homp : ompCorrelation X y 1 < ompCorrelation X y 0 := by
    rw [hy, ompCorrelation_def, ompCorrelation_def]; simp [X, finOneTwoDesign, dotProduct]
  have hpeel : peelResidual X y 0 1 = 0 := by
    ext i; fin_cases i; simp [hy, X, finOneTwoDesign, peelResidual_apply]
  exact ⟨htern, hsupp, hpos, hpinv, hls, hls_supp, hens, homp, hpeel⟩

/-- Concrete execution of Algorithm 1 on `finOneTwoDesign` with `finTwoSpikeSignal`. -/
theorem finOneTwoDesign_rlsRecoverSupport_benchmark :
    let X := finOneTwoDesign
    let θ := finTwoSpikeSignal
    let y := linearObservation X θ 0
    let As : ℕ → Fin 1 → Fin 1 → Finset (Fin 1) := fun _ _ _ ↦ Finset.univ
    Real.sign ((4 : ℝ) / 5) = 1 ∧ rlsMajorityVote (fun _ : Fin 3 ↦ (0 : Fin 2)) 1 = 0 ∧
      rlsRecoverSupport X y (signalSupport θ).card As 1 = signalSupport θ := by
  intro X θ y As
  obtain ⟨htern, hsupp, _, _, _, _, _, homp, _⟩ := finOneTwoDesign_benchmark
  refine ⟨Real.sign_of_pos (by norm_num),
    rlsMajorityVote_eq_of_strict_majority (by decide) 1, ?_⟩
  refine rlsRecoverSupport_eq_signalSupport_of_step_spec X htern 0
    (by simp [hsupp]) As 1 (fun t ht ↦ by simp [hsupp] at ht)
    (fun j _ hj_not_supp j₀ _ hj₀_supp ↦ ?_)
  rw [hsupp, Finset.mem_singleton] at hj₀_supp hj_not_supp
  subst hj₀_supp
  have hj1 : j = 1 := Fin.ext (by omega)
  subst hj1
  simpa only [hsupp, Finset.card_singleton, Nat.sub_self, rlsPeelRun_zero] using homp

/-- Explicit `2 × 3` underdetermined real design matrix with rows `[2, 0, 0]` and `[0, 1, 0]`. -/
def finTwoThreeDesign : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![0, 1, 0]]

/-- Explicit `2`-sparse mixed-sign ternary signal `(1, -1, 0) ∈ {-1, 0, 1}^3`. -/
def finThreeMixedSignal : Fin 3 → ℝ := ![1, -1, 0]

private lemma witness_posDef (X : Matrix (Fin 2) (Fin 3) ℝ) (hX : X = finTwoThreeDesign) :
    (X * Xᵀ).PosDef := by
  subst hX
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_mul_conjTranspose_self finTwoThreeDesign, fun v hv ↦ ?_⟩
  have hval :
      dotProduct (star v) ((finTwoThreeDesign * finTwoThreeDesignᵀ) *ᵥ v) =
        4 * (v 0 * v 0) + v 1 * v 1 := by
    simp [finTwoThreeDesign, mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]; ring
  rw [hval]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hv0]; linarith [mul_self_pos.mpr hv1]
  · linarith [mul_self_pos.mpr hv0, mul_self_nonneg (v 1)]

private lemma witness_hens
    (X : Matrix (Fin 2) (Fin 3) ℝ) (hX : X = finTwoThreeDesign)
    (θ : Fin 3 → ℝ) (hθ : θ = finThreeMixedSignal)
    (ω : Fin 2 → ℝ) (hω : ω = ![1 / 4, 0])
    (As : ℕ → Fin 3 → Fin 1 → Finset (Fin 2))
    (hAs : As = fun _ r _ ↦ if r.1 = 2 then {1} else {0}) :
    ∀ t < (signalSupport θ).card - 1,
      let st := rlsPeelRun X (linearObservation X θ ω) As 2 t
      ∃ ℓ₀, ∃ hℓ₀ : ℓ₀ ∈ st.2.2, ℓ₀ ∈ signalSupport θ ∧
        Fintype.card (Fin 3) < 2 * (Finset.univ.filter fun r : Fin 3 ↦
          (∀ j (hj : j ∈ st.2.2), j ≠ ℓ₀ →
            |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨j, hj⟩| <
              |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩|) ∧
          0 < θ ℓ₀ *
            ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩).card := by
  subst hX hθ hω hAs
  intro t ht
  have hsupp : signalSupport finThreeMixedSignal = {0, 1} := by
    ext j; fin_cases j <;> simp [finThreeMixedSignal]
  have hcard : (signalSupport finThreeMixedSignal).card = 2 := by rw [hsupp]; decide
  have ht0 : t = 0 := by omega
  subst ht0
  dsimp only
  rw [rlsPeelRun_zero]
  dsimp only
  refine ⟨0, Finset.mem_univ 0, by simp [hsupp], ?_⟩
  rw [Fintype.card_fin]
  have hy : linearObservation finTwoThreeDesign finThreeMixedSignal ![1 / 4, 0] = ![9 / 4, -1] := by
    ext i; fin_cases i <;> simp [finTwoThreeDesign, finThreeMixedSignal]; norm_num
  let M := colSubmatrix finTwoThreeDesign (Finset.univ : Finset (Fin 3))
  have hsum0 : (∑ k : (Finset.univ : Finset (Fin 3)), M 0 k * M 0 k) = 4 := by
    simp [M, finTwoThreeDesign, Fin.sum_univ_three]; norm_num
  have hsub0 := subsampledLeastSquares_singleton M
    (linearObservation finTwoThreeDesign finThreeMixedSignal ![1 / 4, 0]) 0 (by linarith)
  have hgood : ({0, 1} : Finset (Fin 3)).card ≤ (Finset.univ.filter fun r : Fin 3 ↦
      (∀ j (hj : j ∈ (Finset.univ : Finset (Fin 3))), j ≠ 0 →
        |ensembleLeastSquares M (linearObservation finTwoThreeDesign finThreeMixedSignal ![1 / 4,
          0])
          (fun _ : Fin 1 ↦ if r.1 = 2 then ({1} : Finset (Fin 2)) else {0}) ⟨j, hj⟩| <
          |ensembleLeastSquares M (linearObservation finTwoThreeDesign finThreeMixedSignal ![1 / 4,
            0])
            (fun _ : Fin 1 ↦ if r.1 = 2 then ({1} : Finset (Fin 2)) else {0})
            ⟨0, Finset.mem_univ 0⟩|) ∧
      0 < finThreeMixedSignal 0 * ensembleLeastSquares M
        (linearObservation finTwoThreeDesign finThreeMixedSignal ![1 / 4, 0])
        (fun _ : Fin 1 ↦ if r.1 = 2 then ({1} : Finset (Fin 2)) else {0})
        ⟨0, Finset.mem_univ 0⟩).card := by
    refine Finset.card_le_card fun r hr ↦ ?_
    have hr2 : r.1 ≠ 2 := by
      rcases Finset.mem_insert.mp hr with rfl | hr1
      · decide
      · rw [Finset.mem_singleton.mp hr1]; decide
    have hAs : (fun _ : Fin 1 ↦ if r.1 = 2 then ({1} : Finset (Fin 2)) else {0}) =
        fun _ ↦ {0} := funext fun _ ↦ ite_eq_right hr2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ r, ?_⟩
    rw [hAs, ensembleLeastSquares_const, hsub0, hsum0, hy]
    refine ⟨fun j hj hj0 ↦ ?_, by simp [M, finTwoThreeDesign, finThreeMixedSignal]⟩
    fin_cases j
    · exact absurd rfl hj0
    · simp [M, finTwoThreeDesign]
    · simp [M, finTwoThreeDesign]
  have hcard_01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  dsimp only [M] at hgood
  omega

private lemma witness_hmargin
    (X : Matrix (Fin 2) (Fin 3) ℝ) (hX : X = finTwoThreeDesign)
    (θ : Fin 3 → ℝ) (hθ : θ = finThreeMixedSignal)
    (ω : Fin 2 → ℝ) (hω : ω = ![1 / 4, 0]) :
    ∀ j₀ ∈ signalSupport θ, ∀ j ≠ j₀,
      |dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j)| +
        |dotProduct ω (fun i ↦ X i j)| +
          |dotProduct ω (fun i ↦ X i j₀)| <
            dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j₀) := by
  subst hX hθ hω
  have hsupp : signalSupport finThreeMixedSignal = {0, 1} := by
    ext j; fin_cases j <;> simp [finThreeMixedSignal]
  intro j₀ hj₀ j hj
  rw [hsupp] at hj₀
  rcases Finset.mem_insert.mp hj₀ with rfl | hj₀1
  · fin_cases j <;>
      simp [finTwoThreeDesign, dotProduct, Fin.sum_univ_two] at hj ⊢ <;> norm_num
  · rw [Finset.mem_singleton.mp hj₀1] at hj ⊢
    fin_cases j <;>
      simp [finTwoThreeDesign, dotProduct, Fin.sum_univ_two] at hj ⊢; norm_num

private lemma witness_hpeel
    (X : Matrix (Fin 2) (Fin 3) ℝ) (hX : X = finTwoThreeDesign)
    (θ : Fin 3 → ℝ) (hθ : θ = finThreeMixedSignal)
    (ω : Fin 2 → ℝ) (hω : ω = ![1 / 4, 0])
    (As : ℕ → Fin 3 → Fin 1 → Finset (Fin 2))
    (hAs : As = fun _ r _ ↦ if r.1 = 2 then {1} else {0}) :
    ∀ t < (signalSupport θ).card - 1,
      let st := rlsPeelRun X (linearObservation X θ ω) As 2 t
      let ℓ := (rlsPeelStep X st.2.1 st.2.2 (As t) 2).1
      ∃ hℓ : ℓ ∈ st.2.2, ℓ ∈ signalSupport θ ∧
        Fintype.card (Fin 3) < 2 * (Finset.univ.filter fun r : Fin 3 ↦
          0 < θ ℓ *
            ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ, hℓ⟩).card := by
  intro t ht
  let st := rlsPeelRun X (linearObservation X θ ω) As 2 t
  obtain ⟨ℓ₀, hℓ₀, hsupp₀, hcard₀⟩ := witness_hens X hX θ hθ ω hω As hAs t ht
  refine peelStep_spec_of_ensemble_majority X θ st.2.1 st.2.2 (As t) 2
    ⟨ℓ₀, hℓ₀, hsupp₀, ?_⟩
  convert hcard₀

private lemma witness_htern (θ : Fin 3 → ℝ) (hθ : θ = finThreeMixedSignal) :
    IsTernarySignal θ := by
  subst hθ
  exact isTernarySignal_iff.mpr fun j ↦ by fin_cases j <;> simp [finThreeMixedSignal]

private lemma witness_hsupp (θ : Fin 3 → ℝ) (hθ : θ = finThreeMixedSignal) :
    signalSupport θ = {0, 1} := by
  subst hθ; ext j; fin_cases j <;> simp [finThreeMixedSignal]

private lemma witness_homp
    (X : Matrix (Fin 2) (Fin 3) ℝ) (hX : X = finTwoThreeDesign)
    (θ : Fin 3 → ℝ) (hθ : θ = finThreeMixedSignal)
    (ω : Fin 2 → ℝ) (hω : ω = ![1 / 4, 0])
    (As : ℕ → Fin 3 → Fin 1 → Finset (Fin 2))
    (hAs : As = fun _ r _ ↦ if r.1 = 2 then {1} else {0}) :
    let st := rlsPeelRun X (linearObservation X θ ω) As 2 ((signalSupport θ).card - 1)
    ∀ j ∈ st.2.2, j ∉ signalSupport θ → ∀ j₀ ∈ st.2.2, j₀ ∈ signalSupport θ →
      ompCorrelation X st.2.1 j < ompCorrelation X st.2.1 j₀ := by
  have htern := witness_htern θ hθ
  have hcard : (signalSupport θ).card = 2 := by rw [witness_hsupp θ hθ]; decide
  have hk : 1 ≤ (signalSupport θ).card := by omega
  have hpeel := witness_hpeel X hX θ hθ ω hω As hAs
  have hmargin := witness_hmargin X hX θ hθ ω hω
  exact homp_of_margin X htern ω hk As 2 hpeel hmargin

private lemma witness_hrec
    (X : Matrix (Fin 2) (Fin 3) ℝ) (hX : X = finTwoThreeDesign)
    (θ : Fin 3 → ℝ) (hθ : θ = finThreeMixedSignal)
    (ω : Fin 2 → ℝ) (hω : ω = ![1 / 4, 0])
    (As : ℕ → Fin 3 → Fin 1 → Finset (Fin 2))
    (hAs : As = fun _ r _ ↦ if r.1 = 2 then {1} else {0}) :
    rlsRecoverSupport X (linearObservation X θ ω) (signalSupport θ).card As 2 =
      signalSupport θ := by
  have htern := witness_htern θ hθ
  have hcard : (signalSupport θ).card = 2 := by rw [witness_hsupp θ hθ]; decide
  have hk : 1 ≤ (signalSupport θ).card := by omega
  have hens0 := witness_hens X hX θ hθ ω hω As hAs
  have hmargin := witness_hmargin X hX θ hθ ω hω
  refine rlsRecoverSupport_eq_signalSupport_of_margin
    X htern ω hk As 2 (fun t ht ↦ ?_) hmargin
  obtain ⟨ℓ₀, hℓ₀, hsupp₀, hcard₀⟩ := hens0 t ht
  exact ⟨ℓ₀, hℓ₀, hsupp₀, by convert hcard₀⟩

private lemma witness_body
    (X : Matrix (Fin 2) (Fin 3) ℝ) (hX : X = finTwoThreeDesign)
    (θ : Fin 3 → ℝ) (hθ : θ = finThreeMixedSignal)
    (ω : Fin 2 → ℝ) (hω : ω = ![1 / 4, 0])
    (As : ℕ → Fin 3 → Fin 1 → Finset (Fin 2))
    (hAs : As = fun _ r _ ↦ if r.1 = 2 then {1} else {0}) :
    ω ≠ 0 ∧ IsTernarySignal θ ∧ signalSupport θ = {0, 1} ∧ (signalSupport θ).card = 2 ∧
      (X * Xᵀ).PosDef ∧
      (∀ t < (signalSupport θ).card - 1,
        let st := rlsPeelRun X (linearObservation X θ ω) As 2 t
        ∃ ℓ₀, ∃ hℓ₀ : ℓ₀ ∈ st.2.2, ℓ₀ ∈ signalSupport θ ∧
          Fintype.card (Fin 3) < 2 * (Finset.univ.filter fun r : Fin 3 ↦
            (∀ j (hj : j ∈ st.2.2), j ≠ ℓ₀ →
              |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨j, hj⟩| <
                |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩|) ∧
            0 < θ ℓ₀ *
              ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩).card) ∧
      (let st := rlsPeelRun X (linearObservation X θ ω) As 2 ((signalSupport θ).card - 1)
        ∀ j ∈ st.2.2, j ∉ signalSupport θ → ∀ j₀ ∈ st.2.2, j₀ ∈ signalSupport θ →
          ompCorrelation X st.2.1 j < ompCorrelation X st.2.1 j₀) ∧
      (∀ j₀ ∈ signalSupport θ, ∀ j ≠ j₀,
        |dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j)| +
          |dotProduct ω (fun i ↦ X i j)| +
            |dotProduct ω (fun i ↦ X i j₀)| <
              dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j₀)) ∧
      rlsRecoverSupport X (linearObservation X θ ω) (signalSupport θ).card As 2 =
        signalSupport θ := by
  have hω_ne : ω ≠ 0 := by subst hω; intro h0; have h := congrFun h0 0; simp at h
  have htern := witness_htern θ hθ
  have hsupp := witness_hsupp θ hθ
  have hcard : (signalSupport θ).card = 2 := by rw [hsupp]; decide
  have hpos : (X * Xᵀ).PosDef := witness_posDef X hX
  have hens := witness_hens X hX θ hθ ω hω As hAs
  have hmargin := witness_hmargin X hX θ hθ ω hω
  have homp := witness_homp X hX θ hθ ω hω As hAs
  have hrec := witness_hrec X hX θ hθ ω hω As hAs
  exact ⟨hω_ne, htern, hsupp, hcard, hpos, hens, homp, hmargin, hrec⟩

/-- Non-degenerate multi-step witness on the `2 × 3` underdetermined system
`X = finTwoThreeDesign`, mixed-sign `2`-sparse ternary signal `θ = finThreeMixedSignal`,
nonzero noise `ω = (1 / 4, 0)`, and `R = 3` ensemble runs. -/
theorem rlsRecoverSupport_nondegenerate_witness :
    let X := finTwoThreeDesign
    let θ := finThreeMixedSignal
    let ω : Fin 2 → ℝ := ![1 / 4, 0]
    let As : ℕ → Fin 3 → Fin 1 → Finset (Fin 2) :=
      fun _ r _ ↦ if r.1 = 2 then {1} else {0}
    ω ≠ 0 ∧ IsTernarySignal θ ∧ signalSupport θ = {0, 1} ∧ (signalSupport θ).card = 2 ∧
      (X * Xᵀ).PosDef ∧
      (∀ t < (signalSupport θ).card - 1,
        let st := rlsPeelRun X (linearObservation X θ ω) As 2 t
        ∃ ℓ₀, ∃ hℓ₀ : ℓ₀ ∈ st.2.2, ℓ₀ ∈ signalSupport θ ∧
          Fintype.card (Fin 3) < 2 * (Finset.univ.filter fun r : Fin 3 ↦
            (∀ j (hj : j ∈ st.2.2), j ≠ ℓ₀ →
              |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨j, hj⟩| <
                |ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩|) ∧
            0 < θ ℓ₀ *
              ensembleLeastSquares (colSubmatrix X st.2.2) st.2.1 (As t r) ⟨ℓ₀, hℓ₀⟩).card) ∧
      (let st := rlsPeelRun X (linearObservation X θ ω) As 2 ((signalSupport θ).card - 1)
        ∀ j ∈ st.2.2, j ∉ signalSupport θ → ∀ j₀ ∈ st.2.2, j₀ ∈ signalSupport θ →
          ompCorrelation X st.2.1 j < ompCorrelation X st.2.1 j₀) ∧
      (∀ j₀ ∈ signalSupport θ, ∀ j ≠ j₀,
        |dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j)| +
          |dotProduct ω (fun i ↦ X i j)| +
            |dotProduct ω (fun i ↦ X i j₀)| <
              dotProduct (fun i ↦ X i j₀) (fun i ↦ X i j₀)) ∧
      rlsRecoverSupport X (linearObservation X θ ω) (signalSupport θ).card As 2 =
        signalSupport θ := by
  intro X θ ω As
  exact witness_body X rfl θ rfl ω rfl As rfl

end BenchmarkWitness

end Papers.arxiv_2103_10949
