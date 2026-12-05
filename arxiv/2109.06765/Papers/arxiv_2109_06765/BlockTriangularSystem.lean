module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Section 4 Structured $2N$-Dimensional Block Upper-Triangular LTI System

Formalization of the structured $2N$-dimensional continuous-time benchmark system, its closed-form
exponential flow, its Kalman controllability subspace analysis, polynomial-discretization dimension
bounds, and its invertible non-unitary state-space transformation from Section 4 (`lines 747–882`)
of Jan Heiland and Benjamin Unger, *Identification of linear time-invariant systems with Dynamic
Mode Decomposition* (`arXiv:2109.06765`, `HeiU21-ArXiv.tex`).

## Main declarations

* `Papers.arxiv_2109_06765.sec4Delta`, `Papers.arxiv_2109_06765.sec4Delta_def`,
  `Papers.arxiv_2109_06765.sec4Delta_apply`: the $N \times N$ diagonal matrix
  $\Delta = \mathrm{diag}(0, 1, \dots, N - 1)$.
* `Papers.arxiv_2109_06765.sec4Matrix`, `Papers.arxiv_2109_06765.sec4Matrix_def`,
  `Papers.arxiv_2109_06765.sec4Matrix_pow_succ`, `Papers.arxiv_2109_06765.exp_sec4Matrix`:
  the $2N \times 2N$ block upper-triangular generator $F$, its positive powers $F^{k+1}$, and its
  closed-form matrix exponential flow $\exp(tF)$.
* `Papers.arxiv_2109_06765.sec4ControllabilitySubspace`,
  `Papers.arxiv_2109_06765.sec4ControllabilitySubspace_def`,
  `Papers.arxiv_2109_06765.sec4ControllabilitySubspace_eq_span`: the Kalman controllability
  subspace $\mathcal{C}(F, x_0)$.
* `Papers.arxiv_2109_06765.finrank_sec4ControllabilitySubspace_le`,
  `Papers.arxiv_2109_06765.finrank_sec4ControllabilitySubspace_eq_iff`,
  `Papers.arxiv_2109_06765.finrank_sec4ControllabilitySubspace_eq_of_forall_ne_zero`,
  `Papers.arxiv_2109_06765.sec4_controllability_iff_counterexample`,
  `Papers.arxiv_2109_06765.sec4_controllability_iff_counterexample_five`: universal bound
  $\dim \mathcal{C}(F, x_0) \le N$, sharp necessary and sufficient characterization of equality for
  $N \ge 1$, sufficiency for everywhere-nonzero initial states, and necessity counterexamples.
* `Papers.arxiv_2109_06765.controllabilitySubspace_aeval_le`,
  `Papers.arxiv_2109_06765.finrank_controllability_aeval_sec4Matrix_le`: polynomial
  discretization bound $\dim \mathcal{C}(p(F), x_0) \le \dim \mathcal{C}(F, x_0) \le N$.
* `Papers.arxiv_2109_06765.sec4Transform`, `Papers.arxiv_2109_06765.sec4Transform_def`,
  `Papers.arxiv_2109_06765.sec4Transform_apply`, `Papers.arxiv_2109_06765.det_sec4Transform`,
  `Papers.arxiv_2109_06765.isUnit_sec4Transform`,
  `Papers.arxiv_2109_06765.not_mem_unitaryGroup_sec4Transform`: the invertible non-unitary
  upper-bidiagonal transformation $T$.

## Source correspondence

Corresponds to `HeiU21-ArXiv.tex`, Section 4 (`lines 747–882`).

## Formalization Notes

- On `HeiU21-ArXiv.tex`, lines 788–789 (`arXiv:2109.06765`), Section 4 states that
  $\dim(\mathcal{C}(F, x_0)) \le N$ "with equality if and only if $x_0$ has no zero entries."
  Sufficiency holds (`finrank_sec4ControllabilitySubspace_eq_of_forall_ne_zero`), while necessity
  fails for every $N \ge 1$ (`sec4_controllability_iff_counterexample`,
  `sec4_controllability_iff_counterexample_five`); the exact necessary and sufficient condition is
  proved in `finrank_sec4ControllabilitySubspace_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix

section SystemAndFlow

/-- The $N \times N$ diagonal matrix $\Delta = \mathrm{diag}(0, 1, \dots, N - 1)$. -/
def sec4Delta (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ (i : ℝ)

/-- Definitional unfolding of `sec4Delta`. -/
theorem sec4Delta_def (N : ℕ) :
    sec4Delta N = Matrix.diagonal fun i : Fin N ↦ (i : ℝ) :=
  rfl

/-- Entrywise evaluation of `sec4Delta`. -/
@[simp, grind =]
theorem sec4Delta_apply (N : ℕ) (i j : Fin N) :
    sec4Delta N i j = if i = j then (i : ℝ) else 0 :=
  Matrix.diagonal_apply (fun k : Fin N ↦ (k : ℝ)) i j

/-- The $2N \times 2N$ block upper-triangular continuous-time system matrix
`F = [[0, 2Δ], [0, -(1/2)Δ]]`. -/
noncomputable def sec4Matrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 (2 • sec4Delta N) 0 (-(1 / 2 : ℝ) • sec4Delta N)

/-- Definitional unfolding of `sec4Matrix`. -/
theorem sec4Matrix_def (N : ℕ) :
    sec4Matrix N = Matrix.fromBlocks 0 (2 • sec4Delta N) 0 (-(1 / 2 : ℝ) • sec4Delta N) :=
  rfl

private theorem neg_half_smul_sec4Delta_eq_diagonal (N : ℕ) :
    -(1 / 2 : ℝ) • sec4Delta N = Matrix.diagonal fun i : Fin N ↦ -(1 / 2 : ℝ) * (i : ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem neg_half_smul_sec4Delta_pow (N k : ℕ) :
    (-(1 / 2 : ℝ) • sec4Delta N) ^ k =
      Matrix.diagonal fun i : Fin N ↦ (-(1 / 2 : ℝ) * (i : ℝ)) ^ k := by
  rw [neg_half_smul_sec4Delta_eq_diagonal, Matrix.diagonal_pow]
  rfl

/-- Exact block formula for every positive power `(sec4Matrix N) ^ (k + 1)`. -/
theorem sec4Matrix_pow_succ (N k : ℕ) :
    sec4Matrix N ^ (k + 1) =
      Matrix.fromBlocks 0 ((-4 : ℝ) • ((-(1 / 2 : ℝ) • sec4Delta N) ^ (k + 1))) 0
        ((-(1 / 2 : ℝ) • sec4Delta N) ^ (k + 1)) := by
  induction k with
  | zero =>
    rw [pow_one, pow_one, sec4Matrix_def]
    congr 1
    rw [smul_smul, show (-4 : ℝ) * -(1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Nat.cast_smul_eq_nsmul]
  | succ k ih =>
    rw [pow_succ, ih, sec4Matrix_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have hmul :
        (-4 : ℝ) • (-(1 / 2 : ℝ) • sec4Delta N) ^ (k + 1) * (-(1 / 2 : ℝ) • sec4Delta N) =
          (-4 : ℝ) • (-(1 / 2 : ℝ) • sec4Delta N) ^ (k + 2) := by
      rw [Matrix.smul_mul, ← pow_succ]
    rw [hmul, ← pow_succ]

private theorem smul_sec4Matrix_pow_succ (N : ℕ) (t : ℝ) (k : ℕ) :
    (t • sec4Matrix N) ^ (k + 1) =
      Matrix.fromBlocks 0
        ((-4 : ℝ) • Matrix.diagonal fun i : Fin N ↦ (-(t / 2) * (i : ℝ)) ^ (k + 1))
        0 (Matrix.diagonal fun i : Fin N ↦ (-(t / 2) * (i : ℝ)) ^ (k + 1)) := by
  rw [smul_pow, sec4Matrix_pow_succ, neg_half_smul_sec4Delta_pow, Matrix.fromBlocks_smul,
    smul_zero]
  have hdiag :
      t ^ (k + 1) • Matrix.diagonal (fun i : Fin N ↦ (-(1 / 2 : ℝ) * (i : ℝ)) ^ (k + 1)) =
        Matrix.diagonal fun i : Fin N ↦ (-(t / 2) * (i : ℝ)) ^ (k + 1) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, ← mul_pow]
      congr 1
      ring
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [smul_comm (t ^ (k + 1)) (-4 : ℝ), hdiag]

/-- Exact block formula for the matrix exponential flow $\exp(t F)$ of `sec4Matrix N`. -/
theorem exp_sec4Matrix (N : ℕ) (t : ℝ) :
    NormedSpace.exp (t • sec4Matrix N) =
      Matrix.fromBlocks 1 (4 • (1 - NormedSpace.exp ((-(t / 2)) • sec4Delta N))) 0
        (NormedSpace.exp ((-(t / 2)) • sec4Delta N)) := by
  let a : Fin N → ℝ := fun i ↦ -(t / 2) * (i : ℝ)
  have hdiag_a : (-(t / 2)) • sec4Delta N = Matrix.diagonal a := by
    ext i j
    by_cases h : i = j <;> simp [a, h]
  have hexp_a :
      NormedSpace.exp ((-(t / 2)) • sec4Delta N) =
        Matrix.diagonal fun i ↦ NormedSpace.exp (a i) := by
    rw [hdiag_a, Matrix.exp_diagonal]
    congr 1
    ext i
    exact Pi.coe_exp a i
  let rhs :=
    Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ)
      (4 • (1 - NormedSpace.exp ((-(t / 2)) • sec4Delta N))) 0
      (NormedSpace.exp ((-(t / 2)) • sec4Delta N))
  have hhasSum :
      HasSum (fun n : ℕ ↦ (Nat.factorial n : ℚ)⁻¹ • (t • sec4Matrix N) ^ n) rhs := by
    change HasSum
      (fun n : ℕ ↦ fun r c ↦ ((Nat.factorial n : ℚ)⁻¹ • (t • sec4Matrix N) ^ n) r c)
      (fun r c ↦ rhs r c)
    rw [Pi.hasSum]
    intro r
    rw [Pi.hasSum]
    intro c
    rcases r with i | i <;> rcases c with j | j
    · have hsingle :
          (fun n : ℕ ↦
              ((Nat.factorial n : ℚ)⁻¹ • (t • sec4Matrix N) ^ n) (Sum.inl i) (Sum.inl j)) =
            Pi.single 0 (if i = j then (1 : ℝ) else 0) := by
        ext n
        cases n with
        | zero => simp [Matrix.one_apply]
        | succ k => simp [smul_sec4Matrix_pow_succ]
      rw [hsingle]
      simpa [rhs, Matrix.one_apply] using
        hasSum_pi_single (0 : ℕ) (if i = j then (1 : ℝ) else 0)
    · by_cases hij : i = j
      · subst hij
        have hrhs : rhs (Sum.inl i) (Sum.inr i) = 4 * (1 - NormedSpace.exp (a i)) := by
          dsimp only [rhs]
          rw [Matrix.fromBlocks_apply₁₂, hexp_a, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.one_apply_eq, Matrix.diagonal_apply_eq, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hrhs]
        have hzero :
            ((Nat.factorial 0 : ℚ)⁻¹ • (t • sec4Matrix N) ^ 0) (Sum.inl i) (Sum.inr i) =
              (0 : ℝ) := by
          simp
        have hexp_shift :
            HasSum (fun k : ℕ ↦ (Nat.factorial (k + 1) : ℚ)⁻¹ • a i ^ (k + 1))
              (NormedSpace.exp (a i) - 1) := by
          have hexp_full := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (a i)
          have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
            (Nat.factorial n : ℚ)⁻¹ • a i ^ n) 1).mpr hexp_full
          simpa using hshift
        have hsucc :
            HasSum (fun k : ℕ ↦
              ((Nat.factorial (k + 1) : ℚ)⁻¹ • (t • sec4Matrix N) ^ (k + 1))
                (Sum.inl i) (Sum.inr i))
              (4 * (1 - NormedSpace.exp (a i))) := by
          have hmul := hexp_shift.mul_left (-4 : ℝ)
          convert hmul using 1
          · ext k
            simp only [smul_sec4Matrix_pow_succ, Matrix.smul_apply, Matrix.fromBlocks_apply₁₂,
              Matrix.diagonal_apply_eq, smul_eq_mul, a]
            rw [Rat.smul_def, Rat.smul_def]
            ring
          · ring
        rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hzero, sub_zero]
        exact hsucc
      · have hrhs : rhs (Sum.inl i) (Sum.inr j) = 0 := by
          dsimp only [rhs]
          rw [Matrix.fromBlocks_apply₁₂, hexp_a, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, sub_zero, smul_zero]
        have hzero :
            (fun n : ℕ ↦
              ((Nat.factorial n : ℚ)⁻¹ • (t • sec4Matrix N) ^ n) (Sum.inl i) (Sum.inr j)) = 0 := by
          ext n
          cases n with
          | zero => simp
          | succ k => simp [smul_sec4Matrix_pow_succ, Matrix.diagonal_apply_ne _ hij]
        rw [hrhs, hzero]
        exact hasSum_zero
    · have hrhs : rhs (Sum.inr i) (Sum.inl j) = 0 := rfl
      have hzero :
          (fun n : ℕ ↦
            ((Nat.factorial n : ℚ)⁻¹ • (t • sec4Matrix N) ^ n) (Sum.inr i) (Sum.inl j)) = 0 := by
        ext n
        cases n with
        | zero => simp
        | succ k => simp [smul_sec4Matrix_pow_succ]
      rw [hrhs, hzero]
      exact hasSum_zero
    · by_cases hij : i = j
      · subst hij
        have hrhs : rhs (Sum.inr i) (Sum.inr i) = NormedSpace.exp (a i) := by
          dsimp only [rhs]
          rw [hexp_a]
          simp
        have hterm :
            (fun n : ℕ ↦
              ((Nat.factorial n : ℚ)⁻¹ • (t • sec4Matrix N) ^ n) (Sum.inr i) (Sum.inr i)) =
              fun n : ℕ ↦ (Nat.factorial n : ℚ)⁻¹ • a i ^ n := by
          ext n
          cases n with
          | zero => simp
          | succ k => simp [smul_sec4Matrix_pow_succ, a]
        rw [hrhs, hterm]
        exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (a i)
      · have hrhs : rhs (Sum.inr i) (Sum.inr j) = 0 := by
          dsimp only [rhs]
          rw [hexp_a]
          simp [hij]
        have hzero :
            (fun n : ℕ ↦
              ((Nat.factorial n : ℚ)⁻¹ • (t • sec4Matrix N) ^ n) (Sum.inr i) (Sum.inr j)) = 0 := by
          ext n
          cases n with
          | zero => simp [hij]
          | succ k => simp [smul_sec4Matrix_pow_succ, Matrix.diagonal_apply_ne _ hij]
        rw [hrhs, hzero]
        exact hasSum_zero
  rw [NormedSpace.exp_eq_tsum_rat]
  exact hhasSum.tsum_eq

end SystemAndFlow

section ControllabilitySubspace

/-- The Kalman controllability subspace $\mathcal{C}(F, x_0)$ of `sec4Matrix N` with initial
vector `x₀`, defined as the column space of `Matrix.controllabilityVectorMatrix`. -/
noncomputable def sec4ControllabilitySubspace (N : ℕ) (x₀ : Fin N ⊕ Fin N → ℝ) :
    Submodule ℝ (Fin N ⊕ Fin N → ℝ) :=
  LinearMap.range (Matrix.controllabilityVectorMatrix (sec4Matrix N) x₀).mulVecLin

/-- Definitional unfolding of `sec4ControllabilitySubspace`. -/
theorem sec4ControllabilitySubspace_def (N : ℕ) (x₀ : Fin N ⊕ Fin N → ℝ) :
    sec4ControllabilitySubspace N x₀ =
      LinearMap.range (Matrix.controllabilityVectorMatrix (sec4Matrix N) x₀).mulVecLin :=
  rfl

/-- Column-space equals span of powers `A ^ k *ᵥ x₀` for `Matrix.controllabilityVectorMatrix`. -/
theorem range_controllabilityVectorMatrix_eq_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    LinearMap.range (Matrix.controllabilityVectorMatrix A x₀).mulVecLin =
      Submodule.span ℝ
        (Set.range fun k : Fin (Fintype.card ι) ↦ A ^ (k : ℕ) *ᵥ x₀) := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Span characterization of `sec4ControllabilitySubspace`. -/
theorem sec4ControllabilitySubspace_eq_span (N : ℕ) (x₀ : Fin N ⊕ Fin N → ℝ) :
    sec4ControllabilitySubspace N x₀ =
      Submodule.span ℝ
        (Set.range fun k : Fin (Fintype.card (Fin N ⊕ Fin N)) ↦ sec4Matrix N ^ (k : ℕ) *ᵥ x₀) :=
  range_controllabilityVectorMatrix_eq_span (sec4Matrix N) x₀

/-- The `N - 1`-dimensional invariant image subspace for positive powers of `sec4Matrix N`. -/
def sec4InvariantImage (N : ℕ) : Submodule ℝ (Fin N ⊕ Fin N → ℝ) where
  carrier := { w | (∀ j : Fin N, j.1 = 0 → w (Sum.inr j) = 0) ∧
    ∀ j : Fin N, w (Sum.inl j) = -4 * w (Sum.inr j) }
  add_mem' ha hb :=
    ⟨fun j hj ↦ by simp [ha.1 j hj, hb.1 j hj],
      fun j ↦ by simp only [Pi.add_apply, ha.2 j, hb.2 j]; ring⟩
  zero_mem' := by simp
  smul_mem' c x hx :=
    ⟨fun j hj ↦ by simp [hx.1 j hj],
      fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul, hx.2 j]; ring⟩

private theorem sec4Matrix_pow_succ_mulVec_apply (N k : ℕ) (x₀ : Fin N ⊕ Fin N → ℝ) :
    (sec4Matrix N ^ (k + 1) *ᵥ x₀) =
      Sum.elim
        (fun i : Fin N ↦ -4 * ((-(1 / 2 : ℝ) * (i : ℝ)) ^ (k + 1) * x₀ (Sum.inr i)))
        (fun i : Fin N ↦ (-(1 / 2 : ℝ) * (i : ℝ)) ^ (k + 1) * x₀ (Sum.inr i)) := by
  rw [sec4Matrix_pow_succ, neg_half_smul_sec4Delta_pow, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, zero_add]
  ext (i | i)
  · rw [Sum.elim_inl, Sum.elim_inl, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal,
      smul_eq_mul, Function.comp_apply]
  · simp [Matrix.mulVec_diagonal]

/-- Every positive-power vector `sec4Matrix N ^ (k + 1) *ᵥ x₀` lies in `sec4InvariantImage N`. -/
theorem sec4Matrix_pow_succ_mulVec_mem (N k : ℕ) (x₀ : Fin N ⊕ Fin N → ℝ) :
    sec4Matrix N ^ (k + 1) *ᵥ x₀ ∈ sec4InvariantImage N := by
  rw [sec4Matrix_pow_succ_mulVec_apply]
  exact ⟨fun j hj ↦ by simp [hj], fun j ↦ by simp⟩

/-- Linear equivalence identifying `sec4InvariantImage (M + 1)` with `Fin M → ℝ`. -/
noncomputable def sec4InvariantEquiv (M : ℕ) :
    sec4InvariantImage (M + 1) ≃ₗ[ℝ] (Fin M → ℝ) where
  toFun w j := w.1 (Sum.inr j.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y :=
    ⟨Sum.elim (fun j ↦ -4 * Fin.cases (0 : ℝ) y j) (fun j ↦ Fin.cases (0 : ℝ) y j),
      ⟨fun j hj ↦ by obtain rfl : j = 0 := Fin.ext hj; simp, fun j ↦ by simp⟩⟩
  left_inv w := by
    ext (j | j)
    · change -4 * Fin.cases (0 : ℝ) (fun k ↦ w.1 (Sum.inr k.succ)) j = w.1 (Sum.inl j)
      rw [w.2.2 j]
      cases j using Fin.cases with
      | zero => simp [w.2.1 0 rfl]
      | succ j => simp
    · change Fin.cases (0 : ℝ) (fun k ↦ w.1 (Sum.inr k.succ)) j = w.1 (Sum.inr j)
      cases j using Fin.cases with
      | zero => simp [w.2.1 0 rfl]
      | succ j => simp
  right_inv y := by ext j; simp

/-- Dimension formula `Module.finrank ℝ (sec4InvariantImage (M + 1)) = M`. -/
theorem finrank_sec4InvariantImage (M : ℕ) :
    Module.finrank ℝ (sec4InvariantImage (M + 1)) = M := by
  rw [(sec4InvariantEquiv M).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Universal upper bound $\dim \mathcal{C}(F, x_0) \le N$ for the block matrix `sec4Matrix N`. -/
theorem finrank_sec4ControllabilitySubspace_le (N : ℕ) (x₀ : Fin N ⊕ Fin N → ℝ) :
    Module.finrank ℝ (sec4ControllabilitySubspace N x₀) ≤ N := by
  cases N with
  | zero =>
    rw [Module.finrank_eq_zero_of_subsingleton]
  | succ M =>
    have hle :
        sec4ControllabilitySubspace (M + 1) x₀ ≤
          Submodule.span ℝ {x₀} ⊔ sec4InvariantImage (M + 1) := by
      rw [sec4ControllabilitySubspace_eq_span, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      rcases eq_or_ne (k : ℕ) 0 with hk | hk
      · rw [hk, pow_zero, Matrix.one_mulVec]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₀)
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [hm]
        exact Submodule.mem_sup_right (sec4Matrix_pow_succ_mulVec_mem (M + 1) m x₀)
    have hdim_sup :
        Module.finrank ℝ (Submodule.span ℝ {x₀} ⊔ sec4InvariantImage (M + 1) :
            Submodule ℝ (Fin (M + 1) ⊕ Fin (M + 1) → ℝ)) ≤
          Module.finrank ℝ (Submodule.span ℝ {x₀}) +
            Module.finrank ℝ (sec4InvariantImage (M + 1)) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℝ {x₀}) (sec4InvariantImage (M + 1))
      omega
    have hdim_span : Module.finrank ℝ (Submodule.span ℝ {x₀}) ≤ 1 := by
      simpa using finrank_span_le_card ({x₀} : Set (Fin (M + 1) ⊕ Fin (M + 1) → ℝ))
    have hmono := Submodule.finrank_mono hle
    rw [finrank_sec4InvariantImage] at hdim_sup
    omega

/-- Sharp necessary and sufficient characterization of $\dim \mathcal{C}(F, x_0) = N$ for
$N \ge 1$. -/
theorem finrank_sec4ControllabilitySubspace_eq_iff {N : ℕ} (hN : 0 < N)
    (x₀ : Fin N ⊕ Fin N → ℝ) :
    Module.finrank ℝ (sec4ControllabilitySubspace N x₀) = N ↔
      (∀ j : Fin N, j.1 ≠ 0 → x₀ (Sum.inr j) ≠ 0) ∧
        (x₀ (Sum.inr ⟨0, hN⟩) ≠ 0 ∨ ∃ j : Fin N, x₀ (Sum.inl j) ≠ -4 * x₀ (Sum.inr j)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let C := sec4ControllabilitySubspace (M + 1) x₀
  let W := sec4InvariantImage (M + 1)
  let V : Submodule ℝ (Fin (M + 1) ⊕ Fin (M + 1) → ℝ) :=
    Submodule.span ℝ (Set.range fun k : { k : Fin (Fintype.card (Fin (M + 1) ⊕ Fin (M + 1))) //
      (k : ℕ) ≠ 0 } ↦ sec4Matrix (M + 1) ^ (k.1 : ℕ) *ᵥ x₀)
  have hC_eq : C = Submodule.span ℝ {x₀} ⊔ V := by
    apply le_antisymm
    · rw [show C = sec4ControllabilitySubspace (M + 1) x₀ from rfl,
        sec4ControllabilitySubspace_eq_span, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      by_cases hk : (k : ℕ) = 0
      · rw [hk, pow_zero, Matrix.one_mulVec]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₀)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have hmem : (sec4Matrix (M + 1) ^ ((0 : Fin (Fintype.card (Fin (M + 1) ⊕ Fin (M + 1)))) :
            ℕ) *ᵥ x₀) ∈ C := by
          rw [show C = sec4ControllabilitySubspace (M + 1) x₀ from rfl,
            sec4ControllabilitySubspace_eq_span]
          exact Submodule.subset_span ⟨0, rfl⟩
        simpa using hmem
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        rw [show C = sec4ControllabilitySubspace (M + 1) x₀ from rfl,
          sec4ControllabilitySubspace_eq_span]
        exact Submodule.subset_span ⟨k.1, rfl⟩
  have hV_le_W : V ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.2
    rw [hm]
    exact sec4Matrix_pow_succ_mulVec_mem (M + 1) m x₀
  have hx₀_not_mem_W_iff :
      x₀ ∉ W ↔
        x₀ (Sum.inr ⟨0, hN⟩) ≠ 0 ∨ ∃ j : Fin (M + 1), x₀ (Sum.inl j) ≠ -4 * x₀ (Sum.inr j) := by
    simp only [W, sec4InvariantImage, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, not_and, not_forall]
    constructor
    · intro h
      by_cases h0 : x₀ (Sum.inr ⟨0, hN⟩) = 0
      · right
        apply h
        intro j hj
        obtain rfl : j = ⟨0, hN⟩ := Fin.ext hj
        exact h0
      · exact Or.inl h0
    · intro h h1
      rcases h with h0 | hne
      · exact False.elim (h0 (h1 ⟨0, hN⟩ rfl))
      · exact hne
  constructor
  · intro hdim
    change Module.finrank ℝ C = M + 1 at hdim
    have hx₀_notin_W : x₀ ∉ W := by
      intro hx₀W
      have hCW : C ≤ W := by
        rw [hC_eq]
        exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀W)) hV_le_W
      have hle := Submodule.finrank_mono hCW
      rw [hdim, finrank_sec4InvariantImage] at hle
      omega
    refine ⟨fun j hj hxj ↦ ?_, hx₀_not_mem_W_iff.mp hx₀_notin_W⟩
    let j' : Fin M := j.pred (fun h0 ↦ hj (congrArg Fin.val h0))
    have hj_eq : j = j'.succ := (Fin.succ_pred j _).symm
    let W' : Submodule ℝ (Fin (M + 1) ⊕ Fin (M + 1) → ℝ) :=
      W ⊓ { carrier := { w | w (Sum.inr j) = 0 },
            add_mem' := fun ha hb ↦ by
              simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
              rw [ha, hb, add_zero],
            zero_mem' := by simp,
            smul_mem' := fun c x hx ↦ by
              simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
              rw [hx, mul_zero] }
    have hV_le_W' : V ≤ W' := by
      refine le_inf hV_le_W ?_
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.2
      change (sec4Matrix (M + 1) ^ (k.1 : ℕ) *ᵥ x₀) (Sum.inr j) = 0
      rw [hm, sec4Matrix_pow_succ_mulVec_apply]
      simp [hxj]
    have hW'_lt_W : W' < W := by
      refine lt_of_le_of_ne inf_le_left fun hEq ↦ ?_
      let w0 := (sec4InvariantEquiv M).symm (Pi.single j' (1 : ℝ))
      have hw0_in : w0.1 ∈ W' := hEq ▸ w0.2
      have hw0_eq : w0.1 (Sum.inr j) = 0 := hw0_in.2
      have hw0_one : w0.1 (Sum.inr j'.succ) = 1 := by
        change ((sec4InvariantEquiv M) w0) j' = 1
        simp [w0]
      rw [← hj_eq, hw0_eq] at hw0_one
      norm_num at hw0_one
    have hV_lt_M : Module.finrank ℝ V < M := by
      calc Module.finrank ℝ V ≤ Module.finrank ℝ W' := Submodule.finrank_mono hV_le_W'
        _ < Module.finrank ℝ W := Submodule.finrank_lt_finrank_of_lt hW'_lt_W
        _ = M := finrank_sec4InvariantImage M
    have hC_le :
        Module.finrank ℝ C ≤ Module.finrank ℝ (Submodule.span ℝ {x₀}) + Module.finrank ℝ V := by
      rw [hC_eq]
      exact Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {x₀}) V
    have hspan_le : Module.finrank ℝ (Submodule.span ℝ {x₀}) ≤ 1 := by
      simpa using finrank_span_le_card ({x₀} : Set (Fin (M + 1) ⊕ Fin (M + 1) → ℝ))
    omega
  · rintro ⟨h1, h2⟩
    have hx₀_notin_W : x₀ ∉ W := hx₀_not_mem_W_iff.mpr h2
    have hW_le_C : W ≤ C := by
      intro w hw
      let a : Fin M → ℝ := fun j ↦ -(1 / 2 : ℝ) * ((j.succ : Fin (M + 1)) : ℝ)
      let c : Fin M → ℝ := fun j ↦ x₀ (Sum.inr j.succ)
      let A : Matrix (Fin M) (Fin M) ℝ :=
        Matrix.of fun m j ↦ a j ^ ((m : ℕ) + 1) * c j
      have hA_eq : A = (Matrix.vandermonde a)ᵀ * Matrix.diagonal fun j ↦ a j * c j := by
        ext m j
        simp only [A, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
          Matrix.vandermonde_apply, pow_succ]
        ring
      have ha_inj : Function.Injective a := by
        intro i j hij
        dsimp only [a] at hij
        have hij' : ((i.succ : Fin (M + 1)) : ℝ) = ((j.succ : Fin (M + 1)) : ℝ) := by
          linarith
        exact Fin.succ_inj.mp (Fin.ext (Nat.cast_injective hij'))
      have hA_det_ne : Aᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose, hA_eq, Matrix.det_mul, Matrix.det_transpose,
          Matrix.det_diagonal]
        refine mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ha_inj) ?_
        rw [Finset.prod_ne_zero_iff]
        intro j _
        refine mul_ne_zero ?_ (h1 j.succ (Nat.succ_ne_zero j.1))
        have hpos : (0 : ℝ) < ((j.succ : Fin (M + 1)) : ℝ) := by
          exact_mod_cast Nat.succ_pos j.1
        dsimp only [a]
        linarith
      let u : Fin M → ℝ := Aᵀ⁻¹ *ᵥ (sec4InvariantEquiv M ⟨w, hw⟩)
      have hu_eq : Aᵀ *ᵥ u = sec4InvariantEquiv M ⟨w, hw⟩ := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aᵀ (Ne.isUnit hA_det_ne),
          Matrix.one_mulVec]
      let v : Fin M → sec4InvariantImage (M + 1) :=
        fun m ↦ ⟨sec4Matrix (M + 1) ^ (m.1 + 1) *ᵥ x₀,
          sec4Matrix_pow_succ_mulVec_mem (M + 1) m.1 x₀⟩
      have hv_apply (m j : Fin M) :
          (sec4InvariantEquiv M (v m)) j = a j ^ (m.1 + 1) * c j := by
        change (sec4Matrix (M + 1) ^ (m.1 + 1) *ᵥ x₀) (Sum.inr j.succ) = _
        rw [sec4Matrix_pow_succ_mulVec_apply]
        simp [a, c]
      have hv_sum : (⟨w, hw⟩ : W) = ∑ m : Fin M, u m • v m := by
        apply (sec4InvariantEquiv M).injective
        rw [map_sum]
        ext j
        have hj := congrFun hu_eq j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, hv_apply]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply] at hj
        rw [← hj]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      have hw_eq : w = ∑ m : Fin M, u m • (v m).1 :=
        congrArg Subtype.val hv_sum |>.trans (by simp)
      rw [hw_eq]
      refine Submodule.sum_mem C fun m _ ↦ Submodule.smul_mem C (u m) ?_
      have hm_lt : m.1 + 1 < Fintype.card (Fin (M + 1) ⊕ Fin (M + 1)) := by
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      rw [show C = sec4ControllabilitySubspace (M + 1) x₀ from rfl,
        sec4ControllabilitySubspace_eq_span]
      exact Submodule.subset_span ⟨⟨m.1 + 1, hm_lt⟩, rfl⟩
    have hx₀_in_C : x₀ ∈ C := by
      have h0 : sec4Matrix (M + 1) ^ ((0 : Fin (Fintype.card (Fin (M + 1) ⊕ Fin (M + 1)))) : ℕ) *ᵥ
          x₀ ∈ C := by
        rw [show C = sec4ControllabilitySubspace (M + 1) x₀ from rfl,
          sec4ControllabilitySubspace_eq_span]
        exact Submodule.subset_span ⟨0, rfl⟩
      simpa using h0
    have hW_lt_C : W < C := lt_of_le_of_ne hW_le_C fun hEq ↦ hx₀_notin_W (hEq ▸ hx₀_in_C)
    have hM_lt : M < Module.finrank ℝ C := by
      calc M = Module.finrank ℝ W := (finrank_sec4InvariantImage M).symm
        _ < Module.finrank ℝ C := Submodule.finrank_lt_finrank_of_lt hW_lt_C
    have hle := finrank_sec4ControllabilitySubspace_le (M + 1) x₀
    change Module.finrank ℝ C ≤ M + 1 at hle
    change Module.finrank ℝ C = M + 1
    omega

/-- If `x₀` has no zero entries, then $\dim \mathcal{C}(F, x_0) = N$. -/
theorem finrank_sec4ControllabilitySubspace_eq_of_forall_ne_zero (N : ℕ)
    (x₀ : Fin N ⊕ Fin N → ℝ) (hx₀ : ∀ i, x₀ i ≠ 0) :
    Module.finrank ℝ (sec4ControllabilitySubspace N x₀) = N := by
  cases N with
  | zero =>
    exact Nat.eq_zero_of_le_zero (finrank_sec4ControllabilitySubspace_le 0 x₀)
  | succ M =>
    rw [finrank_sec4ControllabilitySubspace_eq_iff (Nat.succ_pos M)]
    exact ⟨fun j _ ↦ hx₀ (Sum.inr j), Or.inl (hx₀ (Sum.inr 0))⟩

/-- Counterexample for every $N \ge 1$ showing that $\dim \mathcal{C}(F, x_0) = N$ does not require
all entries of `x₀` to be nonzero: `x₀ = Sum.elim 0 1` has $N$ zero entries yet achieves full
controllability dimension $N$. -/
theorem sec4_controllability_iff_counterexample {N : ℕ} (hN : 1 ≤ N) :
    let x₀ : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    Module.finrank ℝ (sec4ControllabilitySubspace N x₀) = N ∧ ∃ i, x₀ i = 0 := by
  intro x₀
  refine ⟨?_, ⟨Sum.inl ⟨0, hN⟩, rfl⟩⟩
  rw [finrank_sec4ControllabilitySubspace_eq_iff hN]
  exact ⟨fun j _ ↦ one_ne_zero, Or.inl one_ne_zero⟩

/-- Concrete $N = 5$ witness showing that $\dim \mathcal{C}(F, x_0) = 5$ does not imply all
entries of `x₀` are nonzero. -/
theorem sec4_controllability_iff_counterexample_five :
    ∃ x₀ : Fin 5 ⊕ Fin 5 → ℝ,
      Module.finrank ℝ (sec4ControllabilitySubspace 5 x₀) = 5 ∧ ∃ i, x₀ i = 0 :=
  ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), sec4_controllability_iff_counterexample (by decide)⟩

end ControllabilitySubspace

section PolynomialDiscretization

/-- For any square real matrix `F`, polynomial `p : Polynomial ℝ`, and initial vector `x₀`, the
controllability subspace of `Polynomial.aeval F p` is contained in that of `F`. -/
theorem controllabilitySubspace_aeval_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (p : Polynomial ℝ) (x₀ : ι → ℝ) :
    LinearMap.range (Matrix.controllabilityVectorMatrix (Polynomial.aeval F p) x₀).mulVecLin ≤
      LinearMap.range (Matrix.controllabilityVectorMatrix F x₀).mulVecLin := by
  let S := LinearMap.range (Matrix.controllabilityVectorMatrix F x₀).mulVecLin
  have hS_eq : S = Matrix.reachableSubmodule F (Matrix.replicateCol (Fin 1) x₀) := by
    dsimp only [S]
    rw [← Matrix.controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix,
      Matrix.controllabilitySubspace_eq_reachableSubmodule]
  have hx₀_mem : x₀ ∈ S := by
    rw [hS_eq]
    have hmul : Matrix.replicateCol (Fin 1) x₀ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = x₀ := by
      ext i
      simp [Matrix.mulVec, dotProduct]
    simpa [hmul] using Matrix.mulVec_mem_reachableSubmodule F (Matrix.replicateCol (Fin 1) x₀)
      (fun _ : Fin 1 ↦ 1)
  have hF_inv : ∀ y ∈ S, F *ᵥ y ∈ S := by
    intro y hy
    rw [hS_eq] at hy ⊢
    exact Matrix.map_mulVecLin_reachableSubmodule_le F (Matrix.replicateCol (Fin 1) x₀)
      ⟨y, hy, rfl⟩
  have hpow_inv : ∀ d : ℕ, ∀ y ∈ S, (F ^ d) *ᵥ y ∈ S := by
    intro d
    induction d with
    | zero =>
      intro y hy
      simpa using hy
    | succ d ih =>
      intro y hy
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hF_inv _ (ih y hy)
  have haeval_inv : ∀ q : Polynomial ℝ, ∀ y ∈ S, (Polynomial.aeval F q) *ᵥ y ∈ S := by
    intro q y hy
    rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec]
    refine Submodule.sum_mem S fun d _ ↦ ?_
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem S _ (hpow_inv d y hy)
  rw [range_controllabilityVectorMatrix_eq_span, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [← map_pow]
  exact haeval_inv (p ^ (k : ℕ)) x₀ hx₀_mem

/-- Dimension bound $\dim \mathcal{C}(p(F), x_0) \le N$ for any polynomial discretization $p(F)$
of `sec4Matrix N`. -/
theorem finrank_controllability_aeval_sec4Matrix_le (N : ℕ) (p : Polynomial ℝ)
    (x₀ : Fin N ⊕ Fin N → ℝ) :
    Module.finrank ℝ
        (LinearMap.range
          (Matrix.controllabilityVectorMatrix (Polynomial.aeval (sec4Matrix N) p) x₀).mulVecLin) ≤
      N :=
  (Submodule.finrank_mono (controllabilitySubspace_aeval_le (sec4Matrix N) p x₀)).trans
    (finrank_sec4ControllabilitySubspace_le N x₀)

end PolynomialDiscretization

section TransformationMatrix

/-- The $m \times m$ upper-bidiagonal transformation matrix $T$ with $1$s on the main diagonal and
superdiagonal. -/
def sec4Transform (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j ∨ i.1 + 1 = j.1 then 1 else 0

/-- Definitional unfolding of `sec4Transform`. -/
theorem sec4Transform_def (m : ℕ) :
    sec4Transform m = Matrix.of fun i j ↦ if i = j ∨ i.1 + 1 = j.1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `sec4Transform`. -/
@[simp, grind =]
theorem sec4Transform_apply (m : ℕ) (i j : Fin m) :
    sec4Transform m i j = if i = j ∨ i.1 + 1 = j.1 then 1 else 0 :=
  rfl

/-- The upper-bidiagonal transformation matrix `sec4Transform m` has determinant `1`. -/
theorem det_sec4Transform (m : ℕ) : (sec4Transform m).det = 1 := by
  have hut : (sec4Transform m).IsUpperTriangular := by
    intro i j hij
    have hlt : (j : ℕ) < (i : ℕ) := hij
    simp only [sec4Transform_apply, ite_eq_right_iff, one_ne_zero]
    rintro (rfl | hsucc)
    · exact Nat.lt_irrefl _ hlt
    · omega
  rw [Matrix.det_of_isUpperTriangular hut]
  simp [sec4Transform_apply]

/-- The upper-bidiagonal transformation matrix `sec4Transform m` is invertible (`T ∈ GL(m, ℝ)`). -/
theorem isUnit_sec4Transform (m : ℕ) : IsUnit (sec4Transform m) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_sec4Transform]
  exact isUnit_one

/-- For $m \ge 2$, the upper-bidiagonal transformation matrix `sec4Transform m` is not unitary
(orthogonal), since `(Tᵀ * T) 1 1 = 2 ≠ 1`. -/
theorem not_mem_unitaryGroup_sec4Transform {m : ℕ} (hm : 2 ≤ m) :
    sec4Transform m ∉ Matrix.unitaryGroup (Fin m) ℝ := by
  intro hmem
  rw [Matrix.mem_unitaryGroup_iff'] at hmem
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, hm⟩
  have h11 : (star (sec4Transform m) * sec4Transform m) i1 i1 = 1 := by
    rw [hmem, Matrix.one_apply_eq]
  have hne01 : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  have hsum2 : (star (sec4Transform m) * sec4Transform m) i1 i1 = 2 := by
    rw [Matrix.mul_apply]
    have hterm (k : Fin m) :
        star (sec4Transform m) i1 k * sec4Transform m k i1 =
          if k = i0 ∨ k = i1 then 1 else 0 := by
      rw [Matrix.star_apply, star_trivial, sec4Transform_apply]
      by_cases hk0 : k = i0
      · subst hk0
        have hsucc : i0.1 + 1 = i1.1 := by simp [i0, i1]
        simp [hsucc]
      · by_cases hk1 : k = i1
        · subst hk1
          simp
        · have hne_succ : k.1 + 1 ≠ i1.1 := by
            intro h
            apply hk0
            ext
            simp only [i0, i1] at h ⊢
            omega
          simp [hk0, hk1, hne_succ]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
    have hrest :
        ∑ x ∈ (Finset.univ.erase i0).erase i1, (if x = i0 ∨ x = i1 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx0, hx1]
    rw [hrest, add_zero]
    simp only [hne01, or_true, true_or, ↓reduceIte]
    norm_num
  rw [hsum2] at h11
  norm_num at h11

end TransformationMatrix

end Papers.arxiv_2109_06765
