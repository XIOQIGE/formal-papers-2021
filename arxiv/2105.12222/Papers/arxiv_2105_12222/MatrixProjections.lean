module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh,
   Xianfu Wang, "Projecting onto rectangular matrices with prescribed row and column sums",
   arXiv:2105.12222 (v3), https://arxiv.org/abs/2105.12222. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12222.MatrixBridge

/-!
# Rectangular Matrix Projections onto Prescribed Row and Column Sums

Formalization of Theorem 3.3 through Example 3.8 in Section 3 and the
mathematical setup of Section 4 of Bauschke, Singh, and Wang,
*Projecting onto rectangular matrices with prescribed row and column sums* (`arXiv:2105.12222v3`):

1. **Theorem 3.3**: explicit four-case Frobenius metric projection onto the
   least-squares affine set $C = \{T \in \mathbb{R}^{m \times n} \mid T e = \bar s,\;
   T^\top f = \bar r\}$.
2. **Corollary 3.4**: prescribed unscaled row and
   column sums ($e = \mathbf{1}_n$, $f = \mathbf{1}_m$).
3. **Remark 3.5**: Romero's 1990 entrywise formula under consistency
   $\langle e, r \rangle = \langle f, s \rangle$.
4. **Corollary 3.6**: Glunt–Hayden–Reams 1998 projection formula
   $P_C(T) = \gamma I + (I - F)(T - \gamma I)(I - E)$.
5. **Corollary 3.7**: square matrix case $Te = e = T^\top e$,
   $P_C(T) = E + (I - E) T (I - E)$.
6. **Example 3.8**: Khoury / Glunt–Hayden–Reams projection formula for
   generalized bistochastic matrices $P_C(T) = J + (I - J) T (I - J)$ where
   $J = \frac{1}{n} u u^\top$.
7. **Section 4 mathematical setup & splitting algorithms**:
   - The $4 \times 5$ transportation polytope problem with $\bar s = (32, 43, 33, 23)^\top$,
     $\bar r = (24, 18, 37, 27, 25)^\top$ and verification of the explicit nonnegative integer
     solution matrix in $A \cap B$,
   - The hyper-box $A = \prod_{i, j} [0, \min(\bar s_i, \bar r_j)]$ and exact
     entrywise Frobenius projection $P_A(T)_{i, j} = \max(0, \min(\bar s_i, \bar r_j, T_{i, j}))$,
   - The Douglas–Rachford (DR), Method of Alternating Projections (MAP), and Dykstra (Dyk)
     iteration operators, together with fixed-point invariance on $A \cap B$ and the feasibility
     residual $\delta(T) = \|P_A(T) - P_B(P_A(T))\|$.

## Main declarations

- `matrixMarginalFiber`, `matrixMarginalFiber_nonempty`,
  `matrixMarginalFiber_eq_of_mem_range`,
  `metricProj_matrixMarginalFiber_of_ne_zero`,
  `metricProj_matrixMarginalFiber_of_left_zero`,
  `metricProj_matrixMarginalFiber_of_right_zero`,
  `metricProj_matrixMarginalFiber_of_eq_zero`: Theorem 3.3.
- `onesVec`, `rowColSumFiber_nonempty`,
  `metricProj_rowColSumFiber`: Corollary 3.4.
- `mem_range_rowColSum_iff`,
  `metricProj_rowColSumFiber_consistent_apply`: Remark 3.5.
- `matrixEigenMarginalSet`, `matrixEigenMarginalSet_nonempty`,
  `metricProj_matrixEigenMarginalSet`: Corollary 3.6.
- `metricProj_matrixFixedMarginalSet`: Corollary 3.7.
- `generalizedBistochasticSet`,
  `metricProj_generalizedBistochasticSet`: Example 3.8.
- `hyperBoxSet`, `metricProj_hyperBoxSet`,
  `exampleRowSums`, `exampleColSums`, `exampleWitnessMatrix`,
  `exampleWitnessMatrix_mem_inter`, `feasibilityGap`,
  `drStep`, `mapStep`, `dykstraStep`: Section 4 setup & non-vacuity witnesses.

## Source correspondence

- Section 3:
  - Theorem 3.3: `matrixMarginalFiber_nonempty`,
    `metricProj_matrixMarginalFiber_*`.
  - Corollary 3.4: `rowColSumFiber_nonempty`,
    `metricProj_rowColSumFiber`.
  - Remark 3.5: `mem_range_rowColSum_iff`,
    `metricProj_rowColSumFiber_consistent_apply`.
  - Corollary 3.6: `matrixEigenMarginalSet_nonempty`,
    `metricProj_matrixEigenMarginalSet`.
  - Corollary 3.7: `metricProj_matrixFixedMarginalSet`.
  - Example 3.8: `metricProj_generalizedBistochasticSet`.
- Section 4:
  - Equation `\label{e:Aold}`: `hyperBoxSet`, `metricProj_hyperBoxSet`.
  - `4 × 5` problem and integer solution (lines 1976–1995): `exampleRowSums`, `exampleColSums`,
    `exampleWitnessMatrix`, `exampleWitnessMatrix_mem_inter`.
  - Algorithms `(DR)`, `(MAP)`, `(Dyk)` and residual `\delta_k` (lines 2025–2061):
    `drStep`, `mapStep`, `dykstraStep`, `feasibilityGap`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2105_12222

/-! ### Frobenius metric projection onto the least-squares matrix marginal fiber -/

section RectangularMatrixProjections

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Least-squares marginal fiber in `Matrix m n ℝ`:
`C = {T | T e = s̄ ∧ Tᵀ f = r̄}` where `(s̄, r̄) = P_{ran A}(s, r)`. -/
def matrixMarginalFiber (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m)
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) : Set (Matrix m n ℝ) :=
  (matrixMarginalOp e f) ⁻¹'
    {(matrixMarginalOp e f).range.starProjection (WithLp.toLp 2 (s, r))}

/-- Definitional unfolding of `matrixMarginalFiber`. -/
theorem matrixMarginalFiber_def (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m)
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) :
    matrixMarginalFiber e f s r =
      (matrixMarginalOp e f) ⁻¹'
        {(matrixMarginalOp e f).range.starProjection (WithLp.toLp 2 (s, r))} := rfl

/-- `matrixMarginalFiber e f s r` is always nonempty. -/
theorem matrixMarginalFiber_nonempty (e : EuclideanSpace ℝ n) (f : EuclideanSpace ℝ m)
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) :
    (matrixMarginalFiber e f s r).Nonempty :=
  preimage_starProjection_range_nonempty (matrixMarginalOp e f)
    (isClosed_range_matrixMarginalOp e f) (WithLp.toLp 2 (s, r))

/-- When `(s, r) ∈ ran (matrixMarginalOp e f)` (the consistent case), `matrixMarginalFiber` equals
`{T | T *ᵥ e = s ∧ Tᵀ *ᵥ f = r}`. -/
theorem matrixMarginalFiber_eq_of_mem_range {e : EuclideanSpace ℝ n} {f : EuclideanSpace ℝ m}
    {s : EuclideanSpace ℝ m} {r : EuclideanSpace ℝ n}
    (hsr : WithLp.toLp 2 (s, r) ∈ (matrixMarginalOp e f).range) :
    matrixMarginalFiber e f s r =
      {T : Matrix m n ℝ | T *ᵥ e.ofLp = s.ofLp ∧ Tᵀ *ᵥ f.ofLp = r.ofLp} := by
  ext T
  simp only [matrixMarginalFiber_def, Set.mem_preimage, Set.mem_singleton_iff,
    Submodule.starProjection_eq_self_iff.mpr hsr, Set.mem_ofPred_eq, matrixMarginalOp_apply]
  constructor
  · intro h
    have h' := congrArg WithLp.ofLp h
    exact ⟨congrArg WithLp.ofLp (congrArg Prod.fst h'),
      congrArg WithLp.ofLp (congrArg Prod.snd h')⟩
  · rintro ⟨h1, h2⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext (WithLp.ofLp_injective 2 h1) (WithLp.ofLp_injective 2 h2)

/-- Explicit Frobenius metric projection onto `matrixMarginalFiber e f s r` when `e ≠ 0` and
`f ≠ 0`. -/
theorem metricProj_matrixMarginalFiber_of_ne_zero
    {e : EuclideanSpace ℝ n} {f : EuclideanSpace ℝ m} (he : e ≠ 0) (hf : f ≠ 0)
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) (T : Matrix m n ℝ) :
    Optimization.metricProj (matrixMarginalFiber e f s r) T =
      T - (‖e‖ ^ 2)⁻¹ • (Matrix.vecMulVec (T *ᵥ e.ofLp - s.ofLp) e.ofLp -
            (⟪f, WithLp.toLp 2 (T *ᵥ e.ofLp) - s⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) •
              Matrix.vecMulVec f.ofLp e.ofLp) -
        (‖f‖ ^ 2)⁻¹ • (Matrix.vecMulVec f.ofLp (Tᵀ *ᵥ f.ofLp - r.ofLp) -
            (⟪e, WithLp.toLp 2 (Tᵀ *ᵥ f.ofLp) - r⟫_ℝ / (‖e‖ ^ 2 + ‖f‖ ^ 2)) •
              Matrix.vecMulVec f.ofLp e.ofLp) := by
  rw [matrixMarginalFiber_def,
    metricProj_preimage_starProjection_range (matrixMarginalOp e f)
      (isClosed_range_matrixMarginalOp e f),
    moorePenrose_matrixMarginalOp_of_ne_zero he hf]
  simp only [WithLp.sub_fst, WithLp.sub_snd, matrixMarginalOp_apply_fst,
    matrixMarginalOp_apply_snd, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_sub]
  abel

/-- Frobenius metric projection onto `matrixMarginalFiber 0 f s r` when `f ≠ 0`. -/
theorem metricProj_matrixMarginalFiber_of_left_zero {f : EuclideanSpace ℝ m} (hf : f ≠ 0)
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) (T : Matrix m n ℝ) :
    Optimization.metricProj (matrixMarginalFiber (0 : EuclideanSpace ℝ n) f s r) T =
      T - (‖f‖ ^ 2)⁻¹ • Matrix.vecMulVec f.ofLp (Tᵀ *ᵥ f.ofLp - r.ofLp) := by
  rw [matrixMarginalFiber_def,
    metricProj_preimage_starProjection_range (matrixMarginalOp (0 : EuclideanSpace ℝ n) f)
      (isClosed_range_matrixMarginalOp (0 : EuclideanSpace ℝ n) f),
    moorePenrose_matrixMarginalOp_of_left_zero hf]
  simp [WithLp.sub_snd]

/-- Frobenius metric projection onto `matrixMarginalFiber e 0 s r` when `e ≠ 0`. -/
theorem metricProj_matrixMarginalFiber_of_right_zero {e : EuclideanSpace ℝ n} (he : e ≠ 0)
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) (T : Matrix m n ℝ) :
    Optimization.metricProj (matrixMarginalFiber e (0 : EuclideanSpace ℝ m) s r) T =
      T - (‖e‖ ^ 2)⁻¹ • Matrix.vecMulVec (T *ᵥ e.ofLp - s.ofLp) e.ofLp := by
  rw [matrixMarginalFiber_def,
    metricProj_preimage_starProjection_range (matrixMarginalOp e (0 : EuclideanSpace ℝ m))
      (isClosed_range_matrixMarginalOp e (0 : EuclideanSpace ℝ m)),
    moorePenrose_matrixMarginalOp_of_right_zero he]
  simp [WithLp.sub_fst]

/-- Frobenius metric projection onto `matrixMarginalFiber 0 0 s r` is the identity. -/
theorem metricProj_matrixMarginalFiber_of_eq_zero
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) (T : Matrix m n ℝ) :
    Optimization.metricProj
      (matrixMarginalFiber (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m) s r) T = T := by
  rw [matrixMarginalFiber_def,
    metricProj_preimage_starProjection_range
      (matrixMarginalOp (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m))
      (isClosed_range_matrixMarginalOp (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m)),
    moorePenrose_matrixMarginalOp_of_eq_zero, sub_zero]

/-! ### Unscaled prescribed row and column sums & Romero's consistent entrywise formula -/

/-- The all-ones vector `[1, 1, ..., 1]ᵀ` in `EuclideanSpace ℝ ι`. -/
def onesVec (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (ι : Type*) : onesVec ι = WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) := rfl

@[simp, grind =]
theorem onesVec_apply {ι : Type*} (i : ι) : onesVec ι i = 1 := rfl

/-- Squared Euclidean norm of `onesVec ι` equals `Fintype.card ι`. -/
theorem norm_sq_onesVec (ι : Type*) [Fintype ι] :
    ‖onesVec ι‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- For nonempty `ι`, `onesVec ι ≠ 0`. -/
theorem onesVec_ne_zero (ι : Type*) [Nonempty ι] : onesVec ι ≠ 0 := by
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
  simp at h0

/-- Nonemptiness of the least-squares prescribed row/column sum fiber. -/
theorem rowColSumFiber_nonempty (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) :
    (matrixMarginalFiber (onesVec n) (onesVec m) s r).Nonempty :=
  matrixMarginalFiber_nonempty (onesVec n) (onesVec m) s r

/-- Frobenius metric projection onto rectangular matrices with prescribed (least-squares) row sums
`s` and column sums `r` when `m` and `n` are nonempty. -/
theorem metricProj_rowColSumFiber [Nonempty m] [Nonempty n]
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) (T : Matrix m n ℝ) :
    Optimization.metricProj (matrixMarginalFiber (onesVec n) (onesVec m) s r) T =
      T - ((Fintype.card n : ℝ))⁻¹ •
            (Matrix.vecMulVec (T *ᵥ (onesVec n).ofLp - s.ofLp) (onesVec n).ofLp -
              (⟪onesVec m, WithLp.toLp 2 (T *ᵥ (onesVec n).ofLp) - s⟫_ℝ /
                ((Fintype.card n : ℝ) + (Fintype.card m : ℝ))) •
                Matrix.vecMulVec (onesVec m).ofLp (onesVec n).ofLp) -
        ((Fintype.card m : ℝ))⁻¹ •
            (Matrix.vecMulVec (onesVec m).ofLp (Tᵀ *ᵥ (onesVec m).ofLp - r.ofLp) -
              (⟪onesVec n, WithLp.toLp 2 (Tᵀ *ᵥ (onesVec m).ofLp) - r⟫_ℝ /
                ((Fintype.card n : ℝ) + (Fintype.card m : ℝ))) •
                Matrix.vecMulVec (onesVec m).ofLp (onesVec n).ofLp) := by
  rw [metricProj_matrixMarginalFiber_of_ne_zero (onesVec_ne_zero n) (onesVec_ne_zero m),
    norm_sq_onesVec n, norm_sq_onesVec m]

/-- Accounting consistency equivalence: for nonempty `m` and `n`, `(s, r)` belongs to the range of
`matrixMarginalOp (onesVec n) (onesVec m)` if and only if `⟪onesVec n, r⟫_ℝ = ⟪onesVec m, s⟫_ℝ`. -/
theorem mem_range_rowColSum_iff [Nonempty m] [Nonempty n]
    (s : EuclideanSpace ℝ m) (r : EuclideanSpace ℝ n) :
    WithLp.toLp 2 (s, r) ∈ (matrixMarginalOp (onesVec n) (onesVec m)).range ↔
      ⟪onesVec n, r⟫_ℝ = ⟪onesVec m, s⟫_ℝ := by
  rw [range_matrixMarginalOp,
    range_marginalOp_of_ne_zero (onesVec_ne_zero n) (onesVec_ne_zero m),
    Submodule.mem_orthogonal_singleton_iff_inner_right, WithLp.prod_inner_apply]
  simp only [inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Romero's entrywise projection formula: under the accounting consistency condition
`⟪onesVec n, r⟫_ℝ = ⟪onesVec m, s⟫_ℝ` on nonempty `m, n`, the `(i, j)`-entry of the Frobenius
projection onto `{T | T 1 = s ∧ Tᵀ 1 = r}` equals
`T i j + (s i - (T 1) i) / n + (r j - (Tᵀ 1) j) / m + (⟪1, T 1⟫ - ⟪1, r⟫) / (m n)`. -/
theorem metricProj_rowColSumFiber_consistent_apply [Nonempty m] [Nonempty n]
    {s : EuclideanSpace ℝ m} {r : EuclideanSpace ℝ n}
    (hcons : ⟪onesVec n, r⟫_ℝ = ⟪onesVec m, s⟫_ℝ) (T : Matrix m n ℝ) (i : m) (j : n) :
    Optimization.metricProj (matrixMarginalFiber (onesVec n) (onesVec m) s r) T i j =
      T i j + (s i - (T *ᵥ (onesVec n).ofLp) i) / (Fintype.card n : ℝ) +
        (r j - (Tᵀ *ᵥ (onesVec m).ofLp) j) / (Fintype.card m : ℝ) +
        (⟪onesVec m, WithLp.toLp 2 (T *ᵥ (onesVec n).ofLp)⟫_ℝ - ⟪onesVec n, r⟫_ℝ) /
          ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmn : (Fintype.card n : ℝ) + (Fintype.card m : ℝ) ≠ 0 := by positivity
  have hbal :
      ⟪onesVec n, WithLp.toLp 2 (Tᵀ *ᵥ (onesVec m).ofLp)⟫_ℝ =
        ⟪onesVec m, WithLp.toLp 2 (T *ᵥ (onesVec n).ofLp)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, onesVec_apply, mul_one,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [metricProj_rowColSumFiber]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.sub_apply, onesVec_apply, mul_one, one_mul, inner_sub_right, hbal, hcons]
  change T i j - (Fintype.card n : ℝ)⁻¹ *
      ((T *ᵥ (onesVec n).ofLp) i - s i -
        (⟪onesVec m, WithLp.toLp 2 (T *ᵥ (onesVec n).ofLp)⟫_ℝ - ⟪onesVec m, s⟫_ℝ) /
          ((Fintype.card n : ℝ) + (Fintype.card m : ℝ))) -
    (Fintype.card m : ℝ)⁻¹ *
      ((Tᵀ *ᵥ (onesVec m).ofLp) j - r j -
        (⟪onesVec m, WithLp.toLp 2 (T *ᵥ (onesVec n).ofLp)⟫_ℝ - ⟪onesVec m, s⟫_ℝ) /
          ((Fintype.card n : ℝ) + (Fintype.card m : ℝ))) = _
  field_simp [hm, hn, hmn]
  ring

end RectangularMatrixProjections

/-! ### Square matrix corollaries: Glunt–Hayden–Reams and generalized bistochastic matrices -/

section SquareMatrixSet

variable {n : Type*} [Fintype n]

/-- The affine constraint set `{T : Matrix n n ℝ | T e = γ e ∧ Tᵀ f = γ f}`. -/
def matrixEigenMarginalSet (e f : EuclideanSpace ℝ n) (γ : ℝ) : Set (Matrix n n ℝ) :=
  {T | T *ᵥ e.ofLp = γ • e.ofLp ∧ Tᵀ *ᵥ f.ofLp = γ • f.ofLp}

/-- Definitional unfolding of `matrixEigenMarginalSet`. -/
theorem matrixEigenMarginalSet_def (e f : EuclideanSpace ℝ n) (γ : ℝ) :
    matrixEigenMarginalSet e f γ =
      {T | T *ᵥ e.ofLp = γ • e.ofLp ∧ Tᵀ *ᵥ f.ofLp = γ • f.ofLp} := rfl

@[simp, grind =]
theorem mem_matrixEigenMarginalSet_iff {e f : EuclideanSpace ℝ n} {γ : ℝ} {T : Matrix n n ℝ} :
    T ∈ matrixEigenMarginalSet e f γ ↔
      T *ᵥ e.ofLp = γ • e.ofLp ∧ Tᵀ *ᵥ f.ofLp = γ • f.ofLp := Iff.rfl

/-- `matrixEigenMarginalSet e f γ` is always nonempty (`γ • 1` belongs to it). -/
theorem matrixEigenMarginalSet_nonempty (e f : EuclideanSpace ℝ n) (γ : ℝ) :
    (matrixEigenMarginalSet e f γ).Nonempty := by
  classical
  refine ⟨γ • (1 : Matrix n n ℝ), ?_, ?_⟩
  · simp [Matrix.smul_mulVec]
  · simp [Matrix.transpose_smul, Matrix.smul_mulVec]

end SquareMatrixSet

section GeneralizedBistochasticDef

/-- Generalized bistochastic matrices `{T ∈ ℝ^{n×n} | T 1 = 1 ∧ Tᵀ 1 = 1}`. -/
def generalizedBistochasticSet (n : Type*) [Fintype n] : Set (Matrix n n ℝ) :=
  matrixEigenMarginalSet (onesVec n) (onesVec n) 1

/-- Definitional unfolding of `generalizedBistochasticSet`. -/
theorem generalizedBistochasticSet_def (n : Type*) [Fintype n] :
    generalizedBistochasticSet n = matrixEigenMarginalSet (onesVec n) (onesVec n) 1 := rfl

end GeneralizedBistochasticDef

section SquareMatrixProjections

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Glunt–Hayden–Reams projection formula: for nonzero `e, f ∈ ℝⁿ` and `γ ∈ ℝ`, setting
`E = ‖e‖⁻² e eᵀ` and `F = ‖f‖⁻² f fᵀ`, the Frobenius projection onto
`{T ∈ ℝ^{n×n} | T e = γ e ∧ Tᵀ f = γ f}` equals `γ • 1 + (1 - F) * (T - γ • 1) * (1 - E)`. -/
theorem metricProj_matrixEigenMarginalSet {e f : EuclideanSpace ℝ n} (he : e ≠ 0) (hf : f ≠ 0)
    (γ : ℝ) (T : Matrix n n ℝ) :
    let E : Matrix n n ℝ := (‖e‖ ^ 2)⁻¹ • Matrix.vecMulVec e.ofLp e.ofLp
    let F : Matrix n n ℝ := (‖f‖ ^ 2)⁻¹ • Matrix.vecMulVec f.ofLp f.ofLp
    Optimization.metricProj (matrixEigenMarginalSet e f γ) T =
      γ • (1 : Matrix n n ℝ) + ((1 : Matrix n n ℝ) - F) * (T - γ • (1 : Matrix n n ℝ)) *
        ((1 : Matrix n n ℝ) - E) := by
  intro E F
  set Φ := matrixToHilbertSchmidtEquiv (m := n) (n := n)
  have hpre : matrixEigenMarginalSet e f γ = Φ ⁻¹' eigenMarginalSet e f γ := by
    ext M
    simp only [mem_matrixEigenMarginalSet_iff, Set.mem_preimage, mem_eigenMarginalSet_iff, Φ,
      toContinuousLinearMap_matrixToHilbertSchmidtEquiv, adjoint_matrixToCLM, matrixToCLM_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨WithLp.ofLp_injective 2 h1, WithLp.ofLp_injective 2 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨congrArg WithLp.ofLp h1, congrArg WithLp.ofLp h2⟩
  have hmem_ran : WithLp.toLp 2 (γ • e, γ • f) ∈ (matrixMarginalOp e f).range := by
    refine ⟨γ • (1 : Matrix n n ℝ), ?_⟩
    change matrixMarginalOp e f (γ • (1 : Matrix n n ℝ)) = WithLp.toLp 2 (γ • e, γ • f)
    rw [matrixMarginalOp_apply]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective 2
      simp [Matrix.smul_mulVec]
    · apply WithLp.ofLp_injective 2
      simp [Matrix.transpose_smul, Matrix.smul_mulVec]
  have hC_eq : matrixEigenMarginalSet e f γ = matrixMarginalFiber e f (γ • e) (γ • f) :=
    (matrixMarginalFiber_eq_of_mem_range hmem_ran).symm
  have hne : (matrixEigenMarginalSet e f γ).Nonempty := matrixEigenMarginalSet_nonempty e f γ
  have hcl : IsClosed (matrixEigenMarginalSet e f γ) := by
    rw [hC_eq]
    exact isClosed_preimage_starProjection_range (matrixMarginalOp e f) _
  have hcv : Convex ℝ (matrixEigenMarginalSet e f γ) := by
    rw [hC_eq]
    exact convex_preimage_starProjection_range (matrixMarginalOp e f) _
  have hne' : (eigenMarginalSet e f γ).Nonempty := eigenMarginalSet_nonempty he hf γ
  have hmem_ran' : WithLp.toLp 2 (γ • e, γ • f) ∈ (marginalOp e f).range := by
    obtain ⟨S, hSe, hSf⟩ := hne'
    exact ⟨S, WithLp.ofLp_injective 2 (Prod.ext hSe hSf)⟩
  have hC_eq' : eigenMarginalSet e f γ = marginalFiber e f (γ • e) (γ • f) :=
    (marginalFiber_eq_of_mem_range hmem_ran').symm
  have hcl' : IsClosed (eigenMarginalSet e f γ) := by
    rw [hC_eq']
    exact isClosed_preimage_starProjection_range (marginalOp e f) _
  have hcv' : Convex ℝ (eigenMarginalSet e f γ) := by
    rw [hC_eq']
    exact convex_preimage_starProjection_range (marginalOp e f) _
  have hproj_eq :
      Φ (Optimization.metricProj (matrixEigenMarginalSet e f γ) T) =
        Optimization.metricProj (eigenMarginalSet e f γ) (Φ T) := by
    rw [Optimization.eq_metricProj_iff hne' hcl' hcv']
    refine ⟨?_, ?_⟩
    · have hmem : Optimization.metricProj (matrixEigenMarginalSet e f γ) T ∈
          matrixEigenMarginalSet e f γ :=
        Optimization.metricProj_mem hne hcl hcv T
      exact Set.mem_preimage.mp (hpre ▸ hmem)
    · intro S hS
      rw [show S = Φ (Φ.symm S) from (Φ.apply_symm_apply S).symm, ← map_sub, ← map_sub,
        Φ.inner_map_map]
      refine Optimization.inner_sub_metricProj_le_zero hne hcl hcv T ?_
      rw [hpre, Set.mem_preimage, Φ.apply_symm_apply]
      exact hS
  have hclm := congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap hproj_eq
  rw [toContinuousLinearMap_matrixToHilbertSchmidtEquiv,
    metricProj_eigenMarginalSet_toContinuousLinearMap he hf γ (Φ T)] at hclm
  have hsmul_clm : ∀ (c : ℝ) (A : Matrix n n ℝ), matrixToCLM (c • A) = c • matrixToCLM A := by
    intro c A
    ext x i
    simp [Matrix.smul_mulVec]
  have hE_clm :
      matrixToCLM E = (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ n))).starProjection := by
    rw [← toContinuousLinearMap_inv_norm_sq_hsRankOne_self he]
    dsimp only [E]
    rw [hsmul_clm, matrixToCLM_vecMulVec, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_hsRankOne]
  have hF_clm :
      matrixToCLM F = (Submodule.span ℝ ({f} : Set (EuclideanSpace ℝ n))).starProjection := by
    rw [← toContinuousLinearMap_inv_norm_sq_hsRankOne_self hf]
    dsimp only [F]
    rw [hsmul_clm, matrixToCLM_vecMulVec, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_hsRankOne]
  have h1_clm :
      matrixToCLM (1 : Matrix n n ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
    ext x i
    simp
  have hmul_clm : ∀ A B : Matrix n n ℝ, matrixToCLM (A * B) = matrixToCLM A ∘L matrixToCLM B := by
    intro A B
    ext x i
    simp [matrixToCLM_apply, Matrix.mulVec_mulVec]
  have hadd_clm : ∀ A B : Matrix n n ℝ, matrixToCLM (A + B) = matrixToCLM A + matrixToCLM B := by
    intro A B
    ext x i
    simp [Matrix.add_mulVec]
  have hsub_clm : ∀ A B : Matrix n n ℝ, matrixToCLM (A - B) = matrixToCLM A - matrixToCLM B := by
    intro A B
    ext x i
    simp [Matrix.sub_mulVec]
  apply matrixToCLM_injective
  calc matrixToCLM (Optimization.metricProj (matrixEigenMarginalSet e f γ) T)
      = γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) +
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) -
              (Submodule.span ℝ ({f} : Set (EuclideanSpace ℝ n))).starProjection) ∘L
            ((Φ T).toContinuousLinearMap - γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)) ∘L
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) -
              (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ n))).starProjection) := hclm
    _ = matrixToCLM (γ • (1 : Matrix n n ℝ) +
          ((1 : Matrix n n ℝ) - F) * (T - γ • (1 : Matrix n n ℝ)) *
            ((1 : Matrix n n ℝ) - E)) := by
        rw [hadd_clm, hsmul_clm γ 1, hmul_clm, hmul_clm, hsub_clm, hsub_clm, hsub_clm,
          hsmul_clm γ 1, h1_clm, hE_clm, hF_clm,
          toContinuousLinearMap_matrixToHilbertSchmidtEquiv T, ContinuousLinearMap.comp_assoc]

/-- For nonzero `e ∈ ℝⁿ`, setting `E = ‖e‖⁻² e eᵀ` and `C = {T ∈ ℝ^{n×n} | T e = e ∧ Tᵀ e = e}`,
we have `P_C(T) = E + (1 - E) * T * (1 - E)` for every `T ∈ ℝ^{n×n}`. -/
theorem metricProj_matrixFixedMarginalSet {e : EuclideanSpace ℝ n} (he : e ≠ 0)
    (T : Matrix n n ℝ) :
    let E : Matrix n n ℝ := (‖e‖ ^ 2)⁻¹ • Matrix.vecMulVec e.ofLp e.ofLp
    Optimization.metricProj (matrixEigenMarginalSet e e 1) T =
      E + ((1 : Matrix n n ℝ) - E) * T * ((1 : Matrix n n ℝ) - E) := by
  intro E
  have hEE : E * E = E := by
    have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    have hsum :
        ∑ k : n, ((‖e‖ ^ 2)⁻¹ * (e i * e k)) * ((‖e‖ ^ 2)⁻¹ * (e k * e j)) =
          (‖e‖ ^ 2)⁻¹ * (‖e‖ ^ 2)⁻¹ * (∑ k : n, e k ^ 2) * (e i * e j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, ← EuclideanSpace.real_norm_sq_eq e]
    field_simp [he2]
  rw [metricProj_matrixEigenMarginalSet he he 1 T, one_smul]
  have hsub : ((1 : Matrix n n ℝ) - E) * (T - (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) - E) =
      ((1 : Matrix n n ℝ) - E) * T * ((1 : Matrix n n ℝ) - E) -
        ((1 : Matrix n n ℝ) - E) * ((1 : Matrix n n ℝ) - E) := by
    rw [Matrix.mul_sub ((1 : Matrix n n ℝ) - E) T 1, Matrix.mul_one,
      Matrix.sub_mul (((1 : Matrix n n ℝ) - E) * T)]
  have hidem : ((1 : Matrix n n ℝ) - E) * ((1 : Matrix n n ℝ) - E) = (1 : Matrix n n ℝ) - E := by
    rw [Matrix.mul_sub ((1 : Matrix n n ℝ) - E) 1 E, Matrix.mul_one,
      Matrix.sub_mul (1 : Matrix n n ℝ) E E, Matrix.one_mul, hEE]
    abel
  rw [hsub, hidem]
  abel

/-- Khoury / Glunt–Hayden–Reams projection formula onto generalized bistochastic matrices:
for nonempty finite `n`, setting `u = [1, …, 1]ᵀ` and `J = (1 / n) u uᵀ`, the Frobenius projection
onto `generalizedBistochasticSet n` equals `J + (1 - J) * T * (1 - J)`. -/
theorem metricProj_generalizedBistochasticSet [Nonempty n] (T : Matrix n n ℝ) :
    let J : Matrix n n ℝ := ((Fintype.card n : ℝ))⁻¹ •
      Matrix.vecMulVec (onesVec n).ofLp (onesVec n).ofLp
    Optimization.metricProj (generalizedBistochasticSet n) T =
      J + ((1 : Matrix n n ℝ) - J) * T * ((1 : Matrix n n ℝ) - J) := by
  simpa only [generalizedBistochasticSet_def, norm_sq_onesVec] using
    metricProj_matrixFixedMarginalSet (onesVec_ne_zero n) T

end SquareMatrixProjections

/-! ### Hyper-box projection, `4 × 5` witness, and splitting algorithms -/

section HyperBoxBasic

variable {m n : Type*}

/-- The closed convex hyper-box `A = ∏_{i, j} [0, min (s i) (r j)]`. -/
def hyperBoxSet (s : m → ℝ) (r : n → ℝ) : Set (Matrix m n ℝ) :=
  {T | ∀ i j, 0 ≤ T i j ∧ T i j ≤ min (s i) (r j)}

/-- Definitional unfolding of `hyperBoxSet`. -/
theorem hyperBoxSet_def (s : m → ℝ) (r : n → ℝ) :
    hyperBoxSet s r = {T | ∀ i j, 0 ≤ T i j ∧ T i j ≤ min (s i) (r j)} := rfl

@[simp, grind =]
theorem mem_hyperBoxSet_iff {s : m → ℝ} {r : n → ℝ} {T : Matrix m n ℝ} :
    T ∈ hyperBoxSet s r ↔ ∀ i j, 0 ≤ T i j ∧ T i j ≤ min (s i) (r j) := Iff.rfl

/-- For nonnegative `s` and `r`, `0 ∈ hyperBoxSet s r`. -/
theorem zero_mem_hyperBoxSet {s : m → ℝ} {r : n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hr : ∀ j, 0 ≤ r j) :
    (0 : Matrix m n ℝ) ∈ hyperBoxSet s r := fun i j ↦
  ⟨le_rfl, le_min (hs i) (hr j)⟩

/-- `hyperBoxSet s r` is closed in `Matrix m n ℝ`. -/
theorem isClosed_hyperBoxSet (s : m → ℝ) (r : n → ℝ) : IsClosed (hyperBoxSet s r) := by
  have heq : hyperBoxSet s r =
      ⋂ i : m, ⋂ j : n, ({T : Matrix m n ℝ | 0 ≤ T i j} ∩
        {T : Matrix m n ℝ | T i j ≤ min (s i) (r j)}) := by
    ext T
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have hcont : Continuous (fun T : Matrix m n ℝ ↦ T i j) := by fun_prop
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- `hyperBoxSet s r` is convex over `ℝ`. -/
theorem convex_hyperBoxSet (s : m → ℝ) (r : n → ℝ) : Convex ℝ (hyperBoxSet s r) := by
  intro A hA B hB a b ha hb hab i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith [(hA i j).1, (hB i j).1], ?_⟩
  have hm : a * min (s i) (r j) + b * min (s i) (r j) = min (s i) (r j) := by
    rw [← add_mul, hab, one_mul]
  nlinarith [(hA i j).2, (hB i j).2]

end HyperBoxBasic

section NumericalSetup

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Entrywise Frobenius metric projection onto `hyperBoxSet s r`:
for nonnegative `s` and `r`, `P_A(T)_{i, j} = max 0 (min (min (s i) (r j)) (T i j))`. -/
theorem metricProj_hyperBoxSet {s : m → ℝ} {r : n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hr : ∀ j, 0 ≤ r j) (T : Matrix m n ℝ) :
    Optimization.metricProj (hyperBoxSet s r) T =
      Matrix.of fun i j ↦ max 0 (min (min (s i) (r j)) (T i j)) := by
  set P : Matrix m n ℝ := Matrix.of fun i j ↦ max 0 (min (min (s i) (r j)) (T i j))
  have hne : (hyperBoxSet s r).Nonempty := ⟨0, zero_mem_hyperBoxSet hs hr⟩
  have hcl : IsClosed (hyperBoxSet s r) := isClosed_hyperBoxSet s r
  have hcv : Convex ℝ (hyperBoxSet s r) := convex_hyperBoxSet s r
  symm
  rw [Optimization.eq_metricProj_iff hne hcl hcv]
  refine ⟨fun i j ↦ ⟨le_max_left _ _, max_le (le_min (hs i) (hr j)) (min_le_left _ _)⟩,
    fun Y hY ↦ ?_⟩
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  simp only [Matrix.sub_apply, P, Matrix.of_apply]
  have h0u : 0 ≤ min (s i) (r j) := le_min (hs i) (hr j)
  rcases le_total (T i j) 0 with hlo | hlo
  · rw [max_eq_left ((min_le_right _ _).trans hlo)]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [(hY i j).1])
  · rcases le_total (T i j) (min (s i) (r j)) with hhi | hhi
    · rw [min_eq_right hhi, max_eq_right hlo, sub_self, zero_mul]
    · rw [min_eq_left hhi, max_eq_right h0u]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhi) (sub_nonpos.mpr (hY i j).2)

/-- Prescribed row sums `s̄ = [32, 43, 33, 23]ᵀ` for the `4 × 5` transportation polytope problem. -/
def exampleRowSums : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![32, 43, 33, 23]

/-- Prescribed column sums `r̄ = [24, 18, 37, 27, 25]ᵀ` for the `4 × 5` transportation polytope
problem. -/
def exampleColSums : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![24, 18, 37, 27, 25]

/-- Explicit nonnegative integer witness matrix for the `4 × 5` transportation polytope problem. -/
def exampleWitnessMatrix : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 9 | 0, 1 => 4 | 0, 2 => 8 | 0, 3 => 4 | 0, 4 => 7
    | 1, 0 => 7 | 1, 1 => 9 | 1, 2 => 15 | 1, 3 => 7 | 1, 4 => 5
    | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 9 | 2, 3 => 10 | 2, 4 => 9
    | 3, 0 => 5 | 3, 1 => 3 | 3, 2 => 5 | 3, 3 => 6 | 3, 4 => 4
    | _, _ => 0

/-- The prescribed row and column sums `exampleRowSums` and `exampleColSums` satisfy the accounting
consistency condition `∑ s̄ = ∑ r̄ = 131`. -/
theorem exampleSums_consistent :
    ⟪onesVec (Fin 5), exampleColSums⟫_ℝ = ⟪onesVec (Fin 4), exampleRowSums⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, onesVec_apply, mul_one,
    Fin.sum_univ_five, Fin.sum_univ_four, exampleColSums, exampleRowSums]
  norm_num

/-- Non-vacuity witness: `exampleWitnessMatrix` belongs to the intersection `A ∩ B` of the
hyper-box `hyperBoxSet` and the affine row/column sum subspace `matrixMarginalFiber`. -/
theorem exampleWitnessMatrix_mem_inter :
    exampleWitnessMatrix ∈ hyperBoxSet exampleRowSums.ofLp exampleColSums.ofLp ∩
      matrixMarginalFiber (onesVec (Fin 5)) (onesVec (Fin 4)) exampleRowSums exampleColSums := by
  have hrow : exampleWitnessMatrix *ᵥ (onesVec (Fin 5)).ofLp = exampleRowSums.ofLp := by
    ext i
    fin_cases i <;>
      simp [exampleWitnessMatrix, exampleRowSums, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      norm_num
  have hcol : exampleWitnessMatrixᵀ *ᵥ (onesVec (Fin 4)).ofLp = exampleColSums.ofLp := by
    ext j
    fin_cases j <;>
      simp [exampleWitnessMatrix, exampleColSums, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hbox : exampleWitnessMatrix ∈ hyperBoxSet exampleRowSums.ofLp exampleColSums.ofLp := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleWitnessMatrix, exampleRowSums, exampleColSums] <;> norm_num
  have hmem_ran :
      WithLp.toLp 2 (exampleRowSums, exampleColSums) ∈
        (matrixMarginalOp (onesVec (Fin 5)) (onesVec (Fin 4))).range :=
    (mem_range_rowColSum_iff exampleRowSums exampleColSums).mpr exampleSums_consistent
  refine ⟨hbox, ?_⟩
  rw [matrixMarginalFiber_eq_of_mem_range hmem_ran]
  exact ⟨hrow, hcol⟩

end NumericalSetup

section SplittingOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Feasibility residual `δ(T) = ‖P_A(T) - P_B(P_A(T))‖`. -/
def feasibilityGap (A B : Set H) (T : H) : ℝ :=
  ‖Optimization.metricProj A T - Optimization.metricProj B (Optimization.metricProj A T)‖

/-- Definitional unfolding of `feasibilityGap`. -/
theorem feasibilityGap_def (A B : Set H) (T : H) :
    feasibilityGap A B T =
      ‖Optimization.metricProj A T - Optimization.metricProj B (Optimization.metricProj A T)‖ :=
  rfl

/-- For nonempty closed convex `A` and `B`, `feasibilityGap A B T = 0` iff `P_A(T) ∈ A ∩ B`. -/
theorem feasibilityGap_eq_zero_iff {A B : Set H}
    (hA_ne : A.Nonempty) (hA_cl : IsClosed A) (hA_cv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_cl : IsClosed B) (hB_cv : Convex ℝ B) (T : H) :
    feasibilityGap A B T = 0 ↔ Optimization.metricProj A T ∈ A ∩ B := by
  rw [feasibilityGap_def, norm_eq_zero, sub_eq_zero]
  have hmemA : Optimization.metricProj A T ∈ A :=
    Optimization.metricProj_mem hA_ne hA_cl hA_cv T
  constructor
  · intro heq
    refine ⟨hmemA, ?_⟩
    rw [heq]
    exact Optimization.metricProj_mem hB_ne hB_cl hB_cv _
  · rintro ⟨_, hmemB⟩
    exact (Optimization.metricProj_eq_self hmemB).symm

/-- Douglas–Rachford (DR) update operator `T ↦ T - P_A(T) + P_B(2 P_A(T) - T)`. -/
def drStep (A B : Set H) (T : H) : H :=
  T - Optimization.metricProj A T +
    Optimization.metricProj B ((2 : ℝ) • Optimization.metricProj A T - T)

/-- Method of Alternating Projections (MAP) update operator `T ↦ P_B(P_A(T))`. -/
def mapStep (A B : Set H) (T : H) : H :=
  Optimization.metricProj B (Optimization.metricProj A T)

/-- Dykstra (Dyk) one-step update `(T, R) ↦ (P_B(P_A(T + R)), T + R - P_A(T + R))`. -/
def dykstraStep (A B : Set H) (state : H × H) : H × H :=
  let aNext := Optimization.metricProj A (state.1 + state.2)
  (Optimization.metricProj B aNext, state.1 + state.2 - aNext)

/-- Every point `T ∈ A ∩ B` is a fixed point of `drStep A B`. -/
theorem drStep_eq_self_of_mem_inter {A B : Set H} {T : H}
    (hA : T ∈ A) (hB : T ∈ B) : drStep A B T = T := by
  simp only [drStep, Optimization.metricProj_eq_self hA, two_smul, add_sub_cancel_right,
    Optimization.metricProj_eq_self hB, sub_self, zero_add]

/-- Every point `T ∈ A ∩ B` is a fixed point of `mapStep A B`. -/
theorem mapStep_eq_self_of_mem_inter {A B : Set H} {T : H}
    (hA : T ∈ A) (hB : T ∈ B) : mapStep A B T = T := by
  simp only [mapStep, Optimization.metricProj_eq_self hA, Optimization.metricProj_eq_self hB]

/-- Every point `(T, 0)` with `T ∈ A ∩ B` is a fixed point of `dykstraStep A B`. -/
theorem dykstraStep_eq_self_of_mem_inter {A B : Set H} {T : H}
    (hA : T ∈ A) (hB : T ∈ B) : dykstraStep A B (T, 0) = (T, 0) := by
  simp only [dykstraStep, add_zero, Optimization.metricProj_eq_self hA,
    Optimization.metricProj_eq_self hB, sub_self]

end SplittingOperators

end Papers.arxiv_2105_12222
