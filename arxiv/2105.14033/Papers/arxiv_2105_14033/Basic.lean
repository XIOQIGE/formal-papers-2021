module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Ling Liang, Luca Carlone,
   Kim-Chuan Toh, "An inexact projected gradient method with rounding and lifting by nonlinear
   programming for solving rank-one semidefinite relaxation of polynomial optimization",
   arXiv:2105.14033, https://arxiv.org/abs/2105.14033, DOI:
   https://doi.org/10.1007/s10107-022-01912-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Standard-Form Semidefinite Programs, KKT Conditions, and Relative KKT Residuals

This module formalizes the foundational standard-form semidefinite programming (SDP) setup of
Yang, Liang, Carlone, and Toh (*STRIDE*, `arxiv-2105.14033`) over `Matrix.SymmFrobenius n` and
`ProperCone.psdCone n`:

1. **Explicit SDP constraint map `sdpConstraintOp`**: the continuous linear map
   $\mathcal{A}(X) = (\langle A_i, X \rangle)_{i \in m}$ into `EuclideanSpace ℝ m`, its explicit
   adjoint formula $\mathcal{A}^* y = \sum_{i \in m} y_i A_i$, and the equivalence between
   surjectivity of $\mathcal{A}$ and linear independence of $\{A_i\}_{i \in m}$.
2. **Standard-form SDP KKT conditions and Slater characterizations**: the predicate
   `IsSdpKKT`, primal/dual feasibility and optimality accessors, equivalence with
   `ProperCone.IsPrimalOptimal` / `ProperCone.IsDualOptimal` and zero duality gap,
   positive-semidefinite/positive-definite Slater characterizations, and KKT existence under
   primal and dual Slater conditions.
3. **Approximate primal feasible set $\mathcal{F}_\varepsilon$ and lower bound**: the
   $\varepsilon$-relaxed feasible set `approxPrimalFeasible` and the Jiang–Sun–Toh lower bound
   $-\lVert y^\star \rVert \varepsilon \le \langle C, X - X^\star \rangle$ for any
   $X \in \mathcal{F}_\varepsilon$.
4. **Relative KKT residuals**: the normalized primal feasibility, dual feasibility, duality gap,
   and combined relative KKT residuals `sdpRelPrimalRes`, `sdpRelDualRes`, `sdpRelGapRes`, and
   `sdpRelKKTRes`, with nonnegativity, guarded denominator positivity, tolerance bounds, and zero
   equivalence with `IsSdpKKT` on `ProperCone.psdCone n`.
5. **Nontrivial `Fin 2` witnesses**: a concrete trace-constrained `2 × 2` SDP instance satisfying
   surjectivity, primal Slater, dual Slater, exact KKT optimality with zero relative KKT residual,
   and an explicit strictly primal-feasible non-KKT witness with strictly positive relative KKT
   residual.

## Main declarations

- `Papers.arxiv_2105_14033.sdpConstraintOp`, `Papers.arxiv_2105_14033.sdpConstraintOp_def`,
  `Papers.arxiv_2105_14033.sdpConstraintOp_ofLp_apply`,
  `Papers.arxiv_2105_14033.adjoint_sdpConstraintOp`,
  `Papers.arxiv_2105_14033.surjective_sdpConstraintOp_iff_linearIndependent`.
- `Papers.arxiv_2105_14033.IsSdpKKT`, `Papers.arxiv_2105_14033.isSdpKKT_def`,
  `Papers.arxiv_2105_14033.isSdpKKT_iff`, `Papers.arxiv_2105_14033.isSdpKKT_iff_optimal`,
  `Papers.arxiv_2105_14033.mem_dualFeasible_psdCone_iff`,
  `Papers.arxiv_2105_14033.hasPrimalSlater_psdCone_iff`,
  `Papers.arxiv_2105_14033.hasDualSlater_psdCone_iff`,
  `Papers.arxiv_2105_14033.exists_isSdpKKT_of_slater`.
- `Papers.arxiv_2105_14033.approxPrimalFeasible`,
  `Papers.arxiv_2105_14033.approxPrimalFeasible_def`,
  `Papers.arxiv_2105_14033.mem_approxPrimalFeasible_iff`,
  `Papers.arxiv_2105_14033.primalFeasible_subset_approxPrimalFeasible`,
  `Papers.arxiv_2105_14033.approxPrimalFeasible_zero`,
  `Papers.arxiv_2105_14033.neg_norm_mul_le_inner_sub_of_approxPrimalFeasible`,
  `Papers.arxiv_2105_14033.neg_norm_mul_le_inner_sub_of_approxPrimalFeasible_of_optimal`.
- `Papers.arxiv_2105_14033.sdpRelPrimalRes`, `Papers.arxiv_2105_14033.sdpRelDualRes`,
  `Papers.arxiv_2105_14033.sdpRelGapRes`, `Papers.arxiv_2105_14033.sdpRelKKTRes`,
  `Papers.arxiv_2105_14033.sdpRelKKTRes_le_iff`,
  `Papers.arxiv_2105_14033.sdpRelKKTRes_eq_zero_iff`,
  `Papers.arxiv_2105_14033.sdpRelKKTRes_eq_zero_iff_isSdpKKT`.
- `Papers.arxiv_2105_14033.finTwoTraceFamily`, `Papers.arxiv_2105_14033.finTwoDiagCost`,
  `Papers.arxiv_2105_14033.finTwo_sdp_kkt_and_slater_witness`,
  `Papers.arxiv_2105_14033.finTwo_sdp_not_isSdpKKT_witness`.

## Source correspondence

- `introduction.tex`:
  - `\label{eq:primalSDP}`, `\label{eq:dualSDP}`: `Papers.arxiv_2105_14033.sdpConstraintOp`,
    `Papers.arxiv_2105_14033.adjoint_sdpConstraintOp`,
    `Papers.arxiv_2105_14033.surjective_sdpConstraintOp_iff_linearIndependent`,
    `Papers.arxiv_2105_14033.mem_dualFeasible_psdCone_iff`.
  - `\label{eq-kkt-sdp}`: `Papers.arxiv_2105_14033.IsSdpKKT`,
    `Papers.arxiv_2105_14033.isSdpKKT_iff_optimal`,
    `Papers.arxiv_2105_14033.hasPrimalSlater_psdCone_iff`,
    `Papers.arxiv_2105_14033.hasDualSlater_psdCone_iff`,
    `Papers.arxiv_2105_14033.exists_isSdpKKT_of_slater`.
- `proof-iPGM.tex`:
  - `\mathcal{F}_k`: `Papers.arxiv_2105_14033.approxPrimalFeasible`,
    `Papers.arxiv_2105_14033.primalFeasible_subset_approxPrimalFeasible`,
    `Papers.arxiv_2105_14033.approxPrimalFeasible_zero`.
  - Jiang–Sun–Toh lower bound on `\mathcal{F}_k`:
    `Papers.arxiv_2105_14033.neg_norm_mul_le_inner_sub_of_approxPrimalFeasible`,
    `Papers.arxiv_2105_14033.neg_norm_mul_le_inner_sub_of_approxPrimalFeasible_of_optimal`.
- `experiments.tex`:
  - `\label{eq:relative-KKT}`: `Papers.arxiv_2105_14033.sdpRelPrimalRes`,
    `Papers.arxiv_2105_14033.sdpRelDualRes`, `Papers.arxiv_2105_14033.sdpRelGapRes`,
    `Papers.arxiv_2105_14033.sdpRelKKTRes`, `Papers.arxiv_2105_14033.sdpRelKKTRes_le_iff`,
    `Papers.arxiv_2105_14033.sdpRelKKTRes_eq_zero_iff`,
    `Papers.arxiv_2105_14033.sdpRelKKTRes_eq_zero_iff_isSdpKKT`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_14033

/-! ### Explicit SDP constraint map -/

section ConstraintOpDef

variable {n m : Type*} [Fintype n]

/-- The explicit standard-form SDP linear constraint map
$\mathcal{A}(X) = (\langle A_i, X \rangle)_{i \in m}$ from `Matrix.SymmFrobenius n` to
`EuclideanSpace ℝ m`. -/
noncomputable def sdpConstraintOp (A : m → Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m where
  toFun X := WithLp.toLp 2 (fun i ↦ inner ℝ (A i) X)
  map_add' X₁ X₂ := by
    ext i
    simp [inner_add_right]
  map_smul' r X := by
    ext i
    simp [inner_smul_right]
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_const.inner continuous_id)

/-- Definitional function equality for `Papers.arxiv_2105_14033.sdpConstraintOp`. -/
lemma sdpConstraintOp_def (A : m → Matrix.SymmFrobenius n) :
    ⇑(sdpConstraintOp A) = fun X ↦ WithLp.toLp 2 (fun i ↦ inner ℝ (A i) X) := rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.sdpConstraintOp`. -/
lemma sdpConstraintOp_apply (A : m → Matrix.SymmFrobenius n) (X : Matrix.SymmFrobenius n) :
    sdpConstraintOp A X = WithLp.toLp 2 (fun i ↦ inner ℝ (A i) X) := rfl

/-- Coordinate `i` of `sdpConstraintOp A X` equals `inner ℝ (A i) X`. -/
@[simp, grind =] lemma sdpConstraintOp_ofLp_apply (A : m → Matrix.SymmFrobenius n)
    (X : Matrix.SymmFrobenius n) (i : m) :
    (sdpConstraintOp A X).ofLp i = inner ℝ (A i) X := rfl

end ConstraintOpDef

section ConstraintOpAdjoint

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The Hilbert-space adjoint of `sdpConstraintOp A` sends `y : EuclideanSpace ℝ m` to
`∑ i : m, y.ofLp i • A i`. -/
@[simp] theorem adjoint_sdpConstraintOp (A : m → Matrix.SymmFrobenius n)
    (y : EuclideanSpace ℝ m) :
    (sdpConstraintOp A).adjoint y = ∑ i : m, y.ofLp i • A i := by
  refine ext_inner_right ℝ fun X ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sdpConstraintOp_ofLp_apply, inner_smul_left, RCLike.conj_to_real, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- `sdpConstraintOp A` has injective adjoint if and only if `A : m → Matrix.SymmFrobenius n` is
`ℝ`-linearly independent. -/
theorem injective_adjoint_sdpConstraintOp_iff_linearIndependent
    (A : m → Matrix.SymmFrobenius n) :
    Function.Injective (sdpConstraintOp A).adjoint ↔ LinearIndependent ℝ A := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hinj g hg i ↦ ?_, fun hli y₁ y₂ heq ↦ ?_⟩
  · let y : EuclideanSpace ℝ m := WithLp.toLp 2 g
    have hy0 : y = 0 := hinj <| by
      rw [adjoint_sdpConstraintOp, map_zero]
      exact hg
    exact congrFun (congrArg WithLp.ofLp hy0) i
  · have hsub : ∑ i : m, (y₁.ofLp i - y₂.ofLp i) • A i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← adjoint_sdpConstraintOp, heq, sub_self]
    have hcoord := hli (fun i ↦ y₁.ofLp i - y₂.ofLp i) hsub
    exact PiLp.ext fun i ↦ sub_eq_zero.mp (hcoord i)

end ConstraintOpAdjoint

section ConstraintOpSurjective

variable {n m : Type*} [Fintype n] [Finite m]

/-- `sdpConstraintOp A` is surjective if and only if the family `A : m → SymmFrobenius n` is
`ℝ`-linearly independent. -/
theorem surjective_sdpConstraintOp_iff_linearIndependent (A : m → Matrix.SymmFrobenius n) :
    Function.Surjective (sdpConstraintOp A) ↔ LinearIndependent ℝ A := by
  let _ := Fintype.ofFinite m
  refine ⟨fun hsurj ↦ Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_, fun hli ↦ ?_⟩
  · let y : EuclideanSpace ℝ m := WithLp.toLp 2 g
    have hadj : (sdpConstraintOp A).adjoint y = 0 := by
      rw [adjoint_sdpConstraintOp]
      exact hg
    obtain ⟨X, hX⟩ := hsurj y
    have hsq : ‖y‖ ^ 2 = 0 := by
      calc ‖y‖ ^ 2 = inner ℝ y y := (real_inner_self_eq_norm_sq y).symm
        _ = inner ℝ y (sdpConstraintOp A X) := by rw [hX]
        _ = inner ℝ ((sdpConstraintOp A).adjoint y) X :=
            (ContinuousLinearMap.adjoint_inner_left (sdpConstraintOp A) X y).symm
        _ = 0 := by rw [hadj, inner_zero_left]
    have hy0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact congrFun (congrArg WithLp.ofLp hy0) i
  · change Function.Surjective (sdpConstraintOp A).toLinearMap
    rw [← LinearMap.range_eq_top]
    by_contra hne
    let R : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range (sdpConstraintOp A).toLinearMap
    have hR : Rᗮ ≠ ⊥ := by
      rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
      exact hne
    obtain ⟨y, hyR, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
    have hadj0 : (sdpConstraintOp A).adjoint y = 0 := by
      have hself : inner ℝ ((sdpConstraintOp A).adjoint y) ((sdpConstraintOp A).adjoint y) = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact (Submodule.mem_orthogonal' R y).mp hyR
          (sdpConstraintOp A ((sdpConstraintOp A).adjoint y))
          ⟨(sdpConstraintOp A).adjoint y, rfl⟩
      exact real_inner_self_nonpos.mp hself.le
    rw [adjoint_sdpConstraintOp] at hadj0
    have hy_coord : ∀ i : m, y.ofLp i = 0 := Fintype.linearIndependent_iff.mp hli y.ofLp hadj0
    exact hy0 (PiLp.ext hy_coord)

end ConstraintOpSurjective

/-! ### Standard-form SDP KKT conditions and Slater characterizations -/

section SdpPrimalSlater

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Primal Slater strict feasibility for standard-form SDP `(A, b)` over `ProperCone.psdCone n` is
equivalent to the existence of a positive-definite `X : Matrix.SymmFrobenius n` with `A X = b`. -/
theorem hasPrimalSlater_psdCone_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} :
    (ProperCone.psdCone n).HasPrimalSlater A b ↔
      ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b := by
  simp only [ProperCone.hasPrimalSlater_iff, ProperCone.mem_interior_psdCone_iff]

end SdpPrimalSlater

section SdpKKT

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Karush–Kuhn–Tucker optimality system for the standard-form SDP pair `(A, b, C)` on
`ProperCone.psdCone n`: primal feasibility `A X = b`, dual stationarity `A.adjoint y + S = C`,
complementary slackness `inner ℝ X S = 0`, and cone membership `X, S ∈ ProperCone.psdCone n`. -/
def IsSdpKKT (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C X : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) : Prop :=
  A X = b ∧ A.adjoint y + S = C ∧ inner ℝ X S = 0 ∧
    X ∈ ProperCone.psdCone n ∧ S ∈ ProperCone.psdCone n

/-- Definitional equality for `Papers.arxiv_2105_14033.IsSdpKKT`. -/
lemma isSdpKKT_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C X : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) :
    IsSdpKKT A b C X y S =
      (A X = b ∧ A.adjoint y + S = C ∧ inner ℝ X S = 0 ∧
        X ∈ ProperCone.psdCone n ∧ S ∈ ProperCone.psdCone n) := rfl

/-- Characterization of `Papers.arxiv_2105_14033.IsSdpKKT`. -/
@[simp, grind =] lemma isSdpKKT_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n} :
    IsSdpKKT A b C X y S ↔
      A X = b ∧ A.adjoint y + S = C ∧ inner ℝ X S = 0 ∧
        X ∈ ProperCone.psdCone n ∧ S ∈ ProperCone.psdCone n := .rfl

/-- By Fejér self-duality, dual feasibility `y ∈ (ProperCone.psdCone n).dualFeasible A C` is
equivalent to `C - A.adjoint y ∈ ProperCone.psdCone n`. -/
theorem mem_dualFeasible_psdCone_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {C : Matrix.SymmFrobenius n} {y : Y} :
    y ∈ (ProperCone.psdCone n).dualFeasible A C ↔ C - A.adjoint y ∈ ProperCone.psdCone n := by
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone]

/-- Dual Slater strict feasibility on `ProperCone.psdCone n` is equivalent to the existence of
`y : Y` with positive-definite dual slack `(C - A.adjoint y).toMatrix`. -/
theorem hasDualSlater_psdCone_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {C : Matrix.SymmFrobenius n} :
    (ProperCone.psdCone n).HasDualSlater A C ↔ ∃ y : Y, (C - A.adjoint y).toMatrix.PosDef := by
  rw [ProperCone.hasDualSlater_iff, ProperCone.innerDual_psdCone]
  simp only [ProperCone.mem_interior_psdCone_iff]

/-- Extracting the dual slack identity `C - A.adjoint y = S` from `IsSdpKKT`. -/
theorem IsSdpKKT.dualSlack_eq {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) : C - A.adjoint y = S :=
  (eq_sub_of_add_eq' h.2.1).symm

/-- A KKT primal variable `X` is primal feasible for `(ProperCone.psdCone n, A, b)`. -/
theorem IsSdpKKT.primalFeasible {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) : X ∈ (ProperCone.psdCone n).primalFeasible A b :=
  ProperCone.mem_primalFeasible_iff.mpr ⟨h.2.2.2.1, h.1⟩

/-- A KKT dual multiplier `y` is dual feasible for `(ProperCone.psdCone n, A, C)`. -/
theorem IsSdpKKT.dualFeasible {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) : y ∈ (ProperCone.psdCone n).dualFeasible A C :=
  mem_dualFeasible_psdCone_iff.mpr (h.dualSlack_eq.symm ▸ h.2.2.2.2)

/-- Characterization of `IsSdpKKT` in terms of conic primal–dual optimality and zero duality gap. -/
theorem isSdpKKT_iff_optimal {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n} :
    IsSdpKKT A b C X y S ↔
      S = C - A.adjoint y ∧
        (ProperCone.psdCone n).IsPrimalOptimal A b C X ∧
        (ProperCone.psdCone n).IsDualOptimal A b C y ∧
        (ProperCone.psdCone n).primalOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C := by
  refine ⟨fun h ↦ ?_, fun ⟨hS, hP, hD, hgap⟩ ↦ ?_⟩
  · refine ⟨h.dualSlack_eq.symm, ?_⟩
    rw [ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff]
    exact ⟨h.primalFeasible, h.dualFeasible, h.dualSlack_eq.symm ▸ h.2.2.1⟩
  · have hk := ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff.mp ⟨hP, hD, hgap⟩
    obtain ⟨hX, hAX⟩ := ProperCone.mem_primalFeasible_iff.mp hk.1
    have hS_mem : S ∈ ProperCone.psdCone n := hS ▸ mem_dualFeasible_psdCone_iff.mp hk.2.1
    refine ⟨hAX, ?_, hS ▸ hk.2.2, hX, hS_mem⟩
    rw [hS, add_sub_cancel]

/-- Equivalence between `IsSdpKKT A b C X y (C - A.adjoint y)` and primal–dual optimality with
zero duality gap. -/
theorem isSdpKKT_dualSlack_iff_optimal {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} :
    IsSdpKKT A b C X y (C - A.adjoint y) ↔
      (ProperCone.psdCone n).IsPrimalOptimal A b C X ∧
        (ProperCone.psdCone n).IsDualOptimal A b C y ∧
        (ProperCone.psdCone n).primalOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C := by
  rw [isSdpKKT_iff_optimal]
  simp

/-- Existence of a KKT slack `S` satisfying `IsSdpKKT A b C X y S` is equivalent to primal–dual
optimality of `(X, y)` with zero duality gap. -/
theorem exists_isSdpKKT_iff_optimal {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} :
    (∃ S : Matrix.SymmFrobenius n, IsSdpKKT A b C X y S) ↔
      (ProperCone.psdCone n).IsPrimalOptimal A b C X ∧
        (ProperCone.psdCone n).IsDualOptimal A b C y ∧
        (ProperCone.psdCone n).primalOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C :=
  ⟨fun ⟨_, h⟩ ↦ (isSdpKKT_iff_optimal.mp h).2,
    fun h ↦ ⟨C - A.adjoint y, isSdpKKT_dualSlack_iff_optimal.mpr h⟩⟩

/-- A KKT primal variable `X` is primal optimal for `(ProperCone.psdCone n, A, b, C)`. -/
theorem IsSdpKKT.isPrimalOptimal {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) : (ProperCone.psdCone n).IsPrimalOptimal A b C X :=
  (isSdpKKT_iff_optimal.mp h).2.1

/-- A KKT dual multiplier `y` is dual optimal for `(ProperCone.psdCone n, A, b, C)`. -/
theorem IsSdpKKT.isDualOptimal {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) : (ProperCone.psdCone n).IsDualOptimal A b C y :=
  (isSdpKKT_iff_optimal.mp h).2.2.1

/-- At a KKT triple `(X, y, S)`, strong duality holds with zero duality gap. -/
theorem IsSdpKKT.primalOptVal_eq_dualOptVal {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) :
    (ProperCone.psdCone n).primalOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C :=
  (isSdpKKT_iff_optimal.mp h).2.2.2

/-- At a KKT triple `(X, y, S)`, `primalOptVal` equals `(inner ℝ C X : EReal)`. -/
theorem IsSdpKKT.primalOptVal_eq_inner {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) :
    (ProperCone.psdCone n).primalOptVal A b C = (inner ℝ C X : EReal) :=
  (ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp h.isPrimalOptimal).2

/-- At a KKT triple `(X, y, S)`, `dualOptVal` equals `(inner ℝ b y : EReal)`. -/
theorem IsSdpKKT.dualOptVal_eq_inner {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) :
    (ProperCone.psdCone n).dualOptVal A b C = (inner ℝ b y : EReal) :=
  (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp h.isDualOptimal).2

/-- Strong objective equality `inner ℝ C X = inner ℝ b y` at any KKT triple `(X, y, S)`. -/
theorem IsSdpKKT.inner_obj_eq {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) : inner ℝ C X = inner ℝ b y := by
  have hsub := ProperCone.sub_inner_eq_inner_dualSlack h.primalFeasible (c := C) (y := y)
  rw [h.dualSlack_eq, h.2.2.1] at hsub
  exact sub_eq_zero.mp hsub

/-- Matrix-product complementary slackness `X.toMatrix * S.toMatrix = 0` at any KKT triple. -/
theorem IsSdpKKT.toMatrix_mul_eq_zero {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsSdpKKT A b C X y S) : X.toMatrix * S.toMatrix = 0 :=
  (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone h.2.2.2.1 h.2.2.2.2).mp h.2.2.1

end SdpKKT

section SdpSlaterFiniteDim

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- When `Y` is finite-dimensional and both primal and dual Slater conditions hold, there exists a
standard-form SDP KKT triple `(X, y, S)`. -/
theorem exists_isSdpKKT_of_slater {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} (hP : (ProperCone.psdCone n).HasPrimalSlater A b)
    (hD : (ProperCone.psdCone n).HasDualSlater A C) :
    ∃ X y S, IsSdpKKT A b C X y S := by
  obtain ⟨_, heq, _, X, y, hxOpt, hyOpt, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  exact ⟨X, y, C - A.adjoint y, isSdpKKT_dualSlack_iff_optimal.mpr ⟨hxOpt, hyOpt, heq.symm⟩⟩

end SdpSlaterFiniteDim

/-! ### Approximate primal feasible set and Lemma 3.4 lower bound -/

section ApproxFeasible

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The $\varepsilon$-approximate primal feasible set
$\mathcal{F}_\varepsilon = \{X \in \mathbb{S}_+^n : \lVert \mathcal{A}(X) - b \rVert \le
\varepsilon\}$. -/
def approxPrimalFeasible (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (ε : ℝ) :
    Set (Matrix.SymmFrobenius n) :=
  {X ∈ ProperCone.psdCone n | ‖A X - b‖ ≤ ε}

/-- Definitional set equality for `Papers.arxiv_2105_14033.approxPrimalFeasible`. -/
lemma approxPrimalFeasible_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (ε : ℝ) :
    approxPrimalFeasible A b ε = {X ∈ ProperCone.psdCone n | ‖A X - b‖ ≤ ε} := rfl

/-- Membership in `approxPrimalFeasible A b ε` means `X ∈ ProperCone.psdCone n` and
`‖A X - b‖ ≤ ε`. -/
@[simp, grind =] lemma mem_approxPrimalFeasible_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {b : Y} {ε : ℝ} {X : Matrix.SymmFrobenius n} :
    X ∈ approxPrimalFeasible A b ε ↔ X ∈ ProperCone.psdCone n ∧ ‖A X - b‖ ≤ ε := .rfl

/-- Exact primal feasibility implies `ε`-approximate primal feasibility whenever `0 ≤ ε`. -/
theorem primalFeasible_subset_approxPrimalFeasible {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {b : Y} {ε : ℝ} (hε : 0 ≤ ε) :
    (ProperCone.psdCone n).primalFeasible A b ⊆ approxPrimalFeasible A b ε := by
  intro X hX
  rw [ProperCone.mem_primalFeasible_iff] at hX
  simp [hX.1, hX.2, hε]

/-- At `ε = 0`, `approxPrimalFeasible A b 0` equals `(ProperCone.psdCone n).primalFeasible A b`. -/
@[simp] theorem approxPrimalFeasible_zero (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) :
    approxPrimalFeasible A b 0 = (ProperCone.psdCone n).primalFeasible A b := by
  ext X
  simp [norm_le_zero_iff, sub_eq_zero]

/-- Monotonicity of `approxPrimalFeasible` in the tolerance `ε`. -/
theorem approxPrimalFeasible_mono {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    approxPrimalFeasible A b ε₁ ⊆ approxPrimalFeasible A b ε₂ :=
  fun _ hX ↦ ⟨hX.1, hX.2.trans hε⟩

/-- The approximate primal feasible set `approxPrimalFeasible A b ε` is closed. -/
theorem isClosed_approxPrimalFeasible (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (ε : ℝ) :
    IsClosed (approxPrimalFeasible A b ε) :=
  (ProperCone.psdCone n).isClosed.inter
    (isClosed_Iic.preimage (continuous_norm.comp (A.continuous.sub continuous_const)))

/-- The approximate primal feasible set `approxPrimalFeasible A b ε` is convex. -/
theorem convex_approxPrimalFeasible (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y) (ε : ℝ) :
    Convex ℝ (approxPrimalFeasible A b ε) := by
  rintro X ⟨hX_cone, hX_norm⟩ Z ⟨hZ_cone, hZ_norm⟩ u v hu hv huv
  refine ⟨(ProperCone.psdCone n).convex hX_cone hZ_cone hu hv huv, ?_⟩
  have hdiff : A (u • X + v • Z) - b = u • (A X - b) + v • (A Z - b) := by
    rw [map_add, map_smul, map_smul]
    calc u • A X + v • A Z - b
        = u • A X + v • A Z - (u + v) • b := by rw [huv, one_smul]
      _ = u • (A X - b) + v • (A Z - b) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hdiff]
  calc ‖u • (A X - b) + v • (A Z - b)‖
      ≤ ‖u • (A X - b)‖ + ‖v • (A Z - b)‖ := norm_add_le _ _
    _ = u * ‖A X - b‖ + v * ‖A Z - b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    _ ≤ u * ε + v * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hX_norm hu) (mul_le_mul_of_nonneg_left hZ_norm hv)
    _ = ε := by rw [← add_mul, huv, one_mul]

end ApproxFeasible

section ApproxFeasibleLowerBound

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Jiang–Sun–Toh lower bound**: for any KKT solution `(XStar, yStar, SStar)` and any
$\varepsilon$-approximate primal feasible matrix `X ∈ approxPrimalFeasible A b ε`,
`-‖yStar‖ * ε ≤ inner ℝ C (X - XStar)`. -/
theorem neg_norm_mul_le_inner_sub_of_approxPrimalFeasible
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {ε : ℝ}
    {C X XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    (hX : X ∈ approxPrimalFeasible A b ε) (hKKT : IsSdpKKT A b C XStar yStar SStar) :
    -‖yStar‖ * ε ≤ inner ℝ C (X - XStar) := by
  have hS_nonneg : 0 ≤ inner ℝ SStar X :=
    ProperCone.inner_nonneg_of_mem_psdCone hKKT.2.2.2.2 hX.1
  have hSXstar : inner ℝ SStar XStar = 0 := by
    rw [real_inner_comm]
    exact hKKT.2.2.1
  have hAdj : inner ℝ (A.adjoint yStar) (X - XStar) = inner ℝ yStar (A X - b) := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hKKT.1]
  have hCS : inner ℝ C (X - XStar) = inner ℝ yStar (A X - b) + inner ℝ SStar X := by
    rw [← hKKT.2.1, inner_add_left, hAdj, inner_sub_right SStar X XStar, hSXstar, sub_zero]
  have hcs : -(‖yStar‖ * ε) ≤ inner ℝ yStar (A X - b) := by
    have hle := abs_le.mp (abs_real_inner_le_norm yStar (A X - b))
    have hmul : ‖yStar‖ * ‖A X - b‖ ≤ ‖yStar‖ * ε :=
      mul_le_mul_of_nonneg_left hX.2 (norm_nonneg yStar)
    linarith [hle.1, hmul]
  rw [neg_mul]
  linarith

/-- Optimality-pair variant of the Jiang–Sun–Toh lower bound via `isSdpKKT_iff_optimal`. -/
theorem neg_norm_mul_le_inner_sub_of_approxPrimalFeasible_of_optimal
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {ε : ℝ}
    {C X XStar : Matrix.SymmFrobenius n} {yStar : Y}
    (hX : X ∈ approxPrimalFeasible A b ε)
    (hP : (ProperCone.psdCone n).IsPrimalOptimal A b C XStar)
    (hD : (ProperCone.psdCone n).IsDualOptimal A b C yStar)
    (hgap : (ProperCone.psdCone n).primalOptVal A b C =
      (ProperCone.psdCone n).dualOptVal A b C) :
    -‖yStar‖ * ε ≤ inner ℝ C (X - XStar) :=
  neg_norm_mul_le_inner_sub_of_approxPrimalFeasible hX
    (isSdpKKT_iff_optimal.mpr ⟨rfl, hP, hD, hgap⟩)

end ApproxFeasibleLowerBound

/-! ### Relative KKT residuals -/

section RelKKTRes

private lemma one_add_norm_pos {E : Type*} [NormedAddCommGroup E] (x : E) : 0 < 1 + ‖x‖ := by
  positivity

section PrimalRes

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Relative primal feasibility residual $\eta_p = \lVert \mathcal{A}(X) - b \rVert /
(1 + \lVert b \rVert)$. -/
noncomputable def sdpRelPrimalRes (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (X : Matrix.SymmFrobenius n) : ℝ :=
  ‖A X - b‖ / (1 + ‖b‖)

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpRelPrimalRes`. -/
lemma sdpRelPrimalRes_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (X : Matrix.SymmFrobenius n) :
    sdpRelPrimalRes A b X = ‖A X - b‖ / (1 + ‖b‖) := rfl

/-- Nonnegativity of `Papers.arxiv_2105_14033.sdpRelPrimalRes`. -/
theorem sdpRelPrimalRes_nonneg (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (X : Matrix.SymmFrobenius n) : 0 ≤ sdpRelPrimalRes A b X := by
  rw [sdpRelPrimalRes_def]
  positivity

/-- Guarded bound equivalence `sdpRelPrimalRes A b X ≤ t ↔ ‖A X - b‖ ≤ t * (1 + ‖b‖)`. -/
theorem sdpRelPrimalRes_le_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {X : Matrix.SymmFrobenius n} {t : ℝ} :
    sdpRelPrimalRes A b X ≤ t ↔ ‖A X - b‖ ≤ t * (1 + ‖b‖) := by
  rw [sdpRelPrimalRes_def, div_le_iff₀ (one_add_norm_pos b)]

/-- `sdpRelPrimalRes A b X` is bounded above by the absolute primal residual `‖A X - b‖`. -/
theorem sdpRelPrimalRes_le_norm_sub (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (X : Matrix.SymmFrobenius n) : sdpRelPrimalRes A b X ≤ ‖A X - b‖ := by
  rw [sdpRelPrimalRes_def]
  exact div_le_self (norm_nonneg _) (by linarith [norm_nonneg b])

/-- `sdpRelPrimalRes A b X = 0` if and only if `A X = b`. -/
@[simp] theorem sdpRelPrimalRes_eq_zero_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {X : Matrix.SymmFrobenius n} :
    sdpRelPrimalRes A b X = 0 ↔ A X = b := by
  rw [sdpRelPrimalRes_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    or_iff_left (one_add_norm_pos b).ne']

end PrimalRes

section GapRes

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Positive denominator `0 < 1 + |inner ℝ C X| + |inner ℝ b y|` for `sdpRelGapRes`. -/
theorem sdpRelGapRes_denom_pos (b : Y) (C X : Matrix.SymmFrobenius n) (y : Y) :
    0 < 1 + |inner ℝ C X| + |inner ℝ b y| := by positivity

/-- Relative duality-gap residual
$\eta_g = |\langle C, X \rangle - \langle b, y \rangle| /
(1 + |\langle C, X \rangle| + |\langle b, y \rangle|)$. -/
noncomputable def sdpRelGapRes (b : Y) (C X : Matrix.SymmFrobenius n) (y : Y) : ℝ :=
  |inner ℝ C X - inner ℝ b y| / (1 + |inner ℝ C X| + |inner ℝ b y|)

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpRelGapRes`. -/
lemma sdpRelGapRes_def (b : Y) (C X : Matrix.SymmFrobenius n) (y : Y) :
    sdpRelGapRes b C X y = |inner ℝ C X - inner ℝ b y| / (1 + |inner ℝ C X| + |inner ℝ b y|) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2105_14033.sdpRelGapRes`. -/
theorem sdpRelGapRes_nonneg (b : Y) (C X : Matrix.SymmFrobenius n) (y : Y) :
    0 ≤ sdpRelGapRes b C X y := by
  rw [sdpRelGapRes_def]
  positivity

/-- Guarded bound equivalence for `sdpRelGapRes`. -/
theorem sdpRelGapRes_le_iff {b : Y} {C X : Matrix.SymmFrobenius n} {y : Y} {t : ℝ} :
    sdpRelGapRes b C X y ≤ t ↔
      |inner ℝ C X - inner ℝ b y| ≤ t * (1 + |inner ℝ C X| + |inner ℝ b y|) := by
  rw [sdpRelGapRes_def, div_le_iff₀ (sdpRelGapRes_denom_pos b C X y)]

/-- `sdpRelGapRes b C X y` is bounded above by the absolute duality gap
`|inner ℝ C X - inner ℝ b y|`. -/
theorem sdpRelGapRes_le_abs_sub (b : Y) (C X : Matrix.SymmFrobenius n) (y : Y) :
    sdpRelGapRes b C X y ≤ |inner ℝ C X - inner ℝ b y| := by
  rw [sdpRelGapRes_def]
  exact div_le_self (abs_nonneg _)
    (by linarith [abs_nonneg (inner ℝ C X), abs_nonneg (inner ℝ b y)])

/-- `sdpRelGapRes b C X y` is strictly less than `1`. -/
theorem sdpRelGapRes_lt_one (b : Y) (C X : Matrix.SymmFrobenius n) (y : Y) :
    sdpRelGapRes b C X y < 1 := by
  rw [sdpRelGapRes_def, div_lt_one (sdpRelGapRes_denom_pos b C X y)]
  linarith [abs_sub (inner ℝ C X) (inner ℝ b y)]

/-- `sdpRelGapRes b C X y = 0` if and only if `inner ℝ C X = inner ℝ b y`. -/
@[simp] theorem sdpRelGapRes_eq_zero_iff {b : Y} {C X : Matrix.SymmFrobenius n} {y : Y} :
    sdpRelGapRes b C X y = 0 ↔ inner ℝ C X = inner ℝ b y := by
  rw [sdpRelGapRes_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero,
    or_iff_left (sdpRelGapRes_denom_pos b C X y).ne']

end GapRes

section DualAndCombinedRes

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Positive denominator `0 < 1 + ‖C‖` for `sdpRelDualRes`. -/
theorem sdpRelDualRes_denom_pos (C : Matrix.SymmFrobenius n) : 0 < 1 + ‖C‖ := by positivity

/-- Relative dual feasibility residual $\eta_d = \lVert \mathcal{A}^* y + S - C \rVert /
(1 + \lVert C \rVert)$. -/
noncomputable def sdpRelDualRes (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) : ℝ :=
  ‖A.adjoint y + S - C‖ / (1 + ‖C‖)

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpRelDualRes`. -/
lemma sdpRelDualRes_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (C : Matrix.SymmFrobenius n)
    (y : Y) (S : Matrix.SymmFrobenius n) :
    sdpRelDualRes A C y S = ‖A.adjoint y + S - C‖ / (1 + ‖C‖) := rfl

/-- Nonnegativity of `Papers.arxiv_2105_14033.sdpRelDualRes`. -/
theorem sdpRelDualRes_nonneg (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) :
    0 ≤ sdpRelDualRes A C y S := by
  rw [sdpRelDualRes_def]
  positivity

/-- Guarded bound equivalence
`sdpRelDualRes A C y S ≤ t ↔ ‖A.adjoint y + S - C‖ ≤ t * (1 + ‖C‖)`. -/
theorem sdpRelDualRes_le_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {C : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n} {t : ℝ} :
    sdpRelDualRes A C y S ≤ t ↔ ‖A.adjoint y + S - C‖ ≤ t * (1 + ‖C‖) := by
  rw [sdpRelDualRes_def, div_le_iff₀ (sdpRelDualRes_denom_pos C)]

/-- `sdpRelDualRes A C y S` is bounded above by `‖A.adjoint y + S - C‖`. -/
theorem sdpRelDualRes_le_norm_sub (A : Matrix.SymmFrobenius n →L[ℝ] Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) :
    sdpRelDualRes A C y S ≤ ‖A.adjoint y + S - C‖ := by
  rw [sdpRelDualRes_def]
  exact div_le_self (norm_nonneg _) (by linarith [norm_nonneg C])

/-- `sdpRelDualRes A C y S = 0` if and only if `A.adjoint y + S = C`. -/
@[simp] theorem sdpRelDualRes_eq_zero_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {C : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n} :
    sdpRelDualRes A C y S = 0 ↔ A.adjoint y + S = C := by
  rw [sdpRelDualRes_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    or_iff_left (sdpRelDualRes_denom_pos C).ne']

/-- Combined relative KKT residual $\max\{\eta_p, \eta_d, \eta_g\}$. -/
noncomputable def sdpRelKKTRes (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C X : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) : ℝ :=
  max (sdpRelPrimalRes A b X) (max (sdpRelDualRes A C y S) (sdpRelGapRes b C X y))

/-- Definitional formula for `Papers.arxiv_2105_14033.sdpRelKKTRes`. -/
lemma sdpRelKKTRes_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C X : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) :
    sdpRelKKTRes A b C X y S =
      max (sdpRelPrimalRes A b X) (max (sdpRelDualRes A C y S) (sdpRelGapRes b C X y)) := rfl

/-- Nonnegativity of `Papers.arxiv_2105_14033.sdpRelKKTRes`. -/
theorem sdpRelKKTRes_nonneg (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C X : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) :
    0 ≤ sdpRelKKTRes A b C X y S := by
  rw [sdpRelKKTRes_def]
  exact le_max_of_le_left (sdpRelPrimalRes_nonneg A b X)

/-- Tolerance characterization `sdpRelKKTRes A b C X y S ≤ tol`. -/
theorem sdpRelKKTRes_le_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n} {tol : ℝ} :
    sdpRelKKTRes A b C X y S ≤ tol ↔
      sdpRelPrimalRes A b X ≤ tol ∧
        sdpRelDualRes A C y S ≤ tol ∧
        sdpRelGapRes b C X y ≤ tol := by
  rw [sdpRelKKTRes_def, max_le_iff, max_le_iff]

/-- Vanishing of `sdpRelKKTRes A b C X y S` is equivalent to `A X = b`, `A.adjoint y + S = C`,
and `inner ℝ C X = inner ℝ b y`. -/
@[simp] theorem sdpRelKKTRes_eq_zero_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n} :
    sdpRelKKTRes A b C X y S = 0 ↔
      A X = b ∧ A.adjoint y + S = C ∧ inner ℝ C X = inner ℝ b y := by
  refine ⟨fun h ↦ ?_, fun ⟨hP, hD, hG⟩ ↦ ?_⟩
  · have hle : sdpRelKKTRes A b C X y S ≤ 0 := h.le
    rw [sdpRelKKTRes_le_iff] at hle
    exact ⟨sdpRelPrimalRes_eq_zero_iff.mp (le_antisymm hle.1 (sdpRelPrimalRes_nonneg A b X)),
      sdpRelDualRes_eq_zero_iff.mp (le_antisymm hle.2.1 (sdpRelDualRes_nonneg A C y S)),
      sdpRelGapRes_eq_zero_iff.mp (le_antisymm hle.2.2 (sdpRelGapRes_nonneg b C X y))⟩
  · rw [sdpRelKKTRes_def, sdpRelPrimalRes_eq_zero_iff.mpr hP,
      sdpRelDualRes_eq_zero_iff.mpr hD, sdpRelGapRes_eq_zero_iff.mpr hG, max_self, max_self]

/-- On `ProperCone.psdCone n ×ˢ Set.univ ×ˢ ProperCone.psdCone n`, `sdpRelKKTRes A b C X y S = 0`
holds if and only if `(X, y, S)` satisfies `IsSdpKKT A b C X y S`. -/
theorem sdpRelKKTRes_eq_zero_iff_isSdpKKT {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) (hS : S ∈ ProperCone.psdCone n) :
    sdpRelKKTRes A b C X y S = 0 ↔ IsSdpKKT A b C X y S := by
  rw [sdpRelKKTRes_eq_zero_iff, isSdpKKT_iff]
  refine ⟨fun ⟨hAX, hAdj, hGap⟩ ↦ ?_, fun ⟨hAX, hAdj, hCompl, _, _⟩ ↦ ?_⟩
  · have hfeas : X ∈ (ProperCone.psdCone n).primalFeasible A b :=
      ProperCone.mem_primalFeasible_iff.mpr ⟨hX, hAX⟩
    have hsub := ProperCone.sub_inner_eq_inner_dualSlack hfeas (c := C) (y := y)
    rw [← eq_sub_of_add_eq' hAdj, hGap, sub_self] at hsub
    exact ⟨hAX, hAdj, hsub.symm, hX, hS⟩
  · have hfeas : X ∈ (ProperCone.psdCone n).primalFeasible A b :=
      ProperCone.mem_primalFeasible_iff.mpr ⟨hX, hAX⟩
    have hsub := ProperCone.sub_inner_eq_inner_dualSlack hfeas (c := C) (y := y)
    rw [← eq_sub_of_add_eq' hAdj, hCompl] at hsub
    exact ⟨hAX, hAdj, sub_eq_zero.mp hsub⟩

end DualAndCombinedRes

end RelKKTRes

/-! ### Nontrivial `Fin 2` witnesses -/

section FinTwoWitnesses

/-- Single-constraint `Fin 2` trace constraint family `A 0 = E₀₀ + E₁₁`. -/
noncomputable def finTwoTraceFamily : Fin 1 → Matrix.SymmFrobenius (Fin 2) :=
  fun _ ↦ Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1

/-- Definitional formula for `Papers.arxiv_2105_14033.finTwoTraceFamily`. -/
lemma finTwoTraceFamily_def :
    finTwoTraceFamily = fun _ : Fin 1 ↦
      Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1 := rfl

/-- Evaluation formula for `Papers.arxiv_2105_14033.finTwoTraceFamily`. -/
@[simp, grind =] lemma finTwoTraceFamily_apply (i : Fin 1) :
    finTwoTraceFamily i =
      Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1 := rfl

/-- Diagonal `Fin 2` SDP cost matrix `C = E₀₀ + 2 E₁₁`. -/
noncomputable def finTwoDiagCost : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.symmSingle 0 0 + (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1

/-- Definitional formula for `Papers.arxiv_2105_14033.finTwoDiagCost`. -/
lemma finTwoDiagCost_def :
    finTwoDiagCost =
      Matrix.SymmFrobenius.symmSingle 0 0 + (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1 := rfl

/-- Pairing `finTwoDiagCost` on the left with `X` extracts `X 0 0 + 2 * X 1 1`. -/
@[simp, grind =] lemma inner_finTwoDiagCost_left (X : Matrix.SymmFrobenius (Fin 2)) :
    inner ℝ finTwoDiagCost X = X.toMatrix 0 0 + 2 * X.toMatrix 1 1 := by
  rw [finTwoDiagCost_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.inner_symmSingle_self_left]

/-- Pairing `finTwoDiagCost` on the right with `X` extracts `X 0 0 + 2 * X 1 1`. -/
@[simp, grind =] lemma inner_finTwoDiagCost_right (X : Matrix.SymmFrobenius (Fin 2)) :
    inner ℝ X finTwoDiagCost = X.toMatrix 0 0 + 2 * X.toMatrix 1 1 := by
  rw [real_inner_comm, inner_finTwoDiagCost_left]

private lemma posDef_smul_eye_finTwo {c : ℝ} (hc : 0 < c) :
    (c • (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 +
      Matrix.SymmFrobenius.symmSingle 1 1)).toMatrix.PosDef := by
  let M : Matrix.SymmFrobenius (Fin 2) :=
    c • (Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos M.isHermitian_toMatrix fun x hx ↦ ?_
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h0
    apply hx
    ext i
    fin_cases i <;> simp [h0]
  have hval : star x ⬝ᵥ M.toMatrix.mulVec x = c * (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [M, map_smul, map_add, Matrix.SymmFrobenius.toMatrix_symmSingle_self, star_trivial,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, smul_eq_mul]
    norm_num
    ring
  rw [hval]
  rcases hx01 with h0 | h1
  · exact mul_pos hc (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
  · exact mul_pos hc (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))

/-- Active `Fin 2` trace-constrained SDP witness satisfying surjectivity of `sdpConstraintOp`,
primal Slater, dual Slater, exact KKT optimality at `(E₀₀, !₂[1], E₁₁)`, and zero relative KKT
residual. -/
theorem finTwo_sdp_kkt_and_slater_witness :
    Function.Surjective (sdpConstraintOp finTwoTraceFamily) ∧
      (ProperCone.psdCone (Fin 2)).HasPrimalSlater
        (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∧
      (ProperCone.psdCone (Fin 2)).HasDualSlater
        (sdpConstraintOp finTwoTraceFamily) finTwoDiagCost ∧
      IsSdpKKT (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
        finTwoDiagCost (Matrix.SymmFrobenius.symmSingle 0 0)
        (!₂[1] : EuclideanSpace ℝ (Fin 1)) (Matrix.SymmFrobenius.symmSingle 1 1) ∧
      sdpRelKKTRes (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
        finTwoDiagCost (Matrix.SymmFrobenius.symmSingle 0 0)
        (!₂[1] : EuclideanSpace ℝ (Fin 1)) (Matrix.SymmFrobenius.symmSingle 1 1) = 0 := by
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have hsurj : Function.Surjective (sdpConstraintOp finTwoTraceFamily) := by
    rw [surjective_sdpConstraintOp_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h00 : (∑ j : Fin 1, g j • finTwoTraceFamily j).toMatrix 0 0 = 0 := by
      rw [hg, map_zero]
      rfl
    simpa [Fin.sum_univ_one, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using h00
  have hP : (ProperCone.psdCone (Fin 2)).HasPrimalSlater (sdpConstraintOp finTwoTraceFamily) b := by
    rw [hasPrimalSlater_psdCone_iff]
    refine ⟨(1 / 2 : ℝ) • (E₀ + E₁), posDef_smul_eye_finTwo (by norm_num), ?_⟩
    ext i
    fin_cases i
    simp only [sdpConstraintOp_ofLp_apply, finTwoTraceFamily_apply, E₀, E₁, b,
      inner_add_left, inner_smul_right, inner_add_right,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
  have hD : (ProperCone.psdCone (Fin 2)).HasDualSlater
      (sdpConstraintOp finTwoTraceFamily) finTwoDiagCost := by
    rw [hasDualSlater_psdCone_iff]
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, finTwoDiagCost_def]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos finTwoDiagCost.isHermitian_toMatrix fun x hx ↦ ?_
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0
      apply hx
      ext i
      fin_cases i <;> simp [h0]
    have hval : star x ⬝ᵥ (E₀ + (2 : ℝ) • E₁).toMatrix.mulVec x =
        x 0 ^ 2 + 2 * x 1 ^ 2 := by
      simp only [E₀, E₁, map_add, map_smul, Matrix.SymmFrobenius.toMatrix_symmSingle_self,
        star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      norm_num
      ring
    rw [hval]
    rcases hx01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos zero_lt_two (sq_pos_of_ne_zero h1))
  have hKKT : IsSdpKKT (sdpConstraintOp finTwoTraceFamily) b finTwoDiagCost E₀ b E₁ := by
    rw [isSdpKKT_iff]
    refine ⟨?_, ?_, ?_, ProperCone.symmSingle_self_mem_psdCone 0,
      ProperCone.symmSingle_self_mem_psdCone 1⟩
    · ext i
      fin_cases i
      simp only [sdpConstraintOp_ofLp_apply, finTwoTraceFamily_apply, E₀, b,
        inner_add_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      norm_num
    · rw [adjoint_sdpConstraintOp, Fin.sum_univ_one, finTwoTraceFamily_apply,
        finTwoDiagCost_def]
      change (b.ofLp 0) • (E₀ + E₁) + E₁ = E₀ + (2 : ℝ) • E₁
      have hb0 : b.ofLp 0 = 1 := rfl
      rw [hb0, one_smul]
      module
    · simp only [E₀, E₁, Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      norm_num
  have hres : sdpRelKKTRes (sdpConstraintOp finTwoTraceFamily) b finTwoDiagCost E₀ b E₁ = 0 :=
    (sdpRelKKTRes_eq_zero_iff_isSdpKKT (ProperCone.symmSingle_self_mem_psdCone 0)
      (ProperCone.symmSingle_self_mem_psdCone 1)).mpr hKKT
  exact ⟨hsurj, hP, hD, hKKT, hres⟩

/-- Negative witness on the `Fin 2` trace-constrained SDP: the strictly primal-feasible midpoint
`XNeg = (1/2) • (E₀₀ + E₁₁)` fails `IsSdpKKT` for every `(y, S)` and has strictly positive
`sdpRelKKTRes` at `(XNeg, !₂[1], E₁₁)`. -/
theorem finTwo_sdp_not_isSdpKKT_witness :
    let XNeg : Matrix.SymmFrobenius (Fin 2) :=
      (1 / 2 : ℝ) • (Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1)
    let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let SStar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    XNeg ∈ ProperCone.psdCone (Fin 2) ∧
      SStar ∈ ProperCone.psdCone (Fin 2) ∧
      sdpConstraintOp finTwoTraceFamily XNeg = b ∧
      ¬ IsSdpKKT (sdpConstraintOp finTwoTraceFamily) b finTwoDiagCost XNeg b SStar ∧
      0 < sdpRelKKTRes (sdpConstraintOp finTwoTraceFamily) b finTwoDiagCost XNeg b SStar ∧
      (∀ y : EuclideanSpace ℝ (Fin 1), ∀ S : Matrix.SymmFrobenius (Fin 2),
        ¬ IsSdpKKT (sdpConstraintOp finTwoTraceFamily) b finTwoDiagCost XNeg y S) := by
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let XNeg : Matrix.SymmFrobenius (Fin 2) := (1 / 2 : ℝ) • (E₀ + E₁)
  let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have hXNeg_psd : XNeg ∈ ProperCone.psdCone (Fin 2) :=
    ProperCone.mem_psdCone_iff.mpr (posDef_smul_eye_finTwo (by norm_num)).posSemidef
  have hS_psd : E₁ ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 1
  have hAX : sdpConstraintOp finTwoTraceFamily XNeg = b := by
    ext i
    fin_cases i
    simp only [sdpConstraintOp_ofLp_apply, finTwoTraceFamily_apply, XNeg, E₀, E₁, b,
      inner_add_left, inner_smul_right, inner_add_right,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
  have hnotKKT : ¬ IsSdpKKT (sdpConstraintOp finTwoTraceFamily) b finTwoDiagCost XNeg b E₁ := by
    intro hkkt
    have hcompl := hkkt.2.2.1
    simp only [XNeg, E₀, E₁, inner_smul_left, inner_add_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at hcompl
    norm_num at hcompl
  have hposRes :
      0 < sdpRelKKTRes (sdpConstraintOp finTwoTraceFamily) b finTwoDiagCost XNeg b E₁ := by
    refine lt_of_le_of_ne (sdpRelKKTRes_nonneg _ _ _ _ _ _) ?_
    intro h0
    exact hnotKKT ((sdpRelKKTRes_eq_zero_iff_isSdpKKT hXNeg_psd hS_psd).mp h0.symm)
  have hnotAny : ∀ y : EuclideanSpace ℝ (Fin 1), ∀ S : Matrix.SymmFrobenius (Fin 2),
      ¬ IsSdpKKT (sdpConstraintOp finTwoTraceFamily) b finTwoDiagCost XNeg y S := by
    intro y S hkkt
    have hle := hkkt.isPrimalOptimal.2 E₀
      finTwo_sdp_kkt_and_slater_witness.2.2.2.1.primalFeasible
    simp only [XNeg, E₀, E₁, inner_finTwoDiagCost_left, map_smul, map_add,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at hle
    norm_num at hle
  exact ⟨hXNeg_psd, hS_psd, hAX, hnotKKT, hposRes, hnotAny⟩

end FinTwoWitnesses

end Papers.arxiv_2105_14033
