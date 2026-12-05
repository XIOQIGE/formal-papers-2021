module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Mirzapour, Andrzej Cegielski, Tommy
   Elfving, "Convergence and Semi-convergence of a class of constrained block iterative
   methods", arXiv:2111.00344, https://arxiv.org/abs/2111.00344. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00344.BlockSFPConvergence
public import Papers.arxiv_2111_00344.CuttersAndAveraging
public import Papers.arxiv_2111_00344.Defs

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Opial
import PaperLib.Optimization.QuasiFejer.MetricSubregularity
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import PaperLib.Optimization.VariationalAnalysis.ProjectionComplement
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# P-SIRT and P-BIM Fixed Points, Convergence, and Polyhedral Linear Rate

Formalization under standard Lean axioms of Section 1.2–1.3 and Section 2.2 (Theorem 1, Remark,
fixed-point characterizations, and Theorem 2) of `arXiv:2111.00344` ("Convergence and
Semi-convergence of a Class of Constrained Block Iterative Methods", Mahdi Mirzapour, Andrzej
Cegielski, Tommy Elfving):

- Operator bridges identifying `psirtOp` with `P_C ∘ krasnoselskiiAvg lam (linLandweberOp ...)`
  (and with `Metric.nearestPointProj C` when `A = 0`) and `constrainedLSOptSet` with
  `TauCeti.polyhedralLeastSquaresOptSet`.
- Exact fixed-point characterizations (`fixP` at `Final-black.tex:263` and block identities at
  `Final-black.tex:420-438`), valid even when `A x = b` is inconsistent or `A = 0`.
- Theorem 1 (`Theorem:1`, `Final-black.tex:270-284`): convergence of `psirtSeq` under
  `lam k ∈ [ε, 2 - ε]` and `(ε, 2 - ε)` for arbitrary starting point `x₀`.
- Remark (`Final-black.tex:292-298`): unique fixed point when `A` is injective, nonempty fixed
  point set when `C` is compact, Moore–Penrose characterization `(M^{1/2} A)^+ (M^{1/2} b)` on
  `range Aᵀ` (specializing to `A^+ b` when `M = 1` or `b ∈ range A`), and a concrete witness
  separating the weighted fixed point from `A^+ b`.
- Theorem 2 (`main:thm`, `Final-black.tex:443-449`): norm convergence of `pbimSeq` (even for
  inconsistent blocks or `A t = 0`), specialization to `blockSFPSeq` in the consistent case, and
  geometric linear convergence when each `C t` is a convex polyhedron.

## Source correspondence

- `Final-black.tex:263`: `psirtOp_eq_nearestPointProj_comp_landweber`, `psirtOp_zero`,
  `fixedPoints_psirtOp_eq_constrainedLSOptSet`.
- `Final-black.tex:270-284` (Theorem `Theorem:1`): `psirtSeq_tendsto`,
  `psirtSeq_tendsto_of_mem_Ioo`.
- `Final-black.tex:292-298` (Remark): `existsUnique_fixedPoint_psirtOp_of_injective`,
  `nonempty_fixedPoints_psirtOp_of_isCompact`, `unique_fixedPoint_psirtOp_of_eq_range_transpose`,
  `unique_fixedPoint_psirtOp_eq_moorePenrose_of_one`,
  `unique_fixedPoint_psirtOp_eq_moorePenrose_of_consistent`,
  `exists_unique_fixedPoint_psirtOp_ne_moorePenrose`.
- `Final-black.tex:420-438`: `fixedPoints_pbimStep_eq`,
  `iInter_fixedPoints_pbimStep_eq_iInter_constrainedLSOptSet`,
  `iInter_fixedPoints_pbimStep_eq_iInter_blocks`.
- `Final-black.tex:443-449, 793-795` (Theorem `main:thm`): `pbimSeq_eq_blockSFPSeq`,
  `pbimSeq_tendsto_of_consistent`, `pbimSeq_tendsto`, `pbimSeq_linear_convergence`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2111_00344

open MonotoneOperator

/-! ### Matrix Square-Root Helpers and Operator Bridges -/

section OperatorBridges

private lemma cfcSqrt_transpose_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq]

private lemma cfcSqrt_det_ne_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).det ≠ 0 := by
  intro hd
  have hpos := hM.det_pos
  rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, Matrix.det_mul, hd, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For positive-definite `M` and nonzero `A`, the preconditioned matrix `CFC.sqrt M * A` is
nonzero. -/
theorem cfcSqrt_mul_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : CFC.sqrt M * A ≠ 0 := by
  intro h0
  apply hA
  calc
    A = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * A := by
      rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero hM).isUnit, Matrix.one_mul]
    _ = (CFC.sqrt M)⁻¹ * (CFC.sqrt M * A) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [h0, Matrix.mul_zero]

private lemma hatMatrix_injective {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hinj : Function.Injective A.toEuclideanLin) :
    Function.Injective (CFC.sqrt M * A).toEuclideanLin := by
  intro x y hxy
  apply hinj
  have hmul (z : EuclideanSpace ℝ (Fin n)) :
      (CFC.sqrt M * A).toEuclideanLin z =
        (CFC.sqrt M).toEuclideanLin (A.toEuclideanLin z) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hmul, hmul, ← sub_eq_zero, ← map_sub] at hxy
  have hv : CFC.sqrt M *ᵥ (A.toEuclideanLin x - A.toEuclideanLin y).ofLp = 0 :=
    congrArg WithLp.ofLp hxy
  refine sub_eq_zero.mp (WithLp.ofLp_injective 2 ?_)
  calc
    (A.toEuclideanLin x - A.toEuclideanLin y).ofLp
        = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) *ᵥ
            (A.toEuclideanLin x - A.toEuclideanLin y).ofLp := by
          rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero hM).isUnit, Matrix.one_mulVec]
    _ = (CFC.sqrt M)⁻¹ *ᵥ
          (CFC.sqrt M *ᵥ (A.toEuclideanLin x - A.toEuclideanLin y).ofLp) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

private lemma adjoint_toContinuousLinearMap_toEuclideanLin {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (B.toEuclideanLin.toContinuousLinearMap).adjoint y = Bᵀ.toEuclideanLin y := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap']
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_cfcSqrt_mul {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (CFC.sqrt M * A).toEuclideanLin x = (CFC.sqrt M).toEuclideanLin (A.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Identification of `constrainedLSOptSet C M A b` with `TauCeti.polyhedralLeastSquaresOptSet`
for the preconditioned pair `(CFC.sqrt M * A, (CFC.sqrt M).toEuclideanLin b)`. -/
theorem constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet {m n : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n))) (M : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    constrainedLSOptSet C M A b =
      TauCeti.polyhedralLeastSquaresOptSet
        (CFC.sqrt M * A).toEuclideanLin.toContinuousLinearMap
        ((CFC.sqrt M).toEuclideanLin b) C := by
  ext x
  simp only [mem_constrainedLSOptSet_iff, TauCeti.mem_polyhedralLeastSquaresOptSet_iff,
    weightedLeastSquaresObj_def, LinearMap.coe_toContinuousLinearMap']
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hid (z : EuclideanSpace ℝ (Fin n)) :
      (CFC.sqrt M).toEuclideanLin (b - A.toEuclideanLin z) =
        -((CFC.sqrt M * A).toEuclideanLin z - (CFC.sqrt M).toEuclideanLin b) := by
    rw [map_sub, toEuclideanLin_cfcSqrt_mul]
    abel
  rw [hid x, hid y, norm_neg, norm_neg]

/-- Operator bridge expressing `psirtOp` as `P_C` composed with the `λ`-relaxation of
`linLandweberOp` for the preconditioned operator `M^{1/2} A` and vector `M^{1/2} b`. -/
theorem psirtOp_eq_nearestPointProj_comp_landweber {m n : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n))) (M : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    psirtOp C M A b lam =
      Metric.nearestPointProj C ∘
        krasnoselskiiAvg lam
          (linLandweberOp (CFC.sqrt M * A).toEuclideanLin.toContinuousLinearMap
            ((CFC.sqrt M).toEuclideanLin b)) := by
  ext x
  set aHat : Matrix (Fin m) (Fin n) ℝ := CFC.sqrt M * A
  set aHatCLM := aHat.toEuclideanLin.toContinuousLinearMap
  set bHat : EuclideanSpace ℝ (Fin m) := (CFC.sqrt M).toEuclideanLin b
  rw [psirtOp_apply, Function.comp_apply, krasnoselskiiAvg_apply, linLandweberOp_apply]
  have hnorm : ‖aHatCLM‖ = Matrix.spectralNorm aHat := (Matrix.spectralNorm_def aHat).symm
  have hadj : aHatCLM.adjoint (bHat - aHatCLM x) =
      aHatᵀ.toEuclideanLin (bHat - aHat.toEuclideanLin x) :=
    adjoint_toContinuousLinearMap_toEuclideanLin aHat (bHat - aHat.toEuclideanLin x)
  have hvec : (1 - lam) • x +
      lam • (x + (‖aHatCLM‖ ^ 2)⁻¹ • aHatCLM.adjoint (bHat - aHatCLM x)) =
      x + (lam / Matrix.spectralNorm aHat ^ 2) •
        aHatᵀ.toEuclideanLin (bHat - aHat.toEuclideanLin x) := by
    rw [hnorm, hadj, smul_add, smul_smul, div_eq_mul_inv]
    module
  rw [hvec]

/-- When `A = 0`, `psirtOp C M 0 b lam` reduces to `Metric.nearestPointProj C`. -/
@[simp]
theorem psirtOp_zero {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    psirtOp C M 0 b lam = Metric.nearestPointProj C := by
  ext x
  simp [psirtOp_apply]

private lemma isAveraged_psirtOp {m n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    IsAveraged (2 / (4 - lam)) (psirtOp C M A b lam) := by
  rw [psirtOp_eq_nearestPointProj_comp_landweber]
  exact IsFirmlyNonexpansive.isAveraged_comp_krasnoselskiiAvg
    (Metric.isFirmlyNonexpansive_nearestPointProj hC_ne hC_closed hC_conv)
    (isFirmlyNonexpansive_linLandweberOp _ _) hlam0 hlam2

private lemma isStronglyQuasiNonexpansive_psirtOp {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {ε lam : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc ε (2 - ε)) :
    IsStronglyQuasiNonexpansive (ε / 2) (psirtOp C M A b lam) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le hε.1 hlam.1
  have hlam2 : lam < 2 := lt_of_le_of_lt hlam.2 (by linarith [hε.1])
  have havg := isAveraged_psirtOp hC_ne hC_closed hC_conv M A b hlam0 hlam2
  refine havg.isStronglyQuasiNonexpansive.mono ?_
  have h4 : 0 < 4 - lam := by linarith
  have hid : (1 - 2 / (4 - lam)) / (2 / (4 - lam)) = (2 - lam) / 2 := by
    field_simp [h4.ne']
    ring
  rw [hid]
  linarith [hlam.2]

private lemma mem_constrainedLSOptSet_iff_inner_le_zero {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_conv : Convex ℝ C)
    {M : Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constrainedLSOptSet C M A b ↔
      x ∈ C ∧ ∀ y ∈ C,
        ⟪(CFC.sqrt M).toEuclideanLin b - (CFC.sqrt M * A).toEuclideanLin x,
          (CFC.sqrt M * A).toEuclideanLin (y - x)⟫_ℝ ≤ 0 := by
  set aHatCLM := (CFC.sqrt M * A).toEuclideanLin.toContinuousLinearMap
  set bHat : EuclideanSpace ℝ (Fin m) := (CFC.sqrt M).toEuclideanLin b
  rw [constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet]
  refine and_congr_right fun hxC ↦ ⟨fun hmin y hyC ↦ ?_, fun hle y hyC ↦ ?_⟩
  · have hvi := TauCeti.inner_leastSquaresGrad_nonneg_of_mem_optSet hC_conv ⟨hxC, hmin⟩ hyC
    rw [TauCeti.inner_leastSquaresGrad] at hvi
    have hneg : bHat - (CFC.sqrt M * A).toEuclideanLin x = -(aHatCLM x - bHat) := by
      change bHat - aHatCLM x = -(aHatCLM x - bHat)
      abel
    rw [hneg, inner_neg_left, neg_nonpos]
    exact hvi
  · have hsplit : aHatCLM y - bHat = (aHatCLM x - bHat) + aHatCLM (y - x) := by
      rw [map_sub]
      abel
    have hge : 0 ≤ ⟪aHatCLM x - bHat, aHatCLM (y - x)⟫_ℝ := by
      have hneg := hle y hyC
      have hid : bHat - (CFC.sqrt M * A).toEuclideanLin x = -(aHatCLM x - bHat) := by
        change bHat - aHatCLM x = -(aHatCLM x - bHat)
        abel
      rw [hid, inner_neg_left, neg_nonpos] at hneg
      exact hneg
    rw [hsplit, norm_add_sq_real]
    linarith [sq_nonneg ‖aHatCLM (y - x)‖]

/-- **Fixed-point characterization (`fixP`, `Final-black.tex:263`)**: for nonempty closed convex
`C`, positive-definite `M`, and `lam > 0`, the fixed points of `psirtOp C M A b lam` coincide with
the `M`-weighted constrained least-squares minimizers `constrainedLSOptSet C M A b` (including
when `A = 0`). -/
theorem fixedPoints_psirtOp_eq_constrainedLSOptSet {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : 0 < lam) :
    Function.fixedPoints (psirtOp C M A b lam) = constrainedLSOptSet C M A b := by
  by_cases hA : A = 0
  · subst hA
    rw [psirtOp_zero, fixedPoints_nearestPointProj hC_ne hC_closed hC_conv]
    ext x
    simp only [mem_constrainedLSOptSet_iff, weightedLeastSquaresObj_def, map_zero]
    exact ⟨fun hx ↦ ⟨hx, fun _ _ ↦ le_rfl⟩, fun hx ↦ hx.1⟩
  · set aHat : Matrix (Fin m) (Fin n) ℝ := CFC.sqrt M * A
    set bHat : EuclideanSpace ℝ (Fin m) := (CFC.sqrt M).toEuclideanLin b
    have haHat_ne : aHat ≠ 0 := cfcSqrt_mul_ne_zero hM hA
    have hspec_pos : 0 < Matrix.spectralNorm aHat :=
      lt_of_le_of_ne (Matrix.spectralNorm_nonneg aHat)
        (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff aHat).mp haHat_ne))
    have hstep_pos : 0 < lam / Matrix.spectralNorm aHat ^ 2 :=
      div_pos hlam (pow_pos hspec_pos 2)
    ext x
    rw [Function.mem_fixedPoints_iff]
    rw [psirtOp_apply, eq_comm,
      Optimization.eq_nearestPointProj_iff_inner_le_zero hC_ne hC_closed hC_conv,
      mem_constrainedLSOptSet_iff_inner_le_zero hC_conv]
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    rw [add_sub_cancel_left, real_inner_smul_left]
    have hadj :
        ⟪aHatᵀ.toEuclideanLin (bHat - aHat.toEuclideanLin x), y - x⟫_ℝ =
          ⟪bHat - aHat.toEuclideanLin x, aHat.toEuclideanLin (y - x)⟫_ℝ := by
      rw [← adjoint_toContinuousLinearMap_toEuclideanLin aHat (bHat - aHat.toEuclideanLin x),
        ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap']
    dsimp only [aHat, bHat] at hadj hstep_pos ⊢
    rw [hadj]
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hstep_pos,
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos hstep_pos.le h⟩

/-- **Block fixed-point characterization (`Final-black.tex:420`)**: for `lam k > 0`, the fixed
points of `pbimStep C M A b lam k` equal `constrainedLSOptSet` of block `cyclicControl p k`. -/
theorem fixedPoints_pbimStep_eq {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {C : Fin p → Set (EuclideanSpace ℝ (Fin n))} (hC_ne : ∀ t, (C t).Nonempty)
    (hC_closed : ∀ t, IsClosed (C t)) (hC_conv : ∀ t, Convex ℝ (C t))
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ} (hM : ∀ t, (M t).PosDef)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) (lam : ℕ → ℝ) {k : ℕ}
    (hlam : 0 < lam k) :
    Function.fixedPoints (pbimStep C M A b lam k) =
      constrainedLSOptSet (C (cyclicControl p k)) (M (cyclicControl p k))
        (A (cyclicControl p k)) (b (cyclicControl p k)) := by
  rw [pbimStep_def]
  exact fixedPoints_psirtOp_eq_constrainedLSOptSet (hC_ne _) (hC_closed _) (hC_conv _)
    (hM _) _ _ hlam

/-- Common fixed points of all P-BIM step operators equal the common constrained least-squares
minimizers across all `p` blocks (`Final-black.tex:420-438`). -/
theorem iInter_fixedPoints_pbimStep_eq_iInter_constrainedLSOptSet {p n : ℕ} [NeZero p]
    {m : Fin p → ℕ} {C : Fin p → Set (EuclideanSpace ℝ (Fin n))} (hC_ne : ∀ t, (C t).Nonempty)
    (hC_closed : ∀ t, IsClosed (C t)) (hC_conv : ∀ t, Convex ℝ (C t))
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ} (hM : ∀ t, (M t).PosDef)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) :
    (⋂ k : ℕ, Function.fixedPoints (pbimStep C M A b lam k)) =
      ⋂ t : Fin p, constrainedLSOptSet (C t) (M t) (A t) (b t) := by
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro hx t
    have hkt := hx t.val
    rw [fixedPoints_pbimStep_eq hC_ne hC_closed hC_conv hM A b lam (hlam t.val)] at hkt
    have hcyc : cyclicControl p t.val = t := Fin.ext (by
      rw [cyclicControl_val, Nat.mod_eq_of_lt t.isLt])
    exact hcyc ▸ hkt
  · intro hx k
    rw [fixedPoints_pbimStep_eq hC_ne hC_closed hC_conv hM A b lam (hlam k)]
    exact hx (cyclicControl p k)

/-- Common fixed points of all P-BIM step operators equal the common fixed points of the
time-independent block operators `psirtOp (C t) (M t) (A t) (b t) lam₀` (`Final-black.tex:436`).
-/
theorem iInter_fixedPoints_pbimStep_eq_iInter_blocks {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {C : Fin p → Set (EuclideanSpace ℝ (Fin n))} (hC_ne : ∀ t, (C t).Nonempty)
    (hC_closed : ∀ t, IsClosed (C t)) (hC_conv : ∀ t, Convex ℝ (C t))
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ} (hM : ∀ t, (M t).PosDef)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    (⋂ k : ℕ, Function.fixedPoints (pbimStep C M A b lam k)) =
      ⋂ t : Fin p, Function.fixedPoints (psirtOp (C t) (M t) (A t) (b t) lam₀) := by
  rw [iInter_fixedPoints_pbimStep_eq_iInter_constrainedLSOptSet
    hC_ne hC_closed hC_conv hM A b hlam]
  refine Set.iInter_congr fun t ↦ ?_
  exact (fixedPoints_psirtOp_eq_constrainedLSOptSet (hC_ne t) (hC_closed t) (hC_conv t)
    (hM t) (A t) (b t) hlam₀).symm

end OperatorBridges

/-! ### Theorem 1 (`Theorem:1`) and Theorem 2 (`main:thm`) Convergence -/

section ConvergenceTheorems

private lemma continuous_psirtOp_uncurry {m n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ psirtOp C M A b q.1 q.2) := by
  set aHat : Matrix (Fin m) (Fin n) ℝ := CFC.sqrt M * A
  set bHat : EuclideanSpace ℝ (Fin m) := (CFC.sqrt M).toEuclideanLin b
  have hproj : Continuous (Metric.nearestPointProj C) :=
    (Metric.lipschitzWith_one_nearestPointProj hC_ne hC_closed hC_conv).continuous
  have haHat_cont : Continuous (aHat.toEuclideanLin) :=
    aHat.toEuclideanLin.continuous_of_finiteDimensional
  have haHatT_cont : Continuous (aHatᵀ.toEuclideanLin) :=
    aHatᵀ.toEuclideanLin.continuous_of_finiteDimensional
  have hinner : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.2 + (q.1 / Matrix.spectralNorm aHat ^ 2) •
        aHatᵀ.toEuclideanLin (bHat - aHat.toEuclideanLin q.2)) := by
    refine continuous_snd.add ?_
    refine Continuous.smul (continuous_fst.div_const _) ?_
    exact haHatT_cont.comp (continuous_const.sub (haHat_cont.comp continuous_snd))
  dsimp only [aHat, bHat] at hinner
  simp only [psirtOp_apply]
  exact hproj.comp hinner

private lemma norm_walk_sub_le {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (k₀ : ℕ) :
    ∀ d : ℕ, ‖x (k₀ + d) - x k₀‖ ≤ ∑ s ∈ Finset.range d, ‖x (k₀ + s + 1) - x (k₀ + s)‖
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    calc
      ‖x (k₀ + d + 1) - x k₀‖
          = ‖(x (k₀ + d + 1) - x (k₀ + d)) + (x (k₀ + d) - x k₀)‖ := by abel_nf
      _ ≤ ‖x (k₀ + d + 1) - x (k₀ + d)‖ + ‖x (k₀ + d) - x k₀‖ := norm_add_le _ _
      _ ≤ ‖x (k₀ + d + 1) - x (k₀ + d)‖ +
            ∑ s ∈ Finset.range d, ‖x (k₀ + s + 1) - x (k₀ + s)‖ :=
          add_le_add le_rfl (norm_walk_sub_le x k₀ d)
      _ = ∑ s ∈ Finset.range d, ‖x (k₀ + s + 1) - x (k₀ + s)‖ +
            ‖x (k₀ + d + 1) - x (k₀ + d)‖ := add_comm _ _

/-- **Theorem 2 — Norm Convergence (`main:thm`, `Final-black.tex:443-449`)**: under cyclic
control, relaxation parameters `lam k ∈ [ε, 2 - ε]` for `ε ∈ (0, 1)`, nonempty closed convex
`C t`, and positive-definite `M t`, whenever the common block optimal set
`⋂ t, constrainedLSOptSet (C t) (M t) (A t) (b t)` is nonempty, `pbimSeq C M A b lam x₀`
converges in norm to some `xStar` in that intersection (working even when `A t x = b t` is
inconsistent or `A t = 0`). -/
theorem pbimSeq_tendsto {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {C : Fin p → Set (EuclideanSpace ℝ (Fin n))} (hC_ne : ∀ t, (C t).Nonempty)
    (hC_closed : ∀ t, IsClosed (C t)) (hC_conv : ∀ t, Convex ℝ (C t))
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ} (hM : ∀ t, (M t).PosDef)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hne : (⋂ t : Fin p, constrainedLSOptSet (C t) (M t) (A t) (b t)).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ ⋂ t : Fin p, constrainedLSOptSet (C t) (M t) (A t) (b t),
      Tendsto (pbimSeq C M A b lam x₀) atTop (𝓝 xStar) := by
  let Ω : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ t : Fin p, constrainedLSOptSet (C t) (M t) (A t) (b t)
  let x : ℕ → EuclideanSpace ℝ (Fin n) := pbimSeq C M A b lam x₀
  have hstep_sqne (k : ℕ) :
      IsStronglyQuasiNonexpansive (ε / 2) (pbimStep C M A b lam k) := by
    rw [pbimStep_def]
    exact isStronglyQuasiNonexpansive_psirtOp (hC_ne _) (hC_closed _) (hC_conv _) _ _ _ hε
      (hlam k)
  have hstep_fix (k : ℕ) :
      Ω ⊆ Function.fixedPoints (pbimStep C M A b lam k) := by
    intro z hz
    have hlam0 : 0 < lam k := lt_of_lt_of_le hε.1 (hlam k).1
    rw [fixedPoints_pbimStep_eq hC_ne hC_closed hC_conv hM A b lam hlam0]
    exact Set.mem_iInter.mp hz (cyclicControl p k)
  have hdesc (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ Ω) (k : ℕ) :
      ‖x (k + 1) - z‖ ^ 2 ≤
        ‖x k - z‖ ^ 2 - (ε / 2) * ‖x k - x (k + 1)‖ ^ 2 + 0 := by
    have hineq := (isStronglyQuasiNonexpansive_iff.mp (hstep_sqne k)) (x k) z (hstep_fix k hz)
    dsimp only [x] at hineq ⊢
    rw [pbimSeq_succ]
    linarith
  have hfejer : Metric.IsFejerMonotone Ω x := by
    rw [Metric.isFejerMonotone_iff]
    intro z hz k
    have h1 := hdesc z hz k
    have hnn : 0 ≤ (ε / 2) * ‖x k - x (k + 1)‖ ^ 2 :=
      mul_nonneg (by linarith [hε.1]) (sq_nonneg _)
    have hsq : ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by linarith
    rw [dist_eq_norm, dist_eq_norm]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  obtain ⟨z₀, hz₀⟩ := id hne
  have hqf := quasi_fejer_additive
    (u := fun k ↦ ‖x k - z₀‖ ^ 2)
    (b := fun k ↦ (ε / 2) * ‖x k - x (k + 1)‖ ^ 2)
    (ε := fun _ ↦ 0)
    (fun _ ↦ sq_nonneg _)
    (fun _ ↦ mul_nonneg (by linarith [hε.1]) (sq_nonneg _))
    (fun _ ↦ le_rfl) (hdesc z₀ hz₀) summable_zero
  have hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := by
      have hcongr :
          (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) =
            fun k ↦ ((ε / 2) * ‖x k - x (k + 1)‖ ^ 2) / (ε / 2) := by
        ext k
        rw [norm_sub_rev (x (k + 1)) (x k)]
        field_simp [hε.1.ne']
      rw [hcongr]
      simpa only [zero_div] using hqf.2.1.div_const (ε / 2)
    simpa only [Real.sqrt_zero] using (hsq.sqrt).congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hcyc_spec := (isAlmostCyclicControl_iff.mp (isAlmostCyclicControl_cyclicControl p)).2
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : EuclideanSpace ℝ (Fin n),
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) (x (φ j))) atTop
        (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) w)) → w ∈ Ω := by
    intro φ hφ_mono w hw_weak
    have hw_lim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 w) :=
      PaperLib.StronglyNonexpansive.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hw_weak
    refine Set.mem_iInter.mpr fun t ↦ ?_
    choose m hm_mem hm_cyc using fun j : ℕ ↦ hcyc_spec (φ j) t
    have hm_bounds (j : ℕ) : φ j ≤ m j ∧ m j ≤ φ j + p := by
      have hmem := Finset.mem_Icc.mp (hm_mem j)
      omega
    have hm_atTop : Tendsto m atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦
        le_trans hj (le_trans (hφ_mono.id_le j) (hm_bounds j).1)⟩
    have hwalk_zero : Tendsto (fun j ↦ ‖x (m j) - x (φ j)‖) atTop (𝓝 0) := by
      have hsum_zero :
          Tendsto (fun j ↦ ∑ s ∈ Finset.range p, ‖x (φ j + s + 1) - x (φ j + s)‖)
            atTop (𝓝 0) := by
        rw [← Finset.sum_const_zero (s := Finset.range p)]
        refine tendsto_finsetSum _ fun s _ ↦ ?_
        have hs_atTop : Tendsto (fun j ↦ φ j + s) atTop atTop :=
          tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦
            le_trans hj (le_trans (hφ_mono.id_le j) (Nat.le_add_right _ _))⟩
        exact hstep_zero.comp hs_atTop
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hsum_zero
      have hdiff : m j = φ j + (m j - φ j) := (Nat.add_sub_cancel' (hm_bounds j).1).symm
      have hwalk := norm_walk_sub_le x (φ j) (m j - φ j)
      rw [← hdiff] at hwalk
      refine hwalk.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _)
      have hm_sub : m j - φ j ≤ p := by have hb := hm_bounds j; omega
      intro s hs
      rw [Finset.mem_range] at hs ⊢
      omega
    have hm_lim : Tendsto (fun j ↦ x (m j)) atTop (𝓝 w) := by
      have hsub0 : Tendsto (fun j ↦ x (m j) - x (φ j)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hwalk_zero
      simpa only [sub_add_cancel, zero_add] using hsub0.add hw_lim
    have hm1_lim : Tendsto (fun j ↦ x (m j + 1)) atTop (𝓝 w) := by
      have hsub0 : Tendsto (fun j ↦ x (m j + 1) - x (m j)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (hstep_zero.comp hm_atTop)
      simpa only [sub_add_cancel, zero_add] using hsub0.add hm_lim
    obtain ⟨lStar, hlStar_mem, ψ, hψ_mono, hψ_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun j ↦ hlam (m j))
    have hcont := continuous_psirtOp_uncurry (hC_ne t) (hC_closed t) (hC_conv t)
      (M t) (A t) (b t)
    have hpair_lim : Tendsto (fun j ↦ (lam (m (ψ j)), x (m (ψ j)))) atTop (𝓝 (lStar, w)) :=
      hψ_lim.prodMk_nhds (hm_lim.comp hψ_mono.tendsto_atTop)
    have hpsirt_lim :
        Tendsto (fun j ↦ psirtOp (C t) (M t) (A t) (b t) (lam (m (ψ j))) (x (m (ψ j))))
          atTop (𝓝 (psirtOp (C t) (M t) (A t) (b t) lStar w)) :=
      (hcont.tendsto (lStar, w)).comp hpair_lim
    have heq_seq :
        (fun j ↦ psirtOp (C t) (M t) (A t) (b t) (lam (m (ψ j))) (x (m (ψ j)))) =
          fun j ↦ x (m (ψ j) + 1) := by
      ext j
      dsimp only [x]
      rw [pbimSeq_succ, pbimStep_apply, hm_cyc (ψ j)]
    rw [heq_seq] at hpsirt_lim
    have hfix : psirtOp (C t) (M t) (A t) (b t) lStar w = w :=
      tendsto_nhds_unique hpsirt_lim (hm1_lim.comp hψ_mono.tendsto_atTop)
    have hlStar_pos : 0 < lStar := lt_of_lt_of_le hε.1 hlStar_mem.1
    rw [← fixedPoints_psirtOp_eq_constrainedLSOptSet (hC_ne t) (hC_closed t) (hC_conv t)
      (hM t) (A t) (b t) hlStar_pos]
    exact hfix
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_weak⟩, -⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace hne hcluster
  exact ⟨xStar, hxStar_mem,
    PaperLib.StronglyNonexpansive.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hxStar_weak⟩

private lemma psirtSeq_eq_pbimSeq_fin1 {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    psirtSeq C M A b lam x₀ k =
      pbimSeq (fun _ : Fin 1 ↦ C) (fun _ ↦ M) (fun _ ↦ A) (fun _ ↦ b) lam x₀ k := by
  induction k with
  | zero => simp [psirtSeq_zero, pbimSeq_zero]
  | succ k ih => rw [psirtSeq_succ, pbimSeq_succ, pbimStep_apply, ih]

/-- **Theorem 1 (`Theorem:1`, `Final-black.tex:270-284`)**: for nonempty closed convex `C`,
positive-definite `M`, `ε ∈ (0, 1)`, `lam k ∈ [ε, 2 - ε]`, and nonempty solution set
`(constrainedLSOptSet C M A b).Nonempty`, `psirtSeq C M A b lam x₀` converges in norm to some
`xStar ∈ constrainedLSOptSet C M A b` (even when `A x = b` is inconsistent or `A = 0`). -/
theorem psirtSeq_tendsto {m n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hne : (constrainedLSOptSet C M A b).Nonempty) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ constrainedLSOptSet C M A b,
      Tendsto (psirtSeq C M A b lam x₀) atTop (𝓝 xStar) := by
  have hne1 : (⋂ _ : Fin 1, constrainedLSOptSet C M A b).Nonempty := by
    simpa only [Set.iInter_const] using hne
  obtain ⟨xStar, hxStar, hlim⟩ :=
    pbimSeq_tendsto (p := 1) (fun _ ↦ hC_ne) (fun _ ↦ hC_closed) (fun _ ↦ hC_conv)
      (fun _ ↦ hM) (fun _ ↦ A) (fun _ ↦ b) hε hlam hne1 x₀
  refine ⟨xStar, by simpa only [Set.iInter_const] using hxStar, hlim.congr fun k ↦ ?_⟩
  exact (psirtSeq_eq_pbimSeq_fin1 C M A b lam x₀ k).symm

/-- Literal open-interval `(ε, 2 - ε)` wrapper for Theorem 1 (`Theorem:1`,
`Final-black.tex:270-284`), phrased directly with
`(Function.fixedPoints (psirtOp C M A b 1)).Nonempty`. -/
theorem psirtSeq_tendsto_of_mem_Ioo {m n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 < ε)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo ε (2 - ε))
    (hne : (Function.fixedPoints (psirtOp C M A b 1)).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ constrainedLSOptSet C M A b,
      Tendsto (psirtSeq C M A b lam x₀) atTop (𝓝 xStar) := by
  have hε1 : ε < 1 := by
    have h0 := hlam 0
    linarith [h0.1, h0.2]
  have hne' : (constrainedLSOptSet C M A b).Nonempty := by
    rwa [← fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC_closed hC_conv hM A b one_pos]
  exact psirtSeq_tendsto hC_ne hC_closed hC_conv hM A b ⟨hε, hε1⟩
    (fun k ↦ ⟨(hlam k).1.le, (hlam k).2.le⟩) hne' x₀

end ConvergenceTheorems

/-! ### Remark: Uniqueness, Compactness, and Moore–Penrose Solution (`Final-black.tex:292-298`) -/

section PSIRTRemark

/-- When `A.toEuclideanLin` is injective, `M.PosDef`, `C` is nonempty closed convex, and
`0 < lam`, `psirtOp C M A b lam` admits a unique fixed point. -/
theorem existsUnique_fixedPoint_psirtOp_of_injective {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hinj : Function.Injective A.toEuclideanLin)
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), xStar ∈ Function.fixedPoints (psirtOp C M A b lam) := by
  rw [fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC_closed hC_conv hM A b hlam]
  set aHat : Matrix (Fin m) (Fin n) ℝ := CFC.sqrt M * A
  set aHatCLM := aHat.toEuclideanLin.toContinuousLinearMap
  set bHat : EuclideanSpace ℝ (Fin m) := (CFC.sqrt M).toEuclideanLin b
  have haHat_inj : Function.Injective aHat.toEuclideanLin := hatMatrix_injective hM hinj
  have huniq : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin n),
      x₁ ∈ constrainedLSOptSet C M A b → x₂ ∈ constrainedLSOptSet C M A b → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂
    rw [constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet] at hx₁ hx₂
    exact haHat_inj (TauCeti.map_eq_of_mem_polyhedralLeastSquaresOptSet hC_conv hx₁ hx₂)
  by_cases hn : Nonempty (Fin n)
  · have hσ_pos : 0 < aHat.minSingularValue :=
      (Matrix.minSingularValue_pos_iff aHat).mpr ⟨hn, haHat_inj⟩
    obtain ⟨x₀, hx₀⟩ := hC_ne
    let R0 : ℝ := (‖aHat.toEuclideanLin x₀ - bHat‖ + ‖bHat‖) / aHat.minSingularValue
    let R : ℝ := max R0 ‖x₀‖
    let K : Set (EuclideanSpace ℝ (Fin n)) := C ∩ Metric.closedBall 0 R
    have hK_ne : K.Nonempty :=
      ⟨x₀, hx₀, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_right R0 _)⟩
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
        (hC_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
    have hobj_cont : Continuous (weightedLeastSquaresObj M A b) := by
      have hid : weightedLeastSquaresObj M A b =
          fun x ↦ ‖(CFC.sqrt M).toEuclideanLin (b - A.toEuclideanLin x)‖ ^ 2 :=
        funext (weightedLeastSquaresObj_def M A b)
      rw [hid]
      have hlin1 := (CFC.sqrt M).toEuclideanLin.continuous_of_finiteDimensional
      have hlin2 := A.toEuclideanLin.continuous_of_finiteDimensional
      exact ((hlin1.comp (continuous_const.sub hlin2)).norm).pow 2
    obtain ⟨xStar, hxStar_K, hxStar_min⟩ := hK_comp.exists_isMinOn hK_ne hobj_cont.continuousOn
    have hxStar_mem : xStar ∈ constrainedLSOptSet C M A b := by
      rw [mem_constrainedLSOptSet_iff]
      refine ⟨hxStar_K.1, fun y hyC ↦ ?_⟩
      by_cases hyB : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · exact hxStar_min ⟨hyC, hyB⟩
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hyB
        have hy_gt : R0 < ‖y‖ := (le_max_left R0 ‖x₀‖).trans_lt hyB
        have hmul : ‖aHat.toEuclideanLin x₀ - bHat‖ + ‖bHat‖ < aHat.minSingularValue * ‖y‖ := by
          rw [div_lt_iff₀ hσ_pos] at hy_gt
          linarith
        have hcoer := aHat.minSingularValue_mul_norm_le y
        have htri : ‖aHat.toEuclideanLin y‖ ≤ ‖aHat.toEuclideanLin y - bHat‖ + ‖bHat‖ := by
          simpa only [sub_add_cancel] using norm_add_le (aHat.toEuclideanLin y - bHat) bHat
        have hnorm_lt : ‖aHat.toEuclideanLin x₀ - bHat‖ < ‖aHat.toEuclideanLin y - bHat‖ := by
          linarith
        have hsq_lt :
            ‖aHat.toEuclideanLin x₀ - bHat‖ ^ 2 < ‖aHat.toEuclideanLin y - bHat‖ ^ 2 :=
          pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero
        have hobj_eq (z : EuclideanSpace ℝ (Fin n)) :
            weightedLeastSquaresObj M A b z = ‖aHat.toEuclideanLin z - bHat‖ ^ 2 := by
          rw [weightedLeastSquaresObj_def, map_sub, toEuclideanLin_cfcSqrt_mul, norm_sub_rev]
        have hx0_lt : weightedLeastSquaresObj M A b x₀ < weightedLeastSquaresObj M A b y := by
          simpa only [hobj_eq] using hsq_lt
        have hx0_K : x₀ ∈ K := ⟨hx₀, Metric.mem_closedBall.mpr
          (by rw [dist_zero_right]; exact le_max_right R0 _)⟩
        exact (hxStar_min hx0_K).trans hx0_lt.le
    exact ⟨xStar, hxStar_mem, fun y hy ↦ huniq y xStar hy hxStar_mem⟩
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have hsub (u v : EuclideanSpace ℝ (Fin n)) : u = v :=
      WithLp.ofLp_injective 2 (Subsingleton.elim u.ofLp v.ofLp)
    obtain ⟨x₀, hx₀⟩ := hC_ne
    refine ⟨x₀, mem_constrainedLSOptSet_iff.mpr ⟨hx₀, fun y _ ↦ ?_⟩, fun y _ ↦ hsub y x₀⟩
    rw [hsub y x₀]

/-- When `C` is nonempty, compact, and convex, `M.PosDef`, and `0 < lam`, `psirtOp C M A b lam`
admits at least one fixed point. -/
theorem nonempty_fixedPoints_psirtOp_of_isCompact {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (hC_conv : Convex ℝ C) {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : 0 < lam) :
    (Function.fixedPoints (psirtOp C M A b lam)).Nonempty := by
  rw [fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC_comp.isClosed hC_conv hM A b hlam,
    constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet]
  exact TauCeti.nonempty_polyhedralLeastSquaresOptSet_of_isCompact _ _ hC_ne hC_comp

private lemma range_transpose_eq_orthogonal_ker {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (LinearMap.range Bᵀ.toEuclideanLin : Submodule ℝ (EuclideanSpace ℝ (Fin n))) =
      (LinearMap.ker B.toEuclideanLin)ᗮ := by
  have horth :
      (LinearMap.range Bᵀ.toEuclideanLin : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ =
        LinearMap.ker B.toEuclideanLin := by
    ext u
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro hu
      refine ext_inner_left ℝ fun y ↦ ?_
      have h0 : ⟪Bᵀ.toEuclideanLin y, u⟫_ℝ = 0 := hu (Bᵀ.toEuclideanLin y) ⟨y, rfl⟩
      rw [← adjoint_toContinuousLinearMap_toEuclideanLin B y,
        ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap'] at h0
      rw [h0, inner_zero_right]
    · rintro hu _ ⟨y, rfl⟩
      rw [← adjoint_toContinuousLinearMap_toEuclideanLin B y,
        ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
        hu, inner_zero_right]
  rw [← horth, Submodule.orthogonal_orthogonal]

private lemma ker_cfcSqrt_mul_eq_ker {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.ker (CFC.sqrt M * A).toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
  ext x
  simp only [LinearMap.mem_ker, toEuclideanLin_cfcSqrt_mul]
  constructor
  · intro hx
    have hv : CFC.sqrt M *ᵥ (A.toEuclideanLin x).ofLp = 0 := congrArg WithLp.ofLp hx
    refine WithLp.ofLp_injective 2 ?_
    calc (A.toEuclideanLin x).ofLp
        = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) *ᵥ (A.toEuclideanLin x).ofLp := by
          rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero hM).isUnit, Matrix.one_mulVec]
      _ = (CFC.sqrt M)⁻¹ *ᵥ (CFC.sqrt M *ᵥ (A.toEuclideanLin x).ofLp) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  · intro hx
    rw [hx, map_zero]

private lemma fixedPoints_psirtOp_eq_singleton_of_range_transpose {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (A : Matrix (Fin m) (Fin n) ℝ)
    (hC : C = (LinearMap.range Aᵀ.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n))))
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    Function.fixedPoints (psirtOp C M A b lam) =
      {(CFC.sqrt M * A).toEuclideanLin.moorePenroseInverse
        ((CFC.sqrt M).toEuclideanLin b)} := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Aᵀ.toEuclideanLin
  have hC_ne : C.Nonempty := ⟨0, hC ▸ S.zero_mem⟩
  have hC_closed : IsClosed C := hC ▸ Submodule.isClosed_of_finiteDimensional S
  have hC_conv : Convex ℝ C := hC ▸ S.convex
  set aHat : Matrix (Fin m) (Fin n) ℝ := CFC.sqrt M * A
  set aHatCLM := aHat.toEuclideanLin.toContinuousLinearMap
  set bHat : EuclideanSpace ℝ (Fin m) := (CFC.sqrt M).toEuclideanLin b
  have hS_eq : S = (LinearMap.ker aHatCLM.toLinearMap)ᗮ := by
    change LinearMap.range Aᵀ.toEuclideanLin = (LinearMap.ker aHat.toEuclideanLin)ᗮ
    rw [range_transpose_eq_orthogonal_ker A, ker_cfcSqrt_mul_eq_ker hM A]
  let xStar : EuclideanSpace ℝ (Fin n) := aHat.toEuclideanLin.moorePenroseInverse bHat
  have hxStar_orth : xStar ∈ (LinearMap.ker aHatCLM.toLinearMap)ᗮ :=
    ContinuousLinearMap.moorePenroseInverse_mem_ker_orthogonal aHatCLM bHat
  have hxStar_C : xStar ∈ C := by
    rw [hC]
    change xStar ∈ S
    rw [hS_eq]
    exact hxStar_orth
  have hxStar_ls : ContinuousLinearMap.IsLeastSquaresSol aHatCLM bHat xStar :=
    ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse aHatCLM bHat
  have hxStar_fix : xStar ∈ Function.fixedPoints (psirtOp C M A b lam) := by
    rw [fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC_closed hC_conv hM A b hlam,
      constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet,
      TauCeti.mem_polyhedralLeastSquaresOptSet_iff]
    refine ⟨hxStar_C, fun y _ ↦ ?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hxStar_ls y) 2
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy_fix
    rw [fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC_closed hC_conv hM A b hlam,
      constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet] at hy_fix
    have hy_orth : y ∈ (LinearMap.ker aHatCLM.toLinearMap)ᗮ := by
      have hyC : y ∈ C := hy_fix.1
      rw [hC] at hyC
      change y ∈ S at hyC
      rwa [hS_eq] at hyC
    have hxStar_opt : xStar ∈ TauCeti.polyhedralLeastSquaresOptSet aHatCLM bHat C := by
      rwa [← constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet,
        ← fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC_closed hC_conv hM A b hlam]
    have ha_eq : aHatCLM y = aHatCLM xStar :=
      TauCeti.map_eq_of_mem_polyhedralLeastSquaresOptSet hC_conv hy_fix hxStar_opt
    have hker : y - xStar ∈ LinearMap.ker aHatCLM.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, ha_eq, sub_self]
    have horth_sub : y - xStar ∈ (LinearMap.ker aHatCLM.toLinearMap)ᗮ :=
      Submodule.sub_mem _ hy_orth hxStar_orth
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp horth_sub (y - xStar) hker))
  · rintro rfl
    exact hxStar_fix

/-- When `C = range Aᵀ`, `M.PosDef`, and `0 < lam`, `psirtOp C M A b lam` has a unique fixed
point, namely `(M^{1/2} A)^+ (M^{1/2} b)`. -/
theorem unique_fixedPoint_psirtOp_of_eq_range_transpose {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (A : Matrix (Fin m) (Fin n) ℝ)
    (hC : C = (LinearMap.range Aᵀ.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n))))
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ Function.fixedPoints (psirtOp C M A b lam)) ∧
      (CFC.sqrt M * A).toEuclideanLin.moorePenroseInverse
          ((CFC.sqrt M).toEuclideanLin b) ∈
        Function.fixedPoints (psirtOp C M A b lam) := by
  have hfix := fixedPoints_psirtOp_eq_singleton_of_range_transpose A hC hM b hlam
  rw [hfix]
  exact ⟨⟨_, Set.mem_singleton _, fun _ hy ↦ Set.mem_singleton_iff.mp hy⟩, Set.mem_singleton _⟩

/-- When `M = 1` and `C = range Aᵀ`, the unique fixed point of `psirtOp C 1 A b lam` equals
`A.toEuclideanLin.moorePenroseInverse b`. -/
theorem unique_fixedPoint_psirtOp_eq_moorePenrose_of_one {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (A : Matrix (Fin m) (Fin n) ℝ)
    (hC : C = (LinearMap.range Aᵀ.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n))))
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ Function.fixedPoints (psirtOp C (1 : Matrix (Fin m) (Fin m) ℝ) A b lam)) ∧
      A.toEuclideanLin.moorePenroseInverse b ∈
        Function.fixedPoints (psirtOp C (1 : Matrix (Fin m) (Fin m) ℝ) A b lam) := by
  have hid : (CFC.sqrt (1 : Matrix (Fin m) (Fin m) ℝ) * A).toEuclideanLin.moorePenroseInverse
      ((CFC.sqrt (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin b) =
      A.toEuclideanLin.moorePenroseInverse b := by
    rw [CFC.sqrt_one, Matrix.one_mul]
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin b = b :=
      WithLp.ofLp_injective 2 (by simp)
    rw [h1]
  have h := unique_fixedPoint_psirtOp_of_eq_range_transpose A hC Matrix.PosDef.one b hlam
  exact ⟨h.1, hid ▸ h.2⟩

/-- When `b ∈ range A` (consistent linear system) and `C = range Aᵀ`, the unique fixed point of
`psirtOp C M A b lam` equals `A.toEuclideanLin.moorePenroseInverse b` even for general
positive-definite `M`. -/
theorem unique_fixedPoint_psirtOp_eq_moorePenrose_of_consistent {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hC : C = (LinearMap.range Aᵀ.toEuclideanLin : Set (EuclideanSpace ℝ (Fin n))))
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    {lam : ℝ} (hlam : 0 < lam) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ Function.fixedPoints (psirtOp C M A b lam)) ∧
      A.toEuclideanLin.moorePenroseInverse b ∈
        Function.fixedPoints (psirtOp C M A b lam) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Aᵀ.toEuclideanLin
  have hC_ne : C.Nonempty := ⟨0, hC ▸ S.zero_mem⟩
  have hC_closed : IsClosed C := hC ▸ Submodule.isClosed_of_finiteDimensional S
  have hC_conv : Convex ℝ C := hC ▸ S.convex
  let x₀ : EuclideanSpace ℝ (Fin n) := A.toEuclideanLin.moorePenroseInverse b
  obtain ⟨u, hu⟩ := hb
  have hx₀_ls : ContinuousLinearMap.IsLeastSquaresSol
      A.toEuclideanLin.toContinuousLinearMap b x₀ :=
    ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse _ b
  have hAx₀ : A.toEuclideanLin x₀ = b := by
    have hle := hx₀_ls u
    change ‖A.toEuclideanLin x₀ - b‖ ≤ ‖A.toEuclideanLin u - b‖ at hle
    rw [hu, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hx₀_C : x₀ ∈ C := by
    rw [hC]
    change x₀ ∈ (LinearMap.range Aᵀ.toEuclideanLin : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    rw [range_transpose_eq_orthogonal_ker A]
    exact ContinuousLinearMap.moorePenroseInverse_mem_ker_orthogonal
      A.toEuclideanLin.toContinuousLinearMap b
  have hx₀_fix : x₀ ∈ Function.fixedPoints (psirtOp C M A b lam) := by
    rw [fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC_closed hC_conv hM A b hlam,
      mem_constrainedLSOptSet_iff]
    refine ⟨hx₀_C, fun y _ ↦ ?_⟩
    rw [weightedLeastSquaresObj_def, weightedLeastSquaresObj_def, hAx₀, sub_self, map_zero,
      norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  have hsing := fixedPoints_psirtOp_eq_singleton_of_range_transpose A hC hM b hlam
  refine ⟨⟨x₀, hx₀_fix, fun y hy ↦ ?_⟩, hx₀_fix⟩
  rw [hsing, Set.mem_singleton_iff] at hy
  have hx₀_eq := hx₀_fix
  rw [hsing, Set.mem_singleton_iff] at hx₀_eq
  exact hy.trans hx₀_eq.symm

/-- Concrete witness separating the weighted P-SIRT fixed point from `A⁺ b` when `M ≠ 1` and
`b ∉ range A`: for `M = diag(1, 3)`, `A = !![1; 1]`, `b = (0, 2)`, and `C = range Aᵀ`, the unique
fixed point is `(3 / 2)` while `A⁺ b = (1)`. -/
theorem exists_unique_fixedPoint_psirtOp_ne_moorePenrose :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (C : Set (EuclideanSpace ℝ (Fin 1)))
      (xStar : EuclideanSpace ℝ (Fin 1)),
      M.PosDef ∧ M ≠ 1 ∧ b ∉ LinearMap.range A.toEuclideanLin ∧
      C = (LinearMap.range Aᵀ.toEuclideanLin : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ lam > 0, Function.fixedPoints (psirtOp C M A b lam) = {xStar}) ∧
      xStar = WithLp.toLp 2 ![3 / 2] ∧
      A.toEuclideanLin.moorePenroseInverse b = WithLp.toLp 2 ![1] ∧
      xStar ≠ A.toEuclideanLin.moorePenroseInverse b := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
  let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let C : Set (EuclideanSpace ℝ (Fin 1)) := LinearMap.range Aᵀ.toEuclideanLin
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 2]
  have hM : M.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hM_ne : M ≠ 1 := by
    intro h
    have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 1 1) h
    norm_num [M] at h11
  have hb_not_mem : b ∉ LinearMap.range A.toEuclideanLin := by
    rintro ⟨u, hu⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu
    simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] at h0 h1
    linarith
  have hC_univ : C = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    refine ⟨WithLp.toLp 2 ![x 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hnorm_sq (v : EuclideanSpace ℝ (Fin 2)) :
      ‖(CFC.sqrt M).toEuclideanLin v‖ ^ 2 = ⟪v, M.toEuclideanLin v⟫_ℝ := by
    calc ‖(CFC.sqrt M).toEuclideanLin v‖ ^ 2
        = ⟪(CFC.sqrt M).toEuclideanLin v, (CFC.sqrt M).toEuclideanLin v⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪(CFC.sqrt M)ᵀ.toEuclideanLin v, (CFC.sqrt M).toEuclideanLin v⟫_ℝ := by
          rw [cfcSqrt_transpose_eq M]
      _ = ⟪(CFC.sqrt M).toEuclideanLin.toContinuousLinearMap.adjoint v,
            (CFC.sqrt M).toEuclideanLin v⟫_ℝ := by
          rw [adjoint_toContinuousLinearMap_toEuclideanLin]
      _ = ⟪v, (CFC.sqrt M).toEuclideanLin ((CFC.sqrt M).toEuclideanLin v)⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap']
      _ = ⟪v, M.toEuclideanLin v⟫_ℝ := by
          rw [← toEuclideanLin_cfcSqrt_mul, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  have hobj (x : EuclideanSpace ℝ (Fin 1)) :
      weightedLeastSquaresObj M A b x = 4 * (x 0 - 3 / 2) ^ 2 + 3 := by
    rw [weightedLeastSquaresObj_def, hnorm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [M, A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring
  have hxStar_opt : xStar ∈ constrainedLSOptSet C M A b := by
    rw [mem_constrainedLSOptSet_iff]
    refine ⟨hC_univ.symm ▸ Set.mem_univ xStar, fun y _ ↦ ?_⟩
    rw [hobj xStar, hobj y]
    have hx0 : xStar 0 = 3 / 2 := rfl
    rw [hx0]
    nlinarith [sq_nonneg (y 0 - 3 / 2)]
  have hfix_eq : ∀ lam > 0, Function.fixedPoints (psirtOp C M A b lam) = {xStar} := by
    intro lam hlam
    have hC_ne : C.Nonempty := ⟨0, hC_univ.symm ▸ Set.mem_univ 0⟩
    have hC_closed : IsClosed C := hC_univ.symm ▸ isClosed_univ
    have hC_conv : Convex ℝ C := hC_univ.symm ▸ convex_univ
    have hsing := fixedPoints_psirtOp_eq_singleton_of_range_transpose A rfl hM b hlam
    have hxStar_fix : xStar ∈ Function.fixedPoints (psirtOp C M A b lam) := by
      rwa [fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC_closed hC_conv hM A b hlam]
    rw [hsing, Set.mem_singleton_iff] at hxStar_fix
    rw [hsing, hxStar_fix]
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hz_ls : ContinuousLinearMap.IsLeastSquaresSol
      A.toEuclideanLin.toContinuousLinearMap b z := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff_inner_apply_eq_zero]
    intro u
    change ⟪A.toEuclideanLin u, A.toEuclideanLin z - b⟫_ℝ = 0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [A, b, z, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
    ring
  have hz_orth : z ∈ (LinearMap.ker A.toEuclideanLin.toContinuousLinearMap.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] at h0
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [h0]
  have hmp : A.toEuclideanLin.moorePenroseInverse b = z :=
    (ContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal
      hz_ls hz_orth).symm
  have hne : xStar ≠ A.toEuclideanLin.moorePenroseInverse b := by
    rw [hmp]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [xStar, z] at h0
  exact ⟨M, A, b, C, xStar, hM, hM_ne, hb_not_mem, rfl, hfix_eq, rfl, hmp, hne⟩

end PSIRTRemark

/-! ### Block-SFP Specialization and Polyhedral Linear Rate (`main:thm`) -/

section PBIMLinearConvergence

/-- Exact identification of `pbimSeq` with `blockSFPSeq` (`Final-black.tex:793-795`) using
`S t = P_{{M_t^{1/2} b_t}}`, `U t = P_{C_t}`, `M_t^{1/2} A_t`, `cyclicControl p`, and
`mu_k = 1`. -/
theorem pbimSeq_eq_blockSFPSeq {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (lam : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pbimSeq C M A b lam x₀ k =
      blockSFPSeq
        (fun t ↦ Metric.nearestPointProj {(CFC.sqrt (M t)).toEuclideanLin (b t)})
        (fun t ↦ Metric.nearestPointProj (C t))
        (fun t ↦ (CFC.sqrt (M t) * A t).toEuclideanLin.toContinuousLinearMap)
        (cyclicControl p) lam (fun _ ↦ 1) x₀ k := by
  induction k with
  | zero => simp [pbimSeq_zero, blockSFPSeq_zero]
  | succ k ih =>
    rw [pbimSeq_succ, pbimStep_apply, ih, blockSFPSeq_succ, blockSFPOp_apply,
      krasnoselskiiAvg_apply, sub_self, zero_smul, one_smul, zero_add,
      landweberOp_nearestPointProj_singleton,
      psirtOp_eq_nearestPointProj_comp_landweber, Function.comp_apply]

/-- Norm convergence of P-BIM in the consistent case (`Final-black.tex:793-795`) obtained
directly from `blockSFPSeq_cq_tendsto_toWeakSpace` via `pbimSeq_eq_blockSFPSeq`. -/
theorem pbimSeq_tendsto_of_consistent {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {C : Fin p → Set (EuclideanSpace ℝ (Fin n))} (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t)) {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ}
    (hM : ∀ t, (M t).PosDef) {A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ}
    (hA : ∀ t, A t ≠ 0) (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hne : ((⋂ t : Fin p, C t) ∩ (⋂ t : Fin p, (A t).toEuclideanLin ⁻¹' {b t})).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ (⋂ t : Fin p, C t) ∩ (⋂ t : Fin p, (A t).toEuclideanLin ⁻¹' {b t}),
      Tendsto (pbimSeq C M A b lam x₀) atTop (𝓝 xStar) := by
  let aHatCLM : ∀ t : Fin p, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (m t)) :=
    fun t ↦ (CFC.sqrt (M t) * A t).toEuclideanLin.toContinuousLinearMap
  let bHat : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)) :=
    fun t ↦ (CFC.sqrt (M t)).toEuclideanLin (b t)
  have haHat_ne : ∀ t : Fin p, aHatCLM t ≠ 0 := by
    intro t h0
    apply cfcSqrt_mul_ne_zero (hM t) (hA t)
    ext i j
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin (m t)) ↦ v i)
      (DFunLike.congr_fun h0 (EuclideanSpace.single j 1))
    simpa [aHatCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      Matrix.mul_apply, dotProduct] using hv
  have hpre_eq (t : Fin p) : (A t).toEuclideanLin ⁻¹' {b t} = aHatCLM t ⁻¹' {bHat t} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, aHatCLM, bHat,
      LinearMap.coe_toContinuousLinearMap', toEuclideanLin_cfcSqrt_mul]
    constructor
    · intro hx
      rw [hx]
    · intro hx
      have hv : CFC.sqrt (M t) *ᵥ ((A t).toEuclideanLin x).ofLp =
          CFC.sqrt (M t) *ᵥ (b t).ofLp := by
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
          congrArg WithLp.ofLp hx
      refine WithLp.ofLp_injective 2 ?_
      calc ((A t).toEuclideanLin x).ofLp
          = ((CFC.sqrt (M t))⁻¹ * CFC.sqrt (M t)) *ᵥ ((A t).toEuclideanLin x).ofLp := by
            rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero (hM t)).isUnit, Matrix.one_mulVec]
        _ = (CFC.sqrt (M t))⁻¹ *ᵥ (CFC.sqrt (M t) *ᵥ ((A t).toEuclideanLin x).ofLp) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = (CFC.sqrt (M t))⁻¹ *ᵥ (CFC.sqrt (M t) *ᵥ (b t).ofLp) := by rw [hv]
        _ = ((CFC.sqrt (M t))⁻¹ * CFC.sqrt (M t)) *ᵥ (b t).ofLp :=
            Matrix.mulVec_mulVec _ _ _
        _ = (b t).ofLp := by
            rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero (hM t)).isUnit, Matrix.one_mulVec]
  have hne' : ((⋂ t : Fin p, C t) ∩ (⋂ t : Fin p, aHatCLM t ⁻¹' {bHat t})).Nonempty := by
    simpa only [← hpre_eq] using hne
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_weak⟩, -⟩ := blockSFPSeq_cq_tendsto_toWeakSpace
    hC_closed hC_conv (fun _ ↦ isClosed_singleton) (fun _ ↦ convex_singleton _)
    aHatCLM haHat_ne hε hlam hne' x₀
  have hxStar_mem' :
      xStar ∈ (⋂ t : Fin p, C t) ∩ (⋂ t : Fin p, (A t).toEuclideanLin ⁻¹' {b t}) := by
    simpa only [← hpre_eq] using hxStar_mem
  have hxStar_lim :=
    PaperLib.StronglyNonexpansive.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hxStar_weak
  refine ⟨xStar, hxStar_mem', hxStar_lim.congr fun k ↦ ?_⟩
  exact (pbimSeq_eq_blockSFPSeq C M A b lam x₀ k).symm

private lemma isLinearlyRegularOp_psirtOp_of_isConvexPolyhedron {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : TauCeti.IsConvexPolyhedron C)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hne : (constrainedLSOptSet C M A b).Nonempty) :
    ∃ δ > 0, ∀ l ∈ Set.Icc ε (2 - ε), IsLinearlyRegularOp δ (psirtOp C M A b l) := by
  have hC_ne : C.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (mem_constrainedLSOptSet_iff.mp hz).1⟩
  by_cases hA : A = 0
  · subst hA
    refine ⟨1, zero_lt_one, fun l _ ↦ ?_⟩
    rw [psirtOp_zero]
    exact isLinearlyRegularOp_one_nearestPointProj hC_ne hC.isClosed hC.convex
  · set aHat : Matrix (Fin m) (Fin n) ℝ := CFC.sqrt M * A
    set aHatCLM := aHat.toEuclideanLin.toContinuousLinearMap
    set bHat : EuclideanSpace ℝ (Fin m) := (CFC.sqrt M).toEuclideanLin b
    have haHat_ne : aHat ≠ 0 := cfcSqrt_mul_ne_zero hM hA
    set L : ℝ := Matrix.spectralNorm aHat
    have hL_pos : 0 < L := lt_of_le_of_ne (Matrix.spectralNorm_nonneg aHat)
      (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff aHat).mp haHat_ne))
    have hopt_ne : (TauCeti.polyhedralLeastSquaresOptSet aHatCLM bHat C).Nonempty := by
      rwa [← constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet]
    obtain ⟨κ, hκ_pos, hκ⟩ :=
      TauCeti.exists_polyhedral_projected_grad_error_bound hC hopt_ne
    let c₁ : ℝ := max (1 : ℝ) (L ^ 2 / ε)
    have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    let δ : ℝ := 5 * κ * c₁ + 1
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun l hl ↦ ?_⟩
    have hl_pos : 0 < l := lt_of_lt_of_le hε.1 hl.1
    refine isLinearlyRegularOp_iff.mpr ⟨hδ_pos, ?_, fun x ↦ ?_⟩
    · rwa [fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC.isClosed hC.convex hM A b hl_pos]
    rw [fixedPoints_psirtOp_eq_constrainedLSOptSet hC_ne hC.isClosed hC.convex hM A b hl_pos,
      constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet]
    let p_x : EuclideanSpace ℝ (Fin n) := psirtOp C M A b l x
    let y : EuclideanSpace ℝ (Fin n) := Metric.nearestPointProj C x
    have hyC : y ∈ C :=
      Optimization.nearestPointProj_mem_of_isClosed_convex hC_ne hC.isClosed hC.convex x
    have hp_memC : p_x ∈ C := by
      dsimp only [p_x]
      rw [psirtOp_apply]
      exact Optimization.nearestPointProj_mem_of_isClosed_convex hC_ne hC.isClosed hC.convex _
    have hxy_le : ‖x - y‖ ≤ ‖p_x - x‖ := by
      have hbest := Optimization.norm_sub_nearestPointProj_le_of_isClosed_convex
        hC_ne hC.isClosed hC.convex x hp_memC
      simpa only [y, norm_sub_rev x p_x] using hbest
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      TauCeti.leastSquaresGrad aHatCLM bHat
    have hg_diff : ‖g x - g y‖ ≤ L ^ 2 * ‖x - y‖ := by
      have hgrad_sub : g x - g y = aHatCLM.adjoint (aHatCLM (x - y)) := by
        simp only [g, TauCeti.leastSquaresGrad_apply, map_sub]
        abel
      have hnorm_aHat : ‖aHatCLM‖ = L := (Matrix.spectralNorm_def aHat).symm
      rw [hgrad_sub]
      calc ‖aHatCLM.adjoint (aHatCLM (x - y))‖
          ≤ ‖aHatCLM.adjoint‖ * ‖aHatCLM (x - y)‖ := aHatCLM.adjoint.le_opNorm _
        _ = L * ‖aHatCLM (x - y)‖ := by rw [ContinuousLinearMap.adjoint.norm_map, hnorm_aHat]
        _ ≤ L * (L * ‖x - y‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
            simpa only [hnorm_aHat] using aHatCLM.le_opNorm (x - y)
        _ = L ^ 2 * ‖x - y‖ := by ring
    let s : ℝ := l / L ^ 2
    have hs_pos : 0 < s := div_pos hl_pos (pow_pos hL_pos 2)
    have hpsirt_eq (z : EuclideanSpace ℝ (Fin n)) :
        psirtOp C M A b l z = Optimization.metricProj C (z - s • g z) := by
      rw [psirtOp_apply, Optimization.nearestPointProj_eq_hilbertProjection hC_ne
          hC.isClosed.isComplete hC.convex,
        ← Optimization.metricProj_eq_hilbertProjection hC_ne hC.isClosed hC.convex]
      congr 1
      have hneg : -(aHatᵀ.toEuclideanLin (bHat - aHat.toEuclideanLin z)) = g z := by
        dsimp only [g]
        rw [TauCeti.leastSquaresGrad_apply, adjoint_toContinuousLinearMap_toEuclideanLin]
        change -(aHatᵀ.toEuclideanLin (bHat - aHat.toEuclideanLin z)) =
          aHatᵀ.toEuclideanLin (aHat.toEuclideanLin z - bHat)
        rw [← map_neg, neg_sub]
      have hvec : (l / L ^ 2) • aHatᵀ.toEuclideanLin (bHat - aHat.toEuclideanLin z) =
          -(s • g z) := by
        rw [← hneg, smul_neg, neg_neg]
      dsimp only [aHat, bHat, L] at hvec
      rw [hvec, ← sub_eq_add_neg]
    have hpx_eq : p_x = Optimization.metricProj C (x - s • g x) := hpsirt_eq x
    have hlip : ‖p_x - Optimization.metricProj C (y - s • g y)‖ ≤ 3 * ‖x - y‖ := by
      rw [hpx_eq]
      have hdist : dist (Optimization.metricProj C (x - s • g x))
          (Optimization.metricProj C (y - s • g y)) ≤ dist (x - s • g x) (y - s • g y) := by
        simpa only [NNReal.coe_one, one_mul] using
          (Optimization.lipschitzWith_one_metricProj C).dist_le_mul (x - s • g x) (y - s • g y)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hsplit : (x - s • g x) - (y - s • g y) = (x - y) - s • (g x - g y) := by module
      have hs_mul_L : s * L ^ 2 = l := div_mul_cancel₀ l (pow_ne_zero 2 hL_pos.ne')
      have hs_le : s * ‖g x - g y‖ ≤ (2 - ε) * ‖x - y‖ := by
        calc s * ‖g x - g y‖
            ≤ s * (L ^ 2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hg_diff hs_pos.le
          _ = l * ‖x - y‖ := by rw [← mul_assoc, hs_mul_L]
          _ ≤ (2 - ε) * ‖x - y‖ := mul_le_mul_of_nonneg_right hl.2 (norm_nonneg _)
      calc ‖Optimization.metricProj C (x - s • g x) - Optimization.metricProj C (y - s • g y)‖
          ≤ ‖(x - y) - s • (g x - g y)‖ := hsplit ▸ hdist
        _ ≤ ‖x - y‖ + ‖s • (g x - g y)‖ := norm_sub_le _ _
        _ = ‖x - y‖ + s * ‖g x - g y‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        _ ≤ ‖x - y‖ + (2 - ε) * ‖x - y‖ := add_le_add le_rfl hs_le
        _ = (3 - ε) * ‖x - y‖ := by ring
        _ ≤ 3 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith [hε.1]) (norm_nonneg _)
    have hy_step_s : ‖y - Optimization.metricProj C (y - s • g y)‖ ≤ 5 * ‖p_x - x‖ := by
      have hsplit : y - Optimization.metricProj C (y - s • g y) =
          (y - x) + (x - p_x) + (p_x - Optimization.metricProj C (y - s • g y)) := by abel
      calc ‖y - Optimization.metricProj C (y - s • g y)‖
          ≤ ‖(y - x) + (x - p_x)‖ + ‖p_x - Optimization.metricProj C (y - s • g y)‖ :=
            hsplit ▸ norm_add_le _ _
        _ ≤ (‖y - x‖ + ‖x - p_x‖) + ‖p_x - Optimization.metricProj C (y - s • g y)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (‖p_x - x‖ + ‖p_x - x‖) + 3 * ‖x - y‖ := by
            rw [norm_sub_rev y x, norm_sub_rev x p_x]
            exact add_le_add (add_le_add hxy_le le_rfl) hlip
        _ ≤ (‖p_x - x‖ + ‖p_x - x‖) + 3 * ‖p_x - x‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy_le (by norm_num))
        _ = 5 * ‖p_x - x‖ := by ring
    have hstep_1_le_s :
        ‖y - Optimization.metricProj C (y - g y)‖ ≤
          c₁ * ‖y - Optimization.metricProj C (y - s • g y)‖ := by
      have h1 : Optimization.metricProj C (y - g y) =
          Optimization.metricProj C (y - (1 : ℝ) • g y) := by
        rw [one_smul]
      rw [h1, norm_sub_rev y _, norm_sub_rev y _]
      by_cases hs1 : 1 ≤ s
      · have hmono := Optimization.norm_metricProj_sub_smul_mono hC.isClosed hC.convex hyC
          (g y) zero_lt_one hs1
        exact hmono.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 _))
      · rw [not_le] at hs1
        have hanti := Optimization.norm_metricProj_sub_smul_div_antitone hC.isClosed hC.convex hyC
          (g y) hs_pos hs1.le
        rw [div_one] at hanti
        have hs_inv : s⁻¹ ≤ c₁ := by
          have hs_ge : ε / L ^ 2 ≤ s := div_le_div_of_nonneg_right hl.1 (sq_nonneg _)
          have hinv := one_div_le_one_div_of_le (div_pos hε.1 (pow_pos hL_pos 2)) hs_ge
          rw [one_div, one_div_div] at hinv
          exact hinv.trans (le_max_right 1 _)
        calc ‖Optimization.metricProj C (y - (1 : ℝ) • g y) - y‖
            ≤ ‖Optimization.metricProj C (y - s • g y) - y‖ / s := hanti
          _ = s⁻¹ * ‖Optimization.metricProj C (y - s • g y) - y‖ := by
              rw [div_eq_mul_inv, mul_comm]
          _ ≤ c₁ * ‖Optimization.metricProj C (y - s • g y) - y‖ :=
              mul_le_mul_of_nonneg_right hs_inv (norm_nonneg _)
    have hinf_y :
        Metric.infDist y (TauCeti.polyhedralLeastSquaresOptSet aHatCLM bHat C) ≤
          κ * ‖y - Optimization.metricProj C (y - g y)‖ := by
      let optProj := GameTheory.hilbertProjection
        (TauCeti.polyhedralLeastSquaresOptSet aHatCLM bHat C) hopt_ne
        (TauCeti.isClosed_polyhedralLeastSquaresOptSet hC.isClosed).isComplete
        (TauCeti.convex_polyhedralLeastSquaresOptSet hC.convex) y
      have hmem_opt : optProj ∈ TauCeti.polyhedralLeastSquaresOptSet aHatCLM bHat C :=
        GameTheory.hilbertProjection_mem _ _ _ _ _
      have hproj_eq : GameTheory.hilbertProjection C
          (Set.Nonempty.mono (TauCeti.polyhedralLeastSquaresOptSet_subset aHatCLM bHat C) hopt_ne)
          hC.isClosed.isComplete hC.convex (y - g y) =
          Optimization.metricProj C (y - g y) :=
        (Optimization.metricProj_eq_hilbertProjection _ hC.isClosed hC.convex (y - g y)).symm
      have hbound := hκ y hyC
      dsimp only [g]
      rw [hproj_eq] at hbound
      exact (Metric.infDist_le_dist_of_mem hmem_opt).trans (by
        simpa only [dist_eq_norm] using hbound)
    calc Metric.infDist x (TauCeti.polyhedralLeastSquaresOptSet aHatCLM bHat C)
        ≤ Metric.infDist y (TauCeti.polyhedralLeastSquaresOptSet aHatCLM bHat C) + dist x y :=
          Metric.infDist_le_infDist_add_dist
      _ = Metric.infDist y (TauCeti.polyhedralLeastSquaresOptSet aHatCLM bHat C) + ‖x - y‖ := by
          rw [dist_eq_norm]
      _ ≤ κ * (c₁ * (5 * ‖p_x - x‖)) + ‖p_x - x‖ := by
          refine add_le_add ?_ hxy_le
          exact hinf_y.trans (mul_le_mul_of_nonneg_left (hstep_1_le_s.trans
            (mul_le_mul_of_nonneg_left hy_step_s hc₁_pos.le)) hκ_pos.le)
      _ = δ * ‖p_x - x‖ := by dsimp only [δ]; ring

/-- **Theorem 2 — Polyhedral Linear Convergence (`main:thm`, `Final-black.tex:443-449`)**:
when `C t` are convex polyhedra, `M t` are positive definite, `ε ∈ (0, 1)`,
`lam k ∈ [ε, 2 - ε]`, and `⋂ t, constrainedLSOptSet (C t) (M t) (A t) (b t)` is nonempty,
`pbimSeq C M A b lam x₀` converges geometrically (R-linearly) in norm to some `xStar` in the
common optimal set (working even when `A t x = b t` is inconsistent or `A t = 0`). -/
theorem pbimSeq_linear_convergence {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {C : Fin p → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ t, TauCeti.IsConvexPolyhedron (C t))
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ} (hM : ∀ t, (M t).PosDef)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hne : (⋂ t : Fin p, constrainedLSOptSet (C t) (M t) (A t) (b t)).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ ⋂ t : Fin p, constrainedLSOptSet (C t) (M t) (A t) (b t),
      ∃ c ≥ 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
        ∀ k : ℕ, ‖pbimSeq C M A b lam x₀ k - xStar‖ ≤ c * r ^ k := by
  let F : Fin p → Set (EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ constrainedLSOptSet (C t) (M t) (A t) (b t)
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := ⋂ t : Fin p, F t
  let x : ℕ → EuclideanSpace ℝ (Fin n) := pbimSeq C M A b lam x₀
  have hC_ne (t : Fin p) : (C t).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (mem_constrainedLSOptSet_iff.mp (Set.mem_iInter.mp hz t)).1⟩
  have hC_closed (t : Fin p) : IsClosed (C t) := (hC t).isClosed
  have hC_conv (t : Fin p) : Convex ℝ (C t) := (hC t).convex
  have hF_poly (t : Fin p) : TauCeti.IsConvexPolyhedron (F t) := by
    dsimp only [F]
    rw [constrainedLSOptSet_eq_polyhedralLeastSquaresOptSet]
    exact TauCeti.isConvexPolyhedron_polyhedralLeastSquaresOptSet (hC t)
  have hF_closed (t : Fin p) : IsClosed (F t) := (hF_poly t).isClosed
  have hΩ_closed : IsClosed Ω := isClosed_iInter hF_closed
  obtain ⟨δ_fam, hδ_fam_pos, hfam_reg⟩ :=
    exists_linearlyRegularFamily_hilbert_polyhedral hF_poly hne
  have hne_t (t : Fin p) : (F t).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, Set.mem_iInter.mp hz t⟩
  choose δ_t hδ_t_pos hop_t using fun t : Fin p ↦
    isLinearlyRegularOp_psirtOp_of_isConvexPolyhedron (hC t) (hM t) (A t) (b t) hε (hne_t t)
  let δ_op : ℝ := Finset.univ.sup' Finset.univ_nonempty δ_t
  have hδ_op_pos : 0 < δ_op :=
    (hδ_t_pos 0).trans_le (Finset.le_sup' δ_t (Finset.mem_univ 0))
  have hstep_sqne (k : ℕ) : IsStronglyQuasiNonexpansive (ε / 2) (pbimStep C M A b lam k) := by
    rw [pbimStep_def]
    exact isStronglyQuasiNonexpansive_psirtOp (hC_ne _) (hC_closed _) (hC_conv _) _ _ _ hε
      (hlam k)
  have hstep_fix (k : ℕ) : Ω ⊆ Function.fixedPoints (pbimStep C M A b lam k) := by
    intro z hz
    have hlam0 : 0 < lam k := lt_of_lt_of_le hε.1 (hlam k).1
    rw [fixedPoints_pbimStep_eq hC_ne hC_closed hC_conv hM A b lam hlam0]
    exact Set.mem_iInter.mp hz (cyclicControl p k)
  have hfejer : Metric.IsFejerMonotone Ω x := by
    rw [Metric.isFejerMonotone_iff]
    intro z hz k
    have hineq := (isStronglyQuasiNonexpansive_iff.mp (hstep_sqne k)) (x k) z (hstep_fix k hz)
    have hnn : 0 ≤ (ε / 2) * ‖x k - pbimStep C M A b lam k (x k)‖ ^ 2 :=
      mul_nonneg (by linarith [hε.1]) (sq_nonneg _)
    have hsq : ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
      dsimp only [x] at hineq ⊢
      rw [pbimSeq_succ]
      linarith
    rw [dist_eq_norm, dist_eq_norm]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  let ρ : ℝ := ε / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [hε.1]
  let M_const : ℝ := δ_fam ^ 2 * (δ_op + 1) ^ 2 * ((p : ℝ) + 1) + ρ
  have hM_pos : 0 < M_const := by dsimp only [M_const]; positivity
  have hρ_lt_M : ρ < M_const := by
    dsimp only [M_const]
    linarith [show 0 < δ_fam ^ 2 * (δ_op + 1) ^ 2 * ((p : ℝ) + 1) by positivity]
  let μ_sq : ℝ := 1 - ρ / M_const
  have hμ_sq_pos : 0 < μ_sq := by
    dsimp only [μ_sq]
    rw [sub_pos, div_lt_one hM_pos]
    exact hρ_lt_M
  have hμ_sq_lt : μ_sq < 1 := by
    dsimp only [μ_sq]
    linarith [div_pos hρ_pos hM_pos]
  let μ : ℝ := Real.sqrt μ_sq
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hμ_sq_pos
  have hμ_lt : μ < 1 := by
    calc μ = Real.sqrt μ_sq := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hμ_sq_pos.le hμ_sq_lt
      _ = 1 := Real.sqrt_one
  have hcyc_spec := (isAlmostCyclicControl_iff.mp (isAlmostCyclicControl_cyclicControl p)).2
  have hblock_contr (k₀ : ℕ) :
      Metric.infDist (x (k₀ + (p + 1))) Ω ≤ μ * Metric.infDist (x k₀) Ω := by
    let R_sum : ℝ := ∑ s ∈ Finset.range (p + 1), ‖x (k₀ + s + 1) - x (k₀ + s)‖
    let R_sq : ℝ := ∑ s ∈ Finset.range (p + 1), ‖x (k₀ + s + 1) - x (k₀ + s)‖ ^ 2
    have hR_cs : R_sum ^ 2 ≤ ((p : ℝ) + 1) * R_sq := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (p + 1))
        (f := fun s ↦ ‖x (k₀ + s + 1) - x (k₀ + s)‖)
      simpa only [R_sum, R_sq, Finset.card_range, Nat.cast_add, Nat.cast_one] using hcs
    have hinf_walk (t : Fin p) : Metric.infDist (x k₀) (F t) ≤ (δ_op + 1) * R_sum := by
      obtain ⟨j, hj_mem, hj_cyc⟩ := hcyc_spec k₀ t
      have hj_bounds := Finset.mem_Icc.mp hj_mem
      have hj_sub : j - k₀ < p + 1 := by omega
      have hj_eq : k₀ + (j - k₀) = j := Nat.add_sub_cancel' (by omega)
      have hop_j := hop_t t (lam j) (hlam j)
      have hlam0 : 0 < lam j := lt_of_lt_of_le hε.1 (hlam j).1
      have hinf_xj : Metric.infDist (x j) (F t) ≤ δ_op * ‖x (j + 1) - x j‖ := by
        have hreg := (isLinearlyRegularOp_iff.mp hop_j).2.2 (x j)
        rw [fixedPoints_psirtOp_eq_constrainedLSOptSet (hC_ne t) (hC_closed t) (hC_conv t)
          (hM t) (A t) (b t) hlam0] at hreg
        have hstep_j : pbimStep C M A b lam j (x j) =
            psirtOp (C t) (M t) (A t) (b t) (lam j) (x j) := by
          rw [pbimStep_apply, hj_cyc]
        have hx_succ : x (j + 1) = psirtOp (C t) (M t) (A t) (b t) (lam j) (x j) := by
          dsimp only [x]
          rw [pbimSeq_succ, hstep_j]
        rw [← hx_succ] at hreg
        exact hreg.trans (mul_le_mul_of_nonneg_right
          (Finset.le_sup' δ_t (Finset.mem_univ t)) (norm_nonneg _))
      have hstep_le : ‖x (j + 1) - x j‖ ≤ R_sum := by
        have hmem_r : j - k₀ ∈ Finset.range (p + 1) := Finset.mem_range.mpr hj_sub
        have hsingle := Finset.single_le_sum
          (fun s _ ↦ norm_nonneg (x (k₀ + s + 1) - x (k₀ + s))) hmem_r
        simpa only [hj_eq] using hsingle
      have hwalk_le : dist (x k₀) (x j) ≤ R_sum := by
        rw [dist_eq_norm, norm_sub_rev]
        have hwalk := norm_walk_sub_le x k₀ (j - k₀)
        rw [hj_eq] at hwalk
        refine hwalk.trans
          (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _)
        intro s hs
        rw [Finset.mem_range] at hs ⊢
        omega
      calc Metric.infDist (x k₀) (F t)
          ≤ Metric.infDist (x j) (F t) + dist (x k₀) (x j) :=
            Metric.infDist_le_infDist_add_dist
        _ ≤ δ_op * ‖x (j + 1) - x j‖ + R_sum := add_le_add hinf_xj hwalk_le
        _ ≤ δ_op * R_sum + R_sum :=
            add_le_add (mul_le_mul_of_nonneg_left hstep_le hδ_op_pos.le) le_rfl
        _ = (δ_op + 1) * R_sum := by ring
    have hinf_k0 : Metric.infDist (x k₀) Ω ≤ δ_fam * ((δ_op + 1) * R_sum) := by
      have hfam := (isLinearlyRegularFamily_iff.mp hfam_reg).2.2 (x k₀)
      refine hfam.trans (mul_le_mul_of_nonneg_left ?_ hδ_fam_pos.le)
      exact Finset.sup'_le _ _ fun t _ ↦ hinf_walk t
    have hinf_sq_M : Metric.infDist (x k₀) Ω ^ 2 ≤ M_const * R_sq := by
      have h1 : Metric.infDist (x k₀) Ω ^ 2 ≤ (δ_fam * ((δ_op + 1) * R_sum)) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hinf_k0 2
      have h2 : (δ_fam * ((δ_op + 1) * R_sum)) ^ 2 =
          δ_fam ^ 2 * (δ_op + 1) ^ 2 * R_sum ^ 2 := by ring
      have h3 : δ_fam ^ 2 * (δ_op + 1) ^ 2 * R_sum ^ 2 ≤
          δ_fam ^ 2 * (δ_op + 1) ^ 2 * (((p : ℝ) + 1) * R_sq) :=
        mul_le_mul_of_nonneg_left hR_cs (by positivity)
      have hR_sq_nn : 0 ≤ R_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hM_le : δ_fam ^ 2 * (δ_op + 1) ^ 2 * ((p : ℝ) + 1) ≤ M_const := by
        dsimp only [M_const]
        linarith
      calc Metric.infDist (x k₀) Ω ^ 2
          ≤ δ_fam ^ 2 * (δ_op + 1) ^ 2 * (((p : ℝ) + 1) * R_sq) := by linarith
        _ = (δ_fam ^ 2 * (δ_op + 1) ^ 2 * ((p : ℝ) + 1)) * R_sq := by ring
        _ ≤ M_const * R_sq := mul_le_mul_of_nonneg_right hM_le hR_sq_nn
    have htele (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ Ω) :
        ‖x (k₀ + (p + 1)) - z‖ ^ 2 + ρ * R_sq ≤ ‖x k₀ - z‖ ^ 2 := by
      have hstep (s : ℕ) :
          ρ * ‖x (k₀ + s + 1) - x (k₀ + s)‖ ^ 2 ≤
            ‖x (k₀ + s) - z‖ ^ 2 - ‖x (k₀ + s + 1) - z‖ ^ 2 := by
        have hineq := (isStronglyQuasiNonexpansive_iff.mp (hstep_sqne (k₀ + s)))
          (x (k₀ + s)) z (hstep_fix (k₀ + s) hz)
        dsimp only [x] at hineq ⊢
        rw [← pbimSeq_succ C M A b lam x₀ (k₀ + s),
          norm_sub_rev (pbimSeq C M A b lam x₀ (k₀ + s))
            (pbimSeq C M A b lam x₀ (k₀ + s + 1))] at hineq
        dsimp only [ρ]
        linarith
      have hsum :
          ρ * R_sq ≤ ∑ s ∈ Finset.range (p + 1),
            (‖x (k₀ + s) - z‖ ^ 2 - ‖x (k₀ + s + 1) - z‖ ^ 2) := by
        have hmul : ρ * R_sq =
            ∑ s ∈ Finset.range (p + 1), ρ * ‖x (k₀ + s + 1) - x (k₀ + s)‖ ^ 2 := by
          dsimp only [R_sq]
          exact Finset.mul_sum _ _ _
        rw [hmul]
        exact Finset.sum_le_sum fun s _ ↦ hstep s
      have hts := Finset.sum_range_sub' (fun s ↦ ‖x (k₀ + s) - z‖ ^ 2) (p + 1)
      simp only [Nat.add_zero] at hts
      have hts' :
          ∑ s ∈ Finset.range (p + 1), (‖x (k₀ + s) - z‖ ^ 2 - ‖x (k₀ + s + 1) - z‖ ^ 2) =
            ‖x k₀ - z‖ ^ 2 - ‖x (k₀ + (p + 1)) - z‖ ^ 2 := by
        simpa only [Nat.add_assoc] using hts
      rw [hts'] at hsum
      linarith
    have hforall_z : ∀ z ∈ Ω,
        Metric.infDist (x (k₀ + (p + 1))) Ω ^ 2 + (ρ / M_const) * Metric.infDist (x k₀) Ω ^ 2 ≤
          dist (x k₀) z ^ 2 := by
      intro z hz
      have hL : Metric.infDist (x (k₀ + (p + 1))) Ω ^ 2 ≤ ‖x (k₀ + (p + 1)) - z‖ ^ 2 := by
        refine pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hz
      have hR : (ρ / M_const) * Metric.infDist (x k₀) Ω ^ 2 ≤ ρ * R_sq := by
        calc (ρ / M_const) * Metric.infDist (x k₀) Ω ^ 2
            ≤ (ρ / M_const) * (M_const * R_sq) :=
              mul_le_mul_of_nonneg_left hinf_sq_M (div_nonneg hρ_pos.le hM_pos.le)
          _ = ρ * R_sq := by field_simp [hM_pos.ne']
      rw [dist_eq_norm]
      linarith [htele z hz]
    have hsqrt_le :
        Real.sqrt (Metric.infDist (x (k₀ + (p + 1))) Ω ^ 2 +
            (ρ / M_const) * Metric.infDist (x k₀) Ω ^ 2) ≤
          Metric.infDist (x k₀) Ω := by
      refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
      have hsq : Real.sqrt (Metric.infDist (x (k₀ + (p + 1))) Ω ^ 2 +
          (ρ / M_const) * Metric.infDist (x k₀) Ω ^ 2) ≤ Real.sqrt (dist (x k₀) z ^ 2) :=
        Real.sqrt_le_sqrt (hforall_z z hz)
      rwa [Real.sqrt_sq dist_nonneg] at hsq
    have hsq_le :
        Metric.infDist (x (k₀ + (p + 1))) Ω ^ 2 + (ρ / M_const) * Metric.infDist (x k₀) Ω ^ 2 ≤
          Metric.infDist (x k₀) Ω ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hinf_sq_le :
        Metric.infDist (x (k₀ + (p + 1))) Ω ^ 2 ≤ μ_sq * Metric.infDist (x k₀) Ω ^ 2 := by
      dsimp only [μ_sq]
      linarith
    calc Metric.infDist (x (k₀ + (p + 1))) Ω
        = Real.sqrt (Metric.infDist (x (k₀ + (p + 1))) Ω ^ 2) :=
          (Real.sqrt_sq Metric.infDist_nonneg).symm
      _ ≤ Real.sqrt (μ_sq * Metric.infDist (x k₀) Ω ^ 2) := Real.sqrt_le_sqrt hinf_sq_le
      _ = μ * Metric.infDist (x k₀) Ω := by
          rw [Real.sqrt_mul hμ_sq_pos.le, Real.sqrt_sq Metric.infDist_nonneg]
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ x (m * (p + 1))
  have hy_fejer : Metric.IsFejerMonotone Ω y := by
    rw [Metric.isFejerMonotone_iff]
    intro z hz m
    exact hfejer.dist_le_of_le hz (Nat.mul_le_mul_right (p + 1) (Nat.le_succ m))
  have hy_contr : ∀ m ≥ 0, Metric.infDist (y (m + 1)) Ω ≤ μ * Metric.infDist (y m) Ω := by
    intro m _
    dsimp only [y]
    rw [Nat.add_mul, one_mul]
    exact hblock_contr (m * (p + 1))
  obtain ⟨xStar, hxStar_mem, -, hy_bound⟩ :=
    hy_fejer.exists_mem_and_dist_le_two_mul_pow hne hΩ_closed hμ_pos.le hμ_lt hy_contr
  let r : ℝ := μ ^ (1 / ((p : ℝ) + 1))
  have hr_nn : 0 ≤ r := (Real.rpow_pos_of_pos hμ_pos _).le
  have hr_lt : r < 1 := Real.rpow_lt_one hμ_pos.le hμ_lt (by positivity)
  let c : ℝ := 2 * μ⁻¹ * Metric.infDist x₀ Ω
  have hc_nn : 0 ≤ c :=
    mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hμ_pos.le)) Metric.infDist_nonneg
  refine ⟨xStar, hxStar_mem, c, hc_nn, r, ⟨hr_nn, hr_lt⟩, fun k ↦ ?_⟩
  let q : ℕ := k / (p + 1)
  have hq_le : q * (p + 1) ≤ k := Nat.div_mul_le_self k (p + 1)
  have hk_lt : k < (q + 1) * (p + 1) := by
    rw [Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (Nat.succ_pos p)
  have h1 : ‖x k - xStar‖ ≤ dist (y q) xStar := by
    rw [← dist_eq_norm]
    exact hfejer.dist_le_of_le hxStar_mem hq_le
  have h2 : dist (y q) xStar ≤ 2 * μ ^ q * Metric.infDist x₀ Ω := by
    have hb := hy_bound q (Nat.zero_le q)
    dsimp only [y, x] at hb
    simpa only [Nat.sub_zero, zero_mul, pbimSeq_zero] using hb
  have hexp_le : (k : ℝ) / ((p : ℝ) + 1) ≤ ((q + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hk_lt.le
  have hpow_le : μ ^ (q + 1) ≤ r ^ k := by
    have hpow_r : r ^ k = μ ^ ((k : ℝ) / ((p : ℝ) + 1)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast (μ ^ (1 / ((p : ℝ) + 1))) k, ← Real.rpow_mul hμ_pos.le,
        one_div_mul_eq_div]
    rw [hpow_r, ← Real.rpow_natCast μ (q + 1)]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ_lt.le hexp_le
  have hμ_pow_q : μ ^ q = μ⁻¹ * μ ^ (q + 1) := by
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
  calc ‖x k - xStar‖ ≤ dist (y q) xStar := h1
    _ ≤ 2 * μ ^ q * Metric.infDist x₀ Ω := h2
    _ = (2 * μ⁻¹ * Metric.infDist x₀ Ω) * μ ^ (q + 1) := by rw [hμ_pow_q]; ring
    _ ≤ c * r ^ k := mul_le_mul_of_nonneg_left hpow_le hc_nn

end PBIMLinearConvergence

end Papers.arxiv_2111_00344

