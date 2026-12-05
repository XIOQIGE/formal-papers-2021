module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Coefficient Fields and Operator-Weighted Sobolev Spaces

This module formalizes the coefficient fields, matrix square roots, and operator-weighted
Sobolev spaces `W^{L,q}(Q)` and `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)` for second-order
divergence-form semilinear elliptic partial differential inequalities on `\mathbb{R}^n`
(`arXiv:2106.08866v1`).

## Main declarations

* `Papers.arxiv_2106_08866.E`: ambient `n`-dimensional Euclidean space `\mathbb{R}^n`.
* `Papers.arxiv_2106_08866.IsNonnegEllipticCoeff`: symmetric, measurable, locally bounded,
  almost-everywhere nonnegative-definite matrix coefficient fields `a : \mathbb{R}^n \to
  \mathbb{R}^{n \times n}`.
* `Papers.arxiv_2106_08866.sqrtCoeff`: symmetric positive-semidefinite matrix square root
  `a(x)^{1/2}` via continuous functional calculus, with measurability, local boundedness, and
  quadratic-form factorization.
* `Papers.arxiv_2106_08866.PreWLq`, `Papers.arxiv_2106_08866.WLq`,
  `Papers.arxiv_2106_08866.WLqLoc`: operator-weighted Sobolev spaces `W^{L,q}(Q)` and
  `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)` with value and weighted-gradient maps, restriction
  operators, and smooth embeddings.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Section 1 (Definitions 1--2).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2106_08866

/-! ### Ambient space and nonnegative elliptic coefficients -/

/-- The ambient `n`-dimensional real Euclidean space `\mathbb{R}^n`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A matrix-valued coefficient field `a : \mathbb{R}^n \to \mathbb{R}^{n \times n}` satisfies the
nonnegative ellipticity hypotheses of Section 1 if its entries are measurable and locally bounded,
`a(x)` is symmetric everywhere, and the associated quadratic form is nonnegative definite almost
everywhere. -/
structure IsNonnegEllipticCoeff {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Lebesgue measurability of the coefficient matrix field. -/
  aestronglyMeasurable : AEStronglyMeasurable a volume
  /-- Local boundedness of all matrix entries on compact subsets. -/
  locallyBounded :
    ∀ K : Set (E n), IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ∀ i j : Fin n, |a x i j| ≤ M
  /-- Pointwise symmetry of the coefficient matrices. -/
  isSymm : ∀ x : E n, (a x).IsSymm
  /-- Almost-everywhere nonnegative definiteness of the quadratic form. -/
  quadForm_nonneg :
    ∀ᵐ x ∂volume, ∀ ξ : E n, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j

/-- Equivalence unfolding `IsNonnegEllipticCoeff`. -/
theorem isNonnegEllipticCoeff_iff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ} :
    IsNonnegEllipticCoeff a ↔ AEStronglyMeasurable a volume ∧
      (∀ K : Set (E n), IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ∀ i j : Fin n, |a x i j| ≤ M) ∧
      (∀ x : E n, (a x).IsSymm) ∧
      (∀ᵐ x ∂volume, ∀ ξ : E n, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Definitional equality unfolding `IsNonnegEllipticCoeff`. -/
theorem isNonnegEllipticCoeff_def {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ} :
    IsNonnegEllipticCoeff a = (AEStronglyMeasurable a volume ∧
      (∀ K : Set (E n), IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ∀ i j : Fin n, |a x i j| ≤ M) ∧
      (∀ x : E n, (a x).IsSymm) ∧
      (∀ᵐ x ∂volume, ∀ ξ : E n, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j)) :=
  propext isNonnegEllipticCoeff_iff

/-- The constant identity matrix field `x \mapsto I_n` (corresponding to the Laplacian) satisfies
`IsNonnegEllipticCoeff`. -/
theorem isNonnegEllipticCoeff_id (n : ℕ) :
    IsNonnegEllipticCoeff (fun _ : E n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) where
  aestronglyMeasurable := aestronglyMeasurable_const
  locallyBounded _ _ := ⟨1, fun _ _ i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]⟩
  isSymm _ := Matrix.isSymm_one
  quadForm_nonneg := Eventually.of_forall fun _ ξ ↦ by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)

/-- A scalar multiple `x \mapsto c(x) I_n` of the identity matrix satisfies `IsNonnegEllipticCoeff`
whenever `c` is measurable, locally bounded, and nonnegative almost everywhere. -/
theorem isNonnegEllipticCoeff_smul_id {n : ℕ} {c : E n → ℝ}
    (hc_meas : AEStronglyMeasurable c volume)
    (hc_bdd : ∀ K : Set (E n), IsCompact K → ∃ M : ℝ, ∀ x ∈ K, |c x| ≤ M)
    (hc_nonneg : ∀ᵐ x ∂volume, 0 ≤ c x) :
    IsNonnegEllipticCoeff (fun x ↦ c x • (1 : Matrix (Fin n) (Fin n) ℝ)) where
  aestronglyMeasurable := hc_meas.smul aestronglyMeasurable_const
  locallyBounded K hK := by
    obtain ⟨M, hM⟩ := hc_bdd K hK
    refine ⟨M, fun x hx i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simpa using hM x hx
    · simpa [Matrix.one_apply_ne hij] using (abs_nonneg (c x)).trans (hM x hx)
  isSymm x := Matrix.isSymm_one.smul (c x)
  quadForm_nonneg := hc_nonneg.mono fun x hx ξ ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsum : (∑ i : Fin n, c x * ξ i * ξ i) = c x * ∑ i : Fin n, ξ i * ξ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; exact mul_nonneg hx (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i))

/-- A continuous nonnegative scalar multiple `x \mapsto c(x) I_n` satisfies
`IsNonnegEllipticCoeff`. -/
theorem isNonnegEllipticCoeff_smul_id_of_continuous {n : ℕ} {c : E n → ℝ}
    (hc_cont : Continuous c) (hc_nonneg : ∀ x : E n, 0 ≤ c x) :
    IsNonnegEllipticCoeff (fun x ↦ c x • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  isNonnegEllipticCoeff_smul_id hc_cont.aestronglyMeasurable
    (fun _ hK ↦ hK.exists_bound_of_continuousOn hc_cont.continuousOn)
    (Eventually.of_forall hc_nonneg)

/-! ### Matrix square root via continuous functional calculus -/

/-- The symmetric positive-semidefinite matrix square root `a(x)^{1/2}` defined via continuous
functional calculus. -/
@[expose] def sqrtCoeff {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (a x)

open scoped Matrix.Norms.L2Operator in
/-- If `a` is a nonnegative elliptic coefficient field, then `sqrtCoeff a` is Lebesgue
measurable. -/
theorem aestronglyMeasurable_sqrtCoeff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) : AEStronglyMeasurable (sqrtCoeff a) volume := by
  have hmeas : Measurable (CFC.sqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
    classical
    have hpiece : (CFC.sqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
        {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef}.piecewise
          (cfc (fun r : ℝ ↦ Real.sqrt r)) 0 := by
      ext1 A
      by_cases hA : A.PosSemidef
      · have hmem : A ∈ {B : Matrix (Fin n) (Fin n) ℝ | B.PosSemidef} := hA
        rw [Set.piecewise_eq_of_mem _ _ _ hmem, CFC.sqrt_eq_cfc,
          cfc_nnreal_eq_real _ A (Matrix.nonneg_iff_posSemidef.2 hA)]
        congr 1; ext r; rcases le_total 0 r with hr | hr <;> simp [hr, Real.sqrt_eq_zero_of_nonpos]
      · have hnmem : A ∉ {B : Matrix (Fin n) (Fin n) ℝ | B.PosSemidef} := hA
        rw [Set.piecewise_eq_of_notMem _ _ _ hnmem, Pi.zero_apply]
        exact CFC.sqrt_of_not_nonneg (fun h ↦ hA (Matrix.nonneg_iff_posSemidef.1 h))
    rw [hpiece]
    exact Measurable.piecewise isClosed_setOfPred_posSemidef.measurableSet
      (TauCeti.measurable_matrix_cfc Real.continuous_sqrt) measurable_const
  exact (hmeas.comp_aemeasurable ha.aestronglyMeasurable.aemeasurable).aestronglyMeasurable

open scoped Matrix.Norms.L2Operator in
/-- If `a` is a nonnegative elliptic coefficient field, then `sqrtCoeff a` is bounded on every
compact subset of `\mathbb{R}^n`. -/
theorem locallyBounded_sqrtCoeff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) :
    ∀ K : Set (E n), IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ∀ i j : Fin n, |sqrtCoeff a x i j| ≤ M := by
  classical
  intro K hK; obtain ⟨M₀, hM₀⟩ := ha.locallyBounded K hK
  set M₁ : ℝ := max M₀ 0; have hM₁_nonneg : 0 ≤ M₁ := le_max_right M₀ 0
  refine ⟨Real.sqrt ((Fintype.card (Fin n) : ℝ) * M₁), fun x hx i j ↦ ?_⟩
  have hA_op : ‖a x‖ ≤ (Fintype.card (Fin n) : ℝ) * M₁ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) v‖ ^ 2 ≤
        ((Fintype.card (Fin n) : ℝ) * M₁ * ‖v‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanCLM_apply_apply, Real.norm_eq_abs,
        sq_abs]
      have hrow : ∀ k : Fin n,
          (∑ l : Fin n, a x k l * v l) ^ 2 ≤ (Fintype.card (Fin n) : ℝ) * M₁ ^ 2 * ‖v‖ ^ 2 :=
        fun k ↦ by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun l ↦ a x k l) (fun l ↦ v l)
          have ha_k : ∑ l : Fin n, a x k l ^ 2 ≤ (Fintype.card (Fin n) : ℝ) * M₁ ^ 2 :=
            calc ∑ l : Fin n, a x k l ^ 2
                ≤ ∑ _l : Fin n, M₁ ^ 2 := Finset.sum_le_sum fun l _ ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) ((hM₀ x hx k l).trans (le_max_left _ _)) 2
              _ = (Fintype.card (Fin n) : ℝ) * M₁ ^ 2 := by simp
          have hv_sq : ∑ l : Fin n, v l ^ 2 = ‖v‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
          rw [hv_sq] at hcs; exact hcs.trans (mul_le_mul_of_nonneg_right ha_k (sq_nonneg _))
      exact (Finset.sum_le_sum fun k _ ↦ hrow k).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
    exact le_of_sq_le_sq hsq (by positivity)
  have hS_op : ‖sqrtCoeff a x‖ ≤ Real.sqrt ((Fintype.card (Fin n) : ℝ) * M₁) := by
    unfold sqrtCoeff
    by_cases hnonneg : 0 ≤ a x
    · have hS_herm : Matrix.conjTranspose (CFC.sqrt (a x)) = CFC.sqrt (a x) :=
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (a x))).isHermitian.eq
      have hnorm_sq : ‖CFC.sqrt (a x)‖ ^ 2 ≤ (Fintype.card (Fin n) : ℝ) * M₁ := by
        rw [sq, ← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, hS_herm,
          CFC.sqrt_mul_sqrt_self (a x) hnonneg]
        exact hA_op
      exact Real.le_sqrt_of_sq_le hnorm_sq
    · rw [CFC.sqrt_of_not_nonneg hnonneg, norm_zero]; exact Real.sqrt_nonneg _
  exact (Matrix.norm_apply_le_l2_opNorm (sqrtCoeff a x) i j).trans hS_op

/-- For almost every `x \in \mathbb{R}^n`, the Euclidean operator of `sqrtCoeff a x` factors the
quadratic form of `a(x)`. -/
theorem inner_toEuclideanCLM_sqrtCoeff_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) :
    ∀ᵐ x ∂volume, ∀ η ξ : E n,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) η,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) ξ⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, a x i j * η i * ξ j := by
  refine ha.quadForm_nonneg.mono fun x hx η ξ ↦ ?_
  have hAx_herm : (a x).IsHermitian := by
    change Matrix.conjTranspose (a x) = a x
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact ha.isSymm x
  have hpsd : (a x).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hAx_herm, fun v ↦ ?_⟩
    let ζ : E n := (WithLp.equiv 2 (Fin n → ℝ)).symm v
    have hdot : dotProduct (star v) (Matrix.mulVec (a x) v) =
        ∑ i : Fin n, ∑ j : Fin n, a x i j * ζ i * ζ j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        change v i * (a x i j * v j) = a x i j * v i * v j; ring
    rw [hdot]; exact hx ζ
  set S : Matrix (Fin n) (Fin n) ℝ := sqrtCoeff a x
  have hS_symm : S.IsSymm := by
    change Matrix.transpose S = S; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (a x))).isHermitian.eq
  have hS_sq : S * S = a x := CFC.sqrt_mul_sqrt_self (a x) (Matrix.nonneg_iff_posSemidef.2 hpsd)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Matrix.toEuclideanCLM_apply_apply]
  calc ∑ k : Fin n, (∑ j : Fin n, S k j * ξ j) * (∑ i : Fin n, S k i * η i)
      = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (S k i * S k j) * η i * ξ j :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul, Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, S i k * S k j) * η i * ξ j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hS_symm.apply i k]
    _ = ∑ i : Fin n, ∑ j : Fin n, a x i j * η i * ξ j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← Matrix.mul_apply, hS_sq]

/-- For almost every `x \in \mathbb{R}^n`, `‖a(x)^{1/2} \xi‖^2 = \sum_{i,j} a_{ij}(x) \xi_i \xi_j`
for all `\xi \in \mathbb{R}^n`. -/
theorem norm_sq_toEuclideanCLM_sqrtCoeff_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) : ∀ᵐ x ∂volume, ∀ ξ : E n,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) ξ‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j :=
  (inner_toEuclideanCLM_sqrtCoeff_ae ha).mono fun x hx ξ ↦ by
    rw [← real_inner_self_eq_norm_sq, hx ξ ξ]

/-! ### Operator-weighted Sobolev spaces `W^{L,q}(Q)` and `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)` -/

/-- The exponent `\hat{q} = \max\{1, q\}` used in the `W^{L,q}` norm. -/
@[expose] def qHat (q : ℝ) : ℝ := max 1 q

/-- The extended nonnegative real exponent `\hat{q} = \max\{1, q\}`. -/
@[expose] def qHatENN (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal (qHat q)

theorem qHat_def (q : ℝ) : qHat q = max 1 q := rfl
theorem qHatENN_def (q : ℝ) : qHatENN q = ENNReal.ofReal (qHat q) := rfl
@[simp] theorem qHatENN_of_one_le {q : ℝ} (hq : 1 ≤ q) : qHatENN q = ENNReal.ofReal q := by
  rw [qHatENN_def, qHat_def, max_eq_right hq]
@[simp] theorem qHatENN_of_le_one {q : ℝ} (hq : q ≤ 1) : qHatENN q = 1 := by
  rw [qHatENN_def, qHat_def, max_eq_left hq, ENNReal.ofReal_one]
@[simp] theorem one_le_qHat (q : ℝ) : 1 ≤ qHat q := le_max_left 1 q
@[simp] theorem qHat_pos (q : ℝ) : 0 < qHat q := lt_of_lt_of_le zero_lt_one (one_le_qHat q)
@[simp] theorem le_qHat (q : ℝ) : q ≤ qHat q := le_max_right 1 q
@[simp] theorem toReal_qHatENN (q : ℝ) : (qHatENN q).toReal = qHat q :=
  ENNReal.toReal_ofReal (qHat_pos q).le
@[simp] theorem qHatENN_ne_top (q : ℝ) : qHatENN q ≠ ⊤ := ENNReal.ofReal_ne_top
@[simp] theorem one_le_qHatENN (q : ℝ) : 1 ≤ qHatENN q := ENNReal.one_le_ofReal.2 (one_le_qHat q)

instance instFactOneLeQHatENN (q : ℝ) : Fact (1 ≤ qHatENN q) := ⟨one_le_qHatENN q⟩

/-- The coordinate gradient vector `(\partial_1 f(x), \dots, \partial_n f(x)) \in \mathbb{R}^n`. -/
@[expose] def gradVec {n : ℕ} (f : E n → ℝ) (x : E n) : E n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ fderiv ℝ f x (EuclideanSpace.single i 1)

@[simp] theorem gradVec_apply {n : ℕ} (f : E n → ℝ) (x : E n) (i : Fin n) :
    gradVec f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

@[simp] theorem gradVec_const {n : ℕ} (c : ℝ) (x : E n) :
    gradVec (fun _ : E n ↦ c) x = 0 := by ext i; simp

private theorem gradVec_add {n : ℕ} {f g : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradVec (f + g) x = gradVec f x + gradVec g x := by ext i; simp [fderiv_add hf hg]

private theorem gradVec_smul {n : ℕ} (c : ℝ) {f : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) : gradVec (c • f) x = c • gradVec f x := by
  ext i; simp [fderiv_const_smul hf c]

private theorem gradVec_zero {n : ℕ} (x : E n) : gradVec (0 : E n → ℝ) x = 0 := by ext i; simp

private theorem gradVec_eq_of_eqOn {n : ℕ} {Q : Opens (E n)} {f g : E n → ℝ}
    (hfg : Set.EqOn f g Q) {x : E n} (hx : x ∈ Q) : gradVec f x = gradVec g x := by
  ext i
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.2 ⟨Q, Q.isOpen.mem_nhds hx, hfg⟩
  simp [hev.fderiv_eq]

private theorem measurable_gradVec {n : ℕ} (f : E n → ℝ) : Measurable (gradVec f) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ measurable_fderiv_apply_const ℝ f (EuclideanSpace.single i 1))

/-- The weighted gradient vector `a(x)^{1/2} \nabla f(x) \in \mathbb{R}^n`. -/
@[expose] def weightedGradFun {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (f : E n → ℝ) (x : E n) : E n :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec f x)

theorem weightedGradFun_def {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (f : E n → ℝ) (x : E n) :
    weightedGradFun a f x = Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec f x) := rfl

@[simp] theorem weightedGradFun_const {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : E n) : weightedGradFun a (fun _ : E n ↦ c) x = 0 := by
  rw [weightedGradFun_def, gradVec_const, map_zero]

/-- The quadratic energy density `\sum_{i,j} a_{ij}(x) \partial_i f(x) \partial_j f(x)`. -/
@[expose] def energyDensity {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (f : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
      (fderiv ℝ f x (EuclideanSpace.single j 1))

theorem energyDensity_def {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (f : E n → ℝ) (x : E n) :
    energyDensity a f x = ∑ i : Fin n, ∑ j : Fin n,
      a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
        (fderiv ℝ f x (EuclideanSpace.single j 1)) := rfl

private theorem weightedGradFun_add {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    weightedGradFun a (f + g) x = weightedGradFun a f x + weightedGradFun a g x := by
  simp [weightedGradFun, gradVec_add hf hg, map_add]

private theorem weightedGradFun_smul {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) {f : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x) :
    weightedGradFun a (c • f) x = c • weightedGradFun a f x := by
  simp [weightedGradFun, gradVec_smul c hf, map_smul]

private theorem weightedGradFun_zero {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    weightedGradFun a 0 x = 0 := by simp [weightedGradFun, gradVec_zero]

private theorem weightedGradFun_eq_of_eqOn {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    {Q : Opens (E n)} {f g : E n → ℝ} (hfg : Set.EqOn f g Q) {x : E n} (hx : x ∈ Q) :
    weightedGradFun a f x = weightedGradFun a g x := by
  simp [weightedGradFun, gradVec_eq_of_eqOn hfg hx]

private theorem norm_sq_weightedGradFun_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (f : E n → ℝ) :
    ∀ᵐ x ∂volume, ‖weightedGradFun a f x‖ ^ 2 = energyDensity a f x :=
  (norm_sq_toEuclideanCLM_sqrtCoeff_ae ha).mono fun x hx ↦ hx (gradVec f x)

/-- If `a` is a nonnegative elliptic coefficient field, then `weightedGradFun a f` is Lebesgue
measurable for every `f : \mathbb{R}^n \to \mathbb{R}`. -/
theorem aestronglyMeasurable_weightedGradFun {n : ℕ}
    {a : E n → Matrix (Fin n) (Fin n) ℝ} (ha : IsNonnegEllipticCoeff a) (f : E n → ℝ) :
    AEStronglyMeasurable (weightedGradFun a f) volume := by
  have hsqrt : AEStronglyMeasurable (sqrtCoeff a) volume := aestronglyMeasurable_sqrtCoeff ha
  have hgrad : Measurable (gradVec f) := measurable_gradVec f
  have hcoord : ∀ i : Fin n, AEStronglyMeasurable
      (fun x ↦ ∑ j : Fin n, sqrtCoeff a x i j * gradVec f x j) volume := fun i ↦ by
    rw [show (fun x ↦ ∑ j : Fin n, sqrtCoeff a x i j * gradVec f x j) =
        ∑ j : Fin n, fun x ↦ sqrtCoeff a x i j * gradVec f x j from by ext x; simp]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
      ((continuous_apply j |>.comp (continuous_apply i)).comp_aestronglyMeasurable hsqrt).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.comp
          hgrad).aestronglyMeasurable
  have hsum : AEStronglyMeasurable
      (fun x ↦ ∑ i : Fin n, (∑ j : Fin n, sqrtCoeff a x i j * gradVec f x j) •
        EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)) volume := by
    rw [show (fun x ↦ ∑ i : Fin n, (∑ j : Fin n, sqrtCoeff a x i j * gradVec f x j) •
        EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)) =
        ∑ i : Fin n, (fun x ↦ ∑ j : Fin n, sqrtCoeff a x i j * gradVec f x j) •
          (fun _ : E n ↦ EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)) from by ext x k; simp]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (hcoord i).smul aestronglyMeasurable_const
  refine hsum.congr (Eventually.of_forall fun x ↦ ?_)
  ext k
  have hL : (∑ i : Fin n, (∑ j : Fin n, sqrtCoeff a x i j * gradVec f x j) •
      EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)) k =
      ∑ i : Fin n, (∑ j : Fin n, sqrtCoeff a x i j * gradVec f x j) *
        (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hR : weightedGradFun a f x k = ∑ j : Fin n, sqrtCoeff a x k j * gradVec f x j := by
    rw [weightedGradFun, Matrix.toEuclideanCLM_apply_apply]
  rw [hL, hR, Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  rw [Pi.single_eq_same, mul_one]

private theorem memLp_weightedGradFun_iff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (f : E n → ℝ) (Q : Opens (E n)) :
    MemLp (weightedGradFun a f) 2 (volume.restrict (Q : Set (E n))) ↔
      Integrable (energyDensity a f) (volume.restrict (Q : Set (E n))) := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_weightedGradFun ha f).restrict]
  exact integrable_congr (ae_restrict_of_ae (norm_sq_weightedGradFun_ae ha f))

private theorem norm_toLp_weightedGradFun {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {f : E n → ℝ} {Q : Opens (E n)}
    (hmem : MemLp (weightedGradFun a f) 2 (volume.restrict (Q : Set (E n)))) :
    ‖hmem.toLp (weightedGradFun a f)‖ =
      (∫ x in (Q : Set (E n)), energyDensity a f x) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, hmem.norm_toLp_sq]
  congr 1; exact integral_congr_ae (ae_restrict_of_ae (norm_sq_weightedGradFun_ae ha f))

/-- Submodule of functions on `Q` that are smooth on `Q`, `L^{\hat{q}}(Q)`-integrable, and have
finite `L`-energy on `Q`. -/
def rawWLqSubmodule {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) : Submodule ℝ (E n → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f Q ∧ MemLp f (qHatENN q) (volume.restrict (Q : Set (E n))) ∧
    Integrable (energyDensity a f) (volume.restrict (Q : Set (E n)))}
  zero_mem' := ⟨contDiffOn_const, MemLp.zero, by
    rw [show energyDensity a (0 : E n → ℝ) = 0 from by ext x; simp [energyDensity]]
    exact integrable_zero _ _ _⟩
  add_mem' {f g} hf hg := by
    refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
    rw [← memLp_weightedGradFun_iff ha _ Q]
    refine (((memLp_weightedGradFun_iff ha f Q).2 hf.2.2).add
      ((memLp_weightedGradFun_iff ha g Q).2 hg.2.2)).ae_eq ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    exact (weightedGradFun_add a
      ((hf.1.differentiableOn (by simp)).differentiableAt (Q.isOpen.mem_nhds hx))
      ((hg.1.differentiableOn (by simp)).differentiableAt (Q.isOpen.mem_nhds hx))).symm
  smul_mem' c {f} hf := by
    refine ⟨hf.1.const_smul c, hf.2.1.const_smul c, ?_⟩
    rw [← memLp_weightedGradFun_iff ha _ Q]
    refine (((memLp_weightedGradFun_iff ha f Q).2 hf.2.2).const_smul c).ae_eq ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    exact (weightedGradFun_smul a c
      ((hf.1.differentiableOn (by simp)).differentiableAt (Q.isOpen.mem_nhds hx))).symm

private def mkRawWLq {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) (f : E n → ℝ)
    (h1 : ContDiffOn ℝ ∞ f Q) (h2 : MemLp f (qHatENN q) (volume.restrict (Q : Set (E n))))
    (h3 : Integrable (energyDensity a f) (volume.restrict (Q : Set (E n)))) :
    rawWLqSubmodule a ha q Q := ⟨f, h1, h2, h3⟩

@[simp] private theorem coe_mkRawWLq {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) (f : E n → ℝ)
    (h1 : ContDiffOn ℝ ∞ f Q) (h2 : MemLp f (qHatENN q) (volume.restrict (Q : Set (E n))))
    (h3 : Integrable (energyDensity a f) (volume.restrict (Q : Set (E n)))) :
    (mkRawWLq ha q Q f h1 h2 h3 : E n → ℝ) = f := rfl

private theorem rawWLqSubmodule_contDiffOn {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} (f : rawWLqSubmodule a ha q Q) :
    ContDiffOn ℝ ∞ (f : E n → ℝ) Q := f.2.1

private theorem rawWLqSubmodule_memLp {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} (f : rawWLqSubmodule a ha q Q) :
    MemLp (f : E n → ℝ) (qHatENN q) (volume.restrict (Q : Set (E n))) := f.2.2.1

private theorem rawWLqSubmodule_integrable {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} (f : rawWLqSubmodule a ha q Q) :
    Integrable (energyDensity a (f : E n → ℝ)) (volume.restrict (Q : Set (E n))) := f.2.2.2

/-- Submodule of functions in `rawWLqSubmodule a ha q Q` vanishing identically on `Q`. -/
def zeroOnSubmodule {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    Submodule ℝ (rawWLqSubmodule a ha q Q) where
  carrier := {f | Set.EqOn (f : E n → ℝ) 0 Q}
  zero_mem' _ _ := rfl
  add_mem' hf hg x hx := by simp [hf hx, hg hx]
  smul_mem' c f hf x hx := by simp [hf hx]

/-- The pre-Sobolev space of smooth functions on `Q` with finite `W^{L,q}(Q)` norm, quotiented
by equality on `Q`. -/
@[expose] def PreWLq {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) : Type :=
  rawWLqSubmodule a ha q Q ⧸ zeroOnSubmodule a ha q Q

instance instAddCommGroupPreWLq {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    AddCommGroup (PreWLq a ha q Q) := Submodule.Quotient.addCommGroup _

instance instModulePreWLq {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    Module ℝ (PreWLq a ha q Q) := Submodule.Quotient.module _

/-- Canonical quotient map `rawWLqSubmodule a ha q Q → PreWLq a ha q Q`. -/
@[expose] def PreWLq.mk {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)}
    (f : rawWLqSubmodule a ha q Q) : PreWLq a ha q Q :=
  Submodule.Quotient.mk f

/-- Ambient `L^1`-product Banach space `L^{\hat{q}}(Q) \times L^2(Q; \mathbb{R}^n)` hosting the
`W^{L,q}(Q)` norm. -/
abbrev WLqAmbient (n : ℕ) (q : ℝ) (Q : Opens (E n)) : Type :=
  WithLp 1 (Lp ℝ (qHatENN q) (volume.restrict (Q : Set (E n))) ×
    Lp (E n) 2 (volume.restrict (Q : Set (E n))))

/-- Linear embedding of `rawWLqSubmodule a ha q Q` into `WLqAmbient n q Q`. -/
def rawToAmbient {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    rawWLqSubmodule a ha q Q →ₗ[ℝ] WLqAmbient n q Q where
  toFun f := WithLp.toLp 1 ((rawWLqSubmodule_memLp f).toLp (f : E n → ℝ),
    ((memLp_weightedGradFun_iff ha f Q).2 (rawWLqSubmodule_integrable f)).toLp
      (weightedGradFun a f))
  map_add' f g := by
    have hadd : (f + g : rawWLqSubmodule a ha q Q).1 = (f : E n → ℝ) + (g : E n → ℝ) := rfl
    have hfst : (rawWLqSubmodule_memLp (f + g)).toLp (f + g : rawWLqSubmodule a ha q Q).1 =
        (rawWLqSubmodule_memLp f).toLp (f : E n → ℝ) +
        (rawWLqSubmodule_memLp g).toLp (g : E n → ℝ) :=
      MemLp.toLp_add (rawWLqSubmodule_memLp f) (rawWLqSubmodule_memLp g)
    have h1 : MemLp (weightedGradFun a (f : E n → ℝ)) 2 (volume.restrict (Q : Set (E n))) :=
      (memLp_weightedGradFun_iff ha _ Q).2 (rawWLqSubmodule_integrable f)
    have h2 : MemLp (weightedGradFun a (g : E n → ℝ)) 2 (volume.restrict (Q : Set (E n))) :=
      (memLp_weightedGradFun_iff ha _ Q).2 (rawWLqSubmodule_integrable g)
    have hL : MemLp (weightedGradFun a (f + g : rawWLqSubmodule a ha q Q).1) 2
        (volume.restrict (Q : Set (E n))) :=
      (memLp_weightedGradFun_iff ha _ Q).2 (rawWLqSubmodule_integrable (f + g))
    have hsnd : hL.toLp (weightedGradFun a (f + g : rawWLqSubmodule a ha q Q).1) =
        h1.toLp (weightedGradFun a (f : E n → ℝ)) +
        h2.toLp (weightedGradFun a (g : E n → ℝ)) := by
      apply Lp.ext
      filter_upwards [hL.coeFn_toLp, h1.coeFn_toLp, h2.coeFn_toLp,
        Lp.coeFn_add (h1.toLp _) (h2.toLp _), ae_restrict_mem Q.isOpen.measurableSet]
        with x hxL hx1 hx2 hxadd hx
      rw [hxL, hxadd, Pi.add_apply, hx1, hx2, hadd]
      exact weightedGradFun_add a
        (((rawWLqSubmodule_contDiffOn f).differentiableOn (by simp)).differentiableAt
          (Q.isOpen.mem_nhds hx))
        (((rawWLqSubmodule_contDiffOn g).differentiableOn (by simp)).differentiableAt
          (Q.isOpen.mem_nhds hx))
    exact congrArg (WithLp.toLp 1) (Prod.ext hfst hsnd)
  map_smul' c f := by
    have hpair : c • WithLp.toLp 1 ((rawWLqSubmodule_memLp f).toLp (f : E n → ℝ),
        ((memLp_weightedGradFun_iff ha f Q).2 (rawWLqSubmodule_integrable f)).toLp
          (weightedGradFun a f)) =
        WithLp.toLp 1 (c • (rawWLqSubmodule_memLp f).toLp (f : E n → ℝ),
          c • ((memLp_weightedGradFun_iff ha f Q).2 (rawWLqSubmodule_integrable f)).toLp
            (weightedGradFun a f)) := rfl
    have hf1 : MemLp (c • f : rawWLqSubmodule a ha q Q).1 (qHatENN q)
        (volume.restrict (Q : Set (E n))) := rawWLqSubmodule_memLp (c • f)
    have hf2 : MemLp (f : E n → ℝ) (qHatENN q) (volume.restrict (Q : Set (E n))) :=
      rawWLqSubmodule_memLp f
    have hfst : hf1.toLp (c • f : rawWLqSubmodule a ha q Q).1 = c • hf2.toLp (f : E n → ℝ) := by
      apply Lp.ext
      filter_upwards [hf1.coeFn_toLp, Lp.coeFn_smul c (hf2.toLp _), hf2.coeFn_toLp]
        with x hx1 hx2 hx3
      simp only [Pi.smul_apply, smul_eq_mul] at hx2 ⊢
      rw [hx1, hx2, hx3]; rfl
    have h1 : MemLp (weightedGradFun a (c • f : rawWLqSubmodule a ha q Q).1) 2
        (volume.restrict (Q : Set (E n))) :=
      (memLp_weightedGradFun_iff ha _ Q).2 (rawWLqSubmodule_integrable (c • f))
    have h2 : MemLp (weightedGradFun a (f : E n → ℝ)) 2 (volume.restrict (Q : Set (E n))) :=
      (memLp_weightedGradFun_iff ha _ Q).2 (rawWLqSubmodule_integrable f)
    have hsnd : h1.toLp (weightedGradFun a (c • f : rawWLqSubmodule a ha q Q).1) =
        c • h2.toLp (weightedGradFun a (f : E n → ℝ)) := by
      apply Lp.ext
      filter_upwards [h1.coeFn_toLp, Lp.coeFn_smul c (h2.toLp _), h2.coeFn_toLp,
        ae_restrict_mem Q.isOpen.measurableSet] with x hx1 hx2 hx3 hx
      rw [hx1, hx2, Pi.smul_apply, hx3]
      exact weightedGradFun_smul a c
        (((rawWLqSubmodule_contDiffOn f).differentiableOn (by simp)).differentiableAt
          (Q.isOpen.mem_nhds hx))
    rw [RingHom.id_apply, hpair]
    exact congrArg (WithLp.toLp 1) (Prod.ext hfst hsnd)

theorem zeroOn_le_ker_rawToAmbient {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    zeroOnSubmodule a ha q Q ≤ LinearMap.ker (rawToAmbient a ha q Q) := by
  intro f hf
  have h0 : (0 : WLqAmbient n q Q) = WithLp.toLp 1 (0, 0) := rfl
  rw [LinearMap.mem_ker, h0]
  refine congrArg (WithLp.toLp 1) (Prod.ext ?_ ?_) <;> apply Lp.ext
  · filter_upwards [MemLp.coeFn_toLp (rawWLqSubmodule_memLp f), Lp.coeFn_zero ℝ (qHatENN q)
      (volume.restrict (Q : Set (E n))), ae_restrict_mem Q.isOpen.measurableSet] with x h1 h2 hx
    rw [h1, h2, hf hx]
  · filter_upwards [MemLp.coeFn_toLp
        ((memLp_weightedGradFun_iff ha f Q).2 (rawWLqSubmodule_integrable f)),
      Lp.coeFn_zero (E n) 2 (volume.restrict (Q : Set (E n))),
      ae_restrict_mem Q.isOpen.measurableSet] with x h1 h2 hx
    rw [h1, h2, weightedGradFun_eq_of_eqOn a hf hx, weightedGradFun_zero]; rfl

/-- Quotient linear embedding of `PreWLq a ha q Q` into `WLqAmbient n q Q`. -/
@[expose] def preWLqToAmbient {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    PreWLq a ha q Q →ₗ[ℝ] WLqAmbient n q Q :=
  Submodule.liftQ (zeroOnSubmodule a ha q Q) (rawToAmbient a ha q Q)
    (zeroOn_le_ker_rawToAmbient a ha q Q)

theorem preWLqToAmbient_injective {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    Function.Injective (preWLqToAmbient a ha q Q) := by
  rw [← LinearMap.ker_eq_bot]
  change LinearMap.ker ((zeroOnSubmodule a ha q Q).liftQ (rawToAmbient a ha q Q)
    (zeroOn_le_ker_rawToAmbient a ha q Q)) = ⊥
  rw [Submodule.ker_liftQ_eq_bot]
  intro f hf; rw [LinearMap.mem_ker] at hf
  have hfst : (rawWLqSubmodule_memLp f).toLp (f : E n → ℝ) = 0 := congrArg WithLp.fst hf
  have hae : ∀ᵐ x ∂volume.restrict (Q : Set (E n)), (f : E n → ℝ) x = 0 := by
    filter_upwards [MemLp.coeFn_toLp (rawWLqSubmodule_memLp f), Lp.coeFn_zero ℝ (qHatENN q)
      (volume.restrict (Q : Set (E n)))] with x h1 h2
    rw [← h1, hfst, h2]; rfl
  intro x hx; by_contra hne
  have hopen : IsOpen (Subtype.val '' {y : Q | (f : E n → ℝ) (y : E n) ≠ 0}) :=
    Q.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun
      (continuousOn_iff_continuous_domRestrict.1 (rawWLqSubmodule_contDiffOn f).continuousOn)
      continuous_const)
  have hpos : 0 < volume (Subtype.val '' {y : Q | (f : E n → ℝ) (y : E n) ≠ 0}) :=
    hopen.measure_pos volume ⟨x, ⟨⟨x, hx⟩, hne, rfl⟩⟩
  have hnull : volume (Subtype.val '' {y : Q | (f : E n → ℝ) (y : E n) ≠ 0}) = 0 := by
    rw [ae_restrict_iff' Q.isOpen.measurableSet] at hae
    exact measure_mono_null (fun y ⟨⟨y, hyQ⟩, hyne, h⟩ ↦ h ▸ fun hmem ↦ hyne (hmem hyQ))
      (ae_iff.1 hae)
  exact hpos.ne' hnull

instance instNormedAddCommGroupPreWLq {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    NormedAddCommGroup (PreWLq a ha q Q) :=
  NormedAddCommGroup.induced (PreWLq a ha q Q) (WLqAmbient n q Q)
    (preWLqToAmbient a ha q Q).toAddMonoidHom (preWLqToAmbient_injective a ha q Q)

instance instNormedSpacePreWLq {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    NormedSpace ℝ (PreWLq a ha q Q) :=
  NormedSpace.induced ℝ (PreWLq a ha q Q) (WLqAmbient n q Q) (preWLqToAmbient a ha q Q)

/-- The canonical linear isometry embedding `PreWLq a ha q Q` into
`L^{\hat{q}}(Q) \times L^2(Q)`. -/
def PreWLq.toAmbientₗᵢ {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    PreWLq a ha q Q →ₗᵢ[ℝ] WLqAmbient n q Q where
  __ := preWLqToAmbient a ha q Q
  norm_map' _ := rfl

/-- The norm on `PreWLq a ha q Q` equals
`(\int_Q |f|^{\hat{q}} dx)^{1/\hat{q}} +`
`(\int_Q \sum_{i,j} a_{ij} \partial_i f \partial_j f dx)^{1/2}`. -/
theorem PreWLq.norm_mk {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} (f : rawWLqSubmodule a ha q Q) :
    ‖PreWLq.mk f‖ =
      (∫ x in (Q : Set (E n)), |f.1 x| ^ max 1 q) ^ (1 / max 1 q) +
        (∫ x in (Q : Set (E n)), ∑ i : Fin n, ∑ j : Fin n,
          a x i j * (fderiv ℝ f.1 x (EuclideanSpace.single i 1)) *
            (fderiv ℝ f.1 x (EuclideanSpace.single j 1))) ^ (1 / 2 : ℝ) := by
  have hnorm : ‖PreWLq.mk f‖ = ‖rawToAmbient a ha q Q f‖ := rfl
  rw [hnorm, WithLp.prod_norm_eq_of_L1]
  have hfst : (rawToAmbient a ha q Q f).fst = (rawWLqSubmodule_memLp f).toLp (f : E n → ℝ) := rfl
  have hsnd : (rawToAmbient a ha q Q f).snd =
      ((memLp_weightedGradFun_iff ha f Q).2 (rawWLqSubmodule_integrable f)).toLp
        (weightedGradFun a f) := rfl
  rw [hfst, hsnd]
  congr 1
  · let g : Lp ℝ (qHatENN q) (volume.restrict (Q : Set (E n))) :=
      (rawWLqSubmodule_memLp f).toLp (f : E n → ℝ)
    change ‖g‖ = (∫ x in (Q : Set (E n)), |f.1 x| ^ max 1 q) ^ (1 / max 1 q)
    have hpos : 0 < (qHatENN q).toReal := by rw [toReal_qHatENN]; exact qHat_pos q
    have hint := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.2 (qHat_pos q)).ne'
      (qHatENN_ne_top q) g
    rw [ENNReal.toReal_ofReal (qHat_pos q).le] at hint
    nth_rw 1 [← Real.rpow_one ‖g‖, ← mul_one_div_cancel hpos.ne']
    rw [Real.rpow_mul (norm_nonneg _), toReal_qHatENN]
    have hpow : ‖g‖ ^ qHat q = ∫ x in (Q : Set (E n)), ‖(g : E n → ℝ) x‖ ^ qHat q := hint.symm
    rw [hpow]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [(rawWLqSubmodule_memLp f).coeFn_toLp] with y hy
    rw [hy, Real.norm_eq_abs]; rfl
  · exact norm_toLp_weightedGradFun ha _

/-- The operator-weighted Sobolev space `W^{L,q}(Q)` defined as the metric completion of
`PreWLq a ha q Q`. -/
abbrev WLq {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) : Type :=
  UniformSpace.Completion (PreWLq a ha q Q)

/-- Canonical continuous linear embedding `PreWLq a ha q Q →L[ℝ] WLq a ha q Q`. -/
@[expose] def WLq.ofPreWLq {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    PreWLq a ha q Q →L[ℝ] WLq a ha q Q :=
  (UniformSpace.Completion.toComplₗᵢ :
    PreWLq a ha q Q →ₗᵢ[ℝ] WLq a ha q Q).toContinuousLinearMap

/-- The image of `PreWLq a ha q Q` is dense in `WLq a ha q Q`. -/
theorem WLq.denseRange_ofPreWLq {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (Q : Opens (E n)) :
    DenseRange (WLq.ofPreWLq a ha q Q) :=
  UniformSpace.Completion.denseRange_coe

private def ambientFstCLM (n : ℕ) (q : ℝ) (Q : Opens (E n)) :
    WLqAmbient n q Q →L[ℝ] Lp ℝ (qHatENN q) (volume.restrict (Q : Set (E n))) :=
  LinearMap.mkContinuous
    { toFun := WithLp.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun x ↦ by
      rw [one_mul, WithLp.prod_norm_eq_of_L1]; exact le_add_of_nonneg_right (norm_nonneg _))

private def ambientSndCLM (n : ℕ) (q : ℝ) (Q : Opens (E n)) :
    WLqAmbient n q Q →L[ℝ] Lp (E n) 2 (volume.restrict (Q : Set (E n))) :=
  LinearMap.mkContinuous
    { toFun := WithLp.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun x ↦ by
      rw [one_mul, WithLp.prod_norm_eq_of_L1]; exact le_add_of_nonneg_left (norm_nonneg _))

/-- The value projection `W^{L,q}(Q) →L[ℝ] L^{\hat{q}}(Q)`. -/
def WLq.val {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} :
    WLq a ha q Q →L[ℝ] Lp ℝ (qHatENN q) (volume.restrict (Q : Set (E n))) :=
  ((ambientFstCLM n q Q).comp (PreWLq.toAmbientₗᵢ a ha q Q).toContinuousLinearMap).fromCompletion

/-- The weighted-gradient projection `W^{L,q}(Q) →L[ℝ] L^2(Q; \mathbb{R}^n)`. -/
def WLq.weightedGrad {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} :
    WLq a ha q Q →L[ℝ] Lp (E n) 2 (volume.restrict (Q : Set (E n))) :=
  ((ambientSndCLM n q Q).comp (PreWLq.toAmbientₗᵢ a ha q Q).toContinuousLinearMap).fromCompletion

@[simp] theorem WLq.val_ofPreWLq {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} (x : PreWLq a ha q Q) :
    WLq.val (WLq.ofPreWLq a ha q Q x) = (PreWLq.toAmbientₗᵢ a ha q Q x).fst := by
  unfold WLq.val; exact ContinuousLinearMap.fromCompletion_apply_coe _ x

@[simp] theorem WLq.weightedGrad_ofPreWLq {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} (x : PreWLq a ha q Q) :
    WLq.weightedGrad (WLq.ofPreWLq a ha q Q x) = (PreWLq.toAmbientₗᵢ a ha q Q x).snd := by
  unfold WLq.weightedGrad; exact ContinuousLinearMap.fromCompletion_apply_coe _ x

/-- The `W^{L,q}(Q)` norm decomposes as the sum of the `L^{\hat{q}}(Q)` value norm and the
`L^2(Q)` weighted-gradient norm. -/
theorem WLq.norm_eq {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} (u : WLq a ha q Q) :
    ‖u‖ = ‖WLq.val u‖ + ‖WLq.weightedGrad u‖ := by
  induction u using UniformSpace.Completion.induction_on (α := PreWLq a ha q Q) with
  | hp =>
    have h1 : Continuous (WLq.val (a := a) (ha := ha) (q := q) (Q := Q)) := WLq.val.continuous
    have h2 : Continuous (WLq.weightedGrad (a := a) (ha := ha) (q := q) (Q := Q)) :=
      WLq.weightedGrad.continuous
    exact isClosed_eq continuous_norm ((continuous_norm.comp h1).add (continuous_norm.comp h2))
  | ih x =>
    have hcoe : (x : WLq a ha q Q) = WLq.ofPreWLq a ha q Q x := rfl
    rw [hcoe, WLq.val_ofPreWLq, WLq.weightedGrad_ofPreWLq, ← WithLp.prod_norm_eq_of_L1]
    exact (UniformSpace.Completion.norm_coe x).trans
      ((PreWLq.toAmbientₗᵢ a ha q Q).norm_map x).symm

/-- Two elements of `W^{L,q}(Q)` are equal if and only if their value and weighted-gradient
components agree. -/
theorem WLq.ext_iff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} {u v : WLq a ha q Q} :
    u = v ↔ WLq.val u = WLq.val v ∧ WLq.weightedGrad u = WLq.weightedGrad v := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [← sub_eq_zero, ← norm_eq_zero, WLq.norm_eq, map_sub, map_sub, h1, h2, sub_self, sub_self]
  simp only [norm_zero, add_zero]

@[ext] theorem WLq.ext {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} {u v : WLq a ha q Q}
    (h1 : WLq.val u = WLq.val v) (h2 : WLq.weightedGrad u = WLq.weightedGrad v) : u = v :=
  WLq.ext_iff.2 ⟨h1, h2⟩

/-- Embed a smooth function on `Q` with finite `L^{\hat{q}}(Q)` norm and finite weighted gradient
energy into `W^{L,q}(Q)`. -/
def WLq.ofContDiffOn {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q : Opens (E n)} (f : E n → ℝ)
    (hf_smooth : ContDiffOn ℝ ∞ f Q)
    (hf_lp : MemLp f (qHatENN q) (volume.restrict (Q : Set (E n))))
    (hf_energy : Integrable (energyDensity a f) (volume.restrict (Q : Set (E n)))) :
    WLq a ha q Q :=
  WLq.ofPreWLq a ha q Q (Submodule.Quotient.mk (mkRawWLq ha q Q f hf_smooth hf_lp hf_energy))

theorem WLq.val_ofContDiffOn_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q : Opens (E n)} (f : E n → ℝ)
    (hf_smooth : ContDiffOn ℝ ∞ f Q)
    (hf_lp : MemLp f (qHatENN q) (volume.restrict (Q : Set (E n))))
    (hf_energy : Integrable (energyDensity a f) (volume.restrict (Q : Set (E n)))) :
    (WLq.val (WLq.ofContDiffOn ha q f hf_smooth hf_lp hf_energy) : E n → ℝ)
      =ᵐ[volume.restrict (Q : Set (E n))] f := by
  let x : PreWLq a ha q Q := Submodule.Quotient.mk (mkRawWLq ha q Q f hf_smooth hf_lp hf_energy)
  change (WLq.val (WLq.ofPreWLq a ha q Q x) : E n → ℝ) =ᵐ[volume.restrict (Q : Set (E n))] f
  rw [WLq.val_ofPreWLq]; exact hf_lp.coeFn_toLp

theorem WLq.weightedGrad_ofContDiffOn_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q : Opens (E n)} (f : E n → ℝ)
    (hf_smooth : ContDiffOn ℝ ∞ f Q)
    (hf_lp : MemLp f (qHatENN q) (volume.restrict (Q : Set (E n))))
    (hf_energy : Integrable (energyDensity a f) (volume.restrict (Q : Set (E n)))) :
    (WLq.weightedGrad (WLq.ofContDiffOn ha q f hf_smooth hf_lp hf_energy) : E n → E n)
      =ᵐ[volume.restrict (Q : Set (E n))] weightedGradFun a f := by
  let x : PreWLq a ha q Q := Submodule.Quotient.mk (mkRawWLq ha q Q f hf_smooth hf_lp hf_energy)
  change (WLq.weightedGrad (WLq.ofPreWLq a ha q Q x) : E n → E n)
    =ᵐ[volume.restrict (Q : Set (E n))] weightedGradFun a f
  rw [WLq.weightedGrad_ofPreWLq]
  exact ((memLp_weightedGradFun_iff ha f Q).2 hf_energy).coeFn_toLp

/-- Every element of `W^{L,q}(Q)` is the `W^{L,q}(Q)`-limit of a sequence of functions in
`C^\infty(Q) \cap W^{L,q}(Q)`. -/
theorem WLq.exists_contDiffOn_tendsto {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q : Opens (E n)} (w : WLq a ha q Q) :
    ∃ (f : ℕ → E n → ℝ)
      (hf_smooth : ∀ k, ContDiffOn ℝ ∞ (f k) Q)
      (hf_lp : ∀ k, MemLp (f k) (qHatENN q) (volume.restrict (Q : Set (E n))))
      (hf_energy : ∀ k, Integrable (energyDensity a (f k)) (volume.restrict (Q : Set (E n)))),
      Filter.Tendsto
        (fun k ↦ WLq.ofContDiffOn ha q (f k) (hf_smooth k) (hf_lp k) (hf_energy k))
        Filter.atTop (𝓝 w) := by
  have hex : ∀ k : ℕ, ∃ x : PreWLq a ha q Q,
      dist (WLq.ofPreWLq a ha q Q x) w < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨x, hx⟩ := (WLq.denseRange_ofPreWLq a ha q Q).exists_dist_lt w
      (one_div_pos.mpr (Nat.cast_add_one_pos k))
    exact ⟨x, dist_comm w _ ▸ hx⟩
  let rawSeq : ℕ → rawWLqSubmodule a ha q Q := fun k ↦ Quotient.out (hex k).choose
  refine ⟨fun k ↦ (rawSeq k : E n → ℝ), fun k ↦ (rawSeq k).2.1,
    fun k ↦ (rawSeq k).2.2.1, fun k ↦ (rawSeq k).2.2.2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  have hmk : WLq.ofContDiffOn ha q (rawSeq k : E n → ℝ) (rawSeq k).2.1 (rawSeq k).2.2.1
      (rawSeq k).2.2.2 = WLq.ofPreWLq a ha q Q (hex k).choose := by
    have hq : Submodule.Quotient.mk (rawSeq k) = (hex k).choose := Quotient.out_eq _
    exact congrArg (WLq.ofPreWLq a ha q Q) hq
  rw [hmk]
  have hk_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast le_trans hk (Nat.le_succ k)
  exact (hex k).choose_spec.trans_le (hk_le.trans hN.le)

private theorem fderiv_single_norm_le {n : ℕ} (f : E n → ℝ) (x : E n) (i : Fin n) :
    |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ f x‖ := by
  have h1 : ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ≤
      ‖fderiv ℝ f x‖ * ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
  exact le_trans (by simpa using h1) (mul_le_of_le_one_right (norm_nonneg _) h2)

private theorem memLp_of_contDiff_of_isBounded {n : ℕ} (q : ℝ) {Q : Opens (E n)}
    (hb : Bornology.IsBounded (Q : Set (E n))) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) :
    MemLp f (qHatENN q) (volume.restrict (Q : Set (E n))) := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hfin : Fact (volume (Q : Set (E n)) < ⊤) := ⟨hb.measure_lt_top⟩
  refine MemLp.of_bound hf.continuous.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
  exact hM x (subset_closure hx)

private theorem integrable_energyDensity_of_contDiff_of_isBounded {n : ℕ}
    {a : E n → Matrix (Fin n) (Fin n) ℝ} (ha : IsNonnegEllipticCoeff a) {Q : Opens (E n)}
    (hb : Bornology.IsBounded (Q : Set (E n))) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Integrable (energyDensity a f) (volume.restrict (Q : Set (E n))) := by
  have hK : IsCompact (closure (Q : Set (E n))) := hb.isCompact_closure
  obtain ⟨M, hM⟩ := ha.locallyBounded (closure (Q : Set (E n))) hK
  have hcont_df : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hcont_df.continuousOn
  have hterm : ∀ i j : Fin n, AEStronglyMeasurable
      (fun x ↦ a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
        (fderiv ℝ f x (EuclideanSpace.single j 1)))
      (volume.restrict (Q : Set (E n))) := fun i j ↦
    (((continuous_apply j |>.comp (continuous_apply i)).comp_aestronglyMeasurable
      ha.aestronglyMeasurable).restrict.mul
      (hcont_df.clm_apply continuous_const).aestronglyMeasurable.restrict).mul
      (hcont_df.clm_apply continuous_const).aestronglyMeasurable.restrict
  have hinner : ∀ i : Fin n, AEStronglyMeasurable
      (fun x ↦ ∑ j : Fin n, a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
        (fderiv ℝ f x (EuclideanSpace.single j 1)))
      (volume.restrict (Q : Set (E n))) := fun i ↦ by
    rw [show (fun x ↦ ∑ j : Fin n, a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
        (fderiv ℝ f x (EuclideanSpace.single j 1))) =
        ∑ j : Fin n, fun x ↦ a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
          (fderiv ℝ f x (EuclideanSpace.single j 1)) from by ext x; simp]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ hterm i j
  have hmeas : AEStronglyMeasurable (energyDensity a f) (volume.restrict (Q : Set (E n))) := by
    rw [show energyDensity a f =
        ∑ i : Fin n, fun x ↦ ∑ j : Fin n, a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
          (fderiv ℝ f x (EuclideanSpace.single j 1)) from by ext x; simp [energyDensity]]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hinner i
  have hfin : Fact (volume (Q : Set (E n)) < ⊤) := ⟨hb.measure_lt_top⟩
  refine Integrable.of_bound hmeas
    ((Fintype.card (Fin n) : ℝ) ^ 2 * (max M 0 * max D 0 * max D 0)) ?_
  filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
  have hxK : x ∈ closure (Q : Set (E n)) := subset_closure hx
  calc ‖energyDensity a f x‖
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          ‖a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
            (fderiv ℝ f x (EuclideanSpace.single j 1))‖ :=
        norm_sum_le_of_le _ fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, max M 0 * max D 0 * max D 0 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul ((hM x hxK i j).trans (le_max_left _ _))
              ((fderiv_single_norm_le f x i).trans ((hD x hxK).trans (le_max_left _ _)))
              (abs_nonneg _) (le_max_right _ _))
            ((fderiv_single_norm_le f x j).trans ((hD x hxK).trans (le_max_left _ _)))
            (abs_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    _ = (Fintype.card (Fin n) : ℝ) ^ 2 * (max M 0 * max D 0 * max D 0) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Embed a global smooth function `f \in C^\infty(\mathbb{R}^n)` into `W^{L,q}(Q)` for any
bounded open set `Q`. -/
def WLq.ofContDiff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q : Opens (E n)}
    (hb : Bornology.IsBounded (Q : Set (E n))) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) :
    WLq a ha q Q :=
  WLq.ofContDiffOn ha q f hf.contDiffOn (memLp_of_contDiff_of_isBounded q hb f hf)
    (integrable_energyDensity_of_contDiff_of_isBounded ha hb f hf)

theorem WLq.val_ofContDiff_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q : Opens (E n)}
    (hb : Bornology.IsBounded (Q : Set (E n))) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) :
    (WLq.val (WLq.ofContDiff ha q hb f hf) : E n → ℝ)
      =ᵐ[volume.restrict (Q : Set (E n))] f :=
  WLq.val_ofContDiffOn_ae ha q f hf.contDiffOn (memLp_of_contDiff_of_isBounded q hb f hf)
    (integrable_energyDensity_of_contDiff_of_isBounded ha hb f hf)

theorem WLq.weightedGrad_ofContDiff_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q : Opens (E n)}
    (hb : Bornology.IsBounded (Q : Set (E n))) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) :
    (WLq.weightedGrad (WLq.ofContDiff ha q hb f hf) : E n → E n)
      =ᵐ[volume.restrict (Q : Set (E n))] weightedGradFun a f :=
  WLq.weightedGrad_ofContDiffOn_ae ha q f hf.contDiffOn
    (memLp_of_contDiff_of_isBounded q hb f hf)
    (integrable_energyDensity_of_contDiff_of_isBounded ha hb f hf)

private def restrictRaw {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂) :
    rawWLqSubmodule a ha q Q₂ →ₗ[ℝ] rawWLqSubmodule a ha q Q₁ where
  toFun f := mkRawWLq ha q Q₁ f.1 ((rawWLqSubmodule_contDiffOn f).mono hQ)
    ((rawWLqSubmodule_memLp f).mono_measure (Measure.restrict_mono_set volume hQ))
    ((rawWLqSubmodule_integrable f).mono_measure (Measure.restrict_mono_set volume hQ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem coe_restrictRaw {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂)
    (f : rawWLqSubmodule a ha q Q₂) : (restrictRaw ha q hQ f : E n → ℝ) = f := rfl

private def restrictPre {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂) :
    PreWLq a ha q Q₂ →L[ℝ] PreWLq a ha q Q₁ :=
  LinearMap.mkContinuous
    (Submodule.mapQ (zeroOnSubmodule a ha q Q₂) (zeroOnSubmodule a ha q Q₁)
      (restrictRaw ha q hQ) (fun f hf x hx ↦ hf (hQ hx)))
    1
    (fun x ↦ by
      rw [one_mul]
      induction x using Submodule.Quotient.induction_on with
      | H f =>
        have h1 : ‖(PreWLq.toAmbientₗᵢ a ha q Q₁
            (Submodule.Quotient.mk (restrictRaw ha q hQ f))).fst‖ ≤
            ‖(PreWLq.toAmbientₗᵢ a ha q Q₂ (Submodule.Quotient.mk f)).fst‖ := by
          have hl : (PreWLq.toAmbientₗᵢ a ha q Q₁
              (Submodule.Quotient.mk (restrictRaw ha q hQ f))).fst =
              (rawWLqSubmodule_memLp (restrictRaw ha q hQ f)).toLp
                (restrictRaw ha q hQ f : E n → ℝ) := rfl
          have hr : (PreWLq.toAmbientₗᵢ a ha q Q₂ (Submodule.Quotient.mk f)).fst =
              (rawWLqSubmodule_memLp f).toLp (f : E n → ℝ) := rfl
          rw [hl, hr, Lp.norm_toLp, Lp.norm_toLp, coe_restrictRaw]
          exact ENNReal.toReal_mono (rawWLqSubmodule_memLp f).eLpNorm_lt_top.ne
            (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hQ))
        have h2 : ‖(PreWLq.toAmbientₗᵢ a ha q Q₁
            (Submodule.Quotient.mk (restrictRaw ha q hQ f))).snd‖ ≤
            ‖(PreWLq.toAmbientₗᵢ a ha q Q₂ (Submodule.Quotient.mk f)).snd‖ := by
          have hl : (PreWLq.toAmbientₗᵢ a ha q Q₁
              (Submodule.Quotient.mk (restrictRaw ha q hQ f))).snd =
              ((memLp_weightedGradFun_iff ha _ Q₁).2
                (rawWLqSubmodule_integrable (restrictRaw ha q hQ f))).toLp
                (weightedGradFun a (restrictRaw ha q hQ f : E n → ℝ)) := rfl
          have hr : (PreWLq.toAmbientₗᵢ a ha q Q₂ (Submodule.Quotient.mk f)).snd =
              ((memLp_weightedGradFun_iff ha _ Q₂).2 (rawWLqSubmodule_integrable f)).toLp
                (weightedGradFun a (f : E n → ℝ)) := rfl
          rw [hl, hr, Lp.norm_toLp, Lp.norm_toLp, coe_restrictRaw]
          exact ENNReal.toReal_mono
            ((memLp_weightedGradFun_iff ha _ Q₂).2
              (rawWLqSubmodule_integrable f)).eLpNorm_lt_top.ne
            (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hQ))
        change ‖PreWLq.toAmbientₗᵢ a ha q Q₁ (Submodule.Quotient.mk (restrictRaw ha q hQ f))‖ ≤
          ‖PreWLq.toAmbientₗᵢ a ha q Q₂ (Submodule.Quotient.mk f)‖
        rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1]
        exact add_le_add h1 h2)

/-- Contractive continuous linear restriction map `W^{L,q}(Q_2) →L[ℝ] W^{L,q}(Q_1)` for
`Q_1 \subseteq Q_2`. -/
def WLq.restrict {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂) :
    WLq a ha q Q₂ →L[ℝ] WLq a ha q Q₁ :=
  ((WLq.ofPreWLq a ha q Q₁).comp (restrictPre ha q hQ)).fromCompletion

theorem WLq.norm_restrict_le {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂)
    (u : WLq a ha q Q₂) : ‖WLq.restrict hQ u‖ ≤ ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on (α := PreWLq a ha q Q₂) with
  | hp =>
    have h1 : Continuous (WLq.restrict (a := a) (ha := ha) (q := q) hQ) :=
      (WLq.restrict hQ).continuous
    exact isClosed_le (continuous_norm.comp h1) continuous_norm
  | ih x =>
    unfold WLq.restrict
    rw [ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.comp_apply]
    have h1 : ‖(WLq.ofPreWLq a ha q Q₁) ((restrictPre ha q hQ) x)‖ =
        ‖(restrictPre ha q hQ) x‖ := UniformSpace.Completion.norm_coe _
    have h2 : ‖(restrictPre ha q hQ) x‖ ≤ ‖x‖ := by
      simpa only [one_mul] using
        (restrictPre ha q hQ).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) x
    have h3 : ‖x‖ = ‖(x : WLq a ha q Q₂)‖ := (UniformSpace.Completion.norm_coe x).symm
    exact h1.trans_le (h2.trans_eq h3)

@[simp] theorem WLq.restrict_self {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (Q : Opens (E n)) :
    WLq.restrict (a := a) (ha := ha) (q := q) (le_refl Q) =
      ContinuousLinearMap.id ℝ (WLq a ha q Q) := by
  ext1 u
  induction u using UniformSpace.Completion.induction_on (α := PreWLq a ha q Q) with
  | hp =>
    have h1 : Continuous (WLq.restrict (a := a) (ha := ha) (q := q) (le_refl Q)) :=
      (WLq.restrict (le_refl Q)).continuous
    exact isClosed_eq h1 continuous_id
  | ih x =>
    unfold WLq.restrict
    rw [ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    induction x using Submodule.Quotient.induction_on with | H f => rfl

theorem WLq.restrict_comp {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q₁ Q₂ Q₃ : Opens (E n)}
    (h₁₂ : Q₁ ≤ Q₂) (h₂₃ : Q₂ ≤ Q₃) :
    WLq.restrict (a := a) (ha := ha) (q := q) (h₁₂.trans h₂₃) =
      (WLq.restrict h₁₂).comp (WLq.restrict h₂₃) := by
  ext1 u
  induction u using UniformSpace.Completion.induction_on (α := PreWLq a ha q Q₃) with
  | hp =>
    have h1 : Continuous (WLq.restrict (a := a) (ha := ha) (q := q) (h₁₂.trans h₂₃)) :=
      (WLq.restrict (h₁₂.trans h₂₃)).continuous
    have h2 : Continuous ((WLq.restrict (a := a) (ha := ha) (q := q) h₁₂).comp
        (WLq.restrict (a := a) (ha := ha) (q := q) h₂₃)) :=
      ((WLq.restrict h₁₂).comp (WLq.restrict h₂₃)).continuous
    exact isClosed_eq h1 h2
  | ih x =>
    unfold WLq.restrict
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.fromCompletion_apply_coe,
      ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    let y : PreWLq a ha q Q₂ := (restrictPre ha q h₂₃) x
    have hy : (WLq.ofPreWLq a ha q Q₂) y = (y : WLq a ha q Q₂) := rfl
    rw [hy, ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.comp_apply]
    induction x using Submodule.Quotient.induction_on with | H f => rfl

private theorem wlq_proj_restrict_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (proj : ∀ Q : Opens (E n), WLq a ha q Q →L[ℝ] Lp F p (volume.restrict (Q : Set (E n))))
    (hpre : ∀ f : rawWLqSubmodule a ha q Q₂,
      (proj Q₁ (WLq.ofPreWLq a ha q Q₁ (PreWLq.mk (restrictRaw ha q hQ f))) : E n → F)
        =ᵐ[volume.restrict (Q₁ : Set (E n))]
      (proj Q₂ (WLq.ofPreWLq a ha q Q₂ (PreWLq.mk f)) : E n → F))
    (u : WLq a ha q Q₂) :
    (proj Q₁ (WLq.restrict hQ u) : E n → F)
      =ᵐ[volume.restrict (Q₁ : Set (E n))] (proj Q₂ u : E n → F) := by
  have hmeas : volume.restrict (Q₁ : Set (E n)) ≤
      (1 : ENNReal) • volume.restrict (Q₂ : Set (E n)) := by
    simpa only [one_smul] using Measure.restrict_mono_set volume hQ
  let R := Lp.LpToLpOfMeasureLeSMul (E := F) (p := p) (c := 1) (by simp) hmeas
  have hclm : (proj Q₁).comp (WLq.restrict hQ) = R.comp (proj Q₂) := by
    ext1 w
    induction w using UniformSpace.Completion.induction_on (α := PreWLq a ha q Q₂) with
    | hp =>
      have h1 : Continuous ((proj Q₁).comp (WLq.restrict (a := a) (ha := ha) (q := q) hQ)) :=
        ((proj Q₁).comp (WLq.restrict hQ)).continuous
      have h2 : Continuous (R.comp (proj Q₂)) := (R.comp (proj Q₂)).continuous
      exact isClosed_eq h1 h2
    | ih x =>
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      unfold WLq.restrict
      rw [ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.comp_apply]
      induction x using Submodule.Quotient.induction_on with
      | H f =>
        apply Lp.ext
        filter_upwards [hpre f, Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeas
          (proj Q₂ (WLq.ofPreWLq a ha q Q₂ (PreWLq.mk f)))] with y hy1 hy2
        change (proj Q₁ (WLq.ofPreWLq a ha q Q₁
            (PreWLq.mk (restrictRaw ha q hQ f))) : E n → F) y =
          (R (proj Q₂ (WLq.ofPreWLq a ha q Q₂ (PreWLq.mk f))) : E n → F) y
        rw [hy1, hy2]
  have hu : proj Q₁ (WLq.restrict hQ u) = R (proj Q₂ u) := DFunLike.congr_fun hclm u
  rw [hu]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeas (proj Q₂ u)

theorem WLq.val_restrict_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂)
    (u : WLq a ha q Q₂) :
    (WLq.val (WLq.restrict hQ u) : E n → ℝ)
      =ᵐ[volume.restrict (Q₁ : Set (E n))] (WLq.val u : E n → ℝ) :=
  wlq_proj_restrict_ae hQ ℝ (qHatENN q)
    (fun Q ↦ WLq.val (n := n) (a := a) (ha := ha) (q := q) (Q := Q))
    (fun f ↦ by
      have h1 := MemLp.coeFn_toLp (rawWLqSubmodule_memLp (restrictRaw ha q hQ f))
      have h2 := (MemLp.coeFn_toLp (rawWLqSubmodule_memLp f)).filter_mono
        (ae_mono (Measure.restrict_mono_set volume hQ))
      filter_upwards [h1, h2] with y hy1 hy2
      rw [WLq.val_ofPreWLq, WLq.val_ofPreWLq]
      change ((rawWLqSubmodule_memLp (restrictRaw ha q hQ f)).toLp
          (restrictRaw ha q hQ f : E n → ℝ) : E n → ℝ) y =
        ((rawWLqSubmodule_memLp f).toLp (f : E n → ℝ) : E n → ℝ) y
      rw [hy1, hy2, coe_restrictRaw]) u

theorem WLq.weightedGrad_restrict_ae {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂)
    (u : WLq a ha q Q₂) :
    (WLq.weightedGrad (WLq.restrict hQ u) : E n → E n)
      =ᵐ[volume.restrict (Q₁ : Set (E n))] (WLq.weightedGrad u : E n → E n) :=
  wlq_proj_restrict_ae hQ (E n) 2
    (fun Q ↦ WLq.weightedGrad (n := n) (a := a) (ha := ha) (q := q) (Q := Q))
    (fun f ↦ by
      have h1 := MemLp.coeFn_toLp
        ((memLp_weightedGradFun_iff ha _ Q₁).2 (rawWLqSubmodule_integrable (restrictRaw ha q hQ f)))
      have h2 := (MemLp.coeFn_toLp
        ((memLp_weightedGradFun_iff ha _ Q₂).2 (rawWLqSubmodule_integrable f))).filter_mono
        (ae_mono (Measure.restrict_mono_set volume hQ))
      filter_upwards [h1, h2] with y hy1 hy2
      rw [WLq.weightedGrad_ofPreWLq, WLq.weightedGrad_ofPreWLq]
      change (((memLp_weightedGradFun_iff ha _ Q₁).2
          (rawWLqSubmodule_integrable (restrictRaw ha q hQ f))).toLp
          (weightedGradFun a (restrictRaw ha q hQ f : E n → ℝ)) : E n → E n) y =
        (((memLp_weightedGradFun_iff ha _ Q₂).2 (rawWLqSubmodule_integrable f)).toLp
          (weightedGradFun a (f : E n → ℝ)) : E n → E n) y
      rw [hy1, hy2, coe_restrictRaw]) u

/-- Coherent local operator-weighted Sobolev space `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
structure WLqLoc {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) where
  /-- Underlying global real-valued function on `\mathbb{R}^n`. -/
  toFun : E n → ℝ
  /-- Coherent family of local `W^{L,q}(Q)` representatives on bounded preconnected nonempty
  open sets `Q`. -/
  localRep : ∀ Q : Opens (E n), IsPreconnected (Q : Set (E n)) →
    Bornology.IsBounded (Q : Set (E n)) → (Q : Set (E n)).Nonempty → WLq a ha q Q
  /-- Almost-everywhere agreement of each local representative's value with `toFun`. -/
  val_ae : ∀ (Q : Opens (E n)) (hc : IsPreconnected (Q : Set (E n)))
    (hb : Bornology.IsBounded (Q : Set (E n))) (hn : (Q : Set (E n)).Nonempty),
    (WLq.val (localRep Q hc hb hn) : E n → ℝ) =ᵐ[volume.restrict (Q : Set (E n))] toFun
  /-- Compatibility of local representatives under domain restriction. -/
  restrict_eq : ∀ {Q₁ Q₂ : Opens (E n)} (hQ : Q₁ ≤ Q₂)
    (hc₁ : IsPreconnected (Q₁ : Set (E n))) (hb₁ : Bornology.IsBounded (Q₁ : Set (E n)))
    (hn₁ : (Q₁ : Set (E n)).Nonempty)
    (hc₂ : IsPreconnected (Q₂ : Set (E n))) (hb₂ : Bornology.IsBounded (Q₂ : Set (E n)))
    (hn₂ : (Q₂ : Set (E n)).Nonempty),
    WLq.restrict hQ (localRep Q₂ hc₂ hb₂ hn₂) = localRep Q₁ hc₁ hb₁ hn₁

instance instCoeFunWLqLoc {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} : CoeFun (WLqLoc a ha q) (fun _ ↦ E n → ℝ) where
  coe u := u.toFun

@[ext] theorem WLqLoc.ext {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {u v : WLqLoc a ha q}
    (h1 : ∀ x, u x = v x)
    (h2 : ∀ Q hc hb hn, u.localRep Q hc hb hn = v.localRep Q hc hb hn) : u = v := by
  cases u with
  | mk f1 r1 va1 re1 =>
    cases v with
    | mk f2 r2 va2 re2 =>
      have hf : f1 = f2 := funext h1; subst hf
      have hr : r1 = r2 := by funext Q hc hb hn; exact h2 Q hc hb hn
      subst hr; rfl

/-- Zero element of `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
@[expose] def wLqLocZero {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) : WLqLoc a ha q where
  toFun := 0; localRep _ _ _ _ := 0
  val_ae Q _ _ _ := by simpa using Lp.coeFn_zero ℝ (qHatENN q) (volume.restrict (Q : Set (E n)))
  restrict_eq _ _ _ _ _ _ _ := map_zero _

/-- Pointwise sum of two elements in `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
@[expose] def wLqLocAdd {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q) : WLqLoc a ha q where
  toFun := u.toFun + v.toFun
  localRep Q hc hb hn := u.localRep Q hc hb hn + v.localRep Q hc hb hn
  val_ae Q hc hb hn := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (WLq.val (u.localRep Q hc hb hn))
      (WLq.val (v.localRep Q hc hb hn)), u.val_ae Q hc hb hn, v.val_ae Q hc hb hn] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.add_apply]
  restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂ := by
    rw [map_add, u.restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂,
      v.restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂]

/-- Pointwise negation of an element in `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
@[expose] def wLqLocNeg {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u : WLqLoc a ha q) : WLqLoc a ha q where
  toFun := -u.toFun; localRep Q hc hb hn := -u.localRep Q hc hb hn
  val_ae Q hc hb hn := by
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (WLq.val (u.localRep Q hc hb hn)), u.val_ae Q hc hb hn]
      with x h1 h2
    rw [h1, Pi.neg_apply, h2, Pi.neg_apply]
  restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂ := by
    rw [map_neg, u.restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂]

/-- Pointwise difference of two elements in `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
@[expose] def wLqLocSub {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q) : WLqLoc a ha q where
  toFun := u.toFun - v.toFun
  localRep Q hc hb hn := u.localRep Q hc hb hn - v.localRep Q hc hb hn
  val_ae Q hc hb hn := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (WLq.val (u.localRep Q hc hb hn))
      (WLq.val (v.localRep Q hc hb hn)), u.val_ae Q hc hb hn, v.val_ae Q hc hb hn] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂ := by
    rw [map_sub, u.restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂,
      v.restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂]

/-- Scalar multiplication in `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
@[expose] def wLqLocSMul {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (c : ℝ) (u : WLqLoc a ha q) : WLqLoc a ha q where
  toFun := c • u.toFun; localRep Q hc hb hn := c • u.localRep Q hc hb hn
  val_ae Q hc hb hn := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (WLq.val (u.localRep Q hc hb hn)), u.val_ae Q hc hb hn]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply]
  restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂ := by
    rw [map_smul, u.restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂]

instance instAddCommGroupWLqLoc {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) : AddCommGroup (WLqLoc a ha q) where
  zero := wLqLocZero a ha q; add := wLqLocAdd; neg := wLqLocNeg; sub := wLqLocSub
  nsmul := @nsmulRec _ ⟨wLqLocZero a ha q⟩ ⟨wLqLocAdd⟩
  zsmul := @zsmulRec _ ⟨wLqLocZero a ha q⟩ ⟨wLqLocAdd⟩ ⟨wLqLocNeg⟩
    (@nsmulRec _ ⟨wLqLocZero a ha q⟩ ⟨wLqLocAdd⟩)
  add_assoc u v w := WLqLoc.ext (fun x ↦ add_assoc (u x) (v x) (w x))
    fun _ _ _ _ ↦ add_assoc _ _ _
  zero_add u := WLqLoc.ext (fun x ↦ zero_add (u x)) fun _ _ _ _ ↦ zero_add _
  add_zero u := WLqLoc.ext (fun x ↦ add_zero (u x)) fun _ _ _ _ ↦ add_zero _
  neg_add_cancel u := WLqLoc.ext (fun x ↦ neg_add_cancel (u x))
    fun _ _ _ _ ↦ neg_add_cancel _
  add_comm u v := WLqLoc.ext (fun x ↦ add_comm (u x) (v x)) fun _ _ _ _ ↦ add_comm _ _
  sub_eq_add_neg u v := WLqLoc.ext (fun x ↦ sub_eq_add_neg (u x) (v x))
    fun _ _ _ _ ↦ sub_eq_add_neg _ _

instance instModuleWLqLoc {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) : Module ℝ (WLqLoc a ha q) where
  smul := wLqLocSMul
  one_smul u := WLqLoc.ext (fun x ↦ one_smul ℝ (u x)) fun _ _ _ _ ↦ one_smul _ _
  mul_smul c₁ c₂ u := WLqLoc.ext (fun x ↦ mul_smul c₁ c₂ (u x))
    fun _ _ _ _ ↦ mul_smul _ _ _
  smul_zero c := WLqLoc.ext (fun _ ↦ smul_zero c) fun _ _ _ _ ↦ smul_zero _
  smul_add c u v := WLqLoc.ext (fun x ↦ smul_add c (u x) (v x))
    fun _ _ _ _ ↦ smul_add _ _ _
  add_smul c₁ c₂ u := WLqLoc.ext (fun x ↦ add_smul c₁ c₂ (u x))
    fun _ _ _ _ ↦ add_smul _ _ _
  zero_smul u := WLqLoc.ext (fun x ↦ zero_smul ℝ (u x)) fun _ _ _ _ ↦ zero_smul _ _

@[simp] theorem WLqLoc.coe_zero {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} : ((0 : WLqLoc a ha q) : E n → ℝ) = 0 := rfl
@[simp] theorem WLqLoc.coe_add {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q) :
    ((u + v : WLqLoc a ha q) : E n → ℝ) = u + v := rfl
@[simp] theorem WLqLoc.coe_sub {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q) :
    ((u - v : WLqLoc a ha q) : E n → ℝ) = u - v := rfl
@[simp] theorem WLqLoc.coe_neg {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u : WLqLoc a ha q) :
    ((-u : WLqLoc a ha q) : E n → ℝ) = -u := rfl
@[simp] theorem WLqLoc.coe_smul {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (c : ℝ) (u : WLqLoc a ha q) :
    ((c • u : WLqLoc a ha q) : E n → ℝ) = c • (u : E n → ℝ) := rfl

/-- Embed a global smooth function `f \in C^\infty(\mathbb{R}^n)` into
`W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
@[expose] def WLqLoc.ofContDiff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) :
    WLqLoc a ha q where
  toFun := f; localRep Q _ hb _ := WLq.ofContDiff ha q hb f hf
  val_ae Q _ hb _ := WLq.val_ofContDiff_ae ha q hb f hf
  restrict_eq hQ _ hb₁ _ _ hb₂ _ := by
    apply WLq.ext <;> apply Lp.ext
    · filter_upwards [WLq.val_restrict_ae hQ (WLq.ofContDiff ha q hb₂ f hf),
        (WLq.val_ofContDiff_ae ha q hb₂ f hf).filter_mono
          (ae_mono (Measure.restrict_mono_set volume hQ)),
        WLq.val_ofContDiff_ae ha q hb₁ f hf] with x h1 h2 h3
      rw [h1, h2, h3]
    · filter_upwards [WLq.weightedGrad_restrict_ae hQ (WLq.ofContDiff ha q hb₂ f hf),
        (WLq.weightedGrad_ofContDiff_ae ha q hb₂ f hf).filter_mono
          (ae_mono (Measure.restrict_mono_set volume hQ)),
        WLq.weightedGrad_ofContDiff_ae ha q hb₁ f hf] with x h1 h2 h3
      rw [h1, h2, h3]

@[simp] theorem WLqLoc.coe_ofContDiff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ((WLqLoc.ofContDiff ha q f hf : WLqLoc a ha q) : E n → ℝ) = f := rfl

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for `IsNonnegEllipticCoeff`: the radial power-weight matrix field
`x \mapsto (1 + ‖x‖^2)^{-\sigma/2} I_n` satisfies `IsNonnegEllipticCoeff` for every `n` and
`\sigma`. -/
theorem exists_isNonnegEllipticCoeff_witness (n : ℕ) (σ : ℝ) :
    IsNonnegEllipticCoeff
      (fun x : E n ↦ (1 + ‖x‖ ^ 2) ^ (-σ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  isNonnegEllipticCoeff_smul_id_of_continuous
    (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun x ↦ Or.inl (by positivity)))
    (fun x ↦ Real.rpow_nonneg (by positivity) _)

/-- Non-vacuity witness for `WLqLoc`: smooth decaying functions `(1 + ‖x‖^2)^{-\mu}` belong to
`W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)`. -/
theorem exists_wLqLoc_witness (n : ℕ) (σ q μ : ℝ) :
    ∃ u : WLqLoc (fun x : E n ↦ (1 + ‖x‖ ^ 2) ^ (-σ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (exists_isNonnegEllipticCoeff_witness n σ) q,
      ∀ x : E n, u x = (1 + ‖x‖ ^ 2) ^ (-μ) := by
  have hsmooth : ContDiff ℝ ∞ (fun x : E n ↦ (1 + ‖x‖ ^ 2) ^ (-μ)) :=
    ContDiff.rpow (contDiff_const.add (contDiff_norm_sq ℝ)) contDiff_const (fun x ↦ by positivity)
  exact ⟨WLqLoc.ofContDiff (exists_isNonnegEllipticCoeff_witness n σ) q _ hsmooth, fun _ ↦ rfl⟩

end Papers.arxiv_2106_08866
