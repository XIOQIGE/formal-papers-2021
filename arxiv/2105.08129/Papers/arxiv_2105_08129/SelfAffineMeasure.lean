module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Solomyak, "Fourier decay for
   homogeneous self-affine measures", arXiv:2105.08129, https://arxiv.org/abs/2105.08129, DOI:
   https://doi.org/10.4171/jfg/119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2105_08129.Defs
public import Papers.arxiv_2105_08129.Pisot

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Homogeneous Self-Affine Measures, Fourier Products, and Pisot Obstruction

This module develops homogeneous self-affine iterated function systems (IFS), their attractors,
affine irreducibility, homogeneous self-affine probability measures
$\mu(A, \mathcal{D}, \mathbf{p})$, and the Pisot obstruction for self-affine Bernoulli convolutions
from §1 of `arXiv:2105.08129`:

1. **Probability vectors** (`IsProbVec`, `IsPosProbVec`): nonnegativity, strict positivity, and
   normalization predicates for finite probability weights.
2. **Contraction matrices, coding maps, attractors, and affine irreducibility**:
   `toEuclideanCLM`, `IsLinearContraction`, `homSelfAffineMap`, `homSelfAffineCoding`,
   `homSelfAffineAttractor`, `IsAffinelyIrreducible`, `IsCyclicFamily`, the equivalence
   `isAffinelyIrreducible_iff_isCyclicFamily` when $0 \in \mathcal{D}$, and preservation of affine
   irreducibility under powers and digit-set images (`IsAffinelyIrreducible.pow_diagInvMatrix`).
3. **Homogeneous self-affine measures**: `bernoulliWordMeasure`, `selfAffineMeasure`,
   concentration on the attractor (`selfAffineMeasure_attractor_compl_eq_zero`), the self-affine
   invariance relation (`selfAffineMeasure_invariant`), the infinite product formula for the
   Fourier transform (`tendsto_fourierMeasure_selfAffineMeasure`), uniqueness of the invariant
   probability measure (`eq_selfAffineMeasure_of_invariant`), and the $n$-fold convolution
   decomposition (`selfAffineMeasure_eq_foldr_conv`).
4. **Diagonal self-affine measures and Pisot obstruction**: `diagInvMatrix`,
   `diagSelfAffineMeasure`, `bernoulliDigits`, `bernoulliSelfAffineMeasure`,
   `not_isRajchman_bernoulliSelfAffineMeasure_of_isPisot`, and the sharp one-dimensional Lebesgue
   exception `isRajchman_bernoulliSelfAffineMeasure_two_half` at $\theta_0 = 2$, $\mathbf{p} =
   (1/2, 1/2)$.

## Main declarations

* `Papers.arxiv_2105_08129.IsProbVec`, `Papers.arxiv_2105_08129.IsPosProbVec`,
  `Papers.arxiv_2105_08129.IsPosProbVec.isProbVec`, `Papers.arxiv_2105_08129.IsPosProbVec.pos`,
  `Papers.arxiv_2105_08129.IsProbVec.le_one`
* `Papers.arxiv_2105_08129.toEuclideanCLM`, `Papers.arxiv_2105_08129.IsLinearContraction`,
  `Papers.arxiv_2105_08129.homSelfAffineMap`, `Papers.arxiv_2105_08129.homSelfAffineCoding`,
  `Papers.arxiv_2105_08129.homSelfAffineAttractor`,
  `Papers.arxiv_2105_08129.IsAffinelyIrreducible`, `Papers.arxiv_2105_08129.IsCyclicFamily`,
  `Papers.arxiv_2105_08129.isAffinelyIrreducible_iff_isCyclicFamily`,
  `Papers.arxiv_2105_08129.IsAffinelyIrreducible.pow_diagInvMatrix`
* `Papers.arxiv_2105_08129.bernoulliWordMeasure`, `Papers.arxiv_2105_08129.selfAffineMeasure`,
  `Papers.arxiv_2105_08129.selfAffineMeasure_attractor_compl_eq_zero`,
  `Papers.arxiv_2105_08129.selfAffineMeasure_invariant`,
  `Papers.arxiv_2105_08129.tendsto_fourierMeasure_selfAffineMeasure`,
  `Papers.arxiv_2105_08129.eq_selfAffineMeasure_of_invariant`,
  `Papers.arxiv_2105_08129.selfAffineMeasure_map_pow`,
  `Papers.arxiv_2105_08129.selfAffineMeasure_eq_foldr_conv`
* `Papers.arxiv_2105_08129.diagInvMatrix`, `Papers.arxiv_2105_08129.diagSelfAffineMeasure`,
  `Papers.arxiv_2105_08129.bernoulliDigits`,
  `Papers.arxiv_2105_08129.bernoulliSelfAffineMeasure`,
  `Papers.arxiv_2105_08129.not_isRajchman_bernoulliSelfAffineMeasure_of_isPisot`,
  `Papers.arxiv_2105_08129.isRajchman_bernoulliSelfAffineMeasure_two_half`

## Source correspondence

Read against `SAF13.tex` (`arXiv:2105.08129`):
* §1 lines 244–253 (homogeneous self-affine IFS, probability vectors, invariant measure
  `\eqref{ssm1}`, attractor $K_{A,\mathcal{D}}$, affine irreducibility, cyclic family):
  `IsProbVec`, `IsPosProbVec`, `IsLinearContraction`, `homSelfAffineMap`, `homSelfAffineCoding`,
  `homSelfAffineAttractor`, `IsAffinelyIrreducible`, `IsCyclicFamily`,
  `isAffinelyIrreducible_iff_isCyclicFamily`, `selfAffineMeasure`, `selfAffineMeasure_invariant`,
  `eq_selfAffineMeasure_of_invariant`.
* §1 lines 259–275 and §1.2 lines 350–356 (infinite convolution `\eqref{eq-conv}` and Fourier
  product `\eqref{eq1}`): `tendsto_fourierMeasure_selfAffineMeasure`, `selfAffineMeasure_map_pow`,
  `selfAffineMeasure_eq_foldr_conv`, `IsAffinelyIrreducible.pow_diagInvMatrix`.
* §1.2 lines 305–309 and line 363 (diagonal self-affine measures, self-affine Bernoulli
  convolutions $\mu(\boldsymbol{\theta}, \mathbf{p})$, and Remark 1.5(a)): `diagInvMatrix`,
  `diagSelfAffineMeasure`, `bernoulliDigits`, `bernoulliSelfAffineMeasure`,
  `not_isRajchman_bernoulliSelfAffineMeasure_of_isPisot`,
  `isRajchman_bernoulliSelfAffineMeasure_two_half`.

## Formalization Notes

* Remark 1.5(a) (`SAF13.tex:363`) states unconditionally that
  $\mu(\boldsymbol{\theta}, \mathbf{p})$ is not Rajchman whenever at least one $\theta_k$ is a
  Pisot number. In dimension $d = 1$ with $\theta_0 = 2$ (a Pisot number) and $\mathbf{p} = (1/2,
  1/2)$, $\mu((2), (1/2, 1/2))$ is Lebesgue measure on $[0, 1]$, which is Rajchman
  (`isRajchman_bernoulliSelfAffineMeasure_two_half`);
  `not_isRajchman_bernoulliSelfAffineMeasure_of_isPisot` therefore includes `θ k ≠ 2 ∨ p 0 ≠ p 1`.
* The derivation of Corollary 1.4 (`SAF13.tex:354`) remarks that affine irreducibility passes from
  $(A, \mathcal{D})$ to $(A^n, A^r \mathcal{D})$ for general $A$ (refuted for
  $A = \mathrm{diag}(1/2, -1/2)$, $n = 2$, $\mathcal{D} = \{0, (1, 1)\}$ in
  `not_isAffinelyIrreducible_pow_two_diag_two_neg_two`); `IsAffinelyIrreducible.pow_diagInvMatrix`
  proves preservation under distinctness of $\theta_i^n$ (`SAF13.tex:343`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_08129

open Filter Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Probability vectors -/

section ProbabilityVectors

/-- A finite real vector `p : Fin m → ℝ` is a *probability vector* if all entries are nonnegative
and sum to `1`. -/
@[expose] def IsProbVec {m : ℕ} (p : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

lemma isProbVec_def {m : ℕ} (p : Fin m → ℝ) :
    IsProbVec p = ((∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1) := rfl

@[simp] lemma isProbVec_iff {m : ℕ} {p : Fin m → ℝ} :
    IsProbVec p ↔ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 := Iff.rfl

/-- A finite real vector `p : Fin m → ℝ` is a *positive probability vector* (`p > 0`) if all
entries are strictly positive and sum to `1`. -/
@[expose] def IsPosProbVec {m : ℕ} (p : Fin m → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧ ∑ j, p j = 1

lemma isPosProbVec_def {m : ℕ} (p : Fin m → ℝ) :
    IsPosProbVec p = ((∀ j, 0 < p j) ∧ ∑ j, p j = 1) := rfl

@[simp] lemma isPosProbVec_iff {m : ℕ} {p : Fin m → ℝ} :
    IsPosProbVec p ↔ (∀ j, 0 < p j) ∧ ∑ j, p j = 1 := Iff.rfl

lemma IsPosProbVec.isProbVec {m : ℕ} {p : Fin m → ℝ} (hp : IsPosProbVec p) : IsProbVec p :=
  ⟨fun j ↦ (hp.1 j).le, hp.2⟩

lemma IsProbVec.neZero {m : ℕ} {p : Fin m → ℝ} (hp : IsProbVec p) : NeZero m := by
  refine ⟨fun hm ↦ ?_⟩; subst hm; have hsum := hp.2; simp at hsum

lemma IsPosProbVec.neZero {m : ℕ} {p : Fin m → ℝ} (hp : IsPosProbVec p) : NeZero m :=
  hp.isProbVec.neZero

lemma IsPosProbVec.pos {m : ℕ} {p : Fin m → ℝ} (hp : IsPosProbVec p) (j : Fin m) : 0 < p j :=
  hp.1 j

lemma IsProbVec.nonneg {m : ℕ} {p : Fin m → ℝ} (hp : IsProbVec p) (j : Fin m) : 0 ≤ p j :=
  hp.1 j

lemma IsProbVec.sum_eq_one {m : ℕ} {p : Fin m → ℝ} (hp : IsProbVec p) : ∑ j, p j = 1 :=
  hp.2

lemma IsProbVec.le_one {m : ℕ} {p : Fin m → ℝ} (hp : IsProbVec p) (j : Fin m) : p j ≤ 1 :=
  (Finset.single_le_sum (fun i _ ↦ hp.1 i) (Finset.mem_univ j)).trans_eq hp.2

end ProbabilityVectors

/-! ### Linear contractions, homogeneous IFS, attractor & affine irreducibility -/

section HomogeneousIFS

/-- The continuous linear map on `EuclideanSpace ℝ (Fin d)` induced by a `d × d` real matrix `A`,
obtained by conjugating `Dynamics.matrixToCLM A` by `WithLp.linearEquiv 2 ℝ (Fin d → ℝ)`. -/
@[expose] def toEuclideanCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    (((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap).comp
      ((Dynamics.matrixToCLM A).toLinearMap.comp
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap))

lemma toEuclideanCLM_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    toEuclideanCLM A =
      LinearMap.toContinuousLinearMap
        (((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap).comp
          ((Dynamics.matrixToCLM A).toLinearMap.comp
            (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)) := rfl

@[simp] lemma toEuclideanCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    toEuclideanCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

@[simp] lemma toEuclideanCLM_one {d : ℕ} :
    toEuclideanCLM (1 : Matrix (Fin d) (Fin d) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x i
  simp

@[simp] lemma toEuclideanCLM_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toEuclideanCLM (A * B) = (toEuclideanCLM A).comp (toEuclideanCLM B) := by
  ext x i
  simp [mulVec_mulVec]

@[simp] lemma toEuclideanCLM_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    toEuclideanCLM (A ^ n) = (toEuclideanCLM A) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, toEuclideanCLM_one, ContinuousLinearMap.one_def]
  | succ n ih => rw [_root_.pow_succ, toEuclideanCLM_mul, ih, _root_.pow_succ]; rfl

/-- The Hilbert-space adjoint of `toEuclideanCLM A` is `toEuclideanCLM Aᵀ`. -/
lemma toEuclideanCLM_adjoint {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (toEuclideanCLM A).adjoint = toEuclideanCLM Aᵀ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_mulVec, vecMul_transpose]

/-- A real `d × d` matrix `A` is an *invertible linear contraction* if `A` is nonsingular and
`A⁻¹` is expanding in the sense of `Dynamics.IsExpandingMatrix`. -/
@[expose] def IsLinearContraction {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsUnit A.det ∧ Dynamics.IsExpandingMatrix A⁻¹

lemma isLinearContraction_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    IsLinearContraction A = (IsUnit A.det ∧ Dynamics.IsExpandingMatrix A⁻¹) := rfl

@[simp] lemma isLinearContraction_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    IsLinearContraction A ↔ IsUnit A.det ∧ Dynamics.IsExpandingMatrix A⁻¹ := Iff.rfl

private lemma supNorm_le_euclideanNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x.ofLp‖ ≤ ‖x‖ := by
  refine pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.mpr fun i ↦ ?_
  simpa using PiLp.norm_apply_le x i

private lemma euclideanNorm_le_sqrt_mul_supNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * ‖x.ofLp‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * ‖x.ofLp‖ ^ 2 := by
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖x.ofLp‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x.ofLp i) 2
      _ = (d : ℝ) * ‖x.ofLp‖ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ‖x.ofLp‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * Real.sqrt (‖x.ofLp‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * ‖x.ofLp‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Powers of an invertible linear contraction decay exponentially in Euclidean operator norm. -/
lemma IsLinearContraction.exists_norm_pow_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) :
    ∃ c > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖(toEuclideanCLM A) ^ n‖ ≤ c * r ^ n := by
  obtain ⟨c₀, hc₀, η, hη, hbound⟩ := hA.2.exists_norm_bound
  have hη_pos : 0 < η := zero_lt_one.trans hη
  refine ⟨Real.sqrt d * c₀ + 1, by positivity, η⁻¹, ⟨inv_pos.mpr hη_pos, inv_lt_one_of_one_lt₀ hη⟩,
    fun n ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hinv_inv : A⁻¹⁻¹ = A := Matrix.nonsing_inv_nonsing_inv A hA.1
  have hvec : ‖(A ^ n) *ᵥ x.ofLp‖ ≤ c₀ * (η ^ n)⁻¹ * ‖x.ofLp‖ := by
    have hb := Dynamics.IsExpandingMatrix.norm_mulVec_pow_le hbound n x.ofLp
    rwa [hinv_inv] at hb
  calc ‖((toEuclideanCLM A) ^ n) x‖
      = ‖WithLp.toLp 2 ((A ^ n) *ᵥ x.ofLp)‖ := by rw [← toEuclideanCLM_pow, toEuclideanCLM_apply]
    _ ≤ Real.sqrt d * ‖(A ^ n) *ᵥ x.ofLp‖ := euclideanNorm_le_sqrt_mul_supNorm _
    _ ≤ Real.sqrt d * (c₀ * (η ^ n)⁻¹ * ‖x.ofLp‖) :=
        mul_le_mul_of_nonneg_left hvec (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt d * (c₀ * (η⁻¹) ^ n * ‖x‖) := by
        rw [inv_pow]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (supNorm_le_euclideanNorm x) (by positivity))
          (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt d * c₀ + 1) * (η⁻¹) ^ n * ‖x‖ := by
        have h1 : Real.sqrt d * c₀ ≤ Real.sqrt d * c₀ + 1 := le_add_of_nonneg_right zero_le_one
        have h2 : (Real.sqrt d * c₀) * ((η⁻¹) ^ n * ‖x‖) ≤
            (Real.sqrt d * c₀ + 1) * ((η⁻¹) ^ n * ‖x‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        linarith

/-- Positive powers of a linear contraction are linear contractions. -/
lemma IsLinearContraction.pow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) {n : ℕ} (hn : 1 ≤ n) :
    IsLinearContraction (A ^ n) := by
  refine ⟨by rw [det_pow]; exact hA.1.pow n, ?_⟩
  rw [Dynamics.inv_pow_eq_pow_inv hA.1 n]
  exact hA.2.pow (Nat.succ_le_iff.mp hn)

/-- The homogeneous affine contraction $f_a(x) = A x + a$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def homSelfAffineMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  toEuclideanCLM A x + a

lemma homSelfAffineMap_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a x : EuclideanSpace ℝ (Fin d)) :
    homSelfAffineMap A a x = toEuclideanCLM A x + a := rfl

@[simp] lemma homSelfAffineMap_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a x : EuclideanSpace ℝ (Fin d)) :
    homSelfAffineMap A a x = toEuclideanCLM A x + a := rfl

/-- The coding map $\pi_{A, a}(\omega) = \sum_{n = 0}^\infty A^n a_{\omega_n}$ from
`ℕ → Fin m` into `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def homSelfAffineCoding {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin m) : EuclideanSpace ℝ (Fin d) :=
  ∑' n : ℕ, ((toEuclideanCLM A) ^ n) (a (ω n))

lemma homSelfAffineCoding_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin m) :
    homSelfAffineCoding A a ω = ∑' n : ℕ, ((toEuclideanCLM A) ^ n) (a (ω n)) := rfl

/-- The attractor $K_{A, \mathcal{D}} = \mathrm{range}(\pi_{A, a})$ of a homogeneous self-affine
IFS in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def homSelfAffineAttractor {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (homSelfAffineCoding A a)

lemma homSelfAffineAttractor_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) :
    homSelfAffineAttractor A a = Set.range (homSelfAffineCoding A a) := rfl

lemma summable_homSelfAffineCoding {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin m) :
    Summable (fun n : ℕ ↦ ((toEuclideanCLM A) ^ n) (a (ω n))) := by
  obtain ⟨c, hc, r, hr, hbound⟩ := hA.exists_norm_pow_le
  let B : ℝ := ∑ j : Fin m, ‖a j‖
  have hterm : ∀ n : ℕ, ‖((toEuclideanCLM A) ^ n) (a (ω n))‖ ≤ (c * B) * r ^ n := fun n ↦ by
    have ha_le : ‖a (ω n)‖ ≤ B :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ (ω n))
    calc ‖((toEuclideanCLM A) ^ n) (a (ω n))‖
        ≤ ‖(toEuclideanCLM A) ^ n‖ * ‖a (ω n)‖ := ((toEuclideanCLM A) ^ n).le_opNorm _
      _ ≤ (c * r ^ n) * B := mul_le_mul (hbound n) ha_le (norm_nonneg _)
          (mul_nonneg hc.le (pow_nonneg hr.1.le n))
      _ = (c * B) * r ^ n := by ring
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (c * B)) hterm

lemma continuous_homSelfAffineCoding {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d)) :
    Continuous (homSelfAffineCoding A a) := by
  obtain ⟨c, hc, r, hr, hbound⟩ := hA.exists_norm_pow_le
  let B : ℝ := ∑ j : Fin m, ‖a j‖
  refine continuous_tsum (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (c * B)) fun n ω ↦ ?_
  · exact ((toEuclideanCLM A) ^ n).continuous.comp
      (continuous_of_discreteTopology.comp (continuous_apply n))
  · have ha_le : ‖a (ω n)‖ ≤ B :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ (ω n))
    calc ‖((toEuclideanCLM A) ^ n) (a (ω n))‖
        ≤ ‖(toEuclideanCLM A) ^ n‖ * ‖a (ω n)‖ := ((toEuclideanCLM A) ^ n).le_opNorm _
      _ ≤ (c * r ^ n) * B := mul_le_mul (hbound n) ha_le (norm_nonneg _)
          (mul_nonneg hc.le (pow_nonneg hr.1.le n))
      _ = (c * B) * r ^ n := by ring

lemma homSelfAffineCoding_cons {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (j : Fin m) (ω : ℕ → Fin m) :
    homSelfAffineCoding A a (fun k ↦ Nat.casesOn k j ω) =
      homSelfAffineMap A (a j) (homSelfAffineCoding A a ω) := by
  rw [homSelfAffineCoding_def, (summable_homSelfAffineCoding hA a _).tsum_eq_zero_add]
  simp only [Nat.rec_zero, pow_zero, one_apply_eq_self]
  have hshift : (fun n : ℕ ↦ ((toEuclideanCLM A) ^ (n + 1)) (a (ω n))) =
      fun n : ℕ ↦ toEuclideanCLM A (((toEuclideanCLM A) ^ n) (a (ω n))) := by
    funext n; rw [pow_succ', mul_apply_eq_comp]
  rw [hshift, ← (toEuclideanCLM A).map_tsum (summable_homSelfAffineCoding hA a ω),
    ← homSelfAffineCoding_def, homSelfAffineMap_apply, add_comm]

/-- A homogeneous self-affine IFS is *affinely irreducible* if its attractor is not contained in
any proper affine subspace of `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsAffinelyIrreducible {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
    homSelfAffineAttractor A a ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) → S = ⊤

lemma isAffinelyIrreducible_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsAffinelyIrreducible A a =
      (∀ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        homSelfAffineAttractor A a ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) → S = ⊤) := rfl

/-- A digit family `a : Fin m → EuclideanSpace ℝ (Fin d)` is *cyclic* for `A` if the vectors
`A^n a_j` (`n ≥ 0`, `j : Fin m`) span `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsCyclicFamily {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  Submodule.span ℝ {x | ∃ (n : ℕ) (j : Fin m), x = ((toEuclideanCLM A) ^ n) (a j)} = ⊤

lemma isCyclicFamily_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsCyclicFamily A a =
      (Submodule.span ℝ {x | ∃ (n : ℕ) (j : Fin m), x = ((toEuclideanCLM A) ^ n) (a j)} = ⊤) :=
  rfl

/-- When $0 \in \mathcal{D}$, affine irreducibility of $(A, \mathcal{D})$ is equivalent to
$\mathcal{D}$ being a cyclic family for $A$. -/
theorem isAffinelyIrreducible_iff_isCyclicFamily {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) {a : Fin m → EuclideanSpace ℝ (Fin d)} (h0 : ∃ j₀, a j₀ = 0) :
    IsAffinelyIrreducible A a ↔ IsCyclicFamily A a := by
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ {x | ∃ (n : ℕ) (j : Fin m), x = ((toEuclideanCLM A) ^ n) (a j)}
  constructor
  · intro hirr
    have hsub : homSelfAffineAttractor A a ⊆
        (V.toAffineSubspace : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨ω, rfl⟩
      change homSelfAffineCoding A a ω ∈ (V : Set (EuclideanSpace ℝ (Fin d)))
      refine (Submodule.isClosed_of_finiteDimensional V).mem_of_tendsto
        (summable_homSelfAffineCoding hA a ω).hasSum.tendsto_sum_nat
        (Eventually.of_forall fun N ↦ V.sum_mem fun n _ ↦ ?_)
      exact Submodule.subset_span ⟨n, ω n, rfl⟩
    have htop : V.toAffineSubspace = ⊤ := hirr V.toAffineSubspace hsub
    have hset := congrArg
      (fun S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) ↦ (S : Set (EuclideanSpace ℝ (Fin d))))
      htop
    exact SetLike.ext' (by simpa using hset)
  · intro hcyc S hS
    obtain ⟨j₀, hj₀⟩ := h0
    have hzero_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ (S : Set (EuclideanSpace ℝ (Fin d))) := by
      refine hS ⟨fun _ ↦ j₀, ?_⟩; simp [homSelfAffineCoding_def, hj₀]
    have hS_eq : (S : Set (EuclideanSpace ℝ (Fin d))) = (S.direction : Set _) := by
      ext x
      exact ⟨fun hx ↦ by simpa using AffineSubspace.vsub_mem_direction hx hzero_mem,
        fun hx ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction hx hzero_mem⟩
    have hgen : {x | ∃ (n : ℕ) (j : Fin m), x = ((toEuclideanCLM A) ^ n) (a j)} ⊆
        (S.direction : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨n, j, rfl⟩
      rw [← hS_eq]
      refine hS ⟨fun k ↦ if k = n then j else j₀, ?_⟩
      rw [homSelfAffineCoding_def, tsum_eq_single n]
      · simp
      · intro k hk; simp [hk, hj₀]
    have hdir_top : S.direction = ⊤ := by
      rw [eq_top_iff, ← hcyc]; exact Submodule.span_le.mpr hgen
    have htop_dir : (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))).direction = ⊤ :=
      AffineSubspace.direction_top ℝ _ _
    exact AffineSubspace.ext_of_direction_eq (hdir_top.trans htop_dir.symm)
      ⟨0, hzero_mem, AffineSubspace.mem_top ℝ _ 0⟩

private def euclideanLinearEquiv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := toEuclideanCLM A
  invFun := toEuclideanCLM A⁻¹
  left_inv x := by ext i; simp [mulVec_mulVec, nonsing_inv_mul A hA]
  right_inv x := by ext i; simp [mulVec_mulVec, mul_nonsing_inv A hA]
  map_add' := map_add _
  map_smul' := map_smul _

private lemma isAffinelyIrreducible_image_affineEquiv {d m : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {a a' : Fin m → EuclideanSpace ℝ (Fin d)}
    (hattr : homSelfAffineAttractor B a' = T '' homSelfAffineAttractor B a) :
    IsAffinelyIrreducible B a' ↔ IsAffinelyIrreducible B a := by
  constructor
  · intro hirr S hS
    have hS' : homSelfAffineAttractor B a' ⊆ (S.map T.toAffineMap : Set _) := by
      rw [hattr, AffineSubspace.coe_map]; exact Set.image_mono hS
    have htop := hirr (S.map T.toAffineMap) hS'
    ext x; simp only [AffineSubspace.mem_top, iff_true]
    have hx : T x ∈ (S.map T.toAffineMap : Set _) := htop ▸ AffineSubspace.mem_top ℝ _ _
    rcases (AffineSubspace.mem_map).mp hx with ⟨y, hy, hyx⟩
    exact T.injective hyx ▸ hy
  · intro hirr S hS
    rw [hattr] at hS
    have hS' : homSelfAffineAttractor B a ⊆ (S.comap T.toAffineMap : Set _) := by
      rintro x hx; rw [SetLike.mem_coe, AffineSubspace.mem_comap]; exact hS ⟨x, hx, rfl⟩
    have htop := hirr (S.comap T.toAffineMap) hS'
    ext x; simp only [AffineSubspace.mem_top, iff_true]
    have hx : T.symm x ∈ (S.comap T.toAffineMap : Set _) := htop ▸ AffineSubspace.mem_top ℝ _ _
    rw [SetLike.mem_coe, AffineSubspace.mem_comap] at hx; simpa using hx

/-- Applying an invertible power of `A` to the digit set preserves affine irreducibility for any
matrix `B` commuting with `A`. -/
lemma IsAffinelyIrreducible.image_pow_image {d m : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) (hB : IsLinearContraction B) (hcomm : Commute A B)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    IsAffinelyIrreducible B (fun j ↦ ((toEuclideanCLM A) ^ r) (a j)) ↔
      IsAffinelyIrreducible B a := by
  have hL_apply : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ((euclideanLinearEquiv hA) ^ k) x = ((toEuclideanCLM A) ^ k) x := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; rfl
  have hcomm_clm : ∀ k : ℕ, ((toEuclideanCLM B) ^ k) ∘ ((toEuclideanCLM A) ^ r) =
      ((toEuclideanCLM A) ^ r) ∘ ((toEuclideanCLM B) ^ k) := fun k ↦ by
    ext x i
    have h1 := congrFun (congrArg (fun M : Matrix _ _ ℝ ↦ M *ᵥ x.ofLp) (hcomm.symm.pow_pow k r)) i
    simpa [← toEuclideanCLM_pow, ← toEuclideanCLM_mul, mulVec_mulVec] using h1
  refine isAffinelyIrreducible_image_affineEquiv ((euclideanLinearEquiv hA) ^ r).toAffineEquiv ?_
  ext y
  simp only [homSelfAffineAttractor_def, mem_range, mem_image]
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨homSelfAffineCoding B a ω, ⟨ω, rfl⟩, ?_⟩
    change ((euclideanLinearEquiv hA) ^ r) (homSelfAffineCoding B a ω) = _
    rw [hL_apply, homSelfAffineCoding_def, homSelfAffineCoding_def,
      ((toEuclideanCLM A) ^ r).map_tsum (summable_homSelfAffineCoding hB a ω)]
    congr 1; funext n; exact (congrFun (hcomm_clm n) (a (ω n))).symm
  · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
    refine ⟨ω, ?_⟩
    change _ = ((euclideanLinearEquiv hA) ^ r) (homSelfAffineCoding B a ω)
    rw [hL_apply, homSelfAffineCoding_def, homSelfAffineCoding_def,
      ((toEuclideanCLM A) ^ r).map_tsum (summable_homSelfAffineCoding hB a ω)]
    congr 1; funext n; exact congrFun (hcomm_clm n) (a (ω n))

private lemma isAffinelyIrreducible_sub_const_iff {d m : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsLinearContraction B) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    IsAffinelyIrreducible B (fun j ↦ a j - c) ↔ IsAffinelyIrreducible B a := by
  let shift : EuclideanSpace ℝ (Fin d) := ∑' n : ℕ, ((toEuclideanCLM B) ^ n) c
  have hsumm_c : Summable (fun n : ℕ ↦ ((toEuclideanCLM B) ^ n) c) :=
    summable_homSelfAffineCoding hB (fun _ : Fin 1 ↦ c) (fun _ ↦ 0)
  let T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.vaddConst ℝ (-shift)
  refine isAffinelyIrreducible_image_affineEquiv T ?_
  ext y
  simp only [homSelfAffineAttractor_def, mem_range, mem_image]
  have hcode : ∀ ω : ℕ → Fin m,
      homSelfAffineCoding B (fun j ↦ a j - c) ω = T (homSelfAffineCoding B a ω) := fun ω ↦ by
    rw [homSelfAffineCoding_def, homSelfAffineCoding_def]
    have hterm : (fun n : ℕ ↦ ((toEuclideanCLM B) ^ n) (a (ω n) - c)) =
        fun n : ℕ ↦ ((toEuclideanCLM B) ^ n) (a (ω n)) - ((toEuclideanCLM B) ^ n) c := by
      funext n; exact map_sub ((toEuclideanCLM B) ^ n) (a (ω n)) c
    rw [hterm, (summable_homSelfAffineCoding hB a ω).tsum_sub hsumm_c]
    simp only [T, AffineEquiv.vaddConst_apply, vadd_eq_add, add_comm, shift, sub_eq_add_neg]
  exact ⟨fun ⟨ω, h⟩ ↦ ⟨homSelfAffineCoding B a ω, ⟨ω, rfl⟩, h ▸ (hcode ω).symm⟩,
    fun ⟨_, ⟨ω, rfl⟩, h⟩ ↦ ⟨ω, h ▸ hcode ω⟩⟩

end HomogeneousIFS

/-! ### Homogeneous self-affine measures -/

section SelfAffineMeasure

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, Measure.map_add _ _ hf, ih]

/-- The single-step discrete probability measure $\sum_{j=1}^m p_j \delta_j$ on `Fin m`. -/
@[expose] def bernoulliDigitMeasure {m : ℕ} (p : Fin m → ℝ) : Measure (Fin m) :=
  ∑ j : Fin m, ENNReal.ofReal (p j) • Measure.dirac j

theorem isProbabilityMeasure_bernoulliDigitMeasure {m : ℕ} (p : Fin m → ℝ) (hp : IsProbVec p) :
    IsProbabilityMeasure (bernoulliDigitMeasure p) where
  measure_univ := by
    rw [bernoulliDigitMeasure, finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp.1 j), hp.2, ENNReal.ofReal_one]

/-- The infinite product Bernoulli measure $\mathbf{p}^{\otimes \mathbb{N}}$ on `ℕ → Fin m`. -/
@[expose] def bernoulliWordMeasure {m : ℕ} (p : Fin m → ℝ) : Measure (ℕ → Fin m) := by
  classical
  exact if hp : IsProbVec p then
    have inst_prob : ∀ _ : ℕ, IsProbabilityMeasure (bernoulliDigitMeasure p) := fun _ ↦
      isProbabilityMeasure_bernoulliDigitMeasure p hp
    Measure.infinitePi fun _ : ℕ ↦ bernoulliDigitMeasure p
  else 0

lemma bernoulliWordMeasure_eq_infinitePi {m : ℕ} {p : Fin m → ℝ} (hp : IsProbVec p) :
    let _ : ∀ _ : ℕ, IsProbabilityMeasure (bernoulliDigitMeasure p) := fun _ ↦
      isProbabilityMeasure_bernoulliDigitMeasure p hp
    bernoulliWordMeasure p = Measure.infinitePi fun _ : ℕ ↦ bernoulliDigitMeasure p := by
  classical
  simp only [bernoulliWordMeasure, hp, ↓reduceDIte]

theorem isProbabilityMeasure_bernoulliWordMeasure {m : ℕ} (p : Fin m → ℝ) (hp : IsProbVec p) :
    IsProbabilityMeasure (bernoulliWordMeasure p) := by
  have inst_prob : ∀ _ : ℕ, IsProbabilityMeasure (bernoulliDigitMeasure p) := fun _ ↦
    isProbabilityMeasure_bernoulliDigitMeasure p hp
  rw [bernoulliWordMeasure_eq_infinitePi hp]
  infer_instance

/-- The homogeneous self-affine measure $\mu(A, \mathcal{D}, \mathbf{p}) =
(\pi_{A, a})_* (\mathbf{p}^{\otimes \mathbb{N}})$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def selfAffineMeasure {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (bernoulliWordMeasure p).map (homSelfAffineCoding A a)

lemma selfAffineMeasure_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) :
    selfAffineMeasure A a p = (bernoulliWordMeasure p).map (homSelfAffineCoding A a) := rfl

theorem isProbabilityMeasure_selfAffineMeasure {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (hp : IsProbVec p) :
    IsProbabilityMeasure (selfAffineMeasure A a p) := by
  have inst_word := isProbabilityMeasure_bernoulliWordMeasure p hp
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_homSelfAffineCoding hA a).measurable.aemeasurable).mpr inst_word

/-- Every homogeneous self-affine measure assigns zero mass to the complement of its attractor. -/
theorem selfAffineMeasure_attractor_compl_eq_zero {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) :
    selfAffineMeasure A a p (homSelfAffineAttractor A a)ᶜ = 0 := by
  have hcomp : IsCompact (homSelfAffineAttractor A a) :=
    isCompact_range (continuous_homSelfAffineCoding hA a)
  rw [selfAffineMeasure_def,
    Measure.map_apply (continuous_homSelfAffineCoding hA a).measurable hcomp.measurableSet.compl,
    homSelfAffineAttractor_def, Set.preimage_compl, Set.preimage_range, Set.compl_univ,
    measure_empty]

private lemma bernoulliWordMeasure_eq_sum_map_cons {m : ℕ} {p : Fin m → ℝ} (hp : IsProbVec p) :
    bernoulliWordMeasure p =
      ∑ j : Fin m, ENNReal.ofReal (p j) •
        (bernoulliWordMeasure p).map (fun ω k ↦ Nat.casesOn (motive := fun _ ↦ Fin m) k j ω) := by
  have inst_prob : ∀ _ : ℕ, IsProbabilityMeasure (bernoulliDigitMeasure p) := fun _ ↦
    isProbabilityMeasure_bernoulliDigitMeasure p hp
  rw [bernoulliWordMeasure_eq_infinitePi hp]
  refine (Measure.eq_infinitePi (hμ := inst_prob)
    (fun _ : ℕ ↦ bernoulliDigitMeasure p) fun s t ht ↦ ?_).symm
  classical
  have hmeas_cons : ∀ j : Fin m,
      Measurable (fun (ω : ℕ → Fin m) k ↦ Nat.casesOn (motive := fun _ ↦ Fin m) k j ω) :=
    fun j ↦ measurable_pi_iff.mpr fun k : ℕ ↦ by
      cases k with
      | zero => exact measurable_const
      | succ k => exact measurable_pi_apply k
  have hpi_meas : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul]
  let s' : Finset ℕ := (s.erase 0).image Nat.pred
  have hprod_s' : ∏ k ∈ s', bernoulliDigitMeasure p (t (k + 1)) =
      ∏ k ∈ s.erase 0, bernoulliDigitMeasure p (t k) := by
    refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      rcases Finset.mem_erase.mp hi with ⟨hi0, his⟩
      rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k', rfl⟩
      simpa [Finset.mem_erase] using his
    · intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hi0, his⟩
      rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k', rfl⟩
      exact ⟨k', Finset.mem_image.mpr ⟨k' + 1, hi, rfl⟩, rfl⟩
  have hterm : ∀ j : Fin m,
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliDigitMeasure p).map
        (fun ω k ↦ Nat.casesOn (motive := fun _ ↦ Fin m) k j ω) ((s : Set ℕ).pi t) =
        (if j ∈ (if 0 ∈ s then t 0 else Set.univ) then 1 else 0) *
          ∏ k ∈ s.erase 0, bernoulliDigitMeasure p (t k) := fun j ↦ by
    rw [Measure.map_apply (hmeas_cons j) hpi_meas]
    by_cases hj : j ∈ (if 0 ∈ s then t 0 else Set.univ)
    · simp only [hj, ↓reduceIte, one_mul]
      have hpre : (fun (ω : ℕ → Fin m) k ↦ Nat.casesOn (motive := fun _ ↦ Fin m) k j ω) ⁻¹'
          ((s : Set ℕ).pi t) = (s' : Set ℕ).pi (fun k ↦ t (k + 1)) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_image,
          Finset.mem_erase]
        refine ⟨fun h k ⟨i, ⟨hi0, his⟩, hik⟩ ↦ ?_, fun h i his ↦ ?_⟩
        · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k', rfl⟩
          simp only [Nat.pred_succ] at hik; subst hik
          simpa using h (k' + 1) his
        · rcases eq_or_ne i 0 with rfl | hi0
          · simpa [his] using hj
          · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k', rfl⟩
            simpa using h k' ⟨k' + 1, ⟨hi0, his⟩, Nat.pred_succ k'⟩
      rw [hpre, Measure.infinitePi_pi (hμ := inst_prob) _ (fun k _ ↦ ht (k + 1)), hprod_s']
    · simp only [hj, ↓reduceIte, zero_mul]
      have h0 : 0 ∈ s ∧ j ∉ t 0 := by
        by_cases h0s : 0 ∈ s
        · simp only [h0s, ↓reduceIte] at hj; exact ⟨h0s, hj⟩
        · simp only [h0s, ↓reduceIte, Set.mem_univ, not_true_eq_false] at hj
      have hpre : (fun (ω : ℕ → Fin m) k ↦ Nat.casesOn (motive := fun _ ↦ Fin m) k j ω) ⁻¹'
          ((s : Set ℕ).pi t) = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_empty_iff_false,
          iff_false, not_forall]
        exact ⟨0, h0.1, by simpa using h0.2⟩
      rw [hpre, measure_empty]
  simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
  by_cases h0 : 0 ∈ s
  · have hsum0 : (∑ j : Fin m, ENNReal.ofReal (p j) *
        (if j ∈ (if 0 ∈ s then t 0 else Set.univ) then 1 else 0)) =
        bernoulliDigitMeasure p (t 0) := by
      simp [bernoulliDigitMeasure, h0, Set.indicator_apply]
    rw [hsum0]; exact Finset.mul_prod_erase s (fun k ↦ bernoulliDigitMeasure p (t k)) h0
  · have hsum0 : (∑ j : Fin m, ENNReal.ofReal (p j) *
        (if j ∈ (if 0 ∈ s then t 0 else Set.univ) then 1 else 0)) = 1 := by
      simp only [h0, ↓reduceIte, Set.mem_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp.1 j), hp.2, ENNReal.ofReal_one]
    rw [hsum0, one_mul, Finset.erase_eq_of_notMem h0]

/-- Invariance identity `\eqref{ssm1}`:
$\mu(A, \mathcal{D}, \mathbf{p}) = \sum_{j=1}^m p_j \, (f_j)_* \mu(A, \mathcal{D}, \mathbf{p})$. -/
theorem selfAffineMeasure_invariant {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (hp : IsProbVec p) :
    selfAffineMeasure A a p =
      ∑ j : Fin m, ENNReal.ofReal (p j) •
        (selfAffineMeasure A a p).map (homSelfAffineMap A (a j)) := by
  have hcode_meas : Measurable (homSelfAffineCoding A a) :=
    (continuous_homSelfAffineCoding hA a).measurable
  have hmap_meas : ∀ j : Fin m, Measurable (homSelfAffineMap A (a j)) := fun j ↦
    ((toEuclideanCLM A).continuous.add continuous_const).measurable
  have hcons_meas : ∀ j : Fin m,
      Measurable (fun (ω : ℕ → Fin m) k ↦ Nat.casesOn (motive := fun _ ↦ Fin m) k j ω) :=
    fun j ↦ measurable_pi_iff.mpr fun k : ℕ ↦ by
      cases k with
      | zero => exact measurable_const
      | succ k => exact measurable_pi_apply k
  rw [selfAffineMeasure_def]
  conv_lhs => rw [bernoulliWordMeasure_eq_sum_map_cons hp]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hcode_meas hE, finset_sum_measure_apply, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]; congr 1
  rw [← Measure.map_apply hcode_meas hE, Measure.map_map hcode_meas (hcons_meas j),
    Measure.map_map (hmap_meas j) hcode_meas]
  congr 2; funext ω; exact homSelfAffineCoding_cons hA a j ω

/-- Infinite product formula `\eqref{eq1}` for the Fourier transform of a homogeneous self-affine
measure: $\widehat{\mu}(\xi) = \prod_{n=0}^\infty \sum_{j=1}^m p_j
e^{-2\pi i \langle \xi, A^n a_j\rangle}$. -/
theorem tendsto_fourierMeasure_selfAffineMeasure {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (hp : IsProbVec p) (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun N : ℕ ↦ ∏ n ∈ Finset.range N,
        ∑ j : Fin m, (p j : ℂ) * expChar ξ (((toEuclideanCLM A) ^ n) (a j)))
      atTop (𝓝 (fourierMeasure (selfAffineMeasure A a p) ξ)) := by
  have inst_prob : ∀ _ : ℕ, IsProbabilityMeasure (bernoulliDigitMeasure p) := fun _ ↦
    isProbabilityMeasure_bernoulliDigitMeasure p hp
  have inst_word := isProbabilityMeasure_bernoulliWordMeasure p hp
  have hcode_meas : Measurable (homSelfAffineCoding A a) :=
    (continuous_homSelfAffineCoding hA a).measurable
  have hfour_eq : fourierMeasure (selfAffineMeasure A a p) ξ =
      ∫ ω, expChar ξ (homSelfAffineCoding A a ω) ∂(bernoulliWordMeasure p) := by
    rw [fourierMeasure_def, selfAffineMeasure_def,
      integral_map hcode_meas.aemeasurable (measurable_expChar ξ).aestronglyMeasurable]
  rw [hfour_eq]
  let S : ℕ → (ℕ → Fin m) → EuclideanSpace ℝ (Fin d) := fun N ω ↦
    ∑ n ∈ Finset.range N, ((toEuclideanCLM A) ^ n) (a (ω n))
  have hprod_eq : ∀ N : ℕ,
      (∏ n ∈ Finset.range N,
        ∑ j : Fin m, (p j : ℂ) * expChar ξ (((toEuclideanCLM A) ^ n) (a j))) =
        ∫ ω, expChar ξ (S N ω) ∂(bernoulliWordMeasure p) := fun N ↦ by
    have hexp_prod : ∀ ω : ℕ → Fin m,
        expChar ξ (S N ω) =
          ∏ n ∈ Finset.range N, expChar ξ (((toEuclideanCLM A) ^ n) (a (ω n))) := fun ω ↦ by
      dsimp [S]; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, expChar_add_right, ih]
    simp_rw [hexp_prod]
    rw [bernoulliWordMeasure_eq_infinitePi hp]
    let g : (Finset.range N → Fin m) → ℂ := fun y ↦
      ∏ n : Finset.range N, expChar ξ (((toEuclideanCLM A) ^ (n : ℕ)) (a (y n)))
    have hg_eq : ∀ ω : ℕ → Fin m,
        (∏ n ∈ Finset.range N, expChar ξ (((toEuclideanCLM A) ^ n) (a (ω n)))) =
          g ((Finset.range N).restrict ω) := fun ω ↦
      (Finset.prod_coe_sort (Finset.range N)
        (fun n ↦ expChar ξ (((toEuclideanCLM A) ^ n) (a (ω n))))).symm
    simp_rw [hg_eq]
    have inst_digit : IsProbabilityMeasure (bernoulliDigitMeasure p) := inst_prob 0
    rw [integral_restrict_infinitePi (hμ := inst_prob) (fun _ ↦ bernoulliDigitMeasure p)
        (by fun_prop : AEStronglyMeasurable g _),
      MeasureTheory.integral_fintype_prod_eq_prod
        (fun (n : Finset.range N) (j : Fin m) ↦ expChar ξ (((toEuclideanCLM A) ^ (n : ℕ)) (a j))),
      Finset.prod_coe_sort (Finset.range N)
        (fun n ↦ ∫ x, expChar ξ (((toEuclideanCLM A) ^ n) (a x)) ∂bernoulliDigitMeasure p)]
    refine Finset.prod_congr rfl fun n _ ↦ ?_; dsimp [bernoulliDigitMeasure]
    suffices h : ∀ s : Finset (Fin m),
        (∫ x, expChar ξ (((toEuclideanCLM A) ^ n) (a x))
          ∂∑ j ∈ s, ENNReal.ofReal (p j) • Measure.dirac j) =
          ∑ j ∈ s, (p j : ℂ) * expChar ξ (((toEuclideanCLM A) ^ n) (a j)) from (h Finset.univ).symm
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have h1 : IsFiniteMeasure (ENNReal.ofReal (p j) • Measure.dirac j) := ⟨by simp⟩
      have h2 : IsFiniteMeasure (∑ k ∈ s, ENNReal.ofReal (p k) • Measure.dirac k) := ⟨by simp⟩
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp.1 j),
        Complex.real_smul, ih]
  simp_rw [hprod_eq]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ by
      have hmeas_S : Measurable (S N) := by dsimp [S]; fun_prop
      exact ((measurable_expChar ξ).comp hmeas_S).aestronglyMeasurable)
    (integrable_const 1)
    (fun N ↦ ae_of_all _ fun ω ↦ by simp)
    (ae_of_all _ fun ω ↦ ?_)
  exact (continuous_expChar ξ).continuousAt.tendsto.comp
    (summable_homSelfAffineCoding hA a ω).hasSum.tendsto_sum_nat

private lemma inner_adjoint_pow {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    ⟪(T.adjoint ^ N) ξ, x⟫_ℝ = ⟪ξ, (T ^ N) x⟫_ℝ := by
  induction N generalizing ξ x with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_left, ih]

/-- Uniqueness of the invariant probability measure (`SAF13.tex:246-249`): any Borel probability
measure $\nu$ on `EuclideanSpace ℝ (Fin d)` satisfying $\nu = \sum_{j=1}^m p_j (f_j)_* \nu$
coincides with $\mu(A, \mathcal{D}, \mathbf{p})$. -/
theorem eq_selfAffineMeasure_of_invariant {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (hp : IsProbVec p)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : ν = ∑ j : Fin m, ENNReal.ofReal (p j) • ν.map (homSelfAffineMap A (a j))) :
    ν = selfAffineMeasure A a p := by
  have inst_self := isProbabilityMeasure_selfAffineMeasure hA a p hp
  refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  have hstep : ∀ ζ : EuclideanSpace ℝ (Fin d),
      fourierMeasure ν ζ =
        (∑ j : Fin m, (p j : ℂ) * expChar ζ (a j)) *
          fourierMeasure ν ((toEuclideanCLM A).adjoint ζ) := fun ζ ↦ by
    have hfin : ∀ j ∈ Finset.univ,
        IsFiniteMeasure (ENNReal.ofReal (p j) • ν.map (homSelfAffineMap A (a j))) :=
      fun j _ ↦ ⟨by simp [ENNReal.ofReal_lt_top]⟩
    have hsum_meas : ∀ (s : Finset (Fin m)) (μs : Fin m → Measure (EuclideanSpace ℝ (Fin d))),
        (∀ j ∈ s, IsFiniteMeasure (μs j)) →
        fourierMeasure (∑ j ∈ s, μs j) ζ = ∑ j ∈ s, fourierMeasure (μs j) ζ := by
      intro s μs hfin_s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        have inst_j : IsFiniteMeasure (μs j) := hfin_s j (Finset.mem_insert_self j s)
        have inst_s : IsFiniteMeasure (∑ i ∈ s, μs i) :=
          ⟨by
            rw [finset_sum_measure_apply]
            exact ENNReal.sum_lt_top.mpr (fun i hi ↦
              (hfin_s i (Finset.mem_insert_of_mem hi)).measure_univ_lt_top)⟩
        rw [Finset.sum_insert hj, Finset.sum_insert hj, fourierMeasure_add,
          ih (fun i hi ↦ hfin_s i (Finset.mem_insert_of_mem hi))]
    conv_lhs => rw [hν]
    rw [hsum_meas Finset.univ _ hfin]
    have hterm : ∀ j : Fin m,
        fourierMeasure (ENNReal.ofReal (p j) • ν.map (homSelfAffineMap A (a j))) ζ =
          ((p j : ℂ) * expChar ζ (a j)) * fourierMeasure ν ((toEuclideanCLM A).adjoint ζ) := by
      intro j
      rw [fourierMeasure_smul, ENNReal.toReal_ofReal (hp.1 j)]
      have hcomp : ν.map (homSelfAffineMap A (a j)) =
          (ν.map (toEuclideanCLM A)).map (· + a j) := by
        rw [Measure.map_map (measurable_add_const (a j)) (toEuclideanCLM A).continuous.measurable]
        rfl
      rw [hcomp, fourierMeasure_map_add_const,
        fourierMeasure_map_continuousLinearMap ν (toEuclideanCLM A) ζ]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
  have hiter : ∀ N : ℕ,
      fourierMeasure ν ξ =
        (∏ n ∈ Finset.range N,
          ∑ j : Fin m, (p j : ℂ) * expChar ξ (((toEuclideanCLM A) ^ n) (a j))) *
          fourierMeasure ν (((toEuclideanCLM A).adjoint ^ N) ξ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, Finset.prod_range_succ, mul_assoc]; congr 1
      rw [hstep (((toEuclideanCLM A).adjoint ^ N) ξ), pow_succ']; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      simp only [expChar_def, inner_adjoint_pow]
  obtain ⟨c, hc, r, hr, hbound⟩ := hA.exists_norm_pow_le
  have hadj_zero : Tendsto (fun N : ℕ ↦ ((toEuclideanCLM A).adjoint ^ N) ξ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul (c * ‖ξ‖))
    have hadj_pow : (toEuclideanCLM A).adjoint ^ N = ((toEuclideanCLM A) ^ N).adjoint := by
      induction N with
      | zero => rw [pow_zero, pow_zero, ContinuousLinearMap.adjoint_one]
      | succ N ih =>
        rw [pow_succ', pow_succ, ih]
        exact (ContinuousLinearMap.adjoint_comp (toEuclideanCLM A ^ N) (toEuclideanCLM A)).symm
    calc ‖((toEuclideanCLM A).adjoint ^ N) ξ‖
        ≤ ‖(toEuclideanCLM A).adjoint ^ N‖ * ‖ξ‖ := ((toEuclideanCLM A).adjoint ^ N).le_opNorm ξ
      _ = ‖(toEuclideanCLM A) ^ N‖ * ‖ξ‖ := by rw [hadj_pow, LinearIsometryEquiv.norm_map]
      _ ≤ (c * r ^ N) * ‖ξ‖ := mul_le_mul_of_nonneg_right (hbound N) (norm_nonneg ξ)
      _ = (c * ‖ξ‖) * r ^ N := by ring
  have hfour_one : Tendsto (fun N : ℕ ↦ fourierMeasure ν (((toEuclideanCLM A).adjoint ^ N) ξ))
      atTop (𝓝 1) := by
    have hcomp := (continuous_fourierMeasure ν).continuousAt.tendsto.comp hadj_zero
    rw [fourierMeasure_zero_eq_one] at hcomp; exact hcomp
  have hprod_lim := (tendsto_fourierMeasure_selfAffineMeasure hA a p hp ξ).mul hfour_one
  rw [mul_one] at hprod_lim
  exact tendsto_nhds_unique (by simpa only [← hiter] using tendsto_const_nhds) hprod_lim

/-- Pushing forward $\mu(A^n, \mathcal{D}, \mathbf{p})$ by $A^r$ produces
$\mu(A^n, A^r \mathcal{D}, \mathbf{p})$. -/
theorem selfAffineMeasure_map_pow {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    selfAffineMeasure (A ^ n) (fun j ↦ ((toEuclideanCLM A) ^ r) (a j)) p =
      (selfAffineMeasure (A ^ n) a p).map ((toEuclideanCLM A) ^ r) := by
  have hAn : IsLinearContraction (A ^ n) := hA.pow hn
  have htsum_eq : ∀ ω : ℕ → Fin m,
      (∑' k : ℕ, ((toEuclideanCLM (A ^ n)) ^ k) (((toEuclideanCLM A) ^ r) (a (ω k)))) =
        ∑' k : ℕ, ((toEuclideanCLM A) ^ r) (((toEuclideanCLM (A ^ n)) ^ k) (a (ω k))) := fun ω ↦
    tsum_congr fun k ↦ by
      simp only [← toEuclideanCLM_pow, toEuclideanCLM_apply, mulVec_mulVec, ← pow_mul, mul_comm n k,
        ← pow_add, Nat.add_comm (k * n) r]
  rw [selfAffineMeasure_def, selfAffineMeasure_def,
    Measure.map_map ((toEuclideanCLM A) ^ r).continuous.measurable
      (continuous_homSelfAffineCoding hAn a).measurable]
  congr 1; ext ω
  simp only [Function.comp_apply, homSelfAffineCoding_def]
  rw [((toEuclideanCLM A) ^ r).map_tsum (summable_homSelfAffineCoding hAn a ω), htsum_eq ω]

private lemma isProbabilityMeasure_foldr_conv {d : ℕ} :
    ∀ L : List (Measure (EuclideanSpace ℝ (Fin d))),
      (∀ μ ∈ L, IsProbabilityMeasure μ) →
      IsProbabilityMeasure (L.foldr (· ∗ ·) (Measure.dirac 0))
  | [], _ => ⟨by simp⟩
  | μ :: L, hL => by
    have inst_head : IsProbabilityMeasure μ := hL μ (List.mem_cons_self ..)
    have inst_tail : IsProbabilityMeasure (L.foldr (· ∗ ·) (Measure.dirac 0)) :=
      isProbabilityMeasure_foldr_conv L fun ν hν ↦ hL ν (List.mem_cons_of_mem μ hν)
    exact (Measure.isProbabilityMeasure_map_iff measurable_add.aemeasurable).mpr inferInstance

private lemma fourierMeasure_foldr_conv {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    ∀ L : List (Measure (EuclideanSpace ℝ (Fin d))),
      (∀ μ ∈ L, IsProbabilityMeasure μ) →
      fourierMeasure (L.foldr (· ∗ ·) (Measure.dirac 0)) ξ =
        (L.map fun μ ↦ fourierMeasure μ ξ).prod
  | [], _ => by simp
  | μ :: L, hL => by
    have inst_head : IsProbabilityMeasure μ := hL μ (List.mem_cons_self ..)
    have inst_tail : IsProbabilityMeasure (L.foldr (· ∗ ·) (Measure.dirac 0)) :=
      isProbabilityMeasure_foldr_conv L fun ν hν ↦ hL ν (List.mem_cons_of_mem μ hν)
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, fourierMeasure_conv,
      fourierMeasure_foldr_conv ξ L fun ν hν ↦ hL ν (List.mem_cons_of_mem μ hν)]

private lemma tendsto_finset_prod_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {l : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M : ℕ ↦ ∏ i ∈ s, f i M) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma prod_fin_prod_range_eq_prod_range_mul (f : ℕ → ℂ) (n M : ℕ) :
    (∏ r : Fin n, ∏ q ∈ Finset.range M, f (q * n + (r : ℕ))) =
      ∏ k ∈ Finset.range (M * n), f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Finset.prod_range_succ]
    rw [Finset.prod_mul_distrib, ih, Nat.succ_mul, Finset.prod_range_add]
    congr 1
    refine Finset.prod_bij (fun (r : Fin n) _ ↦ (r : ℕ))
      (fun r _ ↦ Finset.mem_range.mpr r.2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ by ring_nf)

/-- Iterated convolution decomposition `\eqref{eq-conv}` (`SAF13.tex:352`):
$\mu(A, \mathcal{D}, \mathbf{p}) = \mu(A^n, \mathcal{D}, \mathbf{p}) * \mu(A^n, A\mathcal{D},
\mathbf{p}) * \cdots * \mu(A^n, A^{n-1}\mathcal{D}, \mathbf{p})$ for all $n \ge 1$. -/
theorem selfAffineMeasure_eq_foldr_conv {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsLinearContraction A) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (hp : IsProbVec p) {n : ℕ} (hn : 1 ≤ n) :
    selfAffineMeasure A a p =
      (List.ofFn fun r : Fin n ↦
        selfAffineMeasure (A ^ n) (fun j ↦ ((toEuclideanCLM A) ^ (r : ℕ)) (a j)) p).foldr
          (· ∗ ·) (Measure.dirac 0) := by
  have hAn : IsLinearContraction (A ^ n) := hA.pow hn
  let L : List (Measure (EuclideanSpace ℝ (Fin d))) :=
    List.ofFn fun r : Fin n ↦
      selfAffineMeasure (A ^ n) (fun j ↦ ((toEuclideanCLM A) ^ (r : ℕ)) (a j)) p
  have hL_prob : ∀ μ ∈ L, IsProbabilityMeasure μ := by
    intro μ hμ; rcases List.mem_ofFn.mp hμ with ⟨r, rfl⟩
    exact isProbabilityMeasure_selfAffineMeasure hAn _ p hp
  have : IsProbabilityMeasure (selfAffineMeasure A a p) :=
    isProbabilityMeasure_selfAffineMeasure hA a p hp
  have : IsProbabilityMeasure (L.foldr (· ∗ ·) (Measure.dirac 0)) :=
    isProbabilityMeasure_foldr_conv L hL_prob
  refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  rw [fourierMeasure_foldr_conv ξ L hL_prob]
  dsimp [L]
  rw [List.map_ofFn, Function.comp_def, List.prod_ofFn]
  let f : ℕ → ℂ := fun k ↦
    ∑ j : Fin m, (p j : ℂ) * expChar ξ (((toEuclideanCLM A) ^ k) (a j))
  have hlim_r : ∀ r : Fin n,
      Tendsto (fun M : ℕ ↦ ∏ q ∈ Finset.range M, f (q * n + (r : ℕ))) atTop
        (𝓝 (fourierMeasure
          (selfAffineMeasure (A ^ n) (fun j ↦ ((toEuclideanCLM A) ^ (r : ℕ)) (a j)) p) ξ)) := by
    intro r
    refine (tendsto_fourierMeasure_selfAffineMeasure hAn
      (fun j ↦ ((toEuclideanCLM A) ^ (r : ℕ)) (a j)) p hp ξ).congr fun M ↦ ?_
    refine Finset.prod_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [← toEuclideanCLM_pow, ← toEuclideanCLM_pow, ← toEuclideanCLM_pow,
      ← ContinuousLinearMap.comp_apply, ← toEuclideanCLM_mul, ← pow_mul, ← pow_add, mul_comm n q]
  have hprod_lim := tendsto_finset_prod_nat Finset.univ fun r _ ↦ hlim_r r
  simp_rw [prod_fin_prod_range_eq_prod_range_mul] at hprod_lim
  have hmul_top : Tendsto (fun M : ℕ ↦ M * n) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right n hab)
      fun b ↦ ⟨b, by nlinarith⟩
  exact tendsto_nhds_unique
    ((tendsto_fourierMeasure_selfAffineMeasure hA a p hp ξ).comp hmul_top) hprod_lim

end SelfAffineMeasure

/-! ### Diagonal self-affine measures & Bernoulli specialization -/

section DiagonalAndBernoulli

/-- The diagonal contraction matrix $\mathrm{diag}(\theta_1^{-1}, \dots, \theta_d^{-1})$. -/
@[expose] def diagInvMatrix {d : ℕ} (θ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun k ↦ (θ k)⁻¹

lemma diagInvMatrix_def {d : ℕ} (θ : Fin d → ℝ) :
    diagInvMatrix θ = Matrix.diagonal fun k ↦ (θ k)⁻¹ := rfl

/-- If `1 < |θ j|` for all `j`, then `diagInvMatrix θ` is an invertible linear contraction. -/
lemma isLinearContraction_diagInvMatrix {d : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ j, 1 < |θ j|) : IsLinearContraction (diagInvMatrix θ) := by
  have hne : ∀ j, θ j ≠ 0 := fun j h0 ↦ by
    have h1 := hθ j; rw [h0, abs_zero] at h1; linarith
  have hinv_eq : (diagInvMatrix θ)⁻¹ = Matrix.diagonal θ := by
    refine inv_eq_right_inv ?_
    rw [diagInvMatrix_def, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hne i)]
    · simp [hij]
  refine ⟨?_, ?_⟩
  · rw [diagInvMatrix_def, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ inv_ne_zero (hne j)
  · rw [hinv_eq]
    have hdet_diag : IsUnit (Matrix.diagonal θ).det := by
      rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun j _ ↦ hne j
    have hinv_diag : (Matrix.diagonal θ)⁻¹ = diagInvMatrix θ := by
      rw [← hinv_eq, Matrix.nonsing_inv_nonsing_inv]
      rw [diagInvMatrix_def, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun j _ ↦ inv_ne_zero (hne j)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨hdet_diag, 1, zero_lt_one, 2, one_lt_two, fun l ↦ ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [one_mul, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; exact i.elim0
    · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      let η : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ |θ j|
      have hη_gt : 1 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hθ j
      have hη_pos : 0 < η := zero_lt_one.trans hη_gt
      refine ⟨hdet_diag, 1, zero_lt_one, η, hη_gt, fun l ↦ ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [one_mul, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hpow_diag : (diagInvMatrix θ) ^ l = Matrix.diagonal fun k ↦ ((θ k)⁻¹) ^ l := by
        rw [diagInvMatrix_def, diagonal_pow]; rfl
      rw [Dynamics.matrixInvCLM_pow_apply, hinv_diag, hpow_diag, mulVec_diagonal,
        Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, ← inv_pow]
      have hη_le : η ≤ |θ i| := Finset.inf'_le _ (Finset.mem_univ i)
      have hinv_le : (|θ i|⁻¹) ^ l ≤ η⁻¹ ^ l :=
        pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _))
          ((inv_le_inv₀ (zero_lt_one.trans (hθ i)) hη_pos).mpr hη_le) l
      calc |θ i|⁻¹ ^ l * |x i|
          ≤ η⁻¹ ^ l * |x i| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
        _ ≤ η⁻¹ ^ l * ‖x‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (by positivity)

/-- Preservation of affine irreducibility under passing to $(A^n, A^r \mathcal{D})$ for a diagonal
contraction $A = \mathrm{diag}(\theta_1^{-1}, \dots, \theta_d^{-1})$ whenever the $n$-th powers
$\theta_i^n$ are pairwise distinct (`SAF13.tex:343, 354`). -/
theorem IsAffinelyIrreducible.pow_diagInvMatrix {d m : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ j, 1 < |θ j|) {a : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (hdist : Pairwise fun i j ↦ θ i ^ n ≠ θ j ^ n)
    (hirr : IsAffinelyIrreducible (diagInvMatrix θ) a) (r : ℕ) :
    IsAffinelyIrreducible ((diagInvMatrix θ) ^ n)
      (fun j ↦ ((toEuclideanCLM (diagInvMatrix θ)) ^ r) (a j)) := by
  have hA : IsLinearContraction (diagInvMatrix θ) := isLinearContraction_diagInvMatrix hθ
  have hAn : IsLinearContraction ((diagInvMatrix θ) ^ n) := hA.pow hn
  rw [IsAffinelyIrreducible.image_pow_image hA.1 hAn (Commute.self_pow _ n) a r]
  let j₀ : Fin m := ⟨0, hm⟩
  let a' : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ a j - a j₀
  rw [← isAffinelyIrreducible_sub_const_iff hAn a (a j₀)]
  rw [← isAffinelyIrreducible_sub_const_iff hA a (a j₀)] at hirr
  have ha'_zero : ∃ j, a' j = 0 := ⟨j₀, sub_self _⟩
  rw [isAffinelyIrreducible_iff_isCyclicFamily hAn ha'_zero]
  have hcyc : IsCyclicFamily (diagInvMatrix θ) a' :=
    (isAffinelyIrreducible_iff_isCyclicFamily hA ha'_zero).mp hirr
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ {x | ∃ (q : ℕ) (j : Fin m),
      x = ((toEuclideanCLM ((diagInvMatrix θ) ^ n)) ^ q) (a' j)}
  by_contra hV_ne
  have hV_orth_ne : Vᗮ ≠ ⊥ := fun hbot ↦ hV_ne <| by
    change V = ⊤; rw [← V.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_ne
  have hw₀_coord : ∃ i₀ : Fin d, w₀.ofLp i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hw₀_ne (PiLp.ext fun i ↦ hall i)
  obtain ⟨i₀, hi₀⟩ := hw₀_coord
  have hvanish : ∀ (j : Fin m) (i : Fin d), w₀.ofLp i * (a' j).ofLp i = 0 := by
    intro j
    let Mv : Matrix (Fin d) (Fin d) ℝ := Matrix.vandermonde fun i : Fin d ↦ (θ i ^ n)⁻¹
    have hMv_mul : Mvᵀ *ᵥ (fun i : Fin d ↦ w₀.ofLp i * (a' j).ofLp i) = 0 := by
      ext q
      have hq_mem : ((toEuclideanCLM ((diagInvMatrix θ) ^ n)) ^ (q : ℕ)) (a' j) ∈ V :=
        Submodule.subset_span ⟨(q : ℕ), j, rfl⟩
      have hinner : ⟪w₀, ((toEuclideanCLM ((diagInvMatrix θ) ^ n)) ^ (q : ℕ)) (a' j)⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hq_mem hw₀_mem
      have hpow_diag : (diagInvMatrix θ ^ n) ^ (q : ℕ) =
          Matrix.diagonal fun i ↦ ((θ i ^ n)⁻¹) ^ (q : ℕ) := by
        rw [diagInvMatrix_def, diagonal_pow, diagonal_pow]; congr 1; ext i; simp [inv_pow]
      have hinner' : ∑ i : Fin d, ((θ i ^ n)⁻¹) ^ (q : ℕ) * (a' j).ofLp i * w₀.ofLp i = 0 := by
        simpa [← toEuclideanCLM_pow, toEuclideanCLM_apply, hpow_diag,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec_diagonal] using hinner
      dsimp [Mv, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
      convert hinner' using 2 with i; ring
    have hMv_det : Mvᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
      intro i _; rw [Finset.prod_ne_zero_iff]; intro k hk
      exact sub_ne_zero.mpr (inv_inj.ne.mpr (hdist (ne_of_lt (Finset.mem_Ioi.mp hk))).symm)
    have hvec_zero : (fun i : Fin d ↦ w₀.ofLp i * (a' j).ofLp i) = 0 := by
      have hunit : IsUnit Mvᵀ.det := isUnit_iff_ne_zero.mpr hMv_det
      calc (fun i : Fin d ↦ w₀.ofLp i * (a' j).ofLp i)
          = (Mvᵀ⁻¹ * Mvᵀ) *ᵥ (fun i : Fin d ↦ w₀.ofLp i * (a' j).ofLp i) := by
              rw [nonsing_inv_mul Mvᵀ hunit, one_mulVec]
        _ = Mvᵀ⁻¹ *ᵥ (Mvᵀ *ᵥ (fun i : Fin d ↦ w₀.ofLp i * (a' j).ofLp i)) :=
              (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMv_mul, mulVec_zero]
    intro i; exact congrFun hvec_zero i
  have ha'_zero_i₀ : ∀ j : Fin m, (a' j).ofLp i₀ = 0 := fun j ↦
    (mul_eq_zero.mp (hvanish j i₀)).resolve_left hi₀
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {x | x.ofLp i₀ = 0}
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; rw [hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c _ hx ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢; rw [hx, mul_zero] }
  have hspan_le : Submodule.span ℝ
      {x | ∃ (k : ℕ) (j : Fin m), x = ((toEuclideanCLM (diagInvMatrix θ)) ^ k) (a' j)} ≤ H := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨k, j, rfl⟩
    change (((toEuclideanCLM (diagInvMatrix θ)) ^ k) (a' j)).ofLp i₀ = 0
    have hpow_diag : (diagInvMatrix θ) ^ k = Matrix.diagonal fun i ↦ ((θ i)⁻¹) ^ k := by
      rw [diagInvMatrix_def, diagonal_pow]; rfl
    rw [← toEuclideanCLM_pow, toEuclideanCLM_apply, hpow_diag, WithLp.ofLp_toLp, mulVec_diagonal,
      ha'_zero_i₀ j, mul_zero]
  rw [hcyc, top_le_iff] at hspan_le
  have hsingle : EuclideanSpace.single i₀ (1 : ℝ) ∈ H := hspan_le ▸ Submodule.mem_top
  change (EuclideanSpace.single i₀ (1 : ℝ)).ofLp i₀ = 0 at hsingle; simp at hsingle

/-- The diagonal self-affine measure $\mu(\boldsymbol{\theta}, \mathcal{D}, \mathbf{p})$ with
contraction matrix $\mathrm{diag}(\theta_1^{-1}, \dots, \theta_d^{-1})$. -/
@[expose] def diagSelfAffineMeasure {d m : ℕ} (θ : Fin d → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (p : Fin m → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  selfAffineMeasure (diagInvMatrix θ) a p

/-- The binary Bernoulli digit set $\{0, (1, \dots, 1)\}$ in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def bernoulliDigits (d : ℕ) : Fin 2 → EuclideanSpace ℝ (Fin d) :=
  ![0, WithLp.toLp 2 (fun _ ↦ 1)]

@[simp] lemma bernoulliDigits_zero (d : ℕ) : bernoulliDigits d 0 = 0 := rfl
@[simp] lemma bernoulliDigits_one (d : ℕ) :
    bernoulliDigits d 1 = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl

/-- The self-affine Bernoulli convolution $\mu(\boldsymbol{\theta}, \mathbf{p})$ with diagonal
contraction $\mathrm{diag}(\theta_1^{-1}, \dots, \theta_d^{-1})$ and digits
$\{0, (1, \dots, 1)\}$. -/
@[expose] def bernoulliSelfAffineMeasure {d : ℕ} (θ : Fin d → ℝ) (p : Fin 2 → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  diagSelfAffineMeasure θ (bernoulliDigits d) p

private def bernoulliCharPoly (p : Fin 2 → ℝ) (t : ℝ) : ℂ :=
  (p 0 : ℂ) + (p 1 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (t : ℂ))

private lemma bernoulliCharPoly_intCast {p : Fin 2 → ℝ} (hp : IsProbVec p) (k : ℤ) :
    bernoulliCharPoly p (k : ℝ) = 1 := by
  dsimp [bernoulliCharPoly]
  have hexp : Complex.exp (-(2 * Real.pi * Complex.I) * (k : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨-k, by push_cast; ring⟩
  rw [hexp, mul_one, ← Complex.ofReal_add]
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  rw [hsum, Complex.ofReal_one]

private lemma bernoulliCharPoly_ne_zero {p : Fin 2 → ℝ} (hp : IsPosProbVec p)
    {t : ℝ} (ht : ∀ k : ℤ, t ≠ (k : ℝ) + 1 / 2 ∨ p 0 ≠ p 1) :
    bernoulliCharPoly p t ≠ 0 := by
  intro hzero; dsimp [bernoulliCharPoly] at hzero
  have hexp_eq : Complex.exp (-(2 * Real.pi * Complex.I) * (t : ℂ)) =
      -((p 0 : ℂ) / (p 1 : ℂ)) := by
    have hp1 : (p 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp.1 1).ne'
    rw [← neg_div, eq_div_iff hp1, mul_comm]; linear_combination hzero
  have hnorm_lhs : ‖Complex.exp (-(2 * Real.pi * Complex.I) * (t : ℂ))‖ = 1 := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) =
      ((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hexp_eq, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hp.1 0), abs_of_pos (hp.1 1),
    div_eq_one_iff_eq (hp.1 1).ne'] at hnorm_lhs
  by_cases hp01 : p 0 = p 1
  · have hdiv : ((p 0 : ℂ) / (p 1 : ℂ)) = 1 := by
      rw [hp01, div_self (Complex.ofReal_ne_zero.mpr (hp.1 1).ne')]
    rw [hdiv, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨m, hm⟩ := hexp_eq
    have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have ht_eq : (t : ℂ) = (((-m - 1 : ℤ) : ℝ) + 1 / 2 : ℝ) := by
      apply mul_left_cancel₀ hpi_ne; push_cast
      have hneg : (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) =
          -((Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
        linear_combination -hm
      rw [hneg]; ring
    exact (ht (-m - 1)).resolve_right (not_not.mpr hp01) (by exact_mod_cast ht_eq)
  · exact hp01 hnorm_lhs

private lemma norm_bernoulliCharPoly_sub_one_le {p : Fin 2 → ℝ} (hp : IsPosProbVec p) (t : ℝ) :
    ‖bernoulliCharPoly p t - 1‖ ≤ 2 * Real.pi * Real.distToInt t := by
  have h1 : bernoulliCharPoly p t - 1 =
      (p 1 : ℂ) * (Complex.exp (-(2 * Real.pi * Complex.I) * (t : ℂ)) -
        Complex.exp (-(2 * Real.pi * Complex.I) * ((round t : ℤ) : ℂ))) := by
    calc bernoulliCharPoly p t - 1
        = bernoulliCharPoly p t - bernoulliCharPoly p (round t) := by
            rw [bernoulliCharPoly_intCast hp.isProbVec (round t)]
      _ = (p 1 : ℂ) * (Complex.exp (-(2 * Real.pi * Complex.I) * (t : ℂ)) -
            Complex.exp (-(2 * Real.pi * Complex.I) * ((round t : ℤ) : ℂ))) := by
          dsimp [bernoulliCharPoly]; ring
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp.1 1)]
  let g : ℝ → ℂ := fun s ↦ Complex.exp (((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I)
  have hg_eq : ∀ s : ℝ, Complex.exp (-(2 * Real.pi * Complex.I) * (s : ℂ)) = g s := fun s ↦ by
    dsimp [g]; congr 1; push_cast; ring
  have hderiv : ∀ s : ℝ, HasDerivAt g
      (g s * (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I)) s := fun s ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)
        (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) s := by
      have h0 := (((hasDerivAt_id s).const_mul (2 * Real.pi)).neg).ofReal_comp
      simpa using h0.mul_const Complex.I
    exact (Complex.hasDerivAt_exp _).comp s hlin
  let K : NNReal := ⟨2 * Real.pi, by positivity⟩
  have hlip : LipschitzWith K g := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hderiv s).differentiableAt) fun s ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv s).deriv, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), Complex.norm_I, mul_one]; rfl
  have hd := hlip.dist_le_mul t (round t); simp only [Real.dist_eq, Complex.dist_eq] at hd
  have hgr : Complex.exp (-(2 * Real.pi * Complex.I) * ((round t : ℤ) : ℂ)) = g (round t) := by
    dsimp [g]; congr 1; push_cast; ring
  rw [hg_eq t, hgr]
  calc p 1 * ‖g t - g (round t)‖
      ≤ 1 * (2 * Real.pi * |t - round t|) :=
        mul_le_mul (hp.isProbVec.le_one 1) hd (norm_nonneg _) zero_le_one
    _ = 2 * Real.pi * Real.distToInt t := by rw [one_mul, Real.distToInt_def]

private lemma exists_prod_ne_zero_and_tendsto {z : ℕ → ℂ} (hz_ne : ∀ m, z m ≠ 0)
    (hz_sum : Summable (fun m ↦ ‖z m - 1‖)) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, z m) atTop (𝓝 L) := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hz_sum.tendsto_atTop_zero (1 / 2) (by norm_num)
  let w : ℕ → ℂ := fun s ↦ z (s + M)
  have hw_close : ∀ s : ℕ, ‖w s - 1‖ ≤ 1 / 2 := fun s ↦ by
    have hs := hM (s + M) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hs; exact hs.le
  have hlog_bound : ∀ s : ℕ, ‖Complex.log (w s)‖ ≤ 2 * ‖w s - 1‖ := fun s ↦ by
    let u : ℂ := w s - 1
    have hu_norm : ‖u‖ < 1 := lt_of_le_of_lt (hw_close s) (by norm_num)
    have hsub := Complex.norm_log_one_add_sub_self_le hu_norm; rw [add_sub_cancel 1 (w s)] at hsub
    have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith [hw_close s]
    calc ‖Complex.log (w s)‖
        ≤ ‖u‖ + ‖Complex.log (w s) - u‖ := norm_le_insert' (Complex.log (w s)) u
      _ ≤ ‖u‖ + ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := by gcongr
      _ ≤ ‖u‖ + ‖u‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖u‖ + ‖u‖ * ‖u‖ := by ring
      _ ≤ ‖u‖ + (1 / 2) * ‖u‖ := by gcongr; exact hw_close s
      _ ≤ 2 * ‖w s - 1‖ := by dsimp [u]; linarith [norm_nonneg (w s - 1)]
  have hlog_sum : Summable (fun s : ℕ ↦ Complex.log (w s)) :=
    Summable.of_norm_bounded ((hz_sum.comp_injective (add_left_injective M)).mul_left 2) hlog_bound
  have hexp_prod : ∀ K : ℕ,
      (∏ s ∈ Finset.range K, w s) = Complex.exp (∑ s ∈ Finset.range K, Complex.log (w s)) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Complex.exp_add, ih,
        Complex.exp_log (hz_ne (K + M))]
  have htail_lim : Tendsto (fun K : ℕ ↦ ∏ s ∈ Finset.range K, w s) atTop
      (𝓝 (Complex.exp (∑' s : ℕ, Complex.log (w s)))) := by
    simp_rw [hexp_prod]
    exact Complex.continuous_exp.continuousAt.tendsto.comp hlog_sum.hasSum.tendsto_sum_nat
  let P₀ : ℂ := ∏ m ∈ Finset.range M, z m
  have hP₀_ne : P₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hz_ne m
  refine ⟨P₀ * Complex.exp (∑' s : ℕ, Complex.log (w s)),
    mul_ne_zero hP₀_ne (Complex.exp_ne_zero _), ?_⟩
  rw [← tendsto_add_atTop_iff_nat M]
  have hsplit : ∀ K : ℕ, (∏ m ∈ Finset.range (K + M), z m) = P₀ * ∏ s ∈ Finset.range K, w s := by
    intro K; rw [add_comm K M, Finset.prod_range_add]; simp [P₀, w, add_comm]
  simp_rw [hsplit]; exact htail_lim.const_mul P₀

private lemma fourierMeasure_bernoulliSelfAffineMeasure_single {d : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ j, 1 < |θ j|) {p : Fin 2 → ℝ} (hp : IsProbVec p) (k : Fin d) (t : ℝ) :
    Tendsto
      (fun M : ℕ ↦ ∏ n ∈ Finset.range M, bernoulliCharPoly p (t * ((θ k)⁻¹) ^ n))
      atTop
      (𝓝 (fourierMeasure (bernoulliSelfAffineMeasure θ p) (EuclideanSpace.single k t))) := by
  have hA : IsLinearContraction (diagInvMatrix θ) := isLinearContraction_diagInvMatrix hθ
  refine (tendsto_fourierMeasure_selfAffineMeasure hA (bernoulliDigits d) p hp
    (EuclideanSpace.single k t)).congr fun M ↦ ?_
  refine Finset.prod_congr rfl fun n _ ↦ ?_; rw [Fin.sum_univ_two]
  have h0 : expChar (EuclideanSpace.single k t)
      (((toEuclideanCLM (diagInvMatrix θ)) ^ n) (bernoulliDigits d 0)) = 1 := by
    simp [bernoulliDigits]
  have h1 : expChar (EuclideanSpace.single k t)
      (((toEuclideanCLM (diagInvMatrix θ)) ^ n) (bernoulliDigits d 1)) =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((t * ((θ k)⁻¹) ^ n : ℝ) : ℂ)) := by
    have hpow_diag : (diagInvMatrix θ) ^ n = Matrix.diagonal fun i ↦ ((θ i)⁻¹) ^ n := by
      rw [diagInvMatrix_def, diagonal_pow]; rfl
    rw [expChar_def, ← toEuclideanCLM_pow, toEuclideanCLM_apply, hpow_diag]
    congr 2; rw [EuclideanSpace.inner_single_left]; simp [bernoulliDigits, mulVec_diagonal]
  rw [h0, mul_one, h1]; rfl

/-- **Pisot obstruction for self-affine Bernoulli convolutions** (Remark 1.5(a), `SAF13.tex:363`):
if $|\theta_j| > 1$ for all $j$, $\mathbf{p} > 0$ is a positive probability vector, and at least
one $\theta_k$ is a Pisot number (with $\theta_k \ne 2$ or $p_0 \ne p_1$), then
$\mu(\boldsymbol{\theta}, \mathbf{p})$ is not a Rajchman measure. -/
theorem not_isRajchman_bernoulliSelfAffineMeasure_of_isPisot {d : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ j, 1 < |θ j|) {p : Fin 2 → ℝ} (hp : IsPosProbVec p)
    {k : Fin d} (hk : TauCeti.IsPisot (θ k)) (hne : θ k ≠ 2 ∨ p 0 ≠ p 1) :
    ¬ IsRajchman (bernoulliSelfAffineMeasure θ p) := by
  obtain ⟨θ₀, hθ₀_eq⟩ : ∃ x : ℝ, θ k = x := ⟨θ k, rfl⟩
  rw [hθ₀_eq] at hk hne
  have hθ₀_gt : 1 < θ₀ := hk.one_lt
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans hθ₀_gt
  have hne_half : ∀ (n : ℤ) (m : ℤ), θ₀ ^ n ≠ (m : ℝ) + 1 / 2 ∨ p 0 ≠ p 1 := fun n m ↦
    hne.elim (fun h2 ↦ Or.inl (zpow_ne_int_add_half hk h2 n m)) Or.inr
  have htail_ne : ∀ s : ℕ, bernoulliCharPoly p (θ₀⁻¹ * (θ₀⁻¹) ^ s) ≠ 0 := fun s ↦ by
    have hpow_eq : θ₀⁻¹ * (θ₀⁻¹) ^ s = θ₀ ^ (-(s + 1 : ℤ)) := by
      rw [_root_.zpow_neg, zpow_add₀ hθ₀_pos.ne', zpow_natCast, zpow_one, mul_comm (θ₀ ^ s),
        mul_inv, inv_pow]
    rw [hpow_eq]; exact bernoulliCharPoly_ne_zero hp (hne_half (-(s + 1 : ℤ)))
  have htail_sum : Summable (fun s : ℕ ↦ ‖bernoulliCharPoly p (θ₀⁻¹ * (θ₀⁻¹) ^ s) - 1‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hθ₀_pos.le)
        (inv_lt_one_of_one_lt₀ hθ₀_gt)).mul_left (2 * Real.pi * θ₀⁻¹))
    have hdist_le : Real.distToInt (θ₀⁻¹ * (θ₀⁻¹) ^ s) ≤ θ₀⁻¹ * (θ₀⁻¹) ^ s := by
      rw [Real.distToInt_eq_infDist]
      calc Metric.infDist (θ₀⁻¹ * (θ₀⁻¹) ^ s) (Set.range (Int.cast : ℤ → ℝ))
          ≤ dist (θ₀⁻¹ * (θ₀⁻¹) ^ s) 0 := Metric.infDist_le_dist_of_mem ⟨0, Int.cast_zero⟩
        _ = θ₀⁻¹ * (θ₀⁻¹) ^ s := by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc ‖bernoulliCharPoly p (θ₀⁻¹ * (θ₀⁻¹) ^ s) - 1‖
        ≤ 2 * Real.pi * Real.distToInt (θ₀⁻¹ * (θ₀⁻¹) ^ s) := norm_bernoulliCharPoly_sub_one_le hp _
      _ ≤ 2 * Real.pi * (θ₀⁻¹ * (θ₀⁻¹) ^ s) := mul_le_mul_of_nonneg_left hdist_le (by positivity)
      _ = (2 * Real.pi * θ₀⁻¹) * (θ₀⁻¹) ^ s := by ring
  obtain ⟨L_tail, hL_tail_ne, hL_tail_lim⟩ := exists_prod_ne_zero_and_tendsto htail_ne htail_sum
  have hhead_ne : ∀ m : ℕ, bernoulliCharPoly p (θ₀ ^ m) ≠ 0 := fun m ↦ by
    rw [← zpow_natCast θ₀ m]; exact bernoulliCharPoly_ne_zero hp (hne_half (m : ℤ))
  obtain ⟨C, hC_pos, r, hr, hpisot⟩ := exists_distToInt_pow_le hk
  have hhead_sum : Summable (fun m : ℕ ↦ ‖bernoulliCharPoly p (θ₀ ^ m) - 1‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hr.1 hr.2).mul_left (2 * Real.pi * C))
    calc ‖bernoulliCharPoly p (θ₀ ^ m) - 1‖
        ≤ 2 * Real.pi * Real.distToInt (θ₀ ^ m) := norm_bernoulliCharPoly_sub_one_le hp _
      _ ≤ 2 * Real.pi * (C * r ^ m) := mul_le_mul_of_nonneg_left (hpisot m) (by positivity)
      _ = (2 * Real.pi * C) * r ^ m := by ring
  obtain ⟨L_head, hL_head_ne, hL_head_lim⟩ := exists_prod_ne_zero_and_tendsto hhead_ne hhead_sum
  have hfactor : ∀ N : ℕ,
      fourierMeasure (bernoulliSelfAffineMeasure θ p) (EuclideanSpace.single k (θ₀ ^ N)) =
        (∏ m ∈ Finset.range (N + 1), bernoulliCharPoly p (θ₀ ^ m)) * L_tail := by
    intro N
    have hlimN := fourierMeasure_bernoulliSelfAffineMeasure_single hθ hp.isProbVec k (θ₀ ^ N)
    rw [hθ₀_eq] at hlimN
    have hlim_shift := (tendsto_add_atTop_iff_nat (N + 1)).mpr hlimN
    have hprod_split : ∀ K : ℕ,
        (∏ n ∈ Finset.range (K + (N + 1)), bernoulliCharPoly p (θ₀ ^ N * (θ₀⁻¹) ^ n)) =
          (∏ m ∈ Finset.range (N + 1), bernoulliCharPoly p (θ₀ ^ m)) *
            ∏ s ∈ Finset.range K, bernoulliCharPoly p (θ₀⁻¹ * (θ₀⁻¹) ^ s) := by
      intro K; rw [add_comm K (N + 1), Finset.prod_range_add]; congr 1
      · refine Finset.prod_bij (fun m _ ↦ N - m)
          (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ h ↦ by
            have := Finset.mem_range.mp hm₁; have := Finset.mem_range.mp hm₂; omega)
          (fun n hn ↦ ⟨N - n, Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega),
            by have := Finset.mem_range.mp hn; omega⟩)
          (fun m hm ↦ ?_)
        have hm' : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        congr 1; have hsub : N = (N - m) + m := (Nat.sub_add_cancel hm').symm
        conv_lhs => rw [hsub, pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hθ₀_pos.ne', one_pow, mul_one]
      · refine Finset.prod_congr rfl fun s _ ↦ ?_; congr 1
        rw [pow_add, pow_succ', ← mul_assoc (θ₀ ^ N), mul_left_comm (θ₀ ^ N) θ₀⁻¹,
          inv_pow, mul_inv_cancel₀ (pow_ne_zero N hθ₀_pos.ne'), mul_one]
    have hlim_rhs : Tendsto
        (fun K : ℕ ↦ ∏ n ∈ Finset.range (K + (N + 1)), bernoulliCharPoly p (θ₀ ^ N * (θ₀⁻¹) ^ n))
        atTop (𝓝 ((∏ m ∈ Finset.range (N + 1), bernoulliCharPoly p (θ₀ ^ m)) * L_tail)) := by
      simp_rw [hprod_split]; exact hL_tail_lim.const_mul _
    exact tendsto_nhds_unique hlim_shift hlim_rhs
  have hseq_lim : Tendsto
      (fun N : ℕ ↦ fourierMeasure (bernoulliSelfAffineMeasure θ p)
        (EuclideanSpace.single k (θ₀ ^ N)))
      atTop (𝓝 (L_head * L_tail)) := by
    simp_rw [hfactor]; exact ((tendsto_add_atTop_iff_nat 1).mpr hL_head_lim).mul_const L_tail
  have hcobounded : Tendsto (fun N : ℕ ↦ EuclideanSpace.single k (θ₀ ^ N))
      atTop (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) := by
    rw [Filter.tendsto_def]; intro s hs
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin d))).mp
      (Bornology.isBounded_compl_iff.mpr hs)
    have hpow := (tendsto_pow_atTop_atTop_of_one_lt hθ₀_gt).eventually_gt_atTop (max R 0)
    refine hpow.mono fun N hN ↦ ?_; by_contra hnot
    have hlt := Metric.mem_ball.mp (hR hnot)
    have hnorm_single : ‖EuclideanSpace.single k (θ₀ ^ N)‖ = θ₀ ^ N := by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun hk' ↦ absurd (Finset.mem_univ k) hk'), EuclideanSpace.single,
        PiLp.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Real.norm_eq_abs,
        abs_of_pos (pow_pos hθ₀_pos N), Real.sqrt_sq (pow_pos hθ₀_pos N).le]
    rw [dist_zero_right, hnorm_single] at hlt; linarith [le_max_left R 0]
  intro hraj
  exact mul_ne_zero hL_head_ne hL_tail_ne
    (tendsto_nhds_unique hseq_lim ((isRajchman_iff.mp hraj).comp hcobounded))

private lemma norm_half_add_half_exp_neg_two_mul_I (x : ℝ) :
    ‖(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.exp (-2 * (x : ℂ) * Complex.I)‖ = |Real.cos x| := by
  have heuler : (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.exp (-2 * (x : ℂ) * Complex.I) =
      Complex.exp (-(x : ℂ) * Complex.I) * ((Real.cos x : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_div, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show -(x : ℂ) * Complex.I + (x : ℂ) * Complex.I = 0 by ring,
      show -(x : ℂ) * Complex.I + -(x : ℂ) * Complex.I = -2 * (x : ℂ) * Complex.I by ring,
      Complex.exp_zero]; ring
  rw [heuler, norm_mul, show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma sin_div_pow_mul_prod_cos (u : ℝ) (N : ℕ) :
    |Real.sin (u / 2 ^ N)| * (∏ n ∈ Finset.range N, |Real.cos (u / 2 ^ (n + 1))|) =
      (2⁻¹ : ℝ) ^ N * |Real.sin u| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, mul_right_comm |Real.sin (u / 2 ^ (N + 1))|]
    have hdouble : |Real.sin (u / 2 ^ (N + 1))| * |Real.cos (u / 2 ^ (N + 1))| =
        (1 / 2 : ℝ) * |Real.sin (u / 2 ^ N)| := by
      rw [← abs_mul, show u / 2 ^ N = 2 * (u / 2 ^ (N + 1)) by rw [pow_succ']; ring,
        Real.sin_two_mul]
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [hdouble, mul_assoc, ih, pow_succ']; ring

/-- Sharp one-dimensional exception to Remark 1.5(a): for $d = 1$, $\theta_0 = 2$ (which is a
Pisot number), and $\mathbf{p} = (1/2, 1/2)$, the Bernoulli self-affine measure
$\mu((2), (1/2, 1/2))$ is Lebesgue measure on $[0, 1]$ and hence is Rajchman. -/
theorem isRajchman_bernoulliSelfAffineMeasure_two_half :
    IsRajchman (bernoulliSelfAffineMeasure (![2] : Fin 1 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ)) := by
  let θ : Fin 1 → ℝ := ![2]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hθ : ∀ j, 1 < |θ j| := fun j ↦ by fin_cases j; norm_num [θ]
  have hp : IsProbVec p := ⟨fun j ↦ by fin_cases j <;> norm_num [p], by
    simp [Fin.sum_univ_two, p]; norm_num⟩
  rw [isRajchman_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ (Filter.Tendsto.inv_tendsto_atTop
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi) tendsto_norm_cobounded_atTop))
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with ξ hξ
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ
  have hξ0_abs : |ξ 0| = ‖ξ‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hξ0_ne : ξ 0 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hξ0_abs; linarith
  let u : ℝ := 2 * Real.pi * ξ 0
  have hu_ne : u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ0_ne
  have hlim_norm := (continuous_norm.continuousAt.tendsto).comp
    (fourierMeasure_bernoulliSelfAffineMeasure_single hθ hp 0 (ξ 0))
  have hprod_norm : ∀ N : ℕ,
      ‖∏ n ∈ Finset.range N, bernoulliCharPoly p (ξ 0 * ((θ 0)⁻¹) ^ n)‖ =
        ∏ n ∈ Finset.range N, |Real.cos (u / 2 ^ (n + 1))| := fun N ↦ by
    rw [norm_prod]; refine Finset.prod_congr rfl fun n _ ↦ ?_
    have h2 : (θ 0)⁻¹ = (2⁻¹ : ℝ) := rfl; rw [h2]
    have hexp_arg : -(2 * (Real.pi : ℂ) * Complex.I) * ((ξ 0 * (2⁻¹ : ℝ) ^ n : ℝ) : ℂ) =
        -2 * ((u / 2 ^ (n + 1) : ℝ) : ℂ) * Complex.I := by
      dsimp [u]; push_cast; rw [pow_succ']; field_simp; rw [mul_assoc, ← mul_pow]; norm_num
    have hchar : bernoulliCharPoly p (ξ 0 * (2⁻¹ : ℝ) ^ n) =
        (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.exp (-2 * ((u / 2 ^ (n + 1) : ℝ) : ℂ) * Complex.I) := by
      dsimp [bernoulliCharPoly, p]; rw [hexp_arg]; push_cast; rfl
    rw [hchar, norm_half_add_half_exp_neg_two_mul_I]
  have hsin_lim : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N * |Real.sin (u / 2 ^ N)|) atTop (𝓝 |u|) := by
    have hderiv : Tendsto (fun h : ℝ ↦ Real.sin h / h) (𝓝[≠] 0) (𝓝 1) := by
      simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have harg_lim : Tendsto (fun N : ℕ ↦ u / 2 ^ N) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun N ↦ div_ne_zero hu_ne (pow_ne_zero N two_ne_zero)⟩
      simpa [div_eq_mul_inv, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul u
    have hcomp := (continuous_abs.continuousAt.tendsto.comp (hderiv.comp harg_lim)).const_mul |u|
    simp only [Function.comp_apply, abs_one, mul_one] at hcomp
    refine hcomp.congr fun N ↦ ?_
    rw [abs_div, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) N)]
    field_simp [hu_ne, pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hconst_le : ∀ N : ℕ, ((2 : ℝ) ^ N * |Real.sin (u / 2 ^ N)|) *
      ‖∏ n ∈ Finset.range N, bernoulliCharPoly p (ξ 0 * ((θ 0)⁻¹) ^ n)‖ ≤ 1 := fun N ↦ by
    rw [hprod_norm N, mul_assoc, sin_div_pow_mul_prod_cos u N, ← mul_assoc, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero N two_ne_zero), one_mul]
    exact Real.abs_sin_le_one u
  have hle_one : |u| * ‖fourierMeasure (bernoulliSelfAffineMeasure θ p) ξ‖ ≤ 1 :=
    le_of_tendsto' (hsin_lim.mul hlim_norm) hconst_le
  have hu_abs : |u| = 2 * Real.pi * ‖ξ‖ := by
    dsimp [u]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), hξ0_abs]
  rw [hu_abs] at hle_one; dsimp only [Pi.inv_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _), ← mul_one (2 * Real.pi * ‖ξ‖)⁻¹]
  exact (le_inv_mul_iff₀ (by positivity : 0 < 2 * Real.pi * ‖ξ‖)).mpr hle_one
end DiagonalAndBernoulli
end Papers.arxiv_2105_08129
