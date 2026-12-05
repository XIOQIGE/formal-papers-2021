module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v1),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.WassersteinEquivalence
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Sub-Gaussian Distributions and Finite-Sample Gelbrich Guarantees

Formalization of Section 3.2 (`definition:sub-Gaussian`, `theorem:finite-sample`, and Appendix B
Schmitt matrix square-root Lipschitz bound) of Nguyen, Shafiee, Filipović, and Kuhn,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v1`), proved under standard Lean
axioms:

- **Definition 10 (`definition:sub-Gaussian`)**: `IsSubGaussianDist`, `_def`, `_iff`, and
  equivalence with `ProbabilityTheory.HasSubgaussianVectorMGF`.
- **Matrix square-root perturbation (`frobenius_sqrt_sub_sqrt_le`)**: exact `1 / √(λ_min(B))`
  Schmitt bound repairing the missing square root in `arxiv.tex:1371–1372, 1398`.
- **Theorem 4 (`theorem:finite-sample`, repaired)**: non-asymptotic high-probability Gelbrich
  distance guarantee for general estimators `(μHat, MHat)` with `MHat - μHat μHatᵀ ⪰ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib Matrix Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Sub-Gaussian Probability Distributions (`definition:sub-Gaussian`) -/

section SubGaussian

variable {n : ℕ}

/-- **Definition 10 (`definition:sub-Gaussian`)**: A probability distribution `P ∈ M2 n` is
sub-Gaussian with variance proxy `σSq ≥ 0` if `exp ⟪z, ξ - E_P[ξ]⟫` is `P`-integrable for all
`z ∈ ℝ^n` and `E_P[exp ⟪z, ξ - E_P[ξ]⟫] ≤ exp((1/2) * ‖z‖² * σSq)`. -/
def IsSubGaussianDist (σSq : ℝ) (P : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  P ∈ M2 n ∧ 0 ≤ σSq ∧ ∀ z : EuclideanSpace ℝ (Fin n),
    Integrable (fun x ↦ Real.exp ⟪z, x - ∫ y, y ∂P⟫) P ∧
      ∫ x, Real.exp ⟪z, x - ∫ y, y ∂P⟫ ∂P ≤ Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2 * σSq)

/-- Definitional expansion of `IsSubGaussianDist`. -/
lemma isSubGaussianDist_def (σSq : ℝ) (P : Measure (EuclideanSpace ℝ (Fin n))) :
    IsSubGaussianDist σSq P =
      (P ∈ M2 n ∧ 0 ≤ σSq ∧ ∀ z : EuclideanSpace ℝ (Fin n),
        Integrable (fun x ↦ Real.exp ⟪z, x - ∫ y, y ∂P⟫) P ∧
          ∫ x, Real.exp ⟪z, x - ∫ y, y ∂P⟫ ∂P ≤ Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2 * σSq)) :=
  rfl

/-- Characterization of `IsSubGaussianDist`. -/
@[simp, grind =]
lemma isSubGaussianDist_iff {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))} :
    IsSubGaussianDist σSq P ↔
      P ∈ M2 n ∧ 0 ≤ σSq ∧ ∀ z : EuclideanSpace ℝ (Fin n),
        Integrable (fun x ↦ Real.exp ⟪z, x - ∫ y, y ∂P⟫) P ∧
          ∫ x, Real.exp ⟪z, x - ∫ y, y ∂P⟫ ∂P ≤ Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2 * σSq) :=
  Iff.rfl

lemma IsSubGaussianDist.mem_M2 {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) : P ∈ M2 n :=
  hP.1

lemma IsSubGaussianDist.nonneg {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) : 0 ≤ σSq :=
  hP.2.1

lemma IsSubGaussianDist.integrable_exp {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ Real.exp ⟪z, x - ∫ y, y ∂P⟫) P :=
  (hP.2.2 z).1

lemma IsSubGaussianDist.mgf_le {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (z : EuclideanSpace ℝ (Fin n)) :
    ∫ x, Real.exp ⟪z, x - ∫ y, y ∂P⟫ ∂P ≤ Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2 * σSq) :=
  (hP.2.2 z).2

lemma IsSubGaussianDist.hasSubgaussianVectorMGF {σSq : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : IsSubGaussianDist σSq P) :
    ProbabilityTheory.HasSubgaussianVectorMGF id (∫ y, y ∂P) (Real.sqrt σSq) P := by
  refine ⟨Real.sqrt_nonneg σSq, fun z ↦ ⟨hP.integrable_exp z, ?_⟩⟩
  refine (hP.mgf_le z).trans_eq ?_
  rw [Real.sq_sqrt hP.nonneg]
  ring_nf

/-- One-dimensional sub-Gaussian Chernoff tail bound for projections of `IsSubGaussianDist`. -/
lemma IsSubGaussianDist.measureReal_inner_sub_ge_le {σSq : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : IsSubGaussianDist σSq P)
    (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | t ≤ ⟪v, x - ∫ y, y ∂P⟫} ≤
      Real.exp (-t ^ 2 / (2 * (‖v‖ ^ 2 * σSq))) := by
  have _ := hP.1.1
  by_cases h0 : ‖v‖ ^ 2 * σSq = 0
  · rw [h0, mul_zero, div_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · have hpos : 0 < ‖v‖ ^ 2 * σSq :=
      lt_of_le_of_ne (mul_nonneg (sq_nonneg _) hP.nonneg) (Ne.symm h0)
    set lam : ℝ := t / (‖v‖ ^ 2 * σSq)
    have hlam : 0 ≤ lam := div_nonneg ht hpos.le
    have hint_pos : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (lam * ⟪v, x - ∫ y, y ∂P⟫)) P := by
      have hid := hP.integrable_exp (lam • v)
      simpa only [inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul] using hid
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ (Real.exp_pos _).le) hint_pos (Real.exp (lam * t))
    have hsub : {x : EuclideanSpace ℝ (Fin n) | t ≤ ⟪v, x - ∫ y, y ∂P⟫} ⊆
        {x | Real.exp (lam * t) ≤ Real.exp (lam * ⟪v, x - ∫ y, y ∂P⟫)} :=
      fun x hx ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam)
    have hmgf : ∫ x, Real.exp (lam * ⟪v, x - ∫ y, y ∂P⟫) ∂P ≤
        Real.exp ((1 / 2 : ℝ) * ‖lam • v‖ ^ 2 * σSq) := by
      have h1 : (fun x ↦ Real.exp (lam * ⟪v, x - ∫ y, y ∂P⟫)) =
          fun x ↦ Real.exp ⟪lam • v, x - ∫ y, y ∂P⟫ := by
        ext x
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
      rw [h1]
      exact hP.mgf_le (lam • v)
    have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    have hle1 : Real.exp (lam * t) * P.real {x | t ≤ ⟪v, x - ∫ y, y ∂P⟫} ≤
        Real.exp ((1 / 2 : ℝ) * ‖lam • v‖ ^ 2 * σSq) := by
      calc Real.exp (lam * t) * P.real {x | t ≤ ⟪v, x - ∫ y, y ∂P⟫}
          ≤ Real.exp (lam * t) *
              P.real {x | Real.exp (lam * t) ≤ Real.exp (lam * ⟪v, x - ∫ y, y ∂P⟫)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) hexp_pos.le
        _ ≤ ∫ x, Real.exp (lam * ⟪v, x - ∫ y, y ∂P⟫) ∂P := hmarkov
        _ ≤ Real.exp ((1 / 2 : ℝ) * ‖lam • v‖ ^ 2 * σSq) := hmgf
    have hle2 : P.real {x | t ≤ ⟪v, x - ∫ y, y ∂P⟫} ≤
        Real.exp ((1 / 2 : ℝ) * ‖lam • v‖ ^ 2 * σSq - lam * t) := by
      rw [Real.exp_sub, div_eq_inv_mul]
      exact (le_inv_mul_iff₀ hexp_pos).mpr hle1
    refine hle2.trans_eq (congrArg Real.exp ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]
    simp only [lam]
    field_simp
    ring

end SubGaussian

/-! ### 2. Frobenius Norm Helpers & Bures–Schmitt Perturbation (`theorem:finite-sample`) -/

section FiniteSampleGelbrich

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Explicit Frobenius norm `√(∑ i j, A i j ^ 2)` on real matrices. -/
def frobeniusNorm {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l m ℝ) : ℝ :=
  Real.sqrt (∑ i : l, ∑ j : m, A i j ^ 2)

lemma frobeniusNorm_def {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l m ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : l, ∑ j : m, A i j ^ 2) :=
  rfl

lemma frobeniusNorm_nonneg {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l m ℝ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

lemma frobeniusNorm_sq {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l m ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : l, ∑ j : m, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma frobeniusNorm_add_le {l m : Type*} [Fintype l] [Fintype m] (A B : Matrix l m ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let e : Matrix l m ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (l × m) :=
    { toFun := fun M ↦ WithLp.toLp 2 (fun p : l × m ↦ M p.1 p.2)
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun M ↦ by ext i j; rfl
      right_inv := fun v ↦ by ext ⟨i, j⟩; rfl
      map_add' := fun M N ↦ by ext ⟨i, j⟩; rfl
      map_smul' := fun c M ↦ by ext ⟨i, j⟩; rfl }
  have he : ∀ M : Matrix l m ℝ, frobeniusNorm M = ‖e M‖ := fun M ↦ by
    rw [frobeniusNorm_def, EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, e, LinearEquiv.coe_mk]
    exact (Fintype.sum_prod_type fun p : l × m ↦ M p.1 p.2 ^ 2).symm
  rw [he, he, he, map_add]
  exact norm_add_le (e A) (e B)

lemma frobeniusNorm_sub_le {l m : Type*} [Fintype l] [Fintype m] (A B : Matrix l m ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  simpa only [sub_eq_add_neg, frobeniusNorm_def, Matrix.neg_apply, neg_sq] using
    frobeniusNorm_add_le A (-B)

lemma frobeniusNorm_outer {l m : Type*} [Fintype l] [Fintype m]
    (x : EuclideanSpace ℝ l) (y : EuclideanSpace ℝ m) :
    frobeniusNorm (Matrix.of fun i j ↦ x i * y j) = ‖x‖ * ‖y‖ := by
  have hsum : ∑ i : l, ∑ j : m, (Matrix.of (fun i j ↦ x i * y j)) i j ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    simp_rw [Matrix.of_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
      EuclideanSpace.real_norm_sq_eq]
  rw [frobeniusNorm_def, hsum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma frobeniusNorm_le_sqrt_card_mul_opNorm {l m : Type*} [Fintype l] [Fintype m]
    [DecidableEq m] (A : Matrix l m ℝ) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card m) * ‖A‖ := by
  have hcol : ∀ j : m, ∑ i : l, A i j ^ 2 ≤ ‖A‖ ^ 2 := fun j ↦ by
    let ej : EuclideanSpace ℝ m := EuclideanSpace.single j (1 : ℝ)
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hnorm : ‖A.toEuclideanLin ej‖ ^ 2 = ∑ i : l, A i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (A.toEuclideanLin ej) i = A i j := by
        simp [ej, Matrix.toLpLin_apply]
      rw [hi, Real.norm_eq_abs, sq_abs]
    rw [← hnorm]
    have hop : ‖A.toEuclideanLin ej‖ ≤ ‖A‖ * ‖ej‖ :=
      (A.toEuclideanLin.toContinuousLinearMap).le_opNorm ej
    rw [hej, mul_one] at hop
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  have hsum : ∑ i : l, ∑ j : m, A i j ^ 2 ≤ (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : m, ∑ i : l, A i j ^ 2
        ≤ ∑ _j : m, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by simp
  rw [frobeniusNorm_def, ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsum

/-- **Bures–Hellinger upper bound**: for any mean-covariance pairs `(μ₁, S₁)` and `(μ₂, S₂)` in
`ℝ^n × S_+^n`, `G((μ₁, S₁), (μ₂, S₂)) ≤ ‖μ₁ - μ₂‖ + frobeniusNorm (S₁^(1/2) - S₂^(1/2))`. -/
theorem gelbrichDist_le_norm_add_frobenius_sqrt (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    gelbrichDist μ₁ μ₂ S₁ S₂ ≤ ‖μ₁ - μ₂‖ + frobeniusNorm (CFC.sqrt S₁ - CFC.sqrt S₂) := by
  let L₁ : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S₁
  let L₂ : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S₂
  have hL₁ : L₁ * L₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ h₁.nonneg
  have hL₂ : L₂ * L₂ = S₂ := CFC.sqrt_mul_sqrt_self S₂ h₂.nonneg
  have hL₁t : L₁ᵀ = L₁ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).isHermitian.eq
  have hL₂t : L₂ᵀ = L₂ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂)).isHermitian.eq
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks L₁ 0 L₂ 0
  have hMM : M * Mᴴ = Matrix.fromBlocks S₁ (L₁ * L₂) (L₁ * L₂)ᵀ S₂ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    simp only [hL₁t, hL₂t, hL₁, hL₂, Matrix.mul_zero, add_zero, Matrix.transpose_mul]
  have hblk : (Matrix.fromBlocks S₁ (L₁ * L₂) (L₁ * L₂)ᵀ S₂).PosSemidef := by
    rw [← hMM]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  have hGsq : gelbrichDistSq μ₁ μ₂ S₁ S₂ ≤ ‖μ₁ - μ₂‖ ^ 2 + frobeniusNorm (L₁ - L₂) ^ 2 := by
    rw [gelbrichDistSq_eq_sInf_sdp μ₁ μ₂ h₁ h₂]
    have hmem : ‖μ₁ - μ₂‖ ^ 2 + Matrix.trace (S₁ + S₂ - 2 • (L₁ * L₂)) ∈
        {val : ℝ | ∃ C : Matrix (Fin n) (Fin n) ℝ,
          (Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef ∧
            val = ‖μ₁ - μ₂‖ ^ 2 + Matrix.trace (S₁ + S₂ - 2 • C)} :=
      ⟨L₁ * L₂, hblk, rfl⟩
    refine (csInf_le ⟨gelbrichDistSq μ₁ μ₂ S₁ S₂, by
      rintro v ⟨C₀, hC₀, rfl⟩
      rw [gelbrichDistSq_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, nsmul_eq_mul,
        Nat.cast_ofNat]
      linarith [(le_abs_self C₀.trace).trans
        (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hC₀)]⟩ hmem).trans_eq ?_
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat,
      frobeniusNorm_sq]
    have htr : ∑ i : Fin n, ∑ j : Fin n, (L₁ - L₂) i j ^ 2 =
        ((L₁ - L₂) * (L₁ - L₂)).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : L₁ j i - L₂ j i = L₁ i j - L₂ i j := by
        rw [← Matrix.transpose_apply L₁, ← Matrix.transpose_apply L₂, hL₁t, hL₂t]
      rw [hj, sq]
    have hprod : ((L₁ - L₂) * (L₁ - L₂)).trace = S₁.trace + S₂.trace - 2 * (L₁ * L₂).trace := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hL₁, hL₂]
      simp only [Matrix.trace_sub, Matrix.trace_mul_comm L₂ L₁]
      ring
    linarith
  have hsq : gelbrichDistSq μ₁ μ₂ S₁ S₂ ≤ (‖μ₁ - μ₂‖ + frobeniusNorm (L₁ - L₂)) ^ 2 := by
    nlinarith [norm_nonneg (μ₁ - μ₂), frobeniusNorm_nonneg (L₁ - L₂)]
  rw [gelbrichDist_def]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (frobeniusNorm_nonneg _), hsq⟩

lemma cfc_sqrt_toEuclideanLin_eigenvectorBasis {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (i : Fin n) :
    (CFC.sqrt A).toEuclideanLin (hA.isHermitian.eigenvectorBasis i) =
      Real.sqrt (hA.isHermitian.eigenvalues i) • hA.isHermitian.eigenvectorBasis i := by
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  have hL : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hLL : L * L = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  let v := hA.isHermitian.eigenvectorBasis i
  let lam := hA.isHermitian.eigenvalues i
  have hlam : 0 ≤ lam := hA.eigenvalues_nonneg i
  have hAv : A.toEuclideanLin v = lam • v :=
    Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hA.isHermitian i
  let bL := hL.isHermitian.eigenvectorBasis
  let μL := hL.isHermitian.eigenvalues
  have hμL_nn : ∀ k, 0 ≤ μL k := hL.eigenvalues_nonneg
  have hLv : ∀ k, L.toEuclideanLin (bL k) = μL k • bL k := fun k ↦
    Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hL.isHermitian k
  have hLadj : (L.toEuclideanLin).adjoint = L.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hL.isHermitian.eq]
  have hcoord : ∀ k, (μL k - Real.sqrt lam) * ⟪bL k, v⟫ = 0 := fun k ↦ by
    have h1 : ⟪bL k, A.toEuclideanLin v⟫ = lam * ⟪bL k, v⟫ := by
      rw [hAv, inner_smul_right]
    have h2 : ⟪bL k, A.toEuclideanLin v⟫ = μL k ^ 2 * ⟪bL k, v⟫ := by
      rw [← hLL, Matrix.toLpLin_mul, LinearMap.comp_apply,
        ← LinearMap.adjoint_inner_left L.toEuclideanLin, hLadj, hLv k,
        inner_smul_left, starRingEnd_apply, star_trivial,
        ← LinearMap.adjoint_inner_left L.toEuclideanLin, hLadj, hLv k,
        inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    have hdiff : (μL k ^ 2 - lam) * ⟪bL k, v⟫ = 0 := by linarith
    have hfac : μL k ^ 2 - lam = (μL k + Real.sqrt lam) * (μL k - Real.sqrt lam) := by
      have hs : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
      nlinarith
    rw [hfac, mul_assoc] at hdiff
    rcases mul_eq_zero.mp hdiff with hsum | hmul
    · have h0a : μL k = 0 := by linarith [hμL_nn k, Real.sqrt_nonneg lam]
      have h0b : Real.sqrt lam = 0 := by linarith [hμL_nn k, Real.sqrt_nonneg lam]
      simp [h0a, h0b]
    · exact hmul
  apply ext_inner_left ℝ
  intro w
  rw [← bL.sum_repr w, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    ← LinearMap.adjoint_inner_left L.toEuclideanLin, hLadj, hLv k,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  have hk := hcoord k
  linear_combination ((bL.repr w).ofLp k) * hk

private lemma frobeniusNorm_sq_eq_sum_eigenbasis {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (hYh : Y.IsHermitian) (fX fY : Fin n → ℝ)
    (hX : ∀ i, X.toEuclideanLin (hA.eigenvectorBasis i) = fX i • hA.eigenvectorBasis i)
    (hY : ∀ j, Y.toEuclideanLin (hB.eigenvectorBasis j) = fY j • hB.eigenvectorBasis j) :
    frobeniusNorm (X - Y) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        (fX i - fY j) ^ 2 * ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫ ^ 2 := by
  let bA := hA.eigenvectorBasis
  let bB := hB.eigenvectorBasis
  let M : Matrix (Fin n) (Fin n) ℝ := X - Y
  have hF_trace : frobeniusNorm M ^ 2 = ∑ k : Fin n, ‖M.toEuclideanLin (bA k)‖ ^ 2 := by
    have hrow : ∀ r : Fin n, ∑ j : Fin n, M r j ^ 2 =
        ∑ k : Fin n, ⟪bA k, WithLp.toLp 2 (fun j ↦ M r j)⟫ ^ 2 := fun r ↦ by
      let row_r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ M r j)
      have h1 : ∑ j : Fin n, M r j ^ 2 = ‖row_r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [row_r, Real.norm_eq_abs, sq_abs]
      have h2 : ‖row_r‖ ^ 2 = ∑ k : Fin n, ⟪bA k, row_r⟫ ^ 2 := by
        simpa only [real_inner_comm] using (bA.sum_sq_inner_right row_r).symm
      exact h1.trans h2
    have hdot : ∀ (r k : Fin n),
        ⟪bA k, WithLp.toLp 2 (fun j ↦ M r j)⟫ = (M.toEuclideanLin (bA k)) r := fun r k ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    rw [frobeniusNorm_sq]
    simp_rw [hrow, hdot]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hnormB : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ ^ 2 = ∑ j : Fin n, ⟪bB j, w⟫ ^ 2 := by
    intro w
    simpa only [real_inner_comm] using (bB.sum_sq_inner_right w).symm
  rw [hF_trace]
  simp_rw [hnormB]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : M.toEuclideanLin (bA i) = X.toEuclideanLin (bA i) - Y.toEuclideanLin (bA i) := by
    ext k
    simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hadj : ⟪bB j, Y.toEuclideanLin (bA i)⟫ = fY j * ⟪bA i, bB j⟫ := by
    have h1 : ⟪bB j, Y.toEuclideanLin (bA i)⟫ = ⟪(Y.toEuclideanLin).adjoint (bB j), bA i⟫ :=
      (LinearMap.adjoint_inner_left _ _ _).symm
    rw [h1, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hYh.eq, hY j,
      inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]
  rw [hsub, inner_sub_right, hX i, inner_smul_right, hadj]
  have hcomm : ⟪bB j, hA.eigenvectorBasis i⟫ = ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫ :=
    real_inner_comm _ _
  have hcomm2 : ⟪bA i, bB j⟫ = ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫ := rfl
  rw [hcomm, hcomm2]
  ring

/-- **Powers–Størmer / Schmitt matrix square-root Lipschitz bound**:
for `A ∈ S_+^n` and `B ∈ S_{++}^n` (`n ≥ 1`),
`frobeniusNorm (A^(1/2) - B^(1/2)) ≤ (1 / √(λ_min(B))) * frobeniusNorm (A - B)`. -/
theorem frobenius_sqrt_sub_sqrt_le [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) :
    let lamMin := hB.posSemidef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    0 < lamMin ∧
      frobeniusNorm (CFC.sqrt A - CFC.sqrt B) ≤ (1 / Real.sqrt lamMin) * frobeniusNorm (A - B) := by
  have hAh : A.IsHermitian := hA.isHermitian
  have hBh : B.IsHermitian := hB.posSemidef.isHermitian
  let evA := hAh.eigenvalues
  let evB := hBh.eigenvalues
  let idxMin : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lamMin := hBh.eigenvalues₀ idxMin
  have hlamEq : lamMin =
      hBh.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) idxMin) :=
    (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hBh idxMin).symm
  have hlamPos : 0 < lamMin := by
    rw [hlamEq]
    exact hB.eigenvalues_pos _
  refine ⟨hlamPos, ?_⟩
  have hsqrtPos : 0 < Real.sqrt lamMin := Real.sqrt_pos.mpr hlamPos
  have hevA_nn : ∀ i, 0 ≤ evA i := hA.eigenvalues_nonneg
  have hevB_ge : ∀ j : Fin n, lamMin ≤ evB j := fun j ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hj : evB j = hBh.eigenvalues₀ (e.symm j) := by
      have h1 := Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hBh (e.symm j)
      simpa only [e, Equiv.apply_symm_apply] using h1
    rw [hj]
    exact Matrix.IsHermitian.eigenvalues₀_antitone hBh
      (by rw [Fin.le_def]; dsimp [idxMin]; have := (e.symm j).isLt; omega)
  have hsqrtA_eig : ∀ i, (CFC.sqrt A).toEuclideanLin (hAh.eigenvectorBasis i) =
      Real.sqrt (evA i) • hAh.eigenvectorBasis i := cfc_sqrt_toEuclideanLin_eigenvectorBasis hA
  have hsqrtB_eig : ∀ j, (CFC.sqrt B).toEuclideanLin (hBh.eigenvectorBasis j) =
      Real.sqrt (evB j) • hBh.eigenvectorBasis j :=
    cfc_sqrt_toEuclideanLin_eigenvectorBasis hB.posSemidef
  have hsqrtBh : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hF1 := frobeniusNorm_sq_eq_sum_eigenbasis hAh hBh (CFC.sqrt A) (CFC.sqrt B) hsqrtBh
    (fun i ↦ Real.sqrt (evA i)) (fun j ↦ Real.sqrt (evB j)) hsqrtA_eig hsqrtB_eig
  have hF2 := frobeniusNorm_sq_eq_sum_eigenbasis hAh hBh A B hBh evA evB
    (fun i ↦ Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hAh i)
    (fun j ↦ Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hBh j)
  have hpoint : ∀ i j : Fin n,
      (Real.sqrt (evA i) - Real.sqrt (evB j)) ^ 2 ≤ (1 / lamMin) * (evA i - evB j) ^ 2 := by
    intro i j
    have ha : 0 ≤ Real.sqrt (evA i) := Real.sqrt_nonneg _
    have hsum : Real.sqrt lamMin ≤ Real.sqrt (evA i) + Real.sqrt (evB j) :=
      (Real.sqrt_le_sqrt (hevB_ge j)).trans (le_add_of_nonneg_left ha)
    have hdiff_sq : (evA i - evB j) ^ 2 =
        (Real.sqrt (evA i) + Real.sqrt (evB j)) ^ 2 *
          (Real.sqrt (evA i) - Real.sqrt (evB j)) ^ 2 := by
      have hsa : Real.sqrt (evA i) ^ 2 = evA i := Real.sq_sqrt (hevA_nn i)
      have hsb : Real.sqrt (evB j) ^ 2 = evB j := Real.sq_sqrt (hlamPos.le.trans (hevB_ge j))
      nlinarith
    have hge_lam : lamMin ≤ (Real.sqrt (evA i) + Real.sqrt (evB j)) ^ 2 := by
      simpa only [Real.sq_sqrt hlamPos.le] using pow_le_pow_left₀ hsqrtPos.le hsum 2
    have hmul : lamMin * (Real.sqrt (evA i) - Real.sqrt (evB j)) ^ 2 ≤ (evA i - evB j) ^ 2 := by
      rw [hdiff_sq]
      exact mul_le_mul_of_nonneg_right hge_lam (sq_nonneg _)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlamPos]
    linarith
  have hsq : frobeniusNorm (CFC.sqrt A - CFC.sqrt B) ^ 2 ≤
      ((1 / Real.sqrt lamMin) * frobeniusNorm (A - B)) ^ 2 := by
    rw [hF1, mul_pow, one_div, inv_pow, Real.sq_sqrt hlamPos.le, ← one_div, hF2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 : (1 / lamMin) * ((evA i - evB j) ^ 2 *
        ⟪hAh.eigenvectorBasis i, hBh.eigenvectorBasis j⟫ ^ 2) =
        ((1 / lamMin) * (evA i - evB j) ^ 2) *
          ⟪hAh.eigenvectorBasis i, hBh.eigenvectorBasis j⟫ ^ 2 := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (hpoint i j) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (one_div_nonneg.mpr hsqrtPos.le) (frobeniusNorm_nonneg _)) hsq

/-- **Theorem 4 (`theorem:finite-sample`, repaired) — Non-asymptotic finite-sample Gelbrich
confidence guarantee for general mean and second-moment estimators**:
if `S ≻ 0` (`[NeZero n]`), `M = S + μ μᵀ`, `MHat - μHat μHatᵀ ⪰ 0`, and measurable estimators
`μHat, MHat` concentrate around `μ, M` with radii `ρμ(ημ), ρM(ηM)`, then with
`P^N`-probability at least `1 - ημ - ηM`,
`G((μHat, SHat), (μ, S)) ≤ c₁ ρμ(ημ) + c₂ ρμ(ημ)² + c₃ ρM(ηM)` with positive constants
`c₁ = 1 + 2‖μ‖ / √(λ_min(S))`, `c₂ = 1 / √(λ_min(S))`, `c₃ = √n / √(λ_min(S))`. -/
theorem finite_sample_gelbrich [NeZero n]
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (N : ℕ) (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (μHat : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (MHat : (Fin N → EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℝ)
    (hμMeas : Measurable μHat) (hMMeas : Measurable MHat)
    (hSHat : ∀ ω, (MHat ω - Matrix.of fun i j ↦ μHat ω i * μHat ω j).PosSemidef)
    (ρμ ρM : ℝ → ℝ)
    (hconc_μ : ∀ η ∈ Set.Ioc 0 1,
      (Measure.pi fun _ : Fin N ↦ P).real {ω | ‖μHat ω - μ‖ ≤ ρμ η} ≥ 1 - η)
    (hconc_M : ∀ η ∈ Set.Ioc 0 1,
      (Measure.pi fun _ : Fin N ↦ P).real {ω | ‖MHat ω - (S + Matrix.of fun i j ↦ μ i * μ j)‖ ≤
        ρM η} ≥ 1 - η) :
    let lamMin := hS.posSemidef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let c₁ : ℝ := 1 + 2 * ‖μ‖ / Real.sqrt lamMin
    let c₂ : ℝ := 1 / Real.sqrt lamMin
    let c₃ : ℝ := Real.sqrt n / Real.sqrt lamMin
    0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ ημ ∈ Set.Ioc 0 1, ∀ ηM ∈ Set.Ioc 0 1,
        let SHat := fun ω ↦ MHat ω - Matrix.of fun i j ↦ μHat ω i * μHat ω j
        let ρ : ℝ := c₁ * ρμ ημ + c₂ * ρμ ημ ^ 2 + c₃ * ρM ηM
        (Measure.pi fun _ : Fin N ↦ P).real
          {ω | gelbrichDist (μHat ω) μ (SHat ω) S ≤ ρ} ≥ 1 - ημ - ηM := by
  let idxMin : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lamMin := hS.posSemidef.isHermitian.eigenvalues₀ idxMin
  have hlamPos : 0 < lamMin := (frobenius_sqrt_sub_sqrt_le hS.posSemidef hS).1
  have hsqrtPos : 0 < Real.sqrt lamMin := Real.sqrt_pos.mpr hlamPos
  have hnPos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  let c₁ : ℝ := 1 + 2 * ‖μ‖ / Real.sqrt lamMin
  let c₂ : ℝ := 1 / Real.sqrt lamMin
  let c₃ : ℝ := Real.sqrt n / Real.sqrt lamMin
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  refine ⟨hc₁, hc₂, hc₃, ?_⟩
  intro ημ hημ ηM hηM
  let SHat := fun ω ↦ MHat ω - Matrix.of fun i j ↦ μHat ω i * μHat ω j
  let ρ : ℝ := c₁ * ρμ ημ + c₂ * ρμ ημ ^ 2 + c₃ * ρM ηM
  let PN := Measure.pi fun _ : Fin N ↦ P
  have _ : IsProbabilityMeasure PN := inferInstance
  let M : Matrix (Fin n) (Fin n) ℝ := S + Matrix.of fun i j ↦ μ i * μ j
  let Aμ : Set (Fin N → EuclideanSpace ℝ (Fin n)) := {ω | ‖μHat ω - μ‖ ≤ ρμ ημ}
  let AM : Set (Fin N → EuclideanSpace ℝ (Fin n)) := {ω | ‖MHat ω - M‖ ≤ ρM ηM}
  have hdet : ∀ ω ∈ Aμ ∩ AM, gelbrichDist (μHat ω) μ (SHat ω) S ≤ ρ := by
    intro ω ⟨hωμ, hωM⟩
    dsimp only [Aμ, AM, Set.mem_ofPred_eq] at hωμ hωM
    have hρμ0 : 0 ≤ ρμ ημ := (norm_nonneg _).trans hωμ
    have hρM0 : 0 ≤ ρM ηM := (norm_nonneg _).trans hωM
    have hBures := gelbrichDist_le_norm_add_frobenius_sqrt (μHat ω) μ (hSHat ω) hS.posSemidef
    have hSchmitt := (frobenius_sqrt_sub_sqrt_le (hSHat ω) hS).2
    have hSdiff : SHat ω - S = (MHat ω - M) -
        ((Matrix.of fun i j ↦ μHat ω i * μHat ω j) - Matrix.of fun i j ↦ μ i * μ j) := by
      ext i j; simp [SHat, M]; ring
    have houter_decomp :
        (Matrix.of fun i j ↦ μHat ω i * μHat ω j) - (Matrix.of fun i j ↦ μ i * μ j) =
        (Matrix.of fun i j ↦ μHat ω i * (μHat ω - μ) j) +
          (Matrix.of fun i j ↦ (μHat ω - μ) i * μ j) := by
      ext i j; simp; ring
    have houter_F : frobeniusNorm ((Matrix.of fun i j ↦ μHat ω i * μHat ω j) -
        (Matrix.of fun i j ↦ μ i * μ j)) ≤ 2 * ‖μ‖ * ‖μHat ω - μ‖ + ‖μHat ω - μ‖ ^ 2 := by
      rw [houter_decomp]
      refine (frobeniusNorm_add_le _ _).trans ?_
      rw [frobeniusNorm_outer (μHat ω) (μHat ω - μ), frobeniusNorm_outer (μHat ω - μ) μ]
      have htri : ‖μHat ω‖ ≤ ‖μHat ω - μ‖ + ‖μ‖ := by
        simpa only [sub_add_cancel] using norm_add_le (μHat ω - μ) μ
      nlinarith [norm_nonneg (μHat ω - μ), norm_nonneg μ]
    have hSF : frobeniusNorm (SHat ω - S) ≤
        2 * ‖μ‖ * ρμ ημ + ρμ ημ ^ 2 + Real.sqrt n * ρM ηM := by
      rw [hSdiff]
      refine (frobeniusNorm_sub_le _ _).trans ?_
      have h1 : frobeniusNorm (MHat ω - M) ≤ Real.sqrt n * ρM ηM := by
        have hf := frobeniusNorm_le_sqrt_card_mul_opNorm (MHat ω - M)
        rw [Fintype.card_fin] at hf
        exact hf.trans (mul_le_mul_of_nonneg_left hωM (Real.sqrt_nonneg _))
      have h2 : frobeniusNorm ((Matrix.of fun i j ↦ μHat ω i * μHat ω j) -
          (Matrix.of fun i j ↦ μ i * μ j)) ≤ 2 * ‖μ‖ * ρμ ημ + ρμ ημ ^ 2 := by
        refine houter_F.trans (add_le_add ?_ (pow_le_pow_left₀ (norm_nonneg _) hωμ 2))
        exact mul_le_mul_of_nonneg_left hωμ (by positivity)
      linarith
    calc gelbrichDist (μHat ω) μ (SHat ω) S
        ≤ ‖μHat ω - μ‖ + (1 / Real.sqrt lamMin) * frobeniusNorm (SHat ω - S) := by linarith
      _ ≤ ρμ ημ + (1 / Real.sqrt lamMin) * (2 * ‖μ‖ * ρμ ημ + ρμ ημ ^ 2 + Real.sqrt n * ρM ηM) :=
          add_le_add hωμ (mul_le_mul_of_nonneg_left hSF (one_div_nonneg.mpr hsqrtPos.le))
      _ = ρ := by dsimp [ρ, c₁, c₂, c₃]; ring
  have hsub : Aμ ∩ AM ⊆ {ω | gelbrichDist (μHat ω) μ (SHat ω) S ≤ ρ} := fun ω hω ↦ hdet ω hω
  have hmeas_μ : MeasurableSet Aμ :=
    measurableSet_le (continuous_norm.measurable.comp (hμMeas.sub measurable_const))
      measurable_const
  have hmeas_M : MeasurableSet AM := by
    let clm : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      { toFun := fun X ↦ X.toEuclideanLin.toContinuousLinearMap
        map_add' := fun X Y ↦ by ext x i; simp [Matrix.toLpLin_apply]
        map_smul' := fun c X ↦ by ext x i; simp [Matrix.toLpLin_apply] }
    have hcont_norm : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ ‖X‖) := by
      have hclm : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ ‖clm X‖) :=
        continuous_norm.comp clm.continuous_of_finiteDimensional
      refine hclm.congr fun X ↦ ?_
      change ‖X.toEuclideanLin.toContinuousLinearMap‖ = ‖X‖
      exact Matrix.l2_opNorm_def X |>.symm
    exact measurableSet_le (hcont_norm.measurable.comp (hMMeas.sub measurable_const))
      measurable_const
  have hunion : PN.real (Aμᶜ ∪ AMᶜ) ≤ ημ + ηM := by
    have hAμc : PN.real Aμᶜ ≤ ημ := by
      rw [measureReal_compl hmeas_μ, probReal_univ]
      linarith [hconc_μ ημ hημ]
    have hAMc : PN.real AMᶜ ≤ ηM := by
      rw [measureReal_compl hmeas_M, probReal_univ]
      linarith [hconc_M ηM hηM]
    exact (measureReal_union_le Aμᶜ AMᶜ).trans (add_le_add hAμc hAMc)
  have hinter : 1 - ημ - ηM ≤ PN.real (Aμ ∩ AM) := by
    have hcompl_eq : (Aμ ∩ AM)ᶜ = Aμᶜ ∪ AMᶜ := Set.compl_inter Aμ AM
    have hmeas : MeasurableSet (Aμ ∩ AM) := hmeas_μ.inter hmeas_M
    rw [← hcompl_eq, measureReal_compl hmeas, probReal_univ] at hunion
    linarith
  exact hinter.trans (measureReal_mono hsub)

end FiniteSampleGelbrich

end Papers.arxiv_2112_09959

end
