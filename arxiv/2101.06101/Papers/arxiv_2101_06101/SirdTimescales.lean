module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, "On the relation of
   the COVID-19 reproduction number to the explosive timescales: the case of Italy",
   arXiv:2101.06101 (v1), https://arxiv.org/abs/2101.06101. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06101.Models
public import Papers.arxiv_2101_06101.NextGenerationMatrix
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Jacobian Eigenvalues and Explosive Timescales of SIRD (`arXiv:2101.06101v1`)

Formalizes the Jacobian matrix `J(y) = ∇_y g(y)`, characteristic polynomial, closed-form
non-zero eigenvalues `λ_{1,2} = (X ± √(X^2 - 4Y)) / 2`, explosive timescale condition
`Re(λ_{1,2}) > 0 ↔ X > 0 ↔ β(S - I) / (γ + μ) > 1`, and the forward implication `R_t > 1`
for the SIRD model in Sections 2.4 (`ss:tmscls`) and 3.1 (`ss:SIRD+SEIRD`) of Patsatzis
(`arXiv:2101.06101v1`).

## Main declarations

* `Papers.«arxiv-2101.06101».sirdJacobian`, `sirdField_hasFDerivAt`: `4 × 4` Jacobian matrix of
  the SIRD vector field and its Fréchet derivative characterization.
* `Papers.«arxiv-2101.06101».sirdTraceX`, `sirdDetY`, `sirdJacobian_charpoly`: Characteristic
  polynomial factorization `λ^2 (λ^2 - X λ + Y)`.
* `Papers.«arxiv-2101.06101».sirdEig₁`, `sirdEig₂`, `sirdJacobian_aroots`: Explicit complex
  eigenvalues `λ_{1,2}` (`eq:eigenSIRD`) and multiset of all four eigenvalues.
* `Papers.«arxiv-2101.06101».sird_explosive_iff_gt_one`: Equivalence between positive real part
  of `λ_{1,2}` (explosive timescales) and `β(S - I) / (γ + μ) > 1` (`eq:xx1`).
* `Papers.«arxiv-2101.06101».sird_explosive_imp_rt_gt_one`: Forward threshold theorem proving
  that existence of explosive timescales implies `R_t^{SIRD} > 1` when `S - I < 1` (`eq:xx2`).

## Source correspondence

* Section 2.4 (`ss:tmscls`), Eqs. `eq:eigenSIRD`, `eq:xx1`, and Section 3.1 (`ss:SIRD+SEIRD`),
  Eq. `eq:xx2` in `elsarticle-template.tex`.
-/

public section

namespace Papers.arxiv_2101_06101

open Polynomial Matrix

/-! ### Jacobian matrix of SIRD and Fréchet derivative -/

/-- The `4 × 4` Jacobian matrix `J(y) = ∇_y g(y)` of the SIRD vector field (`ss:tmscls`). -/
def sirdJacobian (p : SIRDParams) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-p.β * y 1, -p.β * y 0, 0, 0;
     p.β * y 1, p.β * y 0 - (p.γ + p.μ), 0, 0;
     0, p.γ, 0, 0;
     0, p.μ, 0, 0]

private lemma vec4_eval (a b c d : ℝ) :
    ![a, b, c, d] 0 = a ∧ ![a, b, c, d] 1 = b ∧ ![a, b, c, d] 2 = c ∧ ![a, b, c, d] 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Fréchet derivative of `sirdField p` at `y` is the linear map of `sirdJacobian p y`. -/
theorem sirdField_hasFDerivAt (p : SIRDParams) (y : Fin 4 → ℝ) :
    HasFDerivAt (sirdField p) (Matrix.toLin' (sirdJacobian p y)).toContinuousLinearMap y := by
  have hlin : (Matrix.toLin' (sirdJacobian p y)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 4 ↦
        ∑ j : Fin 4, sirdJacobian p y i j • ContinuousLinearMap.proj (R := ℝ) j := by
    ext v i
    simp [Matrix.mulVec, dotProduct]
  rw [hlin, hasFDerivAt_pi]
  intro i
  have hp0 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) y := hasFDerivAt_apply 0 y
  have hp1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) y := hasFDerivAt_apply 1 y
  have hmul : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 0 * z 1)
      (y 0 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
        y 1 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) y := hp0.mul hp1
  fin_cases i
  · have h0 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (-p.β) * (z 0 * z 1))
        ((-p.β) • (y 0 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
          y 1 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4))) y :=
      hmul.const_mul (-p.β)
    convert h0 using 1
    · ext z
      simp [sirdField_zero]
      ring
    · ext v
      simp [sirdJacobian, Fin.sum_univ_four]
      ring
  · have h1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ p.β * (z 0 * z 1) - (p.γ + p.μ) * z 1)
        (p.β • (y 0 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
          y 1 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) -
          (p.γ + p.μ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) y :=
      (hmul.const_mul p.β).sub (hp1.const_mul (p.γ + p.μ))
    convert h1 using 1
    · ext z
      simp [sirdField_one]
      ring
    · ext v
      simp [sirdJacobian, Fin.sum_univ_four]
      ring
  · have h2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ p.γ * z 1)
        (p.γ • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) y := hp1.const_mul p.γ
    convert h2 using 1
    · ext z
      simp [sirdField_two]
    · ext v
      simp [sirdJacobian, Fin.sum_univ_four, vec4_eval]
  · have h3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ p.μ * z 1)
        (p.μ • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) y := hp1.const_mul p.μ
    convert h3 using 1
    · ext z
      simp [sirdField_three]
    · ext v
      simp [sirdJacobian, Fin.sum_univ_four, vec4_eval]

/-! ### Characteristic polynomial and non-zero eigenvalues (`eq:eigenSIRD`) -/

/-- Trace quantity `X = -γ - β I - μ + β S` of the active `2 × 2` SIRD block (`eq:eigenSIRD`). -/
def sirdTraceX (p : SIRDParams) (y : Fin 4 → ℝ) : ℝ :=
  -p.γ - p.β * y 1 - p.μ + p.β * y 0

/-- Determinant quantity `Y = β I (γ + μ)` of the active `2 × 2` SIRD block (`eq:eigenSIRD`). -/
def sirdDetY (p : SIRDParams) (y : Fin 4 → ℝ) : ℝ :=
  p.β * y 1 * (p.γ + p.μ)

/-- Characteristic polynomial of `sirdJacobian p y` factors as `λ^2 (λ^2 - X λ + Y)`. -/
theorem sirdJacobian_charpoly (p : SIRDParams) (y : Fin 4 → ℝ) :
    (sirdJacobian p y).charpoly =
      X ^ 2 * (X ^ 2 - C (sirdTraceX p y) * X + C (sirdDetY p y)) := by
  let b : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have hbt : (sirdJacobian p y)ᵀ.BlockTriangular b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [b, sirdJacobian] at hij ⊢
  rw [← Matrix.charpoly_transpose, hbt.charpoly]
  have himg : Finset.image b Finset.univ = {0, 1} := by
    ext a
    fin_cases a
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, rfl⟩⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨2, rfl⟩⟩
  rw [himg, Finset.prod_pair (by decide)]
  let e0 : {i : Fin 4 // b i = 0} ≃ Fin 2 :=
    { toFun := fun i ↦ ⟨i.1.1, by fin_cases i <;> simp [b] at *⟩
      invFun := fun k ↦ ⟨⟨k.1, by omega⟩, by fin_cases k <;> rfl⟩
      left_inv := fun i ↦ by ext; fin_cases i <;> rfl
      right_inv := fun k ↦ by ext; fin_cases k <;> rfl }
  let e1 : {i : Fin 4 // b i = 1} ≃ Fin 2 :=
    { toFun := fun i ↦ ⟨i.1.1 - 2, by fin_cases i <;> simp [b] at *⟩
      invFun := fun k ↦ ⟨⟨k.1 + 2, by omega⟩, by fin_cases k <;> rfl⟩
      left_inv := fun i ↦ by ext; fin_cases i <;> rfl
      right_inv := fun k ↦ by ext; fin_cases k <;> rfl }
  have hc0 : (((sirdJacobian p y)ᵀ.toSquareBlock b 0)).charpoly =
      X ^ 2 - C (sirdTraceX p y) * X + C (sirdDetY p y) := by
    rw [← Matrix.charpoly_reindex e0, Matrix.charpoly_of_card_eq_two _ (Fintype.card_fin 2)]
    congr 2
    · congr 1
      simp [Matrix.trace, Matrix.reindex_apply, Matrix.toSquareBlock, Matrix.toSquareBlockProp,
        e0, sirdJacobian, sirdTraceX, Fin.sum_univ_two]
      ring
    · simp [Matrix.det_fin_two, Matrix.reindex_apply, Matrix.toSquareBlock,
        Matrix.toSquareBlockProp, e0, sirdJacobian, sirdDetY]
      ring
  have hc1 : (((sirdJacobian p y)ᵀ.toSquareBlock b 1)).charpoly = X ^ 2 := by
    rw [← Matrix.charpoly_reindex e1]
    have hzero : Matrix.reindex e1 e1 ((sirdJacobian p y)ᵀ.toSquareBlock b 1) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.reindex_apply, Matrix.toSquareBlock, Matrix.toSquareBlockProp,
          e1, sirdJacobian, vec4_eval]
    rw [hzero, Matrix.charpoly_zero, Fintype.card_fin]
  rw [hc0, hc1, mul_comm]

/-- Discriminant `Δ = X^2 - 4 Y` of the SIRD active quadratic (`eq:eigenSIRD`). -/
def sirdDiscrim (p : SIRDParams) (y : Fin 4 → ℝ) : ℝ :=
  (sirdTraceX p y) ^ 2 - 4 * sirdDetY p y

/-- Principal complex square root of a real number `d : ℝ`. -/
noncomputable def complexSqrtOfReal (d : ℝ) : ℂ :=
  if 0 ≤ d then (Real.sqrt d : ℂ) else Complex.I * (Real.sqrt (-d) : ℂ)

private lemma complexSqrtOfReal_sq (d : ℝ) : complexSqrtOfReal d ^ 2 = (d : ℂ) := by
  unfold complexSqrtOfReal
  split_ifs with hd
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hd]
  · push Not at hd
    have hnonneg : 0 ≤ -d := by linarith
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hnonneg, Complex.ofReal_neg]
    ring

private lemma complexSqrtOfReal_re (d : ℝ) :
    (complexSqrtOfReal d).re = if 0 ≤ d then Real.sqrt d else 0 := by
  unfold complexSqrtOfReal
  split_ifs <;> simp

/-- First non-zero eigenvalue `λ₁ = (X + √(X^2 - 4Y)) / 2` in `ℂ` (`eq:eigenSIRD`). -/
noncomputable def sirdEig₁ (p : SIRDParams) (y : Fin 4 → ℝ) : ℂ :=
  ((sirdTraceX p y : ℂ) + complexSqrtOfReal (sirdDiscrim p y)) / 2

/-- Second non-zero eigenvalue `λ₂ = (X - √(X^2 - 4Y)) / 2` in `ℂ` (`eq:eigenSIRD`). -/
noncomputable def sirdEig₂ (p : SIRDParams) (y : Fin 4 → ℝ) : ℂ :=
  ((sirdTraceX p y : ℂ) - complexSqrtOfReal (sirdDiscrim p y)) / 2

/-- Sum of the two SIRD eigenvalues equals `X` (Vieta's trace relation). -/
theorem sirdEig₁_add_sirdEig₂ (p : SIRDParams) (y : Fin 4 → ℝ) :
    sirdEig₁ p y + sirdEig₂ p y = (sirdTraceX p y : ℂ) := by
  simp only [sirdEig₁, sirdEig₂]
  ring

/-- Product of the two SIRD eigenvalues equals `Y` (Vieta's determinant relation). -/
theorem sirdEig₁_mul_sirdEig₂ (p : SIRDParams) (y : Fin 4 → ℝ) :
    sirdEig₁ p y * sirdEig₂ p y = (sirdDetY p y : ℂ) := by
  simp only [sirdEig₁, sirdEig₂]
  calc
    (((sirdTraceX p y : ℂ) + complexSqrtOfReal (sirdDiscrim p y)) / 2) *
        (((sirdTraceX p y : ℂ) - complexSqrtOfReal (sirdDiscrim p y)) / 2)
      = ((sirdTraceX p y : ℂ) ^ 2 - complexSqrtOfReal (sirdDiscrim p y) ^ 2) / 4 := by ring
    _ = ((sirdTraceX p y : ℂ) ^ 2 - (sirdDiscrim p y : ℂ)) / 4 := by
        rw [complexSqrtOfReal_sq]
    _ = (sirdDetY p y : ℂ) := by
        simp only [sirdDiscrim, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        ring

/-- Complete multiset of complex eigenvalues of `sirdJacobian p y` is `{0, 0, λ₁, λ₂}`. -/
theorem sirdJacobian_aroots (p : SIRDParams) (y : Fin 4 → ℝ) :
    (sirdJacobian p y).charpoly.aroots ℂ =
      {0, 0, sirdEig₁ p y, sirdEig₂ p y} := by
  let q : ℂ[X] := C 1 * X ^ 2 + C (-(sirdTraceX p y : ℂ)) * X + C (sirdDetY p y : ℂ)
  have hq_roots : q.roots = {sirdEig₁ p y, sirdEig₂ p y} := by
    rw [Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero' one_ne_zero]
    refine ⟨?_, ?_⟩
    · simp [sirdEig₁_add_sirdEig₂]
    · simp [sirdEig₁_mul_sirdEig₂]
  have hcp : (sirdJacobian p y).charpoly.map (algebraMap ℝ ℂ) = X ^ 2 * q := by
    rw [sirdJacobian_charpoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C]
    simp only [q, map_one, one_mul, map_neg, neg_mul, Polynomial.map_X, sub_eq_add_neg]
    rfl
  have hq_ne : q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : ℂ[X] ↦ f.coeff 2) h0
    simp [q] at hcoeff
  rw [Polynomial.aroots_def, hcp,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hq_ne),
    Polynomial.roots_pow, Polynomial.roots_X, hq_roots, Multiset.nsmul_singleton]
  ext z
  simp [Multiset.count_cons]
  omega

/-! ### Explosive timescale criterion and relation to `R_t` (`eq:xx1`, `eq:xx2`) -/

private lemma re_sirdEig_pos_iff_of_det_pos {p : SIRDParams} {y : Fin 4 → ℝ}
    (hY : 0 < sirdDetY p y) :
    (0 < (sirdEig₁ p y).re ↔ 0 < sirdTraceX p y) ∧
      (0 < (sirdEig₂ p y).re ↔ 0 < sirdTraceX p y) := by
  set X := sirdTraceX p y
  set D := sirdDiscrim p y
  have hre₁ : (sirdEig₁ p y).re = (X + (complexSqrtOfReal D).re) / 2 := by
    simp [sirdEig₁, div_eq_mul_inv, X, D]
  have hre₂ : (sirdEig₂ p y).re = (X - (complexSqrtOfReal D).re) / 2 := by
    simp [sirdEig₂, div_eq_mul_inv, X, D]
  by_cases hD : 0 ≤ D
  · have hsqrt_re : (complexSqrtOfReal D).re = Real.sqrt D := by
      simp [complexSqrtOfReal_re, hD]
    have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    have hsqrt_lt : Real.sqrt D < |X| := by
      have hsq_lt : (Real.sqrt D) ^ 2 < |X| ^ 2 := by
        rw [Real.sq_sqrt hD, sq_abs]
        simp only [D, sirdDiscrim]
        linarith
      nlinarith [abs_nonneg X]
    rw [hre₁, hre₂, hsqrt_re]
    constructor
    · constructor
      · intro hpos
        by_contra hX
        push Not at hX
        rw [abs_of_nonpos hX] at hsqrt_lt
        linarith
      · intro hX
        linarith
    · constructor
      · intro hpos
        linarith
      · intro hX
        rw [abs_of_pos hX] at hsqrt_lt
        linarith
  · push Not at hD
    have hsqrt_re : (complexSqrtOfReal D).re = 0 := by
      simp [complexSqrtOfReal_re, not_le.mpr hD]
    rw [hre₁, hre₂, hsqrt_re]
    constructor <;> constructor <;> intro h <;> linarith

/-- Equivalence (`eq:xx1`): when `Y = β I (γ + μ) > 0` and `γ + μ > 0`, both non-zero
eigenvalues `λ₁, λ₂` have positive real part (explosive timescales) if and only if
`X > 0`, equivalently `β (S - I) / (γ + μ) > 1`. -/
theorem sird_explosive_iff_gt_one {p : SIRDParams} {y : Fin 4 → ℝ}
    (hp : p.IsPositive) (hI : 0 < y 1) :
    (0 < (sirdEig₁ p y).re ∧ 0 < (sirdEig₂ p y).re) ↔
      1 < p.β * (y 0 - y 1) / (p.γ + p.μ) := by
  have hY : 0 < sirdDetY p y := mul_pos (mul_pos hp.1 hI) hp.2.2.2
  obtain ⟨h₁, h₂⟩ := re_sirdEig_pos_iff_of_det_pos hY
  have hX_iff : 0 < sirdTraceX p y ↔ 1 < p.β * (y 0 - y 1) / (p.γ + p.μ) := by
    rw [one_lt_div hp.2.2.2]
    simp only [sirdTraceX]
    constructor <;> intro h <;> linarith
  exact ⟨fun ⟨hpos₁, _⟩ ↦ hX_iff.mp (h₁.mp hpos₁),
    fun hgt ↦ ⟨h₁.mpr (hX_iff.mpr hgt), h₂.mpr (hX_iff.mpr hgt)⟩⟩

private lemma re_sirdEig_neg_iff_of_det_pos {p : SIRDParams} {y : Fin 4 → ℝ}
    (hY : 0 < sirdDetY p y) :
    ((sirdEig₁ p y).re < 0 ↔ sirdTraceX p y < 0) ∧
      ((sirdEig₂ p y).re < 0 ↔ sirdTraceX p y < 0) := by
  set X := sirdTraceX p y
  set D := sirdDiscrim p y
  have hre₁ : (sirdEig₁ p y).re = (X + (complexSqrtOfReal D).re) / 2 := by
    simp [sirdEig₁, div_eq_mul_inv, X, D]
  have hre₂ : (sirdEig₂ p y).re = (X - (complexSqrtOfReal D).re) / 2 := by
    simp [sirdEig₂, div_eq_mul_inv, X, D]
  by_cases hD : 0 ≤ D
  · have hsqrt_re : (complexSqrtOfReal D).re = Real.sqrt D := by
      simp [complexSqrtOfReal_re, hD]
    have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    have hsqrt_lt : Real.sqrt D < |X| := by
      have hsq_lt : (Real.sqrt D) ^ 2 < |X| ^ 2 := by
        rw [Real.sq_sqrt hD, sq_abs]
        simp only [D, sirdDiscrim]
        linarith
      nlinarith [abs_nonneg X]
    rw [hre₁, hre₂, hsqrt_re]
    constructor
    · constructor
      · intro hneg
        linarith
      · intro hX
        rw [abs_of_neg hX] at hsqrt_lt
        linarith
    · constructor
      · intro hneg
        by_contra hX
        push Not at hX
        rw [abs_of_nonneg hX] at hsqrt_lt
        linarith
      · intro hX
        linarith
  · push Not at hD
    have hsqrt_re : (complexSqrtOfReal D).re = 0 := by
      simp [complexSqrtOfReal_re, not_le.mpr hD]
    rw [hre₁, hre₂, hsqrt_re]
    constructor <;> constructor <;> intro h <;> linarith

/-- Dissipative timescale equivalence: when `Y = β I (γ + μ) > 0` and `γ + μ > 0`, both
non-zero eigenvalues `λ₁, λ₂` have strictly negative real part if and only if
`β (S - I) / (γ + μ) < 1`. -/
theorem sird_dissipative_iff_lt_one {p : SIRDParams} {y : Fin 4 → ℝ}
    (hp : p.IsPositive) (hI : 0 < y 1) :
    ((sirdEig₁ p y).re < 0 ∧ (sirdEig₂ p y).re < 0) ↔
      p.β * (y 0 - y 1) / (p.γ + p.μ) < 1 := by
  have hY : 0 < sirdDetY p y := mul_pos (mul_pos hp.1 hI) hp.2.2.2
  obtain ⟨h₁, h₂⟩ := re_sirdEig_neg_iff_of_det_pos hY
  have hX_iff : sirdTraceX p y < 0 ↔ p.β * (y 0 - y 1) / (p.γ + p.μ) < 1 := by
    rw [div_lt_one hp.2.2.2]
    simp only [sirdTraceX]
    constructor <;> intro h <;> linarith
  exact ⟨fun ⟨hneg₁, _⟩ ↦ hX_iff.mp (h₁.mp hneg₁),
    fun hlt ↦ ⟨h₁.mpr (hX_iff.mpr hlt), h₂.mpr (hX_iff.mpr hlt)⟩⟩

/-- Forward threshold theorem (`eq:xx2`): in an active SIRD state (`I > 0`) with
`S - I < 1` (e.g., `S(0) = 1`, `S ≤ 1`, `I > 0`), the existence of an explosive timescale
(`Re(λ₁) > 0` or `Re(λ₂) > 0`) implies `R_t^{SIRD} = β / (γ + μ) > 1`. -/
theorem sird_explosive_imp_rt_gt_one {p : SIRDParams} {y : Fin 4 → ℝ}
    (hp : p.IsPositive) (hI : 0 < y 1) (hSI : y 0 - y 1 < 1)
    (hexp : 0 < (sirdEig₁ p y).re ∨ 0 < (sirdEig₂ p y).re) :
    1 < sirdRt p := by
  have hY : 0 < sirdDetY p y := mul_pos (mul_pos hp.1 hI) hp.2.2.2
  obtain ⟨h₁, h₂⟩ := re_sirdEig_pos_iff_of_det_pos hY
  have hX : 0 < sirdTraceX p y := hexp.elim h₁.mp h₂.mp
  have hgt : 1 < p.β * (y 0 - y 1) / (p.γ + p.μ) :=
    (sird_explosive_iff_gt_one hp hI).mp ⟨h₁.mpr hX, h₂.mpr hX⟩
  have hle : p.β * (y 0 - y 1) / (p.γ + p.μ) < p.β / (p.γ + p.μ) := by
    apply div_lt_div_of_pos_right _ hp.2.2.2
    nlinarith [hp.1]
  rw [sirdRt_def]
  linarith

/-- Non-vacuity witness on a genuine normalized epidemic state (`S + I + R + D = 1`)
satisfying all hypotheses of `sird_explosive_imp_rt_gt_one`. -/
theorem sird_explosive_nonvacuous :
    let p : SIRDParams := ⟨3, 1 / 2, 1 / 2⟩
    let y : Fin 4 → ℝ := ![4 / 5, 1 / 10, 1 / 20, 1 / 20]
    p.IsPositive ∧ (∑ i : Fin 4, y i = 1) ∧ 0 < y 1 ∧ y 0 - y 1 < 1 ∧
      0 < (sirdEig₁ p y).re ∧ 0 < (sirdEig₂ p y).re ∧ 1 < sirdRt p := by
  intro p y
  have hp : p.IsPositive := by
    rw [SIRDParams.IsPositive_def]
    dsimp [p]
    norm_num
  have hsum : ∑ i : Fin 4, y i = 1 := by
    simp [y, Fin.sum_univ_four]
    norm_num
  have hI : 0 < y 1 := by simp [y]
  have hSI : y 0 - y 1 < 1 := by simp [y]; norm_num
  have hgt : 1 < p.β * (y 0 - y 1) / (p.γ + p.μ) := by
    dsimp [p, y]
    norm_num
  obtain ⟨hre₁, hre₂⟩ := (sird_explosive_iff_gt_one hp hI).mpr hgt
  exact ⟨hp, hsum, hI, hSI, hre₁, hre₂, sird_explosive_imp_rt_gt_one hp hI hSI (Or.inl hre₁)⟩

end Papers.arxiv_2101_06101
