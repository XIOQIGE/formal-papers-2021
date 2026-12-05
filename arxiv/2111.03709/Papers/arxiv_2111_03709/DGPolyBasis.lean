module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Space-Time DG Legendre Bases, Broken Polynomial Spaces, and Positivity Nodes

Formalizes Section 4.1 (`numerics.tex`) and Zhang–Shu positivity point sets (`limiters.tex`) of
Johnson, Rossmanith, and Vaughan (`arXiv:2111.03709`): orthonormal 1D and space-time Legendre
bases (`dgBasisPoly`, `dgBasisFun`, `dgSpaceTimeBasisFun`, `dgSpaceTimeBasisMvPoly`), index
bijection `spaceTimeIdxEquiv`, uniform mesh broken DG spaces (`dgBrokenSpace`, `dgModalExpand`),
Gauss–Legendre quadrature nodes/weights (`glNode`, `glWeight`, `glQuad_exact`), and 1D/2D
Zhang–Shu positivity sets (`spacePosFinset`, `spaceTimePosFinset`).

## Main declarations

- `Papers.«arxiv-2111.03709».dgBasisPoly`, `Papers.«arxiv-2111.03709».dgBasisFun`,
  `Papers.«arxiv-2111.03709».integral_dgBasisFun_mul`,
  `Papers.«arxiv-2111.03709».poly_eq_sum_dgBasisPoly`,
  `Papers.«arxiv-2111.03709».derivative_dgBasisPoly_eq_sum`,
  `Papers.«arxiv-2111.03709».SpaceTimeIdx`, `Papers.«arxiv-2111.03709».spaceTimeIdxEquiv`,
  `Papers.«arxiv-2111.03709».dgSpaceTimeBasisFun`,
  `Papers.«arxiv-2111.03709».integral_dgSpaceTimeBasisFun_mul`,
  `Papers.«arxiv-2111.03709».dgSpaceTimeBasisMvPoly`,
  `Papers.«arxiv-2111.03709».span_dgSpaceTimeBasisMvPoly_eq`,
  `Papers.«arxiv-2111.03709».pderiv_zero_dgSpaceTimeBasisMvPoly_mem_span`,
  `Papers.«arxiv-2111.03709».pderiv_one_dgSpaceTimeBasisMvPoly_mem_span`,
  `Papers.«arxiv-2111.03709».deriv_tau_dgSpaceTimeBasisFun_mem_span`,
  `Papers.«arxiv-2111.03709».deriv_xi_dgSpaceTimeBasisFun_mem_span`,
  `Papers.«arxiv-2111.03709».dgCellStep`, `Papers.«arxiv-2111.03709».dgCellCenter`,
  `Papers.«arxiv-2111.03709».dgCellInterval`, `Papers.«arxiv-2111.03709».dgLocalToPhys`,
  `Papers.«arxiv-2111.03709».dgBrokenSpace`, `Papers.«arxiv-2111.03709».dgModalExpand`,
  `Papers.«arxiv-2111.03709».exists_discontinuous_mem_dgBrokenSpace`,
  `Papers.«arxiv-2111.03709».glNode`, `Papers.«arxiv-2111.03709».glWeight`,
  `Papers.«arxiv-2111.03709».glQuad_exact`, `Papers.«arxiv-2111.03709».spacePosPoints`,
  `Papers.«arxiv-2111.03709».spacePosFinset`, `Papers.«arxiv-2111.03709».spaceTimePosPoints`,
  `Papers.«arxiv-2111.03709».spaceTimePosFinset`.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory TauCeti.Probability
open scoped Matrix Polynomial Nat

namespace Papers.arxiv_2111_03709

/-! ### 1. Orthonormal 1D Legendre Polynomial Basis -/

section SpatialBasis

/-- The `k`-th orthonormal Legendre polynomial on `[-1, 1]` in `ℝ[X]`. -/
def dgBasisPoly (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 * (k : ℝ) + 1)) * Polynomial.jacobiPoly ℝ 0 0 k
theorem dgBasisPoly_def (k : ℕ) : dgBasisPoly k =
    Polynomial.C (Real.sqrt (2 * (k : ℝ) + 1)) * Polynomial.jacobiPoly ℝ 0 0 k := rfl
/-- The `k`-th orthonormal 1D DG Legendre basis function on `[-1, 1]`. -/
def dgBasisFun (k : ℕ) (ξ : ℝ) : ℝ := Polynomial.probLegendreFun (-1) 1 k ξ
theorem dgBasisFun_def (k : ℕ) (ξ : ℝ) :
    dgBasisFun k ξ = Polynomial.probLegendreFun (-1) 1 k ξ := rfl
@[simp, grind =] theorem eval_dgBasisPoly (k : ℕ) (ξ : ℝ) :
    (dgBasisPoly k).eval ξ = dgBasisFun k ξ := by
  rw [dgBasisPoly_def, dgBasisFun_def, Polynomial.probLegendreFun_symm_eq 1 k ξ, div_one,
    Polynomial.aeval_legendre_eq_eval_jacobiPoly, Polynomial.eval_mul, Polynomial.eval_C]
theorem dgBasisFun_eq_sqrt_mul_aeval (k : ℕ) (ξ : ℝ) : dgBasisFun k ξ =
    Real.sqrt (2 * (k : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 0 0 k).eval ξ := by
  rw [← eval_dgBasisPoly, dgBasisPoly_def, Polynomial.eval_mul, Polynomial.eval_C]
@[simp] theorem natDegree_dgBasisPoly (k : ℕ) : (dgBasisPoly k).natDegree = k := by
  rw [dgBasisPoly_def, Polynomial.natDegree_C_mul (by positivity),
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) k]
@[simp, grind =] theorem dgBasisFun_zero (ξ : ℝ) : dgBasisFun 0 ξ = 1 :=
  Polynomial.probLegendreFun_zero (-1) 1 ξ
@[simp, grind =] theorem dgBasisFun_one (ξ : ℝ) : dgBasisFun 1 ξ = Real.sqrt 3 * ξ := by
  rw [dgBasisFun_def, Polynomial.probLegendreFun_one]; ring
theorem dgBasisFun_two (ξ : ℝ) : dgBasisFun 2 ξ = Real.sqrt 5 / 2 * (3 * ξ ^ 2 - 1) := by
  rw [dgBasisFun_def, Polynomial.probLegendreFun_two]; ring
@[fun_prop] theorem continuous_dgBasisFun (k : ℕ) : Continuous (dgBasisFun k) :=
  Polynomial.continuous_probLegendreFun (-1) 1 k
@[simp] theorem dgBasisFun_eval_one (k : ℕ) : dgBasisFun k 1 = Real.sqrt (2 * (k : ℝ) + 1) := by
  rw [dgBasisFun_def, Polynomial.probLegendreFun_symm_eq 1 k 1, div_one,
    PaperLib.Polynomial.aeval_one_legendre, mul_one]
@[simp] theorem dgBasisFun_eval_neg_one (k : ℕ) :
    dgBasisFun k (-1) = (-1 : ℝ) ^ k * Real.sqrt (2 * (k : ℝ) + 1) := by
  rw [dgBasisFun_def, Polynomial.probLegendreFun_symm_eq 1 k (-1), div_one,
    PaperLib.Polynomial.aeval_neg_one_legendre, mul_comm]
theorem dgBasisFun_neg (k : ℕ) (ξ : ℝ) : dgBasisFun k (-ξ) = (-1 : ℝ) ^ k * dgBasisFun k ξ := by
  simp only [dgBasisFun_def]
  rw [Polynomial.probLegendreFun_symm_eq 1 k (-ξ), Polynomial.probLegendreFun_symm_eq 1 k ξ,
    div_one, PaperLib.Polynomial.aeval_neg_legendre]; ring

/-- **1D DG Legendre orthonormality** (`numerics.tex:86`). -/
theorem integral_dgBasisFun_mul (m n : ℕ) :
    (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgBasisFun m ξ * dgBasisFun n ξ =
      if m = n then 1 else 0 := by
  have h := Polynomial.integral_probLegendreFun_mul_uniformMeasure
    (a := (-1 : ℝ)) (b := 1) (by norm_num) m n
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul] at h
  norm_num at h; simpa only [dgBasisFun_def] using h

/-- Explicit expansion of `p : ℝ[X]` of degree `< n` in `dgBasisPoly`. -/
theorem poly_eq_sum_dgBasisPoly (n : ℕ) {p : ℝ[X]} (hp : p.degree < (n : ℕ)) :
    p = ∑ k : Fin n, Polynomial.C ((1 / 2 : ℝ) *
      ∫ ξ in (-1 : ℝ)..1, p.eval ξ * dgBasisFun k.val ξ) * dgBasisPoly k.val := by
  conv_lhs =>
    rw [Polynomial.poly_eq_sum_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) n hp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dgBasisPoly_def, Polynomial.jacobiNormSq_zero_zero k, ← mul_assoc, ← Polynomial.C_mul]
  congr 2; have hkpos : (0 : ℝ) < 2 * (k.val : ℝ) + 1 := by positivity
  have hne : Real.sqrt (2 * (k.val : ℝ) + 1) ≠ 0 := by positivity
  rw [show (fun x : ℝ ↦ Polynomial.jacobiWeight 0 0 x * p.eval x *
      (Polynomial.jacobiPoly ℝ 0 0 k.val).eval x) = fun x : ℝ ↦
      (Real.sqrt (2 * (k.val : ℝ) + 1))⁻¹ * (p.eval x * dgBasisFun k.val x) from funext fun _ ↦ by
      rw [Polynomial.jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, one_mul,
        ← eval_dgBasisPoly, dgBasisPoly_def, Polynomial.eval_mul, Polynomial.eval_C]
      field_simp [hne], intervalIntegral.integral_const_mul]
  field_simp [hne]; rw [Real.sq_sqrt hkpos.le]

/-- Derivative of `dgBasisPoly k` expressed in `dgBasisPoly` of degree `< k`. -/
theorem derivative_dgBasisPoly_eq_sum (k : ℕ) : (dgBasisPoly k).derivative = ∑ j : Fin k,
    Polynomial.C ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      (dgBasisPoly k).derivative.eval ξ * dgBasisFun j.val ξ) * dgBasisPoly j.val :=
  poly_eq_sum_dgBasisPoly k <| by
    by_cases h0 : (dgBasisPoly k).derivative = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr
        ((Polynomial.natDegree_derivative_lt fun h ↦
          h0 (Polynomial.derivative_of_natDegree_zero h)).trans_eq (natDegree_dgBasisPoly k))

end SpatialBasis

/-! ### 2. Space-Time Indexing & Orthonormal Space-Time Legendre Basis -/

section SpaceTimeBasis

/-- Canonical 0-based index type for total degree `< M_O`: pairs `(i₁, i₂)` with `i₁ + i₂ < M_O`. -/
abbrev SpaceTimeIdx (M_O : ℕ) : Type := { p : ℕ × ℕ // p.1 + p.2 < M_O }
private lemma rowStart_sub_le (M_O k : ℕ) (hk : k ≤ M_O) : k * (k - 1) / 2 ≤ M_O * k :=
  Nat.div_le_of_le_mul (by have : k - 1 ≤ M_O := le_trans (Nat.sub_le k 1) hk; nlinarith)
private lemma rowStart_succ {M_O k : ℕ} (hk : k < M_O) :
    M_O * (k + 1) - (k + 1) * k / 2 = M_O * k - k * (k - 1) / 2 + (M_O - k) := by
  have hmul : (k + 1) * k = k * (k - 1) + k * 2 := by
    cases k with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [show (k + 1) * k / 2 = k * (k - 1) / 2 + k from by
    rw [hmul, Nat.add_mul_div_right _ _ (by norm_num)], Nat.mul_succ]
  have := rowStart_sub_le M_O k hk.le; omega
private lemma rowStart_self (M_O : ℕ) :
    M_O * M_O - M_O * (M_O - 1) / 2 = M_O * (M_O + 1) / 2 := by
  cases M_O with | zero => simp | succ m =>
    have hd : 2 ∣ (m + 1) * m := by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
    have hsubN : 2 * ((m + 1) * (m + 1) - (m + 1) * m / 2) = (m + 1) * (m + 2) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hd,
        show 2 * ((m + 1) * (m + 1)) = (m + 1) * (m + 2) + (m + 1) * m by ring, Nat.add_sub_cancel]
    simp only [Nat.add_sub_cancel]; rw [← hsubN, Nat.mul_div_cancel_left _ (by norm_num)]
private lemma rowStart_mono (M_O : ℕ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ M_O) :
    M_O * j - j * (j - 1) / 2 ≤ M_O * k - k * (k - 1) / 2 := by
  induction k with | zero => simp [Nat.le_zero.mp hjk] | succ k ih =>
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk)
      have h2 := rowStart_succ (M_O := M_O) hk; simp only [Nat.add_sub_cancel] at h2 ⊢; omega
    · exact le_rfl
/-- Canonical bijection between 0-based space-time degree pairs `(i₁, i₂)` (`i₁ + i₂ < M_O`)
and linear indices `Fin (M_O * (M_O + 1) / 2)`, matching `numerics.tex:119`. -/
def spaceTimeIdxEquiv (M_O : ℕ) : SpaceTimeIdx M_O ≃ Fin (M_O * (M_O + 1) / 2) where
  toFun p := ⟨M_O * p.1.1 - p.1.1 * (p.1.1 - 1) / 2 + p.1.2, by
    have hi1 : p.1.1 < M_O := by omega
    have h1 := rowStart_succ hi1; have h2 := rowStart_mono M_O hi1 le_rfl
    have h3 := rowStart_self M_O
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1 h2 h3; have := p.2; omega⟩
  invFun b :=
    let S := (Finset.range M_O).filter (fun k ↦ M_O * k - k * (k - 1) / 2 ≤ b.val)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.pos_of_ne_zero fun h0 ↦ (show Fin 0 from by simpa [h0] using b).elim0), by simp⟩⟩
    let i₁ := S.max' hS
    ⟨(i₁, b.val - (M_O * i₁ - i₁ * (i₁ - 1) / 2)), by
      have hi1 : i₁ < M_O := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1
      have hlt : b.val < M_O * (i₁ + 1) - (i₁ + 1) * i₁ / 2 := by
        by_cases htop : i₁ + 1 = M_O
        · rw [htop, show i₁ = M_O - 1 by omega]; exact b.isLt.trans_eq (rowStart_self M_O).symm
        · by_contra hge; push Not at hge
          have hle := Finset.le_max' S (i₁ + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by simpa [Nat.add_sub_cancel] using hge⟩); omega
      rw [rowStart_succ hi1] at hlt; omega⟩
  left_inv p := by
    rcases p with ⟨⟨i₁, i₂⟩, hp⟩; dsimp only
    let S := (Finset.range M_O).filter
      (fun k ↦ M_O * k - k * (k - 1) / 2 ≤ M_O * i₁ - i₁ * (i₁ - 1) / 2 + i₂)
    have hi1 : i₁ < M_O := by omega
    have hmem : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, Nat.le_add_right _ _⟩
    have hmax : ∀ hS, S.max' hS = i₁ := fun hS ↦ le_antisymm (Finset.max'_le S hS _ fun k hk ↦ by
      have hk_lt : k < M_O := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hk_le := (Finset.mem_filter.mp hk).2
      have hlt_s : M_O * i₁ - i₁ * (i₁ - 1) / 2 + i₂ < M_O * (i₁ + 1) - (i₁ + 1) * i₁ / 2 := by
        rw [rowStart_succ hi1]; omega
      by_contra hgt; push Not at hgt
      have hm := rowStart_mono M_O (by omega : i₁ + 1 ≤ k) hk_lt.le
      simp only [Nat.add_sub_cancel] at hm; omega) (Finset.le_max' S i₁ hmem)
    ext; · exact hmax ⟨i₁, hmem⟩
    · dsimp only; rw [hmax ⟨i₁, hmem⟩]; exact Nat.add_sub_cancel_left _ _
  right_inv b := by
    dsimp only; let S := (Finset.range M_O).filter (fun k ↦ M_O * k - k * (k - 1) / 2 ≤ b.val)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.pos_of_ne_zero fun h0 ↦ (show Fin 0 from by simpa [h0] using b).elim0), by simp⟩⟩
    ext; exact Nat.add_sub_of_le (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
@[simp, grind =] theorem spaceTimeIdxEquiv_apply (M_O : ℕ) (p : SpaceTimeIdx M_O) :
    (spaceTimeIdxEquiv M_O p).val = M_O * p.1.1 - p.1.1 * (p.1.1 - 1) / 2 + p.1.2 := rfl
theorem spaceTimeIdxEquiv_one_based {M_O ℓ₁ ℓ₂ : ℕ} (h₁ : 1 ≤ ℓ₁) (_h₁M : ℓ₁ ≤ M_O)
    (h₂ : 1 ≤ ℓ₂) (h₂M : ℓ₂ ≤ M_O + 1 - ℓ₁) :
    (spaceTimeIdxEquiv M_O ⟨(ℓ₁ - 1, ℓ₂ - 1), by omega⟩).val + 1 =
      M_O * (ℓ₁ - 1) - (ℓ₁ - 1) * (ℓ₁ - 2) / 2 + ℓ₂ := by
  rw [spaceTimeIdxEquiv_apply]; dsimp only
  have hle := rowStart_sub_le M_O (ℓ₁ - 1) (by omega)
  rw [show ℓ₁ - 1 - 1 = ℓ₁ - 2 by omega] at hle ⊢; omega
@[simp] theorem spaceTimeIdxEquiv_zero {M_O : ℕ} (hM : 0 < M_O) :
    spaceTimeIdxEquiv M_O ⟨(0, 0), by simpa using hM⟩ =
      ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ := by ext; rw [spaceTimeIdxEquiv_apply]; simp
/-- Local `Fintype` instance for `SpaceTimeIdx M_O`. -/
local instance instFintypeSpaceTimeIdx (M_O : ℕ) : Fintype (SpaceTimeIdx M_O) :=
  Fintype.ofEquiv _ (spaceTimeIdxEquiv M_O).symm
@[simp] theorem card_spaceTimeIdx (M_O : ℕ) :
    Fintype.card (SpaceTimeIdx M_O) = M_O * (M_O + 1) / 2 := by
  rw [Fintype.card_congr (spaceTimeIdxEquiv M_O), Fintype.card_fin]

/-- The `b`-th orthonormal space-time Legendre basis function `Ψ_b(τ, ξ) = Φ_{i₁}(τ) Φ_{i₂}(ξ)`. -/
def dgSpaceTimeBasisFun (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) (τ ξ : ℝ) : ℝ :=
  let idx := (spaceTimeIdxEquiv M_O).symm b; dgBasisFun idx.1.1 τ * dgBasisFun idx.1.2 ξ
theorem dgSpaceTimeBasisFun_def (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) (τ ξ : ℝ) :
    dgSpaceTimeBasisFun M_O b τ ξ = dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.1 τ *
      dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ := rfl
@[simp, grind =] theorem dgSpaceTimeBasisFun_apply (M_O : ℕ) (p : SpaceTimeIdx M_O) (τ ξ : ℝ) :
    dgSpaceTimeBasisFun M_O (spaceTimeIdxEquiv M_O p) τ ξ =
      dgBasisFun p.1.1 τ * dgBasisFun p.1.2 ξ := by
  rw [dgSpaceTimeBasisFun_def, Equiv.symm_apply_apply]
@[simp] theorem dgSpaceTimeBasisFun_zero {M_O : ℕ} (hM : 0 < M_O) (τ ξ : ℝ) :
    dgSpaceTimeBasisFun M_O ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ τ ξ = 1 := by
  rw [← spaceTimeIdxEquiv_zero hM, dgSpaceTimeBasisFun_apply, dgBasisFun_zero, dgBasisFun_zero,
    mul_one]
@[fun_prop] theorem continuous_dgSpaceTimeBasisFun (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) :
    Continuous (fun p : ℝ × ℝ ↦ dgSpaceTimeBasisFun M_O b p.1 p.2) := by
  dsimp only [dgSpaceTimeBasisFun]; fun_prop

/-- **Space-time orthonormality** (`numerics.tex:124`). -/
theorem integral_dgSpaceTimeBasisFun_mul (M_O : ℕ) (a b : Fin (M_O * (M_O + 1) / 2)) :
    (1 / 4 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        dgSpaceTimeBasisFun M_O a τ ξ * dgSpaceTimeBasisFun M_O b τ ξ =
      if a = b then 1 else 0 := by
  set ia := (spaceTimeIdxEquiv M_O).symm a; set ib := (spaceTimeIdxEquiv M_O).symm b
  simp_rw [show ∀ τ ξ : ℝ, dgSpaceTimeBasisFun M_O a τ ξ * dgSpaceTimeBasisFun M_O b τ ξ =
      (dgBasisFun ia.1.1 τ * dgBasisFun ib.1.1 τ) * (dgBasisFun ia.1.2 ξ * dgBasisFun ib.1.2 ξ)
      from fun _ _ ↦ by rw [dgSpaceTimeBasisFun_def, dgSpaceTimeBasisFun_def]; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [show (1 / 4 : ℝ) * ((∫ τ in (-1 : ℝ)..1, dgBasisFun ia.1.1 τ * dgBasisFun ib.1.1 τ) *
      (∫ ξ in (-1 : ℝ)..1, dgBasisFun ia.1.2 ξ * dgBasisFun ib.1.2 ξ)) =
      ((1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, dgBasisFun ia.1.1 τ * dgBasisFun ib.1.1 τ) *
      ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, dgBasisFun ia.1.2 ξ * dgBasisFun ib.1.2 ξ) by ring,
    integral_dgBasisFun_mul, integral_dgBasisFun_mul]
  by_cases hab : a = b
  · subst hab; simp [ia, ib]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hcomp : ia.1.1 ≠ ib.1.1 ∨ ia.1.2 ≠ ib.1.2 := by
      by_contra hnot; push Not at hnot
      exact (spaceTimeIdxEquiv M_O).symm.injective.ne hab (Subtype.ext (Prod.ext hnot.1 hnot.2))
    rcases hcomp with h1 | h2 <;> simp [*]

/-- Space-time basis function as a bivariate polynomial in `MvPolynomial (Fin 2) ℝ`. -/
def dgSpaceTimeBasisMvPoly (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) : MvPolynomial (Fin 2) ℝ :=
  let idx := (spaceTimeIdxEquiv M_O).symm b
  Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (dgBasisPoly idx.1.1) *
    Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (dgBasisPoly idx.1.2)
theorem dgSpaceTimeBasisMvPoly_def (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) :
    dgSpaceTimeBasisMvPoly M_O b = Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
        (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1) *
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2))
        (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.2) := rfl
private lemma eval_aeval_mvPoly (p : ℝ[X]) (j : Fin 2) (y : Fin 2 → ℝ) :
    MvPolynomial.eval y (Polynomial.aeval (MvPolynomial.X j) p) = p.eval (y j) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [Polynomial.eval_monomial]
@[simp, grind =] theorem eval_dgSpaceTimeBasisMvPoly (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2))
    (τ ξ : ℝ) : MvPolynomial.eval ![τ, ξ] (dgSpaceTimeBasisMvPoly M_O b) =
      dgSpaceTimeBasisFun M_O b τ ξ := by
  rw [dgSpaceTimeBasisMvPoly_def, map_mul, eval_aeval_mvPoly, eval_aeval_mvPoly,
    eval_dgBasisPoly, eval_dgBasisPoly, dgSpaceTimeBasisFun_def]; rfl
private lemma totalDegree_aeval_X_le (p : ℝ[X]) (j : Fin 2) :
    (Polynomial.aeval (MvPolynomial.X (R := ℝ) j) p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); simpa)
theorem dgSpaceTimeBasisMvPoly_mem_restrictTotalDegree (M_O : ℕ)
    (b : Fin (M_O * (M_O + 1) / 2)) :
    dgSpaceTimeBasisMvPoly M_O b ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (M_O - 1) := by
  rw [MvPolynomial.mem_restrictTotalDegree, dgSpaceTimeBasisMvPoly_def]
  set idx := (spaceTimeIdxEquiv M_O).symm b
  have h1 := totalDegree_aeval_X_le (dgBasisPoly idx.1.1) 0
  have h2 := totalDegree_aeval_X_le (dgBasisPoly idx.1.2) 1
  rw [natDegree_dgBasisPoly] at h1 h2; have hlt := idx.2
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans (by omega))

/-- For `0 < M_O`, `{ dgSpaceTimeBasisMvPoly M_O b }` spans `restrictTotalDegree`. -/
theorem span_dgSpaceTimeBasisMvPoly_eq {M_O : ℕ} (hM : 0 < M_O) :
    Submodule.span ℝ (Set.range (dgSpaceTimeBasisMvPoly M_O)) =
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ (M_O - 1) := by
  refine le_antisymm (Submodule.span_le.mpr (by
    rintro _ ⟨b, rfl⟩; exact dgSpaceTimeBasisMvPoly_mem_restrictTotalDegree M_O b)) ?_
  rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.span_le]
  rintro _ ⟨s, hs, rfl⟩; dsimp only
  have hdeg_sum : s 0 + s 1 ≤ M_O - 1 := by
    simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hs
  rw [show (MvPolynomial.monomial s 1 : MvPolynomial (Fin 2) ℝ) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) ((Polynomial.X : ℝ[X]) ^ s 0) *
        Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) ((Polynomial.X : ℝ[X]) ^ s 1) by
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two],
    poly_eq_sum_dgBasisPoly (s 0 + 1) (p := (Polynomial.X : ℝ[X]) ^ s 0)
      (by rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.lt_succ_self (s 0)),
    poly_eq_sum_dgBasisPoly (s 1 + 1) (p := (Polynomial.X : ℝ[X]) ^ s 1)
      (by rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.lt_succ_self (s 1)),
    map_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun k _ ↦ ?_; rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  simp only [Polynomial.aeval_mul, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.C_mul]
  convert Submodule.smul_mem (Submodule.span ℝ (Set.range (dgSpaceTimeBasisMvPoly M_O)))
    (((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ((Polynomial.X : ℝ[X]) ^ s 0).eval ξ * dgBasisFun k.val ξ)
      * ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
        ((Polynomial.X : ℝ[X]) ^ s 1).eval ξ * dgBasisFun l.val ξ))
    (Submodule.subset_span ⟨spaceTimeIdxEquiv M_O ⟨(k.val, l.val), by omega⟩, rfl⟩) using 1
  simp only [dgSpaceTimeBasisMvPoly_def, Equiv.symm_apply_apply, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_mul]; ring

private lemma pderiv_aeval_X_same (p : ℝ[X]) (j : Fin 2) :
    MvPolynomial.pderiv j (Polynomial.aeval (MvPolynomial.X (R := ℝ) j) p) =
      Polynomial.aeval (MvPolynomial.X (R := ℝ) j) p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => cases n with | zero => simp | succ m =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one, Polynomial.derivative_C_mul_X_pow,
        Nat.add_sub_cancel, map_natCast]; ring
private lemma pderiv_aeval_X_ne (p : ℝ[X]) {i j : Fin 2} (hij : i ≠ j) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X (R := ℝ) j) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne hij.symm, mul_zero]
private lemma deriv_dgBasisPoly_eval_sum (k : ℕ) (x : ℝ) :
    (dgBasisPoly k).derivative.eval x = ∑ j : Fin k, ((1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1,
      (dgBasisPoly k).derivative.eval s * dgBasisFun j.val s) * dgBasisFun j.val x := by
  conv_lhs => rw [derivative_dgBasisPoly_eq_sum k, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_dgBasisPoly]

/-- Partial derivative in `τ` (`pderiv 0`) of `dgSpaceTimeBasisMvPoly` stays in its span. -/
theorem pderiv_zero_dgSpaceTimeBasisMvPoly_mem_span (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) :
    MvPolynomial.pderiv 0 (dgSpaceTimeBasisMvPoly M_O b) ∈
      Submodule.span ℝ (Set.range (dgSpaceTimeBasisMvPoly M_O)) := by
  rw [dgSpaceTimeBasisMvPoly_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    pderiv_aeval_X_ne _ (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_add, pderiv_aeval_X_same,
    derivative_dgBasisPoly_eq_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hjm := lt_trans (Nat.add_lt_add_right j.isLt _) ((spaceTimeIdxEquiv M_O).symm b).2
  convert Submodule.smul_mem _ ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1).derivative.eval ξ * dgBasisFun j.val ξ)
    (Submodule.subset_span (Set.mem_range_self
      (spaceTimeIdxEquiv M_O ⟨(j.val, ((spaceTimeIdxEquiv M_O).symm b).1.2), hjm⟩))) using 1
  simp [dgSpaceTimeBasisMvPoly_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring

/-- Partial derivative in `ξ` (`pderiv 1`) of `dgSpaceTimeBasisMvPoly` stays in its span. -/
theorem pderiv_one_dgSpaceTimeBasisMvPoly_mem_span (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) :
    MvPolynomial.pderiv 1 (dgSpaceTimeBasisMvPoly M_O b) ∈
      Submodule.span ℝ (Set.range (dgSpaceTimeBasisMvPoly M_O)) := by
  rw [dgSpaceTimeBasisMvPoly_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    pderiv_aeval_X_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, pderiv_aeval_X_same,
    derivative_dgBasisPoly_eq_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hjm := lt_trans (Nat.add_lt_add_left j.isLt _) ((spaceTimeIdxEquiv M_O).symm b).2
  convert Submodule.smul_mem _ ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1,
      (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.2).derivative.eval ξ * dgBasisFun j.val ξ)
    (Submodule.subset_span (Set.mem_range_self
      (spaceTimeIdxEquiv M_O ⟨(((spaceTimeIdxEquiv M_O).symm b).1.1, j.val), hjm⟩))) using 1
  simp [dgSpaceTimeBasisMvPoly_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring

theorem hasDerivAt_dgSpaceTimeBasisFun_tau (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2))
    (τ ξ : ℝ) : HasDerivAt (fun t ↦ dgSpaceTimeBasisFun M_O b t ξ)
      ((dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1).derivative.eval τ *
        dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.2 ξ) τ := by
  simpa [dgSpaceTimeBasisFun_def, eval_dgBasisPoly] using
    ((dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.1).hasDerivAt τ).mul_const _
theorem hasDerivAt_dgSpaceTimeBasisFun_xi (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2))
    (τ ξ : ℝ) : HasDerivAt (fun x ↦ dgSpaceTimeBasisFun M_O b τ x)
      (dgBasisFun ((spaceTimeIdxEquiv M_O).symm b).1.1 τ *
        (dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.2).derivative.eval ξ) ξ := by
  simpa [dgSpaceTimeBasisFun_def, eval_dgBasisPoly] using
    ((dgBasisPoly ((spaceTimeIdxEquiv M_O).symm b).1.2).hasDerivAt ξ).const_mul _

/-- The `τ`-derivative of `dgSpaceTimeBasisFun M_O b` lies in the span of `dgSpaceTimeBasisFun`. -/
theorem deriv_tau_dgSpaceTimeBasisFun_mem_span (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) :
    (fun p : ℝ × ℝ ↦ deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t p.2) p.1) ∈
      Submodule.span ℝ (Set.range fun c (p : ℝ × ℝ) ↦ dgSpaceTimeBasisFun M_O c p.1 p.2) := by
  set idx := (spaceTimeIdxEquiv M_O).symm b
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun t ↦ dgSpaceTimeBasisFun M_O b t p.2) p.1) =
      ∑ j : Fin idx.1.1, ((1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1,
        (dgBasisPoly idx.1.1).derivative.eval s * dgBasisFun j.val s) •
        (fun p : ℝ × ℝ ↦ dgSpaceTimeBasisFun M_O (spaceTimeIdxEquiv M_O ⟨(j.val, idx.1.2),
          lt_trans (Nat.add_lt_add_right j.isLt idx.1.2) idx.2⟩) p.1 p.2) by
    ext ⟨τ, ξ⟩
    rw [(hasDerivAt_dgSpaceTimeBasisFun_tau M_O b τ ξ).deriv,
      deriv_dgBasisPoly_eval_sum, Finset.sum_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dgSpaceTimeBasisFun_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The `ξ`-derivative of `dgSpaceTimeBasisFun M_O b` lies in the span of `dgSpaceTimeBasisFun`. -/
theorem deriv_xi_dgSpaceTimeBasisFun_mem_span (M_O : ℕ) (b : Fin (M_O * (M_O + 1) / 2)) :
    (fun p : ℝ × ℝ ↦ deriv (fun x ↦ dgSpaceTimeBasisFun M_O b p.1 x) p.2) ∈
      Submodule.span ℝ (Set.range fun c (p : ℝ × ℝ) ↦ dgSpaceTimeBasisFun M_O c p.1 p.2) := by
  set idx := (spaceTimeIdxEquiv M_O).symm b
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun x ↦ dgSpaceTimeBasisFun M_O b p.1 x) p.2) =
      ∑ j : Fin idx.1.2, ((1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1,
        (dgBasisPoly idx.1.2).derivative.eval s * dgBasisFun j.val s) •
        (fun p : ℝ × ℝ ↦ dgSpaceTimeBasisFun M_O (spaceTimeIdxEquiv M_O ⟨(idx.1.1, j.val),
          lt_trans (Nat.add_lt_add_left j.isLt idx.1.1) idx.2⟩) p.1 p.2) by
    ext ⟨τ, ξ⟩
    rw [(hasDerivAt_dgSpaceTimeBasisFun_xi M_O b τ ξ).deriv,
      deriv_dgBasisPoly_eval_sum, Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dgSpaceTimeBasisFun_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end SpaceTimeBasis

/-! ### 3. Uniform Cell Grid and Broken DG Polynomial Space -/

section UniformMeshAndBrokenSpace

/-- Uniform cell width `Δx = (xHigh - xLow) / M_elem`. -/
def dgCellStep (xLow xHigh : ℝ) (M_elem : ℕ) : ℝ := (xHigh - xLow) / (M_elem : ℝ)
theorem dgCellStep_def (xLow xHigh : ℝ) (M_elem : ℕ) :
    dgCellStep xLow xHigh M_elem = (xHigh - xLow) / (M_elem : ℝ) := rfl
/-- Cell center `x_i = xLow + (i + 1/2) * Δx` for `i : Fin M_elem`. -/
def dgCellCenter (xLow xHigh : ℝ) (M_elem : ℕ) (i : Fin M_elem) : ℝ :=
  xLow + ((i : ℝ) + 1 / 2) * dgCellStep xLow xHigh M_elem
theorem dgCellCenter_def (xLow xHigh : ℝ) (M_elem : ℕ) (i : Fin M_elem) :
    dgCellCenter xLow xHigh M_elem i = xLow + ((i : ℝ) + 1 / 2) * dgCellStep xLow xHigh M_elem :=
  rfl
/-- Closed cell interval `𝒯_i = [x_i - Δx/2, x_i + Δx/2]`. -/
def dgCellInterval (xLow xHigh : ℝ) (M_elem : ℕ) (i : Fin M_elem) : Set ℝ :=
  Set.Icc (dgCellCenter xLow xHigh M_elem i - dgCellStep xLow xHigh M_elem / 2)
    (dgCellCenter xLow xHigh M_elem i + dgCellStep xLow xHigh M_elem / 2)
theorem dgCellInterval_def (xLow xHigh : ℝ) (M_elem : ℕ) (i : Fin M_elem) :
    dgCellInterval xLow xHigh M_elem i =
      Set.Icc (dgCellCenter xLow xHigh M_elem i - dgCellStep xLow xHigh M_elem / 2)
        (dgCellCenter xLow xHigh M_elem i + dgCellStep xLow xHigh M_elem / 2) := rfl
/-- Affine coordinate map `x(ξ) = x_i + (Δx / 2) * ξ` mapping `[-1, 1]` onto `𝒯_i`. -/
def dgLocalToPhys (xLow xHigh : ℝ) (M_elem : ℕ) (i : Fin M_elem) (ξ : ℝ) : ℝ :=
  dgCellCenter xLow xHigh M_elem i + (dgCellStep xLow xHigh M_elem / 2) * ξ
theorem dgLocalToPhys_def (xLow xHigh : ℝ) (M_elem : ℕ) (i : Fin M_elem) (ξ : ℝ) :
    dgLocalToPhys xLow xHigh M_elem i ξ =
      dgCellCenter xLow xHigh M_elem i + (dgCellStep xLow xHigh M_elem / 2) * ξ := rfl
theorem dgLocalToPhys_mem_dgCellInterval_iff {xLow xHigh : ℝ} (hx : xLow < xHigh)
    {M_elem : ℕ} (hM : 0 < M_elem) (i : Fin M_elem) (ξ : ℝ) :
    dgLocalToPhys xLow xHigh M_elem i ξ ∈ dgCellInterval xLow xHigh M_elem i ↔
      ξ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hstep : 0 < dgCellStep xLow xHigh M_elem := div_pos (sub_pos.mpr hx) (Nat.cast_pos.mpr hM)
  rw [dgCellInterval_def, dgLocalToPhys_def, Set.mem_Icc, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> nlinarith
theorem dgCellInterval_eq_Icc (xLow xHigh : ℝ) (M_elem : ℕ) (i : Fin M_elem) :
    dgCellInterval xLow xHigh M_elem i = Set.Icc (xLow + (i : ℝ) * dgCellStep xLow xHigh M_elem)
      (xLow + ((i : ℝ) + 1) * dgCellStep xLow xHigh M_elem) := by
  rw [dgCellInterval_def, dgCellCenter_def]; congr 1 <;> ring
theorem dgCellInterval_pairwiseDisjoint_interior {xLow xHigh : ℝ} (hx : xLow ≤ xHigh)
    (M_elem : ℕ) {i j : Fin M_elem} (hij : i ≠ j) :
    Disjoint (interior (dgCellInterval xLow xHigh M_elem i))
      (interior (dgCellInterval xLow xHigh M_elem j)) := by
  rw [dgCellInterval_eq_Icc, dgCellInterval_eq_Icc, interior_Icc, interior_Icc, Set.disjoint_left]
  intro x hxi hxj
  have hstep : 0 ≤ dgCellStep xLow xHigh M_elem :=
    div_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg _)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
    nlinarith [hxi.2, hxj.1]
  · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
    nlinarith [hxj.2, hxi.1]

/-- Union of closed DG cells covers `[xLow, xHigh]` when `xLow ≤ xHigh` and `0 < M_elem`. -/
theorem iUnion_dgCellInterval_eq_Icc {xLow xHigh : ℝ} (hx : xLow ≤ xHigh)
    {M_elem : ℕ} (hM : 0 < M_elem) :
    (⋃ i : Fin M_elem, dgCellInterval xLow xHigh M_elem i) = Set.Icc xLow xHigh := by
  have hstep : 0 ≤ dgCellStep xLow xHigh M_elem :=
    div_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg _)
  have htop : xLow + (M_elem : ℝ) * dgCellStep xLow xHigh M_elem = xHigh := by
    rw [dgCellStep_def]; field_simp [(Nat.cast_pos.mpr hM).ne']; ring
  ext x; simp only [Set.mem_iUnion, dgCellInterval_eq_Icc, Set.mem_Icc]
  refine ⟨fun ⟨i, _, _⟩ ↦ ⟨by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i.val; nlinarith, by
    have : (i : ℝ) + 1 ≤ M_elem := by exact_mod_cast i.isLt
    rw [← htop]; nlinarith⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact ⟨⟨0, hM⟩, by simp [dgCellStep_def, hx0], by simp [dgCellStep_def, hx1]⟩
  · have hsp : 0 < dgCellStep xLow xHigh M_elem := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
    by_cases hright : x = xHigh
    · subst hright; refine ⟨⟨M_elem - 1, Nat.sub_lt hM Nat.zero_lt_one⟩, ?_, ?_⟩ <;>
        [rw [Nat.cast_sub hM, Nat.cast_one]; rw [Nat.cast_sub hM, Nat.cast_one]] <;>
        nlinarith [htop]
    · let q := (x - xLow) / dgCellStep xLow xHigh M_elem
      have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx0) hsp.le
      refine ⟨⟨Nat.floor q, (Nat.floor_lt hq0).mpr (by
        rw [div_lt_iff₀ hsp]; linarith [lt_of_le_of_ne hx1 hright, htop])⟩,
        by have := Nat.floor_le hq0; rw [le_div_iff₀ hsp] at this; linarith,
        by have := Nat.lt_floor_add_one q; rw [div_lt_iff₀ hsp] at this; linarith⟩

/-- Broken DG finite element space `𝒲^{Δx}` (`numerics.tex:65`). -/
def dgBrokenSpace (xLow xHigh : ℝ) (M_elem M_deg M_eqn : ℕ) :
    Submodule ℝ (ℝ → Fin M_eqn → ℝ) where
  carrier := { w | (∀ m : Fin M_eqn,
      MemLp (fun x ↦ w x m) ⊤ (volume.restrict (Set.Icc xLow xHigh))) ∧
    ∀ i : Fin M_elem, ∀ m : Fin M_eqn, ∃ p : ℝ[X], p.natDegree ≤ M_deg ∧
      Set.EqOn (fun x ↦ w x m) p.eval (interior (dgCellInterval xLow xHigh M_elem i)) }
  zero_mem' := ⟨fun _ ↦ MemLp.zero, fun _ _ ↦ ⟨0, by simp, fun _ _ ↦ by simp⟩⟩
  add_mem' {u v} hu hv := ⟨fun m ↦ (hu.1 m).add (hv.1 m), fun i m ↦ by
    obtain ⟨p, hp, hpe⟩ := hu.2 i m; obtain ⟨q, hq, hqe⟩ := hv.2 i m
    exact ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le hp hq), fun x hx ↦ by
      simp only [Pi.add_apply, Polynomial.eval_add, hpe hx, hqe hx]⟩⟩
  smul_mem' c {u} hu := ⟨fun m ↦ (hu.1 m).const_smul c, fun i m ↦ by
    obtain ⟨p, hp, hpe⟩ := hu.2 i m
    exact ⟨Polynomial.C c * p, (Polynomial.natDegree_C_mul_le c p).trans hp, fun x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, hpe hx]⟩⟩
theorem mem_dgBrokenSpace_iff (xLow xHigh : ℝ) (M_elem M_deg M_eqn : ℕ)
    (w : ℝ → Fin M_eqn → ℝ) : w ∈ dgBrokenSpace xLow xHigh M_elem M_deg M_eqn ↔
      (∀ m : Fin M_eqn, MemLp (fun x ↦ w x m) ⊤ (volume.restrict (Set.Icc xLow xHigh))) ∧
      ∀ i : Fin M_elem, ∀ m : Fin M_eqn, ∃ p : ℝ[X], p.natDegree ≤ M_deg ∧
        Set.EqOn (fun x ↦ w x m) p.eval (interior (dgCellInterval xLow xHigh M_elem i)) := Iff.rfl

/-- Cellwise modal DG expansion from Legendre coefficients `Q i k m` on `[xLow, xHigh]`. -/
def dgModalExpand (xLow xHigh : ℝ) (M_elem M_deg M_eqn : ℕ)
    (Q : Fin M_elem → Fin (M_deg + 1) → Fin M_eqn → ℝ) (x : ℝ) (m : Fin M_eqn) : ℝ :=
  @dite ℝ (∃ i : Fin M_elem, x ∈ dgCellInterval xLow xHigh M_elem i) (Classical.propDecidable _)
    (fun h ↦ let i := Classical.choose h
      ∑ k : Fin (M_deg + 1), Q i k m * dgBasisFun k.val
        (2 * (x - dgCellCenter xLow xHigh M_elem i) / dgCellStep xLow xHigh M_elem)) (fun _ ↦ 0)
theorem dgModalExpand_def (xLow xHigh : ℝ) (M_elem M_deg M_eqn : ℕ)
    (Q : Fin M_elem → Fin (M_deg + 1) → Fin M_eqn → ℝ) (x : ℝ) (m : Fin M_eqn) :
    dgModalExpand xLow xHigh M_elem M_deg M_eqn Q x m = @dite ℝ
      (∃ i : Fin M_elem, x ∈ dgCellInterval xLow xHigh M_elem i) (Classical.propDecidable _)
      (fun h ↦ let i := Classical.choose h; ∑ k : Fin (M_deg + 1), Q i k m * dgBasisFun k.val
        (2 * (x - dgCellCenter xLow xHigh M_elem i) / dgCellStep xLow xHigh M_elem))
      (fun _ ↦ 0) := rfl
private lemma choose_cell_eq_of_mem_interior {xLow xHigh : ℝ} (hx : xLow ≤ xHigh) {M_elem : ℕ}
    {i : Fin M_elem} {x : ℝ} (hxint : x ∈ interior (dgCellInterval xLow xHigh M_elem i))
    (hex : ∃ j : Fin M_elem, x ∈ dgCellInterval xLow xHigh M_elem j) :
    Classical.choose hex = i := by
  have hstep : 0 ≤ dgCellStep xLow xHigh M_elem :=
    div_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg _)
  by_contra hne; have hxj := Classical.choose_spec hex
  rw [dgCellInterval_eq_Icc, Set.mem_Icc] at hxj
  rw [dgCellInterval_eq_Icc, interior_Icc, Set.mem_Ioo] at hxint
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : ((Classical.choose hex).val : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
    nlinarith [hxj.2, hxint.1]
  · have : (i : ℝ) + 1 ≤ ((Classical.choose hex).val : ℝ) := by exact_mod_cast hgt
    nlinarith [hxint.2, hxj.1]

/-- Evaluation of `dgModalExpand` on cell interior `𝒯_i^∘` when `xLow ≤ xHigh`. -/
theorem dgModalExpand_eq_of_mem_interior {xLow xHigh : ℝ} (hx : xLow ≤ xHigh)
    {M_elem : ℕ} (M_deg M_eqn : ℕ) (Q : Fin M_elem → Fin (M_deg + 1) → Fin M_eqn → ℝ)
    {i : Fin M_elem} {x : ℝ} (hxint : x ∈ interior (dgCellInterval xLow xHigh M_elem i))
    (m : Fin M_eqn) : dgModalExpand xLow xHigh M_elem M_deg M_eqn Q x m =
      ∑ k : Fin (M_deg + 1), Q i k m * dgBasisFun k.val
        (2 * (x - dgCellCenter xLow xHigh M_elem i) / dgCellStep xLow xHigh M_elem) := by
  have hex : ∃ j : Fin M_elem, x ∈ dgCellInterval xLow xHigh M_elem j := ⟨i, interior_subset hxint⟩
  rw [dgModalExpand_def, dite_eq_left hex, choose_cell_eq_of_mem_interior hx hxint hex]

/-- Every cellwise modal DG expansion `dgModalExpand` belongs to `dgBrokenSpace`. -/
theorem dgModalExpand_mem_dgBrokenSpace {xLow xHigh : ℝ} (hx : xLow < xHigh)
    {M_elem : ℕ} (hM : 0 < M_elem) (M_deg M_eqn : ℕ)
    (Q : Fin M_elem → Fin (M_deg + 1) → Fin M_eqn → ℝ) :
    dgModalExpand xLow xHigh M_elem M_deg M_eqn Q ∈
      dgBrokenSpace xLow xHigh M_elem M_deg M_eqn := by
  classical
  have hstep_pos : 0 < dgCellStep xLow xHigh M_elem :=
    div_pos (sub_pos.mpr hx) (Nat.cast_pos.mpr hM)
  have hEqOn : ∀ i : Fin M_elem, ∀ m : Fin M_eqn, ∃ p : ℝ[X], p.natDegree ≤ M_deg ∧
      Set.EqOn (fun x ↦ dgModalExpand xLow xHigh M_elem M_deg M_eqn Q x m) p.eval
        (interior (dgCellInterval xLow xHigh M_elem i)) := fun i m ↦ by
    let aff : ℝ[X] := Polynomial.C (2 / dgCellStep xLow xHigh M_elem) *
      (Polynomial.X - Polynomial.C (dgCellCenter xLow xHigh M_elem i))
    refine ⟨∑ k : Fin (M_deg + 1), Polynomial.C (Q i k m) * (dgBasisPoly k.val).comp aff,
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_), fun x hxi ↦ ?_⟩
    · have haff : aff.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_comp_le).trans ?_)
      rw [natDegree_dgBasisPoly]; exact (Nat.mul_le_mul_left k.val haff).trans (by omega)
    · dsimp only; rw [dgModalExpand_eq_of_mem_interior hx.le M_deg M_eqn Q hxi m]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, eval_dgBasisPoly, aff, Polynomial.eval_sub, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
  rw [mem_dgBrokenSpace_iff]; refine ⟨fun m ↦ ?_, hEqOn⟩
  let g : ℝ → ℝ := fun x ↦ ∑ i : Fin M_elem,
    (interior (dgCellInterval xLow xHigh M_elem i)).indicator (Classical.choose (hEqOn i m)).eval x
  have hg_meas : Measurable g := Finset.measurable_sum _ fun i _ ↦ Measurable.indicator
    (Classical.choose (hEqOn i m)).continuous.measurable measurableSet_interior
  have hae : (fun x ↦ dgModalExpand xLow xHigh M_elem M_deg M_eqn Q x m) =ᵐ[volume.restrict
      (Set.Icc xLow xHigh)] g := by
    have hae_E : ∀ᵐ x ∂(volume.restrict (Set.Icc xLow xHigh)), x ∈ Set.Icc xLow xHigh ∧
        x ∉ ⋃ i : Fin M_elem, {dgCellCenter xLow xHigh M_elem i - dgCellStep xLow xHigh M_elem / 2,
          dgCellCenter xLow xHigh M_elem i + dgCellStep xLow xHigh M_elem / 2} := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null (fun _ ⟨hn, hxI⟩ ↦ by by_contra hxE; exact hn ⟨hxI, hxE⟩)
        (measure_iUnion_null fun _ ↦ Set.Finite.measure_zero (by simp) volume)
    filter_upwards [hae_E] with x ⟨hxIcc, hxE⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp ((iUnion_dgCellInterval_eq_Icc hx.le hM).symm ▸ hxIcc)
    have hxint : x ∈ interior (dgCellInterval xLow xHigh M_elem i) := by
      rw [dgCellInterval_def, interior_Icc, Set.mem_Ioo]
      rw [dgCellInterval_def, Set.mem_Icc] at hxi
      have hne : x ≠ dgCellCenter xLow xHigh M_elem i - dgCellStep xLow xHigh M_elem / 2 ∧
          x ≠ dgCellCenter xLow xHigh M_elem i + dgCellStep xLow xHigh M_elem / 2 :=
        ⟨fun h ↦ hxE (Set.mem_iUnion.mpr ⟨i, Or.inl h⟩),
          fun h ↦ hxE (Set.mem_iUnion.mpr ⟨i, Or.inr h⟩)⟩
      exact ⟨lt_of_le_of_ne hxi.1 hne.1.symm, lt_of_le_of_ne hxi.2 hne.2⟩
    have hs := Finset.sum_eq_single (s := Finset.univ) (f := fun j ↦
      (interior (dgCellInterval xLow xHigh M_elem j)).indicator
        (Classical.choose (hEqOn j m)).eval x) i
      (fun j _ hji ↦ Set.indicator_of_notMem (Set.disjoint_left.mp
        (dgCellInterval_pairwiseDisjoint_interior hx.le M_elem hji.symm) hxint) _)
      (fun hi ↦ absurd (mem_univ i) hi)
    dsimp only [g]; rw [hs, Set.indicator_of_mem hxint]
    exact (Classical.choose_spec (hEqOn i m)).2 hxint
  choose C hC using fun k : Fin (M_deg + 1) ↦
    isCompact_Icc.exists_bound_of_continuousOn (continuous_dgBasisFun k.val).continuousOn
  refine memLp_top_of_bound (hg_meas.aestronglyMeasurable.congr hae.symm)
    (∑ i : Fin M_elem, ∑ k : Fin (M_deg + 1), |Q i k m| * max (C k) 0)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hex : ∃ i, x ∈ dgCellInterval xLow xHigh M_elem i
  · rw [dgModalExpand_def, dite_eq_left hex, Real.norm_eq_abs]
    set i := Classical.choose hex; have hxi := Classical.choose_spec hex
    have hξ : 2 * (x - dgCellCenter xLow xHigh M_elem i) / dgCellStep xLow xHigh M_elem ∈
        Set.Icc (-1 : ℝ) 1 := by
      rw [dgCellInterval_def, Set.mem_Icc] at hxi
      constructor <;> [rw [le_div_iff₀ hstep_pos]; rw [div_le_iff₀ hstep_pos]] <;> linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (le_max_right _ _)) (mem_univ i)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hC k _ hξ).trans (le_max_left _ _)) (abs_nonneg _)
  · rw [dgModalExpand_def, dite_eq_right hex, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (le_max_right _ _)

/-- Non-continuity witness: piecewise-constant jump at midpoint lies in `dgBrokenSpace`. -/
theorem exists_discontinuous_mem_dgBrokenSpace :
    ∃ w ∈ dgBrokenSpace 0 2 2 0 1, w (1 / 2) 0 ≠ w (3 / 2) 0 := by
  let Q : Fin 2 → Fin 1 → Fin 1 → ℝ := fun i _ _ ↦ if i = 0 then 1 else 2
  refine ⟨dgModalExpand 0 2 2 0 1 Q,
    dgModalExpand_mem_dgBrokenSpace (by norm_num) (by norm_num) 0 1 Q, ?_⟩
  rw [dgModalExpand_eq_of_mem_interior (by norm_num : (0 : ℝ) ≤ 2) 0 1 Q (i := 0) (x := 1 / 2)
      (by rw [dgCellInterval_eq_Icc, dgCellStep_def, interior_Icc]; norm_num) 0,
    dgModalExpand_eq_of_mem_interior (by norm_num : (0 : ℝ) ≤ 2) 0 1 Q (i := 1) (x := 3 / 2)
      (by rw [dgCellInterval_eq_Icc, dgCellStep_def, interior_Icc]; norm_num) 0]; simp [Q]

end UniformMeshAndBrokenSpace

/-! ### 4. Gauss–Legendre Quadrature and Zhang–Shu Positivity Point Sets -/

section GaussLegendreAndPosPoints

/-- The `a`-th `M_O`-point Gauss–Legendre quadrature node on `(-1, 1)`. -/
def glNode (M_O : ℕ) (a : Fin M_O) : ℝ := Polynomial.jacobiZero 0 0 M_O a
theorem glNode_def (M_O : ℕ) (a : Fin M_O) : glNode M_O a = Polynomial.jacobiZero 0 0 M_O a := rfl
/-- The `a`-th `M_O`-point Gauss–Legendre quadrature weight. -/
def glWeight (M_O : ℕ) (a : Fin M_O) : ℝ := Polynomial.gaussJacobiWeight 0 0 M_O a
theorem glWeight_def (M_O : ℕ) (a : Fin M_O) :
    glWeight M_O a = Polynomial.gaussJacobiWeight 0 0 M_O a := rfl
theorem glWeight_pos (M_O : ℕ) (a : Fin M_O) : 0 < glWeight M_O a :=
  Polynomial.gaussJacobiWeight_pos (by norm_num) (by norm_num) M_O a
theorem sum_glWeight {M_O : ℕ} (hM : 0 < M_O) : ∑ a : Fin M_O, glWeight M_O a = 2 := by
  simp_rw [glWeight_def]
  rw [Polynomial.sum_gaussJacobiWeight (by norm_num) (by norm_num) hM,
    Polynomial.jacobiNormSq_zero_zero]; norm_num
theorem glNode_mem_Ioo (M_O : ℕ) (a : Fin M_O) : glNode M_O a ∈ Set.Ioo (-1 : ℝ) 1 :=
  Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) M_O a
theorem strictMono_glNode (M_O : ℕ) : StrictMono (glNode M_O) := fun _ _ h ↦
  Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) M_O h
theorem injective_glNode (M_O : ℕ) : Function.Injective (glNode M_O) :=
  (strictMono_glNode M_O).injective
@[simp] theorem eval_legendre_glNode (M_O : ℕ) (a : Fin M_O) :
    (Polynomial.jacobiPoly ℝ 0 0 M_O).eval (glNode M_O a) = 0 := by
  rw [glNode_def]
  exact Polynomial.eval_jacobiZero (by norm_num) (by norm_num) M_O a

/-- **Gauss–Legendre quadrature exactness** for `p.natDegree < 2 * M_O`. -/
theorem glQuad_exact (M_O : ℕ) {p : ℝ[X]} (hp : p.natDegree < 2 * M_O) :
    ∫ x in (-1 : ℝ)..1, p.eval x = ∑ a : Fin M_O, glWeight M_O a * p.eval (glNode M_O a) := by
  have h := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight (α := 0) (β := 0)
    (by norm_num) (by norm_num) M_O
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp))
  rw [show ∫ x in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 0 x * p.eval x =
      ∫ x in (-1 : ℝ)..1, p.eval x from intervalIntegral.integral_congr fun x _ ↦ by
      rw [Polynomial.jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, one_mul]] at h
  simpa only [glWeight_def, glNode_def] using h

/-- Discrete orthonormality of 1D DG Legendre basis functions of degree `< M_O`. -/
theorem sum_glWeight_mul_dgBasisFun_mul {M_O m n : ℕ} (hm : m < M_O) (hn : n < M_O) :
    (1 / 2 : ℝ) * ∑ a : Fin M_O,
        glWeight M_O a * dgBasisFun m (glNode M_O a) * dgBasisFun n (glNode M_O a) =
      if m = n then 1 else 0 := by
  let p : ℝ[X] := dgBasisPoly m * dgBasisPoly n
  have h1 : ∀ x : ℝ, p.eval x = dgBasisFun m x * dgBasisFun n x := fun _ ↦ by
    simp only [p, Polynomial.eval_mul, eval_dgBasisPoly]
  have hq := glQuad_exact M_O ((Polynomial.natDegree_mul_le).trans_lt (by
    rw [natDegree_dgBasisPoly, natDegree_dgBasisPoly]; omega) : p.natDegree < 2 * M_O)
  rw [intervalIntegral.integral_congr fun _ _ ↦ h1 _, Finset.sum_congr rfl fun _ _ ↦ by rw [h1]]
    at hq
  rw [show (∑ a : Fin M_O, glWeight M_O a * dgBasisFun m (glNode M_O a) *
      dgBasisFun n (glNode M_O a)) = ∑ a : Fin M_O, glWeight M_O a *
      (dgBasisFun m (glNode M_O a) * dgBasisFun n (glNode M_O a)) from
    Finset.sum_congr rfl fun _ _ ↦ by ring, ← hq, integral_dgBasisFun_mul]

/-- Discrete orthonormality of space-time DG Legendre basis functions on `M_O × M_O` GL nodes. -/
theorem sum_glWeight_mul_dgSpaceTimeBasisFun_mul (M_O : ℕ) (a b : Fin (M_O * (M_O + 1) / 2)) :
    (1 / 4 : ℝ) * ∑ i : Fin M_O, ∑ j : Fin M_O, glWeight M_O i * glWeight M_O j *
        dgSpaceTimeBasisFun M_O a (glNode M_O i) (glNode M_O j) *
        dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j) = if a = b then 1 else 0 := by
  set ia := (spaceTimeIdxEquiv M_O).symm a; set ib := (spaceTimeIdxEquiv M_O).symm b
  rw [show (1 / 4 : ℝ) * ∑ i : Fin M_O, ∑ j : Fin M_O, glWeight M_O i * glWeight M_O j *
        dgSpaceTimeBasisFun M_O a (glNode M_O i) (glNode M_O j) *
        dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j) =
      ((1 / 2 : ℝ) * ∑ i : Fin M_O, glWeight M_O i * dgBasisFun ia.1.1 (glNode M_O i) *
        dgBasisFun ib.1.1 (glNode M_O i)) * ((1 / 2 : ℝ) * ∑ j : Fin M_O, glWeight M_O j *
        dgBasisFun ia.1.2 (glNode M_O j) * dgBasisFun ib.1.2 (glNode M_O j)) by
      rw [mul_mul_mul_comm, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [dgSpaceTimeBasisFun_def]; ring,
    sum_glWeight_mul_dgBasisFun_mul (lt_of_le_of_lt (Nat.le_add_right _ _) ia.2)
      (lt_of_le_of_lt (Nat.le_add_right _ _) ib.2),
    sum_glWeight_mul_dgBasisFun_mul (lt_of_le_of_lt (Nat.le_add_left _ _) ia.2)
      (lt_of_le_of_lt (Nat.le_add_left _ _) ib.2)]
  by_cases hab : a = b
  · subst hab; simp [ia, ib]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hcomp : ia.1.1 ≠ ib.1.1 ∨ ia.1.2 ≠ ib.1.2 := by
      by_contra hnot; push Not at hnot
      exact (spaceTimeIdxEquiv M_O).symm.injective.ne hab (Subtype.ext (Prod.ext hnot.1 hnot.2))
    rcases hcomp with h1 | h2 <;> simp [*]

/-- 1D Zhang–Shu positivity point set `𝕏_{M_O} = {-1, 1} ∪ Set.range (glNode M_O)`. -/
def spacePosPoints (M_O : ℕ) : Set ℝ := {-1, 1} ∪ Set.range (glNode M_O)
theorem spacePosPoints_def (M_O : ℕ) : spacePosPoints M_O = {-1, 1} ∪ Set.range (glNode M_O) := rfl
/-- 1D Zhang–Shu positivity point finset `𝕏_{M_O}` of cardinality `M_O + 2`. -/
def spacePosFinset (M_O : ℕ) : Finset ℝ := {-1, 1} ∪ Finset.univ.image (glNode M_O)
theorem spacePosFinset_def (M_O : ℕ) :
    spacePosFinset M_O = {-1, 1} ∪ Finset.univ.image (glNode M_O) := rfl
@[simp, grind =] theorem coe_spacePosFinset (M_O : ℕ) :
    (spacePosFinset M_O : Set ℝ) = spacePosPoints M_O := by
  ext x; simp [spacePosFinset_def, spacePosPoints_def, or_assoc]
@[simp] theorem card_spacePosFinset (M_O : ℕ) : (spacePosFinset M_O).card = M_O + 2 := by
  have hdisj : Disjoint ({-1, 1} : Finset ℝ) (Finset.univ.image (glNode M_O)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx2; have hIoo := glNode_mem_Ioo M_O a
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with hneg | hone <;> linarith [hIoo.1, hIoo.2]
  rw [spacePosFinset_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_pair (by norm_num : (-1 : ℝ) ≠ 1),
    Finset.card_image_of_injective _ (injective_glNode M_O), Finset.card_univ, Fintype.card_fin]
  omega
theorem spacePosPoints_eq_roots (M_O : ℕ) :
    spacePosPoints M_O =
      {-1, 1} ∪ { ξ : ℝ | (Polynomial.jacobiPoly ℝ 0 0 M_O).eval ξ = 0 } := by
  rw [spacePosPoints_def]; congr 1; ext ξ; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ eval_legendre_glNode M_O a, fun hξ ↦ ?_⟩
  exact (Polynomial.mem_roots_jacobiPoly_iff_exists_jacobiZero (by norm_num) (by norm_num)).mp
    ((Polynomial.mem_roots (Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 M_O)).mpr
      hξ)
@[simp] theorem neg_one_mem_spacePosPoints (M_O : ℕ) : (-1 : ℝ) ∈ spacePosPoints M_O :=
  Or.inl (Set.mem_insert _ _)
@[simp] theorem one_mem_spacePosPoints (M_O : ℕ) : (1 : ℝ) ∈ spacePosPoints M_O :=
  Or.inl (Set.mem_insert_of_mem _ rfl)
@[simp] theorem glNode_mem_spacePosPoints (M_O : ℕ) (a : Fin M_O) :
    glNode M_O a ∈ spacePosPoints M_O := Or.inr ⟨a, rfl⟩

/-- 2D space-time Zhang–Shu positivity point set `𝕏²_{M_O} = 𝕏_{M_O} ×ˢ 𝕏_{M_O}`. -/
def spaceTimePosPoints (M_O : ℕ) : Set (ℝ × ℝ) := spacePosPoints M_O ×ˢ spacePosPoints M_O
theorem spaceTimePosPoints_def (M_O : ℕ) :
    spaceTimePosPoints M_O = spacePosPoints M_O ×ˢ spacePosPoints M_O := rfl
/-- 2D space-time Zhang–Shu positivity point finset `𝕏²_{M_O}` of card `(M_O + 2) ^ 2`. -/
def spaceTimePosFinset (M_O : ℕ) : Finset (ℝ × ℝ) := spacePosFinset M_O ×ˢ spacePosFinset M_O
theorem spaceTimePosFinset_def (M_O : ℕ) :
    spaceTimePosFinset M_O = spacePosFinset M_O ×ˢ spacePosFinset M_O := rfl
@[simp, grind =] theorem coe_spaceTimePosFinset (M_O : ℕ) :
    (spaceTimePosFinset M_O : Set (ℝ × ℝ)) = spaceTimePosPoints M_O := by
  rw [spaceTimePosFinset_def, spaceTimePosPoints_def, Finset.coe_product, coe_spacePosFinset]
@[simp] theorem card_spaceTimePosFinset (M_O : ℕ) : (spaceTimePosFinset M_O).card = (M_O + 2) ^ 2 :=
  by rw [spaceTimePosFinset_def, Finset.card_product, card_spacePosFinset, sq]
theorem glNode_pair_mem_spaceTimePosPoints (M_O : ℕ) (a b : Fin M_O) :
    (glNode M_O a, glNode M_O b) ∈ spaceTimePosPoints M_O :=
  ⟨glNode_mem_spacePosPoints M_O a, glNode_mem_spacePosPoints M_O b⟩
theorem glNode_interface_neg_one_mem_spaceTimePosPoints (M_O : ℕ) (a : Fin M_O) :
    (glNode M_O a, (-1 : ℝ)) ∈ spaceTimePosPoints M_O :=
  ⟨glNode_mem_spacePosPoints M_O a, neg_one_mem_spacePosPoints M_O⟩
theorem glNode_interface_one_mem_spaceTimePosPoints (M_O : ℕ) (a : Fin M_O) :
    (glNode M_O a, (1 : ℝ)) ∈ spaceTimePosPoints M_O :=
  ⟨glNode_mem_spacePosPoints M_O a, one_mem_spacePosPoints M_O⟩
theorem neg_one_interface_glNode_mem_spaceTimePosPoints (M_O : ℕ) (a : Fin M_O) :
    ((-1 : ℝ), glNode M_O a) ∈ spaceTimePosPoints M_O :=
  ⟨neg_one_mem_spacePosPoints M_O, glNode_mem_spacePosPoints M_O a⟩
theorem spaceTimePosPoints_subset_Icc (M_O : ℕ) :
    spaceTimePosPoints M_O ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  refine Set.prod_mono ?_ ?_ <;> exact fun x hx ↦ by
    rcases hx with (rfl | rfl) | ⟨a, rfl⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · exact Set.Ioo_subset_Icc_self (glNode_mem_Ioo M_O a)

end GaussLegendreAndPosPoints

end Papers.arxiv_2111_03709
