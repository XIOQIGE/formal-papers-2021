module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Sadat Mousavi, Somayeh Bahrami,
   Anastasios Kouvelas, "Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in
   Presence of Disturbances and Uncertainties", arXiv:2107.13216v1,
   https://arxiv.org/abs/2107.13216. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.RobustControl.HInftyCertificate
public import Papers.arxiv_2107_13216.MatrixPrelims

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Continuous-Time Bounded Real Lemma (BRL)

This module formalizes the continuous-time Bounded Real Lemma used in Section IV-C and Section V
of the source paper: feasibility of the strict matrix inequality `brlMatrix A B C P γ ≺ 0` with
`P ≻ 0` and `γ > 0` implies:

1. **Closed-loop Hurwitz stability** (`brl_hurwitzStable`, `A.IsHurwitzStable`);
2. **Invertibility along the imaginary axis** (`isUnit_complex_sub_of_hurwitz`);
3. **Pointwise frequency-domain operator norm bound** `‖C (iω I - A)⁻¹ B‖₂ < γ`
   (`brl_l2OpNorm_transferFunction_lt`) and **strict continuous $H_\infty$ norm bound**
   `RobustControl.hInftyNorm (transferFunction A B C) < γ` (`brl_hInftyNorm_lt`);
4. **Time-domain $L^2$ energy dissipation** (`brl_timeDomain_l2_gain_le` and strict
   `brl_timeDomain_l2_gain_lt` for nonzero continuous disturbances from zero initial state).

## Source correspondence

- `\label{lm}`, `\label{Hi}` (Section IV-C, Bounded Real Lemma): `brlMatrix`, `transferFunction`,
  `brl_hurwitzStable`, `brl_l2OpNorm_transferFunction_lt`, `brl_hInftyNorm_lt`,
  `brl_timeDomain_l2_gain_le`, `brl_timeDomain_l2_gain_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2107_13216

open Matrix MeasureTheory

/-- The Bounded Real Lemma block matrix
`[[Aᵀ P + P A, P B, Cᵀ], [Bᵀ P, -γ² I, 0], [C, 0, -I]]`
for a linear time-invariant system `(A, B, C)`, quadratic Lyapunov matrix `P`, and gain bound `γ`.
-/
def brlMatrix {n m p : Type*} [Fintype n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ :=
  fromBlocks
    (fromBlocks (Aᵀ * P + P * A) (P * B) (Bᵀ * P) (-(γ ^ 2) • (1 : Matrix m m ℝ)))
    (fromRows Cᵀ (0 : Matrix m p ℝ))
    (fromCols C (0 : Matrix p m ℝ))
    (-(1 : Matrix p p ℝ))

lemma brlMatrix_def {n m p : Type*} [Fintype n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ) :
    brlMatrix A B C P γ =
      fromBlocks
        (fromBlocks (Aᵀ * P + P * A) (P * B) (Bᵀ * P) (-(γ ^ 2) • (1 : Matrix m m ℝ)))
        (fromRows Cᵀ (0 : Matrix m p ℝ))
        (fromCols C (0 : Matrix p m ℝ))
        (-(1 : Matrix p p ℝ)) := rfl

private lemma dotProduct_mulVec_symm_real {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) (u v : n → ℝ) :
    (P *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (P *ᵥ v) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq]

private lemma mulVec_dotProduct_symm_real {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) (u v : n → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec_symm_real hP]

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_sum_elim' {m n : Type*} [Fintype m] [Fintype n]
    (x u : m → ℝ) (y v : n → ℝ) :
    Sum.elim x y ⬝ᵥ Sum.elim u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma brlMatrix_quadForm {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {P : Matrix n n ℝ}
    (hP : Pᵀ = P) (γ : ℝ) (x : n → ℝ) (d : m → ℝ) :
    let w : (n ⊕ m) ⊕ p → ℝ := Sum.elim (Sum.elim x d) (C *ᵥ x)
    w ⬝ᵥ ((-brlMatrix A B C P γ) *ᵥ w) =
      -2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ d))) + γ ^ 2 * (d ⬝ᵥ d) - (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
  intro w
  have h1 : x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x) = 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, dotProduct_comm (A *ᵥ x) (P *ᵥ x),
      dotProduct_mulVec_symm_real hP, two_mul]
  have h2 : x ⬝ᵥ ((P * B) *ᵥ d) = x ⬝ᵥ (P *ᵥ (B *ᵥ d)) := by
    rw [Matrix.mulVec_mulVec]
  have h3 : d ⬝ᵥ ((Bᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (B *ᵥ d)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm, dotProduct_mulVec_symm_real hP]
  have h4 : x ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ x)) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hmul : w ⬝ᵥ (brlMatrix A B C P γ *ᵥ w) =
      2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ d))) - γ ^ 2 * (d ⬝ᵥ d) + (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    have hsplit : ∀ v : (n ⊕ m) ⊕ p → ℝ,
        w ⬝ᵥ v = (x ⬝ᵥ fun i ↦ v (Sum.inl (Sum.inl i))) +
          (d ⬝ᵥ fun j ↦ v (Sum.inl (Sum.inr j))) + (C *ᵥ x ⬝ᵥ fun k ↦ v (Sum.inr k)) := by
      intro v
      simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hsplit]
    have hx_part : (fun i : n ↦ (brlMatrix A B C P γ *ᵥ w) (Sum.inl (Sum.inl i))) =
        (Aᵀ * P + P * A) *ᵥ x + (P * B) *ᵥ d + Cᵀ *ᵥ (C *ᵥ x) := by
      ext i
      simp only [brlMatrix, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    have hd_part : (fun j : m ↦ (brlMatrix A B C P γ *ᵥ w) (Sum.inl (Sum.inr j))) =
        (Bᵀ * P) *ᵥ x + (-(γ ^ 2) • (1 : Matrix m m ℝ)) *ᵥ d := by
      ext j
      simp only [brlMatrix, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inr, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hz_part : (fun k : p ↦ (brlMatrix A B C P γ *ᵥ w) (Sum.inr k)) =
        C *ᵥ x + (-(1 : Matrix p p ℝ)) *ᵥ (C *ᵥ x) := by
      ext k
      simp only [brlMatrix, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero]
    rw [hx_part, hd_part, hz_part, dotProduct_add, dotProduct_add, dotProduct_add,
      dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, h1, h2, h3, h4,
      Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]
    ring
  rw [Matrix.neg_mulVec, dotProduct_neg, hmul]
  ring

private lemma brlMatrix_topLeft_posDef {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    (hLMI : (-brlMatrix A B C P γ).PosDef) :
    (-(Aᵀ * P + P * A)).PosDef := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype p := Fintype.ofFinite p
  have hinj : Function.Injective (fun i : n ↦ (Sum.inl (Sum.inl i) : (n ⊕ m) ⊕ p)) :=
    fun _ _ hij ↦ Sum.inl.inj (Sum.inl.inj hij)
  have hsub := hLMI.submatrix hinj
  have heq : (-brlMatrix A B C P γ).submatrix (fun i : n ↦ Sum.inl (Sum.inl i))
      (fun i : n ↦ Sum.inl (Sum.inl i)) = -(Aᵀ * P + P * A) := by
    ext i j
    simp [brlMatrix]
  rwa [heq] at hsub

/-- **Bounded Real Lemma (Part 1 — Hurwitz stability)**:
If `P.PosDef` and `(-brlMatrix A B C P γ).PosDef`, then `A` is Hurwitz stable (`A.IsHurwitzStable`).
-/
theorem brl_hurwitzStable {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    (hP : P.PosDef) (hLMI : (-brlMatrix A B C P γ).PosDef) :
    A.IsHurwitzStable := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype p := Fintype.ofFinite p
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro s v hv hAv
  have hTL : (-(Aᵀ * P + P * A)).PosDef := brlMatrix_topLeft_posDef hLMI
  have hPsymm : Pᵀ = P := hP.isHermitian
  let u : n → ℝ := fun i ↦ (v i).re
  let w : n → ℝ := fun i ↦ (v i).im
  have hAu : A *ᵥ u = s.re • u - s.im • w := by
    ext i
    have hi := congrArg Complex.re (congrFun hAv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Pi.sub_apply] at hi ⊢
    exact hi
  have hAw : A *ᵥ w = s.im • u + s.re • w := by
    ext i
    have hi := congrArg Complex.im (congrFun hAv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Pi.add_apply] at hi ⊢
    simpa [u, w, add_comm] using hi
  have hquad (x : n → ℝ) :
      x ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ x) = -2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← Matrix.mulVec_mulVec, dotProduct_comm (A *ᵥ x) (P *ᵥ x),
      dotProduct_mulVec_symm_real hPsymm]
    ring
  have hsum : u ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ u) + w ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ w) =
      -2 * s.re * (u ⬝ᵥ (P *ᵥ u) + w ⬝ᵥ (P *ᵥ w)) := by
    rw [hquad u, hquad w, hAu, hAw, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mulVec_dotProduct_symm_real hPsymm u w]
    ring
  have huw_ne : u ≠ 0 ∨ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hpos_L : 0 < u ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ u) + w ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ w) := by
    rcases huw_ne with hu | hw
    · exact add_pos_of_pos_of_nonneg (by simpa using hTL.dotProduct_mulVec_pos hu)
        (by simpa using hTL.posSemidef.dotProduct_mulVec_nonneg w)
    · exact add_pos_of_nonneg_of_pos (by simpa using hTL.posSemidef.dotProduct_mulVec_nonneg u)
        (by simpa using hTL.dotProduct_mulVec_pos hw)
  have hpos_P : 0 < u ⬝ᵥ (P *ᵥ u) + w ⬝ᵥ (P *ᵥ w) := by
    rcases huw_ne with hu | hw
    · exact add_pos_of_pos_of_nonneg (by simpa using hP.dotProduct_mulVec_pos hu)
        (by simpa using hP.posSemidef.dotProduct_mulVec_nonneg w)
    · exact add_pos_of_nonneg_of_pos (by simpa using hP.posSemidef.dotProduct_mulVec_nonneg u)
        (by simpa using hP.dotProduct_mulVec_pos hw)
  nlinarith

/-- For a Hurwitz-stable real matrix `A`, `(Complex.I * ω) • 1 - A.map (algebraMap ℝ ℂ)` is a
unit for every real frequency `ω : ℝ`. -/
theorem isUnit_complex_sub_of_hurwitz {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (ω : ℝ) :
    IsUnit ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  rw [← sub_eq_zero, ← Matrix.mulVec_sub] at hv
  by_contra hne
  have hv0 : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  have heig : (A.map (algebraMap ℝ ℂ)) *ᵥ (v₁ - v₂) = (Complex.I * ω) • (v₁ - v₂) := by
    have hv' : (Complex.I * ω) • (v₁ - v₂) - (A.map (algebraMap ℝ ℂ)) *ᵥ (v₁ - v₂) = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv
    exact (sub_eq_zero.mp hv').symm
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector A).mp hA
    (Complex.I * ω) (v₁ - v₂) hv0 heig
  simp at hre

/-- Complex frequency-domain transfer matrix `C * (iω I - A)⁻¹ * B` of a continuous-time LTI
system `(A, B, C)` at frequency `ω : ℝ`. -/
noncomputable def transferFunction {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (ω : ℝ) : Matrix p m ℂ :=
  (C.map (algebraMap ℝ ℂ)) *
    ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ))⁻¹ *
    (B.map (algebraMap ℝ ℂ))

lemma transferFunction_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (ω : ℝ) :
    transferFunction A B C ω =
      (C.map (algebraMap ℝ ℂ)) *
        ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ))⁻¹ *
        (B.map (algebraMap ℝ ℂ)) := rfl

private lemma posDef_quadForm_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ι → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w) := by
  let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  let f : EuclideanSpace ℝ ι → ℝ := fun w ↦ w.ofLp ⬝ᵥ (M *ᵥ w.ofLp)
  have hf_cont : Continuous f := by
    change Continuous fun w : EuclideanSpace ℝ ι ↦
      ∑ i : ι, w i * ∑ j : ι, M i j * w j
    fun_prop
  obtain ⟨w₀, hw₀S, hw₀min⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  have hw₀_ne : w₀.ofLp ≠ 0 := by
    intro h0
    have h1 : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀S
    have h2 : w₀ = 0 := PiLp.ext fun i ↦ congrFun h0 i
    simp [h2] at h1
  have hc : 0 < f w₀ := by simpa [f] using hM.dotProduct_mulVec_pos hw₀_ne
  refine ⟨f w₀, hc, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · let we : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm w
    have hwe_pos : 0 < ‖we‖ := norm_pos_iff.mpr (fun h0 ↦ hw (funext fun i ↦ congrArg (· i) h0))
    have hunit : (‖we‖⁻¹ • we) ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hwe_pos, inv_mul_cancel₀ hwe_pos.ne']
    have hle : f w₀ ≤ f (‖we‖⁻¹ • we) := hw₀min hunit
    have hscale : f (‖we‖⁻¹ • we) = (‖we‖ ^ 2)⁻¹ * (w ⬝ᵥ (M *ᵥ w)) := by
      have hsm : (‖we‖⁻¹ • we).ofLp = ‖we‖⁻¹ • w := rfl
      rw [show f (‖we‖⁻¹ • we) = (‖we‖⁻¹ • we).ofLp ⬝ᵥ (M *ᵥ (‖we‖⁻¹ • we).ofLp) from rfl,
        hsm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have hww : w ⬝ᵥ w = ‖we‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [we, dotProduct, sq]
    rw [hscale, ← hww] at hle
    have hww_pos : 0 < w ⬝ᵥ w := by rw [hww]; exact sq_pos_of_pos hwe_pos
    have hmul := mul_le_mul_of_nonneg_right hle hww_pos.le
    rwa [mul_right_comm, inv_mul_cancel₀ hww_pos.ne', one_mul] at hmul

private lemma brl_transfer_energy_bound {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hP : P.PosDef) (hLMI : (-brlMatrix A B C P γ).PosDef) :
    ∃ γ' : ℝ, 0 ≤ γ' ∧ γ' < γ ∧
      ∀ (ω : ℝ) (d : EuclideanSpace ℂ m),
        ‖(EuclideanSpace.equiv p ℂ).symm (transferFunction A B C ω *ᵥ d)‖ ≤ γ' * ‖d‖ := by
  by_cases hm : Nonempty m
  · have hA : A.IsHurwitzStable := brl_hurwitzStable hP hLMI
    have hne : Nonempty ((n ⊕ m) ⊕ p) := ⟨Sum.inl (Sum.inr (Classical.arbitrary m))⟩
    obtain ⟨c, hc, hquad⟩ := posDef_quadForm_lower_bound hLMI
    let γ' : ℝ := Real.sqrt (max 0 (γ ^ 2 - c))
    have hγ'_nonneg : 0 ≤ γ' := Real.sqrt_nonneg _
    have hγ'_lt : γ' < γ := by
      rw [Real.sqrt_lt' hγ]
      exact max_lt (sq_pos_of_pos hγ) (sub_lt_self (γ ^ 2) hc)
    refine ⟨γ', hγ'_nonneg, hγ'_lt, fun ω d ↦ ?_⟩
    let Msub : Matrix n n ℂ := (Complex.I * ω) • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)
    have hUnit : IsUnit Msub := isUnit_complex_sub_of_hurwitz hA ω
    let _ : Invertible Msub := hUnit.invertible
    let x : n → ℂ := Msub⁻¹ *ᵥ ((B.map (algebraMap ℝ ℂ)) *ᵥ d.ofLp)
    have hx_eq : Msub *ᵥ x = (B.map (algebraMap ℝ ℂ)) *ᵥ d.ofLp := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv Msub ((Matrix.isUnit_iff_isUnit_det Msub).mp hUnit),
        Matrix.one_mulVec]
    have hT_eq : transferFunction A B C ω *ᵥ d.ofLp = (C.map (algebraMap ℝ ℂ)) *ᵥ x := by
      simp only [transferFunction, Msub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, x]
    let xr : n → ℝ := fun i ↦ (x i).re
    let xi : n → ℝ := fun i ↦ (x i).im
    let dr : m → ℝ := fun j ↦ (d j).re
    let di : m → ℝ := fun j ↦ (d j).im
    have hx_entry (i : n) :
        (Complex.I * ω) * x i - ∑ j : n, Complex.ofReal (A i j) * x j =
          ∑ k : m, Complex.ofReal (B i k) * d.ofLp k := by
      have hi := congrFun hx_eq i
      dsimp only [Msub] at hi
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hi
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap] using hi
    have hAxr : A *ᵥ xr + B *ᵥ dr = -ω • xi := by
      ext i
      have hi := congrArg Complex.re (hx_entry i)
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, zero_mul, sub_zero, zero_sub,
        one_mul] at hi
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, xr, xi, dr]
      have hre : (Complex.I * ω * x i).re = -(ω * (x i).im) := by
        simp [Complex.mul_re]
      have hi' : -(ω * (x i).im) - ∑ j : n, A i j * (x j).re =
          ∑ k : m, B i k * (d.ofLp k).re := by
        simpa [Complex.sub_re, Complex.re_sum, Complex.mul_re] using
          congrArg Complex.re (hx_entry i)
      linarith
    have hAxi : A *ᵥ xi + B *ᵥ di = ω • xr := by
      ext i
      have hi' : ω * (x i).re - ∑ j : n, A i j * (x j).im =
          ∑ k : m, B i k * (d.ofLp k).im := by
        simpa [Complex.sub_im, Complex.im_sum, Complex.mul_im] using
          congrArg Complex.im (hx_entry i)
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, xr, xi, di]
      linarith
    let wr : (n ⊕ m) ⊕ p → ℝ := Sum.elim (Sum.elim xr dr) (C *ᵥ xr)
    let wi : (n ⊕ m) ⊕ p → ℝ := Sum.elim (Sum.elim xi di) (C *ᵥ xi)
    have hPsymm : Pᵀ = P := hP.isHermitian
    have hqr := brlMatrix_quadForm A B C hPsymm γ xr dr
    have hqi := brlMatrix_quadForm A B C hPsymm γ xi di
    dsimp only at hqr hqi
    rw [hAxr] at hqr
    rw [hAxi] at hqi
    have hcancel : xr ⬝ᵥ (P *ᵥ (-ω • xi)) + xi ⬝ᵥ (P *ᵥ (ω • xr)) = 0 := by
      rw [show (-ω • xi : n → ℝ) = (-ω) • xi from rfl, Matrix.mulVec_smul,
        Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        mulVec_dotProduct_symm_real hPsymm xr xi]
      ring
    have hlow_r := hquad wr
    have hlow_i := hquad wi
    have hd_sq : dr ⬝ᵥ dr + di ⬝ᵥ di = ‖d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, dr, di]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hwr_ge : dr ⬝ᵥ dr ≤ wr ⬝ᵥ wr := by
      dsimp only [wr]
      rw [dotProduct_sum_elim', dotProduct_sum_elim']
      linarith [dotProduct_self_nonneg xr, dotProduct_self_nonneg (C *ᵥ xr)]
    have hwi_ge : di ⬝ᵥ di ≤ wi ⬝ᵥ wi := by
      dsimp only [wi]
      rw [dotProduct_sum_elim', dotProduct_sum_elim']
      linarith [dotProduct_self_nonneg xi, dotProduct_self_nonneg (C *ᵥ xi)]
    have hz_sq : (C *ᵥ xr) ⬝ᵥ (C *ᵥ xr) + (C *ᵥ xi) ⬝ᵥ (C *ᵥ xi) =
        ‖(EuclideanSpace.equiv p ℂ).symm (transferFunction A B C ω *ᵥ d)‖ ^ 2 := by
      rw [hT_eq, EuclideanSpace.norm_sq_eq]
      have hre (k : p) : ((C.map (algebraMap ℝ ℂ)) *ᵥ x) k =
          Complex.ofReal ((C *ᵥ xr) k) + Complex.ofReal ((C *ᵥ xi) k) * Complex.I := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, xr, xi]
        apply Complex.ext
        · simp [Complex.re_sum]
        · simp [Complex.im_sum]
      have hof : ∀ k : p, ((EuclideanSpace.equiv p ℂ).symm ((C.map (algebraMap ℝ ℂ)) *ᵥ x)).ofLp k =
          ((C.map (algebraMap ℝ ℂ)) *ᵥ x) k := fun _ ↦ rfl
      simp only [dotProduct, hof]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, hre k, Complex.normSq_add_mul_I]
      ring
    have hbound_sq :
        ‖(EuclideanSpace.equiv p ℂ).symm (transferFunction A B C ω *ᵥ d)‖ ^ 2 ≤
          (γ ^ 2 - c) * ‖d‖ ^ 2 := by
      have h1 : c * (dr ⬝ᵥ dr + di ⬝ᵥ di) ≤ wr ⬝ᵥ ((-brlMatrix A B C P γ) *ᵥ wr) +
          wi ⬝ᵥ ((-brlMatrix A B C P γ) *ᵥ wi) := by
        nlinarith [hc, hwr_ge, hwi_ge, hlow_r, hlow_i]
      have h2 : wr ⬝ᵥ ((-brlMatrix A B C P γ) *ᵥ wr) +
          wi ⬝ᵥ ((-brlMatrix A B C P γ) *ᵥ wi) =
          γ ^ 2 * ‖d‖ ^ 2 -
            ‖(EuclideanSpace.equiv p ℂ).symm (transferFunction A B C ω *ᵥ d)‖ ^ 2 := by
        rw [hqr, hqi, ← hd_sq, ← hz_sq]
        have hsum0 : -2 * (xr ⬝ᵥ (P *ᵥ (-ω • xi))) + γ ^ 2 * (dr ⬝ᵥ dr) -
              (C *ᵥ xr) ⬝ᵥ (C *ᵥ xr) +
              (-2 * (xi ⬝ᵥ (P *ᵥ (ω • xr))) + γ ^ 2 * (di ⬝ᵥ di) -
              (C *ᵥ xi) ⬝ᵥ (C *ᵥ xi)) =
            -2 * (xr ⬝ᵥ (P *ᵥ (-ω • xi)) + xi ⬝ᵥ (P *ᵥ (ω • xr))) +
              γ ^ 2 * (dr ⬝ᵥ dr + di ⬝ᵥ di) -
              ((C *ᵥ xr) ⬝ᵥ (C *ᵥ xr) + (C *ᵥ xi) ⬝ᵥ (C *ᵥ xi)) := by ring
        rw [hsum0, hcancel]
        ring
      rw [hd_sq] at h1
      linarith
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ'_nonneg (norm_nonneg d))).mp ?_
    rw [mul_pow, Real.sq_sqrt (le_max_left 0 _)]
    exact hbound_sq.trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) (sq_nonneg ‖d‖))
  · refine ⟨0, le_rfl, hγ, fun ω d ↦ ?_⟩
    have hempty : IsEmpty m := not_nonempty_iff.mp hm
    have hd0 : d = 0 := Subsingleton.elim d 0
    simp [hd0]

/-- **Bounded Real Lemma (Part 2 — Pointwise frequency-domain norm bound)**:
If `γ > 0`, `P.PosDef`, and `(-brlMatrix A B C P γ).PosDef`, then for every real frequency
`ω : ℝ`, `Matrix.l2OpNorm (transferFunction A B C ω) < γ`. -/
theorem brl_l2OpNorm_transferFunction_lt {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hP : P.PosDef) (hLMI : (-brlMatrix A B C P γ).PosDef) (ω : ℝ) :
    Matrix.l2OpNorm (transferFunction A B C ω) < γ := by
  obtain ⟨γ', hγ'0, hγ'lt, hbound⟩ := brl_transfer_energy_bound hγ hP hLMI
  have hle : Matrix.l2OpNorm (transferFunction A B C ω) ≤ γ' := by
    rw [Matrix.l2OpNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ hγ'0 (hbound ω)
  exact lt_of_le_of_lt hle hγ'lt

open scoped Matrix.Norms.L2Operator in
/-- **Bounded Real Lemma (Part 3 — Continuous $H_\infty$ norm bound)**:
If `γ > 0`, `P.PosDef`, and `(-brlMatrix A B C P γ).PosDef`, then the continuous $H_\infty$ norm
`RobustControl.hInftyNorm` of the transfer matrix `transferFunction A B C` is strictly less than
`γ`. -/
theorem brl_hInftyNorm_lt {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hP : P.PosDef) (hLMI : (-brlMatrix A B C P γ).PosDef) :
    RobustControl.hInftyNorm (transferFunction A B C) < γ := by
  obtain ⟨γ', hγ'0, hγ'lt, hbound⟩ := brl_transfer_energy_bound hγ hP hLMI
  rw [RobustControl.hInftyNorm_def]
  have hle : sSup (Set.range fun ω : ℝ ↦ ‖transferFunction A B C ω‖) ≤ γ' := by
    refine Real.sSup_le ?_ hγ'0
    rintro _ ⟨ω, rfl⟩
    change Matrix.l2OpNorm (transferFunction A B C ω) ≤ γ'
    rw [Matrix.l2OpNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ hγ'0 (hbound ω)
  exact lt_of_le_of_lt hle hγ'lt

/-- **Bounded Real Lemma (Part 4 — Time-domain $L^2$ energy dissipation)**:
For any continuous trajectory `(x, d)` solving `x'(t) = A *ᵥ x(t) + B *ᵥ d(t)` with `x 0 = 0`
and performance output `z t = C *ᵥ x t`,
`∫ t in 0..T, (z t ⬝ᵥ z t) ≤ γ ^ 2 * ∫ t in 0..T, (d t ⬝ᵥ d t)` for all `T ≥ 0`. -/
theorem brl_timeDomain_l2_gain_le {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    (hP : P.PosDef) (hLMI : (-brlMatrix A B C P γ).PosDef)
    {x : ℝ → n → ℝ} {d : ℝ → m → ℝ}
    (hx_cont : Continuous x) (hd_cont : Continuous d)
    (hx0 : x 0 = 0) (hode : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ d t) t)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) ≤
      γ ^ 2 * (∫ t in (0 : ℝ)..T, d t ⬝ᵥ d t) := by
  let V : ℝ → ℝ := fun t ↦ x t ⬝ᵥ (P *ᵥ x t)
  have hPsymm : Pᵀ = P := hP.isHermitian
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) t := by
    intro t
    have hhalf : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (x s ⬝ᵥ P *ᵥ x s))
        (x t ⬝ᵥ P *ᵥ (A *ᵥ x t + B *ᵥ d t)) t :=
      Matrix.hasDerivAt_half_dotProduct_mulVec hPsymm (hode t)
    have hmul : HasDerivAt (fun s ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (x s ⬝ᵥ P *ᵥ x s)))
        (2 * (x t ⬝ᵥ P *ᵥ (A *ᵥ x t + B *ᵥ d t))) t :=
      HasDerivAt.const_mul 2 hhalf
    have heq : (fun s ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (x s ⬝ᵥ P *ᵥ x s))) = V := by
      ext s; simp [V]
    rwa [heq] at hmul
  let w : ℝ → (n ⊕ m) ⊕ p → ℝ := fun t ↦ Sum.elim (Sum.elim (x t) (d t)) (C *ᵥ x t)
  let q : ℝ → ℝ := fun t ↦ w t ⬝ᵥ ((-brlMatrix A B C P γ) *ᵥ w t)
  have hq_eq : ∀ t : ℝ, q t = γ ^ 2 * (d t ⬝ᵥ d t) - (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) -
      2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t))) := by
    intro t
    have hq := brlMatrix_quadForm A B C hPsymm γ (x t) (d t)
    dsimp only at hq
    dsimp only [q, w]
    rw [hq]
    ring
  have hz_cont : Continuous (fun t ↦ (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) := by
    change Continuous fun t ↦ ∑ i : p, (∑ j : n, C i j * x t j) * (∑ j : n, C i j * x t j)
    fun_prop
  have hd2_cont : Continuous (fun t ↦ d t ⬝ᵥ d t) := by
    change Continuous fun t ↦ ∑ j : m, d t j * d t j
    fun_prop
  have hV'_cont : Continuous (fun t ↦ 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) := by
    change Continuous fun t ↦ 2 * ∑ i : n, x t i * ∑ j : n, P i j * ((∑ k : n, A j k * x t k) +
      ∑ k : m, B j k * d t k)
    fun_prop
  have hftc : (∫ t in (0 : ℝ)..T, 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) = V T - V 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hV_deriv t)
      (hV'_cont.intervalIntegrable 0 T)
  have hV0 : V 0 = 0 := by simp [V, hx0]
  have hVT : 0 ≤ V T := by simpa [V] using hP.posSemidef.dotProduct_mulVec_nonneg (x T)
  have hq_int_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, q t :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ by
      simpa [q] using hLMI.posSemidef.dotProduct_mulVec_nonneg (w t)
  have hint_eq : (∫ t in (0 : ℝ)..T, q t) =
      γ ^ 2 * (∫ t in (0 : ℝ)..T, d t ⬝ᵥ d t) -
        (∫ t in (0 : ℝ)..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) -
        (∫ t in (0 : ℝ)..T, 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) := by
    simp_rw [hq_eq]
    have hi1 : IntervalIntegrable
        (fun t ↦ γ ^ 2 * (d t ⬝ᵥ d t) - (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) volume 0 T :=
      ((hd2_cont.const_mul (γ ^ 2)).sub hz_cont).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable
        (fun t ↦ 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) volume 0 T :=
      hV'_cont.intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_sub ((hd2_cont.const_mul (γ ^ 2)).intervalIntegrable 0 T)
        (hz_cont.intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul]
  rw [hftc, hV0, sub_zero] at hint_eq
  linarith

/-- **Bounded Real Lemma (Part 4b — Strict time-domain $L^2$ gain for nonzero disturbances)**:
Under the hypotheses of `brl_timeDomain_l2_gain_le`, if `0 < T` and `d t₀ ≠ 0` for some
`t₀ ∈ Set.Icc 0 T`, then
`∫ t in 0..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) < γ ^ 2 * ∫ t in 0..T, (d t ⬝ᵥ d t)`. -/
theorem brl_timeDomain_l2_gain_lt {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ} {γ : ℝ}
    (hP : P.PosDef) (hLMI : (-brlMatrix A B C P γ).PosDef)
    {x : ℝ → n → ℝ} {d : ℝ → m → ℝ}
    (hx_cont : Continuous x) (hd_cont : Continuous d)
    (hx0 : x 0 = 0) (hode : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ d t) t)
    {T : ℝ} (hT : 0 < T) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (hd_ne : d t₀ ≠ 0) :
    (∫ t in (0 : ℝ)..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) <
      γ ^ 2 * (∫ t in (0 : ℝ)..T, d t ⬝ᵥ d t) := by
  let V : ℝ → ℝ := fun t ↦ x t ⬝ᵥ (P *ᵥ x t)
  have hPsymm : Pᵀ = P := hP.isHermitian
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) t := by
    intro t
    have hhalf : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (x s ⬝ᵥ P *ᵥ x s))
        (x t ⬝ᵥ P *ᵥ (A *ᵥ x t + B *ᵥ d t)) t :=
      Matrix.hasDerivAt_half_dotProduct_mulVec hPsymm (hode t)
    have hmul : HasDerivAt (fun s ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (x s ⬝ᵥ P *ᵥ x s)))
        (2 * (x t ⬝ᵥ P *ᵥ (A *ᵥ x t + B *ᵥ d t))) t :=
      HasDerivAt.const_mul 2 hhalf
    have heq : (fun s ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (x s ⬝ᵥ P *ᵥ x s))) = V := by
      ext s; simp [V]
    rwa [heq] at hmul
  let w : ℝ → (n ⊕ m) ⊕ p → ℝ := fun t ↦ Sum.elim (Sum.elim (x t) (d t)) (C *ᵥ x t)
  let q : ℝ → ℝ := fun t ↦ w t ⬝ᵥ ((-brlMatrix A B C P γ) *ᵥ w t)
  have hq_eq : ∀ t : ℝ, q t = γ ^ 2 * (d t ⬝ᵥ d t) - (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) -
      2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t))) := by
    intro t
    have hq := brlMatrix_quadForm A B C hPsymm γ (x t) (d t)
    dsimp only at hq
    dsimp only [q, w]
    rw [hq]
    ring
  have hz_cont : Continuous (fun t ↦ (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) := by
    change Continuous fun t ↦ ∑ i : p, (∑ j : n, C i j * x t j) * (∑ j : n, C i j * x t j)
    fun_prop
  have hd2_cont : Continuous (fun t ↦ d t ⬝ᵥ d t) := by
    change Continuous fun t ↦ ∑ j : m, d t j * d t j
    fun_prop
  have hq_cont : Continuous q := by
    have hq_fun : q = fun t ↦ γ ^ 2 * (d t ⬝ᵥ d t) - (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) -
        2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t))) := funext hq_eq
    rw [hq_fun]
    change Continuous fun t ↦ γ ^ 2 * (d t ⬝ᵥ d t) - (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) -
      2 * ∑ i : n, x t i * ∑ j : n, P i j * ((∑ k : n, A j k * x t k) +
        ∑ k : m, B j k * d t k)
    fun_prop
  have hV'_cont : Continuous (fun t ↦ 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) := by
    change Continuous fun t ↦ 2 * ∑ i : n, x t i * ∑ j : n, P i j * ((∑ k : n, A j k * x t k) +
      ∑ k : m, B j k * d t k)
    fun_prop
  have hftc : (∫ t in (0 : ℝ)..T, 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) = V T - V 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hV_deriv t)
      (hV'_cont.intervalIntegrable 0 T)
  have hV0 : V 0 = 0 := by simp [V, hx0]
  have hVT : 0 ≤ V T := by simpa [V] using hP.posSemidef.dotProduct_mulVec_nonneg (x T)
  have hw0 : w t₀ ≠ 0 := by
    intro h0
    exact hd_ne (funext fun j ↦ congrFun h0 (Sum.inl (Sum.inr j)))
  have hq_pos_t₀ : 0 < q t₀ := by simpa [q] using hLMI.dotProduct_mulVec_pos hw0
  have hq_int_pos : 0 < ∫ t in (0 : ℝ)..T, q t := by
    have hnonneg : 0 ≤ᵐ[volume] q := Filter.Eventually.of_forall fun t ↦ by
      simpa [q] using hLMI.posSemidef.dotProduct_mulVec_nonneg (w t)
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae hnonneg
      (hq_cont.intervalIntegrable 0 T)]
    refine ⟨hT, ?_⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hq_cont.continuousAt (q t₀) hq_pos_t₀
    let a : ℝ := max 0 (t₀ - δ / 2)
    let b : ℝ := min T (t₀ + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      refine ⟨⟨hT, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
    have hsub : Set.Ioo a b ⊆ Function.support q ∩ Set.Ioc 0 T := by
      intro t ht
      have ht_a : a < t := ht.1
      have ht_b : t < b := ht.2
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have ha2 : t₀ - δ / 2 ≤ a := le_max_right _ _
        have hb2 : b ≤ t₀ + δ / 2 := min_le_right _ _
        constructor <;> linarith
      have hqt : 0 < q t := by
        have h1 := hδ hdist
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      refine ⟨Function.mem_support.mpr hqt.ne', ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_lt (le_max_left _ _) ht_a
      · exact le_trans ht_b.le (min_le_left _ _)
    exact lt_of_lt_of_le ((Measure.measure_Ioo_pos volume).mpr hab) (measure_mono hsub)
  have hint_eq : (∫ t in (0 : ℝ)..T, q t) =
      γ ^ 2 * (∫ t in (0 : ℝ)..T, d t ⬝ᵥ d t) -
        (∫ t in (0 : ℝ)..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) -
        (∫ t in (0 : ℝ)..T, 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) := by
    simp_rw [hq_eq]
    have hi1 : IntervalIntegrable
        (fun t ↦ γ ^ 2 * (d t ⬝ᵥ d t) - (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) volume 0 T :=
      ((hd2_cont.const_mul (γ ^ 2)).sub hz_cont).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable
        (fun t ↦ 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ d t)))) volume 0 T :=
      hV'_cont.intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_sub ((hd2_cont.const_mul (γ ^ 2)).intervalIntegrable 0 T)
        (hz_cont.intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul]
  rw [hftc, hV0, sub_zero] at hint_eq
  linarith

end Papers.arxiv_2107_13216
