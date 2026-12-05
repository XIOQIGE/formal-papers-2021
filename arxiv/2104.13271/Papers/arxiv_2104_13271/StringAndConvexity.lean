module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Walker, Katherine Newhall,
   "Numerical computation of effective thermal equilibrium in Stochastically Switching Langevin
   Systems", arXiv:2104.13271 (v1), https://arxiv.org/abs/2104.13271, DOI:
   https://doi.org/10.1103/PhysRevE.105.064113. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13271.WKBHamiltonian
public import Mathlib.Analysis.Convex.Function

import PaperLib.LinearAlgebra.Matrix.MMatrix
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quasipotential Convexity, Action Path Integrals, and Climbing String Dynamics

Formalizes the convexity of the switching-diffusion Hamiltonian (`eqn:cond1`, `eqn:cond2`),
action/quasipotential integration along most-probable paths (`sec:hamilton_jacobi`), and the
climbing string discretization and update decomposition (`sec:map`, `sec:app_string`) from
`arXiv:2104.13271v1`.

## Main declarations

* `convexOn_switchingHamiltonian`: global convexity of `p ↦ H(x, p)` for every CTMC generator
  `S(x)`, proved unconditionally via Hadamard log-convexity of the Perron root of
  exponential-diagonal matrices `diag(exp(τ d)) + τ (S + α I)` and `diag(D(p) + A(x, p))`.
* `convex_sublevel_switchingHamiltonian`: convexity of `{p | H(x, p) ≤ 0}` defining the
  Hamilton-Jacobi feasible surface.
* `quasipotential_eq_pathIntegral`, `quasipotential_nonneg_along_mpp`: fundamental-theorem path
  integral `W(φ(b)) - W(φ(a)) = ∫ s in a..b, ∇W(φ(s)) · φ'(s)` and monotonicity along MPPs
  satisfying `∇_p H ∥ φ'(s)`.
* `climbingStringUpdate`, `climbingStringUpdate_orth`, `climbingStringUpdate_parallel`:
  decomposition of the climbing-string update direction (`sec:map`) into orthogonal gradient descent
  and inverted tangent climbing components.
* `centeredDiffTangent`, `collinear_centeredDiffTangent_iff`, `stringEqualArcLength`:
  centered finite-difference tangent vectors (`sec:app_string`), scale invariance dropping the
  `1/(2h)` factor, and constant-arclength image spacing (`sec:map`).

## Source correspondence

`main.tex` (`arXiv:2104.13271v1`):
* Section II.B (`\label{sec:hamilton_jacobi}`, `\ref{eqn:cond1}`, `\ref{eqn:cond2}`):
  `convexOn_switchingHamiltonian`, `convex_sublevel_switchingHamiltonian`,
  `quasipotential_eq_pathIntegral`, `quasipotential_nonneg_along_mpp`.
* Section II.D (`\label{sec:map}`, Eq. (15)): `climbingStringUpdate`,
  `climbingStringUpdate_orth`, `climbingStringUpdate_parallel`, `stringEqualArcLength`.
* Appendix C.2 (`\label{sec:app_string}`, Eqs. (31)-(32)): `centeredDiffTangent`,
  `collinear_centeredDiffTangent_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2104_13271

/-! ### 1. Convexity of `p ↦ H(x, p)` via Exponential-Diagonal Hadamard Hölder Bound -/

section HamiltonianConvexity

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hadamard_rpow_pow_le
    {A B : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    let C : Matrix ι ι ℝ := Matrix.of fun i j ↦ A i j ^ a * B i j ^ b
    ∀ k : ℕ, ∀ i j : ι,
      (C ^ k) i j ≤ (A ^ k) i j ^ a * (B ^ k) i j ^ b := by
  intro C k
  have hconj : Real.HolderConjugate a⁻¹ b⁻¹ :=
    ⟨by simpa [inv_inv] using hab, inv_pos.mpr ha, inv_pos.mpr hb⟩
  have hCnn : C.IsEntrywiseNonneg := fun r s ↦ by
    change 0 ≤ A r s ^ a * B r s ^ b
    exact mul_nonneg (Real.rpow_nonneg (hA r s) a) (Real.rpow_nonneg (hB r s) b)
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Real.zero_rpow ha.ne']
  | succ k ih =>
    intro i j
    have hpow_A : ∀ l : ι, 0 ≤ (A ^ k) l j := fun l ↦ (hA.pow k).apply l j
    have hpow_B : ∀ l : ι, 0 ≤ (B ^ k) l j := fun l ↦ (hB.pow k).apply l j
    have hf : ∀ l ∈ (Finset.univ : Finset ι), 0 ≤ A i l ^ a * (A ^ k) l j ^ a :=
      fun l _ ↦ mul_nonneg (Real.rpow_nonneg (hA i l) a) (Real.rpow_nonneg (hpow_A l) a)
    have hg : ∀ l ∈ (Finset.univ : Finset ι), 0 ≤ B i l ^ b * (B ^ k) l j ^ b :=
      fun l _ ↦ mul_nonneg (Real.rpow_nonneg (hB i l) b) (Real.rpow_nonneg (hpow_B l) b)
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj hf hg
    have hlhs : (C ^ (k + 1)) i j ≤
        ∑ l : ι, (A i l ^ a * (A ^ k) l j ^ a) * (B i l ^ b * (B ^ k) l j ^ b) := by
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hCil : C i l = A i l ^ a * B i l ^ b := rfl
      calc
        C i l * (C ^ k) l j
          ≤ C i l * ((A ^ k) l j ^ a * (B ^ k) l j ^ b) :=
              mul_le_mul_of_nonneg_left (ih l j) (hCnn.apply i l)
        _ = (A i l ^ a * (A ^ k) l j ^ a) * (B i l ^ b * (B ^ k) l j ^ b) := by
              rw [hCil]; ring
    have hsumA : (∑ l : ι, (A i l ^ a * (A ^ k) l j ^ a) ^ a⁻¹) ^ (1 / a⁻¹) =
        (A ^ (k + 1)) i j ^ a := by
      have hterm : ∀ l : ι, (A i l ^ a * (A ^ k) l j ^ a) ^ a⁻¹ = A i l * (A ^ k) l j := by
        intro l
        rw [Real.mul_rpow (Real.rpow_nonneg (hA i l) a) (Real.rpow_nonneg (hpow_A l) a),
          ← Real.rpow_mul (hA i l), ← Real.rpow_mul (hpow_A l), mul_inv_cancel₀ ha.ne',
          Real.rpow_one, Real.rpow_one]
      simp_rw [hterm, one_div, inv_inv, ← Matrix.mul_apply, ← pow_succ']
    have hsumB : (∑ l : ι, (B i l ^ b * (B ^ k) l j ^ b) ^ b⁻¹) ^ (1 / b⁻¹) =
        (B ^ (k + 1)) i j ^ b := by
      have hterm : ∀ l : ι, (B i l ^ b * (B ^ k) l j ^ b) ^ b⁻¹ = B i l * (B ^ k) l j := by
        intro l
        rw [Real.mul_rpow (Real.rpow_nonneg (hB i l) b) (Real.rpow_nonneg (hpow_B l) b),
          ← Real.rpow_mul (hB i l), ← Real.rpow_mul (hpow_B l), mul_inv_cancel₀ hb.ne',
          Real.rpow_one, Real.rpow_one]
      simp_rw [hterm, one_div, inv_inv, ← Matrix.mul_apply, ← pow_succ']
    rw [hsumA, hsumB] at hholder
    exact hlhs.trans hholder

omit [DecidableEq ι] in
private lemma perronRoot_hadamard_rpow_le
    {A B : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Matrix.perronRoot (Matrix.of fun i j ↦ A i j ^ a * B i j ^ b) ≤
      Matrix.perronRoot A ^ a * Matrix.perronRoot B ^ b := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let C : Matrix ι ι ℝ := Matrix.of fun i j ↦ A i j ^ a * B i j ^ b
  have hCnn : C.IsEntrywiseNonneg := fun r s ↦ by
    change 0 ≤ A r s ^ a * B r s ^ b
    exact mul_nonneg (Real.rpow_nonneg (hA r s) a) (Real.rpow_nonneg (hB r s) b)
  rw [Matrix.perronRoot_eq_gelfandRadius C, Matrix.perronRoot_eq_gelfandRadius A,
    Matrix.perronRoot_eq_gelfandRadius B]
  have hconj : Real.HolderConjugate a⁻¹ b⁻¹ :=
    ⟨by simpa [inv_inv] using hab, inv_pos.mpr ha, inv_pos.mpr hb⟩
  have hnorm_le : ∀ k : ℕ, ‖(C.map Complex.ofReal) ^ k‖ ≤
      ‖(A.map Complex.ofReal) ^ k‖ ^ a * ‖(B.map Complex.ofReal) ^ k‖ ^ b := by
    intro k
    have hmap_pow : ∀ M : Matrix ι ι ℝ,
        (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal := by
      intro M
      induction k with
      | zero => ext i j; by_cases hij : i = j <;> simp [hij]
      | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
    have hnorm_eq : ∀ M : Matrix ι ι ℝ,
        ‖(M.map Complex.ofReal) ^ k‖ =
          ((Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖((M ^ k).map Complex.ofReal) i j‖₊ : ℝ≥0) :
            ℝ) := by
      intro M
      rw [hmap_pow M, Matrix.linfty_opNorm_def]
    have hrow_norm : ∀ (M : Matrix ι ι ℝ) (hM : M.IsEntrywiseNonneg) (i : ι),
        (∑ j : ι, (M ^ k) i j) ≤ ‖(M.map Complex.ofReal) ^ k‖ := by
      intro M hM i
      rw [hnorm_eq M]
      have hsup : (∑ j : ι, ‖((M ^ k).map Complex.ofReal) i j‖₊) ≤
          Finset.univ.sup fun r : ι ↦ ∑ j : ι, ‖((M ^ k).map Complex.ofReal) r j‖₊ :=
        Finset.le_sup (f := fun r : ι ↦ ∑ j : ι, ‖((M ^ k).map Complex.ofReal) r j‖₊)
          (Finset.mem_univ i)
      rw [← NNReal.coe_le_coe, NNReal.coe_sum] at hsup
      refine le_trans (le_of_eq ?_) hsup
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
        Real.norm_of_nonneg ((hM.pow k).apply i j)]
    rw [hnorm_eq C]
    have hrhs_nn : 0 ≤ ‖(A.map Complex.ofReal) ^ k‖ ^ a * ‖(B.map Complex.ofReal) ^ k‖ ^ b :=
      by positivity
    let Rnn : ℝ≥0 := ⟨_, hrhs_nn⟩
    change ((Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖((C ^ k).map Complex.ofReal) i j‖₊ : ℝ≥0) :
      ℝ) ≤ (Rnn : ℝ)
    rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    have hCsum : (∑ j : ι, (‖((C ^ k).map Complex.ofReal) i j‖₊ : ℝ)) =
        ∑ j : ι, (C ^ k) i j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
        Real.norm_of_nonneg ((hCnn.pow k).apply i j)]
    rw [hCsum]
    have hpow := hadamard_rpow_pow_le hA hB ha hb hab k i
    have hC_le : ∑ j : ι, (C ^ k) i j ≤
        ∑ j : ι, ((A ^ k) i j ^ a) * ((B ^ k) i j ^ b) :=
      Finset.sum_le_sum fun j _ ↦ hpow j
    have hf : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (A ^ k) i j ^ a :=
      fun j _ ↦ Real.rpow_nonneg ((hA.pow k).apply i j) a
    have hg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (B ^ k) i j ^ b :=
      fun j _ ↦ Real.rpow_nonneg ((hB.pow k).apply i j) b
    have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj hf hg
    have hAterm : (∑ j : ι, ((A ^ k) i j ^ a) ^ a⁻¹) ^ (1 / a⁻¹) =
        (∑ j : ι, (A ^ k) i j) ^ a := by
      have ht : ∀ j : ι, ((A ^ k) i j ^ a) ^ a⁻¹ = (A ^ k) i j := fun j ↦ by
        rw [← Real.rpow_mul ((hA.pow k).apply i j), mul_inv_cancel₀ ha.ne', Real.rpow_one]
      simp_rw [ht, one_div, inv_inv]
    have hBterm : (∑ j : ι, ((B ^ k) i j ^ b) ^ b⁻¹) ^ (1 / b⁻¹) =
        (∑ j : ι, (B ^ k) i j) ^ b := by
      have ht : ∀ j : ι, ((B ^ k) i j ^ b) ^ b⁻¹ = (B ^ k) i j := fun j ↦ by
        rw [← Real.rpow_mul ((hB.pow k).apply i j), mul_inv_cancel₀ hb.ne', Real.rpow_one]
      simp_rw [ht, one_div, inv_inv]
    rw [hAterm, hBterm] at hhol
    refine (hC_le.trans hhol).trans ?_
    exact mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ (hA.pow k).apply i j)
        (hrow_norm A hA i) ha.le)
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ (hB.pow k).apply i j)
        (hrow_norm B hB i) hb.le)
      (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ (hB.pow k).apply i j) b)
      (Real.rpow_nonneg (norm_nonneg _) a)
  have hroot_le : ∀ k : ℕ, k ≠ 0 →
      ‖(C.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹ ≤
        (‖(A.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹) ^ a *
          (‖(B.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹) ^ b := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
    calc
      ‖(C.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹
        ≤ (‖(A.map Complex.ofReal) ^ k‖ ^ a * ‖(B.map Complex.ofReal) ^ k‖ ^ b) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow (norm_nonneg _) (hnorm_le k) hk_pos.le
      _ = (‖(A.map Complex.ofReal) ^ k‖ ^ a) ^ (k : ℝ)⁻¹ *
            (‖(B.map Complex.ofReal) ^ k‖ ^ b) ^ (k : ℝ)⁻¹ :=
            Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) a)
              (Real.rpow_nonneg (norm_nonneg _) b)
      _ = (‖(A.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹) ^ a *
            (‖(B.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹) ^ b := by
            rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
              mul_comm a (k : ℝ)⁻¹, mul_comm b (k : ℝ)⁻¹]
  have hlimC := tendsto_gelfandRadius (C.map Complex.ofReal)
  have hlimA := (tendsto_gelfandRadius (A.map Complex.ofReal)).rpow_const
    (p := a) (Or.inr ha.le)
  have hlimB := (tendsto_gelfandRadius (B.map Complex.ofReal)).rpow_const
    (p := b) (Or.inr hb.le)
  exact le_of_tendsto_of_tendsto' hlimC (hlimA.mul hlimB) fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact hroot_le k hk

private lemma exp_le_one_add_add_two_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  by_cases hnonneg : 0 ≤ u
  · have hdiv := Real.exp_bound_div_one_sub_of_interval hnonneg (by linarith [(abs_le.mp hu).2])
    have hden : 0 < 1 - u := by linarith [(abs_le.mp hu).2]
    have halg : 1 / (1 - u) ≤ 1 + u + 2 * u ^ 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg u, (abs_le.mp hu).2]
    exact hdiv.trans halg
  · push Not at hnonneg
    have hpos : 0 ≤ -u := by linarith
    have h1 : 1 - u + u ^ 2 / 2 ≤ Real.exp (-u) := by
      have ht := Real.sum_le_exp_of_nonneg hpos 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      norm_num at ht
      linarith
    have hden : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg u]
    have hinv_le : Real.exp u ≤ (1 - u + u ^ 2 / 2)⁻¹ := by
      have hexp_eq : Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [hexp_eq]
      exact inv_anti₀ hden h1
    have halg : (1 - u + u ^ 2 / 2)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hden]
      nlinarith [sq_nonneg u, (abs_le.mp hu).1]
    exact hinv_le.trans halg

private lemma spectralBound_smul_pos [Nonempty ι] {τ : ℝ} (hτ : 0 < τ) (M : Matrix ι ι ℝ) :
    Matrix.spectralBound (τ • M) = τ * Matrix.spectralBound M := by
  have hspec : spectrum ℂ ((τ • M).map Complex.ofReal) =
      (fun z : ℂ ↦ (τ : ℂ) * z) '' spectrum ℂ (M.map Complex.ofReal) := by
    ext μ
    simp only [Set.mem_image, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    have hmap : (τ • M).map Complex.ofReal = (τ : ℂ) • M.map Complex.ofReal := by
      ext i j; simp [Complex.ofReal_mul]
    constructor
    · rintro ⟨z, hzne, hz⟩
      refine ⟨(τ : ℂ)⁻¹ * μ, ⟨z, hzne, ?_⟩,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hτ.ne') μ⟩
      have h1 : ((τ : ℂ)⁻¹ * (τ : ℂ)) • (M.map Complex.ofReal *ᵥ z) =
          ((τ : ℂ)⁻¹ * μ) • z := by
        rw [mul_smul, ← Matrix.smul_mulVec, ← hmap, hz, smul_smul]
      simpa [Complex.ofReal_ne_zero.mpr hτ.ne'] using h1
    · rintro ⟨w, ⟨z, hzne, hz⟩, rfl⟩
      refine ⟨z, hzne, ?_⟩
      rw [hmap, Matrix.smul_mulVec, hz, smul_smul]
  obtain ⟨μ, hμ, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralBound M
  have hmem : (τ : ℂ) * μ ∈ spectrum ℂ ((τ • M).map Complex.ofReal) := by
    rw [hspec]; exact ⟨μ, hμ, rfl⟩
  have hle : τ * Matrix.spectralBound M ≤ Matrix.spectralBound (τ • M) := by
    have hre1 := Matrix.re_le_spectralBound hmem
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre] using hre1
  obtain ⟨ν, hν, hνre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralBound (τ • M)
  rw [hspec] at hν
  rcases hν with ⟨z, hz, rfl⟩
  have hge : Matrix.spectralBound (τ • M) ≤ τ * Matrix.spectralBound M := by
    rw [← hνre]
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
      mul_le_mul_of_nonneg_left (Matrix.re_le_spectralBound hz) hτ.le
  exact le_antisymm hge hle

private lemma tendsto_exp_diagonal_add_perronRoot_sub_one_div [Nonempty ι] (S : Matrix ι ι ℝ)
    (hS : S.IsEntrywiseNonneg) (d : ι → ℝ) :
    Tendsto
      (fun τ : ℝ ↦
        (Matrix.perronRoot (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S) - 1) / τ)
      (𝓝[>] 0) (𝓝 (Matrix.spectralBound (Matrix.diagonal d + S))) := by
  let M : Matrix ι ι ℝ := Matrix.diagonal d + S
  let bound : ℝ := Finset.univ.sup' Finset.univ_nonempty fun s : ι ↦ |d s| + 1
  have hbound : 0 < bound := by
    obtain ⟨s₀⟩ := ‹Nonempty ι›
    have hle : |d s₀| + 1 ≤ bound :=
      Finset.le_sup' (fun s : ι ↦ |d s| + 1) (Finset.mem_univ s₀)
    linarith [abs_nonneg (d s₀)]
  let R : ℝ := 2 * bound ^ 2
  have hM : M.IsMetzler := by
    rw [show M = S + Matrix.diagonal d from add_comm _ _]
    exact (Matrix.isMetzler_add_diagonal_iff S d).mpr hS.isMetzler
  obtain ⟨τ₁, hτ₁, hnn₁⟩ :=
    (Matrix.isMetzler_iff_exists_pos_forall_one_add_smul_nonneg M).mp hM
  let τ₀ : ℝ := min τ₁ (1 / (2 * bound))
  have hτ₀ : 0 < τ₀ := by positivity
  let f : ℝ → ℝ := fun τ ↦
    (Matrix.perronRoot (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S) - 1) / τ
  have hev_bounds : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      Matrix.spectralBound M ≤ f τ ∧ f τ ≤ Matrix.spectralBound M + τ * R := by
    filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
    have hτ1 : τ ∈ Set.Ioo (0 : ℝ) τ₁ := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτb : τ < 1 / (2 * bound) := lt_of_lt_of_le hτ.2 (min_le_right _ _)
    have hscale : Matrix.spectralBound (1 + τ • M) = 1 + τ * Matrix.spectralBound M := by
      rw [show 1 + τ • M = τ • M + (1 : ℝ) • (1 : Matrix ι ι ℝ) by rw [one_smul, add_comm],
        Matrix.spectralBound_add_smul_one, spectralBound_smul_pos hτ.1]
      ring
    have hpr1 : Matrix.perronRoot (1 + τ • M) = 1 + τ * Matrix.spectralBound M := by
      rw [← (Matrix.spectralBound_eq_perronRoot_of_nonneg (hnn₁ τ hτ1)).1, hscale]
    have hle_lo : ∀ i j : ι, (1 + τ • M) i j ≤
        (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S) i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [M, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul]
        linarith [Real.add_one_le_exp (τ * d i)]
      · simp [M, hij]
    have hlo : Matrix.spectralBound M ≤ f τ := by
      have hpr := Matrix.perronRoot_le_of_entrywise_le (hnn₁ τ hτ1) hle_lo
      rw [hpr1] at hpr
      change Matrix.spectralBound M ≤
        (Matrix.perronRoot (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S) - 1) / τ
      rw [le_div_iff₀ hτ.1]
      linarith
    have hAnn : (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S).IsEntrywiseNonneg :=
      fun i j ↦ (hnn₁ τ hτ1 i j).trans (hle_lo i j)
    have hle_hi : ∀ i j : ι,
        (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S) i j ≤
          (1 + τ • M + (τ ^ 2 * R) • (1 : Matrix ι ι ℝ)) i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [M, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
        have hdi_le : |d i| ≤ bound := by
          have h1 : |d i| + 1 ≤ bound :=
            Finset.le_sup' (fun s : ι ↦ |d s| + 1) (Finset.mem_univ i)
          linarith
        have htd_abs : |τ * d i| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hτ.1]
          have hlt : τ * bound < 1 / 2 := by
            have h1 : τ * (2 * bound) < 1 := (lt_div_iff₀ (by positivity)).mp hτb
            linarith
          nlinarith [hdi_le, hτ.1]
        have hexp := exp_le_one_add_add_two_sq htd_abs
        have hsq : (τ * d i) ^ 2 ≤ τ ^ 2 * bound ^ 2 := by
          have h1 : d i ^ 2 ≤ bound ^ 2 := by
            nlinarith [sq_abs (d i), abs_nonneg (d i), hdi_le, hbound]
          have : (τ * d i) ^ 2 = τ ^ 2 * d i ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg τ)
        have : 2 * (τ * d i) ^ 2 ≤ τ ^ 2 * R := by
          dsimp [R]; linarith
        linarith
      · simp [M, hij]
    have hhi : f τ ≤ Matrix.spectralBound M + τ * R := by
      have hpr := Matrix.perronRoot_le_of_entrywise_le hAnn hle_hi
      have hBnn : (1 + τ • M + (τ ^ 2 * R) • (1 : Matrix ι ι ℝ)).IsEntrywiseNonneg :=
        fun i j ↦ (hAnn i j).trans (hle_hi i j)
      have hsbB : Matrix.spectralBound (1 + τ • M + (τ ^ 2 * R) • (1 : Matrix ι ι ℝ)) =
          Matrix.perronRoot (1 + τ • M + (τ ^ 2 * R) • (1 : Matrix ι ι ℝ)) :=
        (Matrix.spectralBound_eq_perronRoot_of_nonneg hBnn).1
      have hshift : Matrix.spectralBound (1 + τ • M + (τ ^ 2 * R) • (1 : Matrix ι ι ℝ)) =
          1 + τ * Matrix.spectralBound M + τ ^ 2 * R := by
        rw [Matrix.spectralBound_add_smul_one, hscale]
      rw [← hsbB, hshift] at hpr
      change (Matrix.perronRoot (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S) - 1) / τ ≤
        Matrix.spectralBound M + τ * R
      rw [div_le_iff₀ hτ.1]
      linarith
    exact ⟨hlo, hhi⟩
  have hlim_hi : Tendsto (fun τ : ℝ ↦ Matrix.spectralBound M + τ * R)
      (𝓝[>] 0) (𝓝 (Matrix.spectralBound M)) := by
    have hcont : Continuous (fun τ : ℝ ↦ Matrix.spectralBound M + τ * R) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)

private lemma log_exp_diagonal_add_tendsto [Nonempty ι] (S : Matrix ι ι ℝ)
    (hS : S.IsEntrywiseNonneg) (d : ι → ℝ) :
    Tendsto
      (fun τ : ℝ ↦
        Real.log (Matrix.perronRoot (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S)) / τ)
      (𝓝[>] 0) (𝓝 (Matrix.spectralBound (Matrix.diagonal d + S))) := by
  let g : ℝ → ℝ := fun τ ↦
    Matrix.perronRoot (Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S)
  let L : ℝ := Matrix.spectralBound (Matrix.diagonal d + S)
  have hg_diff : Tendsto (fun τ : ℝ ↦ (g τ - 1) / τ) (𝓝[>] 0) (𝓝 L) :=
    tendsto_exp_diagonal_add_perronRoot_sub_one_div S hS d
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun τ : ℝ ↦ τ * ((g τ - 1) / τ) + 1) (𝓝[>] 0) (𝓝 (0 * L + 1)) :=
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds |>.mul hg_diff).add
        tendsto_const_nhds
    simp only [zero_mul, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    field_simp [hτ.ne']
    ring
  have hg_pos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < g τ :=
    hg_lim.eventually (Ioi_mem_nhds zero_lt_one)
  have hlo : ∀ᶠ τ : ℝ in 𝓝[>] 0, ((g τ - 1) / τ) / g τ ≤ Real.log (g τ) / τ := by
    filter_upwards [self_mem_nhdsWithin, hg_pos] with τ (hτ : 0 < τ) hgτ
    have h1 := Real.one_sub_inv_le_log_of_pos hgτ
    have h2 : (g τ - 1) / g τ ≤ Real.log (g τ) := by
      have : (g τ - 1) / g τ = 1 - (g τ)⁻¹ := by field_simp [hgτ.ne']
      linarith
    have h3 := div_le_div_of_nonneg_right h2 hτ.le
    simpa [div_div, mul_comm (g τ) τ] using h3
  have hhi : ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.log (g τ) / τ ≤ (g τ - 1) / τ := by
    filter_upwards [self_mem_nhdsWithin, hg_pos] with τ (hτ : 0 < τ) hgτ
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hgτ) hτ.le
  have hlim_lo : Tendsto (fun τ : ℝ ↦ ((g τ - 1) / τ) / g τ) (𝓝[>] 0) (𝓝 (L / 1)) :=
    hg_diff.div hg_lim one_ne_zero
  rw [div_one] at hlim_lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hg_diff hlo hhi

private lemma hadamard_exp_diagonal_nonneg_le {u₁ u₂ s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Real.exp (a * u₁ + b * u₂) + s₁ ≤
      (Real.exp u₁ + s₁) ^ a * (Real.exp u₂ + s₁) ^ b := by
  have he1 : 0 ≤ Real.exp u₁ := (Real.exp_pos u₁).le
  have he2 : 0 ≤ Real.exp u₂ := (Real.exp_pos u₂).le
  have hconj : Real.HolderConjugate a⁻¹ b⁻¹ :=
    ⟨by simpa [inv_inv] using hab, inv_pos.mpr ha, inv_pos.mpr hb⟩
  let f : Fin 2 → ℝ := ![Real.exp u₁ ^ a, s₁ ^ a]
  let g : Fin 2 → ℝ := ![Real.exp u₂ ^ b, s₁ ^ b]
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ f k := fun k _ ↦ by
    fin_cases k <;> simp [f, Real.rpow_nonneg, Real.exp_nonneg, hs₁]
  have hg : ∀ k ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ g k := fun k _ ↦ by
    fin_cases k <;> simp [g, Real.rpow_nonneg, Real.exp_nonneg, hs₁]
  have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj hf hg
  have hlhs : ∑ k : Fin 2, f k * g k = Real.exp (a * u₁ + b * u₂) + s₁ := by
    simp only [Fin.sum_univ_two, f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : Real.exp u₁ ^ a * Real.exp u₂ ^ b = Real.exp (a * u₁ + b * u₂) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1; ring
    have h2 : s₁ ^ a * s₁ ^ b = s₁ := by
      rw [← Real.rpow_add_of_nonneg hs₁ ha.le hb.le, hab, Real.rpow_one]
    rw [h1, h2]
  have hA : (∑ k : Fin 2, f k ^ a⁻¹) ^ (1 / a⁻¹) = (Real.exp u₁ + s₁) ^ a := by
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Real.rpow_mul he1, ← Real.rpow_mul hs₁, mul_inv_cancel₀ ha.ne', Real.rpow_one,
      one_div, inv_inv]
  have hB : (∑ k : Fin 2, g k ^ b⁻¹) ^ (1 / b⁻¹) = (Real.exp u₂ + s₁) ^ b := by
    simp only [Fin.sum_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Real.rpow_mul he2, ← Real.rpow_mul hs₁, mul_inv_cancel₀ hb.ne', Real.rpow_one,
      one_div, inv_inv]
  rw [hlhs, hA, hB] at hhol
  exact hhol

private lemma spectralBound_convex_on_diagonal_nonneg [Nonempty ι] (S : Matrix ι ι ℝ)
    (hS : S.IsEntrywiseNonneg) (d₁ d₂ : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    Matrix.spectralBound (Matrix.diagonal (fun s ↦ a * d₁ s + b * d₂ s) + S) ≤
      a * Matrix.spectralBound (Matrix.diagonal d₁ + S) +
        b * Matrix.spectralBound (Matrix.diagonal d₂ + S) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  let d : ι → ℝ := fun s ↦ a * d₁ s + b * d₂ s
  let A : ℝ → Matrix ι ι ℝ := fun τ ↦ Matrix.diagonal (fun s ↦ Real.exp (τ * d₁ s)) + τ • S
  let B : ℝ → Matrix ι ι ℝ := fun τ ↦ Matrix.diagonal (fun s ↦ Real.exp (τ * d₂ s)) + τ • S
  let C : ℝ → Matrix ι ι ℝ := fun τ ↦ Matrix.diagonal (fun s ↦ Real.exp (τ * d s)) + τ • S
  have hlimA := log_exp_diagonal_add_tendsto S hS d₁
  have hlimB := log_exp_diagonal_add_tendsto S hS d₂
  have hlimC := log_exp_diagonal_add_tendsto S hS d
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      Real.log (Matrix.perronRoot (C τ)) / τ ≤
        a * (Real.log (Matrix.perronRoot (A τ)) / τ) +
          b * (Real.log (Matrix.perronRoot (B τ)) / τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hAnn : (A τ).IsEntrywiseNonneg :=
      (Matrix.IsEntrywiseNonneg.diagonal fun _ ↦ (Real.exp_pos _).le).add (hS.smul hτ.le)
    have hBnn : (B τ).IsEntrywiseNonneg :=
      (Matrix.IsEntrywiseNonneg.diagonal fun _ ↦ (Real.exp_pos _).le).add (hS.smul hτ.le)
    have hCnn : (C τ).IsEntrywiseNonneg :=
      (Matrix.IsEntrywiseNonneg.diagonal fun _ ↦ (Real.exp_pos _).le).add (hS.smul hτ.le)
    let Hτ : Matrix ι ι ℝ := Matrix.of fun i j ↦ (A τ) i j ^ a * (B τ) i j ^ b
    have hle_H : ∀ i j : ι, (C τ) i j ≤ Hτ i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [C, Hτ, A, B, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
          Matrix.smul_apply, smul_eq_mul]
        have hSii : 0 ≤ τ * S i i := mul_nonneg hτ.le (hS.apply i i)
        have hd_eq : τ * d i = a * (τ * d₁ i) + b * (τ * d₂ i) := by dsimp [d]; ring
        rw [hd_eq]
        exact hadamard_exp_diagonal_nonneg_le hSii ha_pos hb_pos hab
      · simp only [C, Hτ, A, B, Matrix.of_apply, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul]
        have hSnn : 0 ≤ τ * S i j := mul_nonneg hτ.le (hS.apply i j)
        rw [← Real.rpow_add_of_nonneg hSnn ha_pos.le hb_pos.le, hab, Real.rpow_one]
    have hpr_le : Matrix.perronRoot (C τ) ≤
        Matrix.perronRoot (A τ) ^ a * Matrix.perronRoot (B τ) ^ b :=
      (Matrix.perronRoot_le_of_entrywise_le hCnn hle_H).trans
        (perronRoot_hadamard_rpow_le hAnn hBnn ha_pos hb_pos hab)
    have hperron_pos : ∀ (e : ι → ℝ),
        0 < Matrix.perronRoot (Matrix.diagonal (fun s ↦ Real.exp (τ * e s)) + τ • S) := by
      intro e
      let m_e : ℝ := Finset.univ.inf' Finset.univ_nonempty fun s : ι ↦ Real.exp (τ * e s)
      have hm_e : 0 < m_e :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ Real.exp_pos _
      have hM_nn : (Matrix.diagonal (fun s ↦ Real.exp (τ * e s)) + τ • S).IsEntrywiseNonneg :=
        (Matrix.IsEntrywiseNonneg.diagonal fun _ ↦ (Real.exp_pos _).le).add (hS.smul hτ.le)
      have hrow : ∀ i : ι,
          m_e ≤ ∑ j : ι, (Matrix.diagonal (fun s ↦ Real.exp (τ * e s)) + τ • S) i j := by
        intro i
        have h1 : m_e ≤ Real.exp (τ * e i) := Finset.inf'_le _ (Finset.mem_univ i)
        have h2 : Real.exp (τ * e i) ≤
            (Matrix.diagonal (fun s ↦ Real.exp (τ * e s)) + τ • S) i i := by
          simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
          linarith [mul_nonneg hτ.le (hS.apply i i)]
        have h3 : (Matrix.diagonal (fun s ↦ Real.exp (τ * e s)) + τ • S) i i ≤
            ∑ j : ι, (Matrix.diagonal (fun s ↦ Real.exp (τ * e s)) + τ • S) i j :=
          Finset.single_le_sum (fun j _ ↦ hM_nn.apply i j) (Finset.mem_univ i)
        exact h1.trans (h2.trans h3)
      exact hm_e.trans_le (Matrix.le_perronRoot_of_le_rowSum hM_nn.apply hm_e.le hrow)
    have hA_pos : 0 < Matrix.perronRoot (A τ) := hperron_pos d₁
    have hB_pos : 0 < Matrix.perronRoot (B τ) := hperron_pos d₂
    have hC_pos : 0 < Matrix.perronRoot (C τ) := hperron_pos d
    have hlog := Real.log_le_log hC_pos hpr_le
    rw [Real.log_mul (Real.rpow_pos_of_pos hA_pos a).ne' (Real.rpow_pos_of_pos hB_pos b).ne',
      Real.log_rpow hA_pos, Real.log_rpow hB_pos] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hτ.le
    simpa [add_div, mul_div_assoc] using hdiv
  exact le_of_tendsto_of_tendsto hlimC
    ((tendsto_const_nhds.mul hlimA).add (tendsto_const_nhds.mul hlimB)) hev

private lemma spectralBound_convex_on_diagonal [Nonempty ι] (S : Matrix ι ι ℝ)
    (hS : S.IsMetzler) (d₁ d₂ : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Matrix.spectralBound (Matrix.diagonal (fun s ↦ a * d₁ s + b * d₂ s) + S) ≤
      a * Matrix.spectralBound (Matrix.diagonal d₁ + S) +
        b * Matrix.spectralBound (Matrix.diagonal d₂ + S) := by
  obtain ⟨α, hα, hBnn⟩ := (Matrix.isMetzler_iff_exists_add_smul_one_nonneg S).mp hS
  let B : Matrix ι ι ℝ := S + α • (1 : Matrix ι ι ℝ)
  have hconv := spectralBound_convex_on_diagonal_nonneg B hBnn d₁ d₂ ha hb hab
  have hshift : ∀ e : ι → ℝ,
      Matrix.spectralBound (Matrix.diagonal e + B) =
        Matrix.spectralBound (Matrix.diagonal e + S) + α := by
    intro e
    have heq : Matrix.diagonal e + B = (Matrix.diagonal e + S) + α • (1 : Matrix ι ι ℝ) := by
      dsimp [B]; abel
    rw [heq, Matrix.spectralBound_add_smul_one]
  rw [hshift, hshift d₁, hshift d₂] at hconv
  have hα_comb : a * α + b * α = α := by linear_combination α * hab
  linarith

private lemma spectralBound_mono_diagonal [Nonempty ι] (S : Matrix ι ι ℝ) (hS : S.IsMetzler)
    {d₁ d₂ : ι → ℝ} (hd : ∀ s, d₁ s ≤ d₂ s) :
    Matrix.spectralBound (Matrix.diagonal d₁ + S) ≤
      Matrix.spectralBound (Matrix.diagonal d₂ + S) := by
  let M₁ := Matrix.diagonal d₁ + S
  let M₂ := Matrix.diagonal d₂ + S
  have hM₁ : M₁.IsMetzler := by
    rw [show M₁ = S + Matrix.diagonal d₁ from add_comm _ _]
    exact (Matrix.isMetzler_add_diagonal_iff S d₁).mpr hS
  have hM₂ : M₂.IsMetzler := by
    rw [show M₂ = S + Matrix.diagonal d₂ from add_comm _ _]
    exact (Matrix.isMetzler_add_diagonal_iff S d₂).mpr hS
  obtain ⟨α, hα, hBnn⟩ := (Matrix.isMetzler_iff_exists_add_smul_one_nonneg M₁).mp hM₁
  let B₁ := M₁ + α • (1 : Matrix ι ι ℝ)
  let B₂ := M₂ + α • (1 : Matrix ι ι ℝ)
  have hB_le : ∀ i j : ι, B₁ i j ≤ B₂ i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [B₁, B₂, M₁, M₂, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [hd i]
    · simp [B₁, B₂, M₁, M₂, hij]
  have hB₂nn : B₂.IsEntrywiseNonneg := fun i j ↦ (hBnn i j).trans (hB_le i j)
  have hpr := Matrix.perronRoot_le_of_entrywise_le hBnn hB_le
  rw [← (Matrix.spectralBound_eq_perronRoot_of_nonneg hBnn).1,
    ← (Matrix.spectralBound_eq_perronRoot_of_nonneg hB₂nn).1] at hpr
  rw [Matrix.spectralBound_add_smul_one, Matrix.spectralBound_add_smul_one] at hpr
  linarith

/-- **Convexity of the Switching-Diffusion Hamiltonian** (Section II.B & Appendix C.1):
For every CTMC rate matrix `S(x)` whose transpose is a Markov generator, the Hamiltonian
`p ↦ H(x, p)` is convex on all of `ℝ^m`. -/
theorem convexOn_switchingHamiltonian [Nonempty ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    {x : Fin m → ℝ} (hS : (S x).transpose.IsMarkovGenerator) :
    ConvexOn ℝ Set.univ (fun p ↦ switchingHamiltonian v S x p) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  let d : (Fin m → ℝ) → ι → ℝ := fun r s ↦
    (∑ i : Fin m, r i ^ 2) + ∑ i : Fin m, v i s x * r i
  have hpencil_eq : ∀ r : Fin m → ℝ,
      pencilMatrix v S x r = Matrix.diagonal (d r) + S x := by
    intro r
    ext s k
    by_cases hsk : s = k
    · subst hsk; simp [pencilMatrix_apply, d]
    · simp [pencilMatrix_apply, hsk]
  have hd_conv : ∀ s : ι, d (a • p + b • q) s ≤ a * d p s + b * d q s := by
    intro s
    have hquad : ∀ i : Fin m, (a * p i + b * q i) ^ 2 ≤ a * p i ^ 2 + b * q i ^ 2 := fun i ↦ by
      have hsq : 0 ≤ a * b * (p i - q i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hid : a * p i ^ 2 + b * q i ^ 2 - (a * p i + b * q i) ^ 2 =
          a * b * (p i - q i) ^ 2 + (1 - (a + b)) * (a * p i ^ 2 + b * q i ^ 2) := by ring
      rw [hab, sub_self, zero_mul, add_zero] at hid
      linarith
    have hsum_sq : (∑ i : Fin m, (a * p i + b * q i) ^ 2) ≤
        a * (∑ i : Fin m, p i ^ 2) + b * (∑ i : Fin m, q i ^ 2) := by
      calc
        ∑ i : Fin m, (a * p i + b * q i) ^ 2
          ≤ ∑ i : Fin m, (a * p i ^ 2 + b * q i ^ 2) := Finset.sum_le_sum fun i _ ↦ hquad i
        _ = a * (∑ i : Fin m, p i ^ 2) + b * (∑ i : Fin m, q i ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hlin : (∑ i : Fin m, v i s x * (a * p i + b * q i)) =
        a * (∑ i : Fin m, v i s x * p i) + b * (∑ i : Fin m, v i s x * q i) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
        (Finset.sum_congr rfl fun i _ ↦ by ring)
    change (∑ i : Fin m, (a * p i + b * q i) ^ 2) +
        (∑ i : Fin m, v i s x * (a * p i + b * q i)) ≤
      a * ((∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i) +
        b * ((∑ i : Fin m, q i ^ 2) + ∑ i : Fin m, v i s x * q i)
    linarith
  have hSmetz : (S x).IsMetzler := Matrix.isMetzler_transpose_iff.mp hS.isMetzler
  simp only [switchingHamiltonian_def, hpencil_eq, smul_eq_mul]
  exact (spectralBound_mono_diagonal (S x) hSmetz hd_conv).trans
    (spectralBound_convex_on_diagonal (S x) hSmetz (d p) (d q) ha hb hab)

/-- Convexity of the sublevel set `{p : Fin m → ℝ | H(x, p) ≤ 0}` defining the Hamilton-Jacobi
feasible region (Section II.B, `eqn:cond1`, & Appendix C.1). -/
theorem convex_sublevel_switchingHamiltonian [Nonempty ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    {x : Fin m → ℝ} (hS : (S x).transpose.IsMarkovGenerator) :
    Convex ℝ {p : Fin m → ℝ | switchingHamiltonian v S x p ≤ 0} := by
  simpa using (convexOn_switchingHamiltonian v S hS).convex_le 0

end HamiltonianConvexity

/-! ### 2. Quasipotential Path Integral and Climbing String Method -/

section PathIntegralAndString

variable {m : ℕ}

/-- **Path Integral Along a Curve** (Section II.B & Section III):
Along any continuously differentiable path `φ : ℝ → Fin m → ℝ`, if `W` is Fréchet differentiable
along `φ([a, b])` with continuous directional derivative `(fderiv ℝ W (φ s)) (φ' s)`, then
`W(φ(b)) - W(φ(a)) = ∫ s in a..b, (fderiv ℝ W (φ s)) (φ' s)`. -/
theorem quasipotential_eq_pathIntegral {W : (Fin m → ℝ) → ℝ}
    {φ φ' : ℝ → Fin m → ℝ} {a b : ℝ}
    (hW : ∀ s ∈ Set.uIcc a b, DifferentiableAt ℝ W (φ s))
    (hφ : ∀ s ∈ Set.uIcc a b, HasDerivAt φ (φ' s) s)
    (hint : IntervalIntegrable (fun s ↦ fderiv ℝ W (φ s) (φ' s))
      MeasureTheory.volume a b) :
    ∫ s in a..b, fderiv ℝ W (φ s) (φ' s) = W (φ b) - W (φ a) := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ W (φ t))
    (fun s hs ↦ (hW s hs).hasFDerivAt.comp_hasDerivAt s (hφ s hs)) hint

/-- **Monotonicity Along a Most-Probable Path** (Section II.B & Eq. (27)):
If along `φ : [a, b] → ℝ^m` (`a ≤ b`) the quasipotential gradient `p(s) = ∇W(φ(s))` satisfies the
MPP collinearity relation `∇_p H = λ(s) φ'(s)` with `λ(s) ≥ 0` and convexity-induced nonnegativity
`p(s) · ∇_p H ≥ 0` (`H(φ(s), p(s)) = 0` with `H(φ(s), 0) = 0`), then `W(φ(a)) ≤ W(φ(b))`. -/
theorem quasipotential_nonneg_along_mpp {W : (Fin m → ℝ) → ℝ}
    {φ φ' p H_p : ℝ → Fin m → ℝ} {lam : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hW : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ W (φ s))
    (hφ : ∀ s ∈ Set.Icc a b, HasDerivAt φ (φ' s) s)
    (hgrad : ∀ s ∈ Set.Icc a b, ∀ v : Fin m → ℝ,
      fderiv ℝ W (φ s) v = ∑ i : Fin m, p s i * v i)
    (hcol : ∀ s ∈ Set.Icc a b, H_p s = lam s • φ' s)
    (hlam : ∀ s ∈ Set.Icc a b, 0 < lam s)
    (hconvex : ∀ s ∈ Set.Icc a b, 0 ≤ ∑ i : Fin m, p s i * H_p s i)
    (hint : IntervalIntegrable (fun s ↦ fderiv ℝ W (φ s) (φ' s))
      MeasureTheory.volume a b) :
    W (φ a) ≤ W (φ b) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hint_eq := quasipotential_eq_pathIntegral
    (fun s hs ↦ hW s (huIcc ▸ hs)) (fun s hs ↦ hφ s (huIcc ▸ hs)) hint
  have hnonneg : ∀ s ∈ Set.Icc a b, 0 ≤ fderiv ℝ W (φ s) (φ' s) := by
    intro s hs
    rw [hgrad s hs]
    have h1 : lam s * (∑ i : Fin m, p s i * φ' s i) = ∑ i : Fin m, p s i * H_p s i := by
      rw [hcol s hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact nonneg_of_mul_nonneg_right (h1.symm ▸ hconvex s hs) (hlam s hs)
  have hint_nonneg : 0 ≤ ∫ s in a..b, fderiv ℝ W (φ s) (φ' s) :=
    intervalIntegral.integral_nonneg hab hnonneg
  linarith

/-- Orthogonal projection of vector `u` onto the direction of nonzero vector `d`:
`proj_d(u) = ((u · d) / (d · d)) d` (Section II.D, Eq. (15)). -/
noncomputable def projOnto (d u : Fin m → ℝ) : Fin m → ℝ :=
  ((∑ i : Fin m, u i * d i) / (∑ i : Fin m, d i ^ 2)) • d

/-- Definitional expansion of `projOnto`. -/
theorem projOnto_def (d u : Fin m → ℝ) :
    projOnto d u = ((∑ i : Fin m, u i * d i) / (∑ i : Fin m, d i ^ 2)) • d :=
  rfl

/-- Component evaluation of `projOnto`. -/
@[simp]
theorem projOnto_apply (d u : Fin m → ℝ) (i : Fin m) :
    projOnto d u i = ((∑ j : Fin m, u j * d j) / (∑ j : Fin m, d j ^ 2)) * d i :=
  rfl

/-- Climbing-string update direction at the final endpoint (Section II.D, Eq. (15)):
`∇W_f - (1 + α) proj_{dφ_f}(∇W_f)`. -/
noncomputable def climbingStringUpdate (α : ℝ) (dφf gradWf : Fin m → ℝ) : Fin m → ℝ :=
  gradWf - (1 + α) • projOnto dφf gradWf

/-- Definitional expansion of `climbingStringUpdate`. -/
theorem climbingStringUpdate_def (α : ℝ) (dφf gradWf : Fin m → ℝ) :
    climbingStringUpdate α dφf gradWf = gradWf - (1 + α) • projOnto dφf gradWf :=
  rfl

/-- Component evaluation of `climbingStringUpdate`. -/
@[simp]
theorem climbingStringUpdate_apply (α : ℝ) (dφf gradWf : Fin m → ℝ) (i : Fin m) :
    climbingStringUpdate α dφf gradWf i = gradWf i - (1 + α) * projOnto dφf gradWf i :=
  rfl

/-- Orthogonal decomposition of the climbing-string update direction:
`∇W_f - (1 + α) proj_{dφ_f}(∇W_f) = (∇W_f - proj_{dφ_f}(∇W_f)) - α proj_{dφ_f}(∇W_f)`,
descending orthogonally to `dφ_f` while climbing with factor `-α` along `dφ_f` (Section II.D). -/
theorem climbingStringUpdate_decompose (α : ℝ) (dφf gradWf : Fin m → ℝ) :
    climbingStringUpdate α dφf gradWf =
      (gradWf - projOnto dφf gradWf) - α • projOnto dφf gradWf := by
  ext i
  simp only [climbingStringUpdate_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The orthogonal component `∇W_f - proj_{dφ_f}(∇W_f)` is perpendicular to `dφ_f` whenever
`∑ i, dφ_f i ^ 2 ≠ 0` (Section II.D). -/
theorem climbingStringUpdate_orth {dφf : Fin m → ℝ} (hd : ∑ i : Fin m, dφf i ^ 2 ≠ 0)
    (gradWf : Fin m → ℝ) :
    ∑ i : Fin m, (gradWf i - projOnto dφf gradWf i) * dφf i = 0 := by
  set c : ℝ := (∑ j : Fin m, gradWf j * dφf j) / (∑ j : Fin m, dφf j ^ 2)
  have hc : c * (∑ i : Fin m, dφf i ^ 2) = ∑ i : Fin m, gradWf i * dφf i :=
    div_mul_cancel₀ _ hd
  calc
    ∑ i : Fin m, (gradWf i - projOnto dφf gradWf i) * dφf i
      = ∑ i : Fin m, (gradWf i * dφf i - c * dφf i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [projOnto_apply, c]; ring
    _ = (∑ i : Fin m, gradWf i * dφf i) - c * (∑ i : Fin m, dφf i ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 0 := sub_eq_zero.mpr hc.symm

/-- Projection of `climbingStringUpdate α dφf gradWf` along `dφ_f` equals
`-α * (gradWf · dφf)` whenever `dφf ≠ 0`, confirming sign inversion along the string tangent for
`α > 0` (Section II.D, Eq. (15)). -/
theorem climbingStringUpdate_parallel (α : ℝ) {dφf : Fin m → ℝ}
    (hd : ∑ i : Fin m, dφf i ^ 2 ≠ 0) (gradWf : Fin m → ℝ) :
    ∑ i : Fin m, climbingStringUpdate α dφf gradWf i * dφf i =
      -α * ∑ i : Fin m, gradWf i * dφf i := by
  have horth : ∑ i : Fin m, (gradWf i - projOnto dφf gradWf i) * dφf i = 0 :=
    climbingStringUpdate_orth hd gradWf
  have hproj : ∑ i : Fin m, projOnto dφf gradWf i * dφf i =
      ∑ i : Fin m, gradWf i * dφf i := by
    have hsub := horth
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hsub
    linarith
  calc
    ∑ i : Fin m, climbingStringUpdate α dφf gradWf i * dφf i
      = ∑ i : Fin m, ((gradWf i - projOnto dφf gradWf i) * dφf i -
          α * (projOnto dφf gradWf i * dφf i)) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [climbingStringUpdate_apply]; ring
    _ = (∑ i : Fin m, (gradWf i - projOnto dφf gradWf i) * dφf i) -
          α * ∑ i : Fin m, projOnto dφf gradWf i * dφf i := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = -α * ∑ i : Fin m, gradWf i * dφf i := by rw [horth, hproj]; ring

/-- Centered finite-difference tangent approximation `(φ_{i+1} - φ_{i-1}) / (2h)` for discrete
string images (Appendix C.2, Eq. (31)). -/
noncomputable def centeredDiffTangent (h : ℝ) (φPrev φNext : Fin m → ℝ) : Fin m → ℝ :=
  (2 * h)⁻¹ • (φNext - φPrev)

/-- Definitional expansion of `centeredDiffTangent`. -/
theorem centeredDiffTangent_def (h : ℝ) (φPrev φNext : Fin m → ℝ) :
    centeredDiffTangent h φPrev φNext = (2 * h)⁻¹ • (φNext - φPrev) :=
  rfl

/-- **Scale Invariance of the Centered Finite-Difference Collinearity Condition**
(Appendix C.2, Eqs. (31)-(32)): for any nonzero grid spacing `h ≠ 0`, a nonzero vector `v` is
collinear with `(φ_{i+1} - φ_{i-1}) / (2h)` if and only if it is collinear with `φ_{i+1} - φ_{i-1}`,
justifying dropping the `1/(2h)` denominator. -/
theorem collinear_centeredDiffTangent_iff {h : ℝ} (hh : h ≠ 0) (v φPrev φNext : Fin m → ℝ) :
    (∃ c : ℝ, v = c • centeredDiffTangent h φPrev φNext) ↔
      (∃ c' : ℝ, v = c' • (φNext - φPrev)) := by
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c * (2 * h)⁻¹, by rw [centeredDiffTangent_def, smul_smul]⟩
  · rintro ⟨c', rfl⟩
    exact ⟨c' * (2 * h), by
      rw [centeredDiffTangent_def, smul_smul, mul_assoc, mul_inv_cancel₀ h2h, mul_one]⟩

/-- Equal-arclength discretization for a string of `N` images `φ : Fin N → Fin m → ℝ`:
consecutive squared step norms `‖φ_{k+1} - φ_k‖²` share a common constant (Section II.D). -/
def stringEqualArcLength {N : ℕ} (φ : Fin N → Fin m → ℝ) : Prop :=
  ∃ L : ℝ, ∀ k : ℕ, (hk : k + 1 < N) →
    ∑ i : Fin m, (φ ⟨k + 1, hk⟩ i - φ ⟨k, Nat.lt_of_succ_lt hk⟩ i) ^ 2 = L

/-- Definitional expansion of `stringEqualArcLength`. -/
theorem stringEqualArcLength_def {N : ℕ} (φ : Fin N → Fin m → ℝ) :
    stringEqualArcLength φ ↔ ∃ L : ℝ, ∀ k : ℕ, (hk : k + 1 < N) →
      ∑ i : Fin m, (φ ⟨k + 1, hk⟩ i - φ ⟨k, Nat.lt_of_succ_lt hk⟩ i) ^ 2 = L :=
  Iff.rfl

/-- Constant-speed discretization along a straight segment satisfies `stringEqualArcLength`. -/
theorem stringEqualArcLength_linearInterp (N : ℕ) (xₐ x_b : Fin m → ℝ) :
    stringEqualArcLength (fun k : Fin N ↦
      xₐ + ((k.1 : ℝ) / ((N : ℝ) - 1)) • (x_b - xₐ)) := by
  by_cases hN2 : N ≤ 1
  · refine ⟨0, fun k hk ↦ ?_⟩
    omega
  · push Not at hN2
    have hden : (N : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN2
      linarith
    refine ⟨((N : ℝ) - 1)⁻¹ ^ 2 * ∑ i : Fin m, (x_b i - xₐ i) ^ 2, fun k hk ↦ ?_⟩
    have hdiff : ∀ i : Fin m,
        ((xₐ i + ((k + 1 : ℕ) : ℝ) / ((N : ℝ) - 1) * (x_b i - xₐ i)) -
          (xₐ i + (k : ℝ) / ((N : ℝ) - 1) * (x_b i - xₐ i))) ^ 2 =
          ((N : ℝ) - 1)⁻¹ ^ 2 * (x_b i - xₐ i) ^ 2 := by
      intro i
      push_cast
      have hsub : ((k : ℝ) + 1) / ((N : ℝ) - 1) - (k : ℝ) / ((N : ℝ) - 1) = ((N : ℝ) - 1)⁻¹ := by
        field_simp [hden]; ring
      calc
        ((xₐ i + ((k : ℝ) + 1) / ((N : ℝ) - 1) * (x_b i - xₐ i)) -
            (xₐ i + (k : ℝ) / ((N : ℝ) - 1) * (x_b i - xₐ i))) ^ 2
          = ((((k : ℝ) + 1) / ((N : ℝ) - 1) - (k : ℝ) / ((N : ℝ) - 1)) * (x_b i - xₐ i)) ^ 2 := by
              ring
        _ = (((N : ℝ) - 1)⁻¹ * (x_b i - xₐ i)) ^ 2 := by rw [hsub]
        _ = ((N : ℝ) - 1)⁻¹ ^ 2 * (x_b i - xₐ i) ^ 2 := by ring
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hdiff, ← Finset.mul_sum]

end PathIntegralAndString

end Papers.arxiv_2104_13271
