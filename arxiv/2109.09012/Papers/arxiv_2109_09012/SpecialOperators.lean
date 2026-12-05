module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubariz Garayev, Hocine Guediri, Najla
   Altwaijry, "Reverse inequalities for the Berezin number of operators", arXiv:2109.09012,
   https://arxiv.org/abs/2109.09012. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormaloidOperator.Basic
public import PaperLib.Analysis.ReproducingKernel.Berezin
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz

import PaperLib.Analysis.NormaloidOperator.Hyponormal

/-!
# Berezin Number and Berezin Norm Inequalities for Normal and Hyponormal Operators

This module formalizes Section 3 of Mubariz Garayev, Hocine Guediri, and Najla Altwaijry,
*Reverse inequalities for the Berezin number of operators* (`arXiv:2109.09012v1`), covering
hyponormal operators via `ContinuousLinearMap.IsHyponormal` and `selfCommutator`, normal power
bounds (repaired Proposition 3.1), the concrete Hardy-space rank-one projection
`A = S (I - S S^*) S^*` (Example 3.1), self-commutator Berezin bounds for hyponormal operators,
the Bessel variance refinement (Theorem 3.1 and Corollary 3.1), and a concrete strict-inequality
witness on `TauCeti.HardySpace`.

## Main declarations

- `Papers.arxiv_2109_09012.selfCommutator`,
  `Papers.arxiv_2109_09012.isHyponormal_iff_isPositive_selfCommutator`,
  `Papers.arxiv_2109_09012.isPositive_selfCommutator_of_isStarNormal`,
  `Papers.arxiv_2109_09012.isHyponormal_and_not_isStarNormal_of_nonunitary_isometry`:
  self-commutator `[T^*, T] = T^* T - T T^*`, equivalence with `ContinuousLinearMap.IsHyponormal`,
  positivity for normal operators, and hyponormality without normality for nonunitary isometries.
- `Papers.arxiv_2109_09012.hardyShift`, `Papers.arxiv_2109_09012.isometry_hardyShift`,
  `Papers.arxiv_2109_09012.isHyponormal_hardyShift`,
  `Papers.arxiv_2109_09012.not_isStarNormal_hardyShift`: the unilateral shift on
  `TauCeti.HardySpace` as a nonunitary hyponormal non-normal isometry.
- `Papers.arxiv_2109_09012.norm_inner_pow_two_mul_normKerFun_le`,
  `Papers.arxiv_2109_09012.berezinNumber_pow_two_mul_le`,
  `Papers.arxiv_2109_09012.berezinNumber_sq_le_berezinNorm_sq`,
  `Papers.arxiv_2109_09012.norm_inner_pow_two_mul_add_one_normKerFun_le`,
  `Papers.arxiv_2109_09012.berezinNumber_pow_two_mul_add_one_le`,
  `Papers.arxiv_2109_09012.berezinNumber_pow_le_of_isStarNormal`: intermediate bounds
  (`equ(3.2)`–`equ(3.6)`) and repaired Proposition 3.1 (`pro(3.1)`, `equ(3.18)`).
- `Papers.arxiv_2109_09012.hardyExampleOp`,
  `Papers.arxiv_2109_09012.hardyExampleOp_isSymmetricProjection`,
  `Papers.arxiv_2109_09012.norm_hardyExampleOp_normKerFun`,
  `Papers.arxiv_2109_09012.berezinSymbol_hardyExampleOp`,
  `Papers.arxiv_2109_09012.berezinNumber_hardyExampleOp`,
  `Papers.arxiv_2109_09012.berezinNorm_hardyExampleOp_sq`: Example 3.1 (`exp(3.6)`,
  `equ(3.7)`–`equ(3.9)`), proving `ber(A) = ‖A‖_{ber}^2 = 1 / 4`.
- `Papers.arxiv_2109_09012.berezinSymbol_selfCommutator_eq`,
  `Papers.arxiv_2109_09012.berezinNorm_adjoint_le_of_isHyponormal`,
  `Papers.arxiv_2109_09012.berezinNumber_selfCommutator_le_of_isHyponormal`: hyponormal Berezin
  inequalities (`equ(3.10)`–`equ(3.11)`).
- `Papers.arxiv_2109_09012.norm_sub_berezinSymbol_smul_sq`,
  `Papers.arxiv_2109_09012.berezinNumber_le_sqrt_berezinNorm_sq_sub_sInf`,
  `Papers.arxiv_2109_09012.berezinNumber_lt_berezinNorm_of_sInf_sq_pos`,
  `Papers.arxiv_2109_09012.berezinNumber_lt_berezinNorm_of_sInf_pos`,
  `Papers.arxiv_2109_09012.hardySpace_strict_berezinNumber_lt_berezinNorm_witness`: Theorem 3.1
  (`thm(3.1)`, `equ(3.12)`–`equ(3.15)`), Corollary 3.1 (`cor(3.1)`), and an explicit Hardy-space
  operator with `0 < inf_{μ ∈ 𝔻} ‖(A - Ã(μ)) k̂_μ‖` and `ber(A) < ‖A‖_{ber}`.

## Source correspondence

From `main.tex` (Section 3, `arXiv:2109.09012v1`):
- Section 3 introductory definitions (lines 523–530): `selfCommutator`,
  `isHyponormal_iff_isPositive_selfCommutator`, `isPositive_selfCommutator_of_isStarNormal`,
  `isHyponormal_and_not_isStarNormal_of_nonunitary_isometry`, `hardyShift`,
  `isometry_hardyShift`, `isHyponormal_hardyShift`, `not_isStarNormal_hardyShift`.
- `\label{pro(3.1)}`, `\label{equ(3.1)}`–`\label{equ(3.6)}`, `\label{equ(3.18)}`:
  `norm_inner_pow_two_mul_normKerFun_le`, `berezinNumber_pow_two_mul_le`,
  `berezinNumber_sq_le_berezinNorm_sq`, `norm_inner_pow_two_mul_add_one_normKerFun_le`,
  `berezinNumber_pow_two_mul_add_one_le`, `berezinNumber_pow_le_of_isStarNormal`.
- `\label{exp(3.6)}`, `\label{equ(3.7)}`–`\label{equ(3.9)}`: `hardyExampleOp`,
  `hardyExampleOp_isSymmetricProjection`, `norm_hardyExampleOp_normKerFun`,
  `berezinSymbol_hardyExampleOp`, `berezinSymbol_hardyExampleOp_eq_norm_sq`,
  `berezinNumber_hardyExampleOp`, `berezinNorm_hardyExampleOp_sq`.
- Hyponormal Berezin inequalities:
  `berezinSymbol_selfCommutator_eq`, `berezinNorm_adjoint_le_of_isHyponormal`,
  `berezinNumber_selfCommutator_le_of_isHyponormal`.
- `\label{thm(3.1)}`, `\label{equ(3.12)}`–`\label{equ(3.15)}`: `norm_sub_berezinSymbol_smul_sq`,
  `berezinNumber_le_sqrt_berezinNorm_sq_sub_sInf`.
- `\label{cor(3.1)}`: `berezinNumber_lt_berezinNorm_of_sInf_sq_pos`,
  `berezinNumber_lt_berezinNorm_of_sInf_pos`,
  `hardySpace_strict_berezinNumber_lt_berezinNorm_witness`.

## Formalization Notes

In `main.tex` (`arXiv:2109.09012v1`), Proposition 3.1 (`equ(3.18)`)
omits the square on `‖N^{n/2}‖_{ber}` (even `n`) and `‖N^{(n-1)/2}‖_{ber}` (odd `n`), despite
the proof's intermediate bounds `equ(3.3)` and `equ(3.6)` containing the square; a machine-checked
counterexample (`N = 2 • 1`, `n = 2`) on `TauCeti.HardySpace` is given in
`Papers/arxiv_2109_09012/Errata.lean`.
-/

public section

noncomputable section

open ContinuousLinearMap Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2109_09012

open scoped TauCeti.HardySpace

section HyponormalBasics

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The self-commutator `[T^*, T] = T^* T - T T^*` of a bounded Hilbert space operator `T`. -/
def selfCommutator (T : H →L[𝕜] H) : H →L[𝕜] H :=
  T.adjoint ∘L T - T ∘L T.adjoint

/-- Definitional formula `selfCommutator T = T.adjoint ∘L T - T ∘L T.adjoint`. -/
theorem selfCommutator_def (T : H →L[𝕜] H) :
    selfCommutator T = T.adjoint ∘L T - T ∘L T.adjoint := by rfl

/-- An operator `T` is hyponormal (`ContinuousLinearMap.IsHyponormal T`) if and only if its
self-commutator `[T^*, T]` is positive (`(selfCommutator T).IsPositive`). -/
theorem isHyponormal_iff_isPositive_selfCommutator (T : H →L[𝕜] H) :
    T.IsHyponormal ↔ (selfCommutator T).IsPositive := by
  rw [ContinuousLinearMap.isHyponormal_iff, ContinuousLinearMap.le_def, selfCommutator_def]
  rfl

/-- Every normal operator (`IsStarNormal T`) has positive self-commutator and is hyponormal. -/
theorem isPositive_selfCommutator_of_isStarNormal {T : H →L[𝕜] H} [IsStarNormal T] :
    (selfCommutator T).IsPositive :=
  (isHyponormal_iff_isPositive_selfCommutator T).mp
    (IsStarNormal.isQuasinormal (inferInstance : IsStarNormal T)).isHyponormal

private lemma isHyponormal_of_isometry {T : H →L[𝕜] H} (hT : Isometry T) : T.IsHyponormal := by
  rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le]
  intro x
  have hnorm : ‖T.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, hT.norm_map_of_map_zero (map_zero T)]
  calc ‖T.adjoint x‖ ≤ ‖T.adjoint‖ * ‖x‖ := T.adjoint.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
    _ = ‖T x‖ := by rw [one_mul, hT.norm_map_of_map_zero (map_zero T)]

private lemma isometry_of_adjoint_comp_self {T : H →L[𝕜] H} (hT : T.adjoint ∘L T = 1) :
    Isometry T := by
  refine AddMonoidHomClass.isometry_of_norm T fun x ↦ ?_
  have hsq : ⟪T x, T x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
    rw [← adjoint_inner_left, ← comp_apply, hT, one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_pow] at hsq
  have hreal := RCLike.ofReal_injective hsq
  nlinarith [norm_nonneg (T x), norm_nonneg x]

/-- Every nonunitary isometry (`T^* T = 1` and `T T^* ≠ 1`) has positive self-commutator
(is hyponormal) and is not normal. -/
theorem isHyponormal_and_not_isStarNormal_of_nonunitary_isometry {T : H →L[𝕜] H}
    (hiso : T.adjoint ∘L T = 1) (hnonunit : T ∘L T.adjoint ≠ 1) :
    T.IsHyponormal ∧ (selfCommutator T).IsPositive ∧ ¬ IsStarNormal T := by
  have hhyp : T.IsHyponormal := isHyponormal_of_isometry (isometry_of_adjoint_comp_self hiso)
  refine ⟨hhyp, (isHyponormal_iff_isPositive_selfCommutator T).mp hhyp, fun hnorm ↦ ?_⟩
  apply hnonunit
  rw [← hiso]
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have h := congr($(star_comm_self' T) y)
  simpa [star_eq_adjoint, mul_apply_eq_comp] using h.symm

end HyponormalBasics

section NormalPowers

variable {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

private lemma norm_adjoint_pow_normKerFun_eq {N : H →L[𝕜] H} [IsStarNormal N] (k : ℕ) (x : X) :
    ‖(N ^ k).adjoint (RKHS.normKerFun H x)‖ = ‖(N ^ k) (RKHS.normKerFun H x)‖ := by
  have hNk : IsStarNormal (N ^ k) := inferInstance
  have hstar : IsStarNormal (N ^ k).adjoint := by
    rw [← star_eq_adjoint]
    infer_instance
  have hhyp := (ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le (N ^ k)).mp
    hNk.isQuasinormal.isHyponormal (RKHS.normKerFun H x)
  have hhyp' := (ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le (N ^ k).adjoint).mp
    hstar.isQuasinormal.isHyponormal (RKHS.normKerFun H x)
  rw [adjoint_adjoint] at hhyp'
  exact le_antisymm hhyp hhyp'

/-- Matrix-coefficient bound for even powers of a normal operator (`equ(3.2)`):
`‖⟪k̂_μ, N^{2k} k̂_λ⟫‖ ≤ ‖N^k‖_{ber}^2`. -/
theorem norm_inner_pow_two_mul_normKerFun_le {N : H →L[𝕜] H} [IsStarNormal N] (k : ℕ) (mu lam : X) :
    ‖⟪RKHS.normKerFun H mu, (N ^ (2 * k)) (RKHS.normKerFun H lam)⟫_𝕜‖ ≤
      RKHS.berezinNorm (N ^ k) ^ 2 := by
  have hpow : N ^ (2 * k) = (N ^ k) * (N ^ k) := by rw [two_mul, pow_add]
  rw [hpow, mul_apply_eq_comp, ← adjoint_inner_left]
  calc ‖⟪(N ^ k).adjoint (RKHS.normKerFun H mu), (N ^ k) (RKHS.normKerFun H lam)⟫_𝕜‖
      ≤ ‖(N ^ k).adjoint (RKHS.normKerFun H mu)‖ * ‖(N ^ k) (RKHS.normKerFun H lam)‖ :=
        norm_inner_le_norm _ _
    _ = ‖(N ^ k) (RKHS.normKerFun H mu)‖ * ‖(N ^ k) (RKHS.normKerFun H lam)‖ := by
        rw [norm_adjoint_pow_normKerFun_eq k mu]
    _ ≤ RKHS.berezinNorm (N ^ k) * RKHS.berezinNorm (N ^ k) :=
        mul_le_mul (RKHS.norm_apply_normKerFun_le_berezinNorm (N ^ k) mu)
          (RKHS.norm_apply_normKerFun_le_berezinNorm (N ^ k) lam)
          (norm_nonneg _) (RKHS.berezinNorm_nonneg _)
    _ = RKHS.berezinNorm (N ^ k) ^ 2 := (sq _).symm

/-- Even-power Berezin number bound for a normal operator (`equ(3.3)`):
`ber(N^{2k}) ≤ ‖N^k‖_{ber}^2`. -/
theorem berezinNumber_pow_two_mul_le {N : H →L[𝕜] H} [IsStarNormal N] (k : ℕ) :
    RKHS.berezinNumber (N ^ (2 * k)) ≤ RKHS.berezinNorm (N ^ k) ^ 2 := by
  rw [RKHS.berezinNumber_le_iff (sq_nonneg _)]
  intro lam
  rw [RKHS.berezinSymbol_def]
  exact norm_inner_pow_two_mul_normKerFun_le (N := N) k lam lam

/-- Quadratic Berezin bound for a normal operator (`equ(3.4)`):
`ber(N^2) ≤ ‖N‖_{ber}^2`. -/
theorem berezinNumber_sq_le_berezinNorm_sq {N : H →L[𝕜] H} [IsStarNormal N] :
    RKHS.berezinNumber (N ^ 2) ≤ RKHS.berezinNorm N ^ 2 := by
  simpa using berezinNumber_pow_two_mul_le (N := N) 1

/-- Matrix-coefficient bound for odd powers of a normal operator (`equ(3.5)`):
`‖⟪k̂_μ, N^{2k+1} k̂_λ⟫‖ ≤ ‖N‖ * ‖N^k‖_{ber}^2`. -/
theorem norm_inner_pow_two_mul_add_one_normKerFun_le {N : H →L[𝕜] H} [IsStarNormal N]
    (k : ℕ) (mu lam : X) :
    ‖⟪RKHS.normKerFun H mu, (N ^ (2 * k + 1)) (RKHS.normKerFun H lam)⟫_𝕜‖ ≤
      ‖N‖ * RKHS.berezinNorm (N ^ k) ^ 2 := by
  have hpow : N ^ (2 * k + 1) = (N ^ k) * ((N ^ k) * N) := by
    rw [pow_add, pow_one, two_mul, pow_add, mul_assoc]
  rw [hpow, mul_apply_eq_comp, mul_apply_eq_comp, ← adjoint_inner_left]
  have hstep1 : ‖(N ^ k) (N (RKHS.normKerFun H lam))‖ ≤
      ‖N‖ * ‖(N ^ k) (RKHS.normKerFun H lam)‖ := by
    have hcomm : (N ^ k) (N (RKHS.normKerFun H lam)) = N ((N ^ k) (RKHS.normKerFun H lam)) := by
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
    rw [hcomm]
    exact N.le_opNorm _
  calc ‖⟪(N ^ k).adjoint (RKHS.normKerFun H mu), (N ^ k) (N (RKHS.normKerFun H lam))⟫_𝕜‖
      ≤ ‖(N ^ k).adjoint (RKHS.normKerFun H mu)‖ * ‖(N ^ k) (N (RKHS.normKerFun H lam))‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖(N ^ k) (RKHS.normKerFun H mu)‖ * (‖N‖ * ‖(N ^ k) (RKHS.normKerFun H lam)‖) := by
        rw [norm_adjoint_pow_normKerFun_eq k mu]
        exact mul_le_mul_of_nonneg_left hstep1 (norm_nonneg _)
    _ = ‖N‖ * (‖(N ^ k) (RKHS.normKerFun H mu)‖ * ‖(N ^ k) (RKHS.normKerFun H lam)‖) := by ring
    _ ≤ ‖N‖ * (RKHS.berezinNorm (N ^ k) * RKHS.berezinNorm (N ^ k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (RKHS.norm_apply_normKerFun_le_berezinNorm (N ^ k) mu)
            (RKHS.norm_apply_normKerFun_le_berezinNorm (N ^ k) lam)
            (norm_nonneg _) (RKHS.berezinNorm_nonneg _))
          (opNorm_nonneg N)
    _ = ‖N‖ * RKHS.berezinNorm (N ^ k) ^ 2 := by rw [sq]

/-- Odd-power Berezin number bound for a normal operator (`equ(3.6)`):
`ber(N^{2k+1}) ≤ ‖N‖ * ‖N^k‖_{ber}^2`. -/
theorem berezinNumber_pow_two_mul_add_one_le {N : H →L[𝕜] H} [IsStarNormal N] (k : ℕ) :
    RKHS.berezinNumber (N ^ (2 * k + 1)) ≤ ‖N‖ * RKHS.berezinNorm (N ^ k) ^ 2 := by
  rw [RKHS.berezinNumber_le_iff (mul_nonneg (opNorm_nonneg N) (sq_nonneg _))]
  intro lam
  rw [RKHS.berezinSymbol_def]
  exact norm_inner_pow_two_mul_add_one_normKerFun_le (N := N) k lam lam

/-- **Repaired Proposition 3.1** (`pro(3.1)`, `equ(3.18)`): for any normal operator `N` and
natural number `n`, `ber(N^n) ≤ ‖N^{n/2}‖_{ber}^2` if `n` is even and
`ber(N^n) ≤ ‖N‖ * ‖N^{(n-1)/2}‖_{ber}^2` if `n` is odd. -/
theorem berezinNumber_pow_le_of_isStarNormal {N : H →L[𝕜] H} [IsStarNormal N] (n : ℕ) :
    RKHS.berezinNumber (N ^ n) ≤
      if Even n then RKHS.berezinNorm (N ^ (n / 2)) ^ 2
      else ‖N‖ * RKHS.berezinNorm (N ^ ((n - 1) / 2)) ^ 2 := by
  split_ifs with heven
  · obtain ⟨k, hk⟩ := heven
    have h2k : n = 2 * k := by omega
    have hdiv : n / 2 = k := by omega
    rw [hdiv, h2k]
    exact berezinNumber_pow_two_mul_le k
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven
    have hdiv : (n - 1) / 2 = k := by omega
    rw [hdiv, hk]
    exact berezinNumber_pow_two_mul_add_one_le k

end NormalPowers

section HyponormalAndGeneral

variable {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- Berezin symbol identity for the self-commutator (`equ(3.11)`):
`berSym([T^*, T])(x) = ‖T k̂_x‖^2 - ‖T^* k̂_x‖^2` and is nonnegative for hyponormal `T`. -/
theorem berezinSymbol_selfCommutator_eq {T : H →L[𝕜] H} (hT : T.IsHyponormal) (x : X) :
    0 ≤ RCLike.re (RKHS.berezinSymbol (selfCommutator T) x) ∧
      RKHS.berezinSymbol (selfCommutator T) x =
        ((‖T (RKHS.normKerFun H x)‖ ^ 2 - ‖T.adjoint (RKHS.normKerFun H x)‖ ^ 2 : ℝ) : 𝕜) := by
  have heq : RKHS.berezinSymbol (selfCommutator T) x =
      ((‖T (RKHS.normKerFun H x)‖ ^ 2 - ‖T.adjoint (RKHS.normKerFun H x)‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RKHS.berezinSymbol_def, selfCommutator_def, sub_apply, comp_apply, comp_apply,
      inner_sub_right, adjoint_inner_right,
      ← adjoint_inner_left T (T.adjoint (RKHS.normKerFun H x)) (RKHS.normKerFun H x),
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub]
  refine ⟨?_, heq⟩
  rw [heq, RCLike.ofReal_re, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le T).mp hT (RKHS.normKerFun H x)) 2

/-- For every hyponormal operator `T`, `‖T^*‖_{ber} ≤ ‖T‖_{ber}`. -/
theorem berezinNorm_adjoint_le_of_isHyponormal {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    RKHS.berezinNorm T.adjoint ≤ RKHS.berezinNorm T := by
  rw [RKHS.berezinNorm_le_iff (RKHS.berezinNorm_nonneg T)]
  intro x
  exact ((ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le T).mp hT
    (RKHS.normKerFun H x)).trans (RKHS.norm_apply_normKerFun_le_berezinNorm T x)

/-- Self-commutator Berezin number bound for hyponormal operators (`equ(3.10)`):
`ber([T^*, T]) ≤ ‖T‖_{ber}^2`. -/
theorem berezinNumber_selfCommutator_le_of_isHyponormal {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    RKHS.berezinNumber (selfCommutator T) ≤ RKHS.berezinNorm T ^ 2 := by
  rw [RKHS.berezinNumber_le_iff (sq_nonneg _)]
  intro x
  obtain ⟨hre, heq⟩ := berezinSymbol_selfCommutator_eq hT x
  rw [heq, RCLike.norm_ofReal, abs_of_nonneg (by rwa [heq, RCLike.ofReal_re] at hre)]
  have h1 : ‖T (RKHS.normKerFun H x)‖ ^ 2 ≤ RKHS.berezinNorm T ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_apply_normKerFun_le_berezinNorm T x) 2
  nlinarith [sq_nonneg ‖T.adjoint (RKHS.normKerFun H x)‖]

/-- **Bessel variance identity** (`equ(3.13)`–`equ(3.14)`): on a nonvanishing scalar RKHS,
`‖(A - Ã(x) I) k̂_x‖^2 = ‖A k̂_x‖^2 - ‖Ã(x)‖^2`. -/
theorem norm_sub_berezinSymbol_smul_sq [RKHS.IsNonvanishing H] (A : H →L[𝕜] H) (x : X) :
    ‖(A - RKHS.berezinSymbol A x • 1) (RKHS.normKerFun H x)‖ ^ 2 =
      ‖A (RKHS.normKerFun H x)‖ ^ 2 - ‖RKHS.berezinSymbol A x‖ ^ 2 := by
  set k : H := RKHS.normKerFun H x
  set c : 𝕜 := RKHS.berezinSymbol A x
  have hk : ⟪k, k⟫_𝕜 = 1 := RKHS.inner_normKerFun_self H x
  have hc : ⟪k, A k⟫_𝕜 = c := (RKHS.berezinSymbol_def A x).symm
  have hinner : ⟪A k - c • k, A k - c • k⟫_𝕜 = ((‖A k‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right,
      hk, mul_one, ← inner_conj_symm (A k) k, hc, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow]
    have hcc : starRingEnd 𝕜 c * c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
      rw [mul_comm, RCLike.mul_conj, RCLike.ofReal_pow]
    have hcc' : c * starRingEnd 𝕜 c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.mul_conj, RCLike.ofReal_pow]
    rw [hcc, hcc']
    push_cast
    ring
  rw [sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply]
  change ‖A k - c • k‖ ^ 2 = ‖A k‖ ^ 2 - ‖c‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hinner
  exact RCLike.ofReal_injective hinner

/-- **Theorem 3.1** (`thm(3.1)`, `equ(3.12)`): on a nonvanishing scalar RKHS,
`ber(A) ≤ √(‖A‖_{ber}^2 - inf_{μ ∈ X} ‖(A - Ã(μ) I) k̂_μ‖^2)`. -/
theorem berezinNumber_le_sqrt_berezinNorm_sq_sub_sInf [RKHS.IsNonvanishing H] (A : H →L[𝕜] H) :
    RKHS.berezinNumber A ≤
      √(RKHS.berezinNorm A ^ 2 -
        sInf (Set.range fun mu : X ↦
          ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2)) := by
  rw [RKHS.berezinNumber_le_iff (Real.sqrt_nonneg _)]
  intro x
  set S : Set ℝ := Set.range fun mu : X ↦
    ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨mu, rfl⟩; exact sq_nonneg _⟩
  have hinf_le : sInf S ≤ ‖(A - RKHS.berezinSymbol A x • 1) (RKHS.normKerFun H x)‖ ^ 2 :=
    csInf_le hbdd ⟨x, rfl⟩
  have hvar := norm_sub_berezinSymbol_smul_sq A x
  have hnorm_le : ‖A (RKHS.normKerFun H x)‖ ^ 2 ≤ RKHS.berezinNorm A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_apply_normKerFun_le_berezinNorm A x) 2
  have hsq : ‖RKHS.berezinSymbol A x‖ ^ 2 ≤ RKHS.berezinNorm A ^ 2 - sInf S := by linarith
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- Squared-variance strict inequality variant of Corollary 3.1: if
`0 < inf_{μ ∈ X} ‖(A - Ã(μ) I) k̂_μ‖^2`, then `ber(A) < ‖A‖_{ber}`. -/
theorem berezinNumber_lt_berezinNorm_of_sInf_sq_pos [RKHS.IsNonvanishing H] {A : H →L[𝕜] H}
    (h : 0 < sInf (Set.range fun mu : X ↦
      ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2)) :
    RKHS.berezinNumber A < RKHS.berezinNorm A := by
  have hX : Nonempty X := by
    by_contra hne
    have h0 : (Set.range fun mu : X ↦
        ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2) = ∅ :=
      Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
    rw [h0, Real.sInf_empty] at h
    exact lt_irrefl 0 h
  obtain ⟨x₀⟩ := hX
  have hbdd : BddBelow (Set.range fun mu : X ↦
      ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2) :=
    ⟨0, by rintro _ ⟨mu, rfl⟩; exact sq_nonneg _⟩
  have hinf_le : sInf (Set.range fun mu : X ↦
      ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2) ≤
      ‖(A - RKHS.berezinSymbol A x₀ • 1) (RKHS.normKerFun H x₀)‖ ^ 2 :=
    csInf_le hbdd ⟨x₀, rfl⟩
  have hvar := norm_sub_berezinSymbol_smul_sq A x₀
  have hnorm_le : ‖A (RKHS.normKerFun H x₀)‖ ^ 2 ≤ RKHS.berezinNorm A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_apply_normKerFun_le_berezinNorm A x₀) 2
  have hdiff_nonneg : 0 ≤ RKHS.berezinNorm A ^ 2 -
      sInf (Set.range fun mu : X ↦
        ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2) := by
    linarith [sq_nonneg ‖RKHS.berezinSymbol A x₀‖]
  calc RKHS.berezinNumber A
      ≤ √(RKHS.berezinNorm A ^ 2 -
          sInf (Set.range fun mu : X ↦
            ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2)) :=
        berezinNumber_le_sqrt_berezinNorm_sq_sub_sInf A
    _ < √(RKHS.berezinNorm A ^ 2) := Real.sqrt_lt_sqrt hdiff_nonneg (sub_lt_self _ h)
    _ = RKHS.berezinNorm A := Real.sqrt_sq (RKHS.berezinNorm_nonneg A)

/-- **Corollary 3.1** (`cor(3.1)`): if `0 < inf_{μ ∈ X} ‖(A - Ã(μ) I) k̂_μ‖`, then
`ber(A) < ‖A‖_{ber}`. -/
theorem berezinNumber_lt_berezinNorm_of_sInf_pos [RKHS.IsNonvanishing H] {A : H →L[𝕜] H}
    (h : 0 < sInf (Set.range fun mu : X ↦
      ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖)) :
    RKHS.berezinNumber A < RKHS.berezinNorm A := by
  have hX : Nonempty X := by
    by_contra hne
    have h0 : (Set.range fun mu : X ↦
        ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖) = ∅ :=
      Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
    rw [h0, Real.sInf_empty] at h
    exact lt_irrefl 0 h
  set c : ℝ := sInf (Set.range fun mu : X ↦
    ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖)
  have hbdd : BddBelow (Set.range fun mu : X ↦
      ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖) :=
    ⟨0, by rintro _ ⟨mu, rfl⟩; exact norm_nonneg _⟩
  have hsq_ge : c ^ 2 ≤ sInf (Set.range fun mu : X ↦
      ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun H mu)‖ ^ 2) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨mu, rfl⟩
    exact pow_le_pow_left₀ h.le (csInf_le hbdd ⟨mu, rfl⟩) 2
  exact berezinNumber_lt_berezinNorm_of_sInf_sq_pos ((sq_pos_of_pos h).trans_le hsq_ge)

end HyponormalAndGeneral

section HardyShiftAndExample

/-- The unilateral forward shift operator `S` on `TauCeti.HardySpace`, defined as the Toeplitz
operator `T_{e_1}` with `S e_n = e_{n+1}`. -/
def hardyShift : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)

/-- Definitional formula `hardyShift = TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)`. -/
theorem hardyShift_def :
    hardyShift = TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) := by rfl

@[simp]
theorem hardyShift_hardyBasis (n : ℕ) :
    hardyShift (TauCeti.hardyBasis n) = TauCeti.hardyBasis (n + 1) :=
  TauCeti.toeplitz_fourierLp_one_hardyBasis n

/-- `hardyShift` is an isometry on `TauCeti.HardySpace`. -/
theorem isometry_hardyShift : Isometry hardyShift :=
  TauCeti.isometry_toeplitz_fourierLp_natCast 1

/-- `hardyShift` is hyponormal. -/
theorem isHyponormal_hardyShift : hardyShift.IsHyponormal := by
  rw [hardyShift_def]
  exact ContinuousLinearMap.isHyponormal_toeplitz_one

@[simp]
theorem hardyShift_adjoint_hardyBasis_zero :
    hardyShift.adjoint (TauCeti.hardyBasis 0) = 0 := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
    adjoint_inner_right, hardyShift_hardyBasis]
  exact TauCeti.hardyBasis.orthonormal.2 (Nat.succ_ne_zero n)

@[simp]
theorem hardyShift_adjoint_hardyBasis_succ (n : ℕ) :
    hardyShift.adjoint (TauCeti.hardyBasis (n + 1)) = TauCeti.hardyBasis n := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun m ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    adjoint_inner_right, hardyShift_hardyBasis]
  by_cases hmn : m = n
  · subst hmn
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      TauCeti.hardyBasis.orthonormal.1 (m + 1), TauCeti.hardyBasis.orthonormal.1 m]
  · rw [TauCeti.hardyBasis.orthonormal.2 (by omega), TauCeti.hardyBasis.orthonormal.2 hmn]

/-- `hardyShift` is a nonunitary isometry and hence not normal (`¬ IsStarNormal hardyShift`). -/
theorem not_isStarNormal_hardyShift : ¬ IsStarNormal hardyShift := by
  rw [hardyShift_def]
  exact ContinuousLinearMap.not_isStarNormal_toeplitz_one

@[simp]
theorem hardyShift_adjoint_comp_self : hardyShift.adjoint ∘L hardyShift = 1 := by
  refine TauCeti.hardyBasis.ext_inner_apply TauCeti.hardyBasis fun i j ↦ ?_
  simp

@[simp]
theorem hardyShift_adjoint_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    hardyShift.adjoint (TauCeti.HardySpace.reproducingKernel w) =
      starRingEnd ℂ (w : ℂ) • TauCeti.HardySpace.reproducingKernel w := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, adjoint_inner_right, hardyShift_hardyBasis,
    ← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel,
    map_smul, lp.coeFn_smul, Pi.smul_apply,
    TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, smul_eq_mul, pow_succ']

/-- Action of `hardyShift.adjoint` on normalized Szegő kernels on the open unit disk. -/
theorem hardyShift_adjoint_normKerFun (w : Metric.ball (0 : ℂ) 1) :
    hardyShift.adjoint (RKHS.normKerFun TauCeti.HardySpace w) =
      starRingEnd ℂ (w : ℂ) • RKHS.normKerFun TauCeti.HardySpace w := by
  rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.normalize_reproducingKernel, map_smul,
    hardyShift_adjoint_reproducingKernel, smul_comm]

private lemma one_sub_shift_comp_adjoint_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    (1 - hardyShift ∘L hardyShift.adjoint) (TauCeti.HardySpace.reproducingKernel w) =
      TauCeti.hardyBasis 0 := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [sub_apply, ContinuousLinearMap.one_def, id_apply, comp_apply,
    hardyShift_adjoint_reproducingKernel, map_smul, map_sub, lp.coeFn_sub, Pi.sub_apply,
    map_smul, lp.coeFn_smul, Pi.smul_apply,
    TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
  cases n with
  | zero =>
    have h0 :
        TauCeti.hardyBasis.repr (hardyShift (TauCeti.HardySpace.reproducingKernel w)) 0 = 0 := by
      rw [HilbertBasis.repr_apply_apply, ← adjoint_inner_left,
        hardyShift_adjoint_hardyBasis_zero, inner_zero_left]
    simp [h0, TauCeti.hardyBasis.repr_self, lp.single_apply]
  | succ m =>
    have hs :
        TauCeti.hardyBasis.repr (hardyShift (TauCeti.HardySpace.reproducingKernel w)) (m + 1) =
        TauCeti.hardyBasis.repr (TauCeti.HardySpace.reproducingKernel w) m := by
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
        ← adjoint_inner_left, hardyShift_adjoint_hardyBasis_succ]
    rw [hs, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, pow_succ', smul_eq_mul, sub_self,
      TauCeti.hardyBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero m)]

/-- **Example 3.1** (`exp(3.6)`, `equ(3.7)`): the operator `A = S (I - S S^*) S^*` on
`TauCeti.HardySpace`. -/
def hardyExampleOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  hardyShift ∘L (1 - hardyShift ∘L hardyShift.adjoint) ∘L hardyShift.adjoint

/-- Definitional formula for `hardyExampleOp`. -/
theorem hardyExampleOp_def :
    hardyExampleOp =
      hardyShift ∘L (1 - hardyShift ∘L hardyShift.adjoint) ∘L hardyShift.adjoint := by rfl

/-- `hardyExampleOp` is self-adjoint and idempotent (an orthogonal projection, hence normal). -/
theorem hardyExampleOp_isSymmetricProjection :
    hardyExampleOp.adjoint = hardyExampleOp ∧
      hardyExampleOp ∘L hardyExampleOp = hardyExampleOp := by
  refine ⟨?_, ?_⟩
  · rw [hardyExampleOp_def, adjoint_comp, adjoint_comp,
      map_sub ContinuousLinearMap.adjoint, adjoint_one,
      adjoint_comp, adjoint_adjoint, comp_assoc]
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    have hidem : (1 - hardyShift ∘L hardyShift.adjoint) ∘L
        (1 - hardyShift ∘L hardyShift.adjoint) = 1 - hardyShift ∘L hardyShift.adjoint := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      have h1 := congr($hardyShift_adjoint_comp_self (hardyShift.adjoint y))
      simp only [sub_apply, comp_apply, ContinuousLinearMap.one_def, id_apply, map_sub] at h1 ⊢
      rw [h1, sub_self, sub_zero]
    have h1 := congr($hardyShift_adjoint_comp_self
      ((1 - hardyShift ∘L hardyShift.adjoint) (hardyShift.adjoint x)))
    have h2 := congr($hidem (hardyShift.adjoint x))
    simp only [hardyExampleOp_def, comp_apply, ContinuousLinearMap.one_def, id_apply] at h1 h2 ⊢
    rw [h1]
    exact congrArg hardyShift h2

/-- Explicit action of `hardyExampleOp` on normalized Szegő kernels:
`A k̂_w = (conj w * √(1 - ‖w‖^2)) • e_1`. -/
theorem hardyExampleOp_normKerFun (w : Metric.ball (0 : ℂ) 1) :
    hardyExampleOp (RKHS.normKerFun TauCeti.HardySpace w) =
      (starRingEnd ℂ (w : ℂ) * (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ)) • TauCeti.hardyBasis 1 := by
  rw [hardyExampleOp_def, comp_apply, comp_apply, hardyShift_adjoint_normKerFun, map_smul,
    TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.normalize_reproducingKernel, map_smul, map_smul,
    one_sub_shift_comp_adjoint_reproducingKernel, map_smul, hardyShift_hardyBasis,
    smul_smul]

/-- **Example 3.1, Eq. (3.8)** (`equ(3.8)`): `‖A k̂_w‖ = ‖w‖ * √(1 - ‖w‖^2)` for all `w ∈ 𝔻`. -/
theorem norm_hardyExampleOp_normKerFun (w : Metric.ball (0 : ℂ) 1) :
    ‖hardyExampleOp (RKHS.normKerFun TauCeti.HardySpace w)‖ =
      ‖(w : ℂ)‖ * √(1 - ‖(w : ℂ)‖ ^ 2) := by
  rw [hardyExampleOp_normKerFun, norm_smul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    TauCeti.hardyBasis.orthonormal.1 1, mul_one]

/-- **Example 3.1, Eq. (3.9)** (`equ(3.9)`): `Ã(w) = ‖w‖^2 * (1 - ‖w‖^2)` for all `w ∈ 𝔻`. -/
theorem berezinSymbol_hardyExampleOp (w : Metric.ball (0 : ℂ) 1) :
    RKHS.berezinSymbol hardyExampleOp w =
      ((‖(w : ℂ)‖ ^ 2 * (1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have hpos : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  rw [RKHS.berezinSymbol_def, hardyExampleOp_normKerFun]
  erw [inner_smul_right]
  rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.inner_normalize_reproducingKernel,
    TauCeti.HardySpace.diskFunction_hardyBasis, pow_one, Complex.ofReal_mul]
  have hcc : starRingEnd ℂ (w : ℂ) * (w : ℂ) = ((‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hsq : ((√(1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) * ((√(1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) =
      ((1 - ‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  calc (starRingEnd ℂ (w : ℂ) * (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ)) *
        ((√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) * (w : ℂ))
      = (starRingEnd ℂ (w : ℂ) * (w : ℂ)) *
          (((√(1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) * ((√(1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ)) := by ring
    _ = ((‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by rw [hcc, hsq]

/-- Pointwise identity `Ã(w) = ‖A k̂_w‖^2` on `𝔻` for `hardyExampleOp`. -/
theorem berezinSymbol_hardyExampleOp_eq_norm_sq (w : Metric.ball (0 : ℂ) 1) :
    RKHS.berezinSymbol hardyExampleOp w =
      ((‖hardyExampleOp (RKHS.normKerFun TauCeti.HardySpace w)‖ ^ 2 : ℝ) : ℂ) := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have hpos : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  rw [berezinSymbol_hardyExampleOp, norm_hardyExampleOp_normKerFun, mul_pow,
    Real.sq_sqrt hpos.le]

/-- **Example 3.1 (`ber(A) = 1 / 4`)**: `RKHS.berezinNumber hardyExampleOp = 1 / 4`. -/
theorem berezinNumber_hardyExampleOp : RKHS.berezinNumber hardyExampleOp = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [RKHS.berezinNumber_le_iff (by norm_num)]
    intro w
    rw [berezinSymbol_hardyExampleOp, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
    have hnonneg : 0 ≤ ‖(w : ℂ)‖ ^ 2 * (1 - ‖(w : ℂ)‖ ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg (w : ℂ)])
    constructor
    · linarith
    · nlinarith [sq_nonneg (‖(w : ℂ)‖ ^ 2 - 1 / 2)]
  · have hmem : (1 / √2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_lt_one (Real.sqrt_pos.mpr two_pos)]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    let w0 : Metric.ball (0 : ℂ) 1 := ⟨1 / √2, hmem⟩
    have hn : ‖(w0 : ℂ)‖ ^ 2 = 1 / 2 := by
      simp [w0, Real.sq_sqrt two_pos.le]
    have hb := RKHS.norm_berezinSymbol_le_berezinNumber hardyExampleOp w0
    rw [berezinSymbol_hardyExampleOp, hn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num)] at hb
    linarith

/-- **Example 3.1 (`‖A‖_{ber}^2 = 1 / 4`)**: `RKHS.berezinNorm hardyExampleOp ^ 2 = 1 / 4`. -/
theorem berezinNorm_hardyExampleOp_sq : RKHS.berezinNorm hardyExampleOp ^ 2 = 1 / 4 := by
  have heq : RKHS.berezinNorm hardyExampleOp ^ 2 = RKHS.berezinNumber hardyExampleOp := by
    refine le_antisymm ?_ ?_
    · have hle : RKHS.berezinNorm hardyExampleOp ≤ √(RKHS.berezinNumber hardyExampleOp) := by
        rw [RKHS.berezinNorm_le_iff (Real.sqrt_nonneg _)]
        intro w
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hb := RKHS.norm_berezinSymbol_le_berezinNumber hardyExampleOp w
        rwa [berezinSymbol_hardyExampleOp_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)] at hb
      have hsq := pow_le_pow_left₀ (RKHS.berezinNorm_nonneg _) hle 2
      rwa [Real.sq_sqrt (RKHS.berezinNumber_nonneg _)] at hsq
    · rw [RKHS.berezinNumber_le_iff (sq_nonneg _)]
      intro w
      rw [berezinSymbol_hardyExampleOp_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (RKHS.norm_apply_normKerFun_le_berezinNorm hardyExampleOp w) 2
  rw [heq, berezinNumber_hardyExampleOp]

/-- Intended-domain witness for Theorem 3.1 and Corollary 3.1 on `TauCeti.HardySpace`: the
alternating unilateral shift `A e_n = (-1)^n e_{n+1}` has `‖A‖_{ber} = 1`, `ber(A) ≤ 1 / 2`, and
`√3 / 2 ≤ inf_{μ ∈ 𝔻} ‖(A - Ã(μ) I) k̂_μ‖`. -/
theorem hardySpace_strict_berezinNumber_lt_berezinNorm_witness :
    ∃ A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
      0 < sInf (Set.range fun mu : Metric.ball (0 : ℂ) 1 ↦
        ‖(A - RKHS.berezinSymbol A mu • 1) (RKHS.normKerFun TauCeti.HardySpace mu)‖) ∧
      RKHS.berezinNumber A < RKHS.berezinNorm A := by
  let altSeq (f : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ
    | 0 => 0
    | k + 1 => (-1 : ℂ) ^ k * f k
  have halt_mem : ∀ f : lp (fun _ : ℕ ↦ ℂ) 2, Memℓp (altSeq f) 2 := by
    intro f
    refine memℓp_gen ((summable_nat_add_iff 1).mp ?_)
    have hf := f.2.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simpa [altSeq, norm_mul, norm_pow] using hf
  let altLp : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨altSeq f, halt_mem f⟩
      map_add' := fun f g ↦ by
        refine lp.ext (funext fun n ↦ ?_)
        rw [lp.coeFn_add, Pi.add_apply]
        cases n with
        | zero => simp [altSeq]
        | succ k => simp [altSeq, mul_add]
      map_smul' := fun c f ↦ by
        refine lp.ext (funext fun n ↦ ?_)
        rw [lp.coeFn_smul, Pi.smul_apply]
        cases n with
        | zero => simp [altSeq]
        | succ k => simp [altSeq, mul_left_comm]
      norm_map' := fun f ↦ by
        have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) h2.ne',
          lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
        have hs : Summable fun n : ℕ ↦ ‖altSeq f n‖ ^ (2 : ENNReal).toReal :=
          (halt_mem f).summable h2
        change (∑' n : ℕ, ‖altSeq f n‖ ^ (2 : ENNReal).toReal) = _
        rw [hs.tsum_eq_zero_add]
        simp [altSeq, norm_pow] }
  let altIso : TauCeti.HardySpace →ₗᵢ[ℂ] TauCeti.HardySpace :=
    TauCeti.hardyBasis.repr.symm.toLinearIsometry.comp
      (altLp.comp TauCeti.hardyBasis.repr.toLinearIsometry)
  let altSign : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    altIso.toContinuousLinearMap
  have halt_app : ∀ n : ℕ, altSign (TauCeti.hardyBasis n) =
      ((-1 : ℂ) ^ n) • TauCeti.hardyBasis (n + 1) := by
    intro n
    have hlp : altLp (lp.single 2 n (1 : ℂ)) =
        ((-1 : ℂ) ^ n) • lp.single 2 (n + 1) (1 : ℂ) := by
      refine lp.ext (funext fun m ↦ ?_)
      rw [lp.coeFn_smul, Pi.smul_apply]
      cases m with
      | zero => simp [altLp, altSeq, lp.single_apply, Pi.single_apply]
      | succ k =>
        by_cases hkn : k = n
        · subst hkn
          simp [altLp, altSeq, lp.single_apply]
        · simp [altLp, altSeq, lp.single_apply, Pi.single_apply, hkn]
    change TauCeti.hardyBasis.repr.symm (altLp (TauCeti.hardyBasis.repr (TauCeti.hardyBasis n))) =
      ((-1 : ℂ) ^ n) • TauCeti.hardyBasis (n + 1)
    rw [TauCeti.hardyBasis.repr_self, hlp, map_smul, TauCeti.hardyBasis.repr_symm_single]
  have halt_iso : Isometry altSign := altIso.isometry
  have hberNorm_eq : RKHS.berezinNorm altSign = 1 := by
    refine le_antisymm ((RKHS.berezinNorm_le_iff zero_le_one).mpr fun w ↦ ?_) ?_
    · rw [halt_iso.norm_map_of_map_zero (map_zero altSign),
        RKHS.norm_normKerFun_of_isNonvanishing]
    · have h0 := RKHS.norm_apply_normKerFun_le_berezinNorm altSign
        ⟨0, Metric.mem_ball_self zero_lt_one⟩
      rwa [halt_iso.norm_map_of_map_zero (map_zero altSign),
        RKHS.norm_normKerFun_of_isNonvanishing] at h0
  have hsym_le : ∀ w : Metric.ball (0 : ℂ) 1,
      ‖RKHS.berezinSymbol altSign w‖ ≤ 1 / 2 := by
    intro w
    have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
    set t : ℝ := ‖(w : ℂ)‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have ht1 : t < 1 := hw
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have h1pt : 0 < 1 + t ^ 2 := by positivity
    have hseries : RKHS.berezinSymbol altSign w =
        ((1 - t ^ 2 : ℝ) : ℂ) * (w : ℂ) * ∑' n : ℕ, (-(‖(w : ℂ)‖ ^ 2 : ℂ)) ^ n := by
      rw [RKHS.berezinSymbol_def, TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
        TauCeti.HardySpace.normalize_reproducingKernel, map_smul]
      erw [inner_smul_left, inner_smul_right]
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt h1t.le]
      have hhas := TauCeti.hardyBasis.hasSum_repr (TauCeti.HardySpace.reproducingKernel w)
      have hhas_alt := hhas.map altSign altSign.continuous
      have hinner_has := (hhas_alt.map
        (innerSL ℂ (TauCeti.HardySpace.reproducingKernel w))
        (innerSL ℂ (TauCeti.HardySpace.reproducingKernel w)).continuous)
      rw [← innerSL_apply_apply ℂ, ← hinner_has.tsum_eq, mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [Function.comp_apply, innerSL_apply_apply, map_smul, halt_app,
        TauCeti.HardySpace.inner_reproducingKernel,
        TauCeti.HardySpace.diskFunction_hardyBasis,
        TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, smul_eq_mul]
      have hcc : starRingEnd ℂ (w : ℂ) * (w : ℂ) = ((‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      have hterm : (starRingEnd ℂ (w : ℂ)) ^ n * ((-1 : ℂ) ^ n * (w : ℂ) ^ (n + 1)) =
          (w : ℂ) * (-(‖(w : ℂ)‖ ^ 2 : ℂ)) ^ n := by
        calc (starRingEnd ℂ (w : ℂ)) ^ n * ((-1 : ℂ) ^ n * (w : ℂ) ^ (n + 1))
            = (w : ℂ) * ((-1 : ℂ) * (starRingEnd ℂ (w : ℂ) * (w : ℂ))) ^ n := by
              rw [pow_succ', mul_pow, mul_pow]; ring
          _ = (w : ℂ) * (-(‖(w : ℂ)‖ ^ 2 : ℂ)) ^ n := by
              rw [hcc, neg_one_mul]; norm_cast
      exact hterm
    have hgeom : (∑' n : ℕ, (-(‖(w : ℂ)‖ ^ 2 : ℂ)) ^ n) = (1 + ((t ^ 2 : ℝ) : ℂ))⁻¹ := by
      have hlt : ‖(-(‖(w : ℂ)‖ ^ 2 : ℂ))‖ < 1 := by
        rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
        nlinarith
      rw [tsum_geometric_of_norm_lt_one hlt, sub_neg_eq_add]
      simp [t]
    rw [hseries, hgeom, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg h1t.le, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg h1pt.le, ← div_eq_mul_inv, div_le_iff₀ h1pt]
    nlinarith [sq_nonneg (1 - t), pow_nonneg ht0 3]
  have hvar_ge : ∀ mu : Metric.ball (0 : ℂ) 1,
      1 / 2 ≤ ‖(altSign - RKHS.berezinSymbol altSign mu • 1)
        (RKHS.normKerFun TauCeti.HardySpace mu)‖ := by
    intro mu
    have hvar := norm_sub_berezinSymbol_smul_sq altSign mu
    rw [halt_iso.norm_map_of_map_zero (map_zero altSign),
      RKHS.norm_normKerFun_of_isNonvanishing, one_pow] at hvar
    have hsym_sq : ‖RKHS.berezinSymbol altSign mu‖ ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hsym_le mu) 2
    have hsq : (1 / 2 : ℝ) ^ 2 ≤
        ‖(altSign - RKHS.berezinSymbol altSign mu • 1)
          (RKHS.normKerFun TauCeti.HardySpace mu)‖ ^ 2 := by linarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hle
  have hsInf_pos : 0 < sInf (Set.range fun mu : Metric.ball (0 : ℂ) 1 ↦
      ‖(altSign - RKHS.berezinSymbol altSign mu • 1)
        (RKHS.normKerFun TauCeti.HardySpace mu)‖) := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨mu, rfl⟩
    exact hvar_ge mu
  exact ⟨altSign, hsInf_pos, berezinNumber_lt_berezinNorm_of_sInf_pos hsInf_pos⟩

end HardyShiftAndExample

end Papers.arxiv_2109_09012

end
