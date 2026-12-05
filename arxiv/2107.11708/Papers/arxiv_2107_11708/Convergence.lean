module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Yu, Ning Dong, "Large-Scale Algebraic
   Riccati Equations with High-Rank Nonlinear Terms and Constant Terms", arXiv:2107.11708v1,
   https://arxiv.org/abs/2107.11708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11708.Defs
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Probability.Queueing.HypoexponentialRate

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lin–Xu Convergence Theorem and Repaired Spectral-Radius Decay for SDA and FSDA

Formalizes the Lin–Xu monotone convergence theorem for the structure-preserving doubling
algorithm (SDA) applied to discrete-time algebraic Riccati equations (DAREs) and their duals,
together with repaired Gelfand spectral-radius decay bounds, entrywise convergence theorems, and
non-degenerate `2 × 2` tridiagonal instantiation.

## Main declarations

* `sdaSeq_transpose_swap`: transpose duality between `sdaSeq A G H` and `sdaSeq Aᵀ H G`.
* `linXu_primal_induction`, `linXu_theorem21`, `linXu_item1`, `linXu_item2`, `linXu_item3`:
  exact algebraic identities and Loewner sandwich bounds of the Lin–Xu convergence theorem.
* `tendsto_sdaSeq_H_loewnerLim`, `tendsto_sdaSeq_G_loewnerLim`: entrywise Loewner limits.
* `sdaSeq_A_l1OpNorm_le`, `sdaSeq_X_sub_H_l1OpNorm_le`, `sdaSeq_Y_sub_G_l1OpNorm_le`:
  explicit operator-norm bounds on SDA residuals.
* `sdaSeq_A_decay_of_realSpectralRadius_lt_one`, `sdaSeq_H_decay_of_realSpectralRadius_lt_one`,
  `sdaSeq_G_decay_of_realSpectralRadius_lt_one`: quadratic decay and entrywise convergence.
* `fsda_lowRankA_decay`, `fsda_lowRankH_tendsto_and_decay`, `fsda_lowRankG_tendsto_and_decay`,
  `fsdaBandedSeq_convergence`: repaired spectral-radius decay and convergence for FSDA
  decompositions.
* `finTwoTridiagDareWitness_convergence`: concrete `2 × 2` non-diagonal DARE/dual-DARE witness
  satisfying `S.realSpectralRadius < 1`, `T.realSpectralRadius < 1`, Schur stability, and full
  Lin–Xu / repaired Corollary 2.2 conclusions.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`), Section 2.2:
* Theorem 2.1 (lines 525–538): `linXu_theorem21`, `linXu_item1`, `linXu_item2`, `linXu_item3`.
* Repaired Corollary 2.2 (lines 540–564): `sdaSeq_A_l1OpNorm_le`,
  `sdaSeq_X_sub_H_l1OpNorm_le`, `sdaSeq_Y_sub_G_l1OpNorm_le`, `fsda_lowRankA_decay`,
  `fsda_lowRankH_tendsto_and_decay`, `fsda_lowRankG_tendsto_and_decay`.

## Formalization Notes

Literal Corollary 2.2 (`HrGH.tex` lines 545–564) prints $\rho(T)$ rather than $\rho(S)$ in the
bound for $L_{1,k}^A K_k^A (L_{2,k}^A)^\top$, omits the independent banded-recursion rate
$r$ (needed when $D_0^A$ decouples from $A_0$), and asserts fixed-shape entrywise convergence of
growing-dimension factors $L_k^H, K_k^H, L_k^G, K_k^G$. This module formalizes the repaired
bounds in terms of $\mathrm{sp}(S)$, $\mathrm{sp}(T)$, banded decay rate $r$, and the
reconstructed products $L_{1,k}^A K_k^A (L_{2,k}^A)^\top$, $L_k^H K_k^H (L_k^H)^\top$, and
$L_k^G K_k^G (L_k^G)^\top$.
-/

open Filter
open scoped Matrix Topology

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### 1. Matrix Inversion & Transpose Duality Helpers for SDA -/

section AlgebraicHelpers

variable {N : ℕ}

private theorem mul_inv_one_add_mul_comm {G H : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsUnit (1 + G * H)) (huT : IsUnit (1 + H * G)) :
    (1 + H * G)⁻¹ * H = H * (1 + G * H)⁻¹ := by
  have hcomm : (1 + H * G) * H = H * (1 + G * H) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc (1 + H * G)⁻¹ * H
      = (1 + H * G)⁻¹ * (H * ((1 + G * H) * (1 + G * H)⁻¹)) := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]
    _ = (1 + H * G)⁻¹ * ((H * (1 + G * H)) * (1 + G * H)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + H * G)⁻¹ * (((1 + H * G) * H) * (1 + G * H)⁻¹) := by
        rw [hcomm]
    _ = ((1 + H * G)⁻¹ * (1 + H * G)) * (H * (1 + G * H)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = H * (1 + G * H)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huT), Matrix.one_mul]

private theorem transpose_inv_one_add_mul {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hH : H.IsSymm) :
    ((1 + G * H)⁻¹)ᵀ = (1 + H * G)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_mul, hG.eq, hH.eq]

private theorem sdaClosedLoopS_transpose {A G X : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hX : X.IsSymm) :
    (sdaClosedLoopS A G X)ᵀ = Aᵀ * (1 + X * G)⁻¹ := by
  rw [sdaClosedLoopS_apply, Matrix.transpose_mul, transpose_inv_one_add_mul hG hX]

/-- Transpose duality for the full SDA sequence: swapping `(A, G, H)` to `(Aᵀ, H, G)` transposes
`A_k` and exchanges `G_k` and `H_k` whenever `G` and `H` are positive semidefinite. -/
theorem sdaSeq_transpose_swap (A : Matrix (Fin N) (Fin N) ℝ)
    {G H : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (hH : H.PosSemidef) (k : ℕ) :
    sdaSeq Aᵀ H G k =
      ((sdaSeq A G H k).1ᵀ, (sdaSeq A G H k).2.2, (sdaSeq A G H k).2.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpsd := sdaSeq_posSemidef A hG hH k
    have hGk : (sdaSeq A G H k).2.1.PosSemidef := hpsd.1
    have hHk : (sdaSeq A G H k).2.2.PosSemidef := hpsd.2.1
    have hGsym : (sdaSeq A G H k).2.1.IsSymm := hGk.isHermitian
    have hHsym : (sdaSeq A G H k).2.2.IsSymm := hHk.isHermitian
    rw [sdaSeq_succ, ih, sdaSeq_succ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [sdaNextA_apply, sdaNextA_apply, Matrix.transpose_mul, Matrix.transpose_mul,
        transpose_inv_one_add_mul hGsym hHsym, Matrix.mul_assoc]
    · dsimp only
      exact sdaNextG_transpose_swap hGk hHk
    · dsimp only
      have hswap := sdaNextG_transpose_swap (A := (sdaSeq A G H k).1ᵀ) hHk hGk
      simpa only [Matrix.transpose_transpose] using hswap.symm

end AlgebraicHelpers

/-! ### 2. Lin–Xu Convergence Theorem (Theorem 2.1) -/

section LinXuTheorem

variable {N : ℕ}

private theorem dare_step_X_sub_H {A G H X : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hX : X.PosSemidef) (hdare : IsDareSolution A G H X) :
    X - H = (sdaClosedLoopS A G X)ᵀ * (X + X * G * X) * sdaClosedLoopS A G X := by
  have huGX : IsUnit (1 + G * X) := hdare.1
  have huXG : IsUnit (1 + X * G) := isUnit_one_add_mul_of_posSemidef hX hG
  have hGsym : G.IsSymm := hG.isHermitian
  have hXsym : X.IsSymm := hX.isHermitian
  have hres : X - H = Aᵀ * X * (1 + G * X)⁻¹ * A := by
    have h0 := hdare.2
    rw [dareResidual_apply] at h0
    calc X - H = X - H + (-X + Aᵀ * X * (1 + G * X)⁻¹ * A + H) := by rw [h0, add_zero]
      _ = Aᵀ * X * (1 + G * X)⁻¹ * A := by abel
  have hcomm : X * (1 + G * X)⁻¹ = (1 + X * G)⁻¹ * X :=
    (mul_inv_one_add_mul_comm huGX huXG).symm
  have hmid : (1 + X * G)⁻¹ * (X + X * G * X) * (1 + G * X)⁻¹ = X * (1 + G * X)⁻¹ := by
    have hfac : X + X * G * X = (1 + X * G) * X := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hfac, ← Matrix.mul_assoc ((1 + X * G)⁻¹),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huXG), Matrix.one_mul,
      hcomm]
  rw [hres, sdaClosedLoopS_transpose hGsym hXsym, sdaClosedLoopS_apply]
  calc Aᵀ * X * (1 + G * X)⁻¹ * A
      = Aᵀ * (X * (1 + G * X)⁻¹) * A := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * ((1 + X * G)⁻¹ * (X + X * G * X) * (1 + G * X)⁻¹) * A := by rw [hmid]
    _ = Aᵀ * (1 + X * G)⁻¹ * (X + X * G * X) * ((1 + G * X)⁻¹ * A) := by
        simp only [Matrix.mul_assoc]

private theorem linXu_inductive_step {Ak Gk Hk X P : Matrix (Fin N) (Fin N) ℝ}
    (hGk : Gk.PosSemidef) (hHk : Hk.PosSemidef) (hX : X.PosSemidef)
    (hA : Ak = (1 + Gk * X) * P)
    (hXH : X - Hk = Pᵀ * (X + X * Gk * X) * P) :
    sdaNextA Ak Gk Hk = (1 + sdaNextG Ak Gk Hk * X) * (P * P) ∧
      X - sdaNextH Ak Gk Hk =
        (Pᵀ * Pᵀ) * (X + X * sdaNextG Ak Gk Hk * X) * (P * P) := by
  have huGH : IsUnit (1 + Gk * Hk) := isUnit_one_add_mul_of_posSemidef hGk hHk
  have huHG : IsUnit (1 + Hk * Gk) := isUnit_one_add_mul_of_posSemidef hHk hGk
  have huGX : IsUnit (1 + Gk * X) := isUnit_one_add_mul_of_posSemidef hGk hX
  have huXG : IsUnit (1 + X * Gk) := isUnit_one_add_mul_of_posSemidef hX hGk
  have hGsym : Gk.IsSymm := hGk.isHermitian
  have hXsym : X.IsSymm := hX.isHermitian
  have hAT : Akᵀ = Pᵀ * (1 + X * Gk) := by
    rw [hA, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_mul, hGsym.eq, hXsym.eq]
  have hXcomm : X * (1 + Gk * X)⁻¹ = (1 + X * Gk)⁻¹ * X :=
    (mul_inv_one_add_mul_comm huGX huXG).symm
  have hHcomm : Hk * (1 + Gk * Hk)⁻¹ = (1 + Hk * Gk)⁻¹ * Hk :=
    (mul_inv_one_add_mul_comm huGH huHG).symm
  have hGcomm : (1 + Gk * Hk)⁻¹ * Gk = Gk * (1 + Hk * Gk)⁻¹ :=
    mul_inv_one_add_mul_comm huHG huGH
  have hadd_GX : (1 + Gk * Hk) + Gk * (X - Hk) = 1 + Gk * X := by
    rw [Matrix.mul_sub]
    abel
  have hadd_XG : (1 + Hk * Gk) + (X - Hk) * Gk = 1 + X * Gk := by
    rw [Matrix.sub_mul]
    abel
  have hinv_GX : 1 + (1 + Gk * Hk)⁻¹ * Gk * (X - Hk) = (1 + Gk * Hk)⁻¹ * (1 + Gk * X) := by
    calc 1 + (1 + Gk * Hk)⁻¹ * Gk * (X - Hk)
        = (1 + Gk * Hk)⁻¹ * (1 + Gk * Hk) + (1 + Gk * Hk)⁻¹ * (Gk * (X - Hk)) := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huGH),
            Matrix.mul_assoc]
      _ = (1 + Gk * Hk)⁻¹ * ((1 + Gk * Hk) + Gk * (X - Hk)) := by rw [← Matrix.mul_add]
      _ = (1 + Gk * Hk)⁻¹ * (1 + Gk * X) := by rw [hadd_GX]
  have hMk_eq1 : X + X * Gk * X = (1 + X * Gk) * X := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hMk_eq2 : X + X * Gk * X = X * (1 + Gk * X) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hX_Ak : X * Ak = (X + X * Gk * X) * P := by
    rw [hA, ← Matrix.mul_assoc, hMk_eq2]
  have hAT_X : Akᵀ * X = Pᵀ * (X + X * Gk * X) := by
    rw [hAT, Matrix.mul_assoc, hMk_eq1]
  refine ⟨?_, ?_⟩
  · have hmul : Ak * (1 + (1 + Gk * Hk)⁻¹ * Gk * (X - Hk)) * P =
        (1 + sdaNextG Ak Gk Hk * X) * (P * P) := by
      calc Ak * (1 + (1 + Gk * Hk)⁻¹ * Gk * (X - Hk)) * P
          = Ak * P + Ak * (1 + Gk * Hk)⁻¹ * Gk * (X - Hk) * P := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = (1 + Gk * X) * (P * P) +
              Ak * (1 + Gk * Hk)⁻¹ * Gk * (Pᵀ * (1 + X * Gk) * X * P) * P := by
            rw [hA, hXH, hMk_eq1]
            simp only [Matrix.mul_assoc]
        _ = (1 + Gk * X) * (P * P) +
              (Ak * (1 + Gk * Hk)⁻¹ * Gk * Akᵀ * X) * (P * P) := by
            rw [hAT]
            simp only [Matrix.mul_assoc]
        _ = (1 + (Gk + Ak * (1 + Gk * Hk)⁻¹ * Gk * Akᵀ) * X) * (P * P) := by
            simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, add_assoc]
        _ = (1 + sdaNextG Ak Gk Hk * X) * (P * P) := by rw [sdaNextG_apply]
    calc sdaNextA Ak Gk Hk
        = Ak * (1 + Gk * Hk)⁻¹ * ((1 + Gk * X) * P) := by rw [sdaNextA_apply, ← hA]
      _ = Ak * ((1 + Gk * Hk)⁻¹ * (1 + Gk * X)) * P := by simp only [Matrix.mul_assoc]
      _ = Ak * (1 + (1 + Gk * Hk)⁻¹ * Gk * (X - Hk)) * P := by rw [hinv_GX]
      _ = (1 + sdaNextG Ak Gk Hk * X) * (P * P) := hmul
  · have hdiff_mid :
        X * (1 + Gk * X)⁻¹ - (1 + Hk * Gk)⁻¹ * Hk =
          (1 + Hk * Gk)⁻¹ * (X - Hk) * (1 + Gk * X)⁻¹ := by
      have hsub : (1 + Hk * Gk) * X - Hk * (1 + Gk * X) = X - Hk := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      calc X * (1 + Gk * X)⁻¹ - (1 + Hk * Gk)⁻¹ * Hk
          = (1 + Hk * Gk)⁻¹ * (1 + Hk * Gk) * X * (1 + Gk * X)⁻¹ -
              (1 + Hk * Gk)⁻¹ * Hk * ((1 + Gk * X) * (1 + Gk * X)⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huHG),
              Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huGX),
              Matrix.one_mul, Matrix.mul_one]
        _ = (1 + Hk * Gk)⁻¹ * ((1 + Hk * Gk) * X - Hk * (1 + Gk * X)) * (1 + Gk * X)⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (1 + Hk * Gk)⁻¹ * (X - Hk) * (1 + Gk * X)⁻¹ := by rw [hsub]
    have hconj_mid :
        (X + X * Gk * X) - (1 + X * Gk) * Hk * (1 + Gk * Hk)⁻¹ * (1 + Gk * X) =
          (X - Hk) + (X - Hk) * (1 + Gk * Hk)⁻¹ * Gk * (X - Hk) := by
      calc (X + X * Gk * X) - (1 + X * Gk) * Hk * (1 + Gk * Hk)⁻¹ * (1 + Gk * X)
          = (1 + X * Gk) * (X * (1 + Gk * X)⁻¹ - Hk * (1 + Gk * Hk)⁻¹) * (1 + Gk * X) := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
            simp only [Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huGX),
              Matrix.mul_one, ← hMk_eq1]
        _ = (1 + X * Gk) * ((1 + Hk * Gk)⁻¹ * (X - Hk) * (1 + Gk * X)⁻¹) * (1 + Gk * X) := by
            rw [hHcomm, hdiff_mid]
        _ = (1 + X * Gk) * (1 + Hk * Gk)⁻¹ * (X - Hk) := by
            simp only [Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huGX),
              Matrix.mul_one]
        _ = ((1 + Hk * Gk) + (X - Hk) * Gk) * (1 + Hk * Gk)⁻¹ * (X - Hk) := by
            rw [hadd_XG]
        _ = (1 + (X - Hk) * Gk * (1 + Hk * Gk)⁻¹) * (X - Hk) := by
            rw [Matrix.add_mul,
              Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huHG)]
        _ = (X - Hk) + (X - Hk) * (1 + Gk * Hk)⁻¹ * Gk * (X - Hk) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (X - Hk) Gk _, ← hGcomm]
            simp only [Matrix.mul_assoc]
    calc X - sdaNextH Ak Gk Hk
        = (X - Hk) - Akᵀ * Hk * (1 + Gk * Hk)⁻¹ * Ak := by
          rw [sdaNextH_apply]; abel
      _ = Pᵀ * (X + X * Gk * X) * P -
            Pᵀ * ((1 + X * Gk) * Hk * (1 + Gk * Hk)⁻¹ * (1 + Gk * X)) * P := by
          rw [hXH, hAT, hA]
          simp only [Matrix.mul_assoc]
      _ = Pᵀ * ((X + X * Gk * X) - (1 + X * Gk) * Hk * (1 + Gk * Hk)⁻¹ * (1 + Gk * X)) * P := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Pᵀ * ((X - Hk) + (X - Hk) * (1 + Gk * Hk)⁻¹ * Gk * (X - Hk)) * P := by
          rw [hconj_mid]
      _ = Pᵀ * (Pᵀ * (X + X * Gk * X) * P) * P +
            Pᵀ * (Pᵀ * (X + X * Gk * X) * P) * (1 + Gk * Hk)⁻¹ * Gk *
              (Pᵀ * (X + X * Gk * X) * P) * P := by
          rw [hXH]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (Pᵀ * Pᵀ) * (X + X * Gk * X) * (P * P) +
            (Pᵀ * Pᵀ) * (X * (Ak * (1 + Gk * Hk)⁻¹ * Gk * Akᵀ) * X) * (P * P) := by
          have hL : Pᵀ * (Pᵀ * (X + X * Gk * X) * P) * P =
              (Pᵀ * Pᵀ) * (X + X * Gk * X) * (P * P) := by
            simp only [Matrix.mul_assoc]
          have hR : Pᵀ * (Pᵀ * (X + X * Gk * X) * P) * (1 + Gk * Hk)⁻¹ * Gk *
                (Pᵀ * (X + X * Gk * X) * P) * P =
              (Pᵀ * Pᵀ) * (X * (Ak * (1 + Gk * Hk)⁻¹ * Gk * Akᵀ) * X) * (P * P) := by
            have hleft : Pᵀ * (X + X * Gk * X) * P = Pᵀ * (X * Ak) := by
              rw [Matrix.mul_assoc Pᵀ, hX_Ak, Matrix.mul_assoc]
            have hright : Pᵀ * (X + X * Gk * X) * P = (Akᵀ * X) * P := by
              rw [hAT_X]
            calc Pᵀ * (Pᵀ * (X + X * Gk * X) * P) * (1 + Gk * Hk)⁻¹ * Gk *
                  (Pᵀ * (X + X * Gk * X) * P) * P
                = Pᵀ * (Pᵀ * (X * Ak)) * (1 + Gk * Hk)⁻¹ * Gk * ((Akᵀ * X) * P) * P := by
                  nth_rw 1 [hleft]
                  rw [hright]
              _ = (Pᵀ * Pᵀ) * (X * (Ak * (1 + Gk * Hk)⁻¹ * Gk * Akᵀ) * X) * (P * P) := by
                  simp only [Matrix.mul_assoc]
          rw [hL, hR]
      _ = (Pᵀ * Pᵀ) * (X + X * (Gk + Ak * (1 + Gk * Hk)⁻¹ * Gk * Akᵀ) * X) * (P * P) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
      _ = (Pᵀ * Pᵀ) * (X + X * sdaNextG Ak Gk Hk * X) * (P * P) := by rw [sdaNextG_apply]

/-- Primal Lin–Xu inductive invariants for any positive semidefinite DARE solution `X`:
for all `k : ℕ`, `A_k = (1 + G_k * X) * S ^ (2 ^ k)`, `X - H_k = (Sᵀ) ^ (2 ^ k) * (X + X * G_k
* X) * S ^ (2 ^ k)`, and `H ≤ H_k ≤ H_{k+1} ≤ X`. -/
theorem linXu_primal_induction {A G H X : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosSemidef)
    (hdare : IsDareSolution A G H X) (k : ℕ) :
    let s := sdaSeq A G H k
    let S := sdaClosedLoopS A G X
    s.1 = (1 + s.2.1 * X) * S ^ (2 ^ k) ∧
      X - s.2.2 = (Sᵀ) ^ (2 ^ k) * (X + X * s.2.1 * X) * S ^ (2 ^ k) ∧
      (s.2.2 - H).PosSemidef ∧
      ((sdaSeq A G H (k + 1)).2.2 - s.2.2).PosSemidef ∧
      (X - s.2.2).PosSemidef := by
  have hmain : ∀ m : ℕ,
      (sdaSeq A G H m).1 = (1 + (sdaSeq A G H m).2.1 * X) * (sdaClosedLoopS A G X) ^ (2 ^ m) ∧
      X - (sdaSeq A G H m).2.2 =
        ((sdaClosedLoopS A G X)ᵀ) ^ (2 ^ m) * (X + X * (sdaSeq A G H m).2.1 * X) *
          (sdaClosedLoopS A G X) ^ (2 ^ m) ∧
      ((sdaSeq A G H m).2.2 - H).PosSemidef := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [sdaSeq_zero, pow_zero, pow_one, sdaClosedLoopS_apply, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hdare.1), Matrix.one_mul]
      · simpa only [sdaSeq_zero, pow_zero, pow_one] using dare_step_X_sub_H hG hX hdare
      · simpa only [sdaSeq_zero, sub_self] using Matrix.PosSemidef.zero
    | succ m ih =>
      rcases ih with ⟨ihA, ihXH, ihH⟩
      have hpsd := sdaSeq_posSemidef A hG hH m
      rw [← Matrix.transpose_pow] at ihXH
      have hstep := linXu_inductive_step hpsd.1 hpsd.2.1 hX ihA ihXH
      have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      have hpowS : (sdaClosedLoopS A G X) ^ (2 ^ (m + 1)) =
          (sdaClosedLoopS A G X) ^ (2 ^ m) * (sdaClosedLoopS A G X) ^ (2 ^ m) := by
        rw [hp, pow_add]
      have hpowST : ((sdaClosedLoopS A G X)ᵀ) ^ (2 ^ (m + 1)) =
          ((sdaClosedLoopS A G X) ^ (2 ^ m))ᵀ * ((sdaClosedLoopS A G X) ^ (2 ^ m))ᵀ := by
        rw [hp, pow_add, Matrix.transpose_pow]
      have hH_step :
          ((sdaSeq A G H (m + 1)).2.2 - (sdaSeq A G H m).2.2).PosSemidef := by
        rw [sdaSeq_succ]
        dsimp only
        rw [sdaNextH_apply, add_sub_cancel_left, Matrix.mul_assoc (sdaSeq A G H m).1ᵀ _ _]
        have hmid := (posSemidef_mul_inv_one_add_mul hpsd.1 hpsd.2.1).conjTranspose_mul_mul_same
          (sdaSeq A G H m).1
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hmid
      refine ⟨?_, ?_, ?_⟩
      · rw [sdaSeq_succ, hpowS]
        exact hstep.1
      · rw [sdaSeq_succ, hpowS, hpowST]
        exact hstep.2
      · have hsplit : (sdaSeq A G H (m + 1)).2.2 - H =
            ((sdaSeq A G H (m + 1)).2.2 - (sdaSeq A G H m).2.2) +
              ((sdaSeq A G H m).2.2 - H) := by abel
        rw [hsplit]
        exact hH_step.add ihH
  rcases hmain k with ⟨hA, hXH, hH0⟩
  have hpsd := sdaSeq_posSemidef A hG hH k
  have hH_succ : ((sdaSeq A G H (k + 1)).2.2 - (sdaSeq A G H k).2.2).PosSemidef := by
    rw [sdaSeq_succ]
    dsimp only
    rw [sdaNextH_apply, add_sub_cancel_left, Matrix.mul_assoc (sdaSeq A G H k).1ᵀ _ _]
    have hmid := (posSemidef_mul_inv_one_add_mul hpsd.1 hpsd.2.1).conjTranspose_mul_mul_same
      (sdaSeq A G H k).1
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hmid
  have hX_sub_Hk : (X - (sdaSeq A G H k).2.2).PosSemidef := by
    rw [hXH]
    have hmid : (X + X * (sdaSeq A G H k).2.1 * X).PosSemidef := by
      refine hX.add ?_
      have hXsym : Xᴴ = X := hX.isHermitian.eq
      have hXGX := hpsd.1.conjTranspose_mul_mul_same X
      simpa only [hXsym, Matrix.mul_assoc] using hXGX
    have hconj := hmid.conjTranspose_mul_mul_same ((sdaClosedLoopS A G X) ^ (2 ^ k))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow,
      Matrix.mul_assoc] using hconj
  exact ⟨hA, hXH, hH0, hH_succ, hX_sub_Hk⟩

/-- **Lin–Xu Convergence Theorem**: given `G, H ≥ 0` and `X, Y > 0` solving the DARE and dual
DARE, with `S = (I + G X)⁻¹ A` and `T = (I + H Y)⁻¹ Aᵀ`, the SDA sequence `(A_k, G_k, H_k) =
sdaSeq A G H k` satisfies:
1. `A_k = (1 + G_k * X) * S ^ (2 ^ k)` and `A_kᵀ = (1 + H_k * Y) * T ^ (2 ^ k)`.
2. `H ≤ H_k ≤ H_{k+1} ≤ X` and `X - H_k = (Sᵀ)^(2^k) * (X + X * G_k * X) * S^(2^k) ≤ (Sᵀ)^(2^k)
   * (X + X * Y * X) * S^(2^k)`.
3. `G ≤ G_k ≤ G_{k+1} ≤ Y` and `Y - G_k = (Tᵀ)^(2^k) * (Y + Y * H_k * Y) * T^(2^k) ≤ (Tᵀ)^(2^k)
   * (Y + Y * X * Y) * T^(2^k)`. -/
theorem linXu_theorem21 {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y) (k : ℕ) :
    let s := sdaSeq A G H k
    let s1 := sdaSeq A G H (k + 1)
    let S := sdaClosedLoopS A G X
    let T := sdaClosedLoopT A H Y
    (s.1 = (1 + s.2.1 * X) * S ^ (2 ^ k) ∧
      s.1ᵀ = (1 + s.2.2 * Y) * T ^ (2 ^ k)) ∧
    ((s.2.2 - H).PosSemidef ∧ (s1.2.2 - s.2.2).PosSemidef ∧ (X - s.2.2).PosSemidef ∧
      X - s.2.2 = (Sᵀ) ^ (2 ^ k) * (X + X * s.2.1 * X) * S ^ (2 ^ k) ∧
      ((Sᵀ) ^ (2 ^ k) * (X + X * Y * X) * S ^ (2 ^ k) - (X - s.2.2)).PosSemidef) ∧
    ((s.2.1 - G).PosSemidef ∧ (s1.2.1 - s.2.1).PosSemidef ∧ (Y - s.2.1).PosSemidef ∧
      Y - s.2.1 = (Tᵀ) ^ (2 ^ k) * (Y + Y * s.2.2 * Y) * T ^ (2 ^ k) ∧
      ((Tᵀ) ^ (2 ^ k) * (Y + Y * X * Y) * T ^ (2 ^ k) - (Y - s.2.1)).PosSemidef) := by
  have hprimal := linXu_primal_induction hG hH hX.posSemidef hdare k
  have hdual_sol : IsDareSolution Aᵀ H G Y := hdual
  have hdual_ind := linXu_primal_induction hH hG hY.posSemidef hdual_sol k
  have hswap := sdaSeq_transpose_swap A hG hH k
  have hswap1 := sdaSeq_transpose_swap A hG hH (k + 1)
  have hT : sdaClosedLoopS Aᵀ H Y = sdaClosedLoopT A H Y := rfl
  rcases hprimal with ⟨hA, hXH, hH0, hH1, hHX⟩
  rcases hdual_ind with ⟨hAT, hYG, hG0, hG1, hGY⟩
  rw [hswap] at hAT hYG hG0 hG1 hGY
  rw [hswap1] at hG1
  rw [hT] at hAT hYG
  dsimp only at hAT hYG hG0 hG1 hGY
  have hupper_H : ((sdaClosedLoopS A G X)ᵀ ^ (2 ^ k) * (X + X * Y * X) *
      (sdaClosedLoopS A G X) ^ (2 ^ k) - (X - (sdaSeq A G H k).2.2)).PosSemidef := by
    rw [hXH]
    have hXsym : Xᴴ = X := hX.posSemidef.isHermitian.eq
    have hdiff : (X + X * Y * X) - (X + X * (sdaSeq A G H k).2.1 * X) =
        Xᴴ * (Y - (sdaSeq A G H k).2.1) * X := by
      rw [hXsym, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hmid : ((X + X * Y * X) - (X + X * (sdaSeq A G H k).2.1 * X)).PosSemidef := by
      rw [hdiff]
      exact hGY.conjTranspose_mul_mul_same X
    have hconj := hmid.conjTranspose_mul_mul_same ((sdaClosedLoopS A G X) ^ (2 ^ k))
    have heq : (sdaClosedLoopS A G X)ᵀ ^ (2 ^ k) * (X + X * Y * X) *
          (sdaClosedLoopS A G X) ^ (2 ^ k) -
        (sdaClosedLoopS A G X)ᵀ ^ (2 ^ k) * (X + X * (sdaSeq A G H k).2.1 * X) *
          (sdaClosedLoopS A G X) ^ (2 ^ k) =
        ((sdaClosedLoopS A G X) ^ (2 ^ k))ᴴ *
          ((X + X * Y * X) - (X + X * (sdaSeq A G H k).2.1 * X)) *
          ((sdaClosedLoopS A G X) ^ (2 ^ k)) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow, Matrix.mul_sub,
        Matrix.sub_mul]
    rw [heq]
    exact hconj
  have hupper_G : ((sdaClosedLoopT A H Y)ᵀ ^ (2 ^ k) * (Y + Y * X * Y) *
      (sdaClosedLoopT A H Y) ^ (2 ^ k) - (Y - (sdaSeq A G H k).2.1)).PosSemidef := by
    rw [hYG]
    have hYsym : Yᴴ = Y := hY.posSemidef.isHermitian.eq
    have hdiff : (Y + Y * X * Y) - (Y + Y * (sdaSeq A G H k).2.2 * Y) =
        Yᴴ * (X - (sdaSeq A G H k).2.2) * Y := by
      rw [hYsym, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hmid : ((Y + Y * X * Y) - (Y + Y * (sdaSeq A G H k).2.2 * Y)).PosSemidef := by
      rw [hdiff]
      exact hHX.conjTranspose_mul_mul_same Y
    have hconj := hmid.conjTranspose_mul_mul_same ((sdaClosedLoopT A H Y) ^ (2 ^ k))
    have heq : (sdaClosedLoopT A H Y)ᵀ ^ (2 ^ k) * (Y + Y * X * Y) *
          (sdaClosedLoopT A H Y) ^ (2 ^ k) -
        (sdaClosedLoopT A H Y)ᵀ ^ (2 ^ k) * (Y + Y * (sdaSeq A G H k).2.2 * Y) *
          (sdaClosedLoopT A H Y) ^ (2 ^ k) =
        ((sdaClosedLoopT A H Y) ^ (2 ^ k))ᴴ *
          ((Y + Y * X * Y) - (Y + Y * (sdaSeq A G H k).2.2 * Y)) *
          ((sdaClosedLoopT A H Y) ^ (2 ^ k)) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow, Matrix.mul_sub,
        Matrix.sub_mul]
    rw [heq]
    exact hconj
  exact ⟨⟨hA, hAT⟩, ⟨hH0, hH1, hHX, hXH, hupper_H⟩, ⟨hG0, hG1, hGY, hYG, hupper_G⟩⟩

/-- Closed-loop power representation `A_k = (1 + G_k * X) * S ^ (2 ^ k)` for SDA iterates. -/
theorem linXu_item1 {A G H X : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef)
    (hdare : IsDareSolution A G H X) (k : ℕ) :
    (sdaSeq A G H k).1 = (1 + (sdaSeq A G H k).2.1 * X) * (sdaClosedLoopS A G X) ^ (2 ^ k) :=
  (linXu_primal_induction hG hH hX.posSemidef hdare k).1

/-- Monotonicity and closed-form error representation for `H_k` under DARE/dual-DARE hypotheses. -/
theorem linXu_item2 {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y) (k : ℕ) :
    ((sdaSeq A G H k).2.2 - H).PosSemidef ∧
      ((sdaSeq A G H (k + 1)).2.2 - (sdaSeq A G H k).2.2).PosSemidef ∧
      (X - (sdaSeq A G H k).2.2).PosSemidef ∧
      X - (sdaSeq A G H k).2.2 =
        (sdaClosedLoopS A G X)ᵀ ^ (2 ^ k) * (X + X * (sdaSeq A G H k).2.1 * X) *
          (sdaClosedLoopS A G X) ^ (2 ^ k) ∧
      ((sdaClosedLoopS A G X)ᵀ ^ (2 ^ k) * (X + X * Y * X) *
          (sdaClosedLoopS A G X) ^ (2 ^ k) - (X - (sdaSeq A G H k).2.2)).PosSemidef :=
  (linXu_theorem21 hG hH hX hY hdare hdual k).2.1

/-- Monotonicity and closed-form error representation for `G_k` under DARE/dual-DARE hypotheses. -/
theorem linXu_item3 {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y) (k : ℕ) :
    ((sdaSeq A G H k).2.1 - G).PosSemidef ∧
      ((sdaSeq A G H (k + 1)).2.1 - (sdaSeq A G H k).2.1).PosSemidef ∧
      (Y - (sdaSeq A G H k).2.1).PosSemidef ∧
      Y - (sdaSeq A G H k).2.1 =
        (sdaClosedLoopT A H Y)ᵀ ^ (2 ^ k) * (Y + Y * (sdaSeq A G H k).2.2 * Y) *
          (sdaClosedLoopT A H Y) ^ (2 ^ k) ∧
      ((sdaClosedLoopT A H Y)ᵀ ^ (2 ^ k) * (Y + Y * X * Y) *
          (sdaClosedLoopT A H Y) ^ (2 ^ k) - (Y - (sdaSeq A G H k).2.1)).PosSemidef :=
  (linXu_theorem21 hG hH hX hY hdare hdual k).2.2

/-- Entrywise Loewner monotone convergence of `H_k` to `Matrix.loewnerLim (fun k ↦ (sdaSeq A G H
k).2.2)`, bounded above by `X` in Loewner order. -/
theorem tendsto_sdaSeq_H_loewnerLim {A G H X : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef)
    (hdare : IsDareSolution A G H X) :
    Tendsto (fun k ↦ (sdaSeq A G H k).2.2) atTop
      (𝓝 (Matrix.loewnerLim fun k ↦ (sdaSeq A G H k).2.2)) ∧
      (X - Matrix.loewnerLim fun k ↦ (sdaSeq A G H k).2.2).PosSemidef := by
  have hmono : ∀ k, ((sdaSeq A G H (k + 1)).2.2 - (sdaSeq A G H k).2.2).PosSemidef := fun k ↦
    (linXu_primal_induction hG hH hX.posSemidef hdare k).2.2.2.1
  have hbdd : ∀ k, (X - (sdaSeq A G H k).2.2).PosSemidef := fun k ↦
    (linXu_primal_induction hG hH hX.posSemidef hdare k).2.2.2.2
  exact ⟨Matrix.tendsto_loewnerLim hmono hbdd, Matrix.posSemidef_sub_loewnerLim hmono hbdd⟩

/-- Entrywise Loewner monotone convergence of `G_k` to `Matrix.loewnerLim (fun k ↦ (sdaSeq A G H
k).2.1)`, bounded above by `Y` in Loewner order. -/
theorem tendsto_sdaSeq_G_loewnerLim {A G H Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hY : Y.PosDef)
    (hdual : IsDualDareSolution A G H Y) :
    Tendsto (fun k ↦ (sdaSeq A G H k).2.1) atTop
      (𝓝 (Matrix.loewnerLim fun k ↦ (sdaSeq A G H k).2.1)) ∧
      (Y - Matrix.loewnerLim fun k ↦ (sdaSeq A G H k).2.1).PosSemidef := by
  have hmono : ∀ k, ((sdaSeq A G H (k + 1)).2.1 - (sdaSeq A G H k).2.1).PosSemidef := fun k ↦ by
    have hpr := (linXu_primal_induction hH hG hY.posSemidef hdual k).2.2.2.1
    change ((sdaSeq Aᵀ H G (k + 1)).2.2 - (sdaSeq Aᵀ H G k).2.2).PosSemidef at hpr
    rw [sdaSeq_transpose_swap A hG hH k, sdaSeq_transpose_swap A hG hH (k + 1)] at hpr
    exact hpr
  have hbdd : ∀ k, (Y - (sdaSeq A G H k).2.1).PosSemidef := fun k ↦ by
    have hpr := (linXu_primal_induction hH hG hY.posSemidef hdual k).2.2.2.2
    change (Y - (sdaSeq Aᵀ H G k).2.2).PosSemidef at hpr
    rw [sdaSeq_transpose_swap A hG hH k] at hpr
    exact hpr
  exact ⟨Matrix.tendsto_loewnerLim hmono hbdd, Matrix.posSemidef_sub_loewnerLim hmono hbdd⟩

end LinXuTheorem

/-! ### 3. Operator-Norm Bounds, Gelfand Contraction & Repaired Corollary 2.2 -/

section RepairedCorollary22

variable {N : ℕ}

private theorem l1OpNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).l1OpNorm ≤ A.l1OpNorm + B.l1OpNorm := by
  rw [Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum]
  norm_cast
  refine Finset.sup_le fun j _ ↦ ?_
  calc ∑ i : Fin m, ‖(A + B) i j‖₊
      ≤ ∑ i : Fin m, (‖A i j‖₊ + ‖B i j‖₊) :=
        Finset.sum_le_sum fun i _ ↦ nnNorm_add_le (A i j) (B i j)
    _ = (∑ i : Fin m, ‖A i j‖₊) + ∑ i : Fin m, ‖B i j‖₊ := Finset.sum_add_distrib
    _ ≤ (Finset.univ.sup fun c : Fin n ↦ ∑ i : Fin m, ‖A i c‖₊) +
          (Finset.univ.sup fun c : Fin n ↦ ∑ i : Fin m, ‖B i c‖₊) :=
        add_le_add
          (Finset.le_sup (f := fun c : Fin n ↦ ∑ i : Fin m, ‖A i c‖₊) (Finset.mem_univ j))
          (Finset.le_sup (f := fun c : Fin n ↦ ∑ i : Fin m, ‖B i c‖₊) (Finset.mem_univ j))

private theorem l1OpNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (-A).l1OpNorm = A.l1OpNorm := by
  simp only [Matrix.l1OpNorm_eq_sup_sum, Matrix.neg_apply, nnNorm_neg]

private theorem l1OpNorm_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).l1OpNorm ≤ A.l1OpNorm + B.l1OpNorm := by
  rw [sub_eq_add_neg]
  exact (l1OpNorm_add_le A (-B)).trans_eq (by rw [l1OpNorm_neg])

private theorem l1OpNorm_sub_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B).l1OpNorm = (B - A).l1OpNorm := by
  rw [← neg_sub B A, l1OpNorm_neg]

private theorem l1OpNorm_one_le : (1 : Matrix (Fin N) (Fin N) ℝ).l1OpNorm ≤ 1 := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  norm_cast
  refine Finset.sup_le fun j _ ↦ ?_
  rw [Fintype.sum_eq_single j (fun i hij ↦ by simp [Matrix.one_apply_ne hij])]
  simp [Matrix.one_apply_eq]

private theorem abs_apply_le_l1OpNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ M.l1OpNorm := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have h1 : ‖M i j‖₊ ≤ ∑ i' : Fin m, ‖M i' j‖₊ :=
    Finset.single_le_sum (f := fun i' : Fin m ↦ ‖M i' j‖₊)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have h2 : (∑ i' : Fin m, ‖M i' j‖₊) ≤
      Finset.univ.sup fun c : Fin n ↦ ∑ i' : Fin m, ‖M i' c‖₊ :=
    Finset.le_sup (f := fun c : Fin n ↦ ∑ i' : Fin m, ‖M i' c‖₊) (Finset.mem_univ j)
  simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (h1.trans h2)

private theorem tendsto_zero_of_l1OpNorm_tendsto_zero {m n : ℕ}
    {f : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hf : Tendsto (fun k ↦ (f k).l1OpNorm) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  change Tendsto f atTop (𝓝 (fun _ _ ↦ (0 : ℝ)))
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  refine squeeze_zero_norm' ?_ hf
  filter_upwards with k
  simpa only [Real.norm_eq_abs] using abs_apply_le_l1OpNorm (f k) i j

private theorem tendsto_of_l1OpNorm_sub_tendsto_zero {m n : ℕ}
    {f : ℕ → Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}
    (hf : Tendsto (fun k ↦ (f k - L).l1OpNorm) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 L) := by
  have h0 : Tendsto (fun k ↦ f k - L) atTop (𝓝 0) := tendsto_zero_of_l1OpNorm_tendsto_zero hf
  have hadd : Tendsto (fun k ↦ (f k - L) + L) atTop (𝓝 (0 + L)) :=
    h0.add tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hadd

private theorem posSemidef_quad_pm {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (i j : Fin N) : 0 ≤ M i i + 2 * M i j + M j j ∧ 0 ≤ M i i - 2 * M i j + M j j := by
  have hsym : M j i = M i j := by
    simpa only [star_trivial] using (hM.isHermitian.apply j i).symm
  let vp : Fin N → ℝ := fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0)
  let vm : Fin N → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hvp : vp ⬝ᵥ (M *ᵥ vp) = M i i + 2 * M i j + M j j := by
    simp only [dotProduct, Matrix.mulVec, vp]
    simp only [add_mul, mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith [hsym]
  have hvm : vm ⬝ᵥ (M *ᵥ vm) = M i i - 2 * M i j + M j j := by
    simp only [dotProduct, Matrix.mulVec, vm]
    simp only [sub_mul, mul_sub, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith [hsym]
  have hp := hM.dotProduct_mulVec_nonneg vp
  have hm := hM.dotProduct_mulVec_nonneg vm
  simp only [star_trivial] at hp hm
  rw [hvp] at hp
  rw [hvm] at hm
  exact ⟨hp, hm⟩

private theorem l1OpNorm_le_of_posSemidef_loewner_le {M B : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) (hBM : (B - M).PosSemidef) :
    M.l1OpNorm ≤ (N : ℝ) * B.l1OpNorm := by
  have hentry : ∀ i j : Fin N, |M i j| ≤ B.l1OpNorm := fun i j ↦ by
    have hdiag_i : M i i ≤ B.l1OpNorm := by
      have h0 : 0 ≤ (B - M) i i := hBM.diag_nonneg
      rw [Matrix.sub_apply] at h0
      linarith [le_abs_self (B i i), abs_apply_le_l1OpNorm B i i]
    have hdiag_j : M j j ≤ B.l1OpNorm := by
      have h0 : 0 ≤ (B - M) j j := hBM.diag_nonneg
      rw [Matrix.sub_apply] at h0
      linarith [le_abs_self (B j j), abs_apply_le_l1OpNorm B j j]
    rcases posSemidef_quad_pm hM i j with ⟨hp, hm⟩
    have habs : |M i j| ≤ (M i i + M j j) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hcol : ∀ j : Fin N, ((∑ i : Fin N, ‖M i j‖₊ : NNReal) : ℝ) ≤ (N : ℝ) * B.l1OpNorm := by
    intro j
    rw [NNReal.coe_sum]
    calc ∑ i : Fin N, (‖M i j‖₊ : ℝ)
        = ∑ i : Fin N, |M i j| := by simp only [coe_nnNorm, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin N, B.l1OpNorm := Finset.sum_le_sum fun i _ ↦ hentry i j
      _ = (N : ℝ) * B.l1OpNorm := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsup : ((Finset.univ.sup fun j : Fin N ↦ ∑ i : Fin N, ‖M i j‖₊ : NNReal) : ℝ) ≤
      (N : ℝ) * B.l1OpNorm := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N)) hne
        (fun j : Fin N ↦ ∑ i : Fin N, ‖M i j‖₊)
      rw [hj₀]
      exact hcol j₀
  exact hsup

/-- Explicit $\ell^1$ operator-norm bound for `A_k` using `A_k = (1 + G_k X) S^{2^k}` and
`0 ≤ G_k ≤ Y`. -/
theorem sdaSeq_A_l1OpNorm_le {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y) (k : ℕ) :
    (sdaSeq A G H k).1.l1OpNorm ≤
      (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm) * ((sdaClosedLoopS A G X) ^ (2 ^ k)).l1OpNorm := by
  have h1 := (linXu_theorem21 hG hH hX hY hdare hdual k).1.1
  have h3 := (linXu_theorem21 hG hH hX hY hdare hdual k).2.2
  have hpsd := sdaSeq_posSemidef A hG hH k
  have hGk_le : (sdaSeq A G H k).2.1.l1OpNorm ≤ (N : ℝ) * Y.l1OpNorm :=
    l1OpNorm_le_of_posSemidef_loewner_le hpsd.1 h3.2.2.1
  have hmul := Matrix.l1OpNorm_mul_le (1 + (sdaSeq A G H k).2.1 * X)
    ((sdaClosedLoopS A G X) ^ (2 ^ k))
  rw [← h1] at hmul
  have hfac : (1 + (sdaSeq A G H k).2.1 * X).l1OpNorm ≤ 1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm := by
    calc (1 + (sdaSeq A G H k).2.1 * X).l1OpNorm
        ≤ (1 : Matrix (Fin N) (Fin N) ℝ).l1OpNorm +
            ((sdaSeq A G H k).2.1 * X).l1OpNorm := l1OpNorm_add_le _ _
      _ ≤ 1 + (sdaSeq A G H k).2.1.l1OpNorm * X.l1OpNorm :=
          add_le_add l1OpNorm_one_le (Matrix.l1OpNorm_mul_le _ _)
      _ ≤ 1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm := by
          gcongr; exact X.l1OpNorm_nonneg
  exact hmul.trans (mul_le_mul_of_nonneg_right hfac (Matrix.l1OpNorm_nonneg _))

/-- Explicit quadratic $\ell^1$ operator-norm bound for `X - H_k` in terms of `S ^ (2 ^ k)`. -/
theorem sdaSeq_X_sub_H_l1OpNorm_le {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y) (k : ℕ) :
    (X - (sdaSeq A G H k).2.2).l1OpNorm ≤
      X.l1OpNorm * (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm) *
        ((sdaClosedLoopS A G X) ^ (2 ^ k)).linftyOpNorm *
        ((sdaClosedLoopS A G X) ^ (2 ^ k)).l1OpNorm := by
  have h2 := (linXu_theorem21 hG hH hX hY hdare hdual k).2.1
  have h3 := (linXu_theorem21 hG hH hX hY hdare hdual k).2.2
  have hpsd := sdaSeq_posSemidef A hG hH k
  have hGk_le : (sdaSeq A G H k).2.1.l1OpNorm ≤ (N : ℝ) * Y.l1OpNorm :=
    l1OpNorm_le_of_posSemidef_loewner_le hpsd.1 h3.2.2.1
  have hmid : (X + X * (sdaSeq A G H k).2.1 * X).l1OpNorm ≤
      X.l1OpNorm * (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm) := by
    have hfac : X + X * (sdaSeq A G H k).2.1 * X = X * (1 + (sdaSeq A G H k).2.1 * X) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    rw [hfac]
    refine (Matrix.l1OpNorm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ X.l1OpNorm_nonneg
    calc (1 + (sdaSeq A G H k).2.1 * X).l1OpNorm
        ≤ (1 : Matrix (Fin N) (Fin N) ℝ).l1OpNorm + ((sdaSeq A G H k).2.1 * X).l1OpNorm :=
          l1OpNorm_add_le _ _
      _ ≤ 1 + (sdaSeq A G H k).2.1.l1OpNorm * X.l1OpNorm :=
          add_le_add l1OpNorm_one_le (Matrix.l1OpNorm_mul_le _ _)
      _ ≤ 1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm := by gcongr; exact X.l1OpNorm_nonneg
  have hmul : (X - (sdaSeq A G H k).2.2).l1OpNorm ≤
      ((sdaClosedLoopS A G X) ^ (2 ^ k)).linftyOpNorm *
        (X + X * (sdaSeq A G H k).2.1 * X).l1OpNorm *
        ((sdaClosedLoopS A G X) ^ (2 ^ k)).l1OpNorm := by
    rw [h2.2.2.2.1, ← Matrix.transpose_pow]
    have h1 := Matrix.l1OpNorm_mul_le
      (((sdaClosedLoopS A G X) ^ (2 ^ k))ᵀ * (X + X * (sdaSeq A G H k).2.1 * X))
      ((sdaClosedLoopS A G X) ^ (2 ^ k))
    have h2' := Matrix.l1OpNorm_mul_le ((sdaClosedLoopS A G X) ^ (2 ^ k))ᵀ
      (X + X * (sdaSeq A G H k).2.1 * X)
    rw [Matrix.l1OpNorm_transpose] at h2'
    exact h1.trans (mul_le_mul_of_nonneg_right h2' (Matrix.l1OpNorm_nonneg _))
  calc (X - (sdaSeq A G H k).2.2).l1OpNorm
      ≤ ((sdaClosedLoopS A G X) ^ (2 ^ k)).linftyOpNorm *
          (X + X * (sdaSeq A G H k).2.1 * X).l1OpNorm *
          ((sdaClosedLoopS A G X) ^ (2 ^ k)).l1OpNorm := hmul
    _ ≤ ((sdaClosedLoopS A G X) ^ (2 ^ k)).linftyOpNorm *
          (X.l1OpNorm * (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm)) *
          ((sdaClosedLoopS A G X) ^ (2 ^ k)).l1OpNorm := by
        gcongr
        · exact Matrix.linftyOpNorm_nonneg _
        · exact Matrix.l1OpNorm_nonneg _
    _ = X.l1OpNorm * (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm) *
          ((sdaClosedLoopS A G X) ^ (2 ^ k)).linftyOpNorm *
          ((sdaClosedLoopS A G X) ^ (2 ^ k)).l1OpNorm := by ring

/-- Explicit quadratic $\ell^1$ operator-norm bound for `Y - G_k` in terms of `T ^ (2 ^ k)`. -/
theorem sdaSeq_Y_sub_G_l1OpNorm_le {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y) (k : ℕ) :
    (Y - (sdaSeq A G H k).2.1).l1OpNorm ≤
      Y.l1OpNorm * (1 + (N : ℝ) * X.l1OpNorm * Y.l1OpNorm) *
        ((sdaClosedLoopT A H Y) ^ (2 ^ k)).linftyOpNorm *
        ((sdaClosedLoopT A H Y) ^ (2 ^ k)).l1OpNorm := by
  have hdual_sol : IsDareSolution Aᵀ H G Y := hdual
  have hprimal_sol : IsDualDareSolution Aᵀ H G X := by
    change IsDareSolution (Aᵀ)ᵀ G H X
    simpa only [Matrix.transpose_transpose] using hdare
  have hbound := sdaSeq_X_sub_H_l1OpNorm_le hH hG hY hX hdual_sol hprimal_sol k
  rw [sdaSeq_transpose_swap A hG hH k] at hbound
  exact hbound

private theorem exists_const_l1_linfty_pow_le {M : Matrix (Fin N) (Fin N) ℝ} {p : ℝ}
    (hp : M.realSpectralRadius < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (M ^ m).l1OpNorm ≤ C * p ^ m ∧ (M ^ m).linftyOpNorm ≤ C * p ^ m := by
  have hp_pos : 0 < p := (M.realSpectralRadius_nonneg).trans_lt hp
  obtain ⟨N₁, _, hN₁⟩ := M.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt hp
  have hpT : Mᵀ.realSpectralRadius < p := by
    simpa only [Matrix.realSpectralRadius_transpose] using hp
  obtain ⟨N₂, _, hN₂⟩ := Mᵀ.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt hpT
  let K := max N₁ N₂
  let C : ℝ := 1 + ∑ m ∈ Finset.range K,
    ((M ^ m).l1OpNorm / p ^ m + (M ^ m).linftyOpNorm / p ^ m)
  have hterm_nn : ∀ m : ℕ,
      0 ≤ (M ^ m).l1OpNorm / p ^ m + (M ^ m).linftyOpNorm / p ^ m := fun m ↦
    add_nonneg (div_nonneg (Matrix.l1OpNorm_nonneg _) (pow_nonneg hp_pos.le m))
      (div_nonneg (Matrix.linftyOpNorm_nonneg _) (pow_nonneg hp_pos.le m))
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    linarith [Finset.sum_nonneg (s := Finset.range K) fun m _ ↦ hterm_nn m]
  refine ⟨C, by linarith, fun m ↦ ?_⟩
  by_cases hm : K ≤ m
  · have h1 : (M ^ m).l1OpNorm ≤ p ^ m := hN₁ m ((le_max_left N₁ N₂).trans hm)
    have h2 : (M ^ m).linftyOpNorm ≤ p ^ m := by
      rw [← Matrix.l1OpNorm_transpose, Matrix.transpose_pow]
      exact hN₂ m ((le_max_right N₁ N₂).trans hm)
    exact ⟨h1.trans (le_mul_of_one_le_left (pow_nonneg hp_pos.le m) hC1),
      h2.trans (le_mul_of_one_le_left (pow_nonneg hp_pos.le m) hC1)⟩
  · have hmK : m ∈ Finset.range K := Finset.mem_range.mpr (Nat.lt_of_not_le hm)
    have hle : (M ^ m).l1OpNorm / p ^ m + (M ^ m).linftyOpNorm / p ^ m ≤ C := by
      dsimp only [C]
      linarith [Finset.single_le_sum (fun j _ ↦ hterm_nn j) hmK]
    have hpm : 0 < p ^ m := pow_pos hp_pos m
    have h1 : (M ^ m).l1OpNorm / p ^ m ≤ C :=
      (le_add_of_nonneg_right (div_nonneg (Matrix.linftyOpNorm_nonneg _) hpm.le)).trans hle
    have h2 : (M ^ m).linftyOpNorm / p ^ m ≤ C :=
      (le_add_of_nonneg_left (div_nonneg (Matrix.l1OpNorm_nonneg _) hpm.le)).trans hle
    exact ⟨(div_le_iff₀ hpm).mp h1, (div_le_iff₀ hpm).mp h2⟩

private theorem tendsto_one_div_two_pow :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 ^ k : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine h.congr fun k ↦ ?_
  simp only [one_div, inv_pow]

private theorem tendsto_const_rpow_one_div_two_pow {C : ℝ} (hC : 0 < C) :
    Tendsto (fun k : ℕ ↦ C ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop (𝓝 1) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ C ^ x) 0 := Real.continuousAt_const_rpow hC.ne'
  have h : Tendsto (fun k : ℕ ↦ C ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop (𝓝 (C ^ (0 : ℝ))) :=
    hcont.tendsto.comp tendsto_one_div_two_pow
  simpa only [Real.rpow_zero] using h

private theorem limsup_rpow_two_pow_le_of_forall_gt {f : ℕ → ℝ} {r : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hr : 0 ≤ r)
    (hbound : ∀ p > r, ∃ C > 0, ∀ k : ℕ, f k ≤ C * p ^ (2 ^ k)) :
    Filter.limsup (fun k : ℕ ↦ (f k) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤ r := by
  let u : ℕ → ℝ := fun k ↦ (f k) ^ ((1 : ℝ) / (2 ^ k : ℝ))
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    Filter.isCoboundedUnder_le_of_le atTop (fun k ↦ Real.rpow_nonneg (hf k) _)
  have hstep : ∀ y > r, ∀ᶠ k : ℕ in atTop, u k ≤ y := by
    intro y hy
    let p : ℝ := (r + y) / 2
    have hrp : r < p := by dsimp only [p]; linarith
    have hpy : p < y := by dsimp only [p]; linarith
    have hp0 : 0 < p := hr.trans_lt hrp
    obtain ⟨C, hC0, hCk⟩ := hbound p hrp
    have hlim : Tendsto (fun k : ℕ ↦ C ^ ((1 : ℝ) / (2 ^ k : ℝ)) * p) atTop (𝓝 p) := by
      simpa only [one_mul] using (tendsto_const_rpow_one_div_two_pow hC0).mul tendsto_const_nhds
    filter_upwards [hlim.eventually (ge_mem_nhds hpy)] with k hk
    have hk_pow_pos : (0 : ℝ) < (2 ^ k : ℝ) := pow_pos (by norm_num) k
    have hle_rhs : u k ≤ (C * p ^ (2 ^ k)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) :=
      Real.rpow_le_rpow (hf k) (hCk k) (one_div_nonneg.mpr hk_pow_pos.le)
    have hpow_eq : (C * p ^ (2 ^ k)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) =
        C ^ ((1 : ℝ) / (2 ^ k : ℝ)) * p := by
      rw [Real.mul_rpow hC0.le (pow_nonneg hp0.le (2 ^ k)),
        ← Real.rpow_natCast p (2 ^ k), ← Real.rpow_mul hp0.le]
      push_cast
      rw [mul_one_div_cancel hk_pow_pos.ne', Real.rpow_one]
    exact hle_rhs.trans (hpow_eq.le.trans hk)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop u := ⟨r + 1, hstep (r + 1) (by linarith)⟩
  exact (Filter.limsup_le_iff' hcobdd hbdd).mpr hstep

/-- Quadratic decay, entrywise convergence to `0`, and `limsup` root bound for `A_k` when
`S.realSpectralRadius < 1`. -/
theorem sdaSeq_A_decay_of_realSpectralRadius_lt_one {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y)
    (hS : (sdaClosedLoopS A G X).realSpectralRadius < 1) :
    (∀ p > (sdaClosedLoopS A G X).realSpectralRadius,
      ∃ C > 0, ∀ k : ℕ, (sdaSeq A G H k).1.l1OpNorm ≤ C * p ^ (2 ^ k)) ∧
    Tendsto (fun k ↦ (sdaSeq A G H k).1) atTop (𝓝 0) ∧
    Filter.limsup (fun k : ℕ ↦ ((sdaSeq A G H k).1.l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopS A G X).realSpectralRadius := by
  let S := sdaClosedLoopS A G X
  let K : ℝ := 1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm
  have hK : 0 < K := by
    dsimp only [K]
    have hnn : 0 ≤ (N : ℝ) * Y.l1OpNorm * X.l1OpNorm :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Matrix.l1OpNorm_nonneg _))
        (Matrix.l1OpNorm_nonneg _)
    linarith
  have hdecay : ∀ p > S.realSpectralRadius,
      ∃ C > 0, ∀ k : ℕ, (sdaSeq A G H k).1.l1OpNorm ≤ C * p ^ (2 ^ k) := by
    intro p hp
    obtain ⟨C₀, hC₀, hS_pow⟩ := exists_const_l1_linfty_pow_le hp
    refine ⟨K * C₀, mul_pos hK hC₀, fun k ↦ ?_⟩
    have hA := sdaSeq_A_l1OpNorm_le hG hH hX hY hdare hdual k
    have hS2k := (hS_pow (2 ^ k)).1
    calc (sdaSeq A G H k).1.l1OpNorm
        ≤ K * (S ^ (2 ^ k)).l1OpNorm := hA
      _ ≤ K * (C₀ * p ^ (2 ^ k)) := mul_le_mul_of_nonneg_left hS2k hK.le
      _ = (K * C₀) * p ^ (2 ^ k) := by ring
  have hlim : Tendsto (fun k ↦ (sdaSeq A G H k).1) atTop (𝓝 0) := by
    let p : ℝ := (1 + S.realSpectralRadius) / 2
    have hp_gt : S.realSpectralRadius < p := by dsimp only [p]; linarith
    have hp0 : 0 ≤ p := S.realSpectralRadius_nonneg.trans hp_gt.le
    have hp1 : p < 1 := by dsimp only [p]; linarith
    obtain ⟨C, hC0, hC⟩ := hdecay p hp_gt
    refine tendsto_zero_of_l1OpNorm_tendsto_zero ?_
    refine squeeze_zero (fun k ↦ Matrix.l1OpNorm_nonneg _) hC ?_
    have hpow_le : ∀ k : ℕ, C * p ^ (2 ^ k) ≤ C * p ^ k := fun k ↦
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp0 hp1.le (Nat.le_of_lt (Nat.lt_two_pow_self))) hC0.le
    have h0 : Tendsto (fun k : ℕ ↦ C * p ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
    exact squeeze_zero (fun k ↦ mul_nonneg hC0.le (pow_nonneg hp0 (2 ^ k))) hpow_le h0
  have hlimsup :
      Filter.limsup (fun k : ℕ ↦ ((sdaSeq A G H k).1.l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
        S.realSpectralRadius :=
    limsup_rpow_two_pow_le_of_forall_gt (fun _ ↦ Matrix.l1OpNorm_nonneg _)
      S.realSpectralRadius_nonneg hdecay
  exact ⟨hdecay, hlim, hlimsup⟩

/-- Quadratic decay, entrywise convergence `H_k → X`, `loewnerLim H_k = X`, and `limsup` root
bound when `S.realSpectralRadius < 1`. -/
theorem sdaSeq_H_decay_of_realSpectralRadius_lt_one {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y)
    (hS : (sdaClosedLoopS A G X).realSpectralRadius < 1) :
    (∀ p > (sdaClosedLoopS A G X).realSpectralRadius,
      ∃ C > 0, ∀ k : ℕ, (X - (sdaSeq A G H k).2.2).l1OpNorm ≤ C * p ^ (2 * 2 ^ k)) ∧
    Tendsto (fun k ↦ (sdaSeq A G H k).2.2) atTop (𝓝 X) ∧
    Matrix.loewnerLim (fun k ↦ (sdaSeq A G H k).2.2) = X ∧
    Filter.limsup (fun k : ℕ ↦
      ((X - (sdaSeq A G H k).2.2).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
        (sdaClosedLoopS A G X).realSpectralRadius ^ 2 := by
  let S := sdaClosedLoopS A G X
  let K : ℝ := 1 + X.l1OpNorm * (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm)
  have hK : 0 < K := by
    dsimp only [K]
    have hnn1 : 0 ≤ (N : ℝ) * Y.l1OpNorm * X.l1OpNorm :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Matrix.l1OpNorm_nonneg _))
        (Matrix.l1OpNorm_nonneg _)
    have hnn2 : 0 ≤ X.l1OpNorm * (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm) :=
      mul_nonneg (Matrix.l1OpNorm_nonneg _) (by linarith)
    linarith
  have hdecay : ∀ p > S.realSpectralRadius,
      ∃ C > 0, ∀ k : ℕ, (X - (sdaSeq A G H k).2.2).l1OpNorm ≤ C * p ^ (2 * 2 ^ k) := by
    intro p hp
    have hp0 : 0 ≤ p := S.realSpectralRadius_nonneg.trans hp.le
    obtain ⟨C₀, hC₀, hS_pow⟩ := exists_const_l1_linfty_pow_le hp
    refine ⟨K * (C₀ * C₀), mul_pos hK (mul_pos hC₀ hC₀), fun k ↦ ?_⟩
    have hXH := sdaSeq_X_sub_H_l1OpNorm_le hG hH hX hY hdare hdual k
    have h1 := (hS_pow (2 ^ k)).1
    have h2 := (hS_pow (2 ^ k)).2
    have hK_le : X.l1OpNorm * (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm) ≤ K := by
      dsimp only [K]; linarith
    have hpow_mul : (C₀ * p ^ (2 ^ k)) * (C₀ * p ^ (2 ^ k)) =
        (C₀ * C₀) * p ^ (2 * 2 ^ k) := by
      rw [show 2 * 2 ^ k = 2 ^ k + 2 ^ k by ring, pow_add]
      ring
    calc (X - (sdaSeq A G H k).2.2).l1OpNorm
        ≤ X.l1OpNorm * (1 + (N : ℝ) * Y.l1OpNorm * X.l1OpNorm) *
            (S ^ (2 ^ k)).linftyOpNorm * (S ^ (2 ^ k)).l1OpNorm := hXH
      _ ≤ K * ((S ^ (2 ^ k)).linftyOpNorm * (S ^ (2 ^ k)).l1OpNorm) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hK_le
            (mul_nonneg (Matrix.linftyOpNorm_nonneg _) (Matrix.l1OpNorm_nonneg _))
      _ ≤ K * ((C₀ * p ^ (2 ^ k)) * (C₀ * p ^ (2 ^ k))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h2 h1 (Matrix.l1OpNorm_nonneg _) (mul_nonneg hC₀.le (pow_nonneg hp0 _)))
            hK.le
      _ = K * (C₀ * C₀) * p ^ (2 * 2 ^ k) := by rw [hpow_mul, ← mul_assoc]
  have hlim : Tendsto (fun k ↦ (sdaSeq A G H k).2.2) atTop (𝓝 X) := by
    let p : ℝ := (1 + S.realSpectralRadius) / 2
    have hp_gt : S.realSpectralRadius < p := by dsimp only [p]; linarith
    have hp0 : 0 ≤ p := S.realSpectralRadius_nonneg.trans hp_gt.le
    have hp1 : p < 1 := by dsimp only [p]; linarith
    obtain ⟨C, hC0, hC⟩ := hdecay p hp_gt
    refine tendsto_of_l1OpNorm_sub_tendsto_zero ?_
    have hC' : ∀ k : ℕ, ((sdaSeq A G H k).2.2 - X).l1OpNorm ≤ C * p ^ (2 * 2 ^ k) := fun k ↦ by
      rw [l1OpNorm_sub_comm]; exact hC k
    refine squeeze_zero (fun k ↦ Matrix.l1OpNorm_nonneg _) hC' ?_
    have hpow_le : ∀ k : ℕ, C * p ^ (2 * 2 ^ k) ≤ C * p ^ k := fun k ↦ by
      refine mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp0 hp1.le ?_) hC0.le
      have hk : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    have h0 : Tendsto (fun k : ℕ ↦ C * p ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
    exact squeeze_zero (fun k ↦ mul_nonneg hC0.le (pow_nonneg hp0 (2 * 2 ^ k))) hpow_le h0
  have hloewner : Matrix.loewnerLim (fun k ↦ (sdaSeq A G H k).2.2) = X :=
    Matrix.loewnerLim_eq_of_tendsto hlim
  have hdecay_sq : ∀ q > S.realSpectralRadius ^ 2,
      ∃ C > 0, ∀ k : ℕ, (X - (sdaSeq A G H k).2.2).l1OpNorm ≤ C * q ^ (2 ^ k) := by
    intro q hq
    have hq_pos : 0 < q := (sq_nonneg S.realSpectralRadius).trans_lt hq
    have hsqrt_gt : S.realSpectralRadius < Real.sqrt q :=
      Real.lt_sqrt_of_sq_lt hq
    obtain ⟨C, hC0, hC⟩ := hdecay (Real.sqrt q) hsqrt_gt
    refine ⟨C, hC0, fun k ↦ ?_⟩
    have hpow : Real.sqrt q ^ (2 * 2 ^ k) = q ^ (2 ^ k) := by
      rw [pow_mul, Real.sq_sqrt hq_pos.le]
    simpa only [hpow] using hC k
  have hlimsup :
      Filter.limsup (fun k : ℕ ↦
        ((X - (sdaSeq A G H k).2.2).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
          S.realSpectralRadius ^ 2 :=
    limsup_rpow_two_pow_le_of_forall_gt (fun _ ↦ Matrix.l1OpNorm_nonneg _)
      (sq_nonneg S.realSpectralRadius) hdecay_sq
  exact ⟨hdecay, hlim, hloewner, hlimsup⟩

/-- Quadratic decay, entrywise convergence `G_k → Y` (and `A_k → 0`), `loewnerLim G_k = Y`, and
`limsup` root bound when `T.realSpectralRadius < 1`. -/
theorem sdaSeq_G_decay_of_realSpectralRadius_lt_one {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y)
    (hT : (sdaClosedLoopT A H Y).realSpectralRadius < 1) :
    (∀ q > (sdaClosedLoopT A H Y).realSpectralRadius,
      ∃ C > 0, ∀ k : ℕ, (Y - (sdaSeq A G H k).2.1).l1OpNorm ≤ C * q ^ (2 * 2 ^ k)) ∧
    Tendsto (fun k ↦ (sdaSeq A G H k).2.1) atTop (𝓝 Y) ∧
    Tendsto (fun k ↦ (sdaSeq A G H k).1) atTop (𝓝 0) ∧
    Matrix.loewnerLim (fun k ↦ (sdaSeq A G H k).2.1) = Y ∧
    Filter.limsup (fun k : ℕ ↦
      ((Y - (sdaSeq A G H k).2.1).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
        (sdaClosedLoopT A H Y).realSpectralRadius ^ 2 := by
  have hdual_sol : IsDareSolution Aᵀ H G Y := hdual
  have hprimal_sol : IsDualDareSolution Aᵀ H G X := by
    change IsDareSolution (Aᵀ)ᵀ G H X
    simpa only [Matrix.transpose_transpose] using hdare
  have hH_res := sdaSeq_H_decay_of_realSpectralRadius_lt_one hH hG hY hX hdual_sol hprimal_sol hT
  have hA_res := sdaSeq_A_decay_of_realSpectralRadius_lt_one hH hG hY hX hdual_sol hprimal_sol hT
  have hswap : ∀ k, (sdaSeq Aᵀ H G k).2.2 = (sdaSeq A G H k).2.1 := fun k ↦ by
    rw [sdaSeq_transpose_swap A hG hH k]
  have hswapA : ∀ k, (sdaSeq Aᵀ H G k).1 = (sdaSeq A G H k).1ᵀ := fun k ↦ by
    rw [sdaSeq_transpose_swap A hG hH k]
  simp_rw [hswap] at hH_res
  have hA_lim : Tendsto (fun k ↦ (sdaSeq A G H k).1) atTop (𝓝 0) := by
    have ht := hA_res.2.1
    simp_rw [hswapA] at ht
    have hcont : Tendsto (fun M : Matrix (Fin N) (Fin N) ℝ ↦ Mᵀ) (𝓝 0)
        (𝓝 (0 : Matrix (Fin N) (Fin N) ℝ)ᵀ) :=
      continuous_id.matrix_transpose.tendsto 0
    rw [Matrix.transpose_zero] at hcont
    have hcomp : Tendsto (fun k ↦ ((sdaSeq A G H k).1ᵀ)ᵀ) atTop (𝓝 0) := hcont.comp ht
    simpa only [Matrix.transpose_transpose] using hcomp
  exact ⟨hH_res.1, hH_res.2.1, hA_lim, hH_res.2.2.1, hH_res.2.2.2⟩

/-- Spectral-radius decay and entrywise convergence for the low-rank part `L_{1,k}^A K_k^A
(L_{2,k}^A)ᵀ` in any FSDA decomposition `A_k = D_k^A + L_{1,k}^A K_k^A (L_{2,k}^A)ᵀ`: when
`S.realSpectralRadius < 1` and `D_k^A` decays at rate `r ≥ 0`, the low-rank term decays with
base `max S.realSpectralRadius r` (governed by `S`, not `T`, when `r ≤ ρ(S)`), and converges to
`0` entrywise whenever `D_k^A → 0`. -/
theorem fsda_lowRankA_decay {A G H X Y : Matrix (Fin N) (Fin N) ℝ}
    {ma₁ ma₂ mg mh : ℕ → ℕ}
    (s : ∀ k : ℕ, BandedLRState N (ma₁ k) (ma₂ k) (mg k) (mh k))
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y)
    (hS : (sdaClosedLoopS A G X).realSpectralRadius < 1)
    (hA_eq : ∀ k : ℕ, (s k).toA = (sdaSeq A G H k).1) :
    (∀ {r : ℝ}, 0 ≤ r → (∃ C_D > 0, ∀ k : ℕ, (s k).dA.l1OpNorm ≤ C_D * r ^ (2 ^ k)) →
      (∀ p > (sdaClosedLoopS A G X).realSpectralRadius,
        ∃ C > 0, ∀ k : ℕ,
          ((s k).l1A * (s k).kA * (s k).l2Aᵀ).l1OpNorm ≤ C * (max p r) ^ (2 ^ k)) ∧
      Filter.limsup (fun k : ℕ ↦
        (((s k).l1A * (s k).kA * (s k).l2Aᵀ).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
          max (sdaClosedLoopS A G X).realSpectralRadius r) ∧
    (Tendsto (fun k ↦ (s k).dA) atTop (𝓝 0) →
      Tendsto (fun k ↦ (s k).l1A * (s k).kA * (s k).l2Aᵀ) atTop (𝓝 0)) := by
  have hA := sdaSeq_A_decay_of_realSpectralRadius_lt_one hG hH hX hY hdare hdual hS
  have hlr_eq : ∀ k : ℕ,
      (s k).l1A * (s k).kA * (s k).l2Aᵀ = (sdaSeq A G H k).1 - (s k).dA := fun k ↦ by
    have heq := hA_eq k
    rw [BandedLRState.toA_apply] at heq
    exact eq_sub_of_add_eq' heq
  refine ⟨fun {r} hr ⟨C_D, hCD0, hD⟩ ↦ ?_, fun hD0 ↦ ?_⟩
  · have hbound : ∀ p > (sdaClosedLoopS A G X).realSpectralRadius,
        ∃ C > 0, ∀ k : ℕ,
          ((s k).l1A * (s k).kA * (s k).l2Aᵀ).l1OpNorm ≤ C * (max p r) ^ (2 ^ k) := by
      intro p hp
      obtain ⟨C_A, hCA0, hCA⟩ := hA.1 p hp
      have hp0 : 0 ≤ p := (sdaClosedLoopS A G X).realSpectralRadius_nonneg.trans hp.le
      refine ⟨C_A + C_D, add_pos hCA0 hCD0, fun k ↦ ?_⟩
      rw [hlr_eq k]
      calc ((sdaSeq A G H k).1 - (s k).dA).l1OpNorm
          ≤ (sdaSeq A G H k).1.l1OpNorm + (s k).dA.l1OpNorm := l1OpNorm_sub_le _ _
        _ ≤ C_A * p ^ (2 ^ k) + C_D * r ^ (2 ^ k) := add_le_add (hCA k) (hD k)
        _ ≤ C_A * (max p r) ^ (2 ^ k) + C_D * (max p r) ^ (2 ^ k) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 (le_max_left p r) _) hCA0.le)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (le_max_right p r) _) hCD0.le)
        _ = (C_A + C_D) * (max p r) ^ (2 ^ k) := by ring
    have hlim : Filter.limsup (fun k : ℕ ↦
        (((s k).l1A * (s k).kA * (s k).l2Aᵀ).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
          max (sdaClosedLoopS A G X).realSpectralRadius r := by
      refine limsup_rpow_two_pow_le_of_forall_gt (fun _ ↦ Matrix.l1OpNorm_nonneg _)
        (le_max_of_le_right hr) fun q hq ↦ ?_
      have hqS : (sdaClosedLoopS A G X).realSpectralRadius < q := (le_max_left _ r).trans_lt hq
      have hqr : r ≤ q := (le_max_right _ r).trans hq.le
      obtain ⟨C, hC0, hC⟩ := hbound q hqS
      refine ⟨C, hC0, fun k ↦ ?_⟩
      have hmax : max q r = q := max_eq_left hqr
      simpa only [hmax] using hC k
    exact ⟨hbound, hlim⟩
  · have heq_fn : (fun k ↦ (s k).l1A * (s k).kA * (s k).l2Aᵀ) =
        fun k ↦ (sdaSeq A G H k).1 - (s k).dA := funext hlr_eq
    rw [heq_fn]
    simpa only [sub_zero] using hA.2.1.sub hD0

/-- Entrywise convergence and quadratic spectral-radius rate for the low-rank product
`L_k^H K_k^H (L_k^H)ᵀ` in any FSDA decomposition `H_k = D_k^H + L_k^H K_k^H (L_k^H)ᵀ`: when
`S.realSpectralRadius < 1` and `D_k^H → dX`, the product `L_k^H K_k^H (L_k^H)ᵀ` converges to
`X - dX` with rate governed by `max (S.realSpectralRadius ^ 2) r`. -/
theorem fsda_lowRankH_tendsto_and_decay {A G H X Y dX : Matrix (Fin N) (Fin N) ℝ}
    {ma₁ ma₂ mg mh : ℕ → ℕ}
    (s : ∀ k : ℕ, BandedLRState N (ma₁ k) (ma₂ k) (mg k) (mh k))
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y)
    (hS : (sdaClosedLoopS A G X).realSpectralRadius < 1)
    (hH_eq : ∀ k : ℕ, (s k).toH = (sdaSeq A G H k).2.2) :
    (Tendsto (fun k ↦ (s k).dH) atTop (𝓝 dX) →
      Tendsto (fun k ↦ (s k).lH * (s k).kH * (s k).lHᵀ) atTop (𝓝 (X - dX))) ∧
    (∀ {r : ℝ}, 0 ≤ r →
      (∃ C_D > 0, ∀ k : ℕ, ((s k).dH - dX).l1OpNorm ≤ C_D * r ^ (2 ^ k)) →
      (∀ p > (sdaClosedLoopS A G X).realSpectralRadius,
        ∃ C > 0, ∀ k : ℕ,
          ((s k).lH * (s k).kH * (s k).lHᵀ - (X - dX)).l1OpNorm ≤ C * (max (p ^ 2) r) ^ (2 ^ k)) ∧
      Filter.limsup (fun k : ℕ ↦
        (((s k).lH * (s k).kH * (s k).lHᵀ - (X - dX)).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
          max ((sdaClosedLoopS A G X).realSpectralRadius ^ 2) r) := by
  have hH_res := sdaSeq_H_decay_of_realSpectralRadius_lt_one hG hH hX hY hdare hdual hS
  have hlr_eq : ∀ k : ℕ,
      (s k).lH * (s k).kH * (s k).lHᵀ = (sdaSeq A G H k).2.2 - (s k).dH := fun k ↦ by
    have heq := hH_eq k
    rw [BandedLRState.toH_apply] at heq
    exact eq_sub_of_add_eq' heq
  refine ⟨fun hDlim ↦ ?_, fun {r} hr ⟨C_D, hCD0, hD⟩ ↦ ?_⟩
  · have heq_fn : (fun k ↦ (s k).lH * (s k).kH * (s k).lHᵀ) =
        fun k ↦ (sdaSeq A G H k).2.2 - (s k).dH := funext hlr_eq
    rw [heq_fn]
    exact hH_res.2.1.sub hDlim
  · have hbound : ∀ p > (sdaClosedLoopS A G X).realSpectralRadius,
        ∃ C > 0, ∀ k : ℕ,
          ((s k).lH * (s k).kH * (s k).lHᵀ - (X - dX)).l1OpNorm ≤
            C * (max (p ^ 2) r) ^ (2 ^ k) := by
      intro p hp
      obtain ⟨C_H, hCH0, hCH⟩ := hH_res.1 p hp
      have hp0 : 0 ≤ p := (sdaClosedLoopS A G X).realSpectralRadius_nonneg.trans hp.le
      refine ⟨C_H + C_D, add_pos hCH0 hCD0, fun k ↦ ?_⟩
      have hsub_eq : (s k).lH * (s k).kH * (s k).lHᵀ - (X - dX) =
          ((sdaSeq A G H k).2.2 - X) - ((s k).dH - dX) := by
        rw [hlr_eq k]; abel
      have hH_norm : ((sdaSeq A G H k).2.2 - X).l1OpNorm ≤ C_H * (p ^ 2) ^ (2 ^ k) := by
        rw [l1OpNorm_sub_comm, ← pow_mul]
        exact hCH k
      rw [hsub_eq]
      calc (((sdaSeq A G H k).2.2 - X) - ((s k).dH - dX)).l1OpNorm
          ≤ ((sdaSeq A G H k).2.2 - X).l1OpNorm + ((s k).dH - dX).l1OpNorm :=
            l1OpNorm_sub_le _ _
        _ ≤ C_H * (p ^ 2) ^ (2 ^ k) + C_D * r ^ (2 ^ k) := add_le_add hH_norm (hD k)
        _ ≤ C_H * (max (p ^ 2) r) ^ (2 ^ k) + C_D * (max (p ^ 2) r) ^ (2 ^ k) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (pow_nonneg hp0 2) (le_max_left (p ^ 2) r) _) hCH0.le)
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hr (le_max_right (p ^ 2) r) _) hCD0.le)
        _ = (C_H + C_D) * (max (p ^ 2) r) ^ (2 ^ k) := by ring
    have hlim : Filter.limsup (fun k : ℕ ↦
        (((s k).lH * (s k).kH * (s k).lHᵀ - (X - dX)).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
          max ((sdaClosedLoopS A G X).realSpectralRadius ^ 2) r := by
      refine limsup_rpow_two_pow_le_of_forall_gt (fun _ ↦ Matrix.l1OpNorm_nonneg _)
        (le_max_of_le_right hr) fun q hq ↦ ?_
      have hqS : (sdaClosedLoopS A G X).realSpectralRadius ^ 2 < q :=
        (le_max_left _ r).trans_lt hq
      have hqr : r ≤ q := (le_max_right _ r).trans hq.le
      have hq_pos : 0 < q := (sq_nonneg _).trans_lt hqS
      obtain ⟨C, hC0, hC⟩ := hbound (Real.sqrt q) (Real.lt_sqrt_of_sq_lt hqS)
      refine ⟨C, hC0, fun k ↦ ?_⟩
      have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
      have hmax : max (Real.sqrt q ^ 2) r = q := by rw [hsq]; exact max_eq_left hqr
      simpa only [hmax] using hC k
    exact ⟨hbound, hlim⟩

/-- Entrywise convergence and quadratic spectral-radius rate for the low-rank product
`L_k^G K_k^G (L_k^G)ᵀ` in any FSDA decomposition `G_k = D_k^G + L_k^G K_k^G (L_k^G)ᵀ`: when
`T.realSpectralRadius < 1` and `D_k^G → dY`, the product `L_k^G K_k^G (L_k^G)ᵀ` converges to
`Y - dY` with rate governed by `max (T.realSpectralRadius ^ 2) r`. -/
theorem fsda_lowRankG_tendsto_and_decay {A G H X Y dY : Matrix (Fin N) (Fin N) ℝ}
    {ma₁ ma₂ mg mh : ℕ → ℕ}
    (s : ∀ k : ℕ, BandedLRState N (ma₁ k) (ma₂ k) (mg k) (mh k))
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hY : Y.PosDef)
    (hdare : IsDareSolution A G H X) (hdual : IsDualDareSolution A G H Y)
    (hT : (sdaClosedLoopT A H Y).realSpectralRadius < 1)
    (hG_eq : ∀ k : ℕ, (s k).toG = (sdaSeq A G H k).2.1) :
    (Tendsto (fun k ↦ (s k).dG) atTop (𝓝 dY) →
      Tendsto (fun k ↦ (s k).lG * (s k).kG * (s k).lGᵀ) atTop (𝓝 (Y - dY))) ∧
    (∀ {r : ℝ}, 0 ≤ r →
      (∃ C_D > 0, ∀ k : ℕ, ((s k).dG - dY).l1OpNorm ≤ C_D * r ^ (2 ^ k)) →
      (∀ q > (sdaClosedLoopT A H Y).realSpectralRadius,
        ∃ C > 0, ∀ k : ℕ,
          ((s k).lG * (s k).kG * (s k).lGᵀ - (Y - dY)).l1OpNorm ≤ C * (max (q ^ 2) r) ^ (2 ^ k)) ∧
      Filter.limsup (fun k : ℕ ↦
        (((s k).lG * (s k).kG * (s k).lGᵀ - (Y - dY)).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
          max ((sdaClosedLoopT A H Y).realSpectralRadius ^ 2) r) := by
  have hG_res := sdaSeq_G_decay_of_realSpectralRadius_lt_one hG hH hX hY hdare hdual hT
  have hlr_eq : ∀ k : ℕ,
      (s k).lG * (s k).kG * (s k).lGᵀ = (sdaSeq A G H k).2.1 - (s k).dG := fun k ↦ by
    have heq := hG_eq k
    rw [BandedLRState.toG_apply] at heq
    exact eq_sub_of_add_eq' heq
  refine ⟨fun hDlim ↦ ?_, fun {r} hr ⟨C_D, hCD0, hD⟩ ↦ ?_⟩
  · have heq_fn : (fun k ↦ (s k).lG * (s k).kG * (s k).lGᵀ) =
        fun k ↦ (sdaSeq A G H k).2.1 - (s k).dG := funext hlr_eq
    rw [heq_fn]
    exact hG_res.2.1.sub hDlim
  · have hbound : ∀ q > (sdaClosedLoopT A H Y).realSpectralRadius,
        ∃ C > 0, ∀ k : ℕ,
          ((s k).lG * (s k).kG * (s k).lGᵀ - (Y - dY)).l1OpNorm ≤
            C * (max (q ^ 2) r) ^ (2 ^ k) := by
      intro q hq
      obtain ⟨C_G, hCG0, hCG⟩ := hG_res.1 q hq
      have hq0 : 0 ≤ q := (sdaClosedLoopT A H Y).realSpectralRadius_nonneg.trans hq.le
      refine ⟨C_G + C_D, add_pos hCG0 hCD0, fun k ↦ ?_⟩
      have hsub_eq : (s k).lG * (s k).kG * (s k).lGᵀ - (Y - dY) =
          ((sdaSeq A G H k).2.1 - Y) - ((s k).dG - dY) := by
        rw [hlr_eq k]; abel
      have hG_norm : ((sdaSeq A G H k).2.1 - Y).l1OpNorm ≤ C_G * (q ^ 2) ^ (2 ^ k) := by
        rw [l1OpNorm_sub_comm, ← pow_mul]
        exact hCG k
      rw [hsub_eq]
      calc (((sdaSeq A G H k).2.1 - Y) - ((s k).dG - dY)).l1OpNorm
          ≤ ((sdaSeq A G H k).2.1 - Y).l1OpNorm + ((s k).dG - dY).l1OpNorm :=
            l1OpNorm_sub_le _ _
        _ ≤ C_G * (q ^ 2) ^ (2 ^ k) + C_D * r ^ (2 ^ k) := add_le_add hG_norm (hD k)
        _ ≤ C_G * (max (q ^ 2) r) ^ (2 ^ k) + C_D * (max (q ^ 2) r) ^ (2 ^ k) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (pow_nonneg hq0 2) (le_max_left (q ^ 2) r) _) hCG0.le)
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hr (le_max_right (q ^ 2) r) _) hCD0.le)
        _ = (C_G + C_D) * (max (q ^ 2) r) ^ (2 ^ k) := by ring
    have hlim : Filter.limsup (fun k : ℕ ↦
        (((s k).lG * (s k).kG * (s k).lGᵀ - (Y - dY)).l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
          max ((sdaClosedLoopT A H Y).realSpectralRadius ^ 2) r := by
      refine limsup_rpow_two_pow_le_of_forall_gt (fun _ ↦ Matrix.l1OpNorm_nonneg _)
        (le_max_of_le_right hr) fun p hp ↦ ?_
      have hpT : (sdaClosedLoopT A H Y).realSpectralRadius ^ 2 < p :=
        (le_max_left _ r).trans_lt hp
      have hpr : r ≤ p := (le_max_right _ r).trans hp.le
      have hp_pos : 0 < p := (sq_nonneg _).trans_lt hpT
      obtain ⟨C, hC0, hC⟩ := hbound (Real.sqrt p) (Real.lt_sqrt_of_sq_lt hpT)
      refine ⟨C, hC0, fun k ↦ ?_⟩
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
      have hmax : max (Real.sqrt p ^ 2) r = p := by rw [hsq]; exact max_eq_left hpr
      simpa only [hmax] using hC k
    exact ⟨hbound, hlim⟩

/-- Convergence and quadratic spectral-radius bounds for the independent banded FSDA sequence
`fsdaBandedSeq init.dA0 init.dG0 init.dH0` whenever the initial banded DARE and dual DARE admit
positive definite stabilizing solutions `X_D, Y_D`. -/
theorem fsdaBandedSeq_convergence {ma : ℕ} (init : BandedLRInit N ma)
    {X_D Y_D : Matrix (Fin N) (Fin N) ℝ}
    (hdG : init.dG0.PosSemidef) (hdH : init.dH0.PosSemidef)
    (hXD : X_D.PosDef) (hYD : Y_D.PosDef)
    (hdareD : IsDareSolution init.dA0 init.dG0 init.dH0 X_D)
    (hdualD : IsDualDareSolution init.dA0 init.dG0 init.dH0 Y_D)
    (hSD : (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius < 1)
    (hTD : (sdaClosedLoopT init.dA0 init.dH0 Y_D).realSpectralRadius < 1) :
    Tendsto (fun k ↦ (fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).1) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).2.2) atTop (𝓝 X_D) ∧
    Tendsto (fun k ↦ (fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).2.1) atTop (𝓝 Y_D) ∧
    Filter.limsup (fun k : ℕ ↦
      ((fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).1.l1OpNorm) ^ ((1 : ℝ) / (2 ^ k : ℝ)))
        atTop ≤ (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius ∧
    Filter.limsup (fun k : ℕ ↦
      ((X_D - (fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).2.2).l1OpNorm) ^
        ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopS init.dA0 init.dG0 X_D).realSpectralRadius ^ 2 ∧
    Filter.limsup (fun k : ℕ ↦
      ((Y_D - (fsdaBandedSeq init.dA0 init.dG0 init.dH0 k).2.1).l1OpNorm) ^
        ((1 : ℝ) / (2 ^ k : ℝ))) atTop ≤
      (sdaClosedLoopT init.dA0 init.dH0 Y_D).realSpectralRadius ^ 2 := by
  have heq : ∀ k, fsdaBandedSeq init.dA0 init.dG0 init.dH0 k =
      sdaSeq init.dA0 init.dG0 init.dH0 k :=
    fsdaBandedSeq_eq_sdaSeq init.dA0 hdG hdH
  simp_rw [heq]
  have hA := sdaSeq_A_decay_of_realSpectralRadius_lt_one hdG hdH hXD hYD hdareD hdualD hSD
  have hH := sdaSeq_H_decay_of_realSpectralRadius_lt_one hdG hdH hXD hYD hdareD hdualD hSD
  have hG := sdaSeq_G_decay_of_realSpectralRadius_lt_one hdG hdH hXD hYD hdareD hdualD hTD
  exact ⟨hA.2.1, hH.2.1, hG.2.1, hA.2.2, hH.2.2.2, hG.2.2.2.2⟩

end RepairedCorollary22

/-! ### 4. Joint Witness Verification on `finTwoTridiagDareWitness` -/

section WitnessInstantiation

/-- Nonzero nonsymmetric `2 × 2` state matrix `A` from `finTwoTridiagDareWitness`. -/
noncomputable def finTwoA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 0

/-- Non-diagonal positive definite `2 × 2` matrix `G` from `finTwoTridiagDareWitness`. -/
noncomputable def finTwoG : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 / 4
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 3 / 4 else -(1 / 4)

/-- Non-diagonal positive definite `2 × 2` matrix `H` from `finTwoTridiagDareWitness`. -/
noncomputable def finTwoH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 3 / 2
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 / 2 else -(1 / 2)

/-- Exact positive definite DARE solution `X` from `finTwoTridiagDareWitness`. -/
noncomputable def finTwoX : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (3 / 2 : ℝ) else -(1 / 2)

/-- Exact positive definite dual DARE solution `Y` from `finTwoTridiagDareWitness`. -/
noncomputable def finTwoY : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (3 / 4 : ℝ) else -(1 / 4)

private noncomputable def finTwoS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 3 / 4
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 / 4 else 0

private noncomputable def finTwoT : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 / 4
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 3 / 4 else 0

private theorem finTwoS_pow_succ (k : ℕ) :
    finTwoS ^ (k + 1) = Matrix.of fun i j : Fin 2 ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 3 * (1 / 4 : ℝ) ^ (k + 1)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then (1 / 4 : ℝ) ^ (k + 1) else 0 := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoS]; norm_num
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finTwoS, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]; ring

private theorem finTwoT_pow_succ (k : ℕ) :
    finTwoT ^ (k + 1) = Matrix.of fun i j : Fin 2 ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 / 4 : ℝ) ^ (k + 1)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 3 * (1 / 4 : ℝ) ^ (k + 1) else 0 := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoT]; norm_num
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finTwoT, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]; ring

private theorem finTwoS_l1OpNorm_pow_succ_le (k : ℕ) :
    (finTwoS ^ (k + 1)).l1OpNorm ≤ (1 / 4 : ℝ) ^ k := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hcol : ∀ j : Fin 2,
      ((∑ i : Fin 2, ‖(finTwoS ^ (k + 1)) i j‖₊ : NNReal) : ℝ) ≤ (1 / 4 : ℝ) ^ k := by
    intro j
    rw [NNReal.coe_sum, finTwoS_pow_succ]
    fin_cases j
    · simp only [Fin.sum_univ_two, Matrix.of_apply, coe_nnNorm, Real.norm_eq_abs]
      norm_num
    · simp only [Fin.sum_univ_two, Matrix.of_apply, coe_nnNorm, Real.norm_eq_abs]
      norm_num
      rw [pow_succ]
      linarith
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 2))
    ⟨0, Finset.mem_univ _⟩ (fun j : Fin 2 ↦ ∑ i : Fin 2, ‖(finTwoS ^ (k + 1)) i j‖₊)
  rw [hj₀]
  exact hcol j₀

private theorem finTwoT_l1OpNorm_pow_succ_le (k : ℕ) :
    (finTwoT ^ (k + 1)).l1OpNorm ≤ (1 / 4 : ℝ) ^ k := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hcol : ∀ j : Fin 2,
      ((∑ i : Fin 2, ‖(finTwoT ^ (k + 1)) i j‖₊ : NNReal) : ℝ) ≤ (1 / 4 : ℝ) ^ k := by
    intro j
    rw [NNReal.coe_sum, finTwoT_pow_succ]
    fin_cases j
    · simp only [Fin.sum_univ_two, Matrix.of_apply, coe_nnNorm, Real.norm_eq_abs]
      norm_num
      rw [pow_succ]
      linarith
    · simp only [Fin.sum_univ_two, Matrix.of_apply, coe_nnNorm, Real.norm_eq_abs]
      norm_num
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 2))
    ⟨0, Finset.mem_univ _⟩ (fun j : Fin 2 ↦ ∑ i : Fin 2, ‖(finTwoT ^ (k + 1)) i j‖₊)
  rw [hj₀]
  exact hcol j₀

private theorem realSpectralRadius_le_quarter_of_l1OpNorm_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hle : ∀ k : ℕ, (M ^ (k + 1)).l1OpNorm ≤ (1 / 4 : ℝ) ^ k) :
    M.realSpectralRadius ≤ 1 / 4 := by
  have hlimM := M.tendsto_l1OpNorm_pow_one_div_realSpectralRadius
  have hlim4 : Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (1 / 4 : ℝ))
      atTop (𝓝 (1 / 4)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h4 : Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 ((4 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num)).tendsto.comp hinv
    rw [Real.rpow_zero] at h4
    simpa only [one_mul] using h4.mul tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlimM hlim4 ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsub : (M ^ (m + 1)).l1OpNorm ≤ 4 * (1 / 4 : ℝ) ^ (m + 1) := by
    calc (M ^ (m + 1)).l1OpNorm ≤ (1 / 4 : ℝ) ^ m := hle m
      _ = 4 * (1 / 4 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hrhs : (4 * (1 / 4 : ℝ) ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) =
      (4 : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (1 / 4 : ℝ) (m + 1), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  calc ((M ^ (m + 1)).l1OpNorm) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
      ≤ (4 * (1 / 4 : ℝ) ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Matrix.l1OpNorm_nonneg _) hsub (by positivity)
    _ = (4 : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * (1 / 4 : ℝ) := hrhs

/-- Joint instantiation of the Lin–Xu monotone convergence, Schur stability, strict
spectral-radius contraction (`S.realSpectralRadius ≤ 1 / 4 < 1`, `T.realSpectralRadius ≤ 1 / 4
< 1`), and asymptotic decay theorems on the non-diagonal `2 × 2` witness
`finTwoTridiagDareWitness`. -/
theorem finTwoTridiagDareWitness_convergence :
    let S := sdaClosedLoopS finTwoA finTwoG finTwoX
    let T := sdaClosedLoopT finTwoA finTwoH finTwoY
    S.IsSchurStable ∧ T.IsSchurStable ∧
      S.realSpectralRadius ≤ 1 / 4 ∧ T.realSpectralRadius ≤ 1 / 4 ∧
      S.realSpectralRadius < 1 ∧ T.realSpectralRadius < 1 ∧
      Tendsto (fun k ↦ (sdaSeq finTwoA finTwoG finTwoH k).1) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (sdaSeq finTwoA finTwoG finTwoH k).2.2) atTop (𝓝 finTwoX) ∧
      Tendsto (fun k ↦ (sdaSeq finTwoA finTwoG finTwoH k).2.1) atTop (𝓝 finTwoY) ∧
      (∀ k : ℕ, (sdaSeq finTwoA finTwoG finTwoH k).1 =
        (1 + (sdaSeq finTwoA finTwoG finTwoH k).2.1 * finTwoX) * S ^ (2 ^ k)) := by
  have hw := finTwoTridiagDareWitness
  dsimp only at hw
  rcases hw with ⟨_, hGpd, hHpd, hXpd, hYpd, hdare, hdual, hS_eq, hT_eq⟩
  have hS_rad : (sdaClosedLoopS finTwoA finTwoG finTwoX).realSpectralRadius ≤ 1 / 4 := by
    rw [show sdaClosedLoopS finTwoA finTwoG finTwoX = finTwoS from hS_eq]
    exact realSpectralRadius_le_quarter_of_l1OpNorm_le finTwoS_l1OpNorm_pow_succ_le
  have hT_rad : (sdaClosedLoopT finTwoA finTwoH finTwoY).realSpectralRadius ≤ 1 / 4 := by
    rw [show sdaClosedLoopT finTwoA finTwoH finTwoY = finTwoT from hT_eq]
    exact realSpectralRadius_le_quarter_of_l1OpNorm_le finTwoT_l1OpNorm_pow_succ_le
  have hS_lt : (sdaClosedLoopS finTwoA finTwoG finTwoX).realSpectralRadius < 1 := by linarith
  have hT_lt : (sdaClosedLoopT finTwoA finTwoH finTwoY).realSpectralRadius < 1 := by linarith
  have hS_schur : (sdaClosedLoopS finTwoA finTwoG finTwoX).IsSchurStable := by
    rw [Matrix.isSchurStable_iff]
    refine tendsto_zero_of_l1OpNorm_tendsto_zero ?_
    refine squeeze_zero (g := fun k ↦ (4 : ℝ) * (1 / 4 : ℝ) ^ k)
      (fun k ↦ Matrix.l1OpNorm_nonneg _) (fun k ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa only [pow_zero, mul_one] using (l1OpNorm_one_le (N := 2)).trans (by norm_num)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [show sdaClosedLoopS finTwoA finTwoG finTwoX = finTwoS from hS_eq]
        exact (finTwoS_l1OpNorm_pow_succ_le m).trans_eq (by rw [pow_succ]; ring)
    · simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
  have hT_schur : (sdaClosedLoopT finTwoA finTwoH finTwoY).IsSchurStable := by
    rw [Matrix.isSchurStable_iff]
    refine tendsto_zero_of_l1OpNorm_tendsto_zero ?_
    refine squeeze_zero (g := fun k ↦ (4 : ℝ) * (1 / 4 : ℝ) ^ k)
      (fun k ↦ Matrix.l1OpNorm_nonneg _) (fun k ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa only [pow_zero, mul_one] using (l1OpNorm_one_le (N := 2)).trans (by norm_num)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [show sdaClosedLoopT finTwoA finTwoH finTwoY = finTwoT from hT_eq]
        exact (finTwoT_l1OpNorm_pow_succ_le m).trans_eq (by rw [pow_succ]; ring)
    · simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
  have hA := sdaSeq_A_decay_of_realSpectralRadius_lt_one
    hGpd.posSemidef hHpd.posSemidef hXpd hYpd hdare hdual hS_lt
  have hH := sdaSeq_H_decay_of_realSpectralRadius_lt_one
    hGpd.posSemidef hHpd.posSemidef hXpd hYpd hdare hdual hS_lt
  have hG := sdaSeq_G_decay_of_realSpectralRadius_lt_one
    hGpd.posSemidef hHpd.posSemidef hXpd hYpd hdare hdual hT_lt
  exact ⟨hS_schur, hT_schur, hS_rad, hT_rad, hS_lt, hT_lt, hA.2.1, hH.2.1, hG.2.1,
    fun k ↦ linXu_item1 hGpd.posSemidef hHpd.posSemidef hXpd hdare k⟩

end WitnessInstantiation

end Papers.arxiv_2107_11708

end


