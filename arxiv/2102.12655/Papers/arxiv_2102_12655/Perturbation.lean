module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.FidelityPhase
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Perturbation Theory and Smooth Spectral Projections

This module proves Weyl's inequality (Eq. (7)), the rigorous spectral-projector derivative bound
(Lemma 1, Jansen–Ruskai–Seiler), reduced resolvent calculus, the Hellmann–Feynman derivative
formula, and smooth spectral projections via matrix fractional powers from Changhao Yi and
Elizabeth Crosson, *Spectral Analysis of Product Formulas for Quantum Simulation*
(`arXiv:2102.12655`).

## Main results

* `weyl_eigenvalue_bound`: Eq. (7) (`main.tex:120`), recalling Weyl's inequality
  $|\widetilde{E}_k - E_k| \le \|\widetilde{H} - H\|$.
* `spectralProj_deriv_norm_le` and `spectralProj_deriv_norm_le_within`: Lemma 1
  (`main.tex:125-135`), proving $\|P'(s)\| \le \sqrt{m} \|H'(s)\| / \lambda$.
* `reducedResolvent`, `reducedResolvent_props`, `eigenproj_deriv_formulas`, and
  `hasDerivWithinAt_eigenvalue_eq_trace`: reduced resolvent calculus and Hellmann–Feynman
  derivative formula for an isolated eigenprojection.
* `intervalSpectralProj`, `intervalSpectralProj_spectral`, `isSpectralProj_intervalSpectralProj`,
  and `contDiffWithinAt_intervalSpectralProj`: $C^k$-smooth spectral projections for gapped
  Hermitian paths.
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ContDiff

section PerturbationAndAdiabatic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local real normed algebra structure on complex matrices with the `ℓ²` operator norm. -/
private noncomputable local instance instL2OpNormedAlgebraReal : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Eq. (7) (`main.tex:120`): Weyl's inequality for Hermitian matrices,
`|Ẽ_k - E_k| ≤ ‖H̃ - H‖`. -/
theorem weyl_eigenvalue_bound {H H_tilde : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hHt : H_tilde.IsHermitian) (k : Fin (Fintype.card ι)) :
    |hHt.eigenvalues₀ k - hH.eigenvalues₀ k| ≤ ‖H_tilde - H‖ :=
  hHt.abs_eigenvalues₀_sub_le_norm hH k

/-- An orthogonal projector has operator norm `1` if nonzero (and `≤ 1` always). -/
theorem norm_isOrthoProj_le_one {P : Matrix ι ι ℂ} (hP : IsOrthoProj P) : ‖P‖ ≤ 1 := by
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) P = (LinearMap.range P.toEuclideanLin).starProjection :=
    isOrthoProj_toEuclideanCLM_eq_starProjection hP
  rw [← Matrix.l2_opNorm_toEuclideanCLM, h1]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using Submodule.norm_starProjection_apply_le _ v

/-- A nonzero orthogonal projector has operator norm equal to `1`. -/
theorem norm_isOrthoProj_eq_one {P : Matrix ι ι ℂ} (hP : IsOrthoProj P) (hne : P ≠ 0) :
    ‖P‖ = 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hP.isHermitian.eq, hP.mul_self] at h1
    exact h1.symm
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hne
  nlinarith

/-- For a spectral projector `P` of a Hermitian matrix `H`, `H` maps `range P` into itself. -/
private lemma mapsTo_range_of_isSpectralProj {H P : Matrix ι ι ℂ} (hP : IsSpectralProj H P)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ LinearMap.range P.toEuclideanLin) :
    H.toEuclideanLin x ∈ LinearMap.range P.toEuclideanLin := by
  rcases hx with ⟨v, rfl⟩
  refine ⟨H.toEuclideanLin v, ?_⟩
  rw [← toEuclideanLin_mul, ← toEuclideanLin_mul, hP.comm]

/-- For a spectral projector `P` of a Hermitian matrix `H`, `H` maps `(range P)ᗮ` into itself. -/
private lemma mapsTo_orthogonal_of_isSpectralProj {H P : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hP : IsSpectralProj H P)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ (LinearMap.range P.toEuclideanLin)ᗮ) :
    H.toEuclideanLin x ∈ (LinearMap.range P.toEuclideanLin)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [inner_toEuclideanLin_hermitian hH]
  exact hx (H.toEuclideanLin u) (mapsTo_range_of_isSpectralProj hP hu)

/-- Algebraic core of Lemma 1 (`main.tex:125-135`): if `H` is Hermitian, `P` is a spectral
projector of `H` of rank `m` with spectral gap `g > 0`, and `P'` is Hermitian satisfying
`P' * P + P * P' = P'` and `H' * P + H * P' = P' * H + P * H'`, then
`‖P'‖ ≤ √m * ‖H'‖ / g`. -/
theorem spectralProj_deriv_norm_le_of_alg {H P H' P' : Matrix ι ι ℂ} {g : ℝ} {m : ℕ}
    (hH : H.IsHermitian) (hP : IsSpectralProj H P) (hgap : HasSpectralGap H P g)
    (hrank : Module.finrank ℂ (LinearMap.range P.toEuclideanLin) = m)
    (hP'_herm : P'.IsHermitian)
    (hP'_idem : P' * P + P * P' = P')
    (hcomm : H' * P + H * P' = P' * H + P * H') :
    ‖P'‖ ≤ Real.sqrt m * ‖H'‖ / g := by
  set Q : Matrix ι ι ℂ := 1 - P
  have hQ : IsOrthoProj Q := isOrthoProj_one_sub hP.toIsOrthoProj
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP.mul_self]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP.mul_self]
  have hPP'P : P * P' * P = 0 := by
    have h1 : P * (P' * P + P * P') * P = P * P' * P := by rw [hP'_idem]
    have h2 : P * (P' * P + P * P') * P = P * P' * P + P * P' * P := by
      simp only [mul_add, add_mul, Matrix.mul_assoc]
      rw [hP.mul_self, ← Matrix.mul_assoc P P, hP.mul_self]
    have h3 : P * P' * P + P * P' * P = P * P' * P := h2.symm.trans h1
    simpa using congrArg (fun M => M - P * P' * P) h3
  have hQP'Q : Q * P' * Q = 0 := by
    have h1 : Q * P' * Q = Q * (P' * P + P * P') * Q := by rw [hP'_idem]
    rw [h1]
    simp only [mul_add, add_mul, Matrix.mul_assoc, hPQ, Matrix.mul_zero]
    rw [← Matrix.mul_assoc Q P, hQP, Matrix.zero_mul, zero_add]
  set X : Matrix ι ι ℂ := P * P' * Q
  have hP'_split : P' = X + Xᴴ := by
    have hXstar : Xᴴ = Q * P' * P := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.isHermitian.eq,
        hQ.isHermitian.eq, hP'_herm.eq, Matrix.mul_assoc]
    have hdecomp : P' = (P + Q) * P' * (P + Q) := by simp [Q]
    calc
      P' = (P + Q) * P' * (P + Q) := hdecomp
      _ = P * P' * P + Q * P' * P + (P * P' * Q + Q * P' * Q) := by
          simp only [add_mul, mul_add]
      _ = X + Xᴴ := by
          rw [hPP'P, hQP'Q, zero_add, add_zero, hXstar, add_comm]
  -- Step 1: `‖P'‖ ≤ ‖X‖` by orthogonality of `ran P` and `ran Q`.
  have hP'_le_X : ‖P'‖ ≤ ‖X‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v => ?_
    rw [Matrix.toEuclideanCLM_apply]
    set v₁ := P.toEuclideanLin v
    set v₂ := Q.toEuclideanLin v
    have hv_split : v = v₁ + v₂ := by
      simp only [v₁, v₂, Q, map_sub, LinearMap.sub_apply, toEuclideanLin_one]
      abel
    have horth_v : inner ℂ v₁ v₂ = 0 := by
      rw [← inner_toEuclideanLin_hermitian hP.isHermitian, ← toEuclideanLin_mul, hPQ,
        map_zero, LinearMap.zero_apply, inner_zero_right]
    have hpyth_v : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
      conv_lhs => rw [hv_split]
      have hsq := norm_add_sq (𝕜 := ℂ) v₁ v₂
      rw [horth_v] at hsq
      simpa using hsq
    have hXv : X.toEuclideanLin v = X.toEuclideanLin v₂ := by
      have hXQ : X * Q = X := by simp only [X, Matrix.mul_assoc, hQ.mul_self]
      conv_lhs => rw [← hXQ, toEuclideanLin_mul]
    have hXsv : Xᴴ.toEuclideanLin v = Xᴴ.toEuclideanLin v₁ := by
      have hXsP : Xᴴ * P = Xᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.isHermitian.eq,
          hQ.isHermitian.eq, hP'_herm.eq, Matrix.mul_assoc, Matrix.mul_assoc, hP.mul_self]
      conv_lhs => rw [← hXsP, toEuclideanLin_mul]
    have horth_out : inner ℂ (X.toEuclideanLin v₂) (Xᴴ.toEuclideanLin v₁) = 0 := by
      have hPX : P * X = X := by
        simp only [X, ← Matrix.mul_assoc, hP.mul_self]
      have hQXs : Q * Xᴴ = Xᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.isHermitian.eq,
          hQ.isHermitian.eq, hP'_herm.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ.mul_self,
          Matrix.mul_assoc]
      calc
        inner ℂ (X.toEuclideanLin v₂) (Xᴴ.toEuclideanLin v₁)
            = inner ℂ ((P * X).toEuclideanLin v₂) ((Q * Xᴴ).toEuclideanLin v₁) := by
              rw [hPX, hQXs]
        _ = inner ℂ (P.toEuclideanLin (X.toEuclideanLin v₂))
              (Q.toEuclideanLin (Xᴴ.toEuclideanLin v₁)) := by
              rw [toEuclideanLin_mul P X, toEuclideanLin_mul Q Xᴴ]
        _ = inner ℂ (X.toEuclideanLin v₂) ((P * Q).toEuclideanLin (Xᴴ.toEuclideanLin v₁)) := by
              rw [← inner_toEuclideanLin_hermitian hP.isHermitian, ← toEuclideanLin_mul P Q]
        _ = 0 := by rw [hPQ, map_zero, LinearMap.zero_apply, inner_zero_right]
    have hP'v_sq : ‖P'.toEuclideanLin v‖ ^ 2 =
        ‖X.toEuclideanLin v₂‖ ^ 2 + ‖Xᴴ.toEuclideanLin v₁‖ ^ 2 := by
      rw [hP'_split, map_add, LinearMap.add_apply, hXv, hXsv]
      have hsq := norm_add_sq (𝕜 := ℂ) (X.toEuclideanLin v₂) (Xᴴ.toEuclideanLin v₁)
      rw [horth_out] at hsq
      simpa using hsq
    have hb1 : ‖X.toEuclideanLin v₂‖ ≤ ‖X‖ * ‖v₂‖ := by
      have h := Matrix.l2_opNorm_mulVec X v₂
      exact h
    have hb2 : ‖Xᴴ.toEuclideanLin v₁‖ ≤ ‖X‖ * ‖v₁‖ := by
      have h := Matrix.l2_opNorm_mulVec Xᴴ v₁
      rwa [Matrix.l2_opNorm_conjTranspose] at h
    have hsq_le : ‖P'.toEuclideanLin v‖ ^ 2 ≤ (‖X‖ * ‖v‖) ^ 2 := by
      rw [hP'v_sq, mul_pow, hpyth_v, mul_add]
      have h1 : ‖X.toEuclideanLin v₂‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖v₂‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hb1 2
      have h2 : ‖Xᴴ.toEuclideanLin v₁‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖v₁‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hb2 2
      linarith
    have hprod_nonneg : 0 ≤ ‖X‖ * ‖v‖ := mul_nonneg (norm_nonneg X) (norm_nonneg v)
    nlinarith [norm_nonneg (P'.toEuclideanLin v), hprod_nonneg]
  -- Step 2: Sylvester equation `H * X - X * H = P * H' * Q`.
  have hsylv : H * X - X * H = P * H' * Q := by
    have h1 : P * (H' * P + H * P') * Q = P * (P' * H + P * H') * Q := by rw [hcomm]
    have hHQ : H * Q = Q * H := by
      simp only [Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hP.comm]
    have hlhs : P * (H' * P + H * P') * Q = H * X := by
      simp only [mul_add, add_mul, Matrix.mul_assoc, hPQ, Matrix.mul_zero, zero_add]
      rw [← Matrix.mul_assoc P H, ← hP.comm, Matrix.mul_assoc]
      simp only [X, Matrix.mul_assoc]
    have hrhs : P * (P' * H + P * H') * Q = X * H + P * H' * Q := by
      simp only [mul_add, add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP.mul_self, Matrix.mul_assoc]
      congr 1
      rw [← hHQ]
      simp only [Matrix.mul_assoc]
    rw [hlhs, hrhs] at h1
    exact sub_eq_of_eq_add' h1
  -- Step 3: Adapted orthonormal eigenbases of `H` on `U = range P` and `Uᗮ = range Q`.
  set U : Submodule ℂ (EuclideanSpace ℂ ι) := LinearMap.range P.toEuclideanLin
  set k : ℕ := Module.finrank ℂ Uᗮ
  let TU : U →ₗ[ℂ] U :=
    { toFun := fun x => ⟨H.toEuclideanLin x.1, mapsTo_range_of_isSpectralProj hP x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  let TV : Uᗮ →ₗ[ℂ] Uᗮ :=
    { toFun := fun x => ⟨H.toEuclideanLin x.1, mapsTo_orthogonal_of_isSpectralProj hH hP x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hTU_symm : TU.IsSymmetric := fun x y => by
    change inner ℂ (H.toEuclideanLin x.1) y.1 = inner ℂ x.1 (H.toEuclideanLin y.1)
    exact (inner_toEuclideanLin_hermitian hH x.1 y.1).symm
  have hTV_symm : TV.IsSymmetric := fun x y => by
    change inner ℂ (H.toEuclideanLin x.1) y.1 = inner ℂ x.1 (H.toEuclideanLin y.1)
    exact (inner_toEuclideanLin_hermitian hH x.1 y.1).symm
  set bU : OrthonormalBasis (Fin m) ℂ U := hTU_symm.eigenvectorBasis hrank
  set bV : OrthonormalBasis (Fin k) ℂ Uᗮ := hTV_symm.eigenvectorBasis rfl
  set a : Fin m → ℝ := hTU_symm.eigenvalues hrank
  set b : Fin k → ℝ := hTV_symm.eigenvalues rfl
  have hbU_P : ∀ i : Fin m,
      P.toEuclideanLin (bU i : EuclideanSpace ℂ ι) = (bU i : EuclideanSpace ℂ ι) := by
    intro i
    have hclm := isOrthoProj_toEuclideanCLM_eq_starProjection hP.toIsOrthoProj
    rw [← Matrix.toEuclideanCLM_apply, hclm]
    exact Submodule.starProjection_eq_self_iff.mpr (bU i).2
  have hbV_P : ∀ j : Fin k, P.toEuclideanLin (bV j : EuclideanSpace ℂ ι) = 0 := by
    intro j
    have hclm := isOrthoProj_toEuclideanCLM_eq_starProjection hP.toIsOrthoProj
    rw [← Matrix.toEuclideanCLM_apply, hclm]
    exact (Submodule.starProjection_apply_eq_zero_iff U).mpr (bV j).2
  have hbV_Q : ∀ j : Fin k,
      Q.toEuclideanLin (bV j : EuclideanSpace ℂ ι) = (bV j : EuclideanSpace ℂ ι) := by
    intro j
    simp [Q, map_sub, hbV_P j]
  have hbU_H : ∀ i : Fin m, H.toEuclideanLin (bU i : EuclideanSpace ℂ ι) =
      (a i : ℂ) • (bU i : EuclideanSpace ℂ ι) := by
    intro i
    have h := congrArg Subtype.val (hTU_symm.apply_eigenvectorBasis hrank i)
    change H.toEuclideanLin (bU i : EuclideanSpace ℂ ι) = a i • (bU i : EuclideanSpace ℂ ι) at h
    rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hbV_H : ∀ j : Fin k, H.toEuclideanLin (bV j : EuclideanSpace ℂ ι) =
      (b j : ℂ) • (bV j : EuclideanSpace ℂ ι) := by
    intro j
    have h := congrArg Subtype.val (hTV_symm.apply_eigenvectorBasis rfl j)
    change H.toEuclideanLin (bV j : EuclideanSpace ℂ ι) = b j • (bV j : EuclideanSpace ℂ ι) at h
    rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hgap_ab : ∀ (i : Fin m) (j : Fin k), g ≤ |a i - b j| := by
    intro i j
    have hui : (bU i : EuclideanSpace ℂ ι) ≠ 0 := by
      have h1 : ‖(bU i : EuclideanSpace ℂ ι)‖ = 1 := bU.orthonormal.1 i
      intro h0
      simp [h0] at h1
    have hvj : (bV j : EuclideanSpace ℂ ι) ≠ 0 := by
      have h1 : ‖(bV j : EuclideanSpace ℂ ι)‖ = 1 := bV.orthonormal.1 j
      intro h0
      simp [h0] at h1
    exact hgap.gap_le (bU i) (bV j) (a i) (b j) hui hvj (hbU_P i) (hbV_P j) (hbU_H i) (hbV_H j)
  -- Step 4: Entrywise Sylvester identity `|⟨u_i, X w_j⟩| ≤ |⟨u_i, H' w_j⟩| / g`.
  have hentry : ∀ (i : Fin m) (j : Fin k),
      ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ ≤
        ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
          (H'.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ / g := by
    intro i j
    have hid : ((a i - b j : ℝ) : ℂ) *
        inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι)) =
        inner ℂ (bU i : EuclideanSpace ℂ ι) (H'.toEuclideanLin (bV j : EuclideanSpace ℂ ι)) := by
      have h1 : inner ℂ (bU i : EuclideanSpace ℂ ι) ((H * X - X * H).toEuclideanLin (bV j)) =
          inner ℂ (bU i : EuclideanSpace ℂ ι) ((P * H' * Q).toEuclideanLin (bV j)) := by
        rw [hsylv]
      have hl : inner ℂ (bU i : EuclideanSpace ℂ ι) ((H * X - X * H).toEuclideanLin (bV j)) =
          ((a i - b j : ℝ) : ℂ) *
            inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin (bV j)) := by
        rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_mul H X,
          toEuclideanLin_mul X H, inner_toEuclideanLin_hermitian hH, hbU_H i, hbV_H j, map_smul,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_sub, sub_mul]
      have hr : inner ℂ (bU i : EuclideanSpace ℂ ι) ((P * H' * Q).toEuclideanLin (bV j)) =
          inner ℂ (bU i : EuclideanSpace ℂ ι) (H'.toEuclideanLin (bV j)) := by
        rw [toEuclideanLin_mul (P * H') Q, toEuclideanLin_mul P H',
          inner_toEuclideanLin_hermitian hP.isHermitian, hbU_P i, hbV_Q j]
      rw [hl, hr] at h1
      exact h1
    have hnorm := congrArg norm hid
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hgap_ij := hgap_ab i j
    rw [le_div_iff₀ hgap.pos]
    calc
      ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin (bV j))‖ * g
          = g * ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin (bV j))‖ := mul_comm _ _
      _ ≤ |a i - b j| * ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin (bV j))‖ :=
          mul_le_mul_of_nonneg_right hgap_ij (norm_nonneg _)
      _ = ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (H'.toEuclideanLin (bV j))‖ := hnorm
  -- Step 5: Bound `‖X‖ ≤ √m * ‖H'‖ / g` via Cauchy–Schwarz + Parseval on `bV`.
  have hX_le : ‖X‖ ≤ Real.sqrt m * ‖H'‖ / g := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    have hg_nonneg : 0 ≤ g := hgap.pos.le
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [Matrix.toEuclideanCLM_apply]
    set w : Uᗮ := ⟨Q.toEuclideanLin v, by
      have h1 : Q.toEuclideanLin v = Uᗮ.starProjection v := by
        rw [← Matrix.toEuclideanCLM_apply, isOrthoProj_one_sub_toEuclideanCLM hP.toIsOrthoProj]
      rw [h1]
      exact Submodule.starProjection_apply_mem Uᗮ v⟩
    have hw_norm : ‖(w : EuclideanSpace ℂ ι)‖ ≤ ‖v‖ := by
      have h1 : (w : EuclideanSpace ℂ ι) = Uᗮ.starProjection v := by
        change Q.toEuclideanLin v = Uᗮ.starProjection v
        rw [← Matrix.toEuclideanCLM_apply, isOrthoProj_one_sub_toEuclideanCLM hP.toIsOrthoProj]
      rw [h1]
      exact Submodule.norm_starProjection_apply_le Uᗮ v
    have hXv_eq : X.toEuclideanLin v = X.toEuclideanLin (w : EuclideanSpace ℂ ι) := by
      have hXQ : X * Q = X := by simp only [X, Matrix.mul_assoc, hQ.mul_self]
      conv_lhs => rw [← hXQ, toEuclideanLin_mul]
    have hXv_mem : X.toEuclideanLin v ∈ U := by
      refine ⟨(P' * Q).toEuclideanLin v, ?_⟩
      rw [← toEuclideanLin_mul, ← Matrix.mul_assoc]
    set yU : U := ⟨X.toEuclideanLin v, hXv_mem⟩
    have hyU_sq : ‖X.toEuclideanLin v‖ ^ 2 =
        ∑ i : Fin m, ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin v)‖ ^ 2 := by
      have hp := bU.sum_sq_norm_inner_right yU
      simpa [yU] using hp.symm
    have hrow : ∀ i : Fin m,
        ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin v)‖ ^ 2 ≤
          ‖v‖ ^ 2 * (‖H'‖ / g) ^ 2 := by
      intro i
      have hw_repr : (w : EuclideanSpace ℂ ι) =
          ∑ j : Fin k, inner ℂ (bV j) w • (bV j : EuclideanSpace ℂ ι) := by
        have h := congrArg Subtype.val (bV.sum_repr' w).symm
        simpa using h
      have hinner_exp : inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin v) =
          ∑ j : Fin k, inner ℂ (bV j) w *
            inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι)) := by
        rw [hXv_eq, hw_repr, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, inner_smul_right]
      have hcs : ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin v)‖ ^ 2 ≤
          (∑ j : Fin k, ‖inner ℂ (bV j) w‖ ^ 2) *
            (∑ j : Fin k, ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
              (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ ^ 2) := by
        rw [hinner_exp]
        have htri : ‖∑ j : Fin k, inner ℂ (bV j) w *
            inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ ≤
            ∑ j : Fin k, ‖inner ℂ (bV j) w‖ *
              ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
                (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ := by
          calc
            _ ≤ ∑ j : Fin k, ‖inner ℂ (bV j) w *
                inner ℂ (bU i : EuclideanSpace ℂ ι)
                  (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ :=
              norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun j _ => norm_mul _ _
        calc
          _ ≤ (∑ j : Fin k, ‖inner ℂ (bV j) w‖ *
              ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
                (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hsum_w : ∑ j : Fin k, ‖inner ℂ (bV j) w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [bV.sum_sq_norm_inner_right w]
        exact pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
      have hsum_X : ∑ j : Fin k, ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
          (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ ^ 2 ≤ (‖H'‖ / g) ^ 2 := by
        have h1 : ∑ j : Fin k, ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
            (X.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ ^ 2 ≤
            ∑ j : Fin k, (‖inner ℂ (bU i : EuclideanSpace ℂ ι)
              (H'.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ / g) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
        have hparseval : ∑ j : Fin k, ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
            (H'.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ ^ 2 ≤ ‖H'‖ ^ 2 := by
          set z : EuclideanSpace ℂ ι := H'ᴴ.toEuclideanLin (bU i : EuclideanSpace ℂ ι)
          set zV : Uᗮ := ⟨Uᗮ.starProjection z, Submodule.starProjection_apply_mem Uᗮ z⟩
          have hterm : ∀ j : Fin k,
              ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
                (H'.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ =
                ‖inner ℂ (bV j) zV‖ := by
            intro j
            have ha := Matrix.toEuclideanLin_conjTranspose_eq_adjoint H'
            have hb := LinearMap.adjoint_inner_left (A := H'.toEuclideanLin)
              (bV j : EuclideanSpace ℂ ι) (bU i : EuclideanSpace ℂ ι)
            rw [← ha] at hb
            have hproj : inner ℂ (bV j : EuclideanSpace ℂ ι) (Uᗮ.starProjection z) =
                inner ℂ (bV j : EuclideanSpace ℂ ι) z := by
              have h1 := Submodule.inner_starProjection_left_eq_right Uᗮ
                (bV j : EuclideanSpace ℂ ι) z
              rw [Submodule.starProjection_eq_self_iff.mpr (bV j).2] at h1
              exact h1.symm
            rw [← hb, norm_inner_symm]
            change ‖inner ℂ (bV j : EuclideanSpace ℂ ι) z‖ =
              ‖inner ℂ (bV j : EuclideanSpace ℂ ι) (Uᗮ.starProjection z)‖
            rw [hproj]
          simp_rw [hterm]
          rw [bV.sum_sq_norm_inner_right zV]
          have hz_le : ‖(zV : EuclideanSpace ℂ ι)‖ ≤ ‖H'‖ := by
            calc
              ‖Uᗮ.starProjection z‖ ≤ ‖z‖ := Submodule.norm_starProjection_apply_le Uᗮ z
              _ ≤ ‖H'ᴴ‖ * ‖(bU i : EuclideanSpace ℂ ι)‖ := Matrix.l2_opNorm_mulVec H'ᴴ _
              _ = ‖H'‖ := by
                have hb1 : ‖(bU i : EuclideanSpace ℂ ι)‖ = 1 := bU.orthonormal.1 i
                rw [Matrix.l2_opNorm_conjTranspose, hb1, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) hz_le 2
        calc
          _ ≤ ∑ j : Fin k, (‖inner ℂ (bU i : EuclideanSpace ℂ ι)
              (H'.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ / g) ^ 2 := h1
          _ = (∑ j : Fin k, ‖inner ℂ (bU i : EuclideanSpace ℂ ι)
              (H'.toEuclideanLin (bV j : EuclideanSpace ℂ ι))‖ ^ 2) / g ^ 2 := by
            simp_rw [div_pow, ← Finset.sum_div]
          _ ≤ ‖H'‖ ^ 2 / g ^ 2 := div_le_div_of_nonneg_right hparseval (sq_nonneg g)
          _ = (‖H'‖ / g) ^ 2 := (div_pow _ _ 2).symm
      exact hcs.trans (mul_le_mul hsum_w hsum_X (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _))
    have hsq_total : ‖X.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt m * ‖H'‖ / g * ‖v‖) ^ 2 := by
      rw [hyU_sq]
      calc
        ∑ i : Fin m, ‖inner ℂ (bU i : EuclideanSpace ℂ ι) (X.toEuclideanLin v)‖ ^ 2
            ≤ ∑ _i : Fin m, ‖v‖ ^ 2 * (‖H'‖ / g) ^ 2 := Finset.sum_le_sum fun i _ => hrow i
        _ = (m : ℝ) * (‖v‖ ^ 2 * (‖H'‖ / g) ^ 2) := by simp
        _ = (Real.sqrt m * ‖H'‖ / g * ‖v‖) ^ 2 := by
          have hm : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          rw [div_pow]
          conv_rhs => rw [mul_pow, div_pow, mul_pow, hm]
          ring
    have hrhs_nonneg : 0 ≤ Real.sqrt m * ‖H'‖ / g * ‖v‖ := by
      have hg := hgap.pos.le
      positivity
    nlinarith [norm_nonneg (X.toEuclideanLin v)]
  exact hP'_le_X.trans hX_le

omit [Fintype ι] [DecidableEq ι] in
/-- Differentiating a path of Hermitian matrices yields a Hermitian derivative. -/
theorem isHermitian_of_hasDerivWithinAt {P : ℝ → Matrix ι ι ℂ} {P' : Matrix ι ι ℂ}
    {S : Set ℝ} {s : ℝ} (hS : UniqueDiffWithinAt ℝ S s) (hs : s ∈ S)
    (hHerm : ∀ u ∈ S, (P u).IsHermitian) (hP : HasDerivWithinAt P P' S s) :
    P'.IsHermitian := by
  ext i j
  let entryCLM : ∀ r c, Matrix ι ι ℂ →L[ℝ] ℂ := fun r c =>
    { toFun := fun A => A r c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply c).comp (continuous_apply r) }
  have hP_ent : ∀ r c, HasDerivWithinAt (fun u => P u r c) (P' r c) S s := fun r c =>
    HasFDerivAtFilter.of_isLittleOTVS <| by
      have h1 := (entryCLM r c).isBigOTVS_comp.trans_isLittleOTVS hP.isLittleOTVS
      convert h1 using 1
      ext ⟨u, v⟩
      change P u r c - P v r c - (u - v) • P' r c = (P u - P v - (u - v) • P') r c
      rfl
  have h1 : HasDerivWithinAt (fun u => star (P u j i)) (star (P' j i)) S s :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt s (hP_ent j i)
  have h2 : HasDerivWithinAt (fun u => star (P u j i)) (P' i j) S s := by
    refine (hP_ent i j).congr (fun u hu => ?_) ?_
    · exact congrFun (congrFun (hHerm u hu).eq i) j
    · exact congrFun (congrFun (hHerm s hs).eq i) j
  exact (h1.derivWithin hS).symm.trans (h2.derivWithin hS)

/-- Lemma 1 (`main.tex:125-135`, within-set version): for a differentiable family of Hermitian
matrices `H` and rank-`m` spectral projectors `P` on `S` with spectral gap `g > 0` at `s ∈ S`,
`‖P'‖ ≤ √m * ‖H'‖ / g`. -/
theorem spectralProj_deriv_norm_le_within {H P : ℝ → Matrix ι ι ℂ} {H' P' : Matrix ι ι ℂ}
    {S : Set ℝ} {s g : ℝ} {m : ℕ}
    (hS : UniqueDiffWithinAt ℝ S s) (hs : s ∈ S)
    (hHs : (H s).IsHermitian)
    (hP : ∀ u ∈ S, IsSpectralProj (H u) (P u))
    (hgap : HasSpectralGap (H s) (P s) g)
    (hrank : Module.finrank ℂ (LinearMap.range (P s).toEuclideanLin) = m)
    (hH' : HasDerivWithinAt H H' S s) (hP' : HasDerivWithinAt P P' S s) :
    ‖P'‖ ≤ Real.sqrt m * ‖H'‖ / g := by
  have hP'_herm : P'.IsHermitian :=
    isHermitian_of_hasDerivWithinAt hS hs (fun u hu => (hP u hu).isHermitian) hP'
  have hP'_idem : P' * P s + P s * P' = P' := by
    have h1 : HasDerivWithinAt (fun u => P u * P u) (P' * P s + P s * P') S s := hP'.mul hP'
    have h2 : HasDerivWithinAt (fun u => P u * P u) P' S s :=
      hP'.congr (fun u hu => (hP u hu).mul_self) (hP s hs).mul_self
    exact (h1.derivWithin hS).symm.trans (h2.derivWithin hS)
  have hcomm : H' * P s + H s * P' = P' * H s + P s * H' := by
    have h1 : HasDerivWithinAt (fun u => H u * P u) (H' * P s + H s * P') S s := hH'.mul hP'
    have h2 : HasDerivWithinAt (fun u => P u * H u) (P' * H s + P s * H') S s := hP'.mul hH'
    have h1' : HasDerivWithinAt (fun u => H u * P u) (P' * H s + P s * H') S s :=
      h2.congr (fun u hu => (hP u hu).comm) (hP s hs).comm
    exact (h1.derivWithin hS).symm.trans (h1'.derivWithin hS)
  exact spectralProj_deriv_norm_le_of_alg hHs (hP s hs) hgap hrank hP'_herm hP'_idem hcomm

/-- Lemma 1 (`main.tex:125-135`, Rigorous perturbation method): if `H` and its rank-`m` spectral
projector `P` are differentiable at `s` with spectral gap `g > 0`, then
`‖deriv P s‖ ≤ √m * ‖deriv H s‖ / g`. -/
theorem spectralProj_deriv_norm_le {H P : ℝ → Matrix ι ι ℂ} {s g : ℝ} {m : ℕ}
    (hHs : (H s).IsHermitian)
    (hP : ∀ u, IsSpectralProj (H u) (P u))
    (hgap : HasSpectralGap (H s) (P s) g)
    (hrank : Module.finrank ℂ (LinearMap.range (P s).toEuclideanLin) = m)
    (hH_diff : DifferentiableAt ℝ H s) (hP_diff : DifferentiableAt ℝ P s) :
    ‖deriv P s‖ ≤ Real.sqrt m * ‖deriv H s‖ / g :=
  spectralProj_deriv_norm_le_within uniqueDiffWithinAt_univ (Set.mem_univ s) hHs
    (fun u _ => hP u) hgap hrank
    hH_diff.hasDerivAt.hasDerivWithinAt hP_diff.hasDerivAt.hasDerivWithinAt

/-- Mean-value projector perturbation bound from Lemma 1 (Eq. (10), `main.tex:140-141`):
if `‖H'(s)‖ ≤ M` and gap `≥ g > 0` on `[a, b]` (`a ≤ b`), then
`‖P(b) - P(a)‖ ≤ (b - a) * √m * M / g`. -/
theorem spectralProj_norm_sub_le {H P : ℝ → Matrix ι ι ℂ} {a b g M : ℝ} {m : ℕ}
    (hab : a ≤ b)
    (hH_herm : ∀ s ∈ Set.Icc a b, (H s).IsHermitian)
    (hP : ∀ s ∈ Set.Icc a b, IsSpectralProj (H s) (P s))
    (hgap : ∀ s ∈ Set.Icc a b, HasSpectralGap (H s) (P s) g)
    (hrank : ∀ s ∈ Set.Icc a b, Module.finrank ℂ (LinearMap.range (P s).toEuclideanLin) = m)
    (hH_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ H s)
    (hP_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ P s)
    (hH'_bound : ∀ s ∈ Set.Icc a b, ‖deriv H s‖ ≤ M) :
    ‖P b - P a‖ ≤ (b - a) * (Real.sqrt m * M / g) := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hg : 0 < g := (hgap a ⟨le_refl a, hab⟩).pos
    have hbound : ∀ s ∈ Set.Icc a b, ‖deriv P s‖ ≤ Real.sqrt m * M / g := by
      intro s hs
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc a b) s :=
        uniqueDiffOn_Icc hlt s hs
      have h1 := spectralProj_deriv_norm_le_within huniq hs (hH_herm s hs) hP
        (hgap s hs) (hrank s hs) (hH_diff s hs).hasDerivAt.hasDerivWithinAt
        (hP_diff s hs).hasDerivAt.hasDerivWithinAt
      calc
        ‖deriv P s‖ ≤ Real.sqrt m * ‖deriv H s‖ / g := h1
        _ ≤ Real.sqrt m * M / g := by
          gcongr
          exact hH'_bound s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := P) (f' := deriv P) (s := Set.Icc a b)
      (fun s hs => (hP_diff s hs).hasDerivAt.hasDerivWithinAt)
      hbound (convex_Icc a b) ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩
    have hdist : ‖b - a‖ = b - a := by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [hdist, mul_comm] at hmvt
    exact hmvt

section ReducedResolvent

/-- Reduced resolvent `S = (H - E • 1 + P)⁻¹ * (1 - P)` associated with an isolated
eigenprojection `H * P = E • P`. -/
noncomputable def reducedResolvent (H P : Matrix ι ι ℂ) (E : ℝ) : Matrix ι ι ℂ :=
  (H - (E : ℂ) • 1 + P)⁻¹ * (1 - P)

/-- Under a spectral gap `g > 0` for `H * P = E • P`, the shifted operator `H - E • 1 + P` is
invertible (has nonzero determinant). -/
theorem isUnit_sub_smul_add_proj {H P : Matrix ι ι ℂ} {E g : ℝ}
    (hH : H.IsHermitian) (hP : IsSpectralProj H P)
    (hE : H * P = (E : ℂ) • P) (hgap : HasSpectralGap H P g) (hPne : P ≠ 0) :
    IsUnit (H - (E : ℂ) • 1 + P) := by
  set M : Matrix ι ι ℂ := H - (E : ℂ) • 1 + P
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq, hP.isHermitian.eq]
    simp [M]
  -- Show `M.toEuclideanLin` is injective, hence `M` is a unit.
  suffices hinj : Function.Injective M.toEuclideanLin by
    have hbi : Function.Bijective M.toEuclideanLin :=
      LinearMap.injective_iff_surjective.mp hinj |> fun hsur => ⟨hinj, hsur⟩
    have hdet : M.det ≠ 0 := by
      rw [← Matrix.det_toEuclideanCLM]
      have hunit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ) M).toLinearMap := by
        rw [Module.End.isUnit_iff]
        exact hbi
      exact (LinearMap.isUnit_iff_isUnit_det _).mp hunit |> IsUnit.ne_zero
    exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  rw [injective_iff_map_eq_zero]
  intro v hv
  set U := LinearMap.range P.toEuclideanLin
  have hMP : M * P = P := by
    simp only [M, add_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul, hE, hP.mul_self, sub_self,
      zero_add]
  have hMQ : M * (1 - P) = (H - (E : ℂ) • 1) * (1 - P) := by
    have hPQ : P * (1 - P) = 0 := by simp [mul_sub, hP.mul_self]
    simp only [M, add_mul, hPQ, add_zero]
  set v₁ := P.toEuclideanLin v
  set v₂ := (1 - P).toEuclideanLin v
  have hv1_eq : M.toEuclideanLin v₁ = v₁ := by
    rw [← toEuclideanLin_mul, hMP]
  have hPv_zero : v₁ = 0 := by
    have h1 : P.toEuclideanLin (M.toEuclideanLin v) = v₁ := by
      have hPM : P * M = P := by
        have hc := congrArg Matrix.conjTranspose hMP
        rw [Matrix.conjTranspose_mul, hM_herm.eq, hP.isHermitian.eq] at hc
        exact hc
      rw [← toEuclideanLin_mul, hPM]
    rw [hv, map_zero] at h1
    exact h1.symm
  have hv_eq_v2 : v = v₂ := by
    simp only [v₂, map_sub, LinearMap.sub_apply, toEuclideanLin_one, v₁] at hPv_zero ⊢
    rw [hPv_zero, sub_zero]
  have hv2_eig : H.toEuclideanLin v₂ = (E : ℂ) • v₂ := by
    have h1 : M.toEuclideanLin v₂ = (H - (E : ℂ) • 1).toEuclideanLin v₂ := by
      have hQ2 : (1 - P).toEuclideanLin v₂ = v₂ := by
        rw [← toEuclideanLin_mul, (isOrthoProj_one_sub hP.toIsOrthoProj).mul_self]
      calc
        M.toEuclideanLin v₂ = M.toEuclideanLin ((1 - P).toEuclideanLin v₂) := by rw [hQ2]
        _ = (M * (1 - P)).toEuclideanLin v₂ := (toEuclideanLin_mul _ _ _).symm
        _ = ((H - (E : ℂ) • 1) * (1 - P)).toEuclideanLin v₂ := by rw [hMQ]
        _ = (H - (E : ℂ) • 1).toEuclideanLin v₂ := by rw [toEuclideanLin_mul, hQ2]
    have hMv2 : M.toEuclideanLin v₂ = 0 := by rwa [← hv_eq_v2]
    rw [hMv2] at h1
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one] at h1
    exact sub_eq_zero.mp h1.symm
  by_contra hv_ne
  have hv2_ne : v₂ ≠ 0 := by rwa [← hv_eq_v2]
  have hv2_P : P.toEuclideanLin v₂ = 0 := by
    have hPQ : P * (1 - P) = 0 := by simp [mul_sub, hP.mul_self]
    rw [← toEuclideanLin_mul, hPQ, map_zero, LinearMap.zero_apply]
  -- Pick a nonzero vector `u` in `ran P`.
  have hex_u : ∃ u : EuclideanSpace ℂ ι, u ≠ 0 ∧ P.toEuclideanLin u = u := by
    have hex : ∃ w : EuclideanSpace ℂ ι, P.toEuclideanLin w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hPne
      apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
      ext1 w
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) P) w = (Matrix.toEuclideanCLM (𝕜 := ℂ) 0) w
      rw [map_zero, zero_apply, Matrix.toEuclideanCLM_apply]
      exact hall w
    rcases hex with ⟨w, hw⟩
    refine ⟨P.toEuclideanLin w, hw, ?_⟩
    rw [← toEuclideanLin_mul, hP.mul_self]
  rcases hex_u with ⟨u, hu_ne, hu_P⟩
  have hu_H : H.toEuclideanLin u = (E : ℂ) • u := by
    calc
      H.toEuclideanLin u = H.toEuclideanLin (P.toEuclideanLin u) := by rw [hu_P]
      _ = (H * P).toEuclideanLin u := (toEuclideanLin_mul _ _ _).symm
      _ = ((E : ℂ) • P).toEuclideanLin u := by rw [hE]
      _ = (E : ℂ) • u := by rw [map_smul, LinearMap.smul_apply, hu_P]
  have hle := hgap.gap_le u v₂ E E hu_ne hv2_ne hu_P hv2_P hu_H hv2_eig
  simp only [sub_self, abs_zero] at hle
  linarith [hgap.pos]

/-- Algebraic and norm properties of the reduced resolvent `S = (H - E • 1 + P)⁻¹ * (1 - P)`:
`S` is Hermitian, satisfies `S * P = 0`, `P * S = 0`, `(H - E • 1) * S = 1 - P`,
`S * (H - E • 1) = 1 - P`, and `‖S‖ ≤ 1 / g`. -/
theorem reducedResolvent_props {H P : Matrix ι ι ℂ} {E g : ℝ}
    (hH : H.IsHermitian) (hP : IsSpectralProj H P)
    (hE : H * P = (E : ℂ) • P) (hgap : HasSpectralGap H P g) (hPne : P ≠ 0) :
    let S := reducedResolvent H P E
    S.IsHermitian ∧
    S * P = 0 ∧
    P * S = 0 ∧
    (H - (E : ℂ) • 1) * S = 1 - P ∧
    S * (H - (E : ℂ) • 1) = 1 - P ∧
    ‖S‖ ≤ 1 / g := by
  intro S
  set M : Matrix ι ι ℂ := H - (E : ℂ) • 1 + P
  have hM_unit : IsUnit M := isUnit_sub_smul_add_proj hH hP hE hgap hPne
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM_unit)
  have hM_inv_mul : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M (Matrix.isUnit_iff_isUnit_det M |>.mp hM_unit)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq, hP.isHermitian.eq]
    simp [M]
  have hMinv_herm : M⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hM_herm.eq]
  have hMP : M * P = P := by
    simp only [M, add_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul, hE, hP.mul_self, sub_self,
      zero_add]
  have hPM : P * M = P := by
    have hc := congrArg Matrix.conjTranspose hMP
    rw [Matrix.conjTranspose_mul, hM_herm.eq, hP.isHermitian.eq] at hc
    exact hc
  have hMinvP : M⁻¹ * P = P := by
    calc
      M⁻¹ * P = M⁻¹ * (M * P) := by rw [hMP]
      _ = (M⁻¹ * M) * P := by rw [Matrix.mul_assoc]
      _ = P := by rw [hM_inv_mul, Matrix.one_mul]
  have hPMinv : P * M⁻¹ = P := by
    have hc := congrArg Matrix.conjTranspose hMinvP
    rw [Matrix.conjTranspose_mul, hMinv_herm.eq, hP.isHermitian.eq] at hc
    exact hc
  have hS_eq : S = M⁻¹ - P := by
    simp only [S, reducedResolvent, mul_sub, Matrix.mul_one]
    rw [show H - (E : ℂ) • 1 + P = M from rfl, hMinvP]
  have hS_herm : S.IsHermitian := by
    rw [hS_eq, Matrix.IsHermitian, Matrix.conjTranspose_sub, hMinv_herm.eq, hP.isHermitian.eq]
  have hSP : S * P = 0 := by
    rw [hS_eq, sub_mul, hMinvP, hP.mul_self, sub_self]
  have hPS : P * S = 0 := by
    rw [hS_eq, mul_sub, hPMinv, hP.mul_self, sub_self]
  have hHS : (H - (E : ℂ) • 1) * S = 1 - P := by
    have h1 : M * S = 1 - P := by
      rw [show S = M⁻¹ * (1 - P) from rfl, ← Matrix.mul_assoc, hM_mul_inv, Matrix.one_mul]
    have h2 : M * S = (H - (E : ℂ) • 1) * S + P * S := by simp [M, add_mul]
    rw [h2, hPS, add_zero] at h1
    exact h1
  have hSH : S * (H - (E : ℂ) • 1) = 1 - P := by
    have hc := congrArg Matrix.conjTranspose hHS
    rw [Matrix.conjTranspose_mul, hS_herm.eq, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.isHermitian.eq] at hc
    simpa using hc
  -- Norm bound `‖S‖ ≤ 1 / g`: for any `v`, `g * ‖S v‖ ≤ ‖(H - E) S v‖ = ‖(1 - P) v‖ ≤ ‖v‖`.
  have hS_norm : ‖S‖ ≤ 1 / g := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hgap.pos.le]) fun v => ?_
    rw [Matrix.toEuclideanCLM_apply]
    set U := LinearMap.range P.toEuclideanLin
    set k := Module.finrank ℂ Uᗮ
    let TV : Uᗮ →ₗ[ℂ] Uᗮ :=
      { toFun := fun x => ⟨H.toEuclideanLin x.1, mapsTo_orthogonal_of_isSpectralProj hH hP x.2⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by ext; simp }
    have hTV_symm : TV.IsSymmetric := fun x y => by
      change inner ℂ (H.toEuclideanLin x.1) y.1 = inner ℂ x.1 (H.toEuclideanLin y.1)
      exact (inner_toEuclideanLin_hermitian hH x.1 y.1).symm
    set bV : OrthonormalBasis (Fin k) ℂ Uᗮ := hTV_symm.eigenvectorBasis rfl
    set b : Fin k → ℝ := hTV_symm.eigenvalues rfl
    have hex_u : ∃ u : EuclideanSpace ℂ ι, u ≠ 0 ∧ P.toEuclideanLin u = u := by
      have hex : ∃ w : EuclideanSpace ℂ ι, P.toEuclideanLin w ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hPne
        apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
        ext1 w
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) P) w = (Matrix.toEuclideanCLM (𝕜 := ℂ) 0) w
        rw [map_zero, zero_apply, Matrix.toEuclideanCLM_apply]
        exact hall w
      rcases hex with ⟨w, hw⟩
      refine ⟨P.toEuclideanLin w, hw, ?_⟩
      rw [← toEuclideanLin_mul, hP.mul_self]
    rcases hex_u with ⟨u, hu_ne, hu_P⟩
    have hu_H : H.toEuclideanLin u = (E : ℂ) • u := by
      calc
        H.toEuclideanLin u = H.toEuclideanLin (P.toEuclideanLin u) := by rw [hu_P]
        _ = (H * P).toEuclideanLin u := (toEuclideanLin_mul _ _ _).symm
        _ = ((E : ℂ) • P).toEuclideanLin u := by rw [hE]
        _ = (E : ℂ) • u := by rw [map_smul, LinearMap.smul_apply, hu_P]
    have hSv_mem : S.toEuclideanLin v ∈ Uᗮ := by
      rw [← Submodule.starProjection_apply_eq_zero_iff U,
        ← isOrthoProj_toEuclideanCLM_eq_starProjection hP.toIsOrthoProj,
        Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul, hPS, map_zero, LinearMap.zero_apply]
    set yV : Uᗮ := ⟨S.toEuclideanLin v, hSv_mem⟩
    have hlow : g ^ 2 * ‖S.toEuclideanLin v‖ ^ 2 ≤
        ‖((H - (E : ℂ) • 1) * S).toEuclideanLin v‖ ^ 2 := by
      have hHy_mem : (H - (E : ℂ) • 1).toEuclideanLin (S.toEuclideanLin v) ∈ Uᗮ := by
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one]
        exact Uᗮ.sub_mem (mapsTo_orthogonal_of_isSpectralProj hH hP hSv_mem)
          (Uᗮ.smul_mem _ hSv_mem)
      set zV : Uᗮ := ⟨(H - (E : ℂ) • 1).toEuclideanLin (S.toEuclideanLin v), hHy_mem⟩
      have hz_eq : ‖((H - (E : ℂ) • 1) * S).toEuclideanLin v‖ ^ 2 =
          ∑ j : Fin k, ‖inner ℂ (bV j) zV‖ ^ 2 := by
        have h := bV.sum_sq_norm_inner_right zV
        rw [toEuclideanLin_mul]
        simpa [zV] using h.symm
      have hy_eq : ‖S.toEuclideanLin v‖ ^ 2 = ∑ j : Fin k, ‖inner ℂ (bV j) yV‖ ^ 2 := by
        have h := bV.sum_sq_norm_inner_right yV
        simpa [yV] using h.symm
      rw [hz_eq, hy_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hbV_H : H.toEuclideanLin (bV j : EuclideanSpace ℂ ι) =
          (b j : ℂ) • (bV j : EuclideanSpace ℂ ι) := by
        have h := congrArg Subtype.val (hTV_symm.apply_eigenvectorBasis rfl j)
        change H.toEuclideanLin (bV j : EuclideanSpace ℂ ι) = b j • (bV j : EuclideanSpace ℂ ι) at h
        rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
      have hinner_j : inner ℂ (bV j) zV = ((b j - E : ℝ) : ℂ) * inner ℂ (bV j) yV := by
        change inner ℂ (bV j : EuclideanSpace ℂ ι)
            ((H - (E : ℂ) • 1).toEuclideanLin (S.toEuclideanLin v)) =
          ((b j - E : ℝ) : ℂ) * inner ℂ (bV j : EuclideanSpace ℂ ι) (S.toEuclideanLin v)
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one,
          inner_sub_right, inner_smul_right, inner_toEuclideanLin_hermitian hH, hbV_H,
          inner_smul_left, Complex.conj_ofReal, Complex.ofReal_sub, sub_mul]
      have hgap_j : g ≤ |b j - E| := by
        have hvj : (bV j : EuclideanSpace ℂ ι) ≠ 0 := by
          have h1 : ‖(bV j : EuclideanSpace ℂ ι)‖ = 1 := bV.orthonormal.1 j
          intro h0; simp [h0] at h1
        have hPvj : P.toEuclideanLin (bV j : EuclideanSpace ℂ ι) = 0 := by
          rw [← Matrix.toEuclideanCLM_apply,
            isOrthoProj_toEuclideanCLM_eq_starProjection hP.toIsOrthoProj]
          exact (Submodule.starProjection_apply_eq_zero_iff U).mpr (bV j).2
        have h := hgap.gap_le u (bV j) E (b j) hu_ne hvj hu_P hPvj hu_H hbV_H
        rwa [abs_sub_comm] at h
      rw [hinner_j, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgap.pos.le hgap_j 2) (sq_nonneg _)
    have hQv_le : ‖((H - (E : ℂ) • 1) * S).toEuclideanLin v‖ ≤ ‖v‖ := by
      rw [hHS]
      have h1 : (1 - P).toEuclideanLin v = Uᗮ.starProjection v := by
        rw [← Matrix.toEuclideanCLM_apply, isOrthoProj_one_sub_toEuclideanCLM hP.toIsOrthoProj]
      rw [h1]
      exact Submodule.norm_starProjection_apply_le Uᗮ v
    have hsq_final : (g * ‖S.toEuclideanLin v‖) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [mul_pow]
      exact hlow.trans (pow_le_pow_left₀ (norm_nonneg _) hQv_le 2)
    have hmul : g * ‖S.toEuclideanLin v‖ ≤ ‖v‖ := by
      nlinarith [hgap.pos, norm_nonneg (S.toEuclideanLin v), norm_nonneg v]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hgap.pos]
    linarith
  exact ⟨hS_herm, hSP, hPS, hHS, hSH, hS_norm⟩

/-- Exact formula `P' * P = -S * H' * P` and `E' • P = P * H' * P` for an isolated eigenprojection
`H(s) P(s) = E(s) P(s)`. -/
theorem eigenproj_deriv_formulas {H P : ℝ → Matrix ι ι ℂ} {E : ℝ → ℝ}
    {H' P' : Matrix ι ι ℂ} {E' : ℝ} {S : Set ℝ} {s g : ℝ}
    (hS : UniqueDiffWithinAt ℝ S s) (hs : s ∈ S)
    (hHs : (H s).IsHermitian)
    (hP : ∀ u ∈ S, IsSpectralProj (H u) (P u))
    (hE : ∀ u ∈ S, H u * P u = (E u : ℂ) • P u)
    (hgap : HasSpectralGap (H s) (P s) g) (hPne : P s ≠ 0)
    (hH' : HasDerivWithinAt H H' S s) (hP' : HasDerivWithinAt P P' S s)
    (hE' : HasDerivWithinAt E E' S s) :
    P' * P s = -reducedResolvent (H s) (P s) (E s) * H' * P s ∧
    P s * H' * P s = (E' : ℂ) • P s ∧
    |E'| ≤ ‖H'‖ ∧
    ‖P' * P s‖ ≤ ‖H'‖ / g := by
  have hP'_idem : P' * P s + P s * P' = P' := by
    have h1 : HasDerivWithinAt (fun u => P u * P u) (P' * P s + P s * P') S s := hP'.mul hP'
    have h2 : HasDerivWithinAt (fun u => P u * P u) P' S s :=
      hP'.congr (fun u hu => (hP u hu).mul_self) (hP s hs).mul_self
    exact (h1.derivWithin hS).symm.trans (h2.derivWithin hS)
  have hPP'P : P s * P' * P s = 0 := by
    have h1 : P s * (P' * P s + P s * P') * P s = P s * P' * P s := by rw [hP'_idem]
    have h2 : P s * (P' * P s + P s * P') * P s = P s * P' * P s + P s * P' * P s := by
      simp only [mul_add, add_mul, Matrix.mul_assoc]
      rw [(hP s hs).mul_self, ← Matrix.mul_assoc (P s) (P s), (hP s hs).mul_self]
    have h3 : P s * P' * P s + P s * P' * P s = P s * P' * P s := h2.symm.trans h1
    simpa using congrArg (fun M => M - P s * P' * P s) h3
  have hHP_deriv : H' * P s + H s * P' = (E' : ℂ) • P s + (E s : ℂ) • P' := by
    have h1 : HasDerivWithinAt (fun u => H u * P u) (H' * P s + H s * P') S s := hH'.mul hP'
    have h2 : HasDerivWithinAt (fun u => (E u : ℂ) • P u)
        ((E' : ℂ) • P s + (E s : ℂ) • P') S s := by
      have hsm : HasDerivWithinAt (fun u => E u • P u) (E s • P' + E' • P s) S s :=
        hE'.smul hP'
      have hsm' : HasDerivWithinAt (fun u => E u • P u) ((E' : ℂ) • P s + (E s : ℂ) • P') S s := by
        convert hsm using 1
        rw [add_comm, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl
      exact hsm'.congr (fun u _ => (RCLike.real_smul_eq_coe_smul (K := ℂ) (E u) (P u)).symm)
        (RCLike.real_smul_eq_coe_smul (K := ℂ) (E s) (P s)).symm
    have h1' : HasDerivWithinAt (fun u => H u * P u) ((E' : ℂ) • P s + (E s : ℂ) • P') S s :=
      h2.congr (fun u hu => hE u hu) (hE s hs)
    exact (h1.derivWithin hS).symm.trans (h1'.derivWithin hS)
  have ⟨_, hSP, hPS, _, hSH, hS_norm⟩ :=
    reducedResolvent_props hHs (hP s hs) (hE s hs) hgap hPne
  set R := reducedResolvent (H s) (P s) (E s)
  have hP'P_eq : P' * P s = -R * H' * P s := by
    have h1 : (H s - (E s : ℂ) • 1) * P' = -(H' * P s - (E' : ℂ) • P s) := by
      simp only [sub_mul, Matrix.smul_mul, Matrix.one_mul]
      have : H' * P s + H s * P' - ((E' : ℂ) • P s + (E s : ℂ) • P') = 0 :=
        sub_eq_zero.mpr hHP_deriv
      calc
        H s * P' - (E s : ℂ) • P' = -(H' * P s - (E' : ℂ) • P s) +
            (H' * P s + H s * P' - ((E' : ℂ) • P s + (E s : ℂ) • P')) := by abel
        _ = -(H' * P s - (E' : ℂ) • P s) := by rw [this, add_zero]
    calc
      P' * P s = (1 - P s) * (P' * P s) := by
          rw [sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, hPP'P, sub_zero]
      _ = R * (H s - (E s : ℂ) • 1) * (P' * P s) := by rw [hSH]
      _ = R * ((H s - (E s : ℂ) • 1) * P') * P s := by simp only [Matrix.mul_assoc]
      _ = R * (-(H' * P s - (E' : ℂ) • P s)) * P s := by rw [h1]
      _ = -R * H' * P s := by
          simp only [mul_neg, neg_mul, mul_sub, Matrix.mul_smul,
            Matrix.mul_assoc, (hP s hs).mul_self, hSP, smul_zero, sub_zero]
  have hE'_eq : P s * H' * P s = (E' : ℂ) • P s := by
    have h1 := congrArg (fun M => P s * M * P s) hHP_deriv
    have hl : P s * (H' * P s + H s * P') * P s =
        P s * H' * P s + (E s : ℂ) • (P s * P' * P s) := by
      simp only [mul_add, add_mul, Matrix.mul_assoc]
      rw [(hP s hs).mul_self]
      congr 1
      have hPH : P s * H s = (E s : ℂ) • P s := by
        rw [← (hP s hs).comm, hE s hs]
      rw [← Matrix.mul_assoc (P s) (H s), hPH, Matrix.smul_mul]
    have hr : P s * ((E' : ℂ) • P s + (E s : ℂ) • P') * P s =
        (E' : ℂ) • P s + (E s : ℂ) • (P s * P' * P s) := by
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        (hP s hs).mul_self]
    rw [hl, hr, hPP'P, smul_zero, add_zero, add_zero] at h1
    exact h1
  have hE'_bound : |E'| ≤ ‖H'‖ := by
    have hnorm := congrArg norm hE'_eq
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      norm_isOrthoProj_eq_one (hP s hs).toIsOrthoProj hPne, mul_one] at hnorm
    have hP1 := norm_isOrthoProj_le_one (hP s hs).toIsOrthoProj
    calc
      |E'| = ‖P s * H' * P s‖ := hnorm.symm
      _ ≤ ‖P s * H'‖ * ‖P s‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P s‖ * ‖H'‖) * ‖P s‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖H'‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hP1 (norm_nonneg _)) hP1 (norm_nonneg _)
            (by positivity)
      _ = ‖H'‖ := by ring
  have hP'P_norm : ‖P' * P s‖ ≤ ‖H'‖ / g := by
    rw [hP'P_eq, neg_mul, neg_mul, norm_neg]
    have hP1 := norm_isOrthoProj_le_one (hP s hs).toIsOrthoProj
    calc
      ‖R * H' * P s‖ ≤ ‖R * H'‖ * ‖P s‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖R‖ * ‖H'‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hP1 (norm_nonneg _) (by positivity)
      _ = ‖R‖ * ‖H'‖ := mul_one _
      _ ≤ (1 / g) * ‖H'‖ := mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)
      _ = ‖H'‖ / g := by ring
  exact ⟨hP'P_eq, hE'_eq, hE'_bound, hP'P_norm⟩

omit [DecidableEq ι] in
/-- Hellmann–Feynman derivative formula: for a differentiable rank-1 (trace-1) eigenprojection
`H(s) P(s) = E(s) P(s)` with `Tr(P(s)) = 1`, `HasDerivWithinAt E ((P s * H').trace.re) S s`. -/
theorem hasDerivWithinAt_eigenvalue_eq_trace {H P : ℝ → Matrix ι ι ℂ} {E : ℝ → ℝ}
    {H' P' : Matrix ι ι ℂ} {S : Set ℝ} {s : ℝ}
    (hS : UniqueDiffWithinAt ℝ S s) (hs : s ∈ S)
    (hP : ∀ u ∈ S, IsSpectralProj (H u) (P u))
    (hE : ∀ u ∈ S, H u * P u = (E u : ℂ) • P u)
    (htr : ∀ u ∈ S, (P u).trace = 1)
    (hH' : HasDerivWithinAt H H' S s) (hP' : HasDerivWithinAt P P' S s) :
    HasDerivWithinAt E (P s * H').trace.re S s := by
  have hEc_eq : ∀ u ∈ S, (E u : ℂ) = (P u * H u).trace := by
    intro u hu
    rw [← (hP u hu).comm, hE u hu, Matrix.trace_smul, htr u hu, smul_eq_mul, mul_one]
  have hH_ent : ∀ i j, HasDerivWithinAt (fun u => H u i j) (H' i j) S s := fun i j =>
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hH' i) j
  have hP_ent : ∀ i j, HasDerivWithinAt (fun u => P u i j) (P' i j) S s := fun i j =>
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hP' i) j
  have htr_deriv : HasDerivWithinAt (fun u => (P u * H u).trace)
      ((P' * H s + P s * H').trace) S s := by
    have hsum : HasDerivWithinAt
        (fun u => ∑ i : ι, ∑ j : ι, P u i j * H u j i)
        (∑ i : ι, ∑ j : ι, (P' i j * H s j i + P s i j * H' j i)) S s :=
      HasDerivWithinAt.fun_sum fun i _ =>
        HasDerivWithinAt.fun_sum fun j _ => (hP_ent i j).mul (hH_ent j i)
    convert hsum using 1
    · ext u
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    · simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_add_distrib]
  have hP'_idem : P' * P s + P s * P' = P' := by
    ext i j
    have h1 : HasDerivWithinAt (fun u => (P u * P u) i j) ((P' * P s + P s * P') i j) S s := by
      have hs1 : HasDerivWithinAt (fun u => ∑ k : ι, P u i k * P u k j)
          (∑ k : ι, (P' i k * P s k j + P s i k * P' k j)) S s :=
        HasDerivWithinAt.fun_sum fun k _ => (hP_ent i k).mul (hP_ent k j)
      convert hs1 using 1
      · ext u; simp only [Matrix.mul_apply]
      · simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    have h2 : HasDerivWithinAt (fun u => (P u * P u) i j) (P' i j) S s :=
      (hP_ent i j).congr (fun u hu => congrFun (congrFun (hP u hu).mul_self i) j)
        (congrFun (congrFun (hP s hs).mul_self i) j)
    exact (h1.derivWithin hS).symm.trans (h2.derivWithin hS)
  have hPP'P : P s * P' * P s = 0 := by
    have h1 : P s * (P' * P s + P s * P') * P s = P s * P' * P s := by rw [hP'_idem]
    have h2 : P s * (P' * P s + P s * P') * P s = P s * P' * P s + P s * P' * P s := by
      simp only [mul_add, add_mul, Matrix.mul_assoc]
      rw [(hP s hs).mul_self, ← Matrix.mul_assoc (P s) (P s), (hP s hs).mul_self]
    have h3 : P s * P' * P s + P s * P' * P s = P s * P' * P s := h2.symm.trans h1
    simpa using congrArg (fun M => M - P s * P' * P s) h3
  have htr_P'H : (P' * H s).trace = 0 := by
    have hP'_decomp : P' = P' * P s + P s * P' := hP'_idem.symm
    have h1 : (P' * P s * H s).trace = 0 := by
      calc
        (P' * P s * H s).trace = (P' * (P s * H s)).trace := by rw [Matrix.mul_assoc]
        _ = (P' * (H s * P s)).trace := by rw [(hP s hs).comm]
        _ = (P' * ((E s : ℂ) • P s)).trace := by rw [hE s hs]
        _ = (E s : ℂ) * (P' * P s).trace := by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = (E s : ℂ) * (P' * (P s * P s)).trace := by rw [(hP s hs).mul_self]
        _ = (E s : ℂ) * (P s * P' * P s).trace := by
          congr 1
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P' * P s) (P s), Matrix.mul_assoc]
        _ = 0 := by rw [hPP'P, Matrix.trace_zero, mul_zero]
    have h2 : (P s * P' * H s).trace = 0 := by
      calc
        (P s * P' * H s).trace = (H s * (P s * P')).trace := Matrix.trace_mul_comm _ _
        _ = (H s * P s * P').trace := by rw [Matrix.mul_assoc]
        _ = ((E s : ℂ) • P s * P').trace := by rw [hE s hs]
        _ = (E s : ℂ) * (P s * P').trace := by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        _ = (E s : ℂ) * ((P s * P s) * P').trace := by rw [(hP s hs).mul_self]
        _ = (E s : ℂ) * (P s * P' * P s).trace := by
          congr 1
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm (P s) (P s * P'), Matrix.mul_assoc]
        _ = 0 := by rw [hPP'P, Matrix.trace_zero, mul_zero]
    calc
      (P' * H s).trace = ((P' * P s + P s * P') * H s).trace := by rw [← hP'_decomp]
      _ = (P' * P s * H s).trace + (P s * P' * H s).trace := by rw [add_mul, Matrix.trace_add]
      _ = 0 := by rw [h1, h2, add_zero]
  have htr_re := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s htr_deriv
  have hcongr : HasDerivWithinAt E ((P' * H s + P s * H').trace.re) S s :=
    htr_re.congr
      (fun u hu => by
        simp only [Function.comp_apply, Complex.reCLM_apply]; rw [← hEc_eq u hu]; simp)
      (by simp only [Function.comp_apply, Complex.reCLM_apply]; rw [← hEc_eq s hs]; simp)
  rw [Matrix.trace_add, htr_P'H, zero_add] at hcongr
  exact hcongr

end ReducedResolvent

section SmoothSpectralProjection

/-- Smooth spectral projection onto the open spectral interval `(a, b)` via matrix exponential and
logarithm: `P_{(a,b)}(A) = (1/2) ((A - a I) exp(-(1/2) log((A - a I)²)) -
(A - b I) exp(-(1/2) log((A - b I)²)))`. -/
noncomputable def intervalSpectralProj (A : Matrix ι ι ℂ) (a b : ℝ) : Matrix ι ι ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ((A - (a : ℂ) • 1) *
        NormedSpace.exp ((-(1 / 2 : ℝ)) • cfc Real.log ((A - (a : ℂ) • 1) * (A - (a : ℂ) • 1))) -
     (A - (b : ℂ) • 1) *
        NormedSpace.exp ((-(1 / 2 : ℝ)) • cfc Real.log ((A - (b : ℂ) • 1) * (A - (b : ℂ) • 1))))

private lemma unitary_conj_diagonal_mul (U : Matrix.unitaryGroup ι ℂ) (f g : ι → ℂ) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal f * (U : Matrix ι ι ℂ)ᴴ) *
      ((U : Matrix ι ι ℂ) * Matrix.diagonal g * (U : Matrix ι ι ℂ)ᴴ) =
    (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k => f k * g k) * (U : Matrix ι ι ℂ)ᴴ := by
  have hU_left : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  calc
    _ = (U : Matrix ι ι ℂ) * (Matrix.diagonal f * Matrix.diagonal g) * (U : Matrix ι ι ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ, hU_left, Matrix.one_mul]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]

/-- For a Hermitian matrix `M` with `0 ∉ spectrum ℝ M`, `M * M` is positive definite. -/
private lemma posDef_mul_self_of_hermitian {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (h0 : ∀ k : ι, hM.eigenvalues k ≠ 0) : (M * M).PosDef := by
  set U := hM.eigenvectorUnitary
  set d := hM.eigenvalues
  have hU_right : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hM_eq : M = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k => (d k : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
    have hspec := hM.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d, Function.comp_def]
      using hspec
  have hMM : M * M = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k => ((d k ^ 2 : ℝ) : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
    rw [hM_eq, unitary_conj_diagonal_mul]
    congr 2
    apply congrArg Matrix.diagonal
    ext k
    simp [sq]
  have hdiag_pd : (Matrix.diagonal (fun k => ((d k ^ 2 : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro k
    have hpos : 0 < d k ^ 2 := sq_pos_of_ne_zero (h0 k)
    rw [Complex.lt_def]
    exact ⟨by rw [Complex.ofReal_re]; exact hpos, by rw [Complex.ofReal_im]; rfl⟩
  have hinj : Function.Injective (fun v : ι → ℂ => v ᵥ* (U : Matrix ι ι ℂ)) := by
    intro v w hvw
    have h1 := congrArg (fun x => x ᵥ* (U : Matrix ι ι ℂ)ᴴ) hvw
    simpa [Matrix.vecMul_vecMul, hU_right] using h1
  rw [hMM]
  exact hdiag_pd.mul_mul_conjTranspose_same (B := (U : Matrix ι ι ℂ)) hinj

/-- Spectral diagonalization of `intervalSpectralProj A a b`: it is a spectral projector of `A`
projecting onto all eigenstates with eigenvalues in `(a, b)`. -/
theorem intervalSpectralProj_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {a b : ℝ}
    (hab : a < b) (ha : ∀ k, hA.eigenvalues k ≠ a) (hb : ∀ k, hA.eigenvalues k ≠ b) :
    intervalSpectralProj A a b =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun k => ((if a < hA.eigenvalues k ∧ hA.eigenvalues k < b
          then (1 : ℝ) else 0 : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  set U := hA.eigenvectorUnitary
  set d := hA.eigenvalues
  have hshift : ∀ c : ℝ, (∀ k, d k ≠ c) →
      (A - (c : ℂ) • 1) *
        NormedSpace.exp ((-(1 / 2 : ℝ)) • cfc Real.log ((A - (c : ℂ) • 1) * (A - (c : ℂ) • 1))) =
        (U : Matrix ι ι ℂ) *
          Matrix.diagonal (fun k => ((if c < d k then (1 : ℝ) else -1 : ℝ) : ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by
    intro c hc
    set M := A - (c : ℂ) • 1
    have hM_herm : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hA.eq]
      simp [M]
    have hU_left : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hU_right : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    have hM_eq : M = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k => ((d k - c : ℝ) : ℂ)) *
        (U : Matrix ι ι ℂ)ᴴ := by
      have hspec : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k => (d k : ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d, Function.comp_def]
          using hA.spectral_theorem
      have h1 : (c : ℂ) • (1 : Matrix ι ι ℂ) =
          (U : Matrix ι ι ℂ) * Matrix.diagonal (fun _ => (c : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          hU_right]
      rw [show M = A - (c : ℂ) • 1 from rfl, hspec, h1, ← sub_mul, ← mul_sub]
      congr 2
      ext i j
      simp [Matrix.diagonal_apply]
      split_ifs <;> simp
    have hMM_eq : M * M = (U : Matrix ι ι ℂ) *
        Matrix.diagonal (fun k => (((d k - c) ^ 2 : ℝ) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
      rw [hM_eq, unitary_conj_diagonal_mul]
      congr 2
      apply congrArg Matrix.diagonal
      ext k
      simp [sq]
    have hU_unit : IsUnit (U : Matrix ι ι ℂ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
        intro hdet
        have h1 := congrArg Matrix.det hU_left
        rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_one] at h1
        exact zero_ne_one h1))
    have hUinv : (U : Matrix ι ι ℂ)⁻¹ = (U : Matrix ι ι ℂ)ᴴ :=
      Matrix.inv_eq_right_inv hU_right
    have hexp_diag : ∀ f : ι → ℂ,
        NormedSpace.exp (Matrix.diagonal f) = Matrix.diagonal (fun k => Complex.exp (f k)) := by
      intro f
      rw [Matrix.exp_diagonal]
      apply congrArg Matrix.diagonal
      ext k
      have h1 := NormedSpace.map_exp (f := Pi.evalRingHom (fun _ : ι => ℂ) k)
        (continuous_apply k) f
      simp [Complex.exp_eq_exp_ℂ]
    have hlog : cfc Real.log (M * M) =
        (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k => ((Real.log ((d k - c) ^ 2) : ℝ) : ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by
      set L := (U : Matrix ι ι ℂ) *
        Matrix.diagonal (fun k => ((Real.log ((d k - c) ^ 2) : ℝ) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ
      have hL_herm : L.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
        simp only [L, Matrix.mul_assoc]
        congr 2
        apply congrArg Matrix.diagonal
        ext k
        simp
      have hexpL : NormedSpace.exp L = M * M := by
        have hL' : L = (U : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k => ((Real.log ((d k - c) ^ 2) : ℝ) : ℂ)) *
            (U : Matrix ι ι ℂ)⁻¹ := by rw [hUinv]
        rw [hL', Matrix.exp_conj _ _ hU_unit, hexp_diag, hUinv, hMM_eq]
        congr 2
        apply congrArg Matrix.diagonal
        ext k
        rw [← Complex.ofReal_exp, Real.exp_log (sq_pos_of_ne_zero (sub_ne_zero.mpr (hc k)))]
      rw [← hexpL, hL_herm.cfc_log_exp]
    have hrpow : NormedSpace.exp ((-(1 / 2 : ℝ)) • cfc Real.log (M * M)) =
        (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k => ((|d k - c|⁻¹ : ℝ) : ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by
      rw [hlog]
      have hsm : (-(1 / 2 : ℝ)) •
          ((U : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k => ((Real.log ((d k - c) ^ 2) : ℝ) : ℂ)) *
            (U : Matrix ι ι ℂ)ᴴ) =
          (U : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k => ((-(1 / 2 : ℝ) * Real.log ((d k - c) ^ 2) : ℝ) : ℂ)) *
            (U : Matrix ι ι ℂ)⁻¹ := by
        rw [hUinv, RCLike.real_smul_eq_coe_smul (K := ℂ), ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j
        simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hsm, Matrix.exp_conj _ _ hU_unit, hexp_diag, hUinv]
      congr 2
      apply congrArg Matrix.diagonal
      ext k
      rw [← Complex.ofReal_exp]
      congr 1
      have hpos : 0 < |d k - c| := abs_pos.mpr (sub_ne_zero.mpr (hc k))
      have hlog_sq : Real.log ((d k - c) ^ 2) = 2 * Real.log |d k - c| := by
        rw [← sq_abs (d k - c), Real.log_pow]
        push_cast; ring
      rw [hlog_sq, show -(1 / 2 : ℝ) * (2 * Real.log |d k - c|) = -Real.log |d k - c| by ring,
        Real.exp_neg, Real.exp_log hpos]
    change M * NormedSpace.exp ((-(1 / 2 : ℝ)) • cfc Real.log (M * M)) = _
    rw [hrpow, hM_eq, unitary_conj_diagonal_mul]
    congr 2
    apply congrArg Matrix.diagonal
    ext k
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases hgt : c < d k
    · have hpos : 0 < d k - c := sub_pos.mpr hgt
      simp [hgt, abs_of_pos hpos, mul_inv_cancel₀ hpos.ne']
    · have hneg : d k - c < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hgt) (hc k))
      simp only [hgt, ↓reduceIte, abs_of_neg hneg]
      field_simp [hneg.ne]
  unfold intervalSpectralProj
  rw [hshift a ha, hshift b hb, ← sub_mul, ← mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    by_cases h1 : a < d i <;> by_cases h2 : b < d i
    · simp [h1, h2, le_of_lt h2]
    · have hlt : d i < b := lt_of_le_of_ne (not_lt.mp h2) (hb i)
      simp only [h1, h2, hlt, and_self, ↓reduceIte]
      norm_num
    · exfalso; linarith
    · simp [h1, h2]
  · simp [hij]

/-- `intervalSpectralProj A a b` is a spectral projector of `A` whenever `a < b` are outside the
spectrum of `A`. -/
theorem isSpectralProj_intervalSpectralProj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {a b : ℝ}
    (hab : a < b) (ha : ∀ k, hA.eigenvalues k ≠ a) (hb : ∀ k, hA.eigenvalues k ≠ b) :
    IsSpectralProj A (intervalSpectralProj A a b) := by
  rw [intervalSpectralProj_spectral hA hab ha hb]
  set U := hA.eigenvectorUnitary
  set d := hA.eigenvalues
  set ind : ι → ℂ := fun k => ((if a < d k ∧ d k < b then (1 : ℝ) else 0 : ℝ) : ℂ)
  have hspec : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k => (d k : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d, Function.comp_def]
      using hA.spectral_theorem
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2
    apply congrArg Matrix.diagonal
    ext k
    simp [ind]
  · rw [unitary_conj_diagonal_mul]
    congr 2
    apply congrArg Matrix.diagonal
    ext k
    simp only [ind]
    split_ifs <;> simp
  · conv_lhs => rw [hspec]
    conv_rhs => rw [hspec]
    rw [unitary_conj_diagonal_mul, unitary_conj_diagonal_mul]
    congr 2
    apply congrArg Matrix.diagonal
    ext k
    exact mul_comm _ _

private lemma continuous_matrix_det : Continuous (Matrix.det : Matrix ι ι ℂ → ℂ) := by
  have hdet_eq : (Matrix.det : Matrix ι ι ℂ → ℂ) =
      fun A => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i :=
    funext Matrix.det_apply'
  rw [hdet_eq]
  have hent : ∀ r c : ι, Continuous (fun A : Matrix ι ι ℂ => A r c) := fun r c =>
    ({ toFun := fun A : Matrix ι ι ℂ => A r c
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix ι ι ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap.continuous
  have hsum : ∀ (t : Finset (Equiv.Perm ι)),
      Continuous (fun A : Matrix ι ι ℂ =>
        ∑ σ ∈ t, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i) := by
    intro t
    refine Finset.induction_on t (by simpa using continuous_const) fun σ s hσ ih => ?_
    simp only [Finset.sum_insert hσ]
    have hprod : ∀ (u : Finset ι), Continuous (fun A : Matrix ι ι ℂ => ∏ i ∈ u, A (σ i) i) := by
      intro u
      refine Finset.induction_on u (by simpa using continuous_const) fun i u' hi ihu => ?_
      simp only [Finset.prod_insert hi]
      exact (hent (σ i) i).mul ihu
    exact (continuous_const.mul (hprod Finset.univ)).add ih
  exact hsum Finset.univ

private lemma det_sub_smul_ne_zero_of_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ j, hA.eigenvalues j ≠ c) : (A - (c : ℂ) • 1).det ≠ 0 := by
  set U := hA.eigenvectorUnitary
  set d := hA.eigenvalues
  have hU_right : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hspec : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d, Function.comp_def]
      using hA.spectral_theorem
  have h1 : (c : ℂ) • (1 : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun _ => (c : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_right]
  have hM_eq : A - (c : ℂ) • 1 = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((d i - c : ℝ) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
    calc
      A - (c : ℂ) • 1 = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ -
          (U : Matrix ι ι ℂ) * Matrix.diagonal (fun _ => (c : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hspec, h1]
      _ = (U : Matrix ι ι ℂ) *
          (Matrix.diagonal (fun i => (d i : ℂ)) - Matrix.diagonal (fun _ => (c : ℂ))) *
          (U : Matrix ι ι ℂ)ᴴ := by rw [← sub_mul, ← mul_sub]
      _ = _ := by
          congr 2; ext i₁ j₁; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  have hdet_eq : (A - (c : ℂ) • 1).det = ∏ i, ((d i - c : ℝ) : ℂ) := by
    rw [hM_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hdetU : (U : Matrix ι ι ℂ).det * (U : Matrix ι ι ℂ)ᴴ.det = 1 := by
      rw [← Matrix.det_mul, hU_right, Matrix.det_one]
    calc
      _ = ((U : Matrix ι ι ℂ).det * (U : Matrix ι ι ℂ)ᴴ.det) *
          ∏ i, ((d i - c : ℝ) : ℂ) := by ring
      _ = _ := by rw [hdetU, one_mul]
  rw [hdet_eq, Finset.prod_ne_zero_iff]
  intro i _
  exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hc i))

private lemma mapsTo_mul_self_posDef_of_hermitian {M : ℝ → Matrix ι ι ℂ} {S : Set ℝ}
    (hM_herm : ∀ s ∈ S, (M s).IsHermitian) :
    Set.MapsTo (fun s => M s * M s) (S ∩ {s : ℝ | (M s).det ≠ 0}) {P | P.PosDef} := by
  intro s ⟨hsS, hsV⟩
  have h0 : ∀ j, (hM_herm s hsS).eigenvalues j ≠ 0 := by
    intro j hj
    have hmem : (0 : ℝ) ∈ spectrum ℝ (M s) := by
      rw [(hM_herm s hsS).spectrum_real_eq_range_eigenvalues]
      exact ⟨j, hj⟩
    rw [spectrum.mem_iff] at hmem
    have hdet0 : (M s).det = 0 := by simpa [Matrix.isUnit_iff_isUnit_det] using hmem
    exact hsV hdet0
  exact posDef_mul_self_of_hermitian (hM_herm s hsS) h0

/-- Smoothness of `s ↦ intervalSpectralProj (H s) a b` within a set `S` on which `H` is
Hermitian, at any `s₀ ∈ S` where `a, b` avoid the spectrum of `H s₀`. -/
theorem contDiffWithinAt_intervalSpectralProj {H : ℝ → Matrix ι ι ℂ} {S : Set ℝ} {s₀ a b : ℝ}
    {k : ℕ∞ω} (hs₀ : s₀ ∈ S) (hH_diff : ContDiffWithinAt ℝ k H S s₀)
    (hH_herm : ∀ s ∈ S, (H s).IsHermitian)
    (ha : ∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ a)
    (hb : ∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ b) :
    ContDiffWithinAt ℝ k (fun s => intervalSpectralProj (H s) a b) S s₀ := by
  have hshift_smooth : ∀ c : ℝ, (∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ c) →
      ContDiffWithinAt ℝ k
        (fun s => (H s - (c : ℂ) • 1) *
          NormedSpace.exp ((-(1 / 2 : ℝ)) •
            cfc Real.log ((H s - (c : ℂ) • 1) * (H s - (c : ℂ) • 1)))) S s₀ := by
    intro c hc
    set M := fun s => H s - (c : ℂ) • 1
    have hM_diff : ContDiffWithinAt ℝ k M S s₀ := hH_diff.sub contDiffWithinAt_const
    have hM2_diff : ContDiffWithinAt ℝ k (fun s => M s * M s) S s₀ := hM_diff.mul hM_diff
    have hM_herm : ∀ s ∈ S, (M s).IsHermitian := fun s hs => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (hH_herm s hs).eq]
      simp [M]
    have hdet_s₀ : (M s₀).det ≠ 0 := det_sub_smul_ne_zero_of_hermitian (hH_herm s₀ hs₀) hc
    set V : Set ℝ := {s : ℝ | (M s).det ≠ 0}
    have hV_mem : V ∈ nhdsWithin s₀ S := by
      have hcont : ContinuousWithinAt (fun s => (M s).det) S s₀ :=
        (continuous_matrix_det (ι := ι)).continuousAt.comp_continuousWithinAt
          hM_diff.continuousWithinAt
      exact hcont.preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hdet_s₀)
    have hmaps := mapsTo_mul_self_posDef_of_hermitian hM_herm
    have hlog_on : ContDiffOn ℝ k (cfc Real.log : Matrix ι ι ℂ → Matrix ι ι ℂ) {P | P.PosDef} :=
      (Matrix.contDiffOn_cfc_log (n := ι) (𝕜 := ℂ) (k := k)).restrict_scalars ℝ
    have hlog_comp_inter : ContDiffWithinAt ℝ k
        (fun s => cfc Real.log (M s * M s)) (S ∩ V) s₀ :=
      (hlog_on _ (hmaps ⟨hs₀, hdet_s₀⟩)).comp s₀ (hM2_diff.mono Set.inter_subset_left) hmaps
    have hlog_comp : ContDiffWithinAt ℝ k (fun s => cfc Real.log (M s * M s)) S s₀ :=
      hlog_comp_inter.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin hV_mem)
    have hexp_cont : ContDiff ℝ k (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
      NormedSpace.contDiff_exp ℝ
    have hcomp_log : ContDiffWithinAt ℝ k
        (fun s => (-(1 / 2 : ℝ)) • cfc Real.log (M s * M s)) S s₀ :=
      hlog_comp.const_smul (-(1 / 2 : ℝ))
    exact hM_diff.mul (hexp_cont.contDiffAt.comp_contDiffWithinAt s₀ hcomp_log)
  unfold intervalSpectralProj
  have hsub := ((hshift_smooth a ha).sub (hshift_smooth b hb)).const_smul (1 / 2 : ℝ)
  convert hsub using 1

/-- Differentiability of `s ↦ intervalSpectralProj (H s) a b` within a set `S` on which `H` is
Hermitian and differentiable at `s₀ ∈ S`, whenever `a, b` avoid the spectrum of `H s₀`. -/
theorem differentiableWithinAt_intervalSpectralProj {H : ℝ → Matrix ι ι ℂ} {S : Set ℝ}
    {s₀ a b : ℝ} (hs₀ : s₀ ∈ S) (hH_diff : DifferentiableWithinAt ℝ H S s₀)
    (hH_herm : ∀ s ∈ S, (H s).IsHermitian)
    (ha : ∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ a)
    (hb : ∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ b) :
    DifferentiableWithinAt ℝ (fun s => intervalSpectralProj (H s) a b) S s₀ := by
  have hshift_diff : ∀ c : ℝ, (∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ c) →
      DifferentiableWithinAt ℝ
        (fun s => (H s - (c : ℂ) • 1) *
          NormedSpace.exp ((-(1 / 2 : ℝ)) •
            cfc Real.log ((H s - (c : ℂ) • 1) * (H s - (c : ℂ) • 1)))) S s₀ := by
    intro c hc
    set M := fun s => H s - (c : ℂ) • 1
    have hM_diff : DifferentiableWithinAt ℝ M S s₀ := hH_diff.sub (differentiableWithinAt_const _)
    have hM2_diff : DifferentiableWithinAt ℝ (fun s => M s * M s) S s₀ := hM_diff.mul hM_diff
    have hM_herm : ∀ s ∈ S, (M s).IsHermitian := fun s hs => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (hH_herm s hs).eq]
      simp [M]
    have hdet_s₀ : (M s₀).det ≠ 0 := det_sub_smul_ne_zero_of_hermitian (hH_herm s₀ hs₀) hc
    set V : Set ℝ := {s : ℝ | (M s).det ≠ 0}
    have hV_mem : V ∈ nhdsWithin s₀ S := by
      have hcont : ContinuousWithinAt (fun s => (M s).det) S s₀ :=
        (continuous_matrix_det (ι := ι)).continuousAt.comp_continuousWithinAt
          hM_diff.continuousWithinAt
      exact hcont.preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hdet_s₀)
    have hmaps := mapsTo_mul_self_posDef_of_hermitian hM_herm
    have hlog_on : DifferentiableOn ℝ (cfc Real.log : Matrix ι ι ℂ → Matrix ι ι ℂ) {P | P.PosDef} :=
      ((Matrix.contDiffOn_cfc_log (n := ι) (𝕜 := ℂ) (k := 1)).restrict_scalars ℝ).differentiableOn
        (by norm_num)
    have hlog_comp_inter : DifferentiableWithinAt ℝ
        (fun s => cfc Real.log (M s * M s)) (S ∩ V) s₀ :=
      (hlog_on _ (hmaps ⟨hs₀, hdet_s₀⟩)).comp s₀ (hM2_diff.mono Set.inter_subset_left) hmaps
    have hlog_comp : DifferentiableWithinAt ℝ (fun s => cfc Real.log (M s * M s)) S s₀ :=
      hlog_comp_inter.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin hV_mem)
    have hexp_diff : Differentiable ℝ (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
      (NormedSpace.contDiff_exp ℝ (k := 1)).differentiable (by norm_num)
    have hcomp_log : DifferentiableWithinAt ℝ
        (fun s => (-(1 / 2 : ℝ)) • cfc Real.log (M s * M s)) S s₀ :=
      hlog_comp.const_smul (-(1 / 2 : ℝ))
    exact hM_diff.mul ((hexp_diff _).comp_differentiableWithinAt s₀ hcomp_log)
  unfold intervalSpectralProj
  have hsub := ((hshift_diff a ha).sub (hshift_diff b hb)).const_smul (1 / 2 : ℝ)
  convert hsub using 1

end SmoothSpectralProjection

end PerturbationAndAdiabatic

end Papers.arxiv_2102_12655

end
