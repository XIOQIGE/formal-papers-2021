module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.GradientFlow
public import Papers.arxiv_2110_12366.MatrixNorms
public import Papers.arxiv_2110_12366.SemialgebraicSphereFlow

import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Semialgebraic Kurdyka–Łojasiewicz Convergence on `\mathbf{U}(d)` (Proposition 2.5(ii))

Formalizes Proposition 2.5(ii) of `arXiv:2110.12366v3`: full-trajectory
convergence of `e^{\mathrm{i} t H} U_i(t)` on `\mathbf{U}(d)^N` as `t \to \infty` for
arbitrary initial configurations, proved via `tendsto_of_semialgebraic_kl_flow` under standard
Lean axioms.

## Main declarations

- Proposition 2.5(ii): `tendsto_homog_continuousLoheMatrixSol`,
  `tendsto_exp_I_smul_continuousLoheMatrixSol`,
  `exhibitsAsymptoticStateLocking_of_zero_hamiltonian`.

## Source correspondence

Corresponds to Section 2.1 of `main.tex` (`arXiv:2110.12366v3`):
- Proposition 2.5(ii) (`\label{P2.3}`, lines 259–271).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology VariationalAnalysis
open scoped Matrix ComplexOrder

/-! ### Section 2.1: Proposition 2.5(ii) — KL Convergence on `\mathbf{U}(d)` -/

section MatrixKLConvergence

variable {N d : ℕ}

private def matIdx (N d : ℕ) : Fin N × Fin d × Fin d × Fin 2 ≃ Fin (N * (d * (d * 2))) :=
  (Equiv.prodCongr (Equiv.refl (Fin N))
    ((Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv

private def matrixConfigToFun (N d : ℕ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (k : Fin (N * (d * (d * 2)))) : ℝ :=
  let p := (matIdx N d).symm k
  if p.2.2.2 = 0 then (U p.1 p.2.1 p.2.2.1).re else (U p.1 p.2.1 p.2.2.1).im

private def matrixConfigInvFun (N d : ℕ) (z : Fin (N * (d * (d * 2))) → ℝ)
    (i : Fin N) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦ ⟨z (matIdx N d (i, a, b, 0)), z (matIdx N d (i, a, b, 1))⟩

open scoped Matrix.Norms.Frobenius in
private noncomputable def matrixConfigToCLM (N d : ℕ) :
    (Fin N → Matrix (Fin d) (Fin d) ℂ) →L[ℝ] (Fin (N * (d * (d * 2))) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := matrixConfigToFun N d
      map_add' := fun U V ↦ by
        ext k; dsimp only [matrixConfigToFun, Pi.add_apply, Matrix.add_apply]
        by_cases h : ((matIdx N d).symm k).2.2.2 = 0 <;> simp [h]
      map_smul' := fun r U ↦ by
        ext k; dsimp only [matrixConfigToFun, RingHom.id_apply, Pi.smul_apply]
        by_cases h : ((matIdx N d).symm k).2.2.2 = 0 <;> simp [h, Matrix.smul_apply] }
    1 fun U ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg U)]
      intro k
      change ‖matrixConfigToFun N d U k‖ ≤ ‖U‖
      dsimp only [matrixConfigToFun]
      set p := (matIdx N d).symm k
      have h1 : |if p.2.2.2 = 0 then (U p.1 p.2.1 p.2.2.1).re
          else (U p.1 p.2.1 p.2.2.1).im| ≤ ‖U p.1 p.2.1 p.2.2.1‖ := by
        split_ifs
        · exact Complex.abs_re_le_norm _
        · exact Complex.abs_im_le_norm _
      have h2 : ‖U p.1 p.2.1 p.2.2.1‖ ≤ ‖U p.1‖ :=
        Matrix.norm_apply_le_frobenius_norm (U p.1) p.2.1 p.2.2.1
      exact (Real.norm_eq_abs _ ▸ h1).trans (h2.trans (norm_le_pi_norm U p.1))

open scoped Matrix.Norms.Frobenius in
private noncomputable def matrixConfigInvCLM (N d : ℕ) :
    (Fin (N * (d * (d * 2))) → ℝ) →L[ℝ] (Fin N → Matrix (Fin d) (Fin d) ℂ) :=
  LinearMap.mkContinuous
    { toFun := matrixConfigInvFun N d
      map_add' := fun z₁ z₂ ↦ by ext i a b; rfl
      map_smul' := fun r z ↦ by
        ext i a b
        exact Complex.ext (by simp [matrixConfigInvFun, Complex.real_smul])
          (by simp [matrixConfigInvFun, Complex.real_smul]) }
    (2 * (d : ℝ)) fun z ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg z))]
      intro i
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg z))).1 ?_
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      have hterm : ∀ a b : Fin d,
          Complex.normSq ⟨z (matIdx N d (i, a, b, 0)), z (matIdx N d (i, a, b, 1))⟩ ≤
            2 * ‖z‖ ^ 2 := fun a b ↦ by
        rw [Complex.normSq_apply]
        have h0 : |z (matIdx N d (i, a, b, 0))| ≤ ‖z‖ :=
          Real.norm_eq_abs _ ▸ norm_le_pi_norm z _
        have h1 : |z (matIdx N d (i, a, b, 1))| ≤ ‖z‖ :=
          Real.norm_eq_abs _ ▸ norm_le_pi_norm z _
        have hs0 : z (matIdx N d (i, a, b, 0)) ^ 2 ≤ ‖z‖ ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
        have hs1 : z (matIdx N d (i, a, b, 1)) ^ 2 ≤ ‖z‖ ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith
      calc ∑ a : Fin d, ∑ b : Fin d,
              Complex.normSq (matrixConfigInvFun N d z i a b)
          ≤ ∑ _a : Fin d, ∑ _b : Fin d, (2 * ‖z‖ ^ 2) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
        _ = 2 * (d : ℝ) ^ 2 * ‖z‖ ^ 2 := by simp; ring
        _ ≤ (2 * (d : ℝ) * ‖z‖) ^ 2 := by
            rw [mul_pow, mul_pow]; nlinarith [sq_nonneg ((d : ℝ) * ‖z‖)]

open scoped Matrix.Norms.Frobenius in
private lemma matrixConfigToCLM_apply (N d : ℕ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (k : Fin (N * (d * (d * 2)))) :
    matrixConfigToCLM N d U k = matrixConfigToFun N d U k := rfl

open scoped Matrix.Norms.Frobenius in
private lemma matrixConfigInvCLM_apply (N d : ℕ) (z : Fin (N * (d * (d * 2))) → ℝ)
    (i : Fin N) (a b : Fin d) :
    matrixConfigInvCLM N d z i a b =
      ⟨z (matIdx N d (i, a, b, 0)), z (matIdx N d (i, a, b, 1))⟩ := rfl

open scoped Matrix.Norms.Frobenius in
private noncomputable def matrixConfigEquiv (N d : ℕ) :
    (Fin N → Matrix (Fin d) (Fin d) ℂ) ≃L[ℝ] (Fin (N * (d * (d * 2))) → ℝ) where
  toFun := matrixConfigToCLM N d
  invFun := matrixConfigInvCLM N d
  map_add' := (matrixConfigToCLM N d).map_add'
  map_smul' := (matrixConfigToCLM N d).map_smul'
  left_inv U := by
    ext i a b
    exact Complex.ext
      (by simp [matrixConfigInvCLM_apply, matrixConfigToCLM_apply, matrixConfigToFun])
      (by simp [matrixConfigInvCLM_apply, matrixConfigToCLM_apply, matrixConfigToFun])
  right_inv z := by
    ext k
    rw [matrixConfigToCLM_apply]
    dsimp only [matrixConfigToFun]
    set p := (matIdx N d).symm k
    have hkp : matIdx N d p = k := (matIdx N d).apply_symm_apply k
    rcases p with ⟨i, a, b, r⟩
    fin_cases r <;> simp [matrixConfigInvCLM_apply, ← hkp]
  continuous_toFun := (matrixConfigToCLM N d).continuous
  continuous_invFun := (matrixConfigInvCLM N d).continuous

open scoped Matrix.Norms.Frobenius in
private lemma matrixConfigEquiv_apply_idx (N d : ℕ) (U : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i : Fin N) (a b : Fin d) (r : Fin 2) :
    matrixConfigEquiv N d U (matIdx N d (i, a, b, r)) =
      if r = 0 then (U i a b).re else (U i a b).im := by
  change (if ((matIdx N d).symm (matIdx N d (i, a, b, r))).2.2.2 = 0 then _ else _) = _
  simp

open scoped Matrix.Norms.Frobenius in
private lemma matrixConfigEquiv_symm_apply (N d : ℕ) (z : Fin (N * (d * (d * 2))) → ℝ)
    (i : Fin N) (a b : Fin d) :
    (matrixConfigEquiv N d).symm z i a b =
      ⟨z (matIdx N d (i, a, b, 0)), z (matIdx N d (i, a, b, 1))⟩ := rfl

open scoped Matrix.Norms.Frobenius in
private lemma sum_sq_matrixConfigEquiv (N d : ℕ) (V : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    ∑ k : Fin (N * (d * (d * 2))), (matrixConfigEquiv N d V k) ^ 2 =
      ∑ i : Fin N, frobNorm (V i) ^ 2 := by
  rw [← (matIdx N d).sum_comp]
  simp_rw [Fintype.sum_prod_type, matrixConfigEquiv_apply_idx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobNorm_eq_norm, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fin.sum_univ_two, Complex.normSq_apply]
  simp; ring

open scoped Matrix.Norms.Frobenius in
private lemma sum_mul_matrixConfigEquiv (N d : ℕ) (A B : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    ∑ k : Fin (N * (d * (d * 2))), matrixConfigEquiv N d A k * matrixConfigEquiv N d B k =
      ∑ i : Fin N, ((A i)ᴴ * B i).trace.re := by
  rw [← (matIdx N d).sum_comp]
  simp_rw [Fintype.sum_prod_type, matrixConfigEquiv_apply_idx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fin.sum_univ_two, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  simp

private lemma trace_re_normal_proj_sub_mul {d : ℕ} {U V Y : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ((unitaryTangentProj U Y - Y)ᴴ * (V - U)).trace.re =
      (1 / 2 : ℝ) * (((Yᴴ * U) * ((V - U)ᴴ * (V - U))).trace.re) := by
  set W := V - U
  have hW_rel : Uᴴ * W + Wᴴ * U = -(Wᴴ * W) := by
    have hV1 : Vᴴ * V = 1 := hV.1
    have hU1 : Uᴴ * U = 1 := hU.1
    have hVU : V = U + W := by dsimp [W]; abel
    rw [hVU, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hU1] at hV1
    have := congr_arg (· - 1) hV1
    simp only [sub_self] at this
    calc Uᴴ * W + Wᴴ * U = (1 + Uᴴ * W + (Wᴴ * U + Wᴴ * W) - 1) - Wᴴ * W := by abel
      _ = 0 - Wᴴ * W := by rw [this]
      _ = -(Wᴴ * W) := zero_sub _
  set Z := Uᴴ * W
  have hZ : Z + Zᴴ = -(Wᴴ * W) := by
    dsimp [Z]; rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hterm1 : (Yᴴ * W).trace.re = ((Yᴴ * U) * Z).trace.re := by
    have hU2 : U * Uᴴ = 1 := hU.2
    rw [show W = U * Z by dsimp [Z]; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul],
      Matrix.mul_assoc]
  have hterm2 : (Uᴴ * Y * Uᴴ * W).trace.re = ((Yᴴ * U) * Zᴴ).trace.re := by
    have hre : (Uᴴ * Y * Z).trace.re = ((Uᴴ * Y * Z)ᴴ).trace.re := by
      rw [Matrix.trace_conjTranspose]; simp
    rw [show Uᴴ * Y * Uᴴ * W = Uᴴ * Y * Z by simp [Z, Matrix.mul_assoc], hre]
    have htr : ((Uᴴ * Y * Z)ᴴ).trace = ((Yᴴ * U) * Zᴴ).trace := by
      calc ((Uᴴ * Y * Z)ᴴ).trace
          = (Zᴴ * (Uᴴ * Y)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
        _ = ((Uᴴ * Y)ᴴ * Zᴴ).trace := Matrix.trace_mul_comm _ _
        _ = ((Yᴴ * U) * Zᴴ).trace := by
            conv_lhs =>
              arg 1; arg 1
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [htr]
  have hres : (unitaryTangentProj U Y - Y)ᴴ = -((2 : ℂ)⁻¹ • (Yᴴ + Uᴴ * Y * Uᴴ)) := by
    rw [unitaryTangentProj_def]
    have hdiff : ((2 : ℂ)⁻¹) • (Y - U * Yᴴ * U) - Y = -((2 : ℂ)⁻¹ • (Y + U * Yᴴ * U)) := by
      ext a b; simp [smul_eq_mul]; ring
    rw [hdiff, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
      show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by simp, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hres, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul, Matrix.add_mul,
    Matrix.trace_add, Complex.neg_re, show ((2 : ℂ)⁻¹ • ((Yᴴ * W).trace +
      (Uᴴ * Y * Uᴴ * W).trace)).re = (2 : ℝ)⁻¹ * ((Yᴴ * W).trace +
      (Uᴴ * Y * Uᴴ * W).trace).re by
        rw [smul_eq_mul, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul],
    Complex.add_re, hterm1, hterm2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, hZ,
    Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  ring

private noncomputable def unitaryRePoly (N d : ℕ) (i : Fin N) (a b : Fin d) :
    MvPolynomial (Fin (N * (d * (d * 2)))) ℝ :=
  (∑ c : Fin d,
    (MvPolynomial.X (matIdx N d (i, c, a, 0)) * MvPolynomial.X (matIdx N d (i, c, b, 0)) +
     MvPolynomial.X (matIdx N d (i, c, a, 1)) * MvPolynomial.X (matIdx N d (i, c, b, 1)))) -
    MvPolynomial.C (if a = b then (1 : ℝ) else 0)

private noncomputable def unitaryImPoly (N d : ℕ) (i : Fin N) (a b : Fin d) :
    MvPolynomial (Fin (N * (d * (d * 2)))) ℝ :=
  ∑ c : Fin d,
    (MvPolynomial.X (matIdx N d (i, c, a, 0)) * MvPolynomial.X (matIdx N d (i, c, b, 1)) -
     MvPolynomial.X (matIdx N d (i, c, a, 1)) * MvPolynomial.X (matIdx N d (i, c, b, 0)))

private noncomputable def unitaryConfigSet (N d : ℕ) : Set (Fin (N * (d * (d * 2))) → ℝ) :=
  (⋂ i : Fin N, ⋂ a : Fin d, ⋂ b : Fin d, {z | MvPolynomial.eval z (unitaryRePoly N d i a b) = 0}) ∩
  (⋂ i : Fin N, ⋂ a : Fin d, ⋂ b : Fin d, {z | MvPolynomial.eval z (unitaryImPoly N d i a b) = 0})

open scoped Matrix.Norms.Frobenius in
private lemma mem_unitaryConfigSet_iff (N d : ℕ) (z : Fin (N * (d * (d * 2))) → ℝ) :
    z ∈ unitaryConfigSet N d ↔
      ∀ i : Fin N, (matrixConfigEquiv N d).symm z i ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  simp only [unitaryConfigSet, mem_inter_iff, mem_iInter, mem_ofPred_eq, unitaryRePoly,
    unitaryImPoly, map_sub, map_sum, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    sub_eq_zero]
  constructor
  · rintro ⟨hre, him⟩ i
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    apply Complex.ext
    · have h1 := hre i a b
      rw [Matrix.mul_apply, Complex.re_sum]
      simp_rw [Matrix.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, matrixConfigEquiv_symm_apply]
      simpa [Matrix.one_apply, apply_ite Complex.re] using h1
    · have h2 := him i a b
      rw [Matrix.mul_apply, Complex.im_sum]
      simp_rw [Matrix.star_apply, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, matrixConfigEquiv_symm_apply]
      simpa [Matrix.one_apply, apply_ite Complex.im, sub_eq_add_neg] using h2
  · intro hunit
    refine ⟨fun i a b ↦ ?_, fun i a b ↦ ?_⟩
    · have h1 := congrArg Complex.re (congrFun (congrFun (hunit i).1 a) b)
      rw [Matrix.mul_apply, Complex.re_sum] at h1
      simp_rw [Matrix.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, matrixConfigEquiv_symm_apply] at h1
      simpa [Matrix.one_apply, apply_ite Complex.re] using h1
    · have h2 := congrArg Complex.im (congrFun (congrFun (hunit i).1 a) b)
      rw [Matrix.mul_apply, Complex.im_sum] at h2
      simp_rw [Matrix.star_apply, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, matrixConfigEquiv_symm_apply] at h2
      simpa [Matrix.one_apply, apply_ite Complex.im, sub_eq_add_neg] using h2

private lemma isClosed_unitaryConfigSet (N d : ℕ) : IsClosed (unitaryConfigSet N d) :=
  (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (MvPolynomial.continuous_eval _)).inter
  (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (MvPolynomial.continuous_eval _))

private lemma isSemialgebraic_unitaryConfigSet (N d : ℕ) :
    TauCeti.IsSemialgebraic (unitaryConfigSet N d) :=
  (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.IsSemialgebraic.iInter fun _ ↦
    TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _).inter
  (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.IsSemialgebraic.iInter fun _ ↦
    TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _)

open scoped Matrix.Norms.Frobenius in
private lemma unitaryConfigSet_subset_closedBall (N d : ℕ) :
    unitaryConfigSet N d ⊆ Metric.closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  have hunit := (mem_unitaryConfigSet_iff N d z).1 hz ((matIdx N d).symm k).1
  set p := (matIdx N d).symm k
  have hdiag := congrArg Complex.re (congrFun (congrFun hunit.1 p.2.2.1) p.2.2.1)
  rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hdiag
  simp_rw [Matrix.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, matrixConfigEquiv_symm_apply] at hdiag
  have hle : z (matIdx N d (p.1, p.2.1, p.2.2.1, 0)) ^ 2 +
      z (matIdx N d (p.1, p.2.1, p.2.2.1, 1)) ^ 2 ≤ 1 := by
    have hterm := Finset.single_le_sum (f := fun c : Fin d ↦
        z (matIdx N d (p.1, c, p.2.2.1, 0)) * z (matIdx N d (p.1, c, p.2.2.1, 0)) -
          (-z (matIdx N d (p.1, c, p.2.2.1, 1))) * z (matIdx N d (p.1, c, p.2.2.1, 1)))
      (fun c _ ↦ by
        nlinarith [mul_self_nonneg (z (matIdx N d (p.1, c, p.2.2.1, 0))),
          mul_self_nonneg (z (matIdx N d (p.1, c, p.2.2.1, 1)))])
      (Finset.mem_univ p.2.1)
    nlinarith [hterm, hdiag]
  have hk_sq : z k ^ 2 ≤ 1 := by
    have hkp : matIdx N d p = k := (matIdx N d).apply_symm_apply k
    have hr : p.2.2.2 = 0 ∨ p.2.2.2 = 1 := by
      rcases p.2.2.2 with ⟨r, hr_lt⟩
      interval_cases r <;> simp
    rcases hr with hr0 | hr1
    · have hk0 : matIdx N d (p.1, p.2.1, p.2.2.1, 0) = k := by rw [← hkp, ← hr0]
      rw [← hk0]
      nlinarith [sq_nonneg (z (matIdx N d (p.1, p.2.1, p.2.2.1, 1)))]
    · have hk1 : matIdx N d (p.1, p.2.1, p.2.2.1, 1) = k := by rw [← hkp, ← hr1]
      rw [← hk1]
      nlinarith [sq_nonneg (z (matIdx N d (p.1, p.2.1, p.2.2.1, 0)))]
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (z k), sq_abs (z k)]

private noncomputable def matrixPotentialPoly (N d : ℕ) (κ : ℝ) :
    MvPolynomial (Fin (N * (d * (d * 2)))) ℝ :=
  -(MvPolynomial.C (κ / (2 * (N : ℝ)))) *
    ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d,
      (MvPolynomial.X (matIdx N d (i, a, b, 0)) * MvPolynomial.X (matIdx N d (j, a, b, 0)) +
       MvPolynomial.X (matIdx N d (i, a, b, 1)) * MvPolynomial.X (matIdx N d (j, a, b, 1)))

open scoped Matrix.Norms.Frobenius in
private lemma eval_matrixPotentialPoly [NeZero N] (κ : ℝ) (z : Fin (N * (d * (d * 2))) → ℝ) :
    MvPolynomial.eval z (matrixPotentialPoly N d κ) =
      matrixPotential κ ((matrixConfigEquiv N d).symm z) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [matrixPotential_def, matrixOrderParamSq_def]
  simp only [matrixPotentialPoly, map_mul, map_neg, MvPolynomial.eval_C, map_sum, map_add,
    MvPolynomial.eval_X]
  rw [show -(κ / 2) * (N : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (((matrixConfigEquiv N d).symm z i)ᴴ * (matrixConfigEquiv N d).symm z j).trace.re) =
      -(κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
        (((matrixConfigEquiv N d).symm z i)ᴴ * (matrixConfigEquiv N d).symm z j).trace.re by
    field_simp [hN]]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    matrixConfigEquiv_symm_apply]
  ring

open scoped Matrix.Norms.Frobenius in
private lemma continuousOn_matrixConfig {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU_cont : ∀ i, ContinuousOn (U i) (Ici 0)) :
    ContinuousOn (fun t ↦ matrixConfigEquiv N d (fun i ↦ U i t)) (Ici 0) := by
  refine continuousOn_pi.2 fun k ↦ ?_
  set p := (matIdx N d).symm k
  have hk_eq : (fun t ↦ matrixConfigEquiv N d (fun i ↦ U i t) k) = fun t ↦
      if p.2.2.2 = 0 then (U p.1 t p.2.1 p.2.2.1).re else (U p.1 t p.2.1 p.2.2.1).im := by
    funext t
    have hkp : matIdx N d p = k := (matIdx N d).apply_symm_apply k
    conv_lhs => rw [← hkp]
    exact matrixConfigEquiv_apply_idx N d (fun i ↦ U i t) p.1 p.2.1 p.2.2.1 p.2.2.2
  have hcont_entry : ContinuousOn (fun t ↦ U p.1 t p.2.1 p.2.2.1) (Ici 0) :=
    continuousOn_pi.1 ((continuousOn_pi.1 (hU_cont p.1)) p.2.1) p.2.2.1
  rw [hk_eq]
  split_ifs
  · exact Complex.continuous_re.continuousOn.comp hcont_entry (fun _ _ ↦ mem_univ _)
  · exact Complex.continuous_im.continuousOn.comp hcont_entry (fun _ _ ↦ mem_univ _)

open scoped Matrix.Norms.Frobenius in
private lemma hasDerivAt_matrixConfig {κ : ℝ} {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU_deriv : ∀ i t, 0 < t →
      HasDerivAt (U i) ((0 + (κ : ℂ) • skewCoupling (fun k ↦ U k t) i) * U i t) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ matrixConfigEquiv N d (fun i ↦ U i s))
      (matrixConfigEquiv N d (fun i ↦ (κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t)) t := by
  refine hasDerivAt_pi.2 fun k ↦ ?_
  set p := (matIdx N d).symm k
  have hkp : matIdx N d p = k := (matIdx N d).apply_symm_apply k
  have hk_eq : (fun s ↦ matrixConfigEquiv N d (fun i ↦ U i s) k) = fun s ↦
      if p.2.2.2 = 0 then (U p.1 s p.2.1 p.2.2.1).re else (U p.1 s p.2.1 p.2.2.1).im := by
    funext s
    conv_lhs => rw [← hkp]
    exact matrixConfigEquiv_apply_idx N d (fun i ↦ U i s) p.1 p.2.1 p.2.2.1 p.2.2.2
  have hval_eq : matrixConfigEquiv N d
      (fun i ↦ (κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t) k =
      if p.2.2.2 = 0 then
        (((κ : ℂ) • skewCoupling (fun j ↦ U j t) p.1 * U p.1 t) p.2.1 p.2.2.1).re
      else (((κ : ℂ) • skewCoupling (fun j ↦ U j t) p.1 * U p.1 t) p.2.1 p.2.2.1).im := by
    conv_lhs => rw [← hkp]
    exact matrixConfigEquiv_apply_idx N d _ p.1 p.2.1 p.2.2.1 p.2.2.2
  have hderiv_entry : HasDerivAt (fun s ↦ U p.1 s p.2.1 p.2.2.1)
      (((κ : ℂ) • skewCoupling (fun j ↦ U j t) p.1 * U p.1 t) p.2.1 p.2.2.1) t := by
    have hd := hasDerivAt_pi.1 ((hasDerivAt_pi.1 (hU_deriv p.1 t ht)) p.2.1) p.2.2.1
    simpa [zero_add] using hd
  rw [hk_eq, hval_eq]
  split_ifs
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hderiv_entry
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hderiv_entry

open scoped Matrix.Norms.Frobenius in
private lemma matrixConfig_frechetNormalCone {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol (fun _ ↦ 0) κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ} (ht : 0 < t) :
    let e := matrixConfigEquiv N d
    let u := e (fun i ↦ U i t)
    let u' := e (fun i ↦ (κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t)
    let g' := (matrixPotentialGradCLM κ (e.symm u)).comp
      (e.symm : (Fin (N * (d * (d * 2))) → ℝ) →L[ℝ] _)
    coordDual (-u') - g' ∈ frechetNormalCone (unitaryConfigSet N d) u := by
  intro e u u' g'
  have hu_mem : u ∈ unitaryConfigSet N d := (mem_unitaryConfigSet_iff N d u).2 fun i ↦ by
    simpa [u, e] using hU.mem_unitaryGroup (fun _ ↦ Matrix.isHermitian_zero) hU₀ i ht.le
  rw [mem_frechetNormalCone_iff_exists_pos]
  refine ⟨hu_mem, fun ε hε ↦ ?_⟩
  let Y : Matrix (Fin d) (Fin d) ℂ := -(κ : ℂ) • matrixMean (fun k ↦ U k t)
  have hY_nn : 0 ≤ frobNorm Y := frobNorm_nonneg Y
  let C : ℝ := (N : ℝ) * (frobNorm Y * ((d : ℝ) * (d : ℝ))) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun y hyM hy_dist ↦ ?_⟩
  have hy_unit : ∀ i : Fin N, e.symm y i ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (mem_unitaryConfigSet_iff N d y).1 hyM
  have hU_unit : ∀ i : Fin N, U i t ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun i ↦ hU.mem_unitaryGroup (fun _ ↦ Matrix.isHermitian_zero) hU₀ i ht.le
  have hdiff_val : (coordDual (-u') - g') (y - u) =
      ∑ i : Fin N, ((unitaryTangentProj (U i t) Y - Y)ᴴ * (e.symm y i - U i t)).trace.re := by
    have hu'_neg : -u' = e (fun i ↦ unitaryTangentProj (U i t) Y) := by
      rw [show -u' = e (fun i ↦ -((κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t)) from by
        rw [← map_neg]; rfl]
      congr 1; funext i
      rw [matrixRhs_eq_neg_unitaryTangentProj_grad κ (fun k ↦ U k t) (hU_unit i), neg_neg]
    have hy_sub : y - u = e (fun i ↦ e.symm y i - U i t) := by
      dsimp only [u]; symm
      rw [show (fun i ↦ e.symm y i - U i t) = e.symm y - fun i ↦ U i t from rfl,
        map_sub, e.apply_symm_apply]
    rw [sub_apply, coordDual_apply, hu'_neg, hy_sub,
      sum_mul_matrixConfigEquiv N d _ _,
      show g' (e (fun i ↦ e.symm y i - U i t)) =
          matrixPotentialGradCLM κ (fun i ↦ U i t) (fun i ↦ e.symm y i - U i t) from by
        change matrixPotentialGradCLM κ (e.symm u) (e.symm (e (fun i ↦ e.symm y i - U i t))) = _
        rw [show e.symm u = fun i ↦ U i t from e.symm_apply_apply _, e.symm_apply_apply],
      matrixPotentialGradCLM_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hW_sq : ∀ i : Fin N, frobNorm (e.symm y i - U i t) ^ 2 ≤
      2 * ((d : ℝ) * (d : ℝ)) * ‖y - u‖ ^ 2 := fun i ↦ by
    rw [frobNorm_eq_norm, Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hterm : ∀ a b : Fin d, Complex.normSq ((e.symm y i - U i t) a b) ≤ 2 * ‖y - u‖ ^ 2 :=
      fun a b ↦ by
        rw [Complex.normSq_apply, Matrix.sub_apply]
        have h0 : |((e.symm y i a b).re - (U i t a b).re)| ≤ ‖y - u‖ := by
          have hc := norm_le_pi_norm (y - u) (matIdx N d (i, a, b, 0))
          rw [Real.norm_eq_abs, Pi.sub_apply] at hc
          simpa [u, e, matrixConfigEquiv_apply_idx, matrixConfigEquiv_symm_apply] using hc
        have h1 : |((e.symm y i a b).im - (U i t a b).im)| ≤ ‖y - u‖ := by
          have hc := norm_le_pi_norm (y - u) (matIdx N d (i, a, b, 1))
          rw [Real.norm_eq_abs, Pi.sub_apply] at hc
          simpa [u, e, matrixConfigEquiv_apply_idx, matrixConfigEquiv_symm_apply] using hc
        have hs0 : ((e.symm y i a b).re - (U i t a b).re) ^ 2 ≤ ‖y - u‖ ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
        have hs1 : ((e.symm y i a b).im - (U i t a b).im) ^ 2 ≤ ‖y - u‖ ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        simp only [Complex.sub_re, Complex.sub_im]; nlinarith
    calc ∑ a : Fin d, ∑ b : Fin d, Complex.normSq ((e.symm y i - U i t) a b)
        ≤ ∑ _a : Fin d, ∑ _b : Fin d, (2 * ‖y - u‖ ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
      _ = 2 * ((d : ℝ) * (d : ℝ)) * ‖y - u‖ ^ 2 := by simp; ring
  have hsum_le : (coordDual (-u') - g') (y - u) ≤ C * ‖y - u‖ ^ 2 := by
    rw [hdiff_val]
    calc ∑ i : Fin N, ((unitaryTangentProj (U i t) Y - Y)ᴴ * (e.symm y i - U i t)).trace.re
        = ∑ i : Fin N, (1 / 2 : ℝ) *
            (((Yᴴ * U i t) * ((e.symm y i - U i t)ᴴ * (e.symm y i - U i t))).trace.re) :=
          Finset.sum_congr rfl fun i _ ↦
            trace_re_normal_proj_sub_mul (hU_unit i) (hy_unit i)
      _ ≤ ∑ i : Fin N, (1 / 2 : ℝ) * (frobNorm Y * frobNorm (e.symm y i - U i t) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          set W := e.symm y i - U i t
          calc ((Yᴴ * U i t) * (Wᴴ * W)).trace.re
              ≤ |((Yᴴ * U i t) * (Wᴴ * W)).trace.re| := le_abs_self _
            _ ≤ ‖((Yᴴ * U i t) * (Wᴴ * W)).trace‖ := Complex.abs_re_le_norm _
            _ ≤ frobNorm (Yᴴ * U i t) * frobNorm (Wᴴ * W) := norm_trace_mul_le_frobNorm _ _
            _ ≤ frobNorm Y * frobNorm W ^ 2 := by
                rw [frobNorm_mul_unitary (hU_unit i), frobNorm_conjTranspose]
                refine mul_le_mul_of_nonneg_left ?_ (frobNorm_nonneg _)
                calc frobNorm (Wᴴ * W) ≤ frobNorm Wᴴ * frobNorm W := frobNorm_mul_le _ _
                  _ = frobNorm W ^ 2 := by rw [frobNorm_conjTranspose, sq]
      _ ≤ ∑ _i : Fin N, (1 / 2 : ℝ) *
            (frobNorm Y * (2 * ((d : ℝ) * (d : ℝ)) * ‖y - u‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hW_sq i) (frobNorm_nonneg _)) (by positivity)
      _ = (N : ℝ) * (frobNorm Y * ((d : ℝ) * (d : ℝ))) * ‖y - u‖ ^ 2 := by simp; ring
      _ ≤ C * ‖y - u‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)
  calc (coordDual (-u') - g') (y - u)
      ≤ C * ‖y - u‖ ^ 2 := hsum_le
    _ = (C * ‖y - u‖) * ‖y - u‖ := by ring
    _ ≤ ε * ‖y - u‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc C * ‖y - u‖ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hy_dist.le hC_pos.le
          _ = ε := by field_simp [hC_pos.ne']

/-- **Proposition 2.5(ii)** (`\label{P2.3}`, zero-Hamiltonian convergence on `\mathbf{U}(d)`):
any unitary solution `U` to `(B-4)` (`H_i = 0`) converges as `t \to \infty` for arbitrary `κ` and
initial data `U(0) \in \mathbf{U}(d)^N`. -/
theorem tendsto_homog_continuousLoheMatrixSol {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol (fun _ ↦ 0) κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    open scoped Matrix.Norms.Frobenius in
    ∀ i : Fin N, ∃ L_inf : Matrix (Fin d) (Fin d) ℂ, Tendsto (U i) atTop (𝓝 L_inf) := by
  open scoped Matrix.Norms.Frobenius in
  by_cases hN0 : N = 0
  · subst hN0; intro i; exact Fin.elim0 i
  have : NeZero N := ⟨hN0⟩
  by_cases hκ0 : κ = 0
  · subst hκ0
    obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
    intro i
    have hconst : ∀ t ≥ (0 : ℝ), U i t = U i 0 := fun t ht ↦ by
      ext a b
      have hc : ContinuousOn (fun s ↦ U i s a b) (Ici 0) :=
        continuousOn_pi.1 ((continuousOn_pi.1 (hU_cont i)) a) b
      have hd : ∀ s > (0 : ℝ), HasDerivAt (fun τ ↦ U i τ a b) 0 s := fun s hs ↦ by
        have h1 := hasDerivAt_pi.1 ((hasDerivAt_pi.1 (hU_deriv i s hs)) a) b
        simpa [smul_zero, zero_add] using h1
      exact eq_on_Ici_of_hasDerivAt_zero hc hd ht
    exact ⟨U i 0, tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (hconst t ht).symm)⟩
  let m : ℕ := N * (d * (d * 2))
  let e := matrixConfigEquiv N d
  let u : ℝ → Fin m → ℝ := fun t ↦ e (fun i ↦ U i t)
  let u' : ℝ → Fin m → ℝ := fun t ↦
    e (fun i ↦ (κ : ℂ) • skewCoupling (fun k ↦ U k t) i * U i t)
  let P : MvPolynomial (Fin m) ℝ := matrixPotentialPoly N d κ
  obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  have hu_cont : ContinuousOn u (Ici 0) := continuousOn_matrixConfig hU_cont
  have hu_mem : ∀ t ≥ (0 : ℝ), u t ∈ unitaryConfigSet N d := fun t ht ↦
    (mem_unitaryConfigSet_iff N d (u t)).2 fun i ↦ by
      simpa [u, e] using hU.mem_unitaryGroup (fun _ ↦ Matrix.isHermitian_zero) hU₀ i ht
  have hu_deriv : ∀ t > (0 : ℝ), HasDerivAt u (u' t) t := fun t ht ↦
    hasDerivAt_matrixConfig (fun i s hs ↦ by simpa using hU_deriv i s hs) ht
  have hV_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ MvPolynomial.eval (u s) P)
      (-∑ k : Fin m, (u' t k) ^ 2) t := fun t ht ↦ by
    have heq1 : (fun s ↦ MvPolynomial.eval (u s) P) =
        fun s ↦ matrixPotential κ (fun i ↦ U i s) :=
      funext fun s ↦ by simpa [u, e, P] using eval_matrixPotentialPoly κ (u s)
    rw [heq1, sum_sq_matrixConfigEquiv N d _]
    exact hasDerivAt_matrixPotential_along_sol hU hU₀ ht
  let g' : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ :=
    fun z ↦ (matrixPotentialGradCLM κ (e.symm z)).comp (e.symm : (Fin m → ℝ) →L[ℝ] _)
  have hg_fderiv : ∀ z, HasFDerivAt (fun y ↦ MvPolynomial.eval y P) (g' z) z := fun z ↦ by
    rw [show (fun y ↦ MvPolynomial.eval y P) = matrixPotential κ ∘ e.symm from
      funext (eval_matrixPotentialPoly κ)]
    exact (hasFDerivAt_matrixPotential κ (e.symm z)).comp z e.symm.hasFDerivAt
  have hnormal : ∀ t > (0 : ℝ),
      coordDual (-u' t) - g' (u t) ∈ frechetNormalCone (unitaryConfigSet N d) (u t) :=
    fun t ht ↦ matrixConfig_frechetNormalCone hU hU₀ ht
  obtain ⟨L, hL⟩ :=
    tendsto_of_semialgebraic_kl_flow (isClosed_unitaryConfigSet N d)
      (isSemialgebraic_unitaryConfigSet N d) (unitaryConfigSet_subset_closedBall N d)
      P hu_cont hu_mem hu_deriv hV_deriv hg_fderiv hnormal
  intro i
  refine ⟨e.symm L i, ?_⟩
  have hcont_i : Continuous (fun z : Fin m → ℝ ↦ e.symm z i) :=
    (continuous_apply i).comp e.symm.continuous
  have hlim : Tendsto (fun t ↦ e.symm (u t) i) atTop (𝓝 (e.symm L i)) :=
    hcont_i.continuousAt.tendsto.comp hL
  simpa [u] using hlim

/-- **Proposition 2.5(ii)** (`\label{P2.3}`, homogeneous rotating-frame convergence on
`\mathbf{U}(d)`): if `U` solves `(B-1)` with identical Hermitian Hamiltonian `H_i = H` and
unitary initial data `U_i(0) \in \mathbf{U}(d)`, then `e^{\mathrm{i} t H} U_i(t)` converges as
`t \to \infty` for every `i` (`main.tex:269`). -/
theorem tendsto_exp_I_smul_continuousLoheMatrixSol
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol (fun _ ↦ H) κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    open scoped Matrix.Norms.Frobenius in
    ∀ i : Fin N, ∃ L_inf : Matrix (Fin d) (Fin d) ℂ,
      Tendsto (fun t : ℝ ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U i t)
        atTop (𝓝 L_inf) := by
  obtain ⟨hL_sol, _, hL_unit⟩ := isContinuousLoheMatrixSol_exp_I_smul_mul hH hU hU₀
  exact tendsto_homog_continuousLoheMatrixSol hL_sol (fun i ↦ hL_unit i 0 le_rfl)

/-- Zero-Hamiltonian `(B-4)` solutions exhibit asymptotic state-locking for arbitrary `κ` and
arbitrary unitary initial data. -/
theorem exhibitsAsymptoticStateLocking_of_zero_hamiltonian {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol (fun _ ↦ 0) κ U)
    (hU₀ : ∀ i, U i 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ExhibitsAsymptoticStateLocking U := by
  rw [exhibitsAsymptoticStateLocking_iff]
  intro i j
  obtain ⟨Li, hLi⟩ := tendsto_homog_continuousLoheMatrixSol hU hU₀ i
  obtain ⟨Lj, hLj⟩ := tendsto_homog_continuousLoheMatrixSol hU hU₀ j
  open scoped Matrix.Norms.Frobenius in
  exact ⟨Li * Ljᴴ, hLi.mul ((continuous_conjTranspose_frob d).continuousAt.tendsto.comp hLj)⟩

end MatrixKLConvergence

end Papers.arxiv_2110_12366
