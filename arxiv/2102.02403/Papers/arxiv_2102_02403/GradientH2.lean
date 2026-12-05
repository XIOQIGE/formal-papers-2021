module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2102_02403.GradientCalculus
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Differentiability and Exact Gradient of the `\mathcal{H}_2` Cost (Theorem 1)

This module formalizes the exact partial derivatives and Frobenius gradient of `h2Cost` from
Section III-B (``–``) and Appendix C of Nandini Negi and Aranya
Chakrabortty, *Optimal Co-Designs of Communication and Control in Bandwidth-Constrained
Cyber-Physical Systems* (`arXiv:2102.02403v1`), building on `GradientCalculus`.

## Main declarations

- `Papers.arxiv_2102_02403.differentiableAt_h2Cost`,
  `Papers.arxiv_2102_02403.differentiableOn_h2Cost`,
  `Papers.arxiv_2102_02403.differentiableOn_h2Cost_inStabilitySet`: joint Fréchet
  differentiability of `J` on `InStabilitySetOpen` and `InStabilitySet` under the Frobenius norm.
- `Papers.arxiv_2102_02403.h2Cost_hasDerivAt_tauO`,
  `Papers.arxiv_2102_02403.h2Cost_hasDerivAt_c`,
  `Papers.arxiv_2102_02403.h2Cost_hasFDerivAt_K`,
  `Papers.arxiv_2102_02403.h2Cost_hasGradientAt_K`: exact partial derivatives and Frobenius
  gradient formulas (Theorem 1, ``).
- `Papers.arxiv_2102_02403.theorem_grad_h2Cost`,
  `Papers.arxiv_2102_02403.theorem_grad_h2Cost_of_Bw_eq_B`: packaged Theorem 1 statement and its
  `plant.Bw = plant.B` specialization.

## Source correspondence

- Theorem 1 (``, eqs. `(25)`–`(27)`) and Appendix C (eqs. `(60)`–`(65)`).

## Formalization Notes

In eqs. `(18a)`, `(20)`, and `(21)`, the source uses `\mathcal{B}` as shorthand for
`\mathcal{B}_w = M B_w`; `theorem_grad_h2Cost_of_Bw_eq_B` proves the `plant.Bw = plant.B`
specialization.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder Topology

/-! ### 1. Exact Partial Derivatives of `h2Cost` -/

section PartialDerivatives

open scoped Matrix.Norms.L2Operator

/-- Partial derivative of `h2Cost` with respect to total round-trip delay `\tau_o`:
`J'(\tau_o) = -\frac{2}{\tau_o^2} \mathrm{Tr}(\Lambda^T P L)`. -/
theorem h2Cost_hasDerivAt_tauO {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (htau : 0 < tauO) (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    HasDerivAt (fun x ↦ h2Cost (N := N) wts T K x c)
      (-(2 / tauO ^ 2) *
        ((lambdaMat N n)ᵀ * lyapunovP (N := N) wts T K tauO c *
          lyapunovL (N := N) plant T K tauO c).trace)
      tauO := by
  let Afn : ℝ → Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
    fun x ↦ (1 / x) • lambdaMat N n + barA N plant.A - scriptB N plant.B * tildeC T K c
  let Qfn : ℝ → Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
    fun _ ↦ closedLoopOutputGram (N := N) wts T K c
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / tauO ^ 2)) tauO := by
    have h := hasDerivAt_inv (ne_of_gt htau)
    simpa [one_div, neg_div] using h
  have hA : HasDerivAt Afn ((-(1 / tauO ^ 2)) • lambdaMat N n) tauO := by
    have h1 : HasDerivAt (fun x ↦ (1 / x) • lambdaMat N n)
        ((-(1 / tauO ^ 2)) • lambdaMat N n) tauO :=
      hinv.smul_const (lambdaMat N n)
    simpa [Afn] using (h1.add_const (barA N plant.A)).sub_const
      (scriptB N plant.B * tildeC T K c)
  have hQ : HasDerivAt Qfn 0 tauO := hasDerivAt_const tauO _
  have hAcl_eq : Afn tauO = closedLoopMat (N := N) plant T K tauO c :=
    (closedLoopMat_eq_lemma1 hN plant T K (ne_of_gt htau) c).symm
  have hAhurw : (Afn tauO).IsHurwitzStable := by
    rw [hAcl_eq]
    exact hAcl
  obtain ⟨hf, hderiv_eq⟩ := hasFDerivAt_trace_lyapunovRightSolve_comp hA.hasFDerivAt
    hQ.hasFDerivAt hAhurw (scriptBw N plant.Bw)
  have hderiv_raw := hf.hasDerivAt
  have hP0 : lyapunovRightSolve (Afn tauO)ᵀ (-Qfn tauO) =
      lyapunovP (N := N) wts T K tauO c := by
    rw [hAcl_eq]
    exact (lyapunovP_eq_solve wts T hAcl).symm
  have hL0 : lyapunovRightSolve (Afn tauO)
      (-(scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ)) =
      lyapunovL (N := N) plant T K tauO c := by
    rw [hAcl_eq]
    exact (lyapunovL_eq_solve plant T hAcl).symm
  have hPsymm : (lyapunovP (N := N) wts T K tauO c).IsSymm := (lyapunovP_spec wts T hAcl).2.1
  have hLsymm : (lyapunovL (N := N) plant T K tauO c).IsSymm := (lyapunovL_spec plant T hAcl).2.1
  have hval : ((traceSandwichCLM N r n (scriptBw N plant.Bw)).comp
      (fderiv ℝ (fun x ↦ lyapunovRightSolve (Afn x)ᵀ (-Qfn x)) tauO)) 1 =
      -(2 / tauO ^ 2) *
        ((lambdaMat N n)ᵀ * lyapunovP (N := N) wts T K tauO c *
          lyapunovL (N := N) plant T K tauO c).trace := by
    change ( (scriptBw N plant.Bw)ᵀ *
        fderiv ℝ (fun x ↦ lyapunovRightSolve (Afn x)ᵀ (-Qfn x)) tauO 1 *
        scriptBw N plant.Bw ).trace = _
    rw [hderiv_eq 1, hP0, hL0]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, add_zero]
    set P := lyapunovP (N := N) wts T K tauO c
    set L := lyapunovL (N := N) plant T K tauO c
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hP_t : P = Pᵀ := hPsymm.eq.symm
    have hadd : ((lambdaMat N n)ᵀ * P + P * lambdaMat N n) * L =
        (lambdaMat N n)ᵀ * P * L + Pᵀ * lambdaMat N n * L := by
      rw [Matrix.add_mul]
      conv_lhs => rhs; rw [hP_t]
    rw [hadd, trace_transpose_mul_add_right_symm (lambdaMat N n) P hLsymm]
    ring
  have hderiv : HasDerivAt
      (fun x ↦ ((scriptBw N plant.Bw)ᵀ * lyapunovRightSolve (Afn x)ᵀ (-Qfn x) *
        scriptBw N plant.Bw).trace)
      (-(2 / tauO ^ 2) *
        ((lambdaMat N n)ᵀ * lyapunovP (N := N) wts T K tauO c *
          lyapunovL (N := N) plant T K tauO c).trace)
      tauO := by
    rw [← hval]
    exact hderiv_raw
  have hopen : IsOpen {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ |
      InStabilitySetOpen (N := N) plant T p} := isOpen_inStabilitySetOpen hN plant T
  have hslice_open : IsOpen {x : ℝ | InStabilitySetOpen (N := N) plant T (K, x, c)} :=
    hopen.preimage (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hev : (fun x ↦ h2Cost (N := N) wts T K x c) =ᶠ[𝓝 tauO]
      (fun x ↦ ((scriptBw N plant.Bw)ᵀ * lyapunovRightSolve (Afn x)ᵀ (-Qfn x) *
        scriptBw N plant.Bw).trace) := by
    filter_upwards [hslice_open.mem_nhds ⟨htau, hAcl⟩] with x hx
    have hAx : Afn x = closedLoopMat (N := N) plant T K x c :=
      (closedLoopMat_eq_lemma1 hN plant T K (ne_of_gt hx.1) c).symm
    have hPx : lyapunovP (N := N) wts T K x c = lyapunovRightSolve (Afn x)ᵀ (-Qfn x) := by
      rw [hAx]
      exact lyapunovP_eq_solve wts T hx.2
    change ((scriptBw N plant.Bw)ᵀ * lyapunovP (N := N) wts T K x c *
      scriptBw N plant.Bw).trace = _
    rw [hPx]
  exact hderiv.congr_of_eventuallyEq hev

/-- Partial derivative of `h2Cost` with respect to the delay ratio `c`:
`J'(c) = 2 \mathrm{Tr}(N_d'(c) K_d^T G L)`. -/
theorem h2Cost_hasDerivAt_c {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    HasDerivAt (fun x ↦ h2Cost (N := N) wts T K tauO x)
      (2 * (dNdMat N n c * (gainInter T K)ᵀ *
        gradientG (N := N) wts T K tauO c *
        lyapunovL (N := N) plant T K tauO c).trace)
      c := by
  let Cfn : ℝ → Matrix (Fin m) (DiscIdx N n) ℝ := fun x ↦ tildeC (N := N) T K x
  have hC : HasDerivAt Cfn (gainInter T K * (dNdMat N n c)ᵀ) c := by
    have h1 : HasDerivAt (fun x ↦ gainInter T K * (ndMat N n x)ᵀ)
        (gainInter T K * (dNdMat N n c)ᵀ) c := by
      have hnd := hasDerivAt_transpose (hasDerivAt_ndMat N n c)
      exact (mulLeftCLM (gainInter T K)).hasFDerivAt.comp_hasDerivAt c hnd
    exact h1.add_const (gainIntra T K * (noMat N n)ᵀ)
  obtain ⟨hf, hval⟩ := hasFDerivAt_h2Cost_of_tildeC wts T hC.hasFDerivAt rfl hAcl
  have hderiv_raw := hf.hasDerivAt
  have hderiv_eq :
      ((traceSandwichCLM N r n (scriptBw N plant.Bw)).comp
        (fderiv ℝ (fun x ↦ lyapunovRightSolve
          (tildeA N plant.A tauO - scriptB N plant.B * Cfn x)ᵀ
          (-(tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x))) c)) 1 =
        2 * (dNdMat N n c * (gainInter T K)ᵀ *
          gradientG (N := N) wts T K tauO c *
          lyapunovL (N := N) plant T K tauO c).trace := by
    rw [hval 1]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hderiv : HasDerivAt
      (fun x ↦ ((scriptBw N plant.Bw)ᵀ *
        lyapunovRightSolve (tildeA N plant.A tauO - scriptB N plant.B * Cfn x)ᵀ
          (-(tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x)) *
        scriptBw N plant.Bw).trace)
      (2 * (dNdMat N n c * (gainInter T K)ᵀ *
        gradientG (N := N) wts T K tauO c *
        lyapunovL (N := N) plant T K tauO c).trace)
      c := by
    rw [← hderiv_eq]
    exact hderiv_raw
  have hopen_hurw := isOpen_isHurwitzStable (DiscIdx N n)
  have hcont_A :
      Continuous (fun x : ℝ ↦ tildeA N plant.A tauO - scriptB N plant.B * Cfn x) := by
    have hnd_cont : Continuous (ndMat N n) :=
      (ndMatCLM N n).continuous.comp (continuous_pi fun _ ↦ continuous_pow _)
    have hCcont : Continuous Cfn :=
      ((mulLeftCLM (gainInter T K)).continuous.comp
        ((transposeCLM _ _).continuous.comp hnd_cont)).add continuous_const
    exact continuous_const.sub ((mulLeftCLM (scriptB N plant.B)).continuous.comp hCcont)
  have hev : (fun x ↦ h2Cost (N := N) wts T K tauO x) =ᶠ[𝓝 c]
      (fun x ↦ ((scriptBw N plant.Bw)ᵀ *
        lyapunovRightSolve (tildeA N plant.A tauO - scriptB N plant.B * Cfn x)ᵀ
          (-(tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x)) *
        scriptBw N plant.Bw).trace) := by
    have hnhds : {x : ℝ | (tildeA N plant.A tauO - scriptB N plant.B * Cfn x).IsHurwitzStable} ∈
        𝓝 c :=
      (hopen_hurw.preimage hcont_A).mem_nhds hAcl
    filter_upwards [hnhds] with x hx
    have hAx : tildeA N plant.A tauO - scriptB N plant.B * Cfn x =
        closedLoopMat (N := N) plant T K tauO x := rfl
    have hQx : tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x =
        closedLoopOutputGram (N := N) wts T K x := rfl
    have hPx : lyapunovP (N := N) wts T K tauO x =
        lyapunovRightSolve (tildeA N plant.A tauO - scriptB N plant.B * Cfn x)ᵀ
          (-(tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x)) := by
      rw [hAx, hQx]
      exact lyapunovP_eq_solve wts T (by simpa [hAx] using hx)
    change ((scriptBw N plant.Bw)ᵀ * lyapunovP (N := N) wts T K tauO x *
      scriptBw N plant.Bw).trace = _
    rw [hPx]
  exact hderiv.congr_of_eventuallyEq hev

private theorem hasFDerivAt_euclid_K
    {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    ∃ L_euclid : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] ℝ,
      HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin m × Fin n) ↦
          h2Cost (N := N) wts T (euclidToMat m n v) tauO c)
        L_euclid ((euclidToMat m n).symm K) ∧
      ∀ dv : EuclideanSpace ℝ (Fin m × Fin n),
        L_euclid dv =
          ((euclidToMat m n dv)ᵀ * h2GradK (N := N) wts T K tauO c).trace := by
  let C_clm : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] Matrix (Fin m) (DiscIdx N n) ℝ :=
    ({ toFun := fun v ↦ tildeC (N := N) T (euclidToMat m n v) c
       map_add' := fun v w ↦ by
         ext i q
         change (gainInter T (euclidToMat m n (v + w)) * (ndMat N n c)ᵀ +
             gainIntra T (euclidToMat m n (v + w)) * (noMat N n)ᵀ) i q =
           (gainInter T (euclidToMat m n v) * (ndMat N n c)ᵀ +
             gainIntra T (euclidToMat m n v) * (noMat N n)ᵀ +
             (gainInter T (euclidToMat m n w) * (ndMat N n c)ᵀ +
               gainIntra T (euclidToMat m n w) * (noMat N n)ᵀ)) i q
         simp only [map_add, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
           gainInter_def, gainIntra_def, Matrix.hadamard_apply]
         simp only [add_mul, Finset.sum_add_distrib]
         ring
       map_smul' := fun a v ↦ by
         ext i q
         rw [map_smul]
         set A := euclidToMat m n v
         change (gainInter T (a • A) * (ndMat N n c)ᵀ +
             gainIntra T (a • A) * (noMat N n)ᵀ) i q =
           (a • (gainInter T A * (ndMat N n c)ᵀ +
             gainIntra T A * (noMat N n)ᵀ)) i q
         simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
           Matrix.transpose_apply, gainInter_def, gainIntra_def, Matrix.hadamard_apply,
           smul_eq_mul]
         rw [mul_add, Finset.mul_sum, Finset.mul_sum]
         simp only [mul_assoc] } :
      EuclideanSpace ℝ (Fin m × Fin n) →ₗ[ℝ]
        Matrix (Fin m) (DiscIdx N n) ℝ).toContinuousLinearMap
  have hC_eq : C_clm ((euclidToMat m n).symm K) = tildeC (N := N) T K c := by
    simp [C_clm]
  obtain ⟨hf, hval⟩ := hasFDerivAt_h2Cost_of_tildeC wts T C_clm.hasFDerivAt hC_eq hAcl
  have hopen_hurw := isOpen_isHurwitzStable (DiscIdx N n)
  have hcont_A : Continuous (fun v : EuclideanSpace ℝ (Fin m × Fin n) ↦
      tildeA N plant.A tauO - scriptB N plant.B * C_clm v) :=
    continuous_const.sub ((mulLeftCLM (scriptB N plant.B)).continuous.comp C_clm.continuous)
  have hnhds : {v : EuclideanSpace ℝ (Fin m × Fin n) |
      (tildeA N plant.A tauO - scriptB N plant.B * C_clm v).IsHurwitzStable} ∈
      𝓝 ((euclidToMat m n).symm K) := by
    refine (hopen_hurw.preimage hcont_A).mem_nhds ?_
    change (tildeA N plant.A tauO -
      scriptB N plant.B * C_clm ((euclidToMat m n).symm K)).IsHurwitzStable
    rw [hC_eq]
    exact hAcl
  have hev : (fun v : EuclideanSpace ℝ (Fin m × Fin n) ↦
        h2Cost (N := N) wts T (euclidToMat m n v) tauO c) =ᶠ[𝓝 ((euclidToMat m n).symm K)]
      (fun v ↦ ((scriptBw N plant.Bw)ᵀ *
        lyapunovRightSolve (tildeA N plant.A tauO - scriptB N plant.B * C_clm v)ᵀ
          (-(tildeQ N wts.Q + (C_clm v)ᵀ * wts.R * C_clm v)) *
        scriptBw N plant.Bw).trace) := by
    filter_upwards [hnhds] with v hv
    have hAx : tildeA N plant.A tauO - scriptB N plant.B * C_clm v =
        closedLoopMat (N := N) plant T (euclidToMat m n v) tauO c := rfl
    have hQx : tildeQ N wts.Q + (C_clm v)ᵀ * wts.R * C_clm v =
        closedLoopOutputGram (N := N) wts T (euclidToMat m n v) c := rfl
    have hPx : lyapunovP (N := N) wts T (euclidToMat m n v) tauO c =
        lyapunovRightSolve (tildeA N plant.A tauO - scriptB N plant.B * C_clm v)ᵀ
          (-(tildeQ N wts.Q + (C_clm v)ᵀ * wts.R * C_clm v)) := by
      rw [hAx, hQx]
      exact lyapunovP_eq_solve wts T (by simpa [hAx] using hv)
    change ((scriptBw N plant.Bw)ᵀ *
      lyapunovP (N := N) wts T (euclidToMat m n v) tauO c * scriptBw N plant.Bw).trace = _
    rw [hPx]
  refine ⟨_, hf.congr_of_eventuallyEq hev, fun dv ↦ ?_⟩
  rw [hval dv]
  set dK := euclidToMat m n dv
  set G := gradientG (N := N) wts T K tauO c
  set L := lyapunovL (N := N) plant T K tauO c
  have hdC : C_clm dv = gainInter T dK * (ndMat N n c)ᵀ + gainIntra T dK * (noMat N n)ᵀ := rfl
  rw [hdC, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.add_mul, Matrix.trace_add]
  have h1 : (ndMat N n c * (gainInter T dK)ᵀ * G * L).trace =
      (dKᵀ * ((G * L * ndMat N n c) ⊙ interLayerMask T)).trace := by
    calc (ndMat N n c * (gainInter T dK)ᵀ * G * L).trace
        = ((gainInter T dK)ᵀ * (G * L * ndMat N n c)).trace := by
            rw [Matrix.mul_assoc (ndMat N n c) (gainInter T dK)ᵀ G,
              Matrix.mul_assoc (ndMat N n c) ((gainInter T dK)ᵀ * G) L,
              Matrix.trace_mul_comm (ndMat N n c) (((gainInter T dK)ᵀ * G) * L)]
            simp only [Matrix.mul_assoc]
      _ = (dKᵀ * (interLayerMask T ⊙ (G * L * ndMat N n c))).trace :=
            trace_hadamard_transpose_mul dK (interLayerMask T) (G * L * ndMat N n c)
      _ = (dKᵀ * ((G * L * ndMat N n c) ⊙ interLayerMask T)).trace := by
            rw [Matrix.hadamard_comm]
  have h2 : (noMat N n * (gainIntra T dK)ᵀ * G * L).trace =
      (dKᵀ * ((G * L * noMat N n) ⊙ intraLayerMask T)).trace := by
    calc (noMat N n * (gainIntra T dK)ᵀ * G * L).trace
        = ((gainIntra T dK)ᵀ * (G * L * noMat N n)).trace := by
            rw [Matrix.mul_assoc (noMat N n) (gainIntra T dK)ᵀ G,
              Matrix.mul_assoc (noMat N n) ((gainIntra T dK)ᵀ * G) L,
              Matrix.trace_mul_comm (noMat N n) (((gainIntra T dK)ᵀ * G) * L)]
            simp only [Matrix.mul_assoc]
      _ = (dKᵀ * (intraLayerMask T ⊙ (G * L * noMat N n))).trace :=
            trace_hadamard_transpose_mul dK (intraLayerMask T) (G * L * noMat N n)
      _ = (dKᵀ * ((G * L * noMat N n) ⊙ intraLayerMask T)).trace := by
            rw [Matrix.hadamard_comm]
  rw [h1, h2, ← Matrix.trace_add, ← Matrix.mul_add]
  rw [h2GradK_def, Matrix.mul_smul, Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat]

end PartialDerivatives

/-! ### 2. Frobenius Gradient, Joint Differentiability, and Main Gradient Package -/

section FrobeniusGradient

open scoped Matrix.Norms.Frobenius RealInnerProductSpace InnerProductSpace

private noncomputable def frobProdToEuclidCLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ :=
  ({ toFun := fun q ↦ ((euclidToMat m n).symm q.1, q.2)
     map_add' := fun _ _ ↦ by simp
     map_smul' := fun _ _ ↦ by simp } :
    Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ).toContinuousLinearMap

private theorem trace_transpose_mul_eq_frobenius_inner {m n : ℕ}
    (G dK : Matrix (Fin m) (Fin n) ℝ) :
    (dKᵀ * G).trace = ⟪G, dK⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  calc (dKᵀ * G).trace
      = ((dKᵀ * G)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (Gᵀ * dK).trace := by simp [Matrix.transpose_mul]

/-- Joint differentiability of `h2Cost` at any point of `InStabilitySetOpen` under the Frobenius
norm on `K`. -/
theorem differentiableAt_h2Cost {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ}
    (hp : InStabilitySetOpen (N := N) plant T p) :
    DifferentiableAt ℝ
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ h2Cost (N := N) wts T q.1 q.2.1 q.2.2)
      p := by
  have heq :
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ h2Cost (N := N) wts T q.1 q.2.1 q.2.2) =
      (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        h2Cost (N := N) wts T (euclidToMat m n q.1) q.2.1 q.2.2) ∘
        frobProdToEuclidCLM m n := by
    ext q
    simp [frobProdToEuclidCLM]
  rw [heq]
  have hp' : InStabilitySetOpen (N := N) plant T
      (euclidToMat m n (frobProdToEuclidCLM m n p).1,
        (frobProdToEuclidCLM m n p).2.1, (frobProdToEuclidCLM m n p).2.2) := by
    simpa [frobProdToEuclidCLM] using hp
  exact (hasFDerivAt_euclid_h2Cost hN wts T hp').comp p
    (frobProdToEuclidCLM m n).differentiableAt

/-- Joint differentiability of `h2Cost` on `{p | InStabilitySetOpen plant T p}` under the
Frobenius norm. -/
theorem differentiableOn_h2Cost {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn) :
    DifferentiableOn ℝ
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ h2Cost (N := N) wts T q.1 q.2.1 q.2.2)
      {p | InStabilitySetOpen (N := N) plant T p} :=
  fun _ hp ↦ (differentiableAt_h2Cost hN wts T hp).differentiableWithinAt

/-- Joint differentiability of `h2Cost` on the physical stability set `InStabilitySet`. -/
theorem differentiableOn_h2Cost_inStabilitySet {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn) :
    DifferentiableOn ℝ
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ h2Cost (N := N) wts T q.1 q.2.1 q.2.2)
      {p | InStabilitySet (N := N) plant T p} :=
  (differentiableOn_h2Cost hN wts T).mono fun _ hp ↦ hp.1

/-- Frobenius gradient of `K \mapsto J(K, \tau_o, c)`:
`\nabla J(K) = 2 ((G L N_d(c)) \circ \mathcal{I}_d + (G L N_o) \circ \mathcal{I}_o)`. -/
theorem h2Cost_hasGradientAt_K {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    HasGradientAt (fun K' ↦ h2Cost (N := N) wts T K' tauO c)
      (h2GradK (N := N) wts T K tauO c) K := by
  obtain ⟨L_euclid, hL, hL_apply⟩ := hasFDerivAt_euclid_K wts T hAcl
  let φ : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun A ↦ WithLp.toLp 2 (fun ij : Fin m × Fin n ↦ A ij.1 ij.2)
  have hnorm_φ : ∀ A : Matrix (Fin m) (Fin n) ℝ, ‖φ A‖ = ‖A‖ := by
    intro A
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Fintype.sum_prod_type]
    simp [φ]
  have hcont_φ : Continuous φ := by
    refine continuous_iff_continuousAt.mpr fun A ↦ ?_
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {B} hBA ↦ ?_⟩
    have hsub : φ B - φ A = φ (B - A) := by ext ⟨i, j⟩; rfl
    simpa [dist_eq_norm, hsub, hnorm_φ] using hBA
  have htend : Filter.Tendsto φ (𝓝 K) (𝓝 (φ K)) := hcont_φ.continuousAt.tendsto
  have hlo : (fun K' ↦ h2Cost (N := N) wts T K' tauO c - h2Cost (N := N) wts T K tauO c -
        ⟪h2GradK (N := N) wts T K tauO c, K' - K⟫_ℝ) =o[𝓝 K]
      fun K' ↦ φ K' - φ K := by
    have hlo_e := hL.isLittleO.comp_tendsto htend
    refine hlo_e.congr' (Filter.Eventually.of_forall fun K' ↦ ?_) Filter.EventuallyEq.rfl
    have heq1 : euclidToMat m n (φ K') = K' := by ext i j; rfl
    have heq2 : (euclidToMat m n).symm K = φ K := rfl
    have heqK : euclidToMat m n (φ K) = K := by ext i j; rfl
    have hsub : φ K' - φ K = φ (K' - K) := by ext ⟨i, j⟩; rfl
    have hLval : L_euclid (φ K' - φ K) = ⟪h2GradK (N := N) wts T K tauO c, K' - K⟫_ℝ := by
      rw [hsub, hL_apply (φ (K' - K))]
      have hmat : euclidToMat m n (φ (K' - K)) = K' - K := by ext i j; rfl
      rw [hmat, trace_transpose_mul_eq_frobenius_inner]
    simp only [Function.comp_apply, heq1, heq2, heqK, hLval]
  have hbig : (fun K' ↦ φ K' - φ K) =O[𝓝 K] fun K' ↦ K' - K := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun K' ↦ ?_)
    have hsub : φ K' - φ K = φ (K' - K) := by ext ⟨i, j⟩; rfl
    rw [one_mul, hsub, hnorm_φ]
  exact hasGradientAt_iff_isLittleO.mpr (hlo.trans_isBigO hbig)

/-- Fréchet derivative of `K \mapsto J(K, \tau_o, c)` with respect to the Frobenius norm, sending
`dK` to `\mathrm{Tr}(dK^T \nabla J(K))`. -/
theorem h2Cost_hasFDerivAt_K {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    ∃ L : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun K' ↦ h2Cost (N := N) wts T K' tauO c) L K ∧
      ∀ dK : Matrix (Fin m) (Fin n) ℝ,
        L dK = (dKᵀ * h2GradK (N := N) wts T K tauO c).trace := by
  let L_frob : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
    { toFun := fun dK ↦ (dKᵀ * h2GradK (N := N) wts T K tauO c).trace
      map_add' := fun A B ↦ by
        simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r A ↦ by
        change ((r • A)ᵀ * h2GradK (N := N) wts T K tauO c).trace =
          r • (Aᵀ * h2GradK (N := N) wts T K tauO c).trace
        have hsm : (r • A) = Matrix.of (fun i j ↦ r * A i j) := by
          ext i j
          simp
        rw [hsm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      cont := by
        have hlin : (fun dK : Matrix (Fin m) (Fin n) ℝ ↦
              (dKᵀ * h2GradK (N := N) wts T K tauO c).trace) =
            fun dK ↦ ⟪h2GradK (N := N) wts T K tauO c, dK⟫_ℝ :=
          funext fun dK ↦ trace_transpose_mul_eq_frobenius_inner _ dK
        rw [hlin]
        exact continuous_const.inner continuous_id }
  have hgrad := hasGradientAt_iff_isLittleO.mp (h2Cost_hasGradientAt_K wts T hAcl)
  refine ⟨L_frob, hasFDerivAt_iff_isLittleO.mpr ?_, fun _ ↦ rfl⟩
  refine hgrad.congr' (Filter.Eventually.of_forall fun K' ↦ ?_) Filter.EventuallyEq.rfl
  change _ = h2Cost (N := N) wts T K' tauO c - h2Cost (N := N) wts T K tauO c -
    ((K' - K)ᵀ * h2GradK (N := N) wts T K tauO c).trace
  rw [trace_transpose_mul_eq_frobenius_inner]

/-- Differentiability of `K \mapsto J(K, \tau_o, c)` at any Hurwitz-stable `K`. -/
theorem h2Cost_differentiableAt_K {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    DifferentiableAt ℝ (fun K' ↦ h2Cost (N := N) wts T K' tauO c) K :=
  let ⟨_, hL, _⟩ := h2Cost_hasFDerivAt_K wts T hAcl
  hL.differentiableAt

/-- Explicit formula for `gradient (fun K' ↦ h2Cost wts T K' tauO c) K`. -/
theorem h2Cost_gradient_K {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    gradient (fun K' ↦ h2Cost (N := N) wts T K' tauO c) K =
      h2GradK (N := N) wts T K tauO c :=
  (h2Cost_hasGradientAt_K wts T hAcl).gradient

/-- Evaluation of `fderiv ℝ (fun K' ↦ h2Cost wts T K' tauO c) K dK` as a matrix trace. -/
theorem h2Cost_fderiv_K_apply {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable)
    (dK : Matrix (Fin m) (Fin n) ℝ) :
    fderiv ℝ (fun K' ↦ h2Cost (N := N) wts T K' tauO c) K dK =
      (dKᵀ * h2GradK (N := N) wts T K tauO c).trace := by
  obtain ⟨L, hL, hL_apply⟩ := h2Cost_hasFDerivAt_K wts T hAcl
  rw [hL.fderiv, hL_apply dK]

/-- Evaluation of `fderiv ℝ (fun K' ↦ h2Cost wts T K' tauO c) K dK` as Frobenius inner product.
-/
theorem h2Cost_fderiv_K_apply_inner {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable)
    (dK : Matrix (Fin m) (Fin n) ℝ) :
    fderiv ℝ (fun K' ↦ h2Cost (N := N) wts T K' tauO c) K dK =
      ⟪h2GradK (N := N) wts T K tauO c, dK⟫_ℝ := by
  rw [h2Cost_fderiv_K_apply wts T hAcl dK, trace_transpose_mul_eq_frobenius_inner]

/-- Directional derivative of `K \mapsto J(K, \tau_o, c)` along `dK`. -/
theorem h2Cost_hasDerivAt_K {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable)
    (dK : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ h2Cost (N := N) wts T (K + t • dK) tauO c)
      ((dKᵀ * h2GradK (N := N) wts T K tauO c).trace) 0 := by
  obtain ⟨L, hL, hL_apply⟩ := h2Cost_hasFDerivAt_K wts T hAcl
  have hline : HasDerivAt (fun t : ℝ ↦ K + t • dK) dK 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • dK) ((1 : ℝ) • dK) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const dK
    rw [one_smul] at hsmul
    exact hsmul.const_add K
  have hK0 : K + (0 : ℝ) • dK = K := by simp
  rw [← hK0] at hL
  exact (hL.comp_hasDerivAt 0 hline).congr_deriv (hL_apply dK)

/-- Joint differentiability and exact partial and matrix derivatives of `h2Cost` on
`InStabilitySetOpen`: `J'(\tau_o)`, `J'(c)`, and `\nabla J(K)` in terms of `P`, `L`, and
`G = R \tilde{C}(K, c) - \mathcal{B}^T P`. -/
theorem theorem_grad_h2Cost {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn) :
    DifferentiableOn ℝ
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ h2Cost (N := N) wts T q.1 q.2.1 q.2.2)
      {p | InStabilitySetOpen (N := N) plant T p} ∧
    ∀ {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ},
      InStabilitySetOpen (N := N) plant T (K, tauO, c) →
        HasDerivAt (fun x ↦ h2Cost (N := N) wts T K x c)
          (-(2 / tauO ^ 2) *
            ((lambdaMat N n)ᵀ * lyapunovP (N := N) wts T K tauO c *
              lyapunovL (N := N) plant T K tauO c).trace)
          tauO ∧
        HasDerivAt (fun x ↦ h2Cost (N := N) wts T K tauO x)
          (2 * (dNdMat N n c * (gainInter T K)ᵀ *
            gradientG (N := N) wts T K tauO c *
            lyapunovL (N := N) plant T K tauO c).trace)
          c ∧
        HasGradientAt (fun K' ↦ h2Cost (N := N) wts T K' tauO c)
          (h2GradK (N := N) wts T K tauO c) K := by
  refine ⟨differentiableOn_h2Cost hN wts T, fun {K tauO c} hp ↦ ?_⟩
  exact ⟨h2Cost_hasDerivAt_tauO hN wts T hp.1 hp.2,
    h2Cost_hasDerivAt_c wts T hp.2,
    h2Cost_hasGradientAt_K wts T hp.2⟩

/-- Specialization of `h2Cost`, `lyapunovL`, and the `\mathcal{H}_2` gradient formulas when the
disturbance input matrix coincides with the control input matrix (`r = m` and `B_w = B`). -/
theorem theorem_grad_h2Cost_of_Bw_eq_B {N n m ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m m} (hBw : plant.Bw = plant.B)
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hp : InStabilitySetOpen (N := N) plant T (K, tauO, c)) :
    let P := lyapunovP (N := N) wts T K tauO c
    let L := lyapunovL (N := N) plant T K tauO c
    let G := gradientG (N := N) wts T K tauO c
    h2Cost (N := N) wts T K tauO c =
      ((scriptB N plant.B)ᵀ * P * scriptB N plant.B).trace ∧
    (closedLoopMat (N := N) plant T K tauO c * L +
      L * (closedLoopMat (N := N) plant T K tauO c)ᵀ =
      -(scriptB N plant.B * (scriptB N plant.B)ᵀ)) ∧
    HasDerivAt (fun x ↦ h2Cost (N := N) wts T K x c)
      (-(2 / tauO ^ 2) * ((lambdaMat N n)ᵀ * P * L).trace) tauO ∧
    HasDerivAt (fun x ↦ h2Cost (N := N) wts T K tauO x)
      (2 * (dNdMat N n c * (gainInter T K)ᵀ * G * L).trace) c ∧
    HasGradientAt (fun K' ↦ h2Cost (N := N) wts T K' tauO c)
      (h2GradK (N := N) wts T K tauO c) K := by
  have hB : scriptBw N plant.Bw = scriptB N plant.B := by
    rw [hBw]
    rfl
  have hLspec := (lyapunovL_spec plant T hp.2).1
  rw [hB] at hLspec
  refine ⟨?_, hLspec, h2Cost_hasDerivAt_tauO hN wts T hp.1 hp.2,
    h2Cost_hasDerivAt_c wts T hp.2, h2Cost_hasGradientAt_K wts T hp.2⟩
  change ((scriptBw N plant.Bw)ᵀ * lyapunovP (N := N) wts T K tauO c *
    scriptBw N plant.Bw).trace = _
  rw [hB]

end FrobeniusGradient

end Papers.arxiv_2102_02403
