module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, Mohammaed Sahadat-Hossain, "Frequency Limited $\mathcal{H}_2$ Optimal
   Model Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Papers.arxiv_2101_04566.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Infinite-Horizon Generalized Gramians, $\mathcal{H}_2$-Norm Duality, and Error Block Splitting

This module formalizes the infinite-horizon generalized controllability and observability Gramians,
generalized continuous-time algebraic Lyapunov existence and uniqueness, algebraic and
frequency-domain $\mathcal{H}_2$-norm trace duality, and the six-equation block Lyapunov
decomposition and trace expansions of the error system for Xin Du, M. Monir Uddin, A. Mostakim
Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain, *Frequency Limited $\mathcal{H}_2$ Optimal
Model Reduction of Large-Scale Sparse Dynamical Systems* (`arXiv:2101.04566v1`):

1. **Generalized time-domain Hurwitz Gramians and Lyapunov equations**: `genCtrlGramian`,
   `genObsGramian`, `isHurwitzStable_inv_transpose_mul_transpose`, `genCtrlGramian_lyap`,
   `existsUnique_genCtrlLyap`, `genObsGramian_lyap`, and `existsUnique_genObsLyap`.
2. **Algebraic Lyapunov trace duality**: `trace_ctrl_eq_trace_obs_of_lyap`.
3. **Frequency-domain infinite-horizon Gramians and $\mathcal{H}_2$-norm**:
   `infiniteFreqCtrlGramian`, `infiniteFreqObsGramian`, `h2NormSq`, `h2Norm`, Bochner integrability
   under `Matrix.IsHurwitzPencil`, and `h2NormSq_sub_transfer_eq_trace`.
4. **Error-system Lyapunov block splitting and trace expansions**:
   `errorRealization_ctrlLyap_iff`, `errorRealization_obsLyap_iff`, `trace_errorRealization_ctrl`,
   and `trace_errorRealization_obs`.

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 2, lines 104--120, \eqref{eq:stablyapunov}: `genCtrlGramian`, `genObsGramian`,
  `genCtrlGramian_lyap`, `existsUnique_genCtrlLyap`, `genObsGramian_lyap`,
  `existsUnique_genObsLyap`, `infiniteFreqCtrlGramian`, `infiniteFreqObsGramian`.
* Section 2, \eqref{eq:gensys:error}--\eqref{eq:gensys:rsleq}: `h2NormSq`, `h2Norm`,
  `trace_ctrl_eq_trace_obs_of_lyap`, `h2NormSq_sub_transfer_eq_trace`,
  `h2Norm_sub_transfer_eq_sqrt_trace`.
* Section 2, \eqref{eq:gensys:splitedlyap1}--\eqref{eq:gensys:eerrex}:
  `errorRealization_ctrlLyap_iff`, `errorRealization_obsLyap_iff`, `trace_errorRealization_ctrl`,
  `trace_errorRealization_obs`.

## Formalization Notes

* In `main1.tex` lines 106--110, `infiniteFreqCtrlGramian` and `infiniteFreqObsGramian` include the
  exact adjoint resolvent factor $((\imath \omega E - A)^{-1})^\mathrm{H}$.
* In \eqref{eq:gensys:eerrex} (line 186), expanding $\mathrm{tr}(C_\Xi P_\Xi C_\Xi^\mathsf{T})$ with
  $C_\Xi = [C, -\hat C]$ gives $-2\,\mathrm{tr}(C M \hat C^\mathsf{T})$
  (`trace_errorRealization_ctrl`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Matrix MeasureTheory
open scoped Matrix

/-! ### 1. Generalized Time-Domain Hurwitz Gramians and Lyapunov Equations -/

section TimeDomainGramians

variable {n p m : Type*} [Fintype n] [DecidableEq n]

/-- Generalized infinite-horizon continuous-time controllability Gramian of a real descriptor
realization `sys`, defined via `Matrix.infiniteControllabilityGramian` on
$(E^{-1} A, E^{-1} B)$. -/
noncomputable def genCtrlGramian [Fintype p] (sys : DescriptorRealization n p m ℝ) :
    Matrix n n ℝ :=
  Matrix.infiniteControllabilityGramian (sys.E⁻¹ * sys.A) (sys.E⁻¹ * sys.B)

/-- Definitional expansion of `genCtrlGramian`. -/
theorem genCtrlGramian_def [Fintype p] (sys : DescriptorRealization n p m ℝ) :
    genCtrlGramian sys =
      Matrix.infiniteControllabilityGramian (sys.E⁻¹ * sys.A) (sys.E⁻¹ * sys.B) :=
  rfl

/-- Generalized infinite-horizon continuous-time observability Gramian of a real descriptor
realization `sys`, defined via `Matrix.infiniteControllabilityGramian` on
$((E^{-1})^\mathsf{T} A^\mathsf{T}, (E^{-1})^\mathsf{T} C^\mathsf{T})$. -/
noncomputable def genObsGramian [Fintype m] (sys : DescriptorRealization n p m ℝ) :
    Matrix n n ℝ :=
  Matrix.infiniteControllabilityGramian ((sys.E⁻¹)ᵀ * sys.Aᵀ) ((sys.E⁻¹)ᵀ * sys.Cᵀ)

/-- Definitional expansion of `genObsGramian`. -/
theorem genObsGramian_def [Fintype m] (sys : DescriptorRealization n p m ℝ) :
    genObsGramian sys =
      Matrix.infiniteControllabilityGramian ((sys.E⁻¹)ᵀ * sys.Aᵀ) ((sys.E⁻¹)ᵀ * sys.Cᵀ) :=
  rfl

private lemma genCtrlLyap_iff_stdLyap [Fintype p] (sys : DescriptorRealization n p m ℝ)
    (hE : IsUnit sys.E) (P : Matrix n n ℝ) :
    sys.A * P * sys.Eᵀ + sys.E * P * sys.Aᵀ + sys.B * sys.Bᵀ = 0 ↔
      (sys.E⁻¹ * sys.A) * P + P * (sys.E⁻¹ * sys.A)ᵀ =
        -((sys.E⁻¹ * sys.B) * (sys.E⁻¹ * sys.B)ᵀ) := by
  have hEdet : IsUnit sys.E.det := (isUnit_iff_isUnit_det sys.E).mp hE
  have hEEinv : sys.E * sys.E⁻¹ = 1 := Matrix.mul_nonsing_inv sys.E hEdet
  have hEinvE : sys.E⁻¹ * sys.E = 1 := Matrix.nonsing_inv_mul sys.E hEdet
  have hEEinvT : (sys.E⁻¹)ᵀ * sys.Eᵀ = 1 := by rw [← transpose_mul, hEEinv, transpose_one]
  have hEinvET : sys.Eᵀ * (sys.E⁻¹)ᵀ = 1 := by rw [← transpose_mul, hEinvE, transpose_one]
  constructor
  · intro h
    have hmul : sys.E⁻¹ * (sys.A * P * sys.Eᵀ + sys.E * P * sys.Aᵀ + sys.B * sys.Bᵀ) *
        (sys.E⁻¹)ᵀ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
    have hexp : sys.E⁻¹ * (sys.A * P * sys.Eᵀ + sys.E * P * sys.Aᵀ + sys.B * sys.Bᵀ) *
        (sys.E⁻¹)ᵀ = (sys.E⁻¹ * sys.A) * P + P * (sys.E⁻¹ * sys.A)ᵀ +
          (sys.E⁻¹ * sys.B) * (sys.E⁻¹ * sys.B)ᵀ := by
      simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]
      rw [hEinvET, Matrix.mul_one, ← Matrix.mul_assoc sys.E⁻¹ sys.E, hEinvE, Matrix.one_mul]
    exact eq_neg_of_add_eq_zero_left (hexp ▸ hmul)
  · intro h
    have hmul : sys.E * ((sys.E⁻¹ * sys.A) * P + P * (sys.E⁻¹ * sys.A)ᵀ +
        (sys.E⁻¹ * sys.B) * (sys.E⁻¹ * sys.B)ᵀ) * sys.Eᵀ = 0 := by
      rw [add_eq_zero_iff_eq_neg.mpr h, Matrix.mul_zero, Matrix.zero_mul]
    have t1 : sys.E * (sys.E⁻¹ * sys.A * P) * sys.Eᵀ = sys.A * P * sys.Eᵀ := by
      calc sys.E * (sys.E⁻¹ * sys.A * P) * sys.Eᵀ
          = (sys.E * sys.E⁻¹) * sys.A * P * sys.Eᵀ := by simp only [Matrix.mul_assoc]
        _ = sys.A * P * sys.Eᵀ := by rw [hEEinv, Matrix.one_mul]
    have t2 : sys.E * (P * (sys.Aᵀ * (sys.E⁻¹)ᵀ)) * sys.Eᵀ = sys.E * P * sys.Aᵀ := by
      simp only [Matrix.mul_assoc, hEEinvT, Matrix.mul_one]
    have t3 : sys.E * (sys.E⁻¹ * sys.B * (sys.Bᵀ * (sys.E⁻¹)ᵀ)) * sys.Eᵀ = sys.B * sys.Bᵀ := by
      calc sys.E * (sys.E⁻¹ * sys.B * (sys.Bᵀ * (sys.E⁻¹)ᵀ)) * sys.Eᵀ
          = (sys.E * sys.E⁻¹) * sys.B * sys.Bᵀ * ((sys.E⁻¹)ᵀ * sys.Eᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = sys.B * sys.Bᵀ := by rw [hEEinv, Matrix.one_mul, hEEinvT, Matrix.mul_one]
    simpa only [Matrix.mul_add, Matrix.add_mul, transpose_mul, t1, t2, t3] using hmul

/-- When `sys.E` is nonsingular and `sys.E⁻¹ * sys.A` is Hurwitz stable, `genCtrlGramian sys`
solves $A P E^\mathsf{T} + E P A^\mathsf{T} + B B^\mathsf{T} = 0$. -/
theorem genCtrlGramian_lyap [Fintype p] (sys : DescriptorRealization n p m ℝ)
    (hE : IsUnit sys.E) (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable) :
    sys.A * genCtrlGramian sys * sys.Eᵀ + sys.E * genCtrlGramian sys * sys.Aᵀ +
      sys.B * sys.Bᵀ = 0 := by
  rw [genCtrlLyap_iff_stdLyap sys hE, genCtrlGramian_def]
  exact hH.mul_infiniteControllabilityGramian_add_mul_transpose (sys.E⁻¹ * sys.B)

/-- Any matrix `P` solving $A P E^\mathsf{T} + E P A^\mathsf{T} + B B^\mathsf{T} = 0$ equals
`genCtrlGramian sys` when `sys.E` is invertible and `sys.E⁻¹ * sys.A` is Hurwitz stable. -/
theorem eq_genCtrlGramian_of_lyap [Fintype p] {sys : DescriptorRealization n p m ℝ}
    {P : Matrix n n ℝ} (hE : IsUnit sys.E) (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable)
    (hP : sys.A * P * sys.Eᵀ + sys.E * P * sys.Aᵀ + sys.B * sys.Bᵀ = 0) :
    P = genCtrlGramian sys :=
  hH.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
    ((genCtrlLyap_iff_stdLyap sys hE P).mp hP)

/-- Unique solvability of $A P E^\mathsf{T} + E P A^\mathsf{T} + B B^\mathsf{T} = 0$ when `sys.E`
is invertible and `sys.E⁻¹ * sys.A` is Hurwitz stable. -/
theorem existsUnique_genCtrlLyap [Fintype p] (sys : DescriptorRealization n p m ℝ)
    (hE : IsUnit sys.E) (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable) :
    ∃! P : Matrix n n ℝ,
      sys.A * P * sys.Eᵀ + sys.E * P * sys.Aᵀ + sys.B * sys.Bᵀ = 0 :=
  ⟨genCtrlGramian sys, genCtrlGramian_lyap sys hE hH,
    fun _ hP ↦ eq_genCtrlGramian_of_lyap hE hH hP⟩

/-- Hurwitz stability transfers from $E^{-1} A$ to $(E^{-1})^\mathsf{T} A^\mathsf{T}$ whenever $E$
is nonsingular. -/
theorem isHurwitzStable_inv_transpose_mul_transpose {E A : Matrix n n ℝ}
    (hE : IsUnit E) (hH : (E⁻¹ * A).IsHurwitzStable) :
    ((E⁻¹)ᵀ * Aᵀ).IsHurwitzStable := by
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).mp hE
  have hL : E * (E⁻¹ * A * E⁻¹) = A * E⁻¹ := by
    calc E * (E⁻¹ * A * E⁻¹) = (E * E⁻¹) * A * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * E⁻¹ := by rw [Matrix.mul_nonsing_inv E hEdet, Matrix.one_mul]
  have hR : (E⁻¹ * A * E⁻¹) * E = E⁻¹ * A := by
    rw [Matrix.mul_assoc (E⁻¹ * A) E⁻¹ E, Matrix.nonsing_inv_mul E hEdet, Matrix.mul_one]
  have hcp : (A * E⁻¹).charpoly = (E⁻¹ * A).charpoly := by
    calc (A * E⁻¹).charpoly = (E * (E⁻¹ * A * E⁻¹)).charpoly := by rw [hL]
      _ = ((E⁻¹ * A * E⁻¹) * E).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (E⁻¹ * A).charpoly := by rw [hR]
  have hAE : (A * E⁻¹).IsHurwitzStable :=
    Matrix.isHurwitzStable_iff.mpr fun z hz ↦ Matrix.isHurwitzStable_iff.mp hH z (hcp ▸ hz)
  exact (transpose_mul A E⁻¹) ▸ hAE.transpose

private lemma genObsGramian_eq_dual_genCtrlGramian [Fintype m]
    (sys : DescriptorRealization n p m ℝ) :
    genObsGramian sys = genCtrlGramian ⟨sys.Eᵀ, sys.Aᵀ, sys.Cᵀ, sys.Bᵀ, sys.Dᵀ⟩ := by
  simp only [genObsGramian_def, genCtrlGramian_def, transpose_nonsing_inv]

/-- When `sys.E` is nonsingular and `sys.E⁻¹ * sys.A` is Hurwitz stable, `genObsGramian sys`
solves $A^\mathsf{T} Q E + E^\mathsf{T} Q A + C^\mathsf{T} C = 0$. -/
theorem genObsGramian_lyap [Fintype m] (sys : DescriptorRealization n p m ℝ)
    (hE : IsUnit sys.E) (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable) :
    sys.Aᵀ * genObsGramian sys * sys.E + sys.Eᵀ * genObsGramian sys * sys.A +
      sys.Cᵀ * sys.C = 0 := by
  let dual : DescriptorRealization n m p ℝ := ⟨sys.Eᵀ, sys.Aᵀ, sys.Cᵀ, sys.Bᵀ, sys.Dᵀ⟩
  have hET : IsUnit dual.E :=
    (isUnit_iff_isUnit_det _).mpr (by simpa [dual, det_transpose] using
      (isUnit_iff_isUnit_det sys.E).mp hE)
  have hHdual : (dual.E⁻¹ * dual.A).IsHurwitzStable := by
    simpa [dual, transpose_nonsing_inv] using isHurwitzStable_inv_transpose_mul_transpose hE hH
  simpa [dual, genObsGramian_eq_dual_genCtrlGramian] using genCtrlGramian_lyap dual hET hHdual

/-- Any matrix `Q` solving $A^\mathsf{T} Q E + E^\mathsf{T} Q A + C^\mathsf{T} C = 0$ equals
`genObsGramian sys` when `sys.E` is invertible and `sys.E⁻¹ * sys.A` is Hurwitz stable. -/
theorem eq_genObsGramian_of_lyap [Fintype m] {sys : DescriptorRealization n p m ℝ}
    {Q : Matrix n n ℝ} (hE : IsUnit sys.E) (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable)
    (hQ : sys.Aᵀ * Q * sys.E + sys.Eᵀ * Q * sys.A + sys.Cᵀ * sys.C = 0) :
    Q = genObsGramian sys := by
  let dual : DescriptorRealization n m p ℝ := ⟨sys.Eᵀ, sys.Aᵀ, sys.Cᵀ, sys.Bᵀ, sys.Dᵀ⟩
  have hET : IsUnit dual.E :=
    (isUnit_iff_isUnit_det _).mpr (by simpa [dual, det_transpose] using
      (isUnit_iff_isUnit_det sys.E).mp hE)
  have hHdual : (dual.E⁻¹ * dual.A).IsHurwitzStable := by
    simpa [dual, transpose_nonsing_inv] using isHurwitzStable_inv_transpose_mul_transpose hE hH
  rw [genObsGramian_eq_dual_genCtrlGramian]
  exact eq_genCtrlGramian_of_lyap hET hHdual (by simpa [dual] using hQ)

/-- Unique solvability of $A^\mathsf{T} Q E + E^\mathsf{T} Q A + C^\mathsf{T} C = 0$ when `sys.E`
is invertible and `sys.E⁻¹ * sys.A` is Hurwitz stable. -/
theorem existsUnique_genObsLyap [Fintype m] (sys : DescriptorRealization n p m ℝ)
    (hE : IsUnit sys.E) (hH : (sys.E⁻¹ * sys.A).IsHurwitzStable) :
    ∃! Q : Matrix n n ℝ,
      sys.Aᵀ * Q * sys.E + sys.Eᵀ * Q * sys.A + sys.Cᵀ * sys.C = 0 :=
  ⟨genObsGramian sys, genObsGramian_lyap sys hE hH,
    fun _ hQ ↦ eq_genObsGramian_of_lyap hE hH hQ⟩

end TimeDomainGramians

/-! ### 2. Algebraic Lyapunov Trace Duality -/

/-- Over any commutative ring `R`, any solutions `P` and `Q` of
$A P E^\mathsf{T} + E P A^\mathsf{T} + B B^\mathsf{T} = 0$ and
$A^\mathsf{T} Q E + E^\mathsf{T} Q A + C^\mathsf{T} C = 0$ satisfy
$\mathrm{tr}(C P C^\mathsf{T}) = \mathrm{tr}(B^\mathsf{T} Q B)$. -/
theorem trace_ctrl_eq_trace_obs_of_lyap {N p m R : Type*} [Fintype N] [Fintype p] [Fintype m]
    [CommRing R] {E A : Matrix N N R} {B : Matrix N p R} {C : Matrix m N R}
    {P Q : Matrix N N R}
    (hP : A * P * Eᵀ + E * P * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * Q * E + Eᵀ * Q * A + Cᵀ * C = 0) :
    (C * P * Cᵀ).trace = (Bᵀ * Q * B).trace := by
  have hCC : Cᵀ * C = -(Aᵀ * Q * E + Eᵀ * Q * A) := eq_neg_of_add_eq_zero_right hQ
  have hAPE : A * P * Eᵀ + E * P * Aᵀ = -(B * Bᵀ) := eq_neg_of_add_eq_zero_left hP
  have ht1 : (Aᵀ * Q * E * P).trace = (Q * (E * P * Aᵀ)).trace := by
    calc (Aᵀ * Q * E * P).trace
        = (Aᵀ * (Q * E * P)).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * E * P * Aᵀ).trace := Matrix.trace_mul_comm Aᵀ (Q * E * P)
      _ = (Q * (E * P * Aᵀ)).trace := by simp only [Matrix.mul_assoc]
  have ht2 : (Eᵀ * Q * A * P).trace = (Q * (A * P * Eᵀ)).trace := by
    calc (Eᵀ * Q * A * P).trace
        = (Eᵀ * (Q * A * P)).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * A * P * Eᵀ).trace := Matrix.trace_mul_comm Eᵀ (Q * A * P)
      _ = (Q * (A * P * Eᵀ)).trace := by simp only [Matrix.mul_assoc]
  calc (C * P * Cᵀ).trace
      = ((Cᵀ * C) * P).trace := by rw [Matrix.trace_mul_comm (C * P) Cᵀ, Matrix.mul_assoc]
    _ = -((Aᵀ * Q * E * P).trace + (Eᵀ * Q * A * P).trace) := by
          rw [hCC, Matrix.neg_mul, Matrix.add_mul, trace_neg, trace_add]
    _ = -(Q * (A * P * Eᵀ + E * P * Aᵀ)).trace := by
          rw [ht1, ht2, Matrix.mul_add, trace_add, add_comm]
    _ = (Q * (B * Bᵀ)).trace := by rw [hAPE, Matrix.mul_neg, trace_neg, neg_neg]
    _ = (Bᵀ * Q * B).trace := by
          rw [← Matrix.trace_mul_comm (B * Bᵀ) Q, Matrix.mul_assoc,
            Matrix.trace_mul_comm B (Bᵀ * Q)]

/-! ### 3. Frequency-Domain Infinite-Horizon Gramians and $\mathcal{H}_2$-Norm -/

section FrequencyDomainGramiansAndH2

open scoped Matrix.Norms.L2Operator

/-- Frequency-domain infinite-horizon controllability Gramian
$P = \frac{1}{2\pi} \int_{-\infty}^{\infty} (\imath \omega E - A)^{-1} B B^\mathrm{H}
((\imath \omega E - A)^{-1})^\mathrm{H} \, d\omega$. -/
noncomputable def infiniteFreqCtrlGramian {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (E A : Matrix n n ℂ) (B : Matrix n p ℂ) : Matrix n n ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) •
    ∫ ω : ℝ,
      ((Complex.I * (ω : ℂ)) • E - A)⁻¹ * (B * Bᴴ) * (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ

/-- Definitional expansion of `infiniteFreqCtrlGramian`. -/
theorem infiniteFreqCtrlGramian_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (E A : Matrix n n ℂ) (B : Matrix n p ℂ) :
    infiniteFreqCtrlGramian E A B =
      ((2 * Real.pi : ℂ)⁻¹) •
        ∫ ω : ℝ,
          ((Complex.I * (ω : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
            (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ :=
  rfl

/-- Frequency-domain infinite-horizon observability Gramian
$Q = \frac{1}{2\pi} \int_{-\infty}^{\infty} ((\imath \omega E - A)^{-1})^\mathrm{H} C^\mathrm{H} C
(\imath \omega E - A)^{-1} \, d\omega$. -/
noncomputable def infiniteFreqObsGramian {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (E A : Matrix n n ℂ) (C : Matrix m n ℂ) : Matrix n n ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) •
    ∫ ω : ℝ,
      (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) * ((Complex.I * (ω : ℂ)) • E - A)⁻¹

/-- Definitional expansion of `infiniteFreqObsGramian`. -/
theorem infiniteFreqObsGramian_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (E A : Matrix n n ℂ) (C : Matrix m n ℂ) :
    infiniteFreqObsGramian E A C =
      ((2 * Real.pi : ℂ)⁻¹) •
        ∫ ω : ℝ,
          (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) *
            ((Complex.I * (ω : ℂ)) • E - A)⁻¹ :=
  rfl

/-- Squared $\mathcal{H}_2$-norm of $H : \mathbb{C} \to M_{m \times p}(\mathbb{C})$ along the
imaginary axis. -/
noncomputable def h2NormSq {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ ω : ℝ, ((H (Complex.I * (ω : ℂ)) * (H (Complex.I * (ω : ℂ)))ᴴ).trace).re

/-- Definitional expansion of `h2NormSq`. -/
theorem h2NormSq_def {m p : Type*} [Fintype m] [Fintype p] (H : ℂ → Matrix m p ℂ) :
    h2NormSq H =
      (2 * Real.pi)⁻¹ *
        ∫ ω : ℝ, ((H (Complex.I * (ω : ℂ)) * (H (Complex.I * (ω : ℂ)))ᴴ).trace).re :=
  rfl

/-- Continuous-time $\mathcal{H}_2$-norm
$\|H\|_{\mathcal{H}_2} = \sqrt{\|H\|_{\mathcal{H}_2}^2}$. -/
noncomputable def h2Norm {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) : ℝ :=
  Real.sqrt (h2NormSq H)

/-- Definitional expansion of `h2Norm`. -/
theorem h2Norm_def {m p : Type*} [Fintype m] [Fintype p] (H : ℂ → Matrix m p ℂ) :
    h2Norm H = Real.sqrt (h2NormSq H) :=
  rfl

private lemma trace_mul_conjTranspose_re_nonneg {m p : Type*} [Fintype m] [Fintype p]
    (M : Matrix m p ℂ) : 0 ≤ ((M * Mᴴ).trace).re := by
  change 0 ≤ (∑ i : m, (M * Mᴴ) i i).re
  have hsum : (∑ i : m, (M * Mᴴ) i i).re = ∑ i : m, ∑ j : p, Complex.normSq (M i j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Nonnegativity of `h2NormSq H`. -/
theorem h2NormSq_nonneg {m p : Type*} [Fintype m] [Fintype p] (H : ℂ → Matrix m p ℂ) :
    0 ≤ h2NormSq H :=
  mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (MeasureTheory.integral_nonneg fun _ ↦ trace_mul_conjTranspose_re_nonneg _)

/-- Squaring `h2Norm H` recovers `h2NormSq H`. -/
@[simp]
theorem sq_h2Norm {m p : Type*} [Fintype m] [Fintype p] (H : ℂ → Matrix m p ℂ) :
    h2Norm H ^ 2 = h2NormSq H :=
  Real.sq_sqrt (h2NormSq_nonneg H)

private lemma exists_l2_opNorm_resolvent_le {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) :
    ∃ C > 0, ∀ ω : ℝ, ‖((Complex.I * (ω : ℂ)) • E - A)⁻¹‖ ≤ C / (1 + |ω|) := by
  have hentry : ∃ C₀ > 0, ∀ (ω : ℝ) (i j : n),
      ‖((Complex.I * (ω : ℂ)) • E - A)⁻¹ i j‖ ≤ C₀ / (1 + |ω|) := by
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨C₀, hC₀, hbound⟩ := h.exists_norm_inv_le
    refine ⟨C₀, hC₀, fun ω i j ↦ ?_⟩
    have hsnorm : ‖Complex.I * (ω : ℂ)‖ = |ω| := by simp
    open scoped Matrix.Norms.Frobenius in
    exact (Matrix.norm_apply_le_frobenius_norm _ i j).trans
      (hsnorm ▸ hbound (Complex.I * (ω : ℂ)) (by simp))
  obtain ⟨C₀, hC₀, hentry⟩ := hentry
  let S : ℝ := 1 + ∑ i : n, ∑ j : n, ‖Matrix.single i j (1 : ℂ)‖
  have hS : 0 < S := by
    have hnn : 0 ≤ ∑ i : n, ∑ j : n, ‖Matrix.single i j (1 : ℂ)‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨C₀ * S, mul_pos hC₀ hS, fun ω ↦ ?_⟩
  let R : Matrix n n ℂ := ((Complex.I * (ω : ℂ)) • E - A)⁻¹
  have hR_eq : R = ∑ i : n, ∑ j : n, R i j • Matrix.single i j (1 : ℂ) := by
    ext r c; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hB0 : 0 ≤ C₀ / (1 + |ω|) := div_nonneg hC₀.le (by positivity)
  calc ‖R‖
      = ‖∑ i : n, ∑ j : n, R i j • Matrix.single i j (1 : ℂ)‖ := congrArg norm hR_eq
    _ ≤ ∑ i : n, ∑ j : n, ‖R i j‖ * ‖Matrix.single i j (1 : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (norm_sum_le _ _).trans (by simp_rw [norm_smul]; exact le_rfl))
    _ ≤ ∑ i : n, ∑ j : n, (C₀ / (1 + |ω|)) * ‖Matrix.single i j (1 : ℂ)‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hentry ω i j) (norm_nonneg _)
    _ = (C₀ / (1 + |ω|)) * (∑ i : n, ∑ j : n, ‖Matrix.single i j (1 : ℂ)‖) := by
          simp_rw [← Finset.mul_sum]
    _ ≤ (C₀ / (1 + |ω|)) * S := mul_le_mul_of_nonneg_left (by dsimp [S]; linarith) hB0
    _ = (C₀ * S) / (1 + |ω|) := div_mul_eq_mul_div C₀ (1 + |ω|) S

private lemma continuous_resolvent_imag {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) :
    Continuous fun ω : ℝ ↦ ((Complex.I * (ω : ℂ)) • E - A)⁻¹ := by
  rw [continuous_iff_continuousAt]
  intro ω
  have hdet_ne : ((Complex.I * (ω : ℂ)) • E - A).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (h.2 (Complex.I * (ω : ℂ)) (by simp)))
  have hlin : Continuous fun t : ℝ ↦ (Complex.I * (t : ℂ)) • E - A :=
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub continuous_const
  have hinv_at : ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹) ((Complex.I * (ω : ℂ)) • E - A) :=
    continuousAt_matrix_inv ((Complex.I * (ω : ℂ)) • E - A)
      (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne)
  exact ContinuousAt.comp (g := fun M : Matrix n n ℂ ↦ M⁻¹)
    (f := fun t : ℝ ↦ (Complex.I * (t : ℂ)) • E - A) hinv_at hlin.continuousAt

private lemma continuous_conjTranspose_matrix {r c : Type*} :
    Continuous fun M : Matrix r c ℂ ↦ Mᴴ :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private lemma integrable_quad_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    {F₁ F₂ : ℝ → Matrix n n ℂ} (M : Matrix n n ℂ) {C : ℝ}
    (hcont₁ : Continuous F₁) (hcont₂ : Continuous F₂)
    (hb₁ : ∀ ω : ℝ, ‖F₁ ω‖ ≤ C / (1 + |ω|))
    (hb₂ : ∀ ω : ℝ, ‖F₂ ω‖ ≤ C / (1 + |ω|)) :
    Integrable fun ω : ℝ ↦ F₁ ω * M * F₂ ω := by
  refine (integrable_inv_one_add_sq.const_mul (‖M‖ * C ^ 2)).mono'
    ((hcont₁.mul continuous_const).mul hcont₂).aestronglyMeasurable ?_
  filter_upwards with ω
  have hdiv : (C / (1 + |ω|)) ^ 2 ≤ C ^ 2 * (1 + ω ^ 2)⁻¹ := by
    rw [div_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg C) (by positivity)
      (by nlinarith [sq_abs ω, abs_nonneg ω])
  calc ‖F₁ ω * M * F₂ ω‖
      ≤ (‖F₁ ω‖ * ‖M‖) * ‖F₂ ω‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖M‖ * (‖F₁ ω‖ * ‖F₂ ω‖) := by ring
    _ ≤ ‖M‖ * ((C / (1 + |ω|)) * (C / (1 + |ω|))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hb₁ ω) (hb₂ ω) (norm_nonneg _)
              ((norm_nonneg _).trans (hb₁ ω))) (norm_nonneg _)
    _ = ‖M‖ * (C / (1 + |ω|)) ^ 2 := by ring
    _ ≤ (‖M‖ * C ^ 2) * (1 + ω ^ 2)⁻¹ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)

/-- Bochner integrability on $\mathbb{R}$ of the `infiniteFreqCtrlGramian` integrand for any
Hurwitz pencil `(E, A)`. -/
theorem integrable_infiniteFreqCtrlGramian {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (B : Matrix n p ℂ) :
    Integrable (fun ω : ℝ ↦
      ((Complex.I * (ω : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
        (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ) := by
  obtain ⟨C, _, hR⟩ := exists_l2_opNorm_resolvent_le h
  have hcont := continuous_resolvent_imag h
  exact integrable_quad_resolvent (B * Bᴴ) hcont (continuous_conjTranspose_matrix.comp hcont) hR
    fun ω ↦ by rw [Matrix.l2_opNorm_conjTranspose]; exact hR ω

/-- Bochner integrability on $\mathbb{R}$ of the `infiniteFreqObsGramian` integrand for any
Hurwitz pencil `(E, A)`. -/
theorem integrable_infiniteFreqObsGramian {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) (C : Matrix m n ℂ) :
    Integrable (fun ω : ℝ ↦
      (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) *
        ((Complex.I * (ω : ℂ)) • E - A)⁻¹) := by
  obtain ⟨K, _, hR⟩ := exists_l2_opNorm_resolvent_le h
  have hcont := continuous_resolvent_imag h
  exact integrable_quad_resolvent (Cᴴ * C) (continuous_conjTranspose_matrix.comp hcont) hcont
    (fun ω ↦ by rw [Matrix.l2_opNorm_conjTranspose]; exact hR ω) hR

private lemma continuous_matrix_trace {m : Type*} [Fintype m] :
    Continuous fun M : Matrix m m ℂ ↦ M.trace := by
  classical
  change Continuous fun M : Matrix m m ℂ ↦ ∑ i ∈ Finset.univ, M i i
  refine Finset.univ.induction (by simpa using continuous_const) fun i s hi ih ↦ ?_
  have hdiag : Continuous fun M : Matrix m m ℂ ↦ M i i :=
    (continuous_apply i).comp (continuous_apply i)
  simpa only [Finset.sum_insert hi, Pi.add_def] using hdiag.add ih

private def traceConjCtrlCLM {n m : Type*} [Fintype n] [Fintype m]
    (C : Matrix m n ℂ) : Matrix n n ℂ →L[ℝ] ℂ where
  toFun X := (C * X * Cᴴ).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' _ X := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, trace_smul]
  cont := continuous_matrix_trace.comp
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)

private def traceConjObsCLM {n p : Type*} [Fintype n] [Fintype p]
    (B : Matrix n p ℂ) : Matrix n n ℂ →L[ℝ] ℂ where
  toFun Y := (Bᴴ * Y * B).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' _ Y := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, trace_smul]
  cont := continuous_matrix_trace.comp
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)

private lemma trace_resolvent_ctrl_eq_obs {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    (R : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix m n ℂ) :
    (C * (R * (B * Bᴴ) * Rᴴ) * Cᴴ).trace = (Bᴴ * (Rᴴ * (Cᴴ * C) * R) * B).trace ∧
      (C * R * B * (C * R * B)ᴴ).trace = (C * (R * (B * Bᴴ) * Rᴴ) * Cᴴ).trace := by
  have h1 : C * R * B * (C * R * B)ᴴ = C * (R * (B * Bᴴ) * Rᴴ) * Cᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h2 : (C * R * B * (C * R * B)ᴴ).trace = (Bᴴ * (Rᴴ * (Cᴴ * C) * R) * B).trace := by
    rw [Matrix.trace_mul_comm (C * R * B) (C * R * B)ᴴ]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨h1 ▸ h2, congrArg Matrix.trace h1⟩

/-- Bochner integrability on $\mathbb{R}$ of the `h2NormSq` integrand of `pencilTransfer E A B C`
whenever `IsHurwitzPencil E A`. -/
theorem integrable_pencilTransfer_h2NormSq {n p m : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A)
    (B : Matrix n p ℂ) (C : Matrix m n ℂ) :
    Integrable (fun ω : ℝ ↦
      ((pencilTransfer E A B C (Complex.I * (ω : ℂ)) *
        (pencilTransfer E A B C (Complex.I * (ω : ℂ)))ᴴ).trace).re) := by
  have hfP := integrable_infiniteFreqCtrlGramian h B
  refine ((Complex.reCLM.comp (traceConjCtrlCLM C)).integrable_comp hfP).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  change (((C * (((Complex.I * (ω : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
      (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ) * Cᴴ).trace).re) =
    ((pencilTransfer E A B C (Complex.I * (ω : ℂ)) *
      (pencilTransfer E A B C (Complex.I * (ω : ℂ)))ᴴ).trace).re
  rw [pencilTransfer_def,
    (trace_resolvent_ctrl_eq_obs (((Complex.I * (ω : ℂ)) • E - A)⁻¹) B C).2]

/-- Squared $\mathcal{H}_2$-norm and Gramian trace duality for `pencilTransfer E A B C` under
`IsHurwitzPencil E A`. -/
theorem h2NormSq_pencilTransfer_eq_trace {n p m : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A)
    (B : Matrix n p ℂ) (C : Matrix m n ℂ) :
    let P := infiniteFreqCtrlGramian E A B
    let Q := infiniteFreqObsGramian E A C
    h2NormSq (pencilTransfer E A B C) = ((C * P * Cᴴ).trace).re ∧
      (C * P * Cᴴ).trace = (Bᴴ * Q * B).trace := by
  intro P Q
  have hfP := integrable_infiniteFreqCtrlGramian h B
  have hfQ := integrable_infiniteFreqObsGramian h C
  have hpi : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hP_tr : (C * P * Cᴴ).trace =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ ω : ℝ,
        (C * (((Complex.I * (ω : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
          (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ) * Cᴴ).trace := by
    simp only [P, infiniteFreqCtrlGramian_def, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
    congr 1; exact ((traceConjCtrlCLM C).integral_comp_comm hfP).symm
  have hQ_tr : (Bᴴ * Q * B).trace =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ ω : ℝ,
        (Bᴴ * ((((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) *
          ((Complex.I * (ω : ℂ)) • E - A)⁻¹) * B).trace := by
    simp only [Q, infiniteFreqObsGramian_def, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
    congr 1; exact ((traceConjObsCLM B).integral_comp_comm hfQ).symm
  have h_eq_tr : (C * P * Cᴴ).trace = (Bᴴ * Q * B).trace := by
    rw [hP_tr, hQ_tr]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (trace_resolvent_ctrl_eq_obs (((Complex.I * (ω : ℂ)) • E - A)⁻¹) B C).1)
  refine ⟨?_, h_eq_tr⟩
  have hre : ((C * P * Cᴴ).trace).re =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ,
        ((C * (((Complex.I * (ω : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
          (((Complex.I * (ω : ℂ)) • E - A)⁻¹)ᴴ) * Cᴴ).trace).re := by
    rw [hP_tr, hpi, Complex.re_ofReal_mul]; congr 1
    exact (Complex.reCLM.integral_comp_comm ((traceConjCtrlCLM C).integrable_comp hfP)).symm
  rw [hre, h2NormSq_def]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [pencilTransfer_def,
    (trace_resolvent_ctrl_eq_obs (((Complex.I * (ω : ℂ)) • E - A)⁻¹) B C).2]

/-- Hurwitz stability of `sys` and `red` lifts to `sys.errorRealization red`. -/
theorem isHurwitzPencil_errorRealization {n r p m : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {sys : DescriptorRealization n p m ℂ} {red : DescriptorRealization r p m ℂ}
    (hsys : IsHurwitzPencil sys.E sys.A) (hred : IsHurwitzPencil red.E red.A) :
    IsHurwitzPencil (sys.errorRealization red).E (sys.errorRealization red).A := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [DescriptorRealization.errorRealization_E, isUnit_iff_isUnit_det,
      det_fromBlocks_zero₂₁, IsUnit.mul_iff]
    exact ⟨(isUnit_iff_isUnit_det _).mp hsys.1, (isUnit_iff_isUnit_det _).mp hred.1⟩
  · have hblk : s • (sys.errorRealization red).E - (sys.errorRealization red).A =
        fromBlocks (s • sys.E - sys.A) 0 0 (s • red.E - red.A) := by
      ext x y; cases x <;> cases y <;> simp [fromBlocks]
    rw [hblk, isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, IsUnit.mul_iff]
    exact ⟨(isUnit_iff_isUnit_det _).mp (hsys.2 s hs),
      (isUnit_iff_isUnit_det _).mp (hred.2 s hs)⟩

/-- For Hurwitz complex descriptor realizations `sys` and `red` with `sys.D = red.D`, the error
realization `ξ := sys.errorRealization red` is Hurwitz and the squared $\mathcal{H}_2$-error norm
equals both `((ξ.C * Pξ * ξ.Cᴴ).trace).re` and `((ξ.Bᴴ * Qξ * ξ.B).trace).re`. -/
theorem h2NormSq_sub_transfer_eq_trace {n r p m : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (sys : DescriptorRealization n p m ℂ) (red : DescriptorRealization r p m ℂ)
    (hsys : IsHurwitzPencil sys.E sys.A) (hred : IsHurwitzPencil red.E red.A)
    (hD : sys.D = red.D) :
    let ξ := sys.errorRealization red
    let Pξ := infiniteFreqCtrlGramian ξ.E ξ.A ξ.B
    let Qξ := infiniteFreqObsGramian ξ.E ξ.A ξ.C
    IsHurwitzPencil ξ.E ξ.A ∧
      h2NormSq (fun s ↦ sys.transfer s - red.transfer s) = ((ξ.C * Pξ * ξ.Cᴴ).trace).re ∧
      ((ξ.C * Pξ * ξ.Cᴴ).trace).re = ((ξ.Bᴴ * Qξ * ξ.B).trace).re := by
  intro ξ Pξ Qξ
  have hξ : IsHurwitzPencil ξ.E ξ.A := isHurwitzPencil_errorRealization hsys hred
  obtain ⟨hh2, htr⟩ := h2NormSq_pencilTransfer_eq_trace hξ ξ.B ξ.C
  have hdiff : h2NormSq (fun s ↦ sys.transfer s - red.transfer s) =
      h2NormSq (pencilTransfer ξ.E ξ.A ξ.B ξ.C) := by
    rw [h2NormSq_def, h2NormSq_def]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsre : 0 ≤ (Complex.I * (ω : ℂ)).re := by simp
    have herr := DescriptorRealization.transfer_errorRealization sys red
      (Complex.I * (ω : ℂ)) (hsys.2 _ hsre) (hred.2 _ hsre)
    have hξD : ξ.transfer (Complex.I * (ω : ℂ)) =
        pencilTransfer ξ.E ξ.A ξ.B ξ.C (Complex.I * (ω : ℂ)) := by
      rw [DescriptorRealization.transfer_def, DescriptorRealization.errorRealization_D,
        hD, sub_self, add_zero]
    change (((sys.transfer (Complex.I * (ω : ℂ)) - red.transfer (Complex.I * (ω : ℂ))) *
        (sys.transfer (Complex.I * (ω : ℂ)) - red.transfer (Complex.I * (ω : ℂ)))ᴴ).trace).re = _
    rw [← herr, hξD]
  exact ⟨hξ, hdiff.trans hh2, congrArg Complex.re htr⟩

/-- Unsquared $\mathcal{H}_2$-error norm characterization via `Pξ` and `Qξ` when `sys` and `red`
have Hurwitz pencils and matching feedthrough `sys.D = red.D`. -/
theorem h2Norm_sub_transfer_eq_sqrt_trace {n r p m : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (sys : DescriptorRealization n p m ℂ) (red : DescriptorRealization r p m ℂ)
    (hsys : IsHurwitzPencil sys.E sys.A) (hred : IsHurwitzPencil red.E red.A)
    (hD : sys.D = red.D) :
    let ξ := sys.errorRealization red
    let Pξ := infiniteFreqCtrlGramian ξ.E ξ.A ξ.B
    let Qξ := infiniteFreqObsGramian ξ.E ξ.A ξ.C
    h2Norm (fun s ↦ sys.transfer s - red.transfer s) =
        Real.sqrt ((ξ.C * Pξ * ξ.Cᴴ).trace).re ∧
      h2Norm (fun s ↦ sys.transfer s - red.transfer s) =
        Real.sqrt ((ξ.Bᴴ * Qξ * ξ.B).trace).re := by
  intro ξ Pξ Qξ
  obtain ⟨_, h1, h2⟩ := h2NormSq_sub_transfer_eq_trace sys red hsys hred hD
  rw [h2Norm_def, h1]
  exact ⟨rfl, congrArg Real.sqrt h2⟩

end FrequencyDomainGramiansAndH2

/-! ### 4. Error-System Lyapunov Block Decomposition and Trace Expansions -/

section BlockLyapunovSplitting

variable {n r p m R : Type*} [Fintype n] [Fintype r] [CommRing R]

/-- Controllability Lyapunov block decomposition for the error realization of `sys` and
`DescriptorRealization.std Ahat Bhat Chat Dhat`. -/
theorem errorRealization_ctrlLyap_iff [Fintype p] [DecidableEq r]
    (sys : DescriptorRealization n p m R) (Ahat : Matrix r r R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Dhat : Matrix m p R)
    (P : Matrix n n R) (M : Matrix n r R) (Phat : Matrix r r R) :
    let ξ := sys.errorRealization (DescriptorRealization.std Ahat Bhat Chat Dhat)
    let Pξ := fromBlocks P M Mᵀ Phat
    ξ.A * Pξ * ξ.Eᵀ + ξ.E * Pξ * ξ.Aᵀ + ξ.B * ξ.Bᵀ = 0 ↔
      (sys.A * P * sys.Eᵀ + sys.E * P * sys.Aᵀ + sys.B * sys.Bᵀ = 0) ∧
      (Ahat * Phat + Phat * Ahatᵀ + Bhat * Bhatᵀ = 0) ∧
      (sys.A * M + sys.E * M * Ahatᵀ + sys.B * Bhatᵀ = 0) := by
  intro ξ Pξ
  have hE' : ξ.Eᵀ = fromBlocks sys.Eᵀ 0 0 (1 : Matrix r r R) := by simp [ξ, fromBlocks_transpose]
  have hA' : ξ.Aᵀ = fromBlocks sys.Aᵀ 0 0 Ahatᵀ := by simp [ξ, fromBlocks_transpose]
  have hBB := DescriptorRealization.errorRealization_B_mul_transpose sys
    (DescriptorRealization.std Ahat Bhat Chat Dhat)
  have hlhs : ξ.A * Pξ * ξ.Eᵀ + ξ.E * Pξ * ξ.Aᵀ + ξ.B * ξ.Bᵀ =
      fromBlocks
        (sys.A * P * sys.Eᵀ + sys.E * P * sys.Aᵀ + sys.B * sys.Bᵀ)
        (sys.A * M + sys.E * M * Ahatᵀ + sys.B * Bhatᵀ)
        (Ahat * Mᵀ * sys.Eᵀ + Mᵀ * sys.Aᵀ + Bhat * sys.Bᵀ)
        (Ahat * Phat + Phat * Ahatᵀ + Bhat * Bhatᵀ) := by
    rw [hE', hA', hBB]
    simp only [ξ, Pξ, DescriptorRealization.errorRealization_A,
      DescriptorRealization.errorRealization_E, DescriptorRealization.std_A,
      DescriptorRealization.std_B, DescriptorRealization.std_E, fromBlocks_multiply,
      fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul]
  rw [hlhs, ← fromBlocks_zero, fromBlocks_inj]
  have hsym : Ahat * Mᵀ * sys.Eᵀ + Mᵀ * sys.Aᵀ + Bhat * sys.Bᵀ =
      (sys.A * M + sys.E * M * Ahatᵀ + sys.B * Bhatᵀ)ᵀ := by
    simp only [transpose_add, transpose_mul, transpose_transpose, Matrix.mul_assoc]; abel
  exact ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨h11, h22, h12⟩,
    fun ⟨h11, h22, h12⟩ ↦ ⟨h11, h12, by rw [hsym, h12, transpose_zero], h22⟩⟩

/-- Observability Lyapunov block decomposition for the error realization of `sys` and
`DescriptorRealization.std Ahat Bhat Chat Dhat`. -/
theorem errorRealization_obsLyap_iff [Fintype m] [DecidableEq r]
    (sys : DescriptorRealization n p m R) (Ahat : Matrix r r R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Dhat : Matrix m p R)
    (Q : Matrix n n R) (N : Matrix n r R) (Qhat : Matrix r r R) :
    let ξ := sys.errorRealization (DescriptorRealization.std Ahat Bhat Chat Dhat)
    let Qξ := fromBlocks Q N Nᵀ Qhat
    ξ.Aᵀ * Qξ * ξ.E + ξ.Eᵀ * Qξ * ξ.A + ξ.Cᵀ * ξ.C = 0 ↔
      (sys.Aᵀ * Q * sys.E + sys.Eᵀ * Q * sys.A + sys.Cᵀ * sys.C = 0) ∧
      (Ahatᵀ * Qhat + Qhat * Ahat + Chatᵀ * Chat = 0) ∧
      (sys.Aᵀ * N + sys.Eᵀ * N * Ahat - sys.Cᵀ * Chat = 0) := by
  intro ξ Qξ
  have hE' : ξ.Eᵀ = fromBlocks sys.Eᵀ 0 0 (1 : Matrix r r R) := by simp [ξ, fromBlocks_transpose]
  have hA' : ξ.Aᵀ = fromBlocks sys.Aᵀ 0 0 Ahatᵀ := by simp [ξ, fromBlocks_transpose]
  have hCC := DescriptorRealization.errorRealization_transpose_C_mul sys
    (DescriptorRealization.std Ahat Bhat Chat Dhat)
  have hlhs : ξ.Aᵀ * Qξ * ξ.E + ξ.Eᵀ * Qξ * ξ.A + ξ.Cᵀ * ξ.C =
      fromBlocks
        (sys.Aᵀ * Q * sys.E + sys.Eᵀ * Q * sys.A + sys.Cᵀ * sys.C)
        (sys.Aᵀ * N + sys.Eᵀ * N * Ahat - sys.Cᵀ * Chat)
        (Ahatᵀ * Nᵀ * sys.E + Nᵀ * sys.A - Chatᵀ * sys.C)
        (Ahatᵀ * Qhat + Qhat * Ahat + Chatᵀ * Chat) := by
    rw [hE', hA', hCC]
    simp only [ξ, Qξ, DescriptorRealization.errorRealization_A,
      DescriptorRealization.errorRealization_E, DescriptorRealization.std_A,
      DescriptorRealization.std_C, DescriptorRealization.std_E, fromBlocks_multiply,
      fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, sub_eq_add_neg]
  rw [hlhs, ← fromBlocks_zero, fromBlocks_inj]
  have hsym : Ahatᵀ * Nᵀ * sys.E + Nᵀ * sys.A - Chatᵀ * sys.C =
      (sys.Aᵀ * N + sys.Eᵀ * N * Ahat - sys.Cᵀ * Chat)ᵀ := by
    simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    abel
  exact ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨h11, h22, h12⟩,
    fun ⟨h11, h22, h12⟩ ↦ ⟨h11, h12, by rw [hsym, h12, transpose_zero], h22⟩⟩

/-- Controllability-Gramian block trace expansion
$\mathrm{tr}(C_\Xi P_\Xi C_\Xi^\mathsf{T}) = \mathrm{tr}(C P C^\mathsf{T})
+ \mathrm{tr}(\hat C \hat P \hat C^\mathsf{T}) - 2\,\mathrm{tr}(C M \hat C^\mathsf{T})$. -/
theorem trace_errorRealization_ctrl [Fintype m] [DecidableEq r]
    (sys : DescriptorRealization n p m R) (Ahat : Matrix r r R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Dhat : Matrix m p R)
    (P : Matrix n n R) (M : Matrix n r R) (Phat : Matrix r r R) :
    let ξ := sys.errorRealization (DescriptorRealization.std Ahat Bhat Chat Dhat)
    let Pξ := fromBlocks P M Mᵀ Phat
    (ξ.C * Pξ * ξ.Cᵀ).trace =
      (sys.C * P * sys.Cᵀ).trace + (Chat * Phat * Chatᵀ).trace -
        2 * (sys.C * M * Chatᵀ).trace := by
  intro ξ Pξ
  have hprod : ξ.C * Pξ * ξ.Cᵀ =
      sys.C * P * sys.Cᵀ + Chat * Phat * Chatᵀ - sys.C * M * Chatᵀ - Chat * Mᵀ * sys.Cᵀ := by
    ext i j
    have hstep : (ξ.C * Pξ) i =
        Sum.elim ((sys.C * P - Chat * Mᵀ) i) ((sys.C * M - Chat * Phat) i) := by
      ext x; cases x <;> simp [ξ, Pξ, Matrix.mul_apply, Fintype.sum_sum_type, sub_eq_add_neg,
        Finset.sum_neg_distrib]
    rw [Matrix.mul_apply, hstep, Fintype.sum_sum_type]
    have hCinl : ∀ x, ξ.C j (Sum.inl x) = sys.C j x := fun _ ↦ rfl
    have hCinr : ∀ x, ξ.C j (Sum.inr x) = -Chat j x := fun _ ↦ rfl
    simp only [Sum.elim_inl, Sum.elim_inr, transpose_apply, hCinl, hCinr, Matrix.sub_apply,
      Matrix.add_apply, sub_mul, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Matrix.mul_apply]
    ring
  have hcross : (Chat * Mᵀ * sys.Cᵀ).trace = (sys.C * M * Chatᵀ).trace := by
    rw [← trace_transpose]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hprod, trace_sub, trace_sub, trace_add, hcross]; ring

/-- Observability-Gramian block trace expansion
$\mathrm{tr}(B_\Xi^\mathsf{T} Q_\Xi B_\Xi) = \mathrm{tr}(B^\mathsf{T} Q B)
+ \mathrm{tr}(\hat B^\mathsf{T} \hat Q \hat B) + 2\,\mathrm{tr}(B^\mathsf{T} N \hat B)$. -/
theorem trace_errorRealization_obs [Fintype p] [DecidableEq r]
    (sys : DescriptorRealization n p m R) (Ahat : Matrix r r R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Dhat : Matrix m p R)
    (Q : Matrix n n R) (N : Matrix n r R) (Qhat : Matrix r r R) :
    let ξ := sys.errorRealization (DescriptorRealization.std Ahat Bhat Chat Dhat)
    let Qξ := fromBlocks Q N Nᵀ Qhat
    (ξ.Bᵀ * Qξ * ξ.B).trace =
      (sys.Bᵀ * Q * sys.B).trace + (Bhatᵀ * Qhat * Bhat).trace +
        2 * (sys.Bᵀ * N * Bhat).trace := by
  intro ξ Qξ
  have hprod : ξ.Bᵀ * Qξ * ξ.B =
      sys.Bᵀ * Q * sys.B + Bhatᵀ * Qhat * Bhat + sys.Bᵀ * N * Bhat + Bhatᵀ * Nᵀ * sys.B := by
    ext i j
    have hstep : (ξ.Bᵀ * Qξ) i =
        Sum.elim ((sys.Bᵀ * Q + Bhatᵀ * Nᵀ) i) ((sys.Bᵀ * N + Bhatᵀ * Qhat) i) := by
      ext x; cases x <;> simp [ξ, Qξ, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [Matrix.mul_apply, hstep, Fintype.sum_sum_type]
    have hBinl : ∀ x, ξ.B (Sum.inl x) j = sys.B x j := fun _ ↦ rfl
    have hBinr : ∀ x, ξ.B (Sum.inr x) j = Bhat x j := fun _ ↦ rfl
    simp only [Sum.elim_inl, Sum.elim_inr, hBinl, hBinr, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib, Matrix.mul_apply]
    ring
  have hcross : (Bhatᵀ * Nᵀ * sys.B).trace = (sys.Bᵀ * N * Bhat).trace := by
    rw [← trace_transpose]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hprod, trace_add, trace_add, trace_add, hcross]; ring

end BlockLyapunovSplitting

end Papers.arxiv_2101_04566
