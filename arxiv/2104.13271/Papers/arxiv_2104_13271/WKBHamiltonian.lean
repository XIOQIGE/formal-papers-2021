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

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# WKB Asymptotics and Switching-Diffusion Hamiltonian

Formalizes the coupled Fokker-Planck steady-state operator, the WKB-like ansatz, the
order-`1/ε` asymptotic expansion deriving the matrix pencil `M(x, p) = D(p) + A(x, p) + S(x)`,
and the spectral-abscissa Hamiltonian `H(x, p)` from Section II (`sec:formulation`) and
Appendix B.1 (`sec:hamiltonian_derivation`) of `arXiv:2104.13271v1`.

## Main declarations

* `partialCoordDeriv`, `coordGrad`: coordinate partial derivative and gradient on `Fin m → ℝ`.
* `fokkerPlanckSteadyOp`: steady-state coupled Fokker-Planck operator for a switching Langevin
  system with noise scale `ε`.
* `wkbAnsatz`: WKB-like steady-state ansatz `p_s(x) = r_s(x) exp(-W(x) / ε)`.
* `diffusionMatrix`, `advectionMatrix`, `pencilMatrix`, `switchingHamiltonian`: diffusion,
  advection, and switching matrix pencil `M(x, p)` and its dominant real eigenvalue `H(x, p)`.
* `wkbAnsatz_fokkerPlanck_expansion`, `tendsto_eps_mul_exp_fokkerPlanck_wkb`: exact WKB
  expansion and distinguished `ε → 0⁺` limit yielding `M(x, ∇W(x)) r(x) = 0`.
* `pencilMatrix_isMetzler`, `switchingHamiltonian_isDominantEigenvalue`,
  `det_pencilMatrix_eq_zero_of_switchingHamiltonian_eq_zero`: Metzler spectral properties of
  `M(x, p)` and the Hamilton-Jacobi condition `H(x, p) = 0`.

## Source correspondence

`main.tex` (`arXiv:2104.13271v1`):
* Section II.B (`\label{sec:hamilton_jacobi}`, Eqs. (6)-(11)): `fokkerPlanckSteadyOp`,
  `wkbAnsatz`, `diffusionMatrix`, `advectionMatrix`, `pencilMatrix`, `switchingHamiltonian`,
  `det_pencilMatrix_eq_zero_of_switchingHamiltonian_eq_zero`.
* Appendix B.1 (`\label{sec:hamiltonian_derivation}`, Eqs. (18)-(21)):
  `wkbAnsatz_fokkerPlanck_expansion`, `tendsto_eps_mul_exp_fokkerPlanck_wkb`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2104_13271

/-! ### 1. Coordinate Partial Derivatives and Coupled Fokker-Planck Operator -/

/-- Partial derivative of `f : (Fin m → ℝ) → ℝ` with respect to coordinate `i` at `x`. -/
noncomputable def partialCoordDeriv {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i)

/-- Definitional expansion of `partialCoordDeriv`. -/
theorem partialCoordDeriv_def {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ) :
    partialCoordDeriv i f = fun x ↦ deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) :=
  rfl

/-- Evaluation of `partialCoordDeriv`. -/
@[simp]
theorem partialCoordDeriv_apply {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    partialCoordDeriv i f x = deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) :=
  rfl

/-- Coordinate gradient vector `(∂f/∂x₁, …, ∂f/∂xₘ)` of `f : (Fin m → ℝ) → ℝ` at `x`. -/
noncomputable def coordGrad {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ partialCoordDeriv i f x

/-- Definitional expansion of `coordGrad`. -/
theorem coordGrad_def {m : ℕ} (f : (Fin m → ℝ) → ℝ) :
    coordGrad f = fun x i ↦ partialCoordDeriv i f x :=
  rfl

/-- Component evaluation of `coordGrad`. -/
@[simp]
theorem coordGrad_apply {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    coordGrad f x i = partialCoordDeriv i f x :=
  rfl

/-- Steady-state coupled Fokker-Planck operator for drift `v_i^s(x)`, position-dependent CTMC
transition rate matrix `S(x)`, and noise parameter `ε > 0` acting on joint densities `p_s(x)`. -/
noncomputable def fokkerPlanckSteadyOp {m : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (p : ι → (Fin m → ℝ) → ℝ) (s : ι) (x : Fin m → ℝ) : ℝ :=
  -(∑ i : Fin m, partialCoordDeriv i (fun y ↦ v i s y * p s y) x) +
    ε * (∑ i : Fin m, partialCoordDeriv i (partialCoordDeriv i (p s)) x) +
    ε⁻¹ * (S x *ᵥ fun k ↦ p k x) s

/-- Definitional expansion of `fokkerPlanckSteadyOp`. -/
theorem fokkerPlanckSteadyOp_def {m : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (p : ι → (Fin m → ℝ) → ℝ) (s : ι) (x : Fin m → ℝ) :
    fokkerPlanckSteadyOp v S ε p s x =
      -(∑ i : Fin m, partialCoordDeriv i (fun y ↦ v i s y * p s y) x) +
        ε * (∑ i : Fin m, partialCoordDeriv i (partialCoordDeriv i (p s)) x) +
        ε⁻¹ * (S x *ᵥ fun k ↦ p k x) s :=
  rfl

/-- WKB-like steady-state ansatz `p_s(x) = r_s(x) * exp(-W(x) / ε)` separating the pre-exponential
state-superposition amplitude `r_s(x)` from the quasipotential exponent `W(x)`. -/
noncomputable def wkbAnsatz {m : ℕ} {ι : Type*} (r : ι → (Fin m → ℝ) → ℝ)
    (W : (Fin m → ℝ) → ℝ) (ε : ℝ) (s : ι) (x : Fin m → ℝ) : ℝ :=
  r s x * Real.exp (-W x / ε)

/-- Definitional expansion of `wkbAnsatz`. -/
theorem wkbAnsatz_def {m : ℕ} {ι : Type*} (r : ι → (Fin m → ℝ) → ℝ)
    (W : (Fin m → ℝ) → ℝ) (ε : ℝ) :
    wkbAnsatz r W ε = fun s x ↦ r s x * Real.exp (-W x / ε) :=
  rfl

/-- Evaluation of `wkbAnsatz`. -/
@[simp]
theorem wkbAnsatz_apply {m : ℕ} {ι : Type*} (r : ι → (Fin m → ℝ) → ℝ)
    (W : (Fin m → ℝ) → ℝ) (ε : ℝ) (s : ι) (x : Fin m → ℝ) :
    wkbAnsatz r W ε s x = r s x * Real.exp (-W x / ε) :=
  rfl

/-! ### 2. Diffusion, Advection, Pencil Matrix, and Hamiltonian -/

section MatrixPencil

variable {m : ℕ} {ι : Type*} [DecidableEq ι]

/-- Diagonal diffusion matrix `D(p) = (∑ᵢ pᵢ²) I` arising from the Brownian noise Laplacian. -/
def diffusionMatrix (p : Fin m → ℝ) : Matrix ι ι ℝ :=
  (∑ i : Fin m, p i ^ 2) • (1 : Matrix ι ι ℝ)

/-- Definitional expansion of `diffusionMatrix`. -/
theorem diffusionMatrix_def (p : Fin m → ℝ) :
    (diffusionMatrix p : Matrix ι ι ℝ) = (∑ i : Fin m, p i ^ 2) • (1 : Matrix ι ι ℝ) :=
  rfl

/-- Entry evaluation of `diffusionMatrix`. -/
@[simp]
theorem diffusionMatrix_apply (p : Fin m → ℝ) (s k : ι) :
    (diffusionMatrix p : Matrix ι ι ℝ) s k = if s = k then ∑ i : Fin m, p i ^ 2 else 0 := by
  simp [diffusionMatrix, Matrix.one_apply]

/-- Diagonal advection matrix `A(x, p) = diag_s(∑ᵢ vᵢˢ(x) pᵢ)` arising from the state-dependent
drift terms. -/
def advectionMatrix (v : Fin m → ι → (Fin m → ℝ) → ℝ) (x p : Fin m → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun s ↦ ∑ i : Fin m, v i s x * p i)

/-- Definitional expansion of `advectionMatrix`. -/
theorem advectionMatrix_def (v : Fin m → ι → (Fin m → ℝ) → ℝ) (x p : Fin m → ℝ) :
    advectionMatrix v x p = Matrix.diagonal (fun s ↦ ∑ i : Fin m, v i s x * p i) :=
  rfl

/-- Entry evaluation of `advectionMatrix`. -/
@[simp]
theorem advectionMatrix_apply (v : Fin m → ι → (Fin m → ℝ) → ℝ) (x p : Fin m → ℝ) (s k : ι) :
    advectionMatrix v x p s k = if s = k then ∑ i : Fin m, v i s x * p i else 0 := by
  simp [advectionMatrix, Matrix.diagonal_apply]

/-- Combined WKB matrix pencil `M(x, p) = D(p) + A(x, p) + S(x)` coupling diffusion, drift
advection, and CTMC state switching. -/
def pencilMatrix (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    (x p : Fin m → ℝ) : Matrix ι ι ℝ :=
  diffusionMatrix p + advectionMatrix v x p + S x

/-- Definitional expansion of `pencilMatrix`. -/
theorem pencilMatrix_def (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    (x p : Fin m → ℝ) :
    pencilMatrix v S x p = diffusionMatrix p + advectionMatrix v x p + S x :=
  rfl

/-- Entry evaluation of `pencilMatrix`. -/
@[simp]
theorem pencilMatrix_apply (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    (x p : Fin m → ℝ) (s k : ι) :
    pencilMatrix v S x p s k =
      (if s = k then (∑ i : Fin m, p i ^ 2) + ∑ i : Fin m, v i s x * p i else 0) + S x s k := by
  simp only [pencilMatrix, Matrix.add_apply, diffusionMatrix_apply, advectionMatrix_apply]
  split_ifs <;> ring

/-- Switching-diffusion Hamiltonian `H(x, p)` defined as the largest real eigenvalue
(`Matrix.spectralBound`) of the Metzler matrix pencil `M(x, p)`. -/
noncomputable def switchingHamiltonian [Fintype ι] (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) (x p : Fin m → ℝ) : ℝ :=
  Matrix.spectralBound (pencilMatrix v S x p)

/-- Definitional expansion of `switchingHamiltonian`. -/
theorem switchingHamiltonian_def [Fintype ι] (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) (x p : Fin m → ℝ) :
    switchingHamiltonian v S x p = Matrix.spectralBound (pencilMatrix v S x p) :=
  rfl

end MatrixPencil

/-! ### 3. Exact WKB Asymptotic Expansion to Order `1/ε` -/

section WKBExpansion

private lemma hasDerivAt_exp_neg_div {w : ℝ → ℝ} {t w' : ℝ} (ε : ℝ) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun u ↦ Real.exp (-w u / ε))
      (Real.exp (-w t / ε) * (-(w' / ε))) t := by
  have h1 : HasDerivAt (fun u ↦ -w u / ε) (-(w' / ε)) t := by
    simpa [div_eq_mul_inv, neg_div] using (hw.neg.div_const ε)
  have hc := (Real.hasDerivAt_exp (-w t / ε)).comp t h1
  exact hc.congr_deriv (by ring)

private lemma hasDerivAt_wkb_slice {r w : ℝ → ℝ} {t r' w' : ℝ} (ε : ℝ)
    (hr : HasDerivAt r r' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun u ↦ r u * Real.exp (-w u / ε))
      (Real.exp (-w t / ε) * (r' - r t * (w' / ε))) t := by
  have hmul := hr.mul (hasDerivAt_exp_neg_div ε hw)
  refine hmul.congr_deriv ?_
  ring

private lemma hasDerivAt_wkb_second_slice {r r' w w' : ℝ → ℝ} {t r'' w'' : ℝ} (ε : ℝ)
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' r'' t)
    (hw : HasDerivAt w (w' t) t) (hw' : HasDerivAt w' w'' t) :
    HasDerivAt (fun u ↦ Real.exp (-w u / ε) * (r' u - r u * (w' u / ε)))
      (Real.exp (-w t / ε) *
        (r'' - (2 * r' t * w' t + r t * w'') / ε + r t * (w' t / ε) ^ 2)) t := by
  have hdiff : HasDerivAt (fun u ↦ r' u - r u * (w' u / ε))
      (r'' - (r' t * (w' t / ε) + r t * (w'' / ε))) t :=
    hr'.sub (hr.mul (hw'.div_const ε))
  have hprod := (hasDerivAt_exp_neg_div ε hw).mul hdiff
  refine hprod.congr_deriv ?_
  ring

private lemma hasDerivAt_drift_wkb_slice {v r w : ℝ → ℝ} {t v' r' w' : ℝ} (ε : ℝ)
    (hv : HasDerivAt v v' t) (hr : HasDerivAt r r' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun u ↦ v u * (r u * Real.exp (-w u / ε)))
      (Real.exp (-w t / ε) * ((v' * r t + v t * r') - v t * r t * (w' / ε))) t := by
  have hprod := hv.mul (hasDerivAt_wkb_slice ε hr hw)
  refine hprod.congr_deriv ?_
  ring

private lemma partialCoordDeriv_update_eq {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) (t : ℝ) :
    partialCoordDeriv i f (Function.update x i t) =
      deriv (fun u ↦ f (Function.update x i u)) t := by
  simp only [partialCoordDeriv, Function.update_self]
  congr 1
  ext u
  simp [Function.update_idem]

/-- Coordinate differentiability hypotheses along coordinate lines through `x` for the WKB
expansion of `v`, `r`, and `W`. -/
structure HasCoordWKBRegularity {m : ℕ} {ι : Type*}
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (r : ι → (Fin m → ℝ) → ℝ)
    (W : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Prop where
  /-- Coordinate differentiability of the drift vector field `v i s` at `x`. -/
  hasDerivAt_v : ∀ i s, HasDerivAt (fun t ↦ v i s (Function.update x i t))
    (partialCoordDeriv i (v i s) x) (x i)
  /-- Line differentiability of the pre-exponential amplitude `r s` along coordinate `i`. -/
  differentiable_r : ∀ i s, Differentiable ℝ (fun t ↦ r s (Function.update x i t))
  /-- Second coordinate differentiability of the pre-exponential amplitude `r s` at `x`. -/
  hasDerivAt_r_deriv : ∀ i s, HasDerivAt (fun t ↦ partialCoordDeriv i (r s) (Function.update x i t))
    (partialCoordDeriv i (partialCoordDeriv i (r s)) x) (x i)
  /-- Line differentiability of the quasipotential `W` along coordinate `i`. -/
  differentiable_W : ∀ i, Differentiable ℝ (fun t ↦ W (Function.update x i t))
  /-- Second coordinate differentiability of the quasipotential `W` at `x`. -/
  hasDerivAt_W_deriv : ∀ i, HasDerivAt (fun t ↦ partialCoordDeriv i W (Function.update x i t))
    (partialCoordDeriv i (partialCoordDeriv i W) x) (x i)

private lemma HasCoordWKBRegularity.hasDerivAt_r {m : ℕ} {ι : Type*}
    {v : Fin m → ι → (Fin m → ℝ) → ℝ} {r : ι → (Fin m → ℝ) → ℝ}
    {W : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hreg : HasCoordWKBRegularity v r W x) (i : Fin m) (s : ι) :
    HasDerivAt (fun t ↦ r s (Function.update x i t)) (partialCoordDeriv i (r s) x) (x i) :=
  (hreg.differentiable_r i s (x i)).hasDerivAt

private lemma HasCoordWKBRegularity.hasDerivAt_W {m : ℕ} {ι : Type*}
    {v : Fin m → ι → (Fin m → ℝ) → ℝ} {r : ι → (Fin m → ℝ) → ℝ}
    {W : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hreg : HasCoordWKBRegularity v r W x) (i : Fin m) :
    HasDerivAt (fun t ↦ W (Function.update x i t)) (partialCoordDeriv i W x) (x i) :=
  (hreg.differentiable_W i (x i)).hasDerivAt

/-- **WKB Fokker-Planck Expansion** (Appendix B.1, Eqs. (18)-(21)):
Plugging the ansatz `p_s(x) = r_s(x) exp(-W(x) / ε)` into the steady-state coupled Fokker-Planck
operator produces `exp(-W(x) / ε)` times an exact Laurent expansion in `ε` whose `ε⁻¹` coefficient
is `(M(x, ∇W(x)) r(x))_s`. -/
theorem wkbAnsatz_fokkerPlanck_expansion {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    (r : ι → (Fin m → ℝ) → ℝ) (W : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ)
    (hreg : HasCoordWKBRegularity v r W x) {ε : ℝ} (hε : ε ≠ 0) (s : ι) :
    fokkerPlanckSteadyOp v S ε (wkbAnsatz r W ε) s x =
      Real.exp (-W x / ε) *
        (ε⁻¹ * (pencilMatrix v S x (coordGrad W x) *ᵥ fun k ↦ r k x) s -
          ∑ i : Fin m, (partialCoordDeriv i (v i s) x * r s x +
            v i s x * partialCoordDeriv i (r s) x +
            r s x * partialCoordDeriv i (partialCoordDeriv i W) x +
            2 * partialCoordDeriv i (r s) x * partialCoordDeriv i W x) +
          ε * ∑ i : Fin m, partialCoordDeriv i (partialCoordDeriv i (r s)) x) := by
  have hdrift : ∀ i : Fin m,
      partialCoordDeriv i (fun y ↦ v i s y * wkbAnsatz r W ε s y) x =
        Real.exp (-W x / ε) *
          ((partialCoordDeriv i (v i s) x * r s x + v i s x * partialCoordDeriv i (r s) x) -
            v i s x * r s x * (partialCoordDeriv i W x / ε)) := by
    intro i
    have hd := hasDerivAt_drift_wkb_slice ε
      (hreg.hasDerivAt_v i s) (hreg.hasDerivAt_r i s) (hreg.hasDerivAt_W i)
    simpa [partialCoordDeriv, wkbAnsatz, Function.update_eq_self] using hd.deriv
  have hdiff2 : ∀ i : Fin m,
      partialCoordDeriv i (partialCoordDeriv i (wkbAnsatz r W ε s)) x =
        Real.exp (-W x / ε) *
          (partialCoordDeriv i (partialCoordDeriv i (r s)) x -
            (2 * partialCoordDeriv i (r s) x * partialCoordDeriv i W x +
              r s x * partialCoordDeriv i (partialCoordDeriv i W) x) / ε +
            r s x * (partialCoordDeriv i W x / ε) ^ 2) := by
    intro i
    have hcongr :
        (fun t ↦ partialCoordDeriv i (wkbAnsatz r W ε s) (Function.update x i t)) =
          (fun t ↦ Real.exp (-W (Function.update x i t) / ε) *
            (partialCoordDeriv i (r s) (Function.update x i t) -
              r s (Function.update x i t) *
                (partialCoordDeriv i W (Function.update x i t) / ε))) := by
      ext t
      rw [partialCoordDeriv_update_eq, partialCoordDeriv_update_eq, partialCoordDeriv_update_eq]
      have hd1 := hasDerivAt_wkb_slice ε
        ((hreg.differentiable_r i s t).hasDerivAt)
        ((hreg.differentiable_W i t).hasDerivAt)
      simpa [wkbAnsatz] using hd1.deriv
    have hr' : HasDerivAt (fun t ↦ deriv (fun u ↦ r s (Function.update x i u)) t)
        (partialCoordDeriv i (partialCoordDeriv i (r s)) x) (x i) := by
      convert hreg.hasDerivAt_r_deriv i s using 1
      ext t
      exact (partialCoordDeriv_update_eq i (r s) x t).symm
    have hw' : HasDerivAt (fun t ↦ deriv (fun u ↦ W (Function.update x i u)) t)
        (partialCoordDeriv i (partialCoordDeriv i W) x) (x i) := by
      convert hreg.hasDerivAt_W_deriv i using 1
      ext t
      exact (partialCoordDeriv_update_eq i W x t).symm
    have hd2 := hasDerivAt_wkb_second_slice ε
      (hreg.hasDerivAt_r i s) hr' (hreg.hasDerivAt_W i) hw'
    rw [partialCoordDeriv_apply, hcongr]
    simpa [partialCoordDeriv_apply, Function.update_eq_self] using hd2.deriv
  have hswitch : (S x *ᵥ fun k ↦ wkbAnsatz r W ε k x) s =
      Real.exp (-W x / ε) * (S x *ᵥ fun k ↦ r k x) s := by
    simp only [Matrix.mulVec, dotProduct, wkbAnsatz_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hpencil : (pencilMatrix v S x (coordGrad W x) *ᵥ fun k ↦ r k x) s =
      ((∑ i : Fin m, partialCoordDeriv i W x ^ 2) +
        ∑ i : Fin m, v i s x * partialCoordDeriv i W x) * r s x +
      (S x *ᵥ fun k ↦ r k x) s := by
    simp only [Matrix.mulVec, dotProduct, pencilMatrix_apply, coordGrad_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [fokkerPlanckSteadyOp_def, hswitch, hpencil]
  simp only [hdrift, hdiff2, ← Finset.mul_sum]
  have halg :
      -(∑ i : Fin m, ((partialCoordDeriv i (v i s) x * r s x +
          v i s x * partialCoordDeriv i (r s) x) -
          v i s x * r s x * (partialCoordDeriv i W x / ε))) +
        ε * ∑ i : Fin m, (partialCoordDeriv i (partialCoordDeriv i (r s)) x -
          (2 * partialCoordDeriv i (r s) x * partialCoordDeriv i W x +
            r s x * partialCoordDeriv i (partialCoordDeriv i W) x) / ε +
          r s x * (partialCoordDeriv i W x / ε) ^ 2) +
        ε⁻¹ * (S x *ᵥ fun k ↦ r k x) s =
      ε⁻¹ * (((∑ i : Fin m, partialCoordDeriv i W x ^ 2) +
          ∑ i : Fin m, v i s x * partialCoordDeriv i W x) * r s x +
          (S x *ᵥ fun k ↦ r k x) s) -
        ∑ i : Fin m, (partialCoordDeriv i (v i s) x * r s x +
          v i s x * partialCoordDeriv i (r s) x +
          r s x * partialCoordDeriv i (partialCoordDeriv i W) x +
          2 * partialCoordDeriv i (r s) x * partialCoordDeriv i W x) +
        ε * ∑ i : Fin m, partialCoordDeriv i (partialCoordDeriv i (r s)) x := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv, mul_pow,
      ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp [hε]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  calc
    -(Real.exp (-W x / ε) *
        ∑ i : Fin m, ((partialCoordDeriv i (v i s) x * r s x +
          v i s x * partialCoordDeriv i (r s) x) -
          v i s x * r s x * (partialCoordDeriv i W x / ε))) +
      ε * (Real.exp (-W x / ε) *
        ∑ i : Fin m, (partialCoordDeriv i (partialCoordDeriv i (r s)) x -
          (2 * partialCoordDeriv i (r s) x * partialCoordDeriv i W x +
            r s x * partialCoordDeriv i (partialCoordDeriv i W) x) / ε +
          r s x * (partialCoordDeriv i W x / ε) ^ 2)) +
      ε⁻¹ * (Real.exp (-W x / ε) * (S x *ᵥ fun k ↦ r k x) s)
      = Real.exp (-W x / ε) *
          (-(∑ i : Fin m, ((partialCoordDeriv i (v i s) x * r s x +
              v i s x * partialCoordDeriv i (r s) x) -
              v i s x * r s x * (partialCoordDeriv i W x / ε))) +
            ε * ∑ i : Fin m, (partialCoordDeriv i (partialCoordDeriv i (r s)) x -
              (2 * partialCoordDeriv i (r s) x * partialCoordDeriv i W x +
                r s x * partialCoordDeriv i (partialCoordDeriv i W) x) / ε +
              r s x * (partialCoordDeriv i W x / ε) ^ 2) +
            ε⁻¹ * (S x *ᵥ fun k ↦ r k x) s) := by ring
    _ = _ := by rw [halg]

/-- **Distinguished Small-Noise Limit** (Appendix B.1, Eq. (8)):
Multiplying the WKB steady-state Fokker-Planck residual by `ε * exp(W(x) / ε)` and sending
`ε → 0` isolates the leading `1/ε` contribution `(M(x, ∇W(x)) r(x))_s`. -/
theorem tendsto_eps_mul_exp_fokkerPlanck_wkb {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ)
    (r : ι → (Fin m → ℝ) → ℝ) (W : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ)
    (hreg : HasCoordWKBRegularity v r W x) (s : ι) :
    Tendsto
      (fun ε : ℝ ↦ ε * Real.exp (W x / ε) *
        fokkerPlanckSteadyOp v S ε (wkbAnsatz r W ε) s x)
      (nhdsWithin 0 {0}ᶜ)
      (𝓝 ((pencilMatrix v S x (coordGrad W x) *ᵥ fun k ↦ r k x) s)) := by
  set c₀ : ℝ := (pencilMatrix v S x (coordGrad W x) *ᵥ fun k ↦ r k x) s
  set c₁ : ℝ := ∑ i : Fin m, (partialCoordDeriv i (v i s) x * r s x +
    v i s x * partialCoordDeriv i (r s) x +
    r s x * partialCoordDeriv i (partialCoordDeriv i W) x +
    2 * partialCoordDeriv i (r s) x * partialCoordDeriv i W x)
  set c₂ : ℝ := ∑ i : Fin m, partialCoordDeriv i (partialCoordDeriv i (r s)) x
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 {0}ᶜ,
      ε * Real.exp (W x / ε) * fokkerPlanckSteadyOp v S ε (wkbAnsatz r W ε) s x =
        c₀ - ε * c₁ + ε ^ 2 * c₂ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [wkbAnsatz_fokkerPlanck_expansion v S r W x hreg hε s]
    have hexp : Real.exp (W x / ε) * Real.exp (-W x / ε) = 1 := by
      rw [← Real.exp_add]
      have : W x / ε + -W x / ε = 0 := by ring
      rw [this, Real.exp_zero]
    calc
      ε * Real.exp (W x / ε) *
          (Real.exp (-W x / ε) * (ε⁻¹ * c₀ - c₁ + ε * c₂))
        = (Real.exp (W x / ε) * Real.exp (-W x / ε)) * (ε * (ε⁻¹ * c₀ - c₁ + ε * c₂)) := by ring
      _ = 1 * ((ε * ε⁻¹) * c₀ - ε * c₁ + ε ^ 2 * c₂) := by rw [hexp]; ring
      _ = c₀ - ε * c₁ + ε ^ 2 * c₂ := by rw [mul_inv_cancel₀ hε]; ring
  have hlim : Tendsto (fun ε : ℝ ↦ c₀ - ε * c₁ + ε ^ 2 * c₂)
      (nhdsWithin 0 {0}ᶜ) (𝓝 c₀) := by
    have hcont : Continuous (fun ε : ℝ ↦ c₀ - ε * c₁ + ε ^ 2 * c₂) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

end WKBExpansion

/-! ### 4. Metzler Spectral Properties of the WKB Pencil and Hamiltonian -/

section HamiltonianSpectrum

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Because `D(p)` and `A(x, p)` are diagonal and `S(x)` is a CTMC rate matrix (whose transpose
is a row-sum-zero Markov generator), `M(x, p) = D(p) + A(x, p) + S(x)` is a Metzler matrix for
every position `x` and momentum `p`. -/
theorem pencilMatrix_isMetzler (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) {x : Fin m → ℝ}
    (hS : (S x).transpose.IsMarkovGenerator) (p : Fin m → ℝ) :
    (pencilMatrix v S x p).IsMetzler := by
  have hSmetz : (S x).IsMetzler := Matrix.isMetzler_transpose_iff.mp hS.isMetzler
  have hD : (diffusionMatrix p : Matrix ι ι ℝ).IsMetzler := by
    rw [diffusionMatrix_def]
    exact Matrix.IsMetzler.smul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) Matrix.isMetzler_one
  have hA : (advectionMatrix v x p).IsMetzler :=
    Matrix.IsMetzler.diagonal _
  exact (hD.add hA).add hSmetz

/-- For any CTMC rate matrix `S(x)`, the Hamiltonian `H(x, p)` is a real weakly dominant
eigenvalue of `M(x, p)` admitting a nonzero entrywise-nonnegative right eigenvector. -/
theorem switchingHamiltonian_isDominantEigenvalue (v : Fin m → ι → (Fin m → ℝ) → ℝ)
    (S : (Fin m → ℝ) → Matrix ι ι ℝ) [Nonempty ι] {x : Fin m → ℝ}
    (hS : (S x).transpose.IsMarkovGenerator) (p : Fin m → ℝ) :
    (pencilMatrix v S x p).IsWeaklyDominantEigenvalue (switchingHamiltonian v S x p) ∧
      ∃ r : ι → ℝ, (∀ s, 0 ≤ r s) ∧ r ≠ 0 ∧
        pencilMatrix v S x p *ᵥ r = switchingHamiltonian v S x p • r := by
  simpa [switchingHamiltonian_def] using
    (pencilMatrix_isMetzler v S hS p).exists_mulVec_eq_smul_spectralBound

/-- **Hamilton-Jacobi Determinant Condition** (Section II.B, Eq. (11)):
Whenever `H(x, p) = 0` for a CTMC rate matrix `S(x)`, `M(x, p)` is singular (`det M(x, p) = 0`)
and admits a nonzero nonnegative nullvector `r` satisfying `M(x, p) r = 0`. -/
theorem det_pencilMatrix_eq_zero_of_switchingHamiltonian_eq_zero
    (v : Fin m → ι → (Fin m → ℝ) → ℝ) (S : (Fin m → ℝ) → Matrix ι ι ℝ) [Nonempty ι]
    {x : Fin m → ℝ} (hS : (S x).transpose.IsMarkovGenerator) {p : Fin m → ℝ}
    (hH : switchingHamiltonian v S x p = 0) :
    (pencilMatrix v S x p).det = 0 ∧
      ∃ r : ι → ℝ, (∀ s, 0 ≤ r s) ∧ r ≠ 0 ∧ pencilMatrix v S x p *ᵥ r = 0 := by
  obtain ⟨_, r, hr0, hrne, hmul⟩ := switchingHamiltonian_isDominantEigenvalue v S hS p
  rw [hH, zero_smul] at hmul
  refine ⟨?_, r, hr0, hrne, hmul⟩
  by_contra hdet
  exact hrne (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)

end HamiltonianSpectrum

end Papers.arxiv_2104_13271
