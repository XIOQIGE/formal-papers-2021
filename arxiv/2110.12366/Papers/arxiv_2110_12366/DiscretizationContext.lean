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


public import Papers.arxiv_2110_12366.ContinuousFlowProperties
public import Papers.arxiv_2110_12366.HomogeneousMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Continuous Kuramoto Reduction and Section 4.1 Discretization Context

Formalizes the continuous `d = 1` Kuramoto reduction `(New-1)` of the Lohe matrix model and the
Section 4.1 discretization and operator-splitting context: Euclidean geodesic and exponential map,
forward Euler step, constant-generator matrix ODE uniqueness, Lie–Trotter `O(h^2)` splitting error,
and Strang `O(|h|^3)` / `O(h^2)` splitting error bounds, proved under standard Lean axioms.

## Main declarations

- Continuous `d = 1` Kuramoto reduction: `IsContinuousKuramotoSol`,
  `IsContinuousKuramotoSol.toLoheMatrixSol`, `isContinuousKuramotoSol_of_unitPhaseMatrix`.
- Section 4.1 discretization and operator splitting: `euclidGeodesic`, `euclidExp`,
  `forwardEulerStep`, `forwardEulerStep_eq_euclidExp`, `hasDerivAt_euclidGeodesic`,
  `constMatrixODE_eq_exp`, `frobNorm_exp_add_sub_lieTrotter_le`,
  `frobNorm_exp_add_sub_lieTrotter_abs_le`, `frobNorm_exp_add_sub_strang_le`,
  `frobNorm_exp_add_sub_strang_sq_le`, `tendsto_lieTrotter_pow_exp`.

## Source correspondence

Corresponds to Sections 2.1 and 4.1 of `main.tex`
(`arXiv:2110.12366v3`):
- Continuous `d = 1` Kuramoto ansatz `(New-1)` (lines 96–98, 274–278).
- Geodesic exponential map, forward Euler discretization, and Lie–Trotter / Strang operator
  splitting (Section 4.1, lines 650–740).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix ComplexOrder

/-! ### Continuous `d = 1` Kuramoto Reduction `(New-1)` -/

section ContinuousKuramotoReduction

variable {N : ℕ}

/-- Continuous Kuramoto phase ODE on `[0, \infty)`:
`\dot{\theta}_i = \nu_i + \frac{\kappa}{N} \sum_{j=1}^N \sin(\theta_j - \theta_i)`. -/
def IsContinuousKuramotoSol (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ → ℝ) : Prop :=
  (∀ i : Fin N, ContinuousOn (θ i) (Ici 0)) ∧
    ∀ i : Fin N, ∀ t : ℝ, 0 < t →
      HasDerivAt (θ i) (ν i + (κ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j t - θ i t)) t

theorem isContinuousKuramotoSol_def (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ → ℝ) :
    IsContinuousKuramotoSol ν κ θ =
      ((∀ i : Fin N, ContinuousOn (θ i) (Ici 0)) ∧
        ∀ i : Fin N, ∀ t : ℝ, 0 < t →
          HasDerivAt (θ i) (ν i + (κ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j t - θ i t)) t) := by
  rfl

@[simp]
theorem isContinuousKuramotoSol_iff {ν : Fin N → ℝ} {κ : ℝ} {θ : Fin N → ℝ → ℝ} :
    IsContinuousKuramotoSol ν κ θ ↔
      (∀ i : Fin N, ContinuousOn (θ i) (Ici 0)) ∧
        ∀ i : Fin N, ∀ t : ℝ, 0 < t →
          HasDerivAt (θ i)
            (ν i + (κ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j t - θ i t)) t := by
  rfl

private lemma hasDerivAt_unitPhaseMatrix {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    open scoped Matrix.Norms.Frobenius in
    HasDerivAt (fun s ↦ unitPhaseMatrix (θ s))
      (-(Complex.I * (θ' : ℂ)) • unitPhaseMatrix (θ t)) t := by
  open scoped Matrix.Norms.Frobenius in
  refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (θ s : ℂ))))
      (Complex.exp (-(Complex.I * (θ t : ℂ))) * -(Complex.I * (θ' : ℂ))) t := by
    have hc : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (θ s : ℂ))) (-(Complex.I * (θ' : ℂ))) t :=
      (hθ.ofReal_comp.const_mul Complex.I).neg
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-(Complex.I * (θ t : ℂ)))).comp t hc
  have hexp' : HasDerivAt (fun s : ℝ ↦ unitPhaseMatrix (θ s) a b)
      (Complex.exp (-(Complex.I * (θ t : ℂ))) * -(Complex.I * (θ' : ℂ))) t := by
    simpa only [unitPhaseMatrix_apply] using hexp
  refine hexp'.congr_deriv ?_
  simp only [Matrix.smul_apply, smul_eq_mul, unitPhaseMatrix_apply, mul_comm]

private lemma unitPhaseMatrix_loheRhs (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    (-(Complex.I) • scalarHamiltonian (ν i) +
        (κ : ℂ) • skewCoupling (fun k ↦ unitPhaseMatrix (θ k)) i) *
      unitPhaseMatrix (θ i) =
    -(Complex.I * ((ν i + (κ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) : ℝ) : ℂ)) •
      unitPhaseMatrix (θ i) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hpair : ∀ j : Fin N,
      (unitPhaseMatrix (θ j) * (unitPhaseMatrix (θ i))ᴴ -
        unitPhaseMatrix (θ i) * (unitPhaseMatrix (θ j))ᴴ) 0 0 =
      -(2 : ℂ) * Complex.I * (Real.sin (θ j - θ i) : ℂ) := fun j ↦ by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      unitPhaseMatrix_apply, Complex.star_def, ← Complex.exp_conj]
    have hc1 : (starRingEnd ℂ) (-(Complex.I * (θ i : ℂ))) = Complex.I * (θ i : ℂ) := by simp
    have hc2 : (starRingEnd ℂ) (-(Complex.I * (θ j : ℂ))) = Complex.I * (θ j : ℂ) := by simp
    rw [hc1, hc2, ← Complex.exp_add, ← Complex.exp_add]
    have ha1 : -(Complex.I * (θ j : ℂ)) + Complex.I * (θ i : ℂ) =
        -((θ j - θ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have ha2 : -(Complex.I * (θ i : ℂ)) + Complex.I * (θ j : ℂ) =
        ((θ j - θ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha1, ha2, Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
    scalarHamiltonian_apply, skewCoupling_eq_sum, Matrix.sum_apply, unitPhaseMatrix_apply,
    smul_eq_mul]
  simp_rw [hpair, ← Finset.mul_sum, ← Complex.ofReal_sum]
  push_cast
  field_simp [hN]
  ring

/-- Forward `d = 1` Kuramoto reduction `(New-1)`: any continuous Kuramoto solution `\theta`
induces a continuous Lohe matrix solution `U_i(t) = \mathrm{diag}(e^{-\mathrm{i}\theta_i(t)})`
with scalar Hamiltonians `H_i = \nu_i`. -/
theorem IsContinuousKuramotoSol.toLoheMatrixSol {ν : Fin N → ℝ} {κ : ℝ}
    {θ : Fin N → ℝ → ℝ} (hθ : IsContinuousKuramotoSol ν κ θ) :
    IsContinuousLoheMatrixSol (fun k ↦ scalarHamiltonian (ν k)) κ
      (fun i t ↦ unitPhaseMatrix (θ i t)) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hθ_cont, hθ_deriv⟩ := isContinuousKuramotoSol_iff.1 hθ
  refine isContinuousLoheMatrixSol_iff.2 ⟨fun i ↦ ?_, fun i t ht ↦ ?_⟩
  · refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun b ↦ ?_
    have hcomp : ContinuousOn (fun s : ℝ ↦ Complex.exp (-(Complex.I * (θ i s : ℂ)))) (Ici 0) :=
      Complex.continuous_exp.continuousOn.comp
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hθ_cont i))).neg
        (mapsTo_univ _ _)
    simpa [unitPhaseMatrix_apply] using hcomp
  · have hd := hasDerivAt_unitPhaseMatrix (hθ_deriv i t ht)
    rwa [← unitPhaseMatrix_loheRhs ν κ (fun k ↦ θ k t) i] at hd

/-- Converse `d = 1` Kuramoto reduction `(New-1)`: if `t \mapsto e^{-\mathrm{i}\theta_i(t)}`
solves the continuous Lohe matrix system `(B-1)` with scalar Hamiltonians `H_i = \nu_i` and
each `\theta_i` is continuous on `[0, \infty)` and differentiable on `(0, \infty)`, then `\theta`
solves the continuous Kuramoto model. -/
theorem isContinuousKuramotoSol_of_unitPhaseMatrix {ν : Fin N → ℝ} {κ : ℝ}
    {θ : Fin N → ℝ → ℝ}
    (hU : IsContinuousLoheMatrixSol (fun k ↦ scalarHamiltonian (ν k)) κ
      (fun i t ↦ unitPhaseMatrix (θ i t)))
    (hcont : ∀ i : Fin N, ContinuousOn (θ i) (Ici 0))
    (hdiff : ∀ i : Fin N, ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (θ i) t) :
    IsContinuousKuramotoSol ν κ θ := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨_, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  refine isContinuousKuramotoSol_iff.2 ⟨hcont, fun i t ht ↦ ?_⟩
  have hθ_d := (hdiff i t ht).hasDerivAt
  have heq := (hasDerivAt_unitPhaseMatrix hθ_d).unique (hU_deriv i t ht)
  rw [unitPhaseMatrix_loheRhs] at heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) heq
  simp only [Matrix.smul_apply, smul_eq_mul, unitPhaseMatrix_apply] at h00
  have hexp : Complex.exp (-(Complex.I * (θ i t : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  have hmul := mul_right_cancel₀ hexp h00
  have hI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hreal : ((deriv (θ i) t : ℝ) : ℂ) =
      ((ν i + (κ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j t - θ i t) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hI
    simpa [neg_mul] using hmul
  rw [Complex.ofReal_inj.mp hreal] at hθ_d
  exact hθ_d

end ContinuousKuramotoReduction

/-! ### Section 4.1: Geodesics, Constant-Generator ODEs, and Splitting Bounds -/

section DiscretizationContext

/-- Straight-line geodesic `\gamma(t) = x + t v` on a real vector space (`(D-0-1)`). -/
def euclidGeodesic {E : Type*} [AddCommGroup E] [Module ℝ E] (x v : E) (t : ℝ) : E :=
  x + t • v

theorem euclidGeodesic_def {E : Type*} [AddCommGroup E] [Module ℝ E] (x v : E) (t : ℝ) :
    euclidGeodesic x v t = x + t • v := by rfl

@[simp]
theorem euclidGeodesic_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (x v : E) :
    euclidGeodesic x v 0 = x := by
  simp [euclidGeodesic_def]

@[simp]
theorem euclidGeodesic_one {E : Type*} [AddCommGroup E] [Module ℝ E] (x v : E) :
    euclidGeodesic x v 1 = x + v := by
  simp [euclidGeodesic_def]

/-- Euclidean Riemannian exponential map `\exp_x(v) = x + v` (`main.tex:670`). -/
def euclidExp {E : Type*} [AddCommGroup E] (x v : E) : E :=
  x + v

theorem euclidExp_def {E : Type*} [AddCommGroup E] (x v : E) :
    euclidExp x v = x + v := by rfl

/-- Forward Euler step `x + h f(x)` (`main.tex:685`). -/
def forwardEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (h : ℝ) (x : E) : E :=
  x + h • f x

theorem forwardEulerStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (h : ℝ)
    (x : E) : forwardEulerStep f h x = x + h • f x := by rfl

/-- On a Euclidean space, the exponential-map discretization `(D-0-2)` coincides with forward
Euler (`main.tex:684–685`). -/
theorem forwardEulerStep_eq_euclidExp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (x : E) :
    forwardEulerStep f h x = euclidExp x (h • f x) := by rfl

/-- Velocity of `euclidGeodesic x v` at any time `t : ℝ`. -/
theorem hasDerivAt_euclidGeodesic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t : ℝ) : HasDerivAt (euclidGeodesic x v) v t := by
  have heq : euclidGeodesic x v = fun s ↦ x + s • v := funext (euclidGeodesic_def x v)
  rw [heq]
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x

private lemma exp_neg_smul_mul_exp_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    NormedSpace.exp ((-t) • M) * NormedSpace.exp (t • M) = 1 := by
  have hcomm : Commute ((-t) • M) (t • M) := by
    change ((-t) • M) * (t • M) = (t • M) * ((-t) • M)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma exp_smul_mul_exp_neg_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
  simpa only [neg_neg] using exp_neg_smul_mul_exp_smul M (-t)

/-- Uniqueness of the constant-generator matrix ODE `\dot{X}(t) = (A + B) X(t)` (`D-1-3`
constant case, `main.tex:717–718`): `X(t) = \exp(t(A + B)) X(0)` for all `t \ge 0`. -/
theorem constMatrixODE_eq_exp {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {X : ℝ → Matrix (Fin d) (Fin d) ℂ} :
    open scoped Matrix.Norms.Frobenius in
    ContinuousOn X (Ici 0) →
    (∀ t : ℝ, 0 < t → HasDerivAt X ((A + B) * X t) t) →
    ∀ {t : ℝ}, 0 ≤ t → X t = NormedSpace.exp (t • (A + B)) * X 0 := by
  open scoped Matrix.Norms.Frobenius in
  intro hX_cont hX_deriv t ht
  let E : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ NormedSpace.exp (s • -(A + B))
  have hE_d : ∀ s : ℝ, HasDerivAt E (E s * -(A + B)) s :=
    fun s ↦ hasDerivAt_exp_smul_const (-(A + B)) s
  have hE_cont : Continuous E := continuous_iff_continuousAt.2 fun s ↦ (hE_d s).continuousAt
  have hprod : E t * X t = E 0 * X 0 := by
    refine eq_on_Ici_of_hasDerivAt_zero (hE_cont.continuousOn.mul hX_cont) (fun s hs ↦ ?_) ht
    have hd := hasDerivAt_frobMul (hE_d s) (hX_deriv s hs)
    have hz : E s * -(A + B) * X s + E s * ((A + B) * X s) = 0 := by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
    rwa [hz] at hd
  rw [show E 0 = 1 by simp [E]] at hprod
  rw [Matrix.one_mul] at hprod
  have hE_eq : E t = NormedSpace.exp ((-t) • (A + B)) := by
    dsimp only [E]; rw [smul_neg, ← neg_smul]
  rw [hE_eq] at hprod
  calc X t = (NormedSpace.exp (t • (A + B)) * NormedSpace.exp ((-t) • (A + B))) * X t := by
        rw [exp_smul_mul_exp_neg_smul, Matrix.one_mul]
    _ = NormedSpace.exp (t • (A + B)) * X 0 := by rw [Matrix.mul_assoc, hprod]

private noncomputable def expPartial {d : ℕ} (k : ℕ) (t : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ n ∈ Finset.range k, (t ^ n / (n.factorial : ℝ)) • X ^ n

private lemma frobNorm_pow_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ∀ {n : ℕ}, 1 ≤ n → frobNorm (X ^ n) ≤ frobNorm X ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    rw [pow_succ X (n + 1)]
    calc frobNorm (X ^ (n + 1) * X) ≤ frobNorm (X ^ (n + 1)) * frobNorm X :=
          frobNorm_mul_le _ _
      _ ≤ frobNorm X ^ (n + 1) * frobNorm X :=
          mul_le_mul_of_nonneg_right (frobNorm_pow_le X (Nat.succ_pos n)) (frobNorm_nonneg _)
      _ = frobNorm X ^ (n + 2) := (pow_succ _ _).symm

private lemma frobNorm_exp_sub_expPartial_le {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : |t| ≤ 1) (X : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp (t • X) - expPartial k t X) ≤
      Real.exp (frobNorm X) * frobNorm X ^ k * |t| ^ k := by
  open scoped Matrix.Norms.Frobenius in
  let f : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦ ((n.factorial : ℝ)⁻¹) • (t • X) ^ n
  have hrad := (NormedSpace.expSeries_radius_eq_top ℝ (Matrix (Fin d) (Fin d) ℂ)).symm
  have hf_norm : Summable (fun n ↦ ‖f n‖) :=
    NormedSpace.norm_expSeries_summable_of_mem_ball' (t • X) (hrad ▸ edist_lt_top _ _)
  have hf_has : HasSum f (NormedSpace.exp (t • X)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]; exact hf_norm.of_norm.hasSum
  have hf_eq : ∀ n : ℕ, f n = (t ^ n / (n.factorial : ℝ)) • X ^ n := fun n ↦ by
    dsimp only [f]; rw [smul_pow, smul_smul, div_eq_mul_inv, mul_comm]
  have hpart : ∑ n ∈ Finset.range k, f n = expPartial k t X :=
    Finset.sum_congr rfl fun n _ ↦ hf_eq n
  have htail_has := (hasSum_nat_add_iff' k).mpr hf_has
  rw [hpart] at htail_has
  have htail_eq : NormedSpace.exp (t • X) - expPartial k t X = ∑' m : ℕ, f (m + k) :=
    htail_has.tsum_eq.symm
  have htail_norm_sum : Summable (fun m : ℕ ↦ ‖f (m + k)‖) :=
    (summable_nat_add_iff k).2 hf_norm
  let C : ℝ := frobNorm X ^ k * |t| ^ k
  have hmaj : Summable (fun m : ℕ ↦ C * (frobNorm X ^ m / (m.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp (frobNorm X)).summable.mul_left C
  have hterm : ∀ m : ℕ, ‖f (m + k)‖ ≤ C * (frobNorm X ^ m / (m.factorial : ℝ)) := fun m ↦ by
    have hX_nn : 0 ≤ frobNorm X := frobNorm_nonneg X
    have hfp : (0 : ℝ) < ((m + k).factorial : ℝ) := by positivity
    rw [hf_eq, ← frobNorm_eq_norm, frobNorm_real_smul, abs_div, abs_pow, abs_of_pos hfp]
    have hpow_t : |t| ^ (m + k) ≤ |t| ^ k := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) k) (pow_le_one₀ (abs_nonneg t) ht)
    have hfact : ((m + k).factorial : ℝ)⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (by exact_mod_cast Nat.factorial_le (Nat.le_add_right m k))
    have hXpow : frobNorm (X ^ (m + k)) ≤ frobNorm X ^ k * frobNorm X ^ m :=
      (frobNorm_pow_le X (by omega)).trans_eq (by rw [pow_add, mul_comm])
    calc |t| ^ (m + k) / ((m + k).factorial : ℝ) * frobNorm (X ^ (m + k))
        ≤ |t| ^ k / (m.factorial : ℝ) * (frobNorm X ^ k * frobNorm X ^ m) :=
          mul_le_mul (mul_le_mul hpow_t hfact (by positivity) (by positivity))
            hXpow (frobNorm_nonneg _) (by positivity)
      _ = C * (frobNorm X ^ m / (m.factorial : ℝ)) := by dsimp only [C]; ring
  have hnorm_le := (frobNorm_eq_norm _).trans_le <|
    htail_eq ▸ (norm_tsum_le_tsum_norm htail_norm_sum).trans
      (htail_norm_sum.tsum_le_tsum hterm hmaj)
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (frobNorm X)).tsum_eq,
    ← Real.exp_eq_exp_ℝ] at hnorm_le
  exact hnorm_le.trans_eq (by dsimp only [C]; ring)

private lemma frobNorm_exp_smul_le {d : ℕ} {t : ℝ} (ht : |t| ≤ 1)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp (t • X)) ≤
      Real.sqrt d + Real.exp (frobNorm X) * frobNorm X := by
  have h1 := frobNorm_exp_sub_expPartial_le (k := 1) le_rfl ht X
  have hp : expPartial 1 t X = 1 := by simp [expPartial]
  rw [hp, pow_one, pow_one] at h1
  have hsub : NormedSpace.exp (t • X) = 1 + (NormedSpace.exp (t • X) - 1) := by abel
  calc frobNorm (NormedSpace.exp (t • X))
      ≤ frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) + frobNorm (NormedSpace.exp (t • X) - 1) := by
        conv_lhs => rw [hsub]
        exact frobNorm_add_le _ _
    _ ≤ Real.sqrt d + Real.exp (frobNorm X) * frobNorm X * |t| := by
        rw [frobNorm_one_eq_sqrt]; exact add_le_add le_rfl h1
    _ ≤ Real.sqrt d + Real.exp (frobNorm X) * frobNorm X :=
        add_le_add le_rfl
          (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (frobNorm_nonneg _)) ht)

private lemma frobNorm_sub_le_add' {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]; exact (frobNorm_add_le A (-B)).trans_eq (by rw [frobNorm_neg])

/-- Quantitative `O(h^2)` Lie–Trotter splitting remainder bound (`main.tex:730–731`) for any
`A, B : Matrix (Fin d) (Fin d) ℂ` and `h \in [-1, 1]`. -/
theorem frobNorm_exp_add_sub_lieTrotter_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (-1 : ℝ) 1,
      frobNorm (NormedSpace.exp (h • (A + B)) -
        NormedSpace.exp (h • A) * NormedSpace.exp (h • B)) ≤ C * h ^ 2 := by
  let MA := frobNorm A
  let MB := frobNorm B
  let MAB := frobNorm (A + B)
  let CA := Real.exp MA * MA ^ 2
  let CB := Real.exp MB * MB ^ 2
  let CAB := Real.exp MAB * MAB ^ 2
  let NA := Real.sqrt d + MA
  let EB := Real.sqrt d + Real.exp MB * MB
  have hMA : 0 ≤ MA := frobNorm_nonneg A
  have hMB : 0 ≤ MB := frobNorm_nonneg B
  have hMAB : 0 ≤ MAB := frobNorm_nonneg (A + B)
  have hCA : 0 ≤ CA := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hCB : 0 ≤ CB := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hCAB : 0 ≤ CAB := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hNA : 0 ≤ NA := add_nonneg (Real.sqrt_nonneg _) hMA
  have hEB : 0 ≤ EB := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le hMB)
  refine ⟨CAB + NA * CB + CA * EB + MA * MB, by positivity, fun h hh ↦ ?_⟩
  have habs : |h| ≤ 1 := abs_le.2 hh
  let EAB := NormedSpace.exp (h • (A + B))
  let EA := NormedSpace.exp (h • A)
  let EBh := NormedSpace.exp (h • B)
  let PA := expPartial 2 h A
  let PB := expPartial 2 h B
  let PAB := expPartial 2 h (A + B)
  let RA := EA - PA
  let RB := EBh - PB
  let RAB := EAB - PAB
  have hPA : PA = 1 + h • A := by
    simp [PA, expPartial, Finset.sum_range_succ, Nat.factorial]
  have hPB : PB = 1 + h • B := by
    simp [PB, expPartial, Finset.sum_range_succ, Nat.factorial]
  have hPAB : PAB = 1 + h • (A + B) := by
    simp [PAB, expPartial, Finset.sum_range_succ, Nat.factorial]
  have hpoly : PAB - PA * PB = -((h ^ 2) • (A * B)) := by
    rw [hPA, hPB, hPAB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    abel
  have hdecomp : EAB - EA * EBh = RAB - PA * RB - RA * EBh + (PAB - PA * PB) := by
    dsimp only [RAB, RA, RB]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hdecomp, hpoly]
  have hb_RAB : frobNorm RAB ≤ CAB * h ^ 2 := by
    have hle := frobNorm_exp_sub_expPartial_le (k := 2) (by omega) habs (A + B)
    rwa [sq_abs] at hle
  have hb_RA : frobNorm RA ≤ CA * h ^ 2 := by
    have hle := frobNorm_exp_sub_expPartial_le (k := 2) (by omega) habs A
    rwa [sq_abs] at hle
  have hb_RB : frobNorm RB ≤ CB * h ^ 2 := by
    have hle := frobNorm_exp_sub_expPartial_le (k := 2) (by omega) habs B
    rwa [sq_abs] at hle
  have hb_PA : frobNorm PA ≤ NA := by
    rw [hPA]
    calc frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) + h • A)
        ≤ frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) + frobNorm (h • A) := frobNorm_add_le _ _
      _ = Real.sqrt d + |h| * MA := by rw [frobNorm_one_eq_sqrt, frobNorm_real_smul]
      _ ≤ NA := add_le_add le_rfl (mul_le_of_le_one_left (frobNorm_nonneg _) habs)
  have hb_EB : frobNorm EBh ≤ EB := frobNorm_exp_smul_le habs B
  have hb_PA_RB : frobNorm (PA * RB) ≤ (NA * CB) * h ^ 2 :=
    (frobNorm_mul_le _ _).trans <|
      (mul_le_mul hb_PA hb_RB (frobNorm_nonneg _) hNA).trans_eq (by ring)
  have hb_RA_EB : frobNorm (RA * EBh) ≤ (CA * EB) * h ^ 2 :=
    (frobNorm_mul_le _ _).trans <|
      (mul_le_mul hb_RA hb_EB (frobNorm_nonneg _) (mul_nonneg hCA (sq_nonneg h))).trans_eq (by ring)
  have hb_AB : frobNorm (-((h ^ 2) • (A * B))) ≤ (MA * MB) * h ^ 2 := by
    rw [frobNorm_neg, frobNorm_real_smul, abs_of_nonneg (sq_nonneg h), mul_comm]
    exact mul_le_mul_of_nonneg_right (frobNorm_mul_le A B) (sq_nonneg h)
  have h1 := (frobNorm_add_le (RAB - PA * RB - RA * EBh) (-((h ^ 2) • (A * B)))).trans
    (add_le_add ((frobNorm_sub_le_add' (RAB - PA * RB) (RA * EBh)).trans
      (add_le_add ((frobNorm_sub_le_add' RAB (PA * RB)).trans (add_le_add hb_RAB hb_PA_RB))
        hb_RA_EB)) hb_AB)
  linarith

/-- First-order `O(|h|)` Lie–Trotter splitting corollary (`main.tex:730–731`). -/
theorem frobNorm_exp_add_sub_lieTrotter_abs_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (-1 : ℝ) 1,
      frobNorm (NormedSpace.exp (h • (A + B)) -
        NormedSpace.exp (h • A) * NormedSpace.exp (h • B)) ≤ C * |h| := by
  obtain ⟨C, hC, hbd⟩ := frobNorm_exp_add_sub_lieTrotter_le A B
  refine ⟨C, hC, fun h hh ↦ (hbd h hh).trans ?_⟩
  have habs : |h| ≤ 1 := abs_le.2 hh
  rw [← sq_abs h, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg h) habs) hC

/-- Quantitative `O(|h|^3)` Strang splitting remainder bound (`main.tex:732–733`) for any
`A, B : Matrix (Fin d) (Fin d) ℂ` and `h \in [-1, 1]`. -/
theorem frobNorm_exp_add_sub_strang_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (-1 : ℝ) 1,
      frobNorm (NormedSpace.exp (h • (A + B)) -
        NormedSpace.exp ((h / 2) • A) * NormedSpace.exp (h • B) *
          NormedSpace.exp ((h / 2) • A)) ≤ C * |h| ^ 3 := by
  let MA := frobNorm A
  let MB := frobNorm B
  let MAB := frobNorm (A + B)
  let CA := Real.exp MA * MA ^ 3
  let CB := Real.exp MB * MB ^ 3
  let CAB := Real.exp MAB * MAB ^ 3
  let EA_b := Real.sqrt d + Real.exp MA * MA
  let EB_b := Real.sqrt d + Real.exp MB * MB
  let PA₀_b := Real.sqrt d + (1 / 2) * MA
  let PB₀_b := Real.sqrt d + MB
  let PA_b := PA₀_b + (1 / 8) * MA ^ 2
  let PB_b := PB₀_b + (1 / 2) * MB ^ 2
  let cross_b := (1 / 2) * MA + PA₀_b * (MB + (1 / 2) * MB ^ 2)
  let K_poly : ℝ :=
    2 * ((1 / 8) * MA ^ 2 * cross_b) + (1 / 64) * MA ^ 4 * PB_b +
    (1 / 2) * MB ^ 2 * ((1 / 2) * MA * PA₀_b + (1 / 2) * MA) + (1 / 4) * MA * MB * MA
  let C : ℝ := CAB + CA * EB_b * EA_b + PA_b * CB * EA_b + PA_b * PB_b * CA + K_poly
  have hMA : 0 ≤ MA := frobNorm_nonneg A
  have hMB : 0 ≤ MB := frobNorm_nonneg B
  have hMAB : 0 ≤ MAB := frobNorm_nonneg (A + B)
  have hCA : 0 ≤ CA := mul_nonneg (Real.exp_pos _).le (pow_nonneg hMA 3)
  have hCB : 0 ≤ CB := mul_nonneg (Real.exp_pos _).le (pow_nonneg hMB 3)
  have hCAB : 0 ≤ CAB := mul_nonneg (Real.exp_pos _).le (pow_nonneg hMAB 3)
  have hEA_b : 0 ≤ EA_b := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le hMA)
  have hEB_b : 0 ≤ EB_b := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le hMB)
  have hPA₀_b : 0 ≤ PA₀_b := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hMA)
  have hPB₀_b : 0 ≤ PB₀_b := add_nonneg (Real.sqrt_nonneg _) hMB
  have hPA_b : 0 ≤ PA_b := add_nonneg hPA₀_b (mul_nonneg (by norm_num) (sq_nonneg _))
  have hPB_b : 0 ≤ PB_b := add_nonneg hPB₀_b (mul_nonneg (by norm_num) (sq_nonneg _))
  have hcross_b : 0 ≤ cross_b := by dsimp only [cross_b]; positivity
  have hK_poly : 0 ≤ K_poly := by dsimp only [K_poly]; positivity
  refine ⟨C, by dsimp only [C]; positivity, fun h hh ↦ ?_⟩
  have habs : |h| ≤ 1 := abs_le.2 hh
  have habs2 : |h / 2| ≤ 1 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hh2 : h ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one h).2 habs
  have h1 : |h| ^ 4 ≤ |h| ^ 3 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
    exact mul_le_of_le_one_right (by positivity) habs
  let EAB := NormedSpace.exp (h • (A + B))
  let EA := NormedSpace.exp ((h / 2) • A)
  let EB := NormedSpace.exp (h • B)
  let PA := expPartial 3 (h / 2) A
  let PB := expPartial 3 h B
  let PAB := expPartial 3 h (A + B)
  let PA₀ : Matrix (Fin d) (Fin d) ℂ := 1 + (h / 2) • A
  let PA₂ : Matrix (Fin d) (Fin d) ℂ := ((h / 2) ^ 2 / 2) • A ^ 2
  let PB₀ : Matrix (Fin d) (Fin d) ℂ := 1 + h • B
  let PB₂ : Matrix (Fin d) (Fin d) ℂ := (h ^ 2 / 2) • B ^ 2
  have hPA_split : PA = PA₀ + PA₂ := by
    simp [PA, PA₀, PA₂, expPartial, Finset.sum_range_succ, Nat.factorial, add_assoc]
  have hPB_split : PB = PB₀ + PB₂ := by
    simp [PB, PB₀, PB₂, expPartial, Finset.sum_range_succ, Nat.factorial, add_assoc]
  have hPAB_eq : PAB = 1 + h • (A + B) + (h ^ 2 / 2) • (A + B) ^ 2 := by
    simp [PAB, expPartial, Finset.sum_range_succ, Nat.factorial, add_assoc]
  have hb_PA₀ : frobNorm PA₀ ≤ PA₀_b := by
    calc frobNorm (1 + (h / 2) • A)
        ≤ Real.sqrt d + |h / 2| * MA := by
          simpa [frobNorm_one_eq_sqrt, frobNorm_real_smul] using
            frobNorm_add_le (1 : Matrix (Fin d) (Fin d) ℂ) ((h / 2) • A)
      _ ≤ PA₀_b := by
          dsimp only [PA₀_b]
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          nlinarith [frobNorm_nonneg A]
  have hb_PA₂ : frobNorm PA₂ ≤ (1 / 8) * MA ^ 2 * h ^ 2 := by
    dsimp only [PA₂]
    rw [frobNorm_real_smul, abs_of_nonneg (by positivity),
      show (h / 2) ^ 2 / 2 = h ^ 2 * (1 / 8) by ring]
    calc h ^ 2 * (1 / 8) * frobNorm (A ^ 2)
        ≤ h ^ 2 * (1 / 8) * MA ^ 2 :=
          mul_le_mul_of_nonneg_left (frobNorm_pow_le A (by omega)) (by positivity)
      _ = (1 / 8) * MA ^ 2 * h ^ 2 := by ring
  have hb_PB₀ : frobNorm PB₀ ≤ PB₀_b := by
    calc frobNorm (1 + h • B) ≤ Real.sqrt d + |h| * MB := by
          simpa [frobNorm_one_eq_sqrt, frobNorm_real_smul] using
            frobNorm_add_le (1 : Matrix (Fin d) (Fin d) ℂ) (h • B)
      _ ≤ PB₀_b := add_le_add le_rfl (mul_le_of_le_one_left (frobNorm_nonneg _) habs)
  have hb_PB₂ : frobNorm PB₂ ≤ (1 / 2) * MB ^ 2 * h ^ 2 := by
    dsimp only [PB₂]
    rw [frobNorm_real_smul, abs_of_nonneg (by positivity)]
    calc h ^ 2 / 2 * frobNorm (B ^ 2)
        ≤ h ^ 2 / 2 * MB ^ 2 :=
          mul_le_mul_of_nonneg_left (frobNorm_pow_le B (by omega)) (by positivity)
      _ = (1 / 2) * MB ^ 2 * h ^ 2 := by ring
  have hb_PA : frobNorm PA ≤ PA_b := by
    rw [hPA_split]
    exact (frobNorm_add_le _ _).trans (add_le_add hb_PA₀
      (hb_PA₂.trans (mul_le_of_le_one_right (by positivity) hh2)))
  have hb_PB : frobNorm PB ≤ PB_b := by
    rw [hPB_split]
    exact (frobNorm_add_le _ _).trans (add_le_add hb_PB₀
      (hb_PB₂.trans (mul_le_of_le_one_right (by positivity) hh2)))
  have hb_EA : frobNorm EA ≤ EA_b := frobNorm_exp_smul_le habs2 A
  have hb_EB : frobNorm EB ≤ EB_b := frobNorm_exp_smul_le habs B
  have hb_RAB : frobNorm (EAB - PAB) ≤ CAB * |h| ^ 3 :=
    frobNorm_exp_sub_expPartial_le (k := 3) (by omega) habs (A + B)
  have hb_RA : frobNorm (EA - PA) ≤ CA * |h| ^ 3 := by
    have hle := frobNorm_exp_sub_expPartial_le (k := 3) (by omega) habs2 A
    have h3 : |h / 2| ^ 3 ≤ |h| ^ 3 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, div_pow]
      exact div_le_self (by positivity) (by norm_num)
    exact hle.trans (mul_le_mul_of_nonneg_left h3 hCA)
  have hb_RB : frobNorm (EB - PB) ≤ CB * |h| ^ 3 :=
    frobNorm_exp_sub_expPartial_le (k := 3) (by omega) habs B
  have hpoly_base : PA₀ * PB₀ * PA₀ + (2 : ℕ) • PA₂ + PB₂ - PAB = (h ^ 3 / 4) • (A * B * A) := by
    have hsqAB : (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by
      rw [sq, sq, sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    have hexp1 : PA₀ * PB₀ * PA₀ =
        1 + h • (A + B) + ((h / 2) ^ 2) • A ^ 2 + (h ^ 2 / 2) • (A * B + B * A) +
          (h ^ 3 / 4) • (A * B * A) := by
      dsimp only [PA₀, PB₀]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
      rw [show h * (h / 2) = h ^ 2 / 2 by ring,
        show h / 2 * (h / 2) = (h / 2) ^ 2 by ring,
        show h / 2 * h = h ^ 2 / 2 by ring,
        show h / 2 * (h ^ 2 / 2) = h ^ 3 / 4 by ring,
        ← sq A,
        show h • A = (h / 2) • A + (h / 2) • A by rw [← add_smul, add_halves]]
      abel
    have h2PA₂ : (2 : ℕ) • PA₂ = ((h / 2) ^ 2) • A ^ 2 := by
      dsimp only [PA₂]; rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]; congr 1; ring
    rw [hexp1, h2PA₂, hPAB_eq, hsqAB]
    dsimp only [PB₂]
    simp only [smul_add]
    rw [show (h ^ 2 / 2) • A ^ 2 = ((h / 2) ^ 2) • A ^ 2 + ((h / 2) ^ 2) • A ^ 2 by
      rw [← add_smul]; congr 1; ring]
    abel
  have hPA_PB_decomp : PA * PB * PA - (PA₀ * PB₀ * PA₀ + (2 : ℕ) • PA₂ + PB₂) =
      PA₂ * (PB * PA₀ - 1) + (PA₀ * PB - 1) * PA₂ + PA₂ * PB * PA₂ +
        (((h / 2) • A) * PB₂ * PA₀ + PB₂ * ((h / 2) • A)) := by
    have hmid : PA₀ * PB * PA₀ - PA₀ * PB₀ * PA₀ - PB₂ =
        ((h / 2) • A) * PB₂ * PA₀ + PB₂ * ((h / 2) • A) := by
      rw [hPB_split, Matrix.mul_add PA₀ PB₀ PB₂, Matrix.add_mul (PA₀ * PB₀) (PA₀ * PB₂) PA₀]
      have hid : PA₀ * PB₂ * PA₀ - PB₂ = ((h / 2) • A) * PB₂ * PA₀ + PB₂ * ((h / 2) • A) := by
        dsimp only [PA₀]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [← hid]; abel
    have houter : PA * PB * PA - PA₀ * PB * PA₀ - (2 : ℕ) • PA₂ =
        PA₂ * (PB * PA₀ - 1) + (PA₀ * PB - 1) * PA₂ + PA₂ * PB * PA₂ := by
      rw [hPA_split, two_nsmul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      abel
    rw [← houter, ← hmid]; abel
  have hb_PB_sub : frobNorm (h • B + PB₂) ≤ (MB + (1 / 2) * MB ^ 2) * |h| := by
    have hb2 : frobNorm PB₂ ≤ (1 / 2) * MB ^ 2 * |h| := by
      refine hb_PB₂.trans ?_
      rw [← sq_abs h, sq |h|]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg h) habs) (by positivity)
    calc frobNorm (h • B + PB₂) ≤ frobNorm (h • B) + frobNorm PB₂ := frobNorm_add_le _ _
      _ ≤ |h| * MB + (1 / 2) * MB ^ 2 * |h| := by
          rw [frobNorm_real_smul]; exact add_le_add le_rfl hb2
      _ = (MB + (1 / 2) * MB ^ 2) * |h| := by ring
  have hb_cross1 : frobNorm (PB * PA₀ - 1) ≤ cross_b * |h| := by
    have hid : PB * PA₀ - 1 = (h / 2) • A + (h • B + PB₂) * PA₀ := by
      rw [hPB_split]; dsimp only [PA₀, PB₀]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    calc frobNorm ((h / 2) • A + (h • B + PB₂) * PA₀)
        ≤ frobNorm ((h / 2) • A) + frobNorm (h • B + PB₂) * frobNorm PA₀ :=
          (frobNorm_add_le _ _).trans (add_le_add le_rfl (frobNorm_mul_le _ _))
      _ ≤ (1 / 2) * MA * |h| + (MB + (1 / 2) * MB ^ 2) * |h| * PA₀_b := by
          refine add_le_add ?_ (mul_le_mul hb_PB_sub hb_PA₀ (frobNorm_nonneg _) (by positivity))
          rw [frobNorm_real_smul, abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring_nf; rfl
      _ = cross_b * |h| := by dsimp only [cross_b]; ring
  have hb_cross2 : frobNorm (PA₀ * PB - 1) ≤ cross_b * |h| := by
    have hid : PA₀ * PB - 1 = (h / 2) • A + PA₀ * (h • B + PB₂) := by
      rw [hPB_split]; dsimp only [PA₀, PB₀]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    calc frobNorm ((h / 2) • A + PA₀ * (h • B + PB₂))
        ≤ frobNorm ((h / 2) • A) + frobNorm PA₀ * frobNorm (h • B + PB₂) :=
          (frobNorm_add_le _ _).trans (add_le_add le_rfl (frobNorm_mul_le _ _))
      _ ≤ (1 / 2) * MA * |h| + PA₀_b * ((MB + (1 / 2) * MB ^ 2) * |h|) := by
          refine add_le_add ?_ (mul_le_mul hb_PA₀ hb_PB_sub (frobNorm_nonneg _) (by positivity))
          rw [frobNorm_real_smul, abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring_nf; rfl
      _ = cross_b * |h| := by dsimp only [cross_b]; ring
  have hb_t1 : frobNorm (PA₂ * (PB * PA₀ - 1)) ≤ ((1 / 8) * MA ^ 2 * cross_b) * |h| ^ 3 :=
    (frobNorm_mul_le _ _).trans <|
      (mul_le_mul hb_PA₂ hb_cross1 (frobNorm_nonneg _) (by positivity)).trans_eq
        (by rw [← sq_abs h]; ring)
  have hb_t2 : frobNorm ((PA₀ * PB - 1) * PA₂) ≤ ((1 / 8) * MA ^ 2 * cross_b) * |h| ^ 3 :=
    (frobNorm_mul_le _ _).trans <|
      (mul_le_mul hb_cross2 hb_PA₂ (frobNorm_nonneg _) (by positivity)).trans_eq
        (by rw [← sq_abs h]; ring)
  have hb_t3 : frobNorm (PA₂ * PB * PA₂) ≤ ((1 / 64) * MA ^ 4 * PB_b) * |h| ^ 3 := by
    calc frobNorm (PA₂ * PB * PA₂)
        ≤ (frobNorm PA₂ * frobNorm PB) * frobNorm PA₂ :=
          (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _)
            (frobNorm_nonneg _))
      _ ≤ ((1 / 8) * MA ^ 2 * h ^ 2 * PB_b) * ((1 / 8) * MA ^ 2 * h ^ 2) :=
          mul_le_mul (mul_le_mul hb_PA₂ hb_PB (frobNorm_nonneg _) (by positivity)) hb_PA₂
            (frobNorm_nonneg _) (by positivity)
      _ = ((1 / 64) * MA ^ 4 * PB_b) * |h| ^ 4 := by rw [← sq_abs h]; ring
      _ ≤ ((1 / 64) * MA ^ 4 * PB_b) * |h| ^ 3 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hb_hA : frobNorm ((h / 2) • A) ≤ (1 / 2) * MA * |h| := by
    rw [frobNorm_real_smul, abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring_nf; rfl
  have hb_t4 : frobNorm (((h / 2) • A) * PB₂ * PA₀ + PB₂ * ((h / 2) • A)) ≤
      ((1 / 2) * MB ^ 2 * ((1 / 2) * MA * PA₀_b + (1 / 2) * MA)) * |h| ^ 3 := by
    have h4a : frobNorm (((h / 2) • A) * PB₂ * PA₀) ≤
        ((1 / 2) * MB ^ 2 * ((1 / 2) * MA * PA₀_b)) * |h| ^ 3 :=
      ((frobNorm_mul_le _ _).trans (mul_le_mul (frobNorm_mul_le _ _) hb_PA₀ (frobNorm_nonneg _)
        (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul hb_hA hb_PB₂ (frobNorm_nonneg _) (by positivity))
          (by positivity)).trans_eq (by rw [← sq_abs h]; ring)
    have h4b : frobNorm (PB₂ * ((h / 2) • A)) ≤ ((1 / 2) * MB ^ 2 * ((1 / 2) * MA)) * |h| ^ 3 :=
      (frobNorm_mul_le _ _).trans <|
        (mul_le_mul hb_PB₂ hb_hA (frobNorm_nonneg _) (by positivity)).trans_eq
          (by rw [← sq_abs h]; ring)
    exact (frobNorm_add_le _ _).trans ((add_le_add h4a h4b).trans_eq (by ring))
  have hb_t5 : frobNorm ((h ^ 3 / 4) • (A * B * A)) ≤ ((1 / 4) * MA * MB * MA) * |h| ^ 3 := by
    rw [frobNorm_real_smul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hABA : frobNorm (A * B * A) ≤ MA * MB * MA :=
      (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _)
        (frobNorm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hABA (by positivity)).trans_eq (by ring)
  have hb_poly : frobNorm (PAB - PA * PB * PA) ≤ K_poly * |h| ^ 3 := by
    have hdiff : PAB - PA * PB * PA =
        -((PA * PB * PA - (PA₀ * PB₀ * PA₀ + (2 : ℕ) • PA₂ + PB₂)) +
          (PA₀ * PB₀ * PA₀ + (2 : ℕ) • PA₂ + PB₂ - PAB)) := by abel
    rw [hdiff, frobNorm_neg, hPA_PB_decomp, hpoly_base]
    have h12 : frobNorm (PA₂ * (PB * PA₀ - 1) + (PA₀ * PB - 1) * PA₂) ≤
        (2 * ((1 / 8) * MA ^ 2 * cross_b)) * |h| ^ 3 :=
      (frobNorm_add_le _ _).trans ((add_le_add hb_t1 hb_t2).trans_eq (by ring))
    have h123 : frobNorm (PA₂ * (PB * PA₀ - 1) + (PA₀ * PB - 1) * PA₂ + PA₂ * PB * PA₂) ≤
        (2 * ((1 / 8) * MA ^ 2 * cross_b) + (1 / 64) * MA ^ 4 * PB_b) * |h| ^ 3 :=
      (frobNorm_add_le _ _).trans ((add_le_add h12 hb_t3).trans_eq (by ring))
    have h1234 : frobNorm (PA₂ * (PB * PA₀ - 1) + (PA₀ * PB - 1) * PA₂ + PA₂ * PB * PA₂ +
        (((h / 2) • A) * PB₂ * PA₀ + PB₂ * ((h / 2) • A))) ≤
        (2 * ((1 / 8) * MA ^ 2 * cross_b) + (1 / 64) * MA ^ 4 * PB_b +
          (1 / 2) * MB ^ 2 * ((1 / 2) * MA * PA₀_b + (1 / 2) * MA)) * |h| ^ 3 :=
      (frobNorm_add_le _ _).trans ((add_le_add h123 hb_t4).trans_eq (by ring))
    exact (frobNorm_add_le _ _).trans
      ((add_le_add h1234 hb_t5).trans_eq (by dsimp only [K_poly]; ring))
  have hmain : EAB - EA * EB * EA =
      (EAB - PAB) + (PAB - PA * PB * PA) - (EA - PA) * EB * EA - PA * (EB - PB) * EA -
        PA * PB * (EA - PA) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hb_r1 : frobNorm ((EA - PA) * EB * EA) ≤ (CA * EB_b * EA_b) * |h| ^ 3 :=
    (frobNorm_mul_le _ _).trans <|
      (mul_le_mul ((frobNorm_mul_le _ _).trans (mul_le_mul hb_RA hb_EB (frobNorm_nonneg _)
        (by positivity))) hb_EA (frobNorm_nonneg _) (by positivity)).trans_eq (by ring)
  have hb_r2 : frobNorm (PA * (EB - PB) * EA) ≤ (PA_b * CB * EA_b) * |h| ^ 3 :=
    (frobNorm_mul_le _ _).trans <|
      (mul_le_mul ((frobNorm_mul_le _ _).trans (mul_le_mul hb_PA hb_RB (frobNorm_nonneg _)
        (by positivity))) hb_EA (frobNorm_nonneg _) (by positivity)).trans_eq (by ring)
  have hb_r3 : frobNorm (PA * PB * (EA - PA)) ≤ (PA_b * PB_b * CA) * |h| ^ 3 :=
    (frobNorm_mul_le _ _).trans <|
      (mul_le_mul ((frobNorm_mul_le _ _).trans (mul_le_mul hb_PA hb_PB (frobNorm_nonneg _)
        (by positivity))) hb_RA (frobNorm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hmain]
  have hs4 : frobNorm ((EAB - PAB) + (PAB - PA * PB * PA)) ≤ (CAB + K_poly) * |h| ^ 3 :=
    (frobNorm_add_le (EAB - PAB) (PAB - PA * PB * PA)).trans
      ((add_le_add hb_RAB hb_poly).trans_eq (by ring))
  have hs3 : frobNorm ((EAB - PAB) + (PAB - PA * PB * PA) - (EA - PA) * EB * EA) ≤
      (CAB + K_poly + CA * EB_b * EA_b) * |h| ^ 3 :=
    (frobNorm_sub_le_add' ((EAB - PAB) + (PAB - PA * PB * PA))
      ((EA - PA) * EB * EA)).trans ((add_le_add hs4 hb_r1).trans_eq (by ring))
  have hs2 : frobNorm ((EAB - PAB) + (PAB - PA * PB * PA) - (EA - PA) * EB * EA -
        PA * (EB - PB) * EA) ≤
      (CAB + K_poly + CA * EB_b * EA_b + PA_b * CB * EA_b) * |h| ^ 3 :=
    (frobNorm_sub_le_add' _ (PA * (EB - PB) * EA)).trans
      ((add_le_add hs3 hb_r2).trans_eq (by ring))
  exact (frobNorm_sub_le_add' _ (PA * PB * (EA - PA))).trans
    ((add_le_add hs2 hb_r3).trans_eq (by dsimp only [C]; ring))

/-- Second-order `O(h^2)` Strang splitting corollary (`main.tex:732–733`). -/
theorem frobNorm_exp_add_sub_strang_sq_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (-1 : ℝ) 1,
      frobNorm (NormedSpace.exp (h • (A + B)) -
        NormedSpace.exp ((h / 2) • A) * NormedSpace.exp (h • B) *
          NormedSpace.exp ((h / 2) • A)) ≤ C * h ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := frobNorm_exp_add_sub_strang_le A B
  refine ⟨C, hC, fun h hh ↦ (hbd h hh).trans ?_⟩
  have habs : |h| ≤ 1 := abs_le.2 hh
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg h) habs) hC

private lemma opNorm_real_smul {d : ℕ} (r : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (r • M) = |r| * opNorm M := by
  rw [opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in rw [norm_smul r M, Real.norm_eq_abs]

private lemma opNorm_pow_le {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    opNorm (M ^ k) ≤ opNorm M ^ k := by
  rw [opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in exact norm_pow_le M k

private lemma opNorm_exp_le {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (NormedSpace.exp M) ≤ Real.exp (opNorm M) := by
  rw [opNorm_eq_norm, opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in
  · rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ]
    refine tsum_of_norm_bounded (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖M‖) fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le M k) (by positivity)

private lemma opNorm_pow_le_exp_of_le {d : ℕ} [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ}
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (hU : opNorm U ≤ Real.exp ((n : ℝ)⁻¹ * r)) :
    opNorm (U ^ k) ≤ Real.exp r := by
  have h1 : opNorm (U ^ k) ≤ opNorm U ^ k := opNorm_pow_le U k
  have h2 : opNorm U ^ k ≤ (Real.exp ((n : ℝ)⁻¹ * r)) ^ k :=
    pow_le_pow_left₀ (opNorm_nonneg U) hU k
  rw [← Real.exp_nat_mul] at h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkn : (k : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hn_pos]
    exact Nat.cast_le.mpr hk
  have h3 : Real.exp ((k : ℝ) * ((n : ℝ)⁻¹ * r)) ≤ Real.exp r := by
    rw [Real.exp_le_exp, ← mul_assoc]
    exact mul_le_of_le_one_left hr hkn
  exact h1.trans (h2.trans h3)

private lemma pow_sub_pow_eq_sum {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    X ^ n - Y ^ n = ∑ k ∈ Finset.range n, X ^ k * (X - Y) * Y ^ (n - 1 - k) := by
  let f : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦ X ^ k * Y ^ (n - k)
  have htel : ∑ k ∈ Finset.range n, (f (k + 1) - f k) = X ^ n - Y ^ n := by
    rw [Finset.sum_range_sub f n]
    simp [f]
  rw [← htel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hsub : n - k = (n - 1 - k) + 1 := by omega
  dsimp only [f]
  rw [show n - (k + 1) = n - 1 - k by omega, pow_succ X k, hsub, pow_succ' Y (n - 1 - k)]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Lie–Trotter product formula (`main.tex:720–722`): for any square matrices `A, B`,
`\lim_{n \to \infty} (\exp(A / n) \exp(B / n))^n = \exp(A + B)` in the Frobenius norm. -/
theorem tendsto_lieTrotter_pow_exp {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    open scoped Matrix.Norms.Frobenius in
    Tendsto
      (fun n : ℕ ↦
        (NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  by_cases hd : d = 0
  · subst hd
    have hconst : ∀ n : ℕ,
        (NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n =
          NormedSpace.exp (A + B) := fun _ ↦ Subsingleton.elim _ _
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have : NeZero d := ⟨hd⟩
    obtain ⟨C, _, hbd⟩ := frobNorm_exp_add_sub_lieTrotter_le A B
    let M : ℝ := Real.exp (opNorm (A + B)) * Real.exp (opNorm A + opNorm B)
    have hlim : Tendsto (fun n : ℕ ↦ (M * C) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M * C)
    open scoped Matrix.Norms.Frobenius in
    · refine tendsto_iff_dist_tendsto_zero.2 ?_
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
      rw [eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℕ) < n := hn
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hh_mem : (n : ℝ)⁻¹ ∈ Icc (-1 : ℝ) 1 := by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact ⟨by linarith [hn_real_pos, inv_pos.mpr hn_real_pos], inv_le_one_of_one_le₀ h1⟩
      let X : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp ((n : ℝ)⁻¹ • (A + B))
      let Y : Matrix (Fin d) (Fin d) ℂ :=
        NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)
      have hX_pow : X ^ n = NormedSpace.exp (A + B) := by
        dsimp only [X]
        rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          mul_inv_cancel₀ hn_real_pos.ne', one_smul]
      have hdist : dist (Y ^ n) (NormedSpace.exp (A + B)) = frobNorm (X ^ n - Y ^ n) := by
        rw [dist_eq_norm, ← frobNorm_eq_norm, frobNorm_sub_rev, hX_pow]
      rw [hdist, pow_sub_pow_eq_sum X Y n]
      have hX_op : opNorm X ≤ Real.exp ((n : ℝ)⁻¹ * opNorm (A + B)) := by
        dsimp only [X]
        refine (opNorm_exp_le _).trans_eq ?_
        rw [opNorm_real_smul, abs_of_nonneg (by positivity)]
      have hY_op : opNorm Y ≤ Real.exp ((n : ℝ)⁻¹ * (opNorm A + opNorm B)) := by
        dsimp only [Y]
        calc opNorm (NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B))
            ≤ opNorm (NormedSpace.exp ((n : ℝ)⁻¹ • A)) *
                opNorm (NormedSpace.exp ((n : ℝ)⁻¹ • B)) := opNorm_mul_le _ _
          _ ≤ Real.exp (opNorm ((n : ℝ)⁻¹ • A)) * Real.exp (opNorm ((n : ℝ)⁻¹ • B)) :=
              mul_le_mul (opNorm_exp_le _) (opNorm_exp_le _) (opNorm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp ((n : ℝ)⁻¹ * opNorm A) * Real.exp ((n : ℝ)⁻¹ * opNorm B) := by
              rw [opNorm_real_smul, opNorm_real_smul, abs_of_nonneg (by positivity)]
          _ = Real.exp ((n : ℝ)⁻¹ * (opNorm A + opNorm B)) := by
              rw [← Real.exp_add, mul_add]
      have hdiff : frobNorm (X - Y) ≤ C * ((n : ℝ)⁻¹) ^ 2 := hbd (n : ℝ)⁻¹ hh_mem
      have hterm : ∀ k ∈ Finset.range n,
          frobNorm (X ^ k * (X - Y) * Y ^ (n - 1 - k)) ≤ (M * C) * ((n : ℝ)⁻¹) ^ 2 := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hXk : opNorm (X ^ k) ≤ Real.exp (opNorm (A + B)) :=
          opNorm_pow_le_exp_of_le hn_pos hkn.le (opNorm_nonneg _) hX_op
        have hYk : opNorm (Y ^ (n - 1 - k)) ≤ Real.exp (opNorm A + opNorm B) :=
          opNorm_pow_le_exp_of_le hn_pos (by omega)
            (add_nonneg (opNorm_nonneg _) (opNorm_nonneg _)) hY_op
        calc frobNorm (X ^ k * (X - Y) * Y ^ (n - 1 - k))
            ≤ frobNorm (X ^ k * (X - Y)) * opNorm (Y ^ (n - 1 - k)) :=
              frobNorm_mul_le_frobNorm_mul_opNorm _ _
          _ ≤ (opNorm (X ^ k) * frobNorm (X - Y)) * opNorm (Y ^ (n - 1 - k)) :=
              mul_le_mul_of_nonneg_right (frobNorm_mul_le_opNorm_mul_frobNorm _ _)
                (opNorm_nonneg _)
          _ ≤ (Real.exp (opNorm (A + B)) * (C * ((n : ℝ)⁻¹) ^ 2)) *
                Real.exp (opNorm A + opNorm B) :=
              mul_le_mul
                (mul_le_mul hXk hdiff (frobNorm_nonneg _) (Real.exp_pos _).le)
                hYk (opNorm_nonneg _) (by positivity)
          _ = (M * C) * ((n : ℝ)⁻¹) ^ 2 := by dsimp only [M]; ring
      calc frobNorm (∑ k ∈ Finset.range n, X ^ k * (X - Y) * Y ^ (n - 1 - k))
          ≤ ∑ _k ∈ Finset.range n, (M * C) * ((n : ℝ)⁻¹) ^ 2 :=
            (frobNorm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (M * C) * (n : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
            calc (n : ℝ) * (M * C * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹))
                = (M * C) * (((n : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹) := by ring
              _ = (M * C) * (n : ℝ)⁻¹ := by rw [mul_inv_cancel₀ hn_real_pos.ne', one_mul]

end DiscretizationContext

end Papers.arxiv_2110_12366
