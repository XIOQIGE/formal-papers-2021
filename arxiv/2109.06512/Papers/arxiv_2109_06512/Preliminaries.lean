module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. I. Suleimanov, A. M. Shavlukov,
   "Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries
   equation", arXiv:2109.06512 (v1), https://arxiv.org/abs/2109.06512, DOI:
   https://doi.org/10.13108/2021-13-2-99. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Preliminaries: Limiting Passages, KdV Symmetries, and Garifullin Systems

This module formalizes the introductory differential-difference and partial differential equations,
integrable transformations, Korteweg–de Vries (KdV) symmetries, and fifth-order / Garifullin ODE
systems from Sections 1 and 3 of B. I. Suleimanov and A. M. Shavlukov,
*Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries equation*
(`arXiv:2109.06512v1`), under standard Lean axioms.

## Main declarations

* Partial derivative operators `dt`, `dx`, `dxx`, `dxxx`, `dxxxx`, `dxxxxx` for real-valued maps
  `u : ℝ → ℝ → ℝ` and `dtC`, `dxC`, `dxxC` for complex-valued maps `q : ℝ → ℝ → ℂ`.
* Lattice chains and dispersionless equations: `IsVolterraChainSol`, `IsTodaChainSol`,
  `IsSmallDispKdVSol`, `IsHopfSol`, `isHopfSol_of_implicit`, and `exists_isHopfSol_of_implicit`.
* Burgers and heat equations with the Cole–Hopf transformation: `IsBurgersSol`, `IsHeatSol`, and
  `isBurgersSol_coleHopf`.
* Semiclassical NLS, Madelung system, dispersionless hydrodynamic system, and hodograph
  transformation: `IsSemiclassicalNLSSol`, `IsMadelungSystemSol`, `isSemiclassicalNLSSol_madelung`,
  `isMadelungSystemSol_of_nls`, `IsDispersionlessMadelungSol`, `IsHydrodynamicSystemSol`,
  `isHydrodynamicSystemSol_of_madelung`, `IsHodographLinearSol`,
  `isHydrodynamicSystemSol_of_hodograph`, and `isHodographLinearSol_of_hydrodynamic`.
* KP, KdV, higher Painlevé I analogue, and KdV symmetries: `IsKPSol`, `IsKdVSol`,
  `higherPainleveILHS`, `IsHigherPainleveISol`, `kdvGalileanSymm`, `kdvFifthOrderSymm`,
  `IsLinearizedKdVSol`, `deriv_higherPainleveILHS_eq`, `isLinearizedKdVSol_galileanSymm`,
  `isLinearizedKdVSol_fifthOrderSymm`, `kdvDilatationSymm`,
  `hasDerivAt_scaling_eq_kdvDilatationSymm`, `isLinearizedKdVSol_dilatationSymm`,
  `IsFifthOrderSymmODESol`, `IsGarifullinSystemPlusSol`, and `IsGarifullinSystemMinusSol`.
* Explicit non-vacuity and sanity-check witnesses across the lattice, PDE, and ODE predicates.

## Source correspondence & typographical notes

* Source line 51 of `main.tex` prints a typographical duplicate
  `z_{n+1} - z_n` in the second exponential term of the Toda lattice; `IsTodaChainSol` uses the
  standard Toda exponent `z_n - z_{n-1}` in the second term.
* Source line 83 prints a stray trailing `= 0` at the end of the semiclassical nonlinear
  Schrödinger equation `-i \varepsilon q'_t = \varepsilon^2 q''_{xx} + 2 \delta |q|^2 q`;
  `IsSemiclassicalNLSSol` uses the standard single-equality equation.
-/

@[expose] public section

namespace Papers.arxiv_2109_06512

open Filter Set
open scoped ContDiff Topology

/-! ### Partial derivative operators and mixed-partial helpers -/

/-- First partial derivative `∂ₜ u(t, x)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def dt (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun τ ↦ u τ x) t
theorem dt_def (u : ℝ → ℝ → ℝ) (t x : ℝ) : dt u t x = deriv (fun τ ↦ u τ x) t := rfl
@[simp] theorem dt_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) : dt u t x = deriv (fun τ ↦ u τ x) t := rfl

/-- First spatial derivative `∂ₓ u(t, x)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def dx (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (u t) x
theorem dx_def (u : ℝ → ℝ → ℝ) (t x : ℝ) : dx u t x = deriv (u t) x := rfl
@[simp] theorem dx_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) : dx u t x = deriv (u t) x := rfl

/-- Second spatial derivative `∂ₓ² u(t, x)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def dxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := iteratedDeriv 2 (u t) x
theorem dxx_def (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxx u t x = iteratedDeriv 2 (u t) x := rfl
@[simp] theorem dxx_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxx u t x = iteratedDeriv 2 (u t) x := rfl

/-- Third spatial derivative `∂ₓ³ u(t, x)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def dxxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := iteratedDeriv 3 (u t) x
theorem dxxx_def (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxxx u t x = iteratedDeriv 3 (u t) x := rfl
@[simp] theorem dxxx_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxxx u t x = iteratedDeriv 3 (u t) x := rfl

/-- Fourth spatial derivative `∂ₓ⁴ u(t, x)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def dxxxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := iteratedDeriv 4 (u t) x
theorem dxxxx_def (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxxxx u t x = iteratedDeriv 4 (u t) x := rfl
@[simp] theorem dxxxx_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxxxx u t x = iteratedDeriv 4 (u t) x := rfl

/-- Fifth spatial derivative `∂ₓ⁵ u(t, x)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def dxxxxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := iteratedDeriv 5 (u t) x
theorem dxxxxx_def (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxxxxx u t x = iteratedDeriv 5 (u t) x := rfl
@[simp] theorem dxxxxx_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    dxxxxx u t x = iteratedDeriv 5 (u t) x := rfl

/-- First partial time derivative `∂ₜ q(t, x)` of `q : ℝ → ℝ → ℂ`. -/
noncomputable def dtC (q : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ := deriv (fun τ ↦ q τ x) t
theorem dtC_def (q : ℝ → ℝ → ℂ) (t x : ℝ) : dtC q t x = deriv (fun τ ↦ q τ x) t := rfl
@[simp] theorem dtC_apply (q : ℝ → ℝ → ℂ) (t x : ℝ) : dtC q t x = deriv (fun τ ↦ q τ x) t := rfl

/-- First spatial derivative `∂ₓ q(t, x)` of `q : ℝ → ℝ → ℂ`. -/
noncomputable def dxC (q : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ := deriv (q t) x
theorem dxC_def (q : ℝ → ℝ → ℂ) (t x : ℝ) : dxC q t x = deriv (q t) x := rfl
@[simp] theorem dxC_apply (q : ℝ → ℝ → ℂ) (t x : ℝ) : dxC q t x = deriv (q t) x := rfl

/-- Second spatial derivative `∂ₓ² q(t, x)` of `q : ℝ → ℝ → ℂ`. -/
noncomputable def dxxC (q : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ := iteratedDeriv 2 (q t) x
theorem dxxC_def (q : ℝ → ℝ → ℂ) (t x : ℝ) : dxxC q t x = iteratedDeriv 2 (q t) x := rfl
@[simp] theorem dxxC_apply (q : ℝ → ℝ → ℂ) (t x : ℝ) : dxxC q t x = iteratedDeriv 2 (q t) x := rfl

theorem dxx_eq_deriv_dx (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxx u t x = deriv (dx u t) x := by
  rw [dxx_apply, iteratedDeriv_succ, iteratedDeriv_one (f := u t)]; rfl
theorem dxxx_eq_deriv_dxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxxx u t x = deriv (dxx u t) x := by
  rw [dxxx_apply, iteratedDeriv_succ]; rfl
theorem dxxxx_eq_deriv_dxxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxxxx u t x = deriv (dxxx u t) x := by
  rw [dxxxx_apply, iteratedDeriv_succ]; rfl
theorem dxxxxx_eq_deriv_dxxxx (u : ℝ → ℝ → ℝ) (t x : ℝ) : dxxxxx u t x = deriv (dxxxx u t) x := by
  rw [dxxxxx_apply, iteratedDeriv_succ]; rfl
theorem dxxC_eq_deriv_dxC (q : ℝ → ℝ → ℂ) (t x : ℝ) : dxxC q t x = deriv (dxC q t) x := by
  rw [dxxC_apply, iteratedDeriv_succ, iteratedDeriv_one (f := q t)]; rfl

section CalculusHelpers
private lemma contDiffAt_slice_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {u : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ n (Function.uncurry u) U) {t x : ℝ} (hp : (t, x) ∈ U) :
    ContDiffAt ℝ n (u t) x :=
  (hu.contDiffAt (hU.mem_nhds hp)).comp x (contDiffAt_const.prodMk contDiffAt_id)
private lemma hasDerivAt_dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {u : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ n (Function.uncurry u) U) {t x : ℝ} (hp : (t, x) ∈ U) :
    HasDerivAt (fun τ ↦ u τ x) (deriv (fun τ ↦ u τ x) t) t := by
  simpa [Function.comp_def] using (((hu.contDiffAt (hU.mem_nhds hp)).comp t
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by intro h0; subst h0; exact absurd hn (by norm_num))).hasDerivAt
private lemma hasDerivAt_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {u : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ n (Function.uncurry u) U) {t x : ℝ} (hp : (t, x) ∈ U) :
    HasDerivAt (u t) (deriv (u t) x) x :=
  ((contDiffAt_slice_right hU hu hp).differentiableAt
    (by intro h0; subst h0; exact absurd hn (by norm_num))).hasDerivAt
private lemma nhds_slice_right {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t x : ℝ} (hp : (t, x) ∈ U) :
    ∀ᶠ y in 𝓝 x, (t, y) ∈ U :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
private lemma nhds_slice_left {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t x : ℝ} (hp : (t, x) ∈ U) :
    ∀ᶠ τ in 𝓝 t, (τ, x) ∈ U :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
private lemma contDiffOn_uncurry_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k m : ℕ) {u : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ (m + k : ℕ) (Function.uncurry u) U) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ iteratedDeriv k (u p.1) p.2) U := by
  induction k generalizing m with
  | zero =>
      change ContDiffOn ℝ m (Function.uncurry fun t x ↦ iteratedDeriv 0 (u t) x) U
      simp only [iteratedDeriv_zero]; exact hu.of_le (Nat.cast_le.mpr (Nat.le_add_right m 0))
  | succ k ih =>
      have hk := ih (m + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu)
      intro p hp
      have hfd := (hk.contDiffAt (hU.mem_nhds hp)).fderiv_snd_apply
        (m := (m : ℕ∞ω)) (by norm_cast) (1 : ℝ)
      exact (by simpa only [iteratedDeriv_succ, fderiv_apply_one_eq_deriv] using hfd :
        ContDiffAt ℝ m (fun r : ℝ × ℝ ↦ iteratedDeriv (k + 1) (u r.1) r.2) p).contDiffWithinAt
private theorem mixed_partial_comm_of_isSymm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) U) {t x : ℝ} (hp : (t, x) ∈ U) :
    deriv (fun τ ↦ deriv (u τ) x) t = deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x := by
  let g := Function.uncurry u; have hg := hu.contDiffAt (hU.mem_nhds hp)
  have hD := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdiff := (hu.differentiableOn (by norm_num)).eventually_differentiableAt (hU.mem_nhds hp)
  have hfst : (fun τ ↦ deriv (u τ) x) =ᶠ[𝓝 t] fun τ ↦ fderiv ℝ g (τ, x) (0, 1) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hdiff]
      with τ hτ; exact (TauCeti.hasDerivAt_timeSlice_uncurry hτ).deriv
  have hsnd : (fun y ↦ deriv (fun τ ↦ u τ y) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g (t, y) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hdiff]
      with y hy; exact (TauCeti.hasDerivAt_parameterCurve_uncurry hy).deriv
  have hd1 : HasDerivAt (fun τ ↦ fderiv ℝ g (τ, x) (0, 1))
      (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, 1)) t := by
    simpa [ContinuousLinearMap.inl_apply] using ((hD.hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left t x)).clm_apply (hasFDerivAt_const (0, 1) t)).hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ fderiv ℝ g (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ g) (t, x) (0, 1) (1, 0)) x := by
    simpa [ContinuousLinearMap.inr_apply] using ((hD.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).clm_apply (hasFDerivAt_const (1, 0) x)).hasDerivAt
  rw [hfst.deriv_eq, hsnd.deriv_eq, hd1.deriv, hd2.deriv]
  exact (hg.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
private lemma dt_iteratedDeriv_eq_iteratedDeriv_dt (k : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry u) U) {t x : ℝ}
    (hp : (t, x) ∈ U) :
    dt (fun τ y ↦ iteratedDeriv k (u τ) y) t x = iteratedDeriv k (dt u t) x := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
      let v : ℝ → ℝ → ℝ := fun τ y ↦ iteratedDeriv k (u τ) y
      have hv2 : ContDiffOn ℝ 2 (Function.uncurry v) U := by
        change ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ iteratedDeriv k (u p.1) p.2) U
        exact contDiffOn_uncurry_iteratedDeriv k 2 hU (hu.of_le (Nat.cast_le.mpr (by omega)))
      have hev : (fun y ↦ deriv (fun τ ↦ v τ y) t) =ᶠ[𝓝 x] iteratedDeriv k (dt u t) := by
        filter_upwards [nhds_slice_right hU hp] with y hy
        exact ih (hu.of_le (Nat.cast_le.mpr (by omega))) hy
      rw [show dt (fun τ y ↦ iteratedDeriv (k + 1) (u τ) y) t x =
          deriv (fun τ ↦ deriv (v τ) x) t by simp only [dt_apply, iteratedDeriv_succ, v],
        mixed_partial_comm_of_isSymm hU hv2 hp, iteratedDeriv_succ, hev.deriv_eq]
private lemma iteratedDeriv_comp_iteratedDeriv (k m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (iteratedDeriv m f) x = iteratedDeriv (m + k) f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ, show m + (k + 1) = m + k + 1 by omega, iteratedDeriv_succ]
      congr 1; ext y; exact ih y
private lemma iteratedDeriv_slice_contDiffAt {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {N k : ℕ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hk : k ≤ N)
    {t x : ℝ} (hp : (t, x) ∈ U) :
    ContDiffAt ℝ ((N - k : ℕ) : ℕ∞ω) (fun y ↦ iteratedDeriv k (u t) y) x :=
  ((contDiffOn_uncurry_iteratedDeriv k (N - k) hU
    (hu.of_le (Nat.cast_le.mpr (by omega)))).contDiffAt (hU.mem_nhds hp)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
private lemma deriv_mul_of_contDiffAt {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    deriv (fun y ↦ f y * g y) x = f x * deriv g x + deriv f x * g x :=
  ((hf.differentiableAt one_ne_zero).hasDerivAt.fun_mul
    (hg.differentiableAt one_ne_zero).hasDerivAt).deriv.trans (by ring)
private lemma iteratedDeriv_one_mul {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x)
    (hg : ContDiffAt ℝ 1 g x) : iteratedDeriv 1 (fun y ↦ f y * g y) x = f x * deriv g x +
      deriv f x * g x := by rw [iteratedDeriv_one]; exact deriv_mul_of_contDiffAt hf hg
private lemma iteratedDeriv_two_mul {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : iteratedDeriv 2 (fun y ↦ f y * g y) x =
      f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x + iteratedDeriv 2 f x * g x := by
  rw [show (fun y ↦ f y * g y) = f * g from rfl, iteratedDeriv_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one]; norm_num
private lemma iteratedDeriv_three_mul {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x)
    (hg : ContDiffAt ℝ 3 g x) : iteratedDeriv 3 (fun y ↦ f y * g y) x = f x * iteratedDeriv 3 g x +
      3 * deriv f x * iteratedDeriv 2 g x + 3 * iteratedDeriv 2 f x * deriv g x +
      iteratedDeriv 3 f x * g x := by
  rw [show (fun y ↦ f y * g y) = f * g from rfl, iteratedDeriv_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one]; norm_num
private lemma iteratedDeriv_five_mul {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 5 f x)
    (hg : ContDiffAt ℝ 5 g x) : iteratedDeriv 5 (fun y ↦ f y * g y) x =
      f x * iteratedDeriv 5 g x + 5 * deriv f x * iteratedDeriv 4 g x +
        10 * iteratedDeriv 2 f x * iteratedDeriv 3 g x + 10 * iteratedDeriv 3 f x *
        iteratedDeriv 2 g x + 5 * iteratedDeriv 4 f x * deriv g x + iteratedDeriv 5 f x * g x := by
  rw [show (fun y ↦ f y * g y) = f * g from rfl, iteratedDeriv_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, show Nat.choose 5 2 = 10 by decide,
    show Nat.choose 5 3 = 10 by decide, show Nat.choose 5 4 = 5 by decide]; norm_num
private lemma hasDerivAt_dt_const_mul {c : ℝ} {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : HasDerivAt (fun τ ↦ f τ x) (dt f t x) t) :
    HasDerivAt (fun τ ↦ c * f τ x) (c * dt f t x) t := by
  simpa using (hasDerivAt_const t c).fun_mul hf
private lemma hasDerivAt_dx_const_mul {c : ℝ} {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : HasDerivAt (f t) (dx f t x) x) :
    HasDerivAt (fun y ↦ c * f t y) (c * dx f t x) x := by
  simpa using (hasDerivAt_const x c).fun_mul hf
end CalculusHelpers

/-! ### Section 1: Lattice chains, small-dispersion KdV, and Hopf equation -/

/-- Solution predicate for the Volterra chain `(cₙ)'ₜ = cₙ (cₙ₊₁ - cₙ₋₁)` on open `I`. -/
def IsVolterraChainSol (c : ℤ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ ∀ n : ℤ, ∀ t ∈ I, deriv (c n) t = c n t * (c (n + 1) t - c (n - 1) t)
theorem isVolterraChainSol_def (c : ℤ → ℝ → ℝ) (I : Set ℝ) :
    IsVolterraChainSol c I ↔
      IsOpen I ∧ ∀ n : ℤ, ∀ t ∈ I, deriv (c n) t = c n t * (c (n + 1) t - c (n - 1) t) := Iff.rfl

/-- Solution predicate for the Toda chain `(zₙ)''ₜₜ = exp(zₙ₊₁ - zₙ) - exp(zₙ - zₙ₋₁)` on `I`. -/
def IsTodaChainSol (z : ℤ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ ∀ n : ℤ, ∀ t ∈ I,
    deriv (deriv (z n)) t = Real.exp (z (n + 1) t - z n t) - Real.exp (z n t - z (n - 1) t)
theorem isTodaChainSol_def (z : ℤ → ℝ → ℝ) (I : Set ℝ) :
    IsTodaChainSol z I ↔ IsOpen I ∧ ∀ n : ℤ, ∀ t ∈ I,
      deriv (deriv (z n)) t = Real.exp (z (n + 1) t - z n t) - Real.exp (z n t - z (n - 1) t) :=
  Iff.rfl

/-- Solution predicate for the small-dispersion KdV equation `uₜ + u uₓ + ε² uₓₓₓ = 0` on `U`. -/
def IsSmallDispKdVSol (ε : ℝ) (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 (Function.uncurry u) U ∧
    ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 + ε ^ 2 * dxxx u p.1 p.2 = 0
theorem isSmallDispKdVSol_def (ε : ℝ) (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsSmallDispKdVSol ε u U ↔ IsOpen U ∧ ContDiffOn ℝ 3 (Function.uncurry u) U ∧
      ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 + ε ^ 2 * dxxx u p.1 p.2 = 0 := Iff.rfl

/-- Solution predicate for the inviscid Burgers (Hopf) equation `uₜ + u uₓ = 0` on `U`. -/
def IsHopfSol (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 (Function.uncurry u) U ∧
    ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 = 0
theorem isHopfSol_def (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsHopfSol u U ↔ IsOpen U ∧ ContDiffOn ℝ 1 (Function.uncurry u) U ∧
      ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 = 0 := Iff.rfl

/-- Any `C¹` function `u` implicitly satisfying `x - t u(t, x) = F (u(t, x))` on an open set `U`
where `t + F'(u(t, x)) ≠ 0` solves the Hopf equation on `U`. -/
theorem isHopfSol_of_implicit {u : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 (Function.uncurry u) U) (hF : ContDiff ℝ 1 F)
    (himp : ∀ p ∈ U, p.2 - p.1 * u p.1 p.2 = F (u p.1 p.2))
    (hnondeg : ∀ p ∈ U, p.1 + deriv F (u p.1 p.2) ≠ 0) :
    IsHopfSol u U := by
  refine ⟨hU, hu, fun ⟨t, x⟩ hp ↦ ?_⟩
  have hdt := hasDerivAt_dt le_rfl hU hu hp
  have hdx := hasDerivAt_dx le_rfl hU hu hp
  have hdF := (hF.differentiable one_ne_zero (u t x)).hasDerivAt
  have hd_lhs_t : HasDerivAt (fun τ ↦ x - τ * u τ x) (-(u t x + t * dt u t x)) t :=
    ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).fun_mul hdt)).congr_deriv
      (by rw [dt_apply]; ring)
  have heq_t := (hd_lhs_t.congr_of_eventuallyEq
    (by filter_upwards [nhds_slice_left hU hp] with τ hτ; exact (himp (τ, x) hτ).symm)).unique
    (hdF.comp t hdt)
  have hd_lhs_x : HasDerivAt (fun y ↦ y - t * u t y) (1 - t * dx u t x) x :=
    ((hasDerivAt_id' x).fun_sub ((hasDerivAt_const x t).fun_mul hdx)).congr_deriv
      (by rw [dx_apply]; ring)
  have heq_x := (hd_lhs_x.congr_of_eventuallyEq
    (by filter_upwards [nhds_slice_right hU hp] with y hy; exact (himp (t, y) hy).symm)).unique
    (hdF.comp x hdx)
  rw [← dt_apply u t x] at heq_t; rw [← dx_apply u t x] at heq_x
  exact (mul_eq_zero.mp (by linear_combination -heq_t - u t x * heq_x :
    (t + deriv F (u t x)) * (dt u t x + u t x * dx u t x) = 0)).resolve_left (hnondeg (t, x) hp)

/-- Local existence of a `C¹` Hopf solution from the implicit equation `x - t u = F (u)` around a
nondegenerate point `(t₀, x₀, u₀)` with `t₀ + F'(u₀) ≠ 0`. -/
theorem exists_isHopfSol_of_implicit {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (t₀ x₀ u₀ : ℝ)
    (hpt : x₀ - t₀ * u₀ = F u₀) (hnondeg : t₀ + deriv F u₀ ≠ 0) :
    ∃ (U : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ),
      IsOpen U ∧ (t₀, x₀) ∈ U ∧ u t₀ x₀ = u₀ ∧
      (∀ p ∈ U, p.2 - p.1 * u p.1 p.2 = F (u p.1 p.2)) ∧ IsHopfSol u U := by
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.2 - q.1.1 * q.2 - F q.2
  have hG : ContDiffOn ℝ 1 G Set.univ :=
    ((contDiff_fst.snd.sub (contDiff_fst.fst.mul contDiff_snd)).sub
      (hF.comp contDiff_snd)).contDiffOn
  have hG0 : G ((t₀, x₀), u₀) = 0 := by simp only [G]; linarith [hpt]
  let c : ℝ := -(t₀ + deriv F u₀)
  have hc : c ≠ 0 := neg_ne_zero.mpr hnondeg
  have hdG : HasFDerivAt (fun v : ℝ ↦ G ((t₀, x₀), v)) (c • ContinuousLinearMap.id ℝ ℝ) u₀ := by
    have hd1 : HasDerivAt (fun v : ℝ ↦ x₀ - t₀ * v - F v) c u₀ :=
      (((hasDerivAt_const u₀ x₀).fun_sub ((hasDerivAt_const u₀ t₀).fun_mul
        (hasDerivAt_id' u₀))).fun_sub (hF.differentiable one_ne_zero u₀).hasDerivAt).congr_deriv
          (by simp [c]; ring)
    rw [show c • ContinuousLinearMap.id ℝ ℝ = (1 : ℝ →L[ℝ] ℝ).smulRight c from
      ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]]
    exact hd1.hasFDerivAt
  have hslice := ((hG.contDiffAt (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt
    one_ne_zero).hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right (t₀, x₀) u₀) |>.unique hdG
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ c * v, map_add' := mul_add c,
      map_smul' := fun a b ↦ by simp [mul_left_comm], invFun := fun v ↦ c⁻¹ * v,
      left_inv := fun v ↦ by simp [hc], right_inv := fun v ↦ by simp [hc],
      continuous_toFun := continuous_const_mul c, continuous_invFun := continuous_const_mul c⁻¹ }
  have hi : (fderiv ℝ G ((t₀, x₀), u₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨e, by rw [hslice]; exact ContinuousLinearMap.ext fun v ↦ by simp [e, smul_eq_mul]⟩
  obtain ⟨U₀, hU₀, hmem₀, hψ⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG isOpen_univ (mem_univ _) one_ne_zero hi
  let hAt := hG.contDiffAt (isOpen_univ.mem_nhds (mem_univ ((t₀, x₀), u₀)))
  let ψ : ℝ × ℝ → ℝ := hAt.implicitFunction one_ne_zero hi
  have hψ_self : ψ (t₀, x₀) = u₀ := hAt.implicitFunction_apply_self one_ne_zero hi
  have hψ_imp : ∀ᶠ p in 𝓝 (t₀, x₀), p.2 - p.1 * ψ p = F (ψ p) := by
    filter_upwards [hAt.eventually_apply_implicitFunction one_ne_zero hi] with p hp
    simpa [G, sub_eq_zero] using hp.trans hG0
  have hnondeg_ev : ∀ᶠ p in 𝓝 (t₀, x₀), p.1 + deriv F (ψ p) ≠ 0 :=
    (continuousAt_fst.add ((hF.continuous_deriv (by norm_num)).continuousAt.comp
      (hψ.contDiffAt (hU₀.mem_nhds hmem₀)).continuousAt)).eventually_ne
        (by change t₀ + deriv F (ψ (t₀, x₀)) ≠ 0; rwa [hψ_self])
  obtain ⟨W₁, hW₁U, hW₁open, hW₁mem⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hU₀.mem_nhds hmem₀) (Filter.inter_mem hψ_imp hnondeg_ev))
  exact ⟨W₁, fun t x ↦ ψ (t, x), hW₁open, hW₁mem, hψ_self, fun p hp ↦ (hW₁U hp).2.1,
    isHopfSol_of_implicit hW₁open (hψ.mono fun p hp ↦ (hW₁U hp).1) hF
      (fun p hp ↦ (hW₁U hp).2.1) (fun p hp ↦ (hW₁U hp).2.2)⟩

/-! ### Section 1 (continued): Burgers equation, heat equation, and Cole–Hopf transformation -/

/-- Solution predicate for the Burgers equation `uₜ + u uₓ = ε² uₓₓ` on `U`. -/
def IsBurgersSol (ε : ℝ) (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 (Function.uncurry u) U ∧
    ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 = ε ^ 2 * dxx u p.1 p.2

theorem isBurgersSol_def (ε : ℝ) (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsBurgersSol ε u U ↔ IsOpen U ∧ ContDiffOn ℝ 2 (Function.uncurry u) U ∧
      ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 = ε ^ 2 * dxx u p.1 p.2 := Iff.rfl

/-- Solution predicate for the heat equation `Λₜ = ε² Λₓₓ` on `U` with `C³` regularity. -/
def IsHeatSol (ε : ℝ) (Λ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 (Function.uncurry Λ) U ∧
    ∀ p ∈ U, dt Λ p.1 p.2 = ε ^ 2 * dxx Λ p.1 p.2

theorem isHeatSol_def (ε : ℝ) (Λ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsHeatSol ε Λ U ↔ IsOpen U ∧ ContDiffOn ℝ 3 (Function.uncurry Λ) U ∧
      ∀ p ∈ U, dt Λ p.1 p.2 = ε ^ 2 * dxx Λ p.1 p.2 := Iff.rfl

/-- **Cole–Hopf transformation**: if `Λ` solves the heat equation `Λₜ = ε² Λₓₓ` and does not
vanish on `U`, then `u = -2 ε² Λₓ / Λ` solves the Burgers equation `uₜ + u uₓ = ε² uₓₓ` on `U`. -/
theorem isBurgersSol_coleHopf {ε : ℝ} {Λ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hΛ : IsHeatSol ε Λ U) (hnz : ∀ p ∈ U, Λ p.1 p.2 ≠ 0) :
    IsBurgersSol ε (fun t x ↦ -2 * ε ^ 2 * dx Λ t x / Λ t x) U := by
  rcases hΛ with ⟨hU, hC3, hpde⟩
  let u : ℝ → ℝ → ℝ := fun t x ↦ -2 * ε ^ 2 * dx Λ t x / Λ t x
  have hdxC2 : ContDiffOn ℝ 2 (Function.uncurry (dx Λ)) U := by
    change ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ dx Λ p.1 p.2) U
    simpa [dx_def, iteratedDeriv_one] using contDiffOn_uncurry_iteratedDeriv 1 2 hU hC3
  refine ⟨hU, (contDiffOn_const.mul hdxC2).div (hC3.of_le (by norm_num)) hnz, fun ⟨t, x⟩ hp ↦ ?_⟩
  have hLnz := hnz (t, x) hp
  have hd_Lx : HasDerivAt (Λ t) (dx Λ t x) x := by
    rw [dx_apply]; exact hasDerivAt_dx (by norm_num) hU hC3 hp
  have hLxxC1 : ContDiffOn ℝ 1 (Function.uncurry (dxx Λ)) U := by
    change ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ dxx Λ p.1 p.2) U
    simpa [dxx_def] using contDiffOn_uncurry_iteratedDeriv 2 1 hU hC3
  have hd_Lxx : HasDerivAt (dx Λ t) (dxx Λ t x) x := by
    rw [dxx_eq_deriv_dx]; exact hasDerivAt_dx (by norm_num) hU hdxC2 hp
  have hd_Lxxx : HasDerivAt (dxx Λ t) (dxxx Λ t x) x := by
    rw [dxxx_eq_deriv_dxx]; exact hasDerivAt_dx le_rfl hU hLxxC1 hp
  have hLxt_val : dt (dx Λ) t x = ε ^ 2 * dxxx Λ t x := by
    have hcomm : dt (dx Λ) t x = dx (dt Λ) t x := by
      simpa [dt_def, dx_def, iteratedDeriv_one] using
        dt_iteratedDeriv_eq_iteratedDeriv_dt 1 hU (hC3.of_le (by norm_num)) hp
    have hdt_eq : dt Λ t =ᶠ[𝓝 x] fun y ↦ ε ^ 2 * dxx Λ t y := by
      filter_upwards [nhds_slice_right hU hp] with y hy; exact hpde (t, y) hy
    rw [hcomm, dx_def, hdt_eq.deriv_eq]
    exact ((hasDerivAt_const x (ε ^ 2)).fun_mul hd_Lxxx |>.congr_deriv (by ring)).deriv
  have hut : dt u t x = -2 * ε ^ 2 * (ε ^ 2 * dxxx Λ t x * Λ t x -
      dx Λ t x * (ε ^ 2 * dxx Λ t x)) / Λ t x ^ 2 := by
    have hd_num := hasDerivAt_dt_const_mul (c := -2 * ε ^ 2)
      (hasDerivAt_dt (by norm_num) hU hdxC2 hp)
    have hd_den : HasDerivAt (fun τ ↦ Λ τ x) (dt Λ t x) t := by
      simpa [dt_apply] using hasDerivAt_dt (by norm_num) hU hC3 hp
    have hval := (HasDerivAt.fun_div hd_num hd_den hLnz).deriv
    change dt u t x = _ at hval; rw [hval, hLxt_val, hpde (t, x) hp]; ring
  have hux_ev : dx u t =ᶠ[𝓝 x]
      fun y ↦ -2 * ε ^ 2 * (dxx Λ t y * Λ t y - dx Λ t y ^ 2) / Λ t y ^ 2 := by
    filter_upwards [nhds_slice_right hU hp] with y hy
    have hd_Lxy : HasDerivAt (dx Λ t) (dxx Λ t y) y := by
      rw [dxx_eq_deriv_dx]; exact hasDerivAt_dx (by norm_num) hU hdxC2 hy
    have hd_num : HasDerivAt (fun z ↦ -2 * ε ^ 2 * dx Λ t z) (-2 * ε ^ 2 * dxx Λ t y) y :=
      ((hasDerivAt_const y (-2 * ε ^ 2)).fun_mul hd_Lxy).congr_deriv (by ring)
    have hd_Ly : HasDerivAt (Λ t) (dx Λ t y) y := by
      simpa [dx_apply] using hasDerivAt_dx (by norm_num) hU hC3 hy
    rw [dx_def, (HasDerivAt.fun_div hd_num hd_Ly (hnz (t, y) hy)).deriv]; ring
  have huxx : dxx u t x = -2 * ε ^ 2 * ((dxxx Λ t x * Λ t x - dx Λ t x * dxx Λ t x) * Λ t x -
      2 * dx Λ t x * (dxx Λ t x * Λ t x - dx Λ t x ^ 2)) / Λ t x ^ 3 := by
    have hd_dx_sq : HasDerivAt (fun y ↦ dx Λ t y ^ 2) (2 * dx Λ t x * dxx Λ t x) x :=
      (hd_Lxx.fun_pow 2).congr_deriv (by simp [dx_apply])
    have hd_num : HasDerivAt (fun y ↦ -2 * ε ^ 2 * (dxx Λ t y * Λ t y - dx Λ t y ^ 2))
        (-2 * ε ^ 2 * (dxxx Λ t x * Λ t x - dx Λ t x * dxx Λ t x)) x :=
      ((hasDerivAt_const x (-2 * ε ^ 2)).fun_mul ((hd_Lxxx.fun_mul hd_Lx).fun_sub
        hd_dx_sq)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun y ↦ Λ t y ^ 2) (2 * Λ t x * dx Λ t x) x :=
      (hd_Lx.fun_pow 2).congr_deriv (by simp [dx_apply])
    rw [dxx_eq_deriv_dx, hux_ev.deriv_eq, (HasDerivAt.fun_div hd_num hd_den
      (pow_ne_zero 2 hLnz)).deriv]; field_simp; ring
  change dt u t x + u t x * dx u t x = ε ^ 2 * dxx u t x
  rw [hut, hux_ev.eq_of_nhds, huxx]; dsimp only [u]; field_simp; ring

/-! ### Section 1 (continued): Semiclassical NLS, Madelung, Hydrodynamic, and Hodograph -/

/-- Solution predicate for the semiclassical nonlinear Schrödinger equation
`-i ε qₜ = ε² qₓₓ + 2 δ |q|² q` on `U`. -/
def IsSemiclassicalNLSSol (ε δ : ℝ) (q : ℝ → ℝ → ℂ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 (Function.uncurry q) U ∧
    ∀ p ∈ U, -Complex.I * (ε : ℂ) * dtC q p.1 p.2 =
      (ε : ℂ) ^ 2 * dxxC q p.1 p.2 + 2 * (δ : ℂ) * (Complex.normSq (q p.1 p.2) : ℂ) * q p.1 p.2
theorem isSemiclassicalNLSSol_def (ε δ : ℝ) (q : ℝ → ℝ → ℂ) (U : Set (ℝ × ℝ)) :
    IsSemiclassicalNLSSol ε δ q U ↔ IsOpen U ∧ ContDiffOn ℝ 2 (Function.uncurry q) U ∧
      ∀ p ∈ U, -Complex.I * (ε : ℂ) * dtC q p.1 p.2 =
        (ε : ℂ) ^ 2 * dxxC q p.1 p.2 +
          2 * (δ : ℂ) * (Complex.normSq (q p.1 p.2) : ℂ) * q p.1 p.2 := Iff.rfl

/-- Solution predicate for the Madelung hydrodynamic system with quantum pressure:
`h > 0`, `hₜ + 2 (h φₓ)ₓ = 0`, and `φₜ + (φₓ)² - 2 δ h = ε² (√h)ₓₓ / √h` on `U`. -/
def IsMadelungSystemSol (ε δ : ℝ) (h φ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 (Function.uncurry h) U ∧
    ContDiffOn ℝ 2 (Function.uncurry φ) U ∧ (∀ p ∈ U, 0 < h p.1 p.2) ∧
    ∀ p ∈ U, dt h p.1 p.2 + 2 * deriv (fun x ↦ h p.1 x * dx φ p.1 x) p.2 = 0 ∧
      dt φ p.1 p.2 + (dx φ p.1 p.2) ^ 2 - 2 * δ * h p.1 p.2 =
        ε ^ 2 * deriv (deriv (fun x ↦ Real.sqrt (h p.1 x))) p.2 / Real.sqrt (h p.1 p.2)
theorem isMadelungSystemSol_def (ε δ : ℝ) (h φ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsMadelungSystemSol ε δ h φ U ↔ IsOpen U ∧ ContDiffOn ℝ 2 (Function.uncurry h) U ∧
      ContDiffOn ℝ 2 (Function.uncurry φ) U ∧ (∀ p ∈ U, 0 < h p.1 p.2) ∧
      ∀ p ∈ U, dt h p.1 p.2 + 2 * deriv (fun x ↦ h p.1 x * dx φ p.1 x) p.2 = 0 ∧
        dt φ p.1 p.2 + (dx φ p.1 p.2) ^ 2 - 2 * δ * h p.1 p.2 =
          ε ^ 2 * deriv (deriv (fun x ↦ Real.sqrt (h p.1 x))) p.2 / Real.sqrt (h p.1 p.2) := Iff.rfl

private lemma normSq_cexp_I_ofReal (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  have hmul : Complex.exp (Complex.I * (θ : ℂ)) * star (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
      Complex.exp_zero]
  exact_mod_cast (by rw [← Complex.mul_conj, ← Complex.star_def, hmul] :
    (Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) = 1)

private lemma hasDerivAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hdiff : DifferentiableAt ℝ (deriv f) x := by
    rw [show deriv f = fun y ↦ fderiv ℝ f y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  exact hdiff.hasDerivAt

private lemma madelung_pointwise_iff {ε δ : ℝ} (hε : ε ≠ 0) {h φ : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 (Function.uncurry h) U)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) U) (hpos : ∀ p ∈ U, 0 < h p.1 p.2)
    {t x : ℝ} (hp : (t, x) ∈ U) :
    let q : ℝ → ℝ → ℂ :=
      fun τ y ↦ (Real.sqrt (h τ y) : ℂ) * Complex.exp (Complex.I * ((φ τ y / ε : ℝ) : ℂ))
    (-Complex.I * (ε : ℂ) * dtC q t x = (ε : ℂ) ^ 2 * dxxC q t x +
      2 * (δ : ℂ) * (Complex.normSq (q t x) : ℂ) * q t x) ↔
      (dt h t x + 2 * deriv (fun y ↦ h t y * dx φ t y) x = 0 ∧
       dt φ t x + (dx φ t x) ^ 2 - 2 * δ * h t x =
         ε ^ 2 * deriv (deriv (fun y ↦ Real.sqrt (h t y))) x / Real.sqrt (h t x)) := by
  intro q; let r : ℝ → ℝ := fun y ↦ Real.sqrt (h t y)
  have hht_pos := (hpos (t, x) hp).ne'
  have hrnz := (Real.sqrt_pos.mpr (hpos (t, x) hp)).ne'
  have hrsq : r x ^ 2 = h t x := Real.sq_sqrt (hpos (t, x) hp).le
  have hd_hx := hasDerivAt_dx (by norm_num) hU hh hp
  have hd_rx : HasDerivAt r (dx h t x / (2 * r x)) x := by
    simpa [r, mul_comm, div_eq_mul_inv] using hd_hx.sqrt hht_pos
  have hd_φxx : HasDerivAt (dx φ t) (dxx φ t x) x := by
    rw [dxx_eq_deriv_dx]; exact hasDerivAt_deriv_of_contDiffAt_two (contDiffAt_slice_right hU hφ hp)
  let E : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((φ t y / ε : ℝ) : ℂ))
  have hd_qt : dtC q t x =
      ((dt h t x / (2 * r x) : ℝ) + Complex.I * ((dt φ t x / ε : ℝ) : ℂ) * (r x : ℂ)) * E x := by
    have hd_rt : HasDerivAt (fun τ ↦ Real.sqrt (h τ x)) (dt h t x / (2 * r x)) t := by
      simpa [r, mul_comm, div_eq_mul_inv] using (hasDerivAt_dt (by norm_num) hU hh hp).sqrt hht_pos
    have hd_Et : HasDerivAt (fun τ ↦ Complex.exp (Complex.I * ((φ τ x / ε : ℝ) : ℂ)))
        (Complex.I * ((dt φ t x / ε : ℝ) : ℂ) * E x) t :=
      (((hasDerivAt_const t Complex.I).fun_mul
        ((hasDerivAt_dt (by norm_num) hU hφ hp).div_const ε).ofReal_comp).cexp).congr_deriv
          (by dsimp only [E]; rw [dt_apply]; ring)
    change deriv (fun τ ↦ q τ x) t = _
    rw [(hd_rt.ofReal_comp.fun_mul hd_Et).deriv]; dsimp only [r, E]; ring
  have hdx_ev : dxC q t =ᶠ[𝓝 x] fun y ↦
      (((deriv r y : ℝ) : ℂ) + Complex.I * ((dx φ t y / ε : ℝ) : ℂ) * (r y : ℂ)) * E y := by
    filter_upwards [nhds_slice_right hU hp] with y hy
    have hd_ry : HasDerivAt r (dx h t y / (2 * r y)) y := by
      simpa [r, mul_comm, div_eq_mul_inv] using
        (hasDerivAt_dx (by norm_num) hU hh hy).sqrt (hpos (t, y) hy).ne'
    have hd_ry' : HasDerivAt (fun z ↦ (r z : ℂ)) ((deriv r y : ℝ) : ℂ) y := by
      simpa [hd_ry.deriv] using hd_ry.ofReal_comp
    have hd_Ey : HasDerivAt E (Complex.I * ((dx φ t y / ε : ℝ) : ℂ) * E y) y :=
      (((hasDerivAt_const y Complex.I).fun_mul
        ((hasDerivAt_dx (by norm_num) hU hφ hy).div_const ε).ofReal_comp).cexp).congr_deriv
          (by dsimp only [E]; rw [dx_apply]; ring)
    change deriv (q t) y = _
    rw [(hd_ry'.fun_mul hd_Ey).deriv]; dsimp only [E, r]; ring
  have hd_qxx : dxxC q t x =
      (((deriv (deriv r) x - (dx φ t x / ε) ^ 2 * r x : ℝ) : ℂ) +
        Complex.I * ((2 * deriv r x * (dx φ t x / ε) + r x * (dxx φ t x / ε) : ℝ) : ℂ)) * E x := by
    have hd_rxx : HasDerivAt (deriv r) (deriv (deriv r) x) x :=
      hasDerivAt_deriv_of_contDiffAt_two ((contDiffAt_slice_right hU hh hp).sqrt hht_pos)
    have hd_rx' : HasDerivAt (fun z ↦ (r z : ℂ)) ((deriv r x : ℝ) : ℂ) x := by
      simpa [hd_rx.deriv] using hd_rx.ofReal_comp
    have hd_Ex : HasDerivAt E (Complex.I * ((dx φ t x / ε : ℝ) : ℂ) * E x) x :=
      (((hasDerivAt_const x Complex.I).fun_mul
        ((hasDerivAt_dx (by norm_num) hU hφ hp).div_const ε).ofReal_comp).cexp).congr_deriv
          (by dsimp only [E]; rw [dx_apply]; ring)
    have hd_Iφ : HasDerivAt (fun y ↦ Complex.I * ((dx φ t y / ε : ℝ) : ℂ))
        (Complex.I * ((dxx φ t x / ε : ℝ) : ℂ)) x := by
      simpa using (hasDerivAt_const x Complex.I).fun_mul (hd_φxx.div_const ε).ofReal_comp
    rw [dxxC_eq_deriv_dxC, hdx_ev.deriv_eq,
      ((hd_rxx.ofReal_comp.fun_add (hd_Iφ.fun_mul hd_rx')).fun_mul hd_Ex).deriv]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hres :
      (-Complex.I * (ε : ℂ) * dtC q t x -
        ((ε : ℂ) ^ 2 * dxxC q t x + 2 * (δ : ℂ) * (Complex.normSq (q t x) : ℂ) * q t x)) =
        E x * (((r x * (dt φ t x + dx φ t x ^ 2 - 2 * δ * h t x) -
            ε ^ 2 * deriv (deriv r) x : ℝ) : ℂ) + Complex.I *
          ((-(ε * (dt h t x + 2 * deriv (fun y ↦ h t y * dx φ t y) x) / (2 * r x)) : ℝ) : ℂ)) := by
    have hnormSq : Complex.normSq (q t x) = h t x := by
      dsimp only [q]
      rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hrsq, normSq_cexp_I_ofReal, mul_one]
    have hq_eq : q t x = (r x : ℂ) * E x := rfl
    rw [hd_qt, hd_qxx, hnormSq, (hd_hx.fun_mul hd_φxx).deriv, hq_eq, hd_rx.deriv, ← dx_apply h]
    push_cast
    have hrsqC : (r x : ℂ) ^ 2 = (h t x : ℂ) := by exact_mod_cast hrsq
    have hrnzC : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrnz
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    field_simp; ring_nf; rw [hrsqC, Complex.I_sq]; ring
  rw [← sub_eq_zero, hres, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im,
    zero_mul, sub_zero, mul_zero, one_mul, add_zero, zero_add]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨(mul_eq_zero.mp (neg_eq_zero.mp ((div_eq_zero_iff.mp
      (by simpa [neg_div] using him)).resolve_right (mul_ne_zero two_ne_zero hrnz)))).resolve_left
      hε, eq_div_of_mul_eq hrnz (by rw [mul_comm]; exact sub_eq_zero.mp hre)⟩,
    fun ⟨hm1, hm2⟩ ↦ ⟨sub_eq_zero.mpr (by dsimp only [r]; rw [hm2, mul_div_cancel₀ _ hrnz]),
      by rw [hm1]; simp⟩⟩

/-- Equivalence between the semiclassical NLS equation for the Madelung ansatz
`q = √h exp(i φ / ε)` and the Madelung hydrodynamic system when `ε ≠ 0` and `h > 0`. -/
theorem isSemiclassicalNLSSol_madelung_iff {ε δ : ℝ} (hε : ε ≠ 0) {h φ : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 (Function.uncurry h) U)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) U) (hpos : ∀ p ∈ U, 0 < h p.1 p.2) :
    IsSemiclassicalNLSSol ε δ
        (fun t x ↦ (Real.sqrt (h t x) : ℂ) * Complex.exp (Complex.I * ((φ t x / ε : ℝ) : ℂ))) U ↔
      IsMadelungSystemSol ε δ h φ U := by
  have hqC2 : ContDiffOn ℝ 2 (Function.uncurry fun t x ↦ (Real.sqrt (h t x) : ℂ) *
      Complex.exp (Complex.I * ((φ t x / ε : ℝ) : ℂ))) U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hh.sqrt fun p hp ↦ (hpos p hp).ne')).mul
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ.div_const ε))).cexp
  exact ⟨fun hnls ↦ ⟨hU, hh, hφ, hpos, fun p hp ↦
      (madelung_pointwise_iff hε hU hh hφ hpos hp).mp (hnls.2.2 p hp)⟩,
    fun hm ↦ ⟨hU, hqC2, fun p hp ↦
      (madelung_pointwise_iff hε hU hh hφ hpos hp).mpr (hm.2.2.2.2 p hp)⟩⟩

/-- **Madelung transformation (forward direction)**: for `ε ≠ 0`, any solution `(h, φ)` of the
Madelung system induces a solution `q = √h exp(i φ / ε)` of the semiclassical NLS equation. -/
theorem isSemiclassicalNLSSol_madelung {ε δ : ℝ} (hε : ε ≠ 0) {h φ : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hm : IsMadelungSystemSol ε δ h φ U) :
    IsSemiclassicalNLSSol ε δ
      (fun t x ↦ (Real.sqrt (h t x) : ℂ) * Complex.exp (Complex.I * ((φ t x / ε : ℝ) : ℂ))) U :=
  (isSemiclassicalNLSSol_madelung_iff hε hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1).mpr hm

/-- **Madelung transformation (converse direction)**: for `ε ≠ 0`, if `q = √h exp(i φ / ε)`
solves the semiclassical NLS equation for `C²` functions `h > 0` and `φ`, then `(h, φ)` solves
the Madelung system. -/
theorem isMadelungSystemSol_of_nls {ε δ : ℝ} (hε : ε ≠ 0) {h φ : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 (Function.uncurry h) U)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) U) (hpos : ∀ p ∈ U, 0 < h p.1 p.2)
    (hnls : IsSemiclassicalNLSSol ε δ
      (fun t x ↦ (Real.sqrt (h t x) : ℂ) * Complex.exp (Complex.I * ((φ t x / ε : ℝ) : ℂ))) U) :
    IsMadelungSystemSol ε δ h φ U :=
  (isSemiclassicalNLSSol_madelung_iff hε hU hh hφ hpos).mp hnls

/-- Solution predicate for the dispersionless Madelung system
`hₜ + 2 (h φₓ)ₓ = 0` and `φₜ + (φₓ)² - 2 δ h = 0` on `U`. -/
def IsDispersionlessMadelungSol (δ : ℝ) (h φ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 (Function.uncurry h) U ∧ ContDiffOn ℝ 2 (Function.uncurry φ) U ∧
    ∀ p ∈ U, dt h p.1 p.2 + 2 * deriv (fun x ↦ h p.1 x * dx φ p.1 x) p.2 = 0 ∧
      dt φ p.1 p.2 + (dx φ p.1 p.2) ^ 2 - 2 * δ * h p.1 p.2 = 0
theorem isDispersionlessMadelungSol_def (δ : ℝ) (h φ : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsDispersionlessMadelungSol δ h φ U ↔ IsOpen U ∧ ContDiffOn ℝ 2 (Function.uncurry h) U ∧
      ContDiffOn ℝ 2 (Function.uncurry φ) U ∧
      ∀ p ∈ U, dt h p.1 p.2 + 2 * deriv (fun x ↦ h p.1 x * dx φ p.1 x) p.2 = 0 ∧
        dt φ p.1 p.2 + (dx φ p.1 p.2) ^ 2 - 2 * δ * h p.1 p.2 = 0 := Iff.rfl

/-- Solution predicate for the classical hydrodynamic system `hₜ + (h v)ₓ = 0`,
`vₜ + v vₓ - 4 δ hₓ = 0` on `U`. -/
def IsHydrodynamicSystemSol (δ : ℝ) (h v : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 (Function.uncurry h) U ∧ ContDiffOn ℝ 1 (Function.uncurry v) U ∧
    ∀ p ∈ U, dt h p.1 p.2 + deriv (fun x ↦ h p.1 x * v p.1 x) p.2 = 0 ∧
      dt v p.1 p.2 + v p.1 p.2 * dx v p.1 p.2 - 4 * δ * dx h p.1 p.2 = 0
theorem isHydrodynamicSystemSol_def (δ : ℝ) (h v : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsHydrodynamicSystemSol δ h v U ↔ IsOpen U ∧ ContDiffOn ℝ 1 (Function.uncurry h) U ∧
      ContDiffOn ℝ 1 (Function.uncurry v) U ∧
      ∀ p ∈ U, dt h p.1 p.2 + deriv (fun x ↦ h p.1 x * v p.1 x) p.2 = 0 ∧
        dt v p.1 p.2 + v p.1 p.2 * dx v p.1 p.2 - 4 * δ * dx h p.1 p.2 = 0 := Iff.rfl

/-- Differentiating the phase equation of `IsDispersionlessMadelungSol` in `x` and setting
`v = 2 φₓ` yields a solution `(h, v)` of `IsHydrodynamicSystemSol`. -/
theorem isHydrodynamicSystemSol_of_madelung {δ : ℝ} {h φ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hm : IsDispersionlessMadelungSol δ h φ U) :
    IsHydrodynamicSystemSol δ h (fun t x ↦ 2 * dx φ t x) U := by
  rcases hm with ⟨hU, hhC2, hφC2, hpde⟩
  let v : ℝ → ℝ → ℝ := fun t x ↦ 2 * dx φ t x
  have hdxφC1 : ContDiffOn ℝ 1 (Function.uncurry (dx φ)) U := by
    change ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ dx φ p.1 p.2) U
    simpa [dx_def, iteratedDeriv_one] using contDiffOn_uncurry_iteratedDeriv 1 1 hU hφC2
  refine ⟨hU, hhC2.of_le one_le_two, contDiffOn_const.mul hdxφC1, fun ⟨t, x⟩ hp ↦ ?_⟩
  have hcomm : dt (dx φ) t x = dx (dt φ) t x := by
    simpa [dt_def, dx_def, iteratedDeriv_one] using
      dt_iteratedDeriv_eq_iteratedDeriv_dt 1 hU hφC2 hp
  have hd_φxx : HasDerivAt (dx φ t) (dxx φ t x) x := by
    rw [dxx_eq_deriv_dx]; exact hasDerivAt_dx le_rfl hU hdxφC1 hp
  have hdtφ_x : dx (dt φ) t x = 2 * δ * dx h t x - 2 * dx φ t x * dxx φ t x := by
    have hdtφ_ev : dt φ t =ᶠ[𝓝 x] fun y ↦ 2 * δ * h t y - (dx φ t y) ^ 2 := by
      filter_upwards [nhds_slice_right hU hp] with y hy; linarith [(hpde (t, y) hy).2]
    have hd1 : HasDerivAt (fun y ↦ 2 * δ * h t y) (2 * δ * dx h t x) x :=
      ((hasDerivAt_const x (2 * δ)).fun_mul (hasDerivAt_dx (by norm_num) hU hhC2 hp)).congr_deriv
        (by rw [dx_apply]; ring)
    have hd2 : HasDerivAt (fun y ↦ dx φ t y ^ 2) (2 * dx φ t x * dxx φ t x) x :=
      (hd_φxx.fun_pow 2).congr_deriv (by ring)
    rw [dx_def, hdtφ_ev.deriv_eq, (hd1.fun_sub hd2).deriv]
  refine ⟨by rw [show (fun y ↦ h t y * v t y) = fun y ↦ 2 * (h t y * dx φ t y) by
      ext y; dsimp [v]; ring, deriv_const_mul_field]; exact (hpde (t, x) hp).1, ?_⟩
  have hvt : dt v t x = 2 * dt (dx φ) t x := by
    rw [dt_apply]; exact (hasDerivAt_dt_const_mul (hasDerivAt_dt le_rfl hU hdxφC1 hp)).deriv
  have hvx : dx v t x = 2 * dxx φ t x := by
    rw [dx_apply]
    exact (((hasDerivAt_const x (2 : ℝ)).fun_mul hd_φxx).congr_deriv (by ring)).deriv
  change dt v t x + v t x * dx v t x - 4 * δ * dx h t x = 0
  rw [hvt, hvx, hcomm, hdtφ_x]; dsimp only [v]; ring

/-- Solution predicate for the linear hodograph system `xₕ = v tₕ + 4 δ tᵥ`, `xᵥ = v tᵥ - h tₕ`
for `(tMap, xMap)` as functions of `(h, v)` on `V`. -/
def IsHodographLinearSol (δ : ℝ) (tMap xMap : ℝ → ℝ → ℝ) (V : Set (ℝ × ℝ)) : Prop :=
  IsOpen V ∧ ContDiffOn ℝ 1 (Function.uncurry tMap) V ∧ ContDiffOn ℝ 1 (Function.uncurry xMap) V ∧
    ∀ q ∈ V, dt xMap q.1 q.2 = q.2 * dt tMap q.1 q.2 + 4 * δ * dx tMap q.1 q.2 ∧
      dx xMap q.1 q.2 = q.2 * dx tMap q.1 q.2 - q.1 * dt tMap q.1 q.2
theorem isHodographLinearSol_def (δ : ℝ) (tMap xMap : ℝ → ℝ → ℝ) (V : Set (ℝ × ℝ)) :
    IsHodographLinearSol δ tMap xMap V ↔ IsOpen V ∧ ContDiffOn ℝ 1 (Function.uncurry tMap) V ∧
      ContDiffOn ℝ 1 (Function.uncurry xMap) V ∧
      ∀ q ∈ V, dt xMap q.1 q.2 = q.2 * dt tMap q.1 q.2 + 4 * δ * dx tMap q.1 q.2 ∧
        dx xMap q.1 q.2 = q.2 * dx tMap q.1 q.2 - q.1 * dt tMap q.1 q.2 := Iff.rfl

private lemma fderiv_pair_apply {f g : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) U) (hg : ContDiffOn ℝ 1 (Function.uncurry g) U)
    {p : ℝ × ℝ} (hp : p ∈ U) (a b : ℝ) :
    fderiv ℝ (fun r : ℝ × ℝ ↦ (f r.1 r.2, g r.1 r.2)) p (a, b) =
      (a * dt f p.1 p.2 + b * dx f p.1 p.2, a * dt g p.1 p.2 + b * dx g p.1 p.2) := by
  have hdf := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hdg := (hg.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  change fderiv ℝ (fun r : ℝ × ℝ ↦ (Function.uncurry f r, Function.uncurry g r)) p (a, b) = _
  rw [(hdf.hasFDerivAt.prodMk hdg.hasFDerivAt).fderiv, ContinuousLinearMap.prod_apply,
    show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
    map_smul, map_smul, map_add, map_smul, map_smul,
    (TauCeti.hasDerivAt_parameterCurve_uncurry hdf).deriv.symm,
    (TauCeti.hasDerivAt_timeSlice_uncurry hdf).deriv.symm,
    (TauCeti.hasDerivAt_parameterCurve_uncurry hdg).deriv.symm,
    (TauCeti.hasDerivAt_timeSlice_uncurry hdg).deriv.symm]; simp [smul_eq_mul]
private lemma hodograph_chain_eqs {h v tMap xMap : ℝ → ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U) (hv : ContDiffOn ℝ 1 (Function.uncurry v) U)
    (htMap : ContDiffOn ℝ 1 (Function.uncurry tMap) V)
    (hxMap : ContDiffOn ℝ 1 (Function.uncurry xMap) V)
    (hUV : ∀ p ∈ U, (h p.1 p.2, v p.1 p.2) ∈ V ∧
      tMap (h p.1 p.2) (v p.1 p.2) = p.1 ∧ xMap (h p.1 p.2) (v p.1 p.2) = p.2)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let q := (h p.1 p.2, v p.1 p.2)
    dt h p.1 p.2 * dt tMap q.1 q.2 + dt v p.1 p.2 * dx tMap q.1 q.2 = 1 ∧
    dt h p.1 p.2 * dt xMap q.1 q.2 + dt v p.1 p.2 * dx xMap q.1 q.2 = 0 ∧
    dx h p.1 p.2 * dt tMap q.1 q.2 + dx v p.1 p.2 * dx tMap q.1 q.2 = 0 ∧
    dx h p.1 p.2 * dt xMap q.1 q.2 + dx v p.1 p.2 * dx xMap q.1 q.2 = 1 := by
  have hq := (hUV p hp).1
  have hdF := ((hh.contDiffAt (hU.mem_nhds hp)).prodMk
    (hv.contDiffAt (hU.mem_nhds hp))).differentiableAt one_ne_zero
  have hdG := ((htMap.contDiffAt (hV.mem_nhds hq)).prodMk
    (hxMap.contDiffAt (hV.mem_nhds hq))).differentiableAt one_ne_zero
  have hGF : (fun q ↦ (tMap q.1 q.2, xMap q.1 q.2)) ∘
      (fun r ↦ (h r.1 r.2, v r.1 r.2)) =ᶠ[𝓝 p] id := by
    filter_upwards [hU.mem_nhds hp] with r hr; exact Prod.ext (hUV r hr).2.1 (hUV r hr).2.2
  have hcomp := ((hdG.hasFDerivAt.comp p hdF.hasFDerivAt).congr_of_eventuallyEq hGF.symm).unique
    (hasFDerivAt_id p)
  have he1 : (fderiv ℝ (fun q ↦ (tMap q.1 q.2, xMap q.1 q.2)) (h p.1 p.2, v p.1 p.2) ∘SL
      fderiv ℝ (fun r ↦ (h r.1 r.2, v r.1 r.2)) p) (1, 0) = (1, 0) := by
    change (fderiv ℝ (fun x ↦ (Function.uncurry tMap x, Function.uncurry xMap x))
      (h p.1 p.2, v p.1 p.2) ∘SL fderiv ℝ (fun x ↦
        (Function.uncurry h x, Function.uncurry v x)) p) (1, 0) = (1, 0)
    simpa using DFunLike.congr_fun hcomp (1, 0)
  have he2 : (fderiv ℝ (fun q ↦ (tMap q.1 q.2, xMap q.1 q.2)) (h p.1 p.2, v p.1 p.2) ∘SL
      fderiv ℝ (fun r ↦ (h r.1 r.2, v r.1 r.2)) p) (0, 1) = (0, 1) := by
    change (fderiv ℝ (fun x ↦ (Function.uncurry tMap x, Function.uncurry xMap x))
      (h p.1 p.2, v p.1 p.2) ∘SL fderiv ℝ (fun x ↦
        (Function.uncurry h x, Function.uncurry v x)) p) (0, 1) = (0, 1)
    simpa using DFunLike.congr_fun hcomp (0, 1)
  rw [ContinuousLinearMap.comp_apply, fderiv_pair_apply hU hh hv hp 1 0,
    fderiv_pair_apply hV htMap hxMap hq] at he1
  rw [ContinuousLinearMap.comp_apply, fderiv_pair_apply hU hh hv hp 0 1,
    fderiv_pair_apply hV htMap hxMap hq] at he2
  exact ⟨by simpa using congrArg Prod.fst he1, by simpa using congrArg Prod.snd he1,
    by simpa using congrArg Prod.fst he2, by simpa using congrArg Prod.snd he2⟩
/-- On mutually inverse `C¹` domains `U` and `V`, the product of the Jacobian determinants of
`(h, v)` and `(tMap, xMap)` equals `1`. -/
theorem hodograph_jacobian_mul_eq_one {h v tMap xMap : ℝ → ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U) (hv : ContDiffOn ℝ 1 (Function.uncurry v) U)
    (htMap : ContDiffOn ℝ 1 (Function.uncurry tMap) V)
    (hxMap : ContDiffOn ℝ 1 (Function.uncurry xMap) V)
    (hUV : ∀ p ∈ U, (h p.1 p.2, v p.1 p.2) ∈ V ∧
      tMap (h p.1 p.2) (v p.1 p.2) = p.1 ∧ xMap (h p.1 p.2) (v p.1 p.2) = p.2)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let q := (h p.1 p.2, v p.1 p.2)
    (dt h p.1 p.2 * dx v p.1 p.2 - dx h p.1 p.2 * dt v p.1 p.2) *
      (dt tMap q.1 q.2 * dx xMap q.1 q.2 - dx tMap q.1 q.2 * dt xMap q.1 q.2) = 1 := by
  obtain ⟨h11, h21, h12, h22⟩ := hodograph_chain_eqs hU hV hh hv htMap hxMap hUV hp
  dsimp only at h11 h21 h12 h22 ⊢
  linear_combination (dx h p.1 p.2 * dt xMap (h p.1 p.2) (v p.1 p.2) +
    dx v p.1 p.2 * dx xMap (h p.1 p.2) (v p.1 p.2)) * h11 + h22 -
    (dt h p.1 p.2 * dt xMap (h p.1 p.2) (v p.1 p.2) +
      dt v p.1 p.2 * dx xMap (h p.1 p.2) (v p.1 p.2)) * h12
private lemma hodograph_pointwise_iff {δ : ℝ} {h v tMap xMap : ℝ → ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U) (hv : ContDiffOn ℝ 1 (Function.uncurry v) U)
    (htMap : ContDiffOn ℝ 1 (Function.uncurry tMap) V)
    (hxMap : ContDiffOn ℝ 1 (Function.uncurry xMap) V)
    (hUV : ∀ p ∈ U, (h p.1 p.2, v p.1 p.2) ∈ V ∧
      tMap (h p.1 p.2) (v p.1 p.2) = p.1 ∧ xMap (h p.1 p.2) (v p.1 p.2) = p.2)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let q := (h p.1 p.2, v p.1 p.2)
    (dt h p.1 p.2 + deriv (fun x ↦ h p.1 x * v p.1 x) p.2 = 0 ∧
      dt v p.1 p.2 + v p.1 p.2 * dx v p.1 p.2 - 4 * δ * dx h p.1 p.2 = 0) ↔
    (dt xMap q.1 q.2 = q.2 * dt tMap q.1 q.2 + 4 * δ * dx tMap q.1 q.2 ∧
      dx xMap q.1 q.2 = q.2 * dx tMap q.1 q.2 - q.1 * dt tMap q.1 q.2) := by
  obtain ⟨h11, h21, h12, h22⟩ := hodograph_chain_eqs hU hV hh hv htMap hxMap hUV hp
  dsimp only at h11 h21 h12 h22 ⊢
  set q₁ := h p.1 p.2; set q₂ := v p.1 p.2
  let Δ := dt tMap q₁ q₂ * dx xMap q₁ q₂ - dx tMap q₁ q₂ * dt xMap q₁ q₂
  have hΔ : Δ ≠ 0 := right_ne_zero_of_mul_eq_one
    (hodograph_jacobian_mul_eq_one hU hV hh hv htMap hxMap hUV hp)
  have hrel1 : Δ * (dt h p.1 p.2 + deriv (fun x ↦ h p.1 x * v p.1 x) p.2) =
      dx xMap q₁ q₂ - (q₂ * dx tMap q₁ q₂ - q₁ * dt tMap q₁ q₂) := by
    rw [((hasDerivAt_dx le_rfl hU hh hp).fun_mul (hasDerivAt_dx le_rfl hU hv hp)).deriv,
      ← dx_apply h, ← dx_apply v]
    dsimp only [Δ]; linear_combination dx xMap q₁ q₂ * h11 - dx tMap q₁ q₂ * h21 + q₂ *
      (dx xMap q₁ q₂ * h12 - dx tMap q₁ q₂ * h22) + q₁ * (-dt xMap q₁ q₂ * h12 + dt tMap q₁ q₂ *
      h22)
  have hrel2 : Δ * (dt v p.1 p.2 + q₂ * dx v p.1 p.2 - 4 * δ * dx h p.1 p.2) =
      -(dt xMap q₁ q₂ - (q₂ * dt tMap q₁ q₂ + 4 * δ * dx tMap q₁ q₂)) := by
    dsimp only [Δ]; linear_combination -dt xMap q₁ q₂ * h11 + dt tMap q₁ q₂ * h21 + q₂ *
      (-dt xMap q₁ q₂ * h12 + dt tMap q₁ q₂ * h22) - 4 * δ * (dx xMap q₁ q₂ * h12 -
      dx tMap q₁ q₂ * h22)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨sub_eq_zero.mp (neg_eq_zero.mp (by rw [← hrel2, h2, mul_zero])),
      sub_eq_zero.mp (by rw [← hrel1, h1, mul_zero])⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(mul_eq_zero.mp (by rw [hrel1, sub_eq_zero.mpr h2])).resolve_left hΔ,
      (mul_eq_zero.mp (by rw [hrel2, sub_eq_zero.mpr h1, neg_zero])).resolve_left hΔ⟩⟩

/-- Equivalence between the hydrodynamic system for `(h, v)` on `U` and the linear hodograph
system for `(tMap, xMap)` on `V` when they are mutually inverse `C¹` maps. -/
theorem isHydrodynamicSystemSol_hodograph_iff {δ : ℝ} {h v tMap xMap : ℝ → ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U) (hv : ContDiffOn ℝ 1 (Function.uncurry v) U)
    (htMap : ContDiffOn ℝ 1 (Function.uncurry tMap) V)
    (hxMap : ContDiffOn ℝ 1 (Function.uncurry xMap) V)
    (hUV : ∀ p ∈ U, (h p.1 p.2, v p.1 p.2) ∈ V ∧
      tMap (h p.1 p.2) (v p.1 p.2) = p.1 ∧ xMap (h p.1 p.2) (v p.1 p.2) = p.2)
    (hVU : ∀ q ∈ V, (tMap q.1 q.2, xMap q.1 q.2) ∈ U ∧
      h (tMap q.1 q.2) (xMap q.1 q.2) = q.1 ∧ v (tMap q.1 q.2) (xMap q.1 q.2) = q.2) :
    IsHydrodynamicSystemSol δ h v U ↔ IsHodographLinearSol δ tMap xMap V :=
  ⟨fun hhyd ↦ ⟨hV, htMap, hxMap, fun q hq ↦ by
      have hres := (hodograph_pointwise_iff hU hV hh hv htMap hxMap hUV (hVU q hq).1).mp
        (hhyd.2.2.2 _ (hVU q hq).1)
      have h1 := (hVU q hq).2.1; have h2 := (hVU q hq).2.2
      rwa [h1, h2] at hres⟩,
    fun hhod ↦ ⟨hU, hh, hv, fun p hp ↦
      (hodograph_pointwise_iff hU hV hh hv htMap hxMap hUV hp).mpr (hhod.2.2.2 _ (hUV p hp).1)⟩⟩

/-- **Hodograph transformation**: solutions `(tMap, xMap)` of the linear hodograph system induce
solutions `(h, v)` of the hydrodynamic system on mutually inverse `C¹` domains. -/
theorem isHydrodynamicSystemSol_of_hodograph {δ : ℝ} {h v tMap xMap : ℝ → ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) U) (hv : ContDiffOn ℝ 1 (Function.uncurry v) U)
    (hUV : ∀ p ∈ U, (h p.1 p.2, v p.1 p.2) ∈ V ∧
      tMap (h p.1 p.2) (v p.1 p.2) = p.1 ∧ xMap (h p.1 p.2) (v p.1 p.2) = p.2)
    (hVU : ∀ q ∈ V, (tMap q.1 q.2, xMap q.1 q.2) ∈ U ∧
      h (tMap q.1 q.2) (xMap q.1 q.2) = q.1 ∧ v (tMap q.1 q.2) (xMap q.1 q.2) = q.2)
    (hhod : IsHodographLinearSol δ tMap xMap V) :
    IsHydrodynamicSystemSol δ h v U :=
  (isHydrodynamicSystemSol_hodograph_iff hU hV hh hv hhod.2.1 hhod.2.2.1 hUV hVU).mpr hhod

/-- **Converse hodograph transformation**: solutions `(h, v)` of the hydrodynamic system induce
solutions `(tMap, xMap)` of the linear hodograph system on mutually inverse `C¹` domains. -/
theorem isHodographLinearSol_of_hydrodynamic {δ : ℝ} {h v tMap xMap : ℝ → ℝ → ℝ}
    {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (htMap : ContDiffOn ℝ 1 (Function.uncurry tMap) V)
    (hxMap : ContDiffOn ℝ 1 (Function.uncurry xMap) V)
    (hUV : ∀ p ∈ U, (h p.1 p.2, v p.1 p.2) ∈ V ∧
      tMap (h p.1 p.2) (v p.1 p.2) = p.1 ∧ xMap (h p.1 p.2) (v p.1 p.2) = p.2)
    (hVU : ∀ q ∈ V, (tMap q.1 q.2, xMap q.1 q.2) ∈ U ∧
      h (tMap q.1 q.2) (xMap q.1 q.2) = q.1 ∧ v (tMap q.1 q.2) (xMap q.1 q.2) = q.2)
    (hhyd : IsHydrodynamicSystemSol δ h v U) :
    IsHodographLinearSol δ tMap xMap V :=
  (isHydrodynamicSystemSol_hodograph_iff hU hV hhyd.2.1 hhyd.2.2.1 htMap hxMap hUV hVU).mp hhyd

/-! ### Section 1 & Section 3: KP, KdV, Higher Painlevé I, and KdV Symmetries -/

/-- Solution predicate for the Kadomtsev–Petviashvili (KP) equation
`∂ₜ(uₜ + u uₓ + ε² uₓₓₓ) = uᵧᵧ` on `W ⊆ ℝ × ℝ × ℝ`. -/
def IsKPSol (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (W : Set (ℝ × ℝ × ℝ)) : Prop :=
  IsOpen W ∧ ContDiffOn ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) W ∧
    ∀ p ∈ W, deriv (fun τ ↦ deriv (fun s ↦ u s p.2.1 p.2.2) τ +
      u τ p.2.1 p.2.2 * deriv (fun ξ ↦ u τ ξ p.2.2) p.2.1 +
      ε ^ 2 * iteratedDeriv 3 (fun ξ ↦ u τ ξ p.2.2) p.2.1) p.1 =
      iteratedDeriv 2 (fun η ↦ u p.1 p.2.1 η) p.2.2

theorem isKPSol_def (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (W : Set (ℝ × ℝ × ℝ)) :
    IsKPSol ε u W ↔ IsOpen W ∧ ContDiffOn ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) W ∧
      ∀ p ∈ W, deriv (fun τ ↦ deriv (fun s ↦ u s p.2.1 p.2.2) τ +
        u τ p.2.1 p.2.2 * deriv (fun ξ ↦ u τ ξ p.2.2) p.2.1 +
        ε ^ 2 * iteratedDeriv 3 (fun ξ ↦ u τ ξ p.2.2) p.2.1) p.1 =
        iteratedDeriv 2 (fun η ↦ u p.1 p.2.1 η) p.2.2 := Iff.rfl

/-- Solution predicate for the Korteweg–de Vries (KdV) equation `uₜ + u uₓ + uₓₓₓ = 0` on `U`. -/
def IsKdVSol (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 (Function.uncurry u) U ∧
    ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 + dxxx u p.1 p.2 = 0
theorem isKdVSol_def (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsKdVSol u U ↔ IsOpen U ∧ ContDiffOn ℝ 3 (Function.uncurry u) U ∧
      ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 + dxxx u p.1 p.2 = 0 := Iff.rfl

theorem isKdVSol_iff_isSmallDispKdVSol_one (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsKdVSol u U ↔ IsSmallDispKdVSol 1 u U := by simp [isKdVSol_def, isSmallDispKdVSol_def]

/-- Left-hand side of the fourth-order higher Painlevé I analogue:
`uₓₓₓₓ + 5 u uₓₓ / 3 + 5 (uₓ)² / 6 + 5 (u³ - t u + x) / 18`. -/
noncomputable def higherPainleveILHS (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  dxxxx u t x + 5 * u t x * dxx u t x / 3 + 5 * (dx u t x) ^ 2 / 6 +
    5 * ((u t x) ^ 3 - t * u t x + x) / 18
theorem higherPainleveILHS_def (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    higherPainleveILHS u t x = dxxxx u t x + 5 * u t x * dxx u t x / 3 +
      5 * (dx u t x) ^ 2 / 6 + 5 * ((u t x) ^ 3 - t * u t x + x) / 18 := rfl
@[simp] theorem higherPainleveILHS_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    higherPainleveILHS u t x = dxxxx u t x + 5 * u t x * dxx u t x / 3 +
      5 * (dx u t x) ^ 2 / 6 + 5 * ((u t x) ^ 3 - t * u t x + x) / 18 := rfl

/-- Solution predicate for the fourth-order higher Painlevé I analogue on `U`. -/
def IsHigherPainleveISol (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 4 (Function.uncurry u) U ∧
    ∀ p ∈ U, higherPainleveILHS u p.1 p.2 = 0
theorem isHigherPainleveISol_def (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsHigherPainleveISol u U ↔ IsOpen U ∧ ContDiffOn ℝ 4 (Function.uncurry u) U ∧
      ∀ p ∈ U, higherPainleveILHS u p.1 p.2 = 0 := Iff.rfl

/-- Classical Galilean symmetry flow of the KdV equation: `1 - t uₓ`. -/
noncomputable def kdvGalileanSymm (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := 1 - t * dx u t x
theorem kdvGalileanSymm_def (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    kdvGalileanSymm u t x = 1 - t * dx u t x := rfl
@[simp] theorem kdvGalileanSymm_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    kdvGalileanSymm u t x = 1 - t * dx u t x := rfl

/-- First higher autonomous symmetry flow of the KdV equation:
`(uₓₓₓₓ + 5 uₓₓ u / 3 + 5 (uₓ)² / 6 + 5 u³ / 18)ₓ`. -/
noncomputable def kdvFifthOrderSymm (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y ↦ dxxxx u t y + 5 * dxx u t y * u t y / 3 +
    5 * (dx u t y) ^ 2 / 6 + 5 * (u t y) ^ 3 / 18) x
theorem kdvFifthOrderSymm_def (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    kdvFifthOrderSymm u t x = deriv (fun y ↦ dxxxx u t y + 5 * dxx u t y * u t y / 3 +
      5 * (dx u t y) ^ 2 / 6 + 5 * (u t y) ^ 3 / 18) x := rfl

/-- Solution predicate for the linearized KdV equation `vₜ + u vₓ + uₓ v + vₓₓₓ = 0` on `U`. -/
def IsLinearizedKdVSol (u v : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 (Function.uncurry v) U ∧
    ∀ p ∈ U, dt v p.1 p.2 + u p.1 p.2 * dx v p.1 p.2 +
      dx u p.1 p.2 * v p.1 p.2 + dxxx v p.1 p.2 = 0
theorem isLinearizedKdVSol_def (u v : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsLinearizedKdVSol u v U ↔ IsOpen U ∧ ContDiffOn ℝ 3 (Function.uncurry v) U ∧
      ∀ p ∈ U, dt v p.1 p.2 + u p.1 p.2 * dx v p.1 p.2 +
        dx u p.1 p.2 * v p.1 p.2 + dxxx v p.1 p.2 = 0 := Iff.rfl

section KdVSymmHelpers
private noncomputable abbrev spD (u : ℝ → ℝ → ℝ) (k : ℕ) (t x : ℝ) : ℝ := iteratedDeriv k (u t) x
private lemma spD_contDiffOn (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {k : ℕ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hk : k ≤ N) :
    ContDiffOn ℝ ((N - k : ℕ) : ℕ∞ω) (Function.uncurry (spD u k)) U := by
  change ContDiffOn ℝ ((N - k : ℕ) : ℕ∞ω) (fun p : ℝ × ℝ ↦ iteratedDeriv k (u p.1) p.2) U
  exact contDiffOn_uncurry_iteratedDeriv k (N - k) hU (hu.of_le (Nat.cast_le.mpr (by omega)))
private lemma spD_sliceC (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {k m : ℕ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hk : k + m ≤ N) {t x : ℝ} (hp : (t, x) ∈ U) :
    ContDiffAt ℝ m (spD u k t) x :=
  (iteratedDeriv_slice_contDiffAt hU hu (by omega) hp).of_le (Nat.cast_le.mpr (by omega))
private lemma spD_hasDerivAt_t (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {k : ℕ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hk : k + 1 ≤ N) {t x : ℝ} (hp : (t, x) ∈ U) :
    HasDerivAt (fun τ ↦ spD u k τ x) (dt (spD u k) t x) t := by
  simpa only [dt_apply] using hasDerivAt_dt le_rfl hU
    ((spD_contDiffOn N hU hu (by omega)).of_le (Nat.cast_le.mpr (by omega))) hp
private lemma spD_hasDerivAt_x (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {k : ℕ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hk : k + 1 ≤ N) {t x : ℝ} (hp : (t, x) ∈ U) :
    HasDerivAt (spD u k t) (spD u (k + 1) t x) x := by
  simpa only [spD, ← iteratedDeriv_succ] using
    ((spD_sliceC N hU hu (m := 1) hk hp).differentiableAt one_ne_zero).hasDerivAt
private lemma d3_spD_mul (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) {t x : ℝ} (hp : (t, x) ∈ U)
    {a b : ℕ} (ha : a + 3 ≤ N) (hb : b + 3 ≤ N) :
    iteratedDeriv 3 (fun y ↦ spD u a t y * spD u b t y) x =
      spD u a t x * spD u (b + 3) t x + 3 * spD u (a + 1) t x * spD u (b + 2) t x +
      3 * spD u (a + 2) t x * spD u (b + 1) t x + spD u (a + 3) t x * spD u b t x := by
  rw [iteratedDeriv_three_mul (spD_sliceC N hU hu ha hp) (spD_sliceC N hU hu hb hp)]
  simp only [spD, ← iteratedDeriv_succ, iteratedDeriv_comp_iteratedDeriv]
private lemma kdv_dt_iteratedDeriv (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {k : ℕ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hkN : k + 3 ≤ N)
    (hpde : ∀ p ∈ U, dt u p.1 p.2 + u p.1 p.2 * dx u p.1 p.2 + dxxx u p.1 p.2 = 0)
    {t x : ℝ} (hp : (t, x) ∈ U) :
    dt (spD u k) t x = -(spD u (k + 3) t x +
      iteratedDeriv k (fun y ↦ spD u 0 t y * spD u 1 t y) x) := by
  have hdt_ev : dt u t =ᶠ[𝓝 x] fun y ↦ -(spD u 3 t y + spD u 0 t y * spD u 1 t y) := by
    filter_upwards [nhds_slice_right hU hp] with y hy
    have hp_y := hpde (t, y) hy
    simp only [dt_apply, dx_apply, dxxx_apply] at hp_y
    simp only [spD, iteratedDeriv_zero, iteratedDeriv_one]; rw [dt_apply]; linarith
  change dt (fun τ y ↦ iteratedDeriv k (u τ) y) t x = _
  rw [dt_iteratedDeriv_eq_iteratedDeriv_dt k hU (hu.of_le (Nat.cast_le.mpr (by omega))) hp,
    hdt_ev.iteratedDeriv_eq k, iteratedDeriv_fun_neg, iteratedDeriv_fun_add
      (spD_sliceC N hU hu (by omega) hp)
      ((spD_sliceC N hU hu (by omega) hp).mul (spD_sliceC N hU hu (by omega) hp)),
    spD, iteratedDeriv_comp_iteratedDeriv, Nat.add_comm 3 k]
private lemma kdv_dt_D0 (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hN : 3 ≤ N) (hpde : ∀ p ∈ U, dt u p.1 p.2 +
      u p.1 p.2 * dx u p.1 p.2 + dxxx u p.1 p.2 = 0) {t x : ℝ} (hp : (t, x) ∈ U) :
    dt (spD u 0) t x = -(spD u 3 t x + spD u 0 t x * spD u 1 t x) := by
  simpa [iteratedDeriv_zero] using kdv_dt_iteratedDeriv N (k := 0) hU hu (by omega) hpde hp
private lemma kdv_dt_D1 (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hN : 4 ≤ N) (hpde : ∀ p ∈ U, dt u p.1 p.2 +
      u p.1 p.2 * dx u p.1 p.2 + dxxx u p.1 p.2 = 0) {t x : ℝ} (hp : (t, x) ∈ U) :
    dt (spD u 1) t x = -(spD u 4 t x + (spD u 0 t x * spD u 2 t x +
      spD u 1 t x * spD u 1 t x)) := by
  rw [kdv_dt_iteratedDeriv N (k := 1) hU hu (by omega) hpde hp, iteratedDeriv_one_mul
    (spD_sliceC N hU hu (by omega) hp) (spD_sliceC N hU hu (by omega) hp),
    show deriv (spD u 0 t) x = spD u 1 t x by
      rw [show spD u 0 t = u t from iteratedDeriv_zero, spD, iteratedDeriv_one],
    show deriv (spD u 1 t) x = spD u 2 t x by
      rw [show spD u 1 t = iteratedDeriv 1 (u t) from rfl, ← iteratedDeriv_succ]]
private lemma kdv_dt_D3 (N : ℕ) {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ N (Function.uncurry u) U) (hN : 6 ≤ N) (hpde : ∀ p ∈ U, dt u p.1 p.2 +
      u p.1 p.2 * dx u p.1 p.2 + dxxx u p.1 p.2 = 0) {t x : ℝ} (hp : (t, x) ∈ U) :
    dt (spD u 3) t x = -(spD u 6 t x + (spD u 0 t x * spD u 4 t x +
      3 * spD u 1 t x * spD u 3 t x + 3 * spD u 2 t x * spD u 2 t x +
      spD u 3 t x * spD u 1 t x)) := by
  rw [kdv_dt_iteratedDeriv N (k := 3) hU hu (by omega) hpde hp,
    d3_spD_mul N hU hu hp (by omega) (by omega)]
end KdVSymmHelpers

/-- Expanded fifth-order derivative formula for `kdvFifthOrderSymm u t x` when `u` is `C⁵` on
an open set containing `(t, x)`. -/
theorem kdvFifthOrderSymm_eq {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 5 (Function.uncurry u) U) {t x : ℝ} (hp : (t, x) ∈ U) :
    kdvFifthOrderSymm u t x = dxxxxx u t x + 5 * u t x * dxxx u t x / 3 +
      10 * dx u t x * dxx u t x / 3 + 5 * (u t x) ^ 2 * dx u t x / 6 := by
  have hd (k : ℕ) (hk : k ≤ 4) := spD_hasDerivAt_x 5 (k := k) hU hu (by omega) hp
  have hall := (((hd 4 (by omega)).fun_add ((((hasDerivAt_const x (5 : ℝ)).fun_mul
    (hd 2 (by omega))).fun_mul (hd 0 (by omega))).div_const 3)).fun_add
    (((hasDerivAt_const x (5 : ℝ)).fun_mul ((hd 1 (by omega)).fun_pow 2)).div_const 6)).fun_add
    (((hasDerivAt_const x (5 : ℝ)).fun_mul ((hd 0 (by omega)).fun_pow 3)).div_const 18)
  rw [kdvFifthOrderSymm_def, show (fun y ↦ dxxxx u t y + 5 * dxx u t y * u t y / 3 +
    5 * (dx u t y) ^ 2 / 6 + 5 * (u t y) ^ 3 / 18) = fun y ↦ spD u 4 t y +
      5 * spD u 2 t y * spD u 0 t y / 3 + 5 * spD u 1 t y ^ 2 / 6 + 5 * spD u 0 t y ^ 3 / 18 by
    ext y; simp only [spD, dxxxx_def, dxx_def, dx_def, iteratedDeriv_zero, iteratedDeriv_one],
    hall.deriv]
  simp only [spD, dxxxxx_def, dxxx_def, dxx_def, dx_def, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.reduceAdd]; ring

/-- Differentiating `higherPainleveILHS u t` with respect to `x` yields the stationary linear
combination `kdvFifthOrderSymm u t x + (5 / 18) * kdvGalileanSymm u t x`. -/
theorem deriv_higherPainleveILHS_eq {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 5 (Function.uncurry u) U) {t x : ℝ} (hp : (t, x) ∈ U) :
    deriv (higherPainleveILHS u t) x =
      kdvFifthOrderSymm u t x + 5 / 18 * kdvGalileanSymm u t x := by
  let F₅ : ℝ → ℝ := fun y ↦ spD u 4 t y + 5 * spD u 2 t y * spD u 0 t y / 3 +
    5 * spD u 1 t y ^ 2 / 6 + 5 * spD u 0 t y ^ 3 / 18
  have hF₅_diff : DifferentiableAt ℝ F₅ x := by
    have hd (k : ℕ) (hk : k ≤ 4) :=
      (spD_sliceC 5 (k := k) hU hu (m := 1) (by omega) hp).differentiableAt one_ne_zero
    exact (((hd 4 (by omega)).fun_add ((((differentiableAt_const 5).fun_mul
      (hd 2 (by omega))).fun_mul (hd 0 (by omega))).div_const 3)).fun_add
      (((differentiableAt_const 5).fun_mul ((hd 1 (by omega)).fun_pow 2)).div_const 6)).fun_add
      (((differentiableAt_const 5).fun_mul ((hd 0 (by omega)).fun_pow 3)).div_const 18)
  have hG : HasDerivAt (fun y ↦ 5 / 18 * (y - t * u t y)) (5 / 18 * kdvGalileanSymm u t x) x :=
    ((hasDerivAt_const x (5 / 18 : ℝ)).fun_mul ((hasDerivAt_id' x).fun_sub
      ((hasDerivAt_const x t).fun_mul (hasDerivAt_dx (by norm_num) hU hu hp)))).congr_deriv
      (by simp [kdvGalileanSymm, dx_apply])
  rw [show higherPainleveILHS u t = fun y ↦ F₅ y + 5 / 18 * (y - t * u t y) by
    ext y; simp only [higherPainleveILHS_apply, F₅, spD, dxxxx_def, dxx_def, dx_def,
      iteratedDeriv_zero, iteratedDeriv_one]; ring, (hF₅_diff.hasDerivAt.fun_add hG).deriv]
  simp only [kdvFifthOrderSymm_def, F₅, spD, dxxxx_def, dxx_def, dx_def, iteratedDeriv_zero,
    iteratedDeriv_one]

/-- The classical Galilean symmetry `1 - t uₓ` solves the linearized KdV equation whenever `u`
is a `C⁴` solution of the KdV equation. -/
theorem isLinearizedKdVSol_galileanSymm {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hu4 : ContDiffOn ℝ 4 (Function.uncurry u) U) (hkdv : IsKdVSol u U) :
    IsLinearizedKdVSol u (kdvGalileanSymm u) U := by
  rcases hkdv with ⟨hU, _, hpde⟩
  have hdxC3 : ContDiffOn ℝ 3 (Function.uncurry (dx u)) U := by
    change ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ dx u p.1 p.2) U
    simpa [dx_def, iteratedDeriv_one] using contDiffOn_uncurry_iteratedDeriv 1 3 hU hu4
  refine ⟨hU, contDiffOn_const.sub (contDiffOn_fst.mul hdxC3), fun ⟨t, x⟩ hp ↦ ?_⟩
  have hvt : dt (kdvGalileanSymm u) t x = -(dx u t x + t * dt (dx u) t x) := by
    rw [dt_apply]; exact (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).fun_mul
      (hasDerivAt_dt (by norm_num) hU hdxC3 hp))).congr_deriv (by rw [← dt_apply]; ring)).deriv
  have huxt : dt (dx u) t x = -(dxxxx u t x + (u t x * dxx u t x + dx u t x * dx u t x)) := by
    simpa [spD, dx_def, dxx_def, dxxxx_def, iteratedDeriv_one] using
      kdv_dt_D1 4 hU hu4 (by omega) hpde hp
  have hvx : dx (kdvGalileanSymm u) t x = -t * dxx u t x := by
    have hd1 : HasDerivAt (dx u t) (dxx u t x) x := by
      rw [dxx_eq_deriv_dx]; exact hasDerivAt_dx (by norm_num) hU hdxC3 hp
    rw [dx_apply]; exact (((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hasDerivAt_const x t).fun_mul hd1)).congr_deriv (by ring)).deriv
  have hvxxx : dxxx (kdvGalileanSymm u) t x = -t * dxxxx u t x := by
    rw [dxxx_def, show kdvGalileanSymm u t = fun y ↦ 1 + (-t) * dx u t y by
      ext y; dsimp [kdvGalileanSymm]; ring, iteratedDeriv_const_add (by omega),
      iteratedDeriv_const_mul_field, show dx u t = iteratedDeriv 1 (u t) from
        iteratedDeriv_one.symm, iteratedDeriv_comp_iteratedDeriv]; rfl
  rw [hvt, huxt, hvx, hvxxx]; dsimp [kdvGalileanSymm]; ring

/-- The first higher autonomous symmetry `kdvFifthOrderSymm u` solves the linearized KdV equation
whenever `u` is a `C⁸` solution of the KdV equation. -/
theorem isLinearizedKdVSol_fifthOrderSymm {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hu8 : ContDiffOn ℝ 8 (Function.uncurry u) U) (hkdv : IsKdVSol u U) :
    IsLinearizedKdVSol u (kdvFifthOrderSymm u) U := by
  rcases hkdv with ⟨hU, _, hpde⟩
  let v₀ : ℝ → ℝ → ℝ := fun t x ↦ spD u 5 t x + 5 * spD u 0 t x * spD u 3 t x / 3 +
    10 * spD u 1 t x * spD u 2 t x / 3 + 5 * (spD u 0 t x) ^ 2 * spD u 1 t x / 6
  have hv₀_eq : ∀ p ∈ U, kdvFifthOrderSymm u p.1 p.2 = v₀ p.1 p.2 := fun p hp ↦ by
    simpa [spD, v₀, iteratedDeriv_zero, iteratedDeriv_one, dx_def, dxx_def, dxxx_def, dxxxxx_def]
      using kdvFifthOrderSymm_eq hU (hu8.of_le (by norm_num)) hp
  have hv₀C3 : ContDiffOn ℝ 3 (Function.uncurry v₀) U := by
    have c (k : ℕ) (hk : k ≤ 5) := (spD_contDiffOn 8 (k := k) hU hu8 (by omega)).of_le
      ((Nat.cast_le (α := ℕ∞ω)).mpr (show 3 ≤ 8 - k by omega))
    change ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ spD u 5 p.1 p.2 + 5 * spD u 0 p.1 p.2 *
      spD u 3 p.1 p.2 / 3 + 10 * spD u 1 p.1 p.2 * spD u 2 p.1 p.2 / 3 +
      5 * (spD u 0 p.1 p.2) ^ 2 * spD u 1 p.1 p.2 / 6) U
    exact (((c 5 (by omega)).add (((contDiffOn_const.mul (c 0 (by omega))).mul
      (c 3 (by omega))).div_const 3)).add (((contDiffOn_const.mul (c 1 (by omega))).mul
      (c 2 (by omega))).div_const 3)).add (((contDiffOn_const.mul
      ((c 0 (by omega)).pow 2)).mul (c 1 (by omega))).div_const 6)
  refine ⟨hU, hv₀C3.congr hv₀_eq, fun ⟨t, x⟩ hp ↦ ?_⟩
  have hvt_eq : (fun τ ↦ kdvFifthOrderSymm u τ x) =ᶠ[𝓝 t] fun τ ↦ v₀ τ x :=
    by filter_upwards [nhds_slice_left hU hp] with τ hτ; exact hv₀_eq (τ, x) hτ
  have hvx_eq : kdvFifthOrderSymm u t =ᶠ[𝓝 x] v₀ t :=
    by filter_upwards [nhds_slice_right hU hp] with y hy; exact hv₀_eq (t, y) hy
  have hDt (k : ℕ) (hk : k ≤ 7) := spD_hasDerivAt_t 8 (k := k) hU hu8 (by omega) hp
  have hDx (k : ℕ) (hk : k ≤ 7) := spD_hasDerivAt_x 8 (k := k) hU hu8 (by omega) hp
  have hv₀_t : dt v₀ t x = dt (spD u 5) t x + 5 * (dt (spD u 0) t x * spD u 3 t x +
      spD u 0 t x * dt (spD u 3) t x) / 3 + 10 * (dt (spD u 1) t x * spD u 2 t x +
      spD u 1 t x * dt (spD u 2) t x) / 3 + 5 * (2 * spD u 0 t x * dt (spD u 0) t x *
      spD u 1 t x + spD u 0 t x ^ 2 * dt (spD u 1) t x) / 6 := by
    rw [dt_def, ((((hDt 5 (by omega)).fun_add ((((hasDerivAt_const t 5).fun_mul
      (hDt 0 (by omega))).fun_mul (hDt 3 (by omega))).div_const 3)).fun_add
      ((((hasDerivAt_const t 10).fun_mul (hDt 1 (by omega))).fun_mul (hDt 2 (by omega))).div_const
      3)).fun_add ((((hasDerivAt_const t 5).fun_mul ((hDt 0 (by omega)).fun_pow 2)).fun_mul
      (hDt 1 (by omega))).div_const 6)).deriv]; ring
  have hv₀_x : dx v₀ t x = spD u 6 t x + 5 * (spD u 1 t x * spD u 3 t x +
      spD u 0 t x * spD u 4 t x) / 3 + 10 * (spD u 2 t x ^ 2 + spD u 1 t x * spD u 3 t x) / 3 +
      5 * (2 * spD u 0 t x * spD u 1 t x ^ 2 + spD u 0 t x ^ 2 * spD u 2 t x) / 6 := by
    rw [dx_def, ((((hDx 5 (by omega)).fun_add ((((hasDerivAt_const x 5).fun_mul
      (hDx 0 (by omega))).fun_mul (hDx 3 (by omega))).div_const 3)).fun_add
      ((((hasDerivAt_const x 10).fun_mul (hDx 1 (by omega))).fun_mul (hDx 2 (by omega))).div_const
      3)).fun_add ((((hasDerivAt_const x 5).fun_mul ((hDx 0 (by omega)).fun_pow 2)).fun_mul
      (hDx 1 (by omega))).div_const 6)).deriv]; ring
  have hv₀_xxx : dxxx v₀ t x = spD u 8 t x + 5 * (spD u 0 t x * spD u 6 t x +
      3 * spD u 1 t x * spD u 5 t x + 3 * spD u 2 t x * spD u 4 t x + spD u 3 t x ^ 2) / 3 +
      10 * (spD u 1 t x * spD u 5 t x + 3 * spD u 2 t x * spD u 4 t x + 3 * spD u 3 t x ^ 2 +
      spD u 4 t x * spD u 2 t x) / 3 + 5 * (spD u 0 t x ^ 2 * spD u 4 t x +
      6 * spD u 0 t x * spD u 1 t x * spD u 3 t x + 3 * (2 * spD u 0 t x * spD u 2 t x +
      2 * spD u 1 t x ^ 2) * spD u 2 t x + (2 * spD u 0 t x * spD u 3 t x +
      6 * spD u 1 t x * spD u 2 t x) * spD u 1 t x) / 6 := by
    have hc (k : ℕ) (hk : k ≤ 5) := spD_sliceC 8 (k := k) hU hu8 (m := 3) (by omega) hp
    have h00 := (hc 0 (by omega)).mul (hc 0 (by omega))
    have h03 := ((contDiffAt_const (c := (5 : ℝ))).mul ((hc 0 (by omega)).mul
      (hc 3 (by omega)))).div_const 3
    have h12 := ((contDiffAt_const (c := (10 : ℝ))).mul ((hc 1 (by omega)).mul
      (hc 2 (by omega)))).div_const 3
    have hd1 : deriv (fun y ↦ spD u 0 t y * spD u 0 t y) x = 2 * spD u 0 t x * spD u 1 t x := by
      rw [deriv_mul_of_contDiffAt ((hc 0 (by omega)).of_le (by norm_num))
        ((hc 0 (by omega)).of_le (by norm_num)), show spD u 0 t = u t from iteratedDeriv_zero,
        spD, iteratedDeriv_one]; ring
    have hd2 : iteratedDeriv 2 (fun y ↦ spD u 0 t y * spD u 0 t y) x =
        2 * spD u 0 t x * spD u 2 t x + 2 * spD u 1 t x ^ 2 := by
      rw [iteratedDeriv_two_mul ((hc 0 (by omega)).of_le (by norm_num))
        ((hc 0 (by omega)).of_le (by norm_num)), show spD u 0 t = u t from iteratedDeriv_zero]
      simp only [spD, iteratedDeriv_one]; ring
    rw [dxxx_def, show v₀ t = fun y ↦ (spD u 5 t y + 5 * (spD u 0 t y * spD u 3 t y) / 3 +
        10 * (spD u 1 t y * spD u 2 t y) / 3) + 5 * (spD u 0 t y * spD u 0 t y *
        spD u 1 t y) / 6 by ext y; dsimp [v₀]; ring, iteratedDeriv_fun_add
      (((hc 5 (by omega)).add h03).add h12) (((contDiffAt_const (c := (5 : ℝ))).mul (h00.mul
        (hc 1 (by omega)))).div_const 6), iteratedDeriv_fun_add ((hc 5 (by omega)).add h03) h12,
      iteratedDeriv_fun_add (hc 5 (by omega)) h03, iteratedDeriv_div_const,
      iteratedDeriv_const_mul_field, iteratedDeriv_div_const, iteratedDeriv_const_mul_field,
      iteratedDeriv_div_const, iteratedDeriv_const_mul_field, d3_spD_mul 8 hU hu8 hp (by omega)
        (by omega), d3_spD_mul 8 hU hu8 hp (by omega) (by omega), iteratedDeriv_three_mul h00
        (hc 1 (by omega)), hd1, hd2, d3_spD_mul 8 hU hu8 hp (by omega) (by omega)]
    simp only [spD, iteratedDeriv_zero, ← iteratedDeriv_succ, iteratedDeriv_comp_iteratedDeriv]
    ring
  rw [dt_apply, hvt_eq.deriv_eq, ← dt_apply, dx_apply, hvx_eq.deriv_eq, ← dx_apply, dxxx_apply,
    hvx_eq.iteratedDeriv_eq 3, ← dxxx_apply, hv₀_eq (t, x) hp, hv₀_t, hv₀_x, hv₀_xxx,
    kdv_dt_D0 8 hU hu8 (by omega) hpde hp, kdv_dt_D1 8 hU hu8 (by omega) hpde hp,
    kdv_dt_iteratedDeriv 8 (k := 2) hU hu8 (by omega) hpde hp, iteratedDeriv_two_mul
    (spD_sliceC 8 (k := 0) (m := 2) hU hu8 (by omega) hp)
    (spD_sliceC 8 (k := 1) (m := 2) hU hu8 (by omega) hp),
    kdv_dt_D3 8 hU hu8 (by omega) hpde hp, kdv_dt_iteratedDeriv 8 (k := 5) hU hu8 (by omega) hpde
    hp, iteratedDeriv_five_mul (spD_sliceC 8 (k := 0) (m := 5) hU hu8 (by omega) hp)
    (spD_sliceC 8 (k := 1) (m := 5) hU hu8 (by omega) hp)]
  simp only [spD, v₀, dx_def, iteratedDeriv_zero, iteratedDeriv_comp_iteratedDeriv,
    ← iteratedDeriv_one, Nat.reduceAdd]; ring
/-- Classical dilatation (scaling) symmetry flow of the KdV equation:
`2 u + x uₓ - 3 t (uₓₓₓ + u uₓ)`. -/
noncomputable def kdvDilatationSymm (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  2 * u t x + x * dx u t x - 3 * t * (dxxx u t x + u t x * dx u t x)
theorem kdvDilatationSymm_def (u : ℝ → ℝ → ℝ) (t x : ℝ) : kdvDilatationSymm u t x =
    2 * u t x + x * dx u t x - 3 * t * (dxxx u t x + u t x * dx u t x) := rfl
@[simp] theorem kdvDilatationSymm_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) : kdvDilatationSymm u t x =
    2 * u t x + x * dx u t x - 3 * t * (dxxx u t x + u t x * dx u t x) := rfl
/-- Along a KdV solution `u`, the scaling family `λ ↦ λ² u(λ³ t, λ x)` has derivative at `λ = 1`
equal to `kdvDilatationSymm u t x`. -/
theorem hasDerivAt_scaling_eq_kdvDilatationSymm {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hkdv : IsKdVSol u U) {t x : ℝ} (hp : (t, x) ∈ U) :
    HasDerivAt (fun lam : ℝ ↦ lam ^ 2 * u (lam ^ 3 * t) (lam * x))
      (kdvDilatationSymm u t x) 1 := by
  rcases hkdv with ⟨hU, hu3, hpde⟩
  have hdiff := (hu3.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hpow : HasDerivAt (fun lam : ℝ ↦ lam ^ 3 * t) (3 * t) 1 :=
    ((hasDerivAt_pow 3 (1 : ℝ)).mul_const t).congr_deriv (by ring)
  have hlin : HasDerivAt (fun lam : ℝ ↦ lam * x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const x
  have hcurve : HasDerivAt (fun lam : ℝ ↦ (lam ^ 3 * t, lam * x)) (3 * t, x) 1 := hpow.prodMk hlin
  have hcomp : HasDerivAt (fun lam : ℝ ↦ u (lam ^ 3 * t) (lam * x))
      (fderiv ℝ (Function.uncurry u) (t, x) (3 * t, x)) 1 := by
    simpa [Function.comp_def] using (by simpa using hdiff.hasFDerivAt : HasFDerivAt
      (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (t, x))
      (1 ^ 3 * t, 1 * x)).comp_hasDerivAt 1 hcurve
  have hu_deriv : HasDerivAt (fun lam : ℝ ↦ u (lam ^ 3 * t) (lam * x))
      (3 * t * dt u t x + x * dx u t x) 1 := by
    refine hcomp.congr_deriv ?_
    rw [show ((3 * t, x) : ℝ × ℝ) = (3 * t) • (1, 0) + x • (0, 1) by ext <;> simp, map_add,
      map_smul, map_smul, (TauCeti.hasDerivAt_parameterCurve_uncurry hdiff).deriv.symm,
      (TauCeti.hasDerivAt_timeSlice_uncurry hdiff).deriv.symm, ← dt_apply, ← dx_apply, smul_eq_mul,
      smul_eq_mul]
  refine ((hasDerivAt_pow 2 (1 : ℝ)).fun_mul hu_deriv).congr_deriv ?_
  rw [show dt u t x = -(dxxx u t x + u t x * dx u t x) by linarith [hpde (t, x) hp]]
  simp only [one_pow, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  dsimp only [kdvDilatationSymm]; ring

/-- Derivative version of `hasDerivAt_scaling_eq_kdvDilatationSymm`. -/
theorem deriv_scaling_eq_kdvDilatationSymm {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hkdv : IsKdVSol u U) {t x : ℝ} (hp : (t, x) ∈ U) :
    deriv (fun lam : ℝ ↦ lam ^ 2 * u (lam ^ 3 * t) (lam * x)) 1 = kdvDilatationSymm u t x :=
  (hasDerivAt_scaling_eq_kdvDilatationSymm hkdv hp).deriv

/-- The classical dilatation symmetry `kdvDilatationSymm u` solves the linearized KdV equation
whenever `u` is a `C⁶` solution of the KdV equation. -/
theorem isLinearizedKdVSol_dilatationSymm {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hu6 : ContDiffOn ℝ 6 (Function.uncurry u) U) (hkdv : IsKdVSol u U) :
    IsLinearizedKdVSol u (kdvDilatationSymm u) U := by
  rcases hkdv with ⟨hU, _, hpde⟩
  have hvC3 : ContDiffOn ℝ 3 (Function.uncurry (kdvDilatationSymm u)) U := by
    have c (k : ℕ) (hk : k ≤ 3) := (spD_contDiffOn 6 (k := k) hU hu6 (by omega)).of_le
      ((Nat.cast_le (α := ℕ∞ω)).mpr (show 3 ≤ 6 - k by omega))
    rw [show Function.uncurry (kdvDilatationSymm u) = fun p : ℝ × ℝ ↦ 2 * spD u 0 p.1 p.2 +
        p.2 * spD u 1 p.1 p.2 - 3 * p.1 * (spD u 3 p.1 p.2 + spD u 0 p.1 p.2 * spD u 1 p.1 p.2)
      by ext ⟨τ, y⟩; dsimp [kdvDilatationSymm, spD, dx, dxxx]; simp only [iteratedDeriv_zero,
        iteratedDeriv_one]]
    exact ((contDiffOn_const.mul (c 0 (by omega))).add (contDiffOn_snd.mul (c 1 (by omega)))).sub
      ((contDiffOn_const.mul contDiffOn_fst).mul ((c 3 (by omega)).add
        ((c 0 (by omega)).mul (c 1 (by omega)))))
  refine ⟨hU, hvC3, fun ⟨t, x⟩ hp ↦ ?_⟩
  have hDt (k : ℕ) (hk : k ≤ 5) := spD_hasDerivAt_t 6 (k := k) hU hu6 (by omega) hp
  have hDx (k : ℕ) (hk : k ≤ 5) := spD_hasDerivAt_x 6 (k := k) hU hu6 (by omega) hp
  have hv_rew : kdvDilatationSymm u = fun τ y ↦ 2 * spD u 0 τ y + y * spD u 1 τ y -
      3 * τ * (spD u 3 τ y + spD u 0 τ y * spD u 1 τ y) := by
    ext τ y; dsimp [kdvDilatationSymm, spD, dx, dxxx]; simp only [iteratedDeriv_zero,
      iteratedDeriv_one]
  have hvt : dt (kdvDilatationSymm u) t x = 2 * dt (spD u 0) t x + x * dt (spD u 1) t x -
      (3 * (spD u 3 t x + spD u 0 t x * spD u 1 t x) + 3 * t * (dt (spD u 3) t x +
        dt (spD u 0) t x * spD u 1 t x + spD u 0 t x * dt (spD u 1) t x)) := by
    rw [hv_rew, dt_def, ((((hasDerivAt_const t 2).fun_mul (hDt 0 (by omega))).fun_add
      ((hasDerivAt_const t x).fun_mul (hDt 1 (by omega)))).fun_sub (((hasDerivAt_const t 3).fun_mul
      (hasDerivAt_id' t)).fun_mul ((hDt 3 (by omega)).fun_add ((hDt 0 (by omega)).fun_mul
      (hDt 1 (by omega)))))).deriv]; ring
  have hvx : dx (kdvDilatationSymm u) t x = 3 * spD u 1 t x + x * spD u 2 t x -
      3 * t * (spD u 4 t x + spD u 1 t x ^ 2 + spD u 0 t x * spD u 2 t x) := by
    rw [hv_rew, dx_def, ((((hasDerivAt_const x 2).fun_mul (hDx 0 (by omega))).fun_add
      ((hasDerivAt_id' x).fun_mul (hDx 1 (by omega)))).fun_sub ((hasDerivAt_const x (3 * t)).fun_mul
      ((hDx 3 (by omega)).fun_add ((hDx 0 (by omega)).fun_mul (hDx 1 (by omega)))))).deriv]; ring
  have hvxxx : dxxx (kdvDilatationSymm u) t x = 5 * spD u 3 t x + x * spD u 4 t x - 3 * t *
      (spD u 6 t x + spD u 0 t x * spD u 4 t x + 4 * spD u 1 t x * spD u 3 t x +
        3 * spD u 2 t x ^ 2) := by
    have hc (k : ℕ) (hk : k ≤ 3) := spD_sliceC 6 (k := k) hU hu6 (m := 3) (by omega) hp
    have hx_id : ContDiffAt ℝ 3 (fun y : ℝ ↦ y) x := contDiffAt_id
    have hx1 := hx_id.mul (hc 1 (by omega)); have h01 := (hc 0 (by omega)).mul (hc 1 (by omega))
    have hx2 : iteratedDeriv 2 (fun y : ℝ ↦ y) x = 0 := by
      rw [iteratedDeriv_succ']; simp [iteratedDeriv_const]
    have hx3 : iteratedDeriv 3 (fun y : ℝ ↦ y) x = 0 := by
      rw [iteratedDeriv_succ']; simp [iteratedDeriv_const]
    rw [dxxx_def, hv_rew, iteratedDeriv_fun_sub ((contDiffAt_const.mul (hc 0 (by omega))).add hx1)
        (contDiffAt_const.mul ((hc 3 (by omega)).add h01)), iteratedDeriv_fun_add
      (contDiffAt_const.mul (hc 0 (by omega))) hx1, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_add (hc 3 (by omega)) h01,
      d3_spD_mul 6 hU hu6 hp (by omega) (by omega), iteratedDeriv_three_mul hx_id (hc 1 (by omega)),
      hx2, hx3]
    simp only [spD, deriv_id'', iteratedDeriv_zero, ← iteratedDeriv_succ,
      iteratedDeriv_comp_iteratedDeriv]; ring
  rw [hvt, hvx, hvxxx, kdv_dt_D0 6 hU hu6 (by omega) hpde hp,
    kdv_dt_D1 6 hU hu6 (by omega) hpde hp, kdv_dt_D3 6 hU hu6 (by omega) hpde hp]
  dsimp [kdvDilatationSymm, spD, dx, dxxx]; simp only [iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Solution predicate for the stationary fifth-order symmetry ODE
`kdvFifthOrderSymm u + (σ / 6) kdvDilatationSymm u = 0` with `σ ∈ {1, -1}` on `U`. -/
def IsFifthOrderSymmODESol (σ : ℝ) (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ (σ = 1 ∨ σ = -1) ∧ ContDiffOn ℝ 5 (Function.uncurry u) U ∧
    ∀ p ∈ U, kdvFifthOrderSymm u p.1 p.2 + σ * kdvDilatationSymm u p.1 p.2 / 6 = 0
theorem isFifthOrderSymmODESol_def (σ : ℝ) (u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsFifthOrderSymmODESol σ u U ↔ IsOpen U ∧ (σ = 1 ∨ σ = -1) ∧
      ContDiffOn ℝ 5 (Function.uncurry u) U ∧
      ∀ p ∈ U, kdvFifthOrderSymm u p.1 p.2 + σ * kdvDilatationSymm u p.1 p.2 / 6 = 0 := Iff.rfl

/-- Any linear combination `a • v₁ + b • v₂` of linearized KdV solutions is a linearized KdV
solution on `U`. -/
theorem isLinearizedKdVSol_linear_comb {u v₁ v₂ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (a b : ℝ) (hv₁ : IsLinearizedKdVSol u v₁ U) (hv₂ : IsLinearizedKdVSol u v₂ U) :
    IsLinearizedKdVSol u (fun t x ↦ a * v₁ t x + b * v₂ t x) U := by
  rcases hv₁ with ⟨hU, hv₁C3, hpde₁⟩; rcases hv₂ with ⟨_, hv₂C3, hpde₂⟩
  let v : ℝ → ℝ → ℝ := fun t x ↦ a * v₁ t x + b * v₂ t x
  refine ⟨hU, (contDiffOn_const.mul hv₁C3).add (contDiffOn_const.mul hv₂C3), fun ⟨t, x⟩ hp ↦ ?_⟩
  rw [show dt v t x = a * dt v₁ t x + b * dt v₂ t x from ((hasDerivAt_dt_const_mul (hasDerivAt_dt
    (by norm_num) hU hv₁C3 hp)).fun_add (hasDerivAt_dt_const_mul (hasDerivAt_dt (by norm_num) hU
    hv₂C3 hp))).deriv, show dx v t x = a * dx v₁ t x + b * dx v₂ t x from ((hasDerivAt_dx_const_mul
    (hasDerivAt_dx (by norm_num) hU hv₁C3 hp)).fun_add (hasDerivAt_dx_const_mul (hasDerivAt_dx
    (by norm_num) hU hv₂C3 hp))).deriv, show dxxx v t x = a * dxxx v₁ t x + b * dxxx v₂ t x by
    rw [dxxx_def, show v t = fun y ↦ a * v₁ t y + b * v₂ t y from rfl, iteratedDeriv_fun_add
      (contDiffAt_const.mul (contDiffAt_slice_right hU hv₁C3 hp))
      (contDiffAt_const.mul (contDiffAt_slice_right hU hv₂C3 hp)), iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]; rfl]
  dsimp only [v]; linear_combination a * hpde₁ (t, x) hp + b * hpde₂ (t, x) hp

/-- Solution predicate for Garifullin's first non-autonomous ODE system (`+` sign) on `S ⊆ ℝ`. -/
def IsGarifullinSystemPlusSol (A B : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsOpen S ∧ DifferentiableOn ℝ A S ∧ DifferentiableOn ℝ B S ∧
    ∀ s ∈ S, A s + 2 * s ≠ 0 ∧
      -576 * A s ^ 3 + 504 * A s ^ 2 - 126 * A s + 48 * s * A s + 8 * B s - 12 * s + 9 ≠ 0 ∧
      deriv A s = (2 * A s - 1) * (-288 * A s ^ 3 + 192 * A s ^ 2 + 24 * s * A s - 27 * A s -
        4 * s + 4 * B s) / ((A s + 2 * s) * (-576 * A s ^ 3 + 504 * A s ^ 2 - 126 * A s +
        48 * s * A s + 8 * B s - 12 * s + 9)) ∧
      deriv B s = (36 * A s + 3 * s - 54 * A s ^ 2 - 9 / 2) * deriv A s +
        (108 * A s ^ 3 - 108 * A s ^ 2 - 6 * s * A s + 6 * B s + 27 * A s + 4 * s) /
          (2 * A s + 4 * s)

theorem isGarifullinSystemPlusSol_def (A B : ℝ → ℝ) (S : Set ℝ) :
    IsGarifullinSystemPlusSol A B S ↔ IsOpen S ∧ DifferentiableOn ℝ A S ∧
      DifferentiableOn ℝ B S ∧ ∀ s ∈ S, A s + 2 * s ≠ 0 ∧
        -576 * A s ^ 3 + 504 * A s ^ 2 - 126 * A s + 48 * s * A s + 8 * B s - 12 * s + 9 ≠ 0 ∧
        deriv A s = (2 * A s - 1) * (-288 * A s ^ 3 + 192 * A s ^ 2 + 24 * s * A s - 27 * A s -
          4 * s + 4 * B s) / ((A s + 2 * s) * (-576 * A s ^ 3 + 504 * A s ^ 2 - 126 * A s +
          48 * s * A s + 8 * B s - 12 * s + 9)) ∧
        deriv B s = (36 * A s + 3 * s - 54 * A s ^ 2 - 9 / 2) * deriv A s +
          (108 * A s ^ 3 - 108 * A s ^ 2 - 6 * s * A s + 6 * B s + 27 * A s + 4 * s) /
            (2 * A s + 4 * s) := Iff.rfl

/-- Solution predicate for Garifullin's second non-autonomous ODE system (`-` sign) on `S ⊆ ℝ`. -/
def IsGarifullinSystemMinusSol (A B : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsOpen S ∧ DifferentiableOn ℝ A S ∧ DifferentiableOn ℝ B S ∧
    ∀ s ∈ S, A s - 2 * s ≠ 0 ∧
      -576 * A s ^ 3 + 504 * A s ^ 2 - 126 * A s - 48 * s * A s + 8 * B s + 12 * s + 9 ≠ 0 ∧
      deriv A s = (2 * A s - 1) * (288 * A s ^ 3 - 192 * A s ^ 2 + 24 * s * A s + 27 * A s -
        4 * s - 4 * B s) / ((A s - 2 * s) * (-576 * A s ^ 3 + 504 * A s ^ 2 - 126 * A s -
        48 * s * A s + 8 * B s + 12 * s + 9)) ∧
      deriv B s = (36 * A s - 3 * s - 54 * A s ^ 2 - 9 / 2) * deriv A s -
        (108 * A s ^ 3 - 108 * A s ^ 2 + 6 * s * A s + 6 * B s + 27 * A s - 4 * s) /
          (2 * A s - 4 * s)

theorem isGarifullinSystemMinusSol_def (A B : ℝ → ℝ) (S : Set ℝ) :
    IsGarifullinSystemMinusSol A B S ↔ IsOpen S ∧ DifferentiableOn ℝ A S ∧
      DifferentiableOn ℝ B S ∧ ∀ s ∈ S, A s - 2 * s ≠ 0 ∧
        -576 * A s ^ 3 + 504 * A s ^ 2 - 126 * A s - 48 * s * A s + 8 * B s + 12 * s + 9 ≠ 0 ∧
        deriv A s = (2 * A s - 1) * (288 * A s ^ 3 - 192 * A s ^ 2 + 24 * s * A s + 27 * A s -
          4 * s - 4 * B s) / ((A s - 2 * s) * (-576 * A s ^ 3 + 504 * A s ^ 2 - 126 * A s -
          48 * s * A s + 8 * B s + 12 * s + 9)) ∧
        deriv B s = (36 * A s - 3 * s - 54 * A s ^ 2 - 9 / 2) * deriv A s -
          (108 * A s ^ 3 - 108 * A s ^ 2 + 6 * s * A s + 6 * B s + 27 * A s - 4 * s) /
            (2 * A s - 4 * s) := Iff.rfl

/-- Time-reversal symmetry `s ↦ -s` identifies Garifullin's second (`-`) system with his first
(`+`) system. -/
theorem isGarifullinSystemMinusSol_iff_comp_neg (A B : ℝ → ℝ) (S : Set ℝ) :
    IsGarifullinSystemMinusSol A B S ↔
      IsGarifullinSystemPlusSol (fun s ↦ A (-s)) (fun s ↦ B (-s)) (Neg.neg ⁻¹' S) := by
  have hdn (f : ℝ → ℝ) (s : ℝ) : deriv (fun τ ↦ f (-τ)) s = -deriv f (-s) := by
    simpa [Function.comp_def, smul_eq_mul] using iteratedDeriv_comp_neg 1 f s
  have hda (f : ℝ → ℝ) (s : ℝ) : deriv f s = -deriv (fun τ ↦ f (-τ)) (-s) := by
    rw [hdn f (-s), neg_neg, neg_neg]
  refine ⟨fun ⟨hS, hA, hB, hsys⟩ ↦ ⟨continuous_neg.isOpen_preimage S hS,
    hA.comp (differentiableOn_neg _) fun _ hs ↦ hs,
    hB.comp (differentiableOn_neg _) fun _ hs ↦ hs, fun s hs ↦ by
      obtain ⟨h1, h2, hA', hB'⟩ := hsys (-s) hs
      exact ⟨by convert h1 using 1; ring, by convert h2 using 1; ring,
        by rw [hdn A s, hA']; ring, by rw [hdn B s, hdn A s, hB']; ring⟩⟩,
    fun ⟨hS, hA, hB, hsys⟩ ↦ ⟨by
      have hpre : (Neg.neg ⁻¹' (Neg.neg ⁻¹' S)) = S := by
        ext x
        simp only [Set.mem_preimage, neg_neg]
      rw [← hpre]
      exact continuous_neg.isOpen_preimage (Neg.neg ⁻¹' S) hS,
    by simpa [Function.comp_def, neg_neg] using
      hA.comp (differentiableOn_neg _) fun s (hs : s ∈ S) ↦ by simpa using hs,
    by simpa [Function.comp_def, neg_neg] using
      hB.comp (differentiableOn_neg _) fun s (hs : s ∈ S) ↦ by simpa using hs, fun s hs ↦ by
      obtain ⟨h1, h2, hA', hB'⟩ := hsys (-s) (by simpa using hs)
      simp only [neg_neg] at h1 h2 hA' hB'
      exact ⟨by convert h1 using 1; ring, by convert h2 using 1; ring,
        by rw [hda A s, hA']; ring, by rw [hda B s, hda A s, hB']; ring⟩⟩⟩

/-! ### Non-vacuity and sanity witnesses -/

/-- Constant sequences solve the Volterra chain, and affine profiles solve the Toda chain. -/
theorem isVolterraChainSol_const (c₀ : ℝ) : IsVolterraChainSol (fun _ _ ↦ c₀) Set.univ :=
  ⟨isOpen_univ, fun _ _ _ ↦ by simp⟩
theorem isTodaChainSol_affine (a b : ℝ) :
    IsTodaChainSol (fun n t ↦ a * (n : ℝ) + b * t) Set.univ := ⟨isOpen_univ, fun n t _ ↦ by
  have hd : deriv (fun τ ↦ a * (n : ℝ) + b * τ) = fun _ ↦ b := funext fun τ ↦
    (((hasDerivAt_const τ (a * (n : ℝ))).fun_add ((hasDerivAt_const τ b).fun_mul
      (hasDerivAt_id' τ))).congr_deriv (by ring)).deriv
  rw [hd, deriv_const', show a * ((n + 1 : ℤ) : ℝ) + b * t - (a * (n : ℝ) + b * t) =
    a * (n : ℝ) + b * t - (a * ((n - 1 : ℤ) : ℝ) + b * t) by push_cast; ring, sub_self]⟩

/-- The zero function solves KdV globally on `ℝ × ℝ`, but fails higher Painlevé I at `x ≠ 0`. -/
theorem isKdVSol_zero : IsKdVSol (fun _ _ ↦ 0) Set.univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ ↦ by simp [dt_apply, dx_apply, dxxx_apply]⟩
theorem not_isHigherPainleveISol_zero {t x : ℝ} (hx : x ≠ 0) :
    higherPainleveILHS (fun _ _ ↦ 0) t x ≠ 0 := by
  simp only [higherPainleveILHS_apply, dxxxx_apply, dxx_apply, dx_apply,
    iteratedDeriv_const, deriv_const']; norm_num; exact hx

/-- The self-similar rarefaction profile `u(t, x) = x / t` solves KdV, small-dispersion KdV,
and Hopf on `{p : ℝ × ℝ | 0 < p.1}`. -/
theorem isSmallDispKdVSol_div_t (ε : ℝ) :
    IsSmallDispKdVSol ε (fun t x ↦ x / t) {p : ℝ × ℝ | 0 < p.1} :=
  ⟨isOpen_lt continuous_const continuous_fst, contDiffOn_snd.div contDiffOn_fst fun _ hp ↦ hp.ne',
    fun ⟨t, x⟩ hp ↦ by
      have ht : t ≠ 0 := ne_of_gt hp
      have hdt : dt (fun τ y ↦ y / τ) t x = -x / t ^ 2 := by simp [div_eq_mul_inv]
      have hdx (y : ℝ) : deriv (fun z ↦ z / t) y = 1 / t :=
        ((hasDerivAt_id' y).div_const t).deriv.trans (by ring)
      have hxxx : dxxx (fun τ y ↦ y / τ) t x = 0 := by
        rw [dxxx_def, show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', funext hdx]
        simp [iteratedDeriv_const]
      rw [hdt, dx_def, hdx x, hxxx]; field_simp [ht]; ring⟩
theorem isKdVSol_div_t : IsKdVSol (fun t x ↦ x / t) {p : ℝ × ℝ | 0 < p.1} :=
  (isKdVSol_iff_isSmallDispKdVSol_one _ _).mpr (isSmallDispKdVSol_div_t 1)
theorem isHopfSol_div_t : IsHopfSol (fun t x ↦ x / t) {p : ℝ × ℝ | 0 < p.1} :=
  ⟨(isSmallDispKdVSol_div_t 0).1, (isSmallDispKdVSol_div_t 0).2.1.of_le (by norm_num),
    fun p hp ↦ by simpa using (isSmallDispKdVSol_div_t 0).2.2 p hp⟩
/-- The quadratic heat polynomial `Λ(t, x) = x² + 2 ε² t` solves the heat equation on `ℝ × ℝ`,
and yields a Burgers solution via Cole–Hopf on `{p | 0 < p.1 ∧ 0 < p.2}`. -/
theorem isHeatSol_quadratic (ε : ℝ) : IsHeatSol ε (fun t x ↦ x ^ 2 + 2 * ε ^ 2 * t) Set.univ :=
  ⟨isOpen_univ, (contDiffOn_snd.pow 2).add (contDiffOn_const.mul contDiffOn_fst), fun ⟨t, x⟩ _ ↦ by
    have hdt : dt (fun τ y ↦ y ^ 2 + 2 * ε ^ 2 * τ) t x = 2 * ε ^ 2 := ((hasDerivAt_const t
      (x ^ 2)).fun_add ((hasDerivAt_const t (2 * ε ^ 2)).fun_mul (hasDerivAt_id' t))).deriv.trans
      (by ring)
    have hdx : dx (fun τ y ↦ y ^ 2 + 2 * ε ^ 2 * τ) t = fun y ↦ 2 * y := funext fun y ↦
      (((hasDerivAt_pow 2 y).fun_add (hasDerivAt_const y (2 * ε ^ 2 * t))).congr_deriv
        (by simp)).deriv
    have h2 : deriv (fun y : ℝ ↦ 2 * y) x = 2 := by
      simp [((hasDerivAt_const x (2 : ℝ)).fun_mul (hasDerivAt_id' x)).deriv]
    rw [hdt, dxx_eq_deriv_dx, hdx, h2]; ring⟩
theorem isBurgersSol_coleHopf_quadratic (ε : ℝ) :
    IsBurgersSol ε (fun t x ↦ -2 * ε ^ 2 * dx (fun τ y ↦ y ^ 2 + 2 * ε ^ 2 * τ) t x /
      (x ^ 2 + 2 * ε ^ 2 * t)) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  isBurgersSol_coleHopf ⟨(isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd), (isHeatSol_quadratic ε).2.1.mono (subset_univ _),
    fun p _ ↦ (isHeatSol_quadratic ε).2.2 p (mem_univ _)⟩ fun p hp ↦
      ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp.2) (by positivity [hp.1.le]))
/-- Plane-wave witness `(h = 1, φ = 2 δ t)` for Madelung and semiclassical NLS (`ε ≠ 0`). -/
theorem isMadelungSystemSol_plane_wave (ε δ : ℝ) :
    IsMadelungSystemSol ε δ (fun _ _ ↦ 1) (fun t _ ↦ 2 * δ * t) Set.univ :=
  ⟨isOpen_univ, contDiffOn_const, contDiffOn_const.mul contDiffOn_fst, fun _ _ ↦ zero_lt_one,
    fun ⟨t, _⟩ _ ↦ ⟨by simp [dt_apply, dx_apply], by
      have hdt : deriv (fun τ : ℝ ↦ 2 * δ * τ) t = 2 * δ :=
        (((hasDerivAt_const t (2 * δ)).fun_mul (hasDerivAt_id' t)).congr_deriv (by ring)).deriv
      simp [dt_apply, dx_apply, hdt]⟩⟩
theorem isSemiclassicalNLSSol_plane_wave {ε : ℝ} (hε : ε ≠ 0) (δ : ℝ) :
    IsSemiclassicalNLSSol ε δ
      (fun t _ ↦ (Real.sqrt 1 : ℂ) * Complex.exp (Complex.I * ((2 * δ * t / ε : ℝ) : ℂ)))
      Set.univ :=
  isSemiclassicalNLSSol_madelung hε (isMadelungSystemSol_plane_wave ε δ)
/-- Global mutually inverse hodograph witness for `δ ≠ 0`. -/
theorem isHodographLinearSol_explicit (δ : ℝ) :
    IsHodographLinearSol δ (fun _ v ↦ v) (fun h v ↦ 4 * δ * h + v ^ 2 / 2) Set.univ :=
  ⟨isOpen_univ, contDiffOn_snd, (contDiffOn_const.mul contDiffOn_fst).add
    ((contDiffOn_snd.pow 2).div_const 2), fun ⟨h, v⟩ _ ↦ by
      rw [show dt (fun h v ↦ 4 * δ * h + v ^ 2 / 2) h v = 4 * δ from (((hasDerivAt_const h
        (4 * δ)).fun_mul (hasDerivAt_id' h)).fun_add (hasDerivAt_const h (v ^ 2 / 2))).deriv.trans
        (by ring), show dx (fun h v ↦ 4 * δ * h + v ^ 2 / 2) h v = v from ((hasDerivAt_const v
        (4 * δ * h)).fun_add ((hasDerivAt_pow 2 v).div_const 2)).deriv.trans (by simp),
        show dt (fun _ v ↦ v) h v = 0 from (hasDerivAt_const h v).deriv,
        show dx (fun _ v ↦ v) h v = 1 from (hasDerivAt_id' v).deriv]
      exact ⟨by ring, by ring⟩⟩
theorem isHydrodynamicSystemSol_explicit {δ : ℝ} (hδ : δ ≠ 0) :
    IsHydrodynamicSystemSol δ (fun t x ↦ (x - t ^ 2 / 2) / (4 * δ)) (fun t _ ↦ t) Set.univ :=
  isHydrodynamicSystemSol_of_hodograph isOpen_univ isOpen_univ
    ((contDiffOn_snd.sub ((contDiffOn_fst.pow 2).div_const 2)).div_const (4 * δ)) contDiffOn_fst
    (fun _ _ ↦ ⟨mem_univ _, rfl, by field_simp; ring⟩)
    (fun _ _ ↦ ⟨mem_univ _, by field_simp; ring, rfl⟩) (isHodographLinearSol_explicit δ)
/-- The zero function solves the fifth-order symmetry ODE for both `σ = 1` and `σ = -1`. -/
theorem isFifthOrderSymmODESol_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsFifthOrderSymmODESol σ (fun _ _ ↦ 0) Set.univ :=
  ⟨isOpen_univ, hσ, contDiffOn_const, fun _ _ ↦ by
    simp [kdvFifthOrderSymm_def, dx_apply, dxx_apply, dxxx_apply, dxxxx_apply]⟩
private lemma isGarifullinSystemPlusSol_half_linear {S : Set ℝ} (hS : IsOpen S)
    (hnondeg : ∀ s ∈ S, (1 / 2 : ℝ) + 2 * s ≠ 0 ∧ 8 * s - 2 / 3 ≠ 0) :
    IsGarifullinSystemPlusSol (fun _ ↦ 1 / 2) (fun s ↦ -s / 2 - 1 / 12) S :=
  ⟨hS, differentiableOn_const _, ((differentiableOn_id.neg).div_const 2).sub
    (differentiableOn_const _), fun s hs ↦ by
    obtain ⟨hd1, hd2'⟩ := hnondeg s hs
    have hden : 1 + s * 4 ≠ 0 := fun h ↦ hd1 (by linarith)
    have hdb : deriv (fun τ : ℝ ↦ -τ / 2 - 1 / 12) s = -(1 / 2) :=
      (((hasDerivAt_id' s).neg.div_const 2).fun_sub (hasDerivAt_const s (1 / 12 : ℝ))).deriv.trans
        (by ring)
    refine ⟨hd1, by rwa [show -576 * (1 / 2 : ℝ) ^ 3 + 504 * (1 / 2) ^ 2 - 126 * (1 / 2) +
      48 * s * (1 / 2) + 8 * (-s / 2 - 1 / 12) - 12 * s + 9 = 8 * s - 2 / 3 by ring],
      by rw [deriv_const s]; ring, by rw [deriv_const s, hdb]; field_simp; ring⟩⟩
/-- Explicit non-constant witnesses for Garifullin's `+` system on `(1, ∞)` and `-` system on
`(2, ∞)`. -/
theorem isGarifullinSystemPlusSol_witness :
    IsGarifullinSystemPlusSol (fun _ ↦ 1 / 2) (fun s ↦ -s / 2 - 1 / 12) (Set.Ioi 1) :=
  isGarifullinSystemPlusSol_half_linear isOpen_Ioi fun s hs ↦
    ⟨by linarith [Set.mem_Ioi.mp hs], by linarith [Set.mem_Ioi.mp hs]⟩
theorem isGarifullinSystemMinusSol_witness :
    IsGarifullinSystemMinusSol (fun _ ↦ 1 / 2) (fun s ↦ s / 2 - 1 / 12) (Set.Ioi 2) := by
  rw [isGarifullinSystemMinusSol_iff_comp_neg,
    show Neg.neg ⁻¹' Set.Ioi (2 : ℝ) = Set.Iio (-2) by ext s; simp [lt_neg]]
  exact isGarifullinSystemPlusSol_half_linear isOpen_Iio fun s hs ↦
    ⟨by linarith [Set.mem_Iio.mp hs], by linarith [Set.mem_Iio.mp hs]⟩
end Papers.arxiv_2109_06512
end
