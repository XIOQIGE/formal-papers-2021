module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Time-dependent Darboux
   transformation and supersymmetric hierarchy of Fokker-Planck equations", arXiv:2109.03854,
   https://arxiv.org/abs/2109.03854, DOI: https://doi.org/10.1016/j.cjph.2021.12.028. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03854.ShapeInvariance
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Stationary Eigenfunction Expansions and SUSY FPE Hierarchy

Formalization of the compiled Appendix (*"SUSY hierarchy of FPEs with stationary drifts"*) of
Choon-Lin Ho, *Time-dependent Darboux transformation and supersymmetric hierarchy of Fokker-Planck
equations* (`arXiv:2109.03854v2`, `main.tex`, lines 443–583).

## Main declarations

* Stationary FPE / Schrödinger (Eqs. (A1)–(A4)):
  `stationaryDrift`, `stationaryPotential`, `groundStatePhi0`, `normalizedPrepotential`,
  `integral_sq_groundStatePhi0_normalizedPrepotential`, `isFokkerPlanckSolOn_stationary_iff`,
  `isTimeDepSchrodingerSolOn_sep_iff`, `isFokkerPlanckSolOn_eigenmode`,
  `schrodingerOp_stationaryPotential_groundStatePhi0`, `isFokkerPlanckSolOn_groundStatePhi0_sq`.
* Eigenfunction expansion (Eqs. (A5)–(A6)) & OU: `eigenCoeff`, `eigenExpansionPartial`,
  `eigenExpansionSeries`, `eigenCoeff_eq_inner`, `isFokkerPlanckSolOn_eigenExpansionPartial`,
  `isFokkerPlanckSolOn_eigenExpansionSeries`, `ouPrepotential`, `ouEigenfunction`, `ouPotential`,
  `ouEigenvalue`, `ouHilbertBasis`, `ouEigenfunctionLp`, `hasSum_ouEigenfunctionLp_expansion`,
  `isFokkerPlanckSolOn_ouEigenExpansion`.
* Stationary Darboux & Appendix hierarchy (Eqs. (A9)–(A16)): `stationaryPartnerPotential`,
  `susyAnnihilationOp`, `schrodingerOp_stationaryPartnerPotential`, `susy_factorization`,
  `integral_sq_susyAnnihilationOp_eq`, `susyAnnihilationOp_ouEigenfunction_succ`,
  `stationaryPartnerPotential_eq_stationaryPotential_add`, `schrodingerOp_shapeInvariant_shift`,
  `isFokkerPlanckSolOn_paramReplace`, `susyAnnihilationOp_eigenExpansion_partial`,
  `susyAnnihilationOp_eigenExpansion_series`, `stationaryForwardStep_eq_susyAnnihilationOp`,
  `stationaryForwardStep_eq_eigenExpansion`, `isFokkerPlanckSolOn_appendixForwardHierarchySol`.
* Normalization-factor counterexample witness: `appendix_eq570_counterexample`.

## Formalization notes

* Eq. (A12) defines `\bar{\phi}_n = A_0 \phi_{n+1}` unnormalized, so
  `‖\bar{\phi}_0‖_{L^2} = \sqrt{R(a_0)} ≠ 1` when `R(a_0) ≠ 1`. Eq. (A14) and the first line of
  Eq. (A15) write `\bar{\phi}_0` instead of the normalized ground state `\bar{\phi} = e^{-W_1}`,
  whereas the second line of Eq. (A15) and Eq. (A16) use `e^{-(W_1 - R_0 t)}` directly and are
  exact. Witnessed by `appendix_eq570_counterexample` on stationary OU at `γ = 4`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2109_03854

/-! ### 1. Stationary FPE, Stationary Schrödinger Operator, and Ground State -/

section StationaryCorrespondence

/-- Stationary Fokker–Planck drift `D^(1)(x) = -2 W'(x)` (`\label{FPE}`). -/
@[expose] noncomputable def stationaryDrift (W : ℝ → ℝ) (x : ℝ) : ℝ := -2 * deriv W x
/-- Definitional unfolding of `stationaryDrift`. -/
theorem stationaryDrift_def (W : ℝ → ℝ) (x : ℝ) : stationaryDrift W x = -2 * deriv W x := rfl
/-- Pointwise evaluation formula for `stationaryDrift`. -/
@[simp, grind =] theorem stationaryDrift_apply (W : ℝ → ℝ) (x : ℝ) :
    stationaryDrift W x = -2 * deriv W x := rfl

/-- Stationary Schrödinger potential `V(x) = W'(x)^2 - W''(x)` (`\label{V}`, line 474). -/
@[expose] noncomputable def stationaryPotential (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv W x ^ 2 - deriv (deriv W) x
/-- Definitional unfolding of `stationaryPotential`. -/
theorem stationaryPotential_def (W : ℝ → ℝ) (x : ℝ) :
    stationaryPotential W x = deriv W x ^ 2 - deriv (deriv W) x := rfl
/-- Pointwise evaluation formula for `stationaryPotential`. -/
@[simp, grind =] theorem stationaryPotential_apply (W : ℝ → ℝ) (x : ℝ) :
    stationaryPotential W x = deriv W x ^ 2 - deriv (deriv W) x := rfl

/-- Stationary Schrödinger ground state `φ₀(x) = exp (-W(x))` (line 477). -/
@[expose] noncomputable def groundStatePhi0 (W : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-W x)
/-- Definitional unfolding of `groundStatePhi0`. -/
theorem groundStatePhi0_def (W : ℝ → ℝ) (x : ℝ) : groundStatePhi0 W x = Real.exp (-W x) := rfl
/-- Pointwise evaluation formula for `groundStatePhi0`. -/
@[simp, grind =] theorem groundStatePhi0_apply (W : ℝ → ℝ) (x : ℝ) :
    groundStatePhi0 W x = Real.exp (-W x) := rfl

/-- Positivity of `groundStatePhi0`. -/
theorem groundStatePhi0_pos (W : ℝ → ℝ) (x : ℝ) : 0 < groundStatePhi0 W x := Real.exp_pos (-W x)

/-- Reciprocal identity `(φ₀ x)⁻¹ = exp (W x)`. -/
theorem groundStatePhi0_inv (W : ℝ → ℝ) (x : ℝ) : (groundStatePhi0 W x)⁻¹ = Real.exp (W x) := by
  rw [groundStatePhi0_def, ← Real.exp_neg, neg_neg]

/-- Additive-constant shift normalizing `φ₀(x) = exp (-W(x))` in `L^2(ℝ)` (lines 478–479). -/
@[expose] noncomputable def normalizedPrepotential (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  W x + 1 / 2 * Real.log (∫ y : ℝ, Real.exp (-2 * W y))
/-- Definitional unfolding of `normalizedPrepotential`. -/
theorem normalizedPrepotential_def (W : ℝ → ℝ) (x : ℝ) :
    normalizedPrepotential W x = W x + 1 / 2 * Real.log (∫ y : ℝ, Real.exp (-2 * W y)) := rfl
/-- Pointwise evaluation formula for `normalizedPrepotential`. -/
@[simp, grind =] theorem normalizedPrepotential_apply (W : ℝ → ℝ) (x : ℝ) :
    normalizedPrepotential W x = W x + 1 / 2 * Real.log (∫ y : ℝ, Real.exp (-2 * W y)) := rfl

/-- Shifting `W` by the normalization constant leaves `deriv W` unchanged. -/
theorem deriv_normalizedPrepotential (W : ℝ → ℝ) (x : ℝ) :
    deriv (normalizedPrepotential W) x = deriv W x := by
  rw [show normalizedPrepotential W = fun y ↦ W y + 1 / 2 * Real.log (∫ z : ℝ, Real.exp (-2 * W z))
    from funext (normalizedPrepotential_def W)]; exact deriv_add_const _

/-- Shifting `W` by the normalization constant leaves `stationaryPotential` unchanged. -/
theorem stationaryPotential_normalizedPrepotential (W : ℝ → ℝ) (x : ℝ) :
    stationaryPotential (normalizedPrepotential W) x = stationaryPotential W x := by
  simp only [stationaryPotential_def, deriv_normalizedPrepotential]
  rw [show deriv (normalizedPrepotential W) = deriv W from funext (deriv_normalizedPrepotential W)]

/-- Whenever `exp (-2 W) ∈ L¹(ℝ)`, the shifted ground state satisfies `∫ φ₀^2 = 1` (line 479). -/
theorem integral_sq_groundStatePhi0_normalizedPrepotential {W : ℝ → ℝ}
    (hW : Integrable (fun y : ℝ ↦ Real.exp (-2 * W y)) volume) :
    ∫ x : ℝ, groundStatePhi0 (normalizedPrepotential W) x ^ 2 = 1 := by
  set I : ℝ := ∫ y : ℝ, Real.exp (-2 * W y)
  have hI : 0 < I := integral_exp_pos (μ := volume) hW
  have hpt : (fun x : ℝ ↦ groundStatePhi0 (normalizedPrepotential W) x ^ 2) =
      fun x : ℝ ↦ I⁻¹ * Real.exp (-2 * W x) := funext fun x ↦ by
    rw [groundStatePhi0_def, normalizedPrepotential_def, sq, ← Real.exp_add,
      show -(W x + 1 / 2 * Real.log I) + -(W x + 1 / 2 * Real.log I) =
        -Real.log I + -2 * W x by ring, Real.exp_add, Real.exp_neg, Real.exp_log hI]
  rw [hpt, integral_const_mul, inv_mul_cancel₀ hI.ne']

/-- Stationary `\label{FPE}` ↔ `\label{S-like-2}` equivalence (`α = -1`, lines 456–464). -/
theorem isFokkerPlanckSolOn_stationary_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W : ℝ → ℝ} (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ W p.1)
    (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv W) p.1) (ψ : ℝ × ℝ → ℝ) :
    IsFokkerPlanckSolOn Ω (fun q ↦ stationaryDrift W q.1) 1
        (fun q ↦ groundStatePhi0 W q.1 * ψ q) ↔
      IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (fun q ↦ stationaryPotential W q.1) ψ := by
  let W2 : ℝ × ℝ → ℝ := fun q ↦ W q.1
  have heq := isFokkerPlanckSolOn_prepotentialDrift_iff hΩ (W := W2) (ψ := ψ)
    (fun p _ ↦ (differentiableAt_const (W p.1) : DifferentiableAt ℝ (fun _ : ℝ ↦ W p.1) p.2))
    hWx (fun p hp ↦ by simpa only [W2, partialFst_comp_fst] using hWxx p hp)
  have hdrift : EqOn (prepotentialDrift W2) (fun q ↦ stationaryDrift W q.1) Ω := fun q _ ↦ by
    rw [prepotentialDrift_def, partialFst_comp_fst]; simp only [stationaryDrift_def]
  have hpot : EqOn (prepotentialPotential W2) (fun q ↦ stationaryPotential W q.1) Ω := fun q _ ↦ by
    rw [prepotentialPotential_def, partialFst_comp_fst, partialSnd_comp_fst,
      show partialFst (partialFst W2) q = deriv (deriv W) q.1 from by
        rw [partialFst_def, show (fun x : ℝ ↦ partialFst W2 (x, q.2)) = deriv W from
          funext fun x ↦ partialFst_comp_fst W (x, q.2)]]
    simp only [stationaryPotential_def]; ring
  rw [show (fun q ↦ Real.exp (-W2 q) * ψ q) = fun q ↦ groundStatePhi0 W q.1 * ψ q from rfl] at heq
  exact ⟨fun h ↦ (heq.mp (h.congrOn hΩ (fun q hq ↦ (hdrift hq).symm) fun _ _ ↦ rfl)).congrOn
      hΩ hpot fun _ _ ↦ rfl,
    fun h ↦ (heq.mpr (h.congrOn hΩ (fun q hq ↦ (hpot hq).symm) fun _ _ ↦ rfl)).congrOn
      hΩ hdrift fun _ _ ↦ rfl⟩

/-- Separation-of-variables equivalence `\label{S-like-2}` ↔ `\label{H}` (lines 466–475). -/
theorem isTimeDepSchrodingerSolOn_sep_iff {Ω : Set (ℝ × ℝ)} {V φ : ℝ → ℝ} {lam : ℝ} :
    IsTimeDepSchrodingerSolOn Ω (-1 : ℝ) (fun q ↦ V q.1)
        (fun q ↦ Real.exp (-lam * q.2) * φ q.1) ↔
      (∀ p ∈ Ω, DifferentiableAt ℝ φ p.1) ∧ (∀ p ∈ Ω, DifferentiableAt ℝ (deriv φ) p.1) ∧
        (∀ p ∈ Ω, ODE.schrodingerOp V φ p.1 = lam * φ p.1) := by
  let ψ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-lam * q.2) * φ q.1
  have hSnd_d : ∀ p : ℝ × ℝ, HasDerivAt (fun t : ℝ ↦ ψ (p.1, t))
      (-lam * (Real.exp (-lam * p.2) * φ p.1)) p.2 := fun p ↦
    ((((hasDerivAt_id' p.2).const_mul (-lam)).exp).mul_const (φ p.1)).congr_deriv (by ring)
  have hFst : ∀ p : ℝ × ℝ, partialFst ψ p = Real.exp (-lam * p.2) * deriv φ p.1 := fun p ↦ by
    rw [partialFst_def]; dsimp only [ψ]; exact deriv_const_mul_field (Real.exp (-lam * p.2))
  have hFst2 : ∀ p : ℝ × ℝ,
      partialFst (partialFst ψ) p = Real.exp (-lam * p.2) * deriv (deriv φ) p.1 := fun p ↦ by
    rw [show partialFst ψ = fun q ↦ Real.exp (-lam * q.2) * deriv φ q.1 from funext hFst,
      partialFst_def]; exact deriv_const_mul_field (Real.exp (-lam * p.2))
  rw [isTimeDepSchrodingerSolOn_iff]
  refine ⟨fun ⟨_, hψx, hψxx, heq⟩ ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩,
    fun ⟨hφx, hφxx, heig⟩ ↦ ⟨fun p _ ↦ (hSnd_d p).differentiableAt, fun p hp ↦ ?_,
      fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · exact ((hψx p hp).const_mul (Real.exp (-lam * p.2))⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by
        dsimp only [ψ]; rw [inv_mul_cancel_left₀ (Real.exp_ne_zero _)])
  · exact ((hψxx p hp).const_mul (Real.exp (-lam * p.2))⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by
        change deriv φ x = (Real.exp (-lam * p.2))⁻¹ * partialFst ψ (x, p.2)
        rw [hFst, inv_mul_cancel_left₀ (Real.exp_ne_zero _)])
  · have h1 := heq p hp
    rw [partialSnd_def, (hSnd_d p).deriv, timeDepSchrodingerOp_def, hFst2] at h1
    rw [ODE.schrodingerOp_def]
    exact mul_left_cancel₀ (Real.exp_ne_zero _) (by linear_combination -h1)
  · simpa only [ψ] using (hφx p hp).const_mul (Real.exp (-lam * p.2))
  · rw [show (fun x ↦ partialFst ψ (x, p.2)) = fun x ↦ Real.exp (-lam * p.2) * deriv φ x from
      funext fun x ↦ hFst (x, p.2)]; exact (hφxx p hp).const_mul _
  · rw [show (fun q ↦ Real.exp (-lam * q.2) * φ q.1) = ψ from rfl, partialSnd_def,
      (hSnd_d p).deriv, timeDepSchrodingerOp_def, hFst2]
    have h1 := heig p hp; rw [ODE.schrodingerOp_def] at h1
    dsimp only [ψ]; linear_combination -Real.exp (-lam * p.2) * h1

/-- Every `C^2` eigenmode `φ` of `H = -∂_x^2 + V` yields an FPE mode `φ₀(x) φ(x) exp (-lam t)`. -/
theorem isFokkerPlanckSolOn_eigenmode {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W φ : ℝ → ℝ} {lam : ℝ}
    (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ W p.1) (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv W) p.1)
    (hφx : ∀ p ∈ Ω, DifferentiableAt ℝ φ p.1) (hφxx : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv φ) p.1)
    (heig : ∀ p ∈ Ω, ODE.schrodingerOp (stationaryPotential W) φ p.1 = lam * φ p.1) :
    IsFokkerPlanckSolOn Ω (fun q ↦ stationaryDrift W q.1) 1
      (fun q ↦ groundStatePhi0 W q.1 * φ q.1 * Real.exp (-lam * q.2)) :=
  ((isFokkerPlanckSolOn_stationary_iff hΩ hWx hWxx _).mpr
    (isTimeDepSchrodingerSolOn_sep_iff.mpr ⟨hφx, hφxx, heig⟩)).congrOn hΩ
    (fun _ _ ↦ rfl) fun _ _ ↦ by ring

/-- Zero-mode equation `H φ₀ = 0` for `φ₀(x) = exp (-W(x))` (line 478). -/
theorem schrodingerOp_stationaryPotential_groundStatePhi0 {W : ℝ → ℝ} {x : ℝ}
    (hW : ContDiffAt ℝ 2 W x) :
    ODE.schrodingerOp (stationaryPotential W) (groundStatePhi0 W) x = 0 := by
  have hWx := hW.differentiableAt (by norm_num)
  have hWxx := (hW.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev : deriv (groundStatePhi0 W) =ᶠ[𝓝 x] fun y ↦ -deriv W y * Real.exp (-W y) :=
    ((hW.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)).mono
      fun y hy ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-W t)) (Real.exp (-W y) * (-deriv W y)) y :=
          hy.hasDerivAt.neg.exp
        change deriv (fun t : ℝ ↦ Real.exp (-W t)) y = _
        rw [hd.deriv]; ring
  have h2 : HasDerivAt (fun y ↦ -deriv W y * Real.exp (-W y))
      ((deriv W x ^ 2 - deriv (deriv W) x) * Real.exp (-W x)) x :=
    (hWxx.hasDerivAt.neg.mul hWx.hasDerivAt.neg.exp).congr_deriv (by dsimp; ring)
  rw [ODE.schrodingerOp_def, hev.deriv_eq, h2.deriv, stationaryPotential_def, groundStatePhi0_def]
  ring

/-- Stationary probability density `P₀(x) = φ₀(x)^2 = exp (-2 W(x))` solves `\label{FPE}`
(line 483). -/
theorem isFokkerPlanckSolOn_groundStatePhi0_sq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W : ℝ → ℝ} (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ W p.1)
    (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv W) p.1) :
    IsFokkerPlanckSolOn Ω (fun q ↦ stationaryDrift W q.1) 1
      (fun q ↦ groundStatePhi0 W q.1 ^ 2) := by
  let W2 : ℝ × ℝ → ℝ := fun q ↦ W q.1
  have hFPE := (isFokkerPlanckSolOn_stationary_exp_neg_two_mul hΩ (W := W2)
    (fun p _ ↦ (differentiableAt_const (W p.1) : DifferentiableAt ℝ (fun _ : ℝ ↦ W p.1) p.2))
    hWx (fun p hp ↦ by simpa only [W2, partialFst_comp_fst] using hWxx p hp)
    (fun p _ ↦ partialSnd_comp_fst W p)).2
  exact hFPE.congrOn hΩ
    (fun q _ ↦ by rw [prepotentialDrift_def, partialFst_comp_fst, stationaryDrift_def])
    fun q _ ↦ by rw [groundStatePhi0_def, sq, ← Real.exp_add]; dsimp only [W2]; congr 1; ring

end StationaryCorrespondence

/-! ### 2. Eigenfunction Expansion (`\label{sol}`) and Unconditional Stationary OU -/

section EigenExpansion

/-- Expansion coefficient `cₙ = ∫ φₙ(x) (φ₀(x)⁻¹ P_init(x)) dx` (`\label{sol}`, line 487). -/
@[expose] noncomputable def eigenCoeff (W φ Pinit : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, φ x * (Real.exp (W x) * Pinit x)
/-- Definitional unfolding of `eigenCoeff`. -/
theorem eigenCoeff_def (W φ Pinit : ℝ → ℝ) :
    eigenCoeff W φ Pinit = ∫ x : ℝ, φ x * (Real.exp (W x) * Pinit x) := rfl
/-- Pointwise evaluation formula for `eigenCoeff`. -/
@[simp, grind =] theorem eigenCoeff_apply (W φ Pinit : ℝ → ℝ) :
    eigenCoeff W φ Pinit = ∫ x : ℝ, φ x * (Real.exp (W x) * Pinit x) := rfl

/-- Equivalent `φ₀⁻¹` formulation of `eigenCoeff` matching line 487 literally. -/
theorem eigenCoeff_eq_integral_inv_groundStatePhi0 (W φ Pinit : ℝ → ℝ) :
    eigenCoeff W φ Pinit = ∫ x : ℝ, φ x * ((groundStatePhi0 W x)⁻¹ * Pinit x) := by
  simp only [eigenCoeff_def, groundStatePhi0_inv]

/-- Finite partial sum `φ₀(x) ∑_{n < N} cₙ φₙ(x) exp (-λₙ t)` of `\label{sol}`. -/
@[expose] noncomputable def eigenExpansionPartial (W : ℝ → ℝ) (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  groundStatePhi0 W p.1 * ∑ n ∈ Finset.range N, c n * φ n p.1 * Real.exp (-lam n * p.2)
/-- Definitional unfolding of `eigenExpansionPartial`. -/
theorem eigenExpansionPartial_def (W : ℝ → ℝ) (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (N : ℕ) (p : ℝ × ℝ) : eigenExpansionPartial W c φ lam N p =
      groundStatePhi0 W p.1 * ∑ n ∈ Finset.range N, c n * φ n p.1 * Real.exp (-lam n * p.2) := rfl
/-- Pointwise evaluation formula for `eigenExpansionPartial`. -/
@[simp, grind =] theorem eigenExpansionPartial_apply (W : ℝ → ℝ) (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (N : ℕ) (p : ℝ × ℝ) : eigenExpansionPartial W c φ lam N p =
      groundStatePhi0 W p.1 * ∑ n ∈ Finset.range N, c n * φ n p.1 * Real.exp (-lam n * p.2) := rfl

/-- Infinite eigenfunction expansion `P(x, t) = φ₀(x) ∑' n, cₙ φₙ(x) exp (-λₙ t)`
(`\label{sol}`). -/
@[expose] noncomputable def eigenExpansionSeries (W : ℝ → ℝ) (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  groundStatePhi0 W p.1 * ∑' n : ℕ, c n * φ n p.1 * Real.exp (-lam n * p.2)
/-- Definitional unfolding of `eigenExpansionSeries`. -/
theorem eigenExpansionSeries_def (W : ℝ → ℝ) (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (p : ℝ × ℝ) : eigenExpansionSeries W c φ lam p =
      groundStatePhi0 W p.1 * ∑' n : ℕ, c n * φ n p.1 * Real.exp (-lam n * p.2) := rfl
/-- Pointwise evaluation formula for `eigenExpansionSeries`. -/
@[simp, grind =] theorem eigenExpansionSeries_apply (W : ℝ → ℝ) (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (p : ℝ × ℝ) : eigenExpansionSeries W c φ lam p =
      groundStatePhi0 W p.1 * ∑' n : ℕ, c n * φ n p.1 * Real.exp (-lam n * p.2) := rfl

/-- Every finite partial sum of eigenmodes solves `\label{FPE}` on `Ω`. -/
theorem isFokkerPlanckSolOn_eigenExpansionPartial {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {W : ℝ → ℝ} (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hWx : ∀ p ∈ Ω, DifferentiableAt ℝ W p.1) (hWxx : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv W) p.1)
    (hφx : ∀ n, ∀ p ∈ Ω, DifferentiableAt ℝ (φ n) p.1)
    (hφxx : ∀ n, ∀ p ∈ Ω, DifferentiableAt ℝ (deriv (φ n)) p.1)
    (heig : ∀ n, ∀ p ∈ Ω, ODE.schrodingerOp (stationaryPotential W) (φ n) p.1 = lam n * φ n p.1)
    (N : ℕ) :
    IsFokkerPlanckSolOn Ω (fun q ↦ stationaryDrift W q.1) 1
      (eigenExpansionPartial W c φ lam N) := by
  induction N with
  | zero =>
    exact (isFokkerPlanckSolOn_zero Ω (fun q ↦ stationaryDrift W q.1) 1).congrOn hΩ
      (fun _ _ ↦ rfl) (fun q _ ↦ by simp)
  | succ N ih =>
    have hmode := (isFokkerPlanckSolOn_eigenmode hΩ hWx hWxx (hφx N) (hφxx N) (heig N)).smul (c N)
    exact (ih.add hΩ hmode).congrOn hΩ (fun _ _ ↦ rfl) (fun q _ ↦ by
      simp only [eigenExpansionPartial_def, Finset.sum_range_succ, mul_add]; ring)

/-- `L²(ℝ)` Hilbert-basis coordinate bridge for `eigenCoeff` (`\label{sol}`, lines 485–488). -/
theorem eigenCoeff_eq_inner (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {W Pinit : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (hb : ∀ n : ℕ, ⇑(b n) =ᵐ[volume] φ n)
    (hg : MemLp (fun x : ℝ ↦ Real.exp (W x) * Pinit x) 2 volume) :
    let g : Lp ℝ 2 (volume : Measure ℝ) := hg.toLp _
    (∀ n : ℕ, inner ℝ (b n) g = eigenCoeff W (φ n) Pinit) ∧
      HasSum (fun n : ℕ ↦ eigenCoeff W (φ n) Pinit • b n) g ∧
      Summable (fun n : ℕ ↦ eigenCoeff W (φ n) Pinit ^ 2) ∧
      ∑' n : ℕ, eigenCoeff W (φ n) Pinit ^ 2 = ‖g‖ ^ 2 := by
  intro g
  have hc : ∀ n : ℕ, inner ℝ (b n) g = eigenCoeff W (φ n) Pinit := fun n ↦ by
    rw [MeasureTheory.L2.inner_def, eigenCoeff_def]; refine integral_congr_ae ?_
    filter_upwards [hb n, hg.coeFn_toLp] with x hbx hgx
    rw [hbx, hgx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  exact ⟨hc, (b.hasSum_repr g).congr_fun fun n ↦ by rw [b.repr_apply_apply, hc n],
    (b.summable_norm_sq_inner g).congr fun n ↦ by rw [hc n, Real.norm_eq_abs, sq_abs],
    Eq.trans (tsum_congr fun n ↦ by rw [hc n, Real.norm_eq_abs, sq_abs]) (b.tsum_norm_sq_inner g)⟩

private lemma hasDerivAt_eigenExpansion_fst {I : Set ℝ} (hI : IsOpen I) (hIp : IsPreconnected I)
    (hIne : I.Nonempty) (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) {u₀ u₁ : ℕ → ℝ}
    (hu₀ : Summable u₀) (hu₁ : Summable u₁) (hφ : ∀ n, ∀ x ∈ I, DifferentiableAt ℝ (φ n) x)
    (t : ℝ) (hb0 : ∀ n, ∀ x ∈ I, ‖c n * φ n x * Real.exp (-lam n * t)‖ ≤ u₀ n)
    (hb1 : ∀ n, ∀ x ∈ I, ‖c n * deriv (φ n) x * Real.exp (-lam n * t)‖ ≤ u₁ n)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun y ↦ ∑' n : ℕ, c n * φ n y * Real.exp (-lam n * t))
      (∑' n : ℕ, c n * deriv (φ n) x * Real.exp (-lam n * t)) x :=
  let ⟨x₀, hx₀⟩ := hIne
  hasDerivAt_tsum_of_isPreconnected hu₁ hI hIp
    (fun n y hy ↦ (((hφ n y hy).hasDerivAt.const_mul (c n)).mul_const _).congr_deriv (by ring))
    hb1 hx₀ (.of_norm_bounded hu₀ fun n ↦ hb0 n x₀ hx₀) hx

private lemma hasDerivAt_eigenExpansion_snd {J : Set ℝ} (hJ : IsOpen J) (hJp : IsPreconnected J)
    (hJne : J.Nonempty) (c : ℕ → ℝ) (φx : ℕ → ℝ) (lam : ℕ → ℝ) {u₀ v₁ : ℕ → ℝ}
    (hu₀ : Summable u₀) (hv₁ : Summable v₁)
    (hb0 : ∀ n, ∀ t ∈ J, ‖c n * φx n * Real.exp (-lam n * t)‖ ≤ u₀ n)
    (hbt : ∀ n, ∀ t ∈ J, ‖c n * φx n * (-lam n * Real.exp (-lam n * t))‖ ≤ v₁ n)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ ∑' n : ℕ, c n * φx n * Real.exp (-lam n * s))
      (∑' n : ℕ, c n * φx n * (-lam n * Real.exp (-lam n * t))) t :=
  let ⟨t₀, ht₀⟩ := hJne
  hasDerivAt_tsum_of_isPreconnected hv₁ hJ hJp
    (fun n s _ ↦ ((((hasDerivAt_id' s).const_mul (-lam n)).exp).const_mul
      (c n * φx n)).congr_deriv (by ring))
    hbt ht₀ (.of_norm_bounded hu₀ fun n ↦ hb0 n t₀ ht₀) ht

/-- Uniformly dominated eigenfunction series solve `\label{FPE}` on `I ×ˢ J` (`\label{sol}`,
lines 489–493). -/
theorem isFokkerPlanckSolOn_eigenExpansionSeries {I J : Set ℝ} (hI : IsOpen I)
    (hIp : IsPreconnected I) (hJ : IsOpen J) (hJp : IsPreconnected J)
    (hIne : I.Nonempty) (hJne : J.Nonempty)
    {W : ℝ → ℝ} (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) {u₀ u₁ u₂ v₁ : ℕ → ℝ}
    (hu₀ : Summable u₀) (hu₁ : Summable u₁) (hu₂ : Summable u₂) (hv₁ : Summable v₁)
    (hWx : ∀ x ∈ I, DifferentiableAt ℝ W x) (hWxx : ∀ x ∈ I, DifferentiableAt ℝ (deriv W) x)
    (hφx : ∀ n, ∀ x ∈ I, DifferentiableAt ℝ (φ n) x)
    (hφxx : ∀ n, ∀ x ∈ I, DifferentiableAt ℝ (deriv (φ n)) x)
    (heig : ∀ n, ∀ x ∈ I, ODE.schrodingerOp (stationaryPotential W) (φ n) x = lam n * φ n x)
    (hb0 : ∀ n, ∀ x ∈ I, ∀ t ∈ J, ‖c n * φ n x * Real.exp (-lam n * t)‖ ≤ u₀ n)
    (hb1 : ∀ n, ∀ x ∈ I, ∀ t ∈ J, ‖c n * deriv (φ n) x * Real.exp (-lam n * t)‖ ≤ u₁ n)
    (hb2 : ∀ n, ∀ x ∈ I, ∀ t ∈ J, ‖c n * deriv (deriv (φ n)) x * Real.exp (-lam n * t)‖ ≤ u₂ n)
    (hbt : ∀ n, ∀ x ∈ I, ∀ t ∈ J, ‖c n * φ n x * (-lam n * Real.exp (-lam n * t))‖ ≤ v₁ n) :
    IsFokkerPlanckSolOn (I ×ˢ J) (fun q ↦ stationaryDrift W q.1) 1
      (eigenExpansionSeries W c φ lam) := by
  let ψ : ℝ × ℝ → ℝ := fun q ↦ ∑' n : ℕ, c n * φ n q.1 * Real.exp (-lam n * q.2)
  have hSnd : ∀ p ∈ I ×ˢ J, HasDerivAt (fun t ↦ ψ (p.1, t))
      (∑' n : ℕ, c n * φ n p.1 * (-lam n * Real.exp (-lam n * p.2))) p.2 := fun p hp ↦
    hasDerivAt_eigenExpansion_snd hJ hJp hJne c (fun n ↦ φ n p.1) lam hu₀ hv₁
      (fun n t ht ↦ hb0 n p.1 hp.1 t ht) (fun n t ht ↦ hbt n p.1 hp.1 t ht) hp.2
  have hFst : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ ψ (x, p.2))
      (∑' n : ℕ, c n * deriv (φ n) p.1 * Real.exp (-lam n * p.2)) p.1 := fun p hp ↦
    hasDerivAt_eigenExpansion_fst hI hIp hIne c φ lam hu₀ hu₁ hφx p.2
      (fun n x hx ↦ hb0 n x hx p.2 hp.2) (fun n x hx ↦ hb1 n x hx p.2 hp.2) hp.1
  have hFst2 : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ partialFst ψ (x, p.2))
      (∑' n : ℕ, c n * deriv (deriv (φ n)) p.1 * Real.exp (-lam n * p.2)) p.1 := fun p hp ↦
    (hasDerivAt_eigenExpansion_fst hI hIp hIne c (fun n ↦ deriv (φ n)) lam hu₁ hu₂ hφxx p.2
      (fun n x hx ↦ hb1 n x hx p.2 hp.2)
      (fun n x hx ↦ hb2 n x hx p.2 hp.2) hp.1).congr_of_eventuallyEq
      (eventually_of_mem (hI.mem_nhds hp.1) fun x hx ↦ (hFst (x, p.2) ⟨hx, hp.2⟩).deriv)
  have hSch :
      IsTimeDepSchrodingerSolOn (I ×ˢ J) (-1 : ℝ) (fun q ↦ stationaryPotential W q.1) ψ := by
    rw [isTimeDepSchrodingerSolOn_iff]
    refine ⟨fun p hp ↦ (hSnd p hp).differentiableAt, fun p hp ↦ (hFst p hp).differentiableAt,
      fun p hp ↦ (hFst2 p hp).differentiableAt, fun p hp ↦ ?_⟩
    have hs0 : Summable fun n : ℕ ↦ c n * φ n p.1 * Real.exp (-lam n * p.2) :=
      .of_norm_bounded hu₀ fun n ↦ hb0 n p.1 hp.1 p.2 hp.2
    have hs2 : Summable fun n : ℕ ↦ c n * deriv (deriv (φ n)) p.1 * Real.exp (-lam n * p.2) :=
      .of_norm_bounded hu₂ fun n ↦ hb2 n p.1 hp.1 p.2 hp.2
    rw [partialSnd_def, (hSnd p hp).deriv, timeDepSchrodingerOp_def,
      show partialFst (partialFst ψ) p =
        ∑' n : ℕ, c n * deriv (deriv (φ n)) p.1 * Real.exp (-lam n * p.2) from (hFst2 p hp).deriv]
    dsimp only [ψ]
    rw [neg_one_mul, ← tsum_neg, ← tsum_neg, ← tsum_mul_left, ← hs2.neg.tsum_add (hs0.mul_left _)]
    refine tsum_congr fun n ↦ ?_
    have h1 := heig n p.1 hp.1; rw [ODE.schrodingerOp_def] at h1
    linear_combination -Real.exp (-lam n * p.2) * c n * h1
  exact ((isFokkerPlanckSolOn_stationary_iff (hI.prod hJ) (fun p hp ↦ hWx p.1 hp.1)
    (fun p hp ↦ hWxx p.1 hp.1) ψ).mpr hSch).congrOn (hI.prod hJ) (fun _ _ ↦ rfl)
    fun q _ ↦ by rw [eigenExpansionSeries_def]

/-- Stationary Ornstein–Uhlenbeck prepotential `W(x) = γ x^2 / 4 - (1/4) log(γ / (2π))`. -/
@[expose] noncomputable def ouPrepotential (γ x : ℝ) : ℝ :=
  γ * x ^ 2 / 4 - 1 / 4 * Real.log (γ / (2 * Real.pi))
/-- Definitional unfolding of `ouPrepotential`. -/
theorem ouPrepotential_def (γ x : ℝ) :
    ouPrepotential γ x = γ * x ^ 2 / 4 - 1 / 4 * Real.log (γ / (2 * Real.pi)) := rfl
/-- Pointwise evaluation formula for `ouPrepotential`. -/
@[simp, grind =] theorem ouPrepotential_apply (γ x : ℝ) :
    ouPrepotential γ x = γ * x ^ 2 / 4 - 1 / 4 * Real.log (γ / (2 * Real.pi)) := rfl

/-- Normalized stationary OU eigenfunctions `φₙ(x) = (γ / 2)^(1/4) ψₙ(√(γ / 2) x)`. -/
@[expose] noncomputable def ouEigenfunction (γ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * x)
/-- Definitional unfolding of `ouEigenfunction`. -/
theorem ouEigenfunction_def (γ : ℝ) (n : ℕ) (x : ℝ) : ouEigenfunction γ n x =
    Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * x) := rfl
/-- Pointwise evaluation formula for `ouEigenfunction`. -/
@[simp, grind =] theorem ouEigenfunction_apply (γ : ℝ) (n : ℕ) (x : ℝ) : ouEigenfunction γ n x =
    Real.sqrt (Real.sqrt (γ / 2)) * TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * x) := rfl

/-- Stationary Ornstein–Uhlenbeck Schrödinger potential `V(x) = γ^2 x^2 / 4 - γ / 2`. -/
@[expose] noncomputable def ouPotential (γ x : ℝ) : ℝ := γ ^ 2 * x ^ 2 / 4 - γ / 2
/-- Definitional unfolding of `ouPotential`. -/
theorem ouPotential_def (γ x : ℝ) : ouPotential γ x = γ ^ 2 * x ^ 2 / 4 - γ / 2 := rfl
/-- Pointwise evaluation formula for `ouPotential`. -/
@[simp, grind =] theorem ouPotential_apply (γ x : ℝ) :
    ouPotential γ x = γ ^ 2 * x ^ 2 / 4 - γ / 2 := rfl

/-- Stationary Ornstein–Uhlenbeck eigenvalues `λₙ = n * γ`. -/
@[expose] def ouEigenvalue (γ : ℝ) (n : ℕ) : ℝ := (n : ℝ) * γ
/-- Definitional unfolding of `ouEigenvalue`. -/
theorem ouEigenvalue_def (γ : ℝ) (n : ℕ) : ouEigenvalue γ n = (n : ℝ) * γ := rfl
/-- Pointwise evaluation formula for `ouEigenvalue`. -/
@[simp, grind =] theorem ouEigenvalue_apply (γ : ℝ) (n : ℕ) : ouEigenvalue γ n = (n : ℝ) * γ := rfl

/-- Derivative `W'(x) = γ x / 2` of `ouPrepotential γ`. -/
theorem deriv_ouPrepotential (γ x : ℝ) : deriv (ouPrepotential γ) x = γ * x / 2 :=
  (((((hasDerivAt_pow 2 x).const_mul γ).div_const 4).sub_const _).congr_deriv (by ring)).deriv

/-- Second derivative `W''(x) = γ / 2` of `ouPrepotential γ`. -/
theorem deriv_deriv_ouPrepotential (γ x : ℝ) : deriv (deriv (ouPrepotential γ)) x = γ / 2 := by
  rw [show deriv (ouPrepotential γ) = fun y ↦ γ * y / 2 from funext (deriv_ouPrepotential γ)]
  simp [deriv_div_const]

/-- Stationary OU drift `-2 W'(x) = -γ x`. -/
theorem stationaryDrift_ouPrepotential (γ x : ℝ) :
    stationaryDrift (ouPrepotential γ) x = -γ * x := by
  rw [stationaryDrift_def, deriv_ouPrepotential]; ring

/-- Stationary OU Schrödinger potential `W'(x)^2 - W''(x) = γ^2 x^2 / 4 - γ / 2`. -/
theorem stationaryPotential_ouPrepotential (γ x : ℝ) :
    stationaryPotential (ouPrepotential γ) x = ouPotential γ x := by
  rw [stationaryPotential_def, deriv_ouPrepotential, deriv_deriv_ouPrepotential,
    ouPotential_def]; ring

/-- `ouPrepotential γ` is smooth on `ℝ`. -/
theorem contDiff_ouPrepotential (γ : ℝ) : ContDiff ℝ ⊤ (ouPrepotential γ) :=
  ((contDiff_const.mul (contDiff_id.pow 2)).div_const 4).sub contDiff_const

/-- `ouEigenfunction γ n` is smooth on `ℝ`. -/
theorem contDiff_ouEigenfunction (γ : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (ouEigenfunction γ n) :=
  contDiff_const.mul ((TauCeti.contDiff_hermiteFunction n).comp (contDiff_const.mul contDiff_id))

/-- Exact identification `ouEigenfunction γ 0 = groundStatePhi0 (ouPrepotential γ)` for `γ > 0`. -/
theorem ouEigenfunction_zero {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ouEigenfunction γ 0 x = groundStatePhi0 (ouPrepotential γ) x := by
  have h4 : (Real.sqrt (Real.sqrt (γ / 2)) / Real.sqrt (Real.sqrt Real.pi)) ^ 4 =
      γ / (2 * Real.pi) := by
    rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt Real.pi_pos.le]; ring
  have hexp_c : Real.sqrt (Real.sqrt (γ / 2)) / Real.sqrt (Real.sqrt Real.pi) =
      Real.exp (1 / 4 * Real.log (γ / (2 * Real.pi))) := by
    calc _ = ((Real.sqrt (Real.sqrt (γ / 2)) / Real.sqrt (Real.sqrt Real.pi)) ^ 4) ^
          (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ = _ := by rw [h4, Real.rpow_def_of_pos (by positivity), mul_comm]
  rw [ouEigenfunction_def, TauCeti.hermiteFunction_zero, groundStatePhi0_def, ouPrepotential_def,
    show -(γ * x ^ 2 / 4 - 1 / 4 * Real.log (γ / (2 * Real.pi))) =
      1 / 4 * Real.log (γ / (2 * Real.pi)) + -(γ * x ^ 2 / 4) by ring,
    Real.exp_add, ← hexp_c, mul_pow, Real.sq_sqrt (by positivity),
    show -((γ / 2 * x ^ 2) / 2) = -(γ * x ^ 2 / 4) by ring]; ring

/-- Normalization `∫ x, groundStatePhi0 (ouPrepotential γ) x ^ 2 = 1` for `γ > 0`. -/
theorem integral_sq_groundStatePhi0_ouPrepotential {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : ℝ, groundStatePhi0 (ouPrepotential γ) x ^ 2 = 1 := by
  have hpt : (fun x : ℝ ↦ groundStatePhi0 (ouPrepotential γ) x ^ 2) =
      fun x : ℝ ↦ Real.sqrt (γ / (2 * Real.pi)) * Real.exp (-(γ / 2) * x ^ 2) := funext fun x ↦ by
    rw [groundStatePhi0_def, ouPrepotential_def, sq, ← Real.exp_add,
      show -(γ * x ^ 2 / 4 - 1 / 4 * Real.log (γ / (2 * Real.pi))) +
        -(γ * x ^ 2 / 4 - 1 / 4 * Real.log (γ / (2 * Real.pi))) =
        1 / 2 * Real.log (γ / (2 * Real.pi)) + -(γ / 2) * x ^ 2 by ring,
      Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm (1 / 2)]
  rw [hpt, integral_const_mul, integral_gaussian (γ / 2),
    show Real.pi / (γ / 2) = (2 * Real.pi) / γ by ring, ← Real.sqrt_mul (by positivity),
    show γ / (2 * Real.pi) * (2 * Real.pi / γ) = 1 by field_simp, Real.sqrt_one]

private lemma deriv_deriv_ouEigenfunction (γ : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (ouEigenfunction γ n)) x = Real.sqrt (Real.sqrt (γ / 2)) *
      (Real.sqrt (γ / 2) ^ 2 * ((Real.sqrt (γ / 2) * x) ^ 2 - (2 * (n : ℝ) + 1)) *
        TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * x)) := by
  rw [show ouEigenfunction γ n = fun y ↦ Real.sqrt (Real.sqrt (γ / 2)) *
      TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * y) from rfl,
    show deriv (fun y ↦ Real.sqrt (Real.sqrt (γ / 2)) *
        TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * y)) = fun y ↦ Real.sqrt (Real.sqrt (γ / 2)) *
        deriv (fun z ↦ TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * z)) y from
      funext fun _ ↦ deriv_const_mul_field _,
    deriv_const_mul_field, TauCeti.deriv_deriv_hermiteFunction_comp_mul]

/-- Stationary OU eigenvalue equation `(-∂_x^2 + V) φₙ = n γ φₙ` for `γ > 0`. -/
theorem schrodingerOp_ouPotential_ouEigenfunction {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (x : ℝ) :
    ODE.schrodingerOp (ouPotential γ) (ouEigenfunction γ n) x =
      ouEigenvalue γ n * ouEigenfunction γ n x := by
  set c : ℝ := Real.sqrt (γ / 2)
  have hc2 : c ^ 2 = γ / 2 := Real.sq_sqrt (by positivity)
  have hc4 : c ^ 4 = γ ^ 2 / 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2]; ring
  rw [ODE.schrodingerOp_def, deriv_deriv_ouEigenfunction, ouPotential_def, ouEigenvalue_def,
    ouEigenfunction_def]
  calc -(Real.sqrt c * (c ^ 2 * ((c * x) ^ 2 - (2 * (n : ℝ) + 1)) *
        TauCeti.hermiteFunction n (c * x))) +
      (γ ^ 2 * x ^ 2 / 4 - γ / 2) * (Real.sqrt c * TauCeti.hermiteFunction n (c * x))
      = Real.sqrt c * TauCeti.hermiteFunction n (c * x) *
          (-(c ^ 4 * x ^ 2) + c ^ 2 * (2 * (n : ℝ) + 1) + γ ^ 2 * x ^ 2 / 4 - γ / 2) := by ring
    _ = (n : ℝ) * γ * (Real.sqrt c * TauCeti.hermiteFunction n (c * x)) := by rw [hc4, hc2]; ring

private lemma dilation_memLp {c : ℝ} (hc : 0 < c) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ Real.sqrt c * f (c * x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.sqrt c * f (c * x)) volume :=
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hc.ne')).const_mul _
  rw [memLp_two_iff_integrable_sq hm, show (fun x : ℝ ↦ (Real.sqrt c * f (c * x)) ^ 2) =
    fun x : ℝ ↦ c * (f (c * x) ^ 2) from funext fun x ↦ by rw [mul_pow, Real.sq_sqrt hc.le]]
  exact ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp
    (Lp.memLp f) |>.comp_mul_left' hc.ne').const_mul c

private noncomputable def dilationLinearMap (c : ℝ) (hc : 0 < c) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun f := (dilation_memLp hc f).toLp _
  map_add' f g := Lp.ext <| by
    have hadd : (fun x : ℝ ↦ (f + g) (c * x)) =ᵐ[volume] fun x : ℝ ↦ f (c * x) + g (c * x) :=
      (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hc.ne').ae_eq_comp
        (Lp.coeFn_add f g)
    filter_upwards [(dilation_memLp hc (f + g)).coeFn_toLp, (dilation_memLp hc f).coeFn_toLp,
      (dilation_memLp hc g).coeFn_toLp,
      Lp.coeFn_add ((dilation_memLp hc f).toLp _) ((dilation_memLp hc g).toLp _),
      hadd] with x h1 h2 h3 h4 h5
    rw [h1, h4]; dsimp only [Pi.add_apply]; rw [h2, h3, h5]; ring
  map_smul' r f := Lp.ext <| by
    have hsm : (fun x : ℝ ↦ (r • f) (c * x)) =ᵐ[volume] fun x : ℝ ↦ r * f (c * x) :=
      (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hc.ne').ae_eq_comp
        (Lp.coeFn_smul r f)
    filter_upwards [(dilation_memLp hc (r • f)).coeFn_toLp, (dilation_memLp hc f).coeFn_toLp,
      Lp.coeFn_smul r ((dilation_memLp hc f).toLp _), hsm] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3]; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [h2, h4]; ring

private lemma norm_dilationLinearMap {c : ℝ} (hc : 0 < c) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖dilationLinearMap c hc f‖ = ‖f‖ := by
  have hsq : ‖dilationLinearMap c hc f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have hL : ∫ x : ℝ, inner ℝ (dilationLinearMap c hc f x) (dilationLinearMap c hc f x) =
        ∫ x : ℝ, c * (f (c * x) * f (c * x)) := by
      refine integral_congr_ae ?_
      filter_upwards [(dilation_memLp hc f).coeFn_toLp] with x hx
      have hx' : dilationLinearMap c hc f x = Real.sqrt c * f (c * x) := hx
      simp only [hx', RCLike.inner_apply, RCLike.conj_to_real]
      calc _ = (Real.sqrt c * Real.sqrt c) * (f (c * x) * f (c * x)) := by ring
        _ = c * (f (c * x) * f (c * x)) := by rw [Real.mul_self_sqrt hc.le]
    rw [hL, integral_const_mul, Measure.integral_comp_mul_left (fun y ↦ f y * f y) c,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hc), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [sq])
  nlinarith [norm_nonneg (dilationLinearMap c hc f), norm_nonneg f]

private noncomputable def dilationEquiv (c : ℝ) (hc : 0 < c) :
    Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  let hinv : ∀ (a : ℝ) (ha : 0 < a) (f : Lp ℝ 2 (volume : Measure ℝ)),
      dilationLinearMap a⁻¹ (inv_pos.mpr ha) (dilationLinearMap a ha f) = f :=
    fun a ha f ↦ Lp.ext <| by
    have hae : (fun x : ℝ ↦ dilationLinearMap a ha f (a⁻¹ * x)) =ᵐ[volume]
        fun x : ℝ ↦ Real.sqrt a * f (a * (a⁻¹ * x)) :=
      (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ))
        (inv_ne_zero ha.ne')).ae_eq_comp (dilation_memLp ha f).coeFn_toLp
    filter_upwards [(dilation_memLp (inv_pos.mpr ha)
      (dilationLinearMap a ha f)).coeFn_toLp, hae] with x h1 h2
    have h1' : dilationLinearMap a⁻¹ (inv_pos.mpr ha) (dilationLinearMap a ha f) x =
        Real.sqrt a⁻¹ * dilationLinearMap a ha f (a⁻¹ * x) := h1
    rw [h1', h2, ← mul_assoc, ← Real.sqrt_mul (inv_pos.mpr ha).le, inv_mul_cancel₀ ha.ne',
      Real.sqrt_one, one_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  LinearIsometryEquiv.mk
    (LinearEquiv.ofLinearMap (dilationLinearMap c hc) (dilationLinearMap c⁻¹ (inv_pos.mpr hc))
      (by ext1 f; have hR := hinv c⁻¹ (inv_pos.mpr hc) f; simp_rw [inv_inv] at hR; exact hR)
      (by ext1 f; exact hinv c hc f))
    (norm_dilationLinearMap hc)

/-- Hilbert basis of `L²(ℝ)` formed by `ouEigenfunction γ` (`γ > 0`). -/
noncomputable def ouHilbertBasis (γ : ℝ) (hγ : 0 < γ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  (TauCeti.hermiteHilbertBasis ℝ).mapₗᵢ (dilationEquiv (Real.sqrt (γ / 2)) (by positivity))

/-- `n`-th stationary OU eigenfunction packaged in `L²(ℝ)` (`γ > 0`). -/
@[expose] noncomputable def ouEigenfunctionLp (γ : ℝ) (hγ : 0 < γ) (n : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ) := ouHilbertBasis γ hγ n
/-- Definitional unfolding of `ouEigenfunctionLp`. -/
theorem ouEigenfunctionLp_def (γ : ℝ) (hγ : 0 < γ) (n : ℕ) :
    ouEigenfunctionLp γ hγ n = ouHilbertBasis γ hγ n := rfl

/-- Pointwise a.e. representative of `ouEigenfunctionLp γ hγ n` is `ouEigenfunction γ n`. -/
theorem coeFn_ouEigenfunctionLp {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ⇑(ouEigenfunctionLp γ hγ n) =ᵐ[volume] ouEigenfunction γ n := by
  have hc : 0 < Real.sqrt (γ / 2) := by positivity
  have h0 : ⇑(TauCeti.hermiteHilbertBasis ℝ n) =ᵐ[volume] TauCeti.hermiteFunction n := by
    rw [TauCeti.coe_hermiteHilbertBasis ℝ]; exact TauCeti.coeFn_hermiteFunctionLp_real n
  have hae : (fun x : ℝ ↦ TauCeti.hermiteHilbertBasis ℝ n (Real.sqrt (γ / 2) * x)) =ᵐ[volume]
      fun x : ℝ ↦ TauCeti.hermiteFunction n (Real.sqrt (γ / 2) * x) :=
    (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hc.ne').ae_eq_comp h0
  rw [ouEigenfunctionLp_def, ouHilbertBasis, HilbertBasis.mapₗᵢ_apply]
  have hto : ⇑(dilationEquiv (Real.sqrt (γ / 2)) hc (TauCeti.hermiteHilbertBasis ℝ n)) =ᵐ[volume]
      fun x : ℝ ↦ Real.sqrt (Real.sqrt (γ / 2)) *
        TauCeti.hermiteHilbertBasis ℝ n (Real.sqrt (γ / 2) * x) :=
    (dilation_memLp hc (TauCeti.hermiteHilbertBasis ℝ n)).coeFn_toLp
  filter_upwards [hto, hae] with x h1 h2; rw [h1, h2, ouEigenfunction_def]

/-- Pointwise `L²(ℝ)` orthonormality of `ouEigenfunction γ` (`γ > 0`). -/
theorem integral_ouEigenfunction_mul_ouEigenfunction {γ : ℝ} (hγ : 0 < γ) (m n : ℕ) :
    ∫ x : ℝ, ouEigenfunction γ m x * ouEigenfunction γ n x = if m = n then 1 else 0 := by
  have hinner : inner ℝ (ouEigenfunctionLp γ hγ m) (ouEigenfunctionLp γ hγ n) =
      if m = n then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp (ouHilbertBasis γ hγ).orthonormal m n
  rw [MeasureTheory.L2.inner_def] at hinner; rw [← hinner]; refine integral_congr_ae ?_
  filter_upwards [coeFn_ouEigenfunctionLp hγ m, coeFn_ouEigenfunctionLp hγ n] with x hm hn
  simp [hm, hn, mul_comm]

/-- Unconditional `L²(ℝ)` eigenfunction expansion (`\label{sol}`, lines 485–488). -/
theorem hasSum_ouEigenfunctionLp_expansion {γ : ℝ} (hγ : 0 < γ)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℕ ↦ inner ℝ (ouEigenfunctionLp γ hγ n) g • ouEigenfunctionLp γ hγ n) g := by
  simpa only [ouEigenfunctionLp_def, (ouHilbertBasis γ hγ).repr_apply_apply] using
    (ouHilbertBasis γ hγ).hasSum_repr g

private lemma abs_hermiteFunction_le_of_exp {r : ℝ} (hr : 0 < r) (n : ℕ) (u : ℝ) :
    |TauCeti.hermiteFunction n u| ≤
      Real.sqrt (Real.sqrt (Real.pi * (1 - Real.exp (-r) ^ 2)))⁻¹ * Real.exp (n * r / 2) := by
  set w : ℝ := Real.exp (-r)
  have hw_pos : 0 < w := Real.exp_pos (-r)
  have hw_lt1 : w < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs_pos : 0 < Real.sqrt (Real.pi * (1 - w ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by nlinarith))
  have hle : w ^ n * TauCeti.hermiteFunction n u ^ 2 ≤ Real.mehlerKernel w u u := by
    have h1 := le_hasSum
      (Real.hasSum_hermiteFunction_bilinear (abs_lt.mpr ⟨by linarith, hw_lt1⟩) u u)
      n fun m _ ↦ by rw [mul_assoc]; exact mul_nonneg (pow_nonneg hw_pos.le m) (mul_self_nonneg _)
    linarith [show w ^ n * TauCeti.hermiteFunction n u ^ 2 =
      w ^ n * TauCeti.hermiteFunction n u * TauCeti.hermiteFunction n u by ring]
  have hker_le : Real.mehlerKernel w u u ≤ (Real.sqrt (Real.pi * (1 - w ^ 2)))⁻¹ := by
    rw [Real.mehlerKernel_def, one_div]; refine mul_le_of_le_one_right (inv_nonneg.mpr hs_pos.le) ?_
    rw [Real.exp_le_one_iff, neg_nonpos]; refine div_nonneg ?_ (by nlinarith)
    rw [show (1 + w ^ 2) * (u ^ 2 + u ^ 2) - 4 * w * u * u = 2 * ((1 - w) * u) ^ 2 by ring]
    positivity
  have hsq : TauCeti.hermiteFunction n u ^ 2 ≤
      (Real.sqrt (Real.pi * (1 - w ^ 2)))⁻¹ * Real.exp ((n : ℝ) * r) := by
    have h1 := hle.trans hker_le
    rw [← le_div_iff₀' (pow_pos hw_pos n), div_eq_mul_inv, show (w ^ n)⁻¹ = Real.exp ((n : ℝ) * r)
      from by dsimp only [w]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring] at h1
    exact h1
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (inv_nonneg.mpr hs_pos.le),
    ← Real.exp_half, show ((n : ℝ) * r) / 2 = (n : ℝ) * r / 2 by ring] at hsqrt

private lemma isFokkerPlanckSolOn_ou_rect {γ : ℝ} (hγ : 0 < γ)
    (g : Lp ℝ 2 (volume : Measure ℝ)) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    let c : ℕ → ℝ := fun n ↦ inner ℝ (ouEigenfunctionLp γ hγ n) g
    IsFokkerPlanckSolOn (Ioo (-R) R ×ˢ Ioi δ)
      (fun q ↦ stationaryDrift (ouPrepotential γ) q.1) 1
      (eigenExpansionSeries (ouPrepotential γ) c (ouEigenfunction γ) (ouEigenvalue γ)) := by
  intro c
  set r : ℝ := γ * δ / 2; have hr : 0 < r := by positivity
  set K : ℝ := Real.sqrt (Real.sqrt (Real.pi * (1 - Real.exp (-r) ^ 2)))⁻¹
  set sc : ℝ := Real.sqrt (Real.sqrt (γ / 2)); set c0 : ℝ := Real.sqrt (γ / 2)
  set q : ℝ := Real.exp (-3 * γ * δ / 4)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hbd : ∀ (n m : ℕ) (x : ℝ) {t : ℝ}, δ < t → m ≤ n + 1 →
      |c n| * |TauCeti.hermiteFunction m (c0 * x)| * Real.exp (-ouEigenvalue γ n * t) ≤
        ‖g‖ * (K * Real.exp (r / 2)) * q ^ n := fun n m x {t} ht hm ↦ by
    have hc_bd : |c n| ≤ ‖g‖ := by
      have hn : ‖ouEigenfunctionLp γ hγ n‖ = 1 := (ouHilbertBasis γ hγ).orthonormal.norm_eq_one n
      simpa [hn] using abs_real_inner_le_norm (ouEigenfunctionLp γ hγ n) g
    have hψ := abs_hermiteFunction_le_of_exp hr m (c0 * x)
    have hnt : (n : ℝ) * γ * δ ≤ (n : ℝ) * γ * t := by gcongr
    have hm_le : (m : ℝ) * (r / 2) ≤ ((n : ℝ) + 1) * (r / 2) := by
      have : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm
      gcongr
    have harg : (m : ℝ) * r / 2 + -((n : ℝ) * γ) * t ≤ r / 2 + (n : ℝ) * (-3 * γ * δ / 4) := by
      have hmr : (m : ℝ) * r / 2 = (m : ℝ) * (r / 2) := by ring
      dsimp only [r] at hm_le ⊢; linarith
    have hexp : Real.exp ((m : ℝ) * r / 2) * Real.exp (-ouEigenvalue γ n * t) ≤
        Real.exp (r / 2) * q ^ n := by
      rw [← Real.exp_add, ouEigenvalue_def, show q ^ n = Real.exp ((n : ℝ) * (-3 * γ * δ / 4)) from
        by dsimp only [q]; rw [← Real.exp_nat_mul], ← Real.exp_add]
      exact Real.exp_le_exp.mpr harg
    calc _ ≤ ‖g‖ * (K * Real.exp ((m : ℝ) * r / 2)) * Real.exp (-ouEigenvalue γ n * t) := by gcongr
      _ = ‖g‖ * K * (Real.exp ((m : ℝ) * r / 2) * Real.exp (-ouEigenvalue γ n * t)) := by ring
      _ ≤ ‖g‖ * K * (Real.exp (r / 2) * q ^ n) := by gcongr
      _ = _ := by ring
  have hsum_lin : ∀ A : ℝ, Summable fun n : ℕ ↦ A * ((n : ℝ) + 1) * q ^ n := fun A ↦
    (((summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0])).mul_left
      A).add ((summable_geometric_of_lt_one hq0 hq1).mul_left A)).congr fun n ↦ by
        simp only [pow_one]; ring
  have hφ_d1 : ∀ n : ℕ, deriv (ouEigenfunction γ n) = fun x ↦ sc * c0 *
      (Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) (c0 * x) -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) (c0 * x)) := fun n ↦
    funext fun x ↦ by
      rw [show ouEigenfunction γ n = fun y ↦ sc * TauCeti.hermiteFunction n (c0 * y) from rfl,
        deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, TauCeti.deriv_hermiteFunction]
      ring
  have hsqrt_le : ∀ m : ℕ, Real.sqrt ((m : ℝ) / 2) ≤ (m : ℝ) + 1 := fun m ↦
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩
  set B := ‖g‖ * (K * Real.exp (r / 2))
  refine isFokkerPlanckSolOn_eigenExpansionSeries isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    isOpen_Ioi (convex_Ioi δ).isPreconnected ⟨0, neg_lt_zero.mpr hR, hR⟩ ⟨δ + 1, lt_add_one δ⟩
    c (ouEigenfunction γ) (ouEigenvalue γ)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (sc * B))
    (hsum_lin (2 * sc * c0 * B)) (hsum_lin (sc * c0 ^ 2 * ((c0 * R) ^ 2 + 2) * B))
    (hsum_lin (sc * γ * B))
    (fun x _ ↦ ((contDiff_ouPrepotential γ).differentiable (by simp)) x)
    (fun x _ ↦ by
      rw [show deriv (ouPrepotential γ) = fun y ↦ γ * y / 2 from funext (deriv_ouPrepotential γ)]
      exact ((hasDerivAt_id' x).const_mul γ |>.div_const 2).differentiableAt)
    (fun n x _ ↦ ((contDiff_ouEigenfunction γ n).differentiable (by simp)) x)
    (fun n x _ ↦ by
      rw [hφ_d1 n]
      exact ((contDiff_const.mul ((contDiff_const.mul ((TauCeti.contDiff_hermiteFunction _).comp
        (contDiff_const.mul contDiff_id))).sub (contDiff_const.mul
        ((TauCeti.contDiff_hermiteFunction _).comp
          (contDiff_const.mul contDiff_id))))).differentiable (by simp)) x)
    (fun n x _ ↦ by
      rw [show stationaryPotential (ouPrepotential γ) = ouPotential γ from
        funext (stationaryPotential_ouPrepotential γ)]
      exact schrodingerOp_ouPotential_ouEigenfunction hγ n x)
    (fun n x _ t ht ↦ ?_) (fun n x _ t ht ↦ ?_) (fun n x hx t ht ↦ ?_) (fun n x _ t ht ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, ouEigenfunction_def, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_pos _).le]
    calc _ = sc *
          (|c n| * |TauCeti.hermiteFunction n (c0 * x)| * Real.exp (-ouEigenvalue γ n * t)) :=
          by ring
      _ ≤ sc * (B * q ^ n) :=
          mul_le_mul_of_nonneg_left (hbd n n x ht (Nat.le_succ n)) (Real.sqrt_nonneg _)
      _ = sc * B * q ^ n := by ring
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, hφ_d1 n, abs_of_nonneg (Real.exp_pos _).le,
      abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have htri : |Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) (c0 * x) -
          Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) (c0 * x)| ≤
        Real.sqrt ((n : ℝ) / 2) * |TauCeti.hermiteFunction (n - 1) (c0 * x)| +
          Real.sqrt (((n : ℝ) + 1) / 2) * |TauCeti.hermiteFunction (n + 1) (c0 * x)| := by
      simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
        abs_sub (Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) (c0 * x))
          (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) (c0 * x))
    have hsqrt_s : Real.sqrt (((n : ℝ) + 1) / 2) ≤ (n : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have h1 := mul_le_mul (hsqrt_le n) (hbd n (n - 1) x ht (Nat.sub_le_of_le_add (by omega)))
      (by positivity) (by positivity)
    have h2 := mul_le_mul hsqrt_s (hbd n (n + 1) x ht (le_refl _)) (by positivity) (by positivity)
    have hsc0 : 0 ≤ sc * c0 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc _ = sc * c0 * (|Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) (c0 * x) -
            Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) (c0 * x)| *
            (|c n| * Real.exp (-ouEigenvalue γ n * t))) := by ring
      _ ≤ sc * c0 * ((Real.sqrt ((n : ℝ) / 2) * |TauCeti.hermiteFunction (n - 1) (c0 * x)| +
            Real.sqrt (((n : ℝ) + 1) / 2) * |TauCeti.hermiteFunction (n + 1) (c0 * x)|) *
            (|c n| * Real.exp (-ouEigenvalue γ n * t))) := by gcongr
      _ = sc * c0 * (Real.sqrt ((n : ℝ) / 2) * (|c n| * |TauCeti.hermiteFunction (n - 1) (c0 * x)| *
            Real.exp (-ouEigenvalue γ n * t)) +
            Real.sqrt (((n : ℝ) + 1) / 2) * (|c n| * |TauCeti.hermiteFunction (n + 1) (c0 * x)| *
            Real.exp (-ouEigenvalue γ n * t))) := by ring
      _ ≤ sc * c0 * (((n : ℝ) + 1) * (B * q ^ n) + ((n : ℝ) + 1) * (B * q ^ n)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hsc0
      _ = 2 * sc * c0 * B * ((n : ℝ) + 1) * q ^ n := by ring
  · have hsqx : (c0 * x) ^ 2 ≤ (c0 * R) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
        rw [abs_of_pos hR]; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
        (sq_nonneg c0)
    have hpoly : |(c0 * x) ^ 2 - (2 * (n : ℝ) + 1)| ≤ ((c0 * R) ^ 2 + 2) * ((n : ℝ) + 1) := by
      have htri : |(c0 * x) ^ 2 - (2 * (n : ℝ) + 1)| ≤ (c0 * x) ^ 2 + (2 * (n : ℝ) + 1) := by
        linarith [abs_sub ((c0 * x) ^ 2) (2 * (n : ℝ) + 1),
          abs_of_nonneg (sq_nonneg (c0 * x)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (c0 * R)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, deriv_deriv_ouEigenfunction, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (sq_nonneg c0),
      abs_of_nonneg (Real.exp_pos _).le]
    calc _ = sc * c0 ^ 2 * |(c0 * x) ^ 2 - (2 * (n : ℝ) + 1)| * (|c n| *
            |TauCeti.hermiteFunction n (c0 * x)| * Real.exp (-ouEigenvalue γ n * t)) := by ring
      _ ≤ sc * c0 ^ 2 * (((c0 * R) ^ 2 + 2) * ((n : ℝ) + 1)) * (B * q ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
            (hbd n n x ht (Nat.le_succ n)) (by positivity) (by positivity)
      _ = sc * c0 ^ 2 * ((c0 * R) ^ 2 + 2) * B * ((n : ℝ) + 1) * q ^ n := by ring
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, ouEigenfunction_def, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), ouEigenvalue_def, abs_neg, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_of_pos hγ, abs_of_nonneg (Real.exp_pos _).le]
    calc _ = sc * (n : ℝ) * γ * (|c n| * |TauCeti.hermiteFunction n (c0 * x)| *
            Real.exp (-ouEigenvalue γ n * t)) := by rw [ouEigenvalue_def]; ring
      _ ≤ sc * ((n : ℝ) + 1) * γ * (B * q ^ n) :=
          mul_le_mul (by gcongr; linarith) (hbd n n x ht (Nat.le_succ n))
            (by positivity) (by positivity)
      _ = sc * γ * B * ((n : ℝ) + 1) * q ^ n := by ring

/-- **Unconditional stationary OU eigenfunction-series FPE theorem** (`\label{sol}`): for every
`γ > 0` and `g ∈ L²(ℝ)`, `P(x, t) = φ₀(x) ∑' n, ⟨φₙ, g⟩ φₙ(x) exp (-n γ t)` solves the
stationary OU FPE classically on `Set.univ ×ˢ Set.Ioi 0`. -/
theorem isFokkerPlanckSolOn_ouEigenExpansion {γ : ℝ} (hγ : 0 < γ)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    let c : ℕ → ℝ := fun n ↦ inner ℝ (ouEigenfunctionLp γ hγ n) g
    IsFokkerPlanckSolOn (Set.univ ×ˢ Set.Ioi 0) (fun q ↦ -γ * q.1) 1
      (eigenExpansionSeries (ouPrepotential γ) c (ouEigenfunction γ) (ouEigenvalue γ)) := by
  intro c
  set P := eigenExpansionSeries (ouPrepotential γ) c (ouEigenfunction γ) (ouEigenvalue γ)
  have hmem : ∀ p : ℝ × ℝ, p ∈ Set.univ ×ˢ Set.Ioi 0 →
      p ∈ Ioo (-(|p.1| + 1)) (|p.1| + 1) ×ˢ Ioi (p.2 / 2) := fun p hp ↦
    ⟨⟨by linarith [neg_abs_le p.1], by linarith [le_abs_self p.1]⟩,
      by simpa only [mem_Ioi] using half_lt_self (mem_Ioi.mp hp.2)⟩
  have hrect := fun p (hp : p ∈ Set.univ ×ˢ Set.Ioi 0) ↦
    (isFokkerPlanckSolOn_iff _ _ _ _).mp
      ((isFokkerPlanckSolOn_ou_rect hγ g (R := |p.1| + 1) (δ := p.2 / 2)
        (by positivity) (half_pos (mem_Ioi.mp hp.2))).congrOn (isOpen_Ioo.prod isOpen_Ioi)
        (fun q _ ↦ stationaryDrift_ouPrepotential γ q.1) (fun _ _ ↦ rfl))
  rw [isFokkerPlanckSolOn_iff]
  exact ⟨fun p hp ↦ (hrect p hp).1 p (hmem p hp), fun p hp ↦ (hrect p hp).2.1 p (hmem p hp),
    fun p hp ↦ (hrect p hp).2.2.1 p (hmem p hp), fun p hp ↦ (hrect p hp).2.2.2.1 p (hmem p hp),
    fun p hp ↦ (hrect p hp).2.2.2.2 p (hmem p hp)⟩

end EigenExpansion

/-! ### 3. Stationary Darboux Transformation, Spectral Shift, and `L²` Norm Relation -/

section StationaryDarboux

/-- Stationary Darboux partner potential `Ṽ(x) = W'(x)^2 + W''(x)` (`\label{tV}`, line 509). -/
@[expose] noncomputable def stationaryPartnerPotential (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv W x ^ 2 + deriv (deriv W) x
/-- Definitional unfolding of `stationaryPartnerPotential`. -/
theorem stationaryPartnerPotential_def (W : ℝ → ℝ) (x : ℝ) :
    stationaryPartnerPotential W x = deriv W x ^ 2 + deriv (deriv W) x := rfl
/-- Pointwise evaluation formula for `stationaryPartnerPotential`. -/
@[simp, grind =] theorem stationaryPartnerPotential_apply (W : ℝ → ℝ) (x : ℝ) :
    stationaryPartnerPotential W x = deriv W x ^ 2 + deriv (deriv W) x := rfl

/-- Stationary Darboux / SUSY annihilation operator `A₀ φ = (∂_x + W') φ`
(`\label{link}`, line 507). -/
@[expose] noncomputable def susyAnnihilationOp (W φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv φ x + deriv W x * φ x
/-- Definitional unfolding of `susyAnnihilationOp`. -/
theorem susyAnnihilationOp_def (W φ : ℝ → ℝ) (x : ℝ) :
    susyAnnihilationOp W φ x = deriv φ x + deriv W x * φ x := rfl
/-- Pointwise evaluation formula for `susyAnnihilationOp`. -/
@[simp, grind =] theorem susyAnnihilationOp_apply (W φ : ℝ → ℝ) (x : ℝ) :
    susyAnnihilationOp W φ x = deriv φ x + deriv W x * φ x := rfl

/-- Ground-state annihilation `A₀ φ₀ = 0` (line 513). -/
theorem susyAnnihilationOp_groundStatePhi0 {W : ℝ → ℝ} {x : ℝ} (hW : DifferentiableAt ℝ W x) :
    susyAnnihilationOp W (groundStatePhi0 W) x = 0 := by
  have hd : HasDerivAt (groundStatePhi0 W) (Real.exp (-W x) * (-deriv W x)) x :=
    hW.hasDerivAt.neg.exp
  rw [susyAnnihilationOp_def, hd.deriv, groundStatePhi0_def]; ring

/-- Bridge from `ODE.darbouxTransform` at `φ₀ = exp (-W)` to `susyAnnihilationOp W`. -/
theorem darbouxTransform_groundStatePhi0 {W φ : ℝ → ℝ} {x : ℝ} (hW : DifferentiableAt ℝ W x) :
    ODE.darbouxTransform (groundStatePhi0 W) φ x = susyAnnihilationOp W φ x := by
  have hd : HasDerivAt (groundStatePhi0 W) (Real.exp (-W x) * (-deriv W x)) x :=
    hW.hasDerivAt.neg.exp
  rw [ODE.darbouxTransform_eq_sub (groundStatePhi0_pos W x).ne', hd.deriv,
    groundStatePhi0_def, susyAnnihilationOp_def]; field_simp; ring

/-- Bridge from `ODE.darbouxPotential` at `φ₀ = exp (-W)` to `stationaryPartnerPotential W`. -/
theorem darbouxPotential_groundStatePhi0 (W : ℝ → ℝ) (x : ℝ) :
    ODE.darbouxPotential (stationaryPotential W) (groundStatePhi0 W) x =
      stationaryPartnerPotential W x := by
  have hlog : (fun t ↦ Real.log |groundStatePhi0 W t|) = fun t ↦ -W t :=
    funext fun t ↦ by rw [groundStatePhi0_def, abs_of_pos (Real.exp_pos _), Real.log_exp]
  rw [ODE.darbouxPotential_def, hlog,
    show deriv (fun t ↦ -W t) = fun t ↦ -deriv W t from funext fun _ ↦ deriv.neg,
    show deriv (fun t ↦ -deriv W t) x = -deriv (deriv W) x from deriv.neg,
    stationaryPotential_def, stationaryPartnerPotential_def]; ring

/-- **Stationary Darboux intertwining theorem** (`\label{tV}`, `\label{link}`, lines 495–520). -/
theorem schrodingerOp_stationaryPartnerPotential {W φ : ℝ → ℝ} {lam x : ℝ}
    (hW : ContDiffAt ℝ 2 W x) (hφ : ContDiffAt ℝ 2 φ x)
    (heig : ODE.schrodingerOp (stationaryPotential W) φ =ᶠ[𝓝 x] fun t ↦ lam * φ t) :
    ODE.schrodingerOp (stationaryPartnerPotential W) (susyAnnihilationOp W φ) x =
      lam * susyAnnihilationOp W φ x := by
  have hW_ev : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 W t := (hW.eventually (by simp)).mono fun _ ht ↦ ht
  have heig0 : ODE.schrodingerOp (stationaryPotential W) (groundStatePhi0 W) =ᶠ[𝓝 x]
      fun t ↦ 0 * groundStatePhi0 W t :=
    hW_ev.mono fun t ht ↦ (schrodingerOp_stationaryPotential_groundStatePhi0 ht).trans
      (zero_mul _).symm
  have hφ0_cd : ContDiffAt ℝ 2 (groundStatePhi0 W) x := hW.neg.exp
  have hdarb :=
    ODE.schrodingerOp_darbouxTransform hφ0_cd hφ (groundStatePhi0_pos W x).ne' heig0 heig
  have htr_ev : ODE.darbouxTransform (groundStatePhi0 W) φ =ᶠ[𝓝 x] susyAnnihilationOp W φ :=
    hW_ev.mono fun t ht ↦ darbouxTransform_groundStatePhi0 (ht.differentiableAt (by norm_num))
  rw [ODE.schrodingerOp_congr (darbouxPotential_groundStatePhi0 W x) htr_ev, htr_ev.eq_of_nhds]
    at hdarb
  exact hdarb

/-- SUSY factorization `(-∂_x + W') A₀ φ = H φ`. -/
theorem susy_factorization {W φ : ℝ → ℝ} {x : ℝ}
    (hW : ContDiffAt ℝ 2 W x) (hφ : ContDiffAt ℝ 2 φ x) :
    -deriv (susyAnnihilationOp W φ) x + deriv W x * susyAnnihilationOp W φ x =
      ODE.schrodingerOp (stationaryPotential W) φ x := by
  have hW'_d := (hW.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hφ_d := hφ.differentiableAt (by norm_num)
  have hφ'_d := (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hda : HasDerivAt (susyAnnihilationOp W φ)
      (deriv (deriv φ) x + (deriv (deriv W) x * φ x + deriv W x * deriv φ x)) x :=
    (hφ'_d.hasDerivAt.add (hW'_d.hasDerivAt.mul hφ_d.hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ susyAnnihilationOp_def W φ y)
  rw [hda.deriv, susyAnnihilationOp_def, ODE.schrodingerOp_def, stationaryPotential_def]; ring

/-- **`L²` norm relation for the SUSY annihilation operator**: `∫ (A₀ φ)^2 = lam * ∫ φ^2`. -/
theorem integral_sq_susyAnnihilationOp_eq {W φ : ℝ → ℝ} {lam : ℝ}
    (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 2 φ)
    (heig : ∀ x : ℝ, ODE.schrodingerOp (stationaryPotential W) φ x = lam * φ x)
    (hint_uv : Integrable (fun x : ℝ ↦ susyAnnihilationOp W φ x * φ x) volume)
    (hint_uv' : Integrable (fun x : ℝ ↦ susyAnnihilationOp W φ x * deriv φ x) volume)
    (hint_u'v : Integrable (fun x : ℝ ↦ deriv (susyAnnihilationOp W φ) x * φ x) volume)
    (hint_W : Integrable (fun x : ℝ ↦ deriv W x * φ x * susyAnnihilationOp W φ x) volume) :
    ∫ x : ℝ, susyAnnihilationOp W φ x ^ 2 = lam * ∫ x : ℝ, φ x ^ 2 := by
  have hu_d : ∀ x : ℝ, DifferentiableAt ℝ (susyAnnihilationOp W φ) x := fun x ↦
    (((hφ.contDiffAt (x := x)).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by simp) |>.add (((hW.contDiffAt (x := x)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by simp) |>.mul
      (hφ.differentiable (by norm_num) x))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (susyAnnihilationOp_def W φ y).symm)
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hu_d x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable (by norm_num) x).hasDerivAt) hint_uv' hint_u'v hint_uv
  have hsplit : (fun x : ℝ ↦ susyAnnihilationOp W φ x ^ 2) =
      fun x : ℝ ↦ susyAnnihilationOp W φ x * deriv φ x +
        deriv W x * φ x * susyAnnihilationOp W φ x :=
    funext fun x ↦ by rw [sq, susyAnnihilationOp_def]; ring
  have hneg : Integrable (fun x : ℝ ↦ -(deriv (susyAnnihilationOp W φ) x * φ x)) volume :=
    hint_u'v.neg
  have hni : (-∫ x : ℝ, deriv (susyAnnihilationOp W φ) x * φ x) =
      ∫ x : ℝ, -(deriv (susyAnnihilationOp W φ) x * φ x) := by rw [integral_neg]
  have hint_eq : (fun x : ℝ ↦ -(deriv (susyAnnihilationOp W φ) x * φ x) +
        deriv W x * φ x * susyAnnihilationOp W φ x) =
      fun x : ℝ ↦ lam * φ x ^ 2 := funext fun x ↦ by
    have hfac := susy_factorization hW.contDiffAt hφ.contDiffAt (x := x); rw [heig x] at hfac
    calc _ = (-deriv (susyAnnihilationOp W φ) x +
          deriv W x * susyAnnihilationOp W φ x) * φ x := by ring
      _ = lam * φ x ^ 2 := by rw [hfac]; ring
  rw [hsplit, integral_add hint_uv' hint_W, hibp, hni, ← integral_add hneg hint_W,
    hint_eq, integral_const_mul]

/-- Explicit stationary OU annihilation ladder identity `A₀ φ_{n+1} = √((n + 1) γ) φₙ` (`γ > 0`). -/
theorem susyAnnihilationOp_ouEigenfunction_succ {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (x : ℝ) :
    susyAnnihilationOp (ouPrepotential γ) (ouEigenfunction γ (n + 1)) x =
      Real.sqrt (((n : ℝ) + 1) * γ) * ouEigenfunction γ n x := by
  set c : ℝ := Real.sqrt (γ / 2)
  have hc_sq : c * c = γ / 2 := Real.mul_self_sqrt (by positivity)
  have hd : deriv (ouEigenfunction γ (n + 1)) x =
      Real.sqrt c * c * deriv (TauCeti.hermiteFunction (n + 1)) (c * x) := by
    rw [show ouEigenfunction γ (n + 1) =
        fun y ↦ Real.sqrt c * TauCeti.hermiteFunction (n + 1) (c * y) from rfl,
      deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]; ring
  have hann := TauCeti.mul_add_deriv_hermiteFunction (n + 1) (c * x)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hann
  have hsqrt_id : c * Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt (((n : ℝ) + 1) * γ) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [susyAnnihilationOp_def, hd, deriv_ouPrepotential, ouEigenfunction_def, ouEigenfunction_def]
  calc Real.sqrt c * c * deriv (TauCeti.hermiteFunction (n + 1)) (c * x) +
        γ * x / 2 * (Real.sqrt c * TauCeti.hermiteFunction (n + 1) (c * x))
      = Real.sqrt c * c * ((c * x) * TauCeti.hermiteFunction (n + 1) (c * x) +
          deriv (TauCeti.hermiteFunction (n + 1)) (c * x)) := by
        rw [show γ * x / 2 = c * (c * x) by calc γ * x / 2 = (γ / 2) * x := by ring
            _ = (c * c) * x := by rw [hc_sq]
            _ = c * (c * x) := by ring]; ring
    _ = Real.sqrt c * (c * Real.sqrt (2 * ((n : ℝ) + 1))) * TauCeti.hermiteFunction n (c * x) := by
        rw [hann]; ring
    _ = Real.sqrt (((n : ℝ) + 1) * γ) * (Real.sqrt c * TauCeti.hermiteFunction n (c * x)) := by
        rw [hsqrt_id]; ring

/-- Explicit `L²` norm relation `∫ (A₀ φ_{n+1})^2 = (n + 1) γ = λ_{n+1}` on OU modes (`γ > 0`). -/
theorem integral_sq_susyAnnihilationOp_ouEigenfunction_succ {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∫ x : ℝ, susyAnnihilationOp (ouPrepotential γ) (ouEigenfunction γ (n + 1)) x ^ 2 =
      ouEigenvalue γ (n + 1) := by
  have hpt : (fun x : ℝ ↦ susyAnnihilationOp (ouPrepotential γ) (ouEigenfunction γ (n + 1)) x ^ 2) =
      fun x : ℝ ↦ (((n : ℝ) + 1) * γ) * (ouEigenfunction γ n x * ouEigenfunction γ n x) :=
    funext fun x ↦ by
      rw [susyAnnihilationOp_ouEigenfunction_succ hγ n x, mul_pow, Real.sq_sqrt (by positivity), sq]
  rw [hpt, integral_const_mul, integral_ouEigenfunction_mul_ouEigenfunction hγ n n]; simp

end StationaryDarboux

/-! ### 4. Shape Invariance, Appendix Partner Derivation, and Forward Hierarchy -/

section ShapeInvariantAppendix

/-- Stationary shape invariance `\label{SI}` (line 531). -/
theorem stationaryPartnerPotential_eq_stationaryPotential_add {α : Type*} {U : Set ℝ}
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ}
    (hSI : IsShapeInvariantChain U W a R) (m : ℤ) {x : ℝ} (hx : x ∈ U) :
    stationaryPartnerPotential (W (a m)) x = stationaryPotential (W (a (m + 1))) x + R (a m) := by
  rw [stationaryPartnerPotential_def, stationaryPotential_def]; linarith [hSI m x hx]

/-- Spectral shift (`\label{link1}`, lines 541–547):
`(-∂_x^2 + V₁)(A₀ φ) = (lam - R(a_m)) (A₀ φ)`. -/
theorem schrodingerOp_shapeInvariant_shift {α : Type*} {U : Set ℝ}
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ}
    (hSI : IsShapeInvariantChain U W a R) (m : ℤ) {φ : ℝ → ℝ} {lam x : ℝ}
    (hx : x ∈ U) (hW : ContDiffAt ℝ 2 (W (a m)) x) (hφ : ContDiffAt ℝ 2 φ x)
    (heig : ODE.schrodingerOp (stationaryPotential (W (a m))) φ =ᶠ[𝓝 x] fun t ↦ lam * φ t) :
    ODE.schrodingerOp (stationaryPotential (W (a (m + 1))))
        (susyAnnihilationOp (W (a m)) φ) x =
      (lam - R (a m)) * susyAnnihilationOp (W (a m)) φ x := by
  have h1 := schrodingerOp_stationaryPartnerPotential hW hφ heig
  rw [ODE.schrodingerOp_def, stationaryPartnerPotential_eq_stationaryPotential_add hSI m hx,
    add_mul] at h1
  rw [ODE.schrodingerOp_def]; linarith

/-- Parameter-replacement solution (line 549). -/
theorem isFokkerPlanckSolOn_paramReplace {α : Type*} {Ω : Set (ℝ × ℝ)}
    {W : α → ℝ → ℝ} (P_fam : α → ℝ × ℝ → ℝ) (a₁ : α)
    (hP : ∀ a : α, IsFokkerPlanckSolOn Ω (fun q ↦ stationaryDrift (W a) q.1) 1 (P_fam a)) :
    IsFokkerPlanckSolOn Ω (fun q ↦ stationaryDrift (W a₁) q.1) 1 (P_fam a₁) := hP a₁

/-- Finite-sum version of `\label{AP}` (lines 555–560). -/
theorem susyAnnihilationOp_eigenExpansion_partial {W₀ : ℝ → ℝ} {R₀ : ℝ}
    (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ0 : φ 0 = groundStatePhi0 W₀) (hlam0 : lam 0 = 0)
    {x : ℝ} (hW : DifferentiableAt ℝ W₀ x) (hφ : ∀ n : ℕ, DifferentiableAt ℝ (φ n) x)
    (N : ℕ) (t : ℝ) :
    susyAnnihilationOp W₀
        (fun y ↦ ∑ n ∈ Finset.range (N + 1), c n * φ n y * Real.exp (-lam n * t)) x =
      Real.exp (-R₀ * t) *
        ∑ n ∈ Finset.range N,
          c (n + 1) * susyAnnihilationOp W₀ (φ (n + 1)) x * Real.exp (-(lam (n + 1) - R₀) * t) := by
  have hd : HasDerivAt (fun y ↦ ∑ n ∈ Finset.range (N + 1), c n * φ n y * Real.exp (-lam n * t))
      (∑ n ∈ Finset.range (N + 1), c n * deriv (φ n) x * Real.exp (-lam n * t)) x :=
    HasDerivAt.fun_sum fun n _ ↦ (((hφ n).hasDerivAt.const_mul (c n)).mul_const _).congr_deriv
      (by ring)
  rw [susyAnnihilationOp_def, hd.deriv, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_range_succ', Finset.mul_sum]
  have h0 : c 0 * deriv (φ 0) x * Real.exp (-lam 0 * t) +
      deriv W₀ x * (c 0 * φ 0 x * Real.exp (-lam 0 * t)) = 0 := by
    have hA0 := susyAnnihilationOp_groundStatePhi0 hW; rw [susyAnnihilationOp_def, ← hφ0] at hA0
    rw [hlam0, neg_zero, zero_mul, Real.exp_zero, mul_one, mul_one]; linear_combination c 0 * hA0
  rw [h0, add_zero]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp : Real.exp (-R₀ * t) * Real.exp (-(lam (n + 1) - R₀) * t) =
      Real.exp (-lam (n + 1) * t) := by rw [← Real.exp_add]; congr 1; ring
  rw [susyAnnihilationOp_def, ← hexp]; ring

/-- Infinite-series version of `\label{AP}` (lines 555–560). -/
theorem susyAnnihilationOp_eigenExpansion_series {I : Set ℝ} (hI : IsOpen I)
    (hIp : IsPreconnected I) (hIne : I.Nonempty)
    {W₀ : ℝ → ℝ} {R₀ : ℝ} (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    {u₀ u₁ : ℕ → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁) (hφ0 : φ 0 = groundStatePhi0 W₀)
    (hW : ∀ x ∈ I, DifferentiableAt ℝ W₀ x) (hφ : ∀ n, ∀ x ∈ I, DifferentiableAt ℝ (φ n) x)
    (t : ℝ) (hb0 : ∀ n, ∀ x ∈ I, ‖c n * φ n x * Real.exp (-lam n * t)‖ ≤ u₀ n)
    (hb1 : ∀ n, ∀ x ∈ I, ‖c n * deriv (φ n) x * Real.exp (-lam n * t)‖ ≤ u₁ n)
    {x : ℝ} (hx : x ∈ I) :
    susyAnnihilationOp W₀ (fun y ↦ ∑' n : ℕ, c n * φ n y * Real.exp (-lam n * t)) x =
      Real.exp (-R₀ * t) *
        ∑' n : ℕ,
          c (n + 1) * susyAnnihilationOp W₀ (φ (n + 1)) x * Real.exp (-(lam (n + 1) - R₀) * t) := by
  have hd := hasDerivAt_eigenExpansion_fst hI hIp hIne c φ lam hu₀ hu₁ hφ t hb0 hb1 hx
  have hs0 : Summable fun n : ℕ ↦ c n * φ n x * Real.exp (-lam n * t) :=
    .of_norm_bounded hu₀ fun n ↦ hb0 n x hx
  have hs1 : Summable fun n : ℕ ↦ c n * deriv (φ n) x * Real.exp (-lam n * t) :=
    .of_norm_bounded hu₁ fun n ↦ hb1 n x hx
  have h0 : c 0 * deriv (φ 0) x * Real.exp (-lam 0 * t) +
      deriv W₀ x * (c 0 * φ 0 x * Real.exp (-lam 0 * t)) = 0 := by
    have hA0 := susyAnnihilationOp_groundStatePhi0 (hW x hx)
    rw [susyAnnihilationOp_def, ← hφ0] at hA0; linear_combination c 0 * Real.exp (-lam 0 * t) * hA0
  rw [susyAnnihilationOp_def, hd.deriv, ← tsum_mul_left, ← hs1.tsum_add (hs0.mul_left _),
    (hs1.add (hs0.mul_left (deriv W₀ x))).tsum_eq_zero_add, h0, zero_add]
  have hterm : ∀ n : ℕ,
      c (n + 1) * deriv (φ (n + 1)) x * Real.exp (-lam (n + 1) * t) +
        deriv W₀ x * (c (n + 1) * φ (n + 1) x * Real.exp (-lam (n + 1) * t)) =
      Real.exp (-R₀ * t) *
        (c (n + 1) * susyAnnihilationOp W₀ (φ (n + 1)) x * Real.exp (-(lam (n + 1) - R₀) * t)) :=
    fun n ↦ by
      have hexp : Real.exp (-R₀ * t) * Real.exp (-(lam (n + 1) - R₀) * t) =
          Real.exp (-lam (n + 1) * t) := by rw [← Real.exp_add]; congr 1; ring
      rw [susyAnnihilationOp_def, ← hexp]; ring
  simp_rw [hterm]; exact tsum_mul_left

/-- Equivalence of Appendix Eq. (571) and `ShapeInvariance.stationaryForwardStep` (Eq. (578)). -/
theorem stationaryForwardStep_eq_susyAnnihilationOp {α : Type*} (W : α → ℝ → ℝ)
    (a : ℤ → α) (R : α → ℝ) (m : ℤ) (P_prev : ℝ × ℝ → ℝ) (x t : ℝ) :
    stationaryForwardStep W a R m P_prev (x, t) =
      Real.exp (-(W (a (m + 1)) x - R (a m) * t)) *
        susyAnnihilationOp (W (a m)) (fun y ↦ Real.exp (W (a m) y) * P_prev (y, t)) x := by
  rw [stationaryForwardStep_def, susyAnnihilationOp_def, partialFst_def]

/-- Exact agreement between `stationaryForwardStep` (Eq. (571)) and the shifted eigenfunction
expansion (Eq. (566) with normalized prefactor `groundStatePhi0 (W (a (m + 1)))`). -/
theorem stationaryForwardStep_eq_eigenExpansion {α : Type*} {I : Set ℝ} (hI : IsOpen I)
    (hIp : IsPreconnected I) (hIne : I.Nonempty)
    (W : α → ℝ → ℝ) (a : ℤ → α) (R : α → ℝ) (m : ℤ)
    (c : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    {u₀ u₁ : ℕ → ℝ} (hu₀ : Summable u₀) (hu₁ : Summable u₁)
    (hφ0 : φ 0 = groundStatePhi0 (W (a m)))
    (hW : ∀ x ∈ I, DifferentiableAt ℝ (W (a m)) x)
    (hφ : ∀ n, ∀ x ∈ I, DifferentiableAt ℝ (φ n) x) (t : ℝ)
    (hb0 : ∀ n, ∀ x ∈ I, ‖c n * φ n x * Real.exp (-lam n * t)‖ ≤ u₀ n)
    (hb1 : ∀ n, ∀ x ∈ I, ‖c n * deriv (φ n) x * Real.exp (-lam n * t)‖ ≤ u₁ n)
    {x : ℝ} (hx : x ∈ I) :
    stationaryForwardStep W a R m (eigenExpansionSeries (W (a m)) c φ lam) (x, t) =
      groundStatePhi0 (W (a (m + 1))) x *
        ∑' n : ℕ, c (n + 1) * susyAnnihilationOp (W (a m)) (φ (n + 1)) x *
          Real.exp (-(lam (n + 1) - R (a m)) * t) := by
  have hmul : (fun y : ℝ ↦ Real.exp (W (a m) y) *
        eigenExpansionSeries (W (a m)) c φ lam (y, t)) =
      fun y : ℝ ↦ ∑' n : ℕ, c n * φ n y * Real.exp (-lam n * t) := funext fun y ↦ by
    rw [eigenExpansionSeries_def, groundStatePhi0_def, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  have hstep := susyAnnihilationOp_eigenExpansion_series (R₀ := R (a m)) hI hIp hIne c φ lam
    hu₀ hu₁ hφ0 hW hφ t hb0 hb1 hx
  rw [stationaryForwardStep_eq_susyAnnihilationOp, hmul, hstep]
  have hexp : Real.exp (-(W (a (m + 1)) x - R (a m) * t)) * Real.exp (-R (a m) * t) =
      groundStatePhi0 (W (a (m + 1))) x := by
    rw [← Real.exp_add, groundStatePhi0_def]; congr 1; ring
  rw [← mul_assoc, hexp]

/-- Iterated Appendix forward hierarchy (`\label{P1-gen}`, Eq. (578)) solves `\label{FPE}`
with shifted stationary drift `-2 W'(x; a_{n+k})`. -/
theorem isFokkerPlanckSolOn_appendixForwardHierarchySol {α : Type*} {K : ℕ} {U : Set ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩU : ∀ p ∈ Ω, p.1 ∈ U)
    {W : α → ℝ → ℝ} {a : ℤ → α} {R : α → ℝ} {n : ℤ} {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) P₀ Ω)
    (hW : ∀ m ∈ Set.Icc n (n + (K : ℤ)), ContDiffOn ℝ (↑(K + 3) : WithTop ℕ∞) (W (a m)) U)
    (hSI : IsShapeInvariantChain U W a R)
    (hP₀_sol : IsFokkerPlanckSolOn Ω (fun q ↦ stationaryDrift (W (a n)) q.1) 1 P₀) :
    ∀ k ≤ K,
      IsFokkerPlanckSolOn Ω (fun q ↦ stationaryDrift (W (a (n + (k : ℤ)))) q.1) 1
        (stationaryForwardHierarchySol W a R n P₀ k) := by
  have hres := isFokkerPlanckSolOn_stationaryForwardHierarchySol hΩ hΩU hP₀ hW hSI
    (hP₀_sol.congrOn hΩ (fun q _ ↦ stationaryDrift_def (W (a n)) q.1) fun _ _ ↦ rfl)
  intro k hk
  exact (hres k hk).congrOn hΩ
    (fun q _ ↦ (stationaryDrift_def (W (a (n + (k : ℤ)))) q.1).symm) fun _ _ ↦ rfl

end ShapeInvariantAppendix

/-! ### 5. Source Erratum Witness (`appendix_eq570_counterexample`) -/

section ErratumWitness

private lemma ouPrepotential_four (x : ℝ) :
    ouPrepotential 4 x = x ^ 2 - 1 / 4 * Real.log (2 / Real.pi) := by
  rw [ouPrepotential_def, show (4 : ℝ) / (2 * Real.pi) = 2 / Real.pi by ring]; ring

private lemma hasDerivAt_shiftedGaussian_fst (x t : ℝ) :
    let P₀ : ℝ × ℝ → ℝ := fun p ↦
      Real.sqrt (2 / Real.pi) * Real.exp (-2 * (p.1 - Real.exp (-4 * p.2)) ^ 2)
    HasDerivAt (fun y : ℝ ↦ P₀ (y, t)) (-4 * (x - Real.exp (-4 * t)) * P₀ (x, t)) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - Real.exp (-4 * t)) 1 x := (hasDerivAt_id' x).sub_const _
  exact (((hsub.fun_pow 2).const_mul (-2)).exp.const_mul (Real.sqrt (2 / Real.pi))).congr_deriv
    (by simp; ring)

private lemma hasDerivAt_shiftedGaussian_snd (x t : ℝ) :
    let P₀ : ℝ × ℝ → ℝ := fun p ↦
      Real.sqrt (2 / Real.pi) * Real.exp (-2 * (p.1 - Real.exp (-4 * p.2)) ^ 2)
    HasDerivAt (fun s : ℝ ↦ P₀ (x, s))
      (-16 * Real.exp (-4 * t) * (x - Real.exp (-4 * t)) * P₀ (x, t)) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s)) (-4 * Real.exp (-4 * t)) t :=
    ((hasDerivAt_id' t).const_mul (-4)).exp.congr_deriv (by simp; ring)
  have hsub : HasDerivAt (fun s : ℝ ↦ x - Real.exp (-4 * s)) (4 * Real.exp (-4 * t)) t :=
    ((hasDerivAt_const t x).sub hm).congr_deriv (by ring)
  exact (((hsub.fun_pow 2).const_mul (-2)).exp.const_mul (Real.sqrt (2 / Real.pi))).congr_deriv
    (by simp; ring)

private lemma shiftedGaussian_isFokkerPlanckSolOn :
    let W₀ : ℝ → ℝ := ouPrepotential 4
    let P₀ : ℝ × ℝ → ℝ := fun p ↦
      Real.sqrt (2 / Real.pi) * Real.exp (-2 * (p.1 - Real.exp (-4 * p.2)) ^ 2)
    IsFokkerPlanckSolOn Set.univ (fun q ↦ stationaryDrift W₀ q.1) 1 P₀ := by
  intro W₀ P₀; set m : ℝ → ℝ := fun t ↦ Real.exp (-4 * t)
  have hP_snd : ∀ p : ℝ × ℝ, partialSnd P₀ p = -16 * m p.2 * (p.1 - m p.2) * P₀ p := fun p ↦ by
    rw [partialSnd_def, (hasDerivAt_shiftedGaussian_snd p.1 p.2).deriv]
  have hP_fst : ∀ p : ℝ × ℝ, partialFst P₀ p = -4 * (p.1 - m p.2) * P₀ p := fun p ↦ by
    rw [partialFst_def, (hasDerivAt_shiftedGaussian_fst p.1 p.2).deriv]
  have hP_fst2 : ∀ p : ℝ × ℝ,
      partialFst (partialFst P₀) p = (-4 + 16 * (p.1 - m p.2) ^ 2) * P₀ p := fun p ↦ by
    rw [show partialFst P₀ = fun q ↦ -4 * (q.1 - m q.2) * P₀ q from funext hP_fst, partialFst_def]
    have h1 : HasDerivAt (fun x : ℝ ↦ -4 * (x - m p.2)) (-4) p.1 := by
      simpa using ((hasDerivAt_id' p.1).sub_const (m p.2)).const_mul (-4)
    exact ((h1.mul (hasDerivAt_shiftedGaussian_fst p.1 p.2)).congr_deriv (by ring)).deriv
  rw [isFokkerPlanckSolOn_iff]
  refine ⟨fun p _ ↦ (hasDerivAt_shiftedGaussian_snd p.1 p.2).differentiableAt,
    fun p _ ↦ ?_, fun p _ ↦ (hasDerivAt_shiftedGaussian_fst p.1 p.2).differentiableAt,
    fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · rw [show (fun x : ℝ ↦ stationaryDrift W₀ x * P₀ (x, p.2)) = fun x ↦ (-4 * x) * P₀ (x, p.2)
      from funext fun x ↦ by rw [stationaryDrift_ouPrepotential]]
    exact (((hasDerivAt_id' p.1).const_mul (-4)).differentiableAt).mul
      (hasDerivAt_shiftedGaussian_fst p.1 p.2).differentiableAt
  · rw [show (fun x ↦ partialFst P₀ (x, p.2)) = fun x ↦ -4 * (x - m p.2) * P₀ (x, p.2) from
      funext fun x ↦ hP_fst (x, p.2)]
    exact ((((hasDerivAt_id' p.1).sub_const (m p.2)).const_mul (-4)).differentiableAt).mul
      (hasDerivAt_shiftedGaussian_fst p.1 p.2).differentiableAt
  · have hdrift_x : partialFst (fun q : ℝ × ℝ ↦ stationaryDrift W₀ q.1 * P₀ q) p =
        -4 * P₀ p + (-4 * p.1) * (-4 * (p.1 - m p.2) * P₀ p) := by
      rw [show (fun q : ℝ × ℝ ↦ stationaryDrift W₀ q.1 * P₀ q) = fun q ↦ (-4 * q.1) * P₀ q from
          funext fun q ↦ by rw [stationaryDrift_ouPrepotential],
        partialFst_mul (((hasDerivAt_id' p.1).const_mul (-4)).differentiableAt)
          (hasDerivAt_shiftedGaussian_fst p.1 p.2).differentiableAt, hP_fst, partialFst_def,
        (by simpa using (hasDerivAt_id' p.1).const_mul (-4) :
          HasDerivAt (fun x : ℝ ↦ -4 * x) (-4) p.1).deriv]
    rw [hP_snd, fokkerPlanckOp_def, hdrift_x, hP_fst2]; ring

/-- **Formal Erratum Witness for Appendix Eq. (570)**: on stationary OU with `γ = 4`
(`W₀ = W₁ = ouPrepotential 4`, `∫ φ₀^2 = 1`, `R₀ = 4`, and positive shifted-Gaussian FPE
solution `P₀`), Eq. (570) evaluated with `\bar{\phi}_0 = A_0 \phi_1` (`\label{link1}`, line 543)
equals `2` times Eq. (571) everywhere and differs strictly from Eq. (571) at `(0, 0)`. -/
theorem appendix_eq570_counterexample :
    let W₀ : ℝ → ℝ := ouPrepotential 4
    let W₁ : ℝ → ℝ := ouPrepotential 4
    let R₀ : ℝ := 4
    let φ₀ : ℝ → ℝ := groundStatePhi0 W₀
    let φ₁ : ℝ → ℝ := ouEigenfunction 4 1
    let φbar₀ : ℝ → ℝ := susyAnnihilationOp W₀ φ₁
    let P₀ : ℝ × ℝ → ℝ := fun p ↦
      Real.sqrt (2 / Real.pi) * Real.exp (-2 * (p.1 - Real.exp (-4 * p.2)) ^ 2)
    let eq570 : ℝ × ℝ → ℝ := fun p ↦
      φbar₀ p.1 * Real.exp (R₀ * p.2) *
        susyAnnihilationOp W₀ (fun y ↦ (φ₀ y)⁻¹ * P₀ (y, p.2)) p.1
    let eq571 : ℝ × ℝ → ℝ := fun p ↦
      Real.exp (-(W₁ p.1 - R₀ * p.2)) *
        susyAnnihilationOp W₀ (fun y ↦ Real.exp (W₀ y) * P₀ (y, p.2)) p.1
    (∀ x : ℝ, W₀ x = x ^ 2 - 1 / 4 * Real.log (2 / Real.pi)) ∧
      (∫ x : ℝ, φ₀ x ^ 2 = 1) ∧ (∀ p : ℝ × ℝ, 0 < P₀ p) ∧
      IsFokkerPlanckSolOn Set.univ (fun q ↦ stationaryDrift W₀ q.1) 1 P₀ ∧
      (∀ x : ℝ, φbar₀ x = 2 * groundStatePhi0 W₁ x) ∧
      (∀ p : ℝ × ℝ, eq570 p = 2 * eq571 p) ∧ eq570 (0, 0) ≠ eq571 (0, 0) := by
  intro W₀ W₁ R₀ φ₀ φ₁ φbar₀ P₀ eq570 eq571
  have hpos : ∀ p : ℝ × ℝ, 0 < P₀ p := fun p ↦
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  have hφbar : ∀ x : ℝ, φbar₀ x = 2 * groundStatePhi0 W₁ x := fun x ↦ by
    have h1 := susyAnnihilationOp_ouEigenfunction_succ (by norm_num : (0 : ℝ) < 4) 0 x
    rw [zero_add, Nat.cast_zero, zero_add, one_mul,
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ouEigenfunction_zero (by norm_num : (0 : ℝ) < 4) x] at h1
    exact h1
  have h570_eq : ∀ p : ℝ × ℝ, eq570 p = 2 * eq571 p := fun p ↦ by
    have hinv : (fun y : ℝ ↦ (φ₀ y)⁻¹ * P₀ (y, p.2)) = fun y : ℝ ↦ Real.exp (W₀ y) * P₀ (y, p.2) :=
      funext fun y ↦ by rw [show φ₀ y = groundStatePhi0 W₀ y from rfl, groundStatePhi0_inv]
    have hexp : groundStatePhi0 W₁ p.1 * Real.exp (R₀ * p.2) =
        Real.exp (-(W₁ p.1 - R₀ * p.2)) := by
      rw [groundStatePhi0_def, ← Real.exp_add]; congr 1; ring
    dsimp only [eq570, eq571]; rw [hφbar p.1, hinv, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ), hexp]
  have hA0_00 : susyAnnihilationOp W₀ (fun y ↦ Real.exp (W₀ y) * P₀ (y, 0)) 0 =
      4 * (Real.exp (W₀ 0) * P₀ (0, 0)) := by
    have hW0_d := ((contDiff_ouPrepotential 4).differentiable (by simp) 0).hasDerivAt
    have hprod := (hW0_d.exp).fun_mul (hasDerivAt_shiftedGaussian_fst 0 0)
    rw [susyAnnihilationOp_def, hprod.deriv, deriv_ouPrepotential 4 0]
    dsimp only [W₀, P₀]; norm_num; ring
  have h571_ne : eq571 (0, 0) ≠ 0 := by
    dsimp only [eq571]; rw [hA0_00]
    exact mul_ne_zero (Real.exp_ne_zero _)
      (mul_ne_zero (by norm_num) (mul_ne_zero (Real.exp_ne_zero _) (hpos (0, 0)).ne'))
  exact ⟨ouPrepotential_four, integral_sq_groundStatePhi0_ouPrepotential (by norm_num), hpos,
    shiftedGaussian_isFokkerPlanckSolOn, hφbar, h570_eq,
    fun h ↦ h571_ne (by rw [h570_eq (0, 0)] at h; linarith)⟩

end ErratumWitness

end Papers.arxiv_2109_03854
