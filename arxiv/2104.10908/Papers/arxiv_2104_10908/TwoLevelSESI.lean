module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Silva, Eitan Ben Av, and Efi Efrati,
   "Explicit, time-reversible and symplectic integrator for Hamiltonians in isotropic uniformly
   curved geometries", arXiv:2104.10908v1 (2021-04-22), https://arxiv.org/abs/2104.10908.
   Original paper copyright (c) 2021 Ana Silva, Eitan Ben Av, and Efi Efrati, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.HierarchicalHamiltonian
public import PaperLib.NumericalAnalysis.TimeIntegration.HierarchicalSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Level Symplectic Explicit Spherical Integrator (SESI-2 and SESI-4)

Formalizes Section II and Supplementary Material Section I of Ana Silva, Eitan Ben Av, and
Efi Efrati, *Explicit, time-reversible and symplectic integrator for Hamiltonians in isotropic
uniformly curved geometries* (`arXiv:2104.10908v1`), in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_10908.Phase4`, `Papers.arxiv_2104_10908.poissonBracket`,
  `Papers.arxiv_2104_10908.lieDerivOp`, `Papers.arxiv_2104_10908.hasDerivAt_comp_lieDerivOp`,
  `Papers.arxiv_2104_10908.phase4ToLp`, `Papers.arxiv_2104_10908.lpToPhase4`,
  `Papers.arxiv_2104_10908.phase4ToLpCLE`, `Papers.arxiv_2104_10908.poissonBracket_eq_tauCeti`,
  `Papers.arxiv_2104_10908.canonicalJ`: canonical four-dimensional phase space
  $(\theta, \varphi, p_\theta, p_\varphi)$, Poisson bracket, Hamiltonian Lie derivative
  $\hat{D}_H f = \{f, H\}$ along solutions of Hamilton's equations, canonical coordinate
  isomorphism with `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` identifying
  `poissonBracket` with `TauCeti.stdSymplecticForm.poissonBracket`, and canonical symplectic
  structure matrix $J = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$.
* `Papers.arxiv_2104_10908.splitHamiltonian2`, `Papers.arxiv_2104_10908.twoLevelKinetic`,
  `Papers.arxiv_2104_10908.twoLevelPotential`,
  `Papers.arxiv_2104_10908.splitHamiltonian2_eq_hierarchicalHamiltonian`,
  `Papers.arxiv_2104_10908.isHierarchicalKinetic_twoLevelKinetic`,
  `Papers.arxiv_2104_10908.hierarchicalKineticGp_twoLevelKinetic`,
  `Papers.arxiv_2104_10908.hierarchicalKineticGq_twoLevelKinetic`,
  `Papers.arxiv_2104_10908.hierarchicalPotentialGV_twoLevelPotential`,
  `Papers.arxiv_2104_10908.flowH1`, `Papers.arxiv_2104_10908.flowH2`,
  `Papers.arxiv_2104_10908.flowH3`: three-term hierarchical Hamiltonian splitting
  $H = H_1(p_\theta) + H_2(\theta, p_\varphi) + H_3(\theta, \varphi)$, bridge to
  `HierarchicalSplitting.hierarchicalHamiltonian`, palindromic quadratic Baker–Campbell–Hausdorff
  commutator cancellation, and exact elementary Euler sub-flows.
* `Papers.arxiv_2104_10908.sesi2Step`,
  `Papers.arxiv_2104_10908.sesi2Step_eq_fiveStageComposition`,
  `Papers.arxiv_2104_10908.sesi2Step_eq_hierarchicalSplittingStep`,
  `Papers.arxiv_2104_10908.sesi2Step_iff_generalizedStormerVerlet`,
  `Papers.arxiv_2104_10908.sesi2Step_neg_comp`,
  `Papers.arxiv_2104_10908.sesi2Step_momentum_reversibility`,
  `Papers.arxiv_2104_10908.isSymplecticFDerivAt_sesi2Step`,
  `Papers.arxiv_2104_10908.isSymplecticFDerivAt_sesi2Step_phase4`,
  `Papers.arxiv_2104_10908.hasSmoothLocalOrderFor_two_sesi2Step`: explicit six-instruction
  second-order integrator (`SESI-2`), exact five-stage sub-flow factorization, unconditional
  equivalence with generalized Störmer–Verlet, time-symmetry, momentum-flip reversibility,
  genuine $C^2$ Fréchet symplecticity on both Hilbert block phase space and `Phase4`, and
  analytic local truncation order $2$ under $C^\infty$ regularity.
* `Papers.arxiv_2104_10908.sesi4Step`, `Papers.arxiv_2104_10908.sesi4Step_neg_comp`,
  `Papers.arxiv_2104_10908.sesi4Step_momentum_reversibility`,
  `Papers.arxiv_2104_10908.isSymplecticFDerivAt_sesi4Step`,
  `Papers.arxiv_2104_10908.isSymplecticFDerivAt_sesi4Step_phase4`,
  `Papers.arxiv_2104_10908.hasSmoothLocalOrderFor_four_sesi4Step`,
  `Papers.arxiv_2104_10908.twoStep_empirical_convergence_bound`,
  `Papers.arxiv_2104_10908.sesi_curved_twoLevel_witness`: fourth-order Yoshida triple
  composition (`SESI-4`), genuine $C^2$ Fréchet symplecticity, analytic local truncation
  order $4$, empirical two-step convergence bound, and non-degenerate curved witness.

## Source correspondence

* `SBAE21_mai+SM.tex`, Section II (`Constructing an explicit
  symplectic and time-reversible method`):
  - Eqs. (1)–(4): `Phase4`, `poissonBracket`, `lieDerivOp`, `hasDerivAt_comp_lieDerivOp`,
    `phase4ToLp`, `lpToPhase4`, `phase4ToLpCLE`, `poissonBracket_eq_tauCeti`, `splitHamiltonian2`.
  - Eqs. (5)–(7): `twoLevel_bch2_cancellation`, `sesi2Step_eq_fiveStageComposition`.
  - Eq. (8): `flowH1`, `flowH2`, `flowH3`, `hasDerivAt_flowH1`, `hasDerivAt_flowH2`,
    `hasDerivAt_flowH3`.
  - Eq.: `sesi2Step`.
  - Eq.: `canonicalJ`, `sesi2Step_iff_generalizedStormerVerlet`,
    `sesi2Step_neg_comp`, `sesi2Step_momentum_reversibility`, `isSymplecticFDerivAt_sesi2Step`,
    `isSymplecticFDerivAt_sesi2Step_phase4`, `hasSmoothLocalOrderFor_two_sesi2Step`.
  - Yoshida $4$th-order weights $\tilde{\tau}_1, \tilde{\tau}_2, \tilde{\tau}_3$: `sesi4Step`,
    `sesi4Step_neg_comp`, `sesi4Step_momentum_reversibility`, `isSymplecticFDerivAt_sesi4Step`,
    `isSymplecticFDerivAt_sesi4Step_phase4`, `hasSmoothLocalOrderFor_four_sesi4Step`,
    `sesi_curved_twoLevel_witness`.
* `SBAE21_mai+SM.tex`, Supplementary Material Section I
  (`Order of the integrator`): `twoStep_empirical_convergence_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2104_10908

open scoped ContDiff InnerProductSpace

/-! ### 1. Canonical Four-Dimensional Phase Space, Poisson Bracket, and Structure Matrix -/

/-- Four-dimensional canonical phase space $\mathbf{z} = ((\theta, \varphi), (p_\theta, p_\varphi))$
with coordinates $\mathbf{q} = (\theta, \varphi)$ and conjugate momenta
$\mathbf{p} = (p_\theta, p_\varphi)$. -/
abbrev Phase4 : Type := (ℝ × ℝ) × (ℝ × ℝ)

/-- Canonical Poisson bracket $\{f, g\}(\mathbf{z}) = \sum_{l=1}^2 \left(
\frac{\partial f}{\partial q_l}\frac{\partial g}{\partial p_l} -
\frac{\partial f}{\partial p_l}\frac{\partial g}{\partial q_l}\right)$ on `Phase4`. -/
noncomputable def poissonBracket (f g : Phase4 → ℝ) (z : Phase4) : ℝ :=
  deriv (fun θ' ↦ f ((θ', z.1.2), z.2)) z.1.1 *
      deriv (fun p ↦ g (z.1, (p, z.2.2))) z.2.1 -
    deriv (fun p ↦ f (z.1, (p, z.2.2))) z.2.1 *
      deriv (fun θ' ↦ g ((θ', z.1.2), z.2)) z.1.1 +
    (deriv (fun φ' ↦ f ((z.1.1, φ'), z.2)) z.1.2 *
        deriv (fun p ↦ g (z.1, (z.2.1, p))) z.2.2 -
      deriv (fun p ↦ f (z.1, (z.2.1, p))) z.2.2 *
        deriv (fun φ' ↦ g ((z.1.1, φ'), z.2)) z.1.2)

theorem poissonBracket_def (f g : Phase4 → ℝ) (z : Phase4) :
    poissonBracket f g z =
      deriv (fun θ' ↦ f ((θ', z.1.2), z.2)) z.1.1 *
          deriv (fun p ↦ g (z.1, (p, z.2.2))) z.2.1 -
        deriv (fun p ↦ f (z.1, (p, z.2.2))) z.2.1 *
          deriv (fun θ' ↦ g ((θ', z.1.2), z.2)) z.1.1 +
        (deriv (fun φ' ↦ f ((z.1.1, φ'), z.2)) z.1.2 *
            deriv (fun p ↦ g (z.1, (z.2.1, p))) z.2.2 -
          deriv (fun p ↦ f (z.1, (z.2.1, p))) z.2.2 *
            deriv (fun φ' ↦ g ((z.1.1, φ'), z.2)) z.1.2) := rfl

/-- Skew-symmetry $\{f, g\} = -\{g, f\}$ of `poissonBracket`. -/
theorem poissonBracket_antisymm (f g : Phase4 → ℝ) (z : Phase4) :
    poissonBracket f g z = -poissonBracket g f z := by
  simp only [poissonBracket_def]; ring

/-- Self-vanishing $\{f, f\} = 0$ of `poissonBracket`. -/
@[simp, grind =] theorem poissonBracket_self (f : Phase4 → ℝ) (z : Phase4) :
    poissonBracket f f z = 0 := by
  simp only [poissonBracket_def]; ring

/-- Hamiltonian Lie derivative operator $\hat{D}_H f = \{f, H\}$. -/
noncomputable def lieDerivOp (H f : Phase4 → ℝ) (z : Phase4) : ℝ :=
  poissonBracket f H z

theorem lieDerivOp_def (H f : Phase4 → ℝ) (z : Phase4) :
    lieDerivOp H f z = poissonBracket f H z := rfl

/-- Additivity $\hat{D}_{H_1 + H_2} f = \hat{D}_{H_1} f + \hat{D}_{H_2} f$ for partially
differentiable Hamiltonians. -/
theorem lieDerivOp_add {H₁ H₂ : Phase4 → ℝ} (f : Phase4 → ℝ) {z : Phase4}
    (h1_pθ : DifferentiableAt ℝ (fun p ↦ H₁ (z.1, (p, z.2.2))) z.2.1)
    (h2_pθ : DifferentiableAt ℝ (fun p ↦ H₂ (z.1, (p, z.2.2))) z.2.1)
    (h1_θ : DifferentiableAt ℝ (fun θ' ↦ H₁ ((θ', z.1.2), z.2)) z.1.1)
    (h2_θ : DifferentiableAt ℝ (fun θ' ↦ H₂ ((θ', z.1.2), z.2)) z.1.1)
    (h1_pφ : DifferentiableAt ℝ (fun p ↦ H₁ (z.1, (z.2.1, p))) z.2.2)
    (h2_pφ : DifferentiableAt ℝ (fun p ↦ H₂ (z.1, (z.2.1, p))) z.2.2)
    (h1_φ : DifferentiableAt ℝ (fun φ' ↦ H₁ ((z.1.1, φ'), z.2)) z.1.2)
    (h2_φ : DifferentiableAt ℝ (fun φ' ↦ H₂ ((z.1.1, φ'), z.2)) z.1.2) :
    lieDerivOp (H₁ + H₂) f z = lieDerivOp H₁ f z + lieDerivOp H₂ f z := by
  rw [lieDerivOp_def, lieDerivOp_def, lieDerivOp_def, poissonBracket_def,
    poissonBracket_def, poissonBracket_def]
  simp only [Pi.add_apply]
  have hpθ : deriv ((fun p ↦ H₁ (z.1, p, z.2.2)) + (fun p ↦ H₂ (z.1, p, z.2.2))) z.2.1 =
      deriv (fun p ↦ H₁ (z.1, p, z.2.2)) z.2.1 + deriv (fun p ↦ H₂ (z.1, p, z.2.2)) z.2.1 :=
    deriv_add h1_pθ h2_pθ
  have hθ : deriv ((fun θ' ↦ H₁ ((θ', z.1.2), z.2)) + (fun θ' ↦ H₂ ((θ', z.1.2), z.2))) z.1.1 =
      deriv (fun θ' ↦ H₁ ((θ', z.1.2), z.2)) z.1.1 + deriv (fun θ' ↦ H₂ ((θ', z.1.2), z.2)) z.1.1 :=
    deriv_add h1_θ h2_θ
  have hpφ : deriv ((fun p ↦ H₁ (z.1, z.2.1, p)) + (fun p ↦ H₂ (z.1, z.2.1, p))) z.2.2 =
      deriv (fun p ↦ H₁ (z.1, z.2.1, p)) z.2.2 + deriv (fun p ↦ H₂ (z.1, z.2.1, p)) z.2.2 :=
    deriv_add h1_pφ h2_pφ
  have hφ : deriv ((fun φ' ↦ H₁ ((z.1.1, φ'), z.2)) + (fun φ' ↦ H₂ ((z.1.1, φ'), z.2))) z.1.2 =
      deriv (fun φ' ↦ H₁ ((z.1.1, φ'), z.2)) z.1.2 + deriv (fun φ' ↦ H₂ ((z.1.1, φ'), z.2)) z.1.2 :=
    deriv_add h1_φ h2_φ
  rw [Pi.add_def] at hpθ hθ hpφ hφ
  rw [hpθ, hθ, hpφ, hφ]
  ring

/-- Chain-rule identity along any solution $\mathbf{z}(t)$ of Hamilton's equations
$\dot{\theta} = \partial_{p_\theta} H$, $\dot{\varphi} = \partial_{p_\varphi} H$,
$\dot{p}_\theta = -\partial_\theta H$, $\dot{p}_\varphi = -\partial_\varphi H$:
$\frac{d}{dt} f(\mathbf{z}(t)) = \{f, H\}(\mathbf{z}(t)) = \hat{D}_H f(\mathbf{z}(t))$. -/
theorem hasDerivAt_comp_lieDerivOp {H f : Phase4 → ℝ} {z : ℝ → Phase4} {t : ℝ}
    (hf : DifferentiableAt ℝ f (z t))
    (hz : HasDerivAt z
      ((deriv (fun p ↦ H ((z t).1, (p, (z t).2.2))) (z t).2.1,
        deriv (fun p ↦ H ((z t).1, ((z t).2.1, p))) (z t).2.2),
       (-deriv (fun θ' ↦ H ((θ', (z t).1.2), (z t).2)) (z t).1.1,
        -deriv (fun φ' ↦ H (((z t).1.1, φ'), (z t).2)) (z t).1.2)) t) :
    HasDerivAt (fun s ↦ f (z s)) (lieDerivOp H f (z t)) t := by
  set w := z t
  set v : Phase4 :=
    ((deriv (fun p ↦ H (w.1, (p, w.2.2))) w.2.1,
      deriv (fun p ↦ H (w.1, (w.2.1, p))) w.2.2),
     (-deriv (fun θ' ↦ H ((θ', w.1.2), w.2)) w.1.1,
      -deriv (fun φ' ↦ H ((w.1.1, φ'), w.2)) w.1.2))
  have hcomp : HasDerivAt (fun s ↦ f (z s)) (fderiv ℝ f w v) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hz
  have hd_θ : deriv (fun θ' ↦ f ((θ', w.1.2), w.2)) w.1.1 =
      fderiv ℝ f w ((1, 0), (0, 0)) := by
    have hline : HasDerivAt (fun θ' : ℝ ↦ ((θ', w.1.2), w.2)) ((1, 0), (0, 0)) w.1.1 :=
      ((hasDerivAt_id w.1.1).prodMk (hasDerivAt_const w.1.1 w.1.2)).prodMk
        (hasDerivAt_const w.1.1 w.2)
    exact (hf.hasFDerivAt.comp_hasDerivAt w.1.1 hline).deriv
  have hd_φ : deriv (fun φ' ↦ f ((w.1.1, φ'), w.2)) w.1.2 =
      fderiv ℝ f w ((0, 1), (0, 0)) := by
    have hline : HasDerivAt (fun φ' : ℝ ↦ ((w.1.1, φ'), w.2)) ((0, 1), (0, 0)) w.1.2 :=
      ((hasDerivAt_const w.1.2 w.1.1).prodMk (hasDerivAt_id w.1.2)).prodMk
        (hasDerivAt_const w.1.2 w.2)
    exact (hf.hasFDerivAt.comp_hasDerivAt w.1.2 hline).deriv
  have hd_pθ : deriv (fun p ↦ f (w.1, (p, w.2.2))) w.2.1 =
      fderiv ℝ f w ((0, 0), (1, 0)) := by
    have hline : HasDerivAt (fun p : ℝ ↦ (w.1, (p, w.2.2))) ((0, 0), (1, 0)) w.2.1 :=
      (hasDerivAt_const w.2.1 w.1).prodMk
        ((hasDerivAt_id w.2.1).prodMk (hasDerivAt_const w.2.1 w.2.2))
    exact (hf.hasFDerivAt.comp_hasDerivAt w.2.1 hline).deriv
  have hd_pφ : deriv (fun p ↦ f (w.1, (w.2.1, p))) w.2.2 =
      fderiv ℝ f w ((0, 0), (0, 1)) := by
    have hline : HasDerivAt (fun p : ℝ ↦ (w.1, (w.2.1, p))) ((0, 0), (0, 1)) w.2.2 :=
      (hasDerivAt_const w.2.2 w.1).prodMk
        ((hasDerivAt_const w.2.2 w.2.1).prodMk (hasDerivAt_id w.2.2))
    exact (hf.hasFDerivAt.comp_hasDerivAt w.2.2 hline).deriv
  have hv_decomp : v =
      v.1.1 • (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) +
      v.1.2 • (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))) +
      v.2.1 • (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))) +
      v.2.2 • (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  have hval : fderiv ℝ f w v = lieDerivOp H f w := by
    rw [hv_decomp, map_add, map_add, map_add,
      map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← hd_θ, ← hd_φ, ← hd_pθ, ← hd_pφ, lieDerivOp_def, poissonBracket_def]
    dsimp only [v]
    ring
  rwa [hval] at hcomp

/-- Canonical coordinate isomorphism from `Phase4` to
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def phase4ToLp (z : Phase4) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![z.1.1, z.1.2], WithLp.toLp 2 ![z.2.1, z.2.2])

theorem phase4ToLp_def (z : Phase4) :
    phase4ToLp z = (WithLp.toLp 2 ![z.1.1, z.1.2], WithLp.toLp 2 ![z.2.1, z.2.2]) := rfl

/-- Canonical coordinate isomorphism from
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` to `Phase4`. -/
def lpToPhase4 (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Phase4 :=
  ((w.1.ofLp 0, w.1.ofLp 1), (w.2.ofLp 0, w.2.ofLp 1))

theorem lpToPhase4_def (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    lpToPhase4 w = ((w.1.ofLp 0, w.1.ofLp 1), (w.2.ofLp 0, w.2.ofLp 1)) := rfl

@[simp, grind =] theorem phase4ToLp_lpToPhase4
    (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    phase4ToLp (lpToPhase4 w) = w := by
  ext i <;> fin_cases i <;> rfl

@[simp, grind =] theorem lpToPhase4_phase4ToLp (z : Phase4) :
    lpToPhase4 (phase4ToLp z) = z := by
  ext <;> rfl

/-- Continuous linear equivalence between `Phase4` and
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def phase4ToLpCLE :
    Phase4 ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) where
  toFun := phase4ToLp
  invFun := lpToPhase4
  left_inv := lpToPhase4_phase4ToLp
  right_inv := phase4ToLp_lpToPhase4
  map_add' x y := by ext i <;> fin_cases i <;> rfl
  map_smul' c x := by ext i <;> fin_cases i <;> rfl
  continuous_toFun := by
    have h1 : Continuous fun z : Phase4 ↦ WithLp.toLp 2 ![z.1.1, z.1.2] :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    have h2 : Continuous fun z : Phase4 ↦ WithLp.toLp 2 ![z.2.1, z.2.2] :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    exact h1.prodMk h2
  continuous_invFun := by
    have hp : ∀ k : Fin 2, Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp k :=
      fun k ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) k).continuous
    exact (((hp 0).comp continuous_fst).prodMk ((hp 1).comp continuous_fst)).prodMk
      (((hp 0).comp continuous_snd).prodMk ((hp 1).comp continuous_snd))

private lemma deriv_line_eq_fderiv
    {h : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ}
    {w e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hh : DifferentiableAt ℝ h w) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ h (w + (t - t₀) • e)) t₀ = fderiv ℝ h w e := by
  have hline : HasDerivAt (fun t : ℝ ↦ w + (t - t₀) • e) e t₀ := by
    simpa using (((hasDerivAt_id t₀).sub_const t₀).smul_const e).const_add w
  have hh' : HasFDerivAt h (fderiv ℝ h w) (w + (t₀ - t₀) • e) := by simpa using hh.hasFDerivAt
  exact (hh'.comp_hasDerivAt t₀ hline).deriv

private lemma ofLp_eq_inner_single (u : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    u.ofLp k = ⟪u, WithLp.toLp 2 (Pi.single k 1)⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases k <;> simp

private lemma stdHamVec_fst_ofLp
    (h : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ)
    (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (HierarchicalSplitting.stdHamVec h w).1.ofLp k =
      fderiv ℝ h w (0, WithLp.toLp 2 (Pi.single k 1)) := by
  rw [HierarchicalSplitting.stdHamVec_fst, ofLp_eq_inner_single,
    InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

private lemma stdHamVec_snd_ofLp
    (h : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ)
    (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (HierarchicalSplitting.stdHamVec h w).2.ofLp k =
      -fderiv ℝ h w (WithLp.toLp 2 (Pi.single k 1), 0) := by
  rw [HierarchicalSplitting.stdHamVec_snd, PiLp.neg_apply, ofLp_eq_inner_single,
    InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]

private lemma deriv_comp_phase4ToLp_coords
    {h : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ}
    {w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hh : DifferentiableAt ℝ h w) :
    deriv (fun θ' ↦ h (phase4ToLp ((θ', (lpToPhase4 w).1.2), (lpToPhase4 w).2)))
      (lpToPhase4 w).1.1 = -(HierarchicalSplitting.stdHamVec h w).2.ofLp 0 ∧
    deriv (fun φ' ↦ h (phase4ToLp (((lpToPhase4 w).1.1, φ'), (lpToPhase4 w).2)))
      (lpToPhase4 w).1.2 = -(HierarchicalSplitting.stdHamVec h w).2.ofLp 1 ∧
    deriv (fun p ↦ h (phase4ToLp ((lpToPhase4 w).1, (p, (lpToPhase4 w).2.2))))
      (lpToPhase4 w).2.1 = (HierarchicalSplitting.stdHamVec h w).1.ofLp 0 ∧
    deriv (fun p ↦ h (phase4ToLp ((lpToPhase4 w).1, ((lpToPhase4 w).2.1, p))))
      (lpToPhase4 w).2.2 = (HierarchicalSplitting.stdHamVec h w).1.ofLp 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : (fun θ' : ℝ ↦ h (phase4ToLp ((θ', (lpToPhase4 w).1.2), (lpToPhase4 w).2))) =
        fun θ' : ℝ ↦ h (w + (θ' - (lpToPhase4 w).1.1) • (WithLp.toLp 2 (Pi.single 0 1), 0)) :=
      funext fun θ' ↦ congrArg h (by ext i <;> fin_cases i <;> simp [phase4ToLp, lpToPhase4])
    rw [hc, deriv_line_eq_fderiv hh, stdHamVec_snd_ofLp]; ring
  · have hc : (fun φ' : ℝ ↦ h (phase4ToLp (((lpToPhase4 w).1.1, φ'), (lpToPhase4 w).2))) =
        fun φ' : ℝ ↦ h (w + (φ' - (lpToPhase4 w).1.2) • (WithLp.toLp 2 (Pi.single 1 1), 0)) :=
      funext fun φ' ↦ congrArg h (by ext i <;> fin_cases i <;> simp [phase4ToLp, lpToPhase4])
    rw [hc, deriv_line_eq_fderiv hh, stdHamVec_snd_ofLp]; ring
  · have hc : (fun p : ℝ ↦ h (phase4ToLp ((lpToPhase4 w).1, (p, (lpToPhase4 w).2.2)))) =
        fun p : ℝ ↦ h (w + (p - (lpToPhase4 w).2.1) • (0, WithLp.toLp 2 (Pi.single 0 1))) :=
      funext fun p ↦ congrArg h (by ext i <;> fin_cases i <;> simp [phase4ToLp, lpToPhase4])
    rw [hc, deriv_line_eq_fderiv hh, stdHamVec_fst_ofLp]
  · have hc : (fun p : ℝ ↦ h (phase4ToLp ((lpToPhase4 w).1, ((lpToPhase4 w).2.1, p)))) =
        fun p : ℝ ↦ h (w + (p - (lpToPhase4 w).2.2) • (0, WithLp.toLp 2 (Pi.single 1 1))) :=
      funext fun p ↦ congrArg h (by ext i <;> fin_cases i <;> simp [phase4ToLp, lpToPhase4])
    rw [hc, deriv_line_eq_fderiv hh, stdHamVec_fst_ofLp]

/-- Exact agreement between the coordinate Poisson bracket `poissonBracket` on `Phase4` and
`TauCeti.stdSymplecticForm.poissonBracket` on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem poissonBracket_eq_tauCeti
    {f g : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ}
    {w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    poissonBracket (fun z ↦ f (phase4ToLp z)) (fun z ↦ g (phase4ToLp z)) (lpToPhase4 w) =
      TauCeti.stdSymplecticForm.poissonBracket f g w := by
  obtain ⟨hf_q0, hf_q1, hf_p0, hf_p1⟩ := deriv_comp_phase4ToLp_coords hf
  obtain ⟨hg_q0, hg_q1, hg_p0, hg_p1⟩ := deriv_comp_phase4ToLp_coords hg
  rw [TauCeti.SymplecticForm.poissonBracket_def,
    ← HierarchicalSplitting.stdHamVec_eq_hamiltonianVectorField,
    ← HierarchicalSplitting.stdHamVec_eq_hamiltonianVectorField,
    TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, poissonBracket_def,
    hf_q0, hf_q1, hf_p0, hf_p1, hg_q0, hg_q1, hg_p0, hg_p1]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Canonical $4 \times 4$ symplectic structure matrix
$J = \begin{pmatrix} \mathbf{0} & \mathbf{1} \\ -\mathbf{1} & \mathbf{0} \end{pmatrix}$. -/
def canonicalJ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem canonicalJ_def :
    canonicalJ = Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) 0 := rfl

/-- Skew-transpose identity $J^\top = -J$ for `canonicalJ`. -/
theorem canonicalJ_transpose : canonicalJ.transpose = -canonicalJ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [canonicalJ_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, eq_comm]

/-- Almost-complex square identity $J^2 = -I_4$ for `canonicalJ`. -/
theorem canonicalJ_sq : canonicalJ * canonicalJ = -1 := by
  rw [canonicalJ_def, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
      Sum.inl.injEq, Sum.inr.injEq]

/-- Action of $J$ on a phase-space gradient vector $(\nabla_q H, \nabla_p H)$ yields Hamilton's
vector field $(\nabla_p H, -\nabla_q H)$. -/
theorem canonicalJ_mulVec_grad (gq gp : Fin 2 → ℝ) :
    canonicalJ.mulVec (Sum.elim gq gp) = Sum.elim gp (-gq) := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [canonicalJ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### 2. Hierarchical Three-Term Split Hamiltonian and Exact Elementary Euler Sub-Flows -/

/-- Hierarchical three-term Hamiltonian
$H(\mathbf{z}) = H_1(p_\theta) + H_2(\theta, p_\varphi) + H_3(\theta, \varphi)$ on `Phase4`. -/
def splitHamiltonian2 (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (z : Phase4) : ℝ :=
  H1 z.2.1 + H2 (z.1.1, z.2.2) + H3 (z.1.1, z.1.2)

theorem splitHamiltonian2_def (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (z : Phase4) :
    splitHamiltonian2 H1 H2 H3 z = H1 z.2.1 + H2 (z.1.1, z.2.2) + H3 (z.1.1, z.1.2) := rfl

/-- Two-level kinetic family $K_0(q, p) = H_1(p_0)$, $K_1(q, p) = H_2(q_0, p_1)$ on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
def twoLevelKinetic (H1 : ℝ → ℝ) (H2 : ℝ × ℝ → ℝ) :
    Fin 2 → (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ
  | ⟨0, _⟩ => fun z ↦ H1 (z.2.ofLp 0)
  | ⟨1, _⟩ => fun z ↦ H2 (z.1.ofLp 0, z.2.ofLp 1)

@[simp, grind =] theorem twoLevelKinetic_zero_apply (H1 : ℝ → ℝ) (H2 : ℝ × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    twoLevelKinetic H1 H2 0 z = H1 (z.2.ofLp 0) := rfl

@[simp, grind =] theorem twoLevelKinetic_one_apply (H1 : ℝ → ℝ) (H2 : ℝ × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    twoLevelKinetic H1 H2 1 z = H2 (z.1.ofLp 0, z.2.ofLp 1) := rfl

/-- Two-level potential $V(q) = H_3(q_0, q_1)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def twoLevelPotential (H3 : ℝ × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  H3 (q.ofLp 0, q.ofLp 1)

theorem twoLevelPotential_def (H3 : ℝ × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    twoLevelPotential H3 q = H3 (q.ofLp 0, q.ofLp 1) := rfl

@[simp, grind =] theorem twoLevelPotential_apply (H3 : ℝ × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    twoLevelPotential H3 q = H3 (q.ofLp 0, q.ofLp 1) := rfl

/-- Exact bridge between `splitHamiltonian2` on `Phase4` and
`HierarchicalSplitting.hierarchicalHamiltonian` on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem splitHamiltonian2_eq_hierarchicalHamiltonian (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (z : Phase4) :
    splitHamiltonian2 H1 H2 H3 z =
      HierarchicalSplitting.hierarchicalHamiltonian
        (twoLevelKinetic H1 H2) (twoLevelPotential H3) (phase4ToLp z) := by
  simp [splitHamiltonian2_def, HierarchicalSplitting.hierarchicalHamiltonian_apply,
    twoLevelKinetic, twoLevelPotential, phase4ToLp_def, Fin.sum_univ_two]

/-- Strict hierarchical structure of `twoLevelKinetic H1 H2`. -/
theorem isHierarchicalKinetic_twoLevelKinetic (H1 : ℝ → ℝ) (H2 : ℝ × ℝ → ℝ) :
    HierarchicalSplitting.IsHierarchicalKinetic (twoLevelKinetic H1 H2) := by
  rw [HierarchicalSplitting.isHierarchicalKinetic_iff]
  intro i q q' p p' hq hp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hq hp ⊢
  · change p'.ofLp 0 = p.ofLp 0 at hp
    simp only [twoLevelKinetic_zero_apply, hp]
  · have hq0 : q'.ofLp 0 = q.ofLp 0 := hq 0 (by decide)
    change p'.ofLp 1 = p.ofLp 1 at hp
    simp only [twoLevelKinetic_one_apply, hq0, hp]

private lemma ofLp_gradient_eq_deriv_basis
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (k : Fin 2) :
    (gradient f x).ofLp k =
      deriv (fun t : ℝ ↦ f (x + t • WithLp.toLp 2 (Pi.single k 1))) 0 := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single k 1)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
  have hd : deriv (fun t : ℝ ↦ f (x + t • e)) 0 = fderiv ℝ f x e :=
    (hf'.comp_hasDerivAt 0 hline).deriv
  rw [hd, ← toDual_gradient, InnerProductSpace.toDual_apply_apply, ← ofLp_eq_inner_single]

private lemma contDiff_twoLevelKinetic {H1 : ℝ → ℝ} {H2 : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}
    (h1 : ContDiff ℝ n H1) (h2 : ContDiff ℝ n H2) :
    ∀ i : Fin 2, ContDiff ℝ n (twoLevelKinetic H1 H2 i) := by
  have hproj : ∀ k : Fin 2, ContDiff ℝ n (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp k) :=
    fun k ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) k).contDiff
  intro i
  fin_cases i
  · exact h1.comp ((hproj 0).comp contDiff_snd)
  · exact h2.comp (((hproj 0).comp contDiff_fst).prodMk ((hproj 1).comp contDiff_snd))

private lemma contDiff_twoLevelPotential {H3 : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}
    (h3 : ContDiff ℝ n H3) :
    ContDiff ℝ n (twoLevelPotential H3) := by
  have hproj : ∀ k : Fin 2, ContDiff ℝ n (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp k) :=
    fun k ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) k).contDiff
  exact h3.comp ((hproj 0).prodMk (hproj 1))

/-- Quadratic BCH commutator cancellation for the palindromic $5$-stage composition
$e^{\hat{Y}} e^{\hat{X}} e^{\hat{U}} e^{\hat{X}} e^{\hat{Y}}$ in any Lie/bracket vector space
`𝔤` (specializing `HierarchicalSplitting.palindromic_bch2_cancellation`). -/
theorem twoLevel_bch2_cancellation {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    (bracket : 𝔤 → 𝔤 → 𝔤)
    (h_add_left : ∀ A B C : 𝔤, bracket (A + B) C = bracket A C + bracket B C)
    (h_add_right : ∀ A B C : 𝔤, bracket A (B + C) = bracket A B + bracket A C)
    (h_self : ∀ A : 𝔤, bracket A A = 0)
    (X Y U : 𝔤) :
    let Z' := HierarchicalSplitting.bch2 bracket Y X
    let T := HierarchicalSplitting.bch2 bracket U (X + Y) + (1 / 2 : ℝ) • bracket X Y
    Z' + T + (1 / 2 : ℝ) • bracket (Y + X) (U + X + Y) = (2 : ℝ) • X + (2 : ℝ) • Y + U :=
  HierarchicalSplitting.palindromic_bch2_cancellation bracket h_add_left h_add_right h_self X Y U

/-- Elementary Euler flow $e^{\tau \hat{D}_{H_1}}$ generated by $H_1(p_\theta)$, advancing
$\theta \mapsto \theta + \tau\,\partial_{p_\theta} H_1(p_\theta)$ while fixing
$(\varphi, p_\theta, p_\varphi)$. -/
noncomputable def flowH1 (H1 : ℝ → ℝ) (τ : ℝ) (z : Phase4) : Phase4 :=
  ((z.1.1 + τ * deriv H1 z.2.1, z.1.2), (z.2.1, z.2.2))

theorem flowH1_def (H1 : ℝ → ℝ) (τ : ℝ) (z : Phase4) :
    flowH1 H1 τ z = ((z.1.1 + τ * deriv H1 z.2.1, z.1.2), (z.2.1, z.2.2)) := rfl

/-- Elementary Euler flow $e^{\tau \hat{D}_{H_2}}$ generated by $H_2(\theta, p_\varphi)$,
advancing $\varphi \mapsto \varphi + \tau\,\partial_{p_\varphi} H_2(\theta, p_\varphi)$ and
$p_\theta \mapsto p_\theta - \tau\,\partial_\theta H_2(\theta, p_\varphi)$ while fixing
$(\theta, p_\varphi)$. -/
noncomputable def flowH2 (H2 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) : Phase4 :=
  ((z.1.1, z.1.2 + τ * deriv (fun p ↦ H2 (z.1.1, p)) z.2.2),
    (z.2.1 - τ * deriv (fun θ' ↦ H2 (θ', z.2.2)) z.1.1, z.2.2))

theorem flowH2_def (H2 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) :
    flowH2 H2 τ z =
      ((z.1.1, z.1.2 + τ * deriv (fun p ↦ H2 (z.1.1, p)) z.2.2),
        (z.2.1 - τ * deriv (fun θ' ↦ H2 (θ', z.2.2)) z.1.1, z.2.2)) := rfl

/-- Elementary Euler flow $e^{\tau \hat{D}_{H_3}}$ generated by $H_3(\theta, \varphi)$,
advancing $p_\theta \mapsto p_\theta - \tau\,\partial_\theta H_3(\theta, \varphi)$ and
$p_\varphi \mapsto p_\varphi - \tau\,\partial_\varphi H_3(\theta, \varphi)$ while fixing
$(\theta, \varphi)$. -/
noncomputable def flowH3 (H3 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) : Phase4 :=
  ((z.1.1, z.1.2),
    (z.2.1 - τ * deriv (fun θ' ↦ H3 (θ', z.1.2)) z.1.1,
      z.2.2 - τ * deriv (fun φ' ↦ H3 (z.1.1, φ')) z.1.2))

theorem flowH3_def (H3 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) :
    flowH3 H3 τ z =
      ((z.1.1, z.1.2),
        (z.2.1 - τ * deriv (fun θ' ↦ H3 (θ', z.1.2)) z.1.1,
          z.2.2 - τ * deriv (fun φ' ↦ H3 (z.1.1, φ')) z.1.2)) := rfl

/-- Exactness of `flowH1`: $\tau \mapsto \mathrm{flowH1}(H_1, \tau, z)$ solves Hamilton's
equations for $H_1(p_\theta)$ identically for all $\tau \in \mathbb{R}$. -/
theorem hasDerivAt_flowH1 (H1 : ℝ → ℝ) (z : Phase4) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ flowH1 H1 s z)
      ((deriv H1 (flowH1 H1 τ z).2.1, 0), (0, 0)) τ := by
  have hd : HasDerivAt (fun s : ℝ ↦ z.1.1 + s * deriv H1 z.2.1) (deriv H1 z.2.1) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (deriv H1 z.2.1)).const_add z.1.1
  exact (hd.prodMk (hasDerivAt_const τ z.1.2)).prodMk
    ((hasDerivAt_const τ z.2.1).prodMk (hasDerivAt_const τ z.2.2))

/-- Exactness of `flowH2`: $\tau \mapsto \mathrm{flowH2}(H_2, \tau, z)$ solves Hamilton's
equations for $H_2(\theta, p_\varphi)$ identically for all $\tau \in \mathbb{R}$. -/
theorem hasDerivAt_flowH2 (H2 : ℝ × ℝ → ℝ) (z : Phase4) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ flowH2 H2 s z)
      ((0, deriv (fun p ↦ H2 ((flowH2 H2 τ z).1.1, p)) (flowH2 H2 τ z).2.2),
        (-deriv (fun θ' ↦ H2 (θ', (flowH2 H2 τ z).2.2)) (flowH2 H2 τ z).1.1, 0)) τ := by
  have hdφ : HasDerivAt (fun s : ℝ ↦ z.1.2 + s * deriv (fun p ↦ H2 (z.1.1, p)) z.2.2)
      (deriv (fun p ↦ H2 (z.1.1, p)) z.2.2) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (deriv (fun p ↦ H2 (z.1.1, p)) z.2.2)).const_add z.1.2
  have hdpθ : HasDerivAt (fun s : ℝ ↦ z.2.1 - s * deriv (fun θ' ↦ H2 (θ', z.2.2)) z.1.1)
      (-deriv (fun θ' ↦ H2 (θ', z.2.2)) z.1.1) τ := by
    simpa [sub_eq_add_neg] using
      (((hasDerivAt_id τ).mul_const (deriv (fun θ' ↦ H2 (θ', z.2.2)) z.1.1)).neg).const_add z.2.1
  exact ((hasDerivAt_const τ z.1.1).prodMk hdφ).prodMk (hdpθ.prodMk (hasDerivAt_const τ z.2.2))

/-- Exactness of `flowH3`: $\tau \mapsto \mathrm{flowH3}(H_3, \tau, z)$ solves Hamilton's
equations for $H_3(\theta, \varphi)$ identically for all $\tau \in \mathbb{R}$. -/
theorem hasDerivAt_flowH3 (H3 : ℝ × ℝ → ℝ) (z : Phase4) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ flowH3 H3 s z)
      ((0, 0),
        (-deriv (fun θ' ↦ H3 (θ', (flowH3 H3 τ z).1.2)) (flowH3 H3 τ z).1.1,
          -deriv (fun φ' ↦ H3 ((flowH3 H3 τ z).1.1, φ')) (flowH3 H3 τ z).1.2)) τ := by
  have hdpθ : HasDerivAt (fun s : ℝ ↦ z.2.1 - s * deriv (fun θ' ↦ H3 (θ', z.1.2)) z.1.1)
      (-deriv (fun θ' ↦ H3 (θ', z.1.2)) z.1.1) τ := by
    simpa [sub_eq_add_neg] using
      (((hasDerivAt_id τ).mul_const (deriv (fun θ' ↦ H3 (θ', z.1.2)) z.1.1)).neg).const_add z.2.1
  have hdpφ : HasDerivAt (fun s : ℝ ↦ z.2.2 - s * deriv (fun φ' ↦ H3 (z.1.1, φ')) z.1.2)
      (-deriv (fun φ' ↦ H3 (z.1.1, φ')) z.1.2) τ := by
    simpa [sub_eq_add_neg] using
      (((hasDerivAt_id τ).mul_const (deriv (fun φ' ↦ H3 (z.1.1, φ')) z.1.2)).neg).const_add z.2.2
  exact ((hasDerivAt_const τ z.1.1).prodMk (hasDerivAt_const τ z.1.2)).prodMk
    (hdpθ.prodMk hdpφ)

/-! ### 3. Explicit Six-Instruction Second-Order Scheme (`SESI-2`) and Störmer–Verlet Equivalence -/

/-- Explicit six-instruction second-order Symplectic Explicit Spherical Integrator (`SESI-2`):
1. $\theta^{(j+1/2)} = \theta^{(j)} +
   \frac{\tau}{2}\frac{\partial H_1}{\partial p_\theta}(p_\theta^{(j)})$,
2. $\varphi^{(j+1/2)} = \varphi^{(j)} +
   \frac{\tau}{2}\frac{\partial H_2}{\partial p_\varphi}(\theta^{(j+1/2)}, p_\varphi^{(j)})$,
3. $p_\varphi^{(j+1)} = p_\varphi^{(j)} -
   \tau \frac{\partial H_3}{\partial \varphi}(\theta^{(j+1/2)}, \varphi^{(j+1/2)})$,
4. $p_\theta^{(j+1)} = p_\theta^{(j)} -
   \tau\Bigl(\frac{\partial H_3}{\partial \theta}(\theta^{(j+1/2)}, \varphi^{(j+1/2)}) +
   \frac{1}{2}\frac{\partial H_2}{\partial \theta}(\theta^{(j+1/2)}, p_\varphi^{(j)}) +
   \frac{1}{2}\frac{\partial H_2}{\partial \theta}(\theta^{(j+1/2)}, p_\varphi^{(j+1)})\Bigr)$,
5. $\theta^{(j+1)} = \theta^{(j+1/2)} +
   \frac{\tau}{2}\frac{\partial H_1}{\partial p_\theta}(p_\theta^{(j+1)})$,
6. $\varphi^{(j+1)} = \varphi^{(j+1/2)} +
   \frac{\tau}{2}\frac{\partial H_2}{\partial p_\varphi}(\theta^{(j+1/2)}, p_\varphi^{(j+1)})$. -/
noncomputable def sesi2Step (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) : Phase4 :=
  let θHalf := z.1.1 + (τ / 2) * deriv H1 z.2.1
  let φHalf := z.1.2 + (τ / 2) * deriv (fun p ↦ H2 (θHalf, p)) z.2.2
  let pφNext := z.2.2 - τ * deriv (fun φ' ↦ H3 (θHalf, φ')) φHalf
  let pθNext := z.2.1 - τ *
    (deriv (fun θ' ↦ H3 (θ', φHalf)) θHalf +
      (1 / 2 : ℝ) * deriv (fun θ' ↦ H2 (θ', z.2.2)) θHalf +
      (1 / 2 : ℝ) * deriv (fun θ' ↦ H2 (θ', pφNext)) θHalf)
  let θNext := θHalf + (τ / 2) * deriv H1 pθNext
  let φNext := φHalf + (τ / 2) * deriv (fun p ↦ H2 (θHalf, p)) pφNext
  ((θNext, φNext), (pθNext, pφNext))

theorem sesi2Step_def (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) :
    sesi2Step H1 H2 H3 τ z =
      let θHalf := z.1.1 + (τ / 2) * deriv H1 z.2.1
      let φHalf := z.1.2 + (τ / 2) * deriv (fun p ↦ H2 (θHalf, p)) z.2.2
      let pφNext := z.2.2 - τ * deriv (fun φ' ↦ H3 (θHalf, φ')) φHalf
      let pθNext := z.2.1 - τ *
        (deriv (fun θ' ↦ H3 (θ', φHalf)) θHalf +
          (1 / 2 : ℝ) * deriv (fun θ' ↦ H2 (θ', z.2.2)) θHalf +
          (1 / 2 : ℝ) * deriv (fun θ' ↦ H2 (θ', pφNext)) θHalf)
      let θNext := θHalf + (τ / 2) * deriv H1 pθNext
      let φNext := φHalf + (τ / 2) * deriv (fun p ↦ H2 (θHalf, p)) pφNext
      ((θNext, φNext), (pθNext, pφNext)) := rfl

/-- Exact five-stage sub-flow composition identity: `sesi2Step` equals
$e^{\frac{\tau}{2}\hat{D}_{H_1}} \circ e^{\frac{\tau}{2}\hat{D}_{H_2}} \circ e^{\tau \hat{D}_{H_3}}
\circ e^{\frac{\tau}{2}\hat{D}_{H_2}} \circ e^{\frac{\tau}{2}\hat{D}_{H_1}}$. -/
theorem sesi2Step_eq_fiveStageComposition (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (τ : ℝ) (z : Phase4) :
    sesi2Step H1 H2 H3 τ z =
      flowH1 H1 (τ / 2)
        (flowH2 H2 (τ / 2)
          (flowH3 H3 τ
            (flowH2 H2 (τ / 2)
              (flowH1 H1 (τ / 2) z)))) := by
  simp only [sesi2Step_def, flowH1_def, flowH2_def, flowH3_def]
  ext <;> dsimp only <;> ring

/-- Two-level velocity vector field $G^{(i)}_p$ for $H = H_1(p_\theta) + H_2(\theta, p_\varphi)$. -/
noncomputable def twoLevelGp (H1 : ℝ → ℝ) (H2 : ℝ × ℝ → ℝ) :
    Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | ⟨0, _⟩, _, p => ![deriv H1 (p 0), 0]
  | ⟨1, _⟩, q, p => ![0, deriv (fun p' ↦ H2 (q 0, p')) (p 1)]

/-- Two-level kinetic force vector field $G^{(i)}_q$ for
$H = H_1(p_\theta) + H_2(\theta, p_\varphi)$. -/
noncomputable def twoLevelGq (H2 : ℝ × ℝ → ℝ) :
    Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | ⟨0, _⟩, _, _ => ![0, 0]
  | ⟨1, _⟩, q, p => ![deriv (fun θ' ↦ H2 (θ', p 1)) (q 0), 0]

/-- Two-level potential gradient $G^V_q$ for $H_3(\theta, \varphi)$. -/
noncomputable def twoLevelGV (H3 : ℝ × ℝ → ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![deriv (fun θ' ↦ H3 (θ', q 1)) (q 0), deriv (fun φ' ↦ H3 (q 0, φ')) (q 1)]

private lemma deriv_const_add_zero {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    deriv (fun t : ℝ ↦ g (x + t)) 0 = deriv g x := by
  have hg' : HasDerivAt g (deriv g x) (x + 0) := by simpa using hg.hasDerivAt
  exact (hg'.comp_const_add x 0).deriv

/-- Exact identification of `HierarchicalSplitting.hierarchicalKineticGp (twoLevelKinetic H1 H2)`
with `twoLevelGp H1 H2` for differentiable `H1`, `H2`. -/
theorem hierarchicalKineticGp_twoLevelKinetic {H1 : ℝ → ℝ} {H2 : ℝ × ℝ → ℝ}
    (h1 : Differentiable ℝ H1) (h2 : Differentiable ℝ H2) :
    HierarchicalSplitting.hierarchicalKineticGp (twoLevelKinetic H1 H2) = twoLevelGp H1 H2 := by
  have hp : ∀ k : Fin 2, Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp k) :=
    fun k ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) k).differentiable
  funext i q p
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hf0 : DifferentiableAt ℝ (fun p' ↦ twoLevelKinetic H1 H2 0 (WithLp.toLp 2 q, p'))
        (WithLp.toLp 2 p) := h1.comp (hp 0) (WithLp.toLp 2 p)
    ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [HierarchicalSplitting.hierarchicalKineticGp_apply,
        ofLp_gradient_eq_deriv_basis hf0 0]
      simp only [twoLevelKinetic_zero_apply, PiLp.add_apply, PiLp.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, twoLevelGp, Matrix.cons_val_zero]
      exact deriv_const_add_zero (h1 (p 0))
    · rw [HierarchicalSplitting.hierarchicalKineticGp_apply,
        ofLp_gradient_eq_deriv_basis hf0 1]
      simp [twoLevelKinetic_zero_apply, twoLevelGp]
  · have hf1 : DifferentiableAt ℝ (fun p' ↦ twoLevelKinetic H1 H2 1 (WithLp.toLp 2 q, p'))
        (WithLp.toLp 2 p) :=
      h2.comp ((differentiable_const (q 0)).prodMk (hp 1)) (WithLp.toLp 2 p)
    ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [HierarchicalSplitting.hierarchicalKineticGp_apply,
        ofLp_gradient_eq_deriv_basis hf1 0]
      simp [twoLevelKinetic_one_apply, twoLevelGp]
    · rw [HierarchicalSplitting.hierarchicalKineticGp_apply,
        ofLp_gradient_eq_deriv_basis hf1 1]
      simp only [twoLevelKinetic_one_apply, PiLp.add_apply, PiLp.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, twoLevelGp, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact deriv_const_add_zero
        ((h2.comp ((differentiable_const (q 0)).prodMk differentiable_id)) (p 1))

/-- Exact identification of `HierarchicalSplitting.hierarchicalKineticGq (twoLevelKinetic H1 H2)`
with `twoLevelGq H2` for differentiable `H2`. -/
theorem hierarchicalKineticGq_twoLevelKinetic (H1 : ℝ → ℝ) {H2 : ℝ × ℝ → ℝ}
    (h2 : Differentiable ℝ H2) :
    HierarchicalSplitting.hierarchicalKineticGq (twoLevelKinetic H1 H2) = twoLevelGq H2 := by
  have hp : ∀ k : Fin 2, Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp k) :=
    fun k ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) k).differentiable
  funext i q p
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      simp [HierarchicalSplitting.hierarchicalKineticGq_apply, twoLevelKinetic_zero_apply,
        twoLevelGq]
  · have hf1 : DifferentiableAt ℝ (fun q' ↦ twoLevelKinetic H1 H2 1 (q', WithLp.toLp 2 p))
        (WithLp.toLp 2 q) :=
      h2.comp ((hp 0).prodMk (differentiable_const (p 1))) (WithLp.toLp 2 q)
    ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [HierarchicalSplitting.hierarchicalKineticGq_apply,
        ofLp_gradient_eq_deriv_basis hf1 0]
      simp only [twoLevelKinetic_one_apply, PiLp.add_apply, PiLp.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, twoLevelGq, Matrix.cons_val_zero]
      exact deriv_const_add_zero
        ((h2.comp (differentiable_id.prodMk (differentiable_const (p 1)))) (q 0))
    · rw [HierarchicalSplitting.hierarchicalKineticGq_apply,
        ofLp_gradient_eq_deriv_basis hf1 1]
      simp [twoLevelKinetic_one_apply, twoLevelGq]

/-- Exact identification of `HierarchicalSplitting.hierarchicalPotentialGV (twoLevelPotential H3)`
with `twoLevelGV H3` for differentiable `H3`. -/
theorem hierarchicalPotentialGV_twoLevelPotential {H3 : ℝ × ℝ → ℝ}
    (h3 : Differentiable ℝ H3) :
    HierarchicalSplitting.hierarchicalPotentialGV (twoLevelPotential H3) = twoLevelGV H3 := by
  have hp : ∀ k : Fin 2, Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp k) :=
    fun k ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) k).differentiable
  have hf3 : ∀ q : Fin 2 → ℝ,
      DifferentiableAt ℝ (twoLevelPotential H3) (WithLp.toLp 2 q) :=
    fun q ↦ h3.comp ((hp 0).prodMk (hp 1)) (WithLp.toLp 2 q)
  funext q
  ext k
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [HierarchicalSplitting.hierarchicalPotentialGV_apply,
      ofLp_gradient_eq_deriv_basis (hf3 q) 0]
    simp only [twoLevelPotential_apply, PiLp.add_apply, PiLp.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
      mul_one, mul_zero, add_zero, twoLevelGV, Matrix.cons_val_zero]
    exact deriv_const_add_zero
      ((h3.comp (differentiable_id.prodMk (differentiable_const (q 1)))) (q 0))
  · rw [HierarchicalSplitting.hierarchicalPotentialGV_apply,
      ofLp_gradient_eq_deriv_basis (hf3 q) 1]
    simp only [twoLevelPotential_apply, PiLp.add_apply, PiLp.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul,
      mul_one, mul_zero, add_zero, twoLevelGV, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact deriv_const_add_zero
      ((h3.comp ((differentiable_const (q 0)).prodMk differentiable_id)) (q 1))

private lemma isHierarchicalGradient_twoLevel (H1 : ℝ → ℝ) (H2 : ℝ × ℝ → ℝ) :
    HierarchicalSplitting.IsHierarchicalGradient (twoLevelGp H1 H2) (twoLevelGq H2) := by
  intro i; fin_cases i
  · refine ⟨fun q p k hk ↦ ?_, fun q p k _ ↦ ?_, fun q q' p p' _ hp ↦ ?_⟩
    · fin_cases k
      · exact absurd rfl hk
      · rfl
    · fin_cases k <;> rfl
    · have hp0 : p' 0 = p 0 := hp
      exact ⟨by simp [twoLevelGp, hp0], rfl⟩
  · refine ⟨fun q p k hk ↦ ?_, fun q p k hk ↦ ?_, fun q q' p p' hq hp ↦ ?_⟩
    · fin_cases k
      · rfl
      · exact absurd rfl hk
    · fin_cases k
      · exact absurd hk (by decide)
      · rfl
    · have hq0 : q' 0 = q 0 := hq 0 (by decide)
      have hp1 : p' 1 = p 1 := hp
      exact ⟨by simp [twoLevelGp, hq0, hp1], by simp [twoLevelGq, hq0, hp1]⟩

/-- Conversion from `Phase4` to `(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
def phase4ToFin2 (z : Phase4) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![z.1.1, z.1.2], ![z.2.1, z.2.2])

/-- Conversion from `(Fin 2 → ℝ) × (Fin 2 → ℝ)` to `Phase4`. -/
def fin2ToPhase4 (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Phase4 :=
  ((w.1 0, w.1 1), (w.2 0, w.2 1))

/-- Bridge between `sesi2Step` and the general $2$-level hierarchical splitting integrator
`HierarchicalSplitting.hierarchicalSplittingStep`. -/
theorem sesi2Step_eq_hierarchicalSplittingStep (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (τ : ℝ) (z : Phase4) :
    sesi2Step H1 H2 H3 τ z =
      fin2ToPhase4
        (HierarchicalSplitting.hierarchicalSplittingStep
          (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3) τ (phase4ToFin2 z)) := by
  have hpot_eq : ∀ s w, HierarchicalSplitting.potentialKickStep (twoLevelGV H3) s w =
      (w.1, w.2 - s • twoLevelGV H3 w.1) := fun _ _ ↦ rfl
  have hk0 : ∀ s w, HierarchicalSplitting.kineticEulerStep (twoLevelGp H1 H2) (twoLevelGq H2) 0 s
      (phase4ToFin2 w) = phase4ToFin2 (flowH1 H1 s w) := fun s w ↦ by
    ext i <;> fin_cases i <;>
      simp [HierarchicalSplitting.kineticEulerStep_fst, HierarchicalSplitting.kineticEulerStep_snd,
        phase4ToFin2, flowH1_def, twoLevelGp, twoLevelGq]
  have hk1 : ∀ s w, HierarchicalSplitting.kineticEulerStep (twoLevelGp H1 H2) (twoLevelGq H2) 1 s
      (phase4ToFin2 w) = phase4ToFin2 (flowH2 H2 s w) := fun s w ↦ by
    ext i <;> fin_cases i <;>
      simp [HierarchicalSplitting.kineticEulerStep_fst, HierarchicalSplitting.kineticEulerStep_snd,
        phase4ToFin2, flowH2_def, twoLevelGp, twoLevelGq]
  have hpot : ∀ s w, HierarchicalSplitting.potentialKickStep (twoLevelGV H3) s (phase4ToFin2 w) =
      phase4ToFin2 (flowH3 H3 s w) := fun s w ↦ by
    ext i <;> fin_cases i <;>
      simp [hpot_eq, phase4ToFin2, flowH3_def, twoLevelGV]
  have hfr2 : List.finRange 2 = [0, 1] := by decide
  rw [sesi2Step_eq_fiveStageComposition, HierarchicalSplitting.hierarchicalSplittingStep_def]
  change flowH1 H1 (τ / 2)
      (flowH2 H2 (τ / 2) (flowH3 H3 τ (flowH2 H2 (τ / 2) (flowH1 H1 (τ / 2) z)))) =
    fin2ToPhase4
      ((List.finRange 2).foldr
        (fun i w ↦ HierarchicalSplitting.kineticEulerStep (twoLevelGp H1 H2) (twoLevelGq H2) i
          (τ / 2) w)
        (HierarchicalSplitting.potentialKickStep (twoLevelGV H3) τ
          ((List.finRange 2).foldl
            (fun w i ↦ HierarchicalSplitting.kineticEulerStep (twoLevelGp H1 H2) (twoLevelGq H2) i
              (τ / 2) w)
            (phase4ToFin2 z))))
  rw [hfr2, List.foldl_cons, List.foldl_cons, List.foldl_nil,
    List.foldr_cons, List.foldr_cons, List.foldr_nil, hk0, hk1, hpot, hk1, hk0]
  rfl

/-- Unconditional global equivalence between `sesi2Step` and the compact generalized
Störmer–Verlet equations for ALL step sizes $\tau \in \mathbb{R}$. -/
theorem sesi2Step_iff_generalizedStormerVerlet (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (τ : ℝ) (z zHalf zPlus : Phase4) :
    HierarchicalSplitting.IsGeneralizedStormerVerlet
        (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3) τ
        (phase4ToFin2 z) (phase4ToFin2 zHalf) (phase4ToFin2 zPlus) ↔
      zHalf =
        ((z.1.1 + (τ / 2) * deriv H1 z.2.1,
            z.1.2 + (τ / 2) * deriv (fun p ↦ H2 (z.1.1 + (τ / 2) * deriv H1 z.2.1, p)) z.2.2),
          (z.2.1 - (τ / 2) *
              (deriv (fun θ' ↦ H2 (θ', z.2.2)) (z.1.1 + (τ / 2) * deriv H1 z.2.1) +
                deriv (fun θ' ↦ H3 (θ',
                  z.1.2 + (τ / 2) * deriv (fun p ↦ H2 (z.1.1 + (τ / 2) * deriv H1 z.2.1, p)) z.2.2))
                  (z.1.1 + (τ / 2) * deriv H1 z.2.1)),
            z.2.2 - (τ / 2) * deriv (fun φ' ↦ H3 (z.1.1 + (τ / 2) * deriv H1 z.2.1, φ'))
              (z.1.2 + (τ / 2) * deriv (fun p ↦ H2 (z.1.1 + (τ / 2) * deriv H1 z.2.1, p)) z.2.2))) ∧
      zPlus = sesi2Step H1 H2 H3 τ z := by
  have hGp0 : ∀ q p, twoLevelGp H1 H2 0 q p = ![deriv H1 (p 0), 0] := fun _ _ ↦ rfl
  have hGp1 : ∀ q p, twoLevelGp H1 H2 1 q p = ![0, deriv (fun p' ↦ H2 (q 0, p')) (p 1)] :=
    fun _ _ ↦ rfl
  have hGq0 : ∀ q p, twoLevelGq H2 0 q p = ![0, 0] := fun _ _ ↦ rfl
  have hGq1 : ∀ q p, twoLevelGq H2 1 q p = ![deriv (fun θ' ↦ H2 (θ', p 1)) (q 0), 0] :=
    fun _ _ ↦ rfl
  rw [(isHierarchicalGradient_twoLevel H1 H2).isGeneralizedStormerVerlet_iff_eq_explicitSweep,
    sesi2Step_eq_hierarchicalSplittingStep,
    (isHierarchicalGradient_twoLevel H1 H2).hierarchicalSplittingStep_eq_explicitSweep]
  constructor
  · rintro ⟨hzH, hzP⟩
    refine ⟨?_, ?_⟩
    · have h0 := congrArg fin2ToPhase4 hzH
      simpa [fin2ToPhase4, phase4ToFin2, HierarchicalSplitting.explicitForwardQ_def,
        HierarchicalSplitting.forwardSweepAux_zero, HierarchicalSplitting.forwardSweepAux_succ,
        HierarchicalSplitting.explicitMidP_def,
        hGp0, hGp1, hGq0, hGq1, twoLevelGV, Fin.sum_univ_two] using h0
    · exact congrArg fin2ToPhase4 hzP
  · rintro ⟨hzH, hzP⟩
    refine ⟨?_, ?_⟩
    · rw [hzH]
      ext i <;> fin_cases i <;>
        simp [phase4ToFin2, HierarchicalSplitting.explicitForwardQ_def,
          HierarchicalSplitting.forwardSweepAux_zero, HierarchicalSplitting.forwardSweepAux_succ,
          HierarchicalSplitting.explicitMidP_def,
          hGp0, hGp1, hGq0, hGq1, twoLevelGV, Fin.sum_univ_two]
    · rw [hzP, fin2ToPhase4]
      ext i <;> fin_cases i <;> rfl

/-- Exact time-symmetry
$\Phi^{\mathrm{SESI2}}_{-\tau} \circ \Phi^{\mathrm{SESI2}}_\tau = \mathrm{id}$
for all $\tau \in \mathbb{R}$. -/
theorem sesi2Step_neg_comp (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) :
    sesi2Step H1 H2 H3 (-τ) (sesi2Step H1 H2 H3 τ z) = z := by
  rw [sesi2Step_eq_hierarchicalSplittingStep, sesi2Step_eq_hierarchicalSplittingStep]
  have hround : phase4ToFin2 (fin2ToPhase4
      (HierarchicalSplitting.hierarchicalSplittingStep
        (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3) τ (phase4ToFin2 z))) =
      HierarchicalSplitting.hierarchicalSplittingStep
        (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3) τ (phase4ToFin2 z) := by
    ext i <;> fin_cases i <;> rfl
  rw [hround, (isHierarchicalGradient_twoLevel H1 H2).hierarchicalSplittingStep_neg_comp]
  rfl

/-- Exact momentum-flip reversibility $R \circ \Phi^{\mathrm{SESI2}}_\tau \circ R =
\Phi^{\mathrm{SESI2}}_{-\tau}$ under $R(\mathbf{q}, \mathbf{p}) = (\mathbf{q}, -\mathbf{p})$
when the kinetic partial derivatives satisfy standard even/odd momentum parity. -/
theorem sesi2Step_momentum_reversibility (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (h1_odd : ∀ pθ : ℝ, deriv H1 (-pθ) = -deriv H1 pθ)
    (h2_p_odd : ∀ θ pφ : ℝ, deriv (fun p ↦ H2 (θ, p)) (-pφ) = -deriv (fun p ↦ H2 (θ, p)) pφ)
    (h2_θ_even : ∀ θ pφ : ℝ, deriv (fun θ' ↦ H2 (θ', -pφ)) θ = deriv (fun θ' ↦ H2 (θ', pφ)) θ)
    (τ : ℝ) (z : Phase4) :
    let R : Phase4 → Phase4 := fun w ↦ (w.1, (-w.2.1, -w.2.2))
    R (sesi2Step H1 H2 H3 τ (R z)) = sesi2Step H1 H2 H3 (-τ) z := by
  dsimp only [sesi2Step_def]
  have hθ₁ : z.1.1 + τ / 2 * deriv H1 (-z.2.1) =
      z.1.1 + -τ / 2 * deriv H1 z.2.1 := by
    rw [h1_odd]; ring
  rw [hθ₁]
  set θ₁ := z.1.1 + -τ / 2 * deriv H1 z.2.1
  have hφ₁ : z.1.2 + τ / 2 * deriv (fun p ↦ H2 (θ₁, p)) (-z.2.2) =
      z.1.2 + -τ / 2 * deriv (fun p ↦ H2 (θ₁, p)) z.2.2 := by
    rw [h2_p_odd]; ring
  rw [hφ₁]
  set φ₁ := z.1.2 + -τ / 2 * deriv (fun p ↦ H2 (θ₁, p)) z.2.2
  have hpφ₁ : -z.2.2 - τ * deriv (fun φ' ↦ H3 (θ₁, φ')) φ₁ =
      -(z.2.2 - -τ * deriv (fun φ' ↦ H3 (θ₁, φ')) φ₁) := by
    ring
  rw [hpφ₁]
  set pφ₁ := z.2.2 - -τ * deriv (fun φ' ↦ H3 (θ₁, φ')) φ₁
  rw [h2_θ_even, h2_θ_even, h2_p_odd]
  have hpθ₂_neg : -z.2.1 - τ * (deriv (fun θ' ↦ H3 (θ', φ₁)) θ₁ +
      1 / 2 * deriv (fun θ' ↦ H2 (θ', z.2.2)) θ₁ +
      1 / 2 * deriv (fun θ' ↦ H2 (θ', pφ₁)) θ₁) =
      -(z.2.1 - -τ * (deriv (fun θ' ↦ H3 (θ', φ₁)) θ₁ +
      1 / 2 * deriv (fun θ' ↦ H2 (θ', z.2.2)) θ₁ +
      1 / 2 * deriv (fun θ' ↦ H2 (θ', pφ₁)) θ₁)) := by
    ring
  ext <;> dsimp only
  · rw [hpθ₂_neg, h1_odd]; ring
  · ring
  · rw [hpθ₂_neg]; ring
  · ring

private lemma phase4ToLp_sesi2Step_lpToPhase4 (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (τ : ℝ) (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    phase4ToLp (sesi2Step H1 H2 H3 τ (lpToPhase4 w)) =
      HierarchicalSplitting.hierarchicalSplittingStepLp
        (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3) τ w := by
  rw [sesi2Step_eq_hierarchicalSplittingStep]
  have hp : phase4ToFin2 (lpToPhase4 w) = (w.1.ofLp, w.2.ofLp) := by
    ext i <;> fin_cases i <;> rfl
  rw [hp]
  ext i <;> fin_cases i <;> rfl

/-- Genuine $C^2$ Fréchet symplecticity of `sesi2Step` on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymplecticFDerivAt_sesi2Step (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (h1 : ContDiff ℝ 2 H1) (h2 : ContDiff ℝ 2 H2) (h3 : ContDiff ℝ 2 H3)
    (τ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    SeparableSplitting.IsSymplecticFDerivAt
      (HierarchicalSplitting.hierarchicalSplittingStepLp
        (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3) τ) z := by
  have h1d : Differentiable ℝ H1 := h1.differentiable (by norm_num)
  have h2d : Differentiable ℝ H2 := h2.differentiable (by norm_num)
  have h3d : Differentiable ℝ H3 := h3.differentiable (by norm_num)
  rw [← hierarchicalKineticGp_twoLevelKinetic h1d h2d,
    ← hierarchicalKineticGq_twoLevelKinetic H1 h2d,
    ← hierarchicalPotentialGV_twoLevelPotential h3d]
  exact (isHierarchicalKinetic_twoLevelKinetic H1 H2)
    |>.isSymplecticFDerivAt_hierarchicalSplittingStepLp_of_contDiff
    (contDiff_twoLevelKinetic h1 h2) (contDiff_twoLevelPotential h3) τ z

/-- Genuine $C^2$ Fréchet symplecticity of `sesi2Step` directly on `Phase4` via conjugation by
the continuous linear equivalence `phase4ToLp` / `lpToPhase4`. -/
theorem isSymplecticFDerivAt_sesi2Step_phase4 (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (h1 : ContDiff ℝ 2 H1) (h2 : ContDiff ℝ 2 H2) (h3 : ContDiff ℝ 2 H3)
    (τ : ℝ) (z : Phase4) :
    SeparableSplitting.IsSymplecticFDerivAt
      (fun w ↦ phase4ToLp (sesi2Step H1 H2 H3 τ (lpToPhase4 w))) (phase4ToLp z) := by
  have hconj : (fun w ↦ phase4ToLp (sesi2Step H1 H2 H3 τ (lpToPhase4 w))) =
      HierarchicalSplitting.hierarchicalSplittingStepLp
        (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3) τ :=
    funext (phase4ToLp_sesi2Step_lpToPhase4 H1 H2 H3 τ)
  rw [hconj]
  exact isSymplecticFDerivAt_sesi2Step H1 H2 H3 h1 h2 h3 τ (phase4ToLp z)

/-- Analytic local truncation order $2$ of `SESI-2` for `hierarchicalHamVec` under $C^\infty$
regularity of $H_1, H_2, H_3$. -/
theorem hasSmoothLocalOrderFor_two_sesi2Step (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (h1 : ContDiff ℝ ∞ H1) (h2 : ContDiff ℝ ∞ H2) (h3 : ContDiff ℝ ∞ H3) :
    SymmetricComposition.HasSmoothLocalOrderFor
      (HierarchicalSplitting.hierarchicalHamVec (twoLevelKinetic H1 H2) (twoLevelPotential H3)) 2
      (HierarchicalSplitting.hierarchicalSplittingStepLp
        (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3)) := by
  have h1d : Differentiable ℝ H1 := h1.differentiable (by simp)
  have h2d : Differentiable ℝ H2 := h2.differentiable (by simp)
  have h3d : Differentiable ℝ H3 := h3.differentiable (by simp)
  rw [← hierarchicalKineticGp_twoLevelKinetic h1d h2d,
    ← hierarchicalKineticGq_twoLevelKinetic H1 h2d,
    ← hierarchicalPotentialGV_twoLevelPotential h3d]
  exact (isHierarchicalKinetic_twoLevelKinetic H1 H2)
    |>.hasSmoothLocalOrderFor_two_hierarchicalSplittingStepLp
    (contDiff_twoLevelKinetic h1 h2) (contDiff_twoLevelPotential h3)

/-! ### 4. Fourth-Order Yoshida Composition (`SESI-4`) and Empirical Convergence Bound -/

/-- Fourth-order Symplectic Explicit Spherical Integrator (`SESI-4`) obtained by triple Yoshida
composition of `sesi2Step` with time steps
$\tilde{\tau}_1 = \frac{\tau}{2 - 2^{1/3}}$,
$\tilde{\tau}_2 = -\frac{2^{1/3}\tau}{2 - 2^{1/3}}$, and
$\tilde{\tau}_3 = \frac{\tau}{2 - 2^{1/3}}$. -/
noncomputable def sesi4Step (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) : Phase4 :=
  HierarchicalSplitting.yoshidaTripleStep (sesi2Step H1 H2 H3) τ z

theorem sesi4Step_def (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) :
    sesi4Step H1 H2 H3 τ z =
      sesi2Step H1 H2 H3 (HierarchicalSplitting.yoshidaAlpha * τ)
        (sesi2Step H1 H2 H3 (HierarchicalSplitting.yoshidaBeta * τ)
          (sesi2Step H1 H2 H3 (HierarchicalSplitting.yoshidaAlpha * τ) z)) := rfl

/-- Exact time-symmetry
$\Phi^{\mathrm{SESI4}}_{-\tau} \circ \Phi^{\mathrm{SESI4}}_\tau = \mathrm{id}$
for all $\tau \in \mathbb{R}$. -/
theorem sesi4Step_neg_comp (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ) (τ : ℝ) (z : Phase4) :
    sesi4Step H1 H2 H3 (-τ) (sesi4Step H1 H2 H3 τ z) = z :=
  HierarchicalSplitting.yoshidaTripleStep_neg_comp (sesi2Step_neg_comp H1 H2 H3) τ z

/-- Exact momentum-flip reversibility of `sesi4Step`. -/
theorem sesi4Step_momentum_reversibility (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (h1_odd : ∀ pθ : ℝ, deriv H1 (-pθ) = -deriv H1 pθ)
    (h2_p_odd : ∀ θ pφ : ℝ, deriv (fun p ↦ H2 (θ, p)) (-pφ) = -deriv (fun p ↦ H2 (θ, p)) pφ)
    (h2_θ_even : ∀ θ pφ : ℝ, deriv (fun θ' ↦ H2 (θ', -pφ)) θ = deriv (fun θ' ↦ H2 (θ', pφ)) θ)
    (τ : ℝ) (z : Phase4) :
    let R : Phase4 → Phase4 := fun w ↦ (w.1, (-w.2.1, -w.2.2))
    R (sesi4Step H1 H2 H3 τ (R z)) = sesi4Step H1 H2 H3 (-τ) z :=
  @HierarchicalSplitting.yoshidaTripleStep_reversibility Phase4 (sesi2Step H1 H2 H3)
    (fun w ↦ (w.1, (-w.2.1, -w.2.2))) (fun w ↦ by ext <;> simp)
    (sesi2Step_momentum_reversibility H1 H2 H3 h1_odd h2_p_odd h2_θ_even) τ z

/-- Genuine $C^2$ Fréchet symplecticity of `sesi4Step` on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymplecticFDerivAt_sesi4Step (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (h1 : ContDiff ℝ 2 H1) (h2 : ContDiff ℝ 2 H2) (h3 : ContDiff ℝ 2 H3)
    (τ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    SeparableSplitting.IsSymplecticFDerivAt
      (HierarchicalSplitting.yoshidaTripleStep
        (HierarchicalSplitting.hierarchicalSplittingStepLp
          (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3)) τ) z := by
  have h1d : Differentiable ℝ H1 := h1.differentiable (by norm_num)
  have h2d : Differentiable ℝ H2 := h2.differentiable (by norm_num)
  have h3d : Differentiable ℝ H3 := h3.differentiable (by norm_num)
  rw [← hierarchicalKineticGp_twoLevelKinetic h1d h2d,
    ← hierarchicalKineticGq_twoLevelKinetic H1 h2d,
    ← hierarchicalPotentialGV_twoLevelPotential h3d]
  exact (isHierarchicalKinetic_twoLevelKinetic H1 H2)
    |>.isSymplecticFDerivAt_yoshidaTripleStep_of_contDiff
    (contDiff_twoLevelKinetic h1 h2) (contDiff_twoLevelPotential h3) τ z

/-- Genuine $C^2$ Fréchet symplecticity of `sesi4Step` directly on `Phase4` via conjugation by
the continuous linear equivalence `phase4ToLp` / `lpToPhase4`. -/
theorem isSymplecticFDerivAt_sesi4Step_phase4 (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (h1 : ContDiff ℝ 2 H1) (h2 : ContDiff ℝ 2 H2) (h3 : ContDiff ℝ 2 H3)
    (τ : ℝ) (z : Phase4) :
    SeparableSplitting.IsSymplecticFDerivAt
      (fun w ↦ phase4ToLp (sesi4Step H1 H2 H3 τ (lpToPhase4 w))) (phase4ToLp z) := by
  have hconj : (fun w ↦ phase4ToLp (sesi4Step H1 H2 H3 τ (lpToPhase4 w))) =
      HierarchicalSplitting.yoshidaTripleStep
        (HierarchicalSplitting.hierarchicalSplittingStepLp
          (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3)) τ := by
    funext w
    simp only [sesi4Step_def, HierarchicalSplitting.yoshidaTripleStep_apply,
      ← phase4ToLp_sesi2Step_lpToPhase4, lpToPhase4_phase4ToLp]
  rw [hconj]
  exact isSymplecticFDerivAt_sesi4Step H1 H2 H3 h1 h2 h3 τ (phase4ToLp z)

/-- Analytic local truncation order $4$ of `SESI-4` for `hierarchicalHamVec` under $C^\infty$
regularity of $H_1, H_2, H_3$. -/
theorem hasSmoothLocalOrderFor_four_sesi4Step (H1 : ℝ → ℝ) (H2 H3 : ℝ × ℝ → ℝ)
    (h1 : ContDiff ℝ ∞ H1) (h2 : ContDiff ℝ ∞ H2) (h3 : ContDiff ℝ ∞ H3) :
    SymmetricComposition.HasSmoothLocalOrderFor
      (HierarchicalSplitting.hierarchicalHamVec (twoLevelKinetic H1 H2) (twoLevelPotential H3)) 4
      (HierarchicalSplitting.yoshidaTripleStep
        (HierarchicalSplitting.hierarchicalSplittingStepLp
          (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3))) := by
  have h1d : Differentiable ℝ H1 := h1.differentiable (by simp)
  have h2d : Differentiable ℝ H2 := h2.differentiable (by simp)
  have h3d : Differentiable ℝ H3 := h3.differentiable (by simp)
  rw [← hierarchicalKineticGp_twoLevelKinetic h1d h2d,
    ← hierarchicalKineticGq_twoLevelKinetic H1 h2d,
    ← hierarchicalPotentialGV_twoLevelPotential h3d]
  exact (isHierarchicalKinetic_twoLevelKinetic H1 H2)
    |>.hasSmoothLocalOrderFor_four_yoshidaTripleStep
    (contDiff_twoLevelKinetic h1 h2) (contDiff_twoLevelPotential h3)

/-- Two-step empirical convergence bound (Supplementary Material Section I):
if a scheme $\Phi$ has global order $p$ at fixed horizon $T = n_1 \Delta_1 = n_2 \Delta_2$ with
$\|\Phi_{\Delta_i}^{[n_i]}(z_0) - z_{\mathrm{exact}}(T)\| \le C \Delta_i^p$, then the difference
between two nearby step sizes satisfies
$\|\Phi_{\Delta_1}^{[n_1]}(z_0) - \Phi_{\Delta_2}^{[n_2]}(z_0)\| \le C(\Delta_1^p + \Delta_2^p)$. -/
theorem twoStep_empirical_convergence_bound {E : Type*} [NormedAddCommGroup E]
    {z1 z2 zExact : E} {C Δ₁ Δ₂ : ℝ} {p : ℕ}
    (h1 : ‖z1 - zExact‖ ≤ C * Δ₁ ^ p) (h2 : ‖z2 - zExact‖ ≤ C * Δ₂ ^ p) :
    ‖z1 - z2‖ ≤ C * (Δ₁ ^ p + Δ₂ ^ p) := by
  calc
    ‖z1 - z2‖ = ‖(z1 - zExact) - (z2 - zExact)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖z1 - zExact‖ + ‖z2 - zExact‖ := norm_sub_le _ _
    _ ≤ C * Δ₁ ^ p + C * Δ₂ ^ p := add_le_add h1 h2
    _ = C * (Δ₁ ^ p + Δ₂ ^ p) := by ring

/-! ### 5. Non-Degenerate Curved Two-Level Witness -/

/-- Non-degenerate curved two-level Hamiltonian witness:
for $H_1(p_\theta) = \frac{1}{2} p_\theta^2$,
$H_2(\theta, p_\varphi) = \frac{1}{2}(1 + \theta^2) p_\varphi^2$, and
$H_3(\theta, \varphi) = \cos\theta + \sin\varphi$, all $C^\infty$ regularity hypotheses,
momentum parity hypotheses, everywhere Fréchet symplecticity of `SESI-2` and `SESI-4` on
both Hilbert phase space and `Phase4`, and smooth local truncation orders $2$ and $4$ hold
unconditionally. -/
theorem sesi_curved_twoLevel_witness :
    let H1 : ℝ → ℝ := fun pθ ↦ (1 / 2 : ℝ) * pθ ^ 2
    let H2 : ℝ × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * (1 + q.1 ^ 2) * q.2 ^ 2
    let H3 : ℝ × ℝ → ℝ := fun q ↦ Real.cos q.1 + Real.sin q.2
    ContDiff ℝ ∞ H1 ∧
      ContDiff ℝ ∞ H2 ∧
      ContDiff ℝ ∞ H3 ∧
      (∀ pθ : ℝ, deriv H1 (-pθ) = -deriv H1 pθ) ∧
      (∀ θ pφ : ℝ, deriv (fun p ↦ H2 (θ, p)) (-pφ) = -deriv (fun p ↦ H2 (θ, p)) pφ) ∧
      (∀ θ pφ : ℝ, deriv (fun θ' ↦ H2 (θ', -pφ)) θ = deriv (fun θ' ↦ H2 (θ', pφ)) θ) ∧
      (∀ (τ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        SeparableSplitting.IsSymplecticFDerivAt
          (HierarchicalSplitting.hierarchicalSplittingStepLp
            (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3) τ) z) ∧
      (∀ (τ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        SeparableSplitting.IsSymplecticFDerivAt
          (HierarchicalSplitting.yoshidaTripleStep
            (HierarchicalSplitting.hierarchicalSplittingStepLp
              (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3)) τ) z) ∧
      (∀ (τ : ℝ) (z : Phase4),
        SeparableSplitting.IsSymplecticFDerivAt
          (fun w ↦ phase4ToLp (sesi2Step H1 H2 H3 τ (lpToPhase4 w))) (phase4ToLp z)) ∧
      (∀ (τ : ℝ) (z : Phase4),
        SeparableSplitting.IsSymplecticFDerivAt
          (fun w ↦ phase4ToLp (sesi4Step H1 H2 H3 τ (lpToPhase4 w))) (phase4ToLp z)) ∧
      SymmetricComposition.HasSmoothLocalOrderFor
        (HierarchicalSplitting.hierarchicalHamVec (twoLevelKinetic H1 H2) (twoLevelPotential H3))
        2
        (HierarchicalSplitting.hierarchicalSplittingStepLp
          (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3)) ∧
      SymmetricComposition.HasSmoothLocalOrderFor
        (HierarchicalSplitting.hierarchicalHamVec (twoLevelKinetic H1 H2) (twoLevelPotential H3))
        4
        (HierarchicalSplitting.yoshidaTripleStep
          (HierarchicalSplitting.hierarchicalSplittingStepLp
            (twoLevelGp H1 H2) (twoLevelGq H2) (twoLevelGV H3))) := by
  intro H1 H2 H3
  have h1 : ContDiff ℝ ∞ H1 := contDiff_const.mul (contDiff_id.pow 2)
  have h2 : ContDiff ℝ ∞ H2 :=
    (contDiff_const.mul (contDiff_const.add (contDiff_fst.pow 2))).mul (contDiff_snd.pow 2)
  have h3 : ContDiff ℝ ∞ H3 :=
    (Real.contDiff_cos.comp contDiff_fst).add (Real.contDiff_sin.comp contDiff_snd)
  have h1_2 : ContDiff ℝ 2 H1 := h1.of_le (by simp)
  have h2_2 : ContDiff ℝ 2 H2 := h2.of_le (by simp)
  have h3_2 : ContDiff ℝ 2 H3 := h3.of_le (by simp)
  have hd1 : ∀ pθ : ℝ, deriv H1 pθ = pθ := fun pθ ↦ by
    have hd : HasDerivAt H1 ((1 / 2 : ℝ) * (2 * pθ)) pθ := by
      dsimp only [H1]
      simpa using (hasDerivAt_pow 2 pθ).const_mul (1 / 2 : ℝ)
    calc deriv H1 pθ = (1 / 2 : ℝ) * (2 * pθ) := hd.deriv
      _ = pθ := by ring
  have h1_odd : ∀ pθ : ℝ, deriv H1 (-pθ) = -deriv H1 pθ := fun pθ ↦ by
    rw [hd1 (-pθ), hd1 pθ]
  have hd2_p : ∀ θ pφ : ℝ, deriv (fun p ↦ H2 (θ, p)) pφ = (1 + θ ^ 2) * pφ := fun θ pφ ↦ by
    have hd : HasDerivAt (fun p : ℝ ↦ H2 (θ, p))
        ((1 / 2 : ℝ) * (1 + θ ^ 2) * (2 * pφ)) pφ := by
      dsimp only [H2]
      simpa using (hasDerivAt_pow 2 pφ).const_mul ((1 / 2 : ℝ) * (1 + θ ^ 2))
    calc deriv (fun p ↦ H2 (θ, p)) pφ = (1 / 2 : ℝ) * (1 + θ ^ 2) * (2 * pφ) := hd.deriv
      _ = (1 + θ ^ 2) * pφ := by ring
  have h2_p_odd : ∀ θ pφ : ℝ,
      deriv (fun p ↦ H2 (θ, p)) (-pφ) = -deriv (fun p ↦ H2 (θ, p)) pφ := fun θ pφ ↦ by
    rw [hd2_p θ (-pφ), hd2_p θ pφ]
    ring
  have h2_θ_even : ∀ θ pφ : ℝ,
      deriv (fun θ' ↦ H2 (θ', -pφ)) θ = deriv (fun θ' ↦ H2 (θ', pφ)) θ := fun θ pφ ↦ by
    have hfun : (fun θ' : ℝ ↦ H2 (θ', -pφ)) = fun θ' : ℝ ↦ H2 (θ', pφ) :=
      funext fun θ' ↦ by dsimp [H2]; ring
    rw [hfun]
  exact ⟨h1, h2, h3, h1_odd, h2_p_odd, h2_θ_even,
    isSymplecticFDerivAt_sesi2Step H1 H2 H3 h1_2 h2_2 h3_2,
    isSymplecticFDerivAt_sesi4Step H1 H2 H3 h1_2 h2_2 h3_2,
    isSymplecticFDerivAt_sesi2Step_phase4 H1 H2 H3 h1_2 h2_2 h3_2,
    isSymplecticFDerivAt_sesi4Step_phase4 H1 H2 H3 h1_2 h2_2 h3_2,
    hasSmoothLocalOrderFor_two_sesi2Step H1 H2 H3 h1 h2 h3,
    hasSmoothLocalOrderFor_four_sesi4Step H1 H2 H3 h1 h2 h3⟩

end Papers.arxiv_2104_10908
