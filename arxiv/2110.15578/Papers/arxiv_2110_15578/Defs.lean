module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I.
   Azizbayov, "Nonlinear inverse problem for identifying a coefficient of the lowest term in
   hyperbolic equation with nonlocal conditions", arXiv:2110.15578,
   https://arxiv.org/abs/2110.15578. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Problem Definitions, Green's Functions, and Banach Spaces for `arXiv:2110.15578`

This module formalizes the classical and auxiliary inverse boundary value problems, regularity and
compatibility hypotheses, temporal Green's functions, contraction constants, and Banach spaces
$B_{2,T}^3$ and $E_T^3$ for Mehdiyeva, Mehraliyev, and Azizbayov (`arXiv:2110.15578v1`), verified
under standard Lean axioms. The Samarskii–Ionkin root system $\{X_n\}$, biorthogonal dual system
$\{Y_n\}$, eigenfrequencies $\lambda_k = 2 k \pi$, parameters $p(\beta), q(\beta)$, and expansion
coefficients are reused from `PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.Basic` and
`PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay`.

## Source correspondence and errata

- Domain $D_T$ and `(1)–(5)`: lines `95–114`; Definition 1 and auxiliary problem `(1)–(3), (6),
  (7)`: lines `124–142`; compatibility conditions: lines `147–153, 725–730`.
- Samarskii–Ionkin system `(8)–(9)` and spaces $B_{2,T}^3, E_T^3$: lines `168–177, 223–243`
  (printed `(9)` swaps $\sin/\cos$ and prints $q$ instead of $4$; see `samarskiiDualPaper`).
- Conditions $C_1$–$C_5$: lines `250–270` (line `252` prints non-strict $1 + \delta_1\delta_2 \ge
  \delta_1 + \delta_2$ whereas line `476` requires strict $>$, giving `CondC1` vs `CondC1Weak`).
- Green's functions $G_0, G_k, \rho_k(T)$ and constants $\rho, \rho_1, \rho_2, A_1..A_5, A,
  B_1..B_5, B$: lines `355–376, 482, 537–547, 618–681` (rigorous `constA1`/`constB1` include the
  $+\delta_1\delta_2$ term from $G_0$ omitted in `constA1Paper`/`constB1Paper`, and
  `constA3`/`constB3` include the $|2p|$ coupling factor omitted in `constA3Paper`/`constB3Paper`).
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set

/-! ### 1. Rectangular Space-Time Domain and Printed Dual Formula -/

/-- The space-time rectangle $D_T = [0, 1] \times [0, T]$. -/
def rectDomain (T : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 T
theorem rectDomain_def (T : ℝ) : rectDomain T = Set.Icc 0 1 ×ˢ Set.Icc 0 T := by rfl

@[simp, grind =] theorem mem_rectDomain {T : ℝ} {p : ℝ × ℝ} :
    p ∈ rectDomain T ↔ p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 T := by
  rw [rectDomain_def, Set.mem_prod]

theorem isCompact_rectDomain (T : ℝ) : IsCompact (rectDomain T) := by
  rw [rectDomain_def]; exact isCompact_Icc.prod isCompact_Icc

theorem measurableSet_rectDomain (T : ℝ) : MeasurableSet (rectDomain T) := by
  rw [rectDomain_def]; exact measurableSet_Icc.prod measurableSet_Icc

theorem rectDomain_nonempty {T : ℝ} (hT : 0 ≤ T) : (rectDomain T).Nonempty := by
  rw [rectDomain_def]; exact (Set.nonempty_Icc.mpr zero_le_one).prod (Set.nonempty_Icc.mpr hT)

/-- The printed dual family with swapped trigonometric factors and scalar $q$ in place of $4$ on
even modes: $Y_0(x) = 2$, $Y_{2k+1}(x) = 4\sin(\lambda_{k+1} x)$, and
$Y_{2(k+1)}(x) = q(1 - q - px)\cos(\lambda_{k+1} x)$. -/
noncomputable def samarskiiDualPaper (β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 2
  | n + 1, x =>
    if Even (n + 1) then
      Fourier.samarskiiIonkinQ β *
        (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) *
        Real.cos (Fourier.samarskiiIonkinFreq ((n + 1) / 2) * x)
    else 4 * Real.sin (Fourier.samarskiiIonkinFreq ((n + 1) / 2 + 1) * x)

theorem samarskiiDualPaper_def (β : ℝ) (n : ℕ) (x : ℝ) :
    samarskiiDualPaper β n x = match n with
      | 0 => 2
      | m + 1 => if Even (m + 1) then
          Fourier.samarskiiIonkinQ β *
            (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) *
            Real.cos (Fourier.samarskiiIonkinFreq ((m + 1) / 2) * x)
        else 4 * Real.sin (Fourier.samarskiiIonkinFreq ((m + 1) / 2 + 1) * x) := by
  cases n <;> rfl

@[simp, grind =] theorem samarskiiDualPaper_zero (β x : ℝ) :
    samarskiiDualPaper β 0 x = 2 := by rfl

@[simp, grind =] theorem samarskiiDualPaper_two_mul_add_one (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiDualPaper β (2 * k + 1) x =
      4 * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * x) := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 + 1 = k + 1 := by omega
  simp [samarskiiDualPaper, hodd, hdiv]

@[simp, grind =] theorem samarskiiDualPaper_two_mul_add_two (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiDualPaper β (2 * k + 2) x = Fourier.samarskiiIonkinQ β *
        (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) *
        Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * x) := by
  have heven : Even (2 * k + 2) := ⟨k + 1, by omega⟩
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  simp [samarskiiDualPaper, heven, hdiv]

theorem samarskiiDualPaper_two_mul_succ (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiDualPaper β (2 * (k + 1)) x = Fourier.samarskiiIonkinQ β *
        (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) *
        Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * x) := by
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, samarskiiDualPaper_two_mul_add_two]

/-! ### 2. Intrinsic Space-Time Regularity and Classical/Auxiliary Inverse Problems -/

/-- Classical wave-equation regularity on $D_T = [0, 1] \times [0, T]$: $u$ is continuous on
$D_T$, $C^2$ in $x \in [0, 1]$ for each $t \in [0, T]$ and in $t \in [0, T]$ for each
$x \in [0, 1]$, with domain-restricted $u_x, u_{xx}, u_t, u_{tt}$ jointly continuous on $D_T$. -/
def IsClassicalSpaceTimeC2 (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (rectDomain T) ∧
    (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (fun x ↦ u x t) (Set.Icc 0 1)) ∧
    (∀ x ∈ Set.Icc 0 1, ContDiffOn ℝ 2 (fun t ↦ u x t) (Set.Icc 0 T)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x ↦ u x p.2) (Set.Icc 0 1) p.1)
      (rectDomain T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x ↦ u x p.2) (Set.Icc 0 1) p.1)
      (rectDomain T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun t ↦ u p.1 t) (Set.Icc 0 T) p.2)
      (rectDomain T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun t ↦ u p.1 t) (Set.Icc 0 T) p.2)
      (rectDomain T)

@[simp] theorem isClassicalSpaceTimeC2_iff {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalSpaceTimeC2 T u ↔ ContinuousOn (Function.uncurry u) (rectDomain T) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (fun x ↦ u x t) (Set.Icc 0 1)) ∧
      (∀ x ∈ Set.Icc 0 1, ContDiffOn ℝ 2 (fun t ↦ u x t) (Set.Icc 0 T)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x ↦ u x p.2) (Set.Icc 0 1) p.1)
        (rectDomain T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x ↦ u x p.2) (Set.Icc 0 1) p.1)
        (rectDomain T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun t ↦ u p.1 t) (Set.Icc 0 T) p.2)
        (rectDomain T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun t ↦ u p.1 t) (Set.Icc 0 T) p.2)
        (rectDomain T) := by rfl

theorem isClassicalSpaceTimeC2_def (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalSpaceTimeC2 T u = (ContinuousOn (Function.uncurry u) (rectDomain T) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (fun x ↦ u x t) (Set.Icc 0 1)) ∧
      (∀ x ∈ Set.Icc 0 1, ContDiffOn ℝ 2 (fun t ↦ u x t) (Set.Icc 0 T)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x ↦ u x p.2) (Set.Icc 0 1) p.1)
        (rectDomain T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x ↦ u x p.2) (Set.Icc 0 1) p.1)
        (rectDomain T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun t ↦ u p.1 t) (Set.Icc 0 T) p.2)
        (rectDomain T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun t ↦ u p.1 t) (Set.Icc 0 T) p.2)
        (rectDomain T)) := propext isClassicalSpaceTimeC2_iff

private lemma partial1_derivWithin_eq_and_contDiffOn {s₁ s₂ : Set ℝ}
    (hs₁ : UniqueDiffOn ℝ s₁) (hs₂ : UniqueDiffOn ℝ s₂) {n : ℕ} {U : ℝ × ℝ → ℝ}
    (hU : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) U (s₁ ×ˢ s₂)) :
    (∀ p ∈ s₁ ×ˢ s₂,
      derivWithin (fun x ↦ U (x, p.2)) s₁ p.1 = fderivWithin ℝ U (s₁ ×ˢ s₂) p (1, 0)) ∧
      ContDiffOn ℝ (n : WithTop ℕ∞)
        (fun p ↦ fderivWithin ℝ U (s₁ ×ˢ s₂) p (1, 0)) (s₁ ×ˢ s₂) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hle : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_add_left 1 n
    have hU1 : DifferentiableOn ℝ U (s₁ ×ˢ s₂) := (hU.of_le hle).differentiableOn one_ne_zero
    have hf : HasFDerivWithinAt U (fderivWithin ℝ U (s₁ ×ˢ s₂) (p.1, p.2)) (s₁ ×ˢ s₂)
        ((fun x : ℝ ↦ (x, p.2)) p.1) := (hU1 (p.1, p.2) hp).hasFDerivWithinAt
    have hg : HasDerivWithinAt (fun x : ℝ ↦ (x, p.2)) (1, 0) s₁ p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
    have hst : MapsTo (fun x : ℝ ↦ (x, p.2)) s₁ (s₁ ×ˢ s₂) := fun x hx ↦ ⟨hx, hp.2⟩
    simpa [Function.comp_def] using
      (HasFDerivWithinAt.comp_hasDerivWithinAt p.1 hf hg hst).derivWithin (hs₁ p.1 hp.1)
  · exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hU.fderivWithin (hs₁.prod hs₂) (by exact_mod_cast le_rfl))

private lemma partial1_continuousOn_first_second {s₁ s₂ : Set ℝ}
    (hs₁ : UniqueDiffOn ℝ s₁) (hs₂ : UniqueDiffOn ℝ s₂) {U : ℝ × ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (s₁ ×ˢ s₂)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x ↦ U (x, p.2)) s₁ p.1) (s₁ ×ˢ s₂) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x ↦ U (x, p.2)) s₁ p.1)
        (s₁ ×ˢ s₂) := by
  obtain ⟨heq1, hC1⟩ := partial1_derivWithin_eq_and_contDiffOn (n := 1) hs₁ hs₂ hU
  obtain ⟨heq2, hC0⟩ := partial1_derivWithin_eq_and_contDiffOn (n := 0) hs₁ hs₂ hC1
  refine ⟨hC1.continuousOn.congr fun p hp ↦ heq1 p hp, hC0.continuousOn.congr fun p hp ↦ ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hcongr : Set.EqOn (derivWithin (fun x ↦ U (x, p.2)) s₁)
      (fun x ↦ fderivWithin ℝ U (s₁ ×ˢ s₂) (x, p.2) (1, 0)) s₁ :=
    fun x hx ↦ heq1 (x, p.2) ⟨hx, hp.2⟩
  rw [derivWithin_congr hcongr (hcongr hp.1)]; exact heq2 p hp

/-- Joint $C^2$ regularity on $D_T$ implies `IsClassicalSpaceTimeC2 T u` when $0 < T$. -/
theorem IsClassicalSpaceTimeC2.of_contDiffOn {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (rectDomain T)) :
    IsClassicalSpaceTimeC2 T u := by
  rw [rectDomain_def] at hu
  have hs1 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hsT : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hx := partial1_continuousOn_first_second hs1 hsT hu
  have hu_swap : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ u q.2 q.1) (Set.Icc 0 T ×ˢ Set.Icc 0 1) :=
    hu.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have ht := partial1_continuousOn_first_second hsT hs1 hu_swap
  have hswap : MapsTo Prod.swap (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := fun p hp ↦ ⟨hp.2, hp.1⟩
  rw [isClassicalSpaceTimeC2_iff, rectDomain_def]
  refine ⟨hu.continuousOn,
    fun t ht' ↦ hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx' ↦ ⟨hx', ht'⟩,
    fun x hx' ↦ hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ ht' ↦ ⟨hx', ht'⟩,
    hx.1, hx.2,
    (ht.1.comp continuous_swap.continuousOn hswap).congr fun _ _ ↦ rfl,
    (ht.2.comp continuous_swap.continuousOn hswap).congr fun _ _ ↦ rfl⟩

/-- Global $C^2$ regularity on $\mathbb{R}^2$ implies `IsClassicalSpaceTimeC2 T u` for $0 < T$. -/
theorem IsClassicalSpaceTimeC2.of_contDiff {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) : IsClassicalSpaceTimeC2 T u :=
  IsClassicalSpaceTimeC2.of_contDiffOn hT hu.contDiffOn

/-- Classical solution `(u, a)` of the nonlocal inverse boundary value problem. -/
def IsClassicalSolution (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) (a : ℝ → ℝ) : Prop :=
  IsClassicalSpaceTimeC2 T u ∧ ContinuousOn a (Set.Icc 0 T) ∧
    (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t -
        iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc 0 1) x = a t * u x t + f x t) ∧
    (∀ x ∈ Set.Icc 0 1, u x 0 + δ₁ * u x T = φ x ∧
      derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 +
        δ₂ * derivWithin (fun t ↦ u x t) (Set.Icc 0 T) T = ψ x) ∧
    (∀ t ∈ Set.Icc 0 T, u 0 t = β * u 1 t) ∧
    (∀ t ∈ Set.Icc 0 T, ∫ x in (0 : ℝ)..1, u x t = 0) ∧
    (∀ t ∈ Set.Icc 0 T, u (1 / 2) t = h t)

@[simp] theorem isClassicalSolution_iff {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f u : ℝ → ℝ → ℝ}
    {a : ℝ → ℝ} : IsClassicalSolution T δ₁ δ₂ β φ ψ h f u a ↔ IsClassicalSpaceTimeC2 T u ∧
      ContinuousOn a (Set.Icc 0 T) ∧
      (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t -
          iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc 0 1) x = a t * u x t + f x t) ∧
      (∀ x ∈ Set.Icc 0 1, u x 0 + δ₁ * u x T = φ x ∧
        derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 +
          δ₂ * derivWithin (fun t ↦ u x t) (Set.Icc 0 T) T = ψ x) ∧
      (∀ t ∈ Set.Icc 0 T, u 0 t = β * u 1 t) ∧
      (∀ t ∈ Set.Icc 0 T, ∫ x in (0 : ℝ)..1, u x t = 0) ∧
      (∀ t ∈ Set.Icc 0 T, u (1 / 2) t = h t) := by rfl

theorem isClassicalSolution_def (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) (a : ℝ → ℝ) :
    IsClassicalSolution T δ₁ δ₂ β φ ψ h f u a = (IsClassicalSpaceTimeC2 T u ∧
      ContinuousOn a (Set.Icc 0 T) ∧
      (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t -
          iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc 0 1) x = a t * u x t + f x t) ∧
      (∀ x ∈ Set.Icc 0 1, u x 0 + δ₁ * u x T = φ x ∧
        derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 +
          δ₂ * derivWithin (fun t ↦ u x t) (Set.Icc 0 T) T = ψ x) ∧
      (∀ t ∈ Set.Icc 0 T, u 0 t = β * u 1 t) ∧
      (∀ t ∈ Set.Icc 0 T, ∫ x in (0 : ℝ)..1, u x t = 0) ∧
      (∀ t ∈ Set.Icc 0 T, u (1 / 2) t = h t)) := propext isClassicalSolution_iff

/-- Classical solution `(u, a)` of the auxiliary inverse boundary value problem. -/
def IsAuxiliarySolution (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) (a : ℝ → ℝ) : Prop :=
  IsClassicalSpaceTimeC2 T u ∧ ContinuousOn a (Set.Icc 0 T) ∧
    (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t -
        iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc 0 1) x = a t * u x t + f x t) ∧
    (∀ x ∈ Set.Icc 0 1, u x 0 + δ₁ * u x T = φ x ∧
      derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 +
        δ₂ * derivWithin (fun t ↦ u x t) (Set.Icc 0 T) T = ψ x) ∧
    (∀ t ∈ Set.Icc 0 T, u 0 t = β * u 1 t) ∧
    (∀ t ∈ Set.Icc 0 T,
      derivWithin (fun x ↦ u x t) (Set.Icc 0 1) 0 =
        derivWithin (fun x ↦ u x t) (Set.Icc 0 1) 1) ∧
    (∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 2 h (Set.Icc 0 T) t -
        iteratedDerivWithin 2 (fun x ↦ u x t) (Set.Icc 0 1) (1 / 2) = a t * h t + f (1 / 2) t)

@[simp] theorem isAuxiliarySolution_iff {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f u : ℝ → ℝ → ℝ}
    {a : ℝ → ℝ} : IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f u a ↔ IsClassicalSpaceTimeC2 T u ∧
      ContinuousOn a (Set.Icc 0 T) ∧
      (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t -
          iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc 0 1) x = a t * u x t + f x t) ∧
      (∀ x ∈ Set.Icc 0 1, u x 0 + δ₁ * u x T = φ x ∧
        derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 +
          δ₂ * derivWithin (fun t ↦ u x t) (Set.Icc 0 T) T = ψ x) ∧
      (∀ t ∈ Set.Icc 0 T, u 0 t = β * u 1 t) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin (fun x ↦ u x t) (Set.Icc 0 1) 0 =
          derivWithin (fun x ↦ u x t) (Set.Icc 0 1) 1) ∧
      (∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 h (Set.Icc 0 T) t -
          iteratedDerivWithin 2 (fun x ↦ u x t) (Set.Icc 0 1) (1 / 2) =
          a t * h t + f (1 / 2) t) := by rfl

theorem isAuxiliarySolution_def (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) (a : ℝ → ℝ) :
    IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f u a = (IsClassicalSpaceTimeC2 T u ∧
      ContinuousOn a (Set.Icc 0 T) ∧
      (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t -
          iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc 0 1) x = a t * u x t + f x t) ∧
      (∀ x ∈ Set.Icc 0 1, u x 0 + δ₁ * u x T = φ x ∧
        derivWithin (fun t ↦ u x t) (Set.Icc 0 T) 0 +
          δ₂ * derivWithin (fun t ↦ u x t) (Set.Icc 0 T) T = ψ x) ∧
      (∀ t ∈ Set.Icc 0 T, u 0 t = β * u 1 t) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin (fun x ↦ u x t) (Set.Icc 0 1) 0 =
          derivWithin (fun x ↦ u x t) (Set.Icc 0 1) 1) ∧
      (∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 h (Set.Icc 0 T) t -
          iteratedDerivWithin 2 (fun x ↦ u x t) (Set.Icc 0 1) (1 / 2) =
          a t * h t + f (1 / 2) t)) := propext isAuxiliarySolution_iff

/-! ### 3. Regularity Conditions $C_1$–$C_5$ and Compatibility Conditions -/

/-- Strict nonlocal weight condition $C_1$: $\delta_1, \delta_2 \ge 0$ and
$\delta_1 + \delta_2 < 1 + \delta_1\delta_2$. -/
def CondC1 (δ₁ δ₂ : ℝ) : Prop := 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ < 1 + δ₁ * δ₂
theorem condC1_def (δ₁ δ₂ : ℝ) :
    CondC1 δ₁ δ₂ = (0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ < 1 + δ₁ * δ₂) := by rfl
@[simp, grind =] theorem condC1_iff {δ₁ δ₂ : ℝ} :
    CondC1 δ₁ δ₂ ↔ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ < 1 + δ₁ * δ₂ := by rfl

/-- Weak nonlocal weight condition $C_1^{\mathrm{weak}}$ with $\delta_1 + \delta_2 \le
1 + \delta_1\delta_2$. -/
def CondC1Weak (δ₁ δ₂ : ℝ) : Prop := 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ ≤ 1 + δ₁ * δ₂
theorem condC1Weak_def (δ₁ δ₂ : ℝ) :
    CondC1Weak δ₁ δ₂ = (0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ ≤ 1 + δ₁ * δ₂) := by rfl
@[simp, grind =] theorem condC1Weak_iff {δ₁ δ₂ : ℝ} :
    CondC1Weak δ₁ δ₂ ↔ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ ≤ 1 + δ₁ * δ₂ := by rfl

theorem CondC1.toWeak {δ₁ δ₂ : ℝ} (h : CondC1 δ₁ δ₂) : CondC1Weak δ₁ δ₂ := by
  rw [condC1_iff] at h; exact ⟨h.1, h.2.1, h.2.2.le⟩

theorem CondC1.one_sub_add_mul_pos {δ₁ δ₂ : ℝ} (h : CondC1 δ₁ δ₂) :
    0 < 1 - (δ₁ + δ₂) + δ₁ * δ₂ := by rw [condC1_iff] at h; linarith [h.2.2]

private lemma ac_iteratedDerivWithin_of_contDiffOn {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g (Set.Icc 0 1)) :
    AbsolutelyContinuousOnInterval (iteratedDerivWithin m g (Set.Icc 0 1)) 0 1 := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hC1 : ContDiffOn ℝ (1 : ℕ) (iteratedDerivWithin m g (Set.Icc 0 1)) (uIcc 0 1) := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
      · rw [iteratedDerivWithin_zero]
        exact hg.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_succ m) hs
      · rw [iteratedDerivWithin_one, ← iteratedDerivWithin_succ]
        exact hg.continuousOn_iteratedDerivWithin (by exact_mod_cast le_rfl) hs
    · rw [show r = 0 by omega, iteratedDerivWithin_zero]
      exact hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self m) hs
  exact hC1.absolutelyContinuousOnInterval

private lemma derivWithin_Icc_eq_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : derivWithin g (Set.Icc 0 1) x = deriv g x := by
  rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hg.contDiffAt hx

/-- Condition $C_2$ on $\varphi$: $\varphi \in C^2[0, 1]$ with absolutely continuous $\varphi''$
and $\varphi''' \in L^2(0, 1)$, satisfying $\varphi(0) = \beta \varphi(1)$,
$\varphi'(0) = \varphi'(1)$, and $\varphi''(0) = \beta \varphi''(1)$. -/
def CondC2 (β : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Set.Icc 0 1) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 2 φ (Set.Icc 0 1)) 0 1 ∧
    MemLp (iteratedDerivWithin 3 φ (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)) ∧
    φ 0 = β * φ 1 ∧ derivWithin φ (Set.Icc 0 1) 0 = derivWithin φ (Set.Icc 0 1) 1 ∧
    iteratedDerivWithin 2 φ (Set.Icc 0 1) 0 = β * iteratedDerivWithin 2 φ (Set.Icc 0 1) 1

@[simp] theorem condC2_iff {β : ℝ} {φ : ℝ → ℝ} :
    CondC2 β φ ↔ ContDiffOn ℝ 2 φ (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin 2 φ (Set.Icc 0 1)) 0 1 ∧
      MemLp (iteratedDerivWithin 3 φ (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)) ∧
      φ 0 = β * φ 1 ∧ derivWithin φ (Set.Icc 0 1) 0 = derivWithin φ (Set.Icc 0 1) 1 ∧
      iteratedDerivWithin 2 φ (Set.Icc 0 1) 0 =
        β * iteratedDerivWithin 2 φ (Set.Icc 0 1) 1 := by rfl

theorem condC2_def (β : ℝ) (φ : ℝ → ℝ) :
    CondC2 β φ = (ContDiffOn ℝ 2 φ (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin 2 φ (Set.Icc 0 1)) 0 1 ∧
      MemLp (iteratedDerivWithin 3 φ (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)) ∧
      φ 0 = β * φ 1 ∧ derivWithin φ (Set.Icc 0 1) 0 = derivWithin φ (Set.Icc 0 1) 1 ∧
      iteratedDerivWithin 2 φ (Set.Icc 0 1) 0 =
        β * iteratedDerivWithin 2 φ (Set.Icc 0 1) 1) := propext condC2_iff

theorem CondC2.of_contDiffOn {β : ℝ} {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (Set.Icc 0 1))
    (hb0 : φ 0 = β * φ 1) (hb1 : derivWithin φ (Set.Icc 0 1) 0 = derivWithin φ (Set.Icc 0 1) 1)
    (hb2 : iteratedDerivWithin 2 φ (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin 2 φ (Set.Icc 0 1) 1) : CondC2 β φ :=
  condC2_iff.mpr ⟨hφ.of_le (by norm_num), ac_iteratedDerivWithin_of_contDiffOn (m := 2) hφ,
    (hφ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
      ).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2,
    hb0, hb1, hb2⟩

theorem CondC2.of_contDiff {β : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hb0 : φ 0 = β * φ 1) (hb1 : deriv φ 0 = deriv φ 1)
    (hb2 : iteratedDeriv 2 φ 0 = β * iteratedDeriv 2 φ 1) : CondC2 β φ := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  refine CondC2.of_contDiffOn hφ.contDiffOn hb0 ?_ ?_
  · rw [derivWithin_Icc_eq_deriv h1 ⟨le_rfl, zero_le_one⟩,
      derivWithin_Icc_eq_deriv h1 ⟨zero_le_one, le_rfl⟩, hb1]
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs h2.contDiffAt ⟨le_rfl, zero_le_one⟩,
      iteratedDerivWithin_eq_iteratedDeriv hs h2.contDiffAt ⟨zero_le_one, le_rfl⟩, hb2]

/-- Condition $C_3$ on $\psi$: $\psi \in C^1[0, 1]$ with absolutely continuous $\psi'$ and
$\psi'' \in L^2(0, 1)$, satisfying $\psi(0) = \beta \psi(1)$ and $\psi'(0) = \psi'(1)$. -/
def CondC3 (β : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ψ (Set.Icc 0 1) ∧
    AbsolutelyContinuousOnInterval (derivWithin ψ (Set.Icc 0 1)) 0 1 ∧
    MemLp (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)) ∧
    ψ 0 = β * ψ 1 ∧ derivWithin ψ (Set.Icc 0 1) 0 = derivWithin ψ (Set.Icc 0 1) 1

@[simp] theorem condC3_iff {β : ℝ} {ψ : ℝ → ℝ} :
    CondC3 β ψ ↔ ContDiffOn ℝ 1 ψ (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (derivWithin ψ (Set.Icc 0 1)) 0 1 ∧
      MemLp (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)) ∧
      ψ 0 = β * ψ 1 ∧ derivWithin ψ (Set.Icc 0 1) 0 = derivWithin ψ (Set.Icc 0 1) 1 := by rfl

theorem condC3_def (β : ℝ) (ψ : ℝ → ℝ) :
    CondC3 β ψ = (ContDiffOn ℝ 1 ψ (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval (derivWithin ψ (Set.Icc 0 1)) 0 1 ∧
      MemLp (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)) ∧
      ψ 0 = β * ψ 1 ∧ derivWithin ψ (Set.Icc 0 1) 0 = derivWithin ψ (Set.Icc 0 1) 1) :=
  propext condC3_iff

theorem CondC3.of_contDiffOn {β : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Set.Icc 0 1))
    (hb0 : ψ 0 = β * ψ 1)
    (hb1 : derivWithin ψ (Set.Icc 0 1) 0 = derivWithin ψ (Set.Icc 0 1) 1) : CondC3 β ψ :=
  condC3_iff.mpr ⟨hψ.of_le (by norm_num),
    by simpa only [iteratedDerivWithin_one] using
      ac_iteratedDerivWithin_of_contDiffOn (m := 1) hψ,
    (hψ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
      ).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2,
    hb0, hb1⟩

theorem CondC3.of_contDiff {β : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hb0 : ψ 0 = β * ψ 1) (hb1 : deriv ψ 0 = deriv ψ 1) : CondC3 β ψ := by
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  refine CondC3.of_contDiffOn hψ.contDiffOn hb0 ?_
  rw [derivWithin_Icc_eq_deriv h1 ⟨le_rfl, zero_le_one⟩,
    derivWithin_Icc_eq_deriv h1 ⟨zero_le_one, le_rfl⟩, hb1]

/-- Condition $C_4$ on $f$: $f, f_x \in C(D_T)$, $x \mapsto f_x(x, t)$ is absolutely continuous
on $[0, 1]$ for a.e. $t \in [0, T]$, $f_{xx} \in L^2(D_T)$, and $f(0, t) = \beta f(1, t)$,
$f_x(0, t) = f_x(1, t)$ for all $t \in [0, T]$. -/
def CondC4 (T β : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (rectDomain T) ∧
    (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Set.Icc 0 1)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)
      (rectDomain T) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      AbsolutelyContinuousOnInterval (derivWithin (fun x ↦ f x t) (Set.Icc 0 1)) 0 1) ∧
    MemLp (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) 2
      (volume.restrict (rectDomain T)) ∧
    ∀ t ∈ Set.Icc 0 T, f 0 t = β * f 1 t ∧
      derivWithin (fun x ↦ f x t) (Set.Icc 0 1) 0 = derivWithin (fun x ↦ f x t) (Set.Icc 0 1) 1

@[simp] theorem condC4_iff {T β : ℝ} {f : ℝ → ℝ → ℝ} :
    CondC4 T β f ↔ ContinuousOn (Function.uncurry f) (rectDomain T) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Set.Icc 0 1)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)
        (rectDomain T) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        AbsolutelyContinuousOnInterval (derivWithin (fun x ↦ f x t) (Set.Icc 0 1)) 0 1) ∧
      MemLp (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) 2
        (volume.restrict (rectDomain T)) ∧
      ∀ t ∈ Set.Icc 0 T, f 0 t = β * f 1 t ∧
        derivWithin (fun x ↦ f x t) (Set.Icc 0 1) 0 =
          derivWithin (fun x ↦ f x t) (Set.Icc 0 1) 1 := by rfl

theorem condC4_def (T β : ℝ) (f : ℝ → ℝ → ℝ) :
    CondC4 T β f = (ContinuousOn (Function.uncurry f) (rectDomain T) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Set.Icc 0 1)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)
        (rectDomain T) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        AbsolutelyContinuousOnInterval (derivWithin (fun x ↦ f x t) (Set.Icc 0 1)) 0 1) ∧
      MemLp (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) 2
        (volume.restrict (rectDomain T)) ∧
      ∀ t ∈ Set.Icc 0 T, f 0 t = β * f 1 t ∧
        derivWithin (fun x ↦ f x t) (Set.Icc 0 1) 0 =
          derivWithin (fun x ↦ f x t) (Set.Icc 0 1) 1) := propext condC4_iff

theorem CondC4.of_contDiffOn {T β : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (rectDomain T))
    (hb : ∀ t ∈ Set.Icc 0 T, f 0 t = β * f 1 t ∧
      derivWithin (fun x ↦ f x t) (Set.Icc 0 1) 0 =
        derivWithin (fun x ↦ f x t) (Set.Icc 0 1) 1) : CondC4 T β f := by
  have hc2 := isClassicalSpaceTimeC2_iff.mp (IsClassicalSpaceTimeC2.of_contDiffOn hT hf)
  refine condC4_iff.mpr ⟨hc2.1, fun t ht ↦ (hc2.2.1 t ht).of_le (by norm_num), hc2.2.2.2.1,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_,
    hc2.2.2.2.2.1.memLp_restrict_of_subset_isCompact (isCompact_rectDomain T)
      (measurableSet_rectDomain T) Subset.rfl 2, hb⟩
  simpa only [iteratedDerivWithin_one] using
    ac_iteratedDerivWithin_of_contDiffOn (m := 1) (hc2.2.1 t ht)

theorem CondC4.of_contDiff {T β : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hb : ∀ t ∈ Set.Icc 0 T,
      f 0 t = β * f 1 t ∧ deriv (fun x ↦ f x t) 0 = deriv (fun x ↦ f x t) 1) :
    CondC4 T β f := by
  refine CondC4.of_contDiffOn hT hf.contDiffOn fun t ht ↦ ⟨(hb t ht).1, ?_⟩
  have h1 : ContDiff ℝ 1 (fun x ↦ f x t) :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  rw [derivWithin_Icc_eq_deriv h1 ⟨le_rfl, zero_le_one⟩,
    derivWithin_Icc_eq_deriv h1 ⟨zero_le_one, le_rfl⟩, (hb t ht).2]

/-- Condition $C_5$ on $h$: $h \in C^2[0, T]$ and $h(t) \ne 0$ for all $t \in [0, T]$. -/
def CondC5 (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 h (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, h t ≠ 0
theorem condC5_def (T : ℝ) (h : ℝ → ℝ) :
    CondC5 T h = (ContDiffOn ℝ 2 h (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, h t ≠ 0) := by rfl
@[simp, grind =] theorem condC5_iff {T : ℝ} {h : ℝ → ℝ} :
    CondC5 T h ↔ ContDiffOn ℝ 2 h (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, h t ≠ 0 := by rfl

theorem CondC5.of_contDiff {T : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hne : ∀ t ∈ Set.Icc 0 T, h t ≠ 0) : CondC5 T h := condC5_iff.mpr ⟨hh.contDiffOn, hne⟩

/-- Compatibility and zero-mean hypotheses connecting $f, \varphi, \psi, h$. -/
def CompatibilityConditions (T δ₁ δ₂ : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∫ x in (0 : ℝ)..1, f x t = 0) ∧
    (∫ x in (0 : ℝ)..1, φ x = 0) ∧ (∫ x in (0 : ℝ)..1, ψ x = 0) ∧
    h 0 + δ₁ * h T = φ (1 / 2) ∧
    derivWithin h (Set.Icc 0 T) 0 + δ₂ * derivWithin h (Set.Icc 0 T) T = ψ (1 / 2)

@[simp] theorem compatibilityConditions_iff {T δ₁ δ₂ : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ} :
    CompatibilityConditions T δ₁ δ₂ φ ψ h f ↔
      (∀ t ∈ Set.Icc 0 T, ∫ x in (0 : ℝ)..1, f x t = 0) ∧
        (∫ x in (0 : ℝ)..1, φ x = 0) ∧ (∫ x in (0 : ℝ)..1, ψ x = 0) ∧
        h 0 + δ₁ * h T = φ (1 / 2) ∧
        derivWithin h (Set.Icc 0 T) 0 + δ₂ * derivWithin h (Set.Icc 0 T) T = ψ (1 / 2) := by rfl

theorem compatibilityConditions_def (T δ₁ δ₂ : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    CompatibilityConditions T δ₁ δ₂ φ ψ h f =
      ((∀ t ∈ Set.Icc 0 T, ∫ x in (0 : ℝ)..1, f x t = 0) ∧
        (∫ x in (0 : ℝ)..1, φ x = 0) ∧ (∫ x in (0 : ℝ)..1, ψ x = 0) ∧
        h 0 + δ₁ * h T = φ (1 / 2) ∧
        derivWithin h (Set.Icc 0 T) 0 + δ₂ * derivWithin h (Set.Icc 0 T) T = ψ (1 / 2)) :=
  propext compatibilityConditions_iff

/-! ### 4. Green's Functions, Norms, and Contraction Constants -/

/-- The zero-mode temporal Green's function $G_0(t, \tau)$. -/
noncomputable def greenZero (δ₁ δ₂ T t τ : ℝ) : ℝ :=
  if t ≤ τ then -(δ₂ * t + δ₁ * (T - τ) + δ₁ * δ₂ * (t - τ)) / ((1 + δ₁) * (1 + δ₂))
  else -(δ₂ * t + δ₁ * (T - τ) - (1 + δ₁ + δ₂) * (t - τ)) / ((1 + δ₁) * (1 + δ₂))

theorem greenZero_def (δ₁ δ₂ T t τ : ℝ) : greenZero δ₁ δ₂ T t τ =
    if t ≤ τ then -(δ₂ * t + δ₁ * (T - τ) + δ₁ * δ₂ * (t - τ)) / ((1 + δ₁) * (1 + δ₂))
    else -(δ₂ * t + δ₁ * (T - τ) - (1 + δ₁ + δ₂) * (t - τ)) / ((1 + δ₁) * (1 + δ₂)) := by rfl

@[simp] theorem greenZero_of_le (δ₁ δ₂ T : ℝ) {t τ : ℝ} (h : t ≤ τ) :
    greenZero δ₁ δ₂ T t τ =
      -(δ₂ * t + δ₁ * (T - τ) + δ₁ * δ₂ * (t - τ)) / ((1 + δ₁) * (1 + δ₂)) := by
  rw [greenZero_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

@[simp] theorem greenZero_of_lt (δ₁ δ₂ T : ℝ) {t τ : ℝ} (h : τ < t) :
    greenZero δ₁ δ₂ T t τ =
      -(δ₂ * t + δ₁ * (T - τ) - (1 + δ₁ + δ₂) * (t - τ)) / ((1 + δ₁) * (1 + δ₂)) := by
  rw [greenZero_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)

/-- Characteristic modal denominator
$\rho_{k+1}(T) = 1 + (\delta_1 + \delta_2)\cos(\lambda_{k+1} T) + \delta_1\delta_2$. -/
noncomputable def rhoMode (δ₁ δ₂ T : ℝ) (k : ℕ) : ℝ :=
  1 + (δ₁ + δ₂) * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * T) + δ₁ * δ₂
theorem rhoMode_def (δ₁ δ₂ T : ℝ) (k : ℕ) : rhoMode δ₁ δ₂ T k =
    1 + (δ₁ + δ₂) * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * T) + δ₁ * δ₂ := by rfl
@[simp, grind =] theorem rhoMode_apply (δ₁ δ₂ T : ℝ) (k : ℕ) : rhoMode δ₁ δ₂ T k =
    1 + (δ₁ + δ₂) * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * T) + δ₁ * δ₂ := by rfl

/-- The $(k + 1)$-th modal temporal Green's function $G_{k+1}(t, \tau)$. -/
noncomputable def greenMode (δ₁ δ₂ T : ℝ) (k : ℕ) (t τ : ℝ) : ℝ :=
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let base := -(1 / (rhoMode δ₁ δ₂ T k * lam)) *
    (δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * t) +
      δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * t) + δ₁ * δ₂ * Real.sin (lam * (t - τ)))
  if t ≤ τ then base else base + (1 / lam) * Real.sin (lam * (t - τ))

theorem greenMode_def (δ₁ δ₂ T : ℝ) (k : ℕ) (t τ : ℝ) :
    greenMode δ₁ δ₂ T k t τ = (let lam := Fourier.samarskiiIonkinFreq (k + 1)
      let base := -(1 / (rhoMode δ₁ δ₂ T k * lam)) *
        (δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * t) +
          δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * t) +
          δ₁ * δ₂ * Real.sin (lam * (t - τ)))
      if t ≤ τ then base else base + (1 / lam) * Real.sin (lam * (t - τ))) := by rfl

theorem greenMode_of_le (δ₁ δ₂ T : ℝ) (k : ℕ) {t τ : ℝ} (h : t ≤ τ) :
    greenMode δ₁ δ₂ T k t τ =
      -(1 / (rhoMode δ₁ δ₂ T k * Fourier.samarskiiIonkinFreq (k + 1))) *
        (δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)) *
            Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)) *
            Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₁ * δ₂ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (t - τ))) := by
  rw [greenMode_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

theorem greenMode_of_lt (δ₁ δ₂ T : ℝ) (k : ℕ) {t τ : ℝ} (h : τ < t) :
    greenMode δ₁ δ₂ T k t τ =
      -(1 / (rhoMode δ₁ δ₂ T k * Fourier.samarskiiIonkinFreq (k + 1))) *
        (δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)) *
            Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)) *
            Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₁ * δ₂ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (t - τ))) +
        (1 / Fourier.samarskiiIonkinFreq (k + 1)) *
          Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (t - τ)) := by
  rw [greenMode_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)

/-- Uniform upper bound $\rho = 1 / (1 - (\delta_1 + \delta_2) + \delta_1\delta_2)$. -/
noncomputable def rhoBound (δ₁ δ₂ : ℝ) : ℝ := 1 / (1 - (δ₁ + δ₂) + δ₁ * δ₂)
theorem rhoBound_def (δ₁ δ₂ : ℝ) : rhoBound δ₁ δ₂ = 1 / (1 - (δ₁ + δ₂) + δ₁ * δ₂) := by rfl
@[simp, grind =] theorem rhoBound_apply (δ₁ δ₂ : ℝ) :
    rhoBound δ₁ δ₂ = 1 / (1 - (δ₁ + δ₂) + δ₁ * δ₂) := by rfl

theorem rhoBound_pos {δ₁ δ₂ : ℝ} (hc1 : CondC1 δ₁ δ₂) : 0 < rhoBound δ₁ δ₂ := by
  rw [rhoBound_def]; exact one_div_pos.mpr hc1.one_sub_add_mul_pos

theorem rhoMode_ge_one_sub {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (T : ℝ) (k : ℕ) :
    1 - (δ₁ + δ₂) + δ₁ * δ₂ ≤ rhoMode δ₁ δ₂ T k := by
  rw [rhoMode_def]
  nlinarith [Real.neg_one_le_cos (Fourier.samarskiiIonkinFreq (k + 1) * T), add_nonneg hδ₁ hδ₂]

theorem rhoMode_pos {δ₁ δ₂ : ℝ} (hc1 : CondC1 δ₁ δ₂) (T : ℝ) (k : ℕ) : 0 < rhoMode δ₁ δ₂ T k :=
  lt_of_lt_of_le hc1.one_sub_add_mul_pos
    (rhoMode_ge_one_sub (condC1_iff.mp hc1).1 (condC1_iff.mp hc1).2.1 T k)

theorem rhoMode_ne_zero {δ₁ δ₂ : ℝ} (hc1 : CondC1 δ₁ δ₂) (T : ℝ) (k : ℕ) :
    rhoMode δ₁ δ₂ T k ≠ 0 := (rhoMode_pos hc1 T k).ne'

theorem inv_rhoMode_le_rhoBound {δ₁ δ₂ : ℝ} (hc1 : CondC1 δ₁ δ₂) (T : ℝ) (k : ℕ) :
    1 / rhoMode δ₁ δ₂ T k ≤ rhoBound δ₁ δ₂ := by
  rw [rhoBound_def]; exact one_div_le_one_div_of_le hc1.one_sub_add_mul_pos
    (rhoMode_ge_one_sub (condC1_iff.mp hc1).1 (condC1_iff.mp hc1).2.1 T k)

/-- First coupled even-mode Green constant $\rho_1(\delta_1, \delta_2, T)$. -/
noncomputable def rhoOne (δ₁ δ₂ T : ℝ) : ℝ :=
  rhoBound δ₁ δ₂ ^ 2 * (δ₁ * (δ₂ / 2 + T / 2) + δ₂ * (1 / 2 + T / 2 + δ₂ * (1 / 4 + T / 2)) +
    δ₁ * δ₂ * (1 / 2 + T / 2 + δ₂ * (1 / 2 + T / 2))) + T / 2 + δ₂ * (1 / 2 + T / 2)
theorem rhoOne_def (δ₁ δ₂ T : ℝ) : rhoOne δ₁ δ₂ T =
    rhoBound δ₁ δ₂ ^ 2 * (δ₁ * (δ₂ / 2 + T / 2) + δ₂ * (1 / 2 + T / 2 + δ₂ * (1 / 4 + T / 2)) +
      δ₁ * δ₂ * (1 / 2 + T / 2 + δ₂ * (1 / 2 + T / 2))) + T / 2 + δ₂ * (1 / 2 + T / 2) := by rfl

/-- Second coupled even-mode Green constant $\rho_2(\delta_1, \delta_2, T)$. -/
noncomputable def rhoTwo (δ₁ δ₂ T : ℝ) : ℝ :=
  rhoBound δ₁ δ₂ ^ 2 * (δ₁ * (1 / 2 + T / 2) + δ₁ * (1 / 4 + T / 2) + δ₂ * (δ₁ / 2 + T / 2) +
    δ₁ * δ₂ * (1 / 2 + T / 2 + δ₁ * (1 / 2 + T / 2))) + 1 / 2 + T / 2 + δ₁ * (1 / 2 + T / 2)
theorem rhoTwo_def (δ₁ δ₂ T : ℝ) : rhoTwo δ₁ δ₂ T =
    rhoBound δ₁ δ₂ ^ 2 * (δ₁ * (1 / 2 + T / 2) + δ₁ * (1 / 4 + T / 2) + δ₂ * (δ₁ / 2 + T / 2) +
      δ₁ * δ₂ * (1 / 2 + T / 2 + δ₁ * (1 / 2 + T / 2))) + 1 / 2 + T / 2 +
      δ₁ * (1 / 2 + T / 2) := by rfl

theorem rhoOne_nonneg {δ₁ δ₂ T : ℝ} (hT : 0 ≤ T) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    0 ≤ rhoOne δ₁ δ₂ T := by rw [rhoOne_def]; positivity

theorem rhoTwo_nonneg {δ₁ δ₂ T : ℝ} (hT : 0 ≤ T) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    0 ≤ rhoTwo δ₁ δ₂ T := by rw [rhoTwo_def]; positivity

/-- Supremum norm $\sup_{t \in [0, T]} |g(t)|$ of a real function on $[0, T]$. -/
noncomputable def supNormIcc (T : ℝ) (g : ℝ → ℝ) : ℝ := sSup ((fun t ↦ |g t|) '' Set.Icc 0 T)
theorem supNormIcc_def (T : ℝ) (g : ℝ → ℝ) :
    supNormIcc T g = sSup ((fun t ↦ |g t|) '' Set.Icc 0 T) := by rfl

theorem supNormIcc_congr {T : ℝ} {g₁ g₂ : ℝ → ℝ} (h : Set.EqOn g₁ g₂ (Set.Icc 0 T)) :
    supNormIcc T g₁ = supNormIcc T g₂ := by
  rw [supNormIcc_def, supNormIcc_def]
  exact congrArg sSup (Set.image_congr fun t ht ↦ congrArg abs (h ht))

theorem supNormIcc_nonneg (T : ℝ) (g : ℝ → ℝ) : 0 ≤ supNormIcc T g := by
  rw [supNormIcc_def]; exact Real.sSup_nonneg fun _ ⟨t, _, hxt⟩ ↦ hxt ▸ abs_nonneg (g t)

theorem abs_le_supNormIcc {T : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |g t| ≤ supNormIcc T g := by
  rw [supNormIcc_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove ⟨t, ht, rfl⟩

theorem supNormIcc_le_iff {T M : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) (hM : 0 ≤ M) :
    supNormIcc T g ≤ M ↔ ∀ t ∈ Set.Icc 0 T, |g t| ≤ M := by
  refine ⟨fun hle t ht ↦ (abs_le_supNormIcc hg ht).trans hle, fun h ↦ ?_⟩
  rw [supNormIcc_def]; exact Real.sSup_le (fun _ ⟨t, ht, hxt⟩ ↦ hxt ▸ h t ht) hM

/-- $L^2(0, 1)$ seminorm of a real function on $[0, 1]$. -/
noncomputable def l2NormUnit (g : ℝ → ℝ) : ℝ :=
  (eLpNorm g 2 (volume.restrict (Set.Icc 0 1))).toReal
theorem l2NormUnit_def (g : ℝ → ℝ) :
    l2NormUnit g = (eLpNorm g 2 (volume.restrict (Set.Icc 0 1))).toReal := by rfl
theorem l2NormUnit_nonneg (g : ℝ → ℝ) : 0 ≤ l2NormUnit g := by
  rw [l2NormUnit_def]; exact ENNReal.toReal_nonneg

theorem l2NormUnit_congr {g₁ g₂ : ℝ → ℝ} (h : Set.EqOn g₁ g₂ (Set.Icc 0 1)) :
    l2NormUnit g₁ = l2NormUnit g₂ := by
  rw [l2NormUnit_def, l2NormUnit_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    (ae_restrict_iff' measurableSet_Icc |>.mpr (Filter.Eventually.of_forall h)))

theorem l2NormUnit_eq_sqrt_integral_sq {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc 0 1))) :
    l2NormUnit g = Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
  rw [l2NormUnit_def, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hg]
  have hnn : 0 ≤ (∫ a in Set.Icc (0 : ℝ) 1, ‖g a‖ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnn]
  rw [← one_div, ← Real.sqrt_eq_rpow, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  congr 2 with x; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- $L^2(D_T)$ seminorm of a real function on $D_T = [0, 1] \times [0, T]$. -/
noncomputable def l2NormRect (T : ℝ) (F : ℝ × ℝ → ℝ) : ℝ :=
  (eLpNorm F 2 (volume.restrict (rectDomain T))).toReal
theorem l2NormRect_def (T : ℝ) (F : ℝ × ℝ → ℝ) :
    l2NormRect T F = (eLpNorm F 2 (volume.restrict (rectDomain T))).toReal := by rfl
theorem l2NormRect_nonneg (T : ℝ) (F : ℝ × ℝ → ℝ) : 0 ≤ l2NormRect T F := by
  rw [l2NormRect_def]; exact ENNReal.toReal_nonneg

theorem l2NormRect_congr {T : ℝ} {F₁ F₂ : ℝ × ℝ → ℝ} (h : Set.EqOn F₁ F₂ (rectDomain T)) :
    l2NormRect T F₁ = l2NormRect T F₂ := by
  rw [l2NormRect_def, l2NormRect_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    (ae_restrict_iff' (measurableSet_rectDomain T) |>.mpr (Filter.Eventually.of_forall h)))

/-- Zero-mode inhomogeneous bound constant $A_1(T)$ including the $+\delta_1\delta_2$ term. -/
noncomputable def constA1 (T δ₁ δ₂ : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  2 / (1 + δ₁) * l2NormUnit φ + 2 * T / (1 + δ₂) * l2NormUnit ψ +
    2 * (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T * Real.sqrt T *
      l2NormRect T (Function.uncurry f)
theorem constA1_def (T δ₁ δ₂ : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA1 T δ₁ δ₂ φ ψ f = 2 / (1 + δ₁) * l2NormUnit φ + 2 * T / (1 + δ₂) * l2NormUnit ψ +
      2 * (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T * Real.sqrt T *
        l2NormRect T (Function.uncurry f) := by rfl

/-- Zero-mode quadratic contraction constant $B_1(T)$ including the $+\delta_1\delta_2$ term. -/
noncomputable def constB1 (T δ₁ δ₂ : ℝ) : ℝ :=
  (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T ^ 2
theorem constB1_def (T δ₁ δ₂ : ℝ) :
    constB1 T δ₁ δ₂ = (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T ^ 2 := by rfl

/-- Printed zero-mode constant $A_1^{\mathrm{paper}}(T)$ omitting $+\delta_1\delta_2$. -/
noncomputable def constA1Paper (T δ₁ δ₂ : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  2 / (1 + δ₁) * l2NormUnit φ + 2 * T / (1 + δ₂) * l2NormUnit ψ +
    2 * (1 + 3 * δ₁ + 3 * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T * Real.sqrt T *
      l2NormRect T (Function.uncurry f)
theorem constA1Paper_def (T δ₁ δ₂ : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA1Paper T δ₁ δ₂ φ ψ f = 2 / (1 + δ₁) * l2NormUnit φ + 2 * T / (1 + δ₂) * l2NormUnit ψ +
      2 * (1 + 3 * δ₁ + 3 * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T * Real.sqrt T *
        l2NormRect T (Function.uncurry f) := by rfl

/-- Printed zero-mode contraction constant $B_1^{\mathrm{paper}}(T)$ omitting
$+\delta_1\delta_2$. -/
noncomputable def constB1Paper (T δ₁ δ₂ : ℝ) : ℝ :=
  (1 + 3 * δ₁ + 3 * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T ^ 2
theorem constB1Paper_def (T δ₁ δ₂ : ℝ) :
    constB1Paper T δ₁ δ₂ = (1 + 3 * δ₁ + 3 * δ₂) / ((1 + δ₁) * (1 + δ₂)) * T ^ 2 := by rfl

/-- Odd-mode inhomogeneous bound constant $A_2(T)$. -/
noncomputable def constA2 (T δ₁ δ₂ : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
      l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
    4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₁) *
      l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
    4 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt (2 * T) *
      l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)
theorem constA2_def (T δ₁ δ₂ : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA2 T δ₁ δ₂ φ ψ f = 4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
        l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
      4 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₁) *
        l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
      4 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt (2 * T) *
        l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) := by rfl

/-- Odd-mode quadratic contraction constant $B_2(T)$. -/
noncomputable def constB2 (T δ₁ δ₂ : ℝ) : ℝ :=
  2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T
theorem constB2_def (T δ₁ δ₂ : ℝ) :
    constB2 T δ₁ δ₂ = 2 * (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T := by rfl

/-- Even-mode inhomogeneous bound constant $A_3(T)$ including the $|2 p(\beta)|$ factor. -/
noncomputable def constA3 (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  let r := rhoBound δ₁ δ₂; let p := Fourier.samarskiiIonkinP β
  let q := Fourier.samarskiiIonkinQ β
  8 * r * (1 + δ₂) * l2NormUnit (fun x ↦
      iteratedDerivWithin 3 φ (Set.Icc 0 1) x * (1 - q - p * x) -
        3 * p * iteratedDerivWithin 2 φ (Set.Icc 0 1) x) +
    8 * r * (1 + δ₁) * l2NormUnit (fun x ↦
      iteratedDerivWithin 2 ψ (Set.Icc 0 1) x * (1 - q - p * x) -
        2 * p * derivWithin ψ (Set.Icc 0 1) x) +
    8 * (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt T * l2NormRect T (fun p' ↦
      iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 * (1 - q - p * p'.1) -
        2 * p * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) +
    |2 * p| * (8 * rhoOne δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
      8 * rhoTwo δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
      8 * (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2 * T * Real.sqrt T *
        l2NormRect T (fun p' ↦ iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1))
theorem constA3_def (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA3 T δ₁ δ₂ β φ ψ f = (let r := rhoBound δ₁ δ₂; let p := Fourier.samarskiiIonkinP β
      let q := Fourier.samarskiiIonkinQ β
      8 * r * (1 + δ₂) * l2NormUnit (fun x ↦
          iteratedDerivWithin 3 φ (Set.Icc 0 1) x * (1 - q - p * x) -
            3 * p * iteratedDerivWithin 2 φ (Set.Icc 0 1) x) +
        8 * r * (1 + δ₁) * l2NormUnit (fun x ↦
          iteratedDerivWithin 2 ψ (Set.Icc 0 1) x * (1 - q - p * x) -
            2 * p * derivWithin ψ (Set.Icc 0 1) x) +
        8 * (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt T * l2NormRect T (fun p' ↦
          iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 * (1 - q - p * p'.1) -
            2 * p * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) +
        |2 * p| * (8 * rhoOne δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
          8 * rhoTwo δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
          8 * (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2 * T * Real.sqrt T * l2NormRect T
            (fun p' ↦ iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1))) := by rfl

/-- Even-mode quadratic contraction constant $B_3(T)$ including the $|2 p(\beta)|$ factor. -/
noncomputable def constB3 (T δ₁ δ₂ β : ℝ) : ℝ :=
  let s := 1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)
  2 * Real.sqrt 2 * s * T + |2 * Fourier.samarskiiIonkinP β| * (2 * Real.sqrt 2 * s ^ 2 * T ^ 2)
theorem constB3_def (T δ₁ δ₂ β : ℝ) :
    constB3 T δ₁ δ₂ β = (let s := 1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)
      2 * Real.sqrt 2 * s * T +
        |2 * Fourier.samarskiiIonkinP β| * (2 * Real.sqrt 2 * s ^ 2 * T ^ 2)) := by rfl

/-- Printed unscaled constant $A_3^{\mathrm{paper}}(T)$ omitting $|2 p(\beta)|$. -/
noncomputable def constA3Paper (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  let r := rhoBound δ₁ δ₂; let p := Fourier.samarskiiIonkinP β
  let q := Fourier.samarskiiIonkinQ β
  8 * r * (1 + δ₂) * l2NormUnit (fun x ↦
      iteratedDerivWithin 3 φ (Set.Icc 0 1) x * (1 - q - p * x) -
        3 * p * iteratedDerivWithin 2 φ (Set.Icc 0 1) x) +
    8 * r * (1 + δ₁) * l2NormUnit (fun x ↦
      iteratedDerivWithin 2 ψ (Set.Icc 0 1) x * (1 - q - p * x) -
        2 * p * derivWithin ψ (Set.Icc 0 1) x) +
    8 * (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt T * l2NormRect T (fun p' ↦
      iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 * (1 - q - p * p'.1) -
        2 * p * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) +
    8 * rhoOne δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
    8 * rhoTwo δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
    8 * (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2 * T * Real.sqrt T *
      l2NormRect T (fun p' ↦ iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1)
theorem constA3Paper_def (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA3Paper T δ₁ δ₂ β φ ψ f = (let r := rhoBound δ₁ δ₂
      let p := Fourier.samarskiiIonkinP β; let q := Fourier.samarskiiIonkinQ β
      8 * r * (1 + δ₂) * l2NormUnit (fun x ↦
          iteratedDerivWithin 3 φ (Set.Icc 0 1) x * (1 - q - p * x) -
            3 * p * iteratedDerivWithin 2 φ (Set.Icc 0 1) x) +
        8 * r * (1 + δ₁) * l2NormUnit (fun x ↦
          iteratedDerivWithin 2 ψ (Set.Icc 0 1) x * (1 - q - p * x) -
            2 * p * derivWithin ψ (Set.Icc 0 1) x) +
        8 * (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt T * l2NormRect T (fun p' ↦
          iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 * (1 - q - p * p'.1) -
            2 * p * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) +
        8 * rhoOne δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
        8 * rhoTwo δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
        8 * (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) ^ 2 * T * Real.sqrt T * l2NormRect T
          (fun p' ↦ iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1)) := by rfl

/-- Printed unscaled constant $B_3^{\mathrm{paper}}(T)$ omitting $|2 p(\beta)|$. -/
noncomputable def constB3Paper (T δ₁ δ₂ : ℝ) : ℝ :=
  let s := 1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)
  2 * Real.sqrt 2 * s * T + 2 * Real.sqrt 2 * s ^ 2 * T ^ 2
theorem constB3Paper_def (T δ₁ δ₂ : ℝ) :
    constB3Paper T δ₁ δ₂ = (let s := 1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)
      2 * Real.sqrt 2 * s * T + 2 * Real.sqrt 2 * s ^ 2 * T ^ 2) := by rfl

/-- Coefficient inhomogeneous bound constant $A_4(T)$. -/
noncomputable def constA4 (T δ₁ δ₂ : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  let r := rhoBound δ₁ δ₂
  let lamSqSum := Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2)
  supNormIcc T (fun t ↦ (h t)⁻¹) *
    (supNormIcc T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t) +
      (1 / 2) * lamSqSum *
        (2 * Real.sqrt 2 * r * (1 + δ₂) * l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
          2 * Real.sqrt 2 * r * (1 + δ₁) * l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
          (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) * 2 * Real.sqrt (2 * T) *
            l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)))
theorem constA4_def (T δ₁ δ₂ : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA4 T δ₁ δ₂ φ ψ h f = (let r := rhoBound δ₁ δ₂
      let lamSqSum := Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2)
      supNormIcc T (fun t ↦ (h t)⁻¹) *
        (supNormIcc T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t) +
          (1 / 2) * lamSqSum *
            (2 * Real.sqrt 2 * r * (1 + δ₂) *
                l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
              2 * Real.sqrt 2 * r * (1 + δ₁) *
                l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
              (1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)) * 2 * Real.sqrt (2 * T) * l2NormRect T
                (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)))) := by rfl

/-- Coefficient quadratic contraction constant $B_4(T)$. -/
noncomputable def constB4 (T δ₁ δ₂ : ℝ) (h : ℝ → ℝ) : ℝ :=
  (1 / 2) * supNormIcc T (fun t ↦ (h t)⁻¹) *
    Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
    (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T
theorem constB4_def (T δ₁ δ₂ : ℝ) (h : ℝ → ℝ) :
    constB4 T δ₁ δ₂ h = (1 / 2) * supNormIcc T (fun t ↦ (h t)⁻¹) *
      Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
      (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T := by rfl

/-- Combined state inhomogeneous bound constant $A_5(T) = A_1(T) + A_2(T) + A_3(T)$. -/
noncomputable def constA5 (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  constA1 T δ₁ δ₂ φ ψ f + constA2 T δ₁ δ₂ φ ψ f + constA3 T δ₁ δ₂ β φ ψ f
theorem constA5_def (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA5 T δ₁ δ₂ β φ ψ f =
      constA1 T δ₁ δ₂ φ ψ f + constA2 T δ₁ δ₂ φ ψ f + constA3 T δ₁ δ₂ β φ ψ f := by rfl

/-- Combined state contraction constant $B_5(T) = B_1(T) + B_2(T) + B_3(T)$. -/
noncomputable def constB5 (T δ₁ δ₂ β : ℝ) : ℝ :=
  constB1 T δ₁ δ₂ + constB2 T δ₁ δ₂ + constB3 T δ₁ δ₂ β
theorem constB5_def (T δ₁ δ₂ β : ℝ) :
    constB5 T δ₁ δ₂ β = constB1 T δ₁ δ₂ + constB2 T δ₁ δ₂ + constB3 T δ₁ δ₂ β := by rfl

/-- Total inhomogeneous bound constant $A(T) = A_4(T) + A_5(T)$. -/
noncomputable def constA (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  constA4 T δ₁ δ₂ φ ψ h f + constA5 T δ₁ δ₂ β φ ψ f
theorem constA_def (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA T δ₁ δ₂ β φ ψ h f = constA4 T δ₁ δ₂ φ ψ h f + constA5 T δ₁ δ₂ β φ ψ f := by rfl

/-- Total contraction constant $B(T) = B_4(T) + B_5(T)$. -/
noncomputable def constB (T δ₁ δ₂ β : ℝ) (h : ℝ → ℝ) : ℝ :=
  constB4 T δ₁ δ₂ h + constB5 T δ₁ δ₂ β
theorem constB_def (T δ₁ δ₂ β : ℝ) (h : ℝ → ℝ) :
    constB T δ₁ δ₂ β h = constB4 T δ₁ δ₂ h + constB5 T δ₁ δ₂ β := by rfl

/-- Printed unscaled combined constant $A_5^{\mathrm{paper}}(T)$. -/
noncomputable def constA5Paper (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  constA1Paper T δ₁ δ₂ φ ψ f + constA2 T δ₁ δ₂ φ ψ f + constA3Paper T δ₁ δ₂ β φ ψ f
theorem constA5Paper_def (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constA5Paper T δ₁ δ₂ β φ ψ f =
      constA1Paper T δ₁ δ₂ φ ψ f + constA2 T δ₁ δ₂ φ ψ f + constA3Paper T δ₁ δ₂ β φ ψ f := by rfl

/-- Printed unscaled combined contraction constant $B_5^{\mathrm{paper}}(T)$. -/
noncomputable def constB5Paper (T δ₁ δ₂ : ℝ) : ℝ :=
  constB1Paper T δ₁ δ₂ + constB2 T δ₁ δ₂ + constB3Paper T δ₁ δ₂
theorem constB5Paper_def (T δ₁ δ₂ : ℝ) :
    constB5Paper T δ₁ δ₂ = constB1Paper T δ₁ δ₂ + constB2 T δ₁ δ₂ + constB3Paper T δ₁ δ₂ := by rfl

/-- Printed unscaled total constant $A^{\mathrm{paper}}(T)$. -/
noncomputable def constAPaper (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  constA4 T δ₁ δ₂ φ ψ h f + constA5Paper T δ₁ δ₂ β φ ψ f
theorem constAPaper_def (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    constAPaper T δ₁ δ₂ β φ ψ h f =
      constA4 T δ₁ δ₂ φ ψ h f + constA5Paper T δ₁ δ₂ β φ ψ f := by rfl

/-- Printed unscaled total contraction constant $B^{\mathrm{paper}}(T)$. -/
noncomputable def constBPaper (T δ₁ δ₂ : ℝ) (h : ℝ → ℝ) : ℝ :=
  constB4 T δ₁ δ₂ h + constB5Paper T δ₁ δ₂
theorem constBPaper_def (T δ₁ δ₂ : ℝ) (h : ℝ → ℝ) :
    constBPaper T δ₁ δ₂ h = constB4 T δ₁ δ₂ h + constB5Paper T δ₁ δ₂ := by rfl

theorem constA_nonneg {T δ₁ δ₂ : ℝ} (hT : 0 ≤ T) (hc1 : CondC1 δ₁ δ₂) (β : ℝ)
    (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : 0 ≤ constA T δ₁ δ₂ β φ ψ h f := by
  have hr : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hδ₁ : 0 ≤ δ₁ := (condC1_iff.mp hc1).1
  have hδ₂ : 0 ≤ δ₂ := (condC1_iff.mp hc1).2.1
  have hr1 : 0 ≤ rhoOne δ₁ δ₂ T := rhoOne_nonneg hT hδ₁ hδ₂
  have hr2 : 0 ≤ rhoTwo δ₁ δ₂ T := rhoTwo_nonneg hT hδ₁ hδ₂
  have hs1 : 0 ≤ supNormIcc T (fun t ↦ (h t)⁻¹) := supNormIcc_nonneg T _
  have hs2 : 0 ≤ supNormIcc T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t) :=
    supNormIcc_nonneg T _
  rw [constA_def, constA4_def, constA5_def, constA1_def, constA2_def, constA3_def]
  simp only [l2NormUnit_def, l2NormRect_def]; positivity

theorem constB_nonneg {T δ₁ δ₂ : ℝ} (hT : 0 ≤ T) (hc1 : CondC1 δ₁ δ₂) (β : ℝ) (h : ℝ → ℝ) :
    0 ≤ constB T δ₁ δ₂ β h := by
  have hr : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hδ₁ : 0 ≤ δ₁ := (condC1_iff.mp hc1).1
  have hδ₂ : 0 ≤ δ₂ := (condC1_iff.mp hc1).2.1
  have hs1 : 0 ≤ supNormIcc T (fun t ↦ (h t)⁻¹) := supNormIcc_nonneg T _
  rw [constB_def, constB4_def, constB5_def, constB1_def, constB2_def, constB3_def]; positivity

/-! ### 5. Canonical Banach Spaces $B_{2,T}^3$ and $E_T^3$ -/

/-- The Banach space $C([0, T], \mathbb{R})$ of continuous functions on $[0, T]$. -/
abbrev TimeCont (T : ℝ) := C(Set.Icc (0 : ℝ) T, ℝ)

theorem supNormIcc_eq_norm_timeCont {T : ℝ} (f : TimeCont T) (g : ℝ → ℝ)
    (hg : ∀ t (ht : t ∈ Set.Icc 0 T), g t = f ⟨t, ht⟩) : supNormIcc T g = ‖f‖ := by
  have hcont : ContinuousOn g (Set.Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun s ↦ (hg s.1 s.2).symm)
  refine le_antisymm ((supNormIcc_le_iff hcont (norm_nonneg f)).mpr fun t ht ↦ ?_) ?_
  · rw [hg t ht]; exact ContinuousMap.norm_coe_le_norm f ⟨t, ht⟩
  · refine (ContinuousMap.norm_le f (supNormIcc_nonneg T g)).mpr fun s ↦ ?_
    rw [Real.norm_eq_abs, ← hg s.1 s.2]; exact abs_le_supNormIcc hcont s.2

theorem supNormIcc_dite_timeCont {T : ℝ} (f : TimeCont T) :
    supNormIcc T (fun t ↦ if ht : t ∈ Set.Icc 0 T then f ⟨t, ht⟩ else 0) = ‖f‖ :=
  supNormIcc_eq_norm_timeCont f _ fun _ _ ↦ by split_ifs; rfl

/-- The Banach space $\ell^2(\mathbb{N}; C([0, T], \mathbb{R}))$ of square-summable modal
sequences. -/
noncomputable abbrev ModeSeq2 (T : ℝ) := lp (fun _ : ℕ ↦ TimeCont T) 2

/-- The Banach space $B_{2,T}^3$ of Samarskii–Ionkin modal triples
$(u_0, (\lambda_{k+1}^3 u_{2k+1})_k, (\lambda_{k+1}^3 u_{2(k+1)})_k)$ with $\ell^1$ product
norm. -/
noncomputable abbrev B2Space3 (T : ℝ) :=
  WithLp 1 (TimeCont T × WithLp 1 (ModeSeq2 T × ModeSeq2 T))

namespace B2Space3

noncomputable section

variable {T : ℝ}

/-- Zero-mode component $u_0 \in C([0, T], \mathbb{R})$ of $u \in B_{2,T}^3$. -/
def zeroMode (u : B2Space3 T) : TimeCont T := WithLp.fst u

/-- Weighted odd-mode sequence $(\lambda_{k+1}^3 u_{2k+1})_k \in \ell^2(\mathbb{N}; C[0, T])$. -/
def oddModes (u : B2Space3 T) : ModeSeq2 T := WithLp.fst (WithLp.snd u)

/-- Weighted even-mode sequence
$(\lambda_{k+1}^3 u_{2(k+1)})_k \in \ell^2(\mathbb{N}; C[0, T])$. -/
def evenModes (u : B2Space3 T) : ModeSeq2 T := WithLp.snd (WithLp.snd u)

/-- Constructor assembling $(u_0, w_{\mathrm{odd}}, w_{\mathrm{even}})$ into $B_{2,T}^3$. -/
def mk' (u₀ : TimeCont T) (uOdd uEven : ModeSeq2 T) : B2Space3 T :=
  WithLp.toLp 1 (u₀, WithLp.toLp 1 (uOdd, uEven))

theorem zeroMode_def (u : B2Space3 T) : zeroMode u = WithLp.fst u := by rfl
theorem oddModes_def (u : B2Space3 T) : oddModes u = WithLp.fst (WithLp.snd u) := by rfl
theorem evenModes_def (u : B2Space3 T) : evenModes u = WithLp.snd (WithLp.snd u) := by rfl
theorem mk'_def (u₀ : TimeCont T) (uOdd uEven : ModeSeq2 T) :
    mk' u₀ uOdd uEven = WithLp.toLp 1 (u₀, WithLp.toLp 1 (uOdd, uEven)) := by rfl

@[simp] theorem zeroMode_mk' (u₀ : TimeCont T) (uOdd uEven : ModeSeq2 T) :
    zeroMode (mk' u₀ uOdd uEven) = u₀ := by rfl
@[simp] theorem oddModes_mk' (u₀ : TimeCont T) (uOdd uEven : ModeSeq2 T) :
    oddModes (mk' u₀ uOdd uEven) = uOdd := by rfl
@[simp] theorem evenModes_mk' (u₀ : TimeCont T) (uOdd uEven : ModeSeq2 T) :
    evenModes (mk' u₀ uOdd uEven) = uEven := by rfl
@[simp] theorem mk'_eta (u : B2Space3 T) :
    mk' (zeroMode u) (oddModes u) (evenModes u) = u := by rfl

@[simp] theorem zero_zeroMode : zeroMode (0 : B2Space3 T) = 0 := by rfl
@[simp] theorem zero_oddModes : oddModes (0 : B2Space3 T) = 0 := by rfl
@[simp] theorem zero_evenModes : evenModes (0 : B2Space3 T) = 0 := by rfl
@[simp] theorem add_zeroMode (u v : B2Space3 T) : zeroMode (u + v) = zeroMode u + zeroMode v := by
  rfl
@[simp] theorem add_oddModes (u v : B2Space3 T) : oddModes (u + v) = oddModes u + oddModes v := by
  rfl
@[simp] theorem add_evenModes (u v : B2Space3 T) :
    evenModes (u + v) = evenModes u + evenModes v := by rfl
@[simp] theorem neg_zeroMode (u : B2Space3 T) : zeroMode (-u) = -zeroMode u := by rfl
@[simp] theorem neg_oddModes (u : B2Space3 T) : oddModes (-u) = -oddModes u := by rfl
@[simp] theorem neg_evenModes (u : B2Space3 T) : evenModes (-u) = -evenModes u := by rfl
@[simp] theorem sub_zeroMode (u v : B2Space3 T) : zeroMode (u - v) = zeroMode u - zeroMode v := by
  rfl
@[simp] theorem sub_oddModes (u v : B2Space3 T) : oddModes (u - v) = oddModes u - oddModes v := by
  rfl
@[simp] theorem sub_evenModes (u v : B2Space3 T) :
    evenModes (u - v) = evenModes u - evenModes v := by rfl
@[simp] theorem smul_zeroMode (c : ℝ) (u : B2Space3 T) :
    zeroMode (c • u) = c • zeroMode u := by rfl
@[simp] theorem smul_oddModes (c : ℝ) (u : B2Space3 T) :
    oddModes (c • u) = c • oddModes u := by rfl
@[simp] theorem smul_evenModes (c : ℝ) (u : B2Space3 T) :
    evenModes (c • u) = c • evenModes u := by rfl

theorem ext {u v : B2Space3 T} (h0 : zeroMode u = zeroMode v) (h1 : oddModes u = oddModes v)
    (h2 : evenModes u = evenModes v) : u = v := by rw [← mk'_eta u, ← mk'_eta v, h0, h1, h2]

theorem norm_eq (u : B2Space3 T) : ‖u‖ = ‖zeroMode u‖ + ‖oddModes u‖ + ‖evenModes u‖ := by
  rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1, zeroMode_def, oddModes_def,
    evenModes_def, add_assoc]

/-- Unweighted odd modal coefficient $u_{2k+1}(s) = \lambda_{k+1}^{-3} w_{\mathrm{odd}, k}(s)$. -/
def oddCoeff (u : B2Space3 T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) : ℝ :=
  (oddModes u k) s / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3
theorem oddCoeff_def (u : B2Space3 T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    oddCoeff u k s = (oddModes u k) s / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3 := by rfl
@[simp] theorem oddCoeff_apply (u : B2Space3 T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    oddCoeff u k s = (oddModes u k) s / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3 := by rfl

/-- Unweighted even modal coefficient
$u_{2(k+1)}(s) = \lambda_{k+1}^{-3} w_{\mathrm{even}, k}(s)$. -/
def evenCoeff (u : B2Space3 T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) : ℝ :=
  (evenModes u k) s / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3
theorem evenCoeff_def (u : B2Space3 T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    evenCoeff u k s = (evenModes u k) s / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3 := by rfl
@[simp] theorem evenCoeff_apply (u : B2Space3 T) (k : ℕ) (s : Set.Icc (0 : ℝ) T) :
    evenCoeff u k s = (evenModes u k) s / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3 := by rfl

/-- The $k$-th modal summand $u_{2k+1}(s) X_{2k+1}(x) + u_{2(k+1)}(s) X_{2(k+1)}(x)$. -/
def modeTerm (u : B2Space3 T) (β x : ℝ) (s : Set.Icc (0 : ℝ) T) (k : ℕ) : ℝ :=
  oddCoeff u k s * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
    evenCoeff u k s * Fourier.samarskiiIonkinPrimal β (2 * k + 2) x
theorem modeTerm_def (u : B2Space3 T) (β x : ℝ) (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    modeTerm u β x s k = oddCoeff u k s * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
      evenCoeff u k s * Fourier.samarskiiIonkinPrimal β (2 * k + 2) x := by rfl

private lemma modeTerm_abs_le (u : B2Space3 T) (β x : ℝ) (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    |modeTerm u β x s k| ≤
      (‖oddModes u‖ * (|Fourier.samarskiiIonkinP β| * |x| + |Fourier.samarskiiIonkinQ β|) +
        ‖evenModes u‖) * (1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) := by
  have hlam1 : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := by
    rw [Fourier.samarskiiIonkinFreq_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]
  have hlam_pos : 0 < Fourier.samarskiiIonkinFreq (k + 1) :=
    Fourier.samarskiiIonkinFreq_succ_pos k
  have hinv_le : 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3 ≤
      1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hlam_pos)
      (by nlinarith [sq_nonneg (Fourier.samarskiiIonkinFreq (k + 1))])
  have hodd_pt : |(oddModes u k) s| ≤ ‖oddModes u‖ :=
    (ContinuousMap.norm_coe_le_norm (oddModes u k) s).trans
      (lp.norm_apply_le_norm (by norm_num) _ k)
  have heven_pt : |(evenModes u k) s| ≤ ‖evenModes u‖ :=
    (ContinuousMap.norm_coe_le_norm (evenModes u k) s).trans
      (lp.norm_apply_le_norm (by norm_num) _ k)
  have hpxq : |Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β| ≤
      |Fourier.samarskiiIonkinP β| * |x| + |Fourier.samarskiiIonkinQ β| :=
    (abs_add_le _ _).trans (by rw [abs_mul])
  have hcos : |Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * x)| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * x)| ≤ 1 := Real.abs_sin_le_one _
  rw [modeTerm_def, oddCoeff_def, evenCoeff_def, Fourier.samarskiiIonkinPrimal_two_mul_add_one,
    Fourier.samarskiiIonkinPrimal_two_mul_add_two]
  calc
    |(oddModes u k) s / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3 *
        ((Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β) *
          Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * x)) +
      (evenModes u k) s / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3 *
        Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * x)|
      ≤ |(oddModes u k) s| * (1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3) *
          (|Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β| *
            |Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * x)|) +
        |(evenModes u k) s| * (1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 3) *
          |Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * x)| := by
        refine (abs_add_le _ _).trans_eq ?_
        simp only [abs_mul, abs_div, abs_pow, abs_of_pos hlam_pos, one_div]; ring
    _ ≤ ‖oddModes u‖ * (1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) *
          ((|Fourier.samarskiiIonkinP β| * |x| + |Fourier.samarskiiIonkinQ β|) * 1) +
        ‖evenModes u‖ * (1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) * 1 := by gcongr
    _ = (‖oddModes u‖ * (|Fourier.samarskiiIonkinP β| * |x| + |Fourier.samarskiiIonkinQ β|) +
          ‖evenModes u‖) * (1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) := by ring

/-- Pointwise absolute summability of the modal series for every $u \in B_{2,T}^3$,
$\beta, x \in \mathbb{R}$, and $s \in [0, T]$. -/
theorem summable_modeTerm (u : B2Space3 T) (β x : ℝ) (s : Set.Icc (0 : ℝ) T) :
    Summable (fun k : ℕ ↦ modeTerm u β x s k) :=
  Summable.of_norm_bounded
    (Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq.mul_left
      (‖oddModes u‖ * (|Fourier.samarskiiIonkinP β| * |x| + |Fourier.samarskiiIonkinQ β|) +
        ‖evenModes u‖))
    fun k ↦ by rw [Real.norm_eq_abs]; exact modeTerm_abs_le u β x s k

/-- Space-time evaluation $u(x, t) = u_0(t) X_0(x) + \sum_{k=0}^\infty (u_{2k+1}(t) X_{2k+1}(x) +
u_{2(k+1)}(t) X_{2(k+1)}(x))$ for $t \in [0, T]$ (extended by $0$ outside $[0, T]$). -/
def eval (u : B2Space3 T) (β x t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc (0 : ℝ) T then
    zeroMode u ⟨t, ht⟩ * Fourier.samarskiiIonkinPrimal β 0 x + ∑' k : ℕ, modeTerm u β x ⟨t, ht⟩ k
  else 0
theorem eval_def (u : B2Space3 T) (β x t : ℝ) :
    eval u β x t = if ht : t ∈ Set.Icc (0 : ℝ) T then
      zeroMode u ⟨t, ht⟩ * Fourier.samarskiiIonkinPrimal β 0 x +
        ∑' k : ℕ, modeTerm u β x ⟨t, ht⟩ k else 0 := by rfl

@[simp] theorem eval_of_mem_Icc (u : B2Space3 T) (β x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    eval u β x t = zeroMode u ⟨t, ht⟩ * Fourier.samarskiiIonkinPrimal β 0 x +
      ∑' k : ℕ, modeTerm u β x ⟨t, ht⟩ k := by rw [eval_def]; split_ifs; rfl

@[simp] theorem eval_of_notMem_Icc (u : B2Space3 T) (β x : ℝ) {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) T) : eval u β x t = 0 := by rw [eval_def]; split_ifs; rfl

private lemma samarskiiIonkinCoeff_eval_aux (u : B2Space3 T) {β : ℝ} (hβ : β ≠ -1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (n : ℕ) :
    Fourier.samarskiiIonkinCoeff β (fun x ↦ eval u β x t) n =
      (if 0 = n then zeroMode u ⟨t, ht⟩ else 0) + ∑' k : ℕ,
        ((if 2 * k + 1 = n then oddCoeff u k ⟨t, ht⟩ else 0) +
          (if 2 * k + 2 = n then evenCoeff u k ⟨t, ht⟩ else 0)) := by
  let s : Set.Icc (0 : ℝ) T := ⟨t, ht⟩
  let B : ℝ := ‖oddModes u‖ * (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β|) +
    ‖evenModes u‖
  have hcont_term : ∀ k : ℕ, Continuous (fun x ↦ modeTerm u β x s k) := fun k ↦ by
    simp only [modeTerm_def]
    exact (continuous_const.mul
      (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 0).continuous).add
      (continuous_const.mul (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 0).continuous)
  have hbd_Icc : ∀ k x, x ∈ Set.Icc (0 : ℝ) 1 →
      ‖modeTerm u β x s k‖ ≤ B * (1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) := by
    intro k x hx; rw [Real.norm_eq_abs]
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    exact (modeTerm_abs_le u β x s k).trans
      (by dsimp [B]; gcongr; nlinarith [abs_nonneg (Fourier.samarskiiIonkinP β)])
  have hcont_sum : ContinuousOn (fun x ↦ ∑' k : ℕ, modeTerm u β x s k) (uIcc 0 1) := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact continuousOn_tsum (fun k ↦ (hcont_term k).continuousOn)
      (Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq.mul_left B) hbd_Icc
  have hdual : Continuous (Fourier.samarskiiIonkinDual β n) :=
    (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous
  have hint0 : IntervalIntegrable
      (fun x ↦ zeroMode u s * (Fourier.samarskiiIonkinPrimal β 0 x *
        Fourier.samarskiiIonkinDual β n x)) volume 0 1 :=
    (continuous_const.mul ((Fourier.contDiff_samarskiiIonkinPrimal β 0 0).continuous.mul
      hdual)).intervalIntegrable 0 1
  have hint_sum : IntervalIntegrable
      (fun x ↦ (∑' k : ℕ, modeTerm u β x s k) * Fourier.samarskiiIonkinDual β n x) volume 0 1 :=
    (hcont_sum.mul hdual.continuousOn).intervalIntegrable
  let K : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 1, isCompact_uIcc⟩
  let ynCont : C(ℝ, ℝ) := ⟨Fourier.samarskiiIonkinDual β n, hdual⟩
  let g : ℕ → C(ℝ, ℝ) := fun k ↦
    ⟨fun x ↦ modeTerm u β x s k * Fourier.samarskiiIonkinDual β n x, (hcont_term k).mul hdual⟩
  have hsum_g : Summable (fun k : ℕ ↦ ‖(g k).restrict K‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq.mul_left (B * ‖ynCont.restrict K‖))
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hx : x.1 ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [K, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using x.2
    have hm := hbd_Icc k x.1 hx; rw [Real.norm_eq_abs] at hm
    have hyn : |Fourier.samarskiiIonkinDual β n x.1| ≤ ‖ynCont.restrict K‖ :=
      ContinuousMap.norm_coe_le_norm (ynCont.restrict K) x
    change |modeTerm u β x.1 s k * Fourier.samarskiiIonkinDual β n x.1| ≤ _; rw [abs_mul]
    exact (mul_le_mul hm hyn (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Fourier.samarskiiIonkinCoeff_def]
  have heq : (fun x ↦ eval u β x t * Fourier.samarskiiIonkinDual β n x) = fun x ↦
      zeroMode u s * (Fourier.samarskiiIonkinPrimal β 0 x * Fourier.samarskiiIonkinDual β n x) +
        (∑' k : ℕ, modeTerm u β x s k) * Fourier.samarskiiIonkinDual β n x := by
    ext x; rw [eval_of_mem_Icc u β x ht]; ring
  rw [heq, intervalIntegral.integral_add hint0 hint_sum, intervalIntegral.integral_const_mul,
    Fourier.integral_samarskiiIonkin_biorthogonal hβ]
  congr 1
  · split_ifs <;> ring
  · refine Eq.trans (intervalIntegral.integral_congr fun _ _ ↦ tsum_mul_right.symm)
      (Eq.trans (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
        (a := (0 : ℝ)) (b := (1 : ℝ)) (f := g) hsum_g).symm (tsum_congr fun k ↦ ?_))
    have h1 : IntervalIntegrable (fun x ↦ oddCoeff u k s *
        (Fourier.samarskiiIonkinPrimal β (2 * k + 1) x * Fourier.samarskiiIonkinDual β n x))
        volume 0 1 :=
      (continuous_const.mul
        ((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 0).continuous.mul
          hdual)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x ↦ evenCoeff u k s *
        (Fourier.samarskiiIonkinPrimal β (2 * k + 2) x * Fourier.samarskiiIonkinDual β n x))
        volume 0 1 :=
      (continuous_const.mul
        ((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 0).continuous.mul
          hdual)).intervalIntegrable 0 1
    change (∫ x in (0 : ℝ)..1, modeTerm u β x s k * Fourier.samarskiiIonkinDual β n x) = _
    have hm_eq : (fun x ↦ modeTerm u β x s k * Fourier.samarskiiIonkinDual β n x) = fun x ↦
        oddCoeff u k s * (Fourier.samarskiiIonkinPrimal β (2 * k + 1) x *
          Fourier.samarskiiIonkinDual β n x) +
        evenCoeff u k s * (Fourier.samarskiiIonkinPrimal β (2 * k + 2) x *
          Fourier.samarskiiIonkinDual β n x) := by ext x; rw [modeTerm_def]; ring
    rw [hm_eq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, Fourier.integral_samarskiiIonkin_biorthogonal hβ,
      Fourier.integral_samarskiiIonkin_biorthogonal hβ]
    split_ifs <;> ring

/-- Recovery of the zero-mode coefficient $u_0(t)$ from `B2Space3.eval`. -/
theorem samarskiiIonkinCoeff_eval_zero (u : B2Space3 T) {β : ℝ} (hβ : β ≠ -1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Fourier.samarskiiIonkinCoeff β (fun x ↦ eval u β x t) 0 = zeroMode u ⟨t, ht⟩ := by
  rw [samarskiiIonkinCoeff_eval_aux u hβ ht 0]; simp

/-- Recovery of the odd modal coefficient $u_{2k+1}(t)$ from `B2Space3.eval`. -/
theorem samarskiiIonkinCoeff_eval_odd (u : B2Space3 T) {β : ℝ} (hβ : β ≠ -1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : ℕ) :
    Fourier.samarskiiIonkinCoeff β (fun x ↦ eval u β x t) (2 * k + 1) =
      oddCoeff u k ⟨t, ht⟩ := by
  rw [samarskiiIonkinCoeff_eval_aux u hβ ht (2 * k + 1)]
  have hterm : (fun j : ℕ ↦
      (if 2 * j + 1 = 2 * k + 1 then oddCoeff u j ⟨t, ht⟩ else 0) +
        (if 2 * j + 2 = 2 * k + 1 then evenCoeff u j ⟨t, ht⟩ else 0)) =
      fun j : ℕ ↦ if j = k then oddCoeff u k ⟨t, ht⟩ else 0 := by
    ext j; split_ifs <;> first | omega | simp_all
  rw [ite_eq_right_iff.mpr (by omega), zero_add, hterm, tsum_ite_eq]

/-- Recovery of the even modal coefficient $u_{2(k+1)}(t)$ from `B2Space3.eval`. -/
theorem samarskiiIonkinCoeff_eval_even (u : B2Space3 T) {β : ℝ} (hβ : β ≠ -1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : ℕ) :
    Fourier.samarskiiIonkinCoeff β (fun x ↦ eval u β x t) (2 * k + 2) =
      evenCoeff u k ⟨t, ht⟩ := by
  rw [samarskiiIonkinCoeff_eval_aux u hβ ht (2 * k + 2)]
  have hterm : (fun j : ℕ ↦
      (if 2 * j + 1 = 2 * k + 2 then oddCoeff u j ⟨t, ht⟩ else 0) +
        (if 2 * j + 2 = 2 * k + 2 then evenCoeff u j ⟨t, ht⟩ else 0)) =
      fun j : ℕ ↦ if j = k then evenCoeff u k ⟨t, ht⟩ else 0 := by
    ext j; split_ifs <;> first | omega | simp_all
  rw [ite_eq_right_iff.mpr (by omega), zero_add, hterm, tsum_ite_eq]

/-- Two elements of $B_{2,T}^3$ whose evaluations agree on $D_T$ are equal when $\beta \ne -1$. -/
theorem eq_of_eval_eq_on_rectDomain {u₁ u₂ : B2Space3 T} {β : ℝ} (hβ : β ≠ -1)
    (heval : ∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T, eval u₁ β x t = eval u₂ β x t) :
    u₁ = u₂ := by
  refine ext ?_ (lp.ext (funext fun k ↦ ?_)) (lp.ext (funext fun k ↦ ?_))
  · ext s
    rw [← samarskiiIonkinCoeff_eval_zero u₁ hβ s.2, ← samarskiiIonkinCoeff_eval_zero u₂ hβ s.2]
    exact Fourier.samarskiiIonkinCoeff_congr_Icc (fun x hx ↦ heval x hx s.1 s.2) 0
  · ext s
    have hc : oddCoeff u₁ k s = oddCoeff u₂ k s := by
      rw [← samarskiiIonkinCoeff_eval_odd u₁ hβ s.2 k,
        ← samarskiiIonkinCoeff_eval_odd u₂ hβ s.2 k]
      exact Fourier.samarskiiIonkinCoeff_congr_Icc (fun x hx ↦ heval x hx s.1 s.2) (2 * k + 1)
    rw [oddCoeff_def, oddCoeff_def] at hc
    exact (div_left_inj₀ (pow_ne_zero 3 (Fourier.samarskiiIonkinFreq_succ_ne_zero k))).mp hc
  · ext s
    have hc : evenCoeff u₁ k s = evenCoeff u₂ k s := by
      rw [← samarskiiIonkinCoeff_eval_even u₁ hβ s.2 k,
        ← samarskiiIonkinCoeff_eval_even u₂ hβ s.2 k]
      exact Fourier.samarskiiIonkinCoeff_congr_Icc (fun x hx ↦ heval x hx s.1 s.2) (2 * k + 2)
    rw [evenCoeff_def, evenCoeff_def] at hc
    exact (div_left_inj₀ (pow_ne_zero 3 (Fourier.samarskiiIonkinFreq_succ_ne_zero k))).mp hc

end

end B2Space3

/-- The product Banach space $E_T^3 = B_{2,T}^3 \times C([0, T], \mathbb{R})$ with sum norm
$\|z\|_{E_T^3} = \|u\|_{B_{2,T}^3} + \|a\|_{C[0, T]}$. -/
noncomputable abbrev ET3Space (T : ℝ) := WithLp 1 (B2Space3 T × TimeCont T)

namespace ET3Space

noncomputable section

variable {T : ℝ}

/-- First component $u \in B_{2,T}^3$ of $z = (u, a) \in E_T^3$. -/
def u (z : ET3Space T) : B2Space3 T := WithLp.fst z

/-- Second component $a \in C([0, T], \mathbb{R})$ of $z = (u, a) \in E_T^3$. -/
def a (z : ET3Space T) : TimeCont T := WithLp.snd z

/-- Constructor assembling $(u, a)$ into an element of $E_T^3$. -/
def mk' (u₀ : B2Space3 T) (a₀ : TimeCont T) : ET3Space T := WithLp.toLp 1 (u₀, a₀)

theorem u_def (z : ET3Space T) : u z = WithLp.fst z := by rfl
theorem a_def (z : ET3Space T) : a z = WithLp.snd z := by rfl
theorem mk'_def (u₀ : B2Space3 T) (a₀ : TimeCont T) : mk' u₀ a₀ = WithLp.toLp 1 (u₀, a₀) := by rfl

@[simp] theorem u_mk' (u₀ : B2Space3 T) (a₀ : TimeCont T) : u (mk' u₀ a₀) = u₀ := by rfl
@[simp] theorem a_mk' (u₀ : B2Space3 T) (a₀ : TimeCont T) : a (mk' u₀ a₀) = a₀ := by rfl
@[simp] theorem mk'_eta (z : ET3Space T) : mk' (u z) (a z) = z := by rfl

@[simp] theorem zero_u : u (0 : ET3Space T) = 0 := by rfl
@[simp] theorem zero_a : a (0 : ET3Space T) = 0 := by rfl
@[simp] theorem add_u (z₁ z₂ : ET3Space T) : u (z₁ + z₂) = u z₁ + u z₂ := by rfl
@[simp] theorem add_a (z₁ z₂ : ET3Space T) : a (z₁ + z₂) = a z₁ + a z₂ := by rfl
@[simp] theorem neg_u (z : ET3Space T) : u (-z) = -u z := by rfl
@[simp] theorem neg_a (z : ET3Space T) : a (-z) = -a z := by rfl
@[simp] theorem sub_u (z₁ z₂ : ET3Space T) : u (z₁ - z₂) = u z₁ - u z₂ := by rfl
@[simp] theorem sub_a (z₁ z₂ : ET3Space T) : a (z₁ - z₂) = a z₁ - a z₂ := by rfl
@[simp] theorem smul_u (c : ℝ) (z : ET3Space T) : u (c • z) = c • u z := by rfl
@[simp] theorem smul_a (c : ℝ) (z : ET3Space T) : a (c • z) = c • a z := by rfl

theorem ext {z₁ z₂ : ET3Space T} (hu : u z₁ = u z₂) (ha : a z₁ = a z₂) : z₁ = z₂ := by
  rw [← mk'_eta z₁, ← mk'_eta z₂, hu, ha]

theorem norm_eq (z : ET3Space T) : ‖z‖ = ‖u z‖ + ‖a z‖ := by
  rw [WithLp.prod_norm_eq_of_L1, u_def, a_def]

theorem mem_closedBall_zero_iff (z : ET3Space T) (R : ℝ) :
    z ∈ Metric.closedBall (0 : ET3Space T) R ↔ ‖z‖ ≤ R := by
  simp [Metric.mem_closedBall, dist_zero_right]

end

end ET3Space

end Papers.arxiv_2110_15578
