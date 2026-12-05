module
/-
Source paper attribution (adapted work):
Authors: Daewa Kim and Annalisa Quaini.
Title: "A kinetic theory approach to model crowd dynamics with disease contagion",
arXiv:2103.15151 (arXiv:2103.15151v2), https://arxiv.org/abs/2103.15151.
Copyright (c) 2021 Daewa Kim and Annalisa Quaini, retained under CC BY 4.0:
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Papers.arxiv_2103_15151.CrowdKineticModel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lie Operator Splitting and Lax–Friedrichs Crowd Discretization

Formalization under standard Lean axioms of the three-step Lie operator splitting, 2D cell
averaging, conservative Lax–Friedrichs / forward-Euler full discretization, CFL stability and
positivity preservation, and Hobby Airport benchmark instantiations from Sections 2.3–2.4 of
Daewa Kim and Annalisa Quaini, *A kinetic theory approach to model crowd dynamics with disease
contagion* (`arXiv:2103.15151v2`).
-/

@[expose] public section

namespace Papers.arxiv_2103_15151

/-! ### 1. Continuous Lie Operator Splitting (Section 2.3, Eqs. (7)–(9)) -/

section LieSplitting

/-- Lie Step 1 continuous PDE substep on $[t_0, t_1]$: $x$-direction transport
$\partial_t f^i + \partial_x ((v[\rho]\cos\theta_i) f^i) = 0$ along $\mathbf{e}_0$. -/
def IsLieStep1Solution {Nd : ℕ} (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ i : Fin Nd,
    LineDifferentiableAt ℝ (fun y ↦ crowdFluxVec α f t y i 0) x (EuclideanSpace.single 0 1) ∧
    HasDerivWithinAt (fun s ↦ f s x i)
      (-lineDeriv ℝ (fun y ↦ crowdFluxVec α f t y i 0) x (EuclideanSpace.single 0 1))
      (Set.Icc t₀ t₁) t

@[simp, grind =]
theorem isLieStep1Solution_iff {Nd : ℕ} (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) :
    IsLieStep1Solution α f Ω t₀ t₁ ↔ ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ i : Fin Nd,
      LineDifferentiableAt ℝ (fun y ↦ crowdFluxVec α f t y i 0) x (EuclideanSpace.single 0 1) ∧
      HasDerivWithinAt (fun s ↦ f s x i)
        (-lineDeriv ℝ (fun y ↦ crowdFluxVec α f t y i 0) x (EuclideanSpace.single 0 1))
        (Set.Icc t₀ t₁) t := Iff.rfl

/-- Lie Step 2 continuous PDE substep on $[t_0, t_1]$: $y$-direction transport
$\partial_t f^i + \partial_y ((v[\rho]\sin\theta_i) f^i) = 0$ along $\mathbf{e}_1$. -/
def IsLieStep2Solution {Nd : ℕ} (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ i : Fin Nd,
    LineDifferentiableAt ℝ (fun y ↦ crowdFluxVec α f t y i 1) x (EuclideanSpace.single 1 1) ∧
    HasDerivWithinAt (fun s ↦ f s x i)
      (-lineDeriv ℝ (fun y ↦ crowdFluxVec α f t y i 1) x (EuclideanSpace.single 1 1))
      (Set.Icc t₀ t₁) t

@[simp, grind =]
theorem isLieStep2Solution_iff {Nd : ℕ} (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) :
    IsLieStep2Solution α f Ω t₀ t₁ ↔ ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ i : Fin Nd,
      LineDifferentiableAt ℝ (fun y ↦ crowdFluxVec α f t y i 1) x (EuclideanSpace.single 1 1) ∧
      HasDerivWithinAt (fun s ↦ f s x i)
        (-lineDeriv ℝ (fun y ↦ crowdFluxVec α f t y i 1) x (EuclideanSpace.single 1 1))
        (Set.Icc t₀ t₁) t := Iff.rfl

/-- Lie Step 3 continuous ODE substep on $[t_0, t_1]$: pure interaction step
$\partial_t f^i = \mathcal{J}^i[f]$. -/
def IsLieStep3Solution {Nd : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → Fin Nd → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ i : Fin Nd,
    HasDerivWithinAt (fun s ↦ f s x i) (totalInteractionOp (A t x) (B t x) (f t x) i)
      (Set.Icc t₀ t₁) t

@[simp, grind =]
theorem isLieStep3Solution_iff {Nd : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → Fin Nd → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) :
    IsLieStep3Solution A B f Ω t₀ t₁ ↔ ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ i : Fin Nd,
      HasDerivWithinAt (fun s ↦ f s x i) (totalInteractionOp (A t x) (B t x) (f t x) i)
        (Set.Icc t₀ t₁) t := Iff.rfl

/-- Summing the right-hand sides of `IsLieStep1Solution`, `IsLieStep2Solution`, and
`IsLieStep3Solution` recovers the right-hand side of `IsCrowdKineticSolution`. -/
theorem lieSplitting_rhs_sum_eq {Nd : ℕ} {α : ℝ}
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → Fin Nd → ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {i : Fin Nd}
    (hF : DifferentiableAt ℝ (fun y ↦ crowdFluxVec α f t y i) x) :
    (-lineDeriv ℝ (fun y ↦ crowdFluxVec α f t y i 0) x (EuclideanSpace.single 0 1)) +
        (-lineDeriv ℝ (fun y ↦ crowdFluxVec α f t y i 1) x (EuclideanSpace.single 1 1)) +
        totalInteractionOp (A t x) (B t x) (f t x) i =
      -spatialDiv2D (fun y ↦ crowdFluxVec α f t y i) x +
        totalInteractionOp (A t x) (B t x) (f t x) i := by
  rw [((differentiableAt_piLp 2).mp hF 0).lineDeriv_eq_fderiv,
    ((differentiableAt_piLp 2).mp hF 1).lineDeriv_eq_fderiv, spatialDiv2D_def]; ring

/-- Exact invariance of local pedestrian density during Lie Step 3 for row-stochastic `A, B`. -/
theorem IsLieStep3Solution.localDensity_eq {Nd : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → Fin Nd → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {t₀ t₁ : ℝ}
    (hsol : IsLieStep3Solution A B f Ω t₀ t₁)
    (hA : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ h, ∑ i : Fin Nd, A t x h i = 1)
    (hB : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ h k, ∑ i : Fin Nd, B t x h k i = 1)
    {t : ℝ} (ht₀ : t₀ ∈ Set.Icc t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    localDensity f t x = localDensity f t₀ x := by
  have hderiv : ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt (fun r ↦ localDensity f r x) (0 : ℝ) (Set.Icc t₀ t₁) s := fun s hs ↦ by
    simpa [localDensity_def, sum_totalInteractionOp_eq_zero (hA s hs x hx) (hB s hs x hx) (f s x)]
      using HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hsol s hs x hx i
  have hle : ‖localDensity f t x - localDensity f t₀ x‖ ≤ 0 * ‖t - t₀‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (fun _ _ ↦ by simp)
      (convex_Icc t₀ t₁) ht₀ ht
  exact sub_eq_zero.mp (by simpa using hle)

/-- Specialization of `IsLieStep3Solution.localDensity_eq` to `wallTransitionProb` and
`pedTransitionProb`. -/
theorem IsLieStep3Solution.localDensity_eq_wall_ped {Nd : ℕ} {α : ℝ}
    {θG : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {θP : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {t₀ t₁ : ℝ}
    (hsol : IsLieStep3Solution (fun t x h i ↦ wallTransitionProb α (θG t x h) h i)
      (fun t x h k i ↦ pedTransitionProb α (θP t x h k) (localDensity f t x) h i) f Ω t₀ t₁)
    {t : ℝ} (ht₀ : t₀ ∈ Set.Icc t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    localDensity f t x = localDensity f t₀ x :=
  hsol.localDensity_eq (fun t _ x _ h ↦ sum_wallTransitionProb α (θG t x h) h)
    (fun t _ x _ h k ↦ sum_pedTransitionProb α (θP t x h k) (localDensity f t x) h) ht₀ ht hx

private lemma hasDerivAt_travelingWave (c x0 t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * ((1 / 100 : ℝ) * (1 + (1 / 2) * Real.sin ((x0 + s) - c * t))))
        (c * ((1 / 100 : ℝ) * ((1 / 2) * Real.cos (x0 - c * t)))) 0 ∧
      HasDerivAt (fun s : ℝ ↦ (1 / 100 : ℝ) * (1 + (1 / 2) * Real.sin (x0 - c * s)))
        (-(c * ((1 / 100 : ℝ) * ((1 / 2) * Real.cos (x0 - c * t))))) t := by
  have harg1 : HasDerivAt (fun s : ℝ ↦ (x0 + s) - c * t) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add x0).sub_const (c * t)
  have harg2 : HasDerivAt (fun s : ℝ ↦ x0 - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub x0
  refine ⟨by simpa using (((harg1.sin.const_mul (1 / 2 : ℝ)).const_add 1).const_mul
      (1 / 100 : ℝ)).const_mul c, ?_⟩
  convert ((harg2.sin.const_mul (1 / 2 : ℝ)).const_add 1).const_mul (1 / 100 : ℝ) using 1; ring

/-- Unconditional traveling-wave witness for Lie Step 1 (`IsLieStep1Solution`) in the free-flow
regime ($\alpha = 1$, $N_d = 8$, $\Omega = \mathbb{R}^2$, $[t_0, t_1] = [0, 1]$). -/
theorem exists_nontrivial_lieStep1Solution :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ,
      IsLieStep1Solution 1 f Set.univ 0 1 ∧ (∀ t x, localDensity f t x ≤ 1 / 5) ∧
      (∀ t x i, 0 < f t x i) ∧ f 0 (EuclideanSpace.single 0 (Real.pi / 2)) 0 ≠ f 0 0 0 := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun t x i ↦
    (1 / 100 : ℝ) * (1 + (1 / 2) * Real.sin (x 0 - Real.cos (discreteAngle 8 i) * t))
  have hρ : ∀ t x, localDensity f t x ≤ 1 / 5 := fun t x ↦ by
    have hterm : ∀ i : Fin 8, f t x i ≤ 3 / 200 := fun i ↦ by
      have hs := Real.sin_le_one (x 0 - Real.cos (discreteAngle 8 i) * t); dsimp only [f]; linarith
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp; norm_num)
  have hspeed : ∀ t x, walkingSpeed 1 (localDensity f t x) = 1 := fun t x ↦
    walkingSpeed_of_le (by rw [criticalDensity_def]; linarith [hρ t x])
  refine ⟨f, fun t _ x _ i ↦ ?_, hρ, fun t x i ↦ ?_, by simp [f, Real.sin_pi_div_two]⟩
  · set c : ℝ := Real.cos (discreteAngle 8 i)
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    obtain ⟨h1, h2⟩ := hasDerivAt_travelingWave c (x 0) t
    have hspatial : HasDerivAt (fun s : ℝ ↦ crowdFluxVec 1 f t (x + s • e0) i 0)
        (c * ((1 / 100 : ℝ) * ((1 / 2) * Real.cos (x 0 - c * t)))) 0 :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp only [crowdFluxVec_apply_zero, hspeed, one_mul, f, c, e0, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one])
    have hd : lineDeriv ℝ (fun y ↦ crowdFluxVec 1 f t y i 0) x e0 =
        c * ((1 / 100 : ℝ) * ((1 / 2) * Real.cos (x 0 - c * t))) := hspatial.deriv
    refine ⟨hspatial.differentiableAt, ?_⟩
    change HasDerivWithinAt (fun s ↦ f s x i)
      (-lineDeriv ℝ (fun y ↦ crowdFluxVec 1 f t y i 0) x e0) (Set.Icc 0 1) t
    rw [hd]; exact h2.hasDerivWithinAt
  · have hs := Real.neg_one_le_sin (x 0 -
      Real.cos (discreteAngle 8 i) * t); dsimp only [f]; linarith

/-- Unconditional traveling-wave witness for Lie Step 2 (`IsLieStep2Solution`) in the free-flow
regime ($\alpha = 1$, $N_d = 8$, $\Omega = \mathbb{R}^2$, $[t_0, t_1] = [0, 1]$). -/
theorem exists_nontrivial_lieStep2Solution :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ,
      IsLieStep2Solution 1 f Set.univ 0 1 ∧ (∀ t x, localDensity f t x ≤ 1 / 5) ∧
      (∀ t x i, 0 < f t x i) ∧ f 0 (EuclideanSpace.single 1 (Real.pi / 2)) 0 ≠ f 0 0 0 := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun t x i ↦
    (1 / 100 : ℝ) * (1 + (1 / 2) * Real.sin (x 1 - Real.sin (discreteAngle 8 i) * t))
  have hρ : ∀ t x, localDensity f t x ≤ 1 / 5 := fun t x ↦ by
    have hterm : ∀ i : Fin 8, f t x i ≤ 3 / 200 := fun i ↦ by
      have hs := Real.sin_le_one (x 1 - Real.sin (discreteAngle 8 i) * t); dsimp only [f]; linarith
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp; norm_num)
  have hspeed : ∀ t x, walkingSpeed 1 (localDensity f t x) = 1 := fun t x ↦
    walkingSpeed_of_le (by rw [criticalDensity_def]; linarith [hρ t x])
  refine ⟨f, fun t _ x _ i ↦ ?_, hρ, fun t x i ↦ ?_, by simp [f, Real.sin_pi_div_two]⟩
  · set c : ℝ := Real.sin (discreteAngle 8 i)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    obtain ⟨h1, h2⟩ := hasDerivAt_travelingWave c (x 1) t
    have hspatial : HasDerivAt (fun s : ℝ ↦ crowdFluxVec 1 f t (x + s • e1) i 1)
        (c * ((1 / 100 : ℝ) * ((1 / 2) * Real.cos (x 1 - c * t)))) 0 :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp only [crowdFluxVec_apply_one, hspeed, one_mul, f, c, e1, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one])
    have hd : lineDeriv ℝ (fun y ↦ crowdFluxVec 1 f t y i 1) x e1 =
        c * ((1 / 100 : ℝ) * ((1 / 2) * Real.cos (x 1 - c * t))) := hspatial.deriv
    refine ⟨hspatial.differentiableAt, ?_⟩
    change HasDerivWithinAt (fun s ↦ f s x i)
      (-lineDeriv ℝ (fun y ↦ crowdFluxVec 1 f t y i 1) x e1) (Set.Icc 0 1) t
    rw [hd]; exact h2.hasDerivWithinAt
  · have hs := Real.neg_one_le_sin (x 1 -
      Real.sin (discreteAngle 8 i) * t); dsimp only [f]; linarith

/-- Unconditional equilibrium witness for Lie Step 3 (`IsLieStep3Solution`) on
$\Omega = \mathbb{R}^2$, $[t_0, t_1] = [0, 1]$, $\alpha = 1$, and $N_d = 8$. -/
theorem exists_nontrivial_lieStep3Solution :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
      (θG : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
      (θP : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ),
      IsLieStep3Solution (fun t x h i ↦ wallTransitionProb 1 (θG t x h) h i)
        (fun t x h k i ↦ pedTransitionProb 1 (θP t x h k) (localDensity f t x) h i)
        f Set.univ 0 1 ∧
      (∀ t x, localDensity f t x = 1 / 2) ∧ (∀ t x i, 0 < f t x i) := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun _ _ _ ↦ (1 / 16 : ℝ)
  let θG : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun _ _ h ↦ discreteAngle 8 h
  let θP : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ := fun _ _ h _ ↦ discreteAngle 8 h
  have hρ : ∀ t x, localDensity f t x = 1 / 2 := fun t x ↦ by simp [localDensity_def, f]; norm_num
  refine ⟨f, θG, θP, fun t _ x _ i ↦ ?_, hρ, fun _ _ _ ↦ by norm_num [f]⟩
  have hop : totalInteractionOp (fun h j ↦ wallTransitionProb 1 (θG t x h) h j)
      (fun h k j ↦ pedTransitionProb 1 (θP t x h k) (localDensity f t x) h j) (f t x) i = 0 := by
    simp only [totalInteractionOp_def, geomInteractionOp_def, pedInteractionOp_def, θG, θP,
      wallTransitionProb_self_angle, pedTransitionProb_self_angle, f, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, zero_add]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [hop]; exact hasDerivWithinAt_const t (Set.Icc 0 1) (1 / 16 : ℝ)

end LieSplitting

/-! ### 2. 2D Cell Averages, Conservative Lax–Friedrichs Scheme, and CFL Stability -/

section FiniteVolumeDiscretization

/-- Two-dimensional cell average on cell $(p, q)$ via iterated 1D `cellAverageInt`. -/
noncomputable def crowdCellAvg2D (dx dy : ℝ) (φ : ℝ → ℝ → ℝ) (p q : ℤ) : ℝ :=
  NumericalAnalysis.FiniteVolume.cellAverageInt dy
    (fun y ↦ NumericalAnalysis.FiniteVolume.cellAverageInt dx (fun x ↦ φ x y) p) q

theorem crowdCellAvg2D_def (dx dy : ℝ) (φ : ℝ → ℝ → ℝ) (p q : ℤ) :
    crowdCellAvg2D dx dy φ p q = (dx * dy)⁻¹ *
      ∫ y in (((q : ℝ) - 1 / 2) * dy)..(((q : ℝ) + 1 / 2) * dy),
        ∫ x in (((p : ℝ) - 1 / 2) * dx)..(((p : ℝ) + 1 / 2) * dx), φ x y := by
  simp only [crowdCellAvg2D, NumericalAnalysis.FiniteVolume.cellAverageInt_def,
    NumericalAnalysis.FiniteVolume.cellLeftEdge_def,
    NumericalAnalysis.FiniteVolume.cellRightEdge_def, smul_eq_mul,
    intervalIntegral.integral_const_mul, mul_inv_rev]; ring

theorem crowdCellAvg2D_const {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (c : ℝ) (p q : ℤ) :
    crowdCellAvg2D dx dy (fun _ _ ↦ c) p q = c := by
  simp [crowdCellAvg2D, NumericalAnalysis.FiniteVolume.cellAverageInt_const hdx,
    NumericalAnalysis.FiniteVolume.cellAverageInt_const hdy]

/-- Conservative Lax–Friedrichs numerical flux in the $x$-direction. -/
noncomputable def crowdLFNumFluxX (τ dx α θ ρL ρR ΦL ΦR : ℝ) : ℝ :=
  (dx / (2 * τ)) * (ΦL - ΦR) +
    (1 / 2) * ((walkingSpeed α ρL * Real.cos θ) * ΦL + (walkingSpeed α ρR * Real.cos θ) * ΦR)
theorem crowdLFNumFluxX_def (τ dx α θ ρL ρR ΦL ΦR : ℝ) :
    crowdLFNumFluxX τ dx α θ ρL ρR ΦL ΦR = (dx / (2 * τ)) * (ΦL - ΦR) +
      (1 / 2) * ((walkingSpeed α ρL * Real.cos θ) * ΦL + (walkingSpeed α ρR * Real.cos θ) * ΦR) :=
        rfl

/-- Conservative Lax–Friedrichs numerical flux in the $y$-direction. -/
noncomputable def crowdLFNumFluxY (τ dy α θ ρB ρT ΦB ΦT : ℝ) : ℝ :=
  (dy / (2 * τ)) * (ΦB - ΦT) +
    (1 / 2) * ((walkingSpeed α ρB * Real.sin θ) * ΦB + (walkingSpeed α ρT * Real.sin θ) * ΦT)
theorem crowdLFNumFluxY_def (τ dy α θ ρB ρT ΦB ΦT : ℝ) :
    crowdLFNumFluxY τ dy α θ ρB ρT ΦB ΦT = (dy / (2 * τ)) * (ΦB - ΦT) +
      (1 / 2) * ((walkingSpeed α ρB * Real.sin θ) * ΦB + (walkingSpeed α ρT * Real.sin θ) * ΦT) :=
        rfl

@[simp, grind =]
theorem crowdLFNumFluxX_self (τ dx α θ ρ Φ : ℝ) :
    crowdLFNumFluxX τ dx α θ ρ ρ Φ Φ = (walkingSpeed α ρ * Real.cos θ) * Φ := by
  rw [crowdLFNumFluxX_def, sub_self, mul_zero, zero_add]; ring

@[simp, grind =]
theorem crowdLFNumFluxY_self (τ dy α θ ρ Φ : ℝ) :
    crowdLFNumFluxY τ dy α θ ρ ρ Φ Φ = (walkingSpeed α ρ * Real.sin θ) * Φ := by
  rw [crowdLFNumFluxY_def, sub_self, mul_zero, zero_add]; ring

/-- Bridge to `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` in $x$ for $\tau \ne 0$. -/
theorem crowdLFNumFluxX_eq_laxFriedrichsFlux {τ : ℝ} (hτ : τ ≠ 0) (dx α θ ρ ΦL ΦR : ℝ) :
    crowdLFNumFluxX τ dx α θ ρ ρ ΦL ΦR = NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
      (fun u ↦ (walkingSpeed α ρ * Real.cos θ) * u) (dx / τ) ΦL ΦR := by
  simp only [crowdLFNumFluxX_def, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def,
    smul_eq_mul]; field_simp [hτ]; ring

/-- Bridge to `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` in $y$ for $\tau \ne 0$. -/
theorem crowdLFNumFluxY_eq_laxFriedrichsFlux {τ : ℝ} (hτ : τ ≠ 0) (dy α θ ρ ΦB ΦT : ℝ) :
    crowdLFNumFluxY τ dy α θ ρ ρ ΦB ΦT = NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
      (fun u ↦ (walkingSpeed α ρ * Real.sin θ) * u) (dy / τ) ΦB ΦT := by
  simp only [crowdLFNumFluxY_def, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def,
    smul_eq_mul]; field_simp [hτ]; ring

/-- Discrete Step 1 conservative Lax–Friedrichs update in $x$ on grid cell `(p, q)`. -/
noncomputable def discreteCrowdStep1 (τ dx α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ) (p q : ℤ) : ℝ :=
  NumericalAnalysis.FiniteVolume.conservativeUpdate τ dx (fun p' ↦ Φ p' q)
    (fun p' ↦ crowdLFNumFluxX τ dx α θ (ρGrid p' q) (ρGrid (p' + 1) q) (Φ p' q) (Φ (p' + 1) q)) p
theorem discreteCrowdStep1_def (τ dx α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ) (p q : ℤ) :
    discreteCrowdStep1 τ dx α θ ρGrid Φ p q = Φ p q - (τ / dx) *
      (crowdLFNumFluxX τ dx α θ (ρGrid p q) (ρGrid (p + 1) q) (Φ p q) (Φ (p + 1) q) -
        crowdLFNumFluxX τ dx α θ (ρGrid (p - 1) q) (ρGrid p q) (Φ (p - 1) q) (Φ p q)) := by
  simp only [discreteCrowdStep1, NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    smul_eq_mul, sub_add_cancel]

/-- Discrete Step 2 conservative Lax–Friedrichs update in $y$ on grid cell `(p, q)`. -/
noncomputable def discreteCrowdStep2 (τ dy α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ) (p q : ℤ) : ℝ :=
  NumericalAnalysis.FiniteVolume.conservativeUpdate τ dy (fun q' ↦ Φ p q')
    (fun q' ↦ crowdLFNumFluxY τ dy α θ (ρGrid p q') (ρGrid p (q' + 1)) (Φ p q') (Φ p (q' + 1))) q
theorem discreteCrowdStep2_def (τ dy α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ) (p q : ℤ) :
    discreteCrowdStep2 τ dy α θ ρGrid Φ p q = Φ p q - (τ / dy) *
      (crowdLFNumFluxY τ dy α θ (ρGrid p q) (ρGrid p (q + 1)) (Φ p q) (Φ p (q + 1)) -
        crowdLFNumFluxY τ dy α θ (ρGrid p (q - 1)) (ρGrid p q) (Φ p (q - 1)) (Φ p q)) := by
  simp only [discreteCrowdStep2, NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    smul_eq_mul, sub_add_cancel]

/-- Discrete Step 3 forward-Euler interaction update on grid cell `(p, q)`. -/
def discreteCrowdStep3 {Nd : ℕ} (τ : ℝ) (A : ℤ → ℤ → Fin Nd → Fin Nd → ℝ)
    (B : ℤ → ℤ → Fin Nd → Fin Nd → Fin Nd → ℝ) (F : ℤ → ℤ → Fin Nd → ℝ)
    (p q : ℤ) (i : Fin Nd) : ℝ := F p q i + τ * totalInteractionOp (A p q) (B p q) (F p q) i
theorem discreteCrowdStep3_def {Nd : ℕ} (τ : ℝ) (A : ℤ → ℤ → Fin Nd → Fin Nd → ℝ)
    (B : ℤ → ℤ → Fin Nd → Fin Nd → Fin Nd → ℝ) (F : ℤ → ℤ → Fin Nd → ℝ) (p q : ℤ) (i : Fin Nd) :
    discreteCrowdStep3 τ A B F p q i = F p q i + τ * totalInteractionOp (A p q) (B p q) (F p q) i :=
  rfl

/-- Courant–Friedrichs–Lewy (CFL) condition for the 2D crowd splitting scheme. -/
def SatisfiesCrowdCFL (τ dx dy : ℝ) : Prop := 0 < τ ∧ 0 < dx ∧ 0 < dy ∧ max (τ / dx) (τ / dy) ≤ 1
@[simp, grind =]
theorem satisfiesCrowdCFL_iff (τ dx dy : ℝ) :
    SatisfiesCrowdCFL τ dx dy ↔ 0 < τ ∧ 0 < dx ∧ 0 < dy ∧ max (τ / dx) (τ / dy) ≤ 1 := Iff.rfl

/-- Equivalence between `SatisfiesCrowdCFL τ dx dy` and 1D `SatisfiesCFLCondition` in $x, y$. -/
theorem satisfiesCrowdCFL_iff_satisfiesCFLCondition (τ dx dy : ℝ) :
    SatisfiesCrowdCFL τ dx dy ↔
      NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition τ dx 1 1 ∧
      NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition τ dy 1 1 := by
  rw [satisfiesCrowdCFL_iff, NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff,
    NumericalAnalysis.FiniteVolume.satisfiesCFLCondition_iff, max_le_iff]
  refine ⟨fun ⟨hτ, hdx, hdy, hcx, hcy⟩ ↦
    ⟨⟨hτ, hdx, zero_le_one, zero_lt_one, le_rfl, by simpa using (div_le_one hdx).mp hcx⟩,
     ⟨hτ, hdy, zero_le_one, zero_lt_one, le_rfl, by simpa using (div_le_one hdy).mp hcy⟩⟩,
    fun ⟨⟨hτ, hdx, _, _, _, hcx⟩, ⟨_, hdy, _, _, _, hcy⟩⟩ ↦
    ⟨hτ, hdx, hdy, (div_le_one hdx).mpr (by simpa using hcx),
      (div_le_one hdy).mpr (by simpa using hcy)⟩⟩

/-- Neighbor-stencil reduction of `discreteCrowdStep1` when $\tau \ne 0$ and $\Delta x \ne 0$. -/
theorem discreteCrowdStep1_eq_stencil {τ dx : ℝ} (hτ : τ ≠ 0) (hdx : dx ≠ 0)
    (α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ) (p q : ℤ) :
    discreteCrowdStep1 τ dx α θ ρGrid Φ p q =
      (1 / 2) * (1 + (τ / dx) * (walkingSpeed α (ρGrid (p - 1) q) * Real.cos θ)) * Φ (p - 1) q +
      (1 / 2) * (1 - (τ / dx) * (walkingSpeed α (ρGrid (p + 1) q) * Real.cos θ)) * Φ (p + 1) q := by
  rw [discreteCrowdStep1_def, crowdLFNumFluxX_def, crowdLFNumFluxX_def]; field_simp [hτ, hdx]; ring

/-- Neighbor-stencil reduction of `discreteCrowdStep2` when $\tau \ne 0$ and $\Delta y \ne 0$. -/
theorem discreteCrowdStep2_eq_stencil {τ dy : ℝ} (hτ : τ ≠ 0) (hdy : dy ≠ 0)
    (α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ) (p q : ℤ) :
    discreteCrowdStep2 τ dy α θ ρGrid Φ p q =
      (1 / 2) * (1 + (τ / dy) * (walkingSpeed α (ρGrid p (q - 1)) * Real.sin θ)) * Φ p (q - 1) +
      (1 / 2) * (1 - (τ / dy) * (walkingSpeed α (ρGrid p (q + 1)) * Real.sin θ)) * Φ p (q + 1) := by
  rw [discreteCrowdStep2_def, crowdLFNumFluxY_def, crowdLFNumFluxY_def]; field_simp [hτ, hdy]; ring

/-- Exact discrete mass conservation for Step 1 over `Finset.Icc 1 (Nx - 1) × Finset.Icc 1 (Ny - 1)`
up to left/right $x$-boundary fluxes ($2 \le N_x$). -/
theorem sum_discreteCrowdStep1_Icc (τ dx α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ)
    (Ny : ℤ) {Nx : ℤ} (hx : 2 ≤ Nx) :
    ∑ p ∈ Finset.Icc 1 (Nx - 1), ∑ q ∈ Finset.Icc 1 (Ny - 1),
        discreteCrowdStep1 τ dx α θ ρGrid Φ p q =
      (∑ p ∈ Finset.Icc 1 (Nx - 1), ∑ q ∈ Finset.Icc 1 (Ny - 1), Φ p q) -
        (τ / dx) * ∑ q ∈ Finset.Icc 1 (Ny - 1),
          (crowdLFNumFluxX τ dx α θ (ρGrid (Nx - 1) q) (ρGrid Nx q) (Φ (Nx - 1) q) (Φ Nx q) -
            crowdLFNumFluxX τ dx α θ (ρGrid 0 q) (ρGrid 1 q) (Φ 0 q) (Φ 1 q)) := by
  rw [Finset.sum_comm]
  have hinner : ∀ q ∈ Finset.Icc 1 (Ny - 1),
      ∑ p ∈ Finset.Icc 1 (Nx - 1), discreteCrowdStep1 τ dx α θ ρGrid Φ p q =
        (∑ p ∈ Finset.Icc 1 (Nx - 1), Φ p q) - (τ / dx) *
          (crowdLFNumFluxX τ dx α θ (ρGrid (Nx - 1) q) (ρGrid Nx q) (Φ (Nx - 1) q) (Φ Nx q) -
            crowdLFNumFluxX τ dx α θ (ρGrid 0 q) (ρGrid 1 q) (Φ 0 q) (Φ 1 q)) := fun q _ ↦ by
    have h := NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate τ dx (fun p' ↦ Φ p' q)
      (fun p' ↦ crowdLFNumFluxX τ dx α θ (ρGrid p' q) (ρGrid (p' + 1) q) (Φ p' q) (Φ (p' + 1) q))
      (by omega : (1 : ℤ) ≤ Nx - 1)
    simpa only [discreteCrowdStep1, smul_eq_mul, sub_add_cancel,
      show (1 : ℤ) - 1 = 0 by omega, zero_add] using h
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]

/-- Exact discrete mass conservation for Step 2 over `Finset.Icc 1 (Nx - 1) × Finset.Icc 1 (Ny - 1)`
up to bottom/top $y$-boundary fluxes ($2 \le N_y$). -/
theorem sum_discreteCrowdStep2_Icc (τ dy α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ)
    (Nx : ℤ) {Ny : ℤ} (hy : 2 ≤ Ny) :
    ∑ p ∈ Finset.Icc 1 (Nx - 1), ∑ q ∈ Finset.Icc 1 (Ny - 1),
        discreteCrowdStep2 τ dy α θ ρGrid Φ p q =
      (∑ p ∈ Finset.Icc 1 (Nx - 1), ∑ q ∈ Finset.Icc 1 (Ny - 1), Φ p q) -
        (τ / dy) * ∑ p ∈ Finset.Icc 1 (Nx - 1),
          (crowdLFNumFluxY τ dy α θ (ρGrid p (Ny - 1)) (ρGrid p Ny) (Φ p (Ny - 1)) (Φ p Ny) -
            crowdLFNumFluxY τ dy α θ (ρGrid p 0) (ρGrid p 1) (Φ p 0) (Φ p 1)) := by
  have hinner : ∀ p ∈ Finset.Icc 1 (Nx - 1),
      ∑ q ∈ Finset.Icc 1 (Ny - 1), discreteCrowdStep2 τ dy α θ ρGrid Φ p q =
        (∑ q ∈ Finset.Icc 1 (Ny - 1), Φ p q) - (τ / dy) *
          (crowdLFNumFluxY τ dy α θ (ρGrid p (Ny - 1)) (ρGrid p Ny) (Φ p (Ny - 1)) (Φ p Ny) -
            crowdLFNumFluxY τ dy α θ (ρGrid p 0) (ρGrid p 1) (Φ p 0) (Φ p 1)) := fun p _ ↦ by
    have h := NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate τ dy (fun q' ↦ Φ p q')
      (fun q' ↦ crowdLFNumFluxY τ dy α θ (ρGrid p q') (ρGrid p (q' + 1)) (Φ p q') (Φ p (q' + 1)))
      (by omega : (1 : ℤ) ≤ Ny - 1)
    simpa only [discreteCrowdStep2, smul_eq_mul, sub_add_cancel,
      show (1 : ℤ) - 1 = 0 by omega, zero_add] using h
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Exact discrete mass conservation for Step 1 under periodic $x$-boundary fluxes. -/
theorem sum_discreteCrowdStep1_Icc_periodic (τ dx α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ)
    {Nx Ny : ℤ} (hx : 2 ≤ Nx)
    (hPer : ∀ q ∈ Finset.Icc 1 (Ny - 1),
      crowdLFNumFluxX τ dx α θ (ρGrid (Nx - 1) q) (ρGrid Nx q) (Φ (Nx - 1) q) (Φ Nx q) =
        crowdLFNumFluxX τ dx α θ (ρGrid 0 q) (ρGrid 1 q) (Φ 0 q) (Φ 1 q)) :
    ∑ p ∈ Finset.Icc 1 (Nx - 1), ∑ q ∈ Finset.Icc 1 (Ny - 1),
        discreteCrowdStep1 τ dx α θ ρGrid Φ p q =
      ∑ p ∈ Finset.Icc 1 (Nx - 1), ∑ q ∈ Finset.Icc 1 (Ny - 1), Φ p q := by
  rw [Finset.sum_comm]
  have hinner : ∀ q ∈ Finset.Icc 1 (Ny - 1),
      ∑ p ∈ Finset.Icc 1 (Nx - 1), discreteCrowdStep1 τ dx α θ ρGrid Φ p q =
        ∑ p ∈ Finset.Icc 1 (Nx - 1), Φ p q := fun q hq ↦ by
    refine NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate_eq_of_flux_eq τ dx
      (fun p' ↦ Φ p' q) (fun p' ↦ crowdLFNumFluxX τ dx α θ (ρGrid p' q) (ρGrid (p' + 1) q)
        (Φ p' q) (Φ (p' + 1) q)) (by omega : (1 : ℤ) ≤ Nx - 1) ?_
    simpa only [sub_add_cancel, show (1 : ℤ) - 1 = 0 by omega, zero_add] using hPer q hq
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

/-- Exact discrete mass conservation for Step 2 under periodic $y$-boundary fluxes. -/
theorem sum_discreteCrowdStep2_Icc_periodic (τ dy α θ : ℝ) (ρGrid Φ : ℤ → ℤ → ℝ)
    {Nx Ny : ℤ} (hy : 2 ≤ Ny)
    (hPer : ∀ p ∈ Finset.Icc 1 (Nx - 1),
      crowdLFNumFluxY τ dy α θ (ρGrid p (Ny - 1)) (ρGrid p Ny) (Φ p (Ny - 1)) (Φ p Ny) =
        crowdLFNumFluxY τ dy α θ (ρGrid p 0) (ρGrid p 1) (Φ p 0) (Φ p 1)) :
    ∑ p ∈ Finset.Icc 1 (Nx - 1), ∑ q ∈ Finset.Icc 1 (Ny - 1),
        discreteCrowdStep2 τ dy α θ ρGrid Φ p q =
      ∑ p ∈ Finset.Icc 1 (Nx - 1), ∑ q ∈ Finset.Icc 1 (Ny - 1), Φ p q := by
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  refine NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate_eq_of_flux_eq τ dy
    (fun q' ↦ Φ p q') (fun q' ↦ crowdLFNumFluxY τ dy α θ (ρGrid p q') (ρGrid p (q' + 1))
      (Φ p q') (Φ p (q' + 1))) (by omega : (1 : ℤ) ≤ Ny - 1) ?_
  simpa only [sub_add_cancel, show (1 : ℤ) - 1 = 0 by omega, zero_add] using hPer p hp

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)

private lemma lf_stencil_nonneg {c vL vR ΦL ΦR : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hvL : |vL| ≤ 1) (hvR : |vR| ≤ 1) (hΦL : 0 ≤ ΦL) (hΦR : 0 ≤ ΦR) :
    0 ≤ (1 / 2) * (1 + c * vL) * ΦL + (1 / 2) * (1 - c * vR) * ΦR := by
  have hc : |c| ≤ 1 := by rwa [abs_of_nonneg hc0]
  exact add_nonneg (mul_nonneg (by linarith [(abs_le.mp (abs_mul_le_one hc hvL)).1]) hΦL)
    (mul_nonneg (by linarith [(abs_le.mp (abs_mul_le_one hc hvR)).2]) hΦR)

private lemma abs_speed_trig_le_one {α ρ trig : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hρ : ρ ∈ Set.Icc 0 1) (ht : |trig| ≤ 1) : |walkingSpeed α ρ * trig| ≤ 1 :=
  abs_mul_le_one (abs_walkingSpeed_le_one hα hρ) ht

/-- Positivity preservation for Step 1 under `SatisfiesCrowdCFL τ dx dy`, $\alpha \in [0, 1]$,
$\rho_{p, q} \in [0, 1]$, and $\Phi_{p, q} \ge 0$. -/
theorem discreteCrowdStep1_nonneg {τ dx dy α θ : ℝ} {ρGrid Φ : ℤ → ℤ → ℝ}
    (hcfl : SatisfiesCrowdCFL τ dx dy) (hα : α ∈ Set.Icc 0 1)
    (hρ : ∀ p q, ρGrid p q ∈ Set.Icc 0 1) (hΦ : ∀ p q, 0 ≤ Φ p q) (p q : ℤ) :
    0 ≤ discreteCrowdStep1 τ dx α θ ρGrid Φ p q := by
  rw [discreteCrowdStep1_eq_stencil hcfl.1.ne' hcfl.2.1.ne']
  exact lf_stencil_nonneg (div_nonneg hcfl.1.le hcfl.2.1.le)
    ((le_max_left (τ / dx) (τ / dy)).trans hcfl.2.2.2)
    (abs_speed_trig_le_one hα (hρ (p - 1) q) (Real.abs_cos_le_one θ))
    (abs_speed_trig_le_one hα (hρ (p + 1) q) (Real.abs_cos_le_one θ)) (hΦ (p - 1) q) (hΦ (p + 1) q)

/-- Positivity preservation for Step 2 under `SatisfiesCrowdCFL τ dx dy`, $\alpha \in [0, 1]$,
$\rho_{p, q} \in [0, 1]$, and $\Phi_{p, q} \ge 0$. -/
theorem discreteCrowdStep2_nonneg {τ dx dy α θ : ℝ} {ρGrid Φ : ℤ → ℤ → ℝ}
    (hcfl : SatisfiesCrowdCFL τ dx dy) (hα : α ∈ Set.Icc 0 1)
    (hρ : ∀ p q, ρGrid p q ∈ Set.Icc 0 1) (hΦ : ∀ p q, 0 ≤ Φ p q) (p q : ℤ) :
    0 ≤ discreteCrowdStep2 τ dy α θ ρGrid Φ p q := by
  rw [discreteCrowdStep2_eq_stencil hcfl.1.ne' hcfl.2.2.1.ne']
  exact lf_stencil_nonneg (div_nonneg hcfl.1.le hcfl.2.2.1.le)
    ((le_max_right (τ / dx) (τ / dy)).trans hcfl.2.2.2)
    (abs_speed_trig_le_one hα (hρ p (q - 1)) (Real.abs_sin_le_one θ))
    (abs_speed_trig_le_one hα (hρ p (q + 1)) (Real.abs_sin_le_one θ)) (hΦ p (q - 1)) (hΦ p (q + 1))

/-- Exact pointwise local density invariance during Discrete Step 3 for row-stochastic `A, B`. -/
theorem sum_discreteCrowdStep3_eq {Nd : ℕ} (τ : ℝ)
    {A : ℤ → ℤ → Fin Nd → Fin Nd → ℝ} {B : ℤ → ℤ → Fin Nd → Fin Nd → Fin Nd → ℝ}
    (hA : ∀ p q h, ∑ i : Fin Nd, A p q h i = 1) (hB : ∀ p q h k, ∑ i : Fin Nd, B p q h k i = 1)
    (F : ℤ → ℤ → Fin Nd → ℝ) (p q : ℤ) :
    ∑ i : Fin Nd, discreteCrowdStep3 τ A B F p q i = ∑ i : Fin Nd, F p q i := by
  simp_rw [discreteCrowdStep3_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_totalInteractionOp_eq_zero (hA p q) (hB p q) (F p q), mul_zero, add_zero]

/-- Specialization of Discrete Step 3 local density invariance to `wallTransitionProb` and
`pedTransitionProb`. -/
theorem sum_discreteCrowdStep3_wall_ped_eq {Nd : ℕ} (τ α : ℝ) (θG : ℤ → ℤ → Fin Nd → ℝ)
    (θP : ℤ → ℤ → Fin Nd → Fin Nd → ℝ) (F : ℤ → ℤ → Fin Nd → ℝ) (p q : ℤ) :
    ∑ i : Fin Nd, discreteCrowdStep3 τ (fun p q h i ↦ wallTransitionProb α (θG p q h) h i)
      (fun p q h k i ↦ pedTransitionProb α (θP p q h k) (∑ j : Fin Nd, F p q j) h i)
      F p q i = ∑ i : Fin Nd, F p q i :=
  sum_discreteCrowdStep3_eq τ (fun p q h ↦ sum_wallTransitionProb α (θG p q h) h)
    (fun p q h k ↦ sum_pedTransitionProb α (θP p q h k) (∑ j : Fin Nd, F p q j) h) F p q

/-- Nonnegativity preservation for Discrete Step 3 whenever `A, B` are nonnegative, $F_{p,q} \ge 0$,
$\rho_{p,q} \in [0, 1]$, and $\tau((1 - \rho_{p,q}) + \rho_{p,q}^2) \le 1$. -/
theorem discreteCrowdStep3_nonneg {Nd : ℕ} {τ : ℝ}
    {A : ℤ → ℤ → Fin Nd → Fin Nd → ℝ} {B : ℤ → ℤ → Fin Nd → Fin Nd → Fin Nd → ℝ}
    {F : ℤ → ℤ → Fin Nd → ℝ} {p q : ℤ} (hτ : 0 ≤ τ)
    (hA_nonneg : ∀ h i, 0 ≤ A p q h i) (hB_nonneg : ∀ h k i, 0 ≤ B p q h k i)
    (hF : ∀ i, 0 ≤ F p q i) (hρ : ∑ j : Fin Nd, F p q j ∈ Set.Icc 0 1)
    (hstep : τ * ((1 - ∑ j : Fin Nd, F p q j) + (∑ j : Fin Nd, F p q j) ^ 2) ≤ 1)
    (i : Fin Nd) : 0 ≤ discreteCrowdStep3 τ A B F p q i := by
  let ρ := ∑ j : Fin Nd, F p q j
  have hG_gain : 0 ≤ geomInteractionRate ρ * ∑ h : Fin Nd, A p q h i * F p q h :=
    mul_nonneg (sub_nonneg.mpr hρ.2) (Finset.sum_nonneg fun h _ ↦ mul_nonneg (hA_nonneg h i) (hF h))
  have hP_gain : 0 ≤ pedInteractionRate ρ *
      ∑ h : Fin Nd, ∑ k : Fin Nd, B p q h k i * F p q h * F p q k :=
    mul_nonneg hρ.1 (Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hB_nonneg h k i) (hF h)) (hF k))
  have hrew : discreteCrowdStep3 τ A B F p q i = (1 - τ * ((1 - ρ) + ρ ^ 2)) * F p q i +
      τ * (geomInteractionRate ρ * ∑ h : Fin Nd, A p q h i * F p q h) +
      τ * (pedInteractionRate ρ * ∑ h : Fin Nd, ∑ k : Fin Nd, B p q h k i * F p q h * F p q k) := by
    rw [discreteCrowdStep3_def, totalInteractionOp_def, geomInteractionOp_def, pedInteractionOp_def,
      geomInteractionRate_def, pedInteractionRate_def]; simp only [ρ]; ring
  rw [hrew]; exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hstep) (hF i))
    (mul_nonneg hτ hG_gain)) (mul_nonneg hτ hP_gain)

/-- Nonnegativity preservation for Discrete Step 3 specialized to `wallTransitionProb` and
`pedTransitionProb`. -/
theorem discreteCrowdStep3_wall_ped_nonneg {Nd : ℕ} {τ α : ℝ} {θG : ℤ → ℤ → Fin Nd → ℝ}
    {θP : ℤ → ℤ → Fin Nd → Fin Nd → ℝ} {F : ℤ → ℤ → Fin Nd → ℝ} {p q : ℤ}
    (hτ : 0 ≤ τ) (hα : α ∈ Set.Icc 0 1) (hG : ∀ h, θG p q h ∈ Set.Ico 0 (2 * Real.pi))
    (hP : ∀ h k, θP p q h k ∈ Set.Ico 0 (2 * Real.pi)) (hF : ∀ i, 0 ≤ F p q i)
    (hρ : ∑ j : Fin Nd, F p q j ∈ Set.Icc 0 1)
    (hstep : τ * ((1 - ∑ j : Fin Nd, F p q j) + (∑ j : Fin Nd, F p q j) ^ 2) ≤ 1)
    (i : Fin Nd) :
    0 ≤ discreteCrowdStep3 τ (fun p q h i ↦ wallTransitionProb α (θG p q h) h i)
      (fun p q h k i ↦ pedTransitionProb α (θP p q h k) (∑ j : Fin Nd, F p q j) h i) F p q i :=
  discreteCrowdStep3_nonneg hτ (fun h j ↦ (wallTransitionProb_mem_Icc hα (hG h) h j).1)
    (fun h k j ↦ (pedTransitionProb_mem_Icc hα hρ (hP h k) h j).1) hF hρ hstep i

end FiniteVolumeDiscretization

/-! ### 3. Hobby Airport Numerical Benchmark Witnesses (Section 2.4) -/

section HobbyAirportBenchmarks

private lemma hobbyAirport_cfl_adm :
    SatisfiesCrowdCFL ((19 / 20 : ℝ) / refTime (275 / 2) 2)
      ((19 / 10 : ℝ) / (275 / 2)) ((19 / 10 : ℝ) / (275 / 2)) := by
  rw [satisfiesCrowdCFL_iff, refTime_hobbyAirport]
  exact ⟨by norm_num, by norm_num, by norm_num, max_le (by norm_num) (by norm_num)⟩

/-- Concrete $N_d = 8$ Hobby Airport benchmark instantiation on the dimensionless spatial mesh
$\Delta x = \Delta y = 1.9 / 137.5$ with CFL-admissible substep $\tau = (1.9 / 2) / T$. -/
theorem hobbyAirport_eightDir_witness :
    let dx := (19 / 10 : ℝ) / (275 / 2)
    let dy := (19 / 10 : ℝ) / (275 / 2)
    let τ := ((19 / 10 : ℝ) / 2) / refTime (275 / 2) 2
    let ρGrid : ℤ → ℤ → ℝ := fun _ _ ↦ 1 / 2
    let Φ : ℤ → ℤ → ℝ := fun _ _ ↦ 1 / 16
    let F : ℤ → ℤ → Fin 8 → ℝ := fun _ _ _ ↦ 1 / 16
    SatisfiesCrowdCFL τ dx dy ∧
      (∑ i : Fin 8, wallTransitionProb 1 (discreteAngle 8 2) 2 i = 1) ∧
      (∑ i : Fin 8, pedTransitionProb 1 (discreteAngle 8 6) (1 / 2) 2 i = 1) ∧
      (0 ≤ discreteCrowdStep1 τ dx 1 (discreteAngle 8 2) ρGrid Φ 0 0) ∧
      (0 ≤ discreteCrowdStep2 τ dy 1 (discreteAngle 8 2) ρGrid Φ 0 0) ∧
      (0 ≤ discreteCrowdStep3 τ
        (fun _ _ h i ↦ wallTransitionProb 1 (discreteAngle 8 (adjNext h)) h i)
        (fun _ _ h _ i ↦ pedTransitionProb 1 (discreteAngle 8 6) (∑ j : Fin 8, F 0 0 j) h i)
        F 0 0 2) ∧
      (∑ i : Fin 8, discreteCrowdStep3 τ
        (fun _ _ h i ↦ wallTransitionProb 1 (discreteAngle 8 (adjNext h)) h i)
        (fun _ _ h _ i ↦ pedTransitionProb 1 (discreteAngle 8 6) (∑ j : Fin 8, F 0 0 j) h i)
        F 0 0 i = ∑ i : Fin 8, F 0 0 i) := by
  dsimp only
  have hcfl : SatisfiesCrowdCFL (((19 / 10 : ℝ) / 2) / refTime (275 / 2) 2)
      ((19 / 10 : ℝ) / (275 / 2)) ((19 / 10 : ℝ) / (275 / 2)) := by
    convert hobbyAirport_cfl_adm using 2; norm_num
  refine ⟨hcfl, sum_wallTransitionProb _ _ _, sum_pedTransitionProb _ _ _ _,
    discreteCrowdStep1_nonneg hcfl ⟨zero_le_one, le_rfl⟩
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ by norm_num) 0 0,
    discreteCrowdStep2_nonneg hcfl ⟨zero_le_one, le_rfl⟩
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ by norm_num) 0 0,
    discreteCrowdStep3_wall_ped_nonneg (by rw [refTime_hobbyAirport]; norm_num)
      ⟨zero_le_one, le_rfl⟩ (fun _ ↦ discreteAngle_mem_Ico _)
      (fun _ _ ↦ discreteAngle_mem_Ico _) (fun _ ↦ by norm_num) ⟨by norm_num, by norm_num⟩
      (by rw [refTime_hobbyAirport]; norm_num) 2,
    sum_discreteCrowdStep3_wall_ped_eq _ _ _ _ _ 0 0⟩

/-- Section 2.4 CFL counterexample for the literal text string $\Delta t = (5.7 / 3) / T$: with
$\Delta x = \Delta y = 1.9 / 137.5$ and $\tau = (5.7 / 3) / T$, $\tau / \Delta x = 2 > 1$, so
`SatisfiesCrowdCFL τ dx dy` fails. -/
theorem not_satisfiesCrowdCFL_hobbyAirport_literal :
    let dx := (19 / 10 : ℝ) / (275 / 2)
    let dy := (19 / 10 : ℝ) / (275 / 2)
    let τ := ((57 / 10 : ℝ) / 3) / refTime (275 / 2) 2
    τ / dx = 2 ∧ ¬ SatisfiesCrowdCFL τ dx dy := by
  dsimp only; rw [satisfiesCrowdCFL_iff, refTime_hobbyAirport]
  refine ⟨by norm_num, fun ⟨_, _, _, hmax⟩ ↦ ?_⟩
  have hle : (((57 / 10 : ℝ) / 3) / (275 / 4)) / ((19 / 10 : ℝ) / (275 / 2)) ≤ 1 :=
    (le_max_left _ _).trans hmax
  norm_num at hle

/-- Spatially non-uniform periodic Lax–Friedrichs witness on the CFL-admissible Hobby Airport mesh
($\Delta x = \Delta y = 1.9 / 137.5$, $\tau = (19 / 20) / T$): a spatially alternating grid
$\Phi_{p, q} \in \{1/8, 1/16\}$ remains nonnegative everywhere after Step 1 and conserves total
discrete mass over `Finset.Icc 1 4 × Finset.Icc 1 4`. -/
theorem hobbyAirport_nonuniform_lf_witness :
    let dx := (19 / 10 : ℝ) / (275 / 2)
    let τ := (19 / 20 : ℝ) / refTime (275 / 2) 2
    let Φ : ℤ → ℤ → ℝ := fun p _ ↦ if p % 2 = 0 then (1 / 8 : ℝ) else (1 / 16 : ℝ)
    let ρGrid : ℤ → ℤ → ℝ := fun _ _ ↦ 1 / 2
    Φ 0 0 ≠ Φ 1 0 ∧
      (∀ p q, 0 ≤ discreteCrowdStep1 τ dx 1 (discreteAngle 8 0) ρGrid Φ p q) ∧
      (∑ p ∈ Finset.Icc 1 4, ∑ q ∈ Finset.Icc 1 4,
        discreteCrowdStep1 τ dx 1 (discreteAngle 8 0) ρGrid Φ p q =
       ∑ p ∈ Finset.Icc 1 4, ∑ q ∈ Finset.Icc 1 4, Φ p q) := by
  dsimp only
  refine ⟨by norm_num, fun p q ↦ discreteCrowdStep1_nonneg hobbyAirport_cfl_adm
      ⟨zero_le_one, le_rfl⟩ (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
      (fun p' _ ↦ by split_ifs <;> norm_num) p q,
    sum_discreteCrowdStep1_Icc_periodic (Nx := 5) (Ny := 5)
      ((19 / 20 : ℝ) / refTime (275 / 2) 2) ((19 / 10 : ℝ) / (275 / 2)) 1
      (discreteAngle 8 0) (fun _ _ ↦ 1 / 2)
      (fun p _ ↦ if p % 2 = 0 then (1 / 8 : ℝ) else (1 / 16 : ℝ))
      (by omega) (fun q _ ↦ by norm_num)⟩

end HobbyAirportBenchmarks

end Papers.arxiv_2103_15151
