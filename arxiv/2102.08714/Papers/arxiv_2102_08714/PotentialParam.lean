module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Some
   geometric properties of nonparametric $\mu$-surfaces in $\mathbb{R}^3$", arXiv:2102.08714,
   https://arxiv.org/abs/2102.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_08714.ConjugateSurface
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Potential `E`, Hessian Positivity, and Gradient Diffeomorphism `Λ`

Formalizes Section 4 (``, `\eqref{param 1}`–`\eqref{conform 5}`, Propositions
`\ref{param prop 1}` and `\ref{conform prop 1}`) and Section 5 (``, Proposition
`\ref{app prop}`, `\eqref{app 1}`–`\eqref{app 3}`) of Bildhauer–Fuchs (`arXiv:2102.08714`):

- `exists_potential_of_conjSurface`: construction of the potential $E \in C^2(\Omega)$ with
  $\nabla E = (-b, a)$ (`\eqref{param 1}`–`\eqref{param 4}`, resolving the sign convention of
  `\eqref{param 2}`–`\eqref{param 3}`).
- `hessian_potential_quadForm_ge` and `hessian_potential_posDef` (Proposition `\ref{param prop 1}`):
  positivity of the Hessian $D^2 E(x)(\eta, \eta) \ge [g(|\nabla u|) - |\nabla u|g'(|\nabla u|)]
  |\eta|^2 > 0$.
- `paramMap`, `det_fderiv_paramMap_eq`, `det_jacobian_paramMap_eq` (`\eqref{conform 4}`),
  `det_jacobian_paramMap_ge`, `det_jacobian_paramMap_ge_add_asympVartheta`
  (Proposition `\ref{conform prop 1}`), `det_jacobian_paramMap_linear_lower_bound`, and
  `det_fderiv_paramMap_linear_lower_bound` (`\eqref{cor 8}`).
- `paramMap_strong_monotone`, `paramMap_expanding`, `paramMap_diffeo_and_ball_subset`,
  `paramMap_diffeo_and_ball_subset_of_conjSurface` (Proposition `\ref{app prop}` / `\eqref{app 1}`),
  and `paramMap_range_eq_univ`: $\Lambda(x) = x + \nabla E(x)$ is a global diffeomorphism onto its
  open image $G = \Lambda(\Omega)$ and maps $B_r(x_0) \subseteq \Omega$ over $B_r(\Lambda(x_0))
  \subseteq G$ (so $\Lambda(\mathbb{R}^2) = \mathbb{R}^2$ when $\Omega = \mathbb{R}^2$).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2102_08714

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Potential `E` with `∇E = (-b, a)` and Proposition `\ref{param prop 1}` -/

/-- Existence of a `C²` potential `E : ℝ² → ℝ` on a convex open set `Ω` with `∂_x E = -b` and
`∂_y E = a` (`\eqref{param 1}`–`\eqref{param 4}`), given a conjugate surface `X^* = (a, b, c)`. -/
theorem exists_potential_of_conjSurface {g : ℝ → ℝ} {u : ℝ² → ℝ} {XStar : ℝ² → ℝ³}
    {Ω : Set ℝ²} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hX : IsConjugateSurface g u XStar Ω) :
    ∃ E : ℝ² → ℝ, ContDiffOn ℝ 2 E Ω ∧
      (∀ x ∈ Ω, MinimalSurface.partialX E x = -XStar x 1 ∧
        MinimalSurface.partialY E x = XStar x 0) ∧
      (∀ x ∈ Ω, MinimalSurface.partialXX E x = betaCoeffX g u x ∧
        MinimalSurface.partialXY E x = betaCoeffY g u x ∧
        MinimalSurface.partialYY E x = -alphaCoeffY g u x) := by
  have hX_pi : ContDiffOn ℝ 2 (fun y : ℝ² ↦ (WithLp.equiv 2 (Fin 3 → ℝ)) (XStar y)) Ω :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      hX.contDiffOn
  have ha_c2 : ContDiffOn ℝ 2 (fun y ↦ XStar y 0) Ω := contDiffOn_pi.mp hX_pi 0
  have hb_c2 : ContDiffOn ℝ 2 (fun y ↦ XStar y 1) Ω := contDiffOn_pi.mp hX_pi 1
  have ha_c1 : ContDiffOn ℝ 1 (fun y ↦ XStar y 0) Ω := ha_c2.of_le one_le_two
  have hb_c1 : ContDiffOn ℝ 1 (fun y ↦ XStar y 1) Ω := hb_c2.of_le one_le_two
  obtain ⟨E, hE⟩ := exists_primitive_of_convex hΩ hconv
    (hb_c1.neg.differentiableOn one_ne_zero)
    (ha_c1.differentiableOn one_ne_zero)
    fun x hx ↦ by
      change MinimalSurface.partialY (-(fun y ↦ XStar y 1)) x =
        MinimalSurface.partialX (fun y ↦ XStar y 0) x
      rw [MinimalSurface.partialY_neg]
      have h1 := (hX.neg_db_eq_beta x hx).2
      have h2 := (hX.neg_da_eq_alpha x hx).1
      rw [alphaCoeffX_eq_neg_betaCoeffY] at h2
      linarith
  have hE_fd : EqOn (fderiv ℝ E)
      (fun x ↦ (-XStar x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (XStar x 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Ω :=
    fun x hx ↦ (hE x hx).fderiv
  have hE_c2 : ContDiffOn ℝ 2 E Ω := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hE x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), ?_⟩
    exact ((hb_c1.neg.smul contDiffOn_const).add (ha_c1.smul contDiffOn_const)).congr hE_fd
  refine ⟨E, hE_c2, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [MinimalSurface.partialX_def, MinimalSurface.partialY_def, hE_fd hx]
    simp [PiLp.proj_apply]
  · have hEx : EqOn (MinimalSurface.partialX E) (fun y ↦ -XStar y 1) Ω := fun y hy ↦ by
      rw [MinimalSurface.partialX_def, hE_fd hy]; simp [PiLp.proj_apply]
    have hEy : EqOn (MinimalSurface.partialY E) (fun y ↦ XStar y 0) Ω := fun y hy ↦ by
      rw [MinimalSurface.partialY_def, hE_fd hy]; simp [PiLp.proj_apply]
    have hExx : MinimalSurface.partialXX E x = betaCoeffX g u x := by
      rw [MinimalSurface.partialXX_def,
        MinimalSurface.partialX_congr_nhds (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hEx),
        show (fun y ↦ -XStar y 1) = -(fun y ↦ XStar y 1) from rfl,
        MinimalSurface.partialX_neg]
      linarith [(hX.neg_db_eq_beta x hx).1]
    have hExy : MinimalSurface.partialXY E x = betaCoeffY g u x := by
      rw [MinimalSurface.partialXY_def,
        MinimalSurface.partialY_congr_nhds (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hEx),
        show (fun y ↦ -XStar y 1) = -(fun y ↦ XStar y 1) from rfl,
        MinimalSurface.partialY_neg]
      linarith [(hX.neg_db_eq_beta x hx).2]
    have hEyy : MinimalSurface.partialYY E x = -alphaCoeffY g u x := by
      rw [MinimalSurface.partialYY_def,
        MinimalSurface.partialY_congr_nhds (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hEy)]
      linarith [(hX.neg_da_eq_alpha x hx).2]
    exact ⟨hExx, hExy, hEyy⟩

/-- Existence of a `C²` potential `E : ℝ² → ℝ` on any simply connected open set `Ω` with
`∂_x E = -b` and `∂_y E = a` (`\eqref{param 1}`–`\eqref{param 4}`), given a conjugate surface
`X^* = (a, b, c)`. -/
theorem exists_potential_of_conjSurface_of_simplyConnected {g : ℝ → ℝ} {u : ℝ² → ℝ}
    {XStar : ℝ² → ℝ³} {Ω : Set ℝ²} (hΩ : IsOpen Ω) (hΩ_sc : IsSimplyConnected Ω)
    (hX : IsConjugateSurface g u XStar Ω) :
    ∃ E : ℝ² → ℝ, ContDiffOn ℝ 2 E Ω ∧
      (∀ x ∈ Ω, MinimalSurface.partialX E x = -XStar x 1 ∧
        MinimalSurface.partialY E x = XStar x 0) ∧
      (∀ x ∈ Ω, MinimalSurface.partialXX E x = betaCoeffX g u x ∧
        MinimalSurface.partialXY E x = betaCoeffY g u x ∧
        MinimalSurface.partialYY E x = -alphaCoeffY g u x) := by
  have hX_pi : ContDiffOn ℝ 2 (fun y : ℝ² ↦ (WithLp.equiv 2 (Fin 3 → ℝ)) (XStar y)) Ω :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      hX.contDiffOn
  have ha_c2 : ContDiffOn ℝ 2 (fun y ↦ XStar y 0) Ω := contDiffOn_pi.mp hX_pi 0
  have hb_c2 : ContDiffOn ℝ 2 (fun y ↦ XStar y 1) Ω := contDiffOn_pi.mp hX_pi 1
  have ha_c1 : ContDiffOn ℝ 1 (fun y ↦ XStar y 0) Ω := ha_c2.of_le one_le_two
  have hb_c1 : ContDiffOn ℝ 1 (fun y ↦ XStar y 1) Ω := hb_c2.of_le one_le_two
  obtain ⟨E, hE_c2, hE_grad⟩ := exists_primitive_of_simplyConnected hΩ hΩ_sc
    hb_c1.neg ha_c1
    fun x hx ↦ by
      change MinimalSurface.partialY (-(fun y ↦ XStar y 1)) x =
        MinimalSurface.partialX (fun y ↦ XStar y 0) x
      rw [MinimalSurface.partialY_neg]
      have h1 := (hX.neg_db_eq_beta x hx).2
      have h2 := (hX.neg_da_eq_alpha x hx).1
      rw [alphaCoeffX_eq_neg_betaCoeffY] at h2
      linarith
  refine ⟨E, hE_c2, hE_grad, fun x hx ↦ ?_⟩
  have hEx : EqOn (MinimalSurface.partialX E) (fun y ↦ -XStar y 1) Ω :=
    fun y hy ↦ (hE_grad y hy).1
  have hEy : EqOn (MinimalSurface.partialY E) (fun y ↦ XStar y 0) Ω :=
    fun y hy ↦ (hE_grad y hy).2
  have hExx : MinimalSurface.partialXX E x = betaCoeffX g u x := by
    rw [MinimalSurface.partialXX_def,
      MinimalSurface.partialX_congr_nhds (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hEx),
      show (fun y ↦ -XStar y 1) = -(fun y ↦ XStar y 1) from rfl,
      MinimalSurface.partialX_neg]
    linarith [(hX.neg_db_eq_beta x hx).1]
  have hExy : MinimalSurface.partialXY E x = betaCoeffY g u x := by
    rw [MinimalSurface.partialXY_def,
      MinimalSurface.partialY_congr_nhds (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hEx),
      show (fun y ↦ -XStar y 1) = -(fun y ↦ XStar y 1) from rfl,
      MinimalSurface.partialY_neg]
    linarith [(hX.neg_db_eq_beta x hx).2]
  have hEyy : MinimalSurface.partialYY E x = -alphaCoeffY g u x := by
    rw [MinimalSurface.partialYY_def,
      MinimalSurface.partialY_congr_nhds (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hEy)]
    linarith [(hX.neg_da_eq_alpha x hx).2]
  exact ⟨hExx, hExy, hEyy⟩

/-- Quadratic form lower bound `\eqref{param 5}`: for any `η ∈ ℝ²`,
`D²E(x)(η, η) ≥ (g(|∇u(x)|) - |∇u(x)| g'(|∇u(x)|)) ‖η‖²`. -/
theorem hessian_potential_quadForm_ge {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ici 0))
    (hg'0 : firstDeriv g 0 = 0) (hg'' : ∀ t > 0, 0 < secondDeriv g t)
    {u : ℝ² → ℝ} {E : ℝ² → ℝ} {x : ℝ²} (hE : ContDiffAt ℝ 2 E x)
    (hExx : MinimalSurface.partialXX E x = betaCoeffX g u x)
    (hExy : MinimalSurface.partialXY E x = betaCoeffY g u x)
    (hEyy : MinimalSurface.partialYY E x = -alphaCoeffY g u x) (η : ℝ²) :
    (g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖) * ‖η‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ E) x η η := by
  have hη : η = η 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      η 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp
  have hbilin : fderiv ℝ (fderiv ℝ E) x η η =
      MinimalSurface.partialXX E x * η 0 ^ 2 +
        2 * MinimalSurface.partialXY E x * η 0 * η 1 +
        MinimalSurface.partialYY E x * η 1 ^ 2 := by
    conv_lhs => rw [hη]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [← MinimalSurface.partialXX_eq_fderiv_fderiv hE,
      ← MinimalSurface.partialXY_eq_fderiv_fderiv hE,
      ← MinimalSurface.partialXY_eq_fderiv_fderiv_swap hE,
      ← MinimalSurface.partialYY_eq_fderiv_fderiv hE]
    ring
  rw [hbilin, hExx, hExy, hEyy]
  simp only [betaCoeffX, betaCoeffY, alphaCoeffY]
  have hxi_nn : 0 ≤ asympXi g ‖∇ u x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (∇ u x)) with h0 | hpos
    · rw [← h0, asympXi_zero]
      have hcont : ContinuousWithinAt (secondDeriv g) (Ioi 0) 0 :=
        ((continuousOn_secondDeriv hg) 0 le_rfl).mono Ioi_subset_Ici_self
      exact ge_of_tendsto hcont <|
        Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ (hg'' s hs).le
    · rw [asympXi_of_ne_zero g hpos.ne']
      refine div_nonneg ?_ hpos.le
      have hmono : StrictMonoOn (firstDeriv g) (Ici 0) := by
        intro a ha b hb hab
        have hcont : ContinuousOn (firstDeriv g) (Icc a b) :=
          (contDiffOn_firstDeriv hg).continuousOn.mono fun z hz ↦ le_trans ha hz.1
        have hdiff : DifferentiableOn ℝ (firstDeriv g) (Ioo a b) := fun s hs ↦
          (hasDerivAt_secondDeriv_of_pos hg (lt_of_le_of_lt ha hs.1)).differentiableAt
            |>.differentiableWithinAt
        obtain ⟨c, ⟨hac, _⟩, hc⟩ := exists_deriv_eq_slope (firstDeriv g) hab hcont hdiff
        have hc_pos : 0 < deriv (firstDeriv g) c := by
          have hcs : 0 < c := lt_of_le_of_lt ha hac
          rw [← firstDeriv_eq_deriv hcs]
          exact hg'' c hcs
        rw [hc, div_pos_iff_of_pos_right (sub_pos.mpr hab), sub_pos] at hc_pos
        exact hc_pos
      have hlt := hmono (le_rfl : (0 : ℝ) ≤ 0) hpos.le hpos
      rw [hg'0] at hlt
      exact hlt.le
  have hsq : 0 ≤ (η 0 * MinimalSurface.partialX u x + η 1 * MinimalSurface.partialY u x) ^ 2 :=
    sq_nonneg _
  have hnorm : ‖η‖ ^ 2 = η 0 ^ 2 + η 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hvartheta : asympXi g ‖∇ u x‖ + asympVartheta g ‖∇ u x‖ =
      g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖ := asympXi_add_asympVartheta g ‖∇ u x‖
  rw [hnorm]
  nlinarith

/-- Proposition `\ref{param prop 1}`: under Assumption `\ref{main ass 1}` and normalization
`\eqref{main 5}`, `D²E(x)` is strictly positive definite at every `x ∈ Ω`. -/
theorem hessian_potential_posDef (g : MuEnergyDensity) (hnorm : g.IsNormalized)
    {u : ℝ² → ℝ} {E : ℝ² → ℝ} {x : ℝ²} (hE : ContDiffAt ℝ 2 E x)
    (hExx : MinimalSurface.partialXX E x = betaCoeffX g u x)
    (hExy : MinimalSurface.partialXY E x = betaCoeffY g u x)
    (hEyy : MinimalSurface.partialYY E x = -alphaCoeffY g u x)
    {η : ℝ²} (hη : η ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ E) x η η := by
  have hG : 0 < g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖ :=
    g.sub_mul_firstDeriv_pos hnorm (norm_nonneg (∇ u x))
  have hη2 : 0 < ‖η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hη)
  exact lt_of_lt_of_le (mul_pos hG hη2)
    (hessian_potential_quadForm_ge g.contDiffOn g.firstDeriv_zero (fun _ ht ↦ g.secondDeriv_pos ht)
      hE hExx hExy hEyy η)

/-- Proposition `\ref{param prop 1}` on any simply connected open domain `Ω`: under Assumption
`\ref{main ass 1}` and normalization `\eqref{main 5}`, a conjugate surface `X^*` yields a
`C²` potential `E` with `∇E = (-b, a)` whose Hessian `D²E(x)` is positive definite for all
`x ∈ Ω`. -/
theorem hessian_potential_posDef_of_conjSurface (g : MuEnergyDensity) (hnorm : g.IsNormalized)
    {u : ℝ² → ℝ} {XStar : ℝ² → ℝ³} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hX : IsConjugateSurface g u XStar Ω) :
    ∃ E : ℝ² → ℝ, ContDiffOn ℝ 2 E Ω ∧
      (∀ x ∈ Ω, MinimalSurface.partialX E x = -XStar x 1 ∧
        MinimalSurface.partialY E x = XStar x 0) ∧
      (∀ x ∈ Ω, ∀ η : ℝ², η ≠ 0 → 0 < fderiv ℝ (fderiv ℝ E) x η η) := by
  obtain ⟨E, hE, hgrad, hsecond⟩ :=
    exists_potential_of_conjSurface_of_simplyConnected hΩ hΩ_sc hX
  exact ⟨E, hE, hgrad, fun x hx η hη ↦ hessian_potential_posDef g hnorm
    (hE.contDiffAt (hΩ.mem_nhds hx))
    (hsecond x hx).1 (hsecond x hx).2.1 (hsecond x hx).2.2 hη⟩

/-! ### Gradient mapping `Λ(x) = x + ∇E(x)` and Jacobian bounds
(Proposition `\ref{conform prop 1}`) -/

/-- Gradient diffeomorphism candidate `Λ(x) = x + ∇E(x)` (`\eqref{conform 1}`, `\eqref{cor 6}`). -/
noncomputable def paramMap (E : ℝ² → ℝ) (x : ℝ²) : ℝ² := x + ∇ E x

/-- Coordinate formula for `paramMap E x`. -/
theorem paramMap_apply (E : ℝ² → ℝ) (x : ℝ²) :
    paramMap E x =
      WithLp.toLp 2 ![x 0 + MinimalSurface.partialX E x, x 1 + MinimalSurface.partialY E x] := by
  ext i
  fin_cases i <;> simp [paramMap, MinimalSurface.partialX_eq_gradient,
    MinimalSurface.partialY_eq_gradient]

/-- `paramMap E` is `C¹` on `Ω` whenever `E` is `C²` on `Ω`. -/
theorem contDiffOn_paramMap {E : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hE : ContDiffOn ℝ 2 E Ω) :
    ContDiffOn ℝ 1 (paramMap E) Ω := by
  obtain ⟨hEx, hEy⟩ := MinimalSurface.contDiffOn_partials_of_isOpen hΩ hE (m := 1) (by norm_num)
  rw [show paramMap E = fun x ↦ WithLp.toLp 2 ![x 0 + MinimalSurface.partialX E x,
      x 1 + MinimalSurface.partialY E x] from funext (paramMap_apply E)]
  refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn).add hEx
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn).add hEy

/-- Determinant of the Fréchet derivative `DΛ(x) = fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²`
in terms of second partial derivatives of `E`:
`det DΛ(x) = (1 + E_{xx}(x))(1 + E_{yy}(x)) - E_{xy}(x)²`. -/
theorem det_fderiv_paramMap_eq {E : ℝ² → ℝ} {x : ℝ²} (hE : ContDiffAt ℝ 2 E x) :
    LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²) =
      (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
        MinimalSurface.partialXY E x ^ 2 := by
  obtain ⟨hEx_d, hEy_d⟩ := MinimalSurface.differentiableAt_partials_of_contDiffAt hE
  have h0 : HasFDerivAt (fun z : ℝ² ↦ z 0 + MinimalSurface.partialX E z)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + fderiv ℝ (MinimalSurface.partialX E) x) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.add hEx_d.hasFDerivAt
  have h1 : HasFDerivAt (fun z : ℝ² ↦ z 1 + MinimalSurface.partialY E z)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) + fderiv ℝ (MinimalSurface.partialY E) x) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add hEy_d.hasFDerivAt
  let φ : ℝ² → Fin 2 → ℝ := fun z ↦
    ![z 0 + MinimalSurface.partialX E z, z 1 + MinimalSurface.partialY E z]
  let φ' : Fin 2 → ℝ² →L[ℝ] ℝ :=
    ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + fderiv ℝ (MinimalSurface.partialX E) x,
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) + fderiv ℝ (MinimalSurface.partialY E) x]
  have hpi : HasFDerivAt φ (ContinuousLinearMap.pi φ') x :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact h0
      · exact h1
  let toLpCLM : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfd_param := toLpCLM.hasFDerivAt.comp x hpi
  have hparam_eq : paramMap E = ⇑toLpCLM ∘ φ := funext (paramMap_apply E)
  have hDΛ_apply : ∀ w : ℝ²,
      fderiv ℝ (paramMap E) x w =
        WithLp.toLp 2 ![(1 + MinimalSurface.partialXX E x) * w 0 +
            MinimalSurface.partialXY E x * w 1,
          MinimalSurface.partialXY E x * w 0 +
            (1 + MinimalSurface.partialYY E x) * w 1] := by
    intro w
    rw [hparam_eq, hfd_param.fderiv]
    ext i
    fin_cases i
    · change w 0 + (fderiv ℝ (MinimalSurface.partialX E) x) w = _
      rw [MinimalSurface.fderiv_apply_eq_partials (MinimalSurface.partialX E) x w,
        ← MinimalSurface.partialXX_def, ← MinimalSurface.partialXY_def]
      dsimp only
      norm_num
      ring
    · change w 1 + (fderiv ℝ (MinimalSurface.partialY E) x) w = _
      rw [MinimalSurface.fderiv_apply_eq_partials (MinimalSurface.partialY E) x w,
        MinimalSurface.partialX_partialY_eq_partialXY hE,
        ← MinimalSurface.partialYY_def]
      dsimp only
      norm_num
      ring
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hentry : ∀ i j : Fin 2,
      LinearMap.toMatrix b b (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²) i j =
        fderiv ℝ (paramMap E) x (EuclideanSpace.single j 1) i := fun i j ↦ by
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two,
    hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0, hDΛ_apply, hDΛ_apply]
  simp
  ring

/-- Jacobian determinant of `Λ(x) = x + ∇E(x)` (`\eqref{conform 2}`–`\eqref{conform 4}`):
`det DΛ(x) = 1 + Ξ(t)(1 + t²) + ϑ(t) + (g(t) - t g'(t))(1 + Ξ(t) t² + g(t) - t g'(t))`. -/
theorem det_jacobian_paramMap_eq {g : ℝ → ℝ}
    {u : ℝ² → ℝ} {E : ℝ² → ℝ} {x : ℝ²}
    (hExx : MinimalSurface.partialXX E x = betaCoeffX g u x)
    (hExy : MinimalSurface.partialXY E x = betaCoeffY g u x)
    (hEyy : MinimalSurface.partialYY E x = -alphaCoeffY g u x) :
    let t := ‖∇ u x‖
    (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
        MinimalSurface.partialXY E x ^ 2 =
      1 + asympXi g t * (1 + t ^ 2) + asympVartheta g t +
        (g t - t * firstDeriv g t) * (1 + asympXi g t * t ^ 2 + (g t - t * firstDeriv g t)) := by
  dsimp only
  rw [hExx, hExy, hEyy]
  simp only [betaCoeffX, betaCoeffY, alphaCoeffY, neg_neg]
  have hv := asympXi_add_asympVartheta g ‖∇ u x‖
  have ht2 : MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 = ‖∇ u x‖ ^ 2 := by
    rw [← MinimalSurface.graphGradSq_def, MinimalSurface.graphGradSq_eq_norm_sq_gradient]
  set xi := asympXi g ‖∇ u x‖
  set vt := asympVartheta g ‖∇ u x‖
  set G := g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖
  set ux := MinimalSurface.partialX u x
  set uy := MinimalSurface.partialY u x
  set t := ‖∇ u x‖
  change xi + vt = G at hv
  have h1 : (1 + (xi * (1 + ux ^ 2) + vt)) * (1 + (xi * (1 + uy ^ 2) + vt)) -
      (xi * ux * uy) ^ 2 =
      1 + xi * (2 + (ux ^ 2 + uy ^ 2)) + xi ^ 2 * (1 + (ux ^ 2 + uy ^ 2)) +
        2 * vt + vt * xi * (2 + (ux ^ 2 + uy ^ 2)) + vt ^ 2 := by ring
  rw [h1, ht2]
  linear_combination (1 + xi * (1 + t ^ 2) + vt + G) * hv

/-- Proposition `\ref{conform prop 1}`: under Assumption `\ref{main ass 1}` and `\eqref{main 5}`,
`det DΛ(x) ≥ 1 + Ξ(|∇u(x)|) |∇u(x)|² + (g(|∇u(x)|) - |∇u(x)| g'(|∇u(x)|))` for all `x ∈ Ω`. -/
theorem det_jacobian_paramMap_ge (g : MuEnergyDensity) (hnorm : g.IsNormalized)
    {u : ℝ² → ℝ} {E : ℝ² → ℝ} {x : ℝ²}
    (hExx : MinimalSurface.partialXX E x = betaCoeffX g u x)
    (hExy : MinimalSurface.partialXY E x = betaCoeffY g u x)
    (hEyy : MinimalSurface.partialYY E x = -alphaCoeffY g u x) :
    1 + asympXi g ‖∇ u x‖ * ‖∇ u x‖ ^ 2 +
        (g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖) ≤
      (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
        MinimalSurface.partialXY E x ^ 2 := by
  rw [det_jacobian_paramMap_eq hExx hExy hEyy]
  have hv := asympXi_add_asympVartheta g ‖∇ u x‖
  have hG : 0 ≤ g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖ :=
    (g.sub_mul_firstDeriv_pos hnorm (norm_nonneg (∇ u x))).le
  have hxi : 0 ≤ asympXi g ‖∇ u x‖ := g.asympXi_nonneg (norm_nonneg (∇ u x))
  have hprod : 0 ≤ (g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖) *
      (1 + asympXi g ‖∇ u x‖ * ‖∇ u x‖ ^ 2 + (g ‖∇ u x‖ - ‖∇ u x‖ * firstDeriv g ‖∇ u x‖)) := by
    positivity
  linarith

/-- Sharp Jacobian determinant lower bound for Proposition `\ref{conform prop 1}` restoring
the omitted `+ϑ(|∇u|)` term to `\eqref{conform 4}`:
`det DΛ(x) ≥ 1 + Ξ(|∇u(x)|)(1 + |∇u(x)|²) + ϑ(|∇u(x)|)`. -/
theorem det_jacobian_paramMap_ge_add_asympVartheta (g : MuEnergyDensity)
    (hnorm : g.IsNormalized) {u : ℝ² → ℝ} {E : ℝ² → ℝ} {x : ℝ²}
    (hE : ContDiffAt ℝ 2 E x)
    (hExx : MinimalSurface.partialXX E x = betaCoeffX g u x)
    (hExy : MinimalSurface.partialXY E x = betaCoeffY g u x)
    (hEyy : MinimalSurface.partialYY E x = -alphaCoeffY g u x) :
    1 + asympXi g ‖∇ u x‖ * (1 + ‖∇ u x‖ ^ 2) + asympVartheta g ‖∇ u x‖ ≤
      LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²) := by
  rw [det_fderiv_paramMap_eq hE]
  have hge := det_jacobian_paramMap_ge g hnorm hExx hExy hEyy
  have hv := asympXi_add_asympVartheta g ‖∇ u x‖
  have hdist : asympXi g ‖∇ u x‖ * (1 + ‖∇ u x‖ ^ 2) =
      asympXi g ‖∇ u x‖ + asympXi g ‖∇ u x‖ * ‖∇ u x‖ ^ 2 := by ring
  linarith

/-- Linear Jacobian lower bound `\eqref{cor 8}`: under Assumption `\ref{main ass 1}`,
`\eqref{main 5}`, and `\eqref{cor 5}` (`g'(t) → 1`), there exists `c > 0` such that
`det DΛ(x) ≥ c (1 + |∇u(x)|)` for all `x ∈ Ω`. -/
theorem det_jacobian_paramMap_linear_lower_bound (g : MuEnergyDensity) (hnorm : g.IsNormalized)
    (hunit : g.IsUnitAsympSlope) {u : ℝ² → ℝ} {E : ℝ² → ℝ}
    (hExx : ∀ x, MinimalSurface.partialXX E x = betaCoeffX g u x)
    (hExy : ∀ x, MinimalSurface.partialXY E x = betaCoeffY g u x)
    (hEyy : ∀ x, MinimalSurface.partialYY E x = -alphaCoeffY g u x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ²,
      c * (1 + ‖∇ u x‖) ≤
        (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
          MinimalSurface.partialXY E x ^ 2 := by
  rw [MuEnergyDensity.isUnitAsympSlope_def, Metric.tendsto_atTop] at hunit
  obtain ⟨T₀, hT₀⟩ := hunit (1 / 2) (by norm_num)
  set T := max T₀ 1
  set c := min (1 / 2 : ℝ) (1 / (1 + T))
  refine ⟨c, by positivity, fun x ↦ ?_⟩
  have hdet := det_jacobian_paramMap_ge g hnorm (hExx x) (hExy x) (hEyy x)
  set t := ‖∇ u x‖
  have ht : 0 ≤ t := norm_nonneg (∇ u x)
  have hG : 0 ≤ g t - t * firstDeriv g t := (g.sub_mul_firstDeriv_pos hnorm ht).le
  suffices h : c * (1 + t) ≤ 1 + asympXi g t * t ^ 2 from by linarith
  by_cases htT : T ≤ t
  · have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) htT
    have hdist := hT₀ t ((le_max_left T₀ 1).trans htT)
    rw [Real.dist_eq, abs_lt] at hdist
    have hg'_ge : 1 / 2 ≤ firstDeriv g t := by linarith [hdist.1]
    have hxi_eq : asympXi g t = firstDeriv g t / t := asympXi_of_ne_zero g ht_pos.ne'
    have hxi_ge : 1 / (2 * t) ≤ asympXi g t := by
      rw [hxi_eq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      nlinarith [inv_pos.mpr ht_pos]
    have hmul : (1 / (2 * t)) * t ^ 2 ≤ asympXi g t * t ^ 2 :=
      mul_le_mul_of_nonneg_right hxi_ge (sq_nonneg t)
    have h1 : 1 / 2 * (1 + t) ≤ 1 + (1 / (2 * t)) * t ^ 2 := by
      rw [← sub_nonneg]
      rw [show 1 + 1 / (2 * t) * t ^ 2 - 1 / 2 * (1 + t) = 1 / 2 by
        field_simp [ht_pos.ne']; ring]
      norm_num
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (by linarith)
  · push Not at htT
    have hxi_nn : 0 ≤ asympXi g t := g.asympXi_nonneg ht
    have h1 : (1 / (1 + T)) * (1 + t) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
    have h2 : 1 ≤ 1 + asympXi g t * t ^ 2 := by nlinarith [sq_nonneg t]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (h1.trans h2)

/-- Linear Jacobian lower bound `\eqref{cor 8}` stated directly in terms of
`LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²)`. -/
theorem det_fderiv_paramMap_linear_lower_bound (g : MuEnergyDensity) (hnorm : g.IsNormalized)
    (hunit : g.IsUnitAsympSlope) {u : ℝ² → ℝ} {E : ℝ² → ℝ} (hE : ∀ x, ContDiffAt ℝ 2 E x)
    (hExx : ∀ x, MinimalSurface.partialXX E x = betaCoeffX g u x)
    (hExy : ∀ x, MinimalSurface.partialXY E x = betaCoeffY g u x)
    (hEyy : ∀ x, MinimalSurface.partialYY E x = -alphaCoeffY g u x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ²,
      c * (1 + ‖∇ u x‖) ≤ LinearMap.det (fderiv ℝ (paramMap E) x : ℝ² →ₗ[ℝ] ℝ²) := by
  obtain ⟨c, hc, hbound⟩ :=
    det_jacobian_paramMap_linear_lower_bound g hnorm hunit hExx hExy hEyy
  exact ⟨c, hc, fun x ↦ (hbound x).trans_eq (det_fderiv_paramMap_eq (hE x)).symm⟩

/-- Domain-restricted linear Jacobian lower bound `\eqref{cor 8}` on `Ω ⊆ ℝ²`: under Assumption
`\ref{main ass 1}`, `\eqref{main 5}`, and `\eqref{cor 5}`, there exists `c > 0` such that
`det DΛ(x) ≥ c (1 + |∇u(x)|)` for all `x ∈ Ω`. -/
theorem det_jacobian_paramMap_linear_lower_bound_on (g : MuEnergyDensity) (hnorm : g.IsNormalized)
    (hunit : g.IsUnitAsympSlope) {u : ℝ² → ℝ} {E : ℝ² → ℝ} {Ω : Set ℝ²}
    (hExx : ∀ x ∈ Ω, MinimalSurface.partialXX E x = betaCoeffX g u x)
    (hExy : ∀ x ∈ Ω, MinimalSurface.partialXY E x = betaCoeffY g u x)
    (hEyy : ∀ x ∈ Ω, MinimalSurface.partialYY E x = -alphaCoeffY g u x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ω,
      c * (1 + ‖∇ u x‖) ≤
        (1 + MinimalSurface.partialXX E x) * (1 + MinimalSurface.partialYY E x) -
          MinimalSurface.partialXY E x ^ 2 := by
  rw [MuEnergyDensity.isUnitAsympSlope_def, Metric.tendsto_atTop] at hunit
  obtain ⟨T₀, hT₀⟩ := hunit (1 / 2) (by norm_num)
  set T := max T₀ 1
  set c := min (1 / 2 : ℝ) (1 / (1 + T))
  refine ⟨c, by positivity, fun x hx ↦ ?_⟩
  have hdet := det_jacobian_paramMap_ge g hnorm (hExx x hx) (hExy x hx) (hEyy x hx)
  set t := ‖∇ u x‖
  have ht : 0 ≤ t := norm_nonneg (∇ u x)
  have hG : 0 ≤ g t - t * firstDeriv g t := (g.sub_mul_firstDeriv_pos hnorm ht).le
  suffices h : c * (1 + t) ≤ 1 + asympXi g t * t ^ 2 from by linarith
  by_cases htT : T ≤ t
  · have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) htT
    have hdist := hT₀ t ((le_max_left T₀ 1).trans htT)
    rw [Real.dist_eq, abs_lt] at hdist
    have hg'_ge : 1 / 2 ≤ firstDeriv g t := by linarith [hdist.1]
    have hxi_eq : asympXi g t = firstDeriv g t / t := asympXi_of_ne_zero g ht_pos.ne'
    have hxi_ge : 1 / (2 * t) ≤ asympXi g t := by
      rw [hxi_eq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      nlinarith [inv_pos.mpr ht_pos]
    have hmul : (1 / (2 * t)) * t ^ 2 ≤ asympXi g t * t ^ 2 :=
      mul_le_mul_of_nonneg_right hxi_ge (sq_nonneg t)
    have h1 : 1 / 2 * (1 + t) ≤ 1 + (1 / (2 * t)) * t ^ 2 := by
      rw [← sub_nonneg]
      rw [show 1 + 1 / (2 * t) * t ^ 2 - 1 / 2 * (1 + t) = 1 / 2 by
        field_simp [ht_pos.ne']; ring]
      norm_num
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (by linarith)
  · push Not at htT
    have hxi_nn : 0 ≤ asympXi g t := g.asympXi_nonneg ht
    have h1 : (1 / (1 + T)) * (1 + t) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
    have h2 : 1 ≤ 1 + asympXi g t * t ^ 2 := by nlinarith [sq_nonneg t]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (h1.trans h2)

/-! ### Strong monotonicity and ball containment (Section 5, Proposition `\ref{app prop}`) -/

/-- Strong monotonicity `\eqref{app 2}`: if `E ∈ C²(Ω)` has strictly positive definite Hessian
on a convex open set `Ω`, then `⟪∇E(x₁) - ∇E(x₂), x₁ - x₂⟫ > 0` for all `x₁ ≠ x₂` in `Ω`. -/
theorem grad_potential_strong_monotone {E : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hpos : ∀ x ∈ Ω, ∀ η : ℝ², η ≠ 0 → 0 < fderiv ℝ (fderiv ℝ E) x η η)
    {x₁ x₂ : ℝ²} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hne : x₁ ≠ x₂) :
    0 < ⟪∇ E x₁ - ∇ E x₂, x₁ - x₂⟫ := by
  let γ : ℝ → ℝ² := fun t ↦ x₂ + t • (x₁ - x₂)
  let φ : ℝ → ℝ := fun t ↦ ⟪∇ E (γ t), x₁ - x₂⟫
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := by
    intro t ht
    have heq : γ t = (1 - t) • x₂ + t • x₁ := by
      simp only [γ]; module
    rw [heq]
    exact hconv hx₂ hx₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hgrad_eq : ∀ y ∈ Ω, ∇ E y = (InnerProductSpace.toDual ℝ ℝ²).symm (fderiv ℝ E y) := by
    intro y hy
    rfl
  have hφ_eq : ∀ t ∈ Icc (0 : ℝ) 1, φ t = fderiv ℝ E (γ t) (x₁ - x₂) := by
    intro t ht
    rw [show φ t = ⟪∇ E (γ t), x₁ - x₂⟫ from rfl, hgrad_eq (γ t) (hγ_mem t ht),
      InnerProductSpace.toDual_symm_apply]
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ (fderiv ℝ E) (γ t) (x₁ - x₂) (x₁ - x₂)) t := by
    intro t ht
    have hEt : ContDiffAt ℝ 2 E (γ t) := hE.contDiffAt (hΩ.mem_nhds (hγ_mem t ht))
    have hfd_hd : HasFDerivAt (fun y ↦ fderiv ℝ E y (x₁ - x₂))
        ((fderiv ℝ (fderiv ℝ E) (γ t)).flip (x₁ - x₂)) (γ t) :=
      hEt.hasFDerivAt_fderiv_apply le_rfl (x₁ - x₂)
    have hγ_hd : HasDerivAt γ (x₁ - x₂) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x₂ + s • (x₁ - x₂)) (0 + (1 : ℝ) • (x₁ - x₂)) t :=
        (hasDerivAt_const t x₂).add ((hasDerivAt_id t).smul_const (x₁ - x₂))
      simpa only [zero_add, one_smul] using h1
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ E (γ s) (x₁ - x₂))
        (fderiv ℝ (fderiv ℝ E) (γ t) (x₁ - x₂) (x₁ - x₂)) t := by
      have h1 := hfd_hd.comp_hasDerivAt t hγ_hd
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply] using h1
    have hev : φ =ᶠ[𝓝 t] fun s ↦ fderiv ℝ E (γ s) (x₁ - x₂) := by
      filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hγ_mem t ht))] with s hs
      rw [show φ s = ⟪∇ E (γ s), x₁ - x₂⟫ from rfl, hgrad_eq (γ s) hs,
        InnerProductSpace.toDual_symm_apply]
    exact hcomp.congr_of_eventuallyEq hev
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ fderiv ℝ (fderiv ℝ E) (γ t) (x₁ - x₂) (x₁ - x₂)) zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hφ1 : φ 1 = ⟪∇ E x₁, x₁ - x₂⟫ := by simp [φ, γ]
  have hφ0 : φ 0 = ⟪∇ E x₂, x₁ - x₂⟫ := by simp [φ, γ]
  rw [sub_zero, div_one, hφ1, hφ0, ← inner_sub_left] at hmv
  rw [← hmv]
  exact hpos (γ c) (hγ_mem c ⟨hc.1.le, hc.2.le⟩) (x₁ - x₂) (sub_ne_zero.mpr hne)

/-- Expansion inequality `\eqref{app 3}`: `‖Λ(x₁) - Λ(x₂)‖ > ‖x₁ - x₂‖` for `x₁ ≠ x₂` in `Ω`. -/
theorem paramMap_expanding {E : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hE : ContDiffOn ℝ 2 E Ω)
    (hpos : ∀ x ∈ Ω, ∀ η : ℝ², η ≠ 0 → 0 < fderiv ℝ (fderiv ℝ E) x η η)
    {x₁ x₂ : ℝ²} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hne : x₁ ≠ x₂) :
    ‖x₁ - x₂‖ < ‖paramMap E x₁ - paramMap E x₂‖ := by
  have hmono := grad_potential_strong_monotone hΩ hconv hE hpos hx₁ hx₂ hne
  have hdiff : paramMap E x₁ - paramMap E x₂ = (x₁ - x₂) + (∇ E x₁ - ∇ E x₂) := by
    simp only [paramMap]; abel
  have hinner : ‖x₁ - x₂‖ ^ 2 < ⟪paramMap E x₁ - paramMap E x₂, x₁ - x₂⟫ := by
    rw [hdiff, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  have hcs : ⟪paramMap E x₁ - paramMap E x₂, x₁ - x₂⟫ ≤
      ‖paramMap E x₁ - paramMap E x₂‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
  have hnorm_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- Helper for Proposition `\ref{app prop}`: if `Λ` is open-mapping and distance-expanding on
`Ω`, then `B_r(Λ(x₀)) ⊆ Λ(B_r(x₀))` whenever `B_r(x₀) ⊆ Ω`. -/
private theorem ball_subset_paramMap_image {E : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hpos : ∀ x ∈ Ω, ∀ η : ℝ², η ≠ 0 → 0 < fderiv ℝ (fderiv ℝ E) x η η)
    (hopen_img : ∀ U : Set ℝ², IsOpen U → U ⊆ Ω → IsOpen (paramMap E '' U))
    {x₀ : ℝ²} {r : ℝ} (hball : Metric.ball x₀ r ⊆ Ω) :
    Metric.ball (paramMap E x₀) r ⊆ paramMap E '' Ω := by
  by_cases hr : r ≤ 0
  · rw [Metric.ball_eq_empty.mpr hr]
    exact empty_subset _
  push Not at hr
  have hΛ_cont_on : ContinuousOn (paramMap E) Ω := (contDiffOn_paramMap hΩ hE).continuousOn
  have hU_open : IsOpen (paramMap E '' Metric.ball x₀ r) :=
    hopen_img (Metric.ball x₀ r) Metric.isOpen_ball hball
  have hW_conn : IsPreconnected (Metric.ball (paramMap E x₀) r) :=
    (convex_ball (paramMap E x₀) r).isPreconnected
  have hUW_ne : (Metric.ball (paramMap E x₀) r ∩ (paramMap E '' Metric.ball x₀ r)).Nonempty :=
    ⟨paramMap E x₀, Metric.mem_ball_self hr, ⟨x₀, Metric.mem_ball_self hr, rfl⟩⟩
  have hUW_closed : ∀ y ∈ Metric.ball (paramMap E x₀) r,
      y ∈ closure (paramMap E '' Metric.ball x₀ r) →
      y ∈ paramMap E '' Metric.ball x₀ r := by
    intro y hyW hycl
    rw [Metric.mem_closure_iff] at hycl
    have hseq : ∀ n : ℕ, ∃ zn ∈ Metric.ball x₀ r, dist y (paramMap E zn) < 1 / (n + 1 : ℝ) := by
      intro n
      obtain ⟨yn, hyn, hdist⟩ := hycl (1 / (n + 1 : ℝ)) (by positivity)
      rcases hyn with ⟨zn, hznB, rfl⟩
      exact ⟨zn, hznB, hdist⟩
    choose z hzB hzdist using hseq
    have hy_lt : dist y (paramMap E x₀) < r := Metric.mem_ball.mp hyW
    have hy_nn : 0 ≤ dist y (paramMap E x₀) := dist_nonneg
    let ρ : ℝ := (dist y (paramMap E x₀) + r) / 2
    have hρ_lt : ρ < r := by dsimp only [ρ]; linarith
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    have hdiff_pos : 0 < r - dist y (paramMap E x₀) := sub_pos.mpr hy_lt
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (r - dist y (paramMap E x₀)))
    rw [div_lt_iff₀ hdiff_pos] at hN
    have h_in_cball : ∀ n ≥ N, z n ∈ Metric.closedBall x₀ ρ := by
      intro n hn
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hexp : ‖z n - x₀‖ ≤ ‖paramMap E (z n) - paramMap E x₀‖ := by
        by_cases hzn_eq : z n = x₀
        · simp [hzn_eq]
        · exact (paramMap_expanding hΩ hconv hE hpos (hball (hzB n))
            (hball (Metric.mem_ball_self hr)) hzn_eq).le
      have hsmall : dist y (paramMap E (z n)) < (r - dist y (paramMap E x₀)) / 2 := by
        refine (hzdist n).trans ?_
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        rw [div_lt_div_iff₀ hn1_pos (by norm_num)]
        nlinarith
      dsimp only [ρ]
      generalize paramMap E (z n) = w₁ at hexp hsmall
      generalize paramMap E x₀ = w₂ at hexp hy_lt hy_nn hdiff_pos hN hsmall
      have htri : ‖w₁ - w₂‖ ≤ dist y w₁ + dist y w₂ := by
        rw [← dist_eq_norm]
        exact dist_triangle_left w₁ w₂ y
      linarith
    have hcomp : IsCompact (Metric.closedBall x₀ ρ) := isCompact_closedBall x₀ ρ
    obtain ⟨z₀, hz₀_cball, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (fun n ↦ h_in_cball (n + N) (Nat.le_add_left N n))
    have hΛ_cont : ContinuousAt (paramMap E) z₀ :=
      hΛ_cont_on.continuousAt
        (hΩ.mem_nhds (hball (Metric.closedBall_subset_ball hρ_lt hz₀_cball)))
    have hlim1 : Tendsto (fun k ↦ paramMap E (z (φ k + N))) atTop (𝓝 (paramMap E z₀)) :=
      hΛ_cont.tendsto.comp hφ_lim
    have hlim2 : Tendsto (fun k ↦ paramMap E (z (φ k + N))) atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      rw [div_lt_iff₀ hε] at hK
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [dist_comm]
      refine (hzdist (φ k + N)).trans ?_
      have hk_le : (K : ℝ) ≤ ((φ k + N : ℕ) : ℝ) := by
        exact_mod_cast hk.trans (Nat.le_add_right _ _ |>.trans' (hφ_mono.id_le k))
      have hpos_k : (0 : ℝ) < ((φ k + N : ℕ) : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos_k]
      nlinarith
    exact ⟨z₀, Metric.closedBall_subset_ball hρ_lt hz₀_cball, tendsto_nhds_unique hlim1 hlim2⟩
  have hsub : Metric.ball (paramMap E x₀) r ⊆ paramMap E '' Metric.ball x₀ r :=
    hW_conn.subset_of_closure_inter_subset hU_open hUW_ne
      fun z ⟨hzcl, hzW⟩ ↦ hUW_closed z hzW hzcl
  exact fun y hy ↦ by
    obtain ⟨z, hzB, rfl⟩ := hsub hy
    exact ⟨z, hball hzB, rfl⟩

/-- Proposition `\ref{app prop}` (Appendix): on a convex open set `Ω ⊆ ℝ²`, `Λ(x) = x + ∇E(x)`
is injective on `Ω`, maps `Ω` onto an open set `G = Λ(Ω)` with `C¹` global inverse `Λ⁻¹ : G → Ω`,
and satisfies `B_r(Λ(x₀)) ⊆ G` whenever `B_r(x₀) ⊆ Ω` (`\eqref{app 1}`). -/
theorem paramMap_diffeo_and_ball_subset {E : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hE : ContDiffOn ℝ 2 E Ω)
    (hpos : ∀ x ∈ Ω, ∀ η : ℝ², η ≠ 0 → 0 < fderiv ℝ (fderiv ℝ E) x η η) :
    Set.InjOn (paramMap E) Ω ∧
      IsOpen (paramMap E '' Ω) ∧
      (∃ ΛInv : ℝ² → ℝ²,
        ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω) ∧
        (∀ x ∈ Ω, ΛInv (paramMap E x) = x) ∧
        (∀ y ∈ paramMap E '' Ω, paramMap E (ΛInv y) = y)) ∧
      (∀ x₀ : ℝ², ∀ r : ℝ, Metric.ball x₀ r ⊆ Ω →
        Metric.ball (paramMap E x₀) r ⊆ paramMap E '' Ω) := by
  have hinj : Set.InjOn (paramMap E) Ω := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    have hlt := paramMap_expanding hΩ hconv hE hpos hx₁ hx₂ hne
    rw [heq, sub_self, norm_zero] at hlt
    exact not_lt_of_ge (norm_nonneg _) hlt
  have hΛ_c1 : ContDiffOn ℝ 1 (paramMap E) Ω := contDiffOn_paramMap hΩ hE
  let toDualSymmCLM : StrongDual ℝ ℝ² →L[ℝ] ℝ² :=
    (InnerProductSpace.toDual ℝ ℝ²).symm.toLinearIsometry.toContinuousLinearMap
  have hfd_eq : ∀ x ∈ Ω, HasFDerivAt (paramMap E)
      (ContinuousLinearMap.id ℝ ℝ² + toDualSymmCLM.comp (fderiv ℝ (fderiv ℝ E) x)) x := by
    intro x hx
    have hEx : ContDiffAt ℝ 2 E x := hE.contDiffAt (hΩ.mem_nhds hx)
    have hgrad_fd : HasFDerivAt (∇ E) (toDualSymmCLM.comp (fderiv ℝ (fderiv ℝ E) x)) x := by
      change HasFDerivAt (fun y ↦ toDualSymmCLM (fderiv ℝ E y)) _ x
      exact toDualSymmCLM.hasFDerivAt.comp x (hEx.hasFDerivAt_fderiv le_rfl)
    exact (hasFDerivAt_id x).add hgrad_fd
  have hfd_inv : ∀ x ∈ Ω, ∃ e : ℝ² ≃L[ℝ] ℝ²,
      HasFDerivAt (paramMap E) (e : ℝ² →L[ℝ] ℝ²) x := by
    intro x hx
    set L : ℝ² →L[ℝ] ℝ² :=
      ContinuousLinearMap.id ℝ ℝ² + toDualSymmCLM.comp (fderiv ℝ (fderiv ℝ E) x)
    have hLker : LinearMap.ker (L : ℝ² →ₗ[ℝ] ℝ²) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro η hη
      by_contra hη0
      have hinner : ⟪L η, η⟫ = ‖η‖ ^ 2 + fderiv ℝ (fderiv ℝ E) x η η := by
        simp only [L, toDualSymmCLM, add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, InnerProductSpace.toDual_symm_apply,
          inner_add_left, real_inner_self_eq_norm_sq]
      change L η = 0 at hη
      rw [hη, inner_zero_left] at hinner
      have h1 : 0 < ‖η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hη0)
      have h2 : 0 < fderiv ℝ (fderiv ℝ E) x η η := hpos x hx η hη0
      linarith
    exact ⟨ContinuousLinearEquiv.ofBijective L
      hLker (LinearMap.ker_eq_bot_iff_range_eq_top.mp hLker), hfd_eq x hx⟩
  have hopen_img : ∀ U : Set ℝ², IsOpen U → U ⊆ Ω → IsOpen (paramMap E '' U) := by
    intro U hU hUΩ
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨e, he⟩ := hfd_inv x (hUΩ hxU)
    have hΛx : ContDiffAt ℝ 1 (paramMap E) x := hΛ_c1.contDiffAt (hΩ.mem_nhds (hUΩ hxU))
    let ph := hΛx.toOpenPartialHomeomorph (paramMap E) he one_ne_zero
    have hx_src : x ∈ ph.source := hΛx.mem_toOpenPartialHomeomorph_source he one_ne_zero
    have hy_tgt : paramMap E x ∈ ph.target :=
      hΛx.image_mem_toOpenPartialHomeomorph_target he one_ne_zero
    have hsymm_x : ph.symm (paramMap E x) = x := by
      have hcoe : (ph : ℝ² → ℝ²) = paramMap E :=
        hΛx.toOpenPartialHomeomorph_coe he one_ne_zero
      rw [← hcoe]
      exact ph.left_inv hx_src
    have hnhds_src : ph.source ∩ U ∈ 𝓝 x :=
      Filter.inter_mem (ph.open_source.mem_nhds hx_src) (hU.mem_nhds hxU)
    have hnhds_tgt : ph.symm ⁻¹' (ph.source ∩ U) ∩ ph.target ∈ 𝓝 (paramMap E x) := by
      refine Filter.inter_mem ((ph.continuousAt_symm hy_tgt).preimage_mem_nhds ?_)
        (ph.open_target.mem_nhds hy_tgt)
      rw [hsymm_x]
      exact hnhds_src
    refine Filter.mem_of_superset hnhds_tgt ?_
    rintro z ⟨hz1, hz2⟩
    exact ⟨ph.symm z, hz1.2, ph.right_inv hz2⟩
  let ΛInv : ℝ² → ℝ² := Function.invFunOn (paramMap E) Ω
  have hΛInv_left : ∀ x ∈ Ω, ΛInv (paramMap E x) = x := by
    intro x hx
    have hmem : paramMap E x ∈ paramMap E '' Ω := ⟨x, hx, rfl⟩
    exact hinj (Function.invFunOn_mem hmem) hx (Function.invFunOn_eq hmem)
  have hΛInv_right : ∀ y ∈ paramMap E '' Ω, paramMap E (ΛInv y) = y := by
    rintro y ⟨x, hx, rfl⟩
    rw [hΛInv_left x hx]
  have hΛInv_c1 : ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := hfd_inv x hx
    have hΛx : ContDiffAt ℝ 1 (paramMap E) x := hΛ_c1.contDiffAt (hΩ.mem_nhds hx)
    let ph := hΛx.toOpenPartialHomeomorph (paramMap E) he one_ne_zero
    have hx_src : x ∈ ph.source := hΛx.mem_toOpenPartialHomeomorph_source he one_ne_zero
    have hy_tgt : paramMap E x ∈ ph.target :=
      hΛx.image_mem_toOpenPartialHomeomorph_target he one_ne_zero
    have hsymm_x : ph.symm (paramMap E x) = x := by
      have hcoe : (ph : ℝ² → ℝ²) = paramMap E :=
        hΛx.toOpenPartialHomeomorph_coe he one_ne_zero
      rw [← hcoe]
      exact ph.left_inv hx_src
    have hnhds_src : ph.source ∩ Ω ∈ 𝓝 x :=
      Filter.inter_mem (ph.open_source.mem_nhds hx_src) (hΩ.mem_nhds hx)
    have hnhds_y : ph.symm ⁻¹' (ph.source ∩ Ω) ∩ ph.target ∈ 𝓝 (paramMap E x) := by
      refine Filter.inter_mem ((ph.continuousAt_symm hy_tgt).preimage_mem_nhds ?_)
        (ph.open_target.mem_nhds hy_tgt)
      rw [hsymm_x]
      exact hnhds_src
    have hev : ΛInv =ᶠ[𝓝 (paramMap E x)] hΛx.localInverse he one_ne_zero := by
      filter_upwards [hnhds_y] with z hz
      have hsymm_mem : ph.symm z ∈ Ω := hz.1.2
      have hright : paramMap E (ph.symm z) = z := ph.right_inv hz.2
      calc ΛInv z = ΛInv (paramMap E (ph.symm z)) := by rw [hright]
        _ = ph.symm z := hΛInv_left (ph.symm z) hsymm_mem
        _ = hΛx.localInverse he one_ne_zero z := rfl
    exact ((hΛx.to_localInverse he one_ne_zero).congr_of_eventuallyEq hev).contDiffWithinAt
  exact ⟨hinj, hopen_img Ω hΩ Subset.rfl, ⟨ΛInv, hΛInv_c1, hΛInv_left, hΛInv_right⟩,
    fun _ _ hball ↦ ball_subset_paramMap_image hΩ hconv hE hpos hopen_img hball⟩

/-- Proposition `\ref{app prop}` stated directly from a conjugate surface `X^*` under the
hypotheses of Proposition `\ref{param prop 1}`. -/
theorem paramMap_diffeo_and_ball_subset_of_conjSurface (g : MuEnergyDensity)
    (hnorm : g.IsNormalized) {u : ℝ² → ℝ} {XStar : ℝ² → ℝ³} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hX : IsConjugateSurface g u XStar Ω) :
    ∃ E : ℝ² → ℝ, ContDiffOn ℝ 2 E Ω ∧
      (∀ x ∈ Ω, MinimalSurface.partialX E x = -XStar x 1 ∧
        MinimalSurface.partialY E x = XStar x 0) ∧
      Set.InjOn (paramMap E) Ω ∧
      IsOpen (paramMap E '' Ω) ∧
      (∃ ΛInv : ℝ² → ℝ²,
        ContDiffOn ℝ 1 ΛInv (paramMap E '' Ω) ∧
        (∀ x ∈ Ω, ΛInv (paramMap E x) = x) ∧
        (∀ y ∈ paramMap E '' Ω, paramMap E (ΛInv y) = y)) ∧
      (∀ x₀ : ℝ², ∀ r : ℝ, Metric.ball x₀ r ⊆ Ω →
        Metric.ball (paramMap E x₀) r ⊆ paramMap E '' Ω) := by
  obtain ⟨E, hE, hgrad, hsecond⟩ := exists_potential_of_conjSurface hΩ hconv hX
  have hpos : ∀ x ∈ Ω, ∀ η : ℝ², η ≠ 0 → 0 < fderiv ℝ (fderiv ℝ E) x η η :=
    fun x hx η hη ↦ hessian_potential_posDef g hnorm
      (hE.contDiffAt (hΩ.mem_nhds hx))
      (hsecond x hx).1 (hsecond x hx).2.1 (hsecond x hx).2.2 hη
  obtain ⟨hinj, hG_open, hinv, hball⟩ := paramMap_diffeo_and_ball_subset hΩ hconv hE hpos
  exact ⟨E, hE, hgrad, hinj, hG_open, hinv, hball⟩

/-- Global surjectivity onto `ℝ²` when `Ω = univ` (Section 5, line 1016): if `E ∈ C²(ℝ²)`
has strictly positive definite Hessian on `ℝ²`, then `Λ(ℝ²) = ℝ²`. -/
theorem paramMap_range_eq_univ {E : ℝ² → ℝ} (hE : ContDiffOn ℝ 2 E univ)
    (hpos : ∀ x : ℝ², ∀ η : ℝ², η ≠ 0 → 0 < fderiv ℝ (fderiv ℝ E) x η η) :
    paramMap E '' univ = univ := by
  obtain ⟨_, _, _, hball⟩ := paramMap_diffeo_and_ball_subset isOpen_univ convex_univ hE
    fun x _ η hη ↦ hpos x η hη
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  have hy : y ∈ Metric.ball (paramMap E 0) (dist y (paramMap E 0) + 1) := by
    rw [Metric.mem_ball]
    linarith
  exact hball 0 (dist y (paramMap E 0) + 1) (subset_univ _) hy

end Papers.arxiv_2102_08714
