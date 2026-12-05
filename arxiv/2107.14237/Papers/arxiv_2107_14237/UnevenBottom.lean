module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Karczewska, Piotr Rozmej, "Inverted
   solutions of KdV-type and Gardner equations", arXiv:2107.14237,
   https://arxiv.org/abs/2107.14237, DOI: https://doi.org/10.12693/APhysPolA.140.445. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14237.HigherOrderSolutions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Basic

/-!
# Uneven-Bottom Generalizations, Conclusion 2, and Joint Non-Vacuity

This file formalizes Section 2 and Conclusion 2 (``, `main.tex:218-232`) of Anna
Karczewska and Piotr Rozmej, *"Inverted solutions of KdV-type and Gardner equations"*
(`arXiv:2107.14237v1`), under standard Lean axioms:

1. **Bottom admissibility (`main.tex:220-222`)**:
   Instantiations of `IsAdmissibleBottom` ($h$ continuous, bounded, $h_{xx} = 0$) on constant
   bottoms, affine profiles on closed intervals, and the piecewise-linear ramp `bottomRamp`.
2. **Uneven-bottom inversion symmetry and Conclusion 2 (``, `main.tex:223-231`)**:
   Sign negation of the universal topographic term $-\frac{1}{4}\delta(2 h u_x + h_x u)$ and
   inversion symmetry across all four uneven-bottom equations (KdV, KdV2, fifth-order KdV, Gardner).
3. **Explicit uneven-bottom solutions and joint non-vacuity**:
   Shifted-velocity KdV soliton over constant bottom, exponential time-evolving solution over any
   sloped linear bottom solving all four uneven-bottom equations simultaneously, explicit
   open-segment PDE solutions (and their $-\alpha$ inversions) over `bottomRamp`, and joint
   non-vacuity witnesses for all flat-bottom and uneven-bottom equations.
-/

public section

namespace Papers.arxiv_2107_14237

private lemma uneven_invertWave_sol {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ}
    {R₁ R₂ : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hR : ∀ x t : ℝ, R₂ (invertWave u) x t = -R₁ u x t)
    (h : (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      (∀ t : ℝ, ContDiff ℝ n (fun y ↦ u y t)) ∧ ∀ x t : ℝ, R₁ u x t = 0) :
    (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ invertWave u x s) t) ∧
      (∀ t : ℝ, ContDiff ℝ n (fun y ↦ invertWave u y t)) ∧
      ∀ x t : ℝ, R₂ (invertWave u) x t = 0 := by
  refine ⟨fun x t ↦ ?_, fun t ↦ ?_, fun x t ↦ by rw [hR x t, h.2.2 x t, neg_zero]⟩
  · rw [show (fun s ↦ invertWave u x s) = fun s ↦ -u x s from funext fun s ↦ invertWave_apply ..]
    exact (h.1 x t).neg
  · rw [show (fun y ↦ invertWave u y t) = fun y ↦ -u y t from funext fun y ↦ invertWave_apply ..]
    exact (h.2.1 t).neg

/-! ### Admissible bottom topography profiles (`main.tex:220-222`) -/

/-- Any constant bottom profile $h(x) = c$ is globally admissible (`IsAdmissibleBottom`). -/
theorem isAdmissibleBottom_const (c : ℝ) : IsAdmissibleBottom (fun _ : ℝ ↦ c) Set.univ := by
  rw [isAdmissibleBottom_iff]
  refine ⟨continuous_const, ?_, fun x _ ↦ ?_⟩
  · exact (Bornology.isBounded_singleton (x := c)).subset (by rintro _ ⟨_, _, rfl⟩; rfl)
  · refine ⟨differentiableAt_const c, ?_, ?_⟩
    · rw [deriv_const']; exact differentiableAt_const 0
    · rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]

/-- Any affine bottom profile $h(x) = m_h x + c_h$ on $[a, b]$ is continuous, bounded on $[a, b]$,
and satisfies $h_{xx} = 0$ (`IsAdmissibleBottom`, `main.tex:220-222`). -/
theorem isAdmissibleBottom_affine_Icc (m_h c_h a b : ℝ) :
    IsAdmissibleBottom (fun x : ℝ ↦ m_h * x + c_h) (Set.Icc a b) := by
  rw [isAdmissibleBottom_iff]
  have hcont : Continuous (fun x : ℝ ↦ m_h * x + c_h) :=
    (continuous_const.mul continuous_id).add continuous_const
  refine ⟨hcont, (isCompact_Icc.image hcont).isBounded, fun x _ ↦ ?_⟩
  have hd1 : deriv (fun y : ℝ ↦ m_h * y + c_h) = fun _ : ℝ ↦ m_h := by
    ext y
    have h : HasDerivAt (fun z : ℝ ↦ m_h * z + c_h) (m_h * 1) y :=
      ((hasDerivAt_id y).const_mul m_h).add_const c_h
    rw [h.deriv, mul_one]
  refine ⟨(differentiableAt_id.const_mul m_h).add_const c_h, ?_, ?_⟩
  · rw [hd1]; exact differentiableAt_const m_h
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]

/-- Continuous bounded piecewise-linear ramp bottom profile $h(x) = \max(0, \min(1, x))$
(`main.tex:220-222`). -/
def bottomRamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem bottomRamp_def (x : ℝ) : bottomRamp x = max 0 (min 1 x) := by rfl

private lemma bottomRamp_eventuallyEq_zero {x : ℝ} (hx : x < 0) :
    bottomRamp =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  have hy0 : y < 0 := hy
  rw [bottomRamp_def, min_eq_right (by linarith), max_eq_left hy0.le]

private lemma bottomRamp_eventuallyEq_id {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    bottomRamp =ᶠ[nhds x] id := by
  filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
  rw [bottomRamp_def, min_eq_right hy.2.le, max_eq_right hy.1.le, id]

private lemma bottomRamp_eventuallyEq_one {x : ℝ} (hx : 1 < x) :
    bottomRamp =ᶠ[nhds x] fun _ : ℝ ↦ (1 : ℝ) := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hy1 : 1 < y := hy
  rw [bottomRamp_def, min_eq_left hy1.le, max_eq_right zero_le_one]

/-- The piecewise-linear ramp `bottomRamp` is continuous, bounded in $[0, 1]$, and satisfies
$h_{xx}(x) = 0$ at every smooth point $x \notin \{0, 1\}$ (`main.tex:220-222`). -/
theorem isAdmissibleBottom_ramp : IsAdmissibleBottom bottomRamp ({0, 1}ᶜ) := by
  rw [isAdmissibleBottom_iff]
  have hcont : Continuous bottomRamp := continuous_const.max (continuous_const.min continuous_id)
  refine ⟨hcont, ?_, fun x hx ↦ ?_⟩
  · refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨y, -, rfl⟩
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 y)⟩
  · have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
    have hx1 : x ≠ 1 := fun h ↦ hx (by simp [h])
    rcases lt_or_gt_of_ne hx0 with hlt0 | hgt0
    · have hev := bottomRamp_eventuallyEq_zero hlt0
      refine ⟨hev.differentiableAt_iff.2 (differentiableAt_const 0), ?_, ?_⟩
      · refine hev.deriv.differentiableAt_iff.2 ?_
        rw [deriv_const']; exact differentiableAt_const 0
      · rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, deriv_const',
          deriv_const]
    · rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
      · have hev := bottomRamp_eventuallyEq_id hgt0 hlt1
        have hid : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun y ↦ (hasDerivAt_id y).deriv
        refine ⟨hev.differentiableAt_iff.2 differentiableAt_id, ?_, ?_⟩
        · refine hev.deriv.differentiableAt_iff.2 ?_
          rw [hid]; exact differentiableAt_const 1
        · rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, hid, deriv_const]
      · have hev := bottomRamp_eventuallyEq_one hgt1
        refine ⟨hev.differentiableAt_iff.2 (differentiableAt_const 1), ?_, ?_⟩
        · refine hev.deriv.differentiableAt_iff.2 ?_
          rw [deriv_const']; exact differentiableAt_const 0
        · rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, deriv_const',
            deriv_const]

/-! ### Uneven-bottom inversion symmetry and Conclusion 2 (``, `main.tex:223-232`) -/

/-- Reversing $u \mapsto -u$ with $h$ and $\delta$ unchanged negates the universal uneven-bottom
coupling term $-\frac{1}{4}\delta (2 h u_x + h_x u)$ (``, `main.tex:224-229`). -/
@[simp] theorem unevenBottomTerm_invertWave (δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenBottomTerm δ h (invertWave u) x t = -unevenBottomTerm δ h u x t := by
  simp only [unevenBottomTerm_def, spaceDeriv_invertWave, invertWave_apply]; ring

/-- General operator-level uneven-bottom inversion principle (``, `main.tex:224-230`). -/
theorem unevenGeneralResidual_invertWave
    (EQ : ℝ → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hEQ : ∀ (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ), EQ (-α) (invertWave u) x t = -EQ α u x t)
    (α δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    EQ (-α) (invertWave u) x t + unevenBottomTerm δ h (invertWave u) x t =
      -(EQ α u x t + unevenBottomTerm δ h u x t) := by
  rw [hEQ, unevenBottomTerm_invertWave]; ring

@[simp] theorem unevenKdVResidual_invertWave (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenKdVResidual (-α) β δ h (invertWave u) x t = -unevenKdVResidual α β δ h u x t := by
  rw [unevenKdVResidual_def, unevenKdVResidual_def, kdvResidual_invertWave,
    unevenBottomTerm_invertWave]; ring

/-- Inversion symmetry for the generalized uneven-bottom KdV equation (``). -/
theorem isUnevenKdVSolution_invertWave {α β δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsUnevenKdVSolution α β δ h u) : IsUnevenKdVSolution (-α) β δ h (invertWave u) :=
  isUnevenKdVSolution_iff.2
    (uneven_invertWave_sol (unevenKdVResidual_invertWave α β δ h u)
      (isUnevenKdVSolution_iff.1 hsol))
theorem isUnevenKdVSolution_invertWave_iff {α β δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsUnevenKdVSolution (-α) β δ h (invertWave u) ↔ IsUnevenKdVSolution α β δ h u :=
  ⟨fun hsol ↦ by simpa using isUnevenKdVSolution_invertWave hsol, isUnevenKdVSolution_invertWave⟩

@[simp] theorem unevenKdV2Residual_invertWave (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenKdV2Residual (-α) β δ h (invertWave u) x t = -unevenKdV2Residual α β δ h u x t := by
  rw [unevenKdV2Residual_def, unevenKdV2Residual_def, kdv2Residual_invertWave,
    unevenBottomTerm_invertWave]; ring

/-- Inversion symmetry for the generalized uneven-bottom KdV2 equation (``). -/
theorem isUnevenKdV2Solution_invertWave {α β δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsUnevenKdV2Solution α β δ h u) : IsUnevenKdV2Solution (-α) β δ h (invertWave u) :=
  isUnevenKdV2Solution_iff.2
    (uneven_invertWave_sol (unevenKdV2Residual_invertWave α β δ h u)
      (isUnevenKdV2Solution_iff.1 hsol))
theorem isUnevenKdV2Solution_invertWave_iff {α β δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsUnevenKdV2Solution (-α) β δ h (invertWave u) ↔ IsUnevenKdV2Solution α β δ h u :=
  ⟨fun hsol ↦ by simpa using isUnevenKdV2Solution_invertWave hsol, isUnevenKdV2Solution_invertWave⟩

@[simp] theorem unevenFifthOrderKdVResidual_invertWave (α β τ δ : ℝ) (h : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenFifthOrderKdVResidual (-α) β τ δ h (invertWave u) x t =
      -unevenFifthOrderKdVResidual α β τ δ h u x t := by
  rw [unevenFifthOrderKdVResidual_def, unevenFifthOrderKdVResidual_def,
    fifthOrderKdVResidual_invertWave, unevenBottomTerm_invertWave]; ring

/-- Inversion symmetry for the generalized uneven-bottom fifth-order KdV equation
(``). -/
theorem isUnevenFifthOrderKdVSolution_invertWave {α β τ δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsUnevenFifthOrderKdVSolution α β τ δ h u) :
    IsUnevenFifthOrderKdVSolution (-α) β τ δ h (invertWave u) :=
  isUnevenFifthOrderKdVSolution_iff.2
    (uneven_invertWave_sol (unevenFifthOrderKdVResidual_invertWave α β τ δ h u)
      (isUnevenFifthOrderKdVSolution_iff.1 hsol))
theorem isUnevenFifthOrderKdVSolution_invertWave_iff {α β τ δ : ℝ} {h : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} :
    IsUnevenFifthOrderKdVSolution (-α) β τ δ h (invertWave u) ↔
      IsUnevenFifthOrderKdVSolution α β τ δ h u :=
  ⟨fun hsol ↦ by simpa using isUnevenFifthOrderKdVSolution_invertWave hsol,
    isUnevenFifthOrderKdVSolution_invertWave⟩

@[simp] theorem unevenGardnerResidual_invertWave (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    unevenGardnerResidual (-α) β τ δ h (invertWave u) x t =
      -unevenGardnerResidual α β τ δ h u x t := by
  rw [unevenGardnerResidual_def, unevenGardnerResidual_def, gardnerResidual_invertWave,
    unevenBottomTerm_invertWave]; ring

/-- Inversion symmetry for the generalized uneven-bottom Gardner equation (``). -/
theorem isUnevenGardnerSolution_invertWave {α β τ δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsUnevenGardnerSolution α β τ δ h u) :
    IsUnevenGardnerSolution (-α) β τ δ h (invertWave u) :=
  isUnevenGardnerSolution_iff.2
    (uneven_invertWave_sol (unevenGardnerResidual_invertWave α β τ δ h u)
      (isUnevenGardnerSolution_iff.1 hsol))
theorem isUnevenGardnerSolution_invertWave_iff {α β τ δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsUnevenGardnerSolution (-α) β τ δ h (invertWave u) ↔
      IsUnevenGardnerSolution α β τ δ h u :=
  ⟨fun hsol ↦ by simpa using isUnevenGardnerSolution_invertWave hsol,
    isUnevenGardnerSolution_invertWave⟩

/-- **Conclusion 2** (`main.tex:231`): For all four nonlinear wave equations generalized for an
uneven bottom (``: KdV, KdV2, fifth-order KdV, and Gardner), a wave profile $u(x, t)$
is a classical solution with parameter $\alpha$ if and only if $u'(x, t) = -u(x, t)$ is a classical
solution with parameter $\alpha' = -\alpha$. -/
theorem conclusion_two_uneven_bottom (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    (IsUnevenKdVSolution (-α) β δ h (invertWave u) ↔ IsUnevenKdVSolution α β δ h u) ∧
      (IsUnevenKdV2Solution (-α) β δ h (invertWave u) ↔ IsUnevenKdV2Solution α β δ h u) ∧
      (IsUnevenFifthOrderKdVSolution (-α) β τ δ h (invertWave u) ↔
        IsUnevenFifthOrderKdVSolution α β τ δ h u) ∧
      (IsUnevenGardnerSolution (-α) β τ δ h (invertWave u) ↔
        IsUnevenGardnerSolution α β τ δ h u) :=
  ⟨isUnevenKdVSolution_invertWave_iff, isUnevenKdV2Solution_invertWave_iff,
    isUnevenFifthOrderKdVSolution_invertWave_iff, isUnevenGardnerSolution_invertWave_iff⟩

/-! ### Explicit uneven-bottom solutions: constant bottom and sloped linear bottom -/

/-- Over a constant bottom $h(x) = c$, the KdV single soliton with velocity shifted by
$-\frac{1}{2}\delta c$ solves the generalized uneven-bottom KdV equation (``). -/
theorem isUnevenKdVSolution_const_bottom_soliton {α β δ c A : ℝ}
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsUnevenKdVSolution α β δ (fun _ ↦ c)
      (travellingWave A (kdvSolitonB α β A) (kdvSolitonVel α A - (1 / 2) * δ * c) 0
        (fun θ ↦ Real.sech θ ^ 2)) := by
  set B := kdvSolitonB α β A; set v := kdvSolitonVel α A; set veff := v - (1 / 2) * δ * c
  rw [isUnevenKdVSolution_iff]
  refine ⟨fun x t ↦ differentiableAt_travellingWave_time A B veff 0 hasDerivAt_sech_sq x t,
    fun t ↦ contDiff_travellingWave_space A B veff 0 contDiff_sech_sq t, fun x t ↦ ?_⟩
  rw [unevenKdVResidual_def, kdvResidual_sech_sq_travellingWave, unevenBottomTerm_def,
    spaceDeriv_travellingWave A B veff 0 hasDerivAt_sech_sq x t, deriv_const]
  have hBsq : B ^ 2 = (3 * α / (4 * β)) * A := by
    dsimp [B]; rw [kdvSolitonB_def]; exact Real.sq_sqrt hB
  set θ := B * (x - veff * t); set w' := -2 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 3
  have halg :
      ((1 - veff + (2 / 3) * β * B ^ 2) +
          ((3 / 2) * α * A - 2 * β * B ^ 2) * Real.sech θ ^ 2) * (A * B * w') +
        -(1 / 4) * δ * (2 * c * (A * B * w') + 0 * travellingWave A B veff 0
          (fun θ ↦ Real.sech θ ^ 2) x t) =
      ((1 - v + (2 / 3) * β * B ^ 2) +
        ((3 / 2) * α * A - 2 * β * B ^ 2) * Real.sech θ ^ 2) * (A * B * w') := by
    dsimp [veff]; ring
  rw [halg, hBsq]
  have h1 : 1 - v + (2 / 3) * β * (3 * α / (4 * β) * A) = 0 := by
    dsimp [v]; rw [kdvSolitonVel_def]; field_simp [hβ]; ring
  have h2 : (3 / 2) * α * A - 2 * β * (3 * α / (4 * β) * A) = 0 := by field_simp [hβ]; ring
  rw [h1, h2]; ring

private lemma hasDerivAt_slopedBottomWave_time (u₀ δ m_h t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u₀ * Real.exp ((1 / 4) * δ * m_h * s))
      ((1 / 4) * δ * m_h * (u₀ * Real.exp ((1 / 4) * δ * m_h * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 4) * δ * m_h * s) ((1 / 4) * δ * m_h) t := by
    simpa using (hasDerivAt_id t).const_mul ((1 / 4) * δ * m_h)
  exact ((hlin.exp).const_mul u₀).congr_deriv (by ring)

private lemma spaceDeriv_timeOnly (g : ℝ → ℝ) (x t : ℝ) :
    spaceDeriv (fun _ s ↦ g s) x t = 0 := by
  rw [spaceDeriv_def, deriv_const]

private lemma spaceIteratedDeriv_timeOnly (n : ℕ) (hn : 1 ≤ n) (g : ℝ → ℝ) (x t : ℝ) :
    spaceIteratedDeriv n (fun _ s ↦ g s) x t = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    rw [spaceIteratedDeriv_def, iteratedDeriv_succ', deriv_const']
    induction k generalizing x with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := funext ih
      rw [hfun, deriv_const]

private lemma deriv_affine (m_h c_h x : ℝ) :
    deriv (fun y : ℝ ↦ m_h * y + c_h) x = m_h := by
  have h : HasDerivAt (fun y : ℝ ↦ m_h * y + c_h) (m_h * 1) x :=
    ((hasDerivAt_id x).const_mul m_h).add_const c_h
  rw [h.deriv, mul_one]

/-- Over any sloped linear bottom $h(x) = m_h x + c_h$, the spatially uniform exponential wave
$u(x, t) = u_0 \exp(\frac{1}{4}\delta m_h t)$ simultaneously solves all four generalized
uneven-bottom equations (KdV, KdV2, fifth-order KdV, and Gardner) (``). -/
theorem isUnevenSolutions_sloped_bottom_exp (α β τ δ m_h c_h u₀ : ℝ) :
    let h : ℝ → ℝ := fun x ↦ m_h * x + c_h
    let u : ℝ → ℝ → ℝ := fun _ t ↦ u₀ * Real.exp ((1 / 4) * δ * m_h * t)
    IsUnevenKdVSolution α β δ h u ∧
      IsUnevenKdV2Solution α β δ h u ∧
      IsUnevenFifthOrderKdVSolution α β τ δ h u ∧
      IsUnevenGardnerSolution α β τ δ h u := by
  intro h u
  have ht : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t :=
    fun _ t ↦ (hasDerivAt_slopedBottomWave_time u₀ δ m_h t).differentiableAt
  have htd : ∀ x t : ℝ, timeDeriv u x t = (1 / 4) * δ * m_h * u x t :=
    fun _ t ↦ by rw [timeDeriv_def]; exact (hasDerivAt_slopedBottomWave_time u₀ δ m_h t).deriv
  have hbot : ∀ x t : ℝ, unevenBottomTerm δ h u x t = -((1 / 4) * δ * m_h * u x t) := by
    intro x t; rw [unevenBottomTerm_def, spaceDeriv_timeOnly, deriv_affine]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isUnevenKdVSolution_iff]
    refine ⟨ht, fun _ ↦ contDiff_const, fun x t ↦ ?_⟩
    rw [unevenKdVResidual_def, kdvResidual_def, htd, hbot, spaceDeriv_timeOnly,
      spaceIteratedDeriv_timeOnly 3 (by omega)]; ring
  · rw [isUnevenKdV2Solution_iff]
    refine ⟨ht, fun _ ↦ contDiff_const, fun x t ↦ ?_⟩
    rw [unevenKdV2Residual_def, kdv2Residual_def, htd, hbot, spaceDeriv_timeOnly,
      spaceIteratedDeriv_timeOnly 2 (by omega), spaceIteratedDeriv_timeOnly 3 (by omega),
      spaceIteratedDeriv_timeOnly 5 (by omega)]; ring
  · rw [isUnevenFifthOrderKdVSolution_iff]
    refine ⟨ht, fun _ ↦ contDiff_const, fun x t ↦ ?_⟩
    rw [unevenFifthOrderKdVResidual_def, fifthOrderKdVResidual_def, htd, hbot, spaceDeriv_timeOnly,
      spaceIteratedDeriv_timeOnly 3 (by omega), spaceIteratedDeriv_timeOnly 5 (by omega)]; ring
  · rw [isUnevenGardnerSolution_iff]
    refine ⟨ht, fun _ ↦ contDiff_const, fun x t ↦ ?_⟩
    rw [unevenGardnerResidual_def, gardnerResidual_def, htd, hbot, spaceDeriv_timeOnly,
      spaceIteratedDeriv_timeOnly 3 (by omega)]; ring

/-- The sloped-bottom exponential wave $u(x, t) = u_0 \exp(\frac{1}{4}\delta m_h t)$ is
non-constant in time whenever $u_0 \neq 0$, $\delta \neq 0$, and $m_h \neq 0$. -/
theorem sloped_bottom_exp_nonconstant {u₀ δ m_h : ℝ} (hu₀ : u₀ ≠ 0) (hδ : δ ≠ 0) (hm : m_h ≠ 0) :
    u₀ * Real.exp ((1 / 4) * δ * m_h * 0) ≠ u₀ * Real.exp ((1 / 4) * δ * m_h * 1) := by
  rw [mul_zero, Real.exp_zero, mul_one, mul_one]
  intro hEq
  have hexp : Real.exp ((1 / 4) * δ * m_h) = 1 := mul_left_cancel₀ hu₀ (by linarith)
  have h0 : (1 / 4) * δ * m_h = 0 := (Real.exp_eq_one_iff _).1 hexp
  exact mul_ne_zero (mul_ne_zero (by norm_num) hδ) hm h0

private lemma unevenBottomTerm_congr_nhds {δ : ℝ} {h₁ h₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hh : h₁ =ᶠ[nhds x] h₂) :
    unevenBottomTerm δ h₁ u x t = unevenBottomTerm δ h₂ u x t := by
  rw [unevenBottomTerm_def, unevenBottomTerm_def, hh.eq_of_nhds, hh.deriv.eq_of_nhds]

/-- Over the sloped open segment $x \in (0, 1)$ of the piecewise-linear ramp `bottomRamp`, the
spatially uniform exponential wave $u(x, t) = u_0 \exp(\frac{1}{4}\delta t)$ and its $-\alpha$
inversion `invertWave u` annihilate all four uneven-bottom residuals (``). -/
theorem unevenResiduals_ramp_sloped_segment (α β τ δ u₀ : ℝ) :
    let uExp : ℝ → ℝ → ℝ := fun _ s ↦ u₀ * Real.exp ((1 / 4) * δ * s)
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ,
      unevenKdVResidual α β δ bottomRamp uExp x t = 0 ∧
        unevenKdV2Residual α β δ bottomRamp uExp x t = 0 ∧
        unevenFifthOrderKdVResidual α β τ δ bottomRamp uExp x t = 0 ∧
        unevenGardnerResidual α β τ δ bottomRamp uExp x t = 0 ∧
        unevenKdVResidual (-α) β δ bottomRamp (invertWave uExp) x t = 0 ∧
        unevenKdV2Residual (-α) β δ bottomRamp (invertWave uExp) x t = 0 ∧
        unevenFifthOrderKdVResidual (-α) β τ δ bottomRamp (invertWave uExp) x t = 0 ∧
        unevenGardnerResidual (-α) β τ δ bottomRamp (invertWave uExp) x t = 0 := by
  intro uExp x hx t
  have hall := isUnevenSolutions_sloped_bottom_exp α β τ δ 1 0 u₀
  have hu_eq : (fun (_ : ℝ) s ↦ u₀ * Real.exp ((1 / 4) * δ * 1 * s)) = uExp := by
    ext _ s; simp [uExp]
  have hh_eq : (fun y : ℝ ↦ (1 : ℝ) * y + 0) = id := by ext y; simp
  rw [hu_eq, hh_eq] at hall
  rcases hall with ⟨hk1, hk2, hk5, hkg⟩
  have hev := bottomRamp_eventuallyEq_id hx.1 hx.2
  have hbot : unevenBottomTerm δ bottomRamp uExp x t = unevenBottomTerm δ id uExp x t :=
    unevenBottomTerm_congr_nhds hev
  have hkdv : unevenKdVResidual α β δ bottomRamp uExp x t = 0 := by
    rw [unevenKdVResidual_def, hbot, ← unevenKdVResidual_def]
    exact (isUnevenKdVSolution_iff.1 hk1).2.2 x t
  have hkdv2 : unevenKdV2Residual α β δ bottomRamp uExp x t = 0 := by
    rw [unevenKdV2Residual_def, hbot, ← unevenKdV2Residual_def]
    exact (isUnevenKdV2Solution_iff.1 hk2).2.2 x t
  have hkdv5 : unevenFifthOrderKdVResidual α β τ δ bottomRamp uExp x t = 0 := by
    rw [unevenFifthOrderKdVResidual_def, hbot, ← unevenFifthOrderKdVResidual_def]
    exact (isUnevenFifthOrderKdVSolution_iff.1 hk5).2.2 x t
  have hgard : unevenGardnerResidual α β τ δ bottomRamp uExp x t = 0 := by
    rw [unevenGardnerResidual_def, hbot, ← unevenGardnerResidual_def]
    exact (isUnevenGardnerSolution_iff.1 hkg).2.2 x t
  refine ⟨hkdv, hkdv2, hkdv5, hgard, ?_, ?_, ?_, ?_⟩
  · rw [unevenKdVResidual_invertWave, hkdv, neg_zero]
  · rw [unevenKdV2Residual_invertWave, hkdv2, neg_zero]
  · rw [unevenFifthOrderKdVResidual_invertWave, hkdv5, neg_zero]
  · rw [unevenGardnerResidual_invertWave, hgard, neg_zero]

/-- Over the left ($x < 0$) and right ($x > 1$) flat open segments of the piecewise-linear ramp
`bottomRamp`, the unshifted KdV single soliton (on $x < 0$), the velocity-shifted KdV single
soliton with speed $v - \frac{1}{2}\delta$ (on $x > 1$), and their $-\alpha$ inversions annihilate
the uneven-bottom KdV residual (``). -/
theorem unevenKdVResidual_ramp_flat_segments {α β δ A : ℝ}
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    let uRight : ℝ → ℝ → ℝ :=
      travellingWave A (kdvSolitonB α β A) (kdvSolitonVel α A - (1 / 2) * δ) 0
        (fun θ ↦ Real.sech θ ^ 2)
    (∀ x ∈ Set.Iio (0 : ℝ), ∀ t : ℝ,
      unevenKdVResidual α β δ bottomRamp (kdvSingleSoliton α β A) x t = 0 ∧
        unevenKdVResidual (-α) β δ bottomRamp (invertWave (kdvSingleSoliton α β A)) x t = 0) ∧
    (∀ x ∈ Set.Ioi (1 : ℝ), ∀ t : ℝ,
      unevenKdVResidual α β δ bottomRamp uRight x t = 0 ∧
        unevenKdVResidual (-α) β δ bottomRamp (invertWave uRight) x t = 0) := by
  intro uRight
  have hu0_eq :
      travellingWave A (kdvSolitonB α β A) (kdvSolitonVel α A - (1 / 2) * δ * 0) 0
        (fun θ ↦ Real.sech θ ^ 2) = kdvSingleSoliton α β A := by
    ext y s; rw [travellingWave_apply, kdvSingleSoliton_def]; simp only [mul_zero, sub_zero,
      add_zero]
  have hsol0 : IsUnevenKdVSolution α β δ (fun _ ↦ 0) (kdvSingleSoliton α β A) :=
    hu0_eq ▸ isUnevenKdVSolution_const_bottom_soliton (δ := δ) (c := 0) hβ hB
  have hu1_eq :
      travellingWave A (kdvSolitonB α β A) (kdvSolitonVel α A - (1 / 2) * δ * 1) 0
        (fun θ ↦ Real.sech θ ^ 2) = uRight := by
    simp [uRight]
  have hsol1 : IsUnevenKdVSolution α β δ (fun _ ↦ 1) uRight :=
    hu1_eq ▸ isUnevenKdVSolution_const_bottom_soliton (δ := δ) (c := 1) hβ hB
  refine ⟨fun x hx t ↦ ?_, fun x hx t ↦ ?_⟩
  · have hres0 : unevenKdVResidual α β δ bottomRamp (kdvSingleSoliton α β A) x t = 0 := by
      rw [unevenKdVResidual_def, unevenBottomTerm_congr_nhds (bottomRamp_eventuallyEq_zero hx),
        ← unevenKdVResidual_def]
      exact (isUnevenKdVSolution_iff.1 hsol0).2.2 x t
    exact ⟨hres0, by rw [unevenKdVResidual_invertWave, hres0, neg_zero]⟩
  · have hres1 : unevenKdVResidual α β δ bottomRamp uRight x t = 0 := by
      rw [unevenKdVResidual_def, unevenBottomTerm_congr_nhds (bottomRamp_eventuallyEq_one hx),
        ← unevenKdVResidual_def]
      exact (isUnevenKdVSolution_iff.1 hsol1).2.2 x t
    exact ⟨hres1, by rw [unevenKdVResidual_invertWave, hres1, neg_zero]⟩

/-! ### Joint non-vacuity witnesses for all flat-bottom and uneven-bottom equations -/

/-- Joint non-vacuity witness for all four flat-bottom equations: explicit non-constant classical
solutions and their $-\alpha$ inversions for KdV, KdV2, fifth-order KdV (at $\tau = 3/8$),
Gardner on the positive branch (at $\tau = 1/6$), and Gardner on the negative branch (at
$\tau = 1$). -/
theorem exists_nonconstant_flat_bottom_solutions :
    (IsKdVSolution 1 1 (kdvSingleSoliton 1 1 1) ∧
      IsKdVSolution (-1) 1 (invertWave (kdvSingleSoliton 1 1 1)) ∧
      kdvSingleSoliton 1 1 1 0 0 ≠ kdvSingleSoliton 1 1 1 (1 / kdvSolitonB 1 1 1) 0) ∧
    (IsKdV2Solution 1 1 (kdv2Soliton 1 1) ∧
      IsKdV2Solution (-1) 1 (invertWave (kdv2Soliton 1 1)) ∧
      kdv2Soliton 1 1 0 0 ≠ kdv2Soliton 1 1 (1 / kdv2SolitonB 1) 0) ∧
    (IsFifthOrderKdVSolution 1 1 (3 / 8) (fifthOrderKdVSoliton 1 1 (3 / 8)) ∧
      IsFifthOrderKdVSolution (-1) 1 (3 / 8) (invertWave (fifthOrderKdVSoliton 1 1 (3 / 8))) ∧
      fifthOrderKdVSoliton 1 1 (3 / 8) 0 0 ≠
        fifthOrderKdVSoliton 1 1 (3 / 8) (1 / fifthOrderKdVSolitonB 1 (3 / 8)) 0) ∧
    (IsGardnerSolution 1 1 (1 / 6) (gardnerSoliton 1 1 1 (1 / 6) 1) ∧
      IsGardnerSolution (-1) 1 (1 / 6) (invertWave (gardnerSoliton 1 1 1 (1 / 6) 1)) ∧
      gardnerSoliton 1 1 1 (1 / 6) 1 0 0 ≠ gardnerSoliton 1 1 1 (1 / 6) 1 1 0) ∧
    (IsGardnerSolution 1 1 1 (gardnerSoliton (-1) 1 1 1 1) ∧
      IsGardnerSolution (-1) 1 1 (invertWave (gardnerSoliton (-1) 1 1 1 1)) ∧
      gardnerSoliton (-1) 1 1 1 1 0 0 ≠ gardnerSoliton (-1) 1 1 1 1 1 0) := by
  have hkdv : IsKdVSolution 1 1 (kdvSingleSoliton 1 1 1) :=
    isKdVSolution_kdvSingleSoliton one_ne_zero (by norm_num)
  have hkdv_nc : kdvSingleSoliton 1 1 1 0 0 ≠ kdvSingleSoliton 1 1 1 (1 / kdvSolitonB 1 1 1) 0 := by
    simpa using kdvSingleSoliton_nonconstant (α := 1) (β := 1) (A := 1)
      one_ne_zero (by norm_num) 0
  have hkdv2 : IsKdV2Solution 1 1 (kdv2Soliton 1 1) :=
    isKdV2Solution_kdv2Soliton one_ne_zero one_pos
  have hkdv2_nc : kdv2Soliton 1 1 0 0 ≠ kdv2Soliton 1 1 (1 / kdv2SolitonB 1) 0 := by
    simpa using kdv2Soliton_nonconstant (α := 1) (β := 1) one_ne_zero one_pos 0
  have hc5_pos : 0 < fifthOrderDispersionCoeff 1 (3 / 8) := by
    rw [fifthOrderDispersionCoeff_def]; norm_num
  have hB5_pos : 0 < -gardnerBetaPrime 1 (3 / 8) / (52 * fifthOrderDispersionCoeff 1 (3 / 8)) := by
    rw [gardnerBetaPrime_def, fifthOrderDispersionCoeff_def]; norm_num
  have h5 : IsFifthOrderKdVSolution 1 1 (3 / 8) (fifthOrderKdVSoliton 1 1 (3 / 8)) :=
    isFifthOrderKdVSolution_fifthOrderKdVSoliton one_ne_zero hc5_pos.ne' hB5_pos.le
  have h5_nc : fifthOrderKdVSoliton 1 1 (3 / 8) 0 0 ≠
      fifthOrderKdVSoliton 1 1 (3 / 8) (1 / fifthOrderKdVSolitonB 1 (3 / 8)) 0 := by
    simpa using fifthOrderKdVSoliton_nonconstant (α := 1) (β := 1) (τ := 3 / 8)
      one_ne_zero hc5_pos.ne' hB5_pos 0
  have hβ'p_le : gardnerBetaPrime 1 (1 / 6) / (1 : ℝ) ^ 2 ≤ 1 := by
    rw [gardnerBetaPrime_def]; norm_num
  have hgp : IsGardnerSolution 1 1 (1 / 6) (gardnerSoliton 1 1 1 (1 / 6) 1) :=
    isGardnerSolution_gardnerSoliton one_ne_zero one_ne_zero hβ'p_le
  have hBp_pos : 0 < gardnerB 1 1 (1 / 6) 1 := by
    rw [gardnerB_def, gardnerBetaPrime_def]; norm_num
  have hgp_nc : gardnerSoliton 1 1 1 (1 / 6) 1 0 0 ≠ gardnerSoliton 1 1 1 (1 / 6) 1 1 0 := by
    simpa using gardnerSoliton_nonconstant (sign := 1) (α := 1) (β := 1) (τ := 1 / 6) (Δ := 1)
      one_ne_zero one_ne_zero (by rw [gardnerBetaPrime_def]; norm_num) hBp_pos.ne'
      (fun θ ↦ (one_add_mul_cosh_pos hBp_pos.le θ).ne') 0
  have hβ'm_neg : gardnerBetaPrime 1 1 < 0 := by rw [gardnerBetaPrime_def]; norm_num
  have hgm : IsGardnerSolution 1 1 1 (gardnerSoliton (-1) 1 1 1 1) :=
    isGardnerSolution_gardnerSoliton_neg_branch one_ne_zero one_ne_zero hβ'm_neg
  have hBm_lt : gardnerB (-1) 1 1 1 < -1 := by
    rw [gardnerB_def, gardnerBetaPrime_def]
    have hgt : (1 : ℝ) < Real.sqrt (1 - (1 - 3 * 1) / 6 * 1 / 1 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hgm_nc : gardnerSoliton (-1) 1 1 1 1 0 0 ≠ gardnerSoliton (-1) 1 1 1 1 1 0 := by
    simpa using gardnerSoliton_nonconstant (sign := -1) (α := 1) (β := 1) (τ := 1) (Δ := 1)
      one_ne_zero one_ne_zero hβ'm_neg.ne (by linarith)
      (fun θ ↦ by have hch := Real.one_le_cosh θ; nlinarith) 0
  exact ⟨⟨hkdv, isKdVSolution_invertWave hkdv, hkdv_nc⟩,
    ⟨hkdv2, isKdV2Solution_invertWave hkdv2, hkdv2_nc⟩,
    ⟨h5, isFifthOrderKdVSolution_invertWave h5, h5_nc⟩,
    ⟨hgp, isGardnerSolution_invertWave hgp, hgp_nc⟩,
    ⟨hgm, isGardnerSolution_invertWave hgm, hgm_nc⟩⟩

/-- Joint non-vacuity witness for uneven-bottom equations:
(a) the sloped linear bottom $h(x) = x$ is admissible on $[0, 1]$ and admits the time-varying
exponential solution $u(x, t) = e^{t/4}$ (together with its $-\alpha$ inversion) for all four
uneven-bottom equations ($\delta = 1$);
(b) the constant bottom $h(x) = 1$ is globally admissible and admits a spatially non-constant
shifted KdV soliton (together with its $-\alpha$ inversion). -/
theorem exists_nonconstant_uneven_bottom_solutions :
    let uExp : ℝ → ℝ → ℝ := fun _ t ↦ Real.exp ((1 / 4) * t)
    let uShift : ℝ → ℝ → ℝ :=
      travellingWave 1 (kdvSolitonB 1 1 1) (kdvSolitonVel 1 1 - (1 / 2)) 0
        (fun θ ↦ Real.sech θ ^ 2)
    (IsAdmissibleBottom (fun x : ℝ ↦ x) (Set.Icc 0 1) ∧
      uExp 0 0 ≠ uExp 0 1 ∧
      IsUnevenKdVSolution 1 1 1 (fun x ↦ x) uExp ∧
      IsUnevenKdVSolution (-1) 1 1 (fun x ↦ x) (invertWave uExp) ∧
      IsUnevenKdV2Solution 1 1 1 (fun x ↦ x) uExp ∧
      IsUnevenKdV2Solution (-1) 1 1 (fun x ↦ x) (invertWave uExp) ∧
      IsUnevenFifthOrderKdVSolution 1 1 0 1 (fun x ↦ x) uExp ∧
      IsUnevenFifthOrderKdVSolution (-1) 1 0 1 (fun x ↦ x) (invertWave uExp) ∧
      IsUnevenGardnerSolution 1 1 0 1 (fun x ↦ x) uExp ∧
      IsUnevenGardnerSolution (-1) 1 0 1 (fun x ↦ x) (invertWave uExp)) ∧
    (IsAdmissibleBottom (fun _ : ℝ ↦ (1 : ℝ)) Set.univ ∧
      uShift 0 0 ≠ uShift (1 / kdvSolitonB 1 1 1) 0 ∧
      IsUnevenKdVSolution 1 1 1 (fun _ ↦ 1) uShift ∧
      IsUnevenKdVSolution (-1) 1 1 (fun _ ↦ 1) (invertWave uShift)) := by
  intro uExp uShift
  have hadm_lin : IsAdmissibleBottom (fun x : ℝ ↦ x) (Set.Icc 0 1) := by
    simpa using isAdmissibleBottom_affine_Icc 1 0 0 1
  have hall := isUnevenSolutions_sloped_bottom_exp 1 1 0 1 1 0 1
  have hu_eq : (fun (_ : ℝ) t ↦ (1 : ℝ) * Real.exp ((1 / 4) * 1 * 1 * t)) = uExp := by
    ext _ t; simp [uExp]
  have hh_eq : (fun x : ℝ ↦ (1 : ℝ) * x + 0) = fun x : ℝ ↦ x := by ext x; ring
  rw [hu_eq, hh_eq] at hall
  rcases hall with ⟨hk1, hk2, hk5, hkg⟩
  have hexp_nc : uExp 0 0 ≠ uExp 0 1 := by
    simpa [uExp] using sloped_bottom_exp_nonconstant one_ne_zero one_ne_zero one_ne_zero
  have hshift : IsUnevenKdVSolution 1 1 1 (fun _ ↦ 1) uShift := by
    simpa [uShift] using isUnevenKdVSolution_const_bottom_soliton
      (α := 1) (β := 1) (δ := 1) (c := 1) (A := 1) one_ne_zero (by norm_num)
  have hshift_nc : uShift 0 0 ≠ uShift (1 / kdvSolitonB 1 1 1) 0 := by
    have hBpos : 0 < kdvSolitonB 1 1 1 := by
      rw [kdvSolitonB_def]; exact Real.sqrt_pos.2 (by norm_num)
    simp only [uShift, travellingWave_apply, mul_zero, sub_zero, add_zero, one_mul,
      Real.sech_zero, one_pow]
    have harg : kdvSolitonB 1 1 1 * (1 / kdvSolitonB 1 1 1) = 1 := by field_simp [hBpos.ne']
    rw [harg]
    have hsech : Real.sech 1 ^ 2 < 1 := by
      have hch : (1 : ℝ) < Real.cosh 1 := by
        have hsh : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.2 one_ne_zero)
        nlinarith [Real.cosh_sq_sub_sinh_sq 1, Real.cosh_pos 1]
      rw [Real.sech_def, inv_pow]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    linarith
  exact ⟨⟨hadm_lin, hexp_nc, hk1, isUnevenKdVSolution_invertWave hk1,
      hk2, isUnevenKdV2Solution_invertWave hk2,
      hk5, isUnevenFifthOrderKdVSolution_invertWave hk5,
      hkg, isUnevenGardnerSolution_invertWave hkg⟩,
    ⟨isAdmissibleBottom_const 1, hshift_nc, hshift, isUnevenKdVSolution_invertWave hshift⟩⟩

/-- Joint non-vacuity witness showing that the inverted KdV and Gardner soliton families are
simultaneously non-vacuous and spatially non-constant. -/
theorem exists_nonconstant_inverted_kdv_and_gardner_solitons :
    (IsKdVSolution 1 1 (kdvSingleSoliton 1 1 1) ∧
      IsKdVSolution (-1) 1 (invertWave (kdvSingleSoliton 1 1 1)) ∧
      kdvSingleSoliton 1 1 1 0 0 ≠ kdvSingleSoliton 1 1 1 (1 / kdvSolitonB 1 1 1) 0) ∧
    (IsGardnerSolution 1 1 (1 / 6) (gardnerSoliton 1 1 1 (1 / 6) 1) ∧
      IsGardnerSolution (-1) 1 (1 / 6) (invertWave (gardnerSoliton 1 1 1 (1 / 6) 1)) ∧
      gardnerSoliton 1 1 1 (1 / 6) 1 0 0 ≠ gardnerSoliton 1 1 1 (1 / 6) 1 1 0) :=
  ⟨exists_nonconstant_flat_bottom_solutions.1, exists_nonconstant_flat_bottom_solutions.2.2.2.1⟩

end Papers.arxiv_2107_14237

