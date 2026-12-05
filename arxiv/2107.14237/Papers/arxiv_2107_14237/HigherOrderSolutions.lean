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

public import Papers.arxiv_2107_14237.KdVSolutions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Extended KdV, Fifth-Order KdV, and Gardner Equations: Symmetry and Exact Solitons

Subsections 1.2--1.4 and Conclusion 1 (`main.tex:52, 150-216`) of Anna Karczewska and Piotr Rozmej,
*"Inverted solutions of KdV-type and Gardner equations"* (`arXiv:2107.14237v1`), under standard
Lean axioms:

1. **Extended KdV (KdV2) (``, ``)**: fixed-, unit-speed, and
   constant-velocity moving-frame inversion symmetry and equivalences, exact $\mathrm{sech}^2$
   soliton and its $-\alpha$ inversion, and height/width/velocity uniqueness
   (`kdv2_sech_sq_unique_height`, `main.tex:165`).
2. **Fifth-order KdV (``, ``)**: inversion symmetry, unit-speed and
   constant-velocity moving-frame equivalences, $\mathrm{sech}^4$ derivatives up to order 5, and
   exact $\mathrm{sech}^4$ soliton and its $-\alpha$ inversion.
3. **Gardner (``, ``, ``)**: inversion symmetry, unit-speed
   and constant-velocity moving-frame equivalences, and positive ($B \ge 0$) and negative
   ($B < -1$) soliton branches together with their $-\alpha$ inversions.
4. **Conclusion 1 (`main.tex:52, 215`)**: combined flat-bottom inversion across all four equations
   in the fixed frame, the unit-speed moving frame, and any constant-velocity moving frame.
-/

public section

namespace Papers.arxiv_2107_14237

private lemma differentiable_toMovingFrame_uncurry {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    Differentiable ℝ (Function.uncurry (toMovingFrame u)) := by
  have hfn : Function.uncurry (toMovingFrame u) =
      Function.uncurry u ∘ fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2) := by
    ext ⟨xHat, tHat⟩; simp [Function.uncurry, toMovingFrame_apply]
  exact hfn ▸ hu.comp ((differentiable_fst.add differentiable_snd).prodMk differentiable_snd)

private lemma differentiable_toMovingFrameVel_uncurry (c : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    Differentiable ℝ (Function.uncurry (toMovingFrameVel c u)) := by
  have hfn : Function.uncurry (toMovingFrameVel c u) =
      Function.uncurry u ∘ fun p : ℝ × ℝ ↦ (p.1 + c * p.2, p.2) := by
    ext ⟨xHat, tHat⟩; simp [Function.uncurry]
  exact hfn ▸ hu.comp
    ((differentiable_fst.add (differentiable_snd.const_mul c)).prodMk differentiable_snd)

private lemma invertWave_sol {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ}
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

private lemma fromMovingFrame_sol_iff {n : WithTop ℕ∞} {uHat : ℝ → ℝ → ℝ}
    {Rfix Rmov : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat))
    (hres : ∀ x t : ℝ, Rfix (fromMovingFrame uHat) x t = Rmov uHat (x - t) t) :
    ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ fromMovingFrame uHat x s) t) ∧
      (∀ t : ℝ, ContDiff ℝ n (fun y ↦ fromMovingFrame uHat y t)) ∧
      ∀ x t : ℝ, Rfix (fromMovingFrame uHat) x t = 0) ↔
    ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ uHat x s) t) ∧
      (∀ t : ℝ, ContDiff ℝ n (fun y ↦ uHat y t)) ∧
      ∀ x t : ℝ, Rmov uHat x t = 0) := by
  refine ⟨fun ⟨_, hx, heq⟩ ↦ ⟨fun xHat tHat ↦ (hu (xHat, tHat)).comp tHat
      ((differentiableAt_const xHat).prodMk differentiableAt_id),
    fun tHat ↦ by
      simpa [toMovingFrame_fromMovingFrame] using contDiff_toMovingFrame_space (hx tHat),
    fun xHat tHat ↦ by
      have h := hres (xHat + tHat) tHat
      rw [heq (xHat + tHat) tHat, show xHat + tHat - tHat = xHat by ring] at h; exact h.symm⟩,
    fun ⟨_, hx, heq⟩ ↦ ⟨fun x t ↦ differentiableAt_fromMovingFrame_time (hu (x - t, t)),
      fun t ↦ contDiff_fromMovingFrame_space (hx t),
      fun x t ↦ by rw [hres x t, heq (x - t) t]⟩⟩

private lemma fromMovingFrameVel_sol_iff {n : WithTop ℕ∞} {c : ℝ} {uHat : ℝ → ℝ → ℝ}
    {Rfix Rmov : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat))
    (hres : ∀ x t : ℝ, Rfix (fromMovingFrameVel c uHat) x t = Rmov uHat (x - c * t) t) :
    ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ fromMovingFrameVel c uHat x s) t) ∧
      (∀ t : ℝ, ContDiff ℝ n (fun y ↦ fromMovingFrameVel c uHat y t)) ∧
      ∀ x t : ℝ, Rfix (fromMovingFrameVel c uHat) x t = 0) ↔
    ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ uHat x s) t) ∧
      (∀ t : ℝ, ContDiff ℝ n (fun y ↦ uHat y t)) ∧
      ∀ x t : ℝ, Rmov uHat x t = 0) := by
  refine ⟨fun ⟨_, hx, heq⟩ ↦ ⟨fun xHat tHat ↦ (hu (xHat, tHat)).comp tHat
      ((differentiableAt_const xHat).prodMk differentiableAt_id),
    fun tHat ↦ by
      simpa only [toMovingFrameVel_fromMovingFrameVel] using contDiff_toMovingFrameVel_space c
        (hx tHat),
    fun xHat tHat ↦ by
      have h := hres (xHat + c * tHat) tHat
      rw [heq (xHat + c * tHat) tHat, show xHat + c * tHat - c * tHat = xHat by ring] at h
      exact h.symm⟩,
    fun ⟨_, hx, heq⟩ ↦ ⟨fun x t ↦ differentiableAt_fromMovingFrameVel_time (hu (x - c * t, t)),
      fun t ↦ contDiff_fromMovingFrameVel_space c (hx t),
      fun x t ↦ by rw [hres x t, heq (x - c * t) t]⟩⟩

private lemma one_lt_cosh_one : (1 : ℝ) < Real.cosh 1 := by
  have hsh2 : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.2 one_ne_zero)
  nlinarith [Real.cosh_sq_sub_sinh_sq 1, Real.cosh_pos 1]

private lemma sech_sq_strictAnti_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.sech b ^ 2 < Real.sech a ^ 2 := by
  have hcosh : Real.cosh a < Real.cosh b := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab.le)]
    exact hab
  have hsech : Real.sech b < Real.sech a := by
    rw [Real.sech_def, Real.sech_def]
    exact (inv_lt_inv₀ (Real.cosh_pos b) (Real.cosh_pos a)).2 hcosh
  exact pow_lt_pow_left₀ hsech (Real.sech_pos b).le (by norm_num)

private lemma quad_vanish_of_three_roots {c₀ c₁ c₂ w₁ w₂ w₃ : ℝ}
    (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃) (h₂₃ : w₂ ≠ w₃)
    (eq₁ : c₀ + c₁ * w₁ + c₂ * w₁ ^ 2 = 0)
    (eq₂ : c₀ + c₁ * w₂ + c₂ * w₂ ^ 2 = 0)
    (eq₃ : c₀ + c₁ * w₃ + c₂ * w₃ ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hd₁₂ : (w₁ - w₂) * (c₁ + c₂ * (w₁ + w₂)) = 0 := by linear_combination eq₁ - eq₂
  have hd₂₃ : (w₂ - w₃) * (c₁ + c₂ * (w₂ + w₃)) = 0 := by linear_combination eq₂ - eq₃
  have hl₁₂ : c₁ + c₂ * (w₁ + w₂) = 0 := (mul_eq_zero.1 hd₁₂).resolve_left (sub_ne_zero.2 h₁₂)
  have hl₂₃ : c₁ + c₂ * (w₂ + w₃) = 0 := (mul_eq_zero.1 hd₂₃).resolve_left (sub_ne_zero.2 h₂₃)
  have hc₂_mul : c₂ * (w₁ - w₃) = 0 := by linear_combination hl₁₂ - hl₂₃
  have hc₂ : c₂ = 0 := (mul_eq_zero.1 hc₂_mul).resolve_right (sub_ne_zero.2 h₁₃)
  have hc₁ : c₁ = 0 := by linear_combination hl₁₂ - (w₁ + w₂) * hc₂
  have hc₀ : c₀ = 0 := by linear_combination eq₁ - w₁ * hc₁ - w₁ ^ 2 * hc₂
  exact ⟨hc₀, hc₁, hc₂⟩

private lemma sech_pow_travellingWave_nonconstant {A B v : ℝ} {k : ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hk : k ≠ 0) (t : ℝ) :
    A * Real.sech (B * (v * t - v * t)) ^ k ≠
      A * Real.sech (B * (v * t + 1 / B - v * t)) ^ k := by
  rw [show B * (v * t - v * t) = 0 by ring,
    show B * (v * t + 1 / B - v * t) = 1 by field_simp [hB]; ring,
    Real.sech_zero, one_pow, mul_one]
  intro hEq
  have hlt : Real.sech 1 < 1 := by rw [Real.sech_def]; exact inv_lt_one_of_one_lt₀ one_lt_cosh_one
  exact (pow_lt_one₀ (Real.sech_pos 1).le hlt hk).ne (mul_left_cancel₀ hA (by linarith))

/-! ### Subsection 1.2: Extended KdV equation (KdV2) (``, ``) -/

/-- Under $(u, \alpha) \mapsto (-u, -\alpha)$, the fixed-frame KdV2 residual negates
(``, `main.tex:167-174`). -/
@[simp] theorem kdv2Residual_invertWave (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdv2Residual (-α) β (invertWave u) x t = -kdv2Residual α β u x t := by
  simp only [kdv2Residual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
/-- Wave inversion symmetry of the fixed-frame KdV2 equation (``). -/
theorem isKdV2Solution_invertWave {α β : ℝ} {u : ℝ → ℝ → ℝ} (h : IsKdV2Solution α β u) :
    IsKdV2Solution (-α) β (invertWave u) :=
  isKdV2Solution_iff.2 (invertWave_sol (kdv2Residual_invertWave α β u) (isKdV2Solution_iff.1 h))
theorem isKdV2Solution_invertWave_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdV2Solution (-α) β (invertWave u) ↔ IsKdV2Solution α β u :=
  ⟨fun h ↦ by simpa using isKdV2Solution_invertWave h, isKdV2Solution_invertWave⟩
/-- Moving-frame reduction of the KdV2 residual (`main.tex:91, 176`). -/
theorem kdv2Residual_fromMovingFrame {α β : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - t, t)) :
    kdv2Residual α β (fromMovingFrame uHat) x t = kdv2MovingResidual α β uHat (x - t) t := by
  rw [kdv2Residual_def, kdv2MovingResidual_def, timeDeriv_fromMovingFrame hu,
    spaceDeriv_fromMovingFrame, spaceIteratedDeriv_fromMovingFrame,
    spaceIteratedDeriv_fromMovingFrame, spaceIteratedDeriv_fromMovingFrame, fromMovingFrame_apply]
  ring
@[simp] theorem kdv2MovingResidual_invertWave (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdv2MovingResidual (-α) β (invertWave u) x t = -kdv2MovingResidual α β u x t := by
  simp only [kdv2MovingResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
/-- Wave inversion symmetry of the moving-frame KdV2 equation (`main.tex:176`). -/
theorem isKdV2MovingSolution_invertWave {α β : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsKdV2MovingSolution α β u) : IsKdV2MovingSolution (-α) β (invertWave u) :=
  isKdV2MovingSolution_iff.2
    (invertWave_sol (kdv2MovingResidual_invertWave α β u) (isKdV2MovingSolution_iff.1 h))
theorem isKdV2MovingSolution_invertWave_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdV2MovingSolution (-α) β (invertWave u) ↔ IsKdV2MovingSolution α β u :=
  ⟨fun h ↦ by simpa using isKdV2MovingSolution_invertWave h, isKdV2MovingSolution_invertWave⟩
/-- Equivalence between fixed- and moving-frame KdV2 solutions via `fromMovingFrame`. -/
theorem isKdV2Solution_fromMovingFrame_iff {α β : ℝ} {uHat : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat)) :
    IsKdV2Solution α β (fromMovingFrame uHat) ↔ IsKdV2MovingSolution α β uHat :=
  (isKdV2Solution_iff.trans (fromMovingFrame_sol_iff hu fun x t ↦
    kdv2Residual_fromMovingFrame (hu (x - t, t)))).trans isKdV2MovingSolution_iff.symm
/-- Equivalence between moving- and fixed-frame KdV2 solutions via `toMovingFrame`. -/
theorem isKdV2MovingSolution_toMovingFrame_iff {α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    IsKdV2MovingSolution α β (toMovingFrame u) ↔ IsKdV2Solution α β u := by
  simpa [fromMovingFrame_toMovingFrame] using (isKdV2Solution_fromMovingFrame_iff (α := α)
    (β := β) (differentiable_toMovingFrame_uncurry hu)).symm

/-- Differential residual of KdV2 in a frame moving at constant velocity $c \in \mathbb{R}$
(`main.tex:52, 154-158`). -/
noncomputable def kdv2VelMovingResidual (c α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + (1 - c) * spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    (1 / 6) * β * spaceIteratedDeriv 3 u x t -
    (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
    α * β * ((23 / 24) * spaceDeriv u x t * spaceIteratedDeriv 2 u x t +
      (5 / 12) * u x t * spaceIteratedDeriv 3 u x t) +
    (19 / 360) * β ^ 2 * spaceIteratedDeriv 5 u x t
theorem kdv2VelMovingResidual_def (c α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdv2VelMovingResidual c α β u x t =
      timeDeriv u x t + (1 - c) * spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        (1 / 6) * β * spaceIteratedDeriv 3 u x t -
        (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
        α * β * ((23 / 24) * spaceDeriv u x t * spaceIteratedDeriv 2 u x t +
          (5 / 12) * u x t * spaceIteratedDeriv 3 u x t) +
        (19 / 360) * β ^ 2 * spaceIteratedDeriv 5 u x t := by rfl
@[simp] theorem kdv2VelMovingResidual_one (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdv2VelMovingResidual 1 α β u x t = kdv2MovingResidual α β u x t := by
  rw [kdv2VelMovingResidual_def, kdv2MovingResidual_def]; ring
@[simp] theorem kdv2VelMovingResidual_zero (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdv2VelMovingResidual 0 α β u x t = kdv2Residual α β u x t := by
  rw [kdv2VelMovingResidual_def, kdv2Residual_def]; ring

/-- Classical solution predicate for KdV2 in a frame moving with constant velocity
$c \in \mathbb{R}$ (`main.tex:52, 154-158`). -/
def IsKdV2VelMovingSolution (c α β : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, kdv2VelMovingResidual c α β u x t = 0
theorem isKdV2VelMovingSolution_def (c α β : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdV2VelMovingSolution c α β u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdv2VelMovingResidual c α β u x t = 0) := by rfl
@[simp] theorem isKdV2VelMovingSolution_iff {c α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdV2VelMovingSolution c α β u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdv2VelMovingResidual c α β u x t = 0 := by rfl
theorem isKdV2VelMovingSolution_one_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdV2VelMovingSolution 1 α β u ↔ IsKdV2MovingSolution α β u := by
  simp only [isKdV2VelMovingSolution_iff, isKdV2MovingSolution_iff, kdv2VelMovingResidual_one]
theorem isKdV2VelMovingSolution_zero_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdV2VelMovingSolution 0 α β u ↔ IsKdV2Solution α β u := by
  simp only [isKdV2VelMovingSolution_iff, isKdV2Solution_iff, kdv2VelMovingResidual_zero]

/-- Constant-velocity moving-frame reduction of the KdV2 residual (`main.tex:52`). -/
theorem kdv2Residual_fromMovingFrameVel {c α β : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - c * t, t)) :
    kdv2Residual α β (fromMovingFrameVel c uHat) x t =
      kdv2VelMovingResidual c α β uHat (x - c * t) t := by
  rw [kdv2Residual_def, kdv2VelMovingResidual_def, timeDeriv_fromMovingFrameVel hu,
    spaceDeriv_fromMovingFrameVel, spaceIteratedDeriv_fromMovingFrameVel,
    spaceIteratedDeriv_fromMovingFrameVel, spaceIteratedDeriv_fromMovingFrameVel,
    fromMovingFrameVel_apply]
  ring
@[simp] theorem kdv2VelMovingResidual_invertWave (c α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdv2VelMovingResidual c (-α) β (invertWave u) x t =
      -kdv2VelMovingResidual c α β u x t := by
  simp only [kdv2VelMovingResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
/-- Wave inversion symmetry of KdV2 in any constant-velocity moving frame (`main.tex:52, 176`). -/
theorem isKdV2VelMovingSolution_invertWave {c α β : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsKdV2VelMovingSolution c α β u) : IsKdV2VelMovingSolution c (-α) β (invertWave u) :=
  isKdV2VelMovingSolution_iff.2
    (invertWave_sol (kdv2VelMovingResidual_invertWave c α β u) (isKdV2VelMovingSolution_iff.1 h))
theorem isKdV2VelMovingSolution_invertWave_iff {c α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdV2VelMovingSolution c (-α) β (invertWave u) ↔ IsKdV2VelMovingSolution c α β u :=
  ⟨fun h ↦ by simpa using isKdV2VelMovingSolution_invertWave h, isKdV2VelMovingSolution_invertWave⟩
/-- Fixed- vs. constant-velocity moving-frame KdV2 equivalence via `fromMovingFrameVel`. -/
theorem isKdV2Solution_fromMovingFrameVel_iff {c α β : ℝ} {uHat : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat)) :
    IsKdV2Solution α β (fromMovingFrameVel c uHat) ↔ IsKdV2VelMovingSolution c α β uHat :=
  (isKdV2Solution_iff.trans (fromMovingFrameVel_sol_iff hu fun x t ↦
    kdv2Residual_fromMovingFrameVel (hu (x - c * t, t)))).trans isKdV2VelMovingSolution_iff.symm
/-- Constant-velocity moving-frame vs. fixed-frame KdV2 equivalence via `toMovingFrameVel`. -/
theorem isKdV2VelMovingSolution_toMovingFrameVel_iff {c α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    IsKdV2VelMovingSolution c α β (toMovingFrameVel c u) ↔ IsKdV2Solution α β u := by
  simpa only [fromMovingFrameVel_toMovingFrameVel] using
    (isKdV2Solution_fromMovingFrameVel_iff (c := c) (α := α) (β := β)
      (differentiable_toMovingFrameVel_uncurry c hu)).symm

/-! #### Exact analytical $\mathrm{sech}^2$ soliton solution of KdV2 (`main.tex:162-166`) -/

/-- Positive root $z = (43 + \sqrt{2305}) / 152$ of $152 z^2 - 86 z - 3 = 0$ (`main.tex:165`). -/
noncomputable def kdv2SolitonRatio : ℝ := (43 + Real.sqrt 2305) / 152
theorem kdv2SolitonRatio_def : kdv2SolitonRatio = (43 + Real.sqrt 2305) / 152 := by rfl

private lemma kdv2SolitonRatio_sq_eq :
    152 * kdv2SolitonRatio ^ 2 - 86 * kdv2SolitonRatio - 3 = 0 := by
  rw [kdv2SolitonRatio_def]; have hsq : Real.sqrt 2305 ^ 2 = 2305 := Real.sq_sqrt (by norm_num)
  field_simp; nlinarith
private lemma sqrt_2305_bounds : (48 : ℝ) < Real.sqrt 2305 ∧ Real.sqrt 2305 < 49 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
private lemma kdv2SolitonRatio_pos : 0 < kdv2SolitonRatio := by
  rw [kdv2SolitonRatio_def]; linarith [sqrt_2305_bounds.1]

/-- Universal dimensionless amplitude product $\alpha A$ fixed by KdV2 (`main.tex:165`). -/
noncomputable def kdv2SolitonDimlessAmp : ℝ :=
  (3 / 2 - 2 * kdv2SolitonRatio) /
    ((38 / 3) * kdv2SolitonRatio ^ 2 - (11 / 2) * kdv2SolitonRatio)
theorem kdv2SolitonDimlessAmp_def :
    kdv2SolitonDimlessAmp =
      (3 / 2 - 2 * kdv2SolitonRatio) /
        ((38 / 3) * kdv2SolitonRatio ^ 2 - (11 / 2) * kdv2SolitonRatio) := by rfl
private lemma kdv2SolitonDimlessAmp_den_pos :
    0 < (38 / 3) * kdv2SolitonRatio ^ 2 - (11 / 2) * kdv2SolitonRatio := by
  have hz : (91 : ℝ) / 152 < kdv2SolitonRatio := by
    rw [kdv2SolitonRatio_def]; linarith [sqrt_2305_bounds.1]
  nlinarith [kdv2SolitonRatio_pos]
private lemma kdv2SolitonDimlessAmp_pos : 0 < kdv2SolitonDimlessAmp := by
  rw [kdv2SolitonDimlessAmp_def]
  have hz : kdv2SolitonRatio < (92 : ℝ) / 152 := by
    rw [kdv2SolitonRatio_def]; linarith [sqrt_2305_bounds.2]
  exact div_pos (by linarith) kdv2SolitonDimlessAmp_den_pos

/-- Exact amplitude $A(\alpha)$ of the KdV2 $\mathrm{sech}^2$ soliton (`main.tex:165`). -/
noncomputable def kdv2SolitonAmp (α : ℝ) : ℝ := kdv2SolitonDimlessAmp / α
theorem kdv2SolitonAmp_def (α : ℝ) : kdv2SolitonAmp α = kdv2SolitonDimlessAmp / α := by rfl
@[simp] theorem kdv2SolitonAmp_neg (α : ℝ) : kdv2SolitonAmp (-α) = -kdv2SolitonAmp α := by
  rw [kdv2SolitonAmp_def, kdv2SolitonAmp_def, div_neg]
/-- Exact wavenumber $B(\beta)$ of the KdV2 $\mathrm{sech}^2$ soliton (`main.tex:165`). -/
noncomputable def kdv2SolitonB (β : ℝ) : ℝ :=
  Real.sqrt (kdv2SolitonRatio * kdv2SolitonDimlessAmp / β)
theorem kdv2SolitonB_def (β : ℝ) :
    kdv2SolitonB β = Real.sqrt (kdv2SolitonRatio * kdv2SolitonDimlessAmp / β) := by rfl
/-- Exact phase velocity $v$ of the KdV2 $\mathrm{sech}^2$ soliton (`main.tex:165`). -/
noncomputable def kdv2SolitonVel : ℝ :=
  1 + (2 / 3) * (kdv2SolitonRatio * kdv2SolitonDimlessAmp) +
    (38 / 45) * (kdv2SolitonRatio * kdv2SolitonDimlessAmp) ^ 2
theorem kdv2SolitonVel_def :
    kdv2SolitonVel =
      1 + (2 / 3) * (kdv2SolitonRatio * kdv2SolitonDimlessAmp) +
        (38 / 45) * (kdv2SolitonRatio * kdv2SolitonDimlessAmp) ^ 2 := by rfl
/-- Exact analytical $\mathrm{sech}^2$ single-soliton solution of KdV2 (`main.tex:162-166`). -/
noncomputable def kdv2Soliton (α β : ℝ) (x t : ℝ) : ℝ :=
  travellingWave (kdv2SolitonAmp α) (kdv2SolitonB β) kdv2SolitonVel 0
    (fun θ ↦ Real.sech θ ^ 2) x t
theorem kdv2Soliton_def (α β x t : ℝ) :
    kdv2Soliton α β x t =
      kdv2SolitonAmp α * Real.sech (kdv2SolitonB β * (x - kdv2SolitonVel * t)) ^ 2 := by
  simp [kdv2Soliton]
@[simp] theorem kdv2Soliton_neg (α β : ℝ) :
    kdv2Soliton (-α) β = invertWave (kdv2Soliton α β) := by
  unfold kdv2Soliton; rw [kdv2SolitonAmp_neg, travellingWave_neg_amp]

/-- Explicit polynomial-in-$\mathrm{sech}^2$ factorization of the KdV2 residual on any
$\mathrm{sech}^2$ travelling wave (`main.tex:162-166`). -/
theorem kdv2Residual_sech_sq_travellingWave (α β A B v x t : ℝ) :
    kdv2Residual α β (travellingWave A B v 0 (fun θ ↦ Real.sech θ ^ 2)) x t =
      (A * B * (-2 * Real.sinh (B * (x - v * t)) * (Real.cosh (B * (x - v * t)))⁻¹ ^ 3)) *
        ((1 - v + (2 / 3) * (β * B ^ 2) + (38 / 45) * (β * B ^ 2) ^ 2) +
          ((3 / 2) * (α * A) - 2 * (β * B ^ 2) + (11 / 2) * (α * A) * (β * B ^ 2) -
            (38 / 3) * (β * B ^ 2) ^ 2) * Real.sech (B * (x - v * t)) ^ 2 +
          (-(3 / 8) * (α * A) ^ 2 - (43 / 4) * (α * A) * (β * B ^ 2) +
            19 * (β * B ^ 2) ^ 2) * (Real.sech (B * (x - v * t)) ^ 2) ^ 2) := by
  rw [kdv2Residual_def, timeDeriv_travellingWave A B v 0 hasDerivAt_sech_sq x t,
    spaceDeriv_travellingWave A B v 0 hasDerivAt_sech_sq x t,
    spaceIteratedDeriv_two_travellingWave A B v 0 hasDerivAt_sech_sq
      hasDerivAt_sech_sq_deriv1 x t,
    spaceIteratedDeriv_three_travellingWave A B v 0 hasDerivAt_sech_sq
      hasDerivAt_sech_sq_deriv1 hasDerivAt_sech_sq_deriv2 x t,
    spaceIteratedDeriv_five_travellingWave A B v 0 hasDerivAt_sech_sq
      hasDerivAt_sech_sq_deriv1 hasDerivAt_sech_sq_deriv2
      hasDerivAt_sech_sq_deriv3 hasDerivAt_sech_sq_deriv4 x t, travellingWave_apply]; ring

/-- `kdv2Soliton α β` is a classical solution of KdV2 (``, `main.tex:162-166`)
whenever $\alpha \neq 0$ and $\beta > 0$. -/
theorem isKdV2Solution_kdv2Soliton {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    IsKdV2Solution α β (kdv2Soliton α β) := by
  set z := kdv2SolitonRatio; set X := kdv2SolitonDimlessAmp
  set A := kdv2SolitonAmp α; set B := kdv2SolitonB β; set v := kdv2SolitonVel
  have hY : 0 < z * X / β := div_pos (mul_pos kdv2SolitonRatio_pos kdv2SolitonDimlessAmp_pos) hβ
  have hαA : α * A = X := by simp only [A, X, kdv2SolitonAmp_def]; field_simp [hα]
  have hβB2 : β * B ^ 2 = z * X := by
    rw [show B ^ 2 = z * X / β from Real.sq_sqrt hY.le]; field_simp [hβ.ne']
  rw [isKdV2Solution_iff]
  refine ⟨fun x t ↦ differentiableAt_travellingWave_time A B v 0 hasDerivAt_sech_sq x t,
    fun t ↦ contDiff_travellingWave_space A B v 0 contDiff_sech_sq_five t, fun x t ↦ ?_⟩
  change kdv2Residual α β (travellingWave A B v 0 (fun θ ↦ Real.sech θ ^ 2)) x t = 0
  rw [kdv2Residual_sech_sq_travellingWave, hαA, hβB2]
  have hc0 : 1 - v + (2 / 3) * (z * X) + (38 / 45) * (z * X) ^ 2 = 0 := by
    simp only [v, z, X, kdv2SolitonVel_def]; ring
  have hc1 : (3 / 2) * X - 2 * (z * X) + (11 / 2) * X * (z * X) - (38 / 3) * (z * X) ^ 2 = 0 := by
    have hX : ((38 / 3) * z ^ 2 - (11 / 2) * z) * X = 3 / 2 - 2 * z :=
      mul_div_cancel₀ _ kdv2SolitonDimlessAmp_den_pos.ne'
    linear_combination -X * hX
  have hc2 : -(3 / 8) * X ^ 2 - (43 / 4) * X * (z * X) + 19 * (z * X) ^ 2 = 0 := by
    linear_combination (X ^ 2 / 8) * kdv2SolitonRatio_sq_eq
  rw [hc0, hc1, hc2]; ring

/-- The KdV2 $\mathrm{sech}^2$ soliton in moving coordinates `toMovingFrame (kdv2Soliton α β)`
solves the moving-frame KdV2 equation (`main.tex:91, 162-166, 176`) whenever $\alpha \neq 0$ and
$\beta > 0$. -/
theorem isKdV2MovingSolution_kdv2Soliton {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    IsKdV2MovingSolution α β (toMovingFrame (kdv2Soliton α β)) :=
  (isKdV2MovingSolution_toMovingFrame_iff
    (differentiable_travellingWave_uncurry (kdv2SolitonAmp α) (kdv2SolitonB β) kdv2SolitonVel 0
      hasDerivAt_sech_sq)).2 (isKdV2Solution_kdv2Soliton hα hβ)

/-- The inverted KdV2 $\mathrm{sech}^2$ soliton `kdv2Soliton (-α) β` solves the fixed-frame KdV2
equation with parameter $-\alpha$ whenever $\alpha \neq 0$ and $\beta > 0$ (``). -/
theorem isKdV2Solution_kdv2Soliton_neg {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    IsKdV2Solution (-α) β (kdv2Soliton (-α) β) :=
  kdv2Soliton_neg α β ▸ isKdV2Solution_invertWave (isKdV2Solution_kdv2Soliton hα hβ)

/-- The inverted KdV2 $\mathrm{sech}^2$ soliton `toMovingFrame (kdv2Soliton (-α) β)` solves the
moving-frame KdV2 equation with parameter $-\alpha$ (`main.tex:176`). -/
theorem isKdV2MovingSolution_kdv2Soliton_neg {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    IsKdV2MovingSolution (-α) β (toMovingFrame (kdv2Soliton (-α) β)) :=
  kdv2Soliton_neg α β ▸ toMovingFrame_invertWave (kdv2Soliton α β) ▸
    isKdV2MovingSolution_invertWave (isKdV2MovingSolution_kdv2Soliton hα hβ)

/-- The KdV2 $\mathrm{sech}^2$ soliton in any constant-velocity moving frame solves
`IsKdV2VelMovingSolution c α β` (`main.tex:52, 162-166`). -/
theorem isKdV2VelMovingSolution_kdv2Soliton {c α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    IsKdV2VelMovingSolution c α β (toMovingFrameVel c (kdv2Soliton α β)) :=
  (isKdV2VelMovingSolution_toMovingFrameVel_iff
    (differentiable_travellingWave_uncurry (kdv2SolitonAmp α) (kdv2SolitonB β) kdv2SolitonVel 0
      hasDerivAt_sech_sq)).2 (isKdV2Solution_kdv2Soliton hα hβ)

/-- The inverted KdV2 $\mathrm{sech}^2$ soliton in any constant-velocity moving frame solves
`IsKdV2VelMovingSolution c (-α) β` (`main.tex:52, 176`). -/
theorem isKdV2VelMovingSolution_kdv2Soliton_neg {c α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    IsKdV2VelMovingSolution c (-α) β (toMovingFrameVel c (kdv2Soliton (-α) β)) :=
  kdv2Soliton_neg α β ▸ toMovingFrameVel_invertWave c (kdv2Soliton α β) ▸
    isKdV2VelMovingSolution_invertWave (isKdV2VelMovingSolution_kdv2Soliton hα hβ)

private lemma kdv2_coeff_root_solve {X Y v : ℝ} (hX : X ≠ 0) (hY : 0 < Y)
    (hc₀ : 1 - v + (2 / 3) * Y + (38 / 45) * Y ^ 2 = 0)
    (hc₁ : (3 / 2) * X - 2 * Y + (11 / 2) * X * Y - (38 / 3) * Y ^ 2 = 0)
    (hc₂ : -(3 / 8) * X ^ 2 - (43 / 4) * X * Y + 19 * Y ^ 2 = 0) :
    X = kdv2SolitonDimlessAmp ∧ Y = kdv2SolitonRatio * kdv2SolitonDimlessAmp ∧
      v = kdv2SolitonVel := by
  set z := Y / X
  have hYeq : Y = z * X := by dsimp [z]; field_simp [hX]
  have hz_quad : 152 * z ^ 2 - 86 * z - 3 = 0 := by
    have hc₂' : -(3 / 8) * X ^ 2 - (43 / 4) * X * (z * X) + 19 * (z * X) ^ 2 = 0 := hYeq ▸ hc₂
    have hmul : X ^ 2 * (152 * z ^ 2 - 86 * z - 3) = 0 := by linear_combination 8 * hc₂'
    exact (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero 2 hX)
  have hsq_eq : (152 * z - 43) ^ 2 = Real.sqrt 2305 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; linear_combination 152 * hz_quad
  have hXrel : ((38 / 3) * z ^ 2 - (11 / 2) * z) * X = 3 / 2 - 2 * z := by
    have hc₁' : (3 / 2) * X - 2 * (z * X) + (11 / 2) * X * (z * X) - (38 / 3) * (z * X) ^ 2 = 0 :=
      hYeq ▸ hc₁
    have hmul : X * (((38 / 3) * z ^ 2 - (11 / 2) * z) * X - (3 / 2 - 2 * z)) = 0 := by
      linear_combination -hc₁'
    linarith [(mul_eq_zero.1 hmul).resolve_left hX]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq_eq with hpos_root | hneg_root
  · have hz_eq : z = kdv2SolitonRatio := by rw [kdv2SolitonRatio_def]; linarith
    have hX_eq : X = kdv2SolitonDimlessAmp := by
      rw [kdv2SolitonDimlessAmp_def, eq_div_iff kdv2SolitonDimlessAmp_den_pos.ne']
      rw [hz_eq] at hXrel; linarith
    have hY_eq : Y = kdv2SolitonRatio * kdv2SolitonDimlessAmp := by rw [hYeq, hz_eq, hX_eq]
    have hv_eq : v = kdv2SolitonVel := by rw [kdv2SolitonVel_def]; rw [hY_eq] at hc₀; linarith
    exact ⟨hX_eq, hY_eq, hv_eq⟩
  · exfalso
    have hz_neg : z < 0 := by linarith [sqrt_2305_bounds.1]
    have h1 : 0 < (38 / 3) * z ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hz_neg.ne)
    have h2 : 0 < -(11 / 2) * z := by linarith
    have hcoef_pos : 0 < (38 / 3) * z ^ 2 - (11 / 2) * z := by linarith
    have hmul_pos : 0 < ((38 / 3) * z ^ 2 - (11 / 2) * z) * X := by rw [hXrel]; linarith
    have hXpos : 0 < X := pos_of_mul_pos_right hmul_pos hcoef_pos.le
    have hYneg : Y < 0 := by rw [hYeq]; exact mul_neg_of_neg_of_pos hz_neg hXpos
    linarith

/-- **Unique soliton height for KdV2** (`main.tex:165`): for fixed $\alpha \neq 0$ and $\beta > 0$,
any nontrivial $\mathrm{sech}^2$ travelling-wave solution $A\,\mathrm{sech}^2(B(x - v t))$ of
KdV2 has unique amplitude $A = A(\alpha)$, wavenumber $B^2 = B(\beta)^2$, and phase velocity
$v = v_{\mathrm{KdV2}}$. -/
theorem kdv2_sech_sq_unique_height {α β A B v : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hsol : IsKdV2Solution α β (travellingWave A B v 0 (fun θ ↦ Real.sech θ ^ 2))) :
    A = kdv2SolitonAmp α ∧ B ^ 2 = kdv2SolitonB β ^ 2 ∧ v = kdv2SolitonVel := by
  have hpoly : ∀ θ : ℝ, 0 < θ →
      (1 - v + (2 / 3) * (β * B ^ 2) + (38 / 45) * (β * B ^ 2) ^ 2) +
        ((3 / 2) * (α * A) - 2 * (β * B ^ 2) + (11 / 2) * (α * A) * (β * B ^ 2) -
          (38 / 3) * (β * B ^ 2) ^ 2) * Real.sech θ ^ 2 +
        (-(3 / 8) * (α * A) ^ 2 - (43 / 4) * (α * A) * (β * B ^ 2) +
          19 * (β * B ^ 2) ^ 2) * (Real.sech θ ^ 2) ^ 2 = 0 := by
    intro θ hθ
    have hres := (isKdV2Solution_iff.1 hsol).2.2 (θ / B) 0
    rw [kdv2Residual_sech_sq_travellingWave, show B * (θ / B - v * 0) = θ by field_simp [hB]; ring]
      at hres
    have hfac : A * B * (-2 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 3) ≠ 0 := by
      have hsh : Real.sinh θ ≠ 0 := (Real.sinh_pos_iff.2 hθ).ne'
      have hch : (Real.cosh θ)⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero (Real.cosh_pos θ).ne')
      exact mul_ne_zero (mul_ne_zero hA hB) (mul_ne_zero (mul_ne_zero (by norm_num) hsh) hch)
    exact (mul_eq_zero.1 hres).resolve_left hfac
  have hw₁₂ : Real.sech 1 ^ 2 ≠ Real.sech 2 ^ 2 :=
    (sech_sq_strictAnti_of_nonneg (by norm_num) (by norm_num)).ne'
  have hw₁₃ : Real.sech 1 ^ 2 ≠ Real.sech 3 ^ 2 :=
    (sech_sq_strictAnti_of_nonneg (by norm_num) (by norm_num)).ne'
  have hw₂₃ : Real.sech 2 ^ 2 ≠ Real.sech 3 ^ 2 :=
    (sech_sq_strictAnti_of_nonneg (by norm_num) (by norm_num)).ne'
  rcases quad_vanish_of_three_roots hw₁₂ hw₁₃ hw₂₃ (hpoly 1 zero_lt_one)
    (hpoly 2 (by norm_num)) (hpoly 3 (by norm_num)) with ⟨hc₀, hc₁, hc₂⟩
  rcases kdv2_coeff_root_solve (mul_ne_zero hα hA) (mul_pos hβ (sq_pos_of_ne_zero hB))
    hc₀ hc₁ hc₂ with ⟨hX_eq, hY_eq, hv_eq⟩
  refine ⟨?_, ?_, hv_eq⟩
  · rw [kdv2SolitonAmp_def, eq_div_iff hα]; linarith
  · have hnn : 0 ≤ kdv2SolitonRatio * kdv2SolitonDimlessAmp / β :=
      div_nonneg (mul_nonneg kdv2SolitonRatio_pos.le kdv2SolitonDimlessAmp_pos.le) hβ.le
    rw [kdv2SolitonB_def, Real.sq_sqrt hnn, eq_div_iff hβ.ne']; linarith

/-- For $\alpha \neq 0$ and $\beta > 0$, `kdv2Soliton α β` is spatially non-constant at every
time $t$. -/
theorem kdv2Soliton_nonconstant {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (t : ℝ) :
    kdv2Soliton α β (kdv2SolitonVel * t) t ≠
      kdv2Soliton α β (kdv2SolitonVel * t + 1 / kdv2SolitonB β) t := by
  rw [kdv2Soliton_def, kdv2Soliton_def]
  exact sech_pow_travellingWave_nonconstant (div_ne_zero kdv2SolitonDimlessAmp_pos.ne' hα)
    (Real.sqrt_pos.2 (div_pos (mul_pos kdv2SolitonRatio_pos kdv2SolitonDimlessAmp_pos) hβ)).ne'
    (by decide) t

/-! ### Subsection 1.3: Fifth-order KdV equation (``, ``) -/

/-- Under $(u, \alpha) \mapsto (-u, -\alpha)$ with $\beta, \tau$ unchanged, the fifth-order KdV
residual (``) negates (`main.tex:192`). -/
@[simp] theorem fifthOrderKdVResidual_invertWave (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fifthOrderKdVResidual (-α) β τ (invertWave u) x t = -fifthOrderKdVResidual α β τ u x t := by
  simp only [fifthOrderKdVResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
/-- Wave inversion symmetry of the fixed-frame fifth-order KdV equation (`main.tex:192`). -/
theorem isFifthOrderKdVSolution_invertWave {α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsFifthOrderKdVSolution α β τ u) : IsFifthOrderKdVSolution (-α) β τ (invertWave u) :=
  isFifthOrderKdVSolution_iff.2
    (invertWave_sol (fifthOrderKdVResidual_invertWave α β τ u) (isFifthOrderKdVSolution_iff.1 h))
theorem isFifthOrderKdVSolution_invertWave_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFifthOrderKdVSolution (-α) β τ (invertWave u) ↔ IsFifthOrderKdVSolution α β τ u :=
  ⟨fun h ↦ by simpa using isFifthOrderKdVSolution_invertWave h,
    isFifthOrderKdVSolution_invertWave⟩
/-- Moving-frame reduction of the fifth-order KdV residual (`main.tex:91`). -/
theorem fifthOrderKdVResidual_fromMovingFrame {α β τ : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - t, t)) :
    fifthOrderKdVResidual α β τ (fromMovingFrame uHat) x t =
      fifthOrderKdVMovingResidual α β τ uHat (x - t) t := by
  rw [fifthOrderKdVResidual_def, fifthOrderKdVMovingResidual_def, timeDeriv_fromMovingFrame hu,
    spaceDeriv_fromMovingFrame, spaceIteratedDeriv_fromMovingFrame,
    spaceIteratedDeriv_fromMovingFrame, fromMovingFrame_apply]; ring
@[simp] theorem fifthOrderKdVMovingResidual_invertWave (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fifthOrderKdVMovingResidual (-α) β τ (invertWave u) x t =
      -fifthOrderKdVMovingResidual α β τ u x t := by
  simp only [fifthOrderKdVMovingResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
theorem isFifthOrderKdVMovingSolution_invertWave {α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsFifthOrderKdVMovingSolution α β τ u) :
    IsFifthOrderKdVMovingSolution (-α) β τ (invertWave u) :=
  isFifthOrderKdVMovingSolution_iff.2 (invertWave_sol
    (fifthOrderKdVMovingResidual_invertWave α β τ u) (isFifthOrderKdVMovingSolution_iff.1 h))
theorem isFifthOrderKdVMovingSolution_invertWave_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFifthOrderKdVMovingSolution (-α) β τ (invertWave u) ↔
      IsFifthOrderKdVMovingSolution α β τ u :=
  ⟨fun h ↦ by simpa using isFifthOrderKdVMovingSolution_invertWave h,
    isFifthOrderKdVMovingSolution_invertWave⟩
/-- Fixed- vs. moving-frame equivalence for fifth-order KdV via `fromMovingFrame`. -/
theorem isFifthOrderKdVSolution_fromMovingFrame_iff {α β τ : ℝ} {uHat : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat)) :
    IsFifthOrderKdVSolution α β τ (fromMovingFrame uHat) ↔
      IsFifthOrderKdVMovingSolution α β τ uHat :=
  (isFifthOrderKdVSolution_iff.trans (fromMovingFrame_sol_iff hu fun x t ↦
    fifthOrderKdVResidual_fromMovingFrame (hu (x - t, t)))).trans
    isFifthOrderKdVMovingSolution_iff.symm
/-- Moving- vs. fixed-frame equivalence for fifth-order KdV via `toMovingFrame`. -/
theorem isFifthOrderKdVMovingSolution_toMovingFrame_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    IsFifthOrderKdVMovingSolution α β τ (toMovingFrame u) ↔ IsFifthOrderKdVSolution α β τ u := by
  simpa [fromMovingFrame_toMovingFrame] using (isFifthOrderKdVSolution_fromMovingFrame_iff
    (α := α) (β := β) (τ := τ) (differentiable_toMovingFrame_uncurry hu)).symm

/-- Differential residual of fifth-order KdV in a frame moving at constant velocity
$c \in \mathbb{R}$ (`main.tex:52, 183-186`). -/
noncomputable def fifthOrderKdVVelMovingResidual (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + (1 - c) * spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    β * ((1 - 3 * τ) / 6) * spaceIteratedDeriv 3 u x t +
    β ^ 2 * ((19 - 30 * τ - 45 * τ ^ 2) / 360) * spaceIteratedDeriv 5 u x t
theorem fifthOrderKdVVelMovingResidual_def (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fifthOrderKdVVelMovingResidual c α β τ u x t =
      timeDeriv u x t + (1 - c) * spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        β * ((1 - 3 * τ) / 6) * spaceIteratedDeriv 3 u x t +
        β ^ 2 * ((19 - 30 * τ - 45 * τ ^ 2) / 360) * spaceIteratedDeriv 5 u x t := by rfl
@[simp] theorem fifthOrderKdVVelMovingResidual_one (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fifthOrderKdVVelMovingResidual 1 α β τ u x t = fifthOrderKdVMovingResidual α β τ u x t := by
  rw [fifthOrderKdVVelMovingResidual_def, fifthOrderKdVMovingResidual_def]; ring
@[simp] theorem fifthOrderKdVVelMovingResidual_zero (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fifthOrderKdVVelMovingResidual 0 α β τ u x t = fifthOrderKdVResidual α β τ u x t := by
  rw [fifthOrderKdVVelMovingResidual_def, fifthOrderKdVResidual_def]; ring

/-- Classical solution predicate for fifth-order KdV in a constant-velocity moving frame
(`main.tex:52, 183-186`). -/
def IsFifthOrderKdVVelMovingSolution (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, fifthOrderKdVVelMovingResidual c α β τ u x t = 0
theorem isFifthOrderKdVVelMovingSolution_def (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsFifthOrderKdVVelMovingSolution c α β τ u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, fifthOrderKdVVelMovingResidual c α β τ u x t = 0) := by rfl
@[simp] theorem isFifthOrderKdVVelMovingSolution_iff {c α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFifthOrderKdVVelMovingSolution c α β τ u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, fifthOrderKdVVelMovingResidual c α β τ u x t = 0 := by rfl
theorem isFifthOrderKdVVelMovingSolution_one_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFifthOrderKdVVelMovingSolution 1 α β τ u ↔ IsFifthOrderKdVMovingSolution α β τ u := by
  simp only [isFifthOrderKdVVelMovingSolution_iff, isFifthOrderKdVMovingSolution_iff,
    fifthOrderKdVVelMovingResidual_one]
theorem isFifthOrderKdVVelMovingSolution_zero_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFifthOrderKdVVelMovingSolution 0 α β τ u ↔ IsFifthOrderKdVSolution α β τ u := by
  simp only [isFifthOrderKdVVelMovingSolution_iff, isFifthOrderKdVSolution_iff,
    fifthOrderKdVVelMovingResidual_zero]
/-- Constant-velocity moving-frame reduction of the fifth-order KdV residual (`main.tex:52`). -/
theorem fifthOrderKdVResidual_fromMovingFrameVel {c α β τ : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - c * t, t)) :
    fifthOrderKdVResidual α β τ (fromMovingFrameVel c uHat) x t =
      fifthOrderKdVVelMovingResidual c α β τ uHat (x - c * t) t := by
  rw [fifthOrderKdVResidual_def, fifthOrderKdVVelMovingResidual_def,
    timeDeriv_fromMovingFrameVel hu, spaceDeriv_fromMovingFrameVel,
    spaceIteratedDeriv_fromMovingFrameVel, spaceIteratedDeriv_fromMovingFrameVel,
    fromMovingFrameVel_apply]; ring
@[simp] theorem fifthOrderKdVVelMovingResidual_invertWave (c α β τ : ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    fifthOrderKdVVelMovingResidual c (-α) β τ (invertWave u) x t =
      -fifthOrderKdVVelMovingResidual c α β τ u x t := by
  simp only [fifthOrderKdVVelMovingResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
/-- Wave inversion symmetry of fifth-order KdV in any constant-velocity moving frame
(`main.tex:52, 192`). -/
theorem isFifthOrderKdVVelMovingSolution_invertWave {c α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsFifthOrderKdVVelMovingSolution c α β τ u) :
    IsFifthOrderKdVVelMovingSolution c (-α) β τ (invertWave u) :=
  isFifthOrderKdVVelMovingSolution_iff.2 (invertWave_sol
    (fifthOrderKdVVelMovingResidual_invertWave c α β τ u)
    (isFifthOrderKdVVelMovingSolution_iff.1 h))
theorem isFifthOrderKdVVelMovingSolution_invertWave_iff {c α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFifthOrderKdVVelMovingSolution c (-α) β τ (invertWave u) ↔
      IsFifthOrderKdVVelMovingSolution c α β τ u :=
  ⟨fun h ↦ by simpa using isFifthOrderKdVVelMovingSolution_invertWave h,
    isFifthOrderKdVVelMovingSolution_invertWave⟩
/-- Fixed- vs. constant-velocity moving-frame fifth-order KdV equivalence via
`fromMovingFrameVel`. -/
theorem isFifthOrderKdVSolution_fromMovingFrameVel_iff {c α β τ : ℝ} {uHat : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat)) :
    IsFifthOrderKdVSolution α β τ (fromMovingFrameVel c uHat) ↔
      IsFifthOrderKdVVelMovingSolution c α β τ uHat :=
  (isFifthOrderKdVSolution_iff.trans (fromMovingFrameVel_sol_iff hu fun x t ↦
    fifthOrderKdVResidual_fromMovingFrameVel (hu (x - c * t, t)))).trans
    isFifthOrderKdVVelMovingSolution_iff.symm
/-- Constant-velocity moving-frame vs. fixed-frame fifth-order KdV equivalence via
`toMovingFrameVel`. -/
theorem isFifthOrderKdVVelMovingSolution_toMovingFrameVel_iff {c α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    IsFifthOrderKdVVelMovingSolution c α β τ (toMovingFrameVel c u) ↔
      IsFifthOrderKdVSolution α β τ u := by
  simpa only [fromMovingFrameVel_toMovingFrameVel] using
    (isFifthOrderKdVSolution_fromMovingFrameVel_iff (c := c) (α := α) (β := β)
      (τ := τ) (differentiable_toMovingFrameVel_uncurry c hu)).symm

/-! #### Exact $\mathrm{sech}^4$ solitary-wave solution of fifth-order KdV (``) -/

/-- Fifth-order KdV solitary-wave profile $A \mathrm{sech}^4[B(x - v t)]$ (``). -/
noncomputable def fifthOrderSoliton (A B v : ℝ) (x t : ℝ) : ℝ :=
  travellingWave A B v 0 (fun θ ↦ Real.sech θ ^ 4) x t
theorem fifthOrderSoliton_def (A B v x t : ℝ) :
    fifthOrderSoliton A B v x t = A * Real.sech (B * (x - v * t)) ^ 4 := by
  simp [fifthOrderSoliton]
@[simp] theorem fifthOrderSoliton_neg_amp (A B v : ℝ) :
    fifthOrderSoliton (-A) B v = invertWave (fifthOrderSoliton A B v) :=
  travellingWave_neg_amp A B v (fun θ ↦ Real.sech θ ^ 4)
/-- Every spatial slice of `fifthOrderSoliton A B v` is of class $C^5$. -/
theorem contDiff_fifthOrderSoliton_space (A B v t : ℝ) :
    ContDiff ℝ 5 (fun y ↦ fifthOrderSoliton A B v y t) :=
  contDiff_travellingWave_space A B v 0 (Real.contDiff_sech.pow 4) t

/-- First derivative of $\mathrm{sech}^4(\theta)$. -/
theorem hasDerivAt_sech_pow4 (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sech y ^ 4) (-4 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 5) θ := by
  refine ((Real.hasDerivAt_sech θ).pow 4).congr_deriv ?_
  rw [Real.sech_def, Real.tanh_eq_sinh_div_cosh]; ring
/-- Second derivative of $\mathrm{sech}^4(\theta)$. -/
theorem hasDerivAt_sech_pow4_deriv1 (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -4 * Real.sinh y * (Real.cosh y)⁻¹ ^ 5)
      (16 * Real.sech θ ^ 4 - 20 * Real.sech θ ^ 6) θ := by
  have hinv := (Real.hasDerivAt_cosh θ).inv (Real.cosh_pos θ).ne'
  have hpow5 : HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 5)
      (5 * (Real.cosh θ)⁻¹ ^ (5 - 1) * (-(Real.sinh θ) / (Real.cosh θ) ^ 2)) θ := hinv.pow 5
  refine (((Real.hasDerivAt_sinh θ).const_mul (-4)).mul hpow5).congr_deriv ?_
  have hcs : Real.sinh θ ^ 2 = Real.cosh θ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hc0 : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  rw [Real.sech_def, show (5 - 1 : ℕ) = 4 from rfl]; field_simp [hc0]; rw [hcs]; ring
/-- Third derivative of $\mathrm{sech}^4(\theta)$. -/
theorem hasDerivAt_sech_pow4_deriv2 (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 16 * Real.sech y ^ 4 - 20 * Real.sech y ^ 6)
      ((16 - 30 * Real.sech θ ^ 2) * (-4 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 5)) θ := by
  refine ((((Real.hasDerivAt_sech θ).pow 4).const_mul 16).sub
    (((Real.hasDerivAt_sech θ).pow 6).const_mul 20)).congr_deriv ?_
  rw [Real.sech_def, Real.tanh_eq_sinh_div_cosh]; ring
/-- Fourth derivative of $\mathrm{sech}^4(\theta)$. -/
theorem hasDerivAt_sech_pow4_deriv3 (θ : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ (16 - 30 * Real.sech y ^ 2) * (-4 * Real.sinh y * (Real.cosh y)⁻¹ ^ 5))
      (256 * Real.sech θ ^ 4 - 1040 * Real.sech θ ^ 6 + 840 * Real.sech θ ^ 8) θ := by
  refine ((((hasDerivAt_sech_sq θ).const_mul 30).const_sub 16).mul
    (hasDerivAt_sech_pow4_deriv1 θ)).congr_deriv ?_
  have hcs : Real.sinh θ ^ 2 = Real.cosh θ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hc0 : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  rw [Real.sech_def]; field_simp [hc0]; nlinarith
/-- Fifth derivative of $\mathrm{sech}^4(\theta)$. -/
theorem hasDerivAt_sech_pow4_deriv4 (θ : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ 256 * Real.sech y ^ 4 - 1040 * Real.sech y ^ 6 + 840 * Real.sech y ^ 8)
      ((256 - 1560 * Real.sech θ ^ 2 + 1680 * Real.sech θ ^ 4) *
        (-4 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 5)) θ := by
  refine (((((Real.hasDerivAt_sech θ).pow 4).const_mul 256).sub
    (((Real.hasDerivAt_sech θ).pow 6).const_mul 1040)).add
    (((Real.hasDerivAt_sech θ).pow 8).const_mul 840)).congr_deriv ?_
  rw [Real.sech_def, Real.tanh_eq_sinh_div_cosh]; ring

/-- Wavenumber $B = \sqrt{-c_3 / (52 c_5)}$ of the exact fifth-order KdV soliton. -/
noncomputable def fifthOrderKdVSolitonB (β τ : ℝ) : ℝ :=
  Real.sqrt (-gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ))
theorem fifthOrderKdVSolitonB_def (β τ : ℝ) :
    fifthOrderKdVSolitonB β τ =
      Real.sqrt (-gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) := by rfl
/-- Amplitude $A = -1120 c_5 B^4 / \alpha$ of the exact fifth-order KdV soliton. -/
noncomputable def fifthOrderKdVSolitonAmp (α β τ : ℝ) : ℝ :=
  -(1120 * fifthOrderDispersionCoeff β τ *
    (-gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) ^ 2) / α
theorem fifthOrderKdVSolitonAmp_def (α β τ : ℝ) :
    fifthOrderKdVSolitonAmp α β τ =
      -(1120 * fifthOrderDispersionCoeff β τ *
        (-gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) ^ 2) / α := by rfl
@[simp] theorem fifthOrderKdVSolitonAmp_neg (α β τ : ℝ) :
    fifthOrderKdVSolitonAmp (-α) β τ = -fifthOrderKdVSolitonAmp α β τ := by
  rw [fifthOrderKdVSolitonAmp_def, fifthOrderKdVSolitonAmp_def, div_neg]
/-- Phase velocity $v = 1 + 16 c_3 B^2 + 256 c_5 B^4$ of the exact fifth-order KdV soliton. -/
noncomputable def fifthOrderKdVSolitonVel (β τ : ℝ) : ℝ :=
  1 + 16 * gardnerBetaPrime β τ * (-gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) +
    256 * fifthOrderDispersionCoeff β τ *
      (-gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) ^ 2
theorem fifthOrderKdVSolitonVel_def (β τ : ℝ) :
    fifthOrderKdVSolitonVel β τ =
      1 + 16 * gardnerBetaPrime β τ *
          (-gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) +
        256 * fifthOrderDispersionCoeff β τ *
          (-gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) ^ 2 := by rfl
/-- Exact $\mathrm{sech}^4$ solitary-wave solution of fifth-order KdV (``). -/
noncomputable def fifthOrderKdVSoliton (α β τ : ℝ) (x t : ℝ) : ℝ :=
  fifthOrderSoliton (fifthOrderKdVSolitonAmp α β τ) (fifthOrderKdVSolitonB β τ)
    (fifthOrderKdVSolitonVel β τ) x t
theorem fifthOrderKdVSoliton_def (α β τ x t : ℝ) :
    fifthOrderKdVSoliton α β τ x t =
      fifthOrderKdVSolitonAmp α β τ *
        Real.sech (fifthOrderKdVSolitonB β τ * (x - fifthOrderKdVSolitonVel β τ * t)) ^ 4 := by
  rw [fifthOrderKdVSoliton, fifthOrderSoliton_def]
@[simp] theorem fifthOrderKdVSoliton_neg (α β τ : ℝ) :
    fifthOrderKdVSoliton (-α) β τ = invertWave (fifthOrderKdVSoliton α β τ) := by
  unfold fifthOrderKdVSoliton; rw [fifthOrderKdVSolitonAmp_neg, fifthOrderSoliton_neg_amp]

/-- `fifthOrderKdVSoliton α β τ` is a classical solution of the fifth-order KdV equation
(``, ``, `main.tex:183-192`). -/
theorem isFifthOrderKdVSolution_fifthOrderKdVSoliton {α β τ : ℝ}
    (hα : α ≠ 0) (hc5 : fifthOrderDispersionCoeff β τ ≠ 0)
    (hB : 0 ≤ -gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) :
    IsFifthOrderKdVSolution α β τ (fifthOrderKdVSoliton α β τ) := by
  set c3 := gardnerBetaPrime β τ; set c5 := fifthOrderDispersionCoeff β τ
  set B2 := -c3 / (52 * c5); set A := fifthOrderKdVSolitonAmp α β τ
  set B := fifthOrderKdVSolitonB β τ; set v := fifthOrderKdVSolitonVel β τ
  have hBsq : B ^ 2 = B2 := Real.sq_sqrt hB
  have hc3_eq : β * ((1 - 3 * τ) / 6) = c3 := by dsimp [c3]; rw [gardnerBetaPrime_def]; ring
  rw [isFifthOrderKdVSolution_iff]
  refine ⟨fun x t ↦ differentiableAt_travellingWave_time A B v 0 hasDerivAt_sech_pow4 x t,
    fun t ↦ contDiff_fifthOrderSoliton_space A B v t, fun x t ↦ ?_⟩
  change fifthOrderKdVResidual α β τ
    (travellingWave A B v 0 (fun θ ↦ Real.sech θ ^ 4)) x t = 0
  rw [fifthOrderKdVResidual_def, timeDeriv_travellingWave A B v 0 hasDerivAt_sech_pow4 x t,
    spaceDeriv_travellingWave A B v 0 hasDerivAt_sech_pow4 x t,
    spaceIteratedDeriv_three_travellingWave A B v 0 hasDerivAt_sech_pow4
      hasDerivAt_sech_pow4_deriv1 hasDerivAt_sech_pow4_deriv2 x t,
    spaceIteratedDeriv_five_travellingWave A B v 0 hasDerivAt_sech_pow4
      hasDerivAt_sech_pow4_deriv1 hasDerivAt_sech_pow4_deriv2
      hasDerivAt_sech_pow4_deriv3 hasDerivAt_sech_pow4_deriv4 x t,
    travellingWave_apply, hc3_eq, (fifthOrderDispersionCoeff_def β τ).symm]
  set θ := B * (x - v * t); set w2 := Real.sech θ ^ 2
  set w' := -4 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 5
  rw [show Real.sech θ ^ 4 = w2 ^ 2 by dsimp [w2]; ring]
  have h1 : 1 - v + 16 * c3 * B2 + 256 * c5 * B2 ^ 2 = 0 := by
    simp only [v, B2, c3, c5, fifthOrderKdVSolitonVel_def]; ring
  have h2 : -30 * c3 * B2 - 1560 * c5 * B2 ^ 2 = 0 := by dsimp [B2]; field_simp [hc5]; ring
  have h3 : (3 / 2) * α * A + 1680 * c5 * B2 ^ 2 = 0 := by
    simp only [A, B2, c3, c5, fifthOrderKdVSolitonAmp_def]; field_simp [hα, hc5]; ring
  have hAB : (A * B * w') * ((1 - v + 16 * c3 * B ^ 2 + 256 * c5 * (B ^ 2) ^ 2) +
      (-30 * c3 * B ^ 2 - 1560 * c5 * (B ^ 2) ^ 2) * w2 +
      ((3 / 2) * α * A + 1680 * c5 * (B ^ 2) ^ 2) * w2 ^ 2) = 0 := by
    rw [hBsq, h1, h2, h3]; ring
  linear_combination hAB

/-- The fifth-order KdV $\mathrm{sech}^4$ soliton in moving coordinates
`toMovingFrame (fifthOrderKdVSoliton α β τ)` solves the moving-frame fifth-order KdV equation
(`main.tex:91`, ``). -/
theorem isFifthOrderKdVMovingSolution_fifthOrderKdVSoliton {α β τ : ℝ}
    (hα : α ≠ 0) (hc5 : fifthOrderDispersionCoeff β τ ≠ 0)
    (hB : 0 ≤ -gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) :
    IsFifthOrderKdVMovingSolution α β τ (toMovingFrame (fifthOrderKdVSoliton α β τ)) :=
  (isFifthOrderKdVMovingSolution_toMovingFrame_iff
    (differentiable_travellingWave_uncurry (fifthOrderKdVSolitonAmp α β τ)
      (fifthOrderKdVSolitonB β τ) (fifthOrderKdVSolitonVel β τ) 0 hasDerivAt_sech_pow4)).2
    (isFifthOrderKdVSolution_fifthOrderKdVSoliton hα hc5 hB)

/-- The inverted fifth-order KdV soliton `fifthOrderKdVSoliton (-α) β τ` solves fifth-order KdV
with parameter $-\alpha$ (`main.tex:192`, ``). -/
theorem isFifthOrderKdVSolution_fifthOrderKdVSoliton_neg {α β τ : ℝ}
    (hα : α ≠ 0) (hc5 : fifthOrderDispersionCoeff β τ ≠ 0)
    (hB : 0 ≤ -gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) :
    IsFifthOrderKdVSolution (-α) β τ (fifthOrderKdVSoliton (-α) β τ) :=
  fifthOrderKdVSoliton_neg α β τ ▸
    isFifthOrderKdVSolution_invertWave (isFifthOrderKdVSolution_fifthOrderKdVSoliton hα hc5 hB)

/-- The inverted fifth-order KdV soliton `toMovingFrame (fifthOrderKdVSoliton (-α) β τ)` solves
the moving-frame fifth-order KdV equation with parameter $-\alpha$ (`main.tex:91, 192`). -/
theorem isFifthOrderKdVMovingSolution_fifthOrderKdVSoliton_neg {α β τ : ℝ}
    (hα : α ≠ 0) (hc5 : fifthOrderDispersionCoeff β τ ≠ 0)
    (hB : 0 ≤ -gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) :
    IsFifthOrderKdVMovingSolution (-α) β τ (toMovingFrame (fifthOrderKdVSoliton (-α) β τ)) :=
  fifthOrderKdVSoliton_neg α β τ ▸ toMovingFrame_invertWave (fifthOrderKdVSoliton α β τ) ▸
    isFifthOrderKdVMovingSolution_invertWave
      (isFifthOrderKdVMovingSolution_fifthOrderKdVSoliton hα hc5 hB)

/-- The fifth-order KdV soliton in any constant-velocity moving frame solves
`IsFifthOrderKdVVelMovingSolution c α β τ` (`main.tex:52`, ``). -/
theorem isFifthOrderKdVVelMovingSolution_fifthOrderKdVSoliton {c α β τ : ℝ}
    (hα : α ≠ 0) (hc5 : fifthOrderDispersionCoeff β τ ≠ 0)
    (hB : 0 ≤ -gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) :
    IsFifthOrderKdVVelMovingSolution c α β τ
      (toMovingFrameVel c (fifthOrderKdVSoliton α β τ)) :=
  (isFifthOrderKdVVelMovingSolution_toMovingFrameVel_iff
    (differentiable_travellingWave_uncurry (fifthOrderKdVSolitonAmp α β τ)
      (fifthOrderKdVSolitonB β τ) (fifthOrderKdVSolitonVel β τ) 0 hasDerivAt_sech_pow4)).2
    (isFifthOrderKdVSolution_fifthOrderKdVSoliton hα hc5 hB)

/-- The inverted fifth-order KdV soliton in any constant-velocity moving frame solves
`IsFifthOrderKdVVelMovingSolution c (-α) β τ` (`main.tex:52, 192`). -/
theorem isFifthOrderKdVVelMovingSolution_fifthOrderKdVSoliton_neg {c α β τ : ℝ}
    (hα : α ≠ 0) (hc5 : fifthOrderDispersionCoeff β τ ≠ 0)
    (hB : 0 ≤ -gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) :
    IsFifthOrderKdVVelMovingSolution c (-α) β τ
      (toMovingFrameVel c (fifthOrderKdVSoliton (-α) β τ)) :=
  fifthOrderKdVSoliton_neg α β τ ▸ toMovingFrameVel_invertWave c (fifthOrderKdVSoliton α β τ) ▸
    isFifthOrderKdVVelMovingSolution_invertWave
      (isFifthOrderKdVVelMovingSolution_fifthOrderKdVSoliton hα hc5 hB)

/-- Whenever $\alpha \neq 0$, $c_5 \neq 0$, and $-c_3 / (52 c_5) > 0$, `fifthOrderKdVSoliton` is
non-constant in space at every $t$. -/
theorem fifthOrderKdVSoliton_nonconstant {α β τ : ℝ}
    (hα : α ≠ 0) (hc5 : fifthOrderDispersionCoeff β τ ≠ 0)
    (hB : 0 < -gardnerBetaPrime β τ / (52 * fifthOrderDispersionCoeff β τ)) (t : ℝ) :
    fifthOrderKdVSoliton α β τ (fifthOrderKdVSolitonVel β τ * t) t ≠
      fifthOrderKdVSoliton α β τ
        (fifthOrderKdVSolitonVel β τ * t + 1 / fifthOrderKdVSolitonB β τ) t := by
  have hA : fifthOrderKdVSolitonAmp α β τ ≠ 0 := by
    rw [fifthOrderKdVSolitonAmp_def]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (by norm_num) hc5)
      (pow_ne_zero 2 hB.ne'))) hα
  rw [fifthOrderKdVSoliton_def, fifthOrderKdVSoliton_def]
  exact sech_pow_travellingWave_nonconstant hA (Real.sqrt_pos.2 hB).ne' (by decide) t

/-! ### Subsection 1.4: Gardner equation and analytic 1-parameter soliton family -/

/-- Under $(u, \alpha) \mapsto (-u, -\alpha)$, the Gardner residual (``) negates
(`main.tex:198, 212`). -/
@[simp] theorem gardnerResidual_invertWave (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gardnerResidual (-α) β τ (invertWave u) x t = -gardnerResidual α β τ u x t := by
  simp only [gardnerResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
/-- Wave inversion symmetry of the fixed-frame Gardner equation (``). -/
theorem isGardnerSolution_invertWave {α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsGardnerSolution α β τ u) : IsGardnerSolution (-α) β τ (invertWave u) :=
  isGardnerSolution_iff.2
    (invertWave_sol (gardnerResidual_invertWave α β τ u) (isGardnerSolution_iff.1 h))
theorem isGardnerSolution_invertWave_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsGardnerSolution (-α) β τ (invertWave u) ↔ IsGardnerSolution α β τ u :=
  ⟨fun h ↦ by simpa using isGardnerSolution_invertWave h, isGardnerSolution_invertWave⟩
/-- Moving-frame reduction of the Gardner residual (`main.tex:91`). -/
theorem gardnerResidual_fromMovingFrame {α β τ : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - t, t)) :
    gardnerResidual α β τ (fromMovingFrame uHat) x t =
      gardnerMovingResidual α β τ uHat (x - t) t := by
  rw [gardnerResidual_def, gardnerMovingResidual_def, timeDeriv_fromMovingFrame hu,
    spaceDeriv_fromMovingFrame, spaceIteratedDeriv_fromMovingFrame, fromMovingFrame_apply]; ring
@[simp] theorem gardnerMovingResidual_invertWave (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gardnerMovingResidual (-α) β τ (invertWave u) x t = -gardnerMovingResidual α β τ u x t := by
  simp only [gardnerMovingResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
theorem isGardnerMovingSolution_invertWave {α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsGardnerMovingSolution α β τ u) : IsGardnerMovingSolution (-α) β τ (invertWave u) :=
  isGardnerMovingSolution_iff.2
    (invertWave_sol (gardnerMovingResidual_invertWave α β τ u) (isGardnerMovingSolution_iff.1 h))
theorem isGardnerMovingSolution_invertWave_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsGardnerMovingSolution (-α) β τ (invertWave u) ↔ IsGardnerMovingSolution α β τ u :=
  ⟨fun h ↦ by simpa using isGardnerMovingSolution_invertWave h,
    isGardnerMovingSolution_invertWave⟩
/-- Equivalence between fixed- and moving-frame Gardner solutions via `fromMovingFrame`. -/
theorem isGardnerSolution_fromMovingFrame_iff {α β τ : ℝ} {uHat : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat)) :
    IsGardnerSolution α β τ (fromMovingFrame uHat) ↔ IsGardnerMovingSolution α β τ uHat :=
  (isGardnerSolution_iff.trans (fromMovingFrame_sol_iff hu fun x t ↦
    gardnerResidual_fromMovingFrame (hu (x - t, t)))).trans isGardnerMovingSolution_iff.symm
/-- Equivalence between moving- and fixed-frame Gardner solutions via `toMovingFrame`. -/
theorem isGardnerMovingSolution_toMovingFrame_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    IsGardnerMovingSolution α β τ (toMovingFrame u) ↔ IsGardnerSolution α β τ u := by
  simpa [fromMovingFrame_toMovingFrame] using (isGardnerSolution_fromMovingFrame_iff
    (α := α) (β := β) (τ := τ) (differentiable_toMovingFrame_uncurry hu)).symm

/-- Differential residual of the Gardner equation in a frame moving at constant velocity
$c \in \mathbb{R}$ (`main.tex:52, 197-199`). -/
noncomputable def gardnerVelMovingResidual (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + (1 - c) * spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t -
    (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
    ((1 - 3 * τ) / 6) * β * spaceIteratedDeriv 3 u x t
theorem gardnerVelMovingResidual_def (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gardnerVelMovingResidual c α β τ u x t =
      timeDeriv u x t + (1 - c) * spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t -
        (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
        ((1 - 3 * τ) / 6) * β * spaceIteratedDeriv 3 u x t := by rfl
@[simp] theorem gardnerVelMovingResidual_one (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gardnerVelMovingResidual 1 α β τ u x t = gardnerMovingResidual α β τ u x t := by
  rw [gardnerVelMovingResidual_def, gardnerMovingResidual_def]; ring
@[simp] theorem gardnerVelMovingResidual_zero (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gardnerVelMovingResidual 0 α β τ u x t = gardnerResidual α β τ u x t := by
  rw [gardnerVelMovingResidual_def, gardnerResidual_def]; ring

/-- Classical solution predicate for the Gardner equation in a constant-velocity moving frame
(`main.tex:52, 197-199`). -/
def IsGardnerVelMovingSolution (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, gardnerVelMovingResidual c α β τ u x t = 0
theorem isGardnerVelMovingSolution_def (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsGardnerVelMovingSolution c α β τ u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, gardnerVelMovingResidual c α β τ u x t = 0) := by rfl
@[simp] theorem isGardnerVelMovingSolution_iff {c α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsGardnerVelMovingSolution c α β τ u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, gardnerVelMovingResidual c α β τ u x t = 0 := by rfl
theorem isGardnerVelMovingSolution_one_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsGardnerVelMovingSolution 1 α β τ u ↔ IsGardnerMovingSolution α β τ u := by
  simp only [isGardnerVelMovingSolution_iff, isGardnerMovingSolution_iff,
    gardnerVelMovingResidual_one]
theorem isGardnerVelMovingSolution_zero_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsGardnerVelMovingSolution 0 α β τ u ↔ IsGardnerSolution α β τ u := by
  simp only [isGardnerVelMovingSolution_iff, isGardnerSolution_iff, gardnerVelMovingResidual_zero]
/-- Constant-velocity moving-frame reduction of the Gardner residual (`main.tex:52`). -/
theorem gardnerResidual_fromMovingFrameVel {c α β τ : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - c * t, t)) :
    gardnerResidual α β τ (fromMovingFrameVel c uHat) x t =
      gardnerVelMovingResidual c α β τ uHat (x - c * t) t := by
  rw [gardnerResidual_def, gardnerVelMovingResidual_def, timeDeriv_fromMovingFrameVel hu,
    spaceDeriv_fromMovingFrameVel, spaceIteratedDeriv_fromMovingFrameVel,
    fromMovingFrameVel_apply]; ring
@[simp] theorem gardnerVelMovingResidual_invertWave (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gardnerVelMovingResidual c (-α) β τ (invertWave u) x t =
      -gardnerVelMovingResidual c α β τ u x t := by
  simp only [gardnerVelMovingResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring
/-- Wave inversion symmetry of Gardner in any constant-velocity moving frame (`main.tex:52`). -/
theorem isGardnerVelMovingSolution_invertWave {c α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsGardnerVelMovingSolution c α β τ u) :
    IsGardnerVelMovingSolution c (-α) β τ (invertWave u) :=
  isGardnerVelMovingSolution_iff.2 (invertWave_sol (gardnerVelMovingResidual_invertWave c α β τ u)
    (isGardnerVelMovingSolution_iff.1 h))
theorem isGardnerVelMovingSolution_invertWave_iff {c α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsGardnerVelMovingSolution c (-α) β τ (invertWave u) ↔ IsGardnerVelMovingSolution c α β τ u :=
  ⟨fun h ↦ by simpa using isGardnerVelMovingSolution_invertWave h,
    isGardnerVelMovingSolution_invertWave⟩
/-- Fixed- vs. constant-velocity moving-frame Gardner equivalence via `fromMovingFrameVel`. -/
theorem isGardnerSolution_fromMovingFrameVel_iff {c α β τ : ℝ} {uHat : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat)) :
    IsGardnerSolution α β τ (fromMovingFrameVel c uHat) ↔
      IsGardnerVelMovingSolution c α β τ uHat :=
  (isGardnerSolution_iff.trans (fromMovingFrameVel_sol_iff hu fun x t ↦
    gardnerResidual_fromMovingFrameVel (hu (x - c * t, t)))).trans
    isGardnerVelMovingSolution_iff.symm
/-- Constant-velocity moving-frame vs. fixed-frame Gardner equivalence via `toMovingFrameVel`. -/
theorem isGardnerVelMovingSolution_toMovingFrameVel_iff {c α β τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    IsGardnerVelMovingSolution c α β τ (toMovingFrameVel c u) ↔ IsGardnerSolution α β τ u := by
  simpa only [fromMovingFrameVel_toMovingFrameVel] using
    (isGardnerSolution_fromMovingFrameVel_iff (c := c) (α := α) (β := β) (τ := τ)
      (differentiable_toMovingFrameVel_uncurry c hu)).symm

/-! #### Analytic 1-parameter family of Gardner solitons (``, ``) -/

/-- Gardner soliton profile $A / (1 + B \cosh[(x - v t) / \Delta])$ (``). -/
noncomputable def gardnerSolitonProfile (A B v Δ : ℝ) (x t : ℝ) : ℝ :=
  travellingWave A (1 / Δ) v 0 (fun θ ↦ (1 + B * Real.cosh θ)⁻¹) x t
theorem gardnerSolitonProfile_def (A B v Δ x t : ℝ) :
    gardnerSolitonProfile A B v Δ x t = A / (1 + B * Real.cosh ((x - v * t) / Δ)) := by
  rw [gardnerSolitonProfile, travellingWave_apply]; ring
@[simp] theorem gardnerSolitonProfile_neg_amp (A B v Δ : ℝ) :
    gardnerSolitonProfile (-A) B v Δ = invertWave (gardnerSolitonProfile A B v Δ) :=
  travellingWave_neg_amp A (1 / Δ) v (fun θ ↦ (1 + B * Real.cosh θ)⁻¹)
/-- Amplitude $A = 4\beta' / (\alpha \Delta^2)$ (``, `main.tex:206-208`). -/
noncomputable def gardnerAmp (α β τ Δ : ℝ) : ℝ := (4 * gardnerBetaPrime β τ) / (α * Δ ^ 2)
theorem gardnerAmp_def (α β τ Δ : ℝ) :
    gardnerAmp α β τ Δ = (4 * gardnerBetaPrime β τ) / (α * Δ ^ 2) := by rfl
@[simp] theorem gardnerAmp_neg (α β τ Δ : ℝ) : gardnerAmp (-α) β τ Δ = -gardnerAmp α β τ Δ := by
  rw [gardnerAmp_def, gardnerAmp_def]; ring
/-- Shape parameter $B = \pm\sqrt{1 - \beta' / \Delta^2}$ (``, `main.tex:208`). -/
noncomputable def gardnerB (sign β τ Δ : ℝ) : ℝ :=
  sign * Real.sqrt (1 - gardnerBetaPrime β τ / Δ ^ 2)
theorem gardnerB_def (sign β τ Δ : ℝ) :
    gardnerB sign β τ Δ = sign * Real.sqrt (1 - gardnerBetaPrime β τ / Δ ^ 2) := by rfl
/-- Phase velocity $v = 1 + \beta' / \Delta^2$ (``, `main.tex:208`). -/
noncomputable def gardnerVel (β τ Δ : ℝ) : ℝ := 1 + gardnerBetaPrime β τ / Δ ^ 2
theorem gardnerVel_def (β τ Δ : ℝ) : gardnerVel β τ Δ = 1 + gardnerBetaPrime β τ / Δ ^ 2 := by rfl
/-- Analytic 1-parameter family of Gardner solitons (``, ``). -/
noncomputable def gardnerSoliton (sign α β τ Δ : ℝ) (x t : ℝ) : ℝ :=
  gardnerSolitonProfile (gardnerAmp α β τ Δ) (gardnerB sign β τ Δ) (gardnerVel β τ Δ) Δ x t
theorem gardnerSoliton_def (sign α β τ Δ x t : ℝ) :
    gardnerSoliton sign α β τ Δ x t =
      gardnerAmp α β τ Δ /
        (1 + gardnerB sign β τ Δ * Real.cosh ((x - gardnerVel β τ Δ * t) / Δ)) := by
  rw [gardnerSoliton, gardnerSolitonProfile_def]
@[simp] theorem gardnerSoliton_neg (sign α β τ Δ : ℝ) :
    gardnerSoliton sign (-α) β τ Δ = invertWave (gardnerSoliton sign α β τ Δ) := by
  unfold gardnerSoliton; rw [gardnerAmp_neg, gardnerSolitonProfile_neg_amp]

/-- When $B \ge 0$, $1 + B\cosh\theta > 0$ for all $\theta \in \mathbb{R}$. -/
theorem one_add_mul_cosh_pos {B : ℝ} (hB : 0 ≤ B) (θ : ℝ) : 0 < 1 + B * Real.cosh θ := by
  have hpos : 0 < Real.cosh θ := Real.cosh_pos θ; positivity
/-- First derivative of $w(\theta) = (1 + B\cosh\theta)^{-1}$. -/
theorem hasDerivAt_inv_one_add_mul_cosh {B : ℝ} (hB : ∀ θ : ℝ, 1 + B * Real.cosh θ ≠ 0) (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 + B * Real.cosh y)⁻¹)
      (-B * Real.sinh θ * ((1 + B * Real.cosh θ)⁻¹) ^ 2) θ := by
  refine ((((Real.hasDerivAt_cosh θ).const_mul B).const_add 1).inv (hB θ)).congr_deriv ?_
  rw [div_eq_mul_inv, inv_pow]; ring
/-- Second derivative of $w(\theta) = (1 + B\cosh\theta)^{-1}$. -/
theorem hasDerivAt_inv_one_add_mul_cosh_deriv1 {B : ℝ}
    (hB : ∀ θ : ℝ, 1 + B * Real.cosh θ ≠ 0) (θ : ℝ) :
    let w : ℝ → ℝ := fun y ↦ (1 + B * Real.cosh y)⁻¹
    HasDerivAt (fun y : ℝ ↦ -B * Real.sinh y * w y ^ 2)
      (w θ - 3 * w θ ^ 2 + 2 * (1 - B ^ 2) * w θ ^ 3) θ := by
  intro w
  refine ((((Real.hasDerivAt_sinh θ).const_mul (-B)).mul
    ((hasDerivAt_inv_one_add_mul_cosh hB θ).pow 2))).congr_deriv ?_
  have hcs : Real.sinh θ ^ 2 = Real.cosh θ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hne : 1 + B * Real.cosh θ ≠ 0 := hB θ
  dsimp [w]; field_simp [hne]; rw [hcs]; ring
/-- Third derivative of $w(\theta) = (1 + B\cosh\theta)^{-1}$. -/
theorem hasDerivAt_inv_one_add_mul_cosh_deriv2 {B : ℝ}
    (hB : ∀ θ : ℝ, 1 + B * Real.cosh θ ≠ 0) (θ : ℝ) :
    let w : ℝ → ℝ := fun y ↦ (1 + B * Real.cosh y)⁻¹
    HasDerivAt (fun y : ℝ ↦ w y - 3 * w y ^ 2 + 2 * (1 - B ^ 2) * w y ^ 3)
      ((1 - 6 * w θ + 6 * (1 - B ^ 2) * w θ ^ 2) * (-B * Real.sinh θ * w θ ^ 2)) θ := by
  intro w; have hw1 := hasDerivAt_inv_one_add_mul_cosh hB θ
  exact ((hw1.sub ((hw1.pow 2).const_mul 3)).add
    ((hw1.pow 3).const_mul (2 * (1 - B ^ 2)))).congr_deriv (by ring)
theorem contDiff_inv_one_add_mul_cosh {B : ℝ} (hB : ∀ θ : ℝ, 1 + B * Real.cosh θ ≠ 0) :
    ContDiff ℝ 3 (fun θ : ℝ ↦ (1 + B * Real.cosh θ)⁻¹) := by
  refine contDiff_three_of_hasDerivAt (hasDerivAt_inv_one_add_mul_cosh hB)
    (hasDerivAt_inv_one_add_mul_cosh_deriv1 hB) (hasDerivAt_inv_one_add_mul_cosh_deriv2 hB) ?_
  have hw := (continuous_const.add (continuous_const.mul Real.continuous_cosh)).inv₀ hB
  exact ((continuous_const.sub (continuous_const.mul hw)).add
    (continuous_const.mul (hw.pow 2))).mul
    ((continuous_const.mul Real.continuous_sinh).mul (hw.pow 2))

private lemma gardnerB_neg_branch_den_ne_zero {β τ Δ : ℝ}
    (hΔ : Δ ≠ 0) (hβ' : gardnerBetaPrime β τ < 0) (θ : ℝ) :
    1 + gardnerB (-1) β τ Δ * Real.cosh θ ≠ 0 := by
  have hdiv_neg : gardnerBetaPrime β τ / Δ ^ 2 < 0 :=
    div_neg_of_neg_of_pos hβ' (sq_pos_of_ne_zero hΔ)
  have hsqrt_gt : 1 < Real.sqrt (1 - gardnerBetaPrime β τ / Δ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hB_lt : gardnerB (-1) β τ Δ < -1 := by rw [gardnerB_def]; linarith
  have hmul : gardnerB (-1) β τ Δ * Real.cosh θ < (-1) * Real.cosh θ :=
    mul_lt_mul_of_pos_right hB_lt (Real.cosh_pos θ)
  have hch := Real.one_le_cosh θ; linarith

/-- For either sign branch $B = \pm\sqrt{1 - \beta' / \Delta^2}$, whenever $\alpha \neq 0$,
$\Delta \neq 0$, $\beta' / \Delta^2 \le 1$, and $1 + B\cosh\theta \neq 0$, `gardnerSoliton` solves
the fixed-frame Gardner equation (``). -/
theorem isGardnerSolution_gardnerSoliton_of_den_ne_zero {sign α β τ Δ : ℝ}
    (hsign : sign ^ 2 = 1) (hα : α ≠ 0) (hΔ : Δ ≠ 0)
    (hβ'le : gardnerBetaPrime β τ / Δ ^ 2 ≤ 1)
    (hBne : ∀ θ : ℝ, 1 + gardnerB sign β τ Δ * Real.cosh θ ≠ 0) :
    IsGardnerSolution α β τ (gardnerSoliton sign α β τ Δ) := by
  set A := gardnerAmp α β τ Δ; set B := gardnerB sign β τ Δ; set v := gardnerVel β τ Δ
  have hBsq : B ^ 2 = 1 - gardnerBetaPrime β τ / Δ ^ 2 := by
    dsimp [B]; rw [gardnerB_def, mul_pow, hsign, one_mul, Real.sq_sqrt (by linarith)]
  rw [isGardnerSolution_iff]
  refine ⟨fun x t ↦ differentiableAt_travellingWave_time A (1 / Δ) v 0
      (hasDerivAt_inv_one_add_mul_cosh hBne) x t,
    fun t ↦ contDiff_travellingWave_space A (1 / Δ) v 0 (contDiff_inv_one_add_mul_cosh hBne) t,
    fun x t ↦ ?_⟩
  change gardnerResidual α β τ
    (travellingWave A (1 / Δ) v 0 (fun θ ↦ (1 + B * Real.cosh θ)⁻¹)) x t = 0
  rw [gardnerResidual_def,
    timeDeriv_travellingWave A (1 / Δ) v 0 (hasDerivAt_inv_one_add_mul_cosh hBne) x t,
    spaceDeriv_travellingWave A (1 / Δ) v 0 (hasDerivAt_inv_one_add_mul_cosh hBne) x t,
    spaceIteratedDeriv_three_travellingWave A (1 / Δ) v 0 (hasDerivAt_inv_one_add_mul_cosh hBne)
      (hasDerivAt_inv_one_add_mul_cosh_deriv1 hBne)
      (hasDerivAt_inv_one_add_mul_cosh_deriv2 hBne) x t,
    travellingWave_apply, (gardnerBetaPrime_def β τ).symm]
  set θ := (1 / Δ) * (x - v * t); set w := (1 + B * Real.cosh θ)⁻¹
  set w' := -B * Real.sinh θ * w ^ 2
  have hc1 : 1 - v + gardnerBetaPrime β τ / Δ ^ 2 = 0 := by dsimp [v]; rw [gardnerVel_def]; ring
  have hc2 : (3 / 2) * α * A - 6 * gardnerBetaPrime β τ / Δ ^ 2 = 0 := by
    dsimp [A]; rw [gardnerAmp_def]; field_simp [hα, hΔ]; ring
  have hc3 : -(3 / 8) * α ^ 2 * A ^ 2 + 6 * gardnerBetaPrime β τ * (1 - B ^ 2) / Δ ^ 2 = 0 := by
    rw [hBsq]; dsimp [A]; rw [gardnerAmp_def]; field_simp [hα, hΔ]; ring
  have hAB : (A * (1 / Δ) * w') * ((1 - v + gardnerBetaPrime β τ / Δ ^ 2) +
      ((3 / 2) * α * A - 6 * gardnerBetaPrime β τ / Δ ^ 2) * w +
      (-(3 / 8) * α ^ 2 * A ^ 2 +
        6 * gardnerBetaPrime β τ * (1 - B ^ 2) / Δ ^ 2) * w ^ 2) = 0 := by
    rw [hc1, hc2, hc3]; ring
  linear_combination hAB

/-- Positive-branch ($B \ge 0$) Gardner soliton solution (``, ``). -/
theorem isGardnerSolution_gardnerSoliton {α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ'le : gardnerBetaPrime β τ / Δ ^ 2 ≤ 1) :
    IsGardnerSolution α β τ (gardnerSoliton 1 α β τ Δ) := by
  have hBnonneg : 0 ≤ gardnerB 1 β τ Δ := by rw [gardnerB_def]; positivity
  exact isGardnerSolution_gardnerSoliton_of_den_ne_zero (by norm_num) hα hΔ hβ'le
    fun θ ↦ (one_add_mul_cosh_pos hBnonneg θ).ne'

/-- Positive-branch ($B \ge 0$) Gardner soliton in moving coordinates
`toMovingFrame (gardnerSoliton 1 α β τ Δ)` solves the moving-frame Gardner equation
(`main.tex:91`, ``, ``). -/
theorem isGardnerMovingSolution_gardnerSoliton {α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ'le : gardnerBetaPrime β τ / Δ ^ 2 ≤ 1) :
    IsGardnerMovingSolution α β τ (toMovingFrame (gardnerSoliton 1 α β τ Δ)) := by
  have hBnonneg : 0 ≤ gardnerB 1 β τ Δ := by rw [gardnerB_def]; positivity
  exact (isGardnerMovingSolution_toMovingFrame_iff
    (differentiable_travellingWave_uncurry (gardnerAmp α β τ Δ) (1 / Δ) (gardnerVel β τ Δ) 0
      (hasDerivAt_inv_one_add_mul_cosh fun θ ↦ (one_add_mul_cosh_pos hBnonneg θ).ne'))).2
    (isGardnerSolution_gardnerSoliton hα hΔ hβ'le)

/-- Inverted positive-branch ($B \ge 0$) Gardner soliton `gardnerSoliton 1 (-α) β τ Δ` solves
Gardner with parameter $-\alpha$ (`main.tex:210-212`). -/
theorem isGardnerSolution_gardnerSoliton_neg {α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ'le : gardnerBetaPrime β τ / Δ ^ 2 ≤ 1) :
    IsGardnerSolution (-α) β τ (gardnerSoliton 1 (-α) β τ Δ) :=
  gardnerSoliton_neg 1 α β τ Δ ▸
    isGardnerSolution_invertWave (isGardnerSolution_gardnerSoliton hα hΔ hβ'le)

/-- Inverted positive-branch Gardner soliton in moving coordinates solves the moving-frame Gardner
equation with parameter $-\alpha$ (`main.tex:91, 210-212`). -/
theorem isGardnerMovingSolution_gardnerSoliton_neg {α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ'le : gardnerBetaPrime β τ / Δ ^ 2 ≤ 1) :
    IsGardnerMovingSolution (-α) β τ (toMovingFrame (gardnerSoliton 1 (-α) β τ Δ)) :=
  gardnerSoliton_neg 1 α β τ Δ ▸ toMovingFrame_invertWave (gardnerSoliton 1 α β τ Δ) ▸
    isGardnerMovingSolution_invertWave (isGardnerMovingSolution_gardnerSoliton hα hΔ hβ'le)

/-- Positive-branch Gardner soliton in any constant-velocity moving frame solves
`IsGardnerVelMovingSolution c α β τ` (`main.tex:52`, ``, ``). -/
theorem isGardnerVelMovingSolution_gardnerSoliton {c α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ'le : gardnerBetaPrime β τ / Δ ^ 2 ≤ 1) :
    IsGardnerVelMovingSolution c α β τ (toMovingFrameVel c (gardnerSoliton 1 α β τ Δ)) := by
  have hBnonneg : 0 ≤ gardnerB 1 β τ Δ := by rw [gardnerB_def]; positivity
  exact (isGardnerVelMovingSolution_toMovingFrameVel_iff
    (differentiable_travellingWave_uncurry (gardnerAmp α β τ Δ) (1 / Δ) (gardnerVel β τ Δ) 0
      (hasDerivAt_inv_one_add_mul_cosh fun θ ↦ (one_add_mul_cosh_pos hBnonneg θ).ne'))).2
    (isGardnerSolution_gardnerSoliton hα hΔ hβ'le)

/-- Inverted positive-branch Gardner soliton in any constant-velocity moving frame solves
`IsGardnerVelMovingSolution c (-α) β τ` (`main.tex:52, 210-212`). -/
theorem isGardnerVelMovingSolution_gardnerSoliton_neg {c α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ'le : gardnerBetaPrime β τ / Δ ^ 2 ≤ 1) :
    IsGardnerVelMovingSolution c (-α) β τ (toMovingFrameVel c (gardnerSoliton 1 (-α) β τ Δ)) :=
  gardnerSoliton_neg 1 α β τ Δ ▸ toMovingFrameVel_invertWave c (gardnerSoliton 1 α β τ Δ) ▸
    isGardnerVelMovingSolution_invertWave (isGardnerVelMovingSolution_gardnerSoliton hα hΔ hβ'le)

/-- Negative-branch ($B < -1$) Gardner soliton solution (``, ``):
when $\beta' < 0$, $1 + B\cosh\theta < 0$ everywhere. -/
theorem isGardnerSolution_gardnerSoliton_neg_branch {α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ' : gardnerBetaPrime β τ < 0) :
    IsGardnerSolution α β τ (gardnerSoliton (-1) α β τ Δ) :=
  isGardnerSolution_gardnerSoliton_of_den_ne_zero (by norm_num) hα hΔ
    ((div_neg_of_neg_of_pos hβ' (sq_pos_of_ne_zero hΔ)).le.trans zero_le_one)
    (gardnerB_neg_branch_den_ne_zero hΔ hβ')

/-- Negative-branch ($B < -1$) Gardner soliton in moving coordinates
`toMovingFrame (gardnerSoliton (-1) α β τ Δ)` solves the moving-frame Gardner equation when
$\beta' < 0$ (`main.tex:91`, ``, ``). -/
theorem isGardnerMovingSolution_gardnerSoliton_neg_branch {α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ' : gardnerBetaPrime β τ < 0) :
    IsGardnerMovingSolution α β τ (toMovingFrame (gardnerSoliton (-1) α β τ Δ)) :=
  (isGardnerMovingSolution_toMovingFrame_iff
    (differentiable_travellingWave_uncurry (gardnerAmp α β τ Δ) (1 / Δ) (gardnerVel β τ Δ) 0
      (hasDerivAt_inv_one_add_mul_cosh (gardnerB_neg_branch_den_ne_zero hΔ hβ')))).2
    (isGardnerSolution_gardnerSoliton_neg_branch hα hΔ hβ')

/-- Inverted negative-branch ($B < -1$) Gardner soliton `gardnerSoliton (-1) (-α) β τ Δ` solves
Gardner with parameter $-\alpha$ when $\beta' < 0$ (`main.tex:210-212`). -/
theorem isGardnerSolution_gardnerSoliton_neg_branch_neg {α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ' : gardnerBetaPrime β τ < 0) :
    IsGardnerSolution (-α) β τ (gardnerSoliton (-1) (-α) β τ Δ) :=
  gardnerSoliton_neg (-1) α β τ Δ ▸
    isGardnerSolution_invertWave (isGardnerSolution_gardnerSoliton_neg_branch hα hΔ hβ')

/-- Inverted negative-branch Gardner soliton in moving coordinates solves the moving-frame Gardner
equation with parameter $-\alpha$ when $\beta' < 0$ (`main.tex:91, 210-212`). -/
theorem isGardnerMovingSolution_gardnerSoliton_neg_branch_neg {α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ' : gardnerBetaPrime β τ < 0) :
    IsGardnerMovingSolution (-α) β τ (toMovingFrame (gardnerSoliton (-1) (-α) β τ Δ)) :=
  gardnerSoliton_neg (-1) α β τ Δ ▸ toMovingFrame_invertWave (gardnerSoliton (-1) α β τ Δ) ▸
    isGardnerMovingSolution_invertWave
      (isGardnerMovingSolution_gardnerSoliton_neg_branch hα hΔ hβ')

/-- Negative-branch Gardner soliton in any constant-velocity moving frame solves
`IsGardnerVelMovingSolution c α β τ` when $\beta' < 0$ (`main.tex:52`, ``). -/
theorem isGardnerVelMovingSolution_gardnerSoliton_neg_branch {c α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ' : gardnerBetaPrime β τ < 0) :
    IsGardnerVelMovingSolution c α β τ (toMovingFrameVel c (gardnerSoliton (-1) α β τ Δ)) :=
  (isGardnerVelMovingSolution_toMovingFrameVel_iff
    (differentiable_travellingWave_uncurry (gardnerAmp α β τ Δ) (1 / Δ) (gardnerVel β τ Δ) 0
      (hasDerivAt_inv_one_add_mul_cosh (gardnerB_neg_branch_den_ne_zero hΔ hβ')))).2
    (isGardnerSolution_gardnerSoliton_neg_branch hα hΔ hβ')

/-- Inverted negative-branch Gardner soliton in any constant-velocity moving frame solves
`IsGardnerVelMovingSolution c (-α) β τ` when $\beta' < 0$ (`main.tex:52, 210-212`). -/
theorem isGardnerVelMovingSolution_gardnerSoliton_neg_branch_neg {c α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ' : gardnerBetaPrime β τ < 0) :
    IsGardnerVelMovingSolution c (-α) β τ
      (toMovingFrameVel c (gardnerSoliton (-1) (-α) β τ Δ)) :=
  gardnerSoliton_neg (-1) α β τ Δ ▸ toMovingFrameVel_invertWave c (gardnerSoliton (-1) α β τ Δ) ▸
    isGardnerVelMovingSolution_invertWave
      (isGardnerVelMovingSolution_gardnerSoliton_neg_branch hα hΔ hβ')

/-- Whenever $\alpha \neq 0$, $\Delta \neq 0$, $\beta' \neq 0$, $B \neq 0$, and the denominator is
nonvanishing, `gardnerSoliton sign α β τ Δ` is non-constant in space at every $t$. -/
theorem gardnerSoliton_nonconstant {sign α β τ Δ : ℝ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hβ' : gardnerBetaPrime β τ ≠ 0)
    (hB : gardnerB sign β τ Δ ≠ 0)
    (hBne : ∀ θ : ℝ, 1 + gardnerB sign β τ Δ * Real.cosh θ ≠ 0) (t : ℝ) :
    gardnerSoliton sign α β τ Δ (gardnerVel β τ Δ * t) t ≠
      gardnerSoliton sign α β τ Δ (gardnerVel β τ Δ * t + Δ) t := by
  have hA : gardnerAmp α β τ Δ ≠ 0 := by
    rw [gardnerAmp_def]
    exact div_ne_zero (mul_ne_zero (by norm_num) hβ') (mul_ne_zero hα (pow_ne_zero 2 hΔ))
  rw [gardnerSoliton_def, gardnerSoliton_def,
    show (gardnerVel β τ Δ * t - gardnerVel β τ Δ * t) / Δ = 0 by ring,
    show (gardnerVel β τ Δ * t + Δ - gardnerVel β τ Δ * t) / Δ = 1 by field_simp [hΔ]; ring,
    Real.cosh_zero, mul_one]
  intro hEq
  have hd0 : 1 + gardnerB sign β τ Δ ≠ 0 := by simpa [Real.cosh_zero] using hBne 0
  have hmul : gardnerAmp α β τ Δ * (1 + gardnerB sign β τ Δ * Real.cosh 1) =
      gardnerAmp α β τ Δ * (1 + gardnerB sign β τ Δ) := by
    have h := (div_eq_div_iff hd0 (hBne 1)).1 hEq; linarith
  have hden_eq := mul_left_cancel₀ hA hmul
  exact mul_ne_zero hB (sub_ne_zero.2 one_lt_cosh_one.ne') (by linarith)

/-! ### Conclusion 1: Flat-bottom inversion across all four equations (`main.tex:215`) -/

/-- **Conclusion 1** (`main.tex:215`): For all four flat-bottom nonlinear shallow-water equations
(KdV, KdV2, fifth-order KdV, and Gardner), $u(x, t)$ solves the equation with parameter $\alpha$
if and only if $u'(x, t) = -u(x, t)$ solves it with parameter $\alpha' = -\alpha$. -/
theorem conclusion_one_flat_bottom (α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    (IsKdVSolution (-α) β (invertWave u) ↔ IsKdVSolution α β u) ∧
      (IsKdV2Solution (-α) β (invertWave u) ↔ IsKdV2Solution α β u) ∧
      (IsFifthOrderKdVSolution (-α) β τ (invertWave u) ↔ IsFifthOrderKdVSolution α β τ u) ∧
      (IsGardnerSolution (-α) β τ (invertWave u) ↔ IsGardnerSolution α β τ u) :=
  ⟨isKdVSolution_invertWave_iff, isKdV2Solution_invertWave_iff,
    isFifthOrderKdVSolution_invertWave_iff, isGardnerSolution_invertWave_iff⟩

/-- **Conclusion 1 (moving-frame counterpart)** (`main.tex:52, 89-92, 176, 215`): For all four
flat-bottom equations in moving coordinates $(\hat{x}, \hat{t}) = (x - t, t)$, $\hat{u}$ solves
the moving-frame equation with parameter $\alpha$ if and only if $\hat{u}' = -\hat{u}$ solves it
with parameter $\alpha' = -\alpha$. -/
theorem conclusion_one_moving_frame (α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    (IsKdVMovingSolution (-α) β (invertWave u) ↔ IsKdVMovingSolution α β u) ∧
      (IsKdV2MovingSolution (-α) β (invertWave u) ↔ IsKdV2MovingSolution α β u) ∧
      (IsFifthOrderKdVMovingSolution (-α) β τ (invertWave u) ↔
        IsFifthOrderKdVMovingSolution α β τ u) ∧
      (IsGardnerMovingSolution (-α) β τ (invertWave u) ↔ IsGardnerMovingSolution α β τ u) :=
  ⟨isKdVMovingSolution_invertWave_iff, isKdV2MovingSolution_invertWave_iff,
    isFifthOrderKdVMovingSolution_invertWave_iff, isGardnerMovingSolution_invertWave_iff⟩

/-- **Conclusion 1 (general constant-velocity moving frame)** (`main.tex:52, 215`): For any
constant frame speed $c \in \mathbb{R}$, across all four flat-bottom equations (KdV, KdV2,
fifth-order KdV, and Gardner) in coordinates $(\hat{x}, \hat{t}) = (x - c t, t)$, $\hat{u}$ solves
the moving-frame equation with parameter $\alpha$ if and only if $\hat{u}' = -\hat{u}$ solves it
with parameter $\alpha' = -\alpha$. -/
theorem conclusion_one_vel_moving_frame (c α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    (IsKdVVelMovingSolution c (-α) β (invertWave u) ↔ IsKdVVelMovingSolution c α β u) ∧
      (IsKdV2VelMovingSolution c (-α) β (invertWave u) ↔ IsKdV2VelMovingSolution c α β u) ∧
      (IsFifthOrderKdVVelMovingSolution c (-α) β τ (invertWave u) ↔
        IsFifthOrderKdVVelMovingSolution c α β τ u) ∧
      (IsGardnerVelMovingSolution c (-α) β τ (invertWave u) ↔
        IsGardnerVelMovingSolution c α β τ u) :=
  ⟨isKdVVelMovingSolution_invertWave_iff, isKdV2VelMovingSolution_invertWave_iff,
    isFifthOrderKdVVelMovingSolution_invertWave_iff, isGardnerVelMovingSolution_invertWave_iff⟩

end Papers.arxiv_2107_14237
