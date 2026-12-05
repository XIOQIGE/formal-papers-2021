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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2107_14237.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Korteweg-de Vries Equation: Travelling Waves, Moving Frame, Inversion Symmetry, and Single Soliton

Core Section 1.1 (`main.tex:55-148`) machinery of Anna Karczewska and Piotr Rozmej, *"Inverted
solutions of KdV-type and Gardner equations"* (`arXiv:2107.14237v1`), under standard Lean axioms:

1. Travelling-wave ansatz ``, chain-rule derivatives up to order 5, and velocity shift
   $\hat{v} = v - 1$ (``).
2. Moving-frame regularity transfer and fixed-frame $\leftrightarrow$ moving-frame KdV solution
   equivalences (`main.tex:52, 89-92`), both at unit speed $c = 1$ and for arbitrary constant
   velocity $c \in \mathbb{R}$ (`toMovingFrameVel`, `IsKdVVelMovingSolution`).
3. Fixed- and moving-frame KdV inversion symmetry (``, ``).
4. Single-soliton solution (``) on canonical `Real.sech`, derivatives of
   $\mathrm{sech}^2$ up to order 5, and inversion under $(A, \alpha) \mapsto (-A, -\alpha)$.
5. Genuine-soliton source typographical counterexamples for ``/``
   (`main.tex:93-101`) and `main.tex:145`.
-/

public section

namespace Papers.arxiv_2107_14237

/-! ### Travelling-wave ansatz (``, `main.tex:68-70`) -/

/-- Travelling wave profile $u(x, t) = A f(B(x - v t)) + D$ (``, `main.tex:69`). -/
def travellingWave (A B v D : ℝ) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  A * f (B * (x - v * t)) + D

theorem travellingWave_def (A B v D : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    travellingWave A B v D f x t = A * f (B * (x - v * t)) + D := by rfl

@[simp]
theorem travellingWave_apply (A B v D : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    travellingWave A B v D f x t = A * f (B * (x - v * t)) + D := by rfl

/-- Negating $A \mapsto -A$ and $D \mapsto -D$ inverts the travelling wave (`main.tex:97-103`). -/
theorem travellingWave_neg_amp_offset (A B v D : ℝ) (f : ℝ → ℝ) :
    travellingWave (-A) B v (-D) f = invertWave (travellingWave A B v D f) := by
  ext x t; simp; ring

/-- For $D = 0$, negating $A \mapsto -A$ inverts the travelling wave (`main.tex:97-98`). -/
theorem travellingWave_neg_amp (A B v : ℝ) (f : ℝ → ℝ) :
    travellingWave (-A) B v 0 f = invertWave (travellingWave A B v 0 f) := by
  simpa using travellingWave_neg_amp_offset A B v 0 f

/-- Moving-frame transformation shifts travelling-wave velocity to $\hat{v} = v - 1$
(`main.tex:91`). -/
theorem travellingWave_toMovingFrame (A B v D : ℝ) (f : ℝ → ℝ) :
    toMovingFrame (travellingWave A B v D f) = travellingWave A B (v - 1) D f := by
  ext xHat tHat; simp only [toMovingFrame_apply, travellingWave_apply]
  rw [show xHat + tHat - v * tHat = xHat - (v - 1) * tHat by ring]

/-- Inverse moving-frame transformation restores travelling-wave velocity $v$ (`main.tex:91`). -/
theorem travellingWave_fromMovingFrame (A B v D : ℝ) (f : ℝ → ℝ) :
    fromMovingFrame (travellingWave A B (v - 1) D f) = travellingWave A B v D f := by
  rw [← travellingWave_toMovingFrame, fromMovingFrame_toMovingFrame]

/-! ### General chain-rule calculus for travelling waves -/

/-- If $g$ has three successive derivatives with $g_3$ continuous, then $g$ is $C^3$. -/
theorem contDiff_three_of_hasDerivAt {g g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ)
    (hg₂ : ∀ θ : ℝ, HasDerivAt g₁ (g₂ θ) θ)
    (hg₃ : ∀ θ : ℝ, HasDerivAt g₂ (g₃ θ) θ)
    (hcont₃ : Continuous g₃) :
    ContDiff ℝ 3 g := by
  have hd₃ : deriv g₂ = g₃ := funext fun θ ↦ (hg₃ θ).deriv
  have hd₂ : deriv g₁ = g₂ := funext fun θ ↦ (hg₂ θ).deriv
  have hd₁ : deriv g = g₁ := funext fun θ ↦ (hg₁ θ).deriv
  have hc₁ : ContDiff ℝ (0 + 1) g₂ := contDiff_succ_iff_deriv.2
    ⟨fun θ ↦ (hg₃ θ).differentiableAt, by simp, hd₃.symm ▸ contDiff_zero.2 hcont₃⟩
  have hc₂ : ContDiff ℝ (1 + 1) g₁ :=
    contDiff_succ_iff_deriv.2 ⟨fun θ ↦ (hg₂ θ).differentiableAt, by simp, hd₂.symm ▸ hc₁⟩
  exact contDiff_succ_iff_deriv.2 ⟨fun θ ↦ (hg₁ θ).differentiableAt, by simp, hd₁.symm ▸ hc₂⟩

/-- If $g$ has five successive derivatives with $g_5$ continuous, then $g$ is $C^5$. -/
theorem contDiff_five_of_hasDerivAt {g g₁ g₂ g₃ g₄ g₅ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ)
    (hg₂ : ∀ θ : ℝ, HasDerivAt g₁ (g₂ θ) θ)
    (hg₃ : ∀ θ : ℝ, HasDerivAt g₂ (g₃ θ) θ)
    (hg₄ : ∀ θ : ℝ, HasDerivAt g₃ (g₄ θ) θ)
    (hg₅ : ∀ θ : ℝ, HasDerivAt g₄ (g₅ θ) θ)
    (hcont₅ : Continuous g₅) :
    ContDiff ℝ 5 g := by
  have hc₃ : ContDiff ℝ 3 g₂ := contDiff_three_of_hasDerivAt hg₃ hg₄ hg₅ hcont₅
  have hd₂ : deriv g₁ = g₂ := funext fun θ ↦ (hg₂ θ).deriv
  have hd₁ : deriv g = g₁ := funext fun θ ↦ (hg₁ θ).deriv
  have hc₄ : ContDiff ℝ (3 + 1) g₁ :=
    contDiff_succ_iff_deriv.2 ⟨fun θ ↦ (hg₂ θ).differentiableAt, by simp, hd₂.symm ▸ hc₃⟩
  exact contDiff_succ_iff_deriv.2 ⟨fun θ ↦ (hg₁ θ).differentiableAt, by simp, hd₁.symm ▸ hc₄⟩

/-- Every spatial slice of `travellingWave A B v D g` is $C^n$ whenever $g$ is $C^n$. -/
theorem contDiff_travellingWave_space {n : WithTop ℕ∞} (A B v D : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) (t : ℝ) :
    ContDiff ℝ n (fun y ↦ travellingWave A B v D g y t) := by
  change ContDiff ℝ n (fun y ↦ A * g (B * (y - v * t)) + D)
  exact (contDiff_const.mul (hg.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
    contDiff_const

/-- Joint $(x, t)$-differentiability of a travelling wave $u(x, t) = A g(B(x - v t)) + D$
whenever $g$ is differentiable everywhere. -/
theorem differentiable_travellingWave_uncurry (A B v D : ℝ) {g g₁ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ) :
    Differentiable ℝ (Function.uncurry (travellingWave A B v D g)) := by
  have hg : Differentiable ℝ g := fun θ ↦ (hg₁ θ).differentiableAt
  have hlin : Differentiable ℝ (fun p : ℝ × ℝ ↦ B * (p.1 - v * p.2)) :=
    (differentiable_fst.sub (differentiable_snd.const_mul v)).const_mul B
  change Differentiable ℝ (fun p : ℝ × ℝ ↦ A * g (B * (p.1 - v * p.2)) + D)
  exact ((hg.comp hlin).const_mul A).add_const D

/-- Time derivative of a travelling wave $u(x, t) = A g(B(x - v t)) + D$. -/
theorem hasDerivAt_travellingWave_time (A B v D : ℝ) {g g₁ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ) (x t : ℝ) :
    HasDerivAt (fun s ↦ travellingWave A B v D g x s)
      (-A * B * v * g₁ (B * (x - v * t))) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ B * (x - v * s)) (-B * v) t :=
    (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).const_mul B).congr_deriv (by ring)
  exact ((((hg₁ (B * (x - v * t))).comp t hinner).const_mul A).add_const D).congr_deriv (by ring)

theorem differentiableAt_travellingWave_time (A B v D : ℝ) {g g₁ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ travellingWave A B v D g x s) t :=
  (hasDerivAt_travellingWave_time A B v D hg₁ x t).differentiableAt

theorem timeDeriv_travellingWave (A B v D : ℝ) {g g₁ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ) (x t : ℝ) :
    timeDeriv (travellingWave A B v D g) x t = -A * B * v * g₁ (B * (x - v * t)) := by
  rw [timeDeriv_def]; exact (hasDerivAt_travellingWave_time A B v D hg₁ x t).deriv

private lemma hasDerivAt_scaled_shift (c B v t : ℝ) {h h' : ℝ → ℝ}
    (hh : ∀ θ : ℝ, HasDerivAt h (h' θ) θ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * h (B * (y - v * t))) ((c * B) * h' (B * (x - v * t))) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ B * (y - v * t)) B x :=
    (((hasDerivAt_id x).sub_const (v * t)).const_mul B).congr_deriv (by ring)
  exact (((hh (B * (x - v * t))).comp x hinner).const_mul c).congr_deriv (by ring)

private lemma deriv_scaled_shift (c B v t : ℝ) {h h' : ℝ → ℝ}
    (hh : ∀ θ : ℝ, HasDerivAt h (h' θ) θ) :
    deriv (fun y : ℝ ↦ c * h (B * (y - v * t))) = fun y : ℝ ↦ (c * B) * h' (B * (y - v * t)) :=
  funext fun y ↦ (hasDerivAt_scaled_shift c B v t hh y).deriv

/-- First spatial derivative of a travelling wave $u(x, t) = A g(B(x - v t)) + D$. -/
theorem spaceDeriv_travellingWave (A B v D : ℝ) {g g₁ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ) (x t : ℝ) :
    spaceDeriv (travellingWave A B v D g) x t = A * B * g₁ (B * (x - v * t)) := by
  rw [spaceDeriv_def]; exact ((hasDerivAt_scaled_shift A B v t hg₁ x).add_const D).deriv

private lemma deriv_travellingWave_space (A B v D : ℝ) {g g₁ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ) (t : ℝ) :
    deriv (fun y : ℝ ↦ travellingWave A B v D g y t) =
      fun y : ℝ ↦ (A * B) * g₁ (B * (y - v * t)) :=
  funext fun y ↦ by rw [← spaceDeriv_def]; exact spaceDeriv_travellingWave A B v D hg₁ y t

/-- Second spatial derivative of a travelling wave $u(x, t) = A g(B(x - v t)) + D$. -/
theorem spaceIteratedDeriv_two_travellingWave (A B v D : ℝ) {g g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ)
    (hg₂ : ∀ θ : ℝ, HasDerivAt g₁ (g₂ θ) θ) (x t : ℝ) :
    spaceIteratedDeriv 2 (travellingWave A B v D g) x t = A * B ^ 2 * g₂ (B * (x - v * t)) := by
  rw [spaceIteratedDeriv_def, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_travellingWave_space A B v D hg₁ t, deriv_scaled_shift (A * B) B v t hg₂]
  ring

/-- Third spatial derivative of a travelling wave $u(x, t) = A g(B(x - v t)) + D$. -/
theorem spaceIteratedDeriv_three_travellingWave (A B v D : ℝ) {g g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ)
    (hg₂ : ∀ θ : ℝ, HasDerivAt g₁ (g₂ θ) θ)
    (hg₃ : ∀ θ : ℝ, HasDerivAt g₂ (g₃ θ) θ) (x t : ℝ) :
    spaceIteratedDeriv 3 (travellingWave A B v D g) x t = A * B ^ 3 * g₃ (B * (x - v * t)) := by
  rw [spaceIteratedDeriv_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_travellingWave_space A B v D hg₁ t, deriv_scaled_shift (A * B) B v t hg₂,
    deriv_scaled_shift (A * B * B) B v t hg₃]
  ring

/-- Fifth spatial derivative of a travelling wave $u(x, t) = A g(B(x - v t)) + D$. -/
theorem spaceIteratedDeriv_five_travellingWave (A B v D : ℝ) {g g₁ g₂ g₃ g₄ g₅ : ℝ → ℝ}
    (hg₁ : ∀ θ : ℝ, HasDerivAt g (g₁ θ) θ)
    (hg₂ : ∀ θ : ℝ, HasDerivAt g₁ (g₂ θ) θ)
    (hg₃ : ∀ θ : ℝ, HasDerivAt g₂ (g₃ θ) θ)
    (hg₄ : ∀ θ : ℝ, HasDerivAt g₃ (g₄ θ) θ)
    (hg₅ : ∀ θ : ℝ, HasDerivAt g₄ (g₅ θ) θ) (x t : ℝ) :
    spaceIteratedDeriv 5 (travellingWave A B v D g) x t = A * B ^ 5 * g₅ (B * (x - v * t)) := by
  rw [spaceIteratedDeriv_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_one, deriv_travellingWave_space A B v D hg₁ t,
    deriv_scaled_shift (A * B) B v t hg₂, deriv_scaled_shift (A * B * B) B v t hg₃,
    deriv_scaled_shift (A * B * B * B) B v t hg₄,
    deriv_scaled_shift (A * B * B * B * B) B v t hg₅]
  ring

/-! ### Moving-frame calculus and solution equivalences (`main.tex:52, 89-92`) -/

/-- Moving-frame spatial derivative invariance at $(x - t, t)$. -/
@[simp]
theorem spaceDeriv_fromMovingFrame (uHat : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv (fromMovingFrame uHat) x t = spaceDeriv uHat (x - t) t := by
  rw [spaceDeriv_def, spaceDeriv_def]; simp only [fromMovingFrame_apply]
  exact deriv_comp_sub_const (fun z : ℝ ↦ uHat z t) t x

/-- Moving-frame higher spatial derivative invariance at $(x - t, t)$. -/
@[simp]
theorem spaceIteratedDeriv_fromMovingFrame (n : ℕ) (uHat : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceIteratedDeriv n (fromMovingFrame uHat) x t = spaceIteratedDeriv n uHat (x - t) t := by
  induction n generalizing x with
  | zero => simp [spaceIteratedDeriv_def]
  | succ n ih =>
    rw [spaceIteratedDeriv_def, spaceIteratedDeriv_def, iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y : ℝ ↦ fromMovingFrame uHat y t) =
        fun y : ℝ ↦ iteratedDeriv n (fun z : ℝ ↦ uHat z t) (y - t) :=
      funext fun y ↦ by simpa [spaceIteratedDeriv_def] using ih y
    rw [hfun, deriv_comp_sub_const]

/-- Multivariable chain rule for the moving-frame transformation $\hat{x} = x - t$, $\hat{t} = t$:
$\partial_t (\hat{u}(x - t, t)) = \partial_{\hat{t}} \hat{u}(x - t, t)
  - \partial_{\hat{x}} \hat{u}(x - t, t)$ (`main.tex:89-92`). -/
theorem timeDeriv_fromMovingFrame {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - t, t)) :
    timeDeriv (fromMovingFrame uHat) x t =
      timeDeriv uHat (x - t) t - spaceDeriv uHat (x - t) t := by
  let U : ℝ × ℝ → ℝ := Function.uncurry uHat
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ U (x - t, t)
  have hU : HasFDerivAt U L (x - t, t) := hu.hasFDerivAt
  have hγx : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, (0 : ℝ)) (x - t) :=
    (hasDerivAt_id (x - t)).prodMk (hasDerivAt_const (x - t) t)
  have hγt : HasDerivAt (fun s : ℝ ↦ (x - t, s)) ((0 : ℝ), 1) t :=
    (hasDerivAt_const t (x - t)).prodMk (hasDerivAt_id t)
  have hγm : HasDerivAt (fun s : ℝ ↦ (x - s, s)) ((-1 : ℝ), (1 : ℝ)) t :=
    (((hasDerivAt_const t x).sub (hasDerivAt_id t)).congr_deriv (by ring)).prodMk (hasDerivAt_id t)
  have hdx : HasDerivAt (U ∘ fun y : ℝ ↦ (y, t)) (L (1, 0)) (x - t) :=
    HasFDerivAt.comp_hasDerivAt (x - t) hU hγx
  have hdt : HasDerivAt (U ∘ fun s : ℝ ↦ (x - t, s)) (L (0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hU hγt
  have hU' : HasFDerivAt U L ((fun s : ℝ ↦ (x - s, s)) t) := hU
  have hdm : HasDerivAt (U ∘ fun s : ℝ ↦ (x - s, s)) (L (-1, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hU' hγm
  have hdm' : HasDerivAt (fun s : ℝ ↦ fromMovingFrame uHat x s) (L (-1, 1)) t := by
    simpa [U, Function.comp_def] using hdm
  have hdx' : HasDerivAt (fun y : ℝ ↦ uHat y t) (L (1, 0)) (x - t) := hdx
  have hdt' : HasDerivAt (fun s : ℝ ↦ uHat (x - t) s) (L (0, 1)) t := hdt
  rw [timeDeriv_def, hdm'.deriv, timeDeriv_def, hdt'.deriv, spaceDeriv_def, hdx'.deriv]
  have hvec : ((-1 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) - ((1 : ℝ), (0 : ℝ)) := by ext <;> norm_num
  rw [hvec, map_sub]

/-- Applying $\hat{x} = x - t$, $\hat{t} = t$ reduces the fixed-frame KdV residual (``)
to the moving-frame KdV residual (``, `main.tex:89-91`). -/
theorem kdvResidual_fromMovingFrame {α β : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - t, t)) :
    kdvResidual α β (fromMovingFrame uHat) x t = kdvMovingResidual α β uHat (x - t) t := by
  rw [kdvResidual_def, kdvMovingResidual_def, timeDeriv_fromMovingFrame hu,
    spaceDeriv_fromMovingFrame, spaceIteratedDeriv_fromMovingFrame, fromMovingFrame_apply]
  ring

/-- Time-differentiability transfer under `fromMovingFrame`. -/
theorem differentiableAt_fromMovingFrame_time {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - t, t)) :
    DifferentiableAt ℝ (fun s ↦ fromMovingFrame uHat x s) t := by
  have hγ : DifferentiableAt ℝ (fun s : ℝ ↦ (x - s, s)) t :=
    ((differentiableAt_const x).sub differentiableAt_id).prodMk differentiableAt_id
  simpa [Function.comp_def, fromMovingFrame_apply] using
    DifferentiableAt.comp (g := Function.uncurry uHat) (f := fun s : ℝ ↦ (x - s, s)) t hu hγ

/-- Time-differentiability transfer under `toMovingFrame`. -/
theorem differentiableAt_toMovingFrame_time {u : ℝ → ℝ → ℝ} {xHat tHat : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (xHat + tHat, tHat)) :
    DifferentiableAt ℝ (fun s ↦ toMovingFrame u xHat s) tHat := by
  have hγ : DifferentiableAt ℝ (fun s : ℝ ↦ (xHat + s, s)) tHat :=
    ((differentiableAt_const xHat).add differentiableAt_id).prodMk differentiableAt_id
  simpa [Function.comp_def, toMovingFrame_apply] using
    DifferentiableAt.comp (g := Function.uncurry u) (f := fun s : ℝ ↦ (xHat + s, s)) tHat hu hγ

/-- Spatial $C^n$-regularity transfer under `fromMovingFrame`. -/
theorem contDiff_fromMovingFrame_space {n : WithTop ℕ∞} {uHat : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ContDiff ℝ n (fun y ↦ uHat y t)) :
    ContDiff ℝ n (fun y ↦ fromMovingFrame uHat y t) := by
  simpa [Function.comp_def, fromMovingFrame_apply] using h.comp (contDiff_id.sub contDiff_const)

/-- Spatial $C^n$-regularity transfer under `toMovingFrame`. -/
theorem contDiff_toMovingFrame_space {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ} {tHat : ℝ}
    (h : ContDiff ℝ n (fun y ↦ u y tHat)) :
    ContDiff ℝ n (fun y ↦ toMovingFrame u y tHat) := by
  simpa [Function.comp_def, toMovingFrame_apply] using h.comp (contDiff_id.add contDiff_const)

/-- Full equivalence between fixed-frame (``) and moving-frame (``) KdV
solutions via `fromMovingFrame` (`main.tex:52, 89-92`). -/
theorem isKdVSolution_fromMovingFrame_iff {α β : ℝ} {uHat : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat)) :
    IsKdVSolution α β (fromMovingFrame uHat) ↔ IsKdVMovingSolution α β uHat := by
  rw [isKdVSolution_iff, isKdVMovingSolution_iff]
  constructor
  · rintro ⟨_, hx, heq⟩
    refine ⟨fun xHat tHat ↦ ?_, fun tHat ↦ ?_, fun xHat tHat ↦ ?_⟩
    · exact (hu (xHat, tHat)).comp tHat ((differentiableAt_const xHat).prodMk differentiableAt_id)
    · simpa [toMovingFrame_fromMovingFrame] using contDiff_toMovingFrame_space (hx tHat)
    · have hres := kdvResidual_fromMovingFrame (α := α) (β := β)
        (x := xHat + tHat) (t := tHat) (hu (xHat + tHat - tHat, tHat))
      rw [heq (xHat + tHat) tHat, show xHat + tHat - tHat = xHat by ring] at hres
      exact hres.symm
  · rintro ⟨_, hx, heq⟩
    refine ⟨fun x t ↦ differentiableAt_fromMovingFrame_time (hu (x - t, t)),
      fun t ↦ contDiff_fromMovingFrame_space (hx t), fun x t ↦ ?_⟩
    rw [kdvResidual_fromMovingFrame (hu (x - t, t)), heq (x - t) t]

/-- Full equivalence between moving-frame (``) and fixed-frame (``) KdV
solutions via `toMovingFrame` (`main.tex:52, 89-92`). -/
theorem isKdVMovingSolution_toMovingFrame_iff {α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    IsKdVMovingSolution α β (toMovingFrame u) ↔ IsKdVSolution α β u := by
  have huHat : Differentiable ℝ (Function.uncurry (toMovingFrame u)) := by
    have hfn : Function.uncurry (toMovingFrame u) =
        Function.uncurry u ∘ fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2) := by
      ext ⟨xHat, tHat⟩; simp [Function.uncurry, toMovingFrame_apply]
    rw [hfn]
    exact hu.comp ((differentiable_fst.add differentiable_snd).prodMk differentiable_snd)
  simpa [fromMovingFrame_toMovingFrame] using
    (isKdVSolution_fromMovingFrame_iff (α := α) (β := β) huHat).symm

/-! ### KdV inversion symmetry (``, ``, `main.tex:93-103`) -/

/-- Scaling formula for the KdV residual when $u = A f$ (``, `main.tex:95`, retaining
the factor $A$ on $\frac{1}{6}\beta A f_{xxx}$). -/
theorem kdvResidual_smul (α β A : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvResidual α β (fun y s ↦ A * f y s) x t =
      A * timeDeriv f x t + A * spaceDeriv f x t +
        (3 / 2) * α * A ^ 2 * f x t * spaceDeriv f x t +
        (1 / 6) * β * A * spaceIteratedDeriv 3 f x t := by
  have ht : timeDeriv (fun y s ↦ A * f y s) x t = A * timeDeriv f x t := by
    rw [timeDeriv_def, timeDeriv_def]; exact deriv_const_mul_field A
  have hx : spaceDeriv (fun y s ↦ A * f y s) x t = A * spaceDeriv f x t := by
    rw [spaceDeriv_def, spaceDeriv_def]; exact deriv_const_mul_field A
  have hx3 : spaceIteratedDeriv 3 (fun y s ↦ A * f y s) x t = A * spaceIteratedDeriv 3 f x t := by
    rw [spaceIteratedDeriv_def, spaceIteratedDeriv_def]
    exact iteratedDeriv_const_mul_field A (fun y ↦ f y t)
  rw [kdvResidual_def, ht, hx, hx3]; ring

/-- Reversing $(A, \alpha) \mapsto (-A, -\alpha)$ negates the KdV residual of $u = A f$
(``, `main.tex:98-102`). -/
theorem kdvResidual_neg_smul_neg_alpha (α β A : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvResidual (-α) β (fun y s ↦ -A * f y s) x t =
      -kdvResidual α β (fun y s ↦ A * f y s) x t := by
  rw [kdvResidual_smul, kdvResidual_smul]; ring

/-- Under $(u, \alpha) \mapsto (-u, -\alpha)$, the fixed-frame KdV residual changes sign
(`main.tex:98-102, 121-122`). -/
@[simp]
theorem kdvResidual_invertWave (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvResidual (-α) β (invertWave u) x t = -kdvResidual α β u x t := by
  simp only [kdvResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring

/-- Wave inversion symmetry of the fixed-frame KdV equation (``,
`main.tex:43, 98-103`). -/
theorem isKdVSolution_invertWave {α β : ℝ} {u : ℝ → ℝ → ℝ} (h : IsKdVSolution α β u) :
    IsKdVSolution (-α) β (invertWave u) := by
  rw [isKdVSolution_iff] at h ⊢
  rcases h with ⟨ht, hx, heq⟩
  refine ⟨fun x t ↦ ?_, fun t ↦ ?_, fun x t ↦ by rw [kdvResidual_invertWave, heq x t, neg_zero]⟩
  · rw [show (fun s ↦ invertWave u x s) = fun s ↦ -u x s from funext fun s ↦ invertWave_apply ..]
    exact (ht x t).neg
  · rw [show (fun y ↦ invertWave u y t) = fun y ↦ -u y t from funext fun y ↦ invertWave_apply ..]
    exact (hx t).neg

theorem isKdVSolution_invertWave_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVSolution (-α) β (invertWave u) ↔ IsKdVSolution α β u :=
  ⟨fun h ↦ by simpa using isKdVSolution_invertWave h, isKdVSolution_invertWave⟩

/-- Under $(u, \alpha) \mapsto (-u, -\alpha)$, the moving-frame KdV residual (``)
changes sign (`main.tex:90, 147`). -/
@[simp]
theorem kdvMovingResidual_invertWave (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvMovingResidual (-α) β (invertWave u) x t = -kdvMovingResidual α β u x t := by
  simp only [kdvMovingResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring

/-- Wave inversion symmetry of the moving-frame KdV equation (``,
`main.tex:52, 90, 147`). -/
theorem isKdVMovingSolution_invertWave {α β : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsKdVMovingSolution α β u) :
    IsKdVMovingSolution (-α) β (invertWave u) := by
  rw [isKdVMovingSolution_iff] at h ⊢
  rcases h with ⟨ht, hx, heq⟩
  refine ⟨fun x t ↦ ?_, fun t ↦ ?_, fun x t ↦ by
    rw [kdvMovingResidual_invertWave, heq x t, neg_zero]⟩
  · rw [show (fun s ↦ invertWave u x s) = fun s ↦ -u x s from funext fun s ↦ invertWave_apply ..]
    exact (ht x t).neg
  · rw [show (fun y ↦ invertWave u y t) = fun y ↦ -u y t from funext fun y ↦ invertWave_apply ..]
    exact (hx t).neg

theorem isKdVMovingSolution_invertWave_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVMovingSolution (-α) β (invertWave u) ↔ IsKdVMovingSolution α β u :=
  ⟨fun h ↦ by simpa using isKdVMovingSolution_invertWave h, isKdVMovingSolution_invertWave⟩

/-! ### General constant-velocity moving-frame calculus and symmetry (`main.tex:52`) -/

/-- Transformation of a wave profile $u(x, t)$ from the fixed reference frame to a reference
frame moving with arbitrary constant velocity $c \in \mathbb{R}$, via
$(\hat{x}, \hat{t}) = (x - c t, t)$, so that $\hat{u}(\hat{x}, \hat{t}) =
u(\hat{x} + c\hat{t}, \hat{t})$ (`main.tex:52`). -/
def toMovingFrameVel (c : ℝ) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun xHat tHat ↦ u (xHat + c * tHat) tHat

theorem toMovingFrameVel_def (c : ℝ) (u : ℝ → ℝ → ℝ) :
    toMovingFrameVel c u = fun xHat tHat ↦ u (xHat + c * tHat) tHat := by rfl

@[simp]
theorem toMovingFrameVel_apply (c : ℝ) (u : ℝ → ℝ → ℝ) (xHat tHat : ℝ) :
    toMovingFrameVel c u xHat tHat = u (xHat + c * tHat) tHat := by rfl

/-- Transformation of a wave profile $\hat{u}(\hat{x}, \hat{t})$ from a frame moving with
constant velocity $c \in \mathbb{R}$ back to the fixed reference frame via
$u(x, t) = \hat{u}(x - c t, t)$ (`main.tex:52`). -/
def fromMovingFrameVel (c : ℝ) (uHat : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x t ↦ uHat (x - c * t) t

theorem fromMovingFrameVel_def (c : ℝ) (uHat : ℝ → ℝ → ℝ) :
    fromMovingFrameVel c uHat = fun x t ↦ uHat (x - c * t) t := by rfl

@[simp]
theorem fromMovingFrameVel_apply (c : ℝ) (uHat : ℝ → ℝ → ℝ) (x t : ℝ) :
    fromMovingFrameVel c uHat x t = uHat (x - c * t) t := by rfl

@[simp]
theorem toMovingFrameVel_fromMovingFrameVel (c : ℝ) (uHat : ℝ → ℝ → ℝ) :
    toMovingFrameVel c (fromMovingFrameVel c uHat) = uHat := by
  ext x t; simp

@[simp]
theorem fromMovingFrameVel_toMovingFrameVel (c : ℝ) (u : ℝ → ℝ → ℝ) :
    fromMovingFrameVel c (toMovingFrameVel c u) = u := by
  ext x t; simp

@[simp]
theorem toMovingFrameVel_invertWave (c : ℝ) (u : ℝ → ℝ → ℝ) :
    toMovingFrameVel c (invertWave u) = invertWave (toMovingFrameVel c u) := by
  ext xHat tHat; simp

@[simp]
theorem fromMovingFrameVel_invertWave (c : ℝ) (uHat : ℝ → ℝ → ℝ) :
    fromMovingFrameVel c (invertWave uHat) = invertWave (fromMovingFrameVel c uHat) := by
  ext x t; simp

@[simp]
theorem toMovingFrameVel_one (u : ℝ → ℝ → ℝ) : toMovingFrameVel 1 u = toMovingFrame u := by
  ext xHat tHat; simp

@[simp]
theorem fromMovingFrameVel_one (uHat : ℝ → ℝ → ℝ) :
    fromMovingFrameVel 1 uHat = fromMovingFrame uHat := by
  ext x t; simp

@[simp]
theorem toMovingFrameVel_zero (u : ℝ → ℝ → ℝ) : toMovingFrameVel 0 u = u := by ext x t; simp

@[simp]
theorem fromMovingFrameVel_zero (uHat : ℝ → ℝ → ℝ) :
    fromMovingFrameVel 0 uHat = uHat := by ext x t; simp

/-- Transforming a travelling wave to a frame moving with constant velocity $c$ shifts its phase
velocity to $\hat{v} = v - c$ (`main.tex:52, 91`). -/
theorem travellingWave_toMovingFrameVel (c A B v D : ℝ) (f : ℝ → ℝ) :
    toMovingFrameVel c (travellingWave A B v D f) = travellingWave A B (v - c) D f := by
  ext xHat tHat; simp only [toMovingFrameVel_apply, travellingWave_apply]
  rw [show xHat + c * tHat - v * tHat = xHat - (v - c) * tHat by ring]

/-- Inverse constant-velocity moving-frame transformation restores travelling-wave velocity $v$
(`main.tex:52, 91`). -/
theorem travellingWave_fromMovingFrameVel (c A B v D : ℝ) (f : ℝ → ℝ) :
    fromMovingFrameVel c (travellingWave A B (v - c) D f) = travellingWave A B v D f := by
  rw [← travellingWave_toMovingFrameVel, fromMovingFrameVel_toMovingFrameVel]

/-- Differential residual of the KdV equation in a reference frame moving with constant velocity
$c \in \mathbb{R}$ ($\hat{x} = x - c t$, $\hat{t} = t$):
$$u_t + (1 - c) u_x + \frac{3}{2}\alpha u u_x + \frac{1}{6}\beta u_{xxx}$$
(`main.tex:52, 59, 90`). -/
noncomputable def kdvVelMovingResidual (c α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + (1 - c) * spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    (1 / 6) * β * spaceIteratedDeriv 3 u x t

theorem kdvVelMovingResidual_def (c α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvVelMovingResidual c α β u x t =
      timeDeriv u x t + (1 - c) * spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        (1 / 6) * β * spaceIteratedDeriv 3 u x t := by rfl

@[simp]
theorem kdvVelMovingResidual_one (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvVelMovingResidual 1 α β u x t = kdvMovingResidual α β u x t := by
  rw [kdvVelMovingResidual_def, kdvMovingResidual_def]; ring

@[simp]
theorem kdvVelMovingResidual_zero (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvVelMovingResidual 0 α β u x t = kdvResidual α β u x t := by
  rw [kdvVelMovingResidual_def, kdvResidual_def]; ring

/-- Classical solution predicate for the KdV equation in a reference frame moving with constant
velocity $c \in \mathbb{R}$ (`main.tex:52, 59, 90`). -/
def IsKdVVelMovingSolution (c α β : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, kdvVelMovingResidual c α β u x t = 0

theorem isKdVVelMovingSolution_def (c α β : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdVVelMovingSolution c α β u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdvVelMovingResidual c α β u x t = 0) := by rfl

@[simp]
theorem isKdVVelMovingSolution_iff {c α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVVelMovingSolution c α β u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdvVelMovingResidual c α β u x t = 0 := by rfl

theorem isKdVVelMovingSolution_one_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVVelMovingSolution 1 α β u ↔ IsKdVMovingSolution α β u := by
  simp only [isKdVVelMovingSolution_iff, isKdVMovingSolution_iff, kdvVelMovingResidual_one]

theorem isKdVVelMovingSolution_zero_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVVelMovingSolution 0 α β u ↔ IsKdVSolution α β u := by
  simp only [isKdVVelMovingSolution_iff, isKdVSolution_iff, kdvVelMovingResidual_zero]

/-- Constant-velocity moving-frame spatial derivative invariance at $(x - c t, t)$
(`main.tex:52`). -/
@[simp]
theorem spaceDeriv_fromMovingFrameVel (c : ℝ) (uHat : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv (fromMovingFrameVel c uHat) x t = spaceDeriv uHat (x - c * t) t := by
  rw [spaceDeriv_def, spaceDeriv_def]; simp only [fromMovingFrameVel_apply]
  exact deriv_comp_sub_const (fun z : ℝ ↦ uHat z t) (c * t) x

/-- Constant-velocity moving-frame higher spatial derivative invariance at $(x - c t, t)$
(`main.tex:52`). -/
@[simp]
theorem spaceIteratedDeriv_fromMovingFrameVel (n : ℕ) (c : ℝ) (uHat : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceIteratedDeriv n (fromMovingFrameVel c uHat) x t =
      spaceIteratedDeriv n uHat (x - c * t) t := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [spaceIteratedDeriv_def, spaceIteratedDeriv_def, iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y : ℝ ↦ fromMovingFrameVel c uHat y t) =
        fun y : ℝ ↦ iteratedDeriv n (fun z : ℝ ↦ uHat z t) (y - c * t) :=
      funext fun y ↦ by simpa only [spaceIteratedDeriv_def] using ih y
    rw [hfun, deriv_comp_sub_const]

/-- Multivariable chain rule for a general constant-velocity moving-frame transformation
$\hat{x} = x - c t$, $\hat{t} = t$:
$\partial_t (\hat{u}(x - c t, t)) = \partial_{\hat{t}} \hat{u}(x - c t, t)
  - c\,\partial_{\hat{x}} \hat{u}(x - c t, t)$ (`main.tex:52, 89-92`). -/
theorem timeDeriv_fromMovingFrameVel {c : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - c * t, t)) :
    timeDeriv (fromMovingFrameVel c uHat) x t =
      timeDeriv uHat (x - c * t) t - c * spaceDeriv uHat (x - c * t) t := by
  let U : ℝ × ℝ → ℝ := Function.uncurry uHat
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ U (x - c * t, t)
  have hU : HasFDerivAt U L (x - c * t, t) := hu.hasFDerivAt
  have hγx : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, (0 : ℝ)) (x - c * t) :=
    (hasDerivAt_id (x - c * t)).prodMk (hasDerivAt_const (x - c * t) t)
  have hγt : HasDerivAt (fun s : ℝ ↦ (x - c * t, s)) ((0 : ℝ), 1) t :=
    (hasDerivAt_const t (x - c * t)).prodMk (hasDerivAt_id t)
  have hγm : HasDerivAt (fun s : ℝ ↦ (x - c * s, s)) (-c, (1 : ℝ)) t :=
    ((((hasDerivAt_id t).const_mul c).const_sub x).congr_deriv (by ring)).prodMk
      (hasDerivAt_id t)
  have hdx : HasDerivAt (U ∘ fun y : ℝ ↦ (y, t)) (L (1, 0)) (x - c * t) :=
    HasFDerivAt.comp_hasDerivAt (x - c * t) hU hγx
  have hdt : HasDerivAt (U ∘ fun s : ℝ ↦ (x - c * t, s)) (L (0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hU hγt
  have hU' : HasFDerivAt U L ((fun s : ℝ ↦ (x - c * s, s)) t) := hU
  have hdm : HasDerivAt (U ∘ fun s : ℝ ↦ (x - c * s, s)) (L (-c, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hU' hγm
  have hdm' : HasDerivAt (fun s ↦ fromMovingFrameVel c uHat x s) (L (-c, 1)) t := by
    simpa [U, Function.comp_def] using hdm
  have hdx' : HasDerivAt (fun y ↦ uHat y t) (L (1, 0)) (x - c * t) := hdx
  have hdt' : HasDerivAt (fun s ↦ uHat (x - c * t) s) (L (0, 1)) t := hdt
  rw [timeDeriv_def, hdm'.deriv, timeDeriv_def, hdt'.deriv, spaceDeriv_def, hdx'.deriv]
  have hvec : (-c, (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) - c • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_sub, map_smul, smul_eq_mul]

/-- Applying $\hat{x} = x - c t$, $\hat{t} = t$ reduces the fixed-frame KdV residual (``)
to the constant-velocity moving-frame KdV residual (`main.tex:52, 59, 90`). -/
theorem kdvResidual_fromMovingFrameVel {c α β : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - c * t, t)) :
    kdvResidual α β (fromMovingFrameVel c uHat) x t =
      kdvVelMovingResidual c α β uHat (x - c * t) t := by
  rw [kdvResidual_def, kdvVelMovingResidual_def, timeDeriv_fromMovingFrameVel hu,
    spaceDeriv_fromMovingFrameVel, spaceIteratedDeriv_fromMovingFrameVel, fromMovingFrameVel_apply]
  ring

/-- Time-differentiability transfer under `fromMovingFrameVel`. -/
theorem differentiableAt_fromMovingFrameVel_time {c : ℝ} {uHat : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry uHat) (x - c * t, t)) :
    DifferentiableAt ℝ (fun s ↦ fromMovingFrameVel c uHat x s) t := by
  have hγ : DifferentiableAt ℝ (fun s : ℝ ↦ (x - c * s, s)) t :=
    ((differentiableAt_const x).sub (differentiableAt_id.const_mul c)).prodMk differentiableAt_id
  simpa [Function.comp_def] using
    DifferentiableAt.comp (g := Function.uncurry uHat) (f := fun s : ℝ ↦ (x - c * s, s)) t hu hγ

/-- Time-differentiability transfer under `toMovingFrameVel`. -/
theorem differentiableAt_toMovingFrameVel_time {c : ℝ} {u : ℝ → ℝ → ℝ} {xHat tHat : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (xHat + c * tHat, tHat)) :
    DifferentiableAt ℝ (fun s ↦ toMovingFrameVel c u xHat s) tHat := by
  have hγ : DifferentiableAt ℝ (fun s : ℝ ↦ (xHat + c * s, s)) tHat :=
    ((differentiableAt_const xHat).add (differentiableAt_id.const_mul c)).prodMk
      differentiableAt_id
  simpa [Function.comp_def] using
    DifferentiableAt.comp (g := Function.uncurry u) (f := fun s : ℝ ↦ (xHat + c * s, s)) tHat
      hu hγ

/-- Spatial $C^n$-regularity transfer under `fromMovingFrameVel`. -/
theorem contDiff_fromMovingFrameVel_space (c : ℝ) {n : WithTop ℕ∞} {uHat : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ContDiff ℝ n (fun y ↦ uHat y t)) :
    ContDiff ℝ n (fun y ↦ fromMovingFrameVel c uHat y t) := by
  simpa [Function.comp_def] using h.comp (contDiff_id.sub (contDiff_const (c := c * t)))

/-- Spatial $C^n$-regularity transfer under `toMovingFrameVel`. -/
theorem contDiff_toMovingFrameVel_space (c : ℝ) {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ} {tHat : ℝ}
    (h : ContDiff ℝ n (fun y ↦ u y tHat)) :
    ContDiff ℝ n (fun y ↦ toMovingFrameVel c u y tHat) := by
  simpa [Function.comp_def] using h.comp (contDiff_id.add (contDiff_const (c := c * tHat)))

/-- Full equivalence between fixed-frame (``) and constant-velocity moving-frame KdV
solutions via `fromMovingFrameVel` (`main.tex:52, 59, 89-92`). -/
theorem isKdVSolution_fromMovingFrameVel_iff {c α β : ℝ} {uHat : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry uHat)) :
    IsKdVSolution α β (fromMovingFrameVel c uHat) ↔ IsKdVVelMovingSolution c α β uHat := by
  rw [isKdVSolution_iff, isKdVVelMovingSolution_iff]
  constructor
  · rintro ⟨_, hx, heq⟩
    refine ⟨fun xHat tHat ↦ ?_, fun tHat ↦ ?_, fun xHat tHat ↦ ?_⟩
    · exact (hu (xHat, tHat)).comp tHat ((differentiableAt_const xHat).prodMk differentiableAt_id)
    · simpa using contDiff_toMovingFrameVel_space c (hx tHat)
    · have hres := kdvResidual_fromMovingFrameVel (c := c) (α := α) (β := β)
        (x := xHat + c * tHat) (t := tHat) (hu (xHat + c * tHat - c * tHat, tHat))
      rw [heq (xHat + c * tHat) tHat, show xHat + c * tHat - c * tHat = xHat by ring] at hres
      exact hres.symm
  · rintro ⟨_, hx, heq⟩
    refine ⟨fun x t ↦ differentiableAt_fromMovingFrameVel_time (hu (x - c * t, t)),
      fun t ↦ contDiff_fromMovingFrameVel_space c (hx t), fun x t ↦ ?_⟩
    rw [kdvResidual_fromMovingFrameVel (hu (x - c * t, t)), heq (x - c * t) t]

/-- Full equivalence between constant-velocity moving-frame and fixed-frame (``) KdV
solutions via `toMovingFrameVel` (`main.tex:52, 59, 89-92`). -/
theorem isKdVVelMovingSolution_toMovingFrameVel_iff {c α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : Differentiable ℝ (Function.uncurry u)) :
    IsKdVVelMovingSolution c α β (toMovingFrameVel c u) ↔ IsKdVSolution α β u := by
  have huHat : Differentiable ℝ (Function.uncurry (toMovingFrameVel c u)) := by
    have hfn : Function.uncurry (toMovingFrameVel c u) =
        Function.uncurry u ∘ fun p : ℝ × ℝ ↦ (p.1 + c * p.2, p.2) := by
      ext ⟨xHat, tHat⟩; simp [Function.uncurry]
    rw [hfn]
    exact hu.comp
      ((differentiable_fst.add (differentiable_snd.const_mul c)).prodMk differentiable_snd)
  simpa using
    (isKdVSolution_fromMovingFrameVel_iff (c := c) (α := α) (β := β) huHat).symm

/-- Under $(u, \alpha) \mapsto (-u, -\alpha)$, the constant-velocity moving-frame KdV residual
changes sign (`main.tex:52, 90, 147`). -/
@[simp]
theorem kdvVelMovingResidual_invertWave (c α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvVelMovingResidual c (-α) β (invertWave u) x t =
      -kdvVelMovingResidual c α β u x t := by
  simp only [kdvVelMovingResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply]; ring

/-- Wave inversion symmetry of the KdV equation in any constant-velocity moving frame
(`main.tex:52, 90, 147`). -/
theorem isKdVVelMovingSolution_invertWave {c α β : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsKdVVelMovingSolution c α β u) :
    IsKdVVelMovingSolution c (-α) β (invertWave u) := by
  rw [isKdVVelMovingSolution_iff] at h ⊢
  rcases h with ⟨ht, hx, heq⟩
  refine ⟨fun x t ↦ ?_, fun t ↦ ?_, fun x t ↦ by
    rw [kdvVelMovingResidual_invertWave, heq x t, neg_zero]⟩
  · rw [show (fun s ↦ invertWave u x s) = fun s ↦ -u x s from funext fun s ↦ invertWave_apply ..]
    exact (ht x t).neg
  · rw [show (fun y ↦ invertWave u y t) = fun y ↦ -u y t from funext fun y ↦ invertWave_apply ..]
    exact (hx t).neg

theorem isKdVVelMovingSolution_invertWave_iff {c α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVVelMovingSolution c (-α) β (invertWave u) ↔ IsKdVVelMovingSolution c α β u :=
  ⟨fun h ↦ by simpa using isKdVVelMovingSolution_invertWave h, isKdVVelMovingSolution_invertWave⟩

/-! ### Single-soliton solution of the KdV equation (``, `main.tex:71-75`) -/

/-- Wavenumber $B = \sqrt{\frac{3\alpha}{4\beta}A}$ (``, `main.tex:73`). -/
noncomputable def kdvSolitonB (α β A : ℝ) : ℝ := Real.sqrt ((3 * α / (4 * β)) * A)

theorem kdvSolitonB_def (α β A : ℝ) :
    kdvSolitonB α β A = Real.sqrt ((3 * α / (4 * β)) * A) := by rfl

/-- Phase velocity $v = 1 + \frac{\alpha}{2}A$ (``, `main.tex:73`). -/
noncomputable def kdvSolitonVel (α A : ℝ) : ℝ := 1 + (α / 2) * A

theorem kdvSolitonVel_def (α A : ℝ) : kdvSolitonVel α A = 1 + (α / 2) * A := by rfl

/-- The KdV single-soliton solution $u(x, t) = A \mathrm{sech}^2(B(x - v t))$
(``, ``, `main.tex:69-75`). -/
noncomputable def kdvSingleSoliton (α β A : ℝ) (x t : ℝ) : ℝ :=
  travellingWave A (kdvSolitonB α β A) (kdvSolitonVel α A) 0 (fun θ ↦ Real.sech θ ^ 2) x t

theorem kdvSingleSoliton_def (α β A x t : ℝ) :
    kdvSingleSoliton α β A x t =
      A * Real.sech (kdvSolitonB α β A * (x - kdvSolitonVel α A * t)) ^ 2 := by
  simp [kdvSingleSoliton]

@[simp]
theorem kdvSolitonB_neg (α β A : ℝ) : kdvSolitonB (-α) β (-A) = kdvSolitonB α β A := by
  rw [kdvSolitonB_def, kdvSolitonB_def]; congr 1; ring

@[simp]
theorem kdvSolitonVel_neg (α A : ℝ) : kdvSolitonVel (-α) (-A) = kdvSolitonVel α A := by
  rw [kdvSolitonVel_def, kdvSolitonVel_def]; ring

/-- Simultaneous sign reversal $(A, \alpha) \mapsto (-A, -\alpha)$ inverts the KdV single soliton
(`main.tex:97-98`). -/
@[simp]
theorem kdvSingleSoliton_neg (α β A : ℝ) :
    kdvSingleSoliton (-α) β (-A) = invertWave (kdvSingleSoliton α β A) := by
  unfold kdvSingleSoliton; rw [kdvSolitonB_neg, kdvSolitonVel_neg, travellingWave_neg_amp]

/-! #### Iterated derivatives of $\mathrm{sech}^2$ and exact KdV verification -/

/-- First derivative: $\frac{d}{d\theta}\mathrm{sech}^2(\theta) =
-2\sinh(\theta)\cosh(\theta)^{-3}$. -/
theorem hasDerivAt_sech_sq (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sech y ^ 2) (-2 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 3) θ := by
  refine ((Real.hasDerivAt_sech θ).pow 2).congr_deriv ?_
  rw [Real.sech_def, Real.tanh_eq_sinh_div_cosh]; ring

/-- Second derivative: $\frac{d^2}{d\theta^2}\mathrm{sech}^2(\theta) =
4\mathrm{sech}^2(\theta) - 6\mathrm{sech}^4(\theta)$. -/
theorem hasDerivAt_sech_sq_deriv1 (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -2 * Real.sinh y * (Real.cosh y)⁻¹ ^ 3)
      (4 * Real.sech θ ^ 2 - 6 * Real.sech θ ^ 4) θ := by
  have hinv : HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹) (-(Real.sinh θ) / (Real.cosh θ) ^ 2) θ :=
    (Real.hasDerivAt_cosh θ).inv (Real.cosh_pos θ).ne'
  have hpow3 : HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 3)
      (3 * (Real.cosh θ)⁻¹ ^ (3 - 1) * (-(Real.sinh θ) / (Real.cosh θ) ^ 2)) θ := hinv.pow 3
  refine (((Real.hasDerivAt_sinh θ).const_mul (-2)).mul hpow3).congr_deriv ?_
  have hcs : Real.sinh θ ^ 2 = Real.cosh θ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hc0 : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  rw [Real.sech_def, show (3 - 1 : ℕ) = 2 from rfl]
  field_simp [hc0]; rw [hcs]; ring

/-- Third derivative: $\frac{d^3}{d\theta^3}\mathrm{sech}^2(\theta) =
(4 - 12\mathrm{sech}^2(\theta))(-2\sinh(\theta)\cosh(\theta)^{-3})$. -/
theorem hasDerivAt_sech_sq_deriv2 (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 4 * Real.sech y ^ 2 - 6 * Real.sech y ^ 4)
      ((4 - 12 * Real.sech θ ^ 2) * (-2 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 3)) θ := by
  have hg1 := hasDerivAt_sech_sq θ
  have hlin := (hg1.const_mul 4).sub ((hg1.pow 2).const_mul 6)
  have hfun : (fun y : ℝ ↦ 4 * Real.sech y ^ 2 - 6 * Real.sech y ^ 4) =
      (fun y : ℝ ↦ 4 * Real.sech y ^ 2 - 6 * (Real.sech y ^ 2) ^ 2) := by ext y; ring
  rw [hfun]; exact hlin.congr_deriv (by ring)

/-- Fourth derivative: $\frac{d^4}{d\theta^4}\mathrm{sech}^2(\theta) =
16\mathrm{sech}^2(\theta) - 120\mathrm{sech}^4(\theta) + 120\mathrm{sech}^6(\theta)$. -/
theorem hasDerivAt_sech_sq_deriv3 (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (4 - 12 * Real.sech y ^ 2) * (-2 * Real.sinh y * (Real.cosh y)⁻¹ ^ 3))
      (16 * Real.sech θ ^ 2 - 120 * Real.sech θ ^ 4 + 120 * Real.sech θ ^ 6) θ := by
  have h1 := ((hasDerivAt_sech_sq θ).const_mul 12).const_sub 4
  refine (h1.mul (hasDerivAt_sech_sq_deriv1 θ)).congr_deriv ?_
  have hcs : Real.sinh θ ^ 2 = Real.cosh θ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hc0 : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  rw [Real.sech_def]; field_simp [hc0]; linarith

/-- Fifth derivative: $\frac{d^5}{d\theta^5}\mathrm{sech}^2(\theta) =
(16 - 240\mathrm{sech}^2(\theta) + 360\mathrm{sech}^4(\theta))(-2\sinh(\theta)\cosh(\theta)^{-3})$.
-/
theorem hasDerivAt_sech_sq_deriv4 (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 16 * Real.sech y ^ 2 - 120 * Real.sech y ^ 4 + 120 * Real.sech y ^ 6)
      ((16 - 240 * Real.sech θ ^ 2 + 360 * Real.sech θ ^ 4) *
        (-2 * Real.sinh θ * (Real.cosh θ)⁻¹ ^ 3)) θ := by
  have hg1 := hasDerivAt_sech_sq θ
  have hlin := ((hg1.const_mul 16).sub ((hg1.pow 2).const_mul 120)).add ((hg1.pow 3).const_mul 120)
  have hfun : (fun y : ℝ ↦ 16 * Real.sech y ^ 2 - 120 * Real.sech y ^ 4 + 120 * Real.sech y ^ 6) =
      (fun y : ℝ ↦ 16 * Real.sech y ^ 2 - 120 * (Real.sech y ^ 2) ^ 2 +
        120 * (Real.sech y ^ 2) ^ 3) := by ext y; ring
  rw [hfun]; exact hlin.congr_deriv (by ring)

theorem contDiff_sech_sq : ContDiff ℝ 3 (fun θ : ℝ ↦ Real.sech θ ^ 2) :=
  Real.contDiff_sech.pow 2

theorem contDiff_sech_sq_five : ContDiff ℝ 5 (fun θ : ℝ ↦ Real.sech θ ^ 2) :=
  Real.contDiff_sech.pow 2

/-- Explicit formula for the KdV residual on any $\mathrm{sech}^2$ travelling wave. -/
theorem kdvResidual_sech_sq_travellingWave (α β A B v x t : ℝ) :
    kdvResidual α β (travellingWave A B v 0 (fun θ ↦ Real.sech θ ^ 2)) x t =
      ((1 - v + (2 / 3) * β * B ^ 2) +
        ((3 / 2) * α * A - 2 * β * B ^ 2) * Real.sech (B * (x - v * t)) ^ 2) *
      (A * B * (-2 * Real.sinh (B * (x - v * t)) * (Real.cosh (B * (x - v * t)))⁻¹ ^ 3)) := by
  rw [kdvResidual_def, timeDeriv_travellingWave A B v 0 hasDerivAt_sech_sq x t,
    spaceDeriv_travellingWave A B v 0 hasDerivAt_sech_sq x t,
    spaceIteratedDeriv_three_travellingWave A B v 0 hasDerivAt_sech_sq
      hasDerivAt_sech_sq_deriv1 hasDerivAt_sech_sq_deriv2 x t, travellingWave_apply]
  ring

/-- The KdV single-soliton wave `kdvSingleSoliton α β A` (``, `main.tex:72-75`) is a
classical solution of the fixed-frame KdV equation (``) whenever $\beta \neq 0$ and
$\frac{3\alpha A}{4\beta} \ge 0$. -/
theorem isKdVSolution_kdvSingleSoliton {α β A : ℝ} (hβ : β ≠ 0)
    (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVSolution α β (kdvSingleSoliton α β A) := by
  rw [isKdVSolution_iff]
  refine ⟨fun x t ↦ differentiableAt_travellingWave_time A (kdvSolitonB α β A)
      (kdvSolitonVel α A) 0 hasDerivAt_sech_sq x t,
    fun t ↦ contDiff_travellingWave_space A (kdvSolitonB α β A) (kdvSolitonVel α A) 0
      contDiff_sech_sq t, fun x t ↦ ?_⟩
  unfold kdvSingleSoliton
  rw [kdvResidual_sech_sq_travellingWave, kdvSolitonB_def, Real.sq_sqrt hB, kdvSolitonVel_def]
  have h1 : 1 - (1 + α / 2 * A) + 2 / 3 * β * (3 * α / (4 * β) * A) = 0 := by field_simp [hβ]; ring
  have h2 : 3 / 2 * α * A - 2 * β * (3 * α / (4 * β) * A) = 0 := by field_simp [hβ]; ring
  rw [h1, h2]; ring

/-- The KdV single-soliton wave in moving coordinates `toMovingFrame (kdvSingleSoliton α β A)`
solves the moving-frame KdV equation (``) whenever $\beta \neq 0$ and
$\frac{3\alpha A}{4\beta} \ge 0$. -/
theorem isKdVMovingSolution_kdvSingleSoliton {α β A : ℝ} (hβ : β ≠ 0)
    (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVMovingSolution α β (toMovingFrame (kdvSingleSoliton α β A)) :=
  (isKdVMovingSolution_toMovingFrame_iff
    (differentiable_travellingWave_uncurry A (kdvSolitonB α β A) (kdvSolitonVel α A) 0
      hasDerivAt_sech_sq)).2 (isKdVSolution_kdvSingleSoliton hβ hB)

/-- The inverted KdV single-soliton wave `kdvSingleSoliton (-α) β (-A)` (`main.tex:97-98`) is a
classical solution of the fixed-frame KdV equation (``) with parameter $-\alpha$
whenever $\beta \neq 0$ and $\frac{3\alpha A}{4\beta} \ge 0$. -/
theorem isKdVSolution_kdvSingleSoliton_neg {α β A : ℝ} (hβ : β ≠ 0)
    (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVSolution (-α) β (kdvSingleSoliton (-α) β (-A)) :=
  kdvSingleSoliton_neg α β A ▸ isKdVSolution_invertWave (isKdVSolution_kdvSingleSoliton hβ hB)

/-- The inverted KdV single-soliton wave in moving coordinates
`toMovingFrame (kdvSingleSoliton (-α) β (-A))` solves the moving-frame KdV equation
(``) with parameter $-\alpha$ whenever $\beta \neq 0$ and
$\frac{3\alpha A}{4\beta} \ge 0$ (`main.tex:97-98`). -/
theorem isKdVMovingSolution_kdvSingleSoliton_neg {α β A : ℝ} (hβ : β ≠ 0)
    (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVMovingSolution (-α) β (toMovingFrame (kdvSingleSoliton (-α) β (-A))) :=
  kdvSingleSoliton_neg α β A ▸ toMovingFrame_invertWave (kdvSingleSoliton α β A) ▸
    isKdVMovingSolution_invertWave (isKdVMovingSolution_kdvSingleSoliton hβ hB)

/-- The KdV single-soliton wave in a constant-velocity moving frame
`toMovingFrameVel c (kdvSingleSoliton α β A)` solves `IsKdVVelMovingSolution c α β` whenever
$\beta \neq 0$ and $\frac{3\alpha A}{4\beta} \ge 0$ (`main.tex:52, 72-75`). -/
theorem isKdVVelMovingSolution_kdvSingleSoliton {c α β A : ℝ} (hβ : β ≠ 0)
    (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVVelMovingSolution c α β (toMovingFrameVel c (kdvSingleSoliton α β A)) :=
  (isKdVVelMovingSolution_toMovingFrameVel_iff
    (differentiable_travellingWave_uncurry A (kdvSolitonB α β A) (kdvSolitonVel α A) 0
      hasDerivAt_sech_sq)).2 (isKdVSolution_kdvSingleSoliton hβ hB)

/-- The inverted KdV single-soliton wave in a constant-velocity moving frame
`toMovingFrameVel c (kdvSingleSoliton (-α) β (-A))` solves `IsKdVVelMovingSolution c (-α) β`
whenever $\beta \neq 0$ and $\frac{3\alpha A}{4\beta} \ge 0$ (`main.tex:52, 97-98`). -/
theorem isKdVVelMovingSolution_kdvSingleSoliton_neg {c α β A : ℝ} (hβ : β ≠ 0)
    (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVVelMovingSolution c (-α) β (toMovingFrameVel c (kdvSingleSoliton (-α) β (-A))) :=
  kdvSingleSoliton_neg α β A ▸ toMovingFrameVel_invertWave c (kdvSingleSoliton α β A) ▸
    isKdVVelMovingSolution_invertWave (isKdVVelMovingSolution_kdvSingleSoliton hβ hB)

/-- For $A \neq 0$ and $\frac{3\alpha A}{4\beta} > 0$, `kdvSingleSoliton α β A` is non-constant in
space at every time $t$. -/
theorem kdvSingleSoliton_nonconstant {α β A : ℝ} (hA : A ≠ 0)
    (hB : 0 < (3 * α / (4 * β)) * A) (t : ℝ) :
    kdvSingleSoliton α β A (kdvSolitonVel α A * t) t ≠
      kdvSingleSoliton α β A (kdvSolitonVel α A * t + 1 / kdvSolitonB α β A) t := by
  have hBne : kdvSolitonB α β A ≠ 0 := (Real.sqrt_pos.2 hB).ne'
  rw [kdvSingleSoliton_def, kdvSingleSoliton_def]
  have harg0 : kdvSolitonB α β A * (kdvSolitonVel α A * t - kdvSolitonVel α A * t) = 0 := by ring
  have harg1 : kdvSolitonB α β A *
      (kdvSolitonVel α A * t + 1 / kdvSolitonB α β A - kdvSolitonVel α A * t) = 1 := by
    field_simp [hBne]; ring
  rw [harg0, harg1, Real.sech_zero, one_pow, mul_one]
  intro hEq
  have hsech1 : Real.sech 1 ^ 2 = 1 := mul_left_cancel₀ hA (by linarith)
  have hcosh1 : (1 : ℝ) < Real.cosh 1 := by
    have hsh2 : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.2 one_ne_zero)
    nlinarith [Real.cosh_sq_sub_sinh_sq 1, Real.cosh_pos 1]
  have hlt : Real.sech 1 ^ 2 < 1 := by
    rw [Real.sech_def, inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  linarith

/-! ### Source typographical counterexamples -/

private lemma spaceIteratedDeriv_three_sech_sq_two_div_B_neg {B : ℝ} (hBpos : 0 < B) (v : ℝ) :
    spaceIteratedDeriv 3 (fun x t ↦ Real.sech (B * (x - v * t)) ^ 2) (2 / B) 0 < 0 := by
  let f : ℝ → ℝ → ℝ := fun x t ↦ Real.sech (B * (x - v * t)) ^ 2
  have hf_tw : f = travellingWave 1 B v 0 (fun θ ↦ Real.sech θ ^ 2) := by ext x t; simp [f]
  have harg : B * (2 / B - v * 0) = 2 := by field_simp [hBpos.ne']; ring
  have hf3 : spaceIteratedDeriv 3 f (2 / B) 0 =
      B ^ 3 * ((4 - 12 * Real.sech 2 ^ 2) * (-2 * Real.sinh 2 * (Real.cosh 2)⁻¹ ^ 3)) := by
    rw [hf_tw, spaceIteratedDeriv_three_travellingWave 1 B v 0 hasDerivAt_sech_sq
      hasDerivAt_sech_sq_deriv1 hasDerivAt_sech_sq_deriv2 (2 / B) 0, harg, one_mul]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hcosh2 : (2 : ℝ) < Real.cosh 2 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-2)]
  have hsech2_lt : Real.sech 2 ^ 2 < 1 / 3 := by
    rw [Real.sech_def, inv_pow, one_div]
    exact (inv_lt_inv₀ (by nlinarith) (by norm_num)).2 (by nlinarith)
  rw [hf3]
  have hsh2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.2 (by norm_num)
  have hch2_inv : 0 < (Real.cosh 2)⁻¹ ^ 3 := pow_pos (inv_pos.2 (Real.cosh_pos 2)) 3
  have hpos : 0 < B ^ 3 * (4 - 12 * Real.sech 2 ^ 2) * (Real.sinh 2 * (Real.cosh 2)⁻¹ ^ 3) :=
    mul_pos (mul_pos (pow_pos hBpos 3) (by linarith)) (mul_pos hsh2 hch2_inv)
  nlinarith

/-- Source-note counterexample for `` and `` (`main.tex:93-101`):
on the genuine positive-amplitude KdV single-soliton solution $u = A f$ with
$f(x, t) = \mathrm{sech}^2(B(x - v t))$ satisfying $\alpha > 0$, $\beta > 0$, $A > 0$, $A \neq 1$,
omitting the factor $A$ on $\frac{1}{6}\beta f_{xxx}$ yields a nonzero residual at $(2 / B, 0)$. -/
theorem kdvOK_displayed_without_amp_factor_counterexample {α β A : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hApos : 0 < A) (hAne1 : A ≠ 1) :
    let B := kdvSolitonB α β A
    let v := kdvSolitonVel α A
    let f : ℝ → ℝ → ℝ := fun x t ↦ Real.sech (B * (x - v * t)) ^ 2
    IsKdVSolution α β (fun x t ↦ A * f x t) ∧
      A * timeDeriv f (2 / B) 0 + A * spaceDeriv f (2 / B) 0 +
        (3 / 2) * α * A ^ 2 * f (2 / B) 0 * spaceDeriv f (2 / B) 0 +
        (1 / 6) * β * spaceIteratedDeriv 3 f (2 / B) 0 ≠ 0 := by
  intro B v f
  have hB : 0 < (3 * α / (4 * β)) * A := by positivity
  have hBpos : 0 < B := Real.sqrt_pos.2 hB
  have hu_eq : (fun x t ↦ A * f x t) = kdvSingleSoliton α β A := by
    ext x t; simp [f, B, v, kdvSingleSoliton_def]
  have hsol : IsKdVSolution α β (fun x t ↦ A * f x t) :=
    hu_eq ▸ isKdVSolution_kdvSingleSoliton hβ.ne' hB.le
  refine ⟨hsol, fun hdisp ↦ ?_⟩
  have hres := (isKdVSolution_iff.1 hsol).2.2 (2 / B) 0
  rw [kdvResidual_smul] at hres
  have hdiff : (1 / 6) * β * (A - 1) * spaceIteratedDeriv 3 f (2 / B) 0 = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') (sub_ne_zero.2 hAne1))
    (spaceIteratedDeriv_three_sech_sq_two_div_B_neg hBpos v).ne hdiff

/-- Source-note counterexample for `` (`main.tex:100-101`): on the genuine
positive-amplitude KdV single-soliton solution $u = A f$ with
$f(x, t) = \mathrm{sech}^2(B(x - v t))$ satisfying $\alpha > 0$, $\beta > 0$, $A > 0$,
substituting $u' = -A f$ into the $(-\alpha)$-KdV equation without the factor $-A$ on
$\frac{1}{6}\beta f_{xxx}$ differs from the displayed negated residual by
$\frac{1}{3}\beta f_{xxx} \neq 0$ at $(2 / B, 0)$. -/
theorem kdvOK_neg_displayed_without_amp_factor_counterexample {α β A : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hApos : 0 < A) :
    let B := kdvSolitonB α β A
    let v := kdvSolitonVel α A
    let f : ℝ → ℝ → ℝ := fun x t ↦ Real.sech (B * (x - v * t)) ^ 2
    IsKdVSolution α β (fun x t ↦ A * f x t) ∧
      -A * timeDeriv f (2 / B) 0 - A * spaceDeriv f (2 / B) 0 +
          (3 / 2) * (-α) * (-A) ^ 2 * f (2 / B) 0 * spaceDeriv f (2 / B) 0 +
          (1 / 6) * β * spaceIteratedDeriv 3 f (2 / B) 0 ≠
        -(A * timeDeriv f (2 / B) 0 + A * spaceDeriv f (2 / B) 0 +
            (3 / 2) * α * A ^ 2 * f (2 / B) 0 * spaceDeriv f (2 / B) 0 +
            (1 / 6) * β * spaceIteratedDeriv 3 f (2 / B) 0) := by
  intro B v f
  have hB : 0 < (3 * α / (4 * β)) * A := by positivity
  have hBpos : 0 < B := Real.sqrt_pos.2 hB
  have hu_eq : (fun x t ↦ A * f x t) = kdvSingleSoliton α β A := by
    ext x t; simp [f, B, v, kdvSingleSoliton_def]
  refine ⟨hu_eq ▸ isKdVSolution_kdvSingleSoliton hβ.ne' hB.le, fun heq ↦ ?_⟩
  have hdiff : (1 / 3) * β * spaceIteratedDeriv 3 f (2 / B) 0 = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne')
    (spaceIteratedDeriv_three_sech_sq_two_div_B_neg hBpos v).ne hdiff

/-- Source-note characterization for `main.tex:145`: for any KdV solution $u$ with parameter
$\alpha$, the residual of $u' = -u$ with the un-negated parameter $\alpha' = \alpha$ equals
$3\alpha u u_x$. -/
theorem kdvResidual_invertWave_same_alpha {α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsKdVSolution α β u) (x t : ℝ) :
    kdvResidual α β (invertWave u) x t = 3 * α * u x t * spaceDeriv u x t := by
  have h0 : kdvResidual α β u x t = 0 := (isKdVSolution_iff.1 hsol).2.2 x t
  simp only [kdvResidual_def, timeDeriv_invertWave, spaceDeriv_invertWave,
    spaceIteratedDeriv_invertWave, invertWave_apply] at h0 ⊢
  linarith

/-- Source-note counterexample for `main.tex:145`: for any $\alpha > 0$, $\beta > 0$, $A > 0$,
the single soliton $u$ solves KdV with $\alpha$, $-u$ solves KdV with $-\alpha$, and $-u$ fails to
solve KdV with the un-negated parameter $\alpha' = \alpha$. -/
theorem not_isKdVSolution_invertWave_same_alpha {α β A : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) :
    IsKdVSolution α β (kdvSingleSoliton α β A) ∧
      IsKdVSolution (-α) β (invertWave (kdvSingleSoliton α β A)) ∧
      ¬ IsKdVSolution α β (invertWave (kdvSingleSoliton α β A)) := by
  have hB : 0 < (3 * α / (4 * β)) * A := by positivity
  have hsol : IsKdVSolution α β (kdvSingleSoliton α β A) :=
    isKdVSolution_kdvSingleSoliton hβ.ne' hB.le
  refine ⟨hsol, isKdVSolution_invertWave hsol, fun hsame ↦ ?_⟩
  have hBpos : 0 < kdvSolitonB α β A := Real.sqrt_pos.2 hB
  let x₀ : ℝ := 1 / kdvSolitonB α β A
  have hsame' := (isKdVSolution_iff.1 hsame).2.2 x₀ 0
  rw [kdvResidual_invertWave_same_alpha hsol x₀ 0] at hsame'
  have harg : kdvSolitonB α β A * (x₀ - kdvSolitonVel α A * 0) = 1 := by
    dsimp [x₀]; field_simp [hBpos.ne']; ring
  have hu_pos : 0 < kdvSingleSoliton α β A x₀ 0 := by
    rw [kdvSingleSoliton_def, harg]; exact mul_pos hA (sq_pos_of_pos (Real.sech_pos 1))
  have hux_neg : spaceDeriv (kdvSingleSoliton α β A) x₀ 0 < 0 := by
    unfold kdvSingleSoliton
    rw [spaceDeriv_travellingWave A (kdvSolitonB α β A) (kdvSolitonVel α A) 0
      hasDerivAt_sech_sq x₀ 0, harg]
    have hsh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 zero_lt_one
    have hch1 : 0 < (Real.cosh 1)⁻¹ ^ 3 := pow_pos (inv_pos.2 (Real.cosh_pos 1)) 3
    nlinarith [mul_pos (mul_pos hA hBpos) (mul_pos hsh1 hch1)]
  linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 3 * α * kdvSingleSoliton α β A x₀ 0) hux_neg]

end Papers.arxiv_2107_14237
