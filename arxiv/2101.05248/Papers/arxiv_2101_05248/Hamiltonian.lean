module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/


public import Papers.arxiv_2101_05248.Stability.Lyapunov

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Appendix C.2.2: Modified Hamiltonian Gradient Descent (`\label{th:hamiltonian:main}`)

Formalizes Modified Hamiltonian Gradient Descent for hidden bilinear games
`L(θ, φ) = (f θ - p) * (g φ - q)` from Appendix C.2.2 (`appendix/convex.tex:307-404`,
`contents/theorems/th_hamiltonian.tex`) of Flokas, Vlatakis-Gkaragkounis, and Piliouras
(`arXiv:2101.05248v1`):

* **Bilinear payoff and modified HGD vector field (`\label{eq:hamiltonian}`)**:
  `hamBilinearPayoff`, `modifiedHGDMinVec`, `modifiedHGDMaxVec`, `modifiedHGDVec`,
  `modifiedHGDMinVec_eq`, `modifiedHGDMaxVec_eq`, `contDiff_modifiedHGDVec`,
  `locallyLipschitz_modifiedHGDVec`.
* **Reparametrization and Lyapunov convergence (`\label{th:hamiltonian:main}`)**:
  `transformedHGDVec`, `hamiltonianLyapunov`, `hamiltonianLyapunovFDeriv`,
  `theorem_hamiltonian_reparametrization`,
  `existsUnique_globalForwardODESol_modifiedHGDVec`, `th_hamiltonian_main`.

## Source correspondence

Anchored to `arXiv:2101.05248v1` (`appendix/convex.tex:307-404`,
`contents/theorems/th_hamiltonian.tex`, `\label{eq:hamiltonian}`,
`\label{th:hamiltonian:main}`).

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2101_05248

/-! ### 1. Modified Hamiltonian Gradient Descent (`\label{th:hamiltonian:main}`) -/

section ModifiedHGD

/-- Hidden 2×2 bilinear payoff `L(θ, φ) = (f θ - p) * (g φ - q)`
(`appendix/convex.tex:315`). -/
def hamBilinearPayoff {E₁ E₂ : Type*} (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ) (θ : E₁) (φ : E₂) :
    ℝ :=
  (f θ - p) * (g φ - q)

/-- Defining equality for `hamBilinearPayoff`. -/
theorem hamBilinearPayoff_def {E₁ E₂ : Type*} (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ)
    (θ : E₁) (φ : E₂) : hamBilinearPayoff f g p q θ φ = (f θ - p) * (g φ - q) := by
  unfold hamBilinearPayoff; rfl

@[simp, grind =]
theorem hamBilinearPayoff_apply {E₁ E₂ : Type*} (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ)
    (θ : E₁) (φ : E₂) : hamBilinearPayoff f g p q θ φ = (f θ - p) * (g φ - q) := by
  unfold hamBilinearPayoff; rfl

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Modified HGD minimizing-player vector field
`-(1/2) • ∇_θ ‖∇_φ hamBilinearPayoff f g p q θ φ‖²` (`\label{eq:hamiltonian}`). -/
noncomputable def modifiedHGDMinVec (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ)
    (θ : E₁) (φ : E₂) : E₁ :=
  -(1 / 2 : ℝ) •
    gradient (fun θ' ↦ ‖gradient (fun φ' ↦ hamBilinearPayoff f g p q θ' φ') φ‖ ^ 2) θ

/-- Defining equality for `modifiedHGDMinVec`. -/
theorem modifiedHGDMinVec_def (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ) (θ : E₁) (φ : E₂) :
    modifiedHGDMinVec f g p q θ φ = -(1 / 2 : ℝ) •
      gradient (fun θ' ↦ ‖gradient (fun φ' ↦ hamBilinearPayoff f g p q θ' φ') φ‖ ^ 2) θ := by
  unfold modifiedHGDMinVec; rfl

@[simp, grind =]
theorem modifiedHGDMinVec_apply (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ) (θ : E₁) (φ : E₂) :
    modifiedHGDMinVec f g p q θ φ = -(1 / 2 : ℝ) •
      gradient (fun θ' ↦ ‖gradient (fun φ' ↦ hamBilinearPayoff f g p q θ' φ') φ‖ ^ 2) θ := by
  unfold modifiedHGDMinVec; rfl

/-- Modified HGD maximizing-player vector field
`-(1/2) • ∇_φ ‖∇_θ hamBilinearPayoff f g p q θ φ‖²` (`\label{eq:hamiltonian}`). -/
noncomputable def modifiedHGDMaxVec (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ)
    (θ : E₁) (φ : E₂) : E₂ :=
  -(1 / 2 : ℝ) •
    gradient (fun φ' ↦ ‖gradient (fun θ' ↦ hamBilinearPayoff f g p q θ' φ') θ‖ ^ 2) φ

/-- Defining equality for `modifiedHGDMaxVec`. -/
theorem modifiedHGDMaxVec_def (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ) (θ : E₁) (φ : E₂) :
    modifiedHGDMaxVec f g p q θ φ = -(1 / 2 : ℝ) •
      gradient (fun φ' ↦ ‖gradient (fun θ' ↦ hamBilinearPayoff f g p q θ' φ') θ‖ ^ 2) φ := by
  unfold modifiedHGDMaxVec; rfl

@[simp, grind =]
theorem modifiedHGDMaxVec_apply (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ) (θ : E₁) (φ : E₂) :
    modifiedHGDMaxVec f g p q θ φ = -(1 / 2 : ℝ) •
      gradient (fun φ' ↦ ‖gradient (fun θ' ↦ hamBilinearPayoff f g p q θ' φ') θ‖ ^ 2) φ := by
  unfold modifiedHGDMaxVec; rfl

/-- Joint modified HGD vector field on `E₁ × E₂` (`\label{eq:hamiltonian}`). -/
noncomputable def modifiedHGDVec (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ)
    (θφ : E₁ × E₂) : E₁ × E₂ :=
  (modifiedHGDMinVec f g p q θφ.1 θφ.2, modifiedHGDMaxVec f g p q θφ.1 θφ.2)

/-- Defining equality for `modifiedHGDVec`. -/
theorem modifiedHGDVec_def (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ) (θφ : E₁ × E₂) :
    modifiedHGDVec f g p q θφ =
      (modifiedHGDMinVec f g p q θφ.1 θφ.2, modifiedHGDMaxVec f g p q θφ.1 θφ.2) := by
  unfold modifiedHGDVec; rfl

@[simp, grind =]
theorem modifiedHGDVec_apply (f : E₁ → ℝ) (g : E₂ → ℝ) (p q : ℝ) (θφ : E₁ × E₂) :
    modifiedHGDVec f g p q θφ =
      (modifiedHGDMinVec f g p q θφ.1 θφ.2, modifiedHGDMaxVec f g p q θφ.1 θφ.2) := by
  unfold modifiedHGDVec; rfl

private lemma gradient_const_mul_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} (c q : ℝ) (x : E) (hh : DifferentiableAt ℝ h x) :
    gradient (fun y ↦ c * (h y - q)) x = c • gradient h x := by
  rw [show (fun y ↦ c * (h y - q)) = c • (fun y ↦ h y - q) from rfl,
    TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    (hasGradientAt_iff_hasFDerivAt.mpr (hh.hasGradientAt.hasFDerivAt.sub_const q)).gradient]

private lemma gradient_sub_mul_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} (p c : ℝ) (x : E) (hh : DifferentiableAt ℝ h x) :
    gradient (fun y ↦ (h y - p) * c) x = c • gradient h x := by
  rw [show (fun y ↦ (h y - p) * c) = fun y ↦ c * (h y - p) from funext fun y ↦ mul_comm _ _]
  exact gradient_const_mul_sub c p x hh

/-- Exact algebraic formula for `modifiedHGDMinVec` (`appendix/convex.tex:357-358`):
`modifiedHGDMinVec f g p q θ φ = -(‖gradient g φ‖ ^ 2 * (f θ - p)) • gradient f θ`. -/
theorem modifiedHGDMinVec_eq {f : E₁ → ℝ} {g : E₂ → ℝ} (p q : ℝ) {θ : E₁} {φ : E₂}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g φ) :
    modifiedHGDMinVec f g p q θ φ = -(‖gradient g φ‖ ^ 2 * (f θ - p)) • gradient f θ := by
  have hinner : (fun θ' ↦ ‖gradient (fun φ' ↦ hamBilinearPayoff f g p q θ' φ') φ‖ ^ 2) =
      ‖gradient g φ‖ ^ 2 • (fun θ' ↦ (f θ' - p) ^ 2) := by
    ext θ'; simp only [hamBilinearPayoff_apply, Pi.smul_apply, smul_eq_mul]
    rw [gradient_const_mul_sub (f θ' - p) q φ hg, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_comm]
  have hcomp : HasGradientAt (fun θ' ↦ (f θ' - p) ^ 2) ((2 * (f θ - p)) • gradient f θ) θ :=
    ((((hasDerivAt_id' (f θ)).sub_const p).pow 2).congr_deriv (by ring)).comp_hasGradientAt
      hf.hasGradientAt
  rw [modifiedHGDMinVec_apply, hinner, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial, hcomp.gradient, smul_smul, smul_smul]
  congr 1; ring

/-- Exact algebraic formula for `modifiedHGDMaxVec` (`appendix/convex.tex:359-360`):
`modifiedHGDMaxVec f g p q θ φ = -(‖gradient f θ‖ ^ 2 * (g φ - q)) • gradient g φ`. -/
theorem modifiedHGDMaxVec_eq {f : E₁ → ℝ} {g : E₂ → ℝ} (p q : ℝ) {θ : E₁} {φ : E₂}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g φ) :
    modifiedHGDMaxVec f g p q θ φ = -(‖gradient f θ‖ ^ 2 * (g φ - q)) • gradient g φ := by
  have hinner : (fun φ' ↦ ‖gradient (fun θ' ↦ hamBilinearPayoff f g p q θ' φ') θ‖ ^ 2) =
      ‖gradient f θ‖ ^ 2 • (fun φ' ↦ (g φ' - q) ^ 2) := by
    ext φ'; simp only [hamBilinearPayoff_apply, Pi.smul_apply, smul_eq_mul]
    rw [gradient_sub_mul_const p (g φ' - q) θ hf, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_comm]
  have hcomp : HasGradientAt (fun φ' ↦ (g φ' - q) ^ 2) ((2 * (g φ - q)) • gradient g φ) φ :=
    ((((hasDerivAt_id' (g φ)).sub_const q).pow 2).congr_deriv (by ring)).comp_hasGradientAt
      hg.hasGradientAt
  rw [modifiedHGDMaxVec_apply, hinner, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial, hcomp.gradient, smul_smul, smul_smul]
  congr 1; ring

/-- When `f` and `g` are `C²`, `modifiedHGDVec f g p q` is `C¹` on `E₁ × E₂`. -/
theorem contDiff_modifiedHGDVec {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p q : ℝ) :
    ContDiff ℝ 1 (modifiedHGDVec f g p q) := by
  have heq : modifiedHGDVec f g p q = fun θφ : E₁ × E₂ ↦
      (-(‖gradient g θφ.2‖ ^ 2 * (f θφ.1 - p)) • gradient f θφ.1,
       -(‖gradient f θφ.1‖ ^ 2 * (g θφ.2 - q)) • gradient g θφ.2) := by
    ext ⟨θ, φ⟩ <;> simp only [modifiedHGDVec_apply]
    · exact modifiedHGDMinVec_eq p q (hf.differentiable (by decide) θ)
        (hg.differentiable (by decide) φ)
    · exact modifiedHGDMaxVec_eq p q (hf.differentiable (by decide) θ)
        (hg.differentiable (by decide) φ)
  rw [heq]
  have hf1 : ContDiff ℝ 1 (fun z : E₁ × E₂ ↦ f z.1) := (hf.of_le (by decide)).comp contDiff_fst
  have hg1 : ContDiff ℝ 1 (fun z : E₁ × E₂ ↦ g z.2) := (hg.of_le (by decide)).comp contDiff_snd
  have hgf : ContDiff ℝ 1 (fun z : E₁ × E₂ ↦ gradient f z.1) :=
    (hf.gradient_right (m := 1) le_rfl).comp contDiff_fst
  have hgg : ContDiff ℝ 1 (fun z : E₁ × E₂ ↦ gradient g z.2) :=
    (hg.gradient_right (m := 1) le_rfl).comp contDiff_snd
  exact (((hgg.norm_sq ℝ).mul (hf1.sub contDiff_const)).neg.smul hgf).prodMk
    (((hgf.norm_sq ℝ).mul (hg1.sub contDiff_const)).neg.smul hgg)

/-- When `f` and `g` are `C²`, `modifiedHGDVec f g p q` is locally Lipschitz on `E₁ × E₂`. -/
theorem locallyLipschitz_modifiedHGDVec {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p q : ℝ) :
    LocallyLipschitz (modifiedHGDVec f g p q) :=
  (contDiff_modifiedHGDVec hf hg p q).locallyLipschitz

/-- Transformed operator-space vector field for modified HGD (`appendix/convex.tex:364-366`). -/
noncomputable def transformedHGDVec (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) (uv : ℝ × ℝ) : ℝ × ℝ :=
  (-(‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 *
      ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 * (uv.1 - p)),
   -(‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 *
      ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 * (uv.2 - q)))

/-- Defining equality for `transformedHGDVec`. -/
theorem transformedHGDVec_def (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) (uv : ℝ × ℝ) :
    transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q uv =
      (-(‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 *
          ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 * (uv.1 - p)),
       -(‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 *
          ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 * (uv.2 - q))) := by
  unfold transformedHGDVec; rfl

@[simp, grind =]
theorem transformedHGDVec_apply (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) (uv : ℝ × ℝ) :
    transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q uv =
      (-(‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 *
          ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 * (uv.1 - p)),
       -(‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 *
          ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 * (uv.2 - q))) := by
  unfold transformedHGDVec; rfl

/-- Regularity of `transformedHGDVec` on the open product domain
`gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀`. -/
theorem contDiffOn_transformedHGDVec {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) :
    ContDiffOn ℝ 1 (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q)
      (gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀) := by
  let D := gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀
  have hrep1 : ContDiffOn ℝ 1 (fun uv : ℝ × ℝ ↦ reparamMap f hfFlow θ₀ uv.1) D :=
    (contDiffOn_reparamMap hf hfFlow θ₀).comp contDiff_fst.contDiffOn fun _ huv ↦ huv.1
  have hrep2 : ContDiffOn ℝ 1 (fun uv : ℝ × ℝ ↦ reparamMap g hgFlow φ₀ uv.2) D :=
    (contDiffOn_reparamMap hg hgFlow φ₀).comp contDiff_snd.contDiffOn fun _ huv ↦ huv.2
  have hn1 : ContDiffOn ℝ 1
      (fun uv : ℝ × ℝ ↦ ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2) D :=
    (contDiff_norm_sq ℝ).comp_contDiffOn ((hf.gradient_right (m := 1) le_rfl).comp_contDiffOn hrep1)
  have hn2 : ContDiffOn ℝ 1
      (fun uv : ℝ × ℝ ↦ ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2) D :=
    (contDiff_norm_sq ℝ).comp_contDiffOn ((hg.gradient_right (m := 1) le_rfl).comp_contDiffOn hrep2)
  exact (((hn1.mul hn2).mul (contDiff_fst.sub contDiff_const).contDiffOn).neg).prodMk
    (((hn2.mul hn1).mul (contDiff_snd.sub contDiff_const).contDiffOn).neg)

/-- **Hamiltonian Reparametrization Theorem**: every forward `[0, ∞)` solution `(θ, φ)` of
`modifiedHGDVec f g p q` from `(θ₀, φ₀)` stays in `gradFlowRange f ×ˢ gradFlowRange g`, recovers
`(θ, φ)` via `reparamMap`, and induces a global forward solution `t ↦ (f (θ t), g (φ t))` of
`transformedHGDVec`. -/
theorem theorem_hamiltonian_reparametrization {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    {θ₀ : E₁} {φ₀ : E₂} {p q : ℝ} {θ : ℝ → E₁} {φ : ℝ → E₂}
    (hsol : ODE.IsGlobalForwardODESol (modifiedHGDVec f g p q) Set.univ (θ₀, φ₀)
      (fun t ↦ (θ t, φ t))) :
    (∀ t ∈ Set.Ici (0 : ℝ),
      (f (θ t), g (φ t)) ∈ gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), reparamMap f hfFlow θ₀ (f (θ t)) = θ t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), reparamMap g hgFlow φ₀ (g (φ t)) = φ t) ∧
    ODE.IsGlobalForwardODESol (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q)
      (gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀) (f θ₀, g φ₀)
      (fun t ↦ (f (θ t), g (φ t))) := by
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := fun x ↦ hf.differentiable (by decide) x
  have hg_diff : ∀ y, DifferentiableAt ℝ g y := fun y ↦ hg.differentiable (by decide) y
  have hθ0 : θ 0 = θ₀ := congrArg Prod.fst hsol.apply_zero
  have hφ0 : φ 0 = φ₀ := congrArg Prod.snd hsol.apply_zero
  have hcont_θ : ContinuousOn θ (Set.Ici 0) := continuous_fst.comp_continuousOn hsol.continuousOn
  have hcont_φ : ContinuousOn φ (Set.Ici 0) := continuous_snd.comp_continuousOn hsol.continuousOn
  have hmin_eq : ∀ t ∈ Set.Ici (0 : ℝ), ∃ s, θ t = gradFlow f hfFlow θ₀ s := by
    let h₁ : ℝ → ℝ := fun s ↦ -(‖gradient g (φ s)‖ ^ 2 * (f (θ s) - p))
    have hh₁ : ContinuousOn h₁ (Set.Ici 0) :=
      (((hg.continuous_gradient (by decide)).comp_continuousOn hcont_φ).norm.pow 2 |>.mul
        ((hf.continuous.comp_continuousOn hcont_θ).sub continuousOn_const)).neg
    obtain ⟨-, -, huniq⟩ := lemma_reparametrization_local hf ordConnected_Ici le_rfl hh₁
      (gradFlow_zero f hfFlow θ₀) (fun u _ ↦ hasDerivAt_gradFlow f hfFlow θ₀ u)
      (fun _ _ ↦ mem_univ _)
    intro t ht; refine ⟨_, huniq θ hθ0 (fun s hs ↦ ?_) ht⟩
    refine ((ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt s
      (hsol.hasDerivWithinAt hs)).congr_deriv ?_
    exact modifiedHGDMinVec_eq p q (hf_diff (θ s)) (hg_diff (φ s))
  have hmax_eq : ∀ t ∈ Set.Ici (0 : ℝ), ∃ s, φ t = gradFlow g hgFlow φ₀ s := by
    let h₂ : ℝ → ℝ := fun s ↦ -(‖gradient f (θ s)‖ ^ 2 * (g (φ s) - q))
    have hh₂ : ContinuousOn h₂ (Set.Ici 0) :=
      (((hf.continuous_gradient (by decide)).comp_continuousOn hcont_θ).norm.pow 2 |>.mul
        ((hg.continuous.comp_continuousOn hcont_φ).sub continuousOn_const)).neg
    obtain ⟨-, -, huniq⟩ := lemma_reparametrization_local hg ordConnected_Ici le_rfl hh₂
      (gradFlow_zero g hgFlow φ₀) (fun u _ ↦ hasDerivAt_gradFlow g hgFlow φ₀ u)
      (fun _ _ ↦ mem_univ _)
    intro t ht; refine ⟨_, huniq φ hφ0 (fun s hs ↦ ?_) ht⟩
    refine ((ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt s
      (hsol.hasDerivWithinAt hs)).congr_deriv ?_
    exact modifiedHGDMaxVec_eq p q (hf_diff (θ s)) (hg_diff (φ s))
  have hmem : ∀ t ∈ Set.Ici (0 : ℝ),
      (f (θ t), g (φ t)) ∈ gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀ := fun t ht ↦
    ⟨let ⟨s, hs⟩ := hmin_eq t ht; ⟨s, congrArg f hs.symm⟩,
     let ⟨s, hs⟩ := hmax_eq t ht; ⟨s, congrArg g hs.symm⟩⟩
  have hrec_f : ∀ t ∈ Set.Ici (0 : ℝ), reparamMap f hfFlow θ₀ (f (θ t)) = θ t := fun t ht ↦ by
    obtain ⟨_, hs⟩ := hmin_eq t ht; rw [hs, reparamMap_apply_eval hf hfFlow θ₀]
  have hrec_g : ∀ t ∈ Set.Ici (0 : ℝ), reparamMap g hgFlow φ₀ (g (φ t)) = φ t := fun t ht ↦ by
    obtain ⟨_, hs⟩ := hmax_eq t ht; rw [hs, reparamMap_apply_eval hg hgFlow φ₀]
  refine ⟨hmem, hrec_f, hrec_g, by simp [hθ0, hφ0], hmem, fun t ht ↦ ?_⟩
  have hdu := (hf_diff (θ t)).hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t
    ((ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt t
      (hsol.hasDerivWithinAt ht))
  have hdv := (hg_diff (φ t)).hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t
    ((ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt t
      (hsol.hasDerivWithinAt ht))
  refine (hdu.prodMk hdv).congr_deriv ?_; ext
  · change ⟪gradient f (θ t), modifiedHGDMinVec f g p q (θ t) (φ t)⟫_ℝ = _
    rw [modifiedHGDMinVec_eq p q (hf_diff (θ t)) (hg_diff (φ t)), inner_smul_right,
      real_inner_self_eq_norm_sq, transformedHGDVec_apply, hrec_f t ht, hrec_g t ht]; ring
  · change ⟪gradient g (φ t), modifiedHGDMaxVec f g p q (θ t) (φ t)⟫_ℝ = _
    rw [modifiedHGDMaxVec_eq p q (hf_diff (θ t)) (hg_diff (φ t)), inner_smul_right,
      real_inner_self_eq_norm_sq, transformedHGDVec_apply, hrec_f t ht, hrec_g t ht]; ring

/-- Integral Lyapunov potential `H(u, v)` for modified HGD (`appendix/convex.tex:370`). -/
noncomputable def hamiltonianLyapunov (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) (uv : ℝ × ℝ) : ℝ :=
  hccLyapunovCoord f hfFlow θ₀ p uv.1 + hccLyapunovCoord g hgFlow φ₀ q uv.2

/-- Defining equality for `hamiltonianLyapunov`. -/
theorem hamiltonianLyapunov_def (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) (uv : ℝ × ℝ) :
    hamiltonianLyapunov f g hfFlow hgFlow θ₀ φ₀ p q uv =
      hccLyapunovCoord f hfFlow θ₀ p uv.1 + hccLyapunovCoord g hgFlow φ₀ q uv.2 := by
  unfold hamiltonianLyapunov; rfl

@[simp, grind =]
theorem hamiltonianLyapunov_self (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) :
    hamiltonianLyapunov f g hfFlow hgFlow θ₀ φ₀ p q (p, q) = 0 := by
  simp [hamiltonianLyapunov_def]

/-- Explicit Fréchet derivative of `hamiltonianLyapunov`. -/
noncomputable def hamiltonianLyapunovFDeriv (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) (uv : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ((uv.1 - p) / ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((uv.2 - q) / ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2) •
      (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp, grind =]
theorem hamiltonianLyapunovFDeriv_apply (f : E₁ → ℝ) (g : E₂ → ℝ)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    (θ₀ : E₁) (φ₀ : E₂) (p q : ℝ) (uv w : ℝ × ℝ) :
    hamiltonianLyapunovFDeriv f g hfFlow hgFlow θ₀ φ₀ p q uv w =
      ((uv.1 - p) / ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2) * w.1 +
        ((uv.2 - q) / ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2) * w.2 := by
  simp [hamiltonianLyapunovFDeriv]

/-- Fréchet derivative of `hamiltonianLyapunov` on `gradFlowRange f ×ˢ gradFlowRange g`. -/
theorem hasFDerivAt_hamiltonianLyapunov {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    {θ₀ : E₁} {φ₀ : E₂} (hne_f : gradient f θ₀ ≠ 0) (hne_g : gradient g φ₀ ≠ 0)
    {p q : ℝ} (hp : p ∈ gradFlowRange f hfFlow θ₀) (hq : q ∈ gradFlowRange g hgFlow φ₀)
    {uv : ℝ × ℝ} (huv : uv ∈ gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀) :
    HasFDerivAt (hamiltonianLyapunov f g hfFlow hgFlow θ₀ φ₀ p q)
      (hamiltonianLyapunovFDeriv f g hfFlow hgFlow θ₀ φ₀ p q uv) uv := by
  have hd1 := ((hasDerivAt_hccLyapunovCoord hf hfFlow hne_f hp huv.1).hasFDerivAt).comp uv
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hd2 := ((hasDerivAt_hccLyapunovCoord hg hgFlow hne_g hq huv.2).hasFDerivAt).comp uv
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  refine (hd1.add hd2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [hamiltonianLyapunovFDeriv_apply, mul_comm]

/-- Exact directional derivative of `hamiltonianLyapunov` along `transformedHGDVec`
(`appendix/convex.tex:374-379`). -/
theorem hamiltonianLyapunovFDeriv_transformedHGDVec {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    {θ₀ : E₁} {φ₀ : E₂} (hne_f : gradient f θ₀ ≠ 0) (hne_g : gradient g φ₀ ≠ 0)
    (p q : ℝ) (uv : ℝ × ℝ) :
    hamiltonianLyapunovFDeriv f g hfFlow hgFlow θ₀ φ₀ p q uv
        (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q uv) =
      -((uv.1 - p) ^ 2 * ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2) -
        (uv.2 - q) ^ 2 * ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 := by
  have hn1 := norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hf hfFlow hne_f uv.1)
  have hn2 := norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hg hgFlow hne_g uv.2)
  rw [hamiltonianLyapunovFDeriv_apply, transformedHGDVec_apply]; field_simp [hn1, hn2]; ring

/-- Nonpositivity and zero-locus characterization of `H'` along `transformedHGDVec`:
`H'(uv)(v(uv)) ≤ 0`, and `H'(uv)(v(uv)) = 0 ↔ uv = (p, q)`. -/
theorem hamiltonianLyapunovFDeriv_transformedHGDVec_nonpos {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    {θ₀ : E₁} {φ₀ : E₂} (hne_f : gradient f θ₀ ≠ 0) (hne_g : gradient g φ₀ ≠ 0)
    (p q : ℝ) (uv : ℝ × ℝ) :
    hamiltonianLyapunovFDeriv f g hfFlow hgFlow θ₀ φ₀ p q uv
      (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q uv) ≤ 0 := by
  rw [hamiltonianLyapunovFDeriv_transformedHGDVec hf hg hfFlow hgFlow hne_f hne_g p q uv]
  have h1 : 0 ≤ (uv.1 - p) ^ 2 * ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 := by positivity
  have h2 : 0 ≤ (uv.2 - q) ^ 2 * ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 := by positivity
  linarith

theorem hamiltonianLyapunovFDeriv_transformedHGDVec_eq_zero_iff {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    {θ₀ : E₁} {φ₀ : E₂} (hne_f : gradient f θ₀ ≠ 0) (hne_g : gradient g φ₀ ≠ 0)
    (p q : ℝ) (uv : ℝ × ℝ) :
    hamiltonianLyapunovFDeriv f g hfFlow hgFlow θ₀ φ₀ p q uv
        (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q uv) = 0 ↔
      uv = (p, q) := by
  rw [hamiltonianLyapunovFDeriv_transformedHGDVec hf hg hfFlow hgFlow hne_f hne_g p q uv]
  have hn1 : 0 < ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (gradient_reparamMap_ne_zero hf hfFlow hne_f uv.1))
  have hn2 : 0 < ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (gradient_reparamMap_ne_zero hg hgFlow hne_g uv.2))
  constructor
  · intro h0
    have h1 : (uv.1 - p) ^ 2 * ‖gradient g (reparamMap g hgFlow φ₀ uv.2)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (uv.1 - p), sq_nonneg (uv.2 - q)]
    have h2 : (uv.2 - q) ^ 2 * ‖gradient f (reparamMap f hfFlow θ₀ uv.1)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (uv.1 - p), sq_nonneg (uv.2 - q)]
    exact Prod.ext
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right hn2.ne')))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_right hn1.ne')))
  · rintro rfl; simp

private lemma exists_closedInterval_sublevel_hccLyapunovCoord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    {p₀ : ℝ} (hp : p₀ ∈ gradFlowRange k hflow x₀) (c : ℝ) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ gradFlowRange k hflow x₀ ∧
      {z ∈ gradFlowRange k hflow x₀ | hccLyapunovCoord k hflow x₀ p₀ z ≤ c} ⊆ Set.Icc a b := by
  have hord := ordConnected_gradFlowRange hk hflow x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_gradFlowRange hk hflow hne) p₀ hp
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hIcc : Set.Icc (p₀ - δ) (p₀ + δ) ⊆ gradFlowRange k hflow x₀ := fun u hu ↦
    hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; dsimp [δ] at hu; constructor <;> linarith [hu.1, hu.2]))
  have hp_lo : p₀ - δ ∈ gradFlowRange k hflow x₀ := hIcc ⟨le_rfl, by linarith⟩
  have hp_hi : p₀ + δ ∈ gradFlowRange k hflow x₀ := hIcc ⟨by linarith, le_rfl⟩
  let C : ℝ := max c 0
  let T_lo : ℝ := gradFlowTime k hflow x₀ (p₀ - δ) - C / δ
  let T_hi : ℝ := gradFlowTime k hflow x₀ (p₀ + δ) + C / δ
  have hdiv : 0 ≤ C / δ := div_nonneg (le_max_right c 0) hδ.le
  have hT_lt : T_lo < T_hi := by
    linarith [strictMonoOn_gradFlowTime hk hflow hne hp_lo hp_hi (by linarith : p₀ - δ < p₀ + δ)]
  refine ⟨k (gradFlow k hflow x₀ T_lo), k (gradFlow k hflow x₀ T_hi),
    (strictMono_eval_gradFlow hk hflow hne hT_lt).le, hord.out ⟨T_lo, rfl⟩ ⟨T_hi, rfl⟩,
    fun z ⟨hz, hzc⟩ ↦ ?_⟩
  have hzC : hccLyapunovCoord k hflow x₀ p₀ z ≤ C := hzc.trans (le_max_left c 0)
  have hd_diff : ∀ (s₀ p_s u : ℝ), u ∈ gradFlowRange k hflow x₀ →
      HasDerivAt (fun w ↦ hccLyapunovCoord k hflow x₀ p₀ w -
          δ * (s₀ * (gradFlowTime k hflow x₀ w - gradFlowTime k hflow x₀ p_s)))
        ((u - (p₀ + s₀ * δ)) / ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2) u := fun s₀ p_s u hu ↦ by
    have hden : ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne u))
    refine ((hasDerivAt_hccLyapunovCoord hk hflow hne hp hu).sub
      (((hasDerivAt_gradFlowTime hk hflow hne hu).sub_const
        (gradFlowTime k hflow x₀ p_s)).const_mul s₀ |>.const_mul δ)).congr_deriv ?_
    field_simp [hden]; ring
  constructor
  · rcases le_or_gt (p₀ - δ) z with hge | hlt
    · have hm := (strictMono_eval_gradFlow hk hflow hne).monotone
        (show T_lo ≤ gradFlowTime k hflow x₀ (p₀ - δ) by dsimp [T_lo]; linarith)
      rw [eval_gradFlowTime k hflow x₀ hp_lo] at hm; exact hm.trans hge
    · have hsub := hord.out hz hp_lo
      have hle := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z (p₀ - δ))
        (fun u hu ↦ (hd_diff (-1) (p₀ - δ) u (hsub hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd_diff (-1) (p₀ - δ) u (hsub (interior_subset hu))).hasDerivWithinAt)
        (fun u hu ↦ div_nonpos_of_nonpos_of_nonneg (by linarith [(interior_subset hu).2])
          (sq_nonneg _))) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      have hnn := hccLyapunovCoord_nonneg hk hflow hne hp hp_lo
      have hbd : δ * (gradFlowTime k hflow x₀ (p₀ - δ) - gradFlowTime k hflow x₀ z) ≤ C := by
        dsimp only at hle; linarith
      have hm := (strictMono_eval_gradFlow hk hflow hne).monotone
        (show T_lo ≤ gradFlowTime k hflow x₀ z by
          dsimp only [T_lo]
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hδ, mul_comm]; exact hbd)
      rwa [eval_gradFlowTime k hflow x₀ hz] at hm
  · rcases le_or_gt z (p₀ + δ) with hle | hgt
    · have hm := (strictMono_eval_gradFlow hk hflow hne).monotone
        (show gradFlowTime k hflow x₀ (p₀ + δ) ≤ T_hi by dsimp [T_hi]; linarith)
      rw [eval_gradFlowTime k hflow x₀ hp_hi] at hm; exact hle.trans hm
    · have hsub := hord.out hp_hi hz
      have hle := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (p₀ + δ) z)
        (fun u hu ↦ (hd_diff 1 (p₀ + δ) u (hsub hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd_diff 1 (p₀ + δ) u (hsub (interior_subset hu))).hasDerivWithinAt)
        (fun u hu ↦ div_nonneg (by linarith [(interior_subset hu).1]) (sq_nonneg _)))
          ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
      have hnn := hccLyapunovCoord_nonneg hk hflow hne hp hp_hi
      have hbd : δ * (gradFlowTime k hflow x₀ z - gradFlowTime k hflow x₀ (p₀ + δ)) ≤ C := by
        dsimp only at hle; linarith
      have hm := (strictMono_eval_gradFlow hk hflow hne).monotone
        (show gradFlowTime k hflow x₀ z ≤ T_hi by
          dsimp only [T_hi]; rw [← sub_le_iff_le_add', le_div_iff₀ hδ, mul_comm]; exact hbd)
      rwa [eval_gradFlowTime k hflow x₀ hz] at hm

private lemma isCompactTrapping_hamiltonianLyapunov_sublevel {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    {θ₀ : E₁} {φ₀ : E₂} (hne_f : gradient f θ₀ ≠ 0) (hne_g : gradient g φ₀ ≠ 0)
    {p q : ℝ} (hp : p ∈ gradFlowRange f hfFlow θ₀) (hq : q ∈ gradFlowRange g hgFlow φ₀)
    (c : ℝ) :
    let D := gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀
    let Ω := {uv ∈ D | hamiltonianLyapunov f g hfFlow hgFlow θ₀ φ₀ p q uv ≤ c}
    IsCompactTrapping (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q) D Ω := by
  intro D Ω
  obtain ⟨a₁, b₁, _, hsub₁, hbd₁⟩ :=
    exists_closedInterval_sublevel_hccLyapunovCoord hf hfFlow hne_f hp c
  obtain ⟨a₂, b₂, _, hsub₂, hbd₂⟩ :=
    exists_closedInterval_sublevel_hccLyapunovCoord hg hgFlow hne_g hq c
  let Box : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hBox_comp : IsCompact Box := isCompact_Icc.prod isCompact_Icc
  have hBox_sub : Box ⊆ D := Set.prod_mono hsub₁ hsub₂
  have hΩ_sub : Ω ⊆ Box := fun ⟨u, v⟩ ⟨⟨hu, hv⟩, hle⟩ ↦ by
    rw [hamiltonianLyapunov_def] at hle
    have h1 := hccLyapunovCoord_nonneg hf hfFlow hne_f hp hu
    have h2 := hccLyapunovCoord_nonneg hg hgFlow hne_g hq hv
    exact ⟨hbd₁ ⟨hu, by linarith⟩, hbd₂ ⟨hv, by linarith⟩⟩
  have hcont : ContinuousOn (hamiltonianLyapunov f g hfFlow hgFlow θ₀ φ₀ p q) Box := fun _ huv ↦
    (hasFDerivAt_hamiltonianLyapunov hf hg hfFlow hgFlow hne_f hne_g hp hq
      (hBox_sub huv)).continuousAt.continuousWithinAt
  have hΩ_eq : Ω = {uv ∈ Box | hamiltonianLyapunov f g hfFlow hgFlow θ₀ φ₀ p q uv ≤ c} :=
    Set.Subset.antisymm (fun _ huv ↦ ⟨hΩ_sub huv, huv.2⟩) (fun _ huv ↦ ⟨hBox_sub huv.1, huv.2⟩)
  exact isCompactTrapping_iff.mpr
    ⟨hBox_comp.of_isClosed_subset
      (hΩ_eq ▸ hcont.preimage_isClosed_of_isClosed hBox_comp.isClosed isClosed_Iic) hΩ_sub,
    isForwardInvariant_sublevel_of_hasFDerivAt
      (fun _ huv ↦ hasFDerivAt_hamiltonianLyapunov hf hg hfFlow hgFlow hne_f hne_g hp hq huv)
      (fun uv _ ↦
        hamiltonianLyapunovFDeriv_transformedHGDVec_nonpos hf hg hfFlow hgFlow hne_f hne_g p q uv)
      c⟩

/-- **Global Forward `[0, ∞)` Existence and Uniqueness for Modified HGD** from any safe
initialization `(θ₀, φ₀)`. -/
theorem existsUnique_globalForwardODESol_modifiedHGDVec {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    {θ₀ : E₁} {φ₀ : E₂} (hne_f : gradient f θ₀ ≠ 0) (hne_g : gradient g φ₀ ≠ 0)
    {p q : ℝ} (hp : p ∈ gradFlowRange f hfFlow θ₀) (hq : q ∈ gradFlowRange g hgFlow φ₀) :
    ∃ η : ℝ → E₁ × E₂,
      ODE.IsGlobalForwardODESol (modifiedHGDVec f g p q) Set.univ (θ₀, φ₀) η ∧
      ∀ ζ : ℝ → E₁ × E₂,
        ODE.IsGlobalForwardODESol (modifiedHGDVec f g p q) Set.univ (θ₀, φ₀) ζ →
        Set.EqOn ζ η (Set.Ici 0) := by
  let D := gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀
  have hD_open : IsOpen D :=
    (isOpen_gradFlowRange hf hfFlow hne_f).prod (isOpen_gradFlowRange hg hgFlow hne_g)
  have hv_lip : LocallyLipschitzOn D (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q) :=
    locallyLipschitzOn_of_contDiffOn_isOpen hD_open
      (contDiffOn_transformedHGDVec hf hg hfFlow hgFlow θ₀ φ₀ p q)
  have h0D : (f θ₀, g φ₀) ∈ D :=
    ⟨mem_gradFlowRange_self f hfFlow θ₀, mem_gradFlowRange_self g hgFlow φ₀⟩
  have htrap := isCompactTrapping_hamiltonianLyapunov_sublevel hf hg hfFlow hgFlow
    hne_f hne_g hp hq (hamiltonianLyapunov f g hfFlow hgFlow θ₀ φ₀ p q (f θ₀, g φ₀))
  obtain ⟨γ, hγ, -, -⟩ := htrap.existsUnique_globalForwardODESol hD_open hv_lip ⟨h0D, le_rfl⟩
  let η : ℝ → E₁ × E₂ := fun t ↦ (reparamMap f hfFlow θ₀ (γ t).1, reparamMap g hgFlow φ₀ (γ t).2)
  have hη0 : η 0 = (θ₀, φ₀) := by
    have h0 := hγ.apply_zero
    ext <;> dsimp only [η]
    · rw [congrArg Prod.fst h0]
      simpa only [gradFlow_zero] using reparamMap_apply_eval hf hfFlow θ₀ 0
    · rw [congrArg Prod.snd h0]
      simpa only [gradFlow_zero] using reparamMap_apply_eval hg hgFlow φ₀ 0
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := fun x ↦ hf.differentiable (by decide) x
  have hg_diff : ∀ y, DifferentiableAt ℝ g y := fun y ↦ hg.differentiable (by decide) y
  have hη_sol : ODE.IsGlobalForwardODESol (modifiedHGDVec f g p q) Set.univ (θ₀, φ₀) η := by
    refine ODE.isGlobalForwardODESol_iff.mpr ⟨hη0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    obtain ⟨hmem_u, hmem_v⟩ := hγ.mem_domain ht
    have hγd := hγ.hasDerivWithinAt ht
    have hrep_u := (hasDerivAt_reparamMap hf hfFlow hne_f hmem_u).scomp_hasDerivWithinAt t
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγd)
    have hrep_v := (hasDerivAt_reparamMap hg hgFlow hne_g hmem_v).scomp_hasDerivWithinAt t
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγd)
    refine (hrep_u.prodMk hrep_v).congr_deriv ?_
    have hn1 := norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hf hfFlow hne_f (γ t).1)
    have hn2 := norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hg hgFlow hne_g (γ t).2)
    ext <;> dsimp only [η]
    · rw [modifiedHGDVec_apply, modifiedHGDMinVec_eq p q (hf_diff _) (hg_diff _),
        eval_reparamMap f hfFlow θ₀ hmem_u, transformedHGDVec_apply,
        ContinuousLinearMap.coe_fst', smul_smul]
      congr 1; field_simp [hn1]
    · rw [modifiedHGDVec_apply, modifiedHGDMaxVec_eq p q (hf_diff _) (hg_diff _),
        eval_reparamMap g hgFlow φ₀ hmem_v, transformedHGDVec_apply,
        ContinuousLinearMap.coe_snd', smul_smul]
      congr 1; field_simp [hn2]
  exact ⟨η, hη_sol, fun ζ hζ ↦ ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitz_modifiedHGDVec hf hg p q).locallyLipschitzOn hζ hη_sol⟩

/-- **Modified Hamiltonian Gradient Descent Convergence Theorem (`\label{th:hamiltonian:main}`)**
(`contents/theorems/th_hamiltonian.tex`, `appendix/convex.tex:331-404`):
for any `C²` operators `f : E₁ → ℝ`, `g : E₂ → ℝ` with complete gradient flows, target `(p, q)`,
and safe initialization `(θ₀, φ₀)` (i.e. non-stationary for `f, g` with `p ∈ gradFlowRange f θ₀`
and `q ∈ gradFlowRange g φ₀`):
1. a unique global forward `[0, ∞)` solution `(θ, φ)` of modified HGD (`eq:hamiltonian`) exists,
2. every global forward solution `(θ, φ)` satisfies
   `Tendsto (fun t ↦ (f (θ t), g (φ t))) atTop (𝓝 (p, q))`. -/
theorem th_hamiltonian_main {f : E₁ → ℝ} {g : E₂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfFlow : HasCompleteGradFlow f) (hgFlow : HasCompleteGradFlow g)
    {θ₀ : E₁} {φ₀ : E₂} {p q : ℝ}
    (hne_f : gradient f θ₀ ≠ 0) (hne_g : gradient g φ₀ ≠ 0)
    (hp : p ∈ gradFlowRange f hfFlow θ₀) (hq : q ∈ gradFlowRange g hgFlow φ₀) :
    (∃ η : ℝ → E₁ × E₂,
      ODE.IsGlobalForwardODESol (modifiedHGDVec f g p q) Set.univ (θ₀, φ₀) η ∧
      ∀ ζ : ℝ → E₁ × E₂,
        ODE.IsGlobalForwardODESol (modifiedHGDVec f g p q) Set.univ (θ₀, φ₀) ζ →
        Set.EqOn ζ η (Set.Ici 0)) ∧
    ∀ θ : ℝ → E₁, ∀ φ : ℝ → E₂,
      ODE.IsGlobalForwardODESol (modifiedHGDVec f g p q) Set.univ (θ₀, φ₀) (fun t ↦ (θ t, φ t)) →
      Tendsto (fun t ↦ (f (θ t), g (φ t))) atTop (𝓝 (p, q)) := by
  refine ⟨existsUnique_globalForwardODESol_modifiedHGDVec hf hg hfFlow hgFlow hne_f hne_g hp hq,
    fun θ φ hsol ↦ ?_⟩
  obtain ⟨-, -, -, htrans⟩ := theorem_hamiltonian_reparametrization hf hg hfFlow hgFlow hsol
  let D := gradFlowRange f hfFlow θ₀ ×ˢ gradFlowRange g hgFlow φ₀
  let H := hamiltonianLyapunov f g hfFlow hgFlow θ₀ φ₀ p q
  let Ω := {uv ∈ D | H uv ≤ H (f θ₀, g φ₀)}
  have hD_open : IsOpen D :=
    (isOpen_gradFlowRange hf hfFlow hne_f).prod (isOpen_gradFlowRange hg hgFlow hne_g)
  have hv_lip : LocallyLipschitzOn D (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q) :=
    locallyLipschitzOn_of_contDiffOn_isOpen hD_open
      (contDiffOn_transformedHGDVec hf hg hfFlow hgFlow θ₀ φ₀ p q)
  have htrap := isCompactTrapping_hamiltonianLyapunov_sublevel hf hg hfFlow hgFlow
    hne_f hne_g hp hq (H (f θ₀, g φ₀))
  have h0D : (f θ₀, g φ₀) ∈ D :=
    ⟨mem_gradFlowRange_self f hfFlow θ₀, mem_gradFlowRange_self g hgFlow φ₀⟩
  obtain ⟨hlim_sub, -⟩ := lasalle_invariance_of_isCompactTrapping hv_lip htrap ⟨h0D, le_rfl⟩ htrans
    (fun _ huv ↦ hasFDerivAt_hamiltonianLyapunov hf hg hfFlow hgFlow hne_f hne_g hp hq huv)
    (fun uv _ ↦
      hamiltonianLyapunovFDeriv_transformedHGDVec_nonpos hf hg hfFlow hgFlow hne_f hne_g p q uv)
  have hM_sub : largestInvariantSubset (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q)
      {uv ∈ Ω | hamiltonianLyapunovFDeriv f g hfFlow hgFlow θ₀ φ₀ p q uv
        (transformedHGDVec f g hfFlow hgFlow θ₀ φ₀ p q uv) = 0} ⊆ {(p, q)} := fun uv huv ↦
    Set.mem_singleton_iff.mpr
      ((hamiltonianLyapunovFDeriv_transformedHGDVec_eq_zero_iff hf hg hfFlow hgFlow
        hne_f hne_g p q uv).mp (mem_largestInvariantSubset_iff.mp huv).1.2)
  have hcomp_lim := approachesSet_positiveLimitSet_of_isCompact htrap.1
    (fun t ht ↦ htrap.2.mem_of_isGlobalForwardODESol ⟨h0D, le_rfl⟩ htrans ht)
  have hlim_eq : PositiveLimitSet (fun t ↦ (f (θ t), g (φ t))) = {(p, q)} := by
    apply Set.Subset.antisymm (hlim_sub.trans hM_sub)
    obtain ⟨z, hz⟩ := hcomp_lim.1
    have hzp : z = (p, q) := Set.mem_singleton_iff.mp ((hlim_sub.trans hM_sub) hz)
    rintro w rfl; rwa [← hzp]
  exact approachesSet_singleton_iff.mp (hlim_eq ▸ hcomp_lim.2.2.2)

end ModifiedHGD

end Papers.arxiv_2101_05248
