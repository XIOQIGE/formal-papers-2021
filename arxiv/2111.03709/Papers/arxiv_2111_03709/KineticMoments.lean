module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Kinetic Moment Hierarchy and Moment-Closure Framework

Formalizes Section 1 and Section 2.1 of Johnson, Rossmanith, and Vaughan (`arXiv:2111.03709`):
1D/3D Boltzmann moments (`boltzmannMoment1D`, `boltzmannMoment3D`), classical collisionless Vlasov
and Boltzmann solutions (`IsClassicalVlasov1DSolution`,
`IsClassicalBoltzmann3DCollisionlessSolution`), the unclosed moment hierarchy
(`moment_hierarchy_1d`, `moment_hierarchy_3d`, `moment_hierarchy_3d_triple`), smooth Gaussian
traveling-wave witnesses (`vlasovWitness1D`, `boltzmannWitness3D`), and the univariate moment
closure problem (`IsMomentClosure`, `isMomentClosure_of_density`, `eulerMomentClosure`,
`isMomentClosure_eulerMomentClosure`).

## Main declarations

- `Papers.«arxiv-2111.03709».boltzmannMoment1D`, `Papers.«arxiv-2111.03709».boltzmannMoment3D`,
  `Papers.«arxiv-2111.03709».IsClassicalVlasov1DSolution`,
  `Papers.«arxiv-2111.03709».IsClassicalBoltzmann3DCollisionlessSolution`,
  `Papers.«arxiv-2111.03709».fderiv_apply_eq_sum_deriv_update`,
  `Papers.«arxiv-2111.03709».moment_hierarchy_1d`,
  `Papers.«arxiv-2111.03709».moment_hierarchy_3d`,
  `Papers.«arxiv-2111.03709».moment_hierarchy_3d_triple`,
  `Papers.«arxiv-2111.03709».vlasovWitness1D`,
  `Papers.«arxiv-2111.03709».vlasovWitness1D_satisfies_hierarchy`,
  `Papers.«arxiv-2111.03709».boltzmannWitness3D`,
  `Papers.«arxiv-2111.03709».boltzmannWitness3D_satisfies_hierarchy`,
  `Papers.«arxiv-2111.03709».IsMomentClosure`,
  `Papers.«arxiv-2111.03709».isMomentClosure_of_density`,
  `Papers.«arxiv-2111.03709».eulerMomentClosure`,
  `Papers.«arxiv-2111.03709».isMomentClosure_eulerMomentClosure`.

## Source correspondence

- `introduction.tex` (`\label{eqn:boltzmann_full_3D3V}`,
  `\label{eqn:mom3d}`, lines 5–43): `boltzmannMoment3D`,
  `IsClassicalBoltzmann3DCollisionlessSolution`, `moment_hierarchy_3d`,
  `moment_hierarchy_3d_triple`.
- `momrealize.tex` (`\label{eqn:Boltzmann1d}`, lines 7–60):
  `boltzmannMoment1D`, `IsClassicalVlasov1DSolution`, `moment_hierarchy_1d`, `IsMomentClosure`,
  `eulerMomentClosure`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2111_03709

/-! ### 1. Kinetic Boltzmann Moments and Moment Hierarchy -/

section KineticMoments

/-- The `l`-th 1D velocity moment $\mathsf{M}_l(f) = \int_{\mathbb{R}} v^l f(v)\,dv$. -/
noncomputable def boltzmannMoment1D (l : ℕ) (f : ℝ → ℝ) : ℝ := ∫ v : ℝ, v ^ l * f v
lemma boltzmannMoment1D_def (l : ℕ) (f : ℝ → ℝ) :
    boltzmannMoment1D l f = ∫ v : ℝ, v ^ l * f v := rfl
@[simp, grind =] theorem boltzmannMoment1D_zero (f : ℝ → ℝ) :
    boltzmannMoment1D 0 f = ∫ v : ℝ, f v := by simp [boltzmannMoment1D_def]

/-- The 3D velocity moment $\mathsf{M}_{(\ell_1,\ell_2,\ell_3)}(f) =
\int_{\mathbb{R}^3} v_0^{\ell_1} v_1^{\ell_2} v_2^{\ell_3} f(v)\,dv$. -/
noncomputable def boltzmannMoment3D (l : Fin 3 → ℕ) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ v : Fin 3 → ℝ, (∏ i : Fin 3, v i ^ l i) * f v
lemma boltzmannMoment3D_def (l : Fin 3 → ℕ) (f : (Fin 3 → ℝ) → ℝ) :
    boltzmannMoment3D l f = ∫ v : Fin 3 → ℝ, (∏ i : Fin 3, v i ^ l i) * f v := rfl
@[simp, grind =] theorem boltzmannMoment3D_triple (l₁ l₂ l₃ : ℕ) (f : (Fin 3 → ℝ) → ℝ) :
    boltzmannMoment3D ![l₁, l₂, l₃] f =
      ∫ v : Fin 3 → ℝ, v 0 ^ l₁ * v 1 ^ l₂ * v 2 ^ l₃ * f v := by
  simp only [boltzmannMoment3D_def, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_assoc]

/-- Classical solution to the 1D1V Vlasov equation $\partial_t f + v\,\partial_x f = 0$ on
$(0, \infty) \times \mathbb{R}^2$, nonnegative for $t \ge 0$. -/
def IsClassicalVlasov1DSolution (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x v : ℝ, 0 ≤ f t x v) ∧ ∀ t > 0, ∀ x v : ℝ,
    DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
    deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x = 0
lemma isClassicalVlasov1DSolution_def (f : ℝ → ℝ → ℝ → ℝ) : IsClassicalVlasov1DSolution f =
    ((∀ t ≥ 0, ∀ x v : ℝ, 0 ≤ f t x v) ∧ ∀ t > 0, ∀ x v : ℝ,
      DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
      deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x = 0) := rfl
@[simp, grind =] theorem isClassicalVlasov1DSolution_iff (f : ℝ → ℝ → ℝ → ℝ) :
    IsClassicalVlasov1DSolution f ↔ (∀ t ≥ 0, ∀ x v : ℝ, 0 ≤ f t x v) ∧ ∀ t > 0, ∀ x v : ℝ,
      DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
      deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x = 0 := Iff.rfl
/-- Classical solution to the 3D3V collisionless Boltzmann equation
$\partial_t f + \vec{v} \cdot \nabla_{\vec{x}} f = 0$ on `Fin 3 → ℝ`. -/
def IsClassicalBoltzmann3DCollisionlessSolution
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x v : Fin 3 → ℝ, 0 ≤ f t x v) ∧ ∀ t > 0, ∀ x v : Fin 3 → ℝ,
    DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
    deriv (fun s ↦ f s x v) t + (fderiv ℝ (fun y ↦ f t y v) x) v = 0
lemma isClassicalBoltzmann3DCollisionlessSolution_def (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsClassicalBoltzmann3DCollisionlessSolution f = ((∀ t ≥ 0, ∀ x v : Fin 3 → ℝ, 0 ≤ f t x v) ∧
      ∀ t > 0, ∀ x v : Fin 3 → ℝ, DifferentiableAt ℝ (fun s ↦ f s x v) t ∧
        DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
        deriv (fun s ↦ f s x v) t + (fderiv ℝ (fun y ↦ f t y v) x) v = 0) := rfl
@[simp, grind =] theorem isClassicalBoltzmann3DCollisionlessSolution_iff
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : IsClassicalBoltzmann3DCollisionlessSolution f ↔
      (∀ t ≥ 0, ∀ x v : Fin 3 → ℝ, 0 ≤ f t x v) ∧ ∀ t > 0, ∀ x v : Fin 3 → ℝ,
        DifferentiableAt ℝ (fun s ↦ f s x v) t ∧ DifferentiableAt ℝ (fun y ↦ f t y v) x ∧
        deriv (fun s ↦ f s x v) t + (fderiv ℝ (fun y ↦ f t y v) x) v = 0 := Iff.rfl

private lemma hasDerivAt_update (x : Fin 3 → ℝ) (i : Fin 3) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Function.update x i z) (Pi.single i (1 : ℝ)) y := by
  have heq : (fun z : ℝ ↦ Function.update x i z) =
      fun z : ℝ ↦ Function.update x i y + (z - y) • Pi.single i (1 : ℝ) := by
    ext z j; by_cases hj : j = i <;> simp [hj]
  rw [heq]
  simpa using (((hasDerivAt_id y).sub_const y).smul_const (Pi.single i (1 : ℝ))).const_add
    (Function.update x i y)

/-- Directional Fréchet derivative expansion on `Fin 3 → ℝ`:
$(D g(x))(v) = \sum_{i=0}^2 v_i\,\partial_{x_i} g(x)$. -/
theorem fderiv_apply_eq_sum_deriv_update {g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g x) (v : Fin 3 → ℝ) :
    (fderiv ℝ g x) v = ∑ i : Fin 3, v i * deriv (fun y ↦ g (Function.update x i y)) (x i) := by
  have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]; congr 1
  have hu : Function.update x i (x i) = x := Function.update_eq_self i x
  have hfg : HasFDerivAt g (fderiv ℝ g x) (Function.update x i (x i)) := by
    rw [hu]; exact hg.hasFDerivAt
  exact (hfg.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv.symm

private lemma deriv_integral_mul_weight_of_dominated {ι : Type*} [MeasurableSpace ι]
    {μ : Measure ι} {g : ℝ → ι → ℝ} {w : ι → ℝ} {z₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 z₀)
    (hg_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun v ↦ w v * g z v) μ)
    (hg_int : Integrable (fun v ↦ w v * g z₀ v) μ)
    (hg'_meas : AEStronglyMeasurable (fun v ↦ w v * deriv (fun z ↦ g z v) z₀) μ)
    {B : ι → ℝ} (hB_int : Integrable B μ)
    (hB : ∀ᵐ v ∂μ, ∀ z ∈ U, ‖w v * deriv (fun ζ ↦ g ζ v) z‖ ≤ B v)
    (hdiff : ∀ z ∈ U, ∀ v : ι, DifferentiableAt ℝ (fun ζ ↦ g ζ v) z) :
    Integrable (fun v ↦ w v * deriv (fun z ↦ g z v) z₀) μ ∧
      deriv (fun z ↦ ∫ v, w v * g z v ∂μ) z₀ = ∫ v, w v * deriv (fun z ↦ g z v) z₀ ∂μ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun z v ↦ w v * g z v) (F' := fun z v ↦ w v * deriv (fun ζ ↦ g ζ v) z)
    (bound := B) hU hg_meas hg_int hg'_meas hB hB_int
    (ae_of_all _ fun v z hz ↦ (hdiff z hz v).hasDerivAt.const_mul (w v))
  exact ⟨h.1, h.2.deriv⟩

/-- **1D kinetic moment hierarchy** (`momrealize.tex:22`): under local dominated
differentiability under the integral sign, a classical 1D1V Vlasov solution satisfies
$\partial_t \mathsf{M}_l + \partial_x \mathsf{M}_{l+1} = 0$ for every $l \in \mathbb{N}$ and
$t > 0$. -/
theorem moment_hierarchy_1d {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsClassicalVlasov1DSolution f) (l : ℕ) {t x : ℝ} (ht : 0 < t)
    {Ut Ux : Set ℝ} (hUt : Ut ∈ 𝓝 t) (hUx : Ux ∈ 𝓝 x)
    (ht_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun v ↦ v ^ l * f s x v))
    (ht_int : Integrable (fun v ↦ v ^ l * f t x v))
    (ht'_meas : AEStronglyMeasurable (fun v ↦ v ^ l * deriv (fun s ↦ f s x v) t))
    {Bt : ℝ → ℝ} (hBt_int : Integrable Bt)
    (hBt : ∀ᵐ v, ∀ s ∈ Ut, ‖v ^ l * deriv (fun τ ↦ f τ x v) s‖ ≤ Bt v)
    (hx_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v ↦ v ^ (l + 1) * f t y v))
    (hx_int : Integrable (fun v ↦ v ^ (l + 1) * f t x v))
    (hx'_meas : AEStronglyMeasurable (fun v ↦ v ^ (l + 1) * deriv (fun y ↦ f t y v) x))
    {Bx : ℝ → ℝ} (hBx_int : Integrable Bx)
    (hBx : ∀ᵐ v, ∀ y ∈ Ux, ‖v ^ (l + 1) * deriv (fun z ↦ f t z v) y‖ ≤ Bx v) :
    deriv (fun s ↦ boltzmannMoment1D l (f s x)) t +
      deriv (fun y ↦ boltzmannMoment1D (l + 1) (f t y)) x = 0 := by
  have hUt' : Ut ∩ Set.Ioi 0 ∈ 𝓝 t := Filter.inter_mem hUt (Ioi_mem_nhds ht)
  obtain ⟨hint_t, hdt⟩ := deriv_integral_mul_weight_of_dominated hUt' ht_meas ht_int ht'_meas
    hBt_int (hBt.mono fun v hv s hs ↦ hv s hs.1) (fun s hs v ↦ (hf.2 s hs.2 x v).1)
  obtain ⟨hint_x, hdx⟩ := deriv_integral_mul_weight_of_dominated hUx hx_meas hx_int hx'_meas
    hBx_int hBx (fun y _ v ↦ (hf.2 t ht y v).2.1)
  simp only [boltzmannMoment1D_def]
  rw [hdt, hdx, ← integral_add hint_t hint_x]
  refine integral_eq_zero_of_ae (ae_of_all _ fun v ↦ ?_)
  calc v ^ l * deriv (fun s ↦ f s x v) t + v ^ (l + 1) * deriv (fun y ↦ f t y v) x
    _ = v ^ l * (deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x) := by
        rw [pow_succ]; ring
    _ = 0 := by rw [(hf.2 t ht x v).2.2, mul_zero]

private lemma prod_pow_add_single_eq (v : Fin 3 → ℝ) (l : Fin 3 → ℕ) (i : Fin 3) (k : ℕ) :
    (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i k) j) =
      (∏ j : Fin 3, v j ^ l j) * v i ^ k := by
  have hmul : (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i k) j) =
      ∏ j : Fin 3, (v j ^ l j * v j ^ Pi.single (M := fun _ ↦ ℕ) i k j) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [pow_add]
  rw [hmul, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **3D kinetic moment hierarchy** (`introduction.tex:38-41`, `\label{eqn:mom3d}`): under
local dominated differentiability under the integral sign, a classical 3D3V collisionless
Boltzmann solution satisfies
$\partial_t \mathsf{M}_l + \sum_{i=0}^2 \partial_{x_i} \mathsf{M}_{l + e_i} = 0$. -/
theorem moment_hierarchy_3d {f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hf : IsClassicalBoltzmann3DCollisionlessSolution f) (l : Fin 3 → ℕ)
    {t : ℝ} (ht : 0 < t) {x : Fin 3 → ℝ}
    {Ut : Set ℝ} (hUt : Ut ∈ 𝓝 t) {Ux : Fin 3 → Set ℝ} (hUx : ∀ i, Ux i ∈ 𝓝 (x i))
    (ht_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun v : Fin 3 → ℝ ↦ (∏ j : Fin 3, v j ^ l j) * f s x v))
    (ht_int : Integrable (fun v : Fin 3 → ℝ ↦ (∏ j : Fin 3, v j ^ l j) * f t x v))
    (ht'_meas : AEStronglyMeasurable
      (fun v : Fin 3 → ℝ ↦ (∏ j : Fin 3, v j ^ l j) * deriv (fun s ↦ f s x v) t))
    {Bt : (Fin 3 → ℝ) → ℝ} (hBt_int : Integrable Bt)
    (hBt : ∀ᵐ v, ∀ s ∈ Ut, ‖(∏ j : Fin 3, v j ^ l j) * deriv (fun τ ↦ f τ x v) s‖ ≤ Bt v)
    (hx_meas : ∀ i : Fin 3, ∀ᶠ y in 𝓝 (x i),
      AEStronglyMeasurable (fun v : Fin 3 → ℝ ↦
        (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
          f t (Function.update x i y) v))
    (hx_int : ∀ i : Fin 3, Integrable (fun v : Fin 3 → ℝ ↦
      (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) * f t x v))
    (hx'_meas : ∀ i : Fin 3, AEStronglyMeasurable (fun v : Fin 3 → ℝ ↦
      (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
        deriv (fun y ↦ f t (Function.update x i y) v) (x i)))
    {Bx : Fin 3 → (Fin 3 → ℝ) → ℝ} (hBx_int : ∀ i, Integrable (Bx i))
    (hBx : ∀ i : Fin 3, ∀ᵐ v, ∀ y ∈ Ux i,
      ‖(∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
        deriv (fun z ↦ f t (Function.update x i z) v) y‖ ≤ Bx i v) :
    deriv (fun s ↦ boltzmannMoment3D l (f s x)) t +
      ∑ i : Fin 3, deriv (fun y ↦ boltzmannMoment3D (l + Pi.single (M := fun _ ↦ ℕ) i 1)
        (f t (Function.update x i y))) (x i) = 0 := by
  have hUt' : Ut ∩ Set.Ioi 0 ∈ 𝓝 t := Filter.inter_mem hUt (Ioi_mem_nhds ht)
  obtain ⟨hint_t, hdt⟩ := deriv_integral_mul_weight_of_dominated hUt' ht_meas ht_int ht'_meas
    hBt_int (hBt.mono fun v hv s hs ↦ hv s hs.1) (fun s hs v ↦ (hf.2 s hs.2 x v).1)
  have hspatial : ∀ i : Fin 3,
      Integrable (fun v : Fin 3 → ℝ ↦
        (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
          deriv (fun y ↦ f t (Function.update x i y) v) (x i)) ∧
      deriv (fun y ↦ ∫ v : Fin 3 → ℝ,
        (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
          f t (Function.update x i y) v) (x i) =
        ∫ v : Fin 3 → ℝ, (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
          deriv (fun y ↦ f t (Function.update x i y) v) (x i) := fun i ↦ by
    have hx_int_upd : Integrable (fun v : Fin 3 → ℝ ↦
        (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
          f t (Function.update x i (x i)) v) := by
      simpa [Function.update_eq_self] using hx_int i
    have hdx_diff : ∀ y ∈ Ux i, ∀ v : Fin 3 → ℝ,
        DifferentiableAt ℝ (fun z ↦ f t (Function.update x i z) v) y := fun y _ v ↦
      ((hf.2 t ht (Function.update x i y) v).2.1.hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_update x i y)).differentiableAt
    exact deriv_integral_mul_weight_of_dominated (hUx i) (hx_meas i) hx_int_upd (hx'_meas i)
      (hBx_int i) (hBx i) hdx_diff
  simp only [boltzmannMoment3D_def] at hdt ⊢
  rw [hdt]
  simp_rw [fun i ↦ (hspatial i).2]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ (hspatial i).1,
    ← integral_add hint_t (integrable_finsetSum Finset.univ fun i _ ↦ (hspatial i).1)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  have hsum_eq : (∑ i : Fin 3, (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
      deriv (fun y ↦ f t (Function.update x i y) v) (x i)) =
      (∏ j : Fin 3, v j ^ l j) * (fderiv ℝ (fun y ↦ f t y v) x) v := by
    rw [fderiv_apply_eq_sum_deriv_update (hf.2 t ht x v).2.1 v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prod_pow_add_single_eq v l i 1, pow_one]; ring
  rw [hsum_eq, ← mul_add, (hf.2 t ht x v).2.2, mul_zero]; rfl

/-- Explicit three-index form of `moment_hierarchy_3d` (`\label{eqn:mom3d}`). -/
theorem moment_hierarchy_3d_triple {f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hf : IsClassicalBoltzmann3DCollisionlessSolution f) (l₁ l₂ l₃ : ℕ)
    {t : ℝ} (ht : 0 < t) {x : Fin 3 → ℝ}
    {Ut : Set ℝ} (hUt : Ut ∈ 𝓝 t) {Ux : Fin 3 → Set ℝ} (hUx : ∀ i, Ux i ∈ 𝓝 (x i))
    (ht_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun v : Fin 3 → ℝ ↦
      (∏ j : Fin 3, v j ^ (![l₁, l₂, l₃] j)) * f s x v))
    (ht_int : Integrable (fun v : Fin 3 → ℝ ↦
      (∏ j : Fin 3, v j ^ (![l₁, l₂, l₃] j)) * f t x v))
    (ht'_meas : AEStronglyMeasurable (fun v : Fin 3 → ℝ ↦
      (∏ j : Fin 3, v j ^ (![l₁, l₂, l₃] j)) * deriv (fun s ↦ f s x v) t))
    {Bt : (Fin 3 → ℝ) → ℝ} (hBt_int : Integrable Bt)
    (hBt : ∀ᵐ v, ∀ s ∈ Ut, ‖(∏ j : Fin 3, v j ^ (![l₁, l₂, l₃] j)) *
      deriv (fun τ ↦ f τ x v) s‖ ≤ Bt v)
    (hx_meas : ∀ i : Fin 3, ∀ᶠ y in 𝓝 (x i), AEStronglyMeasurable (fun v : Fin 3 → ℝ ↦
      (∏ j : Fin 3, v j ^ ((![l₁, l₂, l₃] + Pi.single (M := fun _ ↦ ℕ) i 1) j)) *
        f t (Function.update x i y) v))
    (hx_int : ∀ i : Fin 3, Integrable (fun v : Fin 3 → ℝ ↦
      (∏ j : Fin 3, v j ^ ((![l₁, l₂, l₃] + Pi.single (M := fun _ ↦ ℕ) i 1) j)) * f t x v))
    (hx'_meas : ∀ i : Fin 3, AEStronglyMeasurable (fun v : Fin 3 → ℝ ↦
      (∏ j : Fin 3, v j ^ ((![l₁, l₂, l₃] + Pi.single (M := fun _ ↦ ℕ) i 1) j)) *
        deriv (fun y ↦ f t (Function.update x i y) v) (x i)))
    {Bx : Fin 3 → (Fin 3 → ℝ) → ℝ} (hBx_int : ∀ i, Integrable (Bx i))
    (hBx : ∀ i : Fin 3, ∀ᵐ v, ∀ y ∈ Ux i, ‖(∏ j : Fin 3, v j ^
      ((![l₁, l₂, l₃] + Pi.single (M := fun _ ↦ ℕ) i 1) j)) *
        deriv (fun z ↦ f t (Function.update x i z) v) y‖ ≤ Bx i v) :
    deriv (fun s ↦ boltzmannMoment3D ![l₁, l₂, l₃] (f s x)) t +
      deriv (fun y ↦ boltzmannMoment3D ![l₁ + 1, l₂, l₃] (f t (Function.update x 0 y))) (x 0) +
      deriv (fun y ↦ boltzmannMoment3D ![l₁, l₂ + 1, l₃] (f t (Function.update x 1 y))) (x 1) +
      deriv (fun y ↦ boltzmannMoment3D ![l₁, l₂, l₃ + 1] (f t (Function.update x 2 y))) (x 2) =
      0 := by
  have h := moment_hierarchy_3d hf ![l₁, l₂, l₃] ht hUt hUx ht_meas ht_int ht'_meas
    hBt_int hBt hx_meas hx_int hx'_meas hBx_int hBx
  have hk : ∀ (i : Fin 3) (v : Fin 3 → ℕ), v = ![l₁, l₂, l₃] + Pi.single (M := fun _ ↦ ℕ) i 1 →
      v = match i with
        | 0 => ![l₁ + 1, l₂, l₃] | 1 => ![l₁, l₂ + 1, l₃] | 2 => ![l₁, l₂, l₃ + 1] := by
    intro i v hv; subst hv; ext j; fin_cases i <;> fin_cases j <;> simp
  rw [Fin.sum_univ_three, hk 0 _ rfl, hk 1 _ rfl, hk 2 _ rfl] at h; linarith

/-- Smooth traveling-wave 1D1V Vlasov solution
$f(t, x, v) = e^{-(x - v t)^2} \varphi_{0,1}(v)$ witnessing joint non-vacuity of
`IsClassicalVlasov1DSolution` and `moment_hierarchy_1d`. -/
noncomputable def vlasovWitness1D (t x v : ℝ) : ℝ :=
  Real.exp (-(x - v * t) ^ 2) * gaussianPDFReal 0 1 v

private lemma integrable_abs_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun v : ℝ ↦ |v| ^ k * gaussianPDFReal 0 1 v) := by
  have hint : Integrable (fun v : ℝ ↦ |v| ^ k) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, abs_pow] using (TauCeti.integrable_pow_gaussianReal 0 1 k).norm
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  simp only [toReal_gaussianPDF] at hint
  exact (show (fun v ↦ |v| ^ k * gaussianPDFReal 0 1 v) =
    fun v ↦ gaussianPDFReal 0 1 v • |v| ^ k from funext fun v ↦ by rw [smul_eq_mul, mul_comm]) ▸
    hint

private lemma vlasovWitness1D_le_gaussian (t x v : ℝ) :
    vlasovWitness1D t x v ≤ gaussianPDFReal 0 1 v :=
  mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 v)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

private lemma vlasovWitness1D_nonneg (t x v : ℝ) : 0 ≤ vlasovWitness1D t x v :=
  mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg 0 1 v)

private lemma integrable_vlasovWitness1D_mom (k : ℕ) (s y : ℝ) :
    Integrable (fun v : ℝ ↦ v ^ k * vlasovWitness1D s y v) := by
  have hc : Continuous (gaussianPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal (n := 0) 0 1).continuous
  refine (integrable_abs_pow_mul_gaussianPDFReal k).mono'
    (Continuous.aestronglyMeasurable (by dsimp only [vlasovWitness1D]; fun_prop))
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (vlasovWitness1D_nonneg s y v)]
  exact mul_le_mul_of_nonneg_left (vlasovWitness1D_le_gaussian s y v) (pow_nonneg (abs_nonneg v) k)

private lemma hasDerivAt_vlasovWitness1D_t (t x v : ℝ) :
    HasDerivAt (fun s ↦ vlasovWitness1D s x v)
      (2 * v * (x - v * t) * vlasovWitness1D t x v) t := by
  dsimp only [vlasovWitness1D]
  have hlin : HasDerivAt (fun s ↦ x - v * s) (-v) t := by
    simpa using ((hasDerivAt_id t).const_mul v).const_sub x
  have hinner : HasDerivAt (fun s ↦ -(x - v * s) ^ 2) (-(2 * (x - v * t) * (-v))) t := by
    convert (hlin.pow 2).fun_neg using 1; ring
  convert hinner.exp.mul_const (gaussianPDFReal 0 1 v) using 1; ring

private lemma hasDerivAt_vlasovWitness1D_x (t x v : ℝ) :
    HasDerivAt (fun y ↦ vlasovWitness1D t y v) (-2 * (x - v * t) * vlasovWitness1D t x v) x := by
  dsimp only [vlasovWitness1D]
  have hlin : HasDerivAt (fun y ↦ y - v * t) 1 x := (hasDerivAt_id x).sub_const (v * t)
  have hinner : HasDerivAt (fun y ↦ -(y - v * t) ^ 2) (-(2 * (x - v * t) * 1)) x := by
    convert (hlin.pow 2).fun_neg using 1; ring
  convert hinner.exp.mul_const (gaussianPDFReal 0 1 v) using 1; ring

private lemma abs_sub_mul_le_of_ball {z z₀ w s s₀ : ℝ} (hz : z ∈ Metric.ball z₀ 1)
    (hs : s ∈ Metric.ball s₀ 1) : |z - w * s| ≤ (|z₀| + 1) + |w| * (|s₀| + 1) := by
  have hz1 : |z| ≤ |z₀| + 1 := by
    have hd : |z - z₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    linarith [abs_sub_abs_le_abs_sub z z₀]
  have hs1 : |s| ≤ |s₀| + 1 := by
    have hd : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    linarith [abs_sub_abs_le_abs_sub s s₀]
  calc |z - w * s| ≤ |z| + |w * s| := abs_sub z (w * s)
    _ = |z| + |w| * |s| := by rw [abs_mul]
    _ ≤ (|z₀| + 1) + |w| * (|s₀| + 1) := by gcongr

/-- `vlasovWitness1D` satisfies `IsClassicalVlasov1DSolution` and all hypotheses of
`moment_hierarchy_1d` for every order `l : ℕ`, `t > 0`, and `x : ℝ`. -/
theorem vlasovWitness1D_satisfies_hierarchy (l : ℕ) {t x : ℝ} (ht : 0 < t) :
    IsClassicalVlasov1DSolution vlasovWitness1D ∧
      deriv (fun s ↦ boltzmannMoment1D l (vlasovWitness1D s x)) t +
        deriv (fun y ↦ boltzmannMoment1D (l + 1) (vlasovWitness1D t y)) x = 0 := by
  have hsol : IsClassicalVlasov1DSolution vlasovWitness1D := by
    refine ⟨fun s _ y v ↦ vlasovWitness1D_nonneg s y v, fun s _ y v ↦ ?_⟩
    have hdt := hasDerivAt_vlasovWitness1D_t s y v
    have hdx := hasDerivAt_vlasovWitness1D_x s y v
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [hdt.deriv, hdx.deriv]; ring
  refine ⟨hsol, ?_⟩
  let B : ℝ → ℝ := fun v ↦
    2 * (|x| + 1) * (|v| ^ (l + 1) * gaussianPDFReal 0 1 v) +
      2 * (|t| + 1) * (|v| ^ (l + 2) * gaussianPDFReal 0 1 v)
  have hB_int : Integrable B := ((integrable_abs_pow_mul_gaussianPDFReal (l + 1)).const_mul _).add
    ((integrable_abs_pow_mul_gaussianPDFReal (l + 2)).const_mul _)
  refine moment_hierarchy_1d hsol l ht (Metric.ball_mem_nhds t one_pos)
    (Metric.ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun s ↦
      (integrable_vlasovWitness1D_mom l s x).aestronglyMeasurable)
    (integrable_vlasovWitness1D_mom l t x) ?_ hB_int ?_
    (Filter.Eventually.of_forall fun y ↦
      (integrable_vlasovWitness1D_mom (l + 1) t y).aestronglyMeasurable)
    (integrable_vlasovWitness1D_mom (l + 1) t x) ?_ hB_int ?_
  · have heq : (fun v ↦ v ^ l * deriv (fun s ↦ vlasovWitness1D s x v) t) = fun v ↦
        (2 * x) * (v ^ (l + 1) * vlasovWitness1D t x v) +
          (-2 * t) * (v ^ (l + 2) * vlasovWitness1D t x v) :=
      funext fun v ↦ by rw [(hasDerivAt_vlasovWitness1D_t t x v).deriv]; ring
    exact heq ▸ (((integrable_vlasovWitness1D_mom (l + 1) t x).const_mul _).add
      ((integrable_vlasovWitness1D_mom (l + 2) t x).const_mul _)).aestronglyMeasurable
  · refine ae_of_all _ fun v s hs ↦ ?_
    rw [(hasDerivAt_vlasovWitness1D_t s x v).deriv, Real.norm_eq_abs]
    have hcalc : |v ^ l * (2 * v * (x - v * s) * vlasovWitness1D s x v)| =
        2 * |x - v * s| * vlasovWitness1D s x v * |v| ^ (l + 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (vlasovWitness1D_nonneg s x v), abs_pow, pow_succ]; ring
    have h1 := abs_sub_mul_le_of_ball (w := v) (Metric.mem_ball_self (x := x) one_pos) hs
    have h2 := vlasovWitness1D_le_gaussian s x v
    rw [hcalc]
    calc _ ≤ 2 * ((|x| + 1) + |v| * (|t| + 1)) * gaussianPDFReal 0 1 v * |v| ^ (l + 1) := by
          gcongr; exact vlasovWitness1D_nonneg s x v
      _ = B v := by simp only [B, pow_succ]; ring
  · have heq : (fun v ↦ v ^ (l + 1) * deriv (fun y ↦ vlasovWitness1D t y v) x) = fun v ↦
        (-2 * x) * (v ^ (l + 1) * vlasovWitness1D t x v) +
          (2 * t) * (v ^ (l + 2) * vlasovWitness1D t x v) :=
      funext fun v ↦ by rw [(hasDerivAt_vlasovWitness1D_x t x v).deriv]; ring
    exact heq ▸ (((integrable_vlasovWitness1D_mom (l + 1) t x).const_mul _).add
      ((integrable_vlasovWitness1D_mom (l + 2) t x).const_mul _)).aestronglyMeasurable
  · refine ae_of_all _ fun v y hy ↦ ?_
    rw [(hasDerivAt_vlasovWitness1D_x t y v).deriv, Real.norm_eq_abs]
    have hcalc : |v ^ (l + 1) * (-2 * (y - v * t) * vlasovWitness1D t y v)| =
        2 * |y - v * t| * vlasovWitness1D t y v * |v| ^ (l + 1) := by
      rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (vlasovWitness1D_nonneg t y v), abs_pow]; ring
    have h1 := abs_sub_mul_le_of_ball (w := v) hy (Metric.mem_ball_self (x := t) one_pos)
    have h2 := vlasovWitness1D_le_gaussian t y v
    rw [hcalc]
    calc _ ≤ 2 * ((|x| + 1) + |v| * (|t| + 1)) * gaussianPDFReal 0 1 v * |v| ^ (l + 1) := by
          gcongr; exact vlasovWitness1D_nonneg t y v
      _ = B v := by simp only [B, pow_succ]; ring

/-- Smooth traveling-wave 3D3V collisionless Boltzmann solution
$f(t, x, v) = \prod_{i=0}^2 e^{-(x_i - v_i t)^2} \varphi_{0,1}(v_i)$ witnessing joint
non-vacuity of `IsClassicalBoltzmann3DCollisionlessSolution` and `moment_hierarchy_3d`. -/
noncomputable def boltzmannWitness3D (t : ℝ) (x v : Fin 3 → ℝ) : ℝ :=
  ∏ i : Fin 3, vlasovWitness1D t (x i) (v i)

private lemma integrable_boltzmannWitness3D_mom (m : Fin 3 → ℕ) (s : ℝ) (y : Fin 3 → ℝ) :
    Integrable (fun v : Fin 3 → ℝ ↦ (∏ i : Fin 3, v i ^ m i) * boltzmannWitness3D s y v) := by
  have heq : (fun v : Fin 3 → ℝ ↦ (∏ i : Fin 3, v i ^ m i) * boltzmannWitness3D s y v) =
      fun v ↦ ∏ i : Fin 3, (v i ^ m i * vlasovWitness1D s (y i) (v i)) :=
    funext fun v ↦ by simp only [boltzmannWitness3D, ← Finset.prod_mul_distrib]
  exact heq ▸ Integrable.fintype_prod fun i ↦ integrable_vlasovWitness1D_mom (m i) s (y i)

private lemma hasDerivAt_boltzmannWitness3D_t (t : ℝ) (x v : Fin 3 → ℝ) :
    HasDerivAt (fun s ↦ boltzmannWitness3D s x v)
      ((∑ i : Fin 3, 2 * v i * (x i - v i * t)) * boltzmannWitness3D t x v) t := by
  have heq : (fun s ↦ boltzmannWitness3D s x v) =
      fun s ↦ (vlasovWitness1D s (x 0) (v 0) * vlasovWitness1D s (x 1) (v 1)) *
        vlasovWitness1D s (x 2) (v 2) :=
    funext fun s ↦ by simp only [boltzmannWitness3D, Fin.prod_univ_three]
  rw [heq]
  convert ((hasDerivAt_vlasovWitness1D_t t (x 0) (v 0)).fun_mul
    (hasDerivAt_vlasovWitness1D_t t (x 1) (v 1))).fun_mul
    (hasDerivAt_vlasovWitness1D_t t (x 2) (v 2)) using 1
  simp only [boltzmannWitness3D, Fin.sum_univ_three, Fin.prod_univ_three]; ring

private lemma hasFDerivAt_boltzmannWitness3D_x (t : ℝ) (x v : Fin 3 → ℝ) :
    HasFDerivAt (fun y ↦ boltzmannWitness3D t y v)
      (boltzmannWitness3D t x v •
        ∑ i : Fin 3, (-2 * (x i - v i * t)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) x := by
  have heq : (fun y ↦ boltzmannWitness3D t y v) =
      fun y ↦ (vlasovWitness1D t (y 0) (v 0) * vlasovWitness1D t (y 1) (v 1)) *
        vlasovWitness1D t (y 2) (v 2) :=
    funext fun y ↦ by simp only [boltzmannWitness3D, Fin.prod_univ_three]
  rw [heq]
  have hf : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ ↦ vlasovWitness1D t (y i) (v i))
      ((-2 * (x i - v i * t) * vlasovWitness1D t (x i) (v i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) x := fun i ↦ by
    have hcomp := (hasDerivAt_vlasovWitness1D_x t (x i) (v i)).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
    convert hcomp using 1; ext u; simp
  convert ((hf 0).fun_mul (hf 1)).fun_mul (hf 2) using 1
  ext u
  simp only [boltzmannWitness3D, Fin.prod_univ_three, Fin.sum_univ_three,
    add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

private lemma boltzmannWitness3D_update_eq (t : ℝ) (x v : Fin 3 → ℝ) (i : Fin 3) (y : ℝ) :
    boltzmannWitness3D t (Function.update x i y) v =
      (∏ j ∈ Finset.univ.erase i, vlasovWitness1D t (x j) (v j)) *
        vlasovWitness1D t y (v i) := by
  rw [boltzmannWitness3D, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self, mul_comm (vlasovWitness1D t y (v i))]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma boltzmannWitness3D_le_g3 (s : ℝ) (y v : Fin 3 → ℝ) :
    0 ≤ boltzmannWitness3D s y v ∧
      boltzmannWitness3D s y v ≤ ∏ j : Fin 3, gaussianPDFReal 0 1 (v j) := by
  refine ⟨Finset.prod_nonneg fun j _ ↦ vlasovWitness1D_nonneg s (y j) (v j), ?_⟩
  rw [boltzmannWitness3D, Fin.prod_univ_three, Fin.prod_univ_three]
  exact mul_le_mul
    (mul_le_mul (vlasovWitness1D_le_gaussian _ _ _) (vlasovWitness1D_le_gaussian _ _ _)
      (vlasovWitness1D_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
    (vlasovWitness1D_le_gaussian _ _ _) (vlasovWitness1D_nonneg _ _ _)
    (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))

/-- `boltzmannWitness3D` satisfies `IsClassicalBoltzmann3DCollisionlessSolution` and all
hypotheses of `moment_hierarchy_3d` for every `l : Fin 3 → ℕ`, `t > 0`, and `x : Fin 3 → ℝ`. -/
theorem boltzmannWitness3D_satisfies_hierarchy (l : Fin 3 → ℕ) {t : ℝ} (ht : 0 < t)
    (x : Fin 3 → ℝ) :
    IsClassicalBoltzmann3DCollisionlessSolution boltzmannWitness3D ∧
      deriv (fun s ↦ boltzmannMoment3D l (boltzmannWitness3D s x)) t +
        ∑ i : Fin 3, deriv (fun y ↦ boltzmannMoment3D (l + Pi.single (M := fun _ ↦ ℕ) i 1)
          (boltzmannWitness3D t (Function.update x i y))) (x i) = 0 := by
  have hsol : IsClassicalBoltzmann3DCollisionlessSolution boltzmannWitness3D := by
    refine ⟨fun s _ y v ↦ (boltzmannWitness3D_le_g3 s y v).1, fun s _ y v ↦ ?_⟩
    have hdt := hasDerivAt_boltzmannWitness3D_t s y v
    have hdx := hasFDerivAt_boltzmannWitness3D_x s y v
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [hdt.deriv, hdx.fderiv]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [← mul_comm (boltzmannWitness3D s y v), ← mul_add, ← Finset.sum_add_distrib]
    have hzero : ∑ i : Fin 3, (2 * v i * (y i - v i * s) + -2 * (y i - v i * s) * v i) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by ring
    rw [hzero, mul_zero]
  refine ⟨hsol, ?_⟩
  let g3 : (Fin 3 → ℝ) → ℝ := fun v ↦ ∏ j : Fin 3, gaussianPDFReal 0 1 (v j)
  let absProd : (Fin 3 → ℕ) → (Fin 3 → ℝ) → ℝ := fun m v ↦ (∏ j : Fin 3, |v j| ^ m j) * g3 v
  have hint_abs : ∀ m : Fin 3 → ℕ, Integrable (absProd m) := fun m ↦
    (show absProd m = fun v ↦ ∏ j : Fin 3, (|v j| ^ m j * gaussianPDFReal 0 1 (v j)) from
      funext fun v ↦ Finset.prod_mul_distrib.symm) ▸
      Integrable.fintype_prod fun j ↦ integrable_abs_pow_mul_gaussianPDFReal (m j)
  let Bt : (Fin 3 → ℝ) → ℝ := fun v ↦
    ∑ k : Fin 3, (2 * (|x k| + 1) * absProd (l + Pi.single (M := fun _ ↦ ℕ) k 1) v +
      2 * (|t| + 1) * absProd (l + Pi.single (M := fun _ ↦ ℕ) k 2) v)
  let Bx : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i v ↦
    2 * (|x i| + 1) * absProd (l + Pi.single (M := fun _ ↦ ℕ) i 1) v +
      2 * (|t| + 1) * absProd (l + Pi.single (M := fun _ ↦ ℕ) i 2) v
  have hBt_int : Integrable Bt := integrable_finsetSum Finset.univ fun k _ ↦
    ((hint_abs _).const_mul _).add ((hint_abs _).const_mul _)
  have hBx_int : ∀ i, Integrable (Bx i) := fun i ↦
    ((hint_abs _).const_mul _).add ((hint_abs _).const_mul _)
  have hdx_fun : ∀ i y (v : Fin 3 → ℝ),
      deriv (fun z ↦ boltzmannWitness3D t (Function.update x i z) v) y =
        -2 * (y - v i * t) * boltzmannWitness3D t (Function.update x i y) v := fun i y v ↦ by
    have hupd := funext fun z ↦ boltzmannWitness3D_update_eq t x v i z
    have hc := (hasDerivAt_vlasovWitness1D_x t y (v i)).const_mul
      (∏ j ∈ Finset.univ.erase i, vlasovWitness1D t (x j) (v j))
    rw [hupd, hc.deriv, boltzmannWitness3D_update_eq]; ring
  refine moment_hierarchy_3d hsol l ht (Metric.ball_mem_nhds t one_pos)
    (fun i ↦ Metric.ball_mem_nhds (x i) one_pos)
    (Filter.Eventually.of_forall fun s ↦
      (integrable_boltzmannWitness3D_mom l s x).aestronglyMeasurable)
    (integrable_boltzmannWitness3D_mom l t x) ?_ hBt_int ?_
    (fun i ↦ Filter.Eventually.of_forall fun y ↦
      (integrable_boltzmannWitness3D_mom (l + Pi.single (M := fun _ ↦ ℕ) i 1) t
        (Function.update x i y)).aestronglyMeasurable)
    (fun i ↦ integrable_boltzmannWitness3D_mom (l + Pi.single (M := fun _ ↦ ℕ) i 1) t x)
    ?_ hBx_int ?_
  · have heq : (fun v : Fin 3 → ℝ ↦ (∏ j : Fin 3, v j ^ l j) *
          deriv (fun s ↦ boltzmannWitness3D s x v) t) =
        fun v ↦ ∑ k : Fin 3, ((2 * x k) * ((∏ j : Fin 3, v j ^
            (l + Pi.single (M := fun _ ↦ ℕ) k 1) j) * boltzmannWitness3D t x v) +
          (-2 * t) * ((∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) k 2) j) *
            boltzmannWitness3D t x v)) := funext fun v ↦ by
      rw [(hasDerivAt_boltzmannWitness3D_t t x v).deriv, ← mul_assoc, mul_comm (∏ j, v j ^ l j),
        mul_assoc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [prod_pow_add_single_eq v l k 1, prod_pow_add_single_eq v l k 2]; ring
    exact heq ▸ (integrable_finsetSum Finset.univ fun k _ ↦
      ((integrable_boltzmannWitness3D_mom _ t x).const_mul _).add
        ((integrable_boltzmannWitness3D_mom _ t x).const_mul _)).aestronglyMeasurable
  · refine ae_of_all _ fun v s hs ↦ ?_
    rw [(hasDerivAt_boltzmannWitness3D_t s x v).deriv, Real.norm_eq_abs,
      mul_comm (∑ _ : Fin 3, _), ← mul_assoc, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    obtain ⟨hbw_nn, hbw_le⟩ := boltzmannWitness3D_le_g3 s x v
    have hsub := abs_sub_mul_le_of_ball (w := v k) (Metric.mem_ball_self (x := x k) one_pos) hs
    have h1 := prod_pow_add_single_eq (fun j ↦ |v j|) l k 1
    have h2 := prod_pow_add_single_eq (fun j ↦ |v j|) l k 2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Finset.abs_prod, abs_of_nonneg hbw_nn]; simp_rw [abs_pow]
    calc _ = 2 * |x k - v k * s| * ((∏ j, |v j| ^ l j) * |v k| * boltzmannWitness3D s x v) := by
          ring
      _ ≤ 2 * ((|x k| + 1) + |v k| * (|t| + 1)) * ((∏ j, |v j| ^ l j) * |v k| * g3 v) := by
          gcongr
      _ = _ := by dsimp only [absProd]; rw [h1, h2]; ring
  · intro i
    have heq : (fun v : Fin 3 → ℝ ↦
          (∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
            deriv (fun y ↦ boltzmannWitness3D t (Function.update x i y) v) (x i)) =
        fun v ↦ (-2 * x i) * ((∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
            boltzmannWitness3D t x v) +
          (2 * t) * ((∏ j : Fin 3, v j ^ (l + Pi.single (M := fun _ ↦ ℕ) i 2) j) *
            boltzmannWitness3D t x v) := funext fun v ↦ by
      rw [hdx_fun i (x i) v, Function.update_eq_self, prod_pow_add_single_eq v l i 1,
        prod_pow_add_single_eq v l i 2]; ring
    exact heq ▸ (((integrable_boltzmannWitness3D_mom _ t x).const_mul _).add
      ((integrable_boltzmannWitness3D_mom _ t x).const_mul _)).aestronglyMeasurable
  · refine fun i ↦ ae_of_all _ fun v y hy ↦ ?_
    rw [hdx_fun i y v, Real.norm_eq_abs]
    obtain ⟨hbw_nn, hbw_le⟩ := boltzmannWitness3D_le_g3 t (Function.update x i y) v
    have hsub := abs_sub_mul_le_of_ball (w := v i) hy (Metric.mem_ball_self (x := t) one_pos)
    have h1 := prod_pow_add_single_eq (fun j ↦ |v j|) l i 1
    have h2 := prod_pow_add_single_eq (fun j ↦ |v j|) l i 2
    rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, Finset.abs_prod,
      abs_of_nonneg hbw_nn]; simp_rw [abs_pow]
    calc _ = 2 * |y - v i * t| * ((∏ j, |v j| ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) *
            boltzmannWitness3D t (Function.update x i y) v) := by ring
      _ ≤ 2 * ((|x i| + 1) + |v i| * (|t| + 1)) *
            ((∏ j, |v j| ^ (l + Pi.single (M := fun _ ↦ ℕ) i 1) j) * g3 v) := by gcongr
      _ = Bx i v := by dsimp only [Bx, absProd]; rw [h1, h2]; ring

/-- **Univariate moment-closure problem** (`momrealize.tex:31-60`): on a nonempty domain
`D ⊆ Fin (S + 1) → ℝ`, `closure : (Fin (S + 1) → ℝ) → ℝ` solves the closure problem if every
`m ∈ D` is realized by a finite Borel measure `μ` on `ℝ` matching `m 0..S` whose `(S + 1)`-st
moment equals `closure m`. -/
def IsMomentClosure (S : ℕ) (D : Set (Fin (S + 1) → ℝ))
    (closure : (Fin (S + 1) → ℝ) → ℝ) : Prop :=
  D.Nonempty ∧ ∀ m ∈ D, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    (∀ j : Fin (S + 1), Integrable (fun v : ℝ ↦ v ^ (j : ℕ)) μ ∧ ∫ v : ℝ, v ^ (j : ℕ) ∂μ = m j) ∧
    Integrable (fun v : ℝ ↦ v ^ (S + 1)) μ ∧ ∫ v : ℝ, v ^ (S + 1) ∂μ = closure m
lemma isMomentClosure_def (S : ℕ) (D : Set (Fin (S + 1) → ℝ)) (closure : (Fin (S + 1) → ℝ) → ℝ) :
    IsMomentClosure S D closure = (D.Nonempty ∧ ∀ m ∈ D, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ j : Fin (S + 1), Integrable (fun v : ℝ ↦ v ^ (j : ℕ)) μ ∧
        ∫ v : ℝ, v ^ (j : ℕ) ∂μ = m j) ∧
      Integrable (fun v : ℝ ↦ v ^ (S + 1)) μ ∧ ∫ v : ℝ, v ^ (S + 1) ∂μ = closure m) := rfl
@[simp, grind =] theorem isMomentClosure_iff (S : ℕ) (D : Set (Fin (S + 1) → ℝ))
    (closure : (Fin (S + 1) → ℝ) → ℝ) : IsMomentClosure S D closure ↔
      D.Nonempty ∧ ∀ m ∈ D, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
        (∀ j : Fin (S + 1), Integrable (fun v : ℝ ↦ v ^ (j : ℕ)) μ ∧
          ∫ v : ℝ, v ^ (j : ℕ) ∂μ = m j) ∧
        Integrable (fun v : ℝ ↦ v ^ (S + 1)) μ ∧ ∫ v : ℝ, v ^ (S + 1) ∂μ = closure m := Iff.rfl

/-- Any closure rule induced by nonnegative integrable densities `f` matching `m 0..S` and
`closure m` solves `IsMomentClosure S D closure`. -/
theorem isMomentClosure_of_density {S : ℕ} {D : Set (Fin (S + 1) → ℝ)}
    {closure : (Fin (S + 1) → ℝ) → ℝ} (hD : D.Nonempty)
    (hrep : ∀ m ∈ D, ∃ f : ℝ → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ j : Fin (S + 1), Integrable (fun v ↦ v ^ (j : ℕ) * f v) ∧
        boltzmannMoment1D (j : ℕ) f = m j) ∧
      Integrable (fun v ↦ v ^ (S + 1) * f v) ∧ boltzmannMoment1D (S + 1) f = closure m) :
    IsMomentClosure S D closure := by
  refine ⟨hD, fun m hm ↦ ?_⟩
  obtain ⟨f, hf_nonneg, hf_low, hf_high_int, hf_high_mom⟩ := hrep m hm
  have hf0_int : Integrable f := by simpa using (hf_low 0).1
  let g : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (f v)
  have hg_aem : AEMeasurable g volume := hf0_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg_top : ∀ᵐ v ∂volume, g v < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  let μ : Measure ℝ := volume.withDensity g
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
      (integrable_withDensity_iff_integrable_smul₀' hg_aem hg_top).mpr
        (by simpa [g, ENNReal.toReal_ofReal (hf_nonneg _)] using hf0_int)
    simpa [hasFiniteIntegral_iff_eNorm] using hint1.2⟩
  have hmul : ∀ k : ℕ, (fun v : ℝ ↦ (g v).toReal • v ^ k) = fun v ↦ v ^ k * f v := fun k ↦
    funext fun v ↦ by rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nonneg v), mul_comm]
  have hbridge : ∀ (k : ℕ) (val : ℝ), Integrable (fun v ↦ v ^ k * f v) →
      boltzmannMoment1D k f = val → Integrable (fun v ↦ v ^ k) μ ∧ ∫ v : ℝ, v ^ k ∂μ = val :=
    fun k val hk hm ↦ ⟨(integrable_withDensity_iff_integrable_smul₀' hg_aem hg_top).mpr
      (hmul k ▸ hk), by rw [integral_withDensity_eq_integral_toReal_smul₀ hg_aem hg_top, hmul,
        ← hm, boltzmannMoment1D_def]⟩
  exact ⟨μ, hμ_fin, fun j ↦ hbridge j (m j) (hf_low j).1 (hf_low j).2,
    hbridge (S + 1) (closure m) hf_high_int hf_high_mom⟩

/-- Three-moment ($S = 2$) Maxwellian/Euler moment closure
$\overline{\mathsf{M}}_3(m_0, m_1, m_2) = 3 m_1 m_2 / m_0 - 2 m_1^3 / m_0^2$. -/
noncomputable def eulerMomentClosure (m : Fin 3 → ℝ) : ℝ :=
  3 * m 1 * m 2 / m 0 - 2 * m 1 ^ 3 / m 0 ^ 2
lemma eulerMomentClosure_def (m : Fin 3 → ℝ) :
    eulerMomentClosure m = 3 * m 1 * m 2 / m 0 - 2 * m 1 ^ 3 / m 0 ^ 2 := rfl

private lemma integrable_pow_mul_gaussianPDFReal' (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianPDFReal μ v x) := by
  have hint := TauCeti.integrable_pow_gaussianReal μ v k
  rw [gaussianReal_of_var_ne_zero μ hv, integrable_withDensity_iff (measurable_gaussianPDF μ v)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  simp only [toReal_gaussianPDF] at hint
  exact (show (fun x ↦ x ^ k * gaussianPDFReal μ v x) =
    fun x ↦ gaussianPDFReal μ v x • x ^ k from funext fun x ↦ by rw [smul_eq_mul, mul_comm]) ▸
    hint

private lemma integral_pow_mul_gaussianPDFReal' (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    ∫ x : ℝ, x ^ k * gaussianPDFReal μ v x = ∫ x : ℝ, x ^ k ∂gaussianReal μ v := by
  rw [integral_gaussianReal_eq_integral_smul hv]; congr with x; rw [smul_eq_mul, mul_comm]

/-- Non-vacuity witness for `IsMomentClosure`: the `S = 2` Maxwellian/Euler closure closes the
moment hierarchy on `{m : Fin 3 → ℝ | 0 < m 0 ∧ 0 < m 2 - m 1 ^ 2 / m 0}`. -/
theorem isMomentClosure_eulerMomentClosure :
    IsMomentClosure 2 {m : Fin 3 → ℝ | 0 < m 0 ∧ 0 < m 2 - m 1 ^ 2 / m 0} eulerMomentClosure := by
  refine isMomentClosure_of_density ⟨![1, 0, 1], by norm_num⟩ fun m ⟨hm0, hmp⟩ ↦ ?_
  let u : ℝ := m 1 / m 0
  let T_val : ℝ := (m 2 - m 1 ^ 2 / m 0) / m 0
  have hT_pos : 0 < T_val := div_pos hmp hm0
  let v : ℝ≥0 := ⟨T_val, hT_pos.le⟩
  have hv_ne : v ≠ 0 := (NNReal.coe_pos.mp (show 0 < (v : ℝ) from hT_pos)).ne'
  have hv_coe : (v : ℝ) = T_val := rfl
  let f : ℝ → ℝ := fun x ↦ m 0 * gaussianPDFReal u v x
  have hmom_eq : ∀ k : ℕ, (fun x : ℝ ↦ x ^ k * f x) =
      fun x ↦ m 0 * (x ^ k * gaussianPDFReal u v x) := fun k ↦ funext fun x ↦ by simp only [f]; ring
  refine ⟨f, fun x ↦ mul_nonneg hm0.le (gaussianPDFReal_nonneg u v x), fun j ↦ ?_, ?_⟩
  · refine ⟨hmom_eq _ ▸ (integrable_pow_mul_gaussianPDFReal' u hv_ne j).const_mul (m 0), ?_⟩
    rw [boltzmannMoment1D_def, hmom_eq, integral_const_mul,
      integral_pow_mul_gaussianPDFReal' u hv_ne]
    fin_cases j
    · simp
    · simp only [Fin.isValue, pow_one, integral_id_gaussianReal, u]
      change m 0 * (m 1 / m 0) = m 1; field_simp [hm0.ne']
    · simp only [Fin.isValue]
      rw [TauCeti.Probability.integral_sq_gaussianReal, hv_coe]
      change m 0 * ((m 2 - m 1 ^ 2 / m 0) / m 0 + (m 1 / m 0) ^ 2) = m 2
      field_simp [hm0.ne']; ring
  · refine ⟨hmom_eq 3 ▸ (integrable_pow_mul_gaussianPDFReal' u hv_ne 3).const_mul (m 0), ?_⟩
    rw [boltzmannMoment1D_def, hmom_eq, integral_const_mul,
      integral_pow_mul_gaussianPDFReal' u hv_ne 3]
    have hcm3 := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal u v 1
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      Nat.reduceMul, Nat.reduceAdd] at hcm3
    have hint_k : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal u v) :=
      fun k ↦ TauCeti.integrable_pow_gaussianReal u v k
    have hi1 : Integrable (fun x : ℝ ↦ x ^ 3 - (3 * u) * x ^ 2) (gaussianReal u v) :=
      (hint_k 3).sub ((hint_k 2).const_mul _)
    have hi2 : Integrable (fun x : ℝ ↦ (3 * u ^ 2) * x - u ^ 3) (gaussianReal u v) :=
      ((hint_k 1).const_mul (3 * u ^ 2)).sub (integrable_const (u ^ 3)) |>.congr
        (ae_of_all _ fun x ↦ by simp)
    have h1x : ∫ x : ℝ, (3 * u ^ 2) * x ∂gaussianReal u v = (3 * u ^ 2) * u := by
      rw [integral_const_mul, integral_id_gaussianReal]
    have hsub1 := integral_sub (hint_k 3) ((hint_k 2).const_mul (3 * u))
    have hsub2 := integral_sub ((hint_k 1).const_mul (3 * u ^ 2)) (integrable_const (u ^ 3))
    simp only [pow_one, integral_const_mul, integral_const,
      TauCeti.Probability.integral_sq_gaussianReal, hv_coe, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul] at hsub1 hsub2
    rw [h1x] at hsub2
    have hexp3 : (fun x : ℝ ↦ (x - u) ^ 3) =
        fun x ↦ (x ^ 3 - (3 * u) * x ^ 2) + ((3 * u ^ 2) * x - u ^ 3) := funext fun x ↦ by ring
    rw [hexp3, integral_add hi1 hi2, hsub1, hsub2] at hcm3
    have hm3_eq : ∫ x : ℝ, x ^ 3 ∂gaussianReal u v = u ^ 3 + 3 * T_val * u := by linarith
    rw [hm3_eq, eulerMomentClosure_def]; simp only [T_val, u]; field_simp [hm0.ne']; ring

end KineticMoments

end Papers.arxiv_2111_03709
