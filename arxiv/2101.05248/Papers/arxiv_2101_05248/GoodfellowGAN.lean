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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Appendix D.2: Constrained Hidden Vanilla GAN with Lagrange Multiplier

Formalizes Theorem 14 (the constrained hidden vanilla GAN convergence theorem of Appendix D.2,
`appendix/GANLagrange.tex`, `contents/theorems/GoodFellow.tex`) of Flokas,
Vlatakis-Gkaragkounis, and Piliouras
(`arXiv:2101.05248v1`): for discrete fully mixed distributions `pData` over nontrivial
finite `𝒩`, the sigmoid-parameterized Lagrangian GDA + Lagrange-multiplier flow admits
unique global forward `[0, ∞)` solutions for every initialization and converges globally
to `(pData, fun _ ↦ 1 / 2, Real.log 2)`.

## Main declarations

* `goodfellowLagrange`, `goodfellowLagrange_eq_at_half`, `goodfellow_lagrange_erratum_sign`,
  `goodfellowLagrangeGDA`, `goodfellowLagrangeGDA_eq_partialDerivs`,
  `contDiff_goodfellowLagrangeGDA`, `locallyLipschitz_goodfellowLagrangeGDA`,
  `transformedGoodfellowDomain`, `transformedGoodfellowVec`, `goodfellowLyapunov`,
  `goodfellowLyapunovFDeriv`, `goodfellow_reparametrization`,
  `existsUnique_globalForwardODESol_goodfellowLagrangeGDA`,
  `goodfellow_convergence`, `goodfellow_convergence_outputs`.

## Source correspondence

Anchored to `arXiv:2101.05248v1` (Theorem 14, `appendix/GANLagrange.tex`,
`contents/theorems/GoodFellow.tex`).

## Formalization notes

In `arXiv:2101.05248v1`, `appendix/GANLagrange.tex` (line 79) asserts that
`\partial L / \partial f_i (p_data, (1/2) 1, λ) = 0` gives `λ = log(1/2)`. Since
`\partial L / \partial f_i = log(1 - g_i) + λ`, at `g_i = 1/2` the unique root is
`λ* = -log(1/2) = log 2` rather than `log(1/2) = -log 2` (witnessed by
`goodfellow_lagrange_erratum_sign`); also lines 46 and 50 index `i` from `0` to `|𝒩|`.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2101_05248

/-! ### 2. Constrained Hidden Vanilla GAN with Lagrange Multiplier (`appendix/GANLagrange.tex`) -/

section GoodfellowLagrange

variable {𝒩 : Type*} [Fintype 𝒩]

/-- Lagrangian payoff of Goodfellow's vanilla GAN over finite discrete space `𝒩`
(`appendix/GANLagrange.tex:21`):
`L(F, G, λ) = ∑ x, pData x * log (G x) + ∑ x, F x * log (1 - G x) + λ * ((∑ x, F x) - 1)`. -/
noncomputable def goodfellowLagrange (pData F G : 𝒩 → ℝ) (lam : ℝ) : ℝ :=
  (∑ x, pData x * Real.log (G x)) + (∑ x, F x * Real.log (1 - G x)) + lam * ((∑ x, F x) - 1)

/-- Defining equality for `goodfellowLagrange`. -/
theorem goodfellowLagrange_def (pData F G : 𝒩 → ℝ) (lam : ℝ) :
    goodfellowLagrange pData F G lam = (∑ x, pData x * Real.log (G x)) +
      (∑ x, F x * Real.log (1 - G x)) + lam * ((∑ x, F x) - 1) := by
  unfold goodfellowLagrange; rfl

@[simp, grind =]
theorem goodfellowLagrange_apply (pData F G : 𝒩 → ℝ) (lam : ℝ) :
    goodfellowLagrange pData F G lam = (∑ x, pData x * Real.log (G x)) +
      (∑ x, F x * Real.log (1 - G x)) + lam * ((∑ x, F x) - 1) := by
  unfold goodfellowLagrange; rfl

/-- At `G = fun _ ↦ 1 / 2`, the `F x`-partial derivative `Real.log (1 - 1 / 2) + lam` vanishes
if and only if `lam = Real.log 2` (`= -Real.log (1 / 2)`), and `goodfellowLagrange` is independent
of `lam` when `∑ x, F x = 1`. -/
theorem goodfellowLagrange_eq_at_half {pData F : 𝒩 → ℝ} (hF : ∑ x, F x = 1) (lam : ℝ) :
    goodfellowLagrange pData F (fun _ ↦ (1 / 2 : ℝ)) lam =
      (∑ x, pData x * Real.log (1 / 2)) + Real.log (1 / 2) ∧
    (Real.log (1 - (1 / 2 : ℝ)) + lam = 0 ↔ lam = Real.log 2) := by
  constructor
  · rw [goodfellowLagrange_apply, hF, sub_self, mul_zero, add_zero]
    simp_rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Finset.sum_mul, hF, one_mul]
  · rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv]
    constructor <;> intro h <;> linarith

/-- Erratum witness for `appendix/GANLagrange.tex:79`: the paper asserts `λ = log(1/2)` solves
`log(1 - 1/2) + λ = 0`, whereas `log(1 - 1/2) + log(1/2) ≠ 0` and the true equilibrium multiplier is
`λ* = -log(1/2) = log 2`. -/
theorem goodfellow_lagrange_erratum_sign :
    Real.log (1 - (1 / 2 : ℝ)) + Real.log (1 / 2) ≠ 0 ∧
    Real.log (1 - (1 / 2 : ℝ)) + Real.log 2 = 0 := by
  rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨by linarith, by linarith⟩

/-- Parameter-space GDA + Lagrange-multiplier vector field for sigmoid-parameterized Goodfellow GAN
(`appendix/GANLagrange.tex:42-48`). -/
noncomputable def goodfellowLagrangeGDA (pData : 𝒩 → ℝ)
    (z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ :=
  (fun x ↦ -(Real.log (1 - Real.sigmoid (z.2.1 x)) + z.2.2) * sigmoidDeriv (z.1 x),
   fun x ↦ (pData x / Real.sigmoid (z.2.1 x) -
     Real.sigmoid (z.1 x) / (1 - Real.sigmoid (z.2.1 x))) * sigmoidDeriv (z.2.1 x),
   (∑ x, Real.sigmoid (z.1 x)) - 1)

/-- Defining equality for `goodfellowLagrangeGDA`. -/
theorem goodfellowLagrangeGDA_def (pData : 𝒩 → ℝ) (z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) :
    goodfellowLagrangeGDA pData z =
      (fun x ↦ -(Real.log (1 - Real.sigmoid (z.2.1 x)) + z.2.2) * sigmoidDeriv (z.1 x),
       fun x ↦ (pData x / Real.sigmoid (z.2.1 x) -
         Real.sigmoid (z.1 x) / (1 - Real.sigmoid (z.2.1 x))) * sigmoidDeriv (z.2.1 x),
       (∑ x, Real.sigmoid (z.1 x)) - 1) := by
  unfold goodfellowLagrangeGDA; rfl

@[simp, grind =]
theorem goodfellowLagrangeGDA_apply (pData : 𝒩 → ℝ) (θ φ : 𝒩 → ℝ) (lam : ℝ) :
    goodfellowLagrangeGDA pData (θ, φ, lam) =
      (fun x ↦ -(Real.log (1 - Real.sigmoid (φ x)) + lam) * sigmoidDeriv (θ x),
       fun x ↦ (pData x / Real.sigmoid (φ x) -
         Real.sigmoid (θ x) / (1 - Real.sigmoid (φ x))) * sigmoidDeriv (φ x),
       (∑ x, Real.sigmoid (θ x)) - 1) := by
  unfold goodfellowLagrangeGDA; rfl

/-- Parameter-space `goodfellowLagrangeGDA` literally equals the partial derivatives
`(-∂_{θ x} L_GF, ∂_{φ x} L_GF, ∂_lam L_GF)` of `goodfellowLagrange`. -/
theorem goodfellowLagrangeGDA_eq_partialDerivs [DecidableEq 𝒩] (pData : 𝒩 → ℝ)
    (θ φ : 𝒩 → ℝ) (lam : ℝ) :
    (∀ x : 𝒩,
      HasDerivAt (fun t ↦ goodfellowLagrange pData
          (fun y ↦ Real.sigmoid (Function.update θ x t y)) (fun y ↦ Real.sigmoid (φ y)) lam)
        (-((goodfellowLagrangeGDA pData (θ, φ, lam)).1 x)) (θ x)) ∧
    (∀ x : 𝒩,
      HasDerivAt (fun t ↦ goodfellowLagrange pData
          (fun y ↦ Real.sigmoid (θ y)) (fun y ↦ Real.sigmoid (Function.update φ x t y)) lam)
        ((goodfellowLagrangeGDA pData (θ, φ, lam)).2.1 x) (φ x)) ∧
    HasDerivAt (fun t ↦ goodfellowLagrange pData
        (fun y ↦ Real.sigmoid (θ y)) (fun y ↦ Real.sigmoid (φ y)) t)
      ((goodfellowLagrangeGDA pData (θ, φ, lam)).2.2) lam := by
  have hupd : ∀ (u : 𝒩 → ℝ) (x : 𝒩) (f : 𝒩 → ℝ → ℝ) (t : ℝ),
      ∑ y : 𝒩, f y (Function.update u x t y) =
        f x t + ∑ y ∈ Finset.univ.erase x, f y (u y) := fun u x f t ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun y hy ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · have heq : (fun t : ℝ ↦ goodfellowLagrange pData
          (fun y ↦ Real.sigmoid (Function.update θ x t y)) (fun y ↦ Real.sigmoid (φ y)) lam) =
        fun t ↦ (∑ y, pData y * Real.log (Real.sigmoid (φ y))) +
          (Real.sigmoid t * Real.log (1 - Real.sigmoid (φ x)) +
            ∑ y ∈ Finset.univ.erase x, Real.sigmoid (θ y) * Real.log (1 - Real.sigmoid (φ y))) +
          lam * ((Real.sigmoid t +
            ∑ y ∈ Finset.univ.erase x, Real.sigmoid (θ y)) - 1) := by
      ext t; rw [goodfellowLagrange_apply,
        hupd θ x (fun y s ↦ Real.sigmoid s * Real.log (1 - Real.sigmoid (φ y))) t,
        hupd θ x (fun _ ↦ Real.sigmoid) t]
    rw [heq]
    let c₀ := ∑ y, pData y * Real.log (Real.sigmoid (φ y))
    let c₁ := Real.log (1 - Real.sigmoid (φ x))
    let c₂ := ∑ y ∈ Finset.univ.erase x, Real.sigmoid (θ y) * Real.log (1 - Real.sigmoid (φ y))
    let c₃ := ∑ y ∈ Finset.univ.erase x, Real.sigmoid (θ y)
    have hd := hasDerivAt_sigmoid_eq (θ x)
    refine ((((hd.mul_const c₁).add_const c₂).const_add c₀).add
      (((hd.add_const c₃).sub_const 1).const_mul lam)).congr_deriv ?_
    simp only [goodfellowLagrangeGDA_apply, c₁]; ring
  · have heq : (fun t : ℝ ↦ goodfellowLagrange pData
          (fun y ↦ Real.sigmoid (θ y)) (fun y ↦ Real.sigmoid (Function.update φ x t y)) lam) =
        fun t ↦ (pData x * Real.log (Real.sigmoid t) +
            ∑ y ∈ Finset.univ.erase x, pData y * Real.log (Real.sigmoid (φ y))) +
          (Real.sigmoid (θ x) * Real.log (1 - Real.sigmoid t) +
            ∑ y ∈ Finset.univ.erase x, Real.sigmoid (θ y) * Real.log (1 - Real.sigmoid (φ y))) +
          lam * ((∑ y, Real.sigmoid (θ y)) - 1) := by
      ext t; rw [goodfellowLagrange_apply,
        hupd φ x (fun y s ↦ pData y * Real.log (Real.sigmoid s)) t,
        hupd φ x (fun y s ↦ Real.sigmoid (θ y) * Real.log (1 - Real.sigmoid s)) t]
    rw [heq]
    let c₁ := ∑ y ∈ Finset.univ.erase x, pData y * Real.log (Real.sigmoid (φ y))
    let c₂ := ∑ y ∈ Finset.univ.erase x, Real.sigmoid (θ y) * Real.log (1 - Real.sigmoid (φ y))
    let c₃ := lam * ((∑ y, Real.sigmoid (θ y)) - 1)
    have hd := hasDerivAt_sigmoid_eq (φ x)
    have hd1 := ((Real.hasDerivAt_log (Real.sigmoid_pos _).ne').comp (φ x) hd).const_mul (pData x)
    have hd2 := ((Real.hasDerivAt_log (sub_pos.mpr (Real.sigmoid_lt_one _)).ne').comp (φ x)
      (hd.const_sub 1)).const_mul (Real.sigmoid (θ x))
    refine (((hd1.add_const c₁).add (hd2.add_const c₂)).add_const c₃).congr_deriv ?_
    simp only [goodfellowLagrangeGDA_apply]; ring
  · exact (((hasDerivAt_id' lam).mul_const ((∑ x, Real.sigmoid (θ x)) - 1)).const_add
      ((∑ x, pData x * Real.log (Real.sigmoid (φ x))) +
        (∑ x, Real.sigmoid (θ x) * Real.log (1 - Real.sigmoid (φ x))))).congr_deriv
      (by simp [goodfellowLagrangeGDA_apply])

/-- `goodfellowLagrangeGDA pData` is `C^n` for every smoothness order `n`. -/
theorem contDiff_goodfellowLagrangeGDA (pData : 𝒩 → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (goodfellowLagrangeGDA pData) := by
  have hp1 : ∀ x, ContDiff ℝ n (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦ z.1 x) := fun x ↦
    (contDiff_apply ℝ (fun _ : 𝒩 ↦ ℝ) x).comp contDiff_fst
  have hp2 : ∀ x, ContDiff ℝ n (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦ z.2.1 x) := fun x ↦
    (contDiff_apply ℝ (fun _ : 𝒩 ↦ ℝ) x).comp (contDiff_fst.comp contDiff_snd)
  have hθ : ContDiff ℝ n (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦
      fun x ↦ -(Real.log (1 - Real.sigmoid (z.2.1 x)) + z.2.2) * sigmoidDeriv (z.1 x)) :=
    contDiff_pi.mpr fun x ↦
      ((((contDiff_const.sub ((contDiff_sigmoid.of_le le_top).comp (hp2 x))).log
        fun _ ↦ (sub_pos.mpr (Real.sigmoid_lt_one _)).ne').add
        (contDiff_snd.comp contDiff_snd)).neg).mul (contDiff_sigmoidDeriv.comp (hp1 x))
  have hφ : ContDiff ℝ n (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦
      fun x ↦ (pData x / Real.sigmoid (z.2.1 x) -
        Real.sigmoid (z.1 x) / (1 - Real.sigmoid (z.2.1 x))) * sigmoidDeriv (z.2.1 x)) :=
    contDiff_pi.mpr fun x ↦
      ((contDiff_const.div ((contDiff_sigmoid.of_le le_top).comp (hp2 x))
          fun _ ↦ (Real.sigmoid_pos _).ne').sub
        (((contDiff_sigmoid.of_le le_top).comp (hp1 x)).div
          (contDiff_const.sub ((contDiff_sigmoid.of_le le_top).comp (hp2 x)))
          fun _ ↦ (sub_pos.mpr (Real.sigmoid_lt_one _)).ne')).mul
        (contDiff_sigmoidDeriv.comp (hp2 x))
  exact hθ.prodMk (hφ.prodMk
    (((ContDiff.sum fun x _ ↦ (contDiff_sigmoid.of_le le_top).comp (hp1 x)).sub contDiff_const)))

/-- `goodfellowLagrangeGDA pData` is locally Lipschitz on `(𝒩 → ℝ) × (𝒩 → ℝ) × ℝ`. -/
theorem locallyLipschitz_goodfellowLagrangeGDA (pData : 𝒩 → ℝ) :
    LocallyLipschitz (goodfellowLagrangeGDA pData) :=
  (contDiff_goodfellowLagrangeGDA pData (n := 1)).locallyLipschitz

/-- Open transformed operator domain `(0, 1)^𝒩 × (0, 1)^𝒩 × ℝ` for Goodfellow's GAN. -/
def transformedGoodfellowDomain (𝒩 : Type*) : Set ((𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) :=
  {z | (∀ x, z.1 x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, z.2.1 x ∈ Set.Ioo (0 : ℝ) 1)}

omit [Fintype 𝒩] in
/-- Defining equality for `transformedGoodfellowDomain`. -/
theorem transformedGoodfellowDomain_def (𝒩 : Type*) :
    transformedGoodfellowDomain 𝒩 =
      {z | (∀ x, z.1 x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, z.2.1 x ∈ Set.Ioo (0 : ℝ) 1)} := by
  unfold transformedGoodfellowDomain; rfl

omit [Fintype 𝒩] in
@[simp, grind =]
theorem mem_transformedGoodfellowDomain_iff {z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ} :
    z ∈ transformedGoodfellowDomain 𝒩 ↔
      (∀ x, z.1 x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, z.2.1 x ∈ Set.Ioo (0 : ℝ) 1) := by
  rw [transformedGoodfellowDomain_def]; rfl

omit [Fintype 𝒩] in
/-- `transformedGoodfellowDomain 𝒩` is open. -/
theorem isOpen_transformedGoodfellowDomain [Finite 𝒩] : IsOpen (transformedGoodfellowDomain 𝒩) := by
  have heq : transformedGoodfellowDomain 𝒩 =
      (⋂ x : 𝒩, (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦ z.1 x) ⁻¹' Set.Ioo 0 1) ∩
      (⋂ x : 𝒩, (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦ z.2.1 x) ⁻¹' Set.Ioo 0 1) := by
    ext z; simp [Set.mem_iInter]
  rw [heq]
  exact IsOpen.inter
    (isOpen_iInter_of_finite fun x ↦ isOpen_Ioo.preimage ((continuous_apply x).comp continuous_fst))
    (isOpen_iInter_of_finite fun x ↦ isOpen_Ioo.preimage
      ((continuous_apply x).comp (continuous_fst.comp continuous_snd)))

/-- Transformed autonomous vector field in `(F, G, λ) ∈ (0, 1)^𝒩 × (0, 1)^𝒩 × ℝ`
(`appendix/GANLagrange.tex:42-48`). -/
noncomputable def transformedGoodfellowVec (pData : 𝒩 → ℝ)
    (z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ :=
  (fun x ↦ -(z.1 x) ^ 2 * (1 - z.1 x) ^ 2 * (Real.log (1 - z.2.1 x) + z.2.2),
   fun x ↦ (z.2.1 x) ^ 2 * (1 - z.2.1 x) ^ 2 * (pData x / z.2.1 x - z.1 x / (1 - z.2.1 x)),
   (∑ x, z.1 x) - 1)

/-- Defining equality for `transformedGoodfellowVec`. -/
theorem transformedGoodfellowVec_def (pData : 𝒩 → ℝ) (z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) :
    transformedGoodfellowVec pData z =
      (fun x ↦ -(z.1 x) ^ 2 * (1 - z.1 x) ^ 2 * (Real.log (1 - z.2.1 x) + z.2.2),
       fun x ↦ (z.2.1 x) ^ 2 * (1 - z.2.1 x) ^ 2 * (pData x / z.2.1 x - z.1 x / (1 - z.2.1 x)),
       (∑ x, z.1 x) - 1) := by
  unfold transformedGoodfellowVec; rfl

@[simp, grind =]
theorem transformedGoodfellowVec_apply (pData : 𝒩 → ℝ) (F G : 𝒩 → ℝ) (lam : ℝ) :
    transformedGoodfellowVec pData (F, G, lam) =
      (fun x ↦ -(F x) ^ 2 * (1 - F x) ^ 2 * (Real.log (1 - G x) + lam),
       fun x ↦ (G x) ^ 2 * (1 - G x) ^ 2 * (pData x / G x - F x / (1 - G x)),
       (∑ x, F x) - 1) := by
  unfold transformedGoodfellowVec; rfl

/-- `transformedGoodfellowVec pData` is `C¹` (in fact `C^n`) on `transformedGoodfellowDomain 𝒩`. -/
theorem contDiffOn_transformedGoodfellowVec (pData : 𝒩 → ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (transformedGoodfellowVec pData) (transformedGoodfellowDomain 𝒩) := by
  let D := transformedGoodfellowDomain 𝒩
  have hp1 : ∀ x, ContDiffOn ℝ n (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦ z.1 x) D := fun x ↦
    ((contDiff_apply ℝ (fun _ : 𝒩 ↦ ℝ) x).comp contDiff_fst).contDiffOn
  have hp2 : ∀ x, ContDiffOn ℝ n (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦ z.2.1 x) D := fun x ↦
    ((contDiff_apply ℝ (fun _ : 𝒩 ↦ ℝ) x).comp (contDiff_fst.comp contDiff_snd)).contDiffOn
  have h1 : ContDiffOn ℝ n (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦
      fun x ↦ -(z.1 x) ^ 2 * (1 - z.1 x) ^ 2 * (Real.log (1 - z.2.1 x) + z.2.2)) D :=
    contDiffOn_pi.mpr fun x ↦
      (((hp1 x).pow 2).neg.mul ((contDiffOn_const.sub (hp1 x)).pow 2)).mul
        (((contDiffOn_const.sub (hp2 x)).log fun _ hz ↦ (sub_pos.mpr (hz.2 x).2).ne').add
          (contDiff_snd.comp contDiff_snd).contDiffOn)
  have h2 : ContDiffOn ℝ n (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦
      fun x ↦ (z.2.1 x) ^ 2 * (1 - z.2.1 x) ^ 2 *
        (pData x / z.2.1 x - z.1 x / (1 - z.2.1 x))) D :=
    contDiffOn_pi.mpr fun x ↦
      (((hp2 x).pow 2).mul ((contDiffOn_const.sub (hp2 x)).pow 2)).mul
        ((contDiffOn_const.div (hp2 x) fun _ hz ↦ (hz.2 x).1.ne').sub
          ((hp1 x).div (contDiffOn_const.sub (hp2 x)) fun _ hz ↦ (sub_pos.mpr (hz.2 x).2).ne'))
  exact h1.prodMk (h2.prodMk ((ContDiffOn.sum fun x _ ↦ hp1 x).sub contDiffOn_const))

/-- Generalized Lyapunov function for constrained Goodfellow GAN (`appendix/GANLagrange.tex:50`)
with corrected equilibrium Lagrange multiplier `λ* = Real.log 2` (`= -Real.log (1 / 2)`), reusing
`hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0`. -/
noncomputable def goodfellowLyapunov (pData : 𝒩 → ℝ)
    (z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) : ℝ :=
  (∑ x, hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 (pData x) (z.1 x)) +
    (∑ x, hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 (1 / 2) (z.2.1 x)) +
    (z.2.2 - Real.log 2) ^ 2 / 2

/-- Defining equality for `goodfellowLyapunov`. -/
theorem goodfellowLyapunov_def (pData : 𝒩 → ℝ) (z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) :
    goodfellowLyapunov pData z =
      (∑ x, hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 (pData x) (z.1 x)) +
        (∑ x, hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 (1 / 2) (z.2.1 x)) +
        (z.2.2 - Real.log 2) ^ 2 / 2 := by
  unfold goodfellowLyapunov; rfl

@[grind =]
theorem goodfellowLyapunov_eq_zero (pData : 𝒩 → ℝ) :
    goodfellowLyapunov pData (pData, fun _ ↦ (1 / 2 : ℝ), Real.log 2) = 0 := by
  simp [goodfellowLyapunov_def]

/-- Explicit Fréchet derivative of `goodfellowLyapunov`. -/
noncomputable def goodfellowLyapunovFDeriv (pData : 𝒩 → ℝ)
    (z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) : ((𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) →L[ℝ] ℝ :=
  (∑ x : 𝒩, ((z.1 x - pData x) / ((z.1 x) ^ 2 * (1 - z.1 x) ^ 2)) •
      ((ContinuousLinearMap.proj x : (𝒩 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ)))) +
  (∑ x : 𝒩, ((z.2.1 x - 1 / 2) / ((z.2.1 x) ^ 2 * (1 - z.2.1 x) ^ 2)) •
      ((ContinuousLinearMap.proj x : (𝒩 → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))))) +
  (z.2.2 - Real.log 2) •
    ((ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ)))

@[simp, grind =]
theorem goodfellowLyapunovFDeriv_apply (pData : 𝒩 → ℝ) (z w : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) :
    goodfellowLyapunovFDeriv pData z w =
      (∑ x : 𝒩, ((z.1 x - pData x) / ((z.1 x) ^ 2 * (1 - z.1 x) ^ 2)) * w.1 x) +
        (∑ x : 𝒩, ((z.2.1 x - 1 / 2) / ((z.2.1 x) ^ 2 * (1 - z.2.1 x) ^ 2)) * w.2.1 x) +
        (z.2.2 - Real.log 2) * w.2.2 := by
  simp [goodfellowLyapunovFDeriv]

private lemma norm_sq_gradient_sigmoidCoord_reparam (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ‖gradient sigmoidCoord
        (reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 z)‖ ^ 2 =
      z ^ 2 * (1 - z) ^ 2 := by
  rw [reparamMap_sigmoidCoord 0 hz, gradient_sigmoidCoord, PiLp.norm_single, Real.norm_eq_abs,
    sq_abs, sigmoidDeriv_apply, PiLp.single_eq_same, sigmoid_logit hz]; ring

private lemma mem_Ioo_of_pos_of_sum_eq_one [Nontrivial 𝒩] {pData : 𝒩 → ℝ}
    (hp_pos : ∀ x, 0 < pData x) (hp_sum : ∑ x, pData x = 1) (x : 𝒩) :
    pData x ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  refine ⟨hp_pos x, ?_⟩
  obtain ⟨y, hy⟩ := exists_ne x
  have hle : pData x + pData y ≤ ∑ z, pData z := by
    rw [← Finset.sum_pair hy.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦ (hp_pos z).le
  linarith [hp_pos y]

/-- Fréchet derivative of `goodfellowLyapunov` on `transformedGoodfellowDomain 𝒩`. -/
theorem hasFDerivAt_goodfellowLyapunov {pData : 𝒩 → ℝ}
    (hp_ioo : ∀ x, pData x ∈ Set.Ioo (0 : ℝ) 1) {z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ}
    (hz : z ∈ transformedGoodfellowDomain 𝒩) :
    HasFDerivAt (goodfellowLyapunov pData) (goodfellowLyapunovFDeriv pData z) z := by
  have hne0 := gradient_sigmoidCoord_ne_zero 0
  have h12 : (1 / 2 : ℝ) ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 := by
    rw [gradFlowRange_sigmoidCoord]; norm_num
  have hp_r : ∀ x, pData x ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 :=
    fun x ↦ by rw [gradFlowRange_sigmoidCoord]; exact hp_ioo x
  obtain ⟨hz1, hz2⟩ := mem_transformedGoodfellowDomain_iff.mp hz
  have hd_F : HasFDerivAt
      (fun w : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦
        ∑ x, hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 (pData x) (w.1 x))
      (∑ x : 𝒩, ((z.1 x - pData x) / ((z.1 x) ^ 2 * (1 - z.1 x) ^ 2)) •
        ((ContinuousLinearMap.proj x : (𝒩 → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ)))) z :=
    HasFDerivAt.fun_sum fun x _ ↦ by
      let πx := (ContinuousLinearMap.proj x : (𝒩 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))
      have hd := (hasDerivAt_hccLyapunovCoord contDiff_sigmoidCoord hasCompleteGradFlow_sigmoidCoord
        hne0 (hp_r x) (by rw [gradFlowRange_sigmoidCoord]; exact hz1 x)).hasFDerivAt.comp
          z πx.hasFDerivAt
      rw [show πx z = z.1 x from rfl, norm_sq_gradient_sigmoidCoord_reparam (z.1 x) (hz1 x)] at hd
      exact hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [πx, mul_comm])
  have hd_G : HasFDerivAt
      (fun w : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦
        ∑ x, hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 (1 / 2) (w.2.1 x))
      (∑ x : 𝒩, ((z.2.1 x - 1 / 2) / ((z.2.1 x) ^ 2 * (1 - z.2.1 x) ^ 2)) •
        ((ContinuousLinearMap.proj x : (𝒩 → ℝ) →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ℝ).comp
            (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))))) z :=
    HasFDerivAt.fun_sum fun x _ ↦ by
      let πx := (ContinuousLinearMap.proj x : (𝒩 → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ)))
      have hd := (hasDerivAt_hccLyapunovCoord contDiff_sigmoidCoord hasCompleteGradFlow_sigmoidCoord
        hne0 h12 (by rw [gradFlowRange_sigmoidCoord]; exact hz2 x)).hasFDerivAt.comp
          z πx.hasFDerivAt
      rw [show πx z = z.2.1 x from rfl,
        norm_sq_gradient_sigmoidCoord_reparam (z.2.1 x) (hz2 x)] at hd
      exact hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [πx, mul_comm])
  have hd_lam : HasFDerivAt
      (fun w : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦ (w.2.2 - Real.log 2) ^ 2 / 2)
      ((z.2.2 - Real.log 2) •
        ((ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ)))) z := by
    let πlam := (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))
    have hs : HasDerivAt (fun u : ℝ ↦ (u - Real.log 2) ^ 2 / 2) (z.2.2 - Real.log 2) z.2.2 :=
      (((hasDerivAt_id' z.2.2).sub_const (Real.log 2)).pow 2 |>.div_const 2).congr_deriv
        (by ring)
    refine (hs.hasFDerivAt.comp z πlam.hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun w ↦ by simp [πlam, mul_comm]
  rw [funext (goodfellowLyapunov_def pData)]
  exact ((hd_F.add hd_G).add hd_lam).congr_fderiv rfl

/-- Exact directional derivative of `goodfellowLyapunov` along `transformedGoodfellowVec`
(`appendix/GANLagrange.tex:50-63`). -/
theorem goodfellowLyapunovFDeriv_transformedGoodfellowVec {pData : 𝒩 → ℝ}
    (hp_sum : ∑ x, pData x = 1) {z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ}
    (hz : z ∈ transformedGoodfellowDomain 𝒩) :
    goodfellowLyapunovFDeriv pData z (transformedGoodfellowVec pData z) =
      -(∑ x, z.1 x * (1 / (2 * (1 - z.2.1 x)) - 1 - Real.log (1 / (2 * (1 - z.2.1 x))))) -
      ∑ x, pData x * ((1 / (2 * z.2.1 x) - 1 - Real.log (1 / (2 * z.2.1 x))) +
        (-Real.log (4 * z.2.1 x * (1 - z.2.1 x)))) := by
  obtain ⟨hz1, hz2⟩ := mem_transformedGoodfellowDomain_iff.mp hz
  rcases z with ⟨F, G, lam⟩
  rw [goodfellowLyapunovFDeriv_apply, transformedGoodfellowVec_apply]
  have h1 : (∑ x : 𝒩, ((F x - pData x) / ((F x) ^ 2 * (1 - F x) ^ 2)) *
      (-(F x) ^ 2 * (1 - F x) ^ 2 * (Real.log (1 - G x) + lam))) =
      -(∑ x : 𝒩, (F x - pData x) * Real.log (1 - G x)) - lam * ((∑ x : 𝒩, F x) - 1) := by
    have hterm : ∀ x : 𝒩,
        ((F x - pData x) / ((F x) ^ 2 * (1 - F x) ^ 2)) *
          (-(F x) ^ 2 * (1 - F x) ^ 2 * (Real.log (1 - G x) + lam)) =
          -((F x - pData x) * Real.log (1 - G x)) - (F x - pData x) * lam := fun x ↦ by
      have hne : (F x) ^ 2 * (1 - F x) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (hz1 x).1.ne') (pow_ne_zero 2 (sub_pos.mpr (hz1 x).2).ne')
      rw [show ((F x - pData x) / ((F x) ^ 2 * (1 - F x) ^ 2)) *
          (-(F x) ^ 2 * (1 - F x) ^ 2 * (Real.log (1 - G x) + lam)) =
          (((F x) ^ 2 * (1 - F x) ^ 2) / ((F x) ^ 2 * (1 - F x) ^ 2)) *
            (-((F x - pData x) * (Real.log (1 - G x) + lam))) by ring, div_self hne, one_mul]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_sub_distrib, hp_sum, Finset.sum_neg_distrib]; ring
  have h2 : (∑ x : 𝒩, ((G x - 1 / 2) / ((G x) ^ 2 * (1 - G x) ^ 2)) *
      ((G x) ^ 2 * (1 - G x) ^ 2 * (pData x / G x - F x / (1 - G x)))) =
      ∑ x : 𝒩, (pData x * (1 - 1 / (2 * G x)) - F x * (1 / (2 * (1 - G x)) - 1)) :=
    Finset.sum_congr rfl fun x _ ↦ by
      have hG0 : G x ≠ 0 := (hz2 x).1.ne'
      have hG1 : 1 - G x ≠ 0 := (sub_pos.mpr (hz2 x).2).ne'
      field_simp [hG0, hG1]; ring
  have hlam : -lam * ((∑ x : 𝒩, F x) - 1) + (lam - Real.log 2) * ((∑ x : 𝒩, F x) - 1) =
      -(∑ x : 𝒩, (F x - pData x) * Real.log 2) := by
    have hdiff : (∑ x : 𝒩, F x) - 1 = ∑ x : 𝒩, (F x - pData x) := by
      rw [Finset.sum_sub_distrib, hp_sum]
    rw [show -lam * ((∑ x : 𝒩, F x) - 1) + (lam - Real.log 2) * ((∑ x : 𝒩, F x) - 1) =
      -(((∑ x : 𝒩, F x) - 1) * Real.log 2) by ring, hdiff, Finset.sum_mul]
  have hcoord : ∀ x : 𝒩,
      -((F x - pData x) * Real.log (1 - G x)) - (F x - pData x) * Real.log 2 +
        (pData x * (1 - 1 / (2 * G x)) - F x * (1 / (2 * (1 - G x)) - 1)) =
      -(F x * (1 / (2 * (1 - G x)) - 1 - Real.log (1 / (2 * (1 - G x))))) -
        pData x * ((1 / (2 * G x) - 1 - Real.log (1 / (2 * G x))) +
          (-Real.log (4 * G x * (1 - G x)))) := fun x ↦ by
    have hG0 : 0 < G x := (hz2 x).1
    have hG1 : 0 < 1 - G x := sub_pos.mpr (hz2 x).2
    have hl1 : Real.log (1 / (2 * (1 - G x))) = -(Real.log 2 + Real.log (1 - G x)) := by
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hG1.ne']
    have hl2 : Real.log (1 / (2 * G x)) = -(Real.log 2 + Real.log (G x)) := by
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hG0.ne']
    have hl3 : Real.log (4 * G x * (1 - G x)) =
        (Real.log 2 + Real.log (G x)) + (Real.log 2 + Real.log (1 - G x)) := by
      rw [show 4 * G x * (1 - G x) = (2 * G x) * (2 * (1 - G x)) by ring,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul two_ne_zero hG0.ne', Real.log_mul two_ne_zero hG1.ne']
    rw [hl1, hl2, hl3]; ring
  rw [h1, h2]
  have hcomb : -(∑ x : 𝒩, (F x - pData x) * Real.log (1 - G x)) - lam * ((∑ x : 𝒩, F x) - 1) +
        (∑ x : 𝒩, (pData x * (1 - 1 / (2 * G x)) - F x * (1 / (2 * (1 - G x)) - 1))) +
        (lam - Real.log 2) * ((∑ x : 𝒩, F x) - 1) =
      ∑ x : 𝒩, (-((F x - pData x) * Real.log (1 - G x)) - (F x - pData x) * Real.log 2 +
        (pData x * (1 - 1 / (2 * G x)) - F x * (1 / (2 * (1 - G x)) - 1))) := by
    rw [show -(∑ x : 𝒩, (F x - pData x) * Real.log (1 - G x)) - lam * ((∑ x : 𝒩, F x) - 1) +
        (∑ x : 𝒩, (pData x * (1 - 1 / (2 * G x)) - F x * (1 / (2 * (1 - G x)) - 1))) +
        (lam - Real.log 2) * ((∑ x : 𝒩, F x) - 1) =
      -(∑ x : 𝒩, (F x - pData x) * Real.log (1 - G x)) +
        (-lam * ((∑ x : 𝒩, F x) - 1) + (lam - Real.log 2) * ((∑ x : 𝒩, F x) - 1)) +
        ∑ x : 𝒩, (pData x * (1 - 1 / (2 * G x)) - F x * (1 / (2 * (1 - G x)) - 1)) by ring, hlam]
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, sub_eq_add_neg]
  rw [hcomb]
  simp_rw [hcoord, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]

private lemma goodfellow_term_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

/-- Nonpositivity of `goodfellowLyapunovFDeriv` along `transformedGoodfellowVec` on
`transformedGoodfellowDomain 𝒩`. -/
theorem goodfellowLyapunovFDeriv_transformedGoodfellowVec_nonpos {pData : 𝒩 → ℝ}
    (hp_pos : ∀ x, 0 < pData x) (hp_sum : ∑ x, pData x = 1)
    {z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ} (hz : z ∈ transformedGoodfellowDomain 𝒩) :
    goodfellowLyapunovFDeriv pData z (transformedGoodfellowVec pData z) ≤ 0 := by
  rw [goodfellowLyapunovFDeriv_transformedGoodfellowVec hp_sum hz]
  obtain ⟨hz1, hz2⟩ := mem_transformedGoodfellowDomain_iff.mp hz
  have hs1 : 0 ≤ ∑ x : 𝒩, z.1 x *
      (1 / (2 * (1 - z.2.1 x)) - 1 - Real.log (1 / (2 * (1 - z.2.1 x)))) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hz1 x).1.le
      (goodfellow_term_nonneg (div_pos one_pos (mul_pos two_pos (sub_pos.mpr (hz2 x).2))))
  have hs2 : 0 ≤ ∑ x : 𝒩, pData x *
      ((1 / (2 * z.2.1 x) - 1 - Real.log (1 / (2 * z.2.1 x))) +
        (-Real.log (4 * z.2.1 x * (1 - z.2.1 x)))) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp_pos x).le (add_nonneg
      (goodfellow_term_nonneg (div_pos one_pos (mul_pos two_pos (hz2 x).1)))
      (neg_nonneg.mpr (Real.log_nonpos
        (by have := (hz2 x).1; have := sub_pos.mpr (hz2 x).2; positivity)
        (by nlinarith [sq_nonneg (2 * z.2.1 x - 1)]))))
  linarith

/-- Vanishing locus of the directional derivative of `goodfellowLyapunov` on
`transformedGoodfellowDomain 𝒩`: `H'(z)(v(z)) = 0 ↔ ∀ x, z.2.1 x = 1 / 2`. -/
theorem goodfellowLyapunovFDeriv_transformedGoodfellowVec_eq_zero_iff {pData : 𝒩 → ℝ}
    (hp_pos : ∀ x, 0 < pData x) (hp_sum : ∑ x, pData x = 1)
    {z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ} (hz : z ∈ transformedGoodfellowDomain 𝒩) :
    goodfellowLyapunovFDeriv pData z (transformedGoodfellowVec pData z) = 0 ↔
      ∀ x : 𝒩, z.2.1 x = 1 / 2 := by
  rw [goodfellowLyapunovFDeriv_transformedGoodfellowVec hp_sum hz]
  obtain ⟨hz1, hz2⟩ := mem_transformedGoodfellowDomain_iff.mp hz
  have hlog_nn : ∀ x : 𝒩, 0 ≤ -Real.log (4 * z.2.1 x * (1 - z.2.1 x)) := fun x ↦
    neg_nonneg.mpr (Real.log_nonpos
      (by have := (hz2 x).1; have := sub_pos.mpr (hz2 x).2; positivity)
      (by nlinarith [sq_nonneg (2 * z.2.1 x - 1)]))
  have hkl2 : ∀ x : 𝒩, 0 ≤ 1 / (2 * z.2.1 x) - 1 - Real.log (1 / (2 * z.2.1 x)) := fun x ↦
    goodfellow_term_nonneg (div_pos one_pos (mul_pos two_pos (hz2 x).1))
  have hterm2 : ∀ x : 𝒩, 0 ≤ pData x *
      ((1 / (2 * z.2.1 x) - 1 - Real.log (1 / (2 * z.2.1 x))) +
        (-Real.log (4 * z.2.1 x * (1 - z.2.1 x)))) := fun x ↦
    mul_nonneg (hp_pos x).le (add_nonneg (hkl2 x) (hlog_nn x))
  constructor
  · intro h0 x
    have hs1 : 0 ≤ ∑ y : 𝒩, z.1 y *
        (1 / (2 * (1 - z.2.1 y)) - 1 - Real.log (1 / (2 * (1 - z.2.1 y)))) :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hz1 y).1.le
        (goodfellow_term_nonneg (div_pos one_pos (mul_pos two_pos (sub_pos.mpr (hz2 y).2))))
    have hs2 : 0 ≤ ∑ y : 𝒩, pData y *
        ((1 / (2 * z.2.1 y) - 1 - Real.log (1 / (2 * z.2.1 y))) +
          (-Real.log (4 * z.2.1 y * (1 - z.2.1 y)))) := Finset.sum_nonneg fun y _ ↦ hterm2 y
    have hs2_zero : (∑ y : 𝒩, pData y *
        ((1 / (2 * z.2.1 y) - 1 - Real.log (1 / (2 * z.2.1 y))) +
          (-Real.log (4 * z.2.1 y * (1 - z.2.1 y))))) = 0 := by linarith
    have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm2 y).mp hs2_zero
      x (Finset.mem_univ x)
    have hinner := (mul_eq_zero.mp hx_zero).resolve_left (hp_pos x).ne'
    have hlog4 : Real.log (4 * z.2.1 x * (1 - z.2.1 x)) = 0 := by linarith [hkl2 x, hlog_nn x]
    have hpos4 : 0 < 4 * z.2.1 x * (1 - z.2.1 x) := by
      have := (hz2 x).1; have := sub_pos.mpr (hz2 x).2; positivity
    rcases Real.log_eq_zero.mp hlog4 with h0' | h1 | hneg1
    · linarith
    · linarith [sq_eq_zero_iff.mp (by nlinarith : (2 * z.2.1 x - 1) ^ 2 = 0)]
    · linarith
  · intro hhalf
    have h1 : ∀ x : 𝒩, z.1 x *
        (1 / (2 * (1 - z.2.1 x)) - 1 - Real.log (1 / (2 * (1 - z.2.1 x)))) = 0 := fun x ↦ by
      rw [hhalf x]; norm_num
    have h2 : ∀ x : 𝒩, pData x *
        ((1 / (2 * z.2.1 x) - 1 - Real.log (1 / (2 * z.2.1 x))) +
          (-Real.log (4 * z.2.1 x * (1 - z.2.1 x)))) = 0 := fun x ↦ by
      rw [hhalf x]; norm_num
    simp_rw [h1, h2, Finset.sum_const_zero]; ring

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

private lemma isCompactTrapping_goodfellowLyapunov_sublevel {pData : 𝒩 → ℝ}
    (hp_pos : ∀ x, 0 < pData x) (hp_sum : ∑ x, pData x = 1)
    (hp_ioo : ∀ x, pData x ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    let D := transformedGoodfellowDomain 𝒩
    let Ω := {z ∈ D | goodfellowLyapunov pData z ≤ c}
    IsCompactTrapping (transformedGoodfellowVec pData) D Ω := by
  intro D Ω
  have hne0 := gradient_sigmoidCoord_ne_zero 0
  have hp_r : ∀ x, pData x ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 :=
    fun x ↦ by rw [gradFlowRange_sigmoidCoord]; exact hp_ioo x
  have h12 : (1 / 2 : ℝ) ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0 := by
    rw [gradFlowRange_sigmoidCoord]; norm_num
  choose a₁ b₁ _ h_sub1 h_bd1 using fun x : 𝒩 ↦ exists_closedInterval_sublevel_hccLyapunovCoord
    contDiff_sigmoidCoord hasCompleteGradFlow_sigmoidCoord hne0 (hp_r x) c
  obtain ⟨a₂, b₂, _, h_sub2, h_bd2⟩ := exists_closedInterval_sublevel_hccLyapunovCoord
    contDiff_sigmoidCoord hasCompleteGradFlow_sigmoidCoord hne0 h12 c
  let R : ℝ := max c 0 + 1
  let Box : Set ((𝒩 → ℝ) × (𝒩 → ℝ) × ℝ) :=
    (Set.pi Set.univ fun x ↦ Set.Icc (a₁ x) (b₁ x)) ×ˢ
      ((Set.pi Set.univ fun _ : 𝒩 ↦ Set.Icc a₂ b₂) ×ˢ
        Set.Icc (Real.log 2 - R) (Real.log 2 + R))
  have hBox_comp : IsCompact Box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc)
  have hBox_sub : Box ⊆ D := fun z ⟨hz1, hz2, _⟩ ↦ mem_transformedGoodfellowDomain_iff.mpr
    ⟨fun x ↦ by rw [← gradFlowRange_sigmoidCoord 0]; exact h_sub1 x (hz1 x trivial),
     fun x ↦ by rw [← gradFlowRange_sigmoidCoord 0]; exact h_sub2 (hz2 x trivial)⟩
  have hΩ_sub : Ω ⊆ Box := fun ⟨F, G, lam⟩ ⟨hzD, hle⟩ ↦ by
    obtain ⟨hz1, hz2⟩ := mem_transformedGoodfellowDomain_iff.mp hzD
    rw [goodfellowLyapunov_def] at hle
    have hnn1 : ∀ x : 𝒩, 0 ≤ hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0
        (pData x) (F x) := fun x ↦ hccLyapunovCoord_nonneg contDiff_sigmoidCoord
      hasCompleteGradFlow_sigmoidCoord hne0 (hp_r x)
      (by rw [gradFlowRange_sigmoidCoord]; exact hz1 x)
    have hnn2 : ∀ x : 𝒩, 0 ≤ hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0
        (1 / 2) (G x) := fun x ↦ hccLyapunovCoord_nonneg contDiff_sigmoidCoord
      hasCompleteGradFlow_sigmoidCoord hne0 h12 (by rw [gradFlowRange_sigmoidCoord]; exact hz2 x)
    have hsum1 : 0 ≤ ∑ x : 𝒩, hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0
        (pData x) (F x) := Finset.sum_nonneg fun x _ ↦ hnn1 x
    have hsum2 : 0 ≤ ∑ x : 𝒩, hccLyapunovCoord sigmoidCoord hasCompleteGradFlow_sigmoidCoord 0
        (1 / 2) (G x) := Finset.sum_nonneg fun x _ ↦ hnn2 x
    have hsq : 0 ≤ (lam - Real.log 2) ^ 2 / 2 := by positivity
    refine ⟨fun x _ ↦ h_bd1 x ⟨by rw [gradFlowRange_sigmoidCoord]; exact hz1 x, ?_⟩,
        fun x _ ↦ h_bd2 ⟨by rw [gradFlowRange_sigmoidCoord]; exact hz2 x, ?_⟩, ?_⟩
    · linarith [Finset.single_le_sum (fun y _ ↦ hnn1 y) (Finset.mem_univ x)]
    · linarith [Finset.single_le_sum (fun y _ ↦ hnn2 y) (Finset.mem_univ x)]
    · have hlam_le : (lam - Real.log 2) ^ 2 / 2 ≤ max c 0 := by linarith [le_max_left c 0]
      have hsq_lt : (lam - Real.log 2) ^ 2 ≤ R ^ 2 := by
        dsimp only [R]; nlinarith [le_max_right c 0, sq_nonneg (max c 0)]
      exact (abs_le_of_sq_le_sq' hsq_lt (by dsimp only [R]; linarith [le_max_right c 0])).imp
        (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hcont : ContinuousOn (goodfellowLyapunov pData) Box := fun _ hz ↦
    (hasFDerivAt_goodfellowLyapunov hp_ioo (hBox_sub hz)).continuousAt.continuousWithinAt
  have hΩ_eq : Ω = {z ∈ Box | goodfellowLyapunov pData z ≤ c} :=
    Set.Subset.antisymm (fun _ hz ↦ ⟨hΩ_sub hz, hz.2⟩) (fun _ hz ↦ ⟨hBox_sub hz.1, hz.2⟩)
  exact isCompactTrapping_iff.mpr
    ⟨hBox_comp.of_isClosed_subset
      (hΩ_eq ▸ hcont.preimage_isClosed_of_isClosed hBox_comp.isClosed isClosed_Iic) hΩ_sub,
    isForwardInvariant_sublevel_of_hasFDerivAt
      (fun _ hz ↦ hasFDerivAt_goodfellowLyapunov hp_ioo hz)
      (fun _ hz ↦ goodfellowLyapunovFDeriv_transformedGoodfellowVec_nonpos hp_pos hp_sum hz) c⟩

/-- **Goodfellow GAN Reparametrization**: every global forward `[0, ∞)` solution `(θ, φ, lam)` of
`goodfellowLagrangeGDA pData` induces a global forward `[0, ∞)` solution `(σ ∘ θ, σ ∘ φ, lam)` of
`transformedGoodfellowVec pData` inside `transformedGoodfellowDomain 𝒩`. -/
theorem goodfellow_reparametrization {pData : 𝒩 → ℝ} {θ₀ φ₀ : 𝒩 → ℝ} {lam₀ : ℝ}
    {θ φ : ℝ → 𝒩 → ℝ} {lam : ℝ → ℝ}
    (hη : ODE.IsGlobalForwardODESol (goodfellowLagrangeGDA pData) Set.univ (θ₀, φ₀, lam₀)
      (fun t ↦ (θ t, φ t, lam t))) :
    ODE.IsGlobalForwardODESol (transformedGoodfellowVec pData) (transformedGoodfellowDomain 𝒩)
      (fun x ↦ Real.sigmoid (θ₀ x), fun x ↦ Real.sigmoid (φ₀ x), lam₀)
      (fun t ↦ (fun x ↦ Real.sigmoid (θ t x), fun x ↦ Real.sigmoid (φ t x), lam t)) := by
  have hθ0 : θ 0 = θ₀ := congrArg Prod.fst hη.apply_zero
  have hφ0 : φ 0 = φ₀ := congrArg (Prod.fst ∘ Prod.snd) hη.apply_zero
  have hlam0 : lam 0 = lam₀ := congrArg (Prod.snd ∘ Prod.snd) hη.apply_zero
  refine ODE.isGlobalForwardODESol_iff.mpr ⟨by simp [hθ0, hφ0, hlam0], fun _ _ ↦ ?_,
    fun t ht ↦ ?_⟩
  · exact mem_transformedGoodfellowDomain_iff.mpr
      ⟨fun _ ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
       fun _ ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩
  · have hηd := hη.hasDerivWithinAt ht
    have hη_F : ∀ x, HasDerivWithinAt (fun u ↦ θ u x)
        ((goodfellowLagrangeGDA pData (θ t, φ t, lam t)).1 x) (Set.Ici 0) t :=
      hasDerivWithinAt_pi.mp
        ((ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ)).hasFDerivAt.comp_hasDerivWithinAt
          t hηd)
    have hη_G : ∀ x, HasDerivWithinAt (fun u ↦ φ u x)
        ((goodfellowLagrangeGDA pData (θ t, φ t, lam t)).2.1 x) (Set.Ici 0) t :=
      hasDerivWithinAt_pi.mp (((ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivWithinAt
          t hηd)
    have hη_lam : HasDerivWithinAt lam
        ((goodfellowLagrangeGDA pData (θ t, φ t, lam t)).2.2) (Set.Ici 0) t :=
      ((ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivWithinAt
          t hηd
    have hγ_F : HasDerivWithinAt (fun u x ↦ Real.sigmoid (θ u x))
        (fun x ↦ sigmoidDeriv (θ t x) * (goodfellowLagrangeGDA pData (θ t, φ t, lam t)).1 x)
        (Set.Ici 0) t := hasDerivWithinAt_pi.mpr fun x ↦ by
      have hd := (hasDerivAt_sigmoid_eq (θ t x)).comp_hasDerivWithinAt t (hη_F x)
      exact hd.congr (fun _ _ ↦ rfl) rfl
    have hγ_G : HasDerivWithinAt (fun u x ↦ Real.sigmoid (φ u x))
        (fun x ↦ sigmoidDeriv (φ t x) * (goodfellowLagrangeGDA pData (θ t, φ t, lam t)).2.1 x)
        (Set.Ici 0) t := hasDerivWithinAt_pi.mpr fun x ↦ by
      have hd := (hasDerivAt_sigmoid_eq (φ t x)).comp_hasDerivWithinAt t (hη_G x)
      exact hd.congr (fun _ _ ↦ rfl) rfl
    refine (hγ_F.prodMk (hγ_G.prodMk hη_lam)).congr_deriv ?_
    rw [goodfellowLagrangeGDA_apply, transformedGoodfellowVec_apply]
    refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_) rfl)
    · dsimp only; rw [sigmoidDeriv_apply]; ring
    · dsimp only; rw [sigmoidDeriv_apply]; ring

/-- **Global Forward `[0, ∞)` Existence and Uniqueness** for `goodfellowLagrangeGDA pData` from
every parameter initialization `(θ₀, φ₀, lam₀)`. -/
theorem existsUnique_globalForwardODESol_goodfellowLagrangeGDA [Nontrivial 𝒩]
    {pData : 𝒩 → ℝ} (hp_pos : ∀ x, 0 < pData x) (hp_sum : ∑ x, pData x = 1)
    (θ₀ φ₀ : 𝒩 → ℝ) (lam₀ : ℝ) :
    ∃ η : ℝ → (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ,
      ODE.IsGlobalForwardODESol (goodfellowLagrangeGDA pData) Set.univ (θ₀, φ₀, lam₀) η ∧
      ∀ ζ : ℝ → (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ,
        ODE.IsGlobalForwardODESol (goodfellowLagrangeGDA pData) Set.univ (θ₀, φ₀, lam₀) ζ →
        Set.EqOn ζ η (Set.Ici 0) := by
  have hp_ioo := mem_Ioo_of_pos_of_sum_eq_one hp_pos hp_sum
  let D := transformedGoodfellowDomain 𝒩
  have hD_open : IsOpen D := isOpen_transformedGoodfellowDomain
  have hv_lip : LocallyLipschitzOn D (transformedGoodfellowVec pData) :=
    locallyLipschitzOn_of_contDiffOn_isOpen hD_open
      (contDiffOn_transformedGoodfellowVec pData (n := 1))
  let z₀ : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ :=
    (fun x ↦ Real.sigmoid (θ₀ x), fun x ↦ Real.sigmoid (φ₀ x), lam₀)
  have hz0_D : z₀ ∈ D := mem_transformedGoodfellowDomain_iff.mpr
    ⟨fun _ ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
     fun _ ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩
  have htrap := isCompactTrapping_goodfellowLyapunov_sublevel hp_pos hp_sum hp_ioo
    (goodfellowLyapunov pData z₀)
  obtain ⟨γ, hγ, -, -⟩ := htrap.existsUnique_globalForwardODESol hD_open hv_lip ⟨hz0_D, le_rfl⟩
  let η : ℝ → (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ :=
    fun t ↦ (fun x ↦ logit ((γ t).1 x), fun x ↦ logit ((γ t).2.1 x), (γ t).2.2)
  have hη0 : η 0 = (θ₀, φ₀, lam₀) := by
    have h0 := hγ.apply_zero
    ext x <;> dsimp only [η]
    · rw [h0]; exact logit_sigmoid (θ₀ x)
    · rw [h0]; exact logit_sigmoid (φ₀ x)
    · rw [h0]
  have hη_sol : ODE.IsGlobalForwardODESol (goodfellowLagrangeGDA pData) Set.univ
      (θ₀, φ₀, lam₀) η := by
    refine ODE.isGlobalForwardODESol_iff.mpr ⟨hη0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    obtain ⟨hmem1, hmem2⟩ := mem_transformedGoodfellowDomain_iff.mp (hγ.mem_domain ht)
    have hγd := hγ.hasDerivWithinAt ht
    have hγ_F : ∀ x, HasDerivWithinAt (fun u ↦ (γ u).1 x)
        ((transformedGoodfellowVec pData (γ t)).1 x) (Set.Ici 0) t :=
      hasDerivWithinAt_pi.mp
        ((ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ)).hasFDerivAt.comp_hasDerivWithinAt
          t hγd)
    have hγ_G : ∀ x, HasDerivWithinAt (fun u ↦ (γ u).2.1 x)
        ((transformedGoodfellowVec pData (γ t)).2.1 x) (Set.Ici 0) t :=
      hasDerivWithinAt_pi.mp (((ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivWithinAt
          t hγd)
    have hγ_lam : HasDerivWithinAt (fun u ↦ (γ u).2.2)
        ((transformedGoodfellowVec pData (γ t)).2.2) (Set.Ici 0) t :=
      ((ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivWithinAt
          t hγd
    have hd_θ : HasDerivWithinAt (fun u x ↦ logit ((γ u).1 x))
        (fun x ↦ ((γ t).1 x * (1 - (γ t).1 x))⁻¹ *
          (transformedGoodfellowVec pData (γ t)).1 x) (Set.Ici 0) t :=
      hasDerivWithinAt_pi.mpr fun x ↦ by
        have hd := (hasDerivAt_logit (hmem1 x)).comp_hasDerivWithinAt t (hγ_F x)
        exact hd.congr (fun _ _ ↦ rfl) rfl
    have hd_φ : HasDerivWithinAt (fun u x ↦ logit ((γ u).2.1 x))
        (fun x ↦ ((γ t).2.1 x * (1 - (γ t).2.1 x))⁻¹ *
          (transformedGoodfellowVec pData (γ t)).2.1 x) (Set.Ici 0) t :=
      hasDerivWithinAt_pi.mpr fun x ↦ by
        have hd := (hasDerivAt_logit (hmem2 x)).comp_hasDerivWithinAt t (hγ_G x)
        exact hd.congr (fun _ _ ↦ rfl) rfl
    refine (hd_θ.prodMk (hd_φ.prodMk hγ_lam)).congr_deriv ?_
    dsimp only [η]; rw [goodfellowLagrangeGDA_apply, transformedGoodfellowVec_def]
    refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun x ↦ ?_) ?_)
    · have hx := hmem1 x
      simp only [sigmoidDeriv_apply, sigmoid_logit (hmem1 x), sigmoid_logit (hmem2 x)]
      field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    · have hx := hmem2 x
      simp only [sigmoidDeriv_apply, sigmoid_logit (hmem1 x), sigmoid_logit (hmem2 x)]
      field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    · simp_rw [sigmoid_logit (hmem1 _)]
  exact ⟨η, hη_sol, fun ζ hζ ↦ ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitz_goodfellowLagrangeGDA pData).locallyLipschitzOn hζ hη_sol⟩

/-- **Global Convergence of Constrained Sigmoid Goodfellow GAN (`contents/theorems/GoodFellow.tex`,
`appendix/GANLagrange.tex`)**: for any strictly positive probability distribution `pData` on
nontrivial finite `𝒩`, every initialization `(θ₀, φ₀, lam₀)` admits a unique global forward
`[0, ∞)` solution of `goodfellowLagrangeGDA pData`, and every global forward solution converges in
output-multiplier space `(σ ∘ θ, σ ∘ φ, lam)` to `(pData, fun _ ↦ 1 / 2, Real.log 2)`. -/
theorem goodfellow_convergence [Nontrivial 𝒩] {pData : 𝒩 → ℝ}
    (hp_pos : ∀ x, 0 < pData x) (hp_sum : ∑ x, pData x = 1)
    (θ₀ φ₀ : 𝒩 → ℝ) (lam₀ : ℝ) :
    (∃ η : ℝ → (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ,
      ODE.IsGlobalForwardODESol (goodfellowLagrangeGDA pData) Set.univ (θ₀, φ₀, lam₀) η ∧
      ∀ ζ : ℝ → (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ,
        ODE.IsGlobalForwardODESol (goodfellowLagrangeGDA pData) Set.univ (θ₀, φ₀, lam₀) ζ →
        Set.EqOn ζ η (Set.Ici 0)) ∧
    ∀ θ φ : ℝ → 𝒩 → ℝ, ∀ lam : ℝ → ℝ,
      ODE.IsGlobalForwardODESol (goodfellowLagrangeGDA pData) Set.univ (θ₀, φ₀, lam₀)
        (fun t ↦ (θ t, φ t, lam t)) →
      Tendsto (fun t ↦ (fun x ↦ Real.sigmoid (θ t x), fun x ↦ Real.sigmoid (φ t x), lam t))
        atTop (𝓝 (pData, fun _ ↦ (1 / 2 : ℝ), Real.log 2)) := by
  refine ⟨existsUnique_globalForwardODESol_goodfellowLagrangeGDA hp_pos hp_sum θ₀ φ₀ lam₀,
    fun θ φ lam hη ↦ ?_⟩
  have hp_ioo := mem_Ioo_of_pos_of_sum_eq_one hp_pos hp_sum
  have hγ := goodfellow_reparametrization hη
  let D := transformedGoodfellowDomain 𝒩
  let z₀ : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ :=
    (fun x ↦ Real.sigmoid (θ₀ x), fun x ↦ Real.sigmoid (φ₀ x), lam₀)
  let γ : ℝ → (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ :=
    fun t ↦ (fun x ↦ Real.sigmoid (θ t x), fun x ↦ Real.sigmoid (φ t x), lam t)
  have hv_lip : LocallyLipschitzOn D (transformedGoodfellowVec pData) :=
    locallyLipschitzOn_of_contDiffOn_isOpen isOpen_transformedGoodfellowDomain
      (contDiffOn_transformedGoodfellowVec pData (n := 1))
  have htrap := isCompactTrapping_goodfellowLyapunov_sublevel hp_pos hp_sum hp_ioo
    (goodfellowLyapunov pData z₀)
  have hz0_D : z₀ ∈ D := mem_transformedGoodfellowDomain_iff.mpr
    ⟨fun _ ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩,
     fun _ ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩
  obtain ⟨hlim_sub, -⟩ := lasalle_invariance_of_isCompactTrapping hv_lip htrap ⟨hz0_D, le_rfl⟩ hγ
    (fun _ hz ↦ hasFDerivAt_goodfellowLyapunov hp_ioo hz)
    (fun _ hz ↦ goodfellowLyapunovFDeriv_transformedGoodfellowVec_nonpos hp_pos hp_sum hz.1)
  let eqPt : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ := (pData, fun _ ↦ (1 / 2 : ℝ), Real.log 2)
  have hM_sub : largestInvariantSubset (transformedGoodfellowVec pData)
      {z ∈ {w ∈ D | goodfellowLyapunov pData w ≤ goodfellowLyapunov pData z₀} |
        goodfellowLyapunovFDeriv pData z (transformedGoodfellowVec pData z) = 0} ⊆ {eqPt} := by
    rintro z ⟨-, δ, hδ0, hδ⟩
    have hδ_G : ∀ t : ℝ, ∀ x : 𝒩, (δ t).2.1 x = 1 / 2 := fun t x ↦
      (goodfellowLyapunovFDeriv_transformedGoodfellowVec_eq_zero_iff hp_pos hp_sum
        (hδ t).1.1.1).mp (hδ t).1.2 x
    have hδ_F : ∀ t : ℝ, ∀ x : 𝒩, (δ t).1 x = pData x := fun t x ↦ by
      have hconst := (hasDerivAt_const t (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ hδ_G u x)
      have hsol : HasDerivAt (fun u : ℝ ↦ (δ u).2.1 x)
          ((transformedGoodfellowVec pData (δ t)).2.1 x) t :=
        (hasDerivAt_pi.mp (((ContinuousLinearMap.fst ℝ (𝒩 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (𝒩 → ℝ) ((𝒩 → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivAt
            t (hδ t).2)) x
      have hv0 := hsol.unique hconst
      rw [transformedGoodfellowVec_def] at hv0
      simp only [hδ_G t x] at hv0
      have hdiff := (mul_eq_zero.mp hv0).resolve_left (by norm_num :
        ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) ^ 2) ≠ 0)
      linarith [show pData x / (1 / 2 : ℝ) = 2 * pData x by ring,
        show (δ t).1 x / (1 - (1 / 2 : ℝ)) = 2 * (δ t).1 x by ring]
    have hδ_lam : ∀ t : ℝ, (δ t).2.2 = Real.log 2 := fun t ↦ by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty 𝒩)
      have hconst := (hasDerivAt_const t (pData x₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ hδ_F u x₀)
      have hsol : HasDerivAt (fun u : ℝ ↦ (δ u).1 x₀)
          ((transformedGoodfellowVec pData (δ t)).1 x₀) t :=
        (hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ (𝒩 → ℝ)
          ((𝒩 → ℝ) × ℝ)).hasFDerivAt.comp_hasDerivAt t (hδ t).2)) x₀
      have hv0 := hsol.unique hconst
      rw [transformedGoodfellowVec_def] at hv0
      have hFt := (mem_transformedGoodfellowDomain_iff.mp (hδ t).1.1.1).1 x₀
      have hzero := (mul_eq_zero.mp hv0).resolve_left (by
        nlinarith [sq_pos_of_pos hFt.1, sq_pos_of_pos (sub_pos.mpr hFt.2)])
      rw [hδ_G t x₀, show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv] at hzero
      linarith
    rw [Set.mem_singleton_iff, ← hδ0]
    ext x
    · exact hδ_F 0 x
    · exact hδ_G 0 x
    · exact hδ_lam 0
  have hcomp_lim := approachesSet_positiveLimitSet_of_isCompact htrap.1
    (fun t ht ↦ htrap.2.mem_of_isGlobalForwardODESol ⟨hz0_D, le_rfl⟩ hγ ht)
  have hlim_eq : PositiveLimitSet γ = {eqPt} := by
    apply Set.Subset.antisymm (hlim_sub.trans hM_sub)
    obtain ⟨w, hw⟩ := hcomp_lim.1
    have hwp : w = eqPt := Set.mem_singleton_iff.mp ((hlim_sub.trans hM_sub) hw)
    rintro u rfl; rwa [← hwp]
  exact approachesSet_singleton_iff.mp (hlim_eq ▸ hcomp_lim.2.2.2)

/-- Output-space projection of `goodfellow_convergence` matching `contents/theorems/GoodFellow.tex`:
`(F(θ(t)), G(φ(t))) → (pData, fun _ ↦ 1 / 2)` as `t → ∞`. -/
theorem goodfellow_convergence_outputs [Nontrivial 𝒩] {pData : 𝒩 → ℝ}
    (hp_pos : ∀ x, 0 < pData x) (hp_sum : ∑ x, pData x = 1)
    (θ₀ φ₀ : 𝒩 → ℝ) (lam₀ : ℝ)
    {θ φ : ℝ → 𝒩 → ℝ} {lam : ℝ → ℝ}
    (hη : ODE.IsGlobalForwardODESol (goodfellowLagrangeGDA pData) Set.univ (θ₀, φ₀, lam₀)
      (fun t ↦ (θ t, φ t, lam t))) :
    Tendsto (fun t ↦ (fun x ↦ Real.sigmoid (θ t x), fun x ↦ Real.sigmoid (φ t x)))
      atTop (𝓝 (pData, fun _ ↦ (1 / 2 : ℝ))) := by
  have hconv := (goodfellow_convergence hp_pos hp_sum θ₀ φ₀ lam₀).2 θ φ lam hη
  have hproj : Continuous (fun z : (𝒩 → ℝ) × (𝒩 → ℝ) × ℝ ↦ (z.1, z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact hproj.continuousAt.tendsto.comp hconv

end GoodfellowLagrange

end Papers.arxiv_2101_05248
