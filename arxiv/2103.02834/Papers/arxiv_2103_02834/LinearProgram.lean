module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Shu, "Causal Channels",
   arXiv:2103.02834 (v1), https://arxiv.org/abs/2103.02834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2103_02834.Defs

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Topology.Order.Compact

/-!
# Causal Channels: Fixed-Marginal Linear Programs and Strong Duality

Formalization of the fixed-`\mu` and fixed-`\nu` slice geometry (`causal2.tex`, Section 3,
lines 374–406) and the `\mu`-linear program `P_\mu` together with its unconstrained dual
formulation `f(\mu, \alpha)`, feasibility, compactness, weak duality, and strong duality
(`causal2.tex`, Section 5, Lemmas `lmma:bound_feas` and `lmma:dual_bound`, lines 647–700) from
Kevin Shu, *Causal Channels* (`arXiv:2103.02834v1`).

## Main declarations

* `condWeights`, `cond3Weights`, `jointWeights`: coordinate embeddings of conditional and joint
  distributions into real function spaces.
* `convex_muSlice`, `affine_intDist_muSlice`, `convex_intDist_muSlice`: convexity of the
  fixed-`\mu` slice `M_{\pi, \mu}` and linearity of `\phi_{\mathrm{int}}(\mu, \cdot)` in `\nu`.
* `convex_nuSlice`, `affine_intDist_nuSlice`, `convex_intDist_nuSlice`: convexity of the
  fixed-`\nu` slice `M_{\pi, \nu}` and linearity of `\phi_{\mathrm{int}}(\cdot, \nu)` in `\mu`.
* `muProgramVal`, `dualObj`: primal optimal value `\mathrm{val}(P_\mu)` and unconstrained dual
  objective `f(\mu, \alpha)`.
* `muSlice_nonempty_of_marginalX_eq`, `isCompact_muSlice`,
  `bddBelow_evalLinear_intDist_muSlice`, `bddAbove_evalLinear_intDist_muSlice`,
  `exists_isMinOn_evalLinear_intDist_muSlice`: feasibility, compactness, boundedness, and primal
  attainment for `P_\mu` (`Lemma \ref{lmma:bound_feas}` under `\mu_X = \pi_X`).
* `dualObj_le_evalLinear_intDist`, `dualObj_le_muProgramVal`, `exists_isMaxOn_dualObj`,
  `muProgramVal_eq_sSup_dualObj`: weak duality, dual attainment, and zero-gap strong duality
  `\mathrm{val}(P_\mu) = \max_\alpha f(\mu, \alpha)` (`Lemma \ref{lmma:dual_bound}`).

## Source correspondence

* `causal2.tex`, Section 3 (lines 374–406) and Section 5
  (`sec:linear-program`, Lemmas `\ref{lmma:bound_feas}` and `\ref{lmma:dual_bound}`,
  lines 647–700).

## Formalization notes

* Lemma `\ref{lmma:bound_feas}` (`causal2.tex:655-657`) states that `P_\mu` is feasible for every
  `\mu \in \mathcal{J}(\Omega, \Gamma)`; as shown in `marginalX_eq_of_mem_compatibleModels`,
  feasibility requires the marginal consistency condition `\mu_X = \pi_X` (which holds for all
  `(\mu, \nu) \in M_\pi`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2103_02834

open Convexity Finset
open scoped Matrix

section SliceGeometry

/-- For fixed `\mu`, the slice `M_{\pi, \mu}` embeds as a convex subset of
`(\Gamma \times \Omega) \to \Omega \to \mathbb{R}` (`causal2.tex:374-378`). -/
theorem convex_muSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) :
    Convex ℝ (cond3Weights '' muSlice π μ) := by
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
  let ν : CondDist Ω (Γ × Ω) := fun p ↦
    mkSimplex (fun z ↦ a * (ν₁ p).weights z + b * (ν₂ p).weights z)
      (fun z ↦ add_nonneg (mul_nonneg ha ((ν₁ p).weights_nonneg z))
        (mul_nonneg hb ((ν₂ p).weights_nonneg z)))
      (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, StdSimplex.total_of_fintype,
          mul_one, hab])
  refine ⟨ν, ?_, ?_⟩
  · rw [mem_muSlice_iff] at hν₁ hν₂ ⊢
    ext ⟨x, z⟩
    have h1 := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z)) hν₁
    have h2 := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z)) hν₂
    simp only [obsDist_apply, ν, mkSimplex_weights] at h1 h2 ⊢
    calc
      ∑ u : Γ, μ.weights (x, u) * (a * (ν₁ (u, x)).weights z + b * (ν₂ (u, x)).weights z)
        = a * (∑ u : Γ, μ.weights (x, u) * (ν₁ (u, x)).weights z) +
            b * (∑ u : Γ, μ.weights (x, u) * (ν₂ (u, x)).weights z) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = (a + b) * π.weights (x, z) := by rw [h1, h2]; ring
      _ = π.weights (x, z) := by rw [hab, one_mul]
  · ext p z
    simp [cond3Weights_apply, ν]

/-- For fixed `\mu`, the interventional map `\nu \mapsto \phi_{\mathrm{int}}(\mu, \nu)` is
linear in the coordinate weights of `\nu` (`causal2.tex:378`). -/
theorem affine_intDist_muSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : JointDist Ω Γ) (ν ν₁ ν₂ : CondDist Ω (Γ × Ω)) (a b : ℝ)
    (h : cond3Weights ν = a • cond3Weights ν₁ + b • cond3Weights ν₂) :
    condWeights (intDist μ ν) =
      a • condWeights (intDist μ ν₁) + b • condWeights (intDist μ ν₂) := by
  ext x z
  have hz : ∀ u : Γ, (ν (u, x)).weights z =
      a * (ν₁ (u, x)).weights z + b * (ν₂ (u, x)).weights z := fun u ↦ by
    simpa [cond3Weights_apply] using congrFun (congrFun h (u, x)) z
  simp only [condWeights_apply, intDist_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- The interventional image `\phi_{\mathrm{int}}(\mu, M_{\pi, \mu})` embeds as a convex subset
of `\Omega \to \Omega \to \mathbb{R}`. -/
theorem convex_intDist_muSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) :
    Convex ℝ (condWeights '' (intDist μ '' muSlice π μ)) := by
  rintro _ ⟨_, ⟨ν₁, hν₁, rfl⟩, rfl⟩ _ ⟨_, ⟨ν₂, hν₂, rfl⟩, rfl⟩ a b ha hb hab
  obtain ⟨ν, hν, hνeq⟩ :=
    convex_muSlice π μ ⟨ν₁, hν₁, rfl⟩ ⟨ν₂, hν₂, rfl⟩ ha hb hab
  refine ⟨intDist μ ν, ⟨ν, hν, rfl⟩, ?_⟩
  rw [affine_intDist_muSlice μ ν ν₁ ν₂ a b hνeq]

/-- For fixed `\nu`, the slice `M_{\pi, \nu}` embeds as a convex subset of
`\Omega \times \Gamma \to \mathbb{R}` (`causal2.tex:379`). -/
theorem convex_nuSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (ν : CondDist Ω (Γ × Ω)) :
    Convex ℝ (jointWeights '' nuSlice π ν) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
  let μ : JointDist Ω Γ :=
    mkSimplex (fun p ↦ a * μ₁.weights p + b * μ₂.weights p)
      (fun p ↦ add_nonneg (mul_nonneg ha (μ₁.weights_nonneg p))
        (mul_nonneg hb (μ₂.weights_nonneg p)))
      (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, StdSimplex.total_of_fintype,
          mul_one, hab])
  refine ⟨μ, ?_, ?_⟩
  · rw [mem_nuSlice_iff] at hμ₁ hμ₂ ⊢
    ext ⟨x, z⟩
    have h1 := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z)) hμ₁
    have h2 := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z)) hμ₂
    simp only [obsDist_apply, μ, mkSimplex_weights] at h1 h2 ⊢
    calc
      ∑ u : Γ, (a * μ₁.weights (x, u) + b * μ₂.weights (x, u)) * (ν (u, x)).weights z
        = a * (∑ u : Γ, μ₁.weights (x, u) * (ν (u, x)).weights z) +
            b * (∑ u : Γ, μ₂.weights (x, u) * (ν (u, x)).weights z) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = (a + b) * π.weights (x, z) := by rw [h1, h2]; ring
      _ = π.weights (x, z) := by rw [hab, one_mul]
  · ext p
    simp [jointWeights_apply, μ]

/-- For fixed `\nu`, the interventional map `\mu \mapsto \phi_{\mathrm{int}}(\mu, \nu)` is
linear in the coordinate weights of `\mu` (`causal2.tex:379`). -/
theorem affine_intDist_nuSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ μ₁ μ₂ : JointDist Ω Γ) (ν : CondDist Ω (Γ × Ω)) (a b : ℝ)
    (h : jointWeights μ = a • jointWeights μ₁ + b • jointWeights μ₂) :
    condWeights (intDist μ ν) =
      a • condWeights (intDist μ₁ ν) + b • condWeights (intDist μ₂ ν) := by
  ext x z
  have hu : ∀ u : Γ, (marginalU μ).weights u =
      a * (marginalU μ₁).weights u + b * (marginalU μ₂).weights u := fun u ↦ by
    simp only [marginalU_apply]
    have hx : ∀ x' : Ω, μ.weights (x', u) =
        a * μ₁.weights (x', u) + b * μ₂.weights (x', u) := fun x' ↦ by
      simpa [jointWeights_apply] using congrFun h (x', u)
    simp only [hx, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [condWeights_apply, intDist_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- The interventional image `\phi_{\mathrm{int}}(M_{\pi, \nu}, \nu)` embeds as a convex subset
of `\Omega \to \Omega \to \mathbb{R}`. -/
theorem convex_intDist_nuSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (ν : CondDist Ω (Γ × Ω)) :
    Convex ℝ (condWeights '' ((fun μ ↦ intDist μ ν) '' nuSlice π ν)) := by
  rintro _ ⟨_, ⟨μ₁, hμ₁, rfl⟩, rfl⟩ _ ⟨_, ⟨μ₂, hμ₂, rfl⟩, rfl⟩ a b ha hb hab
  obtain ⟨μ, hμ, hμeq⟩ :=
    convex_nuSlice π ν ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩ ha hb hab
  refine ⟨intDist μ ν, ⟨μ, hμ, rfl⟩, ?_⟩
  rw [affine_intDist_nuSlice μ μ₁ μ₂ ν a b hμeq]

end SliceGeometry

section MuLinearProgram

/-- Optimal value `\mathrm{val}(P_\mu) = \min_{\nu \in M_{\pi, \mu}}
L(\phi_{\mathrm{int}}(\mu, \nu))` of the fixed-`\mu` linear program (`causal2.tex:400-404`). -/
noncomputable def muProgramVal {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) (ℓ : Ω → Ω → ℝ) : ℝ :=
  sInf ((fun ν ↦ evalLinear ℓ (intDist μ ν)) '' muSlice π μ)

lemma muProgramVal_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) (ℓ : Ω → Ω → ℝ) :
    muProgramVal π μ ℓ = sInf ((fun ν ↦ evalLinear ℓ (intDist μ ν)) '' muSlice π μ) :=
  rfl

/-- Unconstrained dual objective `f(\mu, \alpha)` for the `\mu`-linear program `P_\mu`
(`causal2.tex:679-682`):
`f(\mu, \alpha) = \sum_{x, z} \pi_{x, z} \alpha_{x, z} +
\sum_{x, u} \min_{z \in \Omega} (\ell_{x, z} \mu_U(u) - \mu_{x, u} \alpha_{x, z})`. -/
noncomputable def dualObj {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) (ℓ : Ω → Ω → ℝ) (α : Ω → Ω → ℝ) : ℝ :=
  (∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z) +
    ∑ x : Ω, ∑ u : Γ,
      Finset.univ.inf' Finset.univ_nonempty
        (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z)

lemma dualObj_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) (ℓ : Ω → Ω → ℝ) (α : Ω → Ω → ℝ) :
    dualObj π μ ℓ α =
      (∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z) +
        ∑ x : Ω, ∑ u : Γ,
          Finset.univ.inf' Finset.univ_nonempty
            (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z) :=
  rfl

/-- **Feasibility of `P_\mu` (Lemma `lmma:bound_feas`, part 1; `causal2.tex:655-657`)**:
whenever `\mu_X = \pi_X`, lifting the observational conditional distribution `\eta` to
`\nu(z \mid u, x) = \eta(z \mid x)` yields an element of `M_{\pi, \mu}`. -/
theorem muSlice_nonempty_of_marginalX_eq {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ}
    (hmargin : ∀ x : Ω, (marginalX μ).weights x = (marginalX π).weights x) :
    (muSlice π μ).Nonempty := by
  refine ⟨fun p ↦ obsCondDist π p.2, ?_⟩
  rw [mem_muSlice_iff]
  ext ⟨x, z⟩
  simp only [obsDist_apply, ← Finset.sum_mul, ← marginalX_apply, hmargin x]
  by_cases hx : (marginalX π).weights x = 0
  · rw [hx, zero_mul]
    have hle : π.weights (x, z) ≤ (marginalX π).weights x := by
      rw [marginalX_apply]
      exact Finset.single_le_sum (fun z' _ ↦ π.weights_nonneg (x, z')) (Finset.mem_univ z)
    linarith [π.weights_nonneg (x, z)]
  · have hpos : 0 < (marginalX π).weights x :=
      lt_of_le_of_ne ((marginalX π).weights_nonneg x) (Ne.symm hx)
    rw [obsCondDist_apply_of_pos hpos z, mul_div_cancel₀ _ hx]

private lemma continuous_cond3Weights_apply {Ω Γ : Type*} [Finite Ω] (p : Γ × Ω) (z : Ω) :
    Continuous fun ν : CondDist Ω (Γ × Ω) ↦ (ν p).weights z :=
  (continuous_apply z).comp
    ((StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ Ω).continuous.comp (continuous_apply p))

private lemma continuous_cond3Weights {Ω Γ : Type*} [Finite Ω] :
    Continuous (cond3Weights : CondDist Ω (Γ × Ω) → (Γ × Ω) → Ω → ℝ) :=
  continuous_pi fun p ↦ continuous_pi fun z ↦ continuous_cond3Weights_apply p z

private lemma isClosed_muSlice_set {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) :
    IsClosed (muSlice π μ) := by
  have heq : muSlice π μ =
      ⋂ (p : Ω × Ω), {ν : CondDist Ω (Γ × Ω) |
        ∑ u : Γ, μ.weights (p.1, u) * (ν (u, p.1)).weights p.2 = π.weights p} := by
    ext ν
    simp only [mem_muSlice_iff, Set.mem_iInter, Set.mem_ofPred_eq, StdSimplex.ext_iff,
      Finsupp.ext_iff, Prod.forall, obsDist_apply]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun u _ ↦
    continuous_const.mul (continuous_cond3Weights_apply (u, p.1) p.2)

private lemma isCompact_muSlice_set {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) :
    IsCompact (muSlice π μ) :=
  (isClosed_muSlice_set π μ).isCompact

private lemma continuous_evalLinear_intDist {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : JointDist Ω Γ) (ℓ : Ω → Ω → ℝ) :
    Continuous fun ν : CondDist Ω (Γ × Ω) ↦ evalLinear ℓ (intDist μ ν) := by
  simp only [evalLinear_def, intDist_apply]
  exact continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun z _ ↦
    continuous_const.mul (continuous_finsetSum _ fun u _ ↦
      continuous_const.mul (continuous_cond3Weights_apply (u, x) z))

/-- **Compactness of `M_{\pi, \mu}` (Lemma `lmma:bound_feas`, part 2; `causal2.tex:655-657`)**:
the embedded slice `cond3Weights '' M_{\pi, \mu}` is compact. -/
theorem isCompact_muSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) :
    IsCompact (cond3Weights '' muSlice π μ) :=
  (isCompact_muSlice_set π μ).image continuous_cond3Weights

/-- The primal objective values of `P_\mu` are bounded below (`Lemma \ref{lmma:bound_feas}`). -/
theorem bddBelow_evalLinear_intDist_muSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) (ℓ : Ω → Ω → ℝ) :
    BddBelow ((fun ν ↦ evalLinear ℓ (intDist μ ν)) '' muSlice π μ) :=
  ((isCompact_muSlice_set π μ).image (continuous_evalLinear_intDist μ ℓ)).bddBelow

/-- The primal objective values of `P_\mu` are bounded above (`Lemma \ref{lmma:bound_feas}`). -/
theorem bddAbove_evalLinear_intDist_muSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (π : JointDist Ω Ω) (μ : JointDist Ω Γ) (ℓ : Ω → Ω → ℝ) :
    BddAbove ((fun ν ↦ evalLinear ℓ (intDist μ ν)) '' muSlice π μ) :=
  ((isCompact_muSlice_set π μ).image (continuous_evalLinear_intDist μ ℓ)).bddAbove

/-- **Primal attainment for `P_\mu` (`Lemma \ref{lmma:bound_feas}`)**: whenever `\mu_X = \pi_X`,
the linear objective `L(\phi_{\mathrm{int}}(\mu, \nu))` attains its minimum on `M_{\pi, \mu}`. -/
theorem exists_isMinOn_evalLinear_intDist_muSlice {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ} (ℓ : Ω → Ω → ℝ)
    (hmargin : ∀ x : Ω, (marginalX μ).weights x = (marginalX π).weights x) :
    ∃ ν ∈ muSlice π μ, IsMinOn (fun ν' ↦ evalLinear ℓ (intDist μ ν')) (muSlice π μ) ν :=
  (isCompact_muSlice_set π μ).exists_isMinOn (muSlice_nonempty_of_marginalX_eq hmargin)
    (continuous_evalLinear_intDist μ ℓ).continuousOn

/-- **Weak duality for `P_\mu`**: for every `\nu \in M_{\pi, \mu}` and every dual multiplier
`\alpha : \Omega \to \Omega \to \mathbb{R}`,
`f(\mu, \alpha) \le L(\phi_{\mathrm{int}}(\mu, \nu))`. -/
theorem dualObj_le_evalLinear_intDist {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ} {ν : CondDist Ω (Γ × Ω)}
    (hν : ν ∈ muSlice π μ) (ℓ α : Ω → Ω → ℝ) :
    dualObj π μ ℓ α ≤ evalLinear ℓ (intDist μ ν) := by
  rw [mem_muSlice_iff] at hν
  have hobs : ∀ x z : Ω, ∑ u : Γ, μ.weights (x, u) * (ν (u, x)).weights z = π.weights (x, z) :=
    fun x z ↦ by
      have hxz := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z)) hν
      simpa [obsDist_apply] using hxz
  have hrow : ∀ (x : Ω) (u : Γ),
      Finset.univ.inf' Finset.univ_nonempty
        (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z) ≤
      ∑ z : Ω, (ν (u, x)).weights z *
        (ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z) := by
    intro x u
    calc
      Finset.univ.inf' Finset.univ_nonempty
          (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z)
        = (∑ z : Ω, (ν (u, x)).weights z) *
            Finset.univ.inf' Finset.univ_nonempty
              (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z) := by
          rw [StdSimplex.total_of_fintype, one_mul]
      _ = ∑ z : Ω, (ν (u, x)).weights z *
            Finset.univ.inf' Finset.univ_nonempty
              (fun z' : Ω ↦ ℓ x z' * (marginalU μ).weights u - μ.weights (x, u) * α x z') :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ z : Ω, (ν (u, x)).weights z *
            (ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z) :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ z)) ((ν (u, x)).weights_nonneg z)
  have hsum :
      ∑ x : Ω, ∑ u : Γ,
        Finset.univ.inf' Finset.univ_nonempty
          (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z) ≤
      evalLinear ℓ (intDist μ ν) - ∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z := by
    calc
      ∑ x : Ω, ∑ u : Γ,
          Finset.univ.inf' Finset.univ_nonempty
            (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z)
        ≤ ∑ x : Ω, ∑ u : Γ, ∑ z : Ω, (ν (u, x)).weights z *
            (ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun u _ ↦ hrow x u
      _ = (∑ x : Ω, ∑ z : Ω, ℓ x z *
            ∑ u : Γ, (marginalU μ).weights u * (ν (u, x)).weights z) -
          ∑ x : Ω, ∑ z : Ω, (∑ u : Γ, μ.weights (x, u) * (ν (u, x)).weights z) * α x z := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ by ring
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = evalLinear ℓ (intDist μ ν) - ∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z := by
          simp only [evalLinear_def, intDist_apply, hobs]
  rw [dualObj_def]
  linarith

/-- **Weak duality for the optimal value of `P_\mu`**: whenever `M_{\pi, \mu}` is nonempty,
`f(\mu, \alpha) \le \mathrm{val}(P_\mu)` for all `\alpha`. -/
theorem dualObj_le_muProgramVal {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ} (hne : (muSlice π μ).Nonempty)
    (ℓ α : Ω → Ω → ℝ) :
    dualObj π μ ℓ α ≤ muProgramVal π μ ℓ := by
  rw [muProgramVal_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨ν, hν, rfl⟩
  exact dualObj_le_evalLinear_intDist hν ℓ α

private noncomputable def lpMatrix {Ω Γ : Type*} [DecidableEq Ω] [DecidableEq Γ]
    (μ : JointDist Ω Γ) : Matrix ((Γ × Ω) × Ω) ((Ω × Ω) ⊕ (Γ × Ω)) ℝ
  | ((u, x), z), Sum.inl (x', z') => if x = x' ∧ z = z' then -μ.weights (x, u) else 0
  | ((u, x), _), Sum.inr (u', x') => if u = u' ∧ x = x' then -(1 : ℝ) else 0

private noncomputable def lpRhs {Ω Γ : Type*}
    (μ : JointDist Ω Γ) (ℓ : Ω → Ω → ℝ) : (Γ × Ω) × Ω → ℝ :=
  fun p ↦ -(ℓ p.1.2 p.2 * (marginalU μ).weights p.1.1)

private noncomputable def lpCost {Ω Γ : Type*} (π : JointDist Ω Ω) : (Ω × Ω) ⊕ (Γ × Ω) → ℝ
  | Sum.inl p => -π.weights p
  | Sum.inr _ => -(1 : ℝ)

private lemma lpMatrix_mulVec_apply {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Ω] [DecidableEq Γ] (μ : JointDist Ω Γ)
    (xVec : (Ω × Ω) ⊕ (Γ × Ω) → ℝ) (u : Γ) (x z : Ω) :
    (lpMatrix μ *ᵥ xVec) ((u, x), z) =
      -μ.weights (x, u) * xVec (Sum.inl (x, z)) - xVec (Sum.inr (u, x)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lpMatrix]
  have h1 : (∑ q : Ω × Ω,
      (if x = q.1 ∧ z = q.2 then -μ.weights (x, u) else 0) * xVec (Sum.inl q)) =
      -μ.weights (x, u) * xVec (Sum.inl (x, z)) := by
    rw [Finset.sum_eq_single (x, z)
      (fun q _ hne ↦ by
        have hnot : ¬ (x = q.1 ∧ z = q.2) := fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
        simp [hnot])
      (by simp)]
    simp
  have h2 : (∑ r : Γ × Ω,
      (if u = r.1 ∧ x = r.2 then -(1 : ℝ) else 0) * xVec (Sum.inr r)) =
      -xVec (Sum.inr (u, x)) := by
    rw [Finset.sum_eq_single (u, x)
      (fun r _ hne ↦ by
        have hnot : ¬ (u = r.1 ∧ x = r.2) := fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
        simp [hnot])
      (by simp)]
    simp
  rw [h1, h2]
  ring

private lemma lpMatrix_transpose_mulVec_inl {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Ω] [DecidableEq Γ] (μ : JointDist Ω Γ)
    (yVec : (Γ × Ω) × Ω → ℝ) (x z : Ω) :
    ((lpMatrix μ)ᵀ *ᵥ yVec) (Sum.inl (x, z)) =
      -∑ u : Γ, μ.weights (x, u) * yVec ((u, x), z) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type, lpMatrix]
  calc
    ∑ u : Γ, ∑ x' : Ω, ∑ z' : Ω,
        (if x' = x ∧ z' = z then -μ.weights (x', u) else 0) * yVec ((u, x'), z')
      = ∑ u : Γ, (-μ.weights (x, u) * yVec ((u, x), z)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single x
            (fun x' _ hne ↦ Finset.sum_eq_zero fun z' _ ↦ by simp [hne])
            (by simp)]
          rw [Finset.sum_eq_single z
            (fun z' _ hne ↦ by simp [hne])
            (by simp)]
          simp
    _ = -∑ u : Γ, μ.weights (x, u) * yVec ((u, x), z) := by
          simp [Finset.sum_neg_distrib]

private lemma lpMatrix_transpose_mulVec_inr {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Ω] [DecidableEq Γ] (μ : JointDist Ω Γ)
    (yVec : (Γ × Ω) × Ω → ℝ) (u : Γ) (x : Ω) :
    ((lpMatrix μ)ᵀ *ᵥ yVec) (Sum.inr (u, x)) =
      -∑ z : Ω, yVec ((u, x), z) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type, lpMatrix]
  rw [Finset.sum_eq_single (a := u)
    (fun u' _ hne ↦ Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun z' _ ↦ by simp [hne])
    (by simp)]
  rw [Finset.sum_eq_single (a := x)
    (fun x' _ hne ↦ Finset.sum_eq_zero fun z' _ ↦ by simp [hne])
    (by simp)]
  simp [Finset.sum_neg_distrib]

private lemma exists_dualObj_eq_evalLinear_intDist {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [Nonempty Ω] {π : JointDist Ω Ω} {μ : JointDist Ω Γ}
    (hmargin : ∀ x : Ω, (marginalX μ).weights x = (marginalX π).weights x)
    (ℓ : Ω → Ω → ℝ) :
    ∃ (α : Ω → Ω → ℝ) (ν : CondDist Ω (Γ × Ω)),
      ν ∈ muSlice π μ ∧ dualObj π μ ℓ α = evalLinear ℓ (intDist μ ν) := by
  classical
  obtain ⟨ν₀, hν₀⟩ := muSlice_nonempty_of_marginalX_eq hmargin
  have hP : ∃ xVec : (Ω × Ω) ⊕ (Γ × Ω) → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (lpMatrix μ) (lpRhs μ ℓ) xVec := by
    refine ⟨Sum.elim (fun _ ↦ 0) (fun q ↦
      Finset.univ.inf' Finset.univ_nonempty (fun z ↦ ℓ q.2 z * (marginalU μ).weights q.1)), ?_⟩
    rintro ⟨⟨u, x⟩, z⟩
    rw [lpMatrix_mulVec_apply]
    simp only [lpRhs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_sub, neg_le_neg_iff]
    exact Finset.inf'_le (fun z' ↦ ℓ x z' * (marginalU μ).weights u) (Finset.mem_univ z)
  have hD : ∃ yVec : (Γ × Ω) × Ω → ℝ,
      LinearProgramming.IsUnrestrictedIneqDualFeasible (lpMatrix μ) (lpCost π) yVec := by
    refine ⟨fun p ↦ (ν₀ p.1).weights p.2, ⟨?_, fun p ↦ (ν₀ p.1).weights_nonneg p.2⟩⟩
    ext j
    rcases j with ⟨x, z⟩ | ⟨u, x⟩
    · rw [lpMatrix_transpose_mulVec_inl]
      rw [mem_muSlice_iff] at hν₀
      have hxz := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z)) hν₀
      simp only [obsDist_apply] at hxz
      simp [lpCost, hxz]
    · rw [lpMatrix_transpose_mulVec_inr]
      simp [lpCost]
  obtain ⟨xStar, yStar, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible hP hD
  let αStar : Ω → Ω → ℝ := fun x z ↦ xStar (Sum.inl (x, z))
  have hyNonneg : ∀ p : (Γ × Ω) × Ω, 0 ≤ yStar p := hyOpt.isUnrestrictedIneqDualFeasible.nonneg
  have hyEq := hyOpt.isUnrestrictedIneqDualFeasible.transpose_mulVec_eq
  have hySum : ∀ (u : Γ) (x : Ω), ∑ z : Ω, yStar ((u, x), z) = 1 := fun u x ↦ by
    have h := congrFun hyEq (Sum.inr (u, x))
    rw [lpMatrix_transpose_mulVec_inr] at h
    simp only [lpCost] at h
    linarith
  let νStar : CondDist Ω (Γ × Ω) := fun q ↦
    mkSimplex (fun z ↦ yStar (q, z)) (fun z ↦ hyNonneg (q, z)) (hySum q.1 q.2)
  have hνStar : νStar ∈ muSlice π μ := by
    rw [mem_muSlice_iff]
    ext ⟨x, z⟩
    have h := congrFun hyEq (Sum.inl (x, z))
    rw [lpMatrix_transpose_mulVec_inl] at h
    simp only [lpCost] at h
    simp only [obsDist_apply, νStar, mkSimplex_weights]
    linarith
  have hPrimalBound : -dualObj π μ ℓ αStar ≤ lpCost π ⬝ᵥ xStar := by
    have hβ : ∀ (x : Ω) (u : Γ),
        xStar (Sum.inr (u, x)) ≤
          Finset.univ.inf' Finset.univ_nonempty
            (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * αStar x z) := by
      intro x u
      refine Finset.le_inf' _ _ fun z _ ↦ ?_
      have hfeas := hxOpt.isUnrestrictedIneqPrimalFeasible.le_mulVec ((u, x), z)
      rw [lpMatrix_mulVec_apply] at hfeas
      simp only [lpRhs] at hfeas
      dsimp only [αStar]
      linarith
    have hdot : lpCost π ⬝ᵥ xStar =
        -(∑ x : Ω, ∑ z : Ω, π.weights (x, z) * αStar x z) -
          ∑ x : Ω, ∑ u : Γ, xStar (Sum.inr (u, x)) := by
      simp only [dotProduct, Fintype.sum_sum_type, lpCost, Fintype.sum_prod_type]
      have h1 : (∑ x : Ω, ∑ z : Ω, -π.weights (x, z) * xStar (Sum.inl (x, z))) =
          -(∑ x : Ω, ∑ z : Ω, π.weights (x, z) * αStar x z) := by
        simp [αStar, Finset.sum_neg_distrib]
      have h2 : (∑ u : Γ, ∑ x : Ω, -(1 : ℝ) * xStar (Sum.inr (u, x))) =
          -(∑ x : Ω, ∑ u : Γ, xStar (Sum.inr (u, x))) := by
        rw [Finset.sum_comm]
        simp [Finset.sum_neg_distrib]
      rw [h1, h2]
      ring
    rw [hdot, dualObj_def]
    have hsum : ∑ x : Ω, ∑ u : Γ, xStar (Sum.inr (u, x)) ≤
        ∑ x : Ω, ∑ u : Γ,
          Finset.univ.inf' Finset.univ_nonempty
            (fun z : Ω ↦ ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * αStar x z) :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun u _ ↦ hβ x u
    linarith
  have hDualVal : lpRhs μ ℓ ⬝ᵥ yStar = -evalLinear ℓ (intDist μ νStar) := by
    simp only [dotProduct, lpRhs, Fintype.sum_prod_type, evalLinear_def, intDist_apply, νStar,
      mkSimplex_weights]
    calc
      ∑ u : Γ, ∑ x : Ω, ∑ z : Ω,
          -(ℓ x z * (marginalU μ).weights u) * yStar ((u, x), z)
        = -(∑ x : Ω, ∑ z : Ω, ∑ u : Γ,
            ℓ x z * ((marginalU μ).weights u * yStar ((u, x), z))) := by
          rw [Finset.sum_comm]
          simp only [neg_mul, Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
      _ = -(∑ x : Ω, ∑ z : Ω,
            ℓ x z * ∑ u : Γ, (marginalU μ).weights u * yStar ((u, x), z)) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
          exact (Finset.mul_sum _ _ _).symm
  have hWeak := dualObj_le_evalLinear_intDist hνStar ℓ αStar
  refine ⟨αStar, νStar, hνStar, ?_⟩
  linarith

/-- **Dual attainment for `P_\mu` (`Lemma \ref{lmma:dual_bound}`, part 1;
`causal2.tex:684-686`)**: whenever `\mu_X = \pi_X`, there exists
`\alpha^* : \Omega \to \Omega \to \mathbb{R}` maximizing `f(\mu, \alpha)` over all `\alpha`. -/
theorem exists_isMaxOn_dualObj {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ}
    (hmargin : ∀ x : Ω, (marginalX μ).weights x = (marginalX π).weights x)
    (ℓ : Ω → Ω → ℝ) :
    ∃ α : Ω → Ω → ℝ, IsMaxOn (dualObj π μ ℓ) Set.univ α := by
  obtain ⟨αStar, νStar, hνStar, heq⟩ := exists_dualObj_eq_evalLinear_intDist hmargin ℓ
  refine ⟨αStar, fun α _ ↦ ?_⟩
  exact (dualObj_le_evalLinear_intDist hνStar ℓ α).trans_eq heq.symm

/-- **Strong duality for `P_\mu` (`Lemma \ref{lmma:dual_bound}`, part 2; `causal2.tex:684-686`)**:
whenever `\mu_X = \pi_X`, `\mathrm{val}(P_\mu) = \sup_{\alpha} f(\mu, \alpha)`. -/
theorem muProgramVal_eq_sSup_dualObj {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ}
    (hmargin : ∀ x : Ω, (marginalX μ).weights x = (marginalX π).weights x)
    (ℓ : Ω → Ω → ℝ) :
    muProgramVal π μ ℓ = sSup (Set.range (dualObj π μ ℓ)) := by
  obtain ⟨αStar, νStar, hνStar, heq⟩ := exists_dualObj_eq_evalLinear_intDist hmargin ℓ
  have hPVal : muProgramVal π μ ℓ = dualObj π μ ℓ αStar := by
    refine le_antisymm ?_ (dualObj_le_muProgramVal ⟨νStar, hνStar⟩ ℓ αStar)
    rw [muProgramVal_def, heq]
    exact csInf_le (bddBelow_evalLinear_intDist_muSlice π μ ℓ) ⟨νStar, hνStar, rfl⟩
  have hDVal : sSup (Set.range (dualObj π μ ℓ)) = dualObj π μ ℓ αStar := by
    have hbdd : BddAbove (Set.range (dualObj π μ ℓ)) :=
      ⟨evalLinear ℓ (intDist μ νStar), by
        rintro _ ⟨α, rfl⟩; exact dualObj_le_evalLinear_intDist hνStar ℓ α⟩
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup hbdd ⟨αStar, rfl⟩)
    rintro _ ⟨α, rfl⟩
    exact (dualObj_le_evalLinear_intDist hνStar ℓ α).trans_eq heq.symm
  rw [hPVal, hDVal]

end MuLinearProgram

end Papers.arxiv_2103_02834
