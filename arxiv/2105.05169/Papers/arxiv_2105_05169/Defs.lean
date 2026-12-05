module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, "Generalized Nonlocal Robin Laplacian on Arbitrary
   Domains", arXiv:2105.05169 (v1), https://arxiv.org/abs/2105.05169, DOI:
   https://doi.org/10.1007/s00013-021-01663-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05169.Prelims

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Nonlocal Robin Pre-Forms, Closed Forms, and Laplacian Realizations (`arXiv:2105.05169`, §§3–4)

Nonlocal Robin pre-forms $(\mathcal{E}_{\kappa,\theta}, E)$ (`main.tex:244–252`), closed
symmetric nonlocal Robin forms $(\overline{\mathcal{E}}_{\kappa,\theta}, \mathfrak{D})$
(`main.tex:429–440`), reference Dirichlet/Neumann/local-Robin forms, and self-adjoint
realizations of the generalized nonlocal Robin Laplacian $\Delta_{\kappa,\theta}$ on
$L^2(\Omega)$ (`main.tex:470–490`) from Ait Oussaid, Akhlil, Ben Aadi, and El Ouali,
*Generalized Nonlocal Robin Laplacian on Arbitrary Domains* (`arXiv:2105.05169v1`).

## Main declarations

* `preDomainW1p`, `preDomain`, `preDomainEquiv`, `testFunction_mem_preDomain`, `dense_preDomain`,
  `nonlocalRobinPreForm` (`main.tex:244–252`).
* `closedDomainW1p`, `closedDomain`, `closedDomainEquiv`, `preDomain_le_closedDomain`,
  `dense_closedDomain`, `nonlocalRobinClosedForm`, `nonlocalRobinClosedForm_extends_preForm`
  (`main.tex:429–440`).
* `dirichletLaplacianForm`, `neumannLaplacianForm`, `classicalNeumannForm`,
  `classicalNeumannForm_eq_neumannLaplacianForm`, `localRobinClosedForm`.
* `nonlocalRobinOperator`, `nonlocalRobinLaplacian`, `nonlocalRobinSemigroup`,
  `nonlocalRobinResolvent`, `isSelfAdjoint_nonlocalRobinOperator`,
  `nonlocalRobinSemigroup_generator_eq`, `nonlocalRobinOperator_weak_laplacian`
  (`main.tex:476–490`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

/-! ### Section 3: Nonlocal Robin pre-form $(\mathcal{E}_{\kappa,\theta}, E)$
(`main.tex:244–252`) -/

section NonlocalRobinPreForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma submodule_coe_add {M : Type*} [AddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} (a b : S) : ((a + b : S) : M) = a.1 + b.1 := rfl

private lemma submodule_coe_sub {M : Type*} [AddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} (a b : S) : ((a - b : S) : M) = a.1 - b.1 := rfl

private lemma submodule_coe_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    {S : Submodule ℝ M} (c : ℝ) (a : S) : ((c • a : S) : M) = c • a.1 := rfl

private lemma linearEquiv_map_sub {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] (e : M₁ ≃ₗ[ℝ] M₂) (x y : M₁) :
    e (x - y) = e x - e y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, e.map_add, ← neg_one_smul ℝ y, e.map_smul, neg_one_smul]

private lemma w1p_value_sub {Ω : Opens E} (u v : W1p volume Ω 2) :
    W1p.value (u - v) = W1p.value u - W1p.value v := by
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
    ContinuousLinearMap.map_sub]

private lemma integral_mul_add_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g₁ g₂ : α → ℝ} (hf : MemLp f 2 μ) (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) :
    ∫ x, f x * (g₁ x + g₂ x) ∂μ = ∫ x, f x * g₁ x ∂μ + ∫ x, f x * g₂ x ∂μ := by
  simp_rw [mul_add]; exact integral_add (hf.integrable_mul hg₁) (hf.integrable_mul hg₂)

private lemma integral_mul_smul_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) (f g : α → ℝ) :
    ∫ x, f x * (c * g x) ∂μ = c * ∫ x, f x * g x ∂μ := by
  simp_rw [show ∀ x, f x * (c * g x) = c * (f x * g x) from fun _ ↦ by ring]
  exact integral_const_mul c _

private lemma preDomainW1p_zero_mem (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) :
    ∃ hu : (0 : W1p volume Ω 2) ∈ Analysis.h1ContCompact Ω,
      MemLp (contBoundaryTrace Ω ⟨0, hu⟩) 2 κ ∧ MemLp (contJump Ω ⟨0, hu⟩) 2 θ := by
  refine ⟨(Analysis.h1ContCompact Ω).zero_mem, ?_⟩
  change MemLp (contBoundaryTrace Ω 0) 2 κ ∧ MemLp (contJump Ω 0) 2 θ
  rw [contBoundaryTrace_zero, contJump_zero]; exact ⟨MemLp.zero, MemLp.zero⟩

private lemma preDomainW1p_add_mem (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) {u v : W1p volume Ω 2}
    (hu0 : ∃ hu : u ∈ Analysis.h1ContCompact Ω,
      MemLp (contBoundaryTrace Ω ⟨u, hu⟩) 2 κ ∧ MemLp (contJump Ω ⟨u, hu⟩) 2 θ)
    (hv0 : ∃ hv : v ∈ Analysis.h1ContCompact Ω,
      MemLp (contBoundaryTrace Ω ⟨v, hv⟩) 2 κ ∧ MemLp (contJump Ω ⟨v, hv⟩) 2 θ) :
    ∃ h : u + v ∈ Analysis.h1ContCompact Ω,
      MemLp (contBoundaryTrace Ω ⟨u + v, h⟩) 2 κ ∧ MemLp (contJump Ω ⟨u + v, h⟩) 2 θ := by
  rcases hu0 with ⟨hu, hku, htu⟩; rcases hv0 with ⟨hv, hkv, htv⟩
  refine ⟨(Analysis.h1ContCompact Ω).add_mem hu hv, ?_, ?_⟩
  · change MemLp (contBoundaryTrace Ω (⟨u, hu⟩ + ⟨v, hv⟩)) 2 κ
    rw [contBoundaryTrace_add]; exact hku.add hkv
  · change MemLp (contJump Ω (⟨u, hu⟩ + ⟨v, hv⟩)) 2 θ
    rw [contJump_add]; exact htu.add htv

private lemma preDomainW1p_smul_mem (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (c : ℝ) {u : W1p volume Ω 2}
    (hu0 : ∃ hu : u ∈ Analysis.h1ContCompact Ω,
      MemLp (contBoundaryTrace Ω ⟨u, hu⟩) 2 κ ∧ MemLp (contJump Ω ⟨u, hu⟩) 2 θ) :
    ∃ h : c • u ∈ Analysis.h1ContCompact Ω,
      MemLp (contBoundaryTrace Ω ⟨c • u, h⟩) 2 κ ∧ MemLp (contJump Ω ⟨c • u, h⟩) 2 θ := by
  rcases hu0 with ⟨hu, hku, htu⟩
  refine ⟨(Analysis.h1ContCompact Ω).smul_mem c hu, ?_, ?_⟩
  · change MemLp (contBoundaryTrace Ω (c • ⟨u, hu⟩)) 2 κ
    rw [contBoundaryTrace_smul]; exact hku.const_smul c
  · change MemLp (contJump Ω (c • ⟨u, hu⟩)) 2 θ
    rw [contJump_smul]; exact htu.const_smul c

/-- Sobolev pre-domain $E \subseteq H^1(\Omega) \cap C_c(\overline{\Omega})$ (`main.tex:244`). -/
def preDomainW1p (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : Submodule ℝ (W1p volume Ω 2) where
  carrier := {u | ∃ hu : u ∈ Analysis.h1ContCompact Ω,
    MemLp (contBoundaryTrace Ω ⟨u, hu⟩) 2 κ ∧ MemLp (contJump Ω ⟨u, hu⟩) 2 θ}
  zero_mem' := preDomainW1p_zero_mem Ω κ θ
  add_mem' := preDomainW1p_add_mem Ω κ θ
  smul_mem' := preDomainW1p_smul_mem Ω κ θ

@[simp] theorem mem_preDomainW1p_iff {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {u : W1p volume Ω 2} :
    u ∈ preDomainW1p Ω κ θ ↔
      ∃ hu : u ∈ Analysis.h1ContCompact Ω,
        MemLp (contBoundaryTrace Ω ⟨u, hu⟩) 2 κ ∧ MemLp (contJump Ω ⟨u, hu⟩) 2 θ := by rfl

/-- Pre-domain $E \subseteq L^2(\Omega)$ (`main.tex:244`). -/
def preDomain (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : Submodule ℝ (L2Omega Ω) :=
  Submodule.map (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
    (preDomainW1p Ω κ θ)

@[simp] theorem mem_preDomain_iff {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {f : L2Omega Ω} :
    f ∈ preDomain Ω κ θ ↔ ∃ u : W1p volume Ω 2, u ∈ preDomainW1p Ω κ θ ∧ W1p.value u = f := by
  change (∃ u : W1p volume Ω 2, u ∈ preDomainW1p Ω κ θ ∧ TauCeti.W1p.valueL u = f) ↔ _
  simp_rw [TauCeti.W1p.valueL_apply]

theorem value_mem_preDomain {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {u : W1p volume Ω 2} (hu : u ∈ preDomainW1p Ω κ θ) :
    W1p.value u ∈ preDomain Ω κ θ :=
  mem_preDomain_iff.mpr ⟨u, hu, rfl⟩

/-- Linear equivalence between `preDomainW1p Ω κ θ` and `preDomain Ω κ θ`. -/
def preDomainEquiv (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : preDomainW1p Ω κ θ ≃ₗ[ℝ] preDomain Ω κ θ :=
  (preDomainW1p Ω κ θ).equivMapOfInjective
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap (valueL_injective Ω)

@[simp] theorem preDomainEquiv_apply_coe {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (u : preDomainW1p Ω κ θ) :
    ((preDomainEquiv Ω κ θ u : preDomain Ω κ θ) : L2Omega Ω) = W1p.value u.1 :=
  TauCeti.W1p.valueL_apply u.1

@[simp] theorem preDomainEquiv_symm_value {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {u : W1p volume Ω 2} (hu : u ∈ preDomainW1p Ω κ θ) :
    (preDomainEquiv Ω κ θ).symm ⟨W1p.value u, value_mem_preDomain hu⟩ = ⟨u, hu⟩ := by
  apply (preDomainEquiv Ω κ θ).injective
  rw [LinearEquiv.apply_symm_apply]
  exact SetLike.coe_eq_coe.mp (preDomainEquiv_apply_coe κ θ ⟨u, hu⟩).symm

attribute [local irreducible] preDomainEquiv

/-- Every test function $\varphi \in \mathcal{D}(\Omega)$ belongs to `preDomain Ω κ θ` for
all measures $\kappa, \theta$. -/
theorem testFunction_mem_preDomain {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (φ : 𝓓(Ω, ℝ)) :
    W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) ∈ preDomain Ω κ θ := by
  obtain ⟨hmem, hzero⟩ := testFunction_mem_h1ContCompact_and_zero_on_boundary φ
  have hb0 : contBoundaryTrace Ω ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, hmem⟩ = 0 :=
    funext fun z ↦ by rw [contBoundaryTrace_apply, hzero z, Pi.zero_apply]
  have hj0 : contJump Ω ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, hmem⟩ = 0 :=
    funext fun q ↦ by simp only [contJump_apply, hb0, Pi.zero_apply, sub_self]
  exact value_mem_preDomain (mem_preDomainW1p_iff.mpr ⟨hmem, hb0 ▸ MemLp.zero, hj0 ▸ MemLp.zero⟩)

/-- `preDomain Ω κ θ` is always dense in $L^2(\Omega)$. -/
theorem dense_preDomain (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : Dense (preDomain Ω κ θ : Set (L2Omega Ω)) :=
  (dense_range_testFunction_l2 Ω).mono <| by
    rintro _ ⟨φ, rfl⟩; exact testFunction_mem_preDomain κ θ φ

private abbrev preTrace (Ω : Opens E) {κ : Measure (Boundary Ω)} {θ : Measure (OffDiagBoundary Ω)}
    (u : preDomainW1p Ω κ θ) : Analysis.h1ContCompact Ω :=
  ⟨u.1, (mem_preDomainW1p_iff.mp u.2).choose⟩

private lemma preTrace_add {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (u v : preDomainW1p Ω κ θ) :
    preTrace Ω (u + v) = preTrace Ω u + preTrace Ω v :=
  SetLike.coe_eq_coe.mp (submodule_coe_add u v)

private lemma preTrace_smul {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (c : ℝ) (u : preDomainW1p Ω κ θ) :
    preTrace Ω (c • u) = c • preTrace Ω u :=
  SetLike.coe_eq_coe.mp (submodule_coe_smul c u)

private def preFormW1pVal (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (u v : preDomainW1p Ω κ θ) : ℝ :=
  ⟪W1p.gradient u.1, W1p.gradient v.1⟫_ℝ +
    ∫ z, contBoundaryTrace Ω (preTrace Ω u) z * contBoundaryTrace Ω (preTrace Ω v) z ∂κ +
    ∫ q, contJump Ω (preTrace Ω u) q * contJump Ω (preTrace Ω v) q ∂θ

private lemma preFormW1p_map_add_right (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (u v₁ v₂ : preDomainW1p Ω κ θ) :
    preFormW1pVal Ω κ θ u (v₁ + v₂) =
      preFormW1pVal Ω κ θ u v₁ + preFormW1pVal Ω κ θ u v₂ := by
  dsimp only [preFormW1pVal]
  rw [preTrace_add, contBoundaryTrace_add, contJump_add, submodule_coe_add, W1p.gradient_add,
    inner_add_right]
  simp only [Pi.add_apply]
  rw [integral_mul_add_of_memLp (mem_preDomainW1p_iff.mp u.2).choose_spec.1
      (mem_preDomainW1p_iff.mp v₁.2).choose_spec.1 (mem_preDomainW1p_iff.mp v₂.2).choose_spec.1,
    integral_mul_add_of_memLp (mem_preDomainW1p_iff.mp u.2).choose_spec.2
      (mem_preDomainW1p_iff.mp v₁.2).choose_spec.2 (mem_preDomainW1p_iff.mp v₂.2).choose_spec.2]
  ring

private lemma preFormW1p_map_smul_right (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (u : preDomainW1p Ω κ θ) (c : ℝ)
    (v : preDomainW1p Ω κ θ) :
    preFormW1pVal Ω κ θ u (c • v) = c • preFormW1pVal Ω κ θ u v := by
  dsimp only [preFormW1pVal]
  rw [preTrace_smul, contBoundaryTrace_smul, contJump_smul, submodule_coe_smul, w1p_gradient_smul,
    real_inner_smul_right]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_mul_smul_fn c (contBoundaryTrace Ω (preTrace Ω u))
      (contBoundaryTrace Ω (preTrace Ω v)),
    integral_mul_smul_fn c (contJump Ω (preTrace Ω u)) (contJump Ω (preTrace Ω v))]
  ring

private lemma preFormW1p_symm_val (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (u v : preDomainW1p Ω κ θ) :
    preFormW1pVal Ω κ θ u v = preFormW1pVal Ω κ θ v u := by
  dsimp only [preFormW1pVal]
  rw [real_inner_comm (W1p.gradient u.1)]
  simp_rw [mul_comm (contBoundaryTrace Ω (preTrace Ω u) _), mul_comm (contJump Ω (preTrace Ω u) _)]

private lemma preFormW1p_map_add_left (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (u₁ u₂ v : preDomainW1p Ω κ θ) :
    preFormW1pVal Ω κ θ (u₁ + u₂) v =
      preFormW1pVal Ω κ θ u₁ v + preFormW1pVal Ω κ θ u₂ v := by
  rw [preFormW1p_symm_val, preFormW1p_map_add_right, preFormW1p_symm_val Ω κ θ v u₁,
    preFormW1p_symm_val Ω κ θ v u₂]

private lemma preFormW1p_map_smul_left (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (c : ℝ) (u v : preDomainW1p Ω κ θ) :
    preFormW1pVal Ω κ θ (c • u) v = c • preFormW1pVal Ω κ θ u v := by
  rw [preFormW1p_symm_val, preFormW1p_map_smul_right, preFormW1p_symm_val]

private def preFormW1p (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) :
    preDomainW1p Ω κ θ →ₗ[ℝ] preDomainW1p Ω κ θ →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := preFormW1pVal Ω κ θ u
      map_add' := preFormW1p_map_add_right Ω κ θ u
      map_smul' := preFormW1p_map_smul_right Ω κ θ u }
  map_add' u₁ u₂ := LinearMap.ext (preFormW1p_map_add_left Ω κ θ u₁ u₂)
  map_smul' c u := LinearMap.ext (preFormW1p_map_smul_left Ω κ θ c u)

@[simp] private lemma preFormW1p_apply (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (u v : preDomainW1p Ω κ θ) :
    preFormW1p Ω κ θ u v = preFormW1pVal Ω κ θ u v := rfl

/-- The nonlocal Robin pre-form $\mathcal{E}_{\kappa,\theta}$ on $E \subseteq L^2(\Omega)$
(`main.tex:251`). -/
def nonlocalRobinPreForm (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) :
    preDomain Ω κ θ →ₗ[ℝ] preDomain Ω κ θ →ₗ[ℝ] ℝ :=
  (preFormW1p Ω κ θ).compl₂ (preDomainEquiv Ω κ θ).symm.toLinearMap |>.comp
    (preDomainEquiv Ω κ θ).symm.toLinearMap

theorem nonlocalRobinPreForm_apply_w1p {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) {u v : W1p volume Ω 2}
    (hu : u ∈ preDomainW1p Ω κ θ) (hv : v ∈ preDomainW1p Ω κ θ)
    (hcc_u : u ∈ Analysis.h1ContCompact Ω) (hcc_v : v ∈ Analysis.h1ContCompact Ω) :
    nonlocalRobinPreForm Ω κ θ ⟨W1p.value u, value_mem_preDomain hu⟩
      ⟨W1p.value v, value_mem_preDomain hv⟩ =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
        ∫ z, contBoundaryTrace Ω ⟨u, hcc_u⟩ z * contBoundaryTrace Ω ⟨v, hcc_v⟩ z ∂κ +
        ∫ q, contJump Ω ⟨u, hcc_u⟩ q * contJump Ω ⟨v, hcc_v⟩ q ∂θ := by
  dsimp only [nonlocalRobinPreForm]
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
    preDomainEquiv_symm_value hu, preDomainEquiv_symm_value hv, preFormW1p_apply]
  rfl

theorem nonlocalRobinPreForm_symm {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (f g : preDomain Ω κ θ) :
    nonlocalRobinPreForm Ω κ θ f g = nonlocalRobinPreForm Ω κ θ g f := by
  dsimp only [nonlocalRobinPreForm]
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe, preFormW1p_apply]
  exact preFormW1p_symm_val Ω κ θ _ _

theorem nonlocalRobinPreForm_nonneg {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (f : preDomain Ω κ θ) :
    0 ≤ nonlocalRobinPreForm Ω κ θ f f := by
  dsimp only [nonlocalRobinPreForm]
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe, preFormW1p_apply]
  dsimp only [preFormW1pVal]
  refine add_nonneg (add_nonneg real_inner_self_nonneg ?_) ?_
  · exact integral_nonneg fun _ ↦ mul_self_nonneg _
  · exact integral_nonneg fun _ ↦ mul_self_nonneg _

end NonlocalRobinPreForm

/-! ### Sections 3 & 4: Closed nonlocal Robin form and Laplacian realization (`main.tex:429–490`) -/

section NonlocalRobinClosedForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurableSet_rqc_ne_contBoundaryTrace {Ω : Opens E}
    (u : Analysis.h1ContCompact Ω) :
    MeasurableSet {z : Boundary Ω |
      ¬ ∀ hx : z.1 ∈ frontier (Ω : Set E),
        Analysis.rqcRep Ω ⟨(u : W1p volume Ω 2), Analysis.h1ContCompact_le_h1Tilde Ω u.2⟩ z.1 =
          contBoundaryTrace Ω u ⟨z.1, hx⟩} := by
  have heq : {z : Boundary Ω |
      ¬ ∀ hx : z.1 ∈ frontier (Ω : Set E),
        Analysis.rqcRep Ω ⟨(u : W1p volume Ω 2), Analysis.h1ContCompact_le_h1Tilde Ω u.2⟩ z.1 =
          contBoundaryTrace Ω u ⟨z.1, hx⟩} =
      {z : Boundary Ω |
        rqcBoundaryTrace Ω ⟨(u : W1p volume Ω 2), Analysis.h1ContCompact_le_h1Tilde Ω u.2⟩ z ≠
          contBoundaryTrace Ω u z} := by
    ext z; simp
  rw [heq]
  exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω _)
    (measurable_contBoundaryTrace Ω u)).compl

private lemma memLp_two_and_tendsto_of_cauchy_and_subseq_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∫ x, (f m x - f n x) ^ 2 ∂μ < ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x))) :
    MemLp g 2 μ ∧ Tendsto (fun n ↦ ∫ x, (f n x - g x) ^ 2 ∂μ) atTop (𝓝 0) := by
  let F : ℕ → Lp ℝ 2 μ := fun n ↦ (hf n).toLp (f n)
  have hnorm_sq (m n : ℕ) : ‖F m - F n‖ ^ 2 = ∫ x, (f m x - f n x) ^ 2 ∂μ := by
    rw [l2_norm_sq_eq_integral (F m - F n)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F m) (F n), (hf m).coeFn_toLp, (hf n).coeFn_toLp]
      with x hsub hm hn
    rw [hsub, Pi.sub_apply, hm, hn]
  have hFc : CauchySeq F := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hlt : ‖F m - F n‖ ^ 2 < ε ^ 2 := (hnorm_sq m n).trans_lt (hN m hm n hn)
    nlinarith [norm_nonneg (F m - F n)]
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hFc
  obtain ⟨ψ, hψ, hG_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hG.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hgG : g =ᵐ[μ] G := by
    filter_upwards [hae, hG_ae, ae_all_iff.mpr fun j ↦ (hf (φ (ψ j))).coeFn_toLp]
      with x hfx hGx hcoe
    exact tendsto_nhds_unique ((hfx.comp hψ.tendsto_atTop).congr fun j ↦ (hcoe j).symm) hGx
  have hg_mem : MemLp g 2 μ := (Lp.memLp G).ae_eq hgG.symm
  have hG_eq : hg_mem.toLp g = G := Lp.ext (hg_mem.coeFn_toLp.trans hgG)
  refine ⟨hg_mem, ?_⟩
  have h0 : Tendsto (fun n ↦ ‖F n - G‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hG).pow 2
  refine h0.congr fun n ↦ ?_
  rw [← hG_eq, l2_norm_sq_eq_integral (F n - hg_mem.toLp g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (F n) (hg_mem.toLp g), (hf n).coeFn_toLp, hg_mem.coeFn_toLp]
    with x hsub hn hg'
  rw [hsub, Pi.sub_apply, hn, hg']

theorem rqcBoundaryTrace_zero_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    (rqcBoundaryTrace Ω 0 =ᵐ[κ] 0) ∧ (rqcJump Ω 0 =ᵐ[θ] 0) := by
  have hrqe : Analysis.RelQuasiEverywhere Ω (fun x ↦ Analysis.rqcRep Ω 0 x = 0) := by
    have hae0 :
        ⇑(W1p.value (0 : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)] fun _ ↦ (0 : ℝ) := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    exact Analysis.rqc_eq_rqe_of_ae_eq (Analysis.h1Tilde Ω).zero_mem
      (Analysis.h1Tilde Ω).zero_mem (Analysis.isRelQuasiContinuous_rqcRep Ω 0)
      (Analysis.IsRelQuasiContinuous.const Ω 0) (Analysis.rqcRep_ae_eq Ω 0).symm hae0
      EventuallyEq.rfl
  have hmeas : MeasurableSet {z : Boundary Ω | ¬ Analysis.rqcRep Ω 0 z.1 = 0} := by
    simp_rw [← rqcBoundaryTrace_apply]
    exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω 0)
      (measurable_const (a := (0 : ℝ)))).compl
  obtain ⟨hk, _, hth⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm hmeas hrqe
  refine ⟨hk.mono fun z hz ↦ by rw [rqcBoundaryTrace_apply, hz, Pi.zero_apply],
    hth.mono fun q ⟨h1, h2⟩ ↦ by
      rw [rqcJump_apply, rqcBoundaryTrace_apply, rqcBoundaryTrace_apply, h1, h2, sub_self,
        Pi.zero_apply]⟩

theorem rqcBoundaryTrace_add_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u v : Analysis.h1Tilde Ω) :
    (rqcBoundaryTrace Ω (u + v) =ᵐ[κ] rqcBoundaryTrace Ω u + rqcBoundaryTrace Ω v) ∧
      (rqcJump Ω (u + v) =ᵐ[θ] rqcJump Ω u + rqcJump Ω v) := by
  have hae_sum : ⇑(W1p.value ((u + v : Analysis.h1Tilde Ω) : W1p volume Ω 2)) =ᵐ[
      volume.restrict (Ω : Set E)]
      fun x ↦ Analysis.rqcRep Ω u x + Analysis.rqcRep Ω v x := by
    filter_upwards [TauCeti.W1p.value_add_ae (u : W1p volume Ω 2) (v : W1p volume Ω 2),
      (Analysis.rqcRep_ae_eq Ω u).symm, (Analysis.rqcRep_ae_eq Ω v).symm] with x hadd hu hv
    rw [AddMemClass.coe_add, hadd, Pi.add_apply, hu, hv]
  have hrqe := Analysis.rqc_eq_rqe_of_ae_eq (u + v).2 (u + v).2
    (Analysis.isRelQuasiContinuous_rqcRep Ω (u + v))
    ((Analysis.isRelQuasiContinuous_rqcRep Ω u).add (Analysis.isRelQuasiContinuous_rqcRep Ω v))
    (Analysis.rqcRep_ae_eq Ω (u + v)).symm hae_sum EventuallyEq.rfl
  have hmeas : MeasurableSet {z : Boundary Ω |
      ¬ Analysis.rqcRep Ω (u + v) z.1 = Analysis.rqcRep Ω u z.1 + Analysis.rqcRep Ω v z.1} := by
    simp_rw [← rqcBoundaryTrace_apply]
    exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω (u + v))
      ((measurable_rqcBoundaryTrace Ω u).add (measurable_rqcBoundaryTrace Ω v))).compl
  obtain ⟨hk, _, hth⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm hmeas hrqe
  refine ⟨hk.mono fun z hz ↦ by simp only [Pi.add_apply, rqcBoundaryTrace_apply]; exact hz,
    hth.mono fun q ⟨h1, h2⟩ ↦ ?_⟩
  simp only [Pi.add_apply, rqcJump_apply, rqcBoundaryTrace_apply]; rw [h1, h2]; ring

theorem rqcBoundaryTrace_smul_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (c : ℝ) (u : Analysis.h1Tilde Ω) :
    (rqcBoundaryTrace Ω (c • u) =ᵐ[κ] c • rqcBoundaryTrace Ω u) ∧
      (rqcJump Ω (c • u) =ᵐ[θ] c • rqcJump Ω u) := by
  have hae_smul : ⇑(W1p.value ((c • u : Analysis.h1Tilde Ω) : W1p volume Ω 2)) =ᵐ[
      volume.restrict (Ω : Set E)] fun x ↦ c * Analysis.rqcRep Ω u x := by
    filter_upwards [TauCeti.W1p.value_smul_ae c (u : W1p volume Ω 2),
      (Analysis.rqcRep_ae_eq Ω u).symm] with x hsm hu
    rw [SetLike.val_smul, hsm, Pi.smul_apply, hu, smul_eq_mul]
  have hrqe := Analysis.rqc_eq_rqe_of_ae_eq (c • u).2 (c • u).2
    (Analysis.isRelQuasiContinuous_rqcRep Ω (c • u))
    ((Analysis.isRelQuasiContinuous_rqcRep Ω u).smul c)
    (Analysis.rqcRep_ae_eq Ω (c • u)).symm hae_smul EventuallyEq.rfl
  have hmeas : MeasurableSet {z : Boundary Ω |
      ¬ Analysis.rqcRep Ω (c • u) z.1 = c * Analysis.rqcRep Ω u z.1} := by
    simp_rw [← rqcBoundaryTrace_apply]
    exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω (c • u))
      ((measurable_rqcBoundaryTrace Ω u).const_mul c)).compl
  obtain ⟨hk, _, hth⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm hmeas hrqe
  refine ⟨hk.mono fun z hz ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, rqcBoundaryTrace_apply]; exact hz,
    hth.mono fun q ⟨h1, h2⟩ ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, rqcJump_apply, rqcBoundaryTrace_apply]; rw [h1, h2]; ring

theorem rqcBoundaryTrace_sub_ae {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u v : Analysis.h1Tilde Ω) :
    (rqcBoundaryTrace Ω (u - v) =ᵐ[κ] rqcBoundaryTrace Ω u - rqcBoundaryTrace Ω v) ∧
      (rqcJump Ω (u - v) =ᵐ[θ] rqcJump Ω u - rqcJump Ω v) := by
  obtain ⟨hk_add, ht_add⟩ := rqcBoundaryTrace_add_ae hsym hadm u (-v)
  obtain ⟨hk_neg, ht_neg⟩ := rqcBoundaryTrace_smul_ae hsym hadm (-1 : ℝ) v
  rw [neg_one_smul] at hk_neg ht_neg
  refine ⟨?_, ?_⟩
  · filter_upwards [sub_eq_add_neg u v ▸ hk_add, hk_neg] with z h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, Pi.sub_apply]; ring
  · filter_upwards [sub_eq_add_neg u v ▸ ht_add, ht_neg] with q h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, Pi.sub_apply]; ring

private lemma closedDomainW1p_zero_mem {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    ∃ hu : (0 : W1p volume Ω 2) ∈ Analysis.h1Tilde Ω,
      MemLp (rqcBoundaryTrace Ω ⟨0, hu⟩) 2 κ ∧ MemLp (rqcJump Ω ⟨0, hu⟩) 2 θ := by
  obtain ⟨hk0, ht0⟩ := rqcBoundaryTrace_zero_ae hsym hadm
  exact ⟨(Analysis.h1Tilde Ω).zero_mem, MemLp.zero.ae_eq hk0.symm, MemLp.zero.ae_eq ht0.symm⟩

private lemma closedDomainW1p_add_mem {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {u v : W1p volume Ω 2}
    (hu0 : ∃ hu : u ∈ Analysis.h1Tilde Ω,
      MemLp (rqcBoundaryTrace Ω ⟨u, hu⟩) 2 κ ∧ MemLp (rqcJump Ω ⟨u, hu⟩) 2 θ)
    (hv0 : ∃ hv : v ∈ Analysis.h1Tilde Ω,
      MemLp (rqcBoundaryTrace Ω ⟨v, hv⟩) 2 κ ∧ MemLp (rqcJump Ω ⟨v, hv⟩) 2 θ) :
    ∃ h : u + v ∈ Analysis.h1Tilde Ω,
      MemLp (rqcBoundaryTrace Ω ⟨u + v, h⟩) 2 κ ∧ MemLp (rqcJump Ω ⟨u + v, h⟩) 2 θ := by
  rcases hu0 with ⟨hu, hku, htu⟩; rcases hv0 with ⟨hv, hkv, htv⟩
  obtain ⟨hk, ht⟩ := rqcBoundaryTrace_add_ae hsym hadm ⟨u, hu⟩ ⟨v, hv⟩
  exact ⟨(Analysis.h1Tilde Ω).add_mem hu hv, (hku.add hkv).ae_eq hk.symm,
    (htu.add htv).ae_eq ht.symm⟩

private lemma closedDomainW1p_smul_mem {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (c : ℝ) {u : W1p volume Ω 2}
    (hu0 : ∃ hu : u ∈ Analysis.h1Tilde Ω,
      MemLp (rqcBoundaryTrace Ω ⟨u, hu⟩) 2 κ ∧ MemLp (rqcJump Ω ⟨u, hu⟩) 2 θ) :
    ∃ h : c • u ∈ Analysis.h1Tilde Ω,
      MemLp (rqcBoundaryTrace Ω ⟨c • u, h⟩) 2 κ ∧ MemLp (rqcJump Ω ⟨c • u, h⟩) 2 θ := by
  rcases hu0 with ⟨hu, hku, htu⟩
  obtain ⟨hk, ht⟩ := rqcBoundaryTrace_smul_ae hsym hadm c ⟨u, hu⟩
  exact ⟨(Analysis.h1Tilde Ω).smul_mem c hu, (hku.const_smul c).ae_eq hk.symm,
    (htu.const_smul c).ae_eq ht.symm⟩

/-- Closed Sobolev domain $\mathfrak{D}_{\kappa,\theta} \subseteq \widetilde{H}^1(\Omega)$
(`main.tex:432`, with coefficient $1$ matching `main.tex:251`). -/
def closedDomainW1p (Ω : Opens E) (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) :
    Submodule ℝ (W1p volume Ω 2) where
  carrier := {u | ∃ hu : u ∈ Analysis.h1Tilde Ω,
    MemLp (rqcBoundaryTrace Ω ⟨u, hu⟩) 2 κ ∧ MemLp (rqcJump Ω ⟨u, hu⟩) 2 θ}
  zero_mem' := closedDomainW1p_zero_mem hsym hadm
  add_mem' := closedDomainW1p_add_mem hsym hadm
  smul_mem' := closedDomainW1p_smul_mem hsym hadm

@[simp] theorem mem_closedDomainW1p_iff {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} {u : W1p volume Ω 2} :
    u ∈ closedDomainW1p Ω κ θ hsym hadm ↔
      ∃ hu : u ∈ Analysis.h1Tilde Ω,
        MemLp (rqcBoundaryTrace Ω ⟨u, hu⟩) 2 κ ∧ MemLp (rqcJump Ω ⟨u, hu⟩) 2 θ := by rfl

/-- Closed domain $\mathfrak{D}_{\kappa,\theta} \subseteq L^2(\Omega)$ (`main.tex:432`). -/
def closedDomain (Ω : Opens E) (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) :
    Submodule ℝ (L2Omega Ω) :=
  Submodule.map (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
    (closedDomainW1p Ω κ θ hsym hadm)

@[simp] theorem mem_closedDomain_iff {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} {f : L2Omega Ω} :
    f ∈ closedDomain Ω κ θ hsym hadm ↔
      ∃ u : W1p volume Ω 2, u ∈ closedDomainW1p Ω κ θ hsym hadm ∧ W1p.value u = f := by
  change (∃ u : W1p volume Ω 2,
    u ∈ closedDomainW1p Ω κ θ hsym hadm ∧ TauCeti.W1p.valueL u = f) ↔ _
  simp_rw [TauCeti.W1p.valueL_apply]

theorem value_mem_closedDomain {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} {u : W1p volume Ω 2}
    (hu : u ∈ closedDomainW1p Ω κ θ hsym hadm) :
    W1p.value u ∈ closedDomain Ω κ θ hsym hadm :=
  mem_closedDomain_iff.mpr ⟨u, hu, rfl⟩

/-- Linear equivalence between `closedDomainW1p` and `closedDomain`. -/
def closedDomainEquiv (Ω : Opens E) (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ) :
    closedDomainW1p Ω κ θ hsym hadm ≃ₗ[ℝ] closedDomain Ω κ θ hsym hadm :=
  (closedDomainW1p Ω κ θ hsym hadm).equivMapOfInjective
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap (valueL_injective Ω)

@[simp] theorem closedDomainEquiv_apply_coe {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u : closedDomainW1p Ω κ θ hsym hadm) :
    ((closedDomainEquiv Ω κ θ hsym hadm u : closedDomain Ω κ θ hsym hadm) : L2Omega Ω) =
      W1p.value u.1 :=
  TauCeti.W1p.valueL_apply u.1

@[simp] theorem closedDomainEquiv_symm_value {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} {u : W1p volume Ω 2}
    (hu : u ∈ closedDomainW1p Ω κ θ hsym hadm) :
    (closedDomainEquiv Ω κ θ hsym hadm).symm ⟨W1p.value u, value_mem_closedDomain hu⟩ =
      ⟨u, hu⟩ := by
  apply (closedDomainEquiv Ω κ θ hsym hadm).injective
  rw [LinearEquiv.apply_symm_apply]
  exact SetLike.coe_eq_coe.mp (closedDomainEquiv_apply_coe hsym hadm ⟨u, hu⟩).symm

attribute [local irreducible] closedDomainEquiv

/-- Under `IsAdmissiblePair κ θ`, `preDomain Ω κ θ ≤ closedDomain Ω κ θ`. -/
theorem preDomain_le_closedDomain {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    preDomain Ω κ θ ≤ closedDomain Ω κ θ hsym hadm := by
  intro f hf
  obtain ⟨u, hu_pre, rfl⟩ := mem_preDomain_iff.mp hf
  obtain ⟨hu_cc, hku, htu⟩ := mem_preDomainW1p_iff.mp hu_pre
  let u_t : Analysis.h1Tilde Ω := ⟨u, Analysis.h1ContCompact_le_h1Tilde Ω hu_cc⟩
  obtain ⟨hk, _, hth⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm
    (measurableSet_rqc_ne_contBoundaryTrace ⟨u, hu_cc⟩) (rqcBoundaryTrace_eq_cont_rqe ⟨u, hu_cc⟩)
  have hk_ae : rqcBoundaryTrace Ω u_t =ᵐ[κ] contBoundaryTrace Ω ⟨u, hu_cc⟩ :=
    hk.mono fun z hz ↦ by rw [rqcBoundaryTrace_apply]; exact hz z.2
  have hth_ae : rqcJump Ω u_t =ᵐ[θ] contJump Ω ⟨u, hu_cc⟩ :=
    hth.mono fun q ⟨h1, h2⟩ ↦ by
      simp only [rqcJump_apply, contJump_apply, rqcBoundaryTrace_apply]; rw [h1 q.1.1.2, h2 q.1.2.2]
  exact value_mem_closedDomain
    (mem_closedDomainW1p_iff.mpr ⟨u_t.2, hku.ae_eq hk_ae.symm, htu.ae_eq hth_ae.symm⟩)

/-- `closedDomain Ω κ θ` is dense in $L^2(\Omega)$. -/
theorem dense_closedDomain {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    Dense (closedDomain Ω κ θ hsym hadm : Set (L2Omega Ω)) :=
  (dense_preDomain Ω κ θ).mono (preDomain_le_closedDomain hsym hadm)

private abbrev closedTilde (Ω : Opens E) {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} (u : closedDomainW1p Ω κ θ hsym hadm) : Analysis.h1Tilde Ω :=
  ⟨u.1, (mem_closedDomainW1p_iff.mp u.2).choose⟩

private lemma closedTilde_add {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} (u v : closedDomainW1p Ω κ θ hsym hadm) :
    closedTilde Ω (u + v) = closedTilde Ω u + closedTilde Ω v :=
  SetLike.coe_eq_coe.mp (submodule_coe_add u v)

private lemma closedTilde_sub {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} (u v : closedDomainW1p Ω κ θ hsym hadm) :
    closedTilde Ω (u - v) = closedTilde Ω u - closedTilde Ω v :=
  SetLike.coe_eq_coe.mp (submodule_coe_sub u v)

private lemma closedTilde_smul {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} (c : ℝ) (u : closedDomainW1p Ω κ θ hsym hadm) :
    closedTilde Ω (c • u) = c • closedTilde Ω u :=
  SetLike.coe_eq_coe.mp (submodule_coe_smul c u)

private def closedFormW1pVal (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u v : closedDomainW1p Ω κ θ hsym hadm) : ℝ :=
  ⟪W1p.gradient u.1, W1p.gradient v.1⟫_ℝ +
    ∫ z, rqcBoundaryTrace Ω (closedTilde Ω u) z * rqcBoundaryTrace Ω (closedTilde Ω v) z ∂κ +
    ∫ q, rqcJump Ω (closedTilde Ω u) q * rqcJump Ω (closedTilde Ω v) q ∂θ

private lemma closedFormW1p_symm_val (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u v : closedDomainW1p Ω κ θ hsym hadm) :
    closedFormW1pVal Ω κ θ hsym hadm u v = closedFormW1pVal Ω κ θ hsym hadm v u := by
  dsimp only [closedFormW1pVal]
  rw [real_inner_comm (W1p.gradient u.1)]
  simp_rw [mul_comm (rqcBoundaryTrace Ω (closedTilde Ω u) _),
    mul_comm (rqcJump Ω (closedTilde Ω u) _)]

private lemma closedFormW1p_map_add_right (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u v₁ v₂ : closedDomainW1p Ω κ θ hsym hadm) :
    closedFormW1pVal Ω κ θ hsym hadm u (v₁ + v₂) =
      closedFormW1pVal Ω κ θ hsym hadm u v₁ + closedFormW1pVal Ω κ θ hsym hadm u v₂ := by
  obtain ⟨hk, ht⟩ := rqcBoundaryTrace_add_ae hsym hadm (closedTilde Ω v₁) (closedTilde Ω v₂)
  have hk_int : ∫ z, rqcBoundaryTrace Ω (closedTilde Ω u) z *
      rqcBoundaryTrace Ω (closedTilde Ω (v₁ + v₂)) z ∂κ =
      ∫ z, rqcBoundaryTrace Ω (closedTilde Ω u) z *
        (rqcBoundaryTrace Ω (closedTilde Ω v₁) z + rqcBoundaryTrace Ω (closedTilde Ω v₂) z) ∂κ :=
    integral_congr_ae (hk.mono fun z hz ↦ by
      dsimp only; rw [closedTilde_add, hz, Pi.add_apply])
  have ht_int : ∫ q, rqcJump Ω (closedTilde Ω u) q *
      rqcJump Ω (closedTilde Ω (v₁ + v₂)) q ∂θ =
      ∫ q, rqcJump Ω (closedTilde Ω u) q *
        (rqcJump Ω (closedTilde Ω v₁) q + rqcJump Ω (closedTilde Ω v₂) q) ∂θ :=
    integral_congr_ae (ht.mono fun q hq ↦ by
      dsimp only; rw [closedTilde_add, hq, Pi.add_apply])
  dsimp only [closedFormW1pVal]
  rw [hk_int, ht_int, submodule_coe_add, W1p.gradient_add, inner_add_right,
    integral_mul_add_of_memLp (mem_closedDomainW1p_iff.mp u.2).choose_spec.1
      (mem_closedDomainW1p_iff.mp v₁.2).choose_spec.1
      (mem_closedDomainW1p_iff.mp v₂.2).choose_spec.1,
    integral_mul_add_of_memLp (mem_closedDomainW1p_iff.mp u.2).choose_spec.2
      (mem_closedDomainW1p_iff.mp v₁.2).choose_spec.2
      (mem_closedDomainW1p_iff.mp v₂.2).choose_spec.2]
  ring

private lemma closedFormW1p_map_smul_right (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u : closedDomainW1p Ω κ θ hsym hadm) (c : ℝ)
    (v : closedDomainW1p Ω κ θ hsym hadm) :
    closedFormW1pVal Ω κ θ hsym hadm u (c • v) =
      c • closedFormW1pVal Ω κ θ hsym hadm u v := by
  obtain ⟨hk, ht⟩ := rqcBoundaryTrace_smul_ae hsym hadm c (closedTilde Ω v)
  have hk_int : ∫ z, rqcBoundaryTrace Ω (closedTilde Ω u) z *
      rqcBoundaryTrace Ω (closedTilde Ω (c • v)) z ∂κ =
      c * ∫ z, rqcBoundaryTrace Ω (closedTilde Ω u) z *
        rqcBoundaryTrace Ω (closedTilde Ω v) z ∂κ := by
    rw [← integral_mul_smul_fn c (rqcBoundaryTrace Ω (closedTilde Ω u))
      (rqcBoundaryTrace Ω (closedTilde Ω v))]
    exact integral_congr_ae (hk.mono fun z hz ↦ by
      dsimp only; rw [closedTilde_smul, hz, Pi.smul_apply, smul_eq_mul])
  have ht_int : ∫ q, rqcJump Ω (closedTilde Ω u) q * rqcJump Ω (closedTilde Ω (c • v)) q ∂θ =
      c * ∫ q, rqcJump Ω (closedTilde Ω u) q * rqcJump Ω (closedTilde Ω v) q ∂θ := by
    rw [← integral_mul_smul_fn c (rqcJump Ω (closedTilde Ω u)) (rqcJump Ω (closedTilde Ω v))]
    exact integral_congr_ae (ht.mono fun q hq ↦ by
      dsimp only; rw [closedTilde_smul, hq, Pi.smul_apply, smul_eq_mul])
  dsimp only [closedFormW1pVal]
  rw [hk_int, ht_int, submodule_coe_smul, w1p_gradient_smul, real_inner_smul_right, smul_eq_mul]
  ring

private lemma closedFormW1p_map_add_left (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u₁ u₂ v : closedDomainW1p Ω κ θ hsym hadm) :
    closedFormW1pVal Ω κ θ hsym hadm (u₁ + u₂) v =
      closedFormW1pVal Ω κ θ hsym hadm u₁ v + closedFormW1pVal Ω κ θ hsym hadm u₂ v := by
  rw [closedFormW1p_symm_val, closedFormW1p_map_add_right,
    closedFormW1p_symm_val Ω κ θ hsym hadm v u₁, closedFormW1p_symm_val Ω κ θ hsym hadm v u₂]

private lemma closedFormW1p_map_smul_left (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (c : ℝ) (u v : closedDomainW1p Ω κ θ hsym hadm) :
    closedFormW1pVal Ω κ θ hsym hadm (c • u) v =
      c • closedFormW1pVal Ω κ θ hsym hadm u v := by
  rw [closedFormW1p_symm_val, closedFormW1p_map_smul_right, closedFormW1p_symm_val]

private def closedFormW1p (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    closedDomainW1p Ω κ θ hsym hadm →ₗ[ℝ] closedDomainW1p Ω κ θ hsym hadm →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := closedFormW1pVal Ω κ θ hsym hadm u
      map_add' := closedFormW1p_map_add_right Ω κ θ hsym hadm u
      map_smul' := closedFormW1p_map_smul_right Ω κ θ hsym hadm u }
  map_add' u₁ u₂ := LinearMap.ext (closedFormW1p_map_add_left Ω κ θ hsym hadm u₁ u₂)
  map_smul' c u := LinearMap.ext (closedFormW1p_map_smul_left Ω κ θ hsym hadm c u)

@[simp] private lemma closedFormW1p_apply (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u v : closedDomainW1p Ω κ θ hsym hadm) :
    closedFormW1p Ω κ θ hsym hadm u v = closedFormW1pVal Ω κ θ hsym hadm u v := rfl

private lemma closedFormW1p_sub_self (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u v : closedDomainW1p Ω κ θ hsym hadm) :
    closedFormW1pVal Ω κ θ hsym hadm (u - v) (u - v) =
      ‖W1p.gradient (u.1 - v.1)‖ ^ 2 +
        ∫ z, (rqcBoundaryTrace Ω (closedTilde Ω u) z -
          rqcBoundaryTrace Ω (closedTilde Ω v) z) ^ 2 ∂κ +
        ∫ q, (rqcJump Ω (closedTilde Ω u) q - rqcJump Ω (closedTilde Ω v) q) ^ 2 ∂θ := by
  obtain ⟨hk, ht⟩ := rqcBoundaryTrace_sub_ae hsym hadm (closedTilde Ω u) (closedTilde Ω v)
  have hk' : ∫ z, rqcBoundaryTrace Ω (closedTilde Ω (u - v)) z *
      rqcBoundaryTrace Ω (closedTilde Ω (u - v)) z ∂κ =
      ∫ z, (rqcBoundaryTrace Ω (closedTilde Ω u) z -
        rqcBoundaryTrace Ω (closedTilde Ω v) z) ^ 2 ∂κ :=
    integral_congr_ae (hk.mono fun z hz ↦ by
      dsimp only; rw [closedTilde_sub, hz, Pi.sub_apply, ← sq])
  have ht' : ∫ q, rqcJump Ω (closedTilde Ω (u - v)) q * rqcJump Ω (closedTilde Ω (u - v)) q ∂θ =
      ∫ q, (rqcJump Ω (closedTilde Ω u) q - rqcJump Ω (closedTilde Ω v) q) ^ 2 ∂θ :=
    integral_congr_ae (ht.mono fun q hq ↦ by
      dsimp only; rw [closedTilde_sub, hq, Pi.sub_apply, ← sq])
  dsimp only [closedFormW1pVal]
  rw [hk', ht', submodule_coe_sub, real_inner_self_eq_norm_sq]

private lemma nonlocalRobinClosedForm_symm_aux (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (f g : closedDomain Ω κ θ hsym hadm) :
    (((closedFormW1p Ω κ θ hsym hadm).compl₂
      (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap).comp
      (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap) f g =
    (((closedFormW1p Ω κ θ hsym hadm).compl₂
      (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap).comp
      (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap) g f := by
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe, closedFormW1p_apply]
  exact closedFormW1p_symm_val Ω κ θ hsym hadm _ _

private lemma nonlocalRobinClosedForm_nonneg_aux (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (f : closedDomain Ω κ θ hsym hadm) :
    0 ≤ (((closedFormW1p Ω κ θ hsym hadm).compl₂
      (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap).comp
      (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap) f f := by
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe, closedFormW1p_apply]
  dsimp only [closedFormW1pVal]
  refine add_nonneg (add_nonneg real_inner_self_nonneg ?_) ?_
  · exact integral_nonneg fun _ ↦ mul_self_nonneg _
  · exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Measurability of the boundary non-convergence set of a sequence of r.q.c. representatives. -/
theorem measurableSet_not_tendsto_rqcRep {Ω : Opens E} (v : ℕ → Analysis.h1Tilde Ω)
    (v₀ : Analysis.h1Tilde Ω) :
    MeasurableSet {z : Boundary Ω |
      ¬ Tendsto (fun k ↦ Analysis.rqcRep Ω (v k) z.1) atTop (𝓝 (Analysis.rqcRep Ω v₀ z.1))} := by
  simp_rw [← rqcBoundaryTrace_apply]
  have heq : {z : Boundary Ω |
      ¬ Tendsto (fun k ↦ rqcBoundaryTrace Ω (v k) z) atTop (𝓝 (rqcBoundaryTrace Ω v₀ z))} =
      ⋃ m : ℕ, ⋂ N : ℕ, ⋃ k ≥ N,
        {z : Boundary Ω | (1 : ℝ) / ((m : ℝ) + 1) ≤
          |rqcBoundaryTrace Ω (v k) z - rqcBoundaryTrace Ω v₀ z|} := by
    ext z
    simp only [Metric.tendsto_atTop, Real.dist_eq, not_forall, not_exists, not_lt,
      mem_iUnion, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨ε, hε, hbad⟩ ↦ let ⟨m, hm⟩ := exists_nat_one_div_lt hε
      ⟨m, fun N ↦ let ⟨k, hkN, hge⟩ := hbad N; ⟨k, hkN, hm.le.trans hge⟩⟩,
      fun ⟨m, hbad⟩ ↦ ⟨1 / ((m : ℝ) + 1), by positivity, hbad⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.biUnion (to_countable _) fun k _ ↦
      measurableSet_le measurable_const (_root_.continuous_abs.measurable.comp
        ((measurable_rqcBoundaryTrace Ω (v k)).sub (measurable_rqcBoundaryTrace Ω v₀)))

private lemma closedDomainW1p_complete_step {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (u : ℕ → closedDomainW1p Ω κ θ hsym hadm)
    (hcf : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(u m).1 - (u n).1‖ ^ 2 +
        ∫ z, (rqcBoundaryTrace Ω (closedTilde Ω (u m)) z -
          rqcBoundaryTrace Ω (closedTilde Ω (u n)) z) ^ 2 ∂κ +
        ∫ q, (rqcJump Ω (closedTilde Ω (u m)) q -
          rqcJump Ω (closedTilde Ω (u n)) q) ^ 2 ∂θ < ε) :
    ∃ w : closedDomainW1p Ω κ θ hsym hadm,
      Tendsto (fun n ↦ ‖(u n).1 - w.1‖ ^ 2 +
        ∫ z, (rqcBoundaryTrace Ω (closedTilde Ω (u n)) z -
          rqcBoundaryTrace Ω (closedTilde Ω w) z) ^ 2 ∂κ +
        ∫ q, (rqcJump Ω (closedTilde Ω (u n)) q -
          rqcJump Ω (closedTilde Ω w) q) ^ 2 ∂θ) atTop (𝓝 0) := by
  have hu_cauchy : CauchySeq (fun n ↦ (u n).1) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcf (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hN m hm n hn
    have hnn1 : 0 ≤ ∫ z, (rqcBoundaryTrace Ω (closedTilde Ω (u m)) z -
        rqcBoundaryTrace Ω (closedTilde Ω (u n)) z) ^ 2 ∂κ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ q, (rqcJump Ω (closedTilde Ω (u m)) q -
        rqcJump Ω (closedTilde Ω (u n)) q) ^ 2 ∂θ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hlt : ‖(u m).1 - (u n).1‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg ((u m).1 - (u n).1)]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hw_tilde : w ∈ Analysis.h1Tilde Ω :=
    (Analysis.h1Tilde Ω).isClosed.mem_of_tendsto hw
      (Eventually.of_forall fun n ↦ (closedTilde Ω (u n)).2)
  obtain ⟨φ, hφ, hrqe⟩ := Analysis.exists_subseq_tendsto_rqe
    (u := fun n ↦ closedTilde Ω (u n)) (u₀ := ⟨w, hw_tilde⟩)
    (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hw)
  obtain ⟨hk_lim_raw, _, hth_lim⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm
    (measurableSet_not_tendsto_rqcRep (fun k ↦ closedTilde Ω (u (φ k))) ⟨w, hw_tilde⟩) hrqe
  have hk_lim : ∀ᵐ z ∂κ, Tendsto (fun k ↦ rqcBoundaryTrace Ω (closedTilde Ω (u (φ k))) z) atTop
      (𝓝 (rqcBoundaryTrace Ω ⟨w, hw_tilde⟩ z)) :=
    hk_lim_raw.mono fun z hz ↦ by simpa only [rqcBoundaryTrace_apply] using hz
  have hth_jump : ∀ᵐ q ∂θ, Tendsto (fun k ↦ rqcJump Ω (closedTilde Ω (u (φ k))) q) atTop
      (𝓝 (rqcJump Ω ⟨w, hw_tilde⟩ q)) :=
    hth_lim.mono fun q ⟨h1, h2⟩ ↦ by
      simp only [rqcJump_apply, rqcBoundaryTrace_apply]; exact h1.sub h2
  obtain ⟨hw_k, htk⟩ := memLp_two_and_tendsto_of_cauchy_and_subseq_ae
    (fun n ↦ (mem_closedDomainW1p_iff.mp (u n).2).choose_spec.1)
    (fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcf ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      have hnn2 : 0 ≤ ∫ q, (rqcJump Ω (closedTilde Ω (u m)) q -
          rqcJump Ω (closedTilde Ω (u n)) q) ^ 2 ∂θ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖(u m).1 - (u n).1‖])
    hφ hk_lim
  obtain ⟨hw_t, htt⟩ := memLp_two_and_tendsto_of_cauchy_and_subseq_ae
    (fun n ↦ (mem_closedDomainW1p_iff.mp (u n).2).choose_spec.2)
    (fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcf ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      have hnn1 : 0 ≤ ∫ z, (rqcBoundaryTrace Ω (closedTilde Ω (u m)) z -
          rqcBoundaryTrace Ω (closedTilde Ω (u n)) z) ^ 2 ∂κ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖(u m).1 - (u n).1‖])
    hφ hth_jump
  refine ⟨⟨w, mem_closedDomainW1p_iff.mpr ⟨hw_tilde, hw_k, hw_t⟩⟩, ?_⟩
  have hw_norm : Tendsto (fun n ↦ ‖(u n).1 - w‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw).pow 2
  simpa using (hw_norm.add htk).add htt

private lemma nonlocalRobinClosedForm_isClosed_aux (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (f : ℕ → closedDomain Ω κ θ hsym hadm)
    (hcf : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (((closedFormW1p Ω κ θ hsym hadm).compl₂
        (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap).comp
        (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap) (f m - f n) (f m - f n) +
        ‖((f m - f n : closedDomain Ω κ θ hsym hadm) : L2Omega Ω)‖ ^ 2 < ε) :
    ∃ g : closedDomain Ω κ θ hsym hadm, Tendsto (fun n ↦
      (((closedFormW1p Ω κ θ hsym hadm).compl₂
        (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap).comp
        (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap) (f n - g) (f n - g) +
        ‖((f n - g : closedDomain Ω κ θ hsym hadm) : L2Omega Ω)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → closedDomainW1p Ω κ θ hsym hadm,
      ∀ n, u n = (closedDomainEquiv Ω κ θ hsym hadm).symm (f n) := ⟨_, fun _ ↦ rfl⟩
  have hval_eq (n : ℕ) : W1p.value (u n).1 = (f n : L2Omega Ω) := by
    rw [← closedDomainEquiv_apply_coe hsym hadm (u n), hu_def n, LinearEquiv.apply_symm_apply]
  have hstep_eq (m : ℕ) (v : closedDomainW1p Ω κ θ hsym hadm) :
      (((closedFormW1p Ω κ θ hsym hadm).compl₂
        (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap).comp
        (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap)
          (f m - closedDomainEquiv Ω κ θ hsym hadm v)
          (f m - closedDomainEquiv Ω κ θ hsym hadm v) +
        ‖((f m - closedDomainEquiv Ω κ θ hsym hadm v : closedDomain Ω κ θ hsym hadm) :
          L2Omega Ω)‖ ^ 2 =
      ‖(u m).1 - v.1‖ ^ 2 +
        ∫ z, (rqcBoundaryTrace Ω (closedTilde Ω (u m)) z -
          rqcBoundaryTrace Ω (closedTilde Ω v) z) ^ 2 ∂κ +
        ∫ q, (rqcJump Ω (closedTilde Ω (u m)) q -
          rqcJump Ω (closedTilde Ω v) q) ^ 2 ∂θ := by
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
      closedFormW1p_apply]
    have hsub : (closedDomainEquiv Ω κ θ hsym hadm).symm
        (f m - closedDomainEquiv Ω κ θ hsym hadm v) = u m - v := by
      rw [linearEquiv_map_sub, ← hu_def m,
        (closedDomainEquiv Ω κ θ hsym hadm).symm_apply_apply v]
    have hg_val : ((f m - closedDomainEquiv Ω κ θ hsym hadm v :
        closedDomain Ω κ θ hsym hadm) : L2Omega Ω) = W1p.value ((u m).1 - v.1) :=
      (submodule_coe_sub (f m) _).trans
        ((congrArg₂ Sub.sub (hval_eq m).symm
          (closedDomainEquiv_apply_coe hsym hadm v)).trans (w1p_value_sub (u m).1 v.1).symm)
    rw [hsub, closedFormW1p_sub_self Ω κ θ hsym hadm (u m) v, hg_val,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; ring
  obtain ⟨w_dom, hw_tend⟩ := closedDomainW1p_complete_step hsym hadm u fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcf ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hfn : closedDomainEquiv Ω κ θ hsym hadm (u n) = f n := by
      rw [hu_def n, LinearEquiv.apply_symm_apply]
    rw [← hstep_eq m (u n), hfn]
    exact hN m hm n hn
  exact ⟨closedDomainEquiv Ω κ θ hsym hadm w_dom, hw_tend.congr fun n ↦ (hstep_eq n w_dom).symm⟩

/-- The closed symmetric nonlocal Robin bilinear form $\overline{\mathcal{E}}_{\kappa,\theta}$ on
$L^2(\Omega)$ (`main.tex:432–438`, with coefficient $1$ matching `main.tex:251`), defined for any
Borel $\kappa$ and symmetric Borel $\theta$ satisfying `IsAdmissiblePair κ θ`. -/
def nonlocalRobinClosedForm (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) : Analysis.ClosedSymmetricForm (L2Omega Ω) where
  domain := closedDomain Ω κ θ hsym hadm
  dense_domain := dense_closedDomain hsym hadm
  form := ((closedFormW1p Ω κ θ hsym hadm).compl₂
    (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap).comp
    (closedDomainEquiv Ω κ θ hsym hadm).symm.toLinearMap
  symm := nonlocalRobinClosedForm_symm_aux Ω κ θ hsym hadm
  nonneg := nonlocalRobinClosedForm_nonneg_aux Ω κ θ hsym hadm
  isClosed_form := nonlocalRobinClosedForm_isClosed_aux Ω κ θ hsym hadm

@[simp] theorem nonlocalRobinClosedForm_domain {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain = closedDomain Ω κ θ hsym hadm := by rfl

theorem value_mem_nonlocalRobinClosedForm_domain {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} {hsym : IsSymmetricJumpMeasure θ}
    {hadm : IsAdmissiblePair κ θ} {u : W1p volume Ω 2}
    (hu : u ∈ closedDomainW1p Ω κ θ hsym hadm) :
    W1p.value u ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain := by
  rw [nonlocalRobinClosedForm_domain]; exact value_mem_closedDomain hu

theorem preDomain_le_nonlocalRobinClosedForm_domain {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    preDomain Ω κ θ ≤ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain := by
  rw [nonlocalRobinClosedForm_domain]; exact preDomain_le_closedDomain hsym hadm

theorem nonlocalRobinClosedForm_apply_w1p {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {u v : W1p volume Ω 2}
    (hu : u ∈ closedDomainW1p Ω κ θ hsym hadm) (hv : v ∈ closedDomainW1p Ω κ θ hsym hadm)
    (ht_u : u ∈ Analysis.h1Tilde Ω) (ht_v : v ∈ Analysis.h1Tilde Ω)
    {hmem_u : W1p.value u ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain}
    {hmem_v : W1p.value v ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain} :
    (nonlocalRobinClosedForm Ω κ θ hsym hadm).form
      ⟨W1p.value u, hmem_u⟩ ⟨W1p.value v, hmem_v⟩ =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
        ∫ z, rqcBoundaryTrace Ω ⟨u, ht_u⟩ z * rqcBoundaryTrace Ω ⟨v, ht_v⟩ z ∂κ +
        ∫ q, rqcJump Ω ⟨u, ht_u⟩ q * rqcJump Ω ⟨v, ht_v⟩ q ∂θ := by
  change closedFormW1pVal Ω κ θ hsym hadm
    ((closedDomainEquiv Ω κ θ hsym hadm).symm ⟨W1p.value u, value_mem_closedDomain hu⟩)
    ((closedDomainEquiv Ω κ θ hsym hadm).symm ⟨W1p.value v, value_mem_closedDomain hv⟩) = _
  rw [closedDomainEquiv_symm_value hu, closedDomainEquiv_symm_value hv]; rfl

theorem nonlocalRobinClosedForm_apply_diag_w1p {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {u : W1p volume Ω 2}
    (hu : u ∈ closedDomainW1p Ω κ θ hsym hadm) (ht_u : u ∈ Analysis.h1Tilde Ω)
    {hmem_u : W1p.value u ∈ (nonlocalRobinClosedForm Ω κ θ hsym hadm).domain} :
    (nonlocalRobinClosedForm Ω κ θ hsym hadm).form
      ⟨W1p.value u, hmem_u⟩ ⟨W1p.value u, hmem_u⟩ =
      ‖W1p.gradient u‖ ^ 2 +
        ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κ +
        ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θ := by
  rw [nonlocalRobinClosedForm_apply_w1p hsym hadm hu hu ht_u ht_u, real_inner_self_eq_norm_sq]
  simp_rw [← sq]

/-- `nonlocalRobinClosedForm` extends `nonlocalRobinPreForm` on `preDomain Ω κ θ`. -/
theorem nonlocalRobinClosedForm_extends_preForm {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) (f g : preDomain Ω κ θ) :
    (nonlocalRobinClosedForm Ω κ θ hsym hadm).form
      ⟨f, preDomain_le_nonlocalRobinClosedForm_domain hsym hadm f.2⟩
      ⟨g, preDomain_le_nonlocalRobinClosedForm_domain hsym hadm g.2⟩ =
      nonlocalRobinPreForm Ω κ θ f g := by
  obtain ⟨u, hu, huf⟩ := mem_preDomain_iff.mp f.2
  obtain ⟨v, hv, hvg⟩ := mem_preDomain_iff.mp g.2
  obtain ⟨hcc_u, _, _⟩ := mem_preDomainW1p_iff.mp hu
  obtain ⟨hcc_v, _, _⟩ := mem_preDomainW1p_iff.mp hv
  have hf_eq : f = ⟨W1p.value u, value_mem_preDomain hu⟩ := Subtype.ext huf.symm
  have hg_eq : g = ⟨W1p.value v, value_mem_preDomain hv⟩ := Subtype.ext hvg.symm
  subst hf_eq hg_eq
  have hu_c : u ∈ closedDomainW1p Ω κ θ hsym hadm := by
    obtain ⟨w, hw, hweq⟩ := mem_closedDomain_iff.mp
      (preDomain_le_closedDomain hsym hadm (value_mem_preDomain hu))
    exact TauCeti.W1p.ext_value hweq ▸ hw
  have hv_c : v ∈ closedDomainW1p Ω κ θ hsym hadm := by
    obtain ⟨w, hw, hweq⟩ := mem_closedDomain_iff.mp
      (preDomain_le_closedDomain hsym hadm (value_mem_preDomain hv))
    exact TauCeti.W1p.ext_value hweq ▸ hw
  let ht_u := Analysis.h1ContCompact_le_h1Tilde Ω hcc_u
  let ht_v := Analysis.h1ContCompact_le_h1Tilde Ω hcc_v
  rw [nonlocalRobinClosedForm_apply_w1p hsym hadm hu_c hv_c ht_u ht_v,
    nonlocalRobinPreForm_apply_w1p κ θ hu hv hcc_u hcc_v]
  obtain ⟨hku, _, htu⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm
    (measurableSet_rqc_ne_contBoundaryTrace ⟨u, hcc_u⟩) (rqcBoundaryTrace_eq_cont_rqe ⟨u, hcc_u⟩)
  obtain ⟨hkv, _, htv⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm
    (measurableSet_rqc_ne_contBoundaryTrace ⟨v, hcc_v⟩) (rqcBoundaryTrace_eq_cont_rqe ⟨v, hcc_v⟩)
  have hk_eq : ∫ z, rqcBoundaryTrace Ω ⟨u, ht_u⟩ z * rqcBoundaryTrace Ω ⟨v, ht_v⟩ z ∂κ =
      ∫ z, contBoundaryTrace Ω ⟨u, hcc_u⟩ z * contBoundaryTrace Ω ⟨v, hcc_v⟩ z ∂κ :=
    integral_congr_ae (by
      filter_upwards [hku, hkv] with z hu' hv'
      simp only [rqcBoundaryTrace_apply]; rw [hu' z.2, hv' z.2])
  have ht_eq : ∫ q, rqcJump Ω ⟨u, ht_u⟩ q * rqcJump Ω ⟨v, ht_v⟩ q ∂θ =
      ∫ q, contJump Ω ⟨u, hcc_u⟩ q * contJump Ω ⟨v, hcc_v⟩ q ∂θ :=
    integral_congr_ae (by
      filter_upwards [htu, htv] with q ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
      simp only [rqcJump_apply, contJump_apply, rqcBoundaryTrace_apply]
      rw [hu1 q.1.1.2, hu2 q.1.2.2, hv1 q.1.1.2, hv2 q.1.2.2])
  rw [hk_eq, ht_eq]

private def h10Equiv (Ω : Opens E) :
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule ≃ₗ[ℝ] h10Submodule Ω :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (h10Submodule Ω)
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap.comp
        (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtype)
      fun u ↦ mem_h10Submodule_iff.mpr ⟨u.1, u.2, (TauCeti.W1p.valueL_apply u.1).symm⟩)
    ⟨fun _ _ h ↦ Subtype.ext (valueL_injective Ω (congrArg Subtype.val h)),
      fun f ↦ let ⟨u, hu, huf⟩ := mem_h10Submodule_iff.mp f.2
        ⟨⟨u, hu⟩, Subtype.ext ((TauCeti.W1p.valueL_apply u).trans huf)⟩⟩

private lemma h10Equiv_apply_coe (Ω : Opens E)
    (u : (TauCeti.w1p0Submodule volume Ω 2).toSubmodule) :
    ((h10Equiv Ω u : h10Submodule Ω) : L2Omega Ω) = W1p.value u.1 :=
  TauCeti.W1p.valueL_apply u.1

private lemma h10Equiv_symm_value (Ω : Opens E) {u : W1p volume Ω 2}
    (hu : u ∈ TauCeti.w1p0Submodule volume Ω 2) :
    (h10Equiv Ω).symm ⟨W1p.value u, mem_h10Submodule_iff.mpr ⟨u, hu, rfl⟩⟩ = ⟨u, hu⟩ :=
  (h10Equiv Ω).injective (by
    rw [LinearEquiv.apply_symm_apply]
    exact SetLike.coe_eq_coe.mp (h10Equiv_apply_coe Ω ⟨u, hu⟩).symm)

attribute [local irreducible] h10Equiv

private def gradientInnerBilin (Ω : Opens E) :
    W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ⟪W1p.gradient u, W1p.gradient v⟫_ℝ
      map_add' := fun _ _ ↦ by rw [W1p.gradient_add, inner_add_right]
      map_smul' := fun c v ↦ by
        rw [w1p_gradient_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, W1p.gradient_add,
      inner_add_left]
  map_smul' c u := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, w1p_gradient_smul,
      real_inner_smul_left, RingHom.id_apply, smul_eq_mul]

@[simp] private lemma gradientInnerBilin_apply (Ω : Opens E) (u v : W1p volume Ω 2) :
    gradientInnerBilin Ω u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := rfl

private def dirichletFormBilin (Ω : Opens E) :
    h10Submodule Ω →ₗ[ℝ] h10Submodule Ω →ₗ[ℝ] ℝ :=
  let sub := (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtype.comp
    (h10Equiv Ω).symm.toLinearMap
  ((gradientInnerBilin Ω).compl₂ sub).comp sub

@[simp] private lemma dirichletFormBilin_apply (Ω : Opens E) (f g : h10Submodule Ω) :
    dirichletFormBilin Ω f g =
      ⟪W1p.gradient ((h10Equiv Ω).symm f).1, W1p.gradient ((h10Equiv Ω).symm g).1⟫_ℝ := rfl

private lemma dirichletLaplacianForm_dense_aux (Ω : Opens E) :
    Dense (h10Submodule Ω : Set (L2Omega Ω)) :=
  (dense_range_testFunction_l2 Ω).mono <| by
    rintro _ ⟨φ, rfl⟩
    exact mem_h10Submodule_iff.mpr
      ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ, rfl⟩

private lemma dirichletLaplacianForm_isClosed_aux (Ω : Opens E)
    (f : ℕ → h10Submodule Ω)
    (hcf : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      dirichletFormBilin Ω (f m - f n) (f m - f n) +
        ‖((f m - f n : h10Submodule Ω) : L2Omega Ω)‖ ^ 2 < ε) :
    ∃ g : h10Submodule Ω, Tendsto (fun n ↦
      dirichletFormBilin Ω (f n - g) (f n - g) +
        ‖((f n - g : h10Submodule Ω) : L2Omega Ω)‖ ^ 2) atTop (𝓝 0) := by
  let u : ℕ → W1p volume Ω 2 := fun n ↦ ((h10Equiv Ω).symm (f n)).1
  have hu_val (n : ℕ) : W1p.value (u n) = (f n : L2Omega Ω) := by
    rw [← h10Equiv_apply_coe Ω ((h10Equiv Ω).symm (f n)), LinearEquiv.apply_symm_apply]
  have hc : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcf (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hN m hm n hn
    have hgrad : dirichletFormBilin Ω (f m - f n) (f m - f n) = ‖W1p.gradient (u m - u n)‖ ^ 2 := by
      rw [dirichletFormBilin_apply, linearEquiv_map_sub, submodule_coe_sub,
        real_inner_self_eq_norm_sq]
    have hval : ((f m - f n : h10Submodule Ω) : L2Omega Ω) = W1p.value (u m - u n) := by
      rw [submodule_coe_sub, ← hu_val m, ← hu_val n, w1p_value_sub]
    rw [hgrad, hval] at h1
    have hns := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u m - u n)
    have hlt : ‖u m - u n‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg (u m - u n)]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hw0 : w ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    (TauCeti.w1p0Submodule volume Ω 2).isClosed.mem_of_tendsto hw
      (Eventually.of_forall fun n ↦ ((h10Equiv Ω).symm (f n)).2)
  refine ⟨h10Equiv Ω ⟨w, hw0⟩, ?_⟩
  have hw_sq : Tendsto (fun n ↦ ‖u n - w‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw).pow 2
  refine hw_sq.congr fun n ↦ ?_
  have hgrad : dirichletFormBilin Ω (f n - h10Equiv Ω ⟨w, hw0⟩) (f n - h10Equiv Ω ⟨w, hw0⟩) =
      ‖W1p.gradient (u n - w)‖ ^ 2 := by
    rw [dirichletFormBilin_apply, linearEquiv_map_sub, (h10Equiv Ω).symm_apply_apply ⟨w, hw0⟩,
      submodule_coe_sub, real_inner_self_eq_norm_sq]
  have hval : ((f n - h10Equiv Ω ⟨w, hw0⟩ : h10Submodule Ω) : L2Omega Ω) =
      W1p.value (u n - w) := by
    rw [submodule_coe_sub, ← hu_val n, h10Equiv_apply_coe Ω ⟨w, hw0⟩, w1p_value_sub]
  rw [hgrad, hval, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; ring

/-- Closed Dirichlet Laplacian form $\mathcal{E}_D(u, v) = \int_\Omega \nabla u \cdot \nabla v\,dx$
on $H^1_0(\Omega) \subseteq L^2(\Omega)$ (`main.tex:90, 285`). -/
def dirichletLaplacianForm (Ω : Opens E) : Analysis.ClosedSymmetricForm (L2Omega Ω) where
  domain := h10Submodule Ω
  dense_domain := dirichletLaplacianForm_dense_aux Ω
  form := dirichletFormBilin Ω
  symm _ _ := by rw [dirichletFormBilin_apply, dirichletFormBilin_apply, real_inner_comm]
  nonneg _ := by rw [dirichletFormBilin_apply]; exact real_inner_self_nonneg
  isClosed_form := dirichletLaplacianForm_isClosed_aux Ω

@[simp] theorem dirichletLaplacianForm_domain (Ω : Opens E) :
    (dirichletLaplacianForm Ω).domain = h10Submodule Ω := by rfl

theorem value_mem_h10Submodule {Ω : Opens E} {u : W1p volume Ω 2}
    (hu : u ∈ TauCeti.w1p0Submodule volume Ω 2) :
    W1p.value u ∈ h10Submodule Ω :=
  mem_h10Submodule_iff.mpr ⟨u, hu, rfl⟩

theorem value_mem_dirichletLaplacianForm_domain {Ω : Opens E} {u : W1p volume Ω 2}
    (hu : u ∈ TauCeti.w1p0Submodule volume Ω 2) :
    W1p.value u ∈ (dirichletLaplacianForm Ω).domain := by
  rw [dirichletLaplacianForm_domain]; exact value_mem_h10Submodule hu

theorem dirichletLaplacianForm_apply_w1p {Ω : Opens E} {u v : W1p volume Ω 2}
    (hu : u ∈ TauCeti.w1p0Submodule volume Ω 2) (hv : v ∈ TauCeti.w1p0Submodule volume Ω 2)
    {hmem_u : W1p.value u ∈ (dirichletLaplacianForm Ω).domain}
    {hmem_v : W1p.value v ∈ (dirichletLaplacianForm Ω).domain} :
    (dirichletLaplacianForm Ω).form ⟨W1p.value u, hmem_u⟩ ⟨W1p.value v, hmem_v⟩ =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  change ⟪W1p.gradient ((h10Equiv Ω).symm ⟨W1p.value u, value_mem_h10Submodule hu⟩).1,
    W1p.gradient ((h10Equiv Ω).symm ⟨W1p.value v, value_mem_h10Submodule hv⟩).1⟫_ℝ = _
  rw [h10Equiv_symm_value Ω hu, h10Equiv_symm_value Ω hv]

/-- Zero measures $(\kappa, \theta) = (0, 0)$ are trivially admissible. -/
theorem isAdmissiblePair_zero (Ω : Opens E) :
    IsAdmissiblePair (0 : Measure (Boundary Ω)) (0 : Measure (OffDiagBoundary Ω)) := by
  rw [isAdmissiblePair_iff, isAdmissibleMeasure_iff]
  intro A _ _; simp

/-- Relative Neumann Laplacian form $\mathcal{E}_N = \mathcal{E}_{0,0}$ on
$\widetilde{H}^1(\Omega) \subseteq L^2(\Omega)$ (`main.tex:98, 563`). -/
def neumannLaplacianForm (Ω : Opens E) : Analysis.ClosedSymmetricForm (L2Omega Ω) :=
  nonlocalRobinClosedForm Ω 0 0 (isSymmetricJumpMeasure_zero Ω) (isAdmissiblePair_zero Ω)

theorem neumannLaplacianForm_eq (Ω : Opens E) :
    neumannLaplacianForm Ω =
      nonlocalRobinClosedForm Ω 0 0 (isSymmetricJumpMeasure_zero Ω) (isAdmissiblePair_zero Ω) :=
  by rfl

@[simp] theorem closedDomainW1p_zero_zero (Ω : Opens E) :
    closedDomainW1p Ω 0 0 (isSymmetricJumpMeasure_zero Ω) (isAdmissiblePair_zero Ω) =
      (Analysis.h1Tilde Ω).toSubmodule := by
  ext u; rw [mem_closedDomainW1p_iff]
  exact ⟨fun ⟨hu, _, _⟩ ↦ hu, fun hu ↦
    ⟨hu, MemLp.zero.ae_eq (by simp [EventuallyEq]), MemLp.zero.ae_eq (by simp [EventuallyEq])⟩⟩

@[simp] theorem neumannLaplacianForm_domain (Ω : Opens E) :
    (neumannLaplacianForm Ω).domain = h1TildeSubmodule Ω := by
  ext f
  rw [neumannLaplacianForm_eq, nonlocalRobinClosedForm_domain, mem_closedDomain_iff,
    closedDomainW1p_zero_zero, mem_h1TildeSubmodule_iff]
  rfl

theorem value_mem_h1TildeSubmodule {Ω : Opens E} {u : W1p volume Ω 2}
    (hu : u ∈ Analysis.h1Tilde Ω) :
    W1p.value u ∈ h1TildeSubmodule Ω :=
  mem_h1TildeSubmodule_iff.mpr ⟨u, hu, rfl⟩

theorem value_mem_neumannLaplacianForm_domain {Ω : Opens E} {u : W1p volume Ω 2}
    (hu : u ∈ Analysis.h1Tilde Ω) :
    W1p.value u ∈ (neumannLaplacianForm Ω).domain := by
  rw [neumannLaplacianForm_domain]; exact value_mem_h1TildeSubmodule hu

theorem neumannLaplacianForm_apply_w1p {Ω : Opens E} {u v : W1p volume Ω 2}
    (hu : u ∈ Analysis.h1Tilde Ω) (hv : v ∈ Analysis.h1Tilde Ω)
    {hmem_u : W1p.value u ∈ (neumannLaplacianForm Ω).domain}
    {hmem_v : W1p.value v ∈ (neumannLaplacianForm Ω).domain} :
    (neumannLaplacianForm Ω).form ⟨W1p.value u, hmem_u⟩ ⟨W1p.value v, hmem_v⟩ =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  have hu0 : u ∈ closedDomainW1p Ω 0 0 (isSymmetricJumpMeasure_zero Ω) (isAdmissiblePair_zero Ω) :=
    by rw [closedDomainW1p_zero_zero]; exact hu
  have hv0 : v ∈ closedDomainW1p Ω 0 0 (isSymmetricJumpMeasure_zero Ω) (isAdmissiblePair_zero Ω) :=
    by rw [closedDomainW1p_zero_zero]; exact hv
  dsimp only [neumannLaplacianForm]
  have h := nonlocalRobinClosedForm_apply_w1p (isSymmetricJumpMeasure_zero Ω)
    (isAdmissiblePair_zero Ω) hu0 hv0 hu hv (hmem_u := hmem_u) (hmem_v := hmem_v)
  simp only [integral_zero_measure, add_zero] at h
  exact h

private def classicalNeumannFormBilin (Ω : Opens E) :
    h1Submodule Ω →ₗ[ℝ] h1Submodule Ω →ₗ[ℝ] ℝ :=
  ((gradientInnerBilin Ω).compl₂ (h1Equiv Ω).symm.toLinearMap).comp (h1Equiv Ω).symm.toLinearMap

@[simp] private lemma classicalNeumannFormBilin_apply (Ω : Opens E) (f g : h1Submodule Ω) :
    classicalNeumannFormBilin Ω f g =
      ⟪W1p.gradient ((h1Equiv Ω).symm f), W1p.gradient ((h1Equiv Ω).symm g)⟫_ℝ := rfl

private lemma classicalNeumannForm_dense_aux (Ω : Opens E) :
    Dense (h1Submodule Ω : Set (L2Omega Ω)) :=
  (dense_range_testFunction_l2 Ω).mono <| by
    rintro _ ⟨φ, rfl⟩; exact value_mem_h1Submodule Ω (W1p.ofTestFunctionₗ volume Ω 2 φ)

private lemma classicalNeumannForm_isClosed_aux (Ω : Opens E)
    (f : ℕ → h1Submodule Ω)
    (hcf : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      classicalNeumannFormBilin Ω (f m - f n) (f m - f n) +
        ‖((f m - f n : h1Submodule Ω) : L2Omega Ω)‖ ^ 2 < ε) :
    ∃ g : h1Submodule Ω, Tendsto (fun n ↦
      classicalNeumannFormBilin Ω (f n - g) (f n - g) +
        ‖((f n - g : h1Submodule Ω) : L2Omega Ω)‖ ^ 2) atTop (𝓝 0) := by
  let u : ℕ → W1p volume Ω 2 := fun n ↦ (h1Equiv Ω).symm (f n)
  have hc : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcf (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hN m hm n hn
    have hgrad : classicalNeumannFormBilin Ω (f m - f n) (f m - f n) =
        ‖W1p.gradient (u m - u n)‖ ^ 2 := by
      rw [classicalNeumannFormBilin_apply, linearEquiv_map_sub, real_inner_self_eq_norm_sq]
    have hval : ((f m - f n : h1Submodule Ω) : L2Omega Ω) = W1p.value (u m - u n) := by
      rw [submodule_coe_sub, ← value_h1Equiv_symm Ω (f m), ← value_h1Equiv_symm Ω (f n),
        w1p_value_sub]
    rw [hgrad, hval] at h1
    have hns := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u m - u n)
    have hlt : ‖u m - u n‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg (u m - u n)]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨h1Equiv Ω w, ?_⟩
  have hw_sq : Tendsto (fun n ↦ ‖u n - w‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw).pow 2
  refine hw_sq.congr fun n ↦ ?_
  have hgrad : classicalNeumannFormBilin Ω (f n - h1Equiv Ω w) (f n - h1Equiv Ω w) =
      ‖W1p.gradient (u n - w)‖ ^ 2 := by
    rw [classicalNeumannFormBilin_apply, linearEquiv_map_sub, (h1Equiv Ω).symm_apply_apply w,
      real_inner_self_eq_norm_sq]
  have hval : ((f n - h1Equiv Ω w : h1Submodule Ω) : L2Omega Ω) = W1p.value (u n - w) := by
    rw [submodule_coe_sub, ← value_h1Equiv_symm Ω (f n), h1Equiv_apply_coe, w1p_value_sub]
  rw [hgrad, hval, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; ring

/-- Classical Neumann Laplacian form $\int_\Omega \nabla u \cdot \nabla v\,dx$ on full
$H^1(\Omega) \subseteq L^2(\Omega)$ (`main.tex:91, 127`). -/
def classicalNeumannForm (Ω : Opens E) : Analysis.ClosedSymmetricForm (L2Omega Ω) where
  domain := h1Submodule Ω
  dense_domain := classicalNeumannForm_dense_aux Ω
  form := classicalNeumannFormBilin Ω
  symm _ _ := by
    rw [classicalNeumannFormBilin_apply, classicalNeumannFormBilin_apply, real_inner_comm]
  nonneg _ := by rw [classicalNeumannFormBilin_apply]; exact real_inner_self_nonneg
  isClosed_form := classicalNeumannForm_isClosed_aux Ω

@[simp] theorem classicalNeumannForm_domain (Ω : Opens E) :
    (classicalNeumannForm Ω).domain = h1Submodule Ω := by rfl

theorem classicalNeumannForm_apply_w1p (Ω : Opens E) (u v : W1p volume Ω 2)
    {hmem_u : W1p.value u ∈ (classicalNeumannForm Ω).domain}
    {hmem_v : W1p.value v ∈ (classicalNeumannForm Ω).domain} :
    (classicalNeumannForm Ω).form ⟨W1p.value u, hmem_u⟩ ⟨W1p.value v, hmem_v⟩ =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  change ⟪W1p.gradient ((h1Equiv Ω).symm ⟨W1p.value u, value_mem_h1Submodule Ω u⟩),
    W1p.gradient ((h1Equiv Ω).symm ⟨W1p.value v, value_mem_h1Submodule Ω v⟩)⟫_ℝ = _
  rw [h1Equiv_symm_value, h1Equiv_symm_value]

/-- Whenever $\widetilde{H}^1(\Omega) = H^1(\Omega)$ (e.g. Lipschitz domains, `main.tex:127`),
`classicalNeumannForm Ω = neumannLaplacianForm Ω`. -/
theorem classicalNeumannForm_eq_neumannLaplacianForm {Ω : Opens E}
    (hreg : (Analysis.h1Tilde Ω).toSubmodule = ⊤) :
    classicalNeumannForm Ω = neumannLaplacianForm Ω := by
  have hdom : (classicalNeumannForm Ω).domain = (neumannLaplacianForm Ω).domain := by
    rw [classicalNeumannForm_domain, neumannLaplacianForm_domain]
    ext f; simp only [mem_h1Submodule_iff, mem_h1TildeSubmodule_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_, hu⟩, fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩
    change u ∈ (Analysis.h1Tilde Ω).toSubmodule; rw [hreg]; trivial
  refine Analysis.ClosedSymmetricForm.ext_diag hdom fun f ↦ ?_
  have hf_h1 : (f : L2Omega Ω) ∈ h1Submodule Ω := by
    rw [← classicalNeumannForm_domain]; exact f.2
  obtain ⟨u, huf⟩ := mem_h1Submodule_iff.mp hf_h1
  have hut : u ∈ Analysis.h1Tilde Ω := by
    change u ∈ (Analysis.h1Tilde Ω).toSubmodule; rw [hreg]; trivial
  have hmem_c : W1p.value u ∈ (classicalNeumannForm Ω).domain := huf.symm ▸ f.2
  have hmem_n : W1p.value u ∈ (neumannLaplacianForm Ω).domain := hdom ▸ hmem_c
  have hf_eq : f = ⟨W1p.value u, hmem_c⟩ := Subtype.ext huf.symm
  subst hf_eq
  exact (classicalNeumannForm_apply_w1p Ω u u (hmem_u := hmem_c) (hmem_v := hmem_c)).trans
    (neumannLaplacianForm_apply_w1p hut hut (hmem_u := hmem_n) (hmem_v := hmem_n)).symm

theorem isAdmissiblePair_zero_right {Ω : Opens E} {κ : Measure (Boundary Ω)}
    (hadm : IsAdmissibleMeasure κ) :
    IsAdmissiblePair κ (0 : Measure (OffDiagBoundary Ω)) := by
  simpa [isAdmissiblePair_iff, hatTheta_zero] using hadm

/-- Local Robin closed form $\mathcal{E}_{\kappa, 0}$ (`main.tex:102, 595`). -/
def localRobinClosedForm (Ω : Opens E) (κ : Measure (Boundary Ω))
    (hadm : IsAdmissibleMeasure κ) : Analysis.ClosedSymmetricForm (L2Omega Ω) :=
  nonlocalRobinClosedForm Ω κ 0 (isSymmetricJumpMeasure_zero Ω) (isAdmissiblePair_zero_right hadm)

theorem localRobinClosedForm_eq (Ω : Opens E) (κ : Measure (Boundary Ω))
    (hadm : IsAdmissibleMeasure κ) :
    localRobinClosedForm Ω κ hadm =
      nonlocalRobinClosedForm Ω κ 0 (isSymmetricJumpMeasure_zero Ω)
        (isAdmissiblePair_zero_right hadm) := by rfl

/-- Nonnegative self-adjoint operator $L_{\kappa,\theta} = -\Delta_{\kappa,\theta}$ on
$L^2(\Omega)$ associated with $\overline{\mathcal{E}}_{\kappa,\theta}$ (`main.tex:476–483`). -/
def nonlocalRobinOperator (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) : L2Omega Ω →ₗ.[ℝ] L2Omega Ω :=
  (nonlocalRobinClosedForm Ω κ θ hsym hadm).operator

@[simp] theorem nonlocalRobinOperator_eq (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    nonlocalRobinOperator Ω κ θ hsym hadm =
      (nonlocalRobinClosedForm Ω κ θ hsym hadm).operator := by rfl

/-- Generalized nonlocal Robin Laplacian $\Delta_{\kappa,\theta} = -L_{\kappa,\theta}$ on
$L^2(\Omega)$ (`main.tex:480–483`). -/
def nonlocalRobinLaplacian (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) : L2Omega Ω →ₗ.[ℝ] L2Omega Ω :=
  -(nonlocalRobinOperator Ω κ θ hsym hadm)

@[simp] theorem nonlocalRobinLaplacian_eq (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    nonlocalRobinLaplacian Ω κ θ hsym hadm = -(nonlocalRobinOperator Ω κ θ hsym hadm) := by rfl

/-- Contraction semigroup $(e^{t\Delta_{\kappa,\theta}})_{t \ge 0}$ generated by
$\Delta_{\kappa,\theta}$ on $L^2(\Omega)$ (`main.tex:492`). -/
def nonlocalRobinSemigroup (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) : TauCeti.Semigroups.ContractionSemigroup (L2Omega Ω) :=
  (nonlocalRobinClosedForm Ω κ θ hsym hadm).semigroup

@[simp] theorem nonlocalRobinSemigroup_eq (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    nonlocalRobinSemigroup Ω κ θ hsym hadm =
      (nonlocalRobinClosedForm Ω κ θ hsym hadm).semigroup := by rfl

/-- Form/generator resolvent $R_\lambda^{\kappa,\theta} = (\lambda - \Delta_{\kappa,\theta})^{-1}
= (L_{\kappa,\theta} + \lambda)^{-1}$ for $\lambda > 0$ (`main.tex:666, 735`). -/
def nonlocalRobinResolvent (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {lam : ℝ} (hlam : 0 < lam) : L2Omega Ω →L[ℝ] L2Omega Ω :=
  (nonlocalRobinClosedForm Ω κ θ hsym hadm).resolvent hlam

@[simp] theorem nonlocalRobinResolvent_eq (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) {lam : ℝ} (hlam : 0 < lam) :
    nonlocalRobinResolvent Ω κ θ hsym hadm hlam =
      (nonlocalRobinClosedForm Ω κ θ hsym hadm).resolvent hlam := by rfl

/-- Self-adjointness of `nonlocalRobinOperator` (`main.tex:476`). -/
theorem isSelfAdjoint_nonlocalRobinOperator (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    IsSelfAdjoint (nonlocalRobinOperator Ω κ θ hsym hadm) :=
  (nonlocalRobinClosedForm Ω κ θ hsym hadm).isSelfAdjoint_operator

/-- Generator identity: `nonlocalRobinSemigroup` has generator `nonlocalRobinLaplacian`
(`main.tex:492`). -/
theorem nonlocalRobinSemigroup_generator_eq (Ω : Opens E) (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ) :
    (nonlocalRobinSemigroup Ω κ θ hsym hadm).toStronglyContinuousSemigroup.generator =
      nonlocalRobinLaplacian Ω κ θ hsym hadm :=
  (nonlocalRobinClosedForm Ω κ θ hsym hadm).semigroup_generator_eq

/-- Distributional Laplacian identity (`main.tex:484–490`): for every
$f \in D(L_{\kappa,\theta})$ (with Sobolev representative $u \in \mathfrak{D}_{\kappa,\theta}$ and
$v = L_{\kappa,\theta} f = -\Delta_{\kappa,\theta} f \in L^2(\Omega)$) and every test function
$\varphi \in \mathcal{D}(\Omega)$,
$\int_\Omega \langle \nabla u(x), \nabla \varphi(x) \rangle\,dx = \int_\Omega v(x) \varphi(x)\,dx$,
so $-\Delta u = v$ in $\mathcal{D}'(\Omega)$. -/
theorem nonlocalRobinOperator_weak_laplacian {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hsym : IsSymmetricJumpMeasure θ)
    (hadm : IsAdmissiblePair κ θ)
    (f : (nonlocalRobinOperator Ω κ θ hsym hadm).domain)
    {u : W1p volume Ω 2} (hu : u ∈ closedDomainW1p Ω κ θ hsym hadm)
    (huf : W1p.value u = (f : L2Omega Ω)) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set E), ⟪W1p.gradient u x, _root_.gradient (φ : E → ℝ) x⟫_ℝ ∂volume =
      ∫ x in (Ω : Set E),
        (nonlocalRobinOperator Ω κ θ hsym hadm f : L2Omega Ω) x * (φ : E → ℝ) x ∂volume := by
  let a := nonlocalRobinClosedForm Ω κ θ hsym hadm
  let fa : a.operator.domain := f
  obtain ⟨ht_u, _, _⟩ := mem_closedDomainW1p_iff.mp hu
  have hφ_pre : W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) ∈ preDomain Ω κ θ :=
    testFunction_mem_preDomain κ θ φ
  have hφ_dom : W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) ∈ a.domain :=
    preDomain_le_nonlocalRobinClosedForm_domain hsym hadm hφ_pre
  obtain ⟨hmem_cc, hzero_bd⟩ := testFunction_mem_h1ContCompact_and_zero_on_boundary φ
  let ht_φ := Analysis.h1ContCompact_le_h1Tilde Ω hmem_cc
  have hφ_c_w1p : W1p.ofTestFunctionₗ volume Ω 2 φ ∈ closedDomainW1p Ω κ θ hsym hadm := by
    obtain ⟨w, hw, hweq⟩ := mem_closedDomain_iff.mp
      (preDomain_le_closedDomain hsym hadm hφ_pre)
    exact TauCeti.W1p.ext_value hweq ▸ hw
  have hpair := a.form_eq_inner_operator fa ⟨W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ), hφ_dom⟩
  have hmem_u : W1p.value u ∈ a.domain := huf.symm ▸ a.operator_domain_le fa.2
  have hf_mk : (⟨fa.1, a.operator_domain_le fa.2⟩ : a.domain) = ⟨W1p.value u, hmem_u⟩ :=
    Subtype.ext huf.symm
  rw [hf_mk, nonlocalRobinClosedForm_apply_w1p hsym hadm hu hφ_c_w1p ht_u ht_φ] at hpair
  obtain ⟨hk_φ, _, ht_φ_ae⟩ := ae_boundary_of_relQuasiEverywhere hsym hadm
    (measurableSet_rqc_ne_contBoundaryTrace ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, hmem_cc⟩)
    (rqcBoundaryTrace_eq_cont_rqe ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, hmem_cc⟩)
  have ht_φ_eq : (⟨W1p.ofTestFunctionₗ volume Ω 2 φ, ht_φ⟩ : Analysis.h1Tilde Ω) =
      ⟨(⟨W1p.ofTestFunctionₗ volume Ω 2 φ, hmem_cc⟩ : Analysis.h1ContCompact Ω), ht_φ⟩ := rfl
  have hk_zero : ∫ z, rqcBoundaryTrace Ω ⟨u, ht_u⟩ z *
      rqcBoundaryTrace Ω ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, ht_φ⟩ z ∂κ = 0 :=
    integral_eq_zero_of_ae (hk_φ.mono fun z hz ↦ by
      simp only [Pi.zero_apply, rqcBoundaryTrace_apply, ht_φ_eq]
      rw [hz z.2, contBoundaryTrace_apply, hzero_bd z, mul_zero])
  have ht_zero : ∫ q, rqcJump Ω ⟨u, ht_u⟩ q *
      rqcJump Ω ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, ht_φ⟩ q ∂θ = 0 :=
    integral_eq_zero_of_ae (ht_φ_ae.mono fun q ⟨h1, h2⟩ ↦ by
      simp only [Pi.zero_apply, rqcJump_apply, rqcBoundaryTrace_apply, ht_φ_eq]
      rw [h1 q.1.1.2, h2 q.1.2.2, contBoundaryTrace_apply, contBoundaryTrace_apply,
        hzero_bd q.1.1, hzero_bd q.1.2, sub_self, mul_zero])
  rw [hk_zero, ht_zero, add_zero, add_zero] at hpair
  have hlhs : ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      ∫ x in (Ω : Set E), ⟪W1p.gradient u x, _root_.gradient (φ : E → ℝ) x⟫_ℝ ∂volume := by
    rw [L2.inner_def, TauCeti.W1p.gradient_ofTestFunctionₗ]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ]
      with x hx
    rw [hx, real_inner_comm]
  have hop_eq : (a.operator fa : L2Omega Ω) = nonlocalRobinOperator Ω κ θ hsym hadm f := rfl
  have hrhs : ⟪(a.operator fa : L2Omega Ω),
      W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      ∫ x in (Ω : Set E),
        (nonlocalRobinOperator Ω κ θ hsym hadm f : L2Omega Ω) x * (φ : E → ℝ) x ∂volume := by
    rw [hop_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ]
      with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  exact hlhs.symm.trans (hpair.trans hrhs)

end NonlocalRobinClosedForm

end Papers.arxiv_2105_05169

end
