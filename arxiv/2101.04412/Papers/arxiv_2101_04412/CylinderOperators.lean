module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04412.CylinderFourier
public import Papers.arxiv_2101_04412.GrushinDifferential
public import Papers.arxiv_2101_04412.HilbertDeficiency

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unbounded Cylindrical Operators and Fiber Decomposition on $\widetilde{M}_\alpha$

This module formalizes the unbounded operators $\widetilde{\Delta_\alpha}$,
$\widetilde{A_\alpha}$, $\widetilde{A_\alpha(k)}$, $\widetilde{C_\alpha}$, and
$\widetilde{B_\alpha}$ on the cylindrical Grushin manifold $\widetilde{M}_\alpha$, together with
their intertwining identities, operator inclusions $\widetilde{C_\alpha} \le \widetilde{A_\alpha}
\le \widetilde{B_\alpha}$, closedness, formal symmetry, and closability for Section 3
(`The compactification of M_α`, `Quantum_confinement.tex:374-395`) of Eugenio Pozzoli,
*Quantum confinement in $\alpha$-Grushin planes* (`arXiv:2101.04412v1`) under standard Lean
axioms.

## Main declarations

* `cylLaplaceBeltramiProdOp`, `cylLaplaceBeltramiOp`, `cylLaplaceBeltramiOp_eq_laplaceBeltrami`:
  minimal Laplace–Beltrami operator $\widetilde{\Delta_\alpha}$ on `CylProdL2 α` and
  $L^2(\widetilde{M}_\alpha)$ and its agreement with `TauCeti.Manifold.laplaceBeltrami`.
* `cylSchrodingerOp`, `cylFiberOp`, `cylAlgDirectSumOp`, `directSumOp`, `cylDirectSumClosureOp`:
  Schrödinger-type operator $\widetilde{A_\alpha}$, fiber operators $\widetilde{A_\alpha(k)}$,
  algebraic direct sum $\widetilde{C_\alpha}$, and closed $\ell^2$-direct sum
  $\widetilde{B_\alpha}$.
* `cylFourierModeTest_laplace_gauge`, `cylSchrodingerOp_apply_cylFlatTestToLp_coord`,
  `cylSchrodingerOp_apply_single`: intertwining identities on Fourier modes.
* `cylAlgDirectSumOp_le_cylSchrodingerOp`, `cylSchrodingerOp_le_cylDirectSumClosureOp`:
  operator inclusions $\widetilde{C_\alpha} \le \widetilde{A_\alpha} \le \widetilde{B_\alpha}$,
  formal symmetry, and closability.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace LinearPMap Manifold
  Topology

noncomputable section

namespace Papers.arxiv_2101_04412

private lemma two_pi_pos_cyl_op : 0 < 2 * Real.pi := by positivity

local instance instFactTwoPiPosCylOp : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos_cyl_op⟩

/-! ### 1. Unbounded Operators $\widetilde{\Delta_\alpha}$, $\widetilde{A_\alpha}$,
$\widetilde{A_\alpha(k)}$, $\widetilde{C_\alpha}$, and $\widetilde{B_\alpha}$ -/

/-- The minimal Laplace–Beltrami operator $\widetilde{\Delta_\alpha}$ on `CylProdL2 α` with domain
`cylTestSubmodule α` (`Quantum_confinement.tex:374-376`). -/
def cylLaplaceBeltramiProdOp (α : ℝ) : CylProdL2 α →ₗ.[ℂ] CylProdL2 α where
  domain := cylTestSubmodule α
  toFun :=
    { toFun := fun u ↦
        cylTestToLp α (cylLaplaceTestFun α ((mem_cylTestSubmodule_iff α u.1).mp u.2).choose)
      map_add' := fun u₁ u₂ ↦ by
        have h1 := ((mem_cylTestSubmodule_iff α u₁.1).mp u₁.2).choose_spec
        have h2 := ((mem_cylTestSubmodule_iff α u₂.1).mp u₂.2).choose_spec
        have h12 := ((mem_cylTestSubmodule_iff α
          (u₁ + u₂ : cylTestSubmodule α).1).mp (u₁ + u₂).2).choose_spec
        have hψ : ((mem_cylTestSubmodule_iff α
            (u₁ + u₂ : cylTestSubmodule α).1).mp (u₁ + u₂).2).choose =
            ((mem_cylTestSubmodule_iff α u₁.1).mp u₁.2).choose +
              ((mem_cylTestSubmodule_iff α u₂.1).mp u₂.2).choose :=
          injective_cylTestToLp α <| by rw [h12, map_add, h1, h2]; rfl
        rw [hψ, map_add, map_add]
      map_smul' := fun c u ↦ by
        have h1 := ((mem_cylTestSubmodule_iff α u.1).mp u.2).choose_spec
        have hc := ((mem_cylTestSubmodule_iff α
          (c • u : cylTestSubmodule α).1).mp (c • u).2).choose_spec
        have hψ : ((mem_cylTestSubmodule_iff α
            (c • u : cylTestSubmodule α).1).mp (c • u).2).choose =
            c • ((mem_cylTestSubmodule_iff α u.1).mp u.2).choose :=
          injective_cylTestToLp α <| by rw [hc, map_smul, h1]; rfl
        rw [RingHom.id_apply, hψ, map_smul, map_smul] }

theorem cylLaplaceBeltramiProdOp_domain (α : ℝ) :
    (cylLaplaceBeltramiProdOp α).domain = cylTestSubmodule α := by rfl

theorem cylTestToLp_mem_cylLaplaceProdDomain (α : ℝ) (ψ : CylTestFun) :
    cylTestToLp α ψ ∈ (cylLaplaceBeltramiProdOp α).domain :=
  cylTestToLp_mem_cylTestSubmodule α ψ

theorem cylLaplaceBeltramiProdOp_apply (α : ℝ) (ψ : CylTestFun) :
    cylLaplaceBeltramiProdOp α ⟨cylTestToLp α ψ, cylTestToLp_mem_cylLaplaceProdDomain α ψ⟩ =
      cylTestToLp α (cylLaplaceTestFun α ψ) := by
  dsimp only [cylLaplaceBeltramiProdOp, LinearPMap.mk_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact congrArg (fun φ ↦ cylTestToLp α (cylLaplaceTestFun α φ))
    (injective_cylTestToLp α ((mem_cylTestSubmodule_iff α (cylTestToLp α ψ)).mp
      (cylTestToLp_mem_cylLaplaceProdDomain α ψ)).choose_spec)

theorem dense_cylLaplaceBeltramiProdOp_domain (α : ℝ) :
    Dense ((cylLaplaceBeltramiProdOp α).domain : Set (CylProdL2 α)) :=
  dense_cylTestSubmodule α

/-- The minimal Laplace–Beltrami operator $\widetilde{\Delta_\alpha}$ on
$L^2(\widetilde{M}_\alpha)$ (`Quantum_confinement.tex:374-376`). -/
def cylLaplaceBeltramiOp (α : ℝ) : CylManifoldL2 α →ₗ.[ℂ] CylManifoldL2 α :=
  LinearPMap.unitaryConj (cylManifoldToProdL2 α).symm (cylLaplaceBeltramiProdOp α)

theorem cylLaplaceBeltramiOp_def (α : ℝ) :
    cylLaplaceBeltramiOp α =
      LinearPMap.unitaryConj (cylManifoldToProdL2 α).symm (cylLaplaceBeltramiProdOp α) := by rfl

theorem dense_cylLaplaceBeltramiOp_domain (α : ℝ) :
    Dense ((cylLaplaceBeltramiOp α).domain : Set (CylManifoldL2 α)) :=
  LinearPMap.dense_unitaryConj_domain _ _ (dense_cylLaplaceBeltramiProdOp_domain α)

/-- Agreement of `cylLaplaceBeltramiOp α` with `TauCeti.Manifold.laplaceBeltrami` on
`GrushinCylinder α`. -/
theorem cylLaplaceBeltramiOp_eq_laplaceBeltrami (α : ℝ) (ψ : CylTestFun) :
    ∃ hdom : (cylManifoldToProdL2 α).symm (cylTestToLp α ψ) ∈ (cylLaplaceBeltramiOp α).domain,
      ⇑(cylLaplaceBeltramiOp α ⟨(cylManifoldToProdL2 α).symm (cylTestToLp α ψ), hdom⟩) =ᵐ[
          TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinCylinder α)]
        fun q : GrushinCylinder α ↦
          (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ).prod 𝓘(ℝ))
              (fun r ↦ (ψ (grushinCylinderToProd α r)).re) q : ℂ) +
            Complex.I * (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ).prod 𝓘(ℝ))
              (fun r ↦ (ψ (grushinCylinderToProd α r)).im) q : ℂ) := by
  let y : (cylLaplaceBeltramiProdOp α).domain :=
    ⟨cylTestToLp α ψ, cylTestToLp_mem_cylLaplaceProdDomain α ψ⟩
  have hdom : (cylManifoldToProdL2 α).symm (cylTestToLp α ψ) ∈ (cylLaplaceBeltramiOp α).domain :=
    LinearPMap.map_mem_unitaryConj_domain (cylManifoldToProdL2 α).symm
      (cylLaplaceBeltramiProdOp α) y
  refine ⟨hdom, ?_⟩
  have heq : cylLaplaceBeltramiOp α ⟨(cylManifoldToProdL2 α).symm (cylTestToLp α ψ), hdom⟩ =
      (cylManifoldToProdL2 α).symm (cylTestToLp α (cylLaplaceTestFun α ψ)) := by
    dsimp only [cylLaplaceBeltramiOp]
    rw [LinearPMap.unitaryConj_apply_map (cylManifoldToProdL2 α).symm
      (cylLaplaceBeltramiProdOp α) y, cylLaplaceBeltramiProdOp_apply]
  rw [heq]
  filter_upwards [coeFn_cylManifoldToProdL2_symm α (cylTestToLp α (cylLaplaceTestFun α ψ)),
    (measurePreserving_grushinCylinderToProd α).quasiMeasurePreserving.ae_eq_comp
      (coeFn_cylTestToLp α (cylLaplaceTestFun α ψ))] with q hq1 hq2
  dsimp only [Function.comp_apply] at hq1 hq2; rw [hq1, hq2]
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (grushinCylinderToProd α q).2
  have hcd2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ψ (p.1, (p.2 : AddCircle (2 * Real.pi)))) :=
    ψ.contDiff_lift.of_le (by simp)
  rw [laplaceBeltrami_grushinCylinder α (u := fun p ↦ (ψ p).re) q ht₀
      (Complex.reCLM.contDiff.comp hcd2).contDiffAt,
    laplaceBeltrami_grushinCylinder α (u := fun p ↦ (ψ p).im) q ht₀
      (Complex.imCLM.contDiff.comp hcd2).contDiffAt,
    ← grushinLaplaceBeltramiComplexExpr_eq_re_add_I_im α hcd2.contDiffAt,
    grushinLaplaceBeltramiComplexExpr_def]
  have hq_eq : grushinCylinderToProd α q =
      ((grushinCylinderToProd α q).1, (t₀ : AddCircle (2 * Real.pi))) := Prod.ext rfl ht₀.symm
  conv_lhs => rw [hq_eq]
  exact cylLaplaceTestFun_apply_coe α ψ (grushinCylinderToProd α q).1 t₀

/-- The unitarily equivalent Schrödinger-type operator
$\widetilde{A_\alpha} = \widetilde{U}_{\mathrm{tot}} \widetilde{\Delta_\alpha}
\widetilde{U}_{\mathrm{tot}}^{-1}$ on `CylDirectSumL2`
(`Quantum_confinement.tex:378-381`). -/
def cylSchrodingerOp (α : ℝ) : CylDirectSumL2 →ₗ.[ℂ] CylDirectSumL2 :=
  LinearPMap.unitaryConj (cylTotalEquiv α) (cylLaplaceBeltramiOp α)

theorem cylSchrodingerOp_def (α : ℝ) :
    cylSchrodingerOp α =
      LinearPMap.unitaryConj (cylTotalEquiv α) (cylLaplaceBeltramiOp α) := by rfl

theorem dense_cylSchrodingerOp_domain (α : ℝ) :
    Dense ((cylSchrodingerOp α).domain : Set CylDirectSumL2) :=
  LinearPMap.dense_unitaryConj_domain _ _ (dense_cylLaplaceBeltramiOp_domain α)

theorem isEssentiallySelfAdjoint_cylLaplaceBeltramiOp_iff (α : ℝ) :
    (cylLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ↔
      (cylSchrodingerOp α).IsEssentiallySelfAdjoint :=
  (LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff (cylTotalEquiv α)
    (cylLaplaceBeltramiOp α)).symm

/-- Domain characterization $\mathcal{D}(\widetilde{A_\alpha}) =
\widetilde{\mathcal{F}}_2\,C_c^\infty(\mathbb{R}^+ \times S^1)$
(`Quantum_confinement.tex:381`). -/
theorem mem_cylSchrodingerOp_domain_iff (α : ℝ) (u : CylDirectSumL2) :
    u ∈ (cylSchrodingerOp α).domain ↔
      ∃ ψ : CylTestFun, cylPartialFourierEquiv (cylFlatTestToLp ψ) = u := by
  have heq : u ∈ (cylSchrodingerOp α).domain ↔
      cylPartialFourierEquiv.symm u ∈
        (LinearPMap.unitaryConj (cylGaugeEquiv α) (cylLaplaceBeltramiProdOp α)).domain := by
    rw [cylSchrodingerOp_def, cylLaplaceBeltramiOp_def, LinearPMap.mem_unitaryConj_domain_iff,
      LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.mem_unitaryConj_domain_iff,
      cylTotalEquiv_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.apply_symm_apply]
  rw [heq, LinearPMap.mem_unitaryConj_domain_iff, cylLaplaceBeltramiProdOp_domain,
    mem_cylTestSubmodule_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨cylGaugeTestFun (-α) φ, by
      rw [← cylGaugeEquiv_cylTestToLp, hφ, (cylGaugeEquiv α).apply_symm_apply,
        cylPartialFourierEquiv.apply_symm_apply]⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨cylGaugeTestFun α ψ, by
      rw [← hψ, cylPartialFourierEquiv.symm_apply_apply, cylGaugeEquiv_symm_cylFlatTestToLp]⟩⟩

theorem cylSchrodingerOp_domain_mem (α : ℝ) (ψ : CylTestFun) :
    cylPartialFourierEquiv (cylFlatTestToLp ψ) ∈ (cylSchrodingerOp α).domain :=
  (mem_cylSchrodingerOp_domain_iff α _).mpr ⟨ψ, rfl⟩

/-- Explicit evaluation of $\widetilde{A_\alpha}$ on $\widetilde{\mathcal{F}}_2 \psi$. -/
theorem cylSchrodingerOp_apply_cylFlatTestToLp (α : ℝ) (ψ : CylTestFun) :
    cylSchrodingerOp α ⟨cylPartialFourierEquiv (cylFlatTestToLp ψ),
        cylSchrodingerOp_domain_mem α ψ⟩ =
      cylPartialFourierEquiv (cylFlatTestToLp
        (cylGaugeTestFun (-α) (cylLaplaceTestFun α (cylGaugeTestFun α ψ)))) := by
  let x_prod : (cylLaplaceBeltramiProdOp α).domain :=
    ⟨cylTestToLp α (cylGaugeTestFun α ψ), cylTestToLp_mem_cylLaplaceProdDomain α _⟩
  let x_man : (cylLaplaceBeltramiOp α).domain :=
    ⟨(cylManifoldToProdL2 α).symm x_prod.1,
      LinearPMap.map_mem_unitaryConj_domain (cylManifoldToProdL2 α).symm
        (cylLaplaceBeltramiProdOp α) x_prod⟩
  have htot : cylTotalEquiv α x_man.1 = cylPartialFourierEquiv (cylFlatTestToLp ψ) := by
    simp only [cylTotalEquiv_def, LinearIsometryEquiv.trans_apply, x_man, x_prod,
      LinearIsometryEquiv.apply_symm_apply, cylGaugeEquiv_cylTestToLp, cylGaugeTestFun_cancel_neg]
  have hsub : (⟨cylPartialFourierEquiv (cylFlatTestToLp ψ),
      cylSchrodingerOp_domain_mem α ψ⟩ : (cylSchrodingerOp α).domain) =
      ⟨cylTotalEquiv α x_man.1,
        LinearPMap.map_mem_unitaryConj_domain (cylTotalEquiv α) (cylLaplaceBeltramiOp α) x_man⟩ :=
    Subtype.ext htot.symm
  rw [hsub]; dsimp only [cylSchrodingerOp]
  rw [LinearPMap.unitaryConj_apply_map (cylTotalEquiv α) (cylLaplaceBeltramiOp α) x_man]
  have hman : cylLaplaceBeltramiOp α x_man =
      (cylManifoldToProdL2 α).symm (cylTestToLp α (cylLaplaceTestFun α (cylGaugeTestFun α ψ))) := by
    dsimp only [cylLaplaceBeltramiOp, x_man]
    rw [LinearPMap.unitaryConj_apply_map, cylLaplaceBeltramiProdOp_apply]
  rw [hman]
  simp only [cylTotalEquiv_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, cylGaugeEquiv_cylTestToLp]

/-- The 1D discrete-mode Sturm–Liouville fiber operator $\widetilde{A_\alpha(k)} = A_\alpha(k)$ on
`GrushinFiberL2` (`Quantum_confinement.tex:382`). -/
abbrev cylFiberOp (α : ℝ) (k : ℤ) : GrushinFiberL2 →ₗ.[ℂ] GrushinFiberL2 :=
  grushinFiberOp α (k : ℝ)

theorem cylFiberOp_domain (α : ℝ) (k : ℤ) : (cylFiberOp α k).domain = posRealTestSubmodule :=
  grushinFiberOp_domain α (k : ℝ)

theorem dense_cylFiberOp_domain (α : ℝ) (k : ℤ) :
    Dense ((cylFiberOp α k).domain : Set GrushinFiberL2) :=
  dense_grushinFiberOp_domain α (k : ℝ)

theorem isFormalAdjoint_cylFiberOp (α : ℝ) (k : ℤ) :
    (cylFiberOp α k).IsFormalAdjoint (cylFiberOp α k) :=
  isFormalAdjoint_grushinFiberOp α (k : ℝ)

theorem isClosable_cylFiberOp (α : ℝ) (k : ℤ) : (cylFiberOp α k).IsClosable :=
  isClosable_grushinFiberOp α (k : ℝ)

/-- The finitely-supported algebraic direct sum operator
$\widetilde{C_\alpha} = \bigoplus_{k \in \mathbb{Z}} \widetilde{A_\alpha(k)}$ on
`CylDirectSumL2` (`Quantum_confinement.tex:392`). -/
def cylAlgDirectSumOp (α : ℝ) : CylDirectSumL2 →ₗ.[ℂ] CylDirectSumL2 :=
  algDirectSumOp (cylFiberOp α)

theorem cylAlgDirectSumOp_def (α : ℝ) : cylAlgDirectSumOp α = algDirectSumOp (cylFiberOp α) := by
  rfl

theorem dense_cylAlgDirectSumOp_domain (α : ℝ) :
    Dense ((cylAlgDirectSumOp α).domain : Set CylDirectSumL2) :=
  dense_algDirectSumOp_domain (dense_cylFiberOp_domain α)

theorem isFormalAdjoint_cylAlgDirectSumOp (α : ℝ) :
    (cylAlgDirectSumOp α).IsFormalAdjoint (cylAlgDirectSumOp α) :=
  isFormalAdjoint_algDirectSumOp (isFormalAdjoint_cylFiberOp α)

section DirectSumOp

variable {ι : Type*} {G : ι → Type*} [∀ k, NormedAddCommGroup (G k)]
  [∀ k, InnerProductSpace ℂ (G k)]

/-- The domain of the $\ell^2$-direct sum operator $\bigoplus_{k} T_k$ on `lp G 2`. -/
def directSumOpDomain (T : ∀ k : ι, G k →ₗ.[ℂ] G k) : Submodule ℂ (lp G 2) where
  carrier := {w : lp G 2 | ∃ hw : ∀ k : ι, w k ∈ (T k).domain,
    Memℓp (fun k : ι ↦ T k ⟨w k, hw k⟩) 2}
  zero_mem' := ⟨fun k ↦ (T k).domain.zero_mem, by
    have h0 : (fun k : ι ↦ T k ⟨(0 : lp G 2) k, (T k).domain.zero_mem⟩) = (0 : lp G 2) := by
      funext k
      have hz : (⟨(0 : lp G 2) k, (T k).domain.zero_mem⟩ : (T k).domain) = 0 := Subtype.ext rfl
      rw [hz, LinearPMap.map_zero, lp.coeFn_zero, Pi.zero_apply]
    rw [h0]; exact (0 : lp G 2).2⟩
  add_mem' := fun {u v} ⟨hu, hmu⟩ ⟨hv, hmv⟩ ↦ ⟨fun k ↦ (T k).domain.add_mem (hu k) (hv k), by
    rw [show (fun k : ι ↦ T k ⟨(u + v) k, (T k).domain.add_mem (hu k) (hv k)⟩) =
        (fun k : ι ↦ T k ⟨u k, hu k⟩) + (fun k : ι ↦ T k ⟨v k, hv k⟩) from
      funext fun k ↦ (T k).map_add ⟨u k, hu k⟩ ⟨v k, hv k⟩]
    exact hmu.add hmv⟩
  smul_mem' := fun c {u} ⟨hu, hmu⟩ ↦ ⟨fun k ↦ (T k).domain.smul_mem c (hu k), by
    rw [show (fun k : ι ↦ T k ⟨(c • u) k, (T k).domain.smul_mem c (hu k)⟩) =
        c • (fun k : ι ↦ T k ⟨u k, hu k⟩) from funext fun k ↦ (T k).map_smul c ⟨u k, hu k⟩]
    exact hmu.const_smul c⟩

/-- The full $\ell^2$-direct sum operator $\bigoplus_{k} T_k$ on `lp G 2`. -/
def directSumOp (T : ∀ k : ι, G k →ₗ.[ℂ] G k) : lp G 2 →ₗ.[ℂ] lp G 2 where
  domain := directSumOpDomain T
  toFun :=
    { toFun := fun w ↦ ⟨fun k ↦ T k ⟨(w : lp G 2) k, w.2.1 k⟩, w.2.2⟩
      map_add' := fun u v ↦ lp.ext <| funext fun k ↦
        (T k).map_add ⟨(u : lp G 2) k, u.2.1 k⟩ ⟨(v : lp G 2) k, v.2.1 k⟩
      map_smul' := fun c u ↦ lp.ext <| funext fun k ↦
        (T k).map_smul c ⟨(u : lp G 2) k, u.2.1 k⟩ }

theorem mem_directSumOp_domain_iff (T : ∀ k : ι, G k →ₗ.[ℂ] G k) (w : lp G 2) :
    w ∈ (directSumOp T).domain ↔
      ∃ hw : ∀ k : ι, w k ∈ (T k).domain, Memℓp (fun k : ι ↦ T k ⟨w k, hw k⟩) 2 := Iff.rfl

@[simp]
theorem directSumOp_apply_coord (T : ∀ k : ι, G k →ₗ.[ℂ] G k) (w : (directSumOp T).domain) (k : ι) :
    (directSumOp T w) k =
      T k ⟨(w : lp G 2) k, ((mem_directSumOp_domain_iff T w.1).mp w.2).1 k⟩ := by rfl

theorem isFormalAdjoint_directSumOp {T : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hsym : ∀ k : ι, (T k).IsFormalAdjoint (T k)) :
    (directSumOp T).IsFormalAdjoint (directSumOp T) := fun u v ↦ by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun k ↦
    hsym k ⟨(u : lp G 2) k, ((mem_directSumOp_domain_iff T u.1).mp u.2).1 k⟩
      ⟨(v : lp G 2) k, ((mem_directSumOp_domain_iff T v.1).mp v.2).1 k⟩

theorem isClosed_directSumOp {T : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hcl : ∀ k : ι, (T k).IsClosed) : (directSumOp T).IsClosed := by
  change IsClosed ((directSumOp T).graph : Set (lp G 2 × lp G 2))
  rw [← isSeqClosed_iff_isClosed]
  rintro p p_lim hp_mem hp_tend
  have h1_tend := continuous_fst.continuousAt.tendsto.comp hp_tend
  have h2_tend := continuous_snd.continuousAt.tendsto.comp hp_tend
  have hcoord : ∀ k : ι, ∃ hk : p_lim.1 k ∈ (T k).domain, T k ⟨p_lim.1 k, hk⟩ = p_lim.2 k := by
    intro k
    let ev : lp G 2 →ₗ[ℂ] G k :=
      { toFun := fun w ↦ w k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have heval : Continuous (fun w : lp G 2 ↦ w k) :=
      (ev.mkContinuous 1 fun w ↦ by
        change ‖w k‖ ≤ 1 * ‖w‖
        rw [one_mul]
        exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) w k).continuous
    have hpt := (heval.continuousAt.tendsto.comp h1_tend).prodMk_nhds
      (heval.continuousAt.tendsto.comp h2_tend)
    have hmem : ∀ n : ℕ, ((p n).1 k, (p n).2 k) ∈ (T k).graph := fun n ↦ by
      obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff (directSumOp T)).mp (hp_mem n)
      exact (LinearPMap.mem_graph_iff (T k)).mpr
        ⟨⟨(w : lp G 2) k, ((mem_directSumOp_domain_iff T w.1).mp w.2).1 k⟩,
          congrArg (fun z : lp G 2 ↦ z k) hw1, congrArg (fun z : lp G 2 ↦ z k) hw2⟩
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff (T k)).mp
      ((hcl k).mem_of_tendsto hpt (Eventually.of_forall hmem))
    dsimp only at hy1 hy2
    have hdom : p_lim.1 k ∈ (T k).domain := by rw [← hy1]; exact y.2
    exact ⟨hdom, by rw [show (⟨p_lim.1 k, hdom⟩ : (T k).domain) = y from Subtype.ext hy1.symm, hy2]⟩
  have hmem_lp : Memℓp (fun k : ι ↦ T k ⟨p_lim.1 k, (hcoord k).1⟩) 2 := by
    rw [show (fun k : ι ↦ T k ⟨p_lim.1 k, (hcoord k).1⟩) = fun k : ι ↦ p_lim.2 k from
      funext fun k ↦ (hcoord k).2]
    exact p_lim.2.2
  refine (LinearPMap.mem_graph_iff (directSumOp T)).mpr
    ⟨⟨p_lim.1, fun k ↦ (hcoord k).1, hmem_lp⟩, rfl, lp.ext (funext fun k ↦ (hcoord k).2)⟩

theorem algDirectSumOp_le_directSumOp {T S : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hle : ∀ k : ι, T k ≤ S k) : algDirectSumOp T ≤ directSumOp S := by
  refine ⟨fun w hw ↦ ?_, fun w v hwv ↦ ?_⟩
  · have hw' := (mem_algDirectSumOp_domain_iff T w).mp hw
    have hdom : ∀ k : ι, w k ∈ (S k).domain := fun k ↦ (hle k).1 (hw'.2 k)
    refine (mem_directSumOp_domain_iff S w).mpr ⟨hdom, ?_⟩
    rw [show (fun k : ι ↦ S k ⟨w k, hdom k⟩) = ⇑(algDirectSumOp T ⟨w, hw⟩) from funext fun k ↦ by
      rw [algDirectSumOp_apply_coord]; exact ((hle k).2 (y := ⟨w k, hdom k⟩) rfl).symm]
    exact (algDirectSumOp T ⟨w, hw⟩).2
  · apply lp.ext; funext k
    rw [algDirectSumOp_apply_coord, directSumOp_apply_coord]
    exact (hle k).2 (congrArg (fun z : lp G 2 ↦ z k) hwv)

end DirectSumOp

/-- The closed $\ell^2$-direct sum operator
$\widetilde{B_\alpha} = \bigoplus_{k \in \mathbb{Z}} \overline{\widetilde{A_\alpha(k)}}$ on
`CylDirectSumL2` (`Quantum_confinement.tex:383-387`). -/
def cylDirectSumClosureOp (α : ℝ) : CylDirectSumL2 →ₗ.[ℂ] CylDirectSumL2 :=
  directSumOp (fun k : ℤ ↦ (cylFiberOp α k).closure)

theorem cylDirectSumClosureOp_def (α : ℝ) :
    cylDirectSumClosureOp α = directSumOp (fun k : ℤ ↦ (cylFiberOp α k).closure) := by rfl

theorem isClosed_cylDirectSumClosureOp (α : ℝ) : (cylDirectSumClosureOp α).IsClosed :=
  isClosed_directSumOp fun k ↦ (isClosable_cylFiberOp α k).closure_isClosed

theorem isFormalAdjoint_cylDirectSumClosureOp (α : ℝ) :
    (cylDirectSumClosureOp α).IsFormalAdjoint (cylDirectSumClosureOp α) :=
  isFormalAdjoint_directSumOp fun k ↦ (isFormalAdjoint_cylFiberOp α k).closure

theorem cylAlgDirectSumOp_le_cylDirectSumClosureOp (α : ℝ) :
    cylAlgDirectSumOp α ≤ cylDirectSumClosureOp α :=
  algDirectSumOp_le_directSumOp fun k ↦ LinearPMap.le_closure (cylFiberOp α k)

/-! ### 2. Intertwining of $\widetilde{\Delta_\alpha}$ with the Fiber Operators
$\widetilde{A_\alpha(k)}$ -/

private lemma deriv_cylFourierModeTest (ψ : CylTestFun) (k : ℤ) :
    deriv (cylFourierModeTest ψ k : ℝ → ℂ) = cylFourierModeTest (cylDerivX ψ) k := by
  funext x
  let K : Set ℝ := Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc
  let g : ℝ → ℝ → ℂ := fun s t ↦
    ψ (s, (t : AddCircle (2 * Real.pi))) * star (fourier k (t : AddCircle (2 * Real.pi)))
  have hf_cd : ContDiff ℝ 1 (Function.uncurry g) :=
    (ψ.contDiff_lift.mul ((contDiff_star_fourier k).comp contDiff_snd)).of_le (by simp)
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x)
    (u := univ) Filter.univ_mem hK hK.measure_lt_top.ne Subset.rfl hf_cd.contDiffOn
  have hint_fderiv : Integrable (fun t : ℝ ↦ fderiv ℝ (fun s ↦ g s t) x) (volume.restrict K) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ g s p.2) p.1) (univ ×ˢ K) :=
      (hf_cd.contDiffOn.fderiv_left isOpen_univ (n := 0)).continuousOn
    exact (hc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
      ⟨trivial, ht⟩).integrableOn_compact hK
  have hrew : (fun s : ℝ ↦ (cylFourierModeTest ψ k : ℝ → ℂ) s) =
      (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) • fun s : ℝ ↦ ∫ t in K, g s t ∂volume :=
    funext fun s ↦ by
      rw [cylFourierModeTest_apply, Pi.smul_apply, smul_eq_mul, integral_circle_eq_Icc]
  change deriv (fun s : ℝ ↦ (cylFourierModeTest ψ k : ℝ → ℂ) s) x = _
  rw [hrew, (hfd.hasDerivAt.const_smul (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)).deriv,
    ContinuousLinearMap.integral_apply hint_fderiv, cylFourierModeTest_apply, smul_eq_mul,
    integral_circle_eq_Icc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ ψ (s, (t : AddCircle (2 * Real.pi)))) x :=
    ((ψ.contDiff_lift.differentiable (by simp)).differentiableAt).comp x
      (differentiableAt_id.prodMk (differentiableAt_const t))
  change deriv (fun s ↦ ψ (s, (t : AddCircle (2 * Real.pi))) *
      star (fourier k (t : AddCircle (2 * Real.pi)))) x = _
  rw [deriv_mul_const hdiff, cylDerivX_apply]

private lemma cylFourierModeTest_derivTheta (ψ : CylTestFun) (k : ℤ) (x : ℝ) :
    cylFourierModeTest (cylDerivTheta ψ) k x =
      (Complex.I * (k : ℂ)) * cylFourierModeTest ψ k x := by
  let u : ℝ → ℂ := fun t ↦ Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I)
  let u' : ℝ → ℂ := fun t ↦ (-(k : ℂ) * Complex.I) * u t
  let v : ℝ → ℂ := fun t ↦ ψ (x, (t : AddCircle (2 * Real.pi)))
  let v' : ℝ → ℂ := fun t ↦ cylDerivTheta ψ (x, (t : AddCircle (2 * Real.pi)))
  have hu_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (0 + 2 * Real.pi), HasDerivAt u (u' t) t := fun t _ ↦ by
    have hd := ((hasDerivAt_id t).smul_const (-(k : ℂ) * Complex.I)).cexp
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [u, id]; rw [Complex.real_smul]; ring_nf
    · dsimp only [u', u, id]
      simp only [one_smul, Complex.real_smul]
      rw [show (t : ℂ) * (-(k : ℂ) * Complex.I) = -(k : ℂ) * (t : ℂ) * Complex.I by ring]
      ring
  have hv_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (0 + 2 * Real.pi), HasDerivAt v (v' t) t := fun t _ ↦ by
    have hdiff : DifferentiableAt ℝ v t :=
      ((ψ.contDiff_lift.differentiable (by simp)).differentiableAt).comp t
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hder : deriv v t = v' t := (cylDerivTheta_apply_coe ψ x t).symm
    exact hder ▸ hdiff.hasDerivAt
  have hu'_cont : Continuous u' :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hv'_cont : Continuous v' :=
    ((cylDerivTheta ψ).contDiff_lift.continuous).comp (continuous_const.prodMk continuous_id)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    (hu'_cont.intervalIntegrable 0 (0 + 2 * Real.pi))
    (hv'_cont.intervalIntegrable 0 (0 + 2 * Real.pi))
  have hper_coe : ((0 + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      ((0 : ℝ) : AddCircle (2 * Real.pi)) := by rw [zero_add, AddCircle.coe_period]; rfl
  have hu_per : u (0 + 2 * Real.pi) = u 0 := by
    dsimp only [u]; rw [← star_fourier_coe_eq, ← star_fourier_coe_eq, hper_coe]
  have hv_per : v (0 + 2 * Real.pi) = v 0 := by dsimp only [v]; rw [hper_coe]
  rw [hu_per, hv_per, sub_self] at hibp
  have hrew1 : (∫ t in (0 : ℝ)..(0 + 2 * Real.pi),
        cylDerivTheta ψ (x, (t : AddCircle (2 * Real.pi))) *
          star (fourier k (t : AddCircle (2 * Real.pi)))) =
      ∫ t in (0 : ℝ)..(0 + 2 * Real.pi), u t * v' t :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [star_fourier_coe_eq, mul_comm]
  have hrew2 : (∫ t in (0 : ℝ)..(0 + 2 * Real.pi),
        ψ (x, (t : AddCircle (2 * Real.pi))) * star (fourier k (t : AddCircle (2 * Real.pi)))) =
      ∫ t in (0 : ℝ)..(0 + 2 * Real.pi), u t * v t :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [star_fourier_coe_eq, mul_comm]
  rw [cylFourierModeTest_apply, cylFourierModeTest_apply,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ cylDerivTheta ψ (x, θ) * star (fourier k θ)),
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ ψ (x, θ) * star (fourier k θ)),
    hrew1, hrew2, hibp,
    show (fun t : ℝ ↦ u' t * v t) = fun t : ℝ ↦ (-(k : ℂ) * Complex.I) * (u t * v t) from
      funext fun t ↦ by dsimp only [u']; ring,
    intervalIntegral.integral_const_mul]
  ring

private lemma radial_gauge_laplace_complex (α : ℝ) {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hf : ContDiff ℝ 2 f) :
    ((x ^ (-α / 2) : ℝ) : ℂ) *
        (deriv (deriv (fun s : ℝ ↦ ((s ^ (α / 2) : ℝ) : ℂ) * f s)) x -
          ((α / x : ℝ) : ℂ) * deriv (fun s : ℝ ↦ ((s ^ (α / 2) : ℝ) : ℂ) * f s) x) =
      deriv (deriv f) x + ((grushinFiberPotential α 0 x : ℝ) : ℂ) * f x := by
  let w : ℝ → ℂ := fun s ↦ ((s ^ (α / 2) : ℝ) : ℂ)
  let w1 : ℝ → ℂ := fun s ↦ ((α / 2 * s ^ (α / 2 - 1) : ℝ) : ℂ)
  let w2 : ℝ → ℂ := fun s ↦ ((α / 2 * (α / 2 - 1) * s ^ (α / 2 - 2) : ℝ) : ℂ)
  have hw_d : ∀ s > 0, HasDerivAt w (w1 s) s := fun s hs ↦
    (Real.hasDerivAt_rpow_const (p := α / 2) (Or.inl hs.ne')).ofReal_comp
  have hw1_d : HasDerivAt w1 (w2 x) x :=
    (((Real.hasDerivAt_rpow_const (p := α / 2 - 1) (Or.inl hx.ne')).const_mul
      (α / 2)).ofReal_comp).congr_deriv (by dsimp only [w2]; push_cast; ring_nf)
  have hf_d : ∀ s, DifferentiableAt ℝ f s := fun s ↦
    (hf.differentiable (by norm_num)).differentiableAt
  have hf'_d : DifferentiableAt ℝ (deriv f) x :=
    ((hf.of_le (by norm_num : (1 + 1 : ℕ∞ω) ≤ 2)).deriv'.differentiable
      one_ne_zero).differentiableAt
  have hp1 : ∀ s > 0, HasDerivAt (fun r ↦ w r * f r) (w1 s * f s + w s * deriv f s) s :=
    fun s hs ↦ (hw_d s hs).mul (hf_d s).hasDerivAt
  have hp2 : HasDerivAt (fun s ↦ w1 s * f s + w s * deriv f s)
      ((w2 x * f x + w1 x * deriv f x) + (w1 x * deriv f x + w x * deriv (deriv f) x)) x :=
    (hw1_d.mul (hf_d x).hasDerivAt).add ((hw_d x hx).mul hf'_d.hasDerivAt)
  have hd2 : deriv (deriv (fun r ↦ w r * f r)) x =
      w2 x * f x + 2 * w1 x * deriv f x + w x * deriv (deriv f) x := by
    have hev : deriv (fun r ↦ w r * f r) =ᶠ[𝓝 x] fun s ↦ w1 s * f s + w s * deriv f s :=
      (lt_mem_nhds hx).mono fun s hs ↦ (hp1 s hs).deriv
    rw [hev.deriv_eq, hp2.deriv]; ring
  change ((x ^ (-α / 2) : ℝ) : ℂ) *
      (deriv (deriv (fun s ↦ w s * f s)) x - ((α / x : ℝ) : ℂ) * deriv (fun s ↦ w s * f s) x) = _
  rw [hd2, (hp1 x hx).deriv]
  have h1c : ((x ^ (-α / 2) : ℝ) : ℂ) * w x = 1 := by
    dsimp only [w]; rw [← Complex.ofReal_mul, ← Real.rpow_add hx,
      show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  have h2c : ((x ^ (-α / 2) : ℝ) : ℂ) * w1 x = ((α / (2 * x) : ℝ) : ℂ) := by
    dsimp only [w1]; rw [← Complex.ofReal_mul, mul_left_comm, ← Real.rpow_add hx,
      show -α / 2 + (α / 2 - 1) = -1 by ring, Real.rpow_neg_one]
    congr 1; field_simp [hx.ne']
  have h3c : ((x ^ (-α / 2) : ℝ) : ℂ) * w2 x = ((α * (α - 2) / (4 * x ^ 2) : ℝ) : ℂ) := by
    dsimp only [w2]
    rw [← Complex.ofReal_mul, show x ^ (-α / 2) * (α / 2 * (α / 2 - 1) * x ^ (α / 2 - 2)) =
      α / 2 * (α / 2 - 1) * (x ^ (-α / 2) * x ^ (α / 2 - 2)) by ring, ← Real.rpow_add hx,
      show -α / 2 + (α / 2 - 2) = -(2 : ℝ) by ring, Real.rpow_neg hx.le, Real.rpow_two]
    congr 1; field_simp [hx.ne']; ring
  have hcf : ((x ^ (-α / 2) : ℝ) : ℂ) * w2 x -
      ((α / x : ℝ) : ℂ) * (((x ^ (-α / 2) : ℝ) : ℂ) * w1 x) =
      ((grushinFiberPotential α 0 x : ℝ) : ℂ) := by
    rw [h3c, h2c, grushinFiberPotential_def, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; field_simp [hx.ne']; ring
  have hcdf : 2 * (((x ^ (-α / 2) : ℝ) : ℂ) * w1 x) -
      ((α / x : ℝ) : ℂ) * (((x ^ (-α / 2) : ℝ) : ℂ) * w x) = 0 := by
    rw [h2c, h1c, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      show 2 * (α / (2 * x)) - α / x = 0 by field_simp [hx.ne']; ring, Complex.ofReal_zero]
  calc
    ((x ^ (-α / 2) : ℝ) : ℂ) *
        (w2 x * f x + 2 * w1 x * deriv f x + w x * deriv (deriv f) x -
          ((α / x : ℝ) : ℂ) * (w1 x * f x + w x * deriv f x))
      = (((x ^ (-α / 2) : ℝ) : ℂ) * w x) * deriv (deriv f) x +
          (((x ^ (-α / 2) : ℝ) : ℂ) * w2 x -
            ((α / x : ℝ) : ℂ) * (((x ^ (-α / 2) : ℝ) : ℂ) * w1 x)) * f x +
          (2 * (((x ^ (-α / 2) : ℝ) : ℂ) * w1 x) -
            ((α / x : ℝ) : ℂ) * (((x ^ (-α / 2) : ℝ) : ℂ) * w x)) * deriv f x := by ring
    _ = deriv (deriv f) x + ((grushinFiberPotential α 0 x : ℝ) : ℂ) * f x := by
          rw [hcf, hcdf, h1c]; ring

private lemma cylGaugeTestFun_laplace_gaugeTestFun (α : ℝ) (ψ : CylTestFun)
    {x : ℝ} (hx : 0 < x) (θ : AddCircle (2 * Real.pi)) :
    cylGaugeTestFun (-α) (cylLaplaceTestFun α (cylGaugeTestFun α ψ)) (x, θ) =
      cylDerivX (cylDerivX ψ) (x, θ) +
        ((grushinFiberPotential α 0 x : ℝ) : ℂ) * ψ (x, θ) +
        ((x ^ (2 * α) : ℝ) : ℂ) * cylDerivTheta (cylDerivTheta ψ) (x, θ) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [cylGaugeTestFun_apply, cylLaplaceTestFun_apply_coe]
  have hf_cd : ContDiff ℝ 2 (fun s : ℝ ↦ ψ (s, (t : AddCircle (2 * Real.pi)))) :=
    (ψ.contDiff_lift.comp (contDiff_id.prodMk (contDiff_const (c := t)))).of_le (by simp)
  have hrad := radial_gauge_laplace_complex α hx hf_cd
  have hang : deriv (deriv (fun s : ℝ ↦
        cylGaugeTestFun α ψ (x, (s : AddCircle (2 * Real.pi))))) t =
      ((x ^ (α / 2) : ℝ) : ℂ) *
        cylDerivTheta (cylDerivTheta ψ) (x, (t : AddCircle (2 * Real.pi))) := by
    have hdiff1 : ∀ s : ℝ,
        DifferentiableAt ℝ (fun r : ℝ ↦ ψ (x, (r : AddCircle (2 * Real.pi)))) s := fun s ↦
      ((ψ.contDiff_lift.differentiable (by simp)).differentiableAt).comp s
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hdiff2 : DifferentiableAt ℝ
        (fun s : ℝ ↦ deriv (fun r : ℝ ↦ ψ (x, (r : AddCircle (2 * Real.pi)))) s) t := by
      rw [show (fun s : ℝ ↦ deriv (fun r : ℝ ↦ ψ (x, (r : AddCircle (2 * Real.pi)))) s) =
          fun s : ℝ ↦ cylDerivTheta ψ (x, (s : AddCircle (2 * Real.pi))) from
        funext fun s ↦ (cylDerivTheta_apply_coe ψ x s).symm]
      exact (((cylDerivTheta ψ).contDiff_lift.differentiable (by simp)).differentiableAt).comp t
        ((differentiableAt_const x).prodMk differentiableAt_id)
    rw [show (fun s : ℝ ↦ cylGaugeTestFun α ψ (x, (s : AddCircle (2 * Real.pi)))) =
          fun s : ℝ ↦ ((x ^ (α / 2) : ℝ) : ℂ) * ψ (x, (s : AddCircle (2 * Real.pi))) from
        funext fun s ↦ cylGaugeTestFun_apply α ψ (x, (s : AddCircle (2 * Real.pi))),
      show deriv (fun s : ℝ ↦ ((x ^ (α / 2) : ℝ) : ℂ) * ψ (x, (s : AddCircle (2 * Real.pi)))) =
          fun s : ℝ ↦ ((x ^ (α / 2) : ℝ) : ℂ) *
            deriv (fun r : ℝ ↦ ψ (x, (r : AddCircle (2 * Real.pi)))) s from
        funext fun s ↦ deriv_const_mul _ (hdiff1 s),
      deriv_const_mul _ hdiff2, cylDerivTheta_apply_coe]
    congr 2; exact funext fun s ↦ (cylDerivTheta_apply_coe ψ x s).symm
  have hpow : ((x ^ (-α / 2) : ℝ) : ℂ) * (((x ^ (2 * α) : ℝ) : ℂ) * ((x ^ (α / 2) : ℝ) : ℂ)) =
      ((x ^ (2 * α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_left_comm (x ^ (-α / 2)),
      ← Real.rpow_add hx, show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, mul_one]
  rw [show (fun s : ℝ ↦ cylGaugeTestFun α ψ (s, (t : AddCircle (2 * Real.pi)))) =
        fun s : ℝ ↦ ((s ^ (α / 2) : ℝ) : ℂ) * ψ (s, (t : AddCircle (2 * Real.pi))) from
      funext fun s ↦ cylGaugeTestFun_apply α ψ (s, (t : AddCircle (2 * Real.pi))), hang]
  calc
    ((x ^ (-α / 2) : ℝ) : ℂ) *
        (deriv (deriv (fun s : ℝ ↦ ((s ^ (α / 2) : ℝ) : ℂ) *
            ψ (s, (t : AddCircle (2 * Real.pi))))) x +
          ((x ^ (2 * α) : ℝ) : ℂ) * (((x ^ (α / 2) : ℝ) : ℂ) *
            cylDerivTheta (cylDerivTheta ψ) (x, (t : AddCircle (2 * Real.pi)))) -
          ((α / x : ℝ) : ℂ) * deriv (fun s : ℝ ↦ ((s ^ (α / 2) : ℝ) : ℂ) *
            ψ (s, (t : AddCircle (2 * Real.pi)))) x)
      = ((x ^ (-α / 2) : ℝ) : ℂ) *
          (deriv (deriv (fun s : ℝ ↦ ((s ^ (α / 2) : ℝ) : ℂ) *
              ψ (s, (t : AddCircle (2 * Real.pi))))) x -
            ((α / x : ℝ) : ℂ) * deriv (fun s : ℝ ↦ ((s ^ (α / 2) : ℝ) : ℂ) *
              ψ (s, (t : AddCircle (2 * Real.pi)))) x) +
        (((x ^ (-α / 2) : ℝ) : ℂ) * (((x ^ (2 * α) : ℝ) : ℂ) * ((x ^ (α / 2) : ℝ) : ℂ))) *
          cylDerivTheta (cylDerivTheta ψ) (x, (t : AddCircle (2 * Real.pi))) := by ring
    _ = cylDerivX (cylDerivX ψ) (x, (t : AddCircle (2 * Real.pi))) +
          ((grushinFiberPotential α 0 x : ℝ) : ℂ) * ψ (x, (t : AddCircle (2 * Real.pi))) +
          ((x ^ (2 * α) : ℝ) : ℂ) *
            cylDerivTheta (cylDerivTheta ψ) (x, (t : AddCircle (2 * Real.pi))) := by
        rw [hrad, hpow]; simp only [cylDerivX_apply]

/-- **Key intertwining identity on Fourier modes**:
$\widetilde{\mathcal{F}}_2(\widetilde{U}_\alpha \widetilde{\Delta_\alpha} \widetilde{U}_\alpha^{-1}
\psi)_k(x) = (\partial_x^2 + V_{\alpha, k}(x))\,(\widetilde{\mathcal{F}}_2 \psi)_k(x)$
(`Quantum_confinement.tex:378-382`). -/
theorem cylFourierModeTest_laplace_gauge (α : ℝ) (ψ : CylTestFun) (k : ℤ) (x : ℝ) (hx : 0 < x) :
    cylFourierModeTest
        (cylGaugeTestFun (-α) (cylLaplaceTestFun α (cylGaugeTestFun α ψ))) k x =
      deriv (deriv (cylFourierModeTest ψ k : ℝ → ℂ)) x +
        ((grushinFiberPotential α (k : ℝ) x : ℝ) : ℂ) * cylFourierModeTest ψ k x := by
  have hint (φ : CylTestFun) :
      Integrable (fun θ : AddCircle (2 * Real.pi) ↦ φ (x, θ) * star (fourier k θ))
        (volume : Measure (AddCircle (2 * Real.pi))) :=
    ((φ.continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((fourier (T := 2 * Real.pi) k).continuous.star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let g1 : AddCircle (2 * Real.pi) → ℂ :=
    fun θ ↦ cylDerivX (cylDerivX ψ) (x, θ) * star (fourier k θ)
  let g2 : AddCircle (2 * Real.pi) → ℂ :=
    fun θ ↦ ((grushinFiberPotential α 0 x : ℝ) : ℂ) * (ψ (x, θ) * star (fourier k θ))
  let g3 : AddCircle (2 * Real.pi) → ℂ :=
    fun θ ↦ ((x ^ (2 * α) : ℝ) : ℂ) * (cylDerivTheta (cylDerivTheta ψ) (x, θ) * star (fourier k θ))
  have hg1 : Integrable g1 volume := hint (cylDerivX (cylDerivX ψ))
  have hg2 : Integrable g2 volume := (hint ψ).const_mul _
  have hg12 : Integrable (fun θ ↦ g1 θ + g2 θ) volume := hg1.add hg2
  have hg3 : Integrable g3 volume := (hint (cylDerivTheta (cylDerivTheta ψ))).const_mul _
  rw [cylFourierModeTest_apply,
    show (fun θ : AddCircle (2 * Real.pi) ↦
        cylGaugeTestFun (-α) (cylLaplaceTestFun α (cylGaugeTestFun α ψ)) (x, θ) *
          star (fourier k θ)) = fun θ ↦ (g1 θ + g2 θ) + g3 θ from
      funext fun θ ↦ by
        dsimp only [g1, g2, g3]; rw [cylGaugeTestFun_laplace_gaugeTestFun α ψ hx θ]; ring,
    integral_add hg12 hg3, integral_add hg1 hg2]
  dsimp only [g1, g2, g3]
  rw [integral_const_mul, integral_const_mul, mul_add, mul_add]
  have h1 : (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      ∫ θ : AddCircle (2 * Real.pi), cylDerivX (cylDerivX ψ) (x, θ) * star (fourier k θ) =
      deriv (deriv (cylFourierModeTest ψ k : ℝ → ℂ)) x := by
    rw [deriv_cylFourierModeTest, deriv_cylFourierModeTest, cylFourierModeTest_apply]
  have h3 : (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      ∫ θ : AddCircle (2 * Real.pi),
        cylDerivTheta (cylDerivTheta ψ) (x, θ) * star (fourier k θ) =
      -(((k : ℝ) ^ 2 : ℝ) : ℂ) * cylFourierModeTest ψ k x := by
    rw [← cylFourierModeTest_apply, cylFourierModeTest_derivTheta, cylFourierModeTest_derivTheta]
    push_cast
    calc Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * cylFourierModeTest ψ k x)
        = (Complex.I * Complex.I) * (k : ℂ) ^ 2 * cylFourierModeTest ψ k x := by ring
      _ = -((k : ℂ) ^ 2) * cylFourierModeTest ψ k x := by rw [Complex.I_mul_I]; ring
  rw [h1, mul_left_comm _ ((grushinFiberPotential α 0 x : ℝ) : ℂ), ← cylFourierModeTest_apply,
    mul_left_comm _ ((x ^ (2 * α) : ℝ) : ℂ), h3]
  have hpot : ((grushinFiberPotential α 0 x : ℝ) : ℂ) +
      ((x ^ (2 * α) : ℝ) : ℂ) * -(((k : ℝ) ^ 2 : ℝ) : ℂ) =
      ((grushinFiberPotential α (k : ℝ) x : ℝ) : ℂ) := by
    simp only [grushinFiberPotential_def]; push_cast; ring
  rw [← hpot]; ring

/-- Coordinatewise fiber action of $\widetilde{A_\alpha}$ on
$\widetilde{\mathcal{F}}_2 C_c^\infty(\mathbb{R}^+ \times S^1)$. -/
theorem cylSchrodingerOp_apply_cylFlatTestToLp_coord (α : ℝ) (ψ : CylTestFun) (k : ℤ) :
    (cylSchrodingerOp α ⟨cylPartialFourierEquiv (cylFlatTestToLp ψ),
        cylSchrodingerOp_domain_mem α ψ⟩) k =
      cylFiberOp α k ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
          (cylFourierModeTest ψ k),
        ambientToLp_mem_grushinFiberOp_domain α (k : ℝ) (cylFourierModeTest ψ k)⟩ := by
  rw [cylSchrodingerOp_apply_cylFlatTestToLp, cylPartialFourierEquiv_cylFlatTestToLp_coord]
  apply Lp.ext
  have hpos : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 < x := by
    rw [ae_restrict_iff' measurableSet_Ioi]; exact Eventually.of_forall fun _ hx ↦ hx
  filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict (Ioi (0 : ℝ)))
      (cylFourierModeTest
        (cylGaugeTestFun (-α) (cylLaplaceTestFun α (cylGaugeTestFun α ψ))) k),
    grushinFiberOp_apply_ambientToLp_ae α (k : ℝ) (cylFourierModeTest ψ k), hpos]
    with x hx1 hx2 hxpos
  rw [hx1, cylFourierModeTest_laplace_gauge α ψ k x hxpos]; exact hx2.symm

/-- Single-mode membership in $\mathcal{D}(\widetilde{A_\alpha})$ and exact intertwining
$\widetilde{A_\alpha}(\iota_k \varphi) = \iota_k(\widetilde{A_\alpha(k)} \varphi)$. -/
theorem cylSchrodingerOp_apply_single (α : ℝ) (k : ℤ) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    ∃ h : lp.single 2 k (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ) ∈
        (cylSchrodingerOp α).domain,
      cylSchrodingerOp α ⟨lp.single 2 k
          (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ), h⟩ =
        lp.single 2 k (cylFiberOp α k ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
          ambientToLp_mem_grushinFiberOp_domain α (k : ℝ) φ⟩) := by
  have hmode := cylPartialFourierEquiv_cylModeTestFun φ k
  have hdom : lp.single 2 k (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ) ∈
      (cylSchrodingerOp α).domain := by
    rw [← hmode]; exact cylSchrodingerOp_domain_mem α (cylModeTestFun φ k)
  refine ⟨hdom, ?_⟩
  have hsub : (⟨lp.single 2 k (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ),
      hdom⟩ : (cylSchrodingerOp α).domain) =
      ⟨cylPartialFourierEquiv (cylFlatTestToLp (cylModeTestFun φ k)),
        cylSchrodingerOp_domain_mem α (cylModeTestFun φ k)⟩ := Subtype.ext hmode.symm
  rw [hsub]; apply lp.ext; funext j
  rw [cylSchrodingerOp_apply_cylFlatTestToLp_coord]
  have hcoord : TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
      (cylFourierModeTest (cylModeTestFun φ k) j) =
      (lp.single 2 k (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ) :
        CylDirectSumL2) j := by
    rw [← cylPartialFourierEquiv_cylFlatTestToLp_coord, hmode]
  by_cases hjk : j = k
  · subst hjk
    have harg : (⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
          (cylFourierModeTest (cylModeTestFun φ j) j),
        ambientToLp_mem_grushinFiberOp_domain α (j : ℝ) _⟩ : (cylFiberOp α j).domain) =
        ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
          ambientToLp_mem_grushinFiberOp_domain α (j : ℝ) φ⟩ :=
      Subtype.ext (by simpa only [lp.coeFn_single, Pi.single_eq_same] using hcoord)
    rw [harg]; simp only [lp.coeFn_single, Pi.single_eq_same]
  · have harg : (⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
          (cylFourierModeTest (cylModeTestFun φ k) j),
        ambientToLp_mem_grushinFiberOp_domain α (j : ℝ) _⟩ : (cylFiberOp α j).domain) = 0 :=
      Subtype.ext (by
        change TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) _ = (0 : GrushinFiberL2)
        simpa only [lp.coeFn_single, Pi.single_eq_of_ne hjk] using hcoord)
    rw [harg, LinearPMap.map_zero]; simp only [lp.coeFn_single, Pi.single_eq_of_ne hjk]

private lemma lp_eq_sum_single {w : CylDirectSumL2} (hw : {k : ℤ | w k ≠ 0}.Finite) :
    w = ∑ k ∈ hw.toFinset, lp.single 2 k (w k) := by
  apply lp.ext; funext j
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hj : w j = 0
  · rw [hj]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [lp.coeFn_single]
    by_cases hjk : j = k
    · subst hjk; simp [hj]
    · exact Pi.single_eq_of_ne hjk _
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · intro hnot; exact (hnot (hw.mem_toFinset.mpr hj)).elim

/-! ### 3. Operator Inclusions, Formal Symmetry, and Closability -/

/-- Inclusion $\widetilde{C_\alpha} \le \widetilde{A_\alpha}$ on `CylDirectSumL2`. -/
theorem cylAlgDirectSumOp_le_cylSchrodingerOp (α : ℝ) :
    cylAlgDirectSumOp α ≤ cylSchrodingerOp α := by
  have hsingle : ∀ (k : ℤ) (x : (cylFiberOp α k).domain),
      ∃ h : lp.single 2 k (x : GrushinFiberL2) ∈ (cylSchrodingerOp α).domain,
        cylSchrodingerOp α ⟨lp.single 2 k (x : GrushinFiberL2), h⟩ =
          lp.single 2 k (cylFiberOp α k x) := by
    intro k x
    obtain ⟨φ, hφ⟩ := (mem_posRealTestSubmodule_iff x.1).mp (cylFiberOp_domain α k ▸ x.2)
    have hx_sub : x = ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
        ambientToLp_mem_grushinFiberOp_domain α (k : ℝ) φ⟩ := Subtype.ext hφ.symm
    subst hx_sub; exact cylSchrodingerOp_apply_single α k φ
  refine ⟨fun w hw ↦ ?_, fun w v hwv ↦ ?_⟩
  · have hw' := (mem_algDirectSumOp_domain_iff (cylFiberOp α) w).mp hw
    rw [lp_eq_sum_single hw'.1]
    exact Submodule.sum_mem _ fun k _ ↦ (hsingle k ⟨w k, hw'.2 k⟩).1
  · have hw' := (mem_algDirectSumOp_domain_iff (cylFiberOp α) w.1).mp w.2
    have hsub_sum : v = ∑ k ∈ hw'.1.toFinset,
        (⟨lp.single 2 k ((w : CylDirectSumL2) k),
          (hsingle k ⟨(w : CylDirectSumL2) k, hw'.2 k⟩).1⟩ : (cylSchrodingerOp α).domain) :=
      Subtype.ext (by rw [Submodule.coe_sum, ← hwv]; exact lp_eq_sum_single hw'.1)
    rw [hsub_sum]
    change algDirectSumOp (cylFiberOp α) w = (cylSchrodingerOp α).toFun _
    rw [map_sum]; apply lp.ext; funext j
    rw [lp.coeFn_sum, Finset.sum_apply]
    have hL : (algDirectSumOp (cylFiberOp α) w : CylDirectSumL2) j =
        cylFiberOp α j ⟨(w : CylDirectSumL2) j, hw'.2 j⟩ :=
      algDirectSumOp_apply_coord (cylFiberOp α) w j
    rw [hL]
    have hterm : ∀ k ∈ hw'.1.toFinset,
        ((cylSchrodingerOp α).toFun ⟨lp.single 2 k ((w : CylDirectSumL2) k),
          (hsingle k ⟨(w : CylDirectSumL2) k, hw'.2 k⟩).1⟩) j =
          (lp.single 2 k (cylFiberOp α k ⟨(w : CylDirectSumL2) k, hw'.2 k⟩) : CylDirectSumL2) j :=
      fun k _ ↦ congrArg (fun z : CylDirectSumL2 ↦ z j)
        (hsingle k ⟨(w : CylDirectSumL2) k, hw'.2 k⟩).2
    rw [Finset.sum_congr rfl hterm]
    by_cases hj : (w : CylDirectSumL2) j = 0
    · have hzero : (⟨(w : CylDirectSumL2) j, hw'.2 j⟩ : (cylFiberOp α j).domain) = 0 :=
        Subtype.ext hj
      rw [hzero, LinearPMap.map_zero]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [lp.coeFn_single]
      by_cases hjk : j = k
      · subst hjk; rw [Pi.single_eq_same, hzero, LinearPMap.map_zero]
      · exact Pi.single_eq_of_ne hjk _
    · symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hnot; exact (hnot (hw'.1.mem_toFinset.mpr hj)).elim

/-- Inclusion $\widetilde{A_\alpha} \le \widetilde{B_\alpha}$ on `CylDirectSumL2`
(`Quantum_confinement.tex:387`). -/
theorem cylSchrodingerOp_le_cylDirectSumClosureOp (α : ℝ) :
    cylSchrodingerOp α ≤ cylDirectSumClosureOp α := by
  refine ⟨fun u hu ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨ψ, rfl⟩ := (mem_cylSchrodingerOp_domain_iff α u).mp hu
    have hdom : ∀ k : ℤ, cylPartialFourierEquiv (cylFlatTestToLp ψ) k ∈
        (cylFiberOp α k).closure.domain := fun k ↦ by
      rw [cylPartialFourierEquiv_cylFlatTestToLp_coord]
      exact (LinearPMap.le_closure (cylFiberOp α k)).1
        (ambientToLp_mem_grushinFiberOp_domain α (k : ℝ) (cylFourierModeTest ψ k))
    refine (mem_directSumOp_domain_iff _ _).mpr ⟨hdom, ?_⟩
    rw [show (fun k : ℤ ↦ (cylFiberOp α k).closure
          ⟨cylPartialFourierEquiv (cylFlatTestToLp ψ) k, hdom k⟩) =
        fun k : ℤ ↦ (cylSchrodingerOp α ⟨cylPartialFourierEquiv (cylFlatTestToLp ψ),
          cylSchrodingerOp_domain_mem α ψ⟩) k from funext fun k ↦ by
      rw [cylSchrodingerOp_apply_cylFlatTestToLp_coord]
      exact ((LinearPMap.le_closure (cylFiberOp α k)).2
        (y := ⟨cylPartialFourierEquiv (cylFlatTestToLp ψ) k, hdom k⟩)
        (cylPartialFourierEquiv_cylFlatTestToLp_coord ψ k).symm).symm]
    exact (cylSchrodingerOp α ⟨cylPartialFourierEquiv (cylFlatTestToLp ψ),
      cylSchrodingerOp_domain_mem α ψ⟩).2
  · obtain ⟨ψ, hψ⟩ := (mem_cylSchrodingerOp_domain_iff α u.1).mp u.2
    have hu_eq : u = ⟨cylPartialFourierEquiv (cylFlatTestToLp ψ),
        cylSchrodingerOp_domain_mem α ψ⟩ := Subtype.ext hψ.symm
    rw [hu_eq]; apply lp.ext; funext k
    rw [cylSchrodingerOp_apply_cylFlatTestToLp_coord]
    have hR : (cylDirectSumClosureOp α v : CylDirectSumL2) k =
        (cylFiberOp α k).closure ⟨(v : CylDirectSumL2) k,
          ((mem_directSumOp_domain_iff _ v.1).mp v.2).1 k⟩ :=
      directSumOp_apply_coord (fun k : ℤ ↦ (cylFiberOp α k).closure) v k
    change _ = (cylDirectSumClosureOp α v : CylDirectSumL2) k
    rw [hR]
    exact (LinearPMap.le_closure (cylFiberOp α k)).2
      (show (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
          (cylFourierModeTest ψ k) : GrushinFiberL2) = (v : CylDirectSumL2) k by
        rw [← cylPartialFourierEquiv_cylFlatTestToLp_coord, hψ]
        exact congrArg (fun z : CylDirectSumL2 ↦ z k) huv)

/-- Formal symmetry of $\widetilde{A_\alpha}$ on `CylDirectSumL2`. -/
theorem isFormalAdjoint_cylSchrodingerOp (α : ℝ) :
    (cylSchrodingerOp α).IsFormalAdjoint (cylSchrodingerOp α) :=
  (isFormalAdjoint_cylDirectSumClosureOp α).mono
    (cylSchrodingerOp_le_cylDirectSumClosureOp α)
    (cylSchrodingerOp_le_cylDirectSumClosureOp α)

/-- Closability of $\widetilde{A_\alpha}$ on `CylDirectSumL2`. -/
theorem isClosable_cylSchrodingerOp (α : ℝ) : (cylSchrodingerOp α).IsClosable :=
  (isFormalAdjoint_cylSchrodingerOp α).isClosable (dense_cylSchrodingerOp_domain α)

/-- Formal symmetry of $\widetilde{\Delta_\alpha}$ on $L^2(\widetilde{M}_\alpha)$. -/
theorem isFormalAdjoint_cylLaplaceBeltramiOp (α : ℝ) :
    (cylLaplaceBeltramiOp α).IsFormalAdjoint (cylLaplaceBeltramiOp α) :=
  (LinearPMap.isFormalAdjoint_unitaryConj_iff (U := cylTotalEquiv α)).mp
    (isFormalAdjoint_cylSchrodingerOp α)

/-- Closability of $\widetilde{\Delta_\alpha}$ on $L^2(\widetilde{M}_\alpha)$. -/
theorem isClosable_cylLaplaceBeltramiOp (α : ℝ) : (cylLaplaceBeltramiOp α).IsClosable :=
  (isFormalAdjoint_cylLaplaceBeltramiOp α).isClosable (dense_cylLaplaceBeltramiOp_domain α)

end Papers.arxiv_2101_04412
