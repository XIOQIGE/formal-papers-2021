module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2108_10199.ManifoldMetricAffine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Moving-Frame Calculus, Cartan Structure Equations, and Differential Bianchi Identities

Local moving-frame calculus from Section 2 of `arXiv:2108.10199` (Eqs. `eb5`–`eb6`,
`eb12`–`eb17`, `eb20`, `eb22`): anholonomy and connection coefficients, local differential forms
with `C^∞` regularity, Cartan structure equations, differential Bianchi identities, and
local-frame Levi-Civita / connection coefficient decomposition.

## Source correspondence
* `main.tex` (`arXiv:2108.10199`, Section 2, `eb5`–`eb6`,
  `eb12`–`eb17`, `eb20`, `eb22`).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma wedge_congr_at {k l : ℕ} {φ φ' : RoughForm I M ℝ k} {ψ ψ' : RoughForm I M ℝ l}
    {x : M} (hφ : φ x = φ' x) (hψ : ψ x = ψ' x) : (φ.wedge ψ) x = (φ'.wedge ψ') x := by
  simp only [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hφ, hψ]

variable [IsManifold I ∞ M]

variable (I) in
private lemma frameDir_symmL_contMDiffOn (x : M) (v : E) :
    CMDiff[(trivializationAt E (TangentSpace I) x).baseSet] ∞
      (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ y v)) := fun _ hy ↦
  (((trivializationAt E (TangentSpace I) x).contMDiffAt_symmL hy).clm_bundle_apply
    (by rw [contMDiffAt_section_iff]; exact contMDiffAt_const)).contMDiffWithinAt

private lemma contMDiffOn_metric_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {s : Set M} {A B : Π y : M, TangentSpace I y} (hA : CMDiff[s] ∞ (T% A))
    (hB : CMDiff[s] ∞ (T% B)) : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ g y (A y) (B y)) s := fun y hy ↦
  (contMDiffWithinAt_totalSpace_iff (IB := I) (F := ℝ) (E := fun _ : M ↦ ℝ) |>.mp
    (ContMDiffWithinAt.clm_bundle_apply₂ (IB := I) (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) (b := id)
      (g.contMDiff y).contMDiffWithinAt (hA y hy) (hB y hy))).2

private lemma differential_bianchi_of_cartan {ι : Type*} [Fintype ι] {u : Set M} (hu : IsOpen u)
    {x : M} (hx : x ∈ u) (om : ι → ι → RoughForm I M ℝ 1) (β : ι → RoughForm I M ℝ 1)
    (S : ι → RoughForm I M ℝ 2) (R : ι → ι → RoughForm I M ℝ 2)
    (hom : ∀ c d, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (om c d y)) u)
    (hβ : ∀ c, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β c y)) u)
    (hS : ∀ c, ∀ y ∈ u, S c y = TauCeti.mextDeriv (β c) y + ∑ d, ((om c d).wedge (β d)) y)
    (hR : ∀ c d, ∀ y ∈ u,
      R c d y = TauCeti.mextDeriv (om c d) y + ∑ k, ((om c k).wedge (om k d)) y) (a : ι) :
    TauCeti.mextDeriv (S a) x + ∑ b, ((om a b).wedge (S b)) x = ∑ b, ((R a b).wedge (β b)) x := by
  have hom_at (c d : ι) := (hom c d x hx).contMDiffAt (hu.mem_nhds hx)
  have hβ_at (c : ι) := (hβ c x hx).contMDiffAt (hu.mem_nhds hx)
  have hwd (b : ι) : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (((om a b).wedge (β b)) y)) x := by
    simpa only [RoughForm.wedge_def] using ((hom_at a b).wedgeWith_form
      (ContinuousLinearMap.mul ℝ ℝ) (hβ_at b)).mdifferentiableAt (by simp)
  have hdS : mextDeriv (S a) x = ∑ b, mextDeriv ((om a b).wedge (β b)) x := by
    have hSeq : ∀ᶠ y in 𝓝 x, S a y = (mextDeriv (β a) + ∑ b, (om a b).wedge (β b)) y :=
      Filter.eventually_of_mem (hu.mem_nhds hx) fun y hy ↦ by simp [Finset.sum_apply, hS a y hy]
    have hdα := ((contMDiffOn_mextDeriv_open (β a) hu (n := ∞)
      (by simpa using hβ a)).contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt (by simp)
    have hsd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y ((∑ b, (om a b).wedge (β b)) y)) x := by
      simpa only [Finset.sum_apply] using MDifferentiableAt.sum_section
        (t := fun b y ↦ ((om a b).wedge (β b)) y) fun b _ ↦ hwd b
    rw [mextDeriv_congr_of_eventuallyEq hSeq, mextDeriv_add
      ((mextDeriv (β a)).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hdα)
      ((∑ b, (om a b).wedge (β b)).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hsd),
      mextDeriv_sq_open (β a) hu ((hβ a).of_le (by simp)) hx, zero_add]
    exact mextDeriv_sum_at Finset.univ _ fun b _ ↦ hwd b
  ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply, hdS]
  have hterm (b : ι) : mextDeriv ((om a b).wedge (β b)) x v =
      (mextDeriv (om a b)).wedge (β b) x v - ((om a b).wedge (mextDeriv (β b))) x v := by
    simpa only [pow_one, neg_one_smul, Function.comp_def, Fin.cast_refl, id_eq, sub_eq_add_neg]
      using mextDeriv_wedge ((hom_at a b).mdifferentiableAt (by simp))
        ((hβ_at b).mdifferentiableAt (by simp)) v
  have hleft (b : ι) : ((om a b).wedge (mextDeriv (β b))) x v =
      ((om a b).wedge (S b)) x v - ∑ c, (((om a b).wedge (om b c)).wedge (β c)) x v := by
    rw [congrArg (· v) (wedge_congr_at rfl (show mextDeriv (β b) x =
        (S b - ∑ c, (om b c).wedge (β c)) x by simp [Finset.sum_apply, hS b x hx])),
      sub_eq_add_neg, RoughForm.wedge_add_right, ← neg_one_smul ℝ (∑ c, _),
      RoughForm.wedge_smul_right, neg_one_smul, ← sub_eq_add_neg, roughFormWedge_sum_right]
    simp only [Pi.sub_apply, Finset.sum_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.sum_apply]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ by
      simpa [Function.comp_def] using (RoughForm.wedge_assoc (om a b) (om b c) (β c) x v).symm
  have hright (b : ι) : ((R a b).wedge (β b)) x v = ((mextDeriv (om a b)).wedge (β b)) x v +
      ∑ c, (((om a c).wedge (om c b)).wedge (β b)) x v := by
    rw [congrArg (· v) (wedge_congr_at (show R a b x = (mextDeriv (om a b) +
        ∑ c, (om a c).wedge (om c b)) x by simp [Finset.sum_apply, hR a b x hx]) rfl),
      RoughForm.wedge_add_left, roughFormWedge_sum_left]; simp [Finset.sum_apply]
  simp_rw [hterm, hleft, hright]
  have hswap : ∑ b, ∑ c, (((om a b).wedge (om b c)).wedge (β c)) x v =
      ∑ b, ∑ c, (((om a c).wedge (om c b)).wedge (β b)) x v := Finset.sum_comm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith

private def mkBilinAlt2 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (f : V → V → ℝ) (h₁ : ∀ a b c, f (a + b) c = f a c + f b c)
    (h₂ : ∀ r a b, f (r • a) b = r * f a b) (h₃ : ∀ a b c, f a (b + c) = f a b + f a c)
    (h₄ : ∀ r a b, f a (r • b) = r * f a b) (halt : ∀ v, f v v = 0) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap <| LinearMap.IsAlt.toAlternatingMap
    (show (LinearMap.mk₂ ℝ f h₁ h₂ h₃ h₄).IsAlt from fun v ↦ by simp [halt v])

private lemma mkBilinAlt2_apply {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (f : V → V → ℝ) (h₁ : ∀ a b c, f (a + b) c = f a c + f b c)
    (h₂ : ∀ r a b, f (r • a) b = r * f a b) (h₃ : ∀ a b c, f a (b + c) = f a b + f a c)
    (h₄ : ∀ r a b, f a (r • b) = r * f a b) (halt : ∀ v, f v v = 0) (v : Fin 2 → V) :
    mkBilinAlt2 f h₁ h₂ h₃ h₄ halt v = f (v 0) (v 1) := by
  simp [mkBilinAlt2]

private lemma toOrderTwo {ι : Type*} {X : ι → Π x : M, TangentSpace I x} {u : Set M}
    (hs : IsLocalFrameOn I E ∞ X u) : IsLocalFrameOn I E 2 X u :=
  ⟨hs.linearIndependent, hs.generating, fun i ↦ (hs.contMDiffOn i).of_le (by simp)⟩

private lemma contMDiffOn_mextDeriv_add_wedge_sum {κ : Type*} [Fintype κ]
    (T : RoughForm I M ℝ 2) (α : RoughForm I M ℝ 1) (β γ : κ → RoughForm I M ℝ 1)
    {u : Set M} (hu : IsOpen u) (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) u)
    (hβ : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β i y)) u)
    (hγ : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (γ i y)) u)
    (hT : ∀ y ∈ u, T y = TauCeti.mextDeriv α y + ∑ i, ((β i).wedge (γ i)) y) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (T y)) u :=
  ((contMDiffOn_mextDeriv_open α hu (n := ∞) (by simpa using hα)).add_section
    (ContMDiffOn.sum_section (s := Finset.univ) (t := fun i y ↦ ((β i).wedge (γ i)) y) fun i _ ↦
      by simpa only [RoughForm.wedge_def] using
        (hβ i).wedgeWith_form (ContinuousLinearMap.mul ℝ ℝ) (hγ i))).congr
    fun y hy ↦ congrArg (TotalSpace.mk' _ y) (by rw [hT y hy]; simp only [Pi.add_apply])

variable [FiniteDimensional ℝ E]

private lemma contMDiffAt_realOneForm (φ : RoughForm I M ℝ 1) {u : Set M} (hu : IsOpen u)
    {x : M} (hx : x ∈ u) (hφ : ∀ v : E, ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ φ y ![((trivializationAt E (TangentSpace I) x).symmL ℝ y) v])
      (u ∩ (trivializationAt E (TangentSpace I) x).baseSet)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (φ y)) x := by
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, contMDiffAt_continuousAlternatingMap_apply.2 fun v ↦ ?_⟩
  let e := trivializationAt E (TangentSpace I) x
  have hnb := (hu.inter e.open_baseSet).mem_nhds
    ⟨hx, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩
  refine ((hφ (v 0)).contMDiffAt hnb).congr_of_eventuallyEq ?_
  filter_upwards [hnb] with y _
  simp only [ContinuousAlternatingMap.inCoordinates, Function.comp_apply,
    Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Bundle.Trivial M ℝ) x),
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe]
  exact congrArg (φ y) (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)

private lemma contMDiffCovariantDerivativeOn_one_of_isOpen [T2Space M]
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {u : Set M} (hu : IsOpen u) :
    ContMDiffCovariantDerivativeOn E 1 cov.toFun u where
  contMDiff {σ} hσ := fun y hy ↦ ContMDiffAt.contMDiffWithinAt <| by
    let e := trivializationAt E (TangentSpace I : M → Type _) y; let b := Module.finBasis ℝ E
    have hy_e : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) y
    have he : e.baseSet ∈ 𝓝 y := e.open_baseSet.mem_nhds hy_e
    have hv : IsOpen (u ∩ e.baseSet) := hu.inter e.open_baseSet
    obtain ⟨ρ, -, hρ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.mp (hv.mem_nhds ⟨hy, hy_e⟩)
    have hρσ : CMDiff 2 (T% ((ρ : M → ℝ) • σ)) := (ρ.contMDiff.of_le (by simp)).contMDiffOn
      |>.smul_section_of_tsupport hv hρ ((hσ.mono Set.inter_subset_left).of_le le_rfl)
    have h2 : (1 : ℕ∞ω) + 1 ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hcov := CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov
      e.open_baseSet
    have hloc (i : Fin (finrank ℝ E)) : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun z ↦ TotalSpace.mk' (E →L[ℝ] E) z
          (e.localFrameCoeff I b i z (((ρ : M → ℝ) • σ) z) • cov (e.localFrame b i) z)) y :=
      (((contMDiffOn_baseSet_localFrameCoeff b hρσ.contMDiffOn i).of_le (by simp)).contMDiffAt
        he).smul_section
        (((hcov.contMDiff (by simpa using e.contMDiffOn_localFrame_baseSet ∞ b i)).of_le
          (by simp)).contMDiffAt he)
    have hρσ_eq : ∀ᶠ z in 𝓝 y, cov ((ρ : M → ℝ) • σ) z = cov σ z := by
      filter_upwards [hv.mem_nhds ⟨hy, hy_e⟩, ρ.eventuallyEq_one.eventually_nhds] with z hz hρz
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hρσ.mdifferentiableAt (by simp))
        (((hσ z hz.1).contMDiffAt (hu.mem_nhds hz.1)).mdifferentiableAt (by simp))
        Filter.univ_mem (by filter_upwards [hρz] with w hw; simp [hw])
    refine ((((contMDiffCovariantDerivativeOn_frameCovariantDerivative (I := I)
      (V := TangentSpace I) (n := 1) b h2 h2 (e := e)).contMDiff
      hρσ.contMDiffOn).contMDiffAt he).add_section (ContMDiffAt.sum_section (s := Finset.univ)
      (t := fun i z ↦ e.localFrameCoeff I b i z (((ρ : M → ℝ) • σ) z) • cov (e.localFrame b i) z)
      fun i _ ↦ hloc i)).congr_of_eventuallyEq ?_
    filter_upwards [he, hρσ_eq] with z hz hzc; simp only [Pi.add_apply]
    rw [← covariantDerivative_eq_frameCovariantDerivative_add_sum b
      cov.isCovariantDerivativeOn hz (hρσ.mdifferentiableAt (by simp)), hzc]

end Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} {X : ι → Π x : M, TangentSpace I x} {u : Set M}

section LocalFrameComponents

/-- Anholonomy coefficients `γ^a_{bc} = ⟨e^a, [X_b, X_c]⟩` of a local frame (`eb6`). -/
def anholonomyCoeff (hs : IsLocalFrameOn I E ∞ X u) (b c a : ι) (x : M) : ℝ :=
  hs.coeff a x (mlieBracket I (X b) (X c) x)

theorem anholonomyCoeff_def (hs : IsLocalFrameOn I E ∞ X u) (b c a : ι) (x : M) :
    anholonomyCoeff hs b c a x = hs.coeff a x (mlieBracket I (X b) (X c) x) := by
  rw [anholonomyCoeff]

/-- Antisymmetry of anholonomy coefficients: `γ^a_{bc} = -γ^a_{cb}`. -/
theorem anholonomyCoeff_antisymm (hs : IsLocalFrameOn I E ∞ X u) (b c a : ι) (x : M) :
    anholonomyCoeff hs b c a x = -anholonomyCoeff hs c b a x := by
  rw [anholonomyCoeff_def, anholonomyCoeff_def, mlieBracket_swap_apply (V := X b) (W := X c),
    map_neg]

/-- Connection coefficients `Γ(∇)^a_{bc} = ⟨e^a, ∇_{X_b} X_c⟩` in a local frame (`eb6`). -/
def connCoeff (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (b c a : ι) (x : M) :
    ℝ := hs.coeff a x (cov (X c) x (X b x))

theorem connCoeff_def (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (b c a : ι) (x : M) :
    connCoeff hs cov b c a x = hs.coeff a x (cov (X c) x (X b x)) := by rw [connCoeff]

variable [FiniteDimensional ℝ E]

/-- Local-frame torsion components (`eb5`): `T(∇)^a_{bc} = Γ^a_{bc} - Γ^a_{cb} - γ^a_{bc}`. -/
theorem torsionCoeff_localFrame (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M} (hx : x ∈ u)
    (b c a : ι) : hs.coeff a x (manifoldTorsionOp cov (X b) (X c) x) =
      connCoeff hs cov b c a x - connCoeff hs cov c b a x - anholonomyCoeff hs b c a x := by
  rw [manifoldTorsionOp_apply cov ((hs.contMDiffAt hu hx b).mdifferentiableAt (by simp))
    ((hs.contMDiffAt hu hx c).mdifferentiableAt (by simp)), map_sub, map_sub, connCoeff_def,
    connCoeff_def, anholonomyCoeff_def]

/-- Local-frame curvature components (`eb5`):
`R(∇)^a_{bcd} = X_b(Γ^a_{cd}) - X_c(Γ^a_{bd}) + Γ^e_{cd} Γ^a_{be} - Γ^e_{bd} Γ^a_{ce} -`
`γ^e_{bc} Γ^a_{ed}`. -/
theorem curvatureCoeff_localFrame [T2Space M] [Fintype ι] (hs : IsLocalFrameOn I E ∞ X u)
    (hu : IsOpen u) (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {x : M} (hx : x ∈ u) (b c d a : ι) :
    hs.coeff a x (manifoldCurvatureOp cov (X b) (X c) (X d) x) =
      mvfderiv I (connCoeff hs cov c d a) x (X b x) -
        mvfderiv I (connCoeff hs cov b d a) x (X c x) +
        ∑ e, (connCoeff hs cov c d e x * connCoeff hs cov b e a x -
          connCoeff hs cov b d e x * connCoeff hs cov c e a x) -
        ∑ e, anholonomyCoeff hs b c e x * connCoeff hs cov e d a x := by
  let _ : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffCovariantDerivativeOn E 1 cov.toFun u :=
    contMDiffCovariantDerivativeOn_one_of_isOpen cov hu
  have hc (e : ι) {y : M} (hy : y ∈ u) (v : TangentSpace I y) :
      hs.coeff e y v = (toOrderTwo hs).coeff e y v := by simp [IsLocalFrameOn.coeff, hy]; rfl
  have hder (p q : ι) : mvfderiv I (connCoeff hs cov p q a) x =
      mvfderiv I (fun y ↦ (toOrderTwo hs).coeff a y (cov (X q) y (X p y))) x :=
    Filter.EventuallyEq.mvfderiv_eq <| Filter.eventually_of_mem (hu.mem_nhds hx)
      fun y hy ↦ by rw [connCoeff_def, hc a hy]
  rw [manifoldCurvatureOp_def, hc a hx,
    (toOrderTwo hs).coeff_curvatureOperator_frame hu cov hx b c d a, hder c d, hder b d]
  simp only [connCoeff_def, anholonomyCoeff_def, hc _ hx]

/-- Local-frame non-metricity components (`eb5`):
`Q(∇, g)_{abc} = X_a(g_{bc}) - Γ^d_{ab} g_{dc} - Γ^d_{ac} g_{bd}`. -/
theorem nonMetricityCoeff_localFrame [Fintype ι] (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u) (a b c : ι) :
    manifoldNonMetricity cov g (X a) (X b) (X c) x =
      mvfderiv I (fun y ↦ g y (X b y) (X c y)) x (X a x) -
        ∑ d, connCoeff hs cov a b d x * g x (X d x) (X c x) -
        ∑ d, connCoeff hs cov a c d x * g x (X b x) (X d x) := by
  rw [manifoldNonMetricity_apply cov g (X a) ((hs.contMDiffAt hu hx b).mdifferentiableAt
    (by simp)) ((hs.contMDiffAt hu hx c).mdifferentiableAt (by simp))]
  have hcov (p : ι) : cov (X p) x (X a x) = ∑ d, connCoeff hs cov a p d x • X d x := by
    conv_lhs => rw [hs.coeff_sum_eq (fun y ↦ cov (X p) y (X a y)) hx]
    simp only [connCoeff_def]
  rw [hcov b, hcov c]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]

end LocalFrameComponents

section LocalForms

variable [FiniteDimensional ℝ E]

/-- Dual coframe `1`-form `e^a` associated to a local frame `(X_a)`. -/
def dualCoform (hs : IsLocalFrameOn I E ∞ X u) (a : ι) : TauCeti.RoughForm I M ℝ 1 := fun x ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (hs.coeff a x).toContinuousLinearMap

@[simp]
theorem dualCoform_apply (hs : IsLocalFrameOn I E ∞ X u) (a : ι) (x : M)
    (v : Fin 1 → TangentSpace I x) : dualCoform hs a x v = hs.coeff a x (v 0) := by
  rw [dualCoform, ContinuousAlternatingMap.ofSubsingleton_apply_apply]; rfl

/-- Duality between the local frame and dual coframe: `e^a(X_b) = δ^a_b` on `u`. -/
theorem dualCoform_apply_basis [DecidableEq ι] (hs : IsLocalFrameOn I E ∞ X u) {x : M}
    (hx : x ∈ u) (a b : ι) : dualCoform hs a x ![X b x] = if b = a then 1 else 0 := by
  rw [dualCoform_apply, Matrix.cons_val_zero, hs.coeff_apply_of_mem hx, ← hs.toBasisAt_coe hx b,
    Basis.repr_self_apply]

/-- Smoothness (`C^∞`) of the dual coframe `1`-forms `e^a` on `u`. -/
theorem contMDiffAt_dualCoform (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    {x : M} (hx : x ∈ u) (a : ι) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (dualCoform hs a y)) x := by
  refine contMDiffAt_realOneForm (dualCoform hs a) hu hx fun v ↦ ?_
  let e := trivializationAt E (TangentSpace I) x
  exact ((hs.mono Set.inter_subset_left).contMDiffOn_coeff (hu.inter e.open_baseSet) le_rfl
    ((frameDir_symmL_contMDiffOn I x v).mono Set.inter_subset_right) a).congr fun y hy ↦ by
    simp [IsLocalFrameOn.coeff, hy, hy.1]; rfl

theorem contMDiffOn_dualCoform (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u) (a : ι) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (dualCoform hs a y)) u :=
  fun _ hx ↦ (contMDiffAt_dualCoform hs hu hx a).contMDiffWithinAt

/-- Connection `1`-form `ω^a_b(∇)(V) = ⟨e^a, ∇_V X_b⟩` (`eb13`), wrapping
`IsLocalFrameOn.connectionForm cov b a` (upper index `a` first). -/
def connForm (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (a b : ι) :
    TauCeti.RoughForm I M ℝ 1 :=
  (⟨hs.linearIndependent, hs.generating, fun i ↦ (hs.contMDiffOn i).of_le (by simp)⟩ :
    IsLocalFrameOn I E 2 X u).connectionForm cov b a

@[simp]
theorem connForm_apply (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (a b : ι) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    connForm hs cov a b x v = hs.coeff a x (cov (X b) x (v 0)) := by
  rw [connForm, IsLocalFrameOn.connectionForm_apply]
  by_cases hx : x ∈ u <;> simp [IsLocalFrameOn.coeff, hx, IsLocalFrameOn.toBasisAt]

/-- Component relation between connection `1`-forms and connection coefficients (`eb15`):
`ω^a_b(∇)_c = Γ(∇)^a_{cb}`. -/
theorem connForm_apply_basis (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (a b c : ι) (x : M) :
    connForm hs cov a b x ![X c x] = connCoeff hs cov c b a x := by
  rw [connForm_apply, Matrix.cons_val_zero, connCoeff_def]

/-- Smoothness (`C^∞`) of the connection `1`-forms `ω^a_b(∇)` on `u`. -/
theorem contMDiffAt_connForm [T2Space M] (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {x : M} (hx : x ∈ u) (a b : ι) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (connForm hs cov a b y)) x := by
  refine contMDiffAt_realOneForm (connForm hs cov a b) hu hx fun v ↦ ?_
  let e := trivializationAt E (TangentSpace I) x
  have hd := ContMDiffOn.clm_bundle_apply
    (((CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov hu).contMDiff
      (by simpa using hs.contMDiffOn b)).mono Set.inter_subset_left)
    ((frameDir_symmL_contMDiffOn I x v).mono Set.inter_subset_right)
  exact ((hs.mono Set.inter_subset_left).contMDiffOn_coeff (hu.inter e.open_baseSet)
    le_rfl hd a).congr fun y hy ↦ by simp [IsLocalFrameOn.coeff, hy, hy.1]; rfl

theorem contMDiffOn_connForm [T2Space M] (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (a b : ι) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (connForm hs cov a b y)) u :=
  fun _ hx ↦ (contMDiffAt_connForm hs hu cov hx a b).contMDiffWithinAt

/-- Torsion `2`-form `T^a(∇)(U, V) = ⟨e^a, T(∇)(U, V)⟩` (`eb12`). -/
def torsionForm (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (a : ι) :
    TauCeti.RoughForm I M ℝ 2 := fun x ↦
  mkBilinAlt2 (fun v w ↦ hs.coeff a x (cov.torsion x v w))
    (fun _ _ _ ↦ by simp [_root_.add_apply]) (fun _ _ _ ↦ by simp [_root_.smul_apply])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun v ↦ by simp [cov.torsion_self])

theorem torsionForm_def (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (a : ι) (x : M)
    (v : Fin 2 → TangentSpace I x) : torsionForm hs cov a x v =
      hs.coeff a x (cov.torsion x (v 0) (v 1)) := by rw [torsionForm, mkBilinAlt2_apply]

@[simp]
theorem torsionForm_apply (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (a : ι) (x : M)
    (U V : TangentSpace I x) : torsionForm hs cov a x ![U, V] =
      hs.coeff a x (cov.torsion x U V) := by rw [torsionForm_def]; rfl

/-- Component relation (`eb14`) for torsion `2`-forms: `T^a(∇)_{bc} = T(∇)^a_{bc}`. -/
theorem torsionForm_apply_basis (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) (a b c : ι) (x : M) :
    torsionForm hs cov a x ![X b x, X c x] =
      hs.coeff a x (manifoldTorsionOp cov (X b) (X c) x) := by
  rw [torsionForm_apply, manifoldTorsionOp_def]

/-- Curvature `2`-form `R^a_b(∇)(U, V) = ⟨e^a, R(∇)(U, V) X_b⟩` (`eb12`). -/
def curvatureForm [T2Space M] (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (a b : ι) :
    TauCeti.RoughForm I M ℝ 2 := fun x ↦
  mkBilinAlt2 (fun v w ↦ hs.coeff a x (cov.curvatureTensor x v w (X b x)))
    (fun _ _ _ ↦ by simp [LinearMap.add_apply]) (fun _ _ _ ↦ by simp [LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp [LinearMap.add_apply]) (fun _ _ _ ↦ by simp [LinearMap.smul_apply])
    (fun v ↦ by simp [cov.curvatureTensor_self])

theorem curvatureForm_def [T2Space M] (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (a b : ι) (x : M)
    (v : Fin 2 → TangentSpace I x) : curvatureForm hs cov a b x v =
      hs.coeff a x (cov.curvatureTensor x (v 0) (v 1) (X b x)) := by
  rw [curvatureForm, mkBilinAlt2_apply]

@[simp]
theorem curvatureForm_apply [T2Space M] (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (a b : ι) (x : M)
    (U V : TangentSpace I x) : curvatureForm hs cov a b x ![U, V] =
      hs.coeff a x (cov.curvatureTensor x U V (X b x)) := by rw [curvatureForm_def]; rfl

/-- Component relation (`eb14`) for curvature `2`-forms: `R^a_b(∇)_{cd} = R(∇)^a_{cdb}`. -/
theorem curvatureForm_apply_basis [T2Space M] (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {x : M} (hx : x ∈ u)
    (a b c d : ι) : curvatureForm hs cov a b x ![X c x, X d x] =
      hs.coeff a x (manifoldCurvatureOp cov (X c) (X d) (X b) x) := by
  rw [curvatureForm_apply, manifoldCurvatureOp_def,
    cov.curvatureTensor_apply_of_contMDiffOn x hu hx (hs.contMDiffOn c) (hs.contMDiffOn d)
      (hs.contMDiffOn b)]

/-- Non-metricity `1`-form `Q_{ab}(∇, g)(V) = Q(∇, g)(V, X_a, X_b)` (`eb13`). -/
def nonMetricityForm (_hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a b : ι) :
    TauCeti.RoughForm I M ℝ 1 := fun x ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (cov.derivBilinearTensor g.toContMDiffSection x (X a x) (X b x))

@[simp]
theorem nonMetricityForm_apply (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a b : ι) (x : M)
    (v : Fin 1 → TangentSpace I x) : nonMetricityForm hs cov g a b x v =
      (cov.derivBilinearTensor g.toContMDiffSection x (X a x) (X b x)) (v 0) := by
  rw [nonMetricityForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply]

/-- Component relation (`eb14`) for non-metricity `1`-forms: `Q_{ab}(∇, g)_c = Q(∇, g)_{cab}`. -/
theorem nonMetricityForm_apply_basis (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a b c : ι) (x : M) :
    nonMetricityForm hs cov g a b x ![X c x] = manifoldNonMetricity cov g (X c) (X a) (X b) x := by
  rw [nonMetricityForm_apply, Matrix.cons_val_zero, manifoldNonMetricity_def]

theorem nonMetricityForm_symm (hs : IsLocalFrameOn I E ∞ X u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a b : ι) :
    nonMetricityForm hs cov g a b = nonMetricityForm hs cov g b a := by
  funext x; ext v; simp [cov.derivBilinearTensor_apply_comm g.apply_comm]

/-- Smoothness (`C^∞`) of the non-metricity `1`-forms `Q_{ab}(∇, g)` on `u`. -/
theorem contMDiffAt_nonMetricityForm [T2Space M] (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u) (a b : ι) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (nonMetricityForm hs cov g a b y)) x := by
  refine contMDiffAt_realOneForm (nonMetricityForm hs cov g a b) hu hx fun v ↦ ?_
  let e := trivializationAt E (TangentSpace I) x
  have hcov := CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov hu
  have hdir := (frameDir_symmL_contMDiffOn I x v).mono (Set.inter_subset_right (s := u))
  have hsub : u ∩ e.baseSet ⊆ u := Set.inter_subset_left
  have hF (c : ι) := ContMDiffOn.clm_bundle_apply
    ((hcov.contMDiff (by simpa using hs.contMDiffOn c)).mono hsub) hdir
  refine ((((contMDiffOn_metric_apply g (hs.contMDiffOn a) (hs.contMDiffOn b)).mono
    hsub).contMDiffOn_mvfderiv_apply (hu.inter e.open_baseSet) hdir le_rfl |>.sub
    (contMDiffOn_metric_apply g (hF a) ((hs.contMDiffOn b).mono hsub))).sub
    (contMDiffOn_metric_apply g ((hs.contMDiffOn a).mono hsub) (hF b))).congr fun y hy ↦ ?_
  rw [nonMetricityForm_apply, Matrix.cons_val_zero]
  exact cov.derivBilinearTensor_apply (fun _ _ hσ hτ ↦ g.mdifferentiableAt_apply hσ hτ)
    ((hs.contMDiffAt hu hy.1 a).mdifferentiableAt (by simp))
    ((hs.contMDiffAt hu hy.1 b).mdifferentiableAt (by simp)) (e.symmL ℝ y v)

theorem contMDiffOn_nonMetricityForm [T2Space M] (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a b : ι) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (nonMetricityForm hs cov g a b y)) u :=
  fun _ hx ↦ (contMDiffAt_nonMetricityForm hs hu cov g hx a b).contMDiffWithinAt

end LocalForms

section CartanAndBianchi

variable [FiniteDimensional ℝ E] [T2Space M] [Fintype ι]

/-- **First Cartan structure equation** (`eb16`) on `u`:
`T^a(∇) = d e^a + ∑ b, ω^a_b(∇) ∧ e^b`. -/
theorem first_cartan_structure_eq (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M} (hx : x ∈ u)
    (a : ι) : torsionForm hs cov a x = TauCeti.mextDeriv (dualCoform hs a) x +
      ∑ b, ((connForm hs cov a b).wedge (dualCoform hs b)) x := by
  classical
  ext v
  obtain ⟨U, hU, hUx⟩ := exists_contMDiff_section_eq I E ∞ (v 0)
  obtain ⟨V, hV, hVx⟩ := exists_contMDiff_section_eq I E ∞ (v 1)
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hdir {A B : Π y : M, TangentSpace I y} (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun y ↦ dualCoform hs a y ![B y]) x (A x) = hs.coeff a x (cov B x (A x)) -
        ∑ b, connForm hs cov a b x ![A x] * dualCoform hs b x ![B x] := by
    simp only [dualCoform_apply, connForm_apply, Matrix.cons_val_zero]
    have hdual (b : ι) : hs.coeff a x (X b x) = if b = a then 1 else 0 := by
      rw [hs.coeff_apply_of_mem hx, ← hs.toBasisAt_coe hx b, Basis.repr_self_apply]
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦
      hs.coeff a x (L (A x))) (hs.covariantDerivative_eq_sum (by simp) (hu.mem_nhds hx)
      cov.isCovariantDerivativeOn fun b ↦ ((hs.contMDiffOn_coeff hu le_rfl hB.contMDiffOn
        b).contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt (by simp))
    simp only [sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      map_sum, map_add, map_smul, smul_eq_mul, hdual, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at happ
    rw [happ, Finset.sum_congr rfl fun b _ ↦ mul_comm _ (hs.coeff b x (B x))]; linarith
  rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm, ← hUx, ← hVx,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    mextDeriv_apply_one ((contMDiffAt_dualCoform hs hu hx a).mdifferentiableAt (by simp))
      hUd hVd, hdir hV, hdir hU]
  simp only [RoughForm.wedge_apply_one_one, Finset.sum_sub_distrib, dualCoform_apply,
    Matrix.cons_val_zero, torsionForm_apply, cov.torsion_apply hUd hVd, map_sub]; linarith

/-- **First Cartan structure equation** evaluated on tangent vectors `(U, V)` at `x ∈ u`. -/
theorem first_cartan_structure_eq_apply (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M} (hx : x ∈ u)
    (a : ι) (U V : TangentSpace I x) :
    torsionForm hs cov a x ![U, V] = TauCeti.mextDeriv (dualCoform hs a) x ![U, V] +
      ∑ b, ((connForm hs cov a b).wedge (dualCoform hs b)) x ![U, V] := by
  simp [first_cartan_structure_eq hs hu cov hx a]

/-- **Second Cartan structure equation** (`eb16`) on `u`:
`R^a_b(∇) = d ω^a_b(∇) + ∑ c, ω^a_c(∇) ∧ ω^c_b(∇)`. -/
theorem second_cartan_structure_eq (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {x : M} (hx : x ∈ u) (a b : ι) :
    curvatureForm hs cov a b x = TauCeti.mextDeriv (connForm hs cov a b) x +
      ∑ c, ((connForm hs cov a c).wedge (connForm hs cov c b)) x := by
  let _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffCovariantDerivativeOn E 1 cov.toFun u :=
    contMDiffCovariantDerivativeOn_one_of_isOpen cov hu
  ext v
  obtain ⟨U, hU, hUx⟩ := exists_contMDiff_section_eq I E ∞ (v 0)
  obtain ⟨V, hV, hVx⟩ := exists_contMDiff_section_eq I E ∞ (v 1)
  have hcurv := (toOrderTwo hs).coeff_curvatureOperator_eq_mextDeriv_add_wedge cov le_rfl hu hx
    (hU.contMDiffOn.of_le (by simp)) (hV.contMDiffOn.of_le (by simp)) b a
  have hcoeff : hs.coeff a x (cov.curvatureOperator U V (X b) x) =
      (toOrderTwo hs).coeff a x (cov.curvatureOperator U V (X b) x) := by
    simp only [IsLocalFrameOn.coeff, dite_eq_left hx]; rfl
  rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm, curvatureForm_apply, ← hUx, ← hVx,
    cov.curvatureTensor_apply_of_contMDiffOn x hu hx hU.contMDiffOn hV.contMDiffOn
      (hs.contMDiffOn b), hcoeff, hcurv, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sum_apply]; rfl

/-- **Second Cartan structure equation** evaluated on tangent vectors `(U, V)` at `x ∈ u`. -/
theorem second_cartan_structure_eq_apply (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {x : M} (hx : x ∈ u) (a b : ι)
    (U V : TangentSpace I x) : curvatureForm hs cov a b x ![U, V] =
      TauCeti.mextDeriv (connForm hs cov a b) x ![U, V] +
        ∑ c, ((connForm hs cov a c).wedge (connForm hs cov c b)) x ![U, V] := by
  simp [second_cartan_structure_eq hs hu cov hx a b]

omit [Fintype ι] in
/-- Smoothness (`C^∞`) of the torsion `2`-forms `T^a(∇)` on `u`. -/
theorem contMDiffOn_torsionForm [Finite ι] (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (a : ι) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (torsionForm hs cov a y)) u :=
  let _ : Fintype ι := Fintype.ofFinite ι
  contMDiffOn_mextDeriv_add_wedge_sum (torsionForm hs cov a) (dualCoform hs a)
    (connForm hs cov a) (dualCoform hs) hu (contMDiffOn_dualCoform hs hu a)
    (fun b ↦ contMDiffOn_connForm hs hu cov a b) (contMDiffOn_dualCoform hs hu)
    fun _ hy ↦ first_cartan_structure_eq hs hu cov hy a

omit [Fintype ι] in
/-- Smoothness (`C^∞`) of the curvature `2`-forms `R^a_b(∇)` on `u`. -/
theorem contMDiffOn_curvatureForm [Finite ι] (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (a b : ι) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (curvatureForm hs cov a b y)) u :=
  let _ : Fintype ι := Fintype.ofFinite ι
  contMDiffOn_mextDeriv_add_wedge_sum (curvatureForm hs cov a b) (connForm hs cov a b)
    (connForm hs cov a) (fun c ↦ connForm hs cov c b) hu (contMDiffOn_connForm hs hu cov a b)
    (fun c ↦ contMDiffOn_connForm hs hu cov a c) (fun c ↦ contMDiffOn_connForm hs hu cov c b)
    fun _ hy ↦ second_cartan_structure_eq hs hu cov hy a b

/-- **First differential Bianchi identity** (`eb17`) at `x ∈ u`:
`d T^a(∇) + ∑ b, ω^a_b(∇) ∧ T^b(∇) = ∑ b, R^a_b(∇) ∧ e^b`. -/
theorem first_differential_bianchi (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {x : M} (hx : x ∈ u) (a : ι) :
    TauCeti.mextDeriv (torsionForm hs cov a) x +
        ∑ b, ((connForm hs cov a b).wedge (torsionForm hs cov b)) x =
      ∑ b, ((curvatureForm hs cov a b).wedge (dualCoform hs b)) x :=
  differential_bianchi_of_cartan hu hx (connForm hs cov) (dualCoform hs) (torsionForm hs cov)
    (curvatureForm hs cov) (contMDiffOn_connForm hs hu cov) (contMDiffOn_dualCoform hs hu)
    (fun c _ hy ↦ first_cartan_structure_eq hs hu cov hy c)
    (fun c d _ hy ↦ second_cartan_structure_eq hs hu cov hy c d) a

/-- **Second differential Bianchi identity** (`eb17`) at `x ∈ u`:
`d R^a_b(∇) + ∑ c, ω^a_c(∇) ∧ R^c_b(∇) = ∑ c, R^a_c(∇) ∧ ω^c_b(∇)`. -/
theorem second_differential_bianchi (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {x : M} (hx : x ∈ u) (a b : ι) :
    TauCeti.mextDeriv (curvatureForm hs cov a b) x +
        ∑ c, ((connForm hs cov a c).wedge (curvatureForm hs cov c b)) x =
      ∑ c, ((curvatureForm hs cov a c).wedge (connForm hs cov c b)) x :=
  differential_bianchi_of_cartan hu hx (connForm hs cov) (fun c ↦ connForm hs cov c b)
    (fun c ↦ curvatureForm hs cov c b) (curvatureForm hs cov) (contMDiffOn_connForm hs hu cov)
    (fun c ↦ contMDiffOn_connForm hs hu cov c b)
    (fun c _ hy ↦ second_cartan_structure_eq hs hu cov hy c b)
    (fun c d _ hy ↦ second_cartan_structure_eq hs hu cov hy c d) a

end CartanAndBianchi

section LeviCivitaAndDecomposition

/-- Metric component matrix `g_{ab}(x) = g_x(X_a(x), X_b(x))` in a local frame. -/
def frameMetricMatrix (_hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ g x (X a x) (X b x)

theorem frameMetricMatrix_def (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (a b : ι) :
    frameMetricMatrix hs g x a b = g x (X a x) (X b x) := by rw [frameMetricMatrix]; rfl

theorem frameMetricMatrix_symm (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (frameMetricMatrix hs g x).IsSymm := by ext a b; exact g.apply_comm x (X b x) (X a x)

variable [Fintype ι]

private lemma metric_apply_frame_eq_sum (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u)
    (w : TangentSpace I x) (r : ι) :
    g x w (X r x) = ∑ e, hs.coeff e x w * g x (X e x) (X r x) := by
  conv_lhs => rw [hs.coeff_sum_eq (fun _ ↦ w) hx]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]

variable [DecidableEq ι]

/-- Inverse metric matrix `g^{ab}` in a local frame. -/
def frameInvMetricMatrix (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : Matrix ι ι ℝ :=
  (frameMetricMatrix hs g x)⁻¹

theorem frameInvMetricMatrix_def (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    frameInvMetricMatrix hs g x = (frameMetricMatrix hs g x)⁻¹ := by rw [frameInvMetricMatrix]

theorem frameMetricMatrix_det_ne_zero (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u) :
    (frameMetricMatrix hs g x).det ≠ 0 := by
  have hmat : frameMetricMatrix hs g x =
      LinearMap.BilinForm.toMatrix (hs.toBasisAt hx) (g x).toBilinForm := by
    ext a b; rw [frameMetricMatrix_def, LinearMap.BilinForm.toMatrix_apply,
      hs.toBasisAt_coe hx, hs.toBasisAt_coe hx, ContinuousLinearMap.toBilinForm_apply]
  rw [hmat]; exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (hs.toBasisAt hx)).mp (g.nondegenerate x)

theorem frameMetricMatrix_mul_inv (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u) :
    frameMetricMatrix hs g x * frameInvMetricMatrix hs g x = 1 := by
  rw [frameInvMetricMatrix_def]; exact Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (frameMetricMatrix_det_ne_zero hs g hx))

theorem frameInvMetricMatrix_mul (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u) :
    frameInvMetricMatrix hs g x * frameMetricMatrix hs g x = 1 := by
  rw [frameInvMetricMatrix_def]; exact Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (frameMetricMatrix_det_ne_zero hs g hx))

private lemma half_sum_invMetric_mul_two_eq (hs : IsLocalFrameOn I E ∞ X u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u) (a : ι)
    (w : TangentSpace I x) :
    2⁻¹ * ∑ d, frameInvMetricMatrix hs g x a d * (2 * g x w (X d x)) = hs.coeff a x w := by
  have hsum : ∑ d, frameInvMetricMatrix hs g x a d * g x w (X d x) = hs.coeff a x w := by
    simp_rw [metric_apply_frame_eq_sum hs g hx w, Finset.mul_sum]; rw [Finset.sum_comm]
    have hmul (e : ι) :
        ∑ d, frameInvMetricMatrix hs g x a d * (hs.coeff e x w * g x (X e x) (X d x)) =
          hs.coeff e x w * (frameInvMetricMatrix hs g x * frameMetricMatrix hs g x) a e := by
      rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by
        rw [frameMetricMatrix_def, g.apply_comm x (X d x) (X e x)]; ring
    simp_rw [hmul, frameInvMetricMatrix_mul hs g hx, Matrix.one_apply]; simp
  simp_rw [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, hsum]; ring

variable [FiniteDimensional ℝ E]

/-- Local-frame Levi-Civita connection coefficients (`eb20`):
`Γ(^g∇)^a_{bc} = (1/2) g^{ad} (X_b(g_{cd}) + X_c(g_{bd}) - X_d(g_{bc}) -`
`γ^e_{cd} g_{eb} - γ^e_{bd} g_{ec} + γ^e_{bc} g_{ed})`. -/
theorem leviCivitaCoeff_localFrame (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u) (b c a : ι) :
    connCoeff hs g.leviCivitaConnection b c a x =
      2⁻¹ * ∑ d, frameInvMetricMatrix hs g x a d *
        (mvfderiv I (fun y ↦ g y (X c y) (X d y)) x (X b x) +
          mvfderiv I (fun y ↦ g y (X b y) (X d y)) x (X c x) -
          mvfderiv I (fun y ↦ g y (X b y) (X c y)) x (X d x) -
          ∑ e, anholonomyCoeff hs c d e x * g x (X e x) (X b x) -
          ∑ e, anholonomyCoeff hs b d e x * g x (X e x) (X c x) +
          ∑ e, anholonomyCoeff hs b c e x * g x (X e x) (X d x)) := by
  have hmd (i : ι) := (hs.contMDiffAt hu hx i).mdifferentiableAt (by simp)
  rw [connCoeff_def, ← half_sum_invMetric_mul_two_eq hs g hx a]; congr 2; ext d; congr 1
  rw [manifoldKoszulFormula g (hmd b) (hmd c) (hmd d)]
  simp_rw [metric_apply_frame_eq_sum hs g hx (mlieBracket I _ _ x), anholonomyCoeff_def]

/-- **Local-frame connection coefficient decomposition** (`eb22`):
`Γ(∇)^a_{bc} = Γ(^g∇)^a_{bc} + (1/2) g^{ad} (-Q_{bdc} + Q_{dcb} - Q_{cbd} -`
`g_{ec} T^e_{bd} + g_{ed} T^e_{bc} - g_{eb} T^e_{cd})`. -/
theorem connectionCoeff_decomposition (hs : IsLocalFrameOn I E ∞ X u) (hu : IsOpen u)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M} (hx : x ∈ u) (b c a : ι) :
    connCoeff hs cov b c a x =
      connCoeff hs g.leviCivitaConnection b c a x +
        2⁻¹ * ∑ d, frameInvMetricMatrix hs g x a d *
          (-manifoldNonMetricity cov g (X b) (X d) (X c) x +
            manifoldNonMetricity cov g (X d) (X c) (X b) x -
            manifoldNonMetricity cov g (X c) (X b) (X d) x -
            ∑ e, g x (X e x) (X c x) * hs.coeff e x (manifoldTorsionOp cov (X b) (X d) x) +
            ∑ e, g x (X e x) (X d x) * hs.coeff e x (manifoldTorsionOp cov (X b) (X c) x) -
            ∑ e, g x (X e x) (X b x) * hs.coeff e x (manifoldTorsionOp cov (X c) (X d) x)) := by
  have hmd (i : ι) := (hs.contMDiffAt hu hx i).mdifferentiableAt (by simp)
  simp_rw [connCoeff_def, ← half_sum_invMetric_mul_two_eq hs g hx a]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 2; ext d; rw [← mul_add]; congr 1
  rw [connection_decomposition cov g (hmd b) (hmd c) (hmd d),
    manifoldNonMetricity_symm cov g (X b) (X c) (X d) x,
    manifoldNonMetricity_symm cov g (X d) (X b) (X c) x]
  simp_rw [metric_apply_frame_eq_sum hs g hx (manifoldTorsionOp cov _ _ x), mul_comm _ (g x _ _)]
  ring

end LeviCivitaAndDecomposition

end Papers.arxiv_2108_10199
