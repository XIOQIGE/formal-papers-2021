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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Papers.arxiv_2108_10199.HigherCourant
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Conformal Courant Algebroids

Formalizes conformal Courant algebroids and admissible-connection characterization from Section 3
of `arXiv:2108.10199` (`dc13`, `ec32`–`ec33`, `pc6`, `main.tex:631–664`):

- `RValuedEOneForm`, `LineBundleEMetric`, `LineBundleEMetric.pointwiseRForm`,
  `LineBundleEMetric.sharp` (`g⁻¹` constructed via `ContMDiff.clm_bundle_inverse` and equal
  fiber dimensions);
- `ConformalCourantAlgebroid`, `conformalCourantLocality` (`^R L(Ω, u, v) = g⁻¹(g(u, v) ⊗ Ω)`),
  `conformalCourant_toLocalPreLeibniz`, `traceContractL_conformalCourantLocality`, and
  `conformalCourant_isAdmissibleConn_iff` (`pc6`, `ec33`).

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 3, lines 631–664).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module TauCeti
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section ConformalCourant

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {F_R : Type*} [NormedAddCommGroup F_R] [NormedSpace ℝ F_R]
  {V_R : M → Type*} [TopologicalSpace (TotalSpace F_R V_R)] [∀ x, AddCommGroup (V_R x)]
  [∀ x, Module ℝ (V_R x)] [∀ x, TopologicalSpace (V_R x)]
  [FiberBundle F_R V_R] [VectorBundle ℝ F_R V_R]

variable (I F V F_R V_R) in
/-- Smooth `R`-valued `E`-`1`-forms `Ω¹(E; R) = Hom_{C^∞(M, ℝ)}(Γ(E), Γ(R))`. -/
abbrev RValuedEOneForm : Type _ := Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_R, V_R⟯

section LineMetric

variable [∀ x, IsTopologicalAddGroup (V_R x)] [∀ x, ContinuousSMul ℝ (V_R x)]

variable (I F V F_R V_R) in
/-- A smooth `R`-valued symmetric fiberwise-nondegenerate `E`-metric on `V` (`dc13`). -/
structure LineBundleEMetric where
  /-- Smooth section of fiberwise continuous bilinear maps `V x →L[ℝ] V x →L[ℝ] V_R x`. -/
  toContMDiffSection : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] F_R, fun x ↦ V x →L[ℝ] V x →L[ℝ] V_R x⟯
  /-- Fiberwise symmetry `g_x(u, v) = g_x(v, u)`. -/
  symm (x : M) (u v : V x) : toContMDiffSection x u v = toContMDiffSection x v u
  /-- Fiberwise nondegeneracy `g_x(u, ·) = 0 → u = 0`. -/
  nondegenerate (x : M) (u : V x) : (∀ v : V x, toContMDiffSection x u v = 0) → u = 0

namespace LineBundleEMetric

instance : CoeFun (LineBundleEMetric I F V F_R V_R)
    fun _ ↦ (x : M) → V x →L[ℝ] V x →L[ℝ] V_R x where
  coe g := g.toContMDiffSection

@[ext] theorem ext {g h : LineBundleEMetric I F V F_R V_R} (heq : ∀ x u v, g x u v = h x u v) :
    g = h := by cases g; cases h; congr 1; ext x u v; exact heq x u v

theorem apply_comm (g : LineBundleEMetric I F V F_R V_R) (x : M) (u v : V x) :
    g x u v = g x v u := g.symm x u v

/-- `C^∞(M, ℝ)`-bilinear `R`-valued pairing `g(u, v) : Γ(R)` induced by a `LineBundleEMetric`. -/
def toRForm (g : LineBundleEMetric I F V F_R V_R) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_R, V_R⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u v ↦
      { toFun x := g x (u x) (v x)
        contMDiff_toFun _ :=
          (g.toContMDiffSection.contMDiff.contMDiffAt.clm_bundle_apply
            (E₂ := fun x ↦ V x →L[ℝ] V_R x) u.contMDiff.contMDiffAt).clm_bundle_apply
            (E₂ := V_R) v.contMDiff.contMDiffAt })
    (fun u₁ u₂ v ↦ by
      ext x
      change g x (u₁ x + u₂ x) (v x) = g x (u₁ x) (v x) + g x (u₂ x) (v x)
      rw [map_add, _root_.add_apply])
    (fun f u v ↦ by
      ext x
      simp only [ContMDiffSection.coeFn_mk, ContMDiffSection.smul_apply]
      change g x (f x • u x) (v x) = f x • g x (u x) (v x)
      rw [map_smul, _root_.smul_apply])
    (fun u v₁ v₂ ↦ by
      ext x
      change g x (u x) (v₁ x + v₂ x) = g x (u x) (v₁ x) + g x (u x) (v₂ x)
      rw [map_add])
    (fun f u v ↦ by
      ext x
      simp only [ContMDiffSection.coeFn_mk, ContMDiffSection.smul_apply]
      change g x (u x) (f x • v x) = f x • g x (u x) (v x)
      rw [map_smul])

@[simp] theorem toRForm_apply (g : LineBundleEMetric I F V F_R V_R) (u v : Cₛ^∞⟮I; F, V⟯) (x : M) :
    g.toRForm u v x = g x (u x) (v x) := by rw [toRForm]; rfl

theorem toRForm_symm (g : LineBundleEMetric I F V F_R V_R) (u v : Cₛ^∞⟮I; F, V⟯) :
    g.toRForm u v = g.toRForm v u := by ext x; rw [toRForm_apply, toRForm_apply, g.apply_comm]

section SharpConstruction

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I]

/-- Fiberwise continuous `ℝ`-linear map `V x →L[ℝ] V_R x` induced by `α : Ω¹(E; R)` at `x`. -/
def pointwiseRForm (α : RValuedEOneForm I F V F_R V_R) (x : M) : V x →L[ℝ] V_R x :=
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let _ : T2Space (V x) := FiberBundle.t2Space F V x
  LinearMap.toContinuousLinearMap
    { toFun v :=
        α ⟨(FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose,
            (FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose_spec.1⟩ x
      map_add' v₁ v₂ := by
        have h₁ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₁
        have h₂ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₂
        have h₁₂ := FiberBundle.exists_contMDiff_section_eq I F ∞ (v₁ + v₂)
        let s₁ : Cₛ^∞⟮I; F, V⟯ := ⟨h₁.choose, h₁.choose_spec.1⟩
        let s₂ : Cₛ^∞⟮I; F, V⟯ := ⟨h₂.choose, h₂.choose_spec.1⟩
        let s₁₂ : Cₛ^∞⟮I; F, V⟯ := ⟨h₁₂.choose, h₁₂.choose_spec.1⟩
        change α s₁₂ x = α s₁ x + α s₂ x
        exact (sectionLinear_eq_of_section_eq α (u₁ := s₁₂) (u₂ := s₁ + s₂) (by
          rw [ContMDiffSection.coe_add, Pi.add_apply]
          exact h₁₂.choose_spec.2.trans
            (congrArg₂ (· + ·) h₁.choose_spec.2.symm h₂.choose_spec.2.symm))).trans
          (by rw [map_add, ContMDiffSection.coe_add, Pi.add_apply])
      map_smul' c v := by
        have h := FiberBundle.exists_contMDiff_section_eq I F ∞ v
        have hc := FiberBundle.exists_contMDiff_section_eq I F ∞ (c • v)
        let s : Cₛ^∞⟮I; F, V⟯ := ⟨h.choose, h.choose_spec.1⟩
        let sc : Cₛ^∞⟮I; F, V⟯ := ⟨hc.choose, hc.choose_spec.1⟩
        change α sc x = c • α s x
        exact (sectionLinear_eq_of_section_eq α (u₁ := sc) (u₂ := c • s) (by
          rw [ContMDiffSection.coe_smul, Pi.smul_apply]
          exact hc.choose_spec.2.trans (congrArg (c • ·) h.choose_spec.2.symm))).trans
          (by rw [LinearMapClass.map_smul_of_tower, ContMDiffSection.coe_smul, Pi.smul_apply]) }

@[simp] theorem pointwiseRForm_apply (α : RValuedEOneForm I F V F_R V_R) (u : Cₛ^∞⟮I; F, V⟯)
    (x : M) : pointwiseRForm α x (u x) = α u x := by
  rw [pointwiseRForm]
  dsimp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  exact sectionLinear_eq_of_section_eq α
    (FiberBundle.exists_contMDiff_section_eq I F ∞ (u x)).choose_spec.2

variable [ContMDiffVectorBundle ∞ F_R V_R I]

private lemma pointwiseRForm_smooth (α : RValuedEOneForm I F V F_R V_R) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F_R)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F_R) (E := fun y ↦ V y →L[ℝ] V_R y) x
        (pointwiseRForm α x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (pointwiseRForm α)).mpr fun s hs ↦ ?_
  rw [show (fun x ↦ TotalSpace.mk' F_R (E := V_R) x (pointwiseRForm α x (s x))) =
      fun x ↦ TotalSpace.mk' F_R (E := V_R) x (α ⟨s, hs⟩ x) from funext fun x ↦ by
    change TotalSpace.mk' F_R (E := V_R) x (pointwiseRForm α x ((⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯) x)) = _
    rw [pointwiseRForm_apply]]
  exact (α ⟨s, hs⟩).contMDiff

variable [FiniteDimensional ℝ F_R]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffVectorBundle ∞ F_R V_R I] in
private lemma fiberwise_isInvertible (g : LineBundleEMetric I F V F_R V_R)
    (hR : Module.finrank ℝ F_R = 1) (x : M) : (g x).IsInvertible := by
  have _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  have _ : FiniteDimensional ℝ (V_R x) := VectorBundle.finiteDimensional ℝ F_R V_R x
  have _ : T2Space (V x) := FiberBundle.t2Space F V x
  have _ : T2Space (V_R x) := FiberBundle.t2Space F_R V_R x
  let eLin : (V x →L[ℝ] V_R x) ≃ₗ[ℝ] (V x →ₗ[ℝ] V_R x) :=
    (LinearMap.toContinuousLinearMap (E := V x) (F' := V_R x) (𝕜 := ℝ)).symm
  have _ : FiniteDimensional ℝ (V x →L[ℝ] V_R x) := eLin.symm.finiteDimensional
  have hVR : Module.finrank ℝ (V_R x) = 1 := by rw [((trivializationAt F_R V_R x).linearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt F_R V_R x)).finrank_eq, hR]
  have hdim : Module.finrank ℝ (V x) = Module.finrank ℝ (V x →L[ℝ] V_R x) := by
    rw [eLin.finrank_eq, Module.finrank_linearMap, hVR, mul_one]
  have hinj : Function.Injective (g x).toLinearMap := fun u₁ u₂ h ↦ sub_eq_zero.mp <|
    g.nondegenerate x _ fun v ↦ by
      have hsub : (g.toContMDiffSection x (u₁ - u₂)) v =
          (g.toContMDiffSection x u₁) v - (g.toContMDiffSection x u₂) v := by
        change ((g x) (u₁ - u₂)) v = (g x u₁) v - (g x u₂) v
        rw [map_sub, _root_.sub_apply]
      rw [hsub, sub_eq_zero]
      exact congrArg (fun φ : V x →L[ℝ] V_R x ↦ φ v) h
  let eqv : V x ≃L[ℝ] (V x →L[ℝ] V_R x) := (LinearEquiv.ofBijective (g x).toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    ).toContinuousLinearEquiv
  rw [show g x = (eqv : V x →L[ℝ] (V x →L[ℝ] V_R x)) from by ext u v; rfl]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Global smooth sharp inverse `g⁻¹ : Ω¹(E; R) →ₗ[C^∞(M, ℝ)] Γ(E)` (`ec32`, `pc6`),
constructed via `ContMDiff.clm_bundle_inverse` and equal fiber dimensions. -/
def sharp (g : LineBundleEMetric I F V F_R V_R) (hR : Module.finrank ℝ F_R = 1) :
    RValuedEOneForm I F V F_R V_R →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ where
  toFun α :=
    { toFun x := (g x).inverse (pointwiseRForm α x)
      contMDiff_toFun := (g.toContMDiffSection.contMDiff.clm_bundle_inverse
        (g.fiberwise_isInvertible hR)).clm_bundle_apply (pointwiseRForm_smooth α) }
  map_add' α₁ α₂ := by
    ext x
    have hp : pointwiseRForm (α₁ + α₂) x = pointwiseRForm α₁ x + pointwiseRForm α₂ x := by
      ext v₀
      obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₀
      let ss : Cₛ^∞⟮I; F, V⟯ := ⟨s, hs⟩
      have hssx : ss x = v₀ := hsx
      rw [← hssx, _root_.add_apply, pointwiseRForm_apply, pointwiseRForm_apply,
        pointwiseRForm_apply, LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply]
    change (g x).inverse (pointwiseRForm (α₁ + α₂) x) =
      (g x).inverse (pointwiseRForm α₁ x) + (g x).inverse (pointwiseRForm α₂ x)
    rw [hp, map_add]
  map_smul' f α := by
    ext x
    have hp : pointwiseRForm (f • α) x = f x • pointwiseRForm α x := by
      ext v₀
      obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₀
      let ss : Cₛ^∞⟮I; F, V⟯ := ⟨s, hs⟩
      have hssx : ss x = v₀ := hsx
      rw [← hssx, _root_.smul_apply, pointwiseRForm_apply, pointwiseRForm_apply,
        LinearMap.smul_apply, ContMDiffSection.smul_apply]
    rw [RingHom.id_apply, ContMDiffSection.smul_apply]
    change (g x).inverse (pointwiseRForm (f • α) x) = f x • (g x).inverse (pointwiseRForm α x)
    rw [hp, map_smul]

@[simp] theorem sharp_apply (g : LineBundleEMetric I F V F_R V_R) (hR : Module.finrank ℝ F_R = 1)
    (α : RValuedEOneForm I F V F_R V_R) (x : M) :
    g.sharp hR α x = (g x).inverse (pointwiseRForm α x) := by rw [sharp]; rfl

@[simp] theorem toRForm_sharp_left (g : LineBundleEMetric I F V F_R V_R)
    (hR : Module.finrank ℝ F_R = 1) (α : RValuedEOneForm I F V F_R V_R) (v : Cₛ^∞⟮I; F, V⟯) :
    g.toRForm (g.sharp hR α) v = α v := by
  ext x; rw [toRForm_apply, sharp_apply, (g.fiberwise_isInvertible hR x).self_apply_inverse,
    pointwiseRForm_apply]

@[simp] theorem toRForm_sharp_right (g : LineBundleEMetric I F V F_R V_R)
    (hR : Module.finrank ℝ F_R = 1) (α : RValuedEOneForm I F V F_R V_R) (v : Cₛ^∞⟮I; F, V⟯) :
    g.toRForm v (g.sharp hR α) = α v := by rw [g.toRForm_symm, g.toRForm_sharp_left]

theorem sharp_injective (g : LineBundleEMetric I F V F_R V_R) (hR : Module.finrank ℝ F_R = 1) :
    Function.Injective (g.sharp hR) := fun α₁ α₂ h ↦ by
  ext u x
  exact congrArg (fun r : Cₛ^∞⟮I; F_R, V_R⟯ ↦ r x) ((g.toRForm_sharp_left hR α₁ u).symm.trans
    ((congrArg (fun s ↦ g.toRForm s u) h).trans (g.toRForm_sharp_left hR α₂ u)))

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiniteDimensional ℝ F_R] [ContMDiffVectorBundle ∞ F_R V_R I] in
theorem section_eq_of_forall_toRForm_eq (g : LineBundleEMetric I F V F_R V_R)
    {u₁ u₂ : Cₛ^∞⟮I; F, V⟯} (h : ∀ w : Cₛ^∞⟮I; F, V⟯, g.toRForm u₁ w = g.toRForm u₂ w) :
    u₁ = u₂ := by
  ext x; apply sub_eq_zero.mp; apply g.nondegenerate x; intro w₀
  obtain ⟨w, hw, hwx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w₀
  let ws : Cₛ^∞⟮I; F, V⟯ := ⟨w, hw⟩
  have hwx' := congrArg (fun r : Cₛ^∞⟮I; F_R, V_R⟯ ↦ r x) (h ws)
  change (g.toContMDiffSection x (u₁ x)) (ws x) = (g.toContMDiffSection x (u₂ x)) (ws x) at hwx'
  have hwsx : ws x = w₀ := hwx
  rw [hwsx] at hwx'
  change (g x (u₁ x - u₂ x)) w₀ = 0
  rw [map_sub, _root_.sub_apply]
  exact sub_eq_zero.mpr hwx'

end SharpConstruction

end LineBundleEMetric

end LineMetric

section ConformalAlgebroidDef

/-- Tensor product `r ⊗ Ω : Γ(E) →ₗ[C^∞(M, ℝ)] Γ(R)` sending `w ↦ Ω(w) • r` (`pc6`). -/
def rTensorOneForm (r : Cₛ^∞⟮I; F_R, V_R⟯) (Ω : EOneForm I F V) :
    RValuedEOneForm I F V F_R V_R where
  toFun w := Ω w • r
  map_add' _ _ := by simp only [map_add, add_smul]
  map_smul' _ _ := by simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

@[simp] theorem rTensorOneForm_apply (r : Cₛ^∞⟮I; F_R, V_R⟯) (Ω : EOneForm I F V)
    (w : Cₛ^∞⟮I; F, V⟯) : rTensorOneForm r Ω w = Ω w • r := by rw [rTensorOneForm]; rfl

variable [IsManifold I ∞ M]

variable (F_R V_R) in
/-- An `E`-connection `^R ∇` on a line bundle `R` over `(E, ρ)` (`dc13`). -/
abbrev LineBundleEConn (A : AnchoredBundle I F V) : Type _ := AnchoredBundle.EConn A F_R V_R

/-- The `R`-valued `E`-`1`-form `u ↦ ^R ∇_u r` associated with `r : Γ(R)`. -/
def lineBundleEConnOneForm {A : AnchoredBundle I F V} (RConn : LineBundleEConn F_R V_R A)
    (r : Cₛ^∞⟮I; F_R, V_R⟯) : RValuedEOneForm I F V F_R V_R where
  toFun u := RConn u r
  map_add' _ _ := AnchoredBundle.EConn.map_add_left RConn _ _ r
  map_smul' f u := by rw [RingHom.id_apply, AnchoredBundle.EConn.map_smul_left]

@[simp] theorem lineBundleEConnOneForm_apply {A : AnchoredBundle I F V}
    (RConn : LineBundleEConn F_R V_R A) (r : Cₛ^∞⟮I; F_R, V_R⟯) (u : Cₛ^∞⟮I; F, V⟯) :
    lineBundleEConnOneForm RConn r u = RConn u r := by rw [lineBundleEConnOneForm]; rfl

theorem lineBundleEConnOneForm_smul {A : AnchoredBundle I F V}
    (RConn : LineBundleEConn F_R V_R A) (f : C^∞⟮I, M; ℝ⟯) (r : Cₛ^∞⟮I; F_R, V_R⟯) :
    lineBundleEConnOneForm RConn (f • r) =
      f • lineBundleEConnOneForm RConn r + rTensorOneForm r (A.anchorCoboundary f) := by
  ext u x; simp only [lineBundleEConnOneForm_apply, RConn.leibniz, LinearMap.add_apply,
    LinearMap.smul_apply, rTensorOneForm_apply, AnchoredBundle.anchorCoboundary_apply,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply]; abel

variable [∀ x, IsTopologicalAddGroup (V_R x)] [∀ x, ContinuousSMul ℝ (V_R x)]
  [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F_R] [ContMDiffVectorBundle ∞ F_R V_R I]

variable (F_R V_R) in
/-- A conformal Courant algebroid `(E, ρ, [·, ·]_E, R, g, ^R ∇)` (`dc13`, `ec32`). -/
@[ext] structure ConformalCourantAlgebroid (A : AnchoredBundle I F V)
    extends LeibnizAlgebroid A where
  /-- Line-bundle rank condition `dim(R_x) = 1`. -/
  finrank_line : Module.finrank ℝ F_R = 1
  /-- The `R`-valued nondegenerate symmetric `E`-metric `g`. -/
  metric : LineBundleEMetric I F V F_R V_R
  /-- The `E`-connection `^R ∇` on `R`. -/
  RConn : LineBundleEConn F_R V_R A
  /-- `^R ∇`-invariance of `g` (`ec32`, first equation). -/
  rConn_metric (u v w : Cₛ^∞⟮I; F, V⟯) :
    RConn u (metric.toRForm v w) = metric.toRForm (bracket u v) w + metric.toRForm v (bracket u w)
  /-- Symmetric-part axiom (`ec32`, second equation): `[u, v]_E + [v, u]_E = g⁻¹(^R ∇(g(u, v)))`.
  -/
  bracket_add_swap (u v : Cₛ^∞⟮I; F, V⟯) :
    bracket u v + bracket v u =
      metric.sharp finrank_line (lineBundleEConnOneForm RConn (metric.toRForm u v))

/-- Conformal Courant locality operator `^R L(Ω, u, v) := g⁻¹(g(u, v) ⊗ Ω)` (`pc6`). -/
def conformalCourantLocality {A : AnchoredBundle I F V}
    (B : ConformalCourantAlgebroid F_R V_R A) : LocalityOp I F V where
  toFun Ω := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u v ↦ B.metric.sharp B.finrank_line (rTensorOneForm (B.metric.toRForm u v) Ω))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext w; simp [smul_add])
    (fun _ _ _ ↦ by
      rw [← map_smul]; congr 1; ext w x; simp [ContMDiffSection.smul_apply, smul_smul, mul_comm])
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext w; simp [smul_add])
    (fun _ _ _ ↦ by
      rw [← map_smul]; congr 1; ext w x; simp [ContMDiffSection.smul_apply, smul_smul, mul_comm])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, ← map_add]
    congr 1; ext w; simp [add_smul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, ← map_smul, RingHom.id_apply]
    congr 1; ext w x; simp [smul_eq_mul, smul_smul, mul_comm]

@[simp] theorem conformalCourantLocality_apply {A : AnchoredBundle I F V}
    (B : ConformalCourantAlgebroid F_R V_R A) (Ω : EOneForm I F V) (u v : Cₛ^∞⟮I; F, V⟯) :
    conformalCourantLocality B Ω u v =
      B.metric.sharp B.finrank_line (rTensorOneForm (B.metric.toRForm u v) Ω) := by
  rw [conformalCourantLocality]; rfl

/-- Every `ConformalCourantAlgebroid` is a `LocalPreLeibnizAlgebroid` with locality operator
`conformalCourantLocality B` (`pc6`). -/
def conformalCourant_toLocalPreLeibniz {A : AnchoredBundle I F V}
    (B : ConformalCourantAlgebroid F_R V_R A) : LocalPreLeibnizAlgebroid A where
  toLocalAlmostLeibnizAlgebroid :=
    localAlmostLeibniz_of_symmPart B.toAlmostLeibnizAlgebroid (conformalCourantLocality B)
      (fun u v ↦ B.metric.sharp B.finrank_line
        (lineBundleEConnOneForm B.RConn (B.metric.toRForm u v)))
      B.bracket_add_swap fun f u v ↦ by
        rw [B.metric.toRForm.map_smul, LinearMap.smul_apply, lineBundleEConnOneForm_smul, map_add,
          map_smul, conformalCourantLocality_apply]
  anchor_bracket u v := by
    rw [localAlmostLeibniz_of_symmPart_bracket]; exact B.anchor_bracket u v

@[simp] theorem conformalCourant_toLocalPreLeibniz_bracket {A : AnchoredBundle I F V}
    (B : ConformalCourantAlgebroid F_R V_R A) :
    (conformalCourant_toLocalPreLeibniz B).bracket = B.bracket := by
  rw [conformalCourant_toLocalPreLeibniz, localAlmostLeibniz_of_symmPart_bracket]

@[simp] theorem conformalCourant_toLocalPreLeibniz_locality {A : AnchoredBundle I F V}
    (B : ConformalCourantAlgebroid F_R V_R A) :
    (conformalCourant_toLocalPreLeibniz B).locality = conformalCourantLocality B := by
  rw [conformalCourant_toLocalPreLeibniz, localAlmostLeibniz_of_symmPart_locality]

/-- The `R`-valued `E`-`1`-form `w ↦ g(∇_w u, v)` used in `traceContractL_conformalCourantLocality`.
-/
def rConnPairingOneForm {A : AnchoredBundle I F V} (g : LineBundleEMetric I F V F_R V_R)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) : RValuedEOneForm I F V F_R V_R where
  toFun w := g.toRForm (conn w u) v
  map_add' _ _ := by rw [AnchoredBundle.EConn.map_add_left, map_add, LinearMap.add_apply]
  map_smul' f w := by
    rw [AnchoredBundle.EConn.map_smul_left, map_smul, LinearMap.smul_apply, RingHom.id_apply]

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F_R] [ContMDiffVectorBundle ∞ F_R V_R I] in
@[simp] theorem rConnPairingOneForm_apply {A : AnchoredBundle I F V}
    (g : LineBundleEMetric I F V F_R V_R) (conn : A.LinearEConn) (u v w : Cₛ^∞⟮I; F, V⟯) :
    rConnPairingOneForm g conn u v w = g.toRForm (conn w u) v := by
  rw [rConnPairingOneForm]; rfl

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I] in
private lemma section_sum_apply_cc {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; F, V⟯) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [IsManifold I ∞ M] [∀ x, IsTopologicalAddGroup (V_R x)] [∀ x, ContinuousSMul ℝ (V_R x)]
  [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F_R]
  [ContMDiffVectorBundle ∞ F_R V_R I] in
private lemma r_section_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; F_R, V_R⟯) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Exact contraction formula for `^R L(Ω, u, v) = g⁻¹(g(u, v) ⊗ Ω)` (`pc6`). -/
theorem traceContractL_conformalCourantLocality {A : AnchoredBundle I F V}
    (B : ConformalCourantAlgebroid F_R V_R A) (conn : A.LinearEConn)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL (conformalCourantLocality B) conn u v =
      B.metric.sharp B.finrank_line (rConnPairingOneForm B.metric conn u v) := by
  apply B.metric.section_eq_of_forall_toRForm_eq; intro w; ext x
  obtain ⟨n, U, _, hxU, X, α, hdual, -⟩ := exists_local_dual_frame (I := I) (F := F) (V := V) x
  have htr : traceContractL (conformalCourantLocality B) conn u v x =
      (∑ i : Fin n, conformalCourantLocality B (α i) (conn (X i) u) v) x := by
    rw [traceContractL_eq_sum_at _ conn u v α X (fun s ↦ hdual x hxU s), section_sum_apply_cc]
  rw [LineBundleEMetric.toRForm_sharp_left, rConnPairingOneForm_apply]
  have hrhs : B.metric.toRForm (traceContractL (conformalCourantLocality B) conn u v) w x =
      (B.metric.toRForm.flip w (traceContractL (conformalCourantLocality B) conn u v)) x := rfl
  rw [hrhs, sectionLinear_eq_of_section_eq (B.metric.toRForm.flip w) htr, map_sum,
    r_section_sum_apply, LineBundleEMetric.toRForm_apply]
  have hterm (i : Fin n) :
      B.metric.toRForm.flip w (conformalCourantLocality B (α i) (conn (X i) u) v) x =
        α i w x • B.metric x (conn (X i) u x) (v x) := by
    change B.metric.toRForm (conformalCourantLocality B (α i) (conn (X i) u) v) w x = _
    rw [conformalCourantLocality_apply, LineBundleEMetric.toRForm_sharp_left,
      rTensorOneForm_apply, ContMDiffSection.smul_apply, LineBundleEMetric.toRForm_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hwx : w x = (∑ i : Fin n, (ContMDiffMap.const (α i w x) : C^∞⟮I, M; ℝ⟯) • X i) x := by
    rw [section_sum_apply_cc, hdual x hxU w]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ContMDiffSection.smul_apply]; rfl
  have hcon : conn w u x = (∑ i : Fin n,
      (ContMDiffMap.const (α i w x) : C^∞⟮I, M; ℝ⟯) • conn (X i) u) x := by
    rw [eConn_eq_of_section_eq_left conn hwx]; change (conn.nabla (∑ i : Fin n, _)) u x = _
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [hcon]
  have hlin : (∑ i : Fin n,
      ((ContMDiffMap.const (α i w x) : C^∞⟮I, M; ℝ⟯) • conn (X i) u)) x =
      ∑ i : Fin n, α i w x • conn (X i) u x := by
    rw [section_sum_apply_cc]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ContMDiffSection.smul_apply]; rfl
  rw [hlin, map_sum, FunLike.coe_sum, Finset.sum_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, _root_.smul_apply]).symm

/-- **`pc6` / `ec33`**: On a conformal Courant algebroid `(E, ρ, [·, ·]_E, R, g, ^R ∇)`, a linear
`E`-connection `∇` is admissible for `^R L` if and only if `∇` is `R`-valued
`E`-metric-`g`-compatible: `^R ∇_u (g(v, w)) = g(∇_u v, w) + g(v, ∇_u w)`. -/
theorem conformalCourant_isAdmissibleConn_iff {A : AnchoredBundle I F V}
    (B : ConformalCourantAlgebroid F_R V_R A) (conn : A.LinearEConn) :
    IsAdmissibleConn B.toAlmostLeibnizAlgebroid (conformalCourantLocality B) conn ↔
      ∀ u v w : Cₛ^∞⟮I; F, V⟯, B.RConn u (B.metric.toRForm v w) =
        B.metric.toRForm (conn u v) w + B.metric.toRForm v (conn u w) := by
  rw [isAdmissibleConn_iff]; constructor
  · intro h u v w; have hvw := h v w
    rw [B.bracket_add_swap v w, traceContractL_conformalCourantLocality,
      traceContractL_conformalCourantLocality, ← map_add] at hvw
    have hu := congrArg (fun α : RValuedEOneForm I F V F_R V_R ↦ α u)
      (B.metric.sharp_injective B.finrank_line hvw)
    simp only [lineBundleEConnOneForm_apply, LinearMap.add_apply, rConnPairingOneForm_apply] at hu
    exact hu.trans (by rw [B.metric.toRForm_symm (conn u w) v])
  · intro h u v; rw [B.bracket_add_swap u v, traceContractL_conformalCourantLocality,
      traceContractL_conformalCourantLocality, ← map_add]
    congr 1; ext w x; simp only [lineBundleEConnOneForm_apply, LinearMap.add_apply,
      rConnPairingOneForm_apply, ContMDiffSection.coe_add, Pi.add_apply]
    have hw := congrArg (fun r : Cₛ^∞⟮I; F_R, V_R⟯ ↦ r x) (h w u v)
    simp only [ContMDiffSection.coe_add, Pi.add_apply] at hw
    rw [B.metric.toRForm_symm (conn w v) u]; exact hw

end ConformalAlgebroidDef

end ConformalCourant

end Papers.arxiv_2108_10199
