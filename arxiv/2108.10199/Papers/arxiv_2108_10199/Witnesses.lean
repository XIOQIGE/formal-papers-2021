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

public import Papers.arxiv_2108_10199.LeibnizCartanCalculus
public import Papers.arxiv_2108_10199.LeviCivitaKoszul
public import Papers.arxiv_2108_10199.ManifoldMetricAffine
public import Papers.arxiv_2108_10199.ProjectedCartan

import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Euclidean Coordinate Setup and Genuine-Manifold Non-Vacuity Witnesses

Provides explicit globally trivialized coordinate functions (`eucCoordFun`), trivialization base
sets (`tangent_triv0_baseSet`, `higherCourant_triv0_baseSet`), constant sections
(`globalConstSection`), dual frames (`globalCoordOneForm`), flat `E`-connections
(`globalFrameFlatConn`, `higherCourantFlatConn`) on `EuclideanSpace ℝ (Fin d)`, and zero-anchor
bundles (`zeroAnchorAnchored`, `zeroAnchorZeroConn`, `zeroAnchorLocalPreLeibniz`), together with
non-vacuity witnesses on genuine manifolds (`T(ℝ²)` and `𝕋^{p+1}(ℝ^d)`):

- `exists_nontrivial_isELeviCivita`
- `higherCourantFlatConn_isAdmissible`
- `exists_nontrivial_higherCourant_admissible`
- `exists_nontrivial_antiCommutable_nonzero_locality`
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section EuclidSetup

/-- Smooth `i`-th coordinate function on `EuclideanSpace ℝ (Fin d)`. -/
def eucCoordFun (d : ℕ) (i : Fin d) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯ :=
  ⟨⇑(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.contMDiff⟩

theorem eucCoordFun_apply (d : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucCoordFun d i x = x.ofLp i := by
  rw [eucCoordFun]; rfl

theorem tangent_triv0_baseSet (d : ℕ) :
    (trivializationAt (EuclideanSpace ℝ (Fin d))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (0 : EuclideanSpace ℝ (Fin d))).baseSet =
      Set.univ := by
  rw [TangentBundle.trivializationAt_baseSet]; rfl

theorem tangent_triv0_symm (d : ℕ) (y v : EuclideanSpace ℝ (Fin d)) :
    (trivializationAt (EuclideanSpace ℝ (Fin d))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (0 : EuclideanSpace ℝ (Fin d))).symm y v =
      v := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin d))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (0 : EuclideanSpace ℝ (Fin d))
  have hy : y ∈ e.baseSet := by rw [tangent_triv0_baseSet]; trivial
  have hclm : e.continuousLinearMapAt ℝ y
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) = v := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply, e.coe_linearMapAt_of_mem hy]
    change (trivializationAt (EuclideanSpace ℝ (Fin d))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 0
      ⟨y, (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y)⟩).2 = v
    rw [TangentBundle.trivializationAt_apply]
    simp
  have hsym := e.symmL_continuousLinearMapAt (R := ℝ) hy
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y)
  rwa [hclm, Bundle.Trivialization.symmL_apply e hy] at hsym

theorem higherCourant_triv0_baseSet (d p : ℕ) :
    (trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)
      (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) p) (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ := by
  change ((trivializationAt (EuclideanSpace ℝ (Fin d))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (0 : EuclideanSpace ℝ (Fin d))).prod
    (trivializationAt (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ)
      (fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x [⋀^Fin (p + 1)]→L[ℝ] ℝ)
      (0 : EuclideanSpace ℝ (Fin d)))).baseSet = Set.univ
  rw [Bundle.Trivialization.prod_baseSet,
    FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
    TangentBundle.trivializationAt_baseSet]
  have hs : (chartAt (EuclideanSpace ℝ (Fin d)) (0 : EuclideanSpace ℝ (Fin d))).source =
      Set.univ := rfl
  have ht : (trivializationAt ℝ (Bundle.Trivial (EuclideanSpace ℝ (Fin d)) ℝ)
      (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ := rfl
  rw [hs, ht]
  simp

theorem higherCourant_triv0_symm (d p : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    (trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)
      (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) p) (0 : EuclideanSpace ℝ (Fin d))).symm y (w, η) =
      (w, η) := by
  let eT := trivializationAt (EuclideanSpace ℝ (Fin d))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (0 : EuclideanSpace ℝ (Fin d))
  let eA := trivializationAt (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ)
    (fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x [⋀^Fin (p + 1)]→L[ℝ] ℝ)
    (0 : EuclideanSpace ℝ (Fin d))
  let e0 := trivializationAt ℝ (Bundle.Trivial (EuclideanSpace ℝ (Fin d)) ℝ)
    (0 : EuclideanSpace ℝ (Fin d))
  let eP := trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)
    (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p)
    (0 : EuclideanSpace ℝ (Fin d))
  have hyT : y ∈ eT.baseSet := by rw [tangent_triv0_baseSet]; trivial
  have hyA : y ∈ eA.baseSet := by
    change y ∈ eT.baseSet ∩ _
    refine ⟨hyT, Set.mem_univ y⟩
  have hyP : y ∈ eP.baseSet := by rw [higherCourant_triv0_baseSet]; trivial
  have hT_eq : eT ⟨y, (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y)⟩ = (y, w) := by
    change trivializationAt (EuclideanSpace ℝ (Fin d))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 0
      ⟨y, (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y)⟩ = (y, w)
    rw [TangentBundle.trivializationAt_apply]
    simp
  have hA_eq : eA ⟨y, η⟩ = (y, η) := by
    change (eT.continuousAlternatingMap ℝ (Fin (p + 1)) e0) ⟨y, η⟩ = (y, η)
    rw [Bundle.Trivialization.continuousAlternatingMap_apply]
    ext1
    · rfl
    · ext u
      change (e0.continuousLinearMapAt ℝ y) (η (fun i ↦ eT.symmL ℝ y (u i))) = η u
      have hsymm : ∀ i, eT.symmL ℝ y (u i) = u i := fun i ↦ by
        rw [Bundle.Trivialization.symmL_apply eT hyT]; exact tangent_triv0_symm d y (u i)
      simp only [hsymm]
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        e0.coe_linearMapAt_of_mem (Set.mem_univ _),
        Bundle.Trivial.eq_trivialization (EuclideanSpace ℝ (Fin d)) ℝ e0]
      dsimp only
      rw [Bundle.Trivial.trivialization_apply]
  have hP_eq : eP ⟨y, (w, η)⟩ = (y, (w, η)) := by
    change (eT.prod eA) ⟨y, (w, η)⟩ = (y, (w, η))
    rw [Bundle.Trivialization.prod_apply]
    change (y, (eT ⟨y, (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y)⟩).2,
      (eA ⟨y, η⟩).2) = (y, (w, η))
    rw [hT_eq, hA_eq]
  have hclmP : eP.continuousLinearMapAt ℝ y ((w, η) :
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p y) =
      (w, η) := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply, eP.coe_linearMapAt_of_mem hyP]
    dsimp only
    change (eP ⟨y, (w, η)⟩).2 = (w, η)
    rw [hP_eq]
  have hs := eP.symmL_continuousLinearMapAt (R := ℝ) hyP ((w, η) :
    HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p y)
  rwa [hclmP, Bundle.Trivialization.symmL_apply eP hyP] at hs

/-- Smooth global constant section associated to a trivialization covering `Set.univ`. -/
def globalConstSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ) (v : F) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); F, V⟯ where
  toFun y := (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).symm y v
  contMDiff_toFun := by
    rw [← contMDiffOn_univ, ← huni]
    exact TauCeti.Manifold.contMDiffOn_symm_baseSet
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (e := trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))) (n := ∞) v

theorem globalConstSection_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    (v : F) (y : EuclideanSpace ℝ (Fin d)) :
    globalConstSection huni v y =
      (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).symm y v := by
  rw [globalConstSection]; rfl

/-- Global coordinate `E`-`1`-form associated to a basis and a global trivialization. -/
def globalCoordOneForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} (b : Basis ι ℝ F) (i : ι) :
    EOneForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) F V where
  toFun s :=
    ⟨fun y ↦ (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).localFrameCoeff
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) b i y (s y),
      fun x₀ ↦ by
        have hx₀ : x₀ ∈ (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet := by
          rw [huni]; trivial
        exact contMDiffAt_localFrameCoeff b hx₀ (s.contMDiff x₀) i⟩
  map_add' s₁ s₂ := by
    ext y
    change (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).localFrameCoeff
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) b i y (s₁ y + s₂ y) = _
    rw [map_add]; rfl
  map_smul' f s := by
    ext y
    simp only [ContMDiffMap.coeFn_mk, ContMDiffSection.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply]
    rfl

theorem globalCoordOneForm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} (b : Basis ι ℝ F) (i : ι)
    (s : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); F, V⟯) (y : EuclideanSpace ℝ (Fin d)) :
    globalCoordOneForm huni b i s y =
      (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).localFrameCoeff
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) b i y (s y) := by
  rw [globalCoordOneForm]; rfl

theorem globalFrame_dual_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ F) (x : EuclideanSpace ℝ (Fin d))
    (s : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); F, V⟯) :
    s x = ∑ i : ι, (globalCoordOneForm huni b i s x) •
      globalConstSection huni (b i) x := by
  let e := trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))
  have hx : x ∈ e.baseSet := by rw [huni]; trivial
  have heq := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hx (s x)
  refine heq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h1 : b.repr (e.continuousLinearMapAt ℝ x (s x)) i = globalCoordOneForm huni b i s x := by
    rw [globalCoordOneForm_apply,
      Bundle.Trivialization.localFrameCoeff_eq_coeff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) e hx,
      Bundle.Trivialization.continuousLinearMapAt_apply, e.coe_linearMapAt_of_mem hx]
  have h2 : e.localFrame b i x = globalConstSection huni (b i) x := by
    rw [globalConstSection_apply,
      ← TauCeti.Manifold.symmL_basis_eq_localFrame b hx i,
      Bundle.Trivialization.symmL_apply e hx]
  rw [h1, h2]

theorem globalFrame_ortho {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} [DecidableEq ι] (b : Basis ι ℝ F) (x : EuclideanSpace ℝ (Fin d)) (i j : ι) :
    globalCoordOneForm huni b i (globalConstSection huni (b j)) x =
      if i = j then 1 else 0 := by
  let e := trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))
  have hx : x ∈ e.baseSet := by rw [huni]; trivial
  rw [globalCoordOneForm_apply, globalConstSection_apply,
    ← Bundle.Trivialization.symmL_apply e (R := ℝ) hx,
    TauCeti.Manifold.symmL_basis_eq_localFrame b hx j]
  exact TauCeti.Manifold.localFrameCoeff_localFrame (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
    (e := e) b hx i j

private lemma globalCoordOneForm_constSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} (b : Basis ι ℝ F) (i : ι) (v : F) :
    globalCoordOneForm huni b i (globalConstSection huni v) = ContMDiffMap.const (b.repr v i) := by
  ext y
  have hy : y ∈ (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet := by
    rw [huni]; trivial
  rw [globalCoordOneForm_apply, globalConstSection_apply,
    Bundle.Trivialization.localFrameCoeff_eq_coeff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))) hy
      (s := fun z ↦ (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).symm z v),
    (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).apply_mk_symm hy v]
  rfl

private lemma section_sum_apply_euclid {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); F, V⟯) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Flat linear `E`-connection on any globally trivialized bundle over `EuclideanSpace ℝ (Fin d)`.
-/
def globalFrameFlatConn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)
    (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) F V) : A.LinearEConn where
  nabla :=
    { toFun u :=
        { toFun v := ∑ i : ι, A.anchorDeriv u (globalCoordOneForm huni b i v) •
            globalConstSection huni (b i)
          map_add' v₁ v₂ := by
            ext x
            simp only [section_sum_apply_euclid, ContMDiffSection.smul_apply,
              ContMDiffSection.coe_add, Pi.add_apply, map_add,
              AnchoredBundle.anchorDeriv_add_right, add_smul, Finset.sum_add_distrib]
          map_smul' c v := by
            ext x
            simp only [section_sum_apply_euclid, ContMDiffSection.coe_smul, Pi.smul_apply,
              ContMDiffSection.smul_apply, RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← IsScalarTower.algebraMap_smul
                C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯ c v,
              map_smul, IsScalarTower.algebraMap_smul,
              AnchoredBundle.anchorDeriv_const_smul_right,
              ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul] }
      map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, section_sum_apply_euclid,
          ContMDiffSection.smul_apply, AnchoredBundle.anchorDeriv_add_left,
          Pi.add_apply, add_smul, Finset.sum_add_distrib, LinearMap.add_apply,
          ContMDiffSection.coe_add]
      map_smul' f u := LinearMap.ext fun v ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, section_sum_apply_euclid,
          ContMDiffSection.smul_apply, AnchoredBundle.anchorDeriv_smul_left,
          LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  nabla_smul u f v := by
    refine ContMDiffSection.ext fun x ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply, section_sum_apply_euclid]
    conv_lhs =>
      arg 2; ext i
      rw [map_smul, smul_eq_mul, AnchoredBundle.anchorDeriv_mul_right, ContMDiffMap.coe_add,
        Pi.add_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply,
        add_smul]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · rw [globalFrame_dual_eq_sum huni b x v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul]

theorem globalFrameFlatConn_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)
    (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) F V)
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); F, V⟯) (x : EuclideanSpace ℝ (Fin d)) :
    globalFrameFlatConn huni b A u v x =
      ∑ i : ι, (A.anchorDeriv u (globalCoordOneForm huni b i v) x) •
        globalConstSection huni (b i) x := by
  rw [globalFrameFlatConn, AnchoredBundle.EConn.coe_mk_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, section_sum_apply_euclid,
    ContMDiffSection.smul_apply]

theorem globalFrameFlatConn_const_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
    (huni : (trivializationAt F V (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)
    (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) F V)
    (u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); F, V⟯) (v : F) :
    globalFrameFlatConn huni b A u (globalConstSection huni v) = 0 := by
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [globalFrameFlatConn_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [globalCoordOneForm_constSection, AnchoredBundle.anchorDeriv_const_right,
      ContMDiffMap.coe_zero, Pi.zero_apply, zero_smul]

theorem eucCoordFun_mextDeriv (d : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 0
        (SmoothForm.ofFunction (eucCoordFun d i))).1 x ![v] =
      (NormedSpace.fromTangentSpace x v).ofLp i := by
  rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero, mvfderiv_eq_fderiv]
  have hf : ⇑(eucCoordFun d i) =
      ⇑(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
    ext y; rw [eucCoordFun_apply]; rfl
  rw [hf, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace_apply]
  rfl

theorem eucCoordFun_anchorDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) F V)
    (u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); F, V⟯) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    A.anchorDeriv u (eucCoordFun d i) x =
      (NormedSpace.fromTangentSpace x (A.anchorField u x)).ofLp i := by
  rw [AnchoredBundle.anchorDeriv_apply, mvfderiv_eq_fderiv]
  have hf : ⇑(eucCoordFun d i) =
      ⇑(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
    ext y; rw [eucCoordFun_apply]; rfl
  rw [hf, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
    AnchoredBundle.anchorField_apply]
  rfl

theorem globalConstTangent_mlieBracket_eq_zero (d : ℕ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (globalConstSection (tangent_triv0_baseSet d) v)
      (globalConstSection (tangent_triv0_baseSet d) w) = 0 := by
  ext x
  have hv : ⇑(globalConstSection (tangent_triv0_baseSet d) v) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) :=
    funext fun y ↦ by rw [globalConstSection_apply, tangent_triv0_symm]
  have hw : ⇑(globalConstSection (tangent_triv0_baseSet d) w) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) :=
    funext fun y ↦ by rw [globalConstSection_apply, tangent_triv0_symm]
  rw [hv, hw]
  exact VectorField.mlieBracket_const_model_space v w x

private abbrev toEuclid {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) : EuclideanSpace ℝ (Fin d) := v

private abbrev ofEuclid {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x := v

private abbrev hcToFiber {d p : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (v : HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p y) :
    HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p := v

private noncomputable def hcFinBasis (d p : ℕ) :
    Basis (Fin (Module.finrank ℝ (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p))) ℝ
      (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p) :=
  Module.finBasis ℝ (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)

/-- Canonical flat linear `E`-connection on `HigherCourantBundle (𝓡 d) M p`. -/
def higherCourantFlatConn (d p : ℕ) :
    (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) p).LinearEConn :=
  globalFrameFlatConn (higherCourant_triv0_baseSet d p) (hcFinBasis d p)
    (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p)

theorem higherCourantFlatConn_const_eq_zero (d p : ℕ)
    (w : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (v : HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p) :
    higherCourantFlatConn d p w (globalConstSection (higherCourant_triv0_baseSet d p) v) = 0 :=
  globalFrameFlatConn_const_eq_zero _ _ _ w v

private lemma higherCourant_triv0_apply (d p : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (v : HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p y) :
    (trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)
      (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) p) (0 : EuclideanSpace ℝ (Fin d))) ⟨y, v⟩ =
      (y, hcToFiber v) := by
  let e := trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)
    (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) p) (0 : EuclideanSpace ℝ (Fin d))
  have hy : y ∈ e.baseSet := by rw [higherCourant_triv0_baseSet]; trivial
  have hsym : e.symm y (hcToFiber v) = v := higherCourant_triv0_symm d p y v.1 v.2
  change e ⟨y, v⟩ = (y, hcToFiber v)
  conv_lhs => rw [← hsym]
  exact e.apply_mk_symm hy (hcToFiber v)

private lemma higherCourantCoord_eq_repr {d p : ℕ}
    (b : Basis (Fin (Module.finrank ℝ (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p))) ℝ
      (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p))
    (i : Fin (Module.finrank ℝ (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)))
    (u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (y : EuclideanSpace ℝ (Fin d)) :
    globalCoordOneForm (higherCourant_triv0_baseSet d p) b i u y =
      b.repr (hcToFiber (u y)) i := by
  have hy : y ∈ (trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)
      (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p)
      (0 : EuclideanSpace ℝ (Fin d))).baseSet := by rw [higherCourant_triv0_baseSet d p]; trivial
  rw [globalCoordOneForm_apply,
    Bundle.Trivialization.localFrameCoeff_eq_coeff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)
        (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p)
        (0 : EuclideanSpace ℝ (Fin d))) hy,
    higherCourant_triv0_apply]

private lemma higherCourantSection_differentiableAt {d p : ℕ}
    (u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y ↦ hcToFiber (u y)) x := by
  have heq : (fun y ↦ hcToFiber (u y)) =
      fun y ↦ ∑ i, (globalCoordOneForm (higherCourant_triv0_baseSet d p)
        (hcFinBasis d p) i u y) • hcFinBasis d p i :=
    funext fun y ↦ by
      simp_rw [higherCourantCoord_eq_repr (hcFinBasis d p) _ u y]
      exact ((hcFinBasis d p).sum_repr (hcToFiber (u y))).symm
  rw [heq]
  exact DifferentiableAt.fun_sum fun i _ ↦
    (((globalCoordOneForm (higherCourant_triv0_baseSet d p)
      (hcFinBasis d p) i u).contMDiff.mdifferentiableAt (x := x) (by simp)).differentiableAt
      ).smul_const (hcFinBasis d p i)

private lemma higherCourantFlatConn_eq_sum {d p : ℕ}
    (w u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    hcToFiber (higherCourantFlatConn d p w u x) =
      ∑ i, (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) p).anchorDeriv w
          (globalCoordOneForm (higherCourant_triv0_baseSet d p) (hcFinBasis d p) i u) x •
        hcFinBasis d p i := by
  rw [higherCourantFlatConn, globalFrameFlatConn_apply]
  have hsum :
      ∀ s : Finset (Fin (Module.finrank ℝ (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p))),
        ∀ f : Fin (Module.finrank ℝ (HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p)) →
          HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p x,
        hcToFiber (∑ i ∈ s, f i) = ∑ i ∈ s, hcToFiber (f i) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (hcToFiber (f a) + ·) ih
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst :
      hcToFiber (globalConstSection (higherCourant_triv0_baseSet d p) (hcFinBasis d p i) x) =
        hcFinBasis d p i := by
    rw [globalConstSection_apply, higherCourant_triv0_symm]
  exact congrArg (_ • ·) hconst

private lemma higherCourantFlatConn_eq_fderiv {d p : ℕ}
    (w u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    hcToFiber (higherCourantFlatConn d p w u x) =
      fderiv ℝ (fun y ↦ hcToFiber (u y)) x
        (toEuclid ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) p).anchorField w x)) := by
  have hg (i) :
      DifferentiableAt ℝ
        (fun y ↦ globalCoordOneForm (higherCourant_triv0_baseSet d p)
          (hcFinBasis d p) i u y) x :=
    ((globalCoordOneForm (higherCourant_triv0_baseSet d p)
      (hcFinBasis d p) i u).contMDiff.mdifferentiableAt (x := x) (by simp)).differentiableAt
  have hhas :
      HasFDerivAt
        (fun y ↦ ∑ i, (globalCoordOneForm (higherCourant_triv0_baseSet d p)
          (hcFinBasis d p) i u y) • hcFinBasis d p i)
        (∑ i, (fderiv ℝ
          (fun y ↦ globalCoordOneForm (higherCourant_triv0_baseSet d p)
            (hcFinBasis d p) i u y) x).smulRight (hcFinBasis d p i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hg i).hasFDerivAt.smul_const (hcFinBasis d p i)
  have hfun :
      (fun y ↦ ∑ i, (globalCoordOneForm (higherCourant_triv0_baseSet d p)
          (hcFinBasis d p) i u y) • hcFinBasis d p i) =
        fun y ↦ hcToFiber (u y) :=
    funext fun y ↦ by
      simp_rw [higherCourantCoord_eq_repr (hcFinBasis d p) _ u y]
      exact (hcFinBasis d p).sum_repr (hcToFiber (u y))
  rw [hfun] at hhas
  rw [higherCourantFlatConn_eq_sum, hhas.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, AnchoredBundle.anchorDeriv_apply,
    AnchoredBundle.anchorField_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]

private lemma higherCourantFlatConn_fst {d p : ℕ}
    (w u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hcToFiber (higherCourantFlatConn d p w u x)).1 =
      fderiv ℝ (fun y ↦ (hcToFiber (u y)).1) x
        (toEuclid ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) p).anchorField w x)) := by
  have hd := higherCourantSection_differentiableAt u x
  have hcomp :
      (fun y ↦ (hcToFiber (u y)).1) =
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ)) ∘
          (fun y ↦ hcToFiber (u y)) := rfl
  rw [higherCourantFlatConn_eq_fderiv, hcomp, fderiv_comp x
    (ContinuousLinearMap.fst ℝ _ _).differentiableAt hd, ContinuousLinearMap.fderiv]
  rfl

private lemma higherCourantFlatConn_snd {d p : ℕ}
    (w u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hcToFiber (higherCourantFlatConn d p w u x)).2 =
      fderiv ℝ (fun y ↦ (hcToFiber (u y)).2) x
        (toEuclid ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) p).anchorField w x)) := by
  have hd := higherCourantSection_differentiableAt u x
  have hcomp :
      (fun y ↦ (hcToFiber (u y)).2) =
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ)) ∘
          (fun y ↦ hcToFiber (u y)) := rfl
  rw [higherCourantFlatConn_eq_fderiv, hcomp, fderiv_comp x
    (ContinuousLinearMap.snd ℝ _ _).differentiableAt hd, ContinuousLinearMap.fderiv]
  rfl

private def hcEvalBilin (d p : ℕ) (zs : Fin p → EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun (α : EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ)
           (X : EuclideanSpace ℝ (Fin d)) ↦ α (Matrix.vecCons X zs))
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun α X₁ X₂ ↦ by
        have h : Matrix.vecCons (X₁ + X₂) zs =
            Function.update (Matrix.vecCons 0 zs) 0 (X₁ + X₂) := by
          ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        have h₁ : Matrix.vecCons X₁ zs = Function.update (Matrix.vecCons 0 zs) 0 X₁ := by
          ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        have h₂ : Matrix.vecCons X₂ zs = Function.update (Matrix.vecCons 0 zs) 0 X₂ := by
          ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        rw [h, h₁, h₂, α.map_update_add])
      (fun c α X ↦ by
        have h : Matrix.vecCons (c • X) zs =
            Function.update (Matrix.vecCons 0 zs) 0 (c • X) := by
          ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        have h₁ : Matrix.vecCons X zs = Function.update (Matrix.vecCons 0 zs) 0 X := by
          ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        rw [h, h₁, α.map_update_smul, smul_eq_mul]))
    (∏ j : Fin p, ‖zs j‖)
    fun α X ↦ by
      calc ‖α (Matrix.vecCons X zs)‖
          ≤ ‖α‖ * ∏ i : Fin (p + 1), ‖Matrix.vecCons X zs i‖ := α.le_opNorm _
        _ = ‖α‖ * (‖X‖ * ∏ j : Fin p, ‖zs j‖) := by rw [Fin.prod_univ_succ]; rfl
        _ = (∏ j : Fin p, ‖zs j‖) * ‖α‖ * ‖X‖ := by ring

private lemma hcPairing_eval_eq {d p : ℕ}
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (y : EuclideanSpace ℝ (Fin d)) (zs : Fin p → EuclideanSpace ℝ (Fin d)) :
    (higherCourantPairing u v).1 y (fun j ↦ ofEuclid y (zs j)) =
      (hcToFiber (v y)).2 (Matrix.vecCons (hcToFiber (u y)).1 zs) +
        (hcToFiber (u y)).2 (Matrix.vecCons (hcToFiber (v y)).1 zs) := by
  rw [higherCourantPairing_apply, SmoothForm.add_toRoughForm, Pi.add_apply]
  have hadd := ContinuousAlternatingMap.add_apply
    (((higherCourantSectionEquiv v).2.interior (higherCourantSectionEquiv u).1).1 y)
    (((higherCourantSectionEquiv u).2.interior (higherCourantSectionEquiv v).1).1 y)
    (fun j ↦ ofEuclid y (zs j))
  rw [hadd, SmoothForm.interior_apply, SmoothForm.interior_apply]
  change ((higherCourantSectionEquiv v).2.1 y)
      (Matrix.vecCons ((higherCourantSectionEquiv u).1 y) (fun j ↦ ofEuclid y (zs j))) +
    ((higherCourantSectionEquiv u).2.1 y)
      (Matrix.vecCons ((higherCourantSectionEquiv v).1 y) (fun j ↦ ofEuclid y (zs j))) = _
  rw [higherCourantSectionEquiv_apply_fst, higherCourantSectionEquiv_apply_fst,
    higherCourantSectionEquiv_apply_snd, higherCourantSectionEquiv_apply_snd]
  rfl

private lemma fderiv_higherCourantPairing {d p : ℕ}
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x v₀ : EuclideanSpace ℝ (Fin d)) (zs : Fin p → EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ (higherCourantPairing u v).1 y (fun j ↦ ofEuclid y (zs j))) x v₀ =
      (fderiv ℝ (fun y ↦ (hcToFiber (u y)).2) x v₀)
          (Matrix.vecCons (hcToFiber (v x)).1 zs) +
        (hcToFiber (u x)).2 (Matrix.vecCons
          (fderiv ℝ (fun y ↦ (hcToFiber (v y)).1) x v₀) zs) +
      ((fderiv ℝ (fun y ↦ (hcToFiber (v y)).2) x v₀)
          (Matrix.vecCons (hcToFiber (u x)).1 zs) +
        (hcToFiber (v x)).2 (Matrix.vecCons
          (fderiv ℝ (fun y ↦ (hcToFiber (u y)).1) x v₀) zs)) := by
  let B := hcEvalBilin d p zs
  have hdu := higherCourantSection_differentiableAt u x
  have hdv := higherCourantSection_differentiableAt v x
  have hA := (B.hasFDerivAt.comp x hdu.snd.hasFDerivAt).clm_apply hdv.fst.hasFDerivAt
  have hB := (B.hasFDerivAt.comp x hdv.snd.hasFDerivAt).clm_apply hdu.fst.hasFDerivAt
  have hAB := hA.add hB
  have hsum :
      (fun y ↦ (higherCourantPairing u v).1 y (fun j ↦ ofEuclid y (zs j))) =
        (fun y ↦ ((⇑B ∘ fun x ↦ (hcToFiber (u x)).2) y) (hcToFiber (v y)).1) +
          fun y ↦ ((⇑B ∘ fun x ↦ (hcToFiber (v x)).2) y) (hcToFiber (u y)).1 :=
    funext fun y ↦ by rw [hcPairing_eval_eq, add_comm]; rfl
  have hmk (α : EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ)
      (X : EuclideanSpace ℝ (Fin d)) : B α X = α (Matrix.vecCons X zs) := rfl
  rw [hsum, hAB.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, hmk]
  abel

private lemma hcPairing_sum_eval_eq {d p : ℕ}
    (u' v' u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d));
      HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (y : EuclideanSpace ℝ (Fin d)) (zs : Fin p → EuclideanSpace ℝ (Fin d)) :
    (higherCourantPairing u' v + higherCourantPairing u v').1 y (fun j ↦ ofEuclid y (zs j)) =
      ((hcToFiber (v y)).2 (Matrix.vecCons (hcToFiber (u' y)).1 zs) +
        (hcToFiber (u' y)).2 (Matrix.vecCons (hcToFiber (v y)).1 zs)) +
      ((hcToFiber (v' y)).2 (Matrix.vecCons (hcToFiber (u y)).1 zs) +
        (hcToFiber (u y)).2 (Matrix.vecCons (hcToFiber (v' y)).1 zs)) := by
  have hs := SmoothForm.add_toRoughForm (higherCourantPairing u' v) (higherCourantPairing u v')
  have h1 := hcPairing_eval_eq u' v y zs
  have h2 := hcPairing_eval_eq u v' y zs
  have hp :
      ((higherCourantPairing u' v).1 + (higherCourantPairing u v').1) y
          (fun j ↦ ofEuclid y (zs j)) =
        (higherCourantPairing u' v).1 y (fun j ↦ ofEuclid y (zs j)) +
          (higherCourantPairing u v').1 y (fun j ↦ ofEuclid y (zs j)) :=
    ContinuousAlternatingMap.add_apply
      ((higherCourantPairing u' v).1 y) ((higherCourantPairing u v').1 y)
      (fun j ↦ ofEuclid y (zs j))
  calc (higherCourantPairing u' v + higherCourantPairing u v').1 y (fun j ↦ ofEuclid y (zs j))
      = ((higherCourantPairing u' v).1 + (higherCourantPairing u v').1) y
          (fun j ↦ ofEuclid y (zs j)) := congrFun (congrArg DFunLike.coe (congrFun hs y)) _
    _ = (higherCourantPairing u' v).1 y (fun j ↦ ofEuclid y (zs j)) +
          (higherCourantPairing u v').1 y (fun j ↦ ofEuclid y (zs j)) := hp
    _ = _ := congrArg₂ (· + ·) h1 h2

private lemma hcPairing_sum_eval_of_eq {d p : ℕ}
    (u' v' u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d));
      HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) (zs : Fin p → EuclideanSpace ℝ (Fin d))
    {u1' v1' : EuclideanSpace ℝ (Fin d)}
    {u2' v2' : EuclideanSpace ℝ (Fin d) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (h1 : (hcToFiber (u' x)).1 = u1') (h2 : (hcToFiber (u' x)).2 = u2')
    (h3 : (hcToFiber (v' x)).1 = v1') (h4 : (hcToFiber (v' x)).2 = v2') :
    (higherCourantPairing u' v + higherCourantPairing u v').1 x (fun j ↦ ofEuclid x (zs j)) =
      (u2' (Matrix.vecCons (hcToFiber (v x)).1 zs) +
        (hcToFiber (u x)).2 (Matrix.vecCons v1' zs)) +
      (v2' (Matrix.vecCons (hcToFiber (u x)).1 zs) +
        (hcToFiber (v x)).2 (Matrix.vecCons u1' zs)) := by
  rw [hcPairing_sum_eval_eq, h1, h2, h3, h4]
  abel

private lemma higherCourantFlatConn_incl_fst {d p : ℕ}
    (Z : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) → Type _)⟯)
    (u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hcToFiber (higherCourantFlatConn d p (higherCourantInclVec Z) u x)).1 =
      fderiv ℝ (fun y ↦ (hcToFiber (u y)).1) x (toEuclid (Z x)) := by
  have ha :
      toEuclid ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) p).anchorField (higherCourantInclVec Z) x) =
      toEuclid (Z x) := by
    rw [higherCourantAnchored_anchorField, higherCourantSectionEquiv_inclVec]
  rw [higherCourantFlatConn_fst, ha]

private lemma higherCourantFlatConn_incl_snd {d p : ℕ}
    (Z : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) → Type _)⟯)
    (u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hcToFiber (higherCourantFlatConn d p (higherCourantInclVec Z) u x)).2 =
      fderiv ℝ (fun y ↦ (hcToFiber (u y)).2) x (toEuclid (Z x)) := by
  have ha :
      toEuclid ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) p).anchorField (higherCourantInclVec Z) x) =
      toEuclid (Z x) := by
    rw [higherCourantAnchored_anchorField, higherCourantSectionEquiv_inclVec]
  rw [higherCourantFlatConn_snd, ha]

private lemma higherCourantFlatConn_pairing_term {d p : ℕ}
    (Z : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) → Type _)⟯)
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) p,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p⟯)
    (x : EuclideanSpace ℝ (Fin d)) (zs : Fin p → EuclideanSpace ℝ (Fin d)) :
    (higherCourantPairing (higherCourantFlatConn d p (higherCourantInclVec Z) u) v +
        higherCourantPairing u
          (higherCourantFlatConn d p (higherCourantInclVec Z) v)).1 x
            (fun j ↦ ofEuclid x (zs j)) =
      fderiv ℝ (fun y ↦ (higherCourantPairing u v).1 y (fun j ↦ ofEuclid y (zs j))) x
        (toEuclid (Z x)) :=
  (hcPairing_sum_eval_of_eq _ _ u v x zs
    (higherCourantFlatConn_incl_fst Z u x)
    (higherCourantFlatConn_incl_snd Z u x)
    (higherCourantFlatConn_incl_fst Z v x)
    (higherCourantFlatConn_incl_snd Z v x)).trans
    (fderiv_higherCourantPairing u v x (toEuclid (Z x)) zs).symm

private lemma higherCourantFlatConn_isAdmissible_zero (d : ℕ)
    (W : Fin 1 → Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → Type _)⟯)
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); HigherCourantFiber (EuclideanSpace ℝ (Fin d)) 0,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 0⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 0 (higherCourantPairing u v)).1 x
        (fun j ↦ W j x) =
      ∑ k : Fin 1, (-1 : ℝ) ^ (k : ℕ) *
        (higherCourantPairing
            (higherCourantFlatConn d 0 (higherCourantInclVec (W k)) u) v +
          higherCourantPairing u
            (higherCourantFlatConn d 0 (higherCourantInclVec (W k)) v)).1 x
          (k.removeNth (fun j ↦ W j x)) := by
  have hterm := higherCourantFlatConn_pairing_term (W 0) u v x (fun j ↦ Fin.elim0 j)
  have hs0 : (0 : Fin 1).removeNth (fun j ↦ W j x) = fun j ↦ ofEuclid x (Fin.elim0 j) := by
    ext j; exact Fin.elim0 j
  have hsy :
      (fun y ↦ (higherCourantPairing u v).1 y 0) =
        fun y ↦ (higherCourantPairing u v).1 y (fun j : Fin 0 ↦ ofEuclid y (Fin.elim0 j)) :=
    funext fun y ↦ by congr 1; ext j; exact Fin.elim0 j
  have hw : (fun j : Fin 1 ↦ W j x) = ![W 0 x] := by ext j; fin_cases j; rfl
  conv_rhs =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [hs0, hterm]
  conv_lhs =>
    rw [hw, manifoldExtDeriv_zero (higherCourantPairing u v) (W 0) x, hsy, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_apply]

private lemma higherCourantFlatConn_isAdmissible_succ (d q : ℕ)
    (W : Fin (q + 2) → Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → Type _)⟯)
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d));
        HigherCourantFiber (EuclideanSpace ℝ (Fin d)) (q + 1),
        HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (q + 1)⟯)
    (x : EuclideanSpace ℝ (Fin d)) :
    (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (q + 1) (higherCourantPairing u v)).1 x
        (fun j ↦ W j x) =
      ∑ k : Fin (q + 2), (-1 : ℝ) ^ (k : ℕ) *
        (higherCourantPairing
            (higherCourantFlatConn d (q + 1) (higherCourantInclVec (W k)) u) v +
          higherCourantPairing u
            (higherCourantFlatConn d (q + 1) (higherCourantInclVec (W k)) v)).1 x
          (k.removeNth (fun j ↦ W j x)) := by
  let Wc : Fin (q + 2) →
      Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d) → Type _)⟯ :=
    fun j ↦ globalConstSection (tangent_triv0_baseSet d) (toEuclid (W j x))
  have hWcx (j : Fin (q + 2)) (y : EuclideanSpace ℝ (Fin d)) :
      toEuclid (Wc j y) = toEuclid (W j x) := by
    rw [globalConstSection_apply, tangent_triv0_symm]
  have hWc0 : (fun j ↦ W j x) = (fun j ↦ Wc j x) := funext fun j ↦ (hWcx j x).symm
  have hvan :
      (∑ i : Fin (q + 1), ∑ j ≥ i, (-1 : ℝ) ^ (i.val + j.succ.val) *
        (higherCourantPairing u v).1 x
          (Matrix.vecCons (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
            (Wc i.castSucc) (Wc j.succ) x)
            (j.removeNth <| i.castSucc.removeNth (fun k ↦ Wc k x)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hlie : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (Wc i.castSucc) (Wc j.succ) x = 0 := by
      rw [globalConstTangent_mlieBracket_eq_zero]; rfl
    rw [hlie, mul_eq_zero]; right
    exact ((higherCourantPairing u v).1 x).map_coord_zero 0 rfl
  conv_lhs =>
    rw [hWc0, manifoldExtDeriv_palais (higherCourantPairing u v) Wc x, hvan, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm := higherCourantFlatConn_pairing_term (W k) u v x
    (k.removeNth (fun j ↦ toEuclid (W j x)))
  have hxk : k.removeNth (fun j ↦ W j x) =
      fun j ↦ ofEuclid x (k.removeNth (fun j ↦ toEuclid (W j x)) j) := rfl
  have hrem :
      (fun y ↦ (higherCourantPairing u v).1 y (k.removeNth (fun j ↦ Wc j y))) =
        fun y ↦ (higherCourantPairing u v).1 y
          (fun j ↦ ofEuclid y (k.removeNth (fun j ↦ toEuclid (W j x)) j)) := by
    ext y; congr 2; ext j; exact hWcx _ y
  conv_rhs => rw [hxk, hterm]
  conv_lhs =>
    rw [hrem, mvfderiv_eq_fderiv]
    change (-1 : ℝ) ^ k.val *
      fderiv ℝ (fun y ↦ (higherCourantPairing u v).1 y _) x (toEuclid (Wc k x))
    rw [hWcx k x]

/-- `higherCourantFlatConn d p` is admissible for `higherCourantLocality` in all dimensions `d`
and all degrees `p`. -/
theorem higherCourantFlatConn_isAdmissible (d p : ℕ) :
    IsAdmissibleConn
      (higherCourantLeibniz 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) p).toAlmostLeibnizAlgebroid
      (higherCourantLocality 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) p)
      (higherCourantFlatConn d p) := by
  rw [higherCourant_isAdmissibleConn_iff]
  intro W u v x
  cases p with
  | zero => exact higherCourantFlatConn_isAdmissible_zero d W u v x
  | succ q => exact higherCourantFlatConn_isAdmissible_succ d q W u v x

end EuclidSetup

section ZeroAnchorBundle

/-- Anchored bundle with zero anchor `ρ = 0`. -/
def zeroAnchorAnchored {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] :
    AnchoredBundle I F V where
  anchor := 0

theorem zeroAnchor_anchorField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (u : Cₛ^∞⟮I; F, V⟯) : (zeroAnchorAnchored (I := I) F V).anchorField u = 0 := by
  ext x; rw [AnchoredBundle.anchorField_apply, zeroAnchorAnchored]; rfl

theorem zeroAnchor_anchorDeriv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (u : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    (zeroAnchorAnchored (I := I) F V).anchorDeriv u f = 0 := by
  ext x; rw [AnchoredBundle.anchorDeriv_apply, zeroAnchorAnchored]
  change (mvfderiv I f x) 0 = 0
  rw [map_zero]

theorem zeroAnchor_anchorCoboundary {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (f : C^∞⟮I, M; ℝ⟯) :
    (zeroAnchorAnchored (I := I) F V).anchorCoboundary f = 0 := by
  ext u x
  rw [AnchoredBundle.anchorCoboundary_apply, zeroAnchor_anchorDeriv]; rfl

/-- Zero linear `E`-connection over `zeroAnchorAnchored`. -/
def zeroAnchorZeroConn {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] :
    (zeroAnchorAnchored (I := I) F V).LinearEConn where
  nabla := 0
  nabla_smul u f v := by simp [zeroAnchor_anchorDeriv]

/-- Build a `LocalPreLeibnizAlgebroid` on `zeroAnchorAnchored` from any `C^∞`-bilinear bracket. -/
def zeroAnchorLocalPreLeibniz {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (br : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (L : LocalityOp I F V) :
    LocalPreLeibnizAlgebroid (zeroAnchorAnchored (I := I) F V) where
  bracket := LinearMap.mk₂ ℝ (fun u v ↦ br u v)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [LinearMapClass.map_smul_of_tower, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by rw [LinearMapClass.map_smul_of_tower])
  bracket_smul_right u v f := by
    simp only [LinearMap.mk₂_apply, map_smul, zeroAnchor_anchorDeriv, zero_smul, zero_add]
  locality := L
  bracket_smul_left f u v := by
    simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, zeroAnchor_anchorDeriv,
      neg_zero, zero_smul, zero_add, zeroAnchor_anchorCoboundary, map_zero]
    exact (add_zero _).symm
  anchor_bracket u v := by
    simp only [LinearMap.mk₂_apply, zeroAnchor_anchorField, map_zero]

end ZeroAnchorBundle

/-- Standard Euclidean basis vector `i` in `EuclideanSpace ℝ (Fin d)` as a fast `WithLp.toLp 2`
map. -/
def eucStdVec (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ if j = i then (1 : ℝ) else 0)

theorem eucStdVec_ofLp (d : ℕ) (i j : Fin d) :
    (eucStdVec d i).ofLp j = if j = i then 1 else 0 := by
  rw [eucStdVec]

theorem eucStdVec_ne_zero (d : ℕ) (i : Fin d) : eucStdVec d i ≠ 0 := by
  intro h
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h
  simp [eucStdVec_ofLp] at hi

section Witnesses

/-- Non-vacuity witness 1: nontrivial `E`-Levi-Civita connection on `T(ℝ²)` (`IsELeviCivita`,
`IsAdmissibleConn`, and `∃ u v, conn u v ≠ 0`). -/
theorem exists_nontrivial_isELeviCivita :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))))
      (B : LocalAlmostLeibnizAlgebroid A)
      (g : EMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))))
      (conn : A.LinearEConn),
      IsELeviCivita B g conn ∧
      IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn ∧
      ∃ u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _)⟯,
        conn u v ≠ 0 := by
  let B_lie := AlmostLieAlgebroid.ofLieAlgebroid
    (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
  let B := B_lie.toLocalAlmostLeibniz
  let g := metricToEMetric (ContMDiffNondegenerateMetric.ofRiemannianBundle
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
  let conn := almostLieLeviCivita B_lie g
  refine ⟨AnchoredBundle.ofLieAlgebroid
      (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
    B, g, conn, isELeviCivita_almostLieLeviCivita B_lie g,
    ((isELeviCivita_iff_isAdmissible_and_isEKoszul B g conn).1
      (isELeviCivita_almostLieLeviCivita B_lie g)).1, ?_⟩
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let u := globalConstSection (tangent_triv0_baseSet 2) (b 0)
  let f := eucCoordFun 2 0
  by_contra hnone
  push Not at hnone
  have h1 : conn u (f • u) = 0 := hnone u (f • u)
  have h2 : conn u u = 0 := hnone u u
  have hleib := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) (conn.leibniz u f u)
  rw [h1, h2] at hleib
  simp only [ContMDiffSection.coe_zero, Pi.zero_apply, ContMDiffSection.smul_apply,
    smul_zero, add_zero] at hleib
  have hu0 : toEuclid (u (0 : EuclideanSpace ℝ (Fin 2))) = b 0 :=
    tangent_triv0_symm 2 0 (b 0)
  have hderiv :
      (AnchoredBundle.ofLieAlgebroid
        (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))).anchorDeriv u f (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
    rw [AnchoredBundle.anchorDeriv_ofLieAlgebroid, LieAlgebroid.anchorDeriv_apply,
      LieAlgebroid.tangent_anchor_apply, mvfderiv_eq_fderiv]
    have hf : ⇑f = ⇑(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      ext x; rw [eucCoordFun_apply]; rfl
    rw [hf, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
    simp [show u 0 = b 0 from hu0, b]
  rw [hderiv, one_smul] at hleib
  exact b.ne_zero 0 (hu0 ▸ hleib.symm)

private lemma higherCourant_deg1_locality_ne_zero :
    higherCourantLocality 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := by
  intro hL
  let e₀ := eucStdVec 2 0
  let e₁ := eucStdVec 2 1
  let dx0 := mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
    (SmoothForm.ofFunction (eucCoordFun 2 0))
  let dx1 := mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
    (SmoothForm.ofFunction (eucCoordFun 2 1))
  let u := higherCourantInclVec (p := 1) (globalConstSection (tangent_triv0_baseSet 2) e₁)
  let v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      HigherCourantFiber (EuclideanSpace ℝ (Fin 2)) 1,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1⟯ :=
    higherCourantSectionEquiv.symm (0, SmoothForm.wedge dx0 dx1)
  have h0 := congrArg (fun L₀ : LocalityOp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (HigherCourantFiber (EuclideanSpace ℝ (Fin 2)) 1)
      (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1) ↦
    ((L₀ ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) 1).anchorCoboundary (eucCoordFun 2 1)) u v 0).2
      ![ofEuclid 0 e₀, ofEuclid 0 e₁])) hL
  have h0' :
      ((higherCourantLocality 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1
        ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) 1).anchorCoboundary (eucCoordFun 2 1)) u v 0).2
        ![ofEuclid 0 e₀, ofEuclid 0 e₁]) = 0 := by
    simpa only [LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
      Prod.snd_zero, ContinuousAlternatingMap.coe_zero] using h0
  rw [higherCourantLocality_apply, higherCourantSectionEquiv_symm_apply] at h0'
  have hcast :
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) ℝ q) (Nat.add_comm 1 1)
        (SmoothForm.wedge
          (pr1Star ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) 1).anchorCoboundary (eucCoordFun 2 1)))
          (higherCourantPairing u v))).1 0 ![ofEuclid 0 e₀, ofEuclid 0 e₁] =
      (SmoothForm.wedge
        (pr1Star ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) 1).anchorCoboundary (eucCoordFun 2 1)))
        (higherCourantPairing u v)).1 0 ![ofEuclid 0 e₀, ofEuclid 0 e₁] := rfl
  change (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) ℝ q) (Nat.add_comm 1 1)
        (SmoothForm.wedge
          (pr1Star ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) 1).anchorCoboundary (eucCoordFun 2 1)))
          (higherCourantPairing u v))).1 0 ![ofEuclid 0 e₀, ofEuclid 0 e₁] = 0 at h0'
  rw [hcast, pr1Star_anchorCoboundary, SmoothForm.wedge_apply_one_one] at h0'
  have hdx0 (z : EuclideanSpace ℝ (Fin 2)) : dx0.1 0 ![ofEuclid 0 z] = z.ofLp 0 := by
    rw [eucCoordFun_mextDeriv, NormedSpace.fromTangentSpace_apply]
  have hdx1 (z : EuclideanSpace ℝ (Fin 2)) : dx1.1 0 ![ofEuclid 0 z] = z.ofLp 1 := by
    rw [eucCoordFun_mextDeriv, NormedSpace.fromTangentSpace_apply]
  have hp (z : EuclideanSpace ℝ (Fin 2)) :
      (higherCourantPairing u v).1 0 ![ofEuclid 0 z] =
        e₁.ofLp 0 * z.ofLp 1 - z.ofLp 0 * e₁.ofLp 1 := by
    rw [higherCourantPairing_apply, SmoothForm.add_toRoughForm, Pi.add_apply]
    change ((higherCourantSectionEquiv v).2.interior (higherCourantSectionEquiv u).1).1 0
        ![ofEuclid 0 z] +
      ((higherCourantSectionEquiv u).2.interior (higherCourantSectionEquiv v).1).1 0
        ![ofEuclid 0 z] = _
    rw [SmoothForm.interior_apply, SmoothForm.interior_apply, higherCourantSectionEquiv_inclVec]
    have hvs : higherCourantSectionEquiv v = (0, SmoothForm.wedge dx0 dx1) :=
      LinearEquiv.apply_symm_apply _ _
    rw [hvs]
    have hvec : Matrix.vecCons
        ((globalConstSection (tangent_triv0_baseSet 2) e₁) 0) ![ofEuclid 0 z] =
        ![ofEuclid 0 e₁, ofEuclid 0 z] := by
      ext i; fin_cases i
      · rw [globalConstSection_apply, tangent_triv0_symm]
      · rfl
    have h0v :
        (0 : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) ℝ 2).1 0
          (Matrix.vecCons
            ((0 : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) :
                EuclideanSpace ℝ (Fin 2) → Type _)⟯) 0)
            ![ofEuclid 0 z]) = 0 := rfl
    conv_lhs =>
      arg 1
      rw [hvec, SmoothForm.wedge_apply_one_one, hdx0 e₁, hdx1 z, hdx0 z, hdx1 e₁]
    rw [h0v, add_zero]
  have he00 : e₀.ofLp 0 = 1 := by simp [e₀, eucStdVec_ofLp]
  have he01 : e₀.ofLp 1 = 0 := by simp [e₀, eucStdVec_ofLp]
  have he10 : e₁.ofLp 0 = 0 := by simp [e₁, eucStdVec_ofLp]
  have he11 : e₁.ofLp 1 = 1 := by simp [e₁, eucStdVec_ofLp]
  have hpe₀ := hp e₀
  have hpe₁ := hp e₁
  change dx1.1 0 ![ofEuclid 0 e₀] * (higherCourantPairing u v).1 0 ![ofEuclid 0 e₁] -
    dx1.1 0 ![ofEuclid 0 e₁] * (higherCourantPairing u v).1 0 ![ofEuclid 0 e₀] = 0 at h0'
  rw [hpe₁, hpe₀, hdx1 e₀, hdx1 e₁, he00, he01, he10, he11] at h0'
  norm_num at h0'

/-- Non-vacuity witness 2: nontrivial higher-Courant admissible connection in degree `p_paper = 2`
(`d = 2, p = 1`) satisfying repaired `pc5` (`higherCourant_isAdmissibleConn_iff`), with nonzero
anchor, nonzero locality, and nonzero connection. -/
theorem exists_nontrivial_higherCourant_admissible :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (HigherCourantFiber (EuclideanSpace ℝ (Fin 2)) 1)
        (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1))
      (B : LocalPreLeibnizAlgebroid A) (conn : A.LinearEConn),
      IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn ∧
      A.anchor ≠ 0 ∧ B.locality ≠ 0 ∧ ∃ u v, conn u v ≠ 0 := by
  refine ⟨higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
    higherCourantLocalPreLeibniz 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
    higherCourantFlatConn 2 1, ?_, ?_, ?_, ?_⟩
  · simpa only [isAdmissibleConn_iff, higherCourantLocalPreLeibniz_bracket,
      higherCourantLocalPreLeibniz_locality, ← higherCourantLeibniz_bracket] using
      higherCourantFlatConn_isAdmissible 2 1
  · intro ha
    let e₀ := eucStdVec 2 0
    let w := globalConstSection (higherCourant_triv0_baseSet 2 1) (e₀, 0)
    have h0 :
        (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) 1).anchorField w 0 = 0 := by
      rw [AnchoredBundle.anchorField_apply, ha]; rfl
    rw [higherCourantAnchored_anchorField, higherCourantSectionEquiv_apply_fst,
      globalConstSection_apply, higherCourant_triv0_symm] at h0
    exact eucStdVec_ne_zero 2 0 h0
  · rw [higherCourantLocalPreLeibniz_locality]
    exact higherCourant_deg1_locality_ne_zero
  · let e₀ := eucStdVec 2 0
    let u := globalConstSection (higherCourant_triv0_baseSet 2 1) (e₀, 0)
    let f := eucCoordFun 2 0
    refine ⟨u, f • u, ?_⟩
    intro hzero
    have hpt := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) hzero
    have hc0 : higherCourantFlatConn 2 1 u u = 0 :=
      higherCourantFlatConn_const_eq_zero 2 1 u (e₀, 0)
    rw [(higherCourantFlatConn 2 1).leibniz, hc0] at hpt
    simp only [ContMDiffSection.smul_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
      smul_zero, add_zero] at hpt
    have hderiv :
        (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) 1).anchorDeriv u f (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
      rw [eucCoordFun_anchorDeriv, higherCourantAnchored_anchorField,
        higherCourantSectionEquiv_apply_fst, globalConstSection_apply, higherCourant_triv0_symm,
        NormedSpace.fromTangentSpace_apply]
      simp [e₀, eucStdVec_ofLp]
    rw [hderiv, one_smul, globalConstSection_apply, higherCourant_triv0_symm] at hpt
    exact eucStdVec_ne_zero 2 0 (congrArg Prod.fst hpt)

/-- Non-vacuity witness 3: nontrivial `AntiCommutableAlmostLeibniz` on `𝕋¹(ℝ¹)` with
`A.anchor ≠ 0`, `locality ≠ 0`, and `∃ u v, conn u v ≠ 0`. -/
theorem exists_nontrivial_antiCommutable_nonzero_locality :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (HigherCourantFiber (EuclideanSpace ℝ (Fin 1)) 0)
        (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0))
      (AC : AntiCommutableAlmostLeibniz A),
      A.anchor ≠ 0 ∧ AC.locality ≠ 0 ∧ ∃ u v, AC.conn u v ≠ 0 := by
  let AC : AntiCommutableAlmostLeibniz
      (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0) :=
    ⟨(higherCourantLeibniz 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) 0).toAlmostLeibnizAlgebroid,
      higherCourantLocality 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0,
      higherCourantFlatConn 1 0,
      by simpa only [isAdmissibleConn_iff] using higherCourantFlatConn_isAdmissible 1 0⟩
  refine ⟨higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0,
    AC, ?_, ?_, ?_⟩
  · intro ha
    let e₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0
    let w := globalConstSection (higherCourant_triv0_baseSet 1 0) (e₀, 0)
    have h0 :
        (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)) 0).anchorField w 0 = 0 := by
      rw [AnchoredBundle.anchorField_apply, ha]; rfl
    rw [higherCourantAnchored_anchorField, higherCourantSectionEquiv_apply_fst,
      globalConstSection_apply, higherCourant_triv0_symm] at h0
    exact (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.ne_zero 0 h0
  · intro hL
    let e₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0
    let α₀ : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 1)) ℝ 0
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    let u := globalConstSection (higherCourant_triv0_baseSet 1 0) (e₀, 0)
    let v := globalConstSection (higherCourant_triv0_baseSet 1 0) (0, α₀)
    have hL' :
        higherCourantLocality 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0 = 0 :=
      hL
    have h0 := congrArg (fun (L₀ : LocalityOp 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (HigherCourantFiber (EuclideanSpace ℝ (Fin 1)) 0)
        (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0)) ↦
      (L₀ ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) 0).anchorCoboundary (eucCoordFun 1 0)) u v 0).2
        ![ofEuclid 0 e₀]) hL'
    have h0' :
        ((higherCourantLocality 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0
          ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1)) 0).anchorCoboundary (eucCoordFun 1 0)) u v 0).2
          ![ofEuclid 0 e₀]) = 0 := by
      simpa only [LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
        Prod.snd_zero, ContinuousAlternatingMap.coe_zero] using h0
    rw [higherCourantLocality_apply, higherCourantSectionEquiv_symm_apply] at h0'
    have hcast :
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1)) ℝ q) (Nat.add_comm 1 0)
          (SmoothForm.wedge
            (pr1Star ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
              (EuclideanSpace ℝ (Fin 1)) 0).anchorCoboundary (eucCoordFun 1 0)))
            (higherCourantPairing u v))).1 0 ![ofEuclid 0 e₀] =
        (SmoothForm.wedge
          (pr1Star ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1)) 0).anchorCoboundary (eucCoordFun 1 0)))
          (higherCourantPairing u v)).1 0 ![ofEuclid 0 e₀] := rfl
    change (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1)) ℝ q) (Nat.add_comm 1 0)
          (SmoothForm.wedge
            (pr1Star ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
              (EuclideanSpace ℝ (Fin 1)) 0).anchorCoboundary (eucCoordFun 1 0)))
            (higherCourantPairing u v))).1 0 ![ofEuclid 0 e₀] = 0 at h0'
    rw [hcast, pr1Star_anchorCoboundary, SmoothForm.wedge_apply_zero_right] at h0'
    have hd :
        (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 0
          (SmoothForm.ofFunction (eucCoordFun 1 0))).1 0 ![ofEuclid 0 e₀] = 1 := by
      rw [eucCoordFun_mextDeriv, NormedSpace.fromTangentSpace_apply]
      simp [e₀]
    have hp : (higherCourantPairing u v).1 (0 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
      have h0s : (0 : Fin 0 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            (0 : EuclideanSpace ℝ (Fin 1))) =
          fun j ↦ ofEuclid (0 : EuclideanSpace ℝ (Fin 1)) (Fin.elim0 j) := by
        ext j; exact Fin.elim0 j
      rw [h0s, hcPairing_eval_eq]
      dsimp only [u, v]
      simp only [globalConstSection_apply, higherCourant_triv0_symm]
      have h1 : Matrix.vecCons (0 : EuclideanSpace ℝ (Fin 1)) (fun j : Fin 0 ↦ Fin.elim0 j) =
          ![0] := by ext i; fin_cases i; rfl
      have h2 : Matrix.vecCons e₀ (fun j : Fin 0 ↦ Fin.elim0 j) = ![e₀] := by
        ext i; fin_cases i; rfl
      rw [h1, h2, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
      have h00 : (0 : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) ![0] = 0 := rfl
      have he00 : e₀.ofLp 0 = 1 := by simp [e₀]
      simp [he00, h00]
    rw [hd, hp, one_mul] at h0'
    exact one_ne_zero h0'
  · let e₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0
    let u := globalConstSection (higherCourant_triv0_baseSet 1 0) (e₀, 0)
    let f := eucCoordFun 1 0
    refine ⟨u, f • u, ?_⟩
    intro hzero
    have hpt := congrArg (· (0 : EuclideanSpace ℝ (Fin 1))) hzero
    have hc0 : AC.conn u u = 0 := higherCourantFlatConn_const_eq_zero 1 0 u (e₀, 0)
    rw [AC.conn.leibniz, hc0] at hpt
    simp only [ContMDiffSection.smul_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
      smul_zero, add_zero] at hpt
    have hderiv :
        (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)) 0).anchorDeriv u f (0 : EuclideanSpace ℝ (Fin 1)) = 1 := by
      rw [eucCoordFun_anchorDeriv, higherCourantAnchored_anchorField,
        higherCourantSectionEquiv_apply_fst, globalConstSection_apply, higherCourant_triv0_symm,
        NormedSpace.fromTangentSpace_apply]
      simp [e₀]
    rw [hderiv, one_smul, globalConstSection_apply, higherCourant_triv0_symm] at hpt
    exact (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.ne_zero 0 (congrArg Prod.fst hpt)

end Witnesses

end Papers.arxiv_2108_10199

