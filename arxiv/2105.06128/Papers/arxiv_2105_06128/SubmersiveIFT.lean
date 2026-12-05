module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Ardakov, Peter Schneider, "The
   Bernstein center in natural characteristic", arXiv:2105.06128,
   https://arxiv.org/abs/2105.06128. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import TauCeti.Topology.Algebra.PointTopology.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Implicit Function Theorem Charts on Submersive Presentations

Given a submersive presentation `P` of an `F`-algebra `B` over a complete nontrivially normed
field `F` and an `F`-point `x₀ : B →ₐ[F] F`, this module constructs a local Inverse Function
Theorem chart around `x₀` and proves nonvanishing of nonzero polynomials in the free chart
coordinates on arbitrary open neighbourhoods of `x₀`.

## Main declarations

* `Papers.«arxiv-2105.06128».liftOfPresentation`: lifts a zero-locus vector `v : κ → F` of a
  presentation `P` to an `F`-algebra homomorphism `B →ₐ[F] F`.
* `Papers.«arxiv-2105.06128».exists_chart_lift_in_open`: nonvanishing of a nonzero polynomial in
  the free chart coordinates on an open neighbourhood of `x₀`.

## Source correspondence

* `main.tex`:
  * Section 6, `prop:density` local chart step (`exists_chart_lift_in_open`).

## Formalization notes

None.
-/

public section

open Topology
open scoped TauCeti.PointTopology

universe u

namespace Papers.arxiv_2105_06128

section SubmersiveIFT

variable {F : Type u} [NontriviallyNormedField F]

/-- The formal gradient linear map of a multivariate polynomial `p` at `v : κ → F`. -/
private noncomputable def pderivLinear {κ : Type*} [Fintype κ]
    (p : MvPolynomial κ F) (v : κ → F) : (κ → F) →L[F] F :=
  ∑ i : κ, (MvPolynomial.aeval v (MvPolynomial.pderiv i p)) • ContinuousLinearMap.proj i

private lemma pderivLinear_apply {κ : Type*} [Fintype κ]
    (p : MvPolynomial κ F) (v w : κ → F) :
    pderivLinear p v w = ∑ i : κ, MvPolynomial.aeval v (MvPolynomial.pderiv i p) * w i := by
  simp [pderivLinear, smul_eq_mul]

/-- Evaluation of a multivariate polynomial over a normed field is strictly differentiable at
every point, with derivative given by its formal partial derivatives. -/
private lemma hasStrictFDerivAt_aeval {κ : Type*} [Fintype κ]
    (p : MvPolynomial κ F) (v : κ → F) :
    HasStrictFDerivAt (fun w : κ → F ↦ MvPolynomial.aeval w p) (pderivLinear p v) v := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : pderivLinear (MvPolynomial.C a) v = 0 := by
      ext w
      simp [pderivLinear_apply]
    simpa [h0] using hasStrictFDerivAt_const (MvPolynomial.aeval (R := F) (S₁ := F) v
      (MvPolynomial.C a)) v
  | add p q hp hq =>
    have hsum : pderivLinear (p + q) v = pderivLinear p v + pderivLinear q v := by
      ext w
      simp [pderivLinear_apply, map_add, add_mul, Finset.sum_add_distrib]
    have hadd := hp.add hq
    rw [hsum]
    convert hadd using 1
    ext x
    exact map_add (MvPolynomial.aeval x) p q
  | mul_X p j hp =>
    have hmul : pderivLinear (p * MvPolynomial.X j) v =
        (MvPolynomial.aeval v p) • ContinuousLinearMap.proj (R := F) j +
          (v j) • pderivLinear p v := by
      ext w
      simp only [pderivLinear_apply, MvPolynomial.pderiv_mul, map_add, map_mul,
        MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have h1 : ∑ x : κ, MvPolynomial.aeval v p *
            MvPolynomial.aeval v (MvPolynomial.pderiv x (MvPolynomial.X j : MvPolynomial κ F)) *
              w x =
          MvPolynomial.aeval v p * w j := by
        rw [Finset.sum_eq_single j]
        · simp [MvPolynomial.pderiv_X]
        · intro x _ hxj
          simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hxj.symm]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      have h2 : ∑ x : κ, MvPolynomial.aeval v (MvPolynomial.pderiv x p) * v j * w x =
          v j * ∑ x : κ, MvPolynomial.aeval v (MvPolynomial.pderiv x p) * w x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h1, h2, add_comm]
    have hX := (ContinuousLinearMap.proj (R := F) (φ := fun _ : κ ↦ F) j).hasStrictFDerivAt
      (x := v)
    have hpm := hp.mul hX
    have heq : (fun w : κ → F ↦ MvPolynomial.aeval w (p * MvPolynomial.X j)) =
        fun w : κ → F ↦ MvPolynomial.aeval w p * w j := by
      ext w
      simp
    rw [heq, hmul]
    exact hpm.congr_fderiv (by simp)

/-- Lift an `F`-algebra homomorphism out of a presented algebra `B` from a zero-locus vector
`v : κ → F` of the presentation relations. -/
@[expose] noncomputable def liftOfPresentation {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} (P : Algebra.Presentation F B κ σ) (v : κ → F)
    (hv : ∀ s : σ, MvPolynomial.aeval v (P.relation s) = 0) : B →ₐ[F] F :=
  let φ : P.Quotient →+* F := Ideal.Quotient.lift P.ker (MvPolynomial.aeval v).toRingHom (by
    intro q hq
    rw [← P.span_range_relation_eq_ker] at hq
    refine Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval v q = 0)
      ?_ (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, zero_add])
      (fun r _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hq
    rintro _ ⟨s, rfl⟩
    exact hv s)
  let ψ : B →+* F := φ.comp (P.quotientEquiv.restrictScalars F).symm.toRingHom
  { toRingHom := ψ
    commutes' := fun r ↦ by
      change φ (P.quotientEquiv.symm (algebraMap F B r)) = r
      have hq : P.quotientEquiv.symm (algebraMap F B r) =
          Ideal.Quotient.mk P.ker (MvPolynomial.C r) := by
        apply P.quotientEquiv.injective
        simp [Algebra.Presentation.quotientEquiv_mk, Algebra.Generators.algebraMap_eq]
      rw [hq]
      simp [φ] }

lemma liftOfPresentation_apply_eq {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} (P : Algebra.Presentation F B κ σ) (v : κ → F)
    (hv : ∀ s : σ, MvPolynomial.aeval v (P.relation s) = 0) (b : B) :
    liftOfPresentation P v hv b = MvPolynomial.aeval v (P.σ b) := by
  have hq : P.quotientEquiv.symm b = Ideal.Quotient.mk P.ker (P.σ b) := by
    apply P.quotientEquiv.injective
    simp [Algebra.Presentation.quotientEquiv_mk]
  simp [liftOfPresentation, hq]

lemma liftOfPresentation_val {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} (P : Algebra.Presentation F B κ σ) (v : κ → F)
    (hv : ∀ s : σ, MvPolynomial.aeval v (P.relation s) = 0) (i : κ) :
    liftOfPresentation P v hv (P.val i) = v i := by
  rw [liftOfPresentation_apply_eq]
  have hq : P.quotientEquiv.symm (P.val i) = Ideal.Quotient.mk P.ker (MvPolynomial.X i) := by
    apply P.quotientEquiv.injective
    simp [Algebra.Presentation.quotientEquiv_mk, P.algebraMap_apply]
  have hp : P.σ (P.val i) - MvPolynomial.X i ∈ P.ker := by
    rw [← Ideal.Quotient.eq]
    apply P.quotientEquiv.injective
    simp [Algebra.Presentation.quotientEquiv_mk, P.algebraMap_apply]
  have h0 : MvPolynomial.aeval v (P.σ (P.val i) - MvPolynomial.X i) = 0 := by
    rw [← P.span_range_relation_eq_ker] at hp
    refine Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval v q = 0)
      ?_ (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, zero_add])
      (fun r _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
    rintro _ ⟨s, rfl⟩
    exact hv s
  rw [map_sub, sub_eq_zero, MvPolynomial.aeval_X] at h0
  exact h0

/-- Inverse Function Theorem chart data at an `F`-point `x₀ : B →ₐ[F] F` of a submersive
presentation `P` of `B` over `F`. -/
private structure SubmersiveIFTChart {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (P : Algebra.SubmersivePresentation F B κ σ) (x₀ : B →ₐ[F] F) where
  homeo : OpenPartialHomeomorph
    ((σ → F) × ({j : κ // j ∉ Set.range P.map} → F))
    ((σ → F) × ({j : κ // j ∉ Set.range P.map} → F))
  derivEquiv :
    ((σ → F) × ({j : κ // j ∉ Set.range P.map} → F)) ≃L[F]
      ((σ → F) × ({j : κ // j ∉ Set.range P.map} → F))
  y₀ : σ → F
  t₀ : {j : κ // j ∉ Set.range P.map} → F
  y₀_eq : ∀ s, y₀ s = x₀ (P.val (P.map s))
  t₀_eq : ∀ u, t₀ u = x₀ (P.val u.1)
  hasStrictFDerivAt_symm : HasStrictFDerivAt homeo.symm (derivEquiv.symm : _ →L[F] _) (0, 0)
  pt_mem_source : (y₀, 0) ∈ homeo.source
  zero_mem_target : (0, 0) ∈ homeo.target
  symm_zero : homeo.symm (0, 0) = (y₀, 0)
  homeo_snd : ∀ p, (homeo p).2 = p.2
  homeo_fst : ∀ p, (homeo p).1 = fun s ↦ MvPolynomial.aeval
    (fun i ↦ if h : i ∈ Set.range P.map then
      p.1 ((Equiv.ofInjective P.map P.map_inj).symm ⟨i, h⟩)
      else t₀ ⟨i, h⟩ + p.2 ⟨i, h⟩) (P.relation s)

private noncomputable def SubmersiveIFTChart.combine {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [DecidableEq κ] [Fintype σ]
    (P : Algebra.SubmersivePresentation F B κ σ)
    (y : σ → F) (t : {j : κ // j ∉ Set.range P.map} → F) : κ → F :=
  fun i ↦ if h : i ∈ Set.range P.map then
    y ((Equiv.ofInjective P.map P.map_inj).symm ⟨i, h⟩) else t ⟨i, h⟩

private lemma SubmersiveIFTChart.combine_map {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [DecidableEq κ] [Fintype σ]
    (P : Algebra.SubmersivePresentation F B κ σ)
    (y : σ → F) (t : {j : κ // j ∉ Set.range P.map} → F) (s : σ) :
    SubmersiveIFTChart.combine P y t (P.map s) = y s := by
  simp only [combine, Set.mem_range, exists_apply_eq_apply, ↓reduceDIte]
  congr 1
  exact (Equiv.ofInjective P.map P.map_inj).symm_apply_apply s

private lemma SubmersiveIFTChart.combine_compl {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [DecidableEq κ] [Fintype σ]
    (P : Algebra.SubmersivePresentation F B κ σ)
    (y : σ → F) (t : {j : κ // j ∉ Set.range P.map} → F)
    (u : {j : κ // j ∉ Set.range P.map}) :
    SubmersiveIFTChart.combine P y t u.1 = t u := by
  simp [combine, u.2]

private noncomputable def buildSubmersiveIFTChart [CompleteSpace F]
    {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (P : Algebra.SubmersivePresentation F B κ σ) (x₀ : B →ₐ[F] F) :
    SubmersiveIFTChart P x₀ := by
  let τ := {j : κ // j ∉ Set.range P.map}
  let y₀ : σ → F := fun s ↦ x₀ (P.val (P.map s))
  let t₀ : τ → F := fun u ↦ x₀ (P.val u.1)
  let eσ := Equiv.ofInjective P.map P.map_inj
  let combineCLM : (σ → F) × (τ → F) →L[F] (κ → F) :=
    ContinuousLinearMap.pi fun i ↦
      if h : i ∈ Set.range P.map then
        (ContinuousLinearMap.proj (R := F) (eσ.symm ⟨i, h⟩)).comp
          (ContinuousLinearMap.fst F (σ → F) (τ → F))
      else
        (ContinuousLinearMap.proj (R := F) ⟨i, h⟩).comp
          (ContinuousLinearMap.snd F (σ → F) (τ → F))
  have hcombine_eq (y : σ → F) (t : τ → F) :
      combineCLM (y, t) = SubmersiveIFTChart.combine P y t := by
    ext i
    dsimp [combineCLM, SubmersiveIFTChart.combine]
    split_ifs <;> rfl
  let v₀ : κ → F := fun i ↦ x₀ (P.val i)
  have hv₀_eq : combineCLM (y₀, t₀) = v₀ := by
    rw [hcombine_eq]
    ext i
    by_cases h : i ∈ Set.range P.map
    · obtain ⟨s, rfl⟩ := h
      rw [SubmersiveIFTChart.combine_map]
    · simp [SubmersiveIFTChart.combine, h, t₀, v₀]
  let Φ : (σ → F) × (τ → F) → (σ → F) := fun p s ↦
    MvPolynomial.aeval (combineCLM (p.1, t₀ + p.2)) (P.relation s)
  let Ψ : (σ → F) × (τ → F) → (σ → F) × (τ → F) := fun p ↦ (Φ p, p.2)
  let DΦ : (σ → F) × (τ → F) →L[F] (σ → F) :=
    ContinuousLinearMap.pi fun s ↦ (pderivLinear (P.relation s) v₀).comp combineCLM
  have hΦ : HasStrictFDerivAt Φ DΦ (y₀, 0) := by
    rw [hasStrictFDerivAt_pi']
    intro s
    have hinner : HasStrictFDerivAt (fun p : (σ → F) × (τ → F) ↦ combineCLM (p.1, t₀ + p.2))
        combineCLM (y₀, 0) := by
      have harg : HasStrictFDerivAt (fun p : (σ → F) × (τ → F) ↦ (p.1, t₀ + p.2))
          (ContinuousLinearMap.id F ((σ → F) × (τ → F))) (y₀, 0) := by
        have hfst : HasStrictFDerivAt (fun p : (σ → F) × (τ → F) ↦ p.1)
            (ContinuousLinearMap.fst F (σ → F) (τ → F)) (y₀, 0) :=
          (ContinuousLinearMap.fst F (σ → F) (τ → F)).hasStrictFDerivAt
        have hsnd : HasStrictFDerivAt (fun p : (σ → F) × (τ → F) ↦ t₀ + p.2)
            (ContinuousLinearMap.snd F (σ → F) (τ → F)) (y₀, 0) := by
          convert (hasStrictFDerivAt_const t₀ (y₀, 0)).add
            (ContinuousLinearMap.snd F (σ → F) (τ → F)).hasStrictFDerivAt using 1
          · rfl
          · rw [zero_add]
        exact hfst.prodMk hsnd
      simpa using combineCLM.hasStrictFDerivAt.comp (y₀, 0) harg
    have heval : HasStrictFDerivAt (fun w : κ → F ↦ MvPolynomial.aeval w (P.relation s))
        (pderivLinear (P.relation s) v₀) (combineCLM (y₀, t₀ + 0)) := by
      rw [add_zero, hv₀_eq]
      exact hasStrictFDerivAt_aeval (P.relation s) v₀
    have hcomp := heval.comp (y₀, 0) hinner
    simpa [Φ, DΦ, combineCLM] using hcomp
  let DΨ : (σ → F) × (τ → F) →L[F] (σ → F) × (τ → F) :=
    DΦ.prod (ContinuousLinearMap.snd F (σ → F) (τ → F))
  have hΨ : HasStrictFDerivAt Ψ DΨ (y₀, 0) :=
    hΦ.prodMk (ContinuousLinearMap.snd F (σ → F) (τ → F)).hasStrictFDerivAt
  let J : (σ → F) →L[F] (σ → F) := DΦ.comp (ContinuousLinearMap.inl F (σ → F) (τ → F))
  let K : (τ → F) →L[F] (σ → F) := DΦ.comp (ContinuousLinearMap.inr F (σ → F) (τ → F))
  let M : Matrix σ σ F := Matrix.of fun s j ↦
    x₀ (MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map j) (P.relation s)))
  have hM_det : IsUnit M.det := by
    let ψ : P.Ring →+* F := x₀.toRingHom.comp (algebraMap P.Ring B)
    have hMt : M.transpose = ψ.mapMatrix P.jacobiMatrix := by
      ext j s
      simp [M, ψ, Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
        Algebra.Generators.algebraMap_eq]
    have hdet : M.det = x₀ P.jacobian := by
      rw [← Matrix.det_transpose, hMt, ← RingHom.map_det,
        Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
      rfl
    rw [hdet]
    exact P.jacobian_isUnit.map x₀
  let Minv : Matrix σ σ F := M⁻¹
  have hM_mul : M * Minv = 1 := Matrix.mul_nonsing_inv M hM_det
  have hMinv_mul : Minv * M = 1 := Matrix.nonsing_inv_mul M hM_det
  have hJ_eq (dy : σ → F) (s : σ) : J dy s = M.mulVec dy s := by
    have h0 : combineCLM (dy, 0) = SubmersiveIFTChart.combine P dy 0 := hcombine_eq dy 0
    simp only [J, DΦ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.pi_apply, pderivLinear_apply, h0]
    have hsum : ∑ i : κ, MvPolynomial.aeval v₀ (MvPolynomial.pderiv i (P.relation s)) *
          SubmersiveIFTChart.combine P dy 0 i =
        ∑ j : σ, MvPolynomial.aeval v₀ (MvPolynomial.pderiv (P.map j) (P.relation s)) * dy j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range P.map)]
      have hzero : ∑ i ∈ Finset.univ.filter (· ∉ Set.range P.map),
          MvPolynomial.aeval v₀ (MvPolynomial.pderiv i (P.relation s)) *
            SubmersiveIFTChart.combine P dy 0 i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : i ∉ Set.range P.map := (Finset.mem_filter.mp hi).2
        simp [SubmersiveIFTChart.combine, hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun j _ ↦ P.map j) (fun j _ ↦ by simp)
        (fun j₁ _ j₂ _ h ↦ P.map_inj h)
        (fun i hi ↦ by
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨j, Finset.mem_univ _, hj⟩)
        (fun j _ ↦ by rw [SubmersiveIFTChart.combine_map]) |>.symm
    rw [hsum]
    have hcompat (p : P.Ring) : MvPolynomial.aeval v₀ p = x₀ (MvPolynomial.aeval P.val p) := by
      induction p using MvPolynomial.induction_on with
      | C a => simp [AlgHom.commutes]
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, ha, MvPolynomial.aeval_X]
        rfl
    simp only [M, Matrix.mulVec, dotProduct, hcompat, Matrix.of_apply]
  let Jinv : (σ → F) →L[F] (σ → F) :=
    ContinuousLinearMap.pi fun s ↦ ∑ j : σ, (Minv s j) • ContinuousLinearMap.proj j
  have hJinv_left (dy : σ → F) : Jinv (J dy) = dy := by
    ext s
    have hJ : J dy = M.mulVec dy := funext (hJ_eq dy)
    have hJinv (w : σ → F) : Jinv w = Minv.mulVec w := by
      ext i; simp [Jinv, Matrix.mulVec, dotProduct, smul_eq_mul]
    rw [hJinv, hJ, Matrix.mulVec_mulVec, hMinv_mul, Matrix.one_mulVec]
  have hJinv_right (w : σ → F) : J (Jinv w) = w := by
    ext s
    have hJ : J (Jinv w) = M.mulVec (Jinv w) := funext (hJ_eq (Jinv w))
    have hJinv (u : σ → F) : Jinv u = Minv.mulVec u := by
      ext i; simp [Jinv, Matrix.mulVec, dotProduct, smul_eq_mul]
    rw [hJ, hJinv, Matrix.mulVec_mulVec, hM_mul, Matrix.one_mulVec]
  let DΨ_equiv : ((σ → F) × (τ → F)) ≃L[F] ((σ → F) × (τ → F)) :=
    { toLinearEquiv :=
        { toFun := DΨ
          invFun := fun q ↦ (Jinv (q.1 - K q.2), q.2)
          map_add' := DΨ.map_add
          map_smul' := DΨ.map_smul
          left_inv := fun ⟨dy, dt⟩ ↦ by
            have hDΨ : DΦ (dy, dt) = J dy + K dt := by
              rw [show (dy, dt) = (dy, 0) + (0, dt) by simp, map_add]
              rfl
            ext
            · simp [DΨ, hDΨ, hJinv_left]
            · simp [DΨ]
          right_inv := fun ⟨u, v⟩ ↦ by
            have hDΨ (a : σ → F) (b : τ → F) : DΦ (a, b) = J a + K b := by
              rw [show (a, b) = (a, 0) + (0, b) by simp, map_add]
              rfl
            ext
            · simp [DΨ, hDΨ, hJinv_right]
            · simp [DΨ] }
      continuous_toFun := DΨ.continuous
      continuous_invFun :=
        (Jinv.continuous.comp (continuous_fst.sub (K.continuous.comp continuous_snd))).prodMk
          continuous_snd }
  have hΨ' : HasStrictFDerivAt Ψ (DΨ_equiv : _ →L[F] _) (y₀, 0) := hΨ
  let H := hΨ'.toOpenPartialHomeomorph Ψ
  have hΨ_pt : Ψ (y₀, 0) = (0, 0) := by
    have hcompat (p : P.Ring) : MvPolynomial.aeval v₀ p = x₀ (MvPolynomial.aeval P.val p) := by
      induction p using MvPolynomial.induction_on with
      | C a => simp [AlgHom.commutes]
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, ha, MvPolynomial.aeval_X]
        rfl
    ext s
    · have hrel := congrArg x₀ (P.aeval_val_relation s)
      simp only [map_zero] at hrel
      change MvPolynomial.aeval (combineCLM (y₀, t₀ + 0)) (P.relation s) = 0
      rw [add_zero, hv₀_eq, hcompat, hrel]
    · rfl
  refine ⟨H, DΨ_equiv, y₀, t₀, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hΨ_pt]
    convert hΨ'.to_localInverse
    dsimp [H]
    rfl
  · exact hΨ'.mem_toOpenPartialHomeomorph_source
  · rw [← hΨ_pt]
    exact hΨ'.image_mem_toOpenPartialHomeomorph_target
  · rw [← hΨ_pt]
    exact hΨ'.localInverse_apply_image
  · intro p
    rfl
  · intro p
    ext s
    simp only [H, Ψ, Φ, hcombine_eq]
    rfl

private lemma SubmersiveIFTChart.eval_rel_eq_zero {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {P : Algebra.SubmersivePresentation F B κ σ} {x₀ : B →ₐ[F] F}
    (D : SubmersiveIFTChart P x₀) {t : {j : κ // j ∉ Set.range P.map} → F}
    (ht : (0, t) ∈ D.homeo.target) (s : σ) :
    MvPolynomial.aeval (SubmersiveIFTChart.combine P (D.homeo.symm (0, t)).1 (D.t₀ + t))
      (P.relation s) = 0 := by
  have hright := D.homeo.right_inv ht
  have hfst := congrArg Prod.fst hright
  have hsnd := congrArg Prod.snd hright
  have hsnd' : (D.homeo.symm (0, t)).2 = t := by
    simpa [D.homeo_snd] using hsnd
  have hfst' := congrFun hfst s
  rw [D.homeo_fst, hsnd'] at hfst'
  convert hfst' using 2
  ext i
  simp [SubmersiveIFTChart.combine]

private noncomputable def SubmersiveIFTChart.lift {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {P : Algebra.SubmersivePresentation F B κ σ} {x₀ : B →ₐ[F] F}
    (D : SubmersiveIFTChart P x₀) {t : {j : κ // j ∉ Set.range P.map} → F}
    (ht : (0, t) ∈ D.homeo.target) : B →ₐ[F] F :=
  liftOfPresentation P.toPresentation
    (SubmersiveIFTChart.combine P (D.homeo.symm (0, t)).1 (D.t₀ + t))
    (D.eval_rel_eq_zero ht)

private lemma SubmersiveIFTChart.lift_zero {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {P : Algebra.SubmersivePresentation F B κ σ} {x₀ : B →ₐ[F] F}
    (D : SubmersiveIFTChart P x₀) :
    D.lift D.zero_mem_target = x₀ := by
  apply AlgHom.ext
  intro b
  rw [SubmersiveIFTChart.lift, liftOfPresentation_apply_eq]
  have hvec : SubmersiveIFTChart.combine P (D.homeo.symm (0, 0)).1 (D.t₀ + 0) =
      fun i ↦ x₀ (P.val i) := by
    rw [D.symm_zero, add_zero]
    ext i
    by_cases h : i ∈ Set.range P.map
    · obtain ⟨s, rfl⟩ := h
      rw [SubmersiveIFTChart.combine_map]
      exact D.y₀_eq s
    · simp [SubmersiveIFTChart.combine, h, D.t₀_eq]
  rw [hvec]
  have hcompat (p : P.Ring) : MvPolynomial.aeval (fun i ↦ x₀ (P.val i)) p =
      x₀ (MvPolynomial.aeval P.val p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [AlgHom.commutes]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha => simp only [map_mul, ha, MvPolynomial.aeval_X]
  rw [hcompat, P.aeval_val_σ]

private lemma SubmersiveIFTChart.lift_val_compl {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {P : Algebra.SubmersivePresentation F B κ σ} {x₀ : B →ₐ[F] F}
    (D : SubmersiveIFTChart P x₀) {t : {j : κ // j ∉ Set.range P.map} → F}
    (ht : (0, t) ∈ D.homeo.target) (u : {j : κ // j ∉ Set.range P.map}) :
    D.lift ht (P.val u.1) = D.t₀ u + t u := by
  rw [SubmersiveIFTChart.lift, liftOfPresentation_val, SubmersiveIFTChart.combine_compl]
  rfl

private noncomputable def SubmersiveIFTChart.liftTotal {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {P : Algebra.SubmersivePresentation F B κ σ} {x₀ : B →ₐ[F] F}
    (D : SubmersiveIFTChart P x₀) (t : {j : κ // j ∉ Set.range P.map} → F) : B →ₐ[F] F := by
  classical
  exact if ht : (0, t) ∈ D.homeo.target then D.lift ht else x₀

private lemma SubmersiveIFTChart.liftTotal_eq_lift {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {P : Algebra.SubmersivePresentation F B κ σ} {x₀ : B →ₐ[F] F}
    (D : SubmersiveIFTChart P x₀) {t : {j : κ // j ∉ Set.range P.map} → F}
    (ht : (0, t) ∈ D.homeo.target) :
    D.liftTotal t = D.lift ht := by
  unfold SubmersiveIFTChart.liftTotal
  split_ifs
  rfl

private lemma SubmersiveIFTChart.liftTotal_zero {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {P : Algebra.SubmersivePresentation F B κ σ} {x₀ : B →ₐ[F] F}
    (D : SubmersiveIFTChart P x₀) :
    D.liftTotal 0 = x₀ :=
  (D.liftTotal_eq_lift D.zero_mem_target).trans D.lift_zero

private lemma SubmersiveIFTChart.continuousAt_liftTotal {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {P : Algebra.SubmersivePresentation F B κ σ} {x₀ : B →ₐ[F] F}
    (D : SubmersiveIFTChart P x₀) :
    ContinuousAt D.liftTotal 0 := by
  classical
  let U : Set ({j : κ // j ∉ Set.range P.map} → F) := {t | (0, t) ∈ D.homeo.target}
  have hU_open : IsOpen U := D.homeo.open_target.preimage (continuous_const.prodMk continuous_id)
  have h0U : (0 : {j : κ // j ∉ Set.range P.map} → F) ∈ U := D.zero_mem_target
  have hcontU : Continuous (fun t : U ↦ D.lift t.2) := by
    rw [TauCeti.PointTopology.continuous_iff]
    intro b
    have hsymm : Continuous (fun t : U ↦ D.homeo.symm (0, t.1)) :=
      D.homeo.continuousOn_symm.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun t ↦ t.2)
    have hcomb : Continuous (fun t : U ↦ SubmersiveIFTChart.combine P
        (D.homeo.symm (0, t.1)).1 (D.t₀ + t.1)) := by
      rw [continuous_pi_iff]
      intro i
      dsimp [SubmersiveIFTChart.combine]
      split_ifs
      · exact (continuous_apply _).comp (continuous_fst.comp hsymm)
      · exact (continuous_apply _).comp (continuous_const.add continuous_subtype_val)
    have heval : Continuous (fun t : U ↦ MvPolynomial.aeval (SubmersiveIFTChart.combine P
        (D.homeo.symm (0, t.1)).1 (D.t₀ + t.1)) (P.σ b)) :=
      (MvPolynomial.continuous_aeval (P.σ b)).comp hcomb
    simpa [SubmersiveIFTChart.lift, liftOfPresentation_apply_eq] using heval
  have hcontOn : ContinuousOn (fun t : {j : κ // j ∉ Set.range P.map} → F ↦
      if ht : t ∈ U then D.lift ht else x₀) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcontU.congr fun t ↦ ?_
    simp [t.2]
  have hcatU : ContinuousAt (fun t : {j : κ // j ∉ Set.range P.map} → F ↦
      if ht : t ∈ U then D.lift ht else x₀) 0 :=
    hcontOn.continuousAt (hU_open.mem_nhds h0U)
  refine hcatU.congr ?_
  filter_upwards [hU_open.mem_nhds h0U] with t ht
  split_ifs
  exact (D.liftTotal_eq_lift ht).symm

/-- Given a submersive presentation `P` of `B` over a complete nontrivially normed field `F`,
an open set `W' ⊆ (B →ₐ[F] F)` containing `x₀'`, and a nonzero polynomial `c₀` in the
complementary variables `τ`, there exists `y' ∈ W'` at which `c₀` evaluates to a nonzero element
of `F`. -/
lemma exists_chart_lift_in_open [CompleteSpace F]
    {B : Type u} [CommRing B] [Algebra F B]
    {κ σ : Type} [Finite κ] [Finite σ]
    (P : Algebra.SubmersivePresentation F B κ σ) (x₀' : B →ₐ[F] F)
    {W' : Set (B →ₐ[F] F)} (hW'_open : IsOpen W') (hx₀'_W' : x₀' ∈ W')
    {c₀ : MvPolynomial {k : κ // k ∉ Set.range P.map} F} (hc₀_ne : c₀ ≠ 0) :
    ∃ y' ∈ W',
      y' (MvPolynomial.aeval (fun u : {k : κ // k ∉ Set.range P.map} ↦ P.val u.1) c₀) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite σ
  let τ := {k : κ // k ∉ Set.range P.map}
  let D := buildSubmersiveIFTChart P x₀'
  have hcat : ContinuousAt D.liftTotal 0 := D.continuousAt_liftTotal
  have hW'_nhds : W' ∈ 𝓝 (D.liftTotal 0) := by
    rw [D.liftTotal_zero]
    exact hW'_open.mem_nhds hx₀'_W'
  have hpre : D.liftTotal ⁻¹' W' ∈ 𝓝 (0 : τ → F) := hcat.preimage_mem_nhds hW'_nhds
  let U_ift : Set (τ → F) := {t | (0, t) ∈ D.homeo.target}
  have hU_open : IsOpen U_ift :=
    D.homeo.open_target.preimage (continuous_const.prodMk continuous_id)
  have hU_mem : U_ift ∈ 𝓝 (0 : τ → F) := hU_open.mem_nhds D.zero_mem_target
  obtain ⟨V, hV_sub, hV_open, h0V⟩ := mem_nhds_iff.mp (Filter.inter_mem hpre hU_mem)
  let c₀_shift : MvPolynomial τ F :=
    MvPolynomial.aeval (fun u : τ ↦ MvPolynomial.C (D.t₀ u) + MvPolynomial.X u) c₀
  have hc₀_shift_ne : c₀_shift ≠ 0 := by
    intro h0
    apply hc₀_ne
    let back : MvPolynomial τ F →ₐ[F] MvPolynomial τ F :=
      MvPolynomial.aeval (fun u : τ ↦ MvPolynomial.X u - MvPolynomial.C (D.t₀ u))
    have hback := congrArg back h0
    simp only [c₀_shift, map_zero] at hback
    have hid : back.comp (MvPolynomial.aeval (fun u : τ ↦
        MvPolynomial.C (D.t₀ u) + MvPolynomial.X u)) = AlgHom.id F (MvPolynomial τ F) := by
      apply MvPolynomial.algHom_ext
      intro u
      simp [back]
    have hback' : (back.comp (MvPolynomial.aeval (fun u : τ ↦
        MvPolynomial.C (D.t₀ u) + MvPolynomial.X u))) c₀ = 0 := hback
    rwa [hid] at hback'
  have hex_eval : ∃ t ∈ V, MvPolynomial.aeval t c₀_shift ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := (⟨0, h0V⟩ : V.Nonempty)
    have hmem : V ∈ 𝓝 t₀ := hV_open.mem_nhds ht₀
    rw [nhds_pi, Filter.mem_pi] at hmem
    obtain ⟨I, _, S, hSnhds, hSsub⟩ := hmem
    have hSinf (u : τ) : (S u).Infinite := by
      obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.mp (hSnhds u)
      obtain ⟨a, ha0, ha1⟩ := NormedField.exists_norm_lt_one F
      obtain ⟨w, hw0, hwr⟩ := NormedField.exists_norm_lt F hrpos
      have hinj : Function.Injective (fun k : ℕ ↦ t₀ u + w * a ^ k) := by
        intro m n hmn
        have hsub : w * a ^ m = w * a ^ n := add_left_cancel hmn
        have hnorm := congrArg norm hsub
        simp only [norm_mul, norm_pow] at hnorm
        have ha_pow := mul_left_cancel₀ hw0.ne' hnorm
        exact (pow_right_strictAnti₀ ha0 ha1).injective ha_pow
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨k, rfl⟩
      apply hrball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow]
      calc ‖w‖ * ‖a‖ ^ k ≤ ‖w‖ * 1 := by
            gcongr
            exact pow_le_one₀ (norm_nonneg a) ha1.le
        _ = ‖w‖ := mul_one _
        _ < r := hwr
    let e : τ ≃ Fin (Fintype.card τ) := Fintype.equivFin τ
    let p := MvPolynomial.rename e c₀_shift
    have hp : p ≠ 0 := by
      intro hp0
      apply hc₀_shift_ne
      exact (MvPolynomial.renameEquiv F e).injective (by simpa [p] using hp0)
    have hpi : ∀ {n : ℕ} (S' : Fin n → Set F) (_ : ∀ i, (S' i).Infinite)
        (q : MvPolynomial (Fin n) F), q ≠ 0 →
          ∃ t ∈ Set.pi Set.univ S', MvPolynomial.aeval t q ≠ 0 := by
      intro n
      induction n with
      | zero =>
        intro S' _ q hq
        refine ⟨Fin.elim0, fun i _ ↦ Fin.elim0 i, ?_⟩
        intro hz
        apply hq
        have hcard : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.eq_C_of_isEmpty q
        rw [hcard] at hz ⊢
        simpa using hz
      | succ n ih =>
        intro S' hS' q hq
        let q1 := MvPolynomial.finSuccEquiv F n q
        have hq1 : q1 ≠ 0 := by
          intro h0
          apply hq
          exact (MvPolynomial.finSuccEquiv F n).injective (by simpa [q1] using h0)
        have hc0 : q1.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq1
        obtain ⟨t', ht'S, ht'nz⟩ := ih (fun i : Fin n ↦ S' i.succ) (fun i ↦ hS' i.succ)
          q1.leadingCoeff hc0
        let q' : Polynomial F := q1.map (MvPolynomial.aeval t').toRingHom
        have hq'0 : q' ≠ 0 := by
          intro hq'
          have hcoef := congrArg (fun f : Polynomial F ↦ f.coeff q1.natDegree) hq'
          simp only [q', Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hcoef
          exact ht'nz hcoef
        obtain ⟨s₀, hs₀S, hs₀r⟩ := ((hS' 0).sdiff q'.roots.toFinset.finite_toSet).nonempty
        refine ⟨Fin.cons s₀ t', fun i _ ↦ Fin.cases hs₀S (fun j ↦ ht'S j trivial) i, ?_⟩
        have haev : MvPolynomial.aeval (Fin.cons s₀ t') q =
            MvPolynomial.eval (Fin.cons s₀ t') q := by
          change MvPolynomial.eval₂ (RingHom.id F) (Fin.cons s₀ t') q = _
          rfl
        rw [haev, MvPolynomial.eval_eq_eval_mv_eval' t' s₀ q]
        have heval : Polynomial.eval s₀ (Polynomial.map (MvPolynomial.eval t') q1) = q'.eval s₀ :=
          rfl
        rw [heval]
        intro hev
        apply hs₀r
        simp [Polynomial.mem_roots hq'0, hev]
    obtain ⟨t', ht'S, ht'nz⟩ :=
      hpi (fun i ↦ S (e.symm i)) (fun i ↦ hSinf (e.symm i)) p hp
    refine ⟨t' ∘ e, hSsub fun u _ ↦ ?_, ?_⟩
    · simpa using ht'S (e u) trivial
    · have hrew : MvPolynomial.aeval (t' ∘ e) c₀_shift = MvPolynomial.aeval t' p := by
        simp [p, MvPolynomial.aeval_rename]
      rwa [hrew]
  obtain ⟨t, htV, ht_nz⟩ := hex_eval
  have ht_pre := hV_sub htV
  refine ⟨D.liftTotal t, ht_pre.1, ?_⟩
  intro hf0_zero
  apply ht_nz
  have htU : (0, t) ∈ D.homeo.target := ht_pre.2
  have hval (u : τ) : D.liftTotal t (P.val u.1) = D.t₀ u + t u := by
    rw [D.liftTotal_eq_lift htU, D.lift_val_compl htU u]
  have haev : MvPolynomial.aeval t c₀_shift =
      D.liftTotal t (MvPolynomial.aeval (fun u : τ ↦ P.val u.1) c₀) := by
    change MvPolynomial.aeval t (MvPolynomial.aeval
        (fun u : τ ↦ MvPolynomial.C (D.t₀ u) + MvPolynomial.X u) c₀) = _
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro u
    simp [hval u]
  rwa [haev]

end SubmersiveIFT

end Papers.arxiv_2105_06128
