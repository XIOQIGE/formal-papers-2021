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

public import Papers.arxiv_2108_10199.Witnesses

import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Projected Non-Vacuity Witness and Bianchi/Exterior-Derivative Errata Counterexamples

Constructs a genuine-manifold non-vacuity witness for projected pre-Leibniz algebroids and
compiling counterexamples on genuine Euclidean manifolds for the anholonomy, associator, and
Bianchi source discrepancies in `arXiv:2108.10199` (`main.tex`):

- `exists_nontrivial_projected_preLeibniz` (rank-4 `𝕋(ℝ²)` projected witness)
- `counterexample_ec26` (`main.tex:469`, `ec26`)
- `counterexample_ec34` (`main.tex:670–673`, `pc7`/`ec34` top and bottom)
- `counterexample_ec42` (`main.tex:744`, `ec42`)
- `counterexample_ec50` (`main.tex:834`, `pc10`/`ec50`)
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section Helpers

private abbrev toEuclid' {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) : EuclideanSpace ℝ (Fin d) := v

private lemma section_sum_apply' {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    {ι : Type*} (s : Finset ι) (f : ι → Cₛ^∞⟮I; F, V⟯) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma section_zero_smul' {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (s : Cₛ^∞⟮I; F, V⟯) : (0 : C^∞⟮I, M; ℝ⟯) • s = 0 := zero_smul _ _

private lemma section_one_smul' {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (s : Cₛ^∞⟮I; F, V⟯) : (1 : C^∞⟮I, M; ℝ⟯) • s = s := one_smul _ _

private lemma standardCourantAnchored_anchorField_apply
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (u : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) (x : M) :
    (standardCourantAnchored I M).anchorField u x = (u x).1 := by
  rw [standardCourantAnchored_anchorField, TauCeti.courantAnchor_apply,
    standardCourantSectionEquiv_apply_fst]

private def coordOneFormEuclid (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ 0
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)

private lemma coordOneFormEuclid_apply (d : ℕ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    coordOneFormEuclid d i ![v] = v.ofLp i := by
  rw [coordOneFormEuclid, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rfl

private def std2EquivFun :
    StandardCourantFiber (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.ofLp 0, p.1.ofLp 1, p.2 ![eucStdVec 2 0], p.2 ![eucStdVec 2 1]]
  invFun c := (c 0 • eucStdVec 2 0 + c 1 • eucStdVec 2 1,
    c 2 • coordOneFormEuclid 2 0 + c 3 • coordOneFormEuclid 2 1)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [eucStdVec_ofLp]
    · ext w
      have hw1 : w = ![w 0] := by ext1 i; fin_cases i; rfl
      have hw : w 0 = (w 0).ofLp 0 • eucStdVec 2 0 + (w 0).ofLp 1 • eucStdVec 2 1 := by
        ext j; fin_cases j <;> simp [eucStdVec_ofLp]
      have hvec : w = Function.update ![eucStdVec 2 0] 0
          ((w 0).ofLp 0 • eucStdVec 2 0 + (w 0).ofLp 1 • eucStdVec 2 1) := by
        ext1 i; fin_cases i
        change w 0 = Function.update ![eucStdVec 2 0] 0 _ 0
        rw [Function.update_self]; exact hw
      have hs0 : Function.update ![eucStdVec 2 0] 0 (eucStdVec 2 0) = ![eucStdVec 2 0] := by
        ext1 i; fin_cases i
        change Function.update ![eucStdVec 2 0] 0 _ 0 = ![eucStdVec 2 0] 0
        rw [Function.update_self]; rfl
      have hs1 : Function.update ![eucStdVec 2 0] 0 (eucStdVec 2 1) = ![eucStdVec 2 1] := by
        ext1 i; fin_cases i
        change Function.update ![eucStdVec 2 0] 0 _ 0 = ![eucStdVec 2 1] 0
        rw [Function.update_self]; rfl
      have hp : p.2 w =
          (w 0).ofLp 0 * p.2 ![eucStdVec 2 0] + (w 0).ofLp 1 * p.2 ![eucStdVec 2 1] := by
        conv_lhs => rw [hvec]
        rw [p.2.map_update_add, p.2.map_update_smul, p.2.map_update_smul, hs0, hs1,
          smul_eq_mul, smul_eq_mul]
      change (p.2 ![eucStdVec 2 0] • coordOneFormEuclid 2 0 +
        p.2 ![eucStdVec 2 1] • coordOneFormEuclid 2 1) w = p.2 w
      rw [hp, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.smul_apply]
      conv_lhs => rw [hw1]
      rw [coordOneFormEuclid_apply, coordOneFormEuclid_apply, smul_eq_mul, smul_eq_mul,
        mul_comm (p.2 ![eucStdVec 2 0]), mul_comm (p.2 ![eucStdVec 2 1])]
  right_inv c := by
    ext i; fin_cases i
    · simp [eucStdVec_ofLp]
    · simp [eucStdVec_ofLp]
    · simp [coordOneFormEuclid_apply, eucStdVec_ofLp]
    · simp [coordOneFormEuclid_apply, eucStdVec_ofLp]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp [smul_eq_mul]

private def std2Basis : Basis (Fin 4) ℝ (StandardCourantFiber (EuclideanSpace ℝ (Fin 2))) :=
  Basis.ofEquivFun std2EquivFun

private lemma std2Basis_0 : std2Basis 0 = (eucStdVec 2 0, 0) := by
  apply std2Basis.repr.injective; ext j
  rw [Basis.repr_self, std2Basis, Basis.ofEquivFun_repr_apply, Finsupp.single_apply]
  fin_cases j
  · simp [std2EquivFun, eucStdVec_ofLp]
  · simp [std2EquivFun, eucStdVec_ofLp]
  · simp [std2EquivFun]
  · simp [std2EquivFun]

private lemma std2Basis_1 : std2Basis 1 = (eucStdVec 2 1, 0) := by
  apply std2Basis.repr.injective; ext j
  rw [Basis.repr_self, std2Basis, Basis.ofEquivFun_repr_apply, Finsupp.single_apply]
  fin_cases j
  · simp [std2EquivFun, eucStdVec_ofLp]
  · simp [std2EquivFun, eucStdVec_ofLp]
  · simp [std2EquivFun]
  · simp [std2EquivFun]

private lemma std2Basis_2 : std2Basis 2 = (0, coordOneFormEuclid 2 0) := by
  apply std2Basis.repr.injective; ext j
  rw [Basis.repr_self, std2Basis, Basis.ofEquivFun_repr_apply, Finsupp.single_apply]
  fin_cases j
  · simp [std2EquivFun]
  · simp [std2EquivFun]
  · simp [std2EquivFun, coordOneFormEuclid_apply, eucStdVec_ofLp]
  · simp [std2EquivFun, coordOneFormEuclid_apply, eucStdVec_ofLp]

private lemma std2Basis_3 : std2Basis 3 = (0, coordOneFormEuclid 2 1) := by
  apply std2Basis.repr.injective; ext j
  rw [Basis.repr_self, std2Basis, Basis.ofEquivFun_repr_apply, Finsupp.single_apply]
  fin_cases j
  · simp [std2EquivFun]
  · simp [std2EquivFun]
  · simp [std2EquivFun, coordOneFormEuclid_apply, eucStdVec_ofLp]
  · simp [std2EquivFun, coordOneFormEuclid_apply, eucStdVec_ofLp]

private def tan3Basis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Basis.ofEquivFun
    { toFun v := ![v.ofLp 0, v.ofLp 1, v.ofLp 2]
      invFun c := c 0 • eucStdVec 3 0 + c 1 • eucStdVec 3 1 + c 2 • eucStdVec 3 2
      left_inv v := by ext i; fin_cases i <;> simp [eucStdVec_ofLp]
      right_inv c := by ext i; fin_cases i <;> simp [eucStdVec_ofLp]
      map_add' u v := by ext i; fin_cases i <;> simp
      map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul] }

private lemma globalFrame_flat_eq_zero_of_anchor_zero {d : ℕ}
    (huni : (trivializationAt (StandardCourantFiber (EuclideanSpace ℝ (Fin d)))
      (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))) (0 : EuclideanSpace ℝ (Fin d))).baseSet = Set.univ)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ (StandardCourantFiber (EuclideanSpace ℝ (Fin d))))
    (w u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); StandardCourantFiber (EuclideanSpace ℝ (Fin d)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))⟯)
    (hw : (standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).anchorField w = 0) :
    globalFrameFlatConn huni b (standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))) w u = 0 := by
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [ContMDiffSection.coe_zero, Pi.zero_apply, globalFrameFlatConn_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hx := congrArg (· x) hw
  rw [AnchoredBundle.anchorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply] at hx
  have hderiv :
      (standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).anchorDeriv w (globalCoordOneForm huni b i u) x = 0 := by
    rw [AnchoredBundle.anchorDeriv_apply, hx, map_zero]
  rw [hderiv, zero_smul]

end Helpers

section Std2Setup

private lemma std2_triv0_baseSet :
    (trivializationAt (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
      (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2))).baseSet = Set.univ :=
  higherCourant_triv0_baseSet 2 0

private abbrev std2A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
    (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
  standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))

private def std2α (i : Fin 4) : EOneForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
    (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
  globalCoordOneForm std2_triv0_baseSet std2Basis i

private def std2X (i : Fin 4) : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
    StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
    StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯ :=
  globalConstSection std2_triv0_baseSet (std2Basis i)

private def std2Conn0 : std2A.LinearEConn :=
  globalFrameFlatConn std2_triv0_baseSet std2Basis std2A

private lemma std2Coord_apply (i : Fin 4)
    (s : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯)
    (y : EuclideanSpace ℝ (Fin 2)) :
    globalCoordOneForm std2_triv0_baseSet std2Basis i s y =
      std2EquivFun (s y) i := by
  let e := trivializationAt (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
    (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (0 : EuclideanSpace ℝ (Fin 2))
  have hy : y ∈ e.baseSet := by rw [std2_triv0_baseSet]; trivial
  have hsym : e.symm y (s y) = s y := higherCourant_triv0_symm 2 0 y (s y).1 (s y).2
  have he : e ⟨y, s y⟩ = (y, (s y : StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))) := by
    conv_lhs => rw [← hsym]
    exact e.apply_mk_symm hy (s y)
  rw [globalCoordOneForm_apply,
    Bundle.Trivialization.localFrameCoeff_eq_coeff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) e hy]
  change (std2Basis.repr (e ⟨y, s y⟩).2) i = _
  rw [he]
  rfl

private lemma std2_const_fst
    (huni : (trivializationAt (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
      (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2))).baseSet = Set.univ)
    (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    toEuclid' (globalConstSection huni (std2Basis i) x).1 = (std2Basis i).1 := by
  change (globalConstSection huni (std2Basis i) x).1 = _
  rw [globalConstSection_apply, higherCourant_triv0_symm]

private lemma std2_sum_fst {x : EuclideanSpace ℝ (Fin 2)}
    (f : Fin 4 → StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) x) :
    toEuclid' (∑ i : Fin 4, f i).1 = ∑ i : Fin 4, toEuclid' (f i).1 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl

private lemma std2_smul_fst {x : EuclideanSpace ℝ (Fin 2)} (c : ℝ)
    (p : StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) x) :
    toEuclid' (c • p).1 = c • toEuclid' p.1 := rfl

private lemma std2Basis_fst_0 : (std2Basis 0).1 = eucStdVec 2 0 := congrArg Prod.fst std2Basis_0
private lemma std2Basis_fst_1 : (std2Basis 1).1 = eucStdVec 2 1 := congrArg Prod.fst std2Basis_1
private lemma std2Basis_fst_2 : (std2Basis 2).1 = 0 := congrArg Prod.fst std2Basis_2
private lemma std2Basis_fst_3 : (std2Basis 3).1 = 0 := congrArg Prod.fst std2Basis_3

private lemma std2_flat_term_0
    (huni : (trivializationAt (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
      (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2))).baseSet = Set.univ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toEuclid' (c • globalConstSection huni (std2Basis 0) x).1 = c • eucStdVec 2 0 := by
  rw [std2_smul_fst, std2_const_fst huni, std2Basis_fst_0]

private lemma std2_flat_term_1
    (huni : (trivializationAt (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
      (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2))).baseSet = Set.univ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toEuclid' (c • globalConstSection huni (std2Basis 1) x).1 = c • eucStdVec 2 1 := by
  rw [std2_smul_fst, std2_const_fst huni, std2Basis_fst_1]

private lemma std2_flat_term_2
    (huni : (trivializationAt (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
      (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2))).baseSet = Set.univ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toEuclid' (c • globalConstSection huni (std2Basis 2) x).1 = 0 := by
  rw [std2_smul_fst, std2_const_fst huni, std2Basis_fst_2, smul_zero]

private lemma std2_flat_term_3
    (huni : (trivializationAt (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
      (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) (0 : EuclideanSpace ℝ (Fin 2))).baseSet = Set.univ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toEuclid' (c • globalConstSection huni (std2Basis 3) x).1 = 0 := by
  rw [std2_smul_fst, std2_const_fst huni, std2Basis_fst_3, smul_zero]

private lemma smoothFn_differentiableAt
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (fun y ↦ f y) x :=
  (f.contMDiff.mdifferentiableAt (x := x) (by simp)).differentiableAt

private lemma std2Flat_sum_fst
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯)
    (x : EuclideanSpace ℝ (Fin 2)) :
    toEuclid' (std2Conn0 u v x).1 =
      std2A.anchorDeriv u (std2α 0 v) x • eucStdVec 2 0 +
        std2A.anchorDeriv u (std2α 1 v) x • eucStdVec 2 1 := by
  have h0 := congrArg
    (fun p : StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) x ↦ toEuclid' p.1)
    (globalFrameFlatConn_apply std2_triv0_baseSet std2Basis std2A u v x)
  change toEuclid' (std2Conn0 u v x).1 = _ at h0
  rw [h0, std2_sum_fst, Fin.sum_univ_four,
    std2_flat_term_0 std2_triv0_baseSet _ x, std2_flat_term_1 std2_triv0_baseSet _ x,
    std2_flat_term_2 std2_triv0_baseSet _ x, std2_flat_term_3 std2_triv0_baseSet _ x,
    add_zero, add_zero]
  rfl

private lemma std2Flat_vf
    (v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯) :
    (fun y ↦ toEuclid' (std2A.anchorField v y)) =
      fun y ↦ (std2α 0 v y) • eucStdVec 2 0 + (std2α 1 v y) • eucStdVec 2 1 := by
  ext y j
  have ha : toEuclid' (std2A.anchorField v y) = (v y).1 :=
    standardCourantAnchored_anchorField_apply v y
  have h0 : std2α 0 v y = std2EquivFun (v y) 0 := std2Coord_apply 0 v y
  have h1 : std2α 1 v y = std2EquivFun (v y) 1 := std2Coord_apply 1 v y
  change (toEuclid' (std2A.anchorField v y)).ofLp j =
    (std2α 0 v y • eucStdVec 2 0 + std2α 1 v y • eucStdVec 2 1).ofLp j
  rw [ha, h0, h1]
  fin_cases j <;> simp [std2EquivFun, eucStdVec_ofLp]

private lemma std2Flat_anchorField
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯)
    (x : EuclideanSpace ℝ (Fin 2)) :
    toEuclid' (std2A.anchorField (std2Conn0 u v) x) =
      fderiv ℝ (fun y ↦ toEuclid' (std2A.anchorField v y)) x
        (toEuclid' (std2A.anchorField u x)) := by
  have hdiff0 : DifferentiableAt ℝ (fun y ↦ std2α 0 v y) x :=
    smoothFn_differentiableAt (std2α 0 v) x
  have hdiff1 : DifferentiableAt ℝ (fun y ↦ std2α 1 v y) x :=
    smoothFn_differentiableAt (std2α 1 v) x
  have hhas :
      HasFDerivAt (fun y ↦ (std2α 0 v y) • eucStdVec 2 0 + (std2α 1 v y) • eucStdVec 2 1)
        ((fderiv ℝ (fun y ↦ std2α 0 v y) x).smulRight (eucStdVec 2 0) +
          (fderiv ℝ (fun y ↦ std2α 1 v y) x).smulRight (eucStdVec 2 1)) x :=
    (hdiff0.hasFDerivAt.smul_const (eucStdVec 2 0)).add
      (hdiff1.hasFDerivAt.smul_const (eucStdVec 2 1))
  have ha : toEuclid' (std2A.anchorField (std2Conn0 u v) x) = toEuclid' (std2Conn0 u v x).1 :=
    standardCourantAnchored_anchorField_apply (std2Conn0 u v) x
  rw [ha, std2Flat_sum_fst u v x, std2Flat_vf v, hhas.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    AnchoredBundle.anchorDeriv_apply, AnchoredBundle.anchorField_apply, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply]

private lemma std2Flat_anchorBracket
    (u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯) :
    std2A.anchorField (std2Conn0 u v - std2Conn0 v u) =
      (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).bracket
          (std2A.anchorField u) (std2A.anchorField v) := by
  refine ContMDiffSection.ext fun x ↦ ?_
  have h1 := std2Flat_anchorField u v x
  have h2 := std2Flat_anchorField v u x
  have hlie :
      ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).bracket (std2A.anchorField u) (std2A.anchorField v)) x =
        VectorField.lieBracket ℝ (fun y ↦ toEuclid' (std2A.anchorField u y))
          (fun y ↦ toEuclid' (std2A.anchorField v y)) x := by
    rw [TauCeti.LieAlgebroid.tangent_bracket_apply]
    exact congrFun VectorField.mlieBracket_eq_lieBracket x
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, hlie]
  exact (congrArg₂ (· - ·) h1 h2).trans (congrFun VectorField.lieBracket_eq x).symm

end Std2Setup

section FrameWitnessBuilder

section PolyDefs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private def frameLocalityOp (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯) :
    LocalityOp I F V where
  toFun β := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun z v ↦ (β (X 2) * (α 0 z * α 1 v - α 1 z * α 0 v)) • X 0)
    (fun _ _ _ ↦ by simp only [map_add, add_mul, ← add_smul]; congr 1; ring)
    (fun f z v ↦ by simp only [map_smul, smul_eq_mul, smul_smul]; congr 1; ring)
    (fun _ _ _ ↦ by simp only [map_add, ← add_smul]; congr 1; ring)
    (fun f z v ↦ by simp only [map_smul, smul_eq_mul, smul_smul]; congr 1; ring)
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, add_mul, add_smul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_smul, mul_assoc]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
private lemma frameLocalityOp_apply (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (β : EOneForm I F V) (z v : Cₛ^∞⟮I; F, V⟯) :
    frameLocalityOp α X β z v = (β (X 2) * (α 0 z * α 1 v - α 1 z * α 0 v)) • X 0 := rfl

private def frameLocalPreLeibniz {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) :
    LocalPreLeibnizAlgebroid A where
  bracket := LinearMap.mk₂ ℝ (fun u v ↦ conn₀ u v - conn₀ v u)
    (fun _ _ _ ↦ by
      simp only [AnchoredBundle.EConn.map_add_left, AnchoredBundle.EConn.map_add_right]; abel)
    (fun c u v ↦ by
      have hsmul : conn₀ (c • u) v = c • conn₀ u v := by
        rw [← IsScalarTower.algebraMap_smul C^∞⟮I, M; ℝ⟯ c u,
          AnchoredBundle.EConn.map_smul_left, IsScalarTower.algebraMap_smul]
      simp only [hsmul, map_smul, smul_sub])
    (fun _ _ _ ↦ by
      simp only [AnchoredBundle.EConn.map_add_right, AnchoredBundle.EConn.map_add_left]; abel)
    (fun c u v ↦ by
      have hsmul : conn₀ (c • v) u = c • conn₀ v u := by
        rw [← IsScalarTower.algebraMap_smul C^∞⟮I, M; ℝ⟯ c v,
          AnchoredBundle.EConn.map_smul_left, IsScalarTower.algebraMap_smul]
      simp only [map_smul, hsmul, smul_sub])
  bracket_smul_right u v f := by
    simp only [LinearMap.mk₂_apply, conn₀.leibniz, AnchoredBundle.EConn.map_smul_left, smul_sub]
    abel
  locality := frameLocalityOp α X
  bracket_smul_left f u v := by
    have hcb : A.anchorCoboundary f (X 2) = 0 := by
      ext x
      have hx := congrArg (· x) hX2
      rw [AnchoredBundle.anchorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply] at hx
      rw [AnchoredBundle.anchorCoboundary_apply, AnchoredBundle.anchorDeriv_apply, hx, map_zero,
        ContMDiffMap.coe_zero, Pi.zero_apply]
    have hloc : frameLocalityOp α X (A.anchorCoboundary f) u v = 0 := by
      rw [frameLocalityOp_apply, hcb, zero_mul, section_zero_smul']
    simp only [LinearMap.mk₂_apply, AnchoredBundle.EConn.map_smul_left, conn₀.leibniz, hloc,
      add_zero, smul_sub, neg_smul]
    abel
  anchor_bracket u v := by simpa only [LinearMap.mk₂_apply] using hanchor_br u v

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private lemma frameLocalPreLeibniz_bracket {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (u v : Cₛ^∞⟮I; F, V⟯) :
    (frameLocalPreLeibniz conn₀ α X hanchor_br hX2).bracket u v = conn₀ u v - conn₀ v u := rfl

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private lemma frameLocalPreLeibniz_locality {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) :
    (frameLocalPreLeibniz conn₀ α X hanchor_br hX2).locality = frameLocalityOp α X := rfl

private def frameProj {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (hX3 : A.anchorField (X 3) = 0)
    (hker_span : ∀ s, A.anchorField s = 0 → ∀ x, α 0 s x = 0 ∧ α 1 s x = 0) :
    LocalityProjector
      (frameLocalPreLeibniz conn₀ α X hanchor_br hX2).toLocalAlmostLeibnizAlgebroid where
  toLinearMap :=
    { toFun s := α 2 s • X 2 + α 3 s • X 3
      map_add' _ _ := by simp only [map_add, add_smul]; abel
      map_smul' _ _ := by
        simp only [map_smul, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply] }
  proj_locality_mem_ker β u v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hX2, hX3, smul_zero, add_zero]
  proj_eq_of_mem_ker s hs := by
    refine ContMDiffSection.ext fun x ↦ ?_
    have h0 := (hker_span s hs x).1
    have h1 := (hker_span s hs x).2
    have hsum := hdual x s
    rw [Fin.sum_univ_four] at hsum
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply]
    rw [hsum, h0, h1, zero_smul, zero_smul, zero_add, zero_add]

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private lemma frameProj_apply {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (hX3 : A.anchorField (X 3) = 0)
    (hker_span : ∀ s, A.anchorField s = 0 → ∀ x, α 0 s x = 0 ∧ α 1 s x = 0)
    (s : Cₛ^∞⟮I; F, V⟯) :
    (frameProj conn₀ α X hdual hanchor_br hX2 hX3 hker_span).toLinearMap s =
      α 2 s • X 2 + α 3 s • X 3 := rfl

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private lemma frameProj_projLocality {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (horth : ∀ i j : Fin 4, α i (X j) = if i = j then 1 else 0)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (hX3 : A.anchorField (X 3) = 0)
    (hker_span : ∀ s, A.anchorField s = 0 → ∀ x, α 0 s x = 0 ∧ α 1 s x = 0) :
    (frameProj conn₀ α X hdual hanchor_br hX2 hX3 hker_span).projLocality = 0 := by
  refine LinearMap.ext fun β ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [LocalityProjector.projLocality_apply, frameProj_apply, frameLocalPreLeibniz_locality,
    frameLocalityOp_apply, map_smul, map_smul, horth 2 0, horth 3 0]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_zero, section_zero_smul', add_zero,
    LinearMap.zero_apply]

private def frameD (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun w u ↦ (α 0 w * α 2 u) • X 3 + α 2 w • (α 0 u • X 0 + α 1 u • X 1 + α 3 u • X 2))
    (fun _ _ _ ↦ by simp only [map_add, add_mul, add_smul]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, smul_add, smul_smul, mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, add_smul, smul_add]; abel)
    (fun f w u ↦ by
      simp only [map_smul, smul_eq_mul, smul_add, smul_smul]
      rw [mul_left_comm (α 0 w) f, mul_left_comm (α 2 w) f, mul_left_comm (α 2 w) f,
        mul_left_comm (α 2 w) f])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
private lemma frameD_apply (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (w u : Cₛ^∞⟮I; F, V⟯) :
    frameD α X w u =
      (α 0 w * α 2 u) • X 3 + α 2 w • (α 0 u • X 0 + α 1 u • X 1 + α 3 u • X 2) := rfl

private lemma frameConn_traceContractL {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (horth : ∀ i j : Fin 4, α i (X j) = if i = j then 1 else 0)
    (hker2 : ∀ s, conn₀ (X 2) s = 0) (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL (frameLocalityOp α X) (AnchoredBundle.addTensor conn₀ (frameD α X)) u v =
      (α 0 u * α 1 v - α 1 u * α 0 v) • X 0 := by
  let conn := AnchoredBundle.addTensor conn₀ (frameD α X)
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [traceContractL_eq_sum_at (frameLocalityOp α X) conn u v α X (hdual x), Fin.sum_univ_four]
  have hterm (a : Fin 4) :
      frameLocalityOp α X (α a) (conn (X a) u) v =
        ((if a = 2 then 1 else 0) * (α 0 (conn (X a) u) * α 1 v -
          α 1 (conn (X a) u) * α 0 v)) • X 0 := by
    rw [frameLocalityOp_apply, horth a 2]
  have hc2 : conn (X 2) u = α 0 u • X 0 + α 1 u • X 1 + α 3 u • X 2 := by
    rw [AnchoredBundle.addTensor_apply, hker2, zero_add, frameD_apply, horth 0 2, horth 2 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, section_zero_smul', zero_add,
      section_one_smul']
  have h0c2 : α 0 (conn (X 2) u) = α 0 u := by
    rw [hc2, map_add, map_add, map_smul, map_smul, map_smul, horth 0 0, horth 0 1, horth 0 2]
    simp only [Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, Fin.reduceEq, mul_zero, add_zero]
  have h1c2 : α 1 (conn (X 2) u) = α 1 u := by
    rw [hc2, map_add, map_add, map_smul, map_smul, map_smul, horth 1 0, horth 1 1, horth 1 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_add,
      add_zero]
  rw [hterm 0, hterm 1, hterm 2, hterm 3]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, section_zero_smul',
    ContMDiffSection.coe_zero, Pi.zero_apply, zero_add, add_zero, one_mul, h0c2, h1c2]

private lemma frameConn_isAdmissible {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (horth : ∀ i j : Fin 4, α i (X j) = if i = j then 1 else 0)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (hker2 : ∀ s, conn₀ (X 2) s = 0) :
    IsAdmissibleConn (frameLocalPreLeibniz conn₀ α X hanchor_br hX2).toAlmostLeibnizAlgebroid
      (frameLocalPreLeibniz conn₀ α X hanchor_br hX2).locality
      (AnchoredBundle.addTensor conn₀ (frameD α X)) := by
  rw [isAdmissibleConn_iff]
  intro u v
  rw [frameLocalPreLeibniz_bracket, frameLocalPreLeibniz_bracket, frameLocalPreLeibniz_locality,
    frameConn_traceContractL conn₀ α X hdual horth hker2,
    frameConn_traceContractL conn₀ α X hdual horth hker2]
  refine ContMDiffSection.ext fun x ↦ ?_
  have hbrz : (conn₀ u v - conn₀ v u) x + (conn₀ v u - conn₀ u v) x = 0 := by
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply]
    abel
  rw [ContMDiffSection.coe_add, Pi.add_apply, hbrz]
  symm
  simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply]
  rw [← add_smul]
  have hcoef :
      (α 0 u * α 1 v - α 1 u * α 0 v) x + (α 0 v * α 1 u - α 1 v * α 0 u) x = 0 := by
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply]
    ring
  rw [hcoef, zero_smul]

end PolyDefs

section PolyProofs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
private lemma horth_at (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (horth : ∀ i j : Fin 4, α i (X j) = if i = j then 1 else 0) (x₀ : M) (i j : Fin 4) :
    α i (X j) x₀ = if i = j then 1 else 0 := by
  have h := congrArg (· x₀) (horth i j)
  by_cases hij : i = j <;>
    simp only [hij, ↓reduceIte, ContMDiffMap.coe_one, Pi.one_apply, ContMDiffMap.coe_zero,
      Pi.zero_apply] at h ⊢ <;>
    exact h

private lemma frame_nontrivial_of {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (horth : ∀ i j : Fin 4, α i (X j) = if i = j then 1 else 0)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (hX3 : A.anchorField (X 3) = 0)
    (hker_span : ∀ s, A.anchorField s = 0 → ∀ x, α 0 s x = 0 ∧ α 1 s x = 0)
    (hconst : ∀ u (i : Fin 4), conn₀ u (X i) = 0) (hker2 : ∀ s, conn₀ (X 2) s = 0)
    (hanchor_ne : A.anchor ≠ 0) (x₀ : M) :
    let B := frameLocalPreLeibniz conn₀ α X hanchor_br hX2
    let P := frameProj conn₀ α X hdual hanchor_br hX2 hX3 hker_span
    let conn := AnchoredBundle.addTensor conn₀ (frameD α X)
    IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn ∧
    A.anchor ≠ 0 ∧ B.locality ≠ 0 ∧ P.toLinearMap ≠ 0 ∧
    (∃ u v, unprojDefect P conn u v ≠ 0) ∧ ∃ u v w, eCurvatureTensor B P conn u v w ≠ 0 := by
  let B := frameLocalPreLeibniz conn₀ α X hanchor_br hX2
  let P := frameProj conn₀ α X hdual hanchor_br hX2 hX3 hker_span
  let conn := AnchoredBundle.addTensor conn₀ (frameD α X)
  have hadm := frameConn_isAdmissible conn₀ α X hdual horth hanchor_br hX2 hker2
  have hP0 := frameProj_projLocality conn₀ α X hdual horth hanchor_br hX2 hX3 hker_span
  have horthx := horth_at α X horth x₀
  refine ⟨hadm, hanchor_ne, ?_, ?_, ?_, ?_⟩
  · intro hL0
    have h0 := congrArg (fun L₀ ↦ α 0 (L₀ (α 2) (X 0) (X 1)) x₀) hL0
    have hlhs : α 0 (B.locality (α 2) (X 0) (X 1)) x₀ = 1 := by
      rw [frameLocalPreLeibniz_locality, frameLocalityOp_apply, horth 2 2, horth 0 0, horth 1 1,
        horth 1 0, horth 0 1]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero,
        section_one_smul', horthx 0 0]
    simp only [LinearMap.zero_apply, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply] at h0
    rw [hlhs] at h0
    exact one_ne_zero h0
  · intro hP_zero
    have h0 := congrArg (fun f ↦ α 2 (f (X 2)) x₀) hP_zero
    have hlhs : α 2 (P.toLinearMap (X 2)) x₀ = 1 := by
      rw [frameProj_apply, map_add, map_smul, map_smul, horth 2 2, horth 2 3]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero, add_zero,
        ContMDiffMap.coe_one, Pi.one_apply]
    simp only [LinearMap.zero_apply, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply] at h0
    rw [hlhs] at h0
    exact one_ne_zero h0
  · refine ⟨X 0, X 1, fun hKx ↦ ?_⟩
    have h0 := congrArg (fun s ↦ α 0 s x₀) hKx
    rw [unprojDefect_def, frameLocalPreLeibniz_locality, hP0, traceContractL_zero_L, sub_zero,
      frameConn_traceContractL conn₀ α X hdual horth hker2, horth 0 0, horth 1 1, horth 1 0,
      horth 0 1] at h0
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero,
      section_one_smul', horthx 0 0, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply,
      one_ne_zero] at h0
  · refine ⟨X 0, X 2, X 3, fun hR ↦ ?_⟩
    have hc23 : conn (X 2) (X 3) = X 2 := by
      rw [AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply, horth 0 2, horth 2 3,
        horth 2 2, horth 0 3, horth 1 3, horth 3 3]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, section_zero_smul', zero_add,
        section_one_smul']
    have hc03 : conn (X 0) (X 3) = 0 := by
      rw [AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply, horth 2 3, horth 2 0]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, section_zero_smul', add_zero]
    have hc02 : conn (X 0) (X 2) = X 3 := by
      rw [AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply, horth 0 0, horth 2 2,
        horth 2 0]
      simp only [Fin.isValue, ↓reduceIte, mul_one, section_one_smul', Fin.reduceEq,
        section_zero_smul', add_zero]
    have hbr02 : projModifiedBracket P conn (X 0) (X 2) = 0 := by
      rw [projModifiedBracket_apply, hP0, traceContractL_zero_L, sub_zero,
        frameLocalPreLeibniz_bracket, hconst, hconst, sub_self]
    have h0 := congrArg (fun s ↦ α 3 s x₀) hR
    rw [eCurvatureTensor_apply, eCurvatureOp_apply, hc23, hc03, hc02, hbr02,
      AnchoredBundle.EConn.map_zero_right, AnchoredBundle.EConn.map_zero_left, sub_zero,
      sub_zero, horthx 3 3] at h0
    simp only [Fin.isValue, ↓reduceIte, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply,
      one_ne_zero] at h0

private lemma frame_ec26_of {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (horth : ∀ i j : Fin 4, α i (X j) = if i = j then 1 else 0)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (hX3 : A.anchorField (X 3) = 0)
    (hker_span : ∀ s, A.anchorField s = 0 → ∀ x, α 0 s x = 0 ∧ α 1 s x = 0)
    (hconst : ∀ u (i : Fin 4), conn₀ u (X i) = 0) (_hker2 : ∀ s, conn₀ (X 2) s = 0) (x₀ : M) :
    let B := frameLocalPreLeibniz conn₀ α X hanchor_br hX2
    let P := frameProj conn₀ α X hdual hanchor_br hX2 hX3 hker_span
    let conn := AnchoredBundle.addTensor conn₀ (frameD α X)
    projModAnholonomyCoeff P conn α X x₀ 0 0 1 ≠
      eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x₀ 0 0 1 -
        ∑ d : Fin 4, ∑ e : Fin 4, ∑ f : Fin 4,
          eConnCoeff conn α X x₀ e d 0 * localityCoeff B.locality α X x₀ 0 f e 1 *
            projectorCoeff P α X x₀ d f := by
  intro B P conn
  have hP0 := frameProj_projLocality conn₀ α X hdual horth hanchor_br hX2 hX3 hker_span
  have horthx := horth_at α X horth x₀
  have hbr01 : B.bracket (X 0) (X 1) = 0 := by
    rw [frameLocalPreLeibniz_bracket, hconst, hconst, sub_self]
  have hlhs : projModAnholonomyCoeff P conn α X x₀ 0 0 1 = 0 := by
    rw [projModAnholonomyCoeff_def, projModifiedBracket_apply, hP0, traceContractL_zero_L,
      sub_zero, hbr01, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
  have hγ : eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x₀ 0 0 1 = 0 := by
    rw [eAnholonomyCoeff_def, hbr01, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
  have hc (d e : Fin 4) :
      eConnCoeff conn α X x₀ e d 0 = if d = 2 ∧ e = 0 then 1 else 0 := by
    rw [eConnCoeff_def, AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply]
    simp only [map_add, map_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.mul_apply, smul_eq_mul, horthx]
    fin_cases d <;> fin_cases e <;> norm_num
  have hl (e f : Fin 4) :
      localityCoeff B.locality α X x₀ 0 f e 1 = if f = 2 ∧ e = 0 then 1 else 0 := by
    rw [localityCoeff_def, frameLocalPreLeibniz_locality, frameLocalityOp_apply]
    simp only [map_smul, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.mul_apply, Pi.sub_apply,
      smul_eq_mul, horthx]
    fin_cases f <;> fin_cases e <;> norm_num
  have hp (d f : Fin 4) :
      projectorCoeff P α X x₀ d f = if d = f ∧ (d = 2 ∨ d = 3) then 1 else 0 := by
    rw [projectorCoeff_def, frameProj_apply]
    simp only [map_add, map_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.mul_apply, smul_eq_mul, horthx]
    fin_cases d <;> fin_cases f <;> norm_num
  have hsum :
      (∑ d : Fin 4, ∑ e : Fin 4, ∑ f : Fin 4,
        eConnCoeff conn α X x₀ e d 0 * localityCoeff B.locality α X x₀ 0 f e 1 *
          projectorCoeff P α X x₀ d f) = 1 := by
    simp only [hc, hl, hp, Fin.sum_univ_four]
    norm_num
  rw [hlhs, hγ, hsum]
  norm_num

private lemma frame_ec34_top_of {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (horth : ∀ i j : Fin 4, α i (X j) = if i = j then 1 else 0)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (hX3 : A.anchorField (X 3) = 0)
    (hker_span : ∀ s, A.anchorField s = 0 → ∀ x, α 0 s x = 0 ∧ α 1 s x = 0)
    (hconst : ∀ u (i : Fin 4), conn₀ u (X i) = 0) (hker2 : ∀ s, conn₀ (X 2) s = 0) (x₀ : M) :
    let B := frameLocalPreLeibniz conn₀ α X hanchor_br hX2
    let P := frameProj conn₀ α X hdual hanchor_br hX2 hX3 hker_span
    let conn := AnchoredBundle.addTensor conn₀ (frameD α X)
    eCurvatureTensor B P conn (X 0) (X 1) (X 2) + eCurvatureTensor B P conn (X 1) (X 2) (X 0) +
        eCurvatureTensor B P conn (X 2) (X 0) (X 1) ≠
      (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn (X 0) (X 1) (X 2) +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn (X 0) (X 1)) (X 2) +
          conn (unprojDefect P conn (X 0) (X 1)) (X 2) +
          modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 0) (X 1)) (X 2)) +
        (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn (X 1) (X 2) (X 0) +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn (X 1) (X 2)) (X 0) +
          conn (unprojDefect P conn (X 1) (X 2)) (X 0) +
          modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 1) (X 2)) (X 0)) +
        (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn (X 2) (X 0) (X 1) +
          eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn (X 2) (X 0)) (X 1) +
          conn (unprojDefect P conn (X 2) (X 0)) (X 1) +
          modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 2) (X 0)) (X 1)) := by
  intro B P conn
  have hadm := frameConn_isAdmissible conn₀ α X hdual horth hanchor_br hX2 hker2
  have hP0 := frameProj_projLocality conn₀ α X hdual horth hanchor_br hX2 hX3 hker_span
  have horthx := horth_at α X horth x₀
  have hK (i j : Fin 4) :
      unprojDefect P conn (X i) (X j) =
        (α 0 (X i) * α 1 (X j) - α 1 (X i) * α 0 (X j)) • X 0 := by
    rw [unprojDefect_def, frameLocalPreLeibniz_locality, hP0, traceContractL_zero_L, sub_zero,
      frameConn_traceContractL conn₀ α X hdual horth hker2]
  have hK01 : unprojDefect P conn (X 0) (X 1) = X 0 := by
    rw [hK, horth 0 0, horth 1 1, horth 1 0, horth 0 1]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero,
      section_one_smul']
  have hK12 : unprojDefect P conn (X 1) (X 2) = 0 := by
    rw [hK, horth 1 2, horth 0 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_self, section_zero_smul']
  have hK20 : unprojDefect P conn (X 2) (X 0) = 0 := by
    rw [hK, horth 0 2, horth 1 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, sub_self, section_zero_smul']
  have hbr_X (i j : Fin 4) :
      modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X i) (X j) =
        -unprojDefect P conn (X i) (X j) := by
    rw [modifiedBracket_apply, unprojDefect_def, hP0, traceContractL_zero_L, sub_zero]
    rw [frameLocalPreLeibniz_bracket, hconst, hconst, sub_self, zero_sub]
  have hbr01 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 0) (X 1) = -X 0 := by
    rw [hbr_X, hK01]
  have hbr12 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 1) (X 2) = 0 := by
    rw [hbr_X, hK12, neg_zero]
  have hbr20 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 2) (X 0) = 0 := by
    rw [hbr_X, hK20, neg_zero]
  have hbrK01_2 :
      modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (-X 0) (X 2) = 0 := by
    rw [map_neg, LinearMap.neg_apply, hbr_X, hK, horth 0 2, horth 1 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_self, section_zero_smul',
      neg_zero]
  have hc02 : conn (X 0) (X 2) = X 3 := by
    rw [AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply, horth 0 0, horth 2 2,
      horth 2 0]
    simp only [Fin.isValue, ↓reduceIte, mul_one, section_one_smul', Fin.reduceEq,
      section_zero_smul', add_zero]
  have hbrz0 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn 0 (X 0) = 0 := by simp
  have hbrz1 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn 0 (X 1) = 0 := by simp
  have hcz0 : conn 0 (X 0) = 0 := AnchoredBundle.EConn.map_zero_left conn (X 0)
  have hcz1 : conn 0 (X 1) = 0 := AnchoredBundle.EConn.map_zero_left conn (X 1)
  intro heq
  have htrue := eFirstBianchi_unprojected B P conn hadm (X 0) (X 1) (X 2)
  rw [htrue, hK01, hK12, hK20, hbr01, hbr12, hbr20, hbrK01_2, hbrz0, hbrz1, hcz0, hcz1, hc02]
    at heq
  have hval := congrArg (fun s ↦ α 3 s x₀) heq
  simp only [map_add, map_sub] at hval
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply, map_zero,
    ContMDiffMap.coe_zero, Pi.zero_apply, horthx 3 3, ↓reduceIte] at hval
  linarith

private lemma frame_ec34_bot_of {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 4 → EOneForm I F V) (X : Fin 4 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i : Fin 4, (α i s x) • X i x)
    (horth : ∀ i j : Fin 4, α i (X j) = if i = j then 1 else 0)
    (hanchor_br : ∀ u v, A.anchorField (conn₀ u v - conn₀ v u) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v))
    (hX2 : A.anchorField (X 2) = 0) (hX3 : A.anchorField (X 3) = 0)
    (hker_span : ∀ s, A.anchorField s = 0 → ∀ x, α 0 s x = 0 ∧ α 1 s x = 0)
    (hconst : ∀ u (i : Fin 4), conn₀ u (X i) = 0) (hker2 : ∀ s, conn₀ (X 2) s = 0) (x₀ : M) :
    let B := frameLocalPreLeibniz conn₀ α X hanchor_br hX2
    let P := frameProj conn₀ α X hdual hanchor_br hX2 hX3 hker_span
    let conn := AnchoredBundle.addTensor conn₀ (frameD α X)
    eCovDerivCurvature B P conn (X 0) (X 1) (X 2) (X 2) +
        eCovDerivCurvature B P conn (X 1) (X 2) (X 0) (X 2) +
        eCovDerivCurvature B P conn (X 2) (X 0) (X 1) (X 2) ≠
      (eCurvatureTensor B P conn (X 0)
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn (X 1) (X 2)) (X 2) +
          conn (X 0) (conn (unprojDefect P conn (X 0) (X 1)) (X 2)) -
          conn (unprojDefect P conn (X 0) (X 1)) (conn (X 0) (X 2)) -
          conn (unprojDefect P conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 1) (X 2)) (X 0))
            (X 2) +
          conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 0) (X 1)) (X 2))
            (X 2)) +
        (eCurvatureTensor B P conn (X 1)
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn (X 2) (X 0)) (X 2) +
          conn (X 1) (conn (unprojDefect P conn (X 1) (X 2)) (X 2)) -
          conn (unprojDefect P conn (X 1) (X 2)) (conn (X 1) (X 2)) -
          conn (unprojDefect P conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 2) (X 0)) (X 1))
            (X 2) +
          conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 1) (X 2)) (X 0))
            (X 2)) +
        (eCurvatureTensor B P conn (X 2)
            (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn (X 0) (X 1)) (X 2) +
          conn (X 2) (conn (unprojDefect P conn (X 2) (X 0)) (X 2)) -
          conn (unprojDefect P conn (X 2) (X 0)) (conn (X 2) (X 2)) -
          conn (unprojDefect P conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 0) (X 1)) (X 2))
            (X 2) +
          conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
            (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 2) (X 0)) (X 1))
            (X 2)) := by
  intro B P conn
  have hadm := frameConn_isAdmissible conn₀ α X hdual horth hanchor_br hX2 hker2
  have hP0 := frameProj_projLocality conn₀ α X hdual horth hanchor_br hX2 hX3 hker_span
  have horthx := horth_at α X horth x₀
  have hK (i j : Fin 4) :
      unprojDefect P conn (X i) (X j) =
        (α 0 (X i) * α 1 (X j) - α 1 (X i) * α 0 (X j)) • X 0 := by
    rw [unprojDefect_def, frameLocalPreLeibniz_locality, hP0, traceContractL_zero_L, sub_zero,
      frameConn_traceContractL conn₀ α X hdual horth hker2]
  have hK01 : unprojDefect P conn (X 0) (X 1) = X 0 := by
    rw [hK, horth 0 0, horth 1 1, horth 1 0, horth 0 1]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero,
      section_one_smul']
  have hK12 : unprojDefect P conn (X 1) (X 2) = 0 := by
    rw [hK, horth 1 2, horth 0 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_self, section_zero_smul']
  have hK20 : unprojDefect P conn (X 2) (X 0) = 0 := by
    rw [hK, horth 0 2, horth 1 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, sub_self, section_zero_smul']
  have hbr_X (i j : Fin 4) :
      modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X i) (X j) =
        -unprojDefect P conn (X i) (X j) := by
    rw [modifiedBracket_apply, unprojDefect_def, hP0, traceContractL_zero_L, sub_zero]
    rw [frameLocalPreLeibniz_bracket, hconst, hconst, sub_self, zero_sub]
  have hbr01 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 0) (X 1) = -X 0 := by
    rw [hbr_X, hK01]
  have hbr12 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 1) (X 2) = 0 := by
    rw [hbr_X, hK12, neg_zero]
  have hbr20 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (X 2) (X 0) = 0 := by
    rw [hbr_X, hK20, neg_zero]
  have hbrK01_2 :
      modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (-X 0) (X 2) = 0 := by
    rw [map_neg, LinearMap.neg_apply, hbr_X, hK, horth 0 2, horth 1 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_self, section_zero_smul',
      neg_zero]
  have hKx2 : unprojDefect P conn (-X 0) (X 2) = 0 := by
    rw [unprojDefect_def, frameLocalPreLeibniz_locality, hP0, traceContractL_zero_L, sub_zero,
      traceContractL_neg_first]
    have hz : unprojDefect P conn (X 0) (X 2) = 0 := by
      rw [hK, horth 0 2, horth 1 2]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_self, section_zero_smul']
    rw [unprojDefect_def, frameLocalPreLeibniz_locality, hP0, traceContractL_zero_L, sub_zero] at hz
    rw [hz, neg_zero]
  have h00 : unprojDefect P conn 0 (X 0) = 0 := by
    rw [unprojDefect_def, hP0, traceContractL_zero_L, sub_zero, traceContractL_zero_first]
  have h01 : unprojDefect P conn 0 (X 1) = 0 := by
    rw [unprojDefect_def, hP0, traceContractL_zero_L, sub_zero, traceContractL_zero_first]
  have hbrz0 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn 0 (X 0) = 0 := by simp
  have hbrz1 : modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn 0 (X 1) = 0 := by simp
  have hcz0 : conn 0 (X 2) = 0 := AnchoredBundle.EConn.map_zero_left conn (X 2)
  have hcz2 : conn (X 0) 0 = 0 := AnchoredBundle.EConn.map_zero_right conn (X 0)
  have hcz1 : conn (X 1) 0 = 0 := AnchoredBundle.EConn.map_zero_right conn (X 1)
  have hc02 : conn (X 0) (X 2) = X 3 := by
    rw [AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply, horth 0 0, horth 2 2,
      horth 2 0]
    simp only [Fin.isValue, ↓reduceIte, mul_one, section_one_smul', Fin.reduceEq,
      section_zero_smul', add_zero]
  have hc03 : conn (X 0) (X 3) = 0 := by
    rw [AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply, horth 2 3, horth 2 0]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, section_zero_smul', add_zero]
  have hc22 : conn (X 2) (X 2) = 0 := by
    rw [AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply, horth 0 2, horth 1 2,
      horth 3 2, horth 2 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, section_zero_smul', add_zero,
      smul_zero]
  have hc23 : conn (X 2) (X 3) = X 2 := by
    rw [AnchoredBundle.addTensor_apply, hconst, zero_add, frameD_apply, horth 0 2, horth 2 3,
      horth 2 2, horth 0 3, horth 1 3, horth 3 3]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, section_zero_smul', zero_add,
      section_one_smul']
  intro heq
  have htrue := eSecondBianchi_unprojected B P conn hadm (X 0) (X 1) (X 2) (X 2)
  rw [htrue, hK01, hK12, hK20, hbr01, hbr12, hbr20, hbrK01_2, hKx2, h00, h01, hbrz0, hbrz1, hcz0,
    hcz2, hcz1, hc02, hc03, hc22, hc23] at heq
  simp only [AnchoredBundle.EConn.map_zero_left, AnchoredBundle.EConn.map_zero_right] at heq
  have hval := congrArg (fun s ↦ α 2 s x₀) heq
  simp only [map_add, map_sub] at hval
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply, map_zero,
    ContMDiffMap.coe_zero, Pi.zero_apply, horthx 2 2, ↓reduceIte] at hval
  linarith

end PolyProofs

private lemma std2_ortho (i j : Fin 4) :
    std2α i (std2X j) = if i = j then 1 else 0 := by
  ext y
  rw [std2α, std2X, globalFrame_ortho std2_triv0_baseSet std2Basis y i j]
  split_ifs <;> simp

private lemma std2_X2_anchor : std2A.anchorField (std2X 2) = 0 := by
  ext x
  rw [standardCourantAnchored_anchorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  change toEuclid' (globalConstSection std2_triv0_baseSet (std2Basis 2) x).1 = 0
  rw [std2_const_fst, std2Basis_2]

private lemma std2_X3_anchor : std2A.anchorField (std2X 3) = 0 := by
  ext x
  rw [standardCourantAnchored_anchorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  change toEuclid' (globalConstSection std2_triv0_baseSet (std2Basis 3) x).1 = 0
  rw [std2_const_fst, std2Basis_3]

private lemma std2_ker_span
    (s : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯)
    (hs : std2A.anchorField s = 0) (x : EuclideanSpace ℝ (Fin 2)) :
    std2α 0 s x = 0 ∧ std2α 1 s x = 0 := by
  have hsx : (s x).1 = 0 := by
    have h0 := congrArg (· x) hs
    rw [standardCourantAnchored_anchorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply] at h0
    exact h0
  refine ⟨?_, ?_⟩
  · rw [std2α, std2Coord_apply 0 s x]; change (s x).1.ofLp 0 = 0; rw [hsx]; rfl
  · rw [std2α, std2Coord_apply 1 s x]; change (s x).1.ofLp 1 = 0; rw [hsx]; rfl

private lemma std2_anchor_ne_zero : std2A.anchor ≠ 0 := by
  intro ha
  have h0 : std2A.anchorField (std2X 0) 0 = 0 := by
    rw [AnchoredBundle.anchorField_apply, ha]; rfl
  rw [standardCourantAnchored_anchorField_apply] at h0
  have h1 := std2_const_fst std2_triv0_baseSet 0 0
  rw [std2X] at h0
  rw [h0, std2Basis_0] at h1
  exact eucStdVec_ne_zero 2 0 h1.symm

private lemma std2_dual (x : EuclideanSpace ℝ (Fin 2))
    (s : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯) :
    s x = ∑ i : Fin 4, (std2α i s x) • std2X i x :=
  globalFrame_dual_eq_sum std2_triv0_baseSet std2Basis x s

private lemma std2_flat_const
    (u : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯)
    (i : Fin 4) : std2Conn0 u (std2X i) = 0 :=
  globalFrameFlatConn_const_eq_zero std2_triv0_baseSet std2Basis std2A u (std2Basis i)

private lemma std2_flat_ker2
    (s : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯) :
    std2Conn0 (std2X 2) s = 0 :=
  globalFrame_flat_eq_zero_of_anchor_zero std2_triv0_baseSet std2Basis (std2X 2) s std2_X2_anchor

/-- Non-vacuity witness on rank-4 `StandardCourantBundle (𝓡 2) ℝ²`: nontrivial
`LocalPreLeibnizAlgebroid`, nontrivial `LocalityProjector`, and admissible `conn` with
`A.anchor ≠ 0`, `B.locality ≠ 0`, `P.toLinearMap ≠ 0`, `unprojDefect ≠ 0`, and
`eCurvatureTensor ≠ 0`. -/
theorem exists_nontrivial_projected_preLeibniz :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      (B : LocalPreLeibnizAlgebroid A) (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid)
      (conn : A.LinearEConn),
      IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn ∧
      A.anchor ≠ 0 ∧ B.locality ≠ 0 ∧ P.toLinearMap ≠ 0 ∧
      (∃ u v, unprojDefect P conn u v ≠ 0) ∧
      ∃ u v w, eCurvatureTensor B P conn u v w ≠ 0 :=
  ⟨std2A, _, _, _, frame_nontrivial_of std2Conn0 std2α std2X std2_dual std2_ortho
    std2Flat_anchorBracket std2_X2_anchor std2_X3_anchor std2_ker_span std2_flat_const
    std2_flat_ker2 std2_anchor_ne_zero 0⟩

/-- Disproof of printed `ec26` (`main.tex:469`): the second equality prints
`\Gamma(\nabla)^e{}_{d b} L^{a f}{}_{e c} \mathcal{P}^d{}_f` instead of
`\Gamma(\nabla)^e{}_{d b} \mathcal{P}^a{}_f L^{f d}{}_{e c}` (`0 ≠ -1` at `a=0, b=0, c=1`). -/
theorem counterexample_ec26 :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      (B : LocalPreLeibnizAlgebroid A) (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid)
      (conn : A.LinearEConn)
      (α : Fin 4 → EOneForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      (X : Fin 4 → Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
        StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
        StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯),
      IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn ∧
      projModAnholonomyCoeff P conn α X 0 0 0 1 ≠
        eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X 0 0 0 1 -
          ∑ d : Fin 4, ∑ e : Fin 4, ∑ f : Fin 4,
            eConnCoeff conn α X 0 e d 0 * localityCoeff B.locality α X 0 0 f e 1 *
              projectorCoeff P α X 0 d f :=
  ⟨std2A, frameLocalPreLeibniz std2Conn0 std2α std2X std2Flat_anchorBracket std2_X2_anchor,
    frameProj std2Conn0 std2α std2X std2_dual std2Flat_anchorBracket std2_X2_anchor
      std2_X3_anchor std2_ker_span,
    AnchoredBundle.addTensor std2Conn0 (frameD std2α std2X), std2α, std2X,
    frameConn_isAdmissible std2Conn0 std2α std2X std2_dual std2_ortho std2Flat_anchorBracket
      std2_X2_anchor std2_flat_ker2,
    frame_ec26_of std2Conn0 std2α std2X std2_dual std2_ortho std2Flat_anchorBracket std2_X2_anchor
      std2_X3_anchor std2_ker_span std2_flat_const std2_flat_ker2 0⟩

/-- Disproof of printed `ec34`/`pc7` (both top and bottom, `main.tex:670–673`):
- Top (`main.tex:670`): printed `+ ∇_{(1-P)L} w + [[u, v]^∇, w]^∇ + cycl.` differs from
  repaired `eFirstBianchi_unprojected` by `2 • X_3 ≠ 0`.
- Bottom (`main.tex:671–673`): printed `(u, v)` indices and flipped signs on defect terms differ
  from repaired `eSecondBianchi_unprojected` by `X_2 ≠ 0`. -/
theorem counterexample_ec34 :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 2)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      (B : LocalPreLeibnizAlgebroid A) (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid)
      (conn : A.LinearEConn),
      IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn ∧
      (∃ u v w : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
          StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
          StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯,
        eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
            eCurvatureTensor B P conn w u v ≠
          (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn u v w +
              eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
                (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn u v) w +
              conn (unprojDefect P conn u v) w +
              modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w) +
            (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn v w u +
              eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
                (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn v w) u +
              conn (unprojDefect P conn v w) u +
              modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) u) +
            (eCovDerivTorsion B.toLocalAlmostLeibnizAlgebroid conn w u v +
              eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn
                (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn w u) v +
              conn (unprojDefect P conn w u) v +
              modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn w u) v)) ∧
      (∃ u v w w' : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
          StandardCourantFiber (EuclideanSpace ℝ (Fin 2)),
          StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))⟯,
        eCovDerivCurvature B P conn u v w w' + eCovDerivCurvature B P conn v w u w' +
            eCovDerivCurvature B P conn w u v w' ≠
          (eCurvatureTensor B P conn u
                (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn v w) w' +
              conn u (conn (unprojDefect P conn u v) w') -
              conn (unprojDefect P conn u v) (conn u w') -
              conn (unprojDefect P conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) u) w' +
              conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w) w') +
            (eCurvatureTensor B P conn v
                (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn w u) w' +
              conn v (conn (unprojDefect P conn v w) w') -
              conn (unprojDefect P conn v w) (conn v w') -
              conn (unprojDefect P conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn w u) v) w' +
              conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) u) w') +
            (eCurvatureTensor B P conn w
                (eTorsionOp B.toLocalAlmostLeibnizAlgebroid conn u v) w' +
              conn w (conn (unprojDefect P conn w u) w') -
              conn (unprojDefect P conn w u) (conn w w') -
              conn (unprojDefect P conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) w) w' +
              conn (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn
                (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn w u) v) w')) :=
  ⟨std2A, _, _, _,
    frameConn_isAdmissible std2Conn0 std2α std2X std2_dual std2_ortho std2Flat_anchorBracket
      std2_X2_anchor std2_flat_ker2,
    ⟨std2X 0, std2X 1, std2X 2,
      frame_ec34_top_of std2Conn0 std2α std2X std2_dual std2_ortho std2Flat_anchorBracket
        std2_X2_anchor std2_X3_anchor std2_ker_span std2_flat_const std2_flat_ker2 0⟩,
    ⟨std2X 0, std2X 1, std2X 2, std2X 2,
      frame_ec34_bot_of std2Conn0 std2α std2X std2_dual std2_ortho std2Flat_anchorBracket
        std2_X2_anchor std2_X3_anchor std2_ker_span std2_flat_const std2_flat_ker2 0⟩⟩

end FrameWitnessBuilder

section AssocAndProjBianchiErrata

private lemma tan3_errata_ec42_ec50_of
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V I]
    (α : Fin 3 → EOneForm I F V) (X : Fin 3 → Cₛ^∞⟮I; F, V⟯)
    (horth : ∀ i j : Fin 3, α i (X j) = if i = j then 1 else 0) (x₀ : M) :
    ∃ (B : LocalPreLeibnizAlgebroid (zeroAnchorAnchored (I := I) F V))
      (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid)
      (conn : (zeroAnchorAnchored (I := I) F V).LinearEConn)
      (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn),
      (∃ (Ω : EForm I F V 1) (u v w : Cₛ^∞⟮I; F, V⟯),
        projEExtDeriv B P conn hadm (projEExtDeriv B P conn hadm Ω) ![u, v, w] ≠
          Ω ![bracketAssoc (projModifiedBracket P conn) u v w]) ∧
      (∃ u v w : Cₛ^∞⟮I; F, V⟯,
        eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
            eCurvatureTensor B P conn w u v ≠
          (eCovDerivProjTorsion B P conn u v w +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn u v) w +
              projModifiedBracket P conn (projModifiedBracket P conn u v) w) +
            (eCovDerivProjTorsion B P conn v w u +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn v w) u +
              projModifiedBracket P conn (projModifiedBracket P conn v w) u) +
            (eCovDerivProjTorsion B P conn w u v +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn w u) v +
              projModifiedBracket P conn (projModifiedBracket P conn w u) v)) := by
  let brFun : Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯ :=
    fun u v ↦ (α 1 u * α 2 v - α 2 u * α 1 v) • X 0 +
      (α 0 u * α 1 v - α 1 u * α 0 v) • X 1
  let br : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
    LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ brFun
      (fun _ _ _ ↦ by simp only [brFun, map_add, add_mul, add_smul, sub_smul]; abel)
      (fun f u v ↦ by
        simp only [brFun, map_smul, smul_eq_mul, smul_add, smul_smul]
        refine congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring)))
      (fun _ _ _ ↦ by simp only [brFun, map_add, mul_add, add_smul, sub_smul]; abel)
      (fun f u v ↦ by
        simp only [brFun, map_smul, smul_eq_mul, smul_add, smul_smul]
        refine congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring)))
  let B : LocalPreLeibnizAlgebroid (zeroAnchorAnchored (I := I) F V) :=
    { bracket := LinearMap.mk₂ ℝ (fun u v ↦ br u v)
        (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by rw [LinearMapClass.map_smul_of_tower, LinearMap.smul_apply])
        (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by rw [LinearMapClass.map_smul_of_tower])
      bracket_smul_right u v f := by
        simp only [LinearMap.mk₂_apply, zeroAnchor_anchorDeriv, zero_smul, zero_add]
        exact LinearMap.map_smul (br u) f v
      locality := 0
      bracket_smul_left f u v := by
        simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, zeroAnchor_anchorDeriv,
          neg_zero, zero_smul, zero_add, zeroAnchor_anchorCoboundary, map_zero]
        exact (add_zero _).symm
      anchor_bracket u v := by
        simp only [LinearMap.mk₂_apply, zeroAnchor_anchorField, map_zero] }
  let P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid :=
    { toLinearMap := LinearMap.id
      proj_locality_mem_ker _ _ _ := zeroAnchor_anchorField F V _
      proj_eq_of_mem_ker _ _ := rfl }
  let conn : (zeroAnchorAnchored (I := I) F V).LinearEConn :=
    { nabla := 0
      nabla_smul u f v := by simp [zeroAnchor_anchorDeriv] }
  have hbr_def (u v) : B.bracket u v = brFun u v := rfl
  have hloc_def : B.locality = 0 := rfl
  have hconn_def (a b) : conn a b = 0 := rfl
  have hP_def : P.toLinearMap = LinearMap.id := rfl
  have hP0 : P.projLocality = 0 := by
    refine LinearMap.ext fun β ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    rw [LocalityProjector.projLocality_apply, hP_def, LinearMap.id_apply, hloc_def]
  have hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn := by
    rw [isAdmissibleConn_iff]
    intro u v
    rw [hbr_def, hbr_def, hloc_def, traceContractL_zero_L, traceContractL_zero_L, add_zero]
    simp only [brFun]
    refine ContMDiffSection.ext fun x ↦ ?_
    have hcoef0 : ((α 1 u * α 2 v - α 2 u * α 1 v) + (α 1 v * α 2 u - α 2 v * α 1 u)) x = 0 := by
      change (α 1 u x * α 2 v x - α 2 u x * α 1 v x) +
        (α 1 v x * α 2 u x - α 2 v x * α 1 u x) = 0
      ring
    have hcoef1 : ((α 0 u * α 1 v - α 1 u * α 0 v) + (α 0 v * α 1 u - α 1 v * α 0 u)) x = 0 := by
      change (α 0 u x * α 1 v x - α 1 u x * α 0 v x) +
        (α 0 v x * α 1 u x - α 1 v x * α 0 u x) = 0
      ring
    have hre :
        ((α 1 u * α 2 v - α 2 u * α 1 v) • X 0 + (α 0 u * α 1 v - α 1 u * α 0 v) • X 1 +
          ((α 1 v * α 2 u - α 2 v * α 1 u) • X 0 + (α 0 v * α 1 u - α 1 v * α 0 u) • X 1)) x =
        ((α 1 u * α 2 v - α 2 u * α 1 v) + (α 1 v * α 2 u - α 2 v * α 1 u)) x • X 0 x +
          ((α 0 u * α 1 v - α 1 u * α 0 v) + (α 0 v * α 1 u - α 1 v * α 0 u)) x • X 1 x := by
      simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
        ContMDiffMap.coe_add]
      module
    rw [hre, hcoef0, hcoef1, zero_smul, zero_smul, add_zero, ContMDiffSection.coe_zero,
      Pi.zero_apply]
  have hbrX (i j : Fin 3) :
      B.bracket (X i) (X j) =
        if i = 1 ∧ j = 2 then X 0
        else if i = 2 ∧ j = 1 then -X 0
        else if i = 0 ∧ j = 1 then X 1
        else if i = 1 ∧ j = 0 then -X 1
        else 0 := by
    rw [hbr_def]; dsimp only [brFun]; simp only [horth]; fin_cases i <;> fin_cases j <;> simp
  have hassoc : bracketAssoc B.bracket (X 0) (X 1) (X 2) = -X 0 := by
    have h12 : B.bracket (X 1) (X 2) = X 0 := by rw [hbrX 1 2]; simp
    have h01 : B.bracket (X 0) (X 1) = X 1 := by rw [hbrX 0 1]; simp
    have h02 : B.bracket (X 0) (X 2) = 0 := by rw [hbrX 0 2]; simp
    have h00 : B.bracket (X 0) (X 0) = 0 := by rw [hbrX 0 0]; simp
    rw [bracketAssoc_def, h12, h00, h01, h12, h02, map_zero, zero_sub, sub_zero]
  have hmod : projModifiedBracket P conn = B.bracket := by
    ext u v x
    rw [projModifiedBracket_apply, hP0, traceContractL_zero_L, sub_zero]
  refine ⟨B, P, conn, hadm, ⟨eFormOneEquiv.symm (α 0), X 0, X 1, X 2, fun heq ↦ ?_⟩,
    ⟨X 0, X 1, X 2, fun heq ↦ ?_⟩⟩
  · have hsq :
        projEExtDeriv B P conn hadm
            (projEExtDeriv B P conn hadm (eFormOneEquiv.symm (α 0))) ![X 0, X 1, X 2] =
          -(eFormOneEquiv.symm (α 0))
            ![bracketAssoc (projModifiedBracket P conn) (X 0) (X 1) (X 2)] := by
      rw [projEExtDeriv_def, projEExtDeriv_def]
      simpa only [projModifiedPreLie_bracket] using
        bracketExtDeriv_sq_one_form (projModifiedPreLie B P conn hadm)
          (eFormOneEquiv.symm (α 0)) (X 0) (X 1) (X 2)
    rw [hsq, hmod, hassoc, eFormOneEquiv_symm_apply, Matrix.cons_val_zero, map_neg, neg_neg] at heq
    have h00 : α 0 (X 0) x₀ = 1 := by rw [horth 0 0]; simp
    have hval := congrArg (· x₀) heq
    rw [ContMDiffMap.coe_neg, Pi.neg_apply, h00] at hval
    linarith
  · have hT (a b) : eProjTorsionOp B P conn a b = -B.bracket a b := by
      rw [eProjTorsionOp_apply, hmod, hconn_def, hconn_def, sub_self, zero_sub]
    have hcov (a b c) : eCovDerivProjTorsion B P conn a b c = 0 := by
      rw [eCovDerivProjTorsion_def, hconn_def, hconn_def, hconn_def, map_zero, LinearMap.zero_apply,
        map_zero, sub_zero, sub_zero]
    have hR (a b c) : eCurvatureTensor B P conn a b c = 0 := by
      rw [eCurvatureTensor_apply, eCurvatureOp_apply, hconn_def, hconn_def, hconn_def, sub_self,
        sub_zero]
    have hTT (a b c) :
        eProjTorsionOp B P conn (eProjTorsionOp B P conn a b) c = B.bracket (B.bracket a b) c := by
      rw [hT, hT, map_neg, LinearMap.neg_apply, neg_neg]
    have hanti (a b) : B.bracket a b = -B.bracket b a := by
      have hanti0 := projModifiedBracket_antisymm B P hadm a b
      rw [hmod] at hanti0
      exact hanti0
    have hcyc := cyclic_bracket_eq_neg_bracketAssoc B.bracket hanti (X 0) (X 1) (X 2)
    rw [hassoc, neg_neg] at hcyc
    rw [hR, hR, hR, zero_add, zero_add, hcov, hcov, hcov, zero_add, zero_add, zero_add,
      hTT, hTT, hTT, hmod] at heq
    have hval := congrArg (fun s ↦ α 0 s x₀) heq
    have hcyc0 := congrArg (fun s ↦ α 0 s x₀) hcyc
    have h00 : α 0 (X 0) x₀ = 1 := by rw [horth 0 0]; simp
    simp only [map_add, map_zero, ContMDiffMap.coe_add, ContMDiffMap.coe_zero, Pi.add_apply,
      Pi.zero_apply, h00] at hval hcyc0
    linarith

private lemma tan3_errata_ec42_ec50 :
    ∃ (B : LocalPreLeibnizAlgebroid
        (zeroAnchorAnchored (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (EuclideanSpace ℝ (Fin 3))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _)))
      (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid)
      (conn : (zeroAnchorAnchored (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace ℝ (Fin 3))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) → Type _)).LinearEConn)
      (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn),
      (∃ (Ω : EForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _) 1)
        (u v w : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)); EuclideanSpace ℝ (Fin 3),
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _)⟯),
        projEExtDeriv B P conn hadm (projEExtDeriv B P conn hadm Ω) ![u, v, w] ≠
          Ω ![bracketAssoc (projModifiedBracket P conn) u v w]) ∧
      (∃ u v w : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)); EuclideanSpace ℝ (Fin 3),
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _)⟯,
        eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
            eCurvatureTensor B P conn w u v ≠
          (eCovDerivProjTorsion B P conn u v w +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn u v) w +
              projModifiedBracket P conn (projModifiedBracket P conn u v) w) +
            (eCovDerivProjTorsion B P conn v w u +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn v w) u +
              projModifiedBracket P conn (projModifiedBracket P conn v w) u) +
            (eCovDerivProjTorsion B P conn w u v +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn w u) v +
              projModifiedBracket P conn (projModifiedBracket P conn w u) v)) := by
  let α := fun i ↦ globalCoordOneForm (tangent_triv0_baseSet 3) tan3Basis i
  let X := fun i ↦ globalConstSection (tangent_triv0_baseSet 3) (tan3Basis i)
  have horth (i j : Fin 3) : α i (X j) = if i = j then 1 else 0 := by
    ext y; rw [globalFrame_ortho (tangent_triv0_baseSet 3) tan3Basis y i j]; split_ifs <;> simp
  exact tan3_errata_ec42_ec50_of α X horth 0

/-- Disproof of printed `ec42` (`main.tex:744`): the printed sign omits `-`, whereas on `ℝ³`
with a zero-anchor pre-Lie bracket we have `(\hat{d}(\nabla)^2 e^0)(X_0, X_1, X_2) = 1 ≠ -1`. -/
theorem counterexample_ec42 :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _))
      (B : LocalPreLeibnizAlgebroid A) (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid)
      (conn : A.LinearEConn)
      (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
      (Ω : EForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _) 1)
      (u v w : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)); EuclideanSpace ℝ (Fin 3),
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _)⟯),
      projEExtDeriv B P conn hadm (projEExtDeriv B P conn hadm Ω) ![u, v, w] ≠
        Ω ![bracketAssoc (projModifiedBracket P conn) u v w] := by
  obtain ⟨B, P, conn, hadm, hec42, -⟩ := tan3_errata_ec42_ec50
  exact ⟨_, B, P, conn, hadm, hec42⟩

/-- Disproof of printed `ec50`/`pc10` top (`main.tex:834`): printed `+ [[u, v]_E^{\hat{\nabla}}, w]`
differs from repaired `eFirstBianchi_projected` by `2 • X_0 ≠ 0`. -/
theorem counterexample_ec50 :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _))
      (B : LocalPreLeibnizAlgebroid A) (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid)
      (conn : A.LinearEConn),
      IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn ∧
      ∃ u v w : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)); EuclideanSpace ℝ (Fin 3),
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) → Type _)⟯,
        eCurvatureTensor B P conn u v w + eCurvatureTensor B P conn v w u +
            eCurvatureTensor B P conn w u v ≠
          (eCovDerivProjTorsion B P conn u v w +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn u v) w +
              projModifiedBracket P conn (projModifiedBracket P conn u v) w) +
            (eCovDerivProjTorsion B P conn v w u +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn v w) u +
              projModifiedBracket P conn (projModifiedBracket P conn v w) u) +
            (eCovDerivProjTorsion B P conn w u v +
              eProjTorsionOp B P conn (eProjTorsionOp B P conn w u) v +
              projModifiedBracket P conn (projModifiedBracket P conn w u) v) := by
  obtain ⟨B, P, conn, hadm, -, hec50⟩ := tan3_errata_ec42_ec50
  exact ⟨_, B, P, conn, hadm, hec50⟩

end AssocAndProjBianchiErrata

end Papers.arxiv_2108_10199
