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
# Source-Errata Counterexamples (`pc2`, `pc3`, `ec19b`, `ec31`)

Constructs compiling counterexamples on genuine Euclidean manifolds for the local-bracket,
anholonomy, and metric-compatibility source discrepancies in `arXiv:2108.10199` (`main.tex`):

- `counterexample_pc2_without_ec5` (`main.tex:373`, `pc2`)
- `counterexample_pc3_without_ec5` (`main.tex:481`, `pc3`)
- `counterexample_ec19b` (`main.tex:400`, `ec19b`)
- `counterexample_ec31_deg_zero` (`main.tex:593, 620`, `ec31`/`pc5` at `p_paper = 1`)
- `counterexample_ec31_deg_one` (`main.tex:593, 620`, `ec31`/`pc5` at `p_paper = 2`)
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section Helpers

private abbrev toEuclid' {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) : EuclideanSpace ℝ (Fin d) := v

private def coordOneFormEuclid (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ 0
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)

private lemma coordOneFormEuclid_apply (d : ℕ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    coordOneFormEuclid d i ![v] = v.ofLp i := by
  rw [coordOneFormEuclid, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rfl

private def std1EquivFun :
    StandardCourantFiber (EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1.ofLp 0, p.2 ![eucStdVec 1 0]]
  invFun c := (c 0 • eucStdVec 1 0, c 1 • coordOneFormEuclid 1 0)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i
      simp [eucStdVec_ofLp]
    · ext w
      have hw1 : w = ![w 0] := by ext i; fin_cases i; rfl
      have hvec : w = Function.update ![eucStdVec 1 0] 0 ((w 0).ofLp 0 • eucStdVec 1 0) := by
        ext i j; fin_cases i; fin_cases j
        simp [eucStdVec_ofLp]
      have hu : Function.update ![eucStdVec 1 0] 0 (eucStdVec 1 0) = ![eucStdVec 1 0] := by
        ext i; fin_cases i; rfl
      have hp : p.2 w = (w 0).ofLp 0 * p.2 ![eucStdVec 1 0] := by
        conv_lhs => rw [hvec]
        rw [p.2.map_update_smul, hu, smul_eq_mul]
      change (p.2 ![eucStdVec 1 0] • coordOneFormEuclid 1 0) w = p.2 w
      rw [hp, ContinuousAlternatingMap.smul_apply, hw1, coordOneFormEuclid_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_comm]
  right_inv c := by
    ext i; fin_cases i
    · simp [eucStdVec_ofLp]
    · simp [coordOneFormEuclid_apply, eucStdVec_ofLp]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp [smul_eq_mul]

private def std1Basis : Basis (Fin 2) ℝ (StandardCourantFiber (EuclideanSpace ℝ (Fin 1))) :=
  Basis.ofEquivFun std1EquivFun

private lemma std1Basis_zero : std1Basis 0 = (eucStdVec 1 0, 0) := by
  apply std1Basis.repr.injective; ext j
  rw [Basis.repr_self, std1Basis, Basis.ofEquivFun_repr_apply, Finsupp.single_apply]
  fin_cases j
  · simp [std1EquivFun, eucStdVec_ofLp]
  · simp [std1EquivFun]

private lemma std1Basis_one : std1Basis 1 = (0, coordOneFormEuclid 1 0) := by
  apply std1Basis.repr.injective; ext j
  rw [Basis.repr_self, std1Basis, Basis.ofEquivFun_repr_apply, Finsupp.single_apply]
  fin_cases j
  · simp [std1EquivFun]
  · simp [std1EquivFun, coordOneFormEuclid_apply, eucStdVec_ofLp]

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

private lemma standardCourantAnchored_anchorField_apply
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (u : Cₛ^∞⟮I; StandardCourantFiber E, StandardCourantBundle I M⟯) (x : M) :
    (standardCourantAnchored I M).anchorField u x = (u x).1 := by
  rw [standardCourantAnchored_anchorField, TauCeti.courantAnchor_apply,
    standardCourantSectionEquiv_apply_fst]

private lemma higherCourantAnchored_anchorField_apply
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {p : ℕ}
    (u : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) (x : M) :
    (higherCourantAnchored I M p).anchorField u x = (u x).1 := by
  rw [higherCourantAnchored_anchorField, higherCourantSectionEquiv_apply_fst]

private lemma section_zero_smul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (s : Cₛ^∞⟮I; F, V⟯) : (0 : C^∞⟮I, M; ℝ⟯) • s = 0 := zero_smul _ _

private lemma section_one_smul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (s : Cₛ^∞⟮I; F, V⟯) : (1 : C^∞⟮I, M; ℝ⟯) • s = s := one_smul _ _

private lemma section_smul_apply_zero_left {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    {f : C^∞⟮I, M; ℝ⟯} (s : Cₛ^∞⟮I; F, V⟯) {x : M} (hf : f x = 0) :
    (f • s) x = 0 := by
  rw [ContMDiffSection.smul_apply, hf, zero_smul]

private lemma eConn_leibniz_apply_zero_of {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {A : AnchoredBundle I F V} (conn : A.LinearEConn)
    (w : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (u : Cₛ^∞⟮I; F, V⟯) (x : M)
    (hd : A.anchorDeriv w f x = 0) (hf : f x = 0) :
    conn w (f • u) x = 0 := by
  rw [conn.leibniz, ContMDiffSection.coe_add, Pi.add_apply,
    section_smul_apply_zero_left u hd, section_smul_apply_zero_left (conn w u) hf, add_zero]

private lemma higherCourantSectionEquiv_apply_symm {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p : ℕ}
    (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × SmoothForm I M ℝ (p + 1)) :
    higherCourantSectionEquiv (I := I) (M := M) (p := p)
      (higherCourantSectionEquiv.symm e) = e :=
  LinearEquiv.apply_symm_apply _ _

end Helpers

section ErrataPC2PC3

private lemma standardCourant_almostDull_pair_eq_zero
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (D : AlmostDullAlgebroid (standardCourantAnchored I M))
    (hD : D.bracket = (standardCourant I M).bracket) (f : C^∞⟮I, M; ℝ⟯)
    (u₀ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    TauCeti.courantPairing (u₀, (0 : SmoothForm I M ℝ 1)) (TauCeti.courantDiffLift f) •
      TauCeti.courantDiffLift f = 0 := by
  let u := standardCourantSectionEquiv.symm (u₀, (0 : SmoothForm I M ℝ 1))
  let v := standardCourantSectionEquiv.symm (TauCeti.courantDiffLift f)
  have h1 := congrArg standardCourantSectionEquiv (D.bracket_smul_left f u v)
  rw [hD, standardCourant_bracket, LinearEquiv.apply_symm_apply, map_add,
    LinearEquiv.map_smul, LinearEquiv.map_smul, standardCourant_bracket,
    LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, TauCeti.dorfmanBracket_smul_left,
    standardCourantAnchored_anchorDeriv, LinearEquiv.apply_symm_apply] at h1
  have hsub :
      f • TauCeti.dorfmanBracket (u₀, (0 : SmoothForm I M ℝ 1)) (TauCeti.courantDiffLift f) -
          vectorFieldDerivation (TauCeti.courantAnchor (TauCeti.courantDiffLift f)) f •
            (u₀, (0 : SmoothForm I M ℝ 1)) +
          TauCeti.courantPairing (u₀, (0 : SmoothForm I M ℝ 1)) (TauCeti.courantDiffLift f) •
            TauCeti.courantDiffLift f =
        (-vectorFieldDerivation (TauCeti.courantAnchor (TauCeti.courantDiffLift f)) f) •
            (u₀, (0 : SmoothForm I M ℝ 1)) +
          f • TauCeti.dorfmanBracket (u₀, (0 : SmoothForm I M ℝ 1))
            (TauCeti.courantDiffLift f) := h1
  rw [sub_eq_add_neg, neg_smul, add_comm (f • _) _] at hsub
  exact add_left_cancel (hsub.trans (add_zero _).symm)

private lemma standardCourant_bracket_not_almostDull :
    ¬ ∃ D : AlmostDullAlgebroid (standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))),
      D.bracket = (standardCourant 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))).bracket := by
  rintro ⟨D, hD⟩
  let u₀ : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)); EuclideanSpace ℝ (Fin 1),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) → Type _)⟯ :=
    globalConstSection (tangent_triv0_baseSet 1) (eucStdVec 1 0)
  let f := eucCoordFun 1 0
  have hpair := standardCourant_almostDull_pair_eq_zero D hD f u₀
  have hval := congrArg (fun p : TauCeti.GeneralizedTangentSection
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) ↦ p.2.1 0 ![u₀ 0]) hpair
  have hp :
      TauCeti.courantPairing (u₀, (0 : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)) ℝ 1)) (TauCeti.courantDiffLift f) 0 = 1 := by
    rw [TauCeti.courantPairing_courantDiffLift_right,
      ContMDiffSection.vectorFieldDerivation_apply_apply, mvfderiv_eq_fderiv]
    have hf : ⇑f =
        ⇑(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
      ext y; rw [eucCoordFun_apply]; rfl
    rw [hf, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
      TauCeti.courantAnchor_apply, globalConstSection_apply, tangent_triv0_symm]
    simp [eucStdVec_ofLp]
  have hd : (TauCeti.courantDiffLift f).2.1 0 ![u₀ 0] = 1 := by
    rw [TauCeti.courantDiffLift_snd, eucCoordFun_mextDeriv,
      NormedSpace.fromTangentSpace_apply, globalConstSection_apply, tangent_triv0_symm]
    simp [eucStdVec_ofLp]
  change (TauCeti.courantPairing (u₀, 0) (TauCeti.courantDiffLift f) •
      (TauCeti.courantDiffLift f).2).1 0 ![u₀ 0] = 0 at hval
  rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, hp, hd, one_mul] at hval
  exact one_ne_zero hval

/-- Disproof of printed `pc2` (`main.tex:373`) without `ec5`: taking `B` from `standardCourant`
on `ℝ¹` with `L = 0` (`B` fails `ec5` for `L = 0`), the modified bracket is not almost-dull. -/
theorem counterexample_pc2_without_ec5 :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 1)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (B : AlmostLeibnizAlgebroid A)
      (L : LocalityOp 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 1)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (conn : A.LinearEConn),
      ¬ ∃ D : AlmostDullAlgebroid A, D.bracket = modifiedBracket B L conn := by
  refine ⟨standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)),
    (standardCourant 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).toAlmostLeibnizAlgebroid,
    0,
    globalFrameFlatConn (higherCourant_triv0_baseSet 1 0) std1Basis
      (standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))), ?_⟩
  rintro ⟨D, hD⟩
  refine standardCourant_bracket_not_almostDull ⟨D, ?_⟩
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [hD, modifiedBracket_apply, traceContractL_zero_L, sub_zero]

/-- Disproof of printed `pc3` (`main.tex:481`) without `ec5`: taking `B` from `standardCourant`
on `ℝ¹` (`PreLeibnizAlgebroid`) with `L = 0`, `P = id`, `B.bracket - P (traceContractL 0 conn)` is
not a pre-dull algebroid. -/
theorem counterexample_pc3_without_ec5 :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 1)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (B : PreLeibnizAlgebroid A)
      (L : LocalityOp 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 1)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (P : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1));
          StandardCourantFiber (EuclideanSpace ℝ (Fin 1)),
          StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))⟯ →ₗ[
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), EuclideanSpace ℝ (Fin 1); ℝ⟯]
        Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1));
          StandardCourantFiber (EuclideanSpace ℝ (Fin 1)),
          StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))⟯)
      (conn : A.LinearEConn),
      (∀ α u v, A.anchorField (P (L α u v)) = 0) ∧
      (∀ s, A.anchorField s = 0 → P s = s) ∧
      ¬ ∃ D : PreDullAlgebroid A,
        ∀ u v, D.bracket u v = B.bracket u v - P (traceContractL L conn u v) := by
  refine ⟨standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)),
    ⟨(standardCourant 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))).toAlmostLeibnizAlgebroid,
      (standardCourant 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))).anchor_bracket⟩,
    0, LinearMap.id,
    globalFrameFlatConn (higherCourant_triv0_baseSet 1 0) std1Basis
      (standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))),
    fun _ _ _ ↦ by simp, fun _ _ ↦ rfl, ?_⟩
  rintro ⟨D, hD⟩
  refine standardCourant_bracket_not_almostDull ⟨D.toAlmostDullAlgebroid, ?_⟩
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  change D.bracket u v = (standardCourant 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1))).bracket u v
  rw [hD u v, LinearMap.id_apply, traceContractL_zero_L, sub_zero]

end ErrataPC2PC3

section ErratumEC19b

private lemma std1_ortho (i j : Fin 2) :
    globalCoordOneForm (higherCourant_triv0_baseSet 1 0) std1Basis i
        (globalConstSection (higherCourant_triv0_baseSet 1 0) (std1Basis j)) =
      if i = j then 1 else 0 := by
  ext y
  rw [globalFrame_ortho (higherCourant_triv0_baseSet 1 0) std1Basis y i j]
  split_ifs <;> simp

private lemma counterexample_ec19b_of_frame
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V I]
    {A : AnchoredBundle I F V} (conn₀ : A.LinearEConn)
    (α : Fin 2 → EOneForm I F V) (X : Fin 2 → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ x (s : Cₛ^∞⟮I; F, V⟯), s x = ∑ i, (α i s x) • X i x)
    (horth : ∀ i j : Fin 2, α i (X j) = if i = j then 1 else 0)
    (hker : ∀ s, conn₀ (X 1) s = 0) (hconst : ∀ u (i : Fin 2), conn₀ u (X i) = 0) (x₀ : M) :
    ∃ (B : AlmostLeibnizAlgebroid A) (L : LocalityOp I F V) (conn' : A.LinearEConn),
      IsAdmissibleConn B L conn' ∧
      (∀ u v, traceContractL L conn' u v = traceContractL L conn' v u) ∧
      eAnholonomyCoeff B α X x₀ 0 1 1 - modAnholonomyCoeff B L conn' α X x₀ 0 1 1 ≠
        ∑ d : Fin 2, ∑ e : Fin 2,
          eConnCoeff conn' α X x₀ d 0 1 * localityCoeff L α X x₀ e 0 d 1 := by
  let D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
    LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun w u ↦ (α 1 w * α 1 u) • X 0)
      (fun _ _ _ ↦ by simp only [map_add, add_mul, add_smul])
      (fun f w u ↦ by simp only [map_smul, smul_eq_mul, mul_assoc, mul_smul])
      (fun _ _ _ ↦ by simp only [map_add, mul_add, add_smul])
      (fun f w u ↦ by simp only [map_smul, smul_eq_mul, mul_left_comm (α 1 w) f, mul_smul])
  let L : LocalityOp I F V :=
    { toFun β := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (fun w z ↦ (β (X 1) * α 0 w * α 1 z) • X 0)
        (fun _ _ _ ↦ by simp only [map_add, mul_add, add_mul, add_smul])
        (fun f w z ↦ by
          simp only [map_smul, smul_eq_mul, mul_left_comm (β (X 1)) f, mul_assoc, mul_smul])
        (fun _ _ _ ↦ by simp only [map_add, mul_add, add_smul])
        (fun f w z ↦ by
          simp only [map_smul, smul_eq_mul, mul_left_comm (β (X 1) * α 0 w) f, mul_smul])
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.mk₂_apply, LinearMap.add_apply, add_mul, add_smul]
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, mul_smul] }
  let conn' := AnchoredBundle.addTensor conn₀ D
  let B := (bracketFromConnTraceContract L conn').toAlmostLeibnizAlgebroid
  have hD (w u) : D w u = (α 1 w * α 1 u) • X 0 := rfl
  have hL (β w z) : L β w z = (β (X 1) * α 0 w * α 1 z) • X 0 := rfl
  have hsymm (u v) : traceContractL L conn' u v = traceContractL L conn' v u := by
    refine ContMDiffSection.ext fun x ↦ ?_
    rw [traceContractL_eq_sum_at L conn' u v α X (hdual x),
      traceContractL_eq_sum_at L conn' v u α X (hdual x), Fin.sum_univ_two, Fin.sum_univ_two]
    have hconn0 (s) : conn' (X 1) s = α 1 s • X 0 := by
      rw [AnchoredBundle.addTensor_apply, hker, zero_add, hD, horth 1 1]
      simp only [Fin.isValue, ↓reduceIte, one_mul]
    have hL0 (w z) : L (α 0) w z = 0 := by
      rw [hL, horth 0 1]
      simp only [Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, section_zero_smul]
    have hL1 (a b) : L (α 1) (conn' (X 1) a) b = (α 1 a * α 1 b) • X 0 := by
      rw [hconn0, hL, horth 1 1]
      simp only [Fin.isValue, ↓reduceIte, one_mul, map_smul, horth 0 0, smul_eq_mul, mul_one]
    simp only [hL0, hL1, ContMDiffSection.coe_zero, Pi.zero_apply, zero_add,
      mul_comm (α 1 u) (α 1 v)]
  refine ⟨B, L, conn', isAdmissibleConn_bracketFromConnTraceContract L conn', hsymm, ?_⟩
  have hlhs :
      eAnholonomyCoeff B α X x₀ 0 1 1 - modAnholonomyCoeff B L conn' α X x₀ 0 1 1 = 1 := by
    rw [modAnholonomyCoeff_localFrame B L conn' α X (hdual x₀) 0 1 1]
    have hc0 (d e : Fin 2) :
        eConnCoeff conn' α X x₀ e d 1 = (if d = 1 then 1 else 0) * (if e = 0 then 1 else 0) := by
      rw [eConnCoeff_def, AnchoredBundle.addTensor_apply, hconst, zero_add, hD, map_smul,
        smul_eq_mul, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply,
        horth 1 d, horth 1 1, horth e 0]
      fin_cases d <;> fin_cases e <;> norm_num
    have hl0 (d e : Fin 2) :
        localityCoeff L α X x₀ 0 d e 1 = (if d = 1 then 1 else 0) * (if e = 0 then 1 else 0) := by
      rw [localityCoeff_def, hL, map_smul, smul_eq_mul, ContMDiffMap.coe_mul,
        ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
        horth d 1, horth 0 e, horth 1 1, horth 0 0]
      fin_cases d <;> fin_cases e <;> norm_num
    have hs :
        ∑ d : Fin 2, ∑ e : Fin 2,
          eConnCoeff conn' α X x₀ e d 1 * localityCoeff L α X x₀ 0 d e 1 = 1 := by
      simp only [hc0, hl0, Fin.sum_univ_two, Fin.isValue]; norm_num
    linarith
  have hrhs :
      ∑ d : Fin 2, ∑ e : Fin 2,
        eConnCoeff conn' α X x₀ d 0 1 * localityCoeff L α X x₀ e 0 d 1 = 0 := by
    refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    have hc : eConnCoeff conn' α X x₀ d 0 1 = 0 := by
      rw [eConnCoeff_def, AnchoredBundle.addTensor_apply, hconst, zero_add, hD, map_smul,
        smul_eq_mul, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply,
        horth 1 0]
      simp
    rw [hc, zero_mul]
  rw [hlhs, hrhs]; norm_num

/-- Disproof of printed `ec19b` (`main.tex:400`): on `StandardCourantBundle (𝓡 1) ℝ¹` with
symmetric contraction `traceContractL L conn'`, the printed contraction
`∑ d e, Γ(∇')^d_{0 1} L^{e 0}_{d 1} = 0 ≠ 1 = γ^0_{1 1} - γ(∇')^0_{1 1}`. -/
theorem counterexample_ec19b :
    ∃ (A : AnchoredBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 1)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (B : AlmostLeibnizAlgebroid A)
      (L : LocalityOp 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 1)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (conn' : A.LinearEConn)
      (α : Fin 2 → EOneForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (StandardCourantFiber (EuclideanSpace ℝ (Fin 1)))
        (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))
      (X : Fin 2 → Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1));
        StandardCourantFiber (EuclideanSpace ℝ (Fin 1)),
        StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))⟯),
      IsAdmissibleConn B L conn' ∧
      (∀ u v, traceContractL L conn' u v = traceContractL L conn' v u) ∧
      eAnholonomyCoeff B α X 0 0 1 1 - modAnholonomyCoeff B L conn' α X 0 0 1 1 ≠
        ∑ d : Fin 2, ∑ e : Fin 2,
          eConnCoeff conn' α X 0 d 0 1 * localityCoeff L α X 0 e 0 d 1 := by
  let huni := higherCourant_triv0_baseSet 1 0
  let X : Fin 2 → Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1));
      StandardCourantFiber (EuclideanSpace ℝ (Fin 1)),
      StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))⟯ :=
    fun i ↦ globalConstSection huni (std1Basis i)
  let α : Fin 2 → EOneForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (StandardCourantFiber (EuclideanSpace ℝ (Fin 1)))
      (StandardCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
    fun i ↦ globalCoordOneForm huni std1Basis i
  let A := standardCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let conn₀ := globalFrameFlatConn huni std1Basis A
  have hX1_anchor : A.anchorField (X 1) = 0 := by
    ext x
    rw [standardCourantAnchored_anchorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
    change (globalConstSection huni (std1Basis 1) x).1 = 0
    rw [globalConstSection_apply, std1Basis_one, higherCourant_triv0_symm]; rfl
  obtain ⟨B, L, conn', h⟩ := counterexample_ec19b_of_frame conn₀ α X
    (fun x s ↦ globalFrame_dual_eq_sum huni std1Basis x s) std1_ortho
    (fun s ↦ globalFrame_flat_eq_zero_of_anchor_zero huni std1Basis (X 1) s hX1_anchor)
    (fun u i ↦ globalFrameFlatConn_const_eq_zero huni std1Basis A u (std1Basis i)) 0
  exact ⟨A, B, L, conn', α, X, h⟩

end ErratumEC19b

section ErratumEC31

private def hc01Basis :
    Basis (Fin 2) ℝ (HigherCourantFiber (EuclideanSpace ℝ (Fin 1)) 0) :=
  Basis.ofEquivFun std1EquivFun

private lemma hc01Basis_zero : hc01Basis 0 = (eucStdVec 1 0, 0) := std1Basis_zero

private lemma hc01Basis_one : hc01Basis 1 = (0, coordOneFormEuclid 1 0) := std1Basis_one

private lemma hc01Coord_inclVec_one
    (Z : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)); EuclideanSpace ℝ (Fin 1),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) → Type _)⟯) :
    globalCoordOneForm (higherCourant_triv0_baseSet 1 0) hc01Basis 1
      (higherCourantInclVec (p := 0) Z) = 0 := by
  ext y
  have hy : y ∈ (trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin 1)) 0)
      (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0)
      (0 : EuclideanSpace ℝ (Fin 1))).baseSet := by
    rw [higherCourant_triv0_baseSet 1 0]; trivial
  rw [globalCoordOneForm_apply,
    Bundle.Trivialization.localFrameCoeff_eq_coeff
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) _ hy]
  let e := trivializationAt (HigherCourantFiber (EuclideanSpace ℝ (Fin 1)) 0)
    (HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0)
    (0 : EuclideanSpace ℝ (Fin 1))
  have hw : e.symm y ((toEuclid' (Z y) : EuclideanSpace ℝ (Fin 1)),
      (0 : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ)) =
      higherCourantInclVec (p := 0) Z y := by
    rw [higherCourant_triv0_symm, higherCourantInclVec_apply]
    rfl
  have he : e ⟨y, higherCourantInclVec (p := 0) Z y⟩ =
      (y, ((toEuclid' (Z y) : EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ))) := by
    conv_lhs => rw [← hw]
    exact e.apply_mk_symm hy (toEuclid' (Z y), 0)
  change (hc01Basis.repr ((e ⟨y, higherCourantInclVec (p := 0) Z y⟩).2)) 1 = 0
  rw [he, hc01Basis, Basis.ofEquivFun_repr_apply]
  change (0 : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) ![eucStdVec 1 0] = 0
  simp

private def ec31Tensor {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (α₁ : EOneForm I F V) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun w u ↦ α₁ w • u)
    (fun _ _ _ ↦ by simp only [map_add, add_smul])
    (fun f w u ↦ by simp only [map_smul, smul_assoc])
    (fun _ _ _ ↦ by simp only [smul_add])
    (fun f w u ↦ by rw [smul_comm])

private lemma ec31Tensor_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (α₁ : EOneForm I F V) (w u : Cₛ^∞⟮I; F, V⟯) :
    ec31Tensor α₁ w u = α₁ w • u := rfl

private lemma counterexample_ec31_deg_zero_of
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (conn₀ : (higherCourantAnchored I M 0).LinearEConn)
    (hadm : IsAdmissibleConn (higherCourantLeibniz I M 0).toAlmostLeibnizAlgebroid
      (higherCourantLocality I M 0) conn₀)
    (α₁ : EOneForm I (HigherCourantFiber E 0) (HigherCourantBundle I M 0))
    (X₀ X₁ : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯) (x₀ : M)
    (hZ : ∀ Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      α₁ (higherCourantInclVec (p := 0) Z) = 0)
    (hX1_anchor : (higherCourantAnchored I M 0).anchorField X₁ = 0)
    (h11 : α₁ X₁ = 1) (hc0 : conn₀ X₁ X₀ = 0) (hc1 : conn₀ X₁ X₁ = 0)
    (hp01 : (higherCourantPairing X₀ X₁).1 x₀ 0 = 1) :
    ∃ conn : (higherCourantAnchored I M 0).LinearEConn,
      IsAdmissibleConn (higherCourantLeibniz I M 0).toAlmostLeibnizAlgebroid
        (higherCourantLocality I M 0) conn ∧
      ∃ w u v : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯,
        (mextDerivₗ I 0 (higherCourantPairing u v)).interior
            ((higherCourantAnchored I M 0).anchorField w) ≠
          higherCourantPairing (conn w u) v + higherCourantPairing u (conn w v) := by
  let conn := AnchoredBundle.addTensor conn₀ (ec31Tensor α₁)
  refine ⟨conn, ?_, X₁, X₀, X₁, fun heq ↦ ?_⟩
  · rw [higherCourant_isAdmissibleConn_iff]
    rw [higherCourant_isAdmissibleConn_iff] at hadm
    intro W u v x
    have hZc (k : Fin 1) (s : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯) :
        conn (higherCourantInclVec (p := 0) (W k)) s =
          conn₀ (higherCourantInclVec (p := 0) (W k)) s := by
      rw [AnchoredBundle.addTensor_apply, ec31Tensor_apply, hZ (W k), section_zero_smul, add_zero]
    refine (hadm W u v x).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [hZc k u, hZc k v]
  · have h0 := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x₀ 0) heq
    have hlhs :
        ((mextDerivₗ I 0 (higherCourantPairing X₀ X₁)).interior
          ((higherCourantAnchored I M 0).anchorField X₁)).1 x₀ 0 = 0 := by
      rw [SmoothForm.interior_apply, hX1_anchor]
      exact ((mextDerivₗ I 0 (higherCourantPairing X₀ X₁)).1 x₀).map_coord_zero 0 rfl
    have hc10 : conn X₁ X₀ = X₀ := by
      rw [AnchoredBundle.addTensor_apply, ec31Tensor_apply, hc0, h11, section_one_smul]
      exact zero_add _
    have hc11 : conn X₁ X₁ = X₁ := by
      rw [AnchoredBundle.addTensor_apply, ec31Tensor_apply, hc1, h11, section_one_smul]
      exact zero_add _
    have hrhs :
        (higherCourantPairing (conn X₁ X₀) X₁ + higherCourantPairing X₀ (conn X₁ X₁)).1
          x₀ 0 = 2 := by
      rw [hc10, hc11, SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        hp01]
      norm_num
    rw [hlhs, hrhs] at h0
    norm_num at h0

/-- Disproof of printed `ec31`/`pc5` at `p_paper = 1` (`p = 0`, `main.tex:593, 620`): adding
`D w u = (e¹ w) • u` preserves admissibility for `higherCourantLocality` (`IsAdmissibleConn`), yet
breaks `ι_{ρ(w)} d(g(u, v)) = g(∇_w u, v) + g(u, ∇_w v)` when `w ∈ ker ρ`. -/
theorem counterexample_ec31_deg_zero :
    ∃ (conn : (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) 0).LinearEConn),
      IsAdmissibleConn
        (higherCourantLeibniz 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)) 0).toAlmostLeibnizAlgebroid
        (higherCourantLocality 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0)
        conn ∧
      ∃ w u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1));
          HigherCourantFiber (EuclideanSpace ℝ (Fin 1)) 0,
          HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 0⟯,
        (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 0 (higherCourantPairing u v)).interior
            ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
              (EuclideanSpace ℝ (Fin 1)) 0).anchorField w) ≠
          higherCourantPairing (conn w u) v + higherCourantPairing u (conn w v) := by
  let huni := higherCourant_triv0_baseSet 1 0
  let α₁ := globalCoordOneForm huni hc01Basis 1
  let X₀ := globalConstSection huni (hc01Basis 0)
  let X₁ := globalConstSection huni (hc01Basis 1)
  have hX1_anchor :
      (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) 0).anchorField X₁ = 0 := by
    ext x
    rw [higherCourantAnchored_anchorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
    change (X₁ x).1 = 0
    rw [globalConstSection_apply, hc01Basis_one, higherCourant_triv0_symm]; rfl
  have h11 : α₁ X₁ = 1 := by ext y; rw [globalFrame_ortho huni hc01Basis y 1 1]; simp
  have hp01 : (higherCourantPairing X₀ X₁).1 (0 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
    have hvec (z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1))) :
        Matrix.vecCons z (0 : Fin 0 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
          (0 : EuclideanSpace ℝ (Fin 1))) = ![z] := by
      ext i; fin_cases i; rfl
    rw [higherCourantPairing_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply,
      SmoothForm.interior_apply, higherCourantSectionEquiv_apply_fst,
      higherCourantSectionEquiv_apply_fst, higherCourantSectionEquiv_apply_snd,
      higherCourantSectionEquiv_apply_snd, hvec, hvec]
    change (X₁ (0 : EuclideanSpace ℝ (Fin 1))).2 ![(X₀ (0 : EuclideanSpace ℝ (Fin 1))).1] +
      (X₀ (0 : EuclideanSpace ℝ (Fin 1))).2 ![(X₁ (0 : EuclideanSpace ℝ (Fin 1))).1] = 1
    rw [globalConstSection_apply, globalConstSection_apply, hc01Basis_zero, hc01Basis_one,
      higherCourant_triv0_symm, higherCourant_triv0_symm]
    change coordOneFormEuclid 1 0 ![eucStdVec 1 0] +
      (0 : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) ![0] = 1
    rw [coordOneFormEuclid_apply, eucStdVec_ofLp]
    simp
  exact counterexample_ec31_deg_zero_of (higherCourantFlatConn 1 0)
    (higherCourantFlatConn_isAdmissible 1 0) α₁ X₀ X₁ 0 hc01Coord_inclVec_one hX1_anchor h11
    (higherCourantFlatConn_const_eq_zero 1 0 X₁ (hc01Basis 0))
    (higherCourantFlatConn_const_eq_zero 1 0 X₁ (hc01Basis 1)) hp01

private lemma ec31_deg_one_no_metric_of
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {p : ℕ}
    (conn : (higherCourantAnchored I M p).LinearEConn)
    (w u₁ v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯)
    (f : C^∞⟮I, M; ℝ⟯) (x₀ : M) (Z₀ : Fin p → TangentSpace I x₀)
    (hf0 : f x₀ = 0)
    (hderiv : (higherCourantAnchored I M p).anchorDeriv w f x₀ = 0)
    (hlhs : ((mextDerivₗ I p (higherCourantPairing (f • u₁) v)).interior
        ((higherCourantAnchored I M p).anchorField w)).1 x₀ Z₀ = 1) :
    ¬ ∀ w' u' v' : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯,
      (mextDerivₗ I p (higherCourantPairing u' v')).interior
          ((higherCourantAnchored I M p).anchorField w') =
        higherCourantPairing (conn w' u') v' + higherCourantPairing u' (conn w' v') := by
  intro hconn
  let u := f • u₁
  have hu0 : u x₀ = 0 := section_smul_apply_zero_left u₁ hf0
  have hcu0 : conn w u x₀ = 0 := eConn_leibniz_apply_zero_of conn w f u₁ x₀ hderiv hf0
  have h0 := congrArg (fun φ : SmoothForm I M ℝ p ↦ φ.1 x₀ Z₀) (hconn w u v)
  have hpair_zero (a b : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯)
      (ha : a x₀ = 0) : (higherCourantPairing a b).1 x₀ Z₀ = 0 := by
    rw [higherCourantPairing_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply, SmoothForm.interior_apply,
      higherCourantSectionEquiv_apply_fst, higherCourantSectionEquiv_apply_fst,
      higherCourantSectionEquiv_apply_snd, higherCourantSectionEquiv_apply_snd, ha,
      Prod.fst_zero, Prod.snd_zero]
    have h1 : (b x₀).2 (Matrix.vecCons (0 : TangentSpace I x₀) Z₀) = 0 :=
      (b x₀).2.map_coord_zero 0 rfl
    have h2 : (0 : TangentSpace I x₀ [⋀^Fin (p + 1)]→L[ℝ] ℝ)
        (Matrix.vecCons (b x₀).1 Z₀) = 0 := rfl
    rw [h1, h2, add_zero]
  have hrhs : (higherCourantPairing (conn w u) v + higherCourantPairing u (conn w v)).1 x₀ Z₀ =
      0 := by
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      hpair_zero _ _ hcu0, hpair_zero _ _ hu0, add_zero]
  rw [hlhs, hrhs] at h0
  exact one_ne_zero h0

private lemma ec31_deg_one_hlhs :
    let e₀ := eucStdVec 2 0
    let e₁ := eucStdVec 2 1
    let X₀ := globalConstSection (tangent_triv0_baseSet 2) e₀
    let X₁ := globalConstSection (tangent_triv0_baseSet 2) e₁
    let dx0 := mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
      (SmoothForm.ofFunction (eucCoordFun 2 0))
    let dx1 := mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
      (SmoothForm.ofFunction (eucCoordFun 2 1))
    let f := eucCoordFun 2 1
    let w := higherCourantInclVec (p := 1) X₀
    let u₁ := higherCourantInclVec (p := 1) X₁
    let v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
        HigherCourantFiber (EuclideanSpace ℝ (Fin 2)) 1,
        HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1⟯ :=
      higherCourantSectionEquiv.symm (0, SmoothForm.wedge dx0 dx1)
    ((mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (higherCourantPairing (f • u₁) v)).interior
        ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) 1).anchorField w)).1
        (0 : EuclideanSpace ℝ (Fin 2)) ![X₁ (0 : EuclideanSpace ℝ (Fin 2))] = 1 := by
  intro e₀ e₁ X₀ X₁ dx0 dx1 f w u₁ v
  have hdx0 (y : EuclideanSpace ℝ (Fin 2))
      (Z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :
      dx0.1 y ![Z] = (toEuclid' Z).ofLp 0 := by
    rw [eucCoordFun_mextDeriv, NormedSpace.fromTangentSpace_apply]
  have hdx1 (y : EuclideanSpace ℝ (Fin 2))
      (Z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :
      dx1.1 y ![Z] = (toEuclid' Z).ofLp 1 := by
    rw [eucCoordFun_mextDeriv, NormedSpace.fromTangentSpace_apply]
  let η : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
    higherCourantPairing u₁ v
  have huv : higherCourantPairing (f • u₁) v = f • η := by
    dsimp only [η]
    rw [LinearMap.map_smul, LinearMap.smul_apply]
  have hη (y : EuclideanSpace ℝ (Fin 2))
      (Z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :
      η.1 y ![Z] = -(toEuclid' Z).ofLp 0 := by
    dsimp only [η, u₁]
    rw [higherCourantPairing_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply, SmoothForm.interior_apply,
      higherCourantSectionEquiv_inclVec]
    have hvs : higherCourantSectionEquiv v = (0, SmoothForm.wedge dx0 dx1) :=
      higherCourantSectionEquiv_apply_symm _
    rw [hvs]
    have hvec : Matrix.vecCons (X₁ y) ![Z] = ![X₁ y, Z] := by
      ext i; fin_cases i <;> rfl
    have h0v :
        (0 : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 2).1 y
          (Matrix.vecCons ((0 : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
            EuclideanSpace ℝ (Fin 2),
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) :
              EuclideanSpace ℝ (Fin 2) → Type _)⟯) y) ![Z]) = 0 := rfl
    have hX10 : (toEuclid' (X₁ y)).ofLp 0 = 0 := by
      rw [globalConstSection_apply, tangent_triv0_symm, eucStdVec_ofLp]; simp
    have hX11 : (toEuclid' (X₁ y)).ofLp 1 = 1 := by
      rw [globalConstSection_apply, tangent_triv0_symm, eucStdVec_ofLp]; simp
    conv_lhs =>
      arg 1
      rw [hvec, SmoothForm.wedge_apply_one_one, hdx0 y (X₁ y), hdx1 y Z, hdx0 y Z, hdx1 y (X₁ y),
        hX10, hX11]
    rw [h0v, add_zero]
    ring
  have hfη1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (f • η).1 y ![X₁ y]) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by
      rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, hη, globalConstSection_apply,
        tangent_triv0_symm, eucStdVec_ofLp]
      simp
  have hfη0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (f • η).1 y ![X₀ y]) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        -((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y) :=
    funext fun y ↦ by
      rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, hη, globalConstSection_apply,
        tangent_triv0_symm, eucStdVec_ofLp, eucCoordFun_apply]
      simp
  rw [SmoothForm.interior_apply, higherCourantAnchored_anchorField,
    higherCourantSectionEquiv_inclVec, huv]
  have hvec :
      Matrix.vecCons (X₀ (0 : EuclideanSpace ℝ (Fin 2))) ![X₁ (0 : EuclideanSpace ℝ (Fin 2))] =
        ![X₀ (0 : EuclideanSpace ℝ (Fin 2)), X₁ (0 : EuclideanSpace ℝ (Fin 2))] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, manifoldExtDeriv_one, hfη1, hfη0, globalConstTangent_mlieBracket_eq_zero,
    mvfderiv_eq_fderiv, mvfderiv_eq_fderiv]
  have hzeroFun :
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = Function.const _ (0 : ℝ) := rfl
  have hlin : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y)) =
      ⇑(-(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := rfl
  rw [hzeroFun, fderiv_const, hlin, ContinuousLinearMap.fderiv]
  have hzero : (f • η).1 (0 : EuclideanSpace ℝ (Fin 2))
      ![(0 : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) → Type _)⟯) 0] = 0 :=
    ((f • η).1 (0 : EuclideanSpace ℝ (Fin 2))).map_coord_zero 0 rfl
  conv_lhs => arg 2; exact hzero
  rw [sub_zero]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply]
  change (0 : ℝ) - -(X₁ (0 : EuclideanSpace ℝ (Fin 2))).ofLp 1 = 1
  rw [zero_sub, neg_neg, globalConstSection_apply, tangent_triv0_symm, eucStdVec_ofLp]
  simp

/-- Disproof of printed `ec31`/`pc5` in degree `p_paper = 2` (`p = 1`, `main.tex:593, 620`):
`higherCourantFlatConn 2 1` is admissible, whereas no linear `E`-connection on `𝕋²(ℝ²)` satisfies
`ι_{ρ(w)} d(g(u, v)) = g(∇_w u, v) + g(u, ∇_w v)`. -/
theorem counterexample_ec31_deg_one :
    IsAdmissibleConn
      (higherCourantLeibniz 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) 1).toAlmostLeibnizAlgebroid
      (higherCourantLocality 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
      (higherCourantFlatConn 2 1) ∧
    ∀ conn : (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) 1).LinearEConn,
      ¬ ∀ w u v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
          HigherCourantFiber (EuclideanSpace ℝ (Fin 2)) 1,
          HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1⟯,
        (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (higherCourantPairing u v)).interior
            ((higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2)) 1).anchorField w) =
          higherCourantPairing (conn w u) v + higherCourantPairing u (conn w v) := by
  refine ⟨higherCourantFlatConn_isAdmissible 2 1, fun conn ↦ ?_⟩
  let e₀ := eucStdVec 2 0
  let e₁ := eucStdVec 2 1
  let X₀ := globalConstSection (tangent_triv0_baseSet 2) e₀
  let X₁ := globalConstSection (tangent_triv0_baseSet 2) e₁
  let dx0 := mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
    (SmoothForm.ofFunction (eucCoordFun 2 0))
  let dx1 := mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
    (SmoothForm.ofFunction (eucCoordFun 2 1))
  let f := eucCoordFun 2 1
  let w := higherCourantInclVec (p := 1) X₀
  let u₁ := higherCourantInclVec (p := 1) X₁
  let v : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2));
      HigherCourantFiber (EuclideanSpace ℝ (Fin 2)) 1,
      HigherCourantBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1⟯ :=
    higherCourantSectionEquiv.symm (0, SmoothForm.wedge dx0 dx1)
  have hf0 : f (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by rw [eucCoordFun_apply]; rfl
  have hderiv :
      (higherCourantAnchored 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) 1).anchorDeriv w f (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [eucCoordFun_anchorDeriv, higherCourantAnchored_anchorField,
      higherCourantSectionEquiv_inclVec, NormedSpace.fromTangentSpace_apply,
      globalConstSection_apply, tangent_triv0_symm, eucStdVec_ofLp]
    simp
  exact ec31_deg_one_no_metric_of conn w u₁ v f 0 ![X₁ 0] hf0 hderiv ec31_deg_one_hlhs

end ErratumEC31

end Papers.arxiv_2108_10199
