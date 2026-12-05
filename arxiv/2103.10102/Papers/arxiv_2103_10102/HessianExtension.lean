module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiji Marugame, "The Bonnet theorem for
   statistical manifolds", arXiv:2103.10102 (v1), https://arxiv.org/abs/2103.10102. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10102.HessePotential
public import Papers.arxiv_2103_10102.LauritzenTransport

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Immersion
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Local Strictly Convex Hessian Potential Extension for Lauritzen Embeddings

Infrastructure for the backward direction `(ii) ⇒ (i)` of `Theorem \ref{equivalence}` (§2.4 of
`arXiv:2103.10102v1`).

## Source correspondence

- `mvfderiv_eval_clm_eq`: product rule for manifold derivatives of continuous-linear-map evaluation.
- `flatOpenConnection_pullback_eq`: directional derivative of `(flatOpenConnection Ω).pullback`.
- `exists_hessian_extension_of_lauritzen` (§2.4, `Theorem \ref{equivalence}`): constructs a local
  strongly convex Hesse potential `ψ' = ψ + C ∑ ρ_a²` on an open neighborhood `Ω ⊆ EV` matching
  `(f, φ)` and `g = D²ψ'|_M` along a Lauritzen embedding `(f, φ) : M → EV × EV^*`.

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

section Helpers

/-- Product rule for the manifold derivative of evaluating a point-dependent continuous linear map
`A : M → F₁ →L[ℝ] F₂` on `b : M → F₁`. -/
theorem mvfderiv_eval_clm_eq {EM HM M F₁ F₂ : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {A : M → F₁ →L[ℝ] F₂} {b : M → F₁} {x : M}
    (hA : MDiffAt A x) (hb : MDiffAt b x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ A y (b y)) x v =
      mvfderiv I A x v (b x) + A x (mvfderiv I b x v) := by
  let ev : (F₁ →L[ℝ] F₂) × F₁ → F₂ := fun p ↦ p.1 p.2
  have hev := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F₁) (F := F₂)).hasFDerivAt (A x, b x)
  have hcomp : (fun y ↦ A y (b y)) = ev ∘ fun y ↦ (A y, b y) := rfl
  have hprod : mvfderiv I (fun y ↦ (A y, b y)) x v =
      (mvfderiv I A x v, mvfderiv I b x v) := by
    refine Prod.ext ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ (F₁ →L[ℝ] F₂) F₁).mvfderiv_comp_apply
        (hA.prodMk_space hb) v).symm
    · exact ((ContinuousLinearMap.snd ℝ (F₁ →L[ℝ] F₂) F₁).mvfderiv_comp_apply
        (hA.prodMk_space hb) v).symm
  rw [hcomp, TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := fun y ↦ (A y, b y))
    hev.differentiableAt (hA.prodMk_space hb) v, hprod, hev.fderiv]
  simp [add_comm]

/-- Pullback of `flatOpenConnection Ω` along a smooth map `f : M → Ω` acts by Euclidean
directional differentiation in `EV`. -/
theorem flatOpenConnection_pullback_eq
    {EM HM M EV : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup EV] [InnerProductSpace ℝ EV] [FiniteDimensional ℝ EV]
    {Ω : Opens EV} {f : C^∞⟮I, M; 𝓘(ℝ, EV), Ω⟯}
    {σ : Π x : M, ((f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) x}
    {x : M} (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, EV))
      (fun y ↦ TotalSpace.mk' EV
        (E := (f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) y (σ y)) x)
    (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (f x)
        ((flatOpenConnection Ω).pullback I f σ x v) =
      mvfderiv I (fun y ↦ mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (f y) (σ y)) x v := by
  let B_EV := Module.finBasis ℝ EV
  let constAmb (a : EV) (q : EV) : TangentSpace 𝓘(ℝ, EV) q :=
    (tangentSpaceCastModel 𝓘(ℝ, EV) q).symm a
  let constSec (a : EV) (q : Ω) : TangentSpace 𝓘(ℝ, EV) q :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EV)) q).symm (constAmb a (q : EV))
  have hAmb_par (a : EV) (q : EV) :
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EV) EV (constAmb a) q = 0 :=
    TauCeti.Manifold.leviCivitaConnection_const_model_space a q
  have hAmb_md (a : EV) (q : EV) : MDiffAt (T% (constAmb a)) q :=
    (((contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr contDiff_const) q).mdifferentiableAt
      (by simp)
  have hSec_par (a : EV) (q : Ω) : flatOpenConnection Ω (constSec a) q = 0 := by
    ext d
    have hp := tangentSpaceOpenEquiv_restrictOpenCovariantDerivative
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EV) EV) Ω (Y := constAmb a)
      (hAmb_md a (q : EV)) d
    have hconst : (fun q' : Ω ↦
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EV)) q').symm
          (constAmb a (q' : EV))) = constSec a := rfl
    rw [hconst, hAmb_par a (q : EV), zero_apply, ← flatOpenConnection_def Ω] at hp
    have h0 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EV)) q
        ((0 : TangentSpace 𝓘(ℝ, EV) q →L[ℝ] TangentSpace 𝓘(ℝ, EV) q) d) = 0 := by
      rw [zero_apply, map_zero]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EV)) q).injective
      (hp.trans h0.symm)
  have hSec_md (a : EV) (q : Ω) : MDiffAt (T% (constSec a)) q := by
    let eΩ := trivializationAt EV (TangentSpace 𝓘(ℝ, EV) : Ω → Type _) q
    have hev : constSec a =ᶠ[𝓝 q] fun p ↦ eΩ.symm p a := by
      filter_upwards
        [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, EV)) q,
        eΩ.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EV _ q)] with p hp hpb
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EV)) p).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, ← eΩ.symmL_apply (R := ℝ) hpb]
      dsimp only [eΩ]
      rw [hp, TangentBundle.symmL_model_space]
      rfl
    have htriv : MDiffAt (fun p : Ω ↦ (⟨p, eΩ.symm p a⟩ : TangentBundle 𝓘(ℝ, EV) Ω)) q :=
      TangentBundle.mdifferentiableAt_trivializationAt_symm_apply q a
    exact htriv.congr_of_eventuallyEq (hev.mono fun p hp ↦ by dsimp only; rw [hp])
  have hconst_val (a : EV) (q : Ω) :
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) q (constSec a q) = a := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    change tangentSpaceCastModel 𝓘(ℝ, EV) (q : EV)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EV)) q (constSec a q)) = a
    simp only [constSec, ContinuousLinearEquiv.apply_symm_apply, constAmb]
  have hconst_at (q : Ω) (w : TangentSpace 𝓘(ℝ, EV) q) :
      constSec (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) q w) q = w := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EV)) q).injective
    simp only [constSec, ContinuousLinearEquiv.apply_symm_apply, constAmb]
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  have hf_md : MDiffAt f x := (f.contMDiff x).mdifferentiableAt (by simp)
  let σ_EV (y : M) : EV := mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (f y) (σ y)
  have hσ_EV_md : MDiffAt σ_EV x := by
    have h0 := (mdifferentiableAt_section (IB := I) (F := EV)
      (E := (f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) (s := σ)).mp hσ
    have htan_md : MDiffAt (fun y : M ↦ (⟨f y, σ y⟩ : TangentBundle 𝓘(ℝ, EV) Ω)) x := by
      rw [mdifferentiableAt_totalSpace]
      exact ⟨hf_md, h0⟩
    have hsub_t : MDiffAt (tangentMap 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV))
        ⟨f x, σ x⟩ :=
      ((contMDiff_subtype_val (I := 𝓘(ℝ, EV)) (n := ∞) (U := Ω)).contMDiff_tangentMap
        (m := ∞) (by simp) ⟨f x, σ x⟩).mdifferentiableAt (by simp)
    have hsnd := ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) EV 𝓘(ℝ, EV))
      (tangentMap 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) ⟨f x, σ x⟩)).mdifferentiableAt
      (by simp)
    exact hsnd.comp x (hsub_t.comp x htan_md)
  let cs (i : Fin (Module.finrank ℝ EV)) (y : M) : ℝ := B_EV.coord i (σ_EV y)
  have hcs_md (i : Fin (Module.finrank ℝ EV)) : MDiffAt (cs i) x :=
    (LinearMap.toContinuousLinearMap (B_EV.coord i)).mdifferentiableAt.comp x hσ_EV_md
  let fr_pb (i : Fin (Module.finrank ℝ EV)) :
      Π y : M, ((f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) y :=
    fun y ↦ constSec (B_EV i) (f y)
  have hfr_pb_md (i : Fin (Module.finrank ℝ EV)) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, EV)) (fun y : M ↦ TotalSpace.mk' EV
        (E := (f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) y (fr_pb i y)) x := by
    refine (mdifferentiableAt_section (IB := I) (F := EV)
      (E := (f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) (s := fr_pb i)).mpr ?_
    exact ((mdifferentiableAt_section (IB := 𝓘(ℝ, EV)) (F := EV)
      (s := constSec (B_EV i))).mp (hSec_md (B_EV i) (f x))).comp x hf_md
  have hσ_sum : σ = ∑ i, cs i • fr_pb i := by
    funext y
    simp only [Finset.sum_apply]
    rw [← hconst_at (f y) (σ y)]
    change constSec (σ_EV y) (f y) = _
    conv_lhs => rw [← B_EV.sum_repr (σ_EV y)]
    change constSec (∑ i, cs i y • B_EV i) (f y) = _
    have hlin (a b : EV) : constSec (a + b) (f y) = constSec a (f y) + constSec b (f y) := by
      dsimp only [constSec, constAmb]; simp [map_add]
    have hsmul (c : ℝ) (a : EV) : constSec (c • a) (f y) = c • constSec a (f y) := by
      dsimp only [constSec, constAmb]; simp [map_smul]
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ EV))) using Finset.induction with
    | empty => dsimp only [constSec, constAmb]; simp; rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hlin, hsmul, ih]
      rfl
  have h_term (i : Fin (Module.finrank ℝ EV)) :
      ((flatOpenConnection Ω).pullback I f (cs i • fr_pb i) x v :
        ((f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) x) =
      mvfderiv I (cs i) x v • fr_pb i x := by
    rw [((flatOpenConnection Ω).pullback I f).isCovariantDerivativeOnUniv.leibniz
      (hfr_pb_md i) (hcs_md i)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hp : ((flatOpenConnection Ω).pullback I f (fr_pb i) x v :
        TangentSpace 𝓘(ℝ, EV) (f x)) = 0 := by
      change ((flatOpenConnection Ω).pullback I f (fun y ↦ constSec (B_EV i) (f y)) x v :
        TangentSpace 𝓘(ℝ, EV) (f x)) = 0
      rw [CovariantDerivative.pullback_comp_apply (flatOpenConnection Ω) f hf_md
        (hSec_md (B_EV i) (f x)) v, hSec_par (B_EV i) (f x), zero_apply]
      rfl
    have hp' : (flatOpenConnection Ω).pullback I f (fr_pb i) x v =
        (0 : ((f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) x) := hp
    rw [hp', smul_zero, zero_add]
  have hpb_sum : ((flatOpenConnection Ω).pullback I f σ x v : TangentSpace 𝓘(ℝ, EV) (f x)) =
      ∑ i, mvfderiv I (cs i) x v • constSec (B_EV i) (f x) := by
    have hs0 := TauCeti.Manifold.covariantDerivative_sum (s := Finset.univ)
      ((flatOpenConnection Ω).pullback I f).isCovariantDerivativeOnUniv
      (Set.mem_univ x) fun i _ ↦ (hcs_md i).smul_section (hfr_pb_md i)
    rw [← hσ_sum] at hs0
    have hs0v := DFunLike.congr_fun hs0 v
    simp only [FunLike.coe_sum, Finset.sum_apply] at hs0v
    have hs1 : ((flatOpenConnection Ω).pullback I f σ x v : TangentSpace 𝓘(ℝ, EV) (f x)) =
        ((∑ i : Fin (Module.finrank ℝ EV),
            mvfderiv I (cs i) x v • fr_pb i x :
            ((f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) x) :
          TangentSpace 𝓘(ℝ, EV) (f x)) := by
      rw [hs0v]
      exact congrArg (fun u : ((f : M → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) x ↦
          (u : TangentSpace 𝓘(ℝ, EV) (f x)))
        (Finset.sum_congr rfl fun i _ ↦ h_term i)
    refine hs1.trans ?_
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ EV))) using Finset.induction with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      rfl
  rw [hpb_sum, map_sum]
  simp_rw [map_smul, hconst_val]
  have hsum_f : σ_EV = fun y : M ↦ ∑ i, cs i y • B_EV i := funext fun y ↦ by
    simp only [cs]
    exact (B_EV.sum_repr (σ_EV y)).symm
  change _ = mvfderiv I σ_EV x v
  rw [hsum_f, TauCeti.mvfderiv_fun_sum (u := Finset.univ) (f := fun i y ↦ cs i y • B_EV i)
      fun i _ ↦ (hcs_md i).smul mdifferentiableAt_const]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L_i : ℝ →L[ℝ] EV := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B_EV i)
  exact (L_i.mvfderiv_comp_apply (hcs_md i) v).symm

end Helpers

section Extension

variable {EM HM M EV : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup EV] [InnerProductSpace ℝ EV] [FiniteDimensional ℝ EV]

/-- Local strongly convex Hesse potential extension (§2.4): given a Lauritzen embedding
`(f, φ) : M → EV × EV^*` for `(g, cov)` and `x₀ : M`, constructs an open neighborhood `U` of `x₀`,
an open neighborhood `Ω ⊆ EV` of `f x₀` containing `f(U)`, and a `C^∞` strongly convex function
`ψ' : EV → ℝ` with `Dψ'(f y) = φ y` and `D²ψ'(f y)(df_y u, df_y v) = g_y(u, v)`. -/
theorem exists_hessian_extension_of_lauritzen
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {f : M → EV} {φ : M → StrongDual ℝ EV}
    (hEmb : IsLauritzenEmbedding g cov f φ) (x₀ : M) :
    ∃ (U : Opens M) (Ω : Opens EV) (ψ : EV → ℝ),
      x₀ ∈ U ∧ (∀ y ∈ U, f y ∈ Ω) ∧ ContDiffOn ℝ ∞ ψ Ω ∧
      (∀ w ∈ Ω, ∀ a : EV, a ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) w a a) ∧
      (∀ y ∈ U, fderiv ℝ ψ (f y) = φ y) ∧
      (∀ y ∈ U, ∀ u v : TangentSpace I y,
        fderiv ℝ (fderiv ℝ ψ) (f y) (mvfderiv I f y u) (mvfderiv I f y v) = g.inner y u v) := by
  rw [isLauritzenEmbedding_def] at hEmb
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hat : Manifold.IsImmersionAt I 𝓘(ℝ, EV) ∞ f x₀ :=
    hEmb.1.isImmersion.isImmersionAt x₀
  let h_imm := hat.isImmersionAtOfComplement_complement
  let F_comp := hat.complement
  have h_inj_inr : Function.Injective
      (h_imm.equiv.toLinearMap.comp (LinearMap.inr ℝ EM F_comp)) := fun a b hab ↦
    congrArg Prod.snd (h_imm.equiv.injective hab)
  have : FiniteDimensional ℝ F_comp := FiniteDimensional.of_injective _ h_inj_inr
  let r : ℕ := Module.finrank ℝ F_comp
  let e_perp : F_comp ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let Φ_c : EV → EM × F_comp := fun w ↦ h_imm.equiv.symm (h_imm.codChart w)
  let π₀ : EV → M := fun w ↦ (h_imm.domChart.extend I).symm (Φ_c w).1
  let ρ : EV → F_comp := fun w ↦ (Φ_c w).2
  let W₀_set : Set EV := h_imm.codChart.source ∩
    (fun w ↦ (Φ_c w).1) ⁻¹' (h_imm.domChart.extend I).target
  have hcod_cd_m := h_imm.codChart_mem_maximalAtlas
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hcod_cd_m
  have hcod_cd : ContDiffOn ℝ ∞ h_imm.codChart h_imm.codChart.source :=
    contMDiffOn_iff_contDiffOn.mp hcod_cd_m.1
  have hcod_symm_cd : ContDiffOn ℝ ∞ h_imm.codChart.symm h_imm.codChart.target :=
    contMDiffOn_iff_contDiffOn.mp hcod_cd_m.2
  have hΦc_cd : ContDiffOn ℝ ∞ Φ_c h_imm.codChart.source :=
    h_imm.equiv.symm.contDiff.comp_contDiffOn hcod_cd
  have hW₀_open : IsOpen W₀_set :=
    hΦc_cd.continuousOn.fst.isOpen_inter_preimage h_imm.codChart.open_source
      (h_imm.domChart.isOpen_extend_target (I := I))
  let W₀ : Opens EV := ⟨W₀_set, hW₀_open⟩
  have h_in_W₀ {y : M} (hy : y ∈ h_imm.domChart.source) :
      f y ∈ W₀ ∧ π₀ (f y) = y ∧ ρ (f y) = 0 := by
    have hy_ext : y ∈ (h_imm.domChart.extend I).source := by
      rw [OpenPartialHomeomorph.extend_source]
      exact hy
    have hu_t : (h_imm.domChart.extend I) y ∈ (h_imm.domChart.extend I).target :=
      (h_imm.domChart.extend I).map_source hy_ext
    have hfy_cod : f y ∈ h_imm.codChart.source := h_imm.source_subset_preimage_source hy
    have hwr := h_imm.writtenInCharts hu_t
    simp only [Function.comp_apply] at hwr
    rw [(h_imm.domChart.extend I).left_inv hy_ext, OpenPartialHomeomorph.extend_coe] at hwr
    simp only [Function.comp_apply, modelWithCornersSelf_coe, id_eq] at hwr
    have hΦ_eq : Φ_c (f y) = ((h_imm.domChart.extend I) y, 0) := by
      dsimp only [Φ_c]
      change h_imm.equiv.symm (h_imm.codChart (f y)) = _
      rw [hwr]
      exact h_imm.equiv.symm_apply_apply _
    have hπ₀_eq : π₀ (f y) = y := by
      dsimp only [π₀]
      rw [hΦ_eq]
      exact (h_imm.domChart.extend I).left_inv hy_ext
    have hρ_eq : ρ (f y) = 0 := by dsimp only [ρ]; rw [hΦ_eq]
    exact ⟨⟨hfy_cod, by simpa [hΦ_eq] using hu_t⟩, hπ₀_eq, hρ_eq⟩
  have hπ₀_cd : ContMDiffOn 𝓘(ℝ, EV) I ∞ π₀ W₀ := by
    have hext_symm : ContMDiffOn 𝓘(ℝ, EM) I ∞ (h_imm.domChart.extend I).symm
        (h_imm.domChart.extend I).target := by
      rw [OpenPartialHomeomorph.extend_target']
      exact contMDiffOn_extend_symm h_imm.domChart_mem_maximalAtlas
    have hfst_cd : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EM) ∞ (fun w ↦ (Φ_c w).1) W₀ :=
      (contMDiffOn_iff_contDiffOn.mpr
        ((ContinuousLinearMap.fst ℝ EM F_comp).contDiff.comp_contDiffOn
          (hΦc_cd.mono inter_subset_left)))
    exact hext_symm.comp hfst_cd fun _ hw ↦ hw.2
  have hρ_cd : ContDiffOn ℝ ∞ ρ W₀ :=
    (ContinuousLinearMap.snd ℝ EM F_comp).contDiff.comp_contDiffOn
      (hΦc_cd.mono inter_subset_left)
  let U_dom : Opens M := ⟨h_imm.domChart.source, h_imm.domChart.open_source⟩
  have hx₀_dom : x₀ ∈ U_dom := h_imm.mem_domChart_source
  let omegaForm (y : M) : TangentSpace I y →L[ℝ] ℝ := (φ y).comp (mvfderiv I f y)
  have homega_sm : CMDiff[(U_dom : Set M)] ∞
      (fun y : M ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (omegaForm y)) := by
    have h_univ : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
        (fun z : M ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
          (E := fun q : M ↦ TangentSpace I q →L[ℝ] Bundle.Trivial M ℝ q) z (omegaForm z)) := by
      rw [TauCeti.Manifold.contMDiff_hom_iff]
      intro X hX z
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_id, ?_⟩
      simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply, omegaForm,
        ContinuousLinearMap.comp_apply]
      have hφ_at : ContMDiffAt I 𝓘(ℝ, StrongDual ℝ EV) ∞ φ z := hEmb.2.1.contMDiff z
      have hmv_at : ContMDiffAt I 𝓘(ℝ, EV) ∞ (fun q ↦ mvfderiv I f q (X q)) z :=
        ((hEmb.1.contMDiff z).contMDiffAt_mvfderiv_apply (p := ⟨z, X z⟩)
          (m := ∞) (by simp)).comp z (hX z)
      exact hφ_at.clm_apply hmv_at
    exact fun y _ ↦ (h_univ y).contMDiffWithinAt
  have homega_closed : ∀ (X Y : Π y : M, TangentSpace I y) (y : M), y ∈ U_dom →
      MDiffAt (T% X) y → MDiffAt (T% Y) y →
      mvfderiv I (fun z ↦ omegaForm z (Y z)) y (X y) -
          mvfderiv I (fun z ↦ omegaForm z (X z)) y (Y y) =
        omegaForm y (mlieBracket I X Y y) := by
    intro X Y y _ hX hY
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EV) φ y :=
      (hEmb.2.1.contMDiff y).mdifferentiableAt (by simp)
    have hfY_md : MDifferentiableAt I 𝓘(ℝ, EV) (fun z ↦ mvfderiv I f z (Y z)) y :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hEmb.1.contMDiff y) (by simp) hY
    have hfX_md : MDifferentiableAt I 𝓘(ℝ, EV) (fun z ↦ mvfderiv I f z (X z)) y :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hEmb.1.contMDiff y) (by simp) hX
    have h1 : mvfderiv I (fun z ↦ omegaForm z (Y z)) y (X y) =
        g.inner y (Y y) (X y) + φ y (mvfderiv I (fun z ↦ mvfderiv I f z (Y z)) y (X y)) := by
      change mvfderiv I (fun z ↦ φ z (mvfderiv I f z (Y z))) y (X y) = _
      rw [mvfderiv_eval_clm_eq hφ_md hfY_md (X y), hEmb.2.2.1 y (Y y) (X y)]
    have h2 : mvfderiv I (fun z ↦ omegaForm z (X z)) y (Y y) =
        g.inner y (X y) (Y y) + φ y (mvfderiv I (fun z ↦ mvfderiv I f z (X z)) y (Y y)) := by
      change mvfderiv I (fun z ↦ φ z (mvfderiv I f z (X z))) y (Y y) = _
      rw [mvfderiv_eval_clm_eq hφ_md hfX_md (Y y), hEmb.2.2.1 y (X y) (Y y)]
    have hlie := mvfderiv_mlieBracket (hEmb.1.contMDiff y) (by simp) hX hY
    rw [h1, h2, g.symm y (Y y) (X y)]
    calc
      g.inner y (X y) (Y y) + φ y (mvfderiv I (fun z ↦ mvfderiv I f z (Y z)) y (X y)) -
          (g.inner y (X y) (Y y) + φ y (mvfderiv I (fun z ↦ mvfderiv I f z (X z)) y (Y y)))
        = φ y (mvfderiv I (fun z ↦ mvfderiv I f z (Y z)) y (X y) -
            mvfderiv I (fun z ↦ mvfderiv I f z (X z)) y (Y y)) := by
          rw [map_sub]; ring
      _ = omegaForm y (mlieBracket I X Y y) := by rw [← hlie]; rfl
  obtain ⟨U₂, hx₀_U₂, hU₂_dom, ψ₀, hψ₀_cd, hψ₀_deriv⟩ :=
    exists_local_primitive_of_isClosed_on hx₀_dom omegaForm homega_sm homega_closed
  let W₁_set : Set EV := (W₀ : Set EV) ∩ π₀ ⁻¹' (U₂ : Set M)
  have hW₁_open : IsOpen W₁_set :=
    hπ₀_cd.continuousOn.isOpen_inter_preimage W₀.isOpen U₂.isOpen
  let W₁ : Opens EV := ⟨W₁_set, hW₁_open⟩
  have h_in_W₁ {y : M} (hy : y ∈ U₂) : f y ∈ W₁ ∧ π₀ (f y) = y ∧ ρ (f y) = 0 := by
    obtain ⟨hw0, hpi, hrho⟩ := h_in_W₀ (hU₂_dom hy)
    refine ⟨⟨hw0, ?_⟩, hpi, hrho⟩
    change π₀ (f y) ∈ U₂
    rwa [hpi]
  have hz₀_W₁ : f x₀ ∈ W₁ := (h_in_W₁ hx₀_U₂).1
  let ψ_base (w : EV) : ℝ := ψ₀ (π₀ w) + φ (π₀ w) (w - f (π₀ w))
  let q_norm (w : EV) : ℝ := ‖e_perp (ρ w)‖ ^ 2
  let ψ (C : ℝ) (w : EV) : ℝ := ψ_base w + C * q_norm w
  have hπ₀_W₁ : ContMDiffOn 𝓘(ℝ, EV) I ∞ π₀ W₁ := hπ₀_cd.mono inter_subset_left
  have hψ_base_cd : ContDiffOn ℝ ∞ ψ_base W₁ := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    have h1 : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, ℝ) ∞ (fun w ↦ ψ₀ (π₀ w)) W₁ :=
      hψ₀_cd.comp hπ₀_W₁ fun _ hw ↦ hw.2
    have h2 : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, StrongDual ℝ EV) ∞ (fun w ↦ φ (π₀ w)) W₁ :=
      hEmb.2.1.contMDiff.comp_contMDiffOn hπ₀_W₁
    have h3 : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ (fun w ↦ w - f (π₀ w)) W₁ :=
      contMDiffOn_id.sub (hEmb.1.contMDiff.comp_contMDiffOn hπ₀_W₁)
    exact h1.add (h2.clm_apply h3)
  have h_perp_cd : ContDiffOn ℝ ∞ (e_perp ∘ ρ) W₁ :=
    e_perp.contDiff.comp_contDiffOn (hρ_cd.mono inter_subset_left)
  have hq_norm_cd : ContDiffOn ℝ ∞ q_norm W₁ := (contDiff_norm_sq ℝ).comp_contDiffOn h_perp_cd
  have hψ_cd (C : ℝ) : ContDiffOn ℝ ∞ (ψ C) W₁ :=
    hψ_base_cd.add (contDiffOn_const.mul hq_norm_cd)
  have hψ_grad (C : ℝ) {y : M} (hy : y ∈ U₂) : fderiv ℝ (ψ C) (f y) = φ y := by
    obtain ⟨hzW₁, hpi, hrho⟩ := h_in_W₁ hy
    let z := f y
    have hπ_at : ContMDiffAt 𝓘(ℝ, EV) I ∞ π₀ z := hπ₀_W₁.contMDiffAt (W₁.isOpen.mem_nhds hzW₁)
    have hπ_md : MDiffAt π₀ z := hπ_at.mdifferentiableAt (by simp)
    let Dπ : EV →L[ℝ] TangentSpace I y := hpi ▸ mfderiv 𝓘(ℝ, EV) I π₀ z
    have hψ₀_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ₀ y := hψ₀_cd.contMDiffAt (U₂.isOpen.mem_nhds hy)
    have hψ₀_md : MDiffAt ψ₀ y := hψ₀_at.mdifferentiableAt (by simp)
    have hf_md : MDiffAt f y := (hEmb.1.contMDiff y).mdifferentiableAt (by simp)
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EV) φ y :=
      (hEmb.2.1.contMDiff y).mdifferentiableAt (by simp)
    have h1_md : MDiffAt (ψ₀ ∘ π₀) z := by
      have : MDiffAt ψ₀ (π₀ z) := by rw [hpi]; exact hψ₀_md
      exact this.comp z hπ_md
    have h1_has : HasFDerivAt (fun w ↦ ψ₀ (π₀ w))
        ((φ y).comp ((mvfderiv I f y).comp Dπ)) z := by
      refine h1_md.hasMFDerivAt.hasFDerivAt.congr_fderiv ?_
      ext a
      change mvfderiv 𝓘(ℝ, EV) (ψ₀ ∘ π₀) z a = _
      have hψ₀_md' : MDiffAt ψ₀ (π₀ z) := by rw [hpi]; exact hψ₀_md
      rw [mvfderiv_comp_apply z hψ₀_md' hπ_md a]
      have h_eq : mvfderiv I ψ₀ (π₀ z) (mfderiv 𝓘(ℝ, EV) I π₀ z a) = mvfderiv I ψ₀ y (Dπ a) := by
        have : ∀ q (hq : q = y), ∀ w : TangentSpace I q, HEq w (Dπ a) →
            mvfderiv I ψ₀ q w = mvfderiv I ψ₀ y (Dπ a) := by
          rintro _ rfl _ hw; rw [eq_of_heq hw]
        refine this (π₀ z) hpi _ ?_
        have h2 : ∀ q (hq : q = y) (L : EV →L[ℝ] TangentSpace I q),
            (hq ▸ L) = Dπ → HEq (L a) (Dπ a) := by rintro _ rfl L rfl; rfl
        exact h2 (π₀ z) hpi (mfderiv 𝓘(ℝ, EV) I π₀ z) rfl
      rw [h_eq, hψ₀_deriv y hy (Dπ a)]
      rfl
    have hA_md : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, StrongDual ℝ EV) (fun w ↦ φ (π₀ w)) z := by
      have : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EV) φ (π₀ z) := by
        rw [hpi]; exact hφ_md
      exact this.comp z hπ_md
    have hfπ_md : MDiffAt (fun w ↦ f (π₀ w)) z := by
      have : MDiffAt f (π₀ z) := by rw [hpi]; exact hf_md
      exact this.comp z hπ_md
    have hfπ_has : HasFDerivAt (fun w ↦ f (π₀ w)) ((mvfderiv I f y).comp Dπ) z := by
      refine hfπ_md.hasMFDerivAt.hasFDerivAt.congr_fderiv ?_
      ext a
      change mvfderiv 𝓘(ℝ, EV) (f ∘ π₀) z a = _
      have hf_md' : MDiffAt f (π₀ z) := by rw [hpi]; exact hf_md
      rw [mvfderiv_comp_apply z hf_md' hπ_md a]
      have h_eq : mvfderiv I f (π₀ z) (mfderiv 𝓘(ℝ, EV) I π₀ z a) = mvfderiv I f y (Dπ a) := by
        have : ∀ q (hq : q = y), ∀ w : TangentSpace I q, HEq w (Dπ a) →
            mvfderiv I f q w = mvfderiv I f y (Dπ a) := by
          rintro _ rfl _ hw; rw [eq_of_heq hw]
        refine this (π₀ z) hpi _ ?_
        have h2 : ∀ q (hq : q = y) (L : EV →L[ℝ] TangentSpace I q),
            (hq ▸ L) = Dπ → HEq (L a) (Dπ a) := by rintro _ rfl L rfl; rfl
        exact h2 (π₀ z) hpi (mfderiv 𝓘(ℝ, EV) I π₀ z) rfl
      exact h_eq
    have hB_has : HasFDerivAt (fun w ↦ w - f (π₀ w))
        (ContinuousLinearMap.id ℝ EV - (mvfderiv I f y).comp Dπ) z :=
      (hasFDerivAt_id z).sub hfπ_has
    have h2_has : HasFDerivAt (fun w ↦ φ (π₀ w) (w - f (π₀ w)))
        ((φ y).comp (ContinuousLinearMap.id ℝ EV - (mvfderiv I f y).comp Dπ)) z := by
      have hc := hA_md.differentiableAt.hasFDerivAt.clm_apply hB_has
      rw [show φ (π₀ z) = φ y from congrArg φ hpi,
        show z - f (π₀ z) = 0 from by rw [hpi, sub_self]] at hc
      simpa using hc
    have hbase_has : HasFDerivAt ψ_base (φ y) z := by
      have hsum := h1_has.add h2_has
      have hlin : (φ y).comp ((mvfderiv I f y).comp Dπ) +
          (φ y).comp (ContinuousLinearMap.id ℝ EV - (mvfderiv I f y).comp Dπ) = φ y := by
        ext a; simp
      rwa [hlin] at hsum
    have hperp_diff : DifferentiableAt ℝ (e_perp ∘ ρ) z :=
      (h_perp_cd.contDiffAt (W₁.isOpen.mem_nhds hzW₁)).differentiableAt (by simp)
    have hq_has : HasFDerivAt q_norm (0 : EV →L[ℝ] ℝ) z := by
      have hn := hperp_diff.hasFDerivAt.norm_sq
      have hz0 : (e_perp ∘ ρ) z = 0 := by
        rw [Function.comp_apply]
        dsimp only [z]
        rw [hrho, map_zero]
      rw [hz0] at hn
      simpa using hn
    have hadd : HasFDerivAt (ψ C) (φ y) z := by
      refine ((hbase_has.add (hq_has.const_mul C)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      rw [smul_zero, add_zero]
    exact hadd.fderiv
  let z₀ := f x₀
  let H₀ := fderiv ℝ (fderiv ℝ ψ_base) z₀
  let Q₀ := fderiv ℝ (fderiv ℝ q_norm) z₀
  let L := fderiv ℝ (e_perp ∘ ρ) z₀
  have hQ₀_eq (a : EV) : Q₀ a a = 2 * ‖L a‖ ^ 2 := by
    have hev_q : fderiv ℝ q_norm =ᶠ[𝓝 z₀]
        fun w ↦ 2 • (innerSL ℝ ((e_perp ∘ ρ) w)).comp (fderiv ℝ (e_perp ∘ ρ) w) := by
      filter_upwards [W₁.isOpen.mem_nhds hz₀_W₁] with w hw
      have hd : DifferentiableAt ℝ (e_perp ∘ ρ) w :=
        (h_perp_cd.contDiffAt (W₁.isOpen.mem_nhds hw)).differentiableAt (by simp)
      exact hd.hasFDerivAt.norm_sq.fderiv
    have hq_at : ContDiffAt ℝ ∞ q_norm z₀ := hq_norm_cd.contDiffAt (W₁.isOpen.mem_nhds hz₀_W₁)
    have hdq : DifferentiableAt ℝ (fderiv ℝ q_norm) z₀ :=
      (hq_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hQa : Q₀ a a = fderiv ℝ (fun w ↦ fderiv ℝ q_norm w a) z₀ a :=
      (TauCeti.fderiv_clm_apply_const_apply hdq a a).symm
    have hev_qa : (fun w ↦ fderiv ℝ q_norm w a) =ᶠ[𝓝 z₀]
        fun w ↦ 2 * ⟪(e_perp ∘ ρ) w, fderiv ℝ (e_perp ∘ ρ) w a⟫_ℝ :=
      hev_q.mono fun w hw ↦ by dsimp only; rw [hw]; simp [innerSL_apply_apply]
    have h_p_at : ContDiffAt ℝ ∞ (e_perp ∘ ρ) z₀ :=
      h_perp_cd.contDiffAt (W₁.isOpen.mem_nhds hz₀_W₁)
    have h_p_diff : DifferentiableAt ℝ (e_perp ∘ ρ) z₀ := h_p_at.differentiableAt (by simp)
    have h_dp_diff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ (e_perp ∘ ρ) w a) z₀ :=
      ((h_p_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const a)
    have h_inner := h_p_diff.hasFDerivAt.inner ℝ h_dp_diff.hasFDerivAt
    have hz0 : (e_perp ∘ ρ) z₀ = 0 := by simp [Function.comp_apply, z₀, (h_in_W₁ hx₀_U₂).2.2]
    rw [hz0] at h_inner
    rw [hQa, hev_qa.fderiv_eq, (h_inner.const_mul 2).fderiv]
    simp [L]
  have hz₀_cod : z₀ ∈ h_imm.codChart.source := by
    have hz₀_W₀ : z₀ ∈ (W₀ : Set EV) := (h_in_W₁ hx₀_U₂).1.1
    exact hz₀_W₀.1
  have hΦc_inj : Function.Injective (fderiv ℝ Φ_c z₀) := by
    let Ψ_c : EM × F_comp → EV := fun p ↦ h_imm.codChart.symm (h_imm.equiv p)
    have hcod_z₀ : h_imm.codChart z₀ ∈ h_imm.codChart.target :=
      h_imm.codChart.map_source hz₀_cod
    have hΦ_diff : DifferentiableAt ℝ Φ_c z₀ :=
      (hΦc_cd.contDiffAt (h_imm.codChart.open_source.mem_nhds hz₀_cod)).differentiableAt (by simp)
    have hΨ_diff : DifferentiableAt ℝ Ψ_c (Φ_c z₀) := by
      have ht : h_imm.equiv (Φ_c z₀) ∈ h_imm.codChart.target := by simpa [Φ_c] using hcod_z₀
      have hc : ContDiffAt ℝ ∞ h_imm.codChart.symm (h_imm.equiv (Φ_c z₀)) :=
        hcod_symm_cd.contDiffAt (h_imm.codChart.open_target.mem_nhds ht)
      exact (hc.comp (Φ_c z₀) h_imm.equiv.contDiff.contDiffAt).differentiableAt (by simp)
    have hev_id : Ψ_c ∘ Φ_c =ᶠ[𝓝 z₀] id := by
      filter_upwards [h_imm.codChart.open_source.mem_nhds hz₀_cod] with w hw
      change h_imm.codChart.symm (h_imm.equiv (h_imm.equiv.symm (h_imm.codChart w))) = w
      rw [h_imm.equiv.apply_symm_apply, h_imm.codChart.left_inv hw]
    have hcomp := fderiv_comp z₀ hΨ_diff hΦ_diff
    rw [hev_id.fderiv_eq, fderiv_id] at hcomp
    intro a b hab
    have h1 := congrArg (fun M0 : EV →L[ℝ] EV ↦ M0 a) hcomp
    have h2 := congrArg (fun M0 : EV →L[ℝ] EV ↦ M0 b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, h2, hab]
  have hhess_pull (C : ℝ) {y : M} (hy : y ∈ U₂) (u v : TangentSpace I y) :
      fderiv ℝ (fderiv ℝ (ψ C)) (f y) (mvfderiv I f y u) (mvfderiv I f y v) = g.inner y u v := by
    have h_symm : IsSymmSndFDerivAt ℝ (ψ C) (f y) :=
      ((hψ_cd C).contDiffAt (W₁.isOpen.mem_nhds (h_in_W₁ hy).1)).isSymmSndFDerivAt (by simp)
    have hev : (fun q ↦ fderiv ℝ (ψ C) (f q)) =ᶠ[𝓝 y] φ := by
      filter_upwards [U₂.isOpen.mem_nhds hy] with q hq; exact hψ_grad C hq
    have hfd_at : ContDiffAt ℝ ∞ (fderiv ℝ (ψ C)) (f y) :=
      ((hψ_cd C).contDiffAt (W₁.isOpen.mem_nhds (h_in_W₁ hy).1)).fderiv_right (m := ∞) (by simp)
    have hfd_md : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV →L[ℝ] ℝ) (fderiv ℝ (ψ C)) (f y) :=
      (hfd_at.differentiableAt (by simp)).mdifferentiableAt
    have hf_md : MDiffAt f y := (hEmb.1.contMDiff y).mdifferentiableAt (by simp)
    have hcomp : mvfderiv I (fun q ↦ fderiv ℝ (ψ C) (f q)) y v =
        fderiv ℝ (fderiv ℝ (ψ C)) (f y) (mvfderiv I f y v) := by
      change mvfderiv I ((fderiv ℝ (ψ C)) ∘ f) y v = _
      rw [mvfderiv_comp_apply y hfd_md hf_md v, TauCeti.mvfderiv_eq_fderiv_apply]
      rfl
    have h_eq := congrArg (fun M0 : TangentSpace I y →L[ℝ] (EV →L[ℝ] ℝ) ↦
      M0 v (mvfderiv I f y u)) hev.mvfderiv_eq
    change (mvfderiv I (fun q ↦ fderiv ℝ (ψ C) (f q)) y v) (mvfderiv I f y u) =
      (mvfderiv I φ y v) (mvfderiv I f y u) at h_eq
    rw [h_symm.eq, ← hcomp, h_eq, ← hEmb.2.2.1 y u v]
  have hL_zero_pos {a : EV} (ha : a ≠ 0) (hLa : L a = 0) : 0 < H₀ a a := by
    have hπ_at : ContMDiffAt 𝓘(ℝ, EV) I ∞ π₀ z₀ := hπ₀_W₁.contMDiffAt (W₁.isOpen.mem_nhds hz₀_W₁)
    have hπ_md : MDiffAt π₀ z₀ := hπ_at.mdifferentiableAt (by simp)
    have hπz₀ : π₀ z₀ = x₀ := (h_in_W₁ hx₀_U₂).2.1
    let v : TangentSpace I x₀ := hπz₀ ▸ mfderiv 𝓘(ℝ, EV) I π₀ z₀ a
    have hf_v : mvfderiv I f x₀ v = fderiv ℝ (f ∘ π₀) z₀ a := by
      have hf_md : MDiffAt f (π₀ z₀) := by
        rw [hπz₀]; exact (hEmb.1.contMDiff x₀).mdifferentiableAt (by simp)
      have h_rhs : mvfderiv 𝓘(ℝ, EV) (f ∘ π₀) z₀ a = fderiv ℝ (f ∘ π₀) z₀ a :=
        TauCeti.mvfderiv_eq_fderiv_apply (f ∘ π₀) z₀ a
      have hfv_eq : mvfderiv I f (π₀ z₀) (mfderiv 𝓘(ℝ, EV) I π₀ z₀ a) = mvfderiv I f x₀ v := by
        have hgen : ∀ q (hq : π₀ z₀ = q),
            mvfderiv I f (π₀ z₀) (mfderiv 𝓘(ℝ, EV) I π₀ z₀ a) =
              mvfderiv I f q (hq ▸ mfderiv 𝓘(ℝ, EV) I π₀ z₀ a) := by
          rintro _ rfl; rfl
        exact hgen x₀ hπz₀
      rw [← h_rhs, mvfderiv_comp_apply z₀ hf_md hπ_md a]
      exact hfv_eq.symm
    have hev_Φ : Φ_c ∘ (f ∘ π₀) =ᶠ[𝓝 z₀]
        (ContinuousLinearMap.inl ℝ EM F_comp).comp (ContinuousLinearMap.fst ℝ EM F_comp) ∘ Φ_c := by
      filter_upwards [W₀.isOpen.mem_nhds (h_in_W₁ hx₀_U₂).1.1] with w hw
      have hwr := h_imm.writtenInCharts hw.2
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, id_eq] at hwr
      change Φ_c (f (π₀ w)) = ((Φ_c w).1, 0)
      dsimp only [Φ_c, π₀]
      rw [hwr, h_imm.equiv.symm_apply_apply]
    have hfπ_diff : DifferentiableAt ℝ (f ∘ π₀) z₀ := by
      have hf_md : MDiffAt f (π₀ z₀) := by
        rw [hπz₀]; exact (hEmb.1.contMDiff x₀).mdifferentiableAt (by simp)
      exact (hf_md.comp z₀ hπ_md).hasMFDerivAt.hasFDerivAt.differentiableAt
    have hΦ_diff : DifferentiableAt ℝ Φ_c z₀ :=
      (hΦc_cd.contDiffAt (h_imm.codChart.open_source.mem_nhds hz₀_cod)).differentiableAt (by simp)
    have hΦ_diff' : DifferentiableAt ℝ Φ_c ((f ∘ π₀) z₀) := by
      change DifferentiableAt ℝ Φ_c (f (π₀ z₀)); rwa [hπz₀]
    let K_lin : EM × F_comp →L[ℝ] EM × F_comp :=
      (ContinuousLinearMap.inl ℝ EM F_comp).comp (ContinuousLinearMap.fst ℝ EM F_comp)
    have hK_lin_fderiv : fderiv ℝ (K_lin ∘ Φ_c) z₀ = K_lin.comp (fderiv ℝ Φ_c z₀) :=
      (K_lin.hasFDerivAt.comp z₀ hΦ_diff.hasFDerivAt).fderiv
    have hdiff_eq := hev_Φ.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z₀ hΦ_diff' hfπ_diff, hK_lin_fderiv] at hdiff_eq
    have hfa := congrArg (fun M0 : EV →L[ℝ] EM × F_comp ↦ M0 a) hdiff_eq
    simp only [K_lin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hfa
    have ha2 : (fderiv ℝ Φ_c z₀ a).2 = 0 := by
      let K_perp : EM × F_comp →L[ℝ] EuclideanSpace ℝ (Fin r) :=
        (e_perp : F_comp →L[ℝ] EuclideanSpace ℝ (Fin r)).comp
          (ContinuousLinearMap.snd ℝ EM F_comp)
      have hρ_eq : e_perp ∘ ρ = K_perp ∘ Φ_c := rfl
      have hK_perp_fderiv : fderiv ℝ (K_perp ∘ Φ_c) z₀ = K_perp.comp (fderiv ℝ Φ_c z₀) :=
        (K_perp.hasFDerivAt.comp z₀ hΦ_diff.hasFDerivAt).fderiv
      have hLa' : e_perp (fderiv ℝ Φ_c z₀ a).2 = 0 := by
        simpa [L, hρ_eq, hK_perp_fderiv, K_perp] using hLa
      exact e_perp.injective (hLa'.trans (map_zero _).symm)
    have hΦ_eq_a : fderiv ℝ Φ_c ((f ∘ π₀) z₀) (fderiv ℝ (f ∘ π₀) z₀ a) = fderiv ℝ Φ_c z₀ a :=
      hfa.trans (Prod.ext rfl ha2.symm)
    have hfπ_z₀ : (f ∘ π₀) z₀ = z₀ := by change f (π₀ z₀) = z₀; rw [hπz₀]
    rw [hfπ_z₀] at hΦ_eq_a
    have ha_eq : mvfderiv I f x₀ v = a := hf_v.trans (hΦc_inj hΦ_eq_a)
    have hv_ne : v ≠ 0 := fun hv0 ↦ ha (by rw [← ha_eq, hv0, map_zero])
    have hψ₀_at : fderiv ℝ (fderiv ℝ ψ_base) z₀ a a =
        fderiv ℝ (fderiv ℝ (ψ 0)) z₀ (mvfderiv I f x₀ v) (mvfderiv I f x₀ v) := by
      have hpsi0 : ψ 0 = ψ_base := funext fun w ↦ by simp [ψ]
      rw [ha_eq, hpsi0]
    rw [show H₀ a a = fderiv ℝ (fderiv ℝ ψ_base) z₀ a a from rfl, hψ₀_at,
      hhess_pull 0 hx₀_U₂ v v]
    exact g.pos x₀ v hv_ne
  have h_exists_C : ∃ C : ℝ, ∀ a : EV, a ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (ψ C)) z₀ a a := by
    have hhess_lin (C : ℝ) : fderiv ℝ (fderiv ℝ (ψ C)) z₀ = H₀ + C • Q₀ := by
      have h_ev : fderiv ℝ (ψ C) =ᶠ[𝓝 z₀] fun w ↦ fderiv ℝ ψ_base w + C • fderiv ℝ q_norm w := by
        filter_upwards [W₁.isOpen.mem_nhds hz₀_W₁] with w hw
        have hb : DifferentiableAt ℝ ψ_base w :=
          (hψ_base_cd.contDiffAt (W₁.isOpen.mem_nhds hw)).differentiableAt (by simp)
        have hq : DifferentiableAt ℝ q_norm w :=
          (hq_norm_cd.contDiffAt (W₁.isOpen.mem_nhds hw)).differentiableAt (by simp)
        exact (hb.hasFDerivAt.add (hq.hasFDerivAt.const_mul C)).fderiv
      have hb1 : DifferentiableAt ℝ (fderiv ℝ ψ_base) z₀ :=
        ((hψ_base_cd.contDiffAt (W₁.isOpen.mem_nhds hz₀_W₁)).fderiv_right
          (m := ∞) (by simp)).differentiableAt (by simp)
      have hq1 : DifferentiableAt ℝ (fderiv ℝ q_norm) z₀ :=
        ((hq_norm_cd.contDiffAt (W₁.isOpen.mem_nhds hz₀_W₁)).fderiv_right
          (m := ∞) (by simp)).differentiableAt (by simp)
      exact h_ev.fderiv_eq.trans (hb1.hasFDerivAt.add (hq1.hasFDerivAt.const_smul C)).fderiv
    by_cases hNontriv : Nontrivial EV
    · let S_sph : Set EV := Metric.sphere (0 : EV) 1
      have hS_comp : IsCompact S_sph := isCompact_sphere (0 : EV) 1
      have hH_cont : Continuous fun a : EV ↦ H₀ a a :=
        (H₀.continuous₂).comp (continuous_id.prodMk continuous_id)
      have hQ_cont : Continuous fun a : EV ↦ Q₀ a a :=
        (Q₀.continuous₂).comp (continuous_id.prodMk continuous_id)
      let K : Set EV := S_sph ∩ {a : EV | H₀ a a ≤ 0}
      have hK_comp : IsCompact K := hS_comp.inter_right (isClosed_le hH_cont continuous_const)
      have hQ_pos_on_K : ∀ a ∈ K, 0 < Q₀ a a := fun a haK ↦ by
        have ha_ne : a ≠ 0 := fun h0 ↦ by
          have hs : ‖a‖ = 1 := by simpa [S_sph, Metric.mem_sphere, dist_zero_right] using haK.1
          simp [h0] at hs
        have hnn : 0 ≤ Q₀ a a := by rw [hQ₀_eq a]; positivity
        refine hnn.lt_of_ne' fun hQ0 ↦ ?_
        have hLa : L a = 0 := by
          have : 2 * ‖L a‖ ^ 2 = 0 := (hQ₀_eq a).symm.trans hQ0
          have : ‖L a‖ ^ 2 = 0 := by linarith
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        exact haK.2.not_gt (hL_zero_pos ha_ne hLa)
      obtain ⟨C, _, hC_pos_sph⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ S_sph, 0 < (H₀ + C • Q₀) a a := by
        by_cases hK_ne : K.Nonempty
        · obtain ⟨a_min, ha_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hQ_cont.continuousOn
          obtain ⟨a_max, ha_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hH_cont.neg.continuousOn
          have hQ_min_pos : 0 < Q₀ a_min a_min := hQ_pos_on_K a_min ha_min
          let C := max 1 ((-H₀ a_max a_max + 1) / Q₀ a_min a_min)
          refine ⟨C, le_max_left _ _, fun a haS ↦ ?_⟩
          by_cases haK : a ∈ K
          · have hC1 : (-H₀ a_max a_max + 1) / Q₀ a_min a_min ≤ C := le_max_right _ _
            have h1 : -H₀ a a ≤ -H₀ a_max a_max := hmax haK
            have h2 : Q₀ a_min a_min ≤ Q₀ a a := hmin haK
            have hnum_pos : 0 < -H₀ a_max a_max + 1 := by
              have : H₀ a_max a_max ≤ 0 := ha_max.2; linarith
            have hprod1 : -H₀ a_max a_max + 1 ≤ C * Q₀ a_min a_min :=
              (div_le_iff₀ hQ_min_pos).mp hC1
            have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
            have hprod2 : C * Q₀ a_min a_min ≤ C * Q₀ a a :=
              mul_le_mul_of_nonneg_left h2 hC_pos.le
            change 0 < H₀ a a + C * Q₀ a a
            linarith
          · have haH : 0 < H₀ a a := by by_contra hle; exact haK ⟨haS, not_lt.mp hle⟩
            have hQnn : 0 ≤ Q₀ a a := by rw [hQ₀_eq a]; positivity
            have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
            change 0 < H₀ a a + C * Q₀ a a
            nlinarith
        · refine ⟨1, le_rfl, fun a haS ↦ ?_⟩
          have haH : 0 < H₀ a a := by by_contra hle; exact hK_ne ⟨a, haS, not_lt.mp hle⟩
          have hQnn : 0 ≤ Q₀ a a := by rw [hQ₀_eq a]; positivity
          change 0 < H₀ a a + 1 * Q₀ a a
          linarith
      refine ⟨C, fun a ha ↦ ?_⟩
      let u := ‖a‖⁻¹ • a
      have huS : u ∈ S_sph := by
        simp [S_sph, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
      have hau : a = ‖a‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr ha) a).symm
      rw [hhess_lin C, hau]
      have hpos_u := hC_pos_sph u huS
      have h_scale : (H₀ + C • Q₀) (‖a‖ • u) (‖a‖ • u) = ‖a‖ ^ 2 * (H₀ + C • Q₀) u u := by
        simp [map_smul]; ring
      rw [h_scale]
      exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) hpos_u
    · rw [not_nontrivial_iff_subsingleton] at hNontriv
      exact ⟨1, fun a ha ↦ absurd (Subsingleton.elim a 0) ha⟩
  obtain ⟨C, hC_pos⟩ := h_exists_C
  let ψC := ψ C
  have h_exists_open : ∃ Ω : Opens EV, z₀ ∈ Ω ∧ (Ω : Set EV) ⊆ W₁ ∧
      ∀ w ∈ Ω, ∀ a : EV, a ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψC) w a a := by
    let H_op (w : EV) := fderiv ℝ (fderiv ℝ ψC) w
    have hH_cont : ContinuousAt H_op z₀ :=
      (((hψ_cd C).contDiffAt (W₁.isOpen.mem_nhds hz₀_W₁)).fderiv_right
        (m := ∞) (by simp)).continuousAt_fderiv (by simp)
    by_cases hNontriv : Nontrivial EV
    · obtain ⟨e₀, he₀⟩ := exists_ne (0 : EV)
      let S_sph : Set EV := Metric.sphere (0 : EV) 1
      have hS_ne : S_sph.Nonempty := ⟨‖e₀‖⁻¹ • e₀, by
        simp [S_sph, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]⟩
      have hS_comp : IsCompact S_sph := isCompact_sphere (0 : EV) 1
      have hHz_cont : Continuous fun a : EV ↦ H_op z₀ a a :=
        ((H_op z₀).continuous₂).comp (continuous_id.prodMk continuous_id)
      obtain ⟨a₀, ha₀S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hHz_cont.continuousOn
      have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by
        have hs : ‖a₀‖ = 1 := by simpa [S_sph, Metric.mem_sphere, dist_zero_right] using ha₀S
        simp [h0] at hs
      let δ := H_op z₀ a₀ a₀
      have hδ_pos : 0 < δ := hC_pos a₀ ha₀_ne
      obtain ⟨V_open, hV_sub, hV_open, hz₀_V⟩ :=
        mem_nhds_iff.mp (hH_cont.eventually (Metric.ball_mem_nhds (H_op z₀) (half_pos hδ_pos)))
      let Ω : Opens EV := ⟨(W₁ : Set EV) ∩ V_open, W₁.isOpen.inter hV_open⟩
      refine ⟨Ω, ⟨hz₀_W₁, hz₀_V⟩, inter_subset_left, fun w hw a ha ↦ ?_⟩
      let u := ‖a‖⁻¹ • a
      have huS : u ∈ S_sph := by
        simp [S_sph, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
      have hu_norm : ‖u‖ = 1 := by
        simpa [S_sph, Metric.mem_sphere, dist_zero_right] using huS
      have hdiff_lt : |H_op w u u - H_op z₀ u u| < δ / 2 := by
        have h1 : ‖H_op w - H_op z₀‖ < δ / 2 := by simpa [dist_eq_norm] using hV_sub hw.2
        have h2 : |H_op w u u - H_op z₀ u u| ≤ ‖H_op w - H_op z₀‖ := by
          simpa [hu_norm, Real.norm_eq_abs] using (H_op w - H_op z₀).le_opNorm₂ u u
        exact lt_of_le_of_lt h2 h1
      have hwu_pos : 0 < H_op w u u := by
        have hmin_u : δ ≤ H_op z₀ u u := hmin huS
        have := (abs_lt.mp hdiff_lt).1
        linarith
      have hau : a = ‖a‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr ha) a).symm
      rw [show fderiv ℝ (fderiv ℝ ψC) w a a = H_op w a a from rfl, hau]
      have h_scale : H_op w (‖a‖ • u) (‖a‖ • u) = ‖a‖ ^ 2 * H_op w u u := by
        simp [map_smul]; ring
      rw [h_scale]
      exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) hwu_pos
    · rw [not_nontrivial_iff_subsingleton] at hNontriv
      exact ⟨W₁, hz₀_W₁, Subset.rfl, fun _ _ a ha ↦ absurd (Subsingleton.elim a 0) ha⟩
  obtain ⟨Ω, hz₀_Ω, hΩ_W₁, hpos_Ω⟩ := h_exists_open
  let U : Opens M := ⟨(U₂ : Set M) ∩ f ⁻¹' (Ω : Set EV),
    U₂.isOpen.inter (Ω.isOpen.preimage hEmb.1.contMDiff.continuous)⟩
  refine ⟨U, Ω, ψC, ⟨hx₀_U₂, hz₀_Ω⟩, fun _ hy ↦ hy.2, (hψ_cd C).mono hΩ_W₁, hpos_Ω,
    fun y hy ↦ hψ_grad C hy.1, fun y hy u v ↦ hhess_pull C hy.1 u v⟩

end Extension

end Papers.arxiv_2103_10102
