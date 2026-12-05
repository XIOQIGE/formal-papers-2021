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

public import Papers.arxiv_2103_10102.GaussCodazziRicci
public import Papers.arxiv_2103_10102.LocalNormalFrame

import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Necessity of the Gauss–Codazzi–Ricci Equations for Statistical Embeddings

Formalization of the necessity direction of Section 3.1 of `arXiv:2103.10102v1`.

## Source correspondence

- `inducedSecondFundamentalForm`, `inducedDualSecondFundamentalForm`,
  `inducedNormalConnectionForm` (§3.1): the extrinsic tensors `h^a`, `h^*_a`, and `τ^a_b` defined
  along a local orthonormal normal frame `(ν_a)`.
- `isGaussCodazziRicci_of_isStatisticalEmbedding` (§3.1): along a statistical embedding
  `f : M → S` into a flat statistical manifold `(S, G, D)` of codimension `r`, the induced
  extrinsic tensors satisfy the Gauss–Codazzi–Ricci equations `IsGaussCodazziRicci`
  (`(3.3)`).
- `isGaussCodazziRicci_of_isStatisticalEmbedding_sub`: automatic codimension
  `r = finrank ℝ EN - finrank ℝ EM` variant.

## Formalization notes

None (targets the corrected `IsGaussCodazziRicci` predicate in `DirectSumBundle.lean`; see
`ErrataCounterexamples.lean`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

noncomputable section

namespace Papers.arxiv_2103_10102

section NecessityGCR

variable {EM HM M EN HN S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
private lemma mdifferentiableAt_pullback_mfderiv_sec (f : C^∞⟮I, M; J, S⟯)
    {W : Π y : M, TangentSpace I y} {x : M} (hW : MDiffAt (T% W) x) :
    MDiffAt (fun y : M ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y
      ((mfderiv I J f y (W y) : TangentSpace J (f y)))) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt EN (TangentSpace J : S → Type _) (f x)
  have hx_chart : f x ∈ (chartAt HN (f x)).source := mem_chart_source HN (f x)
  have hx_base : f x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (f x)
  let ψ : M → EN := extChartAt J (f x) ∘ f
  have hψ : ContMDiffAt I 𝓘(ℝ, EN) ∞ ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := ∞) hx_chart).comp x (f.contMDiff x)
  let sec : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
    fun y ↦ mfderiv I J f y (W y)
  rw [mdifferentiableAt_section (IB := I) (F := EN)
    (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) (s := sec)]
  refine (TauCeti.mdifferentiableAt_mvfderiv_apply hψ (by simp) hW).congr_of_eventuallyEq ?_
  filter_upwards [(f.contMDiff x).continuousAt.preimage_mem_nhds
    ((chartAt HN (f x)).open_source.mem_nhds hx_chart),
    (f.contMDiff x).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx_base)]
    with y hy hyb
  change (e ⟨f y, sec y⟩).2 = mvfderiv I ψ y (W y)
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hyb,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy)
    ((f.contMDiff y).mdifferentiableAt (by simp)) (W y)).symm

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
private lemma christoffelMap_symm_of_isTorsionFree
    {cov : CovariantDerivative J EN (TangentSpace J : S → Type _)} (ht : cov.IsTorsionFree)
    (e : Trivialization EN (TotalSpace.proj : TangentBundle J S → S)) [MemTrivializationAtlas e]
    {b : Module.Basis (Fin (Module.finrank ℝ EN)) ℝ EN} {z : S} (hz : z ∈ e.baseSet)
    (hconst : e = trivializationAt EN (TangentSpace J : S → Type _) z) (u v : EN) :
    TauCeti.Manifold.christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) z u v =
      TauCeti.Manifold.christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) z v u := by
  subst hconst
  have : IsManifold J (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) (by simp)
  let e₀ := trivializationAt EN (TangentSpace J : S → Type _) z
  let U : Π y : S, TangentSpace J y := fun y ↦ e₀.symm y u
  let V : Π y : S, TangentSpace J y := fun y ↦ e₀.symm y v
  have hU : MDiffAt (T% U) z := TangentBundle.mdifferentiableAt_trivializationAt_symm_apply z u
  have hV : MDiffAt (T% V) z := TangentBundle.mdifferentiableAt_trivializationAt_symm_apply z v
  have hchart_eq (w : EN) :
      (fun y ↦ mvfderiv J (extChartAt J z) y (e₀.symm y w)) =ᶠ[𝓝 z] fun _ ↦ w := by
    filter_upwards [chart_source_mem_nhds HN z] with y hy
    let w₀ : TangentSpace J z := w
    have hext := TauCeti.Manifold.extend_eq_trivializationAt_symm (I := J) (x := z) w₀
    have h1 := TauCeti.Manifold.mfderiv_extChartAt_extend (I := J) (x := z) w₀ hy
    rw [hext] at h1
    exact h1
  have hlie : mlieBracket J V U z = 0 := by
    have h0 := TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt (I := J) (V := V) (W := U) hV hU
      (v := (0 : TangentSpace J z)) ?_
    · exact h0.symm
    · rw [map_zero, (hchart_eq u).mvfderiv_eq, (hchart_eq v).mvfderiv_eq]
      simp [mvfderiv_const, zero_apply]
  have htor := (CovariantDerivative.isTorsionFree_iff cov).mp ht hV hU
  rw [hlie, sub_eq_zero] at htor
  have h1 := TauCeti.Manifold.covariantDerivative_symm_apply_symm b
    (cov.isCovariantDerivativeOn (s := e₀.baseSet)) hz u v
  have h2 := TauCeti.Manifold.covariantDerivative_symm_apply_symm b
    (cov.isCovariantDerivativeOn (s := e₀.baseSet)) hz v u
  have heq : e₀.symm z (TauCeti.Manifold.christoffelMap b
      (cov.isCovariantDerivativeOn (s := e₀.baseSet)) z u v) =
      e₀.symm z (TauCeti.Manifold.christoffelMap b
      (cov.isCovariantDerivativeOn (s := e₀.baseSet)) z v u) := by
    change cov U z (e₀.symm z v) = cov V z (e₀.symm z u) at htor
    rw [← h1, ← h2]; exact htor
  exact (e₀.continuousLinearEquivAt ℝ z hz).symm.injective (by
    simpa [Bundle.Trivialization.symmL_apply _ hz] using heq)

private lemma pullback_mfderiv_torsion_eq_zero
    {cov : CovariantDerivative J EN (TangentSpace J : S → Type _)} (ht : cov.IsTorsionFree)
    (f : C^∞⟮I, M; J, S⟯) {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (cov.pullback I f (fun y ↦ mfderiv I J f y (Y y)) x (X x) : TangentSpace J (f x)) -
        cov.pullback I f (fun y ↦ mfderiv I J f y (X y)) x (Y x) =
      mfderiv I J f x (mlieBracket I X Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt EN (TangentSpace J : S → Type _) (f x)
  have hx_chart : f x ∈ (chartAt HN (f x)).source := mem_chart_source HN (f x)
  have hx_base : f x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (f x)
  let ψ : M → EN := extChartAt J (f x) ∘ f
  have hψ_loc : ContMDiffAt I 𝓘(ℝ, EN) ∞ ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := ∞) hx_chart).comp x (f.contMDiff x)
  have heq : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I y,
      e.continuousLinearMapAt ℝ (f y) (mfderiv I J f y w) = mvfderiv I ψ y w := by
    filter_upwards [(f.contMDiff x).continuousAt.preimage_mem_nhds
      ((chartAt HN (f x)).open_source.mem_nhds hx_chart)] with y hy w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy)
      ((f.contMDiff y).mdifferentiableAt (by simp)) w).symm
  let fY : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
    fun y ↦ mfderiv I J f y (Y y)
  let fX : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
    fun y ↦ mfderiv I J f y (X y)
  have hsY : MDiffAt (fun y : M ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y (fY y)) x :=
    mdifferentiableAt_pullback_mfderiv_sec f hY
  have hsX : MDiffAt (fun y : M ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y (fX y)) x :=
    mdifferentiableAt_pullback_mfderiv_sec f hX
  apply (e.continuousLinearEquivAt ℝ (f x) hx_base).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hx_base]
  let a : TangentSpace J (f x) := cov.pullback I f fY x (X x)
  let b : TangentSpace J (f x) := cov.pullback I f fX x (Y x)
  have ha := CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply cov f e hx_base
    ((f.contMDiff x).mdifferentiableAt (by simp)) hsY (X x)
  have hb := CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply cov f e hx_base
    ((f.contMDiff x).mdifferentiableAt (by simp)) hsX (Y x)
  change e.continuousLinearMapAt ℝ (f x) (a - b) =
    e.continuousLinearMapAt ℝ (f x) (mfderiv I J f x (mlieBracket I X Y x))
  rw [map_sub, ha, hb,
    Filter.EventuallyEq.mvfderiv_eq (heq.mono fun y hy ↦ hy (Y y)),
    Filter.EventuallyEq.mvfderiv_eq (heq.mono fun y hy ↦ hy (X y)),
    heq.self_of_nhds (Y x), heq.self_of_nhds (X x), heq.self_of_nhds (mlieBracket I X Y x),
    christoffelMap_symm_of_isTorsionFree ht e hx_base rfl
      (mvfderiv I ψ x (X x)) (mvfderiv I ψ x (Y x)),
    add_sub_add_right_eq_sub, ← mvfderiv_mlieBracket hψ_loc (by simp) hX hY]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] [IsManifold J ∞ S] in
/-- Induced second fundamental form `h^a(u, v) = G(D^*_u ν_a, f_* v)` along a normal frame `ν`
(§3.1). -/
def inducedSecondFundamentalForm
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯) {r : ℕ} (ν : Fin r → Π x : M, TangentSpace J (f x))
    (a : Fin r) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
    ((G.inner (f x)).comp ((G.toNondegenerateMetric.conjugateConnection D).pullback I f (ν a) x))

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] [IsManifold J ∞ S] in
/-- Induced dual second fundamental form `h^*_a(u, v) = G(D_u ν_a, f_* v)` along a normal frame
`ν` (§3.1). -/
def inducedDualSecondFundamentalForm
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯) {r : ℕ} (ν : Fin r → Π x : M, TangentSpace J (f x))
    (a : Fin r) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
    ((G.inner (f x)).comp (D.pullback I f (ν a) x))

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] [IsManifold J ∞ S] in
/-- Induced normal connection `1`-form `τ^a_b(u) = G(D_u ν_b, ν_a)` along a normal frame `ν`
(§3.1). -/
def inducedNormalConnectionForm
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯) {r : ℕ} (ν : Fin r → Π x : M, TangentSpace J (f x))
    (a b : Fin r) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (G.inner (f x) (ν a x)).comp (D.pullback I f (ν b) x)

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
/-- Evaluation formula for the induced second fundamental form `h^a(u, v) = G(D^*_u ν_a, df(v))`.
-/
@[simp]
theorem inducedSecondFundamentalForm_apply
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯) {r : ℕ} (ν : Fin r → Π x : M, TangentSpace J (f x))
    (a : Fin r) (x : M) (u v : TangentSpace I x) :
    inducedSecondFundamentalForm G D f ν a x u v =
      G.inner (f x) ((G.toNondegenerateMetric.conjugateConnection D).pullback I f (ν a) x u)
        (mfderiv I J f x v) := by
  simp only [inducedSecondFundamentalForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]
  rfl

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
/-- Evaluation formula for the induced dual second fundamental form
`h^*_a(u, v) = G(D_u ν_a, df(v))`. -/
@[simp]
theorem inducedDualSecondFundamentalForm_apply
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯) {r : ℕ} (ν : Fin r → Π x : M, TangentSpace J (f x))
    (a : Fin r) (x : M) (u v : TangentSpace I x) :
    inducedDualSecondFundamentalForm G D f ν a x u v =
      G.inner (f x) (D.pullback I f (ν a) x u) (mfderiv I J f x v) := by
  simp only [inducedDualSecondFundamentalForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]
  rfl

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
/-- Evaluation formula for the induced normal connection `1`-form `τ^a_b(u) = G(D_u ν_b, ν_a)`. -/
@[simp]
theorem inducedNormalConnectionForm_apply
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯) {r : ℕ} (ν : Fin r → Π x : M, TangentSpace J (f x))
    (a b : Fin r) (x : M) (u : TangentSpace I x) :
    inducedNormalConnectionForm G D f ν a b x u =
      G.inner (f x) (D.pullback I f (ν b) x u) (ν a x) := by
  exact G.symm (f x) (ν a x) _

private lemma contMDiff_pullback_clm_comp [T2Space S]
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    [ContMDiffCovariantDerivative D ∞]
    (f : C^∞⟮I, M; J, S⟯) {r : ℕ} {ν : Fin r → Π x : M, TangentSpace J (f x)}
    (hν : ∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
      (fun y : M ↦ TotalSpace.mk' EN (E := TangentSpace J) (f y) (ν a y))) :
    (∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (inducedDualSecondFundamentalForm G D f ν a x))) ∧
    (∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (inducedNormalConnectionForm G D f ν a b x))) := by
  let _ : ContMDiffVectorBundle ∞ EN ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : S → Type _) I f
  have hν_pb (a : Fin r) : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y
        (ν a y)) := fun y ↦
    (Bundle.Pullback.contMDiffAt_iff f (f.contMDiff y)).mpr ⟨contMDiffAt_id, hν a y⟩
  have hDν (a : Fin r) : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EN)) ∞
      (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EN)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) z)
        y (D.pullback I f (ν a) y)) :=
    contMDiffOn_univ.mp <| (ContMDiffCovariantDerivative.contMDiff
      (cov := D.pullback I f)).contMDiff (contMDiffOn_univ.mpr (by simpa using hν_pb a))
  let bT := Module.finBasis ℝ EM
  refine ⟨fun a x₀ ↦ ?_, fun a b x₀ ↦ ?_⟩
  · let eT := trivializationAt EM (TangentSpace I : M → Type _) x₀
    have hx₀ : x₀ ∈ eT.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x₀
    refine ContMDiffOn.contMDiffAt ?_ (eT.open_baseSet.mem_nhds hx₀)
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bT) (e := eT)
      (e' := trivializationAt (EM →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀)
      (f := id) (u := eT.baseSet) contMDiffOn_id
      (fun y hy ↦ ⟨hy, ⟨hy, Set.mem_univ _⟩⟩) fun i ↦ ?_
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bT) (e := eT)
      (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀)
      (f := id) (u := eT.baseSet) contMDiffOn_id
      (fun y hy ↦ ⟨hy, Set.mem_univ _⟩) fun j y hy ↦ ?_
    let Xi : Π z : M, TangentSpace I z := eT.localFrame bT i
    let Xj : Π z : M, TangentSpace I z := eT.localFrame bT j
    have hXi : CMDiff[eT.baseSet] ∞ (T% Xi) := eT.contMDiffOn_localFrame_baseSet ∞ bT i
    have hXj : CMDiff[eT.baseSet] ∞ (T% Xj) := eT.contMDiffOn_localFrame_baseSet ∞ bT j
    have hDν_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN)) ∞
        (fun z ↦ TotalSpace.mk' EN (E := TangentSpace J) (f z) (D.pullback I f (ν a) z (Xi z)))
        y :=
      ((Bundle.Pullback.contMDiffAt_iff f (f.contMDiff y)).mp
        ((hDν a).contMDiffOn.clm_bundle_apply hXi y hy |>.contMDiffAt
          (eT.open_baseSet.mem_nhds hy))).2
    have hXj_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN)) ∞
        (fun z ↦ TotalSpace.mk' EN (E := TangentSpace J) (f z) (mfderiv I J f z (Xj z))) y :=
      (f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp y
        ((hXj y hy).contMDiffAt (eT.open_baseSet.mem_nhds hy))
    have hG_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) ∞
        (fun z ↦ TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ)
          (E := fun w : S ↦ TangentSpace J w →L[ℝ] TangentSpace J w →L[ℝ] ℝ)
          (f z) (G.inner (f z))) y :=
      (G.contMDiff (f y)).comp y (f.contMDiff y)
    have hG_y := hG_at.clm_bundle_apply
      (E₂ := fun w : S ↦ TangentSpace J w →L[ℝ] ℝ) hDν_at
    have hpair := ContMDiffAt.clm_bundle_apply (E₂ := Bundle.Trivial S ℝ) hG_y hXj_at
    have hS := (Bundle.contMDiffAt_totalSpace_iff.mp hpair).2
    simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] at hS
    exact (Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, hS⟩).contMDiffWithinAt
  · let eT := trivializationAt EM (TangentSpace I : M → Type _) x₀
    have hx₀ : x₀ ∈ eT.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x₀
    refine ContMDiffOn.contMDiffAt ?_ (eT.open_baseSet.mem_nhds hx₀)
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bT) (e := eT)
      (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀)
      (f := id) (u := eT.baseSet) contMDiffOn_id
      (fun y hy ↦ ⟨hy, Set.mem_univ _⟩) fun i y hy ↦ ?_
    let Xi : Π z : M, TangentSpace I z := eT.localFrame bT i
    have hXi : CMDiff[eT.baseSet] ∞ (T% Xi) := eT.contMDiffOn_localFrame_baseSet ∞ bT i
    have hDν_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN)) ∞
        (fun z ↦ TotalSpace.mk' EN (E := TangentSpace J) (f z) (D.pullback I f (ν b) z (Xi z)))
        y :=
      ((Bundle.Pullback.contMDiffAt_iff f (f.contMDiff y)).mp
        ((hDν b).contMDiffOn.clm_bundle_apply hXi y hy |>.contMDiffAt
          (eT.open_baseSet.mem_nhds hy))).2
    have hG_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) ∞
        (fun z ↦ TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ)
          (E := fun w : S ↦ TangentSpace J w →L[ℝ] TangentSpace J w →L[ℝ] ℝ)
          (f z) (G.inner (f z))) y :=
      (G.contMDiff (f y)).comp y (f.contMDiff y)
    have hG_y := hG_at.clm_bundle_apply
      (E₂ := fun w : S ↦ TangentSpace J w →L[ℝ] ℝ) (hν a y)
    have hpair := ContMDiffAt.clm_bundle_apply (E₂ := Bundle.Trivial S ℝ) hG_y hDν_at
    have hS := (Bundle.contMDiffAt_totalSpace_iff.mp hpair).2
    simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] at hS
    exact (Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, hS⟩).contMDiffWithinAt

omit [FiniteDimensional ℝ EN] in
private lemma eq_mfderiv_orthogonalTangentProj_add_sum_normal
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    {r : ℕ} (ν : Fin r → Π x : M, TangentSpace J (f x))
    (hν_orth : ∀ x a b, G.inner (f x) (ν a x) (ν b x) = if a = b then 1 else 0)
    (hν_tan : ∀ x a (z : TangentSpace I x), G.inner (f x) (ν a x) (mfderiv I J f x z) = 0)
    (hspan : ∀ x : M,
      LinearMap.range (mfderiv I J f x).toLinearMap ⊔
        Submodule.span ℝ (Set.range (fun a : Fin r ↦ ν a x)) = ⊤)
    (x : M) (w : TangentSpace J (f x)) :
    w = mfderiv I J f x (orthogonalTangentProj G f hinj x w) +
      ∑ a : Fin r, G.inner (f x) w (ν a x) • ν a x := by
  let d : TangentSpace J (f x) := w -
    (mfderiv I J f x (orthogonalTangentProj G f hinj x w) +
      ∑ a : Fin r, G.inner (f x) w (ν a x) • ν a x)
  have hd_tan (z : TangentSpace I x) : G.inner (f x) d (mfderiv I J f x z) = 0 := by
    dsimp only [d]
    rw [map_sub, sub_apply, map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have h1 : G.inner (f x) (mfderiv I J f x (orthogonalTangentProj G f hinj x w))
        (mfderiv I J f x z) = G.inner (f x) w (mfderiv I J f x z) := by
      rw [← Bundle.ContMDiffRiemannianMetric.pullback_inner G f f.contMDiff hinj x
        (orthogonalTangentProj G f hinj x w) z, orthogonalTangentProj_inner]
    have h2 : ∑ a : Fin r, G.inner (f x) (G.inner (f x) w (ν a x) • ν a x)
        (mfderiv I J f x z) = 0 := Finset.sum_eq_zero fun a _ ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, hν_tan x a z, mul_zero]
    rw [h1, h2, add_zero, sub_self]
  have hd_norm (b : Fin r) : G.inner (f x) d (ν b x) = 0 := by
    dsimp only [d]
    rw [map_sub, sub_apply, map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
      G.symm (f x) (mfderiv I J f x (orthogonalTangentProj G f hinj x w)) (ν b x), hν_tan,
      zero_add, Finset.sum_eq_single b (fun a _ hab ↦ by
        rw [map_smul, smul_apply, smul_eq_mul, hν_orth x a b]
        simp [hab])
        (fun hm ↦ absurd (Finset.mem_univ b) hm),
      map_smul, smul_apply, smul_eq_mul, hν_orth x b b]
    simp
  have hd_all : ∀ ξ : TangentSpace J (f x), G.inner (f x) d ξ = 0 := by
    intro ξ
    have hξ : ξ ∈ LinearMap.range (mfderiv I J f x).toLinearMap ⊔
        Submodule.span ℝ (Set.range (fun a : Fin r ↦ ν a x)) := by
      rw [hspan x]; exact Submodule.mem_top
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩ := Submodule.mem_sup.mp hξ
    obtain ⟨z, rfl⟩ := hξ₁
    rw [map_add, show G.inner (f x) d ((mfderiv I J f x).toLinearMap z) = 0 from hd_tan z,
      zero_add]
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hξ₂
    obtain ⟨c, hc⟩ := hξ₂
    have hc' : ∑ b : Fin r, c b • ν b x = ξ₂ := by
      rw [← hc]
      exact (Finsupp.sum_fintype c (fun b r ↦ r • ν b x) (fun _ ↦ zero_smul ℝ _)).symm
    rw [← hc', map_sum]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [map_smul, smul_eq_mul, hd_norm b, mul_zero]
  exact sub_eq_zero.mp (by
    by_contra hd0
    exact (G.pos (f x) d hd0).ne' (hd_all d))

omit [FiniteDimensional ℝ EM] in
private lemma inducedSecondFundamentalForm_eq_neg_inner
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {r : ℕ} {U : Opens M} (fU : C^∞⟮I, U; J, S⟯)
    (ν : Fin r → Π y : U, TangentSpace J (fU (y : U)))
    (hν_cd : ∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
      (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (fU y) (ν a y)))
    (hν_tan : ∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
      G.inner (fU y) (ν a y) (mfderiv I J fU y z) = 0)
    (a : Fin r) (y : U) {Y : Π w : U, TangentSpace I w}
    (hY : MDiffAt (T% Y) y) (u : TangentSpace I y) :
    inducedSecondFundamentalForm G D fU ν a y u (Y y) =
      -G.inner (fU y)
        (D.pullback I fU (fun w : U ↦ (mfderiv I J fU w (Y w) : TangentSpace J (fU w))) y u)
        (ν a y) := by
  let _ : ContMDiffVectorBundle ∞ EN ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : S → Type _) I fU
  let νU : Fin r → Π w : U, ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w :=
    fun b w ↦ ν b w
  have hν_pb (b : Fin r) : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun w : U ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w
        (νU b w)) := fun w ↦
    (Bundle.Pullback.contMDiffAt_iff fU (fU.contMDiff w)).mpr ⟨contMDiffAt_id, hν_cd b w⟩
  have hν_md (b : Fin r) (w : U) : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun q : U ↦
      TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) q (νU b q)) w :=
    (hν_pb b w).mdifferentiableAt (by simp)
  let mfSec : Π w : U, ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w :=
    fun w ↦ mfderiv I J fU w (Y w)
  have hconj := pullback_areConjugateConnections_apply
    (G.toNondegenerateMetric.areConjugateConnections_conjugateConnection D) fU
    (mdifferentiableAt_pullback_mfderiv_sec fU hY) (hν_md a y) u
  have h0 : (fun w : U ↦ G.toNondegenerateMetric (fU w) (mfSec w) (νU a w)) =
      fun _ ↦ 0 := funext fun w ↦ by
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, G.symm]
    exact hν_tan w a (Y w)
  rw [h0, mvfderiv_const, zero_apply] at hconj
  let DDual := G.toNondegenerateMetric.conjugateConnection D
  let dY : TangentSpace J (fU y) := D.pullback I fU mfSec y u
  let dν : TangentSpace J (fU y) := DDual.pullback I fU (νU a) y u
  let mfYy : TangentSpace J (fU y) := mfSec y
  let νay : TangentSpace J (fU y) := νU a y
  have hm1 : G.toNondegenerateMetric (fU y) dY νay = G.inner (fU y) dY νay :=
    G.toNondegenerateMetric_apply (fU y) dY νay
  have hm2 : G.toNondegenerateMetric (fU y) mfYy dν = G.inner (fU y) mfYy dν :=
    G.toNondegenerateMetric_apply (fU y) mfYy dν
  have hh_eq : inducedSecondFundamentalForm G D fU ν a y u (Y y) = G.inner (fU y) dν mfYy :=
    inducedSecondFundamentalForm_apply G D fU ν a y u (Y y)
  have hconj' : 0 = G.inner (fU y) dY νay + G.inner (fU y) mfYy dν := by
    rw [← hm1, ← hm2]; exact hconj
  rw [hh_eq, G.symm (fU y) dν mfYy]
  change G.inner (fU y) mfYy dν = -G.inner (fU y) dY νay
  linarith

omit [FiniteDimensional ℝ EM] in
private lemma inducedDualSecondFundamentalForm_eq_neg_inner
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {r : ℕ} {U : Opens M} (fU : C^∞⟮I, U; J, S⟯)
    (ν : Fin r → Π y : U, TangentSpace J (fU (y : U)))
    (hν_cd : ∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
      (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (fU y) (ν a y)))
    (hν_tan : ∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
      G.inner (fU y) (ν a y) (mfderiv I J fU y z) = 0)
    (a : Fin r) (y : U) {Y : Π w : U, TangentSpace I w}
    (hY : MDiffAt (T% Y) y) (u : TangentSpace I y) :
    inducedDualSecondFundamentalForm G D fU ν a y u (Y y) =
      -G.inner (fU y)
        ((G.toNondegenerateMetric.conjugateConnection D).pullback I fU
          (fun w : U ↦ (mfderiv I J fU w (Y w) : TangentSpace J (fU w))) y u)
        (ν a y) := by
  let _ : ContMDiffVectorBundle ∞ EN ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : S → Type _) I fU
  let νU : Fin r → Π w : U, ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w :=
    fun b w ↦ ν b w
  have hν_pb (b : Fin r) : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun w : U ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w
        (νU b w)) := fun w ↦
    (Bundle.Pullback.contMDiffAt_iff fU (fU.contMDiff w)).mpr ⟨contMDiffAt_id, hν_cd b w⟩
  have hν_md (b : Fin r) (w : U) : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun q : U ↦
      TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) q (νU b q)) w :=
    (hν_pb b w).mdifferentiableAt (by simp)
  let mfSec : Π w : U, ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w :=
    fun w ↦ mfderiv I J fU w (Y w)
  have hconj := pullback_areConjugateConnections_apply
    ((G.toNondegenerateMetric.areConjugateConnections_comm D _).mp
      (G.toNondegenerateMetric.areConjugateConnections_conjugateConnection D))
    fU (mdifferentiableAt_pullback_mfderiv_sec fU hY) (hν_md a y) u
  have h0 : (fun w : U ↦ G.toNondegenerateMetric (fU w) (mfSec w) (νU a w)) =
      fun _ ↦ 0 := funext fun w ↦ by
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, G.symm]
    exact hν_tan w a (Y w)
  rw [h0, mvfderiv_const, zero_apply] at hconj
  let DDual := G.toNondegenerateMetric.conjugateConnection D
  let dY : TangentSpace J (fU y) := DDual.pullback I fU mfSec y u
  let dν : TangentSpace J (fU y) := D.pullback I fU (νU a) y u
  let mfYy : TangentSpace J (fU y) := mfSec y
  let νay : TangentSpace J (fU y) := νU a y
  have hm1 : G.toNondegenerateMetric (fU y) dY νay = G.inner (fU y) dY νay :=
    G.toNondegenerateMetric_apply (fU y) dY νay
  have hm2 : G.toNondegenerateMetric (fU y) mfYy dν = G.inner (fU y) mfYy dν :=
    G.toNondegenerateMetric_apply (fU y) mfYy dν
  have hh_eq : inducedDualSecondFundamentalForm G D fU ν a y u (Y y) = G.inner (fU y) dν mfYy :=
    inducedDualSecondFundamentalForm_apply G D fU ν a y u (Y y)
  have hconj' : 0 = G.inner (fU y) dY νay + G.inner (fU y) mfYy dν := by
    rw [← hm1, ← hm2]; exact hconj
  rw [hh_eq, G.symm (fU y) dν mfYy]
  change G.inner (fU y) mfYy dν = -G.inner (fU y) dY νay
  linarith

private lemma inducedSecondFundamentalForm_symm [T2Space M]
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    (hD_tor : D.IsTorsionFree)
    {r : ℕ} {U : Opens M} (fU : C^∞⟮I, U; J, S⟯)
    (ν : Fin r → Π y : U, TangentSpace J (fU (y : U)))
    (hν_cd : ∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
      (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (fU y) (ν a y)))
    (hν_tan : ∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
      G.inner (fU y) (ν a y) (mfderiv I J fU y z) = 0)
    (a : Fin r) (y : U) (u v : TangentSpace I y) :
    inducedSecondFundamentalForm G D fU ν a y u v =
      inducedSecondFundamentalForm G D fU ν a y v u := by
  obtain ⟨U_sec, hU_sec, hu⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨V_sec, hV_sec, hv⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ v
  have hUd : MDiffAt (T% U_sec) y := (hU_sec y).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V_sec) y := (hV_sec y).mdifferentiableAt (by simp)
  rw [← hu, ← hv,
    inducedSecondFundamentalForm_eq_neg_inner fU ν hν_cd hν_tan a y hVd (U_sec y),
    inducedSecondFundamentalForm_eq_neg_inner fU ν hν_cd hν_tan a y hUd (V_sec y)]
  let dV : TangentSpace J (fU y) := D.pullback I fU (fun w ↦ mfderiv I J fU w (V_sec w)) y (U_sec y)
  let dU : TangentSpace J (fU y) := D.pullback I fU (fun w ↦ mfderiv I J fU w (U_sec w)) y (V_sec y)
  let νay : TangentSpace J (fU y) := ν a y
  have htor : dV - dU = mfderiv I J fU y (mlieBracket I U_sec V_sec y) :=
    pullback_mfderiv_torsion_eq_zero hD_tor fU hUd hVd
  have htor_g : G.inner (fU y) dV νay - G.inner (fU y) dU νay = 0 := by
    have hsub : G.inner (fU y) (dV - dU) νay =
        G.inner (fU y) dV νay - G.inner (fU y) dU νay := by
      rw [map_sub, sub_apply]
    rw [← hsub, htor, G.symm (fU y) (mfderiv I J fU y _) νay]
    exact hν_tan y a (mlieBracket I U_sec V_sec y)
  change -G.inner (fU y) dV νay = -G.inner (fU y) dU νay
  linarith

private lemma inducedDualSecondFundamentalForm_symm [T2Space M]
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    (hDDual_tor : (G.toNondegenerateMetric.conjugateConnection D).IsTorsionFree)
    {r : ℕ} {U : Opens M} (fU : C^∞⟮I, U; J, S⟯)
    (ν : Fin r → Π y : U, TangentSpace J (fU (y : U)))
    (hν_cd : ∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
      (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (fU y) (ν a y)))
    (hν_tan : ∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
      G.inner (fU y) (ν a y) (mfderiv I J fU y z) = 0)
    (a : Fin r) (y : U) (u v : TangentSpace I y) :
    inducedDualSecondFundamentalForm G D fU ν a y u v =
      inducedDualSecondFundamentalForm G D fU ν a y v u := by
  obtain ⟨U_sec, hU_sec, hu⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨V_sec, hV_sec, hv⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ v
  have hUd : MDiffAt (T% U_sec) y := (hU_sec y).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V_sec) y := (hV_sec y).mdifferentiableAt (by simp)
  rw [← hu, ← hv,
    inducedDualSecondFundamentalForm_eq_neg_inner fU ν hν_cd hν_tan a y hVd (U_sec y),
    inducedDualSecondFundamentalForm_eq_neg_inner fU ν hν_cd hν_tan a y hUd (V_sec y)]
  let DDual := G.toNondegenerateMetric.conjugateConnection D
  let dV : TangentSpace J (fU y) :=
    DDual.pullback I fU (fun w ↦ mfderiv I J fU w (V_sec w)) y (U_sec y)
  let dU : TangentSpace J (fU y) :=
    DDual.pullback I fU (fun w ↦ mfderiv I J fU w (U_sec w)) y (V_sec y)
  let νay : TangentSpace J (fU y) := ν a y
  have htor : dV - dU = mfderiv I J fU y (mlieBracket I U_sec V_sec y) :=
    pullback_mfderiv_torsion_eq_zero hDDual_tor fU hUd hVd
  have htor_g : G.inner (fU y) dV νay - G.inner (fU y) dU νay = 0 := by
    have hsub : G.inner (fU y) (dV - dU) νay =
        G.inner (fU y) dV νay - G.inner (fU y) dU νay := by
      rw [map_sub, sub_apply]
    rw [← hsub, htor, G.symm (fU y) (mfderiv I J fU y _) νay]
    exact hν_tan y a (mlieBracket I U_sec V_sec y)
  change -G.inner (fU y) dV νay = -G.inner (fU y) dU νay
  linarith

private def directSumFrameMap
    {r : ℕ} {U : Opens M} (fU : C^∞⟮I, U; J, S⟯)
    (ν : Fin r → Π y : U, TangentSpace J (fU y)) (y : U) :
    DirectSumBundle I U r y →L[ℝ] ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) y :=
  let mfU : TangentSpace I y →L[ℝ]
      ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) y := mfderiv I J fU y
  let νU : Fin r → ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) y := fun a ↦ ν a y
  (mfU.comp (ContinuousLinearMap.fst ℝ (TangentSpace I y) (EuclideanSpace ℝ (Fin r)))) +
    ∑ a : Fin r, ((EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ (TangentSpace I y)
      (EuclideanSpace ℝ (Fin r)))).smulRight (νU a)

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN]
  [IsManifold J ∞ S] in
private lemma directSumFrameMap_apply
    {r : ℕ} {U : Opens M} (fU : C^∞⟮I, U; J, S⟯)
    (ν : Fin r → Π y : U, TangentSpace J (fU y)) (y : U) (s₀ : DirectSumBundle I U r y) :
    (directSumFrameMap fU ν y s₀ : TangentSpace J (fU y)) =
      mfderiv I J fU y s₀.1 + ∑ a : Fin r, s₀.2 a • ν a y := by
  simp only [directSumFrameMap, add_apply, FunLike.coe_sum, Finset.sum_apply]
  rfl

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
private lemma directSumFrameMap_inj
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {r : ℕ} {U : Opens M} (fU : C^∞⟮I, U; J, S⟯)
    (hinjU : ∀ y : U, Function.Injective (mfderiv I J fU y))
    (ν : Fin r → Π y : U, TangentSpace J (fU y))
    (hν_orth : ∀ y : U, ∀ a b : Fin r, G.inner (fU y) (ν a y) (ν b y) = if a = b then 1 else 0)
    (hν_tan : ∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
      G.inner (fU y) (ν a y) (mfderiv I J fU y z) = 0)
    (y : U) :
    Function.Injective (directSumFrameMap fU ν y) := by
  rw [injective_iff_map_eq_zero]
  intro s₀ hs₀
  have h2 (b : Fin r) : s₀.2 b = 0 := by
    let ξ : TangentSpace J (fU y) := directSumFrameMap fU ν y s₀
    have hξ0 : ξ = 0 := hs₀
    have hp : G.inner (fU y) ξ (ν b y) = 0 := by rw [hξ0]; simp
    have hξ_eq : ξ = mfderiv I J fU y s₀.1 + ∑ a : Fin r, s₀.2 a • ν a y :=
      directSumFrameMap_apply fU ν y s₀
    rw [hξ_eq, map_add, add_apply,
      G.symm (fU y) (mfderiv I J fU y s₀.1) (ν b y), hν_tan y b, zero_add,
      map_sum, FunLike.coe_sum, Finset.sum_apply,
      Finset.sum_eq_single b (fun a _ hab ↦ by
        rw [map_smul, smul_apply, smul_eq_mul, hν_orth y a b]
        simp [hab])
        (fun hm ↦ absurd (Finset.mem_univ b) hm),
      map_smul, smul_apply, smul_eq_mul, hν_orth y b b] at hp
    simpa using hp
  have h1 : s₀.1 = 0 := by
    have hp : mfderiv I J fU y s₀.1 = 0 := by
      have h0 : (directSumFrameMap fU ν y s₀ : TangentSpace J (fU y)) = 0 := hs₀
      rw [directSumFrameMap_apply] at h0
      simp only [h2, zero_smul, Finset.sum_const_zero, add_zero] at h0
      exact h0
    exact hinjU y (hp.trans (map_zero _).symm)
  ext i
  · simp [h1]
  · exact h2 i

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
private lemma directSumFrameMap_contMDiff
    {r : ℕ} {U : Opens M} (fU : C^∞⟮I, U; J, S⟯)
    (ν : Fin r → Π y : U, TangentSpace J (fU y))
    (hν_cd : ∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
      (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (fU y) (ν a y)))
    {s : Π y : U, DirectSumBundle I U r y}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, s y⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I U r)))) :
    let _ : ContMDiffVectorBundle ∞ EN ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) I :=
      ContMDiffVectorBundle.pullback EN (TangentSpace J : S → Type _) I fU
    ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) y
        (directSumFrameMap fU ν y (s y))) := by
  let _ : ContMDiffVectorBundle ∞ EN ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : S → Type _) I fU
  let νU : Fin r → Π w : U, ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w := fun a w ↦ ν a w
  have hν_pb (a : Fin r) : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y : U ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) y
        (νU a y)) := fun y ↦
    (Bundle.Pullback.contMDiffAt_iff fU (fU.contMDiff y)).mpr ⟨contMDiffAt_id, hν_cd a y⟩
  have hs1 : CMDiff ∞ (T% (fun y ↦ (s y).1)) := fun y ↦
    (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).1
  have hs2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
      (fun y ↦ ((s y).2 : EuclideanSpace ℝ (Fin r))) := fun y ↦ by
    have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp
      (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).2).2
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using h2
  have hterm1 : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) y
        (mfderiv I J fU y (s y).1)) := fun y ↦
    (Bundle.Pullback.contMDiffAt_iff fU (fU.contMDiff y)).mpr ⟨contMDiffAt_id,
      ((fU.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hs1) y⟩
  have hterm2 : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun y ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) y
        (∑ a : Fin r, (s y).2 a • νU a y)) := by
    refine ContMDiff.sum_section (s := Finset.univ)
      (t := fun a y ↦ (s y).2 a • νU a y) fun a _ ↦ ?_
    have hcoef : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (s y).2 a) :=
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contMDiff.comp hs2
    exact hcoef.smul_section (hν_pb a)
  exact (hterm1.add_section hterm2).congr fun y ↦
    congrArg (TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) y)
      (directSumFrameMap_apply fU ν y (s y))

private lemma pullback_directSumFrameMap_eq
    {r : ℕ} {U : Opens M}
    {gU : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : U ↦ TangentSpace I x)}
    {covU : CovariantDerivative I EM (TangentSpace I : U → Type _)}
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    (fU : C^∞⟮I, U; J, S⟯)
    (hfU_g : ∀ (x : U) (u v : TangentSpace I x),
      gU.inner x u v = G.inner (fU x) (mfderiv I J fU x u) (mfderiv I J fU x v))
    (hfU_cov : ∀ (Y : Π x : U, TangentSpace I x) (x : U), MDiffAt (T% Y) x →
      ∀ v z : TangentSpace I x, gU.inner x (covU Y x v) z =
        G.inner (fU x) (D.pullback I fU (fun y ↦ mfderiv I J fU y (Y y)) x v)
          (mfderiv I J fU x z))
    (hinjU : ∀ y : U, Function.Injective (mfderiv I J fU y))
    (ν : Fin r → Π y : U, TangentSpace J (fU y))
    (hν_cd : ∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
      (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (fU y) (ν a y)))
    (hν_orth : ∀ y : U, ∀ a b : Fin r, G.inner (fU y) (ν a y) (ν b y) = if a = b then 1 else 0)
    (hν_tan : ∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
      G.inner (fU y) (ν a y) (mfderiv I J fU y z) = 0)
    (hν_span : ∀ y : U,
      LinearMap.range (mfderiv I J fU y).toLinearMap ⊔
        Submodule.span ℝ (Set.range (fun a : Fin r ↦ ν a y)) = ⊤)
    (hh_sym : ∀ a y u v,
      inducedSecondFundamentalForm G D fU ν a y u v =
        inducedSecondFundamentalForm G D fU ν a y v u)
    {s : Π y : U, DirectSumBundle I U r y}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, s y⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I U r))))
    (y : U) (v : TangentSpace I y) :
    D.pullback I fU (fun w ↦ directSumFrameMap fU ν w (s w)) y v =
      directSumFrameMap fU ν y
        (directSumConnection gU covU (inducedSecondFundamentalForm G D fU ν)
          (inducedDualSecondFundamentalForm G D fU ν)
          (inducedNormalConnectionForm G D fU ν) s y v) := by
  let h := inducedSecondFundamentalForm G D fU ν
  let hDual := inducedDualSecondFundamentalForm G D fU ν
  let τ := inducedNormalConnectionForm G D fU ν
  let _ : ContMDiffVectorBundle ∞ EN ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : S → Type _) I fU
  let νU : Fin r → Π w : U, ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w := fun a w ↦ ν a w
  have hν_pb (a : Fin r) : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun w : U ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w
        (νU a w)) := fun w ↦
    (Bundle.Pullback.contMDiffAt_iff fU (fU.contMDiff w)).mpr ⟨contMDiffAt_id, hν_cd a w⟩
  have hν_md (a : Fin r) (w : U) : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun q : U ↦
      TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) q (νU a q)) w :=
    (hν_pb a w).mdifferentiableAt (by simp)
  let mfU (w : U) : TangentSpace I w →L[ℝ]
      ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w := mfderiv I J fU w
  have hs1 : CMDiff ∞ (T% (fun w ↦ (s w).1)) := fun w ↦
    (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs w)).1
  have hs1_d : MDiffAt (T% (fun w ↦ (s w).1)) y := (hs1 y).mdifferentiableAt (by simp)
  have hs2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
      (fun w ↦ ((s w).2 : EuclideanSpace ℝ (Fin r))) := fun w ↦ by
    have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp
      (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs w)).2).2
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using h2
  have hcoeff_d (a : Fin r) : MDiffAt (fun w : U ↦ (s w).2 a) y :=
    ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contMDiff.comp hs2 y
      |>.mdifferentiableAt (by simp))
  have htan_d : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun w : U ↦ TotalSpace.mk' EN
      (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w (mfU w (s w).1)) y :=
    mdifferentiableAt_pullback_mfderiv_sec fU hs1_d
  have hsum_cd : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun w ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w
        (∑ a : Fin r, (s w).2 a • νU a w)) := by
    refine ContMDiff.sum_section (s := Finset.univ)
      (t := fun a w ↦ (s w).2 a • νU a w) fun a _ ↦ ?_
    have hcoef : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun w ↦ (s w).2 a) :=
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contMDiff.comp hs2
    exact hcoef.smul_section (hν_pb a)
  have hsum_d : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun w : U ↦ TotalSpace.mk' EN
      (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w
      (∑ a : Fin r, (s w).2 a • νU a w)) y :=
    (hsum_cd y).mdifferentiableAt (by simp)
  have hΦ_eq : (fun w : U ↦ directSumFrameMap fU ν w (s w)) =
      (fun w : U ↦ mfU w (s w).1) + fun w : U ↦ ∑ a : Fin r, (s w).2 a • νU a w :=
    funext fun w ↦ directSumFrameMap_apply fU ν w (s w)
  let dΦ : TangentSpace J (fU y) :=
    D.pullback I fU (fun w ↦ directSumFrameMap fU ν w (s w)) y v
  let dTan : TangentSpace J (fU y) := D.pullback I fU (fun w ↦ mfU w (s w).1) y v
  let dNorm : TangentSpace J (fU y) :=
    D.pullback I fU (fun w ↦ ∑ a : Fin r, (s w).2 a • νU a w) y v
  let dν (a : Fin r) : TangentSpace J (fU y) := D.pullback I fU (νU a) y v
  have hD_add : dΦ = dTan + dNorm := by
    dsimp only [dΦ, dTan, dNorm]
    rw [hΦ_eq, (D.pullback I fU).isCovariantDerivativeOnUniv.add htan_d hsum_d]
    rfl
  have hD_sum : dNorm = ∑ a : Fin r,
      ((s y).2 a • dν a + mvfderiv I (fun w ↦ (s w).2 a) y v • ν a y) := by
    dsimp only [dNorm, dν]
    have hsec_eq : (fun w : U ↦ ∑ a : Fin r, (s w).2 a • νU a w) =
        ∑ a : Fin r, (fun w : U ↦ (s w).2 a) • νU a := by
      funext w; simp only [Finset.sum_apply]; rfl
    rw [hsec_eq, TauCeti.Manifold.covariantDerivative_sum
      (D.pullback I fU).isCovariantDerivativeOnUniv (Set.mem_univ y)
      fun a _ ↦ (hcoeff_d a).smul_section (hν_md a y)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [(D.pullback I fU).isCovariantDerivativeOnUniv.leibniz (hν_md a y) (hcoeff_d a)]
    rfl
  have hdecomp : dΦ = mfderiv I J fU y (orthogonalTangentProj G fU hinjU y dΦ) +
      ∑ a : Fin r, G.inner (fU y) dΦ (ν a y) • ν a y :=
    eq_mfderiv_orthogonalTangentProj_add_sum_normal G fU hinjU ν hν_orth hν_tan hν_span y dΦ
  change dΦ = (directSumFrameMap fU ν y (directSumConnection gU covU h hDual τ s y v) :
    TangentSpace J (fU y))
  rw [hdecomp, directSumFrameMap_apply]
  congr 1
  · congr 1
    apply sub_eq_zero.mp
    apply (gU.toNondegenerateMetric.nondegenerate y).1
    intro z
    rw [ContinuousLinearMap.toBilinForm_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub, sub_apply,
      sub_eq_zero]
    have hinner_pb : gU.inner y (orthogonalTangentProj G fU hinjU y dΦ) z =
        G.inner (fU y) dΦ (mfderiv I J fU y z) := by
      have hp := orthogonalTangentProj_inner G fU hinjU y dΦ z
      rw [Bundle.ContMDiffRiemannianMetric.pullback_inner G fU fU.contMDiff hinjU y] at hp
      exact (hfU_g y _ z).trans hp
    rw [hinner_pb, hD_add, hD_sum, map_add, add_apply, map_sum, FunLike.coe_sum,
      Finset.sum_apply, directSumConnection_apply_fst, map_add, add_apply, map_sum,
      FunLike.coe_sum, Finset.sum_apply]
    congr 1
    · exact (hfU_cov (fun w ↦ (s w).1) y hs1_d v z).symm
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_add, add_apply, map_smul, smul_apply, map_smul, smul_apply, smul_eq_mul,
        hν_tan y b z, smul_zero, add_zero, map_smul, smul_apply, smul_eq_mul,
        inner_shapeOperator]
      exact congrArg ((s y).2 b * ·)
        (inducedDualSecondFundamentalForm_apply G D fU ν b y v z).symm
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [hD_add, hD_sum, map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
      directSumConnection_apply_snd]
    have h1 : G.inner (fU y) dTan (ν a y) = -h a y v (s y).1 := by
      have hp := inducedSecondFundamentalForm_eq_neg_inner (G := G) (D := D) fU ν hν_cd hν_tan a y
        hs1_d v
      change h a y v (s y).1 = -G.inner (fU y) dTan (ν a y) at hp
      linarith
    have h2 : ∑ b : Fin r, G.inner (fU y)
          ((s y).2 b • dν b + mvfderiv I (fun w ↦ (s w).2 b) y v • ν b y) (ν a y) =
        mvfderiv I (fun w ↦ (s w).2) y v a + ∑ b : Fin r, τ a b y v * (s y).2 b := by
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      have hm_a : mvfderiv I (fun w ↦ (s w).2 a) y v = mvfderiv I (fun w ↦ (s w).2) y v a := by
        rw [show (fun w : U ↦ (s w).2 a) =
            (EuclideanSpace.proj a (𝕜 := ℝ) (ι := Fin r)) ∘ (fun w ↦ (s w).2) from rfl,
          (EuclideanSpace.proj a (𝕜 := ℝ) (ι := Fin r)).mvfderiv_comp_apply
            ((hs2 y).mdifferentiableAt (by simp)) v]
        rfl
      have hδ : ∑ b : Fin r, mvfderiv I (fun w ↦ (s w).2 b) y v * G.inner (fU y) (ν b y)
          (ν a y) = mvfderiv I (fun w ↦ (s w).2) y v a := by
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by
              rw [hν_orth y b a, ite_eq_right_iff.mpr fun h ↦ absurd h hba, mul_zero])
          (fun hm ↦ absurd (Finset.mem_univ a) hm), hν_orth y a a]
        simp [hm_a]
      rw [hδ, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hτ_eq : τ a b y v = G.inner (fU y) (dν b) (ν a y) :=
        inducedNormalConnectionForm_apply G D fU ν a b y v
      rw [hτ_eq]
      ring
    rw [h1, h2, hh_sym a y v (s y).1]
    ring

/-- **Gauss–Codazzi–Ricci necessity** (§3.1): for any statistical embedding `f : M → S` into an
`N`-dimensional flat statistical manifold `(S, G, D)` of codimension `r = N - n`, every point
`x₀ : M` has an open neighborhood `U : Opens M` carrying a smooth `G`-orthonormal normal frame
`(ν_a)` whose induced tensors `(h, hDual, τ)` satisfy the Gauss–Codazzi–Ricci equations
`IsGaussCodazziRicci` (`(3.3)`). -/
theorem isGaussCodazziRicci_of_isStatisticalEmbedding [T2Space M] [T2Space S]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov)
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    [ContMDiffCovariantDerivative D ∞]
    (hDflat : IsFlatStatisticalStructure G D)
    {f : M → S} (hf : IsStatisticalEmbedding g cov G D f)
    {r : ℕ} (hdim : Module.finrank ℝ EN = Module.finrank ℝ EM + r) (x₀ : M) :
    ∃ (U : Opens M), x₀ ∈ U ∧
      ∃ ν : Fin r → Π y : U, TangentSpace J (f (y : M)),
        (∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
          (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (f (y : M)) (ν a y))) ∧
        (∀ y : U, ∀ a b : Fin r, G.inner (f (y : M)) (ν a y) (ν b y) = if a = b then 1 else 0) ∧
        (∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
          G.inner (f (y : M)) (ν a y) (mfderiv I J (f ∘ (Subtype.val : U → M)) y z) = 0) ∧
        let fU : C^∞⟮I, U; J, S⟯ :=
          ⟨f ∘ Subtype.val, (hf.coe_contMDiffMap ▸ hf.contMDiffMap.contMDiff).comp
            contMDiff_subtype_val⟩
        let gU := g.restrictOpenTangentSpace U
        let covU := restrictOpenCovariantDerivative cov U
        let h := inducedSecondFundamentalForm G D fU ν
        let hDual := inducedDualSecondFundamentalForm G D fU ν
        let τ := inducedNormalConnectionForm G D fU ν
        (∀ a y u v, h a y u v = h a y v u) ∧
        (∀ a y u v, hDual a y u v = hDual a y v u) ∧
        IsGaussCodazziRicci gU covU h hDual τ := by
  obtain ⟨U, hx₀_U, ν, hν_cd, hν_orth, hν_tan, hν_span⟩ :=
    exists_localOrthonormalNormalFrame hf hdim x₀
  refine ⟨U, hx₀_U, ν, hν_cd, hν_orth, hν_tan, ?_⟩
  let fU : C^∞⟮I, U; J, S⟯ :=
    ⟨f ∘ Subtype.val, (hf.coe_contMDiffMap ▸ hf.contMDiffMap.contMDiff).comp contMDiff_subtype_val⟩
  let gU := g.restrictOpenTangentSpace U
  let covU := restrictOpenCovariantDerivative cov U
  let h := inducedSecondFundamentalForm G D fU ν
  let hDual := inducedDualSecondFundamentalForm G D fU ν
  let τ := inducedNormalConnectionForm G D fU ν
  let DDual := G.toNondegenerateMetric.conjugateConnection D
  have hDDual_cd : ContMDiffCovariantDerivative DDual ∞ := inferInstance
  have hfU_stat : IsStatisticalEmbedding gU covU G D (fU : U → S) :=
    isStatisticalEmbedding_restrictOpen hf U
  obtain ⟨_, hfU_g, hfU_cov⟩ := (isStatisticalEmbedding_def gU covU G D (fU : U → S)).mp hfU_stat
  have hinjU : ∀ y : U, Function.Injective (mfderiv I J fU y) :=
    hfU_stat.injective_mfderiv
  have hν_cd' (a : Fin r) : ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
      (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (fU y) (ν a y)) := hν_cd a
  have hν_orth' (y : U) (a b : Fin r) :
      G.inner (fU y) (ν a y) (ν b y) = if a = b then 1 else 0 := hν_orth y a b
  have hν_tan' (y : U) (a : Fin r) (z : TangentSpace I y) :
      G.inner (fU y) (ν a y) (mfderiv I J fU y z) = 0 := hν_tan y a z
  have hν_span' (y : U) : LinearMap.range (mfderiv I J fU y).toLinearMap ⊔
      Submodule.span ℝ (Set.range (fun a : Fin r ↦ ν a y)) = ⊤ := hν_span y
  have hD_tor : D.IsTorsionFree := hDflat.isStatisticalConnection.isTorsionFree
  have hDDual_tor : DDual.IsTorsionFree :=
    ((G.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff D).mpr
      hDflat.isStatisticalConnection).isTorsionFree
  have hh_sym : ∀ a y u v, h a y u v = h a y v u :=
    inducedSecondFundamentalForm_symm hD_tor fU ν hν_cd' hν_tan'
  have hhDual_sym : ∀ a y u v, hDual a y u v = hDual a y v u :=
    inducedDualSecondFundamentalForm_symm hDDual_tor fU ν hν_cd' hν_tan'
  refine ⟨hh_sym, hhDual_sym, ?_⟩
  obtain ⟨hhDual_cd, hτ_cd⟩ := contMDiff_pullback_clm_comp G D fU hν_cd
  have hh_cd : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : U ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)) := by
    have hconj_eq : ∀ a y, inducedSecondFundamentalForm G D fU ν a y =
        inducedDualSecondFundamentalForm G DDual fU ν a y := by
      intro a y; ext u v; rfl
    simpa only [h, hconj_eq] using (contMDiff_pullback_clm_comp G DDual fU hν_cd).1
  have hcovU_cd : ContMDiffCovariantDerivative covU ∞ := inferInstance
  have hstatU : gU.toNondegenerateMetric.IsStatisticalConnection covU := by
    have hgU : gU.toNondegenerateMetric = g.toNondegenerateMetric.restrictOpenTangentSpace U := by
      ext y u v
      rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        g.restrictOpenTangentSpace_inner,
        g.toNondegenerateMetric.restrictOpenTangentSpace_apply,
        Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    rw [hgU]
    exact isStatisticalConnection_restrictOpen hstat U
  change IsGaussCodazziRicci gU covU h hDual τ
  refine (curvatureTensor_directSumConnection_eq_zero_iff gU covU hstatU hh_cd hhDual_cd
    hτ_cd).mp ?_
  intro y
  let _ := contMDiffCovariantDerivative_directSumConnection gU covU hh_cd hhDual_cd hτ_cd
  let covE := directSumConnection gU covU h hDual τ
  let _ : ContMDiffVectorBundle ∞ EN ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : S → Type _) I fU
  let Φ := directSumFrameMap fU ν
  have hΦ_conn {s : Π w : U, DirectSumBundle I U r w}
      (hs : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
        (fun w ↦ (⟨w, s w⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I U r))))
      (w : U) (v : TangentSpace I w) :
      D.pullback I fU (fun q ↦ Φ q (s q)) w v = Φ w (covE s w v) :=
    pullback_directSumFrameMap_eq fU hfU_g (hfU_cov fU rfl) hinjU ν hν_cd' hν_orth' hν_tan'
      hν_span' hh_sym hs w v
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w₀ ↦ ?_
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨S₀, hS₀, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    I (EM × EuclideanSpace ℝ (Fin r)) ∞ w₀
  let ΦS : Π w : U, ((fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w := fun w ↦ Φ w (S₀ w)
  have hΦS : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun w ↦ TotalSpace.mk' EN (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w (ΦS w)) :=
    directSumFrameMap_contMDiff fU ν hν_cd' hS₀
  have hY_Φ : (fun w : U ↦ D.pullback I fU ΦS w (Y w)) =
      fun w : U ↦ Φ w (covE S₀ w (Y w)) :=
    funext fun w ↦ hΦ_conn hS₀ w (Y w)
  have hX_Φ : (fun w : U ↦ D.pullback I fU ΦS w (X w)) =
      fun w : U ↦ Φ w (covE S₀ w (X w)) :=
    funext fun w ↦ hΦ_conn hS₀ w (X w)
  have hcurv_eq : (D.pullback I fU).curvatureOperator X Y ΦS y =
      Φ y (covE.curvatureOperator X Y S₀ y) := by
    rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
      map_sub, map_sub]
    have h1 : D.pullback I fU (fun w ↦ D.pullback I fU ΦS w (Y w)) y (X y) =
        Φ y (covE (fun w ↦ covE S₀ w (Y w)) y (X y)) := by
      rw [hY_Φ]
      exact hΦ_conn (covE.contMDiff_apply hY hS₀) y (X y)
    have h2 : D.pullback I fU (fun w ↦ D.pullback I fU ΦS w (X w)) y (Y y) =
        Φ y (covE (fun w ↦ covE S₀ w (X w)) y (Y y)) := by
      rw [hX_Φ]
      exact hΦ_conn (covE.contMDiff_apply hX hS₀) y (Y y)
    have h3 : D.pullback I fU ΦS y (mlieBracket I X Y y) =
        Φ y (covE S₀ y (mlieBracket I X Y y)) :=
      hΦ_conn hS₀ y (mlieBracket I X Y y)
    rw [h1, h2, h3]
  have hpull_zero : (D.pullback I fU).curvatureTensor y = 0 :=
    curvatureTensor_pullback_eq_zero hDflat.curvatureTensor_eq_zero fU y
  have hcurv_D : (D.pullback I fU).curvatureOperator X Y ΦS y = 0 := by
    rw [← (D.pullback I fU).curvatureTensor_apply y hX hY hΦS, hpull_zero]
    rfl
  rw [hcurv_D] at hcurv_eq
  rw [covE.curvatureTensor_apply y hX hY hS₀]
  simp only [LinearMap.zero_apply]
  exact directSumFrameMap_inj fU hinjU ν hν_orth' hν_tan' y
    (hcurv_eq.symm.trans (map_zero (Φ y)).symm)

/-- Codimension-auto version of `isGaussCodazziRicci_of_isStatisticalEmbedding` with
`r = finrank EN - finrank EM` (§3.1). -/
theorem isGaussCodazziRicci_of_isStatisticalEmbedding_sub [T2Space M] [T2Space S]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov)
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    [ContMDiffCovariantDerivative D ∞]
    (hDflat : IsFlatStatisticalStructure G D)
    {f : M → S} (hf : IsStatisticalEmbedding g cov G D f) (x₀ : M) :
    let r : ℕ := Module.finrank ℝ EN - Module.finrank ℝ EM
    ∃ (U : Opens M), x₀ ∈ U ∧
      ∃ ν : Fin r → Π y : U, TangentSpace J (f (y : M)),
        (∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
          (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (f (y : M)) (ν a y))) ∧
        (∀ y : U, ∀ a b : Fin r, G.inner (f (y : M)) (ν a y) (ν b y) = if a = b then 1 else 0) ∧
        (∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
          G.inner (f (y : M)) (ν a y) (mfderiv I J (f ∘ (Subtype.val : U → M)) y z) = 0) ∧
        let fU : C^∞⟮I, U; J, S⟯ :=
          ⟨f ∘ Subtype.val, (hf.coe_contMDiffMap ▸ hf.contMDiffMap.contMDiff).comp
            contMDiff_subtype_val⟩
        let gU := g.restrictOpenTangentSpace U
        let covU := restrictOpenCovariantDerivative cov U
        let h := inducedSecondFundamentalForm G D fU ν
        let hDual := inducedDualSecondFundamentalForm G D fU ν
        let τ := inducedNormalConnectionForm G D fU ν
        (∀ a y u v, h a y u v = h a y v u) ∧
        (∀ a y u v, hDual a y u v = hDual a y v u) ∧
        IsGaussCodazziRicci gU covU h hDual τ := by
  have hle : Module.finrank ℝ EM ≤ Module.finrank ℝ EN := by
    have hinj := hf.injective_mfderiv x₀
    have hM : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ EM := rfl
    have hS : Module.finrank ℝ (TangentSpace J (f x₀)) = Module.finrank ℝ EN := rfl
    rw [← hM, ← hS]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  exact isGaussCodazziRicci_of_isStatisticalEmbedding hstat hDflat hf
    (Nat.add_sub_cancel' hle).symm x₀

end NecessityGCR

end Papers.arxiv_2103_10102
