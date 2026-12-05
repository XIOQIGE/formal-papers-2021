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

public import PaperLib.Geometry.AffineDifferentialGeometry.StatisticalConnection
public import PaperLib.Geometry.Riemannian.PullbackConnection
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Prod

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Pullback, Induced Submanifold, and Direct-Sum Bundle Connections

Infrastructure for covariant derivatives in `arXiv:2103.10102v1`.

## Source correspondence

- `curvatureTensor_pullback_eq_zero`, `pullback_areConjugateConnections_apply`: flatness transfer
  and metric-duality pairing for pullback connections along smooth maps.
- `orthogonalTangentProj`, `inducedSubmanifoldConnection`: orthogonal-projection induced
  connection on a smooth immersed submanifold (§2.3), with smoothness, torsion-freeness,
  conjugacy, and statisticality.
- `bundleProdCovariantDerivative`: direct-sum connection `cov₁ ⊕ cov₂` on `V₁ ×ᵇ V₂` (§3.1),
  with smoothness and componentwise curvature.

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold TauCeti TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

section PullbackHelpers

variable {EM HM M EN HN S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]

/-- Pulling back a `C^∞` flat connection on any smooth bundle `V → S` along a smooth map `f`
yields a flat connection on `f *ᵖ V`. -/
theorem curvatureTensor_pullback_eq_zero [T2Space M] [T2Space S]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : S → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
    [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
    [∀ y, ContinuousSMul ℝ (V y)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V J]
    {cov : CovariantDerivative J F V} [ContMDiffCovariantDerivative cov ∞]
    (hflat : ∀ y, cov.curvatureTensor y = 0) (f : C^∞⟮I, M; J, S⟯)
    (x : M) : (cov.pullback I f).curvatureTensor x = 0 := by
  ext u₁ u₂ v
  rw [CovariantDerivative.curvatureTensor_pullback_apply, hflat (f x)]
  rfl

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] [IsManifold I ∞ M] in
private lemma mdifferentiableAt_pullback_clmAt (f : C^∞⟮I, M; J, S⟯)
    {σ : Π x : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) x} {x : M}
    (hσ : MDiffAt (fun y ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y (σ y)) x) :
    MDifferentiableAt I 𝓘(ℝ, EN)
      (fun y ↦ (trivializationAt EN (TangentSpace J : S → Type _)
        (f x)).continuousLinearMapAt ℝ (f y) (σ y)) x := by
  let e := trivializationAt EN (TangentSpace J : S → Type _) (f x)
  have hxS : f x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (f x)
  have h0 := (mdifferentiableAt_section (IB := I) (F := EN)
    (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) (s := σ)).mp hσ
  exact h0.congr_of_eventuallyEq <|
    Filter.eventually_of_mem (f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hxS)) fun y hy ↦ by
        change e.continuousLinearMapAt ℝ (f y) (σ y) = (e ⟨f y, σ y⟩).2
        exact e.continuousLinearMapAt_apply_of_mem ℝ hy (σ y : TangentSpace J (f y))

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
private lemma pullback_eventually_eq_sum_localFrame (f : C^∞⟮I, M; J, S⟯)
    (σ : Π x : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) x) (x : M) :
    let b := Module.finBasis ℝ EN
    let e := trivializationAt EN (TangentSpace J : S → Type _) (f x)
    let cs : Fin (Module.finrank ℝ EN) → M → ℝ :=
      fun i y ↦ b.coord i (e.continuousLinearMapAt ℝ (f y) (σ y))
    let fr_pb (i : Fin (Module.finrank ℝ EN)) :
        Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
      fun y ↦ e.localFrame b i (f y)
    ∀ᶠ y in 𝓝 x, σ y = (∑ i, cs i • fr_pb i) y := by
  intro b e cs fr_pb
  have hxS : f x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (f x)
  filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hxS)] with y hy
  have hrep : (σ y : TangentSpace J (f y)) = ∑ i, cs i y • e.localFrame b i (f y) := by
    dsimp only [cs]
    simp_rw [Module.Basis.coord_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy
      (σ y : TangentSpace J (f y))
  have hsum : (∑ i, cs i • fr_pb i) y = (∑ i, cs i y • e.localFrame b i (f y) :
      TangentSpace J (f y)) := by
    simp only [Finset.sum_apply]
    rfl
  exact hrep.trans hsum.symm

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
private lemma pullback_covariantDerivative_localFrame_sum
    (cov : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯)
    {σ : Π x : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) x} {x : M}
    (hσ : MDiffAt (fun y ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y (σ y)) x)
    (v : TangentSpace I x) :
    let b := Module.finBasis ℝ EN
    let e := trivializationAt EN (TangentSpace J : S → Type _) (f x)
    let cs : Fin (Module.finrank ℝ EN) → M → ℝ :=
      fun i y ↦ b.coord i (e.continuousLinearMapAt ℝ (f y) (σ y))
    let fr : Fin (Module.finrank ℝ EN) → Π z : S, TangentSpace J z := fun i ↦ e.localFrame b i
    (cov.pullback I f σ x v : TangentSpace J (f x)) =
      ∑ i, (cs i x • cov (fr i) (f x) (mfderiv I J f x v) +
        mvfderiv I (cs i) x v • fr i (f x)) := by
  intro b e cs fr
  have hxS : f x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (f x)
  have hf : MDifferentiableAt I J f x := f.contMDiff.mdifferentiable (by simp) x
  have hσ_clm := mdifferentiableAt_pullback_clmAt f hσ
  have hcs (i : Fin (Module.finrank ℝ EN)) : MDifferentiableAt I 𝓘(ℝ, ℝ) (cs i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hσ_clm
  have hfr (i : Fin (Module.finrank ℝ EN)) : MDiffAt (T% (fr i)) (f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hxS)
  let fr_pb (i : Fin (Module.finrank ℝ EN)) :
      Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y := fun y ↦ fr i (f y)
  have hfr_pb (i : Fin (Module.finrank ℝ EN)) :
      MDiffAt (fun y : M ↦ TotalSpace.mk' EN (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _))
        y (fr_pb i y)) x := by
    rw [mdifferentiableAt_section (IB := I) (F := EN)
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) (s := fr_pb i)]
    exact ((mdifferentiableAt_section (IB := J) (F := EN) (s := fr i)).mp (hfr i)).comp x hf
  let σsum : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
    ∑ i, cs i • fr_pb i
  have hσ_ev : ∀ᶠ y in 𝓝 x, σ y = σsum y :=
    pullback_eventually_eq_sum_localFrame f σ x
  have hsum_mdiff : MDiffAt (fun y ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y (σsum y)) x := by
    simpa [σsum, Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ) (t := fun i y ↦ (cs i • fr_pb i) y)
        fun i _ ↦ (hcs i).smul_section (hfr_pb i)
  rw [(cov.pullback I f).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsum_mdiff
      Filter.univ_mem hσ_ev,
    TauCeti.Manifold.covariantDerivative_sum (cov.pullback I f).isCovariantDerivativeOnUniv
      (Set.mem_univ x) fun i _ ↦ (hcs i).smul_section (hfr_pb i)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(cov.pullback I f).isCovariantDerivativeOnUniv.leibniz (hfr_pb i) (hcs i)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [CovariantDerivative.pullback_comp_apply cov f hf (hfr i) v]
  rfl

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
/-- Pullback of conjugate connections `(cov, covDual)` with respect to a nondegenerate metric `G`
on `S` satisfies the pulled-back metric-duality identity on `f *ᵖ TS`. -/
theorem pullback_areConjugateConnections_apply
    {G : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := J) (M := S)}
    {cov covDual : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    (hconj : G.AreConjugateConnections cov covDual) (f : C^∞⟮I, M; J, S⟯)
    {σ τ : Π x : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) x} {x : M}
    (hσ : MDiffAt (fun y ↦ TotalSpace.mk' EN (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _))
      y (σ y)) x)
    (hτ : MDiffAt (fun y ↦ TotalSpace.mk' EN (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _))
      y (τ y)) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ G (f y) (σ y) (τ y)) x v =
      G (f x) (cov.pullback I f σ x v) (τ x) +
        G (f x) (σ x) (covDual.pullback I f τ x v) := by
  let b := Module.finBasis ℝ EN
  let e := trivializationAt EN (TangentSpace J : S → Type _) (f x)
  have hxS : f x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (f x)
  have hf : MDifferentiableAt I J f x := f.contMDiff.mdifferentiable (by simp) x
  let cs : Fin (Module.finrank ℝ EN) → M → ℝ :=
    fun i y ↦ b.coord i (e.continuousLinearMapAt ℝ (f y) (σ y))
  let ct : Fin (Module.finrank ℝ EN) → M → ℝ :=
    fun j y ↦ b.coord j (e.continuousLinearMapAt ℝ (f y) (τ y))
  have hcs (i : Fin (Module.finrank ℝ EN)) : MDifferentiableAt I 𝓘(ℝ, ℝ) (cs i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x
      (mdifferentiableAt_pullback_clmAt f hσ)
  have hct (j : Fin (Module.finrank ℝ EN)) : MDifferentiableAt I 𝓘(ℝ, ℝ) (ct j) x :=
    (LinearMap.toContinuousLinearMap (b.coord j)).mdifferentiableAt.comp x
      (mdifferentiableAt_pullback_clmAt f hτ)
  let fr : Fin (Module.finrank ℝ EN) → Π z : S, TangentSpace J z := fun i ↦ e.localFrame b i
  let fr_pb (i : Fin (Module.finrank ℝ EN)) :
      Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y := fun y ↦ fr i (f y)
  have hfr (i : Fin (Module.finrank ℝ EN)) : MDiffAt (T% (fr i)) (f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hxS)
  have hσ_ev := pullback_eventually_eq_sum_localFrame f σ x
  have hτ_ev := pullback_eventually_eq_sum_localFrame f τ x
  let gfr (i j : Fin (Module.finrank ℝ EN)) : S → ℝ := fun z ↦ G z (fr i z) (fr j z)
  have hgfr (i j : Fin (Module.finrank ℝ EN)) : MDiffAt (gfr i j) (f x) :=
    G.mdifferentiableAt_apply (hfr i) (hfr j)
  have hpair_ev : (fun y ↦ G (f y) (σ y) (τ y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, cs i y * ct j y * gfr i j (f y) := by
    filter_upwards [hσ_ev, hτ_ev] with y hyσ hyτ
    have hyσ' : (σ y : TangentSpace J (f y)) = ∑ i, cs i y • fr i (f y) := by
      rw [hyσ]; simp only [Finset.sum_apply]; rfl
    have hyτ' : (τ y : TangentSpace J (f y)) = ∑ j, ct j y • fr j (f y) := by
      rw [hyτ]; simp only [Finset.sum_apply]; rfl
    change G (f y) (σ y : TangentSpace J (f y)) (τ y : TangentSpace J (f y)) = _
    rw [hyσ', hyτ']
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul, gfr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [G.apply_comm (f y) (fr j (f y)) (fr i (f y))]
    ring
  have hterm (i j : Fin (Module.finrank ℝ EN)) :
      MDiffAt (fun y ↦ cs i y * ct j y * gfr i j (f y)) x :=
    ((hcs i).mul (hct j)).mul ((hgfr i j).comp x hf)
  let rowFn (i : Fin (Module.finrank ℝ EN)) (y : M) : ℝ :=
    ∑ j, cs i y * ct j y * gfr i j (f y)
  have hrow_diff (i : Fin (Module.finrank ℝ EN)) : MDiffAt (rowFn i) x := by
    have hrow_eq : rowFn i = ∑ j : Fin (Module.finrank ℝ EN),
        fun y ↦ cs i y * ct j y * gfr i j (f y) := by
      ext y
      simp only [rowFn, Finset.sum_apply]
    rw [hrow_eq]
    exact MDifferentiableAt.sum (t := Finset.univ) fun j _ ↦ hterm i j
  change _ = G (f x) (cov.pullback I f σ x v : TangentSpace J (f x))
      (τ x : TangentSpace J (f x)) +
    G (f x) (σ x : TangentSpace J (f x))
      (covDual.pullback I f τ x v : TangentSpace J (f x))
  rw [hpair_ev.mvfderiv_eq]
  change mvfderiv I (fun y ↦ ∑ i ∈ Finset.univ, rowFn i y) x v = _
  rw [TauCeti.mvfderiv_fun_sum (u := Finset.univ) (f := rowFn) fun i _ ↦ hrow_diff i]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have hsum_lhs : (∑ i, mvfderiv I (rowFn i) x v) =
      ∑ i, ∑ j, (mvfderiv I (cs i) x v * ct j x * gfr i j (f x) +
        cs i x * mvfderiv I (ct j) x v * gfr i j (f x) +
        cs i x * ct j x *
          (G (f x) (cov (fr i) (f x) (mfderiv I J f x v)) (fr j (f x)) +
           G (f x) (fr i (f x)) (covDual (fr j) (f x) (mfderiv I J f x v)))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [rowFn]
    rw [TauCeti.mvfderiv_fun_sum (u := Finset.univ)
      (f := fun j y ↦ cs i y * ct j y * gfr i j (f y)) fun j _ ↦ hterm i j]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv12 : mvfderiv I (fun y ↦ cs i y * ct j y) x v =
        cs i x * mvfderiv I (ct j) x v + ct j x * mvfderiv I (cs i) x v := by
      have h12 := congrArg (fun (L : TangentSpace I x →L[ℝ] ℝ) ↦ L v)
        (mvfderiv_mul (hcs i) (hct j))
      change mvfderiv I (cs i * ct j) x v = _
      simpa only [add_apply, smul_apply, smul_eq_mul] using h12
    have hvg : mvfderiv I (fun y ↦ gfr i j (f y)) x v =
        G (f x) (cov (fr i) (f x) (mfderiv I J f x v)) (fr j (f x)) +
          G (f x) (fr i (f x)) (covDual (fr j) (f x) (mfderiv I J f x v)) :=
      (mvfderiv_comp_apply x (hgfr i j) hf v).trans
        ((TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
          G cov covDual).mp hconj (hfr i) (hfr j) (mfderiv I J f x v))
    have hprod := congrArg (fun (L : TangentSpace I x →L[ℝ] ℝ) ↦ L v)
      (mvfderiv_mul ((hcs i).mul (hct j)) ((hgfr i j).comp x hf))
    change mvfderiv I (cs i * ct j * (gfr i j ∘ f)) x v = _
    rw [hprod]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change (cs i x * ct j x) * mvfderiv I (fun y ↦ gfr i j (f y)) x v +
        gfr i j (f x) * mvfderiv I (fun y ↦ cs i y * ct j y) x v = _
    rw [hv12, hvg]; ring
  rw [hsum_lhs]
  have hcov_σ := pullback_covariantDerivative_localFrame_sum cov f hσ v
  change (cov.pullback I f σ x v : TangentSpace J (f x)) =
      ∑ i, (cs i x • cov (fr i) (f x) (mfderiv I J f x v) +
        mvfderiv I (cs i) x v • fr i (f x)) at hcov_σ
  have hcov_τ := pullback_covariantDerivative_localFrame_sum covDual f hτ v
  change (covDual.pullback I f τ x v : TangentSpace J (f x)) =
      ∑ j, (ct j x • covDual (fr j) (f x) (mfderiv I J f x v) +
        mvfderiv I (ct j) x v • fr j (f x)) at hcov_τ
  have hσx : (σ x : TangentSpace J (f x)) = ∑ i, cs i x • fr i (f x) := by
    rw [hσ_ev.self_of_nhds]; simp only [Finset.sum_apply]; rfl
  have hτx : (τ x : TangentSpace J (f x)) = ∑ j, ct j x • fr j (f x) := by
    rw [hτ_ev.self_of_nhds]; simp only [Finset.sum_apply]; rfl
  rw [hcov_σ, hcov_τ, hσx, hτx]
  simp only [map_sum, map_add, map_smul, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    smul_eq_mul, gfr, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hswap1 :
      ∑ x_1, ∑ x_2, ct x_1 x * (cs x_2 x * G (f x) (cov (fr x_2) (f x)
        (mfderiv I J f x v)) (fr x_1 (f x))) =
      ∑ i, ∑ j, cs i x * ct j x * G (f x) (cov (fr i) (f x)
        (mfderiv I J f x v)) (fr j (f x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap2 :
      ∑ x_1, ∑ x_2, ct x_1 x * (mvfderiv I (cs x_2) x v *
        G (f x) (fr x_2 (f x)) (fr x_1 (f x))) =
      ∑ i, ∑ j, mvfderiv I (cs i) x v * ct j x * G (f x) (fr i (f x)) (fr j (f x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap3 :
      ∑ x_1, ∑ x_2, ct x_1 x * (cs x_2 x * G (f x) (fr x_2 (f x)) (covDual (fr x_1) (f x)
        (mfderiv I J f x v))) =
      ∑ i, ∑ j, cs i x * ct j x * G (f x) (fr i (f x)) (covDual (fr j) (f x)
        (mfderiv I J f x v)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap4 :
      ∑ x_1, ∑ x_2, mvfderiv I (ct x_1) x v * (cs x_2 x * G (f x) (fr x_2 (f x)) (fr x_1 (f x))) =
      ∑ i, ∑ j, cs i x * mvfderiv I (ct j) x v * G (f x) (fr i (f x)) (fr j (f x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap1, hswap2, hswap3, hswap4]
  abel

end PullbackHelpers

section InducedSubmanifold

variable {EM HM M EN HN S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
private lemma mdifferentiableAt_pullback_mfderiv (f : C^∞⟮I, M; J, S⟯)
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
    mdifferentiableAt_pullback_mfderiv f hY
  have hsX : MDiffAt (fun y : M ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y (fX y)) x :=
    mdifferentiableAt_pullback_mfderiv f hX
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

/-- Orthogonal projection of `T_{f x} S` onto `T_x M` with respect to an ambient smooth Riemannian
metric `G` along an immersion `f : C^∞⟮I, M; J, S⟯`, constructed via the inverse flat map of
`G.pullback`. -/
def orthogonalTangentProj
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) : TangentSpace J (f x) →L[ℝ] TangentSpace I x :=
  ((G.pullback f f.contMDiff hinj).toNondegenerateMetric x).inverse.comp
    ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp (G.inner (f x)))

omit [FiniteDimensional ℝ EN] in
/-- Inner-product defining property of `orthogonalTangentProj`: its `f^* G`-pairing with `z` equals
the ambient `G`-pairing with `df(z)`. -/
@[simp]
theorem orthogonalTangentProj_inner
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) (w : TangentSpace J (f x)) (z : TangentSpace I x) :
    (G.pullback f f.contMDiff hinj).inner x (orthogonalTangentProj G f hinj x w) z =
      G.inner (f x) w (mfderiv I J f x z) := by
  let g := (G.pullback f f.contMDiff hinj).toNondegenerateMetric
  rw [← Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply
    (G.pullback f f.contMDiff hinj) x]
  dsimp only [orthogonalTangentProj]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, g.inverse_apply, g.apply_sharp_apply]
  rfl

omit [FiniteDimensional ℝ EN] in
/-- `orthogonalTangentProj` is a left inverse to the differential `mfderiv I J f x`. -/
@[simp]
theorem orthogonalTangentProj_mfderiv
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) (u : TangentSpace I x) :
    orthogonalTangentProj G f hinj x (mfderiv I J f x u) = u := by
  let g := (G.pullback f f.contMDiff hinj).toNondegenerateMetric
  dsimp only [orthogonalTangentProj]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, g.inverse_apply, eq_comm, g.eq_sharp_iff]
  intro z
  exact (Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply
    (G.pullback f f.contMDiff hinj) x _ z).trans
    (Bundle.ContMDiffRiemannianMetric.pullback_inner G f f.contMDiff hinj x u z)

/-- **Induced statistical submanifold connection** (Section 2.3): the orthogonal projection of an
ambient connection `D` along an immersion `f : C^∞⟮I, M; J, S⟯` with respect to an ambient
Riemannian metric `G`. -/
def inducedSubmanifoldConnection
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    CovariantDerivative I EM (TangentSpace I : M → Type _) where
  toFun X x := (orthogonalTangentProj G f hinj x).comp
    (D.pullback I f (fun y ↦ mfderiv I J f y (X y)) x)
  isCovariantDerivativeOnUniv :=
    { add := by
        intro X X' x hX hX' _
        let sec (Z : Π y : M, TangentSpace I y) :
            Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
          fun y ↦ mfderiv I J f y (Z y)
        have hmdX := mdifferentiableAt_pullback_mfderiv f hX
        have hmdX' := mdifferentiableAt_pullback_mfderiv f hX'
        have hsum_sec : sec (X + X') = sec X + sec X' := by
          funext y
          exact map_add (mfderiv I J f y) (X y) (X' y)
        have hadd := (D.pullback I f).isCovariantDerivativeOnUniv.add hmdX hmdX'
        ext v
        let a : TangentSpace J (f x) := D.pullback I f (sec X) x v
        let b : TangentSpace J (f x) := D.pullback I f (sec X') x v
        have hv : (D.pullback I f (sec (X + X')) x v : TangentSpace J (f x)) = a + b := by
          rw [hsum_sec, hadd]; rfl
        change (orthogonalTangentProj G f hinj x)
            (D.pullback I f (sec (X + X')) x v : TangentSpace J (f x)) =
          (orthogonalTangentProj G f hinj x) a + (orthogonalTangentProj G f hinj x) b
        rw [hv, map_add]
      leibniz := by
        intro X φ x hX hφ _
        let fX : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
          fun y ↦ mfderiv I J f y (X y)
        let fφX : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
          fun y ↦ mfderiv I J f y ((φ • X) y)
        have hmdX := mdifferentiableAt_pullback_mfderiv f hX
        have hsmul_sec : fφX = φ • fX := by
          funext y
          exact map_smul (mfderiv I J f y) (φ y) (X y)
        have hleib := (D.pullback I f).isCovariantDerivativeOnUniv.leibniz hmdX hφ
        ext v
        let a : TangentSpace J (f x) := D.pullback I f fX x v
        let b : TangentSpace J (f x) := mfderiv I J f x (X x)
        have hv : (D.pullback I f fφX x v : TangentSpace J (f x)) =
            φ x • a + mvfderiv I φ x v • b := by
          rw [hsmul_sec, hleib]; rfl
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        change (orthogonalTangentProj G f hinj x)
            (D.pullback I f fφX x v : TangentSpace J (f x)) =
          φ x • (orthogonalTangentProj G f hinj x) a + mvfderiv I φ x v • X x
        rw [hv, map_add, map_smul, map_smul, orthogonalTangentProj_mfderiv] }

/-- Defining inner product identity for `inducedSubmanifoldConnection`:
`g(∇_v X, Z) = G(D_v (f_* X), f_* Z)`. -/
@[simp]
theorem inducedSubmanifoldConnection_inner
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (X : Π y : M, TangentSpace I y) (x : M) (v z : TangentSpace I x) :
    (G.pullback f f.contMDiff hinj).inner x
        (inducedSubmanifoldConnection G D f hinj X x v) z =
      G.inner (f x) (D.pullback I f (fun y ↦ mfderiv I J f y (X y)) x v)
        (mfderiv I J f x z) :=
  orthogonalTangentProj_inner G f hinj x _ z

/-- Smoothness of `inducedSubmanifoldConnection` for a smooth ambient connection on a Hausdorff
manifold. -/
instance instContMDiffCovariantDerivativeInduced [T2Space S]
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    [ContMDiffCovariantDerivative D ∞] (f : C^∞⟮I, M; J, S⟯)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    ContMDiffCovariantDerivative (inducedSubmanifoldConnection G D f hinj) ∞ where
  contMDiff.contMDiff {X} hX := by
    have : ContMDiffVectorBundle ∞ EN ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) I :=
      ContMDiffVectorBundle.pullback EN (TangentSpace J : S → Type _) I f
    have hX_univ : CMDiff ∞ (T% X) := fun y ↦ (hX y trivial).contMDiffAt Filter.univ_mem
    let fX : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
      fun y ↦ mfderiv I J f y (X y)
    have hfX : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _))
          y (fX y)) := fun y ↦
      (Bundle.Pullback.contMDiffAt_iff f (f.contMDiff y)).mpr
        ⟨contMDiffAt_id,
          ((f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hX_univ).contMDiffAt⟩
    have hD : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EN)) ∞
        (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EN)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y)
          y (D.pullback I f fX y)) :=
      contMDiffOn_univ.mp <| (ContMDiffCovariantDerivative.contMDiff
        (cov := D.pullback I f)).contMDiff (contMDiffOn_univ.mpr (by simpa using hfX))
    let g := (G.pullback f f.contMDiff hinj).toNondegenerateMetric
    let bT := Module.finBasis ℝ EM
    rw [contMDiffOn_univ]
    intro x₀
    let eT := trivializationAt EM (TangentSpace I : M → Type _) x₀
    have hx₀ : x₀ ∈ eT.baseSet :=
      mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x₀
    refine ContMDiffOn.contMDiffAt ?_ (eT.open_baseSet.mem_nhds hx₀)
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bT) (e := eT) (e' := eT)
      (f := id) contMDiffOn_id (fun y (hy : y ∈ eT.baseSet) ↦ ⟨hy, hy⟩) fun j ↦ ?_
    let Xj : Π y : M, TangentSpace I y := eT.localFrame bT j
    have hXj : CMDiff[eT.baseSet] ∞ (T% Xj) := eT.contMDiffOn_localFrame_baseSet ∞ bT j
    have hDXj : ContMDiffOn I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y
          (D.pullback I f fX y (Xj y))) eT.baseSet :=
      hD.contMDiffOn.clm_bundle_apply hXj
    let φ : Π y : M, TangentSpace I y →L[ℝ] ℝ := fun y ↦
      (G.inner (f y) (D.pullback I f fX y (Xj y))).comp (mfderiv I J f y)
    have hφ : ContMDiffOn I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (φ y)) eT.baseSet := by
      refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bT) (e := eT)
        (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀) (f := id)
        contMDiffOn_id (fun y (hy : y ∈ eT.baseSet) ↦ ⟨hy, Set.mem_univ _⟩) fun k ↦ ?_
      let Xk : Π y : M, TangentSpace I y := eT.localFrame bT k
      have hXk : CMDiff[eT.baseSet] ∞ (T% Xk) := eT.contMDiffOn_localFrame_baseSet ∞ bT k
      let fXk : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
        fun y ↦ mfderiv I J f y (Xk y)
      intro y hy
      have hfXk_y : ContMDiffAt I (J.prod 𝓘(ℝ, EN)) ∞
          (fun z ↦ TotalSpace.mk' EN (E := TangentSpace J) (f z) (fXk z)) y :=
        (f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp y
          ((hXk y hy).contMDiffAt (eT.open_baseSet.mem_nhds hy))
      have hDXj_y : ContMDiffAt I (J.prod 𝓘(ℝ, EN)) ∞
          (fun z ↦ TotalSpace.mk' EN (E := TangentSpace J) (f z) (D.pullback I f fX z (Xj z))) y :=
        ((Bundle.Pullback.contMDiffAt_iff f (f.contMDiff y)).mp
          ((hDXj y hy).contMDiffAt (eT.open_baseSet.mem_nhds hy))).2
      have hG_at : ContMDiffAt I (J.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) ∞
          (fun z ↦ TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ)
            (E := fun b : S ↦ TangentSpace J b →L[ℝ] TangentSpace J b →L[ℝ] ℝ)
            (f z) (G.inner (f z))) y :=
        (G.contMDiff (f y)).comp y (f.contMDiff y)
      have hG_y := hG_at.clm_bundle_apply
        (E₂ := fun b : S ↦ TangentSpace J b →L[ℝ] ℝ) hDXj_y
      have hpair_y := ContMDiffAt.clm_bundle_apply (E₂ := Bundle.Trivial S ℝ) hG_y hfXk_y
      have hS := (Bundle.contMDiffAt_totalSpace_iff.mp hpair_y).2
      simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] at hS
      refine (Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩).contMDiffWithinAt
      simpa only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply,
        ContinuousLinearMap.comp_apply, id_eq, φ, Xk, fXk] using hS
    have hsharp := g.contMDiffOn_sharp le_rfl hφ
    simp only [← g.inverse_apply] at hsharp
    exact hsharp

/-- An induced submanifold connection of a torsion-free ambient connection is torsion-free. -/
theorem isTorsionFree_inducedSubmanifoldConnection
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)} (ht : D.IsTorsionFree)
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    (inducedSubmanifoldConnection G D f hinj).IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  let a : TangentSpace J (f x) := D.pullback I f (fun y ↦ mfderiv I J f y (Y y)) x (X x)
  let b : TangentSpace J (f x) := D.pullback I f (fun y ↦ mfderiv I J f y (X y)) x (Y x)
  have htor : a - b = mfderiv I J f x (mlieBracket I X Y x) :=
    pullback_mfderiv_torsion_eq_zero ht f hX hY
  have hsub := congrArg (orthogonalTangentProj G f hinj x) htor
  rw [map_sub, orthogonalTangentProj_mfderiv] at hsub
  exact hsub

/-- Orthogonal projections of a `G`-conjugate pair `(D, D*)` along an immersion `f` are conjugate
with respect to the induced pullback metric `G.pullback f f.contMDiff hinj`. -/
theorem areConjugateConnections_inducedSubmanifoldConnection
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    {D DDual : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    (hconj : G.toNondegenerateMetric.AreConjugateConnections D DDual)
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    (G.pullback f f.contMDiff hinj).toNondegenerateMetric.AreConjugateConnections
      (inducedSubmanifoldConnection G D f hinj)
      (inducedSubmanifoldConnection G DDual f hinj) := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff]
  intro x Y Z hY hZ v
  let sec (W : Π y : M, TangentSpace I y) :
      Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
    fun y ↦ mfderiv I J f y (W y)
  have hpb := pullback_areConjugateConnections_apply hconj f
    (mdifferentiableAt_pullback_mfderiv f hY) (mdifferentiableAt_pullback_mfderiv f hZ) v
  have hinner_eq : (fun y ↦ ((G.pullback f f.contMDiff hinj).toNondegenerateMetric y) (Y y) (Z y)) =
      fun y ↦ G.toNondegenerateMetric (f y) (sec Y y) (sec Z y) := by
    funext y
    exact (Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply
      (G.pullback f f.contMDiff hinj) y (Y y) (Z y)).trans
      ((Bundle.ContMDiffRiemannianMetric.pullback_inner G f f.contMDiff hinj y (Y y) (Z y)).trans
        (Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply G (f y) (sec Y y)
          (sec Z y)).symm)
  rw [hinner_eq, hpb]
  have h1 : (G.pullback f f.contMDiff hinj).toNondegenerateMetric x
      (inducedSubmanifoldConnection G D f hinj Y x v) (Z x) =
      G.toNondegenerateMetric (f x) (D.pullback I f (sec Y) x v) (sec Z x) := by
    refine (Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply
      (G.pullback f f.contMDiff hinj) x _ _).trans ?_
    exact (inducedSubmanifoldConnection_inner G D f hinj Y x v (Z x)).trans
      (Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply G (f x) _ _).symm
  have h2 : (G.pullback f f.contMDiff hinj).toNondegenerateMetric x
      (Y x) (inducedSubmanifoldConnection G DDual f hinj Z x v) =
      G.toNondegenerateMetric (f x) (sec Y x) (DDual.pullback I f (sec Z) x v) := by
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_comm]
    refine (Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply
      (G.pullback f f.contMDiff hinj) x _ _).trans ?_
    let z₁ : TangentSpace J (f x) := DDual.pullback I f (sec Z) x v
    let y₁ : TangentSpace J (f x) := sec Y x
    have h_ind : (G.pullback f f.contMDiff hinj).inner x
        (inducedSubmanifoldConnection G DDual f hinj Z x v) (Y x) =
        G.inner (f x) z₁ y₁ :=
      inducedSubmanifoldConnection_inner G DDual f hinj Z x v (Y x)
    refine h_ind.trans ?_
    rw [G.symm (f x) z₁ y₁]
    exact (Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply G (f x) y₁ z₁).symm
  rw [h1, h2]

/-- On an immersed submanifold of a statistical manifold `(S, G, D)`, the induced connection
is a statistical connection with respect to the induced Riemannian metric `G.pullback`. -/
theorem isStatisticalConnection_inducedSubmanifoldConnection
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    (hD : G.toNondegenerateMetric.IsStatisticalConnection D)
    (f : C^∞⟮I, M; J, S⟯) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    (G.pullback f f.contMDiff hinj).toNondegenerateMetric.IsStatisticalConnection
      (inducedSubmanifoldConnection G D f hinj) := by
  let g := (G.pullback f f.contMDiff hinj).toNondegenerateMetric
  refine (g.isStatisticalConnection_iff _).mpr ?_
  have ht := isTorsionFree_inducedSubmanifoldConnection G
    ((G.toNondegenerateMetric.isStatisticalConnection_iff D).mp hD).1 f hinj
  refine ⟨ht, ?_⟩
  rw [← g.isTorsionFree_conjugateConnection_iff_isCodazziPair ht,
    CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  let DDual := G.toNondegenerateMetric.conjugateConnection D
  have hDDual := (G.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff D).mpr hD
  have hconj := areConjugateConnections_inducedSubmanifoldConnection G
    (G.toNondegenerateMetric.areConjugateConnections_conjugateConnection D) f hinj
  rw [← hconj.apply_eq_conjugateConnection hY (X x),
    ← hconj.apply_eq_conjugateConnection hX (Y x)]
  exact (CovariantDerivative.isTorsionFree_iff _).mp
    (isTorsionFree_inducedSubmanifoldConnection G
      ((G.toNondegenerateMetric.isStatisticalConnection_iff DDual).mp hDDual).1 f hinj) hX hY

end InducedSubmanifold

section DirectSumBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂]

omit [∀ x, Module ℝ (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] in
private lemma mdifferentiableAt_prod_section_iff {s : Π x : M, (V₁ ×ᵇ V₂) x} {x : M} :
    MDiffAt (fun y : M ↦ (⟨y, s y⟩ : TotalSpace (F₁ × F₂) (V₁ ×ᵇ V₂))) x ↔
      MDiffAt (T% (fun y ↦ (s y).1)) x ∧ MDiffAt (T% (fun y ↦ (s y).2)) x := by
  rw [mdifferentiableAt_section (IB := I) (F := F₁ × F₂) (E := V₁ ×ᵇ V₂) (s := s),
    mdifferentiableAt_section, mdifferentiableAt_section]
  simp only [FiberBundle.prod_trivializationAt']
  refine ⟨fun h ↦ ⟨(ContinuousLinearMap.fst ℝ F₁ F₂).mdifferentiableAt.comp x h,
    (ContinuousLinearMap.snd ℝ F₁ F₂).mdifferentiableAt.comp x h⟩,
    fun h ↦ h.1.prodMk_space h.2⟩

/-- Direct-sum covariant derivative `cov₁ ⊕ cov₂` on the direct-sum bundle `V₁ ×ᵇ V₂`. -/
def bundleProdCovariantDerivative
    (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂) :
    CovariantDerivative I (F₁ × F₂) (V₁ ×ᵇ V₂) where
  toFun s x :=
    (cov₁ (fun y ↦ (s y).1) x).prod (cov₂ (fun y ↦ (s y).2) x)
  isCovariantDerivativeOnUniv :=
    { add := by
        intro s s' x hs hs' _
        obtain ⟨hs1, hs2⟩ := mdifferentiableAt_prod_section_iff.mp hs
        obtain ⟨hs'1, hs'2⟩ := mdifferentiableAt_prod_section_iff.mp hs'
        ext v
        · change cov₁ ((fun y ↦ (s y).1) + fun y ↦ (s' y).1) x v =
            cov₁ (fun y ↦ (s y).1) x v + cov₁ (fun y ↦ (s' y).1) x v
          rw [cov₁.isCovariantDerivativeOnUniv.add hs1 hs'1]; rfl
        · change cov₂ ((fun y ↦ (s y).2) + fun y ↦ (s' y).2) x v =
            cov₂ (fun y ↦ (s y).2) x v + cov₂ (fun y ↦ (s' y).2) x v
          rw [cov₂.isCovariantDerivativeOnUniv.add hs2 hs'2]; rfl
      leibniz := by
        intro s f x hs hf _
        obtain ⟨hs1, hs2⟩ := mdifferentiableAt_prod_section_iff.mp hs
        ext v
        · change cov₁ (f • fun y ↦ (s y).1) x v =
            f x • cov₁ (fun y ↦ (s y).1) x v + mvfderiv I f x v • (s x).1
          rw [cov₁.isCovariantDerivativeOnUniv.leibniz hs1 hf]; rfl
        · change cov₂ (f • fun y ↦ (s y).2) x v =
            f x • cov₂ (fun y ↦ (s y).2) x v + mvfderiv I f x v • (s x).2
          rw [cov₂.isCovariantDerivativeOnUniv.leibniz hs2 hf]; rfl }

/-- Evaluation formula for `bundleProdCovariantDerivative`. -/
@[simp]
theorem bundleProdCovariantDerivative_apply
    (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)
    (s : Π x : M, (V₁ ×ᵇ V₂) x) (x : M) (v : TangentSpace I x) :
    bundleProdCovariantDerivative cov₁ cov₂ s x v =
      (cov₁ (fun y ↦ (s y).1) x v, cov₂ (fun y ↦ (s y).2) x v) := by
  change ((cov₁ (fun y ↦ (s y).1) x).prod (cov₂ (fun y ↦ (s y).2) x)) v = _
  rfl

/-- Smoothness of `bundleProdCovariantDerivative` when both factor connections are smooth. -/
instance instContMDiffCovariantDerivativeBundleProd [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [VectorBundle ℝ F₁ V₁] [VectorBundle ℝ F₂ V₂]
    [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
    (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞] :
    ContMDiffCovariantDerivative (bundleProdCovariantDerivative cov₁ cov₂) ∞ where
  contMDiff.contMDiff {s} hs := by
    rw [contMDiffOn_univ] at hs ⊢
    have hs1 : CMDiff ∞ (T% (fun y ↦ (s y).1)) := fun y ↦
      (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).1
    have hs2 : CMDiff ∞ (T% (fun y ↦ (s y).2)) := fun y ↦
      (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).2
    have hcov1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₁)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] F₁)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] V₁ y) y (cov₁ (fun z ↦ (s z).1) y)) :=
      contMDiffOn_univ.mp <| (ContMDiffCovariantDerivative.contMDiff
        (cov := cov₁)).contMDiff (contMDiffOn_univ.mpr (by simpa using hs1))
    have hcov2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₂)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] F₂)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] V₂ y) y (cov₂ (fun z ↦ (s z).2) y)) :=
      contMDiffOn_univ.mp <| (ContMDiffCovariantDerivative.contMDiff
        (cov := cov₂)).contMDiff (contMDiffOn_univ.mpr (by simpa using hs2))
    let bT := Module.finBasis ℝ E
    intro x₀
    let eT := trivializationAt E (TangentSpace I : M → Type _) x₀
    let e1 := trivializationAt F₁ V₁ x₀
    let e2 := trivializationAt F₂ V₂ x₀
    refine ContMDiffOn.contMDiffAt ?_
      ((eT.open_baseSet.inter (e1.open_baseSet.inter e2.open_baseSet)).mem_nhds
        ⟨mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀,
          mem_baseSet_trivializationAt F₁ V₁ x₀,
          mem_baseSet_trivializationAt F₂ V₂ x₀⟩)
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bT) (e := eT)
      (e' := e1.prod e2) (f := id)
      (u := eT.baseSet ∩ (e1.baseSet ∩ e2.baseSet)) contMDiffOn_id
      (fun y hy ↦ ⟨hy.1, ⟨hy.2.1, hy.2.2⟩⟩) fun j ↦ ?_
    let Xj : Π y : M, TangentSpace I y := eT.localFrame bT j
    have hXj : CMDiff[eT.baseSet ∩ (e1.baseSet ∩ e2.baseSet)] ∞ (T% Xj) :=
      (eT.contMDiffOn_localFrame_baseSet ∞ bT j).mono inter_subset_left
    intro y hy
    refine (Bundle.contMDiffAt_totalSpace_prod_iff.mpr ⟨?_, ?_⟩).contMDiffWithinAt
    · exact ((hcov1.contMDiffOn.clm_bundle_apply hXj) y hy).contMDiffAt
        ((eT.open_baseSet.inter (e1.open_baseSet.inter e2.open_baseSet)).mem_nhds hy)
    · exact ((hcov2.contMDiffOn.clm_bundle_apply hXj) y hy).contMDiffAt
        ((eT.open_baseSet.inter (e1.open_baseSet.inter e2.open_baseSet)).mem_nhds hy)

/-- Curvature operator of `bundleProdCovariantDerivative` splits componentwise. -/
theorem curvatureOperator_bundleProd
    (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)
    (X Y : Π x : M, TangentSpace I x) (s : Π x : M, (V₁ ×ᵇ V₂) x) (x : M) :
    (bundleProdCovariantDerivative cov₁ cov₂).curvatureOperator X Y s x =
      (cov₁.curvatureOperator X Y (fun y ↦ (s y).1) x,
        cov₂.curvatureOperator X Y (fun y ↦ (s y).2) x) := by
  rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    CovariantDerivative.curvatureOperator_apply]
  rfl

/-- Curvature tensor of `bundleProdCovariantDerivative` splits componentwise. -/
theorem curvatureTensor_bundleProd [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₁]
    [FiniteDimensional ℝ F₂] [T2Space M] [IsManifold I ∞ M]
    [VectorBundle ℝ F₁ V₁] [VectorBundle ℝ F₂ V₂]
    [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
    (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (x : M) (u v : TangentSpace I x) (w : (V₁ ×ᵇ V₂) x) :
    (bundleProdCovariantDerivative cov₁ cov₂).curvatureTensor x u v w =
      (cov₁.curvatureTensor x u v w.1, cov₂.curvatureTensor x u v w.2) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨s₁, hs₁, hw₁⟩ := FiberBundle.exists_contMDiff_section_eq I F₁ ∞ w.1
  obtain ⟨s₂, hs₂, hw₂⟩ := FiberBundle.exists_contMDiff_section_eq I F₂ ∞ w.2
  let s : Π y : M, (V₁ ×ᵇ V₂) y := fun y ↦ (s₁ y, s₂ y)
  have hs : ContMDiff I (I.prod 𝓘(ℝ, F₁ × F₂)) ∞
      (fun y ↦ (⟨y, s y⟩ : TotalSpace (F₁ × F₂) (V₁ ×ᵇ V₂))) := fun y ↦
    Bundle.contMDiffAt_totalSpace_prod_iff.mpr ⟨hs₁ y, hs₂ y⟩
  have hsw : s x = w := Prod.ext hw₁ hw₂
  rw [← hsw, (bundleProdCovariantDerivative cov₁ cov₂).curvatureTensor_apply x hX hY hs,
    curvatureOperator_bundleProd]
  change (cov₁.curvatureOperator X Y s₁ x, cov₂.curvatureOperator X Y s₂ x) =
    (cov₁.curvatureTensor x (X x) (Y x) (s₁ x), cov₂.curvatureTensor x (X x) (Y x) (s₂ x))
  rw [cov₁.curvatureTensor_apply x hX hY hs₁, cov₂.curvatureTensor_apply x hX hY hs₂]

end DirectSumBundle

end Papers.arxiv_2103_10102
