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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2103_10102.Connections
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Direct-Sum Bundle, Shape Operators, and Gauss–Codazzi–Ricci Equations

Definitions and basic APIs for Section 3.1 of `arXiv:2103.10102v1`.

## Source correspondence

- `DirectSumBundle` (§3.1): the direct-sum vector bundle `E = TM ⊕ ℝ^r`.
- `directSumMetric` (§3.1): the orthogonal fiber metric `(3.2)` on `E`.
- `shapeOperator` (§3.1): the shape operators `S_a` (from `hDual`) and `S^{*a}` (from `h`).
- `directSumConnection`, `directSumDualConnection` (§3.1): the conjugate connections
  `\boldsymbol{∇}` and `\boldsymbol{∇}^*` on `E` defined by `(3.1)`, together with
  smoothness and metric duality (`directSumMetric_conjugate`).
- `covDerivOneForm`, `covDerivEnd`, and `IsGaussCodazziRicci` (`(3.3)`, §3.1).

## Formalization notes

- First Codazzi equation (`main.tex:447`): formalized with the free index `l` on the normal-form
  term `- h^b_{l[i} τ^a_{bj]}` instead of the misprinted `k` in `main.tex:447`; see
  `ErrataCounterexamples.lean` (`erratum2_firstCodazzi_freeIndex_counterexample`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold TauCeti
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

noncomputable section

namespace Papers.arxiv_2103_10102

section DirectSumBundleDefs

/-- The direct-sum vector bundle `E = TM ⊕ ℝ^r` over `M` (§3.1). -/
abbrev DirectSumBundle {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) (M : Type*)
    [TopologicalSpace M] [ChartedSpace HM M] (r : ℕ) :=
  (TangentSpace I : M → Type _) ×ᵇ Bundle.Trivial M (EuclideanSpace ℝ (Fin r))

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

/-- The orthogonal fiber metric `G((X, λ), (Y, μ)) = g(X, Y) + ⟨λ, μ⟩` on `DirectSumBundle I M r`
(`(3.2)`). -/
def directSumMetric
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (r : ℕ) (x : M) :
    DirectSumBundle I M r x →L[ℝ] DirectSumBundle I M r x →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ g.inner x u.1 v.1 + ⟪u.2, v.2⟫_ℝ)
    (fun u₁ u₂ v ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply,
      inner_add_left]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply,
      real_inner_smul_left, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_right]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_right,
      smul_eq_mul]; ring)

/-- Fiberwise evaluation formula for `directSumMetric`. -/
@[simp]
theorem directSumMetric_apply
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (r : ℕ) (x : M) (u v : DirectSumBundle I M r x) :
    directSumMetric g r x u v = g.inner x u.1 v.1 + ⟪u.2, v.2⟫_ℝ := by
  rw [directSumMetric, LinearMap.toContinuousBilinearMap_apply]
  rfl

/-- Symmetry of `directSumMetric`. -/
theorem directSumMetric_symm
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (r : ℕ) (x : M) (u v : DirectSumBundle I M r x) :
    directSumMetric g r x u v = directSumMetric g r x v u := by
  simp only [directSumMetric_apply, g.symm x u.1 v.1, real_inner_comm u.2 v.2]

/-- Positive definiteness of `directSumMetric`. -/
theorem directSumMetric_pos
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (r : ℕ) (x : M) {u : DirectSumBundle I M r x} (hu : u ≠ 0) :
    0 < directSumMetric g r x u u := by
  rw [directSumMetric_apply]
  have h1 : 0 ≤ g.inner x u.1 u.1 := by
    by_cases h : u.1 = 0
    · simp [h]
    · exact (g.pos x u.1 h).le
  have h2 : 0 ≤ ⟪u.2, u.2⟫_ℝ := real_inner_self_nonneg
  by_cases h10 : u.1 = 0
  · have h20 : u.2 ≠ 0 := fun h ↦ hu (Prod.ext h10 h)
    have hpos : 0 < ⟪u.2, u.2⟫_ℝ :=
      real_inner_self_nonneg.lt_of_ne' (mt inner_self_eq_zero.mp h20)
    linarith
  · exact add_pos_of_pos_of_nonneg (g.pos x u.1 h10) h2

/-- Nondegeneracy of `directSumMetric`. -/
theorem directSumMetric_eq_zero_of_forall
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (r : ℕ) (x : M) {u : DirectSumBundle I M r x}
    (h : ∀ v : DirectSumBundle I M r x, directSumMetric g r x u v = 0) :
    u = 0 := by
  by_contra hu
  exact (directSumMetric_pos g r x hu).ne' (h u)

/-- Shape operator `S_a` (or `S^{*a}`) associated with a bilinear tensor field `hDual` (`h`)
via `g(S_a(u), w) = hDual_a(u, w)` (§3.1). -/
def shapeOperator
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {r : ℕ} (hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (a : Fin r) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (g.toNondegenerateMetric x).inverse.comp (hDual a x)

/-- Metric defining identity `g(S_a u, w) = hDual_a(u, w)` for `shapeOperator`. -/
@[simp]
theorem inner_shapeOperator
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {r : ℕ} (hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (a : Fin r) (x : M) (u w : TangentSpace I x) :
    g.inner x (shapeOperator g hDual a x u) w = hDual a x u w := by
  rw [shapeOperator, ContinuousLinearMap.comp_apply,
    g.toNondegenerateMetric.inverse_apply,
    ← g.toNondegenerateMetric_apply x (g.toNondegenerateMetric.sharp x (hDual a x u)) w,
    g.toNondegenerateMetric.apply_sharp_apply]
  rfl

/-- Self-adjointness of `shapeOperator` with respect to `g` when `hDual a` is symmetric. -/
theorem inner_shapeOperator_symm
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {r : ℕ} (hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsym : ∀ a x u w, hDual a x u w = hDual a x w u)
    (a : Fin r) (x : M) (u w : TangentSpace I x) :
    g.inner x u (shapeOperator g hDual a x w) = g.inner x (shapeOperator g hDual a x u) w := by
  rw [g.symm x u _, inner_shapeOperator, inner_shapeOperator, hsym]

/-- Smoothness of `shapeOperator` when `hDual` is smooth on a Hausdorff manifold. -/
theorem contMDiff_shapeOperator [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {r : ℕ} {hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (a : Fin r) :
    ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (shapeOperator g hDual a x)) := by
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro X hX
  have hcomp : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (hDual a x (X x))) :=
    (hhDual a).clm_bundle_apply (by simpa using hX)
  simpa only [shapeOperator, ContinuousLinearMap.comp_apply,
    g.toNondegenerateMetric.inverse_apply] using
    g.toNondegenerateMetric.contMDiff_sharp le_rfl hcomp

private def directSumOneForm
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) :
    DirectSumBundle I M r x →L[ℝ] TangentSpace I x →L[ℝ] DirectSumBundle I M r x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun s₀ v ↦
      (∑ b, s₀.2 b • shapeOperator g hDual b x v,
        WithLp.toLp 2 (fun a ↦ ∑ b, τ a b x v * s₀.2 b - h a x v s₀.1)))
    (fun s₁ s₂ v ↦ by
      ext
      · simp [add_smul, Finset.sum_add_distrib]
      · dsimp only
        simp only [Prod.snd_add, PiLp.add_apply, Prod.fst_add, map_add, mul_add,
          Finset.sum_add_distrib]
        ring)
    (fun c s₀ v ↦ by
      ext
      · simp [mul_smul, Finset.smul_sum]
      · dsimp only
        simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, Prod.smul_fst, map_smul,
          mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun b _ ↦ by ring)
    (fun s₀ v₁ v₂ ↦ by
      ext
      · simp [map_add, smul_add, Finset.sum_add_distrib]
      · dsimp only
        simp only [Prod.snd_add, PiLp.add_apply, map_add, add_apply, add_mul,
          Finset.sum_add_distrib]
        ring)
    (fun c s₀ v ↦ by
      ext
      · simp [map_smul, smul_comm c, Finset.smul_sum]
      · dsimp only
        simp only [Prod.smul_snd, PiLp.smul_apply, map_smul, smul_apply, smul_eq_mul,
          mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun b _ ↦ by ring)

private def directSumDualOneForm
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) :
    DirectSumBundle I M r x →L[ℝ] TangentSpace I x →L[ℝ] DirectSumBundle I M r x :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun s₀ v ↦
      (∑ b, s₀.2 b • shapeOperator g h b x v,
        WithLp.toLp 2 (fun a ↦ -(∑ b, τ b a x v * s₀.2 b) - hDual a x v s₀.1)))
    (fun s₁ s₂ v ↦ by
      ext
      · simp [add_smul, Finset.sum_add_distrib]
      · dsimp only
        simp only [Prod.snd_add, PiLp.add_apply, Prod.fst_add, map_add, mul_add,
          Finset.sum_add_distrib]
        ring)
    (fun c s₀ v ↦ by
      ext
      · simp [mul_smul, Finset.smul_sum]
      · dsimp only
        simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, Prod.smul_fst, map_smul,
          mul_sub, mul_neg, Finset.mul_sum]
        congr 1
        congr 1
        exact Finset.sum_congr rfl fun b _ ↦ by ring)
    (fun s₀ v₁ v₂ ↦ by
      ext
      · simp [map_add, smul_add, Finset.sum_add_distrib]
      · dsimp only
        simp only [Prod.snd_add, PiLp.add_apply, map_add, add_apply, add_mul,
          Finset.sum_add_distrib]
        ring)
    (fun c s₀ v ↦ by
      ext
      · simp [map_smul, smul_comm c, Finset.smul_sum]
      · dsimp only
        simp only [Prod.smul_snd, PiLp.smul_apply, map_smul, smul_apply, smul_eq_mul,
          mul_sub, mul_neg, Finset.mul_sum]
        congr 1
        congr 1
        exact Finset.sum_congr rfl fun b _ ↦ by ring)

/-- The direct-sum bundle connection `\boldsymbol{∇}` on `E = TM ⊕ ℝ^r` (`(3.1)`). -/
def directSumConnection
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    CovariantDerivative I (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r) :=
  (bundleProdCovariantDerivative cov
    (CovariantDerivative.trivial (I := I) (M := M) (EuclideanSpace ℝ (Fin r)))).addOneForm
      (directSumOneForm g h hDual τ)

/-- The conjugate direct-sum bundle connection `\boldsymbol{∇}^*` on `E = TM ⊕ ℝ^r`
(`(3.1)`). -/
def directSumDualConnection
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    CovariantDerivative I (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r) :=
  (bundleProdCovariantDerivative (g.toNondegenerateMetric.conjugateConnection cov)
    (CovariantDerivative.trivial (I := I) (M := M) (EuclideanSpace ℝ (Fin r)))).addOneForm
      (directSumDualOneForm g h hDual τ)

/-- Tangent component of the direct-sum connection `\boldsymbol{∇}` (`(3.1)`). -/
@[simp]
theorem directSumConnection_apply_fst
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (s : Π x : M, DirectSumBundle I M r x) (x : M) (v : TangentSpace I x) :
    (directSumConnection g cov h hDual τ s x v).1 =
      cov (fun y ↦ (s y).1) x v + ∑ b, (s x).2 b • shapeOperator g hDual b x v := by
  simp only [directSumConnection, CovariantDerivative.addOneForm_apply,
    add_apply, bundleProdCovariantDerivative_apply]
  rfl

/-- Normal component of the direct-sum connection `\boldsymbol{∇}` (`(3.1)`). -/
@[simp]
theorem directSumConnection_apply_snd
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (s : Π x : M, DirectSumBundle I M r x) (x : M) (v : TangentSpace I x) (a : Fin r) :
    (directSumConnection g cov h hDual τ s x v).2 a =
      mvfderiv I (fun y ↦ (s y).2) x v a + ∑ b, τ a b x v * (s x).2 b - h a x v (s x).1 := by
  simp only [directSumConnection, CovariantDerivative.addOneForm_apply,
    add_apply, bundleProdCovariantDerivative_apply,
    CovariantDerivative.trivial_apply]
  change mvfderiv I (fun y ↦ (s y).2) x v a + (∑ b, τ a b x v * (s x).2 b - h a x v (s x).1) = _
  ring

/-- Tangent component of the conjugate direct-sum connection `\boldsymbol{∇}^*`
(`(3.1)`). -/
@[simp]
theorem directSumDualConnection_apply_fst
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (s : Π x : M, DirectSumBundle I M r x) (x : M) (v : TangentSpace I x) :
    (directSumDualConnection g cov h hDual τ s x v).1 =
      g.toNondegenerateMetric.conjugateConnection cov (fun y ↦ (s y).1) x v +
        ∑ b, (s x).2 b • shapeOperator g h b x v := by
  simp only [directSumDualConnection, CovariantDerivative.addOneForm_apply,
    add_apply, bundleProdCovariantDerivative_apply]
  rfl

/-- Normal component of the conjugate direct-sum connection `\boldsymbol{∇}^*`
(`(3.1)`). -/
@[simp]
theorem directSumDualConnection_apply_snd
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (s : Π x : M, DirectSumBundle I M r x) (x : M) (v : TangentSpace I x) (a : Fin r) :
    (directSumDualConnection g cov h hDual τ s x v).2 a =
      mvfderiv I (fun y ↦ (s y).2) x v a - ∑ b, τ b a x v * (s x).2 b - hDual a x v (s x).1 := by
  simp only [directSumDualConnection, CovariantDerivative.addOneForm_apply,
    add_apply, bundleProdCovariantDerivative_apply,
    CovariantDerivative.trivial_apply]
  change mvfderiv I (fun y ↦ (s y).2) x v a + (-(∑ b, τ b a x v * (s x).2 b) -
      hDual a x v (s x).1) = _
  ring

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
private lemma contMDiff_toLp {r : ℕ} {f : Fin r → M → ℝ}
    (hf : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f a)) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
      (fun x ↦ WithLp.toLp 2 (fun a ↦ f a x)) := by
  have heq : (fun x ↦ WithLp.toLp 2 (fun a ↦ f a x)) =
      fun x ↦ ∑ a : Fin r, f a x • EuclideanSpace.single a (1 : ℝ) := by
    funext x
    ext b
    simp [Pi.single_apply]
  rw [heq]
  exact ContMDiff.sum fun a _ ↦ (hf a).smul contMDiff_const

omit [FiniteDimensional ℝ EM] in
private lemma contMDiffCovariantDerivative_addOneForm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (A : Π x : M, V x →L[ℝ] TangentSpace I x →L[ℝ] V x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] EM →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] EM →L[ℝ] F)
        (E := fun y : M ↦ V y →L[ℝ] TangentSpace I y →L[ℝ] V y) x (A x))) :
    ContMDiffCovariantDerivative (cov.addOneForm A) ∞ where
  contMDiff.contMDiff {s} hs := by
    rw [contMDiffOn_univ] at hs ⊢
    have hcov : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] F)) ∞
        (fun x ↦ TotalSpace.mk' (EM →L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] V y) x (cov s x)) :=
      contMDiffOn_univ.mp <| (ContMDiffCovariantDerivative.contMDiff (cov := cov)).contMDiff
        (contMDiffOn_univ.mpr (by simpa using hs))
    have hAs : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] F)) ∞
        (fun x ↦ TotalSpace.mk' (EM →L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] V y) x (A x (s x))) :=
      hA.clm_bundle_apply (by simpa using hs)
    exact (hcov.add_section hAs).congr fun x ↦ by
      simp only [CovariantDerivative.addOneForm_apply, Pi.add_apply]

/-- Smoothness of `directSumConnection` on a Hausdorff manifold when `h, hDual, τ` are smooth. -/
theorem contMDiffCovariantDerivative_directSumConnection [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x))) :
    ContMDiffCovariantDerivative (directSumConnection g cov h hDual τ) ∞ := by
  refine contMDiffCovariantDerivative_addOneForm _ (directSumOneForm g h hDual τ) ?_
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro s hs
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro X hX
  have hs1 : CMDiff ∞ (T% (fun y ↦ (s y).1)) := fun y ↦
    (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).1
  have hs2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
      (fun y ↦ ((s y).2 : EuclideanSpace ℝ (Fin r))) := fun y ↦ by
    have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp
      (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).2).2
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using h2
  have hS (b : Fin r) : ContMDiff I (I.prod 𝓘(ℝ, EM)) ∞
      (fun y ↦ TotalSpace.mk' EM (E := TangentSpace I) y (shapeOperator g hDual b y (X y))) :=
    (contMDiff_shapeOperator g hhDual b).clm_bundle_apply (by simpa using hX)
  have hfst : ContMDiff I (I.prod 𝓘(ℝ, EM)) ∞
      (fun y ↦ TotalSpace.mk' EM (E := TangentSpace I) y
        ((directSumOneForm g h hDual τ y (s y) (X y)).1)) := by
    refine (ContMDiff.sum_section (s := Finset.univ)
      (t := fun b y ↦ (s y).2 b • shapeOperator g hDual b y (X y)) fun b _ ↦ ?_).congr
      fun y ↦ rfl
    have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (s y).2 b) :=
      (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contMDiff.comp hs2
    exact hb.smul_section (hS b)
  have hsnd : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin r))
        (E := Bundle.Trivial M (EuclideanSpace ℝ (Fin r))) y
        ((directSumOneForm g h hDual τ y (s y) (X y)).2)) := by
    refine fun y ↦ (Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩)
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    refine (contMDiff_toLp (r := r) fun a ↦ ?_) y
    have ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ h a y (X y) (s y).1) := fun z ↦ by
      have hp := (Bundle.contMDiffAt_totalSpace_iff.mp
        ((((hh a).clm_bundle_apply (by simpa using hX)).clm_bundle_apply
          (by simpa using hs1)) z)).2
      simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hp
    have hτsum : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∑ b, τ a b y (X y) * (s y).2 b) := by
      refine ContMDiff.sum fun b _ ↦ ?_
      have hτb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ τ a b y (X y)) := fun z ↦ by
        have hp := (Bundle.contMDiffAt_totalSpace_iff.mp
          (((hτ a b).clm_bundle_apply (by simpa using hX)) z)).2
        simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.trivialization_apply] using hp
      have hsb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (s y).2 b) :=
        (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contMDiff.comp hs2
      exact hτb.mul hsb
    exact hτsum.sub ha
  exact fun y ↦ Bundle.contMDiffAt_totalSpace_prod_iff.mpr ⟨hfst y, hsnd y⟩

/-- Smoothness of `directSumDualConnection` on a Hausdorff manifold when `h, hDual, τ` are
smooth. -/
theorem contMDiffCovariantDerivative_directSumDualConnection [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x))) :
    ContMDiffCovariantDerivative (directSumDualConnection g cov h hDual τ) ∞ := by
  refine contMDiffCovariantDerivative_addOneForm _ (directSumDualOneForm g h hDual τ) ?_
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro s hs
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro X hX
  have hs1 : CMDiff ∞ (T% (fun y ↦ (s y).1)) := fun y ↦
    (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).1
  have hs2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
      (fun y ↦ ((s y).2 : EuclideanSpace ℝ (Fin r))) := fun y ↦ by
    have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp
      (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).2).2
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using h2
  have hS (b : Fin r) : ContMDiff I (I.prod 𝓘(ℝ, EM)) ∞
      (fun y ↦ TotalSpace.mk' EM (E := TangentSpace I) y (shapeOperator g h b y (X y))) :=
    (contMDiff_shapeOperator g hh b).clm_bundle_apply (by simpa using hX)
  have hfst : ContMDiff I (I.prod 𝓘(ℝ, EM)) ∞
      (fun y ↦ TotalSpace.mk' EM (E := TangentSpace I) y
        ((directSumDualOneForm g h hDual τ y (s y) (X y)).1)) := by
    refine (ContMDiff.sum_section (s := Finset.univ)
      (t := fun b y ↦ (s y).2 b • shapeOperator g h b y (X y)) fun b _ ↦ ?_).congr
      fun y ↦ rfl
    have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (s y).2 b) :=
      (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contMDiff.comp hs2
    exact hb.smul_section (hS b)
  have hsnd : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin r))
        (E := Bundle.Trivial M (EuclideanSpace ℝ (Fin r))) y
        ((directSumDualOneForm g h hDual τ y (s y) (X y)).2)) := by
    refine fun y ↦ (Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩)
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    refine (contMDiff_toLp (r := r) fun a ↦ ?_) y
    have ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ hDual a y (X y) (s y).1) := fun z ↦ by
      have hp := (Bundle.contMDiffAt_totalSpace_iff.mp
        ((((hhDual a).clm_bundle_apply (by simpa using hX)).clm_bundle_apply
          (by simpa using hs1)) z)).2
      simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hp
    have hτsum : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∑ b, τ b a y (X y) * (s y).2 b) := by
      refine ContMDiff.sum fun b _ ↦ ?_
      have hτb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ τ b a y (X y)) := fun z ↦ by
        have hp := (Bundle.contMDiffAt_totalSpace_iff.mp
          (((hτ b a).clm_bundle_apply (by simpa using hX)) z)).2
        simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.trivialization_apply] using hp
      have hsb : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (s y).2 b) :=
        (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contMDiff.comp hs2
      exact hτb.mul hsb
    exact hτsum.neg.sub ha
  exact fun y ↦ Bundle.contMDiffAt_totalSpace_prod_iff.mpr ⟨hfst y, hsnd y⟩

/-- Metric duality (§3.1) of `directSumConnection` and `directSumDualConnection` with respect to
`directSumMetric` when `h` and `hDual` are symmetric. -/
theorem directSumMetric_conjugate
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u)
    {s₁ s₂ : Π x : M, DirectSumBundle I M r x} {x : M}
    (hs₁ : MDiffAt (fun y : M ↦ (⟨y, s₁ y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x)
    (hs₂ : MDiffAt (fun y : M ↦ (⟨y, s₂ y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ directSumMetric g r y (s₁ y) (s₂ y)) x v =
      directSumMetric g r x (directSumConnection g cov h hDual τ s₁ x v) (s₂ x) +
        directSumMetric g r x (s₁ x) (directSumDualConnection g cov h hDual τ s₂ x v) := by
  let g₁ : M → EuclideanSpace ℝ (Fin r) := fun y ↦ (s₁ y).2
  let g₂ : M → EuclideanSpace ℝ (Fin r) := fun y ↦ (s₂ y).2
  have hs₁1 : MDiffAt (T% (fun y ↦ (s₁ y).1)) x := by
    rw [mdifferentiableAt_section] at hs₁ ⊢
    simp only [FiberBundle.prod_trivializationAt'] at hs₁
    exact (ContinuousLinearMap.fst ℝ EM (EuclideanSpace ℝ (Fin r))).mdifferentiableAt.comp x hs₁
  have hs₁2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) g₁ x := by
    rw [mdifferentiableAt_section] at hs₁
    simp only [FiberBundle.prod_trivializationAt'] at hs₁
    change MDifferentiableAt I 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))
      (fun b ↦ ((trivializationAt EM (TangentSpace I) x ⟨b, (s₁ b).1⟩).2, g₁ b)) x at hs₁
    have hsnd : MDifferentiableAt 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))
        𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin r)))
        ((trivializationAt EM (TangentSpace I) x ⟨x, (s₁ x).1⟩).2, g₁ x) :=
      (ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin r))).hasFDerivAt.differentiableAt
        |>.mdifferentiableAt
    exact hsnd.comp x hs₁
  have hs₂1 : MDiffAt (T% (fun y ↦ (s₂ y).1)) x := by
    rw [mdifferentiableAt_section] at hs₂ ⊢
    simp only [FiberBundle.prod_trivializationAt'] at hs₂
    exact (ContinuousLinearMap.fst ℝ EM (EuclideanSpace ℝ (Fin r))).mdifferentiableAt.comp x hs₂
  have hs₂2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) g₂ x := by
    rw [mdifferentiableAt_section] at hs₂
    simp only [FiberBundle.prod_trivializationAt'] at hs₂
    change MDifferentiableAt I 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))
      (fun b ↦ ((trivializationAt EM (TangentSpace I) x ⟨b, (s₂ b).1⟩).2, g₂ b)) x at hs₂
    have hsnd : MDifferentiableAt 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))
        𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin r)))
        ((trivializationAt EM (TangentSpace I) x ⟨x, (s₂ x).1⟩).2, g₂ x) :=
      (ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin r))).hasFDerivAt.differentiableAt
        |>.mdifferentiableAt
    exact hsnd.comp x hs₂
  have hg12 : MDiffAt (fun y ↦ g.inner y (s₁ y).1 (s₂ y).1) x := by
    simp_rw [← Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact g.toNondegenerateMetric.mdifferentiableAt_apply hs₁1 hs₂1
  have hi12 : MDiffAt (fun y ↦ ⟪g₁ y, g₂ y⟫_ℝ) x := by
    let fInner : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) → ℝ :=
      fun p ↦ ⟪p.1, p.2⟫_ℝ
    have hinner : MDifferentiableAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ℝ) fInner
        (g₁ x, g₂ x) :=
      (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin r))).hasFDerivAt
        (g₁ x, g₂ x) |>.differentiableAt.mdifferentiableAt
    rw [show (fun y ↦ ⟪g₁ y, g₂ y⟫_ℝ) = fInner ∘ fun y ↦ (g₁ y, g₂ y) from rfl]
    exact hinner.comp x (hs₁2.prodMk_space hs₂2)
  have hconj := (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
    g.toNondegenerateMetric cov (g.toNondegenerateMetric.conjugateConnection cov)).mp
    (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov) hs₁1 hs₂1 v
  simp only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at hconj
  have hfun : (fun y ↦ directSumMetric g r y (s₁ y) (s₂ y)) =
      (fun y ↦ g.inner y (s₁ y).1 (s₂ y).1) + fun y ↦ ⟪g₁ y, g₂ y⟫_ℝ :=
    funext fun y ↦ rfl
  rw [hfun, mvfderiv_add hg12 hi12, add_apply, hconj,
    TauCeti.mvfderiv_inner_apply hs₁2 hs₂2 v]
  have hswap_S (b : Fin r) : g.inner x (s₁ x).1 (shapeOperator g h b x v) = h b x v (s₁ x).1 := by
    rw [g.symm, inner_shapeOperator]
  simp only [directSumMetric_apply, directSumConnection_apply_fst,
    directSumDualConnection_apply_fst, map_add, add_apply, map_sum,
    FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul,
    inner_shapeOperator, hswap_S]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    directSumConnection_apply_snd, directSumDualConnection_apply_snd, g₁, g₂]
  have hswap_h : ∑ b, (s₁ x).2 b * hDual b x v (s₂ x).1 =
      ∑ a, (s₁ x).2 a * hDual a x (s₂ x).1 v :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hhDual_sym]
  have hswap_h' : ∑ a, hDual a x v (s₂ x).1 * (s₁ x).2 a =
      ∑ a, (s₁ x).2 a * hDual a x (s₂ x).1 v :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hhDual_sym, mul_comm]
  have hswap_h1 : ∑ b, (s₂ x).2 b * h b x v (s₁ x).1 =
      ∑ a, (s₂ x).2 a * h a x (s₁ x).1 v :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hh_sym]
  have hswap_τ : ∑ a, (s₂ x).2 a * ∑ b, τ a b x v * (s₁ x).2 b =
      ∑ a, (∑ b, τ b a x v * (s₂ x).2 b) * (s₁ x).2 a := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simp only [sub_mul, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hswap_h, hswap_h', hswap_h1, hswap_τ, hh_sym, hhDual_sym]
  ring

/-- Covariant derivative of a `1`-form `α` with respect to `cov`, evaluated as `(∇_u α)(v)`. -/
def covDerivOneForm
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  (cov.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ) α x u) v

/-- Covariant derivative of a tangent-bundle endomorphism field `S` with respect to `cov`,
evaluated as `(∇_u S)(v)`. -/
def covDerivEnd
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  (cov.hom cov S x u) v

/-- Evaluation formula for `covDerivOneForm` on differentiable `α` and differentiable field `Y`. -/
theorem covDerivOneForm_apply
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} {Y : Π x : M, TangentSpace I x} {x : M}
    (hα : MDiffAt (fun y ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x)
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    covDerivOneForm cov α x u (Y x) =
      mvfderiv I (fun y ↦ α y (Y y)) x u - α x (cov Y x u) := by
  rw [covDerivOneForm, CovariantDerivative.hom_apply cov
    (CovariantDerivative.trivial (I := I) (M := M) ℝ) hα hY u,
    CovariantDerivative.trivial_apply]

/-- Evaluation formula for `covDerivEnd` on differentiable `S` and differentiable field `Y`. -/
theorem covDerivEnd_apply
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Y : Π x : M, TangentSpace I x} {x : M}
    (hS : MDiffAt (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EM)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) x)
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    covDerivEnd cov S x u (Y x) = cov (fun y ↦ S y (Y y)) x u - S x (cov Y x u) := by
  rw [covDerivEnd, CovariantDerivative.hom_apply cov cov hS hY u]

/-- The **Gauss–Codazzi–Ricci equations** `(3.3)` (§3.1) for a statistical structure
`(g, cov)` and extrinsic tensors `(h, hDual, τ)` of rank `r`. -/
def IsGaussCodazziRicci [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  (∀ (x : M) (u v z w : TangentSpace I x),
    g.inner x (cov.curvatureTensor x u v z) w =
      ∑ a : Fin r, (hDual a x u w * h a x v z - hDual a x v w * h a x u z)) ∧
  (∀ (a : Fin r) (x : M) (u v z : TangentSpace I x),
    cov.derivBilinearTensor (h a) x v z u - cov.derivBilinearTensor (h a) x u z v +
      ∑ b : Fin r, (τ a b x u * h b x v z - τ a b x v * h b x u z) = 0) ∧
  (∀ (a : Fin r) (x : M) (u v : TangentSpace I x),
    covDerivEnd cov (shapeOperator g hDual a) x u v -
      covDerivEnd cov (shapeOperator g hDual a) x v u +
      ∑ b : Fin r, (τ b a x v • shapeOperator g hDual b x u -
        τ b a x u • shapeOperator g hDual b x v) = 0) ∧
  (∀ (a b : Fin r) (x : M) (u v : TangentSpace I x),
    covDerivOneForm cov (τ a b) x u v - covDerivOneForm cov (τ a b) x v u +
      ∑ c : Fin r, (τ a c x u * τ c b x v - τ a c x v * τ c b x u) -
      (h a x u (shapeOperator g hDual b x v) - h a x v (shapeOperator g hDual b x u)) = 0)

/-- Definitional characterization of `IsGaussCodazziRicci`. -/
theorem isGaussCodazziRicci_def [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsGaussCodazziRicci g cov h hDual τ ↔
      (∀ (x : M) (u v z w : TangentSpace I x),
        g.inner x (cov.curvatureTensor x u v z) w =
          ∑ a : Fin r, (hDual a x u w * h a x v z - hDual a x v w * h a x u z)) ∧
      (∀ (a : Fin r) (x : M) (u v z : TangentSpace I x),
        cov.derivBilinearTensor (h a) x v z u - cov.derivBilinearTensor (h a) x u z v +
          ∑ b : Fin r, (τ a b x u * h b x v z - τ a b x v * h b x u z) = 0) ∧
      (∀ (a : Fin r) (x : M) (u v : TangentSpace I x),
        covDerivEnd cov (shapeOperator g hDual a) x u v -
          covDerivEnd cov (shapeOperator g hDual a) x v u +
          ∑ b : Fin r, (τ b a x v • shapeOperator g hDual b x u -
            τ b a x u • shapeOperator g hDual b x v) = 0) ∧
      (∀ (a b : Fin r) (x : M) (u v : TangentSpace I x),
        covDerivOneForm cov (τ a b) x u v - covDerivOneForm cov (τ a b) x v u +
          ∑ c : Fin r, (τ a c x u * τ c b x v - τ a c x v * τ c b x u) -
          (h a x u (shapeOperator g hDual b x v) - h a x v (shapeOperator g hDual b x u)) = 0) :=
  Iff.rfl

end DirectSumBundleDefs

end Papers.arxiv_2103_10102
