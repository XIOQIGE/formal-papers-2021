module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge Field
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.FrameKoszul
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# $7$-Dimensional $2$-Step Heisenberg Manifold `Heis7`

Constructs the smooth curved $7$-dimensional $2$-step nilpotent Heisenberg manifold `Heis7`
under standard Lean axioms to provide a genuine curved Riemannian counterexample for Section 2
(`main.tex` L458–510) of Hu–Zong (`arXiv:2102.05578v1`):

- `Heis7`: `ℝ⁷` realized as the full open subset `Set.univ : Opens (EuclideanSpace ℝ (Fin 7))`
  equipped with the left-invariant Riemannian metric `heisMetric` induced by the global smooth
  orthonormal coframe `E⁰ = dx⁰ - x₁ dx² - x₅ dx⁶`, `Eᵏ = dxᵏ` (`1 ≤ k ≤ 6`) and dual frame
  `E₀ = ∂₀`, `E₁ = ∂₁`, `E₂ = ∂₂ + x₁ ∂₀`, `E₃ = ∂₃`, `E₄ = ∂₄`, `E₅ = ∂₅`, `E₆ = ∂₆ + x₅ ∂₀`.
- Exact Lie brackets (`inner_mlieBracket_heisFrame`, `mlieBracket_heisFrame`):
  `[E₁, E₂] = E₀`, `[E₅, E₆] = E₀`, and all other non-antisymmetric brackets vanish.
- The structure constants `heisBracketZ` satisfy all $7$ component equations of the repaired
  anti-self-dual $U(1)$-instanton bracket system (`main.tex` `\eqref{yu}`–`\eqref{yui}`) for every
  `s : Fin 7` (`heisBracketZ_satisfies_repaired_eqs`).
- Exact Levi-Civita connection (`inner_leviCivita_heisFrame`, `leviCivita_heisFrame_eq_sum`) via
  the orthonormal-frame Koszul formula.
- Non-vanishing Ricci curvature (`ricciTensor_heis7_E0_E0`, `ricciTensor_heis7_ne_zero`):
  `Ric(E₀, E₀) = 1 ≠ 0` at every `x : Heis7` (in `TauCeti`'s Ricci sign convention
  `Ric(u, v) = ∑_a ⟪e_a, R(e_a, u) v⟫`).
- Obstruction to parallel $G_2$-structures (`not_exists_isParallelG2_heis7`): by Bonan's theorem
  (`ricciTensor_eq_zero_of_isParallelG2`), `Heis7` admits no parallel $G_2$-structure for any
  orientation `o` and smooth $3$-form `φ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti SpecialHolonomy Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

private lemma stdBasis7_ofLp_heis (m n : Fin 7) :
    (stdBasis7 m).ofLp n = if n = m then 1 else 0 := by
  rw [stdBasis7_def]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private lemma inner_stdBasis7_left_heis (k : Fin 7) (v : V₇) :
    inner ℝ (stdBasis7 k) v = v.ofLp k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp [stdBasis7_ofLp_heis]

section Heisenberg7

/-- Matrix unit continuous linear map `v ↦ vⱼ • eᵢ` on `EuclideanSpace ℝ (Fin 7)`. -/
private def heisBasisMat7 (i j : Fin 7) : V₇ →L[ℝ] V₇ :=
  (EuclideanSpace.proj j).smulRight (stdBasis7 i)

@[simp]
private lemma heisBasisMat7_apply_ofLp (i j k : Fin 7) (v : V₇) :
    (heisBasisMat7 i j v).ofLp k = if k = i then v.ofLp j else 0 := by
  simp [heisBasisMat7, stdBasis7_def, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-- Full ambient open set `Set.univ ⊂ V₇` underlying `Heis7`. -/
def heisOpens : Opens V₇ :=
  ⟨Set.univ, isOpen_univ⟩

/-- Smooth $7$-manifold underlying the $7$-dimensional $2$-step Heisenberg group. -/
@[expose] def Heis7 : Type := heisOpens

instance instTopologicalSpaceHeis7 : TopologicalSpace Heis7 :=
  (inferInstance : TopologicalSpace heisOpens)

instance instT2SpaceHeis7 : T2Space Heis7 :=
  (inferInstance : T2Space heisOpens)

instance instChartedSpaceHeis7 : ChartedSpace V₇ Heis7 :=
  (inferInstance : ChartedSpace V₇ heisOpens)

instance instIsManifoldHeis7 : IsManifold 𝓘(ℝ, V₇) ∞ Heis7 :=
  (inferInstance : IsManifold 𝓘(ℝ, V₇) ∞ heisOpens)

/-- Underlying coordinate vector in `EuclideanSpace ℝ (Fin 7)` of a point in `Heis7`. -/
@[expose] def Heis7.val (x : Heis7) : V₇ := x.1

/-- Origin basepoint `0 ∈ Heis7`. -/
@[expose] def heisOrigin : Heis7 := ⟨0, by simp [heisOpens]⟩

instance instZeroHeis7 : Zero Heis7 := ⟨heisOrigin⟩

@[simp]
theorem heis7_val_zero : Heis7.val (0 : Heis7) = 0 := rfl

theorem contMDiff_heis7_val : ContMDiff 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) ∞ Heis7.val :=
  contMDiff_subtype_val (U := heisOpens)

/-- Global polynomial coframe map on `V₇` for the $7$-dimensional $2$-step Heisenberg group:
`E⁰ = dx⁰ - y₁ dx² - y₅ dx⁶` and `Eᵏ = dxᵏ` for `k ≥ 1`. -/
def heisCoframeCLM (y : V₇) : V₇ →L[ℝ] V₇ :=
  ContinuousLinearMap.id ℝ V₇ - y.ofLp 1 • heisBasisMat7 0 2 - y.ofLp 5 • heisBasisMat7 0 6

/-- Global polynomial frame map on `V₇` inverse to `heisCoframeCLM`:
`E₀ = ∂₀`, `E₁ = ∂₁`, `E₂ = ∂₂ + y₁ ∂₀`, `E₃ = ∂₃`, `E₄ = ∂₄`, `E₅ = ∂₅`, `E₆ = ∂₆ + y₅ ∂₀`. -/
def heisFrameCLM (y : V₇) : V₇ →L[ℝ] V₇ :=
  ContinuousLinearMap.id ℝ V₇ + y.ofLp 1 • heisBasisMat7 0 2 + y.ofLp 5 • heisBasisMat7 0 6

theorem heisCoframeCLM_heisFrameCLM (y u : V₇) :
    heisCoframeCLM y (heisFrameCLM y u) = u := by
  ext k
  fin_cases k <;>
    simp [heisCoframeCLM, heisFrameCLM, heisBasisMat7_apply_ofLp]
  ring

theorem heisFrameCLM_heisCoframeCLM (y v : V₇) :
    heisFrameCLM y (heisCoframeCLM y v) = v := by
  ext k
  fin_cases k <;>
    simp [heisCoframeCLM, heisFrameCLM, heisBasisMat7_apply_ofLp]
  ring

private lemma contDiff_heisCoframeCLM : ContDiff ℝ ∞ heisCoframeCLM := by
  have hc1 : ContDiff ℝ ∞ (fun z : V₇ ↦ z.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 7) : V₇ →L[ℝ] ℝ).contDiff
  have hc5 : ContDiff ℝ ∞ (fun z : V₇ ↦ z.ofLp 5) :=
    (EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ).contDiff
  unfold heisCoframeCLM
  exact (contDiff_const.sub (hc1.smul contDiff_const)).sub (hc5.smul contDiff_const)

private lemma contDiff_heisFrameCLM : ContDiff ℝ ∞ heisFrameCLM := by
  have hc1 : ContDiff ℝ ∞ (fun z : V₇ ↦ z.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 7) : V₇ →L[ℝ] ℝ).contDiff
  have hc5 : ContDiff ℝ ∞ (fun z : V₇ ↦ z.ofLp 5) :=
    (EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ).contDiff
  unfold heisFrameCLM
  exact (contDiff_const.add (hc1.smul contDiff_const)).add (hc5.smul contDiff_const)

private def heisBilinRaw (y : V₇) : V₇ →L[ℝ] V₇ →L[ℝ] ℝ :=
  ∑ i : Fin 7,
    ((EuclideanSpace.proj i).comp (heisCoframeCLM y)).smulRight
      ((EuclideanSpace.proj i).comp (heisCoframeCLM y))

private lemma heisBilinRaw_apply (y v w : V₇) :
    heisBilinRaw y v w = inner ℝ (heisCoframeCLM y v) (heisCoframeCLM y w) := by
  simp only [heisBilinRaw, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, mul_comm]
  rfl

private lemma contDiff_heisBilinRaw : ContDiff ℝ ∞ heisBilinRaw := by
  unfold heisBilinRaw
  refine ContDiff.sum fun i _ ↦ ?_
  have hi : ContDiff ℝ ∞ (fun z : V₇ ↦ (EuclideanSpace.proj i).comp (heisCoframeCLM z)) :=
    ((ContinuousLinearMap.compL ℝ V₇ V₇ ℝ (EuclideanSpace.proj i)).contDiff
      (𝕜 := ℝ) (n := ∞)).comp contDiff_heisCoframeCLM
  exact hi.smulRight hi

private lemma trivializationAt_symm_heis (x y : V₇) (v : V₇) :
    (trivializationAt V₇ (TangentSpace 𝓘(ℝ, V₇) : V₇ → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, V₇) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, V₇)) (by simp)

private def heisBilinAmb (y : V₇) :
    TangentSpace 𝓘(ℝ, V₇) y →L[ℝ] TangentSpace 𝓘(ℝ, V₇) y →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel 𝓘(ℝ, V₇) y
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (heisBilinRaw y)

private lemma contMDiff_heisBilinOpens (x : heisOpens) :
    ContMDiffAt 𝓘(ℝ, V₇) (𝓘(ℝ, V₇).prod 𝓘(ℝ, V₇ →L[ℝ] V₇ →L[ℝ] ℝ)) ∞
      (fun z : heisOpens ↦ TotalSpace.mk' (V₇ →L[ℝ] V₇ →L[ℝ] ℝ) z
        (TauCeti.Manifold.restrictOpenTangentSpaceBilinear heisBilinAmb heisOpens z)) x := by
  have hbAmb : ContMDiffAt 𝓘(ℝ, V₇) (𝓘(ℝ, V₇).prod 𝓘(ℝ, V₇ →L[ℝ] V₇ →L[ℝ] ℝ)) ∞
      (fun y : V₇ ↦ TotalSpace.mk' (V₇ →L[ℝ] V₇ →L[ℝ] ℝ) y (heisBilinAmb y)) x.1 := by
    rw [contMDiffAt_section_iff]
    convert contDiff_heisBilinRaw.contDiffAt.contMDiffAt using 1
    ext y v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [heisBilinAmb, Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      trivializationAt_symm_heis, ContinuousLinearEquiv.arrowCongr_apply]
  exact TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear (U := heisOpens) hbAmb

private def heisBilinSectionOpens :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, V₇) V₇
      (fun x : heisOpens ↦ TangentSpace 𝓘(ℝ, V₇) x) ℝ ∞ :=
  ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear heisBilinAmb heisOpens,
    contMDiff_heisBilinOpens⟩

private lemma mem_posDef_heisBilinSectionOpens :
    heisBilinSectionOpens ∈
      TauCeti.Manifold.positiveDefiniteBilinearSections 𝓘(ℝ, V₇) ∞ V₇
        (fun x : heisOpens ↦ TangentSpace 𝓘(ℝ, V₇) x) := by
  rw [TauCeti.Manifold.mem_positiveDefiniteBilinearSections,
    TauCeti.Manifold.mem_symmetricBilinearSections]
  refine ⟨fun x v w ↦ ?_, fun x v hv ↦ ?_⟩
  · change TauCeti.Manifold.restrictOpenTangentSpaceBilinear heisBilinAmb heisOpens x v w =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear heisBilinAmb heisOpens x w v
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    simp only [heisBilinAmb, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply, heisBilinRaw_apply,
      real_inner_comm]
  · change 0 < TauCeti.Manifold.restrictOpenTangentSpaceBilinear heisBilinAmb heisOpens x v v
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    simp only [heisBilinAmb, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply, heisBilinRaw_apply,
      real_inner_self_pos]
    intro h0
    apply hv
    have hinj := congrArg (heisFrameCLM x.1) h0
    rw [map_zero, heisFrameCLM_heisCoframeCLM,
      ← map_zero (tangentSpaceCastModel 𝓘(ℝ, V₇) x.1),
      ← map_zero (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V₇)) x)] at hinj
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V₇)) x).injective
      ((tangentSpaceCastModel 𝓘(ℝ, V₇) x.1).injective hinj)

private def heisMetricOpens :
    ContMDiffRiemannianMetric 𝓘(ℝ, V₇) ∞ V₇ (fun x : heisOpens ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    heisBilinSectionOpens mem_posDef_heisBilinSectionOpens

/-- Smooth left-invariant Riemannian metric on `Heis7` making `{heisFrame i}` orthonormal. -/
def heisMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, V₇) ∞ V₇ (fun x : Heis7 ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  heisMetricOpens

instance instRiemannianBundleHeis7 :
    RiemannianBundle (fun x : Heis7 ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  ⟨heisMetric.toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundleHeis7 :
    IsContMDiffRiemannianBundle 𝓘(ℝ, V₇) ∞ V₇ (fun x : Heis7 ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  Bundle.instIsContMDiffRiemannianBundle heisMetric

instance instIsContinuousRiemannianBundleHeis7 :
    IsContinuousRiemannianBundle V₇ (fun x : Heis7 ↦ TangentSpace 𝓘(ℝ, V₇) x) :=
  Bundle.instIsContinuousRiemannianBundle heisMetric.toContinuousRiemannianMetric

/-- Unfolding formula for the left-invariant Riemannian inner product on `Heis7`. -/
theorem heis_inner_def (x : Heis7) (v w : TangentSpace 𝓘(ℝ, V₇) x) :
    inner ℝ v w =
      inner ℝ (heisCoframeCLM (Heis7.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x v))
        (heisCoframeCLM (Heis7.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x w)) := by
  let x' : heisOpens := x
  let v' : TangentSpace 𝓘(ℝ, V₇) x' := v
  let w' : TangentSpace 𝓘(ℝ, V₇) x' := w
  change heisMetricOpens.inner x' v' w' = _
  rw [heisMetricOpens.eq_def,
    Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear heisBilinAmb heisOpens x' v' w' = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  dsimp only [heisBilinAmb]
  rw [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply, heisBilinRaw_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- Pointwise linear isometry equivalence `TangentSpace 𝓘(ℝ, V₇) x ≃ₗᵢ[ℝ] V₇` induced by the
Heisenberg coframe at `x : Heis7`. -/
def heisCoframeIso (x : Heis7) : TangentSpace 𝓘(ℝ, V₇) x ≃ₗᵢ[ℝ] V₇ where
  toFun v := heisCoframeCLM (Heis7.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x v)
  invFun u := (tangentSpaceCastModel 𝓘(ℝ, V₇) x).symm (heisFrameCLM (Heis7.val x) u)
  left_inv v := by
    simp only [heisFrameCLM_heisCoframeCLM, ContinuousLinearEquiv.symm_apply_apply]
  right_inv u := by
    simp only [ContinuousLinearEquiv.apply_symm_apply, heisCoframeCLM_heisFrameCLM]
  map_add' u v := by simp
  map_smul' c v := by simp
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, heis_inner_def]
    rfl

@[simp]
theorem heisCoframeIso_apply (x : Heis7) (v : TangentSpace 𝓘(ℝ, V₇) x) :
    heisCoframeIso x v = heisCoframeCLM (Heis7.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x v) := by
  rw [heisCoframeIso.eq_def]
  rfl

/-- Global smooth orthonormal frame fields `E₀, …, E₆` on `Heis7`. -/
def heisFrame (i : Fin 7) (x : Heis7) : TangentSpace 𝓘(ℝ, V₇) x :=
  (heisCoframeIso x).symm (stdBasis7 i)

theorem heisFrame_def (i : Fin 7) (x : Heis7) :
    heisFrame i x =
      (tangentSpaceCastModel 𝓘(ℝ, V₇) x).symm (heisFrameCLM (Heis7.val x) (stdBasis7 i)) := by
  rw [heisFrame.eq_def, heisCoframeIso.eq_def]
  rfl

@[simp]
theorem inner_heisFrame (x : Heis7) (i j : Fin 7) :
    inner ℝ (heisFrame i x) (heisFrame j x) = if i = j then 1 else 0 := by
  rw [heisFrame, heisFrame, LinearIsometryEquiv.inner_map_map]
  exact orthonormal_iff_ite.1 stdBasis7.orthonormal i j

private def heisTangentValEquiv (x : Heis7) :
    TangentSpace 𝓘(ℝ, V₇) x ≃L[ℝ] TangentSpace 𝓘(ℝ, V₇) (Heis7.val x) :=
  TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V₇)) (x : heisOpens)

private lemma mfderiv_heis7_val (x : Heis7) :
    mfderiv 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) Heis7.val x =
      (heisTangentValEquiv x).toContinuousLinearMap := by
  rw [heisTangentValEquiv.eq_def]
  exact TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, V₇)) (x : heisOpens)

private lemma heisTangentValEquiv_apply_cast (x : Heis7) (v : TangentSpace 𝓘(ℝ, V₇) x) :
    tangentSpaceCastModel 𝓘(ℝ, V₇) (Heis7.val x) (heisTangentValEquiv x v) =
      tangentSpaceCastModel 𝓘(ℝ, V₇) x v := by
  let x' : heisOpens := x
  rw [heisTangentValEquiv.eq_def]
  change tangentSpaceCastModel 𝓘(ℝ, V₇) x'.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V₇)) x' v) = _
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, V₇)) x' v]
  rfl

private lemma heisTangentValEquiv_symm_apply (x : Heis7) (u : V₇) :
    (heisTangentValEquiv x).symm ((NormedSpace.fromTangentSpace (Heis7.val x)).symm u) =
      (tangentSpaceCastModel 𝓘(ℝ, V₇) x).symm u := by
  rw [heisTangentValEquiv.eq_def]
  exact TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply (I := 𝓘(ℝ, V₇)) (x : heisOpens) _

private lemma mpullback_heisFrameCLM (i : Fin 7) :
    VectorField.mpullback 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) Heis7.val
      (fun y : V₇ ↦ (NormedSpace.fromTangentSpace y).symm (heisFrameCLM y (stdBasis7 i))) =
      heisFrame i := by
  let A : Π y : V₇, TangentSpace 𝓘(ℝ, V₇) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (heisFrameCLM y (stdBasis7 i))
  change VectorField.mpullback 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) Heis7.val A = heisFrame i
  funext x
  rw [VectorField.mpullback_apply, mfderiv_heis7_val x, ContinuousLinearMap.inverse_equiv,
    heisFrame_def]
  exact heisTangentValEquiv_symm_apply x (heisFrameCLM (Heis7.val x) (stdBasis7 i))

/-- Each Heisenberg frame vector field `heisFrame i` is `C^∞` on `Heis7`. -/
theorem contMDiff_heisFrame (i : Fin 7) :
    ContMDiff 𝓘(ℝ, V₇) (𝓘(ℝ, V₇).tangent) ∞
      (fun x : Heis7 ↦ (⟨x, heisFrame i x⟩ : TangentBundle 𝓘(ℝ, V₇) Heis7)) := by
  intro x
  rw [← mpullback_heisFrameCLM i]
  let A : Π y : V₇, TangentSpace 𝓘(ℝ, V₇) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (heisFrameCLM y (stdBasis7 i))
  have hA : CMDiffAt ∞ (T% A) (Heis7.val x) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞)).2
      (contDiff_heisFrameCLM.contDiffAt.clm_apply contDiffAt_const)
  have hinv : (mfderiv 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) Heis7.val x).IsInvertible := by
    rw [mfderiv_heis7_val x]
    exact ContinuousLinearMap.isInvertible_equiv
  exact ContMDiffAt.mpullback_vectorField_preimage hA (contMDiff_heis7_val x) hinv (by simp)

private lemma isInvertible_mfderiv_heis7_val (x : Heis7) :
    (mfderiv 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) Heis7.val x).IsInvertible := by
  rw [mfderiv_heis7_val x]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Standard orientation on `Heis7`, pulled back from the model orientation on `V₇`. -/
def heisOrientation : Manifold.Orientation 𝓘(ℝ, V₇) Heis7 (Fin 7) :=
  (Manifold.Orientation.model stdOrientation7
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).pullback
    (contMDiff_heis7_val.of_le (by simp))
    isInvertible_mfderiv_heis7_val
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])

private lemma det_heisCoframeCLM (x : Heis7) :
    0 < LinearMap.det (heisCoframeCLM (Heis7.val x)).toLinearMap := by
  let b := stdBasis7.toBasis
  rw [← LinearMap.det_toMatrix b]
  let M := LinearMap.toMatrix b b (heisCoframeCLM (Heis7.val x)).toLinearMap
  have hentry (p q : Fin 7) :
      M p q = (heisCoframeCLM (Heis7.val x) (stdBasis7 q)).ofLp p := by
    dsimp [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, stdBasis7.repr_apply_apply,
      inner_stdBasis7_left_heis]
    rfl
  have htri : M.IsUpperTriangular := by
    intro p q hpq
    rw [hentry]
    fin_cases p <;> fin_cases q <;>
      simp only [id_eq, Fin.lt_def] at hpq <;>
      try omega
    all_goals
      simp [heisCoframeCLM, heisBasisMat7_apply_ofLp, stdBasis7_ofLp_heis]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_seven,
    hentry 0 0, hentry 1 1, hentry 2 2, hentry 3 3, hentry 4 4, hentry 5 5, hentry 6 6]
  simp [heisCoframeCLM, heisBasisMat7_apply_ofLp, stdBasis7_ofLp_heis]

theorem heisCoframeIso_map_orientation (x : Heis7) :
    let _ := heisOrientation.fact_finrank_tangentSpace x
    _root_.Orientation.map (Fin 7) (heisCoframeIso x).toLinearEquiv
      (heisOrientation.orientationAt x) = stdOrientation7 := by
  dsimp only
  let _ := heisOrientation.fact_finrank_tangentSpace x
  let D := heisTangentValEquiv x
  have hD : (D : TangentSpace 𝓘(ℝ, V₇) x →L[ℝ] TangentSpace 𝓘(ℝ, V₇) (Heis7.val x)) =
      mfderiv 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) Heis7.val x :=
    (mfderiv_heis7_val x).symm
  have hp := Manifold.Orientation.map_orientationAt_pullback
    (Manifold.Orientation.model stdOrientation7
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]))
    (contMDiff_heis7_val.of_le (by simp)) isInvertible_mfderiv_heis7_val
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) x D hD
  rw [Manifold.Orientation.orientationAt_model] at hp
  have hheis : heisOrientation.orientationAt x =
      ((Manifold.Orientation.model stdOrientation7
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).pullback
        (contMDiff_heis7_val.of_le (by simp)) isInvertible_mfderiv_heis7_val
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).orientationAt x :=
    congrArg (fun o ↦ o.orientationAt x) heisOrientation.eq_def
  rw [hheis]
  have hfact : (heisCoframeIso x).toLinearEquiv =
      D.toLinearEquiv.trans
        (LinearEquiv.ofBijective
          ((heisCoframeCLM (Heis7.val x)).comp
            (tangentSpaceCastModel 𝓘(ℝ, V₇) (Heis7.val x)).toContinuousLinearMap).toLinearMap
          ⟨fun a b hab ↦ by
            have h1 := congrArg (heisFrameCLM (Heis7.val x)) hab
            simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
              heisFrameCLM_heisCoframeCLM] at h1
            exact (tangentSpaceCastModel 𝓘(ℝ, V₇) (Heis7.val x)).injective h1,
           fun u ↦ ⟨(tangentSpaceCastModel 𝓘(ℝ, V₇) (Heis7.val x)).symm
              (heisFrameCLM (Heis7.val x) u), by
            simp [heisCoframeCLM_heisFrameCLM]⟩⟩) := by
    refine LinearEquiv.ext fun v ↦ ?_
    rw [heisCoframeIso.eq_def]
    change heisCoframeCLM (Heis7.val x) (tangentSpaceCastModel 𝓘(ℝ, V₇) x v) =
      heisCoframeCLM (Heis7.val x)
        (tangentSpaceCastModel 𝓘(ℝ, V₇) (Heis7.val x) (heisTangentValEquiv x v))
    rw [heisTangentValEquiv_apply_cast]
  rw [hfact, _root_.Orientation.map_trans, hp]
  refine (_root_.Orientation.map_eq_iff_det_pos stdOrientation7 _
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).2 ?_
  exact det_heisCoframeCLM x

/-! ### Exact Lie brackets and Levi-Civita connection on `Heis7` -/

private lemma mvfderiv_heis7_val_apply (y : Heis7) (w : TangentSpace 𝓘(ℝ, V₇) y) :
    mvfderiv 𝓘(ℝ, V₇) Heis7.val y w = tangentSpaceCastModel 𝓘(ℝ, V₇) y w := by
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_heis7_val y]
  exact heisTangentValEquiv_apply_cast y w

private lemma mlieBracket_heis_of_ambient {V W : Π y : Heis7, TangentSpace 𝓘(ℝ, V₇) y}
    {A B : V₇ → V₇} {x : Heis7}
    (hV : ContMDiff 𝓘(ℝ, V₇) 𝓘(ℝ, V₇).tangent ∞
      (fun y : Heis7 ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, V₇) Heis7)))
    (hW : ContMDiff 𝓘(ℝ, V₇) 𝓘(ℝ, V₇).tangent ∞
      (fun y : Heis7 ↦ (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, V₇) Heis7)))
    (hVA : ∀ y, tangentSpaceCastModel 𝓘(ℝ, V₇) y (V y) = A (Heis7.val y))
    (hWB : ∀ y, tangentSpaceCastModel 𝓘(ℝ, V₇) y (W y) = B (Heis7.val y))
    (hA : DifferentiableAt ℝ A (Heis7.val x))
    (hB : DifferentiableAt ℝ B (Heis7.val x)) :
    tangentSpaceCastModel 𝓘(ℝ, V₇) x (VectorField.mlieBracket 𝓘(ℝ, V₇) V W x) =
      fderiv ℝ B (Heis7.val x) (A (Heis7.val x)) -
        fderiv ℝ A (Heis7.val x) (B (Heis7.val x)) := by
  let _ : IsManifold 𝓘(ℝ, V₇) (minSmoothness ℝ 2) Heis7 :=
    IsManifold.of_le (n := ∞) (by simp)
  have hval_md : MDifferentiableAt 𝓘(ℝ, V₇) 𝓘(ℝ, V₇) Heis7.val x :=
    (contMDiff_heis7_val x).mdifferentiableAt (by simp)
  have hcomm := mvfderiv_mlieBracket (I := 𝓘(ℝ, V₇)) (f := Heis7.val)
    (V := V) (W := W) (x := x) (contMDiff_heis7_val x) (by simp)
    ((hV x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp))
  have hfW : (fun y ↦ mvfderiv 𝓘(ℝ, V₇) Heis7.val y (W y)) = B ∘ Heis7.val := by
    funext y; rw [mvfderiv_heis7_val_apply, hWB]; rfl
  have hfV : (fun y ↦ mvfderiv 𝓘(ℝ, V₇) Heis7.val y (V y)) = A ∘ Heis7.val := by
    funext y; rw [mvfderiv_heis7_val_apply, hVA]; rfl
  rw [mvfderiv_heis7_val_apply, hfW, hfV,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hB hval_md,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hA hval_md,
    mvfderiv_heis7_val_apply, mvfderiv_heis7_val_apply, hVA, hWB] at hcomm
  exact hcomm

private lemma heisCoframeCLM_fderiv_heisFrameCLM (y : V₇) (i j : Fin 7) :
    heisCoframeCLM y (fderiv ℝ (fun z : V₇ ↦ heisFrameCLM z (stdBasis7 i)) y
      (heisFrameCLM y (stdBasis7 j))) =
    if i = 2 ∧ j = 1 then stdBasis7 0
    else if i = 6 ∧ j = 5 then stdBasis7 0
    else 0 := by
  have hfn (k : Fin 7) : (fun z : V₇ ↦ heisFrameCLM z (stdBasis7 k)) =
      match k with
      | 0 => fun _ ↦ stdBasis7 0
      | 1 => fun _ ↦ stdBasis7 1
      | 2 => fun z ↦ stdBasis7 2 + z.ofLp 1 • stdBasis7 0
      | 3 => fun _ ↦ stdBasis7 3
      | 4 => fun _ ↦ stdBasis7 4
      | 5 => fun _ ↦ stdBasis7 5
      | 6 => fun z ↦ stdBasis7 6 + z.ofLp 5 • stdBasis7 0 := by
    funext z; ext r
    fin_cases k <;> simp [heisFrameCLM, heisBasisMat7_apply_ofLp, stdBasis7_ofLp_heis]
  have hc0 : heisCoframeCLM y (stdBasis7 0) = stdBasis7 0 := by
    ext r; simp [heisCoframeCLM, heisBasisMat7_apply_ofLp, stdBasis7_ofLp_heis]
  have hu1 : (EuclideanSpace.proj (1 : Fin 7) : V₇ →L[ℝ] ℝ) (heisFrameCLM y (stdBasis7 j)) =
      if j = 1 then 1 else 0 := by
    change (heisFrameCLM y (stdBasis7 j)).ofLp 1 = _
    simp [heisFrameCLM, heisBasisMat7_apply_ofLp, stdBasis7_ofLp_heis, eq_comm]
  have hu5 : (EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ) (heisFrameCLM y (stdBasis7 j)) =
      if j = 5 then 1 else 0 := by
    change (heisFrameCLM y (stdBasis7 j)).ofLp 5 = _
    simp [heisFrameCLM, heisBasisMat7_apply_ofLp, stdBasis7_ofLp_heis, eq_comm]
  rw [hfn i]
  fin_cases i
  · simp
  · simp
  · dsimp only
    have hd2 : HasFDerivAt (fun z : V₇ ↦ stdBasis7 2 + z.ofLp 1 • stdBasis7 0)
        ((EuclideanSpace.proj (1 : Fin 7) : V₇ →L[ℝ] ℝ).smulRight (stdBasis7 0)) y :=
      ((EuclideanSpace.proj (1 : Fin 7) : V₇ →L[ℝ] ℝ).hasFDerivAt.smul_const
        (stdBasis7 0)).const_add (stdBasis7 2)
    rw [hd2.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, hu1, map_smul, hc0]
    by_cases hj : j = 1
    · subst hj; simp
    · simp [hj]
  · simp
  · simp
  · simp
  · dsimp only
    have hd6 : HasFDerivAt (fun z : V₇ ↦ stdBasis7 6 + z.ofLp 5 • stdBasis7 0)
        ((EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ).smulRight (stdBasis7 0)) y :=
      ((EuclideanSpace.proj (5 : Fin 7) : V₇ →L[ℝ] ℝ).hasFDerivAt.smul_const
        (stdBasis7 0)).const_add (stdBasis7 6)
    rw [hd6.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, hu5, map_smul, hc0]
    by_cases hj : j = 5
    · subst hj; simp
    · simp [hj]

/-- Integer Lie-bracket structure constants `⟪[Eᵢ, Eⱼ], Eₖ⟫` of `Heis7`:
`1` at `(1, 2, 0)` and `(5, 6, 0)`, `-1` at `(2, 1, 0)` and `(6, 5, 0)`, and `0` elsewhere. -/
def heisBracketZ (i j k : Fin 7) : ℤ :=
  if i = 1 ∧ j = 2 ∧ k = 0 then 1
  else if i = 2 ∧ j = 1 ∧ k = 0 then -1
  else if i = 5 ∧ j = 6 ∧ k = 0 then 1
  else if i = 6 ∧ j = 5 ∧ k = 0 then -1
  else 0

/-- Exact Lie-bracket structure constants of the global orthonormal frame on `Heis7`. -/
theorem inner_mlieBracket_heisFrame (x : Heis7) (i j k : Fin 7) :
    inner ℝ (VectorField.mlieBracket 𝓘(ℝ, V₇) (heisFrame i) (heisFrame j) x) (heisFrame k x) =
      (heisBracketZ i j k : ℝ) := by
  have hcast (a : Fin 7) (y : Heis7) :
      tangentSpaceCastModel 𝓘(ℝ, V₇) y (heisFrame a y) =
        heisFrameCLM (Heis7.val y) (stdBasis7 a) := by
    rw [heisFrame_def, ContinuousLinearEquiv.apply_symm_apply]
  have hdiff (a : Fin 7) :
      DifferentiableAt ℝ (fun z : V₇ ↦ heisFrameCLM z (stdBasis7 a)) (Heis7.val x) :=
    (contDiff_heisFrameCLM.contDiffAt.clm_apply contDiffAt_const).differentiableAt (by simp)
  have hbr := mlieBracket_heis_of_ambient (contMDiff_heisFrame i) (contMDiff_heisFrame j)
    (hcast i) (hcast j) (hdiff i) (hdiff j)
  rw [heis_inner_def, hbr, hcast k, heisCoframeCLM_heisFrameCLM, map_sub,
    heisCoframeCLM_fderiv_heisFrameCLM (Heis7.val x) j i,
    heisCoframeCLM_fderiv_heisFrameCLM (Heis7.val x) i j,
    real_inner_comm, inner_stdBasis7_left_heis, PiLp.sub_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [heisBracketZ, stdBasis7_ofLp_heis]

/-- Explicit Lie brackets of the global orthonormal frame on `Heis7`:
`[E₁, E₂] = E₀`, `[E₅, E₆] = E₀` (and antisymmetric pairs), all other brackets zero. -/
theorem mlieBracket_heisFrame (x : Heis7) (i j : Fin 7) :
    VectorField.mlieBracket 𝓘(ℝ, V₇) (heisFrame i) (heisFrame j) x =
      (heisBracketZ i j 0 : ℝ) • heisFrame 0 x := by
  have hexp := tangent_eq_sum_orthonormal (fun k ↦ heisFrame k x) (by simp) (inner_heisFrame x)
    (VectorField.mlieBracket 𝓘(ℝ, V₇) (heisFrame i) (heisFrame j) x)
  rw [hexp, Finset.sum_eq_single 0]
  · rw [inner_mlieBracket_heisFrame]
  · intro k _ hk
    rw [inner_mlieBracket_heisFrame]
    have hz : heisBracketZ i j k = 0 := by simp [heisBracketZ, hk]
    simp [hz]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

/-- The Heisenberg structure constants `f_{ij}^s = heisBracketZ i j s` satisfy all $7$ component
equations (`main.tex` `\eqref{yu}`–`\eqref{yui}`) of the repaired anti-self-dual $U(1)$-instanton
bracket system (0-indexed: `1↔0, 2↔1, 3↔2, 4↔3, 5↔4, 6↔5, 7↔6`) for every `s : Fin 7`. -/
theorem heisBracketZ_satisfies_repaired_eqs (s : Fin 7) :
    heisBracketZ 0 1 s = heisBracketZ 4 5 s - heisBracketZ 3 6 s ∧
    heisBracketZ 0 2 s = heisBracketZ 4 6 s + heisBracketZ 3 5 s ∧
    heisBracketZ 0 3 s = -heisBracketZ 2 5 s + heisBracketZ 1 6 s ∧
    heisBracketZ 0 4 s = -heisBracketZ 2 6 s - heisBracketZ 1 5 s ∧
    heisBracketZ 0 5 s = heisBracketZ 1 4 s + heisBracketZ 2 3 s ∧
    heisBracketZ 0 6 s = heisBracketZ 2 4 s - heisBracketZ 1 3 s ∧
    heisBracketZ 1 2 s = heisBracketZ 5 6 s - heisBracketZ 3 4 s := by
  decide +revert

/-- Scaled integer Levi-Civita connection coefficients `2 ⟪∇_{Eᵢ} Eⱼ, Eₖ⟫` on `Heis7`. -/
def heisOmegaZ (i j k : Fin 7) : ℤ :=
  heisBracketZ i j k - heisBracketZ i k j - heisBracketZ j k i

/-- Exact Levi-Civita connection coefficients of the global orthonormal frame on `Heis7`. -/
theorem inner_leviCivita_heisFrame (x : Heis7) (i j k : Fin 7) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7)
      (heisFrame j) x (heisFrame i x)) (heisFrame k x) =
      (1 / 2 : ℝ) * (heisOmegaZ i j k : ℝ) := by
  have hk := two_inner_leviCivitaConnection_localOrthonormalFrame
    (I := 𝓘(ℝ, V₇)) (M := Heis7) isOpen_univ (Set.mem_univ x) heisFrame
    (fun r ↦ (contMDiff_heisFrame r x).mdifferentiableAt (by simp))
    (fun y _ r s ↦ inner_heisFrame y r s) i j k
  rw [inner_mlieBracket_heisFrame, inner_mlieBracket_heisFrame, inner_mlieBracket_heisFrame] at hk
  simp only [heisOmegaZ, Int.cast_sub]
  linarith

/-- Expansion of `∇_{Eᵢ} Eⱼ` in the global orthonormal frame on `Heis7`. -/
theorem leviCivita_heisFrame_eq_sum (x : Heis7) (i j : Fin 7) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7) (heisFrame j) x (heisFrame i x) =
      ∑ k : Fin 7, ((1 / 2 : ℝ) * (heisOmegaZ i j k : ℝ)) • heisFrame k x := by
  have h := tangent_eq_sum_orthonormal (fun k ↦ heisFrame k x) (by simp) (inner_heisFrame x)
    ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7) (heisFrame j) x (heisFrame i x))
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [inner_leviCivita_heisFrame]

/-! ### Curvature, Ricci tensor, and obstruction to parallel $G_2$-structures -/

private lemma leviCivita_heisFrame_const_smul (i j : Fin 7) (c : ℝ) (x : Heis7) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7)
      ((fun _ : Heis7 ↦ c) • heisFrame j) x (heisFrame i x) =
      c • (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7)
        (heisFrame j) x (heisFrame i x) := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7
  have h := congrArg (fun L ↦ L (heisFrame i x))
    ((cov.isCovariantDerivativeOn (s := Set.univ)).leibniz
      ((contMDiff_heisFrame j x).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := c)))
  simpa [cov, mvfderiv_const] using h

private lemma leviCivita_heisFrame_sum_sec {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (idx : ι → Fin 7) (i : Fin 7) (x : Heis7) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7)
      (fun y ↦ ∑ k ∈ s, c k • heisFrame (idx k) y) x (heisFrame i x) =
      ∑ k ∈ s, c k • (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7)
        (heisFrame (idx k)) x (heisFrame i x) := by
  classical
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7
  have hcmd_sum (t : Finset ι) :
      ContMDiff 𝓘(ℝ, V₇) 𝓘(ℝ, V₇).tangent ∞
        (fun y : Heis7 ↦ (⟨y, ∑ k ∈ t, c k • heisFrame (idx k) y⟩ :
          TangentBundle 𝓘(ℝ, V₇) Heis7)) := by
    induction t using Finset.induction with
    | empty =>
      have h0 : (fun y : Heis7 ↦
          (⟨y, ∑ k ∈ (∅ : Finset ι), c k • heisFrame (idx k) y⟩ :
            TangentBundle 𝓘(ℝ, V₇) Heis7)) =
          zeroSection V₇ (fun y : Heis7 ↦ TangentSpace 𝓘(ℝ, V₇) y) := by
        funext y; simp [zeroSection]
      rw [h0]
      exact contMDiff_zeroSection ℝ (fun y : Heis7 ↦ TangentSpace 𝓘(ℝ, V₇) y)
    | insert a t ha ih =>
      have h1 : ContMDiff 𝓘(ℝ, V₇) 𝓘(ℝ, V₇).tangent ∞
          (fun y : Heis7 ↦ (⟨y, ((fun _ : Heis7 ↦ c a) • heisFrame (idx a)) y⟩ :
            TangentBundle 𝓘(ℝ, V₇) Heis7)) :=
        contMDiff_const.smul_section (contMDiff_heisFrame (idx a))
      have heq : (fun y : Heis7 ↦
          (⟨y, ∑ k ∈ insert a t, c k • heisFrame (idx k) y⟩ :
            TangentBundle 𝓘(ℝ, V₇) Heis7)) =
          fun y : Heis7 ↦
            (⟨y, (((fun _ : Heis7 ↦ c a) • heisFrame (idx a)) +
              fun z ↦ ∑ k ∈ t, c k • heisFrame (idx k) z) y⟩ :
              TangentBundle 𝓘(ℝ, V₇) Heis7) := by
        funext y; simp [Finset.sum_insert ha]
      rw [heq]
      exact h1.add_section ih
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    have h0eq : (fun y : Heis7 ↦ ∑ k ∈ (∅ : Finset ι), c k • heisFrame (idx k) y) =
        (fun _ : Heis7 ↦ (0 : ℝ)) • heisFrame 0 := by
      funext y; simp
    rw [h0eq, leviCivita_heisFrame_const_smul, zero_smul]
  | insert a t ha ih =>
    have hsum : (fun y : Heis7 ↦ ∑ k ∈ insert a t, c k • heisFrame (idx k) y) =
        ((fun _ : Heis7 ↦ c a) • heisFrame (idx a)) +
          fun y ↦ ∑ k ∈ t, c k • heisFrame (idx k) y := by
      funext y; simp [Finset.sum_insert ha]
    have ha_md : MDifferentiableAt 𝓘(ℝ, V₇) 𝓘(ℝ, V₇).tangent
        (fun y : Heis7 ↦ (⟨y, ((fun _ : Heis7 ↦ c a) • heisFrame (idx a)) y⟩ :
          TangentBundle 𝓘(ℝ, V₇) Heis7)) x :=
      ((contMDiff_const.smul_section (contMDiff_heisFrame (idx a))) x).mdifferentiableAt (by simp)
    have ht_md : MDifferentiableAt 𝓘(ℝ, V₇) 𝓘(ℝ, V₇).tangent
        (fun y : Heis7 ↦ (⟨y, ∑ k ∈ t, c k • heisFrame (idx k) y⟩ :
          TangentBundle 𝓘(ℝ, V₇) Heis7)) x :=
      ((hcmd_sum t) x).mdifferentiableAt (by simp)
    have hadd := congrArg (fun L ↦ L (heisFrame i x))
      ((cov.isCovariantDerivativeOn (s := Set.univ)).add ha_md ht_md)
    rw [Finset.sum_insert ha, hsum]
    change cov _ x (heisFrame i x) = _
    rw [hadd, add_apply, leviCivita_heisFrame_const_smul, ih]

/-- Exact frame components of the Levi-Civita curvature tensor on `Heis7`:
`4 ⟪R(Eᵢ, Eⱼ) Eₖ, Eₗ⟫ = ∑ m, (Ω_{jkm} Ω_{iml} - Ω_{ikm} Ω_{jml}) - 2 ∑ m, f_{ijm} Ω_{mkl}`. -/
theorem inner_curvatureTensor_heisFrame (x : Heis7) (i j k l : Fin 7) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7).curvatureTensor x
      (heisFrame i x) (heisFrame j x) (heisFrame k x)) (heisFrame l x) =
      (1 / 4 : ℝ) *
        ((∑ m : Fin 7, ((heisOmegaZ j k m * heisOmegaZ i m l -
            heisOmegaZ i k m * heisOmegaZ j m l -
            2 * heisBracketZ i j m * heisOmegaZ m k l : ℤ) : ℝ))) := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  have hcurv := cov.curvatureTensor_apply x (contMDiff_heisFrame i) (contMDiff_heisFrame j)
    (contMDiff_heisFrame k)
  rw [cov.curvatureOperator_apply] at hcurv
  have hsec (a b : Fin 7) :
      (fun y : Heis7 ↦ cov (heisFrame b) y (heisFrame a y)) =
        fun y ↦ ∑ m : Fin 7, ((1 / 2 : ℝ) * (heisOmegaZ a b m : ℝ)) • heisFrame m y :=
    funext fun y ↦ leviCivita_heisFrame_eq_sum y a b
  have hbr : VectorField.mlieBracket 𝓘(ℝ, V₇) (heisFrame i) (heisFrame j) x =
      ∑ m : Fin 7, (heisBracketZ i j m : ℝ) • heisFrame m x := by
    have h := tangent_eq_sum_orthonormal (fun m ↦ heisFrame m x) (by simp) (inner_heisFrame x)
      (VectorField.mlieBracket 𝓘(ℝ, V₇) (heisFrame i) (heisFrame j) x)
    refine h.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [inner_mlieBracket_heisFrame]
  rw [hsec j k, hsec i k, leviCivita_heisFrame_sum_sec, leviCivita_heisFrame_sum_sec,
    hbr, map_sum] at hcurv
  change inner ℝ (cov.curvatureTensor x (heisFrame i x) (heisFrame j x) (heisFrame k x))
      (heisFrame l x) = _
  rw [hcurv, inner_sub_left, inner_sub_left, sum_inner, sum_inner, sum_inner]
  have h1 : ∑ m : Fin 7, inner ℝ (((1 / 2 : ℝ) * (heisOmegaZ j k m : ℝ)) •
      cov (heisFrame m) x (heisFrame i x)) (heisFrame l x) =
      ∑ m : Fin 7, (1 / 4 : ℝ) * ((heisOmegaZ j k m : ℝ) * (heisOmegaZ i m l : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [real_inner_smul_left, inner_leviCivita_heisFrame]; ring
  have h2 : ∑ m : Fin 7, inner ℝ (((1 / 2 : ℝ) * (heisOmegaZ i k m : ℝ)) •
      cov (heisFrame m) x (heisFrame j x)) (heisFrame l x) =
      ∑ m : Fin 7, (1 / 4 : ℝ) * ((heisOmegaZ i k m : ℝ) * (heisOmegaZ j m l : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [real_inner_smul_left, inner_leviCivita_heisFrame]; ring
  have h3 : ∑ m : Fin 7, inner ℝ (cov (heisFrame k) x ((heisBracketZ i j m : ℝ) • heisFrame m x))
      (heisFrame l x) =
      ∑ m : Fin 7, (1 / 4 : ℝ) * (2 * (heisBracketZ i j m : ℝ) * (heisOmegaZ m k l : ℝ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, real_inner_smul_left, inner_leviCivita_heisFrame]; ring
  rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

private lemma heis_ricci_E0_E0_int :
    ∑ a : Fin 7, ∑ m : Fin 7,
      (heisOmegaZ 0 0 m * heisOmegaZ a m a -
        heisOmegaZ a 0 m * heisOmegaZ 0 m a -
        2 * heisBracketZ a 0 m * heisOmegaZ m 0 a) = 4 := by
  decide

/-- Explicit Ricci curvature component `Ric(E₀, E₀) = 1 ≠ 0` at every `x : Heis7`
(under `TauCeti`'s convention `Ric(u, v) = ∑_a ⟪e_a, R(e_a, u) v⟫`). -/
theorem ricciTensor_heis7_E0_E0 (x : Heis7) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7).ricciTensor x
      (heisFrame 0 x) (heisFrame 0 x) = 1 := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, V₇) x) :=
    stdBasis7.map (heisCoframeIso x).symm
  have hb (a : Fin 7) : b a = heisFrame a x := rfl
  change cov.ricciTensor x (heisFrame 0 x) (heisFrame 0 x) = 1
  rw [cov.ricciTensor_eq_sum_inner x b (heisFrame 0 x) (heisFrame 0 x)]
  have hsum : ∑ a : Fin 7, inner ℝ (b a) (cov.curvatureTensor x (b a) (heisFrame 0 x)
      (heisFrame 0 x)) =
      (1 / 4 : ℝ) *
        ((∑ a : Fin 7, ∑ m : Fin 7,
          (heisOmegaZ 0 0 m * heisOmegaZ a m a -
            heisOmegaZ a 0 m * heisOmegaZ 0 m a -
            2 * heisBracketZ a 0 m * heisOmegaZ m 0 a) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hb a, real_inner_comm, inner_curvatureTensor_heisFrame]
    push_cast
    rfl
  rw [hsum, heis_ricci_E0_E0_int]
  norm_num

/-- The Ricci tensor of `Heis7` is nonzero at every point `x : Heis7`. -/
theorem ricciTensor_heis7_ne_zero (x : Heis7) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V₇) Heis7).ricciTensor x ≠ 0 := by
  intro h0
  have h := ricciTensor_heis7_E0_E0 x
  rw [h0] at h
  norm_num at h

/-- `Heis7` admits no parallel $G_2$-structure `(o, φ)` (by Bonan's Ricci-flatness theorem
`ricciTensor_eq_zero_of_isParallelG2` and `ricciTensor_heis7_ne_zero`). -/
theorem not_exists_isParallelG2_heis7 :
    ¬ ∃ (o : Manifold.Orientation 𝓘(ℝ, V₇) Heis7 (Fin 7))
      (φ : SmoothForm 𝓘(ℝ, V₇) Heis7 ℝ 3), IsParallelG2 o φ := by
  rintro ⟨o, φ, hφ⟩
  exact ricciTensor_heis7_ne_zero (0 : Heis7) (ricciTensor_eq_zero_of_isParallelG2 hφ 0)

end Heisenberg7

end Papers.arxiv_2102_05578
end
end
