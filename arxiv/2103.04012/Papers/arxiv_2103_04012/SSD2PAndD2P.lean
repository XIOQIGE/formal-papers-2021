module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ju Lee, Hyung-Joon Tag, "Diameter two
   properties in some vector-valued function spaces", arXiv:2103.04012,
   https://arxiv.org/abs/2103.04012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04012.VectorFunctionSpace
public import Papers.arxiv_2103_04012.FunctionSpaceAndBallAlgebras
public import PaperLib.Analysis.BanachAlgebra.SymmetricDiameterTwo
public import PaperLib.Analysis.Normed.DiameterTwo.Diametral

import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Symmetric Strong Diameter-Two and Diameter-Two Properties of Function Spaces

We formalize the symmetric strong diameter-two property (`NormedSpace.HasSSD2P`) of
infinite-dimensional uniform algebras and of the closed-unit-ball function algebras
$C_b(B_X)$, $A_b(B_X)$, and $A_u(B_X)$, the $\ell_\infty$-sum stability of the diameter-two
property (`NormedSpace.HasD2P`), and the main theorem that every $(X, \tau)$-valued function
space $A(K, (X, \tau))$ over an infinite-dimensional uniform algebra satisfies the diameter-two
property, together with its specializations to the norm, weak, and weak-$*$ topologies, strictly
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_04012.uniformAlgebra_isSomewhatRegular_shilov`: somewhat regularity of a
  uniform algebra restricted to its Shilov boundary.
* `Papers.arxiv_2103_04012.uniformAlgebra_hasSSD2P`: infinite-dimensional uniform algebras on
  compact Hausdorff spaces have the symmetric strong diameter-two property.
* `Papers.arxiv_2103_04012.closedUnitBallContinuous_hasSSD2P`,
  `Papers.arxiv_2103_04012.closedUnitBallHolomorphic_hasSSD2P`,
  `Papers.arxiv_2103_04012.closedUnitBallHolomorphicUnif_hasSSD2P`: $C_b(B_X)$, $A_b(B_X)$, and
  $A_u(B_X)$ have the symmetric strong diameter-two property for every nontrivial complex normed
  space $X$.
* `Papers.arxiv_2103_04012.hasD2P_prod_top`: $\ell_\infty$-sum stability of the diameter-two
  property.
* `Papers.arxiv_2103_04012.isVectorFunctionSpace_hasD2P`: any $(X, \tau)$-valued function space
  over an infinite-dimensional uniform algebra satisfies the diameter-two property.
* `Papers.arxiv_2103_04012.weakDualTopology`,
  `Papers.arxiv_2103_04012.isVectorFunctionSpace_norm_hasD2P`,
  `Papers.arxiv_2103_04012.isVectorFunctionSpace_weak_hasD2P`,
  `Papers.arxiv_2103_04012.isVectorFunctionSpace_weakDual_hasD2P`: weak-$*$ topology anchor
  and specializations to the norm, weak, and weak-$*$ topologies.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04012

open Bornology Filter Metric Set Topology PaperLib
open scoped BoundedContinuousFunction

/-! ### Real-Restriction, Infinite-Dimensionality, and Weak-Open Sphere Helpers -/

section Helpers

private def restrictScalarsLIE {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    RestrictScalars ℝ ℂ E ≃ₗᵢ[ℝ] RestrictScalars ℝ ℂ F where
  toFun x := (RestrictScalars.addEquiv ℝ ℂ F).symm (e (RestrictScalars.addEquiv ℝ ℂ E x))
  invFun y := (RestrictScalars.addEquiv ℝ ℂ E).symm (e.symm (RestrictScalars.addEquiv ℝ ℂ F y))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp
  map_smul' r x := by
    change (RestrictScalars.addEquiv ℝ ℂ F).symm
      (e ((r : ℂ) • (RestrictScalars.addEquiv ℝ ℂ E x))) = _
    rw [e.map_smul]
    rfl
  norm_map' x := e.norm_map _

private def restrictScalarsWithLpTop {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] :
    RestrictScalars ℝ ℂ (WithLp ⊤ (E × F)) ≃ₗᵢ[ℝ]
      WithLp ⊤ (RestrictScalars ℝ ℂ E × RestrictScalars ℝ ℂ F) where
  toFun x :=
    let p := RestrictScalars.addEquiv ℝ ℂ (WithLp ⊤ (E × F)) x
    WithLp.toLp ⊤
      ((RestrictScalars.addEquiv ℝ ℂ E).symm p.fst,
        (RestrictScalars.addEquiv ℝ ℂ F).symm p.snd)
  invFun q :=
    (RestrictScalars.addEquiv ℝ ℂ (WithLp ⊤ (E × F))).symm
      (WithLp.toLp ⊤
        (RestrictScalars.addEquiv ℝ ℂ E q.fst,
          RestrictScalars.addEquiv ℝ ℂ F q.snd))
  left_inv x := by
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply WithLp.ofLp_injective ⊤
    apply Prod.ext <;> simp
  right_inv q := by
    apply WithLp.ofLp_injective ⊤
    apply Prod.ext <;> simp
  map_add' x y := by
    apply WithLp.ofLp_injective ⊤
    simp [map_add]
  map_smul' r x := by
    apply WithLp.ofLp_injective ⊤
    apply Prod.ext <;> rfl
  norm_map' x := by
    rw [WithLp.prod_norm_toLp, Prod.norm_def]
    change _ = ‖RestrictScalars.addEquiv ℝ ℂ (WithLp ⊤ (E × F)) x‖
    rw [WithLp.prod_norm_toLp, Prod.norm_def]
    rfl

private lemma eventually_mem_weakOpen_of_forall_dual {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (hpos : ∀ v : E, v ≠ 0 → 0 < ‖v‖) {f : ℕ → E} {x : E}
    {W : Set (WeakSpace ℝ E)} (hW : IsOpen W) (hxW : toWeakSpace ℝ E x ∈ W)
    (hF : ∀ F : StrongDual ℝ E, Tendsto (fun n ↦ F (f n)) atTop (𝓝 (F x))) :
    ∀ᶠ n in atTop, toWeakSpace ℝ E (f n) ∈ W := by
  have htend : Tendsto (fun n ↦ toWeakSpace ℝ E (f n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ fun u v h ↦ ?_).mpr hF
    by_contra hne
    have h0 : 0 < ‖u - v‖ := hpos _ (sub_ne_zero.mpr hne)
    obtain ⟨F, _, hFv⟩ := exists_dual_vector ℝ (u - v) h0.ne'
    have hsub : F (u - v) = 0 := by
      rw [map_sub, show F u = F v from LinearMap.congr_fun h F, sub_self]
    rw [hFv] at hsub
    exact h0.ne' hsub
  exact htend (hW.mem_nhds hxW)

private lemma mem_complexSpan_of_mem_realSpan {E V : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup V] [Module ℝ V] (f : V →+ E)
    (hf : ∀ (r : ℝ) (z : V), f (r • z) = (r : ℂ) • f z)
    (s : Finset V) (s' : Finset E) (hs' : ∀ z ∈ s, f z ∈ s')
    {y : V} (hy : y ∈ Submodule.span ℝ (s : Set V)) :
    f y ∈ Submodule.span ℂ (s' : Set E) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (Finset.mem_coe.mpr (hs' z hz))
  | zero =>
    rw [map_zero]
    exact (Submodule.span ℂ (s' : Set E)).zero_mem
  | add z₁ z₂ _ _ ih₁ ih₂ =>
    rw [map_add]
    exact (Submodule.span ℂ (s' : Set E)).add_mem ih₁ ih₂
  | smul r z _ ih =>
    rw [hf r z]
    exact (Submodule.span ℂ (s' : Set E)).smul_mem (r : ℂ) ih

private lemma not_finiteDimensional_real_of_complex {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (hInf : ¬ FiniteDimensional ℂ E) :
    ¬ FiniteDimensional ℝ (RestrictScalars ℝ ℂ E) := by
  classical
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let e := RestrictScalars.addEquiv ℝ ℂ E
  let s' : Finset E := s.image e
  have hspan : Submodule.span ℂ (s' : Set E) = (⊤ : Submodule ℂ E) := by
    rw [eq_top_iff]
    intro x _
    have hy : e.symm x ∈ Submodule.span ℝ (s : Set (RestrictScalars ℝ ℂ E)) :=
      Submodule.eq_top_iff'.mp hs (e.symm x)
    simpa [e] using mem_complexSpan_of_mem_realSpan e.toAddMonoidHom (fun _ _ ↦ rfl) s s'
      (fun z hz ↦ Finset.mem_image_of_mem _ hz) hy
  exact hInf (Module.Finite.of_fg_top ⟨s', hspan⟩)

private lemma not_finiteDimensional_of_isVectorFunctionSpace {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup X] [NormedSpace ℂ X] {τ : TopologicalSpace X}
    {hτ : IsCompatibleDualPair X τ} {S : Submodule ℂ (CompatibleContinuousMap K τ hτ)}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hInf : ¬ FiniteDimensional ℂ A) : ¬ FiniteDimensional ℂ S := by
  have h1 : (1 : C(K, ℂ)) ∈ baseAlgebraSet S := by
    rw [← hS.baseAlgebra]
    exact A.one_mem
  obtain ⟨f₀, hf₀, y₀, hy₀⟩ := (mem_baseAlgebraSet_iff S 1).mp h1
  let emb : A →ₗ[ℂ] S :=
    { toFun := fun φ ↦ ⟨CompatibleContinuousMap.pointwiseSMul φ.1 f₀, hS.smul_mem φ.2 hf₀⟩
      map_add' := fun φ ψ ↦ Subtype.ext (CompatibleContinuousMap.ext fun t ↦ by
        simp [add_smul])
      map_smul' := fun c φ ↦ Subtype.ext (CompatibleContinuousMap.ext fun t ↦ by
        simp [mul_smul]) }
  have hinj : Function.Injective emb := by
    intro φ ψ hfg
    apply Subtype.ext
    ext t
    have hpt : φ.1 t • f₀ t = ψ.1 t • f₀ t := by
      have ht := DFunLike.congr_fun (congrArg Subtype.val hfg) t
      simpa [emb] using ht
    have hy_eq := congrArg y₀ hpt
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hy_eq
    have hy1 : y₀ (f₀ t) = 1 := by
      rw [← CompatibleContinuousMap.postcompDual_apply y₀ f₀ t, hy₀]
      rfl
    simpa [hy1] using hy_eq
  intro hfin
  exact hInf (Module.Finite.of_injective emb hinj)

private lemma exists_fin_strongDual_ball_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (WeakSpace ℝ E)} (hU : IsOpen U) {x₀ : E}
    (hx₀ : toWeakSpace ℝ E x₀ ∈ U) :
    ∃ (m : ℕ) (g : Fin m → StrongDual ℝ E) (δ : ℝ), 0 < δ ∧
      { x : E | ∀ j : Fin m, |g j x - g j x₀| < δ } ⊆ (toWeakSpace ℝ E) ⁻¹' U := by
  let f : WeakSpace ℝ E → (StrongDual ℝ E → ℝ) := fun x φ ↦ φ ((toWeakSpace ℝ E).symm x)
  have hf_open : @IsOpen (WeakSpace ℝ E) (TopologicalSpace.induced f Pi.topologicalSpace) U := hU
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hf_open
  have hfx₀ : f (toWeakSpace ℝ E x₀) ∈ W := by
    rw [← Set.mem_preimage, hW_eq]
    exact hx₀
  have hW_nhds : W ∈ 𝓝 (f (toWeakSpace ℝ E x₀)) := hW_open.mem_nhds hfx₀
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds
  obtain ⟨I, t, ht_nhds, hpi_sub⟩ := hW_nhds
  have hr : ∀ φ : StrongDual ℝ E, ∃ r : ℝ, 0 < r ∧ Metric.ball (φ x₀) r ⊆ t φ := fun φ ↦
    Metric.mem_nhds_iff.mp (by simpa [f] using ht_nhds φ)
  choose r hr_pos hr_sub using hr
  by_cases hI : I.Nonempty
  · let δ : ℝ := I.inf' hI r
    have hδ : 0 < δ := (Finset.lt_inf'_iff hI).mpr fun φ _ ↦ hr_pos φ
    refine ⟨I.card, fun j ↦ (I.equivFin.symm j).1, δ, hδ, fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    refine hpi_sub fun φ hφ ↦ ?_
    let j : Fin I.card := I.equivFin ⟨φ, hφ⟩
    have hdist : dist (f (toWeakSpace ℝ E x) φ) (φ x₀) < r φ := by
      have hgx : |φ x - φ x₀| < δ := by simpa [j] using hx j
      have hle : δ ≤ r φ := Finset.inf'_le r hφ
      simpa [f, Real.dist_eq] using hgx.trans_le hle
    exact hr_sub φ hdist
  · refine ⟨0, Fin.elim0, 1, one_pos, fun x _ ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    refine hpi_sub fun φ hφ ↦ ?_
    exact False.elim (hI ⟨φ, hφ⟩)

private lemma exists_mem_weakOpen_sphere {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hpos : ∀ v : E, v ≠ 0 → 0 < ‖v‖) (hInf : ¬ FiniteDimensional ℝ E)
    {U : Set (WeakSpace ℝ E)} (hU : IsOpen U)
    (hne : ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty) :
    ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨a₀, ha₀U, ha₀_ball⟩ := hne
  obtain ⟨m, g, δ, hδ, hg_sub⟩ := exists_fin_strongDual_ball_subset hU ha₀U
  let T : E →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x j ↦ g j x
      map_add' := fun x y ↦ by ext j; exact map_add (g j) x y
      map_smul' := fun r x ↦ by ext j; exact map_smul (g j) r x }
  have hnot_inj : ¬ Function.Injective T := fun hinj ↦
    hInf (Module.Finite.of_injective T hinj)
  have hex : ∃ v : E, v ≠ 0 ∧ T v = 0 := by
    by_contra hnone
    push Not at hnone
    refine hnot_inj fun x y hxy ↦ sub_eq_zero.mp ?_
    by_contra hne0
    exact hnone (x - y) hne0 (by rw [map_sub, hxy, sub_self])
  obtain ⟨v, hv_ne, hTv⟩ := hex
  have hv_pos : 0 < ‖v‖ := hpos v hv_ne
  let t₀ : ℝ := (1 + ‖a₀‖) / ‖v‖
  have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (by positivity) hv_pos.le
  let φ : ℝ → ℝ := fun t ↦ ‖a₀ + t • v‖
  have hφ_cont : Continuous φ := (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hφ0 : φ 0 ≤ 1 := by
    simpa [φ] using mem_closedBall_zero_iff.mp ha₀_ball
  have hφt₀ : 1 ≤ φ t₀ := by
    have htri := norm_add_le (a₀ + t₀ • v) (-a₀)
    have htv : ‖t₀ • v‖ = 1 + ‖a₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht₀_nonneg, div_mul_cancel₀ _ hv_pos.ne']
    have hadd : a₀ + t₀ • v + -a₀ = t₀ • v := by abel
    rw [hadd, norm_neg, htv] at htri
    change 1 ≤ ‖a₀ + t₀ • v‖
    linarith
  obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc ht₀_nonneg hφ_cont.continuousOn ⟨hφ0, hφt₀⟩
  refine ⟨a₀ + t • v, hg_sub fun j ↦ ?_, mem_sphere_zero_iff_norm.mpr ht_eq⟩
  have hgj : g j v = 0 := congrFun hTv j
  rw [map_add, map_smul, hgj, smul_zero, add_zero, sub_self, abs_zero]
  exact hδ

end Helpers

/-! ### Symmetric Strong Diameter-Two Property of Uniform Algebras and Ball Algebras -/

section SymmetricDiameterTwo

/-- The restriction of any uniform algebra $A \subseteq C(K, \mathbb{C})$ on a compact Hausdorff
space $K$ to its Shilov boundary is somewhat regular. -/
theorem uniformAlgebra_isSomewhatRegular_shilov {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : FunctionAlgebra.IsUniformAlgebra A) :
    FunctionAlgebra.IsSomewhatRegular (FunctionAlgebra.restrictShilovSubmodule A) :=
  FunctionAlgebra.isSomewhatRegular_restrictShilov hA

/-- Every infinite-dimensional uniform algebra $A \subseteq C(K, \mathbb{C})$ on a compact
Hausdorff space $K$ satisfies the symmetric strong diameter-two property (`NormedSpace.HasSSD2P`).
-/
theorem uniformAlgebra_hasSSD2P {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : FunctionAlgebra.IsUniformAlgebra A)
    (hInf : ¬ FiniteDimensional ℂ A) :
    NormedSpace.HasSSD2P (RestrictScalars ℝ ℂ A) :=
  FunctionAlgebra.hasSSD2P_of_infiniteDimensional hA hInf

private theorem hasSSD2P_of_isFunctionAlgebra {Ω : Type*} [TopologicalSpace Ω]
    {B : Subalgebra ℂ (Ω →ᵇ ℂ)} (hB : FunctionAlgebra.IsFunctionAlgebra B)
    (hInf : ¬ FiniteDimensional ℂ B) :
    NormedSpace.HasSSD2P (RestrictScalars ℝ ℂ B) := by
  have hcomplete : CompleteSpace B := hB.isClosed.completeSpace_coe
  let gLin : B →ₗ[ℂ] FunctionAlgebra.gelfandRange B :=
    { toFun := fun f ↦
        ⟨FunctionAlgebra.gelfandLinearIsometry B f,
          (FunctionAlgebra.mem_gelfandRange_iff B _).mpr
            ⟨f, (FunctionAlgebra.gelfandLinearIsometry_apply B f).symm⟩⟩
      map_add' := fun f g ↦ Subtype.ext ((FunctionAlgebra.gelfandLinearIsometry B).map_add f g)
      map_smul' := fun c f ↦
        Subtype.ext ((FunctionAlgebra.gelfandLinearIsometry B).map_smul c f) }
  have hginj : Function.Injective gLin := fun f g hfg ↦
    (FunctionAlgebra.gelfandLinearIsometry B).injective (congrArg Subtype.val hfg)
  have hgsurj : Function.Surjective gLin := fun ⟨g, hg⟩ ↦ by
    obtain ⟨f, hf⟩ := (FunctionAlgebra.mem_gelfandRange_iff B g).mp hg
    exact ⟨f, Subtype.ext ((FunctionAlgebra.gelfandLinearIsometry_apply B f).trans hf)⟩
  let eRange : B ≃ₗᵢ[ℂ] FunctionAlgebra.gelfandRange B :=
    { LinearEquiv.ofBijective gLin ⟨hginj, hgsurj⟩ with
      norm_map' := fun f ↦ (FunctionAlgebra.gelfandLinearIsometry B).norm_map f }
  exact (PaperLib.LinearIsometryEquiv.hasSSD2P_iff (restrictScalarsLIE eRange)).mpr
    (FunctionAlgebra.hasSSD2P_of_infiniteDimensional
      (FunctionAlgebra.isUniformAlgebra_gelfandRange B)
      (FunctionAlgebra.infiniteDimensional_gelfandRange B hInf))

/-- For every nontrivial complex normed space $X$, the space $C_b(B_X)$ of bounded continuous
scalar functions on the closed unit ball has the symmetric strong diameter-two property. -/
theorem closedUnitBallContinuous_hasSSD2P (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] :
    NormedSpace.HasSSD2P (RestrictScalars ℝ ℂ (Metric.closedBall (0 : X) 1 →ᵇ ℂ)) := by
  let eTop : (⊤ : Subalgebra ℂ (Metric.closedBall (0 : X) 1 →ᵇ ℂ)) ≃ₗᵢ[ℂ]
      (Metric.closedBall (0 : X) 1 →ᵇ ℂ) :=
    { (Subalgebra.topEquiv (R := ℂ) (A := Metric.closedBall (0 : X) 1 →ᵇ ℂ)).toLinearEquiv with
      norm_map' := fun _ ↦ rfl }
  exact (PaperLib.LinearIsometryEquiv.hasSSD2P_iff (restrictScalarsLIE eTop)).mp
    (hasSSD2P_of_isFunctionAlgebra (isFunctionAlgebra_closedUnitBallContinuous X)
      (not_finiteDimensional_top_closedUnitBallContinuous X))

/-- For every nontrivial complex normed space $X$, the ball algebra $A_b(B_X)$ of bounded
continuous scalar functions holomorphic on the open unit ball has the symmetric strong
diameter-two property. -/
theorem closedUnitBallHolomorphic_hasSSD2P (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] :
    NormedSpace.HasSSD2P (RestrictScalars ℝ ℂ (closedUnitBallHolomorphicAlg X)) :=
  hasSSD2P_of_isFunctionAlgebra (isFunctionAlgebra_closedUnitBallHolomorphicAlg X)
    (not_finiteDimensional_closedUnitBallHolomorphicAlg X)

/-- For every nontrivial complex normed space $X$, the uniform ball algebra $A_u(B_X)$ of
uniformly continuous scalar functions holomorphic on the open unit ball has the symmetric strong
diameter-two property. -/
theorem closedUnitBallHolomorphicUnif_hasSSD2P (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] :
    NormedSpace.HasSSD2P (RestrictScalars ℝ ℂ (closedUnitBallHolomorphicUnifAlg X)) :=
  hasSSD2P_of_isFunctionAlgebra (isFunctionAlgebra_closedUnitBallHolomorphicUnifAlg X)
    (not_finiteDimensional_closedUnitBallHolomorphicUnifAlg X)

end SymmetricDiameterTwo

/-! ### $\ell_\infty$-Product Stability and Diameter-Two Property of $A(K, (X, \tau))$ -/

section DiameterTwo

/-- Product stability of the diameter-two property: if a real seminormed space $E$ has
`NormedSpace.HasD2P`, then the $\ell_\infty$-product $E \oplus_\infty F$ also has
`NormedSpace.HasD2P` for any real seminormed space $F$. -/
theorem hasD2P_prod_top {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (hE : NormedSpace.HasD2P E) :
    NormedSpace.HasD2P (WithLp ⊤ (E × F)) :=
  NormedSpace.HasD2P.prod_top hE

private lemma weakTendsto_smul_of_bounded_pointwise {Γ X : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [T2Space Γ] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} {hτ : IsCompatibleDualPair X τ}
    {S : Submodule ℂ (CompatibleContinuousMap Γ τ hτ)} {A : Subalgebra ℂ C(Γ, ℂ)}
    (hS : IsVectorFunctionSpace S A) {hₙ : ℕ → A} {M : ℝ} (hM : ∀ n : ℕ, ‖hₙ n‖ ≤ M)
    (hpt : ∀ t : Γ, Tendsto (fun n : ℕ ↦ (hₙ n : C(Γ, ℂ)) t) atTop (𝓝 1)) (a : S)
    (F : S → ℝ) (hF_add : ∀ x y : S, F (x + y) = F x + F y)
    (hF_smul : ∀ (r : ℝ) (x : S), F ((r : ℂ) • x) = r * F x) (hF_cont : Continuous F) :
    Tendsto (fun n : ℕ ↦
      F ⟨CompatibleContinuousMap.pointwiseSMul (hₙ n).1 a.1, hS.smul_mem (hₙ n).2 a.2⟩)
      atTop (𝓝 (F a)) := by
  let _ : NormedSpace ℝ S := NormedSpace.restrictScalars ℝ ℂ S
  have _ : IsScalarTower ℝ ℂ S := IsScalarTower.restrictScalars ℝ ℂ S
  let F' : StrongDual ℝ S := ⟨⟨⟨F, hF_add⟩, hF_smul⟩, hF_cont⟩
  let F_ℂ : StrongDual ℂ S := StrongDual.extendRCLike (𝕜 := ℂ) F'
  let φLin : A →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ F_ℂ ⟨CompatibleContinuousMap.pointwiseSMul h.1 a.1, hS.smul_mem h.2 a.2⟩
      map_add' := fun h₁ h₂ ↦ by
        have heq : (⟨CompatibleContinuousMap.pointwiseSMul (h₁ + h₂).1 a.1,
              hS.smul_mem (h₁ + h₂).2 a.2⟩ : S) =
            ⟨CompatibleContinuousMap.pointwiseSMul h₁.1 a.1, hS.smul_mem h₁.2 a.2⟩ +
            ⟨CompatibleContinuousMap.pointwiseSMul h₂.1 a.1, hS.smul_mem h₂.2 a.2⟩ :=
          Subtype.ext <| CompatibleContinuousMap.ext fun t ↦ by
            simp [CompatibleContinuousMap.pointwiseSMul_apply, add_smul]
        rw [heq, map_add]
      map_smul' := fun c h ↦ by
        have heq : (⟨CompatibleContinuousMap.pointwiseSMul (c • h).1 a.1,
              hS.smul_mem (c • h).2 a.2⟩ : S) =
            c • ⟨CompatibleContinuousMap.pointwiseSMul h.1 a.1, hS.smul_mem h.2 a.2⟩ :=
          Subtype.ext <| CompatibleContinuousMap.ext fun t ↦ by
            simp [CompatibleContinuousMap.pointwiseSMul_apply, mul_smul]
        rw [heq, map_smul, RingHom.id_apply] }
  let φ : A →L[ℂ] ℂ := φLin.mkContinuous (‖F_ℂ‖ * ‖a‖) fun h ↦
    (F_ℂ.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left
      (CompatibleContinuousMap.norm_pointwiseSMul_le h.1 a.1) (norm_nonneg F_ℂ)).trans_eq
      (by change ‖F_ℂ‖ * (‖h‖ * ‖a‖) = ‖F_ℂ‖ * ‖a‖ * ‖h‖; ring)
  obtain ⟨Λ, hΛ_ext, _⟩ := exists_extension_norm_eq A.toSubmodule φ
  have hΛ_eq : ∀ h : A, Λ (h : C(Γ, ℂ)) =
      F_ℂ ⟨CompatibleContinuousMap.pointwiseSMul h.1 a.1, hS.smul_mem h.2 a.2⟩ :=
    fun h ↦ hΛ_ext ⟨h.1, h.2⟩
  let _ : MeasurableSpace Γ := borel Γ
  have _ : BorelSpace Γ := ⟨rfl⟩
  let μ : MeasureTheory.Measure Γ := MeasureTheory.ComplexRadon.totalVariationMeasure Λ
  have _ : MeasureTheory.IsFiniteMeasure μ :=
    MeasureTheory.ComplexRadon.isFiniteMeasure_totalVariationMeasure Λ
  have hdom : Tendsto (fun n : ℕ ↦ ∫ t, (hₙ n : C(Γ, ℂ)) t *
        MeasureTheory.ComplexRadon.rnPhase Λ t ∂μ) atTop
      (𝓝 (∫ t, (1 : C(Γ, ℂ)) t * MeasureTheory.ComplexRadon.rnPhase Λ t ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((hₙ n : C(Γ, ℂ)).continuous.measurable.mul
        (MeasureTheory.ComplexRadon.measurable_rnPhase Λ)).aestronglyMeasurable)
      (MeasureTheory.integrable_const M)
      (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun t ↦ (hpt t).mul_const _)
    filter_upwards [MeasureTheory.ComplexRadon.ae_norm_rnPhase_eq_one Λ] with t ht
    rw [norm_mul, ht, mul_one]
    exact ((hₙ n : C(Γ, ℂ)).norm_coe_le_norm t).trans (hM n)
  have hΛ_tend : Tendsto (fun n : ℕ ↦ Λ (hₙ n : C(Γ, ℂ))) atTop (𝓝 (Λ (1 : C(Γ, ℂ)))) := by
    simpa only [μ, MeasureTheory.ComplexRadon.apply_eq_integral_rnPhase Λ] using hdom
  have hφ_tend : Tendsto (fun n : ℕ ↦
        F_ℂ ⟨CompatibleContinuousMap.pointwiseSMul (hₙ n).1 a.1, hS.smul_mem (hₙ n).2 a.2⟩)
      atTop (𝓝 (F_ℂ a)) := by
    have h1_eq : (⟨CompatibleContinuousMap.pointwiseSMul (1 : A).1 a.1,
        hS.smul_mem (1 : A).2 a.2⟩ : S) = a :=
      Subtype.ext <| CompatibleContinuousMap.ext fun t ↦ by simp
    have h1_val : Λ (1 : C(Γ, ℂ)) = F_ℂ a := (hΛ_eq (1 : A)).trans (congrArg F_ℂ h1_eq)
    rw [← h1_val]
    exact hΛ_tend.congr fun n ↦ hΛ_eq (hₙ n)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hφ_tend
  have hre_eq : ∀ u : S, (F_ℂ u).re = F u := fun u ↦ by
    change RCLike.re (StrongDual.extendRCLike (𝕜 := ℂ) F' u) = F' u
    exact StrongDual.re_extendRCLike_apply F' u
  simpa only [Function.comp_def, hre_eq] using hre

private lemma shilovBoundary_restrictShilov_eq_univ {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] {A : Subalgebra ℂ C(K, ℂ)}
    [CompactSpace (FunctionAlgebra.shilovBoundary A)]
    (hA : FunctionAlgebra.IsUniformAlgebra A) :
    FunctionAlgebra.shilovBoundary
      (FunctionAlgebra.restrictSubalgebra A (FunctionAlgebra.shilovBoundary A)) = Set.univ := by
  let Γ := FunctionAlgebra.shilovBoundary A
  have hBΓ : FunctionAlgebra.IsBoundary A Γ := FunctionAlgebra.isBoundary_shilovBoundary hA
  refine Set.eq_univ_iff_forall.mpr fun t ↦ ?_
  rw [FunctionAlgebra.shilovBoundary_def
    (FunctionAlgebra.restrictSubalgebra A (FunctionAlgebra.shilovBoundary A)), Set.mem_sInter]
  rintro L ⟨hL_closed, hL_bound⟩
  let L' : Set K := Subtype.val '' L
  have hL'_closed : IsClosed L' :=
    (hL_closed.isCompact.image continuous_subtype_val).isClosed
  have hL'_bound : FunctionAlgebra.IsBoundary A L' := by
    rw [FunctionAlgebra.isBoundary_iff]
    intro f hfA
    let g : C(Γ, ℂ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
    have hgA : g ∈ FunctionAlgebra.restrictSubalgebra A Γ :=
      (FunctionAlgebra.mem_restrictSubalgebra_iff A Γ g).mpr ⟨f, hfA, rfl⟩
    rw [FunctionAlgebra.isBoundary_iff] at hL_bound
    obtain ⟨s, hsL, hgs⟩ := hL_bound g hgA
    refine ⟨s.1, ⟨s, hsL, rfl⟩, ?_⟩
    have hg_eq : g = (FunctionAlgebra.restrictBoundaryLinearIsometryEquiv A hBΓ
        ⟨f, hfA⟩ : C(Γ, ℂ)) := by
      ext x
      exact (FunctionAlgebra.restrictBoundaryLinearIsometryEquiv_apply A hBΓ ⟨f, hfA⟩ x).symm
    have hnorm : ‖g‖ = ‖f‖ := by
      rw [hg_eq]
      exact (FunctionAlgebra.restrictBoundaryLinearIsometryEquiv A hBΓ).norm_map ⟨f, hfA⟩
    rw [← hnorm]
    exact hgs
  have hsub : Γ ⊆ L' :=
    FunctionAlgebra.shilovBoundary_subset_of_isClosed_isBoundary hL'_closed hL'_bound
  obtain ⟨s, hsL, hst⟩ := hsub t.2
  exact Subtype.ext hst ▸ hsL

private lemma exists_peak_isolated_of_restrictShilov {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)}
    [CompactSpace (FunctionAlgebra.shilovBoundary A)]
    (hA : FunctionAlgebra.IsUniformAlgebra A) {t₀ : FunctionAlgebra.shilovBoundary A}
    (ht₀_open : IsOpen ({t₀} : Set (FunctionAlgebra.shilovBoundary A))) :
    ∃ φ ∈ FunctionAlgebra.restrictSubalgebra A (FunctionAlgebra.shilovBoundary A),
      (φ : C(FunctionAlgebra.shilovBoundary A, ℂ)) t₀ = 1 ∧ ‖φ‖ = 1 ∧
        ∀ t : FunctionAlgebra.shilovBoundary A, t ≠ t₀ →
          (φ : C(FunctionAlgebra.shilovBoundary A, ℂ)) t = 0 := by
  let Γ := FunctionAlgebra.shilovBoundary A
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp ht₀_open
  have hU_inter : U ∩ Γ = {t₀.1} := by
    ext x
    constructor
    · rintro ⟨hxU, hxΓ⟩
      have hx_mem : (⟨x, hxΓ⟩ : Γ) ∈ ({t₀} : Set Γ) := hU_pre ▸ hxU
      exact congrArg Subtype.val (Set.mem_singleton_iff.mp hx_mem)
    · rintro rfl
      have h0 : t₀ ∈ (Subtype.val ⁻¹' U : Set Γ) := hU_pre.symm ▸ Set.mem_singleton t₀
      exact ⟨h0, t₀.2⟩
  obtain ⟨ψ, hψA, hψt₀, hψnorm, hψ_out⟩ :=
    FunctionAlgebra.exists_peak_isolated_shilovBoundary hA t₀.2 hU_open hU_inter
  let φ : C(Γ, ℂ) := ψ.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hφA : φ ∈ FunctionAlgebra.restrictSubalgebra A Γ :=
    (FunctionAlgebra.mem_restrictSubalgebra_iff A Γ φ).mpr ⟨ψ, hψA, rfl⟩
  have hφt₀ : φ t₀ = 1 := hψt₀
  have hφnorm : ‖φ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
      exact (ψ.norm_coe_le_norm t.1).trans_eq hψnorm
    · calc (1 : ℝ) = ‖φ t₀‖ := by rw [hφt₀, norm_one]
        _ ≤ ‖φ‖ := φ.norm_coe_le_norm t₀
  refine ⟨φ, hφA, hφt₀, hφnorm, fun t ht ↦ ?_⟩
  exact hψ_out t.1 ⟨t.2, fun h ↦ ht (Subtype.ext h)⟩

private lemma split_open_nonempty_of_no_isolated {Γ : Type*} [TopologicalSpace Γ] [T2Space Γ]
    (hNoIso : ∀ t : Γ, ¬ IsOpen ({t} : Set Γ)) {R : Set Γ} (hR : IsOpen R) (hRne : R.Nonempty) :
    ∃ U R' : Set Γ, IsOpen U ∧ U.Nonempty ∧ U ⊆ R ∧ IsOpen R' ∧ R'.Nonempty ∧ R' ⊆ R ∧
      Disjoint U R' := by
  obtain ⟨x, hxR⟩ := hRne
  have hex : ∃ y ∈ R, y ≠ x := by
    by_contra hnone
    push Not at hnone
    have hEq : R = {x} := Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (hnone y hy))
      (Set.singleton_subset_iff.mpr hxR)
    exact hNoIso x (hEq ▸ hR)
  obtain ⟨y, hyR, hyx⟩ := hex
  obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hyx.symm
  exact ⟨A ∩ R, B ∩ R, hA.inter hR, ⟨x, hxA, hxR⟩, Set.inter_subset_right,
    hB.inter hR, ⟨y, hyB, hyR⟩, Set.inter_subset_right, hAB.mono Set.inter_subset_left
      Set.inter_subset_left⟩

private lemma exists_seq_pairwiseDisjoint_open_subset {Γ : Type*} [TopologicalSpace Γ] [T2Space Γ]
    (hNoIso : ∀ t : Γ, ¬ IsOpen ({t} : Set Γ)) {G : Set Γ} (hG : IsOpen G) (hGne : G.Nonempty) :
    ∃ U : ℕ → Set Γ, (∀ n : ℕ, IsOpen (U n) ∧ (U n).Nonempty ∧ U n ⊆ G) ∧
      Pairwise fun i j ↦ Disjoint (U i) (U j) := by
  let P (S : Set Γ) : Prop := IsOpen S ∧ S.Nonempty ∧ S ⊆ G
  let StepType := Σ' (U : Set Γ) (R : Set Γ), P U ∧ P R ∧ Disjoint U R
  have step0 : StepType := by
    have hsplit := split_open_nonempty_of_no_isolated hNoIso hG hGne
    exact ⟨hsplit.choose, hsplit.choose_spec.choose,
      ⟨hsplit.choose_spec.choose_spec.1, hsplit.choose_spec.choose_spec.2.1,
        hsplit.choose_spec.choose_spec.2.2.1⟩,
      ⟨hsplit.choose_spec.choose_spec.2.2.2.1, hsplit.choose_spec.choose_spec.2.2.2.2.1,
        hsplit.choose_spec.choose_spec.2.2.2.2.2.1⟩,
      hsplit.choose_spec.choose_spec.2.2.2.2.2.2⟩
  let nextStep (s : StepType) : { s' : StepType // s'.1 ⊆ s.2.1 ∧ s'.2.1 ⊆ s.2.1 } := by
    have hsplit := split_open_nonempty_of_no_isolated hNoIso s.2.2.2.1.1 s.2.2.2.1.2.1
    refine ⟨⟨hsplit.choose, hsplit.choose_spec.choose,
      ⟨hsplit.choose_spec.choose_spec.1, hsplit.choose_spec.choose_spec.2.1,
        hsplit.choose_spec.choose_spec.2.2.1.trans s.2.2.2.1.2.2⟩,
      ⟨hsplit.choose_spec.choose_spec.2.2.2.1, hsplit.choose_spec.choose_spec.2.2.2.2.1,
        hsplit.choose_spec.choose_spec.2.2.2.2.2.1.trans s.2.2.2.1.2.2⟩,
      hsplit.choose_spec.choose_spec.2.2.2.2.2.2⟩,
      hsplit.choose_spec.choose_spec.2.2.1, hsplit.choose_spec.choose_spec.2.2.2.2.2.1⟩
  let seq : ℕ → StepType := Nat.rec step0 (fun _ s ↦ (nextStep s).1)
  have hsub_step : ∀ (i k : ℕ), (seq (i + k + 1)).1 ⊆ (seq i).2.1 ∧
      (seq (i + k + 1)).2.1 ⊆ (seq i).2.1 := by
    intro i k
    induction k with
    | zero =>
      exact (nextStep (seq i)).2
    | succ k ih =>
      have hnext := (nextStep (seq (i + k + 1))).2
      exact ⟨hnext.1.trans ih.2, hnext.2.trans ih.2⟩
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.2.1, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk]
    exact (seq i).2.2.2.2.mono_right (hsub_step i k).1
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk]
    exact ((seq j).2.2.2.2.mono_right (hsub_step j k).1).symm

private lemma isVectorFunctionSpace_hasD2P_perfect {Γ X : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [T2Space Γ] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {τ : TopologicalSpace X} {hτ : IsCompatibleDualPair X τ}
    {S : Submodule ℂ (CompatibleContinuousMap Γ τ hτ)} {A : Subalgebra ℂ C(Γ, ℂ)}
    (hS : IsVectorFunctionSpace S A) (hInf : ¬ FiniteDimensional ℂ A)
    (hShilov : FunctionAlgebra.shilovBoundary A = Set.univ)
    (hNoIso : ∀ t : Γ, ¬ IsOpen ({t} : Set Γ)) :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ S) := by
  rw [NormedSpace.hasD2P_iff_forall_lt]
  intro W hW hWne ε hε
  have hS_inf_ℂ : ¬ FiniteDimensional ℂ S :=
    not_finiteDimensional_of_isVectorFunctionSpace hS hInf
  have hS_inf_ℝ : ¬ FiniteDimensional ℝ (RestrictScalars ℝ ℂ S) :=
    not_finiteDimensional_real_of_complex hS_inf_ℂ
  obtain ⟨a₀, ha₀W, ha₀_sphere⟩ :=
    exists_mem_weakOpen_sphere (fun _ hv ↦ norm_pos_iff.mpr hv) hS_inf_ℝ hW hWne
  let a : S := RestrictScalars.addEquiv ℝ ℂ S a₀
  have ha_norm : ‖a‖ = 1 := by
    change ‖a₀‖ = 1
    exact mem_sphere_zero_iff_norm.mp ha₀_sphere
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_eps : 3 * δ < ε := by linarith [min_le_left (ε / 4) (1 / 4)]
  have hex_t₀ : ∃ t₀ : Γ, 1 - δ < ‖a.1 t₀‖ := by
    by_contra hnot
    push Not at hnot
    have hle : ‖a‖ ≤ 1 - δ :=
      (CompatibleContinuousMap.norm_le_iff (sub_nonneg.mpr hδ_lt_one.le)).mpr hnot
    linarith
  obtain ⟨t₀, ht₀_norm⟩ := hex_t₀
  obtain ⟨yStar, hyStar_norm, hyStar_re⟩ := hτ.exists_tauDual_re_gt (sub_nonneg.mpr hδ_lt_one.le)
    ht₀_norm
  let U : Set Γ := { t : Γ | 1 - δ < (yStar (a.1 t)).re }
  have hU_open : IsOpen U := by
    rw [show U = { t : Γ | 1 - δ < (CompatibleContinuousMap.postcompDual yStar a.1 t).re } from
      Set.ext fun t ↦ by dsimp only [U]; simp]
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp (CompatibleContinuousMap.postcompDual yStar a.1).continuous)
  obtain ⟨Uₙ, hUₙ_prop, hUₙ_disj⟩ :=
    exists_seq_pairwiseDisjoint_open_subset hNoIso hU_open ⟨t₀, hyStar_re⟩
  have hchoq_dense : Dense (FunctionAlgebra.choquetBoundary A) := by
    rw [dense_iff_closure_eq,
      ← FunctionAlgebra.shilovBoundary_eq_closure_choquetBoundary hS.isUniformAlgebra]
    exact hShilov
  let δₙ : ℕ → ℝ := fun n ↦ δ / 2 ^ (n + 2)
  have hδₙ_pos : ∀ n : ℕ, 0 < δₙ n := fun n ↦ by positivity
  have hδₙ_lt_one : ∀ n : ℕ, δₙ n < 1 := fun n ↦ by
    have h2 : (1 : ℝ) ≤ 2 ^ (n + 2) := by exact_mod_cast Nat.one_le_two_pow
    have hle : δ / 2 ^ (n + 2) ≤ δ / 1 := div_le_div_of_nonneg_left hδ_pos.le zero_lt_one h2
    linarith
  have hury : ∀ n : ℕ, ∃ φ ∈ A, ∃ tₙ ∈ Uₙ n ∩ FunctionAlgebra.choquetBoundary A,
      φ tₙ = 1 ∧ ‖φ‖ = 1 ∧ (∀ t ∈ (Uₙ n)ᶜ, ‖φ t‖ < δₙ n) ∧
        ∀ t : Γ, ‖φ t‖ + (1 - δₙ n) * ‖1 - φ t‖ ≤ 1 := fun n ↦ by
    obtain ⟨φ, hφA, tₙ, htₙ, hφtₙ, hφnorm, hφlt, _, hφineq⟩ :=
      FunctionAlgebra.urysohn_strongBoundary hS.isUniformAlgebra (hUₙ_prop n).1
        (hchoq_dense.inter_open_nonempty (Uₙ n) (hUₙ_prop n).1 (hUₙ_prop n).2.1)
        (hδₙ_pos n) (hδₙ_lt_one n)
    exact ⟨φ, hφA, tₙ, htₙ, hφtₙ, hφnorm, hφlt, hφineq⟩
  choose φ hφA tₙ htₙU hφtₙ hφnorm hφlt hφineq using hury
  let cₙ : ℕ → ℝ := fun n ↦ 1 + δ / 2 ^ n
  have hcₙ_pos : ∀ n : ℕ, 0 < cₙ n := fun n ↦ by positivity
  let gₙ : ℕ → A := fun n ↦ 1 - (2 : ℂ) • ⟨φ n, hφA n⟩
  have hgₙ_norm : ∀ n : ℕ, ‖gₙ n‖ ≤ cₙ n := fun n ↦ by
    change ‖(gₙ n : C(Γ, ℂ))‖ ≤ cₙ n
    refine (ContinuousMap.norm_le _ (hcₙ_pos n).le).mpr fun t ↦ ?_
    let z : ℂ := φ n t
    have hz1 : ‖z‖ ≤ 1 := (φ n).norm_coe_le_norm t |>.trans_eq (hφnorm n)
    have h1z : ‖1 - z‖ ≤ 2 := (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)
    have hsplit : (gₙ n : C(Γ, ℂ)) t =
        ((1 - δₙ n : ℝ) : ℂ) * (1 - z) - z + ((δₙ n : ℝ) : ℂ) * (1 - z) := by
      change 1 - 2 * z = _; push_cast; ring
    have htri1 := norm_add_le (((1 - δₙ n : ℝ) : ℂ) * (1 - z) - z) (((δₙ n : ℝ) : ℂ) * (1 - z))
    have htri2 := norm_sub_le (((1 - δₙ n : ℝ) : ℂ) * (1 - z)) z
    have hn1 : ‖((1 - δₙ n : ℝ) : ℂ) * (1 - z)‖ = (1 - δₙ n) * ‖1 - z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hδₙ_lt_one n).le)]
    have hn2 : ‖((δₙ n : ℝ) : ℂ) * (1 - z)‖ = δₙ n * ‖1 - z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hδₙ_pos n).le]
    have hineq : ‖z‖ + (1 - δₙ n) * ‖1 - z‖ ≤ 1 := hφineq n t
    have hprod : δₙ n * ‖1 - z‖ ≤ 2 * δₙ n := by nlinarith [(hδₙ_pos n).le, h1z]
    have h2δ : 2 * δₙ n ≤ δ / 2 ^ n := by
      dsimp only [δₙ]
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      have heq : 2 * (δ / 2 ^ (n + 2)) = (δ / 2 ^ n) / 2 := by rw [pow_add, pow_two]; ring
      linarith [div_nonneg hδ_pos.le hpos.le]
    rw [hsplit]; linarith
  let hₙ : ℕ → A := fun n ↦ ((cₙ n)⁻¹ : ℂ) • gₙ n
  have hhₙ_norm : ∀ n : ℕ, ‖hₙ n‖ ≤ 1 := fun n ↦ by
    change ‖((cₙ n)⁻¹ : ℂ) • (gₙ n : C(Γ, ℂ))‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hcₙ_pos n).le]
    exact (mul_le_mul_of_nonneg_left (hgₙ_norm n) (inv_nonneg.mpr (hcₙ_pos n).le)).trans_eq
      (inv_mul_cancel₀ (hcₙ_pos n).ne')
  have hhₙ_pt : ∀ t : Γ, Tendsto (fun n : ℕ ↦ (hₙ n : C(Γ, ℂ)) t) atTop (𝓝 1) := fun t ↦ by
    have hev_out : ∀ᶠ n in atTop, t ∈ (Uₙ n)ᶜ := by
      by_cases hex : ∃ n₀ : ℕ, t ∈ Uₙ n₀
      · obtain ⟨n₀, hn₀⟩ := hex
        exact eventually_atTop.mpr ⟨n₀ + 1, fun n hn htU ↦
          (hUₙ_disj (by omega : n₀ ≠ n)).le_bot ⟨hn₀, htU⟩⟩
      · push Not at hex; exact Filter.Eventually.of_forall hex
    have hpow_zero : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hφ_zero : Tendsto (fun n : ℕ ↦ φ n t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hpow_zero.const_mul (δ / 4))
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hev_out] with n hn
      refine (hφlt n t hn).le.trans_eq ?_
      dsimp only [δₙ]
      rw [pow_add, pow_two, div_eq_mul_inv, mul_inv, ← inv_pow]
      ring
    have hc_tend : Tendsto (fun n : ℕ ↦ ((cₙ n)⁻¹ : ℂ)) atTop (𝓝 1) := by
      have hc_real : Tendsto cₙ atTop (𝓝 1) := by
        have hc_eq : cₙ = fun n : ℕ ↦ 1 + δ * (2⁻¹ : ℝ) ^ n := funext fun n ↦ by
          dsimp only [cₙ]
          rw [div_eq_mul_inv, ← inv_pow]
        rw [hc_eq]
        simpa using tendsto_const_nhds.add (hpow_zero.const_mul δ)
      simpa [Function.comp_def, Complex.ofReal_inv] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hc_real.inv₀ one_ne_zero)
    have hg_tend : Tendsto (fun n : ℕ ↦ (gₙ n : C(Γ, ℂ)) t) atTop (𝓝 1) := by
      simpa [gₙ] using tendsto_const_nhds.sub (hφ_zero.const_mul (2 : ℂ))
    simpa [hₙ, mul_one] using hc_tend.mul hg_tend
  let bₙ : ℕ → S := fun n ↦
    ⟨CompatibleContinuousMap.pointwiseSMul (hₙ n).1 a.1, hS.smul_mem (hₙ n).2 a.2⟩
  have hevW : ∀ᶠ n in atTop,
      toWeakSpace ℝ (RestrictScalars ℝ ℂ S)
        ((RestrictScalars.addEquiv ℝ ℂ S).symm (bₙ n)) ∈ W := by
    have ha_symm : (RestrictScalars.addEquiv ℝ ℂ S).symm a = a₀ :=
      (RestrictScalars.addEquiv ℝ ℂ S).symm_apply_apply a₀
    refine eventually_mem_weakOpen_of_forall_dual (fun _ hv ↦ norm_pos_iff.mpr hv) hW
      (ha_symm ▸ ha₀W) fun F ↦ ?_
    have hF_cont : Continuous fun u : S ↦ F ((RestrictScalars.addEquiv ℝ ℂ S).symm u) :=
      F.continuous.comp (AddMonoidHomClass.continuous_of_bound
        ((RestrictScalars.addEquiv ℝ ℂ S).symm.toAddMonoidHom) 1 fun x ↦ by
          rw [one_mul]; exact le_rfl)
    simpa [bₙ, ha_symm] using weakTendsto_smul_of_bounded_pointwise hS hhₙ_norm hhₙ_pt a
      (fun u ↦ F ((RestrictScalars.addEquiv ℝ ℂ S).symm u))
      (fun x y ↦ by rw [map_add, map_add])
      (fun r x ↦ F.map_smul r ((RestrictScalars.addEquiv ℝ ℂ S).symm x)) hF_cont
  obtain ⟨n, hnW⟩ := hevW.exists
  have hbₙ_ball : (RestrictScalars.addEquiv ℝ ℂ S).symm (bₙ n) ∈
      Metric.closedBall (0 : RestrictScalars ℝ ℂ S) 1 := by
    rw [mem_closedBall_zero_iff]
    change ‖bₙ n‖ ≤ 1
    calc ‖bₙ n‖ = ‖CompatibleContinuousMap.pointwiseSMul (hₙ n).1 a.1‖ := rfl
      _ ≤ ‖(hₙ n : C(Γ, ℂ))‖ * ‖a.1‖ := CompatibleContinuousMap.norm_pointwiseSMul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hhₙ_norm n) ha_norm.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨a₀, ⟨ha₀W, sphere_subset_closedBall ha₀_sphere⟩,
    (RestrictScalars.addEquiv ℝ ℂ S).symm (bₙ n), ⟨hnW, hbₙ_ball⟩, ?_⟩
  have htn_val : (hₙ n : C(Γ, ℂ)) (tₙ n) = -((cₙ n)⁻¹ : ℂ) := by
    change ((cₙ n)⁻¹ : ℂ) * (1 - 2 * φ n (tₙ n)) = _
    rw [hφtₙ n]; ring
  have h1_sub : ‖1 - (hₙ n : C(Γ, ℂ)) (tₙ n)‖ = (2 + δ / 2 ^ n) / (1 + δ / 2 ^ n) := by
    rw [htn_val, sub_neg_eq_add]
    have hR : (1 : ℝ) + (cₙ n)⁻¹ = (2 + δ / 2 ^ n) / (1 + δ / 2 ^ n) := by
      dsimp only [cₙ]
      rw [inv_eq_one_div, one_add_div (hcₙ_pos n).ne']
      ring
    have heq : (1 : ℂ) + ((cₙ n)⁻¹ : ℂ) = (((2 + δ / 2 ^ n) / (1 + δ / 2 ^ n) : ℝ) : ℂ) := by
      exact_mod_cast hR
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hatₙ : 1 - δ < ‖a.1 (tₙ n)‖ := by
    have hy_re : 1 - δ < (yStar (a.1 (tₙ n))).re := (hUₙ_prop n).2.2 (htₙU n).1
    have hnorm_y : (yStar (a.1 (tₙ n))).re ≤ ‖yStar (a.1 (tₙ n))‖ := Complex.re_le_norm _
    have hle_op : ‖yStar (a.1 (tₙ n))‖ ≤ 1 * ‖a.1 (tₙ n)‖ := by
      simpa [hyStar_norm] using yStar.le_opNorm (a.1 (tₙ n))
    linarith
  have hfrac_ge : 2 - δ ≤ (2 + δ / 2 ^ n) / (1 + δ / 2 ^ n) := by
    rw [le_div_iff₀ (hcₙ_pos n)]
    have h2 : (1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_two_pow
    nlinarith [div_le_self hδ_pos.le h2]
  have hdiff_ge : 2 - 3 * δ < ‖a.1 (tₙ n) - (bₙ n).1 (tₙ n)‖ := by
    have hpt_eq : a.1 (tₙ n) - (bₙ n).1 (tₙ n) =
        (1 - (hₙ n : C(Γ, ℂ)) (tₙ n)) • a.1 (tₙ n) := by
      dsimp only [bₙ]; rw [CompatibleContinuousMap.pointwiseSMul_apply, sub_smul, one_smul]
    rw [hpt_eq, norm_smul, h1_sub]
    have hmul := mul_lt_mul' hfrac_ge hatₙ (by linarith) (by positivity)
    nlinarith [sq_nonneg δ]
  have hnorm_ge : ‖a.1 (tₙ n) - (bₙ n).1 (tₙ n)‖ ≤
      ‖a₀ - (RestrictScalars.addEquiv ℝ ℂ S).symm (bₙ n)‖ :=
    (a.1 - (bₙ n).1).norm_apply_le_norm (tₙ n)
  linarith

private lemma isVectorFunctionSpace_hasD2P_infIsolated {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {τ : TopologicalSpace X} {hτ : IsCompatibleDualPair X τ}
    {S : Submodule ℂ (CompatibleContinuousMap K τ hτ)} {A : Subalgebra ℂ C(K, ℂ)}
    (hS : IsVectorFunctionSpace S A) (hInf : ¬ FiniteDimensional ℂ A)
    (hIsoInf : { t : FunctionAlgebra.shilovBoundary A | IsOpen ({t} : Set _) }.Infinite) :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ S) := by
  have : Nonempty K := FunctionAlgebra.nonempty_of_infiniteDimensional_continuousSubalgebra A hInf
  let Γ := FunctionAlgebra.shilovBoundary A
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  let S_Γ := restrictShilovSubmodule S A
  let A_Γ := FunctionAlgebra.restrictSubalgebra A Γ
  have hS_Γ : IsVectorFunctionSpace S_Γ A_Γ := isVectorFunctionSpace_restrictShilov hS
  have e_res : RestrictScalars ℝ ℂ S ≃ₗᵢ[ℝ] RestrictScalars ℝ ℂ S_Γ :=
    restrictScalarsLIE (restrictShilovEquiv hS)
  rw [PaperLib.LinearIsometryEquiv.hasD2P_iff e_res, NormedSpace.hasD2P_iff_forall_lt]
  intro W hW hWne ε hε
  have _ : Infinite { t : Γ | IsOpen ({t} : Set Γ) } := hIsoInf.to_subtype
  let emb := Infinite.natEmbedding { t : Γ | IsOpen ({t} : Set Γ) }
  let t : ℕ → Γ := fun n ↦ (emb n).1
  have ht_inj : Function.Injective t := Subtype.val_injective.comp emb.injective
  have ht_mem : ∀ n : ℕ, IsOpen ({t n} : Set Γ) := fun n ↦ (emb n).2
  have hcl : ∃ t₀ : Γ, ClusterPt t₀ (Filter.map t atTop) :=
    exists_clusterPt_of_compactSpace (Filter.map t atTop)
  obtain ⟨t₀, ht₀⟩ := hcl
  obtain ⟨a₀, ha₀W, ha₀_ball⟩ := hWne
  let b₀ : S_Γ := RestrictScalars.addEquiv ℝ ℂ S_Γ a₀
  have hb₀_ball : ‖b₀‖ ≤ 1 := by
    change ‖a₀‖ ≤ 1
    exact mem_closedBall_zero_iff.mp ha₀_ball
  obtain ⟨a, haW, ha_ball, ha_t₀⟩ : ∃ a : S_Γ,
      toWeakSpace ℝ (RestrictScalars ℝ ℂ S_Γ) ((RestrictScalars.addEquiv ℝ ℂ S_Γ).symm a) ∈ W ∧
        ‖a‖ ≤ 1 ∧ a.1 t₀ ≠ 0 := by
    by_cases h0 : b₀.1 t₀ ≠ 0
    · refine ⟨b₀, ?_, hb₀_ball, h0⟩
      rw [show (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm b₀ = a₀ from
        (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm_apply_apply a₀]
      exact ha₀W
    · have h1 : (1 : C(Γ, ℂ)) ∈ baseAlgebraSet S_Γ := by
        rw [← hS_Γ.baseAlgebra]
        exact A_Γ.one_mem
      obtain ⟨f₀, hf₀, y₀, hy₀⟩ := (mem_baseAlgebraSet_iff S_Γ 1).mp h1
      have hf₀_ne0 : f₀ ≠ 0 := fun hzero ↦ by
        have ht := congrArg (fun φ : C(Γ, ℂ) ↦ φ t₀) hy₀
        rw [CompatibleContinuousMap.postcompDual_apply, hzero] at ht
        simp at ht
      have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne0
      let g₀ : S_Γ := ((‖f₀‖⁻¹ : ℝ) : ℂ) • ⟨f₀, hf₀⟩
      have hg₀_norm : ‖g₀‖ = 1 := by
        change ‖((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀‖ = 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le),
          inv_mul_cancel₀ hf₀_pos.ne']
      have hg₀_t₀ : g₀.1 t₀ ≠ 0 := fun hzero ↦ by
        have ht := congrArg (fun φ : C(Γ, ℂ) ↦ φ t₀) hy₀
        rw [CompatibleContinuousMap.postcompDual_apply] at ht
        have hf0_t₀ : f₀ t₀ = 0 :=
          (smul_eq_zero.mp (hzero : ((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀ t₀ = 0)).resolve_left
            (Complex.ofReal_ne_zero.mpr (inv_ne_zero hf₀_pos.ne'))
        rw [hf0_t₀, map_zero] at ht
        exact zero_ne_one ht
      let path : ℝ → RestrictScalars ℝ ℂ S_Γ := fun r ↦
        (1 - r) • a₀ + r • (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm g₀
      have hweak_cont : Continuous (toWeakSpace ℝ (RestrictScalars ℝ ℂ S_Γ)) :=
        WeakBilin.continuous_of_continuous_eval _ fun F ↦ F.continuous
      have hpath_cont : Continuous
          (fun r : ℝ ↦ toWeakSpace ℝ (RestrictScalars ℝ ℂ S_Γ) (path r)) :=
        hweak_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
      have hpath0 : toWeakSpace ℝ (RestrictScalars ℝ ℂ S_Γ) (path 0) ∈ W := by
        rw [show path 0 = a₀ by dsimp only [path]; rw [sub_zero, one_smul, zero_smul, add_zero]]
        exact ha₀W
      have hW_nhds : (fun r : ℝ ↦ toWeakSpace ℝ (RestrictScalars ℝ ℂ S_Γ) (path r)) ⁻¹' W ∈
          𝓝 (0 : ℝ) := hpath_cont.continuousAt.preimage_mem_nhds (hW.mem_nhds hpath0)
      have hmem_gt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧
          toWeakSpace ℝ (RestrictScalars ℝ ℂ S_Γ) (path r) ∈ W :=
        Filter.inter_mem (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
          (nhdsWithin_le_nhds hW_nhds)
      obtain ⟨r, hr_mem, hrW⟩ := hmem_gt.exists
      let a : S_Γ := RestrictScalars.addEquiv ℝ ℂ S_Γ (path r)
      have ha_norm : ‖a‖ ≤ 1 := by
        change ‖path r‖ ≤ 1
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr_mem.2.le),
          Real.norm_of_nonneg hr_mem.1.le]
        change (1 - r) * ‖b₀‖ + r * ‖g₀‖ ≤ 1
        rw [hg₀_norm, mul_one]
        nlinarith [hb₀_ball, hr_mem.1.le, hr_mem.2.le]
      have hat₀ : a.1 t₀ ≠ 0 := by
        have hb₀_zero : b₀.1 t₀ = 0 := not_not.mp h0
        have ha_eq : a.1 t₀ = (1 - r) • b₀.1 t₀ + r • g₀.1 t₀ := by
          change (RestrictScalars.addEquiv ℝ ℂ S_Γ
            ((1 - r) • a₀ + r • (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm g₀)).1 t₀ = _
          rw [map_add]; rfl
        rw [ha_eq, hb₀_zero, smul_zero, zero_add]
        exact smul_ne_zero hr_mem.1.ne' hg₀_t₀
      refine ⟨a, ?_, ha_norm, hat₀⟩
      rw [show (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm a = path r from
        (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm_apply_apply _]
      exact hrW
  obtain ⟨U, V, hU_open, hV_open, h0U, haV, hUV⟩ :=
    (@t2_separation X τ hτ.t2Space 0 (a.1 t₀) ha_t₀.symm)
  obtain ⟨δ, hδ_pos, hballU⟩ := Metric.isOpen_iff.mp (hτ.norm_le_top U hU_open) 0 h0U
  have hV_delta : ∀ x ∈ V, δ ≤ ‖x‖ := fun x hxV ↦ by
    by_contra hlt
    push Not at hlt
    exact hUV.le_bot ⟨hballU (mem_ball_zero_iff.mpr hlt), hxV⟩
  have hpre_open : IsOpen (a.1 ⁻¹' V) :=
    @Continuous.isOpen_preimage Γ X _ τ a.1 a.1.continuous V hV_open
  have hfreq : ∀ M : ℕ, ∃ k ≥ M, a.1 (t k) ∈ V := fun M ↦ by
    have hinf_freq := (clusterPt_iff_frequently.mp ht₀) _ (hpre_open.mem_nhds haV)
    rw [Filter.frequently_map, Filter.frequently_atTop] at hinf_freq
    exact hinf_freq M
  let σ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ k ↦ (hfreq (k + 1)).choose)
  have hσ_strictMono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun n ↦ (hfreq (σ n + 1)).choose_spec.1
  have hσ_mem : ∀ n : ℕ, a.1 (t (σ n)) ∈ V := fun n ↦ by
    induction n with
    | zero => exact (hfreq 0).choose_spec.2
    | succ n _ => exact (hfreq (σ n + 1)).choose_spec.2
  have hσ_delta : ∀ n : ℕ, δ ≤ ‖a.1 (t (σ n))‖ := fun n ↦ hV_delta _ (hσ_mem n)
  let s : ℕ → Γ := fun n ↦ t (σ n)
  have hs_inj : Function.Injective s := ht_inj.comp hσ_strictMono.injective
  have hpeak : ∀ n : ℕ, ∃ φ ∈ A_Γ, (φ : C(Γ, ℂ)) (s n) = 1 ∧ ‖φ‖ = 1 ∧
      ∀ x : Γ, x ≠ s n → (φ : C(Γ, ℂ)) x = 0 := fun n ↦
    exists_peak_isolated_of_restrictShilov hS.isUniformAlgebra (ht_mem (σ n))
  choose φ hφA hφ_self hφ_norm hφ_out using hpeak
  let c₁ : ℕ → ℂ := fun n ↦ ((‖a.1 (s n)‖⁻¹ - 1 : ℝ) : ℂ)
  let c₂ : ℕ → ℂ := fun n ↦ ((-‖a.1 (s (n + 1))‖⁻¹ - 1 : ℝ) : ℂ)
  let gₙ : ℕ → A_Γ := fun n ↦ 1 + c₁ n • ⟨φ n, hφA n⟩ + c₂ n • ⟨φ (n + 1), hφA (n + 1)⟩
  have hgₙ_self : ∀ n : ℕ, (gₙ n : C(Γ, ℂ)) (s n) = ((‖a.1 (s n)‖⁻¹ : ℝ) : ℂ) := fun n ↦ by
    have hne : s n ≠ s (n + 1) := hs_inj.ne (Nat.lt_succ_self n).ne
    change 1 + c₁ n * φ n (s n) + c₂ n * φ (n + 1) (s n) = _
    rw [hφ_self n, hφ_out (n + 1) (s n) hne, mul_one, mul_zero, add_zero]
    dsimp only [c₁]; push_cast; ring
  have hgₙ_next : ∀ n : ℕ, (gₙ n : C(Γ, ℂ)) (s (n + 1)) = ((-‖a.1 (s (n + 1))‖⁻¹ : ℝ) : ℂ) :=
    fun n ↦ by
    have hne : s (n + 1) ≠ s n := hs_inj.ne (Nat.lt_succ_self n).ne'
    change 1 + c₁ n * φ n (s (n + 1)) + c₂ n * φ (n + 1) (s (n + 1)) = _
    rw [hφ_out n (s (n + 1)) hne, hφ_self (n + 1), mul_zero, add_zero, mul_one]
    dsimp only [c₂]; push_cast; ring
  have hgₙ_out : ∀ (n : ℕ) (x : Γ), x ≠ s n → x ≠ s (n + 1) → (gₙ n : C(Γ, ℂ)) x = 1 :=
    fun n x hx1 hx2 ↦ by
    change 1 + c₁ n * φ n x + c₂ n * φ (n + 1) x = 1
    rw [hφ_out n x hx1, hφ_out (n + 1) x hx2, mul_zero, mul_zero, add_zero, add_zero]
  have hgₙ_norm : ∀ n : ℕ, ‖gₙ n‖ ≤ 1 + 1 / δ := fun n ↦ by
    change ‖(gₙ n : C(Γ, ℂ))‖ ≤ 1 + 1 / δ
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    by_cases hx1 : x = s n
    · rw [hx1, hgₙ_self n, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinv : ‖a.1 (s n)‖⁻¹ ≤ 1 / δ := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hδ_pos (hσ_delta n)
      linarith
    · by_cases hx2 : x = s (n + 1)
      · rw [hx2, hgₙ_next n, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
        have hinv : ‖a.1 (s (n + 1))‖⁻¹ ≤ 1 / δ := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hδ_pos (hσ_delta (n + 1))
        linarith
      · rw [hgₙ_out n x hx1 hx2, norm_one]
        linarith [div_nonneg zero_le_one hδ_pos.le]
  have hgₙ_pt : ∀ x : Γ, Tendsto (fun n : ℕ ↦ (gₙ n : C(Γ, ℂ)) x) atTop (𝓝 1) := fun x ↦ by
    have hev : ∀ᶠ n in atTop, (gₙ n : C(Γ, ℂ)) x = 1 := by
      by_cases hex : ∃ k : ℕ, s k = x
      · obtain ⟨k, hk⟩ := hex
        refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ hgₙ_out n x ?_ ?_⟩
        · intro h
          have hk_eq : k = n := hs_inj (hk.trans h)
          omega
        · intro h
          have hk_eq : k = n + 1 := hs_inj (hk.trans h)
          omega
      · push Not at hex
        exact Filter.Eventually.of_forall fun n ↦
          hgₙ_out n x (fun h ↦ hex n h.symm) (fun h ↦ hex (n + 1) h.symm)
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  let bₙ : ℕ → S_Γ := fun n ↦
    ⟨CompatibleContinuousMap.pointwiseSMul (gₙ n).1 a.1, hS_Γ.smul_mem (gₙ n).2 a.2⟩
  have hbₙ_ball : ∀ n : ℕ, (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm (bₙ n) ∈
      Metric.closedBall (0 : RestrictScalars ℝ ℂ S_Γ) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    change ‖bₙ n‖ ≤ 1
    refine (CompatibleContinuousMap.norm_le_iff zero_le_one).mpr fun x ↦ ?_
    change ‖(CompatibleContinuousMap.pointwiseSMul (gₙ n).1 a.1) x‖ ≤ 1
    rw [CompatibleContinuousMap.pointwiseSMul_apply, norm_smul]
    by_cases hx1 : x = s n
    · rw [hx1, hgₙ_self n, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_cancel₀ (lt_of_lt_of_le hδ_pos (hσ_delta n)).ne').le
    · by_cases hx2 : x = s (n + 1)
      · rw [hx2, hgₙ_next n, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
        exact (inv_mul_cancel₀ (lt_of_lt_of_le hδ_pos (hσ_delta (n + 1))).ne').le
      · rw [hgₙ_out n x hx1 hx2, norm_one, one_mul]
        exact (a.1.norm_apply_le_norm x).trans ha_ball
  have hev_W : ∀ᶠ n in atTop,
      toWeakSpace ℝ (RestrictScalars ℝ ℂ S_Γ)
        ((RestrictScalars.addEquiv ℝ ℂ S_Γ).symm (bₙ n)) ∈ W := by
    refine eventually_mem_weakOpen_of_forall_dual (fun _ hv ↦ norm_pos_iff.mpr hv) hW haW
      fun F ↦ ?_
    have hF_cont : Continuous fun u : S_Γ ↦ F ((RestrictScalars.addEquiv ℝ ℂ S_Γ).symm u) :=
      F.continuous.comp (AddMonoidHomClass.continuous_of_bound
        ((RestrictScalars.addEquiv ℝ ℂ S_Γ).symm.toAddMonoidHom) 1 fun x ↦ by
          rw [one_mul]; exact le_rfl)
    exact weakTendsto_smul_of_bounded_pointwise hS_Γ hgₙ_norm hgₙ_pt a
      (fun u ↦ F ((RestrictScalars.addEquiv ℝ ℂ S_Γ).symm u))
      (fun x y ↦ by rw [map_add, map_add])
      (fun r x ↦ F.map_smul r ((RestrictScalars.addEquiv ℝ ℂ S_Γ).symm x)) hF_cont
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_W
  refine ⟨(RestrictScalars.addEquiv ℝ ℂ S_Γ).symm (bₙ (N + 1)),
    ⟨hN (N + 1) (Nat.le_succ N), hbₙ_ball (N + 1)⟩,
    (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm (bₙ N), ⟨hN N le_rfl, hbₙ_ball N⟩, ?_⟩
  have hdiff_pt : ‖(bₙ (N + 1)).1 (s (N + 1)) - (bₙ N).1 (s (N + 1))‖ = 2 := by
    dsimp only [bₙ]
    rw [CompatibleContinuousMap.pointwiseSMul_apply, CompatibleContinuousMap.pointwiseSMul_apply,
      hgₙ_self (N + 1), hgₙ_next N, ← sub_smul, norm_smul]
    have hcoeff : (((‖a.1 (s (N + 1))‖⁻¹ : ℝ) : ℂ) - ((-‖a.1 (s (N + 1))‖⁻¹ : ℝ) : ℂ)) =
        (((2 * ‖a.1 (s (N + 1))‖⁻¹ : ℝ) : ℂ)) := by push_cast; ring
    rw [hcoeff, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc,
      inv_mul_cancel₀ (lt_of_lt_of_le hδ_pos (hσ_delta (N + 1))).ne', mul_one]
  have hnorm_ge : ‖(bₙ (N + 1)).1 (s (N + 1)) - (bₙ N).1 (s (N + 1))‖ ≤
      ‖(RestrictScalars.addEquiv ℝ ℂ S_Γ).symm (bₙ (N + 1)) -
        (RestrictScalars.addEquiv ℝ ℂ S_Γ).symm (bₙ N)‖ :=
    ((bₙ (N + 1)).1 - (bₙ N).1).norm_apply_le_norm (s (N + 1))
  linarith

private lemma isClosed_restrictSubalgebra_of_cutoff {Γ : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] {A_Γ : Subalgebra ℂ C(Γ, ℂ)}
    (hA_unif : FunctionAlgebra.IsUniformAlgebra A_Γ) {Γ₁ : Set Γ}
    [CompactSpace (Γ₁ᶜ : Set Γ)] {e₂ : A_Γ}
    (he₂_mem : ∀ s : Γ, s ∈ Γ₁ → (e₂ : C(Γ, ℂ)) s = 0)
    (he₂_notMem : ∀ s : Γ, s ∉ Γ₁ → (e₂ : C(Γ, ℂ)) s = 1) :
    IsClosed (FunctionAlgebra.restrictSubalgebra A_Γ Γ₁ᶜ : Set C((Γ₁ᶜ : Set Γ), ℂ)) := by
  classical
  let Γ₂ : Set Γ := Γ₁ᶜ
  let A₂ := FunctionAlgebra.restrictSubalgebra A_Γ Γ₂
  refine (completeSpace_coe_iff_isComplete.mp
    (Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_)).isClosed
  have hext : ∀ n : ℕ, ∃ ψ ∈ A_Γ,
      ψ.comp ⟨Subtype.val, continuous_subtype_val⟩ = (u n : C(Γ₂, ℂ)) := fun n ↦
    (FunctionAlgebra.mem_restrictSubalgebra_iff A_Γ Γ₂ (u n).1).mp (u n).2
  choose ψ hψA hψu using hext
  let ψSeq : ℕ → A_Γ := fun n ↦ e₂ * ⟨ψ n, hψA n⟩
  have hψSeq_dist : ∀ m n : ℕ, ‖ψSeq m - ψSeq n‖ = ‖u m - u n‖ := fun m n ↦ by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s ↦ ?_
      by_cases hs : s ∈ Γ₁
      · change ‖(e₂ : C(Γ, ℂ)) s * ψ m s - (e₂ : C(Γ, ℂ)) s * ψ n s‖ ≤ _
        rw [he₂_mem s hs, zero_mul, zero_mul, sub_self, norm_zero]
        exact norm_nonneg _
      · change ‖(e₂ : C(Γ, ℂ)) s * ψ m s - (e₂ : C(Γ, ℂ)) s * ψ n s‖ ≤ _
        rw [he₂_notMem s hs, one_mul, one_mul]
        have hsub : ψ m s - ψ n s =
            ((u m : C(Γ₂, ℂ)) ⟨s, hs⟩ - (u n : C(Γ₂, ℂ)) ⟨s, hs⟩) := by
          rw [← hψu m, ← hψu n]; rfl
        rw [hsub]
        exact (u m - u n : C(Γ₂, ℂ)).norm_coe_le_norm ⟨s, hs⟩
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s ↦ ?_
      have hsub : (u m : C(Γ₂, ℂ)) s - (u n : C(Γ₂, ℂ)) s =
          (ψSeq m - ψSeq n : C(Γ, ℂ)) s.1 := by
        change (u m : C(Γ₂, ℂ)) s - (u n : C(Γ₂, ℂ)) s =
          (e₂ : C(Γ, ℂ)) s.1 * ψ m s.1 - (e₂ : C(Γ, ℂ)) s.1 * ψ n s.1
        rw [he₂_notMem s.1 s.2, one_mul, one_mul, ← hψu m, ← hψu n]; rfl
      change ‖(u m : C(Γ₂, ℂ)) s - (u n : C(Γ₂, ℂ)) s‖ ≤ ‖(ψSeq m - ψSeq n : C(Γ, ℂ))‖
      rw [hsub]
      exact (ψSeq m - ψSeq n : C(Γ, ℂ)).norm_coe_le_norm s.1
  have hψSeq_cauchy : CauchySeq ψSeq := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε' hε'
    obtain ⟨N, hN⟩ := hu ε' hε'
    exact ⟨N, fun m hm n hn ↦ by simpa [dist_eq_norm, hψSeq_dist m n] using hN m hm n hn⟩
  have : CompleteSpace A_Γ := hA_unif.completeSpace
  obtain ⟨φ_lim, hφ_lim⟩ := cauchySeq_tendsto_of_complete hψSeq_cauchy
  let resA : A_Γ →L[ℂ] A₂ :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦
          ⟨φ.1.comp ⟨Subtype.val, continuous_subtype_val⟩,
            (FunctionAlgebra.mem_restrictSubalgebra_iff A_Γ Γ₂ _).mpr ⟨φ.1, φ.2, rfl⟩⟩
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
      1 fun φ ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s ↦ φ.1.norm_coe_le_norm s.1
  have hres_lim := resA.continuous.continuousAt.tendsto.comp hφ_lim
  have hres_eq : (fun n : ℕ ↦ resA (ψSeq n)) = u := by
    ext n s
    change (e₂ : C(Γ, ℂ)) s.1 * ψ n s.1 = (u n : C(Γ₂, ℂ)) s
    rw [he₂_notMem s.1 s.2, one_mul, ← hψu n]; rfl
  rw [show (⇑resA ∘ ψSeq) = u from hres_eq] at hres_lim
  exact ⟨resA φ_lim, hres_lim⟩

private lemma isClosed_restrictBoundarySubmodule_of_cutoff {Γ X : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {τ : TopologicalSpace X} {hτ : IsCompatibleDualPair X τ}
    {S_Γ : Submodule ℂ (CompatibleContinuousMap Γ τ hτ)} {A_Γ : Subalgebra ℂ C(Γ, ℂ)}
    (hS_Γ : IsVectorFunctionSpace S_Γ A_Γ) {Γ₁ : Set Γ} (hΓ₂_closed : IsClosed Γ₁ᶜ) {e₂ : A_Γ}
    (he₂_mem : ∀ s : Γ, s ∈ Γ₁ → (e₂ : C(Γ, ℂ)) s = 0)
    (he₂_notMem : ∀ s : Γ, s ∉ Γ₁ → (e₂ : C(Γ, ℂ)) s = 1) :
    IsClosed (restrictBoundarySubmodule S_Γ hΓ₂_closed :
      Set (@CompatibleContinuousMap (Γ₁ᶜ : Set Γ) X _
        (isCompact_iff_compactSpace.mp hΓ₂_closed.isCompact) _ _ τ hτ)) := by
  classical
  have : CompactSpace (Γ₁ᶜ : Set Γ) := isCompact_iff_compactSpace.mp hΓ₂_closed.isCompact
  let C := restrictBoundarySubmodule S_Γ hΓ₂_closed
  refine (completeSpace_coe_iff_isComplete.mp
    (Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_)).isClosed
  have hext : ∀ n : ℕ, ∃ f ∈ S_Γ,
      CompatibleContinuousMap.restrict hΓ₂_closed f = (u n).1 := fun n ↦
    (mem_restrictBoundarySubmodule_iff S_Γ hΓ₂_closed (u n).1).mp (u n).2
  choose f hfS hfu using hext
  let fSeq : ℕ → S_Γ := fun n ↦ ⟨CompatibleContinuousMap.pointwiseSMul e₂.1 (f n),
    hS_Γ.smul_mem e₂.2 (hfS n)⟩
  have hfSeq_dist : ∀ m n : ℕ, ‖fSeq m - fSeq n‖ = ‖u m - u n‖ := fun m n ↦ by
    refine le_antisymm ?_ ?_
    · refine (CompatibleContinuousMap.norm_le_iff (norm_nonneg _)).mpr fun s ↦ ?_
      change ‖((fSeq m).1 - (fSeq n).1) s‖ ≤ ‖u m - u n‖
      rw [CompatibleContinuousMap.sub_apply]
      dsimp only [fSeq]
      rw [CompatibleContinuousMap.pointwiseSMul_apply,
        CompatibleContinuousMap.pointwiseSMul_apply]
      by_cases hs : s ∈ Γ₁
      · rw [he₂_mem s hs, zero_smul, zero_smul, sub_self, norm_zero]
        exact norm_nonneg _
      · rw [he₂_notMem s hs, one_smul, one_smul]
        have hsub : f m s - f n s = (u m).1 ⟨s, hs⟩ - (u n).1 ⟨s, hs⟩ := by
          rw [← hfu m, ← hfu n, CompatibleContinuousMap.restrict_apply,
            CompatibleContinuousMap.restrict_apply]
        rw [hsub]
        exact ((u m).1 - (u n).1).norm_apply_le_norm ⟨s, hs⟩
    · refine (CompatibleContinuousMap.norm_le_iff (norm_nonneg _)).mpr fun s ↦ ?_
      have hsub : (u m).1 s - (u n).1 s = (fSeq m - fSeq n).1 s.1 := by
        change (u m).1 s - (u n).1 s = ((fSeq m).1 - (fSeq n).1) s.1
        rw [CompatibleContinuousMap.sub_apply]
        dsimp only [fSeq]
        rw [CompatibleContinuousMap.pointwiseSMul_apply,
          CompatibleContinuousMap.pointwiseSMul_apply,
          he₂_notMem s.1 s.2, one_smul, one_smul, ← hfu m, ← hfu n,
          CompatibleContinuousMap.restrict_apply, CompatibleContinuousMap.restrict_apply]
      change ‖(u m).1 s - (u n).1 s‖ ≤ ‖(fSeq m - fSeq n).1‖
      rw [hsub]
      exact (fSeq m - fSeq n).1.norm_apply_le_norm s.1
  have hfSeq_cauchy : CauchySeq fSeq := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε' hε'
    obtain ⟨N, hN⟩ := hu ε' hε'
    exact ⟨N, fun m hm n hn ↦ by simpa [dist_eq_norm, hfSeq_dist m n] using hN m hm n hn⟩
  have : CompleteSpace S_Γ := hS_Γ.completeSpace
  obtain ⟨f_lim, hf_lim⟩ := cauchySeq_tendsto_of_complete hfSeq_cauchy
  let resC : S_Γ →L[ℂ] C :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨CompatibleContinuousMap.restrict hΓ₂_closed g.1,
          (mem_restrictBoundarySubmodule_iff S_Γ hΓ₂_closed _).mpr ⟨g.1, g.2, rfl⟩⟩
        map_add' := fun g₁ g₂ ↦ Subtype.ext (CompatibleContinuousMap.ext fun s ↦ by simp)
        map_smul' := fun c g ↦ Subtype.ext (CompatibleContinuousMap.ext fun s ↦ by simp) }
      1 fun g ↦ by
        rw [one_mul]; exact CompatibleContinuousMap.norm_restrict_le hΓ₂_closed g.1
  have hres_lim := resC.continuous.continuousAt.tendsto.comp hf_lim
  have hres_eq : (fun n : ℕ ↦ resC (fSeq n)) = u := by
    ext n s
    change (CompatibleContinuousMap.restrict hΓ₂_closed
      (CompatibleContinuousMap.pointwiseSMul e₂.1 (f n))) s = (u n).1 s
    rw [CompatibleContinuousMap.restrict_apply, CompatibleContinuousMap.pointwiseSMul_apply,
      he₂_notMem s.1 s.2, one_smul, ← hfu n, CompatibleContinuousMap.restrict_apply]
  rw [show (⇑resC ∘ fSeq) = u from hres_eq] at hres_lim
  exact ⟨resC f_lim, hres_lim⟩

private lemma isVectorFunctionSpace_hasD2P_finIsolated {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {τ : TopologicalSpace X} {hτ : IsCompatibleDualPair X τ}
    {S : Submodule ℂ (CompatibleContinuousMap K τ hτ)} {A : Subalgebra ℂ C(K, ℂ)}
    (hS : IsVectorFunctionSpace S A) (hInf : ¬ FiniteDimensional ℂ A)
    (hIsoFin : { t : FunctionAlgebra.shilovBoundary A | IsOpen ({t} : Set _) }.Finite) :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ S) := by
  classical
  have : Nonempty K := FunctionAlgebra.nonempty_of_infiniteDimensional_continuousSubalgebra A hInf
  let Γ := FunctionAlgebra.shilovBoundary A
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  let S_Γ := restrictShilovSubmodule S A
  let A_Γ := FunctionAlgebra.restrictSubalgebra A Γ
  have hS_Γ : IsVectorFunctionSpace S_Γ A_Γ := isVectorFunctionSpace_restrictShilov hS
  have hA_Γ_inf : ¬ FiniteDimensional ℂ A_Γ :=
    not_finiteDimensional_restrictShilov hS.isUniformAlgebra hInf
  have hΓ_inf : Infinite Γ :=
    FunctionAlgebra.infinite_of_infiniteDimensional_continuousSubalgebra A_Γ hA_Γ_inf
  have e_res : RestrictScalars ℝ ℂ S ≃ₗᵢ[ℝ] RestrictScalars ℝ ℂ S_Γ :=
    restrictScalarsLIE (restrictShilovEquiv hS)
  rw [PaperLib.LinearIsometryEquiv.hasD2P_iff e_res]
  let Γ₁ : Set Γ := { t : Γ | IsOpen ({t} : Set Γ) }
  have hΓ₁_open : IsOpen Γ₁ := isOpen_iff_forall_mem_open.mpr fun t ht ↦
    ⟨{t}, Set.singleton_subset_iff.mpr ht, ht, Set.mem_singleton t⟩
  have hΓ₁_closed : IsClosed Γ₁ := hIsoFin.isClosed
  let Γ₂ : Set Γ := Γ₁ᶜ
  have hΓ₂_open : IsOpen Γ₂ := hΓ₁_closed.isOpen_compl
  have hΓ₂_closed : IsClosed Γ₂ := hΓ₁_open.isClosed_compl
  have : CompactSpace Γ₂ := isCompact_iff_compactSpace.mp hΓ₂_closed.isCompact
  have hΓ₂_inf : Γ₂.Infinite := by
    have hsdiff : (Set.univ \ Γ₁).Infinite := (Set.infinite_univ (α := Γ)).sdiff hIsoFin
    rwa [← Set.compl_eq_univ_sdiff] at hsdiff
  have : Nonempty Γ₂ := hΓ₂_inf.nonempty.to_subtype
  have hΓ₂_noIso : ∀ t : Γ₂, ¬ IsOpen ({t} : Set Γ₂) := fun t ht_open ↦ by
    have himg : IsOpen (Subtype.val '' ({t} : Set Γ₂)) :=
      hΓ₂_open.isOpenEmbedding_subtypeVal.isOpenMap _ ht_open
    rw [Set.image_singleton] at himg
    exact t.2 himg
  let F₁ : Finset Γ := hIsoFin.toFinset
  have hpeak : ∀ t : F₁, ∃ φ ∈ A_Γ, (φ : C(Γ, ℂ)) t.1 = 1 ∧ ‖φ‖ = 1 ∧
      ∀ s : Γ, s ≠ t.1 → (φ : C(Γ, ℂ)) s = 0 := fun t ↦
    exists_peak_isolated_of_restrictShilov hS.isUniformAlgebra
      (hIsoFin.mem_toFinset.mp t.2)
  choose φ hφA hφ_self _ hφ_out using hpeak
  let φ_all : Γ → A_Γ := fun t ↦ if ht : t ∈ F₁ then ⟨φ ⟨t, ht⟩, hφA ⟨t, ht⟩⟩ else 0
  let e₁ : A_Γ := ∑ t ∈ F₁, φ_all t
  let e₂ : A_Γ := 1 - e₁
  have he₁_sum : ∀ s : Γ, (e₁ : C(Γ, ℂ)) s = ∑ t ∈ F₁, (φ_all t : C(Γ, ℂ)) s := fun s ↦ by
    dsimp only [e₁]
    rw [← Subalgebra.coe_val, map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  have he₁_mem : ∀ s : Γ, s ∈ Γ₁ → (e₁ : C(Γ, ℂ)) s = 1 := fun s hs ↦ by
    have hsF : s ∈ F₁ := hIsoFin.mem_toFinset.mpr hs
    rw [he₁_sum s, Finset.sum_eq_single_of_mem s hsF]
    · dsimp only [φ_all]
      split_ifs
      exact hφ_self ⟨s, hsF⟩
    · intro t ht hts
      dsimp only [φ_all]
      split_ifs
      exact hφ_out ⟨t, ht⟩ s hts.symm
  have he₁_notMem : ∀ s : Γ, s ∉ Γ₁ → (e₁ : C(Γ, ℂ)) s = 0 := fun s hs ↦ by
    rw [he₁_sum s]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : s ≠ t := fun hst ↦ hs (hIsoFin.mem_toFinset.mp (hst ▸ ht))
    dsimp only [φ_all]
    split_ifs
    exact hφ_out ⟨t, ht⟩ s hne
  have he₂_mem : ∀ s : Γ, s ∈ Γ₁ → (e₂ : C(Γ, ℂ)) s = 0 := fun s hs ↦ by
    change 1 - (e₁ : C(Γ, ℂ)) s = 0
    rw [he₁_mem s hs, sub_self]
  have he₂_notMem : ∀ s : Γ, s ∉ Γ₁ → (e₂ : C(Γ, ℂ)) s = 1 := fun s hs ↦ by
    change 1 - (e₁ : C(Γ, ℂ)) s = 1
    rw [he₁_notMem s hs, sub_zero]
  let P : S_Γ →ₗ[ℂ] S_Γ :=
    { toFun := fun f ↦ ⟨CompatibleContinuousMap.pointwiseSMul e₁.1 f.1, hS_Γ.smul_mem e₁.2 f.2⟩
      map_add' := fun f g ↦ Subtype.ext (CompatibleContinuousMap.ext fun t ↦ by
        simp [CompatibleContinuousMap.pointwiseSMul_apply, smul_add])
      map_smul' := fun c f ↦ Subtype.ext (CompatibleContinuousMap.ext fun t ↦ by
        simp only [Submodule.coe_smul, CompatibleContinuousMap.pointwiseSMul_apply,
          CompatibleContinuousMap.smul_apply]
        exact smul_comm (e₁.1 t) c (f.1 t)) }
  have hP_mem : ∀ (f : S_Γ) (s : Γ), s ∈ Γ₁ → (P f).1 s = f.1 s := fun f s hs ↦ by
    change (CompatibleContinuousMap.pointwiseSMul e₁.1 f.1) s = f.1 s
    rw [CompatibleContinuousMap.pointwiseSMul_apply, he₁_mem s hs, one_smul]
  have hP_notMem : ∀ (f : S_Γ) (s : Γ), s ∉ Γ₁ → (P f).1 s = 0 := fun f s hs ↦ by
    change (CompatibleContinuousMap.pointwiseSMul e₁.1 f.1) s = 0
    rw [CompatibleContinuousMap.pointwiseSMul_apply, he₁_notMem s hs, zero_smul]
  have hP_idem : ∀ f : S_Γ, P (P f) = P f := fun f ↦ Subtype.ext <|
    CompatibleContinuousMap.ext fun s ↦ by
      by_cases hs : s ∈ Γ₁
      · rw [hP_mem _ s hs, hP_mem f s hs]
      · rw [hP_notMem _ s hs, hP_notMem f s hs]
  have hP_norm : ∀ f : S_Γ, ‖P f‖ ≤ ‖f‖ := fun f ↦ by
    change ‖(P f).1‖ ≤ ‖f.1‖
    refine (CompatibleContinuousMap.norm_le_iff (norm_nonneg f.1)).mpr fun s ↦ ?_
    by_cases hs : s ∈ Γ₁
    · rw [hP_mem f s hs]; exact f.1.norm_apply_le_norm s
    · rw [hP_notMem f s hs, norm_zero]; exact norm_nonneg f.1
  let B : Submodule ℂ S_Γ := LinearMap.range P
  let C := restrictBoundarySubmodule S_Γ hΓ₂_closed
  let A₂ := FunctionAlgebra.restrictSubalgebra A_Γ Γ₂
  have hA₂_closed : IsClosed (A₂ : Set C(Γ₂, ℂ)) :=
    isClosed_restrictSubalgebra_of_cutoff hS_Γ.isUniformAlgebra he₂_mem he₂_notMem
  have hA₂_unif : FunctionAlgebra.IsUniformAlgebra A₂ := by
    rw [FunctionAlgebra.isUniformAlgebra_iff]
    refine ⟨hA₂_closed, fun x y hxy ↦ ?_⟩
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hne⟩ :=
      hS_Γ.isUniformAlgebra.separatesPoints (Subtype.coe_ne_coe.mpr hxy)
    exact ⟨_, ⟨φ.comp ⟨Subtype.val, continuous_subtype_val⟩,
      (FunctionAlgebra.mem_restrictSubalgebra_iff A_Γ Γ₂ _).mpr ⟨φ, hφ, rfl⟩, rfl⟩, hne⟩
  have hC_closed : IsClosed (C : Set (@CompatibleContinuousMap Γ₂ X _ _ _ _ τ hτ)) :=
    isClosed_restrictBoundarySubmodule_of_cutoff hS_Γ hΓ₂_closed he₂_mem he₂_notMem
  have hC_vfs : @IsVectorFunctionSpace Γ₂ X _ _ _ _ τ hτ C A₂ := by
    rw [isVectorFunctionSpace_iff]
    refine ⟨hC_closed, hA₂_unif, ?_, ?_⟩
    · ext ψ
      simp only [A₂, C, SetLike.mem_coe, FunctionAlgebra.mem_restrictSubalgebra_iff,
        mem_baseAlgebraSet_iff, mem_restrictBoundarySubmodule_iff]
      constructor
      · rintro ⟨φ, hφA, rfl⟩
        have hφ_base : φ ∈ baseAlgebraSet S_Γ := by
          rw [← hS_Γ.baseAlgebra]; exact hφA
        rw [mem_baseAlgebraSet_iff] at hφ_base
        obtain ⟨f, hfS, yStar, rfl⟩ := hφ_base
        exact ⟨CompatibleContinuousMap.restrict hΓ₂_closed f, ⟨f, hfS, rfl⟩, yStar,
          by ext s; simp⟩
      · rintro ⟨g, ⟨f, hfS, rfl⟩, yStar, rfl⟩
        exact ⟨CompatibleContinuousMap.postcompDual yStar f, hS_Γ.postcompDual_mem hfS yStar,
          by ext s; simp⟩
    · intro ψ hψ g hg
      rw [FunctionAlgebra.mem_restrictSubalgebra_iff] at hψ
      rw [mem_restrictBoundarySubmodule_iff] at hg ⊢
      obtain ⟨φ, hφA, rfl⟩ := hψ
      obtain ⟨f, hfS, rfl⟩ := hg
      exact ⟨CompatibleContinuousMap.pointwiseSMul φ f, hS_Γ.smul_mem hφA hfS, by ext s; simp⟩
  have hA₂_inf : ¬ FiniteDimensional ℂ A₂ := by
    intro hfin
    have := hIsoFin.fintype
    let resPair : A_Γ →ₗ[ℂ] ((Γ₁ → ℂ) × A₂) :=
      { toFun := fun φ ↦
          (fun t : Γ₁ ↦ (φ : C(Γ, ℂ)) t.1,
            ⟨(φ : C(Γ, ℂ)).comp ⟨Subtype.val, continuous_subtype_val⟩,
              (FunctionAlgebra.mem_restrictSubalgebra_iff A_Γ Γ₂ _).mpr ⟨φ.1, φ.2, rfl⟩⟩)
        map_add' := fun _ _ ↦ by ext <;> rfl
        map_smul' := fun _ _ ↦ by ext <;> rfl }
    have hinj : Function.Injective resPair := fun φ₁ φ₂ hfg ↦ Subtype.ext <| ContinuousMap.ext
      fun s ↦ if hs : s ∈ Γ₁ then congrFun (congrArg Prod.fst hfg) ⟨s, hs⟩
        else DFunLike.congr_fun (congrArg Subtype.val (congrArg Prod.snd hfg)) ⟨s, hs⟩
    exact hA_Γ_inf (Module.Finite.of_injective resPair hinj)
  have hA₂_shilov : FunctionAlgebra.shilovBoundary A₂ = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun t ↦ ?_
    rw [FunctionAlgebra.shilovBoundary_def A₂, Set.mem_sInter]
    rintro L ⟨hL_closed, hL_bound⟩
    let L' : Set Γ := (Subtype.val '' L) ∪ Γ₁
    have hL'_closed : IsClosed L' :=
      (hL_closed.isCompact.image continuous_subtype_val).isClosed.union hΓ₁_closed
    have hL'_bound : FunctionAlgebra.IsBoundary A_Γ L' := by
      rw [FunctionAlgebra.isBoundary_iff]
      intro f hfA
      obtain ⟨s, -, hsmax⟩ := (isCompact_univ : IsCompact (Set.univ : Set Γ)).exists_isMaxOn
        Set.univ_nonempty (f.continuous.norm).continuousOn
      have hfnorm : ‖f s‖ = ‖f‖ := le_antisymm (f.norm_coe_le_norm s)
        ((ContinuousMap.norm_le f (norm_nonneg _)).mpr fun x ↦ hsmax (Set.mem_univ x))
      by_cases hs : s ∈ Γ₁
      · exact ⟨s, Or.inr hs, hfnorm⟩
      · let g : C(Γ₂, ℂ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
        have hgA : g ∈ A₂ :=
          (FunctionAlgebra.mem_restrictSubalgebra_iff A_Γ Γ₂ g).mpr ⟨f, hfA, rfl⟩
        have hgnorm : ‖g‖ = ‖f‖ := le_antisymm
          ((ContinuousMap.norm_le g (norm_nonneg _)).mpr fun x ↦ f.norm_coe_le_norm x.1)
          (hfnorm ▸ g.norm_coe_le_norm ⟨s, hs⟩)
        obtain ⟨u, huL, hug⟩ := (FunctionAlgebra.isBoundary_iff A₂ L).mp hL_bound g hgA
        exact ⟨u.1, Or.inl ⟨u, huL, rfl⟩, hgnorm ▸ hug⟩
    have hsub : FunctionAlgebra.shilovBoundary A_Γ ⊆ L' :=
      FunctionAlgebra.shilovBoundary_subset_of_isClosed_isBoundary hL'_closed hL'_bound
    rw [shilovBoundary_restrictShilov_eq_univ hS.isUniformAlgebra] at hsub
    rcases hsub (Set.mem_univ t.1) with ⟨u, huL, hut⟩ | ht1
    · exact Subtype.ext hut ▸ huL
    · exact False.elim (t.2 ht1)
  have hC_d2p : NormedSpace.HasD2P (RestrictScalars ℝ ℂ C) :=
    isVectorFunctionSpace_hasD2P_perfect hC_vfs hA₂_inf hA₂_shilov hΓ₂_noIso
  let ΦLin : S_Γ →ₗ[ℂ] WithLp ⊤ (C × B) :=
    { toFun := fun f ↦ WithLp.toLp ⊤
        (⟨CompatibleContinuousMap.restrict hΓ₂_closed f.1,
            (mem_restrictBoundarySubmodule_iff S_Γ hΓ₂_closed _).mpr ⟨f.1, f.2, rfl⟩⟩,
          ⟨P f, LinearMap.mem_range.mpr ⟨f, rfl⟩⟩)
      map_add' := fun f g ↦ by
        apply WithLp.ofLp_injective ⊤
        apply Prod.ext
        · exact Subtype.ext (CompatibleContinuousMap.ext fun s ↦ by simp)
        · exact Subtype.ext (map_add P f g)
      map_smul' := fun c f ↦ by
        apply WithLp.ofLp_injective ⊤
        apply Prod.ext
        · exact Subtype.ext (CompatibleContinuousMap.ext fun s ↦ by simp)
        · exact Subtype.ext (map_smul P c f) }
  have hΦ_norm : ∀ f : S_Γ, ‖ΦLin f‖ = ‖f‖ := fun f ↦ by
    rw [WithLp.prod_norm_toLp, Prod.norm_def]
    refine le_antisymm (max_le (CompatibleContinuousMap.norm_restrict_le hΓ₂_closed f.1)
        (hP_norm f)) ?_
    change ‖f.1‖ ≤ max _ _
    refine (CompatibleContinuousMap.norm_le_iff (le_max_of_le_left (norm_nonneg _))).mpr
        fun s ↦ ?_
    by_cases hs : s ∈ Γ₁
    · refine le_max_of_le_right ?_
      rw [← hP_mem f s hs]
      exact (P f).1.norm_apply_le_norm s
    · refine le_max_of_le_left ?_
      have hres : f.1 s = (CompatibleContinuousMap.restrict hΓ₂_closed f.1) ⟨s, hs⟩ :=
        (CompatibleContinuousMap.restrict_apply hΓ₂_closed f.1 ⟨s, hs⟩).symm
      rw [hres]
      exact (CompatibleContinuousMap.restrict hΓ₂_closed f.1).norm_apply_le_norm ⟨s, hs⟩
  have hΦ_inj : Function.Injective ΦLin := fun f g hfg ↦ by
    rw [← sub_eq_zero]
    have h0 : ‖ΦLin (f - g)‖ = 0 := by rw [map_sub, hfg, sub_self, norm_zero]
    rw [hΦ_norm] at h0
    exact norm_eq_zero.mp h0
  have hΦ_surj : Function.Surjective ΦLin := fun p ↦ by
    obtain ⟨f₂, hf₂, hcf₂⟩ :=
      (mem_restrictBoundarySubmodule_iff S_Γ hΓ₂_closed p.ofLp.1.1).mp p.ofLp.1.2
    obtain ⟨f₁, hbf₁⟩ := LinearMap.mem_range.mp p.ofLp.2.2
    let h : S_Γ := P f₁ + (⟨f₂, hf₂⟩ - P ⟨f₂, hf₂⟩)
    refine ⟨h, WithLp.ofLp_injective ⊤ (Prod.ext ?_ ?_)⟩
    · apply Subtype.ext; ext s
      change (CompatibleContinuousMap.restrict hΓ₂_closed h.1) s = p.ofLp.1.1 s
      rw [CompatibleContinuousMap.restrict_apply, ← hcf₂, CompatibleContinuousMap.restrict_apply]
      change (P f₁ + (⟨f₂, hf₂⟩ - P ⟨f₂, hf₂⟩) : S_Γ).1 s.1 = f₂ s.1
      simp [hP_notMem f₁ s.1 s.2, hP_notMem ⟨f₂, hf₂⟩ s.1 s.2]
    · have hPh : P h = P f₁ := by
        dsimp only [h]
        rw [map_add, map_sub, hP_idem f₁, hP_idem ⟨f₂, hf₂⟩, sub_self, add_zero]
      exact Subtype.ext (hPh.trans hbf₁)
  let Φ : S_Γ ≃ₗᵢ[ℂ] WithLp ⊤ (C × B) :=
    { LinearEquiv.ofBijective ΦLin ⟨hΦ_inj, hΦ_surj⟩ with
      norm_map' := hΦ_norm }
  let Φℝ : RestrictScalars ℝ ℂ S_Γ ≃ₗᵢ[ℝ]
      WithLp ⊤ (RestrictScalars ℝ ℂ C × RestrictScalars ℝ ℂ B) :=
    (restrictScalarsLIE Φ).trans restrictScalarsWithLpTop
  exact (PaperLib.LinearIsometryEquiv.hasD2P_iff Φℝ).mpr (hasD2P_prod_top hC_d2p)

/-- Every $(X, \tau)$-valued function space $A(K, (X, \tau))$ over an infinite-dimensional
uniform algebra $A \subseteq C(K, \mathbb{C})$ satisfies the diameter-two property
(`NormedSpace.HasD2P`). -/
theorem isVectorFunctionSpace_hasD2P {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {τ : TopologicalSpace X} {hτ : IsCompatibleDualPair X τ}
    {S : Submodule ℂ (CompatibleContinuousMap K τ hτ)} {A : Subalgebra ℂ C(K, ℂ)}
    (hS : IsVectorFunctionSpace S A) (hInf : ¬ FiniteDimensional ℂ A) :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ S) := by
  have : Nonempty K := FunctionAlgebra.nonempty_of_infiniteDimensional_continuousSubalgebra A hInf
  let Γ := FunctionAlgebra.shilovBoundary A
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  let Iso : Set Γ := { t : Γ | IsOpen ({t} : Set Γ) }
  by_cases hIso : Iso.Nonempty
  · by_cases hFin : Iso.Finite
    · exact isVectorFunctionSpace_hasD2P_finIsolated hS hInf hFin
    · exact isVectorFunctionSpace_hasD2P_infIsolated hS hInf hFin
  · have hNoIso : ∀ t : Γ, ¬ IsOpen ({t} : Set Γ) := fun t ht ↦ hIso ⟨t, ht⟩
    let S_Γ := restrictShilovSubmodule S A
    let A_Γ := FunctionAlgebra.restrictSubalgebra A Γ
    have hS_Γ : IsVectorFunctionSpace S_Γ A_Γ := isVectorFunctionSpace_restrictShilov hS
    have hA_Γ_inf : ¬ FiniteDimensional ℂ A_Γ :=
      not_finiteDimensional_restrictShilov hS.isUniformAlgebra hInf
    have hA_Γ_shilov : FunctionAlgebra.shilovBoundary A_Γ = Set.univ :=
      shilovBoundary_restrictShilov_eq_univ hS.isUniformAlgebra
    have e_res : RestrictScalars ℝ ℂ S ≃ₗᵢ[ℝ] RestrictScalars ℝ ℂ S_Γ :=
      restrictScalarsLIE (restrictShilovEquiv hS)
    exact (PaperLib.LinearIsometryEquiv.hasD2P_iff e_res).mpr
      (isVectorFunctionSpace_hasD2P_perfect hS_Γ hA_Γ_inf hA_Γ_shilov hNoIso)

/-- Every norm-continuous $X$-valued function space $A(K, X)$ over an infinite-dimensional
uniform algebra satisfies the diameter-two property (`NormedSpace.HasD2P`). -/
theorem isVectorFunctionSpace_norm_hasD2P {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hInf : ¬ FiniteDimensional ℂ A) :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ S) :=
  isVectorFunctionSpace_hasD2P hS hInf

/-- Every weakly continuous $X$-valued function space $A(K, (X, w))$ over an infinite-dimensional
uniform algebra satisfies the diameter-two property (`NormedSpace.HasD2P`). -/
theorem isVectorFunctionSpace_weak_hasD2P {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : Submodule ℂ (CompatibleContinuousMap K (weakTopology X) (isCompatibleDualPair_weak X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hInf : ¬ FiniteDimensional ℂ A) :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ S) :=
  isVectorFunctionSpace_hasD2P hS hInf

/-- The weak-$*$ topology $\sigma(Z^*, Z)$ on the strong dual `NormStrongDual Z`. -/
abbrev weakDualTopology (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    TopologicalSpace (NormStrongDual Z) :=
  WeakBilin.instTopologicalSpace (normDualPairing Z)

/-- Every weak-$*$ continuous dual-valued function space $A(K, (Z^*, w^*))$ over an
infinite-dimensional uniform algebra satisfies the diameter-two property
(`NormedSpace.HasD2P`). -/
theorem isVectorFunctionSpace_weakDual_hasD2P {K Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : Submodule ℂ (CompatibleContinuousMap K (weakDualTopology Z)
      (isCompatibleDualPair_weakDual Z))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hInf : ¬ FiniteDimensional ℂ A) :
    NormedSpace.HasD2P (RestrictScalars ℝ ℂ S) :=
  isVectorFunctionSpace_hasD2P hS hInf

end DiameterTwo

end Papers.arxiv_2103_04012

end
