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

public import PaperLib.NumberTheory.LocalField.Classification
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Papers.arxiv_2105_06128.SmoothPointDensity
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic

import PaperLib.AlgebraicGeometry.GroupScheme.OpenSubgroupLattice
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.Topology.Algebra.PointTopology.FiberProduct
import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.ValuativeRel.Integer

/-!
# Topological Group and Locally Pro-p Structure on `G(F)`

This module equips the `F`-rational points of a group scheme `G` over `Spec F` (for a
nonarchimedean local field `F`) with their canonical topological group structure in the chart
topology and constructs a compact open pro-`p` subgroup whenever `G` is locally of finite type
over `Spec F`, where `p = TauCeti.residueChar F` is the residue characteristic of `F`.

## Main declarations

* `Papers.«arxiv-2105.06128».pointsEquivOverHom`: identification of `F`-points of `G.X` with
  morphisms from `𝟙_ (Over (Spec (.of F)))` to `G.X`.
* `Papers.«arxiv-2105.06128».instGroupPoints`,
  `Papers.«arxiv-2105.06128».instIsTopologicalGroupPoints`: the `F`-points of a group scheme over
  `Spec F` form a topological group in the chart topology.
* `Papers.«arxiv-2105.06128».exists_compact_open_isProP_subgroup`: the topological group of
  `F`-points of any group scheme locally of finite type over `Spec F` admits a compact open
  pro-`p` subgroup.

## Source correspondence

* `main.tex`:
  * Section 6, locally pro-`p` group structure on `G(F)` (`instGroupPoints`,
    `instIsTopologicalGroupPoints`, `exists_compact_open_isProP_subgroup`).

-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology Limits ValuativeRel MonoidalCategory
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology CategoryTheory.MonObj
  TensorProduct

universe u

namespace Papers.arxiv_2105_06128

section GroupSchemePoints

private lemma spec_algebraMap_self (F : Type u) [CommRing F] :
    Spec.algebraMap F F = 𝟙 (Spec (.of F)) := by
  rw [Spec.algebraMap]
  change Spec.map (𝟙 (CommRingCat.of F)) = 𝟙 (Spec (.of F))
  exact Spec.map_id _

/-- Identify `F`-points of `G.X` with morphisms from the terminal object
`𝟙_ (Over (Spec (.of F)))` to `G.X` in `Over (Spec (.of F))`. -/
noncomputable def pointsEquivOverHom {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F)))) :
    TauCeti.SchemePointTopology.Points (R := F) G.X.hom ≃
      (𝟙_ (Over (Spec (.of F))) ⟶ G.X) where
  toFun x := Over.homMk x.val (by rw [x.2, Over.tensorUnit_hom, spec_algebraMap_self])
  invFun f := ⟨f.left, by
    have hw := f.w
    rwa [Over.tensorUnit_hom, ← spec_algebraMap_self F] at hw⟩
  left_inv x := Subtype.ext rfl
  right_inv f := Over.OverMorphism.ext rfl

/-- The `F`-points of a group scheme `G` over `Spec F` form a group under the group-object
operations of `G`. -/
noncomputable scoped instance instGroupPoints {F : Type u} [Field F]
    (G : Grp (Over (Spec (.of F)))) :
    Group (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
  (pointsEquivOverHom G).group

private lemma points_mul_val {F : Type u} [Field F] (G : Grp (Over (Spec (.of F))))
    (x y : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    (x * y).val =
      (CartesianMonoidalCategory.lift (pointsEquivOverHom G x) (pointsEquivOverHom G y) ≫
        μ[G.X]).left :=
  rfl

private lemma points_inv_val {F : Type u} [Field F] (G : Grp (Over (Spec (.of F))))
    (x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :
    (x⁻¹).val = x.val ≫ ι[G.X].left :=
  rfl

/-- Over a nonarchimedean local field `F`, the `F`-points of any group scheme `G` over `Spec F`
form a topological group in the chart topology. -/
scoped instance instIsTopologicalGroupPoints {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : Grp (Over (Spec (.of F)))) :
    IsTopologicalGroup (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) where
  continuous_inv := by
    have hinv : (fun x : TauCeti.SchemePointTopology.Points (R := F) G.X.hom ↦ x⁻¹) =
        TauCeti.SchemePointTopology.map (R := F) ι[G.X].left ι[G.X].w := by
      ext1 x
      apply Subtype.ext
      rw [TauCeti.SchemePointTopology.map_val, points_inv_val]
    rw [hinv]
    exact TauCeti.SchemePointTopology.continuous_map ι[G.X].left ι[G.X].w
  continuous_mul := by
    let pairPt :
        TauCeti.SchemePointTopology.Points (R := F) G.X.hom ×
          TauCeti.SchemePointTopology.Points (R := F) G.X.hom →
        TauCeti.SchemePointTopology.Points (R := F) (G.X ⊗ G.X).hom :=
      fun p ↦
        ⟨(CartesianMonoidalCategory.lift (pointsEquivOverHom G p.1)
            (pointsEquivOverHom G p.2)).left, by
          have hw := (CartesianMonoidalCategory.lift (pointsEquivOverHom G p.1)
            (pointsEquivOverHom G p.2)).w
          rwa [Over.tensorUnit_hom, ← spec_algebraMap_self F] at hw⟩
    have hmul :
        (fun p : TauCeti.SchemePointTopology.Points (R := F) G.X.hom ×
            TauCeti.SchemePointTopology.Points (R := F) G.X.hom ↦ p.1 * p.2) =
          TauCeti.SchemePointTopology.map (R := F) μ[G.X].left μ[G.X].w ∘ pairPt := by
      ext1 p
      apply Subtype.ext
      rw [Function.comp_apply, TauCeti.SchemePointTopology.map_val, points_mul_val]
      rfl
    rw [hmul]
    refine (TauCeti.SchemePointTopology.continuous_map μ[G.X].left μ[G.X].w).comp ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨x, y⟩
    obtain ⟨A₁, i₁, hi₁, _, a₁, ha₁⟩ :=
      TauCeti.SchemePointTopology.exists_mem_range_chartPoint G.X.hom x
    obtain ⟨A₂, i₂, hi₂, _, a₂, ha₂⟩ :=
      TauCeti.SchemePointTopology.exists_mem_range_chartPoint G.X.hom y
    let ePB := pullbackSpecIso F A₁ A₂
    let pbMap :
        pullback (Spec.algebraMap F A₁) (Spec.algebraMap F A₂) ⟶ (G.X ⊗ G.X).left :=
      pullback.map (Spec.algebraMap F A₁) (Spec.algebraMap F A₂) G.X.hom G.X.hom
        i₁ i₂ (𝟙 (Spec (.of F))) ((Category.comp_id _).trans hi₁.symm)
        ((Category.comp_id _).trans hi₂.symm)
    let j₁₂ : Spec (.of (A₁ ⊗[F] A₂)) ⟶ (G.X ⊗ G.X).left := ePB.inv ≫ pbMap
    have hj₁₂_fst :
        j₁₂ ≫ pullback.fst G.X.hom G.X.hom =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ i₁ := by
      dsimp only [j₁₂, pbMap, ePB]
      rw [Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
    have hj₁₂_snd :
        j₁₂ ≫ pullback.snd G.X.hom G.X.hom =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := F) (A := A₁)
            (B := A₂)).toRingHom) ≫ i₂ := by
      dsimp only [j₁₂, pbMap, ePB]
      rw [Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
      rfl
    have hj₁₂ : j₁₂ ≫ (G.X ⊗ G.X).hom = Spec.algebraMap F (A₁ ⊗[F] A₂) := by
      rw [Over.tensorObj_hom, ← Category.assoc, hj₁₂_fst, Category.assoc, hi₁, ← Spec.map_comp]
      rfl
    let h₁ := TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint (R := F) G.X.hom A₁ i₁ hi₁
    let h₂ := TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint (R := F) G.X.hom A₂ i₂ hi₂
    let U₁ := Set.range (TauCeti.SchemePointTopology.chartPoint (R := F) G.X.hom A₁ i₁ hi₁)
    let U₂ := Set.range (TauCeti.SchemePointTopology.chartPoint (R := F) G.X.hom A₂ i₂ hi₂)
    have hU_mem : U₁ ×ˢ U₂ ∈ 𝓝 (x, y) :=
      (h₁.isOpen_range.prod h₂.isOpen_range).mem_nhds ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
    let tensEquiv := TauCeti.PointTopology.relativeTensorProductHomeomorph F F A₁ A₂ F
    let liftAlg : (A₁ →ₐ[F] F) × (A₂ →ₐ[F] F) → (A₁ ⊗[F] A₂ →ₐ[F] F) := fun q ↦
      tensEquiv.symm ⟨q, Subsingleton.elim _ _⟩
    have hcont_lift : Continuous liftAlg :=
      tensEquiv.symm.continuous.comp (continuous_id.subtype_mk _)
    let e₁₂ : (U₁ ×ˢ U₂) → (A₁ →ₐ[F] F) × (A₂ →ₐ[F] F) := fun p ↦
      ((Set.mem_prod.mp p.2).1.choose, (Set.mem_prod.mp p.2).2.choose)
    have he₁₂_cont : Continuous e₁₂ := by
      have hc₁ : Continuous (fun p : U₁ ×ˢ U₂ ↦ (Set.mem_prod.mp p.2).1.choose) := by
        rw [h₁.isEmbedding.continuous_iff]
        refine continuous_fst.comp continuous_subtype_val |>.congr fun p ↦ ?_
        exact ((Set.mem_prod.mp p.2).1.choose_spec).symm
      have hc₂ : Continuous (fun p : U₁ ×ˢ U₂ ↦ (Set.mem_prod.mp p.2).2.choose) := by
        rw [h₂.isEmbedding.continuous_iff]
        refine continuous_snd.comp continuous_subtype_val |>.congr fun p ↦ ?_
        exact ((Set.mem_prod.mp p.2).2.choose_spec).symm
      exact hc₁.prodMk hc₂
    have hcomp_on :
        (U₁ ×ˢ U₂).domRestrict pairPt =
          TauCeti.SchemePointTopology.chartPoint (R := F) (G.X ⊗ G.X).hom
            (CommAlgCat.of F (A₁ ⊗[F] A₂)) j₁₂ hj₁₂ ∘ liftAlg ∘ e₁₂ := by
      ext1 p
      apply Subtype.ext
      apply Over.tensorObj_ext
      · dsimp only [Set.domRestrict_apply, pairPt, Function.comp_apply]
        rw [TauCeti.SchemePointTopology.chartPoint_val, Over.lift_left, pullback.lift_fst,
          Category.assoc, hj₁₂_fst, ← Category.assoc, ← Spec.map_comp]
        have hspec := (Set.mem_prod.mp p.2).1.choose_spec
        change (pointsEquivOverHom G p.1.1).left = _
        rw [← hspec]
        change (TauCeti.SchemePointTopology.chartPoint G.X.hom A₁ i₁ hi₁
          ((Set.mem_prod.mp p.2).1.choose)).val = _
        rw [TauCeti.SchemePointTopology.chartPoint_val]
        congr 2
        apply CommRingCat.hom_ext
        ext a
        have hl :
            liftAlg ((Set.mem_prod.mp p.2).1.choose, (Set.mem_prod.mp p.2).2.choose)
              (a ⊗ₜ[F] 1) = (Set.mem_prod.mp p.2).1.choose a := by
          change (TauCeti.PointTopology.relativeTensorProductHomeomorph F F A₁ A₂ F).symm
              ⟨((Set.mem_prod.mp p.2).1.choose, (Set.mem_prod.mp p.2).2.choose),
                Subsingleton.elim _ _⟩ (a ⊗ₜ[F] 1) = _
          rw [TauCeti.PointTopology.relativeTensorProductHomeomorph_symm_apply_tmul]
          simp
        exact hl.symm
      · dsimp only [Set.domRestrict_apply, pairPt, Function.comp_apply]
        rw [TauCeti.SchemePointTopology.chartPoint_val, Over.lift_left, pullback.lift_snd,
          Category.assoc, hj₁₂_snd, ← Category.assoc, ← Spec.map_comp]
        have hspec := (Set.mem_prod.mp p.2).2.choose_spec
        change (pointsEquivOverHom G p.1.2).left = _
        rw [← hspec]
        change (TauCeti.SchemePointTopology.chartPoint G.X.hom A₂ i₂ hi₂
          ((Set.mem_prod.mp p.2).2.choose)).val = _
        rw [TauCeti.SchemePointTopology.chartPoint_val]
        congr 2
        apply CommRingCat.hom_ext
        ext a
        have hl :
            liftAlg ((Set.mem_prod.mp p.2).1.choose, (Set.mem_prod.mp p.2).2.choose)
              (1 ⊗ₜ[F] a) = (Set.mem_prod.mp p.2).2.choose a := by
          change (TauCeti.PointTopology.relativeTensorProductHomeomorph F F A₁ A₂ F).symm
              ⟨((Set.mem_prod.mp p.2).1.choose, (Set.mem_prod.mp p.2).2.choose),
                Subsingleton.elim _ _⟩ (1 ⊗ₜ[F] a) = _
          rw [TauCeti.PointTopology.relativeTensorProductHomeomorph_symm_apply_tmul]
          simp
        exact hl.symm
    have hcont_sub : Continuous ((U₁ ×ˢ U₂).domRestrict pairPt) := by
      rw [hcomp_on]
      exact (TauCeti.SchemePointTopology.continuous_chartPoint (R := F) (G.X ⊗ G.X).hom
        (CommAlgCat.of F (A₁ ⊗[F] A₂)) j₁₂ hj₁₂).comp (hcont_lift.comp he₁₂_cont)
    have hcont_on : ContinuousOn pairPt (U₁ ×ˢ U₂) :=
      continuousOn_iff_continuous_domRestrict.mpr hcont_sub
    exact hcont_on.continuousAt (hU_mem)

/-- Every compact submonoid of a Hausdorff topological group is closed under inversion. -/
private lemma inv_mem_of_isCompact_of_one_mem_of_mul_mem {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    {K : Set H} (hKcpt : IsCompact K) (_h1 : (1 : H) ∈ K)
    (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) :
    ∀ x ∈ K, x⁻¹ ∈ K := by
  intro x hx
  by_contra hxinv
  have hKc : IsOpen Kᶜ := hKcpt.isClosed.isOpen_compl
  have hU_nhds : {u : H | x⁻¹ * u ∈ Kᶜ} ∈ 𝓝 (1 : H) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (hKc.mem_nhds (by simpa using hxinv))
  obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp hU_nhds
  have hW_nhds : {p : H × H | p.1 * p.2⁻¹ ∈ U} ∈ 𝓝 ((1 : H), (1 : H)) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
      (by simpa using hU_open.mem_nhds h1U)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hW_sub⟩ := hW_nhds
  obtain ⟨W, hW_sub', hW_open, h1W⟩ := mem_nhds_iff.mp (Filter.inter_mem hW₁ hW₂)
  let seq : ℕ → H := fun n ↦ x ^ (n + 1)
  have hseq_mem (n : ℕ) : seq n ∈ K := by
    induction n with
    | zero => simpa [seq] using hx
    | succ n ih =>
      simpa [seq, pow_succ] using hmul (x ^ (n + 1)) ih x hx
  obtain ⟨y, hyK, hy_cl⟩ := hKcpt.exists_clusterPt (f := Filter.map seq Filter.atTop)
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hseq_mem)))
  have hWy_open : IsOpen ((· * y⁻¹) ⁻¹' W) :=
    hW_open.preimage (continuous_id.mul continuous_const)
  have hy_mem : y ∈ (· * y⁻¹) ⁻¹' W := by simpa using h1W
  have hfreq : ∃ᶠ n in Filter.atTop, seq n ∈ (· * y⁻¹) ⁻¹' W :=
    Filter.frequently_map.mp (hy_cl.frequently (hWy_open.mem_nhds hy_mem))
  obtain ⟨a, -, ha⟩ := (Filter.frequently_atTop.mp hfreq) 0
  obtain ⟨b, hb_ge, hb⟩ := (Filter.frequently_atTop.mp hfreq) (a + 2)
  have hbaU : (seq b * y⁻¹) * (seq a * y⁻¹)⁻¹ ∈ U :=
    hW_sub (Set.mk_mem_prod (hW_sub' hb).1 (hW_sub' ha).2)
  have hpow_eq : (seq b * y⁻¹) * (seq a * y⁻¹)⁻¹ = x ^ (b - a) := by
    simp only [seq, mul_inv_rev, inv_inv, mul_assoc]
    rw [← mul_assoc y⁻¹ y, inv_mul_cancel, one_mul, ← zpow_natCast x (b + 1),
      ← zpow_natCast x (a + 1), ← zpow_neg, ← zpow_add, ← zpow_natCast]
    congr 1
    omega
  rw [hpow_eq] at hbaU
  have hnot : x⁻¹ * x ^ (b - a) ∈ Kᶜ := hU_sub hbaU
  have hsub_eq : x⁻¹ * x ^ (b - a) = seq (b - a - 2) := by
    have hk : b - a = (b - a - 2 + 1) + 1 := by omega
    have hpow1 : x ^ (b - a) = x * x ^ (b - a - 2 + 1) := by
      conv_lhs => rw [hk]
      exact pow_succ' x _
    rw [hpow1, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hsub_eq] at hnot
  exact hnot (hseq_mem (b - a - 2))

private lemma coeff_aeval_zero_if {σ : Type*} (P : σ → Prop) [DecidablePred P]
    {F : Type*} [CommSemiring F] (q : MvPolynomial σ F) {m : σ →₀ ℕ} (hm : ∀ i, P i → m i = 0) :
    (MvPolynomial.aeval (fun i ↦ if P i then 0 else MvPolynomial.X i) q).coeff m = q.coeff m := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    exact congrArg₂ (· + ·) hp₁ hp₂
  | monomial d c =>
    simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hd : ∀ i, P i → d i = 0
    · have hprod : (d.prod fun i e ↦
          (if P i then (0 : MvPolynomial σ F) else MvPolynomial.X i) ^ e) =
          d.prod fun i e ↦ MvPolynomial.X i ^ e := by
        refine Finsupp.prod_congr fun i hi ↦ ?_
        by_cases hPi : P i
        · exact absurd (hd i hPi) (Finsupp.mem_support_iff.mp hi)
        · simp [hPi]
      rw [hprod, ← MvPolynomial.monomial_eq]
    · push Not at hd
      obtain ⟨i₀, hPi₀, hdi₀⟩ := hd
      have h0 : (d.prod fun i e ↦
          (if P i then (0 : MvPolynomial σ F) else MvPolynomial.X i) ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdi₀) ?_
        simp [hPi₀, zero_pow hdi₀]
      rw [h0, mul_zero, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_monomial]
      split_ifs with hdm
      · exact absurd (hdm ▸ hm i₀ hPi₀) hdi₀
      · rfl

/-- **Locally pro-`p` structure on `G(F)`**: for any group scheme `G` locally of finite type over
a nonarchimedean local field `F`, the topological group `G(F)` admits a compact open pro-`p`
subgroup, where `p = TauCeti.residueChar F` is the residue characteristic of `F`. -/
theorem exists_compact_open_isProP_subgroup
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : Grp (Over (Spec (.of F)))) [LocallyOfFiniteType G.X.hom] :
    ∃ U : OpenSubgroup (TauCeti.SchemePointTopology.Points (R := F) G.X.hom),
      IsCompact (U : Set (TauCeti.SchemePointTopology.Points (R := F) G.X.hom)) ∧
        TauCeti.IsProP (TauCeti.residueChar F) U := by
  classical
  let p : ℕ := TauCeti.residueChar F
  have _ : T2Space (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    t2Space_points_of_isSeparated G.X.hom
  obtain ⟨B₀, i, hi, hii, hft, ε₀, hε₀⟩ := exists_chartPoint_finiteType G.X.hom (1 : _)
  obtain ⟨gset, hgset⟩ := hft.out
  let n := gset.card
  let eG : Fin n ≃ gset := gset.equivFin.symm
  let x : Fin n → B₀ := fun k ↦ (eG k).1 - algebraMap F B₀ (ε₀ (eG k).1)
  have hx_eps (k : Fin n) : ε₀ (x k) = 0 := by simp [x]
  have hx_gen : Algebra.adjoin F (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← hgset, Algebra.adjoin_le_iff]
    intro g hg
    let k := eG.symm ⟨g, hg⟩
    have hgk : g = x k + algebraMap F B₀ (ε₀ g) := by
      simp [x, k, eG.apply_symm_apply]
    rw [hgk]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨k, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  let ePB := pullbackSpecIso F B₀ B₀
  let pbMap :
      pullback (Spec.algebraMap F B₀) (Spec.algebraMap F B₀) ⟶ (G.X ⊗ G.X).left :=
    pullback.map (Spec.algebraMap F B₀) (Spec.algebraMap F B₀) G.X.hom G.X.hom
      i i (𝟙 (Spec (.of F))) ((Category.comp_id _).trans hi.symm)
      ((Category.comp_id _).trans hi.symm)
  let j₂ : Spec (.of (B₀ ⊗[F] B₀)) ⟶ (G.X ⊗ G.X).left := ePB.inv ≫ pbMap
  have hj₂_fst :
      j₂ ≫ pullback.fst G.X.hom G.X.hom =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ i := by
    dsimp only [j₂, pbMap, ePB]
    rw [Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  have hj₂_snd :
      j₂ ≫ pullback.snd G.X.hom G.X.hom =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := F) (A := B₀)
          (B := B₀)).toRingHom) ≫ i := by
    dsimp only [j₂, pbMap, ePB]
    rw [Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
    rfl
  let ε₀₂ : B₀ ⊗[F] B₀ →ₐ[F] F :=
    Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _)
  let pt₀ : Spec (.of (B₀ ⊗[F] B₀)) :=
    PrimeSpectrum.comap ε₀₂.toRingHom (IsLocalRing.closedPoint F)
  have hpt₀_mem : pt₀ ∈ (j₂ ≫ μ[G.X].left) ⁻¹ᵁ i.opensRange := by
    change (j₂ ≫ μ[G.X].left) pt₀ ∈ i.opensRange
    have hcomp_pt :
        Spec.map (CommRingCat.ofHom ε₀₂.toRingHom) ≫ j₂ =
          (CartesianMonoidalCategory.lift (pointsEquivOverHom G 1)
            (pointsEquivOverHom G 1)).left := by
      apply Over.tensorObj_ext
      · rw [Category.assoc, hj₂_fst, ← Category.assoc, ← Spec.map_comp, Over.lift_left,
          pullback.lift_fst]
        have h1val : (pointsEquivOverHom G 1).left =
            (1 : TauCeti.SchemePointTopology.Points (R := F) G.X.hom).val := rfl
        rw [h1val, ← hε₀, TauCeti.SchemePointTopology.chartPoint_val]
        congr 2
        apply CommRingCat.hom_ext
        ext a
        exact (Algebra.TensorProduct.lift_tmul ε₀ ε₀ (fun _ _ ↦ mul_comm _ _) a 1).trans (by simp)
      · rw [Category.assoc, hj₂_snd, ← Category.assoc, ← Spec.map_comp, Over.lift_left,
          pullback.lift_snd]
        have h1val : (pointsEquivOverHom G 1).left =
            (1 : TauCeti.SchemePointTopology.Points (R := F) G.X.hom).val := rfl
        rw [h1val, ← hε₀, TauCeti.SchemePointTopology.chartPoint_val]
        congr 2
        apply CommRingCat.hom_ext
        ext a
        exact (Algebra.TensorProduct.lift_tmul ε₀ ε₀ (fun _ _ ↦ mul_comm _ _) 1 a).trans (by simp)
    have hmul1 :
        (CartesianMonoidalCategory.lift (pointsEquivOverHom G 1)
            (pointsEquivOverHom G 1)).left ≫ μ[G.X].left =
          (1 : TauCeti.SchemePointTopology.Points (R := F) G.X.hom).val := by
      have h11 := points_mul_val G 1 1
      rw [mul_one] at h11
      exact h11.symm
    have hpt_eq :
        (j₂ ≫ μ[G.X].left) pt₀ =
          (1 : TauCeti.SchemePointTopology.Points (R := F) G.X.hom).val
            (IsLocalRing.closedPoint F) := by
      change (Spec.map (CommRingCat.ofHom ε₀₂.toRingHom) ≫ j₂ ≫ μ[G.X].left)
        (IsLocalRing.closedPoint F) = _
      rw [← Category.assoc, hcomp_pt, hmul1]
    rw [hpt_eq, ← hε₀, TauCeti.SchemePointTopology.chartPoint_val]
    change i (Spec.map (CommRingCat.ofHom ε₀.toRingHom) (IsLocalRing.closedPoint F)) ∈
      i.opensRange
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨_, ⟨h₀, rfl⟩, rfl⟩, hh₀, hh₀_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpt₀_mem
      ((j₂ ≫ μ[G.X].left) ⁻¹ᵁ i.opensRange).isOpen
  have hε₀h₀ : ε₀₂ h₀ ≠ 0 := by
    intro hzero
    apply hh₀
    change ε₀₂ h₀ ∈ IsLocalRing.maximalIdeal F
    rw [hzero]
    exact Ideal.zero_mem _
  let h : B₀ ⊗[F] B₀ := (ε₀₂ h₀)⁻¹ • h₀
  have hε₀h : ε₀₂ h = 1 := by simp [h, inv_mul_cancel₀ hε₀h₀]
  have hh_sub : ∀ z ∈ PrimeSpectrum.basicOpen h, z ∈ (j₂ ≫ μ[G.X].left) ⁻¹ᵁ i.opensRange := by
    have heq : PrimeSpectrum.basicOpen h = PrimeSpectrum.basicOpen h₀ := by
      have hu : IsUnit (algebraMap F (B₀ ⊗[F] B₀) (ε₀₂ h₀)⁻¹) :=
        (IsUnit.mk0 _ (inv_ne_zero hε₀h₀)).map _
      rw [show h = algebraMap F (B₀ ⊗[F] B₀) (ε₀₂ h₀)⁻¹ * h₀ by simp [h, Algebra.smul_def]]
      rw [PrimeSpectrum.basicOpen_mul]
      apply TopologicalSpace.Opens.ext
      ext z
      simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
        PrimeSpectrum.mem_basicOpen, and_iff_right_iff_imp]
      intro _
      exact fun hmem ↦ z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
    rw [heq]
    exact fun z hz ↦ hh₀_sub hz
  let L := Localization.Away h
  let ℓ : Spec (.of L) ⟶ Spec (.of (B₀ ⊗[F] B₀)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (B₀ ⊗[F] B₀) L))
  have hL_range : Set.range (ℓ ≫ j₂ ≫ μ[G.X].left) ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    have hz : ℓ z ∈ PrimeSpectrum.basicOpen h :=
      (PrimeSpectrum.localization_away_comap_range L h).le ⟨z, rfl⟩
    exact hh_sub (ℓ z) hz
  let _ : (G.X.left).Over (Spec (.of F)) := ⟨G.X.hom⟩
  have _ : i.IsOver (Spec (.of F)) := ⟨hi⟩
  have hL_over : (ℓ ≫ j₂ ≫ μ[G.X].left) ≫ G.X.hom = Spec.algebraMap F L := by
    calc (ℓ ≫ j₂ ≫ μ[G.X].left) ≫ G.X.hom
        = ℓ ≫ j₂ ≫ μ[G.X].left ≫ G.X.hom := by simp only [Category.assoc]
      _ = ℓ ≫ j₂ ≫ pullback.fst G.X.hom G.X.hom ≫ G.X.hom := by
          rw [μ[G.X].w, Over.tensorObj_hom]
      _ = ℓ ≫ (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ i) ≫
            G.X.hom := by
          rw [← Category.assoc j₂, hj₂_fst]
      _ = ℓ ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
            (i ≫ G.X.hom) := by
          simp only [Category.assoc]
      _ = Spec.algebraMap F L := by
          rw [hi, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
          rfl
  have _ : (ℓ ≫ j₂ ≫ μ[G.X].left).IsOver (Spec (.of F)) := ⟨hL_over⟩
  obtain ⟨μs, hμs, -⟩ :=
    TauCeti.AlgebraicGeometry.existsUnique_spec_map_comp_eq_of_range_subset (R := F)
      i (ℓ ≫ j₂ ≫ μ[G.X].left) hL_range
  have hmul_chart (u₁ u₂ : B₀ →ₐ[F] F)
      (hu : Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) h ≠ 0) :
      let u₁₂ : L →ₐ[F] F :=
        IsLocalization.liftAlgHom (M := Submonoid.powers h) (S := L)
          (f := Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _)) (by
            rintro ⟨_, k, rfl⟩
            simpa using (Ne.isUnit hu).pow k)
      TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₁ *
        TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₂ =
      TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi (u₁₂.comp μs) := by
    intro u₁₂
    apply Subtype.ext
    rw [points_mul_val, TauCeti.SchemePointTopology.chartPoint_val]
    have hcomp_lift :
        Spec.map (CommRingCat.ofHom u₁₂.toRingHom) ≫ ℓ ≫ j₂ =
          (CartesianMonoidalCategory.lift
            (pointsEquivOverHom G
              (TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₁))
            (pointsEquivOverHom G
              (TauCeti.SchemePointTopology.chartPoint G.X.hom
                (CommAlgCat.of F B₀) i hi u₂))).left := by
      apply Over.tensorObj_ext
      · rw [Category.assoc, Category.assoc, hj₂_fst, ← Category.assoc, ← Category.assoc,
          ← Spec.map_comp, ← Spec.map_comp, Over.lift_left, pullback.lift_fst]
        change _ =
          (TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₁).val
        rw [TauCeti.SchemePointTopology.chartPoint_val]
        congr 2
        apply CommRingCat.hom_ext
        ext a
        have hl : u₁₂ (algebraMap (B₀ ⊗[F] B₀) L (a ⊗ₜ[F] 1)) =
            Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (a ⊗ₜ[F] 1) :=
          IsLocalization.lift_eq (M := Submonoid.powers h) (S := L)
            (g := (Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _)).toRingHom) _ _
        change u₁₂ (algebraMap (B₀ ⊗[F] B₀) L (a ⊗ₜ[F] 1)) = u₁ a
        rw [hl]
        change u₁ a * u₂ 1 = u₁ a
        rw [map_one, mul_one]
      · rw [Category.assoc, Category.assoc, hj₂_snd, ← Category.assoc, ← Category.assoc,
          ← Spec.map_comp, ← Spec.map_comp, Over.lift_left, pullback.lift_snd]
        change _ =
          (TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₂).val
        rw [TauCeti.SchemePointTopology.chartPoint_val]
        congr 2
        apply CommRingCat.hom_ext
        ext a
        have hl : u₁₂ (algebraMap (B₀ ⊗[F] B₀) L (1 ⊗ₜ[F] a)) =
            Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (1 ⊗ₜ[F] a) :=
          IsLocalization.lift_eq (M := Submonoid.powers h) (S := L)
            (g := (Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _)).toRingHom) _ _
        change u₁₂ (algebraMap (B₀ ⊗[F] B₀) L (1 ⊗ₜ[F] a)) = u₂ a
        rw [hl]
        change u₁ 1 * u₂ a = u₂ a
        rw [map_one, one_mul]
    calc ((CartesianMonoidalCategory.lift
            (pointsEquivOverHom G
              (TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₁))
            (pointsEquivOverHom G
              (TauCeti.SchemePointTopology.chartPoint G.X.hom
                (CommAlgCat.of F B₀) i hi u₂))) ≫
          μ[G.X]).left
        = (CartesianMonoidalCategory.lift
            (pointsEquivOverHom G
              (TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₁))
            (pointsEquivOverHom G
              (TauCeti.SchemePointTopology.chartPoint G.X.hom
                (CommAlgCat.of F B₀) i hi u₂))).left ≫
          μ[G.X].left := rfl
      _ = (Spec.map (CommRingCat.ofHom u₁₂.toRingHom) ≫ ℓ ≫ j₂) ≫ μ[G.X].left := by
          rw [← hcomp_lift]
      _ = Spec.map (CommRingCat.ofHom u₁₂.toRingHom) ≫ (ℓ ≫ j₂ ≫ μ[G.X].left) := by
          simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom u₁₂.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom μs.toRingHom) ≫ i) := by rw [← hμs]
      _ = Spec.map (CommRingCat.ofHom (u₁₂.comp μs).toRingHom) ≫ i := by
          rw [← Category.assoc, ← Spec.map_comp]
          rfl
  have hex_d : ∃ d : ℕ, ∀ k : Fin n, ∃ Q : B₀ ⊗[F] B₀,
      algebraMap (B₀ ⊗[F] B₀) L Q = algebraMap (B₀ ⊗[F] B₀) L (h ^ d) * μs (x k) := by
    have h1 (k : Fin n) : ∃ d_k : ℕ, ∃ Q : B₀ ⊗[F] B₀,
        algebraMap (B₀ ⊗[F] B₀) L Q = algebraMap (B₀ ⊗[F] B₀) L (h ^ d_k) * μs (x k) := by
      obtain ⟨⟨Q, ⟨_, d_k, rfl⟩⟩, hq⟩ := IsLocalization.surj (Submonoid.powers h) (μs (x k))
      refine ⟨d_k, Q, ?_⟩
      rw [mul_comm]
      exact hq.symm
    choose dk Qk hQk using h1
    let d : ℕ := Finset.univ.sup dk
    refine ⟨d, fun k ↦ ⟨h ^ (d - dk k) * Qk k, ?_⟩⟩
    have hle : dk k ≤ d := Finset.le_sup (Finset.mem_univ k)
    calc algebraMap (B₀ ⊗[F] B₀) L (h ^ (d - dk k) * Qk k) =
          algebraMap _ L (h ^ (d - dk k)) * algebraMap _ L (Qk k) := map_mul _ _ _
      _ = algebraMap _ L (h ^ (d - dk k)) * (algebraMap _ L (h ^ dk k) * μs (x k)) := by
            rw [hQk k]
      _ = algebraMap _ L (h ^ d) * μs (x k) := by
            rw [← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨d, hQ⟩ := hex_d
  choose Q hQ_eq using hQ
  let R₂ : Fin n → B₀ ⊗[F] B₀ := fun k ↦ Q k - h ^ d * (x k ⊗ₜ[F] 1 + 1 ⊗ₜ[F] x k)
  have hR₂_left (k : Fin n) (u₁ : B₀ →ₐ[F] F)
      (hu : Algebra.TensorProduct.lift u₁ ε₀ (fun _ _ ↦ mul_comm _ _) h ≠ 0) :
      Algebra.TensorProduct.lift u₁ ε₀ (fun _ _ ↦ mul_comm _ _) (R₂ k) = 0 := by
    have hch := hmul_chart u₁ ε₀ hu
    change TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₁ *
        TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi ε₀ = _ at hch
    rw [show TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi ε₀ = 1 from
      hε₀, mul_one] at hch
    have hu₁_eq := TauCeti.SchemePointTopology.chartPoint_injective G.X.hom
      (CommAlgCat.of F B₀) i hi hch
    let u₁₂ : L →ₐ[F] F :=
      IsLocalization.liftAlgHom (M := Submonoid.powers h) (S := L)
        (f := Algebra.TensorProduct.lift u₁ ε₀ (fun _ _ ↦ mul_comm _ _)) (by
          rintro ⟨_, m, rfl⟩
          simpa using (Ne.isUnit hu).pow m)
    have hx_val : u₁₂ (μs (x k)) = u₁ (x k) := by
      have h1 := congrArg (fun f : B₀ →ₐ[F] F ↦ f (x k)) hu₁_eq
      simpa [u₁₂] using h1.symm
    have hQ_val := congrArg u₁₂ (hQ_eq k)
    simp only [map_mul] at hQ_val
    have hcomp_eq : ∀ z : B₀ ⊗[F] B₀,
        u₁₂ (algebraMap (B₀ ⊗[F] B₀) L z) =
          Algebra.TensorProduct.lift u₁ ε₀ (fun _ _ ↦ mul_comm _ _) z := fun z ↦
      IsLocalization.lift_eq (S := L) _ z
    rw [hcomp_eq, hcomp_eq, hx_val] at hQ_val
    have hL1 : Algebra.TensorProduct.lift u₁ ε₀ (fun _ _ ↦ mul_comm _ _) (x k ⊗ₜ[F] 1) =
        u₁ (x k) := by
      change u₁ (x k) * ε₀ 1 = u₁ (x k)
      rw [map_one, mul_one]
    have hL2 : Algebra.TensorProduct.lift u₁ ε₀ (fun _ _ ↦ mul_comm _ _) (1 ⊗ₜ[F] x k) = 0 := by
      change u₁ 1 * ε₀ (x k) = 0
      rw [map_one, one_mul, hx_eps k]
    simp only [R₂, map_sub, map_mul, map_add, sub_eq_zero]
    rw [hL1, hL2, add_zero]
    exact hQ_val
  have hR₂_right (k : Fin n) (u₂ : B₀ →ₐ[F] F)
      (hu : Algebra.TensorProduct.lift ε₀ u₂ (fun _ _ ↦ mul_comm _ _) h ≠ 0) :
      Algebra.TensorProduct.lift ε₀ u₂ (fun _ _ ↦ mul_comm _ _) (R₂ k) = 0 := by
    have hch := hmul_chart ε₀ u₂ hu
    change TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi ε₀ *
        TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₂ = _ at hch
    rw [show TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi ε₀ = 1 from
      hε₀, one_mul] at hch
    have hu₂_eq := TauCeti.SchemePointTopology.chartPoint_injective G.X.hom
      (CommAlgCat.of F B₀) i hi hch
    let u₁₂ : L →ₐ[F] F :=
      IsLocalization.liftAlgHom (M := Submonoid.powers h) (S := L)
        (f := Algebra.TensorProduct.lift ε₀ u₂ (fun _ _ ↦ mul_comm _ _)) (by
          rintro ⟨_, m, rfl⟩
          simpa using (Ne.isUnit hu).pow m)
    have hx_val : u₁₂ (μs (x k)) = u₂ (x k) := by
      have h1 := congrArg (fun f : B₀ →ₐ[F] F ↦ f (x k)) hu₂_eq
      simpa [u₁₂] using h1.symm
    have hQ_val := congrArg u₁₂ (hQ_eq k)
    simp only [map_mul] at hQ_val
    have hcomp_eq : ∀ z : B₀ ⊗[F] B₀,
        u₁₂ (algebraMap (B₀ ⊗[F] B₀) L z) =
          Algebra.TensorProduct.lift ε₀ u₂ (fun _ _ ↦ mul_comm _ _) z := fun z ↦
      IsLocalization.lift_eq (S := L) _ z
    rw [hcomp_eq, hcomp_eq, hx_val] at hQ_val
    have hR1 : Algebra.TensorProduct.lift ε₀ u₂ (fun _ _ ↦ mul_comm _ _) (x k ⊗ₜ[F] 1) = 0 := by
      change ε₀ (x k) * u₂ 1 = 0
      rw [map_one, mul_one, hx_eps k]
    have hR2 : Algebra.TensorProduct.lift ε₀ u₂ (fun _ _ ↦ mul_comm _ _) (1 ⊗ₜ[F] x k) =
        u₂ (x k) := by
      change ε₀ 1 * u₂ (x k) = u₂ (x k)
      rw [map_one, one_mul]
    simp only [R₂, map_sub, map_mul, map_add, sub_eq_zero]
    rw [hR1, hR2, zero_add]
    exact hQ_val
  let gen₂ : Fin n ⊕ Fin n → B₀ ⊗[F] B₀ :=
    Sum.elim (fun k ↦ x k ⊗ₜ[F] 1) (fun k ↦ 1 ⊗ₜ[F] x k)
  let evalGen : MvPolynomial (Fin n ⊕ Fin n) F →ₐ[F] (B₀ ⊗[F] B₀) := MvPolynomial.aeval gen₂
  have hevalGen_surj : Function.Surjective evalGen := by
    rw [← AlgHom.range_eq_top, eq_top_iff]
    intro z _
    have hz_mem : ∀ w : B₀ ⊗[F] B₀, w ∈ evalGen.range := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        have ha : a ∈ Algebra.adjoin F (Set.range x) := hx_gen ▸ Algebra.mem_top
        have hb : b ∈ Algebra.adjoin F (Set.range x) := hx_gen ▸ Algebra.mem_top
        have h1 : a ⊗ₜ[F] (1 : B₀) ∈ evalGen.range := by
          refine Algebra.adjoin_induction (p := fun a _ ↦ a ⊗ₜ[F] (1 : B₀) ∈ evalGen.range)
            (fun _ hmem ↦ by
              obtain ⟨k, rfl⟩ := hmem
              exact ⟨MvPolynomial.X (Sum.inl k), by simp [evalGen, gen₂]⟩)
            (fun r ↦ ⟨MvPolynomial.C r, by
              change evalGen (MvPolynomial.C r) = (algebraMap F B₀) r ⊗ₜ[F] 1
              rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply]⟩)
            (fun _ _ _ _ ha₁ ha₂ ↦ by
              rw [TensorProduct.add_tmul]
              exact Subalgebra.add_mem _ ha₁ ha₂)
            (fun _ _ _ _ ha₁ ha₂ ↦ by
              rw [← mul_one (1 : B₀), ← Algebra.TensorProduct.tmul_mul_tmul]
              exact Subalgebra.mul_mem _ ha₁ ha₂)
            ha
        have h2 : (1 : B₀) ⊗ₜ[F] b ∈ evalGen.range := by
          refine Algebra.adjoin_induction (p := fun b _ ↦ (1 : B₀) ⊗ₜ[F] b ∈ evalGen.range)
            (fun _ hmem ↦ by
              obtain ⟨k, rfl⟩ := hmem
              exact ⟨MvPolynomial.X (Sum.inr k), by simp [evalGen, gen₂]⟩)
            (fun r ↦ ⟨MvPolynomial.C r, by
              change evalGen (MvPolynomial.C r) = 1 ⊗ₜ[F] (algebraMap F B₀) r
              rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply,
                Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
                ← Algebra.algebraMap_eq_smul_one]⟩)
            (fun _ _ _ _ hb₁ hb₂ ↦ by
              rw [TensorProduct.tmul_add]
              exact Subalgebra.add_mem _ hb₁ hb₂)
            (fun _ _ _ _ hb₁ hb₂ ↦ by
              rw [← mul_one (1 : B₀), ← Algebra.TensorProduct.tmul_mul_tmul]
              exact Subalgebra.mul_mem _ hb₁ hb₂)
            hb
        have hmul_ab : a ⊗ₜ[F] b = (a ⊗ₜ[F] (1 : B₀)) * ((1 : B₀) ⊗ₜ[F] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hmul_ab]
        exact Subalgebra.mul_mem _ h1 h2
      | add a b ha hb => exact Subalgebra.add_mem _ ha hb
    exact hz_mem z
  obtain ⟨H_raw, hH_raw⟩ := hevalGen_surj h
  let H₀ : MvPolynomial (Fin n ⊕ Fin n) F := H_raw - MvPolynomial.C 1
  have hH₀_const : H₀.coeff 0 = 0 := by
    have hev : MvPolynomial.aeval (0 : Fin n ⊕ Fin n → F) H_raw = 1 := by
      have hcomp :
          (Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _)).comp evalGen =
            MvPolynomial.aeval (0 : Fin n ⊕ Fin n → F) := by
        apply MvPolynomial.algHom_ext
        rintro (k | k)
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inl, gen₂]
          change ε₀ (x k) * ε₀ 1 = 0
          rw [hx_eps k, zero_mul]
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inr, gen₂]
          change ε₀ 1 * ε₀ (x k) = 0
          rw [hx_eps k, mul_zero]
      calc MvPolynomial.aeval (0 : Fin n ⊕ Fin n → F) H_raw =
            Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _) (evalGen H_raw) := by
              rw [← hcomp]; rfl
        _ = ε₀₂ h := by rw [hH_raw]
        _ = 1 := hε₀h
    rw [MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq] at hev
    change H_raw.coeff 0 = 1 at hev
    simp [H₀, hev]
  have hF_raw (k : Fin n) : ∃ F_raw : MvPolynomial (Fin n ⊕ Fin n) F, evalGen F_raw = R₂ k :=
    hevalGen_surj (R₂ k)
  choose F_raw hF_raw_eq using hF_raw
  let zeroL : MvPolynomial (Fin n ⊕ Fin n) F →ₐ[F] MvPolynomial (Fin n ⊕ Fin n) F :=
    MvPolynomial.aeval (fun i ↦ if Sum.isLeft i then 0 else MvPolynomial.X i)
  let zeroR : MvPolynomial (Fin n ⊕ Fin n) F →ₐ[F] MvPolynomial (Fin n ⊕ Fin n) F :=
    MvPolynomial.aeval (fun i ↦ if Sum.isRight i then 0 else MvPolynomial.X i)
  let zeroLR : MvPolynomial (Fin n ⊕ Fin n) F →ₐ[F] MvPolynomial (Fin n ⊕ Fin n) F :=
    MvPolynomial.aeval 0
  let G_poly : Fin n → MvPolynomial (Fin n ⊕ Fin n) F := fun k ↦
    F_raw k - zeroR (F_raw k) - zeroL (F_raw k) + zeroLR (F_raw k)
  have hG_degL (k : Fin n) (m : Fin n ⊕ Fin n →₀ ℕ) (hm : m ∈ (G_poly k).support) :
      ∃ j : Fin n, 1 ≤ m (Sum.inl j) := by
    by_contra hcon
    push Not at hcon
    have hzero_inl : ∀ i : Fin n ⊕ Fin n, Sum.isLeft i = true → m i = 0 := by
      rintro (j | j) hj
      · have := hcon j; omega
      · simp at hj
    have hzm : zeroL (G_poly k) = 0 := by
      simp only [G_poly, map_add, map_sub]
      have h1 : zeroL (zeroR (F_raw k)) = zeroLR (F_raw k) := by
        rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext
        rintro (j | j) <;> simp [zeroL, zeroR, zeroLR]
      have h2 : zeroL (zeroL (F_raw k)) = zeroL (F_raw k) := by
        rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext
        rintro (j | j) <;> simp [zeroL]
      have h3 : zeroL (zeroLR (F_raw k)) = zeroLR (F_raw k) := by
        rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext
        rintro (j | j) <;> simp [zeroL, zeroLR]
      rw [h1, h2, h3]; ring
    have hcz := coeff_aeval_zero_if (fun i ↦ Sum.isLeft i = true) (G_poly k) hzero_inl
    change (zeroL (G_poly k)).coeff m = (G_poly k).coeff m at hcz
    simp only [hzm, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcz
    exact (MvPolynomial.mem_support_iff.mp hm) hcz.symm
  have hG_degR (k : Fin n) (m : Fin n ⊕ Fin n →₀ ℕ) (hm : m ∈ (G_poly k).support) :
      ∃ j : Fin n, 1 ≤ m (Sum.inr j) := by
    by_contra hcon
    push Not at hcon
    have hzero_inr : ∀ i : Fin n ⊕ Fin n, Sum.isRight i = true → m i = 0 := by
      rintro (j | j) hj
      · simp at hj
      · have := hcon j; omega
    have hzm : zeroR (G_poly k) = 0 := by
      simp only [G_poly, map_add, map_sub]
      have h1 : zeroR (zeroR (F_raw k)) = zeroR (F_raw k) := by
        rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext
        rintro (j | j) <;> simp [zeroR]
      have h2 : zeroR (zeroL (F_raw k)) = zeroLR (F_raw k) := by
        rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext
        rintro (j | j) <;> simp [zeroL, zeroR, zeroLR]
      have h3 : zeroR (zeroLR (F_raw k)) = zeroLR (F_raw k) := by
        rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext
        rintro (j | j) <;> simp [zeroR, zeroLR]
      rw [h1, h2, h3]; ring
    have hcz := coeff_aeval_zero_if (fun i ↦ Sum.isRight i = true) (G_poly k) hzero_inr
    change (zeroR (G_poly k)).coeff m = (G_poly k).coeff m at hcz
    simp only [hzm, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcz
    exact (MvPolynomial.mem_support_iff.mp hm) hcz.symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hπ_ne : (π : F) ≠ 0 := Subtype.coe_ne_coe.mpr hπ.ne_zero
  have hπ_max : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  let nf := TauCeti.normalizedNontriviallyNormedField F
  have htop : TauCeti.normalizedNormedFieldTopology F = ‹TopologicalSpace F› :=
    TauCeti.normalizedNormedField_topology_eq F
  have hπ_norm_lt : @norm F nf.toNorm (π : F) < 1 := by
    change ((TauCeti.normalizedAbsoluteValue F (π : F) : ℚ) : ℝ) < 1
    exact_mod_cast (TauCeti.normalizedAbsoluteValue_lt_one_iff (π : F)).mpr (by
      rw [← (ValuativeRel.valuation F).mem_maximalIdeal_iff]
      change π ∈ IsLocalRing.maximalIdeal 𝒪[F]
      rw [hπ_max]
      exact Ideal.subset_span (Set.mem_singleton π))
  let ball : ℕ → Set F := fun m ↦ {z : F | ∃ u : 𝒪[F], z = (π : F) ^ m * (u : F)}
  have hball_zero (m : ℕ) : (0 : F) ∈ ball m := ⟨0, by simp⟩
  have hball_add {m : ℕ} {a b : F} (ha : a ∈ ball m) (hb : b ∈ ball m) : a + b ∈ ball m := by
    obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, by simp [mul_add]⟩
  have hball_sub {m : ℕ} {a b : F} (ha : a ∈ ball m) (hb : b ∈ ball m) : a - b ∈ ball m := by
    obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
    exact ⟨u - v, by simp [mul_sub]⟩
  have hball_mul {a b : ℕ} {z₁ z₂ : F} (h₁ : z₁ ∈ ball a) (h₂ : z₂ ∈ ball b) :
      z₁ * z₂ ∈ ball (a + b) := by
    obtain ⟨u₁, rfl⟩ := h₁; obtain ⟨u₂, rfl⟩ := h₂
    refine ⟨u₁ * u₂, ?_⟩
    simp only [Subring.coe_mul, pow_add]
    ring
  have hball_int {m : ℕ} {z : F} (hz : z ∈ ball m) (u : 𝒪[F]) : z * (u : F) ∈ ball m := by
    obtain ⟨v, rfl⟩ := hz
    exact ⟨v * u, by simp [mul_assoc]⟩
  have hball_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : ball m₂ ⊆ ball m₁ := by
    rintro z ⟨u, rfl⟩
    refine ⟨π ^ (m₂ - m₁) * u, ?_⟩
    simp only [SubmonoidClass.coe_pow, Subring.coe_mul, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hm]
  have hball_cpt (m : ℕ) : IsCompact (ball m) := by
    have hc : IsCompact (Set.range fun u : 𝒪[F] ↦ (π : F) ^ m * (u : F)) :=
      isCompact_range (continuous_const.mul continuous_subtype_val)
    simpa [ball, Set.range, eq_comm] using hc
  have hball_open (m : ℕ) : IsOpen (ball m) := by
    let hhomeo := Homeomorph.mulLeft₀ ((π : F) ^ m) (pow_ne_zero m hπ_ne)
    have hmul_eq : ball m = hhomeo '' (𝒪[F] : Set F) := by
      ext z; simp [ball, hhomeo, Set.mem_image, eq_comm]
    rw [hmul_eq, hhomeo.isOpen_image]
    simpa [TauCeti.range_ofId_integer] using TauCeti.isOpenEmbedding_ofId_integer.isOpen_range
  have hball_basis (S : Set F) (hS : S ∈ 𝓝 (0 : F)) : ∃ m : ℕ, ball m ⊆ S := by
    rw [← htop] at hS
    let _ := nf
    obtain ⟨r, hrpos, hrball⟩ := Metric.mem_nhds_iff.mp hS
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hrpos hπ_norm_lt
    refine ⟨m, fun z ⟨u, hz⟩ ↦ hrball ?_⟩
    rw [Metric.mem_ball, dist_zero_right, hz, norm_mul, norm_pow]
    have hu_le : ‖(u : F)‖ ≤ 1 := by
      rw [TauCeti.normalizedNormedField_norm_def]
      exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one (u : F)).mp u.2
    calc ‖(π : F)‖ ^ m * ‖(u : F)‖ ≤ ‖(π : F)‖ ^ m * 1 := by gcongr
      _ = ‖(π : F)‖ ^ m := mul_one _
      _ < r := hm
  have hclear (c : F) : ∃ N : ℕ, (π : F) ^ N * c ∈ 𝒪[F] := by
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc]⟩
    · let _ := nf
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hcpos) hπ_norm_lt
      refine ⟨N, ?_⟩
      rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
      have hnorm : ‖(π : F) ^ N * c‖ ≤ 1 := by
        rw [norm_mul, norm_pow]
        calc ‖(π : F)‖ ^ N * ‖c‖ ≤ (‖c‖)⁻¹ * ‖c‖ := by gcongr
          _ = 1 := inv_mul_cancel₀ hcpos.ne'
      rw [TauCeti.normalizedNormedField_norm_def] at hnorm
      exact_mod_cast hnorm
  let coeffFinset : Finset F :=
    H₀.support.image (fun m ↦ H₀.coeff m) ∪
      Finset.univ.biUnion fun k ↦ (G_poly k).support.image (fun m ↦ (G_poly k).coeff m)
  have hN_ex : ∃ N : ℕ, ∀ c ∈ coeffFinset, (π : F) ^ N * c ∈ 𝒪[F] := by
    choose Nc hNc using fun c : F ↦ hclear c
    let N := coeffFinset.sup Nc
    refine ⟨N, fun c hc ↦ ?_⟩
    have hle : Nc c ≤ N := Finset.le_sup hc
    have hmul : (π : F) ^ N * c = (π : F) ^ (N - Nc c) * ((π : F) ^ Nc c * c) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hmul]
    exact mul_mem (pow_mem π.2 _) (hNc c)
  obtain ⟨N0, hN0⟩ := hN_ex
  let N := max N0 1
  have hN_clear (c : F) (hc : c ∈ coeffFinset) : (π : F) ^ N * c ∈ 𝒪[F] := by
    have hle : N0 ≤ N := le_max_left N0 1
    have hmul : (π : F) ^ N * c = (π : F) ^ (N - N0) * ((π : F) ^ N0 * c) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hmul]
    exact mul_mem (pow_mem π.2 _) (hN0 c hc)
  let M := N + 1
  let K : ℕ → Set (B₀ →ₐ[F] F) := fun m ↦ {u | ∀ k : Fin n, u (x k) ∈ ball m}
  have hK_open (m : ℕ) : IsOpen (K m) := by
    have heq : K m = ⋂ k : Fin n, (fun u : B₀ →ₐ[F] F ↦ u (x k)) ⁻¹' ball m := by
      ext u; simp [K]
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦
      (hball_open m).preimage (TauCeti.PointTopology.continuous_eval (x k))
  have hK_cpt (m : ℕ) : IsCompact (K m) := by
    let ev : (B₀ →ₐ[F] F) → (Fin n → F) := fun u k ↦ u (x k)
    have hemb := TauCeti.PointTopology.isClosedEmbedding_eval_generators (R := F) (a := x) hx_gen
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ ball m) :=
      isCompact_univ_pi fun _ ↦ hball_cpt m
    have himg : ev '' K m = Set.range ev ∩ Set.pi Set.univ fun _ : Fin n ↦ ball m := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, rfl⟩, fun k _ ↦ hu k⟩
      · rintro ⟨⟨u, rfl⟩, hv⟩
        exact ⟨u, fun k ↦ hv k trivial, rfl⟩
    rw [hemb.isCompact_iff, himg]
    exact hbox.inter_left hemb.isClosed_range
  have hε_mem (m : ℕ) : ε₀ ∈ K m := fun k ↦ by
    rw [hx_eps k]
    exact hball_zero m
  have hprod_ball (m : ℕ) (hm : M ≤ m) (u₁ u₂ : B₀ →ₐ[F] F)
      (h₁ : u₁ ∈ K m) (h₂ : u₂ ∈ K m) :
      let v : Fin n ⊕ Fin n → F := Sum.elim (fun k ↦ u₁ (x k)) (fun k ↦ u₂ (x k))
      ∃ hval : 𝒪[F],
        Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) h = 1 + (π : F) * (hval : F) := by
    intro v
    have hv_ball : ∀ i : Fin n ⊕ Fin n, v i ∈ ball m := by
      rintro (k | k)
      · exact h₁ k
      · exact h₂ k
    have hev_eq :
        Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) h =
          1 + MvPolynomial.aeval v H₀ := by
      have hcomp :
          (Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _)).comp evalGen =
            MvPolynomial.aeval v := by
        apply MvPolynomial.algHom_ext
        rintro (k | k)
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inl, gen₂, v]
          change u₁ (x k) * u₂ 1 = u₁ (x k)
          rw [map_one, mul_one]
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inr, gen₂, v]
          change u₁ 1 * u₂ (x k) = u₂ (x k)
          rw [map_one, one_mul]
      calc Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) h
            = Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (evalGen H_raw) := by
              rw [hH_raw]
        _ = MvPolynomial.aeval v H_raw := by rw [← hcomp]; rfl
        _ = 1 + MvPolynomial.aeval v H₀ := by
            simp [H₀, map_sub]
    have haeval_sum (q : MvPolynomial (Fin n ⊕ Fin n) F) :
        MvPolynomial.aeval v q =
          ∑ d₀ ∈ q.support, q.coeff d₀ * (d₀.prod fun i e ↦ v i ^ e) := by
      conv_lhs => rw [MvPolynomial.as_sum q]
      simp only [map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hev_eq, haeval_sum]
    have hterm (d₀ : Fin n ⊕ Fin n →₀ ℕ) (hd₀ : d₀ ∈ H₀.support) :
        (H₀.coeff d₀) * (d₀.prod fun i e ↦ v i ^ e) ∈ ball 1 := by
      have hd₀_ne : d₀ ≠ 0 := by
        intro h0
        subst h0
        exact (MvPolynomial.mem_support_iff.mp hd₀) hH₀_const
      obtain ⟨i₀, hi₀_supp⟩ := Finsupp.support_nonempty_iff.mpr hd₀_ne
      have hprod_ball : (d₀.prod fun i e ↦ v i ^ e) ∈ ball m := by
        rw [Finsupp.prod]
        have hrest : (∏ i ∈ d₀.support.erase i₀, v i ^ d₀ i) ∈ 𝒪[F] := by
          refine prod_mem fun i _ ↦ pow_mem ?_ _
          obtain ⟨u, hu⟩ := hball_mono (Nat.zero_le m) (hv_ball i)
          rw [hu, pow_zero, one_mul]
          exact u.2
        have hhead : v i₀ ^ d₀ i₀ ∈ ball m := by
          have hpos_i : 0 < d₀ i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀_supp)
          obtain ⟨k, hk⟩ : ∃ k, d₀ i₀ = k + 1 := ⟨d₀ i₀ - 1, by omega⟩
          rw [hk, pow_succ']
          have hpow_int : v i₀ ^ k ∈ 𝒪[F] := by
            refine pow_mem ?_ _
            obtain ⟨u0, hu0⟩ := hball_mono (Nat.zero_le m) (hv_ball i₀)
            rw [hu0, pow_zero, one_mul]; exact u0.2
          exact hball_int (hv_ball i₀) ⟨_, hpow_int⟩
        rw [← Finset.mul_prod_erase d₀.support (fun i ↦ v i ^ d₀ i) hi₀_supp]
        exact hball_int hhead ⟨_, hrest⟩
      have hc_mem : (π : F) ^ N * (H₀.coeff d₀) ∈ 𝒪[F] :=
        hN_clear (H₀.coeff d₀) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd₀))
      obtain ⟨u_m, hu_m⟩ := hprod_ball
      rw [hu_m]
      have hpow : (π : F) ^ m = (π : F) ^ (m - N) * (π : F) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      have heq_mul : H₀.coeff d₀ * ((π : F) ^ (m - N) * (π : F) ^ N * (u_m : F)) =
          (π : F) ^ (m - N) * (((π : F) ^ N * H₀.coeff d₀) * (u_m : F)) := by ring
      rw [heq_mul]
      refine hball_mono (show 1 ≤ m - N by omega) ⟨⟨_, hc_mem⟩ * u_m, rfl⟩
    have hsum_ball : ∑ d₀ ∈ H₀.support, H₀.coeff d₀ * (d₀.prod fun i e ↦ v i ^ e) ∈ ball 1 :=
      Finset.sum_induction _ (· ∈ ball 1) (fun _ _ ha hb ↦ hball_add ha hb) (hball_zero 1) hterm
    obtain ⟨hval, hhval⟩ := hsum_ball
    rw [pow_one] at hhval
    exact ⟨hval, by rw [hhval]⟩
  have hunit_of_ball_one (z : 𝒪[F]) :
      1 + (π : F) * (z : F) ≠ 0 ∧ (1 + (π : F) * (z : F))⁻¹ ∈ 𝒪[F] := by
    let w : 𝒪[F] := 1 + π * z
    have hw_unit : IsUnit w := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hw_max
      have hπz_max : π * z ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
        rw [hπ_max]
        exact Ideal.mul_mem_right z _ (Ideal.subset_span (Set.mem_singleton π))
      have h1_max : (1 : 𝒪[F]) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
        simpa [w] using sub_mem hw_max hπz_max
      exact (IsLocalRing.maximalIdeal.isMaximal (𝒪[F])).ne_top
        ((Ideal.eq_top_iff_one _).mpr h1_max)
    obtain ⟨u, hu⟩ := hw_unit
    have hcoe : (1 + (π : F) * (z : F)) = ((u : 𝒪[F]) : F) := by
      exact_mod_cast hu.symm
    refine ⟨?_, ?_⟩
    · rw [hcoe]
      exact Subtype.coe_ne_coe.mpr u.ne_zero
    · have hinv_coe : (1 + (π : F) * (z : F))⁻¹ = (((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
        rw [hcoe]
        apply inv_eq_of_mul_eq_one_right
        change ((u : 𝒪[F]) : F) * ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = (1 : 𝒪[F])
        exact_mod_cast u.mul_inv
      rw [hinv_coe]
      exact (u⁻¹ : 𝒪[F]ˣ).val.2
  have hmul_congr (m : ℕ) (hm : M ≤ m) (u₁ u₂ : B₀ →ₐ[F] F) (h₁ : u₁ ∈ K m) (h₂ : u₂ ∈ K m) :
      ∃ u₃ : B₀ →ₐ[F] F,
        TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₁ *
          TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₂ =
        TauCeti.SchemePointTopology.chartPoint G.X.hom (CommAlgCat.of F B₀) i hi u₃ ∧
        ∀ k : Fin n, u₃ (x k) - (u₁ (x k) + u₂ (x k)) ∈ ball (m + 1) := by
    obtain ⟨w₁₂, hw₁₂⟩ := hprod_ball m hm u₁ u₂ h₁ h₂
    obtain ⟨w₁, hw₁⟩ := hprod_ball m hm u₁ ε₀ h₁ (hε_mem m)
    obtain ⟨w₂, hw₂⟩ := hprod_ball m hm ε₀ u₂ (hε_mem m) h₂
    have hu₁₂_ne : Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) h ≠ 0 := by
      rw [hw₁₂]; exact (hunit_of_ball_one w₁₂).1
    have hu₁_ne : Algebra.TensorProduct.lift u₁ ε₀ (fun _ _ ↦ mul_comm _ _) h ≠ 0 := by
      rw [hw₁]; exact (hunit_of_ball_one w₁).1
    have hu₂_ne : Algebra.TensorProduct.lift ε₀ u₂ (fun _ _ ↦ mul_comm _ _) h ≠ 0 := by
      rw [hw₂]; exact (hunit_of_ball_one w₂).1
    let u₁₂ : L →ₐ[F] F :=
      IsLocalization.liftAlgHom (M := Submonoid.powers h) (S := L)
        (f := Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _)) (by
          rintro ⟨_, k, rfl⟩
          simpa using (Ne.isUnit hu₁₂_ne).pow k)
    refine ⟨u₁₂.comp μs, hmul_chart u₁ u₂ hu₁₂_ne, fun k ↦ ?_⟩
    let v : Fin n ⊕ Fin n → F := Sum.elim (fun k ↦ u₁ (x k)) (fun k ↦ u₂ (x k))
    have hcomp_eq : ∀ z : B₀ ⊗[F] B₀,
        u₁₂ (algebraMap (B₀ ⊗[F] B₀) L z) =
          Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) z := fun z ↦
      IsLocalization.lift_eq (S := L) _ z
    have hQ_val := congrArg u₁₂ (hQ_eq k)
    simp only [map_mul] at hQ_val
    rw [hcomp_eq, hcomp_eq] at hQ_val
    have hR₂_val :
        (Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) h) ^ d *
          ((u₁₂.comp μs) (x k) - (u₁ (x k) + u₂ (x k))) =
        Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (R₂ k) := by
      simp only [R₂, map_sub, map_mul, map_add, map_pow, AlgHom.coe_comp, Function.comp_apply]
      have hL_x : Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (x k ⊗ₜ[F] 1) =
          u₁ (x k) := by
        change u₁ (x k) * u₂ 1 = u₁ (x k)
        rw [map_one, mul_one]
      have hR_x : Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (1 ⊗ₜ[F] x k) =
          u₂ (x k) := by
        change u₁ 1 * u₂ (x k) = u₂ (x k)
        rw [map_one, one_mul]
      have hQ_val' :
          Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (Q k) =
            Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) h ^ d *
              u₁₂ (μs (x k)) := by
        simpa [map_pow] using hQ_val
      rw [hL_x, hR_x, hQ_val']
      ring
    have heval_G :
        Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (R₂ k) =
          MvPolynomial.aeval v (G_poly k) := by
      have hcomp_v :
          (Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _)).comp evalGen =
            MvPolynomial.aeval v := by
        apply MvPolynomial.algHom_ext
        rintro (j | j)
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inl, gen₂, v]
          change u₁ (x j) * u₂ 1 = u₁ (x j)
          rw [map_one, mul_one]
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inr, gen₂, v]
          change u₁ 1 * u₂ (x j) = u₂ (x j)
          rw [map_one, one_mul]
      have hcomp_L :
          ((Algebra.TensorProduct.lift ε₀ u₂ (fun _ _ ↦ mul_comm _ _)).comp evalGen) =
            (MvPolynomial.aeval v).comp zeroL := by
        apply MvPolynomial.algHom_ext
        rintro (j | j)
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inl, gen₂, zeroL, Sum.isLeft_inl, ↓reduceIte, map_zero]
          change ε₀ (x j) * u₂ 1 = 0
          rw [hx_eps j, zero_mul]
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inr, gen₂, zeroL, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, v]
          change ε₀ 1 * u₂ (x j) = u₂ (x j)
          rw [map_one, one_mul]
      have hcomp_R :
          ((Algebra.TensorProduct.lift u₁ ε₀ (fun _ _ ↦ mul_comm _ _)).comp evalGen) =
            (MvPolynomial.aeval v).comp zeroR := by
        apply MvPolynomial.algHom_ext
        rintro (j | j)
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inl, gen₂, zeroR, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, v]
          change u₁ (x j) * ε₀ 1 = u₁ (x j)
          rw [map_one, mul_one]
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inr, gen₂, zeroR, Sum.isRight_inr, ↓reduceIte, map_zero]
          change u₁ 1 * ε₀ (x j) = 0
          rw [hx_eps j, mul_zero]
      have hcomp_LR :
          ((Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _)).comp evalGen) =
            (MvPolynomial.aeval v).comp zeroLR := by
        apply MvPolynomial.algHom_ext
        rintro (j | j)
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inl, gen₂, zeroLR, Pi.zero_apply, map_zero]
          change ε₀ (x j) * ε₀ 1 = 0
          rw [hx_eps j, zero_mul]
        · simp only [AlgHom.coe_comp, Function.comp_apply, evalGen, MvPolynomial.aeval_X,
            Sum.elim_inr, gen₂, zeroLR, Pi.zero_apply, map_zero]
          change ε₀ 1 * ε₀ (x j) = 0
          rw [hx_eps j, mul_zero]
      have hR_00 : Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _) (R₂ k) = 0 := by
        apply hR₂_left k ε₀
        rw [hε₀h]
        exact one_ne_zero
      calc Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) (R₂ k)
            = MvPolynomial.aeval v (F_raw k) := by
              rw [← hF_raw_eq k, ← hcomp_v]; rfl
        _ = MvPolynomial.aeval v (F_raw k) -
              MvPolynomial.aeval v (zeroR (F_raw k)) -
              MvPolynomial.aeval v (zeroL (F_raw k)) +
              MvPolynomial.aeval v (zeroLR (F_raw k)) := by
              have h1 : MvPolynomial.aeval v (zeroR (F_raw k)) = 0 := by
                change ((MvPolynomial.aeval v).comp zeroR) (F_raw k) = 0
                rw [← hcomp_R, AlgHom.coe_comp, Function.comp_apply, hF_raw_eq k]
                exact hR₂_left k u₁ hu₁_ne
              have h2 : MvPolynomial.aeval v (zeroL (F_raw k)) = 0 := by
                change ((MvPolynomial.aeval v).comp zeroL) (F_raw k) = 0
                rw [← hcomp_L, AlgHom.coe_comp, Function.comp_apply, hF_raw_eq k]
                exact hR₂_right k u₂ hu₂_ne
              have h3 : MvPolynomial.aeval v (zeroLR (F_raw k)) = 0 := by
                change ((MvPolynomial.aeval v).comp zeroLR) (F_raw k) = 0
                rw [← hcomp_LR, AlgHom.coe_comp, Function.comp_apply, hF_raw_eq k]
                exact hR_00
              rw [h1, h2, h3]; ring
        _ = MvPolynomial.aeval v (G_poly k) := by
              simp [G_poly, map_add, map_sub]
    have haeval_sum_G :
        MvPolynomial.aeval v (G_poly k) =
          ∑ d₀ ∈ (G_poly k).support, (G_poly k).coeff d₀ * (d₀.prod fun i e ↦ v i ^ e) := by
      conv_lhs => rw [MvPolynomial.as_sum (G_poly k)]
      simp only [map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    rw [heval_G, haeval_sum_G] at hR₂_val
    have hsum_ball : ∑ d₀ ∈ (G_poly k).support,
        (G_poly k).coeff d₀ * (d₀.prod fun i e ↦ v i ^ e) ∈ ball (m + 1) := by
      refine Finset.sum_induction _ (· ∈ ball (m + 1)) (fun _ _ ha hb ↦ hball_add ha hb)
        (hball_zero _) fun d₀ hd₀ ↦ ?_
      obtain ⟨jL, hjL⟩ := hG_degL k d₀ hd₀
      obtain ⟨jR, hjR⟩ := hG_degR k d₀ hd₀
      have hiL_supp : Sum.inl jL ∈ d₀.support := Finsupp.mem_support_iff.mpr (by omega)
      have hiR_supp : Sum.inr jR ∈ d₀.support := Finsupp.mem_support_iff.mpr (by omega)
      have hne_LR : Sum.inl jL ≠ (Sum.inr jR : Fin n ⊕ Fin n) := Sum.inl_ne_inr
      have hrest :
          (∏ i ∈ (d₀.support.erase (Sum.inl jL)).erase (Sum.inr jR), v i ^ d₀ i) ∈ 𝒪[F] := by
        refine prod_mem fun i _ ↦ pow_mem ?_ _
        have hvi : v i ∈ ball m := by
          rcases i with j | j
          · exact h₁ j
          · exact h₂ j
        obtain ⟨u, hu⟩ := hball_mono (Nat.zero_le m) hvi
        rw [hu, pow_zero, one_mul]
        exact u.2
      have hheadL : v (Sum.inl jL) ^ d₀ (Sum.inl jL) ∈ ball m := by
        obtain ⟨t, ht⟩ : ∃ t, d₀ (Sum.inl jL) = t + 1 := ⟨d₀ (Sum.inl jL) - 1, by omega⟩
        rw [ht, pow_succ']
        have hpow_int : u₁ (x jL) ^ t ∈ 𝒪[F] := by
          refine pow_mem ?_ _
          obtain ⟨u, hu⟩ := hball_mono (Nat.zero_le m) (h₁ jL)
          rw [hu, pow_zero, one_mul]
          exact u.2
        change u₁ (x jL) * u₁ (x jL) ^ t ∈ ball m
        exact hball_int (h₁ jL) ⟨_, hpow_int⟩
      have hheadR : v (Sum.inr jR) ^ d₀ (Sum.inr jR) ∈ ball m := by
        obtain ⟨t, ht⟩ : ∃ t, d₀ (Sum.inr jR) = t + 1 := ⟨d₀ (Sum.inr jR) - 1, by omega⟩
        rw [ht, pow_succ']
        have hpow_int : u₂ (x jR) ^ t ∈ 𝒪[F] := by
          refine pow_mem ?_ _
          obtain ⟨u, hu⟩ := hball_mono (Nat.zero_le m) (h₂ jR)
          rw [hu, pow_zero, one_mul]
          exact u.2
        change u₂ (x jR) * u₂ (x jR) ^ t ∈ ball m
        exact hball_int (h₂ jR) ⟨_, hpow_int⟩
      have hprod_eq :
          (d₀.prod fun i e ↦ v i ^ e) =
            v (Sum.inl jL) ^ d₀ (Sum.inl jL) * v (Sum.inr jR) ^ d₀ (Sum.inr jR) *
              ∏ i ∈ (d₀.support.erase (Sum.inl jL)).erase (Sum.inr jR), v i ^ d₀ i := by
        rw [Finsupp.prod, ← Finset.mul_prod_erase d₀.support (fun i ↦ v i ^ d₀ i) hiL_supp,
          ← Finset.mul_prod_erase (d₀.support.erase (Sum.inl jL)) (fun i ↦ v i ^ d₀ i)
            (Finset.mem_erase.mpr ⟨hne_LR.symm, hiR_supp⟩)]
        ring
      have hprod_ball : (d₀.prod fun i e ↦ v i ^ e) ∈ ball (m + m) := by
        rw [hprod_eq]
        exact hball_int (hball_mul hheadL hheadR) ⟨_, hrest⟩
      have hc_mem : (π : F) ^ N * (G_poly k).coeff d₀ ∈ 𝒪[F] := by
        refine hN_clear _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ hd₀⟩
      obtain ⟨u_m, hu_m⟩ := hprod_ball
      rw [hu_m]
      have hpow : (π : F) ^ (m + m) = (π : F) ^ (m + m - N) * (π : F) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      have heq_mul : (G_poly k).coeff d₀ * ((π : F) ^ (m + m - N) * (π : F) ^ N * (u_m : F)) =
          (π : F) ^ (m + m - N) * (((π : F) ^ N * (G_poly k).coeff d₀) * (u_m : F)) := by ring
      rw [heq_mul]
      refine hball_mono (show m + 1 ≤ m + m - N by omega) ⟨⟨_, hc_mem⟩ * u_m, rfl⟩
    rw [← hR₂_val] at hsum_ball
    have hinv_mem :
        ((Algebra.TensorProduct.lift u₁ u₂ (fun _ _ ↦ mul_comm _ _) h) ^ d)⁻¹ ∈ 𝒪[F] := by
      rw [hw₁₂, ← inv_pow]
      exact pow_mem (hunit_of_ball_one w₁₂).2 d
    have hres := hball_int hsum_ball ⟨_, hinv_mem⟩
    rwa [mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hu₁₂_ne), one_mul] at hres
  let chart := TauCeti.SchemePointTopology.chartPoint (R := F) G.X.hom (CommAlgCat.of F B₀) i hi
  have hchart_emb :=
    TauCeti.SchemePointTopology.isOpenEmbedding_chartPoint
      (R := F) G.X.hom (CommAlgCat.of F B₀) i hi
  let K' : ℕ → Set (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) := fun m ↦ chart '' K m
  have hK'_mul (m : ℕ) (hm : M ≤ m) : ∀ a ∈ K' m, ∀ b ∈ K' m, a * b ∈ K' m := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    obtain ⟨u₃, hmul, hcongr⟩ := hmul_congr m hm u₁ u₂ hu₁ hu₂
    refine ⟨u₃, fun k ↦ ?_, hmul.symm⟩
    have hsum : u₁ (x k) + u₂ (x k) ∈ ball m := hball_add (hu₁ k) (hu₂ k)
    have hdiff : u₃ (x k) - (u₁ (x k) + u₂ (x k)) ∈ ball m :=
      hball_mono (Nat.le_succ m) (hcongr k)
    simpa using hball_add hdiff hsum
  have h1_mem (m : ℕ) : (1 : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) ∈ K' m :=
    ⟨ε₀, hε_mem m, hε₀⟩
  have hK'_inv : ∀ a ∈ K' M, a⁻¹ ∈ K' M :=
    inv_mem_of_isCompact_of_one_mem_of_mul_mem ((hK_cpt M).image hchart_emb.continuous)
      (h1_mem M) (hK'_mul M le_rfl)
  let U_sub : Subgroup (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    { carrier := K' M
      one_mem' := h1_mem M
      mul_mem' := fun ha hb ↦ hK'_mul M le_rfl _ ha _ hb
      inv_mem' := fun ha ↦ hK'_inv _ ha }
  let U : OpenSubgroup (TauCeti.SchemePointTopology.Points (R := F) G.X.hom) :=
    { toSubgroup := U_sub
      isOpen' := hchart_emb.isOpenMap _ (hK_open M) }
  refine ⟨U, (hK_cpt M).image hchart_emb.continuous, ?_⟩
  rw [TauCeti.isProP_iff]
  intro V
  have hp_mem_ball1 : (p : F) ∈ ball 1 := by
    have _ : CharP (IsLocalRing.ResidueField 𝒪[F]) p := TauCeti.charP_residueField_residueChar F
    have hp_max : (p : 𝒪[F]) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
    rw [hπ_max, Ideal.mem_span_singleton] at hp_max
    obtain ⟨u, hu⟩ := hp_max
    refine ⟨u, ?_⟩
    simpa [pow_one] using congrArg ((↑) : 𝒪[F] → F) hu
  have hV_open_G : IsOpen (Subtype.val '' (V : Set U)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ V.isOpen
  have h1V_G : chart ε₀ ∈ Subtype.val '' (V : Set U) := by
    have hce : chart ε₀ = 1 := hε₀
    exact hce ▸ ⟨1, V.one_mem', rfl⟩
  have hpre_nhds : chart ⁻¹' (Subtype.val '' (V : Set U)) ∈ 𝓝 ε₀ :=
    hchart_emb.continuous.continuousAt.preimage_mem_nhds
      (hV_open_G.mem_nhds h1V_G)
  have hbasis_r : ∃ r : ℕ, M ≤ r ∧ K r ⊆ chart ⁻¹' (Subtype.val '' (V : Set U)) := by
    let ev : (B₀ →ₐ[F] F) → (Fin n → F) := fun u k ↦ u (x k)
    have hev_emb :=
      TauCeti.PointTopology.isClosedEmbedding_eval_generators (R := F) (a := x) hx_gen
    rw [hev_emb.isEmbedding.nhds_eq_comap, Filter.mem_comap] at hpre_nhds
    obtain ⟨S_pi, hS_pi, hS_sub⟩ := hpre_nhds
    have hev0 : (fun k ↦ ε₀ (x k)) = 0 := funext hx_eps
    rw [hev0, nhds_pi, Filter.mem_pi] at hS_pi
    obtain ⟨I, _, t, ht_nhds, ht_sub⟩ := hS_pi
    let T : Fin n → Set F := fun k ↦ if hk : k ∈ I then t k else Set.univ
    have hT_nhds (k : Fin n) : T k ∈ 𝓝 (0 : F) := by
      dsimp [T]
      split_ifs with hk
      · exact ht_nhds k
      · exact Filter.univ_mem
    choose mT hmT using fun k : Fin n ↦ hball_basis (T k) (hT_nhds k)
    let r := max M (Finset.univ.sup mT)
    refine ⟨r, le_max_left M _, fun u hu ↦ hS_sub (ht_sub fun k hk ↦ ?_)⟩
    have hmem : u (x k) ∈ T k :=
      hmT k (hball_mono ((Finset.le_sup (Finset.mem_univ k)).trans (le_max_right M _)) (hu k))
    simpa [T, hk] using hmem
  obtain ⟨r, hr_ge, hr_sub⟩ := hbasis_r
  have hpow_step (m : ℕ) (hm : M ≤ m) (u : B₀ →ₐ[F] F) (hu : u ∈ K m) :
      ∀ s : ℕ, ∃ u_s : B₀ →ₐ[F] F,
        (chart u) ^ s = chart u_s ∧ u_s ∈ K m ∧
        ∀ k : Fin n, u_s (x k) - (s : F) * u (x k) ∈ ball (m + 1) := by
    intro s
    induction s with
    | zero =>
      refine ⟨ε₀, hε₀.symm, hε_mem m, fun k ↦ ?_⟩
      simp [hx_eps k, hball_zero]
    | succ s ih =>
      obtain ⟨u_s, hpow_s, hu_s, hcongr_s⟩ := ih
      obtain ⟨u_next, hmul_next, hcongr_next⟩ := hmul_congr m hm u_s u hu_s hu
      refine ⟨u_next, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
      · rw [pow_succ, hpow_s, hmul_next]
      · have hsum := hball_add (hu_s k) (hu k)
        have hstep := hball_add (hball_mono (Nat.le_succ m) (hcongr_next k)) hsum
        simpa using hstep
      · have hsplit :
            u_next (x k) - ((s + 1 : ℕ) : F) * u (x k) =
              (u_next (x k) - (u_s (x k) + u (x k))) + (u_s (x k) - (s : F) * u (x k)) := by
          push_cast; ring
        rw [hsplit]
        exact hball_add (hcongr_next k) (hcongr_s k)
  have hstep_p (m : ℕ) (hm : M ≤ m) (g : TauCeti.SchemePointTopology.Points (R := F) G.X.hom)
      (hg : g ∈ K' m) : g ^ p ∈ K' (m + 1) := by
    obtain ⟨u, hu, rfl⟩ := hg
    obtain ⟨u_p, hpow_p, _, hcongr_p⟩ := hpow_step m hm u hu p
    refine ⟨u_p, fun k ↦ ?_, hpow_p.symm⟩
    have hpu : (p : F) * u (x k) ∈ ball (m + 1) := by
      simpa [add_comm 1 m] using hball_mul hp_mem_ball1 (hu k)
    simpa using hball_add (hcongr_p k) hpu
  have hstep_pow (d : ℕ) (g : TauCeti.SchemePointTopology.Points (R := F) G.X.hom)
      (hg : g ∈ K' M) : g ^ (p ^ d) ∈ K' (M + d) := by
    induction d with
    | zero => simpa using hg
    | succ d ih =>
      rw [pow_succ, pow_mul]
      exact hstep_p (M + d) (Nat.le_add_right M d) _ ih
  intro q
  refine QuotientGroup.induction_on q fun g ↦ ⟨r - M, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have hpow_Kr : (g.1) ^ (p ^ (r - M)) ∈ K' r := by
    have hr_eq : M + (r - M) = r := Nat.add_sub_cancel' hr_ge
    have hgM : (g : TauCeti.SchemePointTopology.Points (R := F) G.X.hom) ∈ K' M := g.2
    have hpow' := hstep_pow (r - M) g.1 hgM
    rwa [hr_eq] at hpow'
  obtain ⟨u, hu, heq_g⟩ := hpow_Kr
  obtain ⟨v, hv, hvg⟩ := hr_sub hu
  have hv_eq : (g ^ (p ^ (r - M)) : U) = v := Subtype.ext (by simpa [heq_g] using hvg.symm)
  exact hv_eq ▸ hv

end GroupSchemePoints

end Papers.arxiv_2105_06128
